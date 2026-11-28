module

public import CamelVerify.EndToEnd
public import CamelVerify.MaternDeployment

/-! Model-specific composition from training risk to the two actual posterior laws. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped Topology ENNReal

namespace Camel.MaternPosterior

open EndToEnd MaternScoreTail MaternDeployment Rates CenteredScore PosteriorScore PosteriorLocalization
open SpecifiedLearner Transfer

/-- Gaussian sampling supplies the entire spectral input to part (ii) on the joint
training, oracle-centering and analysis space. The likelihood bounds, training risk
and exact reference limit are separate statistical inputs. -/
theorem gp_posterior_from_risk {L G : Type*} [PseudoMetricSpace L] [MeasurableSpace G]
    {sites : Set L} (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ)
    (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩)))
    (Q : Measure G) [IsProbabilityMeasure Q] (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (truth : box lo hi)
    (κ : Kernel G (Parameter N)) [IsMarkovKernel κ]
    (law : ∀ g, κ g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ truth.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (truth.val ⟨p+1, by omega⟩) (exp (truth.val ⟨p, by omega⟩)) (exp (truth.val ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (obs : ObservedGroup (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1)
      (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1))
    (mX : Measurable (fun g ↦ ‖X g‖))
    {T : ℕ → Type*} [∀ j, MeasurableSpace (T j)]
    (train : ∀ j, Measure (T j)) [∀ j, IsProbabilityMeasure (train j)]
    (prior : Measure (box lo hi)) [IsProbabilityMeasure prior]
    (vol : Measure (Parameter (p+3))) [vol.IsAddHaarMeasure]
    (dens : Parameter (p+3) → ℝ) (mdens : Measurable dens)
    (pdens : 0 < dens truth.val) (cdens : ContinuousAt dens truth.val)
    (priorLaw : prior.map Subtype.val = vol.withDensity (fun x ↦ ENNReal.ofReal (dens x))) :
    let P := Q ⊗ₘ κ
    let g := fun w : G × Parameter N ↦ groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1)
    let ell := fun w (x : Parameter (p+3)) ↦ g w x.ofLp
    let oracle := fun m w ↦ pairCoefficients lo hi width m (g w)
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ c : ℝ, 1/(2*log ρ) < c →
      ∀ fit : (j : ℕ) → T j × (G × Parameter N) → Coeff (p+3) (degree c j),
      (∀ j, Measurable (fit j)) → ∀ clipRadius : ℕ → ℝ, (∀ j w, ‖fit j w‖ ≤ clipRadius j) →
      ∀ ℓ β e U : ℝ, 2*((((p+3:ℕ):ℝ)/2+2)+2) < β →
      (∀ᶠ j in atTop, (train j).real {t | U * oracleRemainder (((p+3:ℕ):ℝ)/2+2) ℓ β e j <
        ∫ w, ‖fit j (t,w) - oracle (degree c j) w‖^2 ∂P} ≤ (j:ℝ)⁻¹) →
      let Ω := fun j ↦ T j × Draw (G × Parameter N) (auxCount j) j
      let μ := fun j ↦ (train j).prod (drawLaw P (auxCount j) j)
      let exact := fun j (w : Ω j) ↦ exactLog ell w.2.2
      let fitted := fun j (w : Ω j) ↦ learnedLog (slope lo hi) (offset lo hi)
        (fun z ↦ fit j (w.1,z)) (oracle (degree c j)) w.2
      let rescale := fun (j : ℕ) (x : box lo hi) ↦ √(j:ℝ) • (x.val-truth.val)
      Vanishes μ (fun j (w : Ω j) ↦ scaledScore (box lo hi) j (fitted j w - exact j w)) ∧
      ((∀ δ : ℝ, 0 < δ → ∃ A B κ' : ℝ, 0 < κ' ∧ ∀ᶠ j in atTop, (μ j).real
        {w | ¬ LikelihoodBounds (fun x : box lo hi ↦ √(j:ℝ)*‖x.val-truth.val‖)
          (fun x : box lo hi ↦ exact j w x - exact j w truth) A B κ'} < δ) →
        Vanishes μ (fun j w ↦ TV (posterior prior (fitted j w)) (posterior prior (exact j w))) ∧
        ∀ (ref : ∀ j, Ω j → Measure (Parameter (p+3))) [∀ j w, IsProbabilityMeasure (ref j w)],
        Vanishes μ (fun j w ↦ TV ((posterior prior (exact j w)).map (rescale j)) (ref j w)) →
        Vanishes μ (fun j w ↦ TV ((posterior prior (fitted j w)).map (rescale j)) (ref j w))) := by
  intro P g ell oracle
  obtain ⟨_,cv,intr,unit,ρ,K,hρ,hK,series⟩ := gp_posterior_inputs hc N p lo hi width model
  let a := fun w ↦ moment lo hi width (g w)
  let H := fun w : G × Parameter N ↦ K * (1+‖w.2‖^2+‖X w.1‖^2)
  have henv := MaternSpectral.gp_envelope Q n hn loc κ X mX B bX
    (WithLp.toLp 2 (fun j ↦ truth.val (Fin.castAdd 3 j))) (truth.val ⟨p+1,by omega⟩)
    (truth.val ⟨p,by omega⟩) (truth.val ⟨p+2,by omega⟩)
    (fun g ↦ model _ (hn g) (loc g) (hl g) truth.val truth.property) law
  have hH : MemLp H 2 P := henv.1.const_mul K
  have mx : Measurable (fun w : G × Parameter N ↦ ‖X w.1‖) := mX.comp measurable_fst
  have mH : Measurable H := by dsimp [H]; fun_prop
  have pos (w) : 0 ≤ H w := by dsimp [H]; positivity
  have data (w : G × Parameter N) := series _ (hn w.1) (loc w.1) (hl w.1) (active (hn w.1) w.2) (X w.1)
  have decay (w) k : |a w k| ≤ H w * (ρ⁻¹)^(∑ i, k i) := by
    apply ((data w).1 k).trans
    dsimp [H]
    have hy := active_sq_le (hn w.1) w.2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK) (pow_nonneg (inv_pos.mpr (zero_lt_one.trans hρ)).le _)
  have ma k : Measurable (fun w ↦ a w k) := group_moment_measurable _ _ _ _ obs lo hi width k
  have co (m) : oracle m = fun w ↦ SpectralTail.coefficients (p+3) m (a w) :=
    funext fun w ↦ (data w).2.2.2 m
  have compact : IsCompact (box lo hi) := by
    have eqn : box lo hi = WithLp.toLp 2 '' Icc lo hi := by
      ext x
      exact ⟨fun h ↦ ⟨x.ofLp,⟨fun i ↦ (h i).1,fun i ↦ (h i).2⟩,rfl⟩,
        fun ⟨_,h,e⟩ ↦ e ▸ fun i ↦ ⟨h.1 i,h.2 i⟩⟩
    rw [eqn]
    exact isCompact_Icc.image (PiLp.continuous_toLp _ _)
  refine ⟨ρ,hρ,?_⟩
  intro c hc' fit mf radius clip ℓ β e U hβ risk Ω μ exact fitted rescale
  simp_rw [co] at risk
  have vals := fun w ↦ (data w).2.1
  have reg := fun w ↦ (data w).2.2.1
  constructor
  · have sc := score_from_expansion train P compact.isClosed cv intr _ _ unit hρ hc' fit mf
      radius clip a ma ell reg H pos mH hH decay vals ℓ β e U hβ risk
    simp_rw [score_eq_residual] at sc
    simpa only [Vanishes,μ,fitted,exact,co] using sc
  · have out := posterior_from_expansion (by simp : Module.finrank ℝ (Parameter (p+3)) = p+3)
      train P compact cv intr _ _ unit hρ hc' fit mf radius clip a ma ell reg H pos mH hH decay vals
      ℓ β e U hβ risk prior truth vol dens mdens pdens cdens priorLaw
    simpa only [fitted,co] using out

end Camel.MaternPosterior
