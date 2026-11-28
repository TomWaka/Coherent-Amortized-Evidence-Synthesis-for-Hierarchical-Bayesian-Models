module
public import CamelVerify.LearnerScoreRate
public import CamelVerify.MaternPosterior

/-! Explicit training corollary for the fitted and oracle-centered physical likelihood. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace Camel.PhysicalTrainingRate
open MaternScoreTail MaternSpectral MaternDeployment PhysicalPairs ClusterExperiment
open ParameterCover CountedPhysicalSieve CoefficientMap CoefficientLikelihood ExplicitSchedule Rates
open CenteredScore PosteriorScore EndToEnd ExplicitTraining

private theorem dictionary_schedule {p : ℕ} (lo hi : Fin (p+3) → ℝ) (intr : (interior (box lo hi)).Nonempty)
    (unit : ∀ x ∈ box lo hi, ∀ i, |slope lo hi i x + offset lo hi i| ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) :
    let A := fun (j : ℕ) ↦ PhysicalCertificate.dictionaryConstant (box lo hi)
      (Dictionary.evaluate (Dictionary.index (p+3) (degree c j)) (slope lo hi) (offset lo hi))
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ j in atTop, 0 ≤ A j ∧ A j ≤ H*(log j)^(((p+3:ℕ):ℝ)/2+2) := by
  intro A
  have nonempty := intr.mono interior_subset
  let := nonempty.to_subtype
  obtain ⟨H,hH,upper⟩ := Dictionary.schedule_bound (slope lo hi) (offset lo hi) hc
  refine ⟨H,hH,upper.mono fun j hj ↦ ⟨?_,?_⟩⟩
  · exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · apply ciSup_le
    intro z
    let : Nonempty {v : SpecifiedLearner.Coeff (p+3) (degree c j) // ‖v‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
    apply ciSup_le
    intro v
    let ev := Dictionary.evaluate (Dictionary.index (p+3) (degree c j)) (slope lo hi) (offset lo hi)
    have diff := (Dictionary.evaluate_differentiable (Dictionary.index (p+3) (degree c j)) (slope lo hi)
      (offset lo hi) z.val).hasFDerivAt.clm_apply (hasFDerivAt_const v.val z.val)
    have id : fderiv ℝ (fun x ↦ ev x v.val) z.val = (fderiv ℝ ev z.val).flip v.val := by
      simpa [ev] using diff.fderiv
    rw [id]
    exact (((fderiv ℝ ev z.val).flip.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) v.property)).trans (hj z.val (unit _ z.property))

set_option maxHeartbeats 4000000 in
/-- Both conclusions of the explicit-rate corollary for every measurable ERM
on the selected bounded architecture and any fixed positive number of pairs. -/
theorem physical_score_rate {G : Type*} {q : ℕ} [MeasurableSpace G]
    {sites : Set (Parameter q)} (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : PhysicalCertificate.GPModel N sites lo hi)
    (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → Parameter q) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (Q : Measure G) [IsProbabilityMeasure Q]
    (z₀ : (box lo hi)) (prior : Measure ((box lo hi))) [IsProbabilityMeasure prior]
    (κ : (box lo hi) → Kernel G (Parameter N)) [∀ z, IsMarkovKernel (κ z)]
    (law : ∀ (z : (box lo hi)) g, κ z g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z.val ⟨p+1, by omega⟩) (exp (z.val ⟨p, by omega⟩)) (exp (z.val ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (mix : Kernel G (Parameter N)) [IsMarkovKernel mix]
    (mixLaw : ∀ g t, MeasurableSet t → mix g t = ∫⁻ z, κ z g t ∂prior)
    (mX : Measurable (fun g ↦ ‖X g‖))
    (obs : ObservedGroup (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1)
      (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1))
    (a b : Fin q → ℝ) (ab : ∀ j, a j < b j) (rect : ∀ s ∈ sites, ∀ j, s j ∈ Icc (a j) (b j))
    (hB : 1 ≤ B)
    (mLoc : ∀ i j, Measurable (fun g ↦ ObservedTokens.padded (fun t ↦ loc g t j) i)) :
    let d := p+3
    let aη := (d:ℝ)/2+2
    let actual := fun w : G × Parameter N ↦ groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1)
    let oracle := fun (m : ℕ) (w : G × Parameter N) ↦ pairCoefficients lo hi width m (actual w)
    let code := fun T (w : G × Parameter N) ↦ ObservedTokens.data (N:=N) a b B T
      (loc w.1) (active (hn w.1) w.2) (X w.1)
    ∃ ρ C L t : ℝ, 1 < ρ ∧ 0 < C ∧ 0 < L ∧ 0 < t ∧ ∀ c : ℝ, 1/(2*log ρ) < c →
      ∀ kT : ℝ, (2*aη+6)/t < kT →
    let T := trainingCut kT
    let rad := fun j ↦ C*(1+(T j)^2)
    let m := degree c
    ∃ net : (j : ℕ) → Architecture N p q (m j) (budget j),
      ∀ (Qp : ℕ), 0 < Qp → ∀ fit : (j : ℕ) → Sample G N (p+3) Qp j (T j) → Cube (budget j),
      let f := fun (j : ℕ) (θ : Cube (budget j)) (w : G × Parameter N) ↦ (net j).rule (rad j) θ (code (T j) w)
      (∀ j, Measurable (fit j)) →
      (∀ j, ExactERM (G := G) (d := p+3) (T := T j) (m := m j) (fun w ↦ label lo hi width actual (w.1.val,w.2)) (f j) (fit j)) →
      let P := Q ⊗ₘ κ z₀
      let ν := fun (j : ℕ) ↦ sampleLaw N (p+3) Qp j (T j) (Q ⊗ₘ mix)
      let A := fun (j : ℕ) ↦ PhysicalCertificate.dictionaryConstant (box lo hi)
        (Dictionary.evaluate (Dictionary.index d (m j)) (slope lo hi) (offset lo hi))
      (∀ ε > (0:ℝ), Tendsto (fun j : ℕ ↦ ((ν j).prod (Measure.pi fun _ : Fin (auxCount j) ↦ P)).real
        {w | ε ≤ LearnerScoreRate.centeredTerms P j (A j)
          (fun z ↦ f j (fit j w.1) z - oracle (m j) z) w.2}) atTop (𝓝 0)) ∧
      (∀ ε > (0:ℝ), Tendsto (fun j : ℕ ↦ ((ν j).prod (drawLaw P (auxCount j) j)).real
        {w : Sample G N (p+3) Qp j (T j) × Draw (G × Parameter N) (auxCount j) j | ε ≤ scaledScore (box lo hi) j (learnedLog (slope lo hi) (offset lo hi)
          (fun z ↦ f j (fit j w.1) z) (oracle (m j)) w.2 -
          exactLog (fun (z : G × Parameter N) (v : Parameter (p+3)) ↦ actual z v.ofLp) w.2.2)}) atTop (𝓝 0)) := by
  intro d aη actual oracle code
  obtain ⟨closed,cv,intr,unit,ρ,K,hρ,hK,series⟩ := gp_posterior_inputs hc N p lo hi width model
  obtain ⟨C,L,t,hC,hL,ht,scheduled⟩ := scheduled_erm hc N p lo hi width model n hn loc hl X B bX
    Q z₀ prior κ law mix mixLaw mX obs a b ab rect hB mLoc
  refine ⟨ρ,C,L,t,hρ,hC,hL,ht,?_⟩
  intro c hc₀ kT hk T rad m
  have cpos := (show 0 < 1/(2*log ρ) from by positivity [log_pos hρ]).trans hc₀
  obtain ⟨u,U,_,net,bound⟩ := scheduled c cpos kT hk
  refine ⟨net,?_⟩
  intro Qp hQp fit f mfit erm P ν A
  have prob (j) : IsProbabilityMeasure (ν j) := sampleLaw_probability N d Qp j (T j) _
    (training_mass hc N p lo hi width model n hn loc hl X B bX Q z₀ prior κ law mix mixLaw _ (le_max_left ..))
  let fitted := fun j (w : Sample G N d Qp j (T j) × (G × Parameter N)) ↦ f j (fit j w.1) w.2
  have radius (j) : 0 ≤ rad j := by dsimp [rad]; positivity
  have clip (j w) : ‖fitted j w‖ ≤ rad j := DeepSets.radial_bound _ (radius j) _
  have mf (j) : Measurable (fitted j) := by
    have mi := ObservedTokens.measurable_data (N:=N) a b B (T j)
      (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1) (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1) obs
      (fun i k ↦ (mLoc i k).comp measurable_fst)
    exact GraphRisk.measurable_fitted_rule (net j).token (net j).readout
      (fun (w : Sample G N (p+3) Qp j (T j) × (G × Parameter N)) i ↦ input (code (T j) w.2) i) (fun i k ↦ (mi i k).comp measurable_snd)
      (net j).pool (net j).out (rad j) (radius j) (fun w ↦ fit j w.1) ((mfit j).comp measurable_fst)
  let coeff := fun w ↦ moment lo hi width (actual w)
  let H := fun w : G × Parameter N ↦ K*(1+‖w.2‖^2+‖X w.1‖^2)
  have env := gp_envelope Q n hn loc (κ z₀) X mX B bX
    (WithLp.toLp 2 (fun j ↦ z₀.val (Fin.castAdd 3 j))) (z₀.val ⟨p+1,by omega⟩)
    (z₀.val ⟨p,by omega⟩) (z₀.val ⟨p+2,by omega⟩)
    (fun g ↦ model _ (hn g) (loc g) (hl g) z₀.val z₀.property) (law z₀)
  have hH : MemLp H 2 P := env.1.const_mul K
  have mx : Measurable (fun w : G × Parameter N ↦ ‖X w.1‖) := mX.comp measurable_fst
  have mH : Measurable H := by dsimp [H]; fun_prop
  have pos (w) : 0 ≤ H w := by dsimp [H]; positivity
  have data (w : G × Parameter N) := series _ (hn w.1) (loc w.1) (hl w.1) (active (hn w.1) w.2) (X w.1)
  have decay (w) k : |coeff w k| ≤ H w*(ρ⁻¹)^(∑ i,k i) := by
    apply ((data w).1 k).trans
    dsimp [H]
    have hy := active_sq_le (hn w.1) w.2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK) (pow_nonneg (inv_pos.mpr (zero_lt_one.trans hρ)).le _)
  have ma k : Measurable (fun w ↦ coeff w k) := group_moment_measurable _ _ _ _ obs lo hi width k
  have co (m) : oracle m = fun w ↦ SpectralTail.coefficients d m (coeff w) :=
    funext fun w ↦ (data w).2.2.2 m
  have mo j : Measurable (oracle (m j)) := by
    rw [co]
    exact (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval (fun i ↦ ma (Dictionary.index d (m j) i)))
  have β : 2*(aη+2) < t*kT := by
    have v := (div_lt_iff₀ ht).mp hk
    linarith only [v,mul_comm t kT]
  have risk : ∀ᶠ j : ℕ in atTop, (ν j).real {s | U*oracleRemainder aη (L*kT/2) (t*kT)
      (2*(L*kT/2)+u+1) j < ∫ z, ‖fitted j (s,z) - oracle (m j) z‖^2 ∂P} ≤ (j:ℝ)⁻¹ :=
    bound Qp hQp fit erm
  constructor
  · obtain ⟨B₁,hB₁,h₁⟩ := SpectralTail.coefficient_envelope (inv_pos.mpr (zero_lt_one.trans hρ)) (inv_lt_one_of_one_lt₀ hρ) d
    apply LearnerScoreRate.centered_rate (T := fun j ↦ Sample G N (p+3) Qp j (T j)) ν P (fun j ↦ Kdim p (m j))
      (fun j w ↦ fitted j w - oracle (m j) w.2) (fun j ↦ (mf j).sub ((mo j).comp measurable_snd))
      _ A aη (L*kT/2) (t*kT) (2*(L*kT/2)+u+1) U β (dictionary_schedule lo hi intr unit cpos.le) risk
    intro j s
    exact clipped_error_memLp P _ _ ((mf j).comp measurable_prodMk_left).aestronglyMeasurable
      (mo j).aestronglyMeasurable (fun z ↦ clip j (s,z)) (hH.const_mul B₁)
      (fun z ↦ by rw [co]; exact h₁ (m j) (coeff z) (H z) (pos z) (decay z))
  · simp only [co] at risk ⊢
    have sc := SpecifiedLearner.score_from_expansion (T := fun j ↦ Sample G N (p+3) Qp j (T j)) ν P closed cv intr (slope lo hi) (offset lo hi) unit hρ hc₀ fitted mf
      rad clip coeff ma (fun (z : G × Parameter N) (v : Parameter (p+3)) ↦ actual z v.ofLp) (fun z ↦ (data z).2.2.1) H pos mH hH decay
      (fun z ↦ (data z).2.1) (L*kT/2) (t*kT) (2*(L*kT/2)+u+1) U β risk
    simp_rw [score_eq_residual] at sc
    exact sc

end Camel.PhysicalTrainingRate
