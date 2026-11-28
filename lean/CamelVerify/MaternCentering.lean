module

public import CamelVerify.OracleCenter
public import CamelVerify.MaternDeployment
public import CamelVerify.PhysicalCertificate

/-! Repaired oracle-centering proposition for the physical Matérn pair oracle. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace Camel.MaternCentering
open MaternDeployment MaternScoreTail MaternSpectral

/-- On the Gaussian design/response law the original quadratic envelope is in L².
The exact centering identities and the quantitative squared-risk bound hold for
each training realization of every measurable globally clipped fit. -/
theorem gp_centering {L G : Type*} [PseudoMetricSpace L] [MeasurableSpace G]
    {sites : Set L} (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ)
    (width : ∀ i, lo i < hi i)
    (model : PhysicalCertificate.GPModel N sites lo hi)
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
    {T : Type*} [MeasurableSpace T] :
    let D := G × Parameter N
    let P := Q ⊗ₘ κ
    let H := fun w : D ↦ 1 + ‖active (hn w.1) w.2‖^2 + ‖X w.1‖^2
    let g := fun w : D ↦ groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1)
    let oracle := fun m w ↦ pairCoefficients lo hi width m (g w)
    MemLp H 2 P ∧ ∃ A : ℝ, 0 < A ∧ ∀ m C : ℕ, 0 < C →
      ∀ fit : T × D → Parameter (Fintype.card (Dictionary.Index (p+3) m)), Measurable fit →
      ∀ Gclip : ℝ, (∀ w, ‖fit w‖ ≤ Gclip) → ∀ t : T,
      MemLp (fun w ↦ fit (t,w) - oracle m w) 2 P ∧
      (∫ w, ‖fit (t,w) - oracle m w‖^2 ∂P) ≤ 2*Gclip^2 + 2*A^2*(∫ w, H w^2 ∂P) ∧
      OracleCenter.Identities P C (fun w ↦ fit (t,w)) (oracle m) := by
  intro D P H g oracle
  have env := gp_envelope Q n hn loc κ X mX B bX
    (WithLp.toLp 2 (fun j ↦ truth.val (Fin.castAdd 3 j))) (truth.val ⟨p+1,by omega⟩)
    (truth.val ⟨p,by omega⟩) (truth.val ⟨p+2,by omega⟩)
    (fun a ↦ model _ (hn a) (loc a) (hl a) truth.val truth.property) law
  let resp := fun (j : ℕ) (w : D) ↦ ∑ i : Fin j, (if h : i.val < n w.1 then
    active (hn w.1) w.2 ⟨i.val,h⟩ else 0)^2
  have mr (j : ℕ) : Measurable (resp j) :=
    Finset.measurable_fun_sum _ fun i _ ↦ (obs.response i.val).pow_const 2
  have measurablePair : Measurable (fun u : ℕ × D ↦ resp u.1 u.2) := measurable_from_prod_countable_right mr
  have atSize := measurablePair.comp (obs.size.prodMk measurable_id)
  have sq : Measurable (fun w : D ↦ ‖active (hn w.1) w.2‖^2) := by
    convert atSize using 1
    funext w; simp [resp,EuclideanSpace.real_norm_sq_eq]
  have mH : Measurable H := (measurable_const.add sq).add ((mX.comp measurable_fst).pow_const 2)
  have hH : MemLp H 2 P := env.1.mono' mH.aestronglyMeasurable (ae_of_all _ fun w ↦ by
    rw [Real.norm_of_nonneg (by dsimp [H]; positivity)]
    dsimp [H]; linarith [active_sq_le (hn w.1) w.2])
  obtain ⟨_,A,_,_,hA,_,spec⟩ := gp_spectral_oracle hc N p lo hi width model
  obtain ⟨_,_,_,_,_,_,_,_,series⟩ := gp_posterior_inputs hc N p lo hi width model
  refine ⟨hH,A,hA,?_⟩
  intro m C hC fit mfit Gclip clip t
  have co : oracle m = fun w ↦ SpectralTail.coefficients (p+3) m (moment lo hi width (g w)) :=
    funext fun w ↦ (series _ (hn w.1) (loc w.1) (hl w.1) (active (hn w.1) w.2) (X w.1)).2.2.2 m
  have mo : Measurable (oracle m) := by
    rw [co]
    exact (PiLp.continuous_toLp _ _).measurable.comp (measurable_pi_iff.mpr fun i ↦
      group_moment_measurable _ _ _ _ obs lo hi width (Dictionary.index (p+3) m i))
  exact OracleCenter.clipped P hC _ _ (mfit.comp measurable_prodMk_left).aestronglyMeasurable
    mo.aestronglyMeasurable (fun w ↦ clip (t,w)) hH (fun w ↦
      ((spec m).2 _ (hn w.1) (loc w.1) (hl w.1) (active (hn w.1) w.2) (X w.1)).2.1)

end Camel.MaternCentering
