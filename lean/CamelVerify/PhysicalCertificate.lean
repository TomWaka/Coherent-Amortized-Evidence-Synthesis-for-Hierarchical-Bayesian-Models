module

public import CamelVerify.ScoreCertificate
public import CamelVerify.MaternScoreTail

/-! The uncentered learned likelihood and physical GP pair oracle in the four-term certificate. -/

@[expose] public section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
namespace Camel.PhysicalCertificate
open ScoreCertificate MaternScoreTail SpectralProcess

variable {D T : Type*} [MeasurableSpace D] [MeasurableSpace T] {k d : ℕ}

noncomputable def dictionaryConstant (Θ : Set (Parameter d))
    (ev : Parameter d → Parameter k →L[ℝ] ℝ) :=
  ⨆ θ : Θ, ⨆ c : {c : Parameter k // ‖c‖ ≤ 1}, ‖fderiv ℝ (fun x ↦ ev x c.val) θ.val‖

noncomputable def field (Θ : Set (Parameter d)) (ev : Parameter d → Parameter k →L[ℝ] ℝ)
    (oracle : D → Parameter k) (ell : D → Parameter d → ℝ) (c : D → ℝ) :=
  fun (θ : Θ) w ↦ gradient (fun x ↦ ev x (oracle w) + c w - ell w x) θ.val

noncomputable def score (Θ : Set (Parameter d)) (ev : Parameter d → Parameter k →L[ℝ] ℝ)
    (fit : T × D → Parameter k) (ell : D → Parameter d → ℝ) (J : ℕ) (w : T × (Fin J → D)) :=
  ⨆ θ : Θ, ‖(√(J:ℝ))⁻¹ • gradient (fun x ↦ ∑ i, (ev x (fit (w.1,w.2 i)) - ell (w.2 i) x)) θ.val‖ₑ

private noncomputable def op (ev : Parameter d → Parameter k →L[ℝ] ℝ) (x : Parameter d) :=
  (InnerProductSpace.toDual ℝ (Parameter d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (fderiv ℝ ev x).flip

private theorem diff_apply (ev : Parameter d → Parameter k →L[ℝ] ℝ) {x : Parameter d}
    (smooth : DifferentiableAt ℝ ev x) (c : Parameter k) :
    HasFDerivAt (fun u ↦ ev u c) ((fderiv ℝ ev x).flip c) x := by
  simpa using smooth.hasFDerivAt.clm_apply (hasFDerivAt_const c x)

private theorem envelope {Θ : Set (Parameter d)} [Nonempty Θ] (ev : Parameter d → Parameter k →L[ℝ] ℝ)
    (smooth : ∀ x ∈ Θ, DifferentiableAt ℝ ev x)
    (unif : ∃ M : ℝ, ∀ x ∈ Θ, ‖(fderiv ℝ ev x).flip‖ ≤ M) :
    0 ≤ dictionaryConstant Θ ev ∧ ∀ θ : Θ, ‖op ev θ.val‖ ≤ dictionaryConstant Θ ev := by
  obtain ⟨M,hm⟩ := unif
  let S := {c : Parameter k // ‖c‖ ≤ 1}
  let : Nonempty S := ⟨⟨0, by simp⟩⟩
  let h := fun (x : Θ) (c : S) ↦ ‖fderiv ℝ (fun y ↦ ev y c.val) x.val‖
  have hb (x : Θ) (c : S) : h x c ≤ M := by
    dsimp [h]
    rw [(diff_apply ev (smooth _ x.2) c.val).fderiv]
    exact (((fderiv ℝ ev x.val).flip.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) c.2)).trans (hm _ x.2)
  have le (x : Θ) (c : S) : h x c ≤ dictionaryConstant Θ ev :=
    (le_ciSup (show BddAbove (range (h x)) from ⟨M,fun _ ⟨y,e⟩ ↦ e ▸ hb x y⟩) c).trans
      (le_ciSup (show BddAbove (range (fun z : Θ ↦ ⨆ c : S, h z c)) from
        ⟨M,fun _ ⟨y,e⟩ ↦ e ▸ ciSup_le (hb y)⟩) x)
  have pos : 0 ≤ dictionaryConstant Θ ev := (norm_nonneg _).trans (le (Classical.arbitrary Θ) ⟨0,by simp⟩)
  refine ⟨pos, fun x ↦ ContinuousLinearMap.opNorm_le_of_unit_norm pos fun y hy ↦ ?_⟩
  have bound := le x ⟨y,hy.le⟩
  dsimp only [h] at bound
  rw [(diff_apply ev (smooth _ x.2) y).fderiv] at bound
  simpa [op] using bound

omit [MeasurableSpace D] [MeasurableSpace T] in
private theorem actual {Θ : Set (Parameter d)} (ev : Parameter d → Parameter k →L[ℝ] ℝ)
    (fit : T × D → Parameter k) (oracle : D → Parameter k) (ell : D → Parameter d → ℝ) (c : D → ℝ)
    (he : ∀ x ∈ Θ, DifferentiableAt ℝ ev x) (hl : ∀ w x, x ∈ Θ → DifferentiableAt ℝ (ell w) x)
    {J : ℕ} (w : T × (Fin J → D)) :
    score Θ ev fit ell J w = discrepancy (fun θ : Θ ↦ op ev θ.val) (fun p ↦ fit p - oracle p.2)
      (field Θ ev oracle ell c) w := by
  apply iSup_congr
  intro θ
  let R := (InnerProductSpace.toDual ℝ (Parameter d)).symm
  let L := (fderiv ℝ ev θ.val).flip
  have deriv (i : Fin J) : HasFDerivAt (fun x ↦ ev x (fit (w.1,w.2 i)) - ell (w.2 i) x)
      (L (fit (w.1,w.2 i)) - fderiv ℝ (ell (w.2 i)) θ.val) θ.val := (diff_apply ev (he _ θ.2) (fit (w.1,w.2 i))).sub (hl (w.2 i) _ θ.2).hasFDerivAt
  have residual (v : D) : fderiv ℝ (fun y ↦ ev y (oracle v) + c v - ell v y) θ.val =
      L (oracle v) + 0 - fderiv ℝ (ell v) θ.val := (((diff_apply ev (he _ θ.2) (oracle v)).add (hasFDerivAt_const (c v) θ.val)).sub
    (hl v _ θ.2).hasFDerivAt).fderiv
  change ‖_ • R (fderiv ℝ (fun x ↦ ∑ i, (ev x (fit (w.1,w.2 i)) - ell (w.2 i) x)) θ.val)‖ₑ = _
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ deriv i).fderiv, map_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change R (L _ - _) = R (L (fit _ - oracle _)) + R (fderiv ℝ _ _)
  rw [residual, map_sub L, add_zero]
  simp only [map_sub]
  abel

/-- On every independent training fiber and for the exact dictionary derivative constant,
the four terms bound the conditional outer expectation. The jointly measurable majorant
also certifies joint convergence on varying training and analysis experiments. -/
theorem score_certificate {Θ : Set (Parameter d)} [Nonempty Θ] (P : Measure D) [IsProbabilityMeasure P]
    {J : ℕ} (hJ : 0 < J) (ev : Parameter d → Parameter k →L[ℝ] ℝ)
    (fit : T × D → Parameter k) (oracle : D → Parameter k) (ell : D → Parameter d → ℝ) (c : D → ℝ)
    (mX : Measurable (fun p ↦ fit p - oracle p.2))
    (he : ∀ x ∈ Θ, DifferentiableAt ℝ ev x) (hl : ∀ w x, x ∈ Θ → DifferentiableAt ℝ (ell w) x)
    (unif : ∃ M : ℝ, ∀ x ∈ Θ, ‖(fderiv ℝ ev x).flip‖ ≤ M) :
    let Z := score Θ ev fit ell J
    let B := fourTerms P J (dictionaryConstant Θ ev) (fun p ↦ fit p - oracle p.2) (field Θ ev oracle ell c)
    (∀ t, outerMean (analysisLaw P J) (fun s ↦ Z (t,s)) ≤ B t) ∧
    ∃ W : T × (Fin J → D) → ℝ≥0∞, Measurable W ∧ Z ≤ W ∧
      ∀ t, ∫⁻ s, W (t,s) ∂analysisLaw P J ≤ B t := by
  intro Z B
  obtain ⟨pos,bd⟩ := envelope (Θ := Θ) ev he unif
  have eqn := funext (actual ev fit oracle ell c he hl (J := J))
  rw [show Z = _ from eqn]
  exact ⟨conditional_certificate P hJ _ _ mX _ _ pos bd,certificate_majorant P hJ _ _ mX _ _ pos bd⟩

/-- Finite-dimensional latent Gaussian laws on the admissible location domain. -/
def GPModel {L : Type*} [PseudoMetricSpace L] (N : ℕ) (sites : Set L) {p : ℕ}
    (lo hi : Fin (p+3) → ℝ) : Prop :=
  ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          exp (z ⟨p,by omega⟩) * Matern.corr (sqrt 3 * dist (l i) (l j) * exp (-z ⟨p+1,by omega⟩))

/-- Instantiation at the actual Matérn group likelihood, physical product-arcsine pair
oracle, intercept, and dictionary of any finite degree. -/
theorem gp_certificate {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : GPModel N sites lo hi)
    (P : Measure D) [IsProbabilityMeasure P] (n : D → ℕ) (hn : ∀ w, n w ≤ N)
    (loc : (w : D) → Fin (n w) → L) (hloc : ∀ w i, loc w i ∈ sites)
    (Y : (w : D) → Parameter (n w)) (X : (w : D) → Parameter p →L[ℝ] Parameter (n w))
    (obs : ObservedGroup n loc Y X) (m J : ℕ) (hJ : 0 < J)
    (fit : T × D → Parameter (Fintype.card (Dictionary.Index (p+3) m))) (mfit : Measurable fit) :
    let g := fun w ↦ groupLogLik (loc w) (Y w) (X w)
    let ell := fun w (θ : Parameter (p+3)) ↦ g w θ.ofLp
    let oracle := fun w ↦ pairCoefficients lo hi width m (g w)
    let ev := Dictionary.evaluate (Dictionary.index (p+3) m) (slope lo hi) (offset lo hi)
    let c := fun w ↦ ∫ v, g w v ∂quadrature lo hi width
    let Θ := box lo hi
    let Z := score Θ ev fit ell J
    let B := fourTerms P J (dictionaryConstant Θ ev) (fun z ↦ fit z - oracle z.2)
      (field Θ ev oracle ell c)
    (∀ t, outerMean (analysisLaw P J) (fun s ↦ Z (t,s)) ≤ B t) ∧
    ∃ W : T × (Fin J → D) → ℝ≥0∞, Measurable W ∧ Z ≤ W ∧
      ∀ t, ∫⁻ s, W (t,s) ∂analysisLaw P J ≤ B t := by
  intro g ell oracle ev c Θ Z B
  obtain ⟨_,_,inter,unit,_,_,_,_,details⟩ := gp_posterior_inputs hc N p lo hi width model
  let : Nonempty Θ := inter.mono interior_subset |>.to_subtype
  have group (w : D) := details (n w) (hn w) (loc w) (hloc w) (Y w) (X w)
  have moracle : Measurable oracle := by
    have eqn : oracle = fun w ↦ SpectralTail.coefficients (p+3) m (moment lo hi width (g w)) :=
      funext fun w ↦ (group w).2.2.2 m
    rw [eqn]
    exact (PiLp.continuous_toLp _ _).measurable.comp (measurable_pi_iff.mpr fun i ↦
      group_moment_measurable n loc Y X obs lo hi width (Dictionary.index (p+3) m i))
  apply score_certificate P hJ ev fit oracle ell c (mfit.sub (moracle.comp measurable_snd))
    (fun θ _ ↦ Dictionary.evaluate_differentiable _ _ _ θ)
    (fun w θ hθ ↦ ((group w).2.2.1 θ hθ).differentiableAt one_ne_zero)
  exact ⟨_,fun θ hθ ↦ Dictionary.rectangular_fderiv_bound m _ _ (unit θ hθ)⟩

/-- If the stated four terms vanish in training probability, the actual uncentered
GP learned score vanishes in joint outer probability. Both the degree and the training
experiment can vary with the number of independent groups. -/
theorem gp_joint_limit {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : GPModel N sites lo hi) (P : Measure D) [IsProbabilityMeasure P]
    (n : D → ℕ) (hn : ∀ w, n w ≤ N) (loc : (w : D) → Fin (n w) → L)
    (hloc : ∀ w i, loc w i ∈ sites)
    (Y : (w : D) → Parameter (n w)) (X : (w : D) → Parameter p →L[ℝ] Parameter (n w))
    (obs : ObservedGroup n loc Y X) {Train : ℕ → Type*} [∀ j, MeasurableSpace (Train j)]
    (μ : ∀ j, Measure (Train j)) [∀ j, IsProbabilityMeasure (μ j)] (m J : ℕ → ℕ) (hJ : ∀ j, 0 < J j)
    (fit : ∀ j, Train j × D → Parameter (Fintype.card (Dictionary.Index (p+3) (m j))))
    (mfit : ∀ j, Measurable (fit j)) :
    let g := fun w ↦ groupLogLik (loc w) (Y w) (X w)
    let ell := fun w (θ : Parameter (p+3)) ↦ g w θ.ofLp
    let oracle := fun j w ↦ pairCoefficients lo hi width (m j) (g w)
    let ev := fun j ↦ Dictionary.evaluate (Dictionary.index (p+3) (m j)) (slope lo hi) (offset lo hi)
    let c := fun w ↦ ∫ v, g w v ∂quadrature lo hi width
    let Θ := box lo hi
    let Z := fun j ↦ score Θ (ev j) (fit j) ell (J j)
    let B := fun j ↦ fourTerms P (J j) (dictionaryConstant Θ (ev j)) (fun z ↦ fit j z - oracle j z.2)
      (field Θ (ev j) (oracle j) ell c)
    (∀ b : ℝ, 0 < b → Tendsto (fun j ↦ ((μ j).prod (analysisLaw P (J j))).real
      {w | ENNReal.ofReal b ≤ B j w.1}) atTop (𝓝 0)) →
    ∀ e : ℝ, 0 < e → Tendsto (fun j ↦ ((μ j).prod (analysisLaw P (J j))).real
      {w | ENNReal.ofReal e ≤ Z j w}) atTop (𝓝 0) := by
  intro g ell oracle ev c Θ Z B van
  simp only [OuterTraining.training_event] at van
  apply OuterTraining.joint_limit μ (fun j ↦ analysisLaw P (J j)) Z B _ van
  exact fun j ↦ (gp_certificate hc N p lo hi width model P n hn loc hloc Y X obs
    (m j) (J j) (hJ j) (fit j) (mfit j)).2

end Camel.PhysicalCertificate
