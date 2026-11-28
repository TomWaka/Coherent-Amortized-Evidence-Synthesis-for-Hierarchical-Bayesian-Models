module

public import CamelVerify.Evidence
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Tactic

/-! Posterior localization, changes of coordinates and predictive kernels. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal

namespace Camel.Transfer

variable {H : Type*} [MeasurableSpace H]

/-- The paper uses the half-variation convention for probability measures. -/
noncomputable def TV (P Q : Measure H) := tvDist P Q / 2

/-- The half-variation is the maximum event discrepancy with the manuscript's convention. -/
theorem event_distance (P Q : Measure H) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsGreatest {a | ∃ s : Set H, MeasurableSet s ∧ a = |P.real s - Q.real s|} (TV P Q) := by
  have bound (s : Set H) : P.real s - Q.real s ≤ tvDist (P.restrict s) (Q.restrict s) := by
    have h := tvDist_triangle (P.restrict s) (Q.restrict s) 0
    simp only [tvDist_zero_right, measureReal_restrict_apply_univ] at h
    linarith
  have rev (s : Set H) : Q.real s - P.real s ≤ tvDist (P.restrict s) (Q.restrict s) := by
    have h := tvDist_triangle (Q.restrict s) (P.restrict s) 0
    rw [tvDist_comm (Q.restrict s) (P.restrict s)] at h
    simp only [tvDist_zero_right, measureReal_restrict_apply_univ] at h
    linarith
  constructor
  · obtain ⟨s, h⟩ := exists_isHahnDecomposition P Q
    refine ⟨s, h.measurableSet, ?_⟩
    have hle := ENNReal.toReal_mono (measure_ne_top (Q.restrict s) univ) (h.le_on univ)
    change (P.restrict s).real univ ≤ (Q.restrict s).real univ at hle
    simp only [measureReal_restrict_apply_univ] at hle
    rw [TV, h.tvDist_eq, measureReal_compl h.measurableSet, measureReal_compl h.measurableSet,
      probReal_univ, probReal_univ, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · rintro _ ⟨s, hs, rfl⟩
    have h₁ := bound sᶜ
    have h₂ := rev sᶜ
    rw [measureReal_compl hs, measureReal_compl hs, probReal_univ, probReal_univ] at h₁ h₂
    rw [TV, ← tvDist_restrict_add_compl hs]
    exact abs_le.mpr ⟨by linarith [rev s], by linarith [bound s]⟩

theorem residual_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Θ : Set E} (hΘ : Convex ℝ Θ) {R : E → ℝ} {x y : E} (hx : x ∈ Θ) (hy : y ∈ Θ)
    {J Z : ℝ} (hd : ∀ u ∈ Θ, DifferentiableAt ℝ R u)
    (hb : ∀ u ∈ Θ, ‖fderiv ℝ R u‖ ≤ √J * Z) :
    |R y - R x| ≤ √J * Z * ‖y - x‖ :=
  hΘ.norm_image_sub_le_of_norm_fderiv_le hd hb hx hy

theorem local_tilt (P : Measure H) [IsProbabilityMeasure P] {r : H → ℝ} {t : ℝ}
    (hr : AEMeasurable r P) (ht : ∀ᵐ x ∂P, |r x| ≤ t) :
    TV (P.tilted r) P ≤ (exp (2*t) - 1) / 2 := by
  let Z := ∫ x, exp (r x) ∂P
  have hb : ∀ᵐ x ∂P, exp (-t) ≤ exp (r x) ∧ exp (r x) ≤ exp t := by
    filter_upwards [ht] with x hx
    exact ⟨exp_le_exp.mpr (abs_le.mp hx).1, exp_le_exp.mpr (abs_le.mp hx).2⟩
  have hi : Integrable (fun x ↦ exp (r x)) P :=
    Integrable.of_bound (measurable_exp.comp_aemeasurable hr).aestronglyMeasurable (exp t)
      (hb.mono fun x hx ↦ by simpa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using hx.2)
  have hlo : exp (-t) ≤ Z := by
    simpa [Z] using integral_mono_ae (integrable_const (exp (-t))) hi (hb.mono fun _ h ↦ h.1)
  have hhi : Z ≤ exp t := by
    simpa [Z] using integral_mono_ae hi (integrable_const (exp t)) (hb.mono fun _ h ↦ h.2)
  have hz : 0 < Z := (exp_pos _).trans_le hlo
  have hratio : ∀ᵐ x ∂P, |1 - exp (r x) / Z| ≤ exp (2*t) - 1 := by
    filter_upwards [hb] with x hx
    have hu : exp (r x) / Z ≤ exp (2*t) := by
      apply (div_le_iff₀ hz).2
      calc exp (r x) ≤ exp t := hx.2
        _ = exp (2*t) * exp (-t) := by rw [← exp_add]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo (exp_pos _).le
    have hl : exp (-(2*t)) ≤ exp (r x) / Z := by
      apply (le_div_iff₀ hz).2
      calc exp (-(2*t)) * Z ≤ exp (-(2*t)) * exp t := mul_le_mul_of_nonneg_left hhi (exp_pos _).le
        _ = exp (-t) := by rw [← exp_add]; ring_nf
        _ ≤ _ := hx.1
    exact abs_le.mpr ⟨by linarith, by linarith [add_one_le_exp (2*t), add_one_le_exp (-(2*t))]⟩
  have := isProbabilityMeasure_tilted hi
  unfold TV
  rw [tvDist_eq_integral_abs_rnDeriv_of_ac (tilted_absolutelyContinuous P r)]
  gcongr
  calc
    _ ≤ ∫ _ : H, exp (2*t)-1 ∂P := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
      filter_upwards [rnDeriv_tilted_left_self hr, hratio] with x h hx
      rw [h, ENNReal.toReal_ofReal (div_pos (exp_pos _) hz).le]
      exact hx
    _ = _ := by simp

theorem condition_distance (P : Measure H) [IsProbabilityMeasure P]
    {s : Set H} (hs : MeasurableSet s) (hpos : P s ≠ 0) :
    TV P (cond P s) ≤ P.real sᶜ := by
  have := cond_isProbabilityMeasure hpos
  have hle : P.restrict s ≤ cond P s := by
    change P.restrict s ≤ (P s)⁻¹ • P.restrict s
    apply Measure.le_iff.mpr
    intro a _
    rw [smul_apply, smul_eq_mul]
    calc P.restrict s a = 1 * P.restrict s a := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        simpa using ENNReal.inv_le_inv.mpr (prob_le_one (μ := P) (s := s))
  have h := tvDist_triangle P (P.restrict s) (cond P s)
  rw [tvDist_of_ge Measure.restrict_le_self, tvDist_of_le hle, measureReal_restrict_apply_univ,
    probReal_univ, probReal_univ] at h
  rw [TV, measureReal_compl hs, probReal_univ]
  linarith

theorem restriction (P Q : Measure H) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set H} (hs : MeasurableSet s) (hp : P s ≠ 0) (hq : Q s ≠ 0) :
    TV P Q ≤ P.real sᶜ + Q.real sᶜ + TV (cond P s) (cond Q s) := by
  have h₁ := condition_distance P hs hp
  have h₂ := condition_distance Q hs hq
  unfold TV at *
  rw [tvDist_comm Q] at h₂
  linarith [tvDist_triangle P (cond P s) Q, tvDist_triangle (cond P s) (cond Q s) Q]

/-- A likelihood-ratio tilt commutes with conditioning on a positive-mass localization set. -/
theorem condition_tilt (P : Measure H) [IsProbabilityMeasure P] {s : Set H}
    (hs : MeasurableSet s) (hp : P s ≠ 0) (r : H → ℝ)
    (hi : Integrable (fun x ↦ exp (r x)) P) :
    cond (P.tilted r) s = (cond P s).tilted r := by
  let : NeZero (P.restrict s) := ⟨fun h ↦ hp (Measure.restrict_eq_zero.mp h)⟩
  have hZ := integral_exp_pos hi
  have hS := integral_exp_pos (μ := P.restrict s) hi.integrableOn
  have hpos := ENNReal.toReal_pos hp (measure_ne_top P s)
  ext t ht
  rw [cond_apply hs, tilted_apply_eq_ofReal_integral' r hs,
    tilted_apply_eq_ofReal_integral' r (hs.inter ht), tilted_apply_eq_ofReal_integral' r ht]
  simp only [integral_div]
  rw [← ENNReal.ofReal_inv_of_pos (div_pos hS hZ),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (div_pos hS hZ).le)]
  congr 1
  simp only [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict ht,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, inter_comm t s]
  field_simp [hZ.ne', hS.ne', hpos.ne']

theorem localized_transfer (P Q : Measure H) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set H} (hs : MeasurableSet s) (hp : P s ≠ 0) (hq : Q s ≠ 0)
    {r : H → ℝ} {t : ℝ} (hr : AEMeasurable r (cond P s)) (ht : ∀ᵐ x ∂(cond P s), |r x| ≤ t)
    (hlocal : cond Q s = (cond P s).tilted r) :
    TV Q P ≤ P.real sᶜ + Q.real sᶜ + (exp (2*t) - 1) / 2 := by
  have := cond_isProbabilityMeasure hp
  have h := restriction Q P hs hq hp
  rw [hlocal] at h
  linarith [local_tilt (cond P s) hr ht]

/-- Both posteriors use the same prior and actual log likelihoods. The residual can be
recentered by any sample-dependent constant fixed for this pair of posteriors. -/
theorem likelihood_transfer (prior : Measure H) [IsProbabilityMeasure prior] (l r : H → ℝ)
    (hl : Integrable (fun x ↦ exp (l x)) prior) (hr : Measurable r)
    (hlr : Integrable (fun x ↦ exp (l x + r x)) prior) {s : Set H} (hs : MeasurableSet s)
    (hpos : prior s ≠ 0) {b t : ℝ} (hb : ∀ x ∈ s, |r x - b| ≤ t) :
    let P := prior.tilted l
    let Q := prior.tilted (l + r)
    TV Q P ≤ P.real sᶜ + Q.real sᶜ + (exp (2*t) - 1) / 2 := by
  intro P Q
  have hQ : Integrable (fun x ↦ exp ((l+r) x)) prior := hlr
  have : IsProbabilityMeasure P := isProbabilityMeasure_tilted hl
  have : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hQ
  have hPpos : P s ≠ 0 := fun h ↦ hpos ((absolutelyContinuous_tilted hl) h)
  have hQpos : Q s ≠ 0 := fun h ↦ hpos ((absolutelyContinuous_tilted hQ) h)
  have hir : Integrable (fun x ↦ exp (r x)) P := by
    apply (integrable_tilted_iff hl _).2
    simpa only [exp_add, smul_eq_mul] using hlr
  have ht : ∀ᵐ x ∂(cond P s), |r x - b| ≤ t := by
    change ∀ᵐ x ∂((P s)⁻¹ • P.restrict s), |r x - b| ≤ t
    rw [Measure.ae_ennreal_smul_measure_iff (by simp)]
    exact ae_restrict_of_forall_mem hs hb
  have hloc : cond Q s = (cond P s).tilted (fun x ↦ r x - b) := by
    have := cond_isProbabilityMeasure hPpos
    change cond (prior.tilted (l+r)) s = _
    rw [← tilted_tilted hl, condition_tilt P hs hPpos r hir]
    simpa only [sub_eq_add_neg] using (Camel.shift_update (cond P s) r (-b)).symm
  exact localized_transfer P Q hs hPpos hQpos (hr.sub measurable_const).aemeasurable ht hloc

theorem shift_comparison (P Q N M : Measure H) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure N] [IsProbabilityMeasure M] :
    |TV P Q - TV N M| ≤ TV P N + TV Q M := by
  unfold TV
  have h₁ := tvDist_triangle P N Q
  have h₂ := tvDist_triangle N M Q
  have h₃ := tvDist_triangle N P M
  have h₄ := tvDist_triangle P Q M
  rw [tvDist_comm M Q] at h₂
  rw [tvDist_comm N P] at h₃
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The common part from a Hahn decomposition gives the sharp contraction constant one. -/
theorem kernel_contraction {Y : Type*} [MeasurableSpace Y] (κ : Kernel H Y) [IsMarkovKernel κ]
    (P Q : Measure H) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    TV (κ ∘ₘ P) (κ ∘ₘ Q) ≤ TV P Q := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  let A := P.restrict s + Q.restrict sᶜ
  have hp : A ≤ P := calc
    _ ≤ P.restrict s + P.restrict sᶜ := add_le_add le_rfl hs.ge_on_compl
    _ = P := Measure.restrict_add_restrict_compl hs.measurableSet
  have hq : A ≤ Q := calc
    _ ≤ Q.restrict s + Q.restrict sᶜ := add_le_add hs.le_on le_rfl
    _ = Q := Measure.restrict_add_restrict_compl hs.measurableSet
  have mono {U V : Measure H} (h : U ≤ V) : κ ∘ₘ U ≤ κ ∘ₘ V := by
    apply Measure.le_iff.mpr
    intro t ht
    rw [Measure.bind_apply ht κ.aemeasurable, Measure.bind_apply ht κ.aemeasurable]
    exact lintegral_mono' h le_rfl
  have h := tvDist_triangle (κ ∘ₘ P) (κ ∘ₘ A) (κ ∘ₘ Q)
  rw [tvDist_of_ge (mono hp), tvDist_of_le (mono hq), probReal_univ (μ := κ ∘ₘ P),
    probReal_univ (μ := κ ∘ₘ Q)] at h
  have hm : (κ ∘ₘ A).real univ = P.real s + Q.real sᶜ := by
    rw [measureReal_def, Measure.comp_apply_univ]
    change (P.restrict s + Q.restrict sᶜ).real univ = _
    rw [measureReal_add_apply, measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
  rw [hm, measureReal_compl hs.measurableSet, probReal_univ] at h
  unfold TV
  rw [hs.tvDist_eq, measureReal_compl hs.measurableSet, measureReal_compl hs.measurableSet,
    probReal_univ, probReal_univ]
  linarith

theorem map_contraction {Y : Type*} [MeasurableSpace Y] (P Q : Measure H)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : H → Y} (hf : Measurable f) :
    TV (P.map f) (Q.map f) ≤ TV P Q := by
  simpa only [Measure.deterministic_comp_eq_map] using
    kernel_contraction (Kernel.deterministic f hf) P Q

theorem equiv_distance {Y : Type*} [MeasurableSpace Y] (P Q : Measure H)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (e : H ≃ᵐ Y) :
    TV (P.map e) (Q.map e) = TV P Q := by
  have h := map_contraction (P.map e) (Q.map e) e.symm.measurable
  refine le_antisymm (map_contraction P Q e.measurable) ?_
  simpa only [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
    using h

/-- Adding common independent coordinates preserves variation in both directions. -/
theorem product_distance {Y : Type*} [MeasurableSpace Y] (P Q : Measure H) (ν : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν] :
    TV (P.prod ν) (Q.prod ν) = TV P Q := by
  let κ := Kernel.const H ν
  have hd (U : Measure H) [IsProbabilityMeasure U] :
      (Kernel.id ×ₖ κ) ∘ₘ U = U.prod ν := by
    rw [← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  have h := kernel_contraction (Kernel.id ×ₖ κ) P Q
  rw [hd, hd] at h
  apply le_antisymm h
  have h' := map_contraction (P.prod ν) (Q.prod ν) measurable_fst
  simpa only [(measurePreserving_fst (μ := P) (ν := ν)).map_eq,
    (measurePreserving_fst (μ := Q) (ν := ν)).map_eq] using h'

/-- Remove the localization radius in probability. The radius may depend on both thresholds. -/
theorem remove_localization {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ) (tails localErr : ℕ → ℕ → Ω → ℝ)
    (hbound : ∀ m j ω, |E j ω| ≤ tails m j ω + |localErr m j ω|)
    (hloc : ∀ m, TendstoInMeasure μ (localErr m) atTop (fun _ ↦ 0))
    (htails : ∀ ε > 0, ∀ δ > 0, ∃ m, ∀ᶠ j in atTop, μ.real {ω | ε ≤ tails m j ω} < δ) :
    TendstoInMeasure μ E atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  simp only [sub_zero, Real.norm_eq_abs]
  intro ε hε
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg
  · intro δ hδ
    have he : 0 < ε/2 := half_pos hε
    obtain ⟨m, hm⟩ := htails _ he _ (half_pos hδ)
    have h := (tendstoInMeasure_iff_measureReal_norm.mp (hloc m)) _ he
    simp only [sub_zero, Real.norm_eq_abs] at h
    filter_upwards [hm, (tendsto_order.mp h).2 _ (half_pos hδ)] with j ht hl
    have sub : {ω | ε ≤ |E j ω|} ⊆ {ω | ε/2 ≤ tails m j ω} ∪ {ω | ε/2 ≤ |localErr m j ω|} := by
      intro ω hω
      change ε ≤ |E j ω| at hω
      change ε/2 ≤ tails m j ω ∨ ε/2 ≤ |localErr m j ω|
      by_contra! h'
      linarith [h'.1, h'.2, hbound m j ω]
    have h₁ := measureReal_mono (μ := μ) sub
    have h₂ := measureReal_union_le (μ := μ) {ω | ε/2 ≤ tails m j ω} {ω | ε/2 ≤ |localErr m j ω|}
    linarith

end Camel.Transfer
