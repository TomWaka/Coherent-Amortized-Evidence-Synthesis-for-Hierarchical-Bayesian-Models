module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic

/-! Posterior updates and separation of log likelihoods. -/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal BigOperators

namespace Camel

variable {H : Type*} [MeasurableSpace H]

/-- Equality in the quotient of log evidence by pointwise constants. -/
def SameEvidence (f g : H → ℝ) : Prop := ∃ c : ℝ, ∀ x, f x - g x = c

theorem shift_update (μ : Measure H) [IsProbabilityMeasure μ] (f : H → ℝ) (c : ℝ) :
    μ.tilted (fun x ↦ f x + c) = μ.tilted f := by
  have h := tilted_tilted (μ := μ) (f := fun _ : H ↦ c)
    (integrable_const _) f
  simpa [tilted_const, Pi.add_def, add_comm] using h.symm

/-- Finite multiset of groups, represented by a finite index type. Repeated data are allowed. -/
theorem representatives_update {ι : Type*} [Fintype ι] (μ : Measure H) [IsProbabilityMeasure μ]
    (f g : ι → H → ℝ) (h : ∀ i, SameEvidence (f i) (g i)) :
    μ.tilted (fun x ↦ ∑ i, f i x) = μ.tilted (fun x ↦ ∑ i, g i x) := by
  choose c hc using h
  have he (x : H) : ∑ i, f i x = (∑ i, g i x) + ∑ i, c i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by linarith [hc i x]
  simp_rw [he]
  exact shift_update _ _ _

theorem merge_update {ι : Type*} [DecidableEq ι] (μ : Measure H) (f : ι → H → ℝ)
    {A B : Finset ι} (hab : Disjoint A B)
    (ha : Integrable (fun x ↦ exp ((∑ i ∈ A, f i) x)) μ) :
    (μ.tilted (∑ i ∈ A, f i)).tilted (∑ i ∈ B, f i) = μ.tilted (∑ i ∈ A ∪ B, f i) := by
  rw [tilted_tilted ha, Finset.sum_union hab]

theorem delete_update {ι : Type*} [DecidableEq ι] (μ : Measure H) (f : ι → H → ℝ)
    {A : Finset ι} {j : ι} (hj : j ∈ A)
    (ha : Integrable (fun x ↦ exp ((∑ i ∈ A, f i) x)) μ) :
    (μ.tilted (∑ i ∈ A, f i)).tilted (-f j) = μ.tilted (∑ i ∈ A.erase j, f i) := by
  rw [tilted_tilted ha, ← Finset.sum_erase_add A f hj]
  congr 1
  abel

theorem ae_constant_of_equal_updates (μ : Measure H) [IsProbabilityMeasure μ]
    {f g : H → ℝ} (hf : Integrable (fun x ↦ exp (f x)) μ)
    (hg : Integrable (fun x ↦ exp (g x)) μ) (he : μ.tilted f = μ.tilted g) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, f x - g x = c := by
  refine ⟨log (∫ x, exp (f x) ∂μ) - log (∫ x, exp (g x) ∂μ), ?_⟩
  have h := log_rnDeriv_tilted_left_self hf
  rw [he] at h
  filter_upwards [h, log_rnDeriv_tilted_left_self hg] with x hx hy
  linarith

/-- Tests every admissible probability prior. Singletons need not be measurable. -/
theorem all_priors_faithful {f g : H → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ (μ : Measure H) [IsProbabilityMeasure μ],
      Integrable (fun x ↦ exp (f x)) μ → Integrable (fun x ↦ exp (g x)) μ →
      μ.tilted f = μ.tilted g) : SameEvidence f g := by
  cases isEmpty_or_nonempty H with
  | inl _ => exact ⟨0, fun x ↦ isEmptyElim x⟩
  | inr hH =>
    obtain ⟨y⟩ := hH
    refine ⟨f y - g y, fun x ↦ ?_⟩
    let μ : Measure H := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac y)
    have : IsProbabilityMeasure μ := ⟨by
      simp [μ, ← two_mul, ENNReal.mul_inv_cancel]⟩
    have hi (u : H → ℝ) (hu : Measurable u) : Integrable (fun z ↦ exp (u z)) μ := by
      apply Integrable.smul_measure _ (by simp)
      exact (integrable_dirac' hu.exp.stronglyMeasurable (by simp)).add_measure
        (integrable_dirac' hu.exp.stronglyMeasurable (by simp))
    obtain ⟨c, hc⟩ := ae_constant_of_equal_updates μ (hi f hf) (hi g hg) (h μ (hi f hf) (hi g hg))
    have hs : MeasurableSet {z | f z - g z = c} := measurableSet_eq_fun (hf.sub hg) measurable_const
    change ∀ᵐ z ∂((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac y)), f z - g z = c at hc
    rw [Measure.ae_ennreal_smul_measure_iff (by norm_num), ae_add_measure_iff, ae_dirac_iff hs,
      ae_dirac_iff hs] at hc
    exact hc.1.trans hc.2.symm

theorem minimal_sufficiency {D S : Type*} (f : D → H → ℝ) (hf : ∀ d, Measurable (f d))
    (T : D → S) (decode : S → Measure H → Measure H)
    (exactUpdate : ∀ d (μ : Measure H) [IsProbabilityMeasure μ],
      Integrable (fun x ↦ exp (f d x)) μ → decode (T d) μ = μ.tilted (f d))
    {u v : D} (ht : T u = T v) : SameEvidence (f u) (f v) := by
  apply all_priors_faithful (hf _) (hf _)
  intro μ _ hu hv
  rw [← exactUpdate u μ hu, ← exactUpdate v μ hv, ht]

theorem continuous_faithful [TopologicalSpace H] (μ : Measure H) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] {f g : H → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable (fun x ↦ exp (f x)) μ) (hj : Integrable (fun x ↦ exp (g x)) μ)
    (he : μ.tilted f = μ.tilted g) : SameEvidence f g := by
  obtain ⟨c, hc⟩ := ae_constant_of_equal_updates μ hi hj he
  exact ⟨c, congrFun (Measure.eq_of_ae_eq hc (hf.sub hg) continuous_const)⟩

end Camel
