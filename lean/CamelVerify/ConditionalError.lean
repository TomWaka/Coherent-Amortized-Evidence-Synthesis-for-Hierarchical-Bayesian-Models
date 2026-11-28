module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Tactic

/-! Passing conditional moment bounds to convergence in joint probability. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Camel.ConditionalError

/-- Split on the training-dependent conditional moment before applying Markov. -/
theorem conditional_markov_split {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X : Ω → ℝ} (hX : Integrable X μ) (hpos : 0 ≤ᵐ[μ] X)
    {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    μ.real {ω | u < X ω} ≤ μ.real {ω | v < (μ[X | m]) ω} + v/u := by
  let A := {ω | (μ[X | m]) ω ≤ v}
  have hA : MeasurableSet[m] A :=
    measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
  have hA' : MeasurableSet[m₀] A := hm A hA
  have hmass : μ.real A ≤ 1 := by
    simp
  have hint : ∫ ω in A, X ω ∂μ ≤ v := calc
    _ = ∫ ω in A, (μ[X | m]) ω ∂μ := (setIntegral_condExp hm hX hA).symm
    _ ≤ ∫ _ in A, v ∂μ := setIntegral_mono_on integrable_condExp.integrableOn
      (integrable_const v).integrableOn hA' (fun _ hω ↦ hω)
    _ = μ.real A * v := by simp
    _ ≤ v := mul_le_of_le_one_left hv hmass
  have htail := mul_meas_ge_le_integral_of_nonneg (μ := μ.restrict A)
    (ae_restrict_of_ae hpos) hX.integrableOn u
  rw [measureReal_restrict_apply' hA'] at htail
  have hs : {ω | u < X ω} ⊆ {ω | v < (μ[X | m]) ω} ∪ ({ω | u ≤ X ω} ∩ A) := by
    intro ω hω
    change u < X ω at hω
    change v < (μ[X | m]) ω ∨ (u ≤ X ω ∧ ω ∈ A)
    by_cases ha : ω ∈ A
    · exact Or.inr ⟨le_of_lt hω, ha⟩
    · change ¬(μ[X | m]) ω ≤ v at ha
      exact Or.inl (lt_of_not_ge ha)
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add_right ((le_div_iff₀ hu).mpr (by simpa [mul_comm] using htail.trans hint)) _))


/-- The conditioning σ-field may change with the training regime. The moment bound need
only vanish in probability. No convergence of its unconditional integral is required. -/
theorem of_conditional_moment {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ j, m j ≤ m₀) (X B : ℕ → Ω → ℝ)
    (hi : ∀ j, Integrable (X j) μ) (hn : ∀ j, 0 ≤ᵐ[μ] X j)
    (hb : ∀ j, μ[X j | m j] ≤ᵐ[μ] B j)
    (hlim : TendstoInMeasure μ B atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ X atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hlim ⊢
  simp only [sub_zero, Real.norm_eq_abs] at hlim ⊢
  intro ε hε
  apply tendsto_order.mpr
  refine ⟨fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg, ?_⟩
  intro δ hδ
  let u := ε / 2
  let v := δ * u / 2
  have hu : 0 < u := half_pos hε
  have hv : 0 < v := half_pos (mul_pos hδ hu)
  filter_upwards [(tendsto_order.mp (hlim v hv)).2 _ (half_pos hδ)] with j hj
  have hleft : μ.real {ω | ε ≤ |X j ω|} ≤ μ.real {ω | u < X j ω} := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hn j] with ω hω
    change 0 ≤ X j ω at hω
    rw [abs_of_nonneg hω]
    exact fun h ↦ (half_lt_self hε).trans_le h
  have hright : μ.real {ω | v < (μ[X j | m j]) ω} ≤ μ.real {ω | v ≤ |B j ω|} := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hb j] with ω hω
    exact fun h ↦ h.le.trans (hω.trans (le_abs_self _))
  have hratio : v/u = δ/2 := by dsimp [v]; field_simp
  have hs := conditional_markov_split μ (hm j) (hi j) (hn j) hu hv.le
  rw [hratio] at hs
  linarith

end Camel.ConditionalError
