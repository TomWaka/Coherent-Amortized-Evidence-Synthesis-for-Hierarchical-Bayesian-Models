module

public import CamelVerify.Evidence
public import CamelVerify.Decoder

/-! Pointwise identification with one full-support prior. -/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal

namespace Camel

/-- The full-support-prior version allows an arbitrary admissible class containing this prior. -/
theorem reference_identifies {H : Type*} [TopologicalSpace H] [MeasurableSpace H]
    (μ : Measure H) [μ.IsOpenPosMeasure] (w : H → ℝ≥0∞)
    (hw : AEMeasurable w μ) (hpos : ∀ᵐ x ∂μ, w x ≠ 0) [IsProbabilityMeasure (μ.withDensity w)]
    {m n : H → ℝ} (hm : Continuous m) (hn : Continuous n)
    (hmp : ∀ x, 0 < m x) (hnp : ∀ x, 0 < n x)
    (im : Integrable m (μ.withDensity w)) (inn : Integrable n (μ.withDensity w))
    (he : (μ.withDensity w).tilted (log ∘ m) = (μ.withDensity w).tilted (log ∘ n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, m x = c * n x := by
  have im' : Integrable (fun x ↦ exp ((log ∘ m) x)) (μ.withDensity w) := by
    simpa [Function.comp_def, exp_log, hmp] using im
  have in' : Integrable (fun x ↦ exp ((log ∘ n) x)) (μ.withDensity w) := by
    simpa [Function.comp_def, exp_log, hnp] using inn
  obtain ⟨b, hb⟩ := ae_constant_of_equal_updates _ im' in' he
  have hae := (withDensity_absolutelyContinuous' hw hpos).ae_le hb
  have hpoint := congrFun (Measure.eq_of_ae_eq hae ((hm.log fun x ↦ (hmp x).ne').sub
    (hn.log fun x ↦ (hnp x).ne')) continuous_const)
  refine ⟨exp b, exp_pos b, fun x ↦ ?_⟩
  have h : log (m x) = b + log (n x) := by simpa [sub_eq_iff_eq_add] using hpoint x
  simpa [exp_add, exp_log (hmp x), exp_log (hnp x)] using congrArg exp h

theorem merge_classes {H : Type*} {a b c : H → ℝ}
    (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x) (hc : ∀ x, c x = a x * b x) :
    (constants H).mkQ (log ∘ c) = (constants H).mkQ (log ∘ a) + (constants H).mkQ (log ∘ b) := by
  rw [← map_add]
  congr 1
  exact funext fun x ↦ by simp [hc, Real.log_mul (ha x).ne' (hb x).ne']

/-- Assemble pointwise proportionality and factorization of a reference-prior decoder. -/
theorem reference_characterization {D S H : Type*} [TopologicalSpace H] [MeasurableSpace H]
    (μ : Measure H) [μ.IsOpenPosMeasure] (w : H → ℝ≥0∞) (hw : AEMeasurable w μ)
    (hwpos : ∀ᵐ x ∂μ, w x ≠ 0) [IsProbabilityMeasure (μ.withDensity w)]
    (m : D → H → ℝ) (hm : ∀ d, Continuous (m d)) (hp : ∀ d x, 0 < m d x)
    (hi : ∀ d, Integrable (m d) (μ.withDensity w)) (T : D → S) (decode : S → Measure H)
    (he : ∀ d, decode (T d) = (μ.withDensity w).tilted (log ∘ m d)) :
    (∀ u v, T u = T v → ∃ c : ℝ, 0 < c ∧ ∀ x, m u x = c * m v x) ∧
    ∃ ψ : Set.range T → EvidenceClass H,
      ∀ d, ψ ⟨T d, ⟨d, rfl⟩⟩ = (constants H).mkQ (log ∘ m d) := by
  have prop (u v : D) (h : T u = T v) :=
    reference_identifies μ w hw hwpos (hm u) (hm v) (hp u) (hp v) (hi u) (hi v)
      (by rw [← he, ← he, h])
  refine ⟨prop, factor_through_range T (fun d ↦ log ∘ m d) ?_⟩
  intro u v h
  obtain ⟨c, hc, hm'⟩ := prop u v h
  exact ⟨log c, fun x ↦ by simp [hm' x, Real.log_mul hc.ne' (hp v x).ne']⟩

end Camel
