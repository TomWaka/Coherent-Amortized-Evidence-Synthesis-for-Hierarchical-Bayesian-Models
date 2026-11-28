module

public import CamelVerify.Learning

/-! Density comparison after conditioning the target and simulator on acceptance. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Camel.ConditionalDensity

/-- Carry local domination through both normalizations, including the acceptance factor. -/
theorem normalize_domination {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set Ω} (hs : MeasurableSet S)
    (hp : P S ≠ 0) (K : ℝ≥0∞)
    (raw : ∀ s, MeasurableSet s → s ⊆ S → P s ≤ K * Q s) :
    Q S ≠ 0 ∧ cond P S ≪ cond Q S ∧
    (cond P S).rnDeriv (cond Q S) ≤ᵐ[cond Q S] fun _ ↦ (P S)⁻¹ * K * Q S := by
  have hQ : Q S ≠ 0 := by
    intro hz
    exact hp (nonpos_iff_eq_zero.mp (by simpa [hz] using raw S hs Subset.rfl))
  let M := (P S)⁻¹ * K * Q S
  have dom : cond P S ≤ M • cond Q S := by
    apply Measure.le_iff.mpr
    intro t mt
    rw [cond_apply hs, smul_apply, cond_apply hs, smul_eq_mul]
    apply (mul_le_mul_right (raw (S ∩ t) (hs.inter mt) inter_subset_left) _).trans_eq
    dsimp [M]
    rw [mul_assoc ((P S)⁻¹ * K), ← mul_assoc (Q S), ENNReal.mul_inv_cancel hQ (measure_ne_top _ _)]
    simp [mul_assoc]
  refine ⟨hQ, fun t ht ↦ nonpos_iff_eq_zero.mp (by simpa [smul_apply, ht] using dom t), ?_⟩
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ..)
  intro t mt _
  exact (Measure.setLIntegral_rnDeriv_le t).trans (by
    simpa [smul_apply, smul_eq_mul, mt, M] using dom t)

/-- Domination by every simulator component on the acceptance set gives domination
by the conditioned mixture, with the exact ratio of acceptance probabilities. -/
theorem accepted_mixture {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (π : Measure Θ) [IsProbabilityMeasure π]
    (p : Ω → ℝ≥0∞) (density : Θ → Ω → ℝ≥0∞) (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (target : P = μ.withDensity p) (sim : Q = μ.withDensity (fun x ↦ ∫⁻ θ, density θ x ∂π))
    {S : Set Ω} (hs : MeasurableSet S) (hp : P S ≠ 0)
    (K : ℝ≥0∞) (hk : K ≠ ∞) (bound : ∀ x ∈ S, ∀ θ, p x ≤ K * density θ x) :
    Q S ≠ 0 ∧ cond P S ≪ cond Q S ∧
    (cond P S).rnDeriv (cond Q S) ≤ᵐ[cond Q S] fun _ ↦ (P S)⁻¹ * K * Q S := by
  have raw (s : Set Ω) (ms : MeasurableSet s) (sub : s ⊆ S) : P s ≤ K * Q s := by
    rw [target, sim, MeasureTheory.withDensity_apply _ ms, MeasureTheory.withDensity_apply _ ms,
      ← lintegral_const_mul' _ _ hk]
    apply setLIntegral_mono_ae' ms
    apply ae_of_all
    intro x hx
    calc p x = ∫⁻ _ : Θ, p x ∂π := by simp
         _ ≤ ∫⁻ θ, K * density θ x ∂π := lintegral_mono (bound x (sub hx))
         _ = _ := lintegral_const_mul' _ _ hk
  exact normalize_domination P Q hs hp K raw

end Camel.ConditionalDensity
