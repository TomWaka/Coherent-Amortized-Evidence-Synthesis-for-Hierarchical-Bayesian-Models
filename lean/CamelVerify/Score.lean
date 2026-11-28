module

public import CamelVerify.Learning
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-! Uniform operator bounds for the accumulated coefficient and spectral score errors. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Camel.Score

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem split_mean {J : ℕ} (hJ : 0 < J) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Fin J → G) (m : G) :
    (√(J : ℝ))⁻¹ • ∑ i, v i =
      √(J : ℝ) • m + (√(J : ℝ))⁻¹ • ∑ i, (v i - m) := by
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hs := sqrt_pos.mpr hj
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul]
  have h : (√(J : ℝ))⁻¹ * (J : ℝ) = √(J : ℝ) := by
    rw [← Real.sq_sqrt hj.le, Real.sqrt_sq hs.le, pow_two]
    field_simp
  rw [h]
  abel

/-- Splitting both empirical sums into their means and fluctuations retains the same coefficient
fluctuation for every parameter value. The index type can be the entire parameter set. -/
theorem pointwise {Θ : Type*} {J : ℕ} (hJ : 0 < J)
    (L : Θ → E →L[ℝ] F) (c : Fin J → E) (b : E) (u : Θ → Fin J → F) (g : Θ → F)
    {A α ζ : ℝ} (hL : ∀ t, ‖L t‖ ≤ A) (hg : ∀ t, ‖g t‖ ≤ α)
    (hu : ∀ t, ‖(√(J : ℝ))⁻¹ • ∑ i, (u t i - g t)‖ ≤ ζ) (t : Θ) :
    ‖(√(J : ℝ))⁻¹ • ∑ i, (L t (c i) + u t i)‖ ≤
      √(J : ℝ) * (A * ‖b‖ + α) +
      A * ‖(√(J : ℝ))⁻¹ • ∑ i, (c i - b)‖ + ζ := by
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hs := sqrt_pos.mpr hj
  have decomp : (√(J : ℝ))⁻¹ • ∑ i, (L t (c i) + u t i) =
      (√(J : ℝ) • L t b + √(J : ℝ) • g t) +
      (L t ((√(J : ℝ))⁻¹ • ∑ i, (c i - b)) + (√(J : ℝ))⁻¹ • ∑ i, (u t i - g t)) := by
    rw [Finset.sum_add_distrib, ← map_sum, smul_add, ← map_smul,
      split_mean hJ c b, split_mean hJ (u t) (g t), map_add, map_smul]
    abel
  have lb (x : E) : ‖L t x‖ ≤ A * ‖x‖ :=
    ((L t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hL t) (norm_nonneg _))
  rw [decomp]
  calc _ ≤ (‖√(J : ℝ) • L t b‖ + ‖√(J : ℝ) • g t‖) +
          (‖L t ((√(J : ℝ))⁻¹ • ∑ i, (c i - b))‖ + ‖(√(J : ℝ))⁻¹ • ∑ i, (u t i - g t)‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
       _ ≤ _ := by
         have h₁ := lb ((√(J : ℝ))⁻¹ • ∑ i, (c i - b))
         have h₂ := hu t
         simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h₁ h₂ ⊢
         linarith [mul_le_mul_of_nonneg_left (lb b) hs.le,
           mul_le_mul_of_nonneg_left (hg t) hs.le]

/-- Jensen's bound on the centered normalized coefficient sum from its second moment. -/
theorem mean_le_rms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : Ω → ℝ} (hv : MemLp v 2 P) :
    (∫ ω, v ω ∂P) ≤ √(∫ ω, v ω ^ 2 ∂P) := by
  have h := variance_nonneg v P
  rw [variance_eq_sub hv] at h
  have hsq : (∫ ω, v ω ∂P)^2 ≤ ∫ ω, v ω ^ 2 ∂P := by
    simpa only [Pi.pow_apply, sub_nonneg] using h
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hsq))

/-- The Euclidean norm of the normalized centered iid coefficient sum has expectation ≤ σ. -/
theorem iid_fluctuation {D : Type*} [MeasurableSpace D] (P : Measure D) [IsProbabilityMeasure P]
    {J K : ℕ} (hJ : 0 < J) (X : Fin K → D → ℝ) (hX : ∀ i, MemLp (X i) 2 P) :
    let ν := Measure.pi (fun _ : Fin J ↦ P)
    ∫ s, √(J : ℝ) * √(∑ i, ((∫ d, X i d ∂P) - Camel.Learning.auxMean (X i) s)^2) ∂ν ≤
      √(∑ i, variance (X i) P) := by
  intro ν
  let v := fun i (s : Fin J → D) ↦ (∫ d, X i d ∂P) - Camel.Learning.auxMean (X i) s
  have hv (i : Fin K) : MemLp (v i) 2 ν := by
    apply (memLp_const _).sub
    exact (memLp_finsetSum _ fun j _ ↦
      (hX i).comp_measurePreserving (measurePreserving_eval _ j)).const_mul _
  let Y := fun s ↦ √(∑ i, (v i s)^2)
  have hs (s : Fin J → D) : (Y s)^2 = ∑ i, (v i s)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i s))
  have hi : Integrable (fun s ↦ ∑ i, (v i s)^2) ν :=
    integrable_finsetSum _ fun i _ ↦ (hv i).integrable_sq
  have hY : MemLp Y 2 ν := by
    apply (memLp_two_iff_integrable_sq (f := Y) (μ := ν)
      hi.aemeasurable.sqrt.aestronglyMeasurable).mpr
    simpa only [hs] using hi
  have hm := mean_le_rms hY
  simp_rw [hs] at hm
  have he := Camel.Learning.vector_aux_mse P hJ X hX
  change (∫ s, ∑ i, (v i s)^2 ∂ν) = _ at he
  rw [he, Real.sqrt_div (Finset.sum_nonneg fun i _ ↦ variance_nonneg _ _)] at hm
  rw [integral_const_mul]
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  exact (mul_comm _ _).le.trans ((le_div_iff₀ (Real.sqrt_pos.mpr hj)).mp hm)

end Camel.Score
