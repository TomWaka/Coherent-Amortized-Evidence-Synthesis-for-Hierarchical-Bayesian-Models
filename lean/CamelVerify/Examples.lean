module

public import CamelVerify.MatrixNormal
public import Mathlib.Tactic

/-! Identities from the replicated-field illustration and the two empirical appendices. -/

@[expose] public section

open Matrix Real
open scoped BigOperators

namespace Camel.Examples

/-- Uniform positive lower bound on the variance in the fixed-J random-intercept example. -/
theorem fixed_group_variance {J : ℕ} (n : Fin J → ℕ) {prior between within : ℝ}
    (hp : 0 < prior) (hb : 0 < between) (hw : 0 ≤ within) :
    0 < (prior + J * between⁻¹)⁻¹ ∧
    (prior + J * between⁻¹)⁻¹ ≤ (prior + ∑ i, (between + within / n i)⁻¹)⁻¹ := by
  have h i : 0 ≤ within / n i := by positivity
  have ht i : 0 < between + within / n i := by linarith [h i]
  constructor
  · positivity
  · apply (inv_le_inv₀ (by positivity) (add_pos_of_pos_of_nonneg hp
        (Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (ht i)).le))).mpr
    have hu i : (between + within / n i)⁻¹ ≤ between⁻¹ :=
      (inv_le_inv₀ (ht i) hb).mpr (by linarith [h i])
    have hs := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin J))) ↦ hu i
    simpa using add_le_add_left hs prior

/-- Compression of the zero-mean Gaussian quadratic and log determinant by shared design. -/
theorem panel_evidence {J R n : Type*} [Fintype J] [Fintype R] [Fintype n] [DecidableEq R]
    (design : J → R) (A : R → Matrix n n ℝ) (h : R → ℝ) (Y : J → n → ℝ) :
    ∑ r : R, (((Finset.univ.filter (fun i ↦ design i = r)).card : ℝ) * h r +
      trace (A r * ∑ i ∈ Finset.univ.filter (fun i ↦ design i = r), vecMulVec (Y i) (Y i))) =
      ∑ i : J, (h (design i) + dotProduct (Y i) ((A (design i)).mulVec (Y i))) := by
  rw [← Finset.sum_fiberwise Finset.univ design
    (fun i ↦ h (design i) + dotProduct (Y i) ((A (design i)).mulVec (Y i)))]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.mul_sum, trace_sum, Finset.sum_add_distrib]
  congr 1
  · calc _ = ∑ _i ∈ Finset.univ.filter (fun i ↦ design i = r), h r := by simp
         _ = _ := Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- Positive covariance rescaling cancels exactly in the angular central Gaussian log likelihood. -/
theorem angular_scale {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℝ)
    (hv : V.PosDef) {u : n → ℝ} (hu : u ≠ 0) {t : ℝ} (ht : 0 < t) :
    log (t • V).det + (Fintype.card n : ℝ) * log (u ⬝ᵥ ((t • V)⁻¹ *ᵥ u)) =
      log V.det + (Fintype.card n : ℝ) * log (u ⬝ᵥ (V⁻¹ *ᵥ u)) := by
  let : Invertible t := invertibleOfNonzero ht.ne'
  have hq : 0 < u ⬝ᵥ (V⁻¹ *ᵥ u) := by simpa using hv.inv.dotProduct_mulVec_pos hu
  rw [det_smul, Real.log_mul (pow_pos ht _).ne' hv.det_pos.ne', Real.log_pow,
    Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr hv.det_pos.ne'), invOf_eq_inv, smul_mulVec,
    dotProduct_smul, smul_eq_mul, Real.log_mul (inv_pos.mpr ht).ne' hq.ne', Real.log_inv]
  ring

end Camel.Examples
