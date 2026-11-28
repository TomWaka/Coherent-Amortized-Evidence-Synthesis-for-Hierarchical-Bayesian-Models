module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

/-! The final Euclidean ball projection in the padded Deep Sets sieve. -/

@[expose] public section

open scoped InnerProductSpace

namespace Camel.DeepSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Radial projection onto the closed ball of nonnegative radius about zero. -/
noncomputable def radial (R : ℝ) (x : V) : V :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

theorem radial_bound (R : ℝ) (hR : 0 ≤ R) (x : V) : ‖radial R x‖ ≤ R := by
  unfold radial
  split_ifs with hx
  · exact hx
  · have hp := hR.trans_lt (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hp.le), div_mul_cancel₀ _ hp.ne']

private theorem radial_variation (R : ℝ) (hR : 0 ≤ R) (x z : V) (hz : ‖z‖ ≤ R) :
    ⟪x - radial R x, z - radial R x⟫_ℝ ≤ 0 := by
  unfold radial
  split_ifs with hx
  · simp
  · have hp := hR.trans_lt (lt_of_not_ge hx)
    rw [show x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x by rw [sub_smul,one_smul],
      real_inner_smul_left, inner_sub_right, real_inner_smul_right,real_inner_self_eq_norm_sq]
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((div_le_one hp).mpr (le_of_not_ge hx)))
    have eqn : R/‖x‖ * ‖x‖^2 = ‖x‖*R := by field_simp
    rw [eqn]
    exact sub_nonpos.mpr ((real_inner_le_norm x z).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))

/-- The projection is nonexpansive, even when the radius is zero. -/
theorem radial_nonexpansive (R : ℝ) (hR : 0 ≤ R) : LipschitzWith 1 (radial (V := V) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  let p := radial R x - radial R y
  change ‖p‖ ≤ ‖x-y‖
  have h₁ := radial_variation R hR x _ (radial_bound R hR y)
  have h₂ := radial_variation R hR y _ (radial_bound R hR x)
  rw [show radial R y - radial R x = -p by simp [p],inner_neg_right] at h₁
  change ⟪y - radial R y,p⟫_ℝ ≤ 0 at h₂
  rw [inner_sub_left] at h₁ h₂
  have hp : ‖p‖^2 ≤ ⟪x-y,p⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left]
    rw [inner_sub_left]
    linarith
  have est := hp.trans (real_inner_le_norm (x-y) p)
  by_cases h : ‖p‖ = 0
  · simpa only [h] using norm_nonneg (x-y)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using est) (lt_of_le_of_ne (norm_nonneg p) (Ne.symm h))

/-- The map realizes a nearest point of the ball. -/
theorem radial_nearest (R : ℝ) (hR : 0 ≤ R) (x z : V) (hz : ‖z‖ ≤ R) :
    ‖x - radial R x‖ ≤ ‖x-z‖ := by
  unfold radial
  split_ifs with hx
  · simp
  · have hp := hR.trans_lt (lt_of_not_ge hx)
    rw [show x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x by rw [sub_smul,one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr (le_of_not_ge hx))),
      sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    exact (sub_le_sub_left hz _).trans (norm_sub_norm_le x z)

end Camel.DeepSets
