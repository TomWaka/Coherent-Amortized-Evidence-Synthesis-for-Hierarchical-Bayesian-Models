module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-! Positivity of the covariance part of Gaussian information after whitening and averaging. -/

@[expose] public section

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix

namespace Camel.Fisher

/-- The squared trace form of a covariance tangent vanishes exactly at the zero tangent. -/
theorem covariance_information {n : Type*} [Fintype n] [DecidableEq n]
    (K A : Matrix n n ℝ) (hK : K.PosDef) (hA : A.IsHermitian) :
    0 ≤ trace (K⁻¹ * A * K⁻¹ * A) ∧ (trace (K⁻¹ * A * K⁻¹ * A) = 0 ↔ A = 0) := by
  obtain ⟨y, hy, hw⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hK.inv.isStrictlyPositive
  let B := y * A * yᴴ
  have eqt : trace (K⁻¹ * A * K⁻¹ * A) = trace (Bᴴ * B) := by
    rw [hw]
    simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, star_eq_conjTranspose,
      Matrix.mul_assoc]
    rw [trace_mul_comm yᴴ]
    simp only [Matrix.mul_assoc]
  rw [eqt, trace_conjTranspose_mul_self_eq_zero_iff]
  refine ⟨(posSemidef_conjTranspose_mul_self B).trace_nonneg, ?_⟩
  constructor
  · intro h
    have hy' : IsUnit yᴴ := by simpa only [star_eq_conjTranspose] using hy.star
    have hz : y * A = 0 := hy'.mul_right_cancel (by simpa [B] using h)
    exact hy.mul_left_cancel (by simpa using hz)
  · rintro rfl
    simp [B]

/-- Positivity on an informative design event yields strictly positive expected curvature. -/
theorem average_positive {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (F : D → ℝ) (hi : Integrable F μ) (hn : ∀ d, 0 ≤ F d) {S : Set D}
    (hs : 0 < μ S) (hp : ∀ d ∈ S, 0 < F d) : 0 < ∫ d, F d ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hn) hi).mpr
  exact hs.trans_le (measure_mono fun d hd ↦ (hp d hd).ne')

end Camel.Fisher
