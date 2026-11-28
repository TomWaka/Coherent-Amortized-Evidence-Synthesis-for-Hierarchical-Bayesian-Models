module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Tactic

/-! Gaussian affine sums and matrix-normal evidence identities. -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker

namespace Camel.MatrixNormal

variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q]

omit [Fintype n] in
theorem row_covariance_pos {V : Matrix n n ℝ} {M : Matrix p p ℝ} (X : Matrix n p ℝ)
    (hV : V.PosDef) (hM : M.PosSemidef) : (V + X * M * Xᵀ).PosDef := by
  exact hV.add_posSemidef (by simpa using hM.mul_mul_conjTranspose_same X)

omit [Fintype n] in
theorem vec_covariance [DecidableEq q] (S : Matrix q q ℝ) (V : Matrix n n ℝ)
    (M : Matrix p p ℝ) (X : Matrix n p ℝ) :
    S ⊗ₖ V + ((1 : Matrix q q ℝ) ⊗ₖ X) * (S ⊗ₖ M) * ((1 : Matrix q q ℝ) ⊗ₖ Xᵀ) =
      S ⊗ₖ (V + X * M * Xᵀ) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, kronecker_add]

theorem linear_gaussian_sum {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] {U : Ω → E} {N : Ω → F} (L : E →L[ℝ] F)
    (hU : HasGaussianLaw U P) (hN : HasGaussianLaw N P) (hi : IndepFun U N P) :
    HasGaussianLaw (fun ω ↦ L (U ω) + N ω) P := by
  exact ((hi.comp L.continuous.measurable measurable_id).hasGaussianLaw (hU.map L) hN).fun_add

private theorem trace_cross (Y F : Matrix n q ℝ) (A : Matrix n n ℝ) (W : Matrix q q ℝ)
    (hA : Aᵀ = A) (hW : Wᵀ = W) :
    trace (Fᵀ * A * Y * W) = trace (Yᵀ * A * F * W) := by
  rw [← trace_transpose (Fᵀ * A * Y * W)]
  simp only [transpose_mul, transpose_transpose, hA, hW]
  rw [trace_mul_comm W]
  simp only [Matrix.mul_assoc]

theorem evidence_trace (Y : Matrix n q ℝ) (X : Matrix n p ℝ) (B : Matrix p q ℝ)
    (A : Matrix n n ℝ) (W : Matrix q q ℝ) (hA : Aᵀ = A) (hW : Wᵀ = W) :
    trace ((Y - X * B)ᵀ * A * (Y - X * B) * W) =
      trace ((Yᵀ * A * Y) * W) - 2 * trace ((Xᵀ * A * Y)ᵀ * B * W) +
      trace ((Xᵀ * A * X) * (B * W * Bᵀ)) := by
  have cross := trace_cross Y (X*B) A W hA hW
  have quad : trace ((X*B)ᵀ * A * (X*B) * W) = trace ((Xᵀ*A*X) * (B*W*Bᵀ)) := by
    simp only [transpose_mul, Matrix.mul_assoc]
    rw [trace_mul_comm Bᵀ]
    simp only [Matrix.mul_assoc]
  simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
  rw [cross, quad]
  simp only [transpose_mul, hA, transpose_transpose, Matrix.mul_assoc]
  ring

/-- Scale separation used in the independence proof, without differentiating twice. -/
theorem scale_coefficients {a b c : ℝ}
    (h : ∀ t : ℝ, 0 < t → a + b * Real.log t + c * t = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₁ := h 1 (by norm_num)
  have h₂ := h 2 (by norm_num)
  have h₄ := h (2 * 2) (by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h₄
  simp only [Real.log_one, mul_zero, add_zero, mul_one] at h₁
  have hc : c = 0 := by linarith
  have ha : a = 0 := by linarith
  have hb : b * Real.log 2 = 0 := by linarith
  exact ⟨ha, (mul_eq_zero.mp hb).resolve_right (Real.log_pos (by norm_num)).ne', hc⟩

/-- Recover a symmetric matrix by polarizing its quadratic form. -/
theorem quadratic_separates {A : Matrix p p ℝ} (hA : A.IsSymm)
    (h : ∀ x, x ⬝ᵥ (A *ᵥ x) = 0) : A = 0 := by
  classical
  have hb (x y : p → ℝ) : x ⬝ᵥ (A *ᵥ y) = 0 := by
    have t := h (x + y)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hA.dotProduct_mulVec_comm (x := y) (y := x), h x, h y] at t
    linarith
  ext i j
  change A i j = 0
  simpa only [mulVec_single_one, single_dotProduct, one_mul, col_apply] using
    hb (Pi.single i 1) (Pi.single j 1)

/-- Trace form of independence of the matrix-normal dictionary, including its constant. -/
theorem basis_relation [DecidableEq q] [Nonempty q] (a b : ℝ) (A : Matrix p p ℝ)
    (C : Matrix p q ℝ) (F : Matrix q q ℝ) (hA : A.IsSymm) (hF : F.IsSymm)
    (h : ∀ (B : Matrix p q ℝ) (W : Matrix q q ℝ), W.PosDef →
      a + b * Real.log W.det + trace (A * (B * W * Bᵀ)) + trace (Cᵀ * B * W) +
        trace (F * W) = 0) :
    a = 0 ∧ b = 0 ∧ A = 0 ∧ C = 0 ∧ F = 0 := by
  classical
  have hscale (t : ℝ) (ht : 0 < t) := h 0 (t • 1) (PosDef.one.smul ht)
  simp only [det_smul, det_one, mul_one, Real.log_pow, Matrix.zero_mul,
    Matrix.mul_zero, transpose_zero, trace_zero, add_zero, Matrix.mul_smul, trace_smul,
    smul_eq_mul] at hscale
  obtain ⟨ha, hbc, htF⟩ := scale_coefficients (a := a) (b := b * Fintype.card q)
    (c := trace F) (fun t ht ↦ by linarith only [hscale t ht])
  have hb := (mul_eq_zero.mp hbc).resolve_right
    (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := q)).ne')
  have hI (B : Matrix p q ℝ) : trace (A * (B * Bᵀ)) + trace (Cᵀ * B) = 0 := by
    simpa [ha, hb, htF] using h B 1 PosDef.one
  have evenOdd (B : Matrix p q ℝ) : trace (A * (B * Bᵀ)) = 0 ∧ trace (Cᵀ * B) = 0 := by
    have hm := hI (-B)
    simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, trace_neg] at hm
    exact ⟨by linarith [hI B], by linarith [hI B]⟩
  have hC : Cᵀ = 0 := ext_iff_trace_mul_right.mpr fun B ↦ by simpa using (evenOdd B).2
  have qa : A = 0 := quadratic_separates hA fun x ↦ by
    let e : q → ℝ := Pi.single (Classical.arbitrary q) 1
    have he : e ⬝ᵥ e = 1 := by simp [e]
    have hx := (evenOdd (vecMulVec x e)).1
    rw [transpose_vecMulVec, vecMulVec_mul_vecMulVec, he, one_smul, mul_vecMulVec,
      trace_vecMulVec, dotProduct_comm] at hx
    exact hx
  have qf : F = 0 := quadratic_separates hF fun x ↦ by
    have hp : (vecMulVec x x).PosSemidef := by simpa using posSemidef_vecMulVec_self_star x
    have hf := h 0 (1 + vecMulVec x x) (PosDef.one.add_posSemidef hp)
    simpa [ha, hb, Matrix.mul_add, trace_add, htF, mul_vecMulVec, trace_vecMulVec,
      dotProduct_comm] using hf
  exact ⟨ha, hb, qa, by simpa using congrArg Matrix.transpose hC, qf⟩

end Camel.MatrixNormal
