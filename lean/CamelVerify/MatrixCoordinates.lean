module

public import CamelVerify.MatrixNormal
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Order.Sym2
public import Mathlib.Data.Sym.Card

/-! Packed coordinates for the exact matrix-normal evidence. -/
@[expose] public section
open Matrix Real
namespace Camel.MatrixCoordinates

abbrev Upper (d : ℕ) := {ij : Fin d × Fin d // ij.1 ≤ ij.2}

/-- Diagonal entries have weight one; each strict upper entry has weight √2. -/
noncomputable def svec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (ij : Upper d) : ℝ :=
  (if ij.val.1 = ij.val.2 then 1 else sqrt 2) * A ij.val.1 ij.val.2

theorem upper_card (d : ℕ) : Fintype.card (Upper d) = d*(d+1)/2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin d)),Sym2.card,Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- The dot product of packed coordinates is the full Frobenius inner product. -/
theorem svec_dot {d : ℕ} (A C : Matrix (Fin d) (Fin d) ℝ) (a : A.IsSymm) (c : C.IsSymm) :
    svec A ⬝ᵥ svec C = (Aᵀ*C).trace := by
  classical
  let prod := fun i j ↦ A i j*C i j
  let entry := fun (ij : Fin d × Fin d) ↦
    (if ij.1 = ij.2 then 1 else sqrt 2)^2*prod ij.1 ij.2
  let t := fun i j ↦ if i ≤ j then entry (i,j) else 0
  have packed : svec A ⬝ᵥ svec C = ∑ i, ∑ j, t i j := by
    change (∑ ij : Upper d, svec A ij*svec C ij) = _
    have u : (∑ ij : Upper d, svec A ij*svec C ij) = ∑ ij : Upper d, entry ij.val := by
      apply Finset.sum_congr rfl
      intro ij _
      dsimp only [entry,prod,svec]; ring
    rw [u,← Finset.sum_subtype (Finset.univ.filter (fun ij : Fin d × Fin d ↦ ij.1 ≤ ij.2))
      (by simp) entry,Finset.sum_filter,Fintype.sum_prod_type]
  have pair (i j) : t i j + t j i = 2*prod i j := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · simp [t,entry,lt.le,lt.not_ge,lt.ne,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    · simp [t,entry,two_mul]
    · simp [t,entry,gt.le,gt.not_ge,gt.ne,prod,a.apply i j,c.apply i j]
  have sums : (∑ i, ∑ j, t i j) + (∑ i, ∑ j, t i j) = 2 * ∑ i, ∑ j, prod i j := by
    nth_rw 2 [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib,pair,← Finset.mul_sum]
  rw [packed]
  have tr : (Aᵀ*C).trace = ∑ i, ∑ j, prod i j := by
    change (∑ i, ∑ j, A j i*C j i) = _
    exact Finset.sum_comm
  linarith

/-- Recover a symmetric matrix from its independent packed entries. -/
noncomputable def unpack {d : ℕ} (u : Upper d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ u ⟨(min i j,max i j), (min_le_left i j).trans (le_max_left i j)⟩ /
    (if i = j then 1 else sqrt 2)

theorem unpack_symm {d : ℕ} (u : Upper d → ℝ) : (unpack u).IsSymm := by
  ext i j
  simp [unpack,transpose_apply,min_comm,max_comm,eq_comm]

theorem svec_unpack {d : ℕ} (u : Upper d → ℝ) : svec (unpack u) = u := by
  funext ij
  have nz : (if ij.val.1 = ij.val.2 then (1:ℝ) else sqrt 2) ≠ 0 := by split <;> positivity
  simp only [svec,unpack,of_apply,min_eq_left ij.property,max_eq_right ij.property]
  field_simp

/-- Exact coefficient inner products for the three quadratic/cross blocks,
with column-vectorization for the rectangular block. -/
theorem evidence_blocks {n p q : ℕ} (Y : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (W : Matrix (Fin q) (Fin q) ℝ) (hA : A.IsSymm) (hW : W.IsSymm) :
    -trace ((Y-X*B)ᵀ*A*(Y-X*B)*W)/2 =
      -(svec (Xᵀ*A*X) ⬝ᵥ svec (B*W*Bᵀ))/2 +
      ((Xᵀ*A*Y).vec ⬝ᵥ (B*W).vec) - (svec (Yᵀ*A*Y) ⬝ᵥ svec W)/2 := by
  have sx : (Xᵀ*A*X).IsSymm := by simp [IsSymm,transpose_mul,hA.eq,Matrix.mul_assoc]
  have sy : (Yᵀ*A*Y).IsSymm := by simp [IsSymm,transpose_mul,hA.eq,Matrix.mul_assoc]
  have sb : (B*W*Bᵀ).IsSymm := by simp [IsSymm,transpose_mul,hW.eq,Matrix.mul_assoc]
  rw [svec_dot _ _ sx sb,svec_dot _ _ sy hW,vec_dotProduct_vec,sx.eq,sy.eq,
    MatrixNormal.evidence_trace Y X B A W hA hW]
  simp only [Matrix.mul_assoc]
  ring

end Camel.MatrixCoordinates
