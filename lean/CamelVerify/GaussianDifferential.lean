module

public import CamelVerify.GaussianDensity
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Directional derivatives of the normalized Gaussian log likelihood. -/
@[expose] public section

open Matrix Real Polynomial Filter
open scoped Topology Matrix Matrix.Norms.Elementwise

namespace Camel.GaussianDifferential

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private theorem det_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : E → Mat n} {x : E} (h : ∀ i j, DifferentiableAt ℝ (fun t ↦ K t i j) x) :
    DifferentiableAt ℝ (fun t ↦ (K t).det) x := by
  simp_rw [det_apply']; fun_prop

private theorem det_line (M : Mat n) :
    HasDerivAt (fun t : ℝ ↦ (1 + t • M).det) M.trace 0 := by
  let P := (1 + (Polynomial.X : ℝ[X]) • M.map C).det
  have eval (t : ℝ) : P.eval t = (1 + t • M).det := by
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [RingHom.mapMatrix_apply, Matrix.map_apply, h] <;> ring
  rw [← Matrix.derivative_det_one_add_X_smul M]
  simpa only [← eval] using P.hasDerivAt 0

/-- Jacobi's formula along an entrywise differentiable path through an invertible matrix. -/
theorem determinant {K : ℝ → Mat n} {H : Mat n}
    (h : ∀ i j, HasDerivAt (fun t ↦ K t i j) (H i j) 0) (hk : IsUnit (K 0).det) :
    HasDerivAt (fun t ↦ (K t).det) ((K 0).det * ((K 0)⁻¹ * H).trace) 0 := by
  let A := K 0
  have affine := (det_line (A⁻¹ * H)).const_mul A.det
  have eqn (t : ℝ) : A.det * (1 + t • (A⁻¹ * H)).det = (A + t • H).det := by
    rw [← det_mul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ hk]
    simp
  simp only [eqn] at affine
  let f : (Fin n → Fin n → ℝ) → ℝ := fun B ↦ (Matrix.of B).det
  have df : DifferentiableAt ℝ f A := det_diff (K := fun B ↦ Matrix.of B) (by intro i j; dsimp; fun_prop)
  have hline : HasDerivAt (fun t : ℝ ↦ (A + t • H : Fin n → Fin n → ℝ)) H 0 := by
    apply hasDerivAt_pi.mpr; intro i; apply hasDerivAt_pi.mpr; intro j
    simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).mul_const (H i j)).const_add (A i j))
  have path : HasDerivAt (fun t ↦ (K t : Fin n → Fin n → ℝ)) H 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr (h i)
  have df' : DifferentiableAt ℝ f (A + (0:ℝ) • H) := by simpa using df
  have e := (df'.hasFDerivAt.comp_hasDerivAt 0 hline).unique affine
  simp only [zero_smul,add_zero] at e
  exact e ▸ df.hasFDerivAt.comp_hasDerivAt 0 path

private theorem inverse {K : ℝ → Mat n} {H : Mat n}
    (h : ∀ i j, HasDerivAt (fun t ↦ K t i j) (H i j) 0) (hk : IsUnit (K 0).det) (i j : Fin n) :
    HasDerivAt (fun t ↦ (K t)⁻¹ i j) (-((K 0)⁻¹ * H * (K 0)⁻¹) i j) 0 := by
  have detD := det_diff (fun i j ↦ (h i j).differentiableAt)
  have adj (a b : Fin n) : DifferentiableAt ℝ (fun t ↦ (K t).adjugate a b) 0 := by
    simp_rw [adjugate_apply]; apply det_diff; intro i j
    by_cases e : i = b
    · subst i; simp_rw [updateRow_self]; exact differentiableAt_const _
    · simp_rw [updateRow_ne e]; exact (h i j).differentiableAt
  let J : Mat n := fun a b ↦ deriv (fun t ↦ (K t)⁻¹ a b) 0
  have dj (a b) : HasDerivAt (fun t ↦ (K t)⁻¹ a b) (J a b) 0 := by
    apply DifferentiableAt.hasDerivAt
    change DifferentiableAt ℝ (fun t ↦ (K t)⁻¹ a b) 0
    simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact (detD.inv hk.ne_zero).mul (adj a b)
  have near := detD.continuousAt.eventually_ne hk.ne_zero
  have eqn : H * (K 0)⁻¹ + K 0 * J = 0 := by
    ext a b
    have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ (h a k).mul (dj k b))
    have he : (fun t ↦ ∑ k, K t a k * (K t)⁻¹ k b) =ᶠ[𝓝 0] fun _ ↦ (1 : Mat n) a b := by
      filter_upwards [near] with t ht
      exact congrArg (fun B : Mat n ↦ B a b) (mul_nonsing_inv (K t) (isUnit_iff_ne_zero.mpr ht))
    simpa only [Matrix.add_apply,Matrix.mul_apply,Matrix.zero_apply,Finset.sum_add_distrib] using
      (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const 0 ((1 : Mat n) a b))
  have e := congrArg (fun B : Mat n ↦ (K 0)⁻¹ * B) eqn
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, nonsing_inv_mul _ hk, one_mul, mul_zero] at e
  have ej : J = -((K 0)⁻¹ * H * (K 0)⁻¹) := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact e
  rw [← show J i j = -((K 0)⁻¹ * H * (K 0)⁻¹) i j from congrArg (fun B : Mat n ↦ B i j) ej]
  exact dj i j

private theorem dot {v w : ℝ → Fin n → ℝ} {b c : Fin n → ℝ}
    (hv : ∀ i, HasDerivAt (fun t ↦ v t i) (b i) 0)
    (hw : ∀ i, HasDerivAt (fun t ↦ w t i) (c i) 0) :
    HasDerivAt (fun t ↦ v t ⬝ᵥ w t) (b ⬝ᵥ w 0 + v 0 ⬝ᵥ c) 0 := by
  simpa only [dotProduct,Finset.sum_add_distrib,Pi.mul_apply] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ (hv i).mul (hw i))

/-- Differentiate the quadratic term, log determinant and normalizing constant
together. The residual has derivative minus the mean increment. -/
theorem gaussian_score {K : ℝ → Mat n} {H : Mat n} {e : ℝ → Fin n → ℝ} {b : Fin n → ℝ}
    (dk : ∀ i j, HasDerivAt (fun t ↦ K t i j) (H i j) 0)
    (de : ∀ i, HasDerivAt (fun t ↦ e t i) (-b i) 0) (hk : (K 0).PosDef) (c : ℝ) :
    let W := (K 0)⁻¹
    HasDerivAt (fun t ↦ -(e t ⬝ᵥ ((K t)⁻¹ *ᵥ e t) + log (K t).det + c)/2)
      (b ⬝ᵥ (W *ᵥ e 0) + (e 0 ⬝ᵥ ((W * H * W) *ᵥ e 0) - trace (W * H))/2) 0 := by
  intro W
  have unit := isUnit_iff_ne_zero.mpr hk.det_pos.ne'
  let J := -(W * H * W)
  have dx (i : Fin n) : HasDerivAt (fun t ↦ ((K t)⁻¹ *ᵥ e t) i)
      ((J *ᵥ e 0 + W *ᵥ (-b)) i) 0 :=
    dot (v := fun t j ↦ (K t)⁻¹ i j) (w := e) (b := J i) (c := -b) (inverse dk unit i) de
  have dq := dot (v := e) (w := fun t ↦ (K t)⁻¹ *ᵥ e t) (b := -b) de dx
  have dl := (determinant dk unit).log hk.det_pos.ne'
  have sym : W.IsSymm := by simpa [W,IsSymm] using hk.inv.isHermitian.eq
  convert (((dq.add dl).add_const c).neg.div_const 2) using 1
  change _ = -((-b) ⬝ᵥ (W *ᵥ e 0) + e 0 ⬝ᵥ (J *ᵥ e 0 + W *ᵥ (-b)) +
    (K 0).det * trace (W * H) / (K 0).det)/2
  rw [mul_div_cancel_left₀ _ hk.det_pos.ne']
  simp only [J,neg_mulVec,mulVec_neg,neg_dotProduct,dotProduct_add,dotProduct_neg]
  rw [sym.dotProduct_mulVec_comm (x := e 0) (y := b)]
  ring

end Camel.GaussianDifferential
