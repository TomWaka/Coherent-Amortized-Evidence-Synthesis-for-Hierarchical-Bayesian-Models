module

public import CamelVerify.GaussianDifferential
public import CamelVerify.MaternContrast

/-! Physical-coordinate differential and the two-distance covariance rank condition. -/
@[expose] public section

open Real Matrix MeasureTheory
namespace Camel.MaternDifferential
open MaternScoreTail

variable {p n : ℕ}
abbrev signal (p : ℕ) : Fin (p + 3) := ⟨p, by omega⟩
abbrev rangeIdx (p : ℕ) : Fin (p + 3) := ⟨p + 1, by omega⟩
abbrev nugget (p : ℕ) : Fin (p + 3) := ⟨p + 2, by omega⟩

def beta (z : Parameter (p + 3)) : Parameter p :=
  WithLp.toLp 2 (fun j ↦ z (Fin.castAdd 3 j))

noncomputable def covMat (D : Fin n → Fin n → ℝ) (z : Parameter (p + 3)) :=
  Identification.covariance D (z (rangeIdx p)) (exp (z (signal p))) (exp (z (nugget p)))

noncomputable def tangent (D : Fin n → Fin n → ℝ) (z v : Parameter (p + 3)) :
    Matrix (Fin n) (Fin n) ℝ := fun i j ↦
  let x := D i j * exp (-z (rangeIdx p))
  exp (z (signal p)) * v (signal p) * Matern.corr x +
    exp (z (signal p)) * v (rangeIdx p) * (x^2 * exp (-x)) +
      if i=j then exp (z (nugget p)) * v (nugget p) else 0

theorem cov_pos (D : Fin n → Fin n → ℝ) (z : Parameter (p + 3))
    (ps : Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (D i j * exp (-z (rangeIdx p))))) :
    (covMat D z).PosDef := by
  let R : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ Matern.corr (D i j * exp (-z (rangeIdx p)))
  have e : covMat D z = exp (z (signal p)) • R + exp (z (nugget p)) • 1 := by
    ext i j
    change _ + (if i = j then _ else _) = _ * R i j + _ * (1 : Matrix (Fin n) (Fin n) ℝ) i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h,R]
  rw [e]
  exact PosDef.posSemidef_add (ps.smul (exp_nonneg _)) (PosDef.one.smul (exp_pos _))

theorem covariance_derivative (D : Fin n → Fin n → ℝ) (z v : Parameter (p + 3)) (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ covMat D (z+t • v) i j) (tangent D z v i j) 0 := by
  have coord (k : Fin (p + 3)) : HasDerivAt (fun t : ℝ ↦ (z+t • v) k) (v k) 0 := by
    simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).mul_const (v k)).const_add (z k))
  have r := (Matern.range_derivative (D i j) ((z+(0:ℝ) • v) (rangeIdx p))).comp 0 (coord (rangeIdx p))
  have prod := ((coord (signal p)).exp).mul r
  by_cases e : i=j
  · simpa [covMat,Identification.covariance,tangent,e,Pi.mul_def,Pi.add_def,Function.comp_def,mul_assoc,mul_comm,mul_left_comm] using
      prod.add (coord (nugget p)).exp
  · simpa [covMat,Identification.covariance,tangent,e,Pi.mul_def,Pi.add_def,Function.comp_def,mul_assoc,mul_comm,mul_left_comm] using prod

theorem two_distances (D : Fin n → Fin n → ℝ) (z v : Parameter (p + 3)) (diag : ∀ i, D i i=0)
    {i j k l : Fin n} (hp : 0 < D i j) (hlt : D i j < D k l) (zero : tangent D z v = 0) :
    v (signal p) = 0 ∧ v (rangeIdx p) = 0 ∧ v (nugget p) = 0 := by
  have off : i ≠ j := fun h ↦ by subst j; simpa [diag] using hp
  have off' : k ≠ l := fun h ↦ by subst l; simpa [diag] using hp.trans hlt
  have e (a b : Fin n) := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M a b) zero
  have eqs := Matern.covariance_tangent (mul_pos hp (exp_pos (-z (rangeIdx p))))
    (mul_lt_mul_of_pos_right hlt (exp_pos _))
    (a := exp (z (signal p)) * v (signal p)) (b := exp (z (signal p)) * v (rangeIdx p))
    (c := exp (z (nugget p)) * v (nugget p))
    (by simpa [tangent,diag,Matern.corr] using e i i)
    (by simpa [tangent,off] using e i j) (by simpa [tangent,off'] using e k l)
  simpa using eqs

noncomputable def scoreValue (K H : Matrix (Fin n) (Fin n) ℝ) (b e : Fin n → ℝ) :=
  b ⬝ᵥ (K⁻¹ *ᵥ e) + (e ⬝ᵥ ((K⁻¹ * H * K⁻¹) *ᵥ e) - trace (K⁻¹ * H))/2

/-- The Fréchet derivative of the manuscript likelihood, in every physical direction. -/
theorem group_score {L : Type*} [PseudoMetricSpace L] (loc : Fin n → L)
    (X : Parameter p →L[ℝ] Parameter n) (y : Parameter n) (z v : Parameter (p + 3)) :
    let D := fun i j ↦ sqrt 3 * dist (loc i) (loc j)
    (Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (D i j * exp (-z (rangeIdx p))))) →
    fderiv ℝ (fun a : Parameter (p + 3) ↦ groupLogLik loc y X a.ofLp) z v =
      scoreValue (covMat D z) (tangent D z v) (X (beta v)).ofLp (y - X (beta z)).ofLp := by
  intro D ps
  let f := fun a : Parameter (p + 3) ↦ groupLogLik loc y X a.ofLp
  let line := fun t : ℝ ↦ z+t • v
  have dz : HasDerivAt line v 0 := by simpa [line] using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const v).const_add z)
  have df : ContDiffAt ℝ 1 f z := realLogLik_contDiffAt_order 1 _ _ _ _ _ _ _ _ ps
  have along : HasDerivAt (fun t ↦ f (line t)) (fderiv ℝ f z v) 0 := by
    have at0 : line 0 = z := by simp [line]
    simpa only [Function.comp_def] using ((at0.symm ▸ (df.differentiableAt (by simp)).hasFDerivAt :
      HasFDerivAt f (fderiv ℝ f z) (line 0)).comp_hasDerivAt 0 dz)
  let e := fun t : ℝ ↦ (y-X (beta (line t))).ofLp
  have db (t : ℝ) : beta (line t) = beta z + t • beta v := by ext; rfl
  have de (i : Fin n) : HasDerivAt (fun t ↦ e t i) (-(X (beta v)) i) 0 := by
    simp only [e, db,map_add,map_smul]
    change HasDerivAt (fun t : ℝ ↦ y i - (X (beta z) i + t * X (beta v) i)) _ 0
    simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).mul_const (X (beta v) i)).const_add (X (beta z) i)).const_sub (y i)
  have hk : (covMat D (line 0)).PosDef := by simpa [line] using cov_pos D z ps
  have d := GaussianDifferential.gaussian_score (K := fun t ↦ covMat D (line t)) (e := e)
    (covariance_derivative D z v) de hk ((n:ℝ)*log (2*π))
  have eqn (t : ℝ) : f (line t) = -(e t ⬝ᵥ ((covMat D (line t))⁻¹ *ᵥ e t) +
      log (covMat D (line t)).det + (n:ℝ)*log (2*π))/2 :=
    (GaussianDensity.group_log_density loc X (line t) y).symm
  simp only [← eqn] at d
  simpa [line,e,scoreValue] using along.unique d

private theorem beta_basis_values (j : Fin p) :
    let e := EuclideanSpace.single (Fin.castAdd 3 j) (1:ℝ)
    beta e = EuclideanSpace.single j 1 ∧ e (signal p) = 0 ∧
      e (rangeIdx p) = 0 ∧ e (nugget p) = 0 := by
  intro e
  have ne (i : Fin (p + 3)) (h : p ≤ i.val) : i ≠ Fin.castAdd 3 j := by
    intro hj
    have := congrArg Fin.val hj
    simp at this
    omega
  constructor
  · ext i
    simp [e,beta,Pi.single_apply]
  · simp [e,Pi.single_apply,ne (signal p) (by rfl),ne (rangeIdx p) (by dsimp [rangeIdx]; omega),
      ne (nugget p) (by dsimp [nugget]; omega)]

theorem beta_basis (j : Fin p) :
    beta (EuclideanSpace.single (Fin.castAdd 3 j) (1:ℝ)) = EuclideanSpace.single j 1 :=
  (beta_basis_values j).1

theorem tangent_beta_basis (D : Fin n → Fin n → ℝ) (z : Parameter (p + 3)) (j : Fin p) :
    tangent D z (EuclideanSpace.single (Fin.castAdd 3 j) (1:ℝ)) = 0 := by
  obtain ⟨_,hu,hr,ht⟩ := beta_basis_values j
  ext i k
  simp only [tangent,hu,hr,ht,mul_zero,zero_mul,ite_self,add_zero,Matrix.zero_apply]

/-- The regression score in a single physical coordinate. -/
theorem regression_score {L : Type*} [PseudoMetricSpace L] (loc : Fin n → L)
    (X : Parameter p →L[ℝ] Parameter n) (y : Parameter n) (z : Parameter (p + 3)) (j : Fin p) :
    let D := fun i k ↦ sqrt 3 * dist (loc i) (loc k)
    (Matrix.PosSemidef (n := Fin n) (fun i k ↦ Matern.corr (D i k * exp (-z (rangeIdx p))))) →
    fderiv ℝ (fun a : Parameter (p + 3) ↦ groupLogLik loc y X a.ofLp) z
        (EuclideanSpace.single (Fin.castAdd 3 j) 1) =
      (X (EuclideanSpace.single j 1)).ofLp ⬝ᵥ ((covMat D z)⁻¹ *ᵥ (y - X (beta z)).ofLp) := by
  intro D ps
  rw [group_score loc X y z _ ps,tangent_beta_basis,beta_basis]
  simp [scoreValue,D]

/-- Every log covariance coordinate has the quadratic-minus-trace score. -/
theorem covariance_score {L : Type*} [PseudoMetricSpace L] (loc : Fin n → L)
    (X : Parameter p →L[ℝ] Parameter n) (y : Parameter n) (z : Parameter (p + 3)) (r : Fin 3) :
    let D := fun i k ↦ sqrt 3 * dist (loc i) (loc k)
    let e := EuclideanSpace.single (Fin.natAdd p r) (1:ℝ)
    let W := (covMat D z)⁻¹
    let A := tangent D z e
    let ε := (y-X (beta z)).ofLp
    (Matrix.PosSemidef (n := Fin n) (fun i k ↦ Matern.corr (D i k * exp (-z (rangeIdx p))))) →
    fderiv ℝ (fun a : Parameter (p + 3) ↦ groupLogLik loc y X a.ofLp) z e =
      (ε ⬝ᵥ ((W * A * W) *ᵥ ε) - trace (W * A))/2 := by
  intro D e W A ε ps
  have hb : beta e = 0 := by
    ext i
    have ne : Fin.castAdd 3 i ≠ Fin.natAdd p r := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp [beta,e,Pi.single_apply,ne]
  rw [group_score loc X y z _ ps]
  simp only [scoreValue,hb,map_zero,WithLp.ofLp_zero,zero_dotProduct,zero_add]
  rfl

end Camel.MaternDifferential
