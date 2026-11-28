module

public import CamelVerify.MatrixCoordinates
public import CamelVerify.GaussianDensity

/-! Integration of the matrix-normal hierarchy in physical column coordinates. -/
@[expose] public section

open Matrix ProbabilityTheory MeasureTheory Real
open scoped Kronecker MatrixOrder
namespace Camel.MatrixMarginal

abbrev V (ι : Type*) := EuclideanSpace ℝ ι

/-- Integrate a Gaussian linear conditional kernel over a Gaussian latent vector.
The output is the response marginal of the joint law. -/
theorem marginal {ι ο : Type*} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    (μ : V ι) (L : Matrix ο ι ℝ) (K : Matrix ι ι ℝ) (S : Matrix ο ο ℝ)
    (hK : K.PosSemidef) (hS : S.PosSemidef) (κ : Kernel (V ι) (V ο)) [IsMarkovKernel κ]
    (law : ∀ u, κ u = multivariateGaussian (WithLp.toLp 2 (L *ᵥ u.ofLp)) S) :
    ((multivariateGaussian μ K) ⊗ₘ κ).map Prod.snd =
      multivariateGaussian (WithLp.toLp 2 (L *ᵥ μ.ofLp)) (S + L * K * Lᵀ) := by
  let P := multivariateGaussian μ K
  let tilt (t : V ο) := WithLp.toLp 2 (Lᵀ *ᵥ t.ofLp)
  have transpose (t : V ο) (u : V ι) :
      inner ℝ t (WithLp.toLp 2 (L *ᵥ u.ofLp)) = inner ℝ (tilt t) u := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,tilt]
    rw [dotProduct_comm, dotProduct_mulVec,mulVec_transpose, dotProduct_comm]
  have hCov : (S + L*K*Lᵀ).PosSemidef := hS.add (by simpa using hK.mul_mul_conjTranspose_same L)
  apply Measure.ext_of_charFun
  funext t
  let g := fun (y : V ο) ↦ Complex.exp ((inner ℝ y t : ℂ)*Complex.I)
  have mg : Measurable g := by dsimp [g]; fun_prop
  have ig : Integrable (fun z : V ι × V ο ↦ g z.2) (P ⊗ₘ κ) :=
    (integrable_const (1:ℝ)).mono' (mg.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      simp [g,Complex.norm_exp])
  have split : charFun ((P ⊗ₘ κ).map Prod.snd) t = ∫ u, charFun (κ u) t ∂P := by
    rw [charFun_apply,integral_map measurable_snd.aemeasurable mg.aestronglyMeasurable]
    exact Measure.integral_compProd ig
  have qform : t.ofLp ⬝ᵥ ((S+L*K*Lᵀ) *ᵥ t.ofLp) =
      t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) + (tilt t).ofLp ⬝ᵥ (K *ᵥ (tilt t).ofLp) := by
    rw [add_mulVec,dotProduct_add]
    congr 1
    dsimp [tilt]
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec, mulVec_transpose]
  have localCF (u : V ι) : charFun (κ u) t =
      Complex.exp ((inner ℝ u (tilt t) : ℂ)*Complex.I) * Complex.exp (-(t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) : ℝ)/2 : ℂ) := by
    rw [law,charFun_multivariateGaussian hS,transpose,real_inner_comm,← Complex.exp_add]
    congr 1; ring
  rw [split]
  simp_rw [localCF]
  rw [integral_mul_const,← charFun_apply,charFun_multivariateGaussian hK,charFun_multivariateGaussian hCov,
    transpose,← Complex.exp_add,qform]
  push_cast
  congr 1
  ring

/-- The matrix-normal row-covariance update on column-vectorized observations. -/
theorem matrix_marginal {n p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin q) (Fin q) ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (hS : S.PosDef) (hR : R.PosDef)
    (κ : Kernel (V (Fin q × Fin p)) (V (Fin q × Fin n))) [IsMarkovKernel κ]
    (law : ∀ u, κ u = multivariateGaussian (WithLp.toLp 2 (((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ X) *ᵥ u.ofLp)) (S ⊗ₖ R)) :
    ((multivariateGaussian (WithLp.toLp 2 B.vec) (S ⊗ₖ M)) ⊗ₘ κ).map Prod.snd =
      multivariateGaussian (WithLp.toLp 2 (X*B).vec) (S ⊗ₖ (R+X*M*Xᵀ)) := by
  let L := (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ X
  have tr : Lᵀ = (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ Xᵀ := by
    ext i j
    change (1 : Matrix (Fin q) (Fin q) ℝ) j.1 i.1 * _ = (1 : Matrix (Fin q) (Fin q) ℝ) i.1 j.1 * _
    exact congrArg (fun b : ℝ ↦ b * X j.2 i.2) (congrFun (congrFun (transpose_one (n := Fin q) (α := ℝ)) i.1) j.1)
  have m : L *ᵥ B.vec = (X*B).vec := by simp [L,kronecker_mulVec_vec]
  have eqn := marginal (WithLp.toLp 2 B.vec) L _ _ (hS.kronecker hM).posSemidef (hS.kronecker hR).posSemidef κ law
  simpa only [WithLp.ofLp_toLp,m,tr,L,MatrixNormal.vec_covariance] using eqn

/-- Normalized matrix-normal density, including both determinant powers, on
Lebesgue measure in column-vectorized coordinates. -/
theorem matrix_density {n q : ℕ} (F : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin q) (Fin q) ℝ)
    (hR : R.PosDef) (hS : S.PosDef) :
    multivariateGaussian (WithLp.toLp 2 F.vec) (S ⊗ₖ R) = volume.withDensity
      (fun y : V (Fin q × Fin n) ↦ let Y := Matrix.of (fun i j ↦ y (j,i))
        ENNReal.ofReal (exp (-(trace ((Y-F)ᵀ*R⁻¹*(Y-F)*S⁻¹) + n*log S.det + q*log R.det +
          (n:ℝ)*q*log (2*π))/2))) := by
  rw [GaussianDensity.indexed_density _ (hS.kronecker hR)]
  congr 1
  funext y
  let Y := Matrix.of (fun (i : Fin n) (j : Fin q) ↦ y (j,i))
  let D := Y-F
  have dif : (y-WithLp.toLp 2 F.vec).ofLp = D.vec := rfl
  have sym : (S⁻¹)ᵀ = S⁻¹ := by simpa using hS.inv.isHermitian.eq
  have quad : D.vec ⬝ᵥ ((S ⊗ₖ R)⁻¹ *ᵥ D.vec) = trace (Dᵀ*R⁻¹*D*S⁻¹) := by
    rw [inv_kronecker,kronecker_mulVec_vec,vec_dotProduct_vec,sym]
    simp only [Matrix.mul_assoc]
  change ENNReal.ofReal (exp (GaussianDensity.indexedLogDensity _ _ y)) = _
  simp only [GaussianDensity.indexedLogDensity,dif,quad,det_kronecker,Fintype.card_fin,
    Real.log_mul (pow_ne_zero _ hS.det_pos.ne') (pow_ne_zero _ hR.det_pos.ne'), log_pow,
    Fintype.card_prod,Nat.cast_mul]
  dsimp only [D,Y]
  congr 3
  ring

open MatrixCoordinates

abbrev Index (p q : ℕ) := Unit ⊕ Upper p ⊕ (Fin q × Fin p) ⊕ Upper q

theorem dictionary_size (p q : ℕ) : Fintype.card (Index p q) = 1+p*(p+1)/2+p*q+q*(q+1)/2 := by
  simp [Index,upper_card,Nat.mul_comm,Nat.add_assoc]

noncomputable def coefficients {n p q : ℕ} (Y : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : Index p q → ℝ :=
  Sum.elim (fun _ ↦ n) (Sum.elim (svec (Xᵀ*R⁻¹*X))
    (Sum.elim (Xᵀ*R⁻¹*Y).vec (svec (Yᵀ*R⁻¹*Y))))

noncomputable def features {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (S : Matrix (Fin q) (Fin q) ℝ) : Index p q → ℝ :=
  Sum.elim (fun _ ↦ -log S.det/2) (Sum.elim ((-(1:ℝ)/2) • svec (B*S⁻¹*Bᵀ))
    (Sum.elim (B*S⁻¹).vec ((-(1:ℝ)/2) • svec S⁻¹)))

/-- The normalized response marginal of the hierarchy has exactly the stated
coefficient density, including its parameter-independent log constant. -/
theorem exact_evidence {n p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin q) (Fin q) ℝ) (V₀ : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (hS : S.PosDef) (hV : V₀.PosDef)
    (κ : Kernel (V (Fin q × Fin p)) (V (Fin q × Fin n))) [IsMarkovKernel κ]
    (law : ∀ u, κ u = multivariateGaussian (WithLp.toLp 2 (((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ X) *ᵥ u.ofLp)) (S ⊗ₖ V₀)) :
    let R := V₀ + X*M*Xᵀ
    let a := -(n:ℝ)*q*log (2*π)/2 - q*log R.det/2
    ((multivariateGaussian (WithLp.toLp 2 B.vec) (S ⊗ₖ M)) ⊗ₘ κ).map Prod.snd =
      volume.withDensity (fun y : V (Fin q × Fin n) ↦ let Y := Matrix.of (fun i j ↦ y (j,i))
        ENNReal.ofReal (exp (coefficients Y X R ⬝ᵥ features B S + a))) := by
  intro R a
  have hr : R.PosDef := MatrixNormal.row_covariance_pos X hV hM.posSemidef
  rw [matrix_marginal B X M S V₀ hM hS hV κ law,matrix_density _ R S hr hS]
  congr 1
  funext y
  let Y := Matrix.of (fun (i : Fin n) (j : Fin q) ↦ y (j,i))
  have tr := evidence_blocks Y X B R⁻¹ S⁻¹ (by simpa [IsSymm] using hr.inv.isHermitian.eq)
    (by simpa [IsSymm] using hS.inv.isHermitian.eq)
  change ENNReal.ofReal (exp (-(trace ((Y-X*B)ᵀ*R⁻¹*(Y-X*B)*S⁻¹) + _ + _ + _)/2)) = _
  simp only [coefficients,features,sumElim_dotProduct_sumElim,dotProduct_smul,smul_eq_mul]
  change ENNReal.ofReal (exp _) = ENNReal.ofReal (exp ((_ ⬝ᵥ _) + _ + a))
  have unit (c d : ℝ) : (fun _ : Unit ↦ c) ⬝ᵥ (fun _ ↦ d) = c*d := by simp [dotProduct]
  rw [unit]
  dsimp only [a]
  apply congrArg ENNReal.ofReal
  apply congrArg exp
  dsimp only [Y] at tr
  linarith only [tr]

/-- A constant and the full packed feature family are linearly independent
on the domain of the model whenever there is at least one response coordinate. -/
theorem feature_independence {p q : ℕ} [Nonempty (Fin q)] (a : ℝ) (c : Index p q → ℝ)
    (rel : ∀ (B : Matrix (Fin p) (Fin q) ℝ) (S : Matrix (Fin q) (Fin q) ℝ), S.PosDef →
      a + c ⬝ᵥ features B S = 0) : a = 0 ∧ c = 0 := by
  let d := c (Sum.inl ())
  let x := fun i ↦ c (.inr (.inl i))
  let y := fun i ↦ c (.inr (.inr (.inl i)))
  let z := fun i ↦ c (.inr (.inr (.inr i)))
  let A := unpack x
  let C := Matrix.of (fun (i : Fin p) (j : Fin q) ↦ y (j,i))
  let F := unpack z
  have ha : A.IsSymm := unpack_symm x
  have hf : F.IsSymm := unpack_symm z
  have dec : c = Sum.elim (fun _ ↦ d) (Sum.elim x (Sum.elim y z)) := by
    funext i; rcases i with i | i | i | i <;> rfl
  have inv (W : Matrix (Fin q) (Fin q) ℝ) (hw : W.PosDef) : W⁻¹⁻¹ = W :=
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hw.det_pos.ne')
  have linear (B : Matrix (Fin p) (Fin q) ℝ) (W : Matrix (Fin q) (Fin q) ℝ) (hw : W.PosDef) :
      -2*a + (-d)*log W.det + trace (A*(B*W*Bᵀ)) + trace (((-2:ℝ) • C)ᵀ*B*W) + trace (F*W) = 0 := by
    have e := rel B W⁻¹ hw.inv
    rw [dec] at e
    have logInv : log W⁻¹.det = -log W.det := by rw [det_nonsing_inv,Ring.inverse_eq_inv,log_inv]
    simp only [features,sumElim_dotProduct_sumElim,dotProduct_smul,smul_eq_mul,inv W hw,logInv,neg_neg] at e
    have unit : (fun _ : Unit ↦ d) ⬝ᵥ (fun _ ↦ log W.det/2) = d*(log W.det/2) := by simp [dotProduct]
    rw [unit,← svec_unpack x,← svec_unpack z,show y = C.vec from rfl,vec_dotProduct_vec] at e
    have sym : W.IsSymm := by simpa [IsSymm] using hw.isHermitian.eq
    have bs : (B*W*Bᵀ).IsSymm := by simp [IsSymm,transpose_mul,sym.eq,Matrix.mul_assoc]
    rw [svec_dot _ _ ha bs,svec_dot _ _ hf sym,ha.eq,hf.eq] at e
    simp only [transpose_smul,smul_mul,trace_smul,smul_eq_mul,Matrix.mul_assoc] at e ⊢
    linarith only [e]
  obtain ⟨za,zd,zA,zC,zF⟩ := MatrixNormal.basis_relation (-2*a) (-d) A ((-2:ℝ) • C) F ha hf linear
  have xx : x = 0 := by rw [← svec_unpack x,show unpack x = 0 from zA]; funext i; simp [svec]
  have zz : z = 0 := by rw [← svec_unpack z,show unpack z = 0 from zF]; funext i; simp [svec]
  have yy : y = 0 := by
    have cc : C = 0 := (smul_eq_zero.mp zC).resolve_left (by norm_num)
    change C.vec = 0; simp [cc]
  refine ⟨by linarith,?_⟩
  rw [dec,xx,zz,yy,neg_eq_zero.mp zd]
  funext i; rcases i with i | i | i | i <;> rfl

end Camel.MatrixMarginal
