module

public import CamelVerify.ShiftDistance
public import Mathlib.Probability.Moments.MGFAnalytic

/-! Fourth moments of centered Gaussian linear and quadratic forms. -/
@[expose] public section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped NNReal ENNReal
namespace Camel.GaussianFourth

/-- The fourth moment includes the zero-variance Gaussian. -/
theorem scalar_fourth (v : ℝ≥0) : (∫ x, x^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := by
  let F := fun t : ℝ ↦ exp ((v:ℝ)*t^2/2)
  have dF (t : ℝ) : HasDerivAt F (v*t*F t) t := by
    have h := ((((hasDerivAt_id t).pow 2).const_mul (v:ℝ)).div_const 2).exp
    convert h using 1 <;> dsimp [F] <;> ring
  let d1 := fun t : ℝ ↦ v*t*F t
  let d2 := fun t : ℝ ↦ (v + (v:ℝ)^2*t^2)*F t
  let d3 := fun t : ℝ ↦ (3*(v:ℝ)^2*t+(v:ℝ)^3*t^3)*F t
  have d₁ t : HasDerivAt d1 (d2 t) t := by
    convert (((hasDerivAt_id t).const_mul (v:ℝ)).mul (dF t)) using 1 <;> first | rfl | (dsimp [d1,d2]; ring)
  have d₂ t : HasDerivAt d2 (d3 t) t := by
    convert (((((hasDerivAt_id t).pow 2).const_mul ((v:ℝ)^2)).const_add (v:ℝ)).mul (dF t)) using 1 <;> first | rfl | (dsimp [d2,d3]; ring)
  have d₃ : HasDerivAt d3 (3*(v:ℝ)^2) 0 := by
    have h := ((((hasDerivAt_id (0:ℝ)).const_mul (3*(v:ℝ)^2)).add
      (((hasDerivAt_id (0:ℝ)).pow 3).const_mul ((v:ℝ)^3))).mul (dF 0))
    convert h using 1 <;> first | rfl | simp [F]
  have mg : mgf id (gaussianReal 0 v) = F := by ext t; simp [mgf_id_gaussianReal,F]
  have moment := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) 4
  rw [mg] at moment
  have dif1 : deriv F = d1 := funext fun t ↦ (dF t).deriv
  have dif2 : deriv d1 = d2 := funext fun t ↦ (d₁ t).deriv
  have dif3 : deriv d2 = d3 := funext fun t ↦ (d₂ t).deriv
  simpa [iteratedDeriv_succ,dif1,dif2,dif3,d₃.deriv] using moment.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι
noncomputable def proj (u : V) : V → ℝ := innerSL ℝ u
noncomputable def bil (K : Matrix ι ι ℝ) (u v : V) := u.ofLp ⬝ᵥ (K *ᵥ v.ofLp)

/-- Moments of arbitrary projections of one joint Gaussian. -/
theorem direction_fourth (K : Matrix ι ι ℝ) (hk : K.PosSemidef) (u : V) :
    (∫ y, (proj u y)^4 ∂multivariateGaussian 0 K) = 3*(bil K u u)^2 := by
  let N := multivariateGaussian (0 : V) K
  have law := ShiftDistance.projection (0 : V) u K hk
  have q : 0 ≤ bil K u u := by simpa [bil] using hk.dotProduct_mulVec_nonneg u.ofLp
  change 0 ≤ u.ofLp ⬝ᵥ (K *ᵥ u.ofLp) at q
  have eqn := integral_map (μ := N) (innerSL ℝ u).measurable.aemeasurable
    (f := fun x : ℝ ↦ x^4) (by fun_prop)
  rw [show N.map (innerSL ℝ u) = _ from law,map_zero,scalar_fourth,Real.coe_toNNReal _ q] at eqn
  exact eqn.symm

private theorem int_four (K : Matrix ι ι ℝ) (u : V) : Integrable (fun y ↦ (proj u y)^4) (multivariateGaussian 0 K) := by
  have m : MemLp (proj u) 4 (multivariateGaussian 0 K) :=
    (IsGaussian.memLp_id _ 4 (by norm_num)).const_inner u
  simpa [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using m.integrable_norm_pow' (p := 4)

omit [DecidableEq ι] in
private theorem symmetric (K : Matrix ι ι ℝ) (hk : K.PosSemidef) (u v : V) : bil K v u = bil K u v := by
  have sym : K.IsSymm := by simpa [IsSymm] using hk.isHermitian.eq
  exact sym.dotProduct_mulVec_comm

/-- Two-direction fourth Gaussian moment, by polarizing the one-dimensional fourth moment. -/
theorem square_pair (K : Matrix ι ι ℝ) (hk : K.PosSemidef) (u v : V) :
    let N := multivariateGaussian (0 : V) K
    let f := fun y ↦ (proj u y)^2*(proj v y)^2
    Integrable f N ∧ (∫ y, f y ∂N) = bil K u u * bil K v v + 2*(bil K u v)^2 := by
  intro N f
  let m := fun (u : V) (y : V) ↦ (proj u y)^4
  have p (y : V) : 12*f y = m (u+v) y + m (u-v) y - 2*m u y - 2*m v y := by
    dsimp [f,m,proj]
    simp only [innerSL_apply_apply,inner_add_left,inner_sub_left]
    ring
  have ia := int_four K (u+v)
  have ib := int_four K (u-v)
  have ic := (int_four K u).const_mul (2:ℝ)
  have id := (int_four K v).const_mul (2:ℝ)
  have i : Integrable (fun y ↦ 12*f y) N := by
    simp_rw [p]
    exact ((ia.add ib).sub ic).sub id
  have eqn : 12*(∫ y, f y ∂N) =
      (∫ y, m (u+v) y ∂N) + (∫ y, m (u-v) y ∂N) -
      2*(∫ y, m u y ∂N) - 2*(∫ y, m v y ∂N) := by
    rw [← integral_const_mul]; simp_rw [p]
    dsimp only [m,N]
    erw [integral_sub ((ia.add ib).sub ic) id,integral_sub (ia.add ib) ic,integral_add ia ib,
      integral_const_mul,integral_const_mul]
  dsimp only [m,N] at eqn
  simp_rw [direction_fourth K hk] at eqn
  have sym := symmetric K hk u v
  simp only [bil,WithLp.ofLp_add,WithLp.ofLp_sub,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub] at eqn sym ⊢
  rw [sym] at eqn
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (12:ℝ) ≠ 0)) f).mp i,?_⟩
  linarith only [eqn]

/-- Isserlis' four-factor formula for any four real linear projections of
one centered Gaussian, with arbitrary positive semidefinite covariance. -/
theorem wick_four (K : Matrix ι ι ℝ) (hk : K.PosSemidef) (u v w z : V) :
    let N := multivariateGaussian (0 : V) K
    let f := fun y ↦ proj u y * proj v y * (proj w y * proj z y)
    Integrable f N ∧ (∫ y, f y ∂N) =
      bil K u v * bil K w z + bil K u w * bil K v z + bil K u z * bil K v w := by
  intro N f
  let h := fun (a b : V) y ↦ (proj a y)^2*(proj b y)^2
  have pair (a b : V) : Integrable (h a b) N ∧
      (∫ y, h a b y ∂N) = bil K a a * bil K b b + 2*(bil K a b)^2 := square_pair K hk a b
  let A := h (u+v) (w+z)
  let B := h (u+v) (w-z)
  let C := h (u-v) (w+z)
  let D := h (u-v) (w-z)
  have ia : Integrable A N := (pair _ _).1
  have ib : Integrable B N := (pair _ _).1
  have ic : Integrable C N := (pair _ _).1
  have id : Integrable D N := (pair _ _).1
  have e : (fun y ↦ 16*f y) = A-B-C+D := by
    funext y
    simp only [A,B,C,D,h,f,proj,Pi.add_apply,Pi.sub_apply,innerSL_apply_apply,inner_add_left,inner_sub_left]
    ring
  have integ : Integrable (fun y ↦ 16*f y) N := e ▸ ((ia.sub ib).sub ic).add id
  have eqn : 16*(∫ y, f y ∂N) =
      (∫ y, A y ∂N) - (∫ y, B y ∂N) - (∫ y, C y ∂N) + (∫ y, D y ∂N) := by
    rw [← integral_const_mul,e,integral_add' ((ia.sub ib).sub ic) id,
      integral_sub' (ia.sub ib) ic,integral_sub' ia ib]
  dsimp only [A,B,C,D] at eqn
  simp_rw [(pair _ _).2] at eqn
  have sym₁ := symmetric K hk u v
  have sym₂ := symmetric K hk w z
  simp only [bil,WithLp.ofLp_add,WithLp.ofLp_sub,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub] at eqn sym₁ sym₂ ⊢
  rw [sym₁,sym₂] at eqn
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (16:ℝ) ≠ 0)) f).mp integ,?_⟩
  linarith only [eqn]

/-- Covariance between entries of the centered Gaussian outer product. -/
theorem coordinate_covariance (K : Matrix ι ι ℝ) (hk : K.PosSemidef) (i j k l : ι) :
    let N := multivariateGaussian (0 : V) K
    let z := fun (a b : ι) (y : V) ↦ y a * y b
    MemLp (z i j) 2 N ∧ covariance (z i j) (z k l) N = K i k*K j l + K i l*K j k := by
  intro N z
  have m (a : ι) : MemLp (fun y : V ↦ y a) 4 N := (IsGaussian.memLp_id N 4 (by norm_num)).eval_piLp a
  have two (a : ι) : MemLp (fun y : V ↦ y a) 2 N := (IsGaussian.memLp_two_id (μ := N)).eval_piLp a
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
    norm_num [ENNReal.toReal_add]⟩
  have mm (a b : ι) : MemLp (z a b) 2 N := (m a).fun_mul (m b)
  have zero (a : ι) : (∫ y, y a ∂N) = 0 := by
    have e := (EuclideanSpace.proj a : V →L[ℝ] ℝ).integral_comp_comm (φ := id) (μ := N) IsGaussian.integrable_id
    simpa [N] using e
  have second (a b : ι) : (∫ y, z a b y ∂N) = K a b := by
    have cv := covariance_eval_multivariateGaussian (μ := (0 : V)) hk a b
    change covariance (fun y : V ↦ y a) (fun y ↦ y b) N = K a b at cv
    rw [covariance_eq_sub (two a) (two b),zero,zero_mul,sub_zero] at cv
    exact cv
  let e := EuclideanSpace.basisFun ι ℝ
  have b (a b : ι) : bil K (e a) (e b) = K a b := by simp [bil,e,EuclideanSpace.basisFun_apply]
  have g (a : ι) (y : V) : proj (e a) y = y a := by
    simp [proj,e,innerSL_apply_apply,EuclideanSpace.inner_single_left]
  have w := (wick_four K hk (e i) (e j) (e k) (e l)).2
  simp only [g,b] at w
  refine ⟨mm _ _,?_⟩
  rw [covariance_eq_sub (mm _ _) (mm _ _),second,second]
  change (∫ y, (y i*y j)*(y k*y l) ∂N) - _ = _
  rw [w]; ring

omit [DecidableEq ι] in
private theorem quadratic_sum (M : Matrix ι ι ℝ) (y : V) : y.ofLp ⬝ᵥ (M *ᵥ y.ofLp) =
    ∑ s : ι × ι, M s.1 s.2*(y s.1*y s.2) := by
    simp only [Fintype.sum_prod_type,dotProduct,mulVec,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _; ring

theorem quadratic_mem (K M : Matrix ι ι ℝ) (hk : K.PosSemidef) :
    MemLp (fun y : V ↦ y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) 2 (multivariateGaussian 0 K) := by
  simp_rw [quadratic_sum]
  exact memLp_finsetSum _ fun s _ ↦ ((coordinate_covariance K hk s.1 s.2 s.1 s.2).1).const_mul _

/-- The Gaussian quadratic-form covariance used in the Fisher covariance block.
Both matrices are symmetric in the manuscript. Symmetry of B alone suffices. -/
theorem quadratic_covariance (K A B : Matrix ι ι ℝ) (hk : K.PosSemidef) (hb : B.IsSymm) :
    covariance (fun y : V ↦ y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) (fun y : V ↦ y.ofLp ⬝ᵥ (B *ᵥ y.ofLp))
      (multivariateGaussian 0 K) = 2*trace (A*K*B*K) := by
  let N := multivariateGaussian (0 : V) K
  let term := fun (M : Matrix ι ι ℝ) (s : ι × ι) (y : V) ↦ M s.1 s.2*(y s.1*y s.2)
  have expr (M : Matrix ι ι ℝ) (y : V) : y.ofLp ⬝ᵥ (M *ᵥ y.ofLp) = ∑ s, term M s y := quadratic_sum M y
  have mem (M : Matrix ι ι ℝ) (s : ι × ι) : MemLp (term M s) 2 N :=
    ((coordinate_covariance K hk s.1 s.2 s.1 s.2).1).const_mul _
  simp_rw [expr]
  rw [covariance_fun_sum_fun_sum (mem A) (mem B)]
  have coords (s t : ι × ι) : covariance (term A s) (term B t) N =
      A s.1 s.2 * (B t.1 t.2 * (K s.1 t.1*K s.2 t.2 + K s.1 t.2*K s.2 t.1)) := by
    dsimp [term]; rw [covariance_const_mul_left,covariance_const_mul_right,(coordinate_covariance K hk ..).2]
  simp_rw [coords,Fintype.sum_prod_type]
  have sym : K.IsSymm := by simpa [IsSymm] using hk.isHermitian.eq
  let t := fun i j k l ↦ A i j * (K j k * (B k l * K l i))
  have swap (i j : ι) :
      (∑ k, ∑ l, A i j*(B k l*(K i k*K j l+K i l*K j k))) = 2 * ∑ k, ∑ l, t i j k l := by
    have single (k l) : A i j*(B k l*(K i k*K j l+K i l*K j k)) = t i j l k + t i j k l := by
      dsimp [t]
      rw [hb.apply k l,sym.apply i k,sym.apply i l]; ring
    simp_rw [single,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun k l ↦ t i j l k)]
    ring
  simp_rw [swap,← Finset.mul_sum]
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  change 2*(∑ i, ∑ j, ∑ k, ∑ l, t i j k l) = 2*(∑ i, (A*(K*(B*K))) i i)
  simp only [Matrix.mul_apply,Finset.mul_sum,t]

/-- A centered Gaussian linear statistic is uncorrelated with every quadratic
form. Reflection proves the odd-moment cancellation in arbitrary dimension. -/
theorem linear_quadratic (K M : Matrix ι ι ℝ) (hk : K.PosSemidef) (u : V) :
    covariance (proj u) (fun y : V ↦ y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) (multivariateGaussian 0 K) = 0 := by
  let N := multivariateGaussian (0 : V) K
  let q := fun y : V ↦ y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)
  let f := fun y ↦ proj u y * q y
  have h : MemLp (proj u) 2 N := IsGaussian.memLp_two_id.const_inner u
  have zero := (innerSL ℝ u).integral_comp_comm (φ := id) (μ := N) IsGaussian.integrable_id
  simp only [id_eq,N,integral_id_multivariateGaussian,map_zero] at zero
  change (∫ x, proj u x ∂N) = 0 at zero
  rw [covariance_eq_sub h (quadratic_mem K M hk),zero,zero_mul,sub_zero]
  have flip : N.map (fun y : V ↦ -y) = N := by
    apply Measure.ext_of_charFun
    funext t
    have reflect : charFun (N.map (fun y : V ↦ -y)) t = charFun N (-t) := by
      simp [charFun_apply,integral_map (measurable_neg.aemeasurable) (by fun_prop : AEStronglyMeasurable
        (fun x : V ↦ Complex.exp ((inner ℝ x t : ℂ)*Complex.I)) (N.map (fun y : V ↦ -y)))]
    rw [reflect]; simp [N,charFun_multivariateGaussian hk,mulVec_neg,dotProduct_neg]
  have mf : Measurable f := by dsimp [f,q,proj,dotProduct,mulVec]; fun_prop
  have e := integral_map (μ := N) (f := f) (φ := fun y : V ↦ -y) measurable_neg.aemeasurable mf.aestronglyMeasurable
  rw [flip] at e
  have odd (y : V) : f (-y) = -f y := by simp [f,q,proj,WithLp.ofLp_neg,mulVec_neg,dotProduct_neg]
  simp_rw [odd,integral_neg] at e
  change (∫ y, f y ∂N) = 0
  linarith only [e]

/-- Covariance blocks of the manuscript's displayed conditional score expressions.
Here the mean direction v represents a physical mean increment such as Xb.
The separate differentiation claim identifies these expressions as likelihood scores. -/
theorem score_blocks (K R S : Matrix ι ι ℝ) (hk : K.PosDef) (hs : S.IsSymm) (v w : V) :
    let N := multivariateGaussian (0 : V) K
    let lin := fun (b : V) ↦ proj (WithLp.toLp 2 (K⁻¹ *ᵥ b.ofLp))
    let score := fun (A : Matrix ι ι ℝ) (y : V) ↦
      (y.ofLp ⬝ᵥ ((K⁻¹*A*K⁻¹) *ᵥ y.ofLp) - trace (K⁻¹*A))/2
    covariance (lin v) (lin w) N = v.ofLp ⬝ᵥ (K⁻¹ *ᵥ w.ofLp) ∧
    covariance (lin v) (score R) N = 0 ∧
    covariance (score R) (score S) N = trace (K⁻¹*R*K⁻¹*S)/2 := by
  intro N lin score
  have unit := isUnit_iff_ne_zero.mpr hk.det_pos.ne'
  have sym : K⁻¹.IsSymm := by simpa [IsSymm] using hk.inv.isHermitian.eq
  have b (A : Matrix ι ι ℝ) := (quadratic_mem K (K⁻¹*A*K⁻¹) hk.posSemidef).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  refine ⟨?_,?_,?_⟩
  · rw [show covariance (lin v) (lin w) N = covarianceBilin N (WithLp.toLp 2 (K⁻¹ *ᵥ v.ofLp)) (WithLp.toLp 2 (K⁻¹ *ᵥ w.ofLp)) from
        (covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id ..).symm,covarianceBilin_multivariateGaussian hk.posSemidef]
    change (K⁻¹ *ᵥ v.ofLp) ⬝ᵥ (K *ᵥ (K⁻¹ *ᵥ w.ofLp)) = _
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ unit,one_mulVec,dotProduct_comm,sym.dotProduct_mulVec_comm]
  · dsimp only [score]
    rw [covariance_fun_div_right,covariance_sub_const_right (b R),linear_quadratic _ _ hk.posSemidef,zero_div]
  · have symS : (K⁻¹*S*K⁻¹).IsSymm := by simp [IsSymm,transpose_mul,sym.eq,hs.eq,Matrix.mul_assoc]
    dsimp only [score]
    rw [covariance_fun_div_left,covariance_fun_div_right,covariance_sub_const_right (b S),covariance_sub_const_left (b R),
      quadratic_covariance _ _ _ hk.posSemidef symS]
    have cancel (A : Matrix ι ι ℝ) : K⁻¹*A*K⁻¹*K = K⁻¹*A := by rw [Matrix.mul_assoc (K⁻¹*A),Matrix.nonsing_inv_mul _ unit,mul_one]
    rw [cancel R,Matrix.mul_assoc (K⁻¹*R),cancel S]
    simp [Matrix.mul_assoc]

end Camel.GaussianFourth
