module

public import CamelVerify.Spectral
public import CamelVerify.Rates
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-! Derivatives of the normalized rectangular Chebyshev dictionary in physical coordinates. -/

@[expose] public section

open Real Polynomial.Chebyshev Filter
open scoped BigOperators

namespace Camel.Dictionary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- The derivatives of the single normalized Chebyshev factor, including order zero. -/
noncomputable def factor (n r : ℕ) (x : ℝ) : ℝ :=
  Spectral.scale n * ((Polynomial.derivative^[r]) (T ℝ n)).eval x

private theorem factor_deriv (n r : ℕ) (x : ℝ) :
    HasDerivAt (factor n r) (factor n (r + 1) x) x := by
  change HasDerivAt (fun y ↦ Spectral.scale n * ((Polynomial.derivative^[r]) (T ℝ n)).eval y)
    (Spectral.scale n * ((Polynomial.derivative^[r + 1]) (T ℝ n)).eval x) x
  rw [Function.iterate_succ_apply']
  exact (Polynomial.hasDerivAt _ x).const_mul _

theorem factor_bound {n m r : ℕ} (hn : n ≤ m) (hr : r ≤ 2) {x : ℝ} (hx : |x| ≤ 1) :
    ‖factor n r x‖ ≤ 2 * ((m : ℝ) + 1) ^ (2 * r) := by
  have hs : |Spectral.scale n| ≤ 2 := by
    by_cases h : n = 0
    · simp [Spectral.scale, h]
    · simp [Spectral.scale, h, abs_of_nonneg (sqrt_nonneg _)]
  have hnm : (n : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show n ≤ m + 1 by omega)
  have h₁ := abs_iterate_derivative_T_real_le (n : ℤ) 1 hx
  have h₂ := abs_iterate_derivative_T_real_le (n : ℤ) 2 hx
  have hval := iterate_derivative_T_eval_one (R := ℝ) (n : ℤ) 2
  norm_num [Finset.prod_range_succ] at hval
  rw [factor, Real.norm_eq_abs, abs_mul]
  apply mul_le_mul hs _ (abs_nonneg _) (by norm_num)
  interval_cases r
  · simpa using abs_eval_T_real_le_one (n : ℤ) hx
  · simp only [Function.iterate_one, derivative_T_eval_one, Int.cast_natCast] at h₁
    exact h₁.trans (by norm_num; gcongr)
  · have hfour : (n : ℝ) ^ 4 ≤ ((m : ℝ) + 1) ^ 4 := by gcongr
    norm_num at h₂ ⊢
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) ^ 2)]

/-- A fixed affine normalization has component x ↦ Lᵢ x + bᵢ. -/
noncomputable def partialTensor (k r : Fin d → ℕ) (L : Fin d → V →L[ℝ] ℝ)
    (b : Fin d → ℝ) (x : V) : ℝ := ∏ i, factor (k i) (r i) (L i x + b i)

theorem partialTensor_zero (k : Fin d → ℕ) (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (x : V) :
    partialTensor k 0 L b x = Spectral.tensor k (fun i ↦ L i x + b i) := rfl

private def bump (r : Fin d → ℕ) (i j : Fin d) := r j + if j = i then 1 else 0

private theorem bump_total (r : Fin d → ℕ) (i : Fin d) :
    ∑ j, bump r i j = (∑ j, r j) + 1 := by simp [bump, Finset.sum_add_distrib]

private theorem partial_deriv (k r : Fin d → ℕ) (L : Fin d → V →L[ℝ] ℝ)
    (b : Fin d → ℝ) (x : V) :
    HasFDerivAt (partialTensor k r L b)
      (∑ i, partialTensor k (bump r i) L b x • L i) x := by
  let g (i : Fin d) (y : V) := factor (k i) (r i) (L i y + b i)
  have hg (i : Fin d) : HasFDerivAt (g i)
      (factor (k i) (r i + 1) (L i x + b i) • L i) x :=
    (factor_deriv _ _ _).comp_hasFDerivAt x ((L i).hasFDerivAt.add_const (b i))
  apply (HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ ↦ hg i)).congr_fderiv
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  unfold partialTensor
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [bump]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [g, (Finset.mem_erase.mp hj).1]

private theorem partial_bound {m : ℕ} {k r : Fin d → ℕ} (hk : ∀ i, k i ≤ m)
    (hr : (∑ i, r i) ≤ 2) (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ)
    {x : V} (hx : ∀ i, |L i x + b i| ≤ 1) :
    ‖partialTensor k r L b x‖ ≤ 2 ^ d * ((m : ℝ) + 1) ^ (2 * ∑ i, r i) := by
  apply (Finset.norm_prod_le _ _).trans
  calc _ ≤ ∏ i, (2 * ((m : ℝ) + 1) ^ (2 * r i)) := by
          apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          exact fun i _ ↦ factor_bound (hk i)
            ((Finset.single_le_sum (f := r) (by simp) (Finset.mem_univ i)).trans hr) (hx i)
       _ = _ := by simp [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

/-- The sum of the norms of the component linear maps is fixed by the parameter rectangle. -/
noncomputable def slopeSum (L : Fin d → V →L[ℝ] ℝ) : ℝ := ∑ i, ‖L i‖

private theorem partial_deriv_bound {m : ℕ} {k r : Fin d → ℕ} (hk : ∀ i, k i ≤ m)
    (hr : (∑ i, r i) + 1 ≤ 2) (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ)
    {x : V} (hx : ∀ i, |L i x + b i| ≤ 1) :
    ‖fderiv ℝ (partialTensor k r L b) x‖ ≤
      (2 ^ d * ((m : ℝ) + 1) ^ (2 * ((∑ i, r i) + 1))) * slopeSum L := by
  rw [(partial_deriv k r L b x).fderiv, slopeSum, Finset.mul_sum]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum _)
  intro i _
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [bump_total] using partial_bound (r := bump r i) hk (by rwa [bump_total]) L b hx

theorem tensor_second_bound {m : ℕ} {k : Fin d → ℕ} (hk : ∀ i, k i ≤ m)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) {x : V} (hx : ∀ i, |L i x + b i| ≤ 1) :
    ‖fderiv ℝ (fderiv ℝ (partialTensor k 0 L b)) x‖ ≤
      ((2 ^ d * ((m : ℝ) + 1) ^ 4) * slopeSum L) * slopeSum L := by
  have form : fderiv ℝ (partialTensor k 0 L b) =
      fun y ↦ ∑ i, partialTensor k (bump 0 i) L b y • L i :=
    funext fun y ↦ (partial_deriv k 0 L b y).fderiv
  have dh (i : Fin d) :=
    (partial_deriv k (bump 0 i) L b x).differentiableAt.hasFDerivAt.smul_const (L i)
  rw [form, (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ dh i)).fderiv]
  conv_rhs => rw [slopeSum, Finset.mul_sum]
  apply (norm_sum_le Finset.univ
    (fun i ↦ (fderiv ℝ (partialTensor k (bump 0 i) L b) x).smulRight (L i))).trans
  apply Finset.sum_le_sum
  intro i _
  rw [ContinuousLinearMap.norm_smulRight_apply]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa [bump_total, slopeSum] using
    partial_deriv_bound (r := bump 0 i) hk (by simp [bump_total]) L b hx


/-- The evaluator is the dot product with the tensor features, with Euclidean coefficient norm. -/
noncomputable def evaluate {K : ℕ} (idx : Fin K → Fin d → ℕ) (L : Fin d → V →L[ℝ] ℝ)
    (b : Fin d → ℝ) (x : V) : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ :=
  ∑ k, partialTensor (idx k) 0 L b x • EuclideanSpace.proj k

theorem evaluate_apply {K : ℕ} (idx : Fin K → Fin d → ℕ) (L : Fin d → V →L[ℝ] ℝ)
    (b : Fin d → ℝ) (x : V) (c : EuclideanSpace ℝ (Fin K)) :
    evaluate idx L b x c = ∑ k, c k • Spectral.tensor (idx k) (fun i ↦ L i x + b i) := by
  simp only [evaluate, sum_apply, smul_apply, partialTensor_zero, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ (c k)

theorem evaluate_differentiable {K : ℕ} (idx : Fin K → Fin d → ℕ)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (x : V) : DifferentiableAt ℝ (evaluate idx L b) x :=
  (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦
    (partial_deriv (idx k) 0 L b x).smul_const (EuclideanSpace.proj k))).differentiableAt

private theorem weighted_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : ℕ} (c : EuclideanSpace ℝ (Fin K)) (v : Fin K → W) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i, ‖v i‖ ≤ M) : ‖∑ i, c i • v i‖ ≤ (√(K : ℝ) * ‖c‖) * M := by
  have cs : ∑ i, ‖c i‖ ≤ √(K : ℝ) * ‖c‖ := by
    simpa [EuclideanSpace.norm_eq] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin K ↦ (1:ℝ)) (fun i ↦ ‖c i‖)
  calc _ ≤ ∑ i, ‖c i • v i‖ := norm_sum_le _ _
       _ ≤ ∑ i, ‖c i‖ * M := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)
       _ = _ * M := (Finset.sum_mul _ _ _).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right cs hM

private theorem expansion_deriv {K : ℕ} (idx : Fin K → Fin d → ℕ) (L : Fin d → V →L[ℝ] ℝ)
    (b : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin K)) (x : V) :
    fderiv ℝ (fun y ↦ evaluate idx L b y c) x =
      ∑ k, c k • fderiv ℝ (partialTensor (idx k) 0 L b) x := by
  have form : (fun y ↦ evaluate idx L b y c) =
      fun y ↦ ∑ k, c k • partialTensor (idx k) 0 L b y := by
    funext y
    simpa only [partialTensor_zero] using evaluate_apply idx L b y c
  rw [form]
  exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦
    (partial_deriv (idx k) 0 L b x).differentiableAt.hasFDerivAt.fun_const_smul (c k))).fderiv

private theorem expansion_second {K : ℕ} (idx : Fin K → Fin d → ℕ) (L : Fin d → V →L[ℝ] ℝ)
    (b : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin K)) (x : V) :
    fderiv ℝ (fderiv ℝ (fun y ↦ evaluate idx L b y c)) x =
      ∑ k, c k • fderiv ℝ (fderiv ℝ (partialTensor (idx k) 0 L b)) x := by
  have hdd (k : Fin K) : DifferentiableAt ℝ (fderiv ℝ (partialTensor (idx k) 0 L b)) x := by
    rw [show fderiv ℝ (partialTensor (idx k) 0 L b) =
      fun y ↦ ∑ i, partialTensor (idx k) (bump 0 i) L b y • L i from
        funext fun y ↦ (partial_deriv (idx k) 0 L b y).fderiv]
    exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (partial_deriv (idx k) (bump 0 i) L b x).smul_const (L i))).differentiableAt
  rw [funext (expansion_deriv idx L b c)]
  exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦
    (hdd k).hasFDerivAt.fun_const_smul (c k))).fderiv

/-- Bounds of orders zero through two for the actual scalar dictionary expansion, including
mixed second derivatives and the full operator norm on the physical parameter space. -/
theorem evaluate_bounds {K m : ℕ} (idx : Fin K → Fin d → ℕ) (hk : ∀ k i, idx k i ≤ m)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) {x : V} (hx : ∀ i, |L i x + b i| ≤ 1)
    (c : EuclideanSpace ℝ (Fin K)) :
    let f := fun y ↦ evaluate idx L b y c
    let z := (m : ℝ) + 1
    let w := √(K : ℝ) * ‖c‖
    ‖f x‖ ≤ w * 2 ^ d ∧
    ‖fderiv ℝ f x‖ ≤ w * ((2 ^ d * z ^ 2) * slopeSum L) ∧
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ w * (((2 ^ d * z ^ 4) * slopeSum L) * slopeSum L) := by
  have hS : 0 ≤ slopeSum L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · change ‖evaluate idx L b x c‖ ≤ _
    rw [evaluate_apply]
    apply weighted_bound c _ (by positivity)
    intro k
    simpa only [partialTensor_zero, Pi.zero_apply, Finset.sum_const_zero, mul_zero,
      pow_zero, mul_one] using partial_bound (r := 0) (hk k) (by simp) L b hx
  · rw [expansion_deriv]
    apply weighted_bound c _ (by positivity)
    intro k
    simpa using partial_deriv_bound (r := 0) (hk k) (by simp) L b hx
  · rw [expansion_second]
    exact weighted_bound c (fun k ↦ fderiv ℝ (fderiv ℝ (partialTensor (idx k) 0 L b)) x)
      (by positivity) (fun k ↦ tensor_second_bound (hk k) L b hx)

theorem evaluate_fderiv_bound {K m : ℕ} (idx : Fin K → Fin d → ℕ) (hk : ∀ k i, idx k i ≤ m)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) {x : V} (hx : ∀ i, |L i x + b i| ≤ 1) :
    ‖(fderiv ℝ (evaluate idx L b) x).flip‖ ≤
      √(K : ℝ) * ((2 ^ d * ((m : ℝ) + 1) ^ 2) * slopeSum L) := by
  have hS : 0 ≤ slopeSum L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro c
  have h := ((evaluate_differentiable idx L b x).hasFDerivAt.clm_apply
    (hasFDerivAt_const c x)).fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add] at h
  rw [← h]
  exact (evaluate_bounds idx hk L b hx c).2.1.trans_eq (by ring)

/-- Enumerate precisely the nonconstant members of the rectangular dictionary. -/
abbrev Index (d m : ℕ) := {k : Fin d → Fin (m + 1) // k ≠ 0}

theorem index_card (d m : ℕ) : Fintype.card (Index d m) = (m + 1) ^ d - 1 := by
  classical
  unfold Index
  rw [Fintype.card_subtype_compl (fun k : Fin d → Fin (m + 1) ↦ k = 0),
    Fintype.card_subtype_eq]
  simp

noncomputable def index (d m : ℕ) (j : Fin (Fintype.card (Index d m))) (i : Fin d) : ℕ :=
  ((Fintype.equivFin (Index d m)).symm j).val i

theorem index_injective (d m : ℕ) : Function.Injective (index d m) := by
  intro i j h
  apply (Fintype.equivFin (Index d m)).symm.injective
  apply Subtype.ext
  funext k
  exact Fin.ext (congrFun h k)

theorem index_ne_zero (d m : ℕ) (j : Fin (Fintype.card (Index d m))) : index d m j ≠ 0 := by
  intro h
  apply ((Fintype.equivFin (Index d m)).symm j).property
  funext i
  exact Fin.ext (congrFun h i)

private theorem index_le (d m : ℕ) (j : Fin (Fintype.card (Index d m))) (i : Fin d) :
    index d m j i ≤ m := Nat.le_of_lt_succ (((Fintype.equivFin (Index d m)).symm j).val i).isLt

private theorem sqrt_card (d m : ℕ) :
    √(Fintype.card (Index d m) : ℝ) ≤ ((m : ℝ) + 1) ^ ((d : ℝ) / 2) := by
  have h : Fintype.card (Index d m) ≤ (m + 1) ^ d := by rw [index_card]; omega
  have h' : (Fintype.card (Index d m) : ℝ) ≤ ((m : ℝ) + 1) ^ d := by exact_mod_cast h
  apply (sqrt_le_sqrt h').trans_eq
  rw [sqrt_eq_rpow, ← rpow_natCast_mul (by positivity)]
  congr 1
  ring

/-- For the actual nonconstant dictionary, the manuscript's exact power d/2+2. -/
theorem rectangular_fderiv_bound (m : ℕ) (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ)
    {x : V} (hx : ∀ i, |L i x + b i| ≤ 1) :
    ‖(fderiv ℝ (evaluate (index d m) L b) x).flip‖ ≤
      (2 ^ d * slopeSum L) * ((m : ℝ) + 1) ^ ((d : ℝ) / 2 + 2) := by
  have hS : 0 ≤ slopeSum L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  apply (evaluate_fderiv_bound _ (index_le d m) L b hx).trans
  calc _ ≤ ((m : ℝ) + 1) ^ ((d : ℝ) / 2) * _ :=
          mul_le_mul_of_nonneg_right (sqrt_card d m) (by positivity)
       _ = _ := by rw [rpow_add (by positivity), rpow_two]; ring

/-- The dictionary hypothesis of the score theorem follows on its actual rounded degree schedule. -/
theorem schedule_bound (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j : ℕ in atTop, ∀ x : V, (∀ i, |L i x + b i| ≤ 1) →
      ‖(fderiv ℝ (evaluate (index d (Rates.degree c j)) L b) x).flip‖ ≤
        A * (log j) ^ ((d : ℝ) / 2 + 2) := by
  let a := (d : ℝ) / 2 + 2
  let U := 2 ^ d * slopeSum L
  have hS : 0 ≤ slopeSum L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hU : 0 ≤ U := by dsimp [U]; positivity
  refine ⟨U * (c + 2) ^ a, by positivity, ?_⟩
  have hlog : Tendsto (fun j : ℕ ↦ log (j : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 1] with j hj
  intro x hx
  have hj' : 0 ≤ log (j : ℝ) := zero_le_one.trans hj
  have hm : (Rates.degree c j : ℝ) + 1 ≤ (c + 2) * log j := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hc hj')
    unfold Rates.degree
    linarith
  apply (rectangular_fderiv_bound _ L b hx).trans
  change U * _ ^ a ≤ _
  calc _ ≤ U * ((c + 2) * log j) ^ a := by gcongr
       _ = _ := by rw [mul_rpow (by positivity) hj']; ring


/-- The three operator growth exponents of the paper, for every coefficient vector. -/
theorem rectangular_bounds (m : ℕ) (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ)
    {x : V} (hx : ∀ i, |L i x + b i| ≤ 1)
    (c : EuclideanSpace ℝ (Fin (Fintype.card (Index d m)))) :
    let f := fun y ↦ evaluate (index d m) L b y c
    let z := (m : ℝ) + 1
    let a := (d : ℝ) / 2
    let C := ‖c‖ * 2 ^ d
    ‖f x‖ ≤ C * z ^ a ∧
    ‖fderiv ℝ f x‖ ≤ C * slopeSum L * z ^ (a + 2) ∧
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C * (slopeSum L) ^ 2 * z ^ (a + 4) := by
  obtain ⟨h₀, h₁, h₂⟩ := evaluate_bounds (index d m) (index_le d m) L b hx c
  have hs := sqrt_card d m
  have hS : 0 ≤ slopeSum L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hz : 0 < (m : ℝ) + 1 := by positivity
  dsimp only
  refine ⟨h₀.trans ?_, h₁.trans ?_, h₂.trans ?_⟩
  · calc _ ≤ (((m : ℝ) + 1) ^ ((d : ℝ) / 2) * ‖c‖) * 2 ^ d := by gcongr
         _ = _ := by ring
  · rw [rpow_add hz, rpow_two]
    calc _ ≤ (((m : ℝ) + 1) ^ ((d : ℝ) / 2) * ‖c‖) *
              ((2 ^ d * ((m : ℝ) + 1) ^ 2) * slopeSum L) := by gcongr
         _ = _ := by ring
  · rw [rpow_add hz, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
    calc _ ≤ (((m : ℝ) + 1) ^ ((d : ℝ) / 2) * ‖c‖) *
              (((2 ^ d * ((m : ℝ) + 1) ^ 4) * slopeSum L) * slopeSum L) := by gcongr
         _ = _ := by ring


/-- Bound for one physical tensor, without summing over the size of a dictionary. -/
theorem tensor_fderiv_bound (k : Fin d → ℕ) (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) {x : V}
    (hx : ∀ i, |L i x + b i| ≤ 1) :
    ‖fderiv ℝ (partialTensor k 0 L b) x‖ ≤
      (2 ^ d * (((Finset.univ.sup k : ℕ) : ℝ) + 1) ^ 2) * slopeSum L := by
  simpa using partial_deriv_bound (r := 0) (m := Finset.univ.sup k)
    (fun i ↦ Finset.le_sup (Finset.mem_univ i)) (by simp) L b hx

theorem tensor_value_bound (k : Fin d → ℕ) (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) {x : V}
    (hx : ∀ i, |L i x + b i| ≤ 1) : ‖partialTensor k 0 L b x‖ ≤ 2 ^ d := by
  simpa using partial_bound (r := 0) (m := Finset.univ.sup k)
    (fun i ↦ Finset.le_sup (Finset.mem_univ i)) (by simp) L b hx

theorem tensor_contDiff_order (q : ℕ) (k : Fin d → ℕ) (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) :
    ContDiff ℝ q (partialTensor k 0 L b) := by
  have h (i : Fin d) : ContDiff ℝ q (fun t : ℝ ↦ (T ℝ (k i)).eval t) := by
    simpa using (T ℝ (k i)).contDiff_aeval q (𝕜 := ℝ)
  change ContDiff ℝ q (fun x ↦ ∏ i, Spectral.scale (k i) * (T ℝ (k i)).eval (L i x + b i))
  fun_prop

theorem tensor_contDiff (k : Fin d → ℕ) (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) :
    ContDiff ℝ 1 (partialTensor k 0 L b) := tensor_contDiff_order 1 k L b

/-- Smoothness of the evaluated physical polynomial for every fixed coefficient vector. -/
theorem evaluate_contDiff {K : ℕ} (idx : Fin K → Fin d → ℕ)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin K)) :
    ContDiff ℝ 1 (fun x ↦ evaluate idx L b x c) := by
  have eqn (x : V) : evaluate idx L b x c = ∑ i, c i * partialTensor (idx i) 0 L b x := by
    simp [evaluate_apply, partialTensor_zero, smul_eq_mul]
  simp_rw [eqn]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (tensor_contDiff (idx i) L b)

end Camel.Dictionary
