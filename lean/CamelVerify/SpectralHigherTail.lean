module

public import CamelVerify.SpectralTail

/-! Value and Hessian tails of the physical tensor projection. -/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Camel.SpectralTail

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pass a rectangular finite-tail estimate to the given limit in a normed group. -/
private theorem limit_tail {F : Type*} [NormedAddCommGroup F] {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : (Fin d → ℕ) → F) (s : F) (U : ℝ), 0 ≤ U →
      (∀ k, ‖v k‖ ≤ (((topDegree k : ℝ) + 1)^q * r^(∑ i, k i)) * U) →
      Tendsto (fun N ↦ ∑ k ∈ rectangle d N, v k) atTop (𝓝 s) →
      ∀ m, ‖(∑ k ∈ rectangle d m, v k) - s‖ ≤ (C * ((m : ℝ) + 1)^q * r^m) * U := by
  classical
  obtain ⟨C, hC, tail⟩ := rectangular_tail hr hr' d q
  refine ⟨C, hC, fun v s U hU hv lim m ↦ ?_⟩
  rw [norm_sub_rev]
  apply le_of_tendsto (lim.sub tendsto_const_nhds).norm
  filter_upwards [eventually_ge_atTop m] with N hN
  have sub : rectangle d m ⊆ rectangle d N := fun k hk ↦ mem_rectangle.mpr
    ((mem_rectangle.mp hk).trans hN)
  rw [← sum_sdiff_eq_sub sub]
  apply (norm_sum_le _ _).trans ((sum_le_sum fun k _ ↦ hv k).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (tail m _ fun k hk ↦ lt_of_not_ge fun h ↦
    (mem_sdiff.mp hk).2 (mem_rectangle.mpr h)) hU

private theorem polynomial_C2 (m : ℕ) (a : (Fin d → ℕ) → ℝ)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) : ContDiff ℝ 2 (polynomial m a L b) :=
  ContDiff.sum fun k _ ↦ contDiff_const.mul (Dictionary.tensor_contDiff_order 2 k L b)

private theorem polynomial_derivative (m : ℕ) (a : (Fin d → ℕ) → ℝ)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (x : V) :
    fderiv ℝ (polynomial m a L b) x =
      ∑ k ∈ rectangle d m, a k • fderiv ℝ (Dictionary.partialTensor k 0 L b) x := by
  apply HasFDerivAt.fderiv
  exact HasFDerivAt.fun_sum fun k _ ↦
    ((Dictionary.tensor_contDiff k L b).differentiable (by norm_num) x).hasFDerivAt.const_smul
      (a k)

private theorem rate_zero {r : ℝ} (hr : 0 < r) (hr' : r < 1) (q : ℕ) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)^q * r^m) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_const_mul_const_pow_of_lt_one q hr.le hr')
  simpa [pow_succ, mul_assoc, hr.ne'] using h.mul_const r⁻¹

/-- Closed-box estimates for the actual Fréchet derivatives, including order zero.
Only the undifferentiated value expansion is required. -/
theorem derivative_tails {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {Θ : Set V} (closed : IsClosed Θ) (conv : Convex ℝ Θ) (inter : (interior Θ).Nonempty)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (box : ∀ x ∈ Θ, ∀ i, |L i x + b i| ≤ 1) :
    ∃ B : ℕ → ℝ, (∀ q, 0 ≤ B q) ∧ ∀ (a : (Fin d → ℕ) → ℝ) (f : V → ℝ) (H : ℝ), 0 ≤ H →
      (∀ k, |a k| ≤ H * r^(∑ i, k i)) →
      (∀ x ∈ Θ, Tendsto (fun N ↦ polynomial N a L b x) atTop (𝓝 (f x))) →
      (∀ x ∈ Θ, ContDiffAt ℝ 2 f x) →
      ∀ q ≤ 2, ∀ m x, x ∈ Θ → ‖iteratedFDeriv ℝ q (fun y ↦ polynomial m a L b y - f y) x‖ ≤
        B q * (((m : ℝ) + 1)^(2*q) * r^m) * H := by
  classical
  obtain ⟨C₀, h₀, valTail⟩ := limit_tail (d := d) (F := ℝ) hr hr' 0
  obtain ⟨C₁, h₁, scoreTail⟩ := first_derivative_tail hr hr' closed conv inter L b box
  obtain ⟨C₂, h₂, diffTail⟩ := limit_tail (d := d) (F := V →L[ℝ] ℝ) hr hr' 4
  let U := (2 : ℝ)^d * (Dictionary.slopeSum L)^2
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let B : ℕ → ℝ := fun q ↦ if q = 0 then C₀ * 2^d else if q = 1 then C₁ else C₂ * U
  refine ⟨B, fun q ↦ by dsimp [B]; split_ifs <;> positivity, ?_⟩
  intro a f H hH decay values smooth
  let P := fun N ↦ polynomial N a L b
  let E := fun N (x : V) ↦ P N x - f x
  have reg (m : ℕ) (x) (hx : x ∈ Θ) : ContDiffAt ℝ 2 (E m) x :=
    (polynomial_C2 m a L b).contDiffAt.sub (smooth x hx)
  have form (m : ℕ) (x) (hx : x ∈ Θ) :
      fderiv ℝ (E m) x = fderiv ℝ (P m) x - fderiv ℝ f x :=
    fderiv_fun_sub ((polynomial_C2 m a L b).differentiable (by norm_num) x)
      ((smooth x hx).differentiableAt (by norm_num))
  have first := scoreTail a f H hH decay values (fun x hx ↦ (smooth x hx).of_le (by norm_num))
  -- The order-one tail identifies the limit of the finite polynomial derivatives.
  have gradLim (x) (hx : x ∈ Θ) :
      Tendsto (fun N ↦ fderiv ℝ (P N) x) atTop (𝓝 (fderiv ℝ f x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have lim := ((tendsto_const_nhds (x := C₁)).mul (rate_zero hr hr' 2)).mul
      (tendsto_const_nhds (x := H))
    apply squeeze_zero (fun _ ↦ norm_nonneg _) _ (by simpa using lim)
    intro N
    rw [← form N x hx]
    exact first N x hx
  intro q hq m x hx
  interval_cases q
  · rw [norm_iteratedFDeriv_zero]
    have est := valTail (fun k ↦ a k * Dictionary.partialTensor k 0 L b x) (f x)
      (H * 2^d) (by positivity) (fun k ↦ ?_) (values x hx) m
    · exact est.trans_eq (by simp [B]; ring)
    · rw [norm_mul, Real.norm_eq_abs]
      apply (mul_le_mul (decay k) (Dictionary.tensor_value_bound k L b (box x hx))
        (norm_nonneg _) (by positivity)).trans_eq
      ring
  · simpa [B, norm_iteratedFDeriv_one] using first m x hx
  · let M := C₂ * U * (((m : ℝ) + 1)^4 * r^m) * H
    have hM : 0 ≤ M := by dsimp [M]; positivity
    let G := fderiv ℝ (E m)
    have lip : LipschitzOnWith ⟨M, hM⟩ G Θ := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x hx y hy
      -- Sum increments of the first derivatives, using the tensor Hessian on the segment.
      let t := fun k ↦ fderiv ℝ (Dictionary.partialTensor k 0 L b)
      let v := fun k ↦ a k • (t k x - t k y)
      have eqn (N) : ∑ k ∈ rectangle d N, v k = fderiv ℝ (P N) x - fderiv ℝ (P N) y := by
        simp [v, smul_sub, sum_sub_distrib, P, polynomial_derivative, t]
      have lim : Tendsto (fun N ↦ ∑ k ∈ rectangle d N, v k) atTop
          (𝓝 (fderiv ℝ f x - fderiv ℝ f y)) := by
        simp_rw [eqn]
        exact (gradLim x hx).sub (gradLim y hy)
      have single (k) : ‖v k‖ ≤ (((topDegree k : ℝ)+1)^4 * r^(∑ i, k i)) * (H * U * ‖x-y‖) := by
        have dterm := (Dictionary.tensor_contDiff_order 2 k L b).fderiv_right
          (m := 1) (by norm_num)
        have inc := conv.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ dterm.differentiable (by norm_num) z)
          (fun z hz ↦ Dictionary.tensor_second_bound (m := topDegree k)
            (fun i ↦ le_sup (mem_univ i)) L b (box z hz)) hy hx
        rw [show v k = a k • (t k x - t k y) from rfl, norm_smul, Real.norm_eq_abs]
        apply (mul_le_mul (decay k) inc (norm_nonneg _) (by positivity)).trans_eq
        dsimp [U]; ring
      have est := diffTail v _ _ (by positivity) single lim m
      rw [eqn] at est
      simp only [dist_eq_norm, G, form m x hx, form m y hy]
      rw [show fderiv ℝ (P m) x - fderiv ℝ f x - (fderiv ℝ (P m) y - fderiv ℝ f y) =
        (fderiv ℝ (P m) x - fderiv ℝ (P m) y) - (fderiv ℝ f x - fderiv ℝ f y) by abel]
      exact est.trans_eq (by change _ = M * ‖x - y‖; dsimp [M]; ring)
    -- The Lipschitz estimate gives an ambient Hessian bound on the interior.
    -- Local C² regularity extends it to the closure, including all corners.
    have cl := (conv.closure_interior_eq_closure_of_nonempty_interior inter).trans closed.closure_eq
    have bound : ‖fderiv ℝ G x‖ ≤ M := by
      apply le_on_closure (s := interior Θ) (f := fun z ↦ ‖fderiv ℝ G z‖) (g := fun _ ↦ M)
        (fun _ hz ↦ norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hz) lip)
        _ continuousOn_const (cl.symm ▸ hx)
      rw [cl]
      exact fun z hz ↦ (((reg m z hz).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
        (by norm_num)).norm.continuousWithinAt
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    exact bound

/-- At each point of the closed rectangle the derivative of projection minus truth is
the absolutely summable omitted series, including its minus sign. -/
theorem omitted_derivative_series
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {Θ : Set V} (closed : IsClosed Θ) (conv : Convex ℝ Θ) (inter : (interior Θ).Nonempty)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (box : ∀ x ∈ Θ, ∀ i, |L i x + b i| ≤ 1)
    (a : (Fin d → ℕ) → ℝ) (f : V → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (decay : ∀ k, |a k| ≤ H * r^(∑ i, k i))
    (values : ∀ x ∈ Θ, Tendsto (fun N ↦ polynomial N a L b x) atTop (𝓝 (f x)))
    (smooth : ∀ x ∈ Θ, ContDiffAt ℝ 1 f x) (m : ℕ) (x : V) (hx : x ∈ Θ) :
    HasSum (fun k : {k : Fin d → ℕ // m < topDegree k} ↦
      a k.val • (-fderiv ℝ (Dictionary.partialTensor k.val 0 L b) x))
      (fderiv ℝ (fun y ↦ polynomial m a L b y - f y) x) := by
  classical
  let v := fun k ↦ a k • fderiv ℝ (Dictionary.partialTensor k 0 L b) x
  let U := (2:ℝ)^d * Dictionary.slopeSum L
  have hU : 0 ≤ U := mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)
  obtain ⟨_,_,tail⟩ := rectangular_tsum_tail hr hr' d 2
  have absSum : Summable (fun k : {k : Fin d → ℕ // m < topDegree k} ↦ v k.val) := by
    apply Summable.of_norm_bounded ((tail m).1.mul_right (H*U))
    intro k
    rw [show ‖v k.val‖ = |a k.val| * ‖fderiv ℝ (Dictionary.partialTensor k.val 0 L b) x‖
      from norm_smul ..]
    apply (mul_le_mul (decay _) (Dictionary.tensor_fderiv_bound k.val L b (box x hx))
      (norm_nonneg _) (by positivity)).trans_eq
    dsimp [topDegree,U]; ring
  let S := rectangle d m
  let e : {k : Fin d → ℕ // m < topDegree k} ≃ {k // k ∉ S} :=
    Equiv.subtypeEquivRight (fun _ ↦ by simp only [S,mem_rectangle,not_le])
  have compSum : Summable (fun k : {k // k ∉ S} ↦ v k.val) := by
    exact e.summable_iff.mp absSum
  have full : Summable v := (summable_subtype_and_compl (s := (S : Set _))).mp
    ⟨(hasSum_fintype _).summable, compSum⟩
  have cofinal : Tendsto (rectangle d) atTop atTop := by
    apply tendsto_atTop_finset_of_monotone (fun _ _ h i hi ↦ mem_rectangle.mpr
      ((mem_rectangle.mp hi).trans h))
    exact fun k ↦ ⟨_,mem_rectangle.mpr (le_refl (topDegree k))⟩
  obtain ⟨C,_,first⟩ := first_derivative_tail hr hr' closed conv inter L b box
  have form (N) := fderiv_fun_sub ((polynomial_C2 N a L b).differentiable (by norm_num) x)
    ((smooth x hx).differentiableAt (by norm_num))
  have lim : Tendsto (fun N ↦ ∑ k ∈ rectangle d N, v k) atTop (𝓝 (fderiv ℝ f x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have l := ((tendsto_const_nhds (x := C)).mul (rate_zero hr hr' 2)).mul
      (tendsto_const_nhds (x := H))
    apply squeeze_zero (fun _ ↦ norm_nonneg _) _ (by simpa using l)
    intro N
    simpa only [form,polynomial_derivative,v] using first a f H hH decay values smooth N x hx
  have truth : ∑' k, v k = fderiv ℝ f x := tendsto_nhds_unique (full.hasSum.comp cofinal) lim
  have split := full.sum_add_tsum_subtype_compl S
  have negSum := compSum.hasSum.neg
  rw [form,polynomial_derivative, ← truth, ← split, show rectangle d m = S from rfl]
  have negTail := e.hasSum_iff.mpr negSum
  change HasSum (fun k : {k : Fin d → ℕ // m < topDegree k} ↦ -(v k.val)) _ at negTail
  simpa only [smul_neg,sub_add_eq_sub_sub,sub_self,zero_sub,v] using negTail

end Camel.SpectralTail
