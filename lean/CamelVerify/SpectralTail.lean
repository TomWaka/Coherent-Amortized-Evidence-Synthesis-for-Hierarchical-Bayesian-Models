module

public import CamelVerify.Dictionary
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Rectangular Chebyshev tails at the full geometric coefficient rate. -/

@[expose] public section

open Real Filter Finset
open scoped Topology

namespace Camel.SpectralTail

variable {d : ℕ}

/-- Maximum coordinate of a tensor index, with value zero in dimension zero. -/
def topDegree (k : Fin d → ℕ) := univ.sup k

def rectangle (d m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ ↦ range (m + 1)

@[simp]
theorem mem_rectangle {k : Fin d → ℕ} {m : ℕ} :
    k ∈ rectangle d m ↔ topDegree k ≤ m := by
  simp [rectangle, Fintype.mem_piFinset, topDegree, Finset.sup_le_iff]

/-- Sum of nonnegative product weights on any finite set of tensor indices. -/
private theorem finite_product_bound (S : Finset (Fin d → ℕ)) (w : Fin d → ℕ → ℝ)
    (C : Fin d → ℝ) (hw : ∀ i n, 0 ≤ w i n)
    (hc : ∀ (i : Fin d) (t : Finset ℕ), ∑ n ∈ t, w i n ≤ C i) :
    ∑ k ∈ S, ∏ i, w i (k i) ≤ ∏ i, C i := by
  classical
  let t (i : Fin d) := S.image (fun k ↦ k i)
  have hsub : S ⊆ Fintype.piFinset t := fun k hk ↦ Fintype.mem_piFinset.mpr
    (fun i ↦ mem_image.mpr ⟨k, hk, rfl⟩)
  calc _ ≤ ∑ k ∈ Fintype.piFinset t, ∏ i, w i (k i) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ prod_nonneg fun i _ ↦ hw i _)
       _ = ∏ i, ∑ n ∈ t i, w i n := (prod_univ_sum t w).symm
       _ ≤ _ := prod_le_prod₀ (fun i _ ↦ sum_nonneg fun n _ ↦ hw i n) (fun i _ ↦ hc i _)

private theorem tail_one {r : ℝ} (hr : 0 < r) (hr' : r < 1) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (s : Finset ℕ),
      ∑ n ∈ s, (if m < n then ((n : ℝ) + 1)^q * r^n else 0) ≤
        C * ((m : ℝ) + 1)^q * r^m := by
  obtain ⟨C, hC, htail⟩ := Rates.geometric_tail hr hr' q
  refine ⟨C, hC, fun m s ↦ ?_⟩
  let t := s.filter fun n ↦ m < n
  let w (n : ℕ) := ((n : ℝ) + 1)^q * r^n
  have hrn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr] using hr'
  have hw : Summable w := by
    have hbase := summable_pow_mul_geometric_of_norm_lt_one q hrn
    have h := ((summable_nat_add_iff 1).2 hbase).mul_right r⁻¹
    simpa [w, pow_succ, mul_assoc, hr.ne'] using h
  have inj : Set.InjOn (fun n : ℕ ↦ n - m) (↑t : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    dsimp at hab
    omega
  calc _ = ∑ n ∈ t, w n := (sum_filter ..).symm
       _ = ∑ n ∈ t.image (fun n ↦ n - m), w (n + m) := by
          rw [sum_image inj]
          exact sum_congr rfl fun n hn ↦ by rw [Nat.sub_add_cancel (mem_filter.mp hn).2.le]
       _ ≤ ∑' n : ℕ, w (n + m) :=
          ((summable_nat_add_iff m).2 hw).sum_le_tsum _ (fun _ _ ↦ by dsimp [w]; positivity)
       _ ≤ _ := htail m

/-- One coordinate attaining the maximum pays the whole polynomial penalty. All other
coordinates contribute ordinary geometric sums, so the polynomial exponent is independent of d. -/
theorem rectangular_tail {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (S : Finset (Fin d → ℕ)), (∀ k ∈ S, m < topDegree k) →
      ∑ k ∈ S, ((topDegree k : ℝ) + 1)^q * r^(∑ i, k i) ≤ C * ((m : ℝ) + 1)^q * r^m := by
  classical
  obtain ⟨C, hC, tail⟩ := tail_one hr hr' q
  let b := ∑' n : ℕ, r^n
  have hb : 0 ≤ b := tsum_nonneg fun n ↦ pow_nonneg hr.le n
  refine ⟨(∑ i : Fin d, ∏ _j ∈ univ.erase i, b) * C, by positivity, fun m S hS ↦ ?_⟩
  let t (n : ℕ) := if m < n then ((n : ℝ) + 1)^q * r^n else 0
  let w (i j : Fin d) (n : ℕ) := if j = i then t n else r^n
  let v := C * ((m : ℝ) + 1)^q * r^m
  have pos (i j : Fin d) (n : ℕ) : 0 ≤ w i j n := by
    simp only [w, t]
    split_ifs <;> positivity
  have fiber (i : Fin d) : ∑ k ∈ S, ∏ j, w i j (k j) ≤ (∏ _j ∈ univ.erase i, b) * v := by
    let u (j : Fin d) := if j = i then v else b
    have hw : ∀ (j : Fin d) (s : Finset ℕ), ∑ n ∈ s, w i j n ≤ u j := by
      intro j s
      by_cases h : j = i
      · subst j
        simpa [w, u, t, v] using tail m s
      · simpa [w, u, h, b] using (summable_geometric_of_lt_one hr.le hr').sum_le_tsum s
          (fun n _ ↦ pow_nonneg hr.le n)
    apply (finite_product_bound S (w i) u (pos i) hw).trans_eq
    rw [← prod_erase_mul _ _ (mem_univ i)]
    simp only [u, ite_true]
    congr 1
    exact prod_congr rfl fun j hj ↦ ite_eq_right (mem_erase.mp hj).1
  have point (k : Fin d → ℕ) (hk : k ∈ S) :
      ((topDegree k : ℝ) + 1)^q * r^(∑ i, k i) ≤ ∑ i, ∏ j, w i j (k j) := by
    obtain ⟨i₀, hi₀, _⟩ := Finset.lt_sup_iff.mp (hS k hk)
    obtain ⟨i, _, hi⟩ := univ.exists_mem_eq_sup ⟨i₀, hi₀⟩ k
    have hki : m < k i := hi ▸ hS k hk
    calc _ = ∏ j, w i j (k j) := by
            rw [← prod_pow_eq_pow_sum, ← prod_erase_mul _ (fun j ↦ r^(k j)) (mem_univ i),
              ← prod_erase_mul _ (fun j ↦ w i j (k j)) (mem_univ i)]
            have he : (∏ j ∈ univ.erase i, w i j (k j)) = ∏ j ∈ univ.erase i, r^(k j) :=
              prod_congr rfl fun j hj ↦ ite_eq_right (mem_erase.mp hj).1
            rw [he]
            simp [w, t, topDegree, hi, hki]
            ring
         _ ≤ _ := single_le_sum (f := fun i ↦ ∏ j, w i j (k j))
           (fun j _ ↦ prod_nonneg fun a _ ↦ pos j a _) (mem_univ i)
  calc _ ≤ ∑ k ∈ S, ∑ i, ∏ j, w i j (k j) := sum_le_sum point
       _ = _ := sum_comm
       _ ≤ ∑ i : Fin d, (∏ _j ∈ univ.erase i, b) * v := sum_le_sum fun i _ ↦ fiber i
       _ = _ := by rw [← sum_mul]; dsimp [v]; ring

/-- The same constant controls the entire omitted series, at the original geometric rate. -/
theorem rectangular_tsum_tail {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      let w := fun k : {k : Fin d → ℕ // m < topDegree k} ↦
        ((topDegree k.val : ℝ) + 1)^q * r^(∑ i, k.val i)
      Summable w ∧ ∑' k, w k ≤ C * ((m : ℝ) + 1)^q * r^m := by
  classical
  obtain ⟨C, hC, bound⟩ := rectangular_tail hr hr' d q
  refine ⟨C, hC, fun m ↦ ?_⟩
  intro w
  have pos : 0 ≤ w := fun k ↦ by dsimp [w]; positivity
  have finite (S : Finset {k : Fin d → ℕ // m < topDegree k}) :
      ∑ k ∈ S, w k ≤ C * ((m : ℝ) + 1)^q * r^m := by
    let e := Function.Embedding.subtype (fun k : Fin d → ℕ ↦ m < topDegree k)
    have h := bound m (S.map e) (fun _ hk ↦ by
      obtain ⟨k, _, rfl⟩ := mem_map.mp hk
      exact k.property)
    simpa [w, sum_map, e] using h
  exact ⟨summable_of_sum_le pos finite, Real.tsum_le_of_sum_le pos finite⟩

/-- The ordered vector of all nonconstant coefficients used by the actual evaluator. -/
noncomputable def coefficients (d m : ℕ) (a : (Fin d → ℕ) → ℝ) :
    EuclideanSpace ℝ (Fin (Fintype.card (Dictionary.Index d m))) :=
  WithLp.toLp 2 (fun i ↦ a (Dictionary.index d m i))

/-- Absolute summability of the geometric weights on all tensor indices. -/
theorem summable_tensor_weight {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (d : ℕ) :
    Summable (fun k : Fin d → ℕ ↦ r^(∑ i, k i)) := by
  have hs := summable_geometric_of_lt_one hr hr'
  apply summable_of_sum_le (fun _ ↦ pow_nonneg hr _) (c := (∑' n : ℕ, r^n)^d)
  intro S
  simpa [Finset.prod_pow_eq_pow_sum] using finite_product_bound S (fun _ n ↦ r^n)
    (fun _ ↦ ∑' n : ℕ, r^n) (fun _ _ ↦ pow_nonneg hr _)
    (fun _ t ↦ hs.sum_le_tsum t (fun n _ ↦ pow_nonneg hr n))

/-- A single geometric envelope bounds all truncated coefficient vectors in Euclidean norm. -/
theorem coefficient_envelope {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ m (a : (Fin d → ℕ) → ℝ) (H : ℝ), 0 ≤ H →
      (∀ k, |a k| ≤ H * r^(∑ i, k i)) → ‖coefficients d m a‖ ≤ A * H := by
  classical
  let s := ∑' n : ℕ, r^n
  refine ⟨max 1 (s^d), le_max_left .., fun m a H hH decay ↦ ?_⟩
  let ι := Fin (Fintype.card (Dictionary.Index d m))
  let idx := Dictionary.index d m
  have inj : Function.Injective idx := Dictionary.index_injective d m
  let S := (univ : Finset ι).image idx
  have geom (t : Finset ℕ) : ∑ n ∈ t, r^n ≤ s :=
    (summable_geometric_of_lt_one hr.le hr').sum_le_tsum t (fun n _ ↦ pow_nonneg hr.le n)
  have mass : ∑ j : ι, r^(∑ i, idx j i) ≤ s^d := by
    have h := finite_product_bound S (fun _ n ↦ r^n) (fun _ ↦ s)
      (fun _ n ↦ pow_nonneg hr.le n) (fun _ ↦ geom)
    simpa [S, sum_image inj.injOn, prod_pow_eq_pow_sum] using h
  have l1 : ‖coefficients d m a‖ ≤ ∑ j : ι, |a (idx j)| := by
    rw [EuclideanSpace.norm_eq]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    simpa [coefficients, idx, Real.norm_eq_abs] using
      (sum_sq_le_sq_sum_of_nonneg (s := (univ : Finset ι)) (fun j _ ↦ abs_nonneg (a (idx j))))
  calc _ ≤ ∑ j : ι, H * r^(∑ i, idx j i) := l1.trans (sum_le_sum fun j _ ↦ decay (idx j))
       _ = (∑ j : ι, r^(∑ i, idx j i)) * H := by rw [← mul_sum, mul_comm]
       _ ≤ _ := mul_le_mul_of_nonneg_right (mass.trans (le_max_right ..)) hH

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def polynomial (m : ℕ) (a : (Fin d → ℕ) → ℝ)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (x : V) :=
  ∑ k ∈ rectangle d m, a k * Dictionary.partialTensor k 0 L b x

/-- The finite sum equals the actual dictionary evaluator with its separate constant term. -/
theorem polynomial_eq_evaluate (m : ℕ) (a : (Fin d → ℕ) → ℝ)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (x : V) :
    polynomial m a L b x =
      Dictionary.evaluate (Dictionary.index d m) L b x
        (WithLp.toLp 2 (fun i ↦ a (Dictionary.index d m i))) + a 0 := by
  classical
  let e := Fintype.equivFin (Dictionary.Index d m)
  let f (k : Fin d → ℕ) := a k * Dictionary.partialTensor k 0 L b x
  have split : (∑ j, f (Dictionary.index d m j)) = ∑ k ∈ (rectangle d m).erase 0, f k := by
    apply Finset.sum_bij (fun j _ ↦ Dictionary.index d m j)
    · intro j _
      apply mem_erase.mpr
      constructor
      · exact Dictionary.index_ne_zero d m j
      · exact Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr ((e.symm j).val i).isLt
    · exact fun _ _ _ _ h ↦ Dictionary.index_injective d m h
    · intro k hk
      obtain ⟨hn, hR⟩ := mem_erase.mp hk
      have bounds := Fintype.mem_piFinset.mp hR
      let v (i : Fin d) : Fin (m + 1) := ⟨k i, mem_range.mp (bounds i)⟩
      have hv : v ≠ 0 := fun hz ↦ hn <| funext fun i ↦ congrArg Fin.val (congrFun hz i)
      refine ⟨e ⟨v, hv⟩, mem_univ _, ?_⟩
      funext i
      change (((e.symm (e ⟨v, hv⟩)).val i) : ℕ) = k i
      rw [e.symm_apply_apply]
    · intros; rfl
  have h₀ : (0 : Fin d → ℕ) ∈ rectangle d m := by
    simp [rectangle, Fintype.mem_piFinset]
  have hf₀ : f 0 = a 0 := by simp [f, Dictionary.partialTensor_zero, Spectral.tensor,
    Spectral.ψ, Spectral.scale]
  rw [Dictionary.evaluate_apply]
  change (∑ k ∈ rectangle d m, f k) = ∑ j, f (Dictionary.index d m j) + a 0
  rw [split, ← hf₀, sum_erase_add _ _ h₀]

private theorem polynomial_smooth (m : ℕ) (a : (Fin d → ℕ) → ℝ)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) : ContDiff ℝ 1 (polynomial m a L b) := by
  change ContDiff ℝ 1 (fun x ↦ ∑ k ∈ rectangle d m, a k * Dictionary.partialTensor k 0 L b x)
  have h := fun k ↦ Dictionary.tensor_contDiff k L b
  fun_prop

/-- A value expansion on the closed rectangle suffices. Interior derivative estimates extend
to its boundary by continuity. No differentiated series identity is assumed. -/
theorem first_derivative_tail {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {Θ : Set V} (closed : IsClosed Θ) (conv : Convex ℝ Θ) (inter : (interior Θ).Nonempty)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (box : ∀ x ∈ Θ, ∀ i, |L i x + b i| ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : (Fin d → ℕ) → ℝ) (f : V → ℝ) (H : ℝ), 0 ≤ H →
      (∀ k, |a k| ≤ H * r^(∑ i, k i)) →
      (∀ x ∈ Θ, Tendsto (fun N ↦ polynomial N a L b x) atTop (𝓝 (f x))) →
      (∀ x ∈ Θ, ContDiffAt ℝ 1 f x) →
      ∀ m x, x ∈ Θ → ‖fderiv ℝ (fun y ↦ polynomial m a L b y - f y) x‖ ≤
        (B * (((m : ℝ) + 1)^2 * r^m)) * H := by
  classical
  obtain ⟨C, hC, htail⟩ := rectangular_tail hr hr' d 2
  let U := (2 : ℝ)^d * Dictionary.slopeSum L
  have hU : 0 ≤ U := mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨U*C, mul_nonneg hU hC, ?_⟩
  intro a f H hH decay series smooth m
  let M := (U*C * (((m : ℝ)+1)^2 * r^m))*H
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let p := fun N ↦ polynomial N a L b
  let err := fun x ↦ p m x - f x
  have finite (N : ℕ) (hN : m ≤ N) (x y : V) (hx : x ∈ Θ) (hy : y ∈ Θ) :
      ‖(p m x - p N x) - (p m y - p N y)‖ ≤ M * ‖x - y‖ := by
    let S := rectangle d N \ rectangle d m
    have sub : rectangle d m ⊆ rectangle d N := fun k hk ↦ mem_rectangle.mpr
      ((mem_rectangle.mp hk).trans hN)
    let term (k : Fin d → ℕ) (z : V) := a k * Dictionary.partialTensor k 0 L b z
    have form (z : V) : ∑ k ∈ S, term k z = p N z - p m z := sum_sdiff_eq_sub sub
    have diff : (p m x - p N x) - (p m y - p N y) = ∑ k ∈ S, (term k y - term k x) := by
      rw [sum_sub_distrib, form y, form x]; ring
    let w (k : Fin d → ℕ) := ((topDegree k : ℝ)+1)^2 * r^(∑ i, k i)
    have single (k : Fin d → ℕ) : ‖term k y - term k x‖ ≤ w k * ((H*U)*‖x-y‖) := by
      have h := conv.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ ((Dictionary.tensor_contDiff k L b).differentiable
          (by norm_num)).differentiableAt)
        (fun z hz ↦ Dictionary.tensor_fderiv_bound k L b (box z hz)) hx hy
      rw [show term k y - term k x = a k *
        (Dictionary.partialTensor k 0 L b y - Dictionary.partialTensor k 0 L b x) by
          dsimp [term]; ring,
        norm_mul, Real.norm_eq_abs]
      apply (mul_le_mul (decay k) h (norm_nonneg _) (by positivity)).trans_eq
      rw [norm_sub_rev x y]
      dsimp [w, U, topDegree]; ring
    rw [diff]
    apply (norm_sum_le _ _).trans ((sum_le_sum fun k _ ↦ single k).trans ?_)
    rw [← sum_mul]
    have hsum := htail m S (fun k hk ↦ lt_of_not_ge fun h ↦
      (mem_sdiff.mp hk).2 (mem_rectangle.mpr h))
    calc _ ≤ (C * ((m:ℝ)+1)^2 * r^m) * ((H*U)*‖x-y‖) :=
            mul_le_mul_of_nonneg_right hsum (by positivity)
         _ = _ := by dsimp [M]; ring
  have lip : LipschitzOnWith ⟨M, hM⟩ err Θ := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have lim := ((tendsto_const_nhds (x := p m x)).sub (series x hx)).sub
      ((tendsto_const_nhds (x := p m y)).sub (series y hy))
    simp only [dist_eq_norm]
    exact le_of_tendsto lim.norm ((eventually_ge_atTop m).mono fun N hN ↦ finite N hN x y hx hy)
  have cl : closure (interior Θ) = Θ :=
    (conv.closure_interior_eq_closure_of_nonempty_interior inter).trans closed.closure_eq
  intro y hy
  change ‖fderiv ℝ err y‖ ≤ M
  apply le_on_closure (s := interior Θ) (f := fun x ↦ ‖fderiv ℝ err x‖) (g := fun _ ↦ M)
    (fun _ hx ↦ norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hx) lip) _
    continuousOn_const (cl.symm ▸ hy)
  rw [cl]
  intro x hx
  exact ((((polynomial_smooth m a L b).contDiffAt.sub (smooth x hx)).continuousAt_fderiv
    (by norm_num)).norm).continuousWithinAt

end Camel.SpectralTail
