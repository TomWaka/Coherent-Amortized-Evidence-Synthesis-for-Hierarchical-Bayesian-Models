module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-! A scalar Taylor inequality for real orders strictly larger than two. -/
@[expose] public section

open Real Set Filter
open scoped Topology
namespace Camel.PowerIncrement

noncomputable def slope (r x : ℝ) := r * |x| ^ (r - 2) * x

private theorem slope_deriv {r : ℝ} (hr : 2 < r) (x : ℝ) :
    HasDerivAt (slope r) (r * (r - 1) * |x| ^ (r - 2)) x := by
  have h : 0 < r - 2 := by linarith
  have power (t : ℝ) (ht : 0 ≤ t) : t ^ (r - 2) * t = t ^ (r - 1) := by
    rw [← rpow_add_one' ht (by linarith : r - 2 + 1 ≠ 0)]
    congr 1; ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have d := (((hasDerivAt_id x).neg.rpow_const (p := r-1) (Or.inl (neg_ne_zero.mpr hx.ne))).const_mul (-r))
    convert d.congr_of_eventuallyEq (f := fun t : ℝ ↦ -r * (-t) ^ (r-1)) (f₁ := slope r) (by
      filter_upwards [gt_mem_nhds hx] with t ht
      dsimp [slope]; rw [abs_of_neg ht, ← power (-t) (by linarith)]; ring) using 1
    rw [abs_of_neg hx]; simp only [id_eq, Pi.neg_apply, show r-1-1 = r-2 by ring]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have lim : Tendsto (fun t : ℝ ↦ r * |t| ^ (r-2)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ r * |t| ^ (r-2)) := continuous_const.mul
        (continuous_abs.rpow_const fun _ ↦ Or.inr h.le)
      simpa [zero_rpow h.ne'] using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [abs_zero,zero_rpow h.ne',mul_zero]
    apply lim.congr' 
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t ≠ 0 := ht
    simp [slope, smul_eq_mul]; field_simp
  · have d := ((hasDerivAt_id x).rpow_const (p := r-1) (Or.inl hx.ne')).const_mul r
    convert d.congr_of_eventuallyEq (f := fun t : ℝ ↦ r * t ^ (r-1)) (f₁ := slope r) (by
      filter_upwards [lt_mem_nhds hx] with t ht
      dsimp [slope]; rw [abs_of_pos ht, ← power t ht.le]; ring) using 1
    rw [abs_of_pos hx]; simp only [id_eq, Pi.neg_apply, show r-1-1 = r-2 by ring]; ring

/-- Taylor remainder controlled by a mixed second moment and the moment of the increment. -/
theorem increment {r : ℝ} (hr : 2 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, |x+y|^r ≤ |x|^r + slope r x * y +
      K * (|x|^(r-2) * |y|^2 + |y|^r) := by
  let k := r-2
  have hk : 0 < k := by dsimp [k]; linarith
  let a := r*(r-1)
  have ha : 0 < a := mul_pos (by linarith) (by linarith)
  refine ⟨a*2^k,by positivity,?_⟩
  intro x y
  let R := |x|+|y|
  let I := Icc (-R) R
  have mem (z : ℝ) (hz : |z| ≤ R) : z ∈ I := abs_le.mp hz
  have mx : x ∈ I := mem x (by dsimp [R]; linarith [abs_nonneg y])
  have mxy : x+y ∈ I := mem _ (abs_add_le ..)
  have lip (z : ℝ) (hz : z ∈ I) : ‖slope r z - slope r x‖ ≤ a*R^k*‖z-x‖ := by
    apply (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (slope_deriv hr t).differentiableAt) _ mx hz
    intro t ht; rw [(slope_deriv hr t).deriv,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) (abs_le.mpr ht) hk.le) ha.le
  let S := Icc (min x (x+y)) (max x (x+y))
  have inside (z : ℝ) (hz : z ∈ S) : z ∈ I ∧ |z-x| ≤ |y| := by
    dsimp [S] at hz
    rcases le_total 0 y with hy | hy
    · simp [min_eq_left (by linarith : x ≤ x+y), max_eq_right (by linarith : x ≤ x+y)] at hz
      exact ⟨⟨mx.1.trans hz.1,hz.2.trans mxy.2⟩, by rw [abs_of_nonneg (by linarith),abs_of_nonneg hy]; linarith⟩
    · simp [min_eq_right (by linarith : x+y ≤ x), max_eq_left (by linarith : x+y ≤ x)] at hz
      exact ⟨⟨mxy.1.trans hz.1,hz.2.trans mx.2⟩, by rw [abs_of_nonpos (by linarith),abs_of_nonpos hy]; linarith⟩
  let f := fun z : ℝ ↦ |z|^r - slope r x * z
  have df z : HasDerivAt f (slope r z - slope r x) z := by
    simpa [f, slope,Pi.sub_def] using (hasDerivAt_abs_rpow z (by linarith : 1 < r)).sub ((hasDerivAt_id z).const_mul (slope r x))
  have bound := (convex_Icc (min x (x+y)) (max x (x+y))).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (df z).differentiableAt) (C := a*R^k*|y|) (fun z hz ↦ by
      rw [(df z).deriv]; exact (lip z (inside z hz).1).trans (by
        gcongr; exact (inside z hz).2)) (show x ∈ S from ⟨min_le_left ..,le_max_left ..⟩)
        (show x+y ∈ S from ⟨min_le_right ..,le_max_right ..⟩)
  simp only [Real.norm_eq_abs,add_sub_cancel_left,f] at bound
  have radius : R^k ≤ 2^k * (|x|^k+|y|^k) := by
    calc _ ≤ (2 * max |x| |y|)^k := rpow_le_rpow (by dsimp [R]; positivity)
           (by dsimp [R]; linarith [le_max_left |x| |y|,le_max_right |x| |y|]) hk.le
         _ = 2^k * (max |x| |y|)^k := mul_rpow (by norm_num) (by positivity)
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           rcases le_total |x| |y| with h | h
           · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
           · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  have eqn : |y|^k * |y|^2 = |y|^r := by
    rw [← rpow_two, ← rpow_add_of_nonneg (abs_nonneg _) hk.le (by norm_num)]
    congr 1; dsimp [k]; ring
  have alt := (le_abs_self _).trans bound
  have rhs : a*R^k*|y| * |y| ≤ a*2^k*(|x|^k*|y|^2+|y|^r) := by
    rw [← eqn]
    calc _ ≤ a*(2^k*(|x|^k+|y|^k))*|y| * |y| := by gcongr
         _ = _ := by ring
  linarith [rhs]

end Camel.PowerIncrement
