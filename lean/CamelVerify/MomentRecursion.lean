module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-! A uniform square-root growth estimate for real moment recursions. -/
@[expose] public section
open Real
namespace Camel.MomentRecursion

theorem growth {r K b : ℝ} (hr : 2 < r) (hK : 0 < K) (hb : 0 ≤ b)
    (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) (zero : s 0 = 0)
    (step : ∀ n, s (n+1)^r ≤ s n^r + K*(s n^(r-2)*b^2 + b^r)) {J : ℕ} (hJ : 0 < J) :
    s J ≤ (1 + √(2*K)) * √(J:ℝ) * b := by
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have root : 1 ≤ √(J:ℝ) := by simpa using sqrt_le_sqrt hj
  have hk : 0 < r-2 := by linarith
  obtain ⟨m,hm,upper⟩ := (Finset.range (J+1)).exists_max_image s (by simp)
  have mx (n : ℕ) (hn : n ≤ J) : s n ≤ s m := upper n (Finset.mem_range.mpr (by omega))
  apply (mx J le_rfl).trans
  by_cases small : s m ≤ b
  · exact small.trans (by calc
      b = 1*1*b := by ring
      _ ≤ _ := by gcongr; linarith [sqrt_nonneg (2*K)])
  have pos : 0 < s m := lt_of_le_of_lt hb (lt_of_not_ge small)
  have split (x : ℝ) (hx : 0 ≤ x) : x^(r-2)*x^2 = x^r := by
    rw [← rpow_two, ← rpow_add_of_nonneg hx hk.le (by norm_num)]
    congr 1; ring
  have uniform (n : ℕ) (hn : n ≤ J) :
      s n^r ≤ n * (2*K*(s m)^(r-2)*b^2) := by
    induction n with
    | zero => simp [zero,zero_rpow (by linarith : r ≠ 0)]
    | succ n ih =>
      have hn' : n ≤ J := by omega
      have sn := rpow_le_rpow (hs n) (mx n hn') hk.le
      have bn := rpow_le_rpow hb (le_of_not_ge small) hk.le
      have delta : K*(s n^(r-2)*b^2+b^r) ≤ 2*K*(s m)^(r-2)*b^2 := by
        rw [← split b hb]
        calc _ ≤ K*((s m)^(r-2)*b^2 + (s m)^(r-2)*b^2) := by gcongr
             _ = _ := by ring
      have est := (step n).trans (add_le_add (ih hn') delta)
      push_cast
      linarith
  have mJ : m ≤ J := by have := Finset.mem_range.mp hm; omega
  have endpt := (uniform m mJ).trans (mul_le_mul_of_nonneg_right
    (show (m:ℝ) ≤ J by exact_mod_cast mJ) (by positivity))
  rw [← split (s m) (hs m)] at endpt
  have sq : (s m)^2 ≤ 2*K*J*b^2 := by
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos pos (r-2))
    convert endpt using 1 <;> ring
  have bound : s m ≤ √(2*K)*√(J:ℝ)*b := by
    have eqn : (√(2*K)*√(J:ℝ)*b)^2 = 2*K*J*b^2 := by
      rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sqrt_nonneg (2*K)) (sqrt_nonneg J)) hb, hs m]
  exact bound.trans (by gcongr; linarith)
end Camel.MomentRecursion
