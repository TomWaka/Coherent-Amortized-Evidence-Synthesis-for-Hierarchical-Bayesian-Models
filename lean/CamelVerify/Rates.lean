module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

/-! Weighted spectral tails and deterministic learning-rate estimates. -/

@[expose] public section

open Real Filter
open scoped Topology BigOperators

namespace Camel.Rates

/-- Polynomially weighted one-dimensional tail used after splitting the rectangular complement. -/
theorem geometric_tail {r : ℝ} (hr : 0 < r) (hr' : r < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      (∑' n : ℕ, ((n+m : ℕ) + 1 : ℝ)^k * r^(n+m)) ≤ C*((m:ℝ)+1)^k*r^m := by
  let w : ℕ → ℝ := fun n ↦ ((n:ℝ) + 1)^k * r^n
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr] using hr'
  have hbase := summable_pow_mul_geometric_of_norm_lt_one k hn
  have hw : Summable w := by
    have h := ((summable_nat_add_iff 1).2 hbase).mul_right r⁻¹
    simpa [w, pow_succ, mul_assoc, hr.ne'] using h
  refine ⟨∑' n, w n, tsum_nonneg (fun n ↦ by dsimp [w]; positivity), fun m ↦ ?_⟩
  have hbound (n : ℕ) : ((n+m : ℕ)+1:ℝ)^k * r^(n+m) ≤ (((m:ℝ)+1)^k*r^m)*w n := by
    dsimp [w]
    rw [Nat.cast_add, pow_add]
    calc _ ≤ ((((m:ℝ)+1)*((n:ℝ)+1))^k)*(r^n*r^m) := by
           gcongr
           nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) n)]
      _ = _ := by rw [mul_pow]; ring
  have hright := hw.mul_left (((m:ℝ)+1)^k*r^m)
  have hleft := hright.of_nonneg_of_le (fun n ↦ by positivity) hbound
  calc _ ≤ _ := hleft.tsum_le_tsum hbound hright
    _ = _ := by rw [tsum_mul_left]; ring

/-- Union over the coordinates of an omitted tensor index. No independence is used here. -/
theorem rectangular_tail_union {ι : Type*} [Fintype ι] (S : Finset (ι → ℕ)) (m : ℕ)
    (w : (ι → ℕ) → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    ∑ x ∈ S.filter (fun x ↦ ∃ i, m < x i), w x ≤
      ∑ i, ∑ x ∈ S.filter (fun x ↦ m < x i), w x := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have hb (j : ι) (_ : j ∈ (Finset.univ : Finset ι)) : 0 ≤ (if m < x j then w x else 0) := by
      split_ifs <;> simp [hw x hx]
    simpa only [ite_eq_left hi] using Finset.single_le_sum hb (Finset.mem_univ i)
  · exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp [hw x hx]

theorem transfer_exponents {x : ℝ} (hx : 0 < x) (a l : ℝ) :
    x^(2*l) * (x^(-(a+3+l)))^2 = x^(-2*(a+3)) := by
  rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
  congr 1
  push_cast
  ring

theorem centering_exponents {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x^3 * (x^a * x^(-(a+2)))^2 = x⁻¹ := by
  have h : a + -(a + 2) = -(2:ℝ) := by ring
  rw [← Real.rpow_add hx, h, Real.rpow_neg hx.le, Real.rpow_two]
  field_simp

/-- With x = log J, the entropy factor beats every fixed log power. -/
theorem entropy_limit (a : ℝ) :
    Tendsto (fun x : ℝ ↦ x^a * exp (2 * √x - x)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (1/2) (by norm_num))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using
      mul_nonneg (Real.rpow_nonneg hx _) (exp_pos _).le
  · filter_upwards [eventually_ge_atTop (16:ℝ)] with x hx
    gcongr
    have hs := Real.sq_sqrt (show 0 ≤ x by linarith)
    nlinarith [sq_nonneg (√x - 4), Real.sqrt_nonneg x]

/-- The dictionary threshold is strict. With x = log J, the exponential coefficient is negative. -/
theorem spectral_limit {ρ c : ℝ} (hρ : 1 < ρ) (hc : 1 / (2 * log ρ) < c) (k : ℝ) :
    Tendsto (fun x : ℝ ↦ x^k * exp ((1/2 - c*log ρ)*x)) atTop (𝓝 0) := by
  have hp := Real.log_pos hρ
  have hb := (div_lt_iff₀ (show 0 < 2 * log ρ by positivity)).mp hc
  convert tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (c*log ρ-1/2) (by linarith) using 1
  ext x
  congr 2
  ring

/-- Natural-number ceiling in the actual spectral dictionary schedule. -/
theorem spectral_ceil {ρ : ℝ} (hρ : 1 < ρ) (c x : ℝ) :
    (ρ ^ ⌈c*x⌉₊)⁻¹ ≤ exp (-(c * log ρ) * x) := by
  have hp := zero_lt_one.trans hρ
  have h := Real.rpow_le_rpow_of_exponent_le hρ.le (Nat.le_ceil (c*x))
  rw [Real.rpow_natCast, Real.rpow_def_of_pos hp] at h
  calc _ ≤ (exp (log ρ * (c*x)))⁻¹ := (inv_le_inv₀ (pow_pos hp _) (exp_pos _)).2 h
    _ = _ := by rw [← Real.exp_neg]; congr 1; ring

/-- A per-level recurrence with edge counts has an exponential-in-total-edges bound. -/
theorem sparse_level_bound (B : ℕ → ℝ) (edges : ℕ → ℕ) (h₀ : 0 ≤ B 0)
    (step : ∀ i, B (i + 1) ≤ (1 + 4 * (edges i : ℝ)) * B i) (L : ℕ) :
    B L ≤ exp (4 * ∑ i ∈ Finset.range L, (edges i : ℝ)) * B 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    calc _ ≤ (1 + 4*(edges L : ℝ)) * B L := step L
      _ ≤ (1 + 4*(edges L : ℝ)) * (exp (4*∑ i ∈ Finset.range L, (edges i : ℝ)) * B 0) := by gcongr
      _ ≤ exp (4*(edges L : ℝ)) * (exp (4*∑ i ∈ Finset.range L, (edges i : ℝ)) * B 0) := by
        gcongr
        linarith only [Real.add_one_le_exp (4*(edges L : ℝ))]
      _ = _ := by ring


noncomputable def auxCount (j : ℕ) : ℕ := ⌈(j : ℝ) / (log j)^3⌉₊

noncomputable def degree (c : ℝ) (j : ℕ) : ℕ := ⌈c * log j⌉₊

noncomputable def riskRate (a : ℝ) (j : ℕ) : ℝ := (log j)^(-(a+2))

private theorem log_groups_atTop : Tendsto (fun j : ℕ ↦ log (j : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem auxCount_eventually_pos : ∀ᶠ j in atTop, 0 < auxCount j := by
  filter_upwards [log_groups_atTop.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with j hx hj
  exact Nat.ceil_pos.mpr (div_pos (by exact_mod_cast hj) (pow_pos hx 3))

/-- The exact auxiliary ceiling allows a fresh-sample mean and an independent auxiliary
mean to be compared at the manuscript's logarithmic RMS rate. -/
theorem sampling_limit (a : ℝ) :
    Tendsto (fun j : ℕ ↦ (log j)^a * (1 + √(j : ℝ) / √(auxCount j : ℝ)) * riskRate a j)
      atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp log_groups_atTop
  have limit : Tendsto (fun j : ℕ ↦ ((log j)⁻¹)^2 + √((log j)⁻¹)) atTop (𝓝 0) := by
    simpa using (hi.pow 2).add (Real.continuous_sqrt.continuousAt.tendsto.comp hi)
  apply squeeze_zero' _ _ limit
  · filter_upwards [log_groups_atTop.eventually_gt_atTop 0] with j hx
    unfold riskRate
    positivity
  · filter_upwards [log_groups_atTop.eventually_gt_atTop 0, auxCount_eventually_pos] with j hx hC
    let x := log (j : ℝ)
    have hx' : 0 < x := hx
    have hC' : (0:ℝ) < auxCount j := by exact_mod_cast hC
    have hceil : (j:ℝ)/x^3 ≤ auxCount j := Nat.le_ceil _
    have hsize : (j:ℝ)/(auxCount j:ℝ) ≤ x^3 := (div_le_iff₀ hC').2 <| by
      simpa only [mul_comm] using (div_le_iff₀ (pow_pos hx' 3)).mp hceil
    have hs : √(j:ℝ)/√(auxCount j:ℝ) ≤ √(x^3) := by
      rw [← sqrt_div (Nat.cast_nonneg j)]
      exact sqrt_le_sqrt hsize
    let v := x^a * x^(-(a+2))
    have hv : 0 ≤ v := mul_nonneg (rpow_nonneg hx'.le _) (rpow_nonneg hx'.le _)
    have hv' : v = (x⁻¹)^2 := by
      dsimp [v]
      rw [← rpow_add hx', show a + -(a+2) = -(2:ℝ) by ring, rpow_neg hx'.le, rpow_two, inv_pow]
    have hroot : √(x^3) * v = √(x⁻¹) := by
      rw [← centering_exponents hx' a, sqrt_mul (pow_nonneg hx'.le 3), sqrt_sq hv]
    change x^a * (1+_) * x^(-(a+2)) ≤ (x⁻¹)^2 + √(x⁻¹)
    calc _ = v + (√(j:ℝ)/√(auxCount j:ℝ))*v := by dsimp [v]; ring
         _ ≤ v + √(x^3)*v := by gcongr
         _ = _ := by rw [hroot, hv']

/-- Deterministic first derivative truncation at the actual, rounded dictionary degree. -/
theorem degree_tail_limit {ρ c : ℝ} (hρ : 1 < ρ) (hc : 1 / (2 * log ρ) < c) :
    Tendsto (fun j : ℕ ↦ √(j:ℝ) * ((degree c j:ℝ)+1)^2 * (ρ^(degree c j))⁻¹)
      atTop (𝓝 0) := by
  have hρ' : 0 < log ρ := log_pos hρ
  have hc' : 0 < c := (by positivity : 0 < 1/(2*log ρ)).trans hc
  have hlim := ((spectral_limit hρ hc 2).comp log_groups_atTop).const_mul ((c+2)^2)
  have limit : Tendsto (fun j : ℕ ↦ (c+2)^2 * ((log j)^2 * exp ((1/2-c*log ρ)*log j)))
      atTop (𝓝 0) := by simpa [Function.comp_def, rpow_two] using hlim
  apply squeeze_zero' _ _ limit
  · exact Eventually.of_forall fun j ↦ by positivity
  · filter_upwards [log_groups_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0:ℕ)] with j hx hj
    let x := log (j:ℝ)
    have hx' : 1 ≤ x := hx
    have hd : (degree c j : ℝ)+1 ≤ (c+2)*x := by
      have := Nat.ceil_lt_add_one (mul_nonneg hc'.le (zero_le_one.trans hx'))
      dsimp [degree, x] at *
      linarith
    have he : √(j:ℝ) = exp (x/2) := by rw [exp_half, exp_log (by exact_mod_cast hj : (0:ℝ)<j)]
    calc _ ≤ √(j:ℝ) * ((c+2)*x)^2 * exp (-(c*log ρ)*x) := by
              gcongr
              exact spectral_ceil hρ c x
         _ = (c+2)^2 * (x^2 * (exp (x/2) * exp (-(c*log ρ)*x))) := by rw [he]; ring
         _ = _ := by rw [← exp_add]; congr 3; ring


/-- The transferred approximation term, the truncation tail, and the entropy contribution
after bounding its fixed polynomial factors. The exponent p can be any fixed real. -/
noncomputable def oracleRemainder (a ℓ β p : ℝ) (j : ℕ) : ℝ :=
  let x := log (j : ℝ)
  x ^ (2 * ℓ) * (x ^ (-(a + 3 + ℓ))) ^ 2 + x ^ (-β) + x ^ p * exp (2 * √x - x)

theorem relative_oracle_remainder (a ℓ β p : ℝ) (hβ : 2 * (a + 2) < β) :
    Tendsto (fun j ↦ oracleRemainder a ℓ β p j / (riskRate a j) ^ 2) atTop (𝓝 0) := by
  let k := 2 * (a + 2)
  have h1 := tendsto_rpow_neg_atTop (y := 2) (by norm_num)
  have h2 := tendsto_rpow_neg_atTop (y := β - k) (by dsimp [k]; linarith)
  have h3 := entropy_limit (p + k)
  have hlim := ((h1.add h2).add h3).comp log_groups_atTop
  apply Tendsto.congr' _ (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by simpa only [add_zero] using hlim)
  filter_upwards [log_groups_atTop.eventually_gt_atTop 0] with j hx
  let x := log (j : ℝ)
  have hx' : 0 < x := hx
  have hinv : ((x ^ (-(a + 2))) ^ 2)⁻¹ = x ^ k := by
    rw [← rpow_mul_natCast hx'.le, ← rpow_neg hx'.le]
    congr 1
    dsimp [k]
    ring
  change x ^ (-(2:ℝ)) + x ^ (-(β - k)) + x ^ (p + k) * exp (2 * √x - x) =
    (x ^ (2 * ℓ) * (x ^ (-(a + 3 + ℓ))) ^ 2 + x ^ (-β) +
      x ^ p * exp (2 * √x - x)) / (x ^ (-(a + 2))) ^ 2
  rw [transfer_exponents hx' a ℓ, div_eq_mul_inv, hinv, add_mul, add_mul,
    mul_right_comm (x ^ p) _ (x ^ k), ← rpow_add hx', ← rpow_add hx', ← rpow_add hx']
  have hfirst : -2 * (a + 3) + k = -(2 : ℝ) := by dsimp [k]; ring
  rw [hfirst, show -β + k = -(β - k) by ring]

end Camel.Rates
