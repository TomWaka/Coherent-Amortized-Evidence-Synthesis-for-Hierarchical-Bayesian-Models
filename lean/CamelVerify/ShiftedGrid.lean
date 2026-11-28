module

public import CamelVerify.DeepSets
public import Mathlib.Tactic

/-! The shifted grid and the all-radii covering estimate in the CAMEL repair note. -/

@[expose] public section

open Real

namespace Camel.ShiftedGrid

/-- Membership in an open transition interval at scaled input `t`, before the shift. -/
def Bad {N : ℕ} (a t : ℝ) (v : Fin N) : Prop :=
  ∃ k : ℤ, (k : ℝ) + (v.val : ℝ) / N + a < t ∧
    t < (k : ℝ) + (v.val : ℝ) / N + a + 1 / N

private theorem transition_floor {N : ℕ} (hN : 0 < N) (a t : ℝ)
    (v : Fin N) (k : ℤ)
    (h₁ : (k : ℝ) + (v.val : ℝ) / N + a < t)
    (h₂ : t < (k : ℝ) + (v.val : ℝ) / N + a + 1 / N) :
    ⌊(N : ℝ) * (t - a)⌋ = k * N + v.val := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  field_simp at h₁ h₂
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> nlinarith

theorem unique_bad {N : ℕ} (hN : 0 < N) {a t : ℝ} {u v : Fin N}
    (hu : Bad a t u) (hv : Bad a t v) : u = v := by
  obtain ⟨k, hk, hk'⟩ := hu
  obtain ⟨l, hl, hl'⟩ := hv
  have h := (transition_floor hN a t u k hk hk').symm.trans (transition_floor hN a t v l hl hl')
  have hm := congrArg (fun z : ℤ ↦ z % N) h
  have h1 : (u.val : ℤ) < N := by exact_mod_cast u.isLt
  have h2 : (v.val : ℤ) < N := by exact_mod_cast v.isLt
  simp only [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) h1,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) h2] at hm
  apply Fin.ext
  exact_mod_cast hm

/-- Of the `2m+1` shifts, at least `m+1` work for all `m` scalar input coordinates. -/
theorem good_majority (m : ℕ) (t : Fin m → ℝ) (a : ℝ) :
    ∃ good : Finset (Fin (2*m+1)), m < good.card ∧
      ∀ v ∈ good, ∀ i, ¬Bad a (t i) v := by
  classical
  let pick (i : Fin m) : Fin (2*m+1) :=
    if h : ∃ v : Fin (2*m+1), Bad a (t i) v then h.choose else 0
  let excluded := Finset.univ.image pick
  refine ⟨Finset.univ \ excluded, ?_, ?_⟩
  · have hc : excluded.card ≤ m := by
      simpa [excluded] using (Finset.card_image_le (s := Finset.univ) (f := pick))
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · intro v hv i hi
    apply (Finset.mem_sdiff.mp hv).2
    have hex : ∃ w : Fin (2*m+1), Bad a (t i) w := ⟨v, hi⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    simp only [pick, dite_eq_left hex]
    exact unique_bad (by omega) hex.choose_spec hi

/-- The parameter-cube grid estimate from a sensitivity bounded by `exp (C*P)`. -/
theorem entropy_all_radii {P T C δ : ℝ} (hp : 1 ≤ P) (ht : 1 ≤ T)
    (hc : 0 ≤ C) (hd : 0 < δ) :
    P * log (1 + 4 * exp (C*P) / δ) ≤
      (C+2) * P^2 * log (exp 1 + P*(T+1)/δ) := by
  let q := exp 1 + P*(T+1)/δ
  have hp0 : 0 ≤ P := by linarith
  have hprod : 2 ≤ P*(T+1) := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr ht)]
  have hx : 1 ≤ exp (C*P) := Real.one_le_exp (mul_nonneg hc hp0)
  have he : 1 ≤ exp 1 := Real.one_le_exp (by norm_num)
  have hq : 1 + 2/δ ≤ q := by
    dsimp [q]
    gcongr
  have hqn : 0 < q := lt_of_lt_of_le (by positivity : 0 < 1 + 2/δ) hq
  have hlog : 1 ≤ log q := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    dsimp [q]
    have : 0 ≤ P * (T+1) / δ := by positivity
    linarith
  have hquad : 1+4/δ ≤ q^2 := by
    have hn : 0 ≤ 2/δ := by positivity
    have hs := sq_le_sq' (show -(q) ≤ 1+2/δ by linarith) hq
    calc 1+4/δ = 1+2*(2/δ) := by ring
         _ ≤ (1+2/δ)^2 := by
           generalize 2/δ = z
           nlinarith [sq_nonneg z]
         _ ≤ q^2 := hs
  have hb : 1 + 4 * exp (C*P) / δ ≤ exp (C*P) * q^2 := by
    calc _ ≤ exp (C*P) + 4 * exp (C*P) / δ := by linarith
      _ = exp (C*P) * (1+4/δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hquad (Real.exp_pos _).le
  have hl := Real.log_le_log (show 0 < 1+4*exp (C*P)/δ by positivity) hb
  rw [Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hqn.ne'), Real.log_exp, Real.log_pow] at hl
  have h₁ : C*P ≤ C*P*log q := le_mul_of_one_le_right (mul_nonneg hc hp0) hlog
  have h₂ : 2*log q ≤ P*(2*log q) := le_mul_of_one_le_left (by linarith) hp
  change _ ≤ (C+2)*P^2*log q
  calc _ ≤ P * (C*P + 2*log q) := mul_le_mul_of_nonneg_left (by simpa using hl) hp0
    _ ≤ P * (C*P*log q + P*(2*log q)) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hp0
    _ = _ := by ring

end Camel.ShiftedGrid
