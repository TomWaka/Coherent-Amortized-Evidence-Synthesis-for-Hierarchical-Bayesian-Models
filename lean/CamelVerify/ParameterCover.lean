module

public import CamelVerify.ClusterExperiment
public import CamelVerify.ShiftedGrid

/-! Internal covers of the bounded parameter sieve in the metric used by clustered ERM. -/

@[expose] public section

open Real Set
namespace Camel.ParameterCover
open ClusterExperiment

abbrev Cube (P : ℕ) := Fin P → Icc (-2 : ℝ) 2

/-- Grid centers belong to the parameter cube, including at radii larger than its diameter. -/
theorem internal_grid {P K : ℕ} {D : Type*} (f : Cube P → D → Coeff K)
    {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ)
    (hlip : ∀ x y d, ‖f x d - f y d‖ ≤ L * dist x y) :
    HasInternalNet f δ ((⌊4 * L / δ⌋₊ + 1) ^ P) := by
  let h := δ / L
  have hp : 0 < h := div_pos hd hL
  let n := ⌊4 * L / δ⌋₊ + 1
  let axis (i : Fin n) : Icc (-2 : ℝ) 2 :=
    ⟨-2 + (i : ℝ) * h, by
      have hi : i.val ≤ ⌊4 * L / δ⌋₊ := Nat.le_of_lt_succ i.isLt
      have hr : (i : ℝ) ≤ 4 * L / δ := (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
      have le := mul_le_mul_of_nonneg_right hr hp.le
      have eqn : 4 * L / δ * h = 4 := by dsimp [h]; field_simp
      exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg i.val) hp.le], by linarith⟩⟩
  let pick (x : Icc (-2 : ℝ) 2) : Fin n :=
    ⟨⌊(x.val + 2) / h⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor (by
      change (x.val + 2) / (δ / L) ≤ 4 * L / δ
      rw [div_div_eq_mul_div]
      gcongr; linarith [x.2.2]))⟩
  have near (x : Icc (-2 : ℝ) 2) : dist x (axis (pick x)) ≤ h := by
    have hn : 0 ≤ x.val + 2 := by linarith [x.2.1]
    have low := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hn hp.le))
    have high := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((x.val + 2) / h))
    change |x.val - (-2 + (⌊(x.val + 2) / h⌋₊ : ℝ) * h)| ≤ h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let e : (Fin P → Fin n) ≃ Fin (n ^ P) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun k j ↦ axis (e.symm k j), fun x ↦ ⟨e (fun j ↦ pick (x j)), fun d ↦ ?_⟩⟩
  simp only [Equiv.symm_apply_apply]
  calc _ ≤ L * dist x (fun j ↦ axis (pick (x j))) := hlip _ _ _
       _ ≤ L * h := mul_le_mul_of_nonneg_left ((dist_pi_le_iff hp.le).mpr fun j ↦ near _) hL.le
       _ = δ := by dsimp [h]; field_simp

/-- The logarithm of the least internal cover, with the convention used in the ERM theorem. -/
theorem entropy {P K : ℕ} {D : Type*} (f : Cube P → D → Coeff K)
    {C T δ : ℝ} (hP : 1 ≤ P) (hC : 0 ≤ C) (hT : 1 ≤ T) (hd : 0 < δ)
    (hlip : ∀ x y d, ‖f x d - f y d‖ ≤ exp (C * P) * dist x y) :
    atCover f δ (fun n ↦ log n) ≤ ((C + 2) * (P : ℝ)^2 * log (exp 1 + P*(T+1)/δ) : ℝ) := by
  classical
  let L := exp (C * P)
  let n := ⌊4 * L / δ⌋₊ + 1
  have grid : HasInternalNet f δ (n ^ P) := internal_grid f (exp_pos _) hd hlip
  have ex : ∃ k, HasInternalNet f δ k := ⟨_, grid⟩
  have positive : 0 < Nat.find ex := by
    obtain ⟨_, cov⟩ := Nat.find_spec ex
    obtain ⟨i,_⟩ := cov (fun _ ↦ ⟨0, by constructor <;> norm_num⟩)
    exact Nat.zero_lt_of_lt i.isLt
  have count : (Nat.find ex : ℝ) ≤ (n : ℝ)^P := by exact_mod_cast Nat.find_min' ex grid
  have axis : (n : ℝ) ≤ 1 + 4 * L / δ := by
    dsimp [n]; push_cast
    linarith [Nat.floor_le (show 0 ≤ 4*L/δ by dsimp [L]; positivity)]
  simp only [atCover, dite_eq_left ex, WithTop.coe_le_coe]
  calc _ ≤ log ((n : ℝ)^P) := log_le_log (by exact_mod_cast positive) count
       _ = (P : ℝ) * log n := log_pow _ _
       _ ≤ (P : ℝ) * log (1 + 4 * L / δ) := by
         gcongr
       _ ≤ _ := ShiftedGrid.entropy_all_radii (by exact_mod_cast hP) hT hC hd

end Camel.ParameterCover
