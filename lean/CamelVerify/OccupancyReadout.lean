module

public import CamelVerify.DeepSets
public import Mathlib.Logic.Equiv.Fintype

/-! Pooled base codes, matching by occupancy, and the ReLU lookup on integer centers. -/

@[expose] public section

namespace Camel.OccupancyReadout
open Finset

def count {n M : ℕ} (f : Fin n → Fin M) (j : Fin M) := Fintype.card {i // f i = j}

def code {M : ℕ} (B : ℕ) (a : Fin M → ℕ) : ℕ := ∑ j, a j * B ^ (j : ℕ)

private theorem split_code {M B : ℕ} (a : Fin (M+1) → ℕ) :
    code B a = a 0 + B * code B (fun j : Fin M ↦ a j.succ) := by
  simp only [code, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem digits {M B : ℕ} (hB : 0 < B) (a : Fin M → ℕ) (ha : ∀ j, a j < B) :
    code B a < B ^ M ∧ ∀ b : Fin M → ℕ, (∀ j, b j < B) → code B a = code B b → a = b := by
  induction M with
  | zero => exact ⟨by simp [code], fun _ _ _ ↦ Subsingleton.elim _ _⟩
  | succ M ih =>
    obtain ⟨lt, unique⟩ := ih (fun j ↦ a j.succ) (fun j ↦ ha j.succ)
    constructor
    · rw [split_code, pow_succ']
      nlinarith [Nat.mul_le_mul_left B (Nat.succ_le_of_lt lt), ha 0]
    · intro b hb eqn
      rw [split_code, split_code (a := b)] at eqn
      have same := congrArg (fun x ↦ x % B) eqn
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at same
      have eqtail := Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel (same ▸ eqn))
      have tail := unique (fun j ↦ b j.succ) (fun j ↦ hb _) eqtail
      funext i
      exact Fin.cases same (congrFun tail) i

/-- The fixed sum of token codes is the base encoding of the occupancy digits. It is below
the first unused power and equal pooled codes match exactly up to a row permutation. -/
theorem pooled_code {n M : ℕ} (f : Fin n → Fin M) :
    (∑ i, (n+1)^(f i : ℕ)) = code (n+1) (count f) ∧
    code (n+1) (count f) < (n+1)^M ∧
    ∀ g : Fin n → Fin M, code (n+1) (count f) = code (n+1) (count g) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i, g (σ i) = f i := by
  classical
  have bound (g : Fin n → Fin M) j : count g j < n+1 := Nat.lt_succ_of_le (by
    simpa [count] using Fintype.card_le_of_injective (Subtype.val : {i // g i = j} → Fin n)
      Subtype.val_injective)
  obtain ⟨lt, unique⟩ := digits (Nat.zero_lt_succ n) (count f) (bound f)
  refine ⟨?_, lt, ?_⟩
  · unfold code count
    calc _ = ∑ i : Fin n, ∑ j : Fin M, if f i = j then (n+1)^j.val else 0 := by simp
         _ = _ := by
           rw [Finset.sum_comm]
           apply Finset.sum_congr rfl
           intro j _
           simp [← Finset.sum_filter, Fintype.card_subtype]
  · intro g
    constructor
    · intro eqn
      have ct := unique _ (bound g) eqn
      let e (j) : {i // f i = j} ≃ {i // g i = j} := Fintype.equivOfCardEq (congrFun ct j)
      exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
    · rintro ⟨σ,hσ⟩
      have eqn (j : Fin M) : count f j = count g j := Fintype.card_congr
        (σ.subtypeEquiv (fun i ↦ by rw [hσ i]) : {i // f i = j} ≃ {i // g i = j})
      rw [funext eqn]

/-- The exact three-ReLU hat in the readout. -/
noncomputable def hat (c : ℤ) (t : ℝ) :=
  max 0 (1 - max 0 (t - c) - max 0 (c - t))

private theorem hat_eq (c : ℤ) (t : ℝ) : hat c t = max 0 (1 - |t-c|) := by
  unfold hat
  by_cases h : 0 ≤ t-c
  · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (show c-t ≤ 0 by linarith), sub_zero]
  · have h' : t-c ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos h', max_eq_left h', max_eq_right (show 0 ≤ c-t by linarith)]
    congr 1; ring

private theorem hat_mass (s : Finset ℤ) (t : ℝ) : ∑ c ∈ s, hat c t ≤ 1 := by
  classical
  let k := ⌊t⌋
  let pair : Finset ℤ := {k,k+1}
  have lo : (k : ℝ) ≤ t := Int.floor_le _
  have hi : t < (k : ℝ)+1 := Int.lt_floor_add_one _
  have supp (c : ℤ) (hc : c ∉ pair) : hat c t = 0 := by
    simp only [pair, mem_insert, mem_singleton, not_or] at hc
    have alt : c ≤ k-1 ∨ k+2 ≤ c := by omega
    rw [hat_eq, max_eq_left]
    rcases alt with h | h
    · have h' : (c : ℝ) ≤ (k : ℝ)-1 := by exact_mod_cast h
      linarith [le_abs_self (t-c)]
    · have h' : (k : ℝ)+2 ≤ (c : ℝ) := by exact_mod_cast h
      linarith [neg_le_abs (t-c)]
  have same : ∑ c ∈ s ∩ pair, hat c t = ∑ c ∈ s, hat c t :=
    Finset.sum_subset Finset.inter_subset_left (fun c hc h ↦ supp c (fun hp ↦ h (mem_inter.mpr ⟨hc,hp⟩)))
  rw [← same]
  apply (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun j _ _ ↦ le_max_left ..)).trans
  change ∑ c ∈ ({k,k+1} : Finset ℤ), hat c t ≤ 1
  rw [Finset.sum_pair (by omega : k ≠ k+1), hat_eq, hat_eq, Int.cast_add, Int.cast_one]
  rw [abs_of_nonneg (by linarith : 0 ≤ t-k), abs_of_nonpos (by linarith : t-(k+1) ≤ 0)]
  rw [max_eq_right (by linarith : 0 ≤ 1-(t-k)), max_eq_right (by linarith : 0 ≤ 1-(-(t-(k+1))))]
  linarith

noncomputable def readout (s : Finset ℤ) (label : ℤ → ℝ) (t : ℝ) := ∑ c ∈ s, label c * hat c t

/-- Exact interpolation at every stored integer code and a global output envelope even
between codes and beyond both ends of the dictionary. -/
theorem lookup (s : Finset ℤ) (label : ℤ → ℝ) (A : ℝ) (hA : 0 ≤ A) (hl : ∀ c ∈ s, |label c| ≤ A) :
    (∀ c ∈ s, readout s label c = label c) ∧ ∀ t, |readout s label t| ≤ A := by
  constructor
  · intro c hc
    simp [readout, hat_eq, DeepSets.integer_hat, hc]
  · intro t
    calc |readout s label t| ≤ ∑ c ∈ s, |label c * hat c t| := Finset.abs_sum_le_sum_abs ..
         _ ≤ ∑ c ∈ s, A * hat c t := by
           apply Finset.sum_le_sum
           intro c hc
           rw [abs_mul, abs_of_nonneg (show 0 ≤ hat c t from le_max_left ..)]
           exact mul_le_mul_of_nonneg_right (hl c hc) (le_max_left ..)
         _ ≤ A := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hA (hat_mass s t)

/-- All ordered cell assignments produce at most `M^n` stored integers. Their labels
are well defined for a permutation-invariant target. A matched token array inherits
the midpoint approximation error, and the readout stays bounded for every real input. -/
theorem midpoint_lookup_bounded {X : Type*} [PseudoMetricSpace X] {n M : ℕ} (mid : Fin M → X)
    (f : (Fin n → X) → ℝ) (invar : ∀ (σ : Equiv.Perm (Fin n)) z, f (z ∘ σ) = f z)
    (lip : LipschitzWith 1 f) (bound : ∀ z, |f z| ≤ 1) :
    ∃ (centers : Finset ℤ) (label : ℤ → ℝ), centers.card ≤ M ^ n ∧ (∀ c ∈ centers, |label c| ≤ 1 ∧ c.natAbs ≤ (n+1)^M) ∧
      (∀ t, |readout centers label t| ≤ 1) ∧
      ∀ (cell : Fin n → Fin M) (z : Fin n → X) (ε : ℝ), 0 ≤ ε →
        (∀ i, dist (z i) (mid (cell i)) ≤ ε) →
        |readout centers label (∑ i, ((n + 1 : ℕ) : ℝ) ^ (cell i : ℕ)) - f z| ≤ ε := by
  classical
  let enc := fun cell : Fin n → Fin M ↦ (code (n+1) (count cell) : ℤ)
  let centers := Finset.univ.image enc
  have stored (c : ℤ) (h : c ∈ centers) : ∃ a, enc a = c := by
    simpa [centers] using h
  let label := fun c ↦ if h : c ∈ centers then f (mid ∘ (stored c h).choose) else 0
  have lab (c) (h : c ∈ centers) : |label c| ≤ 1 := by
    simp only [label,dite_eq_left h]; exact bound _
  obtain ⟨exactAt, size⟩ := lookup centers label 1 zero_le_one lab
  refine ⟨centers,label,?_,?_,size,?_⟩
  · simpa [centers] using (Finset.card_image_le (s := Finset.univ) (f := enc))
  · intro c h
    refine ⟨lab c h,?_⟩
    obtain ⟨a,rfl⟩ := stored c h
    exact (pooled_code a).2.1.le
  · intro cell z ε hε close
    have h : enc cell ∈ centers := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let rep := (stored (enc cell) h).choose
    have eqn : enc rep = enc cell := (stored (enc cell) h).choose_spec
    have eqCode : code (n+1) (count rep) = code (n+1) (count cell) := by
      dsimp only [enc] at eqn
      exact_mod_cast eqn
    obtain ⟨σ,perm⟩ := ((pooled_code rep).2.2 cell).mp eqCode
    have lv : label (enc cell) = f (mid ∘ cell) := by
      simp only [label,dite_eq_left h]
      change f (mid ∘ rep) = _
      have perm' : mid ∘ rep = (mid ∘ cell) ∘ σ := funext fun i ↦ congrArg mid (perm i).symm
      rw [perm',invar]
    have castCode : ∑ i, ((n+1 : ℕ) : ℝ) ^ (cell i : ℕ) = (enc cell : ℝ) := by
      dsimp [enc]; exact_mod_cast (pooled_code cell).1
    rw [castCode,exactAt _ h,lv]
    have d : dist (mid ∘ cell) z ≤ ε :=
      (dist_pi_le_iff hε).mpr fun i ↦ (dist_comm _ _).trans_le (close i)
    simpa [Real.dist_eq] using (lip.dist_le_mul (mid ∘ cell) z).trans (by simpa using d : _ ≤ ε)

theorem midpoint_lookup {X : Type*} [PseudoMetricSpace X] {n M : ℕ} (mid : Fin M → X)
    (f : (Fin n → X) → ℝ) (invar : ∀ (σ : Equiv.Perm (Fin n)) z, f (z ∘ σ) = f z)
    (lip : LipschitzWith 1 f) (bound : ∀ z, |f z| ≤ 1) :
    ∃ (centers : Finset ℤ) (label : ℤ → ℝ), centers.card ≤ M ^ n ∧
      (∀ t, |readout centers label t| ≤ 1) ∧
      ∀ (cell : Fin n → Fin M) (z : Fin n → X) (ε : ℝ), 0 ≤ ε →
        (∀ i, dist (z i) (mid (cell i)) ≤ ε) →
        |readout centers label (∑ i, ((n + 1 : ℕ) : ℝ) ^ (cell i : ℕ)) - f z| ≤ ε := by
  obtain ⟨c,l,size,_,bd,near⟩ := midpoint_lookup_bounded mid f invar lip bound
  exact ⟨c,l,size,bd,near⟩


end Camel.OccupancyReadout
