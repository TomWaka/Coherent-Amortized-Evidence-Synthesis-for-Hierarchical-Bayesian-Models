module

public import CamelVerify.OccupancyReadout
public import CamelVerify.ShiftMedian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Shifted token cells and the scalar Deep Sets approximation on the entire padded cube. -/

@[expose] public section

open Set Real
namespace Camel.ShiftCells

abbrev Token (d : ℕ) := Fin d → Icc (0 : ℝ) 1
abbrev Cell (r d : ℕ) := Fin d → Fin (r + 2)

noncomputable def width (N : ℕ) : ℝ := 1 / N
noncomputable def core (N : ℕ) := (1 - width N) / 2
noncomputable def outer (N : ℕ) := (1 + width N) / 2

/-- Four scalar ReLUs as in the repair note, with the shift applied after scaling. -/
noncomputable def trapezoid (N : ℕ) (u : ℝ) :=
  (max 0 (u + outer N) - max 0 (u + core N) - max 0 (u - core N) +
    max 0 (u - outer N)) / width N

private theorem trapezoid_plateaus {N : ℕ} (hN : 0 < N) (u : ℝ) :
    (|u| ≤ core N → trapezoid N u = 1) ∧ (outer N ≤ |u| → trapezoid N u = 0) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hδ : 0 < width N := by dsimp [width]; positivity
  have hδ' : width N ≤ 1 := one_div_le_one_div_of_le (by norm_num) hn |>.trans_eq (by simp)
  have h1 : 0 ≤ core N := by dsimp [core]; linarith
  have h2 : outer N = core N + width N := by dsimp [core,outer]; ring
  unfold trapezoid
  constructor
  · intro h
    obtain ⟨hl,hh⟩ := abs_le.mp h
    rw [max_eq_right (by linarith : 0 ≤ u + outer N), max_eq_right (by linarith : 0 ≤ u + core N),
      max_eq_left (by linarith : u-core N ≤ 0), max_eq_left (by linarith : u-outer N ≤ 0)]
    apply (div_eq_one_iff_eq hδ.ne').mpr; linarith
  · intro h
    rcases le_abs.mp h with h | h
    · rw [max_eq_right (by linarith : 0 ≤ u + outer N),max_eq_right (by linarith : 0 ≤ u+core N),
        max_eq_right (by linarith : 0 ≤ u-core N),max_eq_right (by linarith : 0 ≤ u-outer N)]
      ring
    · rw [max_eq_left (by linarith : u + outer N ≤ 0), max_eq_left (by linarith : u+core N ≤ 0),
        max_eq_left (by linarith : u-core N ≤ 0),max_eq_left (by linarith : u-outer N ≤ 0)]
      simp

noncomputable def offset {N : ℕ} (v : Fin N) := (v.val : ℝ) / N
noncomputable def digit {r N : ℕ} (v : Fin N) (j : Fin (r+2)) (x : ℝ) :=
  trapezoid N ((r : ℝ)*x - offset v - ((j.val : ℝ)-1))

/-- Clip the cell center to the token cube when a cell touches a face. -/
noncomputable def midpoint {r d N : ℕ} (v : Fin N) (c : Cell r d) : Token d := fun i ↦
  ⟨max 0 (min 1 (((c i).val-1+offset v)/(r : ℝ))), le_max_left ..,
    max_le zero_le_one (min_le_left ..)⟩

private theorem core_digit {r N : ℕ} (hr : 0 < r) (v : Fin N) (x : Icc (0 : ℝ) 1)
    (good : ¬ShiftedGrid.Bad (core N) (r*x.val) v) :
    ∃ j : Fin (r+2), |(r : ℝ)*x.val - offset v - ((j.val : ℝ)-1)| ≤ core N ∧
      ∀ i : Fin (r+2), digit v i x = if i=j then 1 else 0 := by
  have hn : 0 < N := Nat.zero_lt_of_lt v.isLt
  have hd : 0 < width N := by dsimp [width]; positivity
  have aδ : core N + width N = 1 - core N := by dsimp [core]; ring
  let t := (r : ℝ)*x.val - offset v
  let k := ⌊t + 1/2⌋
  have low : (k : ℝ) ≤ t+1/2 := Int.floor_le _
  have high : t+1/2 < (k : ℝ)+1 := Int.lt_floor_add_one _
  have off : 0 ≤ offset v := by dsimp [offset]; positivity
  have off' : offset v < 1 := (div_lt_one (by exact_mod_cast hn : 0 < (N:ℝ))).mpr (by exact_mod_cast v.isLt)
  have rng : 0 ≤ (r : ℝ)*x.val ∧ (r : ℝ)*x.val ≤ r :=
    ⟨mul_nonneg (Nat.cast_nonneg _) x.2.1, mul_le_of_le_one_right (Nat.cast_nonneg _) x.2.2⟩
  have kb : -1 ≤ k ∧ k ≤ (r : ℤ) := by
    constructor
    · by_contra! h
      have h' : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      dsimp [t] at high; linarith [rng.1]
    · by_contra! h
      have h' : (r : ℝ)+1 ≤ k := by exact_mod_cast (show (r : ℤ)+1 ≤ k by omega)
      dsimp [t] at low; linarith [rng.2]
  have close : |t-k| ≤ core N := by
    apply abs_le.mpr
    constructor
    · by_contra! h
      apply good
      use k-1
      change (↑(k-1 : ℤ) : ℝ) + offset v + core N < _ ∧ _ < (↑(k-1 : ℤ) : ℝ)+offset v+core N+width N
      push_cast
      dsimp [t] at *
      constructor <;> linarith
    · by_contra! h
      apply good
      use k
      change (k : ℝ)+offset v+core N < _ ∧ _ < (k : ℝ)+offset v+core N+width N
      dsimp [t] at *
      constructor <;> linarith
  let j : Fin (r+2) := ⟨(k+1).toNat, by omega⟩
  have eqn : (j.val : ℝ)-1 = k := by
    have hj : (j.val : ℤ) = k+1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast (show (j.val : ℤ)-1=k by omega)
  refine ⟨j,by simpa only [eqn] using close, ?_⟩
  intro i
  by_cases h : i = j
  · subst i
    simpa only [digit,eqn,if_true] using (trapezoid_plateaus hn (t-k)).1 close
  · rw [ite_eq_right h]
    apply (trapezoid_plateaus hn _).2
    change outer N ≤ |t - ((i.val : ℝ)-1)|
    have hi : i.val ≠ j.val := fun eq ↦ h (Fin.ext eq)
    obtain ⟨hl,hu⟩ := abs_le.mp close
    have id : outer N = 1 - core N := by dsimp [core,outer]; ring
    rcases lt_or_gt_of_ne hi with hl' | hu'
    · have cmp : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast hl'
      linarith [le_abs_self (t - ((i.val : ℝ)-1))]
    · have cmp : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast hu'
      linarith [neg_le_abs (t - ((i.val : ℝ)-1))]

noncomputable def indicator {N d r : ℕ} (v : Fin N) (c : Cell r d) (x : Token d) :=
  max 0 ((∑ i, digit v (c i) (x i)) - d + 1)

noncomputable def index (r d : ℕ) : Cell r d ≃ Fin ((r+2)^d) :=
  Fintype.equivFinOfCardEq (by simp [Cell])

noncomputable def tokenCode (n r : ℕ) {d N : ℕ} (v : Fin N) (x : Token d) : ℝ :=
  ∑ j : Fin ((r+2)^d), ((n+1 : ℕ) : ℝ)^j.val * indicator v ((index r d).symm j) x

/-- At a good shift the ReLU token encoder activates exactly one cell; its clipped center
is within half a mesh width in the token sup norm. -/
theorem cell_selection {r d N : ℕ} (hr : 0 < r) (v : Fin N) (x : Token d)
    (good : ∀ i, ¬ShiftedGrid.Bad (core N) (r * (x i).val) v) :
    ∃ c : Cell r d, (∀ b, indicator v b x = if b=c then 1 else 0) ∧
      dist x (midpoint v c) ≤ 1/(2*r) := by
  classical
  choose c hclose hdigit using fun i ↦ core_digit hr v (x i) (good i)
  refine ⟨c,?_,?_⟩
  · intro b
    simp only [indicator, hdigit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases h : b = c
    · subst b; simp
    · rw [ite_eq_right h, max_eq_left]
      have ss : (Finset.univ.filter (fun i ↦ b i = c i)) ⊂ Finset.univ := by
        apply Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,?_⟩
        intro eqn; apply h; funext i
        have hmem : i ∈ Finset.univ.filter (fun i ↦ b i = c i) := by rw [eqn]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hmem).2
      have num := Finset.card_lt_card ss
      simp only [Finset.card_univ,Fintype.card_fin] at num
      have le : ((Finset.univ.filter (fun i ↦ b i = c i)).card : ℝ)+1 ≤ d := by exact_mod_cast num
      linarith
  · have hp : 0 < (r : ℝ) := by exact_mod_cast hr
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    let z := (((c i).val : ℝ)-1+offset v)/r
    have clip : |(x i).val - max 0 (min 1 z)| ≤ |(x i).val - z| := by
      have h := (((LipschitzWith.id (α := ℝ)).const_min 1).const_max 0).dist_le_mul (x i).val z
      simpa [Real.dist_eq, min_eq_right (x i).2.2, max_eq_right (x i).2.1] using h
    apply clip.trans
    have hh := abs_le.mp (hclose i)
    have hn : 0 ≤ width N := by dsimp [width]; positivity
    have ha : core N ≤ 1/2 := by dsimp [core]; linarith
    dsimp [z]
    rw [abs_le]
    constructor <;> field_simp <;> linarith [hh.1,hh.2]

noncomputable def median (k : ℕ) := (ShiftMedian.shifted_readout k).choose

/-- A scalar shifted-grid Deep Sets readout on the whole cube. The encoder is the explicit
four-ReLU cell test followed by the fixed base-code sum. Each interpolation dictionary has
at most `((r+2)^d)^n` entries. The same median expression works for all inputs. -/
theorem scalar_approximation_bounded {r n d : ℕ} (hr : 0 < r) (f : (Fin n → Token d) → ℝ)
    (invar : ∀ (σ : Equiv.Perm (Fin n)) z, f (z ∘ σ) = f z)
    (lip : LipschitzWith 1 f) (bound : ∀ z, |f z| ≤ 1) :
    let N := 2*(n*d)+1
    ∃ (centers : Fin N → Finset ℤ) (label : Fin N → ℤ → ℝ) (med : ShiftMedian.Expr (Fin N)),
      med = median (n*d) ∧ (∀ v c, c ∈ centers v → |label v c| ≤ 1 ∧ c.natAbs ≤ (n+1)^((r+2)^d)) ∧
      (∀ v, (centers v).card ≤ ((r+2)^d)^n) ∧
      (∀ v t, |OccupancyReadout.readout (centers v) (label v) t| ≤ 1) ∧
      ∀ z : Fin n → Token d,
        |med.eval (fun v ↦ OccupancyReadout.readout (centers v) (label v)
          (∑ i, tokenCode n r v (z i))) - f z| ≤ 1/(2*r) := by
  classical
  let N := 2*(n*d)+1
  choose centers label size coeff bounded near using fun v : Fin N ↦ OccupancyReadout.midpoint_lookup_bounded
    (fun j ↦ midpoint v ((index r d).symm j)) f invar lip bound
  let med := median (n*d)
  have works := (ShiftMedian.shifted_readout (n*d)).choose_spec
  refine ⟨centers,label,med,rfl,coeff,size,bounded,?_⟩
  intro z
  let e : Fin n × Fin d ≃ Fin (n*d) := Fintype.equivFinOfCardEq (by simp)
  let t := fun s ↦ (r : ℝ) * (z (e.symm s).1 (e.symm s).2).val
  apply works t (core N)
  intro v good
  have ok (i : Fin n) (j : Fin d) : ¬ShiftedGrid.Bad (core N) (r*(z i j).val) v := by
    simpa [t] using good (e (i,j))
  choose c one close using fun i ↦ cell_selection hr v (z i) (ok i)
  let assignment := fun i ↦ index r d (c i)
  have term (i) : tokenCode n r v (z i) = ((n+1 : ℕ) : ℝ) ^ (assignment i).val := by
    unfold tokenCode
    simp only [one]
    have iff (j : Fin ((r+2)^d)) : (index r d).symm j = c i ↔ j = assignment i :=
      (index r d).symm_apply_eq
    simp [iff]
  simp_rw [term]
  apply near v assignment z _ (by positivity)
  intro i
  simpa [assignment] using close i

theorem scalar_approximation {r n d : ℕ} (hr : 0 < r) (f : (Fin n → Token d) → ℝ)
    (invar : ∀ (σ : Equiv.Perm (Fin n)) z, f (z ∘ σ) = f z)
    (lip : LipschitzWith 1 f) (bound : ∀ z, |f z| ≤ 1) :
    let N := 2*(n*d)+1
    ∃ (centers : Fin N → Finset ℤ) (label : Fin N → ℤ → ℝ) (med : ShiftMedian.Expr (Fin N)),
      (∀ v, (centers v).card ≤ ((r+2)^d)^n) ∧
      (∀ v t, |OccupancyReadout.readout (centers v) (label v) t| ≤ 1) ∧
      ∀ z : Fin n → Token d,
        |med.eval (fun v ↦ OccupancyReadout.readout (centers v) (label v)
          (∑ i, tokenCode n r v (z i))) - f z| ≤ 1/(2*r) := by
  obtain ⟨c,l,e,_,_,size,bd,near⟩ := scalar_approximation_bounded hr f invar lip bound
  exact ⟨c,l,e,size,bd,near⟩


/-- Parallel scalar blocks with the shared token code give the Euclidean vector error at
the paper's rounded grid resolution. Centers, labels and median circuits precede the data. -/
theorem vector_approximation_bounded {r n d K : ℕ} (hr : 0 < r)
    (f : Fin K → (Fin n → Token d) → ℝ)
    (invar : ∀ j (σ : Equiv.Perm (Fin n)) z, f j (z ∘ σ) = f j z)
    (lip : ∀ j, LipschitzWith 1 (f j)) (bound : ∀ j z, |f j z| ≤ 1)
    (L ε : ℝ) (hL : 0 ≤ L) (hε : 0 ≤ ε) (mesh : L * sqrt K ≤ 2*r*ε) :
    let N := 2*(n*d)+1
    ∃ (centers : Fin K → Fin N → Finset ℤ) (label : Fin K → Fin N → ℤ → ℝ)
      (med : Fin K → ShiftMedian.Expr (Fin N)),
      (∀ j, med j = median (n*d)) ∧ (∀ j v c, c ∈ centers j v → |label j v c| ≤ 1 ∧ c.natAbs ≤ (n+1)^((r+2)^d)) ∧
      (∀ j v, (centers j v).card ≤ ((r+2)^d)^n) ∧ ∀ z : Fin n → Token d,
       ‖(WithLp.toLp 2 (fun j ↦ L * (med j).eval (fun v ↦
          OccupancyReadout.readout (centers j v) (label j v) (∑ i, tokenCode n r v (z i)))) -
        WithLp.toLp 2 (fun j ↦ L * f j z) : EuclideanSpace ℝ (Fin K))‖ ≤ ε := by
  choose centers label med common coeff size _ near using fun j ↦ scalar_approximation_bounded hr (f j) (invar j) (lip j) (bound j)
  refine ⟨centers,label,med,common,coeff,size,?_⟩
  intro z
  let err := fun j ↦ (med j).eval (fun v ↦ OccupancyReadout.readout (centers j v) (label j v)
    (∑ i, tokenCode n r v (z i))) - f j z
  let E := L / (2*r)
  have maxerr (j) : |L * err j| ≤ E := by
    rw [abs_mul,abs_of_nonneg hL]
    simpa [E,div_eq_mul_inv] using mul_le_mul_of_nonneg_left (near j z) hL
  have pos : 0 ≤ E := by dsimp [E]; positivity
  have vec (v : EuclideanSpace ℝ (Fin K)) (hv : ∀ j, |v j| ≤ E) : ‖v‖ ≤ sqrt K * E := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) pos)).mp
    rw [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    calc _ ≤ ∑ _ : Fin K, E^2 := Finset.sum_le_sum fun j _ ↦ by
              simpa using pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
         _ = _ := by simp
  apply le_trans (vec _ fun j ↦ by simpa [err, mul_sub] using maxerr j)
  dsimp [E]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [mesh]

theorem vector_approximation {r n d K : ℕ} (hr : 0 < r)
    (f : Fin K → (Fin n → Token d) → ℝ)
    (invar : ∀ j (σ : Equiv.Perm (Fin n)) z, f j (z ∘ σ) = f j z)
    (lip : ∀ j, LipschitzWith 1 (f j)) (bound : ∀ j z, |f j z| ≤ 1)
    (L ε : ℝ) (hL : 0 ≤ L) (hε : 0 ≤ ε) (mesh : L * sqrt K ≤ 2*r*ε) :
    let N := 2*(n*d)+1
    ∃ (centers : Fin K → Fin N → Finset ℤ) (label : Fin K → Fin N → ℤ → ℝ)
      (med : Fin K → ShiftMedian.Expr (Fin N)),
      (∀ j v, (centers j v).card ≤ ((r+2)^d)^n) ∧ ∀ z : Fin n → Token d,
       ‖(WithLp.toLp 2 (fun j ↦ L * (med j).eval (fun v ↦
          OccupancyReadout.readout (centers j v) (label j v) (∑ i, tokenCode n r v (z i)))) -
        WithLp.toLp 2 (fun j ↦ L * f j z) : EuclideanSpace ℝ (Fin K))‖ ≤ ε := by
  obtain ⟨c,l,e,_,_,size,near⟩ := vector_approximation_bounded hr f invar lip bound L ε hL hε mesh
  exact ⟨c,l,e,size,near⟩


end Camel.ShiftCells
