module

public import CamelVerify.Learning
public import CamelVerify.SpectralTail
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The second-moment coefficient estimate for the shrinking spectral process. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset

open scoped ENNReal

namespace Camel.SpectralFluctuation

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- The centered iid coefficient in the empirical process scaling. -/
noncomputable def fluctuation {J : ℕ} (a : Ω → ℝ) (s : Fin J → Ω) :=
  (√(J : ℝ))⁻¹ * ∑ i, (a (s i) - ∫ w, a w ∂P)

private theorem norm_two {W : Type*} [MeasurableSpace W] {μ : Measure W} {f : W → ℝ}
    (h : MemLp f 2 μ) : lpNorm f 2 μ = √(∫ w, (f w)^2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h.aestronglyMeasurable, Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs, one_div]

/-- No loss in sample size or constant at moment order two. -/
theorem coefficient_fluctuation {J : ℕ} (hJ : 0 < J) {a : Ω → ℝ} (ha : MemLp a 2 P) :
    let ν := Measure.pi (fun _ : Fin J ↦ P)
    MemLp (fluctuation P a) 2 ν ∧
      lpNorm (fluctuation P a) 2 ν = √(variance a P) ∧
      lpNorm (fluctuation P a) 2 ν ≤ lpNorm a 2 P := by
  intro ν
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hs := sqrt_pos.mpr hj
  have avg : MemLp (Learning.auxMean (C := J) a) 2 ν :=
    (memLp_finsetSum univ fun i _ ↦ ha.comp_measurePreserving (measurePreserving_eval _ i)).const_mul _
  have form (s : Fin J → Ω) :
      fluctuation P a s = √(J:ℝ) * (Learning.auxMean a s - ∫ w, a w ∂P) := by
    simp only [fluctuation, Learning.auxMean, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    linear_combination -((∑ i, a (s i)) - J * ∫ w, a w ∂P) * (sq_sqrt hj.le)
  have mem : MemLp (fluctuation P a) 2 ν := by
    simpa only [funext form, Pi.sub_apply] using (avg.sub (memLp_const (∫ w, a w ∂P))).const_mul (√(J:ℝ))
  have eqn (s : Fin J → Ω) : (fluctuation P a s)^2 =
      J * ((∫ w, a w ∂P) - Learning.auxMean a s)^2 := by
    rw [form, mul_pow, sq_sqrt hj.le]; ring
  have norm := norm_two mem
  simp_rw [eqn] at norm
  rw [integral_const_mul, Learning.aux_mse P hJ ha, show (J:ℝ) * (variance a P / J) = variance a P by field_simp] at norm
  refine ⟨mem, norm, ?_⟩
  rw [norm, norm_two ha, variance_eq_sub ha]
  exact sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))

/-- Finite iid centering preserves membership in every probability-space Lᵖ. -/
theorem fluctuation_memLp {p : ℝ≥0∞} {J : ℕ} {a : Ω → ℝ} (ha : MemLp a p P) :
    MemLp (fluctuation (J := J) P a) p (Measure.pi (fun _ : Fin J ↦ P)) := by
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro i _
  exact (ha.comp_measurePreserving (measurePreserving_eval _ i)).sub (memLp_const _)

/-- The omitted coefficient fluctuations have a summable sequence of weighted L²
norms, with one bound for all degrees and all positive sample sizes. -/
theorem omitted_norm_sum_lp {p : ℝ≥0∞} (K : ℝ) (hK : 0 ≤ K)
    (moment : ∀ {J : ℕ}, 0 < J → ∀ {a : Ω → ℝ}, MemLp a p P →
      lpNorm (fluctuation (J := J) P a) p (Measure.pi (fun _ : Fin J ↦ P)) ≤ K * lpNorm a p P)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Ω → ℝ) (γ : (Fin d → ℕ) → Ω → ℝ),
    MemLp H p P → (∀ k, AEStronglyMeasurable (γ k) P) →
    (∀ k w, |γ k w| ≤ H w * r^(∑ i, k i)) →
    ∀ m J : ℕ, 0 < J →
    let W := fun k : {k : Fin d → ℕ // m < SpectralTail.topDegree k} ↦
      ((SpectralTail.topDegree k.val : ℝ)+1)^2 *
        lpNorm (fluctuation P (γ k.val)) p (Measure.pi (fun _ : Fin J ↦ P))
    Summable W ∧ ∑' k, W k ≤ C * ((m:ℝ)+1)^2 * r^m * lpNorm H p P := by
  obtain ⟨C,hC,tail⟩ := SpectralTail.rectangular_tsum_tail hr hr' d 2
  refine ⟨C*K,mul_nonneg hC hK, ?_⟩
  intro H γ hH hγ decay m J hJ W
  obtain ⟨summ, mass⟩ := tail m
  let geom := fun k : {k : Fin d → ℕ // m < SpectralTail.topDegree k} ↦
    ((SpectralTail.topDegree k.val : ℝ)+1)^2 * r^(∑ i, k.val i)
  have major : ∀ k, W k ≤ geom k * (K * lpNorm H p P) := by
    intro k
    let t := r^(∑ i, k.val i)
    have ht : 0 ≤ t := pow_nonneg hr.le _
    have hscaled : MemLp (t • H) p P := hH.const_smul t
    have bd (w) : ‖γ k.val w‖ ≤ (t • H) w := (decay _ w).trans_eq (mul_comm ..)
    have hcoef := hscaled.mono (hγ k.val) (ae_of_all _ fun w ↦ (bd w).trans (le_abs_self _))
    have e := (moment hJ hcoef).trans (mul_le_mul_of_nonneg_left (lpNorm_mono_real hscaled bd) hK)
    rw [lpNorm_const_smul] at e
    change _ ≤ K * (‖t‖ * lpNorm H p P) at e
    rw [Real.norm_of_nonneg ht] at e
    exact (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans_eq (by dsimp [geom,t]; ring)
  have nonneg (k) : 0 ≤ W k := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hs : Summable (fun k ↦ geom k * (K * lpNorm H p P)) := summ.mul_right _
  have hw := hs.of_nonneg_of_le nonneg major
  refine ⟨hw, (hw.tsum_le_tsum major hs).trans ?_⟩
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right mass (mul_nonneg hK (show 0 ≤ lpNorm H p P from ENNReal.toReal_nonneg))).trans_eq (by ring)

/-- The variance estimate discharges the scalar obligation at order two. -/
theorem omitted_norm_sum {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Ω → ℝ) (γ : (Fin d → ℕ) → Ω → ℝ),
    MemLp H 2 P → (∀ k, AEStronglyMeasurable (γ k) P) →
    (∀ k w, |γ k w| ≤ H w * r^(∑ i, k i)) →
    ∀ m J : ℕ, 0 < J →
    let W := fun k : {k : Fin d → ℕ // m < SpectralTail.topDegree k} ↦
      ((SpectralTail.topDegree k.val : ℝ)+1)^2 *
        lpNorm (fluctuation P (γ k.val)) 2 (Measure.pi (fun _ : Fin J ↦ P))
    Summable W ∧ ∑' k, W k ≤ C * ((m:ℝ)+1)^2 * r^m * lpNorm H 2 P := by
  simpa using omitted_norm_sum_lp (p := 2) P 1 zero_le_one (by
    intro J hJ a ha
    simpa using (coefficient_fluctuation P hJ ha).2.2) hr hr' d

end Camel.SpectralFluctuation
