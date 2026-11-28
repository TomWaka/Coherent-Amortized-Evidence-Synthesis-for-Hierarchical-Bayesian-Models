module

public import CamelVerify.SpectralFluctuation
public import CamelVerify.SpectralHigherTail
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Infinite coefficient series and the centered empirical field. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology ENNReal

namespace Camel.SpectralProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Minkowski for the pointwise sum of a countable series, with an explicit a.e.
convergence assertion and an integrability conclusion for the sum. -/
theorem series_majorant {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Countable ι] (v : ι → Ω → ℝ)
    (hv : ∀ i, MemLp (v i) p P) (hs : Summable (fun i ↦ lpNorm (v i) p P)) :
    (∀ᵐ w ∂P, Summable fun i ↦ v i w) ∧ MemLp (fun w ↦ ∑' i, v i w) p P ∧
    lpNorm (fun w ↦ ∑' i, v i w) p P ≤ ∑' i, lpNorm (v i) p P := by
  let f := fun i ↦ (hv i).toLp (v i)
  have nf (i) : ‖f i‖ = lpNorm (v i) p P := Lp.norm_toLp _ _
  have summ : Summable (fun i ↦ ‖f i‖) := by simpa only [nf] using hs
  have ae := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr summ)
  have lim : ∀ᵐ w ∂P, HasSum (fun i ↦ v i w) ((∑' i, f i) w) := by
    filter_upwards [ae, ae_all_iff.mpr (fun i ↦ (hv i).coeFn_toLp)] with w hw he
    simpa only [← he] using hw
  have eqn := lim.mono (fun w hw ↦ hw.tsum_eq.symm)
  have mem := (Lp.memLp (∑' i, f i)).ae_eq eqn
  refine ⟨lim.mono (fun _ hw ↦ hw.summable), mem, ?_⟩
  change (eLpNorm _ p P).toReal ≤ _
  rw [← eLpNorm_congr_ae eqn, ← Lp.norm_def]
  simpa only [nf] using norm_tsum_le_tsum_norm summ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Centering a pointwise expansion commutes with summation over omitted indices
under one integrable envelope. Both the mean and the iid sample use the same coefficients. -/
theorem center_series [IsProbabilityMeasure P] {ι : Type*} [Countable ι]
    (a : ι → Ω → ℝ) (t : ι → F) (u : Ω → F) (H : Ω → ℝ) (g : ι → ℝ)
    (hH : Integrable H P) (hg : Summable g) (ma : ∀ k, AEStronglyMeasurable (a k) P)
    (bound : ∀ k w, ‖a k w • t k‖ ≤ g k * H w)
    (rep : ∀ w, HasSum (fun k ↦ a k w • t k) (u w)) {J : ℕ} (s : Fin J → Ω) :
    HasSum (fun k ↦ SpectralFluctuation.fluctuation P (a k) s • t k)
      ((√(J:ℝ))⁻¹ • ∑ j, (u (s j) - ∫ w, u w ∂P)) := by
  have hm := hasSum_integral_of_dominated_convergence (μ := P) (fun k w ↦ g k * H w)
    (fun k ↦ (ma k).smul aestronglyMeasurable_const)
    (fun k ↦ ae_of_all _ (bound k)) (ae_of_all _ fun w ↦ hg.mul_right (H w))
    (by simp_rw [tsum_mul_right]; exact hH.const_mul _) (ae_of_all _ rep)
  change HasSum (fun k ↦ ∫ w, a k w • t k ∂P) (∫ w, u w ∂P) at hm
  simp_rw [integral_smul_const] at hm
  have sum := hasSum_sum (s := (univ : Finset (Fin J))) (fun j _ ↦ (rep (s j)).sub hm)
  have lim := sum.const_smul (√(J:ℝ))⁻¹
  simpa only [SpectralFluctuation.fluctuation, mul_smul, Finset.sum_smul, sub_smul] using lim

/-- One scalar majorant controls every parameter on the same probability-one event.
The coefficient normalization is the actual centered empirical sum. -/
theorem centered_majorant_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] [IsProbabilityMeasure P] {ι Θ : Type*} [Countable ι]
    (a : ι → Ω → ℝ) (t : Θ → ι → F) (u : Θ → Ω → F)
    (H : Ω → ℝ) (g wgt : ι → ℝ) (hH : Integrable H P) (hg : Summable g)
    (ma : ∀ k, AEStronglyMeasurable (a k) P) (ht : ∀ θ k, ‖t θ k‖ ≤ wgt k)
    (hw : ∀ k, 0 ≤ wgt k) (bound : ∀ θ k w, ‖a k w • t θ k‖ ≤ g k * H w)
    (rep : ∀ θ w, HasSum (fun k ↦ a k w • t θ k) (u θ w))
    {J : ℕ} (hf : ∀ k, MemLp (SpectralFluctuation.fluctuation (J := J) P (a k)) p (Measure.pi fun _ : Fin J ↦ P))
    (hs : Summable fun k ↦ wgt k * lpNorm (SpectralFluctuation.fluctuation P (a k)) p
      (Measure.pi (fun _ : Fin J ↦ P))) :
    let ν := Measure.pi (fun _ : Fin J ↦ P)
    ∃ M : (Fin J → Ω) → ℝ, Measurable M ∧ MemLp M p ν ∧
      lpNorm M p ν ≤ ∑' k, wgt k * lpNorm (SpectralFluctuation.fluctuation P (a k)) p ν ∧
      ∀ᵐ s ∂ν, ∀ θ, ‖(√(J:ℝ))⁻¹ • ∑ j, (u θ (s j) - ∫ w, u θ w ∂P)‖ ≤ M s := by
  intro ν
  let f := fun k ↦ SpectralFluctuation.fluctuation (J := J) P (a k)
  let v := fun k (s : Fin J → Ω) ↦ wgt k * ‖f k s‖
  have mf k : MemLp (f k) p ν := hf k
  have mv k : MemLp (v k) p ν := (mf k).norm.const_mul _
  have val k : lpNorm (v k) p ν = wgt k * lpNorm (f k) p ν := by
    change lpNorm (wgt k • (fun s ↦ ‖f k s‖)) p ν = _
    rw [lpNorm_const_smul, lpNorm_norm (mf k).aestronglyMeasurable]
    change ‖wgt k‖ * _ = _
    rw [Real.norm_of_nonneg (hw k)]
  obtain ⟨asum,mem,est⟩ := series_majorant v mv (by simpa only [val] using hs)
  let am := mem.aestronglyMeasurable
  let M := am.mk (fun s ↦ ∑' k, v k s)
  have eqM : (fun s ↦ ∑' k, v k s) =ᵐ[ν] M := am.ae_eq_mk
  refine ⟨M, am.stronglyMeasurable_mk.measurable, mem.ae_eq eqM, ?_, ?_⟩
  · have eqnorm := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := p) eqM)
    change lpNorm M p ν ≤ _
    rw [← show lpNorm _ p ν = lpNorm M p ν from eqnorm]
    simpa only [val] using est
  · filter_upwards [asum,eqM] with s hsum heq
    intro θ
    rw [← heq]
    apply (center_series a (t θ) (u θ) H g hH hg ma
      (bound θ) (rep θ) s).norm_le_of_bounded hsum.hasSum
    intro k
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (ht θ k) (norm_nonneg _)).trans_eq (mul_comm ..)

/-- The scalar iid variance identity supplies the needed moment at order two. -/
theorem centered_majorant [IsProbabilityMeasure P] {ι Θ : Type*} [Countable ι]
    (a : ι → Ω → ℝ) (t : Θ → ι → F) (u : Θ → Ω → F)
    (H : Ω → ℝ) (g wgt : ι → ℝ) (hH : Integrable H P) (hg : Summable g)
    (ma : ∀ k, MemLp (a k) 2 P) (ht : ∀ θ k, ‖t θ k‖ ≤ wgt k)
    (hw : ∀ k, 0 ≤ wgt k) (bound : ∀ θ k w, ‖a k w • t θ k‖ ≤ g k * H w)
    (rep : ∀ θ w, HasSum (fun k ↦ a k w • t θ k) (u θ w))
    {J : ℕ} (hJ : 0 < J)
    (hs : Summable fun k ↦ wgt k * lpNorm (SpectralFluctuation.fluctuation P (a k)) 2
      (Measure.pi (fun _ : Fin J ↦ P))) :
    let ν := Measure.pi (fun _ : Fin J ↦ P)
    ∃ M : (Fin J → Ω) → ℝ, Measurable M ∧ MemLp M 2 ν ∧
      lpNorm M 2 ν ≤ ∑' k, wgt k * lpNorm (SpectralFluctuation.fluctuation P (a k)) 2 ν ∧
      ∀ᵐ s ∂ν, ∀ θ, ‖(√(J:ℝ))⁻¹ • ∑ j, (u θ (s j) - ∫ w, u θ w ∂P)‖ ≤ M s := centered_majorant_lp a t u H g wgt hH hg (fun k ↦ (ma k).aestronglyMeasurable)
    ht hw bound rep (fun k ↦ (SpectralFluctuation.coefficient_fluctuation P hJ (ma k)).1) hs

/-- Upper expectation, defined using everywhere measurable majorants. -/
noncomputable def outerMean (P : Measure Ω) (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ g : {g : Ω → ℝ≥0∞ // Measurable g ∧ f ≤ g}, ∫⁻ w, g.val w ∂P

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- A single a.e. majorant for all parameters bounds the outer second moment;
on a measurable null superset the everywhere majorant takes value infinity. -/
theorem outer_lp_le {p : ℝ≥0∞} (hp : p ≠ 0) (hfin : p ≠ ∞) {Θ : Type*} (z : Θ → Ω → F) (M : Ω → ℝ)
    (hm : Measurable M) (mem : MemLp M p P) (bound : ∀ᵐ s ∂P, ∀ θ, ‖z θ s‖ ≤ M s) :
    (outerMean P (fun s ↦ (⨆ θ, ‖z θ s‖ₑ)^p.toReal))^(1/p.toReal) ≤ ENNReal.ofReal (lpNorm M p P) := by
  classical
  obtain ⟨N,sub,mN,null⟩ := exists_measurable_superset_of_null (ae_iff.mp bound)
  let g := N.piecewise (fun _ ↦ (⊤ : ℝ≥0∞)) (fun s ↦ ‖M s‖ₑ^p.toReal)
  have mg : Measurable g := Measurable.piecewise mN measurable_const (by fun_prop)
  have dom (s) : (⨆ θ, ‖z θ s‖ₑ)^p.toReal ≤ g s := by
    by_cases hs : s ∈ N
    · simp [g,hs]
    have all : ∀ θ, ‖z θ s‖ ≤ M s := by by_contra h; exact hs (sub h)
    simp only [g,Set.piecewise_eq_of_notMem _ _ _ hs]
    apply ENNReal.rpow_le_rpow (iSup_le fun θ ↦ ?_) ENNReal.toReal_nonneg
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((all θ).trans (le_abs_self _))
  have eqn : g =ᵐ[P] fun s ↦ ‖M s‖ₑ^p.toReal := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with s hs using Set.piecewise_eq_of_notMem _ _ _ hs
  have est := iInf_le (fun f : {h : Ω → ℝ≥0∞ // Measurable h ∧
    (fun s ↦ (⨆ θ, ‖z θ s‖ₑ)^p.toReal) ≤ h} ↦ ∫⁻ s, f.val s ∂P) ⟨g,mg,dom⟩
  rw [ofReal_lpNorm mem, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hfin mem.aestronglyMeasurable]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  exact est.trans_eq (lintegral_congr_ae eqn)

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Upper second moment in ordinary square notation. -/
theorem outer_two_le {Θ : Type*} (z : Θ → Ω → F) (M : Ω → ℝ)
    (hm : Measurable M) (mem : MemLp M 2 P) (bound : ∀ᵐ s ∂P, ∀ θ, ‖z θ s‖ ≤ M s) :
    (outerMean P (fun s ↦ (⨆ θ, ‖z θ s‖ₑ)^2))^(1/2:ℝ) ≤ ENNReal.ofReal (lpNorm M 2 P) := by
  simpa using outer_lp_le (p := 2) (by norm_num) (by norm_num) z M hm mem bound

end Camel.SpectralProcess
