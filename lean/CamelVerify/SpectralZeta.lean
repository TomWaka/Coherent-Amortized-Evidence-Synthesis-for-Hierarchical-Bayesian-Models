module

public import CamelVerify.SpectralProcess
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The outer second moment of the actual iid centered physical gradient. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology ENNReal

namespace Camel.SpectralProcess

open Camel.SpectralTail

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]

/-- From the undifferentiated value expansion to the outer L² bound, uniformly in
degree and sample size. The centered gradient is computed in physical coordinates. -/
theorem physical_score_lp (P : Measure Ω) [IsProbabilityMeasure P] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hfin : p ≠ ∞)
    (K : ℝ) (hK : 0 ≤ K)
    (moment : ∀ {J : ℕ}, 0 < J → ∀ {v : Ω → ℝ}, MemLp v p P →
      lpNorm (SpectralFluctuation.fluctuation (J := J) P v) p (Measure.pi (fun _ : Fin J ↦ P)) ≤
        K * lpNorm v p P)
    {d : ℕ}
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {Θ : Set V} (closed : IsClosed Θ) (conv : Convex ℝ Θ) (inter : (interior Θ).Nonempty)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (box : ∀ x ∈ Θ, ∀ i, |L i x + b i| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : (Fin d → ℕ) → Ω → ℝ) (f : Ω → V → ℝ) (H : Ω → ℝ),
    MemLp H p P → (∀ w, 0 ≤ H w) → (∀ k, AEStronglyMeasurable (a k) P) →
    (∀ k w, |a k w| ≤ H w * r^(∑ i, k i)) →
    (∀ w x, x ∈ Θ → Tendsto (fun N ↦ polynomial N (fun k ↦ a k w) L b x) atTop (𝓝 (f w x))) →
    (∀ w x, x ∈ Θ → ContDiffAt ℝ 1 (f w) x) →
    ∀ m J : ℕ, 0 < J →
    let u := fun (θ : Θ) w ↦ gradient (fun y ↦ polynomial m (fun k ↦ a k w) L b y - f w y) θ.val
    let ν := Measure.pi (fun _ : Fin J ↦ P)
    (outerMean ν (fun s ↦ (⨆ θ, ‖(√(J:ℝ))⁻¹ • ∑ j, (u θ (s j) - ∫ w, u θ w ∂P)‖ₑ)^p.toReal))^(1/p.toReal)
      ≤ ENNReal.ofReal (C * ((m:ℝ)+1)^2 * r^m * lpNorm H p P) := by
  obtain ⟨C,hC,sumBound⟩ := SpectralFluctuation.omitted_norm_sum_lp P K hK moment hr hr' d
  let U := (2:ℝ)^d * Dictionary.slopeSum L
  have hU : 0 ≤ U := mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨U*C,mul_nonneg hU hC,?_⟩
  intro a f H hH nonneg ma decay values smooth m J hJ u ν
  let I := {k : Fin d → ℕ // m < topDegree k}
  let W := fun k : I ↦ ((topDegree k.val : ℝ)+1)^2
  let g := fun k : I ↦ W k * r^(∑ i, k.val i)
  let D := (InnerProductSpace.toDual ℝ V).symm
  let t := fun (θ : Θ) (k : I) ↦ D (-fderiv ℝ (Dictionary.partialTensor k.val 0 L b) θ.val)
  have reg (k : I) : MemLp (a k.val) p P := by
    let c := r^(∑ i, k.val i)
    apply (hH.const_smul c).mono (ma _)
    exact ae_of_all _ fun w ↦ (decay _ w).trans ((mul_comm ..).le.trans (le_abs_self _))
  obtain ⟨_,_,geom⟩ := rectangular_tsum_tail hr hr' d 2
  have sg : Summable g := (geom m).1
  have ht (θ : Θ) (k : I) : ‖t θ k‖ ≤ U * W k := by
    simp only [t,LinearIsometryEquiv.norm_map,norm_neg]
    apply (Dictionary.tensor_fderiv_bound k.val L b (box θ.val θ.property)).trans_eq
    dsimp [U,W,topDegree]; ring
  have dom (θ : Θ) (k : I) (w : Ω) : ‖a k.val w • t θ k‖ ≤ (U*g k) * H w := by
    rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul (decay _ w) (ht θ k) (norm_nonneg _) (mul_nonneg (nonneg _) (pow_nonneg hr.le _))).trans_eq
    dsimp [g]; ring
  have rep (θ : Θ) (w : Ω) : HasSum (fun k : I ↦ a k.val w • t θ k) (u θ w) := by
    have lim := omitted_derivative_series hr hr' closed conv inter L b box (fun k ↦ a k w)
      (f w) (H w) (nonneg w) (fun k ↦ decay k w) (values w) (smooth w) m θ.val θ.property
    simpa [u,t,D,gradient] using D.toContinuousLinearEquiv.toContinuousLinearMap.hasSum lim
  obtain ⟨hs,rate⟩ := sumBound H a hH ma decay m J hJ
  let q := fun k : I ↦ lpNorm (SpectralFluctuation.fluctuation (J := J) P (a k.val)) p ν
  have hs' : Summable (fun k : I ↦ U * W k * q k) := by
    simpa only [mul_assoc] using hs.mul_left U
  obtain ⟨M,mM,mem,est,ae⟩ := centered_majorant_lp (p := p) (P := P) (fun k : I ↦ a k.val) t u H
    (fun k ↦ U*g k) (fun k ↦ U*W k) (hH.integrable hp.out) (sg.mul_left U) (fun k ↦ (reg k).aestronglyMeasurable) ht
    (fun k ↦ mul_nonneg hU (sq_nonneg _)) dom rep (fun k ↦ SpectralFluctuation.fluctuation_memLp P (reg k)) hs'
  apply (outer_lp_le (ne_of_gt (zero_lt_one.trans_le hp.out)) hfin _ M mM mem ae).trans (ENNReal.ofReal_le_ofReal (est.trans ?_))
  change ∑' k : I, U * W k * q k ≤ _
  simp_rw [mul_assoc U, tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left rate hU).trans_eq (by ring)

/-- Unconditional second-moment bound using the exact iid variance calculation. -/
theorem physical_score_two (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {Θ : Set V} (closed : IsClosed Θ) (conv : Convex ℝ Θ) (inter : (interior Θ).Nonempty)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (box : ∀ x ∈ Θ, ∀ i, |L i x + b i| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : (Fin d → ℕ) → Ω → ℝ) (f : Ω → V → ℝ) (H : Ω → ℝ),
    MemLp H 2 P → (∀ w, 0 ≤ H w) → (∀ k, AEStronglyMeasurable (a k) P) →
    (∀ k w, |a k w| ≤ H w * r^(∑ i, k i)) →
    (∀ w x, x ∈ Θ → Tendsto (fun N ↦ polynomial N (fun k ↦ a k w) L b x) atTop (𝓝 (f w x))) →
    (∀ w x, x ∈ Θ → ContDiffAt ℝ 1 (f w) x) →
    ∀ m J : ℕ, 0 < J →
    let u := fun (θ : Θ) w ↦ gradient (fun y ↦ polynomial m (fun k ↦ a k w) L b y - f w y) θ.val
    let ν := Measure.pi (fun _ : Fin J ↦ P)
    (outerMean ν (fun s ↦ (⨆ θ, ‖(√(J:ℝ))⁻¹ • ∑ j, (u θ (s j) - ∫ w, u θ w ∂P)‖ₑ)^2))^(1/2:ℝ)
      ≤ ENNReal.ofReal (C * ((m:ℝ)+1)^2 * r^m * lpNorm H 2 P) := by
  have h := physical_score_lp P (p := 2) (by norm_num) 1 zero_le_one (by
    intro J hJ a ha
    simpa using (SpectralFluctuation.coefficient_fluctuation P hJ ha).2.2)
    hr hr' closed conv inter L b box
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h

end Camel.SpectralProcess
