module

public import CamelVerify.SpectralFluctuation
public import CamelVerify.PowerIncrement
public import CamelVerify.MomentRecursion
public import Mathlib.MeasureTheory.Integral.Pi

/-! Finite real moments of scalar sums under iid product laws. -/
@[expose] public section

open Real MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Camel.IidMoment

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem moment_eq {P : Measure Ω} {f : Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hf : MemLp f (ENNReal.ofReal s) P) :
    ∫ x, |f x|^s ∂P = lpNorm f (ENNReal.ofReal s) P ^ s := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hs.le, ← rpow_mul (by positivity)]
  simp [hs.ne',Real.norm_eq_abs]

private theorem moment_le {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hf : MemLp f (ENNReal.ofReal r) P) :
    ∫ x, |f x|^s ∂P ≤ lpNorm f (ENNReal.ofReal r) P ^ s := by
  have he := ENNReal.ofReal_le_ofReal hsr
  rw [moment_eq hs (hf.mono_exponent he)]
  apply rpow_le_rpow ENNReal.toReal_nonneg _ hs.le
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le he)

private theorem moment_int {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hf : MemLp f (ENNReal.ofReal r) P) :
    Integrable (fun x ↦ |f x|^s) P := by
  simpa only [ENNReal.toReal_ofReal hs.le,Real.norm_eq_abs] using
    (hf.mono_exponent (ENNReal.ofReal_le_ofReal hsr)).integrable_norm_rpow'
  
private theorem add_moment {P : Measure Ω} [IsProbabilityMeasure P] {r K : ℝ} (hr : 2 < r)
    (hK : 0 ≤ K) (d : ℝ → ℝ)
    (inc : ∀ x y : ℝ, |x+y|^r ≤ |x|^r + d x*y + K*(|x|^(r-2)*|y|^2+|y|^r))
    {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal r) P) (center : ∫ w, f w ∂P = 0) (x : ℝ) :
    ∫ w, |x + f w|^r ∂P ≤ |x|^r + K*(|x|^(r-2)*(lpNorm f (ENNReal.ofReal r) P)^2
      + (lpNorm f (ENNReal.ofReal r) P)^r) := by
  let b := lpNorm f (ENNReal.ofReal r) P
  have hr' : 0 < r := by linarith
  have h2 : (2:ℝ) ≤ r := hr.le
  have mi := hf.integrable (show 1 ≤ ENNReal.ofReal r by
    exact_mod_cast (show ENNReal.ofReal 1 ≤ ENNReal.ofReal r from ENNReal.ofReal_le_ofReal (by linarith)))
  have y2 : Integrable (fun w ↦ |f w|^2) P := by
    simpa only [rpow_two] using moment_int (by norm_num : (0:ℝ)<2) h2 hf
  have yr := moment_int hr' le_rfl hf
  have li := moment_int hr' le_rfl ((memLp_const x).add hf)
  have ri := ((integrable_const (|x|^r)).add (mi.const_mul (d x))).add
    (((y2.const_mul (|x|^(r-2))).add yr).const_mul K)
  calc _ ≤ ∫ w, (|x|^r + d x * f w + K*(|x|^(r-2)*|f w|^2+|f w|^r)) ∂P :=
          integral_mono li ri (fun w ↦ inc x (f w))
       _ = |x|^r + K*(|x|^(r-2)*(∫ w, |f w|^2 ∂P)+ b^r) := by
         erw [integral_add ((integrable_const (|x|^r)).add (mi.const_mul (d x))) (((y2.const_mul (|x|^(r-2))).add yr).const_mul K),
           integral_add (integrable_const _) (mi.const_mul _),integral_const_mul,center, mul_zero, add_zero,
           integral_const,integral_const_mul,integral_add (y2.const_mul _) yr, integral_const_mul, moment_eq hr' hf]
         simp [b]
       _ ≤ _ := by
         gcongr
         simpa only [rpow_two] using moment_le (by norm_num : (0:ℝ)<2) h2 hf

private noncomputable def raw (f : Ω → ℝ) (j : ℕ) (s : Fin j → Ω) := ∑ i, f (s i)
private noncomputable abbrev samples (P : Measure Ω) (j : ℕ) := Measure.pi (fun _ : Fin j ↦ P)

private theorem raw_mem {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p P) (j : ℕ) : MemLp (raw f j) p (samples P j) :=
  memLp_finsetSum _ fun i _ ↦ hf.comp_measurePreserving (measurePreserving_eval _ i)

private theorem recursion (P : Measure Ω) [IsProbabilityMeasure P] {r K : ℝ} (hr : 2 < r)
    (hK : 0 ≤ K) (d : ℝ → ℝ)
    (inc : ∀ x y : ℝ, |x+y|^r ≤ |x|^r + d x*y + K*(|x|^(r-2)*|y|^2+|y|^r))
    (f : Ω → ℝ) (hf : MemLp f (ENNReal.ofReal r) P) (center : ∫ w, f w ∂P = 0) (j : ℕ) :
    let s := fun n ↦ lpNorm (raw f n) (ENNReal.ofReal r) (samples P n)
    let b := lpNorm f (ENNReal.ofReal r) P
    s (j+1)^r ≤ s j^r + K*(s j^(r-2)*b^2+b^r) := by
  intro s b
  let μ := samples P j
  let X := raw f j
  have hx := raw_mem hf j
  have hr' : 0 < r := by linarith
  have pos : 0 < r-2 := by linarith
  let e := (measurePreserving_piFinSuccAbove (fun _ : Fin (j+1) ↦ P) 0).symm
  have slice (w : Ω × (Fin j → Ω)) :
      raw f (j+1) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) ↦ Ω) 0).symm w) = X w.2 + f w.1 := by
    simp [raw, X, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.sum_univ_succ, Fin.insertNth_zero, add_comm]
  have scaled := moment_int hr' le_rfl (raw_mem hf (j+1))
  have ip : Integrable (fun w : Ω × (Fin j → Ω) ↦ |X w.2 + f w.1|^r) (P.prod μ) := by
    convert e.integrable_comp_of_integrable scaled using 1
    funext w
    exact congrArg (fun t : ℝ ↦ |t|^r) (slice w).symm
  have i1 := moment_int hr' le_rfl hx
  have i2 := moment_int pos (by linarith) hx
  have sumInt : Integrable (fun x ↦ ∫ w, |X x+f w|^r ∂P) μ := ip.integral_prod_right
  calc s (j+1)^r = ∫ w, |X w.2 + f w.1|^r ∂P.prod μ := by
         rw [← moment_eq hr' (raw_mem hf (j+1)),← e.integral_comp']
         apply integral_congr_ae
         exact ae_of_all _ fun w ↦ congrArg (fun t : ℝ ↦ |t|^r) (slice w)
       _ = ∫ x, ∫ w, |X x+f w|^r ∂P ∂μ := integral_prod_symm _ ip
       _ ≤ ∫ x, (|X x|^r + K*(|X x|^(r-2)*b^2+b^r)) ∂μ :=
         integral_mono sumInt (i1.add (((i2.mul_const _).add (integrable_const _)).const_mul _))
           (fun x ↦ add_moment hr hK d inc hf center (X x))
       _ = s j^r + K*((∫ x, |X x|^(r-2) ∂μ)*b^2+b^r) := by
         erw [integral_add i1 (((i2.mul_const (b^2)).add (integrable_const (b^r))).const_mul K),
           integral_const_mul,integral_add (i2.mul_const _) (integrable_const _),
           integral_mul_const,integral_const,moment_eq hr' hx]; simp [s,X,μ]
       _ ≤ _ := by gcongr; exact moment_le pos (by linarith) hx

/-- Uniform scalar iid moment bound for every finite real order at least two.
The constant is chosen before the population law, function and number of summands. -/
theorem scalar_bound {r : ℝ} (hr : 2 ≤ r) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] {J : ℕ}, 0 < J → ∀ {v : Ω → ℝ},
    MemLp v (ENNReal.ofReal r) P →
    lpNorm (SpectralFluctuation.fluctuation (J := J) P v) (ENNReal.ofReal r) (Measure.pi (fun _ : Fin J ↦ P))
      ≤ A * lpNorm v (ENNReal.ofReal r) P := by
  rcases hr.eq_or_lt with eqn | strict
  · subst r
    refine ⟨1,zero_le_one,?_⟩
    intro P _ J hJ v hv
    norm_num at hv ⊢
    exact (SpectralFluctuation.coefficient_fluctuation P hJ hv).2.2
  obtain ⟨K,hK,inc⟩ := PowerIncrement.increment strict
  refine ⟨(1+√(2*K))*2,by positivity,?_⟩
  intro P _ J hJ v hv
  let p := ENNReal.ofReal r
  let mean := ∫ x, v x ∂P
  let f := fun x ↦ v x - mean
  have one : 1 ≤ p := by
    simpa [p] using ENNReal.ofReal_le_ofReal (by linarith : (1:ℝ) ≤ r)
  have pp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le one)
  have mem : MemLp f p P := hv.sub (memLp_const _)
  have cen : ∫ w, f w ∂P = 0 := by simp [f,mean,integral_sub (hv.integrable one) (integrable_const _)]
  have mn : ‖mean‖ ≤ lpNorm v p P := by
    apply (norm_integral_le_integral_norm _).trans
    simpa [Real.norm_eq_abs] using moment_le (by norm_num : (0:ℝ)<1) (by linarith) hv
  have cb : lpNorm f p P ≤ 2*lpNorm v p P := by
    have sub := lpNorm_sub_le (g := fun _ : Ω ↦ mean) hv one
    have cm : lpNorm (fun _ : Ω ↦ mean) p P = ‖mean‖ := by rw [lpNorm_const pp (NeZero.ne P)]; simp
    change lpNorm f p P ≤ lpNorm v p P + lpNorm (fun _ : Ω ↦ mean) p P at sub
    rw [cm] at sub
    exact sub.trans (by linarith)
  let s := fun n ↦ lpNorm (raw f n) p (samples P n)
  have z : s 0 = 0 := by
    change lpNorm (raw f 0) p _ = 0
    rw [show raw f 0 = 0 from by funext x; simp [raw]]
    exact lpNorm_zero _ _
  have grow := MomentRecursion.growth strict hK (lpNorm_nonneg (f := f) (p := p) (μ := P)) s
    (fun _ ↦ lpNorm_nonneg) z (recursion P strict hK.le _ inc f mem cen) hJ
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have form : SpectralFluctuation.fluctuation (J := J) P v = (√(J:ℝ))⁻¹ • raw f J := rfl
  rw [form,lpNorm_const_smul]
  change ‖(√(J:ℝ))⁻¹‖ * s J ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (√(J:ℝ))⁻¹ * ((1+√(2*K))*√(J:ℝ)*lpNorm f p P) := by gcongr
       _ = (1+√(2*K))*lpNorm f p P := by field_simp
       _ ≤ _ := by calc
         _ ≤ (1+√(2*K))*(2*lpNorm v p P) := by gcongr
         _ = _ := by ring

end Camel.IidMoment
