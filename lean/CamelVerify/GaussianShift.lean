module

public import CamelVerify.Transfer
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

/-! Translated normal probabilities and a moment counterexample. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace Camel.GaussianShift

noncomputable def Φ (x : ℝ) := (gaussianReal 0 1).real (Iic x)

private theorem cdf_shift (b : ℝ) : (gaussianReal b 1).real (Iic 0) = Φ (-b) := by
  have he := gaussianReal_map_add_const (μ := 0) (v := 1) b
  rw [zero_add] at he
  rw [← he, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hs : (fun x : ℝ ↦ x+b) ⁻¹' Iic 0 = Iic (-b) := by
    ext x
    change x+b ≤ 0 ↔ x ≤ -b
    constructor <;> intro h <;> linarith
  rw [hs]
  rfl

theorem cdf_reflect (a : ℝ) : Φ (-a) = 1 - Φ a := by
  let ν := gaussianReal 0 1
  let : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  have he : ν.map (fun x ↦ -x) = ν := by simpa [ν] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hs : (fun x : ℝ ↦ -x) ⁻¹' Iic (-a) = Ici a := by ext x; simp
  change ν.real (Iic (-a)) = 1 - ν.real (Iic a)
  calc
    _ = (ν.map (fun x ↦ -x)).real (Iic (-a)) := by rw [he]
    _ = ν.real (Ici a) := by
      rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, hs]
      rfl
    _ = ν.real (Ioi a) := measureReal_congr Ioi_ae_eq_Ici.symm
    _ = _ := by rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]

/-- The half-line is a Hahn set for the two translated normals. -/
theorem normal_shift {a : ℝ} (ha : 0 ≤ a) :
    Camel.Transfer.TV (gaussianReal a 1) (gaussianReal (-a) 1) = 2 * Φ a - 1 := by
  have density_le {x b c : ℝ} (h : (x-c)^2 ≤ (x-b)^2) :
      gaussianPDF b 1 x ≤ gaussianPDF c 1 x := by
    apply ENNReal.ofReal_le_ofReal
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  have hh : IsHahnDecomposition (gaussianReal a 1) (gaussianReal (-a) 1) (Iic 0) := by
    refine ⟨measurableSet_Iic, ?_, ?_⟩
    · rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
        restrict_withDensity measurableSet_Iic, restrict_withDensity measurableSet_Iic]
      apply withDensity_mono
      apply ae_restrict_of_forall_mem measurableSet_Iic
      intro x hx
      apply density_le
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show x ≤ 0 from hx) ha]
    · rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
        restrict_withDensity measurableSet_Iic.compl, restrict_withDensity measurableSet_Iic.compl]
      apply withDensity_mono
      apply ae_restrict_of_forall_mem measurableSet_Iic.compl
      intro x hx
      have hx' : 0 ≤ x := le_of_lt (lt_of_not_ge (show ¬x ≤ 0 from hx))
      apply density_le
      nlinarith [mul_nonneg hx' ha]
  rw [Camel.Transfer.TV, hh.tvDist_eq, measureReal_compl measurableSet_Iic,
    measureReal_compl measurableSet_Iic, probReal_univ, probReal_univ, cdf_shift, cdf_shift,
    neg_neg, cdf_reflect]
  ring

theorem shift_strictly_positive {a : ℝ} (ha : 0 < a) : 0 < 2 * Φ a - 1 := by
  rw [← normal_shift ha.le, Camel.Transfer.TV]
  apply div_pos _ (by norm_num)
  apply lt_of_le_of_ne tvDist_nonneg
  intro hz
  have eqμ := tvDist_eq_zero_iff.mp hz.symm
  have h := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) eqμ
  simp only [integral_id_gaussianReal] at h
  linarith

/-- A bounded conditional mean and variance give a uniform two-sided Gaussian tail. -/
theorem gaussian_tail {m U T V : ℝ} {v : ℝ≥0} (hm : |m| ≤ U) (hT : U ≤ T)
    (hV : 0 < V) (hv : (v : ℝ) ≤ V) :
    (gaussianReal m v).real {x | T ≤ |x|} ≤ 2 * exp (-((T - U)^2) / (2*V)) := by
  let t := (T-U)/V
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hT) hV.le
  have hr := measure_ge_le_exp_mul_mgf (X := id) T ht
    (integrable_exp_mul_gaussianReal (μ := m) (v := v) t)
  have hl := measure_le_le_exp_mul_mgf (X := id) (-T) (neg_nonpos.mpr ht)
    (integrable_exp_mul_gaussianReal (μ := m) (v := v) (-t))
  simp only [id_eq, mgf_id_gaussianReal, ← exp_add] at hr hl
  have opt : -t * T + U * t + V * t^2/2 = -((T-U)^2)/(2*V) := by
    dsimp [t]
    field_simp
    ring
  have e₁ := mul_le_mul_of_nonneg_right (abs_le.mp hm).2 ht
  have e₂ := mul_le_mul_of_nonneg_right (abs_le.mp hm).1 ht
  have e₃ := mul_le_mul_of_nonneg_right hv (sq_nonneg t)
  have le₁ : -t*T + (m*t + v*t^2/2) ≤ -((T-U)^2)/(2*V) := by rw [← opt]; linarith
  have le₂ : -(-t)*(-T) + (m*(-t) + v*(-t)^2/2) ≤ -((T-U)^2)/(2*V) := by rw [← opt]; linarith
  have hs : {x : ℝ | T ≤ |x|} ⊆ {x | T ≤ x} ∪ {x | x ≤ -T} := by
    intro x hx
    change T ≤ x ∨ x ≤ -T
    change T ≤ |x| at hx
    rcases le_or_gt 0 x with h | h
    · exact Or.inl (by simpa [abs_of_nonneg h] using hx)
    · exact Or.inr (by rw [abs_of_neg h] at hx; linarith)
  calc _ ≤ _ := measureReal_mono (μ := gaussianReal m v) hs
       _ ≤ _ := measureReal_union_le _ _
       _ ≤ _ := by linarith [hr.trans (exp_le_exp.mpr le₁), hl.trans (exp_le_exp.mpr le₂)]

/-- A finite, continuous coefficient error can have no Gaussian first moment. -/
theorem centering_counterexample :
    Continuous (fun z : ℝ ↦ exp (z^2/2)) ∧
      ¬ Integrable (fun z : ℝ ↦ exp (z^2/2)) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hf (x : ℝ) : (gaussianPDF 0 1 x).toReal • exp (x^2/2) = (√(2*π))⁻¹ := by
    simp only [toReal_gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
      mul_assoc, ← exp_add]
    ring_nf
    simp
  simp_rw [hf, integrable_const_iff]
  rintro (h | h)
  · exact (ne_of_gt (by positivity : 0 < (√(2*π))⁻¹)) h
  · have hp := measure_lt_top (volume : Measure ℝ) univ
    rw [Real.volume_univ] at hp
    exact (lt_irrefl _) hp

end Camel.GaussianShift
