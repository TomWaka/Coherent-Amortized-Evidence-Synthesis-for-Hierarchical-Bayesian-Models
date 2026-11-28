module

public import CamelVerify.OuterTraining
public import CamelVerify.CenteredScore

/-! The conditional four-term score certificate and its transfer to independent joint laws. -/

@[expose] public section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology
namespace Camel.ScoreCertificate
open SpectralProcess
variable {D T : Type*} [MeasurableSpace D] [MeasurableSpace T] {K J : ℕ}
abbrev V (k : ℕ) := EuclideanSpace ℝ (Fin k)
noncomputable abbrev analysisLaw (P : Measure D) (j : ℕ) := Measure.pi (fun _ : Fin j ↦ P)
noncomputable def center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure D) (v : D → E) (s : Fin J → D) :=
  (√(J:ℝ))⁻¹ • ∑ i, (v (s i) - ∫ d, v d ∂P)

noncomputable def sigma (P : Measure D) (X : D → V K) :=
  eLpNorm (fun d ↦ X d - ∫ w, X w ∂P) 2 P

/-- Finite or infinite population standard deviation, with constant one. -/
theorem coefficient_deviation (P : Measure D) [IsProbabilityMeasure P] (hJ : 0 < J)
    (X : D → V K) (hx : Measurable X) :
    ∫⁻ s : Fin J → D, ‖center P X s‖ₑ ∂analysisLaw P J ≤ sigma P X := by
  let d := fun w ↦ X w - ∫ v, X v ∂P
  have md : Measurable d := hx.sub measurable_const
  by_cases top : sigma P X = ⊤
  · rw [top]; exact le_top
  have mem : MemLp d 2 P := lt_top_iff_ne_top.mpr top
  have ix : Integrable X P := by
    apply ((mem.integrable (by norm_num)).add (integrable_const (∫ v, X v ∂P))).congr
    exact ae_of_all _ fun w ↦ sub_add_cancel _ _
  have zero : ∫ w, d w ∂P = 0 := by simp [d, integral_sub ix (integrable_const _)]
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have pos := sqrt_pos.mpr hj
  have scl : (√(J:ℝ))⁻¹ = √(J:ℝ)*(J:ℝ)⁻¹ := by
    field_simp; nlinarith [sq_sqrt hj.le]
  have normeq (s : Fin J → D) : ‖center P X s‖ = √(J:ℝ)*‖CenteredScore.batchMean d s‖ := by
    simp only [center, CenteredScore.batchMean,d,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hj,
      abs_of_pos pos,scl,abs_mul,mul_assoc]
  have fluct := CenteredScore.batch_fluctuation P hJ d mem
  simp only [zero, sub_zero, ← normeq] at fluct
  have ii : Integrable (fun s : Fin J → D ↦ ‖center P X s‖) (analysisLaw P J) :=
    ((integrable_finsetSum _ fun i _ ↦ (measurePreserving_eval _ i).integrable_comp_of_integrable
      (mem.integrable (by norm_num))).smul (√(J:ℝ))⁻¹).norm
  simp_rw [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ fun _ ↦ norm_nonneg _)]
  calc _ ≤ ENNReal.ofReal (√(∫ w, ‖d w‖^2 ∂P)) := ENNReal.ofReal_le_ofReal fluct
       _ = ENNReal.ofReal (lpNorm d 2 P) := by
         rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) md.aestronglyMeasurable,
           Real.sqrt_eq_rpow]; norm_num
       _ = _ := ofReal_lpNorm mem

variable {Θ F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
noncomputable def spectralMean (P : Measure D) (U : Θ → D → F) :=
  ⨆ θ, ‖∫ w, U θ w ∂P‖ₑ

noncomputable def spectralNoise (P : Measure D) (U : Θ → D → F) (s : Fin J → D) :=
  ⨆ θ, ‖center P (U θ) s‖ₑ

noncomputable def discrepancy (L : Θ → V K →L[ℝ] F) (X : T × D → V K) (U : Θ → D → F)
    (w : T × (Fin J → D)) := ⨆ θ, ‖(√(J:ℝ))⁻¹ • ∑ i, (L θ (X (w.1,w.2 i)) + U θ (w.2 i))‖ₑ

noncomputable def fourTerms (P : Measure D) (J : ℕ) (A : ℝ) (X : T × D → V K) (U : Θ → D → F)
    (t : T) : ℝ≥0∞ :=
  ENNReal.ofReal (√(J:ℝ)) * (ENNReal.ofReal A * ‖∫ d, X (t,d) ∂P‖ₑ + spectralMean P U) +
    ENNReal.ofReal A * sigma P (fun d ↦ X (t,d)) +
      outerMean (analysisLaw P J) (spectralNoise P U)

/-- A common jointly measurable majorant realizes the four terms fiber by fiber. -/
theorem certificate_majorant (P : Measure D) [IsProbabilityMeasure P] (hJ : 0 < J)
    (L : Θ → V K →L[ℝ] F) (X : T × D → V K) (mX : Measurable X) (U : Θ → D → F)
    (A : ℝ) (pos : 0 ≤ A) (op : ∀ θ, ‖L θ‖ ≤ A) :
    ∃ W : T × (Fin J → D) → ℝ≥0∞, Measurable W ∧ discrepancy L X U ≤ W ∧
      ∀ t, ∫⁻ s, W (t,s) ∂analysisLaw P J ≤ fourTerms P J A X U t := by
  let H := √(J:ℝ)
  let μ := fun t ↦ ∫ w, X (t,w) ∂P
  let b := fun t ↦ ENNReal.ofReal H * (ENNReal.ofReal A * ‖μ t‖ₑ + spectralMean P U)
  let M := fun (w : T × (Fin J → D)) ↦ b w.1 +
    ENNReal.ofReal A * ‖center P (fun d ↦ X (w.1,d)) w.2‖ₑ
  have mμ : Measurable μ := mX.stronglyMeasurable.integral_prod_right'.measurable
  have mcomp (i : Fin J) : Measurable (fun w : T × (Fin J → D) ↦ X (w.1,w.2 i)) :=
    mX.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have mM : Measurable M := by
    have mm : Measurable (fun w : T × (Fin J → D) ↦ center P (fun d ↦ X (w.1,d)) w.2) :=
      (measurable_const (a := (√(J:ℝ))⁻¹)).smul (Finset.measurable_fun_sum Finset.univ
        fun i _ ↦ (mcomp i).sub (mμ.comp measurable_fst))
    exact (measurable_const.mul ((measurable_const.mul (mμ.comp measurable_fst).enorm).add
      measurable_const)).add (measurable_const.mul mm.enorm)
  obtain ⟨W,mW,dom,int⟩ := OuterTraining.majorant (analysisLaw P J) M mM (spectralNoise P U)
  refine ⟨W,mW,fun w ↦ (iSup_le fun θ ↦ ?_).trans (dom w),fun t ↦ ?_⟩
  · let c := fun i ↦ X (w.1,w.2 i)
    let g := ∫ d, U θ d ∂P
    have le := Score.pointwise hJ (fun _ : Unit ↦ L θ) c (μ w.1)
      (fun _ : Unit ↦ fun i ↦ U θ (w.2 i)) (fun _ ↦ g) (fun _ ↦ op θ)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ()
    have ext := ENNReal.ofReal_le_ofReal le
    simp (disch := positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul,ofReal_norm] at ext
    apply ext.trans
    change _ ≤ (ENNReal.ofReal H * (ENNReal.ofReal A * ‖μ w.1‖ₑ + spectralMean P U) +
      ENNReal.ofReal A * ‖center P (fun d ↦ X (w.1,d)) w.2‖ₑ) + spectralNoise P U w.2
    have hα : ‖g‖ₑ ≤ spectralMean P U := le_iSup (fun q ↦ ‖∫ d, U q d ∂P‖ₑ) θ
    have hζ := le_iSup (fun q ↦ ‖center P (U q) w.2‖ₑ) θ
    apply add_le_add _ hζ
    apply add_le_add _ le_rfl
    exact mul_le_mul' le_rfl (add_le_add le_rfl hα)
  · rw [int]
    apply add_le_add _ le_rfl
    change (∫⁻ s : Fin J → D, b t + ENNReal.ofReal A * ‖center P (fun d ↦ X (t,d)) s‖ₑ ∂analysisLaw P J) ≤ _
    rw [lintegral_add_left measurable_const,lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact add_le_add le_rfl (mul_le_mul' le_rfl (coefficient_deviation P hJ _ (mX.comp measurable_prodMk_left)))

/-- Conditional outer expectation for each realized training sample at arbitrary degree. -/
theorem conditional_certificate (P : Measure D) [IsProbabilityMeasure P] (hJ : 0 < J)
    (L : Θ → V K →L[ℝ] F) (X : T × D → V K) (mX : Measurable X) (U : Θ → D → F)
    (A : ℝ) (pos : 0 ≤ A) (op : ∀ θ, ‖L θ‖ ≤ A) (t : T) :
    outerMean (analysisLaw P J) (fun s ↦ discrepancy L X U (t,s)) ≤ fourTerms P J A X U t := by
  obtain ⟨W,mW,dom,int⟩ := certificate_majorant P hJ L X mX U A pos op
  exact (iInf_le (fun g : {g : (Fin J → D) → ℝ≥0∞ // Measurable g ∧
    (fun s ↦ discrepancy L X U (t,s)) ≤ g} ↦ ∫⁻ s, g.val s ∂analysisLaw P J)
    ⟨fun s ↦ W (t,s),mW.comp measurable_prodMk_left,fun s ↦ dom (t,s)⟩).trans (int t)

end Camel.ScoreCertificate
