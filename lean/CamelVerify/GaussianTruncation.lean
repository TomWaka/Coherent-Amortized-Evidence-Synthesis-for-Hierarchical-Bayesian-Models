module

public import CamelVerify.GaussianShift
public import CamelVerify.MaternEnvelope

/-! Response truncation under the random-design Gaussian group law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Camel.GaussianTruncation

/-- Coordinatewise Gaussian tails give a uniform bound over the whole response group,
including dependent coordinates and zero-variance padding. -/
theorem response_tail {G : Type*} [MeasurableSpace G] {N : ℕ}
    (Q : Measure G) [IsProbabilityMeasure Q]
    (κ : Kernel G (EuclideanSpace ℝ (Fin N))) [IsMarkovKernel κ]
    (m : G → Fin N → ℝ) (v : G → Fin N → ℝ≥0)
    (law : ∀ g i, (κ g).map (fun y ↦ y i) = gaussianReal (m g i) (v g i))
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 < V)
    (hm : ∀ g i, |m g i| ≤ U) (hv : ∀ g i, (v g i : ℝ) ≤ V) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ T ≥ 0,
      (Q ⊗ₘ κ).real {w | ∃ i, T < |w.2 i|} ≤ A * exp (-c * T^2) := by
  let c := 1 / (8 * V)
  let A := 2 * exp (c * (2 * U)^2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : 2 ≤ A := by
    dsimp [A]
    linarith [one_le_exp (show 0 ≤ c * (2*U)^2 by positivity)]
  refine ⟨(N + 1 : ℝ)*A, c, by positivity, hc, fun T hT ↦ ?_⟩
  let E := {w : G × EuclideanSpace ℝ (Fin N) | ∃ i, T < |w.2 i|}
  have Eeq : E = ⋃ i : Fin N, {w | T < |w.2 i|} := by ext; simp [E]
  have me : MeasurableSet E := by
    rw [Eeq]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (by fun_prop)
  have bound (g : G) (i : Fin N) :
      (κ g).real {y | T < |y i|} ≤ A * exp (-c * T^2) := by
    by_cases large : 2*U ≤ T
    · have mp : MeasurePreserving (fun y ↦ y i) (κ g) (gaussianReal (m g i) (v g i)) :=
        ⟨by fun_prop, law g i⟩
      have mono : (κ g).real {y | T < |y i|} ≤ (κ g).real {y | T ≤ |y i|} :=
        measureReal_mono fun y (hy : T < |y i|) ↦ (show T ≤ |y i| from hy.le)
      apply mono.trans
      rw [show {y : EuclideanSpace ℝ (Fin N) | T ≤ |y i|} =
        (fun y ↦ y i) ⁻¹' {x : ℝ | T ≤ |x|} from rfl, measureReal_def,
        mp.measure_preimage (measurableSet_le measurable_const continuous_abs.measurable).nullMeasurableSet]
      apply (GaussianShift.gaussian_tail (hm g i) (by linarith only [large, hU]) hV (hv g i)).trans
      apply mul_le_mul hA (exp_le_exp.mpr ?_) (exp_pos _).le (by linarith)
      dsimp [c]
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ T - 2*U by linarith) (show 0 ≤ 3*T - 2*U by linarith)]
    · apply measureReal_le_one.trans
      dsimp [A]
      rw [mul_assoc, ← exp_add]
      have ht : T^2 ≤ (2*U)^2 := pow_le_pow_left₀ hT (le_of_not_ge large) 2
      linarith [one_le_exp (show 0 ≤ c * (2*U)^2 + -c * T^2 by nlinarith [mul_le_mul_of_nonneg_left ht hc.le])]
  have fiber (g : G) : (κ g).real (Prod.mk g ⁻¹' E) ≤ (N+1 : ℝ)*A * exp (-c * T^2) := by
    rw [Eeq, preimage_iUnion]
    apply (measureReal_iUnion_fintype_le _).trans
    apply (Finset.sum_le_sum fun i _ ↦ bound g i).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ N+1 by linarith)
      (show 0 ≤ A * exp (-c * T^2) by positivity)).trans_eq (by ring)
  change (Q ⊗ₘ κ).real E ≤ _
  rw [measureReal_def, Measure.compProd_apply me]
  have h := lintegral_mono (μ := Q) fun g ↦
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (κ g) _)
      (show 0 ≤ (N+1 : ℝ)*A*exp (-c*T^2) by positivity)).mpr (fiber g)
  simpa only [lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal (show 0 ≤ (N+1 : ℝ)*A*exp (-c*T^2) by positivity)] using
    ENNReal.toReal_mono (by simp) h

section TruncatedLoss

variable {G : Type*} [MeasurableSpace G] {N : ℕ}
    (Q : Measure G) [IsProbabilityMeasure Q]
    (κ : Kernel G (EuclideanSpace ℝ (Fin N))) [IsMarkovKernel κ]
    (m : G → Fin N → ℝ) (v : G → Fin N → ℝ≥0)
    (law : ∀ g i, (κ g).map (fun y ↦ y i) = gaussianReal (m g i) (v g i))
    {U V : ℝ} (hV : 0 < V) (hm : ∀ g i, |m g i| ≤ U) (hv : ∀ g i, (v g i : ℝ) ≤ V)

include law hm hv in
private theorem response_fourth_envelope :
    Integrable (fun w : G × EuclideanSpace ℝ (Fin N) ↦ (1 + ‖w.2‖^2)^4) (Q ⊗ₘ κ) := by
  obtain ⟨C, bound⟩ := MaternEnvelope.gaussian_moment_bound 8 U (√V)
  have coord (i : Fin N) : MemLp (fun w : G × EuclideanSpace ℝ (Fin N) ↦ (w.2 i)^2)
      4 (Q ⊗ₘ κ) := by
    apply (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).mp
    let f := fun w : G × EuclideanSpace ℝ (Fin N) ↦ |w.2 i|^8
    have h : Integrable f (Q ⊗ₘ κ) := by
      have mf : StronglyMeasurable f := by dsimp [f]; simp only [← Real.norm_eq_abs]; fun_prop
      apply (Measure.integrable_compProd_iff mf.aestronglyMeasurable).2
      have mp g : MeasurePreserving (fun y ↦ y i) (κ g) (gaussianReal (m g i) (v g i)) :=
        ⟨by fun_prop, law g i⟩
      constructor
      · apply ae_of_all
        intro g
        have hh := (memLp_id_gaussianReal (μ := m g i) (v := v g i) (8 : ℝ≥0)).integrable_norm_pow
          (p := 8) (by decide)
        simpa [f, Function.comp_def, Real.norm_eq_abs] using (mp g).integrable_comp_of_integrable hh
      · apply Integrable.of_bound (mf.norm.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable C
        apply ae_of_all
        intro g
        have hpos (y : EuclideanSpace ℝ (Fin N)) : ‖f (g,y)‖ = |y i|^8 :=
          Real.norm_of_nonneg (by dsimp [f]; positivity)
        simp_rw [hpos]
        rw [← integral_map (mp g).measurable.aemeasurable (f := fun x : ℝ ↦ |x|^8) (by fun_prop),
          (mp g).map_eq, Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
        exact bound _ _ (hm g i) (sqrt_le_sqrt (hv g i))
    convert h using 1
    funext w
    norm_num [f, Real.norm_eq_abs, abs_pow, ← pow_mul]
    rw [show (8 : ℕ) = 2*4 by decide, pow_mul, pow_mul, sq_abs]
  have h := ((memLp_const (μ := Q ⊗ₘ κ) (p := 4) (1 : ℝ)).add
    (memLp_finsetSum Finset.univ fun i _ ↦ coord i)).integrable_norm_pow (p := 4) (by decide)
  have eqn (w : G × EuclideanSpace ℝ (Fin N)) :
      ‖1 + ∑ i, (w.2 i)^2‖ = 1 + ‖w.2‖^2 := by
    rw [Real.norm_of_nonneg (by positivity), EuclideanSpace.real_norm_sq_eq]
  simpa only [Pi.add_apply, Finset.sum_apply, eqn] using h

include law hV hm hv in
/-- The off-truncation squared coefficient risk. The constants are uniform in every
coefficient dimension and every rule satisfying the two displayed radial bounds. -/
theorem coefficient_loss_tail (hU : 0 ≤ U) {F K : ℝ} (hF : 0 ≤ F) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ T ≥ 1, ∀ k : ℕ,
      ∀ f a : G × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k),
      (∀ w, ‖f w‖ ≤ F * (1+T^2)) → (∀ w, ‖a w‖ ≤ K * (1+‖w.2‖^2)) →
      (∫ w in {w | ∃ i, T < |w.2 i|}, ‖f w - a w‖^2 ∂(Q ⊗ₘ κ)) ≤ B * exp (-b*T^2) := by
  obtain ⟨A,c,hA,hc,tail⟩ := response_tail Q κ m v law hU hV hm hv
  let P := Q ⊗ₘ κ
  let u := fun w : G × EuclideanSpace ℝ (Fin N) ↦ 1 + ‖w.2‖^2
  have h4 : Integrable (fun w ↦ u w ^ 4) P := response_fourth_envelope Q κ m v law hm hv
  let D := ∫ w, u w ^ 4 ∂P
  have hD : 0 ≤ D := integral_nonneg fun _ ↦ by positivity
  let b := c / 2
  refine ⟨(F+K)^2*(A+D)+1, b, by positivity, half_pos hc, ?_⟩
  intro T hT k f a hf ha
  let E := {w : G × EuclideanSpace ℝ (Fin N) | ∃ i, T < |w.2 i|}
  have me : MeasurableSet E := by
    rw [show E = ⋃ i, {w | T < |w.2 i|} by ext; simp [E]]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (by fun_prop)
  let t := exp (b*T^2)
  have ht : 0 < t := exp_pos _
  have sing (w) (hw : w ∈ E) : ‖f w - a w‖^2 ≤ (F+K)^2 * (t + t⁻¹ * u w^4) := by
    obtain ⟨i,hi⟩ := hw
    have le := (show T < |w.2 i| from hi).le.trans (PiLp.norm_apply_le w.2 i)
    have hfu : ‖f w‖ ≤ F*u w := (hf w).trans (mul_le_mul_of_nonneg_left
      (by dsimp [u]; linarith [pow_le_pow_left₀ (by linarith : 0 ≤ T) le 2]) hF)
    have hsub := (norm_sub_le (f w) (a w)).trans (add_le_add hfu (ha w))
    rw [← add_mul] at hsub
    apply (pow_le_pow_left₀ (norm_nonneg _) hsub 2).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (le_of_mul_le_mul_left _ ht : _)
    field_simp
    nlinarith [sq_nonneg (t - (u w)^2), sq_nonneg t, sq_nonneg ((u w)^2)]
  have major : Integrable (fun w ↦ (F+K)^2 * (t + t⁻¹ * u w^4)) P :=
    ((integrable_const t).add (h4.const_mul _)).const_mul _
  have small := tail T (by linarith)
  have integ : ∫ w in E, u w^4 ∂P ≤ D :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ ↦ by positivity) h4
  change ∫ w in E, ‖f w - a w‖^2 ∂P ≤ _
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) major.integrableOn
    ((ae_restrict_mem me).mono sing)).trans
  rw [integral_const_mul, integral_add (integrable_const _) (h4.integrableOn.const_mul _),
    integral_const_mul, setIntegral_const, smul_eq_mul]
  have ex : exp (-c*T^2)*t = exp (-b*T^2) := by
    rw [← exp_add]; dsimp [b]; congr 1; ring
  have inv : t⁻¹ = exp (-b*T^2) := by rw [← exp_neg]; dsimp [b]; congr 1; ring
  calc _ ≤ (F+K)^2 * ((A*exp (-c*T^2))*t + t⁻¹*D) := by gcongr
       _ = (F+K)^2 * (A+D) * exp (-b*T^2) := by rw [mul_assoc A, ex, inv]; ring
       _ ≤ _ := by gcongr; linarith

end TruncatedLoss

end Camel.GaussianTruncation
