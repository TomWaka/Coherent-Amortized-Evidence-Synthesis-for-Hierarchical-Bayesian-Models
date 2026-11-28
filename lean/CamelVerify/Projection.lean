module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

/-! Squared-loss projection under a pair law and its population version. -/

@[expose] public section

open MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace Camel.Projection

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

noncomputable def gram (μ : Measure Ω) (X : ι → Ω → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ ∫ w, X i w * X j w ∂μ

noncomputable def moment (μ : Measure Ω) (X : ι → Ω → ℝ) (V : Ω → ℝ) (i : ι) :=
  ∫ w, X i w * V w ∂μ

noncomputable def prediction (X : ι → Ω → ℝ) (s : ι → ℝ) (w : Ω) := ∑ i, s i * X i w
noncomputable def risk (μ : Measure Ω) (X : ι → Ω → ℝ) (V : Ω → ℝ) (s : ι → ℝ) :=
  ∫ w, (prediction X s w - V w)^2 ∂μ

private theorem predLp {μ : Measure Ω} {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (s : ι → ℝ) : MemLp (prediction X s) 2 μ :=
  memLp_finsetSum _ fun i _ ↦ (hX i).const_mul _

private theorem pred_moment {μ : Measure Ω} {X : ι → Ω → ℝ} {V : Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hV : MemLp V 2 μ) (s : ι → ℝ) :
    ∫ w, prediction X s w * V w ∂μ = s ⬝ᵥ moment μ X V := by
  simp only [prediction, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, dotProduct, moment]
  · exact fun i _ ↦ ((hX i).integrable_mul hV).const_mul _

theorem risk_expansion {μ : Measure Ω} {X : ι → Ω → ℝ} {V : Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hV : MemLp V 2 μ) (s : ι → ℝ) :
    risk μ X V s = s ⬝ᵥ (gram μ X *ᵥ s) - 2 * (s ⬝ᵥ moment μ X V) + ∫ w, V w ^ 2 ∂μ := by
  have hp := predLp hX s
  have hd : moment μ X (prediction X s) = gram μ X *ᵥ s := by
    funext i
    simp only [moment, prediction, Finset.mul_sum]
    simp_rw [show ∀ j w, X i w * (s j * X j w) = s j * (X i w * X j w) by intros; ring]
    rw [integral_finsetSum]
    · simp [integral_const_mul, gram, mulVec, dotProduct, mul_comm]
    · exact fun j _ ↦ ((hX i).integrable_mul (hX j)).const_mul _
  have hi (w : Ω) : (prediction X s w - V w)^2 =
      prediction X s w * prediction X s w - 2 * (prediction X s w * V w) + V w ^ 2 := by ring
  simp only [risk, hi]
  rw [integral_add, integral_sub, integral_const_mul, pred_moment hX hp, hd, pred_moment hX hV]
  · exact hp.integrable_mul hp
  · exact (hp.integrable_mul hV).const_mul _
  · exact (hp.integrable_mul hp).sub ((hp.integrable_mul hV).const_mul _)
  · simpa only [pow_two, Pi.mul_def] using hV.integrable_mul hV

/-- Conditional identity for the actual squared pair loss. The pair law is the measure μ. -/
theorem group_projection [DecidableEq ι] {μ : Measure Ω} {X : ι → Ω → ℝ} {V : Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hV : MemLp V 2 μ)
    (hΓ : IsUnit (gram μ X).det) (s : ι → ℝ) :
    let a := (gram μ X)⁻¹ *ᵥ moment μ X V
    risk μ X V s - risk μ X V a = (s-a) ⬝ᵥ (gram μ X *ᵥ (s-a)) := by
  intro a
  have hn : gram μ X *ᵥ a = moment μ X V := by
    simp [a, mulVec_mulVec, Matrix.mul_nonsing_inv _ hΓ]
  have hs : (gram μ X)ᵀ = gram μ X := by ext i j; simp [gram, mul_comm]
  have hx := dotProduct_transpose_mulVec (gram μ X) a s
  rw [hs] at hx
  rw [risk_expansion hX hV, risk_expansion hX hV, ← hn, mulVec_sub, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, hx]
  ring

/-- Extended-risk version of the outer expectation, including non-square-integrable rules. -/
theorem population_projection {D : Type*} [MeasurableSpace D] [DecidableEq ι]
    (ν : Measure D) {μ : Measure Ω} {X : ι → Ω → ℝ} (V : D → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hV : ∀ d, MemLp (V d) 2 μ) (hΓ : IsUnit (gram μ X).det)
    (f : D → ι → ℝ)
    (ha : AEMeasurable (fun d ↦ ENNReal.ofReal (risk μ X (V d)
      ((gram μ X)⁻¹ *ᵥ moment μ X (V d)))) ν) :
    let a := fun d ↦ (gram μ X)⁻¹ *ᵥ moment μ X (V d)
    (∫⁻ d, ENNReal.ofReal (risk μ X (V d) (f d)) ∂ν) =
      (∫⁻ d, ENNReal.ofReal (risk μ X (V d) (a d)) ∂ν) +
      ∫⁻ d, ENNReal.ofReal ((f d - a d) ⬝ᵥ (gram μ X *ᵥ (f d - a d))) ∂ν := by
  intro a
  rw [← lintegral_add_left' ha]
  apply lintegral_congr
  intro d
  have h := group_projection hX (hV d) hΓ (f d)
  change risk μ X (V d) (f d) - risk μ X (V d) (a d) = _ at h
  have hor : 0 ≤ risk μ X (V d) (a d) := integral_nonneg fun _ ↦ sq_nonneg _
  have hq : 0 ≤ (f d-a d) ⬝ᵥ (gram μ X *ᵥ (f d-a d)) := by
    have hm : moment μ X (fun _ ↦ 0) = 0 := by ext i; simp [moment]
    have z := risk_expansion (V := fun _ ↦ 0) hX (MemLp.zero) (f d-a d)
    simp only [hm, dotProduct_zero, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
      integral_zero, add_zero] at z
    rw [← z]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [sub_eq_iff_eq_add.mp h, ENNReal.ofReal_add hq hor, add_comm]

/-- Joint measurability of the pair labels gives measurability of the oracle risk. -/
theorem oracle_risk_measurable {D : Type*} [MeasurableSpace D] [DecidableEq ι]
    {μ : Measure Ω} [SFinite μ] {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {V : D → Ω → ℝ} (hV : Measurable (Function.uncurry V)) :
    Measurable (fun d ↦ risk μ X (V d) ((gram μ X)⁻¹ *ᵥ moment μ X (V d))) := by
  have hm (i : ι) : Measurable (fun d ↦ moment μ X (V d) i) := by
    exact (((hX i).comp measurable_snd).mul hV).stronglyMeasurable.integral_prod_right'.measurable
  let a := fun d ↦ (gram μ X)⁻¹ *ᵥ moment μ X (V d)
  have ha (i : ι) : Measurable (fun d ↦ a d i) := by
    change Measurable (fun d ↦ ∑ j, (gram μ X)⁻¹ i j * moment μ X (V d) j)
    fun_prop
  have ht : Measurable (fun p : D × Ω ↦ prediction X (a p.1) p.2) := by
    change Measurable (fun p : D × Ω ↦ ∑ i, a p.1 i * X i p.2)
    fun_prop
  exact ((ht.sub hV).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

/-- Every rule is allowed in the extended-risk identity. The bounded labels on the
truncated experiment give a finite optimum, so subtraction is well defined. -/
theorem pairwise_pythagoras {D : Type*} [MeasurableSpace D] [DecidableEq ι]
    {ν : Measure D} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hX₂ : ∀ i, MemLp (X i) 2 μ)
    {V : D → Ω → ℝ} (hV : Measurable (Function.uncurry V)) {M : ℝ}
    (hb : ∀ d w, |V d w| ≤ M) (hΓ : IsUnit (gram μ X).det) (f : D → ι → ℝ) :
    let a := fun d ↦ (gram μ X)⁻¹ *ᵥ moment μ X (V d)
    (∫⁻ d, ENNReal.ofReal (risk μ X (V d) (f d)) ∂ν) -
      (∫⁻ d, ENNReal.ofReal (risk μ X (V d) (a d)) ∂ν) =
      ∫⁻ d, ENNReal.ofReal ((f d - a d) ⬝ᵥ (gram μ X *ᵥ (f d - a d))) ∂ν := by
  intro a
  have hV₂ (d : D) : MemLp (V d) 2 μ := by
    apply MemLp.of_bound ((hV.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) M
    exact ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hb d w
  have ha := ENNReal.measurable_ofReal.comp (oracle_risk_measurable (μ := μ) hX hV)
  have h₁ := population_projection ν V hX₂ hV₂ hΓ f ha.aemeasurable
  have h₀ := population_projection ν V hX₂ hV₂ hΓ (fun _ ↦ 0) ha.aemeasurable
  have bound : (∫⁻ d, ENNReal.ofReal (risk μ X (V d) 0) ∂ν) ≤ ENNReal.ofReal (M^2) := by
    calc _ ≤ ∫⁻ _ : D, ENNReal.ofReal (M^2) ∂ν := by
          apply lintegral_mono
          intro d
          apply ENNReal.ofReal_le_ofReal
          calc _ ≤ ∫ _ : Ω, M^2 ∂μ := by
                 apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
                   (integrable_const _)
                 filter_upwards with w
                 simpa [prediction] using sq_le_sq' (abs_le.mp (hb d w)).1 (abs_le.mp (hb d w)).2
               _ = _ := by simp
         _ = _ := by simp
  have fin : (∫⁻ d, ENNReal.ofReal (risk μ X (V d) (a d)) ∂ν) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt _ (lt_of_le_of_lt bound ENNReal.ofReal_lt_top)
    rw [h₀]
    exact le_self_add
  rw [h₁, add_comm, ENNReal.add_sub_cancel_right fin]

/-- The same-point terms and independent cross terms for two iid evaluation points. -/
theorem pair_moment {ν : Measure Ω} [IsProbabilityMeasure ν] {f g : Ω → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ z : Ω × Ω, (f z.1 - f z.2) * (g z.1 - g z.2) ∂(ν.prod ν) =
      2 * ((∫ u, f u * g u ∂ν) - (∫ u, f u ∂ν) * ∫ u, g u ∂ν) := by
  have f₁ := hf.comp_measurePreserving (measurePreserving_fst (μ := ν) (ν := ν))
  have f₂ := hf.comp_measurePreserving (measurePreserving_snd (μ := ν) (ν := ν))
  have g₁ := hg.comp_measurePreserving (measurePreserving_fst (μ := ν) (ν := ν))
  have g₂ := hg.comp_measurePreserving (measurePreserving_snd (μ := ν) (ν := ν))
  have e (z : Ω × Ω) : (f z.1 - f z.2) * (g z.1 - g z.2) =
      (f z.1 * g z.1 - f z.1 * g z.2) + (f z.2 * g z.2 - g z.1 * f z.2) := by ring
  simp_rw [e]
  rw [integral_add, integral_sub, integral_sub,
      integral_fun_fst (fun u ↦ f u * g u), integral_fun_snd (fun u ↦ f u * g u),
      integral_prod_mul f g, integral_prod_mul g f, probReal_univ, one_smul]
  · ring
  · exact f₂.integrable_mul g₂
  · exact g₁.integrable_mul f₂
  · exact f₁.integrable_mul g₁
  · exact f₁.integrable_mul g₂
  · exact (f₁.integrable_mul g₁).sub (f₁.integrable_mul g₂)
  · exact (f₂.integrable_mul g₂).sub (g₁.integrable_mul f₂)

omit [Fintype ι] in
/-- The Gram matrix of centered orthonormal features is twice the identity. -/
theorem pair_gram [DecidableEq ι] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {φ : ι → Ω → ℝ} (hφ : ∀ i, MemLp (φ i) 2 ν) (hm : ∀ i, ∫ u, φ i u ∂ν = 0)
    (ho : ∀ i j, ∫ u, φ i u * φ j u ∂ν = if i = j then 1 else 0) :
    gram (ν.prod ν) (fun i z ↦ φ i z.1 - φ i z.2) = 2 • (1 : Matrix ι ι ℝ) := by
  ext i j
  simp only [gram, pair_moment (hφ i) (hφ j), hm, ho, mul_zero, sub_zero, Matrix.smul_apply,
    Matrix.one_apply, nsmul_eq_mul, Nat.cast_ofNat]

end Camel.Projection
