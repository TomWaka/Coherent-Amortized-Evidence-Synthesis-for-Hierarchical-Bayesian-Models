module

public import CamelVerify.Transfer
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Quantitative comparison of exact and learned posteriors on a compact parameter space. -/

@[expose] public section

open MeasureTheory Real Filter Set
open scoped Topology ENNReal

namespace Camel.PosteriorScore

open Transfer

variable {H : Type*} [MeasurableSpace H]

/-- Compare a normalized tilt with its base probability using the unnormalized density error. -/
theorem tilt_distance (P : Measure H) [IsProbabilityMeasure P] {r : H → ℝ}
    (hi : Integrable (fun x ↦ exp (r x)) P) :
    TV (P.tilted r) P ≤ ∫ x, |exp (r x) - 1| ∂P := by
  let e := fun x ↦ exp (r x)
  let Z := ∫ x, e x ∂P
  have hz : 0 < Z := integral_exp_pos hi
  have hr := aemeasurable_of_aemeasurable_exp hi.aemeasurable
  have hdiff : Integrable (fun x ↦ e x - 1) P := hi.sub (integrable_const 1)
  have hnorm : |Z - 1| ≤ ∫ x, |e x - 1| ∂P := by
    simpa [Real.norm_eq_abs, integral_sub hi (integrable_const (1 : ℝ)), Z, e] using
      (norm_integral_le_integral_norm (μ := P) (fun x ↦ e x - 1))
  have := isProbabilityMeasure_tilted hi
  unfold TV
  rw [tvDist_eq_integral_abs_rnDeriv_of_ac (tilted_absolutelyContinuous P r)]
  apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr
  calc
    _ ≤ ∫ x, (|e x - 1| + e x * |1 - Z⁻¹|) ∂P := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hdiff.abs.add (hi.mul_const _))
      filter_upwards [rnDeriv_tilted_left_self hr] with x hx
      rw [hx, ENNReal.toReal_ofReal (div_pos (exp_pos _) hz).le]
      change |1 - e x / Z| ≤ _
      calc _ = |(1 - e x) + e x * (1 - Z⁻¹)| := by congr 1; rw [div_eq_mul_inv]; ring
           _ ≤ _ := by simpa [abs_mul, abs_of_pos (exp_pos (r x)), e, abs_sub_comm (1 : ℝ)]
                         using abs_add_le (1 - e x) (e x * (1 - Z⁻¹))
    _ = (∫ x, |e x - 1| ∂P) + |Z - 1| := by
      rw [integral_add hdiff.abs (hi.mul_const _), integral_mul_const]
      congr 1
      change Z * |1 - Z⁻¹| = |Z - 1|
      calc _ = |Z| * |1 - Z⁻¹| := by rw [abs_of_pos hz]
           _ = _ := by rw [← abs_mul]; congr 1; field_simp
    _ ≤ _ := by change _ ≤ (∫ x, |e x - 1| ∂P) * 2; linarith

/-- Convexity of the exponential turns a linear score error into an integrable majorant. -/
theorem tilt_score_bound (P : Measure H) [IsProbabilityMeasure P] {r t : H → ℝ} {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hr : AEMeasurable r P)
    (hi : Integrable (fun x ↦ exp (t x)) P)
    (bound : ∀ᵐ x ∂P, |r x| ≤ z * t x) (ht : ∀ᵐ x ∂P, 0 ≤ t x) :
    TV (P.tilted r) P ≤ z * ∫ x, exp (t x) ∂P := by
  have comp : ∀ᵐ x ∂P, exp (r x) ≤ exp (t x) := by
    filter_upwards [bound, ht] with x hx hn
    exact exp_le_exp.mpr ((le_abs_self _).trans (hx.trans (mul_le_of_le_one_left hn hz')))
  have ir : Integrable (fun x ↦ exp (r x)) P :=
    hi.mono' hr.exp.aestronglyMeasurable (comp.mono fun x h ↦ by
      simpa only [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using h)
  apply (tilt_distance P ir).trans
  rw [← integral_const_mul]
  apply integral_mono_ae (ir.sub (integrable_const 1)).abs (hi.const_mul z)
  filter_upwards [bound] with x hx
  have upper := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (t x))
    (sub_nonneg.mpr hz') hz (sub_add_cancel 1 z)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at upper
  have he := exp_le_exp.mpr hx
  have h := exp_le_exp.mpr (le_abs_self (r x))
  change |exp (r x) - 1| ≤ z * exp (t x)
  exact abs_le.mpr ⟨by linarith [add_one_le_exp (r x), add_one_le_exp |r x|, neg_le_abs (r x)],
    by linarith⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

noncomputable def scaledScore (Θ : Set V) (J : ℕ) (R : V → ℝ) :=
  ⨆ x : Θ, ‖(√(J : ℝ))⁻¹ • gradient R x.val‖

/-- From the actual supremum of the ambient gradient to a global anchored residual bound. -/
theorem residual_from_score {Θ : Set V} (compact : IsCompact Θ) (conv : Convex ℝ Θ)
    (x₀ : Θ) {J : ℕ} (hJ : 0 < J) {R : V → ℝ} (smooth : ∀ x ∈ Θ, ContDiffAt ℝ 1 R x) :
    0 ≤ scaledScore Θ J R ∧ ∀ x : Θ,
      |R x - R x₀| ≤ scaledScore Θ J R * (√(J : ℝ) * ‖x.val - x₀.val‖) := by
  let s := √(J : ℝ)
  have hs : 0 < s := sqrt_pos.mpr (by exact_mod_cast hJ)
  let φ := fun x : V ↦ ‖s⁻¹ • gradient R x‖
  have form (x : V) : φ x = s⁻¹ * ‖fderiv ℝ R x‖ := by
    simp [φ, gradient, norm_smul, abs_of_pos hs]
  have cont : ContinuousOn φ Θ := by
    simp_rw [funext form]
    exact continuousOn_const.mul (fun x hx ↦
      ((smooth x hx).continuousAt_fderiv (by norm_num)).norm.continuousWithinAt)
  have hb : BddAbove (range (fun x : Θ ↦ φ x)) := by
    rw [← image_eq_range]
    exact (compact.image_of_continuousOn cont).bddAbove
  have H (x : Θ) : φ x ≤ scaledScore Θ J R := le_ciSup hb x
  refine ⟨(norm_nonneg _).trans (H x₀), fun x ↦ ?_⟩
  have h := residual_gradient (J := (J : ℝ)) (Z := scaledScore Θ J R) conv x₀.property x.property
    (fun y hy ↦ (smooth y hy).differentiableAt (by norm_num)) (fun y hy ↦ ?_)
  · exact h.trans_eq (by ring)
  · have h := H ⟨y, hy⟩
    rw [form, inv_mul_eq_div] at h
    exact ((div_le_iff₀ hs).mp h).trans_eq (mul_comm _ _)


variable [MeasurableSpace V] [BorelSpace V] {Θ : Set V}

/-- Bayesian updating with the prior carried by the parameter set. -/
noncomputable def posterior (prior : Measure Θ) (l : V → ℝ) :=
  prior.tilted (fun x : Θ ↦ l x)

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
private theorem exp_integrable (prior : Measure Θ) [IsProbabilityMeasure prior]
    (compact : IsCompact Θ) {l : V → ℝ} (hl : ContinuousOn l Θ) :
    Integrable (fun x : Θ ↦ exp (l x)) prior := by
  have := isCompact_iff_compactSpace.mp compact
  exact (continuous_exp.comp hl.domRestrict).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem probability_posterior (prior : Measure Θ) [IsProbabilityMeasure prior]
    (compact : IsCompact Θ) {l : V → ℝ} (hl : ContinuousOn l Θ) :
    IsProbabilityMeasure (posterior prior l) :=
  isProbabilityMeasure_tilted (exp_integrable prior compact hl)

/-- One-sample comparison of the actual likelihood updates, allowing an arbitrary additive
constant in the learned likelihood. Only the exact posterior enters the moment on the right. -/
theorem posterior_distance (prior : Measure Θ) [IsProbabilityMeasure prior]
    (compact : IsCompact Θ) (conv : Convex ℝ Θ) (x₀ : Θ) {J : ℕ} (hJ : 0 < J)
    (l R : V → ℝ) (hl : ContinuousOn l Θ) (smooth : ∀ x ∈ Θ, ContDiffAt ℝ 1 R x)
    (small : scaledScore Θ J R ≤ 1) :
    TV (posterior prior (l + R)) (posterior prior l) ≤ scaledScore Θ J R *
      ∫ x : Θ, exp (√(J : ℝ) * ‖x.val - x₀.val‖) ∂(posterior prior l) := by
  let P := posterior prior l
  have := probability_posterior prior compact hl
  let r := fun x : Θ ↦ R x - R x₀
  have cr : ContinuousOn R Θ := fun x hx ↦ (smooth x hx).continuousAt.continuousWithinAt
  have update : posterior prior (l + R) = P.tilted r := by
    have shift := Camel.shift_update P (fun x : Θ ↦ R x) (-(R x₀))
    rw [show P.tilted r = P.tilted (fun x : Θ ↦ R x) by simpa [r, sub_eq_add_neg] using shift]
    exact (tilted_tilted (exp_integrable prior compact hl) _).symm
  rw [update]
  obtain ⟨nonneg, bound⟩ := residual_from_score compact conv x₀ hJ smooth
  let t := fun x : V ↦ √(J : ℝ) * ‖x - x₀.val‖
  apply tilt_score_bound P (r := r) (t := fun x : Θ ↦ t x.val) nonneg small
    (cr.domRestrict.measurable.sub_const (R x₀)).aemeasurable
    (exp_integrable P compact (l := t) (by dsimp [t]; fun_prop)) (ae_of_all _ bound)
  exact ae_of_all _ fun x ↦ by dsimp [t]; positivity


/-- Outer-probability convergence to zero for nonnegative errors on varying experiments. -/
def Vanishes {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j))
    (f : ∀ j, Ω j → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun j ↦ (μ j).real {w | ε ≤ f j w}) atTop (𝓝 0)

/-- Stochastic boundedness above on the same varying experiments. -/
def TightAbove {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j))
    (f : ∀ j, Ω j → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, (μ j).real {w | M < f j w} < δ

section Limits

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]

private theorem product_control {z f e : ∀ j, Ω j → ℝ} (hz : Vanishes μ z)
    (hf : TightAbove μ f) (point : ∀ᶠ j in atTop, ∀ w, 0 ≤ z j w ∧
      (z j w ≤ 1 → e j w ≤ z j w * f j w)) : Vanishes μ e := by
  intro ε hε
  apply tendsto_order.mpr
  refine ⟨fun _ hb ↦ .of_forall fun _ ↦ hb.trans_le measureReal_nonneg, fun δ hδ ↦ ?_⟩
  obtain ⟨M, hM, hm⟩ := hf _ (half_pos hδ)
  let t := min 1 (ε / M)
  have sc := (tendsto_order.mp (hz t (lt_min zero_lt_one (div_pos hε hM)))).2 _ (half_pos hδ)
  filter_upwards [sc, hm, point] with j hs hf' hp
  have sub : {w | ε ≤ e j w} ⊆ {w | t ≤ z j w} ∪ {w | M < f j w} := by
    intro w hw
    by_contra bad
    obtain ⟨hz', hf''⟩ := not_or.mp bad
    have zt : z j w < t := lt_of_not_ge hz'
    have h := (hp w).2 ((zt.trans_le (min_le_left ..)).le)
    have h' := h.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hf'') (hp w).1)
    exact (not_lt_of_ge hw) (h'.trans_lt ((lt_div_iff₀ hM).mp (zt.trans_le (min_le_right ..))))
  exact (measureReal_mono (μ := μ j) sub).trans_lt
    ((measureReal_union_le _ _).trans_lt ((add_lt_add hs hf').trans_eq (add_halves δ)))

/-- Exact-posterior exponential localization and a vanishing score imply equivalence of
the two normalized Bayesian updates on the original parameter space. -/
theorem posterior_limit (prior : Measure Θ) [IsProbabilityMeasure prior] (compact : IsCompact Θ)
    (conv : Convex ℝ Θ) (x₀ : Θ) (l R : ∀ j, Ω j → V → ℝ)
    (hl : ∀ j w, ContinuousOn (l j w) Θ)
    (smooth : ∀ j w x, x ∈ Θ → ContDiffAt ℝ 1 (R j w) x)
    (score : Vanishes μ (fun j w ↦ scaledScore Θ j (R j w)))
    (moment : TightAbove μ (fun j w ↦ ∫ x : Θ, exp (√(j : ℝ) * ‖x.val - x₀.val‖)
      ∂(posterior prior (l j w)))) :
    Vanishes μ (fun j w ↦ TV (posterior prior (l j w + R j w)) (posterior prior (l j w))) := by
  apply product_control μ score moment
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  exact fun w ↦ ⟨(residual_from_score compact conv x₀ hj (smooth j w)).1,
    posterior_distance prior compact conv x₀ hj _ _ (hl j w) (smooth j w)⟩

/-- The learned and exact posteriors share any given rescaled reference limit, with the
same (possibly random) reference measure for every experiment. -/
theorem common_limit {Y : Type*} [MeasurableSpace Y]
    (P Q : ∀ j, Ω j → Measure H) (N : ∀ j, Ω j → Measure Y)
    [∀ j w, IsProbabilityMeasure (P j w)] [∀ j w, IsProbabilityMeasure (Q j w)]
    [∀ j w, IsProbabilityMeasure (N j w)] (T : ℕ → H → Y) (mT : ∀ j, Measurable (T j))
    (approx : Vanishes μ (fun j w ↦ TV (Q j w) (P j w)))
    (base : Vanishes μ (fun j w ↦ TV ((P j w).map (T j)) (N j w))) :
    Vanishes μ (fun j w ↦ TV ((Q j w).map (T j)) (N j w)) := by
  intro ε hε
  apply tendsto_order.mpr
  refine ⟨fun _ hb ↦ .of_forall fun _ ↦ hb.trans_le measureReal_nonneg, fun δ hδ ↦ ?_⟩
  have h₁ := (tendsto_order.mp (approx _ (half_pos hε))).2 _ (half_pos hδ)
  have h₂ := (tendsto_order.mp (base _ (half_pos hε))).2 _ (half_pos hδ)
  filter_upwards [h₁, h₂] with j hj hk
  apply (measureReal_mono (μ := μ j) (s₂ := {w | ε/2 ≤ TV (Q j w) (P j w)} ∪
    {w | ε/2 ≤ TV ((P j w).map (T j)) (N j w)}) ?_).trans_lt
    ((measureReal_union_le _ _).trans_lt ((add_lt_add hj hk).trans_eq (add_halves δ)))
  intro w hw
  change ε ≤ TV ((Q j w).map (T j)) (N j w) at hw
  change ε/2 ≤ TV (Q j w) (P j w) ∨ ε/2 ≤ TV ((P j w).map (T j)) (N j w)
  by_contra! h
  have map := map_contraction (Q j w) (P j w) (mT j)
  have tri := tvDist_triangle ((Q j w).map (T j)) ((P j w).map (T j)) (N j w)
  unfold TV at *
  linarith [h.1, h.2]

end Limits

end Camel.PosteriorScore
