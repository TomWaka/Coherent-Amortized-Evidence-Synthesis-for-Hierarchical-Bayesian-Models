module

public import CamelVerify.PosteriorScore
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Exact-posterior localization using local prior mass, curvature and remote separation. -/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Camel.PosteriorLocalization

variable {H : Type*} [MeasurableSpace H]

/-- Local quadratic curvature and remote separation on a bounded parameter set give one
quadratic upper bound in the rescaled radius. The resulting curvature is uniform in J. -/
theorem global_quadratic {J A κ c D : ℝ} (hA : 0 ≤ A) (hκ : 0 < κ)
    (hc : 0 < c) (hD : 0 < D) :
    0 < min κ (c / D^2) ∧ ∀ (t l : ℝ), 0 ≤ t → t^2 ≤ J * D^2 →
      (l ≤ A*t - κ*t^2 ∨ l ≤ -c*J) → l ≤ A*t - min κ (c / D^2)*t^2 := by
  have hd : 0 < D^2 := by positivity
  refine ⟨lt_min hκ (div_pos hc hd), fun t l ht ht' h ↦ ?_⟩
  obtain hu | hu := h
  · exact hu.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg t)) _)
  · have h₁ := mul_le_mul_of_nonneg_right (min_le_right κ (c / D^2)) (sq_nonneg t)
    have h₂ := mul_le_mul_of_nonneg_left ht' (div_nonneg hc.le hd.le)
    have eqn : (c / D^2) * (J * D^2) = c*J := by field_simp
    linarith [mul_nonneg hA ht]

private noncomputable def shellWeight (d : ℕ) (k : ℕ) := ((k : ℝ) + 1)^d * exp (-1)^k

private theorem summable_shell (d : ℕ) {r : ℝ} (pos : 0 < r) (lt : r < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1)^d * r^n) := by
  have hn : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos pos] using lt
  have hbase := summable_pow_mul_geometric_of_norm_lt_one d hn
  have h := ((summable_nat_add_iff 1).2 hbase).mul_right r⁻¹
  simpa [pow_succ, mul_assoc, pos.ne'] using h

private theorem exp_neg_integrable (prior : Measure H) [IsProbabilityMeasure prior]
    (t : H → ℝ) (mt : Measurable t) (ht : ∀ x, 0 ≤ t x) :
    Integrable (fun x ↦ exp (-t x)) prior :=
  Integrable.of_bound mt.neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    simpa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using
      exp_le_one_iff.mpr (neg_nonpos.mpr (ht x)))

/-- Counts integer shells by the prior mass of balls. The factor v can shrink with J. -/
theorem laplace_from_balls (prior : Measure H) [IsProbabilityMeasure prior] (t : H → ℝ)
    (mt : Measurable t) (ht : ∀ x, 0 ≤ t x) (d : ℕ) (C v : ℝ)
    (ball : ∀ k : ℕ, prior.real {x | t x ≤ (k : ℝ) + 1} ≤ C * v * ((k : ℝ) + 1)^d) :
    ∫ x, exp (-t x) ∂prior ≤ (C * v) * ∑' k : ℕ, (((k : ℝ) + 1)^d * exp (-1)^k) := by
  let S := fun k : ℕ ↦ {x | ⌊t x⌋₊ = k}
  have ms (k : ℕ) : MeasurableSet (S k) := measurableSet_eq_fun mt.nat_floor measurable_const
  have hd : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦ disjoint_left.mpr
    fun _ hi hj ↦ hij (hi.symm.trans hj)
  have union : ⋃ k, S k = univ := eq_univ_of_forall (fun x ↦ mem_iUnion.mpr ⟨⌊t x⌋₊, rfl⟩)
  have hi : Integrable (fun x ↦ exp (-t x)) prior :=
    exp_neg_integrable prior t mt ht
  have hs := hasSum_integral_iUnion ms hd hi.integrableOn
  rw [union, setIntegral_univ] at hs
  calc _ = ∑' k, ∫ x in S k, exp (-t x) ∂prior := hs.tsum_eq.symm
       _ ≤ ∑' k, (C*v) * shellWeight d k := by
         apply hs.summable.tsum_le_tsum _ ((summable_shell d (exp_pos (-1))
           (exp_lt_one_iff.mpr (by norm_num))).mul_left _)
         intro k
         have subset : S k ⊆ {x | t x ≤ (k : ℝ)+1} := fun x hx ↦
           (show ⌊t x⌋₊ = k from hx) ▸ (Nat.lt_floor_add_one (t x)).le
         calc _ ≤ ∫ _ in S k, exp (-1)^k ∂prior := by
                 apply integral_mono_ae hi.integrableOn (integrable_const _)
                 filter_upwards [ae_restrict_mem (ms k)] with x hx
                 have hk : (k : ℝ) ≤ t x := (show ⌊t x⌋₊ = k from hx) ▸ Nat.floor_le (ht x)
                 rw [← exp_natCast_mul]
                 exact exp_le_exp.mpr (by linarith)
              _ = prior.real (S k) * exp (-1)^k := setIntegral_const _
              _ ≤ (C*v*((k:ℝ)+1)^d) * exp (-1)^k :=
                mul_le_mul_of_nonneg_right ((measureReal_mono subset).trans (ball k))
                  (by positivity)
              _ = _ := by ring
       _ = _ := tsum_mul_left

/-- Lower likelihood on the unit ball and global quadratic decay bound the exponential
moment of the rescaled radius, even when the prior has an unbounded density far from the truth. -/
theorem posterior_moment_from_balls (d : ℕ) (A B κ C c : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ (prior : Measure H) [IsProbabilityMeasure prior] (v : ℝ), 0 < v →
      ∀ (t l : H → ℝ), Measurable t → Measurable l → (∀ x, 0 ≤ t x) →
      (∀ k : ℕ, prior.real {x | t x ≤ (k : ℝ)+1} ≤ C*v*((k:ℝ)+1)^d) →
      c*v ≤ prior.real {x | t x ≤ 1} →
      (∀ x, t x ≤ 1 → -B ≤ l x) → (∀ x, l x ≤ A*t x - κ*(t x)^2) →
      ∫ x, exp (t x) ∂(prior.tilted l) ≤ M := by
  let K := exp ((A+2)^2 / (4*κ))
  let S := ∑' k, shellWeight d k
  have hK : 0 < K := exp_pos _
  let M := (K*C*S) / (exp (-B)*c)
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro prior _ v hv t l mt ml ht balls lower hl hu
  have point (x : H) : exp (l x + t x) ≤ K * exp (-t x) := by
    dsimp [K]; rw [← exp_add, exp_le_exp]
    have h : l x + 2*t x ≤ (A+2)^2/(4*κ) := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [sq_nonneg (A+2-2*κ*t x), mul_le_mul_of_nonneg_right (hu x) hκ.le]
    linarith
  have ei : Integrable (fun x ↦ exp (-t x)) prior :=
    exp_neg_integrable prior t mt ht
  have li : Integrable (fun x ↦ exp (l x)) prior :=
    (ei.const_mul K).mono' ml.exp.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
                            exact (exp_le_exp.mpr (le_add_of_nonneg_right (ht x))).trans (point x))
  let E := {x | t x ≤ 1}
  have mE : MeasurableSet E := measurableSet_le mt measurable_const
  have denom : (exp (-B)*c)*v ≤ ∫ x, exp (l x) ∂prior := calc
    _ ≤ prior.real E * exp (-B) := by nlinarith [mul_le_mul_of_nonneg_right lower (exp_pos (-B)).le]
    _ = ∫ _ in E, exp (-B) ∂prior := (setIntegral_const _).symm
    _ ≤ ∫ x in E, exp (l x) ∂prior := by
      apply integral_mono_ae (integrable_const _) li.integrableOn
      filter_upwards [ae_restrict_mem mE] with x hx using exp_le_exp.mpr (hl x hx)
    _ ≤ _ := setIntegral_le_integral li (ae_of_all _ fun _ ↦ (exp_pos _).le)
  have numer : ∫ x, exp ((l + t) x) ∂prior ≤ K*C*S*v := calc
    _ ≤ ∫ x, K * exp (-t x) ∂prior :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (exp_pos _).le) (ei.const_mul K)
        (ae_of_all _ point)
    _ = K * ∫ x, exp (-t x) ∂prior := integral_const_mul ..
    _ ≤ K * ((C*v)*S) :=
      mul_le_mul_of_nonneg_left (laplace_from_balls prior t mt ht d C v balls) hK.le
    _ = _ := by ring
  rw [integral_exp_tilted]
  apply le_trans _ (le_max_right 1 M)
  have hp : 0 < exp (-B)*c := mul_pos (exp_pos _) hc
  have hm : 0 ≤ M := div_nonneg (mul_nonneg (mul_nonneg hK.le hC)
    (tsum_nonneg fun k ↦ by dsimp [shellWeight]; positivity)) hp.le
  apply (div_le_iff₀ ((mul_pos hp hv).trans_le denom)).mpr
  apply numer.trans
  calc _ = M * ((exp (-B)*c)*v) := by dsimp [M]; rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
       _ ≤ _ := mul_le_mul_of_nonneg_left denom hm


/-- Exact log-likelihood inequalities on the rescaled parameter space. -/
def LikelihoodBounds (t l : H → ℝ) (A B κ : ℝ) : Prop :=
  (∀ x, t x ≤ 1 → -B ≤ l x) ∧ ∀ x, l x ≤ A*t x - κ*(t x)^2

/-- Local power-law bounds for the prior give the shell bound at every radius.
Outside that neighborhood the proof uses only the total prior mass. -/
theorem scaled_prior_balls (prior : Measure H) [IsProbabilityMeasure prior] (u : H → ℝ) (d : ℕ)
    {δ c C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (mass : ∀ r : ℝ, 0 < r → r ≤ δ →
      c*r^d ≤ prior.real {x | u x ≤ r} ∧ prior.real {x | u x ≤ r} ≤ C*r^d) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ s : ℝ, 0 < s → s⁻¹ ≤ δ →
      let v := (s⁻¹)^d
      c*v ≤ prior.real {x | s*u x ≤ 1} ∧
      ∀ k : ℕ, prior.real {x | s*u x ≤ (k : ℝ)+1} ≤ U*v*((k:ℝ)+1)^d := by
  let U := max C (δ^d)⁻¹
  have hd : 0 < δ^d := pow_pos hδ _
  refine ⟨U, hC.trans (le_max_left ..), fun s hs hlocal ↦ ?_⟩
  intro v
  have eqset (r : ℝ) : {x | s*u x ≤ r} = {x | u x ≤ r / s} := by
    ext x
    change s*u x ≤ r ↔ u x ≤ r/s
    rw [le_div_iff₀ hs, mul_comm s]
  rw [eqset, one_div]
  refine ⟨(mass _ (inv_pos.mpr hs) hlocal).1, fun k ↦ ?_⟩
  rw [eqset]
  let r := ((k : ℝ)+1)/s
  have hr : 0 < r := div_pos (by positivity) hs
  have upper : prior.real {x | u x ≤ r} ≤ U*r^d := by
    by_cases h : r ≤ δ
    · exact (mass r hr h).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hr.le _))
    · have p := pow_le_pow_left₀ hδ.le (le_of_not_ge h) d
      calc _ ≤ 1 := (measureReal_mono (μ := prior) (subset_univ _)).trans_eq probReal_univ
           _ = (δ^d)⁻¹ * δ^d := (inv_mul_cancel₀ hd.ne').symm
           _ ≤ (δ^d)⁻¹ * r^d := mul_le_mul_of_nonneg_left p (inv_nonneg.mpr hd.le)
           _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hr.le _)
  exact upper.trans_eq (by dsimp [r, v]; rw [div_eq_mul_inv, mul_pow]; ring)

/-- Lift the deterministic moment estimate to triangular experiments. The bad event is
defined by bounds on the exact likelihood itself, independently of the learned posterior. -/
theorem moment_tight {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (prior : Measure H) [IsProbabilityMeasure prior] (x₀ : H) (d : ℕ)
    (t : ℕ → H → ℝ) (mt : ∀ j, Measurable (t j)) (ht : ∀ j x, 0 ≤ t j x)
    (l : ∀ j, Ω j → H → ℝ) (ml : ∀ j w, Measurable (l j w))
    (geometry : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ j in atTop, ∃ v : ℝ, 0 < v ∧
      c * v ≤ prior.real {x | t j x ≤ 1} ∧
      ∀ k : ℕ, prior.real {x | t j x ≤ (k : ℝ)+1} ≤ C*v*((k:ℝ)+1)^d)
    (likelihood : ∀ δ : ℝ, 0 < δ → ∃ A B κ : ℝ, 0 < κ ∧ ∀ᶠ j in atTop, (μ j).real
      {w | ¬ LikelihoodBounds (t j) (fun x ↦ l j w x - l j w x₀) A B κ} < δ) :
    PosteriorScore.TightAbove μ (fun j w ↦ ∫ x, exp (t j x) ∂(prior.tilted (l j w))) := by
  obtain ⟨c, C, hc, hC, geom⟩ := geometry
  intro δ hδ
  obtain ⟨A, B, κ, hκ, prob⟩ := likelihood δ hδ
  obtain ⟨M, hM, hbound⟩ := posterior_moment_from_balls (H := H) d A B κ C c hκ hC hc
  refine ⟨M, hM, ?_⟩
  filter_upwards [geom, prob] with j hgeom hprob
  obtain ⟨v, hv, lower, upper⟩ := hgeom
  apply lt_of_le_of_lt (measureReal_mono (μ := μ j) (s₂ := {w | ¬ LikelihoodBounds (t j)
    (fun x ↦ l j w x - l j w x₀) A B κ}) ?_) hprob
  intro w hw hgood
  have b := hbound prior v hv (t j) (fun x ↦ l j w x - l j w x₀) (mt j)
    ((ml j w).sub_const _) (ht j) upper lower hgood.1 hgood.2
  have shift := Camel.shift_update prior (l j w) (-(l j w x₀))
  simp only [sub_eq_add_neg] at b
  rw [shift] at b
  exact (not_lt_of_ge b) hw


/-- A density positive and continuous at the truth gives the two local prior-mass constants.
The ambient density may be taken to be zero outside the physical parameter set. -/
theorem prior_mass_of_density {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Θ : Set V}
    (vol : Measure V) [vol.IsAddHaarMeasure] (prior : Measure Θ) (x₀ : Θ) (f : V → ℝ)
    (mf : Measurable f) (pos : 0 < f x₀) (cont : ContinuousAt f x₀.val)
    (density : prior.map (Subtype.val : Θ → V) = vol.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      c * r ^ Module.finrank ℝ V ≤ prior.real {x | ‖x.val - x₀.val‖ ≤ r} ∧
        prior.real {x | ‖x.val - x₀.val‖ ≤ r} ≤ C * r ^ Module.finrank ℝ V := by
  let a := f x₀ / 2
  let b := f x₀ + 1
  have ha : 0 < a := half_pos pos
  have hb : 0 < b := by dsimp [b]; linarith
  have low : ∀ᶠ x in 𝓝 x₀.val, a < f x := continuousAt_const.eventually_lt cont (half_lt_self pos)
  have high : ∀ᶠ x in 𝓝 x₀.val, f x < b :=
    cont.eventually_lt continuousAt_const (by dsimp [b]; linarith)
  obtain ⟨δ, hδ, good⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (low.and high)
  let v := vol.real (Metric.ball (0 : V) 1)
  have hv : 0 < v := ENNReal.toReal_pos (Metric.measure_ball_pos vol _ zero_lt_one).ne'
    (ne_top_of_le_ne_top (isCompact_closedBall (0 : V) 1).measure_ne_top
      (measure_mono Metric.ball_subset_closedBall))
  refine ⟨δ, a*v, b*v, hδ, mul_pos ha hv, (mul_pos hb hv).le, fun r hr hr' ↦ ?_⟩
  let s := Metric.closedBall x₀.val r
  have ms : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have hs : vol s ≠ ⊤ := (isCompact_closedBall x₀.val r).measure_ne_top
  have bounds (x) (hx : x ∈ s) : a ≤ f x ∧ f x ≤ b := by
    have h := good (Metric.closedBall_subset_closedBall hr' hx)
    exact ⟨h.1.le, h.2.le⟩
  have hi : IntegrableOn f s vol := by
    apply Measure.integrableOn_of_bounded hs mf.aestronglyMeasurable (M := b)
    filter_upwards [ae_restrict_mem ms] with x hx
    simpa [Real.norm_eq_abs, abs_of_pos (ha.trans_le (bounds x hx).1)] using (bounds x hx).2
  have formula : prior.real {x | ‖x.val - x₀.val‖ ≤ r} = ∫ x in s, f x ∂vol := by
    have eqset : {x : Θ | ‖x.val - x₀.val‖ ≤ r} = Subtype.val ⁻¹' s := by
      ext x
      change ‖x.val - x₀.val‖ ≤ r ↔ dist x.val x₀.val ≤ r
      rw [dist_eq_norm]
    rw [eqset]
    rw [measureReal_def, ← Measure.map_apply measurable_subtypeVal ms, density,
      withDensity_apply _ ms, integral_eq_lintegral_of_nonneg_ae _ hi.aestronglyMeasurable]
    filter_upwards [ae_restrict_mem ms] with x hx using ha.le.trans (bounds x hx).1
  rw [formula]
  have lo := setIntegral_mono_on (integrableOn_const (C := a) hs) hi ms (fun x hx ↦ (bounds x hx).1)
  have up := setIntegral_mono_on hi (integrableOn_const (C := b) hs) ms (fun x hx ↦ (bounds x hx).2)
  have volume := Measure.addHaar_real_closedBall vol x₀.val hr.le
  change vol.real s = r ^ Module.finrank ℝ V * v at volume
  rw [setIntegral_const, smul_eq_mul, volume] at lo up
  exact ⟨(by linarith : a*v*r ^ Module.finrank ℝ V ≤ _), (by linarith)⟩

end Camel.PosteriorLocalization
