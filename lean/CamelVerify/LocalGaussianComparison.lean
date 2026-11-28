module

public import CamelVerify.GaussianDensity
public import CamelVerify.PosteriorScore

/-! Local density comparison for the rescaled Bernstein–von Mises argument. -/
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped ENNReal Topology
namespace Camel.LocalGaussianComparison
open GaussianDensity Transfer

private theorem cond_scale {H : Type*} [MeasurableSpace H] {P Q : Measure H}
    {s : Set H} {c : ℝ≥0∞} (hc : c ≠ 0) (fc : c ≠ ∞)
    (rest : P.restrict s = c • Q.restrict s) : cond P s = cond Q s := by
  have mass := congrArg (fun ν : Measure H ↦ ν univ) rest
  simp only [Measure.restrict_apply_univ, smul_apply, smul_eq_mul] at mass
  simp only [ProbabilityTheory.cond, mass, rest, smul_smul, ENNReal.mul_inv (Or.inl hc) (Or.inl fc)]
  rw [mul_right_comm, ENNReal.inv_mul_cancel hc fc, one_mul]

/-- On a localization set the likelihood is compared with the *unnormalized* Gaussian
quadratic, up to an arbitrary additive constant. The prior density can vanish outside
the set. Both normalizing constants are eliminated by conditioning. -/
theorem posterior_gaussian_bound {n : ℕ} (m : E n) {K : Matrix (Fin n) (Fin n) ℝ} (hp : K.PosDef)
    (priorDensity l : E n → ℝ) (md : Measurable priorDensity) (ml : Measurable l)
    {s : Set (E n)} (ms : MeasurableSet s) (mass : multivariateGaussian m K s ≠ 0)
    (pos : ∀ y ∈ s, 0 < priorDensity y) (c t : ℝ) (ht : 0 ≤ t)
    (bound : ∀ y ∈ s, |log (priorDensity y) + l y - logDensity m K y - c| ≤ t) :
    let prior := volume.withDensity (fun y ↦ ENNReal.ofReal (priorDensity y))
    ∀ [NeZero prior], Integrable (fun y ↦ exp (l y)) prior →
    let post := prior.tilted l
    let N := multivariateGaussian m K
    TV post N ≤ N.real sᶜ + post.real sᶜ + (exp (2*t)-1)/2 := by
  intro prior priorNZ hI post N
  let g := logDensity m K
  have mg : Measurable g := by
    change Measurable (fun y ↦ logDensity m K y)
    simp only [logDensity, Matrix.mulVec, dotProduct]
    fun_prop
  let r := s.indicator (fun y ↦ log (priorDensity y) + l y - g y - c)
  have mr : Measurable r := (((md.log.add ml).sub mg).sub_const c).indicator ms
  have br (y) : |r y| ≤ t := by
    by_cases h : y ∈ s
    · simpa [r,h,g] using bound y h
    · simpa [r,h] using ht
  have hJ : Integrable (fun y ↦ exp (r y)) N := Integrable.of_bound mr.exp.aestronglyMeasurable
    (exp t) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr (abs_le.mp (br y)).2)
  let J := ∫ y, exp (r y) ∂N
  let Z := ∫ y, exp (l y) ∂prior
  have jpos : 0 < J := integral_exp_pos hJ
  have zpos : 0 < Z := integral_exp_pos hI
  let a := exp c*J/Z
  have apos : 0 < a := by dsimp [a]; positivity
  let tilt := N.tilted r
  have : IsProbabilityMeasure post := isProbabilityMeasure_tilted hI
  have : IsProbabilityMeasure tilt := isProbabilityMeasure_tilted hJ
  have mG : Measurable (fun y ↦ ENNReal.ofReal (exp (g y))) := mg.exp.ennreal_ofReal
  have rest : post.restrict s = ENNReal.ofReal a • tilt.restrict s := by
    let F := fun y ↦ ENNReal.ofReal (priorDensity y)
    let G := fun y ↦ ENNReal.ofReal (exp (g y))
    let u := fun y ↦ ENNReal.ofReal (exp (l y)/Z)
    let v := fun y ↦ ENNReal.ofReal (exp (r y)/J)
    have mp : post = volume.withDensity (F*u) := by
      exact (withDensity_mul _ md.ennreal_ofReal (ml.exp.div_const Z).ennreal_ofReal).symm
    have mn : tilt = volume.withDensity (G*v) := by
      change N.withDensity v = _
      rw [show N = volume.withDensity G from gaussian_density m hp, ← withDensity_mul _ mG (mr.exp.div_const J).ennreal_ofReal]
    rw [mp,mn,restrict_withDensity ms,restrict_withDensity ms, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_congr_ae
    apply ae_restrict_of_forall_mem ms
    intro y hy
    change ENNReal.ofReal (priorDensity y)*ENNReal.ofReal (exp (l y)/Z) =
      ENNReal.ofReal a*(ENNReal.ofReal (exp (g y))*ENNReal.ofReal (exp (r y)/J))
    rw [← ENNReal.ofReal_mul (pos y hy).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul apos.le]
    apply congrArg ENNReal.ofReal
    rw [show r y = log (priorDensity y) + l y - g y - c from indicator_of_mem hy _]
    simp only [a, exp_sub,exp_add,exp_log (pos y hy)]
    field_simp
  have htilt : tilt s ≠ 0 := fun h ↦ mass (absolutelyContinuous_tilted hJ h)
  have hpost : post s ≠ 0 := by
    have e := congrArg (fun κ : Measure (E n) ↦ κ univ) rest
    simp only [Measure.restrict_apply_univ, smul_apply, smul_eq_mul] at e
    rw [e]; exact mul_ne_zero (ENNReal.ofReal_pos.mpr apos).ne' htilt
  apply localized_transfer N post ms mass hpost mr.aemeasurable (ae_of_all _ br)
  exact (cond_scale (ENNReal.ofReal_pos.mpr apos).ne' ENNReal.ofReal_ne_top rest).trans
    (condition_tilt N ms mass r hJ)

/-- The local Gaussian exponent is the score linear form minus half the
information quadratic, for every mean and positive-definite covariance. -/
theorem quadratic_increment {n : ℕ} (m y : E n) {K : Matrix (Fin n) (Fin n) ℝ} (hp : K.PosDef) :
    logDensity m K y - logDensity m K 0 =
      y.ofLp ⬝ᵥ (K⁻¹ *ᵥ m.ofLp) - (y.ofLp ⬝ᵥ (K⁻¹ *ᵥ y.ofLp))/2 := by
  have sym : K⁻¹ᵀ = K⁻¹ := by ext i j; exact hp.inv.isHermitian.apply i j
  have cross : m.ofLp ⬝ᵥ (K⁻¹ *ᵥ y.ofLp) = y.ofLp ⬝ᵥ (K⁻¹ *ᵥ m.ofLp) := by
    rw [dotProduct_comm, ← vecMul_transpose, sym, ← dotProduct_mulVec]
  simp only [logDensity, WithLp.ofLp_sub, zero_sub, WithLp.ofLp_neg, mulVec_neg,
    neg_dotProduct, dotProduct_neg, neg_neg, mulVec_sub, sub_dotProduct, dotProduct_sub, cross]
  ring

/-- A5 makes the rescaled log-prior variation uniformly small on every fixed
local ball. No global positivity assumption on the prior is used. -/
theorem local_prior {n : ℕ} (d : E n → ℝ) {x₀ : E n} (hc : ContinuousAt d x₀)
    (hd : 0 < d x₀) (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ y : E n, ‖y‖ ≤ R →
      let x := x₀ + (sqrt (j:ℝ))⁻¹ • y
      0 < d x ∧ |log (d x) - log (d x₀)| < ε := by
  have c := (continuousAt_log hd.ne').comp hc
  have near : ∀ᶠ x in 𝓝 x₀, 0 < d x ∧ |log (d x) - log (d x₀)| < ε := by
    filter_upwards [hc.eventually (Ioi_mem_nhds hd),
      c.eventually (Metric.ball_mem_nhds (log (d x₀)) hε)] with x hx h
    exact ⟨hx,by simpa [Metric.mem_ball, Real.dist_eq] using h⟩
  obtain ⟨δ,hδ,inside⟩ := Metric.mem_nhds_iff.mp near
  have shrinking := (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const R
  have eventuallySmall : ∀ᶠ j : ℕ in atTop, (sqrt (j:ℝ))⁻¹*R < δ :=
    (tendsto_order.mp (by simpa using shrinking : Tendsto (fun j : ℕ ↦ (sqrt (j:ℝ))⁻¹*R) atTop (𝓝 0))).2 _ hδ
  filter_upwards [eventuallySmall] with j hj
  intro y hy
  apply inside
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr (sqrt_nonneg _))) hj

/-- Normalize the physical prior and the local likelihood, and remove localization
in outer probability on triangular experiments. LAN and joint stochastic tightness
of the two tails are the only asymptotic probability inputs. -/
theorem bvm_from_lan {n : ℕ} {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (law : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (law j)]
    (d : E n → ℝ) (md : Measurable d) (x₀ : E n) (hc : ContinuousAt d x₀) (hd : 0 < d x₀)
    (l : ∀ j, Ω j → E n → ℝ) (ml : ∀ j w, Measurable (l j w)) (m : ∀ j, Ω j → E n)
    {K : Matrix (Fin n) (Fin n) ℝ} (hp : K.PosDef) :
    let dj := fun (j : ℕ) (y : E n) ↦ d (x₀ + (sqrt (j:ℝ))⁻¹ • y)
    let prior := fun j ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (dj j y))
    let P := fun j w ↦ (prior j).tilted (l j w)
    let N := fun j w ↦ multivariateGaussian (m j w) K
    (∀ᶠ j in atTop, NeZero (prior j) ∧ ∀ w, Integrable (fun y ↦ exp (l j w y)) (prior j)) →
    (∀ R > (0:ℝ), ∀ ε > (0:ℝ), Tendsto (fun j ↦ (law j).real {w | ∃ y : E n, ‖y‖ ≤ R ∧
      ε ≤ |l j w y - l j w 0 - (y.ofLp ⬝ᵥ (K⁻¹ *ᵥ (m j w).ofLp) -
        (y.ofLp ⬝ᵥ (K⁻¹ *ᵥ y.ofLp))/2)|}) atTop (𝓝 0)) →
    (∀ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ j in atTop, (law j).real {w |
      ε ≤ (N j w).real (Metric.closedBall 0 R)ᶜ + (P j w).real (Metric.closedBall 0 R)ᶜ} < δ) →
    PosteriorScore.Vanishes law (fun j w ↦ TV (P j w) (N j w)) := by
  intro dj prior P N normalizable lan tight ε hε
  apply tendsto_order.mpr
  constructor
  · intro u hu
    exact Eventually.of_forall fun _ ↦ hu.trans_le measureReal_nonneg
  · intro δ hδ
    let t := log (1+ε)/2
    have ht : 0 < t := half_pos (log_pos (by linarith))
    have exp_t : (exp (2*t)-1)/2 = ε/2 := by
      dsimp [t]; rw [show 2*(log (1+ε)/2) = log (1+ε) by ring,exp_log (by linarith)]; ring
    obtain ⟨R,hR,tail⟩ := tight (ε/2) (half_pos hε) (δ/2) (half_pos hδ)
    let S : Set (E n) := Metric.closedBall 0 R
    have vol : volume S ≠ 0 := (Metric.measure_closedBall_pos volume _ hR).ne'
    have density (j : ℕ) (w : Ω j) : volume ≪ N j w := by
      rw [show N j w = _ from gaussian_density (m j w) hp]
      apply withDensity_absolutelyContinuous' _ (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
      change AEMeasurable (fun y ↦ ENNReal.ofReal (exp (logDensity (m j w) K y))) volume
      simp only [logDensity, dotProduct, Matrix.mulVec]
      fun_prop
    let bad := fun j ↦ {w : Ω j | ∃ y : E n, ‖y‖ ≤ R ∧ t/2 ≤ |l j w y - l j w 0 -
      (y.ofLp ⬝ᵥ (K⁻¹ *ᵥ (m j w).ofLp) - (y.ofLp ⬝ᵥ (K⁻¹ *ᵥ y.ofLp))/2)|}
    have small := (tendsto_order.mp (lan R hR (t/2) (half_pos ht))).2 _ (half_pos hδ)
    filter_upwards [small,tail,normalizable,local_prior d hc hd R (t/2) (half_pos ht)] with j hj hs hi flat
    have inst := hi.1
    let outside := {w : Ω j | ε/2 ≤ (N j w).real Sᶜ + (P j w).real Sᶜ}
    have sub : {w | ε ≤ TV (P j w) (N j w)} ⊆ bad j ∪ outside := by
      intro w hw
      by_contra neg
      have hb : w ∉ bad j := fun h ↦ neg (Or.inl h)
      have hn : w ∉ outside := fun h ↦ neg (Or.inr h)
      let c := log (d x₀)+l j w 0-logDensity (m j w) K 0
      have ball (y : E n) (hy : y ∈ S) : ‖y‖ ≤ R := by simpa [S, Metric.mem_closedBall] using hy
      have pr := posterior_gaussian_bound (m j w) hp (dj j) (l j w) (md.comp (by fun_prop))
        (ml j w) Metric.isClosed_closedBall.measurableSet (fun h ↦ vol (density j w h))
        (fun y hy ↦ (flat y (ball y hy)).1) c t ht.le (fun y hy ↦ ?_) (hi.2 w)
      · change TV (P j w) (N j w) ≤ (N j w).real Sᶜ + (P j w).real Sᶜ + (exp (2*t)-1)/2 at pr
        rw [exp_t] at pr
        change ε ≤ TV (P j w) (N j w) at hw
        change ¬ ε/2 ≤ (N j w).real Sᶜ + (P j w).real Sᶜ at hn
        linarith
      · have hr := lt_of_not_ge (fun h ↦ hb ⟨y, ball y hy, h⟩)
        have hp' := (flat y (ball y hy)).2
        have plus := quadratic_increment (m j w) y hp
        dsimp [dj,c]
        exact abs_le.mpr ⟨by linarith [(abs_lt.mp hr).1,(abs_lt.mp hp').1],
          by linarith [(abs_lt.mp hr).2,(abs_lt.mp hp').2]⟩
    have h := (measureReal_mono (μ := law j) sub).trans (measureReal_union_le ..)
    change (law j).real (bad j) < δ/2 at hj
    change (law j).real outside < δ/2 at hs
    linarith

/-- Push the actual physical posterior to local coordinates. The positive constant
Jacobian cancels in the normalized posterior, even for densities vanishing off Θ. -/
theorem rescale_posterior {n : ℕ} (d l : E n → ℝ) (md : Measurable d)
    (x₀ : E n) {s : ℝ} (hs : 0 < s) :
    let prior := volume.withDensity (fun x ↦ ENNReal.ofReal (d x))
    let back := fun y : E n ↦ x₀ + s⁻¹ • y
    (prior.tilted l).map (fun x ↦ s • (x-x₀)) =
      (volume.withDensity (fun y ↦ ENNReal.ofReal (d (back y)))).tilted (fun y ↦ l (back y)) := by
  intro prior back
  let e : E n ≃ᵐ E n := {
    toFun := fun x ↦ s • (x-x₀)
    invFun := back
    left_inv := fun x ↦ by dsimp [back]; rw [smul_smul, inv_mul_cancel₀ hs.ne',one_smul]; abel
    right_inv := fun y ↦ by dsimp [back]; rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    measurable_toFun := show Measurable (fun x : E n ↦ s • (x-x₀)) by fun_prop
    measurable_invFun := by dsimp [back]; fun_prop }
  let a := |(s^Module.finrank ℝ (E n))⁻¹|
  have ha : 0 < a := by dsimp [a]; positivity
  have vol : (volume : Measure (E n)).map e = ENNReal.ofReal a • volume := by
    change volume.map ((fun x : E n ↦ s • x) ∘ (fun x : E n ↦ x + (-x₀))) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), map_add_right_eq_self, Measure.map_addHaar_smul volume hs.ne']
  let base := volume.withDensity (fun y ↦ ENNReal.ofReal (d (e.symm y)))
  have mp : prior.map e = ENNReal.ofReal a • base := by
    have eqn : prior.map e = (volume.map e).withDensity (fun y ↦ ENNReal.ofReal (d (e.symm y))) := by
      ext t mt
      rw [Measure.map_apply e.measurable mt, withDensity_apply _ mt, setLIntegral_map (f := fun y ↦ ENNReal.ofReal (d (e.symm y))) mt
        ((md.comp e.symm.measurable).ennreal_ofReal) e.measurable]
      simp [prior, withDensity_apply _ (e.measurable mt)]
    rw [eqn, vol, withDensity_smul_measure]
  change (prior.tilted l).map e = base.tilted (fun y ↦ l (e.symm y))
  have update : (prior.tilted l).map e = (prior.map e).tilted (fun y ↦ l (e.symm y)) := by
    ext t mt
    rw [Measure.map_apply e.measurable mt, tilted_apply_eq_ofReal_integral' _ (e.measurable mt),
      tilted_apply_eq_ofReal_integral' _ mt, setIntegral_map_equiv, integral_map_equiv]
    simp
  rw [update,mp]
  ext t mt
  rw [tilted_apply_eq_ofReal_integral' _ mt,tilted_apply_eq_ofReal_integral' _ mt,
    integral_div, integral_div,Measure.restrict_smul,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha.le]
  congr 1
  simp only [smul_eq_mul]
  exact mul_div_mul_left _ _ ha.ne'

end Camel.LocalGaussianComparison
