module

public import CamelVerify.SpecifiedLearner
public import CamelVerify.PosteriorLocalization

/-! Posterior equivalence and transfer of an exact rescaled limit for the oracle-centered fit. -/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped Topology

namespace Camel.EndToEnd

open Rates CenteredScore SpectralTail SpecifiedLearner PosteriorScore PosteriorLocalization Transfer

variable {D V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {d : ℕ}

noncomputable def exactLog {J : ℕ} (ell : D → V → ℝ) (z : Fin J → D) (x : V) :=
  ∑ i, ell (z i) x

noncomputable def learnedLog {C J m : ℕ} (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ)
    (fit oracle : D → Coeff d m) (z : Draw D C J) (x : V) :=
  ∑ i, Dictionary.evaluate (Dictionary.index d m) L b x
    (fit (z.2 i) - batchMean (fun w ↦ fit w - oracle w) z.1)

omit [CompleteSpace V] in
private theorem exact_smooth {J : ℕ} {ell : D → V → ℝ} (z : Fin J → D) {x : V}
    (h : ∀ w, ContDiffAt ℝ 1 (ell w) x) : ContDiffAt ℝ 1 (exactLog ell z) x :=
  ContDiffAt.sum fun j _ ↦ h (z j)

omit [CompleteSpace V] in
private theorem learned_smooth {C J m : ℕ} (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ)
    (fit oracle : D → Coeff d m) (z : Draw D C J) : ContDiff ℝ 1 (learnedLog L b fit oracle z) :=
  ContDiff.sum fun _ _ ↦ Dictionary.evaluate_contDiff _ _ _ _

/-- The score in the learning theorem is exactly the score governing the two posterior updates. -/
theorem score_eq_residual {C J m : ℕ} (Θ : Set V) (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ)
    (fit oracle : D → Coeff d m) (ell : D → V → ℝ) (z : Draw D C J) :
    gradientScore Θ (Dictionary.evaluate (Dictionary.index d m) L b) fit oracle ell z =
      scaledScore Θ J (learnedLog L b fit oracle z - exactLog ell z.2) := by
  simp only [gradientScore, scaledScore, learnedLog, exactLog, Pi.sub_def, Finset.sum_sub_distrib]

variable [MeasurableSpace D] [MeasurableSpace V] [BorelSpace V]

/-- Conditional composition for the actual posterior of the fitted polynomial. The quantitative
learning, one-group spectral and exact-likelihood inputs are exposed in the statement. -/
theorem posterior_from_expansion [FiniteDimensional ℝ V] (dim : Module.finrank ℝ V = d)
    {T : ℕ → Type*} [∀ j, MeasurableSpace (T j)]
    (train : ∀ j, Measure (T j)) [∀ j, IsProbabilityMeasure (train j)]
    (P : Measure D) [IsProbabilityMeasure P] {Θ : Set V} (compact : IsCompact Θ)
    (conv : Convex ℝ Θ) (inter : (interior Θ).Nonempty)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (box : ∀ x ∈ Θ, ∀ i, |L i x + b i| ≤ 1)
    {c ρ : ℝ} (hρ : 1 < ρ) (hc : 1 / (2 * log ρ) < c)
    (fit : ∀ j, T j × D → Coeff d (degree c j)) (mfit : ∀ j, Measurable (fit j))
    (G : ℕ → ℝ) (clip : ∀ j w, ‖fit j w‖ ≤ G j)
    (a : D → (Fin d → ℕ) → ℝ) (ma : ∀ k, Measurable (fun w ↦ a w k))
    (ell : D → V → ℝ) (smooth : ∀ w x, x ∈ Θ → ContDiffAt ℝ 1 (ell w) x)
    (H : D → ℝ) (pos : ∀ w, 0 ≤ H w) (mH : Measurable H) (hH : MemLp H 2 P)
    (decay : ∀ w k, |a w k| ≤ H w * (ρ⁻¹) ^ (∑ i, k i))
    (values : ∀ w x, x ∈ Θ → Tendsto (fun m ↦ polynomial m (a w) L b x) atTop (𝓝 (ell w x)))
    (ℓ β p U : ℝ) (hβ : 2 * (((d : ℝ) / 2 + 2) + 2) < β)
    (learn : ∀ᶠ j in atTop, (train j).real
      {t | U * oracleRemainder ((d : ℝ) / 2 + 2) ℓ β p j <
        ∫ w, ‖fit j (t, w) - coefficients d (degree c j) (a w)‖ ^ 2 ∂P} ≤ (j : ℝ)⁻¹)
    (prior : Measure Θ) [IsProbabilityMeasure prior] (x₀ : Θ)
    (vol : Measure V) [vol.IsAddHaarMeasure] (dens : V → ℝ) (mdens : Measurable dens)
    (pdens : 0 < dens x₀) (cdens : ContinuousAt dens x₀.val)
    (priorLaw : prior.map Subtype.val = vol.withDensity (fun x ↦ ENNReal.ofReal (dens x))) :
    let Ω := fun j ↦ T j × Draw D (auxCount j) j
    let μ := fun j ↦ (train j).prod (drawLaw P (auxCount j) j)
    let exact := fun j (w : Ω j) ↦ exactLog ell w.2.2
    let fitted := fun j (w : Ω j) ↦ learnedLog L b (fun z ↦ fit j (w.1, z))
      (fun z ↦ coefficients d (degree c j) (a z)) w.2
    let rescale := fun (j : ℕ) (x : Θ) ↦ √(j : ℝ) • (x.val - x₀.val)
    (∀ δ : ℝ, 0 < δ → ∃ A B κ : ℝ, 0 < κ ∧ ∀ᶠ j in atTop, (μ j).real
      {w | ¬ LikelihoodBounds (fun x : Θ ↦ √(j : ℝ) * ‖x.val - x₀.val‖)
        (fun x : Θ ↦ exact j w x - exact j w x₀) A B κ} < δ) →
    Vanishes μ (fun j w ↦ TV (posterior prior (fitted j w)) (posterior prior (exact j w))) ∧
      ∀ (N : ∀ j, Ω j → Measure V) [∀ j w, IsProbabilityMeasure (N j w)],
        Vanishes μ (fun j w ↦ TV ((posterior prior (exact j w)).map (rescale j)) (N j w)) →
        Vanishes μ (fun j w ↦ TV ((posterior prior (fitted j w)).map (rescale j)) (N j w)) := by
  intro Ω μ exact fitted rescale likelihood
  let R := fun j (w : Ω j) ↦ fitted j w - exact j w
  have ce (j) (w : Ω j) (x) (hx : x ∈ Θ) : ContDiffAt ℝ 1 (exact j w) x :=
    exact_smooth _ (fun z ↦ smooth z x hx)
  have cf (j) (w : Ω j) : ContDiff ℝ 1 (fitted j w) := learned_smooth ..
  have score := score_from_expansion train P compact.isClosed conv inter L b box hρ hc
    fit mfit G clip a ma ell smooth H pos mH hH decay values ℓ β p U hβ learn
  simp_rw [score_eq_residual] at score
  have moment : TightAbove μ (fun j (w : Ω j) ↦ ∫ x : Θ, exp (√(j : ℝ) * ‖x.val - x₀.val‖)
      ∂(posterior prior (exact j w))) := by
    apply moment_tight μ prior x₀ d _ (fun j ↦ by fun_prop) (fun j x ↦ by positivity)
      (fun j (w : Ω j) (x : Θ) ↦ exact j w x)
      (fun j w ↦ (show ContinuousOn (exact j w) Θ from fun x hx ↦
        (ce j w x hx).continuousAt.continuousWithinAt).domRestrict.measurable) _ likelihood
    have mass := prior_mass_of_density vol prior x₀ dens mdens pdens cdens priorLaw
    rw [dim] at mass
    obtain ⟨δ, cm, cp, hδ, hm, hp, localmass⟩ := mass
    obtain ⟨C, hC, balls⟩ := scaled_prior_balls prior (fun x : Θ ↦ ‖x.val - x₀.val‖)
      d hδ hp localmass
    refine ⟨cm, C, hm, hC, ?_⟩
    have lim := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [(tendsto_order.mp (tendsto_inv_atTop_zero.comp lim)).2 δ hδ,
      eventually_gt_atTop (0 : ℕ)] with j hj hpos
    have hs : 0 < √(j : ℝ) := sqrt_pos.mpr (by exact_mod_cast hpos)
    exact ⟨_, pow_pos (inv_pos.mpr hs) _, balls _ hs hj.le⟩
  have exactCont (j) (w : Ω j) : ContinuousOn (exact j w) Θ :=
    fun x hx ↦ (ce j w x hx).continuousAt.continuousWithinAt
  have eqn (j) (w : Ω j) : exact j w + R j w = fitted j w := by dsimp [R]; abel
  have approx := posterior_limit μ prior compact conv x₀ exact R exactCont
    (fun j w x hx ↦ (cf j w).contDiffAt.sub (ce j w x hx)) score moment
  simp_rw [eqn] at approx
  refine ⟨approx, ?_⟩
  intro N _ base
  let (j) (w : Ω j) : IsProbabilityMeasure (posterior prior (exact j w)) :=
    probability_posterior prior compact (exactCont j w)
  let (j) (w : Ω j) : IsProbabilityMeasure (posterior prior (fitted j w)) :=
    probability_posterior prior compact (cf j w).continuous.continuousOn
  exact common_limit μ _ _ N rescale (fun j ↦ by dsimp [rescale]; fun_prop) approx base

end Camel.EndToEnd
