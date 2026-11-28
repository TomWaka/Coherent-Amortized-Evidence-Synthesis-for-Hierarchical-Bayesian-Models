module

public import CamelVerify.CenteredScore
public import CamelVerify.Dictionary

/-! From the manuscript's uncentered RMS risk and derivative bounds to its accumulated score. -/

@[expose] public section

open MeasureTheory Real Filter
open scoped Topology

namespace Camel.TrainingRate

open CenteredScore Rates

variable {D V : Type*} [MeasurableSpace D] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V]

/-- End of part (ii) on the triangular product laws. The training rate is a high-probability
statement about the uncentered fit on fresh target data. Both the number of fitted
coefficients and the law and type of the training sample may change with j. -/
theorem gradientScore_from_rms {T : ℕ → Type*} [∀ j, MeasurableSpace (T j)]
    (train : ∀ j, Measure (T j)) [∀ j, IsProbabilityMeasure (train j)]
    (P : Measure D) [IsProbabilityMeasure P] (Θ : Set V) (hΘ : Θ.Nonempty)
    (K : ℕ → ℕ) (eval : ∀ j, V → EuclideanSpace ℝ (Fin (K j)) →L[ℝ] ℝ)
    (fit : ∀ j, T j × D → EuclideanSpace ℝ (Fin (K j)))
    (oracle : ∀ j, D → EuclideanSpace ℝ (Fin (K j))) (constant : ℕ → D → ℝ)
    (ell : D → V → ℝ)
    (mfit : ∀ j, Measurable (fit j)) (moracle : ∀ j, Measurable (oracle j))
    (G : ℕ → ℝ) (clip : ∀ j w, ‖fit j w‖ ≤ G j)
    (H : D → ℝ) (mH : Measurable H) (hH : MemLp H 2 P)
    (horacle : ∀ j d, ‖oracle j d‖ ≤ H d)
    (de : ∀ j θ, θ ∈ Θ → DifferentiableAt ℝ (eval j) θ)
    (dl : ∀ d θ, θ ∈ Θ → DifferentiableAt ℝ (ell d) θ)
    {a c ρ A B : ℝ} (hρ : 1 < ρ) (hc : 1 / (2 * log ρ) < c) (hA : 0 ≤ A)
    (dict : ∀ᶠ j in atTop, ∀ θ ∈ Θ, ‖(fderiv ℝ (eval j) θ).flip‖ ≤ A * (log j) ^ a)
    (tail : ∀ᶠ j in atTop, ∀ d θ, θ ∈ Θ →
      ‖fderiv ℝ (fun η ↦ eval j η (oracle j d) + constant j d - ell d η) θ‖ ≤
        (B * (((degree c j : ℝ) + 1) ^ 2 * (ρ ^ (degree c j))⁻¹)) * H d)
    (risk : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop,
      (train j).real {t | M * riskRate a j < √(∫ d, ‖fit j (t,d) - oracle j d‖^2 ∂P)} < δ) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j ↦ ((train j).prod (drawLaw P (auxCount j) j)).real
      {w | ε ≤ gradientScore Θ (eval j) (fun d ↦ fit j (w.1,d)) (oracle j) ell w.2})
      atTop (𝓝 0) := by
  let _ : Nonempty Θ := hΘ.to_subtype
  intro ε hε
  apply tendsto_order.mpr
  refine ⟨fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg, ?_⟩
  intro δ hδ
  obtain ⟨M, hM, hRisk⟩ := risk (δ/2) (half_pos hδ)
  let Dsize (j : ℕ) := (log j)^a * (1 + √(j:ℝ)/√(auxCount j:ℝ)) * riskRate a j
  let trunc (j : ℕ) := √(j:ℝ) * ((degree c j : ℝ)+1)^2 * (ρ^(degree c j))⁻¹
  have hD : Tendsto Dsize atTop (𝓝 0) := sampling_limit a
  have hS : Tendsto trunc atTop (𝓝 0) := degree_tail_limit hρ hc
  have hlim : Tendsto (fun j ↦ ((A*M)*Dsize j + (B*∫ d, H d ∂P)*trunc j)/ε) atTop (𝓝 0) := by
    simpa using ((hD.const_mul (A*M)).add (hS.const_mul (B*∫ d, H d ∂P))).div_const ε
  filter_upwards [dict, tail, hRisk, auxCount_eventually_pos, eventually_gt_atTop (0 : ℕ),
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)) |>.eventually_gt_atTop 0,
    (tendsto_order.mp hlim).2 _ (half_pos hδ)] with j hd hu hr hC hj hx hsmall
  let X (w : T j × D) := fit j w - oracle j w.2
  let L (θ : Θ) := (fderiv ℝ (eval j) θ.val).flip
  let U (d : D) (θ : Θ) := fderiv ℝ (fun η ↦ eval j η (oracle j d) + constant j d - ell d η) θ.val
  let k := B * (((degree c j : ℝ)+1)^2 * (ρ^(degree c j))⁻¹)
  have hX (t : T j) : MemLp (fun d ↦ X (t,d)) 2 P :=
    clipped_error_memLp P _ _ ((mfit j).comp measurable_prodMk_left).aestronglyMeasurable
      (moracle j).aestronglyMeasurable (fun d ↦ clip j (t,d)) hH (horacle j)
  have hX' : Measurable X := (mfit j).sub ((moracle j).comp measurable_snd)
  have ha : 0 ≤ A * (log j)^a := mul_nonneg hA (rpow_nonneg (le_of_lt hx) _)
  have hjt := joint_tail (train j) P hC hj _ ha L (fun θ ↦ hd θ θ.property)
    X hX' hX U (fun d ↦ k*H d) (measurable_const.mul mH)
    ((hH.integrable (by norm_num)).const_mul k) (fun d θ ↦ hu d θ θ.property)
    (r := M * riskRate a j) (mul_nonneg hM (rpow_nonneg (le_of_lt hx) _)) hε
  have heq (w : T j × Draw D (auxCount j) j) :
      gradientScore Θ (eval j) (fun d ↦ fit j (w.1,d)) (oracle j) ell w.2 =
        score L (fun d ↦ X (w.1,d)) U w.2 :=
    gradientScore_eq Θ _ _ _ _ (constant j) (de j) dl _
  simp_rw [heq]
  have hcalc : (A * (log j)^a * (1 + √(j:ℝ)/√(auxCount j:ℝ)) * (M*riskRate a j) +
      √(j:ℝ) * (∫ d, k*H d ∂P))/ε =
      ((A*M)*Dsize j + (B*∫ d, H d ∂P)*trunc j)/ε := by
    rw [integral_const_mul]
    dsimp only [Dsize, trunc, k]
    ring
  rw [hcalc] at hjt
  exact hjt.trans_lt ((add_lt_add hr hsmall).trans_eq (add_halves δ))


/-- The squared-risk oracle inequality at confidence 1/j yields the required fresh-target
RMS rate. Its three terms retain the approximation, truncation and entropy exponents. -/
theorem rms_from_oracle_terms {T : ℕ → Type*} [∀ j, MeasurableSpace (T j)]
    (train : ∀ j, Measure (T j)) [∀ j, IsProbabilityMeasure (train j)]
    (riskSq : ∀ j, T j → ℝ) (a ℓ β p U : ℝ) (hβ : 2 * (a + 2) < β)
    (oracleBound : ∀ᶠ j in atTop,
      (train j).real {t | U * oracleRemainder a ℓ β p j < riskSq j t} ≤ (j : ℝ)⁻¹) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop,
      (train j).real {t | M * riskRate a j < √(riskSq j t)} < δ := by
  intro δ hδ
  refine ⟨1, zero_le_one, ?_⟩
  have hlim : Tendsto (fun j ↦ U * (oracleRemainder a ℓ β p j / (riskRate a j) ^ 2))
      atTop (𝓝 0) := by simpa using (relative_oracle_remainder a ℓ β p hβ).const_mul U
  have hlog : Tendsto (fun j : ℕ ↦ log (j : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hconf : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [oracleBound, (tendsto_order.mp hlim).2 1 zero_lt_one,
    hlog.eventually_gt_atTop 0, (tendsto_order.mp hconf).2 δ hδ] with j hb hs hx hδj
  have hr : 0 < riskRate a j := rpow_pos_of_pos hx _
  rw [← mul_div_assoc] at hs
  have hR : U * oracleRemainder a ℓ β p j ≤ (riskRate a j) ^ 2 := by
    simpa using (div_le_iff₀ (sq_pos_of_pos hr)).mp hs.le
  apply lt_of_le_of_lt (measureReal_mono (μ := train j)
    (s₂ := {t | U * oracleRemainder a ℓ β p j < riskSq j t}) ?_) (hb.trans_lt hδj)
  intro t ht
  change U * oracleRemainder a ℓ β p j < riskSq j t
  by_contra! h
  exact (not_lt_of_ge (sqrt_le_iff.mpr ⟨hr.le, h.trans hR⟩)) (by simpa using ht)

/-- The physical Chebyshev dictionary, the three-term high-probability risk bound, and
a deterministic spectral derivative tail imply the score condition of part (ii). -/
theorem rectangular_score_from_oracle {T : ℕ → Type*} [∀ j, MeasurableSpace (T j)]
    (train : ∀ j, Measure (T j)) [∀ j, IsProbabilityMeasure (train j)]
    (P : Measure D) [IsProbabilityMeasure P] {d : ℕ} (Θ : Set V) (hΘ : Θ.Nonempty)
    (L : Fin d → V →L[ℝ] ℝ) (b : Fin d → ℝ) (box : ∀ x ∈ Θ, ∀ i, |L i x + b i| ≤ 1)
    {c ρ : ℝ} (hρ : 1 < ρ) (hc : 1 / (2 * log ρ) < c)
    (fit : ∀ j, T j × D → EuclideanSpace ℝ (Fin (Fintype.card (Dictionary.Index d (degree c j)))))
    (oracle : ∀ j, D → EuclideanSpace ℝ (Fin (Fintype.card (Dictionary.Index d (degree c j)))))
    (constant : ℕ → D → ℝ) (ell : D → V → ℝ)
    (mfit : ∀ j, Measurable (fit j)) (moracle : ∀ j, Measurable (oracle j))
    (G : ℕ → ℝ) (clip : ∀ j w, ‖fit j w‖ ≤ G j)
    (H : D → ℝ) (mH : Measurable H) (hH : MemLp H 2 P) (horacle : ∀ j d, ‖oracle j d‖ ≤ H d)
    (dl : ∀ d x, x ∈ Θ → DifferentiableAt ℝ (ell d) x)
    (B ℓ β p U : ℝ) (hβ : 2 * (((d : ℝ) / 2 + 2) + 2) < β)
    (tail : ∀ᶠ j in atTop, ∀ w x, x ∈ Θ →
      ‖fderiv ℝ (fun y ↦ Dictionary.evaluate (Dictionary.index d (degree c j)) L b y (oracle j w) +
        constant j w - ell w y) x‖ ≤ B * (((degree c j : ℝ) + 1) ^ 2 * (ρ ^ degree c j)⁻¹) * H w)
    (learn : ∀ᶠ j in atTop, (train j).real
      {t | U * oracleRemainder ((d : ℝ) / 2 + 2) ℓ β p j <
        ∫ w, ‖fit j (t, w) - oracle j w‖ ^ 2 ∂P} ≤ (j : ℝ)⁻¹) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j ↦ ((train j).prod (drawLaw P (auxCount j) j)).real
      {w | ε ≤ gradientScore Θ (Dictionary.evaluate (Dictionary.index d (degree c j)) L b)
        (fun z ↦ fit j (w.1, z)) (oracle j) ell w.2}) atTop (𝓝 0) := by
  have hc' : 0 ≤ c := (div_pos zero_lt_one (mul_pos (by norm_num) (log_pos hρ))).le.trans hc.le
  obtain ⟨A, hA, hd⟩ := Dictionary.schedule_bound L b hc'
  exact gradientScore_from_rms train P Θ hΘ _ _ fit oracle constant ell mfit moracle G clip
    H mH hH horacle (fun j x _ ↦ Dictionary.evaluate_differentiable _ L b x) dl hρ hc hA
    (hd.mono fun _ hj x hx ↦ hj x (box x hx)) tail
    (rms_from_oracle_terms train _ _ ℓ β p U hβ learn)

end Camel.TrainingRate
