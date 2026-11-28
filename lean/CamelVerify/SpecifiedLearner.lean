module

public import CamelVerify.SpectralTail
public import CamelVerify.TrainingRate

/-! From a tensor coefficient expansion and a fresh-target risk bound to the learned score. -/

@[expose] public section

open MeasureTheory Filter Real
open scoped Topology

namespace Camel.SpecifiedLearner

open Rates CenteredScore SpectralTail

variable {D V : Type*} [MeasurableSpace D] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] {d : ℕ}

abbrev Coeff (d m : ℕ) := EuclideanSpace ℝ (Fin (Fintype.card (Dictionary.Index d m)))

/-- The same coefficient family defines the training target, auxiliary oracle and polynomial.
The analytic inputs involve only coefficients and values of the one-group function. -/
theorem score_from_expansion {T : ℕ → Type*} [∀ j, MeasurableSpace (T j)]
    (train : ∀ j, Measure (T j)) [∀ j, IsProbabilityMeasure (train j)]
    (P : Measure D) [IsProbabilityMeasure P] {Θ : Set V} (closed : IsClosed Θ)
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
        ∫ w, ‖fit j (t, w) - coefficients d (degree c j) (a w)‖ ^ 2 ∂P} ≤ (j : ℝ)⁻¹) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j ↦ ((train j).prod (drawLaw P (auxCount j) j)).real
      {w | ε ≤ gradientScore Θ (Dictionary.evaluate (Dictionary.index d (degree c j)) L b)
        (fun z ↦ fit j (w.1, z)) (fun z ↦ coefficients d (degree c j) (a z)) ell w.2})
        atTop (𝓝 0) := by
  have hr : 0 < ρ⁻¹ := inv_pos.mpr (zero_lt_one.trans hρ)
  have hr' : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  obtain ⟨A, hA, bound⟩ := coefficient_envelope hr hr' d
  obtain ⟨B, hB, spectral⟩ := first_derivative_tail hr hr' closed conv inter L b box
  apply TrainingRate.rectangular_score_from_oracle train P Θ (inter.mono interior_subset)
    L b box hρ hc fit _ (fun _ w ↦ a w 0) ell mfit _ G clip (fun w ↦ A * H w)
    (measurable_const.mul mH) (hH.const_mul A)
    (fun j w ↦ bound (degree c j) (a w) (H w) (pos w) (decay w))
    (fun w x hx ↦ (smooth w x hx).differentiableAt (by norm_num)) B ℓ β p U hβ _ learn
  · intro j
    exact (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval
      (fun i ↦ ma (Dictionary.index d (degree c j) i)))
  · refine Eventually.of_forall fun j w x hx ↦ ?_
    have eqn (y : V) := polynomial_eq_evaluate (degree c j) (a w) L b y
    simp_rw [← show ∀ y, polynomial (degree c j) (a w) L b y =
      Dictionary.evaluate (Dictionary.index d (degree c j)) L b y
        (coefficients d (degree c j) (a w)) + a w 0 from eqn]
    have ht := spectral (a w) (ell w) (H w) (pos w) (decay w) (values w) (smooth w)
      (degree c j) x hx
    simp only [inv_pow] at ht
    apply ht.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    exact le_mul_of_one_le_left (pos w) hA

end Camel.SpecifiedLearner
