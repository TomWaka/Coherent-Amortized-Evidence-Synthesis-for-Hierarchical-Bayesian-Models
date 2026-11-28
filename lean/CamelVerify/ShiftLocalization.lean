module

public import CamelVerify.PosteriorLocalization

/-! Localization and compact-uniform local expansion of a perturbed posterior. -/
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Camel.ShiftLocalization
open PosteriorScore PosteriorLocalization

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]

/-- A stochastically bounded score preserves exponential localization on the original
compact convex domain. The linear perturbation changes both linear bounds by K
and preserves the quadratic curvature. -/
theorem learned_moment_tight {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] {Θ : Set V}
    (compact : IsCompact Θ) (conv : Convex ℝ Θ) (x₀ : Θ) (d : ℕ)
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (l : ∀ j, Ω j → Θ → ℝ) (ml : ∀ j w, Measurable (l j w))
    (R : ∀ j, Ω j → V → ℝ) (smooth : ∀ j w x, x ∈ Θ → ContDiffAt ℝ 1 (R j w) x)
    (score : TightAbove μ (fun j w ↦ scaledScore Θ j (R j w))) :
    let t := fun (j : ℕ) (x : Θ) ↦ √(j : ℝ) * ‖x.val - x₀.val‖
    (∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∃ v : ℝ, 0 < v ∧
      c*v ≤ prior.real {x | t j x ≤ 1} ∧
      ∀ k : ℕ, prior.real {x | t j x ≤ (k : ℝ)+1} ≤ C*v*((k:ℝ)+1)^d) →
    (∀ δ : ℝ, 0 < δ → ∃ A B κ : ℝ, 0 < κ ∧ ∀ᶠ j : ℕ in atTop, (μ j).real
      {w | ¬LikelihoodBounds (t j) (fun x ↦ l j w x - l j w x₀) A B κ} < δ) →
    TightAbove μ (fun j w ↦ ∫ x, exp (t j x) ∂(prior.tilted (fun x ↦ l j w x + R j w x))) := by
  intro t geom likelihood
  have mt j : Measurable (t j) := by dsimp [t]; fun_prop
  have ht j x : 0 ≤ t j x := by dsimp [t]; positivity
  apply moment_tight μ prior x₀ d t mt ht _ _ geom
  · intro δ hδ
    obtain ⟨A,B,κ,hκ,exactBound⟩ := likelihood (δ/2) (half_pos hδ)
    obtain ⟨K,hK,scoreBound⟩ := score (δ/2) (half_pos hδ)
    refine ⟨A+K,B+K,κ,hκ,?_⟩
    filter_upwards [exactBound,scoreBound,eventually_gt_atTop 0] with j he hs hj
    let bad := {w | ¬LikelihoodBounds (t j) (fun x ↦ l j w x - l j w x₀) A B κ}
    let large := {w | K < scaledScore Θ j (R j w)}
    have bound (w : Ω j) (hw : w ∉ bad) (hz : w ∉ large) :
        LikelihoodBounds (t j) (fun x : Θ ↦ l j w x + R j w x - (l j w x₀ + R j w x₀))
          (A+K) (B+K) κ := by
      have good := not_not.mp (show ¬¬LikelihoodBounds _ _ _ _ _ from hw)
      have z := le_of_not_gt (show ¬K < scaledScore Θ j (R j w) from hz)
      have est (x : Θ) : |R j w x - R j w x₀| ≤ K * t j x :=
        ((residual_from_score compact conv x₀ hj (smooth j w)).2 x).trans
          (mul_le_mul_of_nonneg_right z (ht j x))
      constructor
      · intro x hx
        have h := (abs_le.mp (est x)).1
        linarith [good.1 x hx, mul_le_mul_of_nonneg_left hx hK.le]
      · intro x
        have h := (abs_le.mp (est x)).2
        nlinarith [good.2 x]
    have sub : {w | ¬LikelihoodBounds (t j) (fun x : Θ ↦ l j w x + R j w x -
        (l j w x₀ + R j w x₀)) (A+K) (B+K) κ} ⊆ bad ∪ large := by
      intro w hw
      by_contra h
      exact hw (bound w (fun a ↦ h (Or.inl a)) (fun a ↦ h (Or.inr a)))
    exact lt_of_le_of_lt ((measureReal_mono (μ := μ j) sub).trans (measureReal_union_le ..))
      (by change (μ j).real bad + (μ j).real large < δ; linarith)
  · intro j w
    have cont : Continuous (fun x : Θ ↦ R j w x) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (smooth j w x x.property).continuousAt.comp continuous_subtypeVal.continuousAt
    exact (ml j w).add cont.measurable

/-- Add the exact LAN remainder and the assumed compact-uniform linear residual,
on varying experiments and without selecting maximizers on the local ball. -/
theorem add_local_expansions {H : Type*} (s : ℕ → Set H)
    (e r : ∀ j, Ω j → H → ℝ)
    (he : ∀ ε : ℝ, 0 < ε → Tendsto (fun j ↦ (μ j).real {w | ∃ x ∈ s j, ε ≤ |e j w x|}) atTop (𝓝 0))
    (hr : ∀ ε : ℝ, 0 < ε → Tendsto (fun j ↦ (μ j).real {w | ∃ x ∈ s j, ε ≤ |r j w x|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j ↦ (μ j).real {w | ∃ x ∈ s j, ε ≤ |e j w x + r j w x|}) atTop (𝓝 0) := by
  intro ε hε
  apply squeeze_zero (fun _ ↦ measureReal_nonneg)
  · intro j
    have sub : {w | ∃ x ∈ s j, ε ≤ |e j w x + r j w x|} ⊆
        {w | ∃ x ∈ s j, ε/2 ≤ |e j w x|} ∪ {w | ∃ x ∈ s j, ε/2 ≤ |r j w x|} := by
      rintro w ⟨x,hx,h⟩
      by_cases H : ε/2 ≤ |e j w x|
      · exact Or.inl ⟨x,hx,H⟩
      · exact Or.inr ⟨x,hx,by linarith [abs_add_le (e j w x) (r j w x)]⟩
    exact (measureReal_mono (μ := μ j) sub).trans (measureReal_union_le ..)
  · simpa using (he _ (half_pos hε)).add (hr _ (half_pos hε))

end Camel.ShiftLocalization
