module

public import CamelVerify.ShiftDistance

/-! Variation distance between the two Fisher Gaussian reference laws. -/
@[expose] public section

open Real MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal RealInnerProductSpace MatrixOrder Topology
namespace Camel.Discriminant
open GaussianDensity GaussianShift Transfer

/-- The distance is independent of the common random mean. The covariance is any
positive definite matrix, including a nondiagonal inverse Fisher information matrix. -/
theorem reference_distance {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hp : K.PosDef) (μ b : E n) :
    TV (multivariateGaussian (μ + toEuclideanCLM (𝕜 := ℝ) K b) K) (multivariateGaussian μ K) =
      2 * Φ (√(b.ofLp ⬝ᵥ K *ᵥ b.ofLp)/2) - 1 := by
  rw [ShiftDistance.gaussian_distance _ _ K hp, add_sub_cancel_left]
  change 2 * Φ (√((K *ᵥ b.ofLp) ⬝ᵥ (K⁻¹ *ᵥ K *ᵥ b.ofLp))/2) - 1 = _
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), one_mulVec, dotProduct_comm]

/-- Continuity of the standard normal distribution function. -/
@[fun_prop] theorem continuous_cdf : Continuous Φ := ShiftDistance.continuous_cdf

/-- Transfer the random-displacement limit to posterior TV when the two Gaussian
approximation errors vanish on the same experiment. -/
theorem posterior_distance_limit {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hp : K.PosDef)
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (μ bJ : ∀ j, Ω j → E n) (b : E n)
    (hb : PosteriorScore.Vanishes ν (fun j w ↦ ‖bJ j w - b‖))
    (P Q : ∀ j, Ω j → Measure (E n))
    [∀ j w, IsProbabilityMeasure (P j w)] [∀ j w, IsProbabilityMeasure (Q j w)]
    (hP : PosteriorScore.Vanishes ν (fun j w ↦ TV (P j w)
      (multivariateGaussian (μ j w + toEuclideanCLM (𝕜 := ℝ) K (bJ j w)) K)))
    (hQ : PosteriorScore.Vanishes ν (fun j w ↦ TV (Q j w) (multivariateGaussian (μ j w) K))) :
    PosteriorScore.Vanishes ν (fun j w ↦ |TV (P j w) (Q j w) -
      (2 * Φ (√(b.ofLp ⬝ᵥ K *ᵥ b.ofLp)/2) - 1)|) ∧
    (b ≠ 0 → 0 < 2 * Φ (√(b.ofLp ⬝ᵥ K *ᵥ b.ofLp)/2) - 1) := by
  let F := fun v : E n ↦ 2 * Φ (√(v.ofLp ⬝ᵥ K *ᵥ v.ofLp)/2) - 1
  have cF : Continuous F := by
    dsimp [F, dotProduct, Matrix.mulVec]
    fun_prop (disch := exact continuous_cdf)
  constructor
  · intro ε hε
    have h3 : 0 < ε/3 := by positivity
    obtain ⟨δ, hd, continuity⟩ := Metric.continuousAt_iff.mp (cF.continuousAt (x := b)) (ε/3) h3
    let p := fun j (w : Ω j) ↦ TV (P j w) (multivariateGaussian (μ j w + toEuclideanCLM (𝕜 := ℝ) K (bJ j w)) K)
    let q := fun j (w : Ω j) ↦ TV (Q j w) (multivariateGaussian (μ j w) K)
    apply squeeze_zero (fun _ ↦ measureReal_nonneg)
    · intro j
      have sub : {w | ε ≤ |TV (P j w) (Q j w) - F b|} ⊆
          ({w | ε/3 ≤ p j w} ∪ {w | ε/3 ≤ q j w}) ∪ {w | δ ≤ ‖bJ j w - b‖} := by
        intro w hw
        by_contra h
        simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h
        have hc := continuity (x := bJ j w) (by simpa [dist_eq_norm] using h.2)
        rw [Real.dist_eq] at hc
        have shift := shift_comparison (P j w) (Q j w)
          (multivariateGaussian (μ j w + toEuclideanCLM (𝕜 := ℝ) K (bJ j w)) K)
          (multivariateGaussian (μ j w) K)
        rw [reference_distance hp] at shift
        change |TV (P j w) (Q j w) - F (bJ j w)| ≤ p j w + q j w at shift
        have tri := abs_sub_le (TV (P j w) (Q j w)) (F (bJ j w)) (F b)
        change ε ≤ |TV (P j w) (Q j w) - F b| at hw
        linarith [h.1.1, h.1.2]
      exact (measureReal_mono (μ := ν j) sub).trans ((measureReal_union_le ..).trans
        (add_le_add (measureReal_union_le ..) le_rfl))
    · simpa using (((hP _ h3).add (hQ _ h3)).add (hb δ hd))
  · intro h
    apply shift_strictly_positive
    apply div_pos (sqrt_pos.mpr _) (by norm_num)
    simpa using hp.dotProduct_mulVec_pos (show b.ofLp ≠ 0 from fun z ↦ h (WithLp.ofLp_injective 2 z))

end Camel.Discriminant
