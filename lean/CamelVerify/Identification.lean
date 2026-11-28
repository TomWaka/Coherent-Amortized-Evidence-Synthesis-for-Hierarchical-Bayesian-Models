module

public import CamelVerify.Matern
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic

/-! Identification of a common-design Gaussian model with a design-dependent response dimension. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped Matrix BigOperators

namespace Camel.Identification

theorem gaussian_parameters {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    {K L : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (hL : L.PosSemidef)
    (h : multivariateGaussian u K = multivariateGaussian v L) : u = v ∧ K = L := by
  constructor
  · simpa only [integral_id_multivariateGaussian] using
      congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦ ∫ x, x ∂μ) h
  · ext i j
    rw [← covariance_eval_multivariateGaussian (μ := u) hK i j, h,
      covariance_eval_multivariateGaussian hL]

/-- Identify conditional Gaussian parameters from the joint experiment, allowing a different
response space in each stratum and an injective measurable encoding into the output space. -/
theorem conditional_parameters {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated D Y] (μ : Measure D) [IsProbabilityMeasure μ]
    (κ κ' : Kernel D Y) [IsMarkovKernel κ] [IsMarkovKernel κ'] (n : D → ℕ)
    (e : (d : D) → EuclideanSpace ℝ (Fin (n d)) → Y) (he : ∀ d, MeasurableEmbedding (e d))
    (u v : (d : D) → EuclideanSpace ℝ (Fin (n d)))
    (K L : (d : D) → Matrix (Fin (n d)) (Fin (n d)) ℝ)
    (hk : ∀ d, (K d).PosSemidef) (hl : ∀ d, (L d).PosSemidef)
    (hu : ∀ d, κ d = (multivariateGaussian (u d) (K d)).map (e d))
    (hv : ∀ d, κ' d = (multivariateGaussian (v d) (L d)).map (e d))
    (h : μ ⊗ₘ κ = μ ⊗ₘ κ') : ∀ᵐ d ∂μ, u d = v d ∧ K d = L d := by
  filter_upwards [Kernel.ae_eq_of_compProd_eq h] with d hd
  rw [hu d, hv d] at hd
  exact gaussian_parameters (hk d) (hl d) ((he d).map_injective hd)

/-- The matrix information assumption identifies the mean, allowing design rank deficiency
for every individual group. -/
theorem mean_identifies {D : Type*} [MeasurableSpace D] (μ : Measure D) {p : ℕ}
    (n : D → ℕ) (X : (d : D) → Matrix (Fin (n d)) (Fin p) ℝ)
    (Kinv : (d : D) → Matrix (Fin (n d)) (Fin (n d)) ℝ)
    (hi : ∀ i j, Integrable (fun d ↦ ((X d)ᵀ * Kinv d * X d) i j) μ)
    (hA : Matrix.PosDef (fun i j ↦ ∫ d, ((X d)ᵀ * Kinv d * X d) i j ∂μ))
    {β γ : Fin p → ℝ} (he : ∀ᵐ d ∂μ, X d *ᵥ β = X d *ᵥ γ) : β = γ := by
  let M := fun d ↦ (X d)ᵀ * Kinv d * X d
  let A : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ ∫ d, M d i j ∂μ
  let v := β - γ
  have hz : A *ᵥ v = 0 := by
    ext i
    change (∑ j, (∫ d, M d i j ∂μ) * v j) = 0
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ (fun j _ ↦ (hi i j).mul_const (v j))]
    have hz' : ∀ᵐ d ∂μ, (M d *ᵥ v) i = 0 := by
      filter_upwards [he] with d hd
      simp [M, v, ← mulVec_mulVec, mulVec_sub, hd]
    exact integral_eq_zero_of_ae hz'
  by_contra hne
  have hn : v ≠ 0 := sub_ne_zero.mpr hne
  have hp := hA.dotProduct_mulVec_pos hn
  change 0 < star v ⬝ᵥ (A *ᵥ v) at hp
  simp [hz] at hp

/-- Off-diagonal distances are measured in units of √3 times the physical distance. -/
noncomputable def covariance {n : ℕ} (dist : Fin n → Fin n → ℝ) (s u t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j ↦
  u * Camel.Matern.corr (dist i j * exp (-s)) + if i = j then t else 0

/-- A positive-probability design event suffices, even when most designs are uninformative. -/
theorem random_design_covariance {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (n : D → ℕ) (dist : (d : D) → Fin (n d) → Fin (n d) → ℝ)
    (diag : ∀ d i, dist d i i = 0) {s s' u u' t t' : ℝ} (hu : 0 < u) (hu' : 0 < u')
    (hA : μ {d | ∃ i j k l, 0 < dist d i j ∧ dist d i j < dist d k l} ≠ 0)
    (he : ∀ᵐ d ∂μ, covariance (dist d) s u t = covariance (dist d) s' u' t') :
    s = s' ∧ u = u' ∧ t = t' := by
  obtain ⟨d, ⟨i,j,k,l,h₁,h₂⟩, heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hA
    (ae_restrict_of_ae he)
  have hn : i ≠ j := fun hij ↦ by subst j; simp [diag] at h₁
  have hm : k ≠ l := fun hkl ↦ by subst l; simpa [diag] using h₁.trans h₂
  apply Camel.Matern.covariance_identifies h₁ h₂ hu hu'
  · simpa [covariance, hn] using congrArg (fun A ↦ A i j) heq
  · simpa [covariance, hm] using congrArg (fun A ↦ A k l) heq
  · simpa [covariance, diag, Camel.Matern.corr] using congrArg (fun A ↦ A i i) heq

/-- Assemble identification of all four parameter blocks in the specified common-design
Gaussian experiment. Integrability and positivity are exposed at their uses. -/
theorem replicate_identifiable {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated D Y] (μ : Measure D) [IsProbabilityMeasure μ]
    (κ κ' : Kernel D Y) [IsMarkovKernel κ] [IsMarkovKernel κ'] {p : ℕ} (n : D → ℕ)
    (e : (d : D) → EuclideanSpace ℝ (Fin (n d)) → Y) (he : ∀ d, MeasurableEmbedding (e d))
    (X : (d : D) → Matrix (Fin (n d)) (Fin p) ℝ)
    (dist : (d : D) → Fin (n d) → Fin (n d) → ℝ) (diag : ∀ d i, dist d i i = 0)
    (hA₄ : μ {d | ∃ i j k l, 0 < dist d i j ∧ dist d i j < dist d k l} ≠ 0)
    (W₀ : (d : D) → Matrix (Fin (n d)) (Fin (n d)) ℝ)
    (hi : ∀ i j, Integrable (fun d ↦ ((X d)ᵀ * W₀ d * X d) i j) μ)
    (hA₃ : Matrix.PosDef (fun i j ↦ ∫ d, ((X d)ᵀ * W₀ d * X d) i j ∂μ))
    (β γ : Fin p → ℝ) (s s' u u' t t' : ℝ)
    (hk : ∀ d, (covariance (dist d) s (exp u) (exp t)).PosSemidef)
    (hk' : ∀ d, (covariance (dist d) s' (exp u') (exp t')).PosSemidef)
    (hκ : ∀ d, κ d = (multivariateGaussian (WithLp.toLp 2 (X d *ᵥ β))
      (covariance (dist d) s (exp u) (exp t))).map (e d))
    (hκ' : ∀ d, κ' d = (multivariateGaussian (WithLp.toLp 2 (X d *ᵥ γ))
      (covariance (dist d) s' (exp u') (exp t'))).map (e d))
    (h : μ ⊗ₘ κ = μ ⊗ₘ κ') : β = γ ∧ s = s' ∧ u = u' ∧ t = t' := by
  have hm := conditional_parameters μ κ κ' n e he _ _ _ _ hk hk' hκ hκ' h
  obtain ⟨hs, hu, ht⟩ := random_design_covariance μ n dist diag (exp_pos u) (exp_pos u')
    hA₄ (hm.mono fun _ h ↦ h.2)
  refine ⟨mean_identifies μ n X W₀ hi hA₃ ?_, hs, exp_injective hu, exp_injective ht⟩
  filter_upwards [hm] with d hd
  exact congrArg WithLp.ofLp hd.1

end Camel.Identification
