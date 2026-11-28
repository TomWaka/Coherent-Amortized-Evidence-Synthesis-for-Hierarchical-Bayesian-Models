module

public import CamelVerify.CenteredScore
public import CamelVerify.SpectralProcess
public import CamelVerify.PosteriorScore

/-! The four-term outer expectation certificate on the iid analysis law
for a fixed realization of independent training. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology

namespace Camel.ConditionalScore

open SpectralProcess

/-- Integrating a measurable additive bound leaves the exact outer mean
of the remaining, possibly nonmeasurable, process. -/
theorem outer_add_bound {D : Type*} [MeasurableSpace D] (P : Measure D)
    (Z U g : D → ℝ≥0∞) (mg : Measurable g) (h : ∀ d, Z d ≤ U d + g d) :
    outerMean P Z ≤ outerMean P U + ∫⁻ d, g d ∂P := by
  unfold outerMean
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro f
  have e : ∀ d, Z d ≤ f.val d + g d := fun d ↦ (h d).trans (add_le_add_left (f.property.2 d) _)
  exact (iInf_le _ ⟨fun d ↦ f.val d + g d,f.property.1.add mg,e⟩).trans_eq
    (lintegral_add_left f.property.1 _)

set_option maxHeartbeats 400000 in
/-- The exact four terms in the conditional score bound, including the
standard deviation about the Bochner mean and the exact outer spectral term. -/
theorem conditional_certificate {D Θ V : Type*} [MeasurableSpace D] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (P : Measure D) [IsProbabilityMeasure P]
    {J K : ℕ} (hJ : 0 < J) (δ : D → EuclideanSpace ℝ (Fin K)) (mδ : Measurable δ)
    (hδ : MemLp δ 2 P) (L : Θ → EuclideanSpace ℝ (Fin K) →L[ℝ] V) (u : Θ → D → V)
    (A α : ℝ) (hA : 0 ≤ A) (hα : 0 ≤ α) (hL : ∀ t, ‖L t‖ ≤ A)
    (hu : ∀ t, ‖∫ d, u t d ∂P‖ ≤ α) :
    let ν := Measure.pi (fun _ : Fin J ↦ P)
    let b := ∫ d, δ d ∂P
    let σ := √(∫ d, ‖δ d - b‖^2 ∂P)
    let U := fun s : Fin J → D ↦ ⨆ t, ‖(√(J:ℝ))⁻¹ • ∑ j, (u t (s j) - ∫ d, u t d ∂P)‖ₑ
    let Z := fun s : Fin J → D ↦ ⨆ t, ‖(√(J:ℝ))⁻¹ • ∑ j, (L t (δ (s j)) + u t (s j))‖ₑ
    outerMean ν Z ≤ ENNReal.ofReal (√(J:ℝ)*(A*‖b‖+α)+A*σ) + outerMean ν U := by
  intro ν b σ U Z
  let x := fun d ↦ δ d - b
  have hx : MemLp x 2 P := hδ.sub (memLp_const b)
  have ix := hδ.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have mx : Measurable x := mδ.sub measurable_const
  have zero : ∫ d, x d ∂P = 0 := by simp [x,b,integral_sub ix (integrable_const _)]
  let W := fun s : Fin J → D ↦ ‖(√(J:ℝ))⁻¹ • ∑ j, x (s j)‖
  have msum : Measurable (fun s : Fin J → D ↦ ∑ j : Fin J, x (s j)) :=
    Finset.measurable_fun_sum Finset.univ fun j _ ↦ mx.comp (measurable_pi_apply j)
  have mW : Measurable W := (msum.const_smul ((√(J:ℝ))⁻¹)).norm
  have isum : MemLp (fun s : Fin J → D ↦ ∑ j : Fin J, x (s j)) 2 ν :=
    memLp_finsetSum Finset.univ fun j _ ↦ hx.comp_measurePreserving (measurePreserving_eval _ j)
  have iW : Integrable W ν := (isum.const_smul ((√(J:ℝ))⁻¹)).norm.integrable (by norm_num)
  have sq : 0 < (J:ℝ) := by exact_mod_cast hJ
  have scale : √(J:ℝ) * (J:ℝ)⁻¹ = (√(J:ℝ))⁻¹ := by
    have e := sq_sqrt sq.le
    field_simp
    nlinarith
  have eqn (s : Fin J → D) : √(J:ℝ)*‖CenteredScore.batchMean x s - ∫ d, x d ∂P‖ = W s := by
    rw [zero,sub_zero,CenteredScore.batchMean,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr sq.le),← mul_assoc,scale]
    simp [W,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
  have moment := CenteredScore.batch_fluctuation P hJ x hx
  simp_rw [eqn] at moment
  let B := √(J:ℝ)*(A*‖b‖+α)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let g := fun s ↦ B + A*W s
  have mg : Measurable g := measurable_const.add (measurable_const.mul mW)
  have ig : Integrable g ν := (integrable_const B).add (iW.const_mul A)
  have pg (s) : 0 ≤ g s := add_nonneg hB (mul_nonneg hA (norm_nonneg _))
  have point (s) : Z s ≤ U s + ENNReal.ofReal (g s) := by
    apply iSup_le
    intro θ
    let v := (√(J:ℝ))⁻¹ • ∑ j, (u θ (s j) - ∫ d, u θ d ∂P)
    have h := Score.pointwise (Θ := Unit) hJ (fun _ ↦ L θ) (fun j ↦ δ (s j)) b
      (fun _ j ↦ u θ (s j)) (fun _ ↦ ∫ d, u θ d ∂P) (fun _ ↦ hL θ) (fun _ ↦ hu θ)
      (ζ := ‖v‖) (fun _ ↦ le_rfl) ()
    rw [← ofReal_norm]
    apply (ENNReal.ofReal_le_ofReal h).trans
    rw [show √(J:ℝ)*(A*‖b‖+α) + A*‖(√(J:ℝ))⁻¹ • ∑ j, (δ (s j) - b)‖ = g s from rfl,
      ENNReal.ofReal_add (pg s) (norm_nonneg _), ofReal_norm,add_comm]
    exact add_le_add_left (le_iSup (fun θ ↦ ‖(√(J:ℝ))⁻¹ • ∑ j, (u θ (s j) - ∫ d, u θ d ∂P)‖ₑ) θ) _
  apply (outer_add_bound ν Z U _ mg.ennreal_ofReal point).trans
  rw [← ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ pg),add_comm]
  apply add_le_add_left
  apply ENNReal.ofReal_le_ofReal
  rw [show (∫ s, g s ∂ν) = B + A * ∫ s, W s ∂ν by
    simp [g,integral_add (integrable_const B) (iW.const_mul A),integral_const_mul]]
  exact add_le_add_right (mul_le_mul_of_nonneg_left moment hA) _

/-- The actual gradient error of the accumulated, uncentered fitted likelihood at a
fixed parameter. Riesz identification is an isometry for the normalized sum. -/
theorem gradient_decomposition {D V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {K J : ℕ} (eval : V → EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ)
    (fit oracle : D → EuclideanSpace ℝ (Fin K)) (c : D → ℝ) (ell : D → V → ℝ)
    (s : Fin J → D) (θ : V) (he : DifferentiableAt ℝ eval θ) (hl : ∀ d, DifferentiableAt ℝ (ell d) θ) :
    let L := (fderiv ℝ eval θ).flip
    let u := fun d ↦ fderiv ℝ (fun z ↦ eval z (oracle d) + c d - ell d z) θ
    ‖(√(J:ℝ))⁻¹ • gradient (fun z ↦ ∑ j, (eval z (fit (s j)) - ell (s j) z)) θ‖ₑ =
      ‖(√(J:ℝ))⁻¹ • ∑ j, (L (fit (s j)-oracle (s j)) + u (s j))‖ₑ := by
  intro L u
  have de (v : EuclideanSpace ℝ (Fin K)) : HasFDerivAt (fun z ↦ eval z v) (L v) θ := by
    simpa [L] using he.hasFDerivAt.clm_apply (hasFDerivAt_const v θ)
  have dr (d) : HasFDerivAt (fun z ↦ eval z (fit d) - ell d z)
      (L (fit d-oracle d) + u d) θ := by
    have du : HasFDerivAt (fun z ↦ eval z (oracle d) + c d - ell d z)
        (L (oracle d) + 0 - fderiv ℝ (ell d) θ) θ :=
      ((de (oracle d)).add (hasFDerivAt_const (c d) θ)).sub (hl d).hasFDerivAt
    dsimp [u]
    rw [du.fderiv,map_sub,add_zero]
    convert (de (fit d)).sub (hl d).hasFDerivAt using 1
    abel
  have dsum := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ dr (s j))).fderiv
  rw [← ofReal_norm,← ofReal_norm,gradient,dsum,norm_smul,norm_smul,
    (InnerProductSpace.toDual ℝ V).symm.norm_map]

/-- Apply the exact conditional certificate directly to the differentiated fitted
likelihood. The spectral derivative uses the Fréchet dual, isometric to the
gradient by Riesz duality. -/
theorem fitted_certificate {D V : Type*} [MeasurableSpace D] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (P : Measure D) [IsProbabilityMeasure P]
    (Θ : Set V) {J K : ℕ} (hJ : 0 < J) (eval : V → EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ)
    (fit oracle : D → EuclideanSpace ℝ (Fin K)) (mf : Measurable fit) (ma : Measurable oracle)
    (hδ : MemLp (fun d ↦ fit d - oracle d) 2 P) (c : D → ℝ) (ell : D → V → ℝ)
    (he : ∀ θ ∈ Θ, DifferentiableAt ℝ eval θ) (hl : ∀ d θ, θ ∈ Θ → DifferentiableAt ℝ (ell d) θ) :
    let ν := Measure.pi (fun _ : Fin J ↦ P)
    let δ := fun d ↦ fit d - oracle d
    let b := ∫ d, δ d ∂P
    let σ := √(∫ d, ‖δ d-b‖^2 ∂P)
    let L := fun θ : Θ ↦ (fderiv ℝ eval θ.val).flip
    let u := fun (θ : Θ) d ↦ fderiv ℝ (fun z ↦ eval z (oracle d) + c d - ell d z) θ.val
    ∀ A α : ℝ, 0 ≤ A → 0 ≤ α → (∀ θ, ‖L θ‖ ≤ A) → (∀ θ, ‖∫ d, u θ d ∂P‖ ≤ α) →
      outerMean ν (fun s : Fin J → D ↦ ⨆ θ : Θ, ‖(√(J:ℝ))⁻¹ • gradient
        (fun z ↦ ∑ j, (eval z (fit (s j)) - ell (s j) z)) θ.val‖ₑ) ≤
      ENNReal.ofReal (√(J:ℝ)*(A*‖b‖+α)+A*σ) + outerMean ν (fun s : Fin J → D ↦
        ⨆ θ : Θ, ‖(√(J:ℝ))⁻¹ • ∑ j, (u θ (s j) - ∫ d, u θ d ∂P)‖ₑ) := by
  intro ν δ b σ L u A α hA hα hL hu
  simp_rw [show ∀ s : Fin J → D, ∀ θ : Θ,
      ‖(√(J:ℝ))⁻¹ • gradient (fun z ↦ ∑ j, (eval z (fit (s j))-ell (s j) z)) θ.val‖ₑ =
      ‖(√(J:ℝ))⁻¹ • ∑ j, (L θ (δ (s j)) + u θ (s j))‖ₑ from
    fun s θ ↦ gradient_decomposition eval fit oracle c ell s θ.val (he _ θ.property) (fun d ↦ hl d _ θ.property)]
  exact conditional_certificate P hJ δ (mf.sub ma) hδ L u A α hA hα hL hu

/-- On a separable parameter set, continuous sample paths and measurable
fixed-parameter scores give joint measurability of the supremum. -/
theorem score_sup_measurable {D Θ V : Type*} [MeasurableSpace D] [TopologicalSpace Θ]
    [TopologicalSpace.SeparableSpace Θ] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    (v : Θ → D → V) (mv : ∀ θ, Measurable (v θ)) (cv : ∀ w, Continuous fun θ ↦ v θ w) :
    Measurable (fun w ↦ ⨆ θ, ‖v θ w‖ₑ) := by
  have m := measurable_iSup_of_lowerSemicontinuous (fun θ ↦ (mv θ).eNorm)
    (fun w ↦ (cv w).eNorm.lowerSemicontinuous)
  convert m using 1
  funext w
  rw [iSup_apply]

/-- Markov's inequality for an outer mean without measurability of the integrand. -/
theorem outer_markov {D : Type*} [MeasurableSpace D] (P : Measure D) (Z : D → ℝ≥0∞)
    (ε : ℝ≥0∞) : ε * P {w | ε ≤ Z w} ≤ outerMean P Z := by
  apply le_iInf
  intro g
  apply le_trans _ (mul_meas_ge_le_lintegral g.property.1 ε)
  gcongr with w
  exact g.property.2 w

/-- Small conditional outer certificates imply joint convergence in probability.
Joint measurability of the score events suffices; the certificates may be
outer-measurable only through their upper probabilities. -/
theorem joint_limit {T S : ℕ → Type*} [∀ j, MeasurableSpace (T j)] [∀ j, MeasurableSpace (S j)]
    (train : ∀ j, Measure (T j)) [∀ j, IsProbabilityMeasure (train j)]
    (ν : ∀ j, Measure (S j)) [∀ j, IsProbabilityMeasure (ν j)]
    (Z : ∀ j, T j × S j → ℝ) (mZ : ∀ j, Measurable (Z j)) (R : ∀ j, T j → ℝ)
    (est : ∀ j t, outerMean (ν j) (fun s ↦ ENNReal.ofReal (Z j (t,s))) ≤ ENNReal.ofReal (R j t))
    (lim : PosteriorScore.Vanishes train R) : PosteriorScore.Vanishes (fun j ↦ (train j).prod (ν j)) Z := by
  intro ε hε
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg
  intro η hη
  let d := ε*(η/2)
  have hd : 0 < d := mul_pos hε (half_pos hη)
  filter_upwards [(tendsto_order.mp (lim d hd)).2 _ (half_pos hη)] with j hj
  have bound := CenteredScore.split_training (train j) (ν j) {w | ε ≤ Z j w}
    (measurableSet_le measurable_const (mZ j)) {t | d ≤ R j t} (η/2) (half_pos hη).le (by
      intro t ht
      have small : R j t ≤ d := (lt_of_not_ge ht).le
      have mk := (outer_markov (ν j) (fun s ↦ ENNReal.ofReal (Z j (t,s))) (ENNReal.ofReal ε)).trans
        ((est j t).trans (ENNReal.ofReal_le_ofReal small))
      have sets : {w : S j | ENNReal.ofReal ε ≤ ENNReal.ofReal (Z j (t,w))} =
          Prod.mk t ⁻¹' {w | ε ≤ Z j w} := by
        ext w
        change ENNReal.ofReal ε ≤ ENNReal.ofReal _ ↔ ε ≤ _
        simp [ENNReal.ofReal_le_ofReal_iff',hε.not_ge]
      rw [sets] at mk
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top mk
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hε.le,ENNReal.toReal_ofReal hd.le] at h
      exact (le_of_mul_le_mul_left h hε))
  linarith

end Camel.ConditionalScore
