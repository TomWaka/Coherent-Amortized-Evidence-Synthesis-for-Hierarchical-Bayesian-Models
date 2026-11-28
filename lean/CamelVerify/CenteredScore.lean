module

public import CamelVerify.Score
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic

/-! Accumulated score of a learner centered on an independent auxiliary batch. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology ENNReal

namespace Camel.CenteredScore

variable {D : Type*} [MeasurableSpace D]

/-- The two batches may have different cardinalities and use the same target law. -/
noncomputable def batchMean {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (X : D → E) (s : Fin n → D) : E :=
  (n : ℝ)⁻¹ • ∑ i, X (s i)

omit [MeasurableSpace D] in
private theorem batchMean_apply {K n : ℕ} (X : D → EuclideanSpace ℝ (Fin K))
    (s : Fin n → D) (k : Fin K) :
    (batchMean X s) k = Learning.auxMean (fun d ↦ X d k) s := by
  change (EuclideanSpace.proj (𝕜 := ℝ) k) ((n : ℝ)⁻¹ • ∑ i, X (s i)) = _
  rw [map_smul, map_sum]
  rfl

/-- Sum of coordinate variances bounded by the actual squared Euclidean coefficient risk. -/
theorem variance_le_risk (P : Measure D) [IsProbabilityMeasure P] {K : ℕ}
    (X : D → EuclideanSpace ℝ (Fin K)) (hX : MemLp X 2 P) :
    ∑ k, variance (fun d ↦ X d k) P ≤ ∫ d, ‖X d‖^2 ∂P := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun k _ ↦ (hX.eval_piLp k).integrable_sq]
  apply Finset.sum_le_sum
  intro k _
  rw [variance_eq_sub (hX.eval_piLp k)]
  exact sub_le_self _ (sq_nonneg _)

/-- Actual vector batch mean, centered by its Bochner mean, with the RMS risk as bound. -/
theorem batch_fluctuation (P : Measure D) [IsProbabilityMeasure P] {K n : ℕ} (hn : 0 < n)
    (X : D → EuclideanSpace ℝ (Fin K)) (hX : MemLp X 2 P) :
    ∫ s, √(n : ℝ) * ‖batchMean X s - ∫ d, X d ∂P‖ ∂Measure.pi (fun _ : Fin n ↦ P)
      ≤ √(∫ d, ‖X d‖^2 ∂P) := by
  have hmean (k : Fin K) : (∫ d, X d ∂P) k = ∫ d, X d k ∂P :=
    ((EuclideanSpace.proj k).integral_comp_comm (hX.integrable (by norm_num))).symm
  have hnorm (s : Fin n → D) : ‖batchMean X s - ∫ d, X d ∂P‖ =
      √(∑ k, ((∫ d, X d k ∂P) - Learning.auxMean (fun d ↦ X d k) s)^2) := by
    rw [norm_sub_rev, EuclideanSpace.norm_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, batchMean_apply, hmean]
  simp_rw [hnorm]
  exact (Score.iid_fluctuation P hn (fun k d ↦ X d k) (fun k ↦ hX.eval_piLp k)).trans
    (sqrt_le_sqrt (variance_le_risk P X hX))


abbrev Draw (D : Type*) (C J : ℕ) := (Fin C → D) × (Fin J → D)

noncomputable abbrev drawLaw (P : Measure D) (C J : ℕ) : Measure (Draw D C J) :=
  (Measure.pi fun _ : Fin C ↦ P).prod (Measure.pi fun _ : Fin J ↦ P)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform norm of the scaled sum, with the exact auxiliary error mean subtracted. -/
noncomputable def score {Θ : Type*} {K C J : ℕ}
    (L : Θ → EuclideanSpace ℝ (Fin K) →L[ℝ] F) (X : D → EuclideanSpace ℝ (Fin K))
    (U : D → Θ → F) (s : Draw D C J) : ℝ :=
  ⨆ θ, ‖(√(J : ℝ))⁻¹ • ∑ j, (L θ (X (s.2 j) - batchMean X s.1) + U (s.2 j) θ)‖

/-- A measurable upper bound that does not take a supremum over the parameter set. -/
noncomputable def envelope {K C J : ℕ} (A : ℝ) (X : D → EuclideanSpace ℝ (Fin K))
    (H : D → ℝ) (s : Draw D C J) : ℝ :=
  √(J : ℝ) * (A * ‖batchMean X s.2 - batchMean X s.1‖ + batchMean H s.2)

omit [MeasurableSpace D] in
theorem score_le_envelope {Θ : Type*} [Nonempty Θ] {K C J : ℕ} (hJ : 0 < J)
    (L : Θ → EuclideanSpace ℝ (Fin K) →L[ℝ] F) (X : D → EuclideanSpace ℝ (Fin K))
    (U : D → Θ → F) {A : ℝ} {H : D → ℝ}
    (hL : ∀ θ, ‖L θ‖ ≤ A) (hU : ∀ d θ, ‖U d θ‖ ≤ H d) (s : Draw D C J) :
    score L X U s ≤ envelope A X H s := by
  have h : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hs : 0 < √(J : ℝ) := sqrt_pos.mpr h
  have hscale : (√(J : ℝ))⁻¹ = √(J : ℝ) * (J : ℝ)⁻¹ := by
    field_simp
    nlinarith [sq_sqrt h.le]
  apply ciSup_le
  intro θ
  let b := batchMean X s.1
  have center : (J : ℝ)⁻¹ • ∑ j, (X (s.2 j) - b) = batchMean X s.2 - b := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
    rfl
  have spectral : ‖(J : ℝ)⁻¹ • ∑ j, U (s.2 j) θ‖ ≤ batchMean H s.2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h.le)]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hU _ _)) (inv_nonneg.mpr h.le)
  rw [Finset.sum_add_distrib, ← map_sum, hscale, mul_smul, smul_add, ← map_smul, center,
    norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  apply mul_le_mul_of_nonneg_left _ hs.le
  exact (norm_add_le _ _).trans (add_le_add
    (((L θ).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL θ) (norm_nonneg _))) spectral)

theorem batch_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure D) [IsProbabilityMeasure P] {n : ℕ} {X : D → E} (hX : Integrable X P) :
    Integrable (batchMean (n := n) X) (Measure.pi fun _ ↦ P) :=
  (integrable_finsetSum _ fun i _ ↦
    (measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable hX).smul _

private theorem integral_batchMean (P : Measure D) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {H : D → ℝ} (hH : Integrable H P) :
    ∫ s, batchMean H s ∂Measure.pi (fun _ : Fin n ↦ P) = ∫ d, H d ∂P := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [batchMean, smul_eq_mul, integral_const_mul]
  have he (i : Fin n) : Integrable (fun s ↦ H (s i)) (Measure.pi fun _ ↦ P) :=
    (measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable hH
  rw [integral_finsetSum _ fun i _ ↦ he i]
  have coord (i : Fin n) : ∫ s, H (s i) ∂Measure.pi (fun _ : Fin n ↦ P) = ∫ d, H d ∂P := by
    have mp := measurePreserving_eval (fun _ : Fin n ↦ P) i
    calc _ = ∫ y, H y ∂(Measure.map _ _) :=
              (integral_map mp.measurable.aemeasurable
                (mp.map_eq.symm ▸ hH.aestronglyMeasurable)).symm
         _ = _ := by rw [mp.map_eq]
  simp [coord, hn', field]

private theorem envelope_integrable (P : Measure D) [IsProbabilityMeasure P] {K C J : ℕ}
    (A : ℝ) {X : D → EuclideanSpace ℝ (Fin K)} (hX : Integrable X P)
    {H : D → ℝ} (hH : Integrable H P) : Integrable (envelope A X H) (drawLaw P C J) :=
  (((((batch_integrable P hX).comp_snd _).sub
    ((batch_integrable P hX).comp_fst _)).norm.const_mul A).add
    ((batch_integrable P hH).comp_snd _)).const_mul _

/-- Conditional on the trained rule, integrate over the actual independent auxiliary
and analysis samples. The spectral term uses the deterministic derivative tail at the
manuscript's logarithmic dictionary degree. -/
theorem expected_envelope (P : Measure D) [IsProbabilityMeasure P]
    {K C J : ℕ} (hC : 0 < C) (hJ : 0 < J) (A : ℝ) (hA : 0 ≤ A)
    (X : D → EuclideanSpace ℝ (Fin K)) (hX : MemLp X 2 P) (H : D → ℝ) (hH : Integrable H P) :
    ∫ s, envelope (C := C) (J := J) A X H s ∂drawLaw P C J ≤
      A * (1 + √(J : ℝ) / √(C : ℝ)) * √(∫ d, ‖X d‖^2 ∂P) + √(J : ℝ) * ∫ d, H d ∂P := by
  let γ := ∫ d, X d ∂P
  let dev (n : ℕ) := fun s : Fin n → D ↦ √(n : ℝ) * ‖batchMean X s - γ‖
  let aux := Measure.pi (fun _ : Fin C ↦ P)
  let obs := Measure.pi (fun _ : Fin J ↦ P)
  have hi (n : ℕ) : Integrable (dev n) (Measure.pi fun _ ↦ P) :=
    ((batch_integrable P (hX.integrable (by norm_num))).sub (integrable_const γ)).norm.const_mul _
  have hc : 0 < √(C : ℝ) := sqrt_pos.mpr (by exact_mod_cast hC)
  let r := √(J : ℝ) / √(C : ℝ)
  have hr : 0 ≤ r := div_nonneg (sqrt_nonneg _) hc.le
  have hrc : r * √(C : ℝ) = √(J : ℝ) := div_mul_cancel₀ _ hc.ne'
  have bound (s : Draw D C J) : envelope A X H s ≤
      A * dev J s.2 + (A*r) * dev C s.1 + √(J : ℝ) * batchMean H s.2 := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (batchMean X s.2) γ (batchMean X s.1)
    rw [norm_sub_rev γ] at ht
    dsimp only [envelope, dev]
    calc _ ≤ √(J : ℝ) * (A * (‖batchMean X s.2 - γ‖ + ‖batchMean X s.1 - γ‖) +
          batchMean H s.2) := by gcongr
         _ = _ := by linear_combination -A * ‖batchMean X s.1 - γ‖ * hrc
  have hi' := envelope_integrable (C := C) (J := J) P A (hX.integrable (by norm_num)) hH
  have h₁ := ((hi J).comp_snd aux).const_mul A
  have h₂ := ((hi C).comp_fst obs).const_mul (A*r)
  have h₃ := ((batch_integrable (n := J) P hH).comp_snd aux).const_mul (√(J : ℝ))
  have hb := integral_mono hi' ((h₁.add h₂).add h₃) bound
  change (∫ s, envelope A X H s ∂aux.prod obs) ≤
    ∫ s, (A*dev J s.2 + (A*r)*dev C s.1 + √(J:ℝ)*batchMean H s.2) ∂aux.prod obs at hb
  have h₁₂ : Integrable (fun s : Draw D C J ↦ A*dev J s.2 + (A*r)*dev C s.1) (aux.prod obs) :=
    h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂] at hb
  simp only [integral_const_mul, integral_fun_snd, integral_fun_fst, probReal_univ, one_smul] at hb
  rw [integral_batchMean P hJ hH] at hb
  have hjb := batch_fluctuation P hJ X hX
  have hcb := batch_fluctuation P hC X hX
  change (∫ s, dev J s ∂obs) ≤ _ at hjb
  change (∫ s, dev C s ∂aux) ≤ _ at hcb
  change _ ≤ A*(1+r)*_ + _
  linarith [mul_le_mul_of_nonneg_left hjb hA,
    mul_le_mul_of_nonneg_left hcb (mul_nonneg hA hr)]


/-- Bound a joint event by an outer training exception and a uniform section bound. -/
theorem split_training {T S : Type*} [MeasurableSpace T] [MeasurableSpace S]
    (μ : Measure T) [IsProbabilityMeasure μ] (ν : Measure S) [IsProbabilityMeasure ν]
    (E : Set (T × S)) (hE : MeasurableSet E) (bad : Set T) (p : ℝ) (hp : 0 ≤ p)
    (hb : ∀ t ∉ bad, ν.real (Prod.mk t ⁻¹' E) ≤ p) :
    (μ.prod ν).real E ≤ μ.real bad + p := by
  let B := toMeasurable μ bad
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hf := Measure.integrable_measure_prodMk_left (μ := μ) (ν := ν) hE (measure_ne_top _ _)
  have hEq : (μ.prod ν).real E = ∫ t, ν.real (Prod.mk t ⁻¹' E) ∂μ := by
    rw [measureReal_def, Measure.prod_apply hE]
    exact (integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)).symm
  have hi : Integrable (B.indicator (fun _ ↦ (1:ℝ))) μ := (integrable_const _).indicator hB
  rw [hEq]
  calc _ ≤ ∫ t, B.indicator (fun _ ↦ (1:ℝ)) t + p ∂μ := by
          apply integral_mono hf (hi.add (integrable_const p))
          intro t
          change ν.real _ ≤ B.indicator (fun _ ↦ (1:ℝ)) t + p
          by_cases ht : t ∈ B
          · rw [indicator_of_mem ht]
            exact (by simp : ν.real (Prod.mk t ⁻¹' E) ≤ 1).trans (by linarith)
          · rw [indicator_of_notMem ht, zero_add]
            exact hb t (fun h ↦ ht (subset_toMeasurable μ bad h))
       _ = _ := by
          rw [integral_add hi (integrable_const p), integral_indicator hB]
          simp [B, measureReal_def]

/-- Training, auxiliary and analysis samples all vary. Only the upper envelope needs
joint measurability. This bounds even the outer probability of the supremum. -/
theorem joint_tail {T Θ : Type*} [MeasurableSpace T] [Nonempty Θ]
    (μ : Measure T) [IsProbabilityMeasure μ] (P : Measure D) [IsProbabilityMeasure P]
    {K C J : ℕ} (hC : 0 < C) (hJ : 0 < J) (A : ℝ) (hA : 0 ≤ A)
    (L : Θ → EuclideanSpace ℝ (Fin K) →L[ℝ] F) (hL : ∀ θ, ‖L θ‖ ≤ A)
    (X : T × D → EuclideanSpace ℝ (Fin K)) (hmX : Measurable X)
    (hX : ∀ t, MemLp (fun d ↦ X (t, d)) 2 P)
    (U : D → Θ → F) (H : D → ℝ) (hmH : Measurable H) (hH : Integrable H P)
    (hU : ∀ d θ, ‖U d θ‖ ≤ H d) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    (μ.prod (drawLaw P C J)).real {w | ε ≤ score L (fun d ↦ X (w.1,d)) U w.2} ≤
      μ.real {t | r < √(∫ d, ‖X (t,d)‖^2 ∂P)} +
      (A * (1 + √(J:ℝ)/√(C:ℝ)) * r + √(J:ℝ) * ∫ d, H d ∂P)/ε := by
  let Y (w : T × Draw D C J) := envelope A (fun d ↦ X (w.1,d)) H w.2
  have hmY : Measurable Y := by unfold Y envelope batchMean; fun_prop
  have hH₀ (d : D) : 0 ≤ H d := (norm_nonneg _).trans (hU d (Classical.arbitrary Θ))
  have hY₀ (w : T × Draw D C J) : 0 ≤ Y w := by
    unfold Y envelope batchMean
    simp only [smul_eq_mul]
    exact mul_nonneg (sqrt_nonneg _) (add_nonneg (mul_nonneg hA (norm_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hH₀ _)))
  apply (measureReal_mono (μ := μ.prod (drawLaw P C J))
    (show {w | ε ≤ score L (fun d ↦ X (w.1,d)) U w.2} ⊆ {w | ε ≤ Y w} from
      fun w hw ↦ hw.trans (score_le_envelope hJ L _ U hL hU w.2))).trans
  apply split_training μ _ _ (measurableSet_le measurable_const hmY) _ _
  · have : 0 ≤ ∫ d, H d ∂P := integral_nonneg (fun d ↦ hH₀ d)
    positivity
  · intro t ht
    have h := mul_meas_ge_le_integral_of_nonneg (μ := drawLaw P C J)
      (ae_of_all _ fun s ↦ hY₀ (t,s))
      (envelope_integrable P A ((hX t).integrable (by norm_num)) hH) ε
    have ht' : √(∫ d, ‖X (t,d)‖^2 ∂P) ≤ r := le_of_not_gt ht
    apply (le_div_iff₀ hε).mpr
    rw [mul_comm]
    exact (h.trans (expected_envelope P hC hJ A hA _ (hX t) H hH)).trans (by gcongr)


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The manuscript's normalized supremum of the gradient of the accumulated residual.
For a vector dictionary φ, its evaluation map at θ is the real linear functional
c ↦ ⟪φ(θ), c⟫. The auxiliary batch contains the exact coefficients. -/
noncomputable def gradientScore {K C J : ℕ} (Θ : Set V)
    (eval : V → EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ) (fit oracle : D → EuclideanSpace ℝ (Fin K))
    (ell : D → V → ℝ) (s : Draw D C J) : ℝ :=
  let offset := batchMean (fun d ↦ fit d - oracle d) s.1
  ⨆ θ : Θ, ‖(√(J : ℝ))⁻¹ • gradient
    (fun η ↦ ∑ j, (eval η (fit (s.2 j) - offset) - ell (s.2 j) η)) θ.val‖

omit [MeasurableSpace D] in
/-- Differentiate the actual learned-minus-exact log likelihood, allowing a
group-dependent constant term in the spectral projection. Riesz duality preserves the norm. -/
theorem gradientScore_eq {K C J : ℕ} (Θ : Set V)
    (eval : V → EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ) (fit oracle : D → EuclideanSpace ℝ (Fin K))
    (ell : D → V → ℝ) (c : D → ℝ) (he : ∀ θ ∈ Θ, DifferentiableAt ℝ eval θ)
    (hl : ∀ d θ, θ ∈ Θ → DifferentiableAt ℝ (ell d) θ) (s : Draw D C J) :
    gradientScore Θ eval fit oracle ell s =
      score (fun θ : Θ ↦ (fderiv ℝ eval θ.val).flip) (fun d ↦ fit d - oracle d)
        (fun d θ ↦ fderiv ℝ (fun η ↦ eval η (oracle d) + c d - ell d η) θ.val) s := by
  unfold gradientScore score
  apply iSup_congr
  intro θ
  let L := (fderiv ℝ eval θ.val).flip
  let offset := batchMean (fun d ↦ fit d - oracle d) s.1
  have de (b : EuclideanSpace ℝ (Fin K)) :
      HasFDerivAt (fun η ↦ eval η b) (L b) θ.val := by
    simpa [L] using (he _ θ.property).hasFDerivAt.clm_apply (hasFDerivAt_const b θ.val)
  have dg (d : D) : HasFDerivAt (fun η ↦ eval η (fit d - offset) - ell d η)
      (L ((fit d - oracle d) - offset) +
        fderiv ℝ (fun η ↦ eval η (oracle d) + c d - ell d η) θ.val) θ.val := by
    have du : HasFDerivAt (fun η ↦ eval η (oracle d) + c d - ell d η)
        (L (oracle d) + 0 - fderiv ℝ (ell d) θ.val) θ.val :=
      ((de (oracle d)).add (hasFDerivAt_const (c d) θ.val)).sub (hl d _ θ.property).hasFDerivAt
    rw [du.fderiv]
    convert (de (fit d - offset)).sub (hl d _ θ.property).hasFDerivAt using 1
    simp only [map_sub, add_zero]
    abel
  have ds := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ dg (s.2 j))).fderiv
  rw [gradient, ds, norm_smul, norm_smul, (InnerProductSpace.toDual ℝ V).symm.norm_map]

/-- Global radial clipping and an L² envelope for the oracle imply the L² prerequisite
for every fixed fit, including outside the truncated training set. -/
theorem clipped_error_memLp (P : Measure D) [IsProbabilityMeasure P] {K : ℕ}
    (fit oracle : D → EuclideanSpace ℝ (Fin K)) (hf : AEStronglyMeasurable fit P)
    (ho : AEStronglyMeasurable oracle P) {G : ℝ} {H : D → ℝ}
    (hg : ∀ d, ‖fit d‖ ≤ G) (hH : MemLp H 2 P) (hb : ∀ d, ‖oracle d‖ ≤ H d) :
    MemLp (fun d ↦ fit d - oracle d) 2 P := by
  have hf' : MemLp fit 2 P := MemLp.of_bound hf G (ae_of_all P hg)
  have ho' := hH.mono' ho (ae_of_all P hb)
  exact hf'.sub ho'

end Camel.CenteredScore
