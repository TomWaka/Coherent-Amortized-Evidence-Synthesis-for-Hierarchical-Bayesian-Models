module

public import CamelVerify.ClusterExperiment
public import CamelVerify.CenteredScore
public import CamelVerify.SpectralTail

/-! Deployment risk for clustered empirical minimization under a truncated simulator law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal

namespace Camel.DeploymentRisk

open ClusterExperiment ClusterConcentration

variable {D A : Type*} [MeasurableSpace D] [MeasurableSpace A] {K : ℕ}

omit [MeasurableSpace D] in
/-- The Gram oracle for actual independent pairs on the physical Chebyshev rectangle.
Its coordinates are the nonconstant Fourier coefficients of the one-group log likelihood. -/
theorem physical_pair_oracle {d : ℕ} (m : ℕ) (lo hi : Fin d → ℝ) (width : ∀ i, lo i < hi i)
    (ell : D → (Fin d → ℝ) → ℝ) :
    let e := Spectral.boxAffine lo hi width
    let ν := (Measure.pi (fun _ : Fin d ↦ Spectral.arcsine)).map e
    let φ := fun i x ↦ Spectral.tensor (Dictionary.index d m i) (e.symm x)
    let X := fun i (z : _ × _) ↦ φ i z.1 - φ i z.2
    let y := fun (w : D × (_ × _)) ↦ ell w.1 w.2.1 - ell w.1 w.2.2
    (∀ w, MemLp (ell w) 2 ν) →
    Projection.gram (ν.prod ν) X = (2 : ℝ) • 1 ∧
      (∀ i, (gram_hermitian (ν.prod ν) X).eigenvalues i = 2) ∧
      ∀ w, oracle (ν.prod ν) X y w = SpectralTail.coefficients d m
        (fun k ↦ ∫ x, Spectral.tensor k (e.symm x) * ell w x ∂ν) := by
  intro e ν φ X y hL
  have mp : MeasurePreserving e (Measure.pi fun _ ↦ Spectral.arcsine) ν := ⟨e.measurable, rfl⟩
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have L2 i : MemLp (φ i) 2 ν := (Spectral.tensor_L2 _).comp_measurePreserving mp.symm
  have zero i : ∫ x, φ i x ∂ν = 0 :=
    (mp.symm.integral_comp' _).trans (Spectral.tensor_centered (Dictionary.index_ne_zero d m i))
  have orth i j : ∫ x, φ i x * φ j x ∂ν = if i = j then 1 else 0 := by
    simpa only [(Dictionary.index_injective d m).eq_iff] using
      Spectral.rectangle_orthogonality lo hi width (Dictionary.index d m i) (Dictionary.index d m j)
  have gram : Projection.gram (ν.prod ν) X = (2 : ℝ) • 1 :=
    (Projection.pair_gram L2 zero orth).trans (by simp [two_smul])
  refine ⟨gram, fun i ↦ ?_, fun w ↦ ?_⟩
  · let h := gram_hermitian (ν.prod ν) X
    let b := h.eigenvectorBasis
    have eqn : (2 : ℝ) • b i = h.eigenvalues i • b i := by
      apply WithLp.ofLp_injective 2
      have action := congrArg (fun M ↦ Matrix.mulVec M (b i).ofLp) gram
      change _ = ((2 : ℝ) • 1 : Matrix _ _ ℝ).mulVec (b i).ofLp at action
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at action
      exact action.symm.trans (h.mulVec_eigenvectorBasis i)
    exact (smul_left_injective ℝ (b.orthonormal.ne_zero i) eqn).symm
  · let c := fun i ↦ ∫ x, φ i x * ell w x ∂ν
    have mom : Projection.moment (ν.prod ν) X (fun z ↦ y (w,z)) = (2 : ℝ) • c := by
      funext i
      simpa [Projection.moment, X, y, zero, c] using Projection.pair_moment (L2 i) (hL w)
    let := invertibleOfNonzero (by norm_num : (2 : ℝ) ≠ 0)
    unfold oracle
    rw [gram, mom, Matrix.inv_smul _ _ (by simp), Matrix.smul_mulVec]
    simp [SpectralTail.coefficients, c, φ, invOf_eq_inv, smul_smul]

/-- Real-valued form of deployment transfer for the squared risks used by the learner. -/
theorem real_risk_transfer (P Q : Measure D) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {S : Set D} (mS : MeasurableSet S) (pS : P S ≠ 0) (ac : cond P S ≪ Q)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (density : (cond P S).rnDeriv Q ≤ᵐ[Q] fun _ ↦ ENNReal.ofReal Λ)
    (loss : D → ℝ) (pos : ∀ w, 0 ≤ loss w) (iP : Integrable loss P) (iQ : Integrable loss Q) :
    ∫ w, loss w ∂P ≤ Λ * (∫ w, loss w ∂Q) + ∫ w in Sᶜ, loss w ∂P := by
  have h := Learning.deployment_transfer P Q mS pS ac _ density (fun w ↦ ENNReal.ofReal (loss w))
  have convertInt (ν : Measure D) (hi : Integrable loss ν) :=
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ pos)
  rw [← convertInt P iP, ← convertInt Q iQ, ← convertInt (P.restrict Sᶜ) iP.integrableOn,
    ← ENNReal.ofReal_mul hΛ, ← ENNReal.ofReal_add (mul_nonneg hΛ (integral_nonneg pos))
      (integral_nonneg pos)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg hΛ (integral_nonneg pos)) (integral_nonneg pos))).mp h

/-- Deploy the actual pairwise clustered ERM, trained on accepted groups in S, on a fresh
untruncated target group. The oracle is the Gram projection on S. Outside S it is evaluated
under the true law. Approximation, the finite internal cover and the tail remain explicit. -/
theorem clustered_deployment {F I : Type*} [Nonempty F] [Fintype I] [Nonempty I]
    (P : Measure D) [IsProbabilityMeasure P] (S : Set D) (mS : MeasurableSet S) (pS : P S ≠ 0)
    (Q : Measure S) [IsProbabilityMeasure Q] (μ : Measure A) [IsProbabilityMeasure μ]
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (ac : cond P S ≪ Q.map Subtype.val)
    (density : (cond P S).rnDeriv (Q.map Subtype.val) ≤ᵐ[Q.map Subtype.val]
      fun _ ↦ ENNReal.ofReal Λ)
    {B Qp : ℕ} (hB : 0 < B) (hQ : 0 < Qp) (X : Fin K → A → ℝ) (mX : ∀ i, Measurable (X i))
    (y : S × A → ℝ) (my : Measurable y) (a : D → Coeff K) (ma : Measurable a)
    (oracleOn : ∀ z : S, a z.val = oracle μ X y z)
    (f : F → D → Coeff K) (mf : ∀ g, Measurable (f g))
    {H M V : ℝ} (hH : 0 ≤ H) (hV : 0 ≤ V) (hMV : V * M ≤ H)
    (bx : ∀ w, ‖(toLp 2 (fun i ↦ X i w) : Coeff K)‖ ≤ V) (by' : ∀ w, |y w| ≤ H)
    (clip : ∀ g z, ‖f g z‖ ≤ M) (ba : ∀ z : S, ‖a z.val‖ ≤ M) (aL2 : MemLp a 2 P)
    {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (eig : ∀ i, l ≤ (gram_hermitian μ X).eigenvalues i ∧ (gram_hermitian μ X).eigenvalues i ≤ u)
    (center : I → F) (cover : ∀ g, ∃ k, ∀ z : S, ‖f g z.val - f (center k) z.val‖ ≤ H / (B * V))
    (fit : (Fin B → S × (Fin Qp → A)) → F) (erm : ∀ s g,
      empiricalLoss (lift (pred X (fun z : S ↦ f (fit s) z.val))) (lift y) s ≤
        empiricalLoss (lift (pred X (fun z : S ↦ f g z.val))) (lift y) s)
    {ε τ δ : ℝ} (hδ : 0 < δ) (approx : ∃ g, ∀ z : S, ‖f g z.val - a z.val‖ ≤ ε)
    (tail : ∀ g, ∫ w in Sᶜ, ‖f g w - a w‖^2 ∂P ≤ τ) :
    let ν := Q.prod (Measure.pi fun _ : Fin Qp ↦ μ)
    (Measure.pi fun _ : Fin B ↦ ν).real {s | Λ * (3 * (u / l) * ε^2 +
      (128*H^2/(l*B)) * log (2*Fintype.card I/δ) + 48*H^2/(l*B)) + τ <
        ∫ w, ‖f (fit s) w - a w‖^2 ∂P} ≤ δ := by
  intro ν
  let loss := fun (g : F) (w : D) ↦ ‖f g w - a w‖^2
  let R := fun g : F ↦ ∫ z : S, loss g z.val ∂Q
  have ml (g) : Measurable (loss g) := ((mf g).sub ma).norm.pow_const 2
  have pos (g z) : 0 ≤ loss g z := sq_nonneg _
  have iP (g) : Integrable (loss g) P := by
    have hf : MemLp (f g) 2 P := MemLp.of_bound (mf g).aestronglyMeasurable M (ae_of_all _ (clip g))
    exact (memLp_two_iff_integrable_sq_norm (hf.sub aL2).aestronglyMeasurable).mp (hf.sub aL2)
  have iQ (g) : Integrable (fun z : S ↦ loss g z.val) Q := by
    apply Integrable.of_bound ((ml g).comp measurable_subtypeVal).aestronglyMeasurable ((M+M)^2)
    apply ae_of_all
    intro z
    change ‖loss g z.val‖ ≤ (M+M)^2
    rw [Real.norm_eq_abs, abs_of_nonneg (pos g z.val)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (clip g z) (ba z))) 2
  have transRisk (g) : ∫ w, loss g w ∂P ≤ Λ * R g + τ := by
    have simInt := (integrable_map_measure (ml g).aestronglyMeasurable
      measurable_subtypeVal.aemeasurable).mpr (iQ g)
    have h := real_risk_transfer P (Q.map Subtype.val) mS pS ac Λ hΛ density
      (loss g) (pos g) (iP g) simInt
    rw [integral_map measurable_subtypeVal.aemeasurable (ml g).aestronglyMeasurable] at h
    exact h.trans (add_le_add le_rfl (tail g))
  obtain ⟨g, hg⟩ := approx
  have best : (⨅ k, R k) ≤ ε^2 := by
    have hb : BddBelow (range R) := ⟨0, by rintro _ ⟨k, rfl⟩; exact integral_nonneg fun z ↦ pos k z⟩
    apply (ciInf_le hb g).trans
    calc _ ≤ ∫ _ : S, ε^2 ∂Q := integral_mono (iQ g) (integrable_const _)
           (fun z ↦ pow_le_pow_left₀ (norm_nonneg _) (hg z) 2)
         _ = _ := by simp
  have h := pairwise_clustered_oracle Q μ hB hQ X mX y my (fun k (z : S) ↦ f k z.val)
    (fun k ↦ (mf k).comp measurable_subtypeVal) hH hV hMV bx by' (fun k z ↦ clip k z.val)
    (fun z ↦ (oracleOn z) ▸ ba z) hl hlu eig center cover fit erm hδ
  simp only [← oracleOn] at h
  refine (measureReal_mono (μ := Measure.pi fun _ : Fin B ↦ ν) ?_).trans h
  intro s hs
  change Λ * _ + τ < ∫ w, loss (fit s) w ∂P at hs
  change 3 * (u/l) * (⨅ k, R k) + _ + _ < R (fit s)
  by_contra! bad
  have ratio : 0 ≤ 3 * (u/l) := mul_nonneg (by norm_num) (div_nonneg (hl.le.trans hlu) hl.le)
  have top : R (fit s) ≤ 3*(u/l)*ε^2 + (128*H^2/(l*B))*log (2*Fintype.card I/δ) +
      48*H^2/(l*B) := bad.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left best ratio)
        le_rfl) le_rfl)
  exact (not_lt_of_ge ((transRisk (fit s)).trans
    (add_le_add (mul_le_mul_of_nonneg_left top hΛ) le_rfl))) hs


/-- The three-term high-probability input to the score theorem from the finite-sample
deployment inequality at Gram matrix 2I, confidence 1/J and the explicit sieve exponents. -/
theorem scheduled_risk {T : Type*} [MeasurableSpace T] (train : Measure T)
    [IsProbabilityMeasure train]
    (risk : T → ℝ) (J N : ℕ) (hJ : 1 < J) (a ℓ β p q : ℝ)
    (Λ H τ C G E F : ℝ) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hE : 0 ≤ E) :
    let x := log (J : ℝ)
    let ε := x ^ (-(a + 3 + ℓ))
    let entropy := log (2 * (N : ℝ) / (J : ℝ)⁻¹)
    Λ ≤ C * x ^ (2*ℓ) → H^2 ≤ G * x^p →
    entropy + 1 ≤ E * x^q * exp (2*√x) → τ ≤ F * x ^ (-β) →
    train.real {w | Λ * (3*ε^2 + 128*H^2/(2*J)*entropy + 48*H^2/(2*J)) + τ < risk w}
      ≤ (J : ℝ)⁻¹ →
    train.real {w | max (3*C) (max F (64*C*G*E)) *
      Rates.oracleRemainder a ℓ β (2*ℓ+p+q) J < risk w} ≤ (J : ℝ)⁻¹ := by
  intro x ε entropy dom envelope net tail bound
  have hj : 0 < (J : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hJ)
  have hx : 0 < x := log_pos (by exact_mod_cast hJ)
  let U := max (3*C) (max F (64*C*G*E))
  let app := x^(2*ℓ) * ε^2
  let rem := x^(2*ℓ+p+q) * exp (2*√x-x)
  have appBound : Λ*(3*ε^2) ≤ (3*C)*app := by
    calc _ ≤ (C*x^(2*ℓ))*(3*ε^2) := mul_le_mul_of_nonneg_right dom (by positivity)
         _ = _ := by dsimp [app]; ring
  have raw : 128*H^2/(2*J)*entropy + 48*H^2/(2*J) ≤ (64*H^2/J)*(entropy+1) := by
    field_simp
    nlinarith [sq_nonneg H]
  have coef : Λ * H^2 ≤ (C*x^(2*ℓ)) * (G*x^p) :=
    mul_le_mul dom envelope (sq_nonneg _) (mul_nonneg hC (rpow_nonneg hx.le _))
  have entBound : Λ*((64*H^2/J)*(entropy+1)) ≤ (64*C*G*E)*rem := calc
    _ ≤ Λ*((64*H^2/J)*(E*x^q*exp (2*√x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left net (by positivity)) hΛ
    _ = (Λ*H^2)*(64/J*(E*x^q*exp (2*√x))) := by ring
    _ ≤ ((C*x^(2*ℓ))*(G*x^p)) * (64/J*(E*x^q*exp (2*√x))) :=
      mul_le_mul_of_nonneg_right coef (by positivity)
    _ = _ := by
      dsimp [rem]
      rw [exp_sub, show exp x = J from exp_log hj, rpow_add hx, rpow_add hx]
      ring
  have total : Λ * (3*ε^2 + 128*H^2/(2*J)*entropy + 48*H^2/(2*J)) + τ ≤
      U * Rates.oracleRemainder a ℓ β (2*ℓ+p+q) J := by
    have e := (mul_le_mul_of_nonneg_left raw hΛ).trans entBound
    have ea : Λ*(3*ε^2) ≤ U*app := appBound.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by dsimp [app]; positivity))
    have eb : Λ*(128*H^2/(2*J)*entropy + 48*H^2/(2*J)) ≤ U*rem := e.trans
      (mul_le_mul_of_nonneg_right ((le_max_right F _).trans (le_max_right _ _))
      (by dsimp [rem]; positivity))
    have ec : τ ≤ U*x^(-β) := tail.trans
      (mul_le_mul_of_nonneg_right ((le_max_left F _).trans (le_max_right _ _))
      (rpow_nonneg hx.le _))
    change _ ≤ U * (app + x^(-β) + rem)
    linarith only [ea, eb, ec]
  exact (measureReal_mono (μ := train) (fun w hw ↦ total.trans_lt hw)).trans bound

end Camel.DeploymentRisk
