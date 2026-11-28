module

public import CamelVerify.MaternDifferential
public import CamelVerify.GaussianFourth
public import CamelVerify.Fisher

/-! Conditional information and strict positivity for the actual joint replicate law. -/
@[expose] public section

open Real Matrix Set MeasureTheory ProbabilityTheory
namespace Camel.MaternFisher
open MaternScoreTail MaternDeployment MaternDifferential

variable {p n N : ℕ}

/-- Covariance of the complete directional scores, including the linear and
quadratic parts, under the centered active response. -/
theorem centered_blocks (K R S : Matrix (Fin n) (Fin n) ℝ) (hk : K.PosDef)
    (hr : R.IsSymm) (hs : S.IsSymm) (b c : Parameter n) :
    covariance (fun y : Parameter n ↦ scoreValue K R b.ofLp y.ofLp)
        (fun y : Parameter n ↦ scoreValue K S c.ofLp y.ofLp) (multivariateGaussian 0 K) =
      b.ofLp ⬝ᵥ (K⁻¹ *ᵥ c.ofLp) + trace (K⁻¹ * R * K⁻¹ * S)/2 := by
  let P := multivariateGaussian (0 : Parameter n) K
  let l := fun (a : Parameter n) ↦ GaussianFourth.proj (WithLp.toLp 2 (K⁻¹ *ᵥ a.ofLp))
  let q := fun (H : Matrix (Fin n) (Fin n) ℝ) (y : Parameter n) ↦
    (y.ofLp ⬝ᵥ ((K⁻¹*H*K⁻¹) *ᵥ y.ofLp) - trace (K⁻¹*H))/2
  have sym : K⁻¹.IsSymm := by simpa [IsSymm] using hk.inv.isHermitian.eq
  have decomp (a : Parameter n) (H : Matrix (Fin n) (Fin n) ℝ) :
      (fun y : Parameter n ↦ scoreValue K H a.ofLp y.ofLp) = l a + q H := by
    funext y
    change _ + _ = inner ℝ (WithLp.toLp 2 (K⁻¹ *ᵥ a.ofLp)) y + _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [sym.dotProduct_mulVec_comm]
  have ml (a : Parameter n) : MemLp (l a) 2 P :=
    IsGaussian.memLp_two_id.const_inner (WithLp.toLp 2 (K⁻¹ *ᵥ a.ofLp))
  have mq (H : Matrix (Fin n) (Fin n) ℝ) : MemLp (q H) 2 P := by
    simpa [q,div_eq_mul_inv,Pi.sub_def] using
      ((GaussianFourth.quadratic_mem K (K⁻¹*H*K⁻¹) hk.posSemidef).sub
        (memLp_const (trace (K⁻¹*H)))).mul_const (2:ℝ)⁻¹
  obtain ⟨ll,_,qq⟩ := GaussianFourth.score_blocks K R S hk hs b c
  have ql := (GaussianFourth.score_blocks K R R hk hr c b).2.1
  rw [decomp,decomp,covariance_add_left (ml b) (mq R) ((ml c).add (mq S)),
    covariance_add_right (ml b) (ml c) (mq S),covariance_add_right (mq R) (ml c) (mq S),
    covariance_comm (q R) (l c)]
  change covariance (l b) (l c) P + covariance (l b) (q S) P +
    (covariance (l c) (q R) P + covariance (q R) (q S) P) = _
  rw [ll,(GaussianFourth.score_blocks K S S hk hs b c).2.1,ql,qq]
  ring

private theorem tangent_sym {L : Type*} [PseudoMetricSpace L] (loc : Fin n → L)
    (z v : Parameter (p + 3)) :
    (tangent (fun i j ↦ sqrt 3 * dist (loc i) (loc j)) z v).IsSymm := by
  ext i j
  simp only [transpose_apply,tangent,dist_comm (loc j) (loc i),eq_comm]

/-- The actual conditional score product on the padded observation space. -/
theorem conditional_blocks {L : Type*} [PseudoMetricSpace L] (hn : n ≤ N) (loc : Fin n → L)
    (X : Parameter p →L[ℝ] Parameter n) (z v w : Parameter (p + 3)) :
    let D := fun i j ↦ sqrt 3 * dist (loc i) (loc j)
    let K := covMat D z
    let R := tangent D z
    let b := fun h ↦ X (beta h)
    let pad := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hn)
    let P := (multivariateGaussian (b z) K).map pad
    let s := fun h y ↦ fderiv ℝ (fun a : Parameter (p + 3) ↦
      groupLogLik loc (active hn y) X a.ofLp) z h
    (Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (D i j * exp (-z (rangeIdx p))))) →
    (∫ y, s v y ∂P) = 0 → (∫ y, s w y ∂P) = 0 →
    (∫ y, s v y * s w y ∂P) = (b v).ofLp ⬝ᵥ (K⁻¹ *ᵥ (b w).ofLp) +
      trace (K⁻¹ * R v * K⁻¹ * R w)/2 := by
  intro D K R b pad P s ps zv zw
  let T := fun y : Parameter n ↦ pad (b z + y)
  have mt : Measurable T := pad.continuous.measurable.comp (measurable_const_add _)
  have law : P = (multivariateGaussian 0 K).map T := by
    dsimp only [P,multivariateGaussian]
    rw [Measure.map_map pad.continuous.measurable (by fun_prop),Measure.map_map mt (by fun_prop)]
    congr 1
    funext y
    simp [T]
  have formula (h y) : s h y = scoreValue K (R h) (b h).ofLp (active hn y-b z).ofLp :=
    group_score loc X (active hn y) z h ps
  have ms (h) : Measurable (s h) := by
    rw [show s h = _ from funext (formula h)]
    dsimp [scoreValue,active,dotProduct,mulVec]; fun_prop
  have push (h) : (s h) ∘ T = fun y : Parameter n ↦ scoreValue K (R h) (b h).ofLp y.ofLp := by
    funext y
    rw [Function.comp_apply,formula]
    have back (a : Parameter n) : active hn (pad a) = a := by
      ext i
      exact (Fin.castLEEmb hn).injective.extend_apply _ _ i
    simp only [T,back,add_sub_cancel_left]
  have cv : covariance (s v) (s w) P = ∫ y, s v y * s w y ∂P := by
    simp [covariance,zv,zw]
  rw [← cv,law,covariance_map (ms v).aestronglyMeasurable (ms w).aestronglyMeasurable
    mt.aemeasurable,push,push]
  exact centered_blocks K (R v) (R w) (cov_pos D z ps) (tangent_sym loc z v)
    (tangent_sym loc z w) (b v) (b w)

/-- Integral and integrability of the conditional information for any two directions.
Both refer to the observed likelihood and its joint design-response law. -/
theorem information_blocks {G L : Type*} [MeasurableSpace G] [PseudoMetricSpace L]
    {sites : Set L} (hc : IsCompact sites)
    (N p : ℕ) (Θ : Set (Parameter (p + 3))) (hcΘ : IsCompact Θ)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ Θ, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          exp (z ⟨p, by omega⟩) * Matern.corr (sqrt 3 * dist (l i) (l j) * exp (-z ⟨p + 1,by omega⟩))) 
    (Q : Measure G) [IsProbabilityMeasure Q] (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (truth : Θ)
    (κ : Θ → Kernel G (Parameter N)) [∀ z, IsMarkovKernel (κ z)]
    (law : ∀ (z : Θ) g, κ z g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z.val ⟨p + 1, by omega⟩) (exp (z.val ⟨p, by omega⟩)) (exp (z.val ⟨p + 2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (obs : ObservedGroup (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1)
      (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1))
    (mX : Measurable (fun g ↦ ‖X g‖))
    (hx : truth.val ∈ interior Θ) :
    let D := fun g (i j : Fin (n g)) ↦ sqrt 3 * dist (loc g i) (loc g j)
    let K := fun g ↦ covMat (D g) truth.val
    let R := fun g ↦ tangent (D g) truth.val
    let b := fun g h ↦ X g (beta h)
    let s := fun (w : G × Parameter N) (v : Parameter (p + 3)) ↦ fderiv ℝ
      (fun a : Parameter (p + 3) ↦ groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) a.ofLp) truth.val v
    ∀ v w : Parameter (p + 3), let J := fun g ↦
      (b g v).ofLp ⬝ᵥ ((K g)⁻¹ *ᵥ (b g w).ofLp) + trace ((K g)⁻¹ * R g v * (K g)⁻¹ * R g w)/2
      Integrable J Q ∧ (∫ d, s d v * s d w ∂(Q ⊗ₘ κ truth)) = ∫ g, J g ∂Q := by
  intro D K R b s v w J
  let f := fun (d : G × Parameter N) (a : Parameter (p + 3)) ↦
    groupLogLik (loc d.1) (active (hn d.1) d.2) (X d.1) a.ofLp
  have mem := (MaternContrast.gp_centered_score hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx).1
  have ms (h : Parameter (p + 3)) : MemLp (fun d ↦ s d h) 2 (Q ⊗ₘ κ truth) := by
    have mh : MemLp (fun d ↦ inner ℝ h (gradient (f d) truth.val)) 2 (Q ⊗ₘ κ truth) := mem.const_inner h
    simpa [inner_gradient_right,f,s] using mh
  let F := fun d ↦ s d v * s d w
  have hi : Integrable F (Q ⊗ₘ κ truth) := (ms v).integrable_mul (ms w)
  have fiber (g : G) : (∫ y, F (g,y) ∂κ truth g) = J g := by
    have cg := MaternContrast.gp_conditional_score_integrable hc N p Θ hcΘ model n hn loc hl X B bX truth κ law obs hx g
    have zero (h : Parameter (p + 3)) : (∫ y, s (g,y) h ∂κ truth g) = 0 := by
      let L := innerSL ℝ h
      calc _ = ∫ y, L (gradient (f (g,y)) truth.val) ∂κ truth g := by simp [L,f,s,inner_gradient_right]
           _ = L (∫ y, gradient (f (g,y)) truth.val ∂κ truth g) := L.integral_comp_comm cg.1
           _ = 0 := by rw [cg.2,map_zero]
    obtain ⟨P,hP,hG,cov⟩ := model _ (hn g) (loc g) (hl g) truth.val truth.property
    let := hP
    have ps := MaternAnalytic.correlation_psd P (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two)
      _ _ (exp_pos _) cov
    have e := conditional_blocks (hn g) (loc g) (X g) truth.val v w ps
    rw [law truth g] at zero ⊢
    exact e (zero v) (zero w)
  have ih := Integrable.integral_compProd (κ := Kernel.const Unit Q)
    (η := Kernel.prodMkLeft Unit (κ truth)) (a := ()) hi
  have intJ : Integrable J Q := by
    simpa only [Kernel.const_apply,Kernel.prodMkLeft_apply,fiber] using ih
  exact ⟨intJ,(Measure.integral_compProd hi).trans (integral_congr_ae (ae_of_all _ fiber))⟩

private theorem gram_pos {E : Type*} [MeasurableSpace E] {d : ℕ} (P : Measure E)
    (s : E → Parameter d) (mem : MemLp s 2 P)
    (positive : ∀ v : Parameter d, v ≠ 0 → 0 < ∫ e, (inner ℝ v (s e))^2 ∂P) :
    (Matrix.of fun i j ↦ ∫ e, s e i * s e j ∂P).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [mul_comm]
  intro x hx
  let v : Parameter d := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  rw [star_trivial]
  have gram := MaternContrast.expected_quadratic_form P (fun e ↦ vecMulVec (s e).ofLp (s e).ofLp)
    (fun i j ↦ (mem.eval_piLp i).integrable_mul (mem.eval_piLp j)) x
  refine (positive v hv).trans_eq ((integral_congr_ae (ae_of_all _ fun e ↦ ?_)).trans gram.symm)
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,vecMulVec_mulVec,dotProduct_smul]
  simp [v,dotProduct_comm x,pow_two]

/-- A3 is the original Loewner bound on the design matrix expectation. A4
only requires positive probability of two distinct positive distances in one
group. Entrywise integrability of the A3 expectation follows in the proof. -/
theorem gp_fisher_posDef {G L : Type*} [MeasurableSpace G] [PseudoMetricSpace L]
    {sites : Set L} (hc : IsCompact sites)
    (N p : ℕ) (Θ : Set (Parameter (p + 3))) (hcΘ : IsCompact Θ)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ Θ, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          exp (z ⟨p, by omega⟩) * Matern.corr (sqrt 3 * dist (l i) (l j) * exp (-z ⟨p + 1,by omega⟩))) 
    (Q : Measure G) [IsProbabilityMeasure Q] (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (truth : Θ)
    (κ : Θ → Kernel G (Parameter N)) [∀ z, IsMarkovKernel (κ z)]
    (law : ∀ (z : Θ) g, κ z g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z.val ⟨p + 1, by omega⟩) (exp (z.val ⟨p, by omega⟩)) (exp (z.val ⟨p + 2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (obs : ObservedGroup (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1)
      (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1))
    (mX : Measurable (fun g ↦ ‖X g‖))
    (hx : truth.val ∈ interior Θ)
    (hA₄ : Q {g | ∃ i j k l, 0 < dist (loc g i) (loc g j) ∧
      dist (loc g i) (loc g j) < dist (loc g k) (loc g l)} ≠ 0) :
    let D := fun g (i j : Fin (n g)) ↦ sqrt 3 * dist (loc g i) (loc g j)
    let K := fun g ↦ covMat (D g) truth.val
    let Xm : (g : G) → Matrix (Fin (n g)) (Fin p) ℝ := fun g i j ↦ X g (EuclideanSpace.single j 1) i
    let M := fun g ↦ (Xm g)ᵀ * (K g)⁻¹ * Xm g
    let f := fun (d : G × Parameter N) (a : Parameter (p + 3)) ↦
      groupLogLik (loc d.1) (active (hn d.1) d.2) (X d.1) a.ofLp
    ∀ a : ℝ, 0 < a → (Matrix.of (fun i j ↦ ∫ g, M g i j ∂Q) - a • 1).PosSemidef →
    (Matrix.of fun i j ↦ ∫ d, gradient (f d) truth.val i * gradient (f d) truth.val j ∂(Q ⊗ₘ κ truth)).PosDef := by
  intro D K Xm M f a ha A3
  let R := fun g ↦ tangent (D g) truth.val
  let b := fun g v ↦ X g (beta v)
  let J := fun v w g ↦ (b g v).ofLp ⬝ᵥ ((K g)⁻¹ *ᵥ (b g w).ofLp) +
    trace ((K g)⁻¹ * R g v * (K g)⁻¹ * R g w)/2
  have blocks := information_blocks hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx
  have jp (v w : Parameter (p + 3)) : Integrable (J v w) Q ∧
      (∫ d, fderiv ℝ (f d) truth.val v * fderiv ℝ (f d) truth.val w ∂(Q ⊗ₘ κ truth)) =
        ∫ g, J v w g ∂Q := blocks v w
  have hK (g) : (K g).PosDef := by
    obtain ⟨P,hP,hG,cov⟩ := model _ (hn g) (loc g) (hl g) truth.val truth.property
    let := hP
    exact cov_pos (D g) truth.val (MaternAnalytic.correlation_psd P (fun i y ↦ y i)
      (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) cov)
  have hi (i j : Fin p) : Integrable (fun g ↦ M g i j) Q := by
    let e := fun k : Fin p ↦ EuclideanSpace.single (Fin.castAdd 3 k) (1:ℝ)
    apply (jp (e i) (e j)).1.congr (ae_of_all _ fun g ↦ ?_)
    simp only [J,b,R,e,beta_basis,tangent_beta_basis,mul_zero,zero_mul,trace_zero,zero_div,add_zero]
    dsimp only [M]
    rw [Matrix.mul_assoc]
    rfl
  have mean := MaternContrast.mean_information_directions Q n X (fun g ↦ (K g)⁻¹) a hi A3
  have mem := (MaternContrast.gp_centered_score hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx).1
  apply gram_pos _ _ mem
  intro v hv
  have ej : (∫ d, (inner ℝ v (gradient (f d) truth.val))^2 ∂(Q ⊗ₘ κ truth)) =
      ∫ g, J v v g ∂Q := by simpa [inner_gradient_right,pow_two] using (jp v v).2
  rw [ej]
  have hm (g) : 0 ≤ (b g v).ofLp ⬝ᵥ ((K g)⁻¹ *ᵥ (b g v).ofLp) := by
    simpa using (hK g).inv.posSemidef.dotProduct_mulVec_nonneg (b g v).ofLp
  have hc (g) := Fisher.covariance_information (K g) (R g v) (hK g)
    (show (R g v).IsHermitian by simpa [IsHermitian,IsSymm] using (tangent_sym (loc g) truth.val v))
  have nonneg (g) : 0 ≤ J v v g := add_nonneg (hm g) (div_nonneg (hc g).1 (by norm_num))
  by_contra! hnpos
  have zero := (integral_eq_zero_iff_of_nonneg nonneg (jp v v).1).mp
    (le_antisymm hnpos (integral_nonneg nonneg))
  have terms : ∀ᵐ g ∂Q, (b g v).ofLp ⬝ᵥ ((K g)⁻¹ *ᵥ (b g v).ofLp) = 0 ∧ R g v = 0 := by
    filter_upwards [zero] with g hg
    change _ + trace ((K g)⁻¹ * R g v * (K g)⁻¹ * R g v)/2 = 0 at hg
    exact ⟨by linarith [(hc g).1,hm g], (hc g).2.mp (by linarith [hm g,(hc g).1])⟩
  have mb := mean (beta v)
  rw [integral_congr_ae (terms.mono fun g h ↦ h.1)] at mb
  simp only [integral_zero] at mb
  have nullβ : beta v = 0 := by
    by_contra ne
    exact (not_lt_of_ge mb) (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr ne)))
  obtain ⟨g,⟨i,j,k,l,h₁,h₂⟩,hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hA₄
    (ae_restrict_of_ae (terms.mono fun _ h ↦ h.2))
  have scale : 0 < sqrt 3 := by positivity
  obtain ⟨hu,hr,ht⟩ := two_distances (D g) truth.val v (fun i ↦ by simp [D])
    (mul_pos scale h₁) (mul_lt_mul_of_pos_left h₂ scale) hg
  apply hv
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · exact congrArg (fun y : Parameter p ↦ y j) nullβ
  · fin_cases j
    · exact hu
    · exact hr
    · exact ht

end Camel.MaternFisher
