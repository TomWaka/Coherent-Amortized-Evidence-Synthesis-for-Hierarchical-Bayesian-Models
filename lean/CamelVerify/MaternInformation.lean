module

public import CamelVerify.InformationIdentity

/-! The second information identity for the actual observed Matérn likelihood. -/
@[expose] public section

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Camel.MaternInformation
open MaternScoreTail MaternAnalytic MaternDeployment

/-- At each admissible design, the mixed second derivative has expectation
equal to minus the product moment of the two actual directional scores. -/
theorem gp_conditional_information {G L : Type*} [MeasurableSpace G] [PseudoMetricSpace L]
    {sites : Set L} (hc : IsCompact sites)
    (N p : ℕ) (Θ : Set (Parameter (p+3))) (hcΘ : IsCompact Θ)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ Θ, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          exp (z ⟨p, by omega⟩) * Matern.corr (sqrt 3 * dist (l i) (l j) * exp (-z ⟨p+1,by omega⟩))) 
    (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (truth : Θ)
    (κ : Θ → Kernel G (Parameter N)) [∀ z, IsMarkovKernel (κ z)]
    (law : ∀ (z : Θ) g, κ z g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z.val ⟨p+1, by omega⟩) (exp (z.val ⟨p, by omega⟩)) (exp (z.val ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (obs : ObservedGroup (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1)
      (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1))
    (hx : truth.val ∈ interior Θ) :
    let f := fun (d : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc d.1) (active (hn d.1) d.2) (X d.1) z.ofLp
    ∀ (g : G) (v w : Parameter (p+3)),
      (∫ y, fderiv ℝ (f (g,y)) truth.val v * fderiv ℝ (f (g,y)) truth.val w ∂κ truth g) =
        -(∫ y, iteratedFDeriv ℝ 2 (f (g,y)) truth.val (Fin.cons v (fun _ ↦ w)) ∂κ truth g) := by
  intro f g v w
  let V := Parameter (p+3)
  let pad := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))
  let base := (volume : Measure (Parameter (n g))).map pad
  have ps (z : Θ) (j : G) : Matrix.PosSemidef (n := Fin (n j)) (fun i k ↦
      Matern.corr (sqrt 3*dist (loc j i) (loc j k)*exp (-z.val ⟨p+1,by omega⟩))) := by
    obtain ⟨P,hP,hG,cov⟩ := model _ (hn j) (loc j) (hl j) z.val z.property
    let := hP
    exact correlation_psd P (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) cov
  have sm (z : Θ) (y : Parameter N) : ContDiffAt ℝ 2 (f (g,y)) z.val :=
    realLogLik_contDiffAt_order 2 _ _ _ _ _ _ _ _ (ps z g)
  have meas (q : ℕ) (dir : Fin q → V) (z : Θ) :
      Measurable (fun y ↦ iteratedFDeriv ℝ q (f (g,y)) z.val dir) := by
    borelize (ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ Parameter (p+3)) ℝ)
    have mj := MaternRegularity.group_derivative_measurable q _ _ _ _ obs z.val (fun d ↦ ps z d.1)
    exact ((ContinuousMultilinearMap.apply ℝ _ ℝ dir).continuous.measurable.comp mj).comp measurable_prodMk_left
  have den (z : Θ) : κ z g = base.withDensity (fun y ↦ ENNReal.ofReal (exp (f (g,y) z.val))) :=
    (law z g).trans (GaussianDensity.padded_density (hn g) (loc g) (X g) z.val (ps z g))
  have cent (z : Θ) (hz : z.val ∈ interior Θ) :
      (∫ y, fderiv ℝ (f (g,y)) z.val w ∂κ z g) = 0 := by
    obtain ⟨hi,zero⟩ := MaternContrast.gp_conditional_score_integrable
      hc N p Θ hcΘ model n hn loc hl X B bX z κ law obs hz g
    have eqn := (innerSL ℝ w).integral_comp_comm hi
    rw [zero,map_zero] at eqn
    simpa [f,innerSL_apply_apply,inner_gradient_right] using eqn
  obtain ⟨_,_,A,_,_,pos,reg⟩ := MaternRegularity.gp_analytic hc N p Θ hcΘ model
  let a := ‖v‖+‖w‖
  let C := 1 + A 1 * a + A 2 * a^2
  let e := fun y : Parameter N ↦ 1+‖y‖^2+‖X g‖^2
  let H := fun y ↦ C * e y
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith [mul_nonneg (pos 1).le ha,mul_nonneg (pos 2).le (sq_nonneg a)]
  have hH (y) : 1 ≤ H y := one_le_mul_of_one_le_of_one_le hC (by dsimp [e]; nlinarith [sq_nonneg ‖y‖,sq_nonneg ‖X g‖])
  have : IsGaussian (κ truth g) := by
    rw [law truth g]
    exact isGaussian_map pad.toContinuousLinearMap
  obtain ⟨b,hb,ib⟩ := IsGaussian.exists_integrable_exp_sq (κ truth g)
  have cp : 0 < C := zero_lt_one.trans_le hC
  have expH : Integrable (fun y ↦ exp (b/C * H y)) (κ truth g) := by
    have eqn (y : Parameter N) : b/C * H y = b*(1+‖X g‖^2) + b*‖y‖^2 := by
      dsimp [H,e]; field_simp; ring
    simp only [eqn,exp_add]
    exact ib.const_mul _
  apply InformationIdentity.directional Θ (fun y ↦ f (g,y)) base (fun z ↦ κ z g)
    truth hx v w H (b/C) (div_pos hb cp) hH expH den sm meas _ cent
  intro z y
  obtain ⟨_,_,_,der⟩ := reg _ (hn g) (loc g) (hl g) (active (hn g) y) (X g)
  have E (q : ℕ) : ‖iteratedFDeriv ℝ q (f (g,y)) z.val‖ ≤ A q*e y :=
    (der q z.val z.property).trans (mul_le_mul_of_nonneg_left (by
      dsimp [e]; linarith [active_sq_le (hn g) y]) (pos q).le)
  have epos : 0 ≤ e y := by dsimp [e]; positivity
  have first (u : V) (hu : ‖u‖ ≤ a) : |fderiv ℝ (f (g,y)) z.val u| ≤ H y := by
    have d := E 1
    rw [norm_iteratedFDeriv_one] at d
    calc _ ≤ ‖fderiv ℝ (f (g,y)) z.val‖*‖u‖ := (fderiv ℝ (f (g,y)) z.val).le_opNorm u
         _ ≤ A 1*e y*a := mul_le_mul d hu (norm_nonneg u) (mul_nonneg (pos 1).le epos)
         _ = (A 1*a)*e y := by ring
         _ ≤ H y := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg (pos 2).le (sq_nonneg a)]) epos
  have nv : ‖v‖ ≤ a := le_add_of_nonneg_right (norm_nonneg w)
  have nw : ‖w‖ ≤ a := le_add_of_nonneg_left (norm_nonneg v)
  refine ⟨first v nv,first w nw,?_⟩
  have dir : ∀ i : Fin 2, ‖Fin.cons (α := fun _ : Fin 2 ↦ V) v (fun _ : Fin 1 ↦ w) i‖ ≤ a := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using nv
    · simpa using nw
  calc _ ≤ ‖iteratedFDeriv ℝ 2 (f (g,y)) z.val‖ * a^2 :=
           (iteratedFDeriv ℝ 2 (f (g,y)) z.val).le_opNorm_mul_pow_of_le ((pi_norm_le_iff_of_nonneg ha).2 dir)
       _ ≤ A 2*e y*a^2 := mul_le_mul_of_nonneg_right (E 2) (sq_nonneg a)
       _ = (A 2*a^2)*e y := by ring
       _ ≤ H y := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg (pos 1).le ha]) epos

/-- On the joint observation law, the negative mean Hessian appearing in
the uniform LAN expansion is exactly the score second-moment bilinear form. -/
theorem gp_information {G L : Type*} [MeasurableSpace G] [PseudoMetricSpace L]
    {sites : Set L} (hc : IsCompact sites)
    (N p : ℕ) (Θ : Set (Parameter (p+3))) (hcΘ : IsCompact Θ)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ Θ, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          exp (z ⟨p, by omega⟩) * Matern.corr (sqrt 3 * dist (l i) (l j) * exp (-z ⟨p+1,by omega⟩))) 
    (Q : Measure G) [IsProbabilityMeasure Q] (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (truth : Θ)
    (κ : Θ → Kernel G (Parameter N)) [∀ z, IsMarkovKernel (κ z)]
    (law : ∀ (z : Θ) g, κ z g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z.val ⟨p+1, by omega⟩) (exp (z.val ⟨p, by omega⟩)) (exp (z.val ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (obs : ObservedGroup (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1)
      (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1))
    (mX : Measurable (fun g ↦ ‖X g‖)) (hx : truth.val ∈ interior Θ) :
    let f := fun (d : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc d.1) (active (hn d.1) d.2) (X d.1) z.ofLp
    let P := Q ⊗ₘ κ truth
    let I := -(∫ d, iteratedFDeriv ℝ 2 (f d) truth.val ∂P)
    ∀ v w : Parameter (p+3), I (Fin.cons v (fun _ ↦ w)) =
      ∫ d, fderiv ℝ (f d) truth.val v * fderiv ℝ (f d) truth.val w ∂P := by
  intro f P I v w
  have := MaternLAN.form_dim p 2
  borelize (ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Parameter (p+3)) ℝ)
  let Hess := fun d ↦ iteratedFDeriv ℝ 2 (f d) truth.val
  let H := fun d : G × Parameter N ↦ 1+‖d.2‖^2+‖X d.1‖^2
  have hi : Integrable H P := (MaternSpectral.gp_envelope Q n hn loc (κ truth) X mX B bX
    (WithLp.toLp 2 (fun j ↦ truth.val (Fin.castAdd 3 j))) (truth.val ⟨p+1,by omega⟩)
    (truth.val ⟨p,by omega⟩) (truth.val ⟨p+2,by omega⟩)
    (fun g ↦ model _ (hn g) (loc g) (hl g) truth.val truth.property) (law truth)).1.integrable (by norm_num)
  have mh : Measurable Hess := MaternRegularity.group_derivative_measurable 2 _ _ _ _ obs truth.val (by
    intro d
    obtain ⟨P',hP,hG,cov⟩ := model _ (hn d.1) (loc d.1) (hl d.1) truth.val truth.property
    let := hP
    exact correlation_psd P' (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) cov)
  obtain ⟨_,_,A,_,_,pos,reg⟩ := MaternRegularity.gp_analytic hc N p Θ hcΘ model
  have iH : Integrable Hess P := (hi.const_mul (A 2)).mono' mh.aestronglyMeasurable (ae_of_all _ fun d ↦ by
    obtain ⟨_,_,_,der⟩ := reg _ (hn d.1) (loc d.1) (hl d.1) (active (hn d.1) d.2) (X d.1)
    apply (der 2 truth.val truth.property).trans (mul_le_mul_of_nonneg_left _ (pos 2).le)
    dsimp [H]; linarith [active_sq_le (hn d.1) d.2])
  have mem := (MaternContrast.gp_centered_score hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx).1
  have ms (u : Parameter (p+3)) : MemLp (fun d ↦ fderiv ℝ (f d) truth.val u) 2 P := by
    have proj : MemLp (fun d ↦ inner ℝ u (gradient (f d) truth.val)) 2 P := mem.const_inner u
    simpa [inner_gradient_right] using proj
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Parameter (p+3)) ℝ (Fin.cons v (fun _ ↦ w))
  change -ev (∫ d, Hess d ∂P) = _
  rw [← ev.integral_comp_comm iH]
  have prodInt : Integrable (fun d ↦ fderiv ℝ (f d) truth.val v * fderiv ℝ (f d) truth.val w) P :=
    (ms v).integrable_mul (ms w)
  rw [Measure.integral_compProd prodInt,Measure.integral_compProd (ev.integrable_comp iH),← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun g ↦
    (gp_conditional_information hc N p Θ hcΘ model n hn loc hl X B bX truth κ law obs hx g v w).symm)

/-- The manuscript's compact-uniform LAN expansion with the score second
moment as quadratic form, on the original varying-size observation law. -/
theorem gp_fisher_lan {Ω G L : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [PseudoMetricSpace L]
    {sites : Set L} (hc : IsCompact sites)
    (N p : ℕ) (Θ : Set (Parameter (p+3))) (hcΘ : IsCompact Θ)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ Θ, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          exp (z ⟨p, by omega⟩) * Matern.corr (sqrt 3 * dist (l i) (l j) * exp (-z ⟨p+1,by omega⟩))) 
    (Q : Measure G) [IsProbabilityMeasure Q] (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (truth : Θ)
    (κ : Θ → Kernel G (Parameter N)) [∀ z, IsMarkovKernel (κ z)]
    (law : ∀ (z : Θ) g, κ z g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z.val ⟨p+1, by omega⟩) (exp (z.val ⟨p, by omega⟩)) (exp (z.val ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (obs : ObservedGroup (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1)
      (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1))
    (mX : Measurable (fun g ↦ ‖X g‖)) (hx : truth.val ∈ interior Θ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℕ → Ω → G × Parameter N)
    (iidLaw : ∀ j, HasLaw (s j) (Q ⊗ₘ κ truth) μ) (ind : ∀ i j, i ≠ j → IndepFun (s i) (s j) μ) :
    let f := fun (d : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc d.1) (active (hn d.1) d.2) (X d.1) z.ofLp
    let ℒ := fun J ω z ↦ ∑ j : Fin J, f (s j.val ω) z
    let Δ := fun (J : ℕ) ω ↦ (√(J:ℝ))⁻¹ • ∑ j : Fin J, fderiv ℝ (f (s j.val ω)) truth.val
    let quadratic := fun v ↦ ∫ d, (fderiv ℝ (f d) truth.val v)^2 ∂(Q ⊗ₘ κ truth)
    ∀ M : ℝ, 0 ≤ M → ∀ᵐ ω ∂μ, Tendsto (fun J ↦ ⨆ h : {h : Parameter (p+3) // ‖h‖ ≤ M},
      |ℒ J ω (truth.val+(√(J:ℝ))⁻¹ • h.val)-ℒ J ω truth.val-Δ J ω h.val+quadratic h.val/2|) atTop (𝓝 0) := by
  intro f ℒ Δ quadratic M hM
  let I := -(∫ d, iteratedFDeriv ℝ 2 (f d) truth.val ∂(Q ⊗ₘ κ truth))
  have e (v : Parameter (p+3)) : I (fun _ ↦ v) = quadratic v := by
    have c : Fin.cons (α := fun _ : Fin 2 ↦ Parameter (p+3)) v (fun _ ↦ v) = fun _ ↦ v := by
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    simpa only [I,quadratic,f,c,sq] using gp_information hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx v v
  have lan := MaternLAN.gp_iid_lan hc N p Θ hcΘ model Q n hn loc hl X B bX truth.val hx (κ truth)
    (law truth) obs mX μ s iidLaw ind M hM
  simpa only [← e] using lan

end Camel.MaternInformation
