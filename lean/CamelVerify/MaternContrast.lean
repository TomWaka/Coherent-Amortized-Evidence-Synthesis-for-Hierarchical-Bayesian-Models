module

public import CamelVerify.MaternLAN
public import CamelVerify.GaussianDensity
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Population contrast and fixed-distance likelihood separation. -/

@[expose] public section

open Real Set MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal Topology

namespace Camel.MaternContrast

/-- KL contrast for a normalized measurable likelihood ratio, including strictness
and finiteness under the stipulated first moment of the log ratio. -/
theorem likelihood_kl {D : Type*} [MeasurableSpace D] (P Q : Measure D)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : D → ℝ) (mf : Measurable f)
    (hf : Integrable f P) (ratio : P = Q.withDensity (fun w ↦ ENNReal.ofReal (exp (-f w)))) :
    (∫ w, f w ∂P) = -(klDiv P Q).toReal ∧ klDiv P Q ≠ ∞ ∧
      ((∫ w, f w ∂P) < 0 ↔ P ≠ Q) := by
  have ac : P ≪ Q := ratio ▸ withDensity_absolutelyContinuous _ _
  have m : Measurable (fun w ↦ ENNReal.ofReal (exp (-f w))) := mf.neg.exp.ennreal_ofReal
  have rn := Measure.rnDeriv_withDensity Q m
  rw [← ratio] at rn
  have eqn : llr P Q =ᵐ[P] fun w ↦ -f w := by
    filter_upwards [ac.ae_le rn] with w hw
    simp [llr,hw,ENNReal.toReal_ofReal (exp_nonneg _)]
  have hi : Integrable (llr P Q) P := hf.neg.congr eqn.symm
  have fin := klDiv_ne_top ac hi
  have id := toReal_klDiv_of_measure_eq ac (by simp)
  rw [integral_congr_ae eqn,integral_neg] at id
  refine ⟨by linarith,fin,?_⟩
  rw [show (∫ w, f w ∂P) = -(klDiv P Q).toReal by linarith,neg_lt_zero,ENNReal.toReal_pos_iff]
  simp [lt_top_iff_ne_top,fin,pos_iff_ne_zero,klDiv_eq_zero_iff]

/-- Change of density on a size stratum needs no common Lebesgue measure across
strata. A common design law then transports the likelihood ratio to the joint law. -/
theorem stratum_contrast {G Y : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    (Q : Measure G) [IsProbabilityMeasure Q] (κ η : Kernel G Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (base : G → Measure Y) (l₀ l : G × Y → ℝ) (m₀ : Measurable l₀) (m : Measurable l)
    (density₀ : ∀ g, κ g = (base g).withDensity (fun y ↦ ENNReal.ofReal (exp (l₀ (g,y)))))
    (density : ∀ g, η g = (base g).withDensity (fun y ↦ ENNReal.ofReal (exp (l (g,y)))))
    (hi : Integrable (fun w ↦ l w - l₀ w) (Q ⊗ₘ κ)) :
    let P := Q ⊗ₘ κ
    let P' := Q ⊗ₘ η
    (∫ w, l w-l₀ w ∂P) = -(∫ g, (klDiv (κ g) (η g)).toReal ∂Q) ∧
      ((∫ w, l w-l₀ w ∂P) < 0 ↔ P ≠ P') := by
  intro P P'
  let f := fun w ↦ l w-l₀ w
  let r := fun g y ↦ ENNReal.ofReal (exp (-f (g,y)))
  have mf : Measurable f := m.sub m₀
  have mr : Measurable (Function.uncurry r) := mf.neg.exp.ennreal_ofReal
  have e (g : G) : κ g = (η g).withDensity (r g) := by
    have ml : Measurable (fun y ↦ ENNReal.ofReal (exp (l (g,y)))) := (m.comp measurable_prodMk_left).exp.ennreal_ofReal
    have mr' : Measurable (r g) := mr.comp measurable_prodMk_left
    rw [density₀ g,density g,← withDensity_mul _ ml mr']
    congr 1
    funext y
    simp only [Pi.mul_apply,r,← ENNReal.ofReal_mul (exp_nonneg _),← exp_add,f]
    ring_nf
  have ker : η.withDensity r = κ := by
    ext1 g
    rw [Kernel.withDensity_apply _ mr,e g]
  have : IsSFiniteKernel (η.withDensity r) := ker ▸ inferInstance
  have joint : P = P'.withDensity (fun w ↦ ENNReal.ofReal (exp (-f w))) := by
    change Q ⊗ₘ κ = _
    rw [← ker,Measure.compProd_withDensity mr]
  have global := likelihood_kl P P' f mf hi joint
  refine ⟨?_,global.2.2⟩
  have fiber := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
  rw [Measure.integral_compProd hi,← integral_neg]
  apply integral_congr_ae
  filter_upwards [fiber.1] with g hg
  exact (likelihood_kl (κ g) (η g) _ (mf.comp measurable_prodMk_left) hg (e g)).1

/-- Compactness turns a strict population maximizer into the manuscript's
negative gap. A quarter-gap uniform error yields half-gap empirical separation. -/
theorem remote_separation {T : Type*} [MetricSpace T] [CompactSpace T] (x : T) (m : T → ℝ)
    (cm : Continuous m) (strict : ∀ z, z ≠ x → m z < m x) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ (∀ z, ε ≤ dist z x → m z-m x ≤ -γ) ∧
      ∀ f : T → ℝ, (∀ z, |f z-m z| ≤ γ/4) → ∀ z, ε ≤ dist z x → f z-f x ≤ -γ/2 := by
  let S := {z : T | ε ≤ dist z x}
  have compact : IsCompact S := (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  suffices h : ∃ γ : ℝ, 0 < γ ∧ ∀ z ∈ S, m z-m x ≤ -γ by
    obtain ⟨γ,hγ,b⟩ := h
    refine ⟨γ,hγ,b,?_⟩
    intro f hf z hz
    linarith [(abs_le.mp (hf z)).2,(abs_le.mp (hf x)).1,b z hz]
  by_cases h : S.Nonempty
  · obtain ⟨z,hz,b⟩ := compact.exists_isMaxOn h cm.continuousOn
    have ne : z ≠ x := by rintro rfl; exact hε.not_ge (by simpa [S] using hz)
    exact ⟨m x-m z,sub_pos.mpr (strict _ ne),fun w hw ↦ by have hle : m w ≤ m z := b hw; linarith⟩
  · exact ⟨1,zero_lt_one,fun z hz ↦ (h ⟨z,hz⟩).elim⟩

open MaternAnalytic MaternScoreTail MaternDeployment

/-- Evaluating a matrix expectation in a fixed direction commutes with the
finite coordinate sums. This relates the matrix and directional formulations of A3. -/
theorem expected_quadratic_form {G : Type*} [MeasurableSpace G] (Q : Measure G) {p : ℕ}
    (M : G → Matrix (Fin p) (Fin p) ℝ) (hi : ∀ i j, Integrable (fun g ↦ M g i j) Q) (v : Fin p → ℝ) :
    v ⬝ᵥ ((fun i j ↦ ∫ g, M g i j ∂Q) *ᵥ v) = ∫ g, v ⬝ᵥ (M g *ᵥ v) ∂Q := by
  simp_rw [dot_mulVec_eq_sum_sum]
  have term (i j : Fin p) : Integrable (fun g ↦ v i * M g i j * v j) Q :=
    ((hi i j).const_mul _).mul_const _
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ term i j]
  simp_rw [integral_finsetSum _ fun i _ ↦ term i _,integral_mul_const,integral_const_mul]
  exact dot_mulVec_eq_sum_sum _ _ _

/-- The pointwise regression mean-block quadratic form for any group size. -/
theorem design_quadratic_form {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin p → ℝ) : v ⬝ᵥ ((Xᵀ * W * X) *ᵥ v) = (X *ᵥ v) ⬝ᵥ (W *ᵥ (X *ᵥ v)) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

/-- The physical design entries act on coefficient coordinates by matrix
multiplication, including zero rows or zero predictors. -/
theorem design_apply {n p : ℕ} (X : Parameter p →L[ℝ] Parameter n) (v : Parameter p) :
    (X v).ofLp = (fun i j ↦ X (EuclideanSpace.single j 1) i) *ᵥ v.ofLp := by
  have eqn : v = ∑ j, v j • EuclideanSpace.single j (1:ℝ) := by ext i; simp [Pi.single_apply]
  ext i
  conv_lhs => rw [eqn,map_sum]
  simp [mulVec,dotProduct,mul_comm]

/-- The matrix-expectation Loewner lower bound A3 gives precisely the integrated
directional inequality used in identification. The entries have finite first
moments in the usual matrix expectation. -/
theorem mean_information_directions {G : Type*} [MeasurableSpace G] (Q : Measure G)
    {p : ℕ} (n : G → ℕ) (X : (g : G) → Parameter p →L[ℝ] Parameter (n g))
    (W : (g : G) → Matrix (Fin (n g)) (Fin (n g)) ℝ) (a : ℝ) :
    let Xm : (g : G) → Matrix (Fin (n g)) (Fin p) ℝ := fun g i j ↦ X g (EuclideanSpace.single j 1) i
    let M := fun g ↦ (Matrix.transpose (Xm g)) * W g * Xm g
    (∀ i j, Integrable (fun g ↦ M g i j) Q) →
    (Matrix.PosSemidef (Matrix.of (fun i j ↦ ∫ g, M g i j ∂Q) - a • (1 : Matrix (Fin p) (Fin p) ℝ))) →
    ∀ v : Parameter p, a*‖v‖^2 ≤ ∫ g, (X g v).ofLp ⬝ᵥ (W g *ᵥ (X g v).ofLp) ∂Q := by
  intro Xm M hi lower v
  have nv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct,pow_two]
  have h := lower.dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,nv,smul_eq_mul,
    sub_nonneg] at h
  apply (h.trans_eq (expected_quadratic_form Q M hi v.ofLp)).trans_eq
  apply integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  rw [design_apply (X g) v]
  exact design_quadratic_form (Xm g) (W g) v.ofLp

/-- The A3 mean-block inequality in each direction and A4 identify all physical
coordinates from equality of the observed joint laws. -/
theorem gp_joint_identifies {G L : Type*} [MeasurableSpace G] [PseudoMetricSpace L]
    {sites : Set L} 
    (N p : ℕ) (Θ : Set (Parameter (p+3))) 
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ Θ, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          exp (z ⟨p, by omega⟩) * Matern.corr (sqrt 3 * dist (l i) (l j) * exp (-z ⟨p+1,by omega⟩))) 
    (Q : Measure G) [IsProbabilityMeasure Q] (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) 
    (truth : Θ)
    (κ : Θ → Kernel G (Parameter N)) [∀ z, IsMarkovKernel (κ z)]
    (law : ∀ (z : Θ) g, κ z g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z.val ⟨p+1, by omega⟩) (exp (z.val ⟨p, by omega⟩)) (exp (z.val ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (hA₄ : Q {g | ∃ i j k l, 0 < dist (loc g i) (loc g j) ∧
        dist (loc g i) (loc g j) < dist (loc g k) (loc g l)} ≠ 0) :
    let D := fun g (i j : Fin (n g)) ↦ sqrt 3 * dist (loc g i) (loc g j)
    let K := fun (z : Θ) g ↦ Identification.covariance (D g) (z.val ⟨p+1,by omega⟩)
      (exp (z.val ⟨p,by omega⟩)) (exp (z.val ⟨p+2,by omega⟩))
    ∀ a : ℝ, 0 < a → (∀ v : Parameter p, a*‖v‖^2 ≤ ∫ g,
      (X g v).ofLp ⬝ᵥ ((K truth g)⁻¹ *ᵥ (X g v).ofLp) ∂Q) →
      ∀ z : Θ, Q ⊗ₘ κ truth = Q ⊗ₘ κ z → z = truth := by
  intro D K a ha mean z equal
  let β := fun z : Θ ↦ WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))
  let pad := fun g ↦ LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))
  have ps (z : Θ) g : (K z g).PosSemidef := by
    let R : Matrix (Fin (n g)) (Fin (n g)) ℝ := fun i j ↦ Matern.corr (D g i j * exp (-z.val ⟨p+1,by omega⟩))
    obtain ⟨M,hM,hG,cov⟩ := model _ (hn g) (loc g) (hl g) z.val z.property
    let := hM
    have rp : R.PosSemidef := correlation_psd M (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) cov
    have eqn : K z g = exp (z.val ⟨p,by omega⟩) • R + exp (z.val ⟨p+2,by omega⟩) • 1 := by
      ext i j
      change _ + (if i=j then _ else _) = _ * R i j + _ * (1 : Matrix _ _ ℝ) i j
      by_cases h : i=j <;> simp [Matrix.one_apply,h,R]
    rw [eqn]
    exact (rp.smul (exp_nonneg _)).add (Matrix.PosSemidef.one.smul (exp_nonneg _))
  have pairs := Identification.conditional_parameters Q (κ truth) (κ z) n
    (fun g ↦ pad g) (fun g ↦ (pad g).isometry.isClosedEmbedding.measurableEmbedding)
    (fun g ↦ X g (β truth)) (fun g ↦ X g (β z)) (K truth) (K z)
    (ps truth) (ps z) (law truth) (law z) equal
  have off : Q {g | ∃ i j k l, 0 < D g i j ∧ D g i j < D g k l} ≠ 0 := by
    simpa [D,show (0:ℝ) < sqrt 3 by positivity] using hA₄
  obtain ⟨sr,su,st⟩ := Identification.random_design_covariance Q n D (fun _ _ ↦ by simp [D])
    (exp_pos _) (exp_pos _) off (pairs.mono fun _ h ↦ h.2)
  let v := β truth-β z
  have vanish : (fun g ↦ (X g v).ofLp ⬝ᵥ ((K truth g)⁻¹ *ᵥ (X g v).ofLp)) =ᵐ[Q] 0 := by
    filter_upwards [pairs] with g hg
    simp [v,map_sub,hg.1]
  have est := mean v
  rw [integral_congr_ae vanish] at est
  change a*‖v‖^2 ≤ ∫ _ : G, (0:ℝ) ∂Q at est
  rw [integral_zero] at est
  have vz : v = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt fun h ↦
    (not_lt_of_ge est) (mul_pos ha (sq_pos_of_pos h))) (norm_nonneg _))
  have eqβ : β truth = β z := sub_eq_zero.mp vz
  apply Subtype.ext
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · exact (congrArg (fun y : Parameter p ↦ y j) eqβ).symm
  · fin_cases j
    · exact (exp_injective su).symm
    · exact sr.symm
    · exact (exp_injective st).symm

/-- The conditional KL contrast for the actual Gaussian Matérn experiment with
random group sizes. The contrast is strictly negative exactly when the two joint
replicate laws differ. -/
theorem gp_population_contrast {G L : Type*} [MeasurableSpace G] [PseudoMetricSpace L]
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
    (mX : Measurable (fun g ↦ ‖X g‖))
    :
    let ell := fun (z : Θ) (w : G × Parameter N) ↦
      groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.val.ofLp
    let P := fun z ↦ Q ⊗ₘ κ z
    ∀ z : Θ, Integrable (ell z) (P truth) ∧ (∫ w, ell z w - ell truth w ∂P truth) =
        -(∫ g, (klDiv (κ truth g) (κ z g)).toReal ∂Q) ∧
      ((∫ w, ell z w - ell truth w ∂P truth) < 0 ↔ P truth ≠ P z) := by
  intro ell P
  let H := fun w : G × Parameter N ↦ 1+‖w.2‖^2+‖X w.1‖^2
  have hH : Integrable H (P truth) := (MaternSpectral.gp_envelope Q n hn loc (κ truth) X mX B bX
    (WithLp.toLp 2 (fun j ↦ truth.val (Fin.castAdd 3 j))) (truth.val ⟨p+1,by omega⟩)
    (truth.val ⟨p,by omega⟩) (truth.val ⟨p+2,by omega⟩)
    (fun g ↦ model _ (hn g) (loc g) (hl g) truth.val truth.property) (law truth)).1.integrable (by norm_num)
  have ps (z : Θ) (g : G) : Matrix.PosSemidef (n := Fin (n g)) (fun i j ↦
      Matern.corr (sqrt 3*dist (loc g i) (loc g j)*exp (-z.val ⟨p+1,by omega⟩))) := by
    obtain ⟨P',hP,hG,cov⟩ := model _ (hn g) (loc g) (hl g) z.val z.property
    let := hP
    exact correlation_psd P' (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) cov
  borelize (ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ Parameter (p+3)) ℝ)
  have m (z : Θ) : Measurable (ell z) := by
    have m0 := MaternRegularity.group_derivative_measurable 0 _ _ _ _ obs z.val (fun w ↦ ps z w.1)
    have ev := (continuousMultilinearCurryFin0 ℝ (Parameter (p+3)) ℝ).continuous.measurable.comp m0
    simpa only [Function.comp_def,continuousMultilinearCurryFin0_apply,iteratedFDeriv_zero_apply] using ev
  obtain ⟨_,_,A,_,_,pos,reg⟩ := MaternRegularity.gp_analytic hc N p Θ hcΘ model
  have il (z : Θ) : Integrable (ell z) (P truth) := (hH.const_mul (A 0)).mono'
    (m z).aestronglyMeasurable (ae_of_all _ fun w ↦ by
      obtain ⟨_,_,_,der⟩ := reg _ (hn w.1) (loc w.1) (hl w.1) (active (hn w.1) w.2) (X w.1)
      have d := der 0 z.val z.property
      rw [norm_iteratedFDeriv_zero] at d
      apply d.trans (mul_le_mul_of_nonneg_left _ (pos 0).le)
      dsimp [H]
      linarith [active_sq_le (hn w.1) w.2])
  let base := fun g ↦ (volume : Measure (Parameter (n g))).map
    (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g)))
  have den (z : Θ) (g : G) : κ z g = (base g).withDensity
      (fun y ↦ ENNReal.ofReal (exp (ell z (g,y)))) :=
    (law z g).trans (GaussianDensity.padded_density (hn g) (loc g) (X g) z.val (ps z g))
  intro z
  refine ⟨il z,?_⟩
  exact stratum_contrast Q (κ truth) (κ z) base (ell truth) (ell z) (m truth) (m z)
    (den truth) (den z) ((il z).sub (il truth))

/-- Fixed-distance exponential separation for the actual likelihood on a common iid
sequence, under the directional A3 mean information bound and design event A4. -/
theorem gp_remote_likelihood {Ω G L : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [PseudoMetricSpace L]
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
    (mX : Measurable (fun g ↦ ‖X g‖))
    (hA₄ : Q {g | ∃ i j k l, 0 < dist (loc g i) (loc g j) ∧
        dist (loc g i) (loc g j) < dist (loc g k) (loc g l)} ≠ 0)
    (hx : truth.val ∈ interior Θ) (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℕ → Ω → G × Parameter N)
    (iid : ∀ j, HasLaw (s j) (Q ⊗ₘ κ truth) μ) (ind : ∀ i j, i ≠ j → IndepFun (s i) (s j) μ) :
    let D := fun g (i j : Fin (n g)) ↦ sqrt 3 * dist (loc g i) (loc g j)
    let K := fun (z : Θ) g ↦ Identification.covariance (D g) (z.val ⟨p+1,by omega⟩)
      (exp (z.val ⟨p,by omega⟩)) (exp (z.val ⟨p+2,by omega⟩))
    ∀ a : ℝ, 0 < a → (∀ v : Parameter p, a*‖v‖^2 ≤ ∫ g,
      (X g v).ofLp ⬝ᵥ ((K truth g)⁻¹ *ᵥ (X g v).ofLp) ∂Q) →
    let ell := fun (w : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.ofLp
    let ℒ := fun (J : ℕ) ω z ↦ ∑ j : Fin J, ell (s j.val ω) z
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop,
      ∀ z : Θ, ε ≤ dist z.val truth.val → ℒ J ω z.val - ℒ J ω truth.val ≤ -c*(J:ℝ) := by
  intro D K a ha hA ell ℒ ε hε
  let : CompactSpace Θ := isCompact_iff_compactSpace.mp hcΘ
  let P := Q ⊗ₘ κ truth
  let m := fun z : Θ ↦ ∫ w, ell w z.val ∂P
  let b := fun w z ↦ iteratedFDeriv ℝ 0 (ell w) z
  let e := continuousMultilinearCurryFin0 ℝ (Parameter (p+3)) ℝ
  have value (w : G × Parameter N) (z : Parameter (p+3)) : e (b w z) = ell w z := by
    simp [e,b,continuousMultilinearCurryFin0_apply]
  have integral (z : Θ) : e (∫ w, b w z.val ∂P) = m z := by
    calc _ = ∫ w, e (b w z.val) ∂P := (e.toContinuousLinearEquiv.integral_comp_comm (fun w ↦ b w z.val)).symm
         _ = _ := integral_congr_ae (ae_of_all _ fun w ↦ value w z.val)
  obtain ⟨cont,lim⟩ := MaternLAN.gp_uniform_laws hc N p Θ hcΘ model Q n hn loc hl X B bX truth.val hx
    (κ truth) (law truth) obs mX μ s iid ind 0
  have cm : Continuous m := by
    convert e.continuous.comp cont using 1
    exact funext fun z ↦ (integral z).symm
  have kl := gp_population_contrast hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX
  have ident := gp_joint_identifies N p Θ model Q n hn loc hl X truth κ law hA₄ a ha hA
  have strict (z : Θ) (ne : z ≠ truth) : m z < m truth := by
    have h := (kl z).2.2.mpr (fun eqn ↦ ne (ident z eqn))
    rw [integral_sub (kl z).1 (kl truth).1] at h
    exact sub_neg.mp h
  obtain ⟨γ,hγ,_,sep⟩ := remote_separation truth m cm strict ε hε
  refine ⟨γ/2,half_pos hγ,?_⟩
  filter_upwards [lim] with ω hω
  filter_upwards [(tendsto_order.mp hω).2 (γ/4) (by positivity),eventually_gt_atTop (0:ℕ)] with J hJ hj
  let err := fun z : Θ ↦ (J:ℝ)⁻¹ • ∑ j : Fin J, b (s j.val ω) z.val - ∫ w, b w z.val ∂P
  have avg (z : Θ) : e (err z) = (J:ℝ)⁻¹ * ℒ J ω z.val - m z := by
    simp only [err,map_sub,map_smul,map_sum,value,integral,smul_eq_mul,ℒ]
  have bounded : BddAbove (Set.range fun z : Θ ↦ ‖err z‖) := by
    have cb (w : G × Parameter N) : Continuous (fun z : Θ ↦ b w z.val) :=
      continuous_iff_continuousAt.mpr (fun z ↦ by
        obtain ⟨P',hp,hG,cov⟩ := model _ (hn w.1) (loc w.1) (hl w.1) z.val z.property
        let := hp
        have reg : ContDiffAt ℝ 0 (ell w) z.val := realLogLik_contDiffAt_order 0 _ _ _ _ _ _ _ _
          (correlation_psd P' (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) cov)
        exact (reg.continuousAt_iteratedFDeriv (k := 0) le_rfl).comp continuousAt_subtypeVal)
    have cs : Continuous (fun z : Θ ↦ ∑ j : Fin J, b (s j.val ω) z.val) :=
      continuous_finsetSum _ fun (j : Fin J) _ ↦ cb (s j.val ω)
    have cerr : Continuous err := by
      have cc : Continuous (fun z : Θ ↦ ∫ w, b w z.val ∂P) := cont
      exact (cs.const_smul ((J:ℝ)⁻¹)).sub cc
    exact (isCompact_range cerr.norm).bddAbove
  have bound (z : Θ) : |(J:ℝ)⁻¹ * ℒ J ω z.val - m z| ≤ γ/4 := by
    rw [← Real.norm_eq_abs,← avg,e.norm_map]
    exact (le_ciSup bounded z).trans hJ.le
  intro z hz
  have est := sep (fun z ↦ (J:ℝ)⁻¹ * ℒ J ω z.val) bound z hz
  have jpos : 0 < (J:ℝ) := by exact_mod_cast hj
  rw [← mul_sub] at est
  have out := mul_le_mul_of_nonneg_left est jpos.le
  rwa [← mul_assoc,mul_inv_cancel₀ jpos.ne',one_mul,mul_comm (J:ℝ),neg_div] at out

/-- The actual Matérn score has mean zero and a finite second moment. Domination
allows differentiation of the expected log likelihood at its interior maximum. -/
theorem gp_centered_score {G L : Type*} [MeasurableSpace G] [PseudoMetricSpace L]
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
    (mX : Measurable (fun g ↦ ‖X g‖))
    (hx : truth.val ∈ interior Θ) :
    let f := fun (w : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.ofLp
    let P := Q ⊗ₘ κ truth
    MemLp (fun w ↦ gradient (f w) truth.val) 2 P ∧
      (∫ w, gradient (f w) truth.val ∂P) = 0 := by
  intro f P
  let H := fun w : G × Parameter N ↦ 1+‖w.2‖^2+‖X w.1‖^2
  have hH : MemLp H 2 P := (MaternSpectral.gp_envelope Q n hn loc (κ truth) X mX B bX
    (WithLp.toLp 2 (fun j ↦ truth.val (Fin.castAdd 3 j))) (truth.val ⟨p+1,by omega⟩)
    (truth.val ⟨p,by omega⟩) (truth.val ⟨p+2,by omega⟩)
    (fun g ↦ model _ (hn g) (loc g) (hl g) truth.val truth.property) (law truth)).1
  have ps (z : Θ) (g : G) : Matrix.PosSemidef (n := Fin (n g)) (fun i j ↦
      Matern.corr (sqrt 3*dist (loc g i) (loc g j)*exp (-z.val ⟨p+1,by omega⟩))) := by
    obtain ⟨P',hP,hG,cov⟩ := model _ (hn g) (loc g) (hl g) z.val z.property
    let := hP
    exact correlation_psd P' (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) cov
  have kl := gp_population_contrast hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX
  let df := fun (z : Parameter (p+3)) w ↦ fderiv ℝ (f w) z
  let e := continuousMultilinearCurryFin1 ℝ (Parameter (p+3)) ℝ
  borelize (ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ Parameter (p+3)) ℝ)
  borelize (Parameter (p+3) →L[ℝ] ℝ)
  have curry (z w) : e (iteratedFDeriv ℝ 1 (f w) z) = df z w := by
    ext v
    simp [e,df,continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
  have md (z : Θ) : Measurable (df z.val) := by
    have m := MaternRegularity.group_derivative_measurable 1 _ _ _ _ obs z.val (fun w ↦ ps z w.1)
    change Measurable (fun w ↦ iteratedFDeriv ℝ 1 (f w) z.val) at m
    convert e.continuous.measurable.comp m using 1
    exact funext fun w ↦ (curry z.val w).symm
  obtain ⟨_,_,A,_,_,pos,reg⟩ := MaternRegularity.gp_analytic hc N p Θ hcΘ model
  have env (w : G × Parameter N) (z : Θ) : ‖df z.val w‖ ≤ A 1*H w := by
    obtain ⟨_,_,_,d⟩ := reg _ (hn w.1) (loc w.1) (hl w.1) (active (hn w.1) w.2) (X w.1)
    have b := d 1 z.val z.property
    rw [norm_iteratedFDeriv_one] at b
    apply b.trans (mul_le_mul_of_nonneg_left _ (pos 1).le)
    dsimp [H]
    linarith [active_sq_le (hn w.1) w.2]
  have deriv (w : G × Parameter N) (z : Θ) : HasFDerivAt (f w) (df z.val w) z.val := by
    have d : ContDiffAt ℝ 1 (f w) z.val := realLogLik_contDiffAt_order 1 _ _ _ _ _ _ _ _ (ps z w.1)
    exact (d.differentiableAt (by simp)).hasFDerivAt
  have nh := mem_interior_iff_mem_nhds.mp hx
  have inside : ∀ᶠ z in 𝓝 truth.val, z ∈ Θ := nh
  have differentiated := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := P)
    (F := fun z w ↦ f w z) (F' := df) nh (inside.mono fun z hz ↦ (kl ⟨z,hz⟩).1.aestronglyMeasurable)
    (kl truth).1 (md truth).aestronglyMeasurable
    (ae_of_all _ fun w z hz ↦ env w ⟨z,hz⟩) ((hH.integrable (by norm_num)).const_mul (A 1))
    (ae_of_all _ fun w z hz ↦ deriv w ⟨z,hz⟩)
  have maxAt : IsLocalMax (fun z ↦ ∫ w, f w z ∂P) truth.val := by
    apply inside.mono
    intro z hz
    let θ : Θ := ⟨z,hz⟩
    have id := (kl θ).2.1
    rw [integral_sub (kl θ).1 (kl truth).1] at id
    exact sub_nonpos.mp (id.le.trans (neg_nonpos.mpr (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)))
  have zero : (∫ w, df truth.val w ∂P) = 0 := differentiated.fderiv.symm.trans maxAt.fderiv_eq_zero
  let riesz := (InnerProductSpace.toDual ℝ (Parameter (p+3))).symm
  have mem : MemLp (df truth.val) 2 P := (hH.const_mul (A 1)).mono' (md truth).aestronglyMeasurable
    (ae_of_all _ fun w ↦ env w truth)
  refine ⟨mem.mono (riesz.continuous.measurable.comp (md truth)).aestronglyMeasurable
    (ae_of_all _ fun w ↦ (riesz.norm_map (df truth.val w)).le),?_⟩
  change (∫ w, riesz (df truth.val w) ∂P) = 0
  exact (riesz.toContinuousLinearEquiv.integral_comp_comm _).trans (by rw [zero,map_zero])

/-- Fix the design in the Gaussian experiment to obtain the conditional score
centering identity for every admissible design, including random-size strata. -/
theorem gp_conditional_score_integrable {G L : Type*} [MeasurableSpace G] [PseudoMetricSpace L]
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
    let f := fun (w : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.ofLp
    ∀ g, Integrable (fun y ↦ gradient (f (g,y)) truth.val) (κ truth g) ∧
      (∫ y, gradient (f (g,y)) truth.val ∂(κ truth g)) = 0 := by
  intro f g
  let n' := fun _ : Unit ↦ n g
  let κ' := fun z : Θ ↦ Kernel.const Unit (κ z g)
  let Q' := Measure.dirac ()
  let pull := fun w : Unit × Parameter N ↦ (g,w.2)
  have mp : Measurable pull := measurable_const.prodMk measurable_snd
  have ob : ObservedGroup (fun w : Unit × Parameter N ↦ n' w.1) (fun _ ↦ loc g)
      (fun w ↦ active (hn g) w.2) (fun _ ↦ X g) :=
    ⟨measurable_const,fun i j ↦ (obs.distances i j).comp mp,fun i ↦ (obs.response i).comp mp,
     fun i j ↦ (obs.design i j).comp mp⟩
  obtain ⟨mem,zero⟩ := gp_centered_score hc N p Θ hcΘ model Q' n' (fun _ ↦ hn g)
    (fun _ ↦ loc g) (fun _ ↦ hl g) (fun _ ↦ X g) B (fun _ ↦ bX g) truth κ'
    (fun z _ ↦ law z g) ob (by change Measurable (fun _ : Unit ↦ ‖X g‖); fun_prop) hx
  have integ := mem.integrable (show (1:ENNReal) ≤ 2 by norm_num)
  have fib := ((Measure.integrable_compProd_iff integ.aestronglyMeasurable).mp integ).1
  rw [Measure.integral_compProd integ] at zero
  exact ⟨by simpa [Q',κ',Kernel.const_apply] using fib,by simpa [Q',κ',Kernel.const_apply] using zero⟩

/-- Each conditional response law has centered score. -/
theorem gp_conditional_score {G L : Type*} [MeasurableSpace G] [PseudoMetricSpace L]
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
    let f := fun (w : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.ofLp
    ∀ g, (∫ y, gradient (f (g,y)) truth.val ∂(κ truth g)) = 0 := by
  intro f g
  exact (gp_conditional_score_integrable hc N p Θ hcΘ model n hn loc hl X B bX truth κ law obs hx g).2

end Camel.MaternContrast
