module

public import CamelVerify.FisherLocalization
public import CamelVerify.PhysicalBvM
public import CamelVerify.MaternFisher
public import CamelVerify.ShiftDistance

/-! Exact and shifted Bernstein–von Mises limits for the random-size Matérn experiment. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped Topology RealInnerProductSpace
namespace Camel.MaternBvM
open MaternScoreTail MaternAnalytic MaternDeployment PhysicalBvM FisherLocalization
open MaternDifferential
open PosteriorLocalization PosteriorScore Transfer

private theorem centers_tight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (v b : ℕ → Ω → Parameter n)
    (hv : TightAbove (fun _ ↦ μ) (fun j w ↦ ‖v j w‖))
    (hb : TightAbove (fun _ ↦ μ) (fun j w ↦ ‖b j w‖)) :
    TightAbove (fun _ ↦ μ) (fun j w ↦ ‖toEuclideanCLM (𝕜 := ℝ) K (v j w + b j w)‖) := by
  intro δ hδ
  obtain ⟨A,hA,sa⟩ := hv (δ/2) (half_pos hδ)
  obtain ⟨B,hB,sb⟩ := hb (δ/2) (half_pos hδ)
  let L := toEuclideanCLM (𝕜 := ℝ) K
  refine ⟨‖L‖*(A+B)+1,by positivity,?_⟩
  filter_upwards [sa,sb] with j ha hb
  have sub : {w | ‖L‖*(A+B)+1 < ‖L (v j w+b j w)‖} ⊆
      {w | A < ‖v j w‖} ∪ {w | B < ‖b j w‖} := by
    intro w hw
    by_contra h
    have bound := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_add_le ..).trans (add_le_add (le_of_not_gt (fun a ↦ h (Or.inl a)))
        (le_of_not_gt (fun a ↦ h (Or.inr a)))) ) (norm_nonneg L))
    change ‖L‖*(A+B)+1 < _ at hw
    linarith
  exact ((measureReal_mono (μ := μ) sub).trans (measureReal_union_le ..)).trans_lt (by linarith)

/-- Rescaling a compact physical parameter space preserves TV. A measurable
left inverse suffices even though the local support is a proper subset of space. -/
theorem rescaled_distance {n : ℕ} {Θ : Set (Parameter n)} (hc : IsCompact Θ)
    (x : Θ) {j : ℕ} (hj : 0 < j) (P Q : Measure Θ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let T := fun z : Θ ↦ √(j:ℝ) • (z.val-x.val)
    TV (P.map T) (Q.map T) = TV P Q := by
  classical
  intro T
  have pos : 0 < √(j:ℝ) := sqrt_pos.mpr (by exact_mod_cast hj)
  have mt : Measurable T := by dsimp [T]; fun_prop
  let g := fun y : Parameter n ↦ if h : back x.val j y ∈ Θ then (⟨_,h⟩ : Θ) else x
  have mb : Measurable (back x.val j) := by unfold back; fun_prop
  have mg : Measurable g := Measurable.dite
    ((mb.comp measurable_subtypeVal).subtype_mk : Measurable (fun y : {u | back x.val j u ∈ Θ} ↦
      (⟨back x.val j y.val,y.property⟩ : Θ))) measurable_const (mb hc.isClosed.measurableSet)
  have inv : g ∘ T = id := by
    funext z
    have eqn : back x.val j (T z) = z.val := by
      simp [T,back,smul_smul,pos.ne']
    apply Subtype.ext
    simp [g,eqn,z.property,Function.comp_def]
  let := (Measure.isProbabilityMeasure_map_iff (μ := P) mt.aemeasurable).mpr inferInstance
  let := (Measure.isProbabilityMeasure_map_iff (μ := Q) mt.aemeasurable).mpr inferInstance
  exact le_antisymm (map_contraction P Q mt) (by
    simpa only [Measure.map_map mg mt, inv,Measure.map_id] using map_contraction (P.map T) (Q.map T) mg)

/-- Positive definiteness of the actual Fisher matrix suffices for exponential
posterior localization and the exact BvM limit. The shifted statement takes the
paper's bounded score supremum and compact-uniform linear residual as its inputs. -/
theorem gp_exact_shifted_bvm {Ω G L : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [PseudoMetricSpace L]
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
    (iid : ∀ j, HasLaw (s j) (Q ⊗ₘ κ truth) μ) (ind : iIndepFun s μ) (conv : Convex ℝ Θ)
    (prior : Measure Θ) [IsProbabilityMeasure prior] (d : Parameter (p+3) → ℝ)
    (md : Measurable d) (cd : ContinuousAt d truth.val) (pd : 0 < d truth.val)
    (density : prior.map Subtype.val = volume.withDensity (fun z ↦ ENNReal.ofReal (d z))) :
    let D := fun g (i j : Fin (n g)) ↦ sqrt 3 * dist (loc g i) (loc g j)
    let K := fun g ↦ covMat (D g) truth.val
    let Xm : (g : G) → Matrix (Fin (n g)) (Fin p) ℝ := fun g i j ↦ X g (EuclideanSpace.single j 1) i
    let MM := fun g ↦ (Xm g)ᵀ * (K g)⁻¹ * Xm g
    ∀ a : ℝ, 0 < a → (Matrix.of (fun i j ↦ ∫ g, MM g i j ∂Q) - a • 1).PosSemidef →
    let f := fun (w : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.ofLp
    let ℒ := fun (J : ℕ) ω z ↦ ∑ j : Fin J, f (s j.val ω) z
    let score := fun w ↦ gradient (f w) truth.val
    let I : Matrix (Fin (p+3)) (Fin (p+3)) ℝ := fun i j ↦ ∫ w, score w i*score w j ∂(Q ⊗ₘ κ truth)
    let Δ := fun (J : ℕ) w ↦ (√(J:ℝ))⁻¹ • ∑ j : Fin J, score (s j.val w)
    let rad := fun (j : ℕ) (z : Θ) ↦ √(j:ℝ)*‖z.val-truth.val‖
    let localized := fun (l : ℕ → Ω → Parameter (p+3) → ℝ) ↦ TightAbove (fun _ ↦ μ)
      (fun j w ↦ ∫ z : Θ, exp (rad j z) ∂(prior.tilted (fun z ↦ l j w z.val)))
    let gaussian := fun (v : Parameter (p+3)) ↦ multivariateGaussian (toEuclideanCLM (𝕜 := ℝ) I⁻¹ v) I⁻¹
    I.PosDef ∧ localized ℒ ∧
      Vanishes (fun _ ↦ μ) (fun j w ↦ TV (rescaled prior truth j (ℒ j w)) (gaussian (Δ j w))) ∧
      (∀ R : ℕ → Ω → Parameter (p+3) → ℝ, (∀ j w z, z ∈ Θ → ContDiffAt ℝ 1 (R j w) z) →
        Vanishes (fun _ ↦ μ) (fun j w ↦ scaledScore Θ j (R j w)) →
        Vanishes (fun _ ↦ μ) (fun j w ↦ TV (posterior prior (ℒ j w + R j w)) (posterior prior (ℒ j w))) ∧
        Vanishes (fun _ ↦ μ) (fun j w ↦ TV (rescaled prior truth j (ℒ j w + R j w)) (gaussian (Δ j w)))) ∧
      ∀ R : ℕ → Ω → Parameter (p+3) → ℝ, (∀ j w z, z ∈ Θ → ContDiffAt ℝ 1 (R j w) z) →
      TightAbove (fun _ ↦ μ) (fun j w ↦ scaledScore Θ j (R j w)) →
      let b := fun (j : ℕ) w ↦ (√(j:ℝ))⁻¹ • gradient (R j w) truth.val
      (∀ M > (0:ℝ), ∀ ε > (0:ℝ), Tendsto (fun j ↦ μ.real {w | ∃ h : Parameter (p+3), ‖h‖ ≤ M ∧
        ε ≤ |R j w (back truth.val j h)-R j w truth.val - h.ofLp ⬝ᵥ (b j w).ofLp|}) atTop (𝓝 0)) →
      localized (fun j w z ↦ ℒ j w z+R j w z) ∧
      Vanishes (fun _ ↦ μ) (fun j w ↦ TV (rescaled prior truth j (fun z ↦ ℒ j w z+R j w z))
        (gaussian (Δ j w+b j w))) ∧
      ∀ b₀ : Parameter (p+3), b₀ ≠ 0 → Vanishes (fun _ ↦ μ) (fun j w ↦ ‖b j w-b₀‖) →
      let F := 2*GaussianShift.Φ (√(b₀.ofLp ⬝ᵥ (I⁻¹ *ᵥ b₀.ofLp))/2)-1
      0 < F ∧ Vanishes (fun _ ↦ μ) (fun j w ↦ |TV (posterior prior (ℒ j w + R j w))
        (posterior prior (ℒ j w)) - F|) := by
  intro D K Xm MM a ha A3 f ℒ score I Δ rad localized gaussian
  have hp : I.PosDef := MaternFisher.gp_fisher_posDef hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx hA₄ a ha A3
  have blocks := MaternFisher.information_blocks hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx
  have hi (i j : Fin p) : Integrable (fun g ↦ MM g i j) Q := by
    let e := fun k : Fin p ↦ EuclideanSpace.single (Fin.castAdd 3 k) (1:ℝ)
    apply (blocks (e i) (e j)).1.congr (ae_of_all _ fun g ↦ ?_)
    simp only [e,beta_basis,tangent_beta_basis,mul_zero,zero_mul,trace_zero,zero_div,add_zero]
    dsimp only [MM]
    rw [Matrix.mul_assoc]
    rfl
  have hA := MaternContrast.mean_information_directions Q n X (fun g ↦ (K g)⁻¹) a hi A3
  let P := Q ⊗ₘ κ truth
  let : CompactSpace Θ := isCompact_iff_compactSpace.mp hcΘ
  have pair := fun i j (h : i ≠ j) ↦ ind.indepFun h
  have mem := (MaternContrast.gp_centered_score hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx).1
  have reg (w : G × Parameter N) (z : Θ) : ContDiffAt ℝ 2 (f w) z.val := by
    obtain ⟨P',hP,hG,cov⟩ := model _ (hn w.1) (loc w.1) (hl w.1) z.val z.property
    let := hP
    exact realLogLik_contDiffAt_order 2 _ _ _ _ _ _ _ _ (correlation_psd P' (fun i y ↦ y i)
      (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) cov)
  have rL j w (z : Θ) : ContDiffAt ℝ 2 (ℒ j w) z.val := ContDiffAt.sum fun i _ ↦ reg (s i.val w) z
  have cl (j : ℕ) w : Continuous (fun z : Θ ↦ ℒ j w z.val) := continuous_iff_continuousAt.mpr
    (fun z ↦ (rL j w z).continuousAt.comp continuousAt_subtypeVal)
  have integr := MaternContrast.gp_population_contrast hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX
  have ml (j : ℕ) (z : Θ) : AEMeasurable (fun w ↦ ℒ j w z.val) μ :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ ((iid i.val).integrable_comp (integr z).1).aemeasurable
  have mΔ j : AEMeasurable (Δ j) μ :=
    (Finset.aemeasurable_fun_sum Finset.univ fun (i : Fin j) _ ↦
      ((iid i.val).memLp_comp mem).aemeasurable).const_smul ((√(j:ℝ))⁻¹)
  have quadratic (h : Parameter (p+3)) :
      (∫ w, (fderiv ℝ (f w) truth.val h)^2 ∂P) = h.ofLp ⬝ᵥ (I *ᵥ h.ofLp) := by
    simpa only [score,inner_gradient_left] using directional_information P score mem h
  have linear (j : ℕ) w (h : Parameter (p+3)) :
      ((√(j:ℝ))⁻¹ • ∑ i : Fin j, fderiv ℝ (f (s i.val w)) truth.val) h =
        h.ofLp ⬝ᵥ (Δ j w).ofLp := by
    change _ = ⟪Δ j w,h⟫
    simp [Δ,score,real_inner_smul_left,sum_inner,inner_gradient_left]
  let err := fun (j : ℕ) w (h : Parameter (p+3)) ↦ ℒ j w (back truth.val j h)-ℒ j w truth.val -
    (h.ofLp ⬝ᵥ (Δ j w).ofLp - (h.ofLp ⬝ᵥ (I *ᵥ h.ofLp))/2)
  have lan (M : ℝ) (hM : 0 < M) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun j ↦ μ.real {w | ∃ h, ‖h‖ ≤ M ∧ ε ≤ |err j w h|}) atTop (𝓝 0) := by
    let U := {h : Parameter (p+3) // ‖h‖ ≤ M}
    have setEq : {h : Parameter (p+3) | ‖h‖ ≤ M} = Metric.closedBall 0 M := by ext h; simp
    have : CompactSpace U := isCompact_iff_compactSpace.mp (show IsCompact {h : Parameter (p+3) | ‖h‖ ≤ M} by
      rw [setEq]; exact isCompact_closedBall _ _)
    have lim := MaternInformation.gp_fisher_lan hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx
      μ s iid pair M hM.le
    have cv := compact_lan_events μ (fun j w (h : U) ↦ err j w h.val) (by
      filter_upwards [local_interior hx M] with j inside
      have bk (h : U) : back truth.val j h.val ∈ Θ := inside _ h.property
      have contBk : Continuous (fun h : U ↦ (⟨back truth.val j h.val,bk h⟩ : Θ)) := by
        apply Continuous.subtype_mk; dsimp [back]; fun_prop
      constructor
      · intro w
        have cc := (cl j w).comp contBk
        apply Continuous.sub (cc.sub continuous_const)
        have poly : Continuous (fun y : Parameter (p+3) ↦ y.ofLp ⬝ᵥ (Δ j w).ofLp -
            (y.ofLp ⬝ᵥ (I *ᵥ y.ofLp))/2) := by simp only [dotProduct,Matrix.mulVec]; fun_prop
        exact poly.comp continuous_subtypeVal
      · intro h
        have loc := ml j ⟨_,bk h⟩
        have lin : AEMeasurable (fun w ↦ h.val.ofLp ⬝ᵥ (Δ j w).ofLp) μ :=
          (show Measurable (fun v : Parameter (p+3) ↦ h.val.ofLp ⬝ᵥ v.ofLp) by
            simp only [dotProduct]; fun_prop).comp_aemeasurable (mΔ j)
        exact (loc.sub (ml j truth)).sub (lin.sub_const _)) (by
      filter_upwards [lim] with w hw
      convert hw using 1
      funext j
      apply iSup_congr
      intro h
      change |err j w h.val| = |ℒ j w _-ℒ j w truth.val-_+_/2|
      rw [linear,quadratic]; dsimp [err,back]; ring_nf) ε hε
    simpa only [U,Subtype.exists,exists_prop] using cv
  have bounds := gp_likelihood_bounds hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hA₄ hx μ s iid ind conv a ha hA hp
  have geom := prior_geometry prior truth d md pd cd density
  have moment : localized ℒ := moment_tight (fun _ ↦ μ) prior truth (p+3) rad
    (fun j ↦ by dsimp [rad]; fun_prop) (fun j z ↦ by dsimp [rad]; positivity) _ (fun j w ↦ (cl j w).measurable) geom bounds
  have scoreT : TightAbove (fun _ ↦ μ) (fun j w ↦ ‖Δ j w‖) := by
    have tight := (ScoreCLT.gp_score_clt hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx μ s iid ind).2.2
    intro δ hδ
    obtain ⟨A,hA',h⟩ := tight δ hδ
    exact ⟨A,hA',Eventually.of_forall h⟩
  have clOn j w : ContinuousOn (ℒ j w) Θ := fun z hz ↦ (rL j w ⟨z,hz⟩).continuousAt.continuousWithinAt
  have zeroT : TightAbove (fun _ ↦ μ) (fun (_ : ℕ) (_ : Ω) ↦ ‖(0 : Parameter (p+3))‖) := by
    intro δ hδ
    exact ⟨1,one_pos,Eventually.of_forall (fun j ↦ by simpa [show ¬ (1:ℝ) < 0 by norm_num] using hδ)⟩
  have center := centers_tight μ I⁻¹ Δ (fun _ _ ↦ 0) scoreT zeroT
  have exactB := physical_bvm (fun _ ↦ μ) hcΘ truth hx prior d md cd pd density ℒ clOn Δ hp
    (by simpa using center) moment lan
  let T := fun (j : ℕ) (z : Θ) ↦ √(j:ℝ) • (z.val-truth.val)
  have mt j : Measurable (T j) := by dsimp [T]; fun_prop
  let exactP := fun j w ↦ posterior prior (ℒ j w)
  have pe j w : IsProbabilityMeasure (exactP j w) := probability_posterior prior hcΘ (clOn j w)
  refine ⟨hp,moment,exactB,?_,?_⟩
  · intro R smooth small
    let learnP := fun j w ↦ posterior prior (ℒ j w + R j w)
    have pl j w : IsProbabilityMeasure (learnP j w) := probability_posterior prior hcΘ
      ((clOn j w).add fun z hz ↦ (smooth j w z hz).continuousAt.continuousWithinAt)
    have dist := posterior_limit (fun _ ↦ μ) prior hcΘ conv truth ℒ R clOn smooth small moment
    exact ⟨dist,common_limit (fun _ ↦ μ) exactP learnP (fun j w ↦ gaussian (Δ j w)) T mt dist exactB⟩
  intro R smooth Z b rem
  have learned := ShiftLocalization.learned_moment_tight (fun _ ↦ μ) hcΘ conv truth (p+3) prior
    (fun j w z ↦ ℒ j w z.val) (fun j w ↦ (cl j w).measurable) R smooth Z geom bounds
  have bT : TightAbove (fun _ ↦ μ) (fun j w ↦ ‖b j w‖) := by
    intro δ hδ
    obtain ⟨A,hA',tail⟩ := Z δ hδ
    refine ⟨A,hA',?_⟩
    filter_upwards [tail] with j hj
    apply lt_of_le_of_lt (measureReal_mono (μ := μ) ?_) hj
    intro w hw
    have cc : Continuous (fun z : Θ ↦ (√(j:ℝ))⁻¹*‖fderiv ℝ (R j w) z.val‖) :=
      continuous_const.mul (continuous_iff_continuousAt.mpr fun z ↦
        ((smooth j w z z.property).continuousAt_fderiv (by norm_num)).norm.comp continuousAt_subtypeVal)
    have form (z : Θ) : ‖(√(j:ℝ))⁻¹ • gradient (R j w) z.val‖ =
        (√(j:ℝ))⁻¹*‖fderiv ℝ (R j w) z.val‖ := by simp [gradient,norm_smul]
    change A < scaledScore Θ j (R j w)
    simp only [scaledScore,form]
    exact hw.trans_le ((form truth).trans_le (le_ciSup (isCompact_range cc).bddAbove truth))
  have shifted : Vanishes (fun _ ↦ μ) (fun j w ↦ TV (rescaled prior truth j (ℒ j w + R j w))
      (gaussian (Δ j w + b j w))) := by
    apply physical_bvm (fun _ ↦ μ) hcΘ truth hx prior d md cd pd density
      (fun j w z ↦ ℒ j w z+R j w z)
      (fun j w ↦ (clOn j w).add fun z hz ↦ (smooth j w z hz).continuousAt.continuousWithinAt)
      (fun j w ↦ Δ j w+b j w) hp (centers_tight μ I⁻¹ Δ b scoreT bT) learned
    intro M hM ε hε
    let r := fun (j : ℕ) w (h : Parameter (p+3)) ↦ R j w (back truth.val j h)-R j w truth.val-h.ofLp ⬝ᵥ (b j w).ofLp
    have add := ShiftLocalization.add_local_expansions (fun _ ↦ μ)
      (fun (_ : ℕ) ↦ {h : Parameter (p+3) | ‖h‖ ≤ M}) err r (lan M hM) (rem M hM) ε hε
    convert add using 2 with j
    congr 1
    ext w
    apply exists_congr
    intro h
    apply and_congr_right
    intro _
    simp only [err,r,WithLp.ofLp_add,dotProduct_add]
    ring_nf
  refine ⟨learned,shifted,?_⟩
  intro b₀ hb₀ lim F
  let learnP := fun j w ↦ posterior prior (ℒ j w + R j w)
  have pl j w : IsProbabilityMeasure (learnP j w) := probability_posterior prior hcΘ
    ((clOn j w).add fun z hz ↦ (smooth j w z hz).continuousAt.continuousWithinAt)
  let post := fun j w ↦ (learnP j w).map (T j)
  let ref := fun j w ↦ (exactP j w).map (T j)
  have pp j w : IsProbabilityMeasure (post j w) := (Measure.isProbabilityMeasure_map_iff
    (μ := learnP j w) (mt j).aemeasurable).mpr (pl j w)
  have pq j w : IsProbabilityMeasure (ref j w) := (Measure.isProbabilityMeasure_map_iff
    (μ := exactP j w) (mt j).aemeasurable).mpr (pe j w)
  obtain ⟨positive,limit⟩ := ShiftDistance.posterior_shift_limit (fun _ ↦ μ) I hp b₀ hb₀ Δ b
    post ref lim shifted exactB
  refine ⟨positive,fun ε hε ↦ (limit ε hε).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  congr 1
  ext w
  change (ε ≤ |TV (post j w) (ref j w) - F|) ↔ (ε ≤ |TV (learnP j w) (exactP j w) - F|)
  rw [show TV (post j w) (ref j w) = _ from rescaled_distance hcΘ truth hj (learnP j w) (exactP j w)]

end Camel.MaternBvM
