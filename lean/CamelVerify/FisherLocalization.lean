module

public import CamelVerify.MaternInformation
public import CamelVerify.ScoreCLT
public import CamelVerify.ShiftLocalization
public import CamelVerify.LocalGaussianComparison

/-! Curvature and localization for iid likelihoods on a compact parameter domain. -/

@[expose] public section
open Real MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology RealInnerProductSpace
namespace Camel.FisherLocalization
open MaternScoreTail MaternAnalytic MaternDeployment PosteriorLocalization

/-- Taylor's exact second-order mean-value formula on the physical segment. -/
theorem segment_hessian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (x v : V)
    (reg : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f (x+t • v)) :
    ∃ t ∈ Icc (0:ℝ) 1, f (x+v) - f x - fderiv ℝ f x v =
      iteratedFDeriv ℝ 2 f (x+t • v) (fun _ ↦ v)/2 := by
  let path := fun t : ℝ ↦ x+t • v
  let g := f ∘ path
  let I := Icc (0:ℝ) 1
  let jet := fun (q : ℕ) t ↦ iteratedFDeriv ℝ q f (path t) (fun _ ↦ v)
  have ud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have pathD (t : ℝ) : HasDerivAt path v t := by
    simpa [path] using ((hasDerivAt_id t).smul_const v).const_add x
  have smooth (t) (ht : t ∈ I) : ContDiffAt ℝ 2 g t := (reg t ht).comp t (by dsimp [path]; fun_prop)
  have step (q : ℕ) (hq : q < 2) (t) (ht : t ∈ I) : HasDerivAt (jet q) (jet (q+1) t) t := by
    have h := (reg t ht).differentiableAt_iteratedFDeriv (m := q) (by exact_mod_cast hq)
    let dir := fun _ : Fin q ↦ v
    have dh : DifferentiableAt ℝ (fun y ↦ iteratedFDeriv ℝ q f y dir) (path t) :=
      h.continuousMultilinear_apply_const dir
    have eqn : jet (q+1) t = fderiv ℝ (fun y ↦ iteratedFDeriv ℝ q f y dir) (path t) v :=
      h.iteratedFDeriv_succ_apply_left' (m := fun _ ↦ v)
    rw [eqn]
    exact dh.hasFDerivAt.comp_hasDerivAt t (pathD t)
  have jetEq (q : ℕ) (hq : q ≤ 2) (t) (ht : t ∈ I) : iteratedDerivWithin q g I t = jet q t := by
    induction q generalizing t with
    | zero => simp [jet,g]
    | succ q ih =>
      rw [iteratedDerivWithin_succ]
      rw [derivWithin_congr (fun y hy ↦ ih (by omega) y hy) (ih (by omega) t ht)]
      exact (step q (by omega) t ht).hasDerivWithinAt.derivWithin (ud t ht)
  have sm : ContDiffOn ℝ 2 g (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; exact fun t ht ↦ (smooth t ht).contDiffWithinAt
  obtain ⟨t,ht,eqn⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) zero_ne_one sm
  rw [uIoo_of_lt zero_lt_one] at ht
  have ht' : t ∈ I := ⟨ht.1.le,ht.2.le⟩
  have h0 : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have d2 := (iteratedDerivWithin_eq_iteratedDeriv ud (smooth t ht') ht').symm.trans (jetEq 2 le_rfl t ht')
  rw [uIcc_of_le zero_le_one] at eqn
  change g 1 - taylorWithinEval g (0+1) I 0 1 = _ at eqn
  rw [taylorWithinEval_succ,taylor_within_zero_eval,
    jetEq 1 (by decide) 0 h0,d2] at eqn
  norm_num [g,path,jet,Nat.factorial] at eqn
  refine ⟨t,ht',?_⟩
  linarith only [eqn]

/-- Compactness of the unit sphere converts strict matrix positivity to a uniform
Euclidean quadratic lower bound, also in dimension zero. -/
theorem fisher_coercive {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ} (hp : I.PosDef) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : Parameter n, a*‖v‖^2 ≤ v.ofLp ⬝ᵥ (I *ᵥ v.ofLp) := by
  let q := fun v : Parameter n ↦ v.ofLp ⬝ᵥ (I *ᵥ v.ofLp)
  have cq : Continuous q := by dsimp [q,dotProduct,Matrix.mulVec]; fun_prop
  let S := Metric.sphere (0 : Parameter n) 1
  by_cases hS : S.Nonempty
  · obtain ⟨u,hu,hmin⟩ := (isCompact_sphere (0 : Parameter n) 1).exists_isMinOn hS cq.continuousOn
    have un : ‖u‖ = 1 := by simpa [S,Metric.mem_sphere] using hu
    have hq : 0 < q u := by
      apply hp.dotProduct_mulVec_pos
      intro z
      have : u = 0 := WithLp.ofLp_injective 2 z
      simp [this] at un
    refine ⟨q u,hq,fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    have pos := norm_pos_iff.mpr hv
    let w := ‖v‖⁻¹ • v
    have hw : w ∈ S := by simp [S,w,Metric.mem_sphere,norm_smul,abs_of_pos pos,pos.ne']
    have eqn : v = ‖v‖ • w := by simp [w,smul_smul,pos.ne']
    have scale : q v = ‖v‖^2 * q w := by
      conv_lhs => rw [eqn]
      simp [q, mulVec_smul, smul_dotProduct, dotProduct_smul, pow_two, mul_assoc]
    change _ ≤ q v
    rw [scale,mul_comm (q u)]
    exact mul_le_mul_of_nonneg_left (hmin hw) (sq_nonneg _)
  · refine ⟨1,one_pos,fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    exact (hS ⟨‖v‖⁻¹ • v,by simp [S,Metric.mem_sphere,norm_smul,abs_of_pos (norm_pos_iff.mpr hv),hv]⟩).elim

/-- Directional score second moment is the quadratic of the same coordinate Fisher
matrix used by the score CLT. -/
theorem directional_information {D : Type*} [MeasurableSpace D] {n : ℕ}
    (P : Measure D) (v : D → Parameter n) (hv : MemLp v 2 P) (h : Parameter n) :
    (∫ w, ⟪v w,h⟫^2 ∂P) = h.ofLp ⬝ᵥ ((fun i j ↦ ∫ w, v w i * v w j ∂P) *ᵥ h.ofLp) := by
  let a := fun (i j : Fin n) w ↦ (h i * h j) * (v w i * v w j)
  have ia i j : Integrable (a i j) P :=
    ((hv.eval_piLp i).integrable_mul (hv.eval_piLp j)).const_mul _
  calc _ = ∫ w, ∑ i, ∑ j, a i j w ∂P := by
         congr 1; funext w
         simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,sq,
           Finset.sum_mul,Finset.mul_sum,a]
         apply Finset.sum_congr rfl
         intro i _
         apply Finset.sum_congr rfl
         intro j _
         ring
       _ = _ := by
         rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ia i j)]
         simp_rw [integral_finsetSum _ (fun j _ ↦ ia _ j)]
         simp only [a,integral_const_mul,dotProduct,Matrix.mulVec,Finset.mul_sum]
         apply Finset.sum_congr rfl
         intro i _
         apply Finset.sum_congr rfl
         intro j _
         ring

private theorem measurable_all_le {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] (f g : Ω → X → ℝ)
    (cf : ∀ w, Continuous (f w)) (cg : ∀ w, Continuous (g w))
    (mf : ∀ x, AEMeasurable (fun w ↦ f w x) μ) (mg : ∀ x, AEMeasurable (fun w ↦ g w x) μ) :
    NullMeasurableSet {w | ∀ x, f w x ≤ g w x} μ := by
  obtain ⟨S,hS,dense⟩ := TopologicalSpace.exists_countable_dense X
  letI := hS.to_subtype
  have eqn : {w | ∀ x, f w x ≤ g w x} = ⋂ x : S, {w | f w x ≤ g w x} := by
    ext w
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h x ↦ h x,fun h x ↦ dense.denseRange_subtypeVal.induction_on x (isClosed_le (cf w) (cg w)) h⟩
  rw [eqn]
  exact NullMeasurableSet.iInter fun x ↦ nullMeasurableSet_le (mf x) (mg x)

private theorem negligible_failure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (bad : ℕ → Set Ω) (mb : ∀ j, NullMeasurableSet (bad j) μ)
    (ev : ∀ᵐ w ∂μ, ∀ᶠ j in atTop, w ∉ bad j) :
    Tendsto (fun j ↦ μ.real (bad j)) atTop (𝓝 0) := by
  let f := fun j ↦ (bad j).indicator (fun _ : Ω ↦ (1:ℝ))
  have lim : ∀ᵐ w ∂μ, Tendsto (fun j ↦ f j w) atTop (𝓝 0) := by
    filter_upwards [ev] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with j hj
    simp [f,hj]
  have cv := tendstoInMeasure_of_tendsto_ae (μ := μ) (f := f) (g := fun _ ↦ 0)
    (fun j ↦ aestronglyMeasurable_const.indicator₀ (mb j)) lim
  have h := (tendstoInMeasure_iff_measureReal_norm.mp cv) 1 one_pos
  convert h using 2 with j
  congr 1
  ext w
  by_cases hb : w ∈ bad j <;> simp [f,hb]

/-- A compact, continuous likelihood remainder tending uniformly to zero almost
surely gives the outer-probability event form of LAN. Only eventual continuity
and coordinate measurability are needed, since local balls shrink into Θ. -/
theorem compact_lan_events {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.SeparableSpace X] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : ℕ → Ω → X → ℝ)
    (reg : ∀ᶠ j in atTop, (∀ w, Continuous (e j w)) ∧ ∀ x, AEMeasurable (fun w ↦ e j w x) μ)
    (lim : ∀ᵐ w ∂μ, Tendsto (fun j ↦ ⨆ x, |e j w x|) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j ↦ μ.real {w | ∃ x, ε ≤ |e j w x|}) atTop (𝓝 0) := by
  classical
  let ok := fun j ↦ (∀ w, Continuous (e j w)) ∧ ∀ x, AEMeasurable (fun w ↦ e j w x) μ
  let bad := fun j ↦ if ok j then {w | ∀ x, |e j w x| ≤ ε/2}ᶜ else ∅
  have measurableBad j : NullMeasurableSet (bad j) μ := by
    by_cases H : ok j
    · simpa only [bad,if_pos H] using (measurable_all_le μ (fun w x ↦ |e j w x|)
        (fun _ _ ↦ ε/2) (fun w ↦ (H.1 w).abs) (fun _ ↦ continuous_const)
        (fun x ↦ by simpa only [Real.norm_eq_abs] using (H.2 x).norm) (fun _ ↦ aemeasurable_const)).compl
    · simp [bad,H]
  have cv := negligible_failure μ bad measurableBad (by
    filter_upwards [lim] with w hw
    filter_upwards [reg,(tendsto_order.mp hw).2 _ (half_pos hε)] with j hg hj
    simp only [bad,if_pos (show ok j from hg),mem_compl_iff,mem_ofPred_eq,not_not]
    exact fun x ↦ (le_ciSup (isCompact_range (hg.1 w).abs).bddAbove x).trans hj.le)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ cv
  filter_upwards [reg] with j hg
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨x,hx⟩
  simp only [bad,if_pos (show ok j from hg),mem_compl_iff,mem_ofPred_eq]
  exact fun h ↦ (half_lt_self hε).not_ge (hx.trans (h x))

/-- The A5 density supplies the prior shell estimates used by both posterior updates. -/
theorem prior_geometry {n : ℕ} {Θ : Set (Parameter n)} (prior : Measure Θ)
    [IsProbabilityMeasure prior] (x : Θ) (d : Parameter n → ℝ) (md : Measurable d)
    (pos : 0 < d x) (cont : ContinuousAt d x.val)
    (density : prior.map Subtype.val = volume.withDensity (fun z ↦ ENNReal.ofReal (d z))) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∃ v : ℝ, 0 < v ∧
      c*v ≤ prior.real {z | √(j:ℝ)*‖z.val-x.val‖ ≤ 1} ∧
      ∀ k : ℕ, prior.real {z | √(j:ℝ)*‖z.val-x.val‖ ≤ (k:ℝ)+1} ≤ C*v*((k:ℝ)+1)^n := by
  obtain ⟨δ,c,C,hδ,hc,hC,ball⟩ := prior_mass_of_density volume prior x d md pos cont density
  obtain ⟨U,hU,scale⟩ := scaled_prior_balls prior (fun z ↦ ‖z.val-x.val‖) n hδ hC
    (by simpa using ball)
  refine ⟨c,U,hc,hU,?_⟩
  have lim := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [(tendsto_order.mp lim).2 _ hδ,eventually_gt_atTop (0:ℕ)] with j hj hpos
  have posj : 0 < √(j:ℝ) := sqrt_pos.mpr (by exact_mod_cast hpos)
  exact ⟨_,pow_pos (inv_pos.mpr posj) _,scale _ posj hj.le⟩

/-- On every good sample path the physical Hessian bounds control the centered
likelihood, including the unit ball needed in the denominator. -/
theorem bounds_from_hessian {n : ℕ} {Θ : Set (Parameter n)} (conv : Convex ℝ Θ) (x : Θ)
    (f : Parameter n → ℝ) (reg : ∀ z ∈ Θ, ContDiffAt ℝ 2 f z)
    {s A H k r c D : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hk : 0 < k) (hc : 0 < c) (hD : 0 < D) (diam : ∀ z : Θ, ‖z.val-x.val‖ ≤ D)
    (score : ‖fderiv ℝ f x.val‖ ≤ s*A)
    (hess : ∀ z : Θ, ‖iteratedFDeriv ℝ 2 f z.val‖ ≤ s^2*H)
    (curv : ∀ z : Θ, dist z.val x.val ≤ r → ∀ v : Parameter n,
      iteratedFDeriv ℝ 2 f z.val (fun _ ↦ v) ≤ -(s^2*k)*‖v‖^2)
    (remote : ∀ z : Θ, r ≤ dist z.val x.val → f z.val-f x.val ≤ -c*s^2) :
    LikelihoodBounds (fun z : Θ ↦ s*‖z.val-x.val‖) (fun z ↦ f z.val-f x.val)
      A (A+H/2) (min (k/2) (c/D^2)) := by
  have calcAt (z : Θ) :
      let v := z.val-x.val
      ∃ t ∈ Icc (0:ℝ) 1, f z.val-f x.val-fderiv ℝ f x.val v =
        iteratedFDeriv ℝ 2 f (x.val+t • v) (fun _ ↦ v)/2 := by
    simpa only [add_sub_cancel] using segment_hessian f x.val (z.val-x.val)
      (fun t ht ↦ reg _ (conv.add_smul_sub_mem x.property z.property ht))
  have lin (z : Θ) : |fderiv ℝ f x.val (z.val-x.val)| ≤ A*(s*‖z.val-x.val‖) := by
    have h := ((fderiv ℝ f x.val).le_opNorm (z.val-x.val)).trans
      (mul_le_mul_of_nonneg_right score (norm_nonneg _))
    simpa only [Real.norm_eq_abs,mul_left_comm,mul_assoc] using h
  constructor
  · intro z hz
    obtain ⟨t,ht,e⟩ := calcAt z
    let u : Θ := ⟨_,conv.add_smul_sub_mem x.property z.property ht⟩
    let F := iteratedFDeriv ℝ 2 f u.val
    have m := F.le_opNorm (fun _ : Fin 2 ↦ z.val-x.val)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.norm_eq_abs] at m
    have b := (abs_le.mp (m.trans (mul_le_mul_of_nonneg_right (hess u) (sq_nonneg _)))).1
    change f z.val-f x.val-_ = F _/2 at e
    have sq := pow_le_pow_left₀ (mul_nonneg hs.le (norm_nonneg _)) hz 2
    have h := mul_le_mul_of_nonneg_left sq hH
    have l := (abs_le.mp (lin z)).1
    nlinarith only [h,e,b,l,mul_le_mul_of_nonneg_left hz hA]
  · intro z
    let v := z.val-x.val
    apply (global_quadratic hA (half_pos hk) hc hD).2 _ _ (mul_nonneg hs.le (norm_nonneg _))
    · rw [mul_pow]; gcongr; exact diam z
    · by_cases h : r ≤ dist z.val x.val
      · exact Or.inr (remote z h)
      apply Or.inl
      obtain ⟨t,ht,e⟩ := calcAt z
      let u : Θ := ⟨_,conv.add_smul_sub_mem x.property z.property ht⟩
      have hu : dist u.val x.val ≤ r := by
        change dist (x.val+t • v) x.val ≤ r
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
          (by simpa [v,dist_eq_norm] using (le_of_not_ge h))
      have ch := curv u hu v
      change f z.val-f x.val-fderiv ℝ f x.val v = iteratedFDeriv ℝ 2 f u.val _/2 at e
      have l := (abs_le.mp (lin z)).2
      dsimp [v] at ch e
      nlinarith only [ch,e,l]

/-- Turn pathwise curvature and separation on bounded-score samples into the
quantified high-probability likelihood event, using separability for measurability. -/
theorem bounds_in_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {Θ : Set (Parameter n)} (x : Θ)
    (l : ℕ → Ω → Θ → ℝ) (cl : ∀ j w, Continuous (l j w))
    (ml : ∀ j z, AEMeasurable (fun w ↦ l j w z) μ)
    (S : ℕ → Ω → ℝ) (ms : ∀ j, AEMeasurable (S j) μ)
    (tight : PosteriorScore.TightAbove (fun _ ↦ μ) S)
    (path : ∀ A : ℝ, 0 < A → ∃ B k : ℝ, 0 < k ∧ ∀ᵐ w ∂μ, ∀ᶠ j in atTop,
      S j w ≤ A → LikelihoodBounds (fun z : Θ ↦ √(j:ℝ)*‖z.val-x.val‖)
        (fun z ↦ l j w z-l j w x) A B k) :
    ∀ δ : ℝ, 0 < δ → ∃ A B k : ℝ, 0 < k ∧ ∀ᶠ j : ℕ in atTop,
      μ.real {w | ¬LikelihoodBounds (fun z : Θ ↦ √(j:ℝ)*‖z.val-x.val‖)
        (fun z ↦ l j w z-l j w x) A B k} < δ := by
  intro δ hδ
  obtain ⟨A,hA,small⟩ := tight (δ/2) (half_pos hδ)
  obtain ⟨B,k,hk,event⟩ := path A hA
  let t := fun (j : ℕ) (z : Θ) ↦ √(j:ℝ)*‖z.val-x.val‖
  let good := fun j w ↦ LikelihoodBounds (t j) (fun z ↦ l j w z-l j w x) A B k
  let bad := fun j ↦ {w | S j w ≤ A ∧ ¬good j w}
  have mb (j) : NullMeasurableSet (bad j) μ := by
    let U := {z : Θ // t j z ≤ 1}
    have low := measurable_all_le μ (fun (_ : Ω) (_ : U) ↦ -B)
      (fun w z ↦ l j w z.val-l j w x) (fun _ ↦ continuous_const)
      (fun w ↦ ((cl j w).comp continuous_subtypeVal).sub continuous_const)
      (fun _ ↦ aemeasurable_const) (fun z ↦ (ml j z).sub (ml j x))
    have high := measurable_all_le μ (fun w z ↦ l j w z-l j w x)
      (fun (_ : Ω) z ↦ A*t j z-k*(t j z)^2) (fun w ↦ (cl j w).sub continuous_const)
      (fun _ ↦ by dsimp [t]; fun_prop) (fun z ↦ (ml j z).sub (ml j x)) (fun _ ↦ aemeasurable_const)
    have eqn : {w | good j w} =
        {w | ∀ z : U, -B ≤ l j w z.val-l j w x} ∩
        {w | ∀ z, l j w z-l j w x ≤ A*t j z-k*(t j z)^2} := by
      ext w; simp [good,LikelihoodBounds,U]
    change NullMeasurableSet ({w | S j w ≤ A} ∩ {w | good j w}ᶜ) μ
    rw [eqn]
    exact (nullMeasurableSet_le (ms j) aemeasurable_const).inter (low.inter high).compl
  have vanish := negligible_failure μ bad mb (by
    filter_upwards [event] with w hw
    filter_upwards [hw] with j hj using fun hh ↦ hh.2 (hj hh.1))
  refine ⟨A,B,k,hk,?_⟩
  filter_upwards [small,(tendsto_order.mp vanish).2 _ (half_pos hδ)] with j h1 h2
  have sub : {w | ¬good j w} ⊆ {w | A < S j w} ∪ bad j := by
    intro w hw
    by_cases h : A < S j w
    · exact Or.inl h
    exact Or.inr ⟨le_of_not_gt h,hw⟩
  exact ((measureReal_mono (μ := μ) sub).trans (measureReal_union_le ..)).trans_lt (by linarith)

/-- High-probability two-sided localization bounds for the actual Matérn likelihood,
starting at positive definiteness of the score-product Fisher matrix. -/
theorem gp_likelihood_bounds {Ω G L : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [PseudoMetricSpace L]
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
    (iid : ∀ j, HasLaw (s j) (Q ⊗ₘ κ truth) μ) (ind : iIndepFun s μ) (conv : Convex ℝ Θ) :
    let D := fun g (i j : Fin (n g)) ↦ sqrt 3 * dist (loc g i) (loc g j)
    let K := fun (z : Θ) g ↦ Identification.covariance (D g) (z.val ⟨p+1,by omega⟩)
      (exp (z.val ⟨p,by omega⟩)) (exp (z.val ⟨p+2,by omega⟩))
    ∀ a : ℝ, 0 < a → (∀ v : Parameter p, a*‖v‖^2 ≤ ∫ g,
      (X g v).ofLp ⬝ᵥ ((K truth g)⁻¹ *ᵥ (X g v).ofLp) ∂Q) →
    let f := fun (w : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.ofLp
    let ℒ := fun (J : ℕ) ω z ↦ ∑ j : Fin J, f (s j.val ω) z
    let score := fun w ↦ gradient (f w) truth.val
    let I : Matrix (Fin (p+3)) (Fin (p+3)) ℝ := fun i j ↦ ∫ w, score w i*score w j ∂(Q ⊗ₘ κ truth)
    I.PosDef → ∀ δ : ℝ, 0 < δ → ∃ A B k : ℝ, 0 < k ∧ ∀ᶠ j : ℕ in atTop,
      μ.real {w | ¬LikelihoodBounds (fun z : Θ ↦ √(j:ℝ)*‖z.val-truth.val‖)
        (fun z ↦ ℒ j w z.val-ℒ j w truth.val) A B k} < δ := by
  intro D K a ha hA f ℒ score I hp
  let P := Q ⊗ₘ κ truth
  let H := fun (z : Θ) ↦ ∫ d, iteratedFDeriv ℝ 2 (f d) z.val ∂P
  let emp := fun (J : ℕ) w (z : Θ) ↦ (J:ℝ)⁻¹ • ∑ j : Fin J, iteratedFDeriv ℝ 2 (f (s j.val w)) z.val
  let Δ := fun (J : ℕ) w ↦ (√(J:ℝ))⁻¹ • ∑ j : Fin J, score (s j.val w)
  let : CompactSpace Θ := isCompact_iff_compactSpace.mp hcΘ
  have pair := fun i j (h : i ≠ j) ↦ ind.indepFun h
  have mem := (MaternContrast.gp_centered_score hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx).1
  obtain ⟨k,hk,coercive⟩ := fisher_coercive hp
  have neg (v : Parameter (p+3)) : H truth (fun _ ↦ v) ≤ -k*‖v‖^2 := by
    have h := MaternInformation.gp_information hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx v v
    have eqv : Fin.cons (α := fun _ : Fin 2 ↦ Parameter (p+3)) v (fun _ ↦ v) = fun _ ↦ v := by
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [eqv] at h
    change -(H truth (fun _ ↦ v)) = ∫ w, _ ∂P at h
    have d := directional_information P score mem v
    simp only [score,inner_gradient_left,sq] at d
    linarith only [h,d,coercive v]
  obtain ⟨r,hr,curv⟩ := MaternLAN.gp_local_curvature hc N p Θ hcΘ model Q n hn loc hl X B bX truth.val hx
    (κ truth) (law truth) obs mX μ s iid pair k hk neg
  obtain ⟨c,hc',remote⟩ := MaternContrast.gp_remote_likelihood hc N p Θ hcΘ model Q n hn loc hl X B bX
    truth κ law obs mX hA₄ hx μ s iid pair a ha hA r hr
  obtain ⟨cH,uniform⟩ := MaternLAN.gp_uniform_laws hc N p Θ hcΘ model Q n hn loc hl X B bX truth.val hx
    (κ truth) (law truth) obs mX μ s iid pair 2
  have coH : Continuous H := cH
  obtain ⟨zmax,_,hmaximum⟩ := isCompact_univ.exists_isMaxOn ⟨truth,mem_univ _⟩ coH.norm.continuousOn
  have hmax (z : Θ) : ‖H z‖ ≤ ‖H zmax‖ := hmaximum (mem_univ z)
  let C := ‖H zmax‖+1
  have Cpos : 0 ≤ C := by dsimp [C]; positivity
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
  obtain ⟨_,clt,tight⟩ := ScoreCLT.gp_score_clt hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX
    hx μ s iid ind
  apply bounds_in_probability μ truth (fun j w z ↦ ℒ j w z.val) cl ml (fun j w ↦ ‖Δ j w‖)
    (fun j ↦ ((Finset.aemeasurable_fun_sum Finset.univ fun (i : Fin j) _ ↦
      ((iid i.val).memLp_comp mem).aemeasurable).const_smul ((√(j:ℝ))⁻¹)).norm) (fun δ hδ ↦ by
      obtain ⟨A,hA',h⟩ := tight δ hδ
      exact ⟨A,hA',Eventually.of_forall h⟩)
  intro A hA'
  let diam := Metric.diam Θ + 1
  have hd : 0 < diam := by dsimp [diam]; linarith [Metric.diam_nonneg (s := Θ)]
  refine ⟨A+C/2,min (k/2/2) (c/diam^2),lt_min (half_pos (half_pos hk)) (by positivity),?_⟩
  filter_upwards [curv,remote,uniform] with w hcj hrj hu
  filter_upwards [hcj,hrj,(tendsto_order.mp hu).2 _ one_pos,eventually_gt_atTop (0:ℕ)] with j hcj hrj hu hj
  intro hscore
  have jp : 0 < (j:ℝ) := by exact_mod_cast hj
  have sp := sqrt_pos.mpr jp
  have square := sq_sqrt jp.le
  have Hess (z : Θ) : iteratedFDeriv ℝ 2 (ℒ j w) z.val = (j:ℝ) • emp j w z := by
    rw [iteratedFDeriv_fun_sum_apply (fun (i : Fin j) _ ↦ reg (s i.val w) z)]
    simp [emp,smul_smul,jp.ne']
  have ce : Continuous (emp j w) := (continuous_finsetSum Finset.univ fun (i : Fin j) _ ↦
    continuous_iff_continuousAt.mpr (fun z ↦ ((reg (s i.val w) z).continuousAt_iteratedFDeriv
      le_rfl).comp continuousAt_subtypeVal)).const_smul ((j:ℝ)⁻¹)
  have hnrm (z : Θ) : ‖emp j w z‖ ≤ C := by
    have dev := (le_ciSup (isCompact_range (ce.sub coH).norm).bddAbove z).trans hu.le
    change ‖emp j w z - H z‖ ≤ 1 at dev
    linarith only [dev,hmax z,norm_sub_norm_le (emp j w z) (H z)]
  refine bounds_from_hessian (r := r) conv truth (ℒ j w) (fun z hz ↦ rL j w ⟨z,hz⟩)
    sp hA'.le Cpos (half_pos hk) hc' hd (fun z ↦ ?_) ?_ (fun z ↦ ?_) (fun z hz v ↦ ?_) (fun z hz ↦ ?_)
  · have h := Metric.dist_le_diam_of_mem hcΘ.isBounded z.property truth.property
    rw [dist_eq_norm] at h; dsimp [diam]; linarith
  · have eqn : (InnerProductSpace.toDual ℝ (Parameter (p+3))) (Δ j w) =
        (√(j:ℝ))⁻¹ • fderiv ℝ (ℒ j w) truth.val := by
      rw [fderiv_fun_sum (fun (i : Fin j) _ ↦ (reg (s i.val w) truth).differentiableAt (by decide))]
      simp [Δ,score,map_sum,toDual_gradient]
    have h := congrArg norm eqn
    change ‖(InnerProductSpace.toDual ℝ (Parameter (p+3))) (Δ j w)‖ = ‖(√(j:ℝ))⁻¹ • fderiv ℝ (ℒ j w) truth.val‖ at h
    simp only [LinearIsometryEquiv.norm_map,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr sp.le)] at h
    apply (div_le_iff₀' sp).mp
    rw [div_eq_inv_mul]
    exact h.ge.trans (by simpa only [Δ,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr sp.le)] using hscore)
  · rw [Hess z,norm_smul,Real.norm_of_nonneg jp.le,square]
    exact mul_le_mul_of_nonneg_left (hnrm z) jp.le
  · rw [Hess z,square]
    change (j:ℝ)*emp j w z _ ≤ _
    have h := mul_le_mul_of_nonneg_left (hcj z hz v) jp.le
    change (j:ℝ)*emp j w z _ ≤ _ at h
    linarith only [h]
  · simpa only [square] using hrj z hz

end Camel.FisherLocalization
