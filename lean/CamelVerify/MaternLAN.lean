module

public import CamelVerify.MaternRegularity
public import CamelVerify.MaternDeployment
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Taylor control at the local asymptotic normality scaling. -/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Camel.MaternLAN

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Lagrange remainder on a closed segment, with the exact coefficient one sixth. -/
theorem cubic_remainder (f : V → ℝ) (x v : V) (A : ℝ)
    (reg : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 3 f (x+t • v))
    (bound : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ 3 f (x+t • v)‖ ≤ A) :
    |f (x+v) - f x - fderiv ℝ f x v - (iteratedFDeriv ℝ 2 f x (fun _ ↦ v))/2| ≤ A*‖v‖^3/6 := by
  let path := fun t : ℝ ↦ x+t • v
  let g := f ∘ path
  let I := Icc (0:ℝ) 1
  let jet := fun (q : ℕ) t ↦ iteratedFDeriv ℝ q f (path t) (fun _ ↦ v)
  have ud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have pathD (t : ℝ) : HasDerivAt path v t := by
    simpa [path] using ((hasDerivAt_id t).smul_const v).const_add x
  have smooth (t) (ht : t ∈ I) : ContDiffAt ℝ 3 g t := (reg t ht).comp t (by dsimp [path]; fun_prop)
  have step (q : ℕ) (hq : q < 3) (t) (ht : t ∈ I) : HasDerivAt (jet q) (jet (q+1) t) t := by
    have h := (reg t ht).differentiableAt_iteratedFDeriv (m := q) (by exact_mod_cast hq)
    let dir := fun _ : Fin q ↦ v
    have dh : DifferentiableAt ℝ (fun y ↦ iteratedFDeriv ℝ q f y dir) (path t) :=
      h.continuousMultilinear_apply_const dir
    have eqn : jet (q+1) t = fderiv ℝ (fun y ↦ iteratedFDeriv ℝ q f y dir) (path t) v :=
      h.iteratedFDeriv_succ_apply_left' (m := fun _ ↦ v)
    rw [eqn]
    exact dh.hasFDerivAt.comp_hasDerivAt t (pathD t)
  have jetEq (q : ℕ) (hq : q ≤ 3) (t) (ht : t ∈ I) : iteratedDerivWithin q g I t = jet q t := by
    induction q generalizing t with
    | zero => simp [jet,g]
    | succ q ih =>
      rw [iteratedDerivWithin_succ]
      rw [derivWithin_congr (fun y hy ↦ ih (by omega) y hy) (ih (by omega) t ht)]
      exact (step q (by omega) t ht).hasDerivWithinAt.derivWithin (ud t ht)
  have sm : ContDiffOn ℝ 3 g (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; exact fun t ht ↦ (smooth t ht).contDiffWithinAt
  obtain ⟨t,ht,eqn⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) zero_ne_one sm
  rw [uIoo_of_lt zero_lt_one] at ht
  have ht' : t ∈ I := ⟨ht.1.le,ht.2.le⟩
  have h0 : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have d3 := (iteratedDerivWithin_eq_iteratedDeriv ud (smooth t ht') ht').symm.trans (jetEq 3 le_rfl t ht')
  rw [uIcc_of_le zero_le_one] at eqn
  change g 1 - taylorWithinEval g (1+1) I 0 1 = _ at eqn
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,
    jetEq 1 (by decide) 0 h0,jetEq 2 (by decide) 0 h0,d3] at eqn
  norm_num [g,path,jet,Nat.factorial] at eqn
  have e : f (x+v) - f x - fderiv ℝ f x v - (iteratedFDeriv ℝ 2 f x (fun _ ↦ v))/2 =
      jet 3 t / 6 := by dsimp [jet,path]; linarith only [eqn]
  rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact ((iteratedFDeriv ℝ 3 f (path t)).le_opNorm_mul_pow_of_le (m := fun _ ↦ v)
    (by simp)).trans (mul_le_mul_of_nonneg_right (bound t ht') (by positivity))

/-- The finite-sample, compact-uniform LAN inequality with empirical Hessian and
cubic terms kept separate. The reference information can be any bilinear form. -/
theorem local_likelihood_bound {J : ℕ} (hJ : 0 < J) (f : Fin J → V → ℝ) (x : V)
    (I : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) ℝ) (F : Fin J → ℝ)
    (M : ℝ) (_hM : 0 ≤ M)
    (reg : ∀ h : V, ‖h‖ ≤ M → ∀ j t, t ∈ Icc (0:ℝ) 1 →
      ContDiffAt ℝ 3 (f j) (x + t • ((√(J:ℝ))⁻¹ • h)))
    (bound : ∀ h : V, ‖h‖ ≤ M → ∀ j t, t ∈ Icc (0:ℝ) 1 →
      ‖iteratedFDeriv ℝ 3 (f j) (x + t • ((√(J:ℝ))⁻¹ • h))‖ ≤ F j) :
    let L := fun y ↦ ∑ j, f j y
    let Δ := (√(J:ℝ))⁻¹ • ∑ j, fderiv ℝ (f j) x
    let E := (J:ℝ)⁻¹ • ∑ j, iteratedFDeriv ℝ 2 (f j) x + I
    ∀ h : V, ‖h‖ ≤ M →
      |L (x+(√(J:ℝ))⁻¹ • h)-L x-Δ h+I (fun _ ↦ h)/2| ≤
        M^2/2*‖E‖ + M^3/(6*√(J:ℝ))*((J:ℝ)⁻¹ * ∑ j, F j) := by
  intro L Δ E h hh
  let t := √(J:ℝ)
  let v := t⁻¹ • h
  have jpos : 0 < (J:ℝ) := by exact_mod_cast hJ
  have ht : 0 < t := sqrt_pos.mpr jpos
  have sq : t^2 = (J:ℝ) := sq_sqrt jpos.le
  have scale (j : Fin J) :
      iteratedFDeriv ℝ 2 (f j) x (fun _ ↦ v) =
        (J:ℝ)⁻¹ * iteratedFDeriv ℝ 2 (f j) x (fun _ ↦ h) := by
    have eqn := (iteratedFDeriv ℝ 2 (f j) x).toMultilinearMap.map_smul_univ (fun _ ↦ t⁻¹) (fun _ ↦ h)
    simpa [v,sq,← inv_pow] using eqn
  let r := fun j ↦ f j (x+v)-f j x-fderiv ℝ (f j) x v-iteratedFDeriv ℝ 2 (f j) x (fun _ ↦ v)/2
  have e (j) : |r j| ≤ F j*‖v‖^3/6 := cubic_remainder _ _ _ _ (reg h hh j) (bound h hh j)
  have exactForm : L (x+v)-L x-Δ h+I (fun _ ↦ h)/2 = (∑ j, r j)+E (fun _ ↦ h)/2 := by
    simp only [r,Finset.sum_sub_distrib,scale,← Finset.sum_div,← Finset.mul_sum,L,Δ,E,v,
      smul_apply,sum_apply,ContinuousLinearMap.map_smul,
      add_apply,smul_eq_mul,t]
    ring
  have fres (j) : 0 ≤ F j := (norm_nonneg _).trans (bound h hh j 0 ⟨le_rfl,zero_le_one⟩)
  have rem : |∑ j, r j| ≤ M^3/(6*t)*((J:ℝ)⁻¹ * ∑ j, F j) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j _ ↦ e j).trans ?_)
    rw [← Finset.sum_div,← Finset.sum_mul,show ‖v‖ = t⁻¹*‖h‖ from
      (norm_smul ..).trans (by rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.le)])]
    calc _ ≤ (∑ j, F j) * (t⁻¹*M)^3/6 := by gcongr; exact Finset.sum_nonneg fun j _ ↦ fres j
         _ = _ := by rw [← sq]; field_simp
  rw [show √(J:ℝ) = t from rfl,show t⁻¹ • h = v from rfl,exactForm]
  apply (abs_add_le ..).trans
  have eh := E.le_opNorm (fun _ : Fin 2 ↦ h)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.norm_eq_abs] at eh
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have m2 := pow_le_pow_left₀ (norm_nonneg h) hh 2
  linarith [mul_le_mul_of_nonneg_left m2 (norm_nonneg E)]

open MaternScoreTail MaternAnalytic

/-- The finite-sample LAN bound of the paper for actual Matérn groups, on every
fixed ball of local alternatives once it lies in the parameter domain. -/
theorem gp_local_likelihood_bound {L : Type*} [PseudoMetricSpace L] {sites : Set L} (hc : IsCompact sites)
    (N p : ℕ) (Θ : Set (Parameter (p+3))) (hcΘ : IsCompact Θ)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ Θ, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          exp (z ⟨p, by omega⟩) * Matern.corr (sqrt 3 * dist (l i) (l j) * exp (-z ⟨p+1,by omega⟩))) 
    (x : Parameter (p+3)) (hx : x ∈ interior Θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ᶠ J : ℕ in atTop,
      ∀ n : Fin J → ℕ, (∀ j, n j ≤ N) →
      ∀ loc : (j : Fin J) → Fin (n j) → L, (∀ j i, loc j i ∈ sites) →
      ∀ (Y : (j : Fin J) → Parameter (n j)) (X : (j : Fin J) → Parameter p →L[ℝ] Parameter (n j))
        (I : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Parameter (p+3)) ℝ),
      let f := fun j (z : Parameter (p+3)) ↦ groupLogLik (loc j) (Y j) (X j) z.ofLp
      let ℒ := fun z ↦ ∑ j, f j z
      let Δ := (√(J:ℝ))⁻¹ • ∑ j, fderiv ℝ (f j) x
      let E := (J:ℝ)⁻¹ • ∑ j, iteratedFDeriv ℝ 2 (f j) x + I
      ∀ h : Parameter (p+3), ‖h‖ ≤ M →
        |ℒ (x+(√(J:ℝ))⁻¹ • h)-ℒ x-Δ h+I (fun _ ↦ h)/2| ≤
        M^2/2*‖E‖ + M^3/(6*√(J:ℝ))*((J:ℝ)⁻¹ * ∑ j, C*(1+‖Y j‖^2+‖X j‖^2)) := by
  obtain ⟨_,_,A,_,_,pos,regular⟩ := MaternRegularity.gp_analytic hc N p Θ hcΘ model
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨A 3,pos 3,?_⟩
  intro M hM
  have lim := (tendsto_inv_atTop_zero.comp
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const M
  have small : ∀ᶠ J : ℕ in atTop, (√(J:ℝ))⁻¹*M < ε := (tendsto_order.mp (by simpa using lim :
    Tendsto (fun J : ℕ ↦ (√(J:ℝ))⁻¹*M) atTop (𝓝 0))).2 _ hε
  filter_upwards [small,eventually_gt_atTop (0:ℕ)] with J hsmall hJ
  intro n hn loc hl Y X I f ℒ Δ E
  have inside (h : Parameter (p+3)) (hh : ‖h‖ ≤ M) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      x+t • ((√(J:ℝ))⁻¹ • h) ∈ Θ := by
    apply ball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,
      Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
    apply lt_of_le_of_lt _ hsmall
    calc t*((√(J:ℝ))⁻¹*‖h‖) ≤ 1*((√(J:ℝ))⁻¹*M) := by gcongr; exact ht.2
         _ = _ := one_mul _
  apply local_likelihood_bound hJ f x I _ M hM
  · intro h hh j t ht
    let z := x+t • ((√(J:ℝ))⁻¹ • h)
    obtain ⟨P,hP,hG,hCov⟩ := model _ (hn j) (loc j) (hl j) z (inside h hh t ht)
    let := hP
    exact realLogLik_contDiffAt_order 3 _ _ _ _ _ _ _ _ (correlation_psd P (fun i y ↦ y i)
      (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) hCov)
  · intro h hh j t ht
    obtain ⟨_,_,_,der⟩ := regular _ (hn j) (loc j) (hl j) (Y j) (X j)
    exact der 3 _ (inside h hh t ht)

open ProbabilityTheory

private theorem iid_average {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure D) (s : ℕ → Ω → D)
    (law : ∀ j, HasLaw (s j) P μ) (ind : ∀ i j, i ≠ j → IndepFun (s i) (s j) μ)
    (b : D → E) (ib : Integrable b P) :
    ∀ᵐ ω ∂μ, Tendsto (fun J : ℕ ↦ (J:ℝ)⁻¹ • ∑ j : Fin J, b (s j.val ω)) atTop (𝓝 (∫ w, b w ∂P)) := by
  have mb (j) : AEMeasurable b (μ.map (s j)) := by
    rw [(law j).map_eq]
    exact ib.aestronglyMeasurable.aemeasurable
  have lim := strong_law_ae (fun j ↦ b ∘ s j) ((law 0).integrable_comp ib)
    (fun i j hij ↦ (ind i j hij).comp₀ (law i).aemeasurable (law j).aemeasurable (mb i) (mb j)) (fun i ↦ ((law i).identDistrib (law 0)).comp_of_aemeasurable (mb i))
  rw [(law 0).integral_comp ib.aestronglyMeasurable] at lim
  filter_upwards [lim] with ω hω
  convert hω using 1
  funext J
  exact congrArg ((J:ℝ)⁻¹ • ·) (Fin.sum_univ_eq_sum_range (fun i ↦ b (s i ω)) J)

/-- Almost sure compact-uniform LAN reduction for one infinite iid sequence.
The empirical Hessian and cubic envelope obey the Banach-valued and scalar strong
laws. The expected negative Hessian is named explicitly in the premise. -/
theorem iid_lan_limit {Ω D E T : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Nonempty T] (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure D) (s : ℕ → Ω → D)
    (law : ∀ j, HasLaw (s j) P μ) (ind : ∀ i j, i ≠ j → IndepFun (s i) (s j) μ)
    (B : D → E) (ib : Integrable B P) (I : E) (info : (∫ w, B w ∂P) = -I)
    (F : D → ℝ) (iF : Integrable F P)
    (M : ℝ) (R : ℕ → Ω → T → ℝ)
    (est : ∀ ω, ∀ᶠ J : ℕ in atTop, ∀ t, |R J ω t| ≤
      M^2/2*‖(J:ℝ)⁻¹ • ∑ j : Fin J, B (s j.val ω) + I‖ +
      M^3/(6*√(J:ℝ))*((J:ℝ)⁻¹ * ∑ j : Fin J, F (s j.val ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun J ↦ ⨆ t, |R J ω t|) atTop (𝓝 0) := by
  filter_upwards [iid_average μ P s law ind B ib,iid_average μ P s law ind F iF] with ω hB hF
  rw [info] at hB
  have zero := (hB.add_const I).norm.const_mul (M^2/2)
  have small := (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul (M^3/6)
  have lim := zero.add (small.mul hF)
  simp only [neg_add_cancel,norm_zero,mul_zero,zero_mul,add_zero,smul_eq_mul] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards [est ω] with J hJ
    exact (abs_nonneg _).trans (le_ciSup (show BddAbove (Set.range fun t ↦ |R J ω t|) from
      ⟨_,by rintro _ ⟨t,rfl⟩; exact hJ t⟩) (Classical.arbitrary T))
  · filter_upwards [est ω] with J hJ
    apply ciSup_le fun t ↦ (hJ t).trans_eq ?_
    simp only [Function.comp_apply]
    ring

open MaternDeployment

/-- The finite-dimensional space of physical parameter derivative tensors. -/
theorem form_dim (p q : ℕ) : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ Parameter (p+3)) ℝ) := by
    induction q with
    | zero =>
      let e := continuousMultilinearCurryFin0 ℝ (Parameter (p+3)) ℝ
      exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
    | succ q ih =>
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q+1) ↦ Parameter (p+3)) ℝ
      exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective


/-- Uniform local quadratic expansion of the exact iid Matérn likelihood on
every fixed ball. The quadratic form is the expected negative Hessian.
The conditional Gaussian model supplies the integrable envelope. -/
theorem gp_iid_lan {Ω G L : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [PseudoMetricSpace L]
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
    (truth : Parameter (p+3)) (hx : truth ∈ interior Θ)
    (κ : Kernel G (Parameter N)) [IsMarkovKernel κ]
    (law : ∀ g, κ g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ truth (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (truth ⟨p+1, by omega⟩) (exp (truth ⟨p, by omega⟩)) (exp (truth ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (obs : ObservedGroup (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1)
      (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1))
    (mX : Measurable (fun g ↦ ‖X g‖))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℕ → Ω → G × Parameter N)
    (iidLaw : ∀ j, HasLaw (s j) (Q ⊗ₘ κ) μ) (ind : ∀ i j, i ≠ j → IndepFun (s i) (s j) μ) :
    let f := fun (w : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.ofLp
    let I := -(∫ w, iteratedFDeriv ℝ 2 (f w) truth ∂(Q ⊗ₘ κ))
    let ℒ := fun J ω z ↦ ∑ j : Fin J, f (s j.val ω) z
    let Δ := fun (J : ℕ) ω ↦ (√(J:ℝ))⁻¹ • ∑ j : Fin J, fderiv ℝ (f (s j.val ω)) truth
    ∀ M : ℝ, 0 ≤ M → ∀ᵐ ω ∂μ, Tendsto (fun J ↦ ⨆ h : {h : Parameter (p+3) // ‖h‖ ≤ M},
      |ℒ J ω (truth+(√(J:ℝ))⁻¹ • h.val)-ℒ J ω truth-Δ J ω h.val+I (fun _ ↦ h.val)/2|) atTop (𝓝 0) := by
  intro f I ℒ Δ M hM
  let : Nonempty {h : Parameter (p+3) // ‖h‖ ≤ M} := ⟨⟨0,by simpa using hM⟩⟩
  have := form_dim p 2
  borelize (ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Parameter (p+3)) ℝ)
  let P := Q ⊗ₘ κ
  let H := fun w : G × Parameter N ↦ 1+‖w.2‖^2+‖X w.1‖^2
  let b := fun w ↦ iteratedFDeriv ℝ 2 (f w) truth
  have ht := interior_subset hx
  have hH : Integrable H P := (MaternSpectral.gp_envelope Q n hn loc κ X mX B bX
    (WithLp.toLp 2 (fun j ↦ truth (Fin.castAdd 3 j))) (truth ⟨p+1,by omega⟩)
    (truth ⟨p,by omega⟩) (truth ⟨p+2,by omega⟩)
    (fun g ↦ model _ (hn g) (loc g) (hl g) truth ht) law).1.integrable (by norm_num)
  have mb : Measurable b := MaternRegularity.group_derivative_measurable 2 _ _ _ _ obs truth (by
    intro w
    obtain ⟨P',hP,hG,cov⟩ := model _ (hn w.1) (loc w.1) (hl w.1) truth ht
    let := hP
    exact correlation_psd P' (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) cov)
  have dom (w : G × Parameter N) : 1+‖active (hn w.1) w.2‖^2+‖X w.1‖^2 ≤ H w := by
    dsimp [H]
    linarith [active_sq_le (hn w.1) w.2]
  obtain ⟨_,_,A,_,_,pos,reg⟩ := MaternRegularity.gp_analytic hc N p Θ hcΘ model
  have ib : Integrable b P := (hH.const_mul (A 2)).mono' mb.aestronglyMeasurable (ae_of_all _ fun w ↦ by
    obtain ⟨_,_,_,der⟩ := reg _ (hn w.1) (loc w.1) (hl w.1) (active (hn w.1) w.2) (X w.1)
    exact (der 2 truth ht).trans (mul_le_mul_of_nonneg_left (dom w) (pos 2).le))
  obtain ⟨C,hC,finite⟩ := gp_local_likelihood_bound hc N p Θ hcΘ model truth hx
  apply iid_lan_limit μ P s iidLaw ind b ib I (by simp [I,b,P]) (fun w ↦ C*H w) (hH.const_mul C) M _
  intro ω
  filter_upwards [finite M hM] with J hJ
  intro h
  have hfin := hJ (fun j ↦ n (s j.val ω).1) (fun j ↦ hn _) (fun j ↦ loc (s j.val ω).1)
    (fun j ↦ hl _) (fun j ↦ active (hn (s j.val ω).1) (s j.val ω).2) (fun j ↦ X (s j.val ω).1)
    I h.val h.property
  apply hfin.trans
  gcongr with j
  exact dom _

/-- Banach-valued strong law on the compact parameter set. Coordinate measurability
and a single integrable uniform envelope suffice. -/
theorem continuous_family_slln {D Ω T E : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (P : Measure D) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : ℕ → Ω → D) (law : ∀ j, HasLaw (s j) P μ) (ind : ∀ i j, i ≠ j → IndepFun (s i) (s j) μ)
    (b : D → C(T,E)) (mb : ∀ t, Measurable fun d ↦ b d t) (H : D → ℝ) (iH : Integrable H P)
    (pH : ∀ d, 0 ≤ H d) (dom : ∀ d t, ‖b d t‖ ≤ H d) :
    Continuous (fun t ↦ ∫ w, b w t ∂P) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun J : ℕ ↦ ⨆ t, ‖(J:ℝ)⁻¹ • ∑ j : Fin J, b (s j.val ω) t -
      ∫ w, b w t ∂P‖) atTop (𝓝 0) := by
  have m : Measurable b := ContinuousMap.measurable_iff_eval.mpr mb
  have ib : Integrable b P := iH.mono' m.aestronglyMeasurable (ae_of_all _ fun d ↦
    (ContinuousMap.norm_le (b d) (pH d)).mpr (dom d))
  constructor
  · simpa only [← ContinuousMap.integral_apply ib] using (∫ w, b w ∂P).continuous
  filter_upwards [iid_average μ P s law ind b ib] with ω hω
  have lim := (hω.sub_const (∫ w, b w ∂P)).norm
  simp only [sub_self,norm_zero] at lim
  convert lim using 1
  funext J
  rw [ContinuousMap.norm_eq_iSup_norm]
  congr 1
  funext t
  simp [ContinuousMap.integral_apply ib]

set_option backward.isDefEq.respectTransparency false in
/-- The iid uniform laws on the full compact parameter set for every fixed order
of the likelihood derivative, including the value, score and Hessian. -/
theorem gp_uniform_laws {Ω G L : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [PseudoMetricSpace L]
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
    (truth : Parameter (p+3)) (hx : truth ∈ interior Θ)
    (κ : Kernel G (Parameter N)) [IsMarkovKernel κ]
    (law : ∀ g, κ g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ truth (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (truth ⟨p+1, by omega⟩) (exp (truth ⟨p, by omega⟩)) (exp (truth ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (obs : ObservedGroup (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1)
      (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1))
    (mX : Measurable (fun g ↦ ‖X g‖))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℕ → Ω → G × Parameter N)
    (iidLaw : ∀ j, HasLaw (s j) (Q ⊗ₘ κ) μ) (ind : ∀ i j, i ≠ j → IndepFun (s i) (s j) μ) :
    let f := fun (w : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.ofLp
    ∀ q : ℕ, Continuous (fun z : Θ ↦ ∫ w, iteratedFDeriv ℝ q (f w) z.val ∂(Q ⊗ₘ κ)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun J : ℕ ↦ ⨆ z : Θ,
      ‖(J:ℝ)⁻¹ • ∑ j : Fin J, iteratedFDeriv ℝ q (f (s j.val ω)) z.val -
        ∫ w, iteratedFDeriv ℝ q (f w) z.val ∂(Q ⊗ₘ κ)‖) atTop (𝓝 0) := by
  intro f q
  let : CompactSpace Θ := isCompact_iff_compactSpace.mp hcΘ
  have := form_dim p q
  borelize (ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ Parameter (p+3)) ℝ)
  let P := Q ⊗ₘ κ
  let H := fun w : G × Parameter N ↦ 1+‖w.2‖^2+‖X w.1‖^2
  have ht := interior_subset hx
  have hH : Integrable H P := (MaternSpectral.gp_envelope Q n hn loc κ X mX B bX
    (WithLp.toLp 2 (fun j ↦ truth (Fin.castAdd 3 j))) (truth ⟨p+1,by omega⟩)
    (truth ⟨p,by omega⟩) (truth ⟨p+2,by omega⟩)
    (fun g ↦ model _ (hn g) (loc g) (hl g) truth ht) law).1.integrable (by norm_num)
  have ps (g : G) (z : Θ) : Matrix.PosSemidef (n := Fin (n g)) (fun i j ↦
      Matern.corr (sqrt 3*dist (loc g i) (loc g j)*exp (-z.val ⟨p+1,by omega⟩))) := by
    obtain ⟨P',hP,hG,cov⟩ := model _ (hn g) (loc g) (hl g) z.val z.property
    let := hP
    exact correlation_psd P' (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) cov
  let b (w : G × Parameter N) : C(Θ, ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ Parameter (p+3)) ℝ) :=
    ⟨fun z ↦ iteratedFDeriv ℝ q (f w) z.val,continuous_iff_continuousAt.mpr (fun z ↦ by
      have reg : ContDiffAt ℝ q (f w) z.val := realLogLik_contDiffAt_order q _ _ _ _ _ _ _ _ (ps w.1 z)
      exact (reg.continuousAt_iteratedFDeriv le_rfl).comp continuousAt_subtypeVal)⟩
  obtain ⟨_,_,A,_,_,pos,reg⟩ := MaternRegularity.gp_analytic hc N p Θ hcΘ model
  refine continuous_family_slln P μ s iidLaw ind b ?_ (fun w ↦ A q * H w) (hH.const_mul (A q)) ?_ ?_
  · intro z
    exact MaternRegularity.group_derivative_measurable q _ _ _ _ obs z.val (fun w ↦ ps w.1 z)
  · intro w
    exact mul_nonneg (pos q).le (by dsimp [H]; positivity)
  · intro w z
    obtain ⟨_,_,_,der⟩ := reg _ (hn w.1) (loc w.1) (hl w.1) (active (hn w.1) w.2) (X w.1)
    apply (der q z.val z.property).trans (mul_le_mul_of_nonneg_left _ (pos q).le)
    dsimp [H]
    linarith [active_sq_le (hn w.1) w.2]

/-- Local empirical Hessian coercivity on a deterministic neighborhood, once the
negative population Hessian at truth has the stipulated eigenvalue bound. -/
theorem gp_local_curvature {Ω G L : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [PseudoMetricSpace L]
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
    (truth : Parameter (p+3)) (hx : truth ∈ interior Θ)
    (κ : Kernel G (Parameter N)) [IsMarkovKernel κ]
    (law : ∀ g, κ g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ truth (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (truth ⟨p+1, by omega⟩) (exp (truth ⟨p, by omega⟩)) (exp (truth ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (obs : ObservedGroup (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1)
      (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1))
    (mX : Measurable (fun g ↦ ‖X g‖))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℕ → Ω → G × Parameter N)
    (iidLaw : ∀ j, HasLaw (s j) (Q ⊗ₘ κ) μ) (ind : ∀ i j, i ≠ j → IndepFun (s i) (s j) μ) :
    let f := fun (w : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.ofLp
    let B := fun (z : Θ) ↦ ∫ w, iteratedFDeriv ℝ 2 (f w) z.val ∂(Q ⊗ₘ κ)
    let x : Θ := ⟨truth,interior_subset hx⟩
    ∀ kappa : ℝ, 0 < kappa → (∀ v : Parameter (p+3), B x (fun _ ↦ v) ≤ -kappa*‖v‖^2) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ z : Θ, dist z.val truth ≤ ε →
      ∀ v : Parameter (p+3), ((J:ℝ)⁻¹ • ∑ j : Fin J, iteratedFDeriv ℝ 2 (f (s j.val ω)) z.val)
        (fun _ ↦ v) ≤ -(kappa/2)*‖v‖^2 := by
  intro f B x kappa pos neg
  obtain ⟨cm,lim⟩ := gp_uniform_laws hc N p Θ hcΘ model Q n hn loc hl X _ bX truth hx κ law obs mX μ s iidLaw ind 2
  have cc : Continuous B := cm
  obtain ⟨r,hr,near⟩ := Metric.continuousAt_iff.mp (cc.continuousAt (x := x)) (kappa/4) (by positivity)
  let : CompactSpace Θ := isCompact_iff_compactSpace.mp hcΘ
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [lim] with ω hω
  filter_upwards [(tendsto_order.mp hω).2 (kappa/4) (by positivity)] with J hJ
  let b := fun (z : Θ) ↦ (J:ℝ)⁻¹ • ∑ j : Fin J, iteratedFDeriv ℝ 2 (f (s j.val ω)) z.val
  have c (w : G × Parameter N) : Continuous (fun z : Θ ↦ iteratedFDeriv ℝ 2 (f w) z.val) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨P',hp,hG,cov⟩ := model _ (hn w.1) (loc w.1) (hl w.1) z.val z.property
    let := hp
    have reg : ContDiffAt ℝ 2 (f w) z.val := realLogLik_contDiffAt_order 2 _ _ _ _ _ _ _ _
      (correlation_psd P' (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) cov)
    exact (reg.continuousAt_iteratedFDeriv (k := 2) le_rfl).comp continuousAt_subtypeVal
  have cb : Continuous b := (continuous_finsetSum _ fun (j : Fin J) _ ↦ c (s j.val ω)).const_smul ((J:ℝ)⁻¹)
  have bd := (isCompact_range (cb.sub cc).norm).bddAbove
  intro z hz v
  have empirical : ‖b z - B z‖ ≤ kappa/4 := (le_ciSup bd z).trans hJ.le
  have localPop : ‖B z - B x‖ ≤ kappa/4 := by
    rw [← dist_eq_norm]
    exact (near (show dist z x < r from hz.trans_lt (half_lt_self hr))).le
  have total : ‖b z-B x‖ ≤ kappa/2 := by
    calc _ ≤ ‖b z-B z‖+‖B z-B x‖ := by
           simpa only [dist_eq_norm] using dist_triangle (b z) (B z) (B x)
         _ ≤ _ := by linarith
  have op := (b z - B x).le_opNorm (fun _ : Fin 2 ↦ v)
  simp only [sub_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.norm_eq_abs] at op
  have t := mul_le_mul_of_nonneg_right total (sq_nonneg ‖v‖)
  change b z (fun _ ↦ v) ≤ _
  linarith only [(abs_le.mp (op.trans t)).2,neg v]

end Camel.MaternLAN
