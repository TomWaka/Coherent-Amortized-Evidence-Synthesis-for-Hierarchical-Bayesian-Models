module

public import CamelVerify.MaternTransfer

/-! Uniform physical parameter derivatives on any compact parameter set. -/

@[expose] public section

open Set Filter Real MeasureTheory
open scoped Topology ContDiff

namespace Camel.MaternRegularity

open MaternAnalytic MaternScoreTail

private theorem partial_smooth {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : A → V → ℝ) (q : ℕ)
    {a : A} {z : V} (h : ContDiffAt ℝ ∞ (Function.uncurry f) (a,z)) :
    ContDiffAt ℝ ∞ (fun x : A × V ↦ iteratedFDeriv ℝ q (f x.1) x.2) (a,z) := by
  induction q with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ V ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ h
  | succ q ih =>
    have hh : ContDiffAt ℝ ∞ (fun w : (A × V) × V ↦ iteratedFDeriv ℝ q (f w.1.1) w.2) ((a,z),z) :=
      ih.comp (f := fun w : (A × V) × V ↦ (w.1.1,w.2)) ((a,z),z) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have g := hh.fderiv (g := Prod.snd) (f := fun (x : A × V) y ↦ iteratedFDeriv ℝ q (f x.1) y)
      (m := ∞) contDiffAt_snd (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q+1) ↦ V) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ g

private abbrev Data (n p : ℕ) := (Fin n → Fin n → ℝ) × ((Fin n → ℝ) × ((Fin n → Fin p → ℝ) × ℝ))

/-- Smooth normalized likelihood. The last scalar rescales the log determinant and
normalizing constant together with the quadratic term. -/
private noncomputable def scaled {n p d : ℕ} (u s t : Fin d) (b : Fin p → Fin d)
    (a : Data n p) (z : Parameter d) :=
  let K := Identification.covariance a.1 (z s) (exp (z u)) (exp (z t))
  let v := fun i ↦ a.2.1 i - ∑ k, a.2.2.1 i k * z (b k)
  Neg.neg ((∑ i, ∑ j, v i * K⁻¹ i j * v j) + a.2.2.2^2 * (log K.det + (n:ℝ)*log (2*Real.pi)))/2

private theorem det_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {K : E → Matrix (Fin n) (Fin n) ℝ} {w : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun x ↦ K x i j) w) : ContDiffAt ℝ ∞ (fun x ↦ (K x).det) w := by
  simp_rw [Matrix.det_apply']; fun_prop

private theorem scaled_smooth {n p d : ℕ} (u s t : Fin d) (b : Fin p → Fin d)
    (a : Data n p) (z : Parameter d)
    (ps : Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (a.1 i j*exp (-z s)))) :
    ContDiffAt ℝ ∞ (Function.uncurry (scaled u s t b)) (a,z) := by
  let K := fun x : Data n p × Parameter d ↦ Identification.covariance x.1.1 (x.2 s) (exp (x.2 u)) (exp (x.2 t))
  let R : Distances n := fun i j ↦ Matern.corr (a.1 i j*exp (-z s))
  have pos : (K (a,z)).PosDef := by
    have eqn : K (a,z) = exp (z u) • R + exp (z t) • 1 := by
      ext i j
      change _ + (if i=j then _ else _) = _ * R i j + _ * (1 : Distances n) i j
      by_cases h : i=j <;> simp [Matrix.one_apply,h,R]
    rw [eqn]
    exact Matrix.PosDef.posSemidef_add (ps.smul (exp_nonneg _)) (Matrix.PosDef.one.smul (exp_pos _))
  have nz := pos.det_pos.ne'
  have coord (i : Fin d) : ContDiffAt ℝ ∞ (fun x : Data n p × Parameter d ↦ x.2 i) (a,z) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffAt
  have entries (i j : Fin n) : ContDiffAt ℝ ∞ (fun x ↦ K x i j) (a,z) := by
    by_cases h : i=j <;> simp only [K,Identification.covariance,Matern.corr,h,↓reduceIte] <;> fun_prop
  have hd := det_smooth entries
  have inv (i j : Fin n) : ContDiffAt ℝ ∞ (fun x ↦ (K x)⁻¹ i j) (a,z) := by
    have adj : ContDiffAt ℝ ∞ (fun x ↦ (K x).adjugate i j) (a,z) := by
      simp_rw [Matrix.adjugate_apply]
      apply det_smooth
      intro k l
      by_cases hk : k=j
      · subst k; simp_rw [Matrix.updateRow_self]; exact contDiffAt_const
      · simp_rw [Matrix.updateRow_ne hk]; exact entries k l
    simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact (hd.inv nz).mul adj
  let v := fun (x : Data n p × Parameter d) i ↦ x.1.2.1 i - ∑ k, x.1.2.2.1 i k*x.2 (b k)
  have hv (i : Fin n) : ContDiffAt ℝ ∞ (fun x ↦ v x i) (a,z) := by dsimp [v]; fun_prop
  have quad : ContDiffAt ℝ ∞ (fun x ↦ ∑ i, ∑ j, v x i*(K x)⁻¹ i j*v x j) (a,z) :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ((hv i).mul (inv i j)).mul (hv j)
  change ContDiffAt ℝ ∞ (fun x ↦ -((∑ i, ∑ j, v x i*(K x)⁻¹ i j*v x j) +
    x.1.2.2.2^2*(log (K x).det+(n:ℝ)*log (2*Real.pi)))/2) (a,z)
  have ht : ContDiffAt ℝ ∞ (fun x : Data n p × Parameter d ↦ x.1.2.2.2^2) (a,z) := by fun_prop
  exact ((quad.add (ht.mul ((hd.log nz).add contDiffAt_const))).neg).div_const 2

private theorem fixed_order {n p d : ℕ} (q : ℕ) {S : Set (Fin n → Fin n → ℝ)} (hc : IsCompact S)
    {Θ : Set (Parameter d)} (hcΘ : IsCompact Θ) (u s t : Fin d) (b : Fin p → Fin d)
    (ps : ∀ D ∈ S, ∀ z ∈ Θ, Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (D i j*exp (-z s)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ S, ∀ z ∈ Θ, ∀ (Y : Parameter n) (X : Parameter p →L[ℝ] Parameter n),
      ‖iteratedFDeriv ℝ q (fun x : Parameter d ↦ realLogLik D u s t b Y.ofLp
        (fun i j ↦ X (EuclideanSpace.single j 1) i) x.ofLp) z‖ ≤ C*(1+‖Y‖^2+‖X‖^2) := by
  let E : Set (Data n p) := S ×ˢ (Icc (fun _ ↦ -1) (fun _ ↦ 1) ×ˢ
    (Icc (fun _ _ ↦ -1) (fun _ _ ↦ 1) ×ˢ Icc 0 1))
  have compact : IsCompact (E ×ˢ Θ) := (hc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).prod hcΘ
  obtain ⟨M,est⟩ := compact.exists_bound_of_continuousOn (f := fun w : Data n p × Parameter d ↦
    iteratedFDeriv ℝ q (scaled u s t b w.1) w.2) (fun w hw ↦
      (partial_smooth (scaled u s t b) q (scaled_smooth u s t b w.1 w.2 (ps _ hw.1.1 _ hw.2))).continuousAt.continuousWithinAt)
  let C := max 0 M
  refine ⟨3*C, by dsimp [C]; positivity, ?_⟩
  intro D hD z hz Y X
  let B := 1+‖Y‖+‖X‖
  let v := B⁻¹
  let mat := fun i j ↦ X (EuclideanSpace.single j 1) i
  let a : Data n p := (D, (fun i ↦ v*Y i), (fun i j ↦ v*mat i j), v)
  have hb : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg Y,norm_nonneg X]
  have hp : 0 < B := zero_lt_one.trans_le hb
  have hv : 0 < v := inv_pos.mpr hp
  have entry {x : ℝ} (h : |x| ≤ B) : |v*x| ≤ 1 := by
    rw [abs_mul,abs_of_pos hv]
    exact (mul_le_mul_of_nonneg_left h hv.le).trans_eq (inv_mul_cancel₀ hp.ne')
  have ay (i : Fin n) : |v*Y i| ≤ 1 := entry ((PiLp.norm_apply_le Y i).trans (by dsimp [B]; linarith [norm_nonneg X]))
  have ax (i : Fin n) (j : Fin p) : |v*mat i j| ≤ 1 := by
    apply entry
    have h := (PiLp.norm_apply_le (X (EuclideanSpace.single j 1)) i).trans (X.le_opNorm _)
    simp [EuclideanSpace.single, PiLp.norm_single] at h
    exact h.trans (by dsimp [B]; linarith [norm_nonneg Y])
  have ha : a ∈ E := ⟨hD, ⟨fun i ↦ (abs_le.mp (ay i)).1, fun i ↦ (abs_le.mp (ay i)).2⟩,
    ⟨fun i j ↦ (abs_le.mp (ax i j)).1, fun i j ↦ (abs_le.mp (ax i j)).2⟩,
    hv.le, inv_le_one_of_one_le₀ hb⟩
  let f := fun x : Parameter d ↦ realLogLik D u s t b Y.ofLp mat x.ofLp
  have eqn : scaled u s t b a = v^2 • f := by
    funext x
    let K : Distances n := Identification.covariance D (x s) (exp (x u)) (exp (x t))
    let e := fun i ↦ Y i - ∑ k, mat i k*x (b k)
    have resid i : v * Y i - ∑ k, (v*mat i k)*x (b k) = v * e i := by
      simp only [e,mul_sub,Finset.mul_sum,mul_assoc]
    have quad : (∑ i, ∑ j, (v * e i) * K⁻¹ i j * (v * e j)) =
        v^2 * ∑ i, ∑ j, e i*K⁻¹ i j*e j := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    change -((∑ i, ∑ j, (v*Y i - ∑ k, (v*mat i k)*x (b k)) * (K⁻¹) i j * (v*Y j - ∑ k, (v*mat j k)*x (b k))) +
      v^2*(log K.det+(n:ℝ)*log (2*Real.pi)))/2 = v^2 * (-( (∑ i, ∑ j, e i*K⁻¹ i j*e j)
      + log K.det+(n:ℝ)*log (2*Real.pi))/2)
    simp_rw [resid,quad]; ring
  have smooth : ContDiffAt ℝ q f z := realLogLik_contDiffAt_order q _ _ _ _ _ _ _ _ (ps D hD z hz)
  have h := (est (a,z) ⟨ha,hz⟩).trans (le_max_right 0 M)
  change ‖iteratedFDeriv ℝ q (scaled u s t b a) z‖ ≤ C at h
  rw [eqn,iteratedFDeriv_const_smul_apply smooth, norm_smul,Real.norm_of_nonneg (sq_nonneg v)] at h
  have he : B^2*v^2 = 1 := by rw [← mul_pow,mul_inv_cancel₀ hp.ne',one_pow]
  have hc' : 0 ≤ C := le_max_left .. 
  change ‖iteratedFDeriv ℝ q f z‖ ≤ _
  calc _ = B^2*(v^2*‖iteratedFDeriv ℝ q f z‖) := by rw [← mul_assoc,he,one_mul]
       _ ≤ B^2*C := mul_le_mul_of_nonneg_left h (sq_nonneg B)
       _ ≤ _ := by
         have hsq : B^2 ≤ 3*(1+‖Y‖^2+‖X‖^2) := by
           dsimp [B]; nlinarith [sq_nonneg (‖Y‖-1),sq_nonneg (‖X‖-1),sq_nonneg (‖Y‖-‖X‖)]
         exact (mul_le_mul_of_nonneg_right hsq hc').trans_eq (by ring)

/-- Uniform holomorphic extension and every order of physical parameter derivative.
The complex tube uses the coordinate maximum norm. The real derivative constant
can depend on its order and is uniform over all responses, designs and group sizes. -/
theorem gp_analytic {L : Type*} [PseudoMetricSpace L] {sites : Set L} (hc : IsCompact sites)
    (N p : ℕ) (Θ : Set (Parameter (p+3))) (hcΘ : IsCompact Θ)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ Θ, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          exp (z ⟨p, by omega⟩) * Matern.corr (sqrt 3 * dist (l i) (l j) * exp (-z ⟨p+1,by omega⟩))) :
    let embed := fun (z : Parameter (p+3)) i ↦ (z i : ℂ)
    ∃ (δ C : ℝ) (A : ℕ → ℝ), 0 < δ ∧ 0 < C ∧ (∀ q, 0 < A q) ∧
      ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ (Y : Parameter n) (X : Parameter p →L[ℝ] Parameter n),
      let H := 1+‖Y‖^2+‖X‖^2
      let f := fun z : Parameter (p+3) ↦ groupLogLik l Y X z.ofLp
      ∃ F : Params (p+3) → ℂ,
        (∀ z ∈ Θ, F (embed z) = (f z : ℂ)) ∧
        (∀ z ∈ Metric.thickening δ (embed '' Θ), DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ C*H) ∧
        ∀ q z, z ∈ Θ → ‖iteratedFDeriv ℝ q f z‖ ≤ A q*H := by
  intro embed
  let u : Fin (p+3) := ⟨p,by omega⟩
  let s : Fin (p+3) := ⟨p+1,by omega⟩
  let t : Fin (p+3) := ⟨p+2,by omega⟩
  let geom (n : ℕ) := fun (l : Fin n → L) (i j : Fin n) ↦ sqrt 3*dist (l i) (l j)
  let S := fun n ↦ geom n '' (univ.pi fun _ ↦ sites)
  have compact n : IsCompact (S n) := (isCompact_univ_pi fun _ ↦ hc).image
    (show Continuous (geom n) by unfold geom; fun_prop)
  have ps (j : Fin (N+1)) D (hD : D ∈ S j) (z : Parameter (p+3)) (hz : z ∈ Θ) :
      Matrix.PosSemidef (n := Fin j.val) (fun i k ↦ Matern.corr (D i k*exp (-z s))) := by
    obtain ⟨l,hl,rfl⟩ := hD
    obtain ⟨P,hP,hG,hcov⟩ := model j (Nat.le_of_lt_succ j.isLt) l (fun i ↦ hl i trivial) z hz
    let := hP
    exact correlation_psd P (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) hcov
  have realCompact := hcΘ.image (PiLp.continuous_ofLp 2 (fun _ : Fin (p+3) ↦ ℝ))
  have cCompact : IsCompact (embed '' Θ) := hcΘ.image (by dsimp [embed]; fun_prop)
  have tube (j : Fin (N+1)) := common_tube (compact j) realCompact u s t (by
    rintro D hD _ ⟨z,hz,rfl⟩
    exact ps j D hD z hz)
  simp only [Set.image_image] at tube
  choose radius hrad good using tube
  let δ := (Finset.univ.inf' Finset.univ_nonempty radius)/2
  have minpos : 0 < Finset.univ.inf' Finset.univ_nonempty radius := by
    rw [Finset.lt_inf'_iff]; exact fun j _ ↦ hrad j
  have pos : 0 < δ := half_pos minpos
  have ltRad (j : Fin (N+1)) : δ < radius j := (half_lt_self minpos).trans_le
    (Finset.inf'_le _ (Finset.mem_univ j))
  let T := Metric.cthickening δ (embed '' Θ)
  have posDet (j : Fin (N+1)) D (hD : D ∈ S j) z (hz : z ∈ T) : 0 < (cov D u s t z).det.re :=
    good j D hD z (Metric.cthickening_subset_thickening' (hrad j) (ltRad j) _ hz)
  choose M hM complexBound using fun j : Fin (N+1) ↦
    logLik_bound (p := p) (compact j) cCompact.cthickening u s t (posDet j)
  choose A hA realBound using fun q (j : Fin (N+1)) ↦
    fixed_order q (compact j) hcΘ u s t (Fin.castAdd 3) (ps j)
  let C := Finset.univ.sup' Finset.univ_nonempty M + 1
  let B := fun q ↦ Finset.univ.sup' Finset.univ_nonempty (A q) + 1
  have cm j : M j < C := (Finset.le_sup' M (Finset.mem_univ j)).trans_lt (lt_add_one _)
  have ca q j : A q j < B q := (Finset.le_sup' (A q) (Finset.mem_univ j)).trans_lt (lt_add_one _)
  refine ⟨δ,C,B,pos,(hM 0).trans_lt (cm 0),fun q ↦ (hA q 0).trans_lt (ca q 0),?_⟩
  intro n hn l hl Y X H f
  let j : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  let D := geom n l
  have hD : D ∈ S j := ⟨l,fun i _ ↦ hl i,rfl⟩
  let F := logLik D u s t (Fin.castAdd 3) (fun i ↦ (Y i : ℂ))
    (fun i k ↦ (X (EuclideanSpace.single k 1) i : ℂ))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨F,fun z hz ↦ logLik_real D u s t _ _ _ z.ofLp (ps j D hD z hz),?_,?_⟩
  · intro z hz
    have hz' := Metric.thickening_subset_cthickening δ _ hz
    refine ⟨logLik_diff _ _ _ _ _ _ _ _ (posDet j D hD z hz'),?_⟩
    apply (complexBound j D hD z hz' _ _ _ ‖Y‖ ‖X‖ (norm_nonneg _) (norm_nonneg _)
      (fun i ↦ by simpa using PiLp.norm_apply_le Y i) (fun i k ↦ ?_)).trans
    · exact mul_le_mul_of_nonneg_right (cm j).le hH
    · simpa [EuclideanSpace.single,PiLp.norm_single] using
        (PiLp.norm_apply_le (X (EuclideanSpace.single k 1)) i).trans (X.le_opNorm _)
  · intro q z hz
    exact (realBound q j D hD z hz Y X).trans (mul_le_mul_of_nonneg_right (ca q j).le hH)

/-- Evaluating the physical derivative on any ordered string of coordinate vectors
costs no additional constant, including the empty string. -/
theorem coordinate_bound {q d : ℕ} (f : Parameter d → ℝ) (x : Parameter d) (i : Fin q → Fin d) :
    |iteratedFDeriv ℝ q f x (fun k ↦ EuclideanSpace.single (i k) 1)| ≤ ‖iteratedFDeriv ℝ q f x‖ := by
  simpa [EuclideanSpace.single,PiLp.norm_single] using
    (iteratedFDeriv ℝ q f x).le_opNorm (fun k ↦ EuclideanSpace.single (i k) (1:ℝ))

/-- At any real admissible parameter every likelihood derivative is a measurable
multilinear-form-valued observation, including across the random group sizes. -/
theorem group_derivative_measurable {Ω L : Type*} [MeasurableSpace Ω] [PseudoMetricSpace L]
    {p : ℕ} (q : ℕ) [MeasurableSpace (ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ Parameter (p+3)) ℝ)]
    [BorelSpace (ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ Parameter (p+3)) ℝ)] (n : Ω → ℕ) (loc : (w : Ω) → Fin (n w) → L)
    (Y : (w : Ω) → Parameter (n w)) (X : (w : Ω) → Parameter p →L[ℝ] Parameter (n w))
    (obs : ObservedGroup n loc Y X) (z : Parameter (p+3))
    (ps : ∀ w, Matrix.PosSemidef (n := Fin (n w)) (fun i j ↦
      Matern.corr (sqrt 3*dist (loc w i) (loc w j)*exp (-z ⟨p+1,by omega⟩)))) :
    Measurable (fun w ↦ iteratedFDeriv ℝ q (fun x : Parameter (p+3) ↦
      groupLogLik (loc w) (Y w) (X w) x.ofLp) z) := by
  classical
  let u : Fin (p+3) := ⟨p,by omega⟩
  let s : Fin (p+3) := ⟨p+1,by omega⟩
  let t : Fin (p+3) := ⟨p+2,by omega⟩
  let D := fun (j : ℕ) w (i k : Fin j) ↦ sqrt 3 * (if h : i.val < n w ∧ k.val < n w then
    dist (loc w ⟨i.val,h.1⟩) (loc w ⟨k.val,h.2⟩) else 0)
  let y := fun (j : ℕ) w (i : Fin j) ↦ if h : i.val < n w then Y w ⟨i.val,h⟩ else 0
  let x := fun (j : ℕ) w (i : Fin j) (k : Fin p) ↦ if h : i.val < n w then
    X w (EuclideanSpace.single k 1) ⟨i.val,h⟩ else 0
  let data := fun j w ↦ (⟨D j w,y j w,x j w,1⟩ : Data j p)
  have md (j) : Measurable (data j) := by
    have mD : Measurable (D j) := by
      apply Measurable.of_eval; intro i; apply Measurable.of_eval; intro k
      exact measurable_const.mul (obs.distances i.val k.val)
    have my : Measurable (y j) := Measurable.of_eval fun i ↦ obs.response i.val
    have mx : Measurable (x j) := Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ obs.design i.val k
    exact mD.prodMk (my.prodMk (mx.prodMk measurable_const))
  let R : (j : ℕ) → Data j p → Distances j := fun j a i k ↦ Matern.corr (a.1 i k*exp (-z s))
  let good := fun j ↦ {a : Data j p | (R j a).PosSemidef}
  have closed (j) : IsClosed (good j) := isClosed_setOfPred_posSemidef.preimage
    (show Continuous (R j) by dsimp [R,Matern.corr]; fun_prop)
  let der := fun j (a : Data j p) ↦ iteratedFDeriv ℝ q (scaled u s t (Fin.castAdd 3) a) z
  let calcD := fun j ↦ (good j).piecewise (der j) (fun _ ↦ 0)
  have meas j : Measurable (calcD j) := by
    apply ContinuousOn.measurable_piecewise _ continuousOn_const (closed j).measurableSet
    intro a ha
    have c := (partial_smooth _ q (scaled_smooth u s t (Fin.castAdd 3) a z ha)).continuousAt
    have ca : ContinuousAt (fun b : Data j p ↦ (b,z)) a := continuousAt_id.prodMk continuousAt_const
    exact (c.comp (f := fun b : Data j p ↦ (b,z)) ca).continuousWithinAt
  have all : Measurable (fun w : ℕ × Ω ↦ calcD w.1 (data w.1 w.2)) :=
    measurable_from_prod_countable_right fun j ↦ (meas j).comp (md j)
  convert all.comp (obs.size.prodMk measurable_id) using 1
  funext w
  have hg : data (n w) w ∈ good (n w) := by simpa [data,good,R,D,s] using ps w
  simp only [Function.comp_apply,id_eq,calcD,Set.piecewise_eq_of_mem _ _ _ hg]
  apply congrArg (fun f ↦ iteratedFDeriv ℝ q f z)
  funext θ
  simp [scaled,data,D,y,x,groupLogLik,realLogLik,u,s,t,add_assoc]

end Camel.MaternRegularity
