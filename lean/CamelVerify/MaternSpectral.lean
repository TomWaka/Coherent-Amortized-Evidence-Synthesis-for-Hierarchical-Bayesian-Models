module

public import CamelVerify.ChebyshevTensor
public import CamelVerify.MaternAnalytic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Spectral coefficients of the Matérn Gaussian log density under compact designs. -/

@[expose] public section

open Set Real Complex MeasureTheory Camel.ChebyshevReconstruction Camel.MaternAnalytic
open scoped Topology ProbabilityTheory

namespace Camel.MaternSpectral

private noncomputable def angle {d : ℕ} (x : Cube d) (i : Fin d) := Real.arccos (x i)

private theorem angle_mem {d : ℕ} (x : Cube d) (i : Fin d) : angle x i ∈ Icc (-π) π :=
  ⟨(neg_nonpos.mpr pi_pos.le).trans (Real.arccos_nonneg _),Real.arccos_le_pi _⟩

private theorem cos_angle {d : ℕ} (x : Cube d) (i : Fin d) : Real.cos (angle x i) = (x i : ℝ) :=
  Real.cos_arccos (x i).property.1 (x i).property.2

private theorem phase_zero {d : ℕ} (a w : Fin d → ℝ) (x : Cube d) :
    phasePoint a w (angle x) 0 = physical a w (fun i ↦ ((x i : ℝ) : ℂ)) := by
  apply congrArg (physical a w); funext i
  change Complex.cos ((angle x i : ℂ)+(0:ℂ)*I) = _
  simp [← Complex.ofReal_cos,cos_angle]

private theorem phase_slices {d : ℕ} (a w : Fin (d+1) → ℝ) (F : Params (d+1) → ℂ)
    (f : Cube (d+1) → ℝ) (h M : ℝ) (hh : 0 < h)
    (realval : ∀ x : Cube (d+1), F (physical a w (fun i ↦ ((x i : ℝ):ℂ))) = (f x : ℂ))
    (bounds : ∀ v y : Fin (d+1) → ℝ, (∀ i, v i ∈ Icc (-π) π) → (∀ i, |y i| ≤ h) →
      let z := phasePoint a w v y
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ M) :
    Continuous f ∧ ∀ (i : Fin (d+1)) (y : Cube d), ∃ G : ℂ → ℂ,
      (∀ v : ℝ, G (Complex.cos v) = (f (i.insertNth (cosPoint v) y) : ℂ)) ∧
      (∀ v ∈ uIcc (-π) π, ∀ t ∈ uIcc 0 h, DifferentiableAt ℂ G (Complex.cos (v+t*I))) ∧
      (∀ v ∈ uIcc (-π) π, ‖G (Complex.cos (v+h*I))‖ ≤ M) := by
  constructor
  · let emb := fun x : Cube (d+1) ↦ physical a w (fun i ↦ ((x i : ℝ) : ℂ))
    have ec : Continuous emb := by unfold emb physical; fun_prop
    have fe : f = fun x ↦ (F (emb x)).re := funext fun x ↦ (congrArg Complex.re (realval x)).symm
    rw [fe, continuous_iff_continuousAt]
    intro x
    have hd := (bounds (angle x) 0 (angle_mem x) (by simpa using hh.le)).1
    rw [phase_zero] at hd
    exact Complex.continuous_re.continuousAt.comp (f := F ∘ emb) (hd.continuousAt.comp (f := emb) ec.continuousAt)
  · intro i y
    let z := fun t : ℂ ↦ physical a w (i.insertNth t (fun j ↦ ((y j : ℝ):ℂ)))
    have zd : Differentiable ℂ z := by
      intro t; rw [differentiableAt_pi, i.forall_iff_succAbove]
      constructor
      · simp only [z,physical,Fin.insertNth_apply_same]; fun_prop
      · intro j; simp only [z,physical,Fin.insertNth_apply_succAbove]; fun_prop
    have point (v t : ℝ) : phasePoint a w (i.insertNth v (angle y))
        (i.insertNth t (fun _ ↦ 0)) = z (Complex.cos (v+t*I)) := by
      apply congrArg (physical a w); funext j
      revert j; rw [i.forall_iff_succAbove]; constructor
      · simp
      · intro j; simp [← Complex.ofReal_cos,cos_angle]
    have atPoint (v t : ℝ) (hv : v ∈ Icc (-π) π) (ht : |t| ≤ h) :
        DifferentiableAt ℂ F (z (Complex.cos (v+t*I))) ∧ ‖F (z (Complex.cos (v+t*I)))‖ ≤ M := by
      rw [← point v t]; apply bounds
      · rw [i.forall_iff_succAbove]
        simpa using And.intro hv (angle_mem y)
      · rw [i.forall_iff_succAbove]
        simpa [hh.le] using ht
    refine ⟨F ∘ z,fun v ↦ ?_,fun v hv t ht ↦ ?_,fun v hv ↦ ?_⟩
    · rw [← realval]
      apply congrArg F; apply congrArg (physical a w); funext j
      revert j; rw [i.forall_iff_succAbove]; constructor
      · simp [cosPoint,Complex.ofReal_cos]
      · intro j; simp
    · rw [uIcc_of_le hh.le] at ht
      exact (atPoint v t (by simpa [uIcc_of_le (show -π ≤ π by linarith [pi_pos])] using hv)
        (by simpa [abs_of_nonneg ht.1] using ht.2)).1.comp _ (zd _)
    · exact (atPoint v h (by simpa [uIcc_of_le (show -π ≤ π by linarith [pi_pos])] using hv)
        (by rw [abs_of_pos hh])).2

noncomputable def coefficient {d : ℕ} (f : Cube d → ℝ) (k : Fin d → ℕ) :=
  ∫ x, tensorFn k x * f x ∂cubeLaw d

/-- Rectangular partial sums converge in the uniform norm of the closed cube. -/
def Expansion {d : ℕ} (r A : ℝ) (f : Cube d → ℝ) : Prop :=
  (∀ k, |coefficient f k| ≤ A*r^(∑ i, k i)) ∧
  ∃ hf : Continuous f, Filter.Tendsto
    (fun m ↦ ∑ k ∈ SpectralTail.rectangle d m, coefficient f k • tensorFn k)
    Filter.atTop (𝓝 (⟨f,hf⟩ : C(Cube d,ℝ)))

noncomputable def field {n p d : ℕ} (D : Distances n) (u s t : Fin d) (b : Fin p → Fin d)
    (a w : Fin d → ℝ) (Y : EuclideanSpace ℝ (Fin n))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) (x : Cube d) :=
  realLogLik D u s t b (fun i ↦ Y i) (fun i j ↦ X (EuclideanSpace.single j 1) i)
    (fun i ↦ a i+w i*(x i : ℝ))

/-- One pair of geometric constants works for every design and every response at
a fixed group size. No coefficient or expansion hypothesis occurs in this theorem. -/
theorem fixed_size {n p d : ℕ} {S : Set (Distances n)} (hS : IsCompact S)
    (a w : Fin (d+1) → ℝ) (u s t : Fin (d+1))
    (latent : ∀ D ∈ S, ∀ x : Fin (d+1) → ℝ, (∀ i, x i ∈ Icc (-1) 1) →
      Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (D i j*Real.exp (-(a s+w s*x s))))) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧ ∀ D ∈ S, ∀ (b : Fin p → Fin (d+1))
      (Y : EuclideanSpace ℝ (Fin n)) (X : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      Expansion r (C*(1+‖Y‖^2+‖X‖^2)) (field D u s t b a w Y X) := by
  obtain ⟨h,C,hh,hC,bounds⟩ := ellipse (p := p) hS a w u s t latent
  let r := Real.exp (-h/((d:ℝ)+1))
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))
  refine ⟨r,2^(d+1)*C,hr,hr',by positivity, fun D hD b Y X ↦ ?_⟩
  let H := 1+‖Y‖^2+‖X‖^2
  let F := logLik D u s t b (fun i ↦ (Y i : ℂ))
    (fun i j ↦ ((X (EuclideanSpace.single j 1) i : ℝ) : ℂ))
  let f := field D u s t b a w Y X
  have extn (x : Cube (d+1)) : F (physical a w (fun i ↦ ((x i : ℝ):ℂ))) = (f x : ℂ) := by
    change F (fun i ↦ (a i : ℂ)+(w i : ℂ)*((x i : ℝ):ℂ)) = _
    simpa only [F,f,field,Complex.ofReal_add,Complex.ofReal_mul] using
      logLik_real D u s t b (fun i ↦ Y i) (fun i j ↦ X (EuclideanSpace.single j 1) i)
        (fun i ↦ a i+w i*(x i : ℝ)) (latent D hD _ (fun i ↦ (x i).property))
  obtain ⟨hf,hs⟩ := phase_slices a w F f h (C*H) hh extn
    (fun v y hv hy ↦ bounds D hD v y hv hy b Y X)
  have bd := (ChebyshevTensor.decay ⟨f,hf⟩ (C*H) h (by dsimp [H]; positivity) hh hs).2.2
  have est (k : Fin (d+1) → ℕ) : |coefficient f k| ≤ (2^(d+1)*C)*H*r^(∑ i, k i) := by
    simpa only [coefficient,ContinuousMap.coe_mk,mul_assoc,r] using bd k
  refine ⟨est, hf, ?_⟩
  have series := reconstruct ⟨f,hf⟩ (coefficient f) (fun _ ↦ rfl) hr.le hr' est
  apply series.comp
  apply Filter.tendsto_atTop_finset_of_monotone (fun _ _ hab k hk ↦ SpectralTail.mem_rectangle.mpr
    ((SpectralTail.mem_rectangle.mp hk).trans hab))
  exact fun k ↦ ⟨_, SpectralTail.mem_rectangle.mpr (le_refl (SpectralTail.topDegree k))⟩

private theorem expansion_mono {d : ℕ} {f : Cube d → ℝ} {r R A B : ℝ} (h : Expansion r A f)
    (hr : 0 ≤ r) (hR : r ≤ R) (ha : 0 ≤ A) (hB : A ≤ B) : Expansion R B f :=
  ⟨fun k ↦ (h.1 k).trans (mul_le_mul hB (pow_le_pow_left₀ hr hR _)
    (pow_nonneg hr _) (ha.trans hB)),h.2⟩

/-- Compact site configurations, bounded group size and the finite-dimensional covariance
of the stipulated latent GP imply geometric decay and uniform reconstruction simultaneously. -/
theorem bounded_sizes {L : Type*} [PseudoMetricSpace L] {sites : Set L} (hc : IsCompact sites)
    (N p d : ℕ) (a w : Fin (d+1) → ℝ) (u s t : Fin (d+1))
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ x : Fin (d+1) → ℝ, (∀ i, x i ∈ Icc (-1) 1) →
        Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr
          ((Real.sqrt 3*dist (l i) (l j))*Real.exp (-(a s+w s*x s))))) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧ ∀ n ≤ N, ∀ (l : Fin n → L), (∀ i, l i ∈ sites) →
      ∀ (b : Fin p → Fin (d+1)) (Y : EuclideanSpace ℝ (Fin n))
        (X : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      Expansion r (C*(1+‖Y‖^2+‖X‖^2))
        (field (fun i j ↦ Real.sqrt 3*dist (l i) (l j)) u s t b a w Y X) := by
  let geom (n : ℕ) := fun (l : Fin n → L) (i j : Fin n) ↦ Real.sqrt 3*dist (l i) (l j)
  have per (n : ℕ) (hn : n ≤ N) := fixed_size (p := p)
    (S := geom n '' (univ.pi fun _ ↦ sites)) ((isCompact_univ_pi fun _ ↦ hc).image
      (show Continuous (geom n) by unfold geom; fun_prop))
    a w u s t (fun D hD ↦ by
      obtain ⟨l,hl,rfl⟩ := hD; exact model n hn l (fun i ↦ hl i trivial))
  choose r C hr hr' hC bd using fun n : Fin (N+1) ↦ per n (Nat.le_of_lt_succ n.isLt)
  let R := Finset.univ.sup' Finset.univ_nonempty r
  let A := Finset.univ.sup' Finset.univ_nonempty C
  have rr (i) : r i ≤ R := Finset.le_sup' r (Finset.mem_univ i)
  have ca (i) : C i ≤ A := Finset.le_sup' C (Finset.mem_univ i)
  refine ⟨R,A,(hr 0).trans_le (rr 0),(by dsimp [R]; rw [Finset.sup'_lt_iff]; exact fun j _ ↦ hr' j),
    (hC 0).trans (ca 0),fun n hn l hl b Y X ↦ ?_⟩
  let j : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  exact expansion_mono (bd j _ ⟨l,fun i _ ↦ hl i,rfl⟩ b Y X) (hr j).le (rr j)
    (mul_nonneg (hC j) (by positivity)) (mul_le_mul_of_nonneg_right (ca j) (by positivity))

/-- The moments used by the reconstruction are the physical-rectangle moments, even
when the likelihood outside that rectangle has been given an arbitrary extension. -/
theorem physical_coefficient {d : ℕ} (lo hi : Fin d → ℝ) (width : ∀ i, lo i < hi i)
    (g : (Fin d → ℝ) → ℝ) (k : Fin d → ℕ) :
    let e := Spectral.boxAffine lo hi width
    coefficient (fun x ↦ g (e (fun i ↦ (x i : ℝ)))) k =
    ∫ x, Spectral.tensor k (e.symm x)*g x ∂(Measure.pi (fun _ ↦ Spectral.arcsine)).map e := by
  intro e
  rw [e.measurableEmbedding.integral_map]
  simp only [MeasurableEquiv.symm_apply_apply]
  let emb := fun x : Cube d ↦ fun i ↦ (x i : ℝ)
  have ce : Continuous emb := by dsimp [emb]; fun_prop
  have inj : Function.Injective emb := fun x y h ↦ funext fun i ↦ Subtype.ext (congrFun h i)
  exact (cubeLaw_map d).integral_comp (ce.isClosedEmbedding inj).measurableEmbedding
    (fun x ↦ Spectral.tensor k x * g (e x))

/-- Uniform convergence stated directly at every point of the original closed
physical rectangle, with its own quadrature integrals as coefficients. -/
theorem physical_values {d : ℕ} (lo hi : Fin d → ℝ) (width : ∀ i, lo i < hi i)
    {r A : ℝ} (g : (Fin d → ℝ) → ℝ) :
    let e := Spectral.boxAffine lo hi width
    let γ := fun k ↦ ∫ z, Spectral.tensor k (e.symm z)*g z ∂(Measure.pi (fun _ ↦ Spectral.arcsine)).map e
    Expansion r A (fun x ↦ g (e (fun i ↦ (x i : ℝ)))) →
    (∀ k, |γ k| ≤ A*r^(∑ i, k i)) ∧ ∀ ε > 0, ∀ᶠ m in Filter.atTop,
      ∀ z : Fin d → ℝ, (∀ i, z i ∈ Icc (lo i) (hi i)) →
        |(∑ k ∈ SpectralTail.rectangle d m, γ k*Spectral.tensor k (e.symm z))-g z| < ε := by
  intro e γ h
  let f := fun x : Cube d ↦ g (e (fun i ↦ (x i : ℝ)))
  have moment (k) : coefficient f k = γ k := physical_coefficient lo hi width g k
  obtain ⟨bd,hf,hconv⟩ := h
  refine ⟨fun k ↦ (moment k) ▸ bd k,fun ε he ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hconv ε he] with m hm
  intro z hz
  have inside (i) : e.symm z i ∈ Icc (-1) 1 := by
    change (z i-(lo i+hi i)/2)/((hi i-lo i)/2) ∈ Icc (-1) 1
    have pos : 0 < (hi i-lo i)/2 := half_pos (sub_pos.mpr (width i))
    exact ⟨(le_div_iff₀ pos).mpr (by linarith [(hz i).1]),
      (div_le_iff₀ pos).mpr (by linarith [(hz i).2])⟩
  let x : Cube d := fun i ↦ ⟨e.symm z i,inside i⟩
  have atx := ((∑ k ∈ SpectralTail.rectangle d m, coefficient f k • tensorFn k) -
    (⟨f,hf⟩ : C(Cube d,ℝ))).norm_coe_le_norm x
  rw [dist_eq_norm] at hm
  have small := lt_of_le_of_lt atx hm
  simpa only [moment,ContinuousMap.sub_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    ContinuousMap.coe_mk,smul_eq_mul,Real.norm_eq_abs,tensorFn,f,x,MeasurableEquiv.apply_symm_apply]
    using small

/-- The manuscript's latent GP supplies the matrix premise through its finite evaluation
law. These are the actual p regression coordinates followed by log variance, range and nugget. -/
theorem gp_expansion {L : Type*} [PseudoMetricSpace L] {sites : Set L} (hc : IsCompact sites)
    (N p : ℕ) (a w : Fin (p+3) → ℝ)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ x : Fin (p+3) → ℝ, (∀ i, x i ∈ Icc (-1) 1) →
      ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (a ⟨p,by omega⟩ + w ⟨p,by omega⟩ * x ⟨p,by omega⟩) *
          Matern.corr (Real.sqrt 3*dist (l i) (l j)*
            Real.exp (-(a ⟨p+1,by omega⟩ + w ⟨p+1,by omega⟩ * x ⟨p+1,by omega⟩)))) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧ ∀ n ≤ N, ∀ (l : Fin n → L), (∀ i, l i ∈ sites) →
      ∀ (Y : EuclideanSpace ℝ (Fin n)) (X : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      Expansion r (C*(1+‖Y‖^2+‖X‖^2)) (field (fun i j ↦ Real.sqrt 3*dist (l i) (l j))
        ⟨p,by omega⟩ ⟨p+1,by omega⟩ ⟨p+2,by omega⟩ (Fin.castAdd 3) a w Y X) := by
  let u : Fin (p+3) := ⟨p,by omega⟩
  let s : Fin (p+3) := ⟨p+1,by omega⟩
  let t : Fin (p+3) := ⟨p+2,by omega⟩
  obtain ⟨r,C,hr,hr',hC,bound⟩ := bounded_sizes hc N p (p+2) a w u s t (by
    intro n hn l hl x hx
    obtain ⟨P,hP,gp,cov⟩ := model n hn l hl x hx
    let := hP
    exact correlation_psd P (fun i y ↦ y i) (fun i ↦ (gp i).memLp_two) _
      (Real.exp (a u+w u*x u)) (Real.exp_pos _) cov)
  exact ⟨r,C,hr,hr',hC,fun n hn l hl ↦ bound n hn l hl (Fin.castAdd 3)⟩

/-- Measurability in the observation of each coefficient on a fixed-size stratum.
All finite design and response entries are allowed to vary together. -/
theorem coefficient_measurable {Ω : Type*} [MeasurableSpace Ω] {n p d : ℕ}
    (D : Ω → Distances n) (Y : Ω → Fin n → ℝ) (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (mD : ∀ i j, Measurable (fun q ↦ D q i j)) (mY : ∀ i, Measurable (fun q ↦ Y q i))
    (mX : ∀ i j, Measurable (fun q ↦ X q i j)) (a w : Fin d → ℝ) (u s t : Fin d)
    (b : Fin p → Fin d) (k : Fin d → ℕ) :
    Measurable (fun q ↦ coefficient (fun x ↦ realLogLik (D q) u s t b (Y q) (X q)
      (fun i ↦ a i+w i*(x i : ℝ))) k) := by
  let θ := fun (q : Ω × Cube d) i ↦ a i+w i*(q.2 i : ℝ)
  have mθ (i) : Measurable (fun q ↦ θ q i) := by unfold θ; fun_prop
  let K := fun q : Ω × Cube d ↦ Identification.covariance (D q.1) (θ q s)
    (Real.exp (θ q u)) (Real.exp (θ q t))
  have mK : Measurable K := by
    apply Measurable.of_eval; intro i; apply Measurable.of_eval; intro j
    have me : Measurable (fun q : Ω × Cube d ↦ D q.1 i j) := (mD i j).comp measurable_fst
    by_cases h : i=j <;> simp only [K,Identification.covariance,Matern.corr,h,↓reduceIte] <;> fun_prop
  have mdet : Measurable (fun q ↦ (K q).det) :=
    (continuous_id.matrix_det : Continuous (fun M : Distances n ↦ M.det)).measurable.comp mK
  have madj : Measurable (fun q ↦ (K q).adjugate) :=
    (continuous_id.matrix_adjugate : Continuous (fun M : Distances n ↦ M.adjugate)).measurable.comp mK
  have mi (i j) : Measurable (fun q ↦ (K q)⁻¹ i j) := by
    simp_rw [Matrix.inv_def,Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact mdet.inv.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp madj))
  let v := fun (q : Ω × Cube d) i ↦ Y q.1 i - ∑ j, X q.1 i j*θ q (b j)
  have mv (i) : Measurable (fun q ↦ v q i) := (mY i).comp measurable_fst |>.sub
    (Finset.measurable_sum _ (fun j _ ↦ ((mX i j).comp measurable_fst).mul (mθ (b j))))
  let f := fun q : Ω × Cube d ↦ tensorFn k q.2 *
    (-((∑ i, ∑ j, v q i*(K q)⁻¹ i j*v q j)+Real.log (K q).det+(n:ℝ)*Real.log (2*π))/2)
  have mf : Measurable f := by
    let Q := fun q ↦ ∑ i, ∑ j, v q i*(K q)⁻¹ i j*v q j
    have mq : Measurable Q := Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ ((mv i).mul (mi i j)).mul (mv j)
    exact ((tensorFn k).continuous.measurable.comp measurable_snd).mul
      (((mq.add (Real.measurable_log.comp mdet)).add measurable_const).neg.div_const 2)
  exact (mf.stronglyMeasurable.integral_prod_right' (ν := cubeLaw d)).measurable

/-- Under the joint design/response law at the truth, the original envelope squared
is integrable. The design-dependent finite-dimensional response is encoded isometrically. -/
theorem gp_envelope {G L : Type*} [MeasurableSpace G] [PseudoMetricSpace L] {N p : ℕ}
    (Q : Measure G) [IsProbabilityMeasure Q] (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (sites : (g : G) → Fin (n g) → L) (κ : ProbabilityTheory.Kernel G (EuclideanSpace ℝ (Fin N)))
    [ProbabilityTheory.IsMarkovKernel κ]
    (X : (g : G) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin (n g)))
    (mX : Measurable (fun g ↦ ‖X g‖)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) (s u t : ℝ)
    (latent : ∀ g, ∃ P : Measure (Fin (n g) → ℝ), IsProbabilityMeasure P ∧
      (∀ i : Fin (n g), ProbabilityTheory.HasGaussianLaw (fun y : Fin (n g) → ℝ ↦ y i) P) ∧
      ∀ i j : Fin (n g), ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
        Real.exp u*Matern.corr (Real.sqrt 3*dist (sites g i) (sites g j)*Real.exp (-s)))
    (law : ∀ g, κ g = (ProbabilityTheory.multivariateGaussian (X g β)
      (Identification.covariance (fun i j ↦ Real.sqrt 3*dist (sites g i) (sites g j)) s
        (Real.exp u) (Real.exp t))).map (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g)))) :
    let H := fun q : G × EuclideanSpace ℝ (Fin N) ↦ 1+‖q.2‖^2+‖X q.1‖^2
    MemLp H 2 (Q ⊗ₘ κ) ∧ Integrable (fun q ↦ H q ^ 2) (Q ⊗ₘ κ) := by
  intro H
  have hH : MemLp H 2 (Q ⊗ₘ κ) := MaternEnvelope.group_envelope Q n hn κ X mX B bX β s u t _
    (fun g i ↦ by simp) (fun g ↦ by
      obtain ⟨P,hP,gp,cov⟩ := latent g
      let := hP
      exact correlation_psd P (fun i y ↦ y i) (fun i ↦ (gp i).memLp_two) _ _ (Real.exp_pos u) cov) law
  exact ⟨hH,(memLp_two_iff_integrable_sq hH.aestronglyMeasurable).mp hH⟩

end Camel.MaternSpectral
