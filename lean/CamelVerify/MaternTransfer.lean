module

public import CamelVerify.GaussianDensity

/-! Transfer from the sampling kernels of the Matérn experiment to its accepted laws. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Camel.MaternDeployment

open Camel.MaternScoreTail

/-- Integrate a common eventwise comparison over the simulator parameter and design. -/
theorem mixture_joint_domination {G Y Z : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    [MeasurableSpace Z] (Q : Measure G) [IsProbabilityMeasure Q] (prior : Measure Z)
    [IsProbabilityMeasure prior] (κ : Z → Kernel G Y) [∀ z, IsMarkovKernel (κ z)]
    (z₀ : Z) (mix : Kernel G Y) [IsMarkovKernel mix]
    (mixLaw : ∀ g t, MeasurableSet t → mix g t = ∫⁻ z, κ z g t ∂prior)
    {S : Set (G × Y)} {k : ℝ≥0∞} (hk : k ≠ ∞)
    (bound : ∀ g t, MeasurableSet t → t ⊆ Prod.mk g ⁻¹' S →
      ∀ z, κ z₀ g t ≤ k * κ z g t) :
    ∀ s, MeasurableSet s → s ⊆ S → (Q ⊗ₘ κ z₀) s ≤ k * (Q ⊗ₘ mix) s := by
  intro s ms sub
  rw [Measure.compProd_apply ms, Measure.compProd_apply ms, ← lintegral_const_mul' _ _ hk]
  apply lintegral_mono
  intro g
  let t := Prod.mk g ⁻¹' s
  have mt : MeasurableSet t := measurable_prodMk_left ms
  change κ z₀ g t ≤ k * mix g t
  rw [mixLaw g t mt, ← lintegral_const_mul' _ _ hk]
  calc κ z₀ g t = ∫⁻ _ : Z, κ z₀ g t ∂prior := by simp
       _ ≤ _ := lintegral_mono (bound g t mt (preimage_mono sub))

/-- Compactness of the physical parameter set suffices for density comparison.
The constants are uniform over all group sizes and all designs. -/
theorem compact_cutoff_log_bound {L G : Type*} [PseudoMetricSpace L] [MeasurableSpace G]
    {sites : Set L} (hc : IsCompact sites) (N p : ℕ) (Θ : Set (Parameter (p+3))) (hcΘ : IsCompact Θ)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ Θ, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩)))
    (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    : ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ T ≥ 1, ∀ w ∈ accepted (G := G) N T,
      ∀ z : Θ, |groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.val.ofLp| ≤ L₀*T^2 := by
  let u : Fin (p+3) := ⟨p,by omega⟩
  let s : Fin (p+3) := ⟨p+1,by omega⟩
  let t : Fin (p+3) := ⟨p+2,by omega⟩
  let geom (n : ℕ) := fun (l : Fin n → L) (i j : Fin n) ↦ sqrt 3 * dist (l i) (l j)
  let cm := fun (z : Parameter (p+3)) i ↦ (z i : ℂ)
  have hcm : Continuous cm := by dsimp [cm]; fun_prop
  have ps {n : ℕ} (hn : n ≤ N) (l : Fin n → L) (hl : ∀ i, l i ∈ sites) (z : Θ) :
      Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (geom n l i j * exp (-z.val s))) := by
    obtain ⟨M,hM,hG,hC⟩ := model n hn l hl z.val z.property
    let := hM
    exact MaternAnalytic.correlation_psd M (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) hC
  have per (j : Fin (N+1)) := MaternAnalytic.logLik_bound (p := p)
    (S := geom j '' (univ.pi fun _ ↦ sites)) ((isCompact_univ_pi fun _ ↦ hc).image
      (show Continuous (geom j) by unfold geom; fun_prop)) (hcΘ.image hcm) u s t (by
        rintro _ ⟨l,hl,rfl⟩ _ ⟨z,hz,rfl⟩
        exact MaternAnalytic.real_det_pos _ _ _ _ _ (ps (Nat.le_of_lt_succ j.isLt) l
          (fun i ↦ hl i trivial) ⟨z,hz⟩))
  choose C hC bound using per
  let A := Finset.univ.sup' Finset.univ_nonempty C
  have hA (j : Fin (N+1)) : C j ≤ A := Finset.le_sup' C (Finset.mem_univ j)
  have ha := (hC 0).trans (hA 0)
  refine ⟨(A+1)*(2+B^2), by positivity, ?_⟩
  intro T hT w hw z
  let g := w.1
  let j : Fin (N+1) := ⟨n g,Nat.lt_succ_of_le (hn g)⟩
  let Y := active (hn g) w.2
  let D := geom (n g) (loc g)
  let xmat := fun i k ↦ X g (EuclideanSpace.single k 1) i
  have est := bound j D ⟨loc g,fun i _ ↦ hl g i,rfl⟩ (cm z.val) ⟨z.val,z.property,rfl⟩
    (Fin.castAdd 3) (fun i ↦ (Y i : ℂ)) (fun i k ↦ (xmat i k : ℂ)) T ‖X g‖ (by linarith)
    (norm_nonneg _) (fun i ↦ by simpa [Y,active] using hw (Fin.castLE (hn g) i)) (fun i k ↦ by
      simpa [xmat,EuclideanSpace.single,PiLp.norm_single] using
        (PiLp.norm_apply_le (X g (EuclideanSpace.single k 1)) i).trans ((X g).le_opNorm _))
  rw [show cm z.val = (fun i ↦ (z.val.ofLp i : ℂ)) from rfl,
    MaternAnalytic.logLik_real D u s t (Fin.castAdd 3) (fun i ↦ Y i) xmat z.val.ofLp (ps (hn g) (loc g) (hl g) z)] at est
  change |groupLogLik (loc g) Y (X g) z.val.ofLp| ≤ _
  have bd : |groupLogLik (loc g) Y (X g) z.val.ofLp| ≤ C j * (1+T^2+‖X g‖^2) := by
    simpa only [groupLogLik, D, geom, u, s, t, xmat, Complex.norm_real, Real.norm_eq_abs] using est
  apply bd.trans
  have hx := pow_le_pow_left₀ (norm_nonneg _) (bX g) 2
  have ht : 1 ≤ T^2 := by nlinarith [sq_nonneg (T-1)]
  calc C j * _ ≤ (A+1) * (1+T^2+B^2) := by gcongr; linarith [hA j]
       _ ≤ _ := by rw [mul_assoc]; gcongr; nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr ht)]

/-- Accepted target and simulator likelihood ratio starting from the conditional Gaussian
sampling law and the independent mixture, on a compact parameter set. -/
theorem gp_kernel_transfer_with_mass {L G : Type*} [PseudoMetricSpace L] [MeasurableSpace G]
    {sites : Set L} (hc : IsCompact sites) (N p : ℕ) (Θ : Set (Parameter (p+3))) (hcΘ : IsCompact Θ)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ Θ, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩)))
    (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (Q : Measure G) [IsProbabilityMeasure Q]
    (z₀ : Θ) (prior : Measure (Θ)) [IsProbabilityMeasure prior]
    (κ : Θ → Kernel G (Parameter N)) [∀ z, IsMarkovKernel (κ z)]
    (law : ∀ (z : Θ) g, κ z g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z.val ⟨p+1, by omega⟩) (exp (z.val ⟨p, by omega⟩)) (exp (z.val ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (mix : Kernel G (Parameter N)) [IsMarkovKernel mix]
    (mixLaw : ∀ g t, MeasurableSet t → mix g t = ∫⁻ z, κ z g t ∂prior) :
    let P₀ := Q ⊗ₘ κ z₀
    let Qₛ := Q ⊗ₘ mix
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ T ≥ 1,
      let S := accepted (G := G) N T
      P₀ S ≠ 0 ∧ Qₛ S ≠ 0 ∧ cond P₀ S ≪ cond Qₛ S ∧ (cond P₀ S).rnDeriv (cond Qₛ S) ≤ᵐ[cond Qₛ S]
        fun _ ↦ ENNReal.ofReal (A * exp (c*T^2)) := by
  intro P₀ Qₛ
  let ν := fun g ↦ (volume : Measure (Parameter (n g))).map
    (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g)))
  let d := fun (z : Θ) g (y : Parameter N) ↦ ENNReal.ofReal (exp
    (groupLogLik (loc g) (active (hn g) y) (X g) z.val.ofLp))
  have dens (z : Θ) (g : G) : κ z g = (ν g).withDensity (d z g) := by
    obtain ⟨M,hM,hG,hCov⟩ := model (n g) (hn g) (loc g) (hl g) z.val z.property
    let := hM
    rw [law]
    exact GaussianDensity.padded_density _ _ _ _ (MaternAnalytic.correlation_psd M
      (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (exp_pos _) hCov)
  obtain ⟨L₀,hL,bound⟩ := compact_cutoff_log_bound hc N p Θ hcΘ model n hn loc hl X B bX
  let S := {y : Parameter N | ∀ i, |y i| ≤ 1}
  have ms : MeasurableSet S := by
    rw [show S = ⋂ i, {y | |y i| ≤ 1} by ext; simp [S]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  have pos (g) : 0 < ν g S := by
    let pad := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))
    rw [show ν g = (volume : Measure (Parameter (n g))).map pad from rfl, Measure.map_apply pad.continuous.measurable ms]
    apply (Metric.measure_ball_pos volume (0 : Parameter (n g)) (by norm_num : (0:ℝ) < 1)).trans_le
    apply measure_mono
    intro x hx i
    have hy : ‖x‖ < 1 := by simpa using hx
    exact (PiLp.norm_apply_le (pad x) i).trans ((pad.norm_map x).le.trans hy.le)
  have fpos (g) : 0 < κ z₀ g S := by
    rw [dens, withDensity_apply _ ms]
    let l := ENNReal.ofReal (exp (-L₀))
    have lower (y) (hy : y ∈ S) : l ≤ d z₀ g y := by
      apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      simpa using (abs_le.mp (bound 1 le_rfl (g,y) hy z₀)).1
    have est := setLIntegral_mono_ae' (μ := ν g) ms (ae_of_all _ lower)
    apply lt_of_lt_of_le _ est
    simpa [l,ms] using (pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (exp_pos (-L₀))).ne' (pos g).ne'))
  have unit : 0 < P₀ (accepted N 1) := by
    rw [show P₀ = Q ⊗ₘ κ z₀ from rfl, Measure.compProd_apply (measurable_accepted N 1)]
    change 0 < ∫⁻ g, κ z₀ g S ∂Q
    rw [lintegral_pos_iff_support ((κ z₀).measurable_coe ms)]
    simp [Function.support, (fpos _).ne']
  let a := (P₀ (accepted N 1))⁻¹
  have afin : a ≠ ∞ := ENNReal.inv_ne_top.mpr unit.ne'
  have apos : 0 < a := ENNReal.inv_pos.mpr (measure_ne_top _ _)
  refine ⟨a.toReal, 2*L₀, ENNReal.toReal_pos apos.ne' afin, by positivity, ?_⟩
  intro T hT A
  let k := ENNReal.ofReal (exp (2*L₀*T^2))
  have sub : accepted (G := G) N 1 ⊆ A := fun w hw i ↦ (hw i).trans hT
  have fiber (g t) (mt : MeasurableSet t) (ht : t ⊆ Prod.mk g ⁻¹' A) (z : Θ) :
      κ z₀ g t ≤ k * κ z g t := by
    rw [dens, dens, withDensity_apply _ mt, withDensity_apply _ mt,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono_ae' mt (ae_of_all _ ?_)
    intro y hy
    dsimp [k,d]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    linarith [(abs_le.mp (bound T hT (g,y) (ht hy) z₀)).2,
      (abs_le.mp (bound T hT (g,y) (ht hy) z)).1]
  obtain ⟨qpos,ac,rn⟩ := ConditionalDensity.normalize_domination P₀ Qₛ
    (measurable_accepted N T) (unit.trans_le (measure_mono sub)).ne' k
    (mixture_joint_domination Q prior κ z₀ mix mixLaw ENNReal.ofReal_ne_top fiber)
  refine ⟨(unit.trans_le (measure_mono sub)).ne',qpos,ac, rn.mono fun _ h ↦ h.trans ?_⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal afin]
  calc (P₀ A)⁻¹ * k * Qₛ A ≤ a * k * 1 := by
         gcongr
         · exact ENNReal.inv_le_inv.mpr (measure_mono sub)
         · exact prob_le_one
       _ = _ := mul_one _

theorem gp_kernel_transfer {L G : Type*} [PseudoMetricSpace L] [MeasurableSpace G]
    {sites : Set L} (hc : IsCompact sites) (N p : ℕ) (Θ : Set (Parameter (p+3))) (hcΘ : IsCompact Θ)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ Θ, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩)))
    (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (Q : Measure G) [IsProbabilityMeasure Q]
    (z₀ : Θ) (prior : Measure (Θ)) [IsProbabilityMeasure prior]
    (κ : Θ → Kernel G (Parameter N)) [∀ z, IsMarkovKernel (κ z)]
    (law : ∀ (z : Θ) g, κ z g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z.val ⟨p+1, by omega⟩) (exp (z.val ⟨p, by omega⟩)) (exp (z.val ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (mix : Kernel G (Parameter N)) [IsMarkovKernel mix]
    (mixLaw : ∀ g t, MeasurableSet t → mix g t = ∫⁻ z, κ z g t ∂prior) :
    let P₀ := Q ⊗ₘ κ z₀
    let Qₛ := Q ⊗ₘ mix
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ T ≥ 1,
      let S := accepted (G := G) N T
      cond P₀ S ≪ cond Qₛ S ∧ (cond P₀ S).rnDeriv (cond Qₛ S) ≤ᵐ[cond Qₛ S]
        fun _ ↦ ENNReal.ofReal (A * exp (c*T^2)) := by
  obtain ⟨A,c,hA,hc',result⟩ := gp_kernel_transfer_with_mass hc N p Θ hcΘ model n hn loc hl X B bX Q z₀ prior κ law mix mixLaw
  exact ⟨A,c,hA,hc',fun T hT ↦ (result T hT).2.2⟩

/-- Both conclusions of the Gaussian transfer lemma in the physical Chebyshev protocol.
One constant serves the ratio and risk bounds, uniformly in cutoff, degree and learner. -/
theorem gp_gaussian_transfer_tail {L G : Type*} [PseudoMetricSpace L] [MeasurableSpace G]
    {sites : Set L} (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ (box lo hi), ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩)))
    (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (Q : Measure G) [IsProbabilityMeasure Q]
    (z₀ : (box lo hi)) (prior : Measure ((box lo hi))) [IsProbabilityMeasure prior]
    (κ : (box lo hi) → Kernel G (Parameter N)) [∀ z, IsMarkovKernel (κ z)]
    (law : ∀ (z : (box lo hi)) g, κ z g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z.val ⟨p+1, by omega⟩) (exp (z.val ⟨p, by omega⟩)) (exp (z.val ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (mix : Kernel G (Parameter N)) [IsMarkovKernel mix]
    (mixLaw : ∀ g t, MeasurableSet t → mix g t = ∫⁻ z, κ z g t ∂prior)
    (F : ℝ) (hF : 0 ≤ F) :
    let P₀ := Q ⊗ₘ κ z₀
    let Qₛ := Q ⊗ₘ mix
    ∃ A cRatio cTail : ℝ, 0 < A ∧ 0 < cRatio ∧ 0 < cTail ∧ ∀ T ≥ 1,
      (let S := accepted (G := G) N T
       cond P₀ S ≪ cond Qₛ S ∧ (cond P₀ S).rnDeriv (cond Qₛ S) ≤ᵐ[cond Qₛ S]
        fun _ ↦ ENNReal.ofReal (A * exp (cRatio*T^2))) ∧ ∀ m : ℕ,
      ∀ f : G × Parameter N → Parameter (Fintype.card (Dictionary.Index (p+3) m)),
      (∀ w, ‖f w‖ ≤ F * (1+T^2)) →
      let a := fun w : G × Parameter N ↦ pairCoefficients lo hi width m
        (groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1))
      (∫ w in {w | ∃ i, T < |w.2 i|}, ‖f w - a w‖^2 ∂P₀) ≤ A * exp (-cTail*T^2) := by
  intro P₀ Qₛ
  have compact : IsCompact (box lo hi) := by
    have eqn : box lo hi = WithLp.toLp 2 '' Icc lo hi := by
      ext x
      exact ⟨fun h ↦ ⟨x.ofLp,⟨fun i ↦ (h i).1,fun i ↦ (h i).2⟩,rfl⟩,
        fun ⟨_,h,e⟩ ↦ e ▸ fun i ↦ ⟨h.1 i,h.2 i⟩⟩
    rw [eqn]
    exact isCompact_Icc.image (PiLp.continuous_toLp _ _)
  obtain ⟨A,c,hA,hc',ratio⟩ := gp_kernel_transfer hc N p _ compact model n hn loc hl X B bX
    Q z₀ prior κ law mix mixLaw
  obtain ⟨D,t,hD,ht,tail⟩ := gp_coefficient_loss_tail hc N p lo hi width model Q n hn loc hl X B bX
    z₀.val z₀.property (κ z₀) (law z₀) F hF
  refine ⟨max A D,c,t,hA.trans_le (le_max_left ..),hc',ht,?_⟩
  intro T hT
  obtain ⟨ac,rn⟩ := ratio T hT
  refine ⟨⟨ac, rn.mono fun _ h ↦ h.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_nonneg _)))⟩,?_⟩
  intro m f hf
  exact (tail T hT m f hf).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_nonneg _))

end Camel.MaternDeployment
