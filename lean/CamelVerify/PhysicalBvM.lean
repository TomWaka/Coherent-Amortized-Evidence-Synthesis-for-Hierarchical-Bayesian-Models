module

public import CamelVerify.LocalGaussianComparison
public import CamelVerify.ShiftLocalization
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Gaussian approximation for the actual rescaled posterior on the physical domain. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped Topology
namespace Camel.PhysicalBvM
open GaussianDensity Transfer PosteriorScore

noncomputable def back {n : ℕ} (x : E n) (j : ℕ) (y : E n) := x + (√(j:ℝ))⁻¹ • y

noncomputable def rescaled {n : ℕ} {Θ : Set (E n)} (prior : Measure Θ) (x : Θ) (j : ℕ)
    (l : E n → ℝ) : Measure (E n) :=
  (prior.tilted (fun z : Θ ↦ l z.val)).map (fun z ↦ √(j:ℝ) • (z.val-x.val))

theorem local_interior {n : ℕ} {Θ : Set (E n)} {x : E n} (hx : x ∈ interior Θ) (R : ℝ) :
    ∀ᶠ j in atTop, ∀ y : E n, ‖y‖ ≤ R → back x j y ∈ Θ := by
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have lim := (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const R
  have small : ∀ᶠ j : ℕ in atTop, (√(j:ℝ))⁻¹*R < r :=
    (tendsto_order.mp (by simpa using lim : Tendsto (fun j : ℕ ↦ (√(j:ℝ))⁻¹*R) atTop (𝓝 0))).2 _ hr
  filter_upwards [small] with j hj
  intro y hy
  apply inside
  rw [Metric.mem_ball,dist_eq_norm,back,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
  exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr (sqrt_nonneg _))).trans_lt hj

private theorem markov_ball {n : ℕ} (P : Measure (E n)) [IsProbabilityMeasure P]
    (R : ℝ) (hr : 0 ≤ R) (hi : Integrable (fun z : E n ↦ ‖z‖) P) :
    R*P.real (Metric.closedBall 0 R)ᶜ ≤ ∫ z, ‖z‖ ∂P := by
  apply (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) (s₂ := {z | R ≤ ‖z‖}) ?_) hr).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ norm_nonneg) hi R)
  intro z hz
  exact le_of_lt (by simpa using hz)

private theorem gaussian_first {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (m : E n) :
    (∫ z, ‖z‖ ∂multivariateGaussian m K) ≤ ‖m‖ + ∫ z, ‖z‖ ∂multivariateGaussian (0 : E n) K := by
  let G := multivariateGaussian (0 : E n) K
  have shift : multivariateGaussian m K = G.map (fun z ↦ m+z) := by
    dsimp [G,multivariateGaussian]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  rw [shift,integral_map (by fun_prop) (by fun_prop)]
  have hi : Integrable (fun z : E n ↦ ‖z‖) G := IsGaussian.integrable_fun_id.norm
  have hj : Integrable (fun z : E n ↦ ‖m+z‖) G := ((integrable_const m).add
    (IsGaussian.integrable_fun_id (μ := G))).norm
  exact (integral_mono hj ((integrable_const ‖m‖).add hi) (fun z ↦ norm_add_le m z)).trans_eq
    (by change (∫ z, ‖m‖+‖z‖ ∂G) = _; rw [integral_add (integrable_const _) hi,integral_const]; simp [G])

/-- One compact-uniform likelihood expansion implies BvM for the physical posterior
once its exponential radius moment and the reference mean are stochastically bounded. -/
theorem physical_bvm {n : ℕ} {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)] {Θ : Set (E n)}
    (compact : IsCompact Θ) (x : Θ) (hx : x.val ∈ interior Θ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (d : E n → ℝ) (md : Measurable d)
    (cont : ContinuousAt d x.val) (pos : 0 < d x.val)
    (density : prior.map Subtype.val = volume.withDensity (fun z ↦ ENNReal.ofReal (d z)))
    (l : ∀ j, Ω j → E n → ℝ) (cl : ∀ j w, ContinuousOn (l j w) Θ)
    (v : ∀ j, Ω j → E n) {I : Matrix (Fin n) (Fin n) ℝ} (hp : I.PosDef)
    (center : TightAbove μ (fun j w ↦ ‖toEuclideanCLM (𝕜 := ℝ) I⁻¹ (v j w)‖))
    (moment : TightAbove μ (fun j w ↦ ∫ z : Θ, exp (√(j:ℝ)*‖z.val-x.val‖)
      ∂(prior.tilted (fun z ↦ l j w z.val))))
    (lan : ∀ R > (0:ℝ), ∀ ε > (0:ℝ), Tendsto (fun j ↦ (μ j).real {w | ∃ y : E n, ‖y‖ ≤ R ∧
      ε ≤ |l j w (back x.val j y)-l j w x.val -
        (y.ofLp ⬝ᵥ (v j w).ofLp - (y.ofLp ⬝ᵥ (I *ᵥ y.ofLp))/2)|}) atTop (𝓝 0)) :
    Vanishes μ (fun j w ↦ TV (rescaled prior x j (l j w))
      (multivariateGaussian (toEuclideanCLM (𝕜 := ℝ) I⁻¹ (v j w)) I⁻¹)) := by
  classical
  let K := I⁻¹
  let m := fun j w ↦ toEuclideanCLM (𝕜 := ℝ) K (v j w)
  let ext := fun j (w : Ω j) (z : E n) ↦ if z ∈ Θ then l j w z else 0
  have ml j w : Measurable (ext j w) := Measurable.dite (f := fun z : Θ ↦ l j w z.val)
    (g := fun _ ↦ 0) (cl j w).domRestrict.measurable measurable_const compact.isClosed.measurableSet
  let loc := fun j (w : Ω j) y ↦ ext j w (back x.val j y)
  let base := fun (j : ℕ) ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (d (back x.val j y)))
  let P := fun j w ↦ (base j).tilted (loc j w)
  let post := fun j (w : Ω j) ↦ prior.tilted (fun z : Θ ↦ l j w z.val)
  have prob j w : IsProbabilityMeasure (post j w) := probability_posterior prior compact (cl j w)
  have phys j (w : Ω j) : (post j w).map Subtype.val = (prior.map Subtype.val).tilted (ext j w) := by
    have emb := MeasurableEmbedding.subtype_coe compact.isClosed.measurableSet
    ext s hs
    rw [Measure.map_apply measurable_subtypeVal hs,tilted_apply_eq_ofReal_integral' _ (measurable_subtypeVal hs),
      tilted_apply_eq_ofReal_integral' _ hs,emb.setIntegral_map,emb.integral_map]
    simp [ext]
  have shift j (hj : 0 < j) (w : Ω j) : rescaled prior x j (l j w) = P j w := by
    have h := LocalGaussianComparison.rescale_posterior d (ext j w) md x.val (sqrt_pos.mpr (by exact_mod_cast hj : 0 < (j:ℝ)))
    change (post j w).map ((fun z : E n ↦ √(j:ℝ) • (z-x.val)) ∘ Subtype.val) = _
    rw [← Measure.map_map (by fun_prop) measurable_subtypeVal,phys,density]
    exact h
  have pprob j (hj : 0 < j) (w : Ω j) : IsProbabilityMeasure (P j w) := by
    rw [← shift j hj w]
    let := prob j w
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable (fun z : Θ ↦ √(j:ℝ) • (z.val-x.val)) (post j w))).mpr inferInstance
  have nz j (hj : 0 < j) (w : Ω j) : P j w ≠ 0 := by let := pprob j hj w; exact NeZero.ne _
  have unitI := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have kinv : K⁻¹ = I := nonsing_inv_nonsing_inv I unitI
  have gauss j (w : Ω j) : K⁻¹ *ᵥ (m j w).ofLp = (v j w).ofLp := by
    change (I⁻¹)⁻¹ *ᵥ (I⁻¹ *ᵥ (v j w).ofLp) = _
    rw [nonsing_inv_nonsing_inv I unitI,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),one_mulVec]
  have approx := LocalGaussianComparison.bvm_from_lan μ d md x.val cont pos loc
    (fun j w ↦ (ml j w).comp (show Measurable (back x.val j) by unfold back; fun_prop)) m hp.inv
  suffices approxP : Vanishes μ (fun j w ↦ TV (P j w) (multivariateGaussian (m j w) K)) by
    intro ε hε
    apply (approxP ε hε).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    simp only [shift j hj]; rfl
  apply approx
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    obtain ⟨w,_⟩ := nonempty_of_measure_ne_zero (by simp : μ j univ ≠ 0)
    constructor
    · constructor
      intro z
      apply nz j hj w
      change (base j).tilted _ = 0
      change base j = 0 at z
      rw [z,tilted_zero_measure]
    · intro u
      by_contra hf
      exact nz j hj u (tilted_of_not_integrable hf)
  · intro R hR ε hε
    apply (lan R hR ε hε).congr'
    filter_upwards [local_interior hx R] with j hj
    congr 1
    ext w
    simp only [mem_ofPred_eq]
    apply exists_congr
    intro y
    apply and_congr_right
    intro hy
    change _ ↔ ε ≤ |ext j w (back x.val j y)-ext j w (back x.val j 0) -
      (y.ofLp ⬝ᵥ (K⁻¹ *ᵥ (m j w).ofLp) - (y.ofLp ⬝ᵥ (K⁻¹ *ᵥ y.ofLp))/2)|
    rw [gauss,kinv]
    simp [ext,hj y hy,show back x.val j 0 = x.val by simp [back],x.property]
  · intro ε hε δ hδ
    obtain ⟨A,hA,smallA⟩ := center (δ/2) (half_pos hδ)
    obtain ⟨B,hB,smallB⟩ := moment (δ/2) (half_pos hδ)
    let C := ∫ z, ‖z‖ ∂multivariateGaussian (0 : E n) K
    have hC : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
    let R := (A+B+C+1)/ε
    have hR : 0 < R := div_pos (by positivity) hε
    have big : ε*R = A+B+C+1 := by dsimp [R]; field_simp
    refine ⟨R,hR,?_⟩
    filter_upwards [smallA,smallB,eventually_gt_atTop (0:ℕ)] with j ha hb hj
    let T := fun z : Θ ↦ √(j:ℝ) • (z.val-x.val)
    let radius := fun z : Θ ↦ √(j:ℝ)*‖z.val-x.val‖
    let momentJ := fun w ↦ ∫ z, exp (radius z) ∂post j w
    let S := (Metric.closedBall (0 : E n) R)ᶜ
    have sub : {w | ε ≤ (multivariateGaussian (m j w) K).real S + (P j w).real S} ⊆
        {w | A < ‖m j w‖} ∪ {w | B < momentJ w} := by
      intro w hw
      by_contra h
      have ma : ‖m j w‖ ≤ A := le_of_not_gt (fun a ↦ h (Or.inl a))
      have mb : momentJ w ≤ B := le_of_not_gt (fun a ↦ h (Or.inr a))
      let := prob j w
      let := pprob j hj w
      let := isCompact_iff_compactSpace.mp compact
      have mt : Measurable T := by dsimp [T]; fun_prop
      have cr : Continuous radius := by dsimp [radius]; fun_prop
      have ir : Integrable radius (post j w) := cr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have it (z : Θ) : ‖T z‖ = radius z := by simp [T,radius,norm_smul,abs_of_nonneg (sqrt_nonneg _)]
      have mp : P j w = (post j w).map T := (shift j hj w).symm
      have ip : Integrable (fun z : E n ↦ ‖z‖) (P j w) := by
        rw [mp,integrable_map_measure (by fun_prop) mt.aemeasurable]
        simpa only [Function.comp_def,it] using ir
      have first : (∫ z, ‖z‖ ∂P j w) ≤ momentJ w := by
        rw [mp,integral_map mt.aemeasurable (by fun_prop)]
        simp only [it]
        exact integral_mono ir ((continuous_exp.comp cr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (fun z ↦ (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (radius z)))
      have pg := markov_ball (multivariateGaussian (m j w) K) R hR.le IsGaussian.integrable_fun_id.norm
      have pp := markov_ball (P j w) R hR.le ip
      have gg := gaussian_first K (m j w)
      change _ ≤ ‖m j w‖ + C at gg
      change ε ≤ _ at hw
      change R*_ ≤ _ at pp pg
      dsimp [S] at hw
      nlinarith only [big,ma,mb,pg,pp,gg,first,mul_le_mul_of_nonneg_left hw hR.le]
    exact ((measureReal_mono (μ := μ j) sub).trans (measureReal_union_le ..)).trans_lt (by
      change (μ j).real {w | A < ‖m j w‖} + (μ j).real {w | B < momentJ w} < δ
      linarith)

end Camel.PhysicalBvM
