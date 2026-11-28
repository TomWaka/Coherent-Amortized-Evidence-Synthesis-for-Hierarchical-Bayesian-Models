module

public import CamelVerify.GaussianShift
public import CamelVerify.ShiftLocalization
public import CamelVerify.GaussianDensity
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Exact total variation of translated positive-definite Gaussian laws. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Set Real
open scoped ENNReal Topology
open Filter
namespace Camel.ShiftDistance

abbrev V (ι : Type*) := EuclideanSpace ℝ ι

/-- A linear discriminant of a multivariate Gaussian has the ordinary dot-product
variance even when the original covariance is singular. -/
theorem projection {ι : Type*} [Fintype ι] [DecidableEq ι] (m u : V ι) (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) :
    (multivariateGaussian m K).map (innerSL ℝ u) =
      gaussianReal ((innerSL ℝ u) m) (u.ofLp ⬝ᵥ (K *ᵥ u.ofLp)).toNNReal := by
  have mean := (innerSL ℝ u).integral_comp_comm (φ := id) (μ := multivariateGaussian m K) IsGaussian.integrable_id
  simp only [id_eq,integral_id_multivariateGaussian] at mean
  rw [IsGaussian.map_eq_gaussianReal,mean]
  have var := (covarianceBilin_self (μ := multivariateGaussian m K) IsGaussian.memLp_two_id u).symm
  rw [covarianceBilin_multivariateGaussian hK] at var
  change gaussianReal _ (Var[fun x ↦ inner ℝ u x; multivariateGaussian m K]).toNNReal = _
  rw [var]

theorem cdf {m b s : ℝ} (hs : 0 < s) :
    (gaussianReal m (s^2).toNNReal).real (Iic b) = GaussianShift.Φ ((b-m)/s) := by
  let ν := gaussianReal 0 1
  have e : ν.map (fun x : ℝ ↦ s*x + m) = gaussianReal m (s^2).toNNReal := by
    change (Measure.map ((· + m) ∘ (s * ·)) (gaussianReal 0 1)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,gaussianReal_map_add_const]
    simp
    congr 1
    exact (Real.toNNReal_of_nonneg (sq_nonneg s)).symm
  rw [← e,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 1
  have pre : (fun x : ℝ ↦ s*x+m) ⁻¹' Iic b = Iic ((b-m)/s) := by
    ext x; change s*x+m ≤ b ↔ x ≤ (b-m)/s
    rw [le_div_iff₀ hs]; constructor <;> intro h <;> linarith only [h,mul_comm x s]
  rw [pre]

/-- The leading factor is one half in the argument of Φ and the covariance enters
through its inverse. This also covers a zero displacement. -/
theorem gaussian_distance {ι : Type*} [Fintype ι] [DecidableEq ι] (m n : V ι) (K : Matrix ι ι ℝ)
    (hK : K.PosDef) :
    let d := (m-n).ofLp
    Transfer.TV (multivariateGaussian m K) (multivariateGaussian n K) =
      2*GaussianShift.Φ (sqrt (d ⬝ᵥ (K⁻¹ *ᵥ d))/2) - 1 := by
  intro d
  by_cases equal : m = n
  · subst n
    have z := GaussianShift.normal_shift (le_refl (0:ℝ))
    simpa [d,Transfer.TV] using z
  let P := fun v : V ι ↦ multivariateGaussian v K
  let u : V ι := WithLp.toLp 2 (K⁻¹ *ᵥ d)
  let L := innerSL ℝ u
  let δ := d ⬝ᵥ u.ofLp
  let s := sqrt δ
  let mid := (L m+L n)/2
  let A := L ⁻¹' Iic mid
  have sym : K⁻¹.IsSymm := by simpa [IsSymm] using hK.inv.isHermitian.eq
  have d0 : d ≠ 0 := by intro h; apply equal; apply sub_eq_zero.mp; exact WithLp.ofLp_injective 2 h
  have pos : 0 < δ := by simpa [δ,u] using hK.inv.dotProduct_mulVec_pos d0
  have hs : 0 < s := sqrt_pos.mpr pos
  have sqs : s^2 = δ := sq_sqrt pos.le
  have lin (y : V ι) : L y = y.ofLp ⬝ᵥ (K⁻¹ *ᵥ d) := by
    simp [L,innerSL_apply_apply,EuclideanSpace.inner_eq_star_dotProduct,u]
  have gap : L m - L n = δ := by
    simp only [lin,δ,u,← sub_dotProduct]; rfl
  have var : u.ofLp ⬝ᵥ (K *ᵥ u.ofLp) = δ := by
    dsimp [u,δ]
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hK.det_pos.ne'),one_mulVec,dotProduct_comm]
  have prob (v : V ι) : (P v).real A = GaussianShift.Φ ((mid-L v)/s) := by
    calc _ = ((P v).map L).real (Iic mid) := by
           rw [measureReal_def,measureReal_def,Measure.map_apply L.measurable measurableSet_Iic]
         _ = _ := by rw [projection _ _ _ hK.posSemidef,var,← sqs]; exact cdf hs
  have diff (y : V ι) : GaussianDensity.indexedLogDensity m K y - GaussianDensity.indexedLogDensity n K y =
      L y - mid := by
    have dl : d = m.ofLp-n.ofLp := rfl
    dsimp only [GaussianDensity.indexedLogDensity,mid]
    simp only [lin,dl,WithLp.ofLp_sub,mulVec_sub,dotProduct_sub,sub_dotProduct]
    rw [sym.dotProduct_mulVec_comm (x := m.ofLp) (y := y.ofLp),
      sym.dotProduct_mulVec_comm (x := n.ofLp) (y := y.ofLp),
      sym.dotProduct_mulVec_comm (x := n.ofLp) (y := m.ofLp)]
    ring
  have ma : MeasurableSet A := L.measurable measurableSet_Iic
  have hahn : IsHahnDecomposition (P m) (P n) A := by
    refine ⟨ma,?_,?_⟩
    · rw [show P m = _ from GaussianDensity.indexed_density m hK,show P n = _ from GaussianDensity.indexed_density n hK,
        restrict_withDensity ma,restrict_withDensity ma]
      apply withDensity_mono
      apply ae_restrict_of_forall_mem ma
      intro y hy
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by have : L y ≤ mid := hy; linarith only [diff y,this]))
    · rw [show P m = _ from GaussianDensity.indexed_density m hK,show P n = _ from GaussianDensity.indexed_density n hK,
        restrict_withDensity ma.compl,restrict_withDensity ma.compl]
      apply withDensity_mono
      apply ae_restrict_of_forall_mem ma.compl
      intro y hy
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by have : ¬ L y ≤ mid := hy; linarith only [diff y,this]))
  have b₁ : (mid-L m)/s = -(s/2) := by rw [div_eq_iff hs.ne']; dsimp [mid]; nlinarith only [gap,sqs]
  have b₂ : (mid-L n)/s = s/2 := by rw [div_eq_iff hs.ne']; dsimp [mid]; nlinarith only [gap,sqs]
  change Transfer.TV (P m) (P n) = 2*GaussianShift.Φ (s/2) - 1
  rw [Transfer.TV,hahn.tvDist_eq,measureReal_compl ma,measureReal_compl ma,probReal_univ,probReal_univ,
    prob,prob,b₁,b₂,GaussianShift.cdf_reflect]
  ring

/-- Continuity of the standard Gaussian distribution function, including at zero. -/
theorem continuous_cdf : Continuous GaussianShift.Φ := by
  let N := gaussianReal 0 1
  have : NullSingletonClass N := nullSingletonClass_gaussianReal one_ne_zero
  apply continuous_iff_continuousAt.mpr
  intro a
  have h := (integrable_const (μ := N) (1:ℝ)).integrableOn (s := Iic (a+1))
  have c := h.continuousOn_Iic_primitive_Iic.continuousAt (Iic_mem_nhds (lt_add_one a))
  change ContinuousAt (fun t ↦ N.real (Iic t)) a
  simpa using c

/-- Equal information matrices and score displacements as in the shift proposition. -/
theorem information_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Matrix ι ι ℝ) (hI : I.PosDef)
    (x b : V ι) :
    Transfer.TV (multivariateGaussian (WithLp.toLp 2 (I⁻¹ *ᵥ (x+b).ofLp)) I⁻¹)
      (multivariateGaussian (WithLp.toLp 2 (I⁻¹ *ᵥ x.ofLp)) I⁻¹) =
        2*GaussianShift.Φ (sqrt (b.ofLp ⬝ᵥ (I⁻¹ *ᵥ b.ofLp))/2)-1 := by
  rw [gaussian_distance _ _ _ hI.inv]
  have mat : I⁻¹⁻¹ = I := Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hI.det_pos.ne')
  have dif : (WithLp.toLp 2 (I⁻¹ *ᵥ (x+b).ofLp) - WithLp.toLp 2 (I⁻¹ *ᵥ x.ofLp)).ofLp =
      I⁻¹ *ᵥ b.ofLp := by change I⁻¹ *ᵥ (x.ofLp+b.ofLp)-I⁻¹ *ᵥ x.ofLp = _; rw [mulVec_add,add_sub_cancel_left]
  rw [dif,mat,mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hI.det_pos.ne'),one_mulVec,dotProduct_comm]

/-- Transfer of a random score displacement through the exact Gaussian formula.
The two BvM approximation errors and the score limit live on the same experiment.
All probabilities may be outer, with a different sample space at each J. -/
theorem posterior_shift_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] (law : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (law j)]
    (I : Matrix ι ι ℝ) (hI : I.PosDef) (b : V ι) (hb : b ≠ 0)
    (Δ B : ∀ j, Ω j → V ι) (P Q : ∀ j, Ω j → Measure (V ι))
    [∀ j w, IsProbabilityMeasure (P j w)] [∀ j w, IsProbabilityMeasure (Q j w)] :
    let N := fun x : V ι ↦ multivariateGaussian (WithLp.toLp 2 (I⁻¹ *ᵥ x.ofLp)) I⁻¹
    let F := fun x : V ι ↦ 2*GaussianShift.Φ (sqrt (x.ofLp ⬝ᵥ (I⁻¹ *ᵥ x.ofLp))/2)-1
    PosteriorScore.Vanishes law (fun j w ↦ ‖B j w-b‖) →
    PosteriorScore.Vanishes law (fun j w ↦ Transfer.TV (P j w) (N (Δ j w+B j w))) →
    PosteriorScore.Vanishes law (fun j w ↦ Transfer.TV (Q j w) (N (Δ j w))) →
    0 < F b ∧ PosteriorScore.Vanishes law (fun j w ↦ |Transfer.TV (P j w) (Q j w)-F b|) := by
  intro N F bias approx₁ approx₀
  have pos : 0 < b.ofLp ⬝ᵥ (I⁻¹ *ᵥ b.ofLp) := by
    apply hI.inv.dotProduct_mulVec_pos
    exact fun h ↦ hb (WithLp.ofLp_injective 2 h)
  have cdf' := continuous_cdf
  have c : Continuous F := by dsimp [F,dotProduct,mulVec]; fun_prop
  refine ⟨GaussianShift.shift_strictly_positive (half_pos (sqrt_pos.mpr pos)),?_⟩
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := b)) (ε/3) he
  have limit := ((approx₁ _ he).add (approx₀ _ he)).add (bias _ hδ)
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ (by simpa using limit)
  intro j
  let U := {w | ε/3 ≤ Transfer.TV (P j w) (N (Δ j w+B j w))}
  let T := {w | ε/3 ≤ Transfer.TV (Q j w) (N (Δ j w))}
  let D := {w | δ ≤ ‖B j w-b‖}
  have sub : {w | ε ≤ |Transfer.TV (P j w) (Q j w)-F b|} ⊆ U ∪ T ∪ D := by
    intro w hw
    by_contra neg
    have no := not_or.mp neg
    have nu := not_or.mp no.1
    have p : Transfer.TV (P j w) (N (Δ j w+B j w)) < ε/3 := lt_of_not_ge nu.1
    have q : Transfer.TV (Q j w) (N (Δ j w)) < ε/3 := lt_of_not_ge nu.2
    have nd : ‖B j w-b‖ < δ := lt_of_not_ge no.2
    have small : |F (B j w)-F b| < ε/3 := by simpa [Real.dist_eq] using near (show dist (B j w) b < δ from nd)
    have cmp := Transfer.shift_comparison (P j w) (Q j w) (N (Δ j w+B j w)) (N (Δ j w))
    rw [show Transfer.TV (N (Δ j w+B j w)) (N (Δ j w)) = F (B j w) from information_shift I hI _ _] at cmp
    have tri := abs_sub_le (Transfer.TV (P j w) (Q j w)) (F (B j w)) (F b)
    change ε ≤ _ at hw
    linarith only [tri,hw,cmp,small,p,q]
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le U T) le_rfl))

/-- The learned likelihood inherits exponential localization for a merely tight
global score error. On the good score event it costs K in each linear bound. -/
theorem shifted_moment {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] (law : ∀ j, Measure (Ω j))
    [∀ j, IsProbabilityMeasure (law j)] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {Θ : Set E}
    (compact : IsCompact Θ) (conv : Convex ℝ Θ) (x₀ : Θ) (d : ℕ)
    (prior : Measure Θ) [IsProbabilityMeasure prior] (l : ∀ j, Ω j → Θ → ℝ) (R : ∀ j, Ω j → E → ℝ)
    (ml : ∀ j w, Measurable (l j w)) (smooth : ∀ j w x, x ∈ Θ → ContDiffAt ℝ 1 (R j w) x) :
    let t := fun (j : ℕ) (x : Θ) ↦ √(j:ℝ)*‖x.val-x₀.val‖
    let Z := fun j w ↦ PosteriorScore.scaledScore Θ j (R j w)
    (∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ j in atTop, ∃ v : ℝ, 0 < v ∧
      c*v ≤ prior.real {x | t j x ≤ 1} ∧ ∀ k : ℕ, prior.real {x | t j x ≤ (k:ℝ)+1} ≤ C*v*((k:ℝ)+1)^d) →
    (∀ δ : ℝ, 0 < δ → ∃ A B κ : ℝ, 0 < κ ∧ ∀ᶠ j in atTop, (law j).real
      {w | ¬ PosteriorLocalization.LikelihoodBounds (t j) (fun x ↦ l j w x-l j w x₀) A B κ} < δ) →
    PosteriorScore.TightAbove law Z →
    PosteriorScore.TightAbove law (fun j w ↦ ∫ x, exp (t j x) ∂prior.tilted (fun x ↦ l j w x+R j w x.val)) := by
  intro t Z geom likelihood tight
  exact ShiftLocalization.learned_moment_tight law compact conv x₀ d prior l ml R smooth tight geom likelihood

end Camel.ShiftDistance
