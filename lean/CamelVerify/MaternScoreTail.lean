module

public import CamelVerify.MaternSpectral
public import CamelVerify.SpectralZeta
public import CamelVerify.SpectralSchedule
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Rectangular Matérn projection errors through order two in physical Euclidean coordinates. -/

@[expose] public section

open Set Filter MeasureTheory Camel.MaternAnalytic Camel.MaternSpectral
open scoped Topology

namespace Camel.MaternScoreTail

abbrev Parameter (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The physical parameter set carries the Euclidean metric used by the score. -/
def box {d : ℕ} (lo hi : Fin d → ℝ) : Set (Parameter d) :=
  {z | ∀ i, z i ∈ Icc (lo i) (hi i)}

private theorem box_geometry {d : ℕ} (lo hi : Fin d → ℝ) (width : ∀ i, lo i < hi i) :
    IsClosed (box lo hi) ∧ Convex ℝ (box lo hi) ∧ (interior (box lo hi)).Nonempty := by
  let e (i : Fin d) := EuclideanSpace.proj (𝕜 := ℝ) i
  have eqn : box lo hi = ⋂ i, e i ⁻¹' Icc (lo i) (hi i) := by ext; simp [box, e]
  rw [eqn]
  refine ⟨isClosed_iInter (fun i ↦ isClosed_Icc.preimage (e i).continuous),
    convex_iInter (fun i ↦ (convex_Icc _ _).linear_preimage (e i).toLinearMap), ?_⟩
  let U := ⋂ i, e i ⁻¹' Ioo (lo i) (hi i)
  have hopen : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (e i).continuous
  have sub : U ⊆ ⋂ i, e i ⁻¹' Icc (lo i) (hi i) :=
    iInter_mono fun _ ↦ preimage_mono Ioo_subset_Icc_self
  let mid : Parameter d := WithLp.toLp 2 (fun i ↦ (lo i + hi i) / 2)
  refine ⟨mid, interior_maximal sub hopen ?_⟩
  apply mem_iInter.mpr
  intro i
  change lo i < (lo i + hi i) / 2 ∧ (lo i + hi i) / 2 < hi i
  constructor <;> linarith [width i]

private theorem smooth_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {q : ℕ} {K : V → Matrix (Fin n) (Fin n) ℝ} {z : V}
    (h : ∀ i j, ContDiffAt ℝ q (fun x ↦ K x i j) z) :
    ContDiffAt ℝ q (fun x ↦ (K x).det) z := by
  simp_rw [Matrix.det_apply']; fun_prop

/-- Ambient smoothness at a physical parameter follows from latent covariance
positivity at that point, even for a point on a face of the parameter rectangle. -/
theorem realLogLik_contDiffAt_order (q : ℕ) {n p d : ℕ} (D : Distances n) (u s t : Fin d)
    (b : Fin p → Fin d) (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (z : Parameter d)
    (latent : Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (D i j * Real.exp (-z s)))) :
    ContDiffAt ℝ q (fun x : Parameter d ↦ realLogLik D u s t b Y X x.ofLp) z := by
  let K := fun x : Parameter d ↦ Identification.covariance D (x s) (Real.exp (x u)) (Real.exp (x t))
  let R : Distances n := fun i j ↦ Matern.corr (D i j * Real.exp (-z s))
  have kz : K z = Real.exp (z u) • R + Real.exp (z t) • 1 := by
    ext i j
    change _ + (if i = j then _ else _) = Real.exp (z u) * R i j +
      Real.exp (z t) * ((1 : Distances n) i j)
    by_cases h : i = j <;> simp [Matrix.one_apply, h, R]
  have nz : (K z).det ≠ 0 := by
    rw [kz]
    exact (Matrix.PosDef.posSemidef_add (latent.smul (Real.exp_nonneg _))
      (Matrix.PosDef.smul Matrix.PosDef.one (Real.exp_pos _))).det_pos.ne'
  have coords (i : Fin d) : ContDiffAt ℝ q (fun x : Parameter d ↦ x i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have entries (i j : Fin n) : ContDiffAt ℝ q (fun x ↦ K x i j) z := by
    by_cases h : i = j <;> simp only [K, Identification.covariance, Matern.corr, h, ↓reduceIte] <;>
      fun_prop
  have detD := smooth_det entries
  have invD (i j : Fin n) : ContDiffAt ℝ q (fun x ↦ (K x)⁻¹ i j) z := by
    have adj : ContDiffAt ℝ q (fun x ↦ (K x).adjugate i j) z := by
      simp_rw [Matrix.adjugate_apply]
      apply smooth_det
      intro a c
      by_cases h : a = j
      · subst a; simp_rw [Matrix.updateRow_self]; exact contDiffAt_const
      · simp_rw [Matrix.updateRow_ne h]; exact entries a c
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact (detD.inv nz).mul adj
  let v := fun (x : Parameter d) i ↦ Y i - ∑ j, X i j * x (b j)
  have resD (i : Fin n) : ContDiffAt ℝ q (fun x ↦ v x i) z := by
    dsimp [v]; fun_prop
  have qD : ContDiffAt ℝ q (fun x ↦ ∑ i, ∑ j, v x i * (K x)⁻¹ i j * v x j) z :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ((resD i).mul (invD i j)).mul (resD j)
  change ContDiffAt ℝ q (fun x ↦ -((∑ i, ∑ j, v x i * (K x)⁻¹ i j * v x j) +
    Real.log (K x).det + (n : ℝ) * Real.log (2 * Real.pi)) / 2) z
  exact (((qD.add (detD.log nz)).add contDiffAt_const).neg).div_const 2

theorem realLogLik_contDiffAt {n p d : ℕ} (D : Distances n) (u s t : Fin d)
    (b : Fin p → Fin d) (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (z : Parameter d)
    (latent : Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (D i j * Real.exp (-z s)))) :
    ContDiffAt ℝ 1 (fun x : Parameter d ↦ realLogLik D u s t b Y X x.ofLp) z :=
  realLogLik_contDiffAt_order 1 D u s t b Y X z latent

section Projection

variable {d : ℕ} (lo hi : Fin d → ℝ) (width : ∀ i, lo i < hi i)

/-- Moments under the pushforward of the normalized product arcsine probability. -/
noncomputable def moment (g : (Fin d → ℝ) → ℝ) (k : Fin d → ℕ) : ℝ :=
  let e := Spectral.boxAffine lo hi width
  ∫ x, Spectral.tensor k (e.symm x) * g x ∂(Measure.pi (fun _ ↦ Spectral.arcsine)).map e

/-- Full rectangular projection, including its constant coefficient. -/
noncomputable def projection (m : ℕ) (g : (Fin d → ℝ) → ℝ) (z : Parameter d) : ℝ :=
  ∑ k ∈ SpectralTail.rectangle d m, moment lo hi width g k *
    Spectral.tensor k ((Spectral.boxAffine lo hi width).symm z.ofLp)

/-- Physical coordinate differential of the inverse affine map to the unit box. -/
noncomputable def slope (i : Fin d) : Parameter d →L[ℝ] ℝ :=
  ((hi i - lo i) / 2)⁻¹ • EuclideanSpace.proj i

/-- Translation term in the inverse affine map. -/
noncomputable def offset (i : Fin d) : ℝ := -((lo i + hi i) / 2) / ((hi i - lo i) / 2)

private theorem normalized (z : Parameter d) :
    (fun i ↦ slope lo hi i z + offset lo hi i) =
      (Spectral.boxAffine lo hi width).symm z.ofLp := by
  funext i
  change ((hi i - lo i) / 2)⁻¹ * z i + _ =
    (z i - (lo i + hi i) / 2) / ((hi i - lo i) / 2)
  unfold offset
  ring

private theorem projection_eq_polynomial (m : ℕ) (g : (Fin d → ℝ) → ℝ) :
    projection lo hi width m g =
      SpectralTail.polynomial m (moment lo hi width g) (slope lo hi) (offset lo hi) := by
  funext z
  simp only [projection, SpectralTail.polynomial, Dictionary.partialTensor_zero,
    normalized lo hi width]

/-- The polynomial differentiated here is exactly the coefficient evaluator used in
the score theorem, plus its parameter-independent constant. -/
theorem projection_eq_evaluate (m : ℕ) (g : (Fin d → ℝ) → ℝ) (z : Parameter d) :
    projection lo hi width m g z =
      Dictionary.evaluate (Dictionary.index d m) (slope lo hi) (offset lo hi) z
        (SpectralTail.coefficients d m (moment lo hi width g)) + moment lo hi width g 0 := by
  rw [projection_eq_polynomial]
  exact SpectralTail.polynomial_eq_evaluate ..

include width in
private theorem unitBound (z : Parameter d) (hz : z ∈ box lo hi) (i : Fin d) :
      |slope lo hi i z + offset lo hi i| ≤ 1 := by
    rw [congrFun (normalized lo hi width z) i, abs_le]
    change -1 ≤ (z i - (lo i + hi i) / 2) / ((hi i - lo i) / 2) ∧
      (z i - (lo i + hi i) / 2) / ((hi i - lo i) / 2) ≤ 1
    have pos := half_pos (sub_pos.mpr (width i))
    exact ⟨(le_div_iff₀ pos).mpr (by linarith [(hz i).1]),
      (div_le_iff₀ pos).mpr (by linarith [(hz i).2])⟩

private theorem polynomial_values {r A : ℝ} (g : (Fin d → ℝ) → ℝ)
    (hg : Expansion r A (fun x ↦ g ((Spectral.boxAffine lo hi width) (fun i ↦ (x i : ℝ))))) :
    (∀ k, |moment lo hi width g k| ≤ A * r^(∑ i, k i)) ∧
    ∀ z ∈ box lo hi, Tendsto (fun N ↦ SpectralTail.polynomial N (moment lo hi width g)
      (slope lo hi) (offset lo hi) z) atTop (𝓝 (g z.ofLp)) := by
  obtain ⟨decay, values⟩ := physical_values lo hi width g hg
  refine ⟨decay, ?_⟩
  intro z hz
  simp only [← projection_eq_polynomial, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [values ε hε] with m hm
  exact (show |projection lo hi width m g z - g z.ofLp| < ε from hm z.ofLp hz)

/-- A common geometric base gives a common physical-coordinate derivative constant.
The conclusion uses the ambient Fréchet derivative on the entire closed rectangle. -/
theorem physical_tail_of_expansion {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : (Fin d → ℝ) → ℝ) (A : ℝ), 0 ≤ A →
      Expansion r A (fun x ↦ g ((Spectral.boxAffine lo hi width) (fun i ↦ (x i : ℝ)))) →
      (∀ z ∈ box lo hi, ContDiffAt ℝ 1 (fun y : Parameter d ↦ g y.ofLp) z) →
      ∀ m z, z ∈ box lo hi →
        ‖fderiv ℝ (fun y ↦ projection lo hi width m g y - g y.ofLp) z‖ ≤
          (B * (((m : ℝ) + 1)^2 * r^m)) * A := by
  obtain ⟨hc, hv, hi'⟩ := box_geometry lo hi width
  obtain ⟨B, hB, bound⟩ := SpectralTail.first_derivative_tail hr hr' hc hv hi'
    (slope lo hi) (offset lo hi) (unitBound lo hi width)
  refine ⟨B, hB, fun g A hA hg smooth ↦ ?_⟩
  obtain ⟨decay, values⟩ := polynomial_values lo hi width g hg
  simp only [projection_eq_polynomial]
  exact bound _ _ _ hA decay values smooth

private theorem physical_tails {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ B : ℕ → ℝ, (∀ q, 0 ≤ B q) ∧ ∀ (g : (Fin d → ℝ) → ℝ) (A : ℝ), 0 ≤ A →
      Expansion r A (fun x ↦ g ((Spectral.boxAffine lo hi width) (fun i ↦ (x i : ℝ)))) →
      (∀ z ∈ box lo hi, ContDiffAt ℝ 2 (fun y : Parameter d ↦ g y.ofLp) z) →
      ∀ q ≤ 2, ∀ m z, z ∈ box lo hi →
        ‖iteratedFDeriv ℝ q (fun y ↦ projection lo hi width m g y - g y.ofLp) z‖ ≤
          B q * (((m : ℝ) + 1)^(2*q) * r^m) * A := by
  obtain ⟨hc, hv, hi'⟩ := box_geometry lo hi width
  obtain ⟨B, hB, bound⟩ := SpectralTail.derivative_tails hr hr' hc hv hi'
    (slope lo hi) (offset lo hi) (unitBound lo hi width)
  refine ⟨B, hB, fun g A hA hg smooth ↦ ?_⟩
  obtain ⟨decay, values⟩ := polynomial_values lo hi width g hg
  simp only [projection_eq_polynomial]
  exact bound _ _ _ hA decay values smooth

end Projection

/-- The real Gaussian group log likelihood with the manuscript's coordinate order:
regression, log signal variance, log range, log nugget variance. -/
noncomputable def groupLogLik {L : Type*} [PseudoMetricSpace L] {n p : ℕ}
    (l : Fin n → L) (Y : Parameter n) (X : Parameter p →L[ℝ] Parameter n) :
    (Fin (p + 3) → ℝ) → ℝ :=
  realLogLik (fun i j ↦ Real.sqrt 3 * dist (l i) (l j))
    ⟨p, by omega⟩ ⟨p + 1, by omega⟩ ⟨p + 2, by omega⟩ (Fin.castAdd 3)
    (fun i ↦ Y i) (fun i j ↦ X (EuclideanSpace.single j 1) i)

private theorem gp_physical_expansion {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p + 3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩))) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧ ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ (Y : Parameter n) (X : Parameter p →L[ℝ] Parameter n),
      Expansion r (C * (1 + ‖Y‖^2 + ‖X‖^2)) (fun t ↦ groupLogLik l Y X
        ((Spectral.boxAffine lo hi width) (fun i ↦ (t i : ℝ)))) := by
  let a := fun i ↦ (lo i + hi i) / 2
  let w := fun i ↦ (hi i - lo i) / 2
  have wpos (i) : 0 < w i := half_pos (sub_pos.mpr (width i))
  obtain ⟨r, C, hr, hr', hC, series⟩ := gp_expansion hc N p a w (by
    intro n hn l hl x hx
    let z : Parameter (p + 3) := WithLp.toLp 2 (fun i ↦ a i + w i * x i)
    apply model n hn l hl z
    intro i
    have prod := mul_le_mul_of_nonneg_left (hx i).1 (wpos i).le
    have prod' := mul_le_mul_of_nonneg_left (hx i).2 (wpos i).le
    change lo i ≤ a i + w i * x i ∧ a i + w i * x i ≤ hi i
    dsimp [a, w] at *
    constructor <;> linarith)
  exact ⟨r, C, hr, hr', hC, series⟩

private theorem gp_pointwise {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p + 3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩))) :
    ∃ (ρ : ℝ) (Cq : ℕ → ℝ), 1 < ρ ∧ (∀ q, 0 < Cq q) ∧
      ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ (Y : Parameter n) (X : Parameter p →L[ℝ] Parameter n) (q : ℕ), q ≤ 2 → ∀ m : ℕ,
      let g := groupLogLik l Y X
      let err := fun z : Parameter (p + 3) ↦ projection lo hi width m g z - g z.ofLp
      let H := 1 + ‖Y‖^2 + ‖X‖^2
      ∀ z ∈ box lo hi, ‖iteratedFDeriv ℝ q err z‖ ≤ Cq q * H * ((m : ℝ) + 1)^(2*q) / ρ^m := by
  obtain ⟨r, C, hr, hr', hC, series⟩ := gp_physical_expansion hc N p lo hi width model
  obtain ⟨B, hB, tail⟩ := physical_tails lo hi width hr hr'
  refine ⟨r⁻¹, fun q ↦ B q * C + 1, (one_lt_inv₀ hr).mpr hr', fun q ↦ by
    have := hB q; positivity, ?_⟩
  intro n hn l hl Y X q hq m g err H
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have smooth (z : Parameter (p + 3)) (hz : z ∈ box lo hi) :
      ContDiffAt ℝ 2 (fun y : Parameter (p + 3) ↦ g y.ofLp) z := by
    obtain ⟨P, hP, hG, hcov⟩ := model n hn l hl z hz
    let := hP
    apply realLogLik_contDiffAt_order 2
    exact correlation_psd P (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _
      (Real.exp_pos _) hcov
  intro z hz
  apply (tail g (C * H) (mul_nonneg hC hH) (series n hn l hl Y X) smooth q hq m z hz).trans
  simp only [div_eq_mul_inv, inv_pow, inv_inv]
  calc B q * (((m : ℝ) + 1)^(2*q) * r^m) * (C * H) =
         (B q * C) * (H * ((m : ℝ) + 1)^(2*q) * r^m) := by ring
       _ ≤ (B q * C + 1) * (H * ((m : ℝ) + 1)^(2*q) * r^m) :=
         mul_le_mul_of_nonneg_right (by linarith) (by positivity)
       _ = _ := by ring

/-- Manuscript lemma `lem:chebyshev-tail`. One geometric radius works for the value,
the Fréchet derivative and the Hessian in physical Euclidean coordinates, including
every face of the parameter box and every admissible group. -/
theorem gp_chebyshev_tail {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p + 3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩))) :
    ∃ (ρ : ℝ) (Cq : ℕ → ℝ), 1 < ρ ∧ (∀ q, 0 < Cq q) ∧
      ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ (Y : Parameter n) (X : Parameter p →L[ℝ] Parameter n) (q : ℕ), q ≤ 2 → ∀ m : ℕ,
      let g := groupLogLik l Y X
      let err := fun z : Parameter (p + 3) ↦ projection lo hi width m g z - g z.ofLp
      let H := 1 + ‖Y‖^2 + ‖X‖^2
      (⨆ z : box lo hi, ‖iteratedFDeriv ℝ q err z.val‖) ≤ Cq q * H * ((m : ℝ) + 1)^(2*q) / ρ^m := by
  obtain ⟨ρ, Cq, hρ, hC, tail⟩ := gp_pointwise hc N p lo hi width model
  refine ⟨ρ, Cq, hρ, hC, ?_⟩
  intro n hn l hl Y X q hq m g err H
  have : Nonempty (box lo hi) := ((box_geometry lo hi width).2.2.mono interior_subset).to_subtype
  exact ciSup_le fun z ↦ tail n hn l hl Y X q hq m z.val z.property

/-- Order one of the manuscript's tensor-Chebyshev tail bound, with a single
radius and constant for all admissible groups. The two suprema express the same
estimate in the Fréchet operator norm and the Euclidean norm used by the score. -/
theorem gp_first_derivative_tail {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p + 3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩))) :
    ∃ ρ C₁ : ℝ, 1 < ρ ∧ 0 < C₁ ∧ ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ (Y : Parameter n) (X : Parameter p →L[ℝ] Parameter n) (m : ℕ),
      let g := groupLogLik l Y X
      let err := fun z : Parameter (p + 3) ↦ projection lo hi width m g z - g z.ofLp
      let H := 1 + ‖Y‖^2 + ‖X‖^2
      (⨆ z : box lo hi, ‖fderiv ℝ err z.val‖) ≤ C₁ * H * ((m : ℝ) + 1)^2 / ρ^m ∧
      (⨆ z : box lo hi, ‖gradient err z.val‖) ≤ C₁ * H * ((m : ℝ) + 1)^2 / ρ^m ∧
      ∀ z ∈ box lo hi,
        ‖fderiv ℝ (fun y ↦ Dictionary.evaluate (Dictionary.index (p + 3) m)
          (slope lo hi) (offset lo hi) y (SpectralTail.coefficients (p + 3) m (moment lo hi width g))
          + moment lo hi width g 0 - g y.ofLp) z‖ ≤ C₁ * (((m : ℝ) + 1)^2 * (ρ^m)⁻¹) * H := by
  obtain ⟨ρ, Cq, hρ, hC, tail⟩ := gp_pointwise hc N p lo hi width model
  refine ⟨ρ, Cq 1, hρ, hC 1, ?_⟩
  intro n hn l hl Y X m g err H
  have pointwise (z : box lo hi) : ‖fderiv ℝ err z.val‖ ≤
      Cq 1 * H * ((m : ℝ) + 1)^2 / ρ^m := by
    simpa only [norm_iteratedFDeriv_one, Nat.mul_one] using
      tail n hn l hl Y X 1 (by decide) m z.val z.property
  have : Nonempty (box lo hi) := ((box_geometry lo hi width).2.2.mono interior_subset).to_subtype
  refine ⟨ciSup_le pointwise, ciSup_le fun z ↦ ?_, fun z hz ↦ ?_⟩
  · simpa only [gradient, (InnerProductSpace.toDual ℝ (Parameter (p + 3))).symm.norm_map]
      using pointwise z
  · simp_rw [← projection_eq_evaluate]
    exact (pointwise ⟨z, hz⟩).trans_eq (by ring)

section Oracle

variable {d : ℕ} (lo hi : Fin d → ℝ) (width : ∀ i, lo i < hi i)

noncomputable abbrev quadrature :=
  (Measure.pi (fun _ : Fin d ↦ Spectral.arcsine)).map (Spectral.boxAffine lo hi width)

/-- Half of the iid pair moment in each ordered nonconstant dictionary coordinate. -/
noncomputable def pairCoefficients (m : ℕ) (g : (Fin d → ℝ) → ℝ) :
    Parameter (Fintype.card (Dictionary.Index d m)) :=
  let e := Spectral.boxAffine lo hi width
  let ν := quadrature lo hi width
  WithLp.toLp 2 (fun i ↦ (1 / 2 : ℝ) * ∫ z,
    (Spectral.tensor (Dictionary.index d m i) (e.symm z.1) -
     Spectral.tensor (Dictionary.index d m i) (e.symm z.2)) * (g z.1 - g z.2) ∂ν.prod ν)

private theorem pair_eq_coefficients {r A : ℝ} (m : ℕ) (g : (Fin d → ℝ) → ℝ)
    (h : Expansion r A (fun x ↦ g ((Spectral.boxAffine lo hi width) (fun i ↦ (x i : ℝ))))) :
    pairCoefficients lo hi width m g = SpectralTail.coefficients d m (moment lo hi width g) := by
  let e := Spectral.boxAffine lo hi width
  let emb := fun x : ChebyshevReconstruction.Cube d ↦ fun i ↦ (x i : ℝ)
  have ce : Continuous emb := by dsimp [emb]; fun_prop
  have inj : Function.Injective emb := fun x y hxy ↦ funext fun i ↦ Subtype.ext (congrFun hxy i)
  have L2 : MemLp g 2 (quadrature lo hi width) := by
    apply e.memLp_map_measure_iff.mpr
    rw [← (ChebyshevReconstruction.cubeLaw_map d).map_eq]
    apply (ce.isClosedEmbedding inj).measurableEmbedding.memLp_map_measure_iff.mpr
    exact h.2.choose.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply WithLp.ofLp_injective 2
  funext i
  exact Spectral.rectangle_pair_coefficient lo hi width (Dictionary.index_ne_zero d m i) g L2

include width in
private theorem dictionary_sup (m q : ℕ) (hq : q ≤ 2) :
    let V := Parameter (Fintype.card (Dictionary.Index d m))
    let f := Dictionary.evaluate (Dictionary.index d m) (slope lo hi) (offset lo hi)
    (⨆ z : box lo hi, ⨆ c : {c : V // ‖c‖ ≤ 1},
      ‖iteratedFDeriv ℝ q (fun y ↦ f y c.val) z.val‖) ≤
      (2^d * (Dictionary.slopeSum (slope lo hi))^q) * ((m : ℝ) + 1)^((d : ℝ)/2 + 2*q) := by
  intro V f
  have : Nonempty (box lo hi) := ((box_geometry lo hi width).2.2.mono interior_subset).to_subtype
  have : Nonempty {c : V // ‖c‖ ≤ 1} := ⟨0, by simp⟩
  apply ciSup_le
  intro z
  apply ciSup_le
  intro c
  obtain ⟨h₀,h₁,h₂⟩ := Dictionary.rectangular_bounds m (slope lo hi) (offset lo hi)
    (unitBound lo hi width z.val z.property) c.val
  have hs : 0 ≤ Dictionary.slopeSum (slope lo hi) := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hc : ‖c.val‖ * (2 : ℝ)^d ≤ 2^d := mul_le_of_le_one_left (by positivity) c.property
  interval_cases q
  · simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one, Nat.cast_zero, mul_zero, add_zero]
    exact h₀.trans (by gcongr)
  · simp only [norm_iteratedFDeriv_one, pow_one, Nat.cast_one, mul_one]
    exact h₁.trans (by gcongr)
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    norm_num
    exact h₂.trans (by gcongr)

end Oracle

/-- Pairwise oracle and spectral approximation for the actual Matérn group likelihood. -/
theorem gp_spectral_oracle {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p + 3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩))) :
    ∃ (ρ C : ℝ) (B : ℕ → ℝ), 1 < ρ ∧ 0 < C ∧ (∀ q, 0 < B q) ∧
      ∀ m : ℕ,
      let d := p + 3
      let V := Parameter (Fintype.card (Dictionary.Index d m))
      let ev := Dictionary.evaluate (Dictionary.index d m) (slope lo hi) (offset lo hi)
      (∀ q ≤ 2, (⨆ z : box lo hi, ⨆ c : {c : V // ‖c‖ ≤ 1},
        ‖iteratedFDeriv ℝ q (fun y ↦ ev y c.val) z.val‖) ≤
          B q * ((m : ℝ) + 1)^((d : ℝ)/2 + 2*q)) ∧
      ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ (Y : Parameter n) (X : Parameter p →L[ℝ] Parameter n),
      let g := groupLogLik l Y X
      let a := pairCoefficients lo hi width m g
      let c := ∫ x, g x ∂quadrature lo hi width
      let H := 1 + ‖Y‖^2 + ‖X‖^2
      (∀ z, ev z a + c = projection lo hi width m g z) ∧ ‖a‖ ≤ C * H ∧
      ∀ q ≤ 2, (⨆ z : box lo hi, ‖iteratedFDeriv ℝ q (fun y ↦ ev y a + c - g y.ofLp) z.val‖)
        ≤ B q * H * ((m : ℝ) + 1)^(2*q) / ρ^m := by
  obtain ⟨r, K, hr, hr', hK, series⟩ := gp_physical_expansion hc N p lo hi width model
  obtain ⟨ρ, R, hρ, hR, remainder⟩ := gp_chebyshev_tail hc N p lo hi width model
  obtain ⟨A, hA, envelope⟩ := SpectralTail.coefficient_envelope hr hr' (p+3)
  let D := fun q : ℕ ↦ (2 : ℝ)^(p+3) * (Dictionary.slopeSum (slope lo hi))^q
  refine ⟨ρ, A*K+1, fun q ↦ max (D q) (R q), hρ, by positivity, fun q ↦
    (hR q).trans_le (le_max_right ..), ?_⟩
  intro m d V ev
  constructor
  · intro q hq
    apply (dictionary_sup lo hi width m q hq).trans
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  intro n hn l hl Y X g a c H
  have expansion := series n hn l hl Y X
  have eqA := pair_eq_coefficients lo hi width m g expansion
  have eqC : moment lo hi width g 0 = c := by
    simp [moment, Spectral.tensor, Spectral.ψ, Spectral.scale, c, quadrature]
  have eqP (z) : ev z a + c = projection lo hi width m g z := by
    rw [projection_eq_evaluate, eqC, ← eqA]
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨eqP, ?_, ?_⟩
  · change ‖pairCoefficients lo hi width m g‖ ≤ _
    rw [eqA]
    have h := envelope m _ (K*H) (mul_nonneg hK hH)
      (physical_values lo hi width g expansion).1
    exact h.trans (by nlinarith)
  · intro q hq
    simp_rw [eqP]
    apply (remainder n hn l hl Y X q hq m).trans
    gcongr
    exact le_max_right ..

/-- A common absolute bound for the log densities on the physical parameter box. -/
theorem gp_logLik_envelope {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p + 3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩))) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ (Y : Parameter n) (X : Parameter p →L[ℝ] Parameter n) z, z ∈ box lo hi →
      |groupLogLik l Y X z.ofLp| ≤ K * (1 + ‖Y‖^2 + ‖X‖^2) := by
  obtain ⟨r,C,hr,hr',hC,series⟩ := gp_physical_expansion hc N p lo hi width model
  obtain ⟨ρ,B,hρ,hB,tail⟩ := gp_pointwise hc N p lo hi width model
  refine ⟨C + B 0, add_pos_of_nonneg_of_pos hC (hB 0), ?_⟩
  intro n hn l hl Y X z hz
  let g := groupLogLik l Y X
  let H := 1 + ‖Y‖^2 + ‖X‖^2
  have constant := (physical_values lo hi width g (series n hn l hl Y X)).1 0
  have rect : SpectralTail.rectangle (p+3) 0 = {0} := by
    ext k
    simp [SpectralTail.mem_rectangle, SpectralTail.topDegree, funext_iff]
  have h0 : projection lo hi width 0 g z = moment lo hi width g 0 := by
    simp [projection, rect, Spectral.tensor, Spectral.ψ, Spectral.scale]
  have rem := tail n hn l hl Y X 0 (by decide) 0 z hz
  change ‖iteratedFDeriv ℝ 0 (fun y ↦ projection lo hi width 0 g y - g y.ofLp) z‖ ≤ _ at rem
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, h0, Nat.cast_zero,
    zero_add, one_pow, pow_zero, mul_one, div_one] at rem
  have hconst : |moment lo hi width g 0| ≤ C*H := by simpa [moment, H] using constant
  change |g z.ofLp| ≤ (C+B 0)*H
  calc _ = |moment lo hi width g 0 - (moment lo hi width g 0 - g z.ofLp)| := by congr 1; ring
       _ ≤ _ := (abs_sub _ _).trans (add_le_add hconst rem)
       _ = _ := by ring

section EmpiricalScore

variable {Ω L : Type*} [MeasurableSpace Ω] [PseudoMetricSpace L] {p : ℕ}

/-- Measurability of the observed group size and of the zero-padded numeric entries. -/
structure ObservedGroup (n : Ω → ℕ) (loc : (w : Ω) → Fin (n w) → L)
    (Y : (w : Ω) → Parameter (n w)) (X : (w : Ω) → Parameter p →L[ℝ] Parameter (n w)) : Prop where
  size : Measurable n
  distances : ∀ i j : ℕ, Measurable (fun w ↦ if h : i < n w ∧ j < n w then
    dist (loc w ⟨i,h.1⟩) (loc w ⟨j,h.2⟩) else 0)
  response : ∀ i : ℕ, Measurable (fun w ↦ if h : i < n w then Y w ⟨i,h⟩ else 0)
  design : ∀ (i : ℕ) (j : Fin p), Measurable (fun w ↦ if h : i < n w then
    X w (EuclideanSpace.single j 1) ⟨i,h⟩ else 0)

/-- A physical coefficient remains measurable when the size of the group is random. -/
theorem group_moment_measurable (n : Ω → ℕ) (loc : (w : Ω) → Fin (n w) → L)
    (Y : (w : Ω) → Parameter (n w)) (X : (w : Ω) → Parameter p →L[ℝ] Parameter (n w))
    (obs : ObservedGroup n loc Y X) (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i)
    (k : Fin (p+3) → ℕ) :
    Measurable (fun w ↦ moment lo hi width (groupLogLik (loc w) (Y w) (X w)) k) := by
  let D := fun (j : ℕ) w (i t : Fin j) ↦ Real.sqrt 3 * (if h : i.val < n w ∧ t.val < n w then
    dist (loc w ⟨i.val,h.1⟩) (loc w ⟨t.val,h.2⟩) else 0)
  let y := fun (j : ℕ) w (i : Fin j) ↦ if h : i.val < n w then Y w ⟨i.val,h⟩ else 0
  let x := fun (j : ℕ) w (i : Fin j) (t : Fin p) ↦ if h : i.val < n w then
    X w (EuclideanSpace.single t 1) ⟨i.val,h⟩ else 0
  let a := fun i ↦ (lo i+hi i)/2
  let b := fun i ↦ (hi i-lo i)/2
  let F := fun (j : ℕ) w ↦ coefficient (fun v ↦ realLogLik (D j w) ⟨p,by omega⟩
    ⟨p+1,by omega⟩ ⟨p+2,by omega⟩ (Fin.castAdd 3) (y j w) (x j w)
    (fun i ↦ a i+b i*(v i : ℝ))) k
  have m (j : ℕ) : Measurable (F j) := coefficient_measurable _ _ _
    (fun i t ↦ measurable_const.mul (obs.distances i.val t.val)) (fun i ↦ obs.response i.val)
    (fun i t ↦ obs.design i.val t) a b _ _ _ _ k
  have mF : Measurable (fun z : ℕ × Ω ↦ F z.1 z.2) := measurable_from_prod_countable_right m
  convert mF.comp (obs.size.prodMk measurable_id) using 1
  funext w
  symm
  change F (n w) w = _
  rw [← show coefficient (fun v ↦ groupLogLik (loc w) (Y w) (X w)
    ((Spectral.boxAffine lo hi width) (fun i ↦ (v i : ℝ)))) k =
    moment lo hi width (groupLogLik (loc w) (Y w) (X w)) k from physical_coefficient ..]
  dsimp [F,D,y,x,groupLogLik]
  simp only [Fin.isLt, and_self, ite_true]
  rfl

end EmpiricalScore

/-- A scalar iid moment inequality at the specified order implies the complete Matérn
outer gradient-process estimate at that order. The scalar inequality is explicit. -/
theorem gp_score_of_scalar_moment {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p + 3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩)))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {q : ENNReal} [hq : Fact (1 ≤ q)] (hfin : q ≠ ⊤) (A : ℝ) (hA : 0 ≤ A)
    (scalarMoment : ∀ {J : ℕ}, 0 < J → ∀ {v : Ω → ℝ}, MemLp v q P →
      lpNorm (SpectralFluctuation.fluctuation (J := J) P v) q (Measure.pi (fun _ : Fin J ↦ P))
        ≤ A * lpNorm v q P)
    (n : Ω → ℕ) (hn : ∀ w, n w ≤ N) (loc : (w : Ω) → Fin (n w) → L)
    (hl : ∀ w i, loc w i ∈ sites) (Y : (w : Ω) → Parameter (n w))
    (X : (w : Ω) → Parameter p →L[ℝ] Parameter (n w)) (obs : ObservedGroup n loc Y X) :
    let H := fun w ↦ 1+‖Y w‖^2+‖X w‖^2
    MemLp H q P → ∃ ρ C : ℝ, 1 < ρ ∧ 0 < C ∧ ∀ m J : ℕ, 0 < J →
      let g := fun w ↦ groupLogLik (loc w) (Y w) (X w)
      let u := fun (θ : box lo hi) w ↦ gradient (fun z ↦ projection lo hi width m (g w) z - g w z.ofLp) θ.val
      let ν := Measure.pi (fun _ : Fin J ↦ P)
      (SpectralProcess.outerMean ν (fun s ↦ (⨆ θ, ‖(Real.sqrt (J:ℝ))⁻¹ • ∑ j,
        (u θ (s j) - ∫ w, u θ w ∂P)‖ₑ)^q.toReal))^(1/q.toReal) ≤ ENNReal.ofReal
          (C * ((m:ℝ)+1)^2 / ρ^m * lpNorm H q P) := by
  intro H hH
  obtain ⟨r,K,hr,hr',hK,expan⟩ := gp_physical_expansion hc N p lo hi width model
  obtain ⟨cl,cv,inter⟩ := box_geometry lo hi width
  obtain ⟨B,hB,bound⟩ := SpectralProcess.physical_score_lp P hfin A hA scalarMoment hr hr' cl cv inter
    (slope lo hi) (offset lo hi) (unitBound lo hi width)
  let g := fun w ↦ groupLogLik (loc w) (Y w) (X w)
  let f := fun w (z : Parameter (p+3)) ↦ g w z.ofLp
  let c := fun k w ↦ moment lo hi width (g w) k
  have series w := polynomial_values lo hi width (g w) (expan _ (hn w) (loc w) (hl w) (Y w) (X w))
  have smooth w (z : Parameter (p+3)) (hz : z ∈ box lo hi) : ContDiffAt ℝ 1 (f w) z := by
    obtain ⟨M,hM,hG,hCov⟩ := model _ (hn w) (loc w) (hl w) z hz
    let := hM
    apply realLogLik_contDiffAt_order 1
    exact correlation_psd M (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two) _ _ (Real.exp_pos _) hCov
  refine ⟨r⁻¹,B*K+1,(one_lt_inv₀ hr).mpr hr',by positivity,?_⟩
  intro m J hJ gm u ν
  have est := bound c f (K • H) (hH.const_smul K) (fun w ↦ mul_nonneg hK (by dsimp [H]; positivity))
    (fun k ↦ (group_moment_measurable n loc Y X obs lo hi width k).aestronglyMeasurable)
    (fun k w ↦ (series w).1 k) (fun w ↦ (series w).2) smooth m J hJ
  simp only [projection_eq_polynomial,u,gm,g,c,f] at est ⊢
  apply est.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [lpNorm_const_smul]
  change B * _ * r^m * (‖K‖ * lpNorm H q P) ≤ _
  rw [Real.norm_of_nonneg hK]
  simp only [div_eq_mul_inv,inv_pow,inv_inv]
  calc _ = (B*K) * ((m:ℝ)+1)^2 * r^m * lpNorm H q P := by ring
       _ ≤ _ := by
         have hp : 0 ≤ lpNorm H q P := ENNReal.toReal_nonneg
         gcongr
         linarith

/-- The second-moment case of the shrinking GP score theorem, for the actual
physical projection, the population-centered gradients and the outer expectation. -/
theorem gp_score_two {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p + 3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩)))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : Ω → ℕ) (hn : ∀ w, n w ≤ N) (loc : (w : Ω) → Fin (n w) → L)
    (hl : ∀ w i, loc w i ∈ sites) (Y : (w : Ω) → Parameter (n w))
    (X : (w : Ω) → Parameter p →L[ℝ] Parameter (n w)) (obs : ObservedGroup n loc Y X) :
    let H := fun w ↦ 1+‖Y w‖^2+‖X w‖^2
    MemLp H 2 P → ∃ ρ C : ℝ, 1 < ρ ∧ 0 < C ∧ ∀ m J : ℕ, 0 < J →
      let g := fun w ↦ groupLogLik (loc w) (Y w) (X w)
      let u := fun (θ : box lo hi) w ↦ gradient (fun z ↦ projection lo hi width m (g w) z - g w z.ofLp) θ.val
      let ν := Measure.pi (fun _ : Fin J ↦ P)
      (SpectralProcess.outerMean ν (fun s ↦ (⨆ θ, ‖(Real.sqrt (J:ℝ))⁻¹ • ∑ j,
        (u θ (s j) - ∫ w, u θ w ∂P)‖ₑ)^2))^(1/2:ℝ) ≤ ENNReal.ofReal
          (C * ((m:ℝ)+1)^2 / ρ^m * lpNorm H 2 P) := by
  have h := gp_score_of_scalar_moment hc N p lo hi width model P (q := 2)
    (by norm_num) 1 zero_le_one (by
      intro J hJ v hv
      simpa using (SpectralFluctuation.coefficient_fluctuation P hJ hv).2.2) n hn loc hl Y X obs
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h

/-- The rounded-degree conclusion for the actual spectral residual. The direct outer
first-moment argument needs only integrability of the quadratic envelope. -/
theorem gp_dictionary_schedule {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p + 3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩)))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : Ω → ℕ) (hn : ∀ w, n w ≤ N) (loc : (w : Ω) → Fin (n w) → L)
    (hl : ∀ w i, loc w i ∈ sites) (Y : (w : Ω) → Parameter (n w))
    (X : (w : Ω) → Parameter p →L[ℝ] Parameter (n w)) :
    let H := fun w ↦ 1+‖Y w‖^2+‖X w‖^2
    Integrable H P → ∃ ρ : ℝ, 1 < ρ ∧ ∀ c : ℝ, 1/(2*Real.log ρ) < c →
      let g := fun w ↦ groupLogLik (loc w) (Y w) (X w)
      let u := fun m (θ : box lo hi) w ↦ gradient (fun z ↦ projection lo hi width m (g w) z - g w z.ofLp) θ.val
      let α := fun m ↦ ⨆ θ, ‖∫ w, u m θ w ∂P‖
      let ζ := fun m J ↦ SpectralProcess.outerMean (Measure.pi fun _ : Fin J ↦ P) fun s ↦
        ⨆ θ, ‖(Real.sqrt (J:ℝ))⁻¹ • ∑ j, (u m θ (s j) - ∫ w, u m θ w ∂P)‖ₑ
      (∀ m J, ζ m J ≠ ⊤) ∧ Tendsto (fun J : ℕ ↦ Real.sqrt (J:ℝ)*α (Rates.degree c J) +
        (ζ (Rates.degree c J) J).toReal) atTop (𝓝 0) := by
  intro H hH
  obtain ⟨ρ,B,hρ,hB,bound⟩ := gp_first_derivative_tail hc N p lo hi width model
  refine ⟨ρ,hρ,?_⟩
  intro c hc' g u α ζ
  have : Nonempty (box lo hi) := ((box_geometry lo hi width).2.2.mono interior_subset).to_subtype
  apply SpectralProcess.score_schedule P u H hH (fun w ↦ by dsimp [H]; positivity) hρ hc' hB.le
  intro m θ w
  let err := fun z : Parameter (p+3) ↦ projection lo hi width m (g w) z - g w z.ofLp
  have pt := (bound _ (hn w) (loc w) (hl w) (Y w) (X w) m).2.2 θ.val θ.property
  simp_rw [← projection_eq_evaluate] at pt
  change ‖gradient err θ.val‖ ≤ _
  rw [gradient, (InnerProductSpace.toDual ℝ (Parameter (p+3))).symm.norm_map]
  exact pt.trans_eq (by dsimp [H]; ring)

/-- Physical inputs to the joint learning and posterior declarations, at one radius.
The fitted learner's auxiliary target is explicitly the pairwise quadrature oracle. -/
theorem gp_posterior_inputs {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p + 3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩))) :
    IsClosed (box lo hi) ∧ Convex ℝ (box lo hi) ∧ (interior (box lo hi)).Nonempty ∧
    (∀ z ∈ box lo hi, ∀ i, |slope lo hi i z + offset lo hi i| ≤ 1) ∧
    ∃ ρ K : ℝ, 1 < ρ ∧ 0 ≤ K ∧ ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ (Y : Parameter n) (X : Parameter p →L[ℝ] Parameter n),
      let g := groupLogLik l Y X
      let a := moment lo hi width g
      (∀ k, |a k| ≤ K*(1+‖Y‖^2+‖X‖^2)*(ρ⁻¹)^(∑ i, k i)) ∧
      (∀ z ∈ box lo hi, Tendsto (fun m ↦ SpectralTail.polynomial m a (slope lo hi) (offset lo hi) z)
        atTop (𝓝 (g z.ofLp))) ∧
      (∀ z ∈ box lo hi, ContDiffAt ℝ 1 (fun y : Parameter (p+3) ↦ g y.ofLp) z) ∧
      ∀ m, pairCoefficients lo hi width m g = SpectralTail.coefficients (p+3) m a := by
  obtain ⟨cl,cv,intr⟩ := box_geometry lo hi width
  obtain ⟨r,K,hr,hr',hK,series⟩ := gp_physical_expansion hc N p lo hi width model
  refine ⟨cl,cv,intr,unitBound lo hi width,r⁻¹,K,(one_lt_inv₀ hr).mpr hr',hK,?_⟩
  intro n hn l hl Y X g a
  have ex := series n hn l hl Y X
  obtain ⟨decay,values⟩ := polynomial_values lo hi width g ex
  refine ⟨by simpa only [inv_inv] using decay,values,?_,fun m ↦ pair_eq_coefficients lo hi width m g ex⟩
  intro z hz
  obtain ⟨P,hP,hG,hCov⟩ := model n hn l hl z hz
  let := hP
  exact realLogLik_contDiffAt_order 1 _ _ _ _ _ _ _ _ (correlation_psd P (fun i y ↦ y i)
    (fun i ↦ (hG i).memLp_two) _ _ (Real.exp_pos _) hCov)

end Camel.MaternScoreTail
