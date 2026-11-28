module

public import CamelVerify.MaternDeployment
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Normalized Gaussian log densities, including active dimension zero. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal MatrixOrder

namespace Camel.GaussianDensity

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem map_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) (f : A → B) (g : B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (ν.withDensity (g ∘ f)).map f = (ν.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]
  rfl

private theorem gaussian_product (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      volume.withDensity (fun x : ι → ℝ ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi,
    Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod_dep (fun i ↦ (integrable_gaussianPDFReal 0 1).restrict))
    (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod]
  simp_rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1 : NNReal) ≠ 0)]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (gaussianPDFReal_nonneg _ _))

private theorem std_density (ι : Type*) [Fintype ι] [DecidableEq ι] : stdGaussian (EuclideanSpace ℝ ι) =
    volume.withDensity (fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  rw [← map_pi_eq_stdGaussian, gaussian_product]
  let f := @WithLp.toLp 2 (ι → ℝ)
  let g := fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))
  change ((volume : Measure (ι → ℝ)).withDensity (g ∘ f)).map f = _
  rw [map_density _ _ _ (PiLp.volume_preserving_toLp _).measurable (by dsimp [g]; fun_prop),
    (PiLp.volume_preserving_toLp _).map_eq]

private theorem std_value {ι : Type*} [Fintype ι] [DecidableEq ι] (x : EuclideanSpace ℝ ι) :
    (∏ i, gaussianPDFReal 0 1 (x i)) = exp (-(‖x‖^2 + Fintype.card ι * log (2*π))/2) := by
  have one (t : ℝ) : gaussianPDFReal 0 1 t = exp (-(t^2 + log (2*π))/2) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [show -(t^2+log (2*π))/2 = -(log (√(2*π))) + (-t^2/2) by
      rw [Real.log_sqrt (by positivity)]; ring, exp_add, exp_neg, exp_log (by positivity)]
  simp_rw [one]
  rw [← Real.exp_sum]; congr 1
  simp only [EuclideanSpace.real_norm_sq_eq, neg_add_rev, add_div, Finset.sum_add_distrib,
    ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

noncomputable def indexedLogDensity {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : EuclideanSpace ℝ ι) (K : Matrix (ι) (ι) ℝ) (y : EuclideanSpace ℝ ι) :=
  let v := (y-μ).ofLp
  Neg.neg (v ⬝ᵥ (K⁻¹ *ᵥ v) + log K.det + (Fintype.card ι:ℝ)*log (2*π))/2

/-- Density with respect to Euclidean volume, for any positive definite covariance. -/
theorem indexed_density {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : EuclideanSpace ℝ ι) {K : Matrix (ι) (ι) ℝ} (hK : K.PosDef) :
    multivariateGaussian μ K = volume.withDensity
      (fun y ↦ ENNReal.ofReal (exp (indexedLogDensity μ K y))) := by
  classical
  let B := CFC.sqrt K
  have sqB : B*B = K := CFC.sqrt_mul_sqrt_self _ hK.posSemidef.nonneg
  have ps : B.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have sym : Bᵀ = B := by
    ext i j
    exact ps.isHermitian.apply i j
  have hd : B.det*B.det = K.det := by rw [← det_mul, sqB]
  have pos : 0 < B.det := lt_of_le_of_ne ps.det_nonneg (by
    intro h; rw [← h, zero_mul] at hd; linarith [hK.det_pos])
  have unit := isUnit_iff_ne_zero.mpr pos.ne'
  have whiten : B * K⁻¹ * B = 1 := by
    rw [← sqB, Matrix.mul_inv_rev, ← mul_assoc, Matrix.mul_nonsing_inv _ unit, one_mul,
      Matrix.nonsing_inv_mul _ unit]
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) B
  let f := fun x : EuclideanSpace ℝ ι ↦ μ + L x
  let g := fun y ↦ ENNReal.ofReal (exp (indexedLogDensity μ K y))
  have mf : Measurable f := by dsimp [f]; fun_prop
  have mg : Measurable g := by dsimp [g, indexedLogDensity, dotProduct, mulVec]; fun_prop
  have quad (x : EuclideanSpace ℝ ι) : (L x).ofLp ⬝ᵥ (K⁻¹ *ᵥ (L x).ofLp) = ‖x‖^2 := by
    change (B *ᵥ x.ofLp) ⬝ᵥ (K⁻¹ *ᵥ (B *ᵥ x.ofLp)) = _
    calc (B *ᵥ x.ofLp) ⬝ᵥ (K⁻¹ *ᵥ (B *ᵥ x.ofLp)) =
            (x.ofLp ᵥ* B) ⬝ᵥ (K⁻¹ *ᵥ (B *ᵥ x.ofLp)) := by
              congr 1; rw [← vecMul_transpose, sym]
         _ = x.ofLp ⬝ᵥ x.ofLp := by
           rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, whiten, one_mulVec]
         _ = _ := by rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have term (x) : ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) =
      ENNReal.ofReal B.det * g (f x) := by
    rw [std_value, ← ENNReal.ofReal_mul pos.le]
    congr 1
    dsimp only [g,f,indexedLogDensity]
    rw [add_sub_cancel_left, quad, ← hd, log_mul pos.ne' pos.ne']
    nth_rw 1 [← exp_log pos]
    rw [← exp_add]; congr 1; ring
  have detL : L.toLinearMap.det = B.det := LinearMap.det_toLpLin 2 B
  have volume_f : (volume : Measure (EuclideanSpace ℝ ι)).map f = ENNReal.ofReal |B.det⁻¹| • volume := by
    change Measure.map ((μ + ·) ∘ L) volume = _
    rw [← Measure.map_map (by fun_prop) L.measurable,
      show Measure.map L volume = ENNReal.ofReal |B.det⁻¹| • volume by
        change Measure.map L.toLinearMap volume = _
        simpa only [detL] using Measure.map_linearMap_addHaar_eq_smul_addHaar
          (volume : Measure (EuclideanSpace ℝ ι)) (detL.trans_ne pos.ne'),
      Measure.map_smul, (measurePreserving_add_left volume μ).map_eq]
    fun_prop
  change (stdGaussian (EuclideanSpace ℝ ι)).map f = _
  rw [std_density]
  simp_rw [term]
  change (volume.withDensity (ENNReal.ofReal B.det • (g ∘ f))).map f = _
  rw [withDensity_smul _ (mg.comp mf), Measure.map_smul, map_density _ _ _ mf mg, volume_f,
    withDensity_smul_measure, smul_smul, ← ENNReal.ofReal_mul pos.le,
    abs_of_pos (inv_pos.mpr pos), mul_inv_cancel₀ pos.ne', ENNReal.ofReal_one, one_smul]
  exact mf.aemeasurable

noncomputable def logDensity {n : ℕ} (μ : E n) (K : Matrix (Fin n) (Fin n) ℝ) (y : E n) :=
  let v := (y-μ).ofLp
  Neg.neg (v ⬝ᵥ (K⁻¹ *ᵥ v) + log K.det + (n:ℝ)*log (2*π))/2

/-- The active-dimensional Gaussian density on the numbered coordinates of a group. -/
theorem gaussian_density {n : ℕ} (μ : E n) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    multivariateGaussian μ K = volume.withDensity
      (fun y ↦ ENNReal.ofReal (exp (logDensity μ K y))) := by
  simpa only [indexedLogDensity, logDensity, Fintype.card_fin] using indexed_density μ hK

/-- The affine mean and the manuscript's indexed double sum in the same coordinates. -/
theorem group_log_density {L : Type*} [PseudoMetricSpace L] {n p : ℕ} (loc : Fin n → L)
    (X : E p →L[ℝ] E n) (z : E (p+3)) (y : E n) :
    let β : E p := WithLp.toLp 2 (fun j ↦ z (Fin.castAdd 3 j))
    let K := Identification.covariance (fun i j ↦ sqrt 3 * dist (loc i) (loc j))
      (z ⟨p+1, by omega⟩) (exp (z ⟨p, by omega⟩)) (exp (z ⟨p+2, by omega⟩))
    logDensity (X β) K y = MaternScoreTail.groupLogLik loc y X z.ofLp := by
  intro β K
  have basis : β = ∑ j, β j • EuclideanSpace.single j (1:ℝ) := by
    ext i
    simp [Pi.single_apply, mul_ite]
  have mean (i) : (X β) i = ∑ j, X (EuclideanSpace.single j 1) i * z (Fin.castAdd 3 j) := by
    conv_lhs => rw [basis, map_sum]
    simp [mul_comm, β]
  let v := (y - X β).ofLp
  have quad : v ⬝ᵥ (K⁻¹ *ᵥ v) = ∑ i, ∑ j, v i * K⁻¹ i j * v j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  change -(v ⬝ᵥ (K⁻¹ *ᵥ v) + _ + _) / 2 = _
  rw [quad]
  simp only [v, PiLp.sub_apply, mean]
  rfl

/-- Mapping the active group into the fixed observation space transports its density
relative to the padded Lebesgue measure on that stratum. -/
theorem padded_density {L : Type*} [PseudoMetricSpace L] {n N p : ℕ} (hn : n ≤ N)
    (loc : Fin n → L) (X : E p →L[ℝ] E n) (z : E (p+3))
    (latent : Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (sqrt 3 * dist (loc i) (loc j) *
      exp (-z ⟨p+1, by omega⟩)))) :
    let β : E p := WithLp.toLp 2 (fun j ↦ z (Fin.castAdd 3 j))
    let K := Identification.covariance (fun i j ↦ sqrt 3 * dist (loc i) (loc j))
      (z ⟨p+1, by omega⟩) (exp (z ⟨p, by omega⟩)) (exp (z ⟨p+2, by omega⟩))
    let pad := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hn)
    (multivariateGaussian (X β) K).map pad = ((volume : Measure (E n)).map pad).withDensity
      (fun y ↦ ENNReal.ofReal (exp (MaternScoreTail.groupLogLik loc (MaternDeployment.active hn y) X z.ofLp))) := by
  intro β K pad
  let R : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ Matern.corr (sqrt 3 * dist (loc i) (loc j) * exp (-z ⟨p+1, by omega⟩))
  have kform : K = exp (z ⟨p, by omega⟩) •
      R +
      exp (z ⟨p+2, by omega⟩) • 1 := by
    ext i j
    change _ + (if i = j then _ else _) = _ * R i j + _ * (1 : Matrix (Fin n) (Fin n) ℝ) i j
    by_cases h : i = j <;> simp [Matrix.one_apply, R, h]
  have pos : K.PosDef := by
    rw [kform]
    exact Matrix.PosDef.posSemidef_add (latent.smul (exp_nonneg _))
      (Matrix.PosDef.one.smul (exp_pos _))
  rw [gaussian_density _ pos]
  let density := fun y : E N ↦ ENNReal.ofReal (exp (logDensity (X β) K (MaternDeployment.active hn y)))
  have meas : Measurable density := by
    dsimp [density, logDensity, MaternDeployment.active, dotProduct, mulVec]; fun_prop
  have back (x : E n) : MaternDeployment.active hn (pad x) = x := by
    ext i
    exact (Fin.castLEEmb hn).injective.extend_apply _ _ i
  simp_rw [← group_log_density]
  change (volume.withDensity _).map pad = (volume.map pad).withDensity density
  rw [← map_density _ _ _ pad.continuous.measurable meas]
  congr 2
  funext x
  simp [density, back]

end Camel.GaussianDensity
