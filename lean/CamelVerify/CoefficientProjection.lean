module

public import CamelVerify.MaternScoreTail

/-! The physical pair oracle under row permutations and perturbations of its input function. -/

@[expose] public section
open MeasureTheory Set

namespace Camel.CoefficientProjection
open MaternScoreTail MaternAnalytic

/-- Reordering all design and response rows leaves the entire likelihood function unchanged. -/
theorem likelihood_perm {n p d : ℕ} (e : Equiv.Perm (Fin n)) (D : Distances n)
    (u s t : Fin d) (b : Fin p → Fin d) (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    realLogLik (fun i j ↦ D (e i) (e j)) u s t b (fun i ↦ Y (e i))
      (fun i ↦ X (e i)) = realLogLik D u s t b Y X := by
  funext z
  let K := Identification.covariance D (z s) (Real.exp (z u)) (Real.exp (z t))
  have hK : Identification.covariance (fun i j ↦ D (e i) (e j)) (z s) (Real.exp (z u))
      (Real.exp (z t)) = Matrix.reindex e.symm e.symm K := by
    ext i j
    simp [K, Identification.covariance, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [realLogLik, hK, Matrix.inv_reindex, Matrix.det_reindex_self]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  congr 4
  let v := fun i ↦ Y i - ∑ j, X i j * z (b j)
  change (∑ i, ∑ j, v (e i) * K⁻¹ (e i) (e j) * v (e j)) = _
  calc _ = ∑ i, ∑ j, v (e i) * K⁻¹ (e i) j * v j := Finset.sum_congr rfl fun i _ ↦
          Equiv.sum_comp e (fun j ↦ v (e i) * K⁻¹ (e i) j * v j)
       _ = _ := Equiv.sum_comp e (fun i ↦ ∑ j, v i * K⁻¹ i j * v j)

variable {d : ℕ} (lo hi : Fin d → ℝ) (width : ∀ i, lo i < hi i)

private theorem pair_entry (m : ℕ) (i) (g : (Fin d → ℝ) → ℝ)
    (hg : MemLp g 2 (quadrature lo hi width)) :
    pairCoefficients lo hi width m g i = moment lo hi width g (Dictionary.index d m i) :=
  Spectral.rectangle_pair_coefficient lo hi width (Dictionary.index_ne_zero d m i) g hg

/-- Bessel contraction for differences of the actual iid-pair coefficient vectors. -/
theorem pair_distance_squared (m : ℕ) (f g : (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (quadrature lo hi width)) (hg : MemLp g 2 (quadrature lo hi width)) :
    ‖pairCoefficients lo hi width m f - pairCoefficients lo hi width m g‖^2 ≤
      ∫ x, (f x - g x)^2 ∂quadrature lo hi width := by
  let e := Spectral.boxAffine lo hi width
  let ν := quadrature lo hi width
  let idx := Dictionary.index d m
  have mp : MeasurePreserving e (Measure.pi (fun _ ↦ Spectral.arcsine)) ν := ⟨e.measurable, rfl⟩
  have coord (i) : pairCoefficients lo hi width m f i - pairCoefficients lo hi width m g i =
      moment lo hi width (fun x ↦ f x - g x) (idx i) := by
    rw [pair_entry lo hi width m i f hf, pair_entry lo hi width m i g hg]
    have hL := (Spectral.tensor_L2 (idx i)).comp_measurePreserving mp.symm
    simp only [moment, mul_sub]
    exact (integral_sub (hL.integrable_mul hf) (hL.integrable_mul hg)).symm
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, coord]
  exact Spectral.rectangle_coefficient_energy lo hi width ⟨idx, Dictionary.index_injective d m⟩
    (fun x ↦ f x - g x) (hf.sub hg)

/-- The affine product-arcsine law is carried by the closed physical rectangle. -/
private theorem box_ae :
    ∀ᵐ x ∂quadrature lo hi width, ∀ i, x i ∈ Icc (lo i) (hi i) := by
  let e := Spectral.boxAffine lo hi width
  have mp := (show MeasurePreserving e _ (quadrature lo hi width) from ⟨e.measurable, rfl⟩).comp
    (ChebyshevReconstruction.cubeLaw_map d)
  rw [← mp.map_eq]
  apply (ae_map_iff mp.measurable.aemeasurable ?_).mpr
  · apply Filter.Eventually.of_forall
    intro x i
    change lo i ≤ (lo i+hi i)/2+(hi i-lo i)/2*(x i : ℝ) ∧
      (lo i+hi i)/2+(hi i-lo i)/2*(x i : ℝ) ≤ hi i
    have a := (x i).property
    have w := width i
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr w.le) (sub_nonneg.mpr a.2),
      mul_nonneg (sub_nonneg.mpr w.le) (sub_nonneg.mpr a.1)]
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i measurableSet_Icc

theorem quadrature_memLp (f : (Fin d → ℝ) → ℝ) (hf : ContinuousOn f (Icc lo hi)) :
    MemLp f 2 (quadrature lo hi width) := by
  let e := Spectral.boxAffine lo hi width
  let emb := fun x : ChebyshevReconstruction.Cube d ↦ fun i ↦ (x i : ℝ)
  have ce : Continuous emb := by dsimp [emb]; fun_prop
  have inj : Function.Injective emb := fun x y h ↦ funext fun i ↦ Subtype.ext (congrFun h i)
  apply e.memLp_map_measure_iff.mpr
  rw [← (ChebyshevReconstruction.cubeLaw_map d).map_eq]
  apply (ce.isClosedEmbedding inj).measurableEmbedding.memLp_map_measure_iff.mpr
  apply Continuous.memLp_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply hf.comp_continuous
  · change Continuous (fun x : ChebyshevReconstruction.Cube d ↦ fun i ↦
      (lo i+hi i)/2 + (hi i-lo i)/2*(x i : ℝ))
    fun_prop
  · intro x
    have bounds (i) : lo i ≤ (lo i+hi i)/2 + (hi i-lo i)/2*(x i : ℝ) ∧
        (lo i+hi i)/2 + (hi i-lo i)/2*(x i : ℝ) ≤ hi i := by
      have h := (x i).property
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr (width i).le) (sub_nonneg.mpr h.1),
        mul_nonneg (sub_nonneg.mpr (width i).le) (sub_nonneg.mpr h.2)]
    exact ⟨fun i ↦ (bounds i).1, fun i ↦ (bounds i).2⟩

theorem pair_distance (m : ℕ) (f g : (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (quadrature lo hi width)) (hg : MemLp g 2 (quadrature lo hi width))
    {A : ℝ} (hA : 0 ≤ A) (diff : ∀ x, (∀ i, x i ∈ Icc (lo i) (hi i)) → |f x - g x| ≤ A) :
    ‖pairCoefficients lo hi width m f - pairCoefficients lo hi width m g‖ ≤ A := by
  have : IsProbabilityMeasure (quadrature lo hi width) :=
    (Measure.isProbabilityMeasure_map_iff (Spectral.boxAffine lo hi width).measurable.aemeasurable).mpr inferInstance
  have h := pair_distance_squared lo hi width m f g hf hg
  have le : ∫ x, (f x - g x)^2 ∂quadrature lo hi width ≤ A^2 := by
    apply le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_const (A^2)) ((box_ae lo hi width).mono fun x hx ↦ ?_)) (by simp)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (diff x hx) 2
  nlinarith [h.trans le, norm_nonneg (pairCoefficients lo hi width m f - pairCoefficients lo hi width m g)]

end Camel.CoefficientProjection
