module

public import CamelVerify.Projection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic

/-! The normalized arcsine tensor dictionary in standardized parameter coordinates. -/

@[expose] public section

open MeasureTheory Real Polynomial.Chebyshev Matrix
open scoped BigOperators ENNReal

namespace Camel.Spectral

noncomputable def arcsine : Measure ℝ := ENNReal.ofReal π⁻¹ • measureT

theorem arcsine_mass : arcsine Set.univ = 1 := by
  have h : measureT.real Set.univ = π := by simpa using integral_eval_T_real_measureT_zero
  have hfin : measureT Set.univ ≠ ⊤ := by
    intro hf
    simp only [measureReal_def, hf, ENNReal.toReal_top] at h
    exact pi_pos.ne h
  have hz : measureT Set.univ = ENNReal.ofReal π := by
    rw [← h, measureReal_def, ENNReal.ofReal_toReal hfin]
  rw [arcsine, smul_apply, smul_eq_mul, hz, ← ENNReal.ofReal_mul (inv_nonneg.mpr pi_pos.le)]
  simp [pi_pos.ne']

instance : IsProbabilityMeasure arcsine := ⟨arcsine_mass⟩

noncomputable def scale (n : ℕ) : ℝ := if n = 0 then 1 else √2
noncomputable def ψ (n : ℕ) (x : ℝ) : ℝ := scale n * (T ℝ n).eval x

theorem orthogonality (n m : ℕ) :
    ∫ x, ψ n x * ψ m x ∂arcsine = if n = m then 1 else 0 := by
  have h (x : ℝ) : ψ n x * ψ m x =
      (scale n * scale m) * ((T ℝ n).eval x * (T ℝ m).eval x) := by unfold ψ; ring
  simp_rw [h]
  rw [arcsine, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr pi_pos.le),
    smul_eq_mul, integral_const_mul]
  by_cases hnm : n = m
  · subst m
    by_cases hn : n = 0
    · subst n
      simpa [scale, pi_pos.ne'] using
        congrArg (fun y : ℝ ↦ π⁻¹ * y) integral_eval_T_real_mul_self_measureT_zero
    · rw [integral_T_real_mul_self_measureT_of_ne_zero hn]
      simp [scale, hn, Real.mul_self_sqrt, field]
  · simp [hnm, integral_eval_T_real_mul_eval_T_real_measureT_of_ne hnm]

noncomputable def tensor {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) := ∏ i, ψ (k i) (x i)

theorem tensor_orthogonality {d : ℕ} (j k : Fin d → ℕ) :
    ∫ x, tensor j x * tensor k x ∂Measure.pi (fun _ ↦ arcsine) =
      if j = k then 1 else 0 := by
  simp only [tensor, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x ↦ ψ (j i) x * ψ (k i) x)]
  simp_rw [orthogonality]
  by_cases h : j = k
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [hi]

theorem tensor_centered {d : ℕ} {k : Fin d → ℕ} (hk : k ≠ 0) :
    ∫ x, tensor k x ∂Measure.pi (fun _ ↦ arcsine) = 0 := by
  have h := tensor_orthogonality k 0
  have hz (x : Fin d → ℝ) : tensor 0 x = 1 := by simp [tensor, ψ, scale]
  simpa only [hz, mul_one, ite_eq_right hk] using h

theorem tensor_L2 {d : ℕ} (k : Fin d → ℕ) :
    MemLp (tensor k) 2 (Measure.pi (fun _ ↦ arcsine)) := by
  have hcont (n : ℕ) : Continuous (ψ n) := by unfold ψ; fun_prop
  have ht : Continuous (tensor k) := by unfold tensor; fun_prop
  rw [memLp_two_iff_integrable_sq ht.aestronglyMeasurable]
  have h (n : ℕ) : Integrable (fun x ↦ ψ n x ^ 2) arcsine := by
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    exact integrable_measureT ((hcont n).pow _).continuousOn
  simpa only [tensor, Finset.prod_pow] using
    (Integrable.fintype_prod (fun i : Fin d ↦ h (k i)))

/-- The iid pair label returns each nonconstant Fourier coefficient, with the paper's factor 1/2. -/
theorem spectral_coefficient {d : ℕ} {k : Fin d → ℕ} (hk : k ≠ 0) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (Measure.pi (fun _ ↦ arcsine))) :
    let ν := Measure.pi (fun _ : Fin d ↦ arcsine)
    (1/2 : ℝ) * (∫ z, (tensor k z.1 - tensor k z.2) * (f z.1 - f z.2) ∂ν.prod ν) =
      ∫ u, tensor k u * f u ∂ν := by
  intro ν
  rw [Camel.Projection.pair_moment (tensor_L2 k) hf, tensor_centered hk]
  ring

/-- Bessel's bound for every finite subset of tensor indices, including rectangular truncations. -/
theorem coefficient_energy {d : ℕ} {ι : Type*} [Fintype ι] (idx : ι ↪ (Fin d → ℕ))
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (Measure.pi (fun _ ↦ arcsine))) :
    let ν := Measure.pi (fun _ : Fin d ↦ arcsine)
    ∑ i, (∫ u, tensor (idx i) u * f u ∂ν)^2 ≤ ∫ u, f u^2 ∂ν := by
  classical
  intro ν
  let X := fun i ↦ tensor (idx i)
  let c := Camel.Projection.moment ν X f
  have hg : Camel.Projection.gram ν X = 1 := by
    ext i j
    simpa [Camel.Projection.gram, X, ν, Matrix.one_apply] using tensor_orthogonality (idx i) (idx j)
  have he := Camel.Projection.risk_expansion (fun i ↦ tensor_L2 (idx i)) hf c
  change Camel.Projection.risk ν X f c = c ⬝ᵥ (Camel.Projection.gram ν X *ᵥ c) -
    2 * (c ⬝ᵥ c) + ∫ u, f u^2 ∂ν at he
  rw [hg, Matrix.one_mulVec] at he
  have hn : 0 ≤ Camel.Projection.risk ν X f c := integral_nonneg fun _ ↦ sq_nonneg _
  change ∑ i, (c i)^2 ≤ _
  simp only [dotProduct, ← sq] at he
  linarith


/-- In each coordinate send -1 to lo and 1 to hi. This extends the box rescaling to
a measurable equivalence of the ambient spaces, including at the boundary. -/
noncomputable def boxAffine {d : ℕ} (lo hi : Fin d → ℝ) (width : ∀ i, lo i < hi i) :
    (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) where
  toFun u i := (lo i + hi i) / 2 + (hi i - lo i) / 2 * u i
  invFun x i := (x i - (lo i + hi i) / 2) / ((hi i - lo i) / 2)
  left_inv u := by
    funext i
    have h := sub_pos.mpr (width i)
    field_simp
    ring
  right_inv x := by
    funext i
    have h := sub_pos.mpr (width i)
    field_simp
    ring
  measurable_toFun := by
    change Measurable (fun u : Fin d → ℝ ↦ fun i ↦ (lo i + hi i) / 2 + (hi i - lo i) / 2 * u i)
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : Fin d → ℝ ↦ fun i ↦ (x i - (lo i + hi i) / 2) / ((hi i - lo i) / 2))
    fun_prop

/-- Transport the actual normalized tensor family to the physical rectangle. -/
theorem rectangle_orthogonality {d : ℕ} (lo hi : Fin d → ℝ) (width : ∀ i, lo i < hi i)
    (j k : Fin d → ℕ) :
    let e := boxAffine lo hi width
    let ν := (Measure.pi fun _ : Fin d ↦ arcsine).map e
    ∫ x, tensor j (e.symm x) * tensor k (e.symm x) ∂ν = if j = k then 1 else 0 := by
  intro e ν
  have mp : MeasurePreserving e (Measure.pi fun _ ↦ arcsine) ν := ⟨e.measurable, rfl⟩
  rw [← mp.integral_comp' (fun x ↦ tensor j (e.symm x) * tensor k (e.symm x))]
  simpa using tensor_orthogonality j k

theorem rectangle_pair_coefficient {d : ℕ} (lo hi : Fin d → ℝ) (width : ∀ i, lo i < hi i)
    {k : Fin d → ℕ} (hk : k ≠ 0) (f : (Fin d → ℝ) → ℝ) :
    let e := boxAffine lo hi width
    let ν := (Measure.pi fun _ : Fin d ↦ arcsine).map e
    MemLp f 2 ν →
      (1/2 : ℝ) * (∫ z, (tensor k (e.symm z.1) - tensor k (e.symm z.2)) *
        (f z.1 - f z.2) ∂ν.prod ν) = ∫ x, tensor k (e.symm x) * f x ∂ν := by
  intro e ν hf
  have mp : MeasurePreserving e (Measure.pi fun _ ↦ arcsine) ν := ⟨e.measurable, rfl⟩
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have he : MemLp (fun x ↦ tensor k (e.symm x)) 2 ν :=
    (tensor_L2 k).comp_measurePreserving mp.symm
  have h0 : ∫ x, tensor k (e.symm x) ∂ν = 0 :=
    (mp.symm.integral_comp' _).trans (tensor_centered hk)
  rw [Camel.Projection.pair_moment he hf, h0]
  ring

theorem rectangle_coefficient_energy {d : ℕ} {ι : Type*} [Fintype ι]
    (lo hi : Fin d → ℝ) (width : ∀ i, lo i < hi i) (idx : ι ↪ (Fin d → ℕ))
    (f : (Fin d → ℝ) → ℝ) :
    let e := boxAffine lo hi width
    let ν := (Measure.pi fun _ : Fin d ↦ arcsine).map e
    MemLp f 2 ν → ∑ k, (∫ x, tensor (idx k) (e.symm x) * f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  intro e ν hf
  have mp : MeasurePreserving e (Measure.pi fun _ ↦ arcsine) ν := ⟨e.measurable, rfl⟩
  have h (k : ι) : (∫ x, tensor (idx k) (e.symm x) * f x ∂ν) =
      ∫ u, tensor (idx k) u * f (e u) ∂Measure.pi (fun _ ↦ arcsine) := by
    rw [← mp.integral_comp' (fun x ↦ tensor (idx k) (e.symm x) * f x)]
    simp
  simp_rw [h]
  rw [← mp.integral_comp' (fun x ↦ f x ^ 2)]
  exact coefficient_energy idx (hf.comp_measurePreserving mp)

end Camel.Spectral
