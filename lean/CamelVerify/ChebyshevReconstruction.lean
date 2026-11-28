module

public import CamelVerify.SpectralTail
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Uniform completeness of the tensor polynomials on the closed standardized cube. -/

@[expose] public section

open Set Real Polynomial.Chebyshev MeasureTheory Submodule
open scoped Topology

namespace Camel.ChebyshevReconstruction

abbrev Interval := Icc (-1 : ℝ) 1
abbrev Cube (d : ℕ) := Fin d → Interval

noncomputable def cosPoint (t : ℝ) : Interval := ⟨cos t, cos_mem_Icc t⟩
private theorem cosPoint_cont : Continuous cosPoint := continuous_cos.subtype_mk _

noncomputable def angleLaw : Measure ℝ := ENNReal.ofReal π⁻¹ • volume.restrict (Ioc 0 π)
noncomputable def intervalLaw : Measure Interval := angleLaw.map cosPoint

private instance : IsProbabilityMeasure angleLaw := ⟨by
  simp [angleLaw, Real.volume_Ioc, ← ENNReal.ofReal_mul (inv_nonneg.mpr pi_pos.le), pi_pos.ne']⟩

instance : IsProbabilityMeasure intervalLaw := (Measure.isProbabilityMeasure_map_iff cosPoint_cont.measurable.aemeasurable).mpr inferInstance

instance : intervalLaw.IsOpenPosMeasure := by
  constructor
  intro U hu hU
  obtain ⟨x,hx⟩ := hU
  obtain ⟨t,ht,htx⟩ := surjOn_cos x.property
  have hc : cosPoint t = x := Subtype.ext htx
  have ho := hu.preimage cosPoint_cont
  have ht' : t ∈ closure (Ioo 0 π) := by rwa [closure_Ioo pi_pos.ne]
  obtain ⟨v,hv,hv'⟩ := (_root_.mem_closure_iff.mp ht') (cosPoint ⁻¹' U) ho (show cosPoint t ∈ U by rwa [hc])
  have hp := (ho.inter isOpen_Ioo).measure_ne_zero volume (show ((cosPoint ⁻¹' U) ∩ Ioo 0 π).Nonempty from ⟨v,hv,hv'⟩)
  rw [intervalLaw, Measure.map_apply cosPoint_cont.measurable hu.measurableSet, angleLaw,
    smul_apply, smul_eq_mul, Measure.restrict_apply (ho.measurableSet)]
  apply mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr pi_pos))
  exact fun he ↦ hp (measure_mono_null (inter_subset_inter_right _ Ioo_subset_Ioc_self) he)

/-- The cosine parametrization has precisely the manuscript's normalized arcsine law. -/
theorem intervalLaw_map : intervalLaw.map ((↑) : Interval → ℝ) = Spectral.arcsine := by
  apply Measure.ext
  intro s hs
  have hr := Polynomial.Chebyshev.integral_measureT_eq_integral_cos (f := s.indicator (1 : ℝ → ℝ))
  have e : (fun θ ↦ s.indicator (1 : ℝ → ℝ) (cos θ)) =
      (cos ⁻¹' s).indicator (1 : ℝ → ℝ) := by ext x; by_cases h : cos x ∈ s <;> simp [h]
  rw [intervalIntegral.integral_of_le pi_pos.le, e, integral_indicator_one (continuous_cos.measurable hs),
    integral_indicator_one hs] at hr
  have lhs : intervalLaw.map ((↑) : Interval → ℝ) = angleLaw.map cos := by
    rw [intervalLaw, Measure.map_map measurable_subtypeVal cosPoint_cont.measurable]; rfl
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [lhs, Measure.map_apply continuous_cos.measurable hs, Spectral.arcsine, angleLaw,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul]
  exact congrArg (_ * ·) hr.symm

private noncomputable def basisFn {d : ℕ} (k : Fin d → ℤ) : C(Cube d, ℝ) :=
  ⟨fun x ↦ ∏ i, (T ℝ (k i)).eval (x i : ℝ), by fun_prop⟩

private noncomputable def coord {d : ℕ} (i : Fin d) : C(Cube d, ℝ) :=
  ⟨fun x ↦ x i, by fun_prop⟩

private theorem coord_mul {d : ℕ} (i : Fin d) (k : Fin d → ℤ) :
    coord i * basisFn k = (1/2 : ℝ) • (basisFn (Function.update k i (k i+1)) +
      basisFn (Function.update k i (k i-1))) := by
  ext x
  simp only [basisFn, coord, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
    ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (T ℝ (Function.update k i (k i+1) j)).eval (x j : ℝ)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (T ℝ (Function.update k i (k i-1) j)).eval (x j : ℝ)) (Finset.mem_univ i)]
  have rest (a : ℤ) : (∏ j ∈ Finset.univ.erase i, (T ℝ (Function.update k i a j)).eval (x j : ℝ)) =
      ∏ j ∈ Finset.univ.erase i, (T ℝ (k j)).eval (x j : ℝ) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [rest, Function.update_self]
  have rel := congrArg (Polynomial.eval (x i : ℝ)) (T_add_one ℝ (k i))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at rel
  rw [rel]
  ring

noncomputable def tensorFn {d : ℕ} (k : Fin d → ℕ) : C(Cube d,ℝ) :=
  ⟨fun x ↦ Spectral.tensor k (fun i ↦ x i), by unfold Spectral.tensor Spectral.ψ; fun_prop⟩

noncomputable abbrev cubeLaw (d : ℕ) := Measure.pi (fun _ : Fin d ↦ intervalLaw)

/-- Coordinatewise inclusion returns the original product quadrature measure. -/
theorem cubeLaw_map (d : ℕ) :
    MeasurePreserving (fun x : Cube d ↦ fun i ↦ (x i : ℝ)) (cubeLaw d)
      (Measure.pi (fun _ ↦ Spectral.arcsine)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [cubeLaw, Measure.pi_map_pi (fun _ ↦ measurable_subtypeVal.aemeasurable)]
  simp_rw [intervalLaw_map]

/-- The span of the actual normalized tensors is uniformly dense, including on the boundary. -/
theorem dense_tensor (d : ℕ) :
    (span ℝ (range (tensorFn (d := d)))).topologicalClosure = ⊤ := by
  classical
  let Ψ := tensorFn (d := d)
  let V := span ℝ (range (basisFn (d := d)))
  let A : Subalgebra ℝ C(Cube d,ℝ) := {
    carrier := {a | ∀ v ∈ V, a*v ∈ V}
    algebraMap_mem' := fun c v hv ↦ by simpa only [Algebra.smul_def] using V.smul_mem c hv
    add_mem' := fun ha hb v hv ↦ by rw [add_mul]; exact V.add_mem (ha v hv) (hb v hv)
    mul_mem' := fun ha hb v hv ↦ by rw [mul_assoc]; exact ha _ (hb v hv) }
  have hc (i : Fin d) : coord i ∈ A := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨k,rfl⟩ := hv; rw [coord_mul]; exact V.smul_mem _ (V.add_mem
        (subset_span (mem_range_self _)) (subset_span (mem_range_self _)))
    | zero => simp
    | add a b ha hb ia ib => rw [mul_add]; exact V.add_mem ia ib
    | smul c a ha ia => rw [mul_smul_comm]; exact V.smul_mem c ia
  have sep : A.SeparatesPoints := by
    intro x y h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨coord i, ⟨coord i, hc i, rfl⟩, fun he ↦ hi (Subtype.ext he)⟩
  have one : (1 : C(Cube d,ℝ)) ∈ V := by
    have he : basisFn (0 : Fin d → ℤ) = 1 := by ext; simp [basisFn]
    rw [← he]; exact subset_span (mem_range_self _)
  have incl : A.toSubmodule ≤ span ℝ (range Ψ) := by
    intro a ha
    have hv : a ∈ V := by simpa using ha 1 one
    refine (show V ≤ span ℝ (range Ψ) from Submodule.span_le.mpr ?_) hv
    rintro _ ⟨k,rfl⟩
    let j := fun i ↦ (k i).natAbs
    let c := ∏ i, Spectral.scale (j i)
    have nz : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      dsimp [Spectral.scale]; split <;> positivity
    have he : Ψ j = c • basisFn k := by
      ext x
      change (∏ i, Spectral.scale (j i) * (T ℝ (j i)).eval (x i : ℝ)) = c * _
      rw [Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl; intro i _
      dsimp [j]
      cases h : k i with
      | ofNat a => simp
      | negSucc a =>
        change (T ℝ ((a+1:ℕ):ℤ)).eval _ = (T ℝ (-((a+1:ℕ):ℤ))).eval _
        rw [T_neg]
    have hmem := (span ℝ (range Ψ)).smul_mem c⁻¹ (subset_span (mem_range_self j))
    rwa [he, smul_smul, inv_mul_cancel₀ nz, one_smul] at hmem
  apply top_unique
  have ht := congrArg Subalgebra.toSubmodule (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A sep)
  change A.topologicalClosure.toSubmodule = ⊤ at ht
  rw [← ht]; exact Submodule.topologicalClosure_mono incl

/-- Bounded linear moment functional on continuous functions on the closed cube. -/
private noncomputable def moment {d : ℕ} (f : C(Cube d,ℝ)) : C(Cube d,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x, f x * g x ∂cubeLaw d
      map_add' := fun a b ↦ by
        simp_rw [ContinuousMap.add_apply, mul_add]
        exact integral_add ((f*a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((f*b).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c g ↦ by simp only [ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_left_comm _ c, integral_const_mul] } ‖f‖
    (fun g ↦ by
      simpa using norm_integral_le_of_norm_le_const (μ := cubeLaw d)
        (ae_of_all _ fun x ↦ (norm_mul_le _ _).trans (mul_le_mul (f.norm_coe_le_norm x)
          (g.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))))

private theorem cube_orth {d : ℕ} (j k : Fin d → ℕ) :
    moment (tensorFn j) (tensorFn k) = if j=k then 1 else 0 := by
  change (∫ x : Cube d, Spectral.tensor j (fun i ↦ (x i : ℝ)) * Spectral.tensor k (fun i ↦ (x i : ℝ)) ∂_) = _
  rw [← Spectral.tensor_orthogonality]
  have e := (cubeLaw_map d).map_eq
  rw [← e, integral_map (cubeLaw_map d).measurable.aemeasurable]
  unfold Spectral.tensor Spectral.ψ; fun_prop

/-- Geometric decay of the actual moments implies uniform reconstruction of the original
continuous function. The coefficient with zero multi-index is included. -/
theorem reconstruct {d : ℕ} (f : C(Cube d,ℝ)) (a : (Fin d → ℕ) → ℝ)
    (coeff : ∀ k, a k = ∫ x, tensorFn k x * f x ∂cubeLaw d)
    {r H : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (decay : ∀ k, |a k| ≤ H*r^(∑ i, k i)) :
    HasSum (fun k ↦ a k • tensorFn k) f := by
  classical
  have bn (k : Fin d → ℕ) : ‖tensorFn k‖ ≤ 2^d := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr; intro x
    change ‖∏ i, Spectral.ψ (k i) (x i)‖ ≤ _
    rw [norm_prod]
    calc _ ≤ ∏ _ : Fin d, (2:ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ by
               simpa [Dictionary.factor, Spectral.ψ] using Dictionary.factor_bound (le_refl (k i))
                 (by decide : 0 ≤ 2) (abs_le.mpr (x i).property))
         _ = _ := by simp
  have hs : Summable (fun k ↦ a k • tensorFn k) :=
    Summable.of_norm_bounded
      (((SpectralTail.summable_tensor_weight hr hr' d).mul_left H).mul_right _) (fun k ↦ by
        rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul (decay k) (bn k) (norm_nonneg _)
          ((abs_nonneg _).trans (decay k)))
  let F := ∑' k, a k • tensorFn k
  have reprF (j : Fin d → ℕ) : moment (tensorFn j) F = a j := by
    rw [show moment (tensorFn j) F = _ from (moment (tensorFn j)).map_tsum hs]
    simp_rw [map_smul, cube_orth, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  let R := f-F
  have van : span ℝ (range tensorFn) ≤ (moment R).ker := by
    apply Submodule.span_le.mpr; rintro _ ⟨k,rfl⟩
    change (∫ x, (f x-F x)*tensorFn k x ∂cubeLaw d) = 0
    simp_rw [mul_comm _ (tensorFn k _), mul_sub]
    rw [integral_sub, ← coeff]
    · exact sub_eq_zero.mpr (reprF k).symm
    · exact ((tensorFn k)*f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact ((tensorFn k)*F).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have all := (span ℝ (range tensorFn)).topologicalClosure_minimal van (moment R).isClosed_ker
  rw [dense_tensor] at all
  have z : ∫ x, R x*R x ∂cubeLaw d = 0 := all (show R ∈ ⊤ from trivial)
  have ai : Integrable (fun x ↦ R x*R x) (cubeLaw d) := (R*R).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ae := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (R x)) ai).mp z
  have eqs := Measure.eq_of_ae_eq (μ := cubeLaw d) ae (R*R).continuous continuous_const
  have eqF : f = F := by
    ext x
    have he : (f x-F x)*(f x-F x) = 0 := congrFun eqs x
    exact sub_eq_zero.mp (mul_self_eq_zero.mp he)
  exact eqF.symm ▸ hs.hasSum

end Camel.ChebyshevReconstruction
