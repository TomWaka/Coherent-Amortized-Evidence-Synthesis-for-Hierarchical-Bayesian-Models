module

public import CamelVerify.ChebyshevContour
public import CamelVerify.ChebyshevReconstruction

/-! Tensor moments from single-coordinate contour bounds on real slices. -/

@[expose] public section

open Set MeasureTheory Real Camel.ChebyshevReconstruction
open scoped Topology

namespace Camel.ChebyshevTensor

noncomputable def clamp (x : ℝ) : Interval := projIcc (-1) 1 (by norm_num) x

private theorem scale_le (k : ℕ) : |Spectral.scale k| ≤ 2 := by
  by_cases h : k=0 <;> simp [Spectral.scale,h,abs_of_nonneg (sqrt_nonneg _)]

/-- Fubini puts any chosen coordinate innermost. All other polynomial factors
are bounded on the support of the normalized product quadrature measure. -/
theorem from_slices {d : ℕ} (f : C(Cube (d+1),ℝ)) (M h : ℝ) (_hM : 0 ≤ M)
    (slice : ∀ (i : Fin (d+1)) (tail : Cube d) (k : ℕ),
      |∫ x : Interval, Spectral.ψ k x * f (i.insertNth x tail) ∂intervalLaw| ≤
        2*M*Real.exp (-h)^k) (i : Fin (d+1)) (k : Fin (d+1) → ℕ) :
    |∫ x, tensorFn k x * f x ∂cubeLaw (d+1)| ≤ 2^(d+1)*M*Real.exp (-h)^(k i) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) ↦ Interval) i).symm
  let g := fun x : Cube (d+1) ↦ tensorFn k x*f x
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) ↦ intervalLaw) i).symm
  have ig : Integrable g (cubeLaw (d+1)) := ((tensorFn k)*f).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have ie := (mp.integrable_comp_emb e.measurableEmbedding).mpr ig
  change |∫ x, g x ∂_| ≤ _
  rw [← mp.integral_comp' g, integral_prod_symm (fun z ↦ g (e z)) ie]
  let P := fun y : Cube d ↦ ∏ j, Spectral.ψ (k (i.succAbove j)) (y j)
  have split (y : Cube d) (x : Interval) :
      g (e (x,y)) = P y * (Spectral.ψ (k i) x * f (i.insertNth x y)) := by
    change (∏ j, Spectral.ψ (k j) ((i.insertNth (α := fun _ ↦ Interval) x y j : Interval) : ℝ)) * _ = _
    rw [i.prod_univ_succAbove _]
    simp [P, e, mul_left_comm, mul_assoc, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have pb (y : Cube d) : |P y| ≤ 2^d := by
    dsimp only [P]; rw [Finset.abs_prod]
    calc _ ≤ ∏ _ : Fin d, (2:ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ by
               simpa [Dictionary.factor, Spectral.ψ] using Dictionary.factor_bound
                 (le_refl (k (i.succAbove j))) (by decide : 0 ≤ 2) (abs_le.mpr (y j).property))
         _ = _ := by simp
  change ‖∫ y, ∫ x, g (e (x,y)) ∂intervalLaw ∂cubeLaw d‖ ≤ _
  simp_rw [split,integral_const_mul]
  have bd (y : Cube d) := mul_le_mul (pb y) (slice i y (k i)) (abs_nonneg _) (by positivity)
  have hi := norm_integral_le_of_norm_le_const (μ := cubeLaw d)
    (f := fun y ↦ P y * ∫ x : Interval, Spectral.ψ (k i) x * f (i.insertNth x y) ∂intervalLaw)
    (C := 2^d*(2*M*Real.exp (-h)^(k i)))
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs,abs_mul] using bd y)
  simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hi

/-- A single uniform contour height on all real slices yields one geometric base
strictly below one for the full multi-index. The exponent loss is explicit. -/
theorem decay {d : ℕ} (f : C(Cube (d+1),ℝ)) (M h : ℝ) (hM : 0 ≤ M) (hh : 0 < h)
    (analytic : ∀ (i : Fin (d+1)) (y : Cube d), ∃ F : ℂ → ℂ,
      (∀ v : ℝ, F (Complex.cos v) = (f (i.insertNth (cosPoint v) y) : ℂ)) ∧
      (∀ v ∈ uIcc (-π) π, ∀ t ∈ uIcc 0 h, DifferentiableAt ℂ F (Complex.cos (v+t*Complex.I))) ∧
      (∀ v ∈ uIcc (-π) π, ‖F (Complex.cos (v+h*Complex.I))‖ ≤ M)) :
    let r := Real.exp (-h/(d+1))
    0 < r ∧ r < 1 ∧ ∀ k : Fin (d+1) → ℕ,
      |∫ x, tensorFn k x*f x ∂cubeLaw (d+1)| ≤ 2^(d+1)*M*r^(∑ j, k j) := by
  intro r
  have hd : 0 < (d:ℝ)+1 := by positivity
  refine ⟨exp_pos _,exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hh) hd),fun k ↦ ?_⟩
  have sl (i : Fin (d+1)) (y : Cube d) (m : ℕ) :
      |∫ x : Interval, Spectral.ψ m x*f (i.insertNth x y) ∂intervalLaw| ≤ 2*M*Real.exp (-h)^m := by
    let g := fun x : ℝ ↦ f (i.insertNth (clamp x) y)
    have cg : Continuous g := f.continuous.comp ((continuous_projIcc (a := -1) (b := 1)
      (h := by norm_num)).finInsertNth i continuous_const)
    obtain ⟨F,hF,hD,hB⟩ := analytic i y
    have orig : ∀ v, F (Complex.cos (v:ℝ)) = (g (cos v) : ℂ) := by
      intro v
      have eqp : clamp (cos v) = cosPoint v := projIcc_of_mem _ (cos_mem_Icc _)
      simpa only [g,eqp] using hF v
    have est := ChebyshevContour.coefficient_decay g cg.continuousOn F h M m orig hD hB
    rw [← intervalLaw_map, integral_map measurable_subtypeVal.aemeasurable
      (show AEStronglyMeasurable (fun x ↦ Spectral.ψ m x*g x) _ from
        ((show Continuous (Spectral.ψ m) by unfold Spectral.ψ; fun_prop).mul cg).aestronglyMeasurable)] at est
    simpa [g,clamp,projIcc_of_mem] using est.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (scale_le m) hM) (by positivity))
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ k Finset.univ_nonempty
  have sumle : ∑ j, k j ≤ (d+1)*k i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j hj ↦ hi j hj)
  apply (from_slices f M h hM sl i k).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp [r]
  rw [← exp_natCast_mul, ← exp_natCast_mul, exp_le_exp]
  push_cast at *
  have H : (∑ j, (k j : ℝ)) ≤ ((d:ℝ)+1)*k i := by exact_mod_cast sumle
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right H hh.le]

end Camel.ChebyshevTensor
