module

public import CamelVerify.Identification
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Fourth moments of bounded-size Gaussian groups under the random design law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Camel.MaternEnvelope

/-- The same absolute moment bound applies to all the scalar Gaussian marginals,
including the point mass used for a padded response. -/
theorem gaussian_moment_bound (k : ℕ) (U S : ℝ) :
    ∃ C : ℝ, ∀ (m : ℝ) (v : ℝ≥0), |m| ≤ U → √(v : ℝ) ≤ S →
      ∫ y, |y|^k ∂gaussianReal m v ≤ C := by
  let γ := gaussianReal 0 1
  let g := fun x : ℝ ↦ U + S * ‖x‖
  have h4 : MemLp (id : ℝ → ℝ) k γ := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)
  have hg : MemLp g k γ := (memLp_const U).add (h4.norm.const_mul S)
  refine ⟨∫ x, ‖g x‖^k ∂γ, fun m v hm hv ↦ ?_⟩
  let s := √(v : ℝ)
  have hs : 0 ≤ s := sqrt_nonneg _
  have law : γ.map (fun x ↦ s*x+m) = gaussianReal m v := by
    rw [show (fun x : ℝ ↦ s*x+m) = (· + m) ∘ (s * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop)]
    simp [γ, gaussianReal_map_const_mul, gaussianReal_map_add_const, s, Real.sq_sqrt]
  rw [← law, integral_map (by fun_prop) (by fun_prop)]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
    (hg.integrable_norm_pow')
  apply ae_of_all
  intro x
  apply pow_le_pow_left₀ (abs_nonneg _)
  calc |s*x+m| ≤ |s*x| + |m| := abs_add_le .. 
       _ ≤ g x := by rw [abs_mul, abs_of_nonneg hs]; dsimp [g]
                     linarith [mul_le_mul_of_nonneg_right hv (abs_nonneg x)]
       _ ≤ _ := le_abs_self _

theorem fourth_bound (U S : ℝ) :
    ∃ C : ℝ, ∀ (m : ℝ) (v : ℝ≥0), |m| ≤ U → √(v : ℝ) ≤ S →
      ∫ y, |y|^4 ∂gaussianReal m v ≤ C := gaussian_moment_bound 4 U S

/-- On the actual design/response composition product, bounded coordinate means and
standard deviations give the stated envelope in L². The coordinates may be dependent. -/
theorem envelope_memLp {G : Type*} [MeasurableSpace G] {n : ℕ}
    (Q : Measure G) [IsProbabilityMeasure Q]
    (κ : Kernel G (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel κ]
    (m : G → Fin n → ℝ) (v : G → Fin n → ℝ≥0)
    (law : ∀ g i, (κ g).map (fun y ↦ y i) = gaussianReal (m g i) (v g i))
    (U S : ℝ) (hm : ∀ g i, |m g i| ≤ U) (hv : ∀ g i, √(v g i : ℝ) ≤ S)
    (X : G → ℝ) (mX : Measurable X) (B : ℝ) (bX : ∀ g, |X g| ≤ B) :
    MemLp (fun w : G × EuclideanSpace ℝ (Fin n) ↦ 1 + ‖w.2‖^2 + (X w.1)^2) 2 (Q ⊗ₘ κ) := by
  obtain ⟨C, bound⟩ := fourth_bound U S
  have coord (i : Fin n) : MemLp (fun w : G × EuclideanSpace ℝ (Fin n) ↦ (w.2 i)^2)
      2 (Q ⊗ₘ κ) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    let f := fun w : G × EuclideanSpace ℝ (Fin n) ↦ ((w.2 i)^2)^2
    have mf : StronglyMeasurable f := by dsimp [f]; fun_prop
    apply (Measure.integrable_compProd_iff mf.aestronglyMeasurable).2
    have mp g : MeasurePreserving (fun y ↦ y i) (κ g) (gaussianReal (m g i) (v g i)) :=
      ⟨by fun_prop, law g i⟩
    have eqn (x : ℝ) : (x^2)^2 = |x|^4 := by rw [show (4 : ℕ) = 2*2 by decide, pow_mul, sq_abs]
    constructor
    · apply ae_of_all
      intro g
      have h := (memLp_id_gaussianReal (μ := m g i) (v := v g i) (4 : ℝ≥0)).integrable_norm_pow
        (p := 4) (by decide)
      simpa [f, Function.comp_def, eqn, Real.norm_eq_abs] using (mp g).integrable_comp_of_integrable h
    · apply Integrable.of_bound (mf.norm.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable C
      apply ae_of_all
      intro g
      have rewriteNorm (y : EuclideanSpace ℝ (Fin n)) : ‖f (g,y)‖ = |y i|^4 := by
        simp [f, Real.norm_eq_abs, eqn]
      simp_rw [rewriteNorm]
      rw [← integral_map (mp g).measurable.aemeasurable (f := fun x : ℝ ↦ |x|^4) (by fun_prop),
        (mp g).map_eq,
        Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
      exact bound _ _ (hm g i) (hv g i)
  have x2 : MemLp (fun w : G × EuclideanSpace ℝ (Fin n) ↦ (X w.1)^2) 2 (Q ⊗ₘ κ) := by
    exact MemLp.of_bound ((mX.comp measurable_fst).pow_const 2).aestronglyMeasurable (B^2)
      (ae_of_all _ fun w ↦ by
        simpa [Real.norm_eq_abs] using (pow_le_pow_left₀ (abs_nonneg _) (bX w.1) 2))
  have total := ((memLp_const (μ := Q ⊗ₘ κ) (p := 2) (1 : ℝ)).add
    (memLp_finsetSum Finset.univ fun i _ ↦ coord i)).add x2
  simpa [EuclideanSpace.real_norm_sq_eq, Pi.add_def, Finset.sum_apply] using total

/-- The conditional model in padded coordinates. Active entries have the Matérn
diagonal variance at the truth. Inactive entries have the point mass at zero.
Padding the design with zero rows preserves its operator norm. -/
theorem matern_envelope_memLp {G : Type*} [MeasurableSpace G] {p n : ℕ}
    (Q : Measure G) [IsProbabilityMeasure Q]
    (κ : Kernel G (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel κ]
    (X : G → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (mX : Measurable (fun g ↦ ‖X g‖)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) (u t : ℝ) (size : G → ℕ)
    (model : ∀ g (i : Fin n), (κ g).map (fun y ↦ y i) =
      if i.val < size g then gaussianReal ((X g β) i) (exp u + exp t).toNNReal
      else Measure.dirac 0) :
    MemLp (fun w : G × EuclideanSpace ℝ (Fin n) ↦ 1 + ‖w.2‖^2 + ‖X w.1‖^2)
      2 (Q ⊗ₘ κ) := by
  let m := fun g (i : Fin n) ↦ if i.val < size g then (X g β) i else 0
  let v := fun g (i : Fin n) ↦ if i.val < size g then (exp u + exp t).toNNReal else 0
  apply envelope_memLp Q κ m v _ (max 0 (B*‖β‖)) (√(exp u + exp t)) _ _
    (fun g ↦ ‖X g‖) mX B (fun g ↦ by simpa using bX g)
  · intro g i
    rw [model]
    by_cases h : i.val < size g <;> simp [m, v, h]
  · intro g i
    dsimp [m]; split
    · apply le_trans _ (le_max_right ..)
      exact (PiLp.norm_apply_le (X g β) i).trans (((X g).le_opNorm β).trans
        (mul_le_mul_of_nonneg_right (bX g) (norm_nonneg β)))
    · simp
  · intro g i
    dsimp [v]; split <;> simp [Real.toNNReal_of_nonneg (by positivity : 0 ≤ exp u + exp t)]

/-- The active marginal follows from the actual multivariate Gaussian covariance. -/
theorem coordinate_law {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (D : Fin n → Fin n → ℝ)
    (s u t : ℝ) (diag : ∀ i, D i i = 0)
    (cov : (Identification.covariance D s (exp u) (exp t)).PosSemidef) (i : Fin n) :
    (multivariateGaussian μ (Identification.covariance D s (exp u) (exp t))).map (fun y ↦ y i) =
      gaussianReal (μ i) (exp u + exp t).toNNReal := by
  simpa [Identification.covariance, diag, Matern.corr] using
    (measurePreserving_eval_multivariateGaussian (μ := μ) (i := i) cov).map_eq

/-- Scalar laws of a padded variable-size Matérn response at a fixed design. -/
theorem padded_coordinate_law {G : Type*} [MeasurableSpace G] {p N : ℕ}
    (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (κ : Kernel G (EuclideanSpace ℝ (Fin N))) [IsMarkovKernel κ]
    (X : (g : G) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin (n g)))
    (β : EuclideanSpace ℝ (Fin p)) (s u t : ℝ)
    (D : (g : G) → Fin (n g) → Fin (n g) → ℝ) (diag : ∀ g i, D g i i = 0)
    (latent : ∀ g, Matrix.PosSemidef (n := Fin (n g)) (fun i j ↦ Matern.corr (D g i j*exp (-s))))
    (law : ∀ g, κ g = (multivariateGaussian (X g β) (Identification.covariance (D g) s (exp u) (exp t))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g)))) :
    let pad := fun g ↦ LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))
    ∀ g (i : Fin N), (κ g).map (fun y ↦ y i) =
      if i.val < n g then gaussianReal (pad g (X g β) i) (exp u+exp t).toNNReal else Measure.dirac 0 := by
    intro pad g i
    let e (g : G) := Fin.castLEEmb (hn g)
    let R : Matrix (Fin (n g)) (Fin (n g)) ℝ := fun i j ↦ Matern.corr (D g i j * exp (-s))
    have kform : Identification.covariance (D g) s (exp u) (exp t) = exp u • R + exp t • 1 := by
      ext i j
      change exp u*R i j + (if i=j then exp t else 0) =
        exp u*R i j + exp t*((1 : Matrix (Fin (n g)) (Fin (n g)) ℝ) i j)
      by_cases h : i=j <;> simp [Matrix.one_apply,h]
    have ps : (Identification.covariance (D g) s (exp u) (exp t)).PosSemidef := by
      rw [kform]; exact ((latent g).smul (exp_nonneg _)).add (Matrix.PosSemidef.one.smul (exp_nonneg _))
    rw [law,Measure.map_map (by fun_prop) (pad g).continuous.measurable]
    by_cases h : i.val < n g
    · simp only [h, ↓reduceIte]
      let j : Fin (n g) := ⟨i.val,h⟩
      have ej : e g j = i := Fin.ext rfl
      have atj (v : EuclideanSpace ℝ (Fin (n g))) : pad g v i = v j := by
        rw [← ej]; exact (e g).injective.extend_apply _ _ j
      change Measure.map (fun y ↦ pad g y i) _ = gaussianReal (pad g (X g β) i) _
      simp_rw [atj]
      exact coordinate_law (X g β) (D g) s u t (diag g) ps j
    · simp only [h, ↓reduceIte]
      have ni : i ∉ Set.range (e g) := by
        rintro ⟨j,hj⟩
        exact h ((congrArg Fin.val hj) ▸ j.isLt)
      have zero : (fun y : EuclideanSpace ℝ (Fin (n g)) ↦ pad g y i) = fun _ ↦ 0 :=
        funext (LinearIsometry.piLpExtendByZero_apply_eq_zero ni)
      change Measure.map (fun y ↦ pad g y i) _ = _
      rw [zero]; simp

/-- Zero padding of the conditional Gaussian law with variable response dimension.
The operator norm and the Euclidean response norm are preserved by this encoding. -/
theorem group_envelope {G : Type*} [MeasurableSpace G] {p N : ℕ}
    (Q : Measure G) [IsProbabilityMeasure Q] (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (κ : Kernel G (EuclideanSpace ℝ (Fin N))) [IsMarkovKernel κ]
    (X : (g : G) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin (n g)))
    (mX : Measurable (fun g ↦ ‖X g‖)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) (s u t : ℝ)
    (D : (g : G) → Fin (n g) → Fin (n g) → ℝ) (diag : ∀ g i, D g i i = 0)
    (latent : ∀ g, Matrix.PosSemidef (n := Fin (n g)) (fun i j ↦ Matern.corr (D g i j*exp (-s))))
    (law : ∀ g, κ g = (multivariateGaussian (X g β) (Identification.covariance (D g) s (exp u) (exp t))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g)))) :
    MemLp (fun q : G × EuclideanSpace ℝ (Fin N) ↦ 1 + ‖q.2‖^2 + ‖X q.1‖^2) 2 (Q ⊗ₘ κ) := by
  let e (g : G) := Fin.castLEEmb (hn g)
  let pad (g : G) := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (e g)
  let X' (g : G) := (pad g).toContinuousLinearMap.comp (X g)
  have normX (g) : ‖X' g‖ = ‖X g‖ := (pad g).norm_toContinuousLinearMap_comp
  have eqn (g) (i : Fin N) : (κ g).map (fun y ↦ y i) =
      if i.val < n g then gaussianReal ((X' g β) i) (exp u+exp t).toNNReal else Measure.dirac 0 := by
    exact padded_coordinate_law n hn κ X β s u t D diag latent law g i
  simpa only [normX] using matern_envelope_memLp Q κ X' (by simpa only [normX] using mX)
    B (by simpa only [normX] using bX) β u t n eqn

end Camel.MaternEnvelope
