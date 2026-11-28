module

public import CamelVerify.Spectral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle

/-! Shifting the cosine Fourier integral for a normalized Chebyshev coefficient. -/

@[expose] public section

open MeasureTheory Complex Real Set intervalIntegral
open scoped Topology

namespace Camel.ChebyshevContour

noncomputable def mode (k : ℤ) (z : ℂ) := Complex.exp ((k : ℂ)*z*I)

/-- Horizontal integrals agree because the two vertical edges of a period cancel. -/
theorem shift (g : ℂ → ℂ) (h : ℝ) (per : ∀ z, g (z+2*Real.pi) = g z)
    (diff : ∀ x ∈ uIcc (-Real.pi) Real.pi, ∀ y ∈ uIcc 0 h,
      DifferentiableAt ℂ g ((x : ℂ)+y*I)) :
    (∫ x : ℝ in -Real.pi..Real.pi, g x) =
      ∫ x : ℝ in -Real.pi..Real.pi, g (x+h*I) := by
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    ⟨-Real.pi,0⟩ ⟨Real.pi,h⟩ (fun z hz ↦ by
      simpa using (diff z.re hz.1 z.im hz.2).differentiableWithinAt)
  have eqn (y : ℝ) : g ((Real.pi : ℂ)+y*I) = g ((-Real.pi : ℝ)+y*I) := by
    convert per ((-Real.pi : ℝ)+y*I) using 2; push_cast; ring
  simp only [ofReal_zero, zero_mul, add_zero] at H
  simp_rw [eqn] at H
  linear_combination H

theorem mode_period (k : ℤ) (z : ℂ) : mode k (z+2*Real.pi) = mode k z := by
  simp only [mode, show (k:ℂ)*(z+2*Real.pi)*I = (k:ℂ)*z*I + k*(2*Real.pi*I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Cosine folding identifies the original arcsine integral with the oscillatory
complex integral, including the degree-zero normalization. -/
theorem coefficient_formula (f : ℝ → ℝ) (cf : ContinuousOn f (Icc (-1) 1)) (k : ℕ) :
    ((∫ x, Spectral.ψ k x * f x ∂Spectral.arcsine : ℝ) : ℂ) =
      (Spectral.scale k / (2*Real.pi) : ℝ) *
        ∫ x : ℝ in -Real.pi..Real.pi, mode k x * f (Real.cos x) := by
  let g := fun x : ℝ ↦ mode k x * (f (Real.cos x) : ℂ)
  have c : Continuous (fun x ↦ f (Real.cos x)) :=
    cf.comp_continuous Real.continuous_cos (fun x ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have cg : Continuous g := by
    apply Continuous.mul _ (Complex.continuous_ofReal.comp c)
    dsimp [mode]; fun_prop
  have refl (x : ℝ) : g (-x) + g x = (2 : ℂ) * (Real.cos (k*x) * f (Real.cos x) : ℝ) := by
    simp only [g, mode, Real.cos_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_cos,
      Complex.ofReal_natCast, Int.cast_natCast, Complex.cos]
    ring_nf
  have sym : (∫ x in -Real.pi..Real.pi, g x) =
      2 * ∫ x : ℝ in 0..Real.pi, (Real.cos (k*x) * f (Real.cos x) : ℝ) := by
    rw [← integral_add_adjacent_intervals (b := 0) (cg.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
    have eqn := integral_comp_neg (a := 0) (b := Real.pi) g
    rw [neg_zero] at eqn
    rw [← eqn, ← intervalIntegral.integral_add (f := fun x ↦ g (-x)) ((cg.comp continuous_neg).intervalIntegrable _ _)
      (cg.intervalIntegrable _ _)]
    simp_rw [refl]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [Spectral.arcsine, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    smul_eq_mul, Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  simp only [Spectral.ψ, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  change _ = _ * ∫ x in -Real.pi..Real.pi, g x
  rw [sym]
  push_cast
  field_simp

/-- Decay follows from the same height on which the extension is bounded. -/
theorem coefficient_decay (f : ℝ → ℝ) (cf : ContinuousOn f (Icc (-1) 1))
    (F : ℂ → ℂ) (h M : ℝ) (k : ℕ)
    (realval : ∀ x : ℝ, F (Complex.cos x) = (f (Real.cos x) : ℂ))
    (analytic : ∀ x ∈ uIcc (-Real.pi) Real.pi, ∀ y ∈ uIcc 0 h,
      DifferentiableAt ℂ F (Complex.cos (x+y*I)))
    (bound : ∀ x ∈ uIcc (-Real.pi) Real.pi, ‖F (Complex.cos (x+h*I))‖ ≤ M) :
    |∫ x, Spectral.ψ k x * f x ∂Spectral.arcsine| ≤
      |Spectral.scale k| * M * Real.exp (-h)^k := by
  let g := fun z ↦ mode k z * F (Complex.cos z)
  have shi := shift g h (fun z ↦ by simp [g, mode_period, Complex.cos_add_two_pi])
    (fun x hx y hy ↦ by
      apply DifferentiableAt.mul
      · change DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp ((k:ℂ)*z*I)) _; fun_prop
      · exact (analytic x hx y hy).comp _ Complex.differentiableAt_cos)
  have form := coefficient_formula f cf k
  simp_rw [← realval] at form
  change _ = _ * ∫ x in -Real.pi..Real.pi, g x at form
  rw [shi] at form
  have mag (x : ℝ) : ‖mode k (x+h*I)‖ = Real.exp (-h)^k := by
    rw [mode, Complex.norm_exp, ← Real.exp_natCast_mul]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have est := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (f := fun x ↦ g (x+h*I)) (C := Real.exp (-h)^k * M) (fun x hx ↦ by
      rw [show g (x+h*I) = _ from rfl, norm_mul, mag]
      exact mul_le_mul_of_nonneg_left (bound x ⟨hx.1.le,hx.2⟩) (by positivity))
  have hpi := Real.pi_pos
  rw [← Real.norm_eq_abs, ← Complex.norm_real, form, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (show 0 < 2*Real.pi by positivity)]
  apply (mul_le_mul_of_nonneg_left est (div_nonneg (abs_nonneg _) (by positivity))).trans_eq
  rw [sub_neg_eq_add, abs_of_pos (show 0 < Real.pi + Real.pi by positivity)]
  field_simp
  ring

end Camel.ChebyshevContour
