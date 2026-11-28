module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

/-! Two-distance identification in the Matérn 3/2 covariance model. -/

@[expose] public section

open Real

namespace Camel.Matern

noncomputable def corr (x : ℝ) := (1 + x) * exp (-x)
noncomputable def elasticity (x : ℝ) := x ^ 2 / (1 + x)

theorem corr_pos {x : ℝ} (hx : 0 ≤ x) : 0 < corr x := by
  unfold corr
  positivity

theorem elasticity_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : elasticity x < elasticity y := by
  have hy : 0 < y := hx.trans hxy
  rw [elasticity, elasticity, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < x + y + x * y by positivity)]

/-- Two off-diagonal and one diagonal equations for a directional covariance derivative. -/
theorem covariance_tangent {x y a b c : ℝ} (hx : 0 < x) (hxy : x < y)
    (hd : a + c = 0)
    (h₁ : a * corr x + b * (x ^ 2 * exp (-x)) = 0)
    (h₂ : a * corr y + b * (y ^ 2 * exp (-y)) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hy := hx.trans hxy
  have eqn (t : ℝ) (ht : 0 < t) (h : a * corr t + b * (t ^ 2 * exp (-t)) = 0) :
      a + b * elasticity t = 0 := by
    have h' : (a * (1+t) + b * t^2) * exp (-t) = 0 := by unfold corr at h; linarith only [h]
    have hh := (mul_eq_zero.mp h').resolve_right (exp_pos _).ne'
    unfold elasticity
    field_simp [show 1+t ≠ 0 by linarith]
    linarith
  have he : b * (elasticity y - elasticity x) = 0 := by
    linarith [eqn x hx h₁, eqn y hy h₂]
  have hb := (mul_eq_zero.mp he).resolve_right (sub_pos.mpr (elasticity_lt hx hxy)).ne'
  have ha := eqn x hx h₁
  simp only [hb, zero_mul, add_zero] at ha
  exact ⟨ha, hb, by linarith⟩

/-- Distance is scaled by √3. The variable s is log range. -/
theorem range_derivative (d s : ℝ) :
    HasDerivAt (fun t ↦ corr (d * exp (-t))) ((d * exp (-s))^2 * exp (-(d * exp (-s)))) s := by
  have hx := (((hasDerivAt_id s).neg.exp).const_mul d)
  convert ((hx.const_add 1).mul (hx.neg.exp)) using 1
  · rfl
  · simp [id]; ring

theorem log_range_derivative {d : ℝ} (hd : 0 < d) (s : ℝ) :
    HasDerivAt (fun t ↦ log (corr (d * exp (-t)))) (elasticity (d * exp (-s))) s := by
  convert (range_derivative d s).log (corr_pos (by positivity)).ne' using 1
  unfold corr elasticity
  field_simp

theorem log_ratio_strictAnti {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₁₂ : d₁ < d₂) :
    StrictAnti (fun s ↦ log (corr (d₁ * exp (-s))) - log (corr (d₂ * exp (-s)))) := by
  apply strictAnti_of_deriv_neg
  intro s
  have h := ((log_range_derivative h₁ s).sub (log_range_derivative (h₁.trans h₁₂) s)).deriv
  change deriv _ s = _ at h
  simp only [Pi.sub_def] at h
  rw [h]
  exact sub_neg.mpr (elasticity_lt (by positivity) (mul_lt_mul_of_pos_right h₁₂ (exp_pos _)))

theorem covariance_identifies {d₁ d₂ s t u v n m : ℝ} (hd : 0 < d₁) (hd' : d₁ < d₂)
    (hu : 0 < u) (hv : 0 < v)
    (h₁ : u * corr (d₁ * exp (-s)) = v * corr (d₁ * exp (-t)))
    (h₂ : u * corr (d₂ * exp (-s)) = v * corr (d₂ * exp (-t)))
    (hdg : u + n = v + m) : s = t ∧ u = v ∧ n = m := by
  have hd₂ := hd.trans hd'
  have logeq (d : ℝ) (hpos : 0 < d)
      (h : u * corr (d * exp (-s)) = v * corr (d * exp (-t))) :
      log u + log (corr (d * exp (-s))) = log v + log (corr (d * exp (-t))) := by
    rw [← log_mul hu.ne' (corr_pos (by positivity)).ne',
      ← log_mul hv.ne' (corr_pos (by positivity)).ne', h]
  have hst := (log_ratio_strictAnti hd hd').injective (a₁ := s) (a₂ := t)
  have he : s = t := hst (by linarith [logeq _ hd h₁, logeq _ hd₂ h₂])
  subst t
  have huv := mul_right_cancel₀ (corr_pos (by positivity)).ne' h₁
  exact ⟨rfl, huv, by linarith⟩

/-- The analytic entry in the complex log-range coordinate at an arbitrary real distance. -/
noncomputable def complexCorr (d : ℝ) (s : ℂ) : ℂ :=
  (1 + d * Complex.exp (-s)) * Complex.exp (-(d * Complex.exp (-s)))

theorem complexCorr_entire (d : ℝ) : Differentiable ℂ (complexCorr d) := by
  unfold complexCorr
  fun_prop

theorem complexCorr_extends (d s : ℝ) : complexCorr d s = (corr (d * exp (-s)) : ℂ) := by
  simp [complexCorr, corr, Complex.ofReal_exp]

end Camel.Matern
