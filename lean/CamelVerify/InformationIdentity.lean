module

public import CamelVerify.MaternContrast
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Complex.Exponential

/-! Differentiation of conditionally centered scores under a local likelihood ratio. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology

namespace Camel.InformationIdentity

/-- A polynomial times the likelihood envelope is integrable at a smaller
exponential radius. Constants are independent of the parameter increment. -/
theorem exponential_majorant {k H : ℝ} (hk : 0 < k) (hH : 1 ≤ H) :
    exp (k/2*H) * (H^2 + H) ≤ (4/(k/2)^2) * exp (k*H) := by
  have h := Real.pow_div_factorial_le_exp (k/2*H) (show 0 ≤ k/2*H by positivity) 2
  norm_num at h
  have hhalf : 0 < (k/2)^2 := by positivity
  have poly : H^2+H ≤ (4/(k/2)^2)*exp (k/2*H) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hhalf]
    have hh : H ≤ H^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh hhalf.le]
  apply (mul_le_mul_of_nonneg_left poly (exp_nonneg _)).trans_eq
  rw [show k*H = k/2*H + k/2*H by ring,exp_add]
  ring

/-- Local mixed information identity. Along the first parameter direction, the
second score has mean zero under the moving density. The log-ratio, both scores,
and their mixed derivative use one exponential-moment envelope. -/
theorem from_centered_tilts {Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    (l a b h : ℝ → Y → ℝ) (H : Y → ℝ) (k : ℝ) (hk : 0 < k) (hH : ∀ y, 1 ≤ H y)
    (expH : Integrable (fun y ↦ exp (k*H y)) P)
    (U : Set ℝ) (near : U ∈ 𝓝 0)
    (ml : ∀ t ∈ U, Measurable (l t)) (ma : ∀ t ∈ U, Measurable (a t))
    (mb : ∀ t ∈ U, Measurable (b t)) (mh : ∀ t ∈ U, Measurable (h t))
    (grad : ∀ t ∈ U, ∀ y, HasDerivAt (fun t ↦ l t y) (a t y) t)
    (hess : ∀ t ∈ U, ∀ y, HasDerivAt (fun t ↦ b t y) (h t y) t)
    (dom : ∀ t ∈ U, ∀ y, l t y-l 0 y ≤ |t| * H y ∧ |a t y| ≤ H y ∧ |b t y| ≤ H y ∧ |h t y| ≤ H y)
    (cent : ∀ t ∈ U, (∫ y, exp (l t y-l 0 y)*b t y ∂P) = 0) :
    (∫ y, a 0 y*b 0 y ∂P) = -(∫ y, h 0 y ∂P) := by
  let r := fun t y ↦ exp (l t y-l 0 y)
  let F := fun t y ↦ r t y*b t y
  let dF := fun t y ↦ r t y*(a t y*b t y+h t y)
  let C := 4/(k/2)^2
  let V := U ∩ Metric.ball 0 (k/2)
  have small : V ∈ 𝓝 (0:ℝ) := inter_mem near (Metric.ball_mem_nhds _ (half_pos hk))
  have at0 := mem_of_mem_nhds near
  have mr t ht : Measurable (r t) := ((ml _ ht).sub (ml _ at0)).exp
  have d (t) (ht : t ∈ U) (y) : HasDerivAt (fun t ↦ F t y) (dF t y) t := by
    have dr := ((grad t ht y).sub_const (l 0 y)).exp
    convert dr.mul (hess t ht y) using 1
    dsimp [F,dF,r]
    ring
  have p (t) (ht : t ∈ V) (y) : ‖dF t y‖ ≤ C * exp (k*H y) := by
    obtain ⟨hl,ha,hb,hh⟩ := dom t ht.1 y
    have tsmall : |t| ≤ k/2 := (by simpa [Real.dist_eq] using ht.2 : |t| < k/2).le
    have rbd : r t y ≤ exp (k/2*H y) := exp_le_exp.mpr (hl.trans
      (mul_le_mul_of_nonneg_right tsmall (zero_le_one.trans (hH y))))
    have prod := mul_le_mul ha hb (abs_nonneg _) (zero_le_one.trans (hH y))
    rw [← abs_mul,← sq] at prod
    have sum := (abs_add_le (a t y*b t y) (h t y)).trans (add_le_add prod hh)
    rw [Real.norm_eq_abs,show dF t y = r t y*(a t y*b t y+h t y) from rfl,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul rbd sum (abs_nonneg _) (exp_nonneg _)).trans (exponential_majorant hk (hH y))
  have envelope (y) : H y^2+H y ≤ C*exp (k*H y) :=
    (le_mul_of_one_le_left (by have := hH y; positivity) (one_le_exp (by have := hH y; positivity))).trans
      (exponential_majorant hk (hH y))
  have ha (y) := (dom 0 at0 y).2.1
  have hb (y) := (dom 0 at0 y).2.2.1
  have hh (y) := (dom 0 at0 y).2.2.2
  have ie := expH.const_mul C
  have iF : Integrable (F 0) P := by
    have ib := ie.mono' (mb 0 at0).aestronglyMeasurable (ae_of_all _ fun y ↦
      (hb y).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans (envelope y)))
    simpa [F,r] using ib
  have eq := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (F := F) (F' := dF)
    small (show ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (F t) P from
      eventually_of_mem near fun t ht ↦ ((mr t ht).mul (mb t ht)).aestronglyMeasurable) iF
    (((mr 0 at0).mul (((ma 0 at0).mul (mb 0 at0)).add (mh 0 at0))).aestronglyMeasurable)
    (ae_of_all _ fun y t ht ↦ p t ht y) ie (ae_of_all _ fun y t ht ↦ d t ht.1 y)).2
  have flat : (fun t ↦ ∫ y, F t y ∂P) =ᶠ[𝓝 0] fun _ ↦ (0:ℝ) := eventually_of_mem near cent
  have z := eq.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq flat)
  have ih := ie.mono' (mh 0 at0).aestronglyMeasurable (ae_of_all _ fun y ↦
    (hh y).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans (envelope y)))
  have ip := ie.mono' ((ma 0 at0).mul (mb 0 at0)).aestronglyMeasurable (ae_of_all _ fun y ↦ by
    change |a 0 y * b 0 y| ≤ C * exp (k*H y)
    rw [abs_mul]
    have hn := zero_le_one.trans (hH y)
    exact (mul_le_mul (ha y) (hb y) (abs_nonneg _) hn).trans (by nlinarith [envelope y]))
  have z' : (∫ y, a 0 y*b 0 y + h 0 y ∂P) = 0 := by simpa [dF,r] using z
  rw [integral_add (f := fun y ↦ a 0 y*b 0 y) ip ih] at z'
  exact eq_neg_iff_add_eq_zero.mpr z'

/-- Change of measure for two positive normalized densities on a common stratum. -/
theorem transport {Y : Type*} [MeasurableSpace Y] (base : Measure Y) (l₀ l : Y → ℝ)
    (m₀ : Measurable l₀) (m : Measurable l) (b : Y → ℝ) :
    (∫ y, exp (l y-l₀ y)*b y ∂base.withDensity (fun y ↦ ENNReal.ofReal (exp (l₀ y)))) =
      ∫ y, b y ∂base.withDensity (fun y ↦ ENNReal.ofReal (exp (l y))) := by
  let r := fun y ↦ ENNReal.ofReal (exp (l y-l₀ y))
  have mr : Measurable r := (m.sub m₀).exp.ennreal_ofReal
  have den : base.withDensity (fun y ↦ ENNReal.ofReal (exp (l y))) =
      (base.withDensity (fun y ↦ ENNReal.ofReal (exp (l₀ y)))).withDensity r := by
    rw [← withDensity_mul _ m₀.exp.ennreal_ofReal mr]
    congr 1
    funext y
    simp only [Pi.mul_apply,r,← ENNReal.ofReal_mul (exp_nonneg _),← exp_add,add_sub_cancel]
  rw [den,integral_withDensity_eq_integral_toReal_smul mr (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [r,ENNReal.toReal_ofReal (exp_nonneg _)]

/-- Mixed directional Bartlett identity on the interior of a parameter set.
The proof takes a small real interval lying in the interior, bounds the
log-ratio by the mean value theorem, and transports the centered score
back to the reference law before differentiating its integral. -/
theorem directional {Y V : Type*} [MeasurableSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Θ : Set V) (f : Y → V → ℝ) (base : Measure Y) (P : Θ → Measure Y) (x : Θ)
    (hx : x.val ∈ interior Θ) (v w : V) (H : Y → ℝ) (k : ℝ) (hk : 0 < k)
    (hH : ∀ y, 1 ≤ H y) (expH : Integrable (fun y ↦ exp (k*H y)) (P x))
    (den : ∀ z : Θ, P z = base.withDensity (fun y ↦ ENNReal.ofReal (exp (f y z.val))))
    (smooth : ∀ z : Θ, ∀ y, ContDiffAt ℝ 2 (f y) z.val)
    (meas : ∀ (q : ℕ) (dir : Fin q → V) (z : Θ), Measurable (fun y ↦ iteratedFDeriv ℝ q (f y) z.val dir))
    (bd : ∀ (z : Θ) y, |fderiv ℝ (f y) z.val v| ≤ H y ∧ |fderiv ℝ (f y) z.val w| ≤ H y ∧
      |iteratedFDeriv ℝ 2 (f y) z.val (Fin.cons v (fun _ ↦ w))| ≤ H y)
    (cent : ∀ z : Θ, z.val ∈ interior Θ → (∫ y, fderiv ℝ (f y) z.val w ∂P z) = 0) :
    (∫ y, fderiv ℝ (f y) x.val v * fderiv ℝ (f y) x.val w ∂P x) =
      -(∫ y, iteratedFDeriv ℝ 2 (f y) x.val (Fin.cons v (fun _ ↦ w)) ∂P x) := by
  let path := fun t : ℝ ↦ x.val + t • v
  have dpath (t : ℝ) : HasDerivAt path v t := by
    simpa [path] using ((hasDerivAt_id t).smul_const v).const_add x.val
  have inside : path ⁻¹' interior Θ ∈ 𝓝 (0:ℝ) := (dpath 0).continuousAt.preimage_mem_nhds
    (isOpen_interior.mem_nhds (by simpa [path] using hx))
  obtain ⟨ε,hε,inc⟩ := Metric.mem_nhds_iff.mp inside
  let U := Metric.ball (0:ℝ) ε
  have un : U ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ hε
  let z := fun t (ht : t ∈ U) ↦ (⟨path t,interior_subset (inc ht)⟩ : Θ)
  let l := fun t y ↦ f y (path t)
  let a := fun t y ↦ fderiv ℝ (f y) (path t) v
  let b := fun t y ↦ fderiv ℝ (f y) (path t) w
  let h := fun t y ↦ iteratedFDeriv ℝ 2 (f y) (path t) (Fin.cons v (fun _ ↦ w))
  have ml t (ht : t ∈ U) : Measurable (l t) := by simpa [l,z] using meas 0 (fun _ ↦ v) (z t ht)
  have md t (ht : t ∈ U) (u : V) : Measurable (fun y ↦ fderiv ℝ (f y) (path t) u) := by
    simpa [z] using meas 1 (fun _ ↦ u) (z t ht)
  have dl t (ht : t ∈ U) y : HasDerivAt (fun t ↦ l t y) (a t y) t :=
    ((smooth (z t ht) y).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dpath t)
  have db t (ht : t ∈ U) y : HasDerivAt (fun t ↦ b t y) (h t y) t := by
    have di := (smooth (z t ht) y).differentiableAt_iteratedFDeriv (m := 1) (by norm_num)
    have dw := di.continuousMultilinear_apply_const (fun _ ↦ w)
    have e := di.iteratedFDeriv_succ_apply_left' (m := Fin.cons v (fun _ ↦ w))
    dsimp [h]
    change HasDerivAt _ (iteratedFDeriv ℝ (1+1) (f y) (z t ht).val _) t
    rw [e]
    simpa [b,z,Function.comp_def] using dw.hasFDerivAt.comp_hasDerivAt t (dpath t)
  have mh t (ht : t ∈ U) : Measurable (h t) := meas 2 _ (z t ht)
  have bound t (ht : t ∈ U) y : l t y-l 0 y ≤ |t| * H y := by
    have d := (convex_ball (0:ℝ) ε).norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (dl s hs y).differentiableAt)
      (fun s hs ↦ by rw [(dl s hs y).deriv]; exact (bd (z s hs) y).1) (mem_of_mem_nhds un) ht
    apply (le_abs_self _).trans
    simpa [Real.norm_eq_abs,mul_comm] using d
  have center t (ht : t ∈ U) : (∫ y, exp (l t y-l 0 y)*b t y ∂P x) = 0 := by
    have m0 : Measurable (fun y ↦ f y x.val) := by simpa using meas 0 (fun _ ↦ v) x
    have tr := transport base (fun y ↦ f y x.val) (l t) m0 (ml t ht) (b t)
    rw [← den x] at tr
    change _ = ∫ y, b t y ∂base.withDensity (fun y ↦ ENNReal.ofReal (exp (f y (z t ht).val))) at tr
    rw [← den (z t ht)] at tr
    simpa [l,path,b,z] using tr.trans (cent (z t ht) (inc ht))
  have id := from_centered_tilts (P x) l a b h H k hk hH expH U un ml
    (fun t ht ↦ md t ht v) (fun t ht ↦ md t ht w) mh dl db
    (fun t ht y ↦ ⟨bound t ht y,bd (z t ht) y⟩) center
  simpa [a,b,h,path] using id

end Camel.InformationIdentity
