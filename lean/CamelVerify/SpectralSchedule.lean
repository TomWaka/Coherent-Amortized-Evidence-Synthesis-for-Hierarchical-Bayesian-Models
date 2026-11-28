module

public import CamelVerify.SpectralProcess
public import CamelVerify.Rates

/-! Outer-mean convergence at the rounded logarithmic dictionary degree. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology ENNReal

namespace Camel.SpectralProcess

variable {Ω Θ V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem upper_mean {μ : Measure Ω} {z : Ω → ℝ≥0∞} {M : Ω → ℝ}
    (hM : Integrable M μ) (hpos : 0 ≤ᵐ[μ] M) (bound : ∀ᵐ w ∂μ, z w ≤ ENNReal.ofReal (M w)) :
    outerMean μ z ≤ ENNReal.ofReal (∫ w, M w ∂μ) := by
  classical
  let m := hM.aestronglyMeasurable
  let f := fun w ↦ ENNReal.ofReal (m.mk M w)
  have eqn : (fun w ↦ ENNReal.ofReal (M w)) =ᵐ[μ] f :=
    m.ae_eq_mk.mono fun _ h ↦ congrArg ENNReal.ofReal h
  have bz : ∀ᵐ w ∂μ, z w ≤ f w := by filter_upwards [bound,eqn] with w hw he using hw.trans_eq he
  obtain ⟨N,sub,mN,null⟩ := exists_measurable_superset_of_null (ae_iff.mp bz)
  let g := N.piecewise (fun _ ↦ (⊤ : ℝ≥0∞)) f
  have mg : Measurable g := Measurable.piecewise mN measurable_const
    (ENNReal.measurable_ofReal.comp m.stronglyMeasurable_mk.measurable)
  have dom (w) : z w ≤ g w := by
    by_cases hw : w ∈ N
    · simp [g,hw]
    · simp only [g,Set.piecewise_eq_of_notMem _ _ _ hw]
      by_contra h; exact hw (sub h)
  have ae : g =ᵐ[μ] f := (measure_eq_zero_iff_ae_notMem.mp null).mono
    fun _ hw ↦ Set.piecewise_eq_of_notMem _ _ _ hw
  rw [ofReal_integral_eq_lintegral_ofReal hM hpos]
  exact (iInf_le _ (⟨g,mg,dom⟩ : {g : Ω → ℝ≥0∞ // Measurable g ∧ z ≤ g})).trans_eq
    (lintegral_congr_ae (ae.trans eqn.symm))

/-- For every deterministic gradient-tail bound the paper's logarithmic schedule
controls both the population mean and the outer expectation of its iid fluctuations. -/
theorem score_schedule [Nonempty Θ] (P : Measure Ω) [IsProbabilityMeasure P]
    (u : ℕ → Θ → Ω → V) (H : Ω → ℝ) (hH : Integrable H P) (hn : ∀ w, 0 ≤ H w)
    {ρ c B : ℝ} (hρ : 1 < ρ) (hc : 1/(2*log ρ) < c) (hB : 0 ≤ B)
    (bd : ∀ m θ w, ‖u m θ w‖ ≤ (B*((m:ℝ)+1)^2/ρ^m)*H w) :
    let α := fun m ↦ ⨆ θ, ‖∫ w, u m θ w ∂P‖
    let ζ := fun m J ↦ outerMean (Measure.pi fun _ : Fin J ↦ P) fun s ↦
      ⨆ θ, ‖(√(J:ℝ))⁻¹ • ∑ j, (u m θ (s j) - ∫ w, u m θ w ∂P)‖ₑ
    (∀ m J, ζ m J ≠ ∞) ∧ Tendsto (fun J : ℕ ↦ √(J:ℝ) * α (Rates.degree c J) +
      (ζ (Rates.degree c J) J).toReal) atTop (𝓝 0) := by
  intro α ζ
  let R := fun m : ℕ ↦ B*((m:ℝ)+1)^2/ρ^m
  let EH := ∫ w, H w ∂P
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have pos m : 0 ≤ R m := by dsimp [R]; positivity
  have eh : 0 ≤ EH := integral_nonneg hn
  have mean (m θ) : ‖∫ w, u m θ w ∂P‖ ≤ R m * EH :=
    (norm_integral_le_of_norm_le (hH.const_mul _) (ae_of_all _ (bd m θ))).trans_eq (integral_const_mul ..)
  have al m : α m ≤ R m * EH := ciSup_le (mean m)
  have alpos m : 0 ≤ α m := (norm_nonneg _).trans (le_ciSup
    (show BddAbove (Set.range (fun θ ↦ ‖∫ w, u m θ w ∂P‖)) from ⟨R m * EH,fun _ ⟨θ,e⟩ ↦ e ▸ mean m θ⟩)
    (Classical.arbitrary Θ))
  have ze (m J) : ζ m J ≤ ENNReal.ofReal (2*√(J:ℝ)*R m*EH) := by
    let ν := Measure.pi (fun _ : Fin J ↦ P)
    let M := fun s : Fin J → Ω ↦ (√(J:ℝ))⁻¹ * ∑ j, R m * (H (s j)+EH)
    have eint (j : Fin J) : Integrable (fun s ↦ H (s j)) ν :=
      (measurePreserving_eval _ j).integrable_comp_of_integrable hH
    have eint' (j : Fin J) : Integrable (fun s ↦ R m*(H (s j)+EH)) ν :=
      ((eint j).add (integrable_const EH)).const_mul _
    have mem : Integrable M ν := (integrable_finsetSum _ fun j _ ↦ eint' j).const_mul _
    have nonneg (s) : 0 ≤ M s := mul_nonneg (by positivity) (sum_nonneg fun j _ ↦
      mul_nonneg (pos m) (add_nonneg (hn _) eh))
    have h := upper_mean (z := fun s : Fin J → Ω ↦ ⨆ θ,
      ‖(√(J:ℝ))⁻¹ • ∑ j, (u m θ (s j) - ∫ w, u m θ w ∂P)‖ₑ) mem (ae_of_all ν nonneg)
      (ae_of_all ν fun s ↦ iSup_le fun θ ↦ by
        rw [← ofReal_norm,norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (√(J:ℝ))⁻¹)]
        apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
          (sum_le_sum fun j _ ↦ ?_)) (by positivity))
        exact (norm_sub_le ..).trans ((add_le_add (bd m θ (s j)) (mean m θ)).trans_eq (mul_add ..).symm))
    apply h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have eval (j : Fin J) : ∫ s, H (s j) ∂ν = EH := by
      have mp := measurePreserving_eval (fun _ : Fin J ↦ P) j
      exact ((integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ hH.aestronglyMeasurable)).symm.trans
        (by rw [mp.map_eq]))
    simp only [M,integral_const_mul,integral_finsetSum _ fun j _ ↦ eint' j]
    simp only [integral_add (eint _) (integrable_const EH), eval]
    simp only [integral_const,probReal_univ,one_smul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have sq := sq_sqrt (Nat.cast_nonneg J)
    by_cases zero : √(J:ℝ) = 0
    · simp [zero]
    · field_simp
      linear_combination -2 * R m * EH * sq
  refine ⟨fun m J ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ze m J),?_⟩
  have lim := (Rates.degree_tail_limit hρ hc).mul_const (3*B*EH)
  apply squeeze_zero (fun j ↦ add_nonneg (mul_nonneg (sqrt_nonneg _) (alpos _)) ENNReal.toReal_nonneg) _ (by simpa using lim)
  intro J
  let m := Rates.degree c J
  have hz := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ze m J)
  rw [ENNReal.toReal_ofReal (by have := pos m; positivity)] at hz
  exact (add_le_add (mul_le_mul_of_nonneg_left (al m) (sqrt_nonneg _)) hz).trans_eq
      (show _ = (√(J:ℝ)*((m:ℝ)+1)^2*(ρ^m)⁻¹) * (3*B*EH) by dsimp [R]; ring)

end Camel.SpectralProcess
