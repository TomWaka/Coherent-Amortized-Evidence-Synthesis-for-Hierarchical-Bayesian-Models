module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Tactic

/-! Clustered squared loss, transfer of risk and iid oracle centering. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Camel.Learning

/-- Difference of squared losses on the range of the bounded sieve and oracle. -/
theorem excess_loss_second_moment_pointwise {x y v H : ℝ}
    (hx : |x| ≤ H) (hy : |y| ≤ H) (hv : |v| ≤ H) :
    ((x-v)^2 - (y-v)^2)^2 ≤ 16 * H^2 * (x-y)^2 := by
  have ht : |x + y - 2*v| ≤ 4*H := by
    rw [abs_le] at *
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hv.1,hv.2]
  have hs := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  calc _ = (x+y-2*v)^2 * (x-y)^2 := by ring
    _ ≤ _ := by convert mul_le_mul_of_nonneg_right hs (sq_nonneg (x-y)) using 1; ring

theorem cluster_square {Q : ℕ} (hQ : 0 < Q) (u : Fin Q → ℝ) :
    ((∑ i, u i) / Q)^2 ≤ (∑ i, (u i)^2) / Q := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (fun _ : Fin Q ↦ (1 : ℝ)) u
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  simp at h
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hq.le]

/-- Deterministic ERM comparison on the simultaneous relative-Bernstein event. -/
theorem clustered_erm_constants {popFit empFit popComp empComp v t B : ℝ}
    (hFit : |empFit - popFit| ≤ popFit / 2 + 32 * v * t / B + 12 * v / B)
    (hComp : |empComp - popComp| ≤ popComp / 2 + 32 * v * t / B + 12 * v / B)
    (hERM : empFit ≤ empComp) :
    popFit ≤ 3 * popComp + 128 * v * t / B + 48 * v / B := by
  have h₁ := (abs_le.mp hFit).1
  have h₂ := (abs_le.mp hComp).2
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith

theorem net_extension {u u₀ v v₀ H ρ γ k : ℝ}
    (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hu : |u - u₀| ≤ 4 * H * ρ) (hv : |v - v₀| ≤ 4 * H * ρ) (h : |u₀ - v₀| ≤ γ * v₀ + k) :
    |u - v| ≤ γ * v + k + 12 * H * ρ := by
  have hg : γ*(v₀-v) ≤ 4*H*ρ := calc
    _ ≤ γ*(4*H*ρ) := by gcongr; linarith [(abs_le.mp hv).1]
    _ ≤ 1*(4*H*ρ) := by gcongr
    _ = _ := one_mul _
  rw [abs_le] at *
  constructor <;> linarith [hu.1,hu.2,hv.1,hv.2,h.1,h.2]

variable {D : Type*} [MeasurableSpace D] (P : Measure D) [IsProbabilityMeasure P]

noncomputable def auxMean {C : ℕ} (X : D → ℝ) (sample : Fin C → D) : ℝ :=
  (C : ℝ)⁻¹ * ∑ i, X (sample i)

/-- Use the independent product law with the fitted rule held fixed. -/
theorem aux_mse {C : ℕ} (hc : 0 < C) {X : D → ℝ} (hX : MemLp X 2 P) :
    ∫ sample : Fin C → D, ((∫ d, X d ∂P) - auxMean X sample)^2 ∂(Measure.pi fun _ ↦ P) =
      variance X P / C := by
  let ν : Measure (Fin C → D) := Measure.pi fun _ ↦ P
  have hC : (C : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcoord (i : Fin C) : MemLp (fun s : Fin C → D ↦ X (s i)) 2 ν :=
    hX.comp_measurePreserving (measurePreserving_eval _ i)
  have hav : MemLp (auxMean (C := C) X) 2 ν := (memLp_finsetSum _ fun i _ ↦ hcoord i).const_mul _
  have hmean : ∫ s, auxMean X s ∂ν = ∫ d, X d ∂P := by
    simp only [auxMean, integral_const_mul]
    rw [integral_finsetSum _ fun i _ ↦ (hcoord i).integrable (by norm_num)]
    have oneCoord (i : Fin C) : ∫ s : Fin C → D, X (s i) ∂ν = ∫ d, X d ∂P := by
      have hm := measurePreserving_eval (fun _ : Fin C ↦ P) i
      rw [← hm.map_eq, integral_map hm.measurable.aemeasurable]
      rw [hm.map_eq]
      exact hX.aestronglyMeasurable
    simp [oneCoord, hC]
  have hvar := variance_sum_pi (μ := fun _ : Fin C ↦ P) (X := fun _ ↦ X) (fun _ ↦ hX)
  have hv : variance (auxMean (C := C) X) ν = variance X P / C := by
    change variance (fun s : Fin C → D ↦ (C : ℝ)⁻¹ * ∑ i, X (s i)) ν = _
    rw [variance_const_mul]
    have eqsum : (fun s : Fin C → D ↦ ∑ i, X (s i)) = (∑ i : Fin C, fun s ↦ X (s i)) := by
      ext s; simp
    rw [eqsum, hvar]
    simp [field]
  rw [← hv, variance_eq_integral hav.aemeasurable, hmean]
  apply integral_congr_ae
  exact ae_of_all _ fun _ ↦ by ring

theorem vector_aux_mse {C K : ℕ} (hc : 0 < C) (X : Fin K → D → ℝ) (hX : ∀ i, MemLp (X i) 2 P) :
    ∫ s : Fin C → D, ∑ i, ((∫ d, X i d ∂P) - auxMean (X i) s)^2 ∂(Measure.pi fun _ ↦ P) =
      (∑ i, variance (X i) P) / C := by
  rw [integral_finsetSum, Finset.sum_div]
  · exact Finset.sum_congr rfl fun i _ ↦ aux_mse P hc (hX i)
  · intro i _
    have ha : MemLp (auxMean (C := C) (X i)) 2 (Measure.pi fun _ ↦ P) :=
      (memLp_finsetSum _ fun j _ ↦
        (hX i).comp_measurePreserving (measurePreserving_eval _ j)).const_mul _
    exact ((memLp_const _).sub ha).integrable_sq

theorem variance_after_center {X : D → ℝ} (hX : MemLp X 2 P) (offset : ℝ) :
    variance (fun d ↦ X d - offset) P = variance X P :=
  variance_sub_const hX.aestronglyMeasurable offset

/-- Target-to-simulator transfer is valid for extended nonnegative risk, including infinite risk. -/
theorem deployment_transfer (Q : Measure D) [IsProbabilityMeasure Q] {s : Set D}
    (hs : MeasurableSet s) (hp : P s ≠ 0) (h : cond P s ≪ Q) (Λ : ℝ≥0∞)
    (hb : (cond P s).rnDeriv Q ≤ᵐ[Q] fun _ ↦ Λ) (loss : D → ℝ≥0∞) :
    (∫⁻ d, loss d ∂P) ≤ Λ * (∫⁻ d, loss d ∂Q) + ∫⁻ d in sᶜ, loss d ∂P := by
  have := cond_isProbabilityMeasure hp
  have h₁ : cond P s ≤ Λ • Q := by
    rw [← withDensity_const, ← (cond P s).withDensity_rnDeriv_eq Q h]
    exact withDensity_mono hb
  have h₂ : P.restrict s ≤ cond P s := by
    apply Measure.le_iff.mpr
    intro t ht
    rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul]
    calc _ = 1 * P.restrict s t := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        simpa using ENNReal.inv_le_inv.mpr (prob_le_one (μ := P) (s := s))
  rw [← lintegral_add_compl loss hs]
  gcongr
  calc
    _ ≤ ∫⁻ d, loss d ∂(Λ • Q) := lintegral_mono' (h₂.trans h₁) le_rfl
    _ = _ := lintegral_smul_measure _ _

/-- A uniform error in a pair label affects the squared loss through its scale. -/
theorem label_perturbation {x v v' H e : ℝ}
    (hx : |x| ≤ H) (hv : |v| ≤ H) (he : |v' - v| ≤ e) :
    |(x-v')^2 - (x-v)^2| ≤ 4*H*e + e^2 := by
  have hdiff : |x-v| ≤ 2*H := by
    have h : |x-v| ≤ |x| + |v| := by simpa using abs_sub_le x 0 v
    linarith
  have hz : 0 ≤ e := (abs_nonneg _).trans he
  have hu : 0 ≤ H := (abs_nonneg x).trans hx
  have factor : (x-v')^2 - (x-v)^2 = (v'-v) * ((v'-v) - 2*(x-v)) := by ring
  rw [factor, abs_mul]
  calc _ ≤ e * (|(v'-v)| + |2*(x-v)|) := by
           gcongr
           simpa using abs_sub_le (v'-v) 0 (2*(x-v))
    _ ≤ e * (e + 2*(2*H)) := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; gcongr
    _ = _ := by ring

end Camel.Learning
