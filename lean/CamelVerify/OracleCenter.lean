module

public import CamelVerify.CenteredScore
public import CamelVerify.GaussianShift

/-! Oracle centering of an actual fitted coefficient vector, including its fresh-data mean. -/
@[expose] public section

open Real MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Camel.OracleCenter

variable {D : Type*} [MeasurableSpace D] {K : ℕ}
abbrev V (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Both identities in the corrected proposition, evaluated under the independent
auxiliary and fresh-target laws, for the rule with its sampled offset subtracted. -/
def Identities (P : Measure D) (C : ℕ) (fit oracle : D → V K) : Prop :=
  let X := fun w ↦ fit w - oracle w
  let b := ∫ w, X w ∂P
  let popVariance := ∫ w, ‖X w - b‖^2 ∂P
  let offset := CenteredScore.batchMean (n := C) X
  let Y := fun s w ↦ (fit w - offset s) - oracle w
  let m := fun s ↦ ∫ w, Y s w ∂P
  (∀ s, m s = b - offset s) ∧
    (∫ s, ‖m s‖^2 ∂Measure.pi (fun _ : Fin C ↦ P)) = popVariance / C ∧
    ∀ s, (∫ w, ‖Y s w - m s‖^2 ∂P) = popVariance ∧
      √(∫ w, ‖Y s w - m s‖^2 ∂P) = √popVariance

theorem identities (P : Measure D) [IsProbabilityMeasure P] {C : ℕ} (hc : 0 < C)
    (fit oracle : D → V K) (hx : MemLp (fun w ↦ fit w - oracle w) 2 P) :
    Identities P C fit oracle := by
  let X := fun w ↦ fit w - oracle w
  let b := ∫ w, X w ∂P
  let off := CenteredScore.batchMean (n := C) X
  have mean (s) : (∫ w, ((fit w - off s) - oracle w) ∂P) = b - off s := by
    simp_rw [sub_right_comm (fit _) (off s)]
    rw [integral_sub (hx.integrable (by norm_num)) (integrable_const _),integral_const];simp [b,X]
  refine ⟨mean,?_,?_⟩
  · change (∫ s, ‖∫ w, ((fit w - off s) - oracle w) ∂P‖^2 ∂_) = _ / _
    simp_rw [mean]
    have mb (i : Fin K) : b i = ∫ w, X w i ∂P :=
      ((EuclideanSpace.proj i).integral_comp_comm (hx.integrable (by norm_num))).symm
    have co (s : Fin C → D) (i : Fin K) : off s i = Learning.auxMean (fun w ↦ X w i) s := by
      change (EuclideanSpace.proj (𝕜 := ℝ) i) ((C:ℝ)⁻¹ • ∑ j, X (s j)) = _
      rw [map_smul,map_sum];rfl
    have var (i : Fin K) : variance (fun w ↦ X w i) P = ∫ w, (X w i - b i)^2 ∂P := by
      rw [mb,variance_eq_integral (hx.eval_piLp i).aemeasurable]
    change _ = (∫ w, ‖X w - b‖^2 ∂P) / C
    simp_rw [EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
    simp_rw [co,mb]
    rw [Learning.vector_aux_mse P hc (fun i w ↦ X w i) (fun i ↦ hx.eval_piLp i)]
    simp_rw [var,mb]
    rw [integral_finsetSum]
    exact fun i _ ↦ ((hx.eval_piLp i).sub (memLp_const _)).integrable_sq
  · intro s
    have same : (∫ w, ‖((fit w - off s) - oracle w) - (∫ d, ((fit d - off s) - oracle d) ∂P)‖^2 ∂P) = (∫ w, ‖X w - b‖^2 ∂P) := by
      rw [mean]
      apply integral_congr_ae
      exact ae_of_all _ (fun w ↦ congrArg (fun v : V K ↦ ‖v‖^2) (by dsimp [X,b]; abel))
    exact ⟨same, congrArg sqrt same⟩

/-- The quantitative squared-risk bound in the repair note also supplies the
integrability used by both exact identities. -/
theorem clipped (P : Measure D) [IsProbabilityMeasure P] {C : ℕ} (hc : 0 < C)
    (fit oracle : D → V K) (mf : AEStronglyMeasurable fit P) (mo : AEStronglyMeasurable oracle P)
    {G A : ℝ} {H : D → ℝ} (hG : ∀ w, ‖fit w‖ ≤ G) (hH : MemLp H 2 P)
    (bound : ∀ w, ‖oracle w‖ ≤ A * H w) :
    MemLp (fun w ↦ fit w - oracle w) 2 P ∧
      (∫ w, ‖fit w - oracle w‖^2 ∂P) ≤ 2*G^2 + 2*A^2*(∫ w, H w^2 ∂P) ∧
      Identities P C fit oracle := by
  have hx := CenteredScore.clipped_error_memLp P fit oracle mf mo hG (hH.const_mul A) bound
  refine ⟨hx,?_,identities P hc fit oracle hx⟩
  calc _ ≤ ∫ w, (2*G^2 + (2*A^2)*H w^2) ∂P := by
         apply integral_mono hx.integrable_norm_pow' ((integrable_const _).add (hH.integrable_sq.const_mul _))
         intro w
         have h : ‖fit w - oracle w‖ ≤ G + A*H w := (norm_sub_le ..).trans (add_le_add (hG w) (bound w))
         change ‖fit w - oracle w‖^2 ≤ 2*G^2+(2*A^2)*H w^2
         nlinarith [sq_le_sq' (by linarith [norm_nonneg (fit w - oracle w)] : -(G+A*H w) ≤ ‖fit w - oracle w‖) h, sq_nonneg (G-A*H w)]
       _ = _ := by rw [integral_add (integrable_const _) (hH.integrable_sq.const_mul _),
          integral_const,integral_const_mul]; simp

/-- Any observed standardized Gaussian coordinate provides a measurable rule for
which every finite auxiliary offset leaves the population coefficient error nonintegrable. -/
theorem gaussian_obstruction (P : Measure D) [IsProbabilityMeasure P] (z : D → ℝ) (hz : MeasurePreserving z P (gaussianReal 0 1))
    (i : Fin K) (oracle : D → V K) (mo : Measurable oracle) :
    ∃ fit : D → V K, Measurable fit ∧ ∀ b : V K,
      ¬ Integrable (fun w ↦ fit w - b - oracle w) P := by
  let g := fun t : ℝ ↦ exp (t^2/2)
  have cont : Continuous g := GaussianShift.centering_counterexample.1
  let v : V K := EuclideanSpace.single i 1
  let f := fun w ↦ oracle w + g (z w) • v
  refine ⟨f,mo.add ((cont.measurable.comp hz.measurable).smul measurable_const),?_⟩
  intro b hb
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hb).add (integrable_const (μ := P) (b i))
  apply GaussianShift.centering_counterexample.2
  apply (hz.integrable_comp cont.aestronglyMeasurable).mp
  apply h.congr
  filter_upwards with w
  simp [f,v,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,g]; ring

end Camel.OracleCenter
