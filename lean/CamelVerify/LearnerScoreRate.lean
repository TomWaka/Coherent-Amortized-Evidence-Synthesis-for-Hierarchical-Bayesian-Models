module
public import CamelVerify.ExplicitTraining

/-! The centered bias and standard deviation in the explicit score-rate corollary. -/
@[expose] public section
open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Camel.LearnerScoreRate
open MaternScoreTail CenteredScore Rates

variable {D : Type*} [MeasurableSpace D]

/-- For a fixed training realization, X is the fitted coefficient minus its
oracle. Subtract its observed auxiliary mean before taking both fresh-group moments. -/
noncomputable def centeredTerms {K C : ℕ} (P : Measure D) (j : ℕ) (A : ℝ)
    (X : D → Parameter K) (s : Fin C → D) :=
  let Y := fun z ↦ X z - batchMean X s
  let b := ∫ z, Y z ∂P
  √(j : ℝ)*A*‖b‖ + A*√(∫ z, ‖Y z-b‖^2 ∂P)

private theorem section_bound {K C : ℕ} (P : Measure D) [IsProbabilityMeasure P]
    (j : ℕ) (hC : 0 < C) (A : ℝ) (hA : 0 ≤ A) (X : D → Parameter K) (mem : MemLp X 2 P) :
    let ν := Measure.pi fun _ : Fin C ↦ P
    let Y := centeredTerms (C:=C) P j A X
    Integrable Y ν ∧ (∫ s, Y s ∂ν) ≤
      A*(1+√(j:ℝ)/√(C:ℝ))*√(∫ z, ‖X z‖^2 ∂P) := by
  intro ν Y
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let b := ∫ z, X z ∂P
  let sd := √(∫ z, ‖X z-b‖^2 ∂P)
  let rms := √(∫ z, ‖X z‖^2 ∂P)
  have hm (s : Fin C → D) : (∫ z, X z-batchMean X s ∂P) = b-batchMean X s := by
    rw [integral_sub (mem.integrable (by norm_num)) (integrable_const _),integral_const]; simp [b]
  have eqn (s : Fin C → D) : Y s = √(j:ℝ)*A*‖batchMean X s-b‖ + A*sd := by
    change (√(j:ℝ)*A*‖∫ z, X z-batchMean X s ∂P‖ + A*√(∫ z, ‖(X z-batchMean X s)-
      (∫ d, X d-batchMean X s ∂P)‖^2 ∂P)) = _
    rw [hm,norm_sub_rev]; simp [sd]
  have sd_le : sd ≤ rms := by
    apply sqrt_le_sqrt
    have co (i : Fin K) : b i = ∫ z, X z i ∂P :=
      ((EuclideanSpace.proj i).integral_comp_comm (mem.integrable (by norm_num))).symm
    have eqv (i : Fin K) : variance (fun z ↦ X z i) P = ∫ z, (X z i-b i)^2 ∂P := by
      rw [co,variance_eq_integral (mem.eval_piLp i).aemeasurable]
    apply le_trans _ (variance_le_risk P X mem)
    simp_rw [eqv,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
    rw [integral_finsetSum]
    exact fun i _ ↦ ((mem.eval_piLp i).sub (memLp_const _)).integrable_sq
  have aux : Integrable (batchMean (n:=C) X) ν :=
    batch_integrable P (mem.integrable (by norm_num))
  have dev : Integrable (fun s ↦ ‖batchMean X s-b‖) ν := (aux.sub (integrable_const b)).norm
  rw [funext eqn]
  refine ⟨(dev.const_mul _).add (integrable_const _),?_⟩
  rw [integral_add (dev.const_mul _) (integrable_const _),integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  have auxB := batch_fluctuation P hC X mem
  rw [integral_const_mul] at auxB
  have root : 0 < √(C:ℝ) := sqrt_pos.mpr (by exact_mod_cast hC)
  have bound : (∫ s, ‖batchMean X s-b‖ ∂ν) ≤ rms/√(C:ℝ) :=
    (le_div_iff₀ root).mpr (by simpa only [mul_comm] using auxB)
  calc _ ≤ √(j:ℝ)*A*(rms/√(C:ℝ))+A*rms := add_le_add
             (mul_le_mul_of_nonneg_left bound (by positivity)) (mul_le_mul_of_nonneg_left sd_le hA)
       _ = _ := by dsimp [rms]; ring

theorem centered_rate {T : ℕ → Type*} [∀ j, MeasurableSpace (T j)] (train : ∀ j, Measure (T j))
    [∀ j, IsProbabilityMeasure (train j)] (P : Measure D) [IsProbabilityMeasure P]
    (K : ℕ → ℕ) (X : ∀ j, T j × D → Parameter (K j)) (mx : ∀ j, Measurable (X j))
    (mem : ∀ j t, MemLp (fun z ↦ X j (t,z)) 2 P)
    (A : ℕ → ℝ) (a ℓ β e U : ℝ) (hβ : 2*(a+2)<β)
    (hA : ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ j in atTop, 0 ≤ A j ∧ A j ≤ H*(log j)^a)
    (risk : ∀ᶠ j in atTop, (train j).real {t | U*oracleRemainder a ℓ β e j <
      ∫ z, ‖X j (t,z)‖^2 ∂P} ≤ (j:ℝ)⁻¹) :
    ∀ ε > (0:ℝ), Tendsto (fun j ↦ ((train j).prod (Measure.pi fun _ : Fin (auxCount j) ↦ P)).real
      {w | ε ≤ centeredTerms P j (A j) (fun z ↦ X j (w.1,z)) w.2}) atTop (𝓝 0) := by
  obtain ⟨H,hH,dict⟩ := hA
  have rms := TrainingRate.rms_from_oracle_terms train (fun j t ↦ ∫ z, ‖X j (t,z)‖^2 ∂P)
    a ℓ β e U hβ risk
  intro ε hε
  apply tendsto_order.mpr
  refine ⟨fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg,?_⟩
  intro δ hδ
  obtain ⟨M,hM,small⟩ := rms (δ/2) (half_pos hδ)
  have lim := ((sampling_limit a).const_mul (H*M)).div_const ε
  simp only [mul_zero,zero_div] at lim
  filter_upwards [small,dict,auxCount_eventually_pos,(tendsto_order.mp lim).2 _ (half_pos hδ),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 0]
    with j bad bd hc fin hx
  let ν := Measure.pi fun _ : Fin (auxCount j) ↦ P
  let F (w : T j × (Fin (auxCount j) → D)) := centeredTerms P j (A j) (fun z ↦ X j (w.1,z)) w.2
  have mF : Measurable F := by
    let Y := fun (v : (T j × (Fin (auxCount j) → D)) × D) ↦ X j (v.1.1,v.2) -
      batchMean (fun z ↦ X j (v.1.1,z)) v.1.2
    have mY : Measurable Y := by dsimp [Y,batchMean]; fun_prop
    have mb := (mY.stronglyMeasurable.integral_prod_right' (ν:=P)).measurable
    have mv := (((mY.sub (mb.comp measurable_fst)).norm.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν:=P)).measurable
    exact (mb.norm.const_mul _).add (mv.sqrt.const_mul _)
  let r := M*riskRate a j
  let u := A j*(1+√(j:ℝ)/√(auxCount j:ℝ))*r/ε
  have hr : 0 ≤ r := mul_nonneg hM (rpow_nonneg hx.le _)
  have hn : 0 ≤ u := by dsimp [u]; positivity [bd.1]
  have joint := split_training (train j) ν {w | ε ≤ F w} (measurableSet_le measurable_const mF)
    {t | r < √(∫ z, ‖X j (t,z)‖^2 ∂P)} u hn (by
      intro t ht
      have hi := section_bound P j hc (A j) bd.1 (fun z ↦ X j (t,z)) (mem j t)
      have mk := mul_meas_ge_le_integral_of_nonneg (μ:=ν) (f:=fun s ↦ F (t,s))
        (ae_of_all _ fun s ↦ by dsimp [F,centeredTerms]; positivity [bd.1]) hi.1 ε
      apply (le_div_iff₀ hε).mpr
      rw [mul_comm]
      exact (mk.trans hi.2).trans (mul_le_mul_of_nonneg_left (le_of_not_gt ht) (by positivity [bd.1])))
  have upper : u ≤ (H*M)*((log j)^a*(1+√(j:ℝ)/√(auxCount j:ℝ))*riskRate a j)/ε := by
    dsimp [u,r]
    apply div_le_div_of_nonneg_right _ hε.le
    calc _ ≤ (H*(log j)^a)*(1+√(j:ℝ)/√(auxCount j:ℝ))*(M*riskRate a j) := by gcongr; exact bd.2
         _ = _ := by ring
  exact joint.trans_lt ((add_lt_add bad (upper.trans_lt fin)).trans_eq (add_halves δ))

end Camel.LearnerScoreRate
