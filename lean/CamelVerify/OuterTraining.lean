module

public import CamelVerify.SpectralProcess
public import CamelVerify.PosteriorScore

/-! Outer conditional means and an outer-probability Markov bound for independent data. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Camel.OuterTraining
open SpectralProcess
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Every outer mean has an everywhere measurable majorant attaining its integral. -/
theorem attained (ν : Measure S) (z : S → ℝ≥0∞) :
    ∃ g : S → ℝ≥0∞, Measurable g ∧ z ≤ g ∧ ∫⁻ s, g s ∂ν = outerMean ν z := by
  let A := {g : S → ℝ≥0∞ // Measurable g ∧ z ≤ g}
  let I := fun g : A ↦ ∫⁻ s, g.val s ∂ν
  have ne : (range I).Nonempty := ⟨_, ⟨⟨fun _ ↦ ⊤,measurable_const,fun _ ↦ le_top⟩,rfl⟩⟩
  obtain ⟨u,_,lim,mem⟩ := exists_seq_tendsto_sInf ne (OrderBot.bddBelow _)
  choose v hv using mem
  let g := fun s ↦ ⨅ n, (v n).val s
  have mg : Measurable g := Measurable.iInf fun n ↦ (v n).property.1
  have dom : z ≤ g := fun s ↦ le_iInf fun n ↦ (v n).property.2 s
  refine ⟨g,mg,dom,le_antisymm ?_ (iInf_le I ⟨g,mg,dom⟩)⟩
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds lim fun n ↦
    (lintegral_mono (fun s ↦ iInf_le (fun j ↦ (v j).val s) n)).trans_eq (hv n)

/-- A jointly measurable term plus a possibly nonmeasurable sample-only term admits a
common measurable majorant whose conditional mean is the desired sum on every fiber. -/
theorem majorant (ν : Measure S) (F : T × S → ℝ≥0∞) (mF : Measurable F) (z : S → ℝ≥0∞) :
    ∃ W : T × S → ℝ≥0∞, Measurable W ∧ (∀ w, F w + z w.2 ≤ W w) ∧
      ∀ t, ∫⁻ s, W (t,s) ∂ν = (∫⁻ s, F (t,s) ∂ν) + outerMean ν z := by
  obtain ⟨g,mg,dom,eqn⟩ := attained ν z
  exact ⟨fun w ↦ F w + g w.2, mF.add (mg.comp measurable_snd),fun w ↦ by dsimp; gcongr; apply dom,
    fun t ↦ by
      change (∫⁻ s, F (t,s) + g s ∂ν) = _
      rw [lintegral_add_right _ mg,eqn]⟩

/-- Conditional Markov on the training sets where the four-term bound is small. The
score and the proposed upper bound may both be nonmeasurable. -/
theorem joint_bound (μ : Measure T) (ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Z W : T × S → ℝ≥0∞) (mW : Measurable W) (dom : Z ≤ W) (B : T → ℝ≥0∞)
    (hb : ∀ t, ∫⁻ s, W (t,s) ∂ν ≤ B t) {e : ℝ≥0∞} (ep : e ≠ 0) (ef : e ≠ ⊤) (b : ℝ≥0∞) :
    (μ.prod ν) {w | e ≤ Z w} ≤ μ {t | b ≤ B t} + b/e := by
  let G := {t | (∫⁻ s, W (t,s) ∂ν) ≤ b}
  have mg : MeasurableSet G := measurableSet_le mW.lintegral_prod_right' measurable_const
  let H := (G ×ˢ (univ : Set S)) ∩ {w | e ≤ W w}
  have mh : MeasurableSet H := (mg.prod MeasurableSet.univ).inter (measurableSet_le measurable_const mW)
  have hH : (μ.prod ν) H ≤ b/e := by
    rw [Measure.prod_apply mh]
    calc _ ≤ ∫⁻ _ : T, b/e ∂μ := lintegral_mono fun t ↦ by
           by_cases ht : t ∈ G
           · have eqn : Prod.mk t ⁻¹' H = {s | e ≤ W (t,s)} := by ext; simp [H,ht]
             rw [eqn]
             exact (meas_ge_le_lintegral_div (mW.comp measurable_prodMk_left).aemeasurable ep ef).trans
               (by change (∫⁻ s, W (t,s) ∂ν) / e ≤ b/e; gcongr; exact ht)
           · simp [H,Set.preimage_inter,ht]
         _ = _ := by simp
  have sub : {w | e ≤ Z w} ⊆ ({t | b ≤ B t} ×ˢ (univ : Set S)) ∪ H := by
    intro w hw
    by_cases h : w.1 ∈ G
    · exact Or.inr ⟨⟨h,mem_univ _⟩,hw.trans (dom w)⟩
    · exact Or.inl ⟨(le_of_not_ge h).trans (hb _), mem_univ _⟩
  apply (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  simpa using add_le_add (le_refl ((μ.prod ν) ({t | b ≤ B t} ×ˢ (univ : Set S)))) hH

/-- Vanishing of a conditional bound in outer probability implies joint outer convergence
even when the conditional bounds have no uniformly integrable envelope. -/
theorem joint_limit {T S : ℕ → Type*} [∀ j, MeasurableSpace (T j)] [∀ j, MeasurableSpace (S j)]
    (μ : ∀ j, Measure (T j)) (ν : ∀ j, Measure (S j)) [∀ j, IsProbabilityMeasure (μ j)]
    [∀ j, IsProbabilityMeasure (ν j)] (Z : ∀ j, T j × S j → ℝ≥0∞) (B : ∀ j, T j → ℝ≥0∞)
    (maj : ∀ j, ∃ W : T j × S j → ℝ≥0∞, Measurable W ∧ Z j ≤ W ∧
      ∀ t, ∫⁻ s, W (t,s) ∂ν j ≤ B j t)
    (van : ∀ b : ℝ, 0 < b → Tendsto (fun j ↦ (μ j).real {t | ENNReal.ofReal b ≤ B j t}) atTop (𝓝 0)) :
    ∀ e : ℝ, 0 < e → Tendsto (fun j ↦ ((μ j).prod (ν j)).real
      {w | ENNReal.ofReal e ≤ Z j w}) atTop (𝓝 0) := by
  intro e he
  apply tendsto_order.mpr
  refine ⟨fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg, ?_⟩
  intro d hd
  let b := d*e/2
  have bp : 0 < b := by dsimp [b]; positivity
  filter_upwards [(tendsto_order.mp (van b bp)).2 _ (half_pos hd)] with j hj
  obtain ⟨W,mW,dom,hb⟩ := maj j
  have h := joint_bound (μ j) (ν j) (Z j) W mW dom (B j) hb
    (ENNReal.ofReal_ne_zero_iff.mpr he) ENNReal.ofReal_ne_top (ENNReal.ofReal b)
  have fin : ENNReal.ofReal b / ENNReal.ofReal e ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_ne_zero_iff.mpr he)
  have le := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,fin⟩) h
  rw [ENNReal.toReal_add (measure_ne_top _ _) fin, ENNReal.toReal_div, ENNReal.toReal_ofReal bp.le,
    ENNReal.toReal_ofReal he.le] at le
  change _ ≤ (μ j).real _ + b/e at le
  have eqn : b/e = d/2 := by dsimp [b]; field_simp
  rw [eqn] at le
  exact le.trans_lt (by linarith [hj])

/-- A training-only event has exactly the same outer probability under the joint experiment. -/
theorem training_event (μ : Measure T) (ν : Measure S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (B : T → ℝ≥0∞) (b : ℝ≥0∞) :
    (μ.prod ν).real {w | b ≤ B w.1} = μ.real {t | b ≤ B t} := by
  have eqn : {w : T × S | b ≤ B w.1} = {t | b ≤ B t} ×ˢ (univ : Set S) := by ext w; simp
  simp [eqn,Measure.real]

end Camel.OuterTraining
