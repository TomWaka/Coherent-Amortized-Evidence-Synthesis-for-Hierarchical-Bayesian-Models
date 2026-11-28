module

public import CamelVerify.DeploymentRisk
public import CamelVerify.SieveSensitivity

/-! The finite-sample deployment inequality for fixed bounded Deep Sets graphs. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal
namespace Camel.GraphRisk
open ClusterExperiment ClusterConcentration SieveSensitivity ParameterCover

variable {D A U W : Type*} [MeasurableSpace D] [MeasurableSpace A] {K P n : ℕ}

private theorem measurable_eval (nodes : List (Node P U)) (θ : D → Cube P) (mθ : Measurable θ) (x : D → U → ℝ)
    (mx : ∀ u, Measurable (fun w ↦ x w u)) (u : U) :
    Measurable (fun w ↦ evaluate nodes (θ w) (x w) u) := by
  classical
  induction nodes generalizing x u with
  | nil => exact mx u
  | cons v nodes ih =>
    apply ih (fun w ↦ step v (θ w) (x w))
    intro j
    by_cases eqn : j = v.output
    · subst j
      simp only [step,Function.update_self,DeepSets.act]
      have sum (l : List (Slot P U)) : Measurable (fun w ↦ total l (θ w) (x w)) := by
        induction l with
        | nil => exact measurable_const
        | cons h t rest =>
          apply Measurable.add _ rest
          apply Measurable.mul
          · cases h.weight with
            | train i => exact measurable_subtype_coe.comp ((measurable_pi_apply i).comp mθ)
            | fixed c => exact measurable_const
          · cases a : h.source with
            | none => simp [Slot.input,a]
            | some i => simpa [Slot.input,a] using mx i
      split_ifs <;> fun_prop (disch := exact sum _)
    · simpa [step,Function.update_of_ne eqn] using mx j

/-- Feed both fitted weights and measured input data into a fixed graph. -/
theorem measurable_fitted_rule (token : List (Node P U)) (readout : List (Node P W))
    (input : D → Fin n → U → ℝ) (mi : ∀ i j, Measurable (fun d ↦ input d i j))
    (pool : W → Option U) (out : Fin K → W) (G : ℝ) (hg : 0 ≤ G) (θ : D → Cube P) (mθ : Measurable θ) :
    Measurable (fun w ↦ sieve token readout input pool out G (θ w) w) := by
  let z := fun (w : D) (j : W) ↦ (pool j).elim 0 (fun u ↦ ∑ i, evaluate token (θ w) (input w i) u)
  have mz (j : W) : Measurable (fun w ↦ z w j) := by
    cases h : pool j with
    | none => simp [z,h]
    | some u =>
      simpa [z,h] using Finset.measurable_fun_sum Finset.univ
        (fun i _ ↦ measurable_eval token θ mθ (fun w ↦ input w i) (mi i) u)
  apply (DeepSets.radial_nonexpansive (V := Coeff K) G hg).continuous.measurable.comp
  exact (PiLp.continuous_toLp _ _).measurable.comp (measurable_pi_iff.mpr
    fun j ↦ measurable_eval readout θ mθ z mz (out j))

theorem measurable_rule (token : List (Node P U)) (readout : List (Node P W))
    (input : D → Fin n → U → ℝ) (mi : ∀ i j, Measurable (fun d ↦ input d i j))
    (pool : W → Option U) (out : Fin K → W) (G : ℝ) (hg : 0 ≤ G) (θ : Cube P) :
    Measurable (sieve token readout input pool out G θ) :=
  measurable_fitted_rule token readout input mi pool out G hg (fun _ ↦ θ) measurable_const

/-- Equation (1868) for any of the stipulated fixed graphs containing the
bounded approximant. The tail is the actual, training-dependent loss of the fit. -/
theorem fixed_graph (P₀ : Measure D) [IsProbabilityMeasure P₀] (S : Set D)
    (ms : MeasurableSet S)
    (Q : Measure S) [IsProbabilityMeasure Q] (μ : Measure A) [IsProbabilityMeasure μ]
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (ac : cond P₀ S ≪ Q.map Subtype.val)
    (density : (cond P₀ S).rnDeriv (Q.map Subtype.val) ≤ᵐ[Q.map Subtype.val] fun _ ↦ ENNReal.ofReal Λ)
    {B Qp : ℕ} (hB : 0 < B) (hQ : 0 < Qp) (X : Fin K → A → ℝ) (mX : ∀ i, Measurable (X i))
    (y : S × A → ℝ) (my : Measurable y) (a : D → Coeff K) (ma : Measurable a)
    (oracleOn : ∀ z : S, a z.val = oracle μ X y z)
    (eig : ∀ i, (gram_hermitian μ X).eigenvalues i = 2)
    (token : List (Node P U)) (readout : List (Node P W)) (input : D → Fin n → U → ℝ)
    (mi : ∀ i j, Measurable (fun d ↦ input d i j)) (unit : ∀ z : S, ∀ i j, |input z.val i j| ≤ 1)
    (pool : W → Option U) (out : Fin K → W)
    (numbering : ∃ indices : List (Fin P), indices.Nodup ∧ indices.map Weight.train =
      coefficients token ++ coefficients readout)
    (hP : 1 ≤ P) (hK : K ≤ P) (T G H V ε : ℝ) (hT : 1 ≤ T) (hG : 0 ≤ G)
    (hH : 0 < H) (hV : 0 < V) (hVG : V*G ≤ H)
    (bx : ∀ z, ‖(toLp 2 (fun i ↦ X i z) : Coeff K)‖ ≤ V) (by' : ∀ w, |y w| ≤ H)
    (ba : ∀ z : S, ‖a z.val‖ ≤ G) (aL2 : MemLp a 2 P₀) :
    let f := sieve token readout input pool out G
    let fS := fun θ (z : S) ↦ f θ z.val
    (∃ θ, ∀ z : S, ‖f θ z.val - a z.val‖ ≤ ε) →
    ∀ fit : (Fin B → S × (Fin Qp → A)) → Cube P,
      (∀ s θ, empiricalLoss (lift (pred X (fS (fit s)))) (lift y) s ≤
        empiricalLoss (lift (pred X (fS θ))) (lift y) s) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      let ν := Measure.pi fun _ : Fin B ↦ Q.prod (Measure.pi fun _ : Fin Qp ↦ μ)
      ν.real {s | (64*((n:ℝ)+6))*Λ*(ε^2 + H^2/B*
          ((P:ℝ)^2 * log (exp 1+P*(T+1)*B*V/H) + log (2/δ)+1)) +
        (∫ w in Sᶜ, ‖f (fit s) w - a w‖^2 ∂P₀) < ∫ w, ‖f (fit s) w - a w‖^2 ∂P₀} ≤ δ := by
  intro f fS approx fit erm δ hδ hd ν
  classical
  let loss := fun θ (w : D) ↦ ‖f θ w-a w‖^2
  let R := fun θ ↦ ∫ z : S, loss θ z.val ∂Q
  let tail := fun θ ↦ ∫ w in Sᶜ, loss θ w ∂P₀
  let h := H/(B*V)
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have hh : 0 < h := div_pos hH (mul_pos hb hV)
  have mf (θ) := measurable_rule token readout input mi pool out G hG θ
  have clip (θ w) : ‖f θ w‖ ≤ G := DeepSets.radial_bound _ hG _
  have ml θ : Measurable (loss θ) := ((mf θ).sub ma).norm.pow_const 2
  have iQ θ : Integrable (fun z : S ↦ loss θ z.val) Q := by
    apply Integrable.of_bound ((ml θ).comp measurable_subtypeVal).aestronglyMeasurable ((G+G)^2)
    apply ae_of_all; intro z; change |‖f θ z.val - a z.val‖^2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (clip θ z.val) (ba z))) 2
  have transfer (θ) : (∫ w, loss θ w ∂P₀) ≤ Λ*R θ + tail θ := by
    have mfit : MemLp (f θ) 2 P₀ := MemLp.of_bound (mf θ).aestronglyMeasurable G (ae_of_all _ (clip θ))
    have iq := (integrable_map_measure (ml θ).aestronglyMeasurable measurable_subtypeVal.aemeasurable).mpr (iQ θ)
    by_cases ps : P₀ S = 0
    · have e := integral_add_compl ms (mfit.sub aL2).integrable_norm_pow'
      change (∫ w in S, loss θ w ∂P₀) + tail θ = ∫ w, loss θ w ∂P₀ at e
      rw [Measure.restrict_eq_zero.mpr ps, integral_zero_measure, zero_add] at e
      rw [← e]
      exact le_add_of_nonneg_left (mul_nonneg hΛ (integral_nonneg fun _ ↦ sq_nonneg _))
    have est := DeploymentRisk.real_risk_transfer P₀ (Q.map Subtype.val) ms ps ac Λ hΛ density (loss θ)
      (fun _ ↦ sq_nonneg _) (mfit.sub aL2).integrable_norm_pow' iq
    simpa [R,tail,integral_map measurable_subtypeVal.aemeasurable (ml θ).aestronglyMeasurable] using est
  obtain ⟨θ₀,ha⟩ := approx
  have best : (⨅ θ, R θ) ≤ ε^2 := by
    have below : BddBelow (range R) := ⟨0,by rintro _ ⟨θ,rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
    apply (ciInf_le below θ₀).trans
    calc _ ≤ ∫ _ : S, ε^2 ∂Q := integral_mono (iQ _) (integrable_const _)
          fun z ↦ pow_le_pow_left₀ (norm_nonneg _) (ha z) 2
         _ = ε^2 := by simp
  have entropy := parameterized_entropy token readout (fun (z : S) ↦ input z.val) unit pool out G T h hG hT hh hP hK numbering
  change atCover fS h (fun k ↦ log k) ≤ _ at entropy
  have ex : ∃ k, HasInternalNet fS h k := by
    by_contra hn
    rw [atCover,dite_eq_right hn] at entropy
    exact (WithTop.not_top_le_coe _) entropy
  obtain ⟨rep,cov⟩ := Nat.find_spec ex
  have positive : 0 < Nat.find ex := by obtain ⟨i,_⟩ := cov θ₀; exact Nat.zero_lt_of_lt i.isLt
  let : Nonempty (Fin (Nat.find ex)) := ⟨⟨0,positive⟩⟩
  simp only [atCover,dite_eq_left ex,WithTop.coe_le_coe] at entropy
  let k : ℝ := Nat.find ex
  have kp : 0 < k := by dsimp [k]; exact_mod_cast positive
  have ratio : P*(T+1)/h = P*(T+1)*B*V/H := by dsimp [h]; field_simp
  rw [ratio] at entropy
  let Dlog := (P:ℝ)^2*log (exp 1+P*(T+1)*B*V/H)
  rw [mul_assoc] at entropy
  change log k ≤ ((n:ℝ)+6)*Dlog at entropy
  have dpos : 0 ≤ Dlog := by
    apply mul_nonneg (sq_nonneg _) (log_nonneg _)
    have := one_le_exp (by norm_num : (0:ℝ)≤1); linarith [show 0 ≤ (P:ℝ)*(T+1)*B*V/H by positivity]
  have lpos : 0 ≤ log (2/δ) := log_nonneg ((one_le_div hδ).mpr (by linarith))
  have logs : log (2*k/δ) = log k + log (2/δ) := by
    rw [show 2*k/δ = k*(2/δ) by ring, log_mul kp.ne' (by positivity)]
  let : Nonempty (Cube P) := ⟨θ₀⟩
  have event := pairwise_clustered_oracle Q μ hB hQ X mX y my fS (fun θ ↦ (mf θ).comp measurable_subtypeVal)
    hH.le hV.le hVG bx by' (fun θ z ↦ clip θ z.val) (fun z ↦ oracleOn z ▸ ba z)
    (l:=2) (u:=2) (by norm_num) le_rfl (fun i ↦ ⟨(eig i).ge,(eig i).le⟩) rep cov fit erm hδ
  simp only [← oracleOn,Fintype.card_fin] at event
  apply (measureReal_mono (μ := ν) ?_).trans event
  intro s hs
  change _ < R (fit s)
  by_contra! good
  change R (fit s) ≤ 3*(2/2)*(⨅ θ, R θ) + 128*H^2/(2*B)*log (2*k/δ) + 48*H^2/(2*B) at good
  rw [logs] at good
  let c := (n:ℝ)+6
  have hc : 1 ≤ c := by dsimp [c]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hcoef : 0 ≤ H^2/(B:ℝ) := by positivity
  have bound : R (fit s) ≤ (64*c)*(ε^2+H^2/B*(Dlog+log (2/δ)+1)) := by
    calc _ ≤ 3*ε^2 + 64*(H^2/B)*(c*Dlog+log (2/δ))+24*(H^2/B) := by
           apply good.trans
           calc _ = 3*(⨅ θ,R θ)+64*(H^2/B)*(log k+log (2/δ))+24*(H^2/B) := by ring
                _ ≤ _ := by gcongr
         _ ≤ _ := by
           nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg ε),
             mul_nonneg hcoef (mul_nonneg (sub_nonneg.mpr hc) lpos),
             mul_nonneg hcoef (sub_nonneg.mpr hc),sq_nonneg ε]
  apply (not_lt_of_ge ((transfer (fit s)).trans (add_le_add (mul_le_mul_of_nonneg_left bound hΛ) le_rfl)))
  convert hs using 1 <;> dsimp [c,Dlog,loss,tail] <;> ring

end Camel.GraphRisk
