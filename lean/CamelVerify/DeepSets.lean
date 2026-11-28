module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

/-! Level scaling of affine/ReLU graphs and exact output restoration. -/

@[expose] public section

open Real
open scoped BigOperators

namespace Camel.DeepSets

/-- Finite DAG with a level grading; active incoming edges describe structural sparsity.
Input values are passed separately. The activation flag permits affine outputs. -/
structure Graph (N : Type*) where
  level : N → ℕ
  parents : N → Finset N
  raises : ∀ v u, u ∈ parents v → level u < level v
  relu : N → Bool
  weight : N → N → ℝ
  bias : N → ℝ

noncomputable def act (relu : Bool) (x : ℝ) : ℝ := if relu then max 0 x else x

private theorem act_scale {c : ℝ} (hc : 0 ≤ c) (b : Bool) (x : ℝ) :
    act b (c*x) = c * act b x := by
  cases b <;> simp [act, mul_max_of_nonneg _ _ hc]

noncomputable def Graph.eval {N : Type*} (G : Graph N) (input : N → ℝ) (v : N) : ℝ :=
  if G.level v = 0 then input v
  else act (G.relu v) (G.bias v + ∑ u ∈ (G.parents v).attach,
    G.weight v u.val * G.eval input u.val)
termination_by G.level v
decreasing_by exact G.raises v _ u.property

noncomputable def Graph.scaled {N : Type*} (G : Graph N) (W : ℝ) : Graph N :=
  { G with weight := fun v u ↦ G.weight v u * W^(G.level u) / W^(G.level v),
           bias := fun v ↦ G.bias v / W^(G.level v) }

theorem scale_graph {N : Type*} (G : Graph N) (input : N → ℝ) {W : ℝ} (hw : 1 ≤ W) (v : N) :
    (G.scaled W).eval input v = (W^(G.level v))⁻¹ * G.eval input v := by
  have hp : 0 < W := by linarith
  rw [Graph.eval.eq_1, Graph.eval.eq_1 (G := G)]
  change (if G.level v = 0 then _ else _) = _
  split_ifs with hz
  · simp [hz]
  · rw [← act_scale (inv_nonneg.mpr (pow_nonneg hp.le _)), mul_add, Finset.mul_sum]
    congr 1
    dsimp only [Graph.scaled]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro u _
      change _ * (G.scaled W).eval input u.val = _
      rw [scale_graph G input hw u.val]
      field_simp [hp.ne']
termination_by G.level v
decreasing_by exact G.raises v _ u.property

theorem scaled_bounds {N : Type*} (G : Graph N) {W : ℝ} (hw : 1 ≤ W)
    (hweight : ∀ v u, u ∈ G.parents v → |G.weight v u| ≤ W) (hbias : ∀ v, |G.bias v| ≤ W)
    (v : N) (hv : 0 < G.level v) :
    |(G.scaled W).bias v| ≤ 1 ∧ ∀ u ∈ G.parents v, |(G.scaled W).weight v u| ≤ 1 := by
  have hp : 0 < W := by linarith
  have powMono := pow_right_mono₀ hw
  constructor
  · rw [Graph.scaled, abs_div, abs_of_pos (pow_pos hp _), div_le_one (pow_pos hp _)]
    exact (hbias v).trans (by simpa using powMono (show 1 ≤ G.level v by omega))
  · intro u hu
    have h := G.raises v u hu
    rw [Graph.scaled, abs_div, abs_mul, abs_of_pos (pow_pos hp _), abs_of_pos (pow_pos hp _),
      div_le_one (pow_pos hp _)]
    calc _ ≤ W * W ^ G.level u := by gcongr; exact hweight _ _ hu
      _ = W ^ (G.level u+1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := powMono h

theorem sign_recombine (y β : ℝ) (a : ℕ) :
    β * (2^a * max 0 y - 2^a * max 0 (-y)) = (2^a * β) * y := by
  rcases le_total 0 y with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem integer_hat (c t : ℤ) :
    max 0 (1 - |(t:ℝ) - (c:ℝ)|) = if t=c then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have hi : 1 ≤ |t - c| := by
      have := abs_pos.mpr (sub_ne_zero.mpr h)
      omega
    have hr : (1:ℝ) ≤ |(t:ℝ) - (c:ℝ)| := by exact_mod_cast hi
    exact max_eq_left (by linarith)

/-- Dyadic restoration uses one scalar in [1,2) after the doubling layers. -/
theorem dyadic_factor {W : ℝ} (hW : 1 ≤ W) (L : ℕ) :
    let a := ⌊(L : ℝ) * logb 2 W⌋₊
    ∃ β : ℝ, 1 ≤ β ∧ β < 2 ∧ (2 : ℝ)^a * β = W^L := by
  intro a
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hp := pow_pos hw L
  have hf : (a : ℝ) ≤ logb 2 (W^L) := by
    rw [logb_pow]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hW))
  have hg : logb 2 (W^L) < ((a+1 : ℕ) : ℝ) := by
    rw [logb_pow, Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  have h₁ : (2:ℝ)^a ≤ W^L := by
    simpa using (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) hp).mp hf
  have h₂ : W^L < (2:ℝ)^(a+1) := by
    simpa only [Real.rpow_natCast] using (logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) hp).mp hg
  refine ⟨W^L / 2^a, (one_le_div (by positivity)).2 h₁, (div_lt_iff₀ (by positivity)).2 ?_, ?_⟩
  · simpa [pow_succ, mul_comm] using h₂
  · field_simp

/-- One rail of the appended network, evaluated by its actual ReLU recursion. -/
noncomputable def rail (y : ℝ) : ℕ → ℝ
  | 0 => max 0 y
  | n+1 => max 0 (2 * rail y n)

theorem rail_eq (y : ℝ) (n : ℕ) : rail y n = 2^n * max 0 y := by
  induction n with
  | zero => simp [rail]
  | succ n ih =>
    rw [rail, ih, max_eq_right (by positivity), pow_succ]
    ring

theorem compiled_output {N : Type*} (G : Graph N) (input : N → ℝ) {W : ℝ} (hw : 1 ≤ W)
    (L : ℕ) :
    let a := ⌊(L : ℝ) * logb 2 W⌋₊
    ∃ β : ℝ, 1 ≤ β ∧ β < 2 ∧ ∀ v, G.level v = L →
      β * (rail ((G.scaled W).eval input v) a - rail (-((G.scaled W).eval input v)) a) =
        G.eval input v := by
  intro a
  obtain ⟨β, hβ, hβ', hb⟩ := dyadic_factor hw L
  refine ⟨β, hβ, hβ', fun v hv ↦ ?_⟩
  rw [rail_eq, rail_eq, sign_recombine, hb, scale_graph G input hw, hv]
  field_simp [show W ≠ 0 by linarith]

/-- One sparse affine edge per output and per appended layer, with structural zero biases. -/
structure OutputChain (N : Type*) (k : ℕ) where
  base : Graph N
  output : Fin k → N
  layers : List (Fin k → ℝ)

noncomputable def OutputChain.eval {N : Type*} {k : ℕ} (net : OutputChain N k)
    (input : N → ℝ) (i : Fin k) : ℝ :=
  net.layers.foldl (fun y coeff ↦ coeff i * y) (net.base.eval input (net.output i))

/-- Each noninput predecessor contributes an affine edge. A zero bias can be omitted. -/
noncomputable def Graph.count {N : Type*} [Fintype N] (G : Graph N) : ℕ :=
  ∑ v, if G.level v = 0 then 0 else (G.parents v).card + if G.bias v = 0 then 0 else 1

noncomputable def OutputChain.count {N : Type*} [Fintype N] {k : ℕ} (net : OutputChain N k) : ℕ :=
  net.base.count + k * net.layers.length

private theorem doubling_chain {k : ℕ} (a : ℕ) (i : Fin k) (y : ℝ) :
    (List.replicate a (fun _ : Fin k ↦ (2:ℝ))).foldl (fun x coeff ↦ coeff i * x) y = 2^a * y := by
  induction a generalizing y with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, pow_succ]
    ring

/-- Original coefficient budgets allow more counted slots (including structural padding).
All appended nodes are affine as expressly permitted in the equivalent graph. -/
theorem bounded_weight_compilation {N : Type*} [Fintype N] {k L P : ℕ}
    (G : Graph N) (output : Fin k → N) (hle : ∀ v, G.level v ≤ L) (ho : ∀ i, G.level (output i) = L)
    (hP : G.count ≤ P) {W : ℝ} (hW : 1 ≤ W)
    (hw : ∀ v u, u ∈ G.parents v → |G.weight v u| ≤ W) (hb : ∀ v, |G.bias v| ≤ W) :
    let a := ⌊(L : ℝ) * logb 2 W⌋₊
    ∃ net : OutputChain N k,
      (∀ input i, net.eval input i = G.eval input (output i)) ∧
      (∀ v, 0 < net.base.level v → |net.base.bias v| ≤ 2 ∧
        ∀ u ∈ net.base.parents v, |net.base.weight v u| ≤ 2) ∧
      (∀ row ∈ net.layers, ∀ i, |row i| ≤ 2) ∧
      net.count ≤ P + 2*k*(a+2) ∧
      (∀ v, net.base.level v ≤ L) ∧ L + net.layers.length ≤ L + a + 2 := by
  intro a
  obtain ⟨β, hβ, hβ', hfac⟩ := dyadic_factor hW L
  let doubles := List.replicate a (fun _ : Fin k ↦ (2:ℝ))
  let net : OutputChain N k := ⟨G.scaled W, output, doubles ++ [fun _ ↦ β]⟩
  have hp : W ≠ 0 := by linarith
  have hcnt : (G.scaled W).count = G.count := by
    unfold Graph.count
    apply Finset.sum_congr rfl
    intro v _
    simp [Graph.scaled, hp]
  refine ⟨net, ?_, ?_, ?_, ?_, hle, ?_⟩
  · intro input i
    change (doubles ++ [fun _ : Fin k ↦ β]).foldl _ _ = _
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, doubling_chain,
      scale_graph G input hW, ho]
    change β * (2^a * ((W^L)⁻¹ * _)) = _
    rw [← mul_assoc β, mul_comm β, hfac]
    field_simp
    rfl
  · intro v hv
    obtain ⟨h₁, h₂⟩ := scaled_bounds G hW hw hb v hv
    exact ⟨h₁.trans (by norm_num), fun u hu ↦ (h₂ u hu).trans (by norm_num)⟩
  · intro row hrow i
    change row ∈ doubles ++ [fun _ : Fin k ↦ β] at hrow
    rcases List.mem_append.mp hrow with h | h
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      norm_num
    · simpa [List.mem_singleton.mp h, abs_of_nonneg (by linarith : 0 ≤ β)] using hβ'.le
  · simp only [net, OutputChain.count, hcnt, List.length_append, doubles, List.length_replicate,
      List.length_singleton]
    nlinarith
  · simp [net, doubles]
    omega

end Camel.DeepSets
