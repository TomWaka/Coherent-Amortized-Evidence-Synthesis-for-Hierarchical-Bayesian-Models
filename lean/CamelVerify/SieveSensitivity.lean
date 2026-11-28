module

public import CamelVerify.ParameterCover
public import CamelVerify.RadialProjection

/-! Sensitivity and internal entropy of sparse, tied-weight Deep Sets graphs. -/

@[expose] public section

open Real
namespace Camel.SieveSensitivity
open ParameterCover ClusterExperiment DeepSets

/-- One trainable scalar or a fixed bounded coefficient. -/
inductive Weight (P : ℕ)
  | train (j : Fin P)
  | fixed (c : Set.Icc (-2 : ℝ) 2)

def Weight.value {P} (w : Weight P) (θ : Cube P) : ℝ :=
  match w with
  | .train j => θ j
  | .fixed c => c

private theorem weight_bound {P} (w : Weight P) (x y : Cube P) :
    |w.value x| ≤ 2 ∧ |w.value x - w.value y| ≤ dist x y := by
  cases w with
  | train j => exact ⟨abs_le.mpr (x j).property, dist_le_pi_dist x y j⟩
  | fixed c => exact ⟨abs_le.mpr c.property, by simp [Weight.value]⟩

/-- A bias uses the fixed source one. Structural zeros require no slots. -/
structure Slot (P : ℕ) (V : Type*) where
  weight : Weight P
  source : Option V

structure Node (P : ℕ) (V : Type*) where
  output : V
  relu : Bool
  slots : List (Slot P V)

variable {P : ℕ} {V : Type*}

def Slot.input (s : Slot P V) (x : V → ℝ) : ℝ := s.source.elim 1 x

noncomputable def total (l : List (Slot P V)) (θ : Cube P) (x : V → ℝ) :=
  (l.map fun s ↦ s.weight.value θ * s.input x).sum

noncomputable def step (v : Node P V) (θ : Cube P) (x : V → ℝ) : V → ℝ := by
  classical exact Function.update x v.output (act v.relu (total v.slots θ x))

/-- The list is a topological ordering of scalar affine/ReLU operations. Reusing a parameter
index implements weight tying even across separate copies of a subnetwork. -/
noncomputable def evaluate (nodes : List (Node P V)) (θ : Cube P) (x : V → ℝ) :=
  nodes.foldl (fun y v ↦ step v θ y) x

def slots (nodes : List (Node P V)) := (nodes.map fun v ↦ v.slots.length).sum

private def Bounds (A u : ℝ) (x y : V → ℝ) := ∀ i, |x i| ≤ A ∧ |x i - y i| ≤ A * u

private theorem affine (l : List (Slot P V)) (θ θ' : Cube P) (x y : V → ℝ) {A : ℝ}
    (hA : 1 ≤ A) (h : Bounds A (dist θ θ') x y) :
    |total l θ x| ≤ l.length * (2 * A) ∧
    |total l θ x - total l θ' y| ≤ l.length * (3 * A * dist θ θ') := by
  have u : 0 ≤ dist θ θ' := dist_nonneg
  have ha : 0 ≤ A := by linarith
  induction l with
  | nil => simp [total]
  | cons s l ih =>
    have inp : |s.input x| ≤ A ∧ |s.input x - s.input y| ≤ A * dist θ θ' := by
      cases e : s.source with
      | none => simp [Slot.input, e, hA, mul_nonneg ha u]
      | some i => simpa [Slot.input, e] using h i
    have w := weight_bound s.weight θ θ'
    have w' := (weight_bound s.weight θ' θ).1
    let a := s.weight.value θ * s.input x
    let b := s.weight.value θ' * s.input y
    have size : |a| ≤ 2 * A := by
      dsimp [a]; rw [abs_mul]; gcongr <;> first | exact w.1 | exact inp.1
    have dif : |a - b| ≤ 3 * A * dist θ θ' := by
      have eqn : a-b = (s.weight.value θ - s.weight.value θ') * s.input x +
          s.weight.value θ' * (s.input x - s.input y) := by dsimp [a,b]; ring
      rw [eqn]
      apply (abs_add_le ..).trans
      simp only [abs_mul]
      calc _ ≤ dist θ θ' * A + 2 * (A * dist θ θ') := by
              gcongr <;> first | exact w.2 | exact inp.1 | exact inp.2
           _ = _ := by ring
    change |a + total l θ x| ≤ _ ∧ |(a + total l θ x) - (b + total l θ' y)| ≤ _
    simp only [List.length_cons, Nat.cast_add_one]
    constructor
    · linarith [abs_add_le a (total l θ x), ih.1]
    · rw [show a + total l θ x - (b + total l θ' y) = (a-b) + (total l θ x-total l θ' y) by ring]
      linarith [abs_add_le (a-b) (total l θ x - total l θ' y), ih.2]

private theorem activation (b : Bool) (x y : ℝ) : |act b x| ≤ |x| ∧ |act b x-act b y| ≤ |x-y| := by
  cases b
  · simp [act]
  · have lc := (LipschitzWith.id (α := ℝ)).const_max 0
    have le (u v : ℝ) := lc.dist_le_mul u v
    simpa [act, Real.dist_eq] using And.intro (le x 0) (le x y)

private theorem next (v : Node P V) (θ θ' : Cube P) (x y : V → ℝ) {A : ℝ}
    (hA : 1 ≤ A) (h : Bounds A (dist θ θ') x y) :
    Bounds (A * exp (3 * v.slots.length)) (dist θ θ') (step v θ x) (step v θ' y) := by
  classical
  have a := affine v.slots θ θ' x y hA h
  have b := activation v.relu (total v.slots θ x) (total v.slots θ' y)
  have pos : 0 ≤ A := by linarith
  have large : 3 * (v.slots.length : ℝ) ≤ exp (3 * v.slots.length) := by
    linarith [Real.add_one_le_exp (3 * v.slots.length)]
  have big : A ≤ A * exp (3 * v.slots.length) :=
    le_mul_of_one_le_right pos (Real.one_le_exp (by positivity))
  intro j
  by_cases eqn : j = v.output
  · subst j
    simp only [step, Function.update_self]
    refine ⟨b.1.trans (a.1.trans ?_), b.2.trans (a.2.trans ?_)⟩
    · nlinarith [mul_le_mul_of_nonneg_left large pos,
        mul_nonneg pos (Nat.cast_nonneg v.slots.length)]
    · calc _ = (A * (3 * v.slots.length)) * dist θ θ' := by ring
           _ ≤ _ := by gcongr
  · simp only [step, Function.update_of_ne eqn]
    exact ⟨(h j).1.trans big, (h j).2.trans (mul_le_mul_of_nonneg_right big dist_nonneg)⟩

/-- Sensitivity grows exponentially in the total number of actual scalar slots, including
biases. The bound allows arbitrary fan-in, skip connections and bounded fixed weights. -/
theorem graph_bounds (nodes : List (Node P V)) (θ θ' : Cube P) (x y : V → ℝ) {A : ℝ}
    (hA : 1 ≤ A) (h : ∀ j, |x j| ≤ A ∧ |x j-y j| ≤ A * dist θ θ') :
    ∀ j, |evaluate nodes θ x j| ≤ A * exp (3 * slots nodes) ∧
      |evaluate nodes θ x j - evaluate nodes θ' y j| ≤ A * exp (3 * slots nodes) * dist θ θ' := by
  induction nodes generalizing A x y with
  | nil => simpa [evaluate,slots] using h
  | cons v nodes ih =>
    have lower : 1 ≤ A * exp (3 * v.slots.length) := hA.trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity)))
    have rest := ih (step v θ x) (step v θ' y) lower (next v θ θ' x y hA h)
    simpa [evaluate, slots, mul_add, exp_add, mul_assoc] using rest

variable {U W D : Type*} {n K : ℕ}

/-- Token evaluation is shared across all padded rows. The readout starts with the fixed
sum at each pooled register, including zero registers for any unused inputs. -/
noncomputable def sieve (token : List (Node P U)) (readout : List (Node P W))
    (input : D → Fin n → U → ℝ) (pool : W → Option U) (out : Fin K → W) (R : ℝ)
    (θ : Cube P) (d : D) : Coeff K :=
  let pooled := fun j ↦ (pool j).elim 0 (fun i ↦ ∑ k, evaluate token θ (input d k) i)
  radial R (WithLp.toLp 2 (fun j ↦ evaluate readout θ pooled (out j)))

/-- The all-radii entropy inequality for the two fixed sparse graphs, including shared token
weights, the actual row sum, vector readout and the final radial projection. -/
theorem sieve_entropy (token : List (Node P U)) (readout : List (Node P W))
    (input : D → Fin n → U → ℝ) (unit : ∀ d k j, |input d k j| ≤ 1)
    (pool : W → Option U) (out : Fin K → W) (R T δ : ℝ) (hR : 0 ≤ R) (hT : 1 ≤ T)
    (hd : 0 < δ) (hP : 1 ≤ P) (hK : K ≤ P) {c : ℝ} (hc : 0 ≤ c)
    (count : (slots token + slots readout : ℕ) ≤ c * (P : ℝ)) :
    atCover (sieve token readout input pool out R) δ (fun m ↦ log m) ≤
      ((3*c+n+3) * (P : ℝ)^2 * log (exp 1 + P*(T+1)/δ) : ℝ) := by
  rw [show 3*c+(n:ℝ)+3 = 3*c+n+1+2 by ring]
  apply ParameterCover.entropy _ hP (C := 3*c+n+1) (by positivity) hT hd
  intro θ θ' d
  let E := exp (3 * slots token)
  let A := ((n : ℝ) + 1) * E
  have hz (k : Fin n) := graph_bounds token θ θ' (input d k) (input d k) (A := 1) le_rfl
    (fun j ↦ ⟨unit d k j, by simp⟩)
  let pooled := fun (x : Cube P) (j : W) ↦ (pool j).elim 0 (fun i ↦ ∑ k, evaluate token x (input d k) i)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hA : 1 ≤ A := by
    dsimp [A]; nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (zero_le_one.trans hE)]
  have ph (j) : |pooled θ j| ≤ A ∧ |pooled θ j - pooled θ' j| ≤ A * dist θ θ' := by
    cases eqn : pool j with
    | none => simp [pooled,eqn,A,E, mul_nonneg (show 0 ≤ A by linarith) dist_nonneg]; positivity
    | some i =>
      simp only [pooled,eqn,Option.elim_some,← Finset.sum_sub_distrib]
      constructor
      · apply (Finset.abs_sum_le_sum_abs ..).trans
        calc _ ≤ ∑ _ : Fin n, E := Finset.sum_le_sum fun k _ ↦ by simpa [E] using (hz k i).1
             _ ≤ A := by simp [A]; nlinarith
      · apply (Finset.abs_sum_le_sum_abs ..).trans
        calc _ ≤ ∑ _ : Fin n, E * dist θ θ' := Finset.sum_le_sum fun k _ ↦ by simpa [E] using (hz k i).2
             _ ≤ A * dist θ θ' := by simp [A]; nlinarith [mul_nonneg (by linarith : 0 ≤ E) (dist_nonneg (x := θ) (y := θ'))]
  let raw := fun (x : Cube P) ↦ WithLp.toLp 2 (fun j ↦ evaluate readout x (pooled x) (out j))
  have hb := graph_bounds readout θ θ' _ _ hA ph
  let H := A * exp (3 * slots readout) * dist θ θ'
  have hpH : 0 ≤ H := by dsimp [H]; positivity
  have sq : ‖(raw θ - raw θ' : Coeff K)‖^2 ≤ K * H^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc _ ≤ ∑ _ : Fin K, H^2 := Finset.sum_le_sum fun j _ ↦ by
              simpa [raw] using pow_le_pow_left₀ (abs_nonneg _) (hb (out j)).2 2
         _ = _ := by simp
  have vec : ‖(raw θ - raw θ' : Coeff K)‖ ≤ sqrt K * H := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) hpH)).mp
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact sq
  have hk' : (K : ℝ) ≤ P := by exact_mod_cast hK
  have hp' : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have sqrtK : sqrt K ≤ exp P := by
    apply le_trans _ (Real.add_one_le_exp P)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg K : 0 ≤ (K:ℝ)), sq_nonneg (sqrt K - 1)]
  have np : (n : ℝ) + 1 ≤ exp ((n : ℝ)*P) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (sub_nonneg.mpr hp')]
  have slotcmp : (3 : ℝ) * slots token + 3 * slots readout ≤ 3*c*P := by
    push_cast at count; linarith
  have const : sqrt K * (((n : ℝ)+1)*E*exp (3*slots readout)) ≤ exp ((3*c+n+1)*P) := by
    calc _ ≤ exp P * (exp ((n : ℝ)*P) * E * exp (3*slots readout)) := by gcongr
         _ = exp (P + n*P + (3*(slots token : ℝ) + 3*slots readout)) := by
              dsimp [E]; simp only [exp_add]; ring
         _ ≤ _ := by apply exp_le_exp.mpr; linarith
  have proj := (radial_nonexpansive (V := Coeff K) R hR).dist_le_mul (raw θ) (raw θ')
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at proj
  refine proj.trans (vec.trans ?_)
  dsimp [H,A]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right const (dist_nonneg (x := θ) (y := θ'))

/-- All scalar affine coefficients of one subgraph, in evaluation order. -/
def coefficients (nodes : List (Node P V)) : List (Weight P) :=
  nodes.flatMap (fun v ↦ v.slots.map Slot.weight)

private theorem coefficients_length (nodes : List (Node P V)) :
    (coefficients nodes).length = slots nodes := by
  induction nodes with
  | nil => rfl
  | cons v vs ih => simpa [coefficients,slots] using congrArg (v.slots.length + ·) ih

/-- Under the manuscript's scalar coefficient convention each free affine slot in the two
fixed subgraphs is indexed once. Token copies and fixed summation already belong to `sieve`.
Unused parameter indices are allowed. -/
theorem parameterized_entropy (token : List (Node P U)) (readout : List (Node P W))
    (input : D → Fin n → U → ℝ) (unit : ∀ d k j, |input d k j| ≤ 1)
    (pool : W → Option U) (out : Fin K → W) (R T δ : ℝ) (hR : 0 ≤ R)
    (hT : 1 ≤ T) (hd : 0 < δ) (hP : 1 ≤ P) (hK : K ≤ P)
    (numbering : ∃ indices : List (Fin P), indices.Nodup ∧
      indices.map Weight.train = coefficients token ++ coefficients readout) :
    atCover (sieve token readout input pool out R) δ (fun m ↦ log m) ≤
      (((n : ℝ)+6) * (P : ℝ)^2 * log (exp 1 + P*(T+1)/δ) : ℝ) := by
  obtain ⟨indices,distinct,equal⟩ := numbering
  have len := congrArg List.length equal
  simp only [List.length_map,List.length_append,coefficients_length] at len
  have count : slots token + slots readout ≤ P := by
    rw [← len]
    simpa using distinct.length_le_card
  have realCount : ((slots token + slots readout : ℕ) : ℝ) ≤ 1 * (P : ℝ) := by
    rw [one_mul]; exact_mod_cast count
  rw [show (n : ℝ)+6 = 3*1+n+3 by ring]
  exact sieve_entropy token readout input unit pool out R T δ hR hT hd hP hK zero_le_one realCount

end Camel.SieveSensitivity
