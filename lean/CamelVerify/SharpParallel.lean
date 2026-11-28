module

public import CamelVerify.DeepSets
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Fully connected scalar affine/ReLU branches and their sparse parallel composition.
An affine output has one bias slot and one slot for every input edge. -/

@[expose] public section
namespace Camel.SharpParallel
open Real

/-- Hidden layers use ReLU. The last layer is affine. A bias has address `none`. -/
def Slots (i : ℕ) : List ℕ → ℕ → Type
  | [], o => Fin o × Option (Fin i)
  | h :: hs, o => (Fin h × Option (Fin i)) ⊕ Slots h hs o

instance finiteSlots (i : ℕ) (hs : List ℕ) (o : ℕ) : Fintype (Slots i hs o) := by
  induction hs generalizing i with
  | nil => exact inferInstanceAs (Fintype (Fin o × Option (Fin i)))
  | cons h hs ih =>
    letI := ih h
    exact inferInstanceAs (Fintype ((Fin h × Option (Fin i)) ⊕ Slots h hs o))

def count (i : ℕ) : List ℕ → ℕ → ℕ
  | [], o => o*(i+1)
  | h :: hs, o => h*(i+1) + count h hs o

theorem card_slots (i o : ℕ) (hs : List ℕ) : Fintype.card (Slots i hs o) = count i hs o := by
  induction hs generalizing i with
  | nil =>
    calc _ = Fintype.card (Fin o × Option (Fin i)) := Fintype.card_congr (Equiv.refl _)
         _ = _ := by simp [count]
  | cons h hs ih =>
    calc _ = Fintype.card ((Fin h × Option (Fin i)) ⊕ Slots h hs o) :=
           Fintype.card_congr (Equiv.refl _)
         _ = _ := by simp [count,ih]

noncomputable def affine {a b : ℕ} (w : Fin b × Option (Fin a) → ℝ)
    (x : Fin a → ℝ) (j : Fin b) := w (j,none) + ∑ i, w (j,some i)*x i

noncomputable def eval {i : ℕ} : (hs : List ℕ) → {o : ℕ} → (Slots i hs o → ℝ) →
    (Fin i → ℝ) → Fin o → ℝ
  | [], _, w, x => affine w x
  | _ :: hs, _, w, x => eval hs (fun j ↦ w (.inr j))
      (fun u ↦ max 0 (affine (fun j ↦ w (.inl j)) x u))

/-- Absorb an arbitrary output multiplier in the existing affine weights AND biases. -/
noncomputable def scaleLast {i : ℕ} : (hs : List ℕ) → {o : ℕ} → ℝ →
    (Slots i hs o → ℝ) → Slots i hs o → ℝ
  | [], _, L, w => fun j ↦ L*w j
  | _ :: hs, _, L, w => Sum.elim (fun j ↦ w (.inl j)) (scaleLast hs L (fun j ↦ w (.inr j)))

theorem eval_scale {i o : ℕ} (hs : List ℕ) (L : ℝ) (w : Slots i hs o → ℝ)
    (x : Fin i → ℝ) (j : Fin o) : eval hs (scaleLast hs L w) x j = L*eval hs w x j := by
  induction hs generalizing i with
  | nil => simp [eval,scaleLast,affine,mul_add,Finset.mul_sum,mul_assoc]
  | cons h hs ih => apply ih

private noncomputable def identityWeights {u : ℕ} (j : Fin u × Option (Fin u)) : ℝ :=
  if j.2 = some j.1 then 1 else 0

private theorem affine_id {u : ℕ} (x : Fin u → ℝ) (j : Fin u) :
    affine identityWeights x j = x j := by classical simp [affine, identityWeights]

/-- Insert identity ReLU layers on nonnegative hidden activations. This permits
coordinate readouts with different terminal depths in the scalar existence theorem. -/
theorem pad_hidden {u o : ℕ} (hs : List ℕ) (t : ℕ) (w : Slots u hs o → ℝ) :
    ∃ w' : Slots u (List.replicate t u ++ hs) o → ℝ,
      ∀ x : Fin u → ℝ, (∀ i, 0 ≤ x i) → eval _ w' x = eval _ w x := by
  induction t with
  | zero => exact ⟨w,fun _ _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨v,hv⟩ := ih
    simp only [List.replicate_succ,List.cons_append]
    refine ⟨Sum.elim identityWeights v,fun x hx ↦ ?_⟩
    simpa [eval,Sum.elim_inl,Sum.elim_inr,affine_id,max_eq_right (hx _)] using hv x hx

/-- Pad after the first hidden layer, even when the pooled input has signed coordinates. -/
theorem pad_readout {i u o : ℕ} (hs : List ℕ) (t : ℕ) (w : Slots i (u::hs) o → ℝ) :
    ∃ v : Slots i (u :: (List.replicate t u ++ hs)) o → ℝ, ∀ x, eval _ v x = eval _ w x := by
  obtain ⟨v,hv⟩ := pad_hidden hs t (fun j ↦ w (.inr j))
  exact ⟨Sum.elim (fun j ↦ w (.inl j)) v,fun x ↦ hv _ (fun _ ↦ le_max_left ..)⟩

/-- On fixed sparse blocks the trainable slot index is a disjoint union. Fixed
routing identifies the first input across blocks and slices the pooled vector. -/
abbrev ParallelSlots (d N K : ℕ) (hs : List ℕ) (rs : Fin K → List ℕ) :=
  (j : Fin K) × (Slots d hs N ⊕ Slots N (rs j) 1)

theorem parallel_count (d N K : ℕ) (hs : List ℕ) (rs : Fin K → List ℕ) :
    Fintype.card (ParallelSlots d N K hs rs) = ∑ j, (count d hs N + count N (rs j) 1) := by
  simp [ParallelSlots,Fintype.card_sigma,card_slots]

noncomputable def token {d N K : ℕ} {hs : List ℕ} {rs : Fin K → List ℕ}
    (w : ParallelSlots d N K hs rs → ℝ) (x : Fin d → ℝ) (b : Fin K × Fin N) :=
  eval hs (fun c ↦ w ⟨b.1,.inl c⟩) x b.2

noncomputable def readout {d N K : ℕ} {hs : List ℕ} {rs : Fin K → List ℕ}
    (w : ParallelSlots d N K hs rs → ℝ) (x : Fin K × Fin N → ℝ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun j ↦ eval (rs j) (fun c ↦ w ⟨j,.inr c⟩) (fun v ↦ x (j,v)) 0)

/-- Block-diagonal evaluation, row sharing and Euclidean error propagation for
the same trainable coefficient vector. Output rescaling adds no slots. -/
theorem parallel_approximation {d n N K : ℕ} (hK : 0 < K) (hs : List ℕ) (rs : Fin K → List ℕ)
    (φ : ∀ j : Fin K, Slots d hs N → ℝ) (ρ : ∀ j, Slots N (rs j) 1 → ℝ)
    (L ε : ℝ) (hε : 0 ≤ ε) (X : Set (Fin n → Fin d → ℝ))
    (a : (Fin n → Fin d → ℝ) → EuclideanSpace ℝ (Fin K))
    (acc : ∀ j z, z ∈ X → |L * eval (rs j) (ρ j) (∑ i, eval hs (φ j) (z i)) 0 - a z j|
      ≤ ε / sqrt K) :
    ∃ w : ParallelSlots d N K hs rs → ℝ, ∀ z ∈ X,
      ‖readout w (∑ i, token w (z i)) - a z‖ ≤ ε := by
  let w : ParallelSlots d N K hs rs → ℝ := fun ⟨j,c⟩ ↦
    Sum.elim (φ j) (scaleLast (rs j) L (ρ j)) c
  refine ⟨w,fun z hz ↦ ?_⟩
  let err := readout w (∑ i, token w (z i)) - a z
  have he (j : Fin K) : |err j| ≤ ε / sqrt K := by
    have pooled (v : Fin N) :
        (∑ i, token w (z i)) (j,v) = (∑ i, eval hs (φ j) (z i)) v := by
      simp [Finset.sum_apply,token,w]
    change |eval (rs j) (scaleLast (rs j) L (ρ j))
      (fun v ↦ (∑ i, token w (z i)) (j,v)) 0 - a z j| ≤ ε / sqrt K
    rw [funext pooled,eval_scale]
    exact acc j z hz
  change ‖err‖ ≤ ε
  apply (sq_le_sq₀ (norm_nonneg _) hε).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc _ ≤ ∑ _ : Fin K, (ε / sqrt K)^2 := Finset.sum_le_sum fun j _ ↦ by
         simpa using pow_le_pow_left₀ (abs_nonneg _) (he j) 2
       _ = ε^2 := by
         have kp : (0:ℝ) < K := by exact_mod_cast hK
         simp [div_pow, sq_sqrt kp.le]; field_simp

end Camel.SharpParallel
