module
public import CamelVerify.CountedPhysicalSieve

/-! The measurable padded array for actual groups of variable observed size. -/
@[expose] public section
open Real Set MeasureTheory
namespace Camel.ObservedTokens
open CoefficientLikelihood CoefficientMap MaternScoreTail CountedPhysicalSieve

def mask (N k : ℕ) : Finset (Fin N) :=
  if h : k ≤ N then Finset.univ.map (Fin.castLEEmb h) else ∅

theorem mask_card {k N : ℕ} (h : k ≤ N) : (mask N k).card = k := by simp [mask,h]

noncomputable def wire {N p q : ℕ} (s : Finset (Fin N)) (a b : Fin q → ℝ) (B T : ℝ)
    (y : ℕ → ℝ) (X : ℕ → Fin p → ℝ) (l : ℕ → Fin q → ℝ) : Tokens N p q :=
  WithLp.toLp 2 fun (i,c) ↦ if hi : i ∈ s then
    let k := ((s.orderIsoOfFin rfl).symm ⟨i,hi⟩).val
    match c with
    | .inl _ => 1
    | .inr (.inl _) => (y k+T)/(2*T)
    | .inr (.inr (.inl j)) => (X k j+B)/(2*B)
    | .inr (.inr (.inr j)) => (l k j-a j)/(b j-a j)
  else 0

noncomputable def padded {k : ℕ} (v : Fin k → ℝ) (i : ℕ) := if h : i < k then v ⟨i,h⟩ else 0

noncomputable def data {N k p q : ℕ} (a b : Fin q → ℝ) (B T : ℝ)
    (l : Fin k → Parameter q) (Y : Parameter k) (X : Parameter p →L[ℝ] Parameter k) : Tokens N p q :=
  wire (mask N k) a b B T (padded fun i ↦ Y i)
    (fun i j ↦ padded (fun t ↦ X (EuclideanSpace.single j 1) t) i) (fun i j ↦ padded (fun t ↦ l t j) i)

theorem physical_data {N k p q : ℕ} (hk : k ≤ N) (a b : Fin q → ℝ) (hab : ∀ j, a j < b j)
    (B T : ℝ) (hB : 1 ≤ B) (hT : 1 ≤ T) (l : Fin k → Parameter q)
    (Y : Parameter k) (X : Parameter p →L[ℝ] Parameter k) {S : Set (Parameter q)}
    (hl : ∀ i, l i ∈ S) (rect : ∀ x ∈ S, ∀ j, x j ∈ Icc (a j) (b j))
    (hY : ∀ i, |Y i| ≤ T) (hX : ‖X‖ ≤ B) (lo hi : Fin (p+3) → ℝ)
    (width : ∀ i, lo i < hi i) (m : ℕ) :
    let s := mask N k
    let z := data (N:=N) a b B T l Y X
    Masked s z ∧ Good (rows s) a b S z ∧
      coeff s a b B T lo hi width m z = pairCoefficients lo hi width m (groupLogLik l Y X) := by
  unfold data
  generalize eqn : mask N k = s
  have card : s.card = k := eqn ▸ mask_card hk
  subst k
  let z := wire s a b B T (padded fun i ↦ Y i)
    (fun i j ↦ padded (fun t ↦ X (EuclideanSpace.single j 1) t) i) (fun i j ↦ padded (fun t ↦ l t j) i)
  have eq : z = encode s a b B T l Y X := by
    apply WithLp.ofLp_injective 2
    funext ⟨i,c⟩
    by_cases h : i ∈ s
    · rcases c with _ | (_ | (_ | _)) <;> simp [z,wire,encode,h,padded]
    · simp [z,wire,encode,h]
  change Masked s z ∧ Good (rows s) a b S z ∧ coeff s a b B T lo hi width m z = _
  rw [eq]
  exact physical_encoding s a b hab B T hB hT l Y X hl rect hY hX lo hi width m

theorem measurable_data {D : Type*} [MeasurableSpace D] {N p q : ℕ} (a b : Fin q → ℝ) (B T : ℝ)
    (n : D → ℕ) (l : (w : D) → Fin (n w) → Parameter q) (Y : (w : D) → Parameter (n w))
    (X : (w : D) → Parameter p →L[ℝ] Parameter (n w)) (obs : ObservedGroup n l Y X)
    (loc : ∀ i j, Measurable (fun w ↦ padded (fun t ↦ l w t j) i)) :
    ∀ i u, Measurable (fun w ↦ input (data (N:=N) a b B T (l w) (Y w) (X w)) i u) := by
  intro i u
  cases u with
  | input j =>
    let c := (Fintype.equivFin (Col p q)).symm j
    let F := fun k (w : D) ↦ wire (mask N k) a b B T (padded (fun t ↦ Y w t))
      (fun e b ↦ padded (fun t ↦ X w (EuclideanSpace.single b 1) t) e)
      (fun e b ↦ padded (fun t ↦ l w t b) e) (i,c)
    have each k : Measurable (F k) := by
      by_cases h : i ∈ mask N k
      · let e := ((mask N k).orderIsoOfFin rfl).symm ⟨i,h⟩
        dsimp only [F,wire,WithLp.ofLp_toLp]
        simp only [dite_eq_left h]
        generalize c = col
        rcases col with _ | (_ | (b' | b'))
        · exact measurable_const
        · exact ((obs.response e.val).add_const T).div_const _
        · exact ((obs.design e.val b').add_const B).div_const _
        · exact ((loc e.val b').sub_const _).div_const _
      · simpa [F,wire,h] using (measurable_const : Measurable (fun _ : D ↦ (0 : ℝ)))
    have joint : Measurable (fun z : ℕ × D ↦ F z.1 z.2) := measurable_from_prod_countable_right each
    exact joint.comp (obs.size.prodMk measurable_id)
  | bias _ | mul _ _ | add _ _ | relu _ => exact measurable_const

end Camel.ObservedTokens
