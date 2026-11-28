module

public import CamelVerify.ShiftedGrid

/-! A fixed ReLU expression selecting the median of an odd number of shifted readouts. -/

@[expose] public section

namespace Camel.ShiftMedian
open Finset

/-- Signed affine operations and ReLU, with one input for each shift. -/
inductive Expr (ι : Type*) where
  | input (i : ι)
  | add (a b : Expr ι)
  | neg (a : Expr ι)
  | relu (a : Expr ι)

variable {ι : Type*}

noncomputable def Expr.eval (y : ι → ℝ) : Expr ι → ℝ
  | .input i => y i
  | .add a b => a.eval y + b.eval y
  | .neg a => -(a.eval y)
  | .relu a => max 0 (a.eval y)

private def high (a b : Expr ι) := Expr.add b (.relu (.add a (.neg b)))
private def low (a b : Expr ι) := Expr.neg (high (.neg a) (.neg b))

private theorem high_eval (a b : Expr ι) (y) :
    (high a b).eval y = max (a.eval y) (b.eval y) := by
  simp only [high, Expr.eval]
  by_cases h : a.eval y ≤ b.eval y
  · rw [max_eq_right h,max_eq_left (by linarith : a.eval y + -b.eval y ≤ 0), add_zero]
  · rw [max_eq_left (le_of_not_ge h),max_eq_right (by linarith : 0 ≤ a.eval y + -b.eval y)]
    ring

private theorem low_eval (a b : Expr ι) (y) :
    (low a b).eval y = min (a.eval y) (b.eval y) := by
  simp only [low, Expr.eval, high_eval]
  rcases le_total (a.eval y) (b.eval y) with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

private theorem envelope {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → Expr ι) :
    (∃ e : Expr ι, ∀ y, e.eval y = s.sup' hs (fun i ↦ (f i).eval y)) ∧
    (∃ e : Expr ι, ∀ y, e.eval y = s.inf' hs (fun i ↦ (f i).eval y)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨⟨f a,fun _ ↦ rfl⟩, ⟨f a,fun _ ↦ rfl⟩⟩
  | cons a _ _ hs ih =>
    obtain ⟨⟨u,hu⟩,⟨l,hl⟩⟩ := ih
    exact ⟨⟨high (f a) u,fun y ↦ by rw [high_eval, hu, sup'_cons hs]⟩,
      ⟨low (f a) l,fun y ↦ by rw [low_eval, hl, inf'_cons hs]⟩⟩

/-- A single affine/ReLU expression, depending only on the number of shifts, has the
majority property for all real labels, including arbitrary outliers and ties. -/
theorem median_network (m : ℕ) :
    ∃ e : Expr (Fin (2*m+1)), ∀ y : Fin (2*m+1) → ℝ, ∀ target ε : ℝ,
      ∀ good : Finset (Fin (2*m+1)), m < good.card →
        (∀ i ∈ good, |y i - target| ≤ ε) → |e.eval y - target| ≤ ε := by
  classical
  let family := (Finset.univ : Finset (Fin (2*m+1))).powersetCard (m+1)
  have fam : family.Nonempty := by
    obtain ⟨s,hs,h⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (2*m+1))))
      (show m+1 ≤ Finset.univ.card by simp; omega)
    exact ⟨s,mem_powersetCard.mpr ⟨hs,h⟩⟩
  have nonempty (s) (hs : s ∈ family) : s.Nonempty := by
    apply Finset.card_pos.mp; rw [(mem_powersetCard.mp hs).2]; omega
  let sub (s : Finset (Fin (2*m+1))) : Expr (Fin (2*m+1)) :=
    if hs : s ∈ family then ((envelope s (nonempty s hs) Expr.input).2).choose else .input 0
  have minval s (hs : s ∈ family) (y) : (sub s).eval y = s.inf' (nonempty s hs) y := by
    simp only [sub, dite_eq_left hs]
    exact ((envelope s (nonempty s hs) Expr.input).2).choose_spec y
  obtain ⟨e,he⟩ := (envelope family fam sub).1
  refine ⟨e,?_⟩
  intro y target ε good card bounds
  rw [he]
  apply abs_le.mpr
  constructor
  · obtain ⟨s,ss,size⟩ := Finset.exists_subset_card_eq (s := good) (show m+1 ≤ good.card by omega)
    have hs : s ∈ family := mem_powersetCard.mpr ⟨subset_univ _,size⟩
    have lb : target-ε ≤ (sub s).eval y := by
      rw [minval s hs, le_inf'_iff]
      intro i hi; linarith [(abs_le.mp (bounds i (ss hi))).1]
    linarith [Finset.le_sup' (fun s ↦ (sub s).eval y) hs]
  · apply sub_le_iff_le_add.mpr
    apply (sup'_le_iff ..).mpr
    intro s hs
    have inter : (s ∩ good).Nonempty := by
      apply Finset.card_pos.mp
      have hc := card_union_add_card_inter s good
      have hu := (s ∪ good).card_le_univ
      have eqn := (mem_powersetCard.mp hs).2
      simp only [Fintype.card_fin] at hu
      omega
    obtain ⟨i,hi⟩ := inter
    rw [minval s hs]
    exact (Finset.inf'_le _ (mem_inter.mp hi).1).trans (by linarith [(abs_le.mp (bounds i (mem_inter.mp hi).2)).2])

/-- The exact same network works for every padded array in the shifted-grid construction.
The verified open-strip bound supplies the strict majority, including strip endpoints. -/
theorem shifted_readout (m : ℕ) : ∃ e : Expr (Fin (2*m+1)),
    ∀ (t : Fin m → ℝ) (a : ℝ) (y : Fin (2*m+1) → ℝ) (target ε : ℝ),
    (∀ v, (∀ i, ¬ShiftedGrid.Bad a (t i) v) → |y v-target| ≤ ε) →
      |e.eval y-target| ≤ ε := by
  obtain ⟨e,med⟩ := median_network m
  refine ⟨e, fun t a y target ε h ↦ ?_⟩
  obtain ⟨good,num,works⟩ := ShiftedGrid.good_majority m t a
  exact med y target ε good num fun v hv ↦ h v (works v hv)

end Camel.ShiftMedian
