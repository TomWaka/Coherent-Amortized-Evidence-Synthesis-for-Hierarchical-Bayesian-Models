module

public import CamelVerify.SieveSensitivity

/-! Number all scalar slots of two bounded graphs in a common parameter cube. -/
@[expose] public section

open Set
namespace Camel.GraphNumbering
open SieveSensitivity ParameterCover
abbrev Bound := Icc (-2 : ℝ) 2
abbrev empty : Cube 0 := Fin.elim0

def value : Weight 0 → Bound
  | .fixed c => c
  | .train j => j.elim0

private theorem value_eq (w : Weight 0) : (value w : ℝ) = w.value empty := by
  cases w with
  | fixed => rfl
  | train j => exact j.elim0

private theorem bindSlots {P : ℕ} {V : Type*} (xs : List (Slot 0 V)) (ids : List (Fin P))
    (h : ids.length = xs.length) :
    ∃ ys : List (Slot P V), ys.map Slot.weight = ids.map Weight.train ∧
      ∀ θ : Cube P, ids.map θ = xs.map (fun s ↦ value s.weight) →
      ∀ z, total ys θ z = total xs empty z := by
  induction xs generalizing ids with
  | nil => simp at h; subst ids; exact ⟨[],rfl,by intros; rfl⟩
  | cons x xs ih =>
    cases ids with
    | nil => simp at h
    | cons j js =>
      obtain ⟨ys,hy,eval⟩ := ih js (by simpa using h)
      refine ⟨⟨.train j,x.source⟩ :: ys, by simp [hy],?_⟩
      intro θ hm z
      simp only [List.map_cons,List.cons.injEq] at hm
      change (θ j : ℝ)*x.input z + total ys θ z = x.weight.value empty*x.input z + total xs empty z
      rw [hm.1,value_eq, eval θ hm.2]

private theorem bindNodes {P : ℕ} {V : Type*} (xs : List (Node 0 V)) (ids : List (Fin P))
    (h : ids.length = (coefficients xs).length) :
    ∃ ys : List (Node P V), coefficients ys = ids.map Weight.train ∧
      ∀ θ : Cube P, ids.map θ = (coefficients xs).map value →
      ∀ z, evaluate ys θ z = evaluate xs empty z := by
  induction xs generalizing ids with
  | nil => simp [coefficients] at h; subst ids; exact ⟨[],rfl,by intros; rfl⟩
  | cons x xs ih =>
    let n := x.slots.length
    have hlen : ids.length = n + (coefficients xs).length := by simpa [coefficients,n] using h
    obtain ⟨ss,hs,es⟩ := bindSlots x.slots (ids.take n) (by simp [n,hlen])
    obtain ⟨ys,hy,ey⟩ := ih (ids.drop n) (by simp [hlen])
    let y : Node P V := ⟨x.output,x.relu,ss⟩
    refine ⟨y::ys,?_,?_⟩
    · change ss.map Slot.weight ++ coefficients ys = _
      rw [hs,hy,← List.map_append,List.take_append_drop]
    · intro θ hm z
      change ids.map θ = (x.slots.map Slot.weight ++ coefficients xs).map value at hm
      have front := congrArg (List.take n) hm
      have back := congrArg (List.drop n) hm
      simp only [List.map_append,List.map_map] at front back
      have a : (ids.take n).map θ = x.slots.map (fun s ↦ value s.weight) := by simpa [n,Function.comp_def] using front
      have b : (ids.drop n).map θ = (coefficients xs).map value := by simpa [n] using back
      have eqn : step y θ z = step x empty z := by
        simp only [step,y,es θ a z]
      change evaluate ys θ (step y θ z) = evaluate xs empty (step x empty z)
      rw [eqn,ey θ b]

private theorem coeff_len {P : ℕ} {V : Type*} (xs : List (Node P V)) :
    (coefficients xs).length = slots xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [coefficients, slots] using congrArg (x.slots.length + ·) ih

/-- Every occurrence of a scalar coefficient is numbered separately. Padding to an
arbitrary larger budget gives exactly the numbering used in the ERM entropy theorem.
Both subgraphs agree with their bounded witnesses on *all* input registers. -/
theorem parameterize {U V : Type*} (xs : List (Node 0 U)) (ys : List (Node 0 V))
    (P : ℕ) (h : slots xs + slots ys ≤ P) :
    ∃ (token : List (Node P U)) (readout : List (Node P V)) (θ : Cube P),
      (∃ ids : List (Fin P), ids.Nodup ∧ ids.map Weight.train = coefficients token ++ coefficients readout) ∧
      (∀ z, evaluate token θ z = evaluate xs empty z) ∧
      (∀ z, evaluate readout θ z = evaluate ys empty z) := by
  let a := coefficients xs
  let b := coefficients ys
  let w := (a++b).map value
  have size : w.length ≤ P := by simpa [w,a,b,coeff_len] using h
  let idx := fun i : Fin w.length ↦ Fin.castLE size i
  let ids := List.ofFn idx
  let θ : Cube P := fun j ↦ if hj : j.val < w.length then w[j.val] else ⟨0,by constructor <;> norm_num⟩
  have all : ids.map θ = w := by
    apply List.ext_getElem
    · simp [ids]
    · intro i hm hn
      simp [ids,θ,idx,hn]
  have dist : ids.Nodup := List.nodup_ofFn.mpr (fun i j e ↦ Fin.ext (congrArg (fun t : Fin P ↦ t.val) e))
  have size' : ids.length = a.length + b.length := by simp [ids,w]
  obtain ⟨token,te,h₁⟩ := bindNodes xs (ids.take a.length) (by simp [size',a])
  obtain ⟨readout,re,h₂⟩ := bindNodes ys (ids.drop a.length) (by simp [size',b])
  refine ⟨token,readout,θ,⟨ids,dist,?_⟩,h₁ θ ?_,h₂ θ ?_⟩
  · rw [te,re,← List.map_append,List.take_append_drop]
  · have e := congrArg (List.take a.length) all
    simpa [w,List.map_append] using e
  · have e := congrArg (List.drop a.length) all
    simpa [w,List.map_append] using e

end Camel.GraphNumbering
