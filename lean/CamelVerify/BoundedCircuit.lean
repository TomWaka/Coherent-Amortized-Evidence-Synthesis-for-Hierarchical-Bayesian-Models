module

public import CamelVerify.GraphNumbering

/-! Bounded scalar expressions compiled into the sparse register graphs used in training. -/
@[expose] public section
open Set
open scoped Classical
namespace Camel.BoundedCircuit
open SieveSensitivity GraphNumbering
inductive Expr (ι : Type*) where
  | input (i : ι)
  | bias (c : Bound)
  | mul (c : Bound) (e : Expr ι)
  | add (e f : Expr ι)
  | relu (e : Expr ι)

variable {ι : Type*}
namespace Expr

noncomputable def eval (x : ι → ℝ) : Expr ι → ℝ
  | .input i => x i
  | .bias c => c
  | .mul c u => c * u.eval x
  | .add u v => u.eval x + v.eval x
  | .relu u => max 0 (u.eval x)

def cost : Expr ι → ℕ
  | .input _ => 0
  | .bias _ => 1
  | .mul _ u | .relu u => u.cost+1
  | .add u v => u.cost+v.cost+2

def one : Bound := ⟨1,by constructor <;> norm_num⟩
def two : Bound := ⟨2,by constructor <;> norm_num⟩
def negOne : Bound := ⟨-1,by constructor <;> norm_num⟩
def zero : Bound := ⟨0,by constructor <;> norm_num⟩

def gate (e : Expr ι) (relu : Bool) (s : List (Slot 0 (Expr ι))) : Node 0 (Expr ι) := ⟨e,relu,s⟩
def src (c : Bound) (e : Expr ι) : Slot 0 (Expr ι) := ⟨.fixed c,some e⟩

def emit : Expr ι → List (Node 0 (Expr ι))
  | .input _ => []
  | .bias c => [gate (.bias c) false [⟨.fixed c,none⟩]]
  | .mul c u => u.emit ++ [gate (.mul c u) false [src c u]]
  | .add u v => u.emit ++ v.emit ++ [gate (.add u v) false [src one u,src one v]]
  | .relu u => u.emit ++ [gate (.relu u) true [src one u]]

theorem emit_cost (e : Expr ι) : slots e.emit = e.cost := by
  induction e <;> simp_all [emit,cost,slots,gate,Nat.add_assoc]

private theorem run_append {V : Type*} (a b : List (Node 0 V)) (z : V → ℝ) :
    evaluate (a++b) empty z = evaluate b empty (evaluate a empty z) := List.foldl_append ..

private theorem update_ok (x : ι → ℝ) (e : Expr ι) (z : Expr ι → ℝ) :
    ∀ u, z u = u.eval x → Function.update z e (e.eval x) u = u.eval x := by
  classical
  intro u h
  by_cases H : u=e
  · subst u; simp
  · simpa [Function.update_of_ne H] using h

/-- Fresh values overwrite exactly the register named by the expression. Shared
subexpressions may be recomputed without invalidating an earlier output. -/
private theorem run_ok (e : Expr ι) (x : ι → ℝ) (z : Expr ι → ℝ) (hi : ∀ i, z (.input i) = x i) :
    let z' := evaluate e.emit empty z
    z' e = e.eval x ∧ ∀ u, z u = u.eval x → z' u = u.eval x := by
  classical
  induction e generalizing z with
  | input i => exact ⟨hi i,fun _ h ↦ h⟩
  | bias c =>
    change _ ∧ _
    simp only [emit,evaluate,List.foldl_cons,List.foldl_nil,step,gate,total,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Slot.input,Option.elim,Weight.value,DeepSets.act, Bool.false_eq_true,
      ite_false,mul_one,add_zero]
    exact ⟨Function.update_self .., update_ok x (.bias c) z⟩
  | mul c u ih =>
    let z₁ := evaluate u.emit empty z
    obtain ⟨val,keep⟩ := ih z hi
    change z₁ u = _ at val
    have eqn : evaluate (.mul c u : Expr ι).emit empty z = Function.update z₁ (.mul c u) ((.mul c u : Expr ι).eval x) := by
      rw [emit,run_append]
      change step _ empty z₁ = _
      simp [step,gate,total,src,Slot.input,Weight.value,DeepSets.act,val,eval]
    rw [eqn]; exact ⟨Function.update_self ..,fun v h ↦ update_ok x _ z₁ v (keep v h)⟩
  | relu u ih =>
    let z₁ := evaluate u.emit empty z
    obtain ⟨val,keep⟩ := ih z hi
    change z₁ u = _ at val
    have eqn : evaluate (.relu u : Expr ι).emit empty z = Function.update z₁ (.relu u) ((.relu u : Expr ι).eval x) := by
      rw [emit,run_append]
      change step _ empty z₁ = _
      simp [step,gate,total,src,Slot.input,Weight.value,DeepSets.act,val,eval,one]
    rw [eqn]; exact ⟨Function.update_self ..,fun v h ↦ update_ok x _ z₁ v (keep v h)⟩
  | add u v ihu ihv =>
    let z₁ := evaluate u.emit empty z
    let z₂ := evaluate v.emit empty z₁
    obtain ⟨vu,ku⟩ := ihu z hi
    obtain ⟨vv,kv⟩ := ihv z₁ (fun i ↦ ku (.input i) (hi i))
    have vu' : z₂ u = u.eval x := kv u vu
    change z₂ v = _ at vv
    have eqn : evaluate (.add u v : Expr ι).emit empty z = Function.update z₂ (.add u v) ((.add u v : Expr ι).eval x) := by
      rw [emit,run_append,run_append]
      change step _ empty z₂ = _
      simp [step,gate,total,src,Slot.input,Weight.value,DeepSets.act,vu',vv,eval,one]
    rw [eqn]; exact ⟨Function.update_self ..,fun w h ↦ update_ok x _ z₂ w (kv w (ku w h))⟩

def bundle (l : List (Expr ι)) := l.flatMap emit

theorem bundle_cost (l : List (Expr ι)) : slots (bundle l) = (l.map cost).sum := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    change slots (e.emit ++ bundle es) = _
    rw [show slots (e.emit ++ bundle es) = slots e.emit + slots (bundle es) by simp [slots],emit_cost,ih]
    rfl

theorem bundle_eval (l : List (Expr ι)) (x : ι → ℝ) (z : Expr ι → ℝ) (hi : ∀ i, z (.input i) = x i) :
    ∀ e ∈ l, evaluate (bundle l) empty z e = e.eval x := by
  suffices (∀ e ∈ l, evaluate (bundle l) empty z e = e.eval x) ∧
      ∀ u, z u = u.eval x → evaluate (bundle l) empty z u = u.eval x from this.1
  induction l generalizing z with
  | nil => exact ⟨by simp,fun _ h ↦ h⟩
  | cons a l ih =>
    obtain ⟨val,keep⟩ := run_ok a x z hi
    obtain ⟨all,stable⟩ := ih (evaluate a.emit empty z) (fun i ↦ keep (.input i) (hi i))
    simp only [bundle,List.flatMap_cons,run_append] at *
    exact ⟨fun e h ↦ (List.mem_cons.mp h).elim (fun eq ↦ eq ▸ stable a val) (all e),
      fun e h ↦ stable e (keep e h)⟩

end Expr
end Camel.BoundedCircuit
