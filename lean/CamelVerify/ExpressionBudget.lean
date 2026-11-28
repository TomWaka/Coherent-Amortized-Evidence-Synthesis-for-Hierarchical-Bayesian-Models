module
public import CamelVerify.BoundedCircuit
public import CamelVerify.PhysicalSieve

/-! Scalar expression budgets for compiling the shifted-grid encoder and decoder. -/
@[expose] public section
open Set Real
open scoped Classical
namespace Camel.ExpressionBudget
open BoundedCircuit GraphNumbering
variable {ι X : Type*} {x : X → ι → ℝ} {f g : X → ℝ} {a b h : ℕ}

def Fits (x : X → ι → ℝ) (f : X → ℝ) (budget : ℕ) : Prop :=
  ∃ e : Expr ι, e.cost ≤ budget ∧ ∀ z, e.eval (x z) = f z

theorem Fits.enlarge (hf : Fits x f a) (h : a ≤ b) : Fits x f b := by
  obtain ⟨e,he,ev⟩ := hf; exact ⟨e,he.trans h,ev⟩
theorem Fits.eqFun (hf : Fits x f a) (h : ∀ z, f z = g z) : Fits x g a := by
  obtain ⟨e,he,ev⟩ := hf; exact ⟨e,he,fun z ↦ (ev z).trans (h z)⟩
theorem coord (x : X → ι → ℝ) (i : ι) : Fits x (fun z ↦ x z i) 0 := ⟨.input i,le_rfl,fun _ ↦ rfl⟩
theorem constant (x : X → ι → ℝ) (v : Bound) : Fits x (fun _ ↦ (v:ℝ)) 1 := ⟨.bias v,le_rfl,fun _ ↦ rfl⟩
theorem Fits.add (hf : Fits x f a) (hg : Fits x g b) : Fits x (fun z ↦ f z + g z) (a+b+2) := by
  obtain ⟨e,he,ev⟩ := hf; obtain ⟨u,hu,uv⟩ := hg
  exact ⟨.add e u, by change e.cost+u.cost+2 ≤ _; omega, fun z ↦ by simp [Expr.eval,ev,uv]⟩
theorem Fits.relu (hf : Fits x f a) : Fits x (fun z ↦ max 0 (f z)) (a+1) := by
  obtain ⟨e,he,ev⟩ := hf
  exact ⟨.relu e,Nat.succ_le_succ he,fun z ↦ by simp [Expr.eval,ev]⟩
theorem Fits.scale (hf : Fits x f a) (c : Bound) : Fits x (fun z ↦ (c:ℝ)*f z) (a+1) := by
  obtain ⟨e,he,ev⟩ := hf
  exact ⟨.mul c e,Nat.succ_le_succ he,fun z ↦ by simp [Expr.eval,ev]⟩
theorem Fits.sub (hf : Fits x f a) (hg : Fits x g b) : Fits x (fun z ↦ f z-g z) (a+b+3) := by
  simpa [Expr.negOne,sub_eq_add_neg,Nat.add_assoc] using hf.add (hg.scale Expr.negOne)

private theorem doubles (hf : Fits x f a) (h : ℕ) :
    Fits x (fun z ↦ (2:ℝ)^h*f z) (a+h) := by
  induction h with
  | zero => simpa using hf
  | succ h ih =>
    exact (ih.scale Expr.two).eqFun (fun z ↦ by simp [Expr.two,pow_succ']; ring)

/-- Scaling a whole expression uses h+1 extra slots, even at an integer center
whose absolute value is exponential in the number of grid cells. -/
theorem Fits.amplify (hf : Fits x f a) (v : ℝ) (hv : |v| ≤ (2:ℝ)^h) :
    Fits x (fun z ↦ v*f z) (a+h+1) := by
  have pos : 0 < (2:ℝ)^h := by positivity
  have le : |v/2^h| ≤ 1 := by rw [abs_div,abs_of_pos pos,div_le_one pos]; exact hv
  let w : Bound := ⟨v/2^h,by obtain ⟨l,u⟩ := abs_le.mp le; constructor <;> linarith⟩
  exact ((doubles hf h).scale w).eqFun fun z ↦ by dsimp [w]; field_simp

theorem scalar (x : X → ι → ℝ) (v : ℝ) (hv : |v| ≤ (2:ℝ)^h) :
    Fits x (fun _ ↦ v) (h+2) := by
  simpa [Expr.one,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using (constant x Expr.one).amplify v hv

theorem sum {I : Type*} (s : Finset I) (f : I → X → ℝ) (a : ℕ)
    (hf : ∀ i ∈ s, Fits x (f i) a) : Fits x (fun z ↦ ∑ i ∈ s, f i z) (1+s.card*(a+2)) := by
  induction s using Finset.induction_on with
  | empty => simpa [Expr.zero] using constant x Expr.zero
  | @insert i s hi ih =>
    have h := (hf i (Finset.mem_insert_self ..)).add (ih fun i h ↦ hf i (Finset.mem_insert_of_mem h))
    simpa [hi,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

def medianSize {ι : Type*} : ShiftMedian.Expr ι → ℕ
  | .input _ => 1
  | .add u v => medianSize u + medianSize v + 1
  | .neg u | .relu u => medianSize u + 1

theorem median {I : Type*} (e : ShiftMedian.Expr I) (f : I → X → ℝ) (hf : ∀ i, Fits x (f i) a) :
    Fits x (fun z ↦ e.eval (fun i ↦ f i z)) (medianSize e*(a+2)) := by
  induction e with
  | input i => exact (hf i).enlarge (by simp [medianSize])
  | add u v hu hv =>
    exact (hu.add hv).enlarge (by simp only [medianSize,Nat.add_mul,one_mul]; omega)
  | neg u hu =>
    apply ((hu.scale Expr.negOne).eqFun (fun z ↦ by simp [Expr.negOne,ShiftMedian.Expr.eval])).enlarge
    simp only [medianSize,Nat.add_mul,one_mul]; omega
  | relu u hu =>
    exact hu.relu.enlarge (by simp only [medianSize,Nat.add_mul,one_mul]; omega)

end Camel.ExpressionBudget
