module
public import CamelVerify.BoundedCircuit

/-! One bounded token graph and one bounded readout graph with a common finite budget. -/
@[expose] public section
open Set
open scoped Classical
namespace Camel.BundledSieve
open BoundedCircuit GraphNumbering SieveSensitivity ParameterCover ClusterExperiment

def registers {I : Type*} (x : I → ℝ) : Expr I → ℝ
  | .input i => x i
  | _ => 0

def pool {I : Type*} {a : ℕ} (φ : Fin a → Expr I) : Expr (Fin a) → Option (Expr I)
  | .input i => some (φ i)
  | _ => none

private theorem cost {k : ℕ} {J : Type*} (v : Fin k → Expr J) :
      slots (Expr.bundle (List.ofFn v)) = ∑ i, (v i).cost := by
    simp [Expr.bundle_cost,List.map_ofFn,Function.comp_def,List.sum_ofFn]

theorem realize {I D : Type*} {a k n P : ℕ}
    (φ : Fin a → Expr I) (ρ : Fin k → Expr (Fin a))
    (budget : (∑ i, (φ i).cost) + (∑ i, (ρ i).cost) ≤ P)
    (x : D → Fin n → I → ℝ) (G : ℝ) :
    ∃ (token : List (Node P (Expr I))) (readout : List (Node P (Expr (Fin a)))) (θ : Cube P),
      (∃ ids : List (Fin P), ids.Nodup ∧ ids.map Weight.train = coefficients token ++ coefficients readout) ∧
      ∀ z, sieve token readout (fun d i ↦ registers (x d i)) (pool φ) ρ G θ z =
        DeepSets.radial G (WithLp.toLp 2 (fun j ↦ (ρ j).eval (fun i ↦ ∑ h, (φ i).eval (x z h)) )) := by
  let ts := Expr.bundle (List.ofFn φ)
  let rs := Expr.bundle (List.ofFn ρ)
  obtain ⟨token,readout,θ,number,te,re⟩ := parameterize ts rs P (by simpa [ts,rs,cost] using budget)
  refine ⟨token,readout,θ,number,?_⟩
  intro z
  apply congrArg (DeepSets.radial G)
  apply congrArg (WithLp.toLp 2)
  funext j
  let pooled := fun v : Expr (Fin a) ↦ (pool φ v).elim 0 (fun u ↦ ∑ h, evaluate token θ (registers (x z h)) u)
  change evaluate readout θ pooled (ρ j) = _
  rw [re]
  apply Expr.bundle_eval (List.ofFn ρ) _ pooled _ _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  intro i
  change ∑ h, evaluate token θ (registers (x z h)) (φ i) = _
  apply Finset.sum_congr rfl
  intro h _
  rw [te]
  exact Expr.bundle_eval (List.ofFn φ) (x z h) _ (fun _ ↦ rfl) _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

end Camel.BundledSieve
