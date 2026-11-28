module
public import CamelVerify.GridBudget
public import CamelVerify.PhysicalGraphRisk

/-! Bounded sparse graphs approximating the physical coefficient oracle at the stated budget. -/
@[expose] public section
open Set Real MeasureTheory
namespace Camel.CountedPhysicalSieve
open CoefficientLikelihood CoefficientMap PhysicalSieve BoundedCircuit SieveSensitivity ParameterCover MaternScoreTail

abbrev Kdim (p m : ℕ) := Fintype.card (Dictionary.Index (p+3) m)
abbrev U (p q : ℕ) := Expr (Fin (dim p q))
abbrev W (n p q m : ℕ) := Expr (Fin (Kdim p m*(2*(n*dim p q)+1)))

structure Architecture (n p q m P : ℕ) where
  token : List (Node P (U p q))
  readout : List (Node P (W n p q m))
  pool : W n p q m → Option (U p q)
  out : Fin (Kdim p m) → W n p q m
  numbered : ∃ ids : List (Fin P), ids.Nodup ∧ ids.map Weight.train = coefficients token ++ coefficients readout

noncomputable def input {n p q : ℕ} (z : Tokens n p q) (i : Fin n) :=
  BundledSieve.registers (fun j : Fin (dim p q) ↦ z (i,(Fintype.equivFin _).symm j))
noncomputable def Architecture.rule {n p q m P : ℕ} (a : Architecture n p q m P) (G : ℝ) :=
  sieve a.token a.readout (input (n:=n) (p:=p) (q:=q)) a.pool a.out G

/-- The polynomial bound and the witness on one fixed graph are simultaneous. All
constants precede degree, truncation radius, accuracy, and the final padded budget. -/
theorem bounded_realization {n p q : ℕ} (a b : Fin q → ℝ) (B : ℝ) {S : Set (Parameter q)}
    (hc : IsCompact S) (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : GPModel n S lo hi) :
    ∃ C A : ℝ, ∃ k : ℕ, 0 < C ∧ 0 < A ∧ 1 ≤ k ∧
      ∀ m ≥ 1, ∀ T ≥ 1, ∀ ε > 0,
        let K := Kdim p m
        let G := C*(1+T^2)
        let index := K*(exp 1+G+G*sqrt K/ε)
        ∃ bound : ℕ, K ≤ bound ∧ 1 ≤ bound ∧ (bound:ℝ) ≤ A*index^k ∧
          ∀ P ≥ bound, ∃ net : Architecture n p q m P, ∃ θ : Cube P,
            ∀ s z, Masked s z → Good (rows s) a b S z →
              ‖coeff s a b B T lo hi width m z‖ ≤ G ∧
              ‖net.rule G θ z - coeff s a b B T lo hi width m z‖ ≤ ε := by
  obtain ⟨C,hC,make⟩ := physical_approximation_bounded a b B hc lo hi width model
  let D := max 1 (sqrt (Fintype.card (Fin n × Col p q)))
  obtain ⟨A,k,hA,hk,poly⟩ := GridBudget.polynomial n (dim p q) D (le_max_left ..)
  refine ⟨C,A,k,hC,hA,hk,?_⟩
  intro m hm T hT ε hε K G index
  let L := G*D
  let r := max 1 ⌈L*sqrt K/ε⌉₊
  let bound := GridNetwork.budget n (dim p q) r K ⌈L⌉₊
  have hG : 0 < G := by dsimp [G]; positivity
  have hL : 0 ≤ L := mul_nonneg hG.le ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left ..))
  have hK : 1 ≤ K := by
    apply Fintype.card_pos_iff.mpr
    let one : Fin (m+1) := ⟨1,by omega⟩
    exact ⟨⟨fun _ ↦ one,fun eq ↦ by have h := congrFun eq (0 : Fin (p+3)); exact (by decide : (1:ℕ) ≠ 0) (congrArg Fin.val h)⟩⟩
  refine ⟨bound,by dsimp [bound,GridNetwork.budget]; omega,by dsimp [bound,GridNetwork.budget]; omega,
    poly K hK G ε hG hε,?_⟩
  intro P enough
  obtain ⟨dec,common,labels,sizes,clip,approx⟩ := make m T hT ε hε
  obtain ⟨tok,readout,pool,out,θ,number,run⟩ := GridNetwork.decoder_graph (r:=r) L G hL dec common labels sizes P enough
  let net : Architecture n p q m P := ⟨tok,readout,pool,out,number⟩
  refine ⟨net,θ,?_⟩
  intro mask z ms good
  refine ⟨clip mask z ms good,?_⟩
  have e : net.rule G θ z = DeepSets.radial G (dec.eval r L (array z good.1)) := run (array z good.1)
  rw [e]
  exact approx mask z ms good

end Camel.CountedPhysicalSieve
