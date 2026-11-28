module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic

/-! The quotient topology and continuous additive decoders. -/

@[expose] public section

open scoped BigOperators

namespace Camel

abbrev constants (H : Type*) := Submodule.span ℝ ({(1 : H → ℝ)} : Set (H → ℝ))
abbrev EvidenceClass (H : Type*) := (H → ℝ) ⧸ constants H

theorem same_class_iff {H : Type*} (u v : H → ℝ) :
    (constants H).mkQ u = (constants H).mkQ v ↔ ∃ c : ℝ, ∀ x, u x - v x = c := by
  change Submodule.Quotient.mk u = Submodule.Quotient.mk v ↔ _
  rw [Submodule.Quotient.eq, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c, fun x ↦ by simpa using (congrFun h x).symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, funext fun x ↦ by simpa using (hc x).symm⟩

/-- The quotient is Hausdorff because the subspace of constants is closed in the product. -/
private instance evidenceHausdorff (H : Type*) : T2Space (EvidenceClass H) := by
  let : IsClosed ((constants H : Submodule ℝ (H → ℝ)) : Set (H → ℝ)) :=
    (constants H).isClosed_of_finiteDimensional
  infer_instance

theorem linear_decoder {H : Type*} {K : ℕ}
    (Ψ : (Fin K → ℝ) → EvidenceClass H) (hc : Continuous Ψ)
    (ha : ∀ u v, Ψ (u + v) = Ψ u + Ψ v) :
    ∃ L : (Fin K → ℝ) →L[ℝ] EvidenceClass H, (⇑L) = Ψ := by
  let f : (Fin K → ℝ) →+ EvidenceClass H :=
    { toFun := Ψ, map_add' := ha, map_zero' := by
        have h := ha 0 0
        simpa using (add_right_cancel (show Ψ 0 + Ψ 0 = 0 + Ψ 0 by simpa using h.symm)) }
  exact ⟨f.toRealLinearMap hc, rfl⟩

theorem decoder_representatives {H : Type*} {K : ℕ}
    (Ψ : (Fin K → ℝ) → EvidenceClass H) (hc : Continuous Ψ)
    (ha : ∀ u v, Ψ (u + v) = Ψ u + Ψ v) (φ : Fin K → H → ℝ)
    (hφ : ∀ i, (constants H).mkQ (φ i) = Ψ (Pi.basisFun ℝ (Fin K) i))
    (c : Fin K → ℝ) :
    Ψ c = (constants H).mkQ (∑ i, c i • φ i) := by
  obtain ⟨L, rfl⟩ := linear_decoder Ψ hc ha
  have hb := (Pi.basisFun ℝ (Fin K)).sum_repr c
  simp only [Pi.basisFun_repr] at hb
  calc
    L c = L (∑ i, c i • Pi.basisFun ℝ (Fin K) i) := congrArg L hb.symm
    _ = _ := by simp only [map_sum, map_smul, hφ]

theorem factor_through_range {D S H : Type*} (T : D → S) (f : D → H → ℝ)
    (h : ∀ u v, T u = T v → ∃ c : ℝ, ∀ x, f u x - f v x = c) :
    ∃ ψ : Set.range T → EvidenceClass H,
      ∀ d, ψ ⟨T d, ⟨d, rfl⟩⟩ = (constants H).mkQ (f d) := by
  classical
  refine ⟨fun s ↦ (constants H).mkQ (f s.property.choose), fun d ↦ ?_⟩
  apply (same_class_iff _ _).2
  exact h _ d (Exists.choose_spec (show ∃ e, T e = T d from ⟨d, rfl⟩))

/-- Every representative of a reconstructed code differs from the coordinate formula by a scalar. -/
theorem reconstructed_representative {H : Type*} {K : ℕ}
    (Ψ : (Fin K → ℝ) → EvidenceClass H) (hc : Continuous Ψ)
    (ha : ∀ u v, Ψ (u + v) = Ψ u + Ψ v) (φ : Fin K → H → ℝ)
    (hφ : ∀ i, (constants H).mkQ (φ i) = Ψ (Pi.basisFun ℝ (Fin K) i)) (c : Fin K → ℝ)
    (f : H → ℝ) (hf : (constants H).mkQ f = Ψ c) :
    ∃ b : ℝ, ∀ x, f x = (∑ i, c i * φ i x) + b := by
  obtain ⟨b, hb⟩ := (same_class_iff _ _).mp (hf.trans (decoder_representatives Ψ hc ha φ hφ c))
  refine ⟨b, fun x ↦ ?_⟩
  simpa [Finset.sum_apply, sub_eq_iff_eq_add, add_comm] using hb x

end Camel
