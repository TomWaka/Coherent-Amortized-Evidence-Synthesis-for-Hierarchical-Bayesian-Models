module

public import CamelVerify.Characterization

/-! Exact reconstruction from measurable log likelihoods modulo pointwise constants. -/

@[expose] public section

open MeasureTheory Real
open scoped BigOperators

namespace Camel.Reanalysis

variable {H D S : Type*} [MeasurableSpace H]

/-- Real measurable functions with the subspace topology of pointwise convergence. -/
def measurableFunctions (H : Type*) [MeasurableSpace H] : Submodule ℝ (H → ℝ) where
  carrier := {f | Measurable f}
  zero_mem' := measurable_const
  add_mem' := fun hf hg ↦ hf.add hg
  smul_mem' := fun _ _ hf ↦ measurable_const.mul hf

abbrev LogFunction (H : Type*) [MeasurableSpace H] := ↥(measurableFunctions H)
abbrev constantSubspace (H : Type*) [MeasurableSpace H] :=
  (constants H).comap (measurableFunctions H).subtype
abbrev Class (H : Type*) [MeasurableSpace H] := LogFunction H ⧸ constantSubspace H

/-- The class of the physical log likelihood of a positive measurable likelihood. -/
noncomputable def logLikelihood (m : H → ℝ) (hm : Measurable m) : LogFunction H :=
  ⟨log ∘ m, Real.measurable_log.comp hm⟩

theorem class_eq_iff (f g : LogFunction H) :
    (constantSubspace H).mkQ f = (constantSubspace H).mkQ g ↔ SameEvidence f.val g.val := by
  change Submodule.Quotient.mk f = Submodule.Quotient.mk g ↔ _
  rw [Submodule.Quotient.eq]
  exact (Submodule.Quotient.eq (p := constants H)).symm.trans (same_class_iff _ _)

/-- The update from a class is independent of which representative is chosen. -/
noncomputable def update (e : Class H) (μ : Measure H) : Measure H :=
  μ.tilted (((constantSubspace H).mkQ_surjective e).choose : LogFunction H)

theorem update_mk (f : LogFunction H) (μ : Measure H) [IsProbabilityMeasure μ] :
    update ((constantSubspace H).mkQ f) μ = μ.tilted f := by
  let rep := ((constantSubspace H).mkQ_surjective ((constantSubspace H).mkQ f)).choose
  obtain ⟨c, hc⟩ := (class_eq_iff rep f).mp
    (((constantSubspace H).mkQ_surjective ((constantSubspace H).mkQ f)).choose_spec)
  have he : (rep : H → ℝ) = fun x ↦ f.val x + c := funext fun x ↦ by linarith [hc x]
  exact (congrArg μ.tilted he).trans (shift_update μ f c)

/-- Part (i). Sum the stored classes and recover the posterior for any representatives. -/
theorem reconstruct_collection {ι : Type*} [Fintype ι] (f g : ι → LogFunction H)
    (h : ∀ i, (constantSubspace H).mkQ (g i) = (constantSubspace H).mkQ (f i))
    (μ : Measure H) [IsProbabilityMeasure μ] :
    update (∑ i, (constantSubspace H).mkQ (f i)) μ = μ.tilted (fun x ↦ ∑ i, (g i).val x) := by
  simp_rw [← h]
  rw [← map_sum, update_mk]
  congr 1
  ext x
  simp

/-- Factorization on attained summaries is unique, including when the range is empty. -/
theorem unique_factor (T : D → S) (f : D → LogFunction H)
    (hf : ∀ u v, T u = T v → SameEvidence (f u).val (f v).val) :
    ∃! ψ : Set.range T → Class H, ∀ d, ψ ⟨T d, d, rfl⟩ = (constantSubspace H).mkQ (f d) := by
  let ψ (s : Set.range T) := (constantSubspace H).mkQ (f s.property.choose)
  have hψ (d : D) : ψ ⟨T d, d, rfl⟩ = (constantSubspace H).mkQ (f d) :=
    (class_eq_iff _ _).2 (hf _ d (Exists.choose_spec (Set.mem_range_self (f := T) d)))
  refine ⟨ψ, hψ, fun φ hφ ↦ ?_⟩
  funext ⟨_, d, rfl⟩
  exact (hφ d).trans (hψ d).symm

/-- A factor on the attained summaries gives an exact decoder for any representative. -/
noncomputable def decoderOfFactor (T : D → S) (ψ : Set.range T → Class H)
    (s : S) (μ : Measure H) : Measure H := by
  classical
  exact if h : s ∈ Set.range T then update (ψ ⟨s, h⟩) μ else 0

theorem decode_of_factor (T : D → S) (f : D → LogFunction H) (ψ : Set.range T → Class H)
    (hψ : ∀ d, ψ ⟨T d, d, rfl⟩ = (constantSubspace H).mkQ (f d))
    (d : D) (μ : Measure H) [IsProbabilityMeasure μ] :
    decoderOfFactor T ψ (T d) μ = μ.tilted (f d) := by
  simp only [decoderOfFactor, Set.mem_range_self, dite_true, hψ, update_mk]

/-- Part (ii). Exact decoding for every admissible prior is equivalent to unique
factorization of the evidence class through the range of the summary. -/
theorem exact_reconstruction_iff (T : D → S) (f : D → LogFunction H) :
    (∃ decode : S → Measure H → Measure H, ∀ d (μ : Measure H) [IsProbabilityMeasure μ],
      Integrable (fun x ↦ exp ((f d).val x)) μ → decode (T d) μ = μ.tilted (f d)) ↔
    ∃! ψ : Set.range T → Class H, ∀ d, ψ ⟨T d, d, rfl⟩ = (constantSubspace H).mkQ (f d) := by
  classical
  constructor
  · rintro ⟨decode, he⟩
    exact unique_factor T f fun _ _ ht ↦
      minimal_sufficiency (fun d ↦ (f d : H → ℝ)) (fun d ↦ (f d).property) T decode he ht
  · rintro ⟨ψ, hψ, _⟩
    exact ⟨decoderOfFactor T ψ, fun d μ _ _ ↦ decode_of_factor T f ψ hψ d μ⟩

/-- Part (ii) in likelihood coordinates. For positive likelihoods under a probability
prior, integrability expresses finiteness of their (strictly positive) normalizer. -/
theorem likelihood_reconstruction_iff (T : D → S) (m : D → H → ℝ)
    (hm : ∀ d, Measurable (m d)) (hp : ∀ d x, 0 < m d x) :
    (∃ decode : S → Measure H → Measure H, ∀ d (μ : Measure H) [IsProbabilityMeasure μ],
      Integrable (m d) μ → decode (T d) μ = μ.tilted (log ∘ m d)) ↔
    ∃! ψ : Set.range T → Class H, ∀ d,
      ψ ⟨T d, d, rfl⟩ = (constantSubspace H).mkQ (logLikelihood (m d) (hm d)) := by
  simpa [logLikelihood, Function.comp_def, exp_log, hp] using
    exact_reconstruction_iff T (fun d ↦ logLikelihood (m d) (hm d))

/-- Part (iii). For a disjoint union with product likelihood, the induced range map is
additive at the merged code. No merge law is required away from such pairs. -/
theorem merge_factor (T : D → S) (m : D → H → ℝ) (hm : ∀ d, Measurable (m d))
    (hp : ∀ d x, 0 < m d x) (ψ : Set.range T → Class H)
    (hψ : ∀ d, ψ ⟨T d, d, rfl⟩ = (constantSubspace H).mkQ (logLikelihood (m d) (hm d)))
    (merge : S → S → S) {a b ab : D} (ht : T ab = merge (T a) (T b))
    (product : ∀ x, m ab x = m a x * m b x) :
    ψ ⟨merge (T a) (T b), ab, ht⟩ = ψ ⟨T a, a, rfl⟩ + ψ ⟨T b, b, rfl⟩ := by
  simp only [← ht, hψ, ← map_add]
  apply congrArg
  apply Subtype.ext
  funext x
  exact (congrArg log (product x)).trans (Real.log_mul (hp a x).ne' (hp b x).ne')

/-- Appendix remark. A single full-support prior identifies the class at every point
and the unique range map. Measurability of the likelihood is explicit. -/
theorem full_support_identification [TopologicalSpace H] (μ : Measure H)
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (m : D → H → ℝ)
    (hm : ∀ d, Measurable (m d)) (hc : ∀ d, Continuous (m d)) (hp : ∀ d x, 0 < m d x)
    (hi : ∀ d, Integrable (m d) μ) (T : D → S) (decode : S → Measure H)
    (he : ∀ d, decode (T d) = μ.tilted (log ∘ m d)) :
    (∀ u v, T u = T v → ∃ c : ℝ, 0 < c ∧ ∀ x, m u x = c * m v x) ∧
    ∃! ψ : Set.range T → Class H, ∀ d,
      ψ ⟨T d, d, rfl⟩ = (constantSubspace H).mkQ (logLikelihood (m d) (hm d)) := by
  have hlog (d : D) : Continuous (log ∘ m d) := (hc d).log fun x ↦ (hp d x).ne'
  have hint (d : D) : Integrable (fun x ↦ exp ((log ∘ m d) x)) μ := by
    simpa [Function.comp_def, exp_log, hp] using hi d
  have identify (u v : D) (h : T u = T v) : SameEvidence (log ∘ m u) (log ∘ m v) :=
    continuous_faithful μ (hlog u) (hlog v) (hint u) (hint v) (by rw [← he, ← he, h])
  refine ⟨?_, unique_factor T (fun d ↦ logLikelihood (m d) (hm d)) identify⟩
  intro u v h
  obtain ⟨b, hb⟩ := identify u v h
  refine ⟨exp b, exp_pos b, fun x ↦ ?_⟩
  have hx : log (m u x) = b + log (m v x) := (sub_eq_iff_eq_add.mp (hb x))
  simpa [exp_add, exp_log, hp] using congrArg exp hx

private instance classHausdorff : T2Space (Class H) := by
  have hclosed := (constants H).isClosed_of_finiteDimensional
  let : IsClosed ((constantSubspace H) : Set (LogFunction H)) :=
    hclosed.preimage (continuous_subtypeVal : Continuous ((↑) : LogFunction H → (H → ℝ)))
  infer_instance

/-- Linear reconstruction and the representative formula in the quotient of measurable functions. -/
theorem linear_reconstruction {K : ℕ} (Ψ : (Fin K → ℝ) → Class H) (hc : Continuous Ψ)
    (ha : ∀ u v, Ψ (u + v) = Ψ u + Ψ v) :
    (∃ L : (Fin K → ℝ) →L[ℝ] Class H, ⇑L = Ψ) ∧
    ∀ φ : Fin K → LogFunction H,
      (∀ i, (constantSubspace H).mkQ (φ i) = Ψ (Pi.basisFun ℝ (Fin K) i)) →
      ∀ c, Ψ c = (constantSubspace H).mkQ (∑ i, c i • φ i) ∧
        ∀ g : LogFunction H, (constantSubspace H).mkQ g = Ψ c →
          ∃ a : ℝ, ∀ x, g.val x = (∑ i, c i * (φ i).val x) + a := by
  let f : (Fin K → ℝ) →+ Class H :=
    { toFun := Ψ, map_add' := ha, map_zero' := by
        have h := ha 0 0
        simpa using (add_right_cancel (show Ψ 0 + Ψ 0 = 0 + Ψ 0 by simpa using h.symm)) }
  let L := f.toRealLinearMap hc
  refine ⟨⟨L, rfl⟩, fun φ hφ c ↦ ?_⟩
  have hclass : Ψ c = (constantSubspace H).mkQ (∑ i, c i • φ i) := calc
    L c = L (∑ i, c i • Pi.basisFun ℝ (Fin K) i) :=
      congrArg L ((Pi.basisFun ℝ (Fin K)).sum_repr c).symm
    _ = _ := by simp only [map_sum, map_smul, hφ]; rfl
  refine ⟨hclass, fun g hg ↦ ?_⟩
  obtain ⟨a, ha⟩ := (class_eq_iff _ _).mp (hg.trans hclass)
  exact ⟨a, fun x ↦ by simpa [sub_eq_iff_eq_add, add_comm, Finset.sum_apply] using ha x⟩

end Camel.Reanalysis
