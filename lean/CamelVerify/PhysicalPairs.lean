module

public import CamelVerify.MaternCentering
public import CamelVerify.DeploymentRisk

/-! Observable physical quadrature pairs for a variable-size Matérn training group. -/
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace Camel.PhysicalPairs
open ChebyshevReconstruction MaternScoreTail MaternSpectral ClusterExperiment

noncomputable def point {d : ℕ} (lo hi : Fin d → ℝ) (w : ∀ i, lo i < hi i) (v : Cube d) : Parameter d :=
  WithLp.toLp 2 (Spectral.boxAffine lo hi w (fun i ↦ (v i : ℝ)))

theorem point_mem {d : ℕ} (lo hi : Fin d → ℝ) (w : ∀ i, lo i < hi i) (v : Cube d) :
    point lo hi w v ∈ box lo hi := by
  intro i
  change _ ≤ (lo i+hi i)/2 + (hi i-lo i)/2*(v i : ℝ) ∧ (lo i+hi i)/2 + (hi i-lo i)/2*(v i : ℝ) ≤ hi i
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr (w i).le)
    (show 0 ≤ (v i:ℝ)+1 by linarith [(v i).2.1]),
    mul_nonneg (sub_nonneg.mpr (w i).le) (sub_nonneg.mpr (v i).2.2)]

private theorem point_cont {d : ℕ} (lo hi : Fin d → ℝ) (w : ∀ i, lo i < hi i) :
    Continuous (point lo hi w) := (PiLp.continuous_toLp _ _).comp (continuous_pi fun i ↦
      show Continuous (fun v : Cube d ↦ (lo i+hi i)/2 + (hi i-lo i)/2*(v i : ℝ)) by fun_prop)

abbrev Pair (d : ℕ) := Cube d × Cube d
noncomputable abbrev pairLaw (d : ℕ) := (cubeLaw d).prod (cubeLaw d)
noncomputable def feature (d m : ℕ) (i : Fin (Fintype.card (Dictionary.Index d m))) (z : Pair d) :=
  tensorFn (Dictionary.index d m i) z.1 - tensorFn (Dictionary.index d m i) z.2
noncomputable def label {D : Type*} {d : ℕ} (lo hi : Fin d → ℝ) (width : ∀ i, lo i < hi i)
    (g : D → (Fin d → ℝ) → ℝ) (z : D × Pair d) :=
  g z.1 (point lo hi width z.2.1).ofLp - g z.1 (point lo hi width z.2.2).ofLp

/-- The rectangular quadrature normalization gives Gram matrix 2I and the same
training oracle as the physical arcsine pair formula. -/
theorem pair_oracle {D : Type*} [MeasurableSpace D] {d : ℕ} (lo hi : Fin d → ℝ)
    (width : ∀ i, lo i < hi i) (m : ℕ) (g : D → (Fin d → ℝ) → ℝ)
    (hL : ∀ w, MemLp (fun v ↦ g w (point lo hi width v).ofLp) 2 (cubeLaw d)) :
    (∀ i, (gram_hermitian (pairLaw d) (feature d m)).eigenvalues i = 2) ∧ ∀ w,
      oracle (pairLaw d) (feature d m) (label lo hi width g) w = SpectralTail.coefficients d m
        (moment lo hi width (g w)) := by
  let idx := Dictionary.index d m
  let φ := fun i ↦ tensorFn (idx i)
  let emb := fun v : Cube d ↦ fun i ↦ (v i : ℝ)
  have ce : Continuous emb := by dsimp [emb]; fun_prop
  have inj : Function.Injective emb := fun x y e ↦ funext fun i ↦ Subtype.ext (congrFun e i)
  have int (F : (Fin d → ℝ) → ℝ) := (cubeLaw_map d).integral_comp (ce.isClosedEmbedding inj).measurableEmbedding F
  have l2 i : MemLp (φ i) 2 (cubeLaw d) := (Spectral.tensor_L2 (idx i)).comp_measurePreserving (cubeLaw_map d)
  have zero i : ∫ v, φ i v ∂cubeLaw d = 0 := (int _).trans (Spectral.tensor_centered (Dictionary.index_ne_zero d m i))
  have orth i j : ∫ v, φ i v * φ j v ∂cubeLaw d = if i=j then 1 else 0 := by
    apply (int (fun x ↦ Spectral.tensor (idx i) x * Spectral.tensor (idx j) x)).trans
    simpa only [idx, (Dictionary.index_injective d m).eq_iff] using Spectral.tensor_orthogonality (idx i) (idx j)
  have gram : Projection.gram (pairLaw d) (feature d m) = (2:ℝ) • 1 :=
    (Projection.pair_gram l2 zero orth).trans (by simp [two_smul])
  constructor
  · intro i
    let h := gram_hermitian (pairLaw d) (feature d m)
    let b := h.eigenvectorBasis
    have eqn : (2:ℝ) • b i = h.eigenvalues i • b i := by
      apply WithLp.ofLp_injective 2
      have act := congrArg (fun M ↦ Matrix.mulVec M (b i).ofLp) gram
      change _ = ((2:ℝ) • 1 : Matrix _ _ ℝ).mulVec (b i).ofLp at act
      rw [Matrix.smul_mulVec,Matrix.one_mulVec] at act
      exact act.symm.trans (h.mulVec_eigenvectorBasis i)
    exact (smul_left_injective ℝ (b.orthonormal.ne_zero i) eqn).symm
  · intro w
    let c := fun i ↦ moment lo hi width (g w) (idx i)
    have mom : Projection.moment (pairLaw d) (feature d m) (fun z ↦ label lo hi width g (w,z)) = (2:ℝ) • c := by
      funext i
      have mom := Projection.pair_moment (l2 i) (hL w)
      simp only [zero,zero_mul,sub_zero] at mom
      apply mom.trans
      change 2 * coefficient (fun v ↦ g w (point lo hi width v).ofLp) (idx i) = 2 * c i
      exact congrArg (2 * ·) (physical_coefficient lo hi width (g w) (idx i))
    let := invertibleOfNonzero (by norm_num : (2:ℝ) ≠ 0)
    unfold oracle
    rw [gram,mom,Matrix.inv_smul _ _ (by simp),Matrix.smul_mulVec]
    simp [SpectralTail.coefficients,c,idx,invOf_eq_inv,smul_smul]

theorem observable_labels {D L : Type*} [MeasurableSpace D] [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : PhysicalCertificate.GPModel N sites lo hi)
    (n : D → ℕ) (hn : ∀ w, n w ≤ N) (loc : (w : D) → Fin (n w) → L)
    (hl : ∀ w i, loc w i ∈ sites) (Y : (w : D) → Parameter (n w))
    (X : (w : D) → Parameter p →L[ℝ] Parameter (n w)) (obs : ObservedGroup n loc Y X) :
    let g := fun w ↦ groupLogLik (loc w) (Y w) (X w)
    Measurable (label lo hi width g) ∧
    (∀ w, MemLp (fun v ↦ g w (point lo hi width v).ofLp) 2 (cubeLaw (p+3))) ∧
    ∀ m w, pairCoefficients lo hi width m (g w) = SpectralTail.coefficients (p+3) m (moment lo hi width (g w)) := by
  intro g
  obtain ⟨_,_,_,_,_,_,_,_,series⟩ := gp_posterior_inputs hc N p lo hi width model
  let pt := point lo hi width
  have data w := series _ (hn w) (loc w) (hl w) (Y w) (X w)
  let F := fun (w : D × Cube (p+3)) ↦ g w.1 (pt w.2).ofLp
  have mF : Measurable F := by
    apply measurable_of_tendsto_metrizable (f := fun m (w : D × Cube (p+3)) ↦
      SpectralTail.polynomial m (moment lo hi width (g w.1)) (slope lo hi) (offset lo hi) (pt w.2))
    · intro m
      apply Finset.measurable_fun_sum
      intro k _
      exact ((group_moment_measurable _ _ _ _ obs lo hi width k).comp measurable_fst).mul
        (((Dictionary.tensor_contDiff k (slope lo hi) (offset lo hi)).continuous.comp
          (point_cont lo hi width)).measurable.comp measurable_snd)
    · exact tendsto_pi_nhds.mpr (fun w ↦ (data w.1).2.1 _ (point_mem lo hi width w.2))
  refine ⟨(mF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
    (mF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))),?_,fun m w ↦ (data w).2.2.2 m⟩
  intro w
  have cont : Continuous (fun v ↦ g w (pt v).ofLp) := continuous_iff_continuousAt.mpr
    (fun v ↦ ((data w).2.2.1 _ (point_mem lo hi width v)).continuousAt.comp
      (point_cont lo hi width).continuousAt)
  exact cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Camel.PhysicalPairs
