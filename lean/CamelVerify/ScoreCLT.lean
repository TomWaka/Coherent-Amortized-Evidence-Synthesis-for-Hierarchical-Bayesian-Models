module

public import CamelVerify.MaternContrast
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.CramerWold
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Central limit theorem for a centered finite-dimensional iid score with
its actual matrix of second moments. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Matrix
open scoped RealInnerProductSpace Topology ENNReal

namespace Camel.ScoreCLT

/-- The normalized sum of iid centered Euclidean vectors converges to the
multivariate Gaussian with their matrix of second moments, including singular
information. The proof uses scalar CLTs in all Cramér–Wold directions. -/
theorem centered_clt {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω] {d : ℕ}
    (P : Measure D) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : ℕ → Ω → D) (law : ∀ j, HasLaw (s j) P μ) (ind : iIndepFun s μ)
    (v : D → EuclideanSpace ℝ (Fin d)) (hv : MemLp v 2 P) (zero : ∫ w, v w ∂P = 0) :
    let I : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ ∫ w, v w i * v w j ∂P
    I.PosSemidef ∧ TendstoInDistribution (fun (J : ℕ) ω ↦ (√(J:ℝ))⁻¹ • ∑ j : Fin J, v (s j.val ω))
      atTop id (fun _ ↦ μ) (multivariateGaussian 0 I) := by
  intro I
  let c := fun (i : Fin d) w ↦ v w i
  have cv (i j) : covariance (c i) (c j) P = I i j := by
    have cz (i : Fin d) : ∫ w, c i w ∂P = 0 := by
      calc _ = (EuclideanSpace.proj i) (∫ w, v w ∂P) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hv.integrable (by norm_num))
           _ = _ := by rw [zero,map_zero]
    rw [covariance_eq_sub (hv.eval_piLp i) (hv.eval_piLp j),cz,zero_mul,sub_zero]
    rfl
  have ps : I.PosSemidef := MaternAnalytic.correlation_psd P c (fun i ↦ hv.eval_piLp i) I 1 zero_lt_one
    (fun i j ↦ by simpa using cv i j)
  refine ⟨ps,?_⟩
  let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) I
  let σ := P.map v
  have hσ : HasLaw v σ P := ⟨hv.aemeasurable,rfl⟩
  have vs (j) : HasLaw (fun w ↦ v (s j w)) σ μ := hσ.comp (law j)
  have mΔ (J : ℕ) : AEMeasurable (fun ω ↦ (√(J:ℝ))⁻¹ • ∑ j : Fin J, v (s j.val ω)) μ :=
    (Finset.aemeasurable_fun_sum Finset.univ fun (j : Fin J) _ ↦ (vs j.val).aemeasurable).const_smul ((√(J:ℝ))⁻¹)
  apply (tendstoInDistribution_iff_tendstoInDistribution_inner (P' := G) aemeasurable_id mΔ).mpr
  intro t
  let L := innerSL ℝ t
  let X := fun j ω ↦ L (v (s j ω))
  have ht : MemLp (fun w ↦ L (v w)) 2 P := hv.const_inner t
  have hX := (law 0).memLp_comp ht
  have mean : ∫ ω, X 0 ω ∂μ = 0 := by
    calc _ = ∫ w, L (v w) ∂P := (law 0).integral_comp ht.aestronglyMeasurable
         _ = L (∫ w, v w ∂P) := L.integral_comp_comm (hv.integrable (by norm_num))
         _ = 0 := by rw [zero,map_zero]
  have indep : iIndepFun X μ := ind.comp₀ (fun _ d ↦ L (v d)) (fun j ↦ (law j).aemeasurable)
    (fun j ↦ by rw [(law j).map_eq]; exact ht.aemeasurable)
  have idd (j) : IdentDistrib (X j) (X 0) μ μ := ((vs j).identDistrib (vs 0)).comp L.measurable
  have bil := covarianceBilin_apply_pi (X := c) (fun i ↦ hv.eval_piLp i) t t
  change covarianceBilin σ t t = _ at bil
  have hprod : t.ofLp ⬝ᵥ (I *ᵥ t.ofLp) = covarianceBilin σ t t := by
    rw [bil,dot_mulVec_eq_sum_sum]
    simp_rw [cv]
    rw [Finset.sum_comm]
    congr 1
    funext i
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hvid : MemLp id 2 σ := (memLp_map_measure_iff aestronglyMeasurable_id hv.aemeasurable).mpr hv
  have vv : variance L G = variance (X 0) μ := by
    change variance (fun x ↦ ⟪t,x⟫) G = _
    rw [← covarianceBilin_self IsGaussian.memLp_two_id,covarianceBilin_multivariateGaussian ps,hprod,
      covarianceBilin_self hvid,← (vs 0).map_eq]
    exact variance_map L.measurable.aemeasurable (vs 0).aemeasurable
  have hG : HasLaw L (gaussianReal 0 (variance (X 0) μ).toNNReal) G := by
    refine ⟨L.measurable.aemeasurable,?_⟩
    rw [IsGaussian.map_eq_gaussianReal,vv]
    congr 1
    calc (∫ y, L y ∂G) = L (∫ y, y ∂G) := L.integral_comp_comm IsGaussian.integrable_fun_id
         _ = 0 := by simp [G]
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub hG hX indep idd
  simp_rw [mean,mul_zero,sub_zero] at clt
  convert clt using 1
  · funext J ω
    simp only [real_inner_smul_left,sum_inner]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ⟪v (s j ω),t⟫) J]
    simp [X,L,real_inner_comm]
  · funext y
    exact real_inner_comm t y

/-- A finite-dimensional weak limit controls the score norm uniformly over the
sequence, with the model-independent definitions of laws and probability tails. -/
theorem norm_tight {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (G : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure G]
    (h : TendstoInDistribution X atTop id (fun _ ↦ μ) G) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ J, μ.real {ω | M < ‖X J ω‖} < δ := by
  let ν := fun j ↦ μ.map (X j)
  have prob (j) : IsProbabilityMeasure (ν j) := (Measure.isProbabilityMeasure_map_iff (h.forall_aemeasurable j)).mpr inferInstance
  have tight : IsTightMeasureSet (Set.range ν) := isTightMeasureSet_of_tendsto_charFun
    (continuous_charFun (μ := G.map id)).continuousAt h.tendsto_charFun
  intro δ hδ
  have small := (tendsto_order.mp (tendsto_measure_norm_gt_of_isTightMeasureSet tight)).2
    (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨M,hM,hm⟩ := (small.and (eventually_gt_atTop (0:ℝ))).exists
  refine ⟨M,hm,fun j ↦ ?_⟩
  have le : ν j {x | M < ‖x‖} ≤ ⨆ m ∈ Set.range ν, m {x | M < ‖x‖} :=
    le_iSup_of_le (ν j) (le_iSup_of_le ⟨j,rfl⟩ le_rfl)
  have lt := le.trans_lt hM
  dsimp [ν] at lt
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable j) (measurableSet_lt measurable_const measurable_norm)] at lt
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr lt |>.trans_eq
    (ENNReal.toReal_ofReal hδ.le)

open MaternScoreTail MaternAnalytic MaternDeployment

/-- Both conclusions of the exact-score CLT for iid random-size Matérn groups.
The covariance is the actual score-product expectation in the manuscript. -/
theorem gp_score_clt {Ω G L : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [PseudoMetricSpace L]
    {sites : Set L} (hc : IsCompact sites)
    (N p : ℕ) (Θ : Set (Parameter (p+3))) (hcΘ : IsCompact Θ)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ Θ, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          exp (z ⟨p, by omega⟩) * Matern.corr (sqrt 3 * dist (l i) (l j) * exp (-z ⟨p+1,by omega⟩))) 
    (Q : Measure G) [IsProbabilityMeasure Q] (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (truth : Θ)
    (κ : Θ → Kernel G (Parameter N)) [∀ z, IsMarkovKernel (κ z)]
    (law : ∀ (z : Θ) g, κ z g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z.val ⟨p+1, by omega⟩) (exp (z.val ⟨p, by omega⟩)) (exp (z.val ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (obs : ObservedGroup (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1)
      (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1))
    (mX : Measurable (fun g ↦ ‖X g‖))
    (hx : truth.val ∈ interior Θ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : ℕ → Ω → G × Parameter N) (lawS : ∀ j, HasLaw (s j) (Q ⊗ₘ κ truth) μ) (ind : iIndepFun s μ) :
    let f := fun (w : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.ofLp
    let P := Q ⊗ₘ κ truth
    let score := fun w ↦ gradient (f w) truth.val
    let I : Matrix (Fin (p+3)) (Fin (p+3)) ℝ := fun i j ↦ ∫ w, score w i * score w j ∂P
    let Δ := fun (J : ℕ) ω ↦ (√(J:ℝ))⁻¹ • ∑ j : Fin J, score (s j.val ω)
    I.PosSemidef ∧ TendstoInDistribution Δ atTop id (fun _ ↦ μ) (multivariateGaussian 0 I) ∧
      ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ J, μ.real {ω | M < ‖Δ J ω‖} < δ := by
  intro f P score I Δ
  obtain ⟨mem,zero⟩ := MaternContrast.gp_centered_score hc N p Θ hcΘ model Q n hn loc hl X B bX truth κ law obs mX hx
  obtain ⟨ps,clt⟩ := centered_clt P μ s lawS ind score mem zero
  exact ⟨ps,clt,norm_tight μ Δ (multivariateGaussian (0 : Parameter (p+3)) I) clt⟩

end Camel.ScoreCLT
