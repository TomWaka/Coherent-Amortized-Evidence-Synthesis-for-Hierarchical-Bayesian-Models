module

public import CamelVerify.Examples
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Tilted

/-! Posterior variance in the manuscript's normal random-intercept replication example. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace Camel.NormalReplication

private theorem fuse (a b x : ℝ) (v w : NNReal) (hv : 0 < v) (hw : 0 < w) :
    gaussianPDFReal a v x * gaussianPDFReal b w x =
      gaussianPDFReal a (v+w) b *
        gaussianPDFReal ((a*w+b*v)/(v+w)) (v*w/(v+w)) x := by
  have vp : 0 < (v : ℝ) := hv
  have wp : 0 < (w : ℝ) := hw
  have h : 0 < (v:ℝ)+w := by positivity
  have pr : sqrt (2*π*v) * sqrt (2*π*w) =
      sqrt (2*π*(v+w)) * sqrt (2*π*((v:ℝ)*w/(v+w))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have expo : -(x-a)^2 / (2*v) + -(x-b)^2 / (2*w) =
      -(b-a)^2 / (2*(v+w)) + -(x-(a*w+b*v)/(v+w))^2 / (2*((v:ℝ)*w/(v+w))) := by
    field_simp; ring
  simp only [gaussianPDFReal_def, NNReal.coe_add,NNReal.coe_div,NNReal.coe_mul]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (sqrt _ )⁻¹ (exp _) (sqrt _)⁻¹ (exp _),
    ← mul_inv, ← mul_inv, ← exp_add, ← exp_add, pr,expo]

private theorem factors {ι : Type*} (s : Finset ι) (a : ℝ) (v : NNReal) (hv : 0 < v)
    (b : ι → ℝ) (w : ι → NNReal) (hw : ∀ i, 0 < w i) :
    ∃ (c m : ℝ) (V : NNReal), 0 < c ∧ 0 < V ∧
      (V : ℝ)⁻¹ = (v : ℝ)⁻¹ + ∑ i ∈ s, ((w i : NNReal) : ℝ)⁻¹ ∧
      ∀ x, gaussianPDFReal a v x * ∏ i ∈ s, gaussianPDFReal (b i) (w i) x = c * gaussianPDFReal m V x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,a,v,one_pos,hv,by simp,by simp⟩
  | insert i s hi ih =>
    obtain ⟨c,m,V,hc,hV,prec,h⟩ := ih
    let U := V*w i/(V+w i)
    have vp : 0 < (V:ℝ) := hV
    have wp : 0 < (w i : ℝ) := hw i
    refine ⟨c * gaussianPDFReal m (V+w i) (b i),
      (m*w i+b i*V)/(V+w i),U,mul_pos hc (gaussianPDFReal_pos _ _ _ (by positivity)),
      div_pos (mul_pos hV (hw i)) (add_pos hV (hw i)),?_,?_⟩
    · rw [Finset.sum_insert hi]
      have eqn : ((U : NNReal):ℝ)⁻¹ = (V:ℝ)⁻¹ + (w i:ℝ)⁻¹ := by
        dsimp [U]; field_simp; ring
      linarith
    · intro x
      rw [Finset.prod_insert hi, mul_left_comm, h, ← mul_assoc, mul_comm _ c, mul_assoc,
        mul_comm (gaussianPDFReal (b i) _ x), fuse _ _ _ _ _ hV (hw i), ← mul_assoc]

noncomputable def groupEvidence {n : ℕ} (τ σ : NNReal) (y : Fin n → ℝ) (μ : ℝ) :=
  ∫ θ, ∏ i, gaussianPDFReal θ σ (y i) ∂gaussianReal μ τ

private theorem reverse_pdf (a x : ℝ) (v : NNReal) : gaussianPDFReal x v a = gaussianPDFReal a v x := by
  simp only [gaussianPDFReal_def]; rw [← neg_sub a x, neg_sq]

/-- Integrating the shared random intercept leaves one Gaussian likelihood factor
with variance `τ + σ/n`, where `τ` and `σ` denote the two variances. -/
theorem group_evidence {n : ℕ} (hn : 0 < n) (τ σ : NNReal) (hσ : 0 < σ) (y : Fin n → ℝ) :
    ∃ c m : ℝ, 0 < c ∧ ∀ μ, groupEvidence τ σ y μ = c * gaussianPDFReal m (τ+σ/n) μ := by
  classical
  let i : Fin n := ⟨0,hn⟩
  let s := Finset.univ.erase i
  obtain ⟨c,m,V,hc,hV,prec,h⟩ := factors s (y i) σ hσ y (fun _ ↦ σ) (fun _ ↦ hσ)
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have sp : (σ:ℝ) ≠ 0 := (show 0 < (σ:ℝ) from hσ).ne'
  have eqV : V = σ/n := by
    have card : s.card+1 = n := by simp [s]; omega
    have pc : (V:ℝ)⁻¹ = n*(σ:ℝ)⁻¹ := by
      simp only [Finset.sum_const,nsmul_eq_mul] at prec
      have hr : (s.card:ℝ)+1 = n := by exact_mod_cast card
      rw [← hr]; linarith
    apply NNReal.eq
    push_cast
    rw [← inv_inj,pc]; field_simp
  have ker θ : (∏ j, gaussianPDFReal θ σ (y j)) = c*gaussianPDFReal m V θ := by
    have rev (j : Fin n) : gaussianPDFReal θ σ (y j) = gaussianPDFReal (y j) σ θ := reverse_pdf _ _ _
    simp_rw [rev]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    exact h θ
  refine ⟨c,m,hc,?_⟩
  intro μ
  rw [← eqV,groupEvidence]
  simp_rw [ker,integral_const_mul]
  by_cases ht : τ = 0
  · simp [ht, stronglyMeasurable_gaussianPDFReal]
  · rw [integral_gaussianReal_eq_integral_smul ht]
    simp only [smul_eq_mul]
    simp_rw [fuse _ _ _ _ _ (pos_iff_ne_zero.mpr ht) hV, integral_const_mul]
    rw [integral_gaussianPDFReal_eq_one _ (by positivity), mul_one,reverse_pdf μ]

/-- The normalized update of the actual Gaussian prior by all integrated group likelihoods. -/
noncomputable def posterior {J : ℕ} (n : Fin J → ℕ) (μ₀ : ℝ) (v τ σ : NNReal)
    (y : (j : Fin J) → Fin (n j) → ℝ) : Measure ℝ :=
  let evidence := fun μ ↦ ∏ j, groupEvidence τ σ (y j) μ
  (gaussianReal μ₀ v).tilted (fun μ ↦ log (evidence μ))

theorem posterior_law {J : ℕ} (n : Fin J → ℕ) (hn : ∀ j, 0 < n j) (μ₀ : ℝ)
    (v τ σ : NNReal) (hv : 0 < v) (hs : 0 < σ) (y : (j : Fin J) → Fin (n j) → ℝ) :
    ∃ (m : ℝ) (V : NNReal), 0 < V ∧
      (V:ℝ)⁻¹ = (v:ℝ)⁻¹ + ∑ j, ((τ:ℝ)+σ/n j)⁻¹ ∧
      posterior n μ₀ v τ σ y = gaussianReal m V := by
  classical
  choose c b hc h using fun j ↦ group_evidence (hn j) τ σ hs (y j)
  let w := fun j ↦ τ + σ/n j
  have hw (j) : 0 < w j := add_pos_of_nonneg_of_pos (zero_le : 0 ≤ τ) (div_pos hs (by exact_mod_cast hn j))
  obtain ⟨k,m,V,hk,hV,prec,kern⟩ := factors Finset.univ μ₀ v hv b w hw
  refine ⟨m,V,hV,by simpa [w] using prec,?_⟩
  let f := fun μ ↦ ∏ j, groupEvidence τ σ (y j) μ
  let C := (∏ j, c j)*k
  have cp : 0 < C := mul_pos (Finset.prod_pos fun i _ ↦ hc i) hk
  have pos μ : 0 < f μ := Finset.prod_pos fun i _ ↦ by
    rw [h i μ]; exact mul_pos (hc i) (gaussianPDFReal_pos _ _ _ (hw i).ne')
  have dens μ : gaussianPDFReal μ₀ v μ * f μ = C * gaussianPDFReal m V μ := by
    dsimp only [f]; simp_rw [h]; rw [Finset.prod_mul_distrib, mul_left_comm,kern μ]
    ring
  have normal : ∫ μ, f μ ∂gaussianReal μ₀ v = C := by
    rw [integral_gaussianReal_eq_integral_smul hv.ne']
    simp only [smul_eq_mul,dens,integral_const_mul,integral_gaussianPDFReal_eq_one _ hV.ne',mul_one]
  ext s ms
  change (gaussianReal μ₀ v).tilted (fun μ ↦ log (f μ)) s = _
  rw [tilted_apply_eq_ofReal_integral' _ ms,gaussianReal_apply_eq_integral _ hV.ne']
  simp_rw [exp_log (pos _)]
  rw [normal,gaussianReal_of_var_ne_zero _ hv.ne',
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top) _ ms]
  apply congrArg ENNReal.ofReal
  apply setIntegral_congr_fun ms
  intro μ _
  simp only [smul_eq_mul,toReal_gaussianPDF]
  rw [← mul_div_assoc,dens]; field_simp

/-- Equation (730) and the positive lower bound for every choice of positive group sizes. -/
theorem variance_formula {J : ℕ} (n : Fin J → ℕ) (hn : ∀ j, 0 < n j) (μ₀ : ℝ)
    (v τ σ : NNReal) (hv : 0 < v) (hs : 0 < σ) (y : (j : Fin J) → Fin (n j) → ℝ) :
    let var := ProbabilityTheory.variance id (posterior n μ₀ v τ σ y)
    var = ((v:ℝ)⁻¹ + ∑ j, ((τ:ℝ)+σ/n j)⁻¹)⁻¹ ∧
      (0 < τ → 0 < ((v:ℝ)⁻¹ + J*(τ:ℝ)⁻¹)⁻¹ ∧ ((v:ℝ)⁻¹ + J*(τ:ℝ)⁻¹)⁻¹ ≤ var) := by
  obtain ⟨m,V,_,prec,law⟩ := posterior_law n hn μ₀ v τ σ hv hs y
  simp only [law,variance_id_gaussianReal]
  have eqn := congrArg Inv.inv prec
  simp only [inv_inv] at eqn
  refine ⟨eqn, fun ht ↦ ?_⟩
  rw [eqn]
  exact Examples.fixed_group_variance n (inv_pos.mpr hv) ht (NNReal.coe_nonneg σ)

open Filter
open scoped Topology

/-- The positive saturation level is attained as all group sizes diverge, with arbitrary data. -/
theorem saturation_limit {J : ℕ} (n : ℕ → Fin J → ℕ) (hn : ∀ r j, 0 < n r j)
    (sizes : ∀ j, Tendsto (fun r ↦ n r j) atTop atTop) (μ₀ : ℝ)
    (v τ σ : NNReal) (hv : 0 < v) (ht : 0 < τ) (hs : 0 < σ)
    (y : (r : ℕ) → (j : Fin J) → Fin (n r j) → ℝ) :
    Tendsto (fun r ↦ ProbabilityTheory.variance id (posterior (n r) μ₀ v τ σ (y r)))
      atTop (𝓝 (((v:ℝ)⁻¹ + J*(τ:ℝ)⁻¹)⁻¹)) := by
  have coord (j : Fin J) : Tendsto (fun r ↦ ((τ:ℝ) + σ/n r j)⁻¹) atTop (𝓝 (τ:ℝ)⁻¹) := by
    have small := (tendsto_const_div_atTop_nhds_zero_nat (σ:ℝ)).comp (sizes j)
    have lim : Tendsto (fun r ↦ (τ:ℝ) + σ/n r j) atTop (𝓝 (τ:ℝ)) := by
      simpa using (tendsto_const_nhds (x := (τ:ℝ))).add small
    exact lim.inv₀ (ne_of_gt (show 0 < (τ:ℝ) from ht))
  have sum := tendsto_finsetSum Finset.univ fun j _ ↦ coord j
  have prec : Tendsto (fun r ↦ (v:ℝ)⁻¹ + ∑ j, ((τ:ℝ) + σ/n r j)⁻¹) atTop
      (𝓝 ((v:ℝ)⁻¹ + J*(τ:ℝ)⁻¹)) := by
    simpa using (tendsto_const_nhds (x := (v:ℝ)⁻¹)).add sum
  simp_rw [(variance_formula _ (hn _) μ₀ v τ σ hv hs _).1]
  exact prec.inv₀ (ne_of_gt (add_pos_of_pos_of_nonneg (inv_pos.mpr hv) (by positivity)))

/-- With one group, unit prior and noise variances and zero between-group variance,
the posterior variance actually converges to zero. -/
theorem zero_between_limit (μ₀ : ℝ) (y : (r : ℕ) → Fin 1 → Fin (r+1) → ℝ) :
    Tendsto (fun r ↦ ProbabilityTheory.variance id
      (posterior (fun _ : Fin 1 ↦ r+1) μ₀ 1 0 1 (y r))) atTop (𝓝 0) := by
  have eqn (r : ℕ) : ProbabilityTheory.variance id
      (posterior (fun _ : Fin 1 ↦ r+1) μ₀ 1 0 1 (y r)) = 1/((r+2 : ℕ):ℝ) := by
    rw [(variance_formula _ (fun _ ↦ Nat.succ_pos _) μ₀ 1 0 1 zero_lt_one zero_lt_one (y r)).1]
    simp [one_div]; ring_nf
  simp_rw [eqn]
  exact (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 2)

end Camel.NormalReplication
