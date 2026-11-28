module

public import CamelVerify.MaternScoreTail
public import CamelVerify.GaussianTruncation
public import CamelVerify.ConditionalDensity

/-! Off-truncation risk for the physical Matérn pairwise oracle. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace Camel.MaternDeployment

open Camel.MaternScoreTail

/-- The active coordinates of a zero-padded response, in their original order. -/
noncomputable def active {n N : ℕ} (h : n ≤ N) (y : Parameter N) : Parameter n :=
  WithLp.toLp 2 (fun i ↦ y (Fin.castLE h i))

theorem active_sq_le {n N : ℕ} (h : n ≤ N) (y : Parameter N) :
    ‖active h y‖^2 ≤ ‖y‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  let e := Fin.castLEEmb h
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
    (f := fun j ↦ (y j)^2) (fun _ _ _ ↦ sq_nonneg _)
  simpa [Finset.sum_map, e, active] using sub

/-- Equation `eq:app-truncation-tail-rate` under the manuscript group law.
Both constants precede the degree, cutoff and realized radially bounded learner. -/
theorem gp_coefficient_loss_tail {L G : Type*} [PseudoMetricSpace L] [MeasurableSpace G]
    {sites : Set L} (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ)
    (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩)))
    (Q : Measure G) [IsProbabilityMeasure Q] (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (z : Parameter (p+3)) (hz : z ∈ box lo hi)
    (κ : Kernel G (Parameter N)) [IsMarkovKernel κ]
    (law : ∀ g, κ g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z ⟨p+1, by omega⟩) (exp (z ⟨p, by omega⟩)) (exp (z ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (F : ℝ) (hF : 0 ≤ F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ T ≥ 1, ∀ m : ℕ,
      ∀ f : G × Parameter N → Parameter (Fintype.card (Dictionary.Index (p+3) m)),
      (∀ w, ‖f w‖ ≤ F * (1+T^2)) →
      let a := fun w : G × Parameter N ↦ pairCoefficients lo hi width m
        (groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1))
      (∫ w in {w | ∃ i, T < |w.2 i|}, ‖f w - a w‖^2 ∂(Q ⊗ₘ κ)) ≤ C * exp (-c*T^2) := by
  let β : Parameter p := WithLp.toLp 2 (fun j ↦ z (Fin.castAdd 3 j))
  let s := z ⟨p+1, by omega⟩
  let u := z ⟨p, by omega⟩
  let t := z ⟨p+2, by omega⟩
  let D := fun g (i j : Fin (n g)) ↦ sqrt 3 * dist (loc g i) (loc g j)
  let pad := fun g ↦ LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))
  let μ := fun g (i : Fin N) ↦ if i.val < n g then pad g (X g β) i else 0
  let V := exp u + exp t
  let v := fun g (i : Fin N) ↦ if i.val < n g then V.toNNReal else 0
  have vpos : 0 < V := add_pos (exp_pos _) (exp_pos _)
  have marg := MaternEnvelope.padded_coordinate_law n hn κ X β s u t D (fun g i ↦ by simp [D])
    (fun g ↦ by
      obtain ⟨P, hP, hG, hCov⟩ := model (n g) (hn g) (loc g) (hl g) z hz
      let := hP
      exact MaternAnalytic.correlation_psd P (fun i y ↦ y i) (fun i ↦ (hG i).memLp_two)
        _ _ (exp_pos _) hCov) law
  have coord (g i) : (κ g).map (fun y ↦ y i) = gaussianReal (μ g i) (v g i) := by
    rw [marg]
    by_cases h : i.val < n g <;> simp [μ, v, h, pad, V]
  have means (g i) : |μ g i| ≤ max 0 (B*‖β‖) := by
    dsimp [μ]
    split
    · apply le_trans _ (le_max_right ..)
      have hh := PiLp.norm_apply_le (pad g (X g β)) i
      rw [(pad g).norm_map] at hh
      exact hh.trans (((X g).le_opNorm β).trans (by gcongr; exact bX g))
    · simp
  obtain ⟨_, K, _, _, hK, _, oracle⟩ := gp_spectral_oracle hc N p lo hi width model
  obtain ⟨C,c,hC,hc',tail⟩ := GaussianTruncation.coefficient_loss_tail (K := K*(1+B^2)) Q κ μ v coord vpos means
    (fun g i ↦ by dsimp [v]; split <;> simp [Real.toNNReal_of_nonneg vpos.le, vpos.le])
    (le_max_left ..) hF
  refine ⟨C,c,hC,hc', ?_⟩
  intro T hT m f hf a
  apply tail T hT _ f a hf
  intro w
  have h := ((oracle m).2 (n w.1) (hn w.1) (loc w.1) (hl w.1)
    (active (hn w.1) w.2) (X w.1)).2.1
  apply h.trans
  have hx := pow_le_pow_left₀ (norm_nonneg _) (bX w.1) 2
  have hy := active_sq_le (hn w.1) w.2
  calc _ ≤ K*(1+‖w.2‖^2+B^2) := by gcongr
       _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hK.le (sq_nonneg B)) (sq_nonneg ‖w.2‖)]

/-- Every active response lies between the cutoffs, in the fixed padded encoding. -/
def accepted {G : Type*} (N : ℕ) (T : ℝ) : Set (G × Parameter N) :=
  {w | ∀ i, |w.2 i| ≤ T}

theorem measurable_accepted {G : Type*} [MeasurableSpace G] (N : ℕ) (T : ℝ) :
    MeasurableSet (accepted (G := G) N T) := by
  rw [show accepted (G := G) N T = ⋂ i, {w | |w.2 i| ≤ T} by ext; simp [accepted]]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const

/-- For a design times active-dimensional Lebesgue reference, the unit acceptance
set has positive mass, also when the active group size varies. -/
theorem reference_unit_mass {G : Type*} [MeasurableSpace G] {N : ℕ}
    (Q : Measure G) [IsProbabilityMeasure Q] (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (volY : Kernel G (Parameter N)) [IsSFiniteKernel volY]
    (fiber : ∀ g, volY g = (volume : Measure (Parameter (n g))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g)))) :
    0 < (Q ⊗ₘ volY) (accepted N 1) := by
  let S := {y : Parameter N | ∀ i, |y i| ≤ 1}
  have ms : MeasurableSet S := by
    rw [show S = ⋂ i, {y | |y i| ≤ 1} by ext; simp [S]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  have pos (g) : 0 < volY g S := by
    let pad := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))
    rw [fiber, Measure.map_apply pad.continuous.measurable ms]
    apply (Metric.measure_ball_pos volume (0 : Parameter (n g)) (by norm_num : (0:ℝ) < 1)).trans_le
    apply measure_mono
    intro x hx i
    have hy : ‖x‖ < 1 := by simpa using hx
    exact (PiLp.norm_apply_le (pad x) i).trans ((pad.norm_map x).le.trans hy.le)
  rw [Measure.compProd_apply (measurable_accepted N 1)]
  change 0 < ∫⁻ g, volY g S ∂Q
  rw [lintegral_pos_iff_support (volY.measurable_coe ms)]
  simp [Function.support, (pos _).ne']

/-- Uniform log-density bound on the accepted responses. -/
theorem gp_cutoff_log_bound {L G : Type*} [PseudoMetricSpace L] [MeasurableSpace G]
    {sites : Set L} (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ)
    (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩)))
    (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    : ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ T ≥ 1, ∀ w ∈ accepted (G := G) N T,
      ∀ z : box lo hi, |groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.val.ofLp| ≤ L₀*T^2 := by
  obtain ⟨K,hK,env⟩ := gp_logLik_envelope hc N p lo hi width model
  let L₀ := K*(1+(N:ℝ)+B^2)
  have hL : 0 < L₀ := by dsimp [L₀]; positivity
  have bound (T : ℝ) (hT : 1 ≤ T) (w : G × Parameter N) (hw : w ∈ accepted N T)
      (z : box lo hi) : |groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.val.ofLp| ≤ L₀*T^2 := by
    apply (env _ (hn w.1) _ (hl w.1) _ _ _ z.property).trans
    have hy : ‖w.2‖^2 ≤ N*T^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc _ ≤ ∑ _ : Fin N, T^2 := Finset.sum_le_sum fun i _ ↦ by
              simpa using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
           _ = _ := by simp
    have ha := (active_sq_le (hn w.1) w.2).trans hy
    have hx := pow_le_pow_left₀ (norm_nonneg _) (bX w.1) 2
    have ht2 : 1 ≤ T^2 := by nlinarith [sq_nonneg (T-1)]
    dsimp [L₀]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr ht2)]
  exact ⟨L₀,hL,bound⟩

/-- Normalized density-ratio rate for the target and mixed simulator specified by
their joint densities relative to the common design/response reference measure. -/
theorem gp_accepted_density_ratio {L G : Type*} [PseudoMetricSpace L] [MeasurableSpace G]
    {sites : Set L} (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ)
    (width : ∀ i, lo i < hi i)
    (model : ∀ n ≤ N, ∀ l : Fin n → L, (∀ i, l i ∈ sites) →
      ∀ z ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          Real.exp (z ⟨p, by omega⟩) * Matern.corr (Real.sqrt 3 * dist (l i) (l j) *
            Real.exp (-z ⟨p + 1, by omega⟩)))
    (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (z₀ : box lo hi) (simulator : Measure (box lo hi)) [IsProbabilityMeasure simulator]
    (μ P Q : Measure (G × Parameter N)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (unit : 0 < μ (accepted N 1)) :
    let density := fun (z : box lo hi) (w : G × Parameter N) ↦ ENNReal.ofReal (exp
      (groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.val.ofLp))
    P = μ.withDensity (density z₀) →
    Q = μ.withDensity (fun w ↦ ∫⁻ z, density z w ∂simulator) →
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ T ≥ 1,
      let S := accepted (G := G) N T
      cond P S ≪ cond Q S ∧ (cond P S).rnDeriv (cond Q S) ≤ᵐ[cond Q S]
        fun _ ↦ ENNReal.ofReal (A * exp (c*T^2)) := by
  intro density hP hQ
  obtain ⟨L₀,hL,bound⟩ := gp_cutoff_log_bound hc N p lo hi width model n hn loc hl X B bX
  have h1 : P (accepted N 1) ≠ 0 := by
    rw [hP, withDensity_apply _ (measurable_accepted N 1)]
    let l := ENNReal.ofReal (exp (-L₀))
    have lower : ∀ w ∈ accepted N 1, l ≤ density z₀ w := by
      intro w hw
      apply ENNReal.ofReal_le_ofReal
      apply exp_le_exp.mpr
      simpa using (abs_le.mp (bound 1 le_rfl w hw z₀)).1
    have b := setLIntegral_mono_ae' (μ := μ) (measurable_accepted N 1) (ae_of_all _ lower)
    apply ne_of_gt (lt_of_lt_of_le _ b)
    simpa [l, lintegral_const, (measurable_accepted N 1)] using
      (pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (exp_pos (-L₀))).ne' unit.ne'))
  let a := (P (accepted N 1))⁻¹
  have afin : a ≠ ∞ := ENNReal.inv_ne_top.mpr h1
  have apos : 0 < a := ENNReal.inv_pos.mpr (measure_ne_top _ _)
  refine ⟨a.toReal, 2*L₀, ENNReal.toReal_pos apos.ne' afin, by positivity, ?_⟩
  intro T hT S
  let k := ENNReal.ofReal (exp (2*L₀*T^2))
  have sub : accepted (G := G) N 1 ⊆ S := fun w hw i ↦ (hw i).trans hT
  have hpos := (pos_iff_ne_zero.mpr h1).trans_le (measure_mono sub)
  obtain ⟨_,ac,rn⟩ := ConditionalDensity.accepted_mixture μ simulator _ density P Q hP hQ
    (measurable_accepted N T) hpos.ne' k ENNReal.ofReal_ne_top (fun w hw z ↦ by
      dsimp [k,density]
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      linarith [(abs_le.mp (bound T hT w hw z₀)).2, (abs_le.mp (bound T hT w hw z)).1])
  refine ⟨ac, rn.mono fun _ h ↦ h.trans ?_⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal afin]
  calc (P S)⁻¹ * k * Q S ≤ a * k * 1 := by
         gcongr
         · exact ENNReal.inv_le_inv.mpr (measure_mono sub)
         · exact prob_le_one
       _ = _ := mul_one _

end Camel.MaternDeployment
