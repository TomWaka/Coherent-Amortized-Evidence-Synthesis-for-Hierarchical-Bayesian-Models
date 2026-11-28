module
public import CamelVerify.PhysicalTrainingRate
public import CamelVerify.MaternBvM

/-! The fitted hyperposterior in the independent training, auxiliary and analysis experiment. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped ENNReal Topology
namespace Camel.VerifiedLearnerPosterior
open MaternScoreTail MaternSpectral MaternDeployment PhysicalPairs ClusterExperiment
open ParameterCover CountedPhysicalSieve CoefficientMap CoefficientLikelihood ExplicitSchedule Rates
open CenteredScore PosteriorScore EndToEnd ExplicitTraining MaternDifferential Transfer PhysicalBvM

/-- Pull an outer-probability bound back to any realization of the joint experiment. -/
theorem vanishes_under_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : ℕ → Type*} [∀ j, MeasurableSpace (E j)] (ν : ∀ j, Measure (E j))
    (draw : ∀ j, Ω → E j) (law : ∀ j, HasLaw (draw j) (ν j) μ) (f : ∀ j, E j → ℝ)
    (bound : Vanishes ν f) : Vanishes (fun _ ↦ μ) (fun j w ↦ f j (draw j w)) := by
  intro ε hε
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ (bound ε hε)
  intro j
  let : IsFiniteMeasure (ν j) := (law j).isFiniteMeasure_iff.mp inferInstance
  have le := Measure.le_map_apply (law j).aemeasurable {w | ε ≤ f j w}
  rw [(law j).map_eq] at le
  exact ENNReal.toReal_mono (measure_ne_top _ _) le

/-- Convergence of the predictive TV distance, including varying predictive spaces. -/
theorem predictive_limit {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P Q : ℕ → Ω → Measure Θ)
    [∀ j w, IsProbabilityMeasure (P j w)] [∀ j w, IsProbabilityMeasure (Q j w)]
    (lim : Vanishes (fun _ ↦ μ) (fun j w ↦ TV (P j w) (Q j w)))
    {Y : ℕ → Type*} [∀ j, MeasurableSpace (Y j)] (K : ∀ j, Kernel Θ (Y j)) [∀ j, IsMarkovKernel (K j)] :
    Vanishes (fun _ ↦ μ) (fun j w ↦ TV (K j ∘ₘ P j w) (K j ∘ₘ Q j w)) := by
  intro ε pos
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun j ↦ measureReal_mono (fun w hw ↦ le_trans hw (kernel_contraction (K j) (P j w) (Q j w))))
    (lim ε pos)

set_option maxHeartbeats 4000000 in
/-- Main theorem (ii) under the manuscript's joint sampling law. Architecture selection
precedes the ERM, the data and the choice of the inferential hyperprior. -/
theorem fitted_posterior_limit {G Ω : Type*} [MeasurableSpace Ω] {q : ℕ} [MeasurableSpace G]
    {sites : Set (Parameter q)} (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : PhysicalCertificate.GPModel N sites lo hi)
    (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → Parameter q) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B)
    (Q : Measure G) [IsProbabilityMeasure Q]
    (z₀ : (box lo hi)) (prior : Measure ((box lo hi))) [IsProbabilityMeasure prior]
    (κ : (box lo hi) → Kernel G (Parameter N)) [∀ z, IsMarkovKernel (κ z)]
    (law : ∀ (z : (box lo hi)) g, κ z g = (multivariateGaussian (X g (WithLp.toLp 2 (fun j ↦ z.val (Fin.castAdd 3 j))))
      (Identification.covariance (fun i j ↦ sqrt 3 * dist (loc g i) (loc g j))
        (z.val ⟨p+1, by omega⟩) (exp (z.val ⟨p, by omega⟩)) (exp (z.val ⟨p+2, by omega⟩)))).map
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hn g))))
    (mix : Kernel G (Parameter N)) [IsMarkovKernel mix]
    (mixLaw : ∀ g t, MeasurableSet t → mix g t = ∫⁻ z, κ z g t ∂prior)
    (mX : Measurable (fun g ↦ ‖X g‖))
    (obs : ObservedGroup (fun w : G × Parameter N ↦ n w.1) (fun w ↦ loc w.1)
      (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1))
    (a b : Fin q → ℝ) (ab : ∀ j, a j < b j) (rect : ∀ s ∈ sites, ∀ j, s j ∈ Icc (a j) (b j))
    (hB : 1 ≤ B)
    (mLoc : ∀ i j, Measurable (fun g ↦ ObservedTokens.padded (fun t ↦ loc g t j) i)) :
    let d := p+3
    let aη := (d:ℝ)/2+2
    let actual := fun w : G × Parameter N ↦ groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1)
    let oracle := fun (m : ℕ) (w : G × Parameter N) ↦ pairCoefficients lo hi width m (actual w)
    let code := fun T (w : G × Parameter N) ↦ ObservedTokens.data (N:=N) a b B T
      (loc w.1) (active (hn w.1) w.2) (X w.1)
    ∃ ρ C L t : ℝ, 1 < ρ ∧ 0 < C ∧ 0 < L ∧ 0 < t ∧ ∀ c : ℝ, 1/(2*log ρ) < c →
      ∀ kT : ℝ, (2*aη+6)/t < kT →
    let T := trainingCut kT
    let rad := fun j ↦ C*(1+(T j)^2)
    let m := degree c
    ∃ net : (j : ℕ) → Architecture N p q (m j) (budget j),
      ∀ (Qp : ℕ), 0 < Qp → ∀ fit : (j : ℕ) → Sample G N (p+3) Qp j (T j) → Cube (budget j),
      let f := fun (j : ℕ) (θ : Cube (budget j)) (w : G × Parameter N) ↦ (net j).rule (rad j) θ (code (T j) w)
      (∀ j, Measurable (fit j)) →
      (∀ j, ExactERM (G := G) (d := p+3) (T := T j) (m := m j) (fun w ↦ label lo hi width actual (w.1.val,w.2)) (f j) (fit j)) →
      let P := Q ⊗ₘ κ z₀
      let ν := fun (j : ℕ) ↦ sampleLaw N (p+3) Qp j (T j) (Q ⊗ₘ mix)
      ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℕ → Ω → G × Parameter N),
      (∀ j, HasLaw (s j) P μ) → iIndepFun s μ →
      ∀ (train : (j : ℕ) → Ω → Sample G N (p+3) Qp j (T j))
        (aux : (j : ℕ) → Ω → (Fin (auxCount j) → G × Parameter N)),
      (∀ j, HasLaw (fun w ↦ (train j w, aux j w, fun i : Fin j ↦ s i.val w))
        ((ν j).prod (drawLaw P (auxCount j) j)) μ) →
      Q {g | ∃ i j k l, 0 < dist (loc g i) (loc g j) ∧ dist (loc g i) (loc g j) < dist (loc g k) (loc g l)} ≠ 0 →
      z₀.val ∈ interior (box lo hi) →
      ∀ (hyperprior : Measure (box lo hi)) [IsProbabilityMeasure hyperprior] (density : Parameter (p+3) → ℝ),
        Measurable density → ContinuousAt density z₀.val → 0 < density z₀.val →
        hyperprior.map Subtype.val = volume.withDensity (fun z ↦ ENNReal.ofReal (density z)) →
    let fitted := fun (j : ℕ) (w : Ω) ↦ learnedLog (m := m j) (slope lo hi) (offset lo hi)
      (fun z ↦ f j (fit j (train j w)) z) (oracle (m j)) (aux j w,fun i : Fin j ↦ s i.val w)
    let D := fun g (i j : Fin (n g)) ↦ sqrt 3 * dist (loc g i) (loc g j)
    let K := fun g ↦ covMat (D g) z₀.val
    let Xm : (g : G) → Matrix (Fin (n g)) (Fin p) ℝ := fun g i j ↦ X g (EuclideanSpace.single j 1) i
    let MM := fun g ↦ (Xm g)ᵀ * (K g)⁻¹ * Xm g
    ∀ a : ℝ, 0 < a → (Matrix.of (fun i j ↦ ∫ g, MM g i j ∂Q) - a • 1).PosSemidef →
    let f := fun (w : G × Parameter N) (z : Parameter (p+3)) ↦
      groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1) z.ofLp
    let ℒ := fun (J : ℕ) ω z ↦ ∑ j : Fin J, f (s j.val ω) z
    let score := fun w ↦ gradient (f w) z₀.val
    let I : Matrix (Fin (p+3)) (Fin (p+3)) ℝ := fun i j ↦ ∫ w, score w i*score w j ∂(Q ⊗ₘ κ z₀)
    let Δ := fun (J : ℕ) w ↦ (√(J:ℝ))⁻¹ • ∑ j : Fin J, score (s j.val w)
    let gaussian := fun (v : Parameter (p+3)) ↦ multivariateGaussian (toEuclideanCLM (𝕜 := ℝ) I⁻¹ v) I⁻¹
    Vanishes (fun _ ↦ μ) (fun j w ↦ scaledScore (box lo hi) j (fitted j w - ℒ j w)) ∧ I.PosDef ∧
      Vanishes (fun _ ↦ μ) (fun j w ↦ TV (rescaled hyperprior z₀ j (ℒ j w)) (gaussian (Δ j w))) ∧
      Vanishes (fun _ ↦ μ) (fun j w ↦ TV (rescaled hyperprior z₀ j (fitted j w)) (gaussian (Δ j w))) ∧
      Vanishes (fun _ ↦ μ) (fun j w ↦ TV (posterior hyperprior (fitted j w)) (posterior hyperprior (ℒ j w))) ∧
      ∀ (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)] (Kpred : ∀ j, Kernel (box lo hi) (Y j))
        [∀ j, IsMarkovKernel (Kpred j)], Vanishes (fun _ ↦ μ) (fun j w ↦
          TV (Kpred j ∘ₘ posterior hyperprior (fitted j w)) (Kpred j ∘ₘ posterior hyperprior (ℒ j w))) := by
  intro d aη actual oracle code
  obtain ⟨ρ,C,L,t,hρ,hC,hL,ht,rates⟩ := PhysicalTrainingRate.physical_score_rate hc N p lo hi width model
    n hn loc hl X B bX Q z₀ prior κ law mix mixLaw mX obs a b ab rect hB mLoc
  refine ⟨ρ,C,L,t,hρ,hC,hL,ht,?_⟩
  intro c hc' kT hk T rad m
  obtain ⟨net,trained⟩ := rates c hc' kT hk
  refine ⟨net,?_⟩
  intro Qp hQp fit rule mfit erm P ν μ _ s lawS ind train aux joint A4 interior hyperprior _ density md cd pd hd
    fitted D K Xm MM α hα A3 ell ℒ score I Δ gaussian
  let expDraw := fun (j : ℕ) (w : Ω) ↦ (train j w,aux j w, fun i : Fin j ↦ s i.val w)
  let scoreError := fun (j : ℕ) (v : Sample G N (p+3) Qp j (T j) × Draw (G × Parameter N) (auxCount j) j) ↦
    scaledScore (box lo hi) j (learnedLog (m := m j) (slope lo hi) (offset lo hi)
      (fun z ↦ rule j (fit j v.1) z) (oracle (m j)) v.2 - exactLog ell v.2.2)
  have sc : Vanishes (fun _ ↦ μ) (fun j w ↦ scaledScore (box lo hi) j (fitted j w - ℒ j w)) :=
    @vanishes_under_law Ω _ μ _ (fun j ↦ Sample G N (p+3) Qp j (T j) × Draw (G × Parameter N) (auxCount j) j)
      (fun _ ↦ inferInstance) _ expDraw joint scoreError (trained Qp hQp fit mfit erm).2
  obtain ⟨_,conv,_,_,_,_,_,_,series⟩ := gp_posterior_inputs hc N p lo hi width model
  have compact : IsCompact (box lo hi) := by
    have eqn : box lo hi = WithLp.toLp 2 '' Icc lo hi := by
      ext x
      exact ⟨fun h ↦ ⟨x.ofLp,⟨fun i ↦ (h i).1,fun i ↦ (h i).2⟩,rfl⟩,
        fun ⟨_,h,e⟩ ↦ e ▸ fun i ↦ ⟨h.1 i,h.2 i⟩⟩
    rw [eqn]
    exact isCompact_Icc.image (PiLp.continuous_toLp _ _)
  obtain ⟨info,_,base,transfer,_⟩ := MaternBvM.gp_exact_shifted_bvm hc N p _ compact model Q n hn loc hl X B bX
    z₀ κ law obs mX A4 interior μ s lawS ind conv hyperprior density md cd pd hd α hα A3
  have cl (j : ℕ) w : ContDiff ℝ 1 (fitted j w) :=
    ContDiff.sum fun _ _ ↦ Dictionary.evaluate_contDiff _ _ _ _
  have ce (j : ℕ) w z (hz : z ∈ box lo hi) : ContDiffAt ℝ 1 (ℒ j w) z := by
    apply ContDiffAt.sum
    intro i _
    let v := s (i : Fin j).val w
    exact (series _ (hn v.1) (loc v.1) (hl v.1) (active (hn v.1) v.2) (X v.1)).2.2.1 z hz
  have result := transfer (fun j w ↦ fitted j w - ℒ j w)
    (fun j w z hz ↦ (cl j w).contDiffAt.sub (ce j w z hz)) sc
  change Vanishes _ (fun j w ↦ TV (posterior hyperprior (ℒ j w + (fitted j w-ℒ j w))) (posterior hyperprior (ℒ j w))) ∧
    Vanishes _ (fun j w ↦ TV (rescaled hyperprior z₀ j (ℒ j w + (fitted j w-ℒ j w))) (gaussian (Δ j w))) at result
  have eqn j w : ℒ j w + (fitted j w - ℒ j w) = fitted j w := by abel
  simp_rw [eqn] at result
  refine ⟨sc,info,base,result.2,result.1,?_⟩
  intro Y _ Kpred _
  let (j : ℕ) (w : Ω) : IsProbabilityMeasure (posterior hyperprior (fitted j w)) :=
    probability_posterior hyperprior compact (cl j w).continuous.continuousOn
  let (j : ℕ) (w : Ω) : IsProbabilityMeasure (posterior hyperprior (ℒ j w)) :=
    probability_posterior hyperprior compact (fun z hz ↦ (ce j w z hz).continuousAt.continuousWithinAt)
  exact predictive_limit μ (fun j w ↦ posterior hyperprior (fitted j w))
    (fun j w ↦ posterior hyperprior (ℒ j w)) result.1 Kpred

end Camel.VerifiedLearnerPosterior
