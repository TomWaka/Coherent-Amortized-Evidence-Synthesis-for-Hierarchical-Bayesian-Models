module
public import CamelVerify.ObservedTokens

/-! The finite-sample deployment coefficient rate with a constructed bounded sieve. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace Camel.DeploymentCoefficientRate
open MaternScoreTail MaternSpectral MaternDeployment PhysicalPairs ClusterExperiment
open ParameterCover CountedPhysicalSieve CoefficientMap CoefficientLikelihood

/-- Corollary at manuscript line 1868. Graphs are selected before the data and the
confidence level. The ratio is the true essential supremum of the normalized derivative. -/
theorem coefficient_rate {G : Type*} {q : ℕ} [MeasurableSpace G]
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
    ∃ C A : ℝ, ∃ k : ℕ, 0 < C ∧ 0 < A ∧ 1 ≤ k ∧
    ∀ m ≥ 1, ∀ T ≥ 1, ∀ ε > 0,
    let K := Kdim p m
    let Gclip := C*(1+T^2)
    let ix := K*(exp 1+Gclip+Gclip*sqrt K/ε)
    ∃ bound : ℕ, K ≤ bound ∧ (bound:ℝ) ≤ A*ix^k ∧
    ∀ P ≥ bound, ∃ net : Architecture N p q m P,
    let D := G × Parameter N
    let target := Q ⊗ₘ κ z₀
    let sim := Q ⊗ₘ mix
    let S := accepted (G := G) N T
    let actual := fun w : D ↦ groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1)
    let oracle := fun w ↦ pairCoefficients lo hi width m (actual w)
    let y := fun z : S × Pair (p+3) ↦ label lo hi width actual (z.1.val,z.2)
    let φ := feature (p+3) m
    let code := fun w : D ↦ ObservedTokens.data (N:=N) a b B T (loc w.1) (active (hn w.1) w.2) (X w.1)
    let f := fun θ w ↦ net.rule Gclip θ (code w)
    let Λ := (essSup ((cond target S).rnDeriv (cond sim S)) (cond sim S)).toReal
    ∀ H V : ℝ, 0 < H → 0 < V → V*Gclip ≤ H →
      (∀ z, ‖(WithLp.toLp 2 (fun i ↦ φ i z) : Coeff _)‖ ≤ V) →
      (∀ w, |y w| ≤ H) →
    ∀ (Btr Qp : ℕ), 0 < Btr → 0 < Qp →
    let train := (cond sim S).comap ((↑) : S → D)
    ∀ fit : (Fin Btr → S × (Fin Qp → Pair (p+3))) → Cube P,
      (∀ s θ, ClusterConcentration.empiricalLoss (lift (pred φ (fun z : S ↦ f (fit s) z.val))) (lift y) s ≤
        ClusterConcentration.empiricalLoss (lift (pred φ (fun z : S ↦ f θ z.val))) (lift y) s) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      let ν := Measure.pi fun _ : Fin Btr ↦ train.prod (Measure.pi fun _ : Fin Qp ↦ pairLaw (p+3))
      ν.real {s | (64*((N:ℝ)+6))*Λ*(ε^2 + H^2/Btr*
        ((P:ℝ)^2 * log (exp 1+P*(T+1)*Btr*V/H) + log (2/δ)+1)) +
        (∫ w in Sᶜ, ‖f (fit s) w - oracle w‖^2 ∂target) < ∫ w, ‖f (fit s) w - oracle w‖^2 ∂target} ≤ δ := by
  obtain ⟨C,A,k,hC,hA,hk,make⟩ := bounded_realization a b B hc lo hi width model
  refine ⟨C,A,k,hC,hA,hk,?_⟩
  intro m hm T hT ε hε K Gclip ix
  obtain ⟨bound,hK,h1,size,graphs⟩ := make m hm T hT ε hε
  refine ⟨bound,hK,size,?_⟩
  intro P hP
  obtain ⟨net,θ₀,approx⟩ := graphs P hP
  refine ⟨net,?_⟩
  intro D target sim S actual oracle y φ code f Λ H V hH hV hVG bx by' Btr Qp hTr hQ train
  have hg : 0 ≤ Gclip := by dsimp [Gclip]; positivity
  let raw := fun w : D ↦ CountedPhysicalSieve.input (code w)
  have mi := ObservedTokens.measurable_data (N:=N) a b B T _ _ _ _ obs (fun i j ↦ (mLoc i j).comp measurable_fst)
  have data (z : S) := ObservedTokens.physical_data (hn z.val.1) a b ab B T hB hT (loc z.val.1)
    (active (hn z.val.1) z.val.2) (X z.val.1) (hl z.val.1) rect
    (fun i ↦ z.property (Fin.castLE (hn z.val.1) i)) (bX z.val.1) lo hi width m
  have bxraw (z : S) (i u) : |raw z.val i u| ≤ 1 := by
    cases u with
    | input j =>
      have h := (data z).2.1.1 (i,(Fintype.equivFin (Col p q)).symm j)
      exact abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans h.1,h.2⟩
    | bias _ | mul _ _ | add _ _ | relu _ => exact (by norm_num : |(0:ℝ)| ≤ 1)
  have bounds (z : S) : ‖oracle z.val‖ ≤ Gclip ∧ ‖f θ₀ z.val-oracle z.val‖ ≤ ε := by
    have d := data z
    have e := approx _ _ d.1 d.2.1
    rw [d.2.2] at e
    exact e
  have compact : IsCompact (box lo hi) := by
    have eqn : box lo hi = WithLp.toLp 2 '' Icc lo hi := by
      ext x
      exact ⟨fun h ↦ ⟨x.ofLp,⟨fun i ↦ (h i).1,fun i ↦ (h i).2⟩,rfl⟩,
        fun ⟨_,h,e⟩ ↦ e ▸ fun i ↦ ⟨h.1 i,h.2 i⟩⟩
    rw [eqn]
    exact isCompact_Icc.image (PiLp.continuous_toLp _ _)
  obtain ⟨_,_,_,_,transfer⟩ := gp_kernel_transfer_with_mass hc N p _ compact model n hn loc hl X B bX
    Q z₀ prior κ law mix mixLaw
  have accepted := transfer T hT
  have ratio := accepted.2.2.2
  have eqtrain : train.map Subtype.val = cond sim S := by
    rw [show train = (cond sim S).comap ((↑) : S → D) from rfl,
      map_comap_subtypeVal (measurable_accepted N T)]
    simp [S,ProbabilityTheory.cond,Measure.restrict_smul,Measure.restrict_restrict (measurable_accepted N T)]
  have inst : IsProbabilityMeasure train := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mp
    rw [eqtrain]
    exact cond_isProbabilityMeasure accepted.2.1
  have finite := (essSup_le_of_ae_le _ ratio).trans_lt ENNReal.ofReal_lt_top
  have density : (cond target S).rnDeriv (cond sim S) ≤ᵐ[cond sim S] fun _ ↦ ENNReal.ofReal Λ := by
    dsimp only [Λ]; rw [ENNReal.ofReal_toReal finite.ne]
    exact ENNReal.ae_le_essSup _
  exact PhysicalGraphRisk.gp_fixed_graph hc N p lo hi width model n hn loc hl X B bX Q z₀ prior κ law mix mixLaw
    mX obs m (h1.trans hP) hTr hQ (hK.trans hP) net.token net.readout raw mi net.pool net.out net.numbered
    T Gclip H V ε hT hg hH hV hVG bxraw bx by' (fun z ↦ (bounds z).1) ⟨θ₀,fun z ↦ (bounds z).2⟩
    train eqtrain Λ ENNReal.toReal_nonneg density

end Camel.DeploymentCoefficientRate
