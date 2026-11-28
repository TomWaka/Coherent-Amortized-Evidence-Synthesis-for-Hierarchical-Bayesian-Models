module
public import CamelVerify.ExplicitSchedule
public import CamelVerify.MaternCentering

/-! Realization of the training risk bound by the stated simulator, ERM and integer schedules. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace Camel.ExplicitTraining
open MaternScoreTail MaternSpectral MaternDeployment PhysicalPairs ClusterExperiment
open ParameterCover CountedPhysicalSieve CoefficientMap CoefficientLikelihood ExplicitSchedule Rates

/-- A cutoff of at least one supplies probability laws even at the finite initial
indices at which the asymptotic schedule would condition on a null event. -/
noncomputable def trainingCut (κ : ℝ) (j : ℕ) := max 1 (cutoff κ j)

theorem trainingCut_eventually {κ : ℝ} (hκ : 0 < κ) :
    trainingCut κ =ᶠ[atTop] cutoff κ :=
  (cutoff_facts hκ).mono fun _ h ↦ max_eq_right h.1

abbrev Sample (G : Type*) (N d Q j : ℕ) (T : ℝ) :=
  Fin j → (accepted (G := G) N T) × (Fin Q → Pair d)

noncomputable def sampleLaw {G : Type*} [MeasurableSpace G] (N d Q j : ℕ) (T : ℝ)
    (sim : Measure (G × Parameter N)) : Measure (Sample G N d Q j T) :=
  let S := accepted (G := G) N T
  let acceptedLaw := (cond sim S).comap ((↑) : S → G × Parameter N)
  Measure.pi fun _ : Fin j ↦ acceptedLaw.prod (Measure.pi fun _ : Fin Q ↦ pairLaw d)

theorem sampleLaw_probability {G : Type*} [MeasurableSpace G] (N d Q j : ℕ) (T : ℝ)
    (sim : Measure (G × Parameter N)) [IsProbabilityMeasure sim]
    (mass : sim (accepted (G:=G) N T) ≠ 0) : IsProbabilityMeasure (sampleLaw N d Q j T sim) := by
  let S := accepted (G:=G) N T
  let ν := (cond sim S).comap ((↑) : S → G × Parameter N)
  have pushed : ν.map Subtype.val = cond sim S := by
    rw [show ν = (cond sim S).comap ((↑) : S → G × Parameter N) from rfl,
      map_comap_subtypeVal (measurable_accepted N T)]
    simp [S,ProbabilityTheory.cond,Measure.restrict_smul,Measure.restrict_restrict (measurable_accepted N T)]
  letI : IsProbabilityMeasure ν := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mp
    rw [pushed]
    exact cond_isProbabilityMeasure mass
  change IsProbabilityMeasure (Measure.pi fun _ : Fin j ↦ ν.prod (Measure.pi fun _ : Fin Q ↦ pairLaw d))
  infer_instance

def ExactERM {G : Type*} {N d m Q j P : ℕ} {T : ℝ}
    (y : (accepted (G := G) N T) × Pair d → ℝ)
    (f : Cube P → G × Parameter N → Coeff (Fintype.card (Dictionary.Index d m)))
    (fit : Sample G N d Q j T → Cube P) : Prop :=
  ∀ s θ, ClusterConcentration.empiricalLoss (lift (pred (feature d m) (fun z ↦ f (fit s) z.val))) (lift y) s ≤
    ClusterConcentration.empiricalLoss (lift (pred (feature d m) (fun z ↦ f θ z.val))) (lift y) s

private def emptyArchitecture (N p q m P : ℕ) : Architecture N p q m P :=
  ⟨[],[],fun _ ↦ none,fun _ ↦ .bias ⟨0,by norm_num,by norm_num⟩,⟨[],by simp,by rfl⟩⟩

private theorem schedule_choice {I : ℕ → Type*} (fallback : ∀ j, I j)
    (good : ∀ j, I j → Prop) (h : ∀ᶠ j in atTop, ∃ a, good j a) :
    ∃ f : ∀ j, I j, ∀ᶠ j in atTop, good j (f j) := by
  classical
  refine ⟨fun j ↦ if t : ∃ a, good j a then t.choose else fallback j,?_⟩
  exact h.mono fun j hj ↦ by simpa only [dif_pos hj] using hj.choose_spec

theorem training_mass {G : Type*} {q : ℕ} [MeasurableSpace G]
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
 :
    ∀ T ≥ 1, (Q ⊗ₘ mix) (accepted (G:=G) N T) ≠ 0 := by
  have compact : IsCompact (box lo hi) := by
    have eqn : box lo hi = WithLp.toLp 2 '' Icc lo hi := by
      ext x
      exact ⟨fun h ↦ ⟨x.ofLp,⟨fun i ↦ (h i).1,fun i ↦ (h i).2⟩,rfl⟩,
        fun ⟨_,h,e⟩ ↦ e ▸ fun i ↦ ⟨h.1 i,h.2 i⟩⟩
    rw [eqn]
    exact isCompact_Icc.image (PiLp.continuous_toLp _ _)
  obtain ⟨_,_,_,_,transfer⟩ := gp_kernel_transfer_with_mass hc N p _ compact model n hn loc hl X B bX
    Q z₀ prior κ law mix mixLaw
  exact fun T hT ↦ (transfer T hT).2.1

/-- The finite-sample coefficient inequality at the paper's rounded budgets,
with the actual target, accepted simulator, graph and exact empirical minimizer. -/
theorem scheduled_erm {G : Type*} {q : ℕ} [MeasurableSpace G]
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
    ∃ C L t : ℝ, 0 < C ∧ 0 < L ∧ 0 < t ∧ ∀ (c : ℝ), 0 < c → ∀ kT : ℝ, (2*aη+6)/t < kT →
    let T := trainingCut kT
    let rad := fun j ↦ C*(1+(T j)^2)
    let m := degree c
    ∃ u : ℕ, ∃ U : ℝ, 0 < U ∧
      ∃ net : (j : ℕ) → Architecture N p q (m j) (budget j),
      ∀ (Qp : ℕ), 0 < Qp → ∀ fit : (j : ℕ) → Sample G N (p+3) Qp j (T j) → Cube (budget j),
      let f := fun (j : ℕ) (θ : Cube (budget j)) (w : G × Parameter N) ↦ (net j).rule (rad j) θ (code (T j) w)
      (∀ j, ExactERM (G := G) (d := p+3) (T := T j) (m := m j) (fun w ↦ label lo hi width actual (w.1.val,w.2)) (f j) (fit j)) →
      ∀ᶠ j in atTop, (sampleLaw N (p+3) Qp j (T j) (Q ⊗ₘ mix)).real
        {s | U*oracleRemainder aη (L*kT/2) (t*kT) (2*(L*kT/2)+u+1) j <
          ∫ w, ‖f j (fit j s) w-oracle (m j) w‖^2 ∂(Q ⊗ₘ κ z₀)} ≤ (j:ℝ)⁻¹ := by
  intro d aη actual oracle code
  obtain ⟨C,A,k,hC,hA,_,coef⟩ := DeploymentCoefficientRate.coefficient_rate hc N p lo hi width
    model n hn loc hl X B bX Q z₀ prior κ law mix mixLaw mX obs a b ab rect hB mLoc
  obtain ⟨F,L,t,hF,hL,ht,transfer⟩ := gp_gaussian_transfer_tail hc N p lo hi width model n hn loc hl
    X B bX Q z₀ prior κ law mix mixLaw C hC.le
  obtain ⟨E,hE,env⟩ := PhysicalGraphRisk.training_envelopes hc N p lo hi width model n hn loc hl X B bX
  let S := max 1 (max C E)
  have hS : 1 ≤ S := le_max_left .. 
  refine ⟨C,L,t,hC,hL,ht,?_⟩
  intro c hc' kT hk T rad m
  have pos : 0 < kT := lt_trans (by dsimp [aη,d]; positivity) hk
  let ℓ := L*kT/2
  let C₀ := 64*((N:ℝ)+6)
  obtain ⟨u,U,hU,num⟩ := risk_threshold p (c:=c) (t:=t) (L:=L) hc' pos hF hS (show 0 ≤ C₀ by dsimp [C₀]; positivity)
  let good := fun j (net : Architecture N p q (m j) (budget j)) ↦
    ∀ (Qp : ℕ), 0 < Qp → ∀ fit : Sample G N (p+3) Qp j (T j) → Cube (budget j),
    let f := fun θ w ↦ net.rule (rad j) θ (code (T j) w)
    ExactERM (G := G) (d := p+3) (T := T j) (m := m j) (fun w ↦ label lo hi width actual (w.1.val,w.2)) f fit →
      (sampleLaw N (p+3) Qp j (T j) (Q ⊗ₘ mix)).real {s | U*oracleRemainder aη ℓ (t*kT) (2*ℓ+u+1) j <
        ∫ w, ‖f (fit s) w-oracle (m j) w‖^2 ∂(Q ⊗ₘ κ z₀)} ≤ (j:ℝ)⁻¹
  have existsNet : ∀ᶠ j in atTop, ∃ net, good j net := by
    have sizes := architecture_budget p k hc' pos hC.le hA.le (aη+3+ℓ)
    have logG := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [sizes,num,cutoff_facts pos,trainingCut_eventually pos,
      logG.eventually_gt_atTop 0,eventually_gt_atTop (1:ℕ)] with j size numeric cut eqT hx hJ
    have hT : 1 ≤ T j := le_max_left ..
    have ec : T j = cutoff kT j := eqT
    let ε := accuracy (aη+3+ℓ) j
    have hε : 0 < ε := rpow_pos_of_pos hx _
    have hm : 1 ≤ m j := Nat.ceil_pos.mpr (mul_pos hc' hx)
    obtain ⟨bound,_,hbound,chooseNet⟩ := coef (m j) hm (T j) hT ε hε
    have inBudget : bound ≤ budget j := by
      have le : (bound : ℝ) ≤ (budget j : ℝ) := hbound.trans (by rw [ec]; exact size)
      exact_mod_cast le
    obtain ⟨net,valid⟩ := chooseNet (budget j) inBudget
    refine ⟨net,?_⟩
    intro Qp hQp fit f erm
    let train := sampleLaw N (p+3) Qp j (T j) (Q ⊗ₘ mix)
    let target := Q ⊗ₘ κ z₀
    let sim := Q ⊗ₘ mix
    let setG := accepted (G:=G) N (T j)
    let Λ := (essSup ((cond target setG).rnDeriv (cond sim setG)) (cond sim setG)).toReal
    let V := 1+(2*(2:ℝ)^d)*√(Kdim p (m j))
    let H := S*(1+(T j)^2)*V
    have hV : 0 < V := by dsimp [V]; positivity
    have cf : C ≤ S := (le_max_left ..).trans (le_max_right ..)
    have ef : E ≤ S := (le_max_right ..).trans (le_max_right ..)
    have hH : 0 < H := by dsimp [H]; positivity
    have hh (c' : ℝ) (h : c' ≤ S) : c'*(1+(T j)^2)*V ≤ H := by dsimp [H]; gcongr
    have en := env (T j) hT (m j)
    have bounds := valid H V hH hV (by rw [mul_comm]; exact hh C cf) en.2.2.2.2.1
      (fun w ↦ ((en.2.2.2.2.2 w.1.val w.1.property).2 w.2).trans (hh E ef))
      j Qp (zero_lt_one.trans hJ) hQp fit erm (j:ℝ)⁻¹ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hJ))
    letI : IsProbabilityMeasure train := sampleLaw_probability N (p+3) Qp j (T j) sim
      (training_mass hc N p lo hi width model n hn loc hl X B bX Q z₀ prior κ law mix mixLaw (T j) hT)
    apply (measureReal_mono (μ:=train) (s₂ := _) ?_).trans bounds
    intro s hs
    let tail := ∫ w in setGᶜ, ‖f (fit s) w-oracle (m j) w‖^2 ∂target
    have tr := transfer (T j) hT
    have dom : Λ ≤ F*exp (L*(T j)^2) := by
      have b := essSup_le_of_ae_le _ tr.1.2
      exact (ENNReal.toReal_le_toReal (b.trans_lt ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr b
        |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
    have tailB : tail ≤ F*exp (-t*(T j)^2) := by
      have setEq : setGᶜ = {w : G × Parameter N | ∃ i, T j < |w.2 i|} := by
        ext w; simp [setG,accepted]
      dsimp only [tail]
      rw [setEq]
      exact tr.2 (m j) (f (fit s)) fun w ↦ DeepSets.radial_bound (rad j) (by dsimp [rad]; positivity) _
    have bound' := numeric Λ tail ENNReal.toReal_nonneg (ec ▸ dom) (ec ▸ tailB)
    change C₀*Λ*(ε^2+H^2/j*((budget j:ℝ)^2*log (exp 1+budget j*(T j+1)*j*V/H)+
      log (2/(j:ℝ)⁻¹)+1))+tail < _
    apply lt_of_le_of_lt _ hs
    simpa only [H,V,ec] using bound'
  obtain ⟨nets,valid⟩ := schedule_choice (fun j ↦ emptyArchitecture N p q (m j) (budget j)) good existsNet
  refine ⟨u,U,hU,nets,?_⟩
  intro Qp hQp fit f erm
  exact valid.mono fun j h ↦ h Qp hQp (fit j) (erm j)

end Camel.ExplicitTraining
