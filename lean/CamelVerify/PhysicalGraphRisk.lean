module

public import CamelVerify.PhysicalPairs
public import CamelVerify.GraphRisk
public import CamelVerify.MaternTransfer

/-! The deployment rate for the physical Matérn experiment on a specified graph. -/
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace Camel.PhysicalGraphRisk
open MaternDeployment MaternScoreTail MaternSpectral PhysicalPairs ClusterExperiment
open SieveSensitivity ParameterCover

/-- Use the same physical target, accepted simulator, Chebyshev pairs and fitted rule
on both sides. The approximation premise is membership of a witness on this graph. -/
theorem gp_fixed_graph {L G : Type*} [PseudoMetricSpace L] [MeasurableSpace G]
    {sites : Set L} (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : PhysicalCertificate.GPModel N sites lo hi)
    (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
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
    (m : ℕ) {P Btr Qp : ℕ} (hP : 1 ≤ P) (hB : 0 < Btr) (hQ : 0 < Qp)
    (hK : Fintype.card (Dictionary.Index (p+3) m) ≤ P)
    {U W : Type*} (token : List (Node P U)) (readout : List (Node P W))
    (input : G × Parameter N → Fin N → U → ℝ)
    (mi : ∀ i j, Measurable (fun w ↦ input w i j)) (pool : W → Option U)
    (out : Fin (Fintype.card (Dictionary.Index (p+3) m)) → W)
    (numbering : ∃ indices : List (Fin P), indices.Nodup ∧ indices.map Weight.train =
      coefficients token ++ coefficients readout)
    (T Gclip H V ε : ℝ) (hT : 1 ≤ T) (hG : 0 ≤ Gclip)
    (hH : 0 < H) (hV : 0 < V) (hVG : V*Gclip ≤ H) :
    let D := G × Parameter N
    let target := Q ⊗ₘ κ z₀
    let sim := Q ⊗ₘ mix
    let S := accepted (G := G) N T
    let g := fun w : D ↦ groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1)
    let a := fun w ↦ pairCoefficients lo hi width m (g w)
    let y := fun z : S × Pair (p+3) ↦ label lo hi width g (z.1.val,z.2)
    let φ := feature (p+3) m
    let f := sieve token readout input pool out Gclip
    (∀ z : S, ∀ i j, |input z.val i j| ≤ 1) →
    (∀ z, ‖(WithLp.toLp 2 (fun i ↦ φ i z) : Coeff _)‖ ≤ V) →
    (∀ w, |y w| ≤ H) → (∀ z : S, ‖a z.val‖ ≤ Gclip) →
    (∃ θ, ∀ z : S, ‖f θ z.val - a z.val‖ ≤ ε) →
    ∀ train : Measure S, ∀ [IsProbabilityMeasure train],
      train.map Subtype.val = cond sim S →
    ∀ Λ : ℝ, 0 ≤ Λ → ((cond target S).rnDeriv (cond sim S) ≤ᵐ[cond sim S] fun _ ↦ ENNReal.ofReal Λ) →
    ∀ fit : (Fin Btr → S × (Fin Qp → Pair (p+3))) → Cube P,
      (∀ s θ, ClusterConcentration.empiricalLoss (lift (pred φ (fun z : S ↦ f (fit s) z.val))) (lift y) s ≤
        ClusterConcentration.empiricalLoss (lift (pred φ (fun z : S ↦ f θ z.val))) (lift y) s) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      let ν := Measure.pi fun _ : Fin Btr ↦ train.prod (Measure.pi fun _ : Fin Qp ↦ pairLaw (p+3))
      ν.real {s | (64*((N:ℝ)+6))*Λ*(ε^2 + H^2/Btr*
        ((P:ℝ)^2 * log (exp 1+P*(T+1)*Btr*V/H) + log (2/δ)+1)) +
        (∫ w in Sᶜ, ‖f (fit s) w - a w‖^2 ∂target) < ∫ w, ‖f (fit s) w - a w‖^2 ∂target} ≤ δ := by
  intro D target sim S g a y φ f unit bx by' ba approx train inst push Λ hΛ dens
  have pairs := observable_labels hc N p lo hi width model _ (fun w : D ↦ hn w.1)
    (fun w : D ↦ loc w.1) (fun w i ↦ hl w.1 i) (fun w ↦ active (hn w.1) w.2) (fun w ↦ X w.1) obs
  have gram := pair_oracle (D := S) lo hi width m (fun z ↦ g z.val) (fun z ↦ pairs.2.1 z.val)
  have mφ (i) : Measurable (φ i) :=
    ((ChebyshevReconstruction.tensorFn _).continuous.measurable.comp measurable_fst).sub
      ((ChebyshevReconstruction.tensorFn _).continuous.measurable.comp measurable_snd)
  have my : Measurable y := pairs.1.comp ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd)
  have ma : Measurable a := by
    rw [show a = _ from funext (pairs.2.2 m)]
    exact (PiLp.continuous_toLp _ _).measurable.comp (measurable_pi_iff.mpr fun i ↦
      group_moment_measurable _ _ _ _ obs lo hi width (Dictionary.index (p+3) m i))
  obtain ⟨_,A,hA,cent⟩ := MaternCentering.gp_centering (T := Unit) hc N p lo hi width model
    Q n hn loc hl X B bX z₀ (κ z₀) (law z₀) obs mX
  have oracleLp : MemLp a 2 target := by
    have h := (cent m 1 (by norm_num) (fun _ ↦ 0) measurable_const 0 (by simp) ()).1
    change MemLp (fun w ↦ (0 : Coeff _) - a w) 2 target at h
    simpa only [zero_sub, ← Pi.neg_def, neg_neg] using h.neg
  obtain ⟨_,_,_,_,_,_,ratio⟩ := gp_gaussian_transfer_tail hc N p lo hi width model n hn loc hl X B bX
    Q z₀ prior κ law mix mixLaw 0 le_rfl
  have ac : cond target S ≪ train.map Subtype.val := push ▸ (ratio T hT).1.1
  have dtrain : (cond target S).rnDeriv (train.map Subtype.val) ≤ᵐ[train.map Subtype.val] fun _ ↦
      ENNReal.ofReal Λ := push ▸ dens
  exact GraphRisk.fixed_graph target S (measurable_accepted N T) train (pairLaw (p+3)) Λ hΛ ac dtrain
    hB hQ φ mφ y my a ma (fun z ↦ (pairs.2.2 m z.val).trans (gram.2 z).symm) gram.1
    token readout input mi unit pool out numbering hP hK T Gclip H V ε hT hG hH hV hVG bx by' ba oracleLp approx

/-- The feature envelope has the square-root dictionary dimension required at the
training schedule. The estimate also holds for the empty dictionary. -/
theorem feature_bound (d m : ℕ) (z : Pair d) :
    ‖(WithLp.toLp 2 (fun i ↦ feature d m i z) : Coeff _)‖ ≤
      (2*(2:ℝ)^d)*sqrt (Fintype.card (Dictionary.Index d m)) := by
  let K := Fintype.card (Dictionary.Index d m)
  let C := 2*(2:ℝ)^d
  have tensor (k : Fin d → ℕ) (v : ChebyshevReconstruction.Cube d) :
      |ChebyshevReconstruction.tensorFn k v| ≤ 2^d := by
    change ‖∏ i, Spectral.ψ (k i) (v i)‖ ≤ _
    rw [norm_prod]
    calc _ ≤ ∏ _ : Fin d, (2:ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ by
              simpa [Dictionary.factor, Spectral.ψ] using Dictionary.factor_bound (le_refl (k i))
                (by decide : 0 ≤ 2) (abs_le.mpr (v i).property))
         _ = _ := by simp
  have coord (i : Fin K) : |feature d m i z| ≤ C := by
    apply (abs_sub ..).trans
    dsimp [C]
    linarith [tensor (Dictionary.index d m i) z.1,tensor (Dictionary.index d m i) z.2]
  let x : Coeff K := WithLp.toLp 2 (fun i ↦ feature d m i z)
  have h : ‖x‖^2 ≤ (K:ℝ)*C^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc _ ≤ ∑ _ : Fin K, C^2 := Finset.sum_le_sum fun i _ ↦ by
              simpa [x] using pow_le_pow_left₀ (abs_nonneg _) (coord i) 2
         _ = _ := by simp
  have hk : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change ‖x‖ ≤ C*sqrt K
  apply le_of_sq_le_sq _ (mul_nonneg hC (sqrt_nonneg _))
  rwa [mul_pow,sq_sqrt hk,mul_comm]

/-- Valid common envelopes in the physical ERM, uniformly over degree and cutoff.
In particular H grows at most as (1+T²)(1+sqrt K), with constants before m,T. -/
theorem training_envelopes {L G : Type*} [PseudoMetricSpace L] [MeasurableSpace G]
    {sites : Set L} (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ)
    (width : ∀ i, lo i < hi i) (model : PhysicalCertificate.GPModel N sites lo hi)
    (n : G → ℕ) (hn : ∀ g, n g ≤ N)
    (loc : (g : G) → Fin (n g) → L) (hl : ∀ g i, loc g i ∈ sites)
    (X : (g : G) → Parameter p →L[ℝ] Parameter (n g)) (B : ℝ) (bX : ∀ g, ‖X g‖ ≤ B) :
    let g := fun w : G × Parameter N ↦ groupLogLik (loc w.1) (active (hn w.1) w.2) (X w.1)
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 1, ∀ m : ℕ,
      let K := Fintype.card (Dictionary.Index (p+3) m)
      let Gclip := C*(1+T^2)
      let V := 1+(2*(2:ℝ)^(p+3))*sqrt K
      let H := Gclip*V
      0 < Gclip ∧ 0 < V ∧ 0 < H ∧ V*Gclip ≤ H ∧
      (∀ z, ‖(WithLp.toLp 2 (fun i ↦ feature (p+3) m i z) : Coeff _)‖ ≤ V) ∧
      ∀ w ∈ accepted (G := G) N T,
        ‖pairCoefficients lo hi width m (g w)‖ ≤ Gclip ∧
        ∀ z : Pair (p+3), |label lo hi width g (w,z)| ≤ H := by
  intro g
  obtain ⟨A,hA,lik⟩ := gp_cutoff_log_bound hc N p lo hi width model n hn loc hl X B bX
  obtain ⟨_,C,_,_,hC,_,spec⟩ := gp_spectral_oracle hc N p lo hi width model
  let D := max (2*A) (C*(1+N+B^2))
  have hD : 0 < D := (by positivity : 0 < 2*A).trans_le (le_max_left ..)
  refine ⟨D,hD,?_⟩
  intro T hT m K Gclip V H
  have hg : 0 < Gclip := by dsimp [Gclip]; positivity
  have hv : 1 ≤ V := by dsimp [V]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨hg,zero_lt_one.trans_le hv,mul_pos hg (zero_lt_one.trans_le hv),
    (mul_comm ..).le,fun z ↦ (feature_bound ..).trans (by dsimp [V,K]; linarith),?_⟩
  intro w hw
  have hy : ‖w.2‖^2 ≤ N*T^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc _ ≤ ∑ _ : Fin N, T^2 := Finset.sum_le_sum fun i _ ↦ by
               simpa using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
         _ = _ := by simp
  constructor
  · apply ((spec m).2 _ (hn w.1) _ (hl w.1) (active (hn w.1) w.2) (X w.1)).2.1.trans
    calc _ ≤ C*((1+(N:ℝ)+B^2)*(1+T^2)) := by
               apply mul_le_mul_of_nonneg_left _ hC.le
               have ha := (active_sq_le (hn w.1) w.2).trans hy
               have hx := pow_le_pow_left₀ (norm_nonneg _) (bX w.1) 2
               calc _ ≤ 1+(N:ℝ)*T^2+B^2 := by linarith
                    _ ≤ _ := by nlinarith [sq_nonneg (B*T), (Nat.cast_nonneg N : (0:ℝ) ≤ N), sq_nonneg T]
         _ = (C*(1+N+B^2))*(1+T^2) := by ring
         _ ≤ Gclip := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  · intro z
    have leg (v : ChebyshevReconstruction.Cube (p+3)) := lik T hT w hw ⟨point lo hi width v,point_mem lo hi width v⟩
    apply (abs_sub ..).trans
    calc _ ≤ (2*A)*T^2 := by dsimp [g]; linarith [leg z.1,leg z.2]
         _ ≤ D*(1+T^2) := mul_le_mul (le_max_left ..) (by linarith) (sq_nonneg _) hD.le
         _ ≤ H := le_mul_of_one_le_right hg.le hv

end Camel.PhysicalGraphRisk
