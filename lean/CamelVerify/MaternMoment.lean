module

public import CamelVerify.IidMoment
public import CamelVerify.PhysicalCertificate

/-! Shrinking spectral empirical process at all finite real moment orders. -/
@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology
namespace Camel.MaternMoment
open MaternScoreTail MaternSpectral

/-- The original outer moment bound and rounded-degree limit, with a single radius
for both conclusions and no moment premise on normalized iid sums. -/
theorem gp_zeta {L : Type*} [PseudoMetricSpace L] {sites : Set L}
    (hc : IsCompact sites) (N p : ℕ) (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : PhysicalCertificate.GPModel N sites lo hi)
    {Ω : Type*} [MeasurableSpace Ω] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P]
      (n : Ω → ℕ) (hn : ∀ w, n w ≤ N) (loc : (w : Ω) → Fin (n w) → L)
      (hl : ∀ w i, loc w i ∈ sites) (Y : (w : Ω) → Parameter (n w))
      (X : (w : Ω) → Parameter p →L[ℝ] Parameter (n w)) (obs : ObservedGroup n loc Y X)
      (r : ℝ), 2 ≤ r →
    let q := ENNReal.ofReal r
    let H := fun w ↦ 1 + ‖Y w‖^2 + ‖X w‖^2
    let g := fun w ↦ groupLogLik (loc w) (Y w) (X w)
    let u := fun m (θ : box lo hi) w ↦ gradient
      (fun z ↦ projection lo hi width m (g w) z - g w z.ofLp) θ.val
    let Z := fun m J (s : Fin J → Ω) ↦ ⨆ θ, ‖(√(J:ℝ))⁻¹ • ∑ j,
      (u m θ (s j) - ∫ w, u m θ w ∂P)‖ₑ
    let α := fun m ↦ ⨆ θ, ‖∫ w, u m θ w ∂P‖
    let ζ := fun m J ↦ SpectralProcess.outerMean (Measure.pi fun _ : Fin J ↦ P) (Z m J)
    MemLp H q P → ∃ C : ℝ, 0 < C ∧
      (∀ m J : ℕ, 0 < J → (SpectralProcess.outerMean (Measure.pi (fun _ : Fin J ↦ P))
        (fun s ↦ Z m J s ^ r)) ^ (1/r) ≤ ENNReal.ofReal (C*((m:ℝ)+1)^2/ρ^m * lpNorm H q P)) ∧
      (∀ m J, ζ m J ≠ ⊤) ∧
      ∀ c : ℝ, 1/(2*log ρ) < c → Tendsto (fun J : ℕ ↦ √(J:ℝ)*α (Rates.degree c J) +
        (ζ (Rates.degree c J) J).toReal) atTop (𝓝 0) := by
  obtain ⟨cl,cv,inter,unit,R,K,hR,hK,series⟩ := gp_posterior_inputs hc N p lo hi width model
  obtain ⟨S,B,hS,hB,tail⟩ := gp_first_derivative_tail hc N p lo hi width model
  let ρ := min R S
  have hρ : 1 < ρ := lt_min hR hS
  have pr : 0 < ρ := zero_lt_one.trans hρ
  refine ⟨ρ,hρ,?_⟩
  intro P _ n hn loc hl Y X obs r hr q H g u Z α ζ hH
  have one : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal (by linarith : (1:ℝ) ≤ r)
  let : Fact (1 ≤ q) := ⟨one⟩
  let : Nonempty (box lo hi) := (inter.mono interior_subset).to_subtype
  have data w := series _ (hn w) (loc w) (hl w) (Y w) (X w)
  have hp : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans hR)
  obtain ⟨A,hA,iid⟩ := IidMoment.scalar_bound (Ω := Ω) hr
  obtain ⟨E,hE,est⟩ := SpectralProcess.physical_score_lp P (p := q) ENNReal.ofReal_ne_top A hA
    (@iid P _) hp (inv_lt_one_of_one_lt₀ hR) cl cv inter (slope lo hi) (offset lo hi) unit
  have sched (c : ℝ) (h : 1/(2*log ρ) < c) := SpectralProcess.score_schedule P u H
    (hH.integrable one) (fun w ↦ by dsimp [H]; positivity) hρ h hB.le (fun m θ w ↦ by
      have pt := (tail _ (hn w) (loc w) (hl w) (Y w) (X w) m).2.2 θ.val θ.property
      simp_rw [← projection_eq_evaluate] at pt
      dsimp only [u,gradient]
      rw [(InnerProductSpace.toDual ℝ (Parameter (p+3))).symm.norm_map]
      apply pt.trans
      change B * (((m:ℝ)+1)^2*(S^m)⁻¹) * H w ≤ _
      apply mul_le_mul_of_nonneg_right _ (by dsimp [H]; positivity)
      simp only [div_eq_mul_inv,← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (inv_le_inv₀ (pow_pos (zero_lt_one.trans hS) _) (pow_pos pr _)).mpr
        (pow_le_pow_left₀ pr.le (min_le_right R S) m))
  refine ⟨E*K+1,by positivity,?_,(sched _ (by linarith : 1/(2*log ρ)<1/(2*log ρ)+1)).1,
    fun c h ↦ (sched c h).2⟩
  intro m J hJ
  let a := fun k w ↦ moment lo hi width (g w) k
  let f := fun w (z : Parameter (p+3)) ↦ g w z.ofLp
  have b := est a f (K • H) (hH.const_smul K) (fun w ↦ mul_nonneg hK (by dsimp [H]; positivity))
    (fun k ↦ (group_moment_measurable n loc Y X obs lo hi width k).aestronglyMeasurable)
    (fun k w ↦ (data w).1 k) (fun w ↦ (data w).2.1) (fun w ↦ (data w).2.2.1) m J hJ
  have poly (w) : SpectralTail.polynomial m (fun k ↦ a k w) (slope lo hi) (offset lo hi) =
      projection lo hi width m (g w) := by
    funext z
    rw [projection_eq_evaluate,SpectralTail.polynomial_eq_evaluate]; rfl
  simp only [poly,q,ENNReal.toReal_ofReal (by linarith : 0 ≤ r)] at b
  apply b.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [lpNorm_const_smul]
  change E * ((m:ℝ)+1)^2 * R⁻¹^m * (‖K‖ * lpNorm H q P) ≤ _
  rw [Real.norm_of_nonneg hK,inv_pow]
  calc _ = ((E*K)*((m:ℝ)+1)^2/R^m) * lpNorm H q P := by ring
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
         apply div_le_div₀ (by positivity) _ (pow_pos pr _) (pow_le_pow_left₀ pr.le (min_le_left R S) m)
         gcongr; linarith

end Camel.MaternMoment
