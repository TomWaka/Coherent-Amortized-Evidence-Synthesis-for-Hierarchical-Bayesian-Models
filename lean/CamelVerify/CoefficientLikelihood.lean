module

public import CamelVerify.MaternScoreTail
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Uniform regularity of the truncated group likelihood in normalized data coordinates. -/

@[expose] public section
open MeasureTheory Real Set Filter
open scoped Topology
namespace Camel.CoefficientLikelihood
open MaternScoreTail MaternAnalytic

/-- One coordinate for the mask, one for the response, followed by covariates and locations. -/
abbrev Col (p q : ℕ) := Unit ⊕ (Unit ⊕ (Fin p ⊕ Fin q))
abbrev Tokens (N p q : ℕ) := EuclideanSpace ℝ (Fin N × Col p q)

def maskCol {p q : ℕ} : Col p q := .inl ()
def yCol {p q : ℕ} : Col p q := .inr (.inl ())
def xCol {p q : ℕ} (j : Fin p) : Col p q := .inr (.inr (.inl j))
def sCol {p q : ℕ} (j : Fin q) : Col p q := .inr (.inr (.inr j))

variable {N n p q : ℕ}
noncomputable def response (e : Fin n ↪ Fin N) (z : Tokens N p q) (T : ℝ) :=
  fun i ↦ T * (2 * z (e i, yCol) - 1)
noncomputable def design (e : Fin n ↪ Fin N) (z : Tokens N p q) (B : ℝ) :
    Matrix (Fin n) (Fin p) ℝ := fun i j ↦ B * (2*z (e i, xCol j)-1)
noncomputable def site (a b : Fin q → ℝ) (z : Tokens N p q) (i : Fin N) : Parameter q :=
  WithLp.toLp 2 (fun j ↦ a j + (b j - a j) * z (i, sCol j))
noncomputable def distances (e : Fin n ↪ Fin N) (a b : Fin q → ℝ) (z : Tokens N p q) :
    Fin n → Fin n → ℝ := fun i j ↦ sqrt 3 * dist (site a b z (e i)) (site a b z (e j))

/-- Decode the normalized active rows and evaluate the manuscript log likelihood. -/
noncomputable def likelihood (e : Fin n ↪ Fin N) (a b : Fin q → ℝ) (B T : ℝ) (z : Tokens N p q) :=
  realLogLik (distances e a b z) ⟨p, by omega⟩ ⟨p+1, by omega⟩ ⟨p+2, by omega⟩
    (Fin.castAdd 3) (response e z T) (design e z B)

-- Separate the distance map from the smooth finite-dimensional likelihood.
private abbrev Args (N n p q : ℕ) := (Tokens N p q × (Fin n → Fin n → ℝ)) × ((Fin (p+3) → ℝ) × ℝ)
private noncomputable def covAt (w : Args N n p q) :=
  Identification.covariance w.1.2 (w.2.1 ⟨p+1, by omega⟩)
    (exp (w.2.1 ⟨p, by omega⟩)) (exp (w.2.1 ⟨p+2, by omega⟩))

private noncomputable def scaled (e : Fin n ↪ Fin N) (B : ℝ) (w : Args N n p q) :=
  let v := fun i ↦ 2*w.1.1 (e i,yCol)-1 - w.2.2 *
    ∑ j, design e w.1.1 B i j * w.2.1 (Fin.castAdd 3 j)
  Neg.neg ((∑ i, ∑ j, v i * (covAt w)⁻¹ i j * v j) +
    w.2.2^2 * (log (covAt w).det + (n:ℝ)*log (2*π))) / 2

private theorem det_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix (Fin n) (Fin n) ℝ) (x : E)
    (h : ∀ i j, ContDiffAt ℝ 1 (fun y ↦ A y i j) x) :
    ContDiffAt ℝ 1 (fun y ↦ (A y).det) x := by simp_rw [Matrix.det_apply']; fun_prop

private theorem scaled_smooth (e : Fin n ↪ Fin N) (B : ℝ) (x : Args N n p q)
    (nz : (covAt x).det ≠ 0) : ContDiffAt ℝ 1 (scaled e B) x := by
  have θ (j : Fin (p+3)) : ContDiffAt ℝ 1 (fun w : Args N n p q ↦ w.2.1 j) x :=
    ((contDiff_apply ℝ _ j).comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have rad (i j : Fin n) : ContDiffAt ℝ 1 (fun w : Args N n p q ↦ w.1.2 i j *
      exp (-w.2.1 ⟨p+1,by omega⟩)) x :=
    (((contDiff_apply_apply ℝ i j).comp (contDiff_snd.comp contDiff_fst)).contDiffAt).mul
      (θ _).neg.exp
  have entries (i j : Fin n) : ContDiffAt ℝ 1 (fun w : Args N n p q ↦ covAt w i j) x := by
    unfold covAt Identification.covariance Matern.corr
    apply ContDiffAt.add ((θ _).exp.mul ((contDiffAt_const.add (rad i j)).mul (rad i j).neg.exp))
    by_cases h : i = j
    · simpa only [ite_eq_left h] using (θ ⟨p+2,by omega⟩).exp
    · simp only [ite_eq_right h]; exact contDiffAt_const
  have hd := det_smooth covAt x entries
  have inv (i j : Fin n) : ContDiffAt ℝ 1 (fun w : Args N n p q ↦ (covAt w)⁻¹ i j) x := by
    have adj : ContDiffAt ℝ 1 (fun w : Args N n p q ↦ (covAt w).adjugate i j) x := by
      simp_rw [Matrix.adjugate_apply]
      apply det_smooth
      intro k l
      by_cases hk : k = j
      · subst k; simp_rw [Matrix.updateRow_self]; exact contDiffAt_const
      · simp_rw [Matrix.updateRow_ne hk]; exact entries k l
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact (hd.inv nz).mul adj
  have hl := hd.log nz
  have tok (i : Fin N × Col p q) :
      ContDiffAt ℝ 1 (fun w : Args N n p q ↦ w.1.1 i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  let v := fun (w : Args N n p q) i ↦ 2*w.1.1 (e i,yCol)-1 - w.2.2 *
    ∑ j, design e w.1.1 B i j * w.2.1 (Fin.castAdd 3 j)
  have hv (i : Fin n) : ContDiffAt ℝ 1 (fun w ↦ v w i) x := by
    unfold v design
    apply ContDiffAt.sub ((contDiffAt_const.mul (tok _)).sub contDiffAt_const)
    apply ContDiffAt.mul (contDiff_snd.comp contDiff_snd).contDiffAt
    apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.mul (contDiffAt_const.mul ((contDiffAt_const.mul (tok _)).sub contDiffAt_const))
    exact θ _
  change ContDiffAt ℝ 1 (fun w ↦ -((∑ i, ∑ j, v w i * (covAt w)⁻¹ i j * v w j) +
    w.2.2^2 * (log (covAt w).det + (n:ℝ)*log (2*π))) / 2) x
  have ht : ContDiffAt ℝ 1 (fun w : Args N n p q ↦ w.2.2) x :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hquad : ContDiffAt ℝ 1 (fun w ↦ ∑ i, ∑ j, v w i * (covAt w)⁻¹ i j * v w j) x :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ((hv i).mul (inv i j)).mul (hv j)
  exact ((hquad.add ((ht.pow 2).mul (hl.add contDiffAt_const))).neg).div_const 2

private def cube (N p q : ℕ) : Set (Tokens N p q) := {z | ∀ i, z i ∈ Icc 0 1}

private theorem compact_cube : IsCompact (cube N p q) := by
  let f : (Fin N × Col p q → ℝ) → Tokens N p q := WithLp.toLp 2
  have eqn : cube N p q = f '' (Icc 0 1) := by
    ext z
    constructor
    · intro h
      exact ⟨z.ofLp, ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, rfl⟩
    · rintro ⟨u, ⟨hl,hu⟩, rfl⟩
      exact fun i ↦ ⟨hl i, hu i⟩
  rw [eqn]
  exact isCompact_Icc.image (PiLp.continuous_toLp _ _)

private theorem sites_smooth (a b : Fin q → ℝ) :
    ContDiff ℝ 1 (fun z : Tokens N p q ↦ site a b z) := by
  apply contDiff_pi.mpr
  intro i
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q ↦ ℝ)).symm.contDiff.comp
  change ContDiff ℝ 1 (fun z : Tokens N p q ↦ fun j ↦ a j + (b j - a j) * z (i,sCol j))
  apply contDiff_pi.mpr
  intro j
  exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (i,sCol j)).contDiff)

/-- The active slots lie in the admissible site domain. Normalized coordinates
are in the unit cube, including the binary mask entries. -/
def Good (e : Fin n ↪ Fin N) (a b : Fin q → ℝ) (S : Set (Parameter q)) (z : Tokens N p q) :=
  (∀ i, z i ∈ Icc 0 1) ∧ ∀ i, site a b z (e i) ∈ S

private theorem compact_good (e : Fin n ↪ Fin N) (a b : Fin q → ℝ) {S : Set (Parameter q)}
    (hS : IsCompact S) : IsCompact {z : Tokens N p q | Good e a b S z} := by
  have eqn : {z : Tokens N p q | Good e a b S z} =
      cube N p q ∩ ⋂ i, (fun z : Tokens N p q ↦ site a b z (e i)) ⁻¹' S := by
    ext; simp [Good, cube]
  rw [eqn]
  exact compact_cube.inter_right (isClosed_iInter fun i ↦ hS.isClosed.preimage
    ((continuous_apply (e i)).comp (sites_smooth a b).continuous))

private theorem distances_lip (e : Fin n ↪ Fin N) (a b : Fin q → ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (distances (p := p) e a b) (cube N p q) := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (compact_cube (N := N) (p := p) (q := q)) (sites_smooth a b).locallyLipschitz.locallyLipschitzOn
  let A : NNReal := ⟨sqrt 3 * (2*K), by positivity⟩
  refine ⟨A, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have pos : 0 ≤ (A:ℝ)*dist x y := by positivity
  apply (dist_pi_le_iff pos).mpr
  intro i
  apply (dist_pi_le_iff pos).mpr
  intro j
  have one (v : Fin N) : dist (site a b x v) (site a b y v) ≤ K*dist x y :=
    (dist_le_pi_dist _ _ v).trans (hK.dist_le_mul x hx y hy)
  change dist (sqrt 3 * _) (sqrt 3 * _) ≤ _
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have h := (dist_dist_dist_le (site a b x (e i)) (site a b x (e j))
    (site a b y (e i)) (site a b y (e j))).trans (add_le_add (one _) (one _))
  exact (mul_le_mul_of_nonneg_left h (sqrt_nonneg 3)).trans_eq (by change _ = (sqrt 3 * (2*(K:ℝ))) * dist x y; ring)

private noncomputable def lift (e : Fin n ↪ Fin N) (a b : Fin q → ℝ)
    (w : Tokens N p q × ((Fin (p+3) → ℝ) × ℝ)) : Args N n p q :=
  ((w.1,distances e a b w.1),w.2)

private theorem lift_cont (e : Fin n ↪ Fin N) (a b : Fin q → ℝ) : Continuous (lift (p := p) e a b) := by
  have h (i : Fin N) := (continuous_apply i).comp (sites_smooth (N := N) (p := p) a b).continuous
  unfold lift distances
  fun_prop

private theorem rescale (e : Fin n ↪ Fin N) (a b : Fin q → ℝ) (B T : ℝ) (hp : T ≠ 0)
    (z : Tokens N p q) (θ : Fin (p+3) → ℝ) : likelihood e a b B T z θ =
      T^2 * scaled e B (lift e a b (z,θ,T⁻¹)) := by
  let v := fun i ↦ 2*z (e i,yCol)-1 - T⁻¹ * ∑ j, design e z B i j * θ (Fin.castAdd 3 j)
  have res (i) : response e z T i - ∑ j, design e z B i j * θ (Fin.castAdd 3 j) = T*v i := by
    dsimp [response,v]; field_simp
  let K := covAt (lift e a b (z,θ,T⁻¹))
  change -((∑ i, ∑ j, _ * K⁻¹ i j * _) + log K.det + _) / 2 =
    T^2 * (-((∑ i, ∑ j, v i * K⁻¹ i j * v j) + T⁻¹^2*(log K.det + _)) / 2)
  simp_rw [res]
  have term (i j) : T*v i*K⁻¹ i j*(T*v j) = T^2 * (v i*K⁻¹ i j*v j) := by ring
  simp_rw [term, ← Finset.mul_sum]
  field_simp
  ring

/-- Fixed active slots. The bound is uniform in the degree-independent data variables,
the physical parameter, and the truncation level. -/
theorem likelihood_bounds (e : Fin n ↪ Fin N) (a b : Fin q → ℝ) (B : ℝ)
    {S : Set (Parameter q)} (hS : IsCompact S) (lo hi : Fin (p+3) → ℝ)
    (nz : ∀ z : Tokens N p q, Good e a b S z → ∀ θ ∈ Icc lo hi,
      (Identification.covariance (distances e a b z) (θ ⟨p+1,by omega⟩)
        (exp (θ ⟨p,by omega⟩)) (exp (θ ⟨p+2,by omega⟩))).det ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ≥ 1, ∀ z : Tokens N p q, Good e a b S z →
      ContinuousOn (likelihood e a b B T z) (Icc lo hi) ∧
      (∀ θ ∈ Icc lo hi, |likelihood e a b B T z θ| ≤ C*(1+T^2)) ∧
      ∀ z', Good e a b S z' → ∀ θ ∈ Icc lo hi,
        |likelihood e a b B T z θ - likelihood e a b B T z' θ| ≤ C*(1+T^2)*dist z z' := by
  let domain := {z : Tokens N p q | Good e a b S z} ×ˢ ((Icc lo hi) ×ˢ (Icc (0:ℝ) 1))
  let image := lift e a b '' domain
  have compact : IsCompact image := ((compact_good e a b hS).prod
    (isCompact_Icc.prod isCompact_Icc)).image (lift_cont e a b)
  have smooth (x) (hx : x ∈ image) : ContDiffAt ℝ 1 (scaled e B) x := by
    obtain ⟨⟨z,θ,t⟩,hz,rfl⟩ := hx
    exact scaled_smooth e B _ (nz _ hz.1 _ hz.2.1)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact (f := scaled e B)
    (fun x hx ↦ by obtain ⟨k,u,hu,hh⟩ := (smooth x hx).exists_lipschitzOnWith
                   exact ⟨k,u,mem_nhdsWithin_of_mem_nhds hu,hh⟩)
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨A,hA⟩ := distances_lip (p := p) e a b
  let L := (K : ℝ)*max 1 (A:ℝ)
  let C := max (max 0 M) L
  have hL : 0 ≤ L := mul_nonneg K.coe_nonneg (le_max_of_le_left zero_le_one)
  have hC : 0 ≤ C := (le_max_left 0 M).trans (le_max_left ..)
  refine ⟨C,hC, ?_⟩
  intro T hT z hz
  have hp : 0 < T := by linarith
  have mem (z' : Tokens N p q) (hz' : Good e a b S z') (θ) (hθ : θ ∈ Icc lo hi) :
      lift e a b (z',θ,T⁻¹) ∈ image :=
    ⟨_, ⟨hz', hθ, inv_nonneg.mpr hp.le, inv_le_one_of_one_le₀ hT⟩, rfl⟩
  simp_rw [rescale e a b B T hp.ne']
  refine ⟨?_, ?_, ?_⟩
  · have c : Continuous (fun θ ↦ lift e a b (z,θ,T⁻¹)) := (lift_cont e a b).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    rw [show likelihood e a b B T z = _ from funext (rescale e a b B T hp.ne' z)]
    exact continuousOn_const.mul (hK.continuousOn.comp c.continuousOn (fun x hx ↦ mem _ hz _ hx))
  · intro θ hθ
    rw [abs_mul,abs_of_nonneg (sq_nonneg T)]
    have h := (hM _ (mem _ hz _ hθ)).trans ((le_max_right 0 M).trans (le_max_left _ L))
    calc _ ≤ T^2 * C := mul_le_mul_of_nonneg_left h (sq_nonneg _)
         _ ≤ _ := by nlinarith
  · intro z' hz' θ hθ
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg T)]
    have dl : dist (lift e a b (z,θ,T⁻¹)) (lift e a b (z',θ,T⁻¹)) ≤
        max 1 (A : ℝ)*dist z z' := by
      change max (max (dist z z') (dist (distances e a b z) (distances e a b z')))
        (dist (θ,T⁻¹) (θ,T⁻¹)) ≤ _
      rw [dist_self]
      apply max_le _ (mul_nonneg (le_max_of_le_left zero_le_one) dist_nonneg)
      apply max_le
      · exact le_mul_of_one_le_left dist_nonneg (le_max_left ..)
      · exact (hA.dist_le_mul _ hz.1 _ hz'.1).trans (mul_le_mul_of_nonneg_right
          (le_max_right ..) dist_nonneg)
    have le := (hK.dist_le_mul _ (mem _ hz _ hθ) _ (mem _ hz' _ hθ)).trans
      (mul_le_mul_of_nonneg_left dl K.coe_nonneg)
    calc _ ≤ T^2 * (L*dist z z') := mul_le_mul_of_nonneg_left (le.trans_eq (by dsimp [L]; ring)) (sq_nonneg _)
         _ ≤ C*(1+T^2)*dist z z' := by
           have hCL : L ≤ C := le_max_right .. 
           nlinarith [mul_nonneg (sub_nonneg.mpr hCL) (mul_nonneg (sq_nonneg T) (show 0 ≤ dist z z' from dist_nonneg)),
             mul_nonneg hC (show 0 ≤ dist z z' from dist_nonneg)]

end Camel.CoefficientLikelihood
