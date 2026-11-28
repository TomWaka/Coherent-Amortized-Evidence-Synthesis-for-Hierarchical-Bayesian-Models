module

public import CamelVerify.MaternEnvelope
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.SesquilinearForm.Star
public import Mathlib.Analysis.Matrix.Normed

/-! A uniform neighborhood for the principal logarithm of the Matérn covariance determinant. -/

@[expose] public section

open Set Matrix Metric Complex
open scoped Topology Matrix.Norms.Elementwise

namespace Camel.MaternAnalytic

abbrev Params (d : ℕ) := Fin d → ℂ
abbrev Distances (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def cov {n d : ℕ} (D : Distances n) (u s t : Fin d) (z : Params d) :
    Matrix (Fin n) (Fin n) ℂ := fun i j ↦
  Complex.exp (z u) * Matern.complexCorr (D i j) (z s) +
    if i = j then Complex.exp (z t) else 0

private theorem cov_cont {n d : ℕ} (u s t : Fin d) :
    Continuous (fun w : Distances n × Params d ↦ cov w.1 u s t w.2) := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  by_cases h : i = j <;> simp [cov, Matern.complexCorr, h] <;> fun_prop

private theorem det_diff {α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α] {n : ℕ}
    {M : α → Matrix (Fin n) (Fin n) ℂ} {x : α}
    (h : ∀ i j, DifferentiableAt ℂ (fun z ↦ M z i j) x) :
    DifferentiableAt ℂ (fun z ↦ (M z).det) x := by
  simp_rw [det_apply']; fun_prop

private theorem entry_diff {n d : ℕ} (D : Distances n) (u s t : Fin d) (i j : Fin n)
    (x : Params d) : DifferentiableAt ℂ (fun z ↦ cov D u s t z i j) x := by
  by_cases h : i = j <;> simp [cov, Matern.complexCorr, h] <;> fun_prop

/-- The real model supplies a positive semidefinite latent correlation matrix.
Adding the strictly positive nugget gives a strictly positive real determinant. -/
theorem real_det_pos {n d : ℕ} (D : Distances n) (u s t : Fin d) (x : Fin d → ℝ)
    (latent : Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (D i j * Real.exp (-x s)))) :
    0 < ((cov D u s t (fun i ↦ (x i : ℂ))).det).re := by
  let R : Distances n := fun i j ↦ Matern.corr (D i j * Real.exp (-x s))
  let K : Distances n := Real.exp (x u) • R + Real.exp (x t) • 1
  have pos : K.PosDef := Matrix.PosDef.posSemidef_add (latent.smul (Real.exp_nonneg _))
    (Matrix.PosDef.smul Matrix.PosDef.one (Real.exp_pos _))
  have eqn : cov D u s t (fun i ↦ (x i : ℂ)) = K.map Complex.ofRealHom := by
    ext i j
    by_cases h : i = j <;> simp [cov, K, R, Matern.complexCorr_extends, h, Complex.ofReal_exp,
      Matrix.smul_apply, smul_eq_mul] <;>
      change Complex.exp _ * _ = ((Real.exp _ * Matern.corr _ : ℝ) : ℂ) <;>
      simp only [Complex.ofReal_mul, Complex.ofReal_exp]
  rw [eqn]
  change 0 < (Complex.ofRealHom.mapMatrix K).det.re
  rw [← RingHom.map_det]
  exact pos.det_pos

/-- A single thickness works on the product of the compact design set and the real
parameter set. Shrinking the tube keeps every determinant in the right half-plane. -/
theorem common_tube {n d : ℕ} {S : Set (Distances n)} {Θ : Set (Fin d → ℝ)}
    (hS : IsCompact S) (hΘ : IsCompact Θ) (u s t : Fin d)
    (latent : ∀ D ∈ S, ∀ x ∈ Θ,
      Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (D i j * Real.exp (-x s)))) :
    let realBox := (fun x : Fin d → ℝ ↦ fun i ↦ (x i : ℂ)) '' Θ
    ∃ δ : ℝ, 0 < δ ∧ ∀ D ∈ S, ∀ z ∈ thickening δ realBox, 0 < (cov D u s t z).det.re := by
  intro realBox
  have comp : IsCompact realBox := hΘ.image (by fun_prop)
  let O := {w : Distances n × Params d | 0 < (cov w.1 u s t w.2).det.re}
  have ho : IsOpen O := isOpen_lt continuous_const (Complex.continuous_re.comp
    (cov_cont u s t).matrix_det)
  have sub0 : S ×ˢ realBox ⊆ O := by
    intro w hw
    obtain ⟨D,z⟩ := w
    change D ∈ S ∧ z ∈ realBox at hw
    obtain ⟨hD,x,hx,rfl⟩ := hw
    exact real_det_pos D u s t x (latent D hD x hx)
  obtain ⟨δ,hδ,sub⟩ := (hS.prod comp).exists_thickening_subset_open ho sub0
  refine ⟨δ,hδ, fun D hD z hz ↦ ?_⟩
  rw [mem_thickening_iff_exists_edist_lt] at hz
  obtain ⟨v,hv,hd⟩ := hz
  apply sub (a := (D,z))
  rw [mem_thickening_iff_exists_edist_lt]
  exact ⟨(D,v), ⟨hD,hv⟩, by simpa [Prod.edist_eq] using hd⟩

noncomputable def logLik {n p d : ℕ} (D : Distances n) (u s t : Fin d)
    (b : Fin p → Fin d) (Y : Fin n → ℂ) (X : Matrix (Fin n) (Fin p) ℂ) (z : Params d) : ℂ :=
  let K := cov D u s t z
  let v := fun i ↦ Y i - ∑ j, X i j * z (b j)
  Neg.neg ((∑ i, ∑ j, v i * K⁻¹ i j * v j) + Complex.log K.det + (n : ℂ) * Real.log (2 * Real.pi)) / 2

set_option maxHeartbeats 1200000 in
/-- Complex differentiability of the full Gaussian log density on the common branch. -/
theorem logLik_diff {n p d : ℕ} (D : Distances n) (u s t : Fin d)
    (b : Fin p → Fin d) (Y : Fin n → ℂ) (X : Matrix (Fin n) (Fin p) ℂ) (z : Params d)
    (pos : 0 < (cov D u s t z).det.re) : DifferentiableAt ℂ (logLik D u s t b Y X) z := by
  let K := cov D u s t
  have detD : DifferentiableAt ℂ (fun w ↦ (K w).det) z :=
    det_diff (M := K) (entry_diff D u s t · · z)
  have nz : (K z).det ≠ 0 := fun h ↦ by change 0 < (K z).det.re at pos; simp [h] at pos
  have adj (i j : Fin n) : DifferentiableAt ℂ (fun w ↦ (K w).adjugate i j) z := by
    simp_rw [Matrix.adjugate_apply]; apply det_diff; intro a c
    by_cases h : a = j
    · subst a; simp_rw [Matrix.updateRow_self]; exact
        (differentiableAt_const (𝕜 := ℂ) (x := z) (c := (Pi.single (M := fun _ : Fin n ↦ ℂ) i 1) c))
    · simp_rw [Matrix.updateRow_ne h]; exact entry_diff D u s t a c z
  have invD (i j : Fin n) : DifferentiableAt ℂ (fun w ↦ (K w)⁻¹ i j) z := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact (detD.inv nz).mul (adj i j)
  have logD : DifferentiableAt ℂ (fun w ↦ Complex.log (K w).det) z :=
    detD.clog (Or.inl pos)
  have resD (i : Fin n) : DifferentiableAt ℂ (fun w : Params d ↦ Y i - ∑ k, X i k * w (b k)) z := by fun_prop
  let v := fun (i : Fin n) (w : Params d) ↦ Y i - ∑ k, X i k * w (b k)
  let q := fun w ↦ ∑ i, ∑ j, v i w * (K w)⁻¹ i j * v j w
  have hq : DifferentiableAt ℂ q z := DifferentiableAt.fun_sum fun i _ ↦
    DifferentiableAt.fun_sum fun j _ ↦ ((resD i).mul (invD i j)).mul (resD j)
  change DifferentiableAt ℂ (fun w ↦ -(q w + Complex.log (K w).det +
    (n : ℂ)*Real.log (2*Real.pi)) / 2) z
  simp only [div_eq_mul_inv]
  exact (((hq.add logD).add (differentiableAt_const _)).neg).mul (differentiableAt_const _)

/-- Uniform entry bounds for the inverse and the log determinant on a smaller tube. -/
theorem compact_bounds {n d : ℕ} {S : Set (Distances n)} {T : Set (Params d)}
    (hS : IsCompact S) (hT : IsCompact T) (u s t : Fin d)
    (pos : ∀ D ∈ S, ∀ z ∈ T, 0 < (cov D u s t z).det.re) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ D ∈ S, ∀ z ∈ T,
      ‖(cov D u s t z)⁻¹‖ ≤ M ∧ ‖Complex.log (cov D u s t z).det‖ ≤ M ∧ ‖z‖ ≤ M := by
  let K := fun w : Distances n × Params d ↦ cov w.1 u s t w.2
  let B := fun w ↦ ‖(K w)⁻¹‖ + ‖Complex.log (K w).det‖ + ‖w.2‖
  have cK : Continuous K := cov_cont u s t
  have hc : ContinuousOn B (S ×ˢ T) := by
    intro w hw
    have hp := pos w.1 hw.1 w.2 hw.2
    have nz : (K w).det ≠ 0 := fun he ↦ by change 0 < (K w).det.re at hp; simp [he] at hp
    have ci := (continuousAt_matrix_inv (K w) (by
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv by funext a; exact Ring.inverse_eq_inv a]; exact continuousAt_inv₀ nz)).comp (x := w) cK.continuousAt
    have cl := (continuousAt_clog (Or.inl hp)).comp (x := w) cK.matrix_det.continuousAt
    exact ((ci.norm.add cl.norm).add continuous_snd.continuousAt.norm).continuousWithinAt
  obtain ⟨C,hC⟩ := (hS.prod hT).bddAbove_image hc
  refine ⟨max 1 C, le_max_left .., fun D hD z hz ↦ ?_⟩
  have hb := (hC (mem_image_of_mem B (show (D,z) ∈ S ×ˢ T from ⟨hD,hz⟩))).trans (le_max_right 1 C)
  change ‖(cov D u s t z)⁻¹‖ + ‖Complex.log (cov D u s t z).det‖ + ‖z‖ ≤ _ at hb
  have h1 := norm_nonneg (cov D u s t z)⁻¹
  have h2 := norm_nonneg (Complex.log (cov D u s t z).det)
  have h3 := norm_nonneg z
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A compact complex parameter set controls the entire bilinear log density by the
paper's quadratic envelope. A and B bound the response and design entries. -/
theorem logLik_bound {n p d : ℕ} {S : Set (Distances n)} {T : Set (Params d)}
    (hS : IsCompact S) (hT : IsCompact T) (u s t : Fin d)
    (pos : ∀ D ∈ S, ∀ z ∈ T, 0 < (cov D u s t z).det.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ S, ∀ z ∈ T, ∀ (b : Fin p → Fin d)
      (Y : Fin n → ℂ) (X : Matrix (Fin n) (Fin p) ℂ) (A B : ℝ),
      0 ≤ A → 0 ≤ B → (∀ i, ‖Y i‖ ≤ A) → (∀ i j, ‖X i j‖ ≤ B) →
      ‖logLik D u s t b Y X z‖ ≤ C * (1 + A^2 + B^2) := by
  obtain ⟨M,hM,bd⟩ := compact_bounds hS hT u s t pos
  let P := (p : ℝ)*M
  let c := (n : ℝ)^2*M*(1+P^2)
  let L := ‖(n : ℂ)*(Real.log (2*Real.pi) : ℝ)‖
  have hm : 0 ≤ M := by linarith
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨c+M+L, by dsimp [L]; positivity, fun D hD z hz b Y X A B hA hB hY hX ↦ ?_⟩
  obtain ⟨hi,hl,hz'⟩ := bd D hD z hz
  let v := fun i ↦ Y i - ∑ j, X i j*z (b j)
  have hv (i : Fin n) : ‖v i‖ ≤ A+P*B := by
    apply (norm_sub_le ..).trans (add_le_add (hY i) _)
    calc ‖∑ j, X i j*z (b j)‖ ≤ ∑ j : Fin p, B*M := norm_sum_le_of_le _ fun j _ ↦ by
           rw [norm_mul]; exact mul_le_mul (hX i j) ((norm_le_pi_norm z _).trans hz') (norm_nonneg _) hB
         _ = P*B := by simp [P]; ring
  let K := cov D u s t z
  have hp : 0 ≤ A+P*B := by dsimp [P]; positivity
  have hq : ‖∑ i, ∑ j, v i*K⁻¹ i j*v j‖ ≤ (n : ℝ)^2*M*(A+P*B)^2 := calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (A+P*B)*M*(A+P*B) := norm_sum_le_of_le _ fun i _ ↦
      norm_sum_le_of_le _ fun j _ ↦ by
        simp only [norm_mul]
        exact mul_le_mul (mul_le_mul (hv i) ((Matrix.norm_apply_le_norm _).trans hi)
          (norm_nonneg _) hp) (hv j) (norm_nonneg _) (mul_nonneg hp hm)
    _ = _ := by simp; ring
  have sqb : (A+P*B)^2 ≤ (1+P^2)*(1+A^2+B^2) := by nlinarith [sq_nonneg (P*A-B), sq_nonneg P]
  have hq' := hq.trans (mul_le_mul_of_nonneg_left sqb (show 0 ≤ (n:ℝ)^2*M by positivity))
  change ‖-(_ + _ + _) / (2:ℂ)‖ ≤ _
  rw [norm_div, norm_neg, Complex.norm_two]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have tri := (norm_add_le ((∑ i, ∑ j, v i*K⁻¹ i j*v j) + Complex.log K.det)
    ((n:ℂ)*(Real.log (2*Real.pi):ℝ))).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hq' hl)) le_rfl)
  change ‖(∑ i, ∑ j, v i*K⁻¹ i j*v j) + Complex.log K.det + _‖ ≤ _
  apply tri.trans
  have hH : 1 ≤ 1+A^2+B^2 := by nlinarith [sq_nonneg A, sq_nonneg B]
  have hL : 0 ≤ L := norm_nonneg _
  change _ + M + L ≤ _
  dsimp only [c] at *
  nlinarith [mul_le_mul_of_nonneg_left hH (add_nonneg hm hL),
    mul_nonneg hc (by linarith : 0 ≤ 1+A^2+B^2)]

/-- The physical affine transform of a product Bernstein ellipse in cosine coordinates. -/
noncomputable def physical {d : ℕ} (a w : Fin d → ℝ) (v : Params d) : Params d :=
  fun i ↦ a i + w i * v i

noncomputable def phasePoint {d : ℕ} (a w : Fin d → ℝ) (v y : Fin d → ℝ) : Params d :=
  physical a w (fun i ↦ Complex.cos (v i + y i * I))

set_option maxHeartbeats 1600000 in
/-- One positive strip height works simultaneously in all parameter coordinates, on
the full compact geometry set of a fixed size. The constant multiplies the Euclidean
response and operator design envelope in the manuscript. -/
theorem ellipse {n p d : ℕ} {S : Set (Distances n)} (hS : IsCompact S)
    (a w : Fin d → ℝ) (u s t : Fin d)
    (latent : ∀ D ∈ S, ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc (-1) 1) →
      Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr
        (D i j * Real.exp (-(a s+w s*x s))))) :
    ∃ h C : ℝ, 0 < h ∧ 0 ≤ C ∧ ∀ D ∈ S, ∀ v y : Fin d → ℝ,
      (∀ i, v i ∈ Icc (-Real.pi) Real.pi) → (∀ i, |y i| ≤ h) →
      let z := phasePoint a w v y
      ∀ (b : Fin p → Fin d) (Y : EuclideanSpace ℝ (Fin n))
        (X : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      let F := logLik D u s t b (fun i ↦ (Y i : ℂ))
        (fun i j ↦ ((X (EuclideanSpace.single j 1) i : ℝ) : ℂ))
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ C*(1+‖Y‖^2+‖X‖^2) := by
  let E : Set (Fin d → ℝ) := univ.pi (fun _ ↦ Icc (-Real.pi) Real.pi)
  let P := fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ phasePoint a w q.1 q.2
  have cp : Continuous P := by change Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ (a i : ℂ)+(w i : ℂ)*Complex.cos (q.1 i+q.2 i*I)); fun_prop
  let R := P '' (E ×ˢ ({0} : Set (Fin d → ℝ)))
  have ec : IsCompact E := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have rc : IsCompact R := (ec.prod isCompact_singleton).image cp
  let O := {q : Distances n × Params d | 0 < (cov q.1 u s t q.2).det.re}
  have ho : IsOpen O := isOpen_lt continuous_const (Complex.continuous_re.comp (cov_cont u s t).matrix_det)
  have base : S ×ˢ R ⊆ O := by
    rintro ⟨D,z⟩ ⟨hD,⟨⟨v,y⟩,⟨_,hy⟩,rfl⟩⟩
    obtain rfl : y = 0 := hy
    change 0 < (cov D u s t (fun i ↦ (a i : ℂ)+(w i : ℂ)*Complex.cos ((v i : ℂ)+(0:ℂ)*I))).det.re
    simpa [← Complex.ofReal_cos] using
      real_det_pos D u s t (fun i ↦ a i+w i*Real.cos (v i))
        (latent D hD _ (fun i ↦ Real.cos_mem_Icc _))
  let o := (fun z : Distances n × ((Fin d → ℝ) × (Fin d → ℝ)) ↦ (z.1,P z.2)) ⁻¹' O
  have op : IsOpen o := ho.preimage (continuous_fst.prodMk (cp.comp continuous_snd))
  have incl : S ×ˢ (E ×ˢ ({0} : Set (Fin d → ℝ))) ⊆ o := fun q hq ↦ base ⟨hq.1,⟨q.2,hq.2,rfl⟩⟩
  obtain ⟨V,good,_,openGood,hV,ins,valid⟩ := generalized_tube_lemma hS (ec.prod isCompact_singleton) op incl
  obtain ⟨δ,hδ,sub⟩ := (ec.prod isCompact_singleton).exists_thickening_subset_open openGood ins
  let H := cthickening (δ/2) (E ×ˢ ({0} : Set (Fin d → ℝ)))
  have hc : IsCompact H := (ec.prod isCompact_singleton).cthickening
  have sg : H ⊆ good := (cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans sub
  have pos D (hD : D ∈ S) z (hz : z ∈ P '' H) : 0 < (cov D u s t z).det.re := by
    obtain ⟨q,hq,rfl⟩ := hz; exact valid (a := (D,q)) ⟨hV hD,sg hq⟩
  obtain ⟨C,hC,bound⟩ := logLik_bound (p := p) hS (hc.image cp) u s t pos
  refine ⟨δ/2,C,half_pos hδ,hC,fun D hD v y hv hy ↦ ?_⟩
  have hy' : ‖y‖ ≤ δ/2 := (pi_norm_le_iff_of_nonneg (half_pos hδ).le).mpr hy
  have hz : P (v,y) ∈ P '' H := ⟨(v,y),mem_cthickening_of_dist_le _ (v,0) _ _
    ⟨fun i _ ↦ hv i,rfl⟩ (by simpa [Prod.dist_eq] using hy'),rfl⟩
  intro z b Y X F
  refine ⟨logLik_diff _ _ _ _ _ _ _ _ (pos D hD _ hz), bound D hD _ hz b _ _ _ _
    (norm_nonneg _) (norm_nonneg _) (fun i ↦ by simpa using PiLp.norm_apply_le Y i) ?_⟩
  intro i j
  simpa [EuclideanSpace.single, PiLp.norm_single] using
    (PiLp.norm_apply_le (X (EuclideanSpace.single j 1)) i).trans (X.le_opNorm _)

/-- The literal real Gaussian log likelihood in the manuscript. -/
noncomputable def realLogLik {n p d : ℕ} (D : Distances n) (u s t : Fin d)
    (b : Fin p → Fin d) (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (x : Fin d → ℝ) : ℝ :=
  let K := Identification.covariance D (x s) (Real.exp (x u)) (Real.exp (x t))
  let v := fun i ↦ Y i - ∑ j, X i j*x (b j)
  Neg.neg ((∑ i, ∑ j, v i*K⁻¹ i j*v j) + Real.log K.det + (n:ℝ)*Real.log (2*Real.pi))/2

theorem logLik_real {n p d : ℕ} (D : Distances n) (u s t : Fin d)
    (b : Fin p → Fin d) (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (x : Fin d → ℝ)
    (latent : Matrix.PosSemidef (n := Fin n) (fun i j ↦ Matern.corr (D i j*Real.exp (-x s)))) :
    logLik D u s t b (fun i ↦ (Y i : ℂ)) (fun i j ↦ (X i j : ℂ)) (fun j ↦ (x j : ℂ)) =
      (realLogLik D u s t b Y X x : ℂ) := by
  let K := Identification.covariance D (x s) (Real.exp (x u)) (Real.exp (x t))
  let f := Complex.ofRealHom
  have eqn : cov D u s t (fun j ↦ (x j : ℂ)) = f.mapMatrix K := by
    ext i j
    by_cases h : i=j <;> simp [cov, K, f, Identification.covariance, h, Matern.complexCorr_extends,
      Complex.ofReal_exp, RingHom.mapMatrix_apply]
  have hd : 0 < K.det := by
    have pos := real_det_pos D u s t x latent
    rwa [eqn,← RingHom.map_det] at pos
  have inv (i j : Fin n) : (f.mapMatrix K)⁻¹ i j = (K⁻¹ i j : ℂ) := by
    rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate]
    simp [f, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,RingHom.mapMatrix_apply]
  simp only [logLik, realLogLik, eqn, inv, ← RingHom.map_det]
  change _ = ((-((_ + Real.log K.det) + _)/2 : ℝ) : ℂ)
  push_cast [Complex.ofReal_log hd.le]
  rfl

/-- A stipulated finite-dimensional latent process with the stated covariance supplies
the semidefiniteness used by the complex extension, including repeated sites. -/
theorem correlation_psd {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] (U : Fin n → Ω → ℝ)
    (hU : ∀ i, MeasureTheory.MemLp (U i) 2 P) (K : Distances n) (v : ℝ) (hv : 0 < v)
    (law : ∀ i j, ProbabilityTheory.covariance (U i) (U j) P = v*K i j) : K.PosSemidef := by
  let μ := P.map (fun ω ↦ WithLp.toLp 2 (U · ω))
  let B := (ProbabilityTheory.covarianceBilin μ).toBilinForm
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have ps : (LinearMap.toMatrix₂ e e B).PosSemidef :=
    (LinearMap.isPosSemidef_iff_posSemidef_toMatrix e).mp {
      eq := fun x y ↦ by
        change (ProbabilityTheory.covarianceBilin μ x y) = ProbabilityTheory.covarianceBilin μ y x
        exact ProbabilityTheory.covarianceBilin_comm x y
      nonneg := fun x ↦ ProbabilityTheory.covarianceBilin_self_nonneg x }
  have eqn : LinearMap.toMatrix₂ e e B = v • K := by
    ext i j; rw [LinearMap.toMatrix₂_apply]
    exact (ProbabilityTheory.covarianceBilin_apply_basisFun hU i j).trans (law i j)
  rw [eqn] at ps
  simpa [smul_smul,hv.ne'] using ps.smul (inv_nonneg.mpr hv.le)

end Camel.MaternAnalytic
