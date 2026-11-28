module

public import CamelVerify.ClusterConcentration
public import CamelVerify.Projection
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The actual shared-group pair law and the spectral risk comparison for clustered ERM. -/

@[expose] public section

open MeasureTheory Matrix Real WithLp
open scoped BigOperators

namespace Camel.ClusterExperiment

open ClusterConcentration

variable {D A : Type*} [MeasurableSpace D] [MeasurableSpace A] {K : ℕ}

abbrev Coeff (K : ℕ) := EuclideanSpace ℝ (Fin K)

theorem rayleigh {M : Matrix (Fin K) (Fin K) ℝ} (hM : M.IsHermitian) {l u : ℝ}
    (eig : ∀ k, l ≤ hM.eigenvalues k ∧ hM.eigenvalues k ≤ u) (x : Coeff K) :
    l * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) ∧ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) ≤ u * ‖x‖ ^ 2 := by
  let e := hM.eigenvectorBasis
  let a (i : Fin K) := inner ℝ (e i) x
  have act (i : Fin K) : M.toEuclideanLin (e i) = hM.eigenvalues i • e i := by
    apply WithLp.ofLp_injective 2
    exact hM.mulVec_eigenvectorBasis i
  have diag (i : Fin K) : inner ℝ (e i) (M.toEuclideanLin x) = hM.eigenvalues i * a i := by
    rw [← isSymmetric_toEuclideanLin_iff.mpr hM (e i) x, act, real_inner_smul_left]
  have sumSq : ∑ i, (a i)^2 = ‖x‖^2 := by
    simpa [a, Real.norm_eq_abs, sq_abs] using e.sum_sq_norm_inner_right x
  have quad : x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = ∑ i, hM.eigenvalues i * (a i)^2 := by
    calc _ = inner ℝ x (M.toEuclideanLin x) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
            rfl
         _ = _ := by
            rw [← e.sum_inner_mul_inner x (M.toEuclideanLin x)]
            apply Finset.sum_congr rfl
            intro i _
            rw [diag, ← real_inner_comm x (e i)]
            dsimp [a]
            ring
  rw [quad, ← sumSq, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (eig i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (eig i).2 (sq_nonneg _)⟩

/-- Each summand has the one-group, one-pair marginal although all Q pairs share that group. -/
theorem cluster_mean (P : Measure D) (μ : Measure A) [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {Q : ℕ} (hQ : 0 < Q) (g : D × A → ℝ) (hg : Integrable g (P.prod μ)) :
    (∫ w : D × (Fin Q → A), avg (fun i ↦ g (w.1, w.2 i))
      ∂P.prod (Measure.pi fun _ ↦ μ)) = ∫ w, g w ∂P.prod μ := by
  let ν := P.prod (Measure.pi fun _ : Fin Q ↦ μ)
  let proj (i : Fin Q) (w : D × (Fin Q → A)) := (w.1, w.2 i)
  have mp (i : Fin Q) : MeasurePreserving (proj i) ν (P.prod μ) :=
    (MeasurePreserving.id P).prod (measurePreserving_eval (fun _ : Fin Q ↦ μ) i)
  have hi (i : Fin Q) : Integrable (fun w ↦ g (proj i w)) ν :=
    (mp i).integrable_comp_of_integrable hg
  have coord (i : Fin Q) : ∫ w, g (proj i w) ∂ν = ∫ w, g w ∂P.prod μ := by
    have h := integral_map (mp i).measurable.aemeasurable
      ((mp i).map_eq.symm ▸ hg.aestronglyMeasurable)
    simpa only [(mp i).map_eq] using h.symm
  change (∫ w, (∑ i, g (proj i w))/Q ∂ν) = _
  rw [integral_div, integral_finsetSum _ fun i _ ↦ hi i]
  simp [coord, (by exact_mod_cast hQ.ne' : (Q : ℝ) ≠ 0), field]

/-- Coordinate representation of the actual pairwise population oracle in Euclidean norm. -/
noncomputable def oracle (μ : Measure A) (X : Fin K → A → ℝ) (y : D × A → ℝ) (d : D) : Coeff K :=
  toLp 2 ((Projection.gram μ X)⁻¹ *ᵥ Projection.moment μ X (fun a ↦ y (d, a)))

noncomputable def pred (X : Fin K → A → ℝ) (f : D → Coeff K) (w : D × A) :=
  Projection.prediction X (f w.1).ofLp w.2

private theorem pred_measurable {X : Fin K → A → ℝ} (hX : ∀ i, Measurable (X i))
    {f : D → Coeff K} (hf : Measurable f) : Measurable (pred X f) := by
  unfold pred Projection.prediction
  fun_prop

theorem gram_hermitian (μ : Measure A) (X : Fin K → A → ℝ) :
    (Projection.gram μ X).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [Projection.gram, mul_comm]

private theorem oracle_measurable (μ : Measure A) [IsProbabilityMeasure μ]
    {X : Fin K → A → ℝ} (hX : ∀ i, Measurable (X i)) {y : D × A → ℝ} (hy : Measurable y) :
    Measurable (oracle μ X y) := by
  unfold oracle Projection.moment
  have m (i : Fin K) : Measurable (fun d ↦ ∫ a, X i a * y (d, a) ∂μ) :=
    (((hX i).comp measurable_snd).mul hy).stronglyMeasurable.integral_prod_right'.measurable
  unfold mulVec dotProduct
  fun_prop

private theorem direction_sq (μ : Measure A) (X : Fin K → A → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (c : Fin K → ℝ) :
    (∫ a, (Projection.prediction X c a)^2 ∂μ) = c ⬝ᵥ (Projection.gram μ X *ᵥ c) := by
  simpa [Projection.risk, Projection.moment, dotProduct] using
    Projection.risk_expansion (V := fun _ ↦ (0 : ℝ)) hX (MemLp.zero) c

omit [MeasurableSpace D] [MeasurableSpace A] in
private theorem prediction_inner (X : Fin K → A → ℝ) (f : D → Coeff K) (d : D) (a : A) :
    pred X f (d, a) = inner ℝ (toLp 2 (fun i ↦ X i a) : Coeff K) (f d) := by
  simp [pred, Projection.prediction, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]


/-- Lift a one-pair quantity to any evaluation pair of the same group. -/
def lift {Q : ℕ} (g : D × A → ℝ) (z : D × (Fin Q → A)) (i : Fin Q) := g (z.1, z.2 i)

private theorem population (P : Measure D) (μ : Measure A) [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {Q : ℕ} (hQ : 0 < Q) (X : Fin K → A → ℝ)
    (mX : ∀ i, Measurable (X i)) (hX : ∀ i, MemLp (X i) 2 μ)
    (y : D × A → ℝ) (my : Measurable y) (f : D → Coeff K) (mf : Measurable f)
    {H M : ℝ} (bound : ∀ w, |pred X f w| ≤ H ∧ |pred X (oracle μ X y) w| ≤ H ∧ |y w| ≤ H)
    (co : ∀ d, ‖f d‖ ≤ M ∧ ‖oracle μ X y d‖ ≤ M) {l u : ℝ} (hl : 0 < l)
    (eig : ∀ i, l ≤ (gram_hermitian μ X).eigenvalues i ∧ (gram_hermitian μ X).eigenvalues i ≤ u) :
    let ν := P.prod (Measure.pi fun _ : Fin Q ↦ μ)
    let p := lift (Q := Q) (pred X f)
    let o := lift (Q := Q) (pred X (oracle μ X y))
    let v := lift (Q := Q) y
    let risk := ∫ d, ‖f d - oracle μ X y d‖ ^ 2 ∂P
    (∫ w, excess p o v w ∂ν) = (∫ w, differenceSq p o w ∂ν) ∧
    l * risk ≤ (∫ w, excess p o v w ∂ν) ∧ (∫ w, excess p o v w ∂ν) ≤ u * risk := by
  let a := oracle μ X y
  let g := pred X f
  let o := pred X a
  let W (w : D × A) := (g w - y w)^2 - (o w - y w)^2
  let S (w : D × A) := (g w - o w)^2
  let c (d : D) := f d - a d
  let q (d : D) := (c d).ofLp ⬝ᵥ (Projection.gram μ X *ᵥ (c d).ofLp)
  have ma := oracle_measurable μ mX my
  have mg := pred_measurable mX mf
  have mo := pred_measurable mX ma
  have gi : MemLp g 2 (P.prod μ) :=
    MemLp.of_bound mg.aestronglyMeasurable H (ae_of_all _ fun w ↦ (bound w).1)
  have oi : MemLp o 2 (P.prod μ) :=
    MemLp.of_bound mo.aestronglyMeasurable H (ae_of_all _ fun w ↦ (bound w).2.1)
  have yi : MemLp y 2 (P.prod μ) :=
    MemLp.of_bound my.aestronglyMeasurable H (ae_of_all _ fun w ↦ (bound w).2.2)
  have wi : Integrable W (P.prod μ) := (gi.sub yi).integrable_sq.sub (oi.sub yi).integrable_sq
  have si : Integrable S (P.prod μ) := (gi.sub oi).integrable_sq
  have wd (d : D) : ∫ w, W (d,w) ∂μ = q d := by
    have hi (v : D × A → ℝ) (mv : Measurable v) (bv : ∀ w, |v w| ≤ H) :
        MemLp (fun w ↦ v (d,w)) 2 μ := MemLp.of_bound
      (mv.comp measurable_prodMk_left).aestronglyMeasurable H (ae_of_all _ fun w ↦ bv _)
    have py := hi y my (fun w ↦ (bound w).2.2)
    have pg := hi g mg (fun w ↦ (bound w).1)
    have po := hi o mo (fun w ↦ (bound w).2.1)
    change (∫ w, (g (d,w) - y (d,w))^2 - (o (d,w) - y (d,w))^2 ∂μ) = _
    have hi₁ : Integrable (fun w ↦ (g (d,w) - y (d,w))^2) μ := (pg.sub py).integrable_sq
    have hi₂ : Integrable (fun w ↦ (o (d,w) - y (d,w))^2) μ := (po.sub py).integrable_sq
    rw [integral_sub hi₁ hi₂]
    have pd := (gram_hermitian μ X).posDef_iff_eigenvalues_pos.mpr (fun i ↦ hl.trans_le (eig i).1)
    have identity := Projection.group_projection (X := X) (V := fun w ↦ y (d, w)) hX py
      (isUnit_iff_ne_zero.mpr pd.det_pos.ne') (f d).ofLp
    simpa only [Projection.risk, pred, g, o, q, c, a, oracle, ofLp_sub, ofLp_toLp] using identity
  have sd (d : D) : ∫ w, S (d,w) ∂μ = q d := by
    have form (w : A) : S (d,w) = (Projection.prediction X (c d).ofLp w)^2 := by
      simp [S, g, o, c, pred, Projection.prediction, sub_mul, Finset.sum_sub_distrib]
    simp_rw [form]
    exact direction_sq μ X hX _
  let ν := P.prod (Measure.pi fun _ : Fin Q ↦ μ)
  have wg : ∫ z, excess (lift g) (lift o) (lift y) z ∂ν = ∫ d, q d ∂P := by
    change (∫ z, avg (fun i ↦ W (z.1,z.2 i)) ∂ν) = _
    rw [cluster_mean P μ hQ W wi, integral_prod _ wi]
    simp_rw [wd]
  have sg : ∫ z, differenceSq (lift g) (lift o) z ∂ν = ∫ d, q d ∂P := by
    change (∫ z, avg (fun i ↦ S (z.1,z.2 i)) ∂ν) = _
    rw [cluster_mean P μ hQ S si, integral_prod _ si]
    simp_rw [sd]
  have qi : Integrable q P := by
    simpa only [wd] using wi.integral_prod_left
  have fi : MemLp f 2 P := MemLp.of_bound mf.aestronglyMeasurable M (ae_of_all _ fun d ↦ (co d).1)
  have ai : MemLp a 2 P := MemLp.of_bound ma.aestronglyMeasurable M (ae_of_all _ fun d ↦ (co d).2)
  have ri : Integrable (fun d ↦ ‖c d‖^2) P := (fi.sub ai).norm.integrable_sq
  have lo := integral_mono (ri.const_mul l) qi (fun d ↦ (rayleigh (gram_hermitian μ X) eig (c d)).1)
  have up := integral_mono qi (ri.const_mul u) (fun d ↦ (rayleigh (gram_hermitian μ X) eig (c d)).2)
  rw [integral_const_mul] at lo up
  exact ⟨wg.trans sg.symm, lo.trans_eq wg.symm, wg.trans_le up⟩

/-- The original finite-net clustered oracle inequality on the shared-group, iid-pair
experiment. Every finite internal coefficient sup-norm net works, including a smallest
one. The fitting rule minimizes the actual empirical squared loss. -/
theorem pairwise_clustered_oracle {F I : Type*} [Nonempty F] [Fintype I] [Nonempty I]
    (P : Measure D) (μ : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {B Q : ℕ} (hB : 0 < B) (hQ : 0 < Q) (X : Fin K → A → ℝ) (mX : ∀ i, Measurable (X i))
    (y : D × A → ℝ) (my : Measurable y) (f : F → D → Coeff K) (mf : ∀ g, Measurable (f g))
    {H M V : ℝ} (hH : 0 ≤ H) (hV : 0 ≤ V) (hMV : V * M ≤ H)
    (bx : ∀ w, ‖(toLp 2 (fun i ↦ X i w) : Coeff K)‖ ≤ V) (by' : ∀ w, |y w| ≤ H)
    (bf : ∀ g d, ‖f g d‖ ≤ M) (ba : ∀ d, ‖oracle μ X y d‖ ≤ M)
    {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (eig : ∀ i, l ≤ (gram_hermitian μ X).eigenvalues i ∧ (gram_hermitian μ X).eigenvalues i ≤ u)
    (center : I → F) (cover : ∀ g, ∃ k, ∀ d, ‖f g d - f (center k) d‖ ≤ H / (B * V))
    (fit : (Fin B → D × (Fin Q → A)) → F) (erm : ∀ s g,
      empiricalLoss (lift (pred X (f (fit s)))) (lift y) s ≤
        empiricalLoss (lift (pred X (f g))) (lift y) s)
    {δ : ℝ} (hδ : 0 < δ) :
    let ν := P.prod (Measure.pi fun _ : Fin Q ↦ μ)
    let R := fun g ↦ ∫ d, ‖f g d - oracle μ X y d‖ ^ 2 ∂P
    (Measure.pi fun _ : Fin B ↦ ν).real {s | 3 * (u / l) * (⨅ g, R g) +
      (128*H^2/(l*B)) * log (2*Fintype.card I/δ) + 48*H^2/(l*B) < R (fit s)} ≤ δ := by
  let a := oracle μ X y
  let ν := P.prod (Measure.pi fun _ : Fin Q ↦ μ)
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hX (i : Fin K) : MemLp (X i) 2 μ := by
    apply MemLp.of_bound (mX i).aestronglyMeasurable V (ae_of_all _ fun w ↦ ?_)
    exact (PiLp.norm_apply_le (toLp 2 (fun j ↦ X j w) : Coeff K) i).trans (bx w)
  have bound (h : D → Coeff K) (bh : ∀ d, ‖h d‖ ≤ M) (w : D × A) : |pred X h w| ≤ H := by
    rcases w with ⟨d,z⟩
    rw [prediction_inner, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul (bx z) (bh d) (norm_nonneg _) hV).trans hMV)
  have ma := oracle_measurable μ mX my
  have ml (g : D × A → ℝ) (mg : Measurable g) (i : Fin Q) : Measurable (fun z ↦ lift g z i) :=
    mg.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have pop (g : F) := population P μ hQ X mX hX y my (f g) (mf g)
    (fun w ↦ ⟨bound (f g) (bf g) w, bound a ba w, by' w⟩) (fun d ↦ ⟨bf g d, ba d⟩) hl eig
  apply clustered_oracle ν hB hQ (fun g ↦ lift (pred X (f g))) (lift (pred X a)) (lift y)
    (fun g ↦ ∫ d, ‖f g d - a d‖^2 ∂P) (fun g ↦ ml _ (pred_measurable mX (mf g)))
    (ml _ (pred_measurable mX ma)) (ml _ my) hH
    (fun g z i ↦ ⟨bound _ (bf g) _, bound a ba _, by' _⟩) (fun g ↦ (pop g).1)
    hl hlu (fun g ↦ (pop g).2) center _ fit erm hδ
  intro g
  obtain ⟨k, hk⟩ := cover g
  refine ⟨k, ?_⟩
  intro z i
  unfold lift
  rw [prediction_inner, prediction_inner, ← inner_sub_right, ← Real.norm_eq_abs]
  have hn := norm_inner_le_norm (𝕜 := ℝ) (toLp 2 (fun j ↦ X j (z.2 i)) : Coeff K)
    (f g z.1 - f (center k) z.1)
  apply hn.trans ((mul_le_mul (bx _) (hk z.1) (norm_nonneg _) hV).trans ?_)
  rcases hV.eq_or_lt with h|h
  · rw [← h, zero_mul]
    positivity
  · field_simp
    exact le_rfl


/-- Internal sup-norm covers can be described coordinate by coordinate on the data domain. -/
def HasInternalNet {F : Type*} (f : F → D → Coeff K) (r : ℝ) (n : ℕ) : Prop :=
  ∃ center : Fin n → F, ∀ g, ∃ k, ∀ d, ‖f g d - f (center k) d‖ ≤ r

omit [MeasurableSpace D] in
theorem uniform_distance_le [Nonempty D] (f g : D → Coeff K) (M r : ℝ)
    (bf : ∀ d, ‖f d‖ ≤ M) (bg : ∀ d, ‖g d‖ ≤ M) :
    (⨆ d, ‖f d - g d‖) ≤ r ↔ ∀ d, ‖f d - g d‖ ≤ r := by
  have hb : BddAbove (Set.range fun d ↦ ‖f d - g d‖) :=
    ⟨M + M, by rintro _ ⟨d, rfl⟩; exact (norm_sub_le _ _).trans (add_le_add (bf d) (bg d))⟩
  exact ciSup_le_iff hb

/-- Evaluate the real bound at the least internal cover size. An infinite covering number
gives the extended threshold +∞, as in the paper. -/
noncomputable def atCover {F : Type*} (f : F → D → Coeff K) (r : ℝ)
    (bound : ℕ → ℝ) : WithTop ℝ := by
  classical
  exact if h : ∃ n, HasInternalNet f r n then ↑(bound (Nat.find h)) else ⊤

/-- The paper's inequality with its internal covering number and all three constants. -/
theorem covering_number_oracle {F : Type*} [Nonempty F]
    (P : Measure D) (μ : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {B Q : ℕ} (hB : 0 < B) (hQ : 0 < Q) (X : Fin K → A → ℝ) (mX : ∀ i, Measurable (X i))
    (y : D × A → ℝ) (my : Measurable y) (f : F → D → Coeff K) (mf : ∀ g, Measurable (f g))
    {H M V : ℝ} (hH : 0 ≤ H) (hV : 0 ≤ V) (hMV : V * M ≤ H)
    (bx : ∀ w, ‖(toLp 2 (fun i ↦ X i w) : Coeff K)‖ ≤ V) (by' : ∀ w, |y w| ≤ H)
    (bf : ∀ g d, ‖f g d‖ ≤ M) (ba : ∀ d, ‖oracle μ X y d‖ ≤ M)
    {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (eig : ∀ i, l ≤ (gram_hermitian μ X).eigenvalues i ∧ (gram_hermitian μ X).eigenvalues i ≤ u)
    (fit : (Fin B → D × (Fin Q → A)) → F) (erm : ∀ s g,
      empiricalLoss (lift (pred X (f (fit s)))) (lift y) s ≤
        empiricalLoss (lift (pred X (f g))) (lift y) s)
    {δ : ℝ} (hδ : 0 < δ) :
    let ν := P.prod (Measure.pi fun _ : Fin Q ↦ μ)
    let R := fun g ↦ ∫ d, ‖f g d - oracle μ X y d‖ ^ 2 ∂P
    (Measure.pi fun _ : Fin B ↦ ν).real {s |
      atCover f (H / (B * V)) (fun N ↦ 3 * (u / l) * (⨅ g, R g) +
        (128 * H^2 / (l * B)) * log (2 * (N : ℝ) / δ) + 48 * H^2 / (l * B)) <
        ↑(R (fit s))} ≤ δ := by
  classical
  dsimp only
  by_cases h : ∃ n, HasInternalNet f (H / (B * V)) n
  · obtain ⟨center, cover⟩ := Nat.find_spec h
    obtain ⟨i, _⟩ := cover (Classical.arbitrary F)
    let _ : Nonempty (Fin (Nat.find h)) := ⟨i⟩
    simpa only [atCover, dite_eq_left h, WithTop.coe_lt_coe, Fintype.card_fin] using
      pairwise_clustered_oracle P μ hB hQ X mX y my f mf hH hV hMV bx by' bf ba
        hl hlu eig center cover fit erm hδ
  · simp [atCover, h, hδ.le]

end Camel.ClusterExperiment
