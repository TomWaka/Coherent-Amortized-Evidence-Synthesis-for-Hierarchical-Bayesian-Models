module

public import CamelVerify.CoefficientLikelihood
public import CamelVerify.CoefficientProjection

/-! Regularity of the physical pair coefficients in the padded Euclidean token array. -/

@[expose] public section

open MeasureTheory Set Real
namespace Camel.CoefficientMap
open CoefficientLikelihood CoefficientProjection MaternAnalytic MaternScoreTail

variable {N p q : ℕ}

def rows (s : Finset (Fin N)) : Fin s.card ↪ Fin N := (s.orderEmbOfFin rfl).toEmbedding

def Masked (s : Finset (Fin N)) (z : Tokens N p q) : Prop :=
  ∀ i, z (i, maskCol) = if i ∈ s then 1 else 0

noncomputable def coeff (s : Finset (Fin N)) (a b : Fin q → ℝ) (B T : ℝ)
    (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i) (m : ℕ) (z : Tokens N p q) :=
  pairCoefficients lo hi width m (likelihood (rows s) a b B T z)

/-- Encode the observed rows of a physical group and fill every inactive slot with zeros. -/
noncomputable def encode (s : Finset (Fin N)) (a b : Fin q → ℝ) (B T : ℝ)
    (l : Fin s.card → Parameter q) (Y : Parameter s.card) (X : Parameter p →L[ℝ] Parameter s.card) :
    Tokens N p q := WithLp.toLp 2 fun (i,c) ↦
  if h : i ∈ s then
    let k := (s.orderIsoOfFin rfl).symm ⟨i,h⟩
    match c with
    | .inl _ => 1
    | .inr (.inl _) => (Y k + T) / (2*T)
    | .inr (.inr (.inl j)) => (X (EuclideanSpace.single j 1) k + B) / (2*B)
    | .inr (.inr (.inr j)) => (l k j - a j) / (b j - a j)
  else 0

private theorem encode_active (s : Finset (Fin N)) (a b : Fin q → ℝ) (B T : ℝ)
    (l : Fin s.card → Parameter q) (Y : Parameter s.card) (X : Parameter p →L[ℝ] Parameter s.card)
    (k : Fin s.card) (c : Col p q) :
    encode s a b B T l Y X (rows s k,c) =
      match c with
      | .inl _ => 1
      | .inr (.inl _) => (Y k + T) / (2*T)
      | .inr (.inr (.inl j)) => (X (EuclideanSpace.single j 1) k + B) / (2*B)
      | .inr (.inr (.inr j)) => (l k j - a j) / (b j - a j) := by
  have h := s.orderEmbOfFin_mem rfl k
  simp only [encode, WithLp.ofLp_toLp, rows, RelEmbedding.coe_toEmbedding, dite_eq_left h]
  change (match c with
    | .inl _ => _
    | .inr (.inl _) => _
    | .inr (.inr (.inl j)) => _
    | .inr (.inr (.inr j)) => _) = _
  split <;> simp_all [← Finset.coe_orderIsoOfFin_apply]

/-- Normalizing a group preserves its physical pair oracle and satisfies the token hypotheses
under the manuscript's response, operator-norm and location bounds. -/
theorem physical_encoding (s : Finset (Fin N)) (a b : Fin q → ℝ) (hw : ∀ j, a j < b j)
    (B T : ℝ) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (l : Fin s.card → Parameter q) (Y : Parameter s.card) (X : Parameter p →L[ℝ] Parameter s.card)
    {S : Set (Parameter q)} (ls : ∀ i, l i ∈ S) (rect : ∀ x ∈ S, ∀ j, x j ∈ Icc (a j) (b j))
    (hY : ∀ i, |Y i| ≤ T) (hX : ‖X‖ ≤ B)
    (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i) (m : ℕ) :
    let z := encode s a b B T l Y X
    Masked s z ∧ Good (rows s) a b S z ∧
      coeff s a b B T lo hi width m z = pairCoefficients lo hi width m (groupLogLik l Y X) := by
  let z := encode s a b B T l Y X
  have posB : 0 < B := by linarith
  have posT : 0 < T := by linarith
  have loc (i) : site a b z (rows s i) = l i := by
    apply WithLp.ofLp_injective 2
    funext j
    change a j + (b j-a j) * z (rows s i,sCol j) = _
    rw [show z (rows s i,sCol j) = _ from encode_active s a b B T l Y X i (sCol j)]
    change a j + (b j-a j) * ((l i j-a j)/(b j-a j)) = l i j
    field_simp [sub_ne_zero.mpr (hw j).ne'] <;> ring
  have coord (i j) : |X (EuclideanSpace.single j 1) i| ≤ B := by
    calc _ ≤ ‖X (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ _
         _ ≤ ‖X‖ * ‖EuclideanSpace.single j (1:ℝ)‖ := X.le_opNorm _
         _ ≤ B := by simpa using hX
  have unit {x R : ℝ} (hR : 0 < R) (hx : |x| ≤ R) : (x+R)/(2*R) ∈ Icc 0 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  refine ⟨fun i ↦ ?_, ⟨?_, fun i ↦ (loc i) ▸ ls i⟩, ?_⟩
  · by_cases h : i ∈ s <;> simp [encode,maskCol,h]
  · rintro ⟨i,c⟩
    by_cases h : i ∈ s
    · let k := (s.orderIsoOfFin rfl).symm ⟨i,h⟩
      have eqn : rows s k = i := congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨i,h⟩)
      rw [← eqn,encode_active]
      rcases c with _ | (_ | (j | j))
      · exact ⟨zero_le_one,le_rfl⟩
      · exact unit posT (hY k)
      · exact unit posB (coord k j)
      · have hr := rect (l k) (ls k) j
        exact ⟨div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr (hw j).le),
          (div_le_one (sub_pos.mpr (hw j))).mpr (by linarith [hr.2])⟩
    · simp [encode,h]
  · have ys : response (rows s) z T = fun i ↦ Y i := by
      funext i; unfold response; rw [show z (rows s i,yCol) = _ from encode_active s a b B T l Y X i yCol]
      change T * (2*((Y i+T)/(2*T))-1) = Y i
      field_simp <;> ring
    have xs : design (rows s) z B = fun i j ↦ X (EuclideanSpace.single j 1) i := by
      funext i j; unfold design; rw [show z (rows s i,xCol j) = _ from encode_active s a b B T l Y X i (xCol j)]
      change B * (2*((X (EuclideanSpace.single j 1) i+B)/(2*B))-1) = X (EuclideanSpace.single j 1) i
      field_simp <;> ring
    have ds : distances (rows s) a b z = fun i j ↦ sqrt 3 * dist (l i) (l j) := by
      funext i j; simp [distances,loc]
    change pairCoefficients lo hi width m (likelihood (rows s) a b B T z) = _
    simp only [likelihood,groupLogLik,ds,ys,xs]

private theorem reindex_likelihood {n n' : ℕ} (e : Fin n ↪ Fin N) (e' : Fin n' ↪ Fin N)
    (τ : Fin n' ≃ Fin n) (z z' : Tokens N p q)
    (align : ∀ i c, z' (e' i,c) = z (e (τ i),c)) (a b : Fin q → ℝ) (B T : ℝ) :
    likelihood e' a b B T z' = likelihood e a b B T z := by
  have eqn : n' = n := by simpa using Fintype.card_congr τ
  subst n'
  have loc (i) : site a b z' (e' i) = site a b z (e (τ i)) := by
    apply WithLp.ofLp_injective 2
    funext j
    simp [site,align]
  have ds : distances e' a b z' = fun i j ↦ distances e a b z (τ i) (τ j) := by
    funext i j; simp [distances,loc]
  have ys : response e' z' T = fun i ↦ response e z T (τ i) := by funext i; simp [response,align]
  have xs : design e' z' B = fun i ↦ design e z B (τ i) := by funext i j; simp [design,align]
  unfold likelihood
  rw [ds,ys,xs]
  exact likelihood_perm τ .. 

/-- Simultaneously permuting all padded slots preserves the coefficient vector. -/
theorem coeff_permutation (σ : Equiv.Perm (Fin N)) (s : Finset (Fin N))
    (a b : Fin q → ℝ) (B T : ℝ) (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i)
    (m : ℕ) (z z' : Tokens N p q) (h : ∀ i c, z' (σ i,c) = z (i,c)) :
    coeff (s.map σ.toEmbedding) a b B T lo hi width m z' = coeff s a b B T lo hi width m z := by
  let s' := s.map σ.toEmbedding
  let f : s ≃ s' := σ.subtypeEquiv (fun i ↦ by simp [s'])
  let τ := ((s'.orderIsoOfFin rfl).toEquiv.trans f.symm).trans (s.orderIsoOfFin rfl).toEquiv.symm
  have row (i) : σ (rows s (τ i)) = rows s' i := by
    let j := s'.orderIsoOfFin rfl i
    change σ ((s.orderIsoOfFin rfl) ((s.orderIsoOfFin rfl).symm (f.symm j))) = j.val
    rw [OrderIso.apply_symm_apply]
    exact congrArg Subtype.val (f.apply_symm_apply j)
  unfold coeff
  rw [reindex_likelihood (rows s) (rows s') τ z z' (fun i c ↦ (row i) ▸ h _ c) a b B T]

private theorem separated {s s' : Finset (Fin N)} {z z' : Tokens N p q}
    (ne : s ≠ s') (hz : Masked s z) (hz' : Masked s' z') : 1 ≤ dist z z' := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ s') := by
    by_contra! h
    exact ne (Finset.ext h)
  have h := PiLp.norm_apply_le (z-z') (i, maskCol)
  rw [dist_eq_norm]
  by_cases hs : i ∈ s
  · have hn : i ∉ s' := fun h' ↦ hi (iff_of_true hs h')
    simpa [PiLp.sub_apply,hz i,hz' i,hs,hn] using h
  · have hn : i ∈ s' := by by_contra h'; exact hi (iff_of_false hs h')
    simpa [PiLp.sub_apply,hz i,hz' i,hs,hn] using h

/-- The finite-dimensional covariance laws of the manuscript's latent Gaussian process. -/
def GPModel (N : ℕ) (S : Set (Parameter q)) (lo hi : Fin (p+3) → ℝ) : Prop :=
  ∀ n ≤ N, ∀ l : Fin n → Parameter q, (∀ i, l i ∈ S) →
      ∀ θ ∈ box lo hi, ∃ P : Measure (Fin n → ℝ), IsProbabilityMeasure P ∧
        (∀ i : Fin n, ProbabilityTheory.HasGaussianLaw (fun y : Fin n → ℝ ↦ y i) P) ∧
        ∀ i j : Fin n, ProbabilityTheory.covariance (fun y ↦ y i) (fun y ↦ y j) P =
          exp (θ ⟨p,by omega⟩) * Matern.corr (sqrt 3 * dist (l i) (l j) * exp (-θ ⟨p+1,by omega⟩))

/-- The two bounds of the coefficient-map lemma with one constant for all masks, degrees,
and response truncation levels. The covariance-law hypothesis is the manuscript GP model. -/
theorem coefficient_map (a b : Fin q → ℝ) (B : ℝ) {S : Set (Parameter q)} (hc : IsCompact S)
    (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i)
    (model : GPModel N S lo hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ T ≥ 1, ∀ s : Finset (Fin N), ∀ z : Tokens N p q,
      Masked s z → Good (rows s) a b S z →
      ‖coeff s a b B T lo hi width m z‖ ≤ C*(1+T^2) ∧
      ∀ s' z', Masked s' z' → Good (rows s') a b S z' →
        ‖coeff s a b B T lo hi width m z - coeff s' a b B T lo hi width m z'‖ ≤
          C*(1+T^2)*dist z z' := by
  classical
  have nz (s : Finset (Fin N)) (z : Tokens N p q) (hz : Good (rows s) a b S z)
      (θ : Fin (p+3) → ℝ) (hθ : θ ∈ Icc lo hi) :
      (Identification.covariance (distances (rows s) a b z) (θ ⟨p+1,by omega⟩)
        (exp (θ ⟨p,by omega⟩)) (exp (θ ⟨p+2,by omega⟩))).det ≠ 0 := by
    let v := exp (θ ⟨p,by omega⟩)
    let t := exp (θ ⟨p+2,by omega⟩)
    let l := fun i ↦ site a b z (rows s i)
    let D := distances (rows s) a b z
    let R : Distances s.card := fun i j ↦ Matern.corr (D i j * exp (-θ ⟨p+1,by omega⟩))
    obtain ⟨P,hP,marg,law⟩ := model s.card (by simpa using s.card_le_univ) l hz.2
      (WithLp.toLp 2 θ) (fun i ↦ ⟨hθ.1 i,hθ.2 i⟩)
    have latent : R.PosSemidef := correlation_psd P (fun i y ↦ y i)
      (fun i ↦ (marg i).memLp_two) R v (exp_pos _) law
    have eqn : Identification.covariance D (θ ⟨p+1,by omega⟩) v t = v • R + t • 1 := by
      ext i j
      change _ + (if i = j then _ else _) = v * R i j + t * ((1 : Distances s.card) i j)
      by_cases h : i = j <;> simp [Matrix.one_apply,h,R]
    change (Identification.covariance D _ v t).det ≠ 0
    rw [eqn]
    exact (Matrix.PosDef.posSemidef_add (latent.smul (exp_nonneg _))
      (Matrix.PosDef.smul Matrix.PosDef.one (exp_pos _))).det_pos.ne'
  choose K hK bounds using fun s : Finset (Fin N) ↦ likelihood_bounds (rows s) a b B hc lo hi (nz s)
  let A := Finset.univ.sup' Finset.univ_nonempty K
  have leA (s : Finset (Fin N)) : K s ≤ A := Finset.le_sup' K (Finset.mem_univ s)
  have hA : 0 ≤ A := (hK ∅).trans (leA _)
  refine ⟨2*A+1, by linarith, ?_⟩
  intro m T hT
  let F := fun s (z : Tokens N p q) ↦ likelihood (rows s) a b B T z
  have L2 (s z) (hz : Good (rows s) a b S z) : MemLp (F s z) 2 (quadrature lo hi width) :=
    quadrature_memLp lo hi width _ (bounds s T hT z hz).1
  have size (s : Finset (Fin N)) (z : Tokens N p q) (hz : Good (rows s) a b S z) : ‖coeff s a b B T lo hi width m z‖ ≤ A*(1+T^2) := by
    have zero : pairCoefficients lo hi width m 0 = 0 := by ext i; simp [pairCoefficients]
    have le := pair_distance lo hi width m (F s z) 0 (L2 _ _ hz) (MemLp.zero) (A := K s*(1+T^2))
      (mul_nonneg (hK s) (by positivity)) (fun x hx ↦ by
        simpa [F] using (bounds s T hT z hz).2.1 x ⟨fun i ↦ (hx i).1,fun i ↦ (hx i).2⟩)
    rw [zero,sub_zero] at le
    exact le.trans (mul_le_mul_of_nonneg_right (leA s) (by positivity))
  intro s z mask hz
  have leC : A ≤ 2*A+1 := by linarith
  refine ⟨(size _ _ hz).trans (mul_le_mul_of_nonneg_right leC (by positivity)), ?_⟩
  intro s' z' mask' hz'
  by_cases eqn : s = s'
  · subst s'
    apply le_trans (pair_distance lo hi width m (F s z) (F s z') (L2 _ _ hz) (L2 _ _ hz')
      (A := K s*(1+T^2)*dist z z') (mul_nonneg (mul_nonneg (hK s) (by positivity)) dist_nonneg) (fun x hx ↦
        (bounds s T hT z hz).2.2 z' hz' x ⟨fun i ↦ (hx i).1,fun i ↦ (hx i).2⟩))
    gcongr
    exact (leA s).trans leC
  · have gap := separated eqn mask mask'
    calc _ ≤ ‖coeff s a b B T lo hi width m z‖ + ‖coeff s' a b B T lo hi width m z'‖ := norm_sub_le .. 
         _ ≤ A*(1+T^2) + A*(1+T^2) := add_le_add (size _ _ hz) (size _ _ hz')
         _ ≤ (2*A+1)*(1+T^2) := by nlinarith [sq_nonneg T]
         _ ≤ _ := le_mul_of_one_le_right (by positivity) gap

end Camel.CoefficientMap
