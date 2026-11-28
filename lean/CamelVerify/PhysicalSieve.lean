module

public import CamelVerify.ShiftCells
public import CamelVerify.InvariantExtension
public import CamelVerify.RadialProjection

/-! The shifted-grid construction applied to the actual physical GP pair coefficients. -/

@[expose] public section
open Set Real
namespace Camel.PhysicalSieve
open MaternScoreTail CoefficientMap CoefficientLikelihood ShiftCells

abbrev dim (p q : ℕ) := Fintype.card (Col p q)

noncomputable def packed {N p q : ℕ} (z : Fin N → Token (dim p q)) : Tokens N p q :=
  WithLp.toLp 2 (fun (i,c) ↦ (z i (Fintype.equivFin _ c)).val)

noncomputable def array {N p q : ℕ} (z : Tokens N p q) (h : ∀ i, z i ∈ Icc 0 1) :
    Fin N → Token (dim p q) := fun i j ↦ ⟨z (i,(Fintype.equivFin _).symm j), h _⟩

private theorem inverse {N p q : ℕ} (z : Tokens N p q) (h : ∀ i, z i ∈ Icc 0 1) :
    packed (array z h) = z := by
  apply WithLp.ofLp_injective 2
  funext i
  simp [packed, array]

private theorem packed_dist {N p q : ℕ} (x y : Fin N → Token (dim p q)) :
    dist (packed x : Tokens N p q).ofLp (packed y : Tokens N p q).ofLp ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact (dist_le_pi_dist (x i.1) (y i.1) (Fintype.equivFin _ i.2)).trans (dist_le_pi_dist x y i.1)

structure Decoder (K N : ℕ) where
  centers : Fin K → Fin N → Finset ℤ
  label : Fin K → Fin N → ℤ → ℝ
  median : Fin K → ShiftMedian.Expr (Fin N)

noncomputable def Decoder.eval {K n d : ℕ} (a : Decoder K (2*(n*d)+1)) (r : ℕ)
    (L : ℝ) (z : Fin n → Token d) : Parameter K :=
  WithLp.toLp 2 (fun j ↦ L * (a.median j).eval (fun v ↦
    OccupancyReadout.readout (a.centers j v) (a.label j v) (∑ i, tokenCode n r v (z i))))

/-- Coordinatewise clipping extends the token map to every real input. -/
noncomputable def clip {d : ℕ} (x : Fin d → ℝ) : Token d := fun i ↦
  ⟨max 0 (min 1 (x i)), le_max_left .., max_le zero_le_one (min_le_left ..)⟩

private theorem clip_token {d : ℕ} (z : Token d) : clip (fun j ↦ (z j).val) = z := by
  funext j; apply Subtype.ext
  simp [clip,min_eq_right (z j).2.2,max_eq_right (z j).2.1]

/-- The latent feature index is the product of the output coordinate and the shift.
Every padded row uses the same token map, and permutation of the rows preserves the result. -/
theorem deep_sets_form {K n d : ℕ} (dec : Decoder K (2*(n*d)+1)) (r : ℕ) (L : ℝ) :
    let N := 2*(n*d)+1
    ∃ (Φ : (Fin d → ℝ) → (Fin K × Fin N → ℝ)) (ρ : (Fin K × Fin N → ℝ) → Parameter K),
      (∀ z, dec.eval r L z = ρ (∑ i, Φ (fun j ↦ (z i j).val))) ∧
      ∀ (σ : Equiv.Perm (Fin n)) z, dec.eval r L (z ∘ σ) = dec.eval r L z := by
  let N := 2*(n*d)+1
  let φ := fun (x : Fin d → ℝ) (j : Fin K × Fin N) ↦ tokenCode n r j.2 (clip x)
  let ρ := fun (t : Fin K × Fin N → ℝ) ↦ WithLp.toLp 2 (fun j ↦ L * (dec.median j).eval
    (fun v ↦ OccupancyReadout.readout (dec.centers j v) (dec.label j v) (t (j,v))))
  have form (z : Fin n → Token d) : dec.eval r L z = ρ (∑ i, φ (fun j ↦ (z i j).val)) := by
    simp [Decoder.eval,ρ,φ,Finset.sum_apply,clip_token]
  refine ⟨φ,ρ,form,?_⟩
  intro σ z
  rw [form,form]
  exact congrArg ρ (Equiv.sum_comp σ (fun i ↦ φ (fun j ↦ (z i j).val)))

/-- Uniform approximation by the explicit shared token encoder and finite ReLU readout,
with final radial projection. The constant is independent of degree, threshold and accuracy.
The quantitative sharp network-size and weight-complexity statements are separate. -/
theorem physical_approximation_bounded {n p q : ℕ} (a b : Fin q → ℝ) (B : ℝ)
    {S : Set (Parameter q)} (hc : IsCompact S) (lo hi : Fin (p+3) → ℝ)
    (width : ∀ i, lo i < hi i) (model : GPModel n S lo hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ T ≥ 1, ∀ ε > 0,
      let K := Fintype.card (Dictionary.Index (p+3) m)
      let G := C * (1 + T^2)
      let L := G * max 1 (sqrt (Fintype.card (Fin n × Col p q)))
      let r := max 1 ⌈L * sqrt K / ε⌉₊
      ∃ dec : Decoder K (2*(n*dim p q)+1),
        (∀ j, dec.median j = median (n*dim p q)) ∧
        (∀ j v c, c ∈ dec.centers j v → |dec.label j v c| ≤ 1 ∧ c.natAbs ≤ (n+1)^((r+2)^(dim p q))) ∧
        (∀ j v, (dec.centers j v).card ≤ ((r+2)^(dim p q))^n) ∧
        (∀ (s : Finset (Fin n)) z, Masked s z → Good (rows s) a b S z → ‖coeff s a b B T lo hi width m z‖ ≤ G) ∧
        ∀ s z, Masked s z → ∀ hz : Good (rows s) a b S z,
          ‖DeepSets.radial G (dec.eval r L (array z hz.1)) - coeff s a b B T lo hi width m z‖ ≤ ε := by
  obtain ⟨C₀,h₀,norms⟩ := coefficient_map a b B hc lo hi width model
  obtain ⟨C₁,h₁,ext⟩ := InvariantExtension.coefficient_extension a b B hc lo hi width model
  let C := max C₀ C₁
  have hC : 0 < C := h₀.trans_le (le_max_left ..)
  refine ⟨C, hC, ?_⟩
  intro m T hT ε hε
  let K := Fintype.card (Dictionary.Index (p+3) m)
  let G := C * (1 + T^2)
  let M := sqrt (Fintype.card (Fin n × Col p q))
  let L := G * max 1 M
  let r := max 1 ⌈L * sqrt K / ε⌉₊
  have hG : 0 < G := mul_pos hC (by positivity)
  have one : 1 ≤ max 1 M := le_max_left ..
  have leL : G ≤ L := le_mul_of_one_le_right hG.le one
  have hL : 0 < L := hG.trans_le leL
  have small : C₁ * (1 + T^2) ≤ G := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  choose g matchAt bounded perm _ regular using ext m T hT
  let f := fun (j : Fin K) (z : Fin n → Token (dim p q)) ↦ g j (packed z) / L
  have invar (j) (σ : Equiv.Perm (Fin n)) (z : Fin n → Token (dim p q)) : f j (z ∘ σ) = f j z := by
    exact congrArg (fun v : ℝ ↦ v / L) (perm j σ.symm (packed z))
  have bound (j z) : |f j z| ≤ 1 := by
    rw [show f j z = _ from rfl,abs_div,abs_of_pos hL,div_le_one hL]
    exact ((bounded j _).trans small).trans leL
  have lip (j) : LipschitzWith 1 (f j) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,f,← sub_div,abs_div,abs_of_pos hL]
    apply (div_le_iff₀ hL).mpr
    apply (regular j (packed x) (packed y)).trans
    rw [mul_comm (dist x y)]
    change _ ≤ (G * max 1 M) * dist x y
    exact mul_le_mul (mul_le_mul small (le_max_right ..) (sqrt_nonneg _) hG.le)
      (packed_dist x y) dist_nonneg (by positivity)
  have mesh : L * sqrt K ≤ 2*r*ε := by
    have ceil : L * sqrt K / ε ≤ (r : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
    have le := (div_le_iff₀ hε).mp ceil
    nlinarith [mul_nonneg (Nat.cast_nonneg r : 0 ≤ (r:ℝ)) hε.le]
  obtain ⟨centers,label,med,common,coeffs,size,approx⟩ := vector_approximation_bounded (r := r)
    (Nat.zero_lt_one.trans_le (le_max_left ..)) f invar lip bound L ε hL.le hε.le mesh
  let dec : Decoder K (2*(n*dim p q)+1) := ⟨centers,label,med⟩
  refine ⟨dec,common,coeffs,size,fun s z hs hz ↦ ((norms m T hT _ _ hs hz).1).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)),?_⟩
  intro s z hs hz
  let v := coeff s a b B T lo hi width m z
  have vbound : ‖v‖ ≤ G := (norms m T hT _ _ hs hz).1.trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have target : WithLp.toLp 2 (fun j ↦ L * f j (array z hz.1)) = v := by
    apply WithLp.ofLp_injective 2
    funext j
    change L * (g j (packed (array z hz.1)) / L) = v j
    rw [inverse,matchAt j s z hs hz]
    field_simp
    rfl
  have acc : ‖dec.eval r L (array z hz.1) - v‖ ≤ ε := by
    rw [← target]
    exact approx (array z hz.1)
  have proj := (DeepSets.radial_nonexpansive (V := Parameter K) G hG.le).dist_le_mul
    (dec.eval r L (array z hz.1)) v
  rw [show DeepSets.radial G v = v by simp [DeepSets.radial,vbound]] at proj
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using proj.trans (by simpa [dist_eq_norm] using acc : _ ≤ ε)

theorem physical_approximation {n p q : ℕ} (a b : Fin q → ℝ) (B : ℝ)
    {S : Set (Parameter q)} (hc : IsCompact S) (lo hi : Fin (p+3) → ℝ)
    (width : ∀ i, lo i < hi i) (model : GPModel n S lo hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ T ≥ 1, ∀ ε > 0,
      let K := Fintype.card (Dictionary.Index (p+3) m)
      let G := C * (1 + T^2)
      let L := G * max 1 (sqrt (Fintype.card (Fin n × Col p q)))
      let r := max 1 ⌈L * sqrt K / ε⌉₊
      ∃ dec : Decoder K (2*(n*dim p q)+1),
        (∀ j v, (dec.centers j v).card ≤ ((r+2)^(dim p q))^n) ∧
        ∀ s z, Masked s z → ∀ hz : Good (rows s) a b S z,
          ‖DeepSets.radial G (dec.eval r L (array z hz.1)) - coeff s a b B T lo hi width m z‖ ≤ ε := by
  obtain ⟨C,hC,realize⟩ := physical_approximation_bounded a b B hc lo hi width model
  refine ⟨C,hC,?_⟩
  intro m T hT ε hε
  obtain ⟨dec,_,_,size,_,near⟩ := realize m T hT ε hε
  exact ⟨dec,size,near⟩


end Camel.PhysicalSieve
