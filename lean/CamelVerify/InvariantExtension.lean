module

public import CamelVerify.CoefficientMap

/-! Bounded permutation-invariant extensions of scalar padded data coordinates. -/

@[expose] public section

open Set
namespace Camel.InvariantExtension
open CoefficientLikelihood CoefficientMap MaternScoreTail

variable {N p q : ℕ}

noncomputable def permute (σ : Equiv.Perm (Fin N)) : Tokens N p q ≃ₗᵢ[ℝ] Tokens N p q :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (σ.prodCongr (Equiv.refl _))

private theorem act (σ : Equiv.Perm (Fin N)) (z : Tokens N p q) (i c) :
    permute σ z (i, c) = z (σ.symm i, c) := rfl

private theorem compose (σ τ : Equiv.Perm (Fin N)) (z : Tokens N p q) :
    permute σ (permute τ z) = permute (τ.trans σ) z := by
  apply WithLp.ofLp_injective 2
  funext i
  rfl

private theorem move (σ : Equiv.Perm (Fin N)) (s : Finset (Fin N)) (a b : Fin q → ℝ)
    {S : Set (Parameter q)} (z : Tokens N p q) (mask : Masked s z) (good : Good (rows s) a b S z) :
    Masked (s.map σ.toEmbedding) (permute σ z) ∧ Good (rows (s.map σ.toEmbedding)) a b S (permute σ z) := by
  refine ⟨fun i ↦ ?_, ⟨fun i ↦ good.1 (σ.symm i.1, i.2), fun i ↦ ?_⟩⟩
  · rw [act, mask]
    congr 1
    simp [Finset.mem_map, Equiv.apply_eq_iff_eq_symm_apply]
  · let j := rows (s.map σ.toEmbedding) i
    have hj : σ.symm j ∈ s := by
      have h := (s.map σ.toEmbedding).orderEmbOfFin_mem rfl i
      change j ∈ s.map σ.toEmbedding at h
      simpa [Finset.mem_map, Equiv.apply_eq_iff_eq_symm_apply] using h
    let k := (s.orderIsoOfFin rfl).symm ⟨σ.symm j, hj⟩
    have hk : rows s k = σ.symm j := congrArg Subtype.val
      ((s.orderIsoOfFin rfl).apply_symm_apply ⟨σ.symm j, hj⟩)
    change site a b z (σ.symm j) ∈ S
    rw [← hk]
    exact good.2 k

/-- A bounded scalar coordinate with a uniform Lipschitz estimate on admissible masked arrays
extends globally. Its difference is controlled by the best Euclidean slot matching and by the
sup norm with the factor given by the square root of the number of scalar entries. -/
theorem masked_extension (a b : Fin q → ℝ) (S : Set (Parameter q))
    (f : Finset (Fin N) → Tokens N p q → ℝ) (K : NNReal)
    (invar : ∀ s (σ : Equiv.Perm (Fin N)) z, f (s.map σ.toEmbedding) (permute σ z) = f s z)
    (bound : ∀ s z, Masked s z → Good (rows s) a b S z → |f s z| ≤ K)
    (lip : ∀ s z, Masked s z → Good (rows s) a b S z → ∀ t w, Masked t w →
      Good (rows t) a b S w → |f s z - f t w| ≤ K * dist z w) :
    ∃ g : Tokens N p q → ℝ, (∀ s z, Masked s z → Good (rows s) a b S z → g z = f s z) ∧
      (∀ z, |g z| ≤ K) ∧ (∀ σ z, g (permute σ z) = g z) ∧
      (∀ x y, |g x - g y| ≤ K * Finset.univ.inf' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin N) ↦ dist x (permute σ y))) ∧
      ∀ x y, |g x - g y| ≤ K * Real.sqrt (Fintype.card (Fin N × Col p q)) * dist x.ofLp y.ofLp := by
  classical
  let D := {z : Tokens N p q | ∃ s, Masked s z ∧ Good (rows s) a b S z}
  let v := fun z ↦ if h : z ∈ D then f h.choose z else 0
  have agrees s z (hz : Masked s z) (hg : Good (rows s) a b S z) : v z = f s z := by
    have h : z ∈ D := ⟨s, hz, hg⟩
    dsimp only [v]; rw [dite_eq_left h]
    have le := lip h.choose z h.choose_spec.1 h.choose_spec.2 s z hz hg
    simpa [abs_nonpos_iff, sub_eq_zero] using le
  have lc : LipschitzOnWith K v D := LipschitzOnWith.of_dist_le_mul fun x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩ ↦ by
    rw [Real.dist_eq, agrees s x hs hx, agrees t y ht hy]
    exact lip _ _ hs hx _ _ ht hy
  obtain ⟨u, hu, heq⟩ := lc.extend_real
  let v' := fun z ↦ max (-(K : ℝ)) (min (K : ℝ) (u z))
  have hv' : LipschitzWith K v' := (hu.const_min K).const_max _
  have clip (z) : |v' z| ≤ K := abs_le.mpr ⟨le_max_left ..,
    max_le (by linarith [K.coe_nonneg]) (min_le_left ..)⟩
  have onD s z (hs : Masked s z) (hz : Good (rows s) a b S z) : v' z = f s z := by
    have val := (heq (show z ∈ D from ⟨s,hs,hz⟩)).symm.trans (agrees s z hs hz)
    have hb := abs_le.mp (bound _ _ hs hz)
    simp only [v', val, min_eq_right hb.2, max_eq_right hb.1]
  let g := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin N) ↦ v' (permute σ z))
  have leG (σ : Equiv.Perm (Fin N)) z : v' (permute σ z) ≤ g z :=
    Finset.le_sup' (fun τ ↦ v' (permute τ z)) (Finset.mem_univ σ)
  have maxAt z : ∃ σ : Equiv.Perm (Fin N), g z = v' (permute σ z) := by
    obtain ⟨σ, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun σ ↦ v' (permute σ z))
    exact ⟨σ,h⟩
  have ig (σ : Equiv.Perm (Fin N)) z : g (permute σ z) = g z := by
    apply le_antisymm
    · obtain ⟨τ,h⟩ := maxAt (permute σ z)
      rw [h, compose]
      exact leG _ _
    · obtain ⟨τ,h⟩ := maxAt z
      rw [h]
      have le := leG (σ.symm.trans τ) (permute σ z)
      have eqn : σ.trans (σ.symm.trans τ) = τ := by ext i; simp
      simpa only [compose, eqn] using le
  have one x y : g x - g y ≤ K * dist x y := by
    obtain ⟨σ,h⟩ := maxAt x
    have le := hv'.dist_le_mul (permute σ x) (permute σ y)
    rw [Real.dist_eq, (permute σ).dist_map] at le
    linarith [leG σ y, (abs_le.mp le).2]
  have both x y : |g x - g y| ≤ K * dist x y := by
    have h := one y x
    rw [dist_comm] at h
    exact abs_le.mpr ⟨by linarith, one x y⟩
  refine ⟨g, ?_, ?_, ig, ?_, ?_⟩
  · intro s z hs hz
    obtain ⟨σ,h⟩ := maxAt z
    obtain ⟨ms,gs⟩ := move σ s a b z hs hz
    exact h.trans ((onD _ _ ms gs).trans (invar s σ z))
  · intro z; obtain ⟨σ,h⟩ := maxAt z; rw [h]; exact clip _
  · intro x y
    obtain ⟨σ, _, eqn⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin N) ↦ dist x (permute σ y))
    rw [eqn]
    simpa only [ig] using both x (permute σ y)
  · intro x y
    have le (i : Fin N × Col p q) : |(x - y) i| ≤ dist x.ofLp y.ofLp := by
      simpa [Real.dist_eq, PiLp.sub_apply] using dist_le_pi_dist x.ofLp y.ofLp i
    have sq : ‖x - y‖ ^ 2 ≤ (Fintype.card (Fin N × Col p q) : ℝ) * (dist x.ofLp y.ofLp)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc _ ≤ ∑ _i : Fin N × Col p q, (dist x.ofLp y.ofLp)^2 := Finset.sum_le_sum fun i _ ↦ by
                simpa using pow_le_pow_left₀ (abs_nonneg _) (le i) 2
           _ = _ := by simp
    have cmp : dist x y ≤ Real.sqrt (Fintype.card (Fin N × Col p q)) * dist x.ofLp y.ofLp := by
      rw [dist_eq_norm]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact sq
    simpa [mul_assoc] using (both x y).trans (mul_le_mul_of_nonneg_left cmp K.coe_nonneg)

/-- The bounded invariant targets required before the quantitative Deep Sets approximation,
for every coordinate of the actual physical GP pair oracle. -/
theorem coefficient_extension (a b : Fin q → ℝ) (B : ℝ) {S : Set (Parameter q)} (hc : IsCompact S)
    (lo hi : Fin (p + 3) → ℝ) (width : ∀ i, lo i < hi i) (model : GPModel N S lo hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ T ≥ 1, ∀ j : Fin (Fintype.card (Dictionary.Index (p + 3) m)),
      let G := C * (1 + T ^ 2)
      ∃ g : Tokens N p q → ℝ, (∀ s z, Masked s z → Good (rows s) a b S z →
        g z = coeff s a b B T lo hi width m z j) ∧ (∀ z, |g z| ≤ G) ∧
        (∀ σ z, g (permute σ z) = g z) ∧
        (∀ x y, |g x - g y| ≤ G * Finset.univ.inf' Finset.univ_nonempty
          (fun σ : Equiv.Perm (Fin N) ↦ dist x (permute σ y))) ∧
        ∀ x y, |g x - g y| ≤ G * Real.sqrt (Fintype.card (Fin N × Col p q)) *
          dist x.ofLp y.ofLp := by
  obtain ⟨C, hC, hb⟩ := coefficient_map a b B hc lo hi width model
  refine ⟨C, hC, ?_⟩
  intro m T hT j
  let K : NNReal := ⟨C * (1 + T ^ 2), by positivity⟩
  let F := fun (s : Finset (Fin N)) (z : Tokens N p q) ↦ coeff s a b B T lo hi width m z
  apply masked_extension a b S (fun s z ↦ F s z j) K
  · intro s σ z
    apply congrArg (fun v : Parameter _ ↦ v j)
    exact coeff_permutation σ s a b B T lo hi width m z (permute σ z)
      (fun i c ↦ by rw [act, Equiv.symm_apply_apply])
  · intro s z hs hz
    exact (PiLp.norm_apply_le (F s z) j).trans (hb m T hT s z hs hz).1
  · intro s z hs hz t w ht hw
    exact (PiLp.norm_apply_le (F s z - F t w) j).trans ((hb m T hT s z hs hz).2 t w ht hw)

end Camel.InvariantExtension
