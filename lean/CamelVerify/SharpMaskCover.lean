module

public import CamelVerify.PhysicalSieve

/-! Single-scale internal covers for the actual mask column of padded arrays. -/
@[expose] public section
open Real Set Metric
namespace Camel.SharpMaskCover
open CoefficientLikelihood PhysicalSieve

abbrev Raw (n p q : ℕ) := Fin n → Fin (dim p q) → ℝ
abbrev DataCol (p q : ℕ) := Unit ⊕ (Fin p ⊕ Fin q)

def domain (n p q : ℕ) : Set (Raw n p q) := {z |
  (∀ i j, z i j ∈ Icc 0 1) ∧ ∀ i, z i (Fintype.equivFin (Col p q) maskCol) = 0 ∨
    z i (Fintype.equivFin (Col p q) maskCol) = 1}

theorem invariant {n p q : ℕ} {z : Raw n p q} (hz : z ∈ domain n p q)
    (σ : Equiv.Perm (Fin n)) : z ∘ σ ∈ domain n p q := ⟨fun i ↦ hz.1 (σ i),fun i ↦ hz.2 (σ i)⟩

def exponent (n p q : ℕ) := max (n*(1+p+q)) (2*dim p q+2)

private abbrev Keys (n p q u : ℕ) := Fin n → Bool × (DataCol p q → Fin (u+1))

/-- Fixed mask coordinates require a binary choice per row, independent of the mesh.
Centers are selected inside the domain. An ordinary open sup-ball is sufficient for
a quotient ball (the identity permutation is admissible). -/
theorem internal_cover (n p q : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℕ, 0 < r →
      let N := 2*dim p q*n+1
      ∃ M : ℕ, 0 < M ∧ (M:ℝ) ≤ C*((r:ℝ)+1)^(exponent n p q) ∧
        ∃ centers : Fin M → domain n p q, ∀ z ∈ domain n p q,
          ∃ j, dist z (centers j).val < 1/(2*(r:ℝ)*N) := by
  classical
  let N := 2*dim p q*n+1
  let c := 4*N+1
  let e := n*(1+p+q)
  let C : ℝ := 2^n*(c:ℝ)^e
  have cn : 1 ≤ c := by dsimp [c]; omega
  have c1 : (1:ℝ) ≤ c := by exact_mod_cast cn
  refine ⟨C,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (one_le_pow₀ c1),?_⟩
  intro r hr
  let u := 4*r*N
  have un : 0 < u := by dsimp [u,N]; positivity
  have ur : 0 < (u:ℝ) := by exact_mod_cast un
  let idx := Fintype.equivFin (Col p q)
  let code (z : domain n p q) : Keys n p q u := fun i ↦
    (decide (z.val i (idx maskCol) = 1),fun j ↦
      ⟨⌊(u:ℝ)*z.val i (idx (.inr j))⌋₊,by
        apply Nat.lt_succ_of_le
        apply Nat.floor_le_of_le
        exact mul_le_of_le_one_right ur.le (z.property.1 i _).2⟩)
  let M := Fintype.card (Keys n p q u)
  have nonempty : Nonempty (Keys n p q u) := ⟨fun _ ↦ (false, fun _ ↦ 0)⟩
  have dimEq : Fintype.card (DataCol p q) = 1+p+q := by simp [DataCol]; omega
  have card : M = 2^n*(u+1)^e := by
    simp [M,Keys,Fintype.card_fun,dimEq,mul_pow,← pow_mul,e,Nat.mul_comm]
  have cb : u+1 ≤ c*(r+1) := by dsimp [u,c]; nlinarith
  have tr : (1:ℝ) ≤ (r:ℝ)+1 := by linarith [(Nat.cast_nonneg r : 0 ≤ (r:ℝ))]
  have up : (M:ℝ) ≤ C*((r:ℝ)+1)^(exponent n p q) := by
    rw [card]; push_cast
    have ub : (u:ℝ)+1 ≤ (c:ℝ)*((r:ℝ)+1) := by exact_mod_cast cb
    calc _ ≤ (2:ℝ)^n*((c:ℝ)*((r:ℝ)+1))^e := by gcongr
         _ = C*((r:ℝ)+1)^e := by rw [mul_pow]; dsimp [C]; ring
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
           exact pow_le_pow_right₀ tr (le_max_left ..)
  let zero : domain n p q := ⟨0,fun _ _ ↦ ⟨le_rfl,zero_le_one⟩,fun _ ↦ Or.inl rfl⟩
  let pick (k : Keys n p q u) := if h : ∃ z, code z = k then h.choose else zero
  have matchCode (z : domain n p q) : code (pick (code z)) = code z := by
    simp only [pick,dif_pos (show ∃ w, code w = code z from ⟨z,rfl⟩)]
    exact (show ∃ w, code w = code z from ⟨z,rfl⟩).choose_spec
  let eqv := Fintype.equivFin (Keys n p q u)
  refine ⟨M,Fintype.card_pos,up,fun j ↦ pick (eqv.symm j),?_⟩
  intro z hz
  let z' : domain n p q := ⟨z,hz⟩
  let y := pick (code z')
  refine ⟨eqv (code z'),?_⟩
  change dist z (pick (eqv.symm (eqv (code z')))).val < 1/(2*(r:ℝ)*N)
  rw [Equiv.symm_apply_apply]
  have hp : 0 < (2:ℝ)*r*N := by dsimp [N]; positivity
  have strict : 1/(u:ℝ) < 1/(2*(r:ℝ)*N) := by
    apply one_div_lt_one_div_of_lt hp
    dsimp [u]; push_cast; linarith
  apply lt_of_le_of_lt _ strict
  apply (dist_pi_le_iff (by positivity : (0:ℝ) ≤ 1/u)).mpr
  intro i
  apply (dist_pi_le_iff (by positivity : (0:ℝ) ≤ 1/u)).mpr
  intro j
  obtain ⟨col,rfl⟩ := idx.surjective j
  have key := congrFun (matchCode z') i
  cases col with
  | inl m =>
    cases m
    have bit := congrArg Prod.fst key
    change decide (y.val i (idx maskCol) = 1) = decide (z i (idx maskCol) = 1) at bit
    have same : z i (idx maskCol) = y.val i (idx maskCol) := by
      rcases hz.2 i with h | h <;> rcases y.property.2 i with k | k <;> simp_all [idx]
    change dist (z i (idx maskCol)) (y.val i (idx maskCol)) ≤ _
    rw [same,dist_self]; positivity
  | inr j =>
    let i' := idx (.inr j)
    have same := congrArg Fin.val (congrFun (congrArg Prod.snd key) j)
    change ⌊(u:ℝ)*y.val i i'⌋₊ = ⌊(u:ℝ)*z i i'⌋₊ at same
    have y₁ := Nat.floor_le (mul_nonneg ur.le (y.property.1 i i').1)
    have z₁ := Nat.floor_le (mul_nonneg ur.le (hz.1 i i').1)
    have y₂ := Nat.lt_floor_add_one ((u:ℝ)*y.val i i')
    have z₂ := Nat.lt_floor_add_one ((u:ℝ)*z i i')
    rw [same] at y₁ y₂
    change |z i i'-y.val i i'| ≤ 1/(u:ℝ)
    apply (le_div_iff₀ ur).mpr
    rw [← abs_of_pos ur,← abs_mul]
    apply abs_le.mpr
    constructor <;> linarith

end Camel.SharpMaskCover
