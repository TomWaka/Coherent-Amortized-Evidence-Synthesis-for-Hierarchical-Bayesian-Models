module

public import CamelVerify.SharpCount
public import CamelVerify.SharpMaskCover

/-! Conditional specialization of Theorem 2 of Siegel et al. to CAMEL. -/
@[expose] public section
open Real Set
namespace Camel.SharpDeepSets
open SharpParallel SharpCount SharpMaskCover PhysicalSieve CoefficientLikelihood CoefficientMap

/-- The scalar approximation obligation from the cited Theorem 2, for the one-block
partition, with any internal sup-norm cover at its required radius. The constants
precede the target and mesh. The first readout block has b+1 hidden layers.
The fixed logarithmic depth term is absorbed in H. Set copies to 1 for the
printed theorem and to 2*d*n+1 for the layer actually described after (46). -/
def ScalarTheoremTwo (n p q copies : ℕ) : Prop :=
  let d := dim p q
  let N := 2*d*n+1
  ∃ (u : ℕ) (C H : ℝ), 1 ≤ C ∧ 0 ≤ H ∧
    ∀ r M : ℕ, 0 < r → 0 < M →
    (∃ c : Fin M → domain n p q, ∀ z ∈ domain n p q,
      ∃ j, dist z (c j).val < 1/(2*(r:ℝ)*N)) →
    ∀ f : Raw n p q → ℝ, LipschitzWith 1 f →
    (∀ (σ : Equiv.Perm (Fin n)) z, f (z ∘ σ) = f z) →
    ∃ b ℓ : ℕ, ((b:ℝ)+1) ≤ C*((r:ℝ)+1)^d ∧
      (ℓ:ℝ) ≤ C*max (sqrt ((M:ℝ)*log (((n:ℝ)+1)*(2*r+1)*M))) H ∧
      ∃ (φ : Slots d (tokenShape d n copies r) N → ℝ)
        (ρ : Slots N (u :: (List.replicate b u ++ List.replicate ℓ (12*N))) 1 → ℝ),
        ∀ z ∈ domain n p q, |eval _ ρ (∑ i, eval _ φ (z i)) 0 - f z| ≤ 1/(r:ℝ)

/-- Increasing the number of covering balls or replacing n by n+1 in the
logarithm gives a valid upper bound on the square-root depth term. -/
theorem depth_mono {n r P M : ℕ} (hn : 0 < n) (hP : 0 < P) (hm : P ≤ M) :
    sqrt ((P:ℝ)*log ((n:ℝ)*(2*r+1)*P)) ≤ sqrt ((M:ℝ)*log (((n:ℝ)+1)*(2*r+1)*M)) := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hg : (1:ℝ) ≤ 2*(r:ℝ)+1 := by linarith [(Nat.cast_nonneg r : 0 ≤ (r:ℝ))]
  have arg := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ hg) h₂
  apply sqrt_le_sqrt
  apply mul_le_mul (by exact_mod_cast hm) _ (log_nonneg arg) (Nat.cast_nonneg _)
  apply Real.log_le_log (by linarith)
  gcongr <;> linarith

/-- Covering the mask domain up to a permutation, using open balls and internal centers. -/
def orbitCover (n p q r k : ℕ) : Prop :=
  ∃ c : Fin k → domain n p q, ∀ z ∈ domain n p q,
    ∃ (j : Fin k) (σ : Equiv.Perm (Fin n)), dist z ((c j).val ∘ σ) < 1/(2*(r:ℝ)*(2*dim p q*n+1:ℕ))

/-- The sup-norm modulus on the entire unit cube, including zero-distance pairs. -/
noncomputable def cubeModulus {n p q : ℕ} (f : Raw n p q → ℝ) (t : ℝ) : ℝ :=
  sSup {a | ∃ x y : Raw n p q, (∀ i j, x i j ∈ Icc 0 1) ∧ (∀ i j, y i j ∈ Icc 0 1) ∧
    dist x y ≤ t ∧ a = |f x - f y|}

private theorem modulus_le {n p q : ℕ} (f : Raw n p q → ℝ) (lip : LipschitzWith 1 f)
    (t : ℝ) (ht : 0 ≤ t) : cubeModulus f t ≤ t := by
  apply csSup_le
  · exact ⟨_,0,0,fun _ _ ↦ ⟨le_rfl,zero_le_one⟩,fun _ _ ↦ ⟨le_rfl,zero_le_one⟩,
      by simpa using ht,rfl⟩
  · rintro a ⟨x,y,_,_,xy,rfl⟩
    exact (by simpa [Real.dist_eq] using lip.dist_le_mul x y : |f x-f y| ≤ dist x y).trans xy

/-- External one-block scalar conclusion of PDF Theorem 2 on the binary mask
domain, with its least quotient covering number and its original modulus error.
The two constant width conventions correspond to its statement and construction. -/
def CitedScalar (n p q copies : ℕ) : Prop :=
  let d := dim p q
  let N := 2*d*n+1
  ∃ (u : ℕ) (C H : ℝ), 1 ≤ C ∧ 0 ≤ H ∧
    ∀ r : ℕ, 0 < r →
      let P := sInf {k | orbitCover n p q r k}
      (∀ z ∈ domain n p q, ∀ σ : Equiv.Perm (Fin n), z ∘ σ ∈ domain n p q) →
      ∀ f : Raw n p q → ℝ, LipschitzWith 1 f →
        (∀ (σ : Equiv.Perm (Fin n)) z, f (z ∘ σ) = f z) →
        ∃ b ℓ : ℕ, ((b:ℝ)+1) ≤ C*((r:ℝ)+1)^d ∧
          (ℓ:ℝ) ≤ C*max (sqrt ((P:ℝ)*log ((n:ℝ)*(2*r+1)*P))) H ∧
          ∃ (φ : Slots d (tokenShape d n copies r) N → ℝ)
            (ρ : Slots N (u :: (List.replicate b u ++ List.replicate ℓ (12*N))) 1 → ℝ),
            ∀ z ∈ domain n p q, |eval _ ρ (∑ i, eval _ φ (z i)) 0 - f z| ≤
              2*cubeModulus f (1/(2*(r:ℝ)))

theorem specialize_scalar {n p q copies : ℕ} (cited : CitedScalar n p q copies) :
    ScalarTheoremTwo n p q copies := by
  obtain ⟨u,C,H,hC,hH,applyScalar⟩ := cited
  refine ⟨u,C,H,hC,hH,?_⟩
  intro r M hr hM net f lip inv
  obtain ⟨c,cover⟩ := net
  have hnet : orbitCover n p q r M := by
    refine ⟨c,fun z hz ↦ ?_⟩
    obtain ⟨j,hj⟩ := cover z hz
    exact ⟨j,Equiv.refl _,hj⟩
  let P := sInf {k | orbitCover n p q r k}
  have pM : P ≤ M := Nat.sInf_le hnet
  have hp : 0 < P := by
    obtain ⟨center,covers⟩ := Nat.sInf_mem (s := {k | orbitCover n p q r k}) ⟨M,hnet⟩
    obtain ⟨i,_,_⟩ := covers 0 ⟨fun _ _ ↦ ⟨le_rfl,zero_le_one⟩, fun _ ↦ Or.inl rfl⟩
    exact (Nat.zero_le i.val).trans_lt i.isLt
  obtain ⟨b,ℓ,hb,hl,φ,ρ,acc⟩ := applyScalar r hr (fun _ hz σ ↦ invariant hz σ) f lip inv
  have mono : sqrt ((P:ℝ)*log ((n:ℝ)*(2*r+1)*P)) ≤
      sqrt ((M:ℝ)*log (((n:ℝ)+1)*(2*r+1)*M)) := by
    by_cases hn : n = 0
    · rw [hn]; simp; positivity
    exact depth_mono (Nat.pos_of_ne_zero hn) hp pM
  refine ⟨b,ℓ,hb,hl.trans (mul_le_mul_of_nonneg_left (max_le_max_right _ mono) (by linarith)),
    φ,ρ,fun z hz ↦ (acc z hz).trans ?_⟩
  have m := modulus_le f lip (1/(2*(r:ℝ))) (by positivity)
  calc _ ≤ 2*(1/(2*(r:ℝ))) := by linarith
       _ = _ := by ring

/-- A single constant bounds every coordinate family. Readouts are padded to a
common depth with identity ReLU layers; all of their dense biases are charged. -/
theorem at_resolution (n p q copies : ℕ) (source : ScalarTheoremTwo n p q copies) :
    let d := dim p q
    let N := 2*d*n+1
    let D := exponent n p q
    ∃ A : ℝ, 0 < A ∧ ∀ K r : ℕ, 0 < K → 0 < r → ∀ (L ε : ℝ), 0 ≤ L → 0 ≤ ε →
      L/(r:ℝ) ≤ ε/sqrt K →
      ∀ f : Fin K → Raw n p q → ℝ, (∀ j, LipschitzWith 1 (f j)) →
        (∀ j (σ : Equiv.Perm (Fin n)) z, f j (z ∘ σ) = f j z) →
      ∃ (rs : Fin K → List ℕ) (w : ParallelSlots d N K (tokenShape d n copies r) rs → ℝ),
        (∀ i j, (rs i).length = (rs j).length) ∧
        (Fintype.card (ParallelSlots d N K (tokenShape d n copies r) rs) : ℝ) ≤
          A*(K:ℝ)*((r:ℝ)+1)^((D:ℝ)/2)*(1+log ((r:ℝ)+1)) ∧ ∀ z ∈ domain n p q,
          ‖readout w (∑ i, token w (z i)) - WithLp.toLp 2 (fun j ↦ L*f j z)‖ ≤ ε := by
  intro d N D
  obtain ⟨u,C,H,hC,hH,external⟩ := source
  obtain ⟨B,hB,net⟩ := internal_cover n p q
  let c := max C B
  have hc : 1 ≤ c := hC.trans (le_max_left ..)
  have dimBound : 2*d+2 ≤ D := le_max_right .. 
  have realDim : 2*(d:ℝ)+2 ≤ (D:ℝ) := by exact_mod_cast dimBound
  have two : 2 ≤ (D:ℝ)/2 := by
    have pos : 0 < d := by simp [d,dim,Col]
    have : 1 ≤ (d:ℝ) := by exact_mod_cast pos
    linarith
  obtain ⟨A₀,h₀,tok⟩ := token_count d n D copies two (by linarith)
  obtain ⟨A₁,h₁,dep⟩ := lookup_depth (n+1) D (by omega) c H hc hH
  let U := max (max N u) (12*N+1)
  let F : ℝ := U*(U+1:ℕ)
  let A := A₀+(C+A₁+1)*F
  have fpos : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro K r hK hr L ε hL hε mesh f lip inv
  obtain ⟨M,hM,cover,centers⟩ := net r hr
  choose b ℓ hb hl φ ρ acc using fun j ↦ external r M hr hM centers (f j) (lip j) (inv j)
  let tail := fun j ↦ List.replicate (b j) u ++ List.replicate (ℓ j) (12*N)
  let longest := Finset.univ.sup (fun j ↦ (tail j).length)
  have fits (j : Fin K) : (tail j).length ≤ longest := Finset.le_sup (f := fun j ↦ (tail j).length) (Finset.mem_univ j)
  let rs := fun j ↦ u :: (List.replicate (longest-(tail j).length) u ++ tail j)
  have lengthEq j : (rs j).length = longest+1 := by simp [rs,Nat.sub_add_cancel (fits j)]
  choose ρ' evalEq using fun j ↦ pad_readout (tail j) (longest-(tail j).length) (ρ j)
  have approx (j : Fin K) (z : Raw n p q) (hz : z ∈ domain n p q) :
      |L*eval (rs j) (ρ' j) (∑ i,eval _ (φ j) (z i)) 0-L*f j z| ≤ ε/sqrt K := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hL]
    have e := congrFun (evalEq j (∑ i,eval _ (φ j) (z i))) 0
    change eval (rs j) (ρ' j) _ 0 = _ at e
    rw [e]
    exact (mul_le_mul_of_nonneg_left (acc j z hz) hL).trans (by simpa [div_eq_mul_inv] using mesh)
  obtain ⟨w,hw⟩ := parallel_approximation hK (tokenShape d n copies r) rs φ ρ' L ε hε (domain n p q)
    (fun z ↦ WithLp.toLp 2 (fun j ↦ L*f j z)) approx
  refine ⟨rs,w,fun i j ↦ (lengthEq i).trans (lengthEq j).symm,?_,hw⟩
  let t := (r:ℝ)+1
  let v := t^((D:ℝ)/2)*(1+log t)
  have t1 : 1 ≤ t := by dsimp [t]; linarith [(Nat.cast_nonneg r : 0 ≤ (r:ℝ))]
  have lg := log_nonneg t1
  have pow1 : 1 ≤ t^((D:ℝ)/2) := one_le_rpow t1 (by positivity)
  have v1 : 1 ≤ v := one_le_mul_of_one_le_of_one_le pow1 (by linarith)
  have pw : t^((D:ℝ)/2) ≤ v := le_mul_of_one_le_right (by positivity) (by linarith)
  have dsmall : t^d ≤ v := by
    rw [← Real.rpow_natCast]
    exact (rpow_le_rpow_of_exponent_le t1 (by linarith)).trans pw
  have tailBound j : ((tail j).length:ℝ)+1 ≤ (C+A₁)*v := by
    have upper := dep r M hM (cover.trans (mul_le_mul_of_nonneg_right (le_max_right C B) (by positivity)))
    push_cast at upper
    have mid := (hl j).trans (mul_le_mul_of_nonneg_right (le_max_left C B)
      ((sqrt_nonneg _).trans (le_max_left ..)))
    have len : (ℓ j:ℝ) ≤ A₁*v := (mid.trans upper).trans_eq (by dsimp [v,t]; ring)
    have pre := (hb j).trans (mul_le_mul_of_nonneg_left dsmall (by linarith))
    simp only [tail,List.length_append,List.length_replicate,Nat.cast_add]
    linarith only [len,pre]
  have long : (longest:ℝ)+1 ≤ (C+A₁)*v := by
    letI : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j ↦ (tail j).length)
    change ((Finset.univ.sup _ : ℕ):ℝ)+1 ≤ _
    rw [hj]; exact tailBound j
  have nu : N ≤ U := (le_max_left ..).trans (le_max_left ..)
  have uu : u ≤ U := (le_max_right ..).trans (le_max_left ..)
  have wu : 12*N ≤ U := (Nat.le_succ _).trans (le_max_right ..)
  have ou : 1 ≤ U := (by dsimp [U]; omega)
  have single (j : Fin K) : (count d (tokenShape d n copies r) N : ℝ) + count N (rs j) 1 ≤ A*v := by
    have lens := bounded_width nu ou (rs j) (by
      intro h hh
      simp only [rs,tail,List.mem_cons,List.mem_append,List.mem_replicate] at hh
      rcases hh with e | ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ <;> subst h <;> assumption)
    rw [lengthEq] at lens
    have cr : (count N (rs j) 1 : ℝ) ≤ ((longest:ℝ)+1+1)*F := by dsimp only [F]; exact_mod_cast lens
    have bound : (longest:ℝ)+1+1 ≤ (C+A₁+1)*v := by linarith
    have read := cr.trans (mul_le_mul_of_nonneg_right bound fpos)
    have phi := (tok r).trans (mul_le_mul_of_nonneg_left pw h₀.le)
    change (count d (tokenShape d n copies r) N : ℝ) ≤ A₀*v at phi
    dsimp [A]; nlinarith only [read,phi]
  rw [parallel_count,Nat.cast_sum]
  simp only [Nat.cast_add]
  apply (Finset.sum_le_sum (fun j _ ↦ single j)).trans
  simp [v,t]; ring_nf; exact le_rfl

open MaternScoreTail

noncomputable def raw {n p q : ℕ} (z : Tokens n p q) : Raw n p q :=
  fun i j ↦ z (i,(Fintype.equivFin (Col p q)).symm j)

private noncomputable def unpack {n p q : ℕ} (x : Raw n p q) : Tokens n p q :=
  WithLp.toLp 2 (fun (i,c) ↦ x i (Fintype.equivFin (Col p q) c))

private theorem unpack_raw {n p q : ℕ} (z : Tokens n p q) : unpack (raw z) = z := by
  apply WithLp.ofLp_injective 2
  funext ⟨i,c⟩
  simp [unpack,raw]

private theorem raw_domain {n p q : ℕ} {z : Tokens n p q} {s : Finset (Fin n)}
    (mask : Masked s z) (cube : ∀ i,z i ∈ Icc 0 1) : raw z ∈ domain n p q := by
  refine ⟨fun i j ↦ cube _,fun i ↦ ?_⟩
  simp only [raw,Equiv.symm_apply_apply,mask i]
  split <;> simp

/-- Sharp CAMEL coefficient count on the physical GP data. The only external input
is the scalar architecture/accuracy assertion of Siegel et al. The count constant
precedes the GP model, degree, truncation threshold and requested accuracy. -/
theorem physical_sharp_count (n p q copies : ℕ) (source : CitedScalar n p q copies) :
    let d := dim p q
    let N := 2*d*n+1
    let D := exponent n p q
    let Bdim := max 1 (sqrt (Fintype.card (Fin n × Col p q)))
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : Fin q → ℝ) (B : ℝ) (S : Set (Parameter q)), IsCompact S →
      ∀ (lo hi : Fin (p+3) → ℝ) (width : ∀ i, lo i < hi i), GPModel n S lo hi →
      ∃ Cg : ℝ, 0 < Cg ∧ ∀ m : ℕ, 1 ≤ m → ∀ T : ℝ, 1 ≤ T →
      let G := Cg*(1+T^2)
      let K := Fintype.card (Dictionary.Index (p+3) m)
      ∀ ε : ℝ, 0 < ε → ε ≤ G →
      let r := ⌈Bdim*(G*sqrt K/ε)⌉₊
      ∃ (rs : Fin K → List ℕ) (w : ParallelSlots d N K (tokenShape d n copies r) rs → ℝ),
        (∀ i j, (rs i).length = (rs j).length) ∧
        (Fintype.card (ParallelSlots d N K (tokenShape d n copies r) rs) : ℝ) ≤
          C*(K:ℝ)^(1+(D:ℝ)/4)*G^((D:ℝ)/2)*ε^(-(D:ℝ)/2)*(1+log (G*sqrt K/ε)) ∧
        ∀ (s : Finset (Fin n)) z, Masked s z → Good (rows s) a b S z →
          ‖readout w (∑ i, token w (raw z i)) - coeff s a b B T lo hi width m z‖ ≤ ε := by
  intro d N D Bdim
  obtain ⟨A,hA,all⟩ := at_resolution n p q copies (specialize_scalar source)
  have one : 1 ≤ Bdim := le_max_left .. 
  obtain ⟨C,hC,round⟩ := sharp_exponents D Bdim one
  refine ⟨A*C,mul_pos hA hC,?_⟩
  intro a b B S hc lo hi width model
  obtain ⟨Cg,hg,extend⟩ := InvariantExtension.coefficient_extension a b B hc lo hi width model
  refine ⟨Cg,hg,?_⟩
  intro m hm T hT G K ε hε hεG r
  have hK : 0 < K := by
    apply Fintype.card_pos_iff.mpr
    let oneIndex : Fin (m+1) := ⟨1,by omega⟩
    refine ⟨⟨fun _ ↦ oneIndex,fun h ↦ ?_⟩⟩
    exact (by decide : (1:ℕ) ≠ 0) (congrArg Fin.val (congrFun h (0 : Fin (p+3))))
  let L := G*Bdim
  have hG := hε.trans_le hεG
  have hL : 0 < L := mul_pos hG (by linarith)
  have kr : 0 < sqrt (K:ℝ) := sqrt_pos.mpr (by exact_mod_cast hK)
  have ce := Nat.le_ceil (Bdim*(G*sqrt K/ε))
  have mesh : L*sqrt K/ε ≤ (r:ℝ) := by
    apply le_trans _ ce
    dsimp [L]; ring_nf; rfl
  have hr : 0 < r := by
    exact Nat.cast_pos.mp ((div_pos (mul_pos hL kr) hε).trans_le mesh)
  have scaled : L/(r:ℝ) ≤ ε/sqrt K := by
    apply (div_le_div_iff₀ (by exact_mod_cast hr) kr).mpr
    linarith only [(div_le_iff₀ hε).mp mesh]
  choose g matchAt _ inv _ regular using extend m T hT
  let f := fun (j : Fin K) (x : Raw n p q) ↦ g j (unpack x) / L
  have lip (j) : LipschitzWith 1 (f j) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,f,← sub_div,abs_div,abs_of_pos hL]
    apply (div_le_iff₀ hL).mpr
    apply (regular j (unpack x) (unpack y)).trans
    have distxy : dist (unpack x).ofLp (unpack y).ofLp ≤ dist x y := by
      apply (dist_pi_le_iff dist_nonneg).mpr
      intro i
      exact (dist_le_pi_dist (x i.1) (y i.1) (Fintype.equivFin _ i.2)).trans
        (dist_le_pi_dist x y i.1)
    change G * sqrt (Fintype.card (Fin n × Col p q)) * _ ≤ dist x y * (G*Bdim)
    rw [mul_comm (dist x y)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right ..) hG.le) distxy
      dist_nonneg (by positivity)
  have invariantF (j) (σ : Equiv.Perm (Fin n)) (x : Raw n p q) : f j (x ∘ σ) = f j x := by
    exact congrArg (fun v : ℝ ↦ v/L) (inv j σ.symm (unpack x))
  obtain ⟨rs,w,common,size,acc⟩ := all K r hK hr L ε hL.le hε.le scaled f lip invariantF
  refine ⟨rs,w,common,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left (round K hK G ε hε hεG) hA.le
    apply size.trans
    change A * ((K:ℝ)*((r:ℝ)+1)^((D:ℝ)/2)*(1+log ((r:ℝ)+1))) ≤ _ at h
    linarith only [h]
  · intro s z hs hz
    have target : WithLp.toLp 2 (fun j ↦ L*f j (raw z)) = coeff s a b B T lo hi width m z := by
      apply WithLp.ofLp_injective 2
      funext j
      change L*(g j (unpack (raw z))/L) = _
      rw [unpack_raw,matchAt j s z hs hz]
      field_simp
    have h := acc (raw z) (raw_domain hs hz.1)
    rwa [target] at h

end Camel.SharpDeepSets
