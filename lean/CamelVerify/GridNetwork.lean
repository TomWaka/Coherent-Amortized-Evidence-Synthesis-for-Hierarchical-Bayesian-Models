module
public import CamelVerify.ExpressionBudget
public import CamelVerify.BundledSieve

/-! A bounded realization of the actual shifted-grid token and lookup formulas. -/
@[expose] public section
open Set Real
namespace Camel.GridNetwork
open ShiftCells ExpressionBudget BoundedCircuit
def depthBudget (n d r t : ℕ) := 10+r+(2*(n*d)+1)+d+(n+1)*(r+2)^d+t
def tokenCost (d r h : ℕ) := 1+(r+2)^d*(d*(40*(h+4))+4*(h+4))
def tableCost (s h : ℕ) := 1+s*(10*(h+5))

private theorem powCap (n d r t : ℕ) : ((n+1:ℕ):ℝ)^((r+2)^d) ≤ 2^(depthBudget n d r t) := by
  exact_mod_cast (calc (n+1)^((r+2)^d) ≤ (2^(n+1))^((r+2)^d) := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n+1)).le _
                       _ = (2:ℕ)^((n+1)*(r+2)^d) := (pow_mul ..).symm
                       _ ≤ 2^(depthBudget n d r t) := Nat.pow_le_pow_right (by decide) (by unfold depthBudget; omega))

private theorem scalarCap {a h : ℕ} (le : a ≤ h) : (a : ℝ) ≤ 2^h := by
  exact_mod_cast le.trans (Nat.lt_two_pow_self (n := h)).le

theorem token_fits (n d r t : ℕ) (v : Fin (2*(n*d)+1)) :
    let h := depthBudget n d r t
    Fits (fun z : Token d ↦ fun i ↦ (z i : ℝ)) (tokenCode n r v) (tokenCost d r h) := by
  intro h
  let N := 2*(n*d)+1
  let x := fun z : Token d ↦ fun i ↦ (z i : ℝ)
  have npos : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have off : 0 ≤ offset v ∧ offset v ≤ 1 := by
    refine ⟨by dsimp [offset]; positivity,?_⟩
    exact (div_le_one (by exact_mod_cast Nat.zero_lt_succ _)).mpr (by exact_mod_cast v.isLt.le)
  have wd : 0 ≤ width N ∧ width N ≤ 1 := by
    refine ⟨by dsimp [width]; positivity,?_⟩
    exact (one_div_le_one_div_of_le (by norm_num) npos).trans_eq (by norm_num)
  have cN : |core N| ≤ 1 := by dsimp [core]; exact abs_le.mpr ⟨by linarith [wd.2], by linarith [wd.1]⟩
  have oN : |outer N| ≤ 1 := by dsimp [outer]; exact abs_le.mpr ⟨by linarith [wd.1], by linarith [wd.2]⟩
  have rcap : (r:ℝ) ≤ 2^h := scalarCap (by dsimp [h,depthBudget]; omega)
  have Ncap : (N:ℝ) ≤ 2^h := scalarCap (by dsimp [h,N,depthBudget]; omega)
  have digitFit (i : Fin d) (j : Fin (r+2)) :
      Fits x (fun z ↦ digit v j (z i)) (40*(h+4)-2) := by
    let u := fun z : Token d ↦ (r:ℝ)*(z i:ℝ) - offset v - ((j.val:ℝ)-1)
    have bump (b : ℝ) (hb : |b| ≤ 1) : Fits x (fun z ↦ max 0 (u z+b)) (2*h+6) := by
      let k := -offset v - ((j.val:ℝ)-1)+b
      have jc : (j.val : ℝ) ≤ r+2 := by exact_mod_cast j.isLt.le
      have kb : |k| ≤ (r+4:ℕ) := by
        dsimp [k]; push_cast
        exact abs_le.mpr ⟨by linarith [(abs_le.mp hb).1,off.2],by linarith [(abs_le.mp hb).2,off.1,(Nat.cast_nonneg j.val : (0:ℝ) ≤ j.val),(Nat.cast_nonneg r : (0:ℝ) ≤ r)]⟩
      have c := (coord x i).amplify (r:ℝ) (by rwa [abs_of_nonneg (Nat.cast_nonneg _)])
      have f := (c.add (scalar x k (kb.trans (scalarCap (h:=h) (by dsimp [h,depthBudget]; omega))))).relu
      exact (f.eqFun (fun z ↦ by dsimp [x,k,u]; ring_nf)).enlarge (by omega)
    have f := (((bump _ oN).sub (bump _ cN)).sub (bump _ (by simpa using cN : |-core N| ≤ 1))).add
      (bump _ (by simpa using oN : |-outer N| ≤ 1))
    have result := f.amplify (N:ℝ) (by rwa [abs_of_nonneg (Nat.cast_nonneg _)])
    apply (result.eqFun _).enlarge (by omega)
    intro z
    dsimp [digit,trapezoid,u,width,N]
    simp only [div_eq_mul_inv,inv_inv,one_mul,sub_eq_add_neg]
    ring
  let M := (r+2)^d
  have cells (j : Fin M) :
      Fits x (fun z ↦ ((n+1:ℕ):ℝ)^j.val * indicator v ((index r d).symm j) z)
        (d*(40*(h+4))+4*(h+4)-2) := by
    have S := ExpressionBudget.sum Finset.univ (fun i (z : Token d) ↦ digit v (((index r d).symm j) i) (z i))
      _ (fun i _ ↦ digitFit i _)
    have bias : |1-(d:ℝ)| ≤ ((d+1:ℕ):ℝ) := by push_cast; exact abs_le.mpr ⟨by linarith,by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]⟩
    have gate := (S.add (scalar x _ (bias.trans (scalarCap (h:=h) (by dsimp [h,depthBudget]; omega))))).relu
    have cap := (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n) : 1 ≤ ((n+1:ℕ):ℝ)) j.isLt.le).trans (powCap n d r t)
    have final := gate.amplify _ (by rwa [abs_of_nonneg (by positivity)] : |((n+1:ℕ):ℝ)^j.val| ≤ 2^h)
    apply (final.eqFun _).enlarge
    · simp only [Finset.card_univ,Fintype.card_fin]
      rw [Nat.sub_add_cancel (by omega : 2 ≤ 40*(h+4))]
      omega
    · intro z; dsimp [ShiftCells.indicator]; congr 2; ring
  have all := ExpressionBudget.sum Finset.univ _ _ (fun j _ ↦ cells j)
  apply all.enlarge
  simp only [Finset.card_univ,Fintype.card_fin,tokenCost,M]
  rw [Nat.sub_add_cancel (by omega : 2 ≤ d*(40*(h+4))+4*(h+4))]

theorem table_fits {I : Type*} (i : I) (s : Finset ℤ) (l : ℤ → ℝ) (h : ℕ)
    (hc : ∀ c ∈ s, |l c| ≤ 1 ∧ |(c:ℝ)| ≤ 2^h) :
    Fits (id : (I → ℝ) → _) (fun x ↦ OccupancyReadout.readout s l (x i)) (tableCost s.card h) := by
  have entry (c : ℤ) (hc' : c ∈ s) :
      Fits (id : (I → ℝ) → _) (fun x ↦ l c * OccupancyReadout.hat c (x i)) (10*(h+5)-2) := by
    have a := coord (id : (I → ℝ) → _) i
    have b := scalar (id : (I → ℝ) → _) (c:ℝ) (hc c hc').2
    have f := (((constant (id : (I → ℝ) → _) Expr.one).sub (a.sub b).relu).sub (b.sub a).relu).relu
    let w : GraphNumbering.Bound := ⟨l c,by obtain ⟨a,b⟩ := abs_le.mp (hc c hc').1; constructor <;> linarith⟩
    exact (f.scale w).enlarge (by omega)
  have all := ExpressionBudget.sum s _ _ entry
  apply all.enlarge
  simp [tableCost,Nat.sub_add_cancel (by omega : 2 ≤ 10*(h+5))]

noncomputable def readCost (n d r h : ℕ) :=
  medianSize (ShiftCells.median (n*d))*(tableCost (((r+2)^d)^n) h+2)+h+1

noncomputable def budget (n d r K t : ℕ) :=
  let h := depthBudget n d r t
  K + K*(2*(n*d)+1)*tokenCost d r h + K*readCost n d r h + 1

/-- All output coordinates are allocated, including K copies of the common token
code. The full fixed graph admits the precise scalar numbering required by ERM. -/
theorem decoder_graph {n d K r : ℕ} (L G : ℝ) (hL : 0 ≤ L)
    (dec : PhysicalSieve.Decoder K (2*(n*d)+1))
    (common : ∀ j, dec.median j = ShiftCells.median (n*d))
    (weights : ∀ j v c, c ∈ dec.centers j v → |dec.label j v c| ≤ 1 ∧ c.natAbs ≤ (n+1)^((r+2)^d))
    (sizes : ∀ j v, (dec.centers j v).card ≤ ((r+2)^d)^n)
    (P : ℕ) (enough : budget n d r K ⌈L⌉₊ ≤ P) :
    let N := 2*(n*d)+1
    let U := Expr (Fin d)
    let W := Expr (Fin (K*N))
    ∃ (tok : List (SieveSensitivity.Node P U)) (readout : List (SieveSensitivity.Node P W))
      (pool : W → Option U) (out : Fin K → W) (θ : ParameterCover.Cube P),
      (∃ ids : List (Fin P), ids.Nodup ∧ ids.map SieveSensitivity.Weight.train =
        SieveSensitivity.coefficients tok ++ SieveSensitivity.coefficients readout) ∧
      ∀ z : Fin n → Token d,
        SieveSensitivity.sieve tok readout (fun (v : Fin n → Token d) i ↦ BundledSieve.registers (fun j ↦ (v i j : ℝ)))
          pool out G θ z = DeepSets.radial G (dec.eval r L z) := by
  intro N U W
  classical
  let h := depthBudget n d r ⌈L⌉₊
  let ix : Fin K × Fin N ≃ Fin (K*N) := Fintype.equivFinOfCardEq (by simp)
  let x := fun z : Token d ↦ fun i ↦ (z i : ℝ)
  choose φ cφ eφ using fun u : Fin (K*N) ↦ token_fits n d r ⌈L⌉₊ (ix.symm u).2
  have entry (j : Fin K) (v : Fin N) := table_fits (ix (j,v)) (dec.centers j v) (dec.label j v) h
    (fun c hc ↦ ⟨(weights j v c hc).1, by
      have e : (c.natAbs:ℝ) ≤ ((n+1:ℕ):ℝ)^((r+2)^d) := by exact_mod_cast (weights j v c hc).2
      simpa [Nat.cast_natAbs,Int.cast_abs] using e.trans (powCap n d r ⌈L⌉₊)⟩)
  have entries (j : Fin K) (v : Fin N) := (entry j v).enlarge
    (show tableCost (dec.centers j v).card h ≤ tableCost (((r+2)^d)^n) h by unfold tableCost; gcongr; exact sizes j v)
  have lcap : |L| ≤ 2^h := (abs_of_nonneg hL).le.trans ((Nat.le_ceil L).trans (scalarCap (by dsimp [h,depthBudget]; omega)))
  have coords (j : Fin K) := ((ExpressionBudget.median (dec.median j) _ (entries j)).amplify L lcap)
  choose ρ cρ eρ using coords
  have C (j : Fin K) : (ρ j).cost ≤ readCost n d r h := by simpa [readCost,common j] using cρ j
  have size : (∑ i, (φ i).cost) + (∑ i, (ρ i).cost) ≤ P := by
    have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ cφ i)
    have f := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ C i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at e f
    apply le_trans (add_le_add e f)
    apply le_trans _ enough
    unfold budget
    change K*N*tokenCost d r h+K*readCost n d r h ≤ K+K*N*tokenCost d r h+K*readCost n d r h+1
    omega
  obtain ⟨tok,readout,θ,number,run⟩ := BundledSieve.realize φ ρ size (fun (z : Fin n → Token d) i ↦ x (z i)) G
  refine ⟨tok,readout,BundledSieve.pool φ,ρ,θ,number,?_⟩
  intro z
  rw [run]
  apply congrArg (DeepSets.radial G)
  apply congrArg (WithLp.toLp 2)
  funext j
  have ep u w : (φ u).eval (x w) = tokenCode n r (ix.symm u).2 w := eφ u w
  simpa only [id_eq,ep,Equiv.symm_apply_apply] using eρ j (fun i ↦ ∑ h, (φ i).eval (x (z h)))

end Camel.GridNetwork
