module
public import CamelVerify.GridNetwork

/-! Polynomial coefficient budget with the quantifiers of the bounded sieve. -/
@[expose] public section
open Real
namespace Camel.GridBudget
open GridNetwork
private def Growth (f : ℕ → ℕ) := ∃ k : ℕ, ∀ u ≥ 2, f u ≤ u^k
private theorem fixed (a : ℕ) : Growth (fun _ ↦ a) :=
  ⟨a,fun _ hu ↦ (Nat.lt_two_pow_self (n:=a)).le.trans (Nat.pow_le_pow_left hu a)⟩
private theorem var : Growth id := ⟨1,by simp⟩
private theorem plus {f g : ℕ → ℕ} (hf : Growth f) (hg : Growth g) : Growth (fun u ↦ f u+g u) := by
  obtain ⟨a,fa⟩ := hf; obtain ⟨b,gb⟩ := hg
  refine ⟨a+b+1,fun u hu ↦ ?_⟩
  have e := (fa u hu).trans (Nat.pow_le_pow_right (by omega : 0 < u) (Nat.le_add_right a b))
  have h := (gb u hu).trans (Nat.pow_le_pow_right (by omega : 0 < u) (Nat.le_add_left b a))
  rw [pow_succ]
  exact (add_le_add e h).trans ((by omega : u^(a+b)+u^(a+b) ≤ u^(a+b)*2).trans (Nat.mul_le_mul_left _ hu))
private theorem times {f g : ℕ → ℕ} (hf : Growth f) (hg : Growth g) : Growth (fun u ↦ f u*g u) := by
  obtain ⟨a,fa⟩ := hf; obtain ⟨b,gb⟩ := hg
  exact ⟨a+b,fun u hu ↦ (Nat.mul_le_mul (fa u hu) (gb u hu)).trans_eq (pow_add ..).symm⟩
private theorem power {f : ℕ → ℕ} (a : ℕ) (hf : Growth f) : Growth (fun u ↦ (f u)^a) := by
  obtain ⟨k,b⟩ := hf
  exact ⟨k*a,fun u hu ↦ (Nat.pow_le_pow_left (b u hu) a).trans_eq (pow_mul ..).symm⟩

private theorem diagonal (n d : ℕ) : Growth (fun u ↦ budget n d u u u) := by
  unfold budget readCost tableCost tokenCost depthBudget
  repeat first | exact var | exact fixed _ | apply plus | apply times | apply power

private theorem mono (n d : ℕ) {r K t u : ℕ} (hr : r ≤ u) (hK : K ≤ u) (ht : t ≤ u) :
    budget n d r K t ≤ budget n d u u u := by
  unfold budget readCost tableCost tokenCost depthBudget
  dsimp only
  gcongr

/-- The constants precede degree, truncation, accuracy and parameter count.
The polynomial uses precisely K*(e+G+G*sqrt K/ε); no logarithmic correction is required. -/
theorem polynomial (n d : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ 1 ≤ k ∧ ∀ (K : ℕ), 1 ≤ K → ∀ G ε : ℝ, 0 < G → 0 < ε →
      let L := G*D
      let r := max 1 ⌈L*sqrt K/ε⌉₊
      let index := K*(exp 1+G+G*sqrt K/ε)
      (budget n d r K ⌈L⌉₊ : ℝ) ≤ C*index^k := by
  obtain ⟨j,grow⟩ := diagonal n d
  let k := j+1
  refine ⟨(D+5)^k,k,by positivity,by dsimp [k]; omega,?_⟩
  intro K hK G ε hG hε L r X
  let y := G*sqrt K/ε
  have y0 : 0 ≤ y := by dsimp [y]; positivity
  have ke : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have sum1 : 1 ≤ exp 1+G+y := by linarith [one_le_exp (by norm_num : 0 ≤ (1:ℝ))]
  have sumX : exp 1+G+y ≤ X := le_mul_of_one_le_left (by linarith) ke
  have X1 : 1 ≤ X := sum1.trans sumX
  have KX : (K:ℝ) ≤ X := le_mul_of_one_le_right (Nat.cast_nonneg K) sum1
  have GX : G ≤ X := by linarith [exp_pos (1:ℝ)]
  have yX : y ≤ X := by linarith [exp_pos (1:ℝ)]
  have LD : L ≤ D*X := by dsimp [L]; rw [mul_comm]; gcongr
  have ratio : L*sqrt K/ε ≤ D*X := by
    rw [show L*sqrt K/ε = D*y by dsimp [L,y]; ring]
    gcongr
  let u := ⌈(D+2)*X⌉₊ + 2
  have dx : D*X ≤ (D+2)*X := by gcongr; linarith
  have ru : r ≤ u := max_le (by dsimp [u]; omega)
    ((Nat.ceil_mono (ratio.trans dx)).trans (Nat.le_add_right ..))
  have ku : K ≤ u := by
    apply le_trans _ (Nat.le_add_right ..)
    have hk : (K:ℝ) ≤ (D+2)*X := KX.trans (le_mul_of_one_le_left (by linarith) (by linarith))
    simpa using Nat.ceil_mono hk
  have tu : ⌈L⌉₊ ≤ u := (Nat.ceil_mono (LD.trans dx)).trans (Nat.le_add_right ..)
  have uu : 2 ≤ u := by dsimp [u]; omega
  have count := (mono n d ru ku tu).trans ((grow u uu).trans (Nat.pow_le_pow_right (by omega : 0<u) (Nat.le_succ j)))
  have realCount : (budget n d r K ⌈L⌉₊:ℝ) ≤ (u:ℝ)^k := by exact_mod_cast count
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (D+2)*X by positivity)
  have ub : (u:ℝ) ≤ (D+5)*X := by dsimp [u]; push_cast; nlinarith
  exact realCount.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) ub k).trans_eq (mul_pow ..))

end Camel.GridBudget
