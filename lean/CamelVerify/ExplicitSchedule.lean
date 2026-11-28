module

public import CamelVerify.DeploymentCoefficientRate
public import CamelVerify.TrainingRate

/-! Integer budgets and the three error terms at the schedules of the explicit rate corollary. -/
@[expose] public section
open Real Filter
open scoped Topology
namespace Camel.ExplicitSchedule
open Rates CountedPhysicalSieve

noncomputable def cutoff (κ : ℝ) (j : ℕ) := √(κ * log (log (j : ℝ)))
noncomputable def budget (j : ℕ) := ⌈exp (√(log (j : ℝ)))⌉₊
noncomputable def accuracy (e : ℝ) (j : ℕ) := (log (j : ℝ)) ^ (-e)

private noncomputable abbrev x (j : ℕ) := log (j : ℝ)
private theorem grows : Tendsto x atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- A nonnegative sequence eventually dominated by an integer power of log J. -/
private def Poly (f : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ j in atTop, 0 ≤ f j ∧ f j ≤ x j ^ k

private theorem Poly.const {c : ℝ} (hc : 0 ≤ c) : Poly (fun _ ↦ c) :=
  ⟨1,(grows.eventually_ge_atTop c).mono fun j h ↦ ⟨hc,by simpa using h⟩⟩

private theorem Poly.mul {f g : ℕ → ℝ} (hf : Poly f) (hg : Poly g) :
    Poly (fun j ↦ f j * g j) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨k+l,?_⟩
  filter_upwards [hk,hl,grows.eventually_ge_atTop 0] with j a b h
  exact ⟨mul_nonneg a.1 b.1, by rw [pow_add]; exact mul_le_mul a.2 b.2 b.1 (pow_nonneg h _)⟩

private theorem Poly.add {f g : ℕ → ℝ} (hf : Poly f) (hg : Poly g) :
    Poly (fun j ↦ f j + g j) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨max k l + 1,?_⟩
  filter_upwards [hk,hl,grows.eventually_ge_atTop 2] with j a b h
  have hj : 1 ≤ x j := by linarith
  have A := a.2.trans (pow_le_pow_right₀ hj (le_max_left k l))
  have B := b.2.trans (pow_le_pow_right₀ hj (le_max_right k l))
  exact ⟨add_nonneg a.1 b.1,by rw [pow_succ]; nlinarith [pow_nonneg (zero_le_one.trans hj) (max k l)]⟩

private theorem Poly.pow {f : ℕ → ℝ} (hf : Poly f) (k : ℕ) : Poly (fun j ↦ f j ^ k) := by
  obtain ⟨l,hl⟩ := hf
  exact ⟨l*k,hl.mono fun j h ↦ ⟨pow_nonneg h.1 _,by rw [pow_mul]; exact pow_le_pow_left₀ h.1 h.2 _⟩⟩

private theorem Poly.sqrt {f : ℕ → ℝ} (hf : Poly f) : Poly (fun j ↦ √(f j)) := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k,?_⟩
  filter_upwards [hk,grows.eventually_ge_atTop 1] with j h hx
  have h1 : 1 ≤ x j ^ k := one_le_pow₀ hx
  exact ⟨sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by positivity,h.2.trans (by nlinarith)⟩⟩

private theorem dim_poly (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Poly (fun j ↦ (Kdim p (degree c j) : ℝ)) := by
  have base : Poly (fun j ↦ (degree c j : ℝ) + 1) := by
    refine ⟨2,?_⟩
    filter_upwards [grows.eventually_ge_atTop (c+2),grows.eventually_ge_atTop 1] with j h h1
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hc.le (zero_le_one.trans h1))
    change (degree c j : ℝ) < c*x j+1 at hceil
    exact ⟨by positivity,by nlinarith [mul_nonneg (show 0 ≤ x j-c-2 by linarith) (zero_le_one.trans h1)]⟩
  obtain ⟨k,hk⟩ := base.pow (p+3)
  refine ⟨k,hk.mono fun j h ↦ ⟨Nat.cast_nonneg _,le_trans ?_ h.2⟩⟩
  change (Kdim p (degree c j) : ℝ) ≤ ((degree c j : ℝ)+1)^(p+3)
  exact_mod_cast (show Kdim p (degree c j) ≤ (degree c j+1)^(p+3) by
    rw [Kdim,Dictionary.index_card]; omega)

theorem cutoff_facts {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ j in atTop, 1 ≤ cutoff κ j ∧ (cutoff κ j)^2 = κ * log (log (j : ℝ)) := by
  have t := (tendsto_log_atTop.comp grows).const_mul_atTop hκ
  filter_upwards [t.eventually_ge_atTop 1] with j h
  change 1 ≤ κ * log (x j) at h
  exact ⟨by simpa [cutoff,x] using sqrt_le_sqrt h,sq_sqrt (zero_le_one.trans h)⟩

private theorem cutoff_poly {κ : ℝ} (hκ : 0 < κ) : Poly (fun j ↦ (cutoff κ j)^2) := by
  refine ⟨2,?_⟩
  filter_upwards [cutoff_facts hκ,grows.eventually_ge_atTop κ,grows.eventually_gt_atTop 0] with j h hx hp
  refine ⟨sq_nonneg _,?_⟩
  rw [h.2]
  exact (mul_le_mul_of_nonneg_left (log_le_self hp.le) hκ.le).trans (by nlinarith)

private theorem inv_accuracy (e : ℝ) : Poly (fun j ↦ (accuracy e j)⁻¹) := by
  refine ⟨⌈e⌉₊,?_⟩
  filter_upwards [grows.eventually_ge_atTop 1] with j hx
  have h := rpow_le_rpow_of_exponent_le hx (Nat.le_ceil e)
  simpa [accuracy,x,Real.rpow_neg (zero_le_one.trans hx)] using
    And.intro (Real.rpow_nonneg (zero_le_one.trans hx) e) h

private theorem below_budget {f : ℕ → ℝ} (hf : Poly f) : ∀ᶠ j in atTop, f j ≤ budget j := by
  obtain ⟨k,hk⟩ := hf
  have sub := (isLittleO_rpow_exp_atTop (2*(k:ℝ))).comp_tendsto (tendsto_sqrt_atTop.comp grows)
  filter_upwards [sub.bound zero_lt_one,hk,grows.eventually_gt_atTop 0] with j h b hp
  change ‖(√(x j)) ^ (2*(k:ℝ))‖ ≤ 1 * ‖exp (√(x j))‖ at h
  rw [rpow_mul (sqrt_nonneg _),rpow_two,sq_sqrt hp.le,rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg hp.le _),Real.norm_of_nonneg (exp_nonneg _),one_mul] at h
  exact b.2.trans (h.trans (Nat.le_ceil _))

/-- The rounded budget eventually dominates the architecture threshold at all
the cutoffs and accuracies specified by the paper. -/
theorem architecture_budget (p k : ℕ) {c κ C A : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (e : ℝ) :
    ∀ᶠ j in atTop, let K : ℝ := Kdim p (degree c j)
      let G := C*(1+(cutoff κ j)^2)
      A*(K*(exp 1+G+G*√K/accuracy e j))^k ≤ budget j := by
  have K := dim_poly p hc
  have G := (Poly.const hC).mul ((Poly.const zero_le_one).add (cutoff_poly hκ))
  have idx := K.mul (((Poly.const (exp_nonneg 1)).add G).add ((G.mul K.sqrt).mul (inv_accuracy e)))
  simpa only [div_eq_mul_inv] using below_budget ((Poly.const hA).mul (idx.pow k))

private theorem budget_upper : ∀ᶠ j in atTop,
    (budget j : ℝ) ≤ 2 * exp (√(x j)) ∧ (budget j : ℝ) ≤ 2 * j := by
  filter_upwards [grows.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with j h hj
  have one : 1 ≤ exp (√(x j)) := one_le_exp (sqrt_nonneg _)
  have ce := Nat.ceil_lt_add_one (exp_nonneg (√(x j)))
  have bs : (budget j : ℝ) ≤ 2*exp (√(x j)) := by change (⌈_⌉₊:ℝ) ≤ _; linarith
  have rt : √(x j) ≤ x j := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have ex := exp_le_exp.mpr rt
  rw [show exp (x j) = j from exp_log (by exact_mod_cast hj)] at ex
  exact ⟨bs,by linarith⟩

private theorem entropy_bound {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ j in atTop, ∀ V H : ℝ, 0 < H → 0 < V → V ≤ H →
      (budget j : ℝ)^2 * log (exp 1 + budget j*(cutoff κ j+1)*j*V/H) +
        log (2/(j:ℝ)⁻¹)+1 ≤ 19*x j*exp (2*√(x j)) := by
  have pt := below_budget (cutoff_poly hκ).sqrt
  filter_upwards [pt,cutoff_facts hκ,budget_upper,grows.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (8:ℝ) (exp 1))] with j t ht pb hx hj
  have tj : cutoff κ j ≤ 2*j := by
    have h := t
    simp only [sqrt_sq (zero_le_one.trans ht.1)] at h
    exact h.trans pb.2
  intro V H hH hV le
  have h8 : 8 ≤ (j:ℝ) := (le_max_left ..).trans hj
  have he : exp 1 ≤ (j:ℝ) := (le_max_right ..).trans hj
  have jpos : 0 < (j:ℝ) := by linarith
  have nt : 0 ≤ cutoff κ j := zero_le_one.trans ht.1
  let prod : ℝ := (budget j:ℝ)*(cutoff κ j+1)*j
  have np : 0 ≤ prod := by dsimp [prod]; positivity
  have bp : prod ≤ (2*(j:ℝ))*(3*j)*j := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul pb.2 (by linarith) (by linarith) (by positivity)) jpos.le
  have arg : exp 1 + prod*V/H ≤ (j:ℝ)^4 := by
    have e := (div_le_iff₀ hH).mpr (mul_le_mul_of_nonneg_left le np)
    have cube : (j:ℝ) ≤ (j:ℝ)^3 := by nlinarith [one_le_pow₀ (show 1 ≤ (j:ℝ) by linarith) (n := 2),sq_nonneg ((j:ℝ)-1)]
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-7 by linarith) (pow_nonneg jpos.le 3)]
  have al := Real.log_le_log (show 0 < exp 1 + prod*V/H by positivity) arg
  rw [log_pow] at al
  have pb2 := pow_le_pow_left₀ (Nat.cast_nonneg _) pb.1 2
  rw [mul_pow,← Real.exp_natCast_mul] at pb2
  have u := mul_le_mul_of_nonneg_left al (sq_nonneg (budget j:ℝ))
  have v := mul_le_mul_of_nonneg_right pb2 (show 0 ≤ (4:ℝ)*log j by change 0 ≤ 4*x j; linarith)
  have l := Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<2) jpos)
    (show 2*(j:ℝ) ≤ (j:ℝ)^2 by nlinarith)
  rw [log_pow] at l
  have one : 1 ≤ exp (2*√(x j)) := one_le_exp (by positivity)
  have big : x j ≤ x j*exp (2*√(x j)) := le_mul_of_one_le_right (by linarith) one
  change _ + log (2/(j:ℝ)⁻¹)+1 ≤ _
  rw [div_inv_eq_mul]
  dsimp only [prod] at u
  change _ ≤ 4*x j at al
  change log (2*(j:ℝ)) ≤ 2*x j at l
  change _ ≤ _ * (4*x j) at v
  norm_num at v
  linarith

/-- The complete scheduled finite-sample threshold, with its original confidence
and the rounded sieve budget. Constants and the polynomial entropy exponent
are chosen before the sample size or fitted rule. -/
theorem risk_threshold (p : ℕ) {c κ F C L t S : ℝ} (hc : 0 < c)
    (hκ : 0 < κ) (hF : 0 < F) (hS : 1 ≤ S) (hC : 0 ≤ C) :
    let a := ((p + 3 : ℕ) : ℝ)/2+2
    let ℓ := L*κ/2
    ∃ u : ℕ, ∃ U : ℝ, 0 < U ∧ ∀ᶠ j in atTop,
      let T := cutoff κ j
      let V := 1+(2*(2:ℝ)^(p+3))*√(Kdim p (degree c j))
      let H := S*(1+T^2)*V
      let ε := accuracy (a+3+ℓ) j
      let P : ℝ := budget j
      ∀ Λ tail : ℝ, 0 ≤ Λ → Λ ≤ F*exp (L*T^2) → tail ≤ F*exp (-t*T^2) →
      C*Λ*(ε^2+H^2/j*(P^2*log (exp 1+P*(T+1)*j*V/H)+log (2/(j:ℝ)⁻¹)+1)) + tail ≤
        U * oracleRemainder a ℓ (t*κ) (2*ℓ+u+1) j := by
  intro a ℓ
  have K := dim_poly p hc
  have V := (Poly.const zero_le_one).add ((Poly.const (show 0 ≤ 2*(2:ℝ)^(p+3) by positivity)).mul K.sqrt)
  have H := ((Poly.const (zero_le_one.trans hS)).mul ((Poly.const zero_le_one).add (cutoff_poly hκ))).mul V
  obtain ⟨u,hu⟩ := H.pow 2
  let U := max F (max (C*F) (19*C*F))
  refine ⟨u,U,hF.trans_le (le_max_left ..),?_⟩
  filter_upwards [hu,entropy_bound hκ,cutoff_facts hκ,grows.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with j hH2 ent cut hx hj
  intro T V H ε P Λ tail hΛ dom tailBound
  have vpos : 0 < V := by dsimp [V]; positivity
  have hd : 1 ≤ S*(1+T^2) := one_le_mul_of_one_le_of_one_le hS (by nlinarith [sq_nonneg T])
  have hV : V ≤ H := le_mul_of_one_le_left vpos.le hd
  have hh : 0 < H := vpos.trans_le hV
  have hJ : 0 < (j:ℝ) := by exact_mod_cast hj
  have expPow (s : ℝ) : exp (s*T^2) = x j ^ (s*κ) := by
    rw [show T^2 = κ*log (x j) from cut.2,Real.rpow_def_of_pos hx]
    congr 1; ring
  rw [expPow,show L*κ = 2*ℓ by dsimp [ℓ]; ring] at dom
  rw [expPow,neg_mul] at tailBound
  have hH' : H^2 ≤ (x j)^u := hH2.2
  have entropy := ent V H hh vpos hV
  let E := P^2*log (exp 1+P*(T+1)*j*V/H)+log (2/(j:ℝ)⁻¹)+1
  have eb : C*Λ*(H^2/j*E) ≤ (19*C*F)*((x j)^(2*ℓ+(u:ℝ)+1)*exp (2*√(x j)-x j)) := by
    calc _ ≤ C*Λ*(H^2/j*(19*x j*exp (2*√(x j)))) := by
               gcongr
         _ ≤ C*(F*(x j)^(2*ℓ))*((x j)^u/j*(19*x j*exp (2*√(x j)))) := by gcongr
         _ = _ := by rw [exp_sub,exp_log hJ,rpow_add hx,rpow_add hx,rpow_one,rpow_natCast]; ring
  have ab := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dom hC) (sq_nonneg ε)
  have lifted (t u : ℝ) (h : t ≤ U) (h' : 0 ≤ u) : t*u ≤ U*u := mul_le_mul_of_nonneg_right h h'
  have h₁ := lifted (C*F) ((x j)^(2*ℓ)*ε^2) ((le_max_left ..).trans (le_max_right ..)) (by positivity)
  have h₂ := lifted (19*C*F) ((x j)^(2*ℓ+(u:ℝ)+1)*exp (2*√(x j)-x j))
    ((le_max_right ..).trans (le_max_right ..)) (by positivity)
  have h₃ := lifted F ((x j)^(-(t*κ))) (le_max_left ..) (by positivity)
  change C*Λ*(ε^2+H^2/j*E)+tail ≤ U*((x j)^(2*ℓ)*ε^2+(x j)^(-(t*κ))+
    (x j)^(2*ℓ+(u:ℝ)+1)*exp (2*√(x j)-x j))
  linarith only [ab,eb,h₁,h₂,h₃,tailBound]

end Camel.ExplicitSchedule
