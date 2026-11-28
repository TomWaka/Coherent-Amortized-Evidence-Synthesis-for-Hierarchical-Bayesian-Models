module

public import CamelVerify.SharpParallel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Parameter counting from the two scalar layer descriptions in Siegel et al.,
Theorem 2. The invariant approximation theorem itself is an external dependency. -/
@[expose] public section
open Real
namespace Camel.SharpCount
open SharpParallel

/-- Dense affine layers count biases even when their chosen value is zero.
This upper bounds every sparse realization obtained by suppressing structural zeros. -/
theorem bounded_width {U i o : ℕ} (hi : i ≤ U) (ho : o ≤ U) (hs : List ℕ)
    (hh : ∀ h ∈ hs, h ≤ U) : count i hs o ≤ (hs.length+1)*(U*(U+1)) := by
  induction hs generalizing i with
  | nil => simpa [count] using Nat.mul_le_mul ho (Nat.succ_le_succ hi)
  | cons h hs ih =>
    have a := Nat.mul_le_mul (hh h (by simp)) (Nat.succ_le_succ hi)
    have b := ih (hh h (by simp)) (fun v hv ↦ hh v (List.mem_cons_of_mem h hv))
    calc _ ≤ U*(U+1) + (hs.length+1)*(U*(U+1)) := Nat.add_le_add a b
         _ = _ := by simp only [List.length_cons]; ring

def tokenShape (d n copies r : ℕ) :=
  let w := 2*d*(2*d*n+1)*(r+1)
  [w,w,w,copies*(r+1)^d]

/-- Counting all five dense affine transitions of the cited token network. -/
theorem token_count (d n D copies : ℕ) (h₁ : 2 ≤ (D:ℝ)/2) (h₂ : (d:ℝ)+1 ≤ (D:ℝ)/2) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℕ,
      (count d (tokenShape d n copies r) (2*d*n+1) : ℝ) ≤ A*((r:ℝ)+1)^((D:ℝ)/2) := by
  let a : ℝ := 2*d*(2*d*n+1)
  let N : ℝ := 2*d*n+1
  let s := (D:ℝ)/2
  let Z : ℝ := copies
  let A := a*(d+1)+2*a^2+2*a+Z*a+Z+N*Z+N
  refine ⟨A,by dsimp [A,a,N,Z]; positivity,fun r ↦ ?_⟩
  let t := (r:ℝ)+1
  have ht : 1 ≤ t := by dsimp [t]; linarith [(Nat.cast_nonneg r : 0 ≤ (r:ℝ))]
  have pw (k : ℕ) (hk : (k:ℝ) ≤ s) : t^k ≤ t^s := by
    rw [← Real.rpow_natCast]; exact rpow_le_rpow_of_exponent_le ht hk
  have e₁ := pw 1 (by dsimp [s]; linarith)
  have e₂ := pw 2 (by simpa [s] using h₁)
  have ed := pw d (by dsimp [s]; linarith)
  have ed' := pw (d+1) (by simpa [s] using h₂)
  have e₀ := pw 0 (by dsimp [s]; norm_num; positivity)
  simp only [pow_one,pow_zero] at e₁ e₀
  simp only [tokenShape,count]
  push_cast
  change a*t*((d:ℝ)+1)+(a*t*(a*t+1)+(a*t*(a*t+1)+(Z*t^d*(a*t+1)+N*(Z*t^d+1)))) ≤ A*t^s
  calc _ = a*(d+1)*t+2*a^2*t^2+2*a*t+Z*a*t^(d+1)+Z*t^d+N*Z*t^d+N*1 := by rw [pow_succ t d]; ring
       _ ≤ a*(d+1)*t^s+2*a^2*t^s+2*a*t^s+Z*a*t^s+Z*t^s+N*Z*t^s+N*t^s := by
         have ha : 0 ≤ a := by dsimp [a]; positivity
         have hn : 0 ≤ N := by dsimp [N]; positivity
         have hz : 0 ≤ Z := Nat.cast_nonneg _
         gcongr
       _ = _ := by dsimp [A]; ring

/-- Insert the covering-number estimate at the single radius of Theorem 2 into
its terminal-depth bound, retaining its square root over the logarithm. -/
theorem lookup_depth (n D : ℕ) (hn : 0 < n) (C H : ℝ) (hC : 1 ≤ C) (hH : 0 ≤ H) :
    ∃ A : ℝ, 0 < A ∧ ∀ r M : ℕ, 0 < M →
      (M : ℝ) ≤ C*((r:ℝ)+1)^D →
      C*max (sqrt ((M:ℝ)*log ((n:ℝ)*(2*(r:ℝ)+1)*M))) H ≤
        A*((r:ℝ)+1)^((D:ℝ)/2)*(1+log ((r:ℝ)+1)) := by
  let Q : ℝ := 3*n*C
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have q1 : 1 ≤ Q := by dsimp [Q]; nlinarith [mul_le_mul_of_nonneg_left hC ((Nat.cast_nonneg n : 0 ≤ (n:ℝ)))]
  let F := 1 + log Q + (D:ℝ)+1
  have f1 : 1 ≤ F := by dsimp [F]; linarith [log_nonneg q1,(Nat.cast_nonneg D : 0 ≤ (D:ℝ))]
  let A := C*(sqrt C*F+H+1)
  refine ⟨A,by dsimp [A]; positivity,fun r M hM cover ↦ ?_⟩
  let t := (r:ℝ)+1
  let s := (D:ℝ)/2
  have ht : 1 ≤ t := by dsimp [t]; linarith [(Nat.cast_nonneg r : 0 ≤ (r:ℝ))]
  have lt0 := log_nonneg ht
  have t0 : 0 < t := by linarith
  have M0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have arg : (n:ℝ)*(2*r+1)*M ≤ Q*t^(D+1) := by
    calc _ ≤ (n:ℝ)*(3*t)*(C*t^D) := by
           gcongr
           dsimp [t]; linarith
         _ = _ := by dsimp [Q]; rw [pow_succ]; ring
  have lg := Real.log_le_log (by positivity) arg
  rw [log_mul (by linarith : Q ≠ 0) (pow_pos t0 _).ne',log_pow] at lg
  have logBound : log ((n:ℝ)*(2*r+1)*M) ≤ F*(1+log t) := by
    dsimp [F]; push_cast at lg; nlinarith [mul_nonneg (log_nonneg q1) lt0]
  have factor : 1 ≤ F*(1+log t) := one_le_mul_of_one_le_of_one_le f1 (by linarith)
  have square : log ((n:ℝ)*(2*r+1)*M) ≤ (F*(1+log t))^2 := by nlinarith only [logBound,factor,sq_nonneg (F*(1+log t)-1)]
  have root : sqrt ((M:ℝ)*log ((n:ℝ)*(2*r+1)*M)) ≤ sqrt C*t^s*(F*(1+log t)) := by
    apply (sqrt_le_iff).mpr
    constructor
    · positivity
    · calc _ ≤ (C*t^D)*(F*(1+log t))^2 := (mul_le_mul_of_nonneg_left square M0.le).trans
             (mul_le_mul_of_nonneg_right cover (sq_nonneg _))
           _ = _ := by
             simp only [mul_pow]; rw [sq_sqrt (by linarith : 0 ≤ C),← Real.rpow_natCast (t^s) 2,
               ← Real.rpow_mul t0.le,show s*(2:ℕ) = (D:ℝ) by dsimp [s]; push_cast; ring,
               Real.rpow_natCast]
  have ts : 1 ≤ t^s := one_le_rpow ht (by dsimp [s]; positivity)
  have z : 1 ≤ t^s*(1+log t) := one_le_mul_of_one_le_of_one_le ts (by linarith)
  have upper : max (sqrt ((M:ℝ)*log ((n:ℝ)*(2*r+1)*M))) H ≤
      (sqrt C*F+H+1)*(t^s*(1+log t)) := by
    apply max_le
    · calc _ ≤ _ := root
           _ = (sqrt C*F)*(t^s*(1+log t)) := by ring
           _ ≤ _ := by gcongr; linarith
    · calc H ≤ H*(t^s*(1+log t)) := le_mul_of_one_le_right hH z
           _ ≤ _ := by gcongr; nlinarith [mul_nonneg (sqrt_nonneg C) (by linarith : 0 ≤ F)]
  exact (mul_le_mul_of_nonneg_left upper (by linarith : 0 ≤ C)).trans_eq (by dsimp [A]; ring)

/-- Rounding, the logarithm and the exact powers of all three variable inputs in
the CAMEL bound. The multiplier is independent of K, G and ε. -/
theorem sharp_exponents (D : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 0 < K → ∀ G ε : ℝ, 0 < ε → ε ≤ G →
      let x := G*sqrt K/ε
      let r := ⌈B*x⌉₊
      (K:ℝ)*((r:ℝ)+1)^((D:ℝ)/2)*(1+log ((r:ℝ)+1)) ≤
        C*(K:ℝ)^(1+(D:ℝ)/4)*G^((D:ℝ)/2)*ε^(-(D:ℝ)/2)*(1+log x) := by
  let s := (D:ℝ)/2
  let b := B+2
  have b1 : 1 ≤ b := by dsimp [b]; linarith
  have bp : 0 < b := by linarith
  refine ⟨b^s*(1+log b),mul_pos (rpow_pos_of_pos bp _) (by linarith [log_nonneg b1]),?_⟩
  intro K hK G ε hε hG x r
  have kp : (0:ℝ) < K := by exact_mod_cast hK
  have k1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have root : 1 ≤ sqrt (K:ℝ) := by simpa using Real.sqrt_le_sqrt k1
  have gp := hε.trans_le hG
  have x1 : 1 ≤ x := by
    apply (le_div_iff₀ hε).mpr
    simpa using hG.trans (le_mul_of_one_le_right gp.le root)
  have xp : 0 < x := by linarith
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ B*x by positivity)
  have ub : (r:ℝ)+1 ≤ b*x := by dsimp [r,b]; nlinarith only [ceil,x1]
  have tr : 0 < (r:ℝ)+1 := by positivity
  have lg := Real.log_le_log tr ub
  rw [log_mul bp.ne' xp.ne'] at lg
  have lu : 1+log ((r:ℝ)+1) ≤ (1+log b)*(1+log x) := by
    nlinarith [mul_nonneg (log_nonneg b1) (log_nonneg x1)]
  have power : (K:ℝ)*x^s = (K:ℝ)^(1+(D:ℝ)/4)*G^s*ε^(-(D:ℝ)/2) := by
    rw [show -(D:ℝ)/2 = -s by dsimp [s]; ring,Real.rpow_neg hε.le,show x = G*sqrt K/ε from rfl,
      Real.div_rpow (mul_nonneg gp.le (sqrt_nonneg _)) hε.le,Real.mul_rpow gp.le (sqrt_nonneg _),
      Real.sqrt_eq_rpow,← Real.rpow_mul kp.le,Real.rpow_add kp,Real.rpow_one,
      show (1/2:ℝ)*s = (D:ℝ)/4 by dsimp [s]; ring]
    ring
  calc _ ≤ (K:ℝ)*(b*x)^s*((1+log b)*(1+log x)) := by
         have nonneg : 0 ≤ 1+log ((r:ℝ)+1) := by
           linarith [log_nonneg (show 1 ≤ (r:ℝ)+1 by linarith [(Nat.cast_nonneg r : 0 ≤ (r:ℝ))])]
         exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow tr.le ub
           (by positivity)) (Nat.cast_nonneg _)) lu nonneg (by positivity)
       _ = (b^s*(1+log b))*((K:ℝ)*x^s)*(1+log x) := by rw [Real.mul_rpow bp.le xp.le]; ring
       _ = _ := by rw [power]; ring

end Camel.SharpCount
