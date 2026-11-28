module

public import CamelVerify.Learning
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Complex.Exponential

/-! Relative concentration of centered excess loss for whole, independent training clusters. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Camel.ClusterConcentration

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem exp_tail (P : Measure Ω) [IsProbabilityMeasure P] {B : ℕ}
    (Y : Ω → ℝ) (hY : MemLp Y 2 P) (h₀ : ∫ w, Y w ∂P = 0)
    (hb : ∀ᵐ w ∂P, |Y w| ≤ 1) {v : ℝ} (hv : ∫ w, (Y w) ^ 2 ∂P ≤ v) (t : ℝ) :
    (Measure.pi (fun _ : Fin B ↦ P)).real
      {s | (B : ℝ) * v + t < ∑ i, Y (s i)} ≤ exp (-t) := by
  let M (w : Ω) := exp (Y w)
  have hM : Integrable M P := (integrable_const (exp 1)).mono' (by
    exact continuous_exp.comp_aestronglyMeasurable hY.aestronglyMeasurable) (by
    filter_upwards [hb] with w hw
    simpa [M, abs_of_pos, Real.norm_eq_abs] using exp_le_exp.mpr (abs_le.mp hw).2)
  have hY' := hY.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have mgf : ∫ w, M w ∂P ≤ exp v := by
    have h := integral_mono_ae hM (((integrable_const (1 : ℝ)).add hY').add hY.integrable_sq) (by
      filter_upwards [hb] with w hw
      change exp (Y w) ≤ 1 + Y w + (Y w) ^ 2
      linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le hw)).2])
    calc _ ≤ ∫ w, 1 + Y w + (Y w) ^ 2 ∂P := h
         _ = 1 + ∫ w, (Y w) ^ 2 ∂P := by
           have hsum : Integrable (fun w ↦ 1 + Y w) P := (integrable_const (1:ℝ)).add hY'
           rw [integral_add hsum hY.integrable_sq,
             integral_add (integrable_const _) hY', h₀]
           simp
         _ ≤ exp v := by linarith [add_one_le_exp v]
  let ν := Measure.pi (fun _ : Fin B ↦ P)
  let F (s : Fin B → Ω) := ∏ i, M (s i)
  have F₀ (s : Fin B → Ω) : 0 ≤ F s := Finset.prod_nonneg fun _ _ ↦ (exp_pos _).le
  have FI : Integrable F ν := Integrable.fintype_prod (fun _ : Fin B ↦ hM)
  have mass : ∫ s, F s ∂ν ≤ exp ((B : ℝ) * v) := by
    change ∫ s, (∏ i, M (s i)) ∂Measure.pi (fun _ : Fin B ↦ P) ≤ _
    rw [integral_fintype_prod_eq_prod (fun _ : Fin B ↦ M)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, exp_natCast_mul]
    exact pow_le_pow_left₀ (integral_nonneg fun _ ↦ (exp_pos _).le) mgf B
  let z := (B : ℝ) * v + t
  have hsub : {s : Fin B → Ω | z < ∑ i, Y (s i)} ⊆ {s | exp z ≤ F s} := by
    intro s hs
    change exp z ≤ ∏ i, exp (Y (s i))
    rw [← Real.exp_sum]
    exact exp_le_exp.mpr (le_of_lt hs)
  have h := (mul_meas_ge_le_integral_of_nonneg (ae_of_all ν F₀) FI (exp z)).trans mass
  have ht := (le_div_iff₀ (exp_pos z)).mpr (by linarith only [h] :
    ν.real {s | exp z ≤ F s} * exp z ≤ exp ((B : ℝ) * v))
  apply (measureReal_mono (μ := ν) hsub).trans
  apply ht.trans_eq
  rw [← exp_sub]
  congr 1
  dsimp [z]
  ring

private theorem abs_tail (P : Measure Ω) [IsProbabilityMeasure P] {B : ℕ}
    (Y : Ω → ℝ) (hY : MemLp Y 2 P) (h₀ : ∫ w, Y w ∂P = 0)
    (hb : ∀ᵐ w ∂P, |Y w| ≤ 1) {v : ℝ} (hv : ∫ w, (Y w) ^ 2 ∂P ≤ v) (t : ℝ) :
    (Measure.pi (fun _ : Fin B ↦ P)).real
      {s | (B : ℝ) * v + t < |∑ i, Y (s i)|} ≤ 2 * exp (-t) := by
  let ν := Measure.pi (fun _ : Fin B ↦ P)
  let z := (B : ℝ) * v + t
  have pos := exp_tail (B := B) P Y hY h₀ hb hv t
  have neg := exp_tail (B := B) P (fun w ↦ -Y w) hY.neg (by rw [integral_neg, h₀, neg_zero])
    (by simpa only [abs_neg] using hb) (by simpa only [neg_sq] using hv) t
  have hs : {s : Fin B → Ω | z < |∑ i, Y (s i)|} ⊆
      {s | z < ∑ i, Y (s i)} ∪ {s | z < ∑ i, -Y (s i)} := by
    intro s h
    simpa only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib, lt_abs] using h
  apply (measureReal_mono (μ := ν) hs).trans
  exact (measureReal_union_le _ _).trans ((add_le_add pos neg).trans_eq (by ring))

/-- The paper's relative Bernstein bound with its constant 16, including the zero-envelope
case. P is the law of one entire cluster. No dependence condition inside a cluster occurs. -/
theorem fixed_rule (P : Measure Ω) [IsProbabilityMeasure P] {B : ℕ} (hB : 0 < B)
    (G : Ω → ℝ) (hG : MemLp G 2 P) {v γ : ℝ} (hv : 0 ≤ v)
    (hg : 0 < γ) (hg' : γ ≤ 1) (t : ℝ)
    (hm : 0 ≤ ∫ w, G w ∂P) (h₂ : ∫ w, (G w) ^ 2 ∂P ≤ 16 * v * ∫ w, G w ∂P)
    (hbound : ∀ᵐ w ∂P, |G w - ∫ u, G u ∂P| ≤ 12 * v) :
    let μ := ∫ w, G w ∂P
    (Measure.pi (fun _ : Fin B ↦ P)).real {s |
      γ * μ + 16 * v * t / (γ * B) < |(∑ i, G (s i)) / B - μ|} ≤ 2 * exp (-t) := by
  let μ := ∫ w, G w ∂P
  let ν := Measure.pi (fun _ : Fin B ↦ P)
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  change ν.real {s | γ * μ + 16 * v * t / (γ * B) < |(∑ i, G (s i)) / B - μ|} ≤ _
  rcases hv.eq_or_lt with hv|hv
  · subst v
    have hc (i : Fin B) : ∀ᵐ s ∂ν, G (s i) = μ := by
      have h : ∀ᵐ w ∂P, G w = μ := by
        filter_upwards [hbound] with w hw
        exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hw))
      exact (measurePreserving_eval (fun _ : Fin B ↦ P) i).quasiMeasurePreserving.ae h
    have all := ae_all_iff.mpr hc
    have hz : ν {s | γ * μ + 16 * 0 * t / (γ * B) < |(∑ i, G (s i)) / B - μ|} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [all] with s hs
      simpa [hs, hB'.ne'] using (mul_nonneg hg.le hm : 0 ≤ γ * μ)
    rw [measureReal_def, hz, ENNReal.toReal_zero]
    positivity
  let θ := γ / (16 * v)
  let Y (w : Ω) := θ * (G w - μ)
  have θpos : 0 < θ := div_pos hg (by positivity)
  have θv : θ * (16 * v) = γ := div_mul_cancel₀ _ (by positivity)
  have hi : MemLp Y 2 P := (hG.sub (memLp_const _)).const_mul θ
  have h₀ : ∫ w, Y w ∂P = 0 := by
    change ∫ w, θ * (G w - μ) ∂P = 0
    rw [integral_const_mul, integral_sub (hG.integrable (by norm_num)) (integrable_const μ)]
    simp [μ]
  have hb : ∀ᵐ w ∂P, |Y w| ≤ 1 := by
    filter_upwards [hbound] with w hw
    change |θ * (G w - μ)| ≤ 1
    rw [abs_mul, abs_of_pos θpos]
    calc _ ≤ θ * (12 * v) := mul_le_mul_of_nonneg_left hw θpos.le
         _ ≤ θ * (16 * v) := by gcongr; norm_num
         _ ≤ _ := θv.trans_le hg'
  have hvar : ∫ w, (G w - μ)^2 ∂P ≤ 16*v*μ := by
    rw [← variance_eq_integral hG.aemeasurable]
    exact (variance_le_expectation_sq hG.aestronglyMeasurable).trans h₂
  have hy : ∫ w, (Y w) ^ 2 ∂P ≤ θ * γ * μ := by
    simp only [Y, mul_pow, integral_const_mul]
    calc _ ≤ θ^2 * (16*v*μ) := mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
         _ = _ := by linear_combination θ * μ * θv
  apply (measureReal_mono (μ := ν) (s₂ := {s | (B:ℝ) * (θ*γ*μ) + t < |∑ i, Y (s i)|}) ?_).trans
    (abs_tail P Y hi h₀ hb hy t)
  intro s hs
  change (B:ℝ) * (θ*γ*μ) + t < |∑ i, Y (s i)|
  have hsum : (∑ i, Y (s i)) = ((B:ℝ)*θ) * ((∑ i, G (s i)) / B - μ) := by
    simp [Y, ← Finset.mul_sum, Finset.sum_sub_distrib, field]
  rw [hsum, abs_mul, abs_of_pos (mul_pos hB' θpos)]
  have hr : ((B:ℝ)*θ) * (γ*μ + 16*v*t/(γ*B)) = (B:ℝ)*(θ*γ*μ) + t := by
    dsimp [θ]
    field_simp
  rw [← hr]
  exact mul_lt_mul_of_pos_left hs (mul_pos hB' θpos)
  

/-- Union bound at the manuscript's internal-net cardinality and confidence level. -/
theorem finite_net {I : Type*} [Fintype I] [Nonempty I] (P : Measure Ω) [IsProbabilityMeasure P]
    {B : ℕ} (hB : 0 < B) (G : I → Ω → ℝ) (hG : ∀ i, MemLp (G i) 2 P)
    {v γ δ : ℝ} (hv : 0 ≤ v) (hg : 0 < γ) (hg' : γ ≤ 1) (hδ : 0 < δ)
    (hm : ∀ i, 0 ≤ ∫ w, G i w ∂P)
    (h₂ : ∀ i, ∫ w, (G i w) ^ 2 ∂P ≤ 16 * v * ∫ w, G i w ∂P)
    (hb : ∀ i, ∀ᵐ w ∂P, |G i w - ∫ u, G i u ∂P| ≤ 12 * v) :
    let t := log (2 * Fintype.card I / δ)
    (Measure.pi (fun _ : Fin B ↦ P)).real {s | ∃ i, γ * (∫ w, G i w ∂P) +
      16 * v * t / (γ * B) < |(∑ j, G i (s j)) / B - ∫ w, G i w ∂P|} ≤ δ := by
  intro t
  let E (i : I) : Set (Fin B → Ω) := {s | γ * (∫ w, G i w ∂P) +
    16*v*t/(γ*B) < |(∑ j, G i (s j))/B - ∫ w, G i w ∂P|}
  let ν := Measure.pi (fun _ : Fin B ↦ P)
  have hN : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  change ν.real {s | ∃ i, s ∈ E i} ≤ δ
  rw [show {s | ∃ i, s ∈ E i} = ⋃ i, E i by ext; simp]
  apply (measureReal_iUnion_fintype_le (μ := ν) E).trans
  calc _ ≤ ∑ _ : I, 2 * exp (-t) := Finset.sum_le_sum fun i _ ↦
          fixed_rule P hB (G i) (hG i) hv hg hg' t (hm i) (h₂ i) (hb i)
       _ = δ := by
          simp [t, Real.exp_neg, Real.exp_log (by positivity : 0 < 2 * (Fintype.card I : ℝ) / δ),
            field]

noncomputable def avg {n : ℕ} (u : Fin n → ℝ) := (∑ i, u i) / n

private theorem avg_mono {n : ℕ} {u v : Fin n → ℝ} (h : ∀ i, u i ≤ v i) : avg u ≤ avg v :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ h i) (Nat.cast_nonneg _)

private theorem avg_const {n : ℕ} (hn : 0 < n) (c : ℝ) : avg (fun _ : Fin n ↦ c) = c := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [avg, h, field]

private theorem avg_abs {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ} {C : ℝ} (h : ∀ i, |u i| ≤ C) :
    |avg u| ≤ C := abs_le.mpr ⟨(avg_const hn (-C)).symm.trans_le
      (avg_mono fun i ↦ (abs_le.mp (h i)).1),
    (avg_mono fun i ↦ (abs_le.mp (h i)).2).trans_eq (avg_const hn C)⟩

noncomputable def excess {Q : ℕ} (pred oracle label : Ω → Fin Q → ℝ) (w : Ω) : ℝ :=
  avg fun i ↦ (pred w i - label w i)^2 - (oracle w i - label w i)^2

noncomputable def differenceSq {Q : ℕ} (pred oracle : Ω → Fin Q → ℝ) (w : Ω) : ℝ :=
  avg fun i ↦ (pred w i - oracle w i)^2

/-- The moment hypotheses used in concentration follow from the bounded predictions and
label, Jensen within a cluster, and the population normal equation. -/
theorem loss_moments (P : Measure Ω) [IsProbabilityMeasure P] {Q : ℕ} (hQ : 0 < Q)
    (p o y : Ω → Fin Q → ℝ) (mp : ∀ i, Measurable (p · i)) (mo : ∀ i, Measurable (o · i))
    (my : ∀ i, Measurable (y · i)) {H : ℝ}
    (bounds : ∀ᵐ w ∂P, ∀ i, |p w i| ≤ H ∧ |o w i| ≤ H ∧ |y w i| ≤ H)
    (normal : ∫ w, excess p o y w ∂P = ∫ w, differenceSq p o w ∂P) :
    let G := excess p o y
    MemLp G 2 P ∧ 0 ≤ (∫ w, G w ∂P) ∧
    (∫ w, (G w) ^ 2 ∂P) ≤ 16 * H^2 * (∫ w, G w ∂P) ∧
    ∀ᵐ w ∂P, |G w - ∫ u, G u ∂P| ≤ 12 * H^2 := by
  let G := excess p o y
  have mG : Measurable G := by unfold G excess avg; fun_prop
  have mD : Measurable (differenceSq p o) := by unfold differenceSq avg; fun_prop
  have pair {x z : ℝ} (hx : |x| ≤ H) (hz : |z| ≤ H) : (x-z)^2 ≤ 4*H^2 := by
    have hab := abs_sub_le x 0 z
    have ht : |x-z| ≤ 2*H := by simpa using hab.trans (by simpa using add_le_add hx hz :
      |x-0| + |0-z| ≤ H+H) |>.trans_eq (by ring)
    nlinarith [sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2]
  have gBound : ∀ᵐ w ∂P, |G w| ≤ 4*H^2 := by
    filter_upwards [bounds] with w hw
    apply avg_abs hQ
    intro i
    obtain ⟨hp, ho, hy⟩ := hw i
    apply abs_le.mpr
    constructor <;> linarith [pair hp hy, pair ho hy, sq_nonneg (p w i - y w i),
      sq_nonneg (o w i - y w i)]
  have dPos (w : Ω) : 0 ≤ differenceSq p o w :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  have dBound : ∀ᵐ w ∂P, |differenceSq p o w| ≤ 4*H^2 := by
    filter_upwards [bounds] with w hw
    rw [abs_of_nonneg (dPos w)]
    exact (avg_mono fun i ↦ pair (hw i).1 (hw i).2.1).trans_eq (avg_const hQ _)
  have hG : MemLp G 2 P := MemLp.of_bound mG.aestronglyMeasurable _ gBound
  have hD : MemLp (differenceSq p o) 2 P := MemLp.of_bound mD.aestronglyMeasurable _ dBound
  have he : 0 ≤ ∫ w, G w ∂P := normal.trans_ge (integral_nonneg dPos)
  have hgInt := hG.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hg₁ : (∫ w, G w ∂P) ≤ 4*H^2 := by
    have h := integral_mono_ae hgInt (integrable_const (4*H^2))
      (gBound.mono fun w hw ↦ (le_abs_self _).trans hw)
    simpa using h
  refine ⟨hG, he, ?_, ?_⟩
  · have h : ∀ᵐ w ∂P, (G w) ^ 2 ≤ 16*H^2 * differenceSq p o w := by
      filter_upwards [bounds] with w hw
      have jensen := Learning.cluster_square hQ
        (fun i ↦ (p w i - y w i)^2 - (o w i - y w i)^2)
      apply jensen.trans
      change avg _ ≤ 16*H^2 * avg _
      rw [show 16*H^2 * avg (fun i ↦ (p w i - o w i)^2) =
        avg (fun i ↦ 16*H^2 * (p w i - o w i)^2) by
          unfold avg
          rw [← mul_div_assoc, Finset.mul_sum]]
      exact avg_mono fun i ↦ Learning.excess_loss_second_moment_pointwise
        (hw i).1 (hw i).2.1 (hw i).2.2
    calc _ ≤ ∫ w, 16*H^2 * differenceSq p o w ∂P :=
            integral_mono_ae hG.integrable_sq ((hD.integrable (by norm_num)).const_mul _) h
         _ = _ := by rw [integral_const_mul, ← normal]
  · filter_upwards [gBound] with w hw
    change |G w - ∫ u, G u ∂P| ≤ _
    have h := abs_sub_le (G w) 0 (∫ u, G u ∂P)
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg he] at h
    linarith [sq_nonneg H]


private theorem avg_sub {n : ℕ} (u v : Fin n → ℝ) :
    avg (fun i ↦ u i - v i) = avg u - avg v := by simp [avg, Finset.sum_sub_distrib, sub_div]

/-- The empirical risk averages the squared pair losses first within each cluster. -/
noncomputable def empiricalLoss {B Q : ℕ} (p y : Ω → Fin Q → ℝ) (s : Fin B → Ω) :=
  avg fun j ↦ avg fun i ↦ (p (s j) i - y (s j) i)^2

omit [MeasurableSpace Ω] in
private theorem excess_net {Q : ℕ} (hq : 0 < Q) (p p' o y : Ω → Fin Q → ℝ)
    {H r : ℝ} (hH : 0 ≤ H) (w : Ω) (bound : ∀ i, |p w i| ≤ H ∧ |p' w i| ≤ H ∧ |y w i| ≤ H)
    (near : ∀ i, |p w i - p' w i| ≤ r) :
    |excess p o y w - excess p' o y w| ≤ 4 * H * r := by
  unfold excess
  rw [← avg_sub]
  apply avg_abs hq
  intro i
  obtain ⟨hp, hp', hy⟩ := bound i
  have hfac : |p w i + p' w i - 2*y w i| ≤ 4*H := by
    rw [abs_le] at hp hp' hy ⊢
    constructor <;> linarith [hp.1, hp.2, hp'.1, hp'.2, hy.1, hy.2]
  rw [show ((p w i - y w i)^2 - (o w i - y w i)^2) -
        ((p' w i - y w i)^2 - (o w i - y w i)^2) =
        (p w i - p' w i) * (p w i + p' w i - 2*y w i) by ring, abs_mul, mul_comm]
  exact mul_le_mul hfac (near i) (abs_nonneg _) (by positivity)

/-- The complete finite-net ERM comparison for a cluster law with the population normal
equations and spectral risk bounds. R is the population squared coefficient error.
Any given internal net may be used, in particular a minimum-cardinality one. -/
theorem clustered_oracle {F I : Type*} [Nonempty F] [Fintype I] [Nonempty I]
    (P : Measure Ω) [IsProbabilityMeasure P] {B Q : ℕ} (hB : 0 < B) (hQ : 0 < Q)
    (p : F → Ω → Fin Q → ℝ) (o y : Ω → Fin Q → ℝ) (R : F → ℝ)
    (mp : ∀ f i, Measurable (p f · i)) (mo : ∀ i, Measurable (o · i))
    (my : ∀ i, Measurable (y · i)) {H : ℝ} (hH : 0 ≤ H)
    (bound : ∀ f w i, |p f w i| ≤ H ∧ |o w i| ≤ H ∧ |y w i| ≤ H)
    (normal : ∀ f, ∫ w, excess (p f) o y w ∂P = ∫ w, differenceSq (p f) o w ∂P)
    {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) (gram : ∀ f,
      l * R f ≤ (∫ w, excess (p f) o y w ∂P) ∧ (∫ w, excess (p f) o y w ∂P) ≤ u * R f)
    (center : I → F) (cover : ∀ f, ∃ k, ∀ w i, |p f w i - p (center k) w i| ≤ H / B)
    (fit : (Fin B → Ω) → F) (erm : ∀ s f, empiricalLoss (p (fit s)) y s ≤ empiricalLoss (p f) y s)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi (fun _ : Fin B ↦ P)).real {s |
      3 * (u/l) * (⨅ f, R f) + (128*H^2/(l*B)) * log (2*Fintype.card I/δ) +
        48*H^2/(l*B) < R (fit s)} ≤ δ := by
  let G (f : F) := excess (p f) o y
  let μ (f : F) := ∫ w, G f w ∂P
  let emp (f : F) (s : Fin B → Ω) := avg fun j ↦ G f (s j)
  let t := log (2 * Fintype.card I / δ)
  let ν := Measure.pi (fun _ : Fin B ↦ P)
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hu : 0 < u := hl.trans_le hlu
  have moments (f : F) := loss_moments P hQ (p f) o y (mp f) mo my
    (ae_of_all P (bound f)) (normal f)
  let E := {s | ∃ k, (1/2:ℝ) * μ (center k) + 16*H^2*t/((1/2:ℝ)*B) <
    |emp (center k) s - μ (center k)|}
  have hE : ν.real E ≤ δ := finite_net P hB (fun k ↦ G (center k)) (fun k ↦ (moments _).1)
    (sq_nonneg H) (by norm_num) (by norm_num) hδ (fun k ↦ (moments _).2.1)
    (fun k ↦ (moments _).2.2.1) (fun k ↦ (moments _).2.2.2)
  apply (measureReal_mono (μ := ν) (s₂ := E) ?_).trans hE
  intro s hs
  by_contra outside
  have uniform (f : F) : |emp f s - μ f| ≤ μ f / 2 + 32*H^2*t/B + 12*H^2/B := by
    obtain ⟨k, hk⟩ := cover f
    have point (w : Ω) : |G f w - G (center k) w| ≤ 4*H*(H/B) := excess_net hQ _ _ o y hH w
      (fun i ↦ ⟨(bound f w i).1, (bound (center k) w i).1, (bound f w i).2.2⟩) (hk w)
    have he : |emp f s - emp (center k) s| ≤ 4*H*(H/B) := by
      unfold emp
      rw [← avg_sub]
      exact avg_abs hB fun j ↦ point (s j)
    have hm : |μ f - μ (center k)| ≤ 4*H*(H/B) := by
      have h := (moments f).1.integrable (by norm_num : (1 : ENNReal) ≤ 2)
      have h' := (moments (center k)).1.integrable (by norm_num : (1 : ENNReal) ≤ 2)
      change |(∫ w, G f w ∂P) - ∫ w, G (center k) w ∂P| ≤ _
      rw [← integral_sub h h']
      rw [← Real.norm_eq_abs]
      apply (norm_integral_le_integral_norm (μ := P) (fun w ↦ G f w - G (center k) w)).trans
      exact (integral_mono (h.sub h').norm (integrable_const _) point).trans_eq (by simp)
    have hn : |emp (center k) s - μ (center k)| ≤ (1/2:ℝ)*μ (center k) +
        16*H^2*t/((1/2:ℝ)*B) := le_of_not_gt (fun h ↦ outside ⟨k, h⟩)
    apply (Learning.net_extension hH (div_nonneg hH hBr.le) (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num) he hm hn).trans_eq
    ring
  have emp_eq (f : F) : emp f s = empiricalLoss (p f) y s - empiricalLoss o y s := by
    unfold emp G empiricalLoss excess
    simp only [avg_sub]
  have per (f : F) := Learning.clustered_erm_constants (uniform (fit s)) (uniform f)
    (by simpa only [emp_eq, sub_le_sub_iff_right] using erm s f)
  let pen := 128*H^2*t/B + 48*H^2/B
  have lower : (l*R (fit s) - pen)/(3*u) ≤ ⨅ f, R f := by
    apply le_ciInf
    intro f
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp [pen]
    linarith [(gram (fit s)).1, (gram f).2, per f]
  have hfin := (div_le_iff₀ (by positivity)).mp lower
  have hfit : R (fit s) ≤ (3*u*(⨅ f, R f) + pen) / l := by
    apply (le_div_iff₀ hl).mpr
    linarith only [hfin]
  apply (not_lt_of_ge (hfit.trans_eq _) hs)
  dsimp [pen, t]
  ring

end Camel.ClusterConcentration
