import Mathlib

/-!
# Zero-inflated Hurdle DAGs: a non-identifiable Markov-equivalent pair

Counterexample to Theorem 10 / Corollary 11 of Yu–Drton–Shojaie (CLeaR 2023, arXiv 2004.04150).
G : z → t → s and G' : s → t → z give the same joint density (`ZI.joint_eq`), for any number
of extra leaves under t (`ZI.joint_eq_leaves`). All conditionals are Hurdle laws with polynomial
log-odds and means, normalised w.r.t. δ₀ + Lebesgue. `ZI.not_two_gaussian`: given z ≠ 0, z is a
single Gaussian, not a two-component mixture. `ZI.marginal_dependence`: z and s are dependent.
-/
open Real MeasureTheory ProbabilityTheory

open NNReal

namespace ZIB

/-- growth of k·exp(a x² + b x) -/
lemma big (k a b : ℝ) (hk : 0 < k) (h : ¬ (a ≤ 0 ∧ (a = 0 → b = 0))) :
    ∃ x, 1 < k * Real.exp (a * x ^ 2 + b * x) := by
  set L := |Real.log k| + 1 with hL
  have hL1 : 0 < L := by positivity
  have key : ∀ x, L ≤ a * x ^ 2 + b * x → 1 < k * Real.exp (a * x ^ 2 + b * x) := by
    intro x hx
    have h1 : Real.exp (-Real.log k) < Real.exp (a * x ^ 2 + b * x) := by
      apply Real.exp_lt_exp.mpr
      have := neg_abs_le (Real.log k)
      linarith [le_abs_self (-Real.log k), abs_neg (Real.log k)]
    rw [Real.exp_neg, Real.exp_log hk] at h1
    have := (inv_lt_iff_one_lt_mul₀' hk).mp h1
    linarith
  by_cases ha : 0 < a
  · refine ⟨(|b| + L) / a + 1, key _ ?_⟩
    set x := (|b| + L) / a + 1
    have hx1 : 1 ≤ x := by
      have : 0 ≤ (|b| + L) / a := by positivity
      linarith
    have hax : |b| + L ≤ a * x := by
      have : a * x = |b| + L + a := by simp only [x]; field_simp
      linarith
    have : L ≤ a * x + b := by linarith [neg_abs_le b]
    nlinarith
  · have ha0 : a = 0 := by
      by_contra hne; apply h; refine ⟨not_lt.mp ha, fun h' => absurd h' hne⟩
    have hb : b ≠ 0 := by intro hb; exact h ⟨ha0.le, fun _ => hb⟩
    refine ⟨L / b, key _ ?_⟩
    rw [ha0]; field_simp; rw [mul_zero, zero_add, div_self (pow_ne_zero 2 hb)]

lemma small (k a b : ℝ) (hk : 0 < k) (ha : a < 0) :
    ∃ X, ∀ x, X ≤ x → k * Real.exp (a * x ^ 2 + b * x) ≤ k * Real.exp (-(|Real.log k| + 1)) := by
  set L := |Real.log k| + 1
  have hL : 0 < L := by positivity
  refine ⟨(|b| + L) / (-a) + 1, fun x hX => ?_⟩
  have hx1 : 1 ≤ x := by
    have : 0 ≤ (|b| + L) / (-a) := div_nonneg (by positivity) (by linarith)
    linarith
  have hax : |b| + L ≤ (-a) * x := by
    have hna : -a ≠ 0 := by linarith
    have h2 : (-a) * ((|b| + L) / (-a) + 1) = |b| + L + (-a) := by
      rw [mul_add, mul_div_cancel₀ _ hna]; ring
    nlinarith
  have h3 : a * x + b ≤ -L := by linarith [le_abs_self b]
  have : a * x ^ 2 + b * x ≤ -L := by
    calc a * x ^ 2 + b * x = x * (a * x + b) := by ring
      _ ≤ x * (-L) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ ≤ -L := by nlinarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr this) hk.le

lemma tiny (k : ℝ) (hk : 0 < k) : k * Real.exp (-(|Real.log k| + 1)) < 1/2 := by
  have h1 : Real.exp (-(|Real.log k| + 1)) ≤ Real.exp (-Real.log k - 1) :=
    Real.exp_le_exp.mpr (by linarith [le_abs_self (Real.log k)])
  have h2 : Real.exp (-Real.log k - 1) = k⁻¹ * Real.exp (-1) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hk]
  have h3 : Real.exp (-1) < 1/2 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg]; rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num; linarith
  calc k * Real.exp (-(|Real.log k| + 1)) ≤ k * (k⁻¹ * Real.exp (-1)) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hk.le
    _ = Real.exp (-1) := by field_simp
    _ < 1/2 := h3

/-- ratio of a Gaussian density to the standard one -/
lemma ratio (c μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    c * gaussianPDFReal μ v x = gaussianPDFReal 0 1 x *
      ((c * (Real.sqrt (2 * π * v))⁻¹ * Real.sqrt (2 * π) * Real.exp (-μ ^ 2 / (2 * v))) *
        Real.exp ((1/2 - 1/(2 * v)) * x ^ 2 + (μ / v) * x)) := by
  have hv' : (0:ℝ) < v := by positivity
  simp only [gaussianPDFReal, NNReal.coe_one]
  have hs : Real.sqrt (2 * π * 1) ≠ 0 := by positivity
  have e : Real.exp (-(x - μ) ^ 2 / (2 * v)) = Real.exp (-(x - 0) ^ 2 / (2 * 1)) *
      (Real.exp (-μ ^ 2 / (2 * v)) * Real.exp ((1/2 - 1/(2 * v)) * x ^ 2 + (μ / v) * x)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  rw [e]
  have : Real.sqrt (2 * π * 1) = Real.sqrt (2 * π) := by simp
  rw [this]
  field_simp

lemma coef_pos (c μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hc : 0 < c) :
    0 < c * (Real.sqrt (2 * π * v))⁻¹ * Real.sqrt (2 * π) * Real.exp (-μ ^ 2 / (2 * v)) := by
  have hv' : (0:ℝ) < v := by positivity
  have : 0 < Real.sqrt (2 * π * v) := Real.sqrt_pos.mpr (by positivity)
  have : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  positivity

lemma exists_ne (a b : ℝ) (ha : a ≠ 0) : ∃ x : ℝ, a * x ^ 2 + b * x ≠ 0 := by
  by_contra h; push Not at h
  have h1 := h 1; have h2 := h (-1)
  apply ha; linarith

/-- A single standard Gaussian density is not a mixture, with positive weights,
of two distinct Gaussian densities. -/
theorem not_two_mixture (c1 c2 μ1 μ2 : ℝ) (v1 v2 : ℝ≥0) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hd : (μ1, v1) ≠ (μ2, v2)) :
    ¬ ∀ x, gaussianPDFReal 0 1 x = c1 * gaussianPDFReal μ1 v1 x + c2 * gaussianPDFReal μ2 v2 x := by
  intro H
  set k1 := c1 * (Real.sqrt (2 * π * v1))⁻¹ * Real.sqrt (2 * π) * Real.exp (-μ1 ^ 2 / (2 * v1))
  set k2 := c2 * (Real.sqrt (2 * π * v2))⁻¹ * Real.sqrt (2 * π) * Real.exp (-μ2 ^ 2 / (2 * v2))
  set a1 : ℝ := 1/2 - 1/(2 * v1); set b1 : ℝ := μ1 / v1
  set a2 : ℝ := 1/2 - 1/(2 * v2); set b2 : ℝ := μ2 / v2
  have hk1 : 0 < k1 := coef_pos _ _ _ hv1 hc1
  have hk2 : 0 < k2 := coef_pos _ _ _ hv2 hc2
  have hsum : ∀ x, k1 * Real.exp (a1 * x ^ 2 + b1 * x) + k2 * Real.exp (a2 * x ^ 2 + b2 * x) = 1 := by
    intro x
    have h := H x
    rw [ratio c1 μ1 v1 hv1, ratio c2 μ2 v2 hv2] at h
    have hp : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos _ _ _ one_ne_zero
    have : gaussianPDFReal 0 1 x * (k1 * Real.exp (a1 * x ^ 2 + b1 * x) +
        k2 * Real.exp (a2 * x ^ 2 + b2 * x) - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  have le1 : ∀ x, k1 * Real.exp (a1 * x ^ 2 + b1 * x) ≤ 1 := fun x => by
    have := hsum x; have : 0 < k2 * Real.exp (a2 * x ^ 2 + b2 * x) := by positivity
    linarith
  have le2 : ∀ x, k2 * Real.exp (a2 * x ^ 2 + b2 * x) ≤ 1 := fun x => by
    have := hsum x; have : 0 < k1 * Real.exp (a1 * x ^ 2 + b1 * x) := by positivity
    linarith
  have A1 : a1 ≤ 0 ∧ (a1 = 0 → b1 = 0) := by
    by_contra h; obtain ⟨x, hx⟩ := big k1 a1 b1 hk1 h; linarith [le1 x]
  have A2 : a2 ≤ 0 ∧ (a2 = 0 → b2 = 0) := by
    by_contra h; obtain ⟨x, hx⟩ := big k2 a2 b2 hk2 h; linarith [le2 x]
  -- a = 0 and b = 0 force (μ, v) = (0, 1)
  have std : ∀ (μ : ℝ) (v : ℝ≥0), v ≠ 0 → 1/2 - 1/(2 * (v:ℝ)) = 0 → μ / v = 0 → μ = 0 ∧ v = 1 := by
    intro μ v hv ha hb
    have hv' : (0:ℝ) < v := by positivity
    have hv1 : (v:ℝ) = 1 := by field_simp at ha; linarith
    refine ⟨?_, by exact_mod_cast hv1⟩
    rw [hv1, div_one] at hb; exact hb
  -- non-constancy of a strictly concave exponent
  have nonconst : ∀ (k a b : ℝ), 0 < k → a ≠ 0 →
      ∃ x, k * Real.exp (a * x ^ 2 + b * x) ≠ k * Real.exp (a * 0 ^ 2 + b * 0) := by
    intro k a b hk ha
    obtain ⟨x, hx⟩ := exists_ne a b ha
    refine ⟨x, fun h => hx ?_⟩
    have := mul_left_cancel₀ hk.ne' h
    have := Real.exp_injective this
    simpa using this
  rcases A1.1.lt_or_eq with h1 | h1 <;> rcases A2.1.lt_or_eq with h2 | h2
  · -- both decay
    obtain ⟨X1, hX1⟩ := small k1 a1 b1 hk1 h1
    obtain ⟨X2, hX2⟩ := small k2 a2 b2 hk2 h2
    have e1 := hX1 (max X1 X2) (le_max_left _ _)
    have e2 := hX2 (max X1 X2) (le_max_right _ _)
    have := hsum (max X1 X2)
    linarith [tiny k1 hk1, tiny k2 hk2]
  · -- second constant, first not
    have hb2 := A2.2 h2
    obtain ⟨x, hx⟩ := nonconst k1 a1 b1 hk1 h1.ne
    apply hx
    have s1 := hsum x; have s0 := hsum 0
    rw [h2, hb2] at s1 s0
    simp only [zero_mul, add_zero, mul_zero] at s1 s0 ⊢
    linarith
  · have hb1 := A1.2 h1
    obtain ⟨x, hx⟩ := nonconst k2 a2 b2 hk2 h2.ne
    apply hx
    have s1 := hsum x; have s0 := hsum 0
    rw [h1, hb1] at s1 s0
    simp only [zero_mul, add_zero, mul_zero] at s1 s0 ⊢
    linarith
  · obtain ⟨hm1, hw1⟩ := std μ1 v1 hv1 h1 (A1.2 h1)
    obtain ⟨hm2, hw2⟩ := std μ2 v2 hv2 h2 (A2.2 h2)
    exact hd (by rw [hm1, hw1, hm2, hw2])

end ZIB

namespace ZI

noncomputable section

/-- N(m,1) density. -/
def φ (m x : ℝ) : ℝ := gaussianPDFReal m 1 x
/-- logistic function -/
def σ (e : ℝ) : ℝ := 1 / (1 + Real.exp (-e))
/-- indicator of being nonzero -/
def ind (x : ℝ) : ℝ := if x = 0 then 0 else 1

/-- Hurdle conditional in moment parametrisation, variance 1, density w.r.t. δ₀ + Lebesgue. -/
def hurdle (p μ x : ℝ) : ℝ := if x = 0 then 1 - p else p * φ μ x

def root (x : ℝ) : ℝ := hurdle (σ 0) 0 x
def mid (t y : ℝ) : ℝ := hurdle (σ 0) (ind y) t
def leaf (x t : ℝ) : ℝ := hurdle (σ ((t - 1/2) * ind t)) 0 x

/-- density of G : z → t → s -/
def pG (z t s : ℝ) : ℝ := root z * mid t z * leaf s t
/-- density of G' : s → t → z -/
def pG' (z t s : ℝ) : ℝ := root s * mid t s * leaf z t

lemma σ0 : σ 0 = 1/2 := by simp [σ]; norm_num

lemma one_sub_σ (e : ℝ) : 1 - σ e = σ e * Real.exp (-e) := by
  unfold σ
  have h : (0:ℝ) < 1 + Real.exp (-e) := by positivity
  field_simp
  ring

lemma φ_ratio (t : ℝ) : φ 1 t = φ 0 t * Real.exp (t - 1/2) := by
  simp only [φ, gaussianPDFReal]
  have : Real.exp (-(t - 1) ^ 2 / (2 * ((1:NNReal):ℝ))) =
      Real.exp (-(t - 0) ^ 2 / (2 * ((1:NNReal):ℝ))) * Real.exp (t - 1/2) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

/-- Bayes identity behind the example. -/
lemma key (t : ℝ) : φ 1 t * (1 - σ (t - 1/2)) = φ 0 t * σ (t - 1/2) := by
  rw [one_sub_σ, φ_ratio]
  have : Real.exp (t - 1/2) * Real.exp (-(t - 1/2)) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (φ 0 t * σ (t - 1/2)) * this

/-- The two factorisations give the same joint density. -/
theorem joint_eq (z t s : ℝ) : pG z t s = pG' z t s := by
  have k := key t
  unfold pG pG' root mid leaf hurdle ind
  by_cases ht : t = 0
  · simp only [ht, ite_true, sub_zero, mul_zero]
    split_ifs <;> ring
  · simp only [ht, ite_false, mul_one, σ0]
    by_cases hz : z = 0 <;> by_cases hs : s = 0 <;> simp only [hz, hs, ite_true, ite_false]
    all_goals first
      | ring1
      | linear_combination (-(1/4) * φ 0 s) * k
      | linear_combination ((1/4) * φ 0 z) * k
      | linear_combination ((1/4) * φ 0 s) * k
      | linear_combination (-(1/4) * φ 0 z) * k


/-! ### Normalisation (densities w.r.t. δ₀ + Lebesgue) -/

lemma integral_φ (μ : ℝ) : ∫ x, φ μ x = 1 := by
  simp only [φ]; exact integral_gaussianPDFReal_eq_one μ one_ne_zero

lemma integrable_φ (μ : ℝ) : Integrable (φ μ) := integrable_gaussianPDFReal μ 1

lemma integral_hurdle (p μ : ℝ) : ∫ x, hurdle p μ x = p := by
  have h : (fun x => hurdle p μ x) =ᵐ[volume] fun x => p * φ μ x := by
    have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [this] with x hx
    simp [hurdle, hx]
  rw [integral_congr_ae h, integral_const_mul, integral_φ, mul_one]

theorem hurdle_normalised (p μ : ℝ) : hurdle p μ 0 + ∫ x, hurdle p μ x = 1 := by
  rw [integral_hurdle]; simp [hurdle]

theorem root_normalised : root 0 + ∫ x, root x = 1 := hurdle_normalised _ _
theorem mid_normalised (y : ℝ) : mid 0 y + ∫ t, mid t y = 1 := hurdle_normalised _ _
theorem leaf_normalised (t : ℝ) : leaf 0 t + ∫ x, leaf x t = 1 := hurdle_normalised _ _

lemma σ_pos (e : ℝ) : 0 < σ e := by unfold σ; positivity
lemma σ_lt_one (e : ℝ) : σ e < 1 := by
  unfold σ
  have : 0 < Real.exp (-e) := Real.exp_pos _
  rw [div_lt_one (by positivity)]; linarith

/-- Hurdle probabilities lie in (0,1), so each conditional is a genuine Hurdle law. -/
theorem probs_valid (e : ℝ) : 0 < σ e ∧ σ e < 1 := ⟨σ_pos e, σ_lt_one e⟩

/-! ### Hurdle-polynomial form -/

lemma logit_σ (e : ℝ) : Real.log (σ e / (1 - σ e)) = e := by
  rw [one_sub_σ]
  have h1 : σ e ≠ 0 := (σ_pos e).ne'
  rw [div_mul_eq_div_div, div_self h1, one_div, Real.log_inv, Real.log_exp, neg_neg]

/-- log-odds of a leaf given t is the Hurdle polynomial t·1_t − (1/2)·1_t. -/
theorem leaf_logit (t : ℝ) :
    Real.log (σ ((t - 1/2) * ind t) / (1 - σ ((t - 1/2) * ind t))) = t * ind t - 1/2 * ind t := by
  rw [logit_σ]; ring

/-- mean of t given its parent y is the Hurdle polynomial 1_y; log-odds is 0. -/
theorem mid_form (t y : ℝ) : mid t y = hurdle (σ 0) (ind y) t ∧
    Real.log (σ 0 / (1 - σ 0)) = 0 := ⟨rfl, by rw [logit_σ]⟩

/-! ### Hypotheses (i) and (ii) of Theorem 10 -/

/-- (i) for node t: its mean depends on the indicator of its parent. -/
theorem hyp_i : ind 0 ≠ ind 1 := by simp [ind]

/-- (ii) for the leaf: its log-odds depends on the value (not only the indicator) of t. -/
theorem hyp_ii : (1 - 1/2) * ind 1 ≠ (2 - 1/2) * ind (2:ℝ) := by
  norm_num [ind]

/-! ### Dependence facts used for faithfulness -/

/-- g(t) = P(leaf ≠ 0 | t) is not constant, even among nonzero t. -/
theorem g_nonconst : σ ((1 - 1/2) * ind 1) ≠ σ ((2 - 1/2) * ind (2:ℝ)) := by
  intro h
  have := congrArg (fun p => Real.log (p / (1 - p))) h
  simp only [logit_σ] at this
  exact hyp_ii this

lemma σ_sub_half_nonneg_iff (u : ℝ) : 0 ≤ σ u - 1/2 ↔ 0 ≤ u := by
  unfold σ
  have hp : (0:ℝ) < 1 + Real.exp (-u) := by positivity
  rw [sub_nonneg, le_div_iff₀ hp]
  constructor
  · intro h
    by_contra hu
    push Not at hu
    have : 1 < Real.exp (-u) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  · intro h
    have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith

lemma D_nonneg (t : ℝ) : 0 ≤ (φ 1 t - φ 0 t) * (σ (t - 1/2) - 1/2) := by
  rw [φ_ratio]
  have hφ : 0 < φ 0 t := by simp only [φ]; exact gaussianPDFReal_pos _ _ _ one_ne_zero
  rcases le_total 0 (t - 1/2) with h | h
  · apply mul_nonneg
    · have : 1 ≤ Real.exp (t - 1/2) := Real.one_le_exp_iff.mpr h
      nlinarith
    · exact (σ_sub_half_nonneg_iff _).mpr h
  · apply mul_nonneg_of_nonpos_of_nonpos
    · have : Real.exp (t - 1/2) ≤ 1 := Real.exp_le_one_iff.mpr h
      nlinarith
    · by_cases h' : t - 1/2 = 0
      · rw [h']; simp [σ0]
      · have : ¬ (0 ≤ σ (t - 1/2) - 1/2) := by
          rw [σ_sub_half_nonneg_iff]; intro h2; exact h' (le_antisymm h h2)
        linarith

lemma continuous_σ : Continuous σ :=
  continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    (fun x => (add_pos one_pos (Real.exp_pos _)).ne')

lemma abs_σ_le (u : ℝ) : ‖σ u‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [σ_pos u, σ_lt_one u]

lemma integrable_φσ (μ : ℝ) : Integrable (fun t => φ μ t * σ (t - 1/2)) :=
  (integrable_φ μ).mul_bdd (c := 1)
    ((continuous_σ.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => abs_σ_le _)

lemma σ_gt_half {u : ℝ} (hu : 0 < u) : 1/2 < σ u := by
  have h1 := (σ_sub_half_nonneg_iff u).mpr hu.le
  rcases h1.lt_or_eq with h | h
  · linarith
  · exfalso
    have : σ u = σ 0 := by rw [σ0]; linarith
    have := congrArg (fun p => Real.log (p / (1 - p))) this
    simp only [logit_σ] at this
    linarith

/-- The key strict inequality: ∫ φ₀ σ(t−1/2) < ∫ φ₁ σ(t−1/2). -/
theorem integral_lt : ∫ t, φ 0 t * σ (t - 1/2) < ∫ t, φ 1 t * σ (t - 1/2) := by
  set D : ℝ → ℝ := fun t => (φ 1 t - φ 0 t) * (σ (t - 1/2) - 1/2) with hDdef
  have hDi : Integrable D := by
    have : D = fun t => (φ 1 t * σ (t - 1/2) - φ 0 t * σ (t - 1/2)) - (1/2) * (φ 1 t - φ 0 t) := by
      funext t; simp only [hDdef]; ring
    rw [this]
    exact ((integrable_φσ 1).sub (integrable_φσ 0)).sub
      (((integrable_φ 1).sub (integrable_φ 0)).const_mul _)
  have hpos : 0 < ∫ t, D t := by
    rw [integral_pos_iff_support_of_nonneg (fun t => D_nonneg t) hDi]
    have hsub : Set.Ioi (1:ℝ) ⊆ Function.support D := by
      intro t ht
      simp only [Set.mem_Ioi] at ht
      simp only [Function.mem_support, hDdef]
      apply ne_of_gt
      apply mul_pos
      · rw [φ_ratio]
        have hφ : 0 < φ 0 t := gaussianPDFReal_pos _ _ _ one_ne_zero
        have : 1 < Real.exp (t - 1/2) := Real.one_lt_exp_iff.mpr (by linarith)
        nlinarith
      · linarith [σ_gt_half (show (0:ℝ) < t - 1/2 by linarith)]
    calc (0:ENNReal) < volume (Set.Ioi (1:ℝ)) := by simp
      _ ≤ _ := measure_mono hsub
  have heq : ∫ t, D t = (∫ t, φ 1 t * σ (t - 1/2)) - ∫ t, φ 0 t * σ (t - 1/2) := by
    have : D = fun t => (φ 1 t * σ (t - 1/2) - φ 0 t * σ (t - 1/2)) - (1/2) * (φ 1 t - φ 0 t) := by
      funext t; simp only [hDdef]; ring
    rw [this]
    have e1 := integral_sub ((integrable_φσ 1).sub (integrable_φσ 0))
      (((integrable_φ 1).sub (integrable_φ 0)).const_mul (1/2 : ℝ))
    have e2 := integral_sub (integrable_φσ 1) (integrable_φσ 0)
    have e3 := integral_sub (integrable_φ 1) (integrable_φ 0)
    simp only [Pi.sub_apply] at e1 e2 e3
    rw [e1, e2, integral_const_mul, e3, integral_φ, integral_φ]
    ring
  linarith

/-- P(s ≠ 0 | 1_z = a): t = 0 with probability 1/2 (then s ≠ 0 with probability 1/2),
otherwise t has density φ_a / 2 and s ≠ 0 with probability σ(t − 1/2). -/
def qs (a : ℝ) : ℝ := 1/2 * σ 0 + 1/2 * ∫ t, φ a t * σ (t - 1/2)

/-- z and s are marginally dependent. -/
theorem marginal_dependence : qs 0 < qs 1 := by
  unfold qs; linarith [integral_lt]


/-! ### Extra leaves (every m ≥ 3) -/

def pGm {k : ℕ} (z t s : ℝ) (x : Fin k → ℝ) : ℝ := pG z t s * ∏ i, leaf (x i) t
def pGm' {k : ℕ} (z t s : ℝ) (x : Fin k → ℝ) : ℝ := pG' z t s * ∏ i, leaf (x i) t

theorem joint_eq_leaves {k : ℕ} (z t s : ℝ) (x : Fin k → ℝ) : pGm z t s x = pGm' z t s x := by
  simp only [pGm, pGm', joint_eq]

/-! ### Not of two-Gaussian type -/

/-- For z ≠ 0 the root density is (1/2)·φ₀, so the law of z given z ≠ 0 is N(0,1). -/
theorem root_nonzero (x : ℝ) (hx : x ≠ 0) : root x = 1/2 * φ 0 x := by
  simp [root, hurdle, hx, σ0]

/-- The conditional density of z given z ≠ 0 (that is, φ₀) is not a mixture with positive
weights of two distinct Gaussian densities. -/
theorem not_two_gaussian (c1 c2 μ1 μ2 : ℝ) (v1 v2 : NNReal) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hd : (μ1, v1) ≠ (μ2, v2)) :
    ¬ ∀ x, x ≠ 0 → φ 0 x = c1 * gaussianPDFReal μ1 v1 x + c2 * gaussianPDFReal μ2 v2 x := by
  intro H
  apply ZIB.not_two_mixture c1 c2 μ1 μ2 v1 v2 hc1 hc2 hv1 hv2 hd
  intro x
  by_cases hx : x = 0
  · -- both sides are continuous; use the limit along nonzero points
    have hc : Continuous (fun y => gaussianPDFReal 0 1 y -
        (c1 * gaussianPDFReal μ1 v1 y + c2 * gaussianPDFReal μ2 v2 y)) := by
      unfold gaussianPDFReal; fun_prop
    have hz : ∀ y, y ≠ 0 → gaussianPDFReal 0 1 y -
        (c1 * gaussianPDFReal μ1 v1 y + c2 * gaussianPDFReal μ2 v2 y) = 0 := fun y hy => by
      have := H y hy; simp only [φ] at this; linarith
    have : (fun y => gaussianPDFReal 0 1 y -
        (c1 * gaussianPDFReal μ1 v1 y + c2 * gaussianPDFReal μ2 v2 y)) = fun _ => 0 := by
      apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) hc continuous_const
      intro y hy; exact hz y hy
    have := congrFun this x
    linarith
  · exact H x hx

/-! ### Faithfulness: the remaining non-independences, as integral inequalities

For t ≠ 0 the joint density (w.r.t. δ₀ + Lebesgue in each coordinate) is
pG z t s = root z · (1/2) φ_{1_z}(t) · leaf s t. Integrating z and s over the events
{z = 0} / {z ≠ 0} and {s = 0} / {s ≠ 0} (each root event has mass 1/2), for an event
T ⊆ (0, ∞) of t:
  P(1_z = a, t ∈ T, s ≠ 0) = (1/4) ∫_T φ_a σ(t − 1/2),
  P(1_z = a, t ∈ T, s = 0) = (1/4) ∫_T φ_a (1 − σ(t − 1/2)).
Each theorem below is a strict cross-ratio inequality between the probabilities of two
intervals T₁ = (1,2), T₂ = (3,4); under the corresponding (conditional) independence the
two sides would be equal. -/

lemma continuous_φ' (μ : ℝ) : Continuous (φ μ) := by
  unfold φ gaussianPDFReal; fun_prop

lemma φ_pos (μ t : ℝ) : 0 < φ μ t := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma σ_strictMono : StrictMono σ := by
  intro a b hab
  unfold σ
  apply one_div_lt_one_div_of_lt (by positivity)
  have : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Separation lemma: a weighted average of f over (1,2) is below c, over (3,4) above c. -/
lemma sep (w f : ℝ → ℝ) (c : ℝ) (hw : Continuous w) (hf : Continuous f)
    (hwp : ∀ x, 0 < w x) (h1 : ∀ x ∈ Set.Icc (1:ℝ) 2, f x < c)
    (h2 : ∀ x ∈ Set.Icc (3:ℝ) 4, c < f x) :
    (∫ x in (1:ℝ)..2, w x * f x) * (∫ x in (3:ℝ)..4, w x) <
      (∫ x in (3:ℝ)..4, w x * f x) * (∫ x in (1:ℝ)..2, w x) := by
  have hwf : Continuous (fun x => w x * f x) := hw.mul hf
  have hwc : Continuous (fun x => w x * c) := hw.mul continuous_const
  have A : (∫ x in (1:ℝ)..2, w x * f x) < ∫ x in (1:ℝ)..2, w x * c := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
      hwf.continuousOn hwc.continuousOn
    · intro x hx
      exact mul_le_mul_of_nonneg_left (h1 x ⟨hx.1.le, hx.2⟩).le (hwp x).le
    · exact ⟨1, ⟨le_refl _, by norm_num⟩,
        mul_lt_mul_of_pos_left (h1 1 ⟨le_refl _, by norm_num⟩) (hwp 1)⟩
  have B : (∫ x in (3:ℝ)..4, w x * c) < ∫ x in (3:ℝ)..4, w x * f x := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
      hwc.continuousOn hwf.continuousOn
    · intro x hx
      exact mul_le_mul_of_nonneg_left (h2 x ⟨hx.1.le, hx.2⟩).le (hwp x).le
    · exact ⟨3, ⟨le_refl _, by norm_num⟩,
        mul_lt_mul_of_pos_left (h2 3 ⟨le_refl _, by norm_num⟩) (hwp 3)⟩
  rw [intervalIntegral.integral_mul_const] at A B
  have W1 : 0 < ∫ x in (1:ℝ)..2, w x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hw.intervalIntegrable _ _)
      (fun x _ => hwp x) (by norm_num)
  have W2 : 0 < ∫ x in (3:ℝ)..4, w x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hw.intervalIntegrable _ _)
      (fun x _ => hwp x) (by norm_num)
  nlinarith [mul_lt_mul_of_pos_right A W2, mul_lt_mul_of_pos_right B W1]

lemma cont_σh : Continuous (fun t : ℝ => σ (t - 1/2)) :=
  continuous_σ.comp (continuous_id.sub continuous_const)

lemma σh_lt {x : ℝ} (hx : x ∈ Set.Icc (1:ℝ) 2) : σ (x - 1/2) < σ 2 :=
  σ_strictMono (by linarith [hx.2])
lemma σh_gt {x : ℝ} (hx : x ∈ Set.Icc (3:ℝ) 4) : σ 2 < σ (x - 1/2) :=
  σ_strictMono (by linarith [hx.1])
lemma eh_lt {x : ℝ} (hx : x ∈ Set.Icc (1:ℝ) 2) : Real.exp (x - 1/2) < Real.exp 2 :=
  Real.exp_lt_exp.mpr (by linarith [hx.2])
lemma eh_gt {x : ℝ} (hx : x ∈ Set.Icc (3:ℝ) 4) : Real.exp 2 < Real.exp (x - 1/2) :=
  Real.exp_lt_exp.mpr (by linarith [hx.1])

/-- z and t are dependent: P(z ≠ 0, t ∈ T)/P(z = 0, t ∈ T) = ∫_T φ₁ / ∫_T φ₀ differs on
T₁ = (1,2) and T₂ = (3,4). -/
theorem dep_z_t : (∫ t in (1:ℝ)..2, φ 1 t) * (∫ t in (3:ℝ)..4, φ 0 t) <
    (∫ t in (3:ℝ)..4, φ 1 t) * (∫ t in (1:ℝ)..2, φ 0 t) := by
  simp only [φ_ratio]
  exact sep (φ 0) (fun t => Real.exp (t - 1/2)) (Real.exp 2) (continuous_φ' 0) (by fun_prop)
    (φ_pos 0) (fun x hx => eh_lt hx) (fun x hx => eh_gt hx)

/-- t and s are dependent: P(s ≠ 0 | t ∈ T) = ∫_T (φ₀+φ₁)σ(t−1/2) / ∫_T (φ₀+φ₁) differs
on T₁ and T₂. -/
theorem dep_t_s :
    (∫ t in (1:ℝ)..2, (φ 0 t + φ 1 t) * σ (t - 1/2)) * (∫ t in (3:ℝ)..4, (φ 0 t + φ 1 t)) <
    (∫ t in (3:ℝ)..4, (φ 0 t + φ 1 t) * σ (t - 1/2)) * (∫ t in (1:ℝ)..2, (φ 0 t + φ 1 t)) :=
  sep (fun t => φ 0 t + φ 1 t) (fun t => σ (t - 1/2)) (σ 2)
    ((continuous_φ' 0).add (continuous_φ' 1)) cont_σh
    (fun t => add_pos (φ_pos 0 t) (φ_pos 1 t)) (fun x hx => σh_lt hx) (fun x hx => σh_gt hx)

/-- z and t are dependent given s = 0: P(z ≠ 0, t ∈ T, s = 0)/P(z = 0, t ∈ T, s = 0)
= ∫_T φ₁(1−σ)/∫_T φ₀(1−σ) differs on T₁ and T₂. -/
theorem dep_z_t_given_s :
    (∫ t in (1:ℝ)..2, φ 1 t * (1 - σ (t - 1/2))) * (∫ t in (3:ℝ)..4, φ 0 t * (1 - σ (t - 1/2))) <
    (∫ t in (3:ℝ)..4, φ 1 t * (1 - σ (t - 1/2))) * (∫ t in (1:ℝ)..2, φ 0 t * (1 - σ (t - 1/2))) := by
  have e : ∀ t, φ 1 t * (1 - σ (t - 1/2)) = (φ 0 t * (1 - σ (t - 1/2))) * Real.exp (t - 1/2) := by
    intro t; rw [φ_ratio]; ring
  simp only [e]
  exact sep (fun t => φ 0 t * (1 - σ (t - 1/2))) (fun t => Real.exp (t - 1/2)) (Real.exp 2)
    ((continuous_φ' 0).mul (continuous_const.sub cont_σh)) (by fun_prop)
    (fun t => mul_pos (φ_pos 0 t) (by linarith [σ_lt_one (t - 1/2)]))
    (fun x hx => eh_lt hx) (fun x hx => eh_gt hx)

/-- t and s are dependent given z = 0: P(s ≠ 0 | t ∈ T, z = 0) = ∫_T φ₀σ / ∫_T φ₀ differs on
T₁ and T₂. -/
theorem dep_t_s_given_z :
    (∫ t in (1:ℝ)..2, φ 0 t * σ (t - 1/2)) * (∫ t in (3:ℝ)..4, φ 0 t) <
    (∫ t in (3:ℝ)..4, φ 0 t * σ (t - 1/2)) * (∫ t in (1:ℝ)..2, φ 0 t) :=
  sep (φ 0) (fun t => σ (t - 1/2)) (σ 2) (continuous_φ' 0) cont_σh (φ_pos 0)
    (fun x hx => σh_lt hx) (fun x hx => σh_gt hx)

/-! ### The law as a measure; the two laws coincide; z ⊥ s | t -/

/-- reference measure δ₀ + Lebesgue -/
def ν : Measure ℝ := Measure.dirac 0 + volume

def lawG : Measure ((ℝ × ℝ) × ℝ) :=
  ((ν.prod ν).prod ν).withDensity (fun p => ENNReal.ofReal (pG p.1.1 p.1.2 p.2))
def lawG' : Measure ((ℝ × ℝ) × ℝ) :=
  ((ν.prod ν).prod ν).withDensity (fun p => ENNReal.ofReal (pG' p.1.1 p.1.2 p.2))

/-- The two DAG models define the same law. -/
theorem law_eq : lawG = lawG' := by
  unfold lawG lawG'
  congr 1; funext p; rw [joint_eq]

/-- z ⊥ s | t in density form: the joint is (function of z, t) × (function of t, s). -/
theorem cond_indep_z_s_given_t :
    ∃ f g : ℝ → ℝ → ℝ, ∀ z t s, pG z t s = f z t * g t s :=
  ⟨fun z t => root z * mid t z, fun t s => leaf s t, fun z t s => by simp [pG]⟩


/-! ### Event probabilities under `lawG` (no step by hand) -/

instance : SFinite ν := by unfold ν; infer_instance

open Set in
lemma nu_set (f : ℝ → ENNReal) (A : Set ℝ) [Decidable ((0:ℝ) ∈ A)] :
    ∫⁻ x in A, f x ∂ν = (if (0:ℝ) ∈ A then f 0 else 0) + ∫⁻ x in A, f x := by
  unfold ν
  rw [Measure.restrict_add, lintegral_add_measure, setLIntegral_dirac]

lemma hurdle_nonneg {p : ℝ} (μ x : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ hurdle p μ x := by
  unfold hurdle; split_ifs
  · linarith
  · exact mul_nonneg h0 (gaussianPDFReal_nonneg _ _ _)

lemma root_nonneg (x : ℝ) : 0 ≤ root x :=
  hurdle_nonneg _ _ (σ_pos _).le (σ_lt_one _).le
lemma mid_nonneg (t y : ℝ) : 0 ≤ mid t y :=
  hurdle_nonneg _ _ (σ_pos _).le (σ_lt_one _).le
lemma leaf_nonneg (x t : ℝ) : 0 ≤ leaf x t :=
  hurdle_nonneg _ _ (σ_pos _).le (σ_lt_one _).le

lemma measurable_ind : Measurable ind := by
  unfold ind
  exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

lemma measurable_σ : Measurable σ := continuous_σ.measurable

lemma measurable_φ2 : Measurable (fun q : ℝ × ℝ => φ q.1 q.2) := by
  have e : (fun q : ℝ × ℝ => φ q.1 q.2) = fun q => (Real.sqrt (2 * π * ((1:NNReal):ℝ)))⁻¹ *
      Real.exp (-(q.2 - q.1) ^ 2 / (2 * ((1:NNReal):ℝ))) := by funext q; rfl
  rw [e]
  exact Continuous.measurable (by fun_prop)

lemma measurable_hurdle {P M X : (ℝ × ℝ) × ℝ → ℝ} (hP : Measurable P) (hM : Measurable M)
    (hX : Measurable X) : Measurable (fun q => hurdle (P q) (M q) (X q)) := by
  have h2 : Measurable fun q => φ (M q) (X q) :=
    measurable_φ2.comp (f := fun q => (M q, X q)) (hM.prodMk hX)
  have h3 : Measurable fun q => P q * φ (M q) (X q) := hP.mul h2
  have h4 : Measurable fun q => 1 - P q := measurable_const.sub hP
  simp only [hurdle]
  refine Measurable.ite (p := fun q => X q = 0) ?_ h4 h3
  have : {q | X q = 0} = X ⁻¹' {0} := rfl
  rw [this]; exact hX (measurableSet_singleton 0)

lemma measurable_dens : Measurable (fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (pG q.1.1 q.1.2 q.2)) := by
  apply ENNReal.measurable_ofReal.comp
  unfold pG root mid leaf
  refine Measurable.mul (Measurable.mul ?_ ?_) ?_
  · exact measurable_hurdle measurable_const measurable_const (measurable_fst.comp measurable_fst)
  · exact measurable_hurdle measurable_const (measurable_ind.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst)
  · refine measurable_hurdle (measurable_σ.comp ?_) measurable_const measurable_snd
    exact ((measurable_snd.comp measurable_fst).sub measurable_const).mul
      (measurable_ind.comp (measurable_snd.comp measurable_fst))

/-- Measure of a box under `lawG` as an iterated integral. -/
lemma lawG_box (A T C : Set ℝ) (hA : MeasurableSet A) (hT : MeasurableSet T) (hC : MeasurableSet C) :
    lawG ((A ×ˢ T) ×ˢ C) = ∫⁻ z in A, ∫⁻ t in T, ∫⁻ s in C,
      ENNReal.ofReal (root z) * ENNReal.ofReal (mid t z) * ENNReal.ofReal (leaf s t) ∂ν ∂ν ∂ν := by
  unfold lawG
  rw [withDensity_apply _ ((hA.prod hT).prod hC), ← Measure.prod_restrict, ← Measure.prod_restrict,
    lintegral_prod _ measurable_dens.aemeasurable]
  rw [lintegral_prod _ (measurable_dens.lintegral_prod_right').aemeasurable]
  apply lintegral_congr; intro z; apply lintegral_congr; intro t; apply lintegral_congr; intro s
  simp only [pG]
  rw [ENNReal.ofReal_mul (mul_nonneg (root_nonneg _) (mid_nonneg _ _)),
    ENNReal.ofReal_mul (root_nonneg _)]

/-- leaf probability of being nonzero -/
def L1 (t : ℝ) : ℝ := σ ((t - 1/2) * ind t)

lemma volume_compl_eq (f : ℝ → ENNReal) : ∫⁻ x in ({0}ᶜ : Set ℝ), f x = ∫⁻ x, f x := by
  simp

lemma lint_hurdle (p μ : ℝ) (h0 : 0 ≤ p) :
    ∫⁻ x, ENNReal.ofReal (hurdle p μ x) = ENNReal.ofReal p := by
  have h : (fun x => ENNReal.ofReal (hurdle p μ x)) =ᵐ[volume]
      fun x => ENNReal.ofReal p * gaussianPDF μ 1 x := by
    have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with x hx
    simp only [hurdle, hx, if_false, gaussianPDF]
    rw [ENNReal.ofReal_mul h0]; rfl
  rw [lintegral_congr_ae h, lintegral_const_mul _ (measurable_gaussianPDF _ _),
    lintegral_gaussianPDF_eq_one _ one_ne_zero, mul_one]

lemma S_nonzero (t : ℝ) : ∫⁻ s in ({0}ᶜ : Set ℝ), ENNReal.ofReal (leaf s t) ∂ν = ENNReal.ofReal (L1 t) := by
  classical
  rw [nu_set, if_neg (by simp), zero_add, volume_compl_eq]
  exact lint_hurdle _ _ (σ_pos _).le

lemma S_zero (t : ℝ) : ∫⁻ s in ({0} : Set ℝ), ENNReal.ofReal (leaf s t) ∂ν = ENNReal.ofReal (1 - L1 t) := by
  classical
  rw [nu_set, if_pos (by simp), setLIntegral_measure_zero _ _ (measure_singleton 0), add_zero]
  simp [leaf, hurdle, L1]

lemma S_univ (t : ℝ) : ∫⁻ s in (Set.univ : Set ℝ), ENNReal.ofReal (leaf s t) ∂ν = 1 := by
  classical
  rw [nu_set, if_pos (Set.mem_univ _), Measure.restrict_univ]
  simp only [leaf]
  rw [lint_hurdle _ _ (σ_pos _).le]
  rw [← ENNReal.ofReal_add (by simp [leaf, hurdle]; linarith [σ_lt_one ((t - 2⁻¹) * ind t)])
    (σ_pos _).le]
  simp [leaf, hurdle, ind]


lemma measurable_hurdle1 (p μ : ℝ) : Measurable (fun x => hurdle p μ x) := by
  have h2 : Measurable fun x => p * φ μ x :=
    measurable_const.mul (measurable_φ2.comp (f := fun x : ℝ => (μ, x)) (measurable_const.prodMk measurable_id))
  simp only [hurdle]
  refine Measurable.ite (p := fun x : ℝ => x = 0) ?_ measurable_const h2
  exact measurableSet_singleton 0

def F (T C : Set ℝ) (i : ℝ) : ENNReal :=
  ∫⁻ t in T, ENNReal.ofReal (hurdle (σ 0) i t) * ∫⁻ s in C, ENNReal.ofReal (leaf s t) ∂ν ∂ν

lemma box_factor (A T C : Set ℝ) (hA : MeasurableSet A) (hT : MeasurableSet T) (hC : MeasurableSet C) :
    lawG ((A ×ˢ T) ×ˢ C) = ∫⁻ z in A, ENNReal.ofReal (root z) * F T C (ind z) ∂ν := by
  rw [lawG_box A T C hA hT hC]
  apply lintegral_congr; intro z
  unfold F
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro t
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  simp only [mid]; ring

lemma Z0_int (G : ℝ → ENNReal) :
    ∫⁻ z in ({0} : Set ℝ), ENNReal.ofReal (root z) * G (ind z) ∂ν = ENNReal.ofReal (1/2) * G 0 := by
  classical
  rw [nu_set, if_pos (by simp), setLIntegral_measure_zero _ _ (measure_singleton 0), add_zero]
  have h1 : root 0 = 1/2 := by simp [root, hurdle, σ0]; norm_num
  have h2 : ind 0 = 0 := by simp [ind]
  rw [h1, h2]

lemma Z1_int (G : ℝ → ENNReal) :
    ∫⁻ z in ({0}ᶜ : Set ℝ), ENNReal.ofReal (root z) * G (ind z) ∂ν = ENNReal.ofReal (1/2) * G 1 := by
  classical
  rw [nu_set, if_neg (by simp), zero_add, volume_compl_eq]
  have h : (fun z => ENNReal.ofReal (root z) * G (ind z)) =ᵐ[volume]
      fun z => ENNReal.ofReal (hurdle (σ 0) 0 z) * G 1 := by
    have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with x hx
    simp [root, ind, hx]
  rw [lintegral_congr_ae h, lintegral_mul_const (f := fun x => ENNReal.ofReal (hurdle (σ 0) 0 x)) _ (ENNReal.measurable_ofReal.comp (measurable_hurdle1 _ _)),
    lint_hurdle _ _ (σ_pos _).le, σ0]


lemma Zvol (G : ℝ → ENNReal) :
    ∫⁻ z, ENNReal.ofReal (root z) * G (ind z) = ENNReal.ofReal (1/2) * G 1 := by
  rw [← volume_compl_eq, ← Z1_int G]
  classical
  rw [nu_set (fun z => ENNReal.ofReal (root z) * G (ind z)) ({0}ᶜ), if_neg (by simp), zero_add]

lemma ZU_int (G : ℝ → ENNReal) :
    ∫⁻ z in (Set.univ : Set ℝ), ENNReal.ofReal (root z) * G (ind z) ∂ν =
      ENNReal.ofReal (1/2) * G 0 + ENNReal.ofReal (1/2) * G 1 := by
  classical
  rw [nu_set, if_pos (Set.mem_univ _), Measure.restrict_univ, Zvol]
  have h1 : root 0 = 1/2 := by simp [root, hurdle, σ0]; norm_num
  have h2 : ind 0 = 0 := by simp [ind]
  rw [h1, h2]

lemma hurdle_nz {i t : ℝ} (ht : t ≠ 0) : hurdle (σ 0) i t = 1/2 * φ i t := by
  simp [hurdle, ht, σ0]

lemma T_int (i a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (g : ℝ → ℝ) (hg : Continuous g)
    (hg0 : ∀ t, 0 ≤ g t) (S : ℝ → ENNReal) (hS : ∀ t, t ≠ 0 → S t = ENNReal.ofReal (g t)) :
    ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (hurdle (σ 0) i t) * S t ∂ν =
      ENNReal.ofReal (∫ t in a..b, 1/2 * φ i t * g t) := by
  classical
  rw [nu_set, if_neg (by simp only [Set.mem_Ioo, not_and, not_lt]; intro h; linarith), zero_add]
  have hnn : ∀ t, 0 ≤ 1/2 * φ i t * g t := fun t =>
    mul_nonneg (mul_nonneg (by norm_num) (φ_pos i t).le) (hg0 t)
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun t => ENNReal.ofReal (1/2 * φ i t * g t))
    (fun t ht => by
      have ht0 : t ≠ 0 := by have := ht.1; intro h; rw [h] at this; linarith
      simp only
      rw [hS t ht0, hurdle_nz ht0, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (φ_pos i t).le)])]
  have hc : Continuous (fun t => 1/2 * φ i t * g t) := (continuous_const.mul (continuous_φ' i)).mul hg
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hc.integrableOn_Icc (a := a) (b := b)).mono_set Set.Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall hnn)]
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

lemma Tvol (i : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∀ t, g t ≤ 1)
    (S : ℝ → ENNReal) (hS : ∀ t, t ≠ 0 → S t = ENNReal.ofReal (g t)) :
    ∫⁻ t, ENNReal.ofReal (hurdle (σ 0) i t) * S t = ENNReal.ofReal (∫ t, 1/2 * φ i t * g t) := by
  have hnn : ∀ t, 0 ≤ 1/2 * φ i t * g t := fun t =>
    mul_nonneg (mul_nonneg (by norm_num) (φ_pos i t).le) (hg0 t)
  have h : (fun t => ENNReal.ofReal (hurdle (σ 0) i t) * S t) =ᵐ[volume]
      fun t => ENNReal.ofReal (1/2 * φ i t * g t) := by
    have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with t ht0
    rw [hS t ht0, hurdle_nz ht0, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (φ_pos i t).le)]
  rw [lintegral_congr_ae h]
  have hi : Integrable (fun t => 1/2 * φ i t * g t) :=
    ((integrable_φ i).const_mul (1/2)).mul_bdd (c := 1) hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hg0 t, hg1 t])
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn)]

lemma TU_int (i : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∀ t, g t ≤ 1)
    (S : ℝ → ENNReal) (hS : ∀ t, t ≠ 0 → S t = ENNReal.ofReal (g t)) :
    ∫⁻ t in (Set.univ : Set ℝ), ENNReal.ofReal (hurdle (σ 0) i t) * S t ∂ν =
      ENNReal.ofReal (1/2) * S 0 + ENNReal.ofReal (∫ t, 1/2 * φ i t * g t) := by
  classical
  have h : hurdle (σ 0) i 0 = 1/2 := by simp [hurdle, σ0]; norm_num
  rw [nu_set, if_pos (Set.mem_univ _), Measure.restrict_univ, Tvol i g hg hg0 hg1 S hS, h]


/-! ### The five failures as statements about `lawG` -/

lemma ofReal_prod_ne {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a * b < c * d) :
    ENNReal.ofReal a * ENNReal.ofReal b ≠ ENNReal.ofReal c * ENNReal.ofReal d := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hc]
  intro e
  rw [ENNReal.ofReal_eq_ofReal_iff (mul_nonneg ha hb) (mul_nonneg hc hd)] at e
  linarith

def gN (t : ℝ) : ℝ := σ (t - 1/2)
def gZ (t : ℝ) : ℝ := 1 - σ (t - 1/2)
def gU (_ : ℝ) : ℝ := 1

lemma ind_ne {t : ℝ} (h : t ≠ 0) : ind t = 1 := by simp [ind, h]

lemma SN (t : ℝ) (h : t ≠ 0) :
    ∫⁻ s in ({0}ᶜ : Set ℝ), ENNReal.ofReal (leaf s t) ∂ν = ENNReal.ofReal (gN t) := by
  rw [S_nonzero]; simp [L1, gN, ind_ne h]
lemma SZ (t : ℝ) (h : t ≠ 0) :
    ∫⁻ s in ({0} : Set ℝ), ENNReal.ofReal (leaf s t) ∂ν = ENNReal.ofReal (gZ t) := by
  rw [S_zero]; simp [L1, gZ, ind_ne h]
lemma SU (t : ℝ) (_ : t ≠ 0) :
    ∫⁻ s in (Set.univ : Set ℝ), ENNReal.ofReal (leaf s t) ∂ν = ENNReal.ofReal (gU t) := by
  rw [S_univ]; simp [gU]

lemma cN : Continuous gN := by unfold gN; exact cont_σh
lemma cZ : Continuous gZ := by unfold gZ; exact continuous_const.sub cont_σh
lemma cU : Continuous gU := continuous_const
lemma nN (t : ℝ) : 0 ≤ gN t := (σ_pos _).le
lemma nZ (t : ℝ) : 0 ≤ gZ t := by unfold gZ; linarith [σ_lt_one (t - 1/2)]
lemma nU (t : ℝ) : 0 ≤ gU t := by simp [gU]
lemma oN (t : ℝ) : gN t ≤ 1 := (σ_lt_one _).le
lemma oU (t : ℝ) : gU t ≤ 1 := by simp [gU]

lemma Jeq (i a b : ℝ) (g : ℝ → ℝ) :
    1/2 * ∫ t in a..b, 1/2 * φ i t * g t = 1/4 * ∫ t in a..b, φ i t * g t := by
  have : (fun t => 1/2 * φ i t * g t) = fun t => 1/2 * (φ i t * g t) := by funext t; ring
  rw [this, intervalIntegral.integral_const_mul]; ring

lemma Jnn (i a b : ℝ) (hab : a ≤ b) (g : ℝ → ℝ) (hg0 : ∀ t, 0 ≤ g t) :
    0 ≤ 1/4 * ∫ t in a..b, φ i t * g t :=
  mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg hab fun t _ => mul_nonneg (φ_pos i t).le (hg0 t))

lemma boxI (A : Set ℝ) (hA : MeasurableSet A) (i : ℝ)
    (hAi : ∀ G : ℝ → ENNReal,
      ∫⁻ z in A, ENNReal.ofReal (root z) * G (ind z) ∂ν = ENNReal.ofReal (1/2) * G i)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (C : Set ℝ) (hC : MeasurableSet C) (g : ℝ → ℝ)
    (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t)
    (hS : ∀ t, t ≠ 0 → ∫⁻ s in C, ENNReal.ofReal (leaf s t) ∂ν = ENNReal.ofReal (g t)) :
    lawG ((A ×ˢ Set.Ioo a b) ×ˢ C) = ENNReal.ofReal (1/4 * ∫ t in a..b, φ i t * g t) := by
  rw [box_factor _ _ _ hA measurableSet_Ioo hC, hAi (F (Set.Ioo a b) C)]
  unfold F
  rw [T_int i a b ha hab g hg hg0 (fun t => ∫⁻ s in C, ENNReal.ofReal (leaf s t) ∂ν) hS,
    ← ENNReal.ofReal_mul (by norm_num), Jeq]

lemma boxAll (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (C : Set ℝ) (hC : MeasurableSet C)
    (g : ℝ → ℝ) (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t)
    (hS : ∀ t, t ≠ 0 → ∫⁻ s in C, ENNReal.ofReal (leaf s t) ∂ν = ENNReal.ofReal (g t)) :
    lawG ((Set.univ ×ˢ Set.Ioo a b) ×ˢ C) =
      ENNReal.ofReal (1/4 * ∫ t in a..b, (φ 0 t + φ 1 t) * g t) := by
  rw [box_factor _ _ _ MeasurableSet.univ measurableSet_Ioo hC, ZU_int (F (Set.Ioo a b) C)]
  unfold F
  rw [T_int 0 a b ha hab g hg hg0 (fun t => ∫⁻ s in C, ENNReal.ofReal (leaf s t) ∂ν) hS,
    T_int 1 a b ha hab g hg hg0 (fun t => ∫⁻ s in C, ENNReal.ofReal (leaf s t) ∂ν) hS,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), Jeq, Jeq,
    ← ENNReal.ofReal_add (Jnn 0 a b hab g hg0) (Jnn 1 a b hab g hg0)]
  congr 1
  have h0 : IntervalIntegrable (fun t => φ 0 t * g t) volume a b :=
    ((continuous_φ' 0).mul hg).intervalIntegrable a b
  have h1 : IntervalIntegrable (fun t => φ 1 t * g t) volume a b :=
    ((continuous_φ' 1).mul hg).intervalIntegrable a b
  rw [← mul_add, ← intervalIntegral.integral_add h0 h1]
  congr 1; apply intervalIntegral.integral_congr; intro t _; simp only; ring

lemma Inn (i : ℝ) (g : ℝ → ℝ) (hg0 : ∀ t, 0 ≤ g t) : 0 ≤ ∫ t, φ i t * g t :=
  integral_nonneg fun t => mul_nonneg (φ_pos i t).le (hg0 t)

lemma boxT (A : Set ℝ) (hA : MeasurableSet A) (i : ℝ)
    (hAi : ∀ G : ℝ → ENNReal,
      ∫⁻ z in A, ENNReal.ofReal (root z) * G (ind z) ∂ν = ENNReal.ofReal (1/2) * G i)
    (C : Set ℝ) (hC : MeasurableSet C) (g : ℝ → ℝ)
    (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∀ t, g t ≤ 1)
    (hS : ∀ t, t ≠ 0 → ∫⁻ s in C, ENNReal.ofReal (leaf s t) ∂ν = ENNReal.ofReal (g t))
    (c : ℝ) (hc0 : 0 ≤ c) (hc : ∫⁻ s in C, ENNReal.ofReal (leaf s 0) ∂ν = ENNReal.ofReal c) :
    lawG ((A ×ˢ Set.univ) ×ˢ C) = ENNReal.ofReal (1/2 * (1/2 * c + 1/2 * ∫ t, φ i t * g t)) := by
  rw [box_factor _ _ _ hA MeasurableSet.univ hC, hAi (F Set.univ C)]
  unfold F
  rw [TU_int i g hg hg0 hg1 (fun t => ∫⁻ s in C, ENNReal.ofReal (leaf s t) ∂ν) hS]
  have e : ∫ t, 1/2 * φ i t * g t = 1/2 * ∫ t, φ i t * g t := by
    rw [← integral_const_mul]; congr 1; funext t; ring
  rw [hc, e, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num) (Inn i g hg0)),
    ← ENNReal.ofReal_mul (by norm_num)]

lemma c_nz : ∫⁻ s in ({0}ᶜ : Set ℝ), ENNReal.ofReal (leaf s 0) ∂ν = ENNReal.ofReal (σ 0) := by
  rw [S_nonzero]; simp [L1, ind]
lemma c_u : ∫⁻ s in (Set.univ : Set ℝ), ENNReal.ofReal (leaf s 0) ∂ν = ENNReal.ofReal 1 := by
  rw [S_univ]; simp

/-- z and t are dependent under `lawG`:
P(z≠0, t∈(1,2)) P(z=0, t∈(3,4)) ≠ P(z≠0, t∈(3,4)) P(z=0, t∈(1,2)). -/
theorem law_dep_z_t :
    lawG (((({0}ᶜ : Set ℝ) ×ˢ Set.Ioo 1 2) ×ˢ Set.univ)) *
      lawG (((({0} : Set ℝ) ×ˢ Set.Ioo 3 4) ×ˢ Set.univ)) ≠
    lawG (((({0}ᶜ : Set ℝ) ×ˢ Set.Ioo 3 4) ×ˢ Set.univ)) *
      lawG (((({0} : Set ℝ) ×ˢ Set.Ioo 1 2) ×ˢ Set.univ)) := by
  have m1 : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  rw [boxI _ m1 1 Z1_int 1 2 (by norm_num) (by norm_num) _ MeasurableSet.univ gU cU nU SU,
    boxI _ (measurableSet_singleton 0) 0 Z0_int 3 4 (by norm_num) (by norm_num) _
      MeasurableSet.univ gU cU nU SU,
    boxI _ m1 1 Z1_int 3 4 (by norm_num) (by norm_num) _ MeasurableSet.univ gU cU nU SU,
    boxI _ (measurableSet_singleton 0) 0 Z0_int 1 2 (by norm_num) (by norm_num) _
      MeasurableSet.univ gU cU nU SU]
  refine ofReal_prod_ne (Jnn _ _ _ (by norm_num) _ nU) (Jnn _ _ _ (by norm_num) _ nU)
    (Jnn _ _ _ (by norm_num) _ nU) (Jnn _ _ _ (by norm_num) _ nU) ?_
  simp only [gU, mul_one]
  nlinarith [dep_z_t]

/-- z and t are dependent given s = 0 under `lawG`. -/
theorem law_dep_z_t_given_s :
    lawG (((({0}ᶜ : Set ℝ) ×ˢ Set.Ioo 1 2) ×ˢ ({0} : Set ℝ))) *
      lawG (((({0} : Set ℝ) ×ˢ Set.Ioo 3 4) ×ˢ ({0} : Set ℝ))) ≠
    lawG (((({0}ᶜ : Set ℝ) ×ˢ Set.Ioo 3 4) ×ˢ ({0} : Set ℝ))) *
      lawG (((({0} : Set ℝ) ×ˢ Set.Ioo 1 2) ×ˢ ({0} : Set ℝ))) := by
  have m1 : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  have m0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  rw [boxI _ m1 1 Z1_int 1 2 (by norm_num) (by norm_num) _ m0 gZ cZ nZ SZ,
    boxI _ m0 0 Z0_int 3 4 (by norm_num) (by norm_num) _ m0 gZ cZ nZ SZ,
    boxI _ m1 1 Z1_int 3 4 (by norm_num) (by norm_num) _ m0 gZ cZ nZ SZ,
    boxI _ m0 0 Z0_int 1 2 (by norm_num) (by norm_num) _ m0 gZ cZ nZ SZ]
  refine ofReal_prod_ne (Jnn _ _ _ (by norm_num) _ nZ) (Jnn _ _ _ (by norm_num) _ nZ)
    (Jnn _ _ _ (by norm_num) _ nZ) (Jnn _ _ _ (by norm_num) _ nZ) ?_
  simp only [gZ]
  nlinarith [dep_z_t_given_s]

/-- t and s are dependent given z = 0 under `lawG`. -/
theorem law_dep_t_s_given_z :
    lawG (((({0} : Set ℝ) ×ˢ Set.Ioo 1 2) ×ˢ ({0}ᶜ : Set ℝ))) *
      lawG (((({0} : Set ℝ) ×ˢ Set.Ioo 3 4) ×ˢ Set.univ)) ≠
    lawG (((({0} : Set ℝ) ×ˢ Set.Ioo 3 4) ×ˢ ({0}ᶜ : Set ℝ))) *
      lawG (((({0} : Set ℝ) ×ˢ Set.Ioo 1 2) ×ˢ Set.univ)) := by
  have m1 : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  have m0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  rw [boxI _ m0 0 Z0_int 1 2 (by norm_num) (by norm_num) _ m1 gN cN nN SN,
    boxI _ m0 0 Z0_int 3 4 (by norm_num) (by norm_num) _ MeasurableSet.univ gU cU nU SU,
    boxI _ m0 0 Z0_int 3 4 (by norm_num) (by norm_num) _ m1 gN cN nN SN,
    boxI _ m0 0 Z0_int 1 2 (by norm_num) (by norm_num) _ MeasurableSet.univ gU cU nU SU]
  refine ofReal_prod_ne (Jnn _ _ _ (by norm_num) _ nN) (Jnn _ _ _ (by norm_num) _ nU)
    (Jnn _ _ _ (by norm_num) _ nN) (Jnn _ _ _ (by norm_num) _ nU) ?_
  simp only [gN, gU, mul_one]
  nlinarith [dep_t_s_given_z]

/-- t and s are dependent under `lawG`. -/
theorem law_dep_t_s :
    lawG (((Set.univ : Set ℝ) ×ˢ Set.Ioo 1 2) ×ˢ ({0}ᶜ : Set ℝ)) *
      lawG (((Set.univ : Set ℝ) ×ˢ Set.Ioo 3 4) ×ˢ Set.univ) ≠
    lawG (((Set.univ : Set ℝ) ×ˢ Set.Ioo 3 4) ×ˢ ({0}ᶜ : Set ℝ)) *
      lawG (((Set.univ : Set ℝ) ×ˢ Set.Ioo 1 2) ×ˢ Set.univ) := by
  have m1 : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  rw [boxAll 1 2 (by norm_num) (by norm_num) _ m1 gN cN nN SN,
    boxAll 3 4 (by norm_num) (by norm_num) _ MeasurableSet.univ gU cU nU SU,
    boxAll 3 4 (by norm_num) (by norm_num) _ m1 gN cN nN SN,
    boxAll 1 2 (by norm_num) (by norm_num) _ MeasurableSet.univ gU cU nU SU]
  have nn : ∀ (a b : ℝ), a ≤ b → ∀ g : ℝ → ℝ, (∀ t, 0 ≤ g t) →
      0 ≤ 1/4 * ∫ t in a..b, (φ 0 t + φ 1 t) * g t := fun a b hab g hg0 =>
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab fun t _ =>
      mul_nonneg (add_pos (φ_pos 0 t) (φ_pos 1 t)).le (hg0 t))
  refine ofReal_prod_ne (nn _ _ (by norm_num) _ nN) (nn _ _ (by norm_num) _ nU)
    (nn _ _ (by norm_num) _ nN) (nn _ _ (by norm_num) _ nU) ?_
  simp only [gN, gU, mul_one]
  nlinarith [dep_t_s]

/-- z and s are (marginally) dependent under `lawG`:
P(z≠0, s≠0) P(z=0) ≠ P(z=0, s≠0) P(z≠0). -/
theorem law_dep_z_s :
    lawG (((({0}ᶜ : Set ℝ) ×ˢ Set.univ) ×ˢ ({0}ᶜ : Set ℝ))) *
      lawG (((({0} : Set ℝ) ×ˢ Set.univ) ×ˢ Set.univ)) ≠
    lawG (((({0} : Set ℝ) ×ˢ Set.univ) ×ˢ ({0}ᶜ : Set ℝ))) *
      lawG (((({0}ᶜ : Set ℝ) ×ˢ Set.univ) ×ˢ Set.univ)) := by
  have m1 : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  have m0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  rw [boxT _ m1 1 Z1_int _ m1 gN cN nN oN SN _ (σ_pos 0).le c_nz,
    boxT _ m0 0 Z0_int _ MeasurableSet.univ gU cU nU oU SU 1 zero_le_one c_u,
    boxT _ m0 0 Z0_int _ m1 gN cN nN oN SN _ (σ_pos 0).le c_nz,
    boxT _ m1 1 Z1_int _ MeasurableSet.univ gU cU nU oU SU 1 zero_le_one c_u]
  have p : ∀ i c (g : ℝ → ℝ), 0 ≤ c → (∀ t, 0 ≤ g t) →
      0 ≤ 1/2 * (1/2 * c + 1/2 * ∫ t, φ i t * g t) := fun i c g hc hg0 => by
    have := Inn i g hg0; positivity
  refine (ofReal_prod_ne (p _ _ _ (σ_pos 0).le nN) (p _ _ _ zero_le_one nU)
    (p _ _ _ (σ_pos 0).le nN) (p _ _ _ zero_le_one nU) ?_).symm
  simp only [gN, gU, mul_one, integral_φ]
  have := marginal_dependence
  unfold qs at this
  nlinarith


lemma F_univ (i : ℝ) : F Set.univ Set.univ i = 1 := by
  unfold F
  rw [TU_int i gU cU nU oU (fun t => ∫⁻ s in (Set.univ : Set ℝ), ENNReal.ofReal (leaf s t) ∂ν) SU,
    S_univ]
  have e : ∫ t, 1/2 * φ i t * gU t = 1/2 := by
    simp only [gU, mul_one]; rw [integral_const_mul, integral_φ, mul_one]
  rw [e, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- `lawG` is a probability measure. -/
theorem lawG_univ : lawG Set.univ = 1 := by
  have : (Set.univ : Set ((ℝ × ℝ) × ℝ)) = (Set.univ ×ˢ Set.univ) ×ˢ Set.univ := by simp
  rw [this, box_factor _ _ _ MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ,
    ZU_int (F Set.univ Set.univ), F_univ, F_univ, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

instance : IsProbabilityMeasure lawG := ⟨lawG_univ⟩

end
end ZI
