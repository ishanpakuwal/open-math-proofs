import Mathlib

namespace CircleRound

/-- Arc-length metric on `S¹ = [0,2)` (antipodal points at distance 1). -/
noncomputable def δ (x y : ℝ) : ℝ := min |x - y| (2 - |x - y|)

/-- Roundness `p` (Doust–Weston, Definition 2.1(1)). -/
def HasRoundness (X : Set ℝ) (p : ℝ) : Prop :=
  ∀ a₁ ∈ X, ∀ a₂ ∈ X, ∀ b₁ ∈ X, ∀ b₂ ∈ X,
    δ a₁ a₂ ^ p + δ b₁ b₂ ^ p ≤ δ a₁ b₁ ^ p + δ a₁ b₂ ^ p + δ a₂ b₁ ^ p + δ a₂ b₂ ^ p

/-- Key inequality: if `e = r w` with `r ≥ ρ`, `u ≤ κ w`, `ρ^p > 2 + 2 κ^p`, then `e^p > 2 w^p + 2 u^p`. -/
theorem key {e w u ρ κ p : ℝ} (hw : 0 < w) (hu : 0 ≤ u) (hp : 0 < p) (hκ : 0 ≤ κ)
    (hρ : 1 ≤ ρ) (he : ρ * w ≤ e) (huk : u ≤ κ * w) (h : 2 + 2 * κ ^ p < ρ ^ p) :
    2 * w ^ p + 2 * u ^ p < e ^ p := by
  have h1 : (ρ * w) ^ p ≤ e ^ p := Real.rpow_le_rpow (by positivity) he hp.le
  have h2 : u ^ p ≤ (κ * w) ^ p := Real.rpow_le_rpow hu huk hp.le
  rw [Real.mul_rpow (by linarith) hw.le] at h1
  rw [Real.mul_rpow hκ hw.le] at h2
  have hwp : 0 < w ^ p := Real.rpow_pos_of_pos hw p
  nlinarith

theorem pow_bound_29 {p : ℝ} (hp : 29 / 2 ≤ p) : 2 + 2 * (1 / 20 : ℝ) ^ p < (21 / 20 : ℝ) ^ p := by
  have h1 : (21 / 20 : ℝ) ^ (29 / 2 : ℝ) ≤ (21 / 20 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
  have h2 : ((21 / 20 : ℝ) ^ (29 / 2 : ℝ)) ^ (2 : ℕ) = (21 / 20 : ℝ) ^ (29 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h3 : (2.01 : ℝ) < (21 / 20 : ℝ) ^ (29 / 2 : ℝ) := by
    have hpos : 0 ≤ (21 / 20 : ℝ) ^ (29 / 2 : ℝ) := by positivity
    by_contra hc; push Not at hc
    have : ((21 / 20 : ℝ) ^ (29 / 2 : ℝ)) ^ (2 : ℕ) ≤ (2.01 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hpos hc 2
    rw [h2] at this; norm_num at this
  have h4 : (1 / 20 : ℝ) ^ p ≤ (1 / 20 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have h5 : (1 / 20 : ℝ) ^ (2 : ℝ) = 1 / 400 := by norm_num [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  linarith

/-- The four-point set of Doust–Weston's second example (`X = {50,55,163,168}/109`, the
"tweak" of Enflo's example with inequalities `2·105^p ≤ 2·5^p + 108^p + 100^p`, ...). -/
noncomputable def Xtweak : Set ℝ := {50 / 109, 55 / 109, 163 / 109, 168 / 109}

/-- It has **no** roundness `p` for any `p ≥ 29/2`; in particular not for `p ≈ 14.6394`. -/
theorem tweak_no_roundness (p : ℝ) (hp : 29 / 2 ≤ p) : ¬ HasRoundness Xtweak p := by
  intro h
  have := h (50 / 109) (by simp [Xtweak]) (163 / 109) (by simp [Xtweak]) (168 / 109) (by simp [Xtweak])
    (168 / 109) (by simp [Xtweak])
  have d1 : δ (50 / 109) (163 / 109) = 105 / 109 := by
    unfold δ; rw [show (50 / 109 : ℝ) - 163 / 109 = -(113 / 109) by norm_num, abs_neg,
      abs_of_pos (by norm_num)]; norm_num
  have d2 : δ (168 / 109) (168 / 109) = 0 := by unfold δ; simp
  have d3 : δ (50 / 109) (168 / 109) = 100 / 109 := by
    unfold δ; rw [show (50 / 109 : ℝ) - 168 / 109 = -(118 / 109) by norm_num, abs_neg,
      abs_of_pos (by norm_num)]; norm_num
  have d4 : δ (163 / 109) (168 / 109) = 5 / 109 := by
    unfold δ; rw [show (163 / 109 : ℝ) - 168 / 109 = -(5 / 109) by norm_num, abs_neg,
      abs_of_pos (by norm_num)]; norm_num
  rw [d1, d2, d3, d4, Real.zero_rpow (by linarith)] at this
  have k := key (e := 105 / 109) (w := 100 / 109) (u := 5 / 109) (ρ := 21 / 20) (κ := 1 / 20)
    (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pow_bound_29 hp)
  linarith

theorem pow_bound_40 {p : ℝ} (hp : 40 ≤ p) : 2 + 2 * (1 / 20 : ℝ) ^ p < (54 / 53 : ℝ) ^ p := by
  have h1 : (54 / 53 : ℝ) ^ (40 : ℝ) ≤ (54 / 53 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
  have h3 : (54 / 53 : ℝ) ^ (40 : ℝ) = (54 / 53 : ℝ) ^ (40 : ℕ) := by
    rw [show (40:ℝ) = ((40:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h3' : (2.01 : ℝ) < (54 / 53 : ℝ) ^ (40 : ℕ) := by norm_num
  have h4 : (1 / 20 : ℝ) ^ p ≤ (1 / 20 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have h5 : (1 / 20 : ℝ) ^ (2 : ℝ) = 1 / 400 := by norm_num [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  linarith

/-- The family `X_t = {t, 55/109, 163/109, 2 - t}` of Doust–Weston's closing remark. -/
noncomputable def Xfam (t : ℝ) : Set ℝ := {t, 55 / 109, 163 / 109, 2 - t}

/-- For `50/109 ≤ t ≤ 53/109`, `X_t` has no roundness `p` for any `p ≥ 40`: there is no
upper interval of roundness moving off to infinity as `t → 53/109`. -/
theorem fam_no_roundness (t : ℝ) (ht1 : 50 / 109 ≤ t) (ht2 : t ≤ 53 / 109) (p : ℝ) (hp : 40 ≤ p) :
    ¬ HasRoundness (Xfam t) p := by
  intro h
  have := h t (by simp [Xfam]) (163 / 109) (by simp [Xfam]) (2 - t) (by simp [Xfam])
    (2 - t) (by simp [Xfam])
  have d1 : δ t (163 / 109) = 55 / 109 + t := by
    unfold δ; rw [abs_of_neg (by linarith)]
    rw [min_eq_right (by linarith)]; ring
  have d2 : δ (2 - t) (2 - t) = 0 := by unfold δ; simp
  have d3 : δ t (2 - t) = 2 * t := by
    unfold δ; rw [abs_of_neg (by linarith)]
    rw [min_eq_right (by linarith)]; ring
  have d4 : δ (163 / 109) (2 - t) = 55 / 109 - t := by
    unfold δ; rw [abs_of_neg (by linarith)]
    rw [min_eq_left (by linarith)]; ring
  rw [d1, d2, d3, d4, Real.zero_rpow (by linarith)] at this
  have k := key (e := 55 / 109 + t) (w := 2 * t) (u := 55 / 109 - t) (ρ := 54 / 53) (κ := 1 / 20)
    (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by nlinarith) (by nlinarith) (pow_bound_40 hp)
  linarith

end CircleRound

#print axioms CircleRound.tweak_no_roundness
#print axioms CircleRound.fam_no_roundness
