import Mathlib

namespace CB

lemma lt1 (a b : ℝ) (h : 0 < 1 - a ^ 2 - b ^ 2) : a < 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]

lemma sq_ones (x y : ℝ) (h : (1 - x) * (1 - x) + (1 - y) * (1 - y) = 0) : x = 1 ∧ y = 1 := by
  constructor <;> nlinarith [mul_self_nonneg (1 - x), mul_self_nonneg (1 - y)]

lemma step1 (s a b : ℝ) (h1 : 0 < s * (1 - a - b)) (h2 : 0 < s * (1 - b - a ^ 2 + a * b))
    (h3 : 0 < s * (1 - a - b ^ 2 + a * b)) (hc : 0 < 1 - a ^ 2 - b ^ 2) : 0 < s := by
  by_contra hneg
  have hle : s ≤ 0 := le_of_not_gt hneg
  have hs : s < 0 := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · rw [h, zero_mul] at h1; exact absurd h1 (lt_irrefl 0)
  have u1 : 1 - a - b < 0 := by
    by_contra h; push Not at h; nlinarith
  have u2 : 1 - b - a ^ 2 + a * b < 0 := by
    by_contra h; push Not at h; nlinarith
  have u3 : 1 - a - b ^ 2 + a * b < 0 := by
    by_contra h; push Not at h; nlinarith
  nlinarith [sq_nonneg (a - b)]

lemma step2 (s a : ℝ) (hs : 0 < s) (ha : a < 1)
    (h : 1 + 2 * s - 2 * s ^ 2 - a ^ 2 - 2 * a ^ 2 * s + 2 * a * s ^ 2 ≤ (1 * 1 - a ^ 2) * 1) :
    1 + a ≤ s := by
  have : 2 * s * (1 - a) * (1 + a - s) ≤ 0 := by nlinarith
  by_contra hh; push Not at hh
  have : 0 < 2 * s * (1 - a) * (1 + a - s) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith

lemma step3 (s a b : ℝ) (S1 : 1 + a ≤ s) (S2 : 1 + b ≤ s)
    (E : (s * (1 - a - b)) ^ 2 = (1 - a ^ 2 - b ^ 2) * (1 + 2 * s - 2 * s ^ 2))
    (hT : 0 ≤ 1 + 2 * s - 2 * s ^ 2) : s = 1 ∧ a = 0 ∧ b = 0 := by
  have hf : s ^ 2 * (1 - (a + b)) ^ 2 - (1 + 2 * s - 2 * s ^ 2) * (1 - (a + b) ^ 2 / 2) ≤ 0 := by
    nlinarith [mul_nonneg hT (sq_nonneg (a - b))]
  have hbr : 0 ≤ (2 * s - 2 - (a + b)) * (2 * s ^ 2 - (1 + 2 * s) * ((a + b) + (2 * s - 2)) / 2) := by
    apply mul_nonneg (by linarith)
    nlinarith
  have hid : s ^ 2 * (1 - (a + b)) ^ 2 - (1 + 2 * s - 2 * s ^ 2) * (1 - (a + b) ^ 2 / 2) - (s - 1) ^ 2
      = (2 * s - 2 - (a + b)) * (2 * s ^ 2 - (1 + 2 * s) * ((a + b) + (2 * s - 2)) / 2) := by ring
  have hs1 : s = 1 := by nlinarith [sq_nonneg (s - 1)]
  subst hs1
  have hu : a + b = 0 := by nlinarith
  exact ⟨rfl, by linarith, by linarith⟩

end CB
