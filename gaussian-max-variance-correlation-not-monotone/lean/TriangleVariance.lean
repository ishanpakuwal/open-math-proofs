import Mathlib

/-!
Triangle inequality behind the counterexample to Huang's Conjecture 1 (SPL 2023).
With Var(max) = 1 + A/π − P²/(8π) (Gaussian part, by hand), the variance drops
iff 8·A_Y − P_Y² < 8·A_X − P_X².
Sides: a = 1 (ρ₁₃ = 1/2), b = 1/2 (ρ₂₃ = 7/8), c_X = 3/5 (ρ₁₂ = 41/50), c_Y = 11/20 (ρ₁₂ = 679/800).
-/

namespace GVM

/-- 16·(area)² by Heron, in terms of the side lengths. -/
def heron16 (a b c : ℝ) : ℝ := 2*(a^2*b^2 + a^2*c^2 + b^2*c^2) - (a^4 + b^4 + c^4)

/-- The quantity 8A − P², with A = √(heron16)/4. -/
noncomputable def F (a b c : ℝ) : ℝ := 2 * Real.sqrt (heron16 a b c) - (a + b + c)^2

/-- Side length from a correlation: d = √(2(1−ρ)); for the chosen ρ's these are rational. -/
lemma side_13 : Real.sqrt (2*(1 - 1/2)) = 1 := by norm_num
lemma side_23 : Real.sqrt (2*(1 - 7/8)) = 1/2 := by
  rw [show (2:ℝ)*(1-7/8) = (1/2)^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
lemma side_X : Real.sqrt (2*(1 - 41/50)) = 3/5 := by
  rw [show (2:ℝ)*(1-41/50) = (3/5)^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
lemma side_Y : Real.sqrt (2*(1 - 679/800)) = 11/20 := by
  rw [show (2:ℝ)*(1-679/800) = (11/20)^2 by norm_num]; exact Real.sqrt_sq (by norm_num)

/-- Correlation ordering: Σ_Y ≥ Σ_X entrywise, all entries nonnegative. -/
lemma corr_order : (0:ℝ) ≤ 41/50 ∧ (41/50:ℝ) ≤ 679/800 ∧ (679/800:ℝ) < 1 := by norm_num

/-- Both correlation matrices are positive definite (leading minors). -/
lemma posdef_X : (0:ℝ) < 1 - (41/50)^2 ∧
    (0:ℝ) < 1 - (41/50)^2 - (1/2)^2 - (7/8)^2 + 2*(41/50)*(1/2)*(7/8) := by norm_num
lemma posdef_Y : (0:ℝ) < 1 - (679/800)^2 ∧
    (0:ℝ) < 1 - (679/800)^2 - (1/2)^2 - (7/8)^2 + 2*(679/800)*(1/2)*(7/8) := by norm_num

/-- The geometric identity used in the proof: the three tie contributions sum to 16A². -/
lemma tie_sum (a b c : ℝ) :
    c^2*(a^2+b^2-c^2) + a^2*(b^2+c^2-a^2) + b^2*(a^2+c^2-b^2) = heron16 a b c := by
  unfold heron16; ring

lemma hX : heron16 1 (1/2) (3/5) = 2079/10000 := by unfold heron16; norm_num
lemma hY : heron16 1 (1/2) (11/20) = 16359/160000 := by unfold heron16; norm_num

/-- The main inequality: 8A − P² is strictly smaller for Σ_Y than for Σ_X. -/
theorem main : F 1 (1/2) (11/20) < F 1 (1/2) (3/5) := by
  unfold F; rw [hX, hY]
  have h1 : Real.sqrt (16359/160000) < 32/100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : (455/1000 : ℝ) < Real.sqrt (2079/10000) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

end GVM

