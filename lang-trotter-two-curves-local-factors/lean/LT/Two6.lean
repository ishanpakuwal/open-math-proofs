import LT.Two5

open Finset BigOperators Classical

namespace LT

lemma ev0 : ∀ W : ZMod 8, W.val % 2 = 1 → (∑ A : ZMod 8, ∑ B : ZMod 8, ∑ C : ZMod 8,
      ((if (A ^ 2 + B * C).val % 2 = 0 then q8N (A ^ 2 + B * C - W) else 0) +
       (if ¬ ((A ^ 2 + B * C + W).val % 2 = 0) then q8N (A ^ 2 + B * C + W) else 0) : ℕ)) = 2048 := by
  decide +kernel

lemma ev1 : ∀ W : ZMod 8, W.val % 4 = 2 → (∑ A : ZMod 8, ∑ B : ZMod 8, ∑ C : ZMod 8,
      ((if (A ^ 2 + B * C).val % 4 ≠ 2 then q8N (A ^ 2 + B * C - W) else 0) +
       (if ¬ ((A ^ 2 + B * C + W).val % 4 ≠ 2) then q8N (A ^ 2 + B * C + W) else 0) : ℕ)) = 1920 := by
  decide +kernel

lemma cls : ∀ W : ZMod 8, W.val % 4 = 0 → (∑ E : ZMod 8, (if E.val % 4 ≠ 0 then q8N E * q8N (E - W) else 0) : ℕ) =
    if W = 0 then 88 else 84 := by decide

lemma D0 : ∀ X W : ZMod 8, X.val % 2 = 0 → W.val % 2 = 1 → (X - W).val % 4 ≠ 0 := by decide
lemma D1 : ∀ X W : ZMod 8, X.val % 4 ≠ 2 → W.val % 4 = 2 → (X - W).val % 4 ≠ 0 := by decide
lemma D2 : ∀ X W : ZMod 8, X.val % 4 ≠ 0 → W.val % 4 = 0 → (X - W).val % 4 ≠ 0 := by decide

noncomputable def f2 (j : ℕ) : ℚ := if j = 0 then 1 else 13 / 12 - 7 / (12 * 4 ^ j)

lemma pow_id (k : ℕ) : (8 : ℚ) ^ k * 4 ^ (k + 1 + 1) * 2048 = 32 ^ (k + 1 + 1 + 1) := by
  rw [show (8 : ℚ) = 2 ^ 3 by norm_num, show (4 : ℚ) = 2 ^ 2 by norm_num, show (32 : ℚ) = 2 ^ 5 by norm_num,
    show (2048 : ℚ) = 2 ^ 11 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1; ring

lemma R_base0 (k : ℕ) (w : ZMod (2 ^ (k + 1 + 1 + 1))) (hw : w.val % 2 = 1) :
    R2 (k + 1 + 1 + 1) w = 32 ^ (k + 1 + 1 + 1) * f2 0 := by
  have hw8 : (pi8 k w).val % 2 = 1 := by rw [pi8_mod2]; exact hw
  rw [base_gen k w (fun E => E.val % 2 = 0)]
  · simp only [← Nat.cast_sum]; rw [ev0 _ hw8, f2, if_pos rfl, ← pow_id]; push_cast; ring
  · intro x hx; rw [← pi8_mod4, map_sub]; exact D0 _ _ hx hw8
  · intro x hx; rw [pi8_mod2] at hx; omega

lemma R_base1 (k : ℕ) (w : ZMod (2 ^ (k + 1 + 1 + 1))) (hw : w.val % 4 = 2) :
    R2 (k + 1 + 1 + 1) w = 32 ^ (k + 1 + 1 + 1) * f2 1 := by
  have hw8 : (pi8 k w).val % 4 = 2 := by rw [pi8_mod4]; exact hw
  rw [base_gen k w (fun E => E.val % 4 ≠ 2)]
  · simp only [← Nat.cast_sum]; rw [ev1 _ hw8, f2, if_neg one_ne_zero]
    have := pow_id k
    have e : (32 : ℚ) ^ (k + 1 + 1 + 1) * (13 / 12 - 7 / (12 * 4 ^ 1)) =
        (8 : ℚ) ^ k * 4 ^ (k + 1 + 1) * 2048 * (15 / 16) := by rw [this]; norm_num
    rw [e]; push_cast; ring
  · intro x hx; rw [← pi8_mod4, map_sub]; exact D1 _ _ hx hw8
  · intro x hx; simp only [not_not] at hx; rw [pi8_mod4] at hx; omega

end LT
