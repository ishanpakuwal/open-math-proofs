import LT.Two7

open Finset BigOperators Classical

namespace LT

lemma alg_step (t s : ℚ) (hs : s ≠ 0) (i : ℕ) :
    (32 : ℚ) ^ 5 * t ^ 5 * f2 (i + 2) =
      4 * t * (256 * t ^ 2 * (256 * t ^ 2)) * (if i = 0 then 84 else 88) +
      (8 * t * (3 * (256 * t ^ 2)) ^ 2 + 16 * (3 * (256 * t ^ 2)) * (512 * t ^ 3) +
        64 * ((32 : ℚ) ^ 3 * t ^ 5 * f2 i)) := by
  unfold f2
  by_cases h0 : i = 0
  · subst h0; norm_num; ring
  · rw [if_neg (by omega), if_neg h0, if_neg h0, pow_add]
    field_simp; ring

theorem Rform : ∀ k j u : ℕ, ∀ w : ZMod (2 ^ (k + 1 + 1 + 1)), w.val = 2 ^ j * u → u % 2 = 1 → j ≤ k →
    R2 (k + 1 + 1 + 1) w = 32 ^ (k + 1 + 1 + 1) * f2 j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro j u w hw hu hj
    rcases j with _ | _ | i
    · apply R_base0; rw [hw]; simpa using hu
    · apply R_base1; rw [hw]; omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have hn : w.val = 4 * (2 ^ i * u) := by rw [hw]; ring
      rw [R_step (k' + 2) w (2 ^ i * u) hn]
      have hlt : 2 ^ i * u < 2 ^ (k' + 2 + 1) := by
        have := ZMod.val_lt w
        have e : 2 ^ (k' + 2 + 1 + 1 + 1) = 4 * 2 ^ (k' + 2 + 1) := by ring
        omega
      have hv : ((2 ^ i * u : ℕ) : ZMod (2 ^ (k' + 1 + 1 + 1))).val = 2 ^ i * u := by
        rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt hlt
      have hR : R2 (k' + 2 + 1) ((2 ^ i * u : ℕ) : ZMod (2 ^ (k' + 2 + 1))) =
          32 ^ (k' + 1 + 1 + 1) * f2 i := IH k' (by omega) i u _ hv hu (by omega)
      rw [hR]
      have hV : (pi8 (k' + 2) w = 0) ↔ i ≠ 0 := by
        rw [← ZMod.val_eq_zero, pi8_val, hw]
        rcases i with _ | i
        · simp; omega
        · simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, iff_true]
          rw [show 2 ^ (i + 1 + 2) * u = 8 * (2 ^ i * u) by ring]; simp
      have hs : (4 : ℚ) ^ i ≠ 0 := by positivity
      have key := alg_step ((2 : ℚ) ^ k') (4 ^ i) hs i
      have hq : ∀ b : ℕ, ((2 : ℚ) ^ b) ^ k' = ((2 : ℚ) ^ k') ^ b := by
        intro b; rw [← pow_mul, ← pow_mul, mul_comm]
      have hif : (if pi8 (k' + 2) w = 0 then (88 : ℚ) else 84) = if i = 0 then 84 else 88 := by
        by_cases h : i = 0
        · rw [if_neg (by rw [hV]; simpa using h), if_pos h]
        · rw [if_pos (hV.mpr h), if_neg h]
      have h2a : (2 : ℚ) ^ (k' + 2) = 4 * 2 ^ k' := by ring
      have h2b : (2 : ℚ) ^ (k' + 2 + 1) = 8 * 2 ^ k' := by ring
      have h4 : (4 : ℚ) ^ (k' + 2 + 1 + 1) = 256 * (2 ^ k') ^ 2 := by
        rw [← hq 2]; norm_num; ring
      have h8 : (8 : ℚ) ^ (k' + 2 + 1) = 512 * (2 ^ k') ^ 3 := by
        rw [← hq 3]; norm_num; ring
      have h32a : (32 : ℚ) ^ (k' + 2 + 1 + 1 + 1) = 32 ^ 5 * (2 ^ k') ^ 5 := by
        rw [← hq 5]; norm_num; ring
      have h32b : (32 : ℚ) ^ (k' + 1 + 1 + 1) = 32 ^ 3 * (2 ^ k') ^ 5 := by
        rw [← hq 5]; norm_num; ring
      rw [hif, h2a, h2b, h4, h8, h32a, h32b]
      linear_combination (-1 : ℚ) * key

end LT
