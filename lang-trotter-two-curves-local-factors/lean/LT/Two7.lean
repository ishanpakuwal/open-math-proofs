import LT.Two6

open Finset BigOperators Classical

namespace LT

lemma R_step (k : ℕ) (w : ZMod (2 ^ (k + 1 + 1 + 1))) (n : ℕ) (hn : w.val = 4 * n) :
    R2 (k + 1 + 1 + 1) w = 2 ^ k * (4 ^ (k + 1 + 1) * 4 ^ (k + 1 + 1)) *
      (if pi8 k w = 0 then 88 else 84) +
      (2 ^ (k + 1) * (3 * 4 ^ (k + 1 + 1)) ^ 2 + 16 * (3 * 4 ^ (k + 1 + 1)) * 8 ^ (k + 1) +
        64 * R2 (k + 1) (n : ZMod (2 ^ (k + 1)))) := by
  have hw4 : (pi8 k w).val % 4 = 0 := by rw [pi8_mod4, hn]; omega
  have hwn : w = 4 * (n : ZMod (2 ^ (k + 1 + 1 + 1))) := by
    rw [← ZMod.natCast_zmod_val w, hn]; push_cast; ring
  unfold R2
  have hsplit : ∀ x : ZMod (2 ^ (k + 1 + 1 + 1)),
      (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) * Qcnt (2 ^ (k + 1 + 1 + 1)) (x - w) =
      (fun E : ZMod 8 => 4 ^ (k + 1 + 1) * 4 ^ (k + 1 + 1) *
        ((if E.val % 4 ≠ 0 then q8N E * q8N (E - pi8 k w) else 0 : ℕ) : ℚ)) (pi8 k x) +
      (if x.val % 4 = 0 then (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) * Qcnt (2 ^ (k + 1 + 1 + 1)) (x - w) else 0) := by
    intro x
    beta_reduce
    by_cases h : x.val % 4 = 0
    · rw [if_pos h, if_neg (by rw [pi8_mod4]; omega), Nat.cast_zero, mul_zero, zero_add]
    · rw [if_neg h, if_pos (by rw [pi8_mod4]; exact h), add_zero]
      have h2 : (x - w).val % 4 ≠ 0 := by
        rw [← pi8_mod4, map_sub]; exact D2 _ _ (by rw [pi8_mod4]; exact h) hw4
      rw [Qclass k x h, Qclass k _ h2, map_sub, q8_eq, q8_eq]; push_cast; ring
  rw [Finset.sum_congr rfl (fun x _ => hsplit x)]
  rw [Finset.sum_add_distrib]
  have hf := fib8 k (fun E : ZMod 8 => 4 ^ (k + 1 + 1) * 4 ^ (k + 1 + 1) *
        ((if E.val % 4 ≠ 0 then q8N E * q8N (E - pi8 k w) else 0 : ℕ) : ℚ))
  rw [hf, ← Finset.mul_sum, ← Nat.cast_sum, cls _ hw4]
  have hm := mul4 (k + 1) (fun x => (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) * Qcnt (2 ^ (k + 1 + 1 + 1)) (x - w))
  rw [hm]
  have hX : ∀ X : ZMod (2 ^ (k + 1 + 1 + 1)),
      (Qcnt (2 ^ (k + 1 + 1 + 1)) (4 * X) : ℚ) * Qcnt (2 ^ (k + 1 + 1 + 1)) (4 * X - w) =
      (fun z : ZMod (2 ^ (k + 1)) => (3 * 4 ^ (k + 1 + 1) + 8 * (Qcnt (2 ^ (k + 1)) z : ℚ)) *
        (3 * 4 ^ (k + 1 + 1) + 8 * (Qcnt (2 ^ (k + 1)) (z - n) : ℚ))) (pi2 (p := 2) (k + 1) X) := by
    intro X
    have e : 4 * X - w = 4 * (X - n) := by rw [hwn]; ring
    rw [e, Q4X (k + 1), Q4X (k + 1), map_sub, map_natCast]
  simp_rw [hX]
  have hfp := fiber_pi2 (p := 2) (k + 1) (fun z : ZMod (2 ^ (k + 1)) =>
    (3 * 4 ^ (k + 1 + 1) + 8 * (Qcnt (2 ^ (k + 1)) z : ℚ)) *
        (3 * 4 ^ (k + 1 + 1) + 8 * (Qcnt (2 ^ (k + 1)) (z - n) : ℚ)))
  rw [hfp]
  have hexp : ∀ z : ZMod (2 ^ (k + 1)), (3 * 4 ^ (k + 1 + 1) + 8 * (Qcnt (2 ^ (k + 1)) z : ℚ)) *
        (3 * 4 ^ (k + 1 + 1) + 8 * (Qcnt (2 ^ (k + 1)) (z - n) : ℚ)) =
      (3 * 4 ^ (k + 1 + 1)) ^ 2 + 8 * (3 * 4 ^ (k + 1 + 1)) * (Qcnt (2 ^ (k + 1)) (z - n) : ℚ) +
      8 * (3 * 4 ^ (k + 1 + 1)) * (Qcnt (2 ^ (k + 1)) z : ℚ) +
      64 * ((Qcnt (2 ^ (k + 1)) z : ℚ) * Qcnt (2 ^ (k + 1)) (z - n)) := by intro z; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum,
    shift_sum (n : ZMod (2 ^ (k + 1))) (fun z => (Qcnt (2 ^ (k + 1)) z : ℚ)), Qsum]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h8 : (8 : ℚ) ^ (k + 1) = ((2 ^ (k + 1) : ℕ) : ℚ) ^ 3 := by
    push_cast; rw [← pow_mul, show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm]
  rw [h8]
  split_ifs <;> push_cast <;> ring

end LT
