import LT.Two2

open Finset BigOperators Classical

namespace LT

lemma rt_rN (k : ℕ) (u : ZMod (2 ^ (k + 1))) : rt (p := 2) k u = rN (k + 1) u.val := by
  unfold rt rN
  rw [← sum_range_zmodN]
  apply Finset.sum_congr rfl; intro n _
  have : ((n : ZMod (2 ^ (k + 1))) ^ 2 = u) ↔ n ^ 2 % 2 ^ (k + 1) = u.val % 2 ^ (k + 1) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u, ← Nat.cast_pow]
    exact ZMod.natCast_eq_natCast_iff' _ _ _
  simp only [this]

lemma d8 (k : ℕ) : 8 ∣ 2 ^ (k + 1 + 1 + 1) := ⟨2 ^ k, by ring⟩

noncomputable def pi8 (k : ℕ) : ZMod (2 ^ (k + 1 + 1 + 1)) →+* ZMod 8 := ZMod.castHom (d8 k) (ZMod 8)

lemma pi8_val (k : ℕ) (x : ZMod (2 ^ (k + 1 + 1 + 1))) : (pi8 k x).val = x.val % 8 := by
  rw [pi8, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

lemma pi_zero_iff (k : ℕ) (x : ZMod (2 ^ (k + 1))) : pi (p := 2) k x = 0 ↔ x.val % 2 = 0 := by
  rw [pi_eq_val, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

lemma fib8 (k : ℕ) (g : ZMod 8 → ℚ) :
    ∑ x : ZMod (2 ^ (k + 1 + 1 + 1)), g (pi8 k x) = 2 ^ k * ∑ y : ZMod 8, g y := by
  have := fib 8 (2 ^ (k + 1 + 1 + 1)) (2 ^ k) (by ring) (d8 k) g
  rw [pi8]; exact_mod_cast this

lemma cnt8 : ∀ e : ZMod 8, (∑ B : ZMod 8, ∑ C : ZMod 8,
    (if (B.val % 2 = 0 ∧ C.val % 2 = 0) ∧ e - B * C = 1 then 1 else 0) : ℕ) =
    if e = 1 then 12 else if e = 5 then 4 else 0 := by decide

/-- odd classes: o8 -/
def o8 (e : ZMod 8) : ℚ := if e = 1 then 6 else if e = 5 then 4 else 3

lemma Q2_odd (k : ℕ) (d : ZMod (2 ^ (k + 1 + 1 + 1))) (hd : d.val % 2 = 1) :
    (Qcnt (2 ^ (k + 1 + 1 + 1)) d : ℚ) = 4 ^ (k + 1 + 1) * o8 (pi8 k d) := by
  rw [Q2_base (k + 1 + 1) d]
  have hsum : ∀ b c : ZMod (2 ^ (k + 1 + 1 + 1)),
      (if pi (p := 2) (k + 1 + 1) b = 0 ∧ pi (p := 2) (k + 1 + 1) c = 0 then
        rt (p := 2) (k + 1 + 1) (d - b * c) else 0) =
      (fun B C : ZMod 8 => if (B.val % 2 = 0 ∧ C.val % 2 = 0) ∧ pi8 k d - B * C = 1 then (4 : ℚ) else 0)
        (pi8 k b) (pi8 k c) := by
    intro b c
    simp only [pi_zero_iff, pi8_val, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 8)]
    by_cases hbc : b.val % 2 = 0 ∧ c.val % 2 = 0
    · have hodd : (d - b * c).val % 2 = 1 := by
        have h1 : pi (p := 2) (k + 1 + 1) (d - b * c) = pi (p := 2) (k + 1 + 1) d := by
          rw [map_sub, map_mul, (pi_zero_iff _ b).mpr hbc.1, zero_mul, sub_zero]
        have h2 : pi (p := 2) (k + 1 + 1) d ≠ 0 := by rw [ne_eq, pi_zero_iff]; omega
        rw [← h1, ne_eq, pi_zero_iff] at h2; omega
      rw [if_pos hbc, rt_rN, rN_val k _ hodd]
      have : ((d - b * c).val % 8 = 1) ↔ (pi8 k d - pi8 k b * pi8 k c = 1) := by
        rw [← map_mul, ← map_sub, ← pi8_val]
        constructor
        · intro h; rw [← ZMod.natCast_zmod_val (pi8 k (d - b * c)), h]; rfl
        · intro h; rw [h]; rfl
      by_cases h8 : (d - b * c).val % 8 = 1
      · rw [if_pos h8, if_pos ⟨hbc, this.mp h8⟩]
      · rw [if_neg h8, if_neg (fun h => h8 (this.mpr h.2))]
    · rw [if_neg hbc, if_neg (fun h => hbc h.1)]
  simp_rw [hsum]
  have h1 : ∀ b : ZMod (2 ^ (k + 1 + 1 + 1)), ∑ c : ZMod (2 ^ (k + 1 + 1 + 1)),
      (fun B C : ZMod 8 => if (B.val % 2 = 0 ∧ C.val % 2 = 0) ∧ pi8 k d - B * C = 1 then (4 : ℚ) else 0)
        (pi8 k b) (pi8 k c) = 2 ^ k * ∑ C : ZMod 8,
      (if ((pi8 k b).val % 2 = 0 ∧ C.val % 2 = 0) ∧ pi8 k d - pi8 k b * C = 1 then (4 : ℚ) else 0) := by
    intro b; exact fib8 k (fun C => if ((pi8 k b).val % 2 = 0 ∧ C.val % 2 = 0) ∧
      pi8 k d - pi8 k b * C = 1 then (4 : ℚ) else 0)
  try simp only at h1
  simp_rw [h1, ← Finset.mul_sum]
  have h2 := fib8 k (fun B => ∑ C : ZMod 8,
      (if (B.val % 2 = 0 ∧ C.val % 2 = 0) ∧ pi8 k d - B * C = 1 then (4 : ℚ) else 0))
  try simp only at h2
  rw [h2]
  have hc := congrArg (fun n : ℕ => (n : ℚ)) (cnt8 (pi8 k d))
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hc
  have h4 : ∑ B : ZMod 8, ∑ C : ZMod 8,
      (if (B.val % 2 = 0 ∧ C.val % 2 = 0) ∧ pi8 k d - B * C = 1 then (4 : ℚ) else 0) =
      4 * ∑ B : ZMod 8, ∑ C : ZMod 8,
      (if (B.val % 2 = 0 ∧ C.val % 2 = 0) ∧ pi8 k d - B * C = 1 then (1 : ℚ) else 0) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro C _
    split_ifs <;> norm_num
  rw [h4, hc, o8]
  have e4 : (4 : ℚ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  split_ifs <;> push_cast <;> rw [show k + 1 + 1 = k + 2 by ring, pow_add, e4] <;> ring

end LT
