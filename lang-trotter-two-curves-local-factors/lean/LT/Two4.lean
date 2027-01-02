import LT.Two3

open Finset BigOperators Classical

namespace LT

lemma Qsum (N : ℕ) [NeZero N] : ∑ d : ZMod N, (Qcnt N d : ℚ) = (N : ℚ) ^ 3 := by
  simp_rw [Qcnt_sum]
  rw [Finset.sum_comm]
  have : ∀ a : ZMod N, ∑ d : ZMod N, ∑ b : ZMod N, ∑ c : ZMod N,
      (if a ^ 2 + b * c = d then (1 : ℚ) else 0) = (N : ℚ) ^ 2 := by
    intro a; rw [Finset.sum_comm]
    have : ∀ b : ZMod N, ∑ d : ZMod N, ∑ c : ZMod N, (if a ^ 2 + b * c = d then (1 : ℚ) else 0) = N := by
      intro b; rw [Finset.sum_comm]; simp [ZMod.card]
    simp_rw [this]; simp [ZMod.card]; ring
  simp_rw [this]; simp [ZMod.card]; ring

lemma shift_sum {N : ℕ} [NeZero N] (w : ZMod N) (f : ZMod N → ℚ) :
    ∑ x : ZMod N, f (x - w) = ∑ x : ZMod N, f x :=
  Fintype.sum_equiv (Equiv.subRight w) _ _ (fun x => rfl)

lemma trick (k : ℕ) (H : ZMod 8 → ℚ) :
    ∑ x : ZMod (2 ^ (k + 1 + 1 + 1)), (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) * H (pi8 k x) =
      8 ^ k * ∑ A : ZMod 8, ∑ B : ZMod 8, ∑ C : ZMod 8, H (A ^ 2 + B * C) := by
  simp_rw [Qcnt_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e1 : ∀ a : ZMod (2 ^ (k + 1 + 1 + 1)), ∑ x : ZMod (2 ^ (k + 1 + 1 + 1)), ∑ b : ZMod (2 ^ (k + 1 + 1 + 1)),
      ∑ c : ZMod (2 ^ (k + 1 + 1 + 1)), (if a ^ 2 + b * c = x then (1 : ℚ) else 0) * H (pi8 k x) =
      ∑ b : ZMod (2 ^ (k + 1 + 1 + 1)), ∑ c : ZMod (2 ^ (k + 1 + 1 + 1)),
        H (pi8 k a ^ 2 + pi8 k b * pi8 k c) := by
    intro a; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]; simp [map_add, map_mul, map_pow]
  simp_rw [e1]
  have h1 : ∀ a b : ZMod (2 ^ (k + 1 + 1 + 1)), ∑ c : ZMod (2 ^ (k + 1 + 1 + 1)),
      H (pi8 k a ^ 2 + pi8 k b * pi8 k c) = 2 ^ k * ∑ C : ZMod 8, H (pi8 k a ^ 2 + pi8 k b * C) := by
    intro a b; exact fib8 k (fun C => H (pi8 k a ^ 2 + pi8 k b * C))
  simp_rw [h1, ← Finset.mul_sum]
  have h2 : ∀ a : ZMod (2 ^ (k + 1 + 1 + 1)), ∑ b : ZMod (2 ^ (k + 1 + 1 + 1)),
      ∑ C : ZMod 8, H (pi8 k a ^ 2 + pi8 k b * C) = 2 ^ k * ∑ B : ZMod 8, ∑ C : ZMod 8, H (pi8 k a ^ 2 + B * C) := by
    intro a; exact fib8 k (fun B => ∑ C : ZMod 8, H (pi8 k a ^ 2 + B * C))
  simp_rw [h2, ← Finset.mul_sum]
  have h3 := fib8 k (fun A => ∑ B : ZMod 8, ∑ C : ZMod 8, H (A ^ 2 + B * C))
  rw [h3]
  have : (8 : ℚ) ^ k = 2 ^ k * 2 ^ k * 2 ^ k := by rw [← mul_pow, ← mul_pow]; norm_num
  rw [this]; ring

lemma mul4 (k : ℕ) (F : ZMod (2 ^ (k + 1 + 1)) → ℚ) :
    ∑ x : ZMod (2 ^ (k + 1 + 1)), (if x.val % 4 = 0 then F x else 0) =
      (1 / 4) * ∑ X : ZMod (2 ^ (k + 1 + 1)), F (4 * X) := by
  have hN : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
  rw [← sum_range_zmodN, ← sum_range_zmodN]
  have hl : ∑ n ∈ range (2 ^ (k + 1 + 1)), (if (n : ZMod (2 ^ (k + 1 + 1))).val % 4 = 0 then
      F (n : ZMod (2 ^ (k + 1 + 1))) else 0) =
      ∑ n ∈ range (2 ^ (k + 1 + 1)), (if n % 4 = 0 then F (n : ZMod (2 ^ (k + 1 + 1))) else 0) := by
    apply Finset.sum_congr rfl; intro n hn
    rw [ZMod.val_cast_of_lt (Finset.mem_range.mp hn)]
  rw [hl, show range (2 ^ (k + 1 + 1)) = range (4 * 2 ^ k) by rw [hN], sum_range_mul]
  have hin : ∀ q, ∑ r ∈ range 4, (if (r + 4 * q) % 4 = 0 then
      F ((r + 4 * q : ℕ) : ZMod (2 ^ (k + 1 + 1))) else 0) = F (((4 * q : ℕ)) : ZMod (2 ^ (k + 1 + 1))) := by
    intro q; simp [Finset.sum_range_succ, Nat.add_mul_mod_self_left]
  simp_rw [hin]
  rw [show range (4 * 2 ^ k) = range (2 ^ k * 4) by rw [mul_comm], sum_range_mul]
  have hq : ∀ q, ∑ r ∈ range (2 ^ k), F (4 * ((r + 2 ^ k * q : ℕ) : ZMod (2 ^ (k + 1 + 1)))) =
      ∑ r ∈ range (2 ^ k), F (((4 * r : ℕ)) : ZMod (2 ^ (k + 1 + 1))) := by
    intro q; apply Finset.sum_congr rfl; intro r _; congr 1
    have : (4 : ZMod (2 ^ (k + 1 + 1))) * (2 ^ k * q) = ((2 ^ (k + 1 + 1) : ℕ) : ZMod (2 ^ (k + 1 + 1))) * q := by
      push_cast; ring
    push_cast; rw [mul_add, this, ZMod.natCast_self, zero_mul, add_zero]
  simp_rw [hq]; simp

/-- value of Q on classes not divisible by 4 -/
noncomputable def q8 (k : ℕ) (E : ZMod 8) : ℚ := if E.val % 2 = 1 then 4 ^ (k + 1 + 1) * o8 E else 3 * 4 ^ (k + 1 + 1)

lemma pi8_mod2 (k : ℕ) (x : ZMod (2 ^ (k + 1 + 1 + 1))) : (pi8 k x).val % 2 = x.val % 2 := by
  rw [pi8_val, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 8)]

lemma pi8_mod4 (k : ℕ) (x : ZMod (2 ^ (k + 1 + 1 + 1))) : (pi8 k x).val % 4 = x.val % 4 := by
  rw [pi8_val, Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 8)]

lemma Qclass (k : ℕ) (x : ZMod (2 ^ (k + 1 + 1 + 1))) (hx : x.val % 4 ≠ 0) :
    (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) = q8 k (pi8 k x) := by
  unfold q8
  rw [pi8_mod2]
  by_cases h : x.val % 2 = 1
  · rw [if_pos h, Q2_odd k x h]
  · rw [if_neg h]
    have hpi : pi (p := 2) (k + 1 + 1) x = 0 := by rw [pi_zero_iff]; omega
    rw [Q2_even (k + 1) x hpi, if_neg]
    · ring
    · intro h4; apply hx; obtain ⟨c, hc⟩ := h4; rw [hc]; norm_num [Nat.mul_mod_right]

lemma Q4X (k : ℕ) (X : ZMod (2 ^ (k + 1 + 1))) :
    (Qcnt (2 ^ (k + 1 + 1)) (4 * X) : ℚ) = 3 * 4 ^ (k + 1) + 8 * (Qcnt (2 ^ k) (pi2 (p := 2) k X) : ℚ) := by
  have h4 : (4 : ZMod (2 ^ (k + 1 + 1))) * X = ((2 : ℕ) : ZMod (2 ^ (k + 1 + 1))) ^ 2 * X := by norm_num
  have hv := val_p2 (p := 2) k X
  rw [← h4] at hv
  have hpi : pi (p := 2) (k + 1) (4 * X) = 0 := by
    rw [pi_zero_iff, hv]; omega
  rw [Q2_even k _ hpi, if_pos ⟨_, hv⟩, hv, Nat.mul_div_cancel_left _ (by norm_num)]
  congr 3
  rw [pi2, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [ZMod.natCast_mod]

end LT
