import LT.Two4

open Finset BigOperators Classical

namespace LT

noncomputable def R2 (m : ℕ) (w : ZMod (2 ^ m)) : ℚ :=
  ∑ x : ZMod (2 ^ m), (Qcnt (2 ^ m) x : ℚ) * Qcnt (2 ^ m) (x - w)

def q8N (E : ZMod 8) : ℕ := if E.val % 2 = 1 then (if E = 1 then 6 else if E = 5 then 4 else 3) else 3

lemma q8_eq (k : ℕ) (E : ZMod 8) : q8 k E = 4 ^ (k + 1 + 1) * (q8N E : ℚ) := by
  unfold q8 q8N o8; split_ifs <;> norm_num <;> ring

lemma base_gen (k : ℕ) (w : ZMod (2 ^ (k + 1 + 1 + 1))) (c : ZMod 8 → Prop) [DecidablePred c]
    (h1 : ∀ x : ZMod (2 ^ (k + 1 + 1 + 1)), c (pi8 k x) → (x - w).val % 4 ≠ 0)
    (h2 : ∀ x : ZMod (2 ^ (k + 1 + 1 + 1)), ¬ c (pi8 k x) → x.val % 4 ≠ 0) :
    R2 (k + 1 + 1 + 1) w = 8 ^ k * 4 ^ (k + 1 + 1) * ((∑ A : ZMod 8, ∑ B : ZMod 8, ∑ C : ZMod 8,
      ((if c (A ^ 2 + B * C) then q8N (A ^ 2 + B * C - pi8 k w) else 0) +
       (if ¬ c (A ^ 2 + B * C + pi8 k w) then q8N (A ^ 2 + B * C + pi8 k w) else 0) : ℕ)) : ℚ) := by
  unfold R2
  have hp : ∀ x : ZMod (2 ^ (k + 1 + 1 + 1)), (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) * Qcnt (2 ^ (k + 1 + 1 + 1)) (x - w) =
      (if c (pi8 k x) then (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) * q8 k (pi8 k x - pi8 k w) else 0) +
      (if ¬ c (pi8 k x) then q8 k (pi8 k x) * (Qcnt (2 ^ (k + 1 + 1 + 1)) (x - w) : ℚ) else 0) := by
    intro x
    by_cases hc : c (pi8 k x)
    · rw [if_pos hc, if_neg (not_not.mpr hc), add_zero, Qclass k _ (h1 x hc), map_sub]
    · rw [if_neg hc, if_pos hc, zero_add, Qclass k _ (h2 x hc)]
  simp_rw [hp]
  rw [Finset.sum_add_distrib]
  have hs : ∑ x : ZMod (2 ^ (k + 1 + 1 + 1)),
      (if ¬ c (pi8 k x) then q8 k (pi8 k x) * (Qcnt (2 ^ (k + 1 + 1 + 1)) (x - w) : ℚ) else 0) =
      ∑ y : ZMod (2 ^ (k + 1 + 1 + 1)),
      (if ¬ c (pi8 k y + pi8 k w) then q8 k (pi8 k y + pi8 k w) * (Qcnt (2 ^ (k + 1 + 1 + 1)) y : ℚ) else 0) := by
    refine (Fintype.sum_equiv (Equiv.addRight w) _ _ (fun y => ?_)).symm
    simp [map_add]
  rw [hs, ← Finset.sum_add_distrib]
  have hq : ∀ y : ZMod (2 ^ (k + 1 + 1 + 1)),
      (if c (pi8 k y) then (Qcnt (2 ^ (k + 1 + 1 + 1)) y : ℚ) * q8 k (pi8 k y - pi8 k w) else 0) +
      (if ¬ c (pi8 k y + pi8 k w) then q8 k (pi8 k y + pi8 k w) * (Qcnt (2 ^ (k + 1 + 1 + 1)) y : ℚ) else 0) =
      (Qcnt (2 ^ (k + 1 + 1 + 1)) y : ℚ) * (fun E : ZMod 8 =>
        (if c E then q8 k (E - pi8 k w) else 0) + (if ¬ c (E + pi8 k w) then q8 k (E + pi8 k w) else 0)) (pi8 k y) := by
    intro y; simp only; split_ifs <;> ring
  simp_rw [hq]
  have ht := trick k (fun E : ZMod 8 =>
        (if c E then q8 k (E - pi8 k w) else 0) + (if ¬ c (E + pi8 k w) then q8 k (E + pi8 k w) else 0))
  rw [ht]
  simp only [q8_eq]
  push_cast
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A _
  apply Finset.sum_congr rfl; intro B _
  apply Finset.sum_congr rfl; intro C _
  split_ifs <;> ring

end LT
