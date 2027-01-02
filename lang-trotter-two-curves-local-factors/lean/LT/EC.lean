import LT.Rec

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

lemma eps_one' {k y : ℕ} (hk : 2 ≤ k) (hy : (y : ZMod p) ≠ 0) :
    eps p k (p * y) = lam p / p := by
  rw [eps_one one_lt hk (fun h => hy (cast_zero_iff.mpr h))]; rfl

lemma eps_two' {k z : ℕ} : eps p (k + 1 + 1) (p * (p * z)) = eps p k z / p := by
  rw [← mul_assoc, ← pow_two]; exact eps_two one_lt

lemma castp_mul (y : ℕ) : ((p * y : ℕ) : ZMod p) = 0 := by simp

lemma sb_mul {k a b : ℕ} (hb : b ≤ p ^ k) :
    sb (p ^ (k + 1)) (p * a) (p * b) = p * sb (p ^ k) a b := by
  unfold sb
  rw [pow_succ', show p * a + p * p ^ k - p * b = p * (a + p ^ k - b) by
    rw [← mul_add, Nat.mul_sub]]
  rw [Nat.mul_mod_mul_left]

variable (hp2 : p ≠ 2)
include hp2

lemma units_E0 (k : ℕ) :
    ∑ n ∈ range (p ^ (k + 1)), (if (n : ZMod p) ≠ 0 then eps p (k + 1) n else 0) =
      p ^ k * ((p - 1) / p) := by
  rw [← ZS1 hp2, ← units_zmod]
  apply Finset.sum_congr rfl; intro n _
  by_cases h : (n : ZMod p) ≠ 0
  · rw [if_pos h, if_pos h, eps_unit' (by omega) h]
  · rw [if_neg h, if_neg h]

lemma Esum_rec (k : ℕ) :
    Esum p (k + 2) = p ^ (k + 1) * ((p - 1) / p) + p ^ k * ((p - 1) * (lam p / p)) +
      Esum p k / p := by
  unfold Esum
  rw [show p ^ (k + 2) = p ^ ((k + 1) + 1) from rfl, split' (k + 1), units_E0 hp2 (k + 1)]
  rw [add_assoc]; congr 1
  rw [split' k]
  congr 1
  · rw [← sum_const_ne, ← units_zmod]
    apply Finset.sum_congr rfl; intro y _
    by_cases h : (y : ZMod p) ≠ 0
    · rw [if_pos h, if_pos h, eps_one' (by omega) h]
    · rw [if_neg h, if_neg h]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro z _
    exact eps_two'

lemma Esum_val (k : ℕ) : Esum p k = p ^ k / p := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Esum, eps]
  | one =>
    unfold Esum
    rw [show p ^ 1 = p ^ (0 + 1) from rfl, split' 0]
    rw [units_E0 hp2 0]
    simp [eps]
    rw [← one_div, ← add_div, sub_add_cancel, div_self pQ]
  | more k ih _ =>
    rw [Esum_rec hp2, ih]
    unfold lam
    have h0 : (p : ℚ) ≠ 0 := pQ
    field_simp
    ring

end LT
