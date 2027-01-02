import LT.C

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

/-- normalised cross sum for α ≥ 1 -/
noncomputable def cc (p α : ℕ) : ℚ :=
  ((p : ℚ) ^ 2 * (p ^ 4 - 2 * p ^ 2 - 3 * p - 1) - p ^ 2 / ((p : ℚ) ^ α) ^ 2 * (p ^ 2 + p + 1))
    / (p + 1) / p ^ 5 - (p - 1) * lam p ^ 2 / p + 2 * lam p / p

variable (hp2 : p ≠ 2)
include hp2

lemma C0val (k d : ℕ) (hd0 : (d : ZMod p) ≠ 0) (hd : d ≤ p ^ (k + 1)) :
    Csum p (k + 1) d = p ^ (k + 1) * ((p - 1) / p ^ 3) := by
  rw [C_base0 hp2 k d hd0 hd, E0_eq hp2 hd0, E0_eq hp2 (neg_ne_zero.mpr hd0)]
  have h0 : (p : ℚ) ≠ 0 := pQ
  field_simp; ring

lemma Cval : ∀ α, 1 ≤ α → ∀ K, α + 1 ≤ K → ∀ w : ℕ, (w : ZMod p) ≠ 0 → p ^ α * w ≤ p ^ K →
    Csum p K (p ^ α * w) = p ^ K * cc p α := by
  intro α
  induction α using Nat.strong_induction_on with
  | _ α ih =>
  intro hα K hK w hw hle
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 + 1 := ⟨K - 2, by omega⟩
  have h0 : (p : ℚ) ≠ 0 := pQ
  have hp1 : (p : ℚ) + 1 ≠ 0 := by have := (pos (p := p)); positivity
  rcases (show α = 1 ∨ α = 2 ∨ 3 ≤ α by omega) with rfl | rfl | h3
  · have hw' : w ≤ p ^ (k + 1) := by
      rw [pow_succ' p (k + 1), pow_one] at hle; simpa using Nat.le_of_mul_le_mul_left hle (pos (p := p))
    rw [pow_one, C_base1 hp2 k w hw hw', Esum_val hp2]
    unfold cc lam; field_simp; ring
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hw' : w ≤ p ^ (k' + 1) := by
      rw [show p ^ 2 * w = p * (p * w) by ring, pow_succ' p (k' + 1 + 1), pow_succ' p (k' + 1)] at hle
      have := Nat.le_of_mul_le_mul_left hle (pos (p := p))
      exact Nat.le_of_mul_le_mul_left this (pos (p := p))
    rw [show p ^ 2 * w = p * (p * w) by ring, C_rec2 hp2 (k' + 1) w hw', C0val hp2 k' w hw hw']
    unfold cc lam; field_simp; ring
  · obtain ⟨a, rfl⟩ : ∃ a, α = a + 2 := ⟨α - 2, by omega⟩
    have hw' : p ^ a * w ≤ p ^ k := by
      rw [show p ^ (a + 2) * w = p * (p * (p ^ a * w)) by ring, pow_succ' p (k + 1),
        pow_succ' p k] at hle
      have := Nat.le_of_mul_le_mul_left hle (pos (p := p))
      exact Nat.le_of_mul_le_mul_left this (pos (p := p))
    rw [show p ^ (a + 2) * w = p * (p * (p ^ a * w)) by ring, C_rec2 hp2 k _ hw',
      ih a (by omega) (by omega) k (by omega) w hw hw']
    unfold cc lam; field_simp; ring

end LT
