import Mathlib

open Finset BigOperators Classical

namespace LT

variable (p : ℕ)

/-- ε on a unit residue r mod p: 0 on squares, 2/p on non-squares. -/
noncomputable def e0 (r : ℕ) : ℚ := if IsSquare ((r : ℕ) : ZMod p) then 0 else 2 / p

/-- ε_k(n) for n mod p^k (recursive form of the Gekeler formula), odd p. -/
noncomputable def eps : ℕ → ℕ → ℚ
  | 0, _ => 1 / p
  | 1, n => if n % p = 0 then 1 / p else e0 p (n % p)
  | (k+2), n => if n % p ≠ 0 then e0 p (n % p)
      else if n % p ^ 2 ≠ 0 then (1 + 1 / p) / p else eps k (n / p ^ 2) / p

variable {p}

lemma eps_unit {k n : ℕ} (hk : 1 ≤ k) (hn : n % p ≠ 0) : eps p k n = e0 p (n % p) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases j with _ | j
  · simp [eps, hn]
  · simp [eps, hn]

lemma eps_one {k y : ℕ} (hp : 1 < p) (hk : 2 ≤ k) (hy : y % p ≠ 0) :
    eps p k (p * y) = (1 + 1 / p) / p := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h1 : p * y % p = 0 := by simp
  have h2 : p * y % p ^ 2 ≠ 0 := by
    intro h
    rw [pow_two, Nat.mul_mod_mul_left] at h
    rcases Nat.mul_eq_zero.mp h with h | h
    · omega
    · exact hy h
  simp [eps, h1, h2]

lemma eps_two {k z : ℕ} (hp : 1 < p) : eps p (k + 2) (p ^ 2 * z) = eps p k z / p := by
  have h1 : p ^ 2 * z % p = 0 := by
    rw [pow_two, mul_assoc]; simp
  have h2 : p ^ 2 * z % p ^ 2 = 0 := by simp
  have h3 : p ^ 2 * z / p ^ 2 = z := by
    rw [Nat.mul_div_cancel_left]; positivity
  simp [eps, h1, h2, h3]

/-! ## Splitting sums over range (p^k) -/

lemma sum_range_mul (a b : ℕ) (f : ℕ → ℚ) :
    ∑ n ∈ range (a * b), f n = ∑ q ∈ range b, ∑ r ∈ range a, f (r + a * q) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl; intro r _; congr 1; ring

/-- split into units and multiples of p -/
lemma split (hp : 0 < p) (k : ℕ) (f : ℕ → ℚ) :
    ∑ n ∈ range (p ^ (k + 1)), f n =
      ∑ n ∈ range (p ^ (k + 1)), (if n % p ≠ 0 then f n else 0) +
      ∑ y ∈ range (p ^ k), f (p * y) := by
  rw [pow_succ', sum_range_mul, sum_range_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro q _
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, Nat.mul_mod_right, ne_eq, not_true_eq_false, if_false, add_zero]
  congr 1
  apply Finset.sum_congr rfl; intro i hi
  have : (i + 1 + (p' + 1) * q) % (p' + 1) ≠ 0 := by
    rw [Nat.add_mul_mod_self_left]; rw [Finset.mem_range] at hi
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [if_pos this]

/-- sum over units of a function of the residue -/
lemma sum_units (k : ℕ) (g : ℕ → ℚ) :
    ∑ n ∈ range (p ^ (k + 1)), (if n % p ≠ 0 then g (n % p) else 0) =
      p ^ k * ∑ r ∈ range p, (if r ≠ 0 then g r else 0) := by
  rw [pow_succ', sum_range_mul]
  have : ∀ q, ∑ r ∈ range p, (if (r + p * q) % p ≠ 0 then g ((r + p * q) % p) else 0) =
      ∑ r ∈ range p, (if r ≠ 0 then g r else 0) := by
    intro q; apply Finset.sum_congr rfl; intro r hr
    rw [Finset.mem_range] at hr
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  simp only [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

end LT
