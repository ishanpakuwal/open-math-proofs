import Mathlib

/-!
# Binomial identities for the count
-/

open Finset Polynomial

namespace F114

/-- `Σ_b C(n,b) C(b,k) = C(n,k) 2^(n-k)` -/
lemma sum_choose_mul_choose (n k : ℕ) :
    ∑ b ∈ range (n + 1), n.choose b * b.choose k = n.choose k * 2 ^ (n - k) := by
  have h1 : ∑ b ∈ range (n + 1), n.choose b * b.choose k =
      (∑ b ∈ range (n + 1), (X + 1 : ℕ[X]) ^ b * 1 ^ (n - b) * (n.choose b : ℕ[X])).coeff k := by
    rw [finsetSum_coeff]
    refine sum_congr rfl (fun b _ => ?_)
    rw [one_pow, mul_one, ← C_eq_natCast, coeff_mul_C, coeff_X_add_one_pow, mul_comm, Nat.cast_id, Nat.cast_id]
  rw [h1, ← add_pow, show (X + 1 : ℕ[X]) + 1 = X + C 2 by rw [add_assoc]; norm_num,
    coeff_X_add_C_pow, mul_comm, Nat.cast_id]

lemma left_eq (s t : ℕ) (ht : 1 ≤ t) :
    ∑ a ∈ range (s + 1), s.choose a * (s - a + t - 1).choose t =
      ∑ i ∈ range t, (t - 1).choose i * s.choose (i + 1) * 2 ^ (s - (i + 1)) := by
  -- reflect
  have e1 : ∑ a ∈ range (s + 1), s.choose a * (s - a + t - 1).choose t =
      ∑ b ∈ range (s + 1), s.choose b * (b + (t - 1)).choose t := by
    rw [← sum_range_reflect]
    refine sum_congr rfl (fun a ha => ?_)
    rw [mem_range] at ha
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_symm (by omega), show s - (s - a) + t - 1 = a + (t - 1) by omega]
  rw [e1]
  -- Vandermonde
  have e2 : ∀ b, (b + (t - 1)).choose t =
      ∑ k ∈ range (t + 1), b.choose k * (t - 1).choose (t - k) := by
    intro b
    rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => b.choose i * (t-1).choose j)]
  simp only [e2, mul_sum]
  rw [sum_comm]
  have e3 : ∀ k ∈ range (t + 1), ∑ b ∈ range (s + 1), s.choose b * (b.choose k * (t - 1).choose (t - k))
      = (t - 1).choose (t - k) * (s.choose k * 2 ^ (s - k)) := by
    intro k _
    rw [← sum_choose_mul_choose, mul_sum]
    refine sum_congr rfl (fun b _ => by ring)
  rw [sum_congr rfl e3, sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_eq_zero_of_lt (show t - 1 < t by omega), zero_mul, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  rw [show t - (i + 1) = (t - 1) - i by omega, Nat.choose_symm (by omega)]; ring

lemma right_eq (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∑ m ∈ Icc 1 t, (t - 1).choose (m - 1) * (s + m - 1).choose m =
      ∑ i ∈ range s, s.choose (i + 1) * (t - 1).choose i * 2 ^ (t - 1 - i) := by
  have e0 : ∑ m ∈ Icc 1 t, (t - 1).choose (m - 1) * (s + m - 1).choose m =
      ∑ m ∈ range t, (t - 1).choose m * (m + s).choose (s - 1) := by
    rw [show Icc 1 t = Ico 1 (t + 1) by ext m; simp only [mem_Icc, mem_Ico]; omega,
      sum_Ico_eq_sum_range, show t + 1 - 1 = t by omega]
    refine sum_congr rfl (fun m _ => ?_)
    rw [show 1 + m - 1 = m by omega, show s + (1 + m) - 1 = m + s by omega,
      Nat.choose_symm_of_eq_add (show m + s = (1 + m) + (s - 1) by omega)]
  rw [e0]
  have e1 : ∀ m, (m + s).choose (s - 1) = ∑ i ∈ range s, m.choose i * s.choose (s - 1 - i) := by
    intro m
    rw [Nat.add_choose_eq]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * s.choose j),
      Nat.succ_eq_add_one, Nat.sub_add_cancel hs]
  simp only [e1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  have e2 : ∑ m ∈ range t, (t - 1).choose m * (m.choose i * s.choose (s - 1 - i)) =
      s.choose (s - 1 - i) * ∑ m ∈ range (t - 1 + 1), (t - 1).choose m * m.choose i := by
    rw [show t - 1 + 1 = t by omega, mul_sum]; refine sum_congr rfl (fun m _ => by ring)
  rw [e2, sum_choose_mul_choose, show s - 1 - i = s - (i + 1) by omega,
    Nat.choose_symm (by omega), show t - 1 - i = t - 1 - i from rfl]; ring

/-- the identity `2^t Σ_a C(s,a) C(s-a+t-1, t) = 2^s Σ_m C(t-1,m-1) C(s+m-1,m)` -/
theorem key_identity (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    2 ^ t * ∑ a ∈ range (s + 1), s.choose a * (s - a + t - 1).choose t =
      2 ^ s * ∑ m ∈ Icc 1 t, (t - 1).choose (m - 1) * (s + m - 1).choose m := by
  rw [left_eq s t ht, right_eq s t hs ht, mul_sum, mul_sum]
  -- extend both sums to `range (s + t)`
  have hL : ∑ i ∈ range t, 2 ^ t * ((t - 1).choose i * s.choose (i + 1) * 2 ^ (s - (i + 1))) =
      ∑ i ∈ range (s + t), 2 ^ t * ((t - 1).choose i * s.choose (i + 1) * 2 ^ (s - (i + 1))) := by
    apply sum_subset (fun i hi => by rw [mem_range] at hi ⊢; omega)
    intro i _ hi; rw [mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : t - 1 < i)]; ring
  have hR : ∑ i ∈ range s, 2 ^ s * (s.choose (i + 1) * (t - 1).choose i * 2 ^ (t - 1 - i)) =
      ∑ i ∈ range (s + t), 2 ^ s * (s.choose (i + 1) * (t - 1).choose i * 2 ^ (t - 1 - i)) := by
    apply sum_subset (fun i hi => by rw [mem_range] at hi ⊢; omega)
    intro i _ hi; rw [mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : s < i + 1)]; ring
  rw [hL, hR]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h1 : i < t
  · by_cases h2 : i < s
    · have : 2 ^ t * 2 ^ (s - (i + 1)) = 2 ^ s * 2 ^ (t - 1 - i) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc 2 ^ t * ((t - 1).choose i * s.choose (i + 1) * 2 ^ (s - (i + 1)))
          = (t - 1).choose i * s.choose (i + 1) * (2 ^ t * 2 ^ (s - (i + 1))) := by ring
        _ = (t - 1).choose i * s.choose (i + 1) * (2 ^ s * 2 ^ (t - 1 - i)) := by rw [this]
        _ = _ := by ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : s < i + 1)]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : t - 1 < i)]; ring

end F114
