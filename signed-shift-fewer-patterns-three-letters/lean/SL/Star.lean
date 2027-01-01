import Mathlib

/-! The inequality (★) for k = 3, with the crude bound Θ'(n) = 2 Σ_{c=1}^{⌊(n-1)/2⌋} 3^{n-1-c}
(words of length n-1 ending in a square of a word of length c). -/
namespace SL
open Finset

def psi (k i : ℕ) : ℤ := ∑ d ∈ i.divisors, (ArithmeticFunction.moebius d : ℤ) * (k:ℤ)^(i/d)
def a (n k : ℕ) : ℤ := ∑ i ∈ Ico 1 n, (k:ℤ)^(n-1-i) * psi k i
def Th (n : ℕ) : ℤ := 2 * ∑ c ∈ Icc 1 ((n-1)/2), (3:ℤ)^(n-1-c)

lemma geom_le (k h : ℕ) (hk : 2 ≤ k) : ∑ j ∈ range (h+1), (k:ℤ)^j ≤ 2 * (k:ℤ)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, pow_succ]
    have : (2:ℤ) ≤ k := by exact_mod_cast hk
    have : (0:ℤ) ≤ (k:ℤ)^h := by positivity
    nlinarith

lemma psi_bound (k i : ℕ) (hk : 2 ≤ k) (hi : 1 ≤ i) :
    |psi k i - (k:ℤ)^i| ≤ 2 * (k:ℤ)^(i/2) := by
  unfold psi
  have h1 : 1 ∈ i.divisors := by simp; omega
  rw [← add_sum_erase _ _ h1]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.div_one, add_sub_cancel_left]
  calc |∑ d ∈ i.divisors.erase 1, (ArithmeticFunction.moebius d : ℤ) * (k:ℤ)^(i/d)|
      ≤ ∑ d ∈ i.divisors.erase 1, |(ArithmeticFunction.moebius d : ℤ) * (k:ℤ)^(i/d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ i.divisors.erase 1, (k:ℤ)^(i/d) := by
        apply sum_le_sum; intro d _
        rw [abs_mul]
        have : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := d); exact_mod_cast this
        have h0 : (0:ℤ) ≤ (k:ℤ)^(i/d) := by positivity
        rw [abs_of_nonneg h0]; nlinarith [abs_nonneg ((ArithmeticFunction.moebius d : ℤ))]
    _ = ∑ j ∈ (i.divisors.erase 1).image (fun d => i / d), (k:ℤ)^j := by
        rw [sum_image]
        intro x hx y hy hxy
        simp only [mem_coe, mem_erase, Nat.mem_divisors] at hx hy
        have := Nat.div_div_self hx.2.1 (by omega)
        have := Nat.div_div_self hy.2.1 (by omega)
        simp only at hxy
        calc x = i / (i / x) := by rw [Nat.div_div_self hx.2.1 (by omega)]
          _ = i / (i / y) := by rw [hxy]
          _ = y := Nat.div_div_self hy.2.1 (by omega)
    _ ≤ ∑ j ∈ range (i/2+1), (k:ℤ)^j := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [mem_image, mem_erase, Nat.mem_divisors] at hj
          obtain ⟨d, ⟨hd1, hdi, _⟩, rfl⟩ := hj
          have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdi (by omega)
          simp only [mem_range]
          have : i / d ≤ i / 2 := Nat.div_le_div_left (by omega) (by norm_num)
          omega
        · intro j _ _; positivity
    _ ≤ 2 * (k:ℤ)^(i/2) := geom_le k (i/2) hk

lemma a_succ (n k : ℕ) (hn : 1 ≤ n) : a (n+1) k = k * a n k + psi k n := by
  unfold a
  rw [sum_Ico_succ_top hn, mul_sum]
  congr 1
  · apply sum_congr rfl; intro i hi
    simp only [mem_Ico] at hi
    rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, pow_succ]; ring
  · simp

lemma Th_succ (n : ℕ) (hn : 1 ≤ n) : Th (n+1) ≤ 3 * Th n + 2 * (3:ℤ)^(n - n/2) := by
  unfold Th
  rw [show n + 1 - 1 = n by omega]
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    rw [show (r + r)/2 = r by omega, show (r + r - 1)/2 = r - 1 by omega]
    have hr1 : 1 ≤ r := by omega
    rw [show r = (r - 1) + 1 by omega, sum_Icc_succ_top (by omega)]
    rw [show r - 1 + 1 = r by omega]
    have : ∑ c ∈ Icc 1 (r - 1), (3:ℤ)^(r + r - c) = 3 * ∑ c ∈ Icc 1 (r - 1), (3:ℤ)^(r + r - 1 - c) := by
      rw [mul_sum]; apply sum_congr rfl; intro c hc; simp only [mem_Icc] at hc
      rw [show r + r - c = (r + r - 1 - c) + 1 by omega, pow_succ]; ring
    rw [this]; linarith
  · subst hr
    rw [show (2*r+1)/2 = r by omega, show (2*r+1-1)/2 = r by omega]
    have : ∑ c ∈ Icc 1 r, (3:ℤ)^(2*r+1 - c) = 3 * ∑ c ∈ Icc 1 r, (3:ℤ)^(2*r+1 - 1 - c) := by
      rw [mul_sum]; apply sum_congr rfl; intro c hc; simp only [mem_Icc] at hc
      rw [show 2*r+1 - c = (2*r+1 - 1 - c) + 1 by omega, pow_succ]; ring
    rw [this]; have : (0:ℤ) ≤ 2 * 3^(2*r+1 - r) := by positivity
    linarith

lemma a_nonneg2 (n : ℕ) : 0 ≤ a n 2 := by
  unfold a; apply sum_nonneg; intro i hi; simp only [mem_Ico] at hi
  have hb := psi_bound 2 i le_rfl hi.1
  push_cast at hb
  have : (2:ℤ) * 2^(i/2) ≤ 2^i := by
    rcases Nat.lt_or_ge i 2 with h | h
    · have : i = 1 := by omega
      subst this; norm_num
    · calc (2:ℤ) * 2^(i/2) = 2^(i/2+1) := by ring
        _ ≤ 2^i := pow_le_pow_right₀ (by norm_num) (by omega)
  have : 0 ≤ psi 2 i := by have := (abs_le.mp hb).1; linarith
  positivity

def F (n : ℕ) : ℤ := a n 3 - 3^(n-3) - 2 * ((n:ℤ) - 1) * a n 2 - Th n - n

lemma key_ineq : ∀ m : ℕ, 4 ≤ m → 36 * ((m:ℤ) + 4) * 2^m ≤ 77 * 3^m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, pow_succ]; push_cast
    have : (0:ℤ) ≤ 2^m := by positivity
    nlinarith

lemma F_step (n : ℕ) (hn : 8 ≤ n) : 3 * F n ≤ F (n+1) := by
  unfold F
  rw [a_succ n 3 (by omega), a_succ n 2 (by omega)]
  have hT := Th_succ n (by omega)
  have b3 := psi_bound 3 n (by norm_num) (by omega)
  have b2 := psi_bound 2 n (by norm_num) (by omega)
  have a2 := a_nonneg2 n
  rw [abs_le] at b3 b2
  push_cast at b3 b2 hT ⊢
  -- powers
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have e1 : (3:ℤ)^((m+4)/2) ≤ 3^m := pow_le_pow_right₀ (by norm_num) (by omega)
  have e2 : (3:ℤ)^(m+4 - (m+4)/2) ≤ 3^m := pow_le_pow_right₀ (by norm_num) (by omega)
  have e3 : (2:ℤ)^((m+4)/2) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
  have k := key_ineq m (by omega)
  rw [show m + 4 - 3 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega]
  have q3 : (3:ℤ)^(m+2) = 3 * 3^(m+1) := by ring
  push_cast
  have p3 : (3:ℤ)^(m+4) = 81 * 3^m := by ring
  have p2 : (2:ℤ)^(m+4) = 16 * 2^m := by ring
  rw [p3] at b3; rw [p2] at b2
  have : (0:ℤ) ≤ 2^m := by positivity
  have : (0:ℤ) ≤ 3^m := by positivity
  have hA : 0 ≤ (2*((m:ℤ)+4) - 6) * a (m+4) 2 := mul_nonneg (by linarith) a2
  have hP : ((m:ℤ)+4) * psi 2 (m+4) ≤ ((m:ℤ)+4) * (18 * 2^m) :=
    mul_le_mul_of_nonneg_left (by linarith [b2.2]) (by positivity)
  nlinarith [b3.1, hT]


lemma psi4 (k : ℕ) : psi k 4 = (k:ℤ)^4 - (k:ℤ)^2 := by
  unfold psi
  rw [show Nat.divisors 4 = {1, 2, 4} by decide]
  have m2 : ArithmeticFunction.moebius 2 = -1 := by decide +kernel
  have m4 : ArithmeticFunction.moebius 4 = 0 :=
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree (by decide)
  simp [m2, m4]; ring

lemma F8 : 0 ≤ F 8 := by
  have v : ∀ k, psi k 1 = k ∧ psi k 2 = (k:ℤ)^2 - k ∧ psi k 3 = (k:ℤ)^3 - k ∧
      psi k 5 = (k:ℤ)^5 - k ∧ psi k 6 = (k:ℤ)^6 - (k:ℤ)^3 - (k:ℤ)^2 + k ∧ psi k 7 = (k:ℤ)^7 - k := by
    intro k
    have m2 : ArithmeticFunction.moebius 2 = -1 := by decide +kernel
    have m3 : ArithmeticFunction.moebius 3 = -1 := by decide +kernel
    have m5 : ArithmeticFunction.moebius 5 = -1 := by decide +kernel
    have m6 : ArithmeticFunction.moebius 6 = 1 := by decide +kernel
    have m7 : ArithmeticFunction.moebius 7 = -1 := by decide +kernel
    unfold psi
    rw [show Nat.divisors 1 = {1} by decide, show Nat.divisors 2 = {1, 2} by decide,
      show Nat.divisors 3 = {1, 3} by decide, show Nat.divisors 5 = {1, 5} by decide,
      show Nat.divisors 6 = {1, 2, 3, 6} by decide, show Nat.divisors 7 = {1, 7} by decide]
    simp [m2, m3, m5, m6, m7]; refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  obtain ⟨a1, a2, a3, a5, a6, a7⟩ := v 3
  obtain ⟨b1, b2, b3, b5, b6, b7⟩ := v 2
  unfold F a Th
  simp only [show Finset.Ico 1 8 = {1,2,3,4,5,6,7} by decide, show Finset.Icc 1 ((8-1)/2) = {1,2,3} by decide]
  simp [a1, a2, a3, a5, a6, a7, b1, b2, b3, b5, b6, b7, psi4]

theorem F_nonneg : ∀ n, 8 ≤ n → 0 ≤ F n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact F8
  | succ n hn ih => have := F_step n hn; linarith

/-- The inequality of Step 4 (with the crude Θ′): for n ≥ 8,
  I_max + Θ′ + n ≤ 2 |Allow_n(Σ_3)|, where I_max = a(n,3) + 7·3^{n-3} and
  |Allow_n(Σ_3)| = a(n,3) + 3^{n-2} - (n-1) a(n,2). -/
theorem star (n : ℕ) (hn : 8 ≤ n) :
    a n 3 + 7 * 3^(n-3) + Th n + n ≤ 2 * (a n 3 + 3^(n-2) - ((n:ℤ) - 1) * a n 2) := by
  have := F_nonneg n hn
  unfold F at this
  rw [show n - 2 = (n-3) + 1 by omega, pow_succ]
  linarith

end SL
