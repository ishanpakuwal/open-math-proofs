import Mathlib

open Polynomial Finset

namespace F114

/-- unsigned Lah numbers `L(t, m) = t!/m! · C(t-1, m-1)` -/
def lah (t m : ℕ) : ℕ := t.factorial / m.factorial * (t - 1).choose (m - 1)

/-- Keith–Nath–Sellers' polynomial `f_t(s) = ∑_{m=1}^t L(t,m) (s+1)^{(m-1)}` (rising factorial). -/
noncomputable def f (t : ℕ) : ℤ[X] :=
  ∑ m ∈ Icc 1 t, (lah t m : ℤ[X]) * (ascPochhammer ℤ (m - 1)).comp (X + 1)

lemma lah_mul {t m : ℕ} (hm : m ≤ t) :
    (lah t m : ℤ) * m.factorial = t.factorial * (t - 1).choose (m - 1) := by
  unfold lah
  have h := Nat.factorial_dvd_factorial hm
  have e : t.factorial / m.factorial * (t - 1).choose (m - 1) * m.factorial =
      t.factorial * (t - 1).choose (m - 1) := by
    rw [mul_right_comm, Nat.div_mul_cancel h]
  exact_mod_cast e

/-- the value of one term at `s = -n` (times `n`) -/
lemma term_eval {t m n : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ t) (hn : 1 ≤ n) :
    (n : ℤ) * ((lah t m : ℤ) * ((ascPochhammer ℤ (m - 1)).comp (X + 1)).eval (-(n : ℤ))) =
      (-1) ^ (m - 1) * t.factorial * (t - 1).choose (m - 1) * n.choose m := by
  rw [eval_comp, eval_add, eval_X, eval_one,
    show -(n : ℤ) + 1 = -(((n - 1 : ℕ) : ℤ)) by push_cast [hn]; ring,
    ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have hd : (n : ℤ) * ((n - 1).descFactorial (m - 1) : ℕ) = (m.factorial : ℤ) * n.choose m := by
    have e1 : n * (n - 1).descFactorial (m - 1) = n.descFactorial m := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; rw [Nat.succ_descFactorial_succ]
    rw [← Nat.cast_mul, e1, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  have hl := lah_mul (t := t) hm
  linear_combination ((-1 : ℤ) ^ (m - 1) * lah t m) * hd + ((-1 : ℤ) ^ (m - 1) * n.choose m) * hl

/-- the alternating sum vanishes for `n = t + 1`, `t` even -/
lemma alt_even {t : ℕ} (ht : Even t) :
    ∑ m ∈ Icc 1 t, (-1 : ℤ) ^ (m - 1) * (t - 1).choose (m - 1) * (t + 1).choose m = 0 := by
  refine sum_involution (fun m _ => t + 1 - m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_Icc] at hm
    have h1 : (t - 1).choose (t + 1 - m - 1) = (t - 1).choose (m - 1) := by
      rw [show t + 1 - m - 1 = (t - 1) - (m - 1) by omega, Nat.choose_symm (by omega)]
    have h2 : (t + 1).choose (t + 1 - m) = (t + 1).choose m := Nat.choose_symm (by omega)
    rw [h1, h2]
    obtain ⟨k, rfl⟩ := ht
    have hp : (-1 : ℤ) ^ (k + k + 1 - m - 1) = -(-1) ^ (m - 1) := by
      rw [show k + k + 1 - m - 1 = (k + k - m) by omega]
      have : (-1 : ℤ) ^ (k + k - m) * (-1) ^ (m - 1) = -1 := by
        rw [← pow_add, show k + k - m + (m - 1) = 2 * k - 1 by omega]
        exact Odd.neg_one_pow ⟨k - 1, by omega⟩
      have h2 : ((-1 : ℤ) ^ (m - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      linear_combination (-1 : ℤ) ^ (m - 1) * this - (-1 : ℤ) ^ (k + k - m) * h2
    rw [hp]; ring
  · intro m hm _; rw [mem_Icc] at hm; obtain ⟨k, rfl⟩ := ht; omega
  · intro m hm; rw [mem_Icc] at hm ⊢; omega
  · intro m hm; rw [mem_Icc] at hm; omega

/-- the alternating sum vanishes for `n = t - 1`, `t` odd -/
lemma alt_odd {t : ℕ} (ht : Odd t) :
    ∑ m ∈ Icc 1 t, (-1 : ℤ) ^ (m - 1) * (t - 1).choose (m - 1) * (t - 1).choose m = 0 := by
  refine sum_involution (fun m _ => if m = t then t else t - m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_Icc] at hm
    split_ifs with h
    · subst h; rw [Nat.choose_eq_zero_of_lt (by omega : m - 1 < m)]; ring
    · have h1 : (t - 1).choose (t - m - 1) = (t - 1).choose m := by
        rw [show t - m - 1 = (t - 1) - m by omega, Nat.choose_symm (by omega)]
      have h2 : (t - 1).choose (t - m) = (t - 1).choose (m - 1) := by
        rw [show t - m = (t - 1) - (m - 1) by omega, Nat.choose_symm (by omega)]
      rw [h1, h2]
      obtain ⟨k, rfl⟩ := ht
      have hp : (-1 : ℤ) ^ (2 * k + 1 - m - 1) = -(-1) ^ (m - 1) := by
        have : (-1 : ℤ) ^ (2 * k + 1 - m - 1) * (-1) ^ (m - 1) = -1 := by
          rw [← pow_add, show 2 * k + 1 - m - 1 + (m - 1) = 2 * k - 1 by omega]
          exact Odd.neg_one_pow ⟨k - 1, by omega⟩
        have h2 : ((-1 : ℤ) ^ (m - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
        linear_combination (-1 : ℤ) ^ (m - 1) * this - (-1 : ℤ) ^ (2 * k + 1 - m - 1) * h2
      rw [hp]; ring
  · intro m hm hne
    rw [mem_Icc] at hm
    split_ifs with h
    · subst h; exfalso; apply hne; rw [Nat.choose_eq_zero_of_lt (by omega : m - 1 < m)]; ring
    · obtain ⟨k, rfl⟩ := ht; omega
  · intro m hm; rw [mem_Icc] at hm ⊢; split_ifs <;> omega
  · intro m hm; rw [mem_Icc] at hm; split_ifs with h1 h2 <;> omega

/-- `f_t(-n) = 0` when `n = t + (-1)^t`. -/
lemma isRoot_f {t : ℕ} (ht : 2 ≤ t) : (f t).IsRoot (-((t : ℤ) + (-1) ^ t)) := by
  set n : ℕ := if Even t then t + 1 else t - 1 with hn
  have hn1 : 1 ≤ n := by rw [hn]; split_ifs <;> omega
  have hnz : ((t : ℤ) + (-1) ^ t) = n := by
    rw [hn]; split_ifs with h
    · rw [h.neg_one_pow]; push_cast; ring
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; push_cast [show 1 ≤ t by omega]; ring
  rw [hnz, IsRoot.def]
  have hne : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  apply (mul_right_injective₀ hne)
  simp only [mul_zero]
  unfold f
  rw [eval_finsetSum, mul_sum]
  simp only [eval_mul, eval_natCast]
  rw [sum_congr rfl (fun m hm => term_eval (mem_Icc.1 hm).1 (mem_Icc.1 hm).2 hn1)]
  have : ∀ m ∈ Icc 1 t, (-1 : ℤ) ^ (m - 1) * t.factorial * (t - 1).choose (m - 1) * n.choose m =
      t.factorial * ((-1 : ℤ) ^ (m - 1) * (t - 1).choose (m - 1) * n.choose m) :=
    fun m _ => by ring
  rw [sum_congr rfl this, ← mul_sum]
  rw [hn]; split_ifs with h
  · rw [alt_even h]; ring
  · rw [alt_odd (Nat.not_even_iff_odd.1 h)]; ring

/-- **Fayers' conjecture (Keith–Nath–Sellers, Conjecture 1.14)** for the polynomial of
Keith–Nath–Sellers' Theorem 1.8: for `t ≥ 2`, `f_t(s)` is divisible by `s + t + (-1)^t`. -/
theorem f_dvd {t : ℕ} (ht : 2 ≤ t) : (X + C ((t : ℤ) + (-1) ^ t)) ∣ f t := by
  have := (dvd_iff_isRoot (p := f t) (a := -((t : ℤ) + (-1) ^ t))).2 (isRoot_f ht)
  simpa [sub_eq_add_neg] using this

end F114
