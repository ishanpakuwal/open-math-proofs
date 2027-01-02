import LT.Two1

open Finset BigOperators Classical

namespace LT

lemma two_roots (e : ZMod 2) : ∑ y : ZMod 2, (if y ^ 2 = e then (1:ℚ) else 0) = 1 := by
  have : ∀ y : ZMod 2, y ^ 2 = y := fun y => ZMod.pow_card y
  simp_rw [this]; simp

lemma Q2_base (k : ℕ) (d : ZMod (2 ^ (k + 1))) :
    (Qcnt (2 ^ (k + 1)) d : ℚ) = 3 * 4 ^ k + ∑ b : ZMod (2 ^ (k + 1)), ∑ c : ZMod (2 ^ (k + 1)),
        (if pi (p := 2) k b = 0 ∧ pi (p := 2) k c = 0 then rt (p := 2) k (d - b * c) else 0) := by
  rw [Q_decomp2 (p := 2) k d, two_roots]
  have : (4:ℚ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  push_cast; rw [this]; ring

lemma Q2_even (k : ℕ) (d : ZMod (2 ^ (k + 1 + 1))) (hd : pi (p := 2) (k + 1) d = 0) :
    (Qcnt (2 ^ (k + 1 + 1)) d : ℚ) = 3 * 4 ^ (k + 1) +
      if 2 ^ 2 ∣ d.val then 8 * (Qcnt (2 ^ k) ((d.val / 2 ^ 2 : ℕ) : ZMod (2 ^ k)) : ℚ) else 0 := by
  rw [Q2_base (k + 1) d, T_nonunit (p := 2) k d hd]
  split_ifs <;> push_cast <;> ring

noncomputable def rN (K v : ℕ) : ℚ :=
  ∑ a ∈ range (2 ^ K), (if a ^ 2 % 2 ^ K = v % 2 ^ K then 1 else 0)

lemma mod2_of_mod {x y M : ℕ} (hM : 2 ∣ M) (h : x % M = y % M) : x % 2 = y % 2 := by
  rw [← Nat.mod_mod_of_dvd x hM, h, Nat.mod_mod_of_dvd y hM]

lemma step_c (j v : ℕ) : rN (j + 3) v =
    2 * ∑ s ∈ range (2 ^ (j + 2)), (if s ^ 2 % 2 ^ (j + 3) = v % 2 ^ (j + 3) then 1 else 0) := by
  unfold rN
  rw [show range (2 ^ (j + 3)) = range (2 ^ (j + 2) * 2) by rw [← pow_succ], sum_range_mul]
  have : ∀ q s : ℕ, (s + 2 ^ (j + 2) * q) ^ 2 % 2 ^ (j + 3) = s ^ 2 % 2 ^ (j + 3) := by
    intro q s
    have e : (s + 2 ^ (j + 2) * q) ^ 2 = s ^ 2 + 2 ^ (j + 3) * (s * q + 2 ^ (j + 1) * q ^ 2) := by ring
    rw [e, Nat.add_mul_mod_self_left]
  simp_rw [this]; simp

lemma step_a (j v : ℕ) : rN (j + 4) v =
    2 * ∑ r ∈ range (2 ^ (j + 3)), (if r ^ 2 % 2 ^ (j + 4) = v % 2 ^ (j + 4) then 1 else 0) := by
  unfold rN
  rw [show range (2 ^ (j + 4)) = range (2 ^ (j + 3) * 2) by rw [← pow_succ], sum_range_mul]
  have : ∀ q s : ℕ, (s + 2 ^ (j + 3) * q) ^ 2 % 2 ^ (j + 4) = s ^ 2 % 2 ^ (j + 4) := by
    intro q s
    have e : (s + 2 ^ (j + 3) * q) ^ 2 = s ^ 2 + 2 ^ (j + 4) * (s * q + 2 ^ (j + 2) * q ^ 2) := by ring
    rw [e, Nat.add_mul_mod_self_left]
  simp_rw [this]; simp

lemma pair (j v s : ℕ) (hv : v % 2 = 1) :
    (if s ^ 2 % 2 ^ (j + 4) = v % 2 ^ (j + 4) then (1:ℚ) else 0) +
    (if (s + 2 ^ (j + 2)) ^ 2 % 2 ^ (j + 4) = v % 2 ^ (j + 4) then 1 else 0) =
    (if s ^ 2 % 2 ^ (j + 3) = v % 2 ^ (j + 3) then 1 else 0) := by
  set P := 2 ^ (j + 3) with hP
  have hM : 2 ^ (j + 4) = 2 * P := by rw [hP, pow_succ]; ring
  have h2P : 2 ∣ P := ⟨2 ^ (j + 2), by rw [hP, pow_succ]; ring⟩
  have h2M : 2 ∣ 2 * P := dvd_mul_right 2 P
  have e : (s + 2 ^ (j + 2)) ^ 2 = s ^ 2 + P * s + 2 * P * 2 ^ j := by
    rw [hP]; ring
  rw [e, hM]
  rcases Nat.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- s even: everything fails by parity
    have hs2 : s ^ 2 % 2 = 0 := by rw [ht]; ring_nf; omega
    have hsP : (s ^ 2 + P * s + 2 * P * 2 ^ j) % 2 = 0 := by
      obtain ⟨c, hc⟩ := h2P; rw [ht, hc]; ring_nf; omega
    rw [if_neg, if_neg, if_neg]
    · norm_num
    · intro h; have := mod2_of_mod h2P h; omega
    · intro h; have := mod2_of_mod h2M h; omega
    · intro h; have := mod2_of_mod h2M h; omega
  · -- s odd
    have hPpos : 0 < P := by positivity
    have hPs : (s ^ 2 + P * s + 2 * P * 2 ^ j) % (2 * P) = (s ^ 2 % (2 * P) + P) % (2 * P) := by
      have : s ^ 2 + P * s + 2 * P * 2 ^ j = (s ^ 2 + P) + 2 * P * (t + 2 ^ j) := by rw [ht]; ring
      rw [this, Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mod_eq_of_lt (a := P) (by omega)]
    rw [hPs]
    have hw := Nat.mod_lt (s ^ 2) (by omega : 0 < 2 * P)
    have hu := Nat.mod_lt v (by omega : 0 < 2 * P)
    have e1 : s ^ 2 % P = s ^ 2 % (2 * P) % P := (Nat.mod_mod_of_dvd _ (dvd_mul_left P 2)).symm
    have e2 : v % P = v % (2 * P) % P := (Nat.mod_mod_of_dvd _ (dvd_mul_left P 2)).symm
    rw [e1, e2]
    generalize s ^ 2 % (2 * P) = w at hw ⊢
    generalize v % (2 * P) = u at hu ⊢
    have m1 : ∀ x, x < 2 * P → x % P = if x < P then x else x - P := by
      intro x hx; split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have m2 : (w + P) % (2 * P) = if w < P then w + P else w - P := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [m1 w hw, m1 u hu, m2]
    by_cases a1 : w < P <;> by_cases a2 : u < P <;> simp only [a1, a2, if_true, if_false] <;>
      split_ifs <;> first | omega | norm_num | (exfalso; omega)

lemma rN_step (j v : ℕ) (hv : v % 2 = 1) : rN (j + 4) v = rN (j + 3) v := by
  rw [step_a, step_c]
  congr 1
  rw [show range (2 ^ (j + 3)) = range (2 ^ (j + 2) * 2) by rw [← pow_succ], sum_range_mul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, add_zero, mul_one]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s _
  exact pair j v s hv

lemma rN_three (v : ℕ) (hv : v % 2 = 1) : rN 3 v = if v % 8 = 1 then 4 else 0 := by
  have : rN 3 v = rN 3 (v % 8) := by unfold rN; norm_num
  rw [this]
  have h8 : v % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hodd : v % 8 % 2 = 1 := by omega
  generalize v % 8 = r at h8 hodd ⊢
  interval_cases r <;> first | omega | (simp [rN]; decide)

lemma rN_val (j v : ℕ) (hv : v % 2 = 1) : rN (j + 3) v = if v % 8 = 1 then 4 else 0 := by
  induction j with
  | zero => exact rN_three v hv
  | succ j ih => rw [show j + 1 + 3 = j + 4 by ring, rN_step j v hv, ih]

end LT
