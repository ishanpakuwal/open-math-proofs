import LT.EC

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

lemma modN_cast {N : ℕ} (hpN : p ∣ N) (x : ℕ) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  have := Nat.mod_add_div x N
  have hN : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  conv_rhs => rw [← this]
  push_cast; rw [hN]; ring

lemma dvdpow (k : ℕ) : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)

lemma sb_mul2 {k a b : ℕ} (hb : b ≤ p ^ (k + 1)) :
    sb (p ^ (k + 1 + 1)) (p * a) (p * b) = p * sb (p ^ (k + 1)) a b := sb_mul hb

lemma sum_two_ne (d : ZMod p) (hd : d ≠ 0) (c : ℚ) :
    ∑ x : ZMod p, (if x ≠ 0 then (if x - d ≠ 0 then c else 0) else 0) = (p - 2) * c := by
  have h : ∀ x : ZMod p, (if x ≠ 0 then (if x - d ≠ 0 then c else 0) else 0) =
      (if x ≠ 0 then c else 0) - (if x = d then c else 0) := by
    intro x
    by_cases hx : x = d
    · subst hx; simp [hd]
    · have : x - d ≠ 0 := sub_ne_zero.mpr hx
      by_cases h0 : x = 0
      · subst h0; simp [Ne.symm hd]
      · simp [h0, hx, this]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, sum_const_ne, Finset.sum_ite_eq']
  simp; ring

variable (hp2 : p ≠ 2)
include hp2

lemma T1_val (k : ℕ) : ∑ y ∈ range (p ^ k), eps p (k + 1) (p * y) = p ^ k / p := by
  have h := Esum_val hp2 (k + 1)
  unfold Esum at h
  rw [split' k, units_E0 hp2 k] at h
  have h0 : (p : ℚ) ≠ 0 := pQ
  have : ∑ y ∈ range (p ^ k), eps p (k + 1) (p * y) =
      (p : ℚ) ^ (k + 1) / p - p ^ k * ((p - 1) / p) := by linarith
  rw [this]; field_simp; ring

/-- units part when p ∣ δ -/
lemma Cunits (k : ℕ) {δ : ℕ} (hδ : (δ : ZMod p) = 0) (hδN : δ ≤ p ^ (k + 1)) :
    ∑ n ∈ range (p ^ (k + 1)),
      (if (n : ZMod p) ≠ 0 then eps p (k + 1) n * eps p (k + 1) (sb (p ^ (k + 1)) n δ) else 0) =
      p ^ k * (2 * (p - 1) / p ^ 2) := by
  rw [← ZS2 hp2, ← units_zmod]
  apply Finset.sum_congr rfl; intro n _
  by_cases h : (n : ZMod p) ≠ 0
  · rw [if_pos h, if_pos h, eps_unit' (by omega) h]
    have hc : ((sb (p ^ (k + 1)) n δ : ℕ) : ZMod p) = (n : ZMod p) := by
      rw [sb_cast (dvdpow k) hδN, hδ, sub_zero]
    rw [eps_unit' (by omega) (by rw [hc]; exact h), hc]
  · rw [if_neg h, if_neg h]

lemma C_rec2 (k d : ℕ) (hd : d ≤ p ^ k) :
    Csum p (k + 1 + 1) (p * (p * d)) = p ^ (k + 1) * (2 * (p - 1) / p ^ 2) +
      p ^ k * ((p - 1) * (lam p / p * (lam p / p))) + Csum p k d / p ^ 2 := by
  have hpd : p * d ≤ p ^ (k + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left p hd
  have hppd : p * (p * d) ≤ p ^ (k + 1 + 1) := by
    rw [pow_succ' p (k + 1)]; exact Nat.mul_le_mul_left p hpd
  unfold Csum
  rw [split' (k + 1),
    Cunits hp2 (k + 1) (δ := p * (p * d)) (by simp [Nat.cast_mul]) hppd]
  rw [add_assoc ((p : ℚ) ^ (k + 1) * (2 * (p - 1) / p ^ 2))]; congr 1
  simp_rw [show ∀ y, sb (p ^ (k + 1 + 1)) (p * y) (p * (p * d)) = p * sb (p ^ (k + 1)) y (p * d)
    from fun y => sb_mul2 hpd]
  rw [split' k]
  congr 1
  · rw [← sum_const_ne, ← units_zmod]
    apply Finset.sum_congr rfl; intro y _
    by_cases h : (y : ZMod p) ≠ 0
    · rw [if_pos h, if_pos h, eps_one' (by omega) h]
      have hc : ((sb (p ^ (k + 1)) y (p * d) : ℕ) : ZMod p) = (y : ZMod p) := by
        rw [sb_cast (dvdpow k) hpd]; push_cast; simp
      rw [eps_one' (by omega) (by rw [hc]; exact h)]
    · rw [if_neg h, if_neg h]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro z _
    rw [sb_mul hd, eps_two', eps_two']
    ring

lemma C_base1 (k d : ℕ) (hd0 : (d : ZMod p) ≠ 0) (hd : d ≤ p ^ (k + 1)) :
    Csum p (k + 1 + 1) (p * d) = p ^ (k + 1) * (2 * (p - 1) / p ^ 2) +
      (p ^ k * ((p - 2) * (lam p / p * (lam p / p))) + lam p / p * (Esum p k / p) +
      lam p / p * (Esum p k / p)) := by
  have hpd : p * d ≤ p ^ (k + 1 + 1) := by
    rw [pow_succ' p (k + 1)]; exact Nat.mul_le_mul_left p hd
  unfold Csum
  rw [split' (k + 1),
    Cunits hp2 (k + 1) (δ := p * d) (by simp [Nat.cast_mul]) hpd]
  congr 1
  simp_rw [show ∀ y, sb (p ^ (k + 1 + 1)) (p * y) (p * d) = p * sb (p ^ (k + 1)) y d
    from fun y => sb_mul2 hd]
  rw [split' k]
  -- units of y
  have hU : ∑ y ∈ range (p ^ (k + 1)), (if (y : ZMod p) ≠ 0 then
      eps p (k + 1 + 1) (p * y) * eps p (k + 1 + 1) (p * sb (p ^ (k + 1)) y d) else 0) =
      ∑ y ∈ range (p ^ (k + 1)), (if (y : ZMod p) ≠ 0 then
        (if (y : ZMod p) - d ≠ 0 then lam p / p * (lam p / p) else 0) else 0) +
      lam p / p * ∑ y ∈ range (p ^ (k + 1)), (if (y : ZMod p) = d then
        eps p (k + 1 + 1) (p * sb (p ^ (k + 1)) y d) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    have hc : ((sb (p ^ (k + 1)) y d : ℕ) : ZMod p) = (y : ZMod p) - d := sb_cast (dvdpow k) hd
    by_cases h : (y : ZMod p) ≠ 0
    · rw [if_pos h, if_pos h, eps_one' (by omega) h]
      by_cases h2 : (y : ZMod p) - d ≠ 0
      · rw [if_pos h2, eps_one' (by omega) (by rw [hc]; exact h2), if_neg (fun e => h2 (by rw [e, sub_self]))]
        ring
      · rw [if_neg h2, if_pos (sub_eq_zero.mp (not_not.mp h2))]; ring
    · have : (y : ZMod p) ≠ d := fun e => hd0 (by rw [← e]; exact not_not.mp h)
      rw [if_neg h, if_neg h, if_neg this]; ring
  have hS : ∑ y ∈ range (p ^ (k + 1)), (if (y : ZMod p) = d then
      eps p (k + 1 + 1) (p * sb (p ^ (k + 1)) y d) else 0) = Esum p k / p := by
    have hsh := sum_shift (N := p ^ (k + 1)) (δ := d) (by have := pos (p := p); positivity) hd
      (fun y m => if (y : ZMod p) = d then eps p (k + 1 + 1) (p * m) else 0)
    rw [hsh]
    have : ∀ m, (if (((m + d) % p ^ (k + 1) : ℕ) : ZMod p) = d then eps p (k + 1 + 1) (p * m) else 0) =
        (if (m : ZMod p) = 0 then eps p (k + 1 + 1) (p * m) else 0) := by
      intro m; rw [modN_cast (dvdpow k)]; push_cast
      simp only [add_eq_right]
    simp_rw [this]
    rw [nonunits k, Esum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro z _; exact eps_two'
  rw [hU, hS, units_zmod k (fun x => if x - (d : ZMod p) ≠ 0 then lam p / p * (lam p / p) else 0), sum_two_ne _ hd0]
  have hM : ∑ y ∈ range (p ^ k), eps p (k + 1 + 1) (p * (p * y)) *
      eps p (k + 1 + 1) (p * sb (p ^ (k + 1)) (p * y) d) = lam p / p * (Esum p k / p) := by
    rw [Esum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    have hc : ((sb (p ^ (k + 1)) (p * y) d : ℕ) : ZMod p) ≠ 0 := by
      rw [sb_cast (dvdpow k) hd]; simpa using hd0
    rw [eps_two', eps_one' (by omega) hc]; ring
  rw [hM]

lemma C_base0 (k d : ℕ) (hd0 : (d : ZMod p) ≠ 0) (hd : d ≤ p ^ (k + 1)) :
    Csum p (k + 1) d = p ^ k * ((p - 3 + chi (d : ZMod p) + chi (-(d : ZMod p))) / p ^ 2) +
      (E0 (d : ZMod p) + E0 (-(d : ZMod p))) * (p ^ k / p) := by
  unfold Csum
  rw [split' k]
  have hU : ∑ n ∈ range (p ^ (k + 1)), (if (n : ZMod p) ≠ 0 then
      eps p (k + 1) n * eps p (k + 1) (sb (p ^ (k + 1)) n d) else 0) =
      ∑ n ∈ range (p ^ (k + 1)), (if (n : ZMod p) ≠ 0 then
        (if (n : ZMod p) - (d : ZMod p) ≠ 0 then E0 (n : ZMod p) * E0 ((n : ZMod p) - (d : ZMod p)) else 0) else 0) +
      E0 (d : ZMod p) * ∑ n ∈ range (p ^ (k + 1)), (if (n : ZMod p) = (d : ZMod p) then
        eps p (k + 1) (sb (p ^ (k + 1)) n d) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _
    have hc : ((sb (p ^ (k + 1)) n d : ℕ) : ZMod p) = (n : ZMod p) - (d : ZMod p) := sb_cast (dvdpow k) hd
    by_cases h : (n : ZMod p) ≠ 0
    · rw [if_pos h, if_pos h, eps_unit' (by omega) h]
      by_cases h2 : (n : ZMod p) - (d : ZMod p) ≠ 0
      · rw [if_pos h2, eps_unit' (by omega) (by rw [hc]; exact h2), hc,
          if_neg (fun e => h2 (by rw [e, sub_self]))]
        ring
      · have e : (n : ZMod p) = (d : ZMod p) := sub_eq_zero.mp (not_not.mp h2)
        rw [if_neg h2, if_pos e, e]; ring
    · have : (n : ZMod p) ≠ (d : ZMod p) := fun e => hd0 (by rw [← e]; exact not_not.mp h)
      rw [if_neg h, if_neg h, if_neg this]; ring
  have hS : ∑ n ∈ range (p ^ (k + 1)), (if (n : ZMod p) = (d : ZMod p) then
      eps p (k + 1) (sb (p ^ (k + 1)) n d) else 0) = p ^ k / p := by
    have hsh := sum_shift (N := p ^ (k + 1)) (δ := d) (by have := pos (p := p); positivity) hd
      (fun n m => if (n : ZMod p) = (d : ZMod p) then eps p (k + 1) m else 0)
    rw [hsh]
    have : ∀ m, (if (((m + d) % p ^ (k + 1) : ℕ) : ZMod p) = (d : ZMod p) then eps p (k + 1) m else 0) =
        (if (m : ZMod p) = 0 then eps p (k + 1) m else 0) := by
      intro m; rw [modN_cast (dvdpow k)]; push_cast
      simp only [add_eq_right]
    simp_rw [this]
    rw [nonunits k, T1_val hp2]
  have hJ : ∑ n ∈ range (p ^ (k + 1)), (if (n : ZMod p) ≠ 0 then
      (if (n : ZMod p) - (d : ZMod p) ≠ 0 then E0 (n : ZMod p) * E0 ((n : ZMod p) - (d : ZMod p)) else 0) else 0) =
      p ^ k * ((p - 3 + chi (d : ZMod p) + chi (-(d : ZMod p))) / p ^ 2) := by
    rw [units_zmod k (fun x => if x - (d : ZMod p) ≠ 0 then E0 x * E0 (x - (d : ZMod p)) else 0),
      ← ZJ hp2 hd0]
    congr 1; apply Finset.sum_congr rfl; intro x _
    by_cases h1 : x ≠ 0 <;> by_cases h2 : x - (d : ZMod p) ≠ 0 <;> simp [h1, h2]
  have hM : ∑ y ∈ range (p ^ k), eps p (k + 1) (p * y) * eps p (k + 1) (sb (p ^ (k + 1)) (p * y) d) =
      E0 (-(d : ZMod p)) * (p ^ k / p) := by
    rw [← T1_val hp2 k, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    have hc : ((sb (p ^ (k + 1)) (p * y) d : ℕ) : ZMod p) = -(d : ZMod p) := by
      rw [sb_cast (dvdpow k) hd]; simp
    rw [eps_unit' (n := sb (p ^ (k + 1)) (p * y) d) (by omega) (by rw [hc]; simpa using hd0), hc]; ring
  rw [hU, hS, hJ, hM]; ring

end LT
