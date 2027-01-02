import LT.Gek1

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def rt (k : ℕ) (u : ZMod (p ^ (k + 1))) : ℚ :=
  ∑ a : ZMod (p ^ (k + 1)), (if a ^ 2 = u then 1 else 0)

variable (hp2 : p ≠ 2)
include hp2

lemma chi_sq_one {y : ZMod p} (hy : y ≠ 0) (hs : IsSquare y) : chi y = 1 := by
  simp [chi, (quadraticChar_one_iff_isSquare hy).mpr hs]

lemma chi_nsq {y : ZMod p} (hs : ¬ IsSquare y) : chi y = -1 := by
  simp [chi, quadraticChar_neg_one_iff_not_isSquare.mpr hs]

lemma rt_le {k : ℕ} {u : ZMod (p ^ (k + 1))} (hu : pi k u ≠ 0) : rt k u ≤ 2 := by
  by_cases h : ∃ a : ZMod (p ^ (k + 1)), a ^ 2 = u
  · obtain ⟨a, ha⟩ := h
    have hpa : pi k a ≠ 0 := by
      intro e; apply hu; rw [← ha, map_pow, e]; simp
    have : ∀ b : ZMod (p ^ (k + 1)), (if b ^ 2 = u then (1 : ℚ) else 0) ≤
        (if b = a then 1 else 0) + (if b = -a then 1 else 0) := by
      intro b
      by_cases hb : b ^ 2 = u
      · rw [if_pos hb]
        rcases sq_eq_sq_unit hp2 hpa (hb.trans ha.symm) with e | e
        · rw [if_pos e]; split_ifs <;> norm_num
        · rw [if_pos e]; split_ifs <;> norm_num
      · rw [if_neg hb]; split_ifs <;> norm_num
    calc rt k u ≤ ∑ b : ZMod (p ^ (k + 1)), ((if b = a then (1 : ℚ) else 0) +
          (if b = -a then 1 else 0)) := Finset.sum_le_sum (fun b _ => this b)
      _ = 2 := by rw [Finset.sum_add_distrib]; simp; norm_num
  · push_neg at h
    have : rt k u = 0 := by
      unfold rt; apply Finset.sum_eq_zero; intro a _; rw [if_neg (h a)]
    rw [this]; norm_num

lemma rt_nsq {k : ℕ} {u : ZMod (p ^ (k + 1))} (hs : ¬ IsSquare (pi k u)) : rt k u = 0 := by
  unfold rt; apply Finset.sum_eq_zero; intro a _
  rw [if_neg]; intro e; apply hs; rw [← e, map_pow]; exact ⟨pi k a, sq _⟩

lemma count_sq : ∑ y : ZMod p, (if y ≠ 0 then (if IsSquare y then (1 : ℚ) else 0) else 0) =
    (p - 1) / 2 := by
  have h : ∀ y : ZMod p, (if y ≠ 0 then (if IsSquare y then (1 : ℚ) else 0) else 0) =
      (if y ≠ 0 then (1 + chi y) / 2 else 0) := by
    intro y; by_cases hy : y = 0
    · simp [hy]
    · rw [if_pos hy, if_pos hy]
      by_cases hs : IsSquare y
      · rw [if_pos hs, chi_sq_one hp2 hy hs]; norm_num
      · rw [if_neg hs, chi_nsq hp2 hs]; norm_num
  simp_rw [h]; rw [snz, ← Finset.sum_div, Finset.sum_add_distrib, chi_sum hp2]
  simp [Finset.card_univ, ZMod.card, chi_zero]; ring

lemma rt_val {k : ℕ} {u : ZMod (p ^ (k + 1))} (hu : pi k u ≠ 0) : rt k u = 1 + chi (pi k u) := by
  by_cases hs : IsSquare (pi k u)
  · rw [chi_sq_one hp2 hu hs]
    -- counting argument
    set S := fun v : ZMod (p ^ (k + 1)) => (if pi k v ≠ 0 then (if IsSquare (pi k v) then (1 : ℚ)
      else 0) else 0)
    have hA : ∑ v, S v * rt k v = p ^ k * (p - 1) := by
      have e1 : ∀ v, S v * rt k v = (if pi k v ≠ 0 then rt k v else 0) := by
        intro v; simp only [S]
        by_cases h0 : pi k v ≠ 0
        · rw [if_pos h0, if_pos h0]
          by_cases h1 : IsSquare (pi k v)
          · rw [if_pos h1, one_mul]
          · rw [if_neg h1, zero_mul, rt_nsq hp2 h1]
        · rw [if_neg h0, if_neg h0, zero_mul]
      simp_rw [e1]
      unfold rt
      have e3 : ∀ v : ZMod (p ^ (k + 1)), (if pi k v ≠ 0 then
          ∑ a : ZMod (p ^ (k + 1)), (if a ^ 2 = v then (1 : ℚ) else 0) else 0) =
          ∑ a : ZMod (p ^ (k + 1)), (if a ^ 2 = v then (if pi k v ≠ 0 then (1 : ℚ) else 0) else 0) := by
        intro v
        by_cases h0 : pi k v ≠ 0
        · rw [if_pos h0]; apply Finset.sum_congr rfl; intro a _; rw [if_pos h0]
        · rw [if_neg h0]; symm; apply Finset.sum_eq_zero; intro a _; rw [if_neg h0]; simp
      simp_rw [e3]
      rw [Finset.sum_comm]
      have e2 : ∀ a : ZMod (p ^ (k + 1)), ∑ v : ZMod (p ^ (k + 1)),
          (if a ^ 2 = v then (if pi k v ≠ 0 then (1 : ℚ) else 0) else 0) =
          (if pi k a ≠ 0 then 1 else 0) := by
        intro a
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, if_true, map_pow, ne_eq, pow_eq_zero_iff, two_ne_zero,
          not_false_eq_true]
      simp_rw [e2]
      rw [fiber_pi k (fun y => if y ≠ 0 then (1 : ℚ) else 0), sum_const_ne]; ring
    have hB : ∑ v, S v = p ^ k * ((p - 1) / 2) := by
      rw [fiber_pi k (fun y => if y ≠ 0 then (if IsSquare y then (1 : ℚ) else 0) else 0),
        count_sq hp2]
    have hC : ∑ v, S v * (2 - rt k v) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hA, ← Finset.sum_mul, hB]
      ring
    have hnn : ∀ v ∈ (Finset.univ : Finset (ZMod (p ^ (k + 1)))), 0 ≤ S v * (2 - rt k v) := by
      intro v _; simp only [S]
      by_cases h0 : pi k v ≠ 0
      · rw [if_pos h0]
        by_cases h1 : IsSquare (pi k v)
        · rw [if_pos h1, one_mul]; linarith [rt_le hp2 h0]
        · rw [if_neg h1, zero_mul]
      · rw [if_neg h0, zero_mul]
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hC u (Finset.mem_univ _)
    simp only [S, if_pos hu, if_pos hs, one_mul] at this
    linarith
  · rw [rt_nsq hp2 hs, chi_nsq hp2 hs]; ring

end LT
