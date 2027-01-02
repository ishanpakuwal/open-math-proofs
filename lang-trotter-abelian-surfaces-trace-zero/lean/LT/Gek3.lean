import LT.Gek2

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

lemma Qcnt_sum (N : ℕ) [NeZero N] (d : ZMod N) :
    (Qcnt N d : ℚ) = ∑ a : ZMod N, ∑ b : ZMod N, ∑ c : ZMod N,
      (if a ^ 2 + b * c = d then 1 else 0) := by
  unfold Qcnt
  rw [Finset.card_filter, Nat.cast_sum]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  split_ifs <;> simp

lemma sum_mul_eq_unit {N : ℕ} [NeZero N] {b : ZMod N} (hb : IsUnit b) (e : ZMod N) :
    ∑ c : ZMod N, (if b * c = e then (1 : ℚ) else 0) = 1 := by
  have : ∑ c : ZMod N, (if b * c = e then (1 : ℚ) else 0) =
      ∑ c : ZMod N, (if c = e then (1 : ℚ) else 0) :=
    Fintype.sum_equiv (Units.mulLeft hb.unit) _ _ (fun c => by simp)
  rw [this]; simp

variable (hp2 : p ≠ 2)
include hp2

lemma card_units (k : ℕ) : ∑ b : ZMod (p ^ (k + 1)), (if pi k b ≠ 0 then (1 : ℚ) else 0) =
    p ^ k * (p - 1) := by
  rw [fiber_pi k (fun y => if y ≠ 0 then (1 : ℚ) else 0), sum_const_ne]; ring

lemma card_nonunits (k : ℕ) : ∑ b : ZMod (p ^ (k + 1)), (if pi k b = 0 then (1 : ℚ) else 0) =
    p ^ k := by
  rw [fiber_pi k (fun y => if y = 0 then (1 : ℚ) else 0)]; simp

lemma sqrts (x : ZMod p) : ∑ y : ZMod p, (if y ^ 2 = x then (1 : ℚ) else 0) = 1 + chi x := by
  have h := quadraticChar_card_sqrts (ringChar_ne hp2) x
  rw [Finset.sum_boole]
  have e1 : (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x)) = {y : ZMod p | y ^ 2 = x}.toFinset := by
    ext y; simp
  have : ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x)).card : ℤ) = quadraticChar (ZMod p) x + 1 := by
    rw [e1, h]
  simp only [chi]
  have := congrArg (fun z : ℤ => (z : ℚ)) this
  push_cast at this; rw [this]; ring

/-- the decomposition of Q by units -/
lemma Q_decomp (k : ℕ) (d : ZMod (p ^ (k + 1))) :
    (Qcnt (p ^ (k + 1)) d : ℚ) = p ^ (k + 1) * (p ^ k * (p - 1)) +
      p ^ k * (p - 1) * (p ^ k * (1 + chi (pi k d))) +
      ∑ b : ZMod (p ^ (k + 1)), ∑ c : ZMod (p ^ (k + 1)),
        (if pi k b = 0 ∧ pi k c = 0 then rt k (d - b * c) else 0) := by
  rw [Qcnt_sum]
  -- inner sums
  have hI : ∀ a : ZMod (p ^ (k + 1)), ∑ b : ZMod (p ^ (k + 1)), ∑ c : ZMod (p ^ (k + 1)),
      (if a ^ 2 + b * c = d then (1 : ℚ) else 0) =
      p ^ k * (p - 1) + p ^ k * (p - 1) * (if pi k (d - a ^ 2) = 0 then 1 else 0) +
      ∑ b : ZMod (p ^ (k + 1)), ∑ c : ZMod (p ^ (k + 1)),
        (if pi k b = 0 ∧ pi k c = 0 then (if a ^ 2 = d - b * c then 1 else 0) else 0) := by
    intro a
    set e := d - a ^ 2
    have hcond : ∀ b c : ZMod (p ^ (k + 1)), (a ^ 2 + b * c = d) ↔ (b * c = e) := by
      intro b c; show _ ↔ b * c = d - a ^ 2
      constructor <;> intro h <;> linear_combination h
    have hcond2 : ∀ b c : ZMod (p ^ (k + 1)), (a ^ 2 = d - b * c) ↔ (b * c = e) := by
      intro b c; show _ ↔ b * c = d - a ^ 2
      constructor <;> intro h <;> linear_combination h
    simp_rw [hcond, hcond2]
    -- split b by units
    have hsplit : ∀ b : ZMod (p ^ (k + 1)), ∑ c : ZMod (p ^ (k + 1)), (if b * c = e then (1 : ℚ) else 0) =
        (if pi k b ≠ 0 then 1 else 0) +
        ∑ c : ZMod (p ^ (k + 1)), (if pi k b = 0 ∧ pi k c ≠ 0 then (if b * c = e then 1 else 0) else 0) +
        ∑ c : ZMod (p ^ (k + 1)), (if pi k b = 0 ∧ pi k c = 0 then (if b * c = e then 1 else 0) else 0) := by
      intro b
      by_cases hb : pi k b ≠ 0
      · rw [if_pos hb, sum_mul_eq_unit ((unit_iff_pi k b).mpr hb)]
        simp [hb]
      · rw [if_neg hb, zero_add, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro c _
        push_neg at hb
        by_cases hc : pi k c = 0 <;> simp [hb, hc]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, card_units hp2 k]
    congr 1; congr 1
    -- middle term
    rw [Finset.sum_comm]
    have hmid : ∀ c : ZMod (p ^ (k + 1)), ∑ b : ZMod (p ^ (k + 1)),
        (if pi k b = 0 ∧ pi k c ≠ 0 then (if b * c = e then (1 : ℚ) else 0) else 0) =
        (if pi k c ≠ 0 then 1 else 0) * (if pi k e = 0 then 1 else 0) := by
      intro c
      by_cases hc : pi k c ≠ 0
      · have hu := (unit_iff_pi k c).mpr hc
        have : ∑ b : ZMod (p ^ (k + 1)),
            (if pi k b = 0 ∧ pi k c ≠ 0 then (if b * c = e then (1 : ℚ) else 0) else 0) =
            ∑ b : ZMod (p ^ (k + 1)), (if b = e * hu.unit⁻¹ then
              (if pi k b = 0 then (1 : ℚ) else 0) else 0) := by
          apply Finset.sum_congr rfl; intro b _
          have hiff : b * c = e ↔ b = e * hu.unit⁻¹ := by
            constructor
            · intro h; rw [← h]; simp [mul_assoc]
            · intro h; rw [h]; simp [mul_assoc]
          by_cases h1 : b * c = e
          · rw [if_pos (hiff.mp h1)]; by_cases h2 : pi k b = 0 <;> simp [h1, h2, hc]
          · rw [if_neg (fun h => h1 (hiff.mpr h))]; simp [h1]
        rw [this, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, if_true, if_pos hc, one_mul]
        rw [map_mul]
        have : pi k (((hu.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ)) : ZMod (p ^ (k + 1))) ≠ 0 := by
          rw [← unit_iff_pi]; exact Units.isUnit _
        by_cases he : pi k e = 0
        · simp [he]
        · simp [he, this]; exact hc
      · simp [hc]
    simp_rw [hmid]
    rw [← Finset.sum_mul, card_units hp2 k]
  simp_rw [hI]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
  congr 1
  · congr 1
    · push_cast; ring
    · congr 1
      have : ∀ a : ZMod (p ^ (k + 1)), (if pi k (d - a ^ 2) = 0 then (1 : ℚ) else 0) =
          (fun y => if y ^ 2 = pi k d then (1 : ℚ) else 0) (pi k a) := by
        intro a; simp only; rw [map_sub, map_pow]
        by_cases h : pi k a ^ 2 = pi k d
        · rw [if_pos (by rw [h, sub_self]), if_pos h]
        · rw [if_neg (fun e => h (sub_eq_zero.mp e).symm), if_neg h]
      simp_rw [this]
      rw [fiber_pi k (fun y => if y ^ 2 = pi k d then (1 : ℚ) else 0), sqrts hp2]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    by_cases h : pi k b = 0 ∧ pi k c = 0
    · simp only [if_pos h, rt]
    · simp only [if_neg h, Finset.sum_const_zero]

end LT
