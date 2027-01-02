import LT.Gek5

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

lemma fiber3 (k : ℕ) (G : ZMod (p ^ k) → ZMod (p ^ k) → ZMod (p ^ k) → ℚ) :
    ∑ x : ZMod (p ^ (k + 1 + 1)), ∑ y : ZMod (p ^ (k + 1 + 1)), ∑ z : ZMod (p ^ (k + 1 + 1)),
      G (pi2 k x) (pi2 k y) (pi2 k z) = (p : ℚ) ^ 6 * ∑ a, ∑ b, ∑ c, G a b c := by
  have h1 : ∀ x y : ZMod (p ^ (k + 1 + 1)), ∑ z : ZMod (p ^ (k + 1 + 1)), G (pi2 k x) (pi2 k y) (pi2 k z) =
      (p : ℚ) ^ 2 * ∑ c, G (pi2 k x) (pi2 k y) c := by
    intro x y; exact fiber_pi2 k (fun c => G (pi2 k x) (pi2 k y) c)
  simp_rw [h1]
  have h2 : ∀ x : ZMod (p ^ (k + 1 + 1)), ∑ y : ZMod (p ^ (k + 1 + 1)), (p : ℚ) ^ 2 * ∑ c, G (pi2 k x) (pi2 k y) c =
      (p : ℚ) ^ 2 * ((p : ℚ) ^ 2 * ∑ b, ∑ c, G (pi2 k x) b c) := by
    intro x; rw [← Finset.mul_sum]; congr 1
    exact fiber_pi2 k (fun b => ∑ c, G (pi2 k x) b c)
  simp_rw [h2]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h3 : ∑ x : ZMod (p ^ (k + 1 + 1)), ∑ b, ∑ c, G (pi2 k x) b c = (p : ℚ) ^ 2 * ∑ a, ∑ b, ∑ c, G a b c :=
    fiber_pi2 k (fun a => ∑ b, ∑ c, G a b c)
  rw [h3]; ring

lemma hN (k : ℕ) (f : ZMod (p ^ (k + 1)) → ℚ) :
    ∑ x : ZMod (p ^ (k + 1)), (if pi k x = 0 then f x else 0) =
      (1 / p) * ∑ y : ZMod (p ^ (k + 1)), f ((p : ZMod (p ^ (k + 1))) * y) := by
  rw [NU]; have h0 : (p : ℚ) ≠ 0 := pQ; field_simp

lemma Qcnt_sum' (N : ℕ) [NeZero N] (d : ZMod N) :
    (Qcnt N d : ℚ) = ∑ b : ZMod N, ∑ c : ZMod N, ∑ a : ZMod N,
      (if a ^ 2 + b * c = d then 1 else 0) := by
  rw [Qcnt_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm

lemma T_nonunit (k : ℕ) (d : ZMod (p ^ (k + 1 + 1))) (hd : pi (k + 1) d = 0) :
    ∑ b : ZMod (p ^ (k + 1 + 1)), ∑ c : ZMod (p ^ (k + 1 + 1)),
      (if pi (k + 1) b = 0 ∧ pi (k + 1) c = 0 then rt (k + 1) (d - b * c) else 0) =
    if p ^ 2 ∣ d.val then (p : ℚ) ^ 3 * Qcnt (p ^ k) ((d.val / p ^ 2 : ℕ) : ZMod (p ^ k)) else 0 := by
  have e1 : ∀ b c : ZMod (p ^ (k + 1 + 1)),
      (if pi (k + 1) b = 0 ∧ pi (k + 1) c = 0 then rt (k + 1) (d - b * c) else 0) =
      if pi (k + 1) b = 0 then (if pi (k + 1) c = 0 then ∑ a : ZMod (p ^ (k + 1 + 1)),
        (if pi (k + 1) a = 0 then (if a ^ 2 + b * c = d then (1 : ℚ) else 0) else 0) else 0) else 0 := by
    intro b c
    by_cases hb : pi (k + 1) b = 0
    · by_cases hc : pi (k + 1) c = 0
      · rw [if_pos ⟨hb, hc⟩, if_pos hb, if_pos hc, rt]
        apply Finset.sum_congr rfl; intro a _
        by_cases ha : pi (k + 1) a = 0
        · rw [if_pos ha]; congr 1; exact propext eq_sub_iff_add_eq
        · rw [if_neg ha, if_neg]
          intro h
          have := congrArg (pi (k + 1)) h
          rw [map_pow, map_sub, map_mul, hd, hb, zero_mul, sub_zero] at this
          exact ha (pow_eq_zero_iff two_ne_zero |>.mp this)
      · rw [if_neg (fun h => hc h.2), if_pos hb, if_neg hc]
    · rw [if_neg (fun h => hb h.1), if_neg hb]
  simp_rw [e1]
  have e1' : ∀ b : ZMod (p ^ (k + 1 + 1)), (∑ c : ZMod (p ^ (k + 1 + 1)),
      if pi (k + 1) b = 0 then (if pi (k + 1) c = 0 then ∑ a : ZMod (p ^ (k + 1 + 1)),
        (if pi (k + 1) a = 0 then (if a ^ 2 + b * c = d then (1 : ℚ) else 0) else 0) else 0) else 0) =
      if pi (k + 1) b = 0 then ∑ c : ZMod (p ^ (k + 1 + 1)), (if pi (k + 1) c = 0 then ∑ a : ZMod (p ^ (k + 1 + 1)),
        (if pi (k + 1) a = 0 then (if a ^ 2 + b * c = d then (1 : ℚ) else 0) else 0) else 0) else 0 := by
    intro b; split_ifs <;> simp
  simp_rw [e1']
  simp only [hN]
  simp_rw [← Finset.mul_sum]
  have e2 : ∀ y y' y'' : ZMod (p ^ (k + 1 + 1)),
      (if ((p : ZMod (p ^ (k + 1 + 1))) * y'') ^ 2 + (p : ZMod (p ^ (k + 1 + 1))) * y *
        ((p : ZMod (p ^ (k + 1 + 1))) * y') = d then (1 : ℚ) else 0) =
      (fun z z' z'' : ZMod (p ^ k) => if p ^ 2 ∣ d.val ∧ z'' ^ 2 + z * z' =
        ((d.val / p ^ 2 : ℕ) : ZMod (p ^ k)) then (1 : ℚ) else 0) (pi2 k y) (pi2 k y') (pi2 k y'') := by
    intro y y' y''
    have : ((p : ZMod (p ^ (k + 1 + 1))) * y'') ^ 2 + (p : ZMod (p ^ (k + 1 + 1))) * y *
        ((p : ZMod (p ^ (k + 1 + 1))) * y') = (p : ZMod (p ^ (k + 1 + 1))) ^ 2 * (y'' ^ 2 + y * y') := by ring
    simp only
    rw [this]; simp only [CD, map_add, map_mul, map_pow]
  simp_rw [e2]
  have hf := fiber3 k (fun z z' z'' : ZMod (p ^ k) => if p ^ 2 ∣ d.val ∧ z'' ^ 2 + z * z' =
        ((d.val / p ^ 2 : ℕ) : ZMod (p ^ k)) then (1 : ℚ) else 0)
  try simp only at hf
  rw [hf]
  by_cases h : p ^ 2 ∣ d.val
  · rw [if_pos h, Qcnt_sum']
    simp only [h, true_and]
    have h0 : (p : ℚ) ≠ 0 := pQ
    field_simp
  · rw [if_neg h]; simp [h]

end LT
