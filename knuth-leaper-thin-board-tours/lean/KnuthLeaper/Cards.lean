import KnuthLeaper.Comp

namespace KL

open Finset

lemma card_par (T : ℕ) : ((range T).filter (fun t => t % 2 = 1)).card = T / 2 ∧
    ((range T).filter (fun t => t % 2 = 0)).card = (T + 1) / 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.range_add_one, filter_insert, filter_insert]
    rcases Nat.mod_two_eq_zero_or_one T with h | h
    · simp only [h, if_true, if_false, zero_ne_one, one_ne_zero]
      rw [card_insert_of_notMem (by simp)]; omega
    · simp only [h, if_true, if_false, zero_ne_one, one_ne_zero]
      rw [card_insert_of_notMem (by simp)]; omega

/-- Row counts in one column: even rows y ≤ 2k with t+y odd, and odd rows with t+y odd. -/
lemma rows_even (k t : ℕ) : ((univ : Finset (Fin (2*k+1))).filter
    (fun y : Fin (2*k+1) => (t + (y : ℕ)) % 2 = 1 ∧ (y : ℕ) % 2 = 0)).card = if t % 2 = 1 then k + 1 else 0 := by
  rw [card_eq_sum_ones, sum_filter,
    Fin.sum_univ_eq_sum_range (fun y => if (t + y) % 2 = 1 ∧ y % 2 = 0 then 1 else 0)]
  induction k with
  | zero => simp only [mul_zero, zero_add, sum_range_one, add_zero, and_true, Nat.zero_mod, and_false, not_true_eq_false, ite_false]; try (split_ifs <;> omega)
  | succ k ih =>
    rw [show 2 * (k+1) + 1 = 2*k+1+1+1 by ring, sum_range_succ, sum_range_succ, ih]
    split_ifs <;> omega

lemma rows_odd (k t : ℕ) : ((univ : Finset (Fin (2*k+1))).filter
    (fun y : Fin (2*k+1) => (t + (y : ℕ)) % 2 = 1 ∧ ¬ (y : ℕ) % 2 = 0)).card = if t % 2 = 0 then k else 0 := by
  rw [card_eq_sum_ones, sum_filter,
    Fin.sum_univ_eq_sum_range (fun y => if (t + y) % 2 = 1 ∧ ¬ y % 2 = 0 then 1 else 0)]
  induction k with
  | zero => simp only [mul_zero, zero_add, sum_range_one, add_zero, and_true, Nat.zero_mod, and_false, not_true_eq_false, ite_false]; try (split_ifs <;> omega)
  | succ k ih =>
    rw [show 2 * (k+1) + 1 = 2*k+1+1+1 by ring, sum_range_succ, sum_range_succ, ih]
    split_ifs <;> omega

/-- Reindex columns of class c by their block number. -/
lemma sum_class (q c n T : ℕ) (hc : c < q) (hT : ∀ t, q * t + c < n ↔ t < T) (f : ℕ → ℕ) :
    ∑ x ∈ (range n).filter (fun x => x % q = c), f (x / q) = ∑ t ∈ range T, f t := by
  have hq : 0 < q := by omega
  apply sum_nbij' (fun x => x / q) (fun t => q * t + c)
  · intro x hx
    try simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_filter, Finset.mem_coe] at hx
    simp only [coe_range, Set.mem_Iio, mem_range, Finset.mem_coe]
    rw [← hT]
    have := Nat.div_add_mod x q
    rw [hx.2] at this; omega
  · intro t ht
    simp only [coe_range, Set.mem_Iio, mem_range, Finset.mem_coe] at ht
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_filter, Finset.mem_coe]
    refine ⟨(hT t).mpr ht, ?_⟩
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hc
  · intro x hx
    try simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_filter, Finset.mem_coe] at hx
    have := Nat.div_add_mod x q
    rw [hx.2] at this; simpa using this
  · intro t _
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hc]; simp
  · intro x _; rfl

variable {k n : ℕ}

lemma card_comp_split (k n c : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((comp k n c 1).filter (fun a => P (a.2 : ℕ))).card =
      ∑ x ∈ (range n).filter (fun x => x % (2*k) = c),
        ((univ : Finset (Fin (2*k+1))).filter (fun y : Fin (2*k+1) => (x / (2*k) + (y : ℕ)) % 2 = 1 ∧ P y)).card := by
  rw [comp, filter_filter, card_eq_sum_ones, sum_filter]
  rw [← univ_product_univ, sum_product]
  rw [Fin.sum_univ_eq_sum_range (fun x => ∑ y : Fin (2*k+1),
      if (x % (2*k) = c ∧ (x / (2*k) + (y:ℕ)) % 2 = 1) ∧ P y then 1 else 0) n]
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  split_ifs with h
  · rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl; intro y _; simp [h]
  · apply sum_eq_zero; intro y _; simp [h]

theorem comp_counts (hk : 1 ≤ k) (c T : ℕ) (hc : c < 2*k) (hT : ∀ t, 2*k * t + c < n ↔ t < T) :
    ((comp k n c 1).filter (fun a => (a.2 : ℕ) % 2 = 0)).card = (k+1) * (T / 2) ∧
    ((comp k n c 1).filter (fun a => ¬ (a.2 : ℕ) % 2 = 0)).card = k * ((T + 1) / 2) := by
  constructor
  · rw [card_comp_split k n c (fun y => y % 2 = 0)]
    simp only [rows_even]
    rw [sum_class _ _ _ T hc hT (fun t => if t % 2 = 1 then k + 1 else 0), ← sum_filter,
      sum_const, smul_eq_mul, (card_par T).1, Nat.mul_comm]
  · rw [card_comp_split k n c (fun y => ¬ y % 2 = 0)]
    simp only [rows_odd]
    rw [sum_class _ _ _ T hc hT (fun t => if t % 2 = 0 then k else 0), ← sum_filter,
      sum_const, smul_eq_mul, (card_par T).2, Nat.mul_comm]

end KL
