import TB.D

namespace TB

open Finset

theorem sum_SB_c (m k : ℕ) (G : Bool × ℕ × ℕ → ℕ) :
    ∑ d ∈ SB m, G d * (if d.2.2 = k then 1 else 0) =
      if k ≤ m then ∑ l ∈ range (m + 2), (G (true, l, k) + G (false, l, k)) else 0 := by
  rw [sum_SB, Finset.sum_product]
  have : ∀ l, ∑ c ∈ range (m + 1), (G (true, l, c) * (if c = k then 1 else 0) +
      G (false, l, c) * (if c = k then 1 else 0)) =
      if k ≤ m then G (true, l, k) + G (false, l, k) else 0 := by
    intro l
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs <;> first | rfl | omega | simp
  simp only [this]
  split_ifs <;> simp

theorem count_eq_sum {n t k : ℕ} (hn : 1 ≤ n) :
    ((H n t).filter (fun σ => cov σ = k)).card =
      if k ≤ n then ∑ l ∈ range (n + 2), (FY n t l k + FX n t l k) else 0 := by
  classical
  rw [Finset.card_filter]
  have h := sum_agg (m := n) (t := t) (S := SB n) (fun σ hσ => D_mem_SB (cnt_F n hn t) hσ)
    (fun d => if d.2.2 = k then 1 else 0)
  have hD : ∀ σ, (D n t σ).2.2 = cov σ := fun σ => rfl
  simp only [hD] at h
  rw [h]
  simp only [cnt_F n hn t]
  rw [sum_SB_c]
  rfl

/-- **Conjecture 7.2 of Fang–Mühle–Novelli**, in the pattern-avoidance model: the number of
elements of `H n t` with exactly `k` lower covers is `C(n-t, k) C(n+t, k)`. -/
theorem conj72 {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n) (k : ℕ) :
    ((H n t).filter (fun σ => cov σ = k)).card = (n - t).choose k * (n + t).choose k := by
  rw [count_eq_sum hn]
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    rw [Finset.sum_add_distrib, SY0r hn, SX0r hn]
    split_ifs with hk
    · rcases k with _ | c
      · simp
      · simp only [Nat.sub_zero, Nat.add_zero]
        have hp : n.choose (c+1) = (n-1).choose c + (n-1).choose (c+1) := by
          conv_lhs => rw [show n = (n-1)+1 by omega]
          exact pascal _ _
        by_cases h2 : c + 2 ≤ n
        · rw [if_pos h2, if_neg (by omega), add_zero]
          rw [show n.choose (c+1) * n.choose (c+1) =
            n.choose (c+1) * ((n-1).choose c + (n-1).choose (c+1)) from by rw [← hp]]
          ring
        · rw [if_neg h2]
          by_cases h3 : c + 1 = n
          · subst h3
            rw [if_pos rfl, Nat.add_sub_cancel, Nat.choose_eq_zero_of_lt (show c < c + 1 by omega),
              Nat.choose_self]
          · rw [if_neg h3, Nat.choose_eq_zero_of_lt (show n < c + 1 by omega)]; simp
    · rw [Nat.choose_eq_zero_of_lt (show n - 0 < k by omega)]; simp
  · obtain ⟨a, rfl⟩ : ∃ a, n = t + a := ⟨n - t, by omega⟩
    rw [Finset.sum_add_distrib, SYr h0, SXr h0, show t + a - t = a by omega]
    by_cases hk : k ≤ t + a
    · rw [if_pos hk]
      rcases k with _ | c
      · simp only [Nat.choose_zero_right]; split_ifs <;> omega
      · simp only
        by_cases ha : 1 ≤ a
        · rw [if_pos ha, if_pos ha, show a.choose (c+1) = (a-1).choose c + (a-1).choose (c+1) by
            conv_lhs => rw [show a = (a-1)+1 by omega]
            exact pascal _ _]
          ring
        · rw [if_neg ha, if_neg ha, show a = 0 by omega]; simp
    · rw [if_neg hk, Nat.choose_eq_zero_of_lt (show a < k by omega)]; simp

end TB

namespace TB
#print axioms conj72
end TB
