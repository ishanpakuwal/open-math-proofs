import EQ.Split
import EQ.Transport

namespace EQ
open Finset

/-- Gale's condition from the crude bounds `y ≤ Y`, fibres of `c` at most `Pc`,
and `Y ≤ K(|P| - Pc)`. -/
lemma gale_of_bounds {P : Type} [Fintype P] [DecidableEq P] {t K n : ℕ} (hn : 1 ≤ n)
    (c : P → Fin t) (y : Fin t → ℕ) (Y Pc : ℕ)
    (hsum : ∑ j, y j = K * (n - 1) * Fintype.card P) (hY : ∀ j, y j ≤ Y)
    (hp : ∀ j, #(univ.filter (fun v => c v = j)) ≤ Pc) (hkey : Y ≤ K * (Fintype.card P - Pc)) :
    ∀ C : Finset (Fin t), ∑ j ∈ C, y j ≤ ∑ v, min (K * (n - 1)) (K * #(C.erase (c v))) := by
  intro C
  by_cases hC : n ≤ #C
  · have : ∀ v, min (K * (n - 1)) (K * #(C.erase (c v))) = K * (n - 1) := by
      intro v; apply min_eq_left; apply Nat.mul_le_mul_left
      have := Finset.pred_card_le_card_erase (a := c v) (s := C); omega
    simp only [this, sum_const, card_univ, smul_eq_mul]
    calc ∑ j ∈ C, y j ≤ ∑ j, y j := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by rw [hsum]; ring
  · simp only [not_le] at hC
    have hmin : ∀ v, min (K * (n - 1)) (K * #(C.erase (c v))) = K * #(C.erase (c v)) := by
      intro v; apply min_eq_right; apply Nat.mul_le_mul_left
      have := Finset.card_erase_le (a := c v) (s := C); omega
    simp only [hmin]
    rw [← Finset.mul_sum]
    -- ∑_v #(C.erase (c v)) + #{v | c v ∈ C} = #C * |P|
    have hper : ∀ v, #(C.erase (c v)) + (if c v ∈ C then 1 else 0) = #C := by
      intro v; split_ifs with h
      · exact card_erase_add_one h
      · rw [erase_eq_of_notMem h]; simp
    have htot : ∑ v, #(C.erase (c v)) + #(univ.filter (fun v => c v ∈ C)) = #C * Fintype.card P := by
      rw [card_filter, ← sum_add_distrib, sum_congr rfl (fun v _ => hper v)]
      simp [mul_comm]
    have hfib : #(univ.filter (fun v => c v ∈ C)) ≤ #C * Pc := by
      rw [card_eq_sum_card_fiberwise (f := c) (t := C) (fun v hv => by simpa using hv)]
      calc ∑ j ∈ C, #((univ.filter (fun v => c v ∈ C)).filter (fun v => c v = j))
          ≤ ∑ j ∈ C, Pc := by
            apply sum_le_sum; intro j hj
            refine le_trans (card_le_card ?_) (hp j)
            intro v; simp only [mem_filter, mem_univ, true_and]; exact fun h => h.2
        _ = #C * Pc := by simp
    have hyC : ∑ j ∈ C, y j ≤ #C * Y := by
      calc ∑ j ∈ C, y j ≤ ∑ j ∈ C, Y := sum_le_sum (fun j _ => hY j)
        _ = #C * Y := by simp
    have h1 : #C * Y ≤ #C * (K * (Fintype.card P - Pc)) := Nat.mul_le_mul_left _ hkey
    have h2 : #C * (K * (Fintype.card P - Pc)) = K * (#C * Fintype.card P - #C * Pc) := by
      rw [← Nat.mul_sub, mul_left_comm]
    have h3 : K * (#C * Fintype.card P - #C * Pc) ≤ K * ∑ v, #(C.erase (c v)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- One level of the construction. -/
lemma level_step {P : Type} [Fintype P] [DecidableEq P] {t k n : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (ht : n ≤ t) (c : P → Fin t) (y : Fin t → ℕ)
    (hsum : ∑ j, y j = (k - 1) * (n - 1) * Fintype.card P)
    (hgale : ∀ C : Finset (Fin t), ∑ j ∈ C, y j ≤
      ∑ v, min ((k - 1) * (n - 1)) ((k - 1) * #(C.erase (c v)))) :
    ∃ g : P → Fin (k - 1) × Fin (n - 1) → Fin t,
      (∀ v ab, g v ab ≠ c v) ∧ (∀ v a b b', g v (a, b) = g v (a, b') → b = b') ∧
      (∀ j, ∑ v, #(univ.filter (fun ab => g v ab = j)) = y j) := by
  classical
  have hm : (k - 1) * (n - 1) ≤ (t - 1) * (k - 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨μ, h0, hle, hrow, hcol⟩ := transport (K := k - 1) c y hm hsum hgale
  have hs : ∀ v, ∃ g : Fin (k - 1) × Fin (n - 1) → Fin t,
      (∀ a b b', g (a, b) = g (a, b') → b = b') ∧
      (∀ j, #(univ.filter (fun ab => g ab = j)) = μ v j) := fun v =>
    split_round_robin (μ v) (by rw [hrow v, mul_comm]) (hle v)
  choose g hg1 hg2 using hs
  refine ⟨g, ?_, hg1, ?_⟩
  · intro v ab h
    have := hg2 v (c v)
    rw [h0 v, card_eq_zero, filter_eq_empty_iff] at this
    exact this (mem_univ ab) h
  · intro j; simp only [hg2, hcol]

end EQ
