import Cnt.Bridge
import Cds.Main

/-! The count of cds-sortable permutations. -/

open Equiv Finset Function

namespace Cnt

lemma sum_powerset_split {β : Type*} [DecidableEq β] (B : Finset β) (f : Finset β → ℤ)
    (hB : 1 ≤ B.card) :
    ∑ A ∈ B.powerset, f A = f ∅ + ∑ x ∈ B, f {x} +
      ∑ a ∈ Ico 2 (B.card + 1), ∑ A ∈ powersetCard a B, f A := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (B.card + 1))
    (fun A hA => mem_range.2 (Nat.lt_succ_of_le (card_le_card (mem_powerset.1 hA))))]
  simp_rw [← powersetCard_eq_filter]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega),
    sum_eq_sum_Ico_succ_bot (by omega), powersetCard_zero, sum_singleton, powersetCard_one, sum_map]
  simp only [add_assoc]; rfl

section generic
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma T_layer (B : Finset α) (Z : Perm α) {a : ℕ} (h2 : 2 ≤ a) :
    ∑ A ∈ powersetCard a B, T A Z =
      ((a - 2).factorial : ℤ) * ((Fintype.card α - a).factorial : ℤ) * S Z B a := by
  unfold S; rw [mul_sum]
  apply sum_congr rfl; intro A hA
  have hc := (mem_powersetCard.1 hA).2
  rw [T_ge_two (m := a - 2) (by omega), card_univ_sdiff, hc]
  split_ifs <;> ring

end generic

section fin
variable (m : ℕ)

/-- `X = (0 1 ⋯ n)` and `X' = X (0 n)` on `Fin (n+1)`, with `n = m + 2`. -/
abbrev X : Perm (Fin (m + 3)) := finRotate (m + 3)
abbrev X' : Perm (Fin (m + 3)) := X m * swap 0 (Fin.last (m + 2))

lemma X_cycle : (X m).IsCycle := isCycle_finRotate (n := m + 1)
lemma X_supp : (X m).support = univ := support_finRotate (n := m + 1)

lemma X0 : X m 0 = 1 := finRotate_apply_zero

lemma XX0 : X m (X m 0) ≠ 0 := by
  rw [X0, X, finRotate_apply]
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one, Fin.val_zero] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

lemma X'_eq : X' m = swap 0 (X m 0) * X m := by
  rw [X', mul_swap_eq_swap_mul, finRotate_last, swap_comm]

lemma X'_cycle : (X' m).IsCycle := by
  rw [X'_eq]
  exact (X_cycle m).swap_mul (by rw [X0]; exact (by simp [Fin.ext_iff])) (XX0 m)

lemma X'_supp : (X' m).support = univ.erase 0 := by
  rw [X'_eq, Perm.support_swap_mul_eq _ _ (XX0 m), X_supp, sdiff_singleton_eq_erase]

lemma card_B : (univ.erase (0 : Fin (m + 3))).card = m + 2 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega

lemma S_X {a : ℕ} (h2 : 2 ≤ a) (ha : a ≤ m + 2) :
    S (X m) (univ.erase 0) a = -(-1) ^ a * ((m + 3 - a : ℕ) : ℤ) := by
  rw [S_cycle (X_cycle m) (by rw [X_supp]; exact subset_univ _) h2, if_neg, zero_add,
    card_F_avoid (X_cycle m) (X_supp m) 0 (by rw [Fintype.card_fin]; omega), Fintype.card_fin]
  rw [X_supp]; rintro ⟨h, -⟩
  exact absurd (h (mem_univ 0)) (by simp)

lemma S_X' {a : ℕ} (h2 : 2 ≤ a) (ha : a < m + 2) :
    S (X' m) (univ.erase 0) a = -(-1) ^ a * ((m + 2 : ℕ) : ℤ) := by
  rw [← X'_supp, S_cycle (X'_cycle m) (subset_refl _) h2, if_neg, zero_add,
    card_F_full (X'_cycle m) (by rw [X'_supp, card_B]; exact ha), X'_supp, card_B]
  rw [X'_supp, card_B]; rintro ⟨-, h⟩; omega

lemma S_X'_top : S (X' m) (univ.erase 0) (m + 2) = -(-1) ^ (m + 2) := by
  rw [← X'_supp, S_cycle (X'_cycle m) (subset_refl _) (by omega), if_pos ⟨subset_refl _, by
    rw [X'_supp, card_B]⟩, (X'_cycle m).sign, X'_supp, card_B]
  have : ((X' m).support.filter fun e => Per (X' m) e (m + 2) ∧ run (X' m) e (m + 2) ⊆
      univ.erase 0) = ∅ := by
    apply filter_false_of_mem
    intro e _ h
    exact not_per_of_cycle (X'_cycle m) (by rw [X'_supp, card_B]) (by rw [X'_supp, card_B]; omega) h.1
  rw [X'_supp] at this
  rw [this]; simp

/-- The alternating sum `E`. -/
def E (n : ℕ) : ℤ := ∑ a ∈ Ico 2 n, (-1) ^ a * ((a - 1).factorial : ℤ) * ((n + 1 - a).factorial : ℤ)

theorem diff_full :
    ∑ σ ∈ univ.filter (fun σ => Full σ (0 : Fin (m + 3))), (cyc (σ * X' m) : ℤ) -
      ∑ σ ∈ univ.filter (fun σ => Full σ (0 : Fin (m + 3))), (cyc (σ * X m) : ℤ) = - E (m + 2) := by
  have hmv : ∀ x : Fin (m + 3), x ≠ 0 → (X m)⁻¹ x ≠ x := fun x _ => by
    rw [← Perm.mem_support, Perm.support_inv, X_supp]; exact mem_univ x
  have hmv' : ∀ x : Fin (m + 3), x ≠ 0 → (X' m)⁻¹ x ≠ x := fun x hx => by
    rw [← Perm.mem_support, Perm.support_inv, X'_supp]; exact mem_erase.2 ⟨hx, mem_univ x⟩
  rw [full_sum, full_sum, sum_powerset_split _ _ (by rw [card_B]; omega),
    sum_powerset_split _ _ (by rw [card_B]; omega), T_empty, T_empty,
    T_single_sum_eq 0 hmv' hmv, card_B]
  have hlay : ∀ Z : Perm (Fin (m + 3)), ∑ a ∈ Ico 2 (m + 2 + 1),
      ∑ A ∈ powersetCard a (univ.erase 0), T A Z =
      ∑ a ∈ Ico 2 (m + 2 + 1), ((a - 2).factorial : ℤ) * ((m + 3 - a).factorial : ℤ) *
        S Z (univ.erase 0) a := fun Z => by
    apply sum_congr rfl; intro a ha
    rw [T_layer _ _ (mem_Ico.1 ha).1, Fintype.card_fin]
  rw [hlay, hlay]
  have hsplit : ∀ Z : Perm (Fin (m + 3)), ∑ a ∈ Ico 2 (m + 2 + 1),
      ((a - 2).factorial : ℤ) * ((m + 3 - a).factorial : ℤ) * S Z (univ.erase 0) a =
      ∑ a ∈ Ico 2 (m + 2), ((a - 2).factorial : ℤ) * ((m + 3 - a).factorial : ℤ) *
        S Z (univ.erase 0) a +
      ((m).factorial : ℤ) * ((1 : ℕ).factorial : ℤ) * S Z (univ.erase 0) (m + 2) := fun Z => by
    rw [sum_Ico_succ_top (by omega)]
    congr 2 <;> simp
  rw [hsplit, hsplit, S_X'_top, S_X m (by omega) le_rfl]
  unfold E
  rw [← sum_neg_distrib]
  have hbody : ∀ a ∈ Ico 2 (m + 2),
      ((a - 2).factorial : ℤ) * ((m + 3 - a).factorial : ℤ) * S (X' m) (univ.erase 0) a -
      ((a - 2).factorial : ℤ) * ((m + 3 - a).factorial : ℤ) * S (X m) (univ.erase 0) a =
      -((-1) ^ a * ((a - 1).factorial : ℤ) * ((m + 2 + 1 - a).factorial : ℤ)) := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_Ico.1 ha
    rw [S_X' m h1 h2, S_X m h1 h2.le]
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [show 2 + b - 2 = b by omega, show 2 + b - 1 = b + 1 by omega,
      show m + 2 + 1 - (2 + b) = m + 3 - (2 + b) by omega, Nat.factorial_succ]
    rw [Nat.cast_sub (by omega : 2 + b ≤ m + 3)]
    push_cast; ring
  rw [← sum_congr rfl hbody, sum_sub_distrib]
  simp only [Nat.factorial_one, Nat.cast_one, Nat.cast_ofNat]
  rw [show m + 3 - (m + 2) = 1 by omega]
  push_cast; ring

end fin

end Cnt
