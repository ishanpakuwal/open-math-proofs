import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting steps of `proof.md`, Step 3 (merging) and Case 4b

`A, B, C, E` stand for the neighbourhoods in `S''` of path-ends on different paths, `σ = #S`,
`D` is the set of connectors already used. Inequality (2) of the proof is `#A + #B ≥ σ + t`. -/

open Finset
namespace OreTrees
variable {α : Type*} [DecidableEq α] {S A B C D E : Finset α} {t : ℕ}

/-- Inequality (2) gives `|A ∩ B| ≥ t`. -/
lemma inter_ge (hA : A ⊆ S) (hB : B ⊆ S) (h : #S + t ≤ #A + #B) : t ≤ #(A ∩ B) := by
  have := card_union_add_card_inter A B
  have := card_le_card (union_subset hA hB)
  omega

lemma three_sum (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S) :
    #A + #B + #C ≤ 2 * #S + #(A ∩ B ∩ C) := by
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A ∩ B) C
  have h4 := card_le_card (union_subset hA hB)
  have h5 : #(A ∩ B ∪ C) ≤ #S := card_le_card (union_subset (inter_subset_left.trans hA) hC)
  omega

/-- **Merging** (Step 3): with at least four components and fewer than `t` used vertices,
some unused vertex is a common neighbour of three of the four ends. -/
theorem merge_four (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S) (hE : E ⊆ S)
    (hD : #D < t) (hAB : #S + t ≤ #A + #B) (hCE : #S + t ≤ #C + #E) :
    ∃ c ∈ S, c ∉ D ∧ ((c ∈ A ∧ c ∈ B ∧ c ∈ C) ∨ (c ∈ A ∧ c ∈ B ∧ c ∈ E) ∨
      (c ∈ A ∧ c ∈ C ∧ c ∈ E) ∨ (c ∈ B ∧ c ∈ C ∧ c ∈ E)) := by
  by_contra hno
  push Not at hno
  -- off `D`, `A ∩ B` and `C ∪ E` are disjoint, and so are `A ∪ B` and `C ∩ E`
  have k1 : (A ∩ B) ∩ (C ∪ E) ⊆ D := by
    intro c hc; simp only [mem_inter, mem_union] at hc
    by_contra hcD; have := hno c (hA hc.1.1) hcD; tauto
  have k2 : (A ∪ B) ∩ (C ∩ E) ⊆ D := by
    intro c hc; simp only [mem_inter, mem_union] at hc
    by_contra hcD; have := hno c (hC hc.2.1) hcD; tauto
  have a1 := card_union_add_card_inter A B
  have a2 := card_union_add_card_inter C E
  have b1 := card_union_add_card_inter (A ∩ B) (C ∪ E)
  have b2 := card_union_add_card_inter (A ∪ B) (C ∩ E)
  have c1 := card_le_card k1
  have c2 := card_le_card k2
  have d1 : #((A ∩ B) ∪ (C ∪ E)) ≤ #S :=
    card_le_card (union_subset (inter_subset_left.trans hA) (union_subset hC hE))
  have d2 : #((A ∪ B) ∪ (C ∩ E)) ≤ #S :=
    card_le_card (union_subset (union_subset hA hB) (inter_subset_left.trans hC))
  omega

/-- **Case 4b, "all sets are large".** If the three ends have no unused common neighbour and
`2|D| + 3 = t`, then `|A| ≥ (3t+3)/2`. -/
theorem case4b_large (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S) (hD : 2 * #D + 3 = t)
    (hno : A ∩ B ∩ C ⊆ D) (hAB : #S + t ≤ #A + #B) (hAC : #S + t ≤ #A + #C) :
    3 * t + 3 ≤ 2 * #A := by
  have := three_sum hA hB hC
  have := card_le_card hno
  omega

/-- **Case 4b, "σ is large"**: `σ ≥ 2t + 4`, given that `σ` is even. -/
theorem case4b_sigma (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S) (hD : 2 * #D + 3 = t)
    (hno : A ∩ B ∩ C ⊆ D) (hAB : #S + t ≤ #A + #B) (hAC : #S + t ≤ #A + #C)
    (hBC : #S + t ≤ #B + #C) (hS : Even #S) : 2 * t + 4 ≤ #S := by
  have := three_sum hA hB hC
  have := card_le_card hno
  obtain ⟨k, hk⟩ := hS
  omega

/-- **Case 4b, t = 3**: one of the pairwise intersections has at least 4 elements. -/
theorem case4b_three (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S) (hno : A ∩ B ∩ C = ∅)
    (hAB : #S + 3 ≤ #A + #B) (hAC : #S + 3 ≤ #A + #C) (hBC : #S + 3 ≤ #B + #C) (hS : Even #S) :
    4 ≤ #(A ∩ B) ∨ 4 ≤ #(A ∩ C) ∨ 4 ≤ #(B ∩ C) := by
  have h0 := case4b_sigma (D := ∅) (t := 3) hA hB hC (by simp) (by simp [hno]) hAB hAC hBC hS
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A ∪ B) C
  have h3 := card_le_card (union_subset (union_subset hA hB) hC)
  have h4 : #((A ∪ B) ∩ C) ≤ #(A ∩ C) + #(B ∩ C) := by
    rw [union_inter_distrib_right]; exact card_union_le _ _
  omega

/-- Two distinct elements outside a set of bounded size. -/
lemma two_outside {X F : Finset α} (h : #F + 2 ≤ #X) : ∃ p ∈ X, ∃ b ∈ X, p ∉ F ∧ b ∉ F ∧ p ≠ b := by
  have : 1 < #(X \ F) := by have := le_card_sdiff F X; omega
  obtain ⟨p, hp, b, hb, hne⟩ := one_lt_card.1 this
  simp only [mem_sdiff] at hp hb
  exact ⟨p, hp.1, b, hb.1, hp.2, hb.2, hne⟩

/-- **Case 4b, choice of connectors.** If `|B₂| ≥ |D| + 2` and `|B₁| ≥ |D| + 4`, there are distinct
unused `p₁, b₁ ∈ B₁` and `p₂, b₂ ∈ B₂`. (For `t = 3`: `D = ∅`, sizes 4 and 3; for `t ≥ 5` both
sizes are at least `t ≥ |D| + 4`.) -/
theorem case4b_choice {B₁ B₂ : Finset α} (h₁ : #D + 4 ≤ #B₁) (h₂ : #D + 2 ≤ #B₂) :
    ∃ p₁ ∈ B₁, ∃ b₁ ∈ B₁, ∃ p₂ ∈ B₂, ∃ b₂ ∈ B₂,
      p₁ ∉ D ∧ b₁ ∉ D ∧ p₂ ∉ D ∧ b₂ ∉ D ∧ [p₁, b₁, p₂, b₂].Nodup := by
  obtain ⟨p₂, hp₂, b₂, hb₂, hpD, hbD, hne⟩ := two_outside h₂
  have : #(insert p₂ (insert b₂ D)) + 2 ≤ #B₁ := by
    have := card_insert_le p₂ (insert b₂ D); have := card_insert_le b₂ D; omega
  obtain ⟨p₁, hp₁, b₁, hb₁, hpF, hbF, hne'⟩ := two_outside this
  simp only [mem_insert, not_or] at hpF hbF
  refine ⟨p₁, hp₁, b₁, hb₁, p₂, hp₂, b₂, hb₂, hpF.2.2, hbF.2.2, hpD, hbD, ?_⟩
  simp; tauto

/-- **Case 4b, size bookkeeping** for `t ≥ 5` (choice), for the leaves (before the last choice
fewer vertices are used or reserved than any `|A|`), and for the two corrections. -/
theorem case4b_arith {i σ a r : ℕ} (hi : 2 * i + 3 = t) (ha : 3 * t + 3 ≤ 2 * a)
    (hσ : 2 * t + 4 ≤ σ) (hr : r + t + 1 = σ) :
    (5 ≤ t → i + 4 ≤ t) ∧ 2 * (i + 4) + (t - 1) < 2 * a ∧
      2 * 2 + (t + 1) ≤ 2 * r ∧ 2 * 2 + (t + 3) ≤ 2 * (r - 1) := by
  omega

end OreTrees
