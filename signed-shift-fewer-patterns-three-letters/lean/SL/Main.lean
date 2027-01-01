import SL.Star
import SL.LemB
import SL.LemC

/-!
Left half of Archer's Conjecture 3.11 (= Elizalde–Moore Conjecture 7.4) for k = 3, n ≥ 8:
|Allow_n(Σ_σ)| ≤ |Allow_n(Σ_3)| for every signature σ of length 3 other than +++ and ---.

What is proved here: the counting argument (`count_two`) and the inequality (★) (`SL.star`).
Lemma A, Lemma B (frozen form) and Lemma C are proved abstractly in LemA/LemB/LemC.
What is CITED (named hypotheses below): Elizalde–Moore Theorem 3.6 (allowed iff a valid
segmentation exists), Theorem 4.7 (the count I_n), Theorem 6.9 (the count of Allow_n(Σ_3)),
and the two links from Definition 3.1 to the abstract lemmas: every allowed pattern outside an
exceptional set of size ≤ n has ≥ 2 segmentations (Lemma B applied to σ-splittings), and the
invalid segmentations number at most Θ′ (the injection of Lemma C).
-/
namespace SL

open Finset

/-- Counting step: if every allowed pattern outside `X` has at least two segmentations, then
2·|Allow| ≤ (total number of segmentations) + |X|. -/
theorem count_two {α β : Type*} [DecidableEq α] (P : Finset α) (seg valid : α → Finset β)
    (hsub : ∀ π, valid π ⊆ seg π) (X : Finset α)
    (htwo : ∀ π ∈ P, (valid π).Nonempty → π ∉ X → 2 ≤ (seg π).card) :
    2 * (P.filter fun π => (valid π).Nonempty).card ≤ (∑ π ∈ P, (seg π).card) + X.card := by
  set A := P.filter fun π => (valid π).Nonempty
  have h1 : ∀ π ∈ A, 2 ≤ (seg π).card + (if π ∈ X then 1 else 0) := by
    intro π hπ
    rw [mem_filter] at hπ
    by_cases hx : π ∈ X
    · rw [if_pos hx]
      have := card_le_card (hsub π)
      have := hπ.2.card_pos
      omega
    · rw [if_neg hx]; simpa using htwo π hπ.1 hπ.2 hx
  calc 2 * A.card = ∑ π ∈ A, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ π ∈ A, ((seg π).card + (if π ∈ X then 1 else 0)) := sum_le_sum h1
    _ = ∑ π ∈ A, (seg π).card + ∑ π ∈ A, (if π ∈ X then 1 else 0) := sum_add_distrib
    _ ≤ ∑ π ∈ P, (seg π).card + X.card := by
        gcongr
        · exact filter_subset _ _
        · rw [sum_boole]; simp only [Nat.cast_id]
          exact card_le_card (fun x hx => (mem_filter.mp hx).2)

/-- The left half for k = 3 and n ≥ 8, from the cited results of Elizalde–Moore.
`I` is the paper's count I_n for σ (Theorem 4.7: at most a(n,3) + 7·3^{n-3} for k = 3),
`A3` the size of Allow_n(Σ_3) (Theorem 6.9), `T` the number of (pattern, segmentation) pairs,
`Inv` the invalid ones. -/
theorem left_half_k3 {α β : Type*} [DecidableEq α] (n : ℕ) (hn : 8 ≤ n)
    (P : Finset α) (seg valid : α → Finset β) (hsub : ∀ π, valid π ⊆ seg π) (X : Finset α)
    (I Inv A3 : ℤ)
    -- links from Definition 3.1 to Lemma B and Lemma C (hand proofs in the write-up)
    (hB : ∀ π ∈ P, (valid π).Nonempty → π ∉ X → 2 ≤ (seg π).card) (hX : X.card ≤ n)
    (hT : ((∑ π ∈ P, (seg π).card : ℕ) : ℤ) = I + Inv) (hC : Inv ≤ Th n)
    -- Elizalde–Moore Theorem 4.7 (largest case, σ = -+- / +-+ type bound) and Theorem 6.9
    (h47 : I ≤ a n 3 + 7 * 3^(n-3))
    (h69 : A3 = a n 3 + 3^(n-2) - ((n:ℤ) - 1) * a n 2) :
    -- Theorem 3.6: Allow_n(Σ_σ) = patterns with a valid segmentation
    ((P.filter fun π => (valid π).Nonempty).card : ℤ) ≤ A3 := by
  have h2 := count_two P seg valid hsub X hB
  have hs := star n hn
  have : (2 * ((P.filter fun π => (valid π).Nonempty).card : ℤ)) ≤
      ((∑ π ∈ P, (seg π).card : ℕ) : ℤ) + n := by
    have : ((X.card : ℕ) : ℤ) ≤ n := by exact_mod_cast hX
    have h2' : ((2 * (P.filter fun π => (valid π).Nonempty).card : ℕ) : ℤ) ≤
        ((∑ π ∈ P, (seg π).card + X.card : ℕ) : ℤ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_add] at h2'; push_cast [Nat.cast_ofNat] at h2' ⊢
    linarith
  rw [h69]; linarith

end SL
