import Mathlib

namespace EQ
open Finset

/-- Fibre of the sigma projection has the right size. -/
lemma card_sigma_fst {t : ℕ} (μ : Fin t → ℕ) (j : Fin t) :
    #(univ.filter (fun σ : (i : Fin t) × Fin (μ i) => σ.1 = j)) = μ j := by
  have : (univ.filter (fun σ : (i : Fin t) × Fin (μ i) => σ.1 = j)) =
      (univ : Finset (Fin (μ j))).map ⟨fun e => ⟨j, e⟩, fun a b h => by simpa using h⟩ := by
    ext ⟨i, e⟩; simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨e, rfl⟩
    · rintro ⟨e', h⟩; cases h; rfl
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- Round-robin split: a multiset of colours (multiplicities `μ ≤ k-1`, total `(n-1)(k-1)`)
is dealt into `k-1` groups of `n-1` pairwise distinct colours. -/
lemma split_round_robin {t k n : ℕ} (μ : Fin t → ℕ) (hsum : ∑ j, μ j = (n - 1) * (k - 1))
    (hle : ∀ j, μ j ≤ k - 1) :
    ∃ g : Fin (k - 1) × Fin (n - 1) → Fin t,
      (∀ a b b', g (a, b) = g (a, b') → b = b') ∧
      (∀ j, #(univ.filter (fun ab => g ab = j)) = μ j) := by
  classical
  let F := (finSigmaFinEquiv (n := μ)).symm
  let E : Fin (k - 1) × Fin (n - 1) ≃ Fin (∑ j, μ j) :=
    (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr hsum.symm))
  have hE : ∀ a b, ((E (a, b) : Fin _) : ℕ) = a + (k - 1) * b := by
    intro a b; simp [E]
  refine ⟨fun ab => (F (E ab)).1, ?_, ?_⟩
  · intro a b b' h
    simp only at h
    set σ := F (E (a, b)) with hσ
    set σ' := F (E (a, b')) with hσ'
    have h1 : E (a, b) = finSigmaFinEquiv σ := by simp [σ, F]
    have h2 : E (a, b') = finSigmaFinEquiv σ' := by simp [σ', F]
    have v1 := congrArg Fin.val h1
    have v2 := congrArg Fin.val h2
    rw [hE, finSigmaFinEquiv_apply] at v1 v2
    obtain ⟨i, e⟩ := σ
    obtain ⟨i', e'⟩ := σ'
    simp only at h
    subst h
    simp only at v1 v2
    have he := e.2; have he' := e'.2
    have hm := hle i
    have ha := a.2
    apply Fin.ext
    rcases lt_trichotomy (b : ℕ) b' with hb | hb | hb
    · have : (k - 1) * (b : ℕ) + (k - 1) ≤ (k - 1) * b' := by
        have := Nat.mul_le_mul_left (k - 1) (Nat.succ_le_of_lt hb); simpa [Nat.mul_succ] using this
      omega
    · exact hb
    · have : (k - 1) * (b' : ℕ) + (k - 1) ≤ (k - 1) * b := by
        have := Nat.mul_le_mul_left (k - 1) (Nat.succ_le_of_lt hb); simpa [Nat.mul_succ] using this
      omega
  · intro j
    rw [← card_sigma_fst μ j]
    apply Finset.card_equiv (E.trans F)
    intro ab; simp
end EQ
