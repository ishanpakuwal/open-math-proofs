import Mathlib

/-!
Lemma A: a word with a splitting into blocks of non-constant prescribed monotonicity has at
least two such splittings.  A splitting of v (letters v 0, …, v (N-1)) into m blocks is a cut
sequence 0 = c 0 ≤ c 1 ≤ … ≤ c m = N; block t is the interval [c t, c (t+1)).
-/
namespace SL

def rel (s : Bool) (x y : ℤ) : Prop := if s then x < y else y < x

def Split (m N : ℕ) (τ : ℕ → Bool) (v : ℕ → ℤ) (c : ℕ → ℕ) : Prop :=
  c 0 = 0 ∧ c m = N ∧ (∀ t < m, c t ≤ c (t+1)) ∧
  ∀ t < m, ∀ i, c t ≤ i → i + 1 < c (t+1) → rel (τ t) (v i) (v (i+1))

theorem lemmaA (m N : ℕ) (τ : ℕ → Bool) (v : ℕ → ℤ) (c : ℕ → ℕ)
    (hN : 1 ≤ N) (hinj : ∀ i j, i < N → j < N → v i = v j → i = j)
    (hτ : ∃ s, s + 1 < m ∧ τ s ≠ τ (s+1)) (hS : Split m N τ v c) :
    ∃ c', Split m N τ v c' ∧ ∃ u, u ≤ m ∧ c' u ≠ c u := by
  obtain ⟨h0, hm, hmono, hblk⟩ := hS
  -- move the first letter of block t+1 into an empty block t
  have mvR : ∀ t, t + 1 < m → c t = c (t+1) → c (t+1) < c (t+1+1) →
      ∃ c', Split m N τ v c' ∧ ∃ u, u ≤ m ∧ c' u ≠ c u := by
    intro t ht he hne
    refine ⟨Function.update c (t+1) (c (t+1) + 1), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h0
    · rw [Function.update_of_ne (by omega)]; exact hm
    · intro u hu
      by_cases a : u = t+1
      · subst a; rw [Function.update_self, Function.update_of_ne (by omega)]; omega
      by_cases b : u + 1 = t + 1
      · have : t = u := by omega
        subst this; rw [Function.update_self, Function.update_of_ne (by omega)]; omega
      rw [Function.update_of_ne a, Function.update_of_ne b]; exact hmono u hu
    · intro u hu i h1 h2
      by_cases a : u = t+1
      · subst a; rw [Function.update_self] at h1; rw [Function.update_of_ne (by omega)] at h2
        exact hblk (t+1) hu i (by omega) h2
      by_cases b : u + 1 = t + 1
      · have : t = u := by omega
        subst this; rw [Function.update_self] at h2; rw [Function.update_of_ne (by omega)] at h1
        omega
      rw [Function.update_of_ne a] at h1; rw [Function.update_of_ne b] at h2
      exact hblk u hu i h1 h2
    · exact ⟨t+1, by omega, by rw [Function.update_self]; omega⟩
  -- move the last letter of block t into an empty block t+1
  have mvL : ∀ t, t + 1 < m → c (t+1) = c (t+1+1) → c t < c (t+1) →
      ∃ c', Split m N τ v c' ∧ ∃ u, u ≤ m ∧ c' u ≠ c u := by
    intro t ht he hne
    refine ⟨Function.update c (t+1) (c (t+1) - 1), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h0
    · rw [Function.update_of_ne (by omega)]; exact hm
    · intro u hu
      by_cases a : u = t+1
      · subst a; rw [Function.update_self, Function.update_of_ne (by omega)]; have := hmono (t+1) hu; omega
      by_cases b : u + 1 = t + 1
      · have : t = u := by omega
        subst this; rw [Function.update_self, Function.update_of_ne (by omega)]; omega
      rw [Function.update_of_ne a, Function.update_of_ne b]; exact hmono u hu
    · intro u hu i h1 h2
      by_cases a : u = t+1
      · subst a; rw [Function.update_self] at h1; rw [Function.update_of_ne (by omega)] at h2
        omega
      by_cases b : u + 1 = t + 1
      · have : t = u := by omega
        subst this; rw [Function.update_self] at h2; rw [Function.update_of_ne (by omega)] at h1
        exact hblk t (by omega) i h1 (by omega)
      rw [Function.update_of_ne a] at h1; rw [Function.update_of_ne b] at h2
      exact hblk u hu i h1 h2
    · exact ⟨t+1, by omega, by rw [Function.update_self]; omega⟩
  by_cases hE : ∃ t, t + 1 < m ∧ ((c t = c (t+1) ∧ c (t+1) < c (t+1+1)) ∨ (c (t+1) = c (t+1+1) ∧ c t < c (t+1)))
  · obtain ⟨t, ht, h | h⟩ := hE
    · exact mvR t ht h.1 h.2
    · exact mvL t ht h.1 h.2
  push Not at hE
  -- emptiness is the same for all blocks
  have same : ∀ t, t < m → (c t = c (t+1) ↔ c 0 = c 1) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [← ih (by omega)]
      have := hE t ht
      have m1 := hmono t (by omega); have m2 := hmono (t+1) ht
      constructor
      · intro h; have := this.2 h; omega
      · intro h; have := this.1 h; omega
  by_cases h00 : c 0 = c 1
  · -- all blocks empty: N = 0
    exfalso
    have : ∀ t, t ≤ m → c t = 0 := by
      intro t; induction t with
      | zero => intro _; exact h0
      | succ t ih => intro ht; have e := (same t (by omega)).2 h00; have := ih (by omega); omega
    have := this m le_rfl; omega
  -- all blocks non-empty: exchange at a sign change
  obtain ⟨s, hs, hne⟩ := hτ
  have ne1 : c s < c (s+1) := by
    have := hmono s (by omega); have := (same s (by omega)).not.2 h00; omega
  have ne2 : c (s+1) < c (s+1+1) := by
    have := hmono (s+1) hs; have := (same (s+1) hs).not.2 h00; omega
  have hcN : c (s+1+1) ≤ N := by
    have : ∀ u, s + 1 + 1 + u ≤ m → c (s+1+1) ≤ c (s+1+1+u) := by
      intro u; induction u with
      | zero => intro _; exact le_refl _
      | succ u ih => intro hu; exact (ih (by omega)).trans (hmono _ (by omega))
    have := this (m - (s+1+1)) (by omega); rwa [show s+1+1+(m-(s+1+1)) = m by omega, hm] at this
  set p := c (s+1) - 1 with hp
  have hab : v p ≠ v (p+1) := fun e => by have := hinj p (p+1) (by omega) (by omega) e; omega
  by_cases hr : rel (τ (s+1)) (v p) (v (p+1))
  · -- move the last letter of block s into block s+1
    refine ⟨Function.update c (s+1) (c (s+1) - 1), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h0
    · rw [Function.update_of_ne (by omega)]; exact hm
    · intro u hu
      by_cases a : u = s+1
      · subst a; rw [Function.update_self, Function.update_of_ne (by omega)]; omega
      by_cases b : u + 1 = s + 1
      · have : s = u := by omega
        subst this; rw [Function.update_self, Function.update_of_ne (by omega)]; omega
      rw [Function.update_of_ne a, Function.update_of_ne b]; exact hmono u hu
    · intro u hu i h1 h2
      by_cases a : u = s+1
      · subst a; rw [Function.update_self] at h1; rw [Function.update_of_ne (by omega)] at h2
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · rw [← e]; exact hr
        · exact hblk (s+1) hu i (by omega) h2
      by_cases b : u + 1 = s + 1
      · have : s = u := by omega
        subst this; rw [Function.update_self] at h2; rw [Function.update_of_ne (by omega)] at h1
        exact hblk s (by omega) i h1 (by omega)
      rw [Function.update_of_ne a] at h1; rw [Function.update_of_ne b] at h2
      exact hblk u hu i h1 h2
    · exact ⟨s+1, by omega, by rw [Function.update_self]; omega⟩
  · -- move the first letter of block s+1 into block s
    have hr' : rel (τ s) (v p) (v (p+1)) := by
      unfold rel at *
      cases h1 : τ s <;> cases h2 : τ (s+1) <;> simp_all <;> omega
    refine ⟨Function.update c (s+1) (c (s+1) + 1), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h0
    · rw [Function.update_of_ne (by omega)]; exact hm
    · intro u hu
      by_cases a : u = s+1
      · subst a; rw [Function.update_self, Function.update_of_ne (by omega)]; omega
      by_cases b : u + 1 = s + 1
      · have : s = u := by omega
        subst this; rw [Function.update_self, Function.update_of_ne (by omega)]; omega
      rw [Function.update_of_ne a, Function.update_of_ne b]; exact hmono u hu
    · intro u hu i h1 h2
      by_cases a : u = s+1
      · subst a; rw [Function.update_self] at h1; rw [Function.update_of_ne (by omega)] at h2
        exact hblk (s+1) hu i (by omega) h2
      by_cases b : u + 1 = s + 1
      · have : s = u := by omega
        subst this; rw [Function.update_self] at h2; rw [Function.update_of_ne (by omega)] at h1
        rcases Nat.lt_or_ge (i+1) (c (s+1)) with e | e
        · exact hblk s (by omega) i h1 e
        · have : i = p := by omega
          rw [this]; exact hr'
      rw [Function.update_of_ne a] at h1; rw [Function.update_of_ne b] at h2
      exact hblk u hu i h1 h2
    · exact ⟨s+1, by omega, by rw [Function.update_self]; omega⟩

end SL
