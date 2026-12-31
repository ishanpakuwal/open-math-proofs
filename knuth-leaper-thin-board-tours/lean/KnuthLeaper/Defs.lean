import Mathlib

/-!
# Knuth's leaper question: definitions

The {1,2k}-leaper graph on a (2k+1)-row, n-column board. Cells are `Fin n × Fin (2*k+1)`
(column x, row y). Two cells are adjacent when their column distance and row distance are
(1, 2k) or (2k, 1).
-/

namespace KL

/-- The {1,2k}-leaper graph on the board with `n` columns and `2k+1` rows. -/
def leaperGraph (k n : ℕ) : SimpleGraph (Fin n × Fin (2*k+1)) where
  Adj a b := (Nat.dist a.1 b.1 = 1 ∧ Nat.dist a.2 b.2 = 2*k) ∨
             (Nat.dist a.1 b.1 = 2*k ∧ Nat.dist a.2 b.2 = 1)
  symm := ⟨fun a b h => by
    rcases h with h | h
    · left; rw [Nat.dist_comm (b.1 : ℕ), Nat.dist_comm (b.2 : ℕ)]; exact h
    · right; rw [Nat.dist_comm (b.1 : ℕ), Nat.dist_comm (b.2 : ℕ)]; exact h⟩
  loopless := ⟨fun a h => by
    rcases h with h | h
    · simp [Nat.dist_self] at h
    · simp [Nat.dist_self] at h
      ⟩

/-- The board has a closed leaper tour (a Hamiltonian circuit of the leaper graph). -/
def HasTour (k n : ℕ) : Prop :=
  ∃ (v : Fin n × Fin (2*k+1)) (p : (leaperGraph k n).Walk v v), p.IsHamiltonianCycle

end KL
