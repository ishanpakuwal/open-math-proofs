import Cds.Arith

namespace Cds

def nx (P Q S k : ℕ) : ℕ := if k = P then Q - 1 else S - 1

/-- Position form of the splice of `x` (at position `P`, `x+1` at `Q`) and
`y` (at `R`, `y+1` at `S`) out of the cycles of `C`. -/
def PS (n P Q R S j : ℕ) : ℕ :=
  if j = Q then P else if j = S then R else
  if pm n j ≠ P ∧ pm n j ≠ R then pm n j else
  if nx P Q S (pm n j) ≠ P ∧ nx P Q S (pm n j) ≠ R then nx P Q S (pm n j)
  else nx P Q S (nx P Q S (pm n j))

set_option maxHeartbeats 16000000 in
lemma Jf_PS_aux {n P Q R S g1 g2 g3 g4 j : ℕ}
    (hP : 1 ≤ P ∧ P ≤ n) (hQ : 1 ≤ Q ∧ Q ≤ n) (hR : 1 ≤ R ∧ R ≤ n) (hS : 1 ≤ S ∧ S ≤ n)
    (hPQ : P ≠ Q) (hRS : R ≠ S) (hPR : P ≠ R) (hQS : Q ≠ S)
    (hx : (g1 = P ∧ g3 = Q - 1 ∧ P < Q) ∨ (g1 = Q - 1 ∧ g3 = P ∧ Q < P))
    (hy : (g2 = R ∧ g4 = S - 1 ∧ R < S) ∨ (g2 = S - 1 ∧ g4 = R ∧ S < R))
    (halt : min (2*P) (2*(Q-1)+1) < min (2*R) (2*(S-1)+1) ∧
      min (2*R) (2*(S-1)+1) < max (2*P) (2*(Q-1)+1) ∧
      max (2*P) (2*(Q-1)+1) < max (2*R) (2*(S-1)+1))
    (hj : j ≤ n) :
    Jf g1 g2 g3 g4 n j = PS n P Q R S j := by
  have key : (g4 + 1) % (n + 1) = if g4 = n then 0 else g4 + 1 := by
    split_ifs with hn
    · subst hn; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  unfold Jf; rw [key]
  rcases hx with ⟨h1, h3, hx⟩ | ⟨h1, h3, hx⟩ <;> rcases hy with ⟨h2, h4, hy⟩ | ⟨h2, h4, hy⟩ <;>
    subst h1 h2 h3 h4 <;>
    simp only [min_def, max_def] at halt <;>
    unfold PS nx pm <;> split_ifs at halt ⊢ <;> omega

end Cds
