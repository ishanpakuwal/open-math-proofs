import Mathlib

/-!
# The {r,s}-leaper graph on the (r+s) × 2s board (Knuth, "Leaper graphs", 1994)

Cells are `(x, y)` with `x < r + s` (Knuth's rank direction of length `m = r + s`) and `y < 2s`.
Two cells are adjacent when they are one `{r,s}`-leaper move apart:
`(|dx|, |dy|) = (r, s)` or `(s, r)`.
-/

namespace KD

variable (r s : ℕ)

/-- The board. -/
abbrev V := Fin (r + s) × Fin (2 * s)

/-- Leaper move relation, exactly as in Knuth's paper. -/
def LAdj (u v : V r s) : Prop :=
  (((v.1 : ℤ) - u.1).natAbs = r ∧ ((v.2 : ℤ) - u.2).natAbs = s) ∨
  (((v.1 : ℤ) - u.1).natAbs = s ∧ ((v.2 : ℤ) - u.2).natAbs = r)

/-- The `{r,s}`-leaper graph on the `(r+s) × 2s` board. -/
def G (hr : 1 ≤ r) : SimpleGraph (V r s) where
  Adj u v := LAdj r s u v
  symm := ⟨by
    intro u v h
    unfold LAdj at *
    have e1 : ((u.1 : ℤ) - v.1).natAbs = ((v.1 : ℤ) - u.1).natAbs := by
      rw [← Int.natAbs_neg]; ring_nf
    have e2 : ((u.2 : ℤ) - v.2).natAbs = ((v.2 : ℤ) - u.2).natAbs := by
      rw [← Int.natAbs_neg]; ring_nf
    rw [e1, e2]; exact h⟩
  loopless := ⟨by
    intro u h
    unfold LAdj at h
    simp at h
    omega⟩

/-- `t`-data: `τ = (s - r) mod 2r`, `T = |t|` where `t ≡ s - r (mod 2r)`, `-r < t ≤ r`. -/
def tau : ℕ := (s - r) % (2 * r)
def T : ℕ := if tau r s ≤ r then tau r s else 2 * r - tau r s

/-- Row of the second cell of the far pair: `(s + r - 1) mod 2r`. -/
def yQ : ℕ := (s + r - 1) % (2 * r)

end KD
