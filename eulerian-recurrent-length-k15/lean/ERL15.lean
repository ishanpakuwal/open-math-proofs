import Mathlib

/-!
# An Eulerian circuit of `K_15` whose shortest subcycle has length 12

**AI-assisted proof (Claude)**

A closed walk `s 0, s 1, …, s 104, s 0` in `K_15` (positions in `ZMod 105`) that uses every edge
exactly once, and in which any two visits to the same vertex are at least 12 steps apart in both
directions.  Hence every subcycle has length at least 12 and the Eulerian recurrent length of `K_15`
is at least 12.
-/

namespace ERL15

/-- The circuit, as the vertex visited at each position. -/
def tbl : Fin 105 → Fin 15 := ![0, 1, 5, 3, 10, 6, 9, 14, 12, 11, 2, 4, 7, 13, 5, 0, 10, 8, 9, 3, 14, 1, 2, 6, 4, 11, 7, 5, 10, 13, 12, 3, 0, 8, 14, 6, 1, 11, 9, 5, 4, 10, 2, 3, 7, 0, 12, 8, 6, 11, 14, 13, 4, 1, 9, 10, 7, 2, 12, 5, 6, 0, 11, 3, 4, 8, 1, 13, 9, 7, 12, 10, 14, 0, 2, 5, 11, 8, 3, 13, 6, 7, 1, 12, 4, 0, 9, 2, 14, 5, 8, 13, 11, 10, 1, 3, 6, 12, 9, 4, 14, 7, 8, 2, 13]

def s (p : ZMod 105) : Fin 15 := tbl p

/-- Consecutive vertices are distinct, so each step is an edge of `K_15`. -/
theorem steps_are_edges : ∀ p : ZMod 105, s p ≠ s (p + 1) := by decide +kernel

/-- Every edge `{u, v}` of `K_15` is traversed exactly once. -/
theorem each_edge_once : ∀ u v : Fin 15, u ≠ v →
    (Finset.univ.filter fun p : ZMod 105 =>
      (s p = u ∧ s (p + 1) = v) ∨ (s p = v ∧ s (p + 1) = u)).card = 1 := by
  decide +kernel

/-- Two different visits to the same vertex are at least 12 steps apart (going forward from
either one), so every closed subwalk, in particular every subcycle, has length at least 12. -/
theorem gap_ge_12 : ∀ p q : ZMod 105, p ≠ q → s p = s q → 12 ≤ (q - p).val := by
  decide +kernel

end ERL15

#print axioms ERL15.each_edge_once
#print axioms ERL15.gap_ge_12
