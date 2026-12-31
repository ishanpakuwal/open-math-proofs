/-
  A split graph whose LexBFS⁺ sweeps end in a cycle of length 3.

  AI-assisted proof (Claude).

  The graph `G Esplit 12` has vertices 0,…,11: 0,…,5 form a clique and 6,…,11 are pairwise
  non-adjacent, so it is a split graph; it is connected. From the ordering `σsplit`, the
  sequence σ_{i+1} = LexBFS⁺(σ_i) satisfies σ_{j+5} = σ_{j+2} for every j, and σ_2, σ_3, σ_4 are
  pairwise distinct, so the eventual cycle has length exactly 3 and LexCycle ≥ 3.
  `lexPlus` is LexBFS⁺ written as an executable algorithm (same code as in our LexCycle files);
  everything is checked by `decide`, with no extra axioms.
-/
import Mathlib

namespace CocompLex

/-- Lexicographic "strictly greater" on labels. -/
def lexGt : List ℕ → List ℕ → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: as, b :: bs => if a = b then lexGt as bs else decide (b < a)

section Alg
variable (E : List (ℕ × ℕ))

def adj (u v : ℕ) : Bool := E.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

/-- Pick, among `rem`, a vertex of largest label, ties broken by latest position in `σ`. -/
def pick (σ : List ℕ) (lab : ℕ → List ℕ) : List ℕ → Option ℕ
  | [] => none
  | v :: vs =>
    match pick σ lab vs with
    | none => some v
    | some u =>
      if lexGt (lab v) (lab u) then some v
      else if lexGt (lab u) (lab v) then some u
      else if σ.idxOf u < σ.idxOf v then some v else some u

def relabel (v : ℕ) (rem : List ℕ) (lab : ℕ → List ℕ) (k : ℕ) : ℕ → List ℕ :=
  fun u => if adj E v u && rem.contains u && u != v then lab u ++ [k] else lab u

/-- LexBFS⁺ run with `fuel` steps. -/
def run (σ : List ℕ) : ℕ → List ℕ → (ℕ → List ℕ) → List ℕ → List ℕ
  | 0, _, _, acc => acc.reverse
  | k + 1, rem, lab, acc =>
    match pick σ lab rem with
    | none => acc.reverse
    | some v => run σ k (rem.erase v) (relabel E v rem lab (k + 1)) (v :: acc)

def lexPlus (n : ℕ) (σ : List ℕ) : List ℕ := run E σ n (List.range n) (fun _ => []) []

end Alg


def G (E : List (ℕ × ℕ)) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => adj E u.val v.val = true)

lemma adjS (E : List (ℕ × ℕ)) (u v : ℕ) : adj E u v = adj E v u := by
  unfold adj; congr 1; funext e; exact Bool.or_comm _ _

lemma G_adj (E : List (ℕ × ℕ)) (n : ℕ) (u v : Fin n) :
    (G E n).Adj u v ↔ u ≠ v ∧ adj E u.val v.val = true := by
  unfold G; rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, by rw [adjS]; exact h⟩
  · rintro ⟨hne, h⟩; exact ⟨hne, Or.inl h⟩

def Esplit : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 9), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
   (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (2, 7), (2, 9), (2, 10), (3, 4), (3, 5), (3, 8), (3, 10),
   (3, 11), (4, 5), (4, 6), (4, 8), (5, 10), (5, 11)]

def σsplit : List ℕ := [3, 2, 10, 11, 7, 5, 0, 8, 1, 9, 4, 6]

theorem split_clique : ∀ u < 6, ∀ v < 6, u ≠ v → adj Esplit u v = true := by decide

theorem split_indep : ∀ u < 12, ∀ v < 12, 6 ≤ u → 6 ≤ v → adj Esplit u v = false := by decide

theorem split_iterates :
    (lexPlus Esplit 12)^[2] σsplit = [7, 2, 0, 9, 1, 5, 3, 4, 10, 8, 6, 11] ∧
    (lexPlus Esplit 12)^[3] σsplit = [11, 3, 5, 10, 2, 4, 1, 0, 8, 9, 7, 6] ∧
    (lexPlus Esplit 12)^[4] σsplit = [6, 1, 4, 8, 3, 0, 2, 5, 9, 10, 11, 7] ∧
    (lexPlus Esplit 12)^[5] σsplit = [7, 2, 0, 9, 1, 5, 3, 4, 10, 8, 6, 11] := by
  decide

/-- From the second sweep on, the sweeps repeat with period exactly 3. -/
theorem split_period3 (j : ℕ) :
    (lexPlus Esplit 12)^[j + 5] σsplit = (lexPlus Esplit 12)^[j + 2] σsplit := by
  rw [Function.iterate_add_apply _ j 5, Function.iterate_add_apply _ j 2, split_iterates.2.2.2,
    split_iterates.1]

theorem split_distinct :
    (lexPlus Esplit 12)^[2] σsplit ≠ (lexPlus Esplit 12)^[3] σsplit ∧
    (lexPlus Esplit 12)^[3] σsplit ≠ (lexPlus Esplit 12)^[4] σsplit ∧
    (lexPlus Esplit 12)^[2] σsplit ≠ (lexPlus Esplit 12)^[4] σsplit := by
  rw [split_iterates.1, split_iterates.2.1, split_iterates.2.2.1]; decide

theorem split_connected : (G Esplit 12).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  have A : ∀ a b : Fin 12, a ≠ b ∧ adj Esplit a.val b.val = true → (G Esplit 12).Reachable a b :=
    fun a b h => ((G_adj _ _ _ _).mpr h).reachable
  fin_cases w
  · exact SimpleGraph.Reachable.refl _
  all_goals first
    | exact A 0 _ (by decide)
    | exact (A 0 1 (by decide)).trans (A 1 _ (by decide))
    | exact (A 0 3 (by decide)).trans (A 3 _ (by decide))

end CocompLex
