import Mathlib

/-!
# A cocomparability graph on 10 vertices whose LexBFS⁺ sweeps cycle with period 4

Dusart and Habib conjectured (Conjecture 1.2 in Charbit, Habib, Mouatadid, Naserasr,
"A new graph parameter to measure linearity", arXiv 1702.02133 v5, J. Graph Theory 2023):
"Given a cocomparability graph G, an arbitrary ordering σ0 of V(G), and a sequence {σi} of
LexBFS⁺ orderings of G where σi is used to break ties for σi+1, for i sufficiently large,
we have σi = σi+2."

Below, `E` is a graph on 10 vertices with a cocomparability ordering (the paper's
definition: for a ≺ b ≺ c, ac ∈ E implies ab ∈ E or bc ∈ E), and starting from `c1` the
LexBFS⁺ sweeps cycle with least period 4, so σi ≠ σi+2 for every i.
-/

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


/-- The graph (graph6 `I?otTalMw`). -/
def E : List (ℕ × ℕ) :=
  [(0,4),(0,6),(0,7),(0,8),(1,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,5),(3,7),(3,9),(4,6),(4,8),
   (4,9),(5,8),(6,9),(7,8),(7,9),(8,9)]

def c1 : List ℕ := [1, 4, 0, 6, 8, 9, 7, 2, 5, 3]
def c2 : List ℕ := [3, 5, 7, 9, 2, 8, 0, 6, 4, 1]
def c3 : List ℕ := [1, 4, 6, 0, 9, 8, 2, 7, 3, 5]
def c4 : List ℕ := [5, 3, 2, 8, 7, 9, 6, 0, 4, 1]

theorem four_cycle : lexPlus E 10 c1 = c2 ∧ lexPlus E 10 c2 = c3 ∧ lexPlus E 10 c3 = c4 ∧
    lexPlus E 10 c4 = c1 := by decide +kernel

/-- Umbrella-free (cocomparability) ordering, as in the paper: for positions i < j < k,
if the vertices at i and k are adjacent then the vertex at j is adjacent to one of them. -/
def Cocomp (σ : List ℕ) : Prop :=
  ∀ i j k : Fin σ.length, i < j → j < k → adj E σ[i] σ[k] = true →
    adj E σ[i] σ[j] = true ∨ adj E σ[j] σ[k] = true

instance (σ : List ℕ) : Decidable (Cocomp σ) := by unfold Cocomp; infer_instance

theorem cocomp_c1 : Cocomp c1 ∧ c1.Perm (List.range 10) := by decide +kernel

/-- The sequence never satisfies σᵢ = σᵢ₊₂. -/
theorem never_period_two : ∀ i, (lexPlus E 10)^[i + 2] c1 ≠ (lexPlus E 10)^[i] c1 := by
  obtain ⟨a, b, c, d⟩ := four_cycle
  have h4 : ∀ m, (lexPlus E 10)^[m + 4] c1 = (lexPlus E 10)^[m] c1 := by
    intro m
    rw [Function.iterate_add_apply]
    simp [a, b, c, d]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => simp [a, b]; decide
    | 1 => simp [a, b, c]; decide
    | 2 => simp [a, b, c, d]; decide
    | 3 => simp [a, b, c, d]; decide
    | m + 4 =>
      rw [show m + 4 + 2 = (m + 2) + 4 by ring, h4, h4]
      exact ih m (by omega)

/-- Headline: a cocomparability graph (with a cocomparability ordering that is a permutation of
its 10 vertices) and a starting ordering for which σᵢ₊₂ ≠ σᵢ for all i. -/
theorem dusart_habib_fails :
    (Cocomp c1 ∧ c1.Perm (List.range 10)) ∧
    ∀ i, (lexPlus E 10)^[i + 2] c1 ≠ (lexPlus E 10)^[i] c1 :=
  ⟨cocomp_c1, never_period_two⟩

end CocompLex

#print axioms CocompLex.dusart_habib_fails
