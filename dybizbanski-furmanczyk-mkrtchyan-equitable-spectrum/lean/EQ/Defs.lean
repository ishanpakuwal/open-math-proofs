import Mathlib

/-!
# The block graphs `B_l(n,k)` of Dybizbański–Furmańczyk–Mkrtchyan (arXiv:2002.10151, Sec. 3.1)

`B_1(n,k)` is a clique of size `n`; `B_l(n,k)` is obtained from `B_{l-1}(n,k)` by adding to each
simplicial vertex `k-1` pendant cliques of size `n`.

Concrete model. A vertex of level `h` (levels `0, …, l-1`) is a root index `r : Fin n` together with
a word `w : Fin h → Fin (k-1) × Fin (n-1)`: the letter `(a, b)` at position `i` says "in the
`a`-th pendant clique hung at the level-`i` ancestor, take the `b`-th new vertex".
The blocks are: the root clique (all level-0 vertices) and, for each vertex `v` of level `h`
with `h + 1 < l` and each `a : Fin (k-1)`, the clique `{v} ∪ {v·(a,b) : b : Fin (n-1)}`.
Two vertices are adjacent iff they are distinct and lie in a common block.
-/

namespace EQ

/-- Vertices of level `h`. -/
abbrev Lev (n k h : ℕ) := Fin n × (Fin h → Fin (k - 1) × Fin (n - 1))

/-- Vertices of `B_l(n,k)`: levels `0, …, l-1`. -/
abbrev V (n k l : ℕ) := Σ h : Fin l, Lev n k h

/-- For a vertex of level `h+1`: its parent (level `h`) and the clique index `a` of the
pendant clique it was added in. `none` for level-0 vertices. -/
def up {n k l : ℕ} : V n k l → Option (V n k l × Fin (k - 1))
  | ⟨⟨0, _⟩, _⟩ => none
  | ⟨⟨h + 1, hh⟩, r, w⟩ =>
      some (⟨⟨h, by omega⟩, r, fun i => w (Fin.castSucc i)⟩, (w (Fin.last h)).1)

/-- `u` and `v` lie in a common block of `B_l(n,k)`. -/
def SameBlock {n k l : ℕ} (u v : V n k l) : Prop :=
  (u.1.val = 0 ∧ v.1.val = 0) ∨                -- both in the root clique
  (up u ≠ none ∧ up u = up v) ∨                -- siblings in the same pendant clique
  (∃ a, up u = some (v, a)) ∨                  -- `v` is the attachment vertex of `u`'s clique
  (∃ a, up v = some (u, a))                    -- `u` is the attachment vertex of `v`'s clique

/-- The block graph `B_l(n,k)`. -/
def B (n k l : ℕ) : SimpleGraph (V n k l) where
  Adj u v := u ≠ v ∧ SameBlock u v
  symm := ⟨fun u v h => ⟨h.1.symm, by
    rcases h.2 with h | h | h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inl ⟨h.2 ▸ h.1, h.2.symm⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- A `t`-colouring is equitable if any two colour classes differ in size by at most one. -/
def Equitable {α : Type*} [Fintype α] {t : ℕ} (c : α → Fin t) : Prop :=
  ∀ i j : Fin t, (Finset.univ.filter (fun x => c x = i)).card ≤
    (Finset.univ.filter (fun x => c x = j)).card + 1

/-- Headline (Question 3.6 of Dybizbański–Furmańczyk–Mkrtchyan, answered yes):
for all `n, k ≥ 2`, `l ≥ 1` and every `t ≥ n = ω(B_l(n,k))`, the graph `B_l(n,k)` has an
equitable proper `t`-colouring. -/
def Question36 : Prop :=
  ∀ n k l t : ℕ, 2 ≤ n → 2 ≤ k → 1 ≤ l → n ≤ t →
    ∃ C : (B n k l).Coloring (Fin t), Equitable C

-- sanity: vertex count of B_l(n,k) is Σ_{h<l} n((k-1)(n-1))^h
example : Fintype.card (V 3 3 3) = 3 + 3*4 + 3*16 := by decide

end EQ
