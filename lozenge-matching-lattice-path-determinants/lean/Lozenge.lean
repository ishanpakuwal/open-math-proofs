import Mathlib

/-!
# Cook–Nagel, arXiv:1305.1314, Question 12.1 and Theorem 5.9: a counterexample

Unit triangles of the triangular region `T_d` are labelled by their monomials
`x^a y^b z^c`, written as triples `(a, b, c)`: upward triangles have
`a + b + c = d - 1`, downward ones have `a + b + c = d - 2`.  An upward and a
downward triangle share an edge exactly when the labels differ by one in one
coordinate.

We take `d = 4` and the subregion `T` that keeps the five upward triangles
`(0,3,0), (1,0,2), (1,1,1), (1,2,0), (2,0,1)` and the five downward triangles
`(0,0,2), (0,2,0), (1,0,1), (1,1,0), (2,0,0)` (it removes the upward triangles
`(0,0,3), (0,1,2), (0,2,1), (2,1,0), (3,0,0)` and the downward triangle `(0,1,1)`).
-/

namespace CookNagel

abbrev Lab := ℕ × ℕ × ℕ

def d : ℕ := 4

/-- all upward triangles of `T_4` -/
def allUp : List Lab :=
  [(0,0,3),(0,1,2),(0,2,1),(0,3,0),(1,0,2),(1,1,1),(1,2,0),(2,0,1),(2,1,0),(3,0,0)]
/-- all downward triangles of `T_4` -/
def allDown : List Lab := [(0,0,2),(0,1,1),(0,2,0),(1,0,1),(1,1,0),(2,0,0)]

lemma allUp_spec (m : Lab) : m ∈ allUp ↔ m.1 + m.2.1 + m.2.2 = d - 1 := by
  obtain ⟨a, b, c⟩ := m
  simp only [allUp, d, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
  constructor
  · rintro (h|h|h|h|h|h|h|h|h|h) <;> omega
  · intro h
    have ha : a ≤ 3 := by omega
    have hb : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> omega

lemma allDown_spec (m : Lab) : m ∈ allDown ↔ m.1 + m.2.1 + m.2.2 = d - 2 := by
  obtain ⟨a, b, c⟩ := m
  simp only [allDown, d, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
  constructor
  · rintro (h|h|h|h|h|h) <;> omega
  · intro h
    have ha : a ≤ 2 := by omega
    have hb : b ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> omega

/-- the triangles kept in `T` -/
def Tup : List Lab := [(0,3,0),(1,0,2),(1,1,1),(1,2,0),(2,0,1)]
def Tdown : List Lab := [(0,0,2),(0,2,0),(1,0,1),(1,1,0),(2,0,0)]

lemma Tup_sub : ∀ m ∈ Tup, m ∈ allUp := by decide
lemma Tdown_sub : ∀ m ∈ Tdown, m ∈ allDown := by decide

/-- a downward triangle `v` and an upward triangle `u` share an edge -/
def adj (v u : Lab) : Bool :=
  u = (v.1 + 1, v.2.1, v.2.2) || u = (v.1, v.2.1 + 1, v.2.2) || u = (v.1, v.2.1, v.2.2 + 1)

/-- the bi-adjacency matrix `Z(T)` (rows: downward triangles, columns: upward ones) -/
def Z : Matrix (Fin 5) (Fin 5) ℤ :=
  fun i j => if adj (Tdown.getD i (0,0,0)) (Tup.getD j (0,0,0)) then 1 else 0

/-! ### The lattice `L(T)` and the lattice path matrix `N(T)`

There is a vertex of `L(T)` on the upper-left edge of every upward triangle
`(a,b,c)` of `T_d`; that edge is shared with the downward triangle
`(a,b,c-1)` when `c ≥ 1`.  The vertex sits at the point `(d-1-b, a)`.
`A` = vertices lying only on (upward) triangles of `T`,
`E` = vertices lying only on (downward) triangles of `T`. -/

def downNbr (m : Lab) : Option Lab := if m.2.2 = 0 then none else some (m.1, m.2.1, m.2.2 - 1)

def onDown (m : Lab) : Bool := match downNbr m with
  | none => false
  | some v => Tdown.contains v

def Alist : List Lab := allUp.filter (fun m => Tup.contains m && !onDown m)
def Elist : List Lab := allUp.filter (fun m => !Tup.contains m && onDown m)

lemma Alist_eq : Alist = [(0,3,0),(1,2,0)] := by decide
lemma Elist_eq : Elist = [(0,0,3),(0,2,1)] := by decide

def pt (m : Lab) : ℕ × ℕ := (d - 1 - m.2.1, m.1)

/-- number of lattice paths in `ℤ²` (steps right `(1,0)` and down `(0,-1)`) from `P` to `Q` -/
def paths (P Q : ℕ × ℕ) : ℕ :=
  if P.1 ≤ Q.1 ∧ Q.2 ≤ P.2 then Nat.choose (Q.1 - P.1 + (P.2 - Q.2)) (Q.1 - P.1) else 0

def N : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => paths (pt (Alist.getD i (0,0,0))) (pt (Elist.getD j (0,0,0)))

lemma N_eq : N = !![1, 1; 3, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem det_N : N.det = -2 := by
  rw [N_eq]; simp [Matrix.det_fin_two]

lemma Z_eq : Z = !![0,1,0,0,0; 1,0,0,1,0; 0,1,1,0,1; 0,0,1,1,0; 0,0,0,0,1] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem det_Z : Z.det = -1 := by
  rw [Z_eq]; simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem perm_Z : Z.permanent = 1 := by
  rw [Z_eq]; decide +kernel

/-- `T` has exactly one lozenge tiling: perfect matchings of `G(T)` are the
permutations `σ` with `Z i (σ i) = 1` for all `i`, and there is exactly one. -/
theorem one_tiling :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ∀ i, Z i (σ i) = 1)).card = 1 := by
  rw [Z_eq]; decide +kernel

/-- The two determinants differ: `|det Z(T)| = 1`, `|det N(T)| = 2`.  So the
answer to Question 12.1, read with the paper's `N(T)` (paths in `ℤ²`), is no. -/
theorem question_12_1_false : |Z.det| ≠ |N.det| := by
  rw [det_Z, det_N]; norm_num

/-- Theorem 5.9 of the paper (`Σ_τ lpsgn τ = det N(T)`) fails for `T`: whatever
sign `±1` is given to each tiling (perfect matching), the signed count of the
tilings has absolute value `1`, while `det N(T) = -2`. -/
theorem theorem_5_9_fails (sgn : Equiv.Perm (Fin 5) → ℤ) (hs : ∀ σ, sgn σ = 1 ∨ sgn σ = -1) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ∀ i, Z i (σ i) = 1), sgn σ ≠ N.det := by
  obtain ⟨σ, hσ⟩ := Finset.card_eq_one.mp one_tiling
  rw [hσ, Finset.sum_singleton, det_N]
  rcases hs σ with h | h <;> rw [h] <;> norm_num

end CookNagel
