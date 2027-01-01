import Mathlib

/-!
# A modified Schelling game with two types and no equilibrium

Model (Kanellopoulos, Kyropoulou, Voudouris, "Modified Schelling games", SAGT 2020 / TCS 2021,
arXiv 2005.12149): agents of several types sit on distinct vertices of a connected graph. The agent
on vertex `v` has utility `x/(1+d)`, where `d` is the number of occupied neighbours of `v` and `x`
the number of them holding an agent of its own type. An agent may jump to an empty vertex; the
jump is improving if its utility there (its old vertex now empty) is strictly larger. An
equilibrium is a placement with no improving jump.

Graph: 7 vertices; `{0,4,5,6}` is a clique `K_4`, plus the pendant edges `1-4`, `2-5`, `3-6`.
Agents: 3 of each of two types, one empty vertex.
-/

namespace ModSch

abbrev V := Fin 7

def edges : List (ℕ × ℕ) := [(0,4),(0,5),(0,6),(4,5),(4,6),(5,6),(1,4),(2,5),(3,6)]

def adj (a b : V) : Bool := edges.contains (a.val, b.val) || edges.contains (b.val, a.val)

theorem adj_symm (a b : V) : adj a b = adj b a := by
  unfold adj; cases edges.contains (a.val, b.val) <;> cases edges.contains (b.val, a.val) <;> rfl

theorem adj_irrefl : ∀ a : V, adj a a = false := by decide

/-- The graph is connected: every vertex reaches vertex 0 within two steps. -/
theorem connected : ∀ v : V, v = 0 ∨ adj v 0 = true ∨ ∃ w, adj v w = true ∧ adj w 0 = true := by
  decide

/-- A placement: `0` = empty vertex, `1` and `2` = the two agent types. -/
abbrev Place := V → Fin 3

def count (p : Place) (t : Fin 3) : ℕ := (Finset.univ.filter (fun v => p v = t)).card

/-- occupied neighbours of `x`, ignoring vertex `gone` -/
def occ (p : Place) (x gone : V) : ℕ :=
  (Finset.univ.filter (fun w => adj x w = true ∧ w ≠ gone ∧ p w ≠ 0)).card

/-- neighbours of `x` (ignoring `gone`) holding an agent of type `t` -/
def same (p : Place) (x gone : V) (t : Fin 3) : ℕ :=
  (Finset.univ.filter (fun w => adj x w = true ∧ w ≠ gone ∧ p w ≠ 0 ∧ p w = t)).card

/-- utility of the agent on `v`: own-type neighbours over (occupied neighbours + 1) -/
def util (p : Place) (v : V) : ℚ := (same p v v (p v) : ℚ) / (occ p v v + 1)

/-- utility of the agent on `v` after jumping to `u` (its old vertex `v` is then empty) -/
def utilAfter (p : Place) (v u : V) : ℚ := (same p u v (p v) : ℚ) / (occ p u v + 1)

def Equilibrium (p : Place) : Prop :=
  ∀ v u : V, p v ≠ 0 → p u = 0 → ¬ util p v < utilAfter p v u

/-- certificate: an improving jump, compared by cross-multiplication on naturals -/
def Cert (p : Place) : Prop :=
  count p 1 = 3 → count p 2 = 3 → ∃ v u : V, p v ≠ 0 ∧ p u = 0 ∧
    same p v v (p v) * (occ p u v + 1) < same p u v (p v) * (occ p v v + 1)

instance (p : Place) : Decidable (Cert p) := by unfold Cert; infer_instance

def allL : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => (allL n).flatMap (fun l => [0 :: l, 1 :: l, 2 :: l])

lemma mem_allL : ∀ (n : ℕ) (l : List (Fin 3)), l.length = n → l ∈ allL n
  | 0, l, h => by simp [List.length_eq_zero_iff.mp h, allL]
  | n + 1, [], h => by simp at h
  | n + 1, x :: l, h => by
      simp only [allL, List.mem_flatMap]
      refine ⟨l, mem_allL n l (by simpa using h), ?_⟩
      fin_cases x <;> simp

def colL (l : List (Fin 3)) : Place := fun v => l.getD v.val 0

lemma colL_ofFn (c : Place) : colL (List.ofFn c) = c := by
  funext v; fin_cases v <;> rfl

theorem check : (allL 7).all (fun l => decide (Cert (colL l))) = true := by
  decide +kernel

theorem table (p : Place) : Cert p := by
  have h := List.all_eq_true.mp check (List.ofFn p) (mem_allL 7 _ (by simp))
  rw [colL_ofFn] at h
  exact of_decide_eq_true h

/-- **Main theorem.** On this connected 7-vertex graph, with 3 agents of each of two types and
one empty vertex, no placement is an equilibrium. -/
theorem no_equilibrium (p : Place) (h1 : count p 1 = 3) (h2 : count p 2 = 3) :
    ¬ Equilibrium p := by
  intro hs
  obtain ⟨v, u, hv, hu, hb⟩ := table p h1 h2
  apply hs v u hv hu
  unfold util utilAfter
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hb

/-- placements with 3 agents of each type exist -/
theorem exists_place : ∃ p : Place, count p 1 = 3 ∧ count p 2 = 3 :=
  ⟨colL [1,1,1,2,2,2,0], by decide⟩

end ModSch

#print axioms ModSch.no_equilibrium
#print axioms ModSch.connected
#print axioms ModSch.exists_place
