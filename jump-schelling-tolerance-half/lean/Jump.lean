import Mathlib

/-!
# A two-type jump Schelling game with tolerance `τ` and no stable placement, for every `τ > 1/2`

Model (Chauhan, Lenzner, Molitor, "Schelling segregation with strategic agents", SAGT 2018,
arXiv 1806.08713, window size 1, no favourite nodes): agents of two types sit on distinct
vertices of a graph. An agent with `s` neighbours of its own type among its `d` occupied
neighbours has utility `min τ (s/d)` (and `0` if `d = 0`); this is the paper's cost
`max(0, τ - s/d)` with the sign flipped. An agent may jump to an empty vertex; the jump is
improving if its utility there (its old vertex now empty) is strictly larger. A placement is
stable if there is no improving jump.

Graph: 9 vertices; `{0,1,2}` and `{6,7,8}` form a complete bipartite graph `K_{3,3}`, plus the
pendant edges `3-6`, `4-7`, `5-8`. Agents: 4 of each type, one empty vertex.
-/

namespace JumpSch

abbrev V := Fin 9

def edges : List (ℕ × ℕ) :=
  [(0,6),(0,7),(0,8),(1,6),(1,7),(1,8),(2,6),(2,7),(2,8),(3,6),(4,7),(5,8)]

def adj (a b : V) : Bool := edges.contains (a.val, b.val) || edges.contains (b.val, a.val)

theorem adj_symm (a b : V) : adj a b = adj b a := by
  unfold adj; cases edges.contains (a.val, b.val) <;> cases edges.contains (b.val, a.val) <;> rfl

theorem adj_irrefl : ∀ a : V, adj a a = false := by decide

/-- The graph is connected: every vertex reaches vertex 6 within three steps. -/
theorem connected : ∀ v : V, v = 6 ∨ adj v 6 = true ∨ ∃ w, adj v w = true ∧
    (adj w 6 = true ∨ ∃ x, adj w x = true ∧ adj x 6 = true) := by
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

noncomputable def frac (a b : ℕ) : ℝ := if b = 0 then 0 else (a : ℝ) / b

/-- utility of the agent on `v` -/
noncomputable def util (τ : ℝ) (p : Place) (v : V) : ℝ := min τ (frac (same p v v (p v)) (occ p v v))

/-- utility of the agent on `v` after jumping to `u` (its old vertex `v` is then empty) -/
noncomputable def utilAfter (τ : ℝ) (p : Place) (v u : V) : ℝ :=
  min τ (frac (same p u v (p v)) (occ p u v))

def Stable (τ : ℝ) (p : Place) : Prop :=
  ∀ v u : V, p v ≠ 0 → p u = 0 → ¬ util τ p v < utilAfter τ p v u

/-- `a/b < c/d` (with `x/0 = 0`), decided on naturals -/
def better (a b c d : ℕ) : Bool := if b = 0 then decide (0 < c ∧ 0 < d) else decide (0 < d ∧ a * d < c * b)

/-- certificate: an agent whose fraction is at most `1/2` and which can raise it by a jump -/
def Cert (p : Place) : Prop :=
  count p 1 = 4 → count p 2 = 4 → ∃ v u : V, p v ≠ 0 ∧ p u = 0 ∧
    2 * same p v v (p v) ≤ occ p v v ∧
    better (same p v v (p v)) (occ p v v) (same p u v (p v)) (occ p u v) = true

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

theorem check : (allL 9).all (fun l => decide (Cert (colL l))) = true := by
  decide +kernel

theorem table (p : Place) : Cert p := by
  have h := List.all_eq_true.mp check (List.ofFn p) (mem_allL 9 _ (by simp))
  rw [colL_ofFn] at h
  exact of_decide_eq_true h

lemma frac_nonneg (a b : ℕ) : 0 ≤ frac a b := by
  unfold frac; split <;> positivity

lemma frac_le_half {a b : ℕ} (h : 2 * a ≤ b) : frac a b ≤ 1 / 2 := by
  unfold frac; split
  · norm_num
  · rename_i hb
    rw [div_le_iff₀ (by positivity)]
    have : (2 * a : ℝ) ≤ b := by exact_mod_cast h
    linarith

lemma frac_lt {a b c d : ℕ} (h : better a b c d = true) : frac a b < frac c d := by
  unfold better at h; unfold frac
  by_cases hb : b = 0
  · simp only [hb, if_true, decide_eq_true_eq] at h
    have hd : d ≠ 0 := by omega
    simp only [hb, hd, if_true, if_false]
    exact div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  · simp only [hb, if_false, decide_eq_true_eq] at h
    have hd : d ≠ 0 := by omega
    simp only [hb, hd, if_false]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h.2

/-- **Main theorem.** For every `τ > 1/2`, on this connected 9-vertex graph with 4 agents of each
type and one empty vertex, no placement is stable. -/
theorem no_stable (τ : ℝ) (hτ : 1 / 2 < τ) (p : Place) (h1 : count p 1 = 4)
    (h2 : count p 2 = 4) : ¬ Stable τ p := by
  intro hs
  obtain ⟨v, u, hv, hu, hhalf, hb⟩ := table p h1 h2
  apply hs v u hv hu
  unfold util utilAfter
  have e1 := frac_le_half hhalf
  have e2 := frac_lt hb
  rw [min_eq_right (by linarith)]
  exact lt_min (by linarith) e2

/-- placements with 4 agents of each type exist -/
theorem exists_place : ∃ p : Place, count p 1 = 4 ∧ count p 2 = 4 :=
  ⟨colL [1,1,1,1,2,2,2,2,0], by decide⟩

end JumpSch

#print axioms JumpSch.no_stable
#print axioms JumpSch.connected
#print axioms JumpSch.exists_place
