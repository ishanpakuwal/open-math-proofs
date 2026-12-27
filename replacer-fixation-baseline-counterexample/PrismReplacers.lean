import Mathlib

/-! Pecho–Svoboda–Kopfová–Tkadlec–Chatterjee (arXiv 2608.06552), question on replacers in the Moran
process: on the triangular prism C₃ □ K₂ replacers fix with probability ABOVE the regular-graph
baseline (1 - 1/r)/(1 - r^(-6)) for small r. The exact fixation probability is computed for every
r > 0, and so is the exact range of r where this happens.

The process itself is defined at the end: the Markov chain `P` on the 64 states, its n-step
probabilities `Pn`, and the fixation probability `fixProb` = probability of absorption in the
all-invader state (limit of the probability of being there at time n). `isFixation_fixProb`
derives the first-step equations `IsFixation` from this definition, so `counterexample_process`,
`rho_formula_process` and `beats_baseline_iff_process` are about the process, with nothing
assumed. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Replacers

/-- Vertices 0,…,5 of the prism: triangles {0,1,2} and {3,4,5}, joined by the edges i — i+3. -/
def adj (u v : ℕ) : Bool := u != v && (u / 3 == v / 3 || u % 3 == v % 3)

/-- A state is the set of invaders, coded as a number s < 64 (bit v is 1 when v is an invader).
`moves s` lists, for each possible parent u: whether u is an invader, and the states reached when
its offspring replaces one of its neighbours of the opposite type. -/
def moves (s : ℕ) : List (Bool × List ℕ) :=
  (List.range 6).map fun u => (s.testBit u,
    ((List.range 6).filter fun v => adj u v && (s.testBit v != s.testBit u)).map fun v => s ^^^ 2^v)

/-- fitness: r for invaders, 1 for residents -/
noncomputable def fit (r : ℝ) (b : Bool) : ℝ := if b then r else 1

/-- `x s` is the probability that the invaders take over from state s: x = 0 when there are none,
x = 1 when all six vertices are invaders, and otherwise the first-step equation holds. A parent is
chosen with probability proportional to fitness; its offspring replaces a uniformly chosen neighbour
of the opposite type, and nothing happens if there is none. -/
def IsFixation (r : ℝ) (x : ℕ → ℝ) : Prop :=
  x 0 = 0 ∧ x 63 = 1 ∧ ∀ s, 0 < s → s < 63 →
    x s = ((moves s).map fun m => fit r m.1 / ((moves s).map fun m => fit r m.1).sum *
      (if m.2 = [] then x s else (m.2.map x).sum / m.2.length)).sum

/-- average over a uniformly random starting vertex -/
noncomputable def rho (x : ℕ → ℝ) : ℝ := (x 1 + x 2 + x 4 + x 8 + x 16 + x 32) / 6

/-- the regular-graph baseline for N = 6 -/
noncomputable def baseline (r : ℝ) : ℝ := (1 - 1/r) / (1 - (1/r)^6)

lemma mv1 : moves 1 = [(true, [3, 5, 9]), (false, [0]), (false, [0]), (false, [0]), (false, []), (false, [])] := by decide
lemma eq1 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 3 - x 1) / 3 + r * (x 5 - x 1) / 3 + r * (x 9 - x 1) / 3 + (x 0 - x 1) / 1 + (x 0 - x 1) / 1 + (x 0 - x 1) / 1 = 0 := by
  have e := h.2.2 1 (by norm_num) (by norm_num)
  rw [mv1] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv2 : moves 2 = [(false, [0]), (true, [3, 6, 18]), (false, [0]), (false, []), (false, [0]), (false, [])] := by decide
lemma eq2 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 0 - x 2) / 1 + r * (x 3 - x 2) / 3 + r * (x 6 - x 2) / 3 + r * (x 18 - x 2) / 3 + (x 0 - x 2) / 1 + (x 0 - x 2) / 1 = 0 := by
  have e := h.2.2 2 (by norm_num) (by norm_num)
  rw [mv2] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv3 : moves 3 = [(true, [7, 11]), (true, [7, 19]), (false, [2, 1]), (false, [2]), (false, [1]), (false, [])] := by decide
lemma eq3 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 7 - x 3) / 2 + r * (x 11 - x 3) / 2 + r * (x 7 - x 3) / 2 + r * (x 19 - x 3) / 2 + (x 2 - x 3) / 2 + (x 1 - x 3) / 2 + (x 2 - x 3) / 1 + (x 1 - x 3) / 1 = 0 := by
  have e := h.2.2 3 (by norm_num) (by norm_num)
  rw [mv3] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv4 : moves 4 = [(false, [0]), (false, [0]), (true, [5, 6, 36]), (false, []), (false, []), (false, [0])] := by decide
lemma eq4 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 0 - x 4) / 1 + (x 0 - x 4) / 1 + r * (x 5 - x 4) / 3 + r * (x 6 - x 4) / 3 + r * (x 36 - x 4) / 3 + (x 0 - x 4) / 1 = 0 := by
  have e := h.2.2 4 (by norm_num) (by norm_num)
  rw [mv4] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv5 : moves 5 = [(true, [7, 13]), (false, [4, 1]), (true, [7, 37]), (false, [4]), (false, []), (false, [1])] := by decide
lemma eq5 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 7 - x 5) / 2 + r * (x 13 - x 5) / 2 + (x 4 - x 5) / 2 + (x 1 - x 5) / 2 + r * (x 7 - x 5) / 2 + r * (x 37 - x 5) / 2 + (x 4 - x 5) / 1 + (x 1 - x 5) / 1 = 0 := by
  have e := h.2.2 5 (by norm_num) (by norm_num)
  rw [mv5] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv6 : moves 6 = [(false, [4, 2]), (true, [7, 22]), (true, [7, 38]), (false, []), (false, [4]), (false, [2])] := by decide
lemma eq6 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 4 - x 6) / 2 + (x 2 - x 6) / 2 + r * (x 7 - x 6) / 2 + r * (x 22 - x 6) / 2 + r * (x 7 - x 6) / 2 + r * (x 38 - x 6) / 2 + (x 4 - x 6) / 1 + (x 2 - x 6) / 1 = 0 := by
  have e := h.2.2 6 (by norm_num) (by norm_num)
  rw [mv6] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv7 : moves 7 = [(true, [15]), (true, [23]), (true, [39]), (false, [6]), (false, [5]), (false, [3])] := by decide
lemma eq7 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 15 - x 7) / 1 + r * (x 23 - x 7) / 1 + r * (x 39 - x 7) / 1 + (x 6 - x 7) / 1 + (x 5 - x 7) / 1 + (x 3 - x 7) / 1 = 0 := by
  have e := h.2.2 7 (by norm_num) (by norm_num)
  rw [mv7] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv8 : moves 8 = [(false, [0]), (false, []), (false, []), (true, [9, 24, 40]), (false, [0]), (false, [0])] := by decide
lemma eq8 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 0 - x 8) / 1 + r * (x 9 - x 8) / 3 + r * (x 24 - x 8) / 3 + r * (x 40 - x 8) / 3 + (x 0 - x 8) / 1 + (x 0 - x 8) / 1 = 0 := by
  have e := h.2.2 8 (by norm_num) (by norm_num)
  rw [mv8] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv9 : moves 9 = [(true, [11, 13]), (false, [8]), (false, [8]), (true, [25, 41]), (false, [1]), (false, [1])] := by decide
lemma eq9 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 11 - x 9) / 2 + r * (x 13 - x 9) / 2 + (x 8 - x 9) / 1 + (x 8 - x 9) / 1 + r * (x 25 - x 9) / 2 + r * (x 41 - x 9) / 2 + (x 1 - x 9) / 1 + (x 1 - x 9) / 1 = 0 := by
  have e := h.2.2 9 (by norm_num) (by norm_num)
  rw [mv9] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv10 : moves 10 = [(false, [8, 2]), (true, [11, 14, 26]), (false, [8]), (true, [11, 26, 42]), (false, [8, 2]), (false, [2])] := by decide
lemma eq10 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 8 - x 10) / 2 + (x 2 - x 10) / 2 + r * (x 11 - x 10) / 3 + r * (x 14 - x 10) / 3 + r * (x 26 - x 10) / 3 + (x 8 - x 10) / 1 + r * (x 11 - x 10) / 3 + r * (x 26 - x 10) / 3 + r * (x 42 - x 10) / 3 + (x 8 - x 10) / 2 + (x 2 - x 10) / 2 + (x 2 - x 10) / 1 = 0 := by
  have e := h.2.2 10 (by norm_num) (by norm_num)
  rw [mv10] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv11 : moves 11 = [(true, [15]), (true, [15, 27]), (false, [10, 9]), (true, [27, 43]), (false, [9, 3]), (false, [3])] := by decide
lemma eq11 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 15 - x 11) / 1 + r * (x 15 - x 11) / 2 + r * (x 27 - x 11) / 2 + (x 10 - x 11) / 2 + (x 9 - x 11) / 2 + r * (x 27 - x 11) / 2 + r * (x 43 - x 11) / 2 + (x 9 - x 11) / 2 + (x 3 - x 11) / 2 + (x 3 - x 11) / 1 = 0 := by
  have e := h.2.2 11 (by norm_num) (by norm_num)
  rw [mv11] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv12 : moves 12 = [(false, [8, 4]), (false, [8]), (true, [13, 14, 44]), (true, [13, 28, 44]), (false, [4]), (false, [8, 4])] := by decide
lemma eq12 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 8 - x 12) / 2 + (x 4 - x 12) / 2 + (x 8 - x 12) / 1 + r * (x 13 - x 12) / 3 + r * (x 14 - x 12) / 3 + r * (x 44 - x 12) / 3 + r * (x 13 - x 12) / 3 + r * (x 28 - x 12) / 3 + r * (x 44 - x 12) / 3 + (x 4 - x 12) / 1 + (x 8 - x 12) / 2 + (x 4 - x 12) / 2 = 0 := by
  have e := h.2.2 12 (by norm_num) (by norm_num)
  rw [mv12] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv13 : moves 13 = [(true, [15]), (false, [12, 9]), (true, [15, 45]), (true, [29, 45]), (false, [5]), (false, [9, 5])] := by decide
lemma eq13 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 15 - x 13) / 1 + (x 12 - x 13) / 2 + (x 9 - x 13) / 2 + r * (x 15 - x 13) / 2 + r * (x 45 - x 13) / 2 + r * (x 29 - x 13) / 2 + r * (x 45 - x 13) / 2 + (x 5 - x 13) / 1 + (x 9 - x 13) / 2 + (x 5 - x 13) / 2 = 0 := by
  have e := h.2.2 13 (by norm_num) (by norm_num)
  rw [mv13] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv14 : moves 14 = [(false, [12, 10, 6]), (true, [15, 30]), (true, [15, 46]), (true, [15, 30, 46]), (false, [12, 6]), (false, [10, 6])] := by decide
lemma eq14 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 12 - x 14) / 3 + (x 10 - x 14) / 3 + (x 6 - x 14) / 3 + r * (x 15 - x 14) / 2 + r * (x 30 - x 14) / 2 + r * (x 15 - x 14) / 2 + r * (x 46 - x 14) / 2 + r * (x 15 - x 14) / 3 + r * (x 30 - x 14) / 3 + r * (x 46 - x 14) / 3 + (x 12 - x 14) / 2 + (x 6 - x 14) / 2 + (x 10 - x 14) / 2 + (x 6 - x 14) / 2 = 0 := by
  have e := h.2.2 14 (by norm_num) (by norm_num)
  rw [mv14] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv15 : moves 15 = [(true, []), (true, [31]), (true, [47]), (true, [31, 47]), (false, [13, 7]), (false, [11, 7])] := by decide
lemma eq15 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 31 - x 15) / 1 + r * (x 47 - x 15) / 1 + r * (x 31 - x 15) / 2 + r * (x 47 - x 15) / 2 + (x 13 - x 15) / 2 + (x 7 - x 15) / 2 + (x 11 - x 15) / 2 + (x 7 - x 15) / 2 = 0 := by
  have e := h.2.2 15 (by norm_num) (by norm_num)
  rw [mv15] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv16 : moves 16 = [(false, []), (false, [0]), (false, []), (false, [0]), (true, [18, 24, 48]), (false, [0])] := by decide
lemma eq16 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 0 - x 16) / 1 + (x 0 - x 16) / 1 + r * (x 18 - x 16) / 3 + r * (x 24 - x 16) / 3 + r * (x 48 - x 16) / 3 + (x 0 - x 16) / 1 = 0 := by
  have e := h.2.2 16 (by norm_num) (by norm_num)
  rw [mv16] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv17 : moves 17 = [(true, [19, 21, 25]), (false, [16, 1]), (false, [16]), (false, [16, 1]), (true, [19, 25, 49]), (false, [1])] := by decide
lemma eq17 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 19 - x 17) / 3 + r * (x 21 - x 17) / 3 + r * (x 25 - x 17) / 3 + (x 16 - x 17) / 2 + (x 1 - x 17) / 2 + (x 16 - x 17) / 1 + (x 16 - x 17) / 2 + (x 1 - x 17) / 2 + r * (x 19 - x 17) / 3 + r * (x 25 - x 17) / 3 + r * (x 49 - x 17) / 3 + (x 1 - x 17) / 1 = 0 := by
  have e := h.2.2 17 (by norm_num) (by norm_num)
  rw [mv17] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv18 : moves 18 = [(false, [16]), (true, [19, 22]), (false, [16]), (false, [2]), (true, [26, 50]), (false, [2])] := by decide
lemma eq18 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 16 - x 18) / 1 + r * (x 19 - x 18) / 2 + r * (x 22 - x 18) / 2 + (x 16 - x 18) / 1 + (x 2 - x 18) / 1 + r * (x 26 - x 18) / 2 + r * (x 50 - x 18) / 2 + (x 2 - x 18) / 1 = 0 := by
  have e := h.2.2 18 (by norm_num) (by norm_num)
  rw [mv18] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv19 : moves 19 = [(true, [23, 27]), (true, [23]), (false, [18, 17]), (false, [18, 3]), (true, [27, 51]), (false, [3])] := by decide
lemma eq19 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 23 - x 19) / 2 + r * (x 27 - x 19) / 2 + r * (x 23 - x 19) / 1 + (x 18 - x 19) / 2 + (x 17 - x 19) / 2 + (x 18 - x 19) / 2 + (x 3 - x 19) / 2 + r * (x 27 - x 19) / 2 + r * (x 51 - x 19) / 2 + (x 3 - x 19) / 1 = 0 := by
  have e := h.2.2 19 (by norm_num) (by norm_num)
  rw [mv19] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv20 : moves 20 = [(false, [16]), (false, [16, 4]), (true, [21, 22, 52]), (false, [4]), (true, [22, 28, 52]), (false, [16, 4])] := by decide
lemma eq20 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 16 - x 20) / 1 + (x 16 - x 20) / 2 + (x 4 - x 20) / 2 + r * (x 21 - x 20) / 3 + r * (x 22 - x 20) / 3 + r * (x 52 - x 20) / 3 + (x 4 - x 20) / 1 + r * (x 22 - x 20) / 3 + r * (x 28 - x 20) / 3 + r * (x 52 - x 20) / 3 + (x 16 - x 20) / 2 + (x 4 - x 20) / 2 = 0 := by
  have e := h.2.2 20 (by norm_num) (by norm_num)
  rw [mv20] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv21 : moves 21 = [(true, [23, 29]), (false, [20, 17, 5]), (true, [23, 53]), (false, [20, 5]), (true, [23, 29, 53]), (false, [17, 5])] := by decide
lemma eq21 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 23 - x 21) / 2 + r * (x 29 - x 21) / 2 + (x 20 - x 21) / 3 + (x 17 - x 21) / 3 + (x 5 - x 21) / 3 + r * (x 23 - x 21) / 2 + r * (x 53 - x 21) / 2 + (x 20 - x 21) / 2 + (x 5 - x 21) / 2 + r * (x 23 - x 21) / 3 + r * (x 29 - x 21) / 3 + r * (x 53 - x 21) / 3 + (x 17 - x 21) / 2 + (x 5 - x 21) / 2 = 0 := by
  have e := h.2.2 21 (by norm_num) (by norm_num)
  rw [mv21] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv22 : moves 22 = [(false, [20, 18]), (true, [23]), (true, [23, 54]), (false, [6]), (true, [30, 54]), (false, [18, 6])] := by decide
lemma eq22 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 20 - x 22) / 2 + (x 18 - x 22) / 2 + r * (x 23 - x 22) / 1 + r * (x 23 - x 22) / 2 + r * (x 54 - x 22) / 2 + (x 6 - x 22) / 1 + r * (x 30 - x 22) / 2 + r * (x 54 - x 22) / 2 + (x 18 - x 22) / 2 + (x 6 - x 22) / 2 = 0 := by
  have e := h.2.2 22 (by norm_num) (by norm_num)
  rw [mv22] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv23 : moves 23 = [(true, [31]), (true, []), (true, [55]), (false, [22, 7]), (true, [31, 55]), (false, [19, 7])] := by decide
lemma eq23 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 31 - x 23) / 1 + r * (x 55 - x 23) / 1 + (x 22 - x 23) / 2 + (x 7 - x 23) / 2 + r * (x 31 - x 23) / 2 + r * (x 55 - x 23) / 2 + (x 19 - x 23) / 2 + (x 7 - x 23) / 2 = 0 := by
  have e := h.2.2 23 (by norm_num) (by norm_num)
  rw [mv23] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv24 : moves 24 = [(false, [16]), (false, [8]), (false, []), (true, [25, 56]), (true, [26, 56]), (false, [16, 8])] := by decide
lemma eq24 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 16 - x 24) / 1 + (x 8 - x 24) / 1 + r * (x 25 - x 24) / 2 + r * (x 56 - x 24) / 2 + r * (x 26 - x 24) / 2 + r * (x 56 - x 24) / 2 + (x 16 - x 24) / 2 + (x 8 - x 24) / 2 = 0 := by
  have e := h.2.2 24 (by norm_num) (by norm_num)
  rw [mv24] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv25 : moves 25 = [(true, [27, 29]), (false, [24, 9]), (false, [24]), (true, [57]), (true, [27, 57]), (false, [17, 9])] := by decide
lemma eq25 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 27 - x 25) / 2 + r * (x 29 - x 25) / 2 + (x 24 - x 25) / 2 + (x 9 - x 25) / 2 + (x 24 - x 25) / 1 + r * (x 57 - x 25) / 1 + r * (x 27 - x 25) / 2 + r * (x 57 - x 25) / 2 + (x 17 - x 25) / 2 + (x 9 - x 25) / 2 = 0 := by
  have e := h.2.2 25 (by norm_num) (by norm_num)
  rw [mv25] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv26 : moves 26 = [(false, [24, 18]), (true, [27, 30]), (false, [24]), (true, [27, 58]), (true, [58]), (false, [18, 10])] := by decide
lemma eq26 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 24 - x 26) / 2 + (x 18 - x 26) / 2 + r * (x 27 - x 26) / 2 + r * (x 30 - x 26) / 2 + (x 24 - x 26) / 1 + r * (x 27 - x 26) / 2 + r * (x 58 - x 26) / 2 + r * (x 58 - x 26) / 1 + (x 18 - x 26) / 2 + (x 10 - x 26) / 2 = 0 := by
  have e := h.2.2 26 (by norm_num) (by norm_num)
  rw [mv26] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv27 : moves 27 = [(true, [31]), (true, [31]), (false, [26, 25]), (true, [59]), (true, [59]), (false, [19, 11])] := by decide
lemma eq27 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 31 - x 27) / 1 + r * (x 31 - x 27) / 1 + (x 26 - x 27) / 2 + (x 25 - x 27) / 2 + r * (x 59 - x 27) / 1 + r * (x 59 - x 27) / 1 + (x 19 - x 27) / 2 + (x 11 - x 27) / 2 = 0 := by
  have e := h.2.2 27 (by norm_num) (by norm_num)
  rw [mv27] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv28 : moves 28 = [(false, [24, 20]), (false, [24, 12]), (true, [29, 30, 60]), (true, [29, 60]), (true, [30, 60]), (false, [24, 20, 12])] := by decide
lemma eq28 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 24 - x 28) / 2 + (x 20 - x 28) / 2 + (x 24 - x 28) / 2 + (x 12 - x 28) / 2 + r * (x 29 - x 28) / 3 + r * (x 30 - x 28) / 3 + r * (x 60 - x 28) / 3 + r * (x 29 - x 28) / 2 + r * (x 60 - x 28) / 2 + r * (x 30 - x 28) / 2 + r * (x 60 - x 28) / 2 + (x 24 - x 28) / 3 + (x 20 - x 28) / 3 + (x 12 - x 28) / 3 = 0 := by
  have e := h.2.2 28 (by norm_num) (by norm_num)
  rw [mv28] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv29 : moves 29 = [(true, [31]), (false, [28, 25, 13]), (true, [31, 61]), (true, [61]), (true, [31, 61]), (false, [25, 21, 13])] := by decide
lemma eq29 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 31 - x 29) / 1 + (x 28 - x 29) / 3 + (x 25 - x 29) / 3 + (x 13 - x 29) / 3 + r * (x 31 - x 29) / 2 + r * (x 61 - x 29) / 2 + r * (x 61 - x 29) / 1 + r * (x 31 - x 29) / 2 + r * (x 61 - x 29) / 2 + (x 25 - x 29) / 3 + (x 21 - x 29) / 3 + (x 13 - x 29) / 3 = 0 := by
  have e := h.2.2 29 (by norm_num) (by norm_num)
  rw [mv29] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv30 : moves 30 = [(false, [28, 26, 22]), (true, [31]), (true, [31, 62]), (true, [31, 62]), (true, [62]), (false, [26, 22, 14])] := by decide
lemma eq30 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 28 - x 30) / 3 + (x 26 - x 30) / 3 + (x 22 - x 30) / 3 + r * (x 31 - x 30) / 1 + r * (x 31 - x 30) / 2 + r * (x 62 - x 30) / 2 + r * (x 31 - x 30) / 2 + r * (x 62 - x 30) / 2 + r * (x 62 - x 30) / 1 + (x 26 - x 30) / 3 + (x 22 - x 30) / 3 + (x 14 - x 30) / 3 = 0 := by
  have e := h.2.2 30 (by norm_num) (by norm_num)
  rw [mv30] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv31 : moves 31 = [(true, []), (true, []), (true, [63]), (true, [63]), (true, [63]), (false, [27, 23, 15])] := by decide
lemma eq31 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 63 - x 31) / 1 + r * (x 63 - x 31) / 1 + r * (x 63 - x 31) / 1 + (x 27 - x 31) / 3 + (x 23 - x 31) / 3 + (x 15 - x 31) / 3 = 0 := by
  have e := h.2.2 31 (by norm_num) (by norm_num)
  rw [mv31] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv32 : moves 32 = [(false, []), (false, []), (false, [0]), (false, [0]), (false, [0]), (true, [36, 40, 48])] := by decide
lemma eq32 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 0 - x 32) / 1 + (x 0 - x 32) / 1 + (x 0 - x 32) / 1 + r * (x 36 - x 32) / 3 + r * (x 40 - x 32) / 3 + r * (x 48 - x 32) / 3 = 0 := by
  have e := h.2.2 32 (by norm_num) (by norm_num)
  rw [mv32] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv33 : moves 33 = [(true, [35, 37, 41]), (false, [32]), (false, [32, 1]), (false, [32, 1]), (false, [1]), (true, [37, 41, 49])] := by decide
lemma eq33 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 35 - x 33) / 3 + r * (x 37 - x 33) / 3 + r * (x 41 - x 33) / 3 + (x 32 - x 33) / 1 + (x 32 - x 33) / 2 + (x 1 - x 33) / 2 + (x 32 - x 33) / 2 + (x 1 - x 33) / 2 + (x 1 - x 33) / 1 + r * (x 37 - x 33) / 3 + r * (x 41 - x 33) / 3 + r * (x 49 - x 33) / 3 = 0 := by
  have e := h.2.2 33 (by norm_num) (by norm_num)
  rw [mv33] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv34 : moves 34 = [(false, [32]), (true, [35, 38, 50]), (false, [32, 2]), (false, [2]), (false, [32, 2]), (true, [38, 42, 50])] := by decide
lemma eq34 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 32 - x 34) / 1 + r * (x 35 - x 34) / 3 + r * (x 38 - x 34) / 3 + r * (x 50 - x 34) / 3 + (x 32 - x 34) / 2 + (x 2 - x 34) / 2 + (x 2 - x 34) / 1 + (x 32 - x 34) / 2 + (x 2 - x 34) / 2 + r * (x 38 - x 34) / 3 + r * (x 42 - x 34) / 3 + r * (x 50 - x 34) / 3 = 0 := by
  have e := h.2.2 34 (by norm_num) (by norm_num)
  rw [mv34] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv35 : moves 35 = [(true, [39, 43]), (true, [39, 51]), (false, [34, 33, 3]), (false, [34, 3]), (false, [33, 3]), (true, [39, 43, 51])] := by decide
lemma eq35 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 39 - x 35) / 2 + r * (x 43 - x 35) / 2 + r * (x 39 - x 35) / 2 + r * (x 51 - x 35) / 2 + (x 34 - x 35) / 3 + (x 33 - x 35) / 3 + (x 3 - x 35) / 3 + (x 34 - x 35) / 2 + (x 3 - x 35) / 2 + (x 33 - x 35) / 2 + (x 3 - x 35) / 2 + r * (x 39 - x 35) / 3 + r * (x 43 - x 35) / 3 + r * (x 51 - x 35) / 3 = 0 := by
  have e := h.2.2 35 (by norm_num) (by norm_num)
  rw [mv35] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv36 : moves 36 = [(false, [32]), (false, [32]), (true, [37, 38]), (false, [4]), (false, [4]), (true, [44, 52])] := by decide
lemma eq36 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 32 - x 36) / 1 + (x 32 - x 36) / 1 + r * (x 37 - x 36) / 2 + r * (x 38 - x 36) / 2 + (x 4 - x 36) / 1 + (x 4 - x 36) / 1 + r * (x 44 - x 36) / 2 + r * (x 52 - x 36) / 2 = 0 := by
  have e := h.2.2 36 (by norm_num) (by norm_num)
  rw [mv36] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv37 : moves 37 = [(true, [39, 45]), (false, [36, 33]), (true, [39]), (false, [36, 5]), (false, [5]), (true, [45, 53])] := by decide
lemma eq37 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 39 - x 37) / 2 + r * (x 45 - x 37) / 2 + (x 36 - x 37) / 2 + (x 33 - x 37) / 2 + r * (x 39 - x 37) / 1 + (x 36 - x 37) / 2 + (x 5 - x 37) / 2 + (x 5 - x 37) / 1 + r * (x 45 - x 37) / 2 + r * (x 53 - x 37) / 2 = 0 := by
  have e := h.2.2 37 (by norm_num) (by norm_num)
  rw [mv37] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv38 : moves 38 = [(false, [36, 34]), (true, [39, 54]), (true, [39]), (false, [6]), (false, [36, 6]), (true, [46, 54])] := by decide
lemma eq38 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 36 - x 38) / 2 + (x 34 - x 38) / 2 + r * (x 39 - x 38) / 2 + r * (x 54 - x 38) / 2 + r * (x 39 - x 38) / 1 + (x 6 - x 38) / 1 + (x 36 - x 38) / 2 + (x 6 - x 38) / 2 + r * (x 46 - x 38) / 2 + r * (x 54 - x 38) / 2 = 0 := by
  have e := h.2.2 38 (by norm_num) (by norm_num)
  rw [mv38] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv39 : moves 39 = [(true, [47]), (true, [55]), (true, []), (false, [38, 7]), (false, [37, 7]), (true, [47, 55])] := by decide
lemma eq39 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 47 - x 39) / 1 + r * (x 55 - x 39) / 1 + (x 38 - x 39) / 2 + (x 7 - x 39) / 2 + (x 37 - x 39) / 2 + (x 7 - x 39) / 2 + r * (x 47 - x 39) / 2 + r * (x 55 - x 39) / 2 = 0 := by
  have e := h.2.2 39 (by norm_num) (by norm_num)
  rw [mv39] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv40 : moves 40 = [(false, [32]), (false, []), (false, [8]), (true, [41, 56]), (false, [32, 8]), (true, [44, 56])] := by decide
lemma eq40 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 32 - x 40) / 1 + (x 8 - x 40) / 1 + r * (x 41 - x 40) / 2 + r * (x 56 - x 40) / 2 + (x 32 - x 40) / 2 + (x 8 - x 40) / 2 + r * (x 44 - x 40) / 2 + r * (x 56 - x 40) / 2 = 0 := by
  have e := h.2.2 40 (by norm_num) (by norm_num)
  rw [mv40] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv41 : moves 41 = [(true, [43, 45]), (false, [40]), (false, [40, 9]), (true, [57]), (false, [33, 9]), (true, [45, 57])] := by decide
lemma eq41 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 43 - x 41) / 2 + r * (x 45 - x 41) / 2 + (x 40 - x 41) / 1 + (x 40 - x 41) / 2 + (x 9 - x 41) / 2 + r * (x 57 - x 41) / 1 + (x 33 - x 41) / 2 + (x 9 - x 41) / 2 + r * (x 45 - x 41) / 2 + r * (x 57 - x 41) / 2 = 0 := by
  have e := h.2.2 41 (by norm_num) (by norm_num)
  rw [mv41] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv42 : moves 42 = [(false, [40, 34]), (true, [43, 46, 58]), (false, [40, 10]), (true, [43, 58]), (false, [40, 34, 10]), (true, [46, 58])] := by decide
lemma eq42 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 40 - x 42) / 2 + (x 34 - x 42) / 2 + r * (x 43 - x 42) / 3 + r * (x 46 - x 42) / 3 + r * (x 58 - x 42) / 3 + (x 40 - x 42) / 2 + (x 10 - x 42) / 2 + r * (x 43 - x 42) / 2 + r * (x 58 - x 42) / 2 + (x 40 - x 42) / 3 + (x 34 - x 42) / 3 + (x 10 - x 42) / 3 + r * (x 46 - x 42) / 2 + r * (x 58 - x 42) / 2 = 0 := by
  have e := h.2.2 42 (by norm_num) (by norm_num)
  rw [mv42] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv43 : moves 43 = [(true, [47]), (true, [47, 59]), (false, [42, 41, 11]), (true, [59]), (false, [41, 35, 11]), (true, [47, 59])] := by decide
lemma eq43 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 47 - x 43) / 1 + r * (x 47 - x 43) / 2 + r * (x 59 - x 43) / 2 + (x 42 - x 43) / 3 + (x 41 - x 43) / 3 + (x 11 - x 43) / 3 + r * (x 59 - x 43) / 1 + (x 41 - x 43) / 3 + (x 35 - x 43) / 3 + (x 11 - x 43) / 3 + r * (x 47 - x 43) / 2 + r * (x 59 - x 43) / 2 = 0 := by
  have e := h.2.2 43 (by norm_num) (by norm_num)
  rw [mv43] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv44 : moves 44 = [(false, [40, 36]), (false, [40]), (true, [45, 46]), (true, [45, 60]), (false, [36, 12]), (true, [60])] := by decide
lemma eq44 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 40 - x 44) / 2 + (x 36 - x 44) / 2 + (x 40 - x 44) / 1 + r * (x 45 - x 44) / 2 + r * (x 46 - x 44) / 2 + r * (x 45 - x 44) / 2 + r * (x 60 - x 44) / 2 + (x 36 - x 44) / 2 + (x 12 - x 44) / 2 + r * (x 60 - x 44) / 1 = 0 := by
  have e := h.2.2 44 (by norm_num) (by norm_num)
  rw [mv44] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv45 : moves 45 = [(true, [47]), (false, [44, 41]), (true, [47]), (true, [61]), (false, [37, 13]), (true, [61])] := by decide
lemma eq45 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 47 - x 45) / 1 + (x 44 - x 45) / 2 + (x 41 - x 45) / 2 + r * (x 47 - x 45) / 1 + r * (x 61 - x 45) / 1 + (x 37 - x 45) / 2 + (x 13 - x 45) / 2 + r * (x 61 - x 45) / 1 = 0 := by
  have e := h.2.2 45 (by norm_num) (by norm_num)
  rw [mv45] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv46 : moves 46 = [(false, [44, 42, 38]), (true, [47, 62]), (true, [47]), (true, [47, 62]), (false, [44, 38, 14]), (true, [62])] := by decide
lemma eq46 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 44 - x 46) / 3 + (x 42 - x 46) / 3 + (x 38 - x 46) / 3 + r * (x 47 - x 46) / 2 + r * (x 62 - x 46) / 2 + r * (x 47 - x 46) / 1 + r * (x 47 - x 46) / 2 + r * (x 62 - x 46) / 2 + (x 44 - x 46) / 3 + (x 38 - x 46) / 3 + (x 14 - x 46) / 3 + r * (x 62 - x 46) / 1 = 0 := by
  have e := h.2.2 46 (by norm_num) (by norm_num)
  rw [mv46] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv47 : moves 47 = [(true, []), (true, [63]), (true, []), (true, [63]), (false, [45, 39, 15]), (true, [63])] := by decide
lemma eq47 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 63 - x 47) / 1 + r * (x 63 - x 47) / 1 + (x 45 - x 47) / 3 + (x 39 - x 47) / 3 + (x 15 - x 47) / 3 + r * (x 63 - x 47) / 1 = 0 := by
  have e := h.2.2 47 (by norm_num) (by norm_num)
  rw [mv47] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv48 : moves 48 = [(false, []), (false, [32]), (false, [16]), (false, [32, 16]), (true, [50, 56]), (true, [52, 56])] := by decide
lemma eq48 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 32 - x 48) / 1 + (x 16 - x 48) / 1 + (x 32 - x 48) / 2 + (x 16 - x 48) / 2 + r * (x 50 - x 48) / 2 + r * (x 56 - x 48) / 2 + r * (x 52 - x 48) / 2 + r * (x 56 - x 48) / 2 = 0 := by
  have e := h.2.2 48 (by norm_num) (by norm_num)
  rw [mv48] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv49 : moves 49 = [(true, [51, 53, 57]), (false, [48, 33]), (false, [48, 17]), (false, [48, 33, 17]), (true, [51, 57]), (true, [53, 57])] := by decide
lemma eq49 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 51 - x 49) / 3 + r * (x 53 - x 49) / 3 + r * (x 57 - x 49) / 3 + (x 48 - x 49) / 2 + (x 33 - x 49) / 2 + (x 48 - x 49) / 2 + (x 17 - x 49) / 2 + (x 48 - x 49) / 3 + (x 33 - x 49) / 3 + (x 17 - x 49) / 3 + r * (x 51 - x 49) / 2 + r * (x 57 - x 49) / 2 + r * (x 53 - x 49) / 2 + r * (x 57 - x 49) / 2 = 0 := by
  have e := h.2.2 49 (by norm_num) (by norm_num)
  rw [mv49] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv50 : moves 50 = [(false, [48]), (true, [51, 54]), (false, [48, 18]), (false, [34, 18]), (true, [58]), (true, [54, 58])] := by decide
lemma eq50 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 48 - x 50) / 1 + r * (x 51 - x 50) / 2 + r * (x 54 - x 50) / 2 + (x 48 - x 50) / 2 + (x 18 - x 50) / 2 + (x 34 - x 50) / 2 + (x 18 - x 50) / 2 + r * (x 58 - x 50) / 1 + r * (x 54 - x 50) / 2 + r * (x 58 - x 50) / 2 = 0 := by
  have e := h.2.2 50 (by norm_num) (by norm_num)
  rw [mv50] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv51 : moves 51 = [(true, [55, 59]), (true, [55]), (false, [50, 49, 19]), (false, [50, 35, 19]), (true, [59]), (true, [55, 59])] := by decide
lemma eq51 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 55 - x 51) / 2 + r * (x 59 - x 51) / 2 + r * (x 55 - x 51) / 1 + (x 50 - x 51) / 3 + (x 49 - x 51) / 3 + (x 19 - x 51) / 3 + (x 50 - x 51) / 3 + (x 35 - x 51) / 3 + (x 19 - x 51) / 3 + r * (x 59 - x 51) / 1 + r * (x 55 - x 51) / 2 + r * (x 59 - x 51) / 2 = 0 := by
  have e := h.2.2 51 (by norm_num) (by norm_num)
  rw [mv51] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv52 : moves 52 = [(false, [48]), (false, [48, 36]), (true, [53, 54]), (false, [36, 20]), (true, [54, 60]), (true, [60])] := by decide
lemma eq52 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 48 - x 52) / 1 + (x 48 - x 52) / 2 + (x 36 - x 52) / 2 + r * (x 53 - x 52) / 2 + r * (x 54 - x 52) / 2 + (x 36 - x 52) / 2 + (x 20 - x 52) / 2 + r * (x 54 - x 52) / 2 + r * (x 60 - x 52) / 2 + r * (x 60 - x 52) / 1 = 0 := by
  have e := h.2.2 52 (by norm_num) (by norm_num)
  rw [mv52] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv53 : moves 53 = [(true, [55, 61]), (false, [52, 49, 37]), (true, [55]), (false, [52, 37, 21]), (true, [55, 61]), (true, [61])] := by decide
lemma eq53 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 55 - x 53) / 2 + r * (x 61 - x 53) / 2 + (x 52 - x 53) / 3 + (x 49 - x 53) / 3 + (x 37 - x 53) / 3 + r * (x 55 - x 53) / 1 + (x 52 - x 53) / 3 + (x 37 - x 53) / 3 + (x 21 - x 53) / 3 + r * (x 55 - x 53) / 2 + r * (x 61 - x 53) / 2 + r * (x 61 - x 53) / 1 = 0 := by
  have e := h.2.2 53 (by norm_num) (by norm_num)
  rw [mv53] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv54 : moves 54 = [(false, [52, 50]), (true, [55]), (true, [55]), (false, [38, 22]), (true, [62]), (true, [62])] := by decide
lemma eq54 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 52 - x 54) / 2 + (x 50 - x 54) / 2 + r * (x 55 - x 54) / 1 + r * (x 55 - x 54) / 1 + (x 38 - x 54) / 2 + (x 22 - x 54) / 2 + r * (x 62 - x 54) / 1 + r * (x 62 - x 54) / 1 = 0 := by
  have e := h.2.2 54 (by norm_num) (by norm_num)
  rw [mv54] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv55 : moves 55 = [(true, [63]), (true, []), (true, []), (false, [54, 39, 23]), (true, [63]), (true, [63])] := by decide
lemma eq55 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 63 - x 55) / 1 + (x 54 - x 55) / 3 + (x 39 - x 55) / 3 + (x 23 - x 55) / 3 + r * (x 63 - x 55) / 1 + r * (x 63 - x 55) / 1 = 0 := by
  have e := h.2.2 55 (by norm_num) (by norm_num)
  rw [mv55] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv56 : moves 56 = [(false, [48]), (false, [40]), (false, [24]), (true, [57]), (true, [58]), (true, [60])] := by decide
lemma eq56 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 48 - x 56) / 1 + (x 40 - x 56) / 1 + (x 24 - x 56) / 1 + r * (x 57 - x 56) / 1 + r * (x 58 - x 56) / 1 + r * (x 60 - x 56) / 1 = 0 := by
  have e := h.2.2 56 (by norm_num) (by norm_num)
  rw [mv56] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv57 : moves 57 = [(true, [59, 61]), (false, [56, 41]), (false, [56, 25]), (true, []), (true, [59]), (true, [61])] := by decide
lemma eq57 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 59 - x 57) / 2 + r * (x 61 - x 57) / 2 + (x 56 - x 57) / 2 + (x 41 - x 57) / 2 + (x 56 - x 57) / 2 + (x 25 - x 57) / 2 + r * (x 59 - x 57) / 1 + r * (x 61 - x 57) / 1 = 0 := by
  have e := h.2.2 57 (by norm_num) (by norm_num)
  rw [mv57] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv58 : moves 58 = [(false, [56, 50]), (true, [59, 62]), (false, [56, 26]), (true, [59]), (true, []), (true, [62])] := by decide
lemma eq58 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 56 - x 58) / 2 + (x 50 - x 58) / 2 + r * (x 59 - x 58) / 2 + r * (x 62 - x 58) / 2 + (x 56 - x 58) / 2 + (x 26 - x 58) / 2 + r * (x 59 - x 58) / 1 + r * (x 62 - x 58) / 1 = 0 := by
  have e := h.2.2 58 (by norm_num) (by norm_num)
  rw [mv58] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv59 : moves 59 = [(true, [63]), (true, [63]), (false, [58, 57, 27]), (true, []), (true, []), (true, [63])] := by decide
lemma eq59 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 63 - x 59) / 1 + r * (x 63 - x 59) / 1 + (x 58 - x 59) / 3 + (x 57 - x 59) / 3 + (x 27 - x 59) / 3 + r * (x 63 - x 59) / 1 = 0 := by
  have e := h.2.2 59 (by norm_num) (by norm_num)
  rw [mv59] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv60 : moves 60 = [(false, [56, 52]), (false, [56, 44]), (true, [61, 62]), (true, [61]), (true, [62]), (true, [])] := by decide
lemma eq60 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 56 - x 60) / 2 + (x 52 - x 60) / 2 + (x 56 - x 60) / 2 + (x 44 - x 60) / 2 + r * (x 61 - x 60) / 2 + r * (x 62 - x 60) / 2 + r * (x 61 - x 60) / 1 + r * (x 62 - x 60) / 1 = 0 := by
  have e := h.2.2 60 (by norm_num) (by norm_num)
  rw [mv60] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv61 : moves 61 = [(true, [63]), (false, [60, 57, 45]), (true, [63]), (true, []), (true, [63]), (true, [])] := by decide
lemma eq61 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : r * (x 63 - x 61) / 1 + (x 60 - x 61) / 3 + (x 57 - x 61) / 3 + (x 45 - x 61) / 3 + r * (x 63 - x 61) / 1 + r * (x 63 - x 61) / 1 = 0 := by
  have e := h.2.2 61 (by norm_num) (by norm_num)
  rw [mv61] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma mv62 : moves 62 = [(false, [60, 58, 54]), (true, [63]), (true, [63]), (true, [63]), (true, []), (true, [])] := by decide
lemma eq62 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (x 60 - x 62) / 3 + (x 58 - x 62) / 3 + (x 54 - x 62) / 3 + r * (x 63 - x 62) / 1 + r * (x 63 - x 62) / 1 + r * (x 63 - x 62) / 1 = 0 := by
  have e := h.2.2 62 (by norm_num) (by norm_num)
  rw [mv62] at e
  simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at e
  field_simp at e
  norm_num at e
  linarith
lemma orb1 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (18) * (x 0) + (-1*r^1 - 3) * (x 1 + x 2 + x 4 + x 8 + x 16 + x 32) + (2/3*r^1) * (x 3 + x 5 + x 6 + x 24 + x 40 + x 48) + (2/3*r^1) * (x 9 + x 18 + x 36) = 0 := by
  linear_combination eq1 hr h + eq2 hr h + eq4 hr h + eq8 hr h + eq16 hr h + eq32 hr h
lemma orb2 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (3) * (x 1 + x 2 + x 4 + x 8 + x 16 + x 32) + (-2*r^1 - 3) * (x 3 + x 5 + x 6 + x 24 + x 40 + x 48) + (3*r^1) * (x 7 + x 56) + (1/2*r^1) * (x 11 + x 13 + x 19 + x 22 + x 25 + x 26 + x 37 + x 38 + x 41 + x 44 + x 50 + x 52) = 0 := by
  linear_combination eq3 hr h + eq5 hr h + eq6 hr h + eq24 hr h + eq40 hr h + eq48 hr h
lemma orb3 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (1) * (x 3 + x 5 + x 6 + x 24 + x 40 + x 48) + (-3*r^1 - 3) * (x 7 + x 56) + (1*r^1) * (x 15 + x 23 + x 39 + x 57 + x 58 + x 60) = 0 := by
  linear_combination eq7 hr h + eq56 hr h
lemma orb4 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (2) * (x 1 + x 2 + x 4 + x 8 + x 16 + x 32) + (-2*r^1 - 4) * (x 9 + x 18 + x 36) + (1/2*r^1) * (x 11 + x 13 + x 19 + x 22 + x 25 + x 26 + x 37 + x 38 + x 41 + x 44 + x 50 + x 52) = 0 := by
  linear_combination eq9 hr h + eq18 hr h + eq36 hr h
lemma orb5 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (4) * (x 1 + x 2 + x 4 + x 8 + x 16 + x 32) + (-2*r^1 - 4) * (x 10 + x 12 + x 17 + x 20 + x 33 + x 34) + (2/3*r^1) * (x 11 + x 13 + x 19 + x 22 + x 25 + x 26 + x 37 + x 38 + x 41 + x 44 + x 50 + x 52) + (2/3*r^1) * (x 14 + x 21 + x 28 + x 35 + x 42 + x 49) = 0 := by
  linear_combination eq10 hr h + eq12 hr h + eq17 hr h + eq20 hr h + eq33 hr h + eq34 hr h
lemma orb6 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (3) * (x 3 + x 5 + x 6 + x 24 + x 40 + x 48) + (4) * (x 9 + x 18 + x 36) + (1) * (x 10 + x 12 + x 17 + x 20 + x 33 + x 34) + (-3*r^1 - 3) * (x 11 + x 13 + x 19 + x 22 + x 25 + x 26 + x 37 + x 38 + x 41 + x 44 + x 50 + x 52) + (3*r^1) * (x 15 + x 23 + x 39 + x 57 + x 58 + x 60) + (4*r^1) * (x 27 + x 45 + x 54) + (1*r^1) * (x 29 + x 30 + x 43 + x 46 + x 51 + x 53) = 0 := by
  linear_combination eq11 hr h + eq13 hr h + eq19 hr h + eq22 hr h + eq25 hr h + eq26 hr h + eq37 hr h + eq38 hr h + eq41 hr h + eq44 hr h + eq50 hr h + eq52 hr h
lemma orb7 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (4/3) * (x 3 + x 5 + x 6 + x 24 + x 40 + x 48) + (5/3) * (x 10 + x 12 + x 17 + x 20 + x 33 + x 34) + (-3*r^1 - 3) * (x 14 + x 21 + x 28 + x 35 + x 42 + x 49) + (4/3*r^1) * (x 15 + x 23 + x 39 + x 57 + x 58 + x 60) + (5/3*r^1) * (x 29 + x 30 + x 43 + x 46 + x 51 + x 53) = 0 := by
  linear_combination eq14 hr h + eq21 hr h + eq28 hr h + eq35 hr h + eq42 hr h + eq49 hr h
lemma orb8 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (3) * (x 7 + x 56) + (1/2) * (x 11 + x 13 + x 19 + x 22 + x 25 + x 26 + x 37 + x 38 + x 41 + x 44 + x 50 + x 52) + (-3*r^1 - 2) * (x 15 + x 23 + x 39 + x 57 + x 58 + x 60) + (3*r^1) * (x 31 + x 47 + x 55 + x 59 + x 61 + x 62) = 0 := by
  linear_combination eq15 hr h + eq23 hr h + eq39 hr h + eq57 hr h + eq58 hr h + eq60 hr h
lemma orb9 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (1/2) * (x 11 + x 13 + x 19 + x 22 + x 25 + x 26 + x 37 + x 38 + x 41 + x 44 + x 50 + x 52) + (-4*r^1 - 2) * (x 27 + x 45 + x 54) + (2*r^1) * (x 31 + x 47 + x 55 + x 59 + x 61 + x 62) = 0 := by
  linear_combination eq27 hr h + eq45 hr h + eq54 hr h
lemma orb10 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (2/3) * (x 11 + x 13 + x 19 + x 22 + x 25 + x 26 + x 37 + x 38 + x 41 + x 44 + x 50 + x 52) + (2/3) * (x 14 + x 21 + x 28 + x 35 + x 42 + x 49) + (-4*r^1 - 2) * (x 29 + x 30 + x 43 + x 46 + x 51 + x 53) + (4*r^1) * (x 31 + x 47 + x 55 + x 59 + x 61 + x 62) = 0 := by
  linear_combination eq29 hr h + eq30 hr h + eq43 hr h + eq46 hr h + eq51 hr h + eq53 hr h
lemma orb11 {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : (2/3) * (x 15 + x 23 + x 39 + x 57 + x 58 + x 60) + (2/3) * (x 27 + x 45 + x 54) + (-3*r^1 - 1) * (x 31 + x 47 + x 55 + x 59 + x 61 + x 62) + (18*r^1) * (x 63) = 0 := by
  linear_combination eq31 hr h + eq47 hr h + eq55 hr h + eq59 hr h + eq61 hr h + eq62 hr h

/-- numerator and denominator of the fixation probability -/
def num (r : ℝ) : ℝ := 1944*r^9 + 8370*r^8 + 12873*r^7 + 8434*r^6 + 1971*r^5
def den (r : ℝ) : ℝ := 1944*r^9 + 14202*r^8 + 47703*r^7 + 98299*r^6 + 138204*r^5 + 138204*r^4 + 98299*r^3 + 47703*r^2 + 14202*r^1 + 1944

theorem rho_formula {r : ℝ} (hr : 0 < r) {x : ℕ → ℝ} (h : IsFixation r x) : rho x = num r / den r := by
  have hd : 0 < den r := by unfold den; positivity
  rw [eq_div_iff hd.ne']
  have o1 := orb1 hr h
  have o2 := orb2 hr h
  have o3 := orb3 hr h
  have o4 := orb4 hr h
  have o5 := orb5 hr h
  have o6 := orb6 hr h
  have o7 := orb7 hr h
  have o8 := orb8 hr h
  have o9 := orb9 hr h
  have o10 := orb10 hr h
  have o11 := orb11 hr h
  have x63 := h.2.1
  have x0 := h.1
  unfold rho num den
  generalize e1 : x 1 + x 2 + x 4 + x 8 + x 16 + x 32 = y1 at *
  generalize e2 : x 3 + x 5 + x 6 + x 24 + x 40 + x 48 = y2 at *
  generalize e3 : x 7 + x 56 = y3 at *
  generalize e4 : x 9 + x 18 + x 36 = y4 at *
  generalize e5 : x 10 + x 12 + x 17 + x 20 + x 33 + x 34 = y5 at *
  generalize e6 : x 11 + x 13 + x 19 + x 22 + x 25 + x 26 + x 37 + x 38 + x 41 + x 44 + x 50 + x 52 = y6 at *
  generalize e7 : x 14 + x 21 + x 28 + x 35 + x 42 + x 49 = y7 at *
  generalize e8 : x 15 + x 23 + x 39 + x 57 + x 58 + x 60 = y8 at *
  generalize e9 : x 27 + x 45 + x 54 = y9 at *
  generalize e10 : x 29 + x 30 + x 43 + x 46 + x 51 + x 53 = y10 at *
  generalize e11 : x 31 + x 47 + x 55 + x 59 + x 61 + x 62 = y11 at *
  rw [x63] at *
  try rw [x0] at *
  linear_combination (-324*r^8 - 1935*r^7 - 9985/2*r^6 - 15137/2*r^5 - 7678*r^4 - 98299/18*r^3 - 15901/6*r^2 - 789*r^1 - 108) * o1 + (-108*r^8 - 591*r^7 - 7885/6*r^6 - 3179/2*r^5 - 21431/18*r^4 - 10471/18*r^3 - 523/3*r^2 - 24*r^1) * o2 + (-108*r^8 - 555*r^7 - 6557/6*r^6 - 2139/2*r^5 - 3451/6*r^4 - 1037/6*r^3 - 24*r^2) * o3 + (-108*r^8 - 501*r^7 - 6013/6*r^6 - 2321/2*r^5 - 7801/9*r^4 - 2567/6*r^3 - 259/2*r^2 - 18*r^1) * o4 + (-18*r^7 - 54*r^6 - 65*r^5 - 467/12*r^4 - 37/3*r^3 - 7/4*r^2) * o5 + (-36*r^8 - 170*r^7 - 321*r^6 - 2828/9*r^5 - 4604/27*r^4 - 458/9*r^3 - 7*r^2) * o6 + (-6*r^7 - 15*r^6 - 85/6*r^5 - 53/9*r^4 - 7/6*r^3) * o7 + (-72*r^8 - 1001/3*r^7 - 3437/6*r^6 - 8173/18*r^5 - 2993/18*r^4 - 45/2*r^3) * o8 + (-36*r^8 - 170*r^7 - 627/2*r^6 - 830/3*r^5 - 1985/18*r^4 - 14*r^3) * o9 + (-9*r^8 - 81/2*r^7 - 265/4*r^6 - 154/3*r^5 - 233/12*r^4 - 7/2*r^3) * o10 + (-108*r^8 - 465*r^7 - 4291/6*r^6 - 4217/9*r^5 - 219/2*r^4) * o11

/-- The exact answer for the prism: replacers beat the baseline exactly when r is small. -/
theorem beats_baseline_iff {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) {x : ℕ → ℝ} (h : IsFixation r x) :
    baseline r < rho x ↔ 3888*r^7 + 20628*r^6 + 46050*r^5 + 58562*r^4 + 46050*r^3 + 20601*r^2 + 3824*r < 27 := by
  have hb : baseline r = r^5 / (1 + r + r^2 + r^3 + r^4 + r^5) := by
    unfold baseline
    have h1 : 1 - (1/r)^6 ≠ 0 := by
      intro h0
      have h6 : r^6 = 1 := by field_simp at h0; linarith
      exact hr1 ((pow_eq_one_iff_of_nonneg hr.le (by norm_num)).mp h6)
    rw [div_eq_div_iff h1 (by positivity)]; field_simp; ring
  have hd : 0 < den r := by unfold den; positivity
  have hs : 0 < 1 + r + r^2 + r^3 + r^4 + r^5 := by positivity
  rw [hb, rho_formula hr h, div_lt_div_iff₀ hs hd]
  have key : num r * (1 + r + r^2 + r^3 + r^4 + r^5) - r^5 * den r =
      (r^5 * (1 + r)) * (27 - (3888*r^7 + 20628*r^6 + 46050*r^5 + 58562*r^4 + 46050*r^3 + 20601*r^2 + 3824*r)) := by
    unfold num den; ring
  have h5 : 0 < r^5 * (1 + r) := by positivity
  constructor
  · intro hh; by_contra hc; push Not at hc
    have : (r^5 * (1 + r)) * (27 - (3888*r^7 + 20628*r^6 + 46050*r^5 + 58562*r^4 + 46050*r^3 + 20601*r^2 + 3824*r)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h5.le (by linarith)
    linarith
  · intro hh
    have : 0 < (r^5 * (1 + r)) * (27 - (3888*r^7 + 20628*r^6 + 46050*r^5 + 58562*r^4 + 46050*r^3 + 20601*r^2 + 3824*r)) :=
      mul_pos h5 (by linarith)
    linarith

/-- In particular the answer to the question is no: for every 0 < r ≤ 1/150 replacers on the prism
fix with probability above the baseline. -/
theorem counterexample {r : ℝ} (hr : 0 < r) (h150 : r ≤ 1/150) {x : ℕ → ℝ} (h : IsFixation r x) :
    baseline r < rho x := by
  rw [beats_baseline_iff hr (by intro h1; rw [h1] at h150; norm_num at h150) h]
  have p : ∀ n : ℕ, r^n ≤ (1/150)^n := fun n => pow_le_pow_left₀ hr.le h150 n
  have p2 := p 2; have p3 := p 3; have p4 := p 4; have p5 := p 5; have p6 := p 6; have p7 := p 7
  norm_num at p2 p3 p4 p5 p6 p7
  linarith

/-- explicit solution, by symmetry class of the state -/
noncomputable def sol (r : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 0 else if s = 63 then 1 else
  if s ∈ ([1, 2, 4, 8, 16, 32] : List ℕ) then ((1944)*r^9 + (8370)*r^8 + (12873)*r^7 + (8434)*r^6 + (1971)*r^5) / den r else
  if s ∈ ([3, 5, 6, 24, 40, 48] : List ℕ) then ((1944)*r^9 + (14202)*r^8 + (38955)*r^7 + (49699)*r^6 + (29178)*r^5 + (6318)*r^4) / den r else
  if s ∈ ([7, 56] : List ℕ) then ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (89551)*r^6 + (92034)*r^5 + (46170)*r^4 + (8748)*r^3) / den r else
  if s ∈ ([9, 18, 36] : List ℕ) then ((1944)*r^9 + (14202)*r^8 + (36039)*r^7 + (41761)*r^6 + (23463)*r^5 + (5103)*r^4) / den r else
  if s ∈ ([10, 12, 17, 20, 33, 34] : List ℕ) then ((1944)*r^9 + (14202)*r^8 + (36039)*r^7 + (41707)*r^6 + (23490)*r^5 + (5130)*r^4) / den r else
  if s ∈ ([11, 13, 19, 22, 25, 26, 37, 38, 41, 44, 50, 52] : List ℕ) then ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r else
  if s ∈ ([14, 21, 28, 35, 42, 49] : List ℕ) then ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (87931)*r^6 + (89874)*r^5 + (48330)*r^4 + (10368)*r^3) / den r else
  if s ∈ ([15, 23, 39, 57, 58, 60] : List ℕ) then ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (131886)*r^5 + (109026)*r^4 + (48600)*r^3 + (8748)*r^2) / den r else
  if s ∈ ([27, 45, 54] : List ℕ) then ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (133101)*r^5 + (114741)*r^4 + (56538)*r^3 + (11664)*r^2) / den r else
  if s ∈ ([29, 30, 43, 46, 51, 53] : List ℕ) then ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (133074)*r^5 + (114714)*r^4 + (56592)*r^3 + (11664)*r^2) / den r else
  if s ∈ ([31, 47, 55, 59, 61, 62] : List ℕ) then ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (138204)*r^5 + (136233)*r^4 + (89865)*r^3 + (34830)*r^2 + (5832)*r^1) / den r else
  0

lemma sol1 (r : ℝ) : sol r 1 = ((1944)*r^9 + (8370)*r^8 + (12873)*r^7 + (8434)*r^6 + (1971)*r^5) / den r := by simp [sol]
lemma sol2 (r : ℝ) : sol r 2 = ((1944)*r^9 + (8370)*r^8 + (12873)*r^7 + (8434)*r^6 + (1971)*r^5) / den r := by simp [sol]
lemma sol4 (r : ℝ) : sol r 4 = ((1944)*r^9 + (8370)*r^8 + (12873)*r^7 + (8434)*r^6 + (1971)*r^5) / den r := by simp [sol]
lemma sol8 (r : ℝ) : sol r 8 = ((1944)*r^9 + (8370)*r^8 + (12873)*r^7 + (8434)*r^6 + (1971)*r^5) / den r := by simp [sol]
lemma sol16 (r : ℝ) : sol r 16 = ((1944)*r^9 + (8370)*r^8 + (12873)*r^7 + (8434)*r^6 + (1971)*r^5) / den r := by simp [sol]
lemma sol32 (r : ℝ) : sol r 32 = ((1944)*r^9 + (8370)*r^8 + (12873)*r^7 + (8434)*r^6 + (1971)*r^5) / den r := by simp [sol]
lemma sol3 (r : ℝ) : sol r 3 = ((1944)*r^9 + (14202)*r^8 + (38955)*r^7 + (49699)*r^6 + (29178)*r^5 + (6318)*r^4) / den r := by simp [sol]
lemma sol5 (r : ℝ) : sol r 5 = ((1944)*r^9 + (14202)*r^8 + (38955)*r^7 + (49699)*r^6 + (29178)*r^5 + (6318)*r^4) / den r := by simp [sol]
lemma sol6 (r : ℝ) : sol r 6 = ((1944)*r^9 + (14202)*r^8 + (38955)*r^7 + (49699)*r^6 + (29178)*r^5 + (6318)*r^4) / den r := by simp [sol]
lemma sol24 (r : ℝ) : sol r 24 = ((1944)*r^9 + (14202)*r^8 + (38955)*r^7 + (49699)*r^6 + (29178)*r^5 + (6318)*r^4) / den r := by simp [sol]
lemma sol40 (r : ℝ) : sol r 40 = ((1944)*r^9 + (14202)*r^8 + (38955)*r^7 + (49699)*r^6 + (29178)*r^5 + (6318)*r^4) / den r := by simp [sol]
lemma sol48 (r : ℝ) : sol r 48 = ((1944)*r^9 + (14202)*r^8 + (38955)*r^7 + (49699)*r^6 + (29178)*r^5 + (6318)*r^4) / den r := by simp [sol]
lemma sol7 (r : ℝ) : sol r 7 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (89551)*r^6 + (92034)*r^5 + (46170)*r^4 + (8748)*r^3) / den r := by simp [sol]
lemma sol56 (r : ℝ) : sol r 56 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (89551)*r^6 + (92034)*r^5 + (46170)*r^4 + (8748)*r^3) / den r := by simp [sol]
lemma sol9 (r : ℝ) : sol r 9 = ((1944)*r^9 + (14202)*r^8 + (36039)*r^7 + (41761)*r^6 + (23463)*r^5 + (5103)*r^4) / den r := by simp [sol]
lemma sol18 (r : ℝ) : sol r 18 = ((1944)*r^9 + (14202)*r^8 + (36039)*r^7 + (41761)*r^6 + (23463)*r^5 + (5103)*r^4) / den r := by simp [sol]
lemma sol36 (r : ℝ) : sol r 36 = ((1944)*r^9 + (14202)*r^8 + (36039)*r^7 + (41761)*r^6 + (23463)*r^5 + (5103)*r^4) / den r := by simp [sol]
lemma sol10 (r : ℝ) : sol r 10 = ((1944)*r^9 + (14202)*r^8 + (36039)*r^7 + (41707)*r^6 + (23490)*r^5 + (5130)*r^4) / den r := by simp [sol]
lemma sol12 (r : ℝ) : sol r 12 = ((1944)*r^9 + (14202)*r^8 + (36039)*r^7 + (41707)*r^6 + (23490)*r^5 + (5130)*r^4) / den r := by simp [sol]
lemma sol17 (r : ℝ) : sol r 17 = ((1944)*r^9 + (14202)*r^8 + (36039)*r^7 + (41707)*r^6 + (23490)*r^5 + (5130)*r^4) / den r := by simp [sol]
lemma sol20 (r : ℝ) : sol r 20 = ((1944)*r^9 + (14202)*r^8 + (36039)*r^7 + (41707)*r^6 + (23490)*r^5 + (5130)*r^4) / den r := by simp [sol]
lemma sol33 (r : ℝ) : sol r 33 = ((1944)*r^9 + (14202)*r^8 + (36039)*r^7 + (41707)*r^6 + (23490)*r^5 + (5130)*r^4) / den r := by simp [sol]
lemma sol34 (r : ℝ) : sol r 34 = ((1944)*r^9 + (14202)*r^8 + (36039)*r^7 + (41707)*r^6 + (23490)*r^5 + (5130)*r^4) / den r := by simp [sol]
lemma sol11 (r : ℝ) : sol r 11 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r := by simp [sol]
lemma sol13 (r : ℝ) : sol r 13 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r := by simp [sol]
lemma sol19 (r : ℝ) : sol r 19 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r := by simp [sol]
lemma sol22 (r : ℝ) : sol r 22 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r := by simp [sol]
lemma sol25 (r : ℝ) : sol r 25 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r := by simp [sol]
lemma sol26 (r : ℝ) : sol r 26 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r := by simp [sol]
lemma sol37 (r : ℝ) : sol r 37 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r := by simp [sol]
lemma sol38 (r : ℝ) : sol r 38 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r := by simp [sol]
lemma sol41 (r : ℝ) : sol r 41 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r := by simp [sol]
lemma sol44 (r : ℝ) : sol r 44 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r := by simp [sol]
lemma sol50 (r : ℝ) : sol r 50 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r := by simp [sol]
lemma sol52 (r : ℝ) : sol r 52 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (88093)*r^6 + (90117)*r^5 + (48087)*r^4 + (10206)*r^3) / den r := by simp [sol]
lemma sol14 (r : ℝ) : sol r 14 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (87931)*r^6 + (89874)*r^5 + (48330)*r^4 + (10368)*r^3) / den r := by simp [sol]
lemma sol21 (r : ℝ) : sol r 21 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (87931)*r^6 + (89874)*r^5 + (48330)*r^4 + (10368)*r^3) / den r := by simp [sol]
lemma sol28 (r : ℝ) : sol r 28 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (87931)*r^6 + (89874)*r^5 + (48330)*r^4 + (10368)*r^3) / den r := by simp [sol]
lemma sol35 (r : ℝ) : sol r 35 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (87931)*r^6 + (89874)*r^5 + (48330)*r^4 + (10368)*r^3) / den r := by simp [sol]
lemma sol42 (r : ℝ) : sol r 42 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (87931)*r^6 + (89874)*r^5 + (48330)*r^4 + (10368)*r^3) / den r := by simp [sol]
lemma sol49 (r : ℝ) : sol r 49 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (87931)*r^6 + (89874)*r^5 + (48330)*r^4 + (10368)*r^3) / den r := by simp [sol]
lemma sol15 (r : ℝ) : sol r 15 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (131886)*r^5 + (109026)*r^4 + (48600)*r^3 + (8748)*r^2) / den r := by simp [sol]
lemma sol23 (r : ℝ) : sol r 23 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (131886)*r^5 + (109026)*r^4 + (48600)*r^3 + (8748)*r^2) / den r := by simp [sol]
lemma sol39 (r : ℝ) : sol r 39 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (131886)*r^5 + (109026)*r^4 + (48600)*r^3 + (8748)*r^2) / den r := by simp [sol]
lemma sol57 (r : ℝ) : sol r 57 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (131886)*r^5 + (109026)*r^4 + (48600)*r^3 + (8748)*r^2) / den r := by simp [sol]
lemma sol58 (r : ℝ) : sol r 58 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (131886)*r^5 + (109026)*r^4 + (48600)*r^3 + (8748)*r^2) / den r := by simp [sol]
lemma sol60 (r : ℝ) : sol r 60 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (131886)*r^5 + (109026)*r^4 + (48600)*r^3 + (8748)*r^2) / den r := by simp [sol]
lemma sol27 (r : ℝ) : sol r 27 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (133101)*r^5 + (114741)*r^4 + (56538)*r^3 + (11664)*r^2) / den r := by simp [sol]
lemma sol45 (r : ℝ) : sol r 45 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (133101)*r^5 + (114741)*r^4 + (56538)*r^3 + (11664)*r^2) / den r := by simp [sol]
lemma sol54 (r : ℝ) : sol r 54 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (133101)*r^5 + (114741)*r^4 + (56538)*r^3 + (11664)*r^2) / den r := by simp [sol]
lemma sol29 (r : ℝ) : sol r 29 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (133074)*r^5 + (114714)*r^4 + (56592)*r^3 + (11664)*r^2) / den r := by simp [sol]
lemma sol30 (r : ℝ) : sol r 30 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (133074)*r^5 + (114714)*r^4 + (56592)*r^3 + (11664)*r^2) / den r := by simp [sol]
lemma sol43 (r : ℝ) : sol r 43 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (133074)*r^5 + (114714)*r^4 + (56592)*r^3 + (11664)*r^2) / den r := by simp [sol]
lemma sol46 (r : ℝ) : sol r 46 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (133074)*r^5 + (114714)*r^4 + (56592)*r^3 + (11664)*r^2) / den r := by simp [sol]
lemma sol51 (r : ℝ) : sol r 51 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (133074)*r^5 + (114714)*r^4 + (56592)*r^3 + (11664)*r^2) / den r := by simp [sol]
lemma sol53 (r : ℝ) : sol r 53 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (133074)*r^5 + (114714)*r^4 + (56592)*r^3 + (11664)*r^2) / den r := by simp [sol]
lemma sol31 (r : ℝ) : sol r 31 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (138204)*r^5 + (136233)*r^4 + (89865)*r^3 + (34830)*r^2 + (5832)*r^1) / den r := by simp [sol]
lemma sol47 (r : ℝ) : sol r 47 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (138204)*r^5 + (136233)*r^4 + (89865)*r^3 + (34830)*r^2 + (5832)*r^1) / den r := by simp [sol]
lemma sol55 (r : ℝ) : sol r 55 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (138204)*r^5 + (136233)*r^4 + (89865)*r^3 + (34830)*r^2 + (5832)*r^1) / den r := by simp [sol]
lemma sol59 (r : ℝ) : sol r 59 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (138204)*r^5 + (136233)*r^4 + (89865)*r^3 + (34830)*r^2 + (5832)*r^1) / den r := by simp [sol]
lemma sol61 (r : ℝ) : sol r 61 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (138204)*r^5 + (136233)*r^4 + (89865)*r^3 + (34830)*r^2 + (5832)*r^1) / den r := by simp [sol]
lemma sol62 (r : ℝ) : sol r 62 = ((1944)*r^9 + (14202)*r^8 + (47703)*r^7 + (98299)*r^6 + (138204)*r^5 + (136233)*r^4 + (89865)*r^3 + (34830)*r^2 + (5832)*r^1) / den r := by simp [sol]
set_option maxHeartbeats 8000000 in
/-- The first-step equations do have a solution, so the theorems are not vacuous. -/
theorem exists_fixation {r : ℝ} (hr : 0 < r) : IsFixation r (sol r) := by
  have hd : 0 < den r := by unfold den; positivity
  refine ⟨by simp [sol], by simp [sol], ?_⟩
  intro s h1 h2
  have s0 : sol r 0 = 0 := by simp [sol]
  have s63 : sol r 63 = den r / den r := by rw [div_self hd.ne']; simp [sol]
  interval_cases s
  · rw [mv1]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [s0, sol1, sol3, sol5, sol9]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv2]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [s0, sol2, sol3, sol6, sol18]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv3]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol1, sol2, sol3, sol7, sol11, sol19]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv4]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [s0, sol4, sol5, sol6, sol36]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv5]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol1, sol4, sol5, sol7, sol13, sol37]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv6]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol2, sol4, sol6, sol7, sol22, sol38]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv7]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol3, sol5, sol6, sol7, sol15, sol23, sol39]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv8]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [s0, sol8, sol9, sol24, sol40]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv9]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol1, sol8, sol9, sol11, sol13, sol25, sol41]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv10]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol2, sol8, sol10, sol11, sol14, sol26, sol42]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv11]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol3, sol9, sol10, sol11, sol15, sol27, sol43]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv12]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol4, sol8, sol12, sol13, sol14, sol28, sol44]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv13]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol5, sol9, sol12, sol13, sol15, sol29, sol45]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv14]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol6, sol10, sol12, sol14, sol15, sol30, sol46]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv15]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol7, sol11, sol13, sol15, sol31, sol47]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv16]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [s0, sol16, sol18, sol24, sol48]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv17]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol1, sol16, sol17, sol19, sol21, sol25, sol49]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv18]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol2, sol16, sol18, sol19, sol22, sol26, sol50]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv19]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol3, sol17, sol18, sol19, sol23, sol27, sol51]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv20]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol4, sol16, sol20, sol21, sol22, sol28, sol52]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv21]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol5, sol17, sol20, sol21, sol23, sol29, sol53]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv22]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol6, sol18, sol20, sol22, sol23, sol30, sol54]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv23]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol7, sol19, sol22, sol23, sol31, sol55]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv24]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol8, sol16, sol24, sol25, sol26, sol56]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv25]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol9, sol17, sol24, sol25, sol27, sol29, sol57]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv26]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol10, sol18, sol24, sol26, sol27, sol30, sol58]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv27]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol11, sol19, sol25, sol26, sol27, sol31, sol59]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv28]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol12, sol20, sol24, sol28, sol29, sol30, sol60]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv29]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol13, sol21, sol25, sol28, sol29, sol31, sol61]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv30]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol14, sol22, sol26, sol28, sol30, sol31, sol62]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv31]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol15, sol23, sol27, sol31, s63]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv32]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [s0, sol32, sol36, sol40, sol48]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv33]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol1, sol32, sol33, sol35, sol37, sol41, sol49]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv34]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol2, sol32, sol34, sol35, sol38, sol42, sol50]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv35]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol3, sol33, sol34, sol35, sol39, sol43, sol51]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv36]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol4, sol32, sol36, sol37, sol38, sol44, sol52]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv37]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol5, sol33, sol36, sol37, sol39, sol45, sol53]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv38]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol6, sol34, sol36, sol38, sol39, sol46, sol54]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv39]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol7, sol37, sol38, sol39, sol47, sol55]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv40]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol8, sol32, sol40, sol41, sol44, sol56]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv41]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol9, sol33, sol40, sol41, sol43, sol45, sol57]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv42]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol10, sol34, sol40, sol42, sol43, sol46, sol58]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv43]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol11, sol35, sol41, sol42, sol43, sol47, sol59]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv44]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol12, sol36, sol40, sol44, sol45, sol46, sol60]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv45]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol13, sol37, sol41, sol44, sol45, sol47, sol61]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv46]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol14, sol38, sol42, sol44, sol46, sol47, sol62]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv47]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol15, sol39, sol45, sol47, s63]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv48]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol16, sol32, sol48, sol50, sol52, sol56]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv49]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol17, sol33, sol48, sol49, sol51, sol53, sol57]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv50]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol18, sol34, sol48, sol50, sol51, sol54, sol58]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv51]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol19, sol35, sol49, sol50, sol51, sol55, sol59]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv52]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol20, sol36, sol48, sol52, sol53, sol54, sol60]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv53]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol21, sol37, sol49, sol52, sol53, sol55, sol61]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv54]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol22, sol38, sol50, sol52, sol54, sol55, sol62]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv55]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol23, sol39, sol54, sol55, s63]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv56]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol24, sol40, sol48, sol56, sol57, sol58, sol60]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv57]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol25, sol41, sol56, sol57, sol59, sol61]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv58]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol26, sol50, sol56, sol58, sol59, sol62]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv59]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol27, sol57, sol58, sol59, s63]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv60]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol44, sol52, sol56, sol60, sol61, sol62]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv61]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol45, sol57, sol60, sol61, s63]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring
  · rw [mv62]; simp only [List.map, List.sum_cons, List.sum_nil, fit, List.length, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
    rw [sol54, sol58, sol60, sol62, s63]
    generalize hD : den r = d at *
    field_simp
    try rw [← hD]
    try unfold den
    ring

end Replacers

/-! ## The Markov chain and fixation as absorption -/

namespace Replacers
open Finset Filter Topology

/-- The resident/invader neighbours of opposite type: for parent `u` in state `s`, the list of
neighbours `v` of `u` whose type differs from that of `u`. -/
def opp (s u : ℕ) : List ℕ :=
  (List.range 6).filter fun v => adj u v && (s.testBit v != s.testBit u)

/-- Total fitness in state `s`. -/
noncomputable def W (r : ℝ) (s : ℕ) : ℝ := ((List.range 6).map fun u => fit r (s.testBit u)).sum

/-- **The Markov chain.** One step from state `s` to state `t`: a parent `u` is chosen with
probability `fit(u) / W(s)`; its offspring replaces a uniformly chosen neighbour `v` of the
opposite type (state `s` becomes `s xor 2^v`, i.e. `v` changes type); if there is no such
neighbour, the state does not change. -/
noncomputable def P (r : ℝ) (s t : ℕ) : ℝ :=
  ((List.range 6).map fun u => fit r (s.testBit u) / W r s *
    (if opp s u = [] then (if t = s then 1 else 0)
     else ((opp s u).map fun v => if t = s ^^^ 2 ^ v then (1 : ℝ) else 0).sum / (opp s u).length)).sum

/-- `Pn r n s t`: probability that the chain started in `s` is in `t` after `n` steps
(the `n`-step transition probabilities, by first-step decomposition). -/
noncomputable def Pn (r : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, s, t => if s = t then 1 else 0
  | n + 1, s, t => ∑ u ∈ range 64, P r s u * Pn r n u t

/-- **Fixation probability**: the probability that the chain started in `s` is absorbed in the
all-invader state 63, i.e. the limit (= supremum) over `n` of the probability of being in state 63
at time `n` (state 63 is absorbing, see `tendsto_fixProb`). -/
noncomputable def fixProb (r : ℝ) (s : ℕ) : ℝ := ⨆ n, Pn r n s 63

lemma fit_pos {r : ℝ} (hr : 0 < r) (b : Bool) : 0 < fit r b := by
  unfold fit; split_ifs <;> linarith

lemma W_pos {r : ℝ} (hr : 0 < r) (s : ℕ) : 0 < W r s := by
  unfold W; simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  have := fun b => fit_pos hr b
  linarith [this (s.testBit 0), this (s.testBit 1), this (s.testBit 2), this (s.testBit 3),
    this (s.testBit 4), this (s.testBit 5)]

lemma xor_lt {s v : ℕ} (hs : s < 64) (hv : v < 6) : s ^^^ 2 ^ v < 64 := by
  have h2 : 2 ^ v < 2 ^ 6 := Nat.pow_lt_pow_right (by norm_num) hv
  exact Nat.xor_lt_two_pow (n := 6) hs h2

lemma mem_opp {s u v : ℕ} (h : v ∈ opp s u) : v < 6 := by
  unfold opp at h; exact List.mem_range.1 (List.mem_filter.1 h).1

/-- Summing an indicator list against `x` over all 64 states. -/
lemma sum_ind (l : List ℕ) (hl : ∀ a ∈ l, a < 64) (x : ℕ → ℝ) :
    ∑ t ∈ range 64, (l.map fun a => if t = a then (1 : ℝ) else 0).sum * x t = (l.map x).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [ih fun b hb => hl b (List.mem_cons_of_mem _ hb), sum_ite_eq' (range 64) a x,
      if_pos (mem_range.2 (hl a (List.mem_cons_self ..)))]

lemma lsum (f : ℕ → ℝ) : ((List.range 6).map f).sum = ∑ i ∈ range 6, f i := rfl

/-- The expected value of `x` after one step. -/
lemma sum_P_mul (r : ℝ) {s : ℕ} (hs : s < 64) (x : ℕ → ℝ) :
    ∑ t ∈ range 64, P r s t * x t =
      ((List.range 6).map fun u => fit r (s.testBit u) / W r s *
        (if opp s u = [] then x s else (((opp s u).map fun v => s ^^^ 2 ^ v).map x).sum / (opp s u).length)).sum := by
  simp only [P, lsum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  split_ifs with h
  · simp only [ite_mul, one_mul, zero_mul]; rw [sum_ite_eq' (range 64) s x, if_pos (mem_range.2 hs)]
  · simp_rw [div_mul_eq_mul_div, ← sum_div]
    congr 1
    have := sum_ind ((opp s u).map fun v => s ^^^ 2 ^ v) ?_ x
    · simpa [List.map_map, Function.comp_def] using this
    · intro a ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha; exact xor_lt hs (mem_opp hv)

lemma sum_P (r : ℝ) (hr : 0 < r) {s : ℕ} (hs : s < 64) : ∑ t ∈ range 64, P r s t = 1 := by
  have := sum_P_mul r hs (fun _ => 1)
  simp only [mul_one, List.map_map] at this
  rw [this]
  have h1 : ∀ u, (if opp s u = [] then (1 : ℝ) else ((opp s u).map fun _ => (1 : ℝ)).sum / (opp s u).length) = 1 := by
    intro u; split_ifs with h
    · rfl
    · rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, div_self]
      exact_mod_cast (List.length_pos_iff.2 h).ne'
  simp only [Function.comp_def, h1, mul_one, lsum, ← sum_div]
  rw [div_eq_one_iff_eq (W_pos hr s).ne']; rfl

lemma P_nonneg {r : ℝ} (hr : 0 < r) (s t : ℕ) : 0 ≤ P r s t := by
  unfold P; rw [lsum]
  refine sum_nonneg fun u _ => mul_nonneg (div_nonneg (fit_pos hr _).le (W_pos hr s).le) ?_
  split_ifs
  · norm_num
  · norm_num
  · exact div_nonneg (List.sum_nonneg fun a ha => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha; split_ifs <;> norm_num) (Nat.cast_nonneg _)

lemma Pn_nonneg {r : ℝ} (hr : 0 < r) : ∀ n s t, 0 ≤ Pn r n s t
  | 0, s, t => by simp only [Pn]; split_ifs <;> norm_num
  | n + 1, s, t => sum_nonneg fun u _ => mul_nonneg (P_nonneg hr s u) (Pn_nonneg hr n u t)

lemma Pn_le_one {r : ℝ} (hr : 0 < r) : ∀ n s t, s < 64 → Pn r n s t ≤ 1
  | 0, s, t, _ => by simp only [Pn]; split_ifs <;> norm_num
  | n + 1, s, t, hs => by
    calc Pn r (n + 1) s t = ∑ u ∈ range 64, P r s u * Pn r n u t := rfl
      _ ≤ ∑ u ∈ range 64, P r s u * 1 := sum_le_sum fun u hu =>
          mul_le_mul_of_nonneg_left (Pn_le_one hr n u t (mem_range.1 hu)) (P_nonneg hr s u)
      _ = 1 := by simp only [mul_one]; exact sum_P r hr hs

/-- No move is possible in the two absorbing states. -/
lemma opp_0 (u : ℕ) (hu : u < 6) : opp 0 u = [] := by
  interval_cases u <;> decide
lemma opp_63 (u : ℕ) (hu : u < 6) : opp 63 u = [] := by
  interval_cases u <;> decide

lemma P_absorb (r : ℝ) (hr : 0 < r) {s : ℕ} (hs : ∀ u < 6, opp s u = []) (t : ℕ) :
    P r s t = if t = s then 1 else 0 := by
  unfold P; rw [lsum]
  rw [sum_congr rfl fun u hu => by rw [if_pos (hs u (mem_range.1 hu))]]
  rw [← sum_mul, ← sum_div]
  have : ∑ i ∈ range 6, fit r (s.testBit i) = W r s := rfl
  rw [this, div_self (W_pos hr s).ne', one_mul]

lemma Pn_absorb (r : ℝ) (hr : 0 < r) {s : ℕ} (hs64 : s < 64) (hs : ∀ u < 6, opp s u = []) :
    ∀ n, Pn r n s 63 = if s = 63 then 1 else 0
  | 0 => rfl
  | n + 1 => by
    simp only [Pn, P_absorb r hr hs, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq' (range 64) s, if_pos (mem_range.2 hs64), Pn_absorb r hr hs64 hs n]

lemma Pn_mono (r : ℝ) (hr : 0 < r) : ∀ n s, s < 64 → Pn r n s 63 ≤ Pn r (n + 1) s 63
  | 0, s, hs => by
    by_cases h : s = 63
    · subst h; rw [Pn_absorb r hr (by norm_num) opp_63, Pn_absorb r hr (by norm_num) opp_63]
    · simp only [Pn, if_neg h]; exact sum_nonneg fun u _ => mul_nonneg (P_nonneg hr _ _) (by split_ifs <;> norm_num)
  | n + 1, s, hs => sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_left (Pn_mono r hr n u (mem_range.1 hu)) (P_nonneg hr s u)

/-- The probability of being in state 63 at time `n` increases to the fixation probability. -/
lemma tendsto_fixProb {r : ℝ} (hr : 0 < r) {s : ℕ} (hs : s < 64) :
    Tendsto (fun n => Pn r n s 63) atTop (𝓝 (fixProb r s)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => Pn_mono r hr n s hs)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact Pn_le_one hr n s 63 hs⟩

/-- First-step equation for the fixation probability. -/
lemma fixProb_step {r : ℝ} (hr : 0 < r) {s : ℕ} (hs : s < 64) :
    fixProb r s = ∑ t ∈ range 64, P r s t * fixProb r t := by
  have h1 := (tendsto_fixProb hr hs).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => ∑ t ∈ range 64, P r s t * Pn r n t 63) atTop
      (𝓝 (∑ t ∈ range 64, P r s t * fixProb r t)) :=
    tendsto_finsetSum _ fun t ht => (tendsto_fixProb hr (mem_range.1 ht)).const_mul _
  exact tendsto_nhds_unique h1 h2

lemma moves_eq (s : ℕ) : moves s = (List.range 6).map fun u => (s.testBit u, (opp s u).map fun v => s ^^^ 2 ^ v) := rfl

/-- **The fixation probabilities of the chain satisfy the equations used above.** -/
theorem isFixation_fixProb {r : ℝ} (hr : 0 < r) : IsFixation r (fixProb r) := by
  refine ⟨?_, ?_, fun s hs0 hs63 => ?_⟩
  · have := tendsto_fixProb hr (s := 0) (by norm_num)
    simp_rw [Pn_absorb r hr (by norm_num) opp_0] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  · have := tendsto_fixProb hr (s := 63) (by norm_num)
    simp_rw [Pn_absorb r hr (by norm_num) opp_63] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  · refine (fixProb_step hr (by omega)).trans ?_
    rw [sum_P_mul r (by omega), moves_eq]
    simp only [List.map_map, Function.comp_def, List.map_eq_nil_iff, List.length_map]
    rfl

/-- The answer, for the fixation probability of the process itself. -/
theorem counterexample_process {r : ℝ} (hr : 0 < r) (h150 : r ≤ 1/150) :
    baseline r < rho (fixProb r) :=
  counterexample hr h150 (isFixation_fixProb hr)

theorem rho_formula_process {r : ℝ} (hr : 0 < r) : rho (fixProb r) = num r / den r :=
  rho_formula hr (isFixation_fixProb hr)

theorem beats_baseline_iff_process {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    baseline r < rho (fixProb r) ↔
      3888*r^7 + 20628*r^6 + 46050*r^5 + 58562*r^4 + 46050*r^3 + 20601*r^2 + 3824*r < 27 :=
  beats_baseline_iff hr hr1 (isFixation_fixProb hr)

end Replacers

#print axioms Replacers.beats_baseline_iff
#print axioms Replacers.counterexample
#print axioms Replacers.exists_fixation
#print axioms Replacers.isFixation_fixProb
#print axioms Replacers.counterexample_process
#print axioms Replacers.rho_formula_process
#print axioms Replacers.beats_baseline_iff_process
