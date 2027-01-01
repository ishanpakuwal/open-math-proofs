import Mathlib

/-!
# One-versus-one jump Schelling game: an improving response cycle on regular graphs

Echzell et al., *Convergence and hardness of strategic Schelling segregation* (WINE 2019,
arXiv 1907.07513), ask whether improving response dynamics always converge for the 1-1-JSG on
Δ-regular graphs with τ ∈ (1/Δ, 2/Δ). We give a 6-step improving response cycle on a 4-regular
graph (9 vertices) and on a 5-regular graph (18 vertices), valid for every τ ∈ (1/3, 1).
-/

namespace JSG11

/-- A placement: each vertex is empty (`none`) or holds an agent of type `some t`. -/
abbrev Pl (n : ℕ) := Fin n → Option (Fin 3)

/-- number of neighbours of `v` holding an agent of type `t` -/
def cnt {n : ℕ} (adj : Fin n → Fin n → Bool) (p : Pl n) (v : Fin n) (t : Fin 3) : ℕ :=
  (Finset.univ.filter fun u => adj v u = true ∧ p u = some t).card

/-- largest number of neighbours of one type other than `t` -/
def maxOther {n : ℕ} (adj : Fin n → Fin n → Bool) (p : Pl n) (v : Fin n) (t : Fin 3) : ℕ :=
  (Finset.univ.filter fun s => s ≠ t).sup fun s => cnt adj p v s

/-- cost in the one-versus-one game: `τ` if there are no neighbouring agents of the own type or
of the largest other type (isolated), else `max 0 (τ - own/(own + largest other))`. -/
noncomputable def cost {n : ℕ} (adj : Fin n → Fin n → Bool) (τ : ℝ) (p : Pl n) (v : Fin n)
    (t : Fin 3) : ℝ :=
  let a := cnt adj p v t
  let b := maxOther adj p v t
  if a + b = 0 then τ else max 0 (τ - (a : ℝ) / ((a : ℝ) + b))

/-- the placement after the agent at `u` jumps to `w` -/
def jump {n : ℕ} (p : Pl n) (u w : Fin n) : Pl n :=
  fun x => if x = w then p u else if x = u then none else p x

/-- an improving jump: `u` holds an agent, `w` is empty, and the agent's cost strictly drops -/
def Improving {n : ℕ} (adj : Fin n → Fin n → Bool) (τ : ℝ) (p : Pl n) (u w : Fin n) : Prop :=
  ∃ t, p u = some t ∧ p w = none ∧ u ≠ w ∧
    cost adj τ (jump p u w) w t < cost adj τ p u t

lemma improving_of_counts {n : ℕ} (adj : Fin n → Fin n → Bool) (τ : ℝ) (hτ : 1/3 < τ)
    (p : Pl n) (u w : Fin n) (t : Fin 3) (hu : p u = some t) (hw : p w = none) (huw : u ≠ w)
    (h1 : cnt adj p u t = 1) (h2 : maxOther adj p u t = 2)
    (h3 : cnt adj (jump p u w) w t = 1) (h4 : maxOther adj (jump p u w) w t = 1) :
    Improving adj τ p u w := by
  refine ⟨t, hu, hw, huw, ?_⟩
  unfold cost
  simp only [h1, h2, h3, h4]
  norm_num
  first | linarith | (constructor <;> linarith)

/-! ## The 4-regular graph on 9 vertices -/

def E4 : List (ℕ × ℕ) := [(0,3),(0,4),(0,6),(0,7),(1,3),(1,5),(1,6),(1,8),(2,4),(2,5),(2,7),
  (2,8),(3,6),(3,7),(4,6),(4,8),(5,7),(5,8)]

def adj4 (a b : Fin 9) : Bool := E4.contains (a.val, b.val) || E4.contains (b.val, a.val)

lemma adj4_symm (a b : Fin 9) : adj4 a b = adj4 b a := by revert a b; decide
lemma adj4_irrefl (a : Fin 9) : adj4 a a = false := by revert a; decide
lemma adj4_regular (a : Fin 9) : (Finset.univ.filter fun b => adj4 a b = true).card = 4 := by
  revert a; decide

/-- type codes: 0, 1, 2 agents, 3 empty -/
def mk (l : List ℕ) (n : ℕ) : Pl n := fun v =>
  match l.getD v.val 3 with
  | 0 => some 0 | 1 => some 1 | 2 => some 2 | _ => none

def P0 : Pl 9 := mk [2,1,3,1,0,3,3,2,0] 9

/-- the six jumps of the cycle -/
def moves : List (Fin 9 × Fin 9) := [(3,5),(8,6),(0,2),(5,3),(6,8),(2,0)]

def run {n : ℕ} (p : Pl n) : List (Fin n × Fin n) → Pl n
  | [] => p
  | (u, w) :: l => run (jump p u w) l

lemma cycle_closes : run P0 moves = P0 := by funext v; revert v; decide

/-- the placement before step `i` -/
def stage (i : ℕ) : Pl 9 := run P0 (moves.take i)

lemma counts4 : ∀ i : Fin 6,
    let uw := moves.get ⟨i.val, by simp [moves]⟩
    let p := stage i.val
    ∃ t, p uw.1 = some t ∧ p uw.2 = none ∧ uw.1 ≠ uw.2 ∧
      cnt adj4 p uw.1 t = 1 ∧ maxOther adj4 p uw.1 t = 2 ∧
      cnt adj4 (jump p uw.1 uw.2) uw.2 t = 1 ∧ maxOther adj4 (jump p uw.1 uw.2) uw.2 t = 1 := by
  decide

/-- **Main theorem (degree 4).** For every τ ∈ (1/3, 1), the six jumps form an improving
response cycle of the one-versus-one jump Schelling game on a 4-regular graph. -/
theorem irc4 (τ : ℝ) (hτ : 1/3 < τ) :
    (∀ i : Fin 6, Improving adj4 τ (stage i.val) (moves.get ⟨i.val, by simp [moves]⟩).1
      (moves.get ⟨i.val, by simp [moves]⟩).2) ∧
    stage 6 = P0 ∧ (∀ i : Fin 6, stage (i.val + 1) =
      jump (stage i.val) (moves.get ⟨i.val, by simp [moves]⟩).1
        (moves.get ⟨i.val, by simp [moves]⟩).2) := by
  refine ⟨fun i => ?_, cycle_closes, fun i => ?_⟩
  · obtain ⟨t, h1, h2, h3, h4, h5, h6, h7⟩ := counts4 i
    exact improving_of_counts adj4 τ hτ _ _ _ t h1 h2 h3 h4 h5 h6 h7
  · revert i; decide

/-! ## A 5-regular graph on 18 vertices: two copies of the 4-regular graph joined by a perfect
matching; only the first copy is occupied, so all counts are as before. -/

def adj5 (a b : Fin 18) : Bool :=
  (a.val < 9 && b.val < 9 && (E4.contains (a.val, b.val) || E4.contains (b.val, a.val))) ||
  (9 ≤ a.val && 9 ≤ b.val &&
    (E4.contains (a.val - 9, b.val - 9) || E4.contains (b.val - 9, a.val - 9))) ||
  (a.val + 9 == b.val) || (b.val + 9 == a.val)

lemma adj5_symm (a b : Fin 18) : adj5 a b = adj5 b a := by revert a b; decide
lemma adj5_irrefl (a : Fin 18) : adj5 a a = false := by revert a; decide
lemma adj5_regular (a : Fin 18) : (Finset.univ.filter fun b => adj5 a b = true).card = 5 := by
  revert a; decide

def Q0 : Pl 18 := mk [2,1,3,1,0,3,3,2,0] 18

def moves5 : List (Fin 18 × Fin 18) := [(3,5),(8,6),(0,2),(5,3),(6,8),(2,0)]

lemma cycle_closes5 : run Q0 moves5 = Q0 := by funext v; revert v; decide

def stage5 (i : ℕ) : Pl 18 := run Q0 (moves5.take i)

lemma counts5 : ∀ i : Fin 6,
    let uw := moves5.get ⟨i.val, by simp [moves5]⟩
    let p := stage5 i.val
    ∃ t, p uw.1 = some t ∧ p uw.2 = none ∧ uw.1 ≠ uw.2 ∧
      cnt adj5 p uw.1 t = 1 ∧ maxOther adj5 p uw.1 t = 2 ∧
      cnt adj5 (jump p uw.1 uw.2) uw.2 t = 1 ∧ maxOther adj5 (jump p uw.1 uw.2) uw.2 t = 1 := by
  decide

/-- **Main theorem (degree 5).** For every τ ∈ (1/3, 1), an improving response cycle of the
one-versus-one jump Schelling game on a 5-regular graph. -/
theorem irc5 (τ : ℝ) (hτ : 1/3 < τ) :
    (∀ i : Fin 6, Improving adj5 τ (stage5 i.val) (moves5.get ⟨i.val, by simp [moves5]⟩).1
      (moves5.get ⟨i.val, by simp [moves5]⟩).2) ∧
    stage5 6 = Q0 ∧ (∀ i : Fin 6, stage5 (i.val + 1) =
      jump (stage5 i.val) (moves5.get ⟨i.val, by simp [moves5]⟩).1
        (moves5.get ⟨i.val, by simp [moves5]⟩).2) := by
  refine ⟨fun i => ?_, cycle_closes5, fun i => ?_⟩
  · obtain ⟨t, h1, h2, h3, h4, h5, h6, h7⟩ := counts5 i
    exact improving_of_counts adj5 τ hτ _ _ _ t h1 h2 h3 h4 h5 h6 h7
  · revert i; decide



/-! ## Every degree Δ ≥ 4: a cycle for all τ > 1/(Δ-1)

Base graph `G s` (with `s = Δ - 4`): the 9-vertex graph plus, for each of the three movers,
`s` extra stationary agents of the mover's "other" type, adjacent to both positions of that
mover. Vertices of the base graph: `Sum (Fin 9) (Fin 3 × Fin s)`. -/

/-- type of the extra agents in group `j` -/
def exTy : Fin 3 → Fin 3 := ![1, 2, 0]

/-- group `j` of extra agents is adjacent to these two core vertices -/
def inPair (j : Fin 3) (v : Fin 9) : Bool :=
  match j with
  | 0 => v == 8 || v == 6
  | 1 => v == 3 || v == 5
  | 2 => v == 0 || v == 2

abbrev V (s : ℕ) := Sum (Fin 9) (Fin 3 × Fin s)

def adjG (s : ℕ) : V s → V s → Bool
  | .inl a, .inl b => adj4 a b
  | .inl a, .inr (j, _) => inPair j a
  | .inr (j, _), .inl b => inPair j b
  | .inr _, .inr _ => false

lemma adjG_symm (s : ℕ) (a b : V s) : adjG s a b = adjG s b a := by
  rcases a with a | ⟨j, i⟩ <;> rcases b with b | ⟨k, l⟩ <;> simp [adjG, adj4_symm]

lemma adjG_irrefl (s : ℕ) (a : V s) : adjG s a a = false := by
  rcases a with a | ⟨j, i⟩ <;> simp [adjG, adj4_irrefl]

/-- placement on the base graph: core as given, extra agents fixed -/
def plG (s : ℕ) (p : Pl 9) : V s → Option (Fin 3)
  | .inl a => p a
  | .inr (j, _) => some (exTy j)

/-- a jump on any vertex type -/
def jumpV {W : Type*} [DecidableEq W] (p : W → Option (Fin 3)) (u w : W) : W → Option (Fin 3) :=
  fun x => if x = w then p u else if x = u then none else p x

/-- jumps act on the core only -/
lemma plG_jump (s : ℕ) (p : Pl 9) (u w : Fin 9) :
    plG s (jump p u w) = jumpV (plG s p) (Sum.inl u) (Sum.inl w) := by
  funext x
  rcases x with a | ⟨j, i⟩
  · simp [plG, jump, jumpV]
  · simp [plG, jump, jumpV]

/-- number of extra groups adjacent to core vertex `c` with type `t` -/
def Ex (c : Fin 9) (t : Fin 3) : ℕ := (Finset.univ.filter fun j => inPair j c = true ∧ exTy j = t).card

/-- general neighbour count on any graph (same as `cnt`, for any finite vertex type) -/
def cntV {W : Type*} [Fintype W] [DecidableEq W] (adj : W → W → Bool) (p : W → Option (Fin 3))
    (v : W) (t : Fin 3) : ℕ :=
  (Finset.univ.filter fun u => adj v u = true ∧ p u = some t).card

lemma cntV_G (s : ℕ) (p : Pl 9) (c : Fin 9) (t : Fin 3) :
    cntV (adjG s) (plG s p) (.inl c) t = cnt adj4 p c t + s * Ex c t := by
  unfold cntV cnt Ex
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [adjG, plG, Option.some.injEq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- cost with the largest other group written out: for type `t`, the two other types are
`t + 1` and `t + 2`. -/
noncomputable def costV {W : Type*} [Fintype W] [DecidableEq W] (adj : W → W → Bool) (τ : ℝ)
    (p : W → Option (Fin 3)) (v : W) (t : Fin 3) : ℝ :=
  let a := cntV adj p v t
  let b := max (cntV adj p v (t + 1)) (cntV adj p v (t + 2))
  if a + b = 0 then τ else max 0 (τ - (a : ℝ) / ((a : ℝ) + b))

def ImprovingV {W : Type*} [Fintype W] [DecidableEq W] (adj : W → W → Bool) (τ : ℝ)
    (p : W → Option (Fin 3)) (u w : W) : Prop :=
  ∃ t, p u = some t ∧ p w = none ∧ u ≠ w ∧ costV adj τ (jumpV p u w) w t < costV adj τ p u t

/-- core data of the six moves: counts on the 9-vertex graph and extra-group incidences -/
lemma core_data : ∀ i : Fin 6,
    let uw := moves.get ⟨i.val, by simp [moves]⟩
    let p := stage i.val
    ∃ t, p uw.1 = some t ∧ p uw.2 = none ∧ uw.1 ≠ uw.2 ∧
      cnt adj4 p uw.1 t = 1 ∧ Ex uw.1 t = 0 ∧
      cnt adj4 (jump p uw.1 uw.2) uw.2 t = 1 ∧ Ex uw.2 t = 0 ∧
      ((cnt adj4 p uw.1 (t+1) = 2 ∧ Ex uw.1 (t+1) = 1 ∧ cnt adj4 p uw.1 (t+2) = 0 ∧
          Ex uw.1 (t+2) = 0 ∧
        cnt adj4 (jump p uw.1 uw.2) uw.2 (t+1) = 1 ∧ Ex uw.2 (t+1) = 1 ∧
        cnt adj4 (jump p uw.1 uw.2) uw.2 (t+2) = 1 ∧ Ex uw.2 (t+2) = 0) ∨
       (cnt adj4 p uw.1 (t+2) = 2 ∧ Ex uw.1 (t+2) = 1 ∧ cnt adj4 p uw.1 (t+1) = 0 ∧
          Ex uw.1 (t+1) = 0 ∧
        cnt adj4 (jump p uw.1 uw.2) uw.2 (t+2) = 1 ∧ Ex uw.2 (t+2) = 1 ∧
        cnt adj4 (jump p uw.1 uw.2) uw.2 (t+1) = 1 ∧ Ex uw.2 (t+1) = 0)) := by
  decide

lemma cost_drop (s : ℕ) (τ : ℝ) (hτ : 1 / ((s:ℝ) + 3) < τ) :
    max 0 (τ - (1:ℝ) / (1 + ((s:ℝ) + 1))) < max 0 (τ - (1:ℝ) / (1 + ((s:ℝ) + 2))) := by
  have h1 : (1:ℝ) / (1 + ((s:ℝ) + 2)) < 1 / (1 + ((s:ℝ) + 1)) := by
    apply one_div_lt_one_div_of_lt <;> [positivity; linarith]
  have h2 : (1:ℝ) / (1 + ((s:ℝ) + 2)) = 1 / ((s:ℝ) + 3) := by ring_nf
  rw [h2] at h1 ⊢
  rw [lt_max_iff]; right
  rw [max_lt_iff]; constructor
  · linarith
  · linarith

/-- **Main theorem (every Δ ≥ 4, on the base graph).** With `s = Δ - 4`, for every
τ > 1/(Δ-1) = 1/(s+3), each of the six jumps strictly lowers the mover's cost in the base graph
`G s`, and the six jumps return to the start placement. Every vertex of `G s` has degree at most
`s + 4 = Δ`. -/
theorem irc_general (s : ℕ) (τ : ℝ) (hτ : 1 / ((s:ℝ) + 3) < τ) :
    (∀ i : Fin 6, ImprovingV (adjG s) τ (plG s (stage i.val))
      (.inl (moves.get ⟨i.val, by simp [moves]⟩).1) (.inl (moves.get ⟨i.val, by simp [moves]⟩).2)) ∧
    stage 6 = P0 := by
  refine ⟨fun i => ?_, cycle_closes⟩
  obtain ⟨t, hu, hw, hne, c1, e1, c2, e2, hrest⟩ := core_data i
  refine ⟨t, by simpa [plG] using hu, by simpa [plG] using hw, by simpa using hne, ?_⟩
  rw [← plG_jump]
  unfold costV
  simp only [cntV_G, c1, e1, c2, e2]
  rcases hrest with ⟨a1, b1, a2, b2, a3, b3, a4, b4⟩ | ⟨a1, b1, a2, b2, a3, b3, a4, b4⟩
  · simp only [a1, b1, a2, b2, a3, b3, a4, b4]
    have m1 : max (2 + s * 1) (0 + s * 0) = s + 2 := by omega
    have m2 : max (1 + s * 1) (1 + s * 0) = s + 1 := by omega
    rw [m1, m2]
    simp only [mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, false_and, if_false]
    push_cast
    exact cost_drop s τ hτ
  · simp only [a1, b1, a2, b2, a3, b3, a4, b4]
    have m1 : max (0 + s * 0) (2 + s * 1) = s + 2 := by omega
    have m2 : max (1 + s * 0) (1 + s * 1) = s + 1 := by omega
    rw [m1, m2]
    simp only [mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, false_and, if_false]
    push_cast
    exact cost_drop s τ hτ

/-! ## A Δ-regular host graph containing the base graph

Vertices `(b, i)` with `b` a base vertex and `i : Fin (s+3)` a copy index. Inside each copy: the
base graph. Across copies, only for the same base vertex `b`: an extra agent's vertex is joined
to all its other copies (degree `s+2`), a core vertex 1, 4 or 7 to all copies except itself and
its two cyclic neighbours (degree `s`), and the six positions have no cross edges. Only copy 0
is occupied. -/

def cross (s : ℕ) (b : V s) (i j : Fin (s+3)) : Bool :=
  match b with
  | .inr _ => i != j
  | .inl c => (c == 1 || c == 4 || c == 7) && i != j && j != i + 1 && i != j + 1

def adjH (s : ℕ) : V s × Fin (s+3) → V s × Fin (s+3) → Bool
  | (a, i), (b, j) => (i == j && adjG s a b) || (a == b && cross s a i j)

def plH (s : ℕ) (p : Pl 9) : V s × Fin (s+3) → Option (Fin 3)
  | (a, i) => if i = 0 then plG s p a else none

lemma plH_jump (s : ℕ) (p : Pl 9) (u w : Fin 9) :
    plH s (jump p u w) = jumpV (plH s p) (Sum.inl u, 0) (Sum.inl w, 0) := by
  funext ⟨x, i⟩
  by_cases hi : i = 0
  · subst hi; simp only [plH, if_true, plG_jump]; unfold jumpV; simp [plH]
  · simp only [plH, hi, if_false]; unfold jumpV; simp [hi, plH]

/-- occupied vertices are in copy 0, and there are no cross edges inside copy 0, so every
vertex of copy 0 sees exactly its base neighbours -/
lemma cntV_H (s : ℕ) (p : Pl 9) (c : V s) (t : Fin 3) :
    cntV (adjH s) (plH s p) (c, 0) t = cntV (adjG s) (plG s p) c t := by
  unfold cntV
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (0 : Fin (s+3))]
  · rcases c with c | ⟨j, i⟩ <;> simp [adjH, cross, plH]
  · intro j _ hj; simp [plH, hj]
  · simp

lemma costV_H (s : ℕ) (τ : ℝ) (p : Pl 9) (c : V s) (t : Fin 3) :
    costV (adjH s) τ (plH s p) (c, 0) t = costV (adjG s) τ (plG s p) c t := by
  unfold costV; simp only [cntV_H]


lemma cross_symm (s : ℕ) (b : V s) (i j : Fin (s+3)) : cross s b i j = cross s b j i := by
  rcases b with c | ⟨k, l⟩
  · simp only [cross]; rw [show (i != j) = (j != i) from bne_comm]
    cases h1 : (j != i + 1) <;> cases h2 : (i != j + 1) <;> simp
  · simp only [cross]; rw [bne_comm]

lemma adjH_symm (s : ℕ) (x y : V s × Fin (s+3)) : adjH s x y = adjH s y x := by
  obtain ⟨a, i⟩ := x; obtain ⟨b, j⟩ := y
  simp only [adjH]
  rw [adjG_symm s a b, cross_symm s a i j, Bool.beq_comm (a := i)]
  by_cases hab : a = b
  · subst hab; rfl
  · have h1 : (a == b) = false := by simpa using hab
    have h2 : (b == a) = false := by simpa using Ne.symm hab
    rw [h1, h2]; simp

lemma adjH_irrefl (s : ℕ) (x : V s × Fin (s+3)) : adjH s x x = false := by
  obtain ⟨a, i⟩ := x
  rcases a with a | ⟨k, l⟩ <;> simp [adjH, cross, adjG_irrefl]

lemma degG_inl (s : ℕ) (c : Fin 9) :
    (Finset.univ.filter fun u => adjG s (Sum.inl c) u = true).card =
      (Finset.univ.filter fun b => adj4 c b = true).card +
      s * (Finset.univ.filter fun j => inPair j c = true).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [adjG]
  split_ifs with h <;> simp [h]

lemma degG_inr (s : ℕ) (k : Fin 3) (l : Fin s) :
    (Finset.univ.filter fun u => adjG s (Sum.inr (k, l)) u = true).card = 2 := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [adjG, Bool.false_eq_true, if_false, Finset.sum_const_zero, add_zero]
  fin_cases k <;> rfl

lemma card_cyc (m : ℕ) [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    (Finset.univ.filter fun j : Fin m => i ≠ j ∧ j ≠ i + 1 ∧ i ≠ j + 1).card = m - 3 := by
  have hset : (Finset.univ.filter fun j : Fin m => i ≠ j ∧ j ≠ i + 1 ∧ i ≠ j + 1) =
      Finset.univ \ {i, i + 1, i - 1} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun h => h1 h.symm, h2, fun h => h3 (by rw [h]; simp)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun h => h1 h.symm, h2, fun h => h3 (by rw [h]; simp)⟩
  rw [hset, Finset.card_univ_sdiff, Fintype.card_fin]
  have hv1 : ((i + 1 : Fin m) : ℕ) = (i.val + 1) % m := by
    rw [Fin.val_add]; congr; simp [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hv2 : ((i - 1 : Fin m) : ℕ) = (i.val + (m - 1)) % m := by
    rw [Fin.sub_def]; simp [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]; ring_nf
  have hi := i.isLt
  have d1 : i ≠ i + 1 := by
    intro h; have := congrArg Fin.val h; rw [hv1] at this
    rcases Nat.lt_or_ge (i.val + 1) m with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at this; omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self] at this; omega
  have d2 : i ≠ i - 1 := by
    intro h; have := congrArg Fin.val h; rw [hv2] at this
    rcases Nat.lt_or_ge (i.val + (m-1)) m with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at this; omega
    · rw [show i.val + (m-1) = (i.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at this; omega
  have d3 : i + 1 ≠ i - 1 := by
    intro h; have := congrArg Fin.val h; rw [hv1, hv2] at this
    rcases Nat.lt_or_ge (i.val + 1) m with h' | h' <;>
      rcases Nat.lt_or_ge (i.val + (m-1)) m with h'' | h''
    · rw [Nat.mod_eq_of_lt h', Nat.mod_eq_of_lt h''] at this; omega
    · rw [Nat.mod_eq_of_lt h', show i.val + (m-1) = (i.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at this; omega
    · omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self, show i.val + (m-1) = (i.val - 1) + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega
  rw [Finset.card_insert_of_notMem (by simp [d1, d2]), Finset.card_insert_of_notMem (by simp [d3]),
    Finset.card_singleton]

lemma card_ne (m : ℕ) (i : Fin m) :
    (Finset.univ.filter fun j : Fin m => (i != j) = true).card = m - 1 := by
  have : (Finset.univ.filter fun j : Fin m => (i != j) = true) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, bne_iff_ne, ne_eq,
      and_true]
    exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- The host graph is `(s+4)`-regular, i.e. `Δ`-regular with `Δ = s + 4`. -/
theorem adjH_regular (s : ℕ) (x : V s × Fin (s+3)) :
    (Finset.univ.filter fun y => adjH s x y = true).card = s + 4 := by
  obtain ⟨b, i⟩ := x
  have key : ∀ a, (∑ j, if adjH s (b, i) (a, j) = true then 1 else 0 : ℕ) =
      (if adjG s b a = true then 1 else 0) +
      (if a = b then (Finset.univ.filter fun j => cross s b i j = true).card else 0) := by
    intro a
    by_cases hab : a = b
    · subst hab
      simp only [adjH, adjG_irrefl, Bool.and_false, Bool.false_or, beq_self_eq_true,
        Bool.true_and, if_true, zero_add, Bool.false_eq_true, if_false]
      rw [Finset.card_filter]
    · rw [← Finset.card_filter]
      have hba : (b == a) = false := by simpa using Ne.symm hab
      by_cases hX : adjG s b a = true
      · have : (Finset.univ.filter fun j => adjH s (b, i) (a, j) = true) = {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, adjH,
            hX, hba, Bool.and_true, Bool.false_and, Bool.or_false, beq_iff_eq]
          exact eq_comm
        rw [this]; simp [hX, hab]
      · have : (Finset.univ.filter fun j => adjH s (b, i) (a, j) = true) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, adjH,
            hba, Bool.false_and, Bool.or_false, iff_false]
          simp [hX]
        rw [this]; simp [hX, hab]
  have split : (Finset.univ.filter fun y => adjH s (b, i) y = true).card =
      (Finset.univ.filter fun a => adjG s b a = true).card +
      (Finset.univ.filter fun j => cross s b i j = true).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.card_filter]
  rw [split]
  rcases b with c | ⟨k, l⟩
  · rw [degG_inl, adj4_regular]
    by_cases hc : c = 1 ∨ c = 4 ∨ c = 7
    · have hp : (Finset.univ.filter fun j => inPair j c = true).card = 0 := by
        rcases hc with h | h | h <;> subst h <;> rfl
      have hcr : (Finset.univ.filter fun j => cross s (Sum.inl c) i j = true) =
          (Finset.univ.filter fun j : Fin (s+3) => i ≠ j ∧ j ≠ i + 1 ∧ i ≠ j + 1) := by
        ext j
        have hb : (c == 1 || c == 4 || c == 7) = true := by
          rcases hc with h | h | h <;> subst h <;> rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cross, hb, Bool.true_and,
          Bool.and_eq_true, bne_iff_ne, ne_eq]
        tauto
      rw [hp, hcr, card_cyc (s+3) (by omega)]
      omega
    · have hp : (Finset.univ.filter fun j => inPair j c = true).card = 1 := by
        clear key split
        push_neg at hc
        revert hc; revert c; decide
      have hcr : (Finset.univ.filter fun j => cross s (Sum.inl c) i j = true) = ∅ := by
        ext j
        have hb : (c == 1 || c == 4 || c == 7) = false := by
          clear key split hp
          push_neg at hc; revert hc; revert c; decide
        simp [cross, hb]
      rw [hp, hcr, Finset.card_empty]; omega
  · rw [degG_inr]
    have hcr : (Finset.univ.filter fun j => cross s (Sum.inr (k, l)) i j = true) =
        Finset.univ.filter (fun j : Fin (s+3) => (i != j) = true) := by
      ext j; simp [cross]
    rw [hcr, card_ne]; omega


/-- **Main theorem (every Δ ≥ 4).** Let `Δ = s + 4`. The host graph `adjH s` is simple and
`Δ`-regular, and for every τ > 1/(Δ-1) the six jumps below are improving jumps of the
one-versus-one jump Schelling game that return to the start placement. So improving response
dynamics are not guaranteed to converge on Δ-regular graphs for any τ ∈ (1/(Δ-1), 1). -/
theorem irc_regular (s : ℕ) (τ : ℝ) (hτ : 1 / ((s:ℝ) + 3) < τ) :
    (∀ x y, adjH s x y = adjH s y x) ∧ (∀ x, adjH s x x = false) ∧
    (∀ x, (Finset.univ.filter fun y => adjH s x y = true).card = s + 4) ∧
    (∀ i : Fin 6, ImprovingV (adjH s) τ (plH s (stage i.val))
      (Sum.inl (moves.get ⟨i.val, by simp [moves]⟩).1, 0)
      (Sum.inl (moves.get ⟨i.val, by simp [moves]⟩).2, 0)) ∧
    (∀ i : Fin 6, plH s (stage (i.val + 1)) =
      jumpV (plH s (stage i.val)) (Sum.inl (moves.get ⟨i.val, by simp [moves]⟩).1, 0)
        (Sum.inl (moves.get ⟨i.val, by simp [moves]⟩).2, 0)) ∧
    plH s (stage 6) = plH s P0 := by
  refine ⟨adjH_symm s, adjH_irrefl s, adjH_regular s, fun i => ?_, fun i => ?_, by rw [show stage 6 = P0 from cycle_closes]⟩
  · obtain ⟨t, hu, hw, hne, hc⟩ := (irc_general s τ hτ).1 i
    refine ⟨t, by simpa [plH] using hu, by simpa [plH] using hw, by simpa using hne, ?_⟩
    rw [← plH_jump, costV_H, costV_H, plG_jump]
    exact hc
  · rw [← plH_jump]
    congr 1
    revert i; decide


/-! ## Connectivity (the paper assumes a connected graph) -/

/-- the 9-vertex graph as a Mathlib simple graph -/
def G4 : SimpleGraph (Fin 9) where
  Adj a b := adj4 a b = true
  symm := ⟨fun a b h => by simpa [adj4_symm] using h⟩
  loopless := ⟨fun a h => by simp [adj4_irrefl] at h⟩

lemma G4_reach0 (c : Fin 9) : G4.Reachable 0 c := by
  have e : ∀ a b : Fin 9, adj4 a b = true → G4.Reachable a b := fun a b h => SimpleGraph.Adj.reachable h
  have r3 := e 0 3 (by decide); have r4 := e 0 4 (by decide); have r6 := e 0 6 (by decide)
  have r7 := e 0 7 (by decide); have r1 := r3.trans (e 3 1 (by decide))
  have r2 := r4.trans (e 4 2 (by decide)); have r5 := r1.trans (e 1 5 (by decide))
  have r8 := r1.trans (e 1 8 (by decide))
  fin_cases c
  exacts [SimpleGraph.Reachable.refl _, r1, r2, r3, r4, r5, r6, r7, r8]

/-- The 4-regular 9-vertex graph of `irc4` is connected. -/
theorem G4_connected : G4.Connected := by
  refine ⟨fun a b => (G4_reach0 a).symm.trans (G4_reach0 b)⟩

/-- the host graph as a Mathlib simple graph -/
def GH (s : ℕ) : SimpleGraph (V s × Fin (s+3)) where
  Adj x y := adjH s x y = true
  symm := ⟨fun x y h => by simpa [adjH_symm] using h⟩
  loopless := ⟨fun x h => by simp [adjH_irrefl] at h⟩

lemma GH_core (s : ℕ) (i : Fin (s+3)) (c : Fin 9) :
    (GH s).Reachable (Sum.inl 0, i) (Sum.inl c, i) := by
  have e : ∀ a b : Fin 9, adj4 a b = true → (GH s).Reachable (Sum.inl a, i) (Sum.inl b, i) :=
    fun a b h => SimpleGraph.Adj.reachable (by simp [GH, adjH, adjG, h])
  have r3 := e 0 3 (by decide); have r4 := e 0 4 (by decide); have r6 := e 0 6 (by decide)
  have r7 := e 0 7 (by decide); have r1 := r3.trans (e 3 1 (by decide))
  have r2 := r4.trans (e 4 2 (by decide)); have r5 := r1.trans (e 1 5 (by decide))
  have r8 := r1.trans (e 1 8 (by decide))
  fin_cases c
  exacts [SimpleGraph.Reachable.refl _, r1, r2, r3, r4, r5, r6, r7, r8]

lemma GH_reach (s : ℕ) (hs : 1 ≤ s) (x : V s × Fin (s+3)) :
    (GH s).Reachable (Sum.inl 0, 0) x := by
  -- every copy is joined to copy 0 through the extra agent (0, l0)
  have l0 : Fin s := ⟨0, hs⟩
  have copy : ∀ i : Fin (s+3), (GH s).Reachable (Sum.inl 0, 0) (Sum.inl 0, i) := by
    intro i
    by_cases hi : i = 0
    · subst hi; rfl
    · have a1 : (GH s).Reachable (Sum.inl 0, 0) (Sum.inr (0, l0), 0) :=
        (GH_core s 0 8).trans (SimpleGraph.Adj.reachable (by simp [GH, adjH, adjG, inPair]))
      have a2 : (GH s).Reachable (Sum.inr (0, l0), 0) (Sum.inr (0, l0), i) :=
        SimpleGraph.Adj.reachable (by simp [GH, adjH, cross, Ne.symm hi])
      have a3 : (GH s).Reachable (Sum.inr (0, l0), i) (Sum.inl 0, i) :=
        (SimpleGraph.Adj.reachable (by simp [GH, adjH, adjG, inPair])).trans (GH_core s i 8).symm
      exact a1.trans (a2.trans a3)
  obtain ⟨b, i⟩ := x
  rcases b with c | ⟨j, l⟩
  · exact (copy i).trans (GH_core s i c)
  · -- the extra agent (j, l) is adjacent to a core vertex of its pair
    have hp : ∃ p : Fin 9, inPair j p = true := by
      fin_cases j
      exacts [⟨8, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]
    obtain ⟨p, hp⟩ := hp
    exact ((copy i).trans (GH_core s i p)).trans
      (SimpleGraph.Adj.reachable (by simp [GH, adjH, adjG, hp]))

/-- For `s ≥ 1` (Δ ≥ 5) the host graph is connected; for Δ = 4 use `G4_connected` and `irc4`. -/
theorem GH_connected (s : ℕ) (hs : 1 ≤ s) : (GH s).Connected :=
  ⟨fun x y => (GH_reach s hs x).symm.trans (GH_reach s hs y)⟩

end JSG11

#print axioms JSG11.irc4
#print axioms JSG11.irc5
#print axioms JSG11.irc_general
#print axioms JSG11.irc_regular
#print axioms JSG11.GH_connected
#print axioms JSG11.G4_connected
