import Mathlib

set_option linter.unusedSectionVars false

namespace FlipFBD

/-! Oriented graphs given by a Boolean adjacency relation. -/
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simple oriented graph: no loops and no pair of opposite edges. -/
def Oriented (E : V → V → Bool) : Prop :=
  (∀ a, E a a = false) ∧ ∀ a b, E a b = true → E b a = false

/-- Flip the edge `(u, v)`: remove it and insert `(v, u)`. -/
def flip (E : V → V → Bool) (u v : V) (a b : V) : Bool :=
  if a = u ∧ b = v then false else if a = v ∧ b = u then true else E a b

/-- Number of directed 3-cycles, each counted once per starting vertex (three times). -/
def cyc (E : V → V → Bool) : ℕ :=
  ∑ t : V × V × V, if (E t.1 t.2.1 && E t.2.1 t.2.2 && E t.2.2 t.1) then 1 else 0

/-- Apply a list of flips in order. -/
def flips (E : V → V → Bool) : List (V × V) → (V → V → Bool)
  | [] => E
  | p :: L => flips (flip E p.1 p.2) L

/-- A flip sequence is legal if each step flips an edge that is present, and
the number of directed 3-cycles never goes up. -/
def MonotoneSeq (E : V → V → Bool) : List (V × V) → Prop
  | [] => True
  | p :: L => E p.1 p.2 = true ∧ cyc (flip E p.1 p.2) ≤ cyc E ∧ MonotoneSeq (flip E p.1 p.2) L

/-- If every flip of a present edge strictly increases the number of 3-cycles and
the graph has a 3-cycle, no legal monotone sequence reaches zero 3-cycles. -/
theorem no_monotone_of_local (E : V → V → Bool) (hpos : 0 < cyc E)
    (hloc : ∀ u v, E u v = true → cyc E < cyc (flip E u v)) :
    ∀ L, MonotoneSeq E L → cyc (flips E L) ≠ 0 := by
  intro L hL
  cases L with
  | nil => simp [flips]; omega
  | cons p L =>
    obtain ⟨h1, h2, -⟩ := hL
    have := hloc _ _ h1
    omega

/-- An edge is blocked if it has a detour of length two. -/
def Blocked (E : V → V → Bool) (a b : V) : Prop := ∃ c, E a c = true ∧ E c b = true

def NoThreeCycle (E : V → V → Bool) : Prop :=
  ∀ a b c, ¬ (E a b = true ∧ E b c = true ∧ E c a = true)

/-- Fully blocked digraph (FBD-graph) of Bom, Unger and Vogtenhuber. -/
def IsFBD (E : V → V → Bool) : Prop :=
  Oriented E ∧ NoThreeCycle E ∧ (∃ a b, E a b = true) ∧ ∀ a b, E a b = true → Blocked E a b

/-- In an FBD-graph every edge-flip creates a directed 3-cycle. -/
theorem flip_creates_cycle (E : V → V → Bool) (h : IsFBD E) (u v : V) (huv : E u v = true) :
    ∃ a b c, flip E u v a b = true ∧ flip E u v b c = true ∧ flip E u v c a = true := by
  obtain ⟨⟨hirr, has⟩, -, -, hbl⟩ := h
  obtain ⟨c, hc1, hc2⟩ := hbl u v huv
  have huv' : u ≠ v := by rintro rfl; simp [hirr] at huv
  have hcu : c ≠ u := by rintro rfl; simp [hirr] at hc1
  have hcv : c ≠ v := by rintro rfl; simp [hirr] at hc2
  refine ⟨v, u, c, ?_, ?_, ?_⟩
  · simp [flip, huv'.symm]
  · simp [flip, hcv, hc1]
  · simp [flip, hcu, hcv, hc2]

/-! Cayley digraphs on `ZMod m`. -/

def cay {m : ℕ} (S : Finset (ZMod m)) (a b : ZMod m) : Bool := decide (b - a ∈ S)

theorem flip_cay_translate {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (u v a b : ZMod m) :
    flip (cay S) u v (a + u) (b + u) = flip (cay S) 0 (v - u) a b := by
  unfold flip cay
  have e1 : (a + u = u ∧ b + u = v) ↔ (a = 0 ∧ b = v - u) := by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
  have e2 : (a + u = v ∧ b + u = u) ↔ (a = v - u ∧ b = 0) := by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
  have e3 : b + u - (a + u) = b - a := by ring
  simp only [e1, e2, e3]

theorem cyc_flip_cay {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (u v : ZMod m) :
    cyc (flip (cay S) u v) = cyc (flip (cay S) 0 (v - u)) := by
  unfold cyc
  let e : ZMod m × ZMod m × ZMod m ≃ ZMod m × ZMod m × ZMod m :=
    (Equiv.addRight u).prodCongr ((Equiv.addRight u).prodCongr (Equiv.addRight u))
  refine (Fintype.sum_equiv e _ _ fun t => ?_).symm
  simp only [e, Equiv.prodCongr_apply, Equiv.coe_addRight, Prod.map, flip_cay_translate]

/-! The 15-vertex FBD-graph: the Cayley digraph of `ZMod 15` with connection set `{1, 2, 4, 8}`. -/

def S15 : Finset (ZMod 15) := {1, 2, 4, 8}

/-- Number of 3-cliques (triangles of the underlying graph) containing the edge `ab`. -/
def cliques {V : Type*} [Fintype V] (E : V → V → Bool) (a b : V) : ℕ :=
  (Finset.univ.filter fun c => (E a c || E c a) && (E b c || E c b)).card

set_option maxRecDepth 100000 in
theorem fbd15 : IsFBD (cay S15) := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨0, 1, by decide⟩, ?_⟩
  · decide +kernel
  · decide +kernel
  · unfold NoThreeCycle; decide +kernel
  · unfold Blocked; decide +kernel

set_option maxRecDepth 100000 in
/-- Every edge of the 15-vertex FBD-graph lies in exactly three 3-cliques. -/
theorem cliques15 : ∀ a b : ZMod 15, cay S15 a b = true → cliques (cay S15) a b = 3 := by
  decide +kernel

theorem card15 : Fintype.card (ZMod 15) = 15 := ZMod.card 15

/-! The 25-vertex counterexample: the Cayley digraph of `ZMod 25` with connection set
`{1, 2, 3, 4, 6, 7, 13}`. -/

def S25 : Finset (ZMod 25) := {1, 2, 3, 4, 6, 7, 13}

set_option maxRecDepth 100000 in
theorem oriented25 : Oriented (cay S25) := ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cyc25_pos : 0 < cyc (cay S25) := by decide +kernel

set_option maxRecDepth 100000 in
theorem local25_1 : cyc (cay S25) < cyc (flip (cay S25) 0 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem local25_2 : cyc (cay S25) < cyc (flip (cay S25) 0 2) := by decide +kernel
set_option maxRecDepth 100000 in
theorem local25_3 : cyc (cay S25) < cyc (flip (cay S25) 0 3) := by decide +kernel
set_option maxRecDepth 100000 in
theorem local25_4 : cyc (cay S25) < cyc (flip (cay S25) 0 4) := by decide +kernel
set_option maxRecDepth 100000 in
theorem local25_6 : cyc (cay S25) < cyc (flip (cay S25) 0 6) := by decide +kernel
set_option maxRecDepth 100000 in
theorem local25_7 : cyc (cay S25) < cyc (flip (cay S25) 0 7) := by decide +kernel
set_option maxRecDepth 100000 in
theorem local25_13 : cyc (cay S25) < cyc (flip (cay S25) 0 13) := by decide +kernel

/-- Every flip of an edge of the 25-vertex graph strictly increases the number of 3-cycles. -/
theorem local25 (u v : ZMod 25) (h : cay S25 u v = true) :
    cyc (cay S25) < cyc (flip (cay S25) u v) := by
  rw [cyc_flip_cay]
  have hs : v - u ∈ S25 := by simpa [cay] using h
  generalize v - u = s at hs
  simp only [S25, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact local25_1
  · exact local25_2
  · exact local25_3
  · exact local25_4
  · exact local25_6
  · exact local25_7
  · exact local25_13

/-- **Main theorem.** The Unger–Krebs conjecture (Conjecture 1 of Bom–Unger–Vogtenhuber) fails
for the 25-vertex oriented graph `cay S25`: it has directed 3-cycles, and no sequence of
edge-flips along which the number of directed 3-cycles never increases ends with none. -/
theorem counterexample25 :
    Oriented (cay S25) ∧ 0 < cyc (cay S25) ∧
      ∀ L, MonotoneSeq (cay S25) L → cyc (flips (cay S25) L) ≠ 0 :=
  ⟨oriented25, cyc25_pos, no_monotone_of_local _ cyc25_pos local25⟩

end FlipFBD

#print axioms FlipFBD.counterexample25
#print axioms FlipFBD.fbd15
#print axioms FlipFBD.cliques15
#print axioms FlipFBD.flip_creates_cycle
