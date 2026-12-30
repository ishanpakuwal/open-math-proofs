import Mathlib

/-!
# A semidistributive, trim lattice with no SB-labelling

McConville (Crosscut-simplicial lattices, arXiv:1409.6269) proved that every finite
meet-semidistributive lattice is crosscut-simplicial and wrote "we do not know whether all
such lattices admit an SB-labelling". Mühle (arXiv:1407.7507) asked the same for
semidistributive lattices and for trim lattices.

The lattice `L` below has 11 elements: the subsets
∅, {0}, {4}, {1,4}, {2,4}, {3,4}, {1,2,4}, {1,3,4}, {2,3,4}, {1,2,3,4}, {0,1,2,3,4}
of {0,…,4}, ordered by inclusion (a Boolean lattice B₃ on top of {4}, a new bottom, an extra
atom {0}, and a new top). It is meet- and join-semidistributive and trim, but it has no
SB-labelling in the sense of Hersh–Mészáros (index-2 formulation, their Definition 3.4).
-/

namespace SBCounter

def L : Type := Fin 11
instance : DecidableEq L := inferInstanceAs (DecidableEq (Fin 11))
instance : Fintype L := inferInstanceAs (Fintype (Fin 11))

/-- the element `i` is the subset of `{0,…,4}` with bitmask `mask i` -/
def mask : L → ℕ := fun i => (![0, 1, 16, 18, 20, 24, 22, 26, 28, 30, 31] : Fin 11 → ℕ) i

def supT : L → L → L := fun i j => (![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], ![1, 1, 10, 10, 10, 10, 10, 10, 10, 10, 10], ![2, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10], ![3, 10, 3, 3, 6, 7, 6, 7, 9, 9, 10], ![4, 10, 4, 6, 4, 8, 6, 9, 8, 9, 10], ![5, 10, 5, 7, 8, 5, 9, 7, 8, 9, 10], ![6, 10, 6, 6, 6, 9, 6, 9, 9, 9, 10], ![7, 10, 7, 7, 9, 7, 9, 7, 9, 9, 10], ![8, 10, 8, 9, 8, 8, 9, 9, 8, 9, 10], ![9, 10, 9, 9, 9, 9, 9, 9, 9, 9, 10], ![10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]] : Fin 11 → Fin 11 → Fin 11) i j

def infT : L → L → L := fun i j => (![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 2, 3, 2, 2, 3, 3, 2, 3, 3], ![0, 0, 2, 2, 4, 2, 4, 2, 4, 4, 4], ![0, 0, 2, 2, 2, 5, 2, 5, 5, 5, 5], ![0, 0, 2, 3, 4, 2, 6, 3, 4, 6, 6], ![0, 0, 2, 3, 2, 5, 3, 7, 5, 7, 7], ![0, 0, 2, 2, 4, 5, 4, 5, 8, 8, 8], ![0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]] : Fin 11 → Fin 11 → Fin 11) i j

/-- inclusion of the subsets -/
def leB (x y : L) : Bool := mask x &&& mask y == mask x

instance instLattice : Lattice L where
  le x y := leB x y = true
  lt x y := leB x y = true ∧ ¬ leB y x = true
  le_refl := by decide
  le_trans := by decide
  lt_iff_le_not_ge := by decide
  le_antisymm := by decide
  sup := supT
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := infT
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance : DecidableRel (α := L) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (leB x y = true))
instance : DecidableRel (α := L) (· < ·) := fun x y =>
  inferInstanceAs (Decidable (leB x y = true ∧ ¬ leB y x = true))

/-- the order really is inclusion of the listed subsets of `{0,…,4}` -/
theorem le_iff_subset (x y : L) :
    x ≤ y ↔ (Nat.testBit (mask x) · = true) ≤ (Nat.testBit (mask y) · = true) := by
  constructor
  · intro h k hk
    have h0 : leB x y = true := h
    have h' : mask x &&& mask y = mask x := by simpa [leB] using h0
    rw [← h'] at hk; simp only [Nat.testBit_land, Bool.and_eq_true] at hk; exact hk.2
  · intro h
    show leB x y = true
    simp only [leB, beq_iff_eq]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_land]
    cases hx : Nat.testBit (mask x) k
    · simp
    · simp [h k hx]

/-! ## Semidistributivity and trimness -/

def MeetSemidistributive (α : Type*) [Lattice α] : Prop :=
  ∀ x y z : α, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y

def JoinSemidistributive (α : Type*) [Lattice α] : Prop :=
  ∀ x y z : α, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y

theorem meetSD : MeetSemidistributive L := by unfold MeetSemidistributive; decide
theorem joinSD : JoinSemidistributive L := by unfold JoinSemidistributive; decide

/-- not distributive (so not covered by the Hersh–Mészáros theorem for distributive lattices) -/
theorem not_distrib : ¬ ∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by decide

def bot : L := (0 : Fin 11)
def top : L := (10 : Fin 11)
theorem bot_le (x : L) : bot ≤ x := by revert x; decide
theorem le_top (x : L) : x ≤ top := by revert x; decide

/-- a left-modular element (Thomas, Blass–Sagan) -/
def LeftModular {α : Type*} [Lattice α] (x : α) : Prop :=
  ∀ y z : α, y ≤ z → (y ⊔ x) ⊓ z = y ⊔ (x ⊓ z)

/-- join-irreducible: not the bottom, and not the join of two strictly smaller elements -/
def JoinIrr (x : L) : Prop := x ≠ bot ∧ ∀ y z : L, y ⊔ z = x → y = x ∨ z = x
def MeetIrr (x : L) : Prop := x ≠ top ∧ ∀ y z : L, y ⊓ z = x → y = x ∨ z = x
instance : DecidablePred JoinIrr := fun x => by unfold JoinIrr; infer_instance
instance : DecidablePred MeetIrr := fun x => by unfold MeetIrr; infer_instance

/-- a height function: strictly monotone with values at most 5 -/
def ht : L → ℕ := fun i => (![0, 2, 1, 2, 2, 2, 3, 3, 3, 4, 5] : Fin 11 → ℕ) i
theorem ht_strictMono : ∀ x y : L, x < y → ht x < ht y := by decide
theorem ht_le (x : L) : ht x ≤ 5 := by revert x; decide

/-- every strictly increasing list has at most 6 elements (length of `L` is at most 5) -/
theorem chain_length_le (c : List L) (hc : c.IsChain (· < ·)) : c.length ≤ 6 := by
  have key : ∀ (c : List L) (x : L), (x :: c).IsChain (· < ·) → c.length + ht x ≤ 5 := by
    intro c
    induction c with
    | nil => intro x _; simpa using ht_le x
    | cons y c ih =>
      intro x h
      rw [List.isChain_cons_cons] at h
      have h1 := ht_strictMono _ _ h.1
      have h2 := ih y h.2
      simp only [List.length_cons]; omega
  cases c with
  | nil => simp
  | cons x c => have := key c x hc; simp only [List.length_cons]; omega

/-- the maximal chain ∅ ⋖ {4} ⋖ {1,4} ⋖ {1,2,4} ⋖ {1,2,3,4} ⋖ top -/
def mchain : List L := [(0 : Fin 11), (2 : Fin 11), (3 : Fin 11), (6 : Fin 11), (9 : Fin 11),
  (10 : Fin 11)]

theorem mchain_covby : mchain.IsChain (· ⋖ ·) := by
  simp only [mchain, CovBy]; decide

theorem mchain_leftModular : ∀ x ∈ mchain, LeftModular x := by
  simp only [mchain, LeftModular]; decide

/-- `L` is extremal (length 5 = number of join-irreducibles = number of meet-irreducibles)
and left modular, i.e. trim in Thomas's sense. -/
theorem trim :
    (Finset.univ.filter JoinIrr).card = 5 ∧ (Finset.univ.filter MeetIrr).card = 5 ∧
    mchain.length = 6 ∧ mchain.head? = some bot ∧ mchain.getLast? = some top ∧
    mchain.IsChain (· ⋖ ·) ∧ (∀ c : List L, c.IsChain (· < ·) → c.length ≤ 6) ∧
    (∀ x ∈ mchain, LeftModular x) :=
  ⟨by decide, by decide, rfl, rfl, rfl, mchain_covby, chain_length_le, mchain_leftModular⟩

/-! ## SB-labellings (Hersh–Mészáros, index-2 formulation, Definition 3.4) -/

/-- the cover relations (edges) traversed by a list -/
def edges {α : Type*} (c : List α) : List (α × α) := c.zip c.tail

/-- `c` is a saturated chain from `u` to `t` -/
def SatChain {α : Type*} [Lattice α] (u t : α) (c : List α) : Prop :=
  c.head? = some u ∧ c.getLast? = some t ∧ c.IsChain (· ⋖ ·)

/-- An SB-labelling of a lattice: for `u ⋖ v`, `u ⋖ w`, `v ≠ w`,
(i) the labels of `u ⋖ v` and `u ⋖ w` differ;
(ii) every saturated chain from `u` to `v ⊔ w` uses both labels;
(iii) it uses no other label. -/
def IsSBLabelling {α β : Type*} [Lattice α] (lab : α → α → β) : Prop :=
  ∀ u v w : α, u ⋖ v → u ⋖ w → v ≠ w →
    lab u v ≠ lab u w ∧
    ∀ c, SatChain u (v ⊔ w) c →
      (∃ e ∈ edges c, lab e.1 e.2 = lab u v) ∧ (∃ e ∈ edges c, lab e.1 e.2 = lab u w) ∧
      (∀ e ∈ edges c, lab e.1 e.2 = lab u v ∨ lab e.1 e.2 = lab u w)

/-- the element with index `i` -/
def e (i : Fin 11) : L := i

theorem no_SB_labelling {β : Type*} (lab : L → L → β) : ¬ IsSBLabelling lab := by
  intro h
  have cov : ∀ x y : L, leB x y = true ∧ ¬ leB y x = true ∧
      (∀ z : L, ¬ (leB x z = true ∧ ¬ leB z x = true ∧ leB z y = true ∧ ¬ leB y z = true)) →
      x ⋖ y := by
    intro x y ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun z hxz hzy => h3 z ⟨hxz.1, hxz.2, hzy.1, hzy.2⟩⟩
  -- the bottom is covered by {0} and {4}, whose join is the top
  have c01 : (e 0) ⋖ (e 1) := cov (e 0) (e 1) (by decide)
  have c02 : (e 0) ⋖ (e 2) := cov (e 0) (e 2) (by decide)
  have h0 := (h (e 0) (e 1) (e 2) c01 c02 (by decide)).2
  have hj : (e 1) ⊔ (e 2) = (e 10) := by decide
  rw [hj] at h0
  -- the three edges {4} ⋖ {i,4} lie on saturated chains from bottom to top
  have onChain : ∀ (i j : L), (e 2) ⋖ i → i ⋖ j →
      j ⋖ (e 9) →
      lab (e 2) i = lab (e 0) (e 1) ∨
      lab (e 2) i = lab (e 0) (e 2) := by
    intro i j h1 h2 h3
    have c9 : (e 9) ⋖ (e 10) := cov (e 9) (e 10) (by decide)
    have hc : SatChain (e 0) (e 10)
        [(e 0), (e 2), i, j, (e 9), (e 10)] := by
      refine ⟨rfl, rfl, ?_⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨c02, h1, h2, h3, c9⟩
    exact (h0 _ hc).2.2 ((e 2), i) (by simp [edges])
  have c23 : (e 2) ⋖ (e 3) := cov (e 2) (e 3) (by decide)
  have c24 : (e 2) ⋖ (e 4) := cov (e 2) (e 4) (by decide)
  have c25 : (e 2) ⋖ (e 5) := cov (e 2) (e 5) (by decide)
  have l3 := onChain (e 3) (e 6) c23 (cov (e 3) (e 6) (by decide)) (cov (e 6) (e 9) (by decide))
  have l4 := onChain (e 4) (e 6) c24 (cov (e 4) (e 6) (by decide)) (cov (e 6) (e 9) (by decide))
  have l5 := onChain (e 5) (e 7) c25 (cov (e 5) (e 7) (by decide)) (cov (e 7) (e 9) (by decide))
  -- but at {4} the three labels must be pairwise different
  have d34 := (h (e 2) (e 3) (e 4) c23 c24 (by decide)).1
  have d35 := (h (e 2) (e 3) (e 5) c23 c25 (by decide)).1
  have d45 := (h (e 2) (e 4) (e 5) c24 c25 (by decide)).1
  rcases l3 with e3 | e3 <;> rcases l4 with e4 | e4 <;> rcases l5 with e5 | e5 <;>
    simp_all

/-- Answer to McConville's and Mühle's questions: there is a finite lattice that is
meet-semidistributive, join-semidistributive and trim, and has no SB-labelling. -/
theorem answer :
    MeetSemidistributive L ∧ JoinSemidistributive L ∧
    (Finset.univ.filter JoinIrr).card = 5 ∧ (Finset.univ.filter MeetIrr).card = 5 ∧
    (∀ c : List L, c.IsChain (· < ·) → c.length ≤ 6) ∧
    mchain.head? = some bot ∧ mchain.getLast? = some top ∧ mchain.length = 6 ∧
    mchain.IsChain (· ⋖ ·) ∧ (∀ x ∈ mchain, LeftModular x) ∧
    ∀ {β : Type} (lab : L → L → β), ¬ IsSBLabelling lab :=
  ⟨meetSD, joinSD, trim.1, trim.2.1, chain_length_le, rfl, rfl, rfl, mchain_covby,
    mchain_leftModular, fun lab => no_SB_labelling lab⟩

end SBCounter

#print axioms SBCounter.answer
