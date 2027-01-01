import Mathlib

/-!
# A crosscut-simplicial lattice with no (SB1) + (SB2′) labelling

McConville (Crosscut-simplicial lattices, arXiv:1409.6269, Order 2017, Section 2) introduced a
weaker form of SB-labelling, (SB1) + (SB2′), showed that it still implies crosscut-simpliciality,
and wrote: "We do not know of a crosscut-simplicial lattice that does not admit this more general
version of SB-labelling."

The 10-element lattice `L` below (elements `0̂, a, b, c, p, q, r, d, e, 1̂`, indices 0 to 9) has
covers `0̂ ⋖ a, b, c`; `a ⋖ p, r`; `b ⋖ p, q`; `c ⋖ d, e`; `e ⋖ r, q`; `p, q, r, d ⋖ 1̂`.
Each element is encoded by the bitmask of the elements below it, so `≤` is inclusion.
It is crosscut-simplicial, and no labelling of its covers satisfies (SB1) and (SB2′).
-/

namespace CrosscutSB

def L : Type := Fin 10
instance : DecidableEq L := inferInstanceAs (DecidableEq (Fin 10))
instance : Fintype L := inferInstanceAs (Fintype (Fin 10))

/-- the set of elements below `i`, as a bitmask over the indices -/
def mask : L → ℕ := fun i => (![1, 3, 5, 9, 23, 301, 331, 137, 265, 1023] : Fin 10 → ℕ) i

def supT : L → L → L := fun i j => (![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![1, 1, 4, 6, 4, 9, 6, 9, 6, 9], ![2, 4, 2, 5, 4, 5, 9, 9, 5, 9], ![3, 6, 5, 3, 9, 5, 6, 7, 8, 9], ![4, 4, 4, 9, 4, 9, 9, 9, 9, 9], ![5, 9, 5, 5, 9, 5, 9, 9, 5, 9], ![6, 6, 9, 6, 9, 9, 6, 9, 6, 9], ![7, 9, 9, 7, 9, 9, 9, 7, 9, 9], ![8, 6, 5, 8, 9, 5, 6, 9, 8, 9], ![9, 9, 9, 9, 9, 9, 9, 9, 9, 9]] : Fin 10 → Fin 10 → Fin 10) i j

def infT : L → L → L := fun i j => (![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 1, 0, 0, 1], ![0, 0, 2, 0, 2, 2, 0, 0, 0, 2], ![0, 0, 0, 3, 0, 3, 3, 3, 3, 3], ![0, 1, 2, 0, 4, 2, 1, 0, 0, 4], ![0, 0, 2, 3, 2, 5, 8, 3, 8, 5], ![0, 1, 0, 3, 1, 8, 6, 3, 8, 6], ![0, 0, 0, 3, 0, 3, 3, 7, 3, 7], ![0, 0, 0, 3, 0, 8, 8, 3, 8, 8], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]] : Fin 10 → Fin 10 → Fin 10) i j

/-- inclusion of down-sets -/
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

/-- the element with index `i` -/
def e (i : Fin 10) : L := i

theorem bot_le' : ∀ a : L, e 0 ≤ a := by
  show ∀ a : L, leB (e 0) a = true; decide

instance : OrderBot L where
  bot := e 0
  bot_le := bot_le'

/-- the fifteen cover relations -/
def covList : List (L × L) := [(e 0, e 1), (e 0, e 2), (e 0, e 3), (e 1, e 4), (e 1, e 6),
  (e 2, e 4), (e 2, e 5), (e 3, e 7), (e 3, e 8), (e 8, e 6), (e 8, e 5), (e 4, e 9), (e 5, e 9),
  (e 6, e 9), (e 7, e 9)]

/-- the cover relations are exactly the fifteen listed in the docstring -/
theorem covers_iff (x y : L) : x ⋖ y ↔ (x, y) ∈ covList := by
  revert x y; unfold CovBy; decide

/-! ## Crosscut-simpliciality -/

/-- the atoms of the interval `[x, y]` -/
def atomsIn {α : Type*} [Lattice α] [Fintype α] [DecidableEq α] [DecidableRel (α := α) (· ≤ ·)]
    [DecidableRel (α := α) (· < ·)] (x y : α) : Finset α :=
  Finset.univ.filter (fun z => x ⋖ z ∧ z ≤ y)

/-- McConville: for every interval `[x, y]`, `y` is not the join of a proper subset of the atoms
of `[x, y]` (the join of the empty set in `[x, y]` is `x`). -/
def CrosscutSimplicial (α : Type*) [Lattice α] [OrderBot α] [Fintype α] [DecidableEq α]
    [DecidableRel (α := α) (· ≤ ·)] [DecidableRel (α := α) (· < ·)] : Prop :=
  ∀ x y : α, ∀ S : Finset α, S ⊂ atomsIn x y → x ⊔ S.sup id ≠ y

theorem key : ∀ x y a : L, a ∈ atomsIn x y → x ⊔ ((atomsIn x y).erase a).sup id ≠ y := by
  unfold atomsIn CovBy; decide +kernel

theorem crosscutSimplicial : CrosscutSimplicial L := by
  intro x y S hS hxy
  obtain ⟨a, ha, haS⟩ := Finset.exists_of_ssubset hS
  have hsub : S ⊆ (atomsIn x y).erase a := fun s hs =>
    Finset.mem_erase.2 ⟨fun h => haS (h ▸ hs), hS.1 hs⟩
  have hle : S.sup id ≤ ((atomsIn x y).erase a).sup id := Finset.sup_mono hsub
  have hxa : x ⋖ a ∧ a ≤ y := by simpa [atomsIn] using ha
  have hup : x ⊔ ((atomsIn x y).erase a).sup id ≤ y := by
    refine sup_le (hxa.1.le.trans hxa.2) (Finset.sup_le fun z hz => ?_)
    have : z ∈ atomsIn x y := Finset.mem_of_mem_erase hz
    simpa [atomsIn] using (Finset.mem_filter.1 this).2.2
  apply key x y a ha
  exact le_antisymm hup (hxy ▸ sup_le_sup_left hle x)

/-! ## (SB1) + (SB2′) labellings (McConville, Section 2) -/

/-- the cover relations traversed by a list -/
def edges {α : Type*} (c : List α) : List (α × α) := c.zip c.tail

/-- `c` is a saturated chain from `u` to `t` -/
def SatChain {α : Type*} [Lattice α] (u t : α) (c : List α) : Prop :=
  c.head? = some u ∧ c.getLast? = some t ∧ c.IsChain (· ⋖ ·)

/-- (SB1): distinct upper covers of `x` get distinct labels.
(SB2′): if `B` is a set of atoms of `(x, 1̂)` (upper covers of `x`), every saturated chain from `x`
to `⋁B` contains the label of `x ⋖ y` for each `y ∈ B`, and no label of `x ⋖ z` for an upper
cover `z ∉ B`. -/
def IsSB2Labelling {α β : Type*} [Lattice α] [OrderBot α] (lab : α → α → β) : Prop :=
  (∀ x y z : α, x ⋖ y → x ⋖ z → y ≠ z → lab x y ≠ lab x z) ∧
  ∀ (x : α) (B : Finset α), (∀ y ∈ B, x ⋖ y) → ∀ c, SatChain x (x ⊔ B.sup id) c →
    (∀ y ∈ B, ∃ f ∈ edges c, lab f.1 f.2 = lab x y) ∧
    (∀ z, x ⋖ z → z ∉ B → ∀ f ∈ edges c, lab f.1 f.2 ≠ lab x z)

set_option maxHeartbeats 4000000 in
theorem no_SB2_labelling {β : Type*} (lab : L → L → β) : ¬ IsSB2Labelling lab := by
  rintro ⟨h1, h2⟩
  have cv : ∀ x y : L, (x, y) ∈ covList → x ⋖ y :=
    fun x y h => (covers_iff x y).2 h
  -- names: 0̂ = e 0, a = e 1, b = e 2, c = e 3, q = e 5, r = e 6, d = e 7, e = e 8, 1̂ = e 9
  have c01 := cv (e 0) (e 1) (by decide); have c02 := cv (e 0) (e 2) (by decide)
  have c03 := cv (e 0) (e 3) (by decide); have c37 := cv (e 3) (e 7) (by decide)
  have c38 := cv (e 3) (e 8) (by decide); have c86 := cv (e 8) (e 6) (by decide)
  have c85 := cv (e 8) (e 5) (by decide); have c79 := cv (e 7) (e 9) (by decide)
  -- B = {a, c} at 0̂: the chain 0̂ ⋖ c ⋖ e ⋖ r avoids the label of 0̂ ⋖ b
  have s1 : SatChain (e 0) (e 0 ⊔ ({e 1, e 3} : Finset L).sup id) [e 0, e 3, e 8, e 6] :=
    ⟨rfl, by decide, by simp only [List.isChain_cons_cons, List.isChain_singleton]; exact
      ⟨c03, c38, c86, trivial⟩⟩
  have hB1 : ∀ y ∈ ({e 1, e 3} : Finset L), e 0 ⋖ y := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have n1 := (h2 _ _ hB1 _ s1).2 (e 2) c02 (by decide) (e 3, e 8) (by simp [edges])
  -- B = {b, c} at 0̂: the chain 0̂ ⋖ c ⋖ e ⋖ q avoids the label of 0̂ ⋖ a
  have s2 : SatChain (e 0) (e 0 ⊔ ({e 2, e 3} : Finset L).sup id) [e 0, e 3, e 8, e 5] :=
    ⟨rfl, by decide, by simp only [List.isChain_cons_cons, List.isChain_singleton]; exact
      ⟨c03, c38, c85, trivial⟩⟩
  have hB2 : ∀ y ∈ ({e 2, e 3} : Finset L), e 0 ⋖ y := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have n2 := (h2 _ _ hB2 _ s2).2 (e 1) c01 (by decide) (e 3, e 8) (by simp [edges])
  -- B = {a, b, c} at 0̂: the chain 0̂ ⋖ c ⋖ d ⋖ 1̂ contains the labels of 0̂ ⋖ a and 0̂ ⋖ b
  have s3 : SatChain (e 0) (e 0 ⊔ ({e 1, e 2, e 3} : Finset L).sup id) [e 0, e 3, e 7, e 9] :=
    ⟨rfl, by decide, by simp only [List.isChain_cons_cons, List.isChain_singleton]; exact
      ⟨c03, c37, c79, trivial⟩⟩
  have hB3 : ∀ y ∈ ({e 1, e 2, e 3} : Finset L), e 0 ⋖ y := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have p3a := (h2 _ _ hB3 _ s3).1 (e 1) (by simp)
  have p3b := (h2 _ _ hB3 _ s3).1 (e 2) (by simp)
  -- B = {d, e} at c: the chain c ⋖ d ⋖ 1̂ contains the label of c ⋖ e
  have s4 : SatChain (e 3) (e 3 ⊔ ({e 7, e 8} : Finset L).sup id) [e 3, e 7, e 9] :=
    ⟨rfl, by decide, by simp only [List.isChain_cons_cons, List.isChain_singleton]; exact
      ⟨c37, c79, trivial⟩⟩
  have hB4 : ∀ y ∈ ({e 7, e 8} : Finset L), e 3 ⋖ y := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have p4 := (h2 _ _ hB4 _ s4).1 (e 8) (by simp)
  have d12 := h1 _ _ _ c01 c02 (by decide)
  have d13 := h1 _ _ _ c01 c03 (by decide)
  have d23 := h1 _ _ _ c02 c03 (by decide)
  have d78 := h1 _ _ _ c37 c38 (by decide)
  simp only [edges, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at p3a p3b p4
  rcases p3a with h | h | h <;> rcases p3b with h' | h' | h' <;> rcases p4 with k | k <;>
    simp_all [eq_comm]

/-- Answer to McConville's question: a crosscut-simplicial lattice with no labelling
satisfying (SB1) and (SB2′). -/
theorem answer : CrosscutSimplicial L ∧ ∀ {β : Type} (lab : L → L → β), ¬ IsSB2Labelling lab :=
  ⟨crosscutSimplicial, fun lab => no_SB2_labelling lab⟩

end CrosscutSB

namespace CrosscutSB


section General

open Classical

/-! # Second theorem: every finite meet-semidistributive lattice has an (SB1) + (SB2′) labelling -/

def MeetSemidistributive (α : Type*) [Lattice α] : Prop :=
  ∀ a b c : α, a ⊓ c = b ⊓ c → (a ⊔ b) ⊓ c = a ⊓ c

/-! ## list lemmas -/

theorem edges_cons_cons {α : Type*} (a b : α) (l : List α) :
    edges (a :: b :: l) = (a, b) :: edges (b :: l) := by
  simp [edges]

theorem edges_single {α : Type*} (a : α) : edges [a] = [] := by simp [edges]

theorem chain_edges {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α) (a : α), (a :: l).IsChain R → ∀ f ∈ edges (a :: l), R f.1 f.2 := by
  intro l
  induction l with
  | nil => intro a _ f hf; simp [edges_single] at hf
  | cons b l ih =>
    intro a h f hf
    rw [List.isChain_cons_cons] at h
    rw [edges_cons_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact h.1
    · exact ih b h.2 f hf

theorem chain_bounds {α : Type*} [Preorder α] :
    ∀ (l : List α) (a : α), (a :: l).IsChain (· ≤ ·) →
      ∀ w ∈ a :: l, a ≤ w ∧ w ≤ (a :: l).getLast (List.cons_ne_nil _ _) := by
  intro l
  induction l with
  | nil => intro a _ w hw; simp at hw; subst hw; simp
  | cons b l ih =>
    intro a h w hw
    rw [List.isChain_cons_cons] at h
    have ih' := ih b h.2
    rw [List.getLast_cons_cons]
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨le_rfl, h.1.trans (ih' b (by simp)).2⟩
    · exact ⟨h.1.trans (ih' w hw).1, (ih' w hw).2⟩

theorem transition {α : Type*} (p : α → Prop) :
    ∀ (l : List α) (a : α), ¬ p a → p ((a :: l).getLast (List.cons_ne_nil _ _)) →
      ∃ f ∈ edges (a :: l), ¬ p f.1 ∧ p f.2 := by
  intro l
  induction l with
  | nil => intro a h1 h2; exact absurd h2 h1
  | cons b l ih =>
    intro a h1 h2
    rw [List.getLast_cons_cons] at h2
    by_cases hb : p b
    · exact ⟨(a, b), by simp [edges_cons_cons], h1, hb⟩
    · obtain ⟨f, hf, hf'⟩ := ih b hb h2
      exact ⟨f, by rw [edges_cons_cons]; exact List.mem_cons_of_mem _ hf, hf'⟩

/-- unpack a saturated chain -/
theorem satChain_data {α : Type*} [Lattice α] {x t : α} {c : List α} (h : SatChain x t c) :
    ∃ l, c = x :: l ∧ (x :: l).getLast (List.cons_ne_nil _ _) = t ∧
      (∀ f ∈ edges c, f.1 ⋖ f.2) ∧ ∀ w ∈ c, x ≤ w ∧ w ≤ t := by
  obtain ⟨h1, h2, h3⟩ := h
  cases c with
  | nil => simp at h1
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hl : (a :: l).getLast (List.cons_ne_nil _ _) = t := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h2; simpa using h2
    refine ⟨l, rfl, hl, chain_edges l a h3, ?_⟩
    have hle : (a :: l).IsChain (· ≤ ·) := h3.imp (fun _ _ h => h.le)
    intro w hw; have := chain_bounds l a hle w hw; rw [hl] at this; exact this

/-! ## the canonical labelling -/

variable {α : Type*} [Lattice α] [Fintype α]

/-- the largest `m` with `m ⊓ y = x` (exists for `x ≤ y` in a finite meet-semidistributive
lattice) -/
noncomputable def mlab (x y : α) : α :=
  if h : (Finset.univ.filter (fun m : α => m ⊓ y = x)).Nonempty then
    (Finset.univ.filter (fun m : α => m ⊓ y = x)).sup' h id else x

theorem mlab_spec (hsd : MeetSemidistributive α) {x y : α} (hxy : x ≤ y) :
    mlab x y ⊓ y = x ∧ ∀ m, m ⊓ y = x → m ≤ mlab x y := by
  have hne : (Finset.univ.filter (fun m : α => m ⊓ y = x)).Nonempty :=
    ⟨x, by simp [inf_eq_left.2 hxy]⟩
  unfold mlab; simp only [hne, ↓reduceDIte]
  refine ⟨?_, fun m hm => Finset.le_sup' id (by simp [hm])⟩
  refine Finset.sup'_induction hne id (p := fun m => m ⊓ y = x) ?_ ?_
  · intro a ha b hb; rw [hsd a b y (ha.trans hb.symm)]; exact ha
  · intro m hm; simpa using hm

omit [Fintype α] in
/-- two different upper covers of `x` meet in `x` -/
theorem inf_covers {x y z : α} (hy : x ⋖ y) (hz : x ⋖ z) (hyz : y ≠ z) : z ⊓ y = x := by
  rcases hy.eq_or_eq (le_inf hz.le hy.le) inf_le_right with h | h
  · exact h
  · have hyz' : y ≤ z := h ▸ inf_le_left
    rcases hz.eq_or_eq hy.le hyz' with h' | h'
    · exact absurd h' hy.ne'
    · exact absurd h' hyz

variable [OrderBot α]

theorem mlab_isSB2 (hsd : MeetSemidistributive α) : IsSB2Labelling (mlab (α := α)) := by
  refine ⟨?_, ?_⟩
  · -- (SB1)
    intro x y z hy hz hyz heq
    have h1 := (mlab_spec hsd hy.le).2 z (inf_covers hy hz hyz)
    have h2 := (mlab_spec hsd hz.le).1
    rw [← heq, inf_eq_right.2 h1] at h2
    exact hz.ne' h2
  · intro x B hB c hc
    obtain ⟨l, rfl, hlast, hedge, hbd⟩ := satChain_data hc
    refine ⟨?_, ?_⟩
    · -- labels that must appear
      intro y hyB
      have hy := hB y hyB
      have hyt : y ≤ x ⊔ B.sup id := le_sup_of_le_right (Finset.le_sup (f := id) hyB)
      obtain ⟨f, hf, hu, hv⟩ := transition (fun w => y ≤ w) l x
        (fun h => hy.ne' (le_antisymm h hy.le)) (by rw [hlast]; exact hyt)
      obtain ⟨u, v⟩ := f
      simp only at hu hv
      have huv : u ⋖ v := hedge _ hf
      have hxu : x ≤ u := (hbd u (List.of_mem_zip hf).1).1
      have spec1 := mlab_spec hsd hy.le
      have spec2 := mlab_spec hsd huv.le
      have huy : u ⊓ y = x := by
        rcases hy.eq_or_eq (le_inf hxu hy.le) inf_le_right with h | h
        · exact h
        · exact absurd (by rw [← h]; exact inf_le_left) hu
      have hum : u ≤ mlab x y := spec1.2 u huy
      have hMv : mlab x y ⊓ v = u := by
        rcases huv.eq_or_eq (le_inf hum huv.le) inf_le_right with h | h
        · exact h
        · exfalso
          have hvM : v ≤ mlab x y := by rw [← h]; exact inf_le_left
          have := spec1.1
          rw [inf_eq_right.2 (hv.trans hvM)] at this
          exact hy.ne' this
      have h1 : mlab x y ≤ mlab u v := spec2.2 _ hMv
      have huM : u ≤ mlab u v := spec2.2 u (inf_eq_left.2 huv.le)
      have hMy : mlab u v ⊓ y = x := by
        rcases hy.eq_or_eq (le_inf (hxu.trans huM) hy.le) inf_le_right with h | h
        · exact h
        · exfalso
          have hyM : y ≤ mlab u v := by rw [← h]; exact inf_le_left
          have : y ≤ mlab u v ⊓ v := le_inf hyM hv
          rw [spec2.1] at this
          exact hu this
      exact ⟨(u, v), hf, le_antisymm (spec1.2 _ hMy) h1⟩
    · -- labels that must not appear
      intro z hz hzB f hf
      have hup : x ⊔ B.sup id ≤ mlab x z := by
        refine sup_le ((mlab_spec hsd hz.le).2 x (inf_eq_left.2 hz.le)) (Finset.sup_le ?_)
        intro y hyB
        exact (mlab_spec hsd hz.le).2 y (inf_covers hz (hB y hyB) (fun h => hzB (h ▸ hyB)))
      intro heq
      have huv := hedge f hf
      have hv : f.2 ≤ mlab x z :=
        (hbd f.2 (List.mem_of_mem_tail (List.of_mem_zip hf).2)).2.trans hup
      have h := (mlab_spec hsd huv.le).1
      rw [heq, inf_eq_right.2 hv] at h
      exact huv.ne' h

/-- Every finite meet-semidistributive lattice has an (SB1) + (SB2′) labelling: label `x ⋖ y`
by the largest `m` with `m ⊓ y = x`. -/
theorem exists_SB2_labelling (hsd : MeetSemidistributive α) :
    ∃ lab : α → α → α, IsSB2Labelling lab := ⟨mlab, mlab_isSB2 hsd⟩

end General

end CrosscutSB


#print axioms CrosscutSB.answer
#print axioms CrosscutSB.exists_SB2_labelling
