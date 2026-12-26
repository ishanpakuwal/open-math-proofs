import Mathlib
open SimpleGraph
namespace FamilyW
variable {V : Type*}

/-- `ω` avoids the forbidden triples of Dong's paper: there are no `a < b < c` (in the labelling)
for which `ac` is the only edge among `a, b, c`. This is `W(G_ω) = ∅`. -/
def NoTriple {X : Type*} [LT X] (G : SimpleGraph V) (ω : V → X) : Prop :=
  ∀ a b c, ω a < ω b → ω b < ω c → ¬ (G.Adj a c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c)

/-- The family `W`: some labelling of the vertices by `0, ..., n-1` has no forbidden triple. -/
def InW [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ ω : V ≃ Fin (Fintype.card V), NoTriple G ω

/-- `G` is a cocomparability graph: the complement has a transitive orientation, i.e. there is a
strict partial order `r` such that two distinct vertices are non-adjacent iff they are comparable. -/
def IsCocomparability (G : SimpleGraph V) : Prop :=
  ∃ r : V → V → Prop, (∀ x, ¬ r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
    ∀ x y, Gᶜ.Adj x y ↔ (r x y ∨ r y x)

lemma InW_of_injective [Fintype V] {X : Type*} [LinearOrder X] {G : SimpleGraph V} (f : V → X)
    (hf : Function.Injective f) (h : NoTriple G f) : InW G := by
  letI : LinearOrder V := LinearOrder.lift' f hf
  let e := monoEquivOfFin V rfl
  refine ⟨e.symm.toEquiv, fun a b c hab hbc => h a b c ?_ ?_⟩
  · exact e.symm.lt_iff_lt.mp hab
  · exact e.symm.lt_iff_lt.mp hbc

/-- Theorem 1 (Problem 5.1): the family `W` is the class of cocomparability graphs. -/
theorem inW_iff_cocomparability [Fintype V] (G : SimpleGraph V) : InW G ↔ IsCocomparability G := by
  constructor
  · rintro ⟨ω, h⟩
    refine ⟨fun x y => ω x < ω y ∧ ¬ G.Adj x y, fun x hx => lt_irrefl _ hx.1, ?_, ?_⟩
    · rintro x y z ⟨h1, h2⟩ ⟨h3, h4⟩
      exact ⟨h1.trans h3, fun h5 => h x y z h1 h3 ⟨h5, h2, h4⟩⟩
    · intro x y
      rw [compl_adj]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy (ω x) (ω y) with h3 | h3 | h3
        · exact Or.inl ⟨h3, h2⟩
        · exact absurd (ω.injective h3) h1
        · exact Or.inr ⟨h3, fun h => h2 h.symm⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨fun h => by rw [h] at h1; exact lt_irrefl _ h1, h2⟩
        · exact ⟨fun h => by rw [h] at h1; exact lt_irrefl _ h1, fun h => h2 h.symm⟩
  · rintro ⟨r, hi, ht, hr⟩
    letI : PartialOrder V :=
      { le := fun x y => x = y ∨ r x y
        le_refl := fun x => Or.inl rfl
        le_trans := by
          rintro x y z (rfl | h1) (rfl | h2)
          · exact Or.inl rfl
          · exact Or.inr h2
          · exact Or.inr h1
          · exact Or.inr (ht _ _ _ h1 h2)
        le_antisymm := by
          rintro x y (rfl | h1) (h2 | h2)
          · rfl
          · rfl
          · exact h2.symm
          · exact absurd (ht _ _ _ h1 h2) (hi x) }
    have key : ∀ x y : V, ¬ G.Adj x y → toLinearExtension x < toLinearExtension y → r x y := by
      intro x y h1 h2
      have hne : x ≠ y := fun h => by rw [h] at h2; exact lt_irrefl _ h2
      rcases (hr x y).mp ((compl_adj _ _ _).mpr ⟨hne, h1⟩) with h3 | h3
      · exact h3
      · exact absurd (toLinearExtension.monotone (show y ≤ x from Or.inr h3)) (not_le.mpr h2)
    refine InW_of_injective (X := LinearExtension V) toLinearExtension (fun x y h => h) ?_
    rintro a b c h1 h2 ⟨h3, h4, h5⟩
    have h6 := ht _ _ _ (key _ _ h4 h1) (key _ _ h5 h2)
    exact ((compl_adj _ _ _).mp ((hr a c).mpr (Or.inl h6))).2 h3

/-- The tree with its leaves deleted. -/
def core (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] : SimpleGraph {v : V | T.degree v ≠ 1} :=
  T.induce {v : V | T.degree v ≠ 1}

/-- `G` is a path (possibly empty). -/
def IsPathGraph {W : Type*} (G : SimpleGraph W) : Prop := ∃ k, Nonempty (G ≃g pathGraph k)

/-! ### Acyclic graphs with at most two neighbours at each vertex -/

lemma path_nbrs {G : SimpleGraph V} {u v x : V} {p : G.Walk u v} (hp : p.IsPath) (hx : x ∈ p.support)
    (h1 : x ≠ u) (h2 : x ≠ v) :
    ∃ y z, y ≠ z ∧ y ∈ p.support ∧ z ∈ p.support ∧ G.Adj x y ∧ G.Adj x z := by
  obtain ⟨n, hn, hl⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have n0 : n ≠ 0 := by rintro rfl; exact h1 (by rw [← hn]; simp)
  have nl : n ≠ p.length := by rintro rfl; exact h2 (by rw [← hn]; simp)
  refine ⟨p.getVert (n - 1), p.getVert (n + 1), ?_, p.getVert_mem_support _, p.getVert_mem_support _, ?_, ?_⟩
  · intro h
    have := hp.getVert_injOn (show n - 1 ∈ {i | i ≤ p.length} by simp; omega)
      (show n + 1 ∈ {i | i ≤ p.length} by simp; omega) h
    omega
  · have := p.adj_getVert_succ (show n - 1 < p.length by omega)
    rw [show n - 1 + 1 = n by omega, hn] at this
    exact this.symm
  · have := p.adj_getVert_succ (show n < p.length by omega)
    rwa [hn] at this

lemma closed_univ {G : SimpleGraph V} (hc : G.Preconnected) {S : Set V} {x : V} (hx : x ∈ S)
    (h : ∀ a b, a ∈ S → G.Adj a b → b ∈ S) (y : V) : y ∈ S := by
  obtain ⟨w⟩ := hc x y
  induction w with
  | nil => exact hx
  | cons h1 _ ih => exact ih (h _ _ hx h1)

lemma isPathGraph_of_le_two [Finite V] {G : SimpleGraph V} (hc : G.Preconnected) (ha : G.IsAcyclic)
    (h2 : ∀ x a b c, G.Adj x a → G.Adj x b → G.Adj x c → a = b ∨ a = c ∨ b = c) : IsPathGraph G := by
  classical
  cases nonempty_fintype V
  rcases isEmpty_or_nonempty V with he | ⟨⟨x₀⟩⟩
  · exact ⟨0, ⟨⟨Equiv.equivOfIsEmpty _ _, fun {a} => (he.false a).elim⟩⟩⟩
  -- a longest path
  let P : ℕ → Prop := fun n => ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ p.length = n
  have hP0 : P 0 := ⟨x₀, x₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hb : ∀ n, P n → n ≤ Fintype.card V := by
    rintro n ⟨u, v, p, hp, rfl⟩; exact hp.length_lt.le
  obtain ⟨u, v, p, hp, hpl⟩ : P (Nat.findGreatest P (Fintype.card V)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ u' v' (q : G.Walk u' v'), q.IsPath → q.length ≤ p.length := by
    intro u' v' q hq
    rw [hpl]
    exact Nat.le_findGreatest (hb _ ⟨_, _, q, hq, rfl⟩) ⟨_, _, q, hq, rfl⟩
  have hall : ∀ y, y ∈ p.support := by
    refine closed_univ (S := {y | y ∈ p.support}) hc p.start_mem_support ?_
    intro a b ha' hab
    by_contra hb'
    simp only [Set.mem_setOf_eq] at ha' hb'
    by_cases h3 : a = u
    · subst h3
      have := hmax _ _ (Walk.cons hab.symm p) ((Walk.cons_isPath_iff _ _).mpr ⟨hp, hb'⟩)
      simp at this
    by_cases h4 : a = v
    · subst h4
      have := hmax _ _ (Walk.cons hab.symm p.reverse) ((Walk.cons_isPath_iff _ _).mpr ⟨hp.reverse, by simpa using hb'⟩)
      simp at this
    obtain ⟨y, z, hyz, hy, hz, h5, h6⟩ := path_nbrs hp ha' h3 h4
    rcases h2 a y z b h5 h6 hab with h | h | h
    · exact hyz h
    · exact hb' (h ▸ hy)
    · exact hb' (h ▸ hz)
  have htop : ∀ a b, G.Adj a b → p.toSubgraph.Adj a b := by
    intro a b hab
    have hbr := (isAcyclic_iff_forall_adj_isBridge.mp ha) hab
    have := isBridge_iff_adj_and_forall_walk_mem_edges.mp hbr
      ((p.takeUntil a (hall a)).reverse.append (p.takeUntil b (hall b)))
    rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at this
    rw [← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph]
    rcases this with h | h
    · exact p.edges_takeUntil_subset _ h
    · exact p.edges_takeUntil_subset _ h
  refine ⟨p.length + 1, ⟨RelIso.trans (?_ : G ≃g p.toSubgraph.coe) hp.pathGraphIsoToSubgraph.symm⟩⟩
  refine ⟨⟨fun y => ⟨y, p.mem_verts_toSubgraph.mpr (hall y)⟩, fun y => y.1, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro a b
  exact ⟨fun h => p.toSubgraph.adj_sub h, fun h => htop a b h⟩

/-! ### The spider -/

lemma no3 {G : SimpleGraph V} (ha : G.IsAcyclic) {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c a) : False := by
  refine ha (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))) ?_
  have := h1.ne; have := h2.ne; have := h3.ne
  simp [Walk.cons_isCycle_iff, *, Ne.symm, eq_comm] <;> grind

lemma no4 {G : SimpleGraph V} (ha : G.IsAcyclic) {a b c d : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c d) (h4 : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  refine ha (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))) ?_
  have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne
  simp [Walk.cons_isCycle_iff] <;> grind

lemma no5 {G : SimpleGraph V} (ha : G.IsAcyclic) {a b c d e : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e a) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hbe : b ≠ e) (hce : c ≠ e) : False := by
  refine ha (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 (Walk.cons h5 Walk.nil))))) ?_
  have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne; have := h5.ne
  simp [Walk.cons_isCycle_iff] <;> grind

lemma same_side {G : SimpleGraph V} {X : Type*} [LinearOrder X] {f : V → X} (hf : Function.Injective f)
    (h : NoTriple G f) {b x y : V} (hxy : G.Adj x y) (h1 : ¬ G.Adj b x) (h2 : ¬ G.Adj b y)
    (n1 : b ≠ x) (n2 : b ≠ y) : f b < f x ↔ f b < f y := by
  have n1' : f b ≠ f x := fun e => n1 (hf e)
  have n2' : f b ≠ f y := fun e => n2 (hf e)
  constructor
  · intro h3
    by_contra h4
    exact h y b x (lt_of_le_of_ne (not_lt.mp h4) n2'.symm) h3 ⟨hxy.symm, fun h => h2 h.symm, h1⟩
  · intro h3
    by_contra h4
    exact h x b y (lt_of_le_of_ne (not_lt.mp h4) n1'.symm) h3 ⟨hxy, fun h => h1 h.symm, h2⟩

/-- Two branches of a spider with centre `v`: the end `w` of one branch lies on the same side of the
centre and of the end `w'` of the other branch. -/
lemma branch {G : SimpleGraph V} {X : Type*} [LinearOrder X] {f : V → X} (hf : Function.Injective f)
    (h : NoTriple G f) (ha : G.IsAcyclic) {v u w u' w' : V} (h1 : G.Adj v u) (h2 : G.Adj u w)
    (h1' : G.Adj v u') (h2' : G.Adj u' w') (hw : w ≠ v) (hw' : w' ≠ v) (hu : u ≠ u') :
    (f w < f v ↔ f w < f w') ∧ w ≠ w' := by
  have a1 : ¬ G.Adj w v := fun h => no3 ha h1 h2 h
  have n1 : w ≠ u' := by rintro rfl; exact no3 ha h1 h2 h1'.symm
  have a2 : ¬ G.Adj w u' := fun h => no4 ha h1 h2 h h1'.symm hw.symm hu
  have n2 : w ≠ w' := by rintro rfl; exact no4 ha h1 h2 h2'.symm h1'.symm hw.symm hu
  have n3 : u ≠ w' := by rintro rfl; exact no3 ha h1 h2'.symm h1'.symm
  have a3 : ¬ G.Adj w w' := fun h => no5 ha h1 h2 h h2'.symm h1'.symm hw.symm hw'.symm n3 hu n1
  exact ⟨(same_side hf h h1' a1 a2 hw n1).trans (same_side hf h h2' a2 a3 n1 n2), n2⟩

variable [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

lemma exists_other {u v : V} (h : T.Adj u v) (hd : T.degree u ≠ 1) : ∃ w, T.Adj u w ∧ w ≠ v := by
  by_contra hc
  push Not at hc
  exact hd (degree_eq_one_iff_existsUnique_adj.mpr ⟨v, h, fun w hw => hc w hw⟩)

lemma core_le_two (hT : T.IsAcyclic) (h : InW T) (x a b c : {v : V | T.degree v ≠ 1})
    (h1 : (core T).Adj x a) (h2 : (core T).Adj x b) (h3 : (core T).Adj x c) : a = b ∨ a = c ∨ b = c := by
  obtain ⟨ω, hω⟩ := h
  by_contra hc
  push Not at hc
  obtain ⟨n1, n2, n3⟩ := hc
  replace n1 : a.1 ≠ b.1 := fun e => n1 (Subtype.ext e)
  replace n2 : a.1 ≠ c.1 := fun e => n2 (Subtype.ext e)
  replace n3 : b.1 ≠ c.1 := fun e => n3 (Subtype.ext e)
  replace h1 : T.Adj x.1 a.1 := h1
  replace h2 : T.Adj x.1 b.1 := h2
  replace h3 : T.Adj x.1 c.1 := h3
  obtain ⟨a', ha, ha'⟩ := exists_other h1.symm a.2
  obtain ⟨b', hb, hb'⟩ := exists_other h2.symm b.2
  obtain ⟨c', hc, hc'⟩ := exists_other h3.symm c.2
  have hi := ω.injective
  have ab := branch hi hω hT h1 ha h2 hb ha' hb' n1
  have ac := branch hi hω hT h1 ha h3 hc ha' hc' n2
  have ba := branch hi hω hT h2 hb h1 ha hb' ha' n1.symm
  have bc := branch hi hω hT h2 hb h3 hc hb' hc' n3
  have ca := branch hi hω hT h3 hc h1 ha hc' ha' n2.symm
  have cb := branch hi hω hT h3 hc h2 hb hc' hb' n3.symm
  have e1 : (ω a').1 ≠ (ω b').1 := fun e => ab.2 (hi (Fin.ext e))
  have e2 : (ω a').1 ≠ (ω c').1 := fun e => ac.2 (hi (Fin.ext e))
  have e3 : (ω b').1 ≠ (ω c').1 := fun e => bc.2 (hi (Fin.ext e))
  have f1 := ab.1; have f2 := ac.1; have f3 := ba.1; have f4 := bc.1; have f5 := ca.1; have f6 := cb.1
  rw [Fin.lt_def, Fin.lt_def] at f1 f2 f3 f4 f5 f6
  omega

lemma core_preconnected (hT : T.Preconnected) : (core T).Preconnected := by
  classical
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨w⟩ := hT a b
  have hp := w.bypass_isPath
  refine ⟨w.bypass.induce _ ?_⟩
  intro x hx
  by_cases h1 : x = a
  · exact h1 ▸ ha
  by_cases h2 : x = b
  · exact h2 ▸ hb
  obtain ⟨y, z, hyz, -, -, h3, h4⟩ := path_nbrs hp hx h1 h2
  intro hd
  obtain ⟨t, -, ht⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
  exact hyz ((ht y h3).trans (ht z h4).symm)

lemma leaf_nbr (hT : T.Preconnected) (hn : 2 < Fintype.card V) {u v : V} (h : T.Adj u v)
    (hu : T.degree u = 1) : T.degree v ≠ 1 := by
  classical
  intro hv
  obtain ⟨u', hu1, hu2⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
  obtain ⟨v', hv1, hv2⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  have hall : ∀ y, y ∈ ({u, v} : Set V) := by
    refine closed_univ hT (x := u) (by simp) ?_
    rintro a b (rfl | rfl) hab
    · right; exact (hu2 b hab).trans (hu2 v h).symm
    · left; exact (hv2 b hab).trans (hv2 u h.symm).symm
  have : Fintype.card V ≤ ({u, v} : Finset V).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card fun y _ => by simpa using hall y
  have := Finset.card_le_two (a := u) (b := v)
  omega

lemma inW_of_core_path (hT : T.Preconnected) (hn : 2 < Fintype.card V) (h : IsPathGraph (core T)) :
    InW T := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := h
  have hex : ∀ v, ∃ u, T.degree v = 1 → T.Adj v u := by
    intro v
    by_cases hv : T.degree v = 1
    · obtain ⟨u, hu, -⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      exact ⟨u, fun _ => hu⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose nb hnb using hex
  have huniq : ∀ v u, T.degree v = 1 → T.Adj v u → u = nb v := by
    intro v u hv hu
    obtain ⟨t, -, ht⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    exact (ht u hu).trans (ht _ (hnb v hv)).symm
  let κ : V → ℕ := fun v =>
    if hv : T.degree v ≠ 1 then 2 * (e ⟨v, hv⟩).1
    else 2 * (e ⟨nb v, leaf_nbr hT hn (hnb v (not_not.mp hv)) (not_not.mp hv)⟩).1 + 1
  have κ1 : ∀ v (hv : T.degree v ≠ 1), κ v = 2 * (e ⟨v, hv⟩).1 := fun v hv => dif_pos hv
  have κ2 : ∀ v u (hv : T.degree v = 1) (h : T.Adj v u),
      κ v = 2 * (e ⟨u, leaf_nbr hT hn h hv⟩).1 + 1 := by
    intro v u hv h
    have := huniq v u hv h
    subst this
    exact dif_neg (not_not.mpr hv)
  have κinj : ∀ v u, T.degree v ≠ 1 → T.degree u ≠ 1 → κ v = κ u → v = u := by
    intro v u hv hu h
    rw [κ1 v hv, κ1 u hu] at h
    have : e ⟨v, hv⟩ = e ⟨u, hu⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (e.injective this)
  -- if a leaf has the key following that of a spine vertex, they are adjacent
  have κadj : ∀ v u, T.degree v ≠ 1 → T.degree u = 1 → κ u = κ v + 1 → T.Adj v u := by
    intro v u hv hu h
    rw [κ1 v hv, κ2 u _ hu (hnb u hu)] at h
    have : e ⟨nb u, leaf_nbr hT hn (hnb u hu) hu⟩ = e ⟨v, hv⟩ := Fin.ext (by omega)
    have := congrArg Subtype.val (e.injective this)
    simp only at this
    rw [← this]; exact (hnb u hu).symm
  have κpar : ∀ v, T.degree v = 1 → κ v % 2 = 1 := by
    intro v hv; rw [κ2 v _ hv (hnb v hv)]; omega
  have κpar' : ∀ v, T.degree v ≠ 1 → κ v % 2 = 0 := by
    intro v hv; rw [κ1 v hv]; omega
  let ε := Fintype.equivFin V
  refine InW_of_injective (X := ℕ ×ₗ Fin (Fintype.card V)) (fun v => toLex (κ v, ε v))
    (fun x y h => ε.injective (congrArg (fun z => (ofLex z).2) h)) ?_
  rintro a b c h1 h2 ⟨h3, h4, h5⟩
  have k1 : κ a ≤ κ b := by
    rcases Prod.Lex.lt_iff.mp h1 with h | h
    · exact h.le
    · exact h.1.le
  have k2 : κ b ≤ κ c := by
    rcases Prod.Lex.lt_iff.mp h2 with h | h
    · exact h.le
    · exact h.1.le
  have nab : a ≠ b := by rintro rfl; exact lt_irrefl _ h1
  have nbc : b ≠ c := by rintro rfl; exact lt_irrefl _ h2
  by_cases da : T.degree a = 1
  · have dc := leaf_nbr hT hn h3 da
    have := κ2 a c da h3
    rw [← κ1 c dc] at this
    omega
  · have hb : ∀ hb : κ b ≤ κ a + 1, False := by
      intro hb
      by_cases db : T.degree b = 1
      · refine h4 (κadj a b da db ?_)
        have := κpar b db; have := κpar' a da
        omega
      · refine nab (κinj a b da db ?_)
        have := κpar' b db; have := κpar' a da
        omega
    by_cases dc : T.degree c = 1
    · have := κ2 c a dc h3.symm
      rw [← κ1 a da] at this
      exact hb (by omega)
    · have hadj : (core T).Adj ⟨a, da⟩ ⟨c, dc⟩ := h3
      have := pathGraph_adj.mp (e.map_adj_iff.mpr hadj)
      have ka := κ1 a da
      have kc := κ1 c dc
      by_cases db : T.degree b = 1
      · have := κpar b db; have := κpar' c dc
        exact hb (by omega)
      · by_cases hbc : κ b = κ c
        · exact nbc (κinj b c db dc hbc)
        · have := κpar' b db; have := κpar' c dc
          exact hb (by omega)

/-- Theorem 2 (Conjecture 5.1 of Dong's paper): a tree on `n` vertices is in `W` if and only if
`n ≤ 2` or the tree obtained by deleting all leaves is a path. -/
theorem dong_conjecture (hT : T.IsTree) :
    InW T ↔ Fintype.card V ≤ 2 ∨ IsPathGraph (core T) := by
  constructor
  · intro h
    exact Or.inr (isPathGraph_of_le_two (core_preconnected hT.connected.preconnected)
      (hT.isAcyclic.induce _) (core_le_two hT.isAcyclic h))
  · intro h
    by_cases hn : Fintype.card V ≤ 2
    · refine ⟨Fintype.equivFin V, fun a b c h1 h2 _ => ?_⟩
      have := (Fintype.equivFin V c).2
      rw [Fin.lt_def] at h1 h2
      omega
    · exact inW_of_core_path hT.connected.preconnected (by omega) (h.resolve_left hn)

end FamilyW
#print axioms FamilyW.inW_iff_cocomparability
#print axioms FamilyW.dong_conjecture
