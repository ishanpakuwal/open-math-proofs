import Mathlib

/-!
# Counting `K₄`-subdivisions: Miltzow–Schmidt–Xia Conjecture 7 is false

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.
-/

open Finset SimpleGraph

namespace K4Sub

/-- pairs `i < j` of branch indices -/
abbrev Pr := {q : Fin 4 × Fin 4 // q.1 < q.2}

variable {V : Type*} {G : SimpleGraph V}

/-- `H` is a `K₄`-subdivision in `G`: four distinct branch vertices `f 0, …, f 3` and six paths
`P q`, one for each pair `q = (i, j)` with `i < j`, joining `f i` to `f j`. The paths are
internally disjoint: an inner vertex of one path is not a branch vertex and lies on no other
path. `H` is exactly the union of the six paths. -/
def IsK4Subdivision (G : SimpleGraph V) (H : G.Subgraph) : Prop :=
  ∃ (f : Fin 4 → V) (P : ∀ q : Pr, G.Walk (f q.1.1) (f q.1.2)),
    Function.Injective f ∧ (∀ q, (P q).IsPath) ∧
    (∀ q v, v ∈ (P q).support → v ≠ f q.1.1 → v ≠ f q.1.2 →
      (∀ k, v ≠ f k) ∧ ∀ q', q' ≠ q → v ∉ (P q').support) ∧
    H = ⨆ q, (P q).toSubgraph

section Degrees
variable {f : Fin 4 → V} {P : ∀ q : Pr, G.Walk (f q.1.1) (f q.1.2)}
  (hf : Function.Injective f) (hP : ∀ q, (P q).IsPath)
  (hint : ∀ q v, v ∈ (P q).support → v ≠ f q.1.1 → v ≠ f q.1.2 →
      (∀ k, v ≠ f k) ∧ ∀ q', q' ≠ q → v ∉ (P q').support)
include hf hP hint

lemma branch_mem {q : Pr} {k : Fin 4} (h : f k ∈ (P q).support) : k = q.1.1 ∨ k = q.1.2 := by
  by_contra hc; push_neg at hc
  exact (hint q (f k) h (fun e => hc.1 (hf e)) (fun e => hc.2 (hf e))).1 k rfl

lemma not_nil (q : Pr) : ¬ (P q).Nil := Walk.not_nil_of_ne (fun e => (ne_of_lt q.2) (hf e))

lemma nbr_mem {q : Pr} {v w : V} (h : (P q).toSubgraph.Adj v w) : v ∈ (P q).support ∧ w ∈ (P q).support :=
  ⟨Walk.mem_support_of_adj_toSubgraph h, Walk.mem_support_of_adj_toSubgraph h.symm⟩

/-- neighbours of an inner vertex -/
lemma nbr_internal {q : Pr} {v : V} (hv : v ∈ (P q).support) (h1 : v ≠ f q.1.1) (h2 : v ≠ f q.1.2) :
    (⨆ q, (P q).toSubgraph).neighborSet v = (P q).toSubgraph.neighborSet v := by
  ext w
  simp only [Subgraph.mem_neighborSet, Subgraph.iSup_adj]
  constructor
  · rintro ⟨q', h'⟩
    by_cases hq : q' = q
    · subst hq; exact h'
    · exact absurd (nbr_mem hf hP hint h').1 ((hint q v hv h1 h2).2 q' hq)
  · intro h; exact ⟨q, h⟩

lemma ncard_internal {q : Pr} {v : V} (hv : v ∈ (P q).support) (h1 : v ≠ f q.1.1) (h2 : v ≠ f q.1.2) :
    ((⨆ q, (P q).toSubgraph).neighborSet v).ncard = 2 := by
  rw [nbr_internal hf hP hint hv h1 h2]
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hv
  have hi0 : i ≠ 0 := by rintro rfl; exact h1 (by simp)
  have hil : i < (P q).length := by
    rcases lt_or_eq_of_le hi with h | h
    · exact h
    · exact absurd (by rw [h]; simp) h2
  exact (hP q).ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil

lemma nbr_outside {v : V} (hv : ∀ q, v ∉ (P q).support) :
    (⨆ q, (P q).toSubgraph).neighborSet v = ∅ := by
  ext w
  simp only [Subgraph.mem_neighborSet, Subgraph.iSup_adj, Set.mem_empty_iff_false, iff_false, not_exists]
  intro q h; exact hv q (nbr_mem hf hP hint h).1

/-- the neighbour of `f a` along the path `q` -/
noncomputable def nb (P : ∀ q : Pr, G.Walk (f q.1.1) (f q.1.2)) (a : Fin 4) (q : Pr) : V :=
  if a = q.1.1 then (P q).snd else (P q).penultimate

omit hf hP hint in
lemma S_card (a : Fin 4) : (Set.ncard {q : Pr | a = q.1.1 ∨ a = q.1.2}) = 3 := by
  rw [Set.ncard_eq_toFinset_card']
  revert a; decide

lemma nbr_branch (a : Fin 4) :
    (⨆ q, (P q).toSubgraph).neighborSet (f a) = nb P a '' {q : Pr | a = q.1.1 ∨ a = q.1.2} := by
  ext w
  simp only [Subgraph.mem_neighborSet, Subgraph.iSup_adj, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨q, h⟩
    have hm := (nbr_mem hf hP hint h).1
    rcases branch_mem hf hP hint hm with e | e
    · refine ⟨q, Or.inl e, ?_⟩
      unfold nb; rw [if_pos e]
      subst e
      exact (hP q).snd_of_toSubgraph_adj h
    · refine ⟨q, Or.inr e, ?_⟩
      have hne : a ≠ q.1.1 := by rw [e]; exact (ne_of_lt q.2).symm
      unfold nb; rw [if_neg hne]
      subst e
      have := (hP q).neighborSet_toSubgraph_endpoint (not_nil hf hP hint q)
      have hw : w ∈ (P q).toSubgraph.neighborSet (f q.1.2) := h
      rw [this] at hw; exact hw.symm
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q, ?_⟩
    unfold nb
    rcases hq with e | e
    · rw [if_pos e]; subst e; exact (P q).toSubgraph_adj_snd (not_nil hf hP hint q)
    · have hne : a ≠ q.1.1 := by rw [e]; exact (ne_of_lt q.2).symm
      rw [if_neg hne]; subst e
      exact ((P q).toSubgraph_adj_penultimate (not_nil hf hP hint q)).symm

lemma nb_adj (a : Fin 4) (q : Pr) (hq : a = q.1.1 ∨ a = q.1.2) :
    (P q).toSubgraph.Adj (f a) (nb P a q) := by
  unfold nb
  rcases hq with e | e
  · rw [if_pos e]; subst e; exact (P q).toSubgraph_adj_snd (not_nil hf hP hint q)
  · have hne : a ≠ q.1.1 := by rw [e]; exact (ne_of_lt q.2).symm
    rw [if_neg hne]; subst e
    exact ((P q).toSubgraph_adj_penultimate (not_nil hf hP hint q)).symm

omit hf hP hint in
lemma pair_unique : ∀ (q q' : Pr) (a k : Fin 4), a ≠ k → (a = q.1.1 ∨ a = q.1.2) → (k = q.1.1 ∨ k = q.1.2) →
    (a = q'.1.1 ∨ a = q'.1.2) → (k = q'.1.1 ∨ k = q'.1.2) → q = q' := by decide

lemma ncard_branch (a : Fin 4) : ((⨆ q, (P q).toSubgraph).neighborSet (f a)).ncard = 3 := by
  rw [nbr_branch hf hP hint, Set.InjOn.ncard_image, S_card]
  intro q hq q' hq' e
  simp only [Set.mem_setOf_eq] at hq hq'
  by_contra hne
  have h1 := nb_adj hf hP hint a q hq
  have h2 := nb_adj hf hP hint a q' hq'
  rw [e] at h1
  have m1 := (nbr_mem hf hP hint h1).2
  have m2 := (nbr_mem hf hP hint h2).2
  set w := nb P a q'
  have hwa : w ≠ f a := fun h => (h2.adj_sub).ne h.symm
  -- `w` is an end of each of the two paths
  have endq : ∀ r r' : Pr, r ≠ r' → (a = r.1.1 ∨ a = r.1.2) → w ∈ (P r).support → w ∈ (P r').support →
      ∃ k, k ≠ a ∧ (k = r.1.1 ∨ k = r.1.2) ∧ w = f k := by
    intro r r' hrr' ha hr hr'
    by_cases e1 : w = f r.1.1
    · refine ⟨r.1.1, fun h => hwa (by rw [e1, h]), Or.inl rfl, e1⟩
    · by_cases e2 : w = f r.1.2
      · refine ⟨r.1.2, fun h => hwa (by rw [e2, h]), Or.inr rfl, e2⟩
      · exact absurd hr' ((hint r w hr e1 e2).2 r' (Ne.symm hrr'))
  obtain ⟨k, hka, hkq, hwk⟩ := endq q q' hne hq m1 m2
  obtain ⟨k', hka', hkq', hwk'⟩ := endq q' q (Ne.symm hne) hq' m2 m1
  have : k = k' := hf (hwk.symm.trans hwk')
  subst this
  exact hne (pair_unique q q' a k (Ne.symm hka) hq hkq hq' hkq')

lemma ncard_cases (v : V) :
    (((⨆ q, (P q).toSubgraph).neighborSet v).ncard = 3 ↔ ∃ a, v = f a) ∧
    (((⨆ q, (P q).toSubgraph).neighborSet v).ncard = 0 ∨
      ((⨆ q, (P q).toSubgraph).neighborSet v).ncard = 2 ∨
      ((⨆ q, (P q).toSubgraph).neighborSet v).ncard = 3) := by
  by_cases hb : ∃ a, v = f a
  · obtain ⟨a, rfl⟩ := hb
    rw [ncard_branch hf hP hint]; exact ⟨⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩, Or.inr (Or.inr rfl)⟩
  · push_neg at hb
    by_cases hs : ∃ q, v ∈ (P q).support
    · obtain ⟨q, hq⟩ := hs
      rw [ncard_internal hf hP hint hq (hb _) (hb _)]
      exact ⟨⟨by omega, fun ⟨a, ha⟩ => absurd ha (hb a)⟩, Or.inr (Or.inl rfl)⟩
    · push_neg at hs
      rw [nbr_outside hf hP hint hs, Set.ncard_empty]
      exact ⟨⟨by omega, fun ⟨a, ha⟩ => absurd ha (hb a)⟩, Or.inl rfl⟩

omit hf hP hint in
/-- a path whose two ends are adjacent in it is a single edge -/
lemma len_one {x y : V} {p : G.Walk x y} (hp : p.IsPath) (h : p.toSubgraph.Adj x y) : p.length = 1 := by
  obtain ⟨i, he, hi⟩ := (Walk.toSubgraph_adj_iff p).1 h
  have inj := hp.getVert_injOn
  rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have h0 : i = 0 := inj (by simp only [Set.mem_setOf_eq]; omega) (by simp) (by rw [e1, Walk.getVert_zero])
    have h1 : i + 1 = p.length := inj (by simp only [Set.mem_setOf_eq]; omega) (by simp)
      (by rw [e2, Walk.getVert_length])
    omega
  · have : i = p.length := inj (by simp only [Set.mem_setOf_eq]; omega) (by simp) (by rw [e1, Walk.getVert_length])
    omega

/-- no inner vertex has two adjacent branch vertices as neighbours -/
lemma no_triangle {u v w : V}
    (hv : ((⨆ q, (P q).toSubgraph).neighborSet v).ncard = 2)
    (hu3 : ((⨆ q, (P q).toSubgraph).neighborSet u).ncard = 3)
    (hw3 : ((⨆ q, (P q).toSubgraph).neighborSet w).ncard = 3)
    (hvu : (⨆ q, (P q).toSubgraph).Adj v u) (hvw : (⨆ q, (P q).toSubgraph).Adj v w) (huw : u ≠ w)
    (hadj : (⨆ q, (P q).toSubgraph).Adj u w) : False := by
  obtain ⟨k, rfl⟩ := (ncard_cases hf hP hint u).1.1 hu3
  obtain ⟨l, rfl⟩ := (ncard_cases hf hP hint w).1.1 hw3
  have hkl : k ≠ l := fun e => huw (by rw [e])
  have hvb : ∀ a, v ≠ f a := fun a e => by
    rw [e, ncard_branch hf hP hint] at hv; omega
  obtain ⟨q, hq⟩ : ∃ q, v ∈ (P q).support := by
    by_contra hc; push_neg at hc
    rw [nbr_outside hf hP hint hc, Set.ncard_empty] at hv; omega
  have n1 : (P q).toSubgraph.Adj v (f k) := by
    have : f k ∈ (⨆ q, (P q).toSubgraph).neighborSet v := hvu
    rw [nbr_internal hf hP hint hq (hvb _) (hvb _)] at this; exact this
  have n2 : (P q).toSubgraph.Adj v (f l) := by
    have : f l ∈ (⨆ q, (P q).toSubgraph).neighborSet v := hvw
    rw [nbr_internal hf hP hint hq (hvb _) (hvb _)] at this; exact this
  have bk := branch_mem hf hP hint (nbr_mem hf hP hint n1).2
  have bl := branch_mem hf hP hint (nbr_mem hf hP hint n2).2
  obtain ⟨q', hq'⟩ := Subgraph.iSup_adj.1 hadj
  have bk' := branch_mem hf hP hint (nbr_mem hf hP hint hq').1
  have bl' := branch_mem hf hP hint (nbr_mem hf hP hint hq').2
  have : q' = q := pair_unique q' q k l hkl bk' bl' bk bl
  subst this
  -- the path `q'` joins `f k` and `f l` directly
  have hlen : (P q').length = 1 := by
    apply len_one (hP q')
    rcases bk with e | e <;> rcases bl with e' | e'
    · exact absurd (e.trans e'.symm) hkl
    · rw [e, e'] at hq'; exact hq'
    · rw [e, e'] at hq'; exact hq'.symm
    · exact absurd (e.trans e'.symm) hkl
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hq
  rw [hlen] at hi
  interval_cases i
  · exact hvb q'.1.1 (by simp)
  · exact hvb q'.1.2 (by rw [← hlen]; simp)

/-- every vertex of the subgraph has a neighbour -/
lemma verts_nbr {v : V} (hv : v ∈ (⨆ q, (P q).toSubgraph).verts) :
    ((⨆ q, (P q).toSubgraph).neighborSet v).ncard ≠ 0 := by
  rw [Subgraph.verts_iSup, Set.mem_iUnion] at hv
  obtain ⟨q, hq⟩ := hv
  rw [Walk.verts_toSubgraph] at hq
  by_cases hb : ∃ a, v = f a
  · obtain ⟨a, rfl⟩ := hb; rw [ncard_branch hf hP hint]; omega
  · push_neg at hb; rw [ncard_internal hf hP hint hq (hb _) (hb _)]; omega

end Degrees
end K4Sub


open Finset SimpleGraph

namespace K4Sub

/-! ### The triangular prism -/

/-- the nine edges: triangles `0 1 2` and `3 4 5`, rungs `03`, `14`, `25` -/
def pe : Fin 9 → Sym2 (Fin 6) :=
  ![s(0,1), s(1,2), s(0,2), s(3,4), s(4,5), s(3,5), s(0,3), s(1,4), s(2,5)]

/-- the triangular prism -/
def prism : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ∃ i, pe i = s(u, v)
  symm := ⟨fun u v ⟨h, i, hi⟩ => ⟨h.symm, i, hi.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

instance : DecidableRel prism.Adj := fun u v => by unfold prism; infer_instance

/-- the edges of `S ⊆ {0..8}` as a relation -/
def adjS (S : Finset (Fin 9)) (u v : Fin 6) : Bool := decide (∃ i ∈ S, pe i = s(u, v))

def degS (S : Finset (Fin 9)) (v : Fin 6) : ℕ := (univ.filter fun w => adjS S v w = true).card

/-- the necessary condition on the edge set of a `K₄`-subdivision -/
def Q (S : Finset (Fin 9)) : Bool :=
  decide ((univ.filter fun v => degS S v = 3).card = 4) &&
  decide (∀ v, degS S v = 0 ∨ degS S v = 2 ∨ degS S v = 3) &&
  decide (∀ v u w, degS S v = 2 → adjS S v u = true → adjS S v w = true → u ≠ w →
    degS S u = 3 → degS S w = 3 → adjS S u w = false)

theorem Q_count : (univ.filter fun S : Finset (Fin 9) => Q S = true).card = 6 := by decide +kernel

end K4Sub


open Finset SimpleGraph

namespace K4Sub

/-! ### From a `K₄`-subdivision of the prism to its edge set -/

open Classical in
/-- the prism edges used by `H` -/
noncomputable def T (H : prism.Subgraph) : Finset (Fin 9) := univ.filter fun i => pe i ∈ H.edgeSet

lemma mem_T (H : prism.Subgraph) (i : Fin 9) : i ∈ T H ↔ pe i ∈ H.edgeSet := by
  unfold T; exact (@mem_filter _ _ (Classical.decPred _) _ _).trans (by simp)

lemma pe_of_adj {u v : Fin 6} (h : prism.Adj u v) : ∃ i, pe i = s(u, v) := h.2

lemma adjS_T (H : prism.Subgraph) (u v : Fin 6) : adjS (T H) u v = true ↔ H.Adj u v := by
  rw [adjS, decide_eq_true_iff]
  constructor
  · rintro ⟨i, hi, e⟩
    have : pe i ∈ H.edgeSet := (mem_T H i).1 hi
    rw [e] at this; exact this
  · intro h
    obtain ⟨i, hi⟩ := pe_of_adj (H.adj_sub h)
    refine ⟨i, ?_, hi⟩
    rw [mem_T, hi]; exact h

lemma degS_T (H : prism.Subgraph) (v : Fin 6) : degS (T H) v = (H.neighborSet v).ncard := by
  rw [degS]
  have : (H.neighborSet v) = ↑(univ.filter fun w => adjS (T H) v w = true) := by
    ext w; simp [adjS_T]
  rw [this, Set.ncard_coe_finset]

lemma Q_of_sub {H : prism.Subgraph} (h : IsK4Subdivision prism H) : Q (T H) = true := by
  obtain ⟨f, P, hf, hP, hint, rfl⟩ := h
  have hc := ncard_cases hf hP hint
  simp only [Q, Bool.and_eq_true, decide_eq_true_eq, degS_T]
  refine ⟨⟨?_, fun v => (hc v).2⟩, ?_⟩
  · have : (univ.filter fun v => ((⨆ q, (P q).toSubgraph).neighborSet v).ncard = 3) = univ.image f := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_image, (hc v).1]
      exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
    rw [this, card_image_of_injective _ hf]; rfl
  · intro v u w hv hu hw huw hu3 hw3
    rw [adjS_T] at hu hw
    by_contra hh
    rw [Bool.not_eq_false, adjS_T] at hh
    exact no_triangle hf hP hint hv hu3 hw3 hu hw huw hh

lemma T_injOn : Set.InjOn T {H : prism.Subgraph | IsK4Subdivision prism H} := by
  intro H1 h1 H2 h2 e
  have hadj : ∀ u v, H1.Adj u v ↔ H2.Adj u v := fun u v => by rw [← adjS_T, ← adjS_T, e]
  have hverts : ∀ (H : prism.Subgraph), IsK4Subdivision prism H → ∀ v, v ∈ H.verts ↔ ∃ w, H.Adj v w := by
    intro H h v
    constructor
    · intro hv
      obtain ⟨f, P, hf, hP, hint, rfl⟩ := h
      have := verts_nbr hf hP hint hv
      obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero this
      exact ⟨w, hw⟩
    · rintro ⟨w, hw⟩; exact H.edge_vert hw
  apply Subgraph.ext
  · ext v; rw [hverts H1 h1, hverts H2 h2]; simp only [hadj]
  · ext u v; exact hadj u v

/-- **The prism has at most 6 `K₄`-subdivisions.** -/
theorem prism_count : {H : prism.Subgraph | IsK4Subdivision prism H}.ncard ≤ 6 := by
  have := Set.ncard_le_ncard_of_injOn T (t := ↑(univ.filter fun S : Finset (Fin 9) => Q S = true))
    (fun H h => by simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and]; exact Q_of_sub h)
    T_injOn (finite_toSet _)
  rw [Set.ncard_coe_finset, Q_count] at this; exact this

/-! ### 3-connectivity -/

/-- `G` is 3-connected: more than 3 vertices, and connected after deleting any at most 2 vertices. -/
def IsThreeConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 < Fintype.card V ∧ ∀ S : Finset V, S.card ≤ 2 → (G.induce ((S : Set V)ᶜ)).Connected

section Reach
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- vertices of `s` reached from `r` in at most `n` steps inside `s` (when `r ∈ s`) -/
def R (s : Finset V) (r : V) : ℕ → Finset V
  | 0 => {r}
  | n + 1 => R s r n ∪ s.filter fun v => ∃ u ∈ R s r n, G.Adj u v

lemma R_spec (s : Finset V) (r : V) (hr : r ∈ s) :
    ∀ n, ∀ v ∈ R G s r n, ∃ hv : v ∈ s, (G.induce (s : Set V)).Reachable ⟨r, hr⟩ ⟨v, hv⟩ := by
  intro n
  induction n with
  | zero => intro v hv; rw [R, mem_singleton] at hv; subst hv; exact ⟨hr, Reachable.refl _⟩
  | succ n ih =>
    intro v hv
    rw [R, mem_union, mem_filter] at hv
    rcases hv with hv | ⟨hvs, u, hu, huv⟩
    · exact ih v hv
    · obtain ⟨hus, hru⟩ := ih u hu
      refine ⟨hvs, hru.trans (Adj.reachable ?_)⟩
      simpa [induce] using huv

lemma connected_of_R (s : Finset V) (r : V) (hr : r ∈ s) (n : ℕ) (h : ∀ v ∈ s, v ∈ R G s r n) :
    (G.induce (s : Set V)).Connected := by
  haveI : Nonempty (s : Set V) := ⟨⟨r, hr⟩⟩
  refine Connected.mk ?_
  intro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨_, h1⟩ := R_spec G s r hr n a (h a ha)
  obtain ⟨_, h2⟩ := R_spec G s r hr n b (h b hb)
  exact h1.symm.trans h2

end Reach

theorem prism_three_connected : IsThreeConnected prism := by
  refine ⟨by simp, fun S hS => ?_⟩
  have key : ∀ S : Finset (Fin 6), S.card ≤ 2 → ∃ r ∈ Sᶜ, ∀ v ∈ Sᶜ, v ∈ R prism Sᶜ r 5 := by
    decide +kernel
  obtain ⟨r, hr, hall⟩ := key S hS
  have := connected_of_R prism Sᶜ r hr 5 hall
  rwa [coe_compl] at this

/-! ### The conjecture -/

/-- `φ(n)`: the least number of `K₄`-subdivisions in a 3-connected graph on `n` vertices. -/
noncomputable def phi (n : ℕ) : ℕ :=
  sInf {c | ∃ G : SimpleGraph (Fin n), IsThreeConnected G ∧
    c = {H : G.Subgraph | IsK4Subdivision G H}.ncard}

theorem phi_six_le : phi 6 ≤ 6 := by
  have hm : {H : prism.Subgraph | IsK4Subdivision prism H}.ncard ∈ {c | ∃ G : SimpleGraph (Fin 6),
      IsThreeConnected G ∧ c = {H : G.Subgraph | IsK4Subdivision G H}.ncard} :=
    ⟨prism, prism_three_connected, rfl⟩
  exact (Nat.sInf_le hm).trans prism_count

/-- **Miltzow–Schmidt–Xia, Conjecture 7, is false**: it is not true that `φ(n) = C(n-1, 3)` for
every `n ≥ 4`, because `φ(6) ≤ 6 < 10 = C(5, 3)`. -/
theorem conjecture7_false : ¬ ∀ n, 4 ≤ n → phi n = (n - 1).choose 3 := by
  intro h
  have := h 6 (by norm_num)
  have h6 := phi_six_le
  rw [this] at h6
  revert h6; decide

end K4Sub

#print axioms K4Sub.conjecture7_false
