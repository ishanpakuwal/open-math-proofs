import Mathlib

/-! General graph lemmas: a Hamiltonian cycle crosses every proper nonempty vertex set, and a
double-counting identity for the number of cycle edges leaving a set. -/

namespace KL

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A Hamiltonian cycle has an edge leaving any vertex set that contains some but not all vertices. -/
theorem ham_crosses {v : V} (p : G.Walk v v) (hp : p.IsHamiltonianCycle) (H : Finset V)
    {u w : V} (hu : u ∈ H) (hw : w ∉ H) : ∃ a ∈ H, ∃ b, b ∉ H ∧ s(a, b) ∈ p.edges := by
  have hu' : u ∈ p.support := hp.mem_support u
  have hp' : (p.rotate u hu').IsHamiltonianCycle := hp.rotate hu'
  have hw' : w ∈ (p.rotate u hu').support := hp'.mem_support w
  obtain ⟨d, hd, hd1, hd2⟩ := ((p.rotate u hu').takeUntil w hw').exists_boundary_dart (H : Set V)
    (Finset.mem_coe.mpr hu) (fun h => hw (Finset.mem_coe.mp h))
  refine ⟨d.fst, Finset.mem_coe.mp hd1, d.snd, fun h => hd2 (Finset.mem_coe.mpr h), ?_⟩
  have h1 : d ∈ (p.rotate u hu').darts := (p.rotate u hu').darts_takeUntil_subset_darts hw' hd
  have h2 : d.edge ∈ (p.rotate u hu').edges := List.mem_map_of_mem h1
  have h3 : d.edge ∈ p.edges := (p.rotate_edges u hu').mem_iff.mp h2
  exact h3

/-- Every vertex has exactly two cycle-neighbours. -/
theorem ham_deg_two {v : V} (p : G.Walk v v) (hp : p.IsHamiltonianCycle) (a : V) :
    (univ.filter (fun b => s(a, b) ∈ p.edges)).card = 2 := by
  have h := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support a)
  have hset : p.toSubgraph.neighborSet a = ↑(univ.filter (fun b => s(a, b) ∈ p.edges)) := by
    ext b
    simp only [SimpleGraph.Subgraph.mem_neighborSet, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, ← SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Walk.mem_edges_toSubgraph]
  rw [hset, Set.ncard_coe_finset] at h
  exact h

/-- Double counting. `R` is a symmetric relation in which every vertex has degree 2, `H` a set,
`ev` a predicate. Inside `H`, `R` only joins `ev` to non-`ev` vertices, and only `ev` vertices of `H`
have `R`-neighbours outside `H`. Then (edges leaving H) + 2·#(non-ev in H) = 2·#(ev in H). -/
theorem count_out (R : V → V → Prop) [DecidableRel R] (hs : ∀ a b, R a b → R b a)
    (hd : ∀ a, (univ.filter (R a)).card = 2) (H : Finset V) (ev : V → Prop) [DecidablePred ev]
    (hIn : ∀ a ∈ H, ∀ b ∈ H, R a b → (ev a ↔ ¬ ev b))
    (hOut : ∀ a ∈ H, ∀ b, b ∉ H → R a b → ev a) :
    (∑ a ∈ H, ((univ.filter (R a)).filter (· ∉ H)).card) + 2 * (H.filter (fun a => ¬ ev a)).card
      = 2 * (H.filter ev).card := by
  set He := H.filter ev
  set Ho := H.filter (fun a => ¬ ev a)
  -- odd vertices: all neighbours in He
  have hodd : ∀ a ∈ Ho, (He.filter (R a)).card = 2 := by
    intro a ha
    rw [mem_filter] at ha
    rw [← hd a]
    congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and, He]
    constructor
    · rintro ⟨⟨_, _⟩, h⟩; exact h
    · intro h
      have hb : b ∈ H := by
        by_contra hb; exact ha.2 (hOut a ha.1 b hb h)
      exact ⟨⟨hb, by
        by_contra hnb; exact ha.2 ((hIn a ha.1 b hb h).mpr hnb)⟩, h⟩
  have heven : ∀ a ∈ He, (Ho.filter (R a)).card + ((univ.filter (R a)).filter (· ∉ H)).card = 2 := by
    intro a ha
    rw [mem_filter] at ha
    rw [← hd a, ← card_union_of_disjoint]
    · congr 1
      ext b
      simp only [mem_union, mem_filter, mem_univ, true_and, Ho]
      constructor
      · rintro (⟨⟨_, _⟩, h⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hb : b ∈ H
        · left; exact ⟨⟨hb, (hIn a ha.1 b hb h).mp ha.2⟩, h⟩
        · right; exact ⟨h, hb⟩
    · rw [disjoint_left]
      intro b h1 h2
      simp only [mem_filter, Ho] at h1 h2
      exact h2.2 h1.1.1
  have hzero : ∀ a ∈ Ho, ((univ.filter (R a)).filter (· ∉ H)).card = 0 := by
    intro a ha
    rw [mem_filter] at ha
    rw [card_eq_zero, filter_eq_empty_iff]
    intro b hb hbH
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ha.2 (hOut a ha.1 b hbH hb)
  have hsplit : ∑ a ∈ H, ((univ.filter (R a)).filter (· ∉ H)).card
      = ∑ a ∈ He, ((univ.filter (R a)).filter (· ∉ H)).card := by
    rw [← sum_filter_add_sum_filter_not H ev]
    rw [sum_eq_zero hzero, add_zero]
  have hdc : ∑ a ∈ He, (Ho.filter (R a)).card = ∑ b ∈ Ho, (He.filter (R b)).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := He) (t := Ho) (r := R)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this]
    apply sum_congr rfl
    intro b _
    congr 1
    ext a
    simp only [mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hs _ _ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hs _ _ h2⟩⟩
  have h1 : ∑ a ∈ He, ((Ho.filter (R a)).card + ((univ.filter (R a)).filter (· ∉ H)).card)
      = 2 * He.card := by
    rw [sum_congr rfl heven]; simp [mul_comm]
  have h2 : ∑ b ∈ Ho, (He.filter (R b)).card = 2 * Ho.card := by
    rw [sum_congr rfl hodd]; simp [mul_comm]
  rw [sum_add_distrib, hdc, h2] at h1
  rw [hsplit]; omega

end KL
