import Mathlib

/-! A nodup list of all vertices, consecutive entries adjacent and last adjacent to first,
gives a Hamiltonian cycle. -/

namespace KL

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma path_closing_edge {u w : V} (p : G.Walk w u) (hp : p.IsPath) (h2 : 2 ≤ p.length) :
    s(u, w) ∉ p.edges := by
  intro he
  have hr : p.reverse.IsPath := hp.reverse
  have he' : s(u, w) ∈ p.reverse.edges := by rw [Walk.edges_reverse]; exact List.mem_reverse.mpr he
  have hl : p.reverse.length = p.length := Walk.length_reverse p
  generalize p.reverse = r at hr he' hl
  cases r with
  | nil => simp at hl; omega
  | cons h q =>
    rename_i x
    have hnd := (Walk.isPath_def _).mp hr
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at he'
    rcases he' with he' | he'
    · -- s(u,w) = s(u,x): so w = x
      have hwx : w = x := by
        rcases Sym2.eq_iff.mp he' with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · subst h1; exact absurd q.start_mem_support (h2 ▸ hnd.1)
      subst hwx
      have hq : q.IsPath := (Walk.isPath_def _).mpr hnd.2
      have : q.length = 0 := by
        cases q with
        | nil => rfl
        | cons h' q' =>
          exfalso
          have := ((Walk.isPath_def _).mp hq)
          rw [Walk.support_cons, List.nodup_cons] at this
          exact this.1 q'.end_mem_support
      simp at hl; omega
    · exact hnd.1 (Walk.fst_mem_support_of_mem_edges q he')

theorem ham_of_list (l : List V) (hne : l ≠ []) (hc : l.IsChain G.Adj)
    (hclose : G.Adj (l.getLast hne) (l.head hne)) (hnd : l.Nodup) (hcov : ∀ v, v ∈ l)
    (h3 : 3 ≤ l.length) : ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle := by
  set p := Walk.ofSupport l hne hc
  have hpath : p.IsPath := by rw [Walk.isPath_def, Walk.support_ofSupport]; exact hnd
  have hlen : p.length = l.length - 1 := Walk.length_ofSupport hne hc
  refine ⟨_, Walk.cons hclose p, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.cons_isCycle_iff]
  refine ⟨⟨hpath, path_closing_edge p hpath (by omega)⟩, ?_⟩
  rw [Walk.length_cons, hlen]
  have hcard : Fintype.card V = l.length := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun v => List.mem_toFinset.mpr (hcov v))
    rw [this, Finset.card_univ]
  omega

/-- Nodup follows from covering everything with exactly `card V` entries. -/
lemma nodup_of_cover (l : List V) (hcov : ∀ v, v ∈ l) (hlen : l.length = Fintype.card V) :
    l.Nodup := by
  rw [List.nodup_iff_length_dedup_eq]
  apply le_antisymm (List.dedup_sublist l).length_le
  rw [hlen, ← List.card_toFinset]
  have : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun v => List.mem_toFinset.mpr (hcov v))
  rw [this, Finset.card_univ]

end KL
