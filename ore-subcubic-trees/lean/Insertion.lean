import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The insertion lemma

`insertion` is the exchange lemma used throughout `proof.md` (Lemma 2.1 of arXiv:2612.41223,
with the order and the degree-sum bound as parameters). -/

open Finset SimpleGraph
open scoped Classical

noncomputable section
namespace OreTrees
variable {V : Type*}

section
variable [Fintype V]
/-- Number of neighbours of `v` in `G`. -/
def deg (G : SimpleGraph V) (v : V) : ℕ := #{w | G.Adj v w}
end
/-- Number of neighbours of `v` in the set `X`. -/
def degIn (G : SimpleGraph V) (X : Finset V) (v : V) : ℕ := #{w ∈ X | G.Adj v w}

/-- `T` (a graph on all of `V`) is a tree with vertex set exactly `U`; other vertices are isolated. -/
structure IsTreeOn (T : SimpleGraph V) (U : Finset V) : Prop where
  nonempty : U.Nonempty
  mem_of_adj : ∀ {a b}, T.Adj a b → a ∈ U
  reach : ∀ a ∈ U, ∀ b ∈ U, T.Reachable a b
  acyclic : T.IsAcyclic

lemma deg_eq_succ [Fintype V] {G G' : SimpleGraph V} {v a : V} (ha : ¬ G'.Adj v a)
    (h : ∀ w, G.Adj v w ↔ w = a ∨ G'.Adj v w) : deg G v = deg G' v + 1 := by
  have : ({w | G.Adj v w} : Finset V) = insert a ({w | G'.Adj v w} : Finset V) := by
    ext w; simp [h]
  rw [deg, this, card_insert_of_notMem (by simp [ha]), deg]

lemma deg_congr [Fintype V] {G G' : SimpleGraph V} {v : V} (h : ∀ w, G.Adj v w ↔ G'.Adj v w) :
    deg G v = deg G' v := by
  unfold deg; congr 1; ext w; simp [h]

variable {H T : SimpleGraph V} {U : Finset V} {p z : V}

/-- In an acyclic graph the neighbour of `u` closer to `p` is unique. -/
lemma parent_unique (hT : T.IsAcyclic) {u v v' : V} (h : T.Adj v u) (h' : T.Adj v' u)
    (hr : T.Reachable p v) (hr' : T.Reachable p v')
    (hd : T.dist p u = T.dist p v + 1) (hd' : T.dist p u = T.dist p v' + 1) : v = v' := by
  obtain ⟨q, -, hq⟩ := hr.exists_path_of_dist
  obtain ⟨q', -, hq'⟩ := hr'.exists_path_of_dist
  have e : (q.concat h).IsPath := Walk.isPath_of_length_eq_dist _ (by simp [hq, hd])
  have e' : (q'.concat h').IsPath := Walk.isPath_of_length_eq_dist _ (by simp [hq', hd'])
  have := congrArg Walk.penultimate
    (Subtype.mk.inj <| (hT.subsingleton_path p u).elim ⟨_, e⟩ ⟨_, e'⟩)
  simpa using this

variable [Fintype V]

/-- Attaching a new leaf. -/
lemma attach (hT : IsTreeOn T U) (hle : T ≤ H) (hp : p ∈ U) (hz : z ∉ U) (h : H.Adj p z) :
    ∃ T' ≤ H, IsTreeOn T' (insert z U) ∧ deg T' z = 1 ∧ deg T' p = deg T p + 1 ∧
      ∀ v ∈ U, v ≠ p → deg T' v = deg T v := by
  have hpz : p ≠ z := h.ne
  have hzT : ∀ w, ¬ T.Adj z w := fun w hw => hz (hT.mem_of_adj hw)
  have hzT' : ∀ w, ¬ T.Adj w z := fun w hw => hzT w hw.symm
  have hnr : ¬ T.Reachable p z := by
    rintro ⟨w⟩
    have hn : ¬ w.reverse.Nil := Walk.not_nil_of_ne hpz.symm
    exact hzT _ (w.reverse.adj_snd hn)
  have adj : ∀ a b, (T ⊔ edge p z).Adj a b ↔ T.Adj a b ∨ (a = p ∧ b = z) ∨ (a = z ∧ b = p) := by
    intro a b; simp only [sup_adj, edge_adj]; grind
  refine ⟨T ⊔ edge p z, sup_le hle (by rw [edge_le_iff]; exact Or.inr h), ⟨⟨z, by simp⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b hab
    rcases (adj a b).1 hab with h1 | h1 | h1
    · exact mem_insert_of_mem (hT.mem_of_adj h1)
    · simp [h1.1, hp]
    · simp [h1.1]
  · have key : ∀ a ∈ insert z U, (T ⊔ edge p z).Reachable p a := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact ((adj p a).2 (by simp)).reachable
      · exact (hT.reach p hp a ha).mono le_sup_left
    exact fun a ha b hb => (key a ha).symm.trans (key b hb)
  · exact hT.acyclic.sup_edge_of_not_reachable hnr
  · rw [deg, card_eq_one]; refine ⟨p, ?_⟩; ext w; simp only [mem_filter, mem_univ, true_and, mem_singleton, adj]
    grind
  · exact deg_eq_succ (hzT' p) fun w => by rw [adj]; grind
  · exact fun v hv hvp => deg_congr fun w => by rw [adj]; grind

/-- The exchange: `v` is the parent of `u` in the tree rooted at `p`; replace `vu` by `pu`, `vz`. -/
lemma exchange (hT : IsTreeOn T U) (hle : T ≤ H) (hp : p ∈ U) (hz : z ∉ U) {u v : V}
    (hvu : T.Adj v u) (hd : T.dist p u = T.dist p v + 1) (hvp : v ≠ p) (hup : u ≠ p)
    (hpu : H.Adj p u) (hvz : H.Adj v z) :
    ∃ T' ≤ H, IsTreeOn T' (insert z U) ∧ deg T' z = 1 ∧ deg T' p = deg T p + 1 ∧
      ∀ w ∈ U, w ≠ p → deg T' w = deg T w := by
  have hv := hT.mem_of_adj hvu
  have hu := hT.mem_of_adj hvu.symm
  have hpT : ¬ T.Adj p u := by
    intro h
    exact hvp (parent_unique hT.acyclic hvu h (hT.reach p hp v hv) (Reachable.refl p) hd
      (by rw [dist_self, dist_eq_one_iff_adj.2 h]))
  set T₀ := T.deleteEdges {s(v, u)} with hT₀
  have a0 : ∀ a b, T₀.Adj a b ↔ T.Adj a b ∧ ¬ (a = v ∧ b = u) ∧ ¬ (a = u ∧ b = v) := by
    intro a b; simp [hT₀, deleteEdges_adj]
  have hpv : T₀.Reachable p v := by
    obtain ⟨q, -, hq⟩ := (hT.reach p hp v hv).exists_path_of_dist
    refine reachable_deleteEdges_iff_exists_walk.2 ⟨q, fun he => ?_⟩
    have hus : u ∈ q.support := q.snd_mem_support_of_mem_edges he
    have := (dist_le (q.takeUntil u hus)).trans (q.length_takeUntil_le_length hus)
    omega
  have hbr : ¬ T₀.Reachable v u :=
    isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hT.acyclic hvu)
  have hnpu : ¬ T₀.Reachable p u := fun h => hbr (hpv.symm.trans h)
  have ac0 : T₀.IsAcyclic := hT.acyclic.anti (deleteEdges_le _)
  -- first add `pu`; the result is a tree on `U`
  have adj : ∀ a b, (T₀ ⊔ edge p u).Adj a b ↔
      T₀.Adj a b ∨ (a = p ∧ b = u) ∨ (a = u ∧ b = p) := by
    intro a b; simp only [sup_adj, edge_adj]; grind
  have t1 : IsTreeOn (T₀ ⊔ edge p u) U := by
    refine ⟨hT.nonempty, ?_, ?_, ac0.sup_edge_of_not_reachable hnpu⟩
    · intro a b hab
      rcases (adj a b).1 hab with h1 | h1 | h1
      · exact hT.mem_of_adj ((a0 _ _).1 h1).1
      · exact h1.1 ▸ hp
      · exact h1.1 ▸ hu
    · have hvu' : (T₀ ⊔ edge p u).Reachable v u :=
        (hpv.symm.mono le_sup_left).trans ((adj p u).2 (by simp)).reachable
      have step : ∀ a b, T.Adj a b → (T₀ ⊔ edge p u).Reachable a b := by
        intro a b hab
        by_cases h1 : a = v ∧ b = u
        · rw [h1.1, h1.2]; exact hvu'
        by_cases h2 : a = u ∧ b = v
        · rw [h2.1, h2.2]; exact hvu'.symm
        · exact ((adj a b).2 (Or.inl ((a0 a b).2 ⟨hab, h1, h2⟩))).reachable
      intro a ha b hb
      obtain ⟨w⟩ := hT.reach a ha b hb
      induction w with
      | nil => exact Reachable.refl _
      | cons h q ih => exact (step _ _ h).trans (ih (hT.mem_of_adj h.symm) hb)
  have le1 : T₀ ⊔ edge p u ≤ H :=
    sup_le ((deleteEdges_le _).trans hle) (by rw [edge_le_iff]; exact Or.inr hpu)
  obtain ⟨T', le', tr, dz, dv, dw⟩ := attach t1 le1 hv hz hvz
  have hne : v ≠ u := hvu.ne
  have d1p : deg (T₀ ⊔ edge p u) p = deg T p + 1 := by
    refine deg_eq_succ hpT fun w => ?_
    rw [adj, a0]; grind
  have d1v : deg (T₀ ⊔ edge p u) v + 1 = deg T v := by
    refine (deg_eq_succ (a := u) ?_ fun w => ?_).symm
    · rw [adj, a0]; grind
    · rw [adj, a0]; grind
  have d1u : deg (T₀ ⊔ edge p u) u = deg T u := by
    have hup' : ¬ T₀.Adj u p := fun h => hpT ((a0 _ _).1 h).1.symm
    have huv' : ¬ T₀.Adj u v := fun h => hbr h.symm.reachable
    rw [deg_eq_succ (G' := T₀) (a := p) hup' fun w => by rw [adj]; grind,
      deg_eq_succ (G := T) (G' := T₀) (a := v) huv' fun w => by have := hvu.symm; rw [a0]; grind]
  refine ⟨T', le', tr, dz, ?_, ?_⟩
  · rw [dw p hp hvp.symm, d1p]
  · intro w hw hwp
    by_cases hwv : w = v
    · subst hwv; rw [dv, d1v]
    rw [dw w hw hwv]
    by_cases hwu : w = u
    · subst hwu; exact d1u
    exact deg_congr fun x => by rw [adj, a0]; grind

lemma deg_split (G : SimpleGraph V) (U : Finset V) (v : V) :
    deg G v = degIn G U v + degIn G Uᶜ v := by
  unfold deg degIn
  rw [← card_union_of_disjoint]
  · congr 1; ext w; simp; tauto
  · exact disjoint_filter_filter disjoint_compl_right

/-- **Insertion lemma.** Let `T` be a tree in `H` with vertex set `U`, `p ∈ U`, `z ∉ U`.
Suppose `p ~ z`, or `d(p)+d(z) ≥ |V| + ε` and `d_R(p) + d_R(z) + b(z) ≤ |R| + ε`, where `R = V \ U`
and `b(z) = ∑ (2 - d_T(v))` over the neighbours `v` of `z` in `U`. Then `H` has a tree on `U ∪ {z}` in
which `z` is a leaf, the degree of `p` is one larger, and all other degrees are unchanged. -/
theorem insertion {ε : ℕ} (hT : IsTreeOn T U) (hle : T ≤ H) (hp : p ∈ U) (hz : z ∉ U)
    (h : H.Adj p z ∨ (Fintype.card V + ε ≤ deg H p + deg H z ∧
      (degIn H Uᶜ p + degIn H Uᶜ z : ℤ) + ∑ v ∈ U with H.Adj z v, (2 - (deg T v : ℤ))
        ≤ (#Uᶜ : ℤ) + ε)) :
    ∃ T' ≤ H, IsTreeOn T' (insert z U) ∧ deg T' z = 1 ∧ deg T' p = deg T p + 1 ∧
      ∀ v ∈ U, v ≠ p → deg T' v = deg T v := by
  by_cases hpz : H.Adj p z
  · exact attach hT hle hp hz hpz
  obtain ⟨hsum, hb⟩ := h.resolve_left hpz
  by_contra hno
  have noex : ∀ u v, T.Adj v u → T.dist p u = T.dist p v + 1 → H.Adj z v → ¬ H.Adj p u := by
    intro u v hvu hd hzv hpu
    exact hno (exchange hT hle hp hz hvu hd (fun e => hpz (e ▸ hzv.symm)) hpu.ne' hpu hzv.symm)
  let N : Finset V := {v ∈ U | H.Adj z v}
  let ch : V → Finset V := fun v => {u | T.Adj v u ∧ T.dist p u = T.dist p v + 1}
  have hch : ∀ v ∈ N, (#(ch v) : ℤ) = deg T v - 1 := by
    intro v hv
    obtain ⟨hvU, hzv⟩ := mem_filter.1 hv
    have hvp : p ≠ v := fun e => hpz (e ▸ hzv.symm)
    -- the unique parent of `v`
    obtain ⟨q, hq, hql⟩ := (hT.reach p hp v hvU).exists_path_of_dist
    have hnil : ¬ q.Nil := Walk.not_nil_of_ne hvp
    have hadj : T.Adj q.penultimate v := q.adj_penultimate hnil
    have hw := hT.mem_of_adj hadj
    have hdw : T.dist p v = T.dist p q.penultimate + 1 := by
      rcases hT.acyclic.dist_eq_dist_add_one_of_adj_of_reachable p hadj (hT.reach p hp _ hw) with e | e
      · exfalso
        have h1 : T.dist p q.penultimate ≤ q.dropLast.length := dist_le _
        have h2 : q.dropLast.length ≤ q.length := by simp
        omega
      · exact e
    have : ({w | T.Adj v w} : Finset V) = insert q.penultimate (ch v) := by
      ext w
      simp only [ch, mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hvw
        rcases hT.acyclic.dist_eq_dist_add_one_of_adj_of_reachable p hvw (hT.reach p hp _ hvU) with e | e
        · left
          exact parent_unique hT.acyclic hvw.symm hadj (hT.reach p hp _ (hT.mem_of_adj hvw.symm))
            (hT.reach p hp _ hw) e hdw
        · exact Or.inr ⟨hvw, e⟩
      · rintro (rfl | e)
        · exact hadj.symm
        · exact e.1
    rw [deg, this, card_insert_of_notMem]
    · push_cast; ring
    · simp only [ch, mem_filter, mem_univ, true_and]; intro e; omega
  have hdisj : (N : Set V).PairwiseDisjoint ch := by
    intro v hv v' hv' hne
    refine disjoint_left.2 fun u hu hu' => hne ?_
    simp only [ch, mem_filter, mem_univ, true_and] at hu hu'
    exact parent_unique hT.acyclic hu.1 hu'.1 (hT.reach p hp _ (hT.mem_of_adj hu.1))
      (hT.reach p hp _ (hT.mem_of_adj hu'.1)) hu.2 hu'.2
  let X : Finset V := {u ∈ U | H.Adj p u}
  have hXC : Disjoint X (N.biUnion ch) := by
    refine disjoint_left.2 fun u hu hu' => ?_
    obtain ⟨v, hv, huv⟩ := mem_biUnion.1 hu'
    simp only [ch, mem_filter, mem_univ, true_and] at huv
    exact noex u v huv.1 huv.2 (mem_filter.1 hv).2 (mem_filter.1 hu).2
  have hsub : X ∪ N.biUnion ch ⊆ U.erase p := by
    intro u hu
    rcases mem_union.1 hu with hu | hu
    · exact mem_erase.2 ⟨(mem_filter.1 hu).2.ne', (mem_filter.1 hu).1⟩
    · obtain ⟨v, hv, huv⟩ := mem_biUnion.1 hu
      simp only [ch, mem_filter, mem_univ, true_and] at huv
      refine mem_erase.2 ⟨?_, hT.mem_of_adj huv.1.symm⟩
      rintro rfl
      rw [dist_self] at huv; omega
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hXC, card_biUnion hdisj, card_erase_of_mem hp] at hc
  have hU : 0 < #U := card_pos.2 ⟨p, hp⟩
  have hS : ((∑ v ∈ N, #(ch v) : ℕ) : ℤ) = #N - ∑ v ∈ N, (2 - (deg T v : ℤ)) := by
    push_cast
    rw [sum_congr rfl hch, sum_sub_distrib, sum_sub_distrib]
    simp; ring
  have e1 : deg H p = #X + degIn H Uᶜ p := deg_split H U p
  have e2 : deg H z = #N + degIn H Uᶜ z := deg_split H U z
  have e3 : #U + #Uᶜ = Fintype.card V := card_add_card_compl U
  change (degIn H Uᶜ p + degIn H Uᶜ z : ℤ) + ∑ v ∈ N, (2 - (deg T v : ℤ)) ≤ (#Uᶜ : ℤ) + ε at hb
  omega

end OreTrees
