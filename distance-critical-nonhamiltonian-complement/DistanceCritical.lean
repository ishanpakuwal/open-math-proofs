import Mathlib

/-!
# A 17-vertex distance-critical graph whose complement is not Hamiltonian
(Tauscheck, PhD thesis, University of South Carolina 2024, Question 6.5)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed.
-/

open Finset

namespace DistCrit

/-- Vertices: `a_{xy}` is `3x+y` (0–8), `b_x` is `9+x` (9–11), `b_{3+y}` is `12+y` (12–14), `c₁ = 15`, `c₂ = 16`. -/
def adjB (u v : Fin 17) : Bool :=
  (u.val < 9 && v.val < 9 && u != v) ||
  (u.val < 9 && (v.val == 9 + u.val / 3 || v.val == 12 + u.val % 3)) ||
  (v.val < 9 && (u.val == 9 + v.val / 3 || u.val == 12 + v.val % 3)) ||
  (u.val == 15 && (9 ≤ v.val && v.val ≤ 11 || v.val == 16)) || (v.val == 15 && (9 ≤ u.val && u.val ≤ 11 || u.val == 16)) ||
  (u.val == 16 && (12 ≤ v.val && v.val ≤ 14)) || (v.val == 16 && (12 ≤ u.val && u.val ≤ 14))

def G : SimpleGraph (Fin 17) where
  Adj u v := adjB u v = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (adjB u v = true))

/-- A connected graph is distance-critical if deleting any vertex changes the distance
between some two of the remaining vertices (`edist` is `⊤` for vertices in different components). -/
def DistanceCritical {V : Type*} (H : SimpleGraph V) : Prop :=
  H.Connected ∧ ∀ v : V, ∃ u w : {x : V // x ≠ v}, (H.comap (Subtype.val : {x : V // x ≠ v} → V)).edist u w ≠ H.edist u w

lemma dist_table : ∀ u v : Fin 17, u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by decide +kernel

lemma private_pair : ∀ v : Fin 17, ∃ u w : Fin 17, u ≠ v ∧ w ≠ v ∧ u ≠ w ∧ ¬ G.Adj u w ∧ G.Adj u v ∧ G.Adj w v ∧
    ∀ z, G.Adj u z → G.Adj w z → z = v := by decide +kernel

theorem distance_critical : DistanceCritical G := by
  constructor
  · haveI : Nonempty (Fin 17) := ⟨0⟩
    refine ⟨fun u v => ?_⟩
    rcases dist_table u v with rfl | h | ⟨w, h1, h2⟩
    · exact SimpleGraph.Reachable.refl _
    · exact h.reachable
    · exact h1.reachable.trans h2.reachable
  · intro v
    obtain ⟨u, w, hu, hw, huw, hn, h1, h2, h3⟩ := private_pair v
    refine ⟨⟨u, hu⟩, ⟨w, hw⟩, ?_⟩
    have e : G.edist u w = 2 := SimpleGraph.edist_eq_two_iff.mpr ⟨huw, hn, ⟨v, h1, h2⟩⟩
    rw [e]
    intro h
    obtain ⟨_, _, z, hz⟩ := SimpleGraph.edist_eq_two_iff.mp h
    exact z.2 (h3 z.1 hz.1 hz.2)

/-- In a Hamiltonian graph on `n > 1` vertices, an independent set has at most `n/2` elements. -/
lemma indep_bound {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} (hc : 1 < Fintype.card V) (h : H.IsHamiltonian)
    (s : Finset V) (hs : ∀ u ∈ s, ∀ v ∈ s, ¬ H.Adj u v) : 2 * #s ≤ Fintype.card V := by
  obtain ⟨a, p, hp⟩ := h hc.ne'
  have hl : p.length = Fintype.card V := hp.length_eq
  -- `p.getVert` on `1..n` enumerates the vertices
  have hinj : Set.InjOn p.getVert {i | 1 ≤ i ∧ i ≤ p.length} := hp.isCycle.getVert_injOn
  let S := (Icc 1 p.length).filter fun i => p.getVert i ∈ s
  have himg : (Icc 1 p.length).image p.getVert = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn (by intro i hi j hj; simp only [coe_Icc, Set.mem_Icc] at hi hj; exact hinj hi hj), Nat.card_Icc, hl]; omega
  have hS : #S = #s := by
    apply card_bij (fun i _ => p.getVert i)
    · intro i hi; exact (mem_filter.mp hi).2
    · intro i hi j hj e
      have h1 := mem_Icc.mp (mem_filter.mp hi).1; have h2 := mem_Icc.mp (mem_filter.mp hj).1
      exact hinj h1 h2 e
    · intro v hv
      have : v ∈ (Icc 1 p.length).image p.getVert := himg ▸ mem_univ v
      obtain ⟨i, hi, rfl⟩ := mem_image.mp this
      exact ⟨i, mem_filter.mpr ⟨hi, hv⟩, rfl⟩
  have hloop : p.getVert 0 = p.getVert p.length := by simp
  let σ : ℕ → ℕ := fun i => if i = p.length then 1 else i+1
  have hσ : Set.InjOn σ S := by
    intro i hi j hj e
    have h1 := mem_Icc.mp (mem_filter.mp hi).1; have h2 := mem_Icc.mp (mem_filter.mp hj).1
    simp only [σ] at e; split_ifs at e <;> omega
  have hd : Disjoint S (S.image σ) := by
    rw [disjoint_left]
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj'
    have h1 := mem_Icc.mp (mem_filter.mp hi).1
    have h2 := (mem_filter.mp hi).2
    have h3 := (mem_filter.mp hj).2
    by_cases e : i = p.length
    · simp only [σ, if_pos e] at h3
      rw [e, ← hloop] at h2
      exact hs _ h2 _ h3 (p.adj_getVert_succ (by omega))
    · simp only [σ, if_neg e] at h3
      exact hs _ h2 _ h3 (p.adj_getVert_succ (by omega))
  have : #(S ∪ S.image σ) ≤ #(Icc 1 p.length) := by
    apply card_le_card
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have h1 := mem_Icc.mp (mem_filter.mp hi).1
      simp only [σ, mem_Icc]; split_ifs <;> omega
  rw [card_union_of_disjoint hd, card_image_of_injOn hσ, hS, Nat.card_Icc] at this
  omega

theorem compl_not_hamiltonian : ¬ Gᶜ.IsHamiltonian := by
  intro h
  have := indep_bound (by simp) h (univ.filter fun v : Fin 17 => v.val < 9) (by
    intro u hu v hv hadj
    rw [SimpleGraph.compl_adj] at hadj
    have : ∀ u v : Fin 17, u.val < 9 → v.val < 9 → u ≠ v → G.Adj u v := by decide +kernel
    exact hadj.2 (this u v (by simpa using hu) (by simpa using hv) hadj.1))
  rw [show #(univ.filter fun v : Fin 17 => v.val < 9) = 9 by decide] at this
  simp at this

/-- **Theorem.** There is a distance-critical graph on 17 vertices whose complement is not Hamiltonian. -/
theorem main : ∃ H : SimpleGraph (Fin 17), DistanceCritical H ∧ ¬ Hᶜ.IsHamiltonian :=
  ⟨G, distance_critical, compl_not_hamiltonian⟩

/-- the listed edges: 61 of them -/
theorem edge_count : #(univ.filter fun e : Fin 17 × Fin 17 => e.1 < e.2 ∧ G.Adj e.1 e.2) = 61 := by decide +kernel

end DistCrit

#print axioms DistCrit.main
