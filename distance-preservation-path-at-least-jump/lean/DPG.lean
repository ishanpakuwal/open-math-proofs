import Mathlib

/-!
# Distance preservation games on a path: "at least" distances, no jump-stable allocation

Topology: the path `pathGraph 5` (vertices `0, …, 4`). Three agents `0, 1, 2`.
Agent `a` is interested only in agent `a + 1 (mod 3)`, with the "at least 3" distance
function: its cost is `3 - dist` when the distance is below 3, and `0` otherwise
(natural-number subtraction). A jump moves one agent to an empty vertex.
-/

namespace DPG

open SimpleGraph

/-- distance in the path graph is the difference of the labels -/
theorem pathGraph_dist {n : ℕ} (u v : Fin n) : (pathGraph n).dist u v = Nat.dist u.val v.val := by
  apply le_antisymm
  · -- a walk of the right length
    have key : ∀ k : ℕ, ∀ u v : Fin n, u.val + k = v.val → ∃ p : (pathGraph n).Walk u v, p.length = k := by
      intro k
      induction k with
      | zero => intro u v h; have : u = v := Fin.ext (by omega); subst this; exact ⟨Walk.nil, rfl⟩
      | succ k ih =>
        intro u v h
        have hw : u.val + 1 < n := by omega
        obtain ⟨p, hp⟩ := ih ⟨u.val + 1, hw⟩ v (by simp; omega)
        have hadj : (pathGraph n).Adj u ⟨u.val + 1, hw⟩ := pathGraph_adj.2 (Or.inl rfl)
        exact ⟨Walk.cons hadj p, by simp [hp]⟩
    rcases le_total u.val v.val with h | h
    · obtain ⟨p, hp⟩ := key (v.val - u.val) u v (by omega)
      calc (pathGraph n).dist u v ≤ p.length := dist_le p
        _ = Nat.dist u.val v.val := by rw [hp]; unfold Nat.dist; omega
    · obtain ⟨p, hp⟩ := key (u.val - v.val) v u (by omega)
      rw [SimpleGraph.dist_comm]
      calc (pathGraph n).dist v u ≤ p.length := dist_le p
        _ = Nat.dist u.val v.val := by rw [hp]; unfold Nat.dist; omega
  · -- every walk is at least that long
    have low : ∀ (u v : Fin n) (p : (pathGraph n).Walk u v), Nat.dist u.val v.val ≤ p.length := by
      intro u v p
      induction p with
      | nil => simp
      | cons h p ih =>
        rw [pathGraph_adj] at h
        simp only [Walk.length_cons]
        unfold Nat.dist at *
        omega
    have hr : (pathGraph n).Reachable u v := preconnected_pathGraph n u v
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    rw [← hp]; exact low u v p

/-- the demanded partner of agent `a` -/
def nxt (a : Fin 3) : Fin 3 := a + 1

/-- cost of agent `a`: "at least 3" from `nxt a`, measured in the topology -/
noncomputable def cost (π : Fin 3 → Fin 5) (a : Fin 3) : ℕ :=
  3 - (pathGraph 5).dist (π a) (π (nxt a))

/-- computable version of the cost -/
def costN (π : Fin 3 → Fin 5) (a : Fin 3) : ℕ := 3 - Nat.dist (π a).val (π (nxt a)).val

lemma cost_eq (π : Fin 3 → Fin 5) (a : Fin 3) : cost π a = costN π a := by
  simp [cost, costN, pathGraph_dist]

theorem finite_check : ∀ π : Fin 3 → Fin 5, Function.Injective π →
    ∃ a : Fin 3, ∃ v : Fin 5, (∀ b, π b ≠ v) ∧ costN (Function.update π a v) a < costN π a := by
  decide +kernel

/-- **Main theorem.** No allocation is jump stable. -/
theorem no_jump_stable (π : Fin 3 → Fin 5) (hπ : Function.Injective π) :
    ∃ a : Fin 3, ∃ v : Fin 5, v ∉ Set.range π ∧ cost (Function.update π a v) a < cost π a := by
  obtain ⟨a, v, hv, hlt⟩ := finite_check π hπ
  refine ⟨a, v, ?_, ?_⟩
  · rintro ⟨b, hb⟩; exact hv b hb
  · rw [cost_eq, cost_eq]; exact hlt

end DPG
