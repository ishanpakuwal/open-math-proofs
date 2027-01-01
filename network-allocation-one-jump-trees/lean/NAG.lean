import Mathlib

/-!
# Network allocation games: no 1-jump-stable allocation on a tree

Topology: the double star on `Fin 8`. Centres `0` and `1` are adjacent;
`5, 6, 7` are leaves of `0`; `2, 3, 4` are leaves of `1`.
Five agents with the same utility function `u`, where
`u 2 > u 0 > u 1 > u 3` (the value at `4` is arbitrary).
An agent's utility is `u` of the number of agents on neighbouring vertices;
a 1-jump moves an agent to an empty neighbouring vertex.
-/

namespace NAG

/-- adjacency of the double star -/
def adj (v w : Fin 8) : Bool :=
  (v.val = 0 && w.val = 1) || (v.val = 1 && w.val = 0) ||
  (v.val = 0 && (w.val = 5 || w.val = 6 || w.val = 7)) ||
  (w.val = 0 && (v.val = 5 || v.val = 6 || v.val = 7)) ||
  (v.val = 1 && (w.val = 2 || w.val = 3 || w.val = 4)) ||
  (w.val = 1 && (v.val = 2 || v.val = 3 || v.val = 4))

/-- the graph is a tree -/
def G : SimpleGraph (Fin 8) where
  Adj v w := adj v w = true
  symm := ⟨by intro v w h; revert v w; decide⟩
  loopless := ⟨by intro v h; revert v h; decide⟩

instance : DecidableRel G.Adj := fun v w => inferInstanceAs (Decidable (adj v w = true))

theorem G_connected : G.Connected := by
  have h0 : ∀ v : Fin 8, G.Reachable 0 v := by
    have e01 : G.Adj 0 1 := by decide
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact e01.reachable
    all_goals first
      | exact e01.reachable.trans (SimpleGraph.Adj.reachable (by decide))
      | exact SimpleGraph.Adj.reachable (by decide)
  exact ⟨fun v w => (h0 v).symm.trans (h0 w)⟩

theorem G_edges : G.edgeFinset.card = 7 := by decide

theorem G_isTree : G.IsTree :=
  (SimpleGraph.isTree_iff_connected_and_card).2 ⟨G_connected, by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, G_edges]; simp⟩

/-- number of occupied neighbours of `v` when the occupied set is `S` -/
def cnt (S : Finset (Fin 8)) (v : Fin 8) : ℕ := (S.filter (fun w => adj v w)).card

/-- pairs `(a, b)` with `u a < u b` forced by `u 2 > u 0 > u 1 > u 3` -/
def good (a b : ℕ) : Bool :=
  (a, b) ∈ [(0, 2), (1, 2), (3, 2), (1, 0), (3, 0), (3, 1)]

theorem set_lemma : ∀ S : Finset (Fin 8), S.card = 5 →
    ∃ v ∈ S, ∃ z, adj v z = true ∧ z ∉ S ∧ good (cnt S v) (cnt (S.erase v) z) = true := by
  decide +kernel

theorem good_lt (u : ℕ → ℝ) (h1 : u 0 < u 2) (h2 : u 1 < u 0) (h3 : u 3 < u 1)
    (a b : ℕ) (h : good a b = true) : u a < u b := by
  simp only [good, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false,
    decide_eq_true_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    linarith

/-- utility count of agent `i` under allocation `π`, as in the paper -/
def nbrs (π : Fin 5 → Fin 8) (i : Fin 5) : ℕ :=
  (Finset.univ.filter (fun j => adj (π i) (π j))).card

lemma card_filter_image (π : Fin 5 → Fin 8) (hπ : Function.Injective π) (p : Fin 8 → Bool) :
    (Finset.univ.filter (fun j => p (π j) = true)).card =
      ((Finset.univ.image π).filter (fun w => p w = true)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ hπ]

/-- **Main theorem.** Every allocation of the five agents admits a profitable 1-jump. -/
theorem no_one_jump_stable (u : ℕ → ℝ) (h1 : u 0 < u 2) (h2 : u 1 < u 0) (h3 : u 3 < u 1)
    (π : Fin 5 → Fin 8) (hπ : Function.Injective π) :
    ∃ i : Fin 5, ∃ z : Fin 8, G.Adj (π i) z ∧ z ∉ Set.range π ∧
      u (nbrs π i) < u (nbrs (Function.update π i z) i) := by
  set S := Finset.univ.image π with hS
  have hcard : S.card = 5 := by
    rw [hS, Finset.card_image_of_injective _ hπ]; simp
  obtain ⟨v, hv, z, hvz, hz, hg⟩ := set_lemma S hcard
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  have hzr : z ∉ Set.range π := by
    rintro ⟨j, rfl⟩; exact hz (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  refine ⟨i, z, hvz, hzr, ?_⟩
  have hπ' : Function.Injective (Function.update π i z) := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · subst ha; simp [Function.update_of_ne hb] at hab; exact absurd ⟨b, hab.symm⟩ hzr
    · subst hb; simp [Function.update_of_ne ha] at hab; exact absurd ⟨a, hab⟩ hzr
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab; exact hπ hab
  have e1 : nbrs π i = cnt S (π i) := by
    unfold nbrs cnt; exact card_filter_image π hπ (fun w => adj (π i) w)
  have himg : Finset.univ.image (Function.update π i z) = insert z (S.erase (π i)) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, hS]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj; simp
      · right; rw [Function.update_of_ne hj]
        exact ⟨fun h => hj (hπ h), j, rfl⟩
    · rintro (rfl | ⟨hne, j, rfl⟩)
      · exact ⟨i, by simp⟩
      · have hj : j ≠ i := fun h => hne (h ▸ rfl)
        exact ⟨j, by rw [Function.update_of_ne hj]⟩
  have e2 : nbrs (Function.update π i z) i = cnt (S.erase (π i)) z := by
    unfold nbrs
    rw [card_filter_image _ hπ' (fun w => adj ((Function.update π i z) i) w), himg]
    simp only [Function.update_self]
    unfold cnt
    rw [Finset.filter_insert]
    have hl : ∀ w : Fin 8, adj w w = false := by decide
    simp [hl z]
  rw [e1, e2]
  exact good_lt u h1 h2 h3 _ _ hg

end NAG
