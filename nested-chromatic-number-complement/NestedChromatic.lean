import Mathlib

/-!
# Nested colourings: `χ_N(G) + χ_N(Gᶜ) ≥ n` (Cook 2013, Conjecture 3.9)

D. Cook II, *Nested colourings of graphs*, arXiv:1306.0140, Definitions 2.1 and 2.2:

* `u` is a *weak duplicate* of `v` if `N(u) ⊆ N(v)`.
* An independent set `I` is *nested* if its vertices can be linearly ordered so that `v ≤ u`
  implies that `u` is a weak duplicate of `v`. A linear order on a finite set is given here by an
  injective ranking `f : V → ℕ` on `I`.
* A *nested colouring* with `k` colours is a map `C : V → Fin k` whose colour classes are nested
  independent sets; `χ_N(G)` is the least such `k`.
-/

open Finset

namespace NestedColouring

variable {V : Type*} (G : SimpleGraph V)

/-- `u` is a weak duplicate of `v`: `N(u) ⊆ N(v)` (Definition 2.1). -/
def WeakDup (u v : V) : Prop := G.neighborSet u ⊆ G.neighborSet v

/-- A nested independent set (Definition 2.1). -/
def IsNestedIndep (I : Set V) : Prop :=
  G.IsIndepSet I ∧ ∃ f : V → ℕ, Set.InjOn f I ∧ ∀ u ∈ I, ∀ v ∈ I, f v ≤ f u → WeakDup G u v

/-- A nested colouring with `k` colours (Definition 2.2): every colour class is a nested
independent set (so in particular the colouring is proper). -/
def IsNestedColouring {k : ℕ} (C : V → Fin k) : Prop :=
  ∀ i, IsNestedIndep G {v | C v = i}

/-- The nested chromatic number `χ_N(G)` (Definition 2.2). -/
noncomputable def chiN : ℕ := sInf {k | ∃ C : V → Fin k, IsNestedColouring G C}

variable [Fintype V]

/-- Nested colourings exist: give every vertex its own colour. -/
lemma exists_nested : ∃ C : V → Fin (Fintype.card V), IsNestedColouring G C := by
  classical
  let e := Fintype.equivFin V
  refine ⟨e, fun i => ⟨?_, fun _ => 0, ?_, ?_⟩⟩
  · intro u hu v hv huv; simp only [Set.mem_setOf_eq] at hu hv
    exact absurd (e.injective (hu.trans hv.symm)) huv
  · intro u hu v hv _; simp only [Set.mem_setOf_eq] at hu hv; exact e.injective (hu.trans hv.symm)
  · intro u hu v hv _; simp only [Set.mem_setOf_eq] at hu hv
    rw [e.injective (hu.trans hv.symm)]; exact subset_rfl

lemma chiN_spec : ∃ C : V → Fin (chiN G), IsNestedColouring G C :=
  Nat.sInf_mem (s := {k | ∃ C : V → Fin k, IsNestedColouring G C}) ⟨_, exists_nested G⟩

/-- `D(G)`: vertices that are a weak duplicate of some other vertex not adjacent to them. -/
noncomputable def D : Finset V :=
  @Finset.filter V (fun u => ∃ v, v ≠ u ∧ ¬ G.Adj u v ∧ WeakDup G u v) (Classical.decPred _) univ

lemma mem_D (u : V) : u ∈ D G ↔ ∃ v, v ≠ u ∧ ¬ G.Adj u v ∧ WeakDup G u v := by
  unfold D; exact (@Finset.mem_filter V _ (Classical.decPred _) univ u).trans (by simp)

/-- Step 1: `χ_N(G) ≥ n - |D(G)|`; indeed any nested colouring is injective outside `D(G)`. -/
lemma card_le_of_nested {k : ℕ} (C : V → Fin k) (hC : IsNestedColouring G C) :
    Fintype.card V - (D G).card ≤ k := by
  classical
  have hinj : Set.InjOn C ↑(univ \ D G) := by
    intro u hu v hv e
    by_contra huv
    simp only [coe_sdiff, coe_univ, Set.mem_diff, Set.mem_univ, mem_coe, true_and] at hu hv
    obtain ⟨hind, f, -, hf⟩ := hC (C u)
    have hu' : u ∈ {w | C w = C u} := rfl
    have hv' : v ∈ {w | C w = C u} := e.symm
    have nadj : ¬ G.Adj u v := fun h => hind hu' hv' huv h
    rcases le_total (f v) (f u) with h | h
    · exact hu (by rw [mem_D]; exact ⟨v, Ne.symm huv, nadj, hf u hu' v hv' h⟩)
    · exact hv (by rw [mem_D]
                   exact ⟨u, huv, fun h' => nadj h'.symm, hf v hv' u hu' h⟩)
  have := card_le_card_of_injOn C (t := (univ : Finset (Fin k))) (fun _ _ => mem_coe.2 (mem_univ _)) hinj
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_univ, Fintype.card_fin] at this
  exact this

lemma chiN_ge : Fintype.card V - (D G).card ≤ chiN G := by
  obtain ⟨C, hC⟩ := chiN_spec G
  exact card_le_of_nested G C hC

/-- Step 3: `D(G)` and `D(Gᶜ)` are disjoint. -/
lemma D_disjoint : Disjoint (D G) (D Gᶜ) := by
  classical
  rw [disjoint_left]
  intro v hv hv'
  rw [mem_D] at hv hv'
  obtain ⟨y, hyv, hny, hNy⟩ := hv
  obtain ⟨w, hwv, hnw, hNw⟩ := hv'
  unfold WeakDup at hNy hNw
  -- `w` is a neighbour of `v` in `G`
  have hvw : G.Adj v w := by
    by_contra h; exact hnw ((SimpleGraph.compl_adj G v w).2 ⟨Ne.symm hwv, h⟩)
  have hyw : G.Adj y w := hNy hvw
  -- `y` is a neighbour of `v` in `Gᶜ`, hence of `w` in `Gᶜ`
  have hvy : Gᶜ.Adj v y := (SimpleGraph.compl_adj G v y).2 ⟨Ne.symm hyv, hny⟩
  have hwy : Gᶜ.Adj w y := hNw hvy
  exact ((SimpleGraph.compl_adj G w y).1 hwy).2 hyw.symm

/-- **Cook's Conjecture 3.9.** For every finite simple graph `G` on `n` vertices,
`χ_N(G) + χ_N(Gᶜ) ≥ n`. -/
theorem chiN_add_chiN_compl : Fintype.card V ≤ chiN G + chiN Gᶜ := by
  classical
  have h1 := chiN_ge G
  have h2 := chiN_ge Gᶜ
  have h3 := card_union_of_disjoint (D_disjoint G)
  have h4 := card_le_univ (D G ∪ D Gᶜ)
  omega

end NestedColouring

#print axioms NestedColouring.chiN_add_chiN_compl
