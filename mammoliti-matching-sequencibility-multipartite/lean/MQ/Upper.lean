import MQ.Defs
open Finset

namespace MQ

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- the vertex set of an edge -/
def vs (e : Sym2 W) : Finset W := univ.filter (· ∈ e)

lemma card_vs {e : Sym2 W} (he : ¬ e.IsDiag) : (vs e).card = 2 := by
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa using he
    have : vs s(a, b) = {a, b} := by ext v; simp [vs]
    rw [this, card_pair hab]

lemma disj_vs {e f : Sym2 W} (h : Disj e f) : Disjoint (vs e) (vs f) := by
  rw [Finset.disjoint_left]; intro v hv hv'
  simp only [vs, mem_filter, mem_univ, true_and] at hv hv'
  exact h v hv hv'

lemma eq_of_vs {e f : Sym2 W} (h : vs e = vs f) : e = f := by
  apply Sym2.ext; intro v
  have := congrArg (v ∈ ·) h
  simpa [vs] using this

/-- No linear order of the edges of a graph on `2k` vertices has `k` consecutive edges
always forming a matching, if there are more than `k` edges. -/
theorem upper (G : SimpleGraph W) [Fintype G.edgeSet] (k : ℕ) (hcard : Fintype.card W = 2 * k)
    (L : List (Sym2 W)) (hL : IsOrder G L) (hlen : k < L.length) : ¬ LinValid k L := by
  intro hv
  have hk : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    -- with no vertices there are no edges
    have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil L hne
    have : e ∈ G.edgeFinset := by rw [← hL.2]; exact List.mem_toFinset.mpr he
    rw [SimpleGraph.mem_edgeFinset] at this
    induction e using Sym2.ind with
    | h a b =>
      have : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨a⟩
      omega
  have hdiag : ∀ (i : ℕ) (hi : i < L.length), ¬ (L[i]).IsDiag := by
    intro i hi
    have : L[i] ∈ G.edgeFinset := by rw [← hL.2]; exact List.mem_toFinset.mpr (List.getElem_mem hi)
    rw [SimpleGraph.mem_edgeFinset] at this
    exact G.not_isDiag_of_mem_edgeSet this
  -- A = vertices of L[1..k-1]
  let A : Finset W := (range (k-1)).biUnion (fun i => if h : i + 1 < L.length then vs L[i+1] else ∅)
  have hA : A.card = 2 * (k-1) := by
    rw [card_biUnion]
    · rw [Finset.sum_congr rfl (g := fun _ => 2)]
      · simp; ring
      · intro i hi; simp at hi
        rw [dif_pos (by omega)]; exact card_vs (hdiag _ _)
    · intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      show Disjoint (if h : i + 1 < L.length then vs L[i + 1] else ∅) (if h : j + 1 < L.length then vs L[j + 1] else ∅)
      rw [dif_pos (by omega), dif_pos (by omega)]
      rcases lt_or_gt_of_ne hij with h | h
      · exact disj_vs (hv (i+1) (j+1) (by omega) (by omega) (by omega))
      · exact (disj_vs (hv (j+1) (i+1) (by omega) (by omega) (by omega))).symm
  have h0A : Disjoint (vs L[0]) A := by
    rw [disjoint_biUnion_right]; intro i hi; simp at hi
    rw [dif_pos (by omega)]
    exact disj_vs (hv 0 (i+1) (by omega) (by omega) (by omega))
  have hkA : Disjoint (vs L[k]) A := by
    rw [disjoint_biUnion_right]; intro i hi; simp at hi
    rw [dif_pos (by omega)]
    exact (disj_vs (hv (i+1) k (by omega) (by omega) (by omega))).symm
  have hunion : vs L[0] ∪ A = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint h0A, hA, card_vs (hdiag 0 (by omega)), hcard]; omega
  have hsub : vs L[k] ⊆ vs L[0] := by
    intro v hv'
    have : v ∈ vs L[0] ∪ A := by rw [hunion]; exact mem_univ v
    rcases mem_union.mp this with h | h
    · exact h
    · exact absurd h (Finset.disjoint_left.mp hkA hv')
  have heq : vs L[k] = vs L[0] :=
    eq_of_subset_of_card_le hsub (by rw [card_vs (hdiag k hlen), card_vs (hdiag 0 (by omega))])
  have := eq_of_vs heq
  have hinj := List.nodup_iff_injective_get.mp hL.1
  have : (⟨k, hlen⟩ : Fin L.length) = ⟨0, by omega⟩ := hinj (by simpa using this)
  simp at this; omega

end MQ
