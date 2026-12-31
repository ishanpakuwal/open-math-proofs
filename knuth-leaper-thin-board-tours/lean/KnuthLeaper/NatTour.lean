import KnuthLeaper.Defs
import KnuthLeaper.Tour

namespace KL

/-- Leaper move on pairs of naturals. -/
def M (k : ℕ) (a b : ℕ × ℕ) : Prop :=
  (Nat.dist a.1 b.1 = 1 ∧ Nat.dist a.2 b.2 = 2*k) ∨ (Nat.dist a.1 b.1 = 2*k ∧ Nat.dist a.2 b.2 = 1)

theorem hasTour_of_natList (k n : ℕ) (l : List (ℕ × ℕ))
    (hb : ∀ p ∈ l, p.1 < n ∧ p.2 < 2*k+1) (hc : l.IsChain (M k))
    (hclose : ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, M k a b)
    (hcov : ∀ x y, x < n → y < 2*k+1 → (x, y) ∈ l) (hlen : l.length = n * (2*k+1))
    (h3 : 3 ≤ l.length) : HasTour k n := by
  classical
  set f : (p : ℕ × ℕ) → (p.1 < n ∧ p.2 < 2*k+1) → Fin n × Fin (2*k+1) :=
    fun p hp => (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  set l' := l.pmap f hb
  have hne : l ≠ [] := by intro h; rw [h] at h3; simp at h3
  have hne' : l' ≠ [] := by simpa [l'] using hne
  have hc' : l'.IsChain (leaperGraph k n).Adj :=
    List.isChain_pmap_of_isChain (f := f) (S := (leaperGraph k n).Adj) (fun a b ha hb h => h) hc hb
  have hcov' : ∀ v, v ∈ l' := by
    intro v
    rw [List.mem_pmap]
    exact ⟨(v.1, v.2), hcov _ _ v.1.isLt v.2.isLt, rfl⟩
  have hlen' : l'.length = Fintype.card (Fin n × Fin (2*k+1)) := by
    simp [l', hlen]
  unfold HasTour
  refine ham_of_list l' hne' hc' ?_ (nodup_of_cover l' hcov' hlen') hcov' (by simpa [l'] using h3)
  rw [List.getLast_pmap, List.head_pmap]
  exact hclose _ (by rw [List.getLast?_eq_some_getLast hne]; rfl) _ (by rw [List.head?_eq_some_head hne]; rfl)

end KL
