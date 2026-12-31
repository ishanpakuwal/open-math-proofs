import KnuthLeaper.Four

/-! Component lemma for n = 8k: forced zigzags and the three options per component. -/

namespace KL

open Finset

variable {k : ℕ}

/-- The cell with coordinates (x, y), reduced into range. -/
def mk (k n x y : ℕ) (hn : 0 < n) : Fin n × Fin (2*k+1) :=
  (⟨x % n, Nat.mod_lt _ hn⟩, ⟨y % (2*k+1), Nat.mod_lt _ (by omega)⟩)

lemma mk_val {n x y : ℕ} (hn : 0 < n) (hx : x < n) (hy : y < 2*k+1) :
    ((mk k n x y hn).1 : ℕ) = x ∧ ((mk k n x y hn).2 : ℕ) = y :=
  ⟨Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy⟩

lemma eq_mk {n : ℕ} (hn : 0 < n) (z : Fin n × Fin (2*k+1)) : z = mk k n z.1 z.2 hn := by
  ext
  · simp [mk, Nat.mod_eq_of_lt z.1.isLt]
  · simp [mk, Nat.mod_eq_of_lt z.2.isLt]

lemma mk_inj {n x y x' y' : ℕ} (hn : 0 < n) (hx : x < n) (hy : y < 2*k+1) (hx' : x' < n)
    (hy' : y' < 2*k+1) : mk k n x y hn = mk k n x' y' hn ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have h1 := congrArg (fun z => (z.1 : ℕ)) h
    have h2 := congrArg (fun z => (z.2 : ℕ)) h
    simp only [(mk_val hn hx hy).1, (mk_val hn hx' hy').1, (mk_val hn hx hy).2,
      (mk_val hn hx' hy').2] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

section tour
variable {n : ℕ} {v : Fin n × Fin (2*k+1)} (p : (leaperGraph k n).Walk v v)

/-- If a cell has at most two board neighbours `b`, `c` (distinct), both edges are on the tour. -/
lemma forced_pair (hp : p.IsHamiltonianCycle) (a b c : Fin n × Fin (2*k+1)) (hbc : b ≠ c)
    (hnb : ∀ z, (leaperGraph k n).Adj a z → z = b ∨ z = c) :
    s(a, b) ∈ p.edges ∧ s(a, c) ∈ p.edges := by
  classical
  have hd := ham_deg_two p hp a
  have hsub : univ.filter (fun x => s(a, x) ∈ p.edges) ⊆ {b, c} := by
    intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
    rcases hnb x (p.adj_of_mem_edges hx) with rfl | rfl <;> simp
  have heq := eq_of_subset_of_card_le hsub (by rw [hd, card_pair hbc])
  have hb : b ∈ univ.filter (fun x => s(a, x) ∈ p.edges) := by rw [heq]; simp
  have hc : c ∈ univ.filter (fun x => s(a, x) ∈ p.edges) := by rw [heq]; simp
  simp only [mem_filter, mem_univ, true_and] at hb hc
  exact ⟨hb, hc⟩

/-- A cell with two known tour edges has no other. -/
lemma saturated (hp : p.IsHamiltonianCycle) (a b c : Fin n × Fin (2*k+1)) (hbc : b ≠ c)
    (hb : s(a, b) ∈ p.edges) (hc : s(a, c) ∈ p.edges) :
    ∀ z, s(a, z) ∈ p.edges → z = b ∨ z = c := by
  classical
  intro z hz
  have hd := ham_deg_two p hp a
  by_contra h; push Not at h
  have hsub : ({b, c, z} : Finset _) ⊆ univ.filter (fun x => s(a, x) ∈ p.edges) := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    simp only [mem_filter, mem_univ, true_and]
    rcases hx with rfl | rfl | rfl <;> assumption
  have := card_le_card hsub
  rw [hd, card_insert_of_notMem (by simp [hbc, Ne.symm h.1]), card_pair (Ne.symm h.2)] at this
  omega

end tour

end KL
