import KnuthLeaper.Comp8

/-! The 8k board: degree counts in coordinates, forced edges, and closed sets. -/

namespace KL

open Finset

section E8
variable {k : ℕ} {v : Fin (8*k) × Fin (2*k+1)} (p : (leaperGraph k (8*k)).Walk v v)

/-- The tour uses the edge between cells (x, y) and (x', y'). -/
def ed (h0 : 0 < k) (x y x' y' : ℕ) : Prop :=
  s(mk k (8*k) x y (by omega), mk k (8*k) x' y' (by omega)) ∈ p.edges

lemma adj_val {a z : Fin (8*k) × Fin (2*k+1)} (h : (leaperGraph k (8*k)).Adj a z) :
    (Nat.dist a.1 z.1 = 1 ∧ Nat.dist a.2 z.2 = 2*k) ∨ (Nat.dist a.1 z.1 = 2*k ∧ Nat.dist a.2 z.2 = 1) := h

lemma mkv1 {x y : ℕ} (hx : x < 8*k) (hy : y < 2*k+1) : ((mk k (8*k) x y (by omega)).1 : ℕ) = x :=
  (mk_val _ hx hy).1
lemma mkv2 {x y : ℕ} (hx : x < 8*k) (hy : y < 2*k+1) : ((mk k (8*k) x y (by omega)).2 : ℕ) = y :=
  (mk_val _ hx hy).2

variable (h0 : 0 < k)

attribute [local instance] Classical.propDecidable

lemma ed_comm {x y x' y' : ℕ} : ed p h0 x y x' y' ↔ ed p h0 x' y' x y := by
  unfold ed; rw [Sym2.eq_swap]

omit h0 in
/-- Degree two, written over four candidate neighbours. -/
lemma deg4 (hp : p.IsHamiltonianCycle) (a : Fin (8*k) × Fin (2*k+1))
    (w : Fin 4 → Fin (8*k) × Fin (2*k+1)) (P : Fin 4 → Prop) [DecidablePred P]
    (hinj : ∀ i j, P i → P j → w i = w j → i = j)
    (hcov : ∀ z, (leaperGraph k (8*k)).Adj a z → ∃ i, P i ∧ z = w i) :
    ∑ i, (if P i ∧ s(a, w i) ∈ p.edges then 1 else 0) = 2 := by
  classical
  have hd := ham_deg_two p hp a
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  refine Eq.trans ?_ hd
  apply Finset.card_bij (fun i _ => w i)
  · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.2
  · intro i hi j hj h
    simp only [mem_filter, mem_univ, true_and] at hi hj
    exact hinj i j hi.1 hj.1 h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    obtain ⟨i, hi, rfl⟩ := hcov b (p.adj_of_mem_edges hb)
    exact ⟨i, by simp [hi, hb], rfl⟩

/-- Interior cell (1 ≤ y ≤ 2k-1): neighbours (x ± 2k, y ± 1). -/
lemma int_deg (hp : p.IsHamiltonianCycle) {x y : ℕ} (hx : x < 8*k) (hy1 : 1 ≤ y) (hy2 : y + 1 ≤ 2*k) :
    (if 2*k ≤ x ∧ ed p h0 x y (x-2*k) (y-1) then 1 else 0) +
    (if 2*k ≤ x ∧ ed p h0 x y (x-2*k) (y+1) then 1 else 0) +
    (if x + 2*k < 8*k ∧ ed p h0 x y (x+2*k) (y-1) then 1 else 0) +
    (if x + 2*k < 8*k ∧ ed p h0 x y (x+2*k) (y+1) then 1 else 0) = 2 := by
  classical
  have h := deg4 p hp (mk k (8*k) x y (by omega))
    ![mk k (8*k) (x-2*k) (y-1) (by omega), mk k (8*k) (x-2*k) (y+1) (by omega),
      mk k (8*k) (x+2*k) (y-1) (by omega), mk k (8*k) (x+2*k) (y+1) (by omega)]
    ![2*k ≤ x, 2*k ≤ x, x + 2*k < 8*k, x + 2*k < 8*k]
    (by
      intro i j hi hj hij
      fin_cases i <;> fin_cases j <;> simp at hi hj hij ⊢ <;>
        (rw [mk_inj _ (by omega) (by omega) (by omega) (by omega)] at hij; omega))
    (by
      intro z hz
      rw [eq_mk (by omega) z] at hz ⊢
      have hz1 := z.1.isLt; have hz2 := z.2.isLt
      have hd := adj_val hz
      rw [mkv1 hx (by omega), mkv2 hx (by omega), mkv1 hz1 hz2, mkv2 hz1 hz2] at hd
      unfold Nat.dist at hd
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · have : (z.1 : ℕ) + 2*k = x ∨ (z.1 : ℕ) = x + 2*k := by omega
        have h2' : (z.2 : ℕ) + 1 = y ∨ (z.2 : ℕ) = y + 1 := by omega
        rcases this with h | h <;> rcases h2' with h' | h'
        · exact ⟨0, by simp; omega, by simp; rw [mk_inj _ hz1 hz2 (by omega) (by omega)]; omega⟩
        · exact ⟨1, by simp; omega, by simp; rw [mk_inj _ hz1 hz2 (by omega) (by omega)]; omega⟩
        · exact ⟨2, by simp; omega, by simp; rw [mk_inj _ hz1 hz2 (by omega) (by omega)]; omega⟩
        · exact ⟨3, by simp; omega, by simp; rw [mk_inj _ hz1 hz2 (by omega) (by omega)]; omega⟩)
  rw [Fin.sum_univ_four] at h
  simp only [ed]
  convert h using 6 <;> simp <;> congr

/-- Bottom row cell (y = 0): neighbours (x ± 1, 2k) and (x ± 2k, 1). -/
lemma bot_deg (hp : p.IsHamiltonianCycle) {x : ℕ} (hx : x < 8*k) (hk : 2 ≤ k) :
    (if 1 ≤ x ∧ ed p h0 x 0 (x-1) (2*k) then 1 else 0) +
    (if x + 1 < 8*k ∧ ed p h0 x 0 (x+1) (2*k) then 1 else 0) +
    (if 2*k ≤ x ∧ ed p h0 x 0 (x-2*k) 1 then 1 else 0) +
    (if x + 2*k < 8*k ∧ ed p h0 x 0 (x+2*k) 1 then 1 else 0) = 2 := by
  classical
  have h := deg4 p hp (mk k (8*k) x 0 (by omega))
    ![mk k (8*k) (x-1) (2*k) (by omega), mk k (8*k) (x+1) (2*k) (by omega),
      mk k (8*k) (x-2*k) 1 (by omega), mk k (8*k) (x+2*k) 1 (by omega)]
    ![1 ≤ x, x + 1 < 8*k, 2*k ≤ x, x + 2*k < 8*k]
    (by
      intro i j hi hj hij
      fin_cases i <;> fin_cases j <;> simp at hi hj hij ⊢ <;>
        (rw [mk_inj _ (by omega) (by omega) (by omega) (by omega)] at hij; omega))
    (by
      intro z hz
      rw [eq_mk (by omega) z] at hz ⊢
      have hz1 := z.1.isLt; have hz2 := z.2.isLt
      have hd := adj_val hz
      rw [mkv1 hx (by omega), mkv2 hx (by omega), mkv1 hz1 hz2, mkv2 hz1 hz2] at hd
      unfold Nat.dist at hd
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : (z.1 : ℕ) + 1 = x ∨ (z.1 : ℕ) = x + 1 := by omega
        rcases this with h | h
        · exact ⟨0, by simp; omega, by simp; rw [mk_inj _ hz1 hz2 (by omega) (by omega)]; omega⟩
        · exact ⟨1, by simp; omega, by simp; rw [mk_inj _ hz1 hz2 (by omega) (by omega)]; omega⟩
      · have : (z.1 : ℕ) + 2*k = x ∨ (z.1 : ℕ) = x + 2*k := by omega
        rcases this with h | h
        · exact ⟨2, by simp; omega, by simp; rw [mk_inj _ hz1 hz2 (by omega) (by omega)]; omega⟩
        · exact ⟨3, by simp; omega, by simp; rw [mk_inj _ hz1 hz2 (by omega) (by omega)]; omega⟩)
  rw [Fin.sum_univ_four] at h
  simp only [ed]
  convert h using 6 <;> simp <;> congr

/-- Top row cell (y = 2k): neighbours (x ± 1, 0) and (x ± 2k, 2k - 1). -/
lemma top_deg (hp : p.IsHamiltonianCycle) {x : ℕ} (hx : x < 8*k) (hk : 2 ≤ k) :
    (if 1 ≤ x ∧ ed p h0 x (2*k) (x-1) 0 then 1 else 0) +
    (if x + 1 < 8*k ∧ ed p h0 x (2*k) (x+1) 0 then 1 else 0) +
    (if 2*k ≤ x ∧ ed p h0 x (2*k) (x-2*k) (2*k-1) then 1 else 0) +
    (if x + 2*k < 8*k ∧ ed p h0 x (2*k) (x+2*k) (2*k-1) then 1 else 0) = 2 := by
  classical
  have h := deg4 p hp (mk k (8*k) x (2*k) (by omega))
    ![mk k (8*k) (x-1) 0 (by omega), mk k (8*k) (x+1) 0 (by omega),
      mk k (8*k) (x-2*k) (2*k-1) (by omega), mk k (8*k) (x+2*k) (2*k-1) (by omega)]
    ![1 ≤ x, x + 1 < 8*k, 2*k ≤ x, x + 2*k < 8*k]
    (by
      intro i j hi hj hij
      fin_cases i <;> fin_cases j <;> simp at hi hj hij ⊢ <;>
        (rw [mk_inj _ (by omega) (by omega) (by omega) (by omega)] at hij; omega))
    (by
      intro z hz
      rw [eq_mk (by omega) z] at hz ⊢
      have hz1 := z.1.isLt; have hz2 := z.2.isLt
      have hd := adj_val hz
      rw [mkv1 hx (by omega), mkv2 hx (by omega), mkv1 hz1 hz2, mkv2 hz1 hz2] at hd
      unfold Nat.dist at hd
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : (z.1 : ℕ) + 1 = x ∨ (z.1 : ℕ) = x + 1 := by omega
        rcases this with h | h
        · exact ⟨0, by simp; omega, by simp; rw [mk_inj _ hz1 hz2 (by omega) (by omega)]; omega⟩
        · exact ⟨1, by simp; omega, by simp; rw [mk_inj _ hz1 hz2 (by omega) (by omega)]; omega⟩
      · have : (z.1 : ℕ) + 2*k = x ∨ (z.1 : ℕ) = x + 2*k := by omega
        rcases this with h | h
        · exact ⟨2, by simp; omega, by simp; rw [mk_inj _ hz1 hz2 (by omega) (by omega)]; omega⟩
        · exact ⟨3, by simp; omega, by simp; rw [mk_inj _ hz1 hz2 (by omega) (by omega)]; omega⟩)
  rw [Fin.sum_univ_four] at h
  simp only [ed]
  convert h using 6 <;> simp <;> congr

end E8

end KL
