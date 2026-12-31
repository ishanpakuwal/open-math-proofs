import KnuthLeaper.Eight1

/-! The 8k board, class c: degree counts per block, forced edges, the one-of-two lemmas. -/

namespace KL

open Finset

section E8
variable {k : ℕ} {v : Fin (8*k) × Fin (2*k+1)} (p : (leaperGraph k (8*k)).Walk v v)
  (h0 : 0 < k) (hk : 2 ≤ k) (hp : p.IsHamiltonianCycle)

attribute [local instance] Classical.propDecidable

local notation "iv" P => (if P then 1 else 0 : ℕ)

include hp in
lemma deg_b0 {c y : ℕ} (hc : c < 2*k) (hy1 : 1 ≤ y) (hy2 : y + 1 ≤ 2*k) :
    (iv ed p h0 c y (c+2*k) (y-1)) + (iv ed p h0 c y (c+2*k) (y+1)) = 2 := by
  have h := int_deg p h0 hp (x := c) (by omega) hy1 hy2
  simpa [show ¬ 2*k ≤ c by omega, show c + 2*k < 8*k by omega] using h

include hp in
lemma deg_b1 {c y : ℕ} (hc : c < 2*k) (hy1 : 1 ≤ y) (hy2 : y + 1 ≤ 2*k) :
    (iv ed p h0 (c+2*k) y c (y-1)) + (iv ed p h0 (c+2*k) y c (y+1)) +
    (iv ed p h0 (c+2*k) y (c+4*k) (y-1)) + (iv ed p h0 (c+2*k) y (c+4*k) (y+1)) = 2 := by
  have h := int_deg p h0 hp (x := c+2*k) (by omega) hy1 hy2
  rw [show c + 2*k - 2*k = c by omega, show c + 2*k + 2*k = c + 4*k by omega] at h
  simpa [show 2*k ≤ c + 2*k by omega, show c + 4*k < 8*k by omega] using h

include hp in
lemma deg_b2 {c y : ℕ} (hc : c < 2*k) (hy1 : 1 ≤ y) (hy2 : y + 1 ≤ 2*k) :
    (iv ed p h0 (c+4*k) y (c+2*k) (y-1)) + (iv ed p h0 (c+4*k) y (c+2*k) (y+1)) +
    (iv ed p h0 (c+4*k) y (c+6*k) (y-1)) + (iv ed p h0 (c+4*k) y (c+6*k) (y+1)) = 2 := by
  have h := int_deg p h0 hp (x := c+4*k) (by omega) hy1 hy2
  rw [show c + 4*k - 2*k = c + 2*k by omega, show c + 4*k + 2*k = c + 6*k by omega] at h
  simpa [show 2*k ≤ c + 4*k by omega, show c + 6*k < 8*k by omega] using h

include hp in
lemma deg_b3 {c y : ℕ} (hc : c < 2*k) (hy1 : 1 ≤ y) (hy2 : y + 1 ≤ 2*k) :
    (iv ed p h0 (c+6*k) y (c+4*k) (y-1)) + (iv ed p h0 (c+6*k) y (c+4*k) (y+1)) = 2 := by
  have h := int_deg p h0 hp (x := c+6*k) (by omega) hy1 hy2
  rw [show c + 6*k - 2*k = c + 4*k by omega] at h
  simpa [show 2*k ≤ c + 6*k by omega, show ¬ c + 6*k + 2*k < 8*k by omega] using h

lemma two_of_sum {P Q : Prop} (h : (iv P) + (iv Q) = 2) : P ∧ Q := by
  split_ifs at h with h1 h2 <;> first | exact ⟨h1, h2⟩ | omega

include hp in
lemma F0 {c y : ℕ} (hc : c < 2*k) (hy1 : 1 ≤ y) (hy2 : y + 1 ≤ 2*k) :
    ed p h0 c y (c+2*k) (y-1) ∧ ed p h0 c y (c+2*k) (y+1) :=
  two_of_sum (deg_b0 p h0 hp hc hy1 hy2)

include hp in
lemma F3 {c y : ℕ} (hc : c < 2*k) (hy1 : 1 ≤ y) (hy2 : y + 1 ≤ 2*k) :
    ed p h0 (c+6*k) y (c+4*k) (y-1) ∧ ed p h0 (c+6*k) y (c+4*k) (y+1) :=
  two_of_sum (deg_b3 p h0 hp hc hy1 hy2)

include hp in
/-- Forced edges in the useful orientations. -/
lemma F0a {c y : ℕ} (hc : c < 2*k) (hy1 : 1 ≤ y) (hy2 : y + 2 ≤ 2*k) :
    ed p h0 (c+2*k) y c (y+1) := by
  have := (F0 p h0 hp (y := y+1) hc (by omega) (by omega)).1
  rw [Nat.add_sub_cancel] at this; exact (ed_comm p h0).mp this

include hp in
lemma F0b {c y : ℕ} (hc : c < 2*k) (hy1 : 2 ≤ y) (hy2 : y + 1 ≤ 2*k) :
    ed p h0 (c+2*k) y c (y-1) := by
  have := (F0 p h0 hp (y := y-1) hc (by omega) (by omega)).2
  rw [show y - 1 + 1 = y by omega] at this; exact (ed_comm p h0).mp this

include hp in
lemma F3a {c y : ℕ} (hc : c < 2*k) (hy1 : 1 ≤ y) (hy2 : y + 2 ≤ 2*k) :
    ed p h0 (c+4*k) y (c+6*k) (y+1) := by
  have := (F3 p h0 hp (y := y+1) hc (by omega) (by omega)).1
  rw [Nat.add_sub_cancel] at this; exact (ed_comm p h0).mp this

include hp in
lemma F3b {c y : ℕ} (hc : c < 2*k) (hy1 : 2 ≤ y) (hy2 : y + 1 ≤ 2*k) :
    ed p h0 (c+4*k) y (c+6*k) (y-1) := by
  have := (F3 p h0 hp (y := y-1) hc (by omega) (by omega)).2
  rw [show y - 1 + 1 = y by omega] at this; exact (ed_comm p h0).mp this

include hp in
/-- Block-1 cells at height 2..2k-2 have no edge to block 2. -/
lemma no12 {c y y' : ℕ} (hc : c < 2*k) (hy1 : 2 ≤ y) (hy2 : y + 2 ≤ 2*k) (hy' : y' = y - 1 ∨ y' = y + 1) :
    ¬ ed p h0 (c+2*k) y (c+4*k) y' := by
  have h := deg_b1 p h0 hp hc (y := y) (by omega) (by omega)
  have h1 := F0b p h0 hp hc (y := y) hy1 (by omega)
  have h2 := F0a p h0 hp hc (y := y) (by omega) hy2
  simp only [h1, h2, ite_true] at h
  intro he
  rcases hy' with rfl | rfl <;> simp only [he, ite_true] at h <;> split_ifs at h <;> omega

include hp in
/-- Block-2 cells at height 2..2k-2 have no edge to block 1. -/
lemma no21 {c y y' : ℕ} (hc : c < 2*k) (hy1 : 2 ≤ y) (hy2 : y + 2 ≤ 2*k) (hy' : y' = y - 1 ∨ y' = y + 1) :
    ¬ ed p h0 (c+4*k) y (c+2*k) y' := by
  have h := deg_b2 p h0 hp hc (y := y) (by omega) (by omega)
  have h1 := F3b p h0 hp hc (y := y) hy1 (by omega)
  have h2 := F3a p h0 hp hc (y := y) (by omega) hy2
  simp only [h1, h2, ite_true] at h
  intro he
  rcases hy' with rfl | rfl <;> simp only [he, ite_true] at h <;> split_ifs at h <;> omega

include hk hp in
lemma X1 {c : ℕ} (hc : c < 2*k) : ed p h0 (c+2*k) 1 (c+4*k) 0 ↔ ¬ ed p h0 (c+2*k) 1 c 0 := by
  have h := deg_b1 p h0 hp hc (y := 1) le_rfl (by omega)
  have h1 := F0a p h0 hp hc (y := 1) le_rfl (by omega)
  have h2 : ¬ ed p h0 (c+2*k) 1 (c+4*k) 2 := fun he =>
    no21 p h0 hp hc (y := 2) le_rfl (by omega) (Or.inl rfl) ((ed_comm p h0).mp he)
  simp only [Nat.sub_self, show 1 + 1 = 2 from rfl, h1, h2, ite_true, ite_false] at h
  split_ifs at h <;> tauto

include hk hp in
lemma X2 {c : ℕ} (hc : c < 2*k) :
    ed p h0 (c+2*k) (2*k-1) (c+4*k) (2*k) ↔ ¬ ed p h0 (c+2*k) (2*k-1) c (2*k) := by
  have h := deg_b1 p h0 hp hc (y := 2*k-1) (by omega) (by omega)
  have h1 := F0b p h0 hp hc (y := 2*k-1) (by omega) (by omega)
  have h2 : ¬ ed p h0 (c+2*k) (2*k-1) (c+4*k) (2*k-1-1) := fun he =>
    no21 p h0 hp hc (y := 2*k-2) (y' := 2*k-1) (by omega) (by omega) (Or.inr (by omega)) (by
      rw [show 2*k-2 = 2*k-1-1 by omega]; exact (ed_comm p h0).mp he)
  rw [show 2*k - 1 + 1 = 2*k by omega] at h
  simp only [h1, h2, ite_true, ite_false] at h
  split_ifs at h <;> tauto

include hk hp in
lemma X3 {c : ℕ} (hc : c < 2*k) : ed p h0 (c+4*k) 1 (c+2*k) 0 ↔ ¬ ed p h0 (c+4*k) 1 (c+6*k) 0 := by
  have h := deg_b2 p h0 hp hc (y := 1) le_rfl (by omega)
  have h1 := F3a p h0 hp hc (y := 1) le_rfl (by omega)
  have h2 : ¬ ed p h0 (c+4*k) 1 (c+2*k) 2 := fun he =>
    no12 p h0 hp hc (y := 2) le_rfl (by omega) (Or.inl rfl) ((ed_comm p h0).mp he)
  simp only [Nat.sub_self, show 1 + 1 = 2 from rfl, h1, h2, ite_true, ite_false] at h
  split_ifs at h <;> tauto

include hk hp in
lemma X4 {c : ℕ} (hc : c < 2*k) :
    ed p h0 (c+4*k) (2*k-1) (c+2*k) (2*k) ↔ ¬ ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k) := by
  have h := deg_b2 p h0 hp hc (y := 2*k-1) (by omega) (by omega)
  have h1 := F3b p h0 hp hc (y := 2*k-1) (by omega) (by omega)
  have h2 : ¬ ed p h0 (c+4*k) (2*k-1) (c+2*k) (2*k-1-1) := fun he =>
    no12 p h0 hp hc (y := 2*k-2) (y' := 2*k-1) (by omega) (by omega) (Or.inr (by omega)) (by
      rw [show 2*k-2 = 2*k-1-1 by omega]; exact (ed_comm p h0).mp he)
  rw [show 2*k - 1 + 1 = 2*k by omega] at h
  simp only [h1, h2, ite_true, ite_false] at h
  split_ifs at h <;> tauto

end E8

end KL
