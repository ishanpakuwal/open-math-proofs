import KnuthLeaper.Eight2

/-! The 8k board: closed sets, pieces and gluing. -/

namespace KL

open Finset

section E8
variable {k : ℕ} {v : Fin (8*k) × Fin (2*k+1)} (p : (leaperGraph k (8*k)).Walk v v)
  (h0 : 0 < k) (hk : 2 ≤ k) (hp : p.IsHamiltonianCycle)

attribute [local instance] Classical.propDecidable

/-- Cell (x, y) has two distinct tour neighbours in `S`. -/
def Good (S : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  ∃ x1 y1 x2 y2, S x1 y1 ∧ S x2 y2 ∧ ¬ (x1 = x2 ∧ y1 = y2) ∧ ed p h0 x y x1 y1 ∧ ed p h0 x y x2 y2

include hp in
/-- A set of cells, each with two tour neighbours inside, is all or nothing. -/
lemma closed_false (S : ℕ → ℕ → Prop) (hS : ∀ x y, S x y → x < 8*k ∧ y ≤ 2*k)
    (hgood : ∀ x y, S x y → Good p h0 S x y) {xu yu xw yw : ℕ} (hu : S xu yu)
    (hxw : xw < 8*k) (hyw : yw ≤ 2*k) (hw : ¬ S xw yw) : False := by
  have hn : 0 < 8*k := by omega
  set H : Finset (Fin (8*k) × Fin (2*k+1)) := univ.filter (fun a => S a.1 a.2) with hH
  have hu' : mk k (8*k) xu yu hn ∈ H := by
    obtain ⟨h1, h2⟩ := hS _ _ hu
    simp only [hH, mem_filter, mem_univ, true_and, mkv1 (y := yu) h1 (by omega), mkv2 (x := xu) (y := yu) h1 (by omega)]; exact hu
  have hw' : mk k (8*k) xw yw hn ∉ H := by
    simp only [hH, mem_filter, mem_univ, true_and, mkv1 (y := yw) hxw (by omega), mkv2 (x := xw) (y := yw) hxw (by omega)]; exact hw
  obtain ⟨a, haH, b, hbH, hab⟩ := ham_crosses p hp H hu' hw'
  simp only [hH, mem_filter, mem_univ, true_and] at haH hbH
  obtain ⟨x1, y1, x2, y2, hs1, hs2, hne, he1, he2⟩ := hgood _ _ haH
  obtain ⟨hx1, hy1⟩ := hS _ _ hs1
  obtain ⟨hx2, hy2⟩ := hS _ _ hs2
  unfold ed at he1 he2
  rw [← eq_mk hn a] at he1 he2
  have hne' : mk k (8*k) x1 y1 hn ≠ mk k (8*k) x2 y2 hn := by
    rw [Ne, mk_inj hn hx1 (by omega) hx2 (by omega)]; exact hne
  rcases saturated p hp a _ _ hne' he1 he2 b hab with rfl | rfl
  · rw [mkv1 (y := y1) hx1 (by omega), mkv2 (x := x1) (y := y1) hx1 (by omega)] at hbH; exact hbH hs1
  · rw [mkv1 (y := y2) hx2 (by omega), mkv2 (x := x2) (y := y2) hx2 (by omega)] at hbH; exact hbH hs2

/-- A piece: a set of cells with two ends; every other cell is good, each end has one tour
neighbour inside. -/
def Piece (S : ℕ → ℕ → Prop) (ux uy vx vy : ℕ) : Prop :=
  S ux uy ∧ S vx vy ∧ (∀ x y, S x y → ¬ (x = ux ∧ y = uy) → ¬ (x = vx ∧ y = vy) → Good p h0 S x y) ∧
  (∃ x y, S x y ∧ ed p h0 ux uy x y) ∧ (∃ x y, S x y ∧ ed p h0 vx vy x y)

lemma good_mono {S T : ℕ → ℕ → Prop} (hST : ∀ x y, S x y → T x y) {x y : ℕ} (h : Good p h0 S x y) :
    Good p h0 T x y := by
  obtain ⟨x1, y1, x2, y2, h1, h2, h3, h4, h5⟩ := h
  exact ⟨x1, y1, x2, y2, hST _ _ h1, hST _ _ h2, h3, h4, h5⟩

/-- Two disjoint pieces whose ends are joined by two tour edges make a closed set. -/
lemma glue {S1 S2 : ℕ → ℕ → Prop} {ux uy vx vy ux' uy' vx' vy' : ℕ}
    (P1 : Piece p h0 S1 ux uy vx vy) (P2 : Piece p h0 S2 ux' uy' vx' vy')
    (hdis : ∀ x y, S1 x y → ¬ S2 x y) (hu : ed p h0 ux uy ux' uy') (hv : ed p h0 vx vy vx' vy') :
    ∀ x y, (S1 x y ∨ S2 x y) → Good p h0 (fun x y => S1 x y ∨ S2 x y) x y := by
  obtain ⟨hu1, hv1, hg1, ⟨a1, b1, ha1, he1⟩, ⟨c1, d1, hc1, hf1⟩⟩ := P1
  obtain ⟨hu2, hv2, hg2, ⟨a2, b2, ha2, he2⟩, ⟨c2, d2, hc2, hf2⟩⟩ := P2
  have ne12 : ∀ x y x' y', S1 x y → S2 x' y' → ¬ (x = x' ∧ y = y') := by
    rintro x y x' y' h1 h2 ⟨rfl, rfl⟩; exact hdis _ _ h1 h2
  intro x y hxy
  rcases hxy with h | h
  · by_cases e1 : x = ux ∧ y = uy
    · obtain ⟨rfl, rfl⟩ := e1
      exact ⟨a1, b1, ux', uy', Or.inl ha1, Or.inr hu2, ne12 _ _ _ _ ha1 hu2, he1, hu⟩
    by_cases e2 : x = vx ∧ y = vy
    · obtain ⟨rfl, rfl⟩ := e2
      exact ⟨c1, d1, vx', vy', Or.inl hc1, Or.inr hv2, ne12 _ _ _ _ hc1 hv2, hf1, hv⟩
    exact good_mono p h0 (fun _ _ h => Or.inl h) (hg1 x y h e1 e2)
  · by_cases e1 : x = ux' ∧ y = uy'
    · obtain ⟨rfl, rfl⟩ := e1
      exact ⟨a2, b2, ux, uy, Or.inr ha2, Or.inl hu1, fun h => ne12 _ _ _ _ hu1 ha2 ⟨h.1.symm, h.2.symm⟩,
        he2, (ed_comm p h0).mp hu⟩
    by_cases e2 : x = vx' ∧ y = vy'
    · obtain ⟨rfl, rfl⟩ := e2
      exact ⟨c2, d2, vx, vy, Or.inr hc2, Or.inl hv1, fun h => ne12 _ _ _ _ hv1 hc2 ⟨h.1.symm, h.2.symm⟩,
        hf2, (ed_comm p h0).mp hv⟩
    exact good_mono p h0 (fun _ _ h => Or.inr h) (hg2 x y h e1 e2)

/-! Good cells, by position in class `c`. -/

section G
variable {S : ℕ → ℕ → Prop} {c y : ℕ} (hc : c < 2*k)
include hp hc

lemma G_b0 (hy1 : 1 ≤ y) (hy2 : y + 1 ≤ 2*k) (h1 : S (c+2*k) (y-1)) (h2 : S (c+2*k) (y+1)) :
    Good p h0 S c y :=
  ⟨_, _, _, _, h1, h2, by omega, (F0 p h0 hp hc hy1 hy2).1, (F0 p h0 hp hc hy1 hy2).2⟩

lemma G_b3 (hy1 : 1 ≤ y) (hy2 : y + 1 ≤ 2*k) (h1 : S (c+4*k) (y-1)) (h2 : S (c+4*k) (y+1)) :
    Good p h0 S (c+6*k) y :=
  ⟨_, _, _, _, h1, h2, by omega, (F3 p h0 hp hc hy1 hy2).1, (F3 p h0 hp hc hy1 hy2).2⟩

lemma G_b1 (hy1 : 2 ≤ y) (hy2 : y + 2 ≤ 2*k) (h1 : S c (y-1)) (h2 : S c (y+1)) :
    Good p h0 S (c+2*k) y :=
  ⟨_, _, _, _, h1, h2, by omega, F0b p h0 hp hc hy1 (by omega), F0a p h0 hp hc (by omega) hy2⟩

lemma G_b2 (hy1 : 2 ≤ y) (hy2 : y + 2 ≤ 2*k) (h1 : S (c+6*k) (y-1)) (h2 : S (c+6*k) (y+1)) :
    Good p h0 S (c+4*k) y :=
  ⟨_, _, _, _, h1, h2, by omega, F3b p h0 hp hc hy1 (by omega), F3a p h0 hp hc (by omega) hy2⟩

include hk

lemma G_b1lo (h1 : S c 2) (hL : ed p h0 (c+2*k) 1 c 0 → S c 0)
    (hR : ¬ ed p h0 (c+2*k) 1 c 0 → S (c+4*k) 0) : Good p h0 S (c+2*k) 1 := by
  have f := F0a p h0 hp hc (y := 1) le_rfl (by omega)
  by_cases h : ed p h0 (c+2*k) 1 c 0
  · exact ⟨_, _, _, _, h1, hL h, by omega, f, h⟩
  · exact ⟨_, _, _, _, h1, hR h, by omega, f, (X1 p h0 hk hp hc).mpr h⟩

lemma G_b1hi (h1 : S c (2*k-2)) (hL : ed p h0 (c+2*k) (2*k-1) c (2*k) → S c (2*k))
    (hR : ¬ ed p h0 (c+2*k) (2*k-1) c (2*k) → S (c+4*k) (2*k)) : Good p h0 S (c+2*k) (2*k-1) := by
  have f := F0b p h0 hp hc (y := 2*k-1) (by omega) (by omega)
  rw [show 2*k-1-1 = 2*k-2 by omega] at f
  by_cases h : ed p h0 (c+2*k) (2*k-1) c (2*k)
  · exact ⟨_, _, _, _, h1, hL h, by omega, f, h⟩
  · exact ⟨_, _, _, _, h1, hR h, by omega, f, (X2 p h0 hk hp hc).mpr h⟩

lemma G_b2lo (h1 : S (c+6*k) 2) (hL : ed p h0 (c+4*k) 1 (c+6*k) 0 → S (c+6*k) 0)
    (hR : ¬ ed p h0 (c+4*k) 1 (c+6*k) 0 → S (c+2*k) 0) : Good p h0 S (c+4*k) 1 := by
  have f := F3a p h0 hp hc (y := 1) le_rfl (by omega)
  by_cases h : ed p h0 (c+4*k) 1 (c+6*k) 0
  · exact ⟨_, _, _, _, h1, hL h, by omega, f, h⟩
  · exact ⟨_, _, _, _, h1, hR h, by omega, f, (X3 p h0 hk hp hc).mpr h⟩

lemma G_b2hi (h1 : S (c+6*k) (2*k-2)) (hL : ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k) → S (c+6*k) (2*k))
    (hR : ¬ ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k) → S (c+2*k) (2*k)) :
    Good p h0 S (c+4*k) (2*k-1) := by
  have f := F3b p h0 hp hc (y := 2*k-1) (by omega) (by omega)
  rw [show 2*k-1-1 = 2*k-2 by omega] at f
  by_cases h : ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k)
  · exact ⟨_, _, _, _, h1, hL h, by omega, f, h⟩
  · exact ⟨_, _, _, _, h1, hR h, by omega, f, (X4 p h0 hk hp hc).mpr h⟩

/-- Row cells that lie inside a horizontal piece. -/
lemma G_r1lo (hn : ¬ ed p h0 (c+4*k) 1 (c+6*k) 0) (h1 : S c 1) (h2 : S (c+4*k) 1) :
    Good p h0 S (c+2*k) 0 := by
  have f := (F0 p h0 hp hc (y := 1) le_rfl (by omega)).1
  exact ⟨_, _, _, _, h1, h2, by omega, (ed_comm p h0).mp f,
    (ed_comm p h0).mp ((X3 p h0 hk hp hc).mpr hn)⟩

lemma G_r1hi (hn : ¬ ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k)) (h1 : S c (2*k-1)) (h2 : S (c+4*k) (2*k-1)) :
    Good p h0 S (c+2*k) (2*k) := by
  have f := (F0 p h0 hp hc (y := 2*k-1) (by omega) (by omega)).2
  rw [show 2*k-1+1 = 2*k by omega] at f
  exact ⟨_, _, _, _, h1, h2, by omega, (ed_comm p h0).mp f,
    (ed_comm p h0).mp ((X4 p h0 hk hp hc).mpr hn)⟩

lemma G_r2lo (hn : ¬ ed p h0 (c+2*k) 1 c 0) (h1 : S (c+6*k) 1) (h2 : S (c+2*k) 1) :
    Good p h0 S (c+4*k) 0 := by
  have f := (F3 p h0 hp hc (y := 1) le_rfl (by omega)).1
  exact ⟨_, _, _, _, h1, h2, by omega, (ed_comm p h0).mp f,
    (ed_comm p h0).mp ((X1 p h0 hk hp hc).mpr hn)⟩

lemma G_r2hi (hn : ¬ ed p h0 (c+2*k) (2*k-1) c (2*k)) (h1 : S (c+6*k) (2*k-1)) (h2 : S (c+2*k) (2*k-1)) :
    Good p h0 S (c+4*k) (2*k) := by
  have f := (F3 p h0 hp hc (y := 2*k-1) (by omega) (by omega)).2
  rw [show 2*k-1+1 = 2*k by omega] at f
  exact ⟨_, _, _, _, h1, h2, by omega, (ed_comm p h0).mp f,
    (ed_comm p h0).mp ((X2 p h0 hk hp hc).mpr hn)⟩

end G

end E8

end KL
