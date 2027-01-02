import Mathlib

/-!
# Distance invariant but not strongly distance invariant sets in the 6-cube

Krotov, "On calculation of the interweight distribution of an equitable partition"
(J. Algebraic Combin. 40 (2014); arXiv:1303.0002), Section "Open problems":

* Problem 1. Does there exist a distance invariant set of vertices of an n-cube that is
  not strongly distance invariant?
* Problem 2. Do there exist two distance invariant sets of vertices of an n-cube with the
  same distance distributions but different triangle distributions?

A vertex of the 6-cube, a binary word of length 6, is encoded as a natural number `x < 64`
(bit `i` of `x` is letter `i`). The Hamming distance is the number of differing bits.
-/

namespace Dinv

/-- Hamming distance between two words of length 6, encoded as naturals `< 64`. -/
def hd (x y : ℕ) : ℕ := ((List.range 6).filter (fun i => x.testBit i != y.testBit i)).length

lemma hd_le (x y : ℕ) : hd x y ≤ 6 := by
  unfold hd
  calc _ ≤ (List.range 6).length := List.length_filter_le _ _
    _ = 6 := List.length_range

/-- Number of `x ∈ C` at distance `w` from `v` (the weight distribution of `C` w.r.t. `v`). -/
def wdist (C : Finset ℕ) (v w : ℕ) : ℕ := (C.filter (fun x => hd v x = w)).card

/-- `C` is distance invariant: the weight distribution w.r.t. `v ∈ C` does not depend on `v`. -/
def DistInv (C : Finset ℕ) : Prop := ∀ v ∈ C, ∀ v' ∈ C, ∀ w, wdist C v w = wdist C v' w

/-- Interweight distribution w.r.t. `v`: pairs `(x, y) ∈ C × C` with `d(v,x) = a`,
`d(v,y) = b`, `d(x,y) = c`. (Krotov indexes these by `r₁, r₂, r₃` with
`a = r₁ + r₂`, `b = r₁ + r₃`, `c = r₂ + r₃`; this is a bijective reindexing.) -/
def iw (C : Finset ℕ) (v a b c : ℕ) : ℕ :=
  ((C ×ˢ C).filter (fun p => hd v p.1 = a ∧ hd v p.2 = b ∧ hd p.1 p.2 = c)).card

/-- `C` is strongly distance invariant. -/
def StrongDistInv (C : Finset ℕ) : Prop :=
  ∀ v ∈ C, ∀ v' ∈ C, ∀ a b c, iw C v a b c = iw C v' a b c

/-- Distance distribution: ordered pairs of `C` at distance `w`. -/
def ddist (C : Finset ℕ) (w : ℕ) : ℕ := ((C ×ˢ C).filter (fun p => hd p.1 p.2 = w)).card

/-- Triangle distribution: ordered triples of `C` with the given three distances. -/
def tdist (C : Finset ℕ) (a b c : ℕ) : ℕ :=
  ((C ×ˢ C ×ˢ C).filter
    (fun t => hd t.1 t.2.1 = a ∧ hd t.1 t.2.2 = b ∧ hd t.2.1 t.2.2 = c)).card

/-- The 9-vertex set answering Problem 1 (words 000100, 000111, 001000, 010011, 010101,
011001, 100000, 100011, 101001, read with bit 5 first). -/
def C₁ : Finset ℕ := {4, 7, 8, 19, 21, 25, 32, 35, 41}

/-- A strongly distance invariant set with the same distance distribution
(the product {000,011,101} × {000,011,101} in two blocks of three coordinates). -/
def C₂ : Finset ℕ := {0, 3, 5, 24, 27, 29, 40, 43, 45}

lemma wdist_big (C : Finset ℕ) (v w : ℕ) (hw : 6 < w) : wdist C v w = 0 := by
  unfold wdist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  have := hd_le v x
  omega

lemma distInv_of_small (C : Finset ℕ)
    (h : ∀ v ∈ C, ∀ v' ∈ C, ∀ w ∈ Finset.range 7, wdist C v w = wdist C v' w) :
    DistInv C := by
  intro v hv v' hv' w
  by_cases hw : w < 7
  · exact h v hv v' hv' w (Finset.mem_range.2 hw)
  · rw [wdist_big C v w (by omega), wdist_big C v' w (by omega)]

lemma C₁_cube : ∀ x ∈ C₁, x < 64 := by decide
lemma C₂_cube : ∀ x ∈ C₂, x < 64 := by decide

theorem C₁_distInv : DistInv C₁ :=
  distInv_of_small _ (by decide)

theorem C₂_distInv : DistInv C₂ :=
  distInv_of_small _ (by decide)

/-- Every vertex of `C₁` has 4 vertices of `C₁` at distance 2 and 4 at distance 4. -/
theorem C₁_weights : ∀ v ∈ C₁, wdist C₁ v 0 = 1 ∧ wdist C₁ v 2 = 4 ∧ wdist C₁ v 4 = 4 := by
  decide

theorem C₁_iw : iw C₁ 4 2 2 2 = 4 ∧ iw C₁ 7 2 2 2 = 6 := by decide

theorem C₁_not_strong : ¬ StrongDistInv C₁ := by
  intro h
  have h1 := h 4 (by decide) 7 (by decide) 2 2 2
  rw [C₁_iw.1, C₁_iw.2] at h1
  exact absurd h1 (by norm_num)

/-- **Problem 1 answered (yes).** -/
theorem problem1 :
    ∃ C : Finset ℕ, (∀ x ∈ C, x < 64) ∧ DistInv C ∧ ¬ StrongDistInv C :=
  ⟨C₁, C₁_cube, C₁_distInv, C₁_not_strong⟩

lemma ddist_big (C : Finset ℕ) (w : ℕ) (hw : 6 < w) : ddist C w = 0 := by
  unfold ddist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  have := hd_le p.1 p.2
  omega

theorem same_ddist : ∀ w, ddist C₁ w = ddist C₂ w := by
  intro w
  by_cases hw : w < 7
  · have : ∀ w ∈ Finset.range 7, ddist C₁ w = ddist C₂ w := by decide
    exact this w (Finset.mem_range.2 hw)
  · rw [ddist_big _ w (by omega), ddist_big _ w (by omega)]

theorem tdist_222 : tdist C₁ 2 2 2 = 48 ∧ tdist C₂ 2 2 2 = 36 := by decide +kernel

/-- **Problem 2 answered (yes).** -/
theorem problem2 :
    ∃ C D : Finset ℕ, (∀ x ∈ C, x < 64) ∧ (∀ x ∈ D, x < 64) ∧ DistInv C ∧ DistInv D ∧
      (∀ w, ddist C w = ddist D w) ∧ ∃ a b c, tdist C a b c ≠ tdist D a b c := by
  refine ⟨C₁, C₂, C₁_cube, C₂_cube, C₁_distInv, C₂_distInv, same_ddist, 2, 2, 2, ?_⟩
  rw [tdist_222.1, tdist_222.2]; norm_num

/-- `C₂` is strongly distance invariant (so the two sets also differ in this respect). -/
theorem C₂_strong_small :
    ∀ v ∈ C₂, ∀ v' ∈ C₂, ∀ a ∈ Finset.range 7, ∀ b ∈ Finset.range 7, ∀ c ∈ Finset.range 7,
      iw C₂ v a b c = iw C₂ v' a b c := by
  decide +kernel

lemma iw_big (C : Finset ℕ) (v a b c : ℕ) (h : 6 < a ∨ 6 < b ∨ 6 < c) : iw C v a b c = 0 := by
  unfold iw
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have := hd_le v p.1; have := hd_le v p.2; have := hd_le p.1 p.2
  omega

theorem C₂_strong : StrongDistInv C₂ := by
  intro v hv v' hv' a b c
  by_cases h : a < 7 ∧ b < 7 ∧ c < 7
  · exact C₂_strong_small v hv v' hv' a (Finset.mem_range.2 h.1) b (Finset.mem_range.2 h.2.1)
      c (Finset.mem_range.2 h.2.2)
  · rw [iw_big C₂ v a b c (by omega), iw_big C₂ v' a b c (by omega)]

end Dinv

#print axioms Dinv.problem1
#print axioms Dinv.problem2
#print axioms Dinv.C₂_strong
