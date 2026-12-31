import KnuthLeaper.Eight3

/-! The 8k board: the pieces of a class and the two forbidden options. -/

namespace KL

open Finset

/-- Column sets of class `c` (q = 2k). -/
def V0 (k c : ℕ) (x y : ℕ) : Prop := y ≤ 2*k ∧ ((x = c ∧ y % 2 = 0) ∨ (x = c+2*k ∧ y % 2 = 1))
def V1 (k c : ℕ) (x y : ℕ) : Prop := y ≤ 2*k ∧ ((x = c ∧ y % 2 = 1) ∨ (x = c+2*k ∧ y % 2 = 0))
def V2 (k c : ℕ) (x y : ℕ) : Prop := y ≤ 2*k ∧ ((x = c+4*k ∧ y % 2 = 0) ∨ (x = c+6*k ∧ y % 2 = 1))
def V3 (k c : ℕ) (x y : ℕ) : Prop := y ≤ 2*k ∧ ((x = c+4*k ∧ y % 2 = 1) ∨ (x = c+6*k ∧ y % 2 = 0))
def HqE (k c : ℕ) (x y : ℕ) : Prop := (V0 k c x y ∨ V2 k c x y) ∧ ¬ (x = c ∧ y = 0)
def H0E (k c : ℕ) (x y : ℕ) : Prop := (V0 k c x y ∨ V2 k c x y) ∧ ¬ (x = c ∧ y = 2*k)
def HqO (k c : ℕ) (x y : ℕ) : Prop := (V1 k c x y ∨ V3 k c x y) ∧ ¬ (x = c+6*k ∧ y = 0)
def H0O (k c : ℕ) (x y : ℕ) : Prop := (V1 k c x y ∨ V3 k c x y) ∧ ¬ (x = c+6*k ∧ y = 2*k)

section E8
variable {k : ℕ} {v : Fin (8*k) × Fin (2*k+1)} (p : (leaperGraph k (8*k)).Walk v v)
  (h0 : 0 < k) (hk : 2 ≤ k) (hp : p.IsHamiltonianCycle) {c : ℕ} (hc : c < 2*k)

attribute [local instance] Classical.propDecidable

macro "mem_tac" : tactic =>
  `(tactic| ((try unfold HqE); (try unfold H0E); (try unfold HqO); (try unfold H0O); (try unfold V0); (try unfold V1); (try unfold V2); (try unfold V3); omega))

set_option hygiene false in
macro "good_tac" : tactic => `(tactic| first
  | exact G_b0 p h0 hp hc (by omega) (by omega) (by mem_tac) (by mem_tac)
  | exact G_b3 p h0 hp hc (by omega) (by omega) (by mem_tac) (by mem_tac)
  | exact G_b1 p h0 hp hc (by omega) (by omega) (by mem_tac) (by mem_tac)
  | exact G_b2 p h0 hp hc (by omega) (by omega) (by mem_tac) (by mem_tac)
  | exact G_b1lo p h0 hk hp hc (by mem_tac) (fun _ => by first | mem_tac | contradiction)
      (fun _ => by first | mem_tac | contradiction)
  | exact G_b1hi p h0 hk hp hc (by mem_tac) (fun _ => by first | mem_tac | contradiction)
      (fun _ => by first | mem_tac | contradiction)
  | exact G_b2lo p h0 hk hp hc (by mem_tac) (fun _ => by first | mem_tac | contradiction)
      (fun _ => by first | mem_tac | contradiction)
  | exact G_b2hi p h0 hk hp hc (by mem_tac) (fun _ => by first | mem_tac | contradiction)
      (fun _ => by first | mem_tac | contradiction)
  | exact G_r1lo p h0 hk hp hc (by assumption) (by mem_tac) (by mem_tac)
  | exact G_r1hi p h0 hk hp hc (by assumption) (by mem_tac) (by mem_tac)
  | exact G_r2lo p h0 hk hp hc (by assumption) (by mem_tac) (by mem_tac)
  | exact G_r2hi p h0 hk hp hc (by assumption) (by mem_tac) (by mem_tac))

set_option hygiene false in
macro "cells_tac" : tactic => `(tactic| (
  intro x y hS hnu hnv
  (try unfold HqE at hS); (try unfold H0E at hS); (try unfold HqO at hS); (try unfold H0O at hS); (try unfold V0 at hS); (try unfold V1 at hS); (try unfold V2 at hS); (try unfold V3 at hS)
  have hx : x = c ∨ x = c+2*k ∨ x = c+4*k ∨ x = c+6*k := by omega
  have hy : y = 0 ∨ y = 1 ∨ (2 ≤ y ∧ y + 2 ≤ 2*k) ∨ y = 2*k-1 ∨ y = 2*k := by omega
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | hy' | rfl | rfl <;>
    first | (exfalso; omega) | good_tac))

include hp hc in
lemma end_b1lo : ed p h0 (c+2*k) 0 c 1 :=
  (ed_comm p h0).mp (F0 p h0 hp hc (y := 1) le_rfl (by omega)).1
include hp hc in
lemma end_b1hi : ed p h0 (c+2*k) (2*k) c (2*k-1) := by
  have := (F0 p h0 hp hc (y := 2*k-1) (by omega) (by omega)).2
  rw [show 2*k-1+1 = 2*k by omega] at this; exact (ed_comm p h0).mp this
include hp hc in
lemma end_b2lo : ed p h0 (c+4*k) 0 (c+6*k) 1 :=
  (ed_comm p h0).mp (F3 p h0 hp hc (y := 1) le_rfl (by omega)).1
include hp hc in
lemma end_b2hi : ed p h0 (c+4*k) (2*k) (c+6*k) (2*k-1) := by
  have := (F3 p h0 hp hc (y := 2*k-1) (by omega) (by omega)).2
  rw [show 2*k-1+1 = 2*k by omega] at this; exact (ed_comm p h0).mp this

include hk hp hc

lemma P_V0 (hL : ed p h0 (c+2*k) 1 c 0) (hH : ed p h0 (c+2*k) (2*k-1) c (2*k)) :
    Piece p h0 (V0 k c) c 0 c (2*k) := by
  refine ⟨by mem_tac, by mem_tac, ?_, ⟨_, _, by mem_tac, (ed_comm p h0).mp hL⟩,
    ⟨_, _, by mem_tac, (ed_comm p h0).mp hH⟩⟩
  cells_tac

lemma P_V1 : Piece p h0 (V1 k c) (c+2*k) 0 (c+2*k) (2*k) := by
  refine ⟨by mem_tac, by mem_tac, ?_, ⟨_, _, by mem_tac, end_b1lo p h0 hp hc⟩,
    ⟨_, _, by mem_tac, end_b1hi p h0 hp hc⟩⟩
  cells_tac

lemma P_V2 : Piece p h0 (V2 k c) (c+4*k) 0 (c+4*k) (2*k) := by
  refine ⟨by mem_tac, by mem_tac, ?_, ⟨_, _, by mem_tac, end_b2lo p h0 hp hc⟩,
    ⟨_, _, by mem_tac, end_b2hi p h0 hp hc⟩⟩
  cells_tac

lemma P_V3 (hL : ed p h0 (c+4*k) 1 (c+6*k) 0) (hH : ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k)) :
    Piece p h0 (V3 k c) (c+6*k) 0 (c+6*k) (2*k) := by
  refine ⟨by mem_tac, by mem_tac, ?_, ⟨_, _, by mem_tac, (ed_comm p h0).mp hL⟩,
    ⟨_, _, by mem_tac, (ed_comm p h0).mp hH⟩⟩
  cells_tac

lemma P_HqE (hL : ¬ ed p h0 (c+2*k) 1 c 0) (hH : ed p h0 (c+2*k) (2*k-1) c (2*k)) :
    Piece p h0 (HqE k c) c (2*k) (c+4*k) (2*k) := by
  refine ⟨by mem_tac, by mem_tac, ?_, ⟨_, _, by mem_tac, (ed_comm p h0).mp hH⟩,
    ⟨_, _, by mem_tac, end_b2hi p h0 hp hc⟩⟩
  cells_tac

lemma P_H0E (hL : ed p h0 (c+2*k) 1 c 0) (hH : ¬ ed p h0 (c+2*k) (2*k-1) c (2*k)) :
    Piece p h0 (H0E k c) c 0 (c+4*k) 0 := by
  refine ⟨by mem_tac, by mem_tac, ?_, ⟨_, _, by mem_tac, (ed_comm p h0).mp hL⟩,
    ⟨_, _, by mem_tac, end_b2lo p h0 hp hc⟩⟩
  cells_tac

lemma P_HqO (hL : ¬ ed p h0 (c+4*k) 1 (c+6*k) 0) (hH : ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k)) :
    Piece p h0 (HqO k c) (c+2*k) (2*k) (c+6*k) (2*k) := by
  refine ⟨by mem_tac, by mem_tac, ?_, ⟨_, _, by mem_tac, end_b1hi p h0 hp hc⟩,
    ⟨_, _, by mem_tac, (ed_comm p h0).mp hH⟩⟩
  cells_tac

lemma P_H0O (hL : ed p h0 (c+4*k) 1 (c+6*k) 0) (hH : ¬ ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k)) :
    Piece p h0 (H0O k c) (c+2*k) 0 (c+6*k) 0 := by
  refine ⟨by mem_tac, by mem_tac, ?_, ⟨_, _, by mem_tac, end_b1lo p h0 hp hc⟩,
    ⟨_, _, by mem_tac, (ed_comm p h0).mp hL⟩⟩
  cells_tac

/-- The fourth E option closes a cycle. -/
lemma okE : ed p h0 (c+2*k) 1 c 0 ∨ ed p h0 (c+2*k) (2*k-1) c (2*k) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hL, hH⟩ := hcon
  let S : ℕ → ℕ → Prop := fun x y => H0E k c x y ∧ ¬ (x = c ∧ y = 0)
  apply closed_false p h0 hp S (by intro x y hS; simp only [S] at hS; (try unfold HqE at hS); (try unfold H0E at hS); (try unfold HqO at hS); (try unfold H0O at hS); (try unfold V0 at hS); (try unfold V1 at hS); (try unfold V2 at hS); (try unfold V3 at hS); omega)
    (xu := c+4*k) (yu := 0) (xw := c) (yw := 0) ?_ ?_ (by omega) (by omega) (by simp [S])
  · intro x y hS
    simp only [S] at hS
    (try unfold HqE at hS); (try unfold H0E at hS); (try unfold HqO at hS); (try unfold H0O at hS); (try unfold V0 at hS); (try unfold V1 at hS); (try unfold V2 at hS); (try unfold V3 at hS)
    have hx : x = c ∨ x = c+2*k ∨ x = c+4*k ∨ x = c+6*k := by omega
    have hy : y = 0 ∨ y = 1 ∨ (2 ≤ y ∧ y + 2 ≤ 2*k) ∨ y = 2*k-1 ∨ y = 2*k := by omega
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | hy' | rfl | rfl <;>
      first | (exfalso; omega) | (simp only [S]; good_tac)
  · simp only [S]; constructor <;> mem_tac

/-- The fourth O option closes a cycle. -/
lemma okO : ed p h0 (c+4*k) 1 (c+6*k) 0 ∨ ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hL, hH⟩ := hcon
  let S : ℕ → ℕ → Prop := fun x y => H0O k c x y ∧ ¬ (x = c+6*k ∧ y = 0)
  apply closed_false p h0 hp S (by intro x y hS; simp only [S] at hS; (try unfold HqE at hS); (try unfold H0E at hS); (try unfold HqO at hS); (try unfold H0O at hS); (try unfold V0 at hS); (try unfold V1 at hS); (try unfold V2 at hS); (try unfold V3 at hS); omega)
    (xu := c) (yu := 1) (xw := c+6*k) (yw := 0) ?_ ?_ (by omega) (by omega) (by simp [S])
  · intro x y hS
    simp only [S] at hS
    (try unfold HqE at hS); (try unfold H0E at hS); (try unfold HqO at hS); (try unfold H0O at hS); (try unfold V0 at hS); (try unfold V1 at hS); (try unfold V2 at hS); (try unfold V3 at hS)
    have hx : x = c ∨ x = c+2*k ∨ x = c+4*k ∨ x = c+6*k := by omega
    have hy : y = 0 ∨ y = 1 ∨ (2 ≤ y ∧ y + 2 ≤ 2*k) ∨ y = 2*k-1 ∨ y = 2*k := by omega
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | hy' | rfl | rfl <;>
      first | (exfalso; omega) | (simp only [S]; good_tac)
  · simp only [S]; constructor <;> mem_tac

end E8

end KL
