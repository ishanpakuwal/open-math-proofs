import Mathlib

/-! Pallister's affine E8 frieze: local identities generated from row propagation. -/

structure E8 (K : Type*) [Field K] where
  a : ℤ → K
  b : ℤ → K
  c : ℤ → K
  d : ℤ → K
  e : ℤ → K
  f : ℤ → K
  g : ℤ → K
  h : ℤ → K
  i : ℤ → K
  ha : ∀ n, a (n + 1) * a n = 1 + b n
  hb : ∀ n, b (n + 1) * b n = 1 + a (n + 1) * c (n + 1)
  hc : ∀ n, c (n + 1) * c n = 1 + b n * d n
  hd : ∀ n, d (n + 1) * d n = 1 + c (n + 1) * e (n + 1)
  he : ∀ n, e (n + 1) * e n = 1 + d n * f n
  hf : ∀ n, f (n + 1) * f n = 1 + e (n + 1) * g (n + 1) * h (n + 1)
  hg : ∀ n, g (n + 1) * g n = 1 + f n
  hh : ∀ n, h (n + 1) * h n = 1 + f n * i n
  hi : ∀ n, i (n + 1) * i n = 1 + h (n + 1)
  na : ∀ n, a n ≠ 0
  nb : ∀ n, b n ≠ 0
  nc : ∀ n, c n ≠ 0
  nd : ∀ n, d n ≠ 0
  ne : ∀ n, e n ≠ 0
  nf : ∀ n, f n ≠ 0
  ng : ∀ n, g n ≠ 0
  nh : ∀ n, h n ≠ 0
  ni : ∀ n, i n ≠ 0

namespace E8
variable {K : Type*} [Field K] (E : E8 K)

theorem L2 (n : ℤ) : E.a (n + 2) * E.b (n + 0) = (E.a (n + 0)) + (E.c (n + 1)) := by
  have h0 := E.ha (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.ha (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hb (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.a (n + 1) ≠ 0 := by
    exact E.na _
  have key : (E.a (n + 1)) * ((-(E.a (n + 0))) + (-(E.c (n + 1))) + (E.a (n + 2) * E.b (n + 0))) = 0 := by
    linear_combination (E.b (n + 0)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L8 (n : ℤ) : E.a (n + 3) * E.c (n + 1) = (E.b (n + 0)) + (E.d (n + 1)) := by
  have h0 := L2 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hb (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hc (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.b (n + 1) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 1)) * ((-(E.b (n + 0))) + (-(E.d (n + 1))) + (E.a (n + 3) * E.c (n + 1))) = 0 := by
    linear_combination (E.c (n + 1)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L7 (n : ℤ) : E.a (n + 3) * E.d (n + 0) = (E.c (n + 0)) + (E.e (n + 1)) := by
  have h0 := L8 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hc (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hd (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.c (n + 1) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 1)) * ((-(E.c (n + 0))) + (-(E.e (n + 1))) + (E.a (n + 3) * E.d (n + 0))) = 0 := by
    linear_combination (E.d (n + 0)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L6 (n : ℤ) : E.a (n + 4) * E.e (n + 1) = (E.d (n + 0)) + (E.f (n + 1)) := by
  have h0 := L7 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hd (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.he (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.d (n + 1) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 1)) * ((-(E.d (n + 0))) + (-(E.f (n + 1))) + (E.a (n + 4) * E.e (n + 1))) = 0 := by
    linear_combination (E.e (n + 1)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L5 (n : ℤ) : E.a (n + 4) * E.f (n + 0) = (E.e (n + 0)) + (E.g (n + 1) * E.h (n + 1)) := by
  have h0 := L6 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.he (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hf (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.e (n + 1) ≠ 0 := by
    exact E.ne _
  have key : (E.e (n + 1)) * ((-(E.e (n + 0))) + (E.a (n + 4) * E.f (n + 0)) + (-(E.g (n + 1) * E.h (n + 1)))) = 0 := by
    linear_combination (E.f (n + 0)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L9 (n : ℤ) : E.f (n + 1) * E.g (n + 0) = (E.g (n + 2)) + (E.e (n + 1) * E.h (n + 1)) := by
  have h0 := E.hg (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hg (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hf (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.g (n + 1) ≠ 0 := by
    exact E.ng _
  have key : (E.g (n + 1)) * ((-(E.g (n + 2))) + (E.f (n + 1) * E.g (n + 0)) + (-(E.e (n + 1) * E.h (n + 1)))) = 0 := by
    linear_combination (E.f (n + 1)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L4 (n : ℤ) : E.a (n + 5) * E.h (n + 1) = (E.g (n + 0)) + (E.g (n + 2) * E.i (n + 1)) := by
  have h0 := L5 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hh (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L9 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.f (n + 1) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 1)) * ((-(E.g (n + 0))) + (E.a (n + 5) * E.h (n + 1)) + (-(E.g (n + 2) * E.i (n + 1)))) = 0 := by
    linear_combination (E.h (n + 1)) * h0 + (E.g (n + 2)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L15 (n : ℤ) : E.a (n + 0) * E.b (n + 1) = (E.a (n + 2)) + (E.c (n + 1)) := by
  have h0 := E.ha (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.ha (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hb (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.a (n + 1) ≠ 0 := by
    exact E.na _
  have key : (E.a (n + 1)) * ((-(E.a (n + 2))) + (-(E.c (n + 1))) + (E.a (n + 0) * E.b (n + 1))) = 0 := by
    linear_combination (E.b (n + 1)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L14 (n : ℤ) : E.a (n + 0) * E.c (n + 2) = (E.b (n + 2)) + (E.d (n + 1)) := by
  have h0 := L15 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hb (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hc (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.b (n + 1) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 1)) * ((-(E.b (n + 2))) + (-(E.d (n + 1))) + (E.a (n + 0) * E.c (n + 2))) = 0 := by
    linear_combination (E.c (n + 2)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L13 (n : ℤ) : E.a (n + 0) * E.d (n + 2) = (E.c (n + 3)) + (E.e (n + 2)) := by
  have h0 := L14 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hc (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hd (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.c (n + 2) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 2)) * ((-(E.c (n + 3))) + (-(E.e (n + 2))) + (E.a (n + 0) * E.d (n + 2))) = 0 := by
    linear_combination (E.d (n + 2)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L12 (n : ℤ) : E.a (n + 0) * E.e (n + 3) = (E.d (n + 3)) + (E.f (n + 2)) := by
  have h0 := L13 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hd (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.he (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.d (n + 2) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 2)) * ((-(E.d (n + 3))) + (-(E.f (n + 2))) + (E.a (n + 0) * E.e (n + 3))) = 0 := by
    linear_combination (E.e (n + 3)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L11 (n : ℤ) : E.a (n + 0) * E.f (n + 3) = (E.e (n + 4)) + (E.g (n + 3) * E.h (n + 3)) := by
  have h0 := L12 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.he (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hf (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.e (n + 3) ≠ 0 := by
    exact E.ne _
  have key : (E.e (n + 3)) * ((-(E.e (n + 4))) + (E.a (n + 0) * E.f (n + 3)) + (-(E.g (n + 3) * E.h (n + 3)))) = 0 := by
    linear_combination (E.f (n + 3)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L16 (n : ℤ) : E.f (n + 0) * E.g (n + 2) = (E.g (n + 0)) + (E.e (n + 1) * E.h (n + 1)) := by
  have h0 := E.hg (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hg (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hf (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.g (n + 1) ≠ 0 := by
    exact E.ng _
  have key : (E.g (n + 1)) * ((-(E.g (n + 0))) + (E.f (n + 0) * E.g (n + 2)) + (-(E.e (n + 1) * E.h (n + 1)))) = 0 := by
    linear_combination (E.f (n + 0)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L10 (n : ℤ) : E.a (n + 0) * E.h (n + 4) = (E.g (n + 5)) + (E.g (n + 3) * E.i (n + 3)) := by
  have h0 := L11 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hh (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L16 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.f (n + 3) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 3)) * ((-(E.g (n + 5))) + (E.a (n + 0) * E.h (n + 4)) + (-(E.g (n + 3) * E.i (n + 3)))) = 0 := by
    linear_combination (E.h (n + 4)) * h0 + (E.g (n + 3)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L3 (n : ℤ) : E.a (n + 8) * E.i (n + 3) = (E.a (n + 0)) + (E.g (n + 5)) := by
  have h0 := L4 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hi (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L10 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.h (n + 4) ≠ 0 := by
    exact E.nh _
  have key : (E.h (n + 4)) * ((-(E.a (n + 0))) + (-(E.g (n + 5))) + (E.a (n + 8) * E.i (n + 3))) = 0 := by
    linear_combination (E.i (n + 3)) * h0 + (E.g (n + 5)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L19 (n : ℤ) : E.g (n + 0) * E.h (n + 2) = (E.a (n + 5)) + (E.e (n + 1) * E.i (n + 1)) := by
  have h0 := L9 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hh (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L5 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.f (n + 1) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 1)) * ((-(E.a (n + 5))) + (E.g (n + 0) * E.h (n + 2)) + (-(E.e (n + 1) * E.i (n + 1)))) = 0 := by
    linear_combination (E.h (n + 2)) * h0 + (E.e (n + 1)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L21 (n : ℤ) : E.h (n + 1) * E.i (n + 2) = (E.f (n + 1)) + (E.i (n + 0)) := by
  have h0 := E.hi (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hi (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hh (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.i (n + 1) ≠ 0 := by
    exact E.ni _
  have key : (E.i (n + 1)) * ((-(E.f (n + 1))) + (-(E.i (n + 0))) + (E.h (n + 1) * E.i (n + 2))) = 0 := by
    linear_combination (E.h (n + 1)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L22 (n : ℤ) : E.a (n + 0) * E.f (n + 4) = (E.e (n + 4) * E.i (n + 3)) + (E.g (n + 5) * E.i (n + 5)) := by
  have h0 := L10 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L9 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L21 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.h (n + 4) ≠ 0 := by
    exact E.nh _
  have key : (E.h (n + 4)) * ((E.a (n + 0) * E.f (n + 4)) + (-(E.e (n + 4) * E.i (n + 3))) + (-(E.g (n + 5) * E.i (n + 5)))) = 0 := by
    linear_combination (E.f (n + 4)) * h0 + (E.i (n + 3)) * h1 - (E.g (n + 5)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L20 (n : ℤ) : E.g (n + 3) * E.i (n + 5) = (E.a (n + 0)) + (E.e (n + 4)) := by
  have h0 := L9 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L21 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L22 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.f (n + 4) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 4)) * ((-(E.a (n + 0))) + (-(E.e (n + 4))) + (E.g (n + 3) * E.i (n + 5))) = 0 := by
    linear_combination (E.i (n + 5)) * h0 + (E.e (n + 4)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L23 (n : ℤ) : E.a (n + 0) * E.i (n + 4) = (E.a (n + 8)) + (E.g (n + 3)) := by
  have h0 := L10 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hi (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L4 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.h (n + 4) ≠ 0 := by
    exact E.nh _
  have key : (E.h (n + 4)) * ((-(E.a (n + 8))) + (-(E.g (n + 3))) + (E.a (n + 0) * E.i (n + 4))) = 0 := by
    linear_combination (E.i (n + 4)) * h0 + (E.g (n + 3)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L18 (n : ℤ) : E.a (n + 0) * E.h (n + 5) = (E.e (n + 4)) + (E.a (n + 8) * E.i (n + 5)) := by
  have h0 := L19 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L20 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L23 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.g (n + 3) ≠ 0 := by
    exact E.ng _
  have key : (E.g (n + 3)) * ((-(E.e (n + 4))) + (E.a (n + 0) * E.h (n + 5)) + (-(E.a (n + 8) * E.i (n + 5)))) = 0 := by
    linear_combination (E.a (n + 0)) * h0 + (-(E.a (n + 8))) * h1 - (-(E.e (n + 4))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L28 (n : ℤ) : E.g (n + 5) * E.h (n + 3) = (E.a (n + 0)) + (E.e (n + 4) * E.i (n + 3)) := by
  have h0 := L16 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hh (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L11 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.f (n + 3) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 3)) * ((-(E.a (n + 0))) + (E.g (n + 5) * E.h (n + 3)) + (-(E.e (n + 4) * E.i (n + 3)))) = 0 := by
    linear_combination (E.h (n + 3)) * h0 + (E.e (n + 4)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L30 (n : ℤ) : E.h (n + 2) * E.i (n + 0) = (E.f (n + 1)) + (E.i (n + 2)) := by
  have h0 := E.hi (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hi (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hh (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.i (n + 1) ≠ 0 := by
    exact E.ni _
  have key : (E.i (n + 1)) * ((-(E.f (n + 1))) + (-(E.i (n + 2))) + (E.h (n + 2) * E.i (n + 0))) = 0 := by
    linear_combination (E.h (n + 2)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L31 (n : ℤ) : E.a (n + 6) * E.f (n + 1) = (E.e (n + 2) * E.i (n + 2)) + (E.g (n + 1) * E.i (n + 0)) := by
  have h0 := L4 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L16 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L30 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.h (n + 2) ≠ 0 := by
    exact E.nh _
  have key : (E.h (n + 2)) * ((E.a (n + 6) * E.f (n + 1)) + (-(E.e (n + 2) * E.i (n + 2))) + (-(E.g (n + 1) * E.i (n + 0)))) = 0 := by
    linear_combination (E.f (n + 1)) * h0 + (E.i (n + 2)) * h1 - (E.g (n + 1)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L29 (n : ℤ) : E.g (n + 3) * E.i (n + 0) = (E.a (n + 6)) + (E.e (n + 2)) := by
  have h0 := L16 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L30 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L31 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.f (n + 1) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 1)) * ((-(E.a (n + 6))) + (-(E.e (n + 2))) + (E.g (n + 3) * E.i (n + 0))) = 0 := by
    linear_combination (E.i (n + 0)) * h0 + (E.e (n + 2)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L27 (n : ℤ) : E.a (n + 8) * E.h (n + 3) = (E.e (n + 4)) + (E.a (n + 0) * E.i (n + 2)) := by
  have h0 := L28 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L29 E (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L3 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.g (n + 5) ≠ 0 := by
    exact E.ng _
  have key : (E.g (n + 5)) * ((-(E.e (n + 4))) + (E.a (n + 8) * E.h (n + 3)) + (-(E.a (n + 0) * E.i (n + 2)))) = 0 := by
    linear_combination (E.a (n + 8)) * h0 + (-(E.a (n + 0))) * h1 - (-(E.e (n + 4))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L33 (n : ℤ) : E.e (n + 4) * E.f (n + 2) = (E.a (n + 0)) + (E.d (n + 3) * E.g (n + 3) * E.h (n + 3)) := by
  have h0 := E.he (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L12 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hf (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.e (n + 3) ≠ 0 := by
    exact E.ne _
  have key : (E.e (n + 3)) * ((-(E.a (n + 0))) + (E.e (n + 4) * E.f (n + 2)) + (-(E.d (n + 3) * E.g (n + 3) * E.h (n + 3)))) = 0 := by
    linear_combination (E.f (n + 2)) * h0 + (-1) * h1 - (-(E.d (n + 3))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L34 (n : ℤ) : E.d (n + 3) * E.e (n + 2) = (E.a (n + 0)) + (E.c (n + 3) * E.f (n + 2)) := by
  have h0 := E.hd (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L13 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.he (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.d (n + 2) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 2)) * ((-(E.a (n + 0))) + (E.d (n + 3) * E.e (n + 2)) + (-(E.c (n + 3) * E.f (n + 2)))) = 0 := by
    linear_combination (E.e (n + 2)) * h0 + (-1) * h1 - (-(E.c (n + 3))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L32 (n : ℤ) : E.e (n + 2) * E.e (n + 4) = (E.a (n + 0) * E.a (n + 6)) + (E.c (n + 3) * E.g (n + 3) * E.h (n + 3)) := by
  have h0 := L33 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L5 E (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L34 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.f (n + 2) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 2)) * ((E.e (n + 2) * E.e (n + 4)) + (-(E.a (n + 0) * E.a (n + 6))) + (-(E.c (n + 3) * E.g (n + 3) * E.h (n + 3)))) = 0 := by
    linear_combination (E.e (n + 2)) * h0 + (-(E.a (n + 0))) * h1 - (-(E.g (n + 3) * E.h (n + 3))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L26 (n : ℤ) : E.a (n + 8) * E.e (n + 2) = (E.a (n + 0) * E.g (n + 1)) + (E.c (n + 3) * E.g (n + 3)) := by
  have h0 := L27 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L19 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L32 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.h (n + 3) ≠ 0 := by
    exact E.nh _
  have key : (E.h (n + 3)) * ((E.a (n + 8) * E.e (n + 2)) + (-(E.a (n + 0) * E.g (n + 1))) + (-(E.c (n + 3) * E.g (n + 3)))) = 0 := by
    linear_combination (E.e (n + 2)) * h0 + (-(E.a (n + 0))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L25 (n : ℤ) : E.a (n + 7) * E.d (n + 1) = (E.g (n + 0)) + (E.c (n + 2) * E.i (n + 3)) := by
  have h0 := L13 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L23 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L26 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.a (n + -1) ≠ 0 := by
    exact E.na _
  have key : (E.a (n + -1)) * ((-(E.g (n + 0))) + (E.a (n + 7) * E.d (n + 1)) + (-(E.c (n + 2) * E.i (n + 3)))) = 0 := by
    linear_combination (E.a (n + 7)) * h0 + (-(E.c (n + 2))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L37 (n : ℤ) : E.f (n + 0) * E.i (n + 2) = (E.h (n + 0)) + (E.e (n + 1) * E.g (n + 1)) := by
  have h0 := L21 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hf (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hh (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.g (n + 1) * E.h (n + 1) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]; refine ⟨E.ng _, E.nh _⟩
  have key : (E.g (n + 1) * E.h (n + 1)) * ((-(E.h (n + 0))) + (E.f (n + 0) * E.i (n + 2)) + (-(E.e (n + 1) * E.g (n + 1)))) = 0 := by
    linear_combination (E.f (n + 0) * E.g (n + 1)) * h0 + (E.g (n + 1)) * h1 - (E.g (n + 1)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L36 (n : ℤ) : E.e (n + 1) * E.i (n + 3) = (E.g (n + 0)) + (E.d (n + 1) * E.g (n + 2)) := by
  have h0 := L37 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.he (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L9 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.f (n + 1) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 1)) * ((-(E.g (n + 0))) + (E.e (n + 1) * E.i (n + 3)) + (-(E.d (n + 1) * E.g (n + 2)))) = 0 := by
    linear_combination (E.e (n + 1)) * h0 + (E.g (n + 2)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L41 (n : ℤ) : E.b (n + 0) * E.c (n + 2) = (E.a (n + 3)) + (E.a (n + 1) * E.d (n + 1)) := by
  have h0 := E.hb (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L2 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hc (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.b (n + 1) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 1)) * ((-(E.a (n + 3))) + (E.b (n + 0) * E.c (n + 2)) + (-(E.a (n + 1) * E.d (n + 1)))) = 0 := by
    linear_combination (E.c (n + 2)) * h0 + (-1) * h1 - (-(E.a (n + 1))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L42 (n : ℤ) : E.b (n + 2) * E.c (n + 1) = (E.a (n + 0)) + (E.a (n + 2) * E.d (n + 1)) := by
  have h0 := E.hb (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L15 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hc (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.b (n + 1) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 1)) * ((-(E.a (n + 0))) + (E.b (n + 2) * E.c (n + 1)) + (-(E.a (n + 2) * E.d (n + 1)))) = 0 := by
    linear_combination (E.c (n + 1)) * h0 + (-1) * h1 - (-(E.a (n + 2))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L40 (n : ℤ) : E.b (n + 0) * E.d (n + 2) = (E.b (n + 3)) + (E.a (n + 1) * E.e (n + 2)) := by
  have h0 := L41 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L42 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hd (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.c (n + 2) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 2)) * ((-(E.b (n + 3))) + (E.b (n + 0) * E.d (n + 2)) + (-(E.a (n + 1) * E.e (n + 2)))) = 0 := by
    linear_combination (E.d (n + 2)) * h0 + (-1) * h1 - (-(E.a (n + 1))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L39 (n : ℤ) : E.b (n + 0) * E.c (n + 3) = (E.e (n + 2)) + (E.a (n + 0) * E.b (n + 3)) := by
  have h0 := L40 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L14 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L13 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.d (n + 2) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 2)) * ((-(E.e (n + 2))) + (E.b (n + 0) * E.c (n + 3)) + (-(E.a (n + 0) * E.b (n + 3)))) = 0 := by
    linear_combination (E.c (n + 3)) * h0 + (E.e (n + 2)) * h1 - (E.b (n + 3)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L46 (n : ℤ) : E.b (n + 3) * E.d (n + 1) = (E.b (n + 0)) + (E.a (n + 3) * E.e (n + 2)) := by
  have h0 := L42 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L41 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hd (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.c (n + 2) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 2)) * ((-(E.b (n + 0))) + (E.b (n + 3) * E.d (n + 1)) + (-(E.a (n + 3) * E.e (n + 2)))) = 0 := by
    linear_combination (E.d (n + 1)) * h0 + (-1) * h1 - (-(E.a (n + 3))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L45 (n : ℤ) : E.b (n + 3) * E.c (n + 1) = (E.e (n + 2)) + (E.a (n + 4) * E.b (n + 0)) := by
  have h0 := L46 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L8 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L7 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.d (n + 1) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 1)) * ((-(E.e (n + 2))) + (E.b (n + 3) * E.c (n + 1)) + (-(E.a (n + 4) * E.b (n + 0)))) = 0 := by
    linear_combination (E.c (n + 1)) * h0 + (E.e (n + 2)) * h1 - (E.b (n + 0)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L44 (n : ℤ) : E.c (n + 1) * E.c (n + 3) = (E.a (n + 0) * E.a (n + 4)) + (E.a (n + 2) * E.e (n + 2)) := by
  have h0 := L39 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L45 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L2 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.b (n + 0) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 0)) * ((E.c (n + 1) * E.c (n + 3)) + (-(E.a (n + 0) * E.a (n + 4))) + (-(E.a (n + 2) * E.e (n + 2)))) = 0 := by
    linear_combination (E.c (n + 1)) * h0 + (E.a (n + 0)) * h1 - (E.e (n + 2)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L43 (n : ℤ) : E.c (n + 0) * E.d (n + 1) = (E.a (n + 3)) + (E.b (n + 0) * E.e (n + 1)) := by
  have h0 := L44 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L41 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L13 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.c (n + 2) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 2)) * ((-(E.a (n + 3))) + (E.c (n + 0) * E.d (n + 1)) + (-(E.b (n + 0) * E.e (n + 1)))) = 0 := by
    linear_combination (E.d (n + 1)) * h0 + (-(E.e (n + 1))) * h1 - (-(E.a (n + 3))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L38 (n : ℤ) : E.b (n + 0) * E.e (n + 4) = (E.a (n + 0) * E.d (n + 4)) + (E.g (n + 3) * E.h (n + 3)) := by
  have h0 := L39 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L43 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L32 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.c (n + 3) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 3)) * ((E.b (n + 0) * E.e (n + 4)) + (-(E.a (n + 0) * E.d (n + 4))) + (-(E.g (n + 3) * E.h (n + 3)))) = 0 := by
    linear_combination (E.e (n + 4)) * h0 + (-(E.a (n + 0))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L35 (n : ℤ) : E.h (n + 3) * E.i (n + 6) = (E.b (n + 0)) + (E.d (n + 4) * E.i (n + 3)) := by
  have h0 := L36 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L28 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L38 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.e (n + 4) ≠ 0 := by
    exact E.ne _
  have key : (E.e (n + 4)) * ((-(E.b (n + 0))) + (E.h (n + 3) * E.i (n + 6)) + (-(E.d (n + 4) * E.i (n + 3)))) = 0 := by
    linear_combination (E.h (n + 3)) * h0 + (E.d (n + 4)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L49 (n : ℤ) : E.b (n + 0) * E.b (n + 2) = (E.d (n + 1)) + (E.a (n + 0) * E.a (n + 3)) := by
  have h0 := L42 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L8 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L2 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.c (n + 1) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 1)) * ((-(E.d (n + 1))) + (E.b (n + 0) * E.b (n + 2)) + (-(E.a (n + 0) * E.a (n + 3)))) = 0 := by
    linear_combination (E.b (n + 0)) * h0 + (-(E.a (n + 0))) * h1 - (-(E.d (n + 1))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L51 (n : ℤ) : E.c (n + 3) * E.d (n + 1) = (E.a (n + 0)) + (E.b (n + 2) * E.e (n + 2)) := by
  have h0 := L44 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L42 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L7 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.c (n + 1) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 1)) * ((-(E.a (n + 0))) + (E.c (n + 3) * E.d (n + 1)) + (-(E.b (n + 2) * E.e (n + 2)))) = 0 := by
    linear_combination (E.d (n + 1)) * h0 + (-(E.e (n + 2))) * h1 - (-(E.a (n + 0))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L50 (n : ℤ) : E.d (n + 1) * E.d (n + 3) = (E.a (n + 0) * E.a (n + 5)) + (E.b (n + 2) * E.f (n + 2)) := by
  have h0 := L34 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L6 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L51 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.e (n + 2) ≠ 0 := by
    exact E.ne _
  have key : (E.e (n + 2)) * ((E.d (n + 1) * E.d (n + 3)) + (-(E.a (n + 0) * E.a (n + 5))) + (-(E.b (n + 2) * E.f (n + 2)))) = 0 := by
    linear_combination (E.d (n + 1)) * h0 + (-(E.a (n + 0))) * h1 - (-(E.f (n + 2))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L48 (n : ℤ) : E.b (n + 0) * E.d (n + 3) = (E.f (n + 2)) + (E.a (n + 0) * E.c (n + 4)) := by
  have h0 := L49 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L41 E (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L50 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.b (n + 2) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 2)) * ((-(E.f (n + 2))) + (E.b (n + 0) * E.d (n + 3)) + (-(E.a (n + 0) * E.c (n + 4)))) = 0 := by
    linear_combination (E.d (n + 3)) * h0 + (-(E.a (n + 0))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L53 (n : ℤ) : E.c (n + 0) * E.e (n + 2) = (E.b (n + 3)) + (E.b (n + 0) * E.f (n + 1)) := by
  have h0 := L43 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L46 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.he (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.d (n + 1) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 1)) * ((-(E.b (n + 3))) + (E.c (n + 0) * E.e (n + 2)) + (-(E.b (n + 0) * E.f (n + 1)))) = 0 := by
    linear_combination (E.e (n + 2)) * h0 + (-1) * h1 - (-(E.b (n + 0))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L54 (n : ℤ) : E.c (n + 4) * E.e (n + 2) = (E.b (n + 0)) + (E.b (n + 3) * E.f (n + 2)) := by
  have h0 := L51 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L40 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.he (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.d (n + 2) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 2)) * ((-(E.b (n + 0))) + (E.c (n + 4) * E.e (n + 2)) + (-(E.b (n + 3) * E.f (n + 2)))) = 0 := by
    linear_combination (E.e (n + 2)) * h0 + (-1) * h1 - (-(E.b (n + 3))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L52 (n : ℤ) : E.c (n + 0) * E.f (n + 2) = (E.c (n + 4)) + (E.b (n + 0) * E.g (n + 2) * E.h (n + 2)) := by
  have h0 := L53 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hf (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L54 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.e (n + 2) ≠ 0 := by
    exact E.ne _
  have key : (E.e (n + 2)) * ((-(E.c (n + 4))) + (E.c (n + 0) * E.f (n + 2)) + (-(E.b (n + 0) * E.g (n + 2) * E.h (n + 2)))) = 0 := by
    linear_combination (E.f (n + 2)) * h0 + (E.b (n + 0)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L47 (n : ℤ) : E.c (n + 1) * E.d (n + 4) = (E.b (n + 0) * E.c (n + 5)) + (E.g (n + 3) * E.h (n + 3)) := by
  have h0 := L48 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hb (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L52 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.b (n + 1) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 1)) * ((E.c (n + 1) * E.d (n + 4)) + (-(E.b (n + 0) * E.c (n + 5))) + (-(E.g (n + 3) * E.h (n + 3)))) = 0 := by
    linear_combination (E.c (n + 1)) * h0 + (-(E.c (n + 5))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L24 (n : ℤ) : E.a (n + 9) * E.h (n + 2) = (E.c (n + 0)) + (E.c (n + 4) * E.i (n + 2)) := by
  have h0 := L25 E (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L35 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L47 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.d (n + 3) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 3)) * ((-(E.c (n + 0))) + (E.a (n + 9) * E.h (n + 2)) + (-(E.c (n + 4) * E.i (n + 2)))) = 0 := by
    linear_combination (E.h (n + 2)) * h0 + (E.c (n + 4)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L56 (n : ℤ) : E.c (n + 4) * E.f (n + 1) = (E.c (n + 0)) + (E.b (n + 3) * E.g (n + 2) * E.h (n + 2)) := by
  have h0 := L54 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hf (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L53 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.e (n + 2) ≠ 0 := by
    exact E.ne _
  have key : (E.e (n + 2)) * ((-(E.c (n + 0))) + (E.c (n + 4) * E.f (n + 1)) + (-(E.b (n + 3) * E.g (n + 2) * E.h (n + 2)))) = 0 := by
    linear_combination (E.f (n + 1)) * h0 + (E.b (n + 3)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L58 (n : ℤ) : E.c (n + 1) * E.d (n + 3) = (E.a (n + 0) * E.b (n + 4)) + (E.a (n + 2) * E.f (n + 2)) := by
  have h0 := L53 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L40 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L12 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.e (n + 3) ≠ 0 := by
    exact E.ne _
  have key : (E.e (n + 3)) * ((E.c (n + 1) * E.d (n + 3)) + (-(E.a (n + 0) * E.b (n + 4))) + (-(E.a (n + 2) * E.f (n + 2)))) = 0 := by
    linear_combination (E.d (n + 3)) * h0 + (E.f (n + 2)) * h1 - (E.b (n + 4)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L57 (n : ℤ) : E.b (n + 3) * E.e (n + 1) = (E.c (n + 0)) + (E.a (n + 3) * E.f (n + 1)) := by
  have h0 := L34 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L58 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L42 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.d (n + 2) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 2)) * ((-(E.c (n + 0))) + (E.b (n + 3) * E.e (n + 1)) + (-(E.a (n + 3) * E.f (n + 1)))) = 0 := by
    linear_combination (E.b (n + 3)) * h0 + (-1) * h1 - (-(E.f (n + 1))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L55 (n : ℤ) : E.c (n + 4) * E.e (n + 1) = (E.a (n + 5) * E.c (n + 0)) + (E.a (n + 3) * E.g (n + 2) * E.h (n + 2)) := by
  have h0 := L56 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L57 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L5 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.f (n + 1) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 1)) * ((E.c (n + 4) * E.e (n + 1)) + (-(E.a (n + 5) * E.c (n + 0))) + (-(E.a (n + 3) * E.g (n + 2) * E.h (n + 2)))) = 0 := by
    linear_combination (E.e (n + 1)) * h0 + (E.g (n + 2) * E.h (n + 2)) * h1 - (E.c (n + 0)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L17 (n : ℤ) : E.a (n + 0) * E.c (n + 7) = (E.a (n + 12) * E.a (n + 8)) + (E.a (n + 6) * E.g (n + 5)) := by
  have h0 := L18 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L24 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L55 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.h (n + 5) ≠ 0 := by
    exact E.nh _
  have key : (E.h (n + 5)) * ((E.a (n + 0) * E.c (n + 7)) + (-(E.a (n + 12) * E.a (n + 8))) + (-(E.a (n + 6) * E.g (n + 5)))) = 0 := by
    linear_combination (E.c (n + 7)) * h0 + (-(E.a (n + 8))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L1 (n : ℤ) : E.a (n + 0) * E.b (n + 6) = (E.a (n + 12)) + (E.a (n + 6) * E.i (n + 3)) := by
  have h0 := L2 E (n + 6)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L3 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L17 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.a (n + 8) ≠ 0 := by
    exact E.na _
  have key : (E.a (n + 8)) * ((-(E.a (n + 12))) + (E.a (n + 0) * E.b (n + 6)) + (-(E.a (n + 6) * E.i (n + 3)))) = 0 := by
    linear_combination (E.a (n + 0)) * h0 + (-(E.a (n + 6))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L61 (n : ℤ) : E.a (n + 0) * E.e (n + 6) = (E.a (n + 8) * E.g (n + 7)) + (E.c (n + 5) * E.g (n + 5)) := by
  have h0 := L18 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L28 E (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L32 E (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.h (n + 5) ≠ 0 := by
    exact E.nh _
  have key : (E.h (n + 5)) * ((E.a (n + 0) * E.e (n + 6)) + (-(E.a (n + 8) * E.g (n + 7))) + (-(E.c (n + 5) * E.g (n + 5)))) = 0 := by
    linear_combination (E.e (n + 6)) * h0 + (-(E.a (n + 8))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L60 (n : ℤ) : E.a (n + 0) * E.d (n + 5) = (E.g (n + 7)) + (E.c (n + 5) * E.i (n + 3)) := by
  have h0 := L7 E (n + 5)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L3 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L61 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.a (n + 8) ≠ 0 := by
    exact E.na _
  have key : (E.a (n + 8)) * ((-(E.g (n + 7))) + (E.a (n + 0) * E.d (n + 5)) + (-(E.c (n + 5) * E.i (n + 3)))) = 0 := by
    linear_combination (E.a (n + 0)) * h0 + (-(E.c (n + 5))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L63 (n : ℤ) : E.a (n + 0) * E.g (n + 4) = (E.h (n + 3)) + (E.i (n + 5)) := by
  have h0 := L11 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hg (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L37 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.f (n + 3) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 3)) * ((-(E.h (n + 3))) + (-(E.i (n + 5))) + (E.a (n + 0) * E.g (n + 4))) = 0 := by
    linear_combination (E.g (n + 4)) * h0 + (E.h (n + 3)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L64 (n : ℤ) : E.e (n + 2) * E.i (n + 5) = (E.a (n + 0) * E.i (n + 0)) + (E.c (n + 3) * E.h (n + 3)) := by
  have h0 := L20 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L29 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L32 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.g (n + 3) ≠ 0 := by
    exact E.ng _
  have key : (E.g (n + 3)) * ((E.e (n + 2) * E.i (n + 5)) + (-(E.a (n + 0) * E.i (n + 0))) + (-(E.c (n + 3) * E.h (n + 3)))) = 0 := by
    linear_combination (E.e (n + 2)) * h0 + (-(E.a (n + 0))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L62 (n : ℤ) : E.d (n + 2) * E.i (n + 5) = (E.i (n + 0)) + (E.c (n + 3) * E.g (n + 4)) := by
  have h0 := L13 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L63 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L64 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.a (n + 0) ≠ 0 := by
    exact E.na _
  have key : (E.a (n + 0)) * ((-(E.i (n + 0))) + (E.d (n + 2) * E.i (n + 5)) + (-(E.c (n + 3) * E.g (n + 4)))) = 0 := by
    linear_combination (E.i (n + 5)) * h0 + (-(E.c (n + 3))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L59 (n : ℤ) : E.a (n + 0) * E.c (n + 6) = (E.i (n + 8)) + (E.b (n + 5) * E.i (n + 3)) := by
  have h0 := L60 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hc (n + 5)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L62 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.d (n + 5) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 5)) * ((-(E.i (n + 8))) + (E.a (n + 0) * E.c (n + 6)) + (-(E.b (n + 5) * E.i (n + 3)))) = 0 := by
    linear_combination (E.c (n + 6)) * h0 + (E.i (n + 3)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L68 (n : ℤ) : E.b (n + 3) * E.d (n + 0) = (E.f (n + 1)) + (E.a (n + 4) * E.c (n + 0)) := by
  have h0 := L49 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L42 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L50 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.b (n + 1) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 1)) * ((-(E.f (n + 1))) + (E.b (n + 3) * E.d (n + 0)) + (-(E.a (n + 4) * E.c (n + 0)))) = 0 := by
    linear_combination (E.d (n + 0)) * h0 + (-(E.a (n + 4))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L67 (n : ℤ) : E.b (n + 4) * E.f (n + 1) = (E.d (n + 0)) + (E.a (n + 4) * E.g (n + 2) * E.h (n + 2)) := by
  have h0 := E.hb (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L68 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L56 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.b (n + 3) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 3)) * ((-(E.d (n + 0))) + (E.b (n + 4) * E.f (n + 1)) + (-(E.a (n + 4) * E.g (n + 2) * E.h (n + 2)))) = 0 := by
    linear_combination (E.f (n + 1)) * h0 + (-1) * h1 - (-(E.a (n + 4))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L70 (n : ℤ) : E.e (n + 0) * E.f (n + 1) = (E.a (n + 4)) + (E.d (n + 0) * E.g (n + 1) * E.h (n + 1)) := by
  have h0 := E.he (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L6 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hf (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.e (n + 1) ≠ 0 := by
    exact E.ne _
  have key : (E.e (n + 1)) * ((-(E.a (n + 4))) + (E.e (n + 0) * E.f (n + 1)) + (-(E.d (n + 0) * E.g (n + 1) * E.h (n + 1)))) = 0 := by
    linear_combination (E.f (n + 1)) * h0 + (-1) * h1 - (-(E.d (n + 0))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L69 (n : ℤ) : E.a (n + 0) * E.f (n + 5) = (E.a (n + 8) * E.h (n + 6)) + (E.d (n + 4) * E.g (n + 5)) := by
  have h0 := L18 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hh (n + 5)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L70 E (n + 4)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.h (n + 5) ≠ 0 := by
    exact E.nh _
  have key : (E.h (n + 5)) * ((E.a (n + 0) * E.f (n + 5)) + (-(E.a (n + 8) * E.h (n + 6))) + (-(E.d (n + 4) * E.g (n + 5)))) = 0 := by
    linear_combination (E.f (n + 5)) * h0 + (-(E.a (n + 8))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L66 (n : ℤ) : E.b (n + 8) * E.g (n + 5) = (E.a (n + 0)) + (E.a (n + 8) * E.h (n + 6)) := by
  have h0 := L67 E (n + 4)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hg (n + 5)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L69 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.f (n + 5) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 5)) * ((-(E.a (n + 0))) + (E.b (n + 8) * E.g (n + 5)) + (-(E.a (n + 8) * E.h (n + 6)))) = 0 := by
    linear_combination (E.g (n + 5)) * h0 + (E.a (n + 8) * E.h (n + 6)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L65 (n : ℤ) : E.a (n + 0) * E.g (n + 6) = (E.b (n + 8)) + (E.d (n + 4)) := by
  have h0 := E.hg (n + 5)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L66 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L69 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.g (n + 5) ≠ 0 := by
    exact E.ng _
  have key : (E.g (n + 5)) * ((-(E.b (n + 8))) + (-(E.d (n + 4))) + (E.a (n + 0) * E.g (n + 6))) = 0 := by
    linear_combination (E.a (n + 0)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L75 (n : ℤ) : E.f (n + 2) * E.i (n + 0) = (E.h (n + 3)) + (E.e (n + 2) * E.g (n + 2)) := by
  have h0 := L30 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hf (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := E.hh (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.g (n + 2) * E.h (n + 2) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]; refine ⟨E.ng _, E.nh _⟩
  have key : (E.g (n + 2) * E.h (n + 2)) * ((-(E.h (n + 3))) + (E.f (n + 2) * E.i (n + 0)) + (-(E.e (n + 2) * E.g (n + 2)))) = 0 := by
    linear_combination (E.f (n + 2) * E.g (n + 2)) * h0 + (E.g (n + 2)) * h1 - (E.g (n + 2)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L74 (n : ℤ) : E.e (n + 3) * E.i (n + 0) = (E.g (n + 4)) + (E.d (n + 2) * E.g (n + 2)) := by
  have h0 := L75 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.he (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L16 E (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.f (n + 2) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 2)) * ((-(E.g (n + 4))) + (E.e (n + 3) * E.i (n + 0)) + (-(E.d (n + 2) * E.g (n + 2)))) = 0 := by
    linear_combination (E.e (n + 3)) * h0 + (E.g (n + 2)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L76 (n : ℤ) : E.b (n + 4) * E.e (n + 1) = (E.a (n + 5) * E.d (n + 0)) + (E.g (n + 2) * E.h (n + 2)) := by
  have h0 := L45 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L51 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L32 E (n + -1)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.c (n + 2) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 2)) * ((E.b (n + 4) * E.e (n + 1)) + (-(E.a (n + 5) * E.d (n + 0))) + (-(E.g (n + 2) * E.h (n + 2)))) = 0 := by
    linear_combination (E.e (n + 1)) * h0 + (-(E.a (n + 5))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L73 (n : ℤ) : E.h (n + 4) * E.i (n + 0) = (E.b (n + 6)) + (E.d (n + 2) * E.i (n + 3)) := by
  have h0 := L74 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L19 E (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L76 E (n + 2)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.e (n + 3) ≠ 0 := by
    exact E.ne _
  have key : (E.e (n + 3)) * ((-(E.b (n + 6))) + (E.h (n + 4) * E.i (n + 0)) + (-(E.d (n + 2) * E.i (n + 3)))) = 0 := by
    linear_combination (E.h (n + 4)) * h0 + (E.d (n + 2)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L77 (n : ℤ) : E.c (n + 4) * E.d (n + 0) = (E.b (n + 4) * E.c (n + 0)) + (E.g (n + 2) * E.h (n + 2)) := by
  have h0 := L68 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hb (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L56 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.b (n + 3) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 3)) * ((E.c (n + 4) * E.d (n + 0)) + (-(E.b (n + 4) * E.c (n + 0))) + (-(E.g (n + 2) * E.h (n + 2)))) = 0 := by
    linear_combination (E.c (n + 4)) * h0 + (-(E.c (n + 0))) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L72 (n : ℤ) : E.a (n + 0) * E.h (n + 7) = (E.c (n + 9)) + (E.c (n + 5) * E.i (n + 6)) := by
  have h0 := L60 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := L73 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L77 E (n + 5)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.d (n + 5) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 5)) * ((-(E.c (n + 9))) + (E.a (n + 0) * E.h (n + 7)) + (-(E.c (n + 5) * E.i (n + 6)))) = 0 := by
    linear_combination (E.h (n + 7)) * h0 + (E.c (n + 5)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L71 (n : ℤ) : E.a (n + 0) * E.i (n + 7) = (E.a (n + 14)) + (E.c (n + 5)) := by
  have h0 := L72 E (n + 0)
  simp only [add_assoc, Int.reduceAdd] at h0
  have h1 := E.hi (n + 6)
  simp only [add_assoc, Int.reduceAdd] at h1
  have h2 := L24 E (n + 5)
  simp only [add_assoc, Int.reduceAdd] at h2
  have hY : E.h (n + 7) ≠ 0 := by
    exact E.nh _
  have key : (E.h (n + 7)) * ((-(E.a (n + 14))) + (-(E.c (n + 5))) + (E.a (n + 0) * E.i (n + 7))) = 0 := by
    linear_combination (E.i (n + 7)) * h0 + (E.c (n + 5)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

end E8


/-!
# Pallister's period-2 conjecture for the affine E8 frieze

Pallister, "Linear relations and integrability for cluster algebras from affine
quivers" (Glasgow Math. J. 2021, arXiv 1909.10306), Conjecture (period2conjecture):
for the bipartite-belt frieze of the affine E8 quiver, the quantity
`(a (n+30) + a n) / a (n+15)` has period 2.

`E8 K` (in `E8Loc`) is any family of nine sequences on ℤ with values in a field,
satisfying the paper's recurrences and never vanishing.
-/

namespace E8
variable {K : Type*} [Field K] (E : E8 K)

/-- The period-5 quantity `J n = a n * a (n+7) - i (n+3)` (Pallister's `J_{n+3}`). -/
def J (n : ℤ) : K := E.a (n + 0) * E.a (n + 7) - E.i (n + 3)
/-- The period-3 quantity `Kq n = a n * a (n+11) - b (n+5)` (new closed form of Pallister's `K_n`). -/
def Kq (n : ℤ) : K := E.a (n + 0) * E.a (n + 11) - E.b (n + 5)

/-- Step-6 linear relation: `a (n+12) + a n = J n * a (n+6)`. -/
theorem lin6 (n : ℤ) : E.a (n + 12) + E.a (n + 0) = E.J n * E.a (n + 6) := by
  have h1 := L1 E n
  have h2 := E.ha (n + 6)
  simp only [add_assoc, Int.reduceAdd] at h2
  unfold J
  linear_combination (-1 : K) * h1 + (-E.a (n + 0)) * h2

/-- `J` has period 5. -/
theorem J_period (n : ℤ) : E.J (n + 5) = E.J n := by
  have T1 := E.lin6 n
  have h2 := E.ha (n + 5)
  have h3 := L2 E (n + 5)
  have h4 := L59 E n
  simp only [add_assoc, Int.reduceAdd] at h2 h3
  unfold J at T1 ⊢
  simp only [add_assoc, Int.reduceAdd]
  linear_combination (E.a (n + 5)) * T1 + (E.a (n + 0) * E.a (n + 7) - E.i (n + 3)) * h2
    + (E.a (n + 0)) * h3 + h4

/-- Pallister's "tricky lemma": `a n a (n+13) - i (n+6) = J n J (n+1) - 1`. -/
theorem tricky (n : ℤ) : E.a (n + 0) * E.a (n + 13) - E.i (n + 6) = E.J n * E.J (n + 1) - 1 := by
  have H1 := E.lin6 (n + 1)
  have H3 := L3 E n
  have H4 := E.hi (n + 3)
  have H5 := L63 E (n + 1)
  simp only [add_assoc, Int.reduceAdd] at H1 H4 H5
  unfold J at H1 ⊢
  simp only [add_assoc, Int.reduceAdd] at H1 ⊢
  linear_combination (E.a (n + 0)) * H1 + (E.a (n + 1)) * H3 - H4 + H5

/-- `Kq` has period 3. -/
theorem Kq_period (n : ℤ) : E.Kq (n + 3) = E.Kq n := by
  have H1 := L71 E n
  have H2 := L23 E (n + 3)
  have H3 := L65 E n
  have H4 := L14 E (n + 3)
  simp only [add_assoc, Int.reduceAdd] at H2 H4
  unfold Kq
  simp only [add_assoc, Int.reduceAdd]
  linear_combination (-E.a (n + 3)) * H1 + (E.a (n + 0)) * H2 + H3 - H4

/-- The key identity: `a n a (n+17) - a (n+2) a (n+15) = 1 + J n Kq n - J (n+2) J (n+3)`. -/
theorem key (n : ℤ) :
    E.a (n + 0) * E.a (n + 17) - E.a (n + 2) * E.a (n + 15)
      = 1 + E.J n * E.Kq n - E.J (n + 2) * E.J (n + 3) := by
  have H1 := E.lin6 (n + 5)
  have H2 := E.J_period n
  have H3 := E.lin6 n
  have H4 := E.tricky (n + 2)
  have H5 := E.ha (n + 5)
  unfold J at H1 H2 H3 H4
  unfold J Kq
  simp only [add_assoc, Int.reduceAdd] at H1 H2 H3 H4 H5 ⊢
  linear_combination (E.a (n + 0)) * H1 + (E.a (n + 0) * E.a (n + 11) + 1) * H2
    - (E.a (n + 5)) * H3 - H4 + (-(E.a (n + 0) * E.a (n + 7)) + E.i (n + 3)) * H5

theorem J_period15 (n : ℤ) : E.J (n + 15) = E.J n := by
  have h1 := E.J_period (n + 10)
  have h2 := E.J_period (n + 5)
  have h3 := E.J_period n
  simp only [add_assoc, Int.reduceAdd] at h1 h2 h3
  rw [h1, h2, h3]

theorem Kq_period15 (n : ℤ) : E.Kq (n + 15) = E.Kq n := by
  have h1 := E.Kq_period (n + 12)
  have h2 := E.Kq_period (n + 9)
  have h3 := E.Kq_period (n + 6)
  have h4 := E.Kq_period (n + 3)
  have h5 := E.Kq_period n
  simp only [add_assoc, Int.reduceAdd] at h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

/-- The cross product `W n = a n a (n+17) - a (n+2) a (n+15)` has period 15. -/
theorem W_period (n : ℤ) :
    E.a (n + 15) * E.a (n + 32) - E.a (n + 17) * E.a (n + 30)
      = E.a (n + 0) * E.a (n + 17) - E.a (n + 2) * E.a (n + 15) := by
  have k1 := E.key (n + 15)
  have k0 := E.key n
  have j0 := E.J_period15 n
  have j2 := E.J_period15 (n + 2)
  have j3 := E.J_period15 (n + 3)
  have q0 := E.Kq_period15 n
  simp only [add_assoc, Int.reduceAdd] at k1 j2 j3
  rw [k0, show (15 : ℤ) = 15 + 0 by rfl] at *
  simp only [add_zero] at *
  rw [k1, j0, j2, j3, q0]

/-- **Pallister's conjecture** (period-2 conjecture for affine E8). -/
theorem pallister_period2 (n : ℤ) :
    (E.a (n + 32) + E.a (n + 2)) / E.a (n + 17) = (E.a (n + 30) + E.a (n + 0)) / E.a (n + 15) := by
  rw [div_eq_div_iff (E.na _) (E.na _)]
  have w := E.W_period n
  linear_combination w

end E8



/-!
# Orbits through generic initial data

A "positive cone" in a field (contains 1, closed under `+`, `*`, `/`, avoids 0) is all that
is needed to run the affine E8 recurrence forwards and backwards for ever without hitting 0.
Instances: positive reals, and subtraction-free rational functions. The second gives the
literal cluster-algebra statement: the frieze variables, as rational functions of the nine
initial cluster variables, satisfy Pallister's period-2 conjecture.
-/

namespace E8Gen

structure Cone (K : Type*) [Field K] where
  P : K → Prop
  one : P 1
  add : ∀ {x y}, P x → P y → P (x + y)
  mul : ∀ {x y}, P x → P y → P (x * y)
  div : ∀ {x y}, P x → P y → P (x / y)
  ne : ∀ {x}, P x → x ≠ 0

structure St (K : Type*) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  g : K
  h : K
  i : K

variable {K : Type*} [Field K]

def Pos (C : Cone K) (s : St K) : Prop :=
  C.P s.a ∧ C.P s.b ∧ C.P s.c ∧ C.P s.d ∧ C.P s.e ∧ C.P s.f ∧ C.P s.g ∧ C.P s.h ∧ C.P s.i

def fwd (s : St K) : St K :=
  ⟨(1 + s.b) / s.a,
   (1 + (1 + s.b) / s.a * ((1 + s.b * s.d) / s.c)) / s.b,
   (1 + s.b * s.d) / s.c,
   (1 + (1 + s.b * s.d) / s.c * ((1 + s.d * s.f) / s.e)) / s.d,
   (1 + s.d * s.f) / s.e,
   (1 + (1 + s.d * s.f) / s.e * ((1 + s.f) / s.g) * ((1 + s.f * s.i) / s.h)) / s.f,
   (1 + s.f) / s.g,
   (1 + s.f * s.i) / s.h,
   (1 + (1 + s.f * s.i) / s.h) / s.i⟩

def bwd (s : St K) : St K :=
  ⟨(1 + (1 + s.a * s.c) / s.b) / s.a,
   (1 + s.a * s.c) / s.b,
   (1 + (1 + s.a * s.c) / s.b * ((1 + s.c * s.e) / s.d)) / s.c,
   (1 + s.c * s.e) / s.d,
   (1 + (1 + s.c * s.e) / s.d * ((1 + s.e * s.g * s.h) / s.f)) / s.e,
   (1 + s.e * s.g * s.h) / s.f,
   (1 + (1 + s.e * s.g * s.h) / s.f) / s.g,
   (1 + (1 + s.e * s.g * s.h) / s.f * ((1 + s.h) / s.i)) / s.h,
   (1 + s.h) / s.i⟩

variable (C : Cone K)

theorem fwd_pos {s : St K} (hs : Pos C s) : Pos C (fwd s) := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh, hi⟩ := hs
  have A := C.div (C.add C.one hb) ha
  have Cc := C.div (C.add C.one (C.mul hb hd)) hc
  have Ee := C.div (C.add C.one (C.mul hd hf)) he
  have G := C.div (C.add C.one hf) hg
  have H := C.div (C.add C.one (C.mul hf hi)) hh
  exact ⟨A, C.div (C.add C.one (C.mul A Cc)) hb, Cc, C.div (C.add C.one (C.mul Cc Ee)) hd, Ee,
    C.div (C.add C.one (C.mul (C.mul Ee G) H)) hf, G, H, C.div (C.add C.one H) hi⟩

theorem bwd_pos {s : St K} (hs : Pos C s) : Pos C (bwd s) := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh, hi⟩ := hs
  have B := C.div (C.add C.one (C.mul ha hc)) hb
  have D := C.div (C.add C.one (C.mul hc he)) hd
  have F := C.div (C.add C.one (C.mul (C.mul he hg) hh)) hf
  have I := C.div (C.add C.one hh) hi
  exact ⟨C.div (C.add C.one B) ha, B, C.div (C.add C.one (C.mul B D)) hc, D,
    C.div (C.add C.one (C.mul D F)) he, F, C.div (C.add C.one F) hg,
    C.div (C.add C.one (C.mul F I)) hh, I⟩

theorem fwd_eq {s t : St K}
    (ra : t.a * s.a = 1 + t.b) (rb : t.b * s.b = 1 + s.a * s.c) (rc : t.c * s.c = 1 + t.b * t.d)
    (rd : t.d * s.d = 1 + s.c * s.e) (re : t.e * s.e = 1 + t.d * t.f)
    (rf : t.f * s.f = 1 + s.e * s.g * s.h) (rg : t.g * s.g = 1 + t.f)
    (rh : t.h * s.h = 1 + t.f * t.i) (ri : t.i * s.i = 1 + s.h)
    (na : t.a ≠ 0) (nb : t.b ≠ 0) (nc : t.c ≠ 0) (nd : t.d ≠ 0) (ne : t.e ≠ 0) (nf : t.f ≠ 0)
    (ng : t.g ≠ 0) (nh : t.h ≠ 0) (ni : t.i ≠ 0) : fwd t = s := by
  have hA : (1 + t.b) / t.a = s.a := by rw [div_eq_iff na]; linear_combination -ra
  have hC : (1 + t.b * t.d) / t.c = s.c := by rw [div_eq_iff nc]; linear_combination -rc
  have hE : (1 + t.d * t.f) / t.e = s.e := by rw [div_eq_iff ne]; linear_combination -re
  have hG : (1 + t.f) / t.g = s.g := by rw [div_eq_iff ng]; linear_combination -rg
  have hH : (1 + t.f * t.i) / t.h = s.h := by rw [div_eq_iff nh]; linear_combination -rh
  cases s with
  | mk a b c d e f g h i =>
    simp only [fwd, St.mk.injEq] at *
    rw [hA, hC, hE, hG, hH]
    refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, rfl, rfl, ?_⟩
    · rw [div_eq_iff nb]; linear_combination -rb
    · rw [div_eq_iff nd]; linear_combination -rd
    · rw [div_eq_iff nf]; linear_combination -rf
    · rw [div_eq_iff ni]; linear_combination -ri

theorem fwd_bwd {s : St K} (hs : Pos C s) : fwd (bwd s) = s := by
  have hb' := bwd_pos C hs
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh, hi⟩ := hs
  obtain ⟨ha', hb', hc', hd', he', hf', hg', hh', hi'⟩ := hb'
  apply fwd_eq
  all_goals first
    | exact C.ne ‹_›
    | (simp only [bwd]; exact div_mul_cancel₀ _ (C.ne ‹_›))

noncomputable def orb (x : St K) (n : ℤ) : St K :=
  if 0 ≤ n then fwd^[n.toNat] x else bwd^[(-n).toNat] x

theorem iter_pos {F : St K → St K} (hF : ∀ s, Pos C s → Pos C (F s)) {x : St K}
    (hx : Pos C x) : ∀ k : ℕ, Pos C (F^[k] x)
  | 0 => hx
  | k + 1 => by rw [Function.iterate_succ_apply']; exact hF _ (iter_pos hF hx k)

theorem orb_pos {x : St K} (hx : Pos C x) (n : ℤ) : Pos C (orb x n) := by
  unfold orb; split_ifs
  · exact iter_pos C (fun s => fwd_pos C) hx _
  · exact iter_pos C (fun s => bwd_pos C) hx _

theorem orb_succ {x : St K} (hx : Pos C x) (n : ℤ) : orb x (n + 1) = fwd (orb x n) := by
  unfold orb
  by_cases h0 : 0 ≤ n
  · rw [if_pos (by omega), if_pos h0, show (n + 1).toNat = n.toNat + 1 by omega,
      Function.iterate_succ_apply']
  · rw [if_neg h0]
    by_cases h1 : 0 ≤ n + 1
    · have : n = -1 := by omega
      subst this
      simp only [Int.reduceNeg, Int.reduceAdd, le_refl, if_true, Int.toNat_zero,
        Function.iterate_zero, id_eq, neg_neg, Int.toNat_one, Function.iterate_one]
      exact (fwd_bwd C hx).symm
    · rw [if_neg h1]
      have hk : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
      rw [hk, Function.iterate_succ_apply', fwd_bwd C (iter_pos C (fun s => bwd_pos C) hx _)]

theorem orb_zero (x : St K) : orb x 0 = x := by simp [orb]

/-- The `E8 K` orbit through initial values in a cone. -/
noncomputable def toE8 (x : St K) (hx : Pos C x) : E8 K where
  a n := (orb x n).a
  b n := (orb x n).b
  c n := (orb x n).c
  d n := (orb x n).d
  e n := (orb x n).e
  f n := (orb x n).f
  g n := (orb x n).g
  h n := (orb x n).h
  i n := (orb x n).i
  ha n := by rw [orb_succ C hx]; simp only [fwd]; field_simp [C.ne (orb_pos C hx n).1]
  hb n := by
    rw [orb_succ C hx]; simp only [fwd]; have := orb_pos C hx n
    field_simp [C.ne this.1, C.ne this.2.1, C.ne this.2.2.1]
  hc n := by rw [orb_succ C hx]; simp only [fwd]; field_simp [C.ne (orb_pos C hx n).2.2.1]
  hd n := by
    rw [orb_succ C hx]; simp only [fwd]; have := orb_pos C hx n
    field_simp [C.ne this.2.2.1, C.ne this.2.2.2.1, C.ne this.2.2.2.2.1]
  he n := by rw [orb_succ C hx]; simp only [fwd]; field_simp [C.ne (orb_pos C hx n).2.2.2.2.1]
  hf n := by
    rw [orb_succ C hx]; simp only [fwd]; have := orb_pos C hx n
    field_simp [C.ne this.2.2.2.2.1, C.ne this.2.2.2.2.2.1, C.ne this.2.2.2.2.2.2.1,
      C.ne this.2.2.2.2.2.2.2.1]
  hg n := by
    rw [orb_succ C hx]; simp only [fwd]; field_simp [C.ne (orb_pos C hx n).2.2.2.2.2.2.1]
  hh n := by
    rw [orb_succ C hx]; simp only [fwd]; field_simp [C.ne (orb_pos C hx n).2.2.2.2.2.2.2.1]
  hi n := by
    rw [orb_succ C hx]; simp only [fwd]; have := orb_pos C hx n
    field_simp [C.ne this.2.2.2.2.2.2.2.1, C.ne this.2.2.2.2.2.2.2.2]
  na n := C.ne (orb_pos C hx n).1
  nb n := C.ne (orb_pos C hx n).2.1
  nc n := C.ne (orb_pos C hx n).2.2.1
  nd n := C.ne (orb_pos C hx n).2.2.2.1
  ne n := C.ne (orb_pos C hx n).2.2.2.2.1
  nf n := C.ne (orb_pos C hx n).2.2.2.2.2.1
  ng n := C.ne (orb_pos C hx n).2.2.2.2.2.2.1
  nh n := C.ne (orb_pos C hx n).2.2.2.2.2.2.2.1
  ni n := C.ne (orb_pos C hx n).2.2.2.2.2.2.2.2

/-! ## Subtraction-free rational functions -/

open MvPolynomial

abbrev R9 := MvPolynomial (Fin 9) ℚ
abbrev F9 := FractionRing R9

def NN (p : R9) : Prop := ∀ m, 0 ≤ p.coeff m

theorem NN_one : NN 1 := by
  intro m; rw [coeff_one]; split_ifs <;> norm_num

theorem NN_X (j : Fin 9) : NN (X j) := by
  intro m; rw [coeff_X']; split_ifs <;> norm_num

theorem NN_add {p q : R9} (hp : NN p) (hq : NN q) : NN (p + q) := by
  intro m; simpa using add_nonneg (hp m) (hq m)

theorem NN_mul {p q : R9} (hp : NN p) (hq : NN q) : NN (p * q) := by
  intro m; rw [coeff_mul]; exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp _) (hq _))

theorem NN_add_ne {p q : R9} (hp : NN p) (hq : NN q) (h : p ≠ 0) : p + q ≠ 0 := by
  intro hpq; apply h; apply MvPolynomial.ext; intro m
  have := congrArg (fun r : R9 => r.coeff m) hpq
  simp at this ⊢
  linarith [hp m, hq m]

def SF (x : F9) : Prop :=
  ∃ p q : R9, NN p ∧ NN q ∧ p ≠ 0 ∧ q ≠ 0 ∧ x = algebraMap R9 F9 p / algebraMap R9 F9 q

theorem am_ne {p : R9} (h : p ≠ 0) : algebraMap R9 F9 p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R9 F9)).mpr h

noncomputable def SFcone : Cone F9 where
  P := SF
  one := ⟨1, 1, NN_one, NN_one, one_ne_zero, one_ne_zero, by simp⟩
  add := by
    rintro x y ⟨p, q, hp, hq, hp0, hq0, rfl⟩ ⟨r, s, hr, hs, hr0, hs0, rfl⟩
    refine ⟨p * s + r * q, q * s, NN_add (NN_mul hp hs) (NN_mul hr hq), NN_mul hq hs,
      NN_add_ne (NN_mul hp hs) (NN_mul hr hq) (mul_ne_zero hp0 hs0), mul_ne_zero hq0 hs0, ?_⟩
    have := am_ne hq0; have := am_ne hs0
    simp only [map_add, map_mul]; field_simp
  mul := by
    rintro x y ⟨p, q, hp, hq, hp0, hq0, rfl⟩ ⟨r, s, hr, hs, hr0, hs0, rfl⟩
    refine ⟨p * r, q * s, NN_mul hp hr, NN_mul hq hs, mul_ne_zero hp0 hr0,
      mul_ne_zero hq0 hs0, ?_⟩
    simp only [map_mul]; field_simp
  div := by
    rintro x y ⟨p, q, hp, hq, hp0, hq0, rfl⟩ ⟨r, s, hr, hs, hr0, hs0, rfl⟩
    refine ⟨p * s, q * r, NN_mul hp hs, NN_mul hq hr, mul_ne_zero hp0 hs0,
      mul_ne_zero hq0 hr0, ?_⟩
    have := am_ne hq0; have := am_ne hs0; have := am_ne hr0
    simp only [map_mul]; field_simp
  ne := by
    rintro x ⟨p, q, hp, hq, hp0, hq0, rfl⟩
    exact div_ne_zero (am_ne hp0) (am_ne hq0)

theorem SF_X (j : Fin 9) : SF (algebraMap R9 F9 (X j)) :=
  ⟨X j, 1, NN_X j, NN_one, X_ne_zero j, one_ne_zero, by simp⟩

/-- The initial cluster: the nine variables of `ℚ(x₀,…,x₈)`. -/
noncomputable def x0 : St F9 :=
  ⟨algebraMap R9 F9 (X 0), algebraMap R9 F9 (X 1), algebraMap R9 F9 (X 2),
   algebraMap R9 F9 (X 3), algebraMap R9 F9 (X 4), algebraMap R9 F9 (X 5),
   algebraMap R9 F9 (X 6), algebraMap R9 F9 (X 7), algebraMap R9 F9 (X 8)⟩

theorem x0_pos : Pos SFcone x0 :=
  ⟨SF_X 0, SF_X 1, SF_X 2, SF_X 3, SF_X 4, SF_X 5, SF_X 6, SF_X 7, SF_X 8⟩

/-- The cluster frieze of the affine E8 quiver, with frieze variables as rational functions of
the initial cluster. -/
noncomputable def cluster : E8 F9 := toE8 SFcone x0 x0_pos

theorem cluster_init : (cluster.a 0, cluster.b 0, cluster.c 0, cluster.d 0, cluster.e 0,
    cluster.f 0, cluster.g 0, cluster.h 0, cluster.i 0) = (x0.a, x0.b, x0.c, x0.d, x0.e,
    x0.f, x0.g, x0.h, x0.i) := by
  simp [cluster, toE8, orb_zero]

/-- **Pallister's period-2 conjecture**, as an identity of rational functions in the initial
cluster variables. -/
theorem pallister_cluster (n : ℤ) :
    (cluster.a (n + 32) + cluster.a (n + 2)) / cluster.a (n + 17)
      = (cluster.a (n + 30) + cluster.a (n + 0)) / cluster.a (n + 15) :=
  cluster.pallister_period2 n

/-- The same for every real frieze with positive initial values. -/
def posCone : Cone ℝ where
  P x := 0 < x
  one := one_pos
  add := fun hx hy => add_pos hx hy
  mul := fun hx hy => mul_pos hx hy
  div := fun hx hy => div_pos hx hy
  ne := fun hx => hx.ne'

theorem pallister_real (x : St ℝ) (hx : Pos posCone x) (n : ℤ) :
    ((toE8 posCone x hx).a (n + 32) + (toE8 posCone x hx).a (n + 2)) / (toE8 posCone x hx).a (n + 17)
      = ((toE8 posCone x hx).a (n + 30) + (toE8 posCone x hx).a (n + 0)) / (toE8 posCone x hx).a (n + 15) :=
  (toE8 posCone x hx).pallister_period2 n

end E8Gen


#print axioms E8.pallister_period2
#print axioms E8Gen.pallister_cluster
#print axioms E8Gen.pallister_real
