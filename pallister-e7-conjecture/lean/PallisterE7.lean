import Mathlib

/-! Pallister's affine E7 frieze: local identities generated from row propagation
and from computer-found certificates (each checked here by `linear_combination`). -/

structure E7 (K : Type*) [Field K] where
  a : ℤ → K
  b : ℤ → K
  c : ℤ → K
  d : ℤ → K
  e : ℤ → K
  f : ℤ → K
  g : ℤ → K
  h : ℤ → K
  ha : ∀ n, a (n + 1) * a n = 1 + b n
  hb : ∀ n, b (n + 1) * b n = 1 + a (n + 1) * c (n + 1)
  hc : ∀ n, c (n + 1) * c n = 1 + b n * d n
  hd : ∀ n, d (n + 1) * d n = 1 + c (n + 1) * e (n + 1) * f (n + 1)
  he : ∀ n, e (n + 1) * e n = 1 + d n
  hf : ∀ n, f (n + 1) * f n = 1 + d n * g n
  hg : ∀ n, g (n + 1) * g n = 1 + f (n + 1) * h (n + 1)
  hh : ∀ n, h (n + 1) * h n = 1 + g n
  na : ∀ n, a n ≠ 0
  nb : ∀ n, b n ≠ 0
  nc : ∀ n, c n ≠ 0
  nd : ∀ n, d n ≠ 0
  ne : ∀ n, e n ≠ 0
  nf : ∀ n, f n ≠ 0
  ng : ∀ n, g n ≠ 0
  nh : ∀ n, h n ≠ 0

namespace E7
variable {K : Type*} [Field K] (E : E7 K)

theorem L1 (n : ℤ) : E.a (n + 2) * E.b (n + 0) = (E.a (n + 0)) + (E.c (n + 1)) := by
  have h0 := E.ha (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.ha (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hb (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.a (n + 1) ≠ 0 := by
    exact E.na _
  have key : (E.a (n + 1)) * ((-(E.a (n + 0))) + (-(E.c (n + 1))) + (E.a (n + 2) * E.b (n + 0))) = 0 := by
    linear_combination (E.b (n + 0)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L5 (n : ℤ) : E.a (n + 3) * E.c (n + 1) = (E.b (n + 0)) + (E.d (n + 1)) := by
  have h0 := L1 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hb (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hc (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.b (n + 1) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 1)) * ((-(E.b (n + 0))) + (-(E.d (n + 1))) + (E.a (n + 3) * E.c (n + 1))) = 0 := by
    linear_combination (E.c (n + 1)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L4 (n : ℤ) : E.a (n + 3) * E.d (n + 0) = (E.c (n + 0)) + (E.e (n + 1) * E.f (n + 1)) := by
  have h0 := L5 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hc (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hd (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.c (n + 1) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 1)) * ((-(E.c (n + 0))) + (E.a (n + 3) * E.d (n + 0)) + (-(E.e (n + 1) * E.f (n + 1)))) = 0 := by
    linear_combination (E.d (n + 0)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L7 (n : ℤ) : E.d (n + 1) * E.e (n + 0) = (E.e (n + 2)) + (E.c (n + 1) * E.f (n + 1)) := by
  have h0 := E.he (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hd (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.he (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.e (n + 1) * E.f (n + 1) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]; refine ⟨E.ne _, E.nf _⟩
  have key : (E.e (n + 1) * E.f (n + 1)) * ((-(E.e (n + 2))) + (E.d (n + 1) * E.e (n + 0)) + (-(E.c (n + 1) * E.f (n + 1)))) = 0 := by
    linear_combination (E.d (n + 1) * E.f (n + 1)) * h0 + (E.f (n + 1)) * h1 - (E.f (n + 1)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L6 (n : ℤ) : E.e (n + 0) * E.f (n + 2) = (E.a (n + 4)) + (E.c (n + 1) * E.g (n + 1)) := by
  have h0 := L7 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hf (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L4 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.d (n + 1) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 1)) * ((-(E.a (n + 4))) + (E.e (n + 0) * E.f (n + 2)) + (-(E.c (n + 1) * E.g (n + 1)))) = 0 := by
    linear_combination (E.f (n + 2)) * h0 + (E.c (n + 1)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L3 (n : ℤ) : E.a (n + 4) * E.f (n + 1) = (E.e (n + 0)) + (E.e (n + 2) * E.g (n + 1)) := by
  have h0 := E.hf (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L4 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L6 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.e (n + 2) * E.f (n + 2) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]; refine ⟨E.ne _, E.nf _⟩
  have key : (E.e (n + 2) * E.f (n + 2)) * ((-(E.e (n + 0))) + (E.a (n + 4) * E.f (n + 1)) + (-(E.e (n + 2) * E.g (n + 1)))) = 0 := by
    linear_combination (E.a (n + 4) * E.e (n + 2)) * h0 + (E.e (n + 2) * E.g (n + 1)) * h1 - (E.e (n + 2)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L11 (n : ℤ) : E.a (n + 0) * E.b (n + 1) = (E.a (n + 2)) + (E.c (n + 1)) := by
  have h0 := E.ha (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.ha (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hb (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.a (n + 1) ≠ 0 := by
    exact E.na _
  have key : (E.a (n + 1)) * ((-(E.a (n + 2))) + (-(E.c (n + 1))) + (E.a (n + 0) * E.b (n + 1))) = 0 := by
    linear_combination (E.b (n + 1)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L10 (n : ℤ) : E.a (n + 0) * E.c (n + 2) = (E.b (n + 2)) + (E.d (n + 1)) := by
  have h0 := L11 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hb (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hc (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.b (n + 1) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 1)) * ((-(E.b (n + 2))) + (-(E.d (n + 1))) + (E.a (n + 0) * E.c (n + 2))) = 0 := by
    linear_combination (E.c (n + 2)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L9 (n : ℤ) : E.a (n + 0) * E.d (n + 2) = (E.c (n + 3)) + (E.e (n + 2) * E.f (n + 2)) := by
  have h0 := L10 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hc (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hd (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.c (n + 2) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 2)) * ((-(E.c (n + 3))) + (E.a (n + 0) * E.d (n + 2)) + (-(E.e (n + 2) * E.f (n + 2)))) = 0 := by
    linear_combination (E.d (n + 2)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L13 (n : ℤ) : E.d (n + 0) * E.e (n + 2) = (E.e (n + 0)) + (E.c (n + 1) * E.f (n + 1)) := by
  have h0 := E.he (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hd (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.he (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.e (n + 1) * E.f (n + 1) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]; refine ⟨E.ne _, E.nf _⟩
  have key : (E.e (n + 1) * E.f (n + 1)) * ((-(E.e (n + 0))) + (E.d (n + 0) * E.e (n + 2)) + (-(E.c (n + 1) * E.f (n + 1)))) = 0 := by
    linear_combination (E.d (n + 0) * E.f (n + 1)) * h0 + (E.f (n + 1)) * h1 - (E.f (n + 1)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L12 (n : ℤ) : E.e (n + 4) * E.f (n + 2) = (E.a (n + 0)) + (E.c (n + 3) * E.g (n + 2)) := by
  have h0 := L13 E (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hf (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L9 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.d (n + 2) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 2)) * ((-(E.a (n + 0))) + (E.e (n + 4) * E.f (n + 2)) + (-(E.c (n + 3) * E.g (n + 2)))) = 0 := by
    linear_combination (E.f (n + 2)) * h0 + (E.c (n + 3)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L8 (n : ℤ) : E.a (n + 0) * E.f (n + 3) = (E.e (n + 4)) + (E.e (n + 2) * E.g (n + 2)) := by
  have h0 := E.hf (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L9 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L12 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.e (n + 2) * E.f (n + 2) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]; refine ⟨E.ne _, E.nf _⟩
  have key : (E.e (n + 2) * E.f (n + 2)) * ((-(E.e (n + 4))) + (E.a (n + 0) * E.f (n + 3)) + (-(E.e (n + 2) * E.g (n + 2)))) = 0 := by
    linear_combination (E.a (n + 0) * E.e (n + 2)) * h0 + (E.e (n + 2) * E.g (n + 2)) * h1 - (E.e (n + 2)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L2 (n : ℤ) : E.a (n + 6) * E.g (n + 2) = (E.a (n + 0)) + (E.e (n + 4) * E.h (n + 3)) := by
  have h0 := L3 E (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hg (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L8 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.f (n + 3) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 3)) * ((-(E.a (n + 0))) + (E.a (n + 6) * E.g (n + 2)) + (-(E.e (n + 4) * E.h (n + 3)))) = 0 := by
    linear_combination (E.g (n + 2)) * h0 + (E.e (n + 4)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L16 (n : ℤ) : E.g (n + 1) * E.h (n + 0) = (E.f (n + 1)) + (E.h (n + 2)) := by
  have h0 := E.hh (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hh (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hg (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.h (n + 1) ≠ 0 := by
    exact E.nh _
  have key : (E.h (n + 1)) * ((-(E.f (n + 1))) + (-(E.h (n + 2))) + (E.g (n + 1) * E.h (n + 0))) = 0 := by
    linear_combination (E.g (n + 1)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L15 (n : ℤ) : E.e (n + 3) * E.h (n + 0) = (E.a (n + 5)) + (E.c (n + 2)) := by
  have h0 := L16 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L12 E (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L2 E (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.g (n + 1) ≠ 0 := by
    exact E.ng _
  have key : (E.g (n + 1)) * ((-(E.a (n + 5))) + (-(E.c (n + 2))) + (E.e (n + 3) * E.h (n + 0))) = 0 := by
    linear_combination (E.e (n + 3)) * h0 + (1) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L14 (n : ℤ) : E.a (n + 5) * E.e (n + 2) = (E.f (n + 3)) + (E.h (n + 0)) := by
  have h0 := E.he (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L4 E (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L15 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.e (n + 3) * E.f (n + 3) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]; refine ⟨E.ne _, E.nf _⟩
  have key : (E.e (n + 3) * E.f (n + 3)) * ((-(E.f (n + 3))) + (-(E.h (n + 0))) + (E.a (n + 5) * E.e (n + 2))) = 0 := by
    linear_combination (E.a (n + 5) * E.f (n + 3)) * h0 + (E.f (n + 3)) * h1 - (E.f (n + 3)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L18 (n : ℤ) : E.f (n + 2) * E.h (n + 0) = (E.d (n + 1)) + (E.g (n + 2)) := by
  have h0 := L16 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hf (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hg (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.g (n + 1) ≠ 0 := by
    exact E.ng _
  have key : (E.g (n + 1)) * ((-(E.d (n + 1))) + (-(E.g (n + 2))) + (E.f (n + 2) * E.h (n + 0))) = 0 := by
    linear_combination (E.f (n + 2)) * h0 + (1) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L22 (n : ℤ) : E.b (n + 0) * E.c (n + 2) = (E.a (n + 3)) + (E.a (n + 1) * E.d (n + 1)) := by
  have h0 := E.hb (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L1 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hc (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.b (n + 1) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 1)) * ((-(E.a (n + 3))) + (E.b (n + 0) * E.c (n + 2)) + (-(E.a (n + 1) * E.d (n + 1)))) = 0 := by
    linear_combination (E.c (n + 2)) * h0 + (-1) * h1 - (-(E.a (n + 1))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L23 (n : ℤ) : E.b (n + 2) * E.c (n + 1) = (E.a (n + 0)) + (E.a (n + 2) * E.d (n + 1)) := by
  have h0 := E.hb (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L11 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hc (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.b (n + 1) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 1)) * ((-(E.a (n + 0))) + (E.b (n + 2) * E.c (n + 1)) + (-(E.a (n + 2) * E.d (n + 1)))) = 0 := by
    linear_combination (E.c (n + 1)) * h0 + (-1) * h1 - (-(E.a (n + 2))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L21 (n : ℤ) : E.b (n + 0) * E.d (n + 2) = (E.b (n + 3)) + (E.a (n + 1) * E.e (n + 2) * E.f (n + 2)) := by
  have h0 := L22 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L23 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hd (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.c (n + 2) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 2)) * ((-(E.b (n + 3))) + (E.b (n + 0) * E.d (n + 2)) + (-(E.a (n + 1) * E.e (n + 2) * E.f (n + 2)))) = 0 := by
    linear_combination (E.d (n + 2)) * h0 + (-1) * h1 - (-(E.a (n + 1))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L20 (n : ℤ) : E.b (n + 0) * E.c (n + 3) = (E.a (n + 0) * E.b (n + 3)) + (E.e (n + 2) * E.f (n + 2)) := by
  have h0 := L21 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L10 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L9 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.d (n + 2) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 2)) * ((E.b (n + 0) * E.c (n + 3)) + (-(E.a (n + 0) * E.b (n + 3))) + (-(E.e (n + 2) * E.f (n + 2)))) = 0 := by
    linear_combination (E.c (n + 3)) * h0 + (E.e (n + 2) * E.f (n + 2)) * h1 - (E.b (n + 3)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L24 (n : ℤ) : E.b (n + 0) * E.b (n + 2) = (E.d (n + 1)) + (E.a (n + 0) * E.a (n + 3)) := by
  have h0 := L23 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L5 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L1 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.c (n + 1) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 1)) * ((-(E.d (n + 1))) + (E.b (n + 0) * E.b (n + 2)) + (-(E.a (n + 0) * E.a (n + 3)))) = 0 := by
    linear_combination (E.b (n + 0)) * h0 + (-(E.a (n + 0))) * h1 - (-(E.d (n + 1))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L25 (n : ℤ) : E.b (n + 3) * E.d (n + 1) = (E.b (n + 0)) + (E.a (n + 3) * E.e (n + 2) * E.f (n + 2)) := by
  have h0 := L23 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L22 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hd (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.c (n + 2) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 2)) * ((-(E.b (n + 0))) + (E.b (n + 3) * E.d (n + 1)) + (-(E.a (n + 3) * E.e (n + 2) * E.f (n + 2)))) = 0 := by
    linear_combination (E.d (n + 1)) * h0 + (-1) * h1 - (-(E.a (n + 3))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L19 (n : ℤ) : E.c (n + 3) * E.d (n + 1) = (E.a (n + 0)) + (E.b (n + 2) * E.e (n + 2) * E.f (n + 2)) := by
  have h0 := L20 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L24 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L25 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.b (n + 0) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 0)) * ((-(E.a (n + 0))) + (E.c (n + 3) * E.d (n + 1)) + (-(E.b (n + 2) * E.e (n + 2) * E.f (n + 2)))) = 0 := by
    linear_combination (E.d (n + 1)) * h0 + (-(E.e (n + 2) * E.f (n + 2))) * h1 - (-(E.a (n + 0))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L17 (n : ℤ) : E.c (n + 3) * E.h (n + 0) = (E.e (n + 4)) + (E.b (n + 2) * E.e (n + 2)) := by
  have h0 := L18 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L19 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L12 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.f (n + 2) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 2)) * ((-(E.e (n + 4))) + (E.c (n + 3) * E.h (n + 0)) + (-(E.b (n + 2) * E.e (n + 2)))) = 0 := by
    linear_combination (E.c (n + 3)) * h0 + (1) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L26 (n : ℤ) : E.a (n + 0) * E.b (n + 4) = (E.a (n + 8)) + (E.a (n + 4) * E.g (n + 2)) := by
  have h0 := L1 E (n + 4)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L2 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L4 E (n + 5)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have h3 := L14 E (n + 3)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h3
  have h4 := L17 E (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h4
  have h5 := E.he (n + 5)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h5
  have h6 := E.hh (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h6
  linear_combination (E.g (n + 2)) * h0 + (-(E.b (n + 4))) * h1 + (1) * h2 + (-(E.e (n + 6))) * h3 + (E.h (n + 3)) * h4 + (E.a (n + 8)) * h5 + (-(E.c (n + 5))) * h6

theorem L30 (n : ℤ) : E.g (n + 0) * E.h (n + 2) = (E.f (n + 1)) + (E.h (n + 0)) := by
  have h0 := E.hh (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hh (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hg (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.h (n + 1) ≠ 0 := by
    exact E.nh _
  have key : (E.h (n + 1)) * ((-(E.f (n + 1))) + (-(E.h (n + 0))) + (E.g (n + 0) * E.h (n + 2))) = 0 := by
    linear_combination (E.g (n + 0)) * h0 + (-1) * h1 - (-1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L29 (n : ℤ) : E.f (n + 1) * E.h (n + 3) = (E.d (n + 1)) + (E.g (n + 0)) := by
  have h0 := L30 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hf (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := E.hg (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.g (n + 1) ≠ 0 := by
    exact E.ng _
  have key : (E.g (n + 1)) * ((-(E.d (n + 1))) + (-(E.g (n + 0))) + (E.f (n + 1) * E.h (n + 3))) = 0 := by
    linear_combination (E.f (n + 1)) * h0 + (1) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L32 (n : ℤ) : E.b (n + 3) * E.c (n + 1) = (E.a (n + 4) * E.b (n + 0)) + (E.e (n + 2) * E.f (n + 2)) := by
  have h0 := L25 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L5 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L4 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.d (n + 1) ≠ 0 := by
    exact E.nd _
  have key : (E.d (n + 1)) * ((E.b (n + 3) * E.c (n + 1)) + (-(E.a (n + 4) * E.b (n + 0))) + (-(E.e (n + 2) * E.f (n + 2)))) = 0 := by
    linear_combination (E.c (n + 1)) * h0 + (E.e (n + 2) * E.f (n + 2)) * h1 - (E.b (n + 0)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L31 (n : ℤ) : E.c (n + 0) * E.d (n + 1) = (E.a (n + 3)) + (E.b (n + 0) * E.e (n + 1) * E.f (n + 1)) := by
  have h0 := L32 E (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L24 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L21 E (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.b (n + 2) ≠ 0 := by
    exact E.nb _
  have key : (E.b (n + 2)) * ((-(E.a (n + 3))) + (E.c (n + 0) * E.d (n + 1)) + (-(E.b (n + 0) * E.e (n + 1) * E.f (n + 1)))) = 0 := by
    linear_combination (E.d (n + 1)) * h0 + (-(E.e (n + 1) * E.f (n + 1))) * h1 - (-(E.a (n + 3))) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L28 (n : ℤ) : E.c (n + 1) * E.h (n + 4) = (E.e (n + 0)) + (E.b (n + 1) * E.e (n + 2)) := by
  have h0 := L29 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L31 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L6 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.f (n + 2) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 2)) * ((-(E.e (n + 0))) + (E.c (n + 1) * E.h (n + 4)) + (-(E.b (n + 1) * E.e (n + 2)))) = 0 := by
    linear_combination (E.c (n + 1)) * h0 + (1) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L27 (n : ℤ) : E.b (n + 3) * E.h (n + 0) = (E.h (n + 6)) + (E.a (n + 3) * E.e (n + 2)) := by
  have h0 := L17 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hb (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L28 E (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.c (n + 3) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 3)) * ((-(E.h (n + 6))) + (E.b (n + 3) * E.h (n + 0)) + (-(E.a (n + 3) * E.e (n + 2)))) = 0 := by
    linear_combination (E.b (n + 3)) * h0 + (E.e (n + 2)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem sigmaJ (n : ℤ) : (E.e (n + 4)) + (E.a (n + 4) * E.h (n + 0)) = (E.e (n + 2)) + (E.a (n + 2) * E.h (n + 6)) := by
  have h0 := E.ha (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L11 E (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L27 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have h3 := L17 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h3
  linear_combination (E.e (n + 2)) * h0 + (-(E.h (n + 0))) * h1 + (E.a (n + 2)) * h2 + (-1) * h3

theorem L36 (n : ℤ) : E.a (n + 0) * E.g (n + 3) = (E.a (n + 6)) + (E.e (n + 2) * E.h (n + 3)) := by
  have h0 := L8 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := E.hg (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L3 E (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.f (n + 3) ≠ 0 := by
    exact E.nf _
  have key : (E.f (n + 3)) * ((-(E.a (n + 6))) + (E.a (n + 0) * E.g (n + 3)) + (-(E.e (n + 2) * E.h (n + 3)))) = 0 := by
    linear_combination (E.g (n + 3)) * h0 + (E.e (n + 2)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L35 (n : ℤ) : E.e (n + 2) * E.h (n + 5) = (E.a (n + 0)) + (E.c (n + 3)) := by
  have h0 := L30 E (n + 3)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L6 E (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L36 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.g (n + 3) ≠ 0 := by
    exact E.ng _
  have key : (E.g (n + 3)) * ((-(E.a (n + 0))) + (-(E.c (n + 3))) + (E.e (n + 2) * E.h (n + 5))) = 0 := by
    linear_combination (E.e (n + 2)) * h0 + (1) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem L34 (n : ℤ) : E.a (n + 0) * E.e (n + 3) = (E.f (n + 2)) + (E.h (n + 5)) := by
  have h0 := E.he (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L9 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L35 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.e (n + 2) * E.f (n + 2) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]; refine ⟨E.ne _, E.nf _⟩
  have key : (E.e (n + 2) * E.f (n + 2)) * ((-(E.f (n + 2))) + (-(E.h (n + 5))) + (E.a (n + 0) * E.e (n + 3))) = 0 := by
    linear_combination (E.a (n + 0) * E.f (n + 2)) * h0 + (E.f (n + 2)) * h1 - (E.f (n + 2)) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

theorem Kperiod (n : ℤ) : (E.g (n + 5)) + (E.a (n + 0) * E.a (n + 5)) = (E.g (n + 2)) + (E.a (n + 3) * E.a (n + 8)) := by
  have h0 := E.ha (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L5 E (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L1 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have h3 := L1 E (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h3
  have h4 := E.ha (n + 5)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h4
  have h5 := L1 E (n + 4)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h5
  have h6 := E.ha (n + 5)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h6
  have h7 := L5 E (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h7
  have h8 := L2 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h8
  have h9 := L11 E (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h9
  have h10 := L11 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h10
  have h11 := L4 E (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h11
  have h12 := L11 E (n + 3)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h12
  have h13 := L4 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h13
  have h14 := L4 E (n + 3)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h14
  have h15 := L9 E (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h15
  have h16 := L9 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h16
  have h17 := L7 E (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h17
  have h18 := E.hc (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h18
  have h19 := L14 E (n + 3)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h19
  have h20 := L3 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h20
  have h21 := L3 E (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h21
  have h22 := L34 E (n + 3)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h22
  have h23 := L3 E (n + 4)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h23
  have h24 := L8 E (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h24
  have h25 := L8 E (n + 1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h25
  have h26 := L27 E (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h26
  have h27 := E.he (n + 5)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h27
  have h28 := E.he (n + -1)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h28
  have h29 := L15 E (n + 3)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h29
  have h30 := E.hf (n + 5)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h30
  have h31 := E.hh (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h31
  linear_combination (-1) * h0 + (E.d (n + -1)) * h1 + (-(E.a (n + -1))) * h2 + (-(E.a (n + 1))) * h3 + (1) * h4 + (-(E.a (n + 3))) * h5 + (E.g (n + 2)) * h6 + (1) * h7 + (-(E.a (n + 5))) * h8 + (E.a (n + 2)) * h9 + (E.a (n + 4)) * h10 + (-(E.c (n + 0))) * h11 + (E.a (n + 6)) * h12 + (E.a (n + -1)) * h13 + (E.a (n + 1)) * h14 + (-(E.a (n + 4))) * h15 + (-(E.a (n + 6))) * h16 + (E.e (n + 0)) * h17 + (-1) * h18 + (E.f (n + 5)) * h19 + (-(E.e (n + 1))) * h20 + (-(E.e (n + 3))) * h21 + (-(E.h (n + 3))) * h22 + (-(E.e (n + 5))) * h23 + (E.e (n + 2)) * h24 + (E.e (n + 4)) * h25 + (E.h (n + 3)) * h26 + (-(E.g (n + 5))) * h27 + (-(E.d (n + 0))) * h28 + (E.a (n + 3)) * h29 + (1) * h30 + (-(E.b (n + 5))) * h31

theorem L38 (n : ℤ) : E.f (n + 2) * E.h (n + 6) = (E.b (n + 0)) + (E.b (n + 3) * E.g (n + 2)) := by
  have h0 := L28 E (n + 2)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h0
  have h1 := L12 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h1
  have h2 := L20 E (n + 0)
  simp only [add_assoc, Int.reduceAdd, Int.reduceNeg] at h2
  have hY : E.c (n + 3) ≠ 0 := by
    exact E.nc _
  have key : (E.c (n + 3)) * ((-(E.b (n + 0))) + (E.f (n + 2) * E.h (n + 6)) + (-(E.b (n + 3) * E.g (n + 2)))) = 0 := by
    linear_combination (E.f (n + 2)) * h0 + (E.b (n + 3)) * h1 - (1) * h2
  have k2 := (mul_eq_zero.mp key).resolve_left hY
  linear_combination k2

end E7

/-!
# Pallister's conjecture for the affine E7 frieze

Pallister, "Linear relations and integrability for cluster algebras from affine
quivers" (Glasgow Math. J. 2021, arXiv 1909.10306), affine E7 section:
`Kt n = det [[a n, h (n+3)], [a (n+4), h (n+7)]]` is claimed to have period 2 (proof
omitted there), and it is conjectured that `Kt n = (a (n+12) + a n) / h (n+6)`.

`E7 K` (in `E7Loc`) is any family of eight sequences on ℤ with values in a field,
satisfying the paper's recurrences and never vanishing.
-/

namespace E7
variable {K : Type*} [Field K] (E : E7 K)

/-- The diagram symmetry `σ = (a h)(b g)(c f)`. -/
def sigma : E7 K where
  a := E.h
  b := E.g
  c := E.f
  d := E.d
  e := E.e
  f := E.c
  g := E.b
  h := E.a
  ha := E.hh
  hb := fun n => by rw [E.hg n]; ring
  hc := fun n => by rw [E.hf n]; ring
  hd := fun n => by rw [E.hd n]; ring
  he := E.he
  hf := fun n => by rw [E.hc n]; ring
  hg := fun n => by rw [E.hb n]; ring
  hh := E.ha
  na := E.nh
  nb := E.ng
  nc := E.nf
  nd := E.nd
  ne := E.ne
  nf := E.nc
  ng := E.nb
  nh := E.na

/-- Pallister's period-3 quantity, in a new closed form: `Kq n = a n a (n+5) - g (n+2)`. -/
def Kq (n : ℤ) : K := E.a (n + 0) * E.a (n + 5) - E.g (n + 2)

/-- Pallister's period-4 quantity `J n = a n h (n+4) - e (n+2)`. -/
def J (n : ℤ) : K := E.a (n + 0) * E.h (n + 4) - E.e (n + 2)

/-- The determinant `Kt n = a n h (n+7) - h (n+3) a (n+4)`. -/
def Kt (n : ℤ) : K := E.a (n + 0) * E.h (n + 7) - E.h (n + 3) * E.a (n + 4)

/-- Step-4 linear relation `a n + a (n+8) = Kq n * a (n+4)`. -/
theorem lin (n : ℤ) : E.a (n + 0) + E.a (n + 8) = E.Kq n * E.a (n + 4) := by
  have h1 := L26 E n
  have h2 := E.ha (n + 4)
  simp only [add_assoc, Int.reduceAdd] at h2
  unfold Kq
  linear_combination (-1 : K) * h1 - E.a (n + 0) * h2

/-- `Kq` has period 3. -/
theorem Kq_period (n : ℤ) : E.Kq (n + 3) = E.Kq n := by
  have h1 := Kperiod E n
  unfold Kq
  simp only [add_assoc, Int.reduceAdd]
  linear_combination (-1 : K) * h1

/-- `σ` maps `J n` to `J (n+2)`. -/
theorem sigma_J (n : ℤ) : E.sigma.J n = E.J (n + 2) := by
  have h1 := sigmaJ E n
  unfold J sigma
  simp only [add_assoc, Int.reduceAdd]
  linear_combination h1

theorem sigma_sigma : E.sigma.sigma = E := rfl

/-- `J` has period 4. -/
theorem J_period (n : ℤ) : E.J (n + 4) = E.J n := by
  have h1 := E.sigma.sigma_J n
  have h2 := E.sigma_J (n + 2)
  rw [sigma_sigma] at h1
  rw [show n + 2 + 2 = n + 4 by ring] at h2
  rw [← h2, h1]

/-- Step-6 relation `a n + a (n+6) = J n * h (n+3)`. -/
theorem lin6 (n : ℤ) : E.a (n + 0) + E.a (n + 6) = E.J n * E.h (n + 3) := by
  have h1 := L36 E n
  have h2 := E.hh (n + 3)
  simp only [add_assoc, Int.reduceAdd] at h2
  unfold J
  linear_combination (-1 : K) * h1 - E.a (n + 0) * h2

/-- `Kq` is fixed by `σ`: `Kq n = h n h (n+5) - b (n+2)`. -/
theorem Kq_sigma (n : ℤ) : E.sigma.Kq n = E.Kq n := by
  have S1 := E.sigma_J n
  have S2 := E.sigma.sigma_J n
  have S3 := E.sigma_J (n + 2)
  have S4 := E.sigma.sigma_J (n + 2)
  rw [sigma_sigma] at S2 S4
  have l1 := E.lin (n + 0)
  have l2 := E.sigma.lin (n + 0)
  have l3 := E.lin (n + 4)
  have l4 := E.sigma.lin (n + 4)
  unfold J at S1 S2 S3 S4
  unfold Kq at l1 l2 l3 l4 ⊢
  simp only [sigma, add_assoc, Int.reduceAdd] at S1 S2 S3 S4 l1 l2 l3 l4 ⊢
  -- L n := a n h (n+4) - a (n+4) h n has period 4, which forces the two closed forms to agree
  have hL : (E.h (n + 0) * E.h (n + 5) - E.b (n + 2) - (E.a (n + 0) * E.a (n + 5) - E.g (n + 2)))
      * (E.a (n + 4) * E.h (n + 4)) = 0 := by
    linear_combination S1 - S2 - S3 + S4 - E.a (n + 4) * l2 + E.h (n + 4) * l1
  have hne : E.a (n + 4) * E.h (n + 4) ≠ 0 := mul_ne_zero (E.na _) (E.nh _)
  have := (mul_eq_zero.mp hL).resolve_right hne
  linear_combination this

/-- Product identity `a n a (n+9) - h (n+3) h (n+6) = Kq n Kq (n+1) - 1`. -/
theorem prod_id (n : ℤ) :
    E.a (n + 0) * E.a (n + 9) - E.h (n + 3) * E.h (n + 6) = E.Kq n * E.Kq (n + 1) - 1 := by
  have H1 := E.lin (n + 1)
  have H2 := E.ha n
  have H3 := E.Kq_sigma (n + 1)
  have H4 := L16 E (n + 1)
  have H5 := L38 E n
  unfold Kq at H1 H3 ⊢
  simp only [sigma, add_assoc, Int.reduceAdd] at H1 H2 H3 H4 H5 ⊢
  simp only [add_zero] at H2 H5 ⊢
  linear_combination E.a n * H1 - H2 - E.g (n + 2) * H3 + E.h (n + 6) * H4 + H5

/-- **Pallister's conjecture (affine E7), multiplied out**: `a n + a (n+12) = Kt n * h (n+6)`. -/
theorem main (n : ℤ) : E.a (n + 0) + E.a (n + 12) = E.Kt n * E.h (n + 6) := by
  have G1 := E.lin n
  have G2 := E.lin (n + 4)
  have G3 := E.Kq_period (n + 1)
  have G4 := E.hh (n + 6)
  have G5 := E.prod_id n
  have G6 : E.Kq (n + 4) = E.a (n + 4) * E.a (n + 9) - E.g (n + 6) := by
    unfold Kq; simp only [add_assoc, Int.reduceAdd]
  simp only [add_assoc, Int.reduceAdd] at G1 G2 G3 G4 G5
  unfold Kt
  linear_combination G2 + E.Kq (n + 4) * G1 + E.Kq n * E.a (n + 4) * G3 - E.a (n + 0) * G4
    - E.a (n + 0) * G6 - E.a (n + 4) * G5

/-- **Pallister's conjecture (affine E7)**: `Kt n = (a (n+12) + a n) / h (n+6)`. -/
theorem pallister_conjecture (n : ℤ) : E.Kt n = (E.a (n + 12) + E.a n) / E.h (n + 6) := by
  rw [eq_div_iff (E.nh _)]
  have := E.main n
  simp only [add_zero] at this
  linear_combination -this

/-- `Kt` has period 4. -/
theorem Kt_period4 (n : ℤ) : E.Kt (n + 4) = E.Kt n := by
  have r1 := E.lin n
  have s1 := E.sigma.lin (n + 3)
  have s2 := E.Kq_sigma (n + 3)
  have s3 := E.Kq_period n
  rw [s2, s3] at s1
  simp only [sigma, add_assoc, Int.reduceAdd] at r1 s1
  unfold Kt
  simp only [add_assoc, Int.reduceAdd]
  linear_combination E.a (n + 4) * s1 - E.h (n + 7) * r1

/-- `Kt` has period 6. -/
theorem Kt_period6 (n : ℤ) : E.Kt (n + 6) = E.Kt n := by
  have q1 := E.lin6 n
  have q2 := E.lin6 (n + 4)
  rw [E.J_period n] at q2
  have q3 := E.sigma.lin6 (n + 3)
  have q4 := E.sigma.lin6 (n + 7)
  rw [E.sigma_J] at q3 q4
  have j1 := E.J_period (n + 1)
  have j2 := E.J_period (n + 5)
  simp only [add_assoc, Int.reduceAdd] at j1 j2 q3 q4
  rw [j2, j1] at q4
  rw [j1] at q3
  simp only [sigma, add_assoc, Int.reduceAdd] at q1 q2 q3 q4
  unfold Kt
  simp only [add_assoc, Int.reduceAdd]
  linear_combination E.a (n + 6) * q4 - E.a (n + 10) * q3 - E.h (n + 7) * q1 + E.h (n + 3) * q2

/-- `Kt` has period 2 (stated by Pallister with the proof omitted). -/
theorem Kt_period2 (n : ℤ) : E.Kt (n + 2) = E.Kt n := by
  have h1 := E.Kt_period4 (n + 2)
  have h2 := E.Kt_period6 n
  rw [show n + 2 + 4 = n + 6 by ring] at h1
  rw [← h1, h2]

end E7

/-!
# Orbits through generic initial data (affine E7)

A "positive cone" in a field (contains 1, closed under `+`, `*`, `/`, avoids 0) is all that
is needed to run the affine E7 recurrence forwards and backwards for ever without hitting 0.
Instances: positive reals, and subtraction-free rational functions. The second gives the
literal cluster-algebra statement: the frieze variables, as rational functions of the eight
initial cluster variables, satisfy Pallister's conjecture.
-/

namespace E7Gen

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

variable {K : Type*} [Field K]

def Pos (C : Cone K) (s : St K) : Prop :=
  C.P s.a ∧ C.P s.b ∧ C.P s.c ∧ C.P s.d ∧ C.P s.e ∧ C.P s.f ∧ C.P s.g ∧ C.P s.h

def fwd (s : St K) : St K :=
  ⟨(1 + s.b) / s.a,
   (1 + (1 + s.b) / s.a * ((1 + s.b * s.d) / s.c)) / s.b,
   (1 + s.b * s.d) / s.c,
   (1 + (1 + s.b * s.d) / s.c * ((1 + s.d) / s.e) * ((1 + s.d * s.g) / s.f)) / s.d,
   (1 + s.d) / s.e,
   (1 + s.d * s.g) / s.f,
   (1 + (1 + s.d * s.g) / s.f * ((1 + s.g) / s.h)) / s.g,
   (1 + s.g) / s.h⟩

def bwd (s : St K) : St K :=
  ⟨(1 + (1 + s.a * s.c) / s.b) / s.a,
   (1 + s.a * s.c) / s.b,
   (1 + (1 + s.a * s.c) / s.b * ((1 + s.c * s.e * s.f) / s.d)) / s.c,
   (1 + s.c * s.e * s.f) / s.d,
   (1 + (1 + s.c * s.e * s.f) / s.d) / s.e,
   (1 + (1 + s.c * s.e * s.f) / s.d * ((1 + s.f * s.h) / s.g)) / s.f,
   (1 + s.f * s.h) / s.g,
   (1 + (1 + s.f * s.h) / s.g) / s.h⟩

variable (C : Cone K)

theorem fwd_pos {s : St K} (hs : Pos C s) : Pos C (fwd s) := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := hs
  have A := C.div (C.add C.one hb) ha
  have Cc := C.div (C.add C.one (C.mul hb hd)) hc
  have Ee := C.div (C.add C.one hd) he
  have F := C.div (C.add C.one (C.mul hd hg)) hf
  have H := C.div (C.add C.one hg) hh
  exact ⟨A, C.div (C.add C.one (C.mul A Cc)) hb, Cc,
    C.div (C.add C.one (C.mul (C.mul Cc Ee) F)) hd, Ee, F,
    C.div (C.add C.one (C.mul F H)) hg, H⟩

theorem bwd_pos {s : St K} (hs : Pos C s) : Pos C (bwd s) := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := hs
  have B := C.div (C.add C.one (C.mul ha hc)) hb
  have D := C.div (C.add C.one (C.mul (C.mul hc he) hf)) hd
  have G := C.div (C.add C.one (C.mul hf hh)) hg
  exact ⟨C.div (C.add C.one B) ha, B, C.div (C.add C.one (C.mul B D)) hc, D,
    C.div (C.add C.one D) he, C.div (C.add C.one (C.mul D G)) hf, G,
    C.div (C.add C.one G) hh⟩

theorem fwd_eq {s t : St K}
    (ra : t.a * s.a = 1 + t.b) (rb : t.b * s.b = 1 + s.a * s.c) (rc : t.c * s.c = 1 + t.b * t.d)
    (rd : t.d * s.d = 1 + s.c * s.e * s.f) (re : t.e * s.e = 1 + t.d)
    (rf : t.f * s.f = 1 + t.d * t.g) (rg : t.g * s.g = 1 + s.f * s.h)
    (rh : t.h * s.h = 1 + t.g)
    (na : t.a ≠ 0) (nb : t.b ≠ 0) (nc : t.c ≠ 0) (nd : t.d ≠ 0) (ne : t.e ≠ 0) (nf : t.f ≠ 0)
    (ng : t.g ≠ 0) (nh : t.h ≠ 0) : fwd t = s := by
  have hA : (1 + t.b) / t.a = s.a := by rw [div_eq_iff na]; linear_combination -ra
  have hC : (1 + t.b * t.d) / t.c = s.c := by rw [div_eq_iff nc]; linear_combination -rc
  have hE : (1 + t.d) / t.e = s.e := by rw [div_eq_iff ne]; linear_combination -re
  have hF : (1 + t.d * t.g) / t.f = s.f := by rw [div_eq_iff nf]; linear_combination -rf
  have hH : (1 + t.g) / t.h = s.h := by rw [div_eq_iff nh]; linear_combination -rh
  cases s with
  | mk a b c d e f g h =>
    simp only [fwd, St.mk.injEq] at *
    rw [hA, hC, hE, hF, hH]
    refine ⟨rfl, ?_, rfl, ?_, rfl, rfl, ?_, rfl⟩
    · rw [div_eq_iff nb]; linear_combination -rb
    · rw [div_eq_iff nd]; linear_combination -rd
    · rw [div_eq_iff ng]; linear_combination -rg

theorem fwd_bwd {s : St K} (hs : Pos C s) : fwd (bwd s) = s := by
  have hb' := bwd_pos C hs
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := hs
  obtain ⟨ha', hb', hc', hd', he', hf', hg', hh'⟩ := hb'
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

/-- The `E7 K` orbit through initial values in a cone. -/
noncomputable def toE7 (x : St K) (hx : Pos C x) : E7 K where
  a n := (orb x n).a
  b n := (orb x n).b
  c n := (orb x n).c
  d n := (orb x n).d
  e n := (orb x n).e
  f n := (orb x n).f
  g n := (orb x n).g
  h n := (orb x n).h
  ha n := by
    rw [orb_succ C hx]; simp only [fwd]; obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := orb_pos C hx n
    field_simp [C.ne ha, C.ne hb, C.ne hc, C.ne hd, C.ne he, C.ne hf, C.ne hg, C.ne hh]
  hb n := by
    rw [orb_succ C hx]; simp only [fwd]; obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := orb_pos C hx n
    field_simp [C.ne ha, C.ne hb, C.ne hc, C.ne hd, C.ne he, C.ne hf, C.ne hg, C.ne hh]
  hc n := by
    rw [orb_succ C hx]; simp only [fwd]; obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := orb_pos C hx n
    field_simp [C.ne ha, C.ne hb, C.ne hc, C.ne hd, C.ne he, C.ne hf, C.ne hg, C.ne hh]
  hd n := by
    rw [orb_succ C hx]; simp only [fwd]; obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := orb_pos C hx n
    field_simp [C.ne ha, C.ne hb, C.ne hc, C.ne hd, C.ne he, C.ne hf, C.ne hg, C.ne hh]
  he n := by
    rw [orb_succ C hx]; simp only [fwd]; obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := orb_pos C hx n
    field_simp [C.ne ha, C.ne hb, C.ne hc, C.ne hd, C.ne he, C.ne hf, C.ne hg, C.ne hh]
  hf n := by
    rw [orb_succ C hx]; simp only [fwd]; obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := orb_pos C hx n
    field_simp [C.ne ha, C.ne hb, C.ne hc, C.ne hd, C.ne he, C.ne hf, C.ne hg, C.ne hh]
  hg n := by
    rw [orb_succ C hx]; simp only [fwd]; obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := orb_pos C hx n
    field_simp [C.ne ha, C.ne hb, C.ne hc, C.ne hd, C.ne he, C.ne hf, C.ne hg, C.ne hh]
  hh n := by
    rw [orb_succ C hx]; simp only [fwd]; obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := orb_pos C hx n
    field_simp [C.ne ha, C.ne hb, C.ne hc, C.ne hd, C.ne he, C.ne hf, C.ne hg, C.ne hh]
  na n := C.ne (orb_pos C hx n).1
  nb n := C.ne (orb_pos C hx n).2.1
  nc n := C.ne (orb_pos C hx n).2.2.1
  nd n := C.ne (orb_pos C hx n).2.2.2.1
  ne n := C.ne (orb_pos C hx n).2.2.2.2.1
  nf n := C.ne (orb_pos C hx n).2.2.2.2.2.1
  ng n := C.ne (orb_pos C hx n).2.2.2.2.2.2.1
  nh n := C.ne (orb_pos C hx n).2.2.2.2.2.2.2

/-! ## Subtraction-free rational functions -/

open MvPolynomial

abbrev R8 := MvPolynomial (Fin 8) ℚ
abbrev F8 := FractionRing R8

def NN (p : R8) : Prop := ∀ m, 0 ≤ p.coeff m

theorem NN_one : NN 1 := by
  intro m; rw [coeff_one]; split_ifs <;> norm_num

theorem NN_X (j : Fin 8) : NN (X j) := by
  intro m; rw [coeff_X']; split_ifs <;> norm_num

theorem NN_add {p q : R8} (hp : NN p) (hq : NN q) : NN (p + q) := by
  intro m; simpa using add_nonneg (hp m) (hq m)

theorem NN_mul {p q : R8} (hp : NN p) (hq : NN q) : NN (p * q) := by
  intro m; rw [coeff_mul]; exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp _) (hq _))

theorem NN_add_ne {p q : R8} (hp : NN p) (hq : NN q) (h : p ≠ 0) : p + q ≠ 0 := by
  intro hpq; apply h; apply MvPolynomial.ext; intro m
  have := congrArg (fun r : R8 => r.coeff m) hpq
  simp at this ⊢
  linarith [hp m, hq m]

def SF (x : F8) : Prop :=
  ∃ p q : R8, NN p ∧ NN q ∧ p ≠ 0 ∧ q ≠ 0 ∧ x = algebraMap R8 F8 p / algebraMap R8 F8 q

theorem am_ne {p : R8} (h : p ≠ 0) : algebraMap R8 F8 p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R8 F8)).mpr h

noncomputable def SFcone : Cone F8 where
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

theorem SF_X (j : Fin 8) : SF (algebraMap R8 F8 (X j)) :=
  ⟨X j, 1, NN_X j, NN_one, X_ne_zero j, one_ne_zero, by simp⟩


/-- The initial cluster: the eight variables of `ℚ(x₀,…,x₇)`. -/
noncomputable def x0 : St F8 :=
  ⟨algebraMap R8 F8 (X 0), algebraMap R8 F8 (X 1), algebraMap R8 F8 (X 2),
   algebraMap R8 F8 (X 3), algebraMap R8 F8 (X 4), algebraMap R8 F8 (X 5),
   algebraMap R8 F8 (X 6), algebraMap R8 F8 (X 7)⟩

theorem x0_pos : Pos SFcone x0 :=
  ⟨SF_X 0, SF_X 1, SF_X 2, SF_X 3, SF_X 4, SF_X 5, SF_X 6, SF_X 7⟩

/-- The cluster frieze of the affine E7 quiver, with frieze variables as rational functions of
the initial cluster. -/
noncomputable def cluster : E7 F8 := toE7 SFcone x0 x0_pos

theorem cluster_init : (cluster.a 0, cluster.b 0, cluster.c 0, cluster.d 0, cluster.e 0,
    cluster.f 0, cluster.g 0, cluster.h 0) = (x0.a, x0.b, x0.c, x0.d, x0.e,
    x0.f, x0.g, x0.h) := by
  simp [cluster, toE7, orb_zero]

/-- **Pallister's E7 conjecture**, as an identity of rational functions in the initial
cluster variables: `det [[a n, h (n+3)], [a (n+4), h (n+7)]] = (a (n+12) + a n) / h (n+6)`. -/
theorem pallister_cluster (n : ℤ) :
    cluster.a (n + 0) * cluster.h (n + 7) - cluster.h (n + 3) * cluster.a (n + 4)
      = (cluster.a (n + 12) + cluster.a n) / cluster.h (n + 6) :=
  cluster.pallister_conjecture n

/-- The determinant has period 2 (Pallister's statement whose proof was omitted). -/
theorem period2_cluster (n : ℤ) : cluster.Kt (n + 2) = cluster.Kt n := cluster.Kt_period2 n

/-- The same for every real frieze with positive initial values. -/
def posCone : Cone ℝ where
  P x := 0 < x
  one := one_pos
  add := fun hx hy => add_pos hx hy
  mul := fun hx hy => mul_pos hx hy
  div := fun hx hy => div_pos hx hy
  ne := fun hx => hx.ne'

theorem pallister_real (x : St ℝ) (hx : Pos posCone x) (n : ℤ) :
    (toE7 posCone x hx).a (n + 0) * (toE7 posCone x hx).h (n + 7)
        - (toE7 posCone x hx).h (n + 3) * (toE7 posCone x hx).a (n + 4)
      = ((toE7 posCone x hx).a (n + 12) + (toE7 posCone x hx).a n) / (toE7 posCone x hx).h (n + 6) :=
  (toE7 posCone x hx).pallister_conjecture n

end E7Gen

#print axioms E7.pallister_conjecture
#print axioms E7.Kt_period2
#print axioms E7Gen.pallister_cluster
#print axioms E7Gen.period2_cluster
#print axioms E7Gen.pallister_real
