import LT.Main

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

lemma range_fiber (M L N : ℕ) (hN : N = M * L) [NeZero M] (g : ZMod M → ℚ) :
    ∑ n ∈ range N, g (n : ZMod M) = L * ∑ y : ZMod M, g y := by
  subst hN
  rw [sum_range_mul]
  have : ∀ q, ∑ r ∈ range M, g (((r + M * q : ℕ) : ZMod M)) = ∑ y : ZMod M, g y := by
    intro q; rw [← sum_range_zmodN]; apply Finset.sum_congr rfl; intro r _
    congr 1; push_cast; simp
  simp_rw [this]; simp

/-- reduction to ZMod p -/
noncomputable def pi (k : ℕ) : ZMod (p ^ (k + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)

lemma fiber_pi (k : ℕ) (g : ZMod p → ℚ) :
    ∑ x : ZMod (p ^ (k + 1)), g (pi k x) = p ^ k * ∑ y : ZMod p, g y := by
  rw [← sum_range_zmodN]
  simp_rw [map_natCast]
  exact_mod_cast range_fiber p (p ^ k) (p ^ (k + 1)) (pow_succ' p k) g

/-- reduction ZMod p^(k+2) → ZMod p^k -/
noncomputable def pi2 (k : ℕ) : ZMod (p ^ (k + 1 + 1)) →+* ZMod (p ^ k) :=
  ZMod.castHom (pow_dvd_pow p (by omega : k ≤ k + 1 + 1)) (ZMod (p ^ k))

lemma fiber_pi2 (k : ℕ) (g : ZMod (p ^ k) → ℚ) :
    ∑ x : ZMod (p ^ (k + 1 + 1)), g (pi2 k x) = p ^ 2 * ∑ y : ZMod (p ^ k), g y := by
  rw [← sum_range_zmodN]
  simp_rw [map_natCast]
  exact_mod_cast range_fiber (p ^ k) (p ^ 2) (p ^ (k + 1 + 1)) (pow_add p k 2) g

lemma pi_eq_val (k : ℕ) (x : ZMod (p ^ (k + 1))) : pi k x = ((x.val : ℕ) : ZMod p) := by
  rw [pi, ZMod.castHom_apply, ZMod.cast_eq_val]

lemma unit_iff_pi (k : ℕ) (x : ZMod (p ^ (k + 1))) : IsUnit x ↔ pi k x ≠ 0 :=
  isUnit_iff_cast (by omega) x

/-- root structure: a² = b², a unit → b = ±a -/
lemma sq_eq_sq_unit (hp2 : p ≠ 2) {k : ℕ} {a b : ZMod (p ^ (k + 1))} (ha : pi k a ≠ 0)
    (h : b ^ 2 = a ^ 2) : b = a ∨ b = -a := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro e
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast e
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := hp.out.two_le; omega
  have hsum : pi k (a - b) + pi k (a + b) = 2 * pi k a := by rw [map_sub, map_add]; ring
  have hprod : (a - b) * (a + b) = 0 := by linear_combination -h
  by_cases h1 : pi k (a - b) ≠ 0
  · right
    have hu : IsUnit (a - b) := (unit_iff_pi k _).mpr h1
    have := hu.mul_left_cancel (show (a - b) * (a + b) = (a - b) * 0 by rw [hprod, mul_zero])
    linear_combination this
  · push_neg at h1
    have h3 : pi k (a + b) ≠ 0 := by
      rw [h1, zero_add] at hsum; rw [hsum]; exact mul_ne_zero h2 ha
    left
    have hu : IsUnit (a + b) := (unit_iff_pi k _).mpr h3
    have := hu.mul_left_cancel (show (a + b) * (a - b) = (a + b) * 0 by
      rw [mul_comm, hprod, mul_zero])
    linear_combination -this

end LT
