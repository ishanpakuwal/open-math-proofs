import LT.Basic

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

lemma sum_range_zmod (F : ZMod p → ℚ) : ∑ r ∈ range p, F r = ∑ x : ZMod p, F x := by
  refine Finset.sum_nbij' (s := range p) (t := Finset.univ) (f := fun r : ℕ => F (r : ZMod p))
    (g := F) (fun r => (r : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro r hr; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hr)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro r _; rfl

/-- the quadratic character as a rational number -/
noncomputable def chi (x : ZMod p) : ℚ := ((quadraticChar (ZMod p) x : ℤ) : ℚ)

lemma chi_mul (x y : ZMod p) : chi (x * y) = chi x * chi y := by
  simp [chi, map_mul]

lemma chi_zero : chi (0 : ZMod p) = 0 := by simp [chi]

lemma chi_sq {x : ZMod p} (hx : x ≠ 0) : chi x * chi x = 1 := by
  have := quadraticChar_sq_one hx
  simp only [chi]; rw [← Int.cast_mul, ← pow_two, this]; simp

lemma chi_one : chi (1 : ZMod p) = 1 := by simp [chi]

variable (hp2 : p ≠ 2)
include hp2

lemma ringChar_ne : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; exact hp2

lemma chi_sum : ∑ x : ZMod p, chi x = 0 := by
  have := quadraticChar_sum_zero (ringChar_ne hp2)
  simp only [chi]; rw [← Int.cast_sum, this]; simp

lemma e0_eq {r : ℕ} (hr : (r : ZMod p) ≠ 0) : e0 p r = (1 - chi (r : ZMod p)) / p := by
  unfold e0
  by_cases h : IsSquare ((r : ℕ) : ZMod p)
  · rw [if_pos h]
    have hq := (quadraticChar_one_iff_isSquare hr).mpr h
    simp [chi, hq]
  · rw [if_neg h]
    have : quadraticChar (ZMod p) (r : ZMod p) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr h
    simp [chi, this]; ring

/-- Σ_{x ≠ 0} f(x) = Σ_x f x - f 0 -/
lemma sum_ne_zero (f : ZMod p → ℚ) :
    ∑ x : ZMod p, (if x ≠ 0 then f x else 0) = ∑ x, f x - f 0 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [ne_eq, not_true_eq_false, if_false, add_zero]
  rw [← Finset.sum_erase_add (Finset.univ) f (Finset.mem_univ (0 : ZMod p))]
  simp only [add_sub_cancel_right]
  apply Finset.sum_congr rfl; intro x hx
  rw [if_pos (Finset.ne_of_mem_erase hx)]

/-- Jacobi sum: Σ_x χ(x (x - w)) = -1 for w ≠ 0 -/
lemma jacobi {w : ZMod p} (hw : w ≠ 0) : ∑ x : ZMod p, chi (x * (x - w)) = -1 := by
  have h1 : ∀ x : ZMod p, chi (x * (x - w)) =
      if x ≠ 0 then chi (1 - w * x⁻¹) else 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx, chi_zero]
    · rw [if_pos hx]
      have : x * (x - w) = (x * x) * (1 - w * x⁻¹) := by field_simp
      rw [this, chi_mul, chi_mul, chi_sq hx, one_mul]
  simp_rw [h1]
  -- substitute y = w * x⁻¹
  have h2 : ∑ x : ZMod p, (if x ≠ 0 then chi (1 - w * x⁻¹) else 0) =
      ∑ y : ZMod p, (if y ≠ 0 then chi (1 - y) else 0) := by
    apply Finset.sum_nbij' (fun x => w * x⁻¹) (fun y => w * y⁻¹)
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; exact Finset.mem_univ _
    · intro x _
      by_cases hx : x = 0
      · simp [hx]
      · field_simp
    · intro y _
      by_cases hy : y = 0
      · simp [hy]
      · field_simp
    · intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx, hw]
  rw [h2, sum_ne_zero hp2]
  have h3 : ∑ y : ZMod p, chi (1 - y) = 0 := by
    rw [← chi_sum hp2]
    apply Finset.sum_nbij' (fun y => 1 - y) (fun y => 1 - y) <;> intros <;> simp
  rw [h3]; simp [chi_one]

end LT
