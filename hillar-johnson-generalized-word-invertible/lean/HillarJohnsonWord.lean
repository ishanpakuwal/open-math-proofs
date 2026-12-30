import Mathlib

open Matrix ComplexConjugate
open scoped ComplexOrder

namespace HJWord

/-- the swap matrix: invertible, but `0` lies in its field of values -/
def σ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- the target `diag(1,4)` -/
def P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 4]

lemma σ_conjTranspose : σᴴ = σ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σ]

lemma σ_mul_σ : σ * σ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σ, Matrix.mul_apply, Fin.sum_univ_two]

lemma isUnit_σ : IsUnit σ := isUnit_iff_exists_inv.mpr ⟨σ, σ_mul_σ⟩

/-- `0` is in the field of values of `σ`: `x* σ x = 0` for the unit vector `x = (1,i)/√2`. -/
lemma zero_mem_fieldOfValues : ∃ x : Fin 2 → ℂ, star x ⬝ᵥ x = 1 ∧ star x ⬝ᵥ (σ *ᵥ x) = 0 := by
  refine ⟨![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹], ?_, ?_⟩
  · have h2 : ((Real.sqrt 2 : ℂ))^2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
    simp [dotProduct, Fin.sum_univ_two, Complex.conj_ofReal]
    have hx : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, ← pow_two, h2]; norm_num
    rw [show Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) =
      Complex.I ^ 2 * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) by ring, Complex.I_sq, hx]
    norm_num
  · simp [dotProduct, Fin.sum_univ_two, σ, mulVec, Complex.conj_ofReal]
    ring

/-- The generalized symmetric word equation `A σ A² σ* A = diag(1,4)` has no positive definite
solution, although `σ` is invertible. -/
theorem no_solution :
    ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.PosDef ∧ A * σ * (A ^ 2) * σᴴ * A = P := by
  rintro ⟨A, hA, hW⟩
  have hH := hA.isHermitian
  have h00 : star (A 0 0) = A 0 0 := by simpa using congrFun (congrFun hH 0) 0
  have h11 : star (A 1 1) = A 1 1 := by simpa using congrFun (congrFun hH 1) 1
  have h10 : star (A 0 1) = A 1 0 := by simpa using congrFun (congrFun hH 1) 0
  have ha : 0 < (A 0 0).re := by
    have := hA.diag_pos (i := 0)
    exact (RCLike.pos_iff.mp this).1
  have hd : 0 < (A 1 1).re := by
    have := hA.diag_pos (i := 1)
    exact (RCLike.pos_iff.mp this).1
  have ha0 : (A 0 0).im = 0 := by
    have := congrArg Complex.im h00; simp at this; linarith
  have hd0 : (A 1 1).im = 0 := by
    have := congrArg Complex.im h11; simp at this; linarith
  have hb : (A 1 0).re = (A 0 1).re := by
    have := congrArg Complex.re h10; simpa using this.symm
  have hz : (A 1 0).im = -(A 0 1).im := by
    have := congrArg Complex.im h10; simp at this; linarith
  rw [σ_conjTranspose, pow_two] at hW
  have e00 := congrFun (congrFun hW 0) 0
  have e11 := congrFun (congrFun hW 1) 1
  have e01 := congrFun (congrFun hW 0) 1
  simp only [σ, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.head_fin_const, zero_mul, one_mul, mul_zero, mul_one, add_zero,
    zero_add] at e00 e11 e01
  have r00 := congrArg Complex.re e00
  have r11 := congrArg Complex.re e11
  have r01 := congrArg Complex.re e01
  have i01 := congrArg Complex.im e01
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, ha0, hd0, hb, hz,
    Complex.one_re, Complex.zero_re, Complex.zero_im] at r00 r11 r01 i01
  norm_num at r00 r11 r01 i01
  set a := (A 0 0).re
  set d := (A 1 1).re
  set b := (A 0 1).re
  set z := (A 0 1).im
  have k1 : 4 * b ^ 2 * (a ^ 2 - d ^ 2) = -3 := by linear_combination r00 - r11
  have k2 : 2 * b * (a + d) * (a * d + b ^ 2 - z ^ 2) = 0 := by linear_combination r01
  have k3 : 4 * b ^ 2 * z * (a + d) = 0 := by linear_combination i01
  have had : 0 < a + d := by linarith
  by_cases hb0 : b = 0
  · rw [hb0] at k1; norm_num at k1
  · have hz0 : z = 0 := by
      have : b ^ 2 * (a + d) ≠ 0 := by positivity
      have h4 : (b ^ 2 * (a + d)) * z = 0 := by linear_combination k3 / 4
      rcases mul_eq_zero.mp h4 with h | h
      · exact absurd h this
      · exact h
    rw [hz0] at k2
    have : 2 * b * (a + d) * (a * d + b ^ 2 - 0 ^ 2) ≠ 0 := by
      have : 0 < a * d + b ^ 2 - 0 ^ 2 := by nlinarith [mul_pos ha hd, sq_nonneg b]
      positivity
    exact this k2

end HJWord

namespace HJWord

/-- Summary: `σ` is invertible but not completely invertible (`0 ∈ F(σ)`), and the generalized
symmetric word equation `A^1 σ A^2 σ* A^1 = diag(1,4)` has no positive definite solution. -/
theorem hillar_johnson_invertible_not_enough :
    IsUnit σ ∧ (∃ x : Fin 2 → ℂ, star x ⬝ᵥ x = 1 ∧ star x ⬝ᵥ (σ *ᵥ x) = 0) ∧
    P.PosDef ∧ ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.PosDef ∧ A * σ * (A ^ 2) * σᴴ * A = P := by
  refine ⟨isUnit_σ, zero_mem_fieldOfValues, ?_, no_solution⟩
  rw [show P = Matrix.diagonal ![1, 4] by ext i j; fin_cases i <;> fin_cases j <;> simp [P]]
  refine Matrix.PosDef.diagonal ?_
  intro i; fin_cases i <;> simp

end HJWord

#print axioms HJWord.hillar_johnson_invertible_not_enough
