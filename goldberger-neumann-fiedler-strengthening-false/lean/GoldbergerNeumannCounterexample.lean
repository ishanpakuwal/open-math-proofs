/-
Goldberger–Neumann (Czech Math. J. 54 (2004) 773–780): inequality (1.11) of Conjecture 1.10
is false, and so are Lemma 1.4 (for ε₂ = -1), Theorem 1.5 (inequality (1.6)) and the first
inequality of Theorem 1.9, already for 3 × 3 row-stochastic matrices.
AI-assisted proof (Claude).
-/
import Mathlib

open Polynomial

namespace GN11

/-- The row-stochastic companion matrix with spectrum `{1, -1/2, -1/2}`. -/
noncomputable def A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1/4, 3/4, 0]

lemma A_nonneg : ∀ i j, 0 ≤ A i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]

lemma A_charpoly : A.charpoly = X ^ 3 - C (3/4) * X - C (1/4) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [A]
  ring_nf

lemma A_charpoly_factor : A.charpoly = (X - C 1) * (X - C (-1/2)) ^ 2 := by
  rw [A_charpoly]
  apply Polynomial.funext; intro r
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- The eigenvalues: the complex characteristic polynomial has roots `1, -1/2, -1/2`
(all nonzero, spectral radius 1). -/
lemma A_roots : (A.map (algebraMap ℝ ℂ)).charpoly.roots = {1, -1/2, -1/2} := by
  rw [Matrix.charpoly_map, A_charpoly_factor]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  rw [roots_mul (by
      refine mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ (X_sub_C_ne_zero _))),
    roots_pow, roots_X_sub_C, roots_X_sub_C]
  simp
  rw [two_nsmul]; rfl

lemma A_coeff2 : A.charpoly.coeff 2 = 0 := by rw [A_charpoly]; simp [coeff_X, coeff_C]
lemma A_coeff1 : A.charpoly.coeff 1 = -3/4 := by rw [A_charpoly]; simp [coeff_X, coeff_C]; norm_num

/-- **(1.11) fails.** With `ρ = 1`, `k = n = 3`, `a₁ = coeff 2`, `a₂ = coeff 1` of
`det(λI - A) = ∏ (λ - λᵢ)`: for every `λ > 2`,
`∏ (λ - λᵢ) + |a₁| (λ - 1) + |a₂| (λ - 1)^2 > λ^3 - 1`; the excess is `(3/4)(λ-1)(λ-2)`. -/
theorem ineq_1_11_false (l : ℝ) (hl : 2 < l) :
    A.charpoly.eval l + |A.charpoly.coeff 2| * (l - 1) + |A.charpoly.coeff 1| * (l - 1) ^ 2
      = l ^ 3 - 1 + (3/4) * (l - 1) * (l - 2) ∧
    l ^ 3 - 1 < A.charpoly.eval l + |A.charpoly.coeff 2| * (l - 1)
      + |A.charpoly.coeff 1| * (l - 1) ^ 2 := by
  have e : A.charpoly.eval l + |A.charpoly.coeff 2| * (l - 1) + |A.charpoly.coeff 1| * (l - 1) ^ 2
      = l ^ 3 - 1 + (3/4) * (l - 1) * (l - 2) := by
    rw [A_coeff2, A_coeff1, A_charpoly]
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, abs_zero, zero_mul, add_zero]
    rw [abs_of_neg (by norm_num : (-3/4 : ℝ) < 0)]; ring
  refine ⟨e, ?_⟩
  rw [e]; nlinarith

/-- A 0-1 row-stochastic matrix (eigenvalues `1, -1, 0`) that already violates Theorem 1.5,
inequality (1.6), `det(λI - P) + Σ_{i<3} |aᵢ(P)| (λ-1)^i ≤ λ^3 - 1`, for every `λ > 2`. -/
noncomputable def P : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 1, 0]

lemma P_charpoly : P.charpoly = X ^ 3 - X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [P]
  ring_nf

theorem theorem_1_5_false (l : ℝ) (hl : 2 < l) :
    l ^ 3 - 1 < P.charpoly.eval l + |P.charpoly.coeff 2| * (l - 1) + |P.charpoly.coeff 1| * (l - 1) ^ 2 := by
  rw [P_charpoly]
  simp only [eval_sub, eval_pow, eval_X, coeff_sub, coeff_X_pow, coeff_X]
  norm_num
  nlinarith

end GN11
