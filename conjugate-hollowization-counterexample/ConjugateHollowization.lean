import Mathlib

/-!
# Damm–Faßbender Conjecture 22 (conjugate almost-hollowization) is false for every `n ≥ 3`

arXiv:1910.08813, Conjecture 22: for real traceless `A, B` there is an orthogonal `V` with
`Vᵀ A V` hollow and `V B Vᵀ` almost hollow.
-/

open Matrix

namespace ConjugateHollowization

/-- the whole diagonal vanishes -/
def Hollow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i, M i i = 0

/-- the first `n - 2` diagonal entries vanish and the last two are opposite
(indices are `0, …, n - 1`) -/
def AlmostHollow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i : Fin n, (i : ℕ) + 2 < n → M i i = 0) ∧
    ∀ i j : Fin n, (i : ℕ) + 2 = n → (j : ℕ) + 1 = n → M i i = -M j j

/-- Conjecture 22 for `n × n` matrices -/
def Conjecture22 (n : ℕ) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) ℝ, A.trace = 0 → B.trace = 0 →
    ∃ V ∈ orthogonalGroup (Fin n) ℝ, Hollow (Vᵀ * A * V) ∧ AlmostHollow (V * B * Vᵀ)

variable {m : ℕ}

/-- `L = diag(-(n-1), 1, …, 1)` with `n = m + 3` -/
def L (m : ℕ) : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ := diagonal fun i => if i = 0 then -((m : ℝ) + 2) else 1

/-- `M = E₁₂ + E₂₁` -/
def M (m : ℕ) : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ := single 0 1 1 + single 1 0 1

lemma trace_L : (L m).trace = 0 := by
  rw [L, trace_diagonal, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

lemma trace_M : (M m).trace = 0 := by
  rw [M, trace_add, trace_single_eq_of_ne _ _ _ (by simp), trace_single_eq_of_ne _ _ _ (by simp), add_zero]

/-- the diagonal of `Rᵀ L R` is `1 - n R₁ᵢ²` -/
lemma diag_L {R : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ} (hR : R ∈ orthogonalGroup (Fin (m + 3)) ℝ) (i : Fin (m + 3)) :
    (Rᵀ * L m * R) i i = 1 - ((m : ℝ) + 3) * R 0 i ^ 2 := by
  have h : (Rᵀ * R) i i = 1 := by
    have : star R * R = 1 := (mem_orthogonalGroup_iff' (Fin (m + 3)) ℝ).1 hR
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
    rw [this, one_apply_eq]
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at h ⊢
  simp only [L, mul_diagonal, transpose_apply, if_true, Fin.succ_ne_zero, if_false, mul_one] at h ⊢
  linear_combination h

/-- the first diagonal entry of `R M Rᵀ` is `2 R₁₁ R₁₂` -/
lemma diag_M (R : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) : (R * M m * Rᵀ) 0 0 = 2 * R 0 0 * R 0 1 := by
  rw [M, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single 1, Finset.sum_eq_single 0]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- **Theorem.** If `Rᵀ L R` is hollow, the first diagonal entry of `R M Rᵀ` is not zero. -/
theorem main {R : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ} (hR : R ∈ orthogonalGroup (Fin (m + 3)) ℝ)
    (h : Hollow (Rᵀ * L m * R)) : (R * M m * Rᵀ) 0 0 ≠ 0 := by
  have hne : ∀ i, R 0 i ≠ 0 := fun i h0 => by
    have := h i; rw [diag_L hR, h0] at this; norm_num at this
  rw [diag_M]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (hne 0)) (hne 1)

/-- **Conjecture 22 is false for every `n ≥ 3`.** -/
theorem conjecture_false (n : ℕ) (hn : 3 ≤ n) : ¬ Conjecture22 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro H
  obtain ⟨V, hV, h1, h2, _⟩ := H (L m) (M m) trace_L trace_M
  exact main hV h1 (h2 0 (by simp))

end ConjugateHollowization

#print axioms ConjugateHollowization.main
#print axioms ConjugateHollowization.conjecture_false
