import Mathlib

open Matrix
open scoped Kronecker

set_option linter.unusedSimpArgs false

namespace SpinN4

/-- Real 2×2 building blocks: `X`, `Z` symmetric involutions, `J` the rotation by 90°. -/
def X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def Z : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
def I2 : Matrix (Fin 2) (Fin 2) ℝ := 1

abbrev ι := ((Fin 2 × Fin 2) × Fin 2) × Fin 2

def k4 (a b c d : Matrix (Fin 2) (Fin 2) ℝ) : Matrix ι ι ℝ := ((a ⊗ₖ b) ⊗ₖ c) ⊗ₖ d

lemma k4_mul (a b c d a' b' c' d' : Matrix (Fin 2) (Fin 2) ℝ) :
    k4 a b c d * k4 a' b' c' d' = k4 (a * a') (b * b') (c * c') (d * d') := by
  simp only [k4, ← mul_kronecker_mul]

lemma k4_neg1 (a b c d : Matrix (Fin 2) (Fin 2) ℝ) : k4 (-a) b c d = -k4 a b c d := by
  ext ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩ ⟨⟨⟨j1, j2⟩, j3⟩, j4⟩
  simp [k4, kronecker_apply]
lemma k4_neg2 (a b c d : Matrix (Fin 2) (Fin 2) ℝ) : k4 a (-b) c d = -k4 a b c d := by
  ext ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩ ⟨⟨⟨j1, j2⟩, j3⟩, j4⟩
  simp [k4, kronecker_apply]
lemma k4_neg3 (a b c d : Matrix (Fin 2) (Fin 2) ℝ) : k4 a b (-c) d = -k4 a b c d := by
  ext ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩ ⟨⟨⟨j1, j2⟩, j3⟩, j4⟩
  simp [k4, kronecker_apply]
lemma k4_neg4 (a b c d : Matrix (Fin 2) (Fin 2) ℝ) : k4 a b c (-d) = -k4 a b c d := by
  ext ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩ ⟨⟨⟨j1, j2⟩, j3⟩, j4⟩
  simp [k4, kronecker_apply]
lemma k4_one : k4 1 1 1 1 = 1 := by simp [k4]
lemma k4_transpose (a b c d : Matrix (Fin 2) (Fin 2) ℝ) :
    (k4 a b c d)ᵀ = k4 aᵀ bᵀ cᵀ dᵀ := by
  ext ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩ ⟨⟨⟨j1, j2⟩, j3⟩, j4⟩
  simp [k4, kronecker_apply]

lemma XX : X * X = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X, mul_apply, Fin.sum_univ_two]
lemma ZZ : Z * Z = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z, mul_apply, Fin.sum_univ_two]
lemma JJ : J * J = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J, mul_apply, Fin.sum_univ_two]
lemma ZX : Z * X = -(X * Z) := by ext i j; fin_cases i <;> fin_cases j <;> simp [X, Z, mul_apply, Fin.sum_univ_two]
lemma JX : J * X = -(X * J) := by ext i j; fin_cases i <;> fin_cases j <;> simp [X, J, mul_apply, Fin.sum_univ_two]
lemma JZ : J * Z = -(Z * J) := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z, J, mul_apply, Fin.sum_univ_two]
lemma Xt : Xᵀ = X := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
lemma Zt : Zᵀ = Z := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
lemma Jt : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]

/-- Eight anticommuting real symmetric involutions on `ℝ^16` (`J` stands for `-iY`). -/
def s : Fin 8 → Matrix ι ι ℝ :=
  ![k4 1 1 1 X, k4 1 1 1 Z, k4 1 1 J J, k4 1 J X J,
    k4 X J Z J, k4 J 1 Z J, k4 J X X J, k4 J Z X J]

lemma s_symm (j : Fin 8) : (s j)ᵀ = s j := by
  fin_cases j <;> simp [s, k4_transpose, Xt, Zt, Jt, k4_neg1, k4_neg2, k4_neg3, k4_neg4]

lemma s_sq (j : Fin 8) : s j * s j = 1 := by
  fin_cases j <;> simp [s, k4_mul, XX, ZZ, JJ, k4_neg1, k4_neg2, k4_neg3, k4_neg4, k4_one]

lemma s_anti (i j : Fin 8) (h : i ≠ j) : s i * s j = -(s j * s i) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl h
    | simp [s, k4_mul, XX, ZZ, JJ, ZX, JX, JZ, k4_neg1, k4_neg2, k4_neg3, k4_neg4, k4_one]

/-- the two coordinates `0000` and `0101` -/
def a : ι := (((0, 0), 0), 0)
def b : ι := (((0, 1), 0), 1)
def v : ι → ℝ := Pi.single a 1 + Pi.single b 1

/-- The rank-one projection `p = ½ v vᵀ`. -/
noncomputable def p : Matrix ι ι ℝ := (1 / 2 : ℝ) • vecMulVec v v

lemma hab : a ≠ b := by decide

lemma sum_v (f : ι → ℝ) : ∑ x, v x * f x = f a + f b := by
  simp [v, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul]

lemma va : v a = 1 := by simp [v, Pi.single_apply, hab]
lemma vb : v b = 1 := by simp [v, Pi.single_apply, hab.symm]

lemma trace_p_mul (S : Matrix ι ι ℝ) :
    (p * S).trace = (S a a + S a b + S b a + S b b) / 2 := by
  have h : ∀ x, (vecMulVec v v * S) x x = v x * ∑ k, v k * S k x := by
    intro x; simp only [Matrix.mul_apply, vecMulVec_apply, Finset.mul_sum, mul_assoc]
  simp only [p, Matrix.smul_mul, trace, diag, Matrix.smul_apply, smul_eq_mul, h, sum_v, ← Finset.mul_sum]
  ring

lemma p_transpose : pᵀ = p := by
  simp [p, transpose_smul, transpose_vecMulVec]

lemma p_trace : p.trace = 1 := by
  have h := trace_p_mul 1
  rw [mul_one] at h
  rw [h]
  simp [one_apply, hab, hab.symm]

lemma p_idem : p * p = p := by
  ext i j
  have h : (vecMulVec v v * vecMulVec v v) i j = (∑ k, v k * v k) * (v i * v j) := by
    simp only [Matrix.mul_apply, vecMulVec_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  simp only [p, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h, sum_v, va, vb, vecMulVec_apply]
  ring

lemma p_trace_s (j : Fin 8) : (p * s j).trace = 0 := by
  rw [trace_p_mul]
  fin_cases j <;> simp [s, k4, a, b, kronecker_apply, X, Z, J]

/-- **Answer to Størmer's question at `n = 4`.** The eight matrices `s j` are real symmetric,
square to `1` and pairwise anticommute, so `1, s 0, …, s 7` span the spin factor `V₈` inside the
real symmetric `16 × 16` matrices. The real symmetric rank-one projection `p` (trace 1) satisfies
`Tr(p s_j) = 0` for every `j`, i.e. `P(p) = 2⁻⁴ · 1`, so `Tr(p ·)` is the trace on `V₈`. -/
theorem stormer_question_n4 :
    (∀ j, (s j)ᵀ = s j ∧ s j * s j = 1) ∧
    (∀ i j, i ≠ j → s i * s j = -(s j * s i)) ∧
    (pᵀ = p ∧ p * p = p ∧ p.trace = 1 ∧ ∀ j, (p * s j).trace = 0) :=
  ⟨fun j => ⟨s_symm j, s_sq j⟩, s_anti, p_transpose, p_idem, p_trace, p_trace_s⟩

/-! ### `p` lies in every reversible Jordan algebra containing `V₈`

Størmer (following Hanche-Olsen–Størmer) calls a real subspace `A` of self-adjoint matrices
*reversible* if `a₁ a₂ ⋯ aₖ + aₖ ⋯ a₂ a₁ ∈ A` whenever all `aᵢ ∈ A`; `A_{2n}` is the reversible
Jordan algebra containing `V_{2n}`. We show `p` is a real combination of symmetrised words in the
`s j`, hence lies in every such `A`. -/

/-- the product of the generators along a word -/
def wprod (l : List (Fin 8)) : Matrix ι ι ℝ := (l.map s).prod

/-- a word plus its reverse -/
def wsym (l : List (Fin 8)) : Matrix ι ι ℝ := wprod l + wprod l.reverse

set_option maxHeartbeats 4000000 in
lemma p_eq_words : p = (1 / 32 : ℝ) •
    (wsym [] + wsym [0, 1, 2, 3] - wsym [0, 1, 4, 5] + wsym [0, 1, 6, 7] + wsym [0, 2, 4, 6]
      + wsym [0, 2, 5, 7] - wsym [0, 3, 4, 7] + wsym [0, 3, 5, 6] + wsym [1, 2, 4, 7]
      - wsym [1, 2, 5, 6] + wsym [1, 3, 4, 6] + wsym [1, 3, 5, 7] + wsym [2, 3, 4, 5]
      - wsym [2, 3, 6, 7] + wsym [4, 5, 6, 7] + wsym [0, 1, 2, 3, 4, 5, 6, 7]) := by
  simp only [wsym, wprod, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, k4_mul]
  ext ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩ ⟨⟨⟨j1, j2⟩, j3⟩, j4⟩
  simp only [p, v, a, b, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply,
    Pi.add_apply, Pi.single_apply, smul_eq_mul, k4, kronecker_apply, Matrix.one_apply]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
    fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;> fin_cases j4 <;>
    simp [X, Z, J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num

/-- **`p` lies in every reversible real subspace containing the `s j`**, in particular in
Størmer's `A₈`. -/
theorem p_mem_of_reversible (A : Submodule ℝ (Matrix ι ι ℝ)) (hs : ∀ j, s j ∈ A)
    (hrev : ∀ l : List (Matrix ι ι ℝ), (∀ x ∈ l, x ∈ A) → l.prod + l.reverse.prod ∈ A) :
    p ∈ A := by
  have hw : ∀ l : List (Fin 8), wsym l ∈ A := by
    intro l
    have h := hrev (l.map s) (by
      intro x hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      exact hs j)
    simpa [wsym, wprod, List.map_reverse] using h
  rw [p_eq_words]
  refine A.smul_mem _ ?_
  have hadd := fun x y => @Submodule.add_mem ℝ _ _ _ _ A x y
  have hsub := fun x y => @Submodule.sub_mem ℝ _ _ _ _ A x y
  exact hadd _ _ (hadd _ _ (hsub _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hsub _ _ (hadd _ _ (hadd _ _ (hsub _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hsub _ _ (hadd _ _ ((hw _)) (hw _)) (hw _)) (hw _)) (hw _)) (hw _)) (hw _)) (hw _)) (hw _)) (hw _)) (hw _)) (hw _)) (hw _)) (hw _)) (hw _)) (hw _)

/-- **Answer to Størmer's question at `n = 4`, with membership.** In addition to
`stormer_question_n4`: `p` lies in every reversible real subspace of matrices containing
`s 0, …, s 7`, hence in the reversible Jordan algebra `A₈` containing `V₈`. -/
theorem stormer_question_n4_mem :
    (∀ j, (s j)ᵀ = s j ∧ s j * s j = 1) ∧
    (∀ i j, i ≠ j → s i * s j = -(s j * s i)) ∧
    (pᵀ = p ∧ p * p = p ∧ p.trace = 1 ∧ ∀ j, (p * s j).trace = 0) ∧
    (∀ A : Submodule ℝ (Matrix ι ι ℝ), (∀ j, s j ∈ A) →
      (∀ l : List (Matrix ι ι ℝ), (∀ x ∈ l, x ∈ A) → l.prod + l.reverse.prod ∈ A) → p ∈ A) :=
  ⟨stormer_question_n4.1, stormer_question_n4.2.1, stormer_question_n4.2.2,
    fun A hs hrev => p_mem_of_reversible A hs hrev⟩

end SpinN4
