import Mathlib

section part_DM1

open Matrix MvPolynomial

namespace DMR

/-- Polynomial ring in the `d × 3` entries of `φ`. -/
abbrev R (d : ℕ) := MvPolynomial (Fin d × Fin 3) ℚ
/-- `F(φ)`: the field `ℚ` with `3d` independent transcendentals adjoined. -/
abbrev K (d : ℕ) := FractionRing (R d)

/-- The generic `d × 3` matrix `φ` with independent transcendental entries. -/
noncomputable def phi (d : ℕ) : Matrix (Fin d) (Fin 3) (K d) :=
  fun i j => algebraMap (R d) (K d) (X (i, j))

/-- The vector `v ⊗ φ(v) ∈ F(φ)^3 ⊗ F(φ)^d` of Definition 2.3, for `v ∈ ℚ³`. -/
noncomputable def rigVec (d : ℕ) (v : Fin 3 → ℚ) : Fin 3 × Fin d → K d :=
  fun p => algebraMap ℚ (K d) (v p.1) * ∑ j, phi d p.2 j * algebraMap ℚ (K d) (v j)

/-- Six points on the conic `y² = xz`. -/
def E1 : Fin 6 → Fin 3 → ℚ := fun t => ![1, (t : ℚ), (t : ℚ) ^ 2]
/-- Six points in general position, not on a conic. -/
def E2 : Fin 6 → Fin 3 → ℚ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, 2, 3], ![1, 3, 7]]

def E1z : Fin 6 → Fin 3 → ℤ := fun t => ![1, (t : ℤ), (t : ℤ) ^ 2]
def E2z : Fin 6 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, 2, 3], ![1, 3, 7]]

def det3 (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

lemma E1z_det : ∀ i j k : Fin 6, i ≠ j → j ≠ k → i ≠ k → det3 (E1z i) (E1z j) (E1z k) ≠ 0 := by
  decide
lemma E2z_det : ∀ i j k : Fin 6, i ≠ j → j ≠ k → i ≠ k → det3 (E2z i) (E2z j) (E2z k) ≠ 0 := by
  decide

lemma triple_indep (E : Fin 6 → Fin 3 → ℚ) (Ez : Fin 6 → Fin 3 → ℤ)
    (hE : ∀ t a, E t a = (Ez t a : ℚ))
    (hdet : ∀ i j k : Fin 6, i ≠ j → j ≠ k → i ≠ k → det3 (Ez i) (Ez j) (Ez k) ≠ 0)
    (i j k : Fin 6) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    LinearIndependent ℚ ![E i, E j, E k] := by
  have h := hdet i j k hij hjk hik
  have hM : (Matrix.of ![E i, E j, E k]).det ≠ 0 := by
    have key : (Matrix.of ![E i, E j, E k]).det = ((det3 (Ez i) (Ez j) (Ez k) : ℤ) : ℚ) := by
      rw [Matrix.det_fin_three]; simp [det3, hE]; ring
    rw [key]; exact_mod_cast h
  have := Matrix.linearIndependent_rows_of_det_ne_zero hM
  convert this using 1
  ext t a; fin_cases t <;> rfl

end DMR
end part_DM1

section part_DM2

open Matrix MvPolynomial

namespace DMR

variable {d : ℕ}

/-- The conic points are dependent in `R_d` for every `d`: the alternating binomial
coefficients kill every polynomial of degree `≤ 4` in `t`. -/
theorem conic_dependent (d : ℕ) : ¬ LinearIndependent (K d) (fun t => rigVec d (E1 t)) := by
  intro h
  rw [Fintype.linearIndependent_iff] at h
  have := h (fun t => algebraMap ℚ (K d) (![1, -5, 10, -10, 5, -1] t)) (by
    ext ⟨a, i⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, rigVec, E1,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    fin_cases a <;> simp <;> ring) 0
  simp at this

/-- The six coordinates `(a, i)` with `a ≤ i ≤ 2` (they need `d ≥ 3`). -/
def coords (hd : 3 ≤ d) : Fin 6 → Fin 3 × Fin d :=
  ![(0, ⟨0, by omega⟩), (0, ⟨1, by omega⟩), (0, ⟨2, by omega⟩), (1, ⟨1, by omega⟩),
    (1, ⟨2, by omega⟩), (2, ⟨2, by omega⟩)]

/-- The `6 × 6` minor over the polynomial ring. -/
noncomputable def minorR (hd : 3 ≤ d) : Matrix (Fin 6) (Fin 6) (R d) := fun t c =>
  C (E2 t (coords hd c).1) * ∑ j, X ((coords hd c).2, j) * C (E2 t j)

def minorQ : Matrix (Fin 6) (Fin 6) ℚ := fun t c =>
  E2 t (![0, 0, 0, 1, 1, 2] c) * E2 t (![0, 1, 2, 1, 2, 2] c)

def invQ : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0; -5, 4, -21, 21/2, -7, 3/2; 5, -6, 29, -12, 9, -2; 0, 1, 0, 0, 0, 0;
    -1, 1, -9, 5/2, -2, 1/2; 0, 0, 1, 0, 0, 0]

lemma minorQ_det : minorQ.det ≠ 0 := by
  have h : minorQ * invQ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [minorQ, invQ, E2, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- Evaluation at `φ = (I₃ | 0)ᵀ`. -/
noncomputable def ev (d : ℕ) : R d →+* ℚ :=
  MvPolynomial.eval fun p : Fin d × Fin 3 => if p.1.val = p.2.val then (1 : ℚ) else 0

lemma ev_minor (hd : 3 ≤ d) : (ev d).mapMatrix (minorR hd) = minorQ := by
  ext t c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, minorR, ev, map_mul, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Fin.sum_univ_three]
  fin_cases c <;> simp [coords, minorQ]

lemma minorR_det (hd : 3 ≤ d) : (minorR hd).det ≠ 0 := by
  intro h
  have := congrArg (ev d) h
  rw [RingHom.map_det, ev_minor, map_zero] at this
  exact minorQ_det this

lemma alg_C (q : ℚ) : algebraMap (R d) (K d) (C q) = algebraMap ℚ (K d) q := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-- The general points are independent in `R_d` for every `d ≥ 3`. -/
theorem general_independent (hd : 3 ≤ d) :
    LinearIndependent (K d) (fun t => rigVec d (E2 t)) := by
  set MK : Matrix (Fin 6) (Fin 6) (K d) := (algebraMap (R d) (K d)).mapMatrix (minorR hd)
  have hdet : MK.det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h
    apply minorR_det hd
    exact (IsFractionRing.injective (R d) (K d)) (by rw [h, map_zero])
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  apply LinearIndependent.of_comp (LinearMap.funLeft (K d) (K d) (coords hd))
  convert hrows using 1
  ext t c
  simp only [Function.comp, LinearMap.funLeft_apply, rigVec, MK, Matrix.row,
    RingHom.mapMatrix_apply, Matrix.map_apply, minorR, map_mul, map_sum, alg_C, phi]

end DMR
end part_DM2

section part_DM3

namespace DMR

lemma E1_eq : ∀ t a, E1 t a = (E1z t a : ℚ) := by
  intro t a; fin_cases t <;> fin_cases a <;> simp [E1, E1z] <;> norm_num
lemma E2_eq : ∀ t a, E2 t a = (E2z t a : ℚ) := by
  intro t a; fin_cases t <;> fin_cases a <;> simp [E2, E2z]

/-- **Answer to Develin–Martin–Reiner, Question 8.2 (= Problem 4): no.** For every `d ≥ 3`,
the vectors `E1` (six points on a conic) and `E2` represent the same matroid `U_{3,6}` over `ℚ`
(every three of them are linearly independent, in `ℚ³`), but the whole ground set is dependent
in the `d`-rigidity matroid of the first representation and independent in that of the
second. Here the `d`-rigidity matroid is the matroid of the vectors `v_i ⊗ φ(v_i)` over
`ℚ(φ)`, `φ` a `d × 3` matrix of independent transcendentals (Definition 2.3). -/
theorem question_8_2 (d : ℕ) (hd : 3 ≤ d) :
    (∀ i j k : Fin 6, i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℚ ![E1 i, E1 j, E1 k]) ∧
    (∀ i j k : Fin 6, i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℚ ![E2 i, E2 j, E2 k]) ∧
    ¬ LinearIndependent (K d) (fun t => rigVec d (E1 t)) ∧
    LinearIndependent (K d) (fun t => rigVec d (E2 t)) :=
  ⟨triple_indep E1 E1z E1_eq E1z_det, triple_indep E2 E2z E2_eq E2z_det,
    conic_dependent d, general_independent hd⟩

end DMR
end part_DM3

#print axioms DMR.question_8_2
