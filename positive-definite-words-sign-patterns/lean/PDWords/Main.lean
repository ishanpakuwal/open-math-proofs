import Mathlib

/-!
# Generalized words in two positive definite matrices

A question of Hillar, Johnson and Spitkovsky, *Positive eigenvalues and two-letter generalized
words* (Electron. J. Linear Algebra 9 (2002), arXiv math/0504573).
-/

open Matrix Filter Topology
open scoped ComplexOrder

namespace GW

/-- The real power `A ^ a` of a positive definite matrix (functional calculus). -/
noncomputable def pw {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (a : ℝ) :
    Matrix n n ℂ := cfc (fun x : ℝ => x ^ a) A

/-- The generalized word `A^α₁ B^β₁ ⋯ A^α_N B^β_N`. -/
noncomputable def word {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (w : List (ℝ × ℝ)) : Matrix n n ℂ := (w.map fun p => pw A p.1 * pw B p.2).prod

/-- `w` is `n`-good: the word has only positive eigenvalues for all positive definite `A, B`
of size `n`. -/
def Good (n : ℕ) (w : List (ℝ × ℝ)) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) ℂ, A.PosDef → B.PosDef → ∀ μ ∈ spectrum ℂ (word A B w), 0 < μ

section pw
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

lemma spec_pos (hA : A.PosDef) {x : ℝ} (hx : x ∈ spectrum ℝ A) : 0 < x := by
  rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_pos i

lemma cont (hA : A.PosDef) (a : ℝ) : ContinuousOn (fun x : ℝ => x ^ a) (spectrum ℝ A) :=
  fun x hx => (Real.continuousAt_rpow_const x a (Or.inl (spec_pos hA hx).ne')).continuousWithinAt

lemma pw_add (hA : A.PosDef) (a b : ℝ) : pw A (a + b) = pw A a * pw A b := by
  unfold pw
  rw [← cfc_mul _ _ A (cont hA a) (cont hA b)]
  exact cfc_congr fun x hx => Real.rpow_add (spec_pos hA hx) a b

lemma pw_zero (hA : A.PosDef) : pw A 0 = 1 := by
  have h : IsSelfAdjoint A := hA.1
  unfold pw
  simp only [Real.rpow_zero]
  exact cfc_const_one ℝ A

lemma pw_herm (a : ℝ) : (pw A a).IsHermitian := by
  exact cfc_predicate (R := ℝ) (p := IsSelfAdjoint) _ A

lemma pw_isUnit (hA : A.PosDef) (a : ℝ) : IsUnit (pw A a) := by
  refine IsUnit.of_mul_eq_one (pw A (-a)) ?_
  rw [← pw_add hA, add_neg_cancel, pw_zero hA]

lemma pw_posDef (hA : A.PosDef) (a : ℝ) : (pw A a).PosDef := by
  have h : pw A a = (pw A (a / 2))ᴴ * pw A (a / 2) := by
    rw [(pw_herm _).eq, ← pw_add hA, add_halves]
  have hs : (pw A a).PosSemidef := h ▸ posSemidef_conjTranspose_mul_self _
  exact hs.posDef_iff_isUnit.2 (pw_isUnit hA a)

lemma congr_posDef {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) : (P * Q * P).PosDef := by
  have h := hQ.conjTranspose_mul_mul_same (B := P) (mulVec_injective_of_isUnit hP.isUnit)
  rwa [hP.1.eq] at h

/-- The eigenvalues of a product of two positive definite matrices are positive. -/
lemma prod_spec {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (P * Q)) : 0 < μ := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 : (P * Q) *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
  have h0 : v ≠ 0 := hv.2
  have hw : Q *ᵥ v ≠ 0 := fun h => h0 (mulVec_injective_of_isUnit hQ.isUnit (by simpa using h))
  have a1 := hQ.dotProduct_mulVec_pos h0
  have a2 := hP.dotProduct_mulVec_pos hw
  have h3 : star (Q *ᵥ v) ⬝ᵥ (P *ᵥ (Q *ᵥ v)) = μ * (star v ⬝ᵥ (Q *ᵥ v)) := by
    rw [mulVec_mulVec, h1, dotProduct_smul, smul_eq_mul, star_mulVec, hQ.1.eq, ← dotProduct_mulVec]
  rw [h3] at a2
  exact (pos_iff_pos_of_mul_pos a2).2 a1

end pw

/-- `(a, -b, a, c, -d, c)` is `n`-good for every `n`: the word is a product of two positive
definite matrices. -/
theorem good_six (n : ℕ) (a b c d : ℝ) : Good n [(a, -b), (a, c), (-d, c)] := by
  intro A B hA hB μ hμ
  have h : word A B [(a, -b), (a, c), (-d, c)]
      = (pw A a * pw B (-b) * pw A a) * (pw B c * pw A (-d) * pw B c) := by
    simp [word, mul_assoc]
  rw [h] at hμ
  exact prod_spec (congr_posDef (pw_posDef hA a) (pw_posDef hB _))
    (congr_posDef (pw_posDef hB c) (pw_posDef hA _)) hμ


/-! ### Exponents of one sign -/

lemma affine {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosDef) (a : ℝ) :
    ∃ p q : ℝ, pw A a = p • (1 : Matrix (Fin 2) (Fin 2) ℂ) + q • A ∧
      (0 ≤ a → 0 ≤ q) ∧ (a ≤ 0 → q ≤ 0) := by
  have hsa : IsSelfAdjoint A := hA.1
  set l := hA.1.eigenvalues with hl
  have h0 : 0 < l 0 := hA.eigenvalues_pos 0
  have h1 : 0 < l 1 := hA.eigenvalues_pos 1
  have key : ∀ p q : ℝ, l 0 ^ a = p + q * l 0 → l 1 ^ a = p + q * l 1 →
      pw A a = p • (1 : Matrix (Fin 2) (Fin 2) ℂ) + q • A := by
    intro p q e0 e1
    have e : cfc (fun x : ℝ => p + q * x) A = p • (1 : Matrix (Fin 2) (Fin 2) ℂ) + q • A := by
      rw [cfc_add (a := A) (fun _ => p) (fun x => q * x), cfc_const p A, cfc_const_mul_id q A,
        Algebra.algebraMap_eq_smul_one]
    rw [← e]
    refine cfc_congr fun x hx => ?_
    rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · exact e0
    · exact e1
  rcases eq_or_ne (l 0) (l 1) with h | h
  · exact ⟨l 0 ^ a, 0, key _ _ (by simp) (by simp [h]), fun _ => le_rfl, fun _ => le_rfl⟩
  · have hd : l 0 - l 1 ≠ 0 := sub_ne_zero.2 h
    refine ⟨l 0 ^ a - (l 0 ^ a - l 1 ^ a) / (l 0 - l 1) * l 0, (l 0 ^ a - l 1 ^ a) / (l 0 - l 1),
      key _ _ (by ring) (by field_simp; ring), fun ha => ?_, fun ha => ?_⟩
    · rcases lt_or_gt_of_ne h with h' | h'
      · exact div_nonneg_of_nonpos (sub_nonpos.2 (Real.rpow_le_rpow h0.le h'.le ha))
          (sub_nonpos.2 h'.le)
      · exact div_nonneg (sub_nonneg.2 (Real.rpow_le_rpow h1.le h'.le ha)) (sub_nonneg.2 h'.le)
    · rcases lt_or_gt_of_ne h with h' | h'
      · exact div_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos h0 h'.le ha)) (sub_nonpos.2 h'.le)
      · exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (Real.rpow_le_rpow_of_nonpos h1 h'.le ha)) (sub_nonneg.2 h'.le)

/-- Matrices with nonnegative diagonal whose off-diagonal entries are nonnegative multiples of
`b` and `star b`. -/
def Cone (b : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ s s' r r' : ℝ, 0 ≤ s ∧ 0 ≤ s' ∧ 0 ≤ r ∧ 0 ≤ r' ∧
    M = !![(s : ℂ), r * b; r' * star b, s']

lemma Cone.mul {b : ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : Cone b M) (hN : Cone b N) :
    Cone b (M * N) := by
  obtain ⟨s, s', r, r', h1, h2, h3, h4, rfl⟩ := hM
  obtain ⟨t, t', q, q', k1, k2, k3, k4, rfl⟩ := hN
  have hb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨s * t + r * q' * ‖b‖ ^ 2, r' * q * ‖b‖ ^ 2 + s' * t', s * q + r * t', r' * t + s' * q',
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have := hb; simp at this; linear_combination (r * q' : ℂ) * this
  · ring
  · ring
  · have := hb; simp at this; linear_combination (r' * q : ℂ) * this

lemma Cone.one (b : ℂ) : Cone b 1 :=
  ⟨1, 1, 0, 0, by simp, by simp, le_rfl, le_rfl, by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

lemma cone_spec {b : ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Cone b M) (hd : 0 < M.det)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) : 0 < μ := by
  obtain ⟨s, s', r, r', h1, h2, h3, h4, rfl⟩ := hM
  have hb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hq : (μ - s) * (μ - s') = ((r * r' * ‖b‖ ^ 2 : ℝ) : ℂ) := by
    have := Matrix.mem_spectrum_iff_isRoot_charpoly.1 hμ
    rw [Matrix.charpoly_fin_two, Polynomial.IsRoot.def] at this
    simp [Matrix.trace_fin_two, Matrix.det_fin_two] at this hb ⊢
    linear_combination this + (r * r' : ℂ) * hb
  have hd' : 0 < s * s' - r * r' * ‖b‖ ^ 2 := by
    have e : (!![(s : ℂ), r * b; r' * star b, s']).det = ((s * s' - r * r' * ‖b‖ ^ 2 : ℝ) : ℂ) := by
      simp [Matrix.det_fin_two] at hb ⊢
      linear_combination (r * r' : ℂ) * hb
    rw [e] at hd
    exact_mod_cast hd
  set k := r * r' * ‖b‖ ^ 2 with hk
  have hk0 : 0 ≤ k := by positivity
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] at hre him
  have hy : μ.im = 0 := by
    by_contra hy
    have : μ.re = (s + s') / 2 := by
      have : μ.im * (2 * μ.re - s - s') = 0 := by linear_combination him
      have := (mul_eq_zero.1 this).resolve_left hy
      linarith
    rw [this] at hre
    nlinarith [mul_self_pos.2 hy, sq_nonneg (s - s')]
  rw [Complex.pos_iff]
  refine ⟨?_, hy.symm⟩
  by_contra hx
  rw [not_lt] at hx
  rw [hy] at hre
  nlinarith [mul_nonneg (neg_nonneg.2 hx) h1, mul_nonneg (neg_nonneg.2 hx) h2, sq_nonneg μ.re]

lemma cone_of {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (U V : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ), V * U = 1 ∧ U * V = 1 ∧
      (∀ c a, Cone c (V * pw A a * U)) ∧ (∀ a, 0 ≤ a → Cone b (V * pw B a * U)) ∧
      (∀ a, a ≤ 0 → Cone (-b) (V * pw B a * U)) := by
  set U : Matrix (Fin 2) (Fin 2) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) with hU
  have e1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have e2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have hD : Uᴴ * A * U = diagonal (fun i => (hA.1.eigenvalues i : ℂ)) := by
    have h := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have h' : A = U * diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * Uᴴ := h
    calc Uᴴ * A * U = Uᴴ * (U * diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * Uᴴ) * U :=
          congrArg (fun X => Uᴴ * X * U) h'
      _ = (Uᴴ * U) * diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * (Uᴴ * U) := by
          simp only [mul_assoc]
      _ = _ := by rw [e1, one_mul, mul_one]
  have hpd : ∀ {P : Matrix (Fin 2) (Fin 2) ℂ}, P.PosDef → (Uᴴ * P * U).PosDef := fun hP =>
    hP.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ e2))
  have diag : ∀ {P : Matrix (Fin 2) (Fin 2) ℂ}, P.PosDef → ∀ i,
      ∃ s : ℝ, 0 ≤ s ∧ P i i = s := by
    intro P hP i
    have := hP.diag_pos (i := i)
    rw [Complex.pos_iff] at this
    exact ⟨(P i i).re, this.1.le, Complex.ext (by simp) (by simpa using this.2.symm)⟩
  have aff : ∀ (P : Matrix (Fin 2) (Fin 2) ℂ) (p q : ℝ),
      Uᴴ * (p • (1 : Matrix (Fin 2) (Fin 2) ℂ) + q • P) * U = p • 1 + q • (Uᴴ * P * U) := by
    intro P p q
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, e1, mul_smul_comm,
      smul_mul_assoc]
  have hherm : (Uᴴ * B * U) 1 0 = star ((Uᴴ * B * U) 0 1) := by
    have := (hpd hB).1.apply 1 0
    exact this.symm
  refine ⟨U, Uᴴ, (Uᴴ * B * U) 0 1, e1, e2, fun c a => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨s, h1, h2⟩ := diag (hpd (pw_posDef hA a)) 0
    obtain ⟨s', h3, h4⟩ := diag (hpd (pw_posDef hA a)) 1
    refine ⟨s, s', 0, 0, h1, h3, le_rfl, le_rfl, ?_⟩
    obtain ⟨p, q, h, -⟩ := affine hA a
    have o1 : (Uᴴ * pw A a * U) 0 1 = 0 := by rw [h, aff, hD]; simp
    have o2 : (Uᴴ * pw A a * U) 1 0 = 0 := by rw [h, aff, hD]; simp
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h2
    · simpa using o1
    · simpa using o2
    · simpa using h4
  · obtain ⟨s, h1, h2⟩ := diag (hpd (pw_posDef hB a)) 0
    obtain ⟨s', h3, h4⟩ := diag (hpd (pw_posDef hB a)) 1
    obtain ⟨p, q, h, hq, -⟩ := affine hB a
    refine ⟨s, s', q, q, h1, h3, hq ha, hq ha, ?_⟩
    have o1 : (Uᴴ * pw B a * U) 0 1 = q * (Uᴴ * B * U) 0 1 := by rw [h, aff]; simp
    have o2 : (Uᴴ * pw B a * U) 1 0 = q * star ((Uᴴ * B * U) 0 1) := by
      rw [h, aff, ← hherm]; simp
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h2
    · simpa using o1
    · simpa using o2
    · simpa using h4
  · obtain ⟨s, h1, h2⟩ := diag (hpd (pw_posDef hB a)) 0
    obtain ⟨s', h3, h4⟩ := diag (hpd (pw_posDef hB a)) 1
    obtain ⟨p, q, h, -, hq⟩ := affine hB a
    refine ⟨s, s', -q, -q, h1, h3, neg_nonneg.2 (hq ha), neg_nonneg.2 (hq ha), ?_⟩
    have o1 : (Uᴴ * pw B a * U) 0 1 = q * (Uᴴ * B * U) 0 1 := by rw [h, aff]; simp
    have o2 : (Uᴴ * pw B a * U) 1 0 = q * star ((Uᴴ * B * U) 0 1) := by
      rw [h, aff, ← hherm]; simp
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h2
    · simpa using o1
    · simpa using o2
    · simpa using h4

lemma good_of_cone {A B U V : Matrix (Fin 2) (Fin 2) ℂ} {b : ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (e1 : V * U = 1) (e2 : U * V = 1) (w : List (ℝ × ℝ))
    (h : ∀ p ∈ w, Cone b (V * pw A p.1 * U) ∧ Cone b (V * pw B p.2 * U)) :
    ∀ μ ∈ spectrum ℂ (word A B w), 0 < μ := by
  have hc : ∀ P Q : Matrix (Fin 2) (Fin 2) ℂ, V * (P * Q) * U = (V * P * U) * (V * Q * U) := by
    intro P Q
    calc V * (P * Q) * U = V * P * 1 * Q * U := by simp only [mul_assoc, one_mul]
      _ = _ := by rw [← e2]; simp only [mul_assoc]
  have main : Cone b (V * word A B w * U) ∧ 0 < (word A B w).det := by
    induction w with
    | nil => simp [word, e1, Cone.one]
    | cons p w ih =>
      obtain ⟨i1, i2⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      obtain ⟨h1, h2⟩ := h p List.mem_cons_self
      have e : word A B (p :: w) = pw A p.1 * pw B p.2 * word A B w := by simp [word]
      rw [e]
      refine ⟨?_, ?_⟩
      · rw [hc, hc]; exact (h1.mul h2).mul i1
      · rw [det_mul, det_mul]
        exact mul_pos (mul_pos (pw_posDef hA _).det_pos (pw_posDef hB _).det_pos) i2
  intro μ hμ
  refine cone_spec main.1 ?_ (μ := μ) ?_
  · rw [det_mul, det_mul, mul_comm V.det, mul_assoc, ← det_mul, e1, det_one, mul_one]
    exact main.2
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ ⊢
    rwa [Matrix.charpoly_mul_comm, ← mul_assoc, e2, one_mul]

/-- Theorem 3 of the paper: one sign for the `α`s or one sign for the `β`s is enough. -/
theorem good_of_const (w : List (ℝ × ℝ))
    (h : (∀ p ∈ w, 0 ≤ p.1) ∨ (∀ p ∈ w, p.1 ≤ 0) ∨ (∀ p ∈ w, 0 ≤ p.2) ∨ (∀ p ∈ w, p.2 ≤ 0)) :
    Good 2 w := by
  intro A B hA hB
  rcases h with h | h | h | h
  · obtain ⟨U, V, b, e1, e2, h1, h2, h3⟩ := cone_of hB hA
    exact good_of_cone hA hB e1 e2 w fun p hp => ⟨h2 _ (h p hp), h1 b _⟩
  · obtain ⟨U, V, b, e1, e2, h1, h2, h3⟩ := cone_of hB hA
    exact good_of_cone hA hB e1 e2 w fun p hp => ⟨h3 _ (h p hp), h1 (-b) _⟩
  · obtain ⟨U, V, b, e1, e2, h1, h2, h3⟩ := cone_of hA hB
    exact good_of_cone hA hB e1 e2 w fun p hp => ⟨h1 b _, h2 _ (h p hp)⟩
  · obtain ⟨U, V, b, e1, e2, h1, h2, h3⟩ := cone_of hA hB
    exact good_of_cone hA hB e1 e2 w fun p hp => ⟨h1 (-b) _, h3 _ (h p hp)⟩

/-! ### The angle map -/

/-- `exp (s J_c)`, where `J_c` is the reflection fixing the direction of angle `c`. -/
noncomputable def G (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh s + Real.sinh s * Real.cos (2 * c), Real.sinh s * Real.sin (2 * c);
     Real.sinh s * Real.sin (2 * c), Real.cosh s - Real.sinh s * Real.cos (2 * c)]

noncomputable def u (φ : ℝ) : Fin 2 → ℝ := ![Real.cos φ, Real.sin φ]

noncomputable def D (c s φ : ℝ) : ℝ := Real.cosh s + Real.sinh s * Real.cos (2 * (φ - c))
noncomputable def S (c s φ : ℝ) : ℝ := Real.sinh s * Real.sin (2 * (φ - c))

/-- The action of `G c s` on angles, lifted to the line. -/
noncomputable def st (c s φ : ℝ) : ℝ := φ - Real.arctan (S c s φ / D c s φ)

lemma D_pos (c s φ : ℝ) : 0 < D c s φ := by
  unfold D
  have h1 : |Real.sinh s| < Real.cosh s := by
    rw [abs_lt]
    constructor
    · have := Real.sinh_lt_cosh (-s); simp at this; linarith
    · exact Real.sinh_lt_cosh s
  have h2 := Real.abs_cos_le_one (2 * (φ - c))
  have h3 : |Real.sinh s * Real.cos (2 * (φ - c))| ≤ |Real.sinh s| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
  have := neg_abs_le (Real.sinh s * Real.cos (2 * (φ - c)))
  linarith

lemma st_cont' {X : Type*} [TopologicalSpace X] (c : ℝ) {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => st c (f x) (g x) := by
  have h0 : Continuous fun x => 2 * (g x - c) := continuous_const.mul (hg.sub continuous_const)
  have h1 : Continuous fun x => S c (f x) (g x) :=
    (Real.continuous_sinh.comp hf).mul (Real.continuous_sin.comp h0)
  have h2 : Continuous fun x => D c (f x) (g x) :=
    (Real.continuous_cosh.comp hf).add
      ((Real.continuous_sinh.comp hf).mul (Real.continuous_cos.comp h0))
  exact hg.sub (Real.continuous_arctan.comp (h1.div h2 fun x => (D_pos _ _ _).ne'))

lemma st_zero (c φ : ℝ) : st c 0 φ = φ := by simp [st, S]

lemma G_u (c s φ : ℝ) : ∃ r : ℝ, 0 < r ∧ G c s *ᵥ u φ = r • u (st c s φ) := by
  have hD := D_pos c s φ
  set d := D c s φ with hd
  set e := S c s φ with he
  have hr : 0 < √(1 + (e / d) ^ 2) := by positivity
  refine ⟨d * √(1 + (e / d) ^ 2), by positivity, ?_⟩
  have c1 : d * √(1 + (e / d) ^ 2) * Real.cos (Real.arctan (e / d)) = d := by
    rw [Real.cos_arctan]; field_simp
  have c2 : d * √(1 + (e / d) ^ 2) * Real.sin (Real.arctan (e / d)) = e := by
    rw [Real.sin_arctan]; field_simp
  have t1 : Real.cos (2 * c) = Real.cos φ * Real.cos (2 * (φ - c) - φ)
      + Real.sin φ * Real.sin (2 * (φ - c) - φ) := by
    rw [← Real.cos_sub]; congr 1; ring
  have t2 : Real.sin (2 * c) = Real.sin φ * Real.cos (2 * (φ - c) - φ)
      - Real.cos φ * Real.sin (2 * (φ - c) - φ) := by
    rw [← Real.sin_sub]; congr 1; ring
  have p := Real.sin_sq_add_cos_sq φ
  ext i
  fin_cases i
  · simp only [G, u, st, mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.cons_val_fin_one, ← hd, ← he]
    rw [Real.cos_sub]
    have : d * √(1 + (e / d) ^ 2) * (Real.cos φ * Real.cos (Real.arctan (e / d))
        + Real.sin φ * Real.sin (Real.arctan (e / d))) = Real.cos φ * d + Real.sin φ * e := by
      linear_combination Real.cos φ * c1 + Real.sin φ * c2
    rw [this, hd, he, D, S, t1, t2, Real.cos_sub, Real.sin_sub]
    linear_combination (Real.sinh s * (Real.cos (2 * (φ - c)) * Real.cos φ
      + Real.sin (2 * (φ - c)) * Real.sin φ)) * p
  · simp only [G, u, st, mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.cons_val_fin_one, ← hd, ← he]
    rw [Real.sin_sub]
    have : d * √(1 + (e / d) ^ 2) * (Real.sin φ * Real.cos (Real.arctan (e / d))
        - Real.cos φ * Real.sin (Real.arctan (e / d))) = Real.sin φ * d - Real.cos φ * e := by
      linear_combination Real.sin φ * c1 - Real.cos φ * c2
    rw [this, hd, he, D, S, t1, t2, Real.cos_sub, Real.sin_sub]
    linear_combination (Real.sinh s * (Real.sin φ * Real.cos (2 * (φ - c))
      - Real.cos φ * Real.sin (2 * (φ - c)))) * p

lemma st_shift (c s φ : ℝ) (n : ℤ) : st (c + n * Real.pi) s φ = st c s φ := by
  have : 2 * (φ - (c + n * Real.pi)) = 2 * (φ - c) - n * (2 * Real.pi) := by ring
  unfold st S D
  rw [this, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

lemma st_neg (c s φ : ℝ) : st (c + Real.pi / 2) (-s) φ = st c s φ := by
  have : 2 * (φ - (c + Real.pi / 2)) = 2 * (φ - c) - Real.pi := by ring
  unfold st S D
  rw [this, Real.cos_sub_pi, Real.sin_sub_pi, Real.sinh_neg, Real.cosh_neg]
  ring_nf

/-- Strong letters push every angle near `q` to `q`. -/
lemma st_tendsto {q e L : ℝ} (he : 0 < e) {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 L))
    (hL : |L - q| < Real.pi / 2) : Tendsto (fun x => st q (x * e) (f x)) atTop (𝓝 q) := by
  have hT : Tendsto (fun x : ℝ => Real.tanh (x * e)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => x * e) atTop atTop := tendsto_id.atTop_mul_const he
    have h2 : Tendsto (fun x : ℝ => Real.exp (-(2 * (x * e)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (h1.const_mul_atTop two_pos)
    have h3 : Tendsto (fun x : ℝ => (1 - Real.exp (-(2 * (x * e)))) /
        (1 + Real.exp (-(2 * (x * e))))) atTop (𝓝 ((1 - 0) / (1 + 0))) :=
      (tendsto_const_nhds.sub h2).div (tendsto_const_nhds.add h2) (by norm_num)
    simp only [sub_zero, add_zero, div_one] at h3
    refine h3.congr fun x => ?_
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have : Real.exp (-(2 * (x * e))) = Real.exp (-(x * e)) * Real.exp (-(x * e)) := by
      rw [← Real.exp_add]; ring_nf
    have k : Real.exp (x * e) * Real.exp (-(x * e)) = 1 := by rw [← Real.exp_add]; simp
    have p1 := Real.exp_pos (x * e)
    have p2 := Real.exp_pos (-(x * e))
    rw [this, div_div_div_cancel_right₀ (by norm_num), div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 * Real.exp (-(x * e))) * k
  rw [abs_lt] at hL
  have hc : 0 < Real.cos (L - q) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hL.2⟩
  have hcos : 1 + 1 * Real.cos (2 * (L - q)) = 2 * Real.cos (L - q) ^ 2 := by
    rw [Real.cos_two_mul]; ring
  have hlim : Tendsto (fun x => f x - Real.arctan (Real.tanh (x * e) * Real.sin (2 * (f x - q)) /
      (1 + Real.tanh (x * e) * Real.cos (2 * (f x - q))))) atTop
      (𝓝 (L - Real.arctan (1 * Real.sin (2 * (L - q)) / (1 + 1 * Real.cos (2 * (L - q)))))) := by
    have g : Tendsto (fun x => 2 * (f x - q)) atTop (𝓝 (2 * (L - q))) :=
      (hf.sub_const q).const_mul 2
    refine hf.sub ((Real.continuous_arctan.tendsto _).comp (Tendsto.div ?_ ?_ ?_))
    · exact hT.mul ((Real.continuous_sin.tendsto _).comp g)
    · exact tendsto_const_nhds.add (hT.mul ((Real.continuous_cos.tendsto _).comp g))
    · rw [hcos]; positivity
  have e1 : 1 * Real.sin (2 * (L - q)) / (1 + 1 * Real.cos (2 * (L - q))) = Real.tan (L - q) := by
    rw [hcos, Real.sin_two_mul, Real.tan_eq_sin_div_cos]; field_simp
  rw [e1, Real.arctan_tan (by linarith) hL.2, sub_sub_cancel] at hlim
  refine hlim.congr fun x => ?_
  unfold st S D
  congr 2
  rw [Real.tanh_eq_sinh_div_cosh]
  have := Real.cosh_pos (x * e)
  field_simp

/-- The angle map of a product of letters `(c, s)`. -/
noncomputable def F : List (ℝ × ℝ) → ℝ → ℝ
  | [], φ => φ
  | p :: l, φ => st p.1 p.2 (F l φ)

lemma F_u (l : List (ℝ × ℝ)) (φ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ (l.map fun p => G p.1 p.2).prod *ᵥ u φ = r • u (F l φ) := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp [F]⟩
  | cons p l ih =>
    obtain ⟨r, hr, h⟩ := ih
    obtain ⟨r', hr', h'⟩ := G_u p.1 p.2 (F l φ)
    refine ⟨r * r', by positivity, ?_⟩
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, h, mulVec_smul, h', smul_smul]
    rfl

/-- The letters of the word `w` for `A = G 0 x`, `B = G (π/4) x`. -/
noncomputable def flat (x : ℝ) (w : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  w.flatMap fun p => [(0, x * p.1), (Real.pi / 4, x * p.2)]

lemma flat_cons (x : ℝ) (p : ℝ × ℝ) (w : List (ℝ × ℝ)) :
    flat x (p :: w) = (0, x * p.1) :: (Real.pi / 4, x * p.2) :: flat x w := rfl

lemma F_flat_cont (w : List (ℝ × ℝ)) (φ : ℝ) : Continuous fun x => F (flat x w) φ := by
  induction w with
  | nil => exact continuous_const
  | cons p w ih =>
    simp only [flat_cons, F]
    exact st_cont' _ (continuous_mul_const _) (st_cont' _ (continuous_mul_const _) ih)

lemma F_flat_zero (w : List (ℝ × ℝ)) (φ : ℝ) : F (flat 0 w) φ = φ := by
  induction w with
  | nil => rfl
  | cons p w ih => simp [flat_cons, F, ih, st_zero]

lemma u_pi (φ : ℝ) : u (φ + Real.pi) = -u φ ∧ u (φ - Real.pi) = -u φ := by
  constructor <;> · ext i; fin_cases i <;> simp [u, Real.cos_sub_pi, Real.sin_sub_pi]

/-- If the direction of angle `φ` is turned by more than a half turn, then for some smaller
`x` the word has a negative eigenvalue. -/
lemma neg_eig (w : List (ℝ × ℝ)) (φ X : ℝ) (h : Real.pi < |F (flat X w) φ - φ|) :
    ∃ x r : ℝ, 0 < r ∧
      ((flat x w).map fun p => G p.1 p.2).prod *ᵥ u φ = (-r) • u φ := by
  have key : ∃ x, F (flat x w) φ = φ + Real.pi ∨ F (flat x w) φ = φ - Real.pi := by
    have c := (F_flat_cont w φ).continuousOn (s := Set.uIcc 0 X)
    have iv := intermediate_value_uIcc c
    rw [F_flat_zero] at iv
    have hp := Real.pi_pos
    rcases lt_abs.1 h with h | h
    · obtain ⟨x, -, hx⟩ := iv (show φ + Real.pi ∈ _ from by
        rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith)
      exact ⟨x, Or.inl hx⟩
    · obtain ⟨x, -, hx⟩ := iv (show φ - Real.pi ∈ _ from by
        rw [Set.uIcc_of_ge (by linarith)]; constructor <;> linarith)
      exact ⟨x, Or.inr hx⟩
  obtain ⟨x, hx⟩ := key
  obtain ⟨r, hr, h⟩ := F_u (flat x w) φ
  refine ⟨x, r, hr, ?_⟩
  rw [h]
  rcases hx with hx | hx <;> rw [hx]
  · rw [(u_pi φ).1]; simp
  · rw [(u_pi φ).2]; simp

/-! ### The winding number -/

noncomputable def sg (x : ℝ) : ℤ := if 0 < x then 1 else -1

lemma sg_cases (x : ℝ) : sg x = 1 ∨ sg x = -1 := by unfold sg; split_ifs <;> simp

/-- Sign of the first `α`, or `s` for the empty list. -/
noncomputable def hd (s : ℤ) : List (ℝ × ℝ) → ℤ
  | [] => s
  | p :: _ => sg p.1

/-- Quarter-turn count, with `s` the sign of the `α` that follows the list. -/
noncomputable def turn (s : ℤ) : List (ℝ × ℝ) → ℤ
  | [] => 0
  | p :: l => turn s l + sg p.2 * (hd s l - sg p.1)

/-- The cyclic count `∑ sign β_j (sign α_{j+1} - sign α_j)`. -/
noncomputable def winding (w : List (ℝ × ℝ)) : ℤ := turn (hd 1 w) w

/-- One letter `c = 0` or `c = π/4` with exponent `e ≠ 0`, started near `k π/4`. -/
lemma letter {i : ℤ} {e L : ℝ} (he : e ≠ 0) {k : ℤ} (hk : (4 : ℤ) ∣ k - (i + 1 - sg e))
    {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 L)) (hL : |L - k * (Real.pi / 4)| < Real.pi / 2) :
    Tendsto (fun x => st (i * (Real.pi / 4)) (x * e) (f x)) atTop (𝓝 (k * (Real.pi / 4))) := by
  obtain ⟨n, hn⟩ := hk
  rcases lt_or_gt_of_ne he with h | h
  · have hs : sg e = -1 := by unfold sg; rw [ite_eq_right (not_lt.2 h.le)]
    have hk' : (k : ℝ) = i + 2 + 4 * n := by
      have : k = i + 2 + 4 * n := by rw [hs] at hn; linarith
      exact_mod_cast this
    have := st_tendsto (neg_pos.2 h) hf hL
    refine this.congr fun x => ?_
    rw [show (k : ℝ) * (Real.pi / 4) = (i * (Real.pi / 4) + Real.pi / 2) + n * Real.pi by
      rw [hk']; ring, st_shift, mul_neg, st_neg]
  · have hs : sg e = 1 := by unfold sg; rw [ite_eq_left h]
    have hk' : (k : ℝ) = i + 4 * n := by
      have : k = i + 4 * n := by rw [hs] at hn; linarith
      exact_mod_cast this
    have := st_tendsto h hf hL
    refine this.congr fun x => ?_
    rw [show (k : ℝ) * (Real.pi / 4) = i * (Real.pi / 4) + n * Real.pi by
      rw [hk']; ring, st_shift]

lemma limit {s k0 : ℤ} (hs : s = 1 ∨ s = -1) (h0 : (4 : ℤ) ∣ k0 - (1 - s)) {φ : ℝ}
    (hφ : |φ - k0 * (Real.pi / 4)| < Real.pi / 4) (w : List (ℝ × ℝ))
    (hw : ∀ p ∈ w, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∃ L, Tendsto (fun x => F (flat x w) φ) atTop (𝓝 L) ∧
      |L - ((k0 + turn s w : ℤ) : ℝ) * (Real.pi / 4)| < Real.pi / 4 ∧
      (4 : ℤ) ∣ (k0 + turn s w) - (1 - hd s w) ∧
      (w ≠ [] → L = ((k0 + turn s w : ℤ) : ℝ) * (Real.pi / 4)) := by
  have hp := Real.pi_pos
  induction w with
  | nil => exact ⟨φ, by simp [flat, F], by simpa [turn] using hφ, by simpa [turn, hd] using h0,
      fun h => absurd rfl h⟩
  | cons p w ih =>
    obtain ⟨L, h1, h2, h3, -⟩ := ih fun q hq => hw q (List.mem_cons_of_mem _ hq)
    obtain ⟨ha, hb⟩ := hw p List.mem_cons_self
    set k := k0 + turn s w with hk
    have hh : hd s w = 1 ∨ hd s w = -1 := by
      cases w with
      | nil => exact hs
      | cons q w => exact sg_cases _
    set σ := hd s w with hσ
    set k1 := k + sg p.2 * σ with hk1
    have hk2 : k0 + turn s (p :: w) = k1 - sg p.2 * sg p.1 := by
      simp only [turn, hk1, hk, ← hσ]; ring
    have bnd : ∀ m n : ℤ, (m - n = 1 ∨ m - n = -1) →
        |(m : ℝ) * (Real.pi / 4) - n * (Real.pi / 4)| = Real.pi / 4 := by
      intro m n h
      rw [← sub_mul, abs_mul, abs_of_pos (show 0 < Real.pi / 4 by positivity)]
      have : |(m : ℝ) - n| = 1 := by
        rcases h with h | h
        · have : (m : ℝ) - n = 1 := by exact_mod_cast h
          rw [this]; simp
        · have : (m : ℝ) - n = -1 := by exact_mod_cast h
          rw [this]; simp
      rw [this, one_mul]
    have s1 : Tendsto (fun x => st (Real.pi / 4) (x * p.2) (F (flat x w) φ)) atTop
        (𝓝 (k1 * (Real.pi / 4))) := by
      have := letter (i := 1) (k := k1) hb ?_ h1 ?_
      · simpa using this
      · rcases sg_cases p.2 with e | e <;> rcases hh with e' | e' <;>
          rw [hk1, e, e'] <;> rw [e'] at h3 <;> omega
      · have := bnd k k1 (by
          rcases sg_cases p.2 with e | e <;> rcases hh with e' | e' <;>
            rw [hk1, e, e'] <;> omega)
        calc |L - k1 * (Real.pi / 4)| ≤ |L - k * (Real.pi / 4)|
              + |(k : ℝ) * (Real.pi / 4) - k1 * (Real.pi / 4)| := abs_sub_le _ _ _
          _ < _ := by rw [this]; linarith
    have hd3 : (4 : ℤ) ∣ (k0 + turn s (p :: w)) - (1 - sg p.1) := by
      rw [hk2]
      rcases sg_cases p.2 with e | e <;> rcases hh with e' | e' <;>
        rcases sg_cases p.1 with e'' | e'' <;>
        rw [hk1, e, e', e''] <;> rw [e'] at h3 <;> omega
    have s2 : Tendsto (fun x => F (flat x (p :: w)) φ) atTop
        (𝓝 (((k0 + turn s (p :: w) : ℤ) : ℝ) * (Real.pi / 4))) := by
      simp only [flat_cons, F]
      have := letter (i := 0) (k := k0 + turn s (p :: w)) ha (by simpa using hd3) s1 ?_
      · simpa using this
      · have := bnd k1 (k0 + turn s (p :: w)) (by
          rw [hk2]
          rcases sg_cases p.2 with e | e <;> rcases sg_cases p.1 with e' | e' <;>
            rw [e, e'] <;> omega)
        rw [this]; linarith
    refine ⟨_, s2, ?_, hd3, fun _ => rfl⟩
    rw [sub_self, abs_zero]; positivity

/-- A nonzero winding number turns some direction by more than a half turn. -/
lemma far {w : List (ℝ × ℝ)} (hw : ∀ p ∈ w, p.1 ≠ 0 ∧ p.2 ≠ 0) (h : winding w ≠ 0) :
    ∃ φ X : ℝ, Real.pi < |F (flat X w) φ - φ| := by
  have hp := Real.pi_pos
  have hne : w ≠ [] := by rintro rfl; exact h rfl
  set s := hd 1 w with hs
  have hs1 : s = 1 ∨ s = -1 := by
    cases w with
    | nil => exact absurd rfl hne
    | cons q w => exact sg_cases _
  have hhd : hd s w = s := by
    cases w with
    | nil => exact absurd rfl hne
    | cons q w => rfl
  have go : ∀ δ : ℝ, |δ| < Real.pi / 4 → Real.pi < |(winding w : ℝ) * (Real.pi / 4) - δ| →
      ∃ φ X : ℝ, Real.pi < |F (flat X w) φ - φ| := by
    intro δ h1 h2
    obtain ⟨L, l1, -, -, l4⟩ := limit (k0 := 1 - s) hs1 (by simp)
      (φ := ((1 - s : ℤ) : ℝ) * (Real.pi / 4) + δ) (by simpa using h1) w hw
    have l5 := l4 hne
    refine ⟨((1 - s : ℤ) : ℝ) * (Real.pi / 4) + δ, ?_⟩
    have t : Tendsto (fun x => |F (flat x w) (((1 - s : ℤ) : ℝ) * (Real.pi / 4) + δ)
        - (((1 - s : ℤ) : ℝ) * (Real.pi / 4) + δ)|) atTop
        (𝓝 |(winding w : ℝ) * (Real.pi / 4) - δ|) := by
      have := (l1.sub_const (((1 - s : ℤ) : ℝ) * (Real.pi / 4) + δ)).abs
      convert this using 3
      rw [l5, winding]; push_cast; ring
    exact (t.eventually (lt_mem_nhds h2)).exists
  obtain ⟨L, -, -, l3, -⟩ := limit (k0 := 1 - s) hs1 (by simp)
      (φ := ((1 - s : ℤ) : ℝ) * (Real.pi / 4)) (by simp; positivity) w hw
  have h4 : (4 : ℤ) ∣ winding w := by
    rw [hhd] at l3
    have : (1 - s + turn s w) - (1 - s) = winding w := by rw [winding]; ring
    rwa [this] at l3
  obtain ⟨m, hm⟩ := h4
  have hm0 : m ≠ 0 := by rintro rfl; exact h (by rw [hm]; rfl)
  have hW : (winding w : ℝ) * (Real.pi / 4) = m * Real.pi := by rw [hm]; push_cast; ring
  rcases lt_or_gt_of_ne hm0 with h' | h'
  · refine go (Real.pi / 8) (by rw [abs_of_pos (by positivity)]; linarith) ?_
    have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h'
    rw [hW, lt_abs]; right; nlinarith
  · refine go (-(Real.pi / 8)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) ?_
    have : (1 : ℝ) ≤ m := by exact_mod_cast h'
    rw [hW, lt_abs]; left; nlinarith

/-! ### From angles to positive definite matrices -/

lemma G_mul (c s t : ℝ) : G c s * G c t = G c (s + t) := by
  have h := Real.sin_sq_add_cos_sq (2 * c)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add]
  · linear_combination (Real.sinh s * Real.sinh t) * h
  · ring
  · ring
  · linear_combination (Real.sinh s * Real.sinh t) * h

lemma G_zero (c : ℝ) : G c 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G]

lemma G_symm (c s : ℝ) : (G c s)ᵀ = G c s := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G]

/-- `G` as a complex matrix. -/
noncomputable def GC (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (G c s).map Complex.ofRealHom

lemma GC_mul (c s t : ℝ) : GC c s * GC c t = GC c (s + t) := by
  rw [GC, GC, ← Matrix.map_mul, G_mul]; rfl

lemma GC_zero (c : ℝ) : GC c 0 = 1 := by
  rw [GC, G_zero]; exact Matrix.map_one _ (map_zero _) (map_one _)

lemma GC_herm (c s : ℝ) : (GC c s)ᴴ = GC c s := by
  ext i j
  have := congrFun (congrFun (G_symm c s) i) j
  simp only [transpose_apply] at this
  simp [GC, conjTranspose_apply, this]

lemma GC_posDef (c s : ℝ) : (GC c s).PosDef := by
  have h : GC c s = (GC c (s / 2))ᴴ * GC c (s / 2) := by rw [GC_herm, GC_mul, add_halves]
  have hs : (GC c s).PosSemidef := h ▸ posSemidef_conjTranspose_mul_self _
  refine hs.posDef_iff_isUnit.2 (IsUnit.of_mul_eq_one (GC c (-s)) ?_)
  rw [GC_mul, add_neg_cancel, GC_zero]

lemma GC_affine (c s q : ℝ) (x : ℝ) (h : Real.sinh s = q * Real.sinh x) :
    GC c s = (Real.cosh s - q * Real.cosh x) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + q • GC c x := by
  have h' : Complex.sinh s = q * Complex.sinh x := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GC, G, h'] <;> ring

lemma GC_spec {c x l : ℝ} (hl : l ∈ spectrum ℝ (GC c x)) : l = Real.exp x ∨ l = Real.exp (-x) := by
  by_contra hcon
  rw [not_or] at hcon
  have k : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hp : (l - Real.exp x) * (l - Real.exp (-x)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 hcon.1) (sub_ne_zero.2 hcon.2)
  set p := (l - Real.exp x) * (l - Real.exp (-x)) with hpd
  have hp' : p = l ^ 2 - 2 * Real.cosh x * l + 1 := by
    rw [hpd, Real.cosh_eq]; linear_combination k
  have ch : GC c x * GC c x = (2 * Real.cosh x) • GC c x - 1 := by
    rw [GC_mul, GC_affine c (x + x) (2 * Real.cosh x) x (by rw [Real.sinh_add]; ring)]
    have : Real.cosh (x + x) - 2 * Real.cosh x * Real.cosh x = -1 := by
      rw [Real.cosh_add]; linear_combination -(Real.cosh_sq_sub_sinh_sq x)
    rw [this]; simp [sub_eq_neg_add]
  refine (spectrum.mem_iff.1 hl) ?_
  refine IsUnit.of_mul_eq_one (p⁻¹ • ((l - 2 * Real.cosh x) • 1 + GC c x)) ?_
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, sub_mul, mul_add, mul_add, ch]
  simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
  have : ((l - 2 * Real.cosh x) * l) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + l • GC c x
      - ((l - 2 * Real.cosh x) • GC c x + ((2 * Real.cosh x) • GC c x - 1))
      = p • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hp']; module
  rw [this, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- The powers of `GC c x` are the matrices `GC c (x a)`. -/
lemma pw_GC (c x a : ℝ) : pw (GC c x) a = GC c (x * a) := by
  have hsa : IsSelfAdjoint (GC c x) := GC_herm c x
  set q := Real.sinh (x * a) / Real.sinh x with hq
  have h : Real.sinh (x * a) = q * Real.sinh x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [hq, div_mul_cancel₀]; exact fun h => hx (Real.sinh_eq_zero.1 h)
  rw [GC_affine c (x * a) q x h]
  set p := Real.cosh (x * a) - q * Real.cosh x with hp
  have e : cfc (fun y : ℝ => p + q * y) (GC c x)
      = p • (1 : Matrix (Fin 2) (Fin 2) ℂ) + q • GC c x := by
    rw [cfc_add (a := GC c x) (fun _ => p) (fun y => q * y), cfc_const p (GC c x),
      cfc_const_mul_id q (GC c x), Algebra.algebraMap_eq_smul_one]
  rw [← e, pw]
  refine cfc_congr fun y hy => ?_
  have e1 : Real.exp (x * a) = Real.cosh (x * a) + Real.sinh (x * a) := (Real.cosh_add_sinh _).symm
  have e2 : Real.exp (-(x * a)) = Real.cosh (x * a) - Real.sinh (x * a) :=
    (Real.cosh_sub_sinh _).symm
  rcases GC_spec hy with rfl | rfl
  · change Real.exp x ^ a = p + q * Real.exp x
    rw [← Real.exp_mul, e1, ← Real.cosh_add_sinh x, hp]; linear_combination h
  · change Real.exp (-x) ^ a = p + q * Real.exp (-x)
    rw [← Real.exp_mul, neg_mul, e2, ← Real.cosh_sub_sinh x, hp]; linear_combination -h

lemma word_GC (x : ℝ) (w : List (ℝ × ℝ)) :
    word (GC 0 x) (GC (Real.pi / 4) x) w
      = ((flat x w).map fun p => G p.1 p.2).prod.map Complex.ofRealHom := by
  induction w with
  | nil => simp only [word, flat, List.map_nil, List.prod_nil, List.flatMap_nil]
           exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  | cons p w ih =>
    rw [flat_cons]
    simp only [List.map_cons, List.prod_cons, Matrix.map_mul, ← ih]
    simp only [word, List.map_cons, List.prod_cons, pw_GC, mul_assoc]
    rfl

/-- Turning a direction by more than a half turn shows that `w` is not `2`-good. -/
lemma not_good_of_far {w : List (ℝ × ℝ)} (h : ∃ φ X : ℝ, Real.pi < |F (flat X w) φ - φ|) :
    ¬ Good 2 w := by
  obtain ⟨φ, X, h⟩ := h
  obtain ⟨x, r, hr, e⟩ := neg_eig w φ X h
  intro hg
  have h0 : (fun i => ((u φ i : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have h1 : Real.cos φ = 0 := Complex.ofReal_eq_zero.1 (congrFun h0 0)
    have h2 : Real.sin φ = 0 := Complex.ofReal_eq_zero.1 (congrFun h0 1)
    have := Real.sin_sq_add_cos_sq φ
    rw [h1, h2] at this; norm_num at this
  have e' : word (GC 0 x) (GC (Real.pi / 4) x) w *ᵥ (fun i => ((u φ i : ℝ) : ℂ))
      = ((-r : ℝ) : ℂ) • (fun i => ((u φ i : ℝ) : ℂ)) := by
    rw [word_GC]
    funext i
    have := congrFun e i
    have h3 := congrArg (Complex.ofRealHom) this
    rw [RingHom.map_mulVec] at h3
    simpa using h3
  have hs : ((-r : ℝ) : ℂ) ∈ spectrum ℂ (word (GC 0 x) (GC (Real.pi / 4) x) w) := by
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (by simpa using e'), h0⟩)
  have := hg _ _ (GC_posDef 0 x) (GC_posDef _ x) _ hs
  have h4 : (0 : ℝ) < -r := by exact_mod_cast this
  linarith

/-- **Nonzero winding number**: the word is never `2`-good, whatever the exponents are. -/
theorem not_good_of_winding {w : List (ℝ × ℝ)} (hw : ∀ p ∈ w, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (h : winding w ≠ 0) : ¬ Good 2 w := not_good_of_far (far hw h)

/-! ### Sign patterns -/

/-- Two words have the same sign pattern. -/
def SameSigns (v w : List (ℝ × ℝ)) : Prop :=
  List.Forall₂ (fun p q => sg p.1 = sg q.1 ∧ sg p.2 = sg q.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0) v w

lemma sg_mul {η x : ℝ} (hη : 0 < η) : sg (η * x) = sg x := by
  unfold sg; simp only [mul_pos_iff_of_pos_left hη]

/-- Letters of `w` outside a chosen sublist can be made as weak as we like. -/
lemma family (w : List (ℝ × ℝ)) (hw : ∀ p ∈ w, p.1 ≠ 0 ∧ p.2 ≠ 0) (x : ℝ) :
    ∀ L : List (ℝ × ℝ), L.Sublist (flat 1 w) → ∃ W : ℝ → List (ℝ × ℝ),
      (∀ η, 0 < η → SameSigns (W η) w) ∧
      (∀ φ, Continuous fun η => F (flat x (W η)) φ) ∧
      ∀ φ, F (flat x (W 0)) φ = F (L.map fun p => (p.1, x * p.2)) φ := by
  induction w with
  | nil =>
    intro L hL
    have : L = [] := by simpa [flat] using hL
    subst this
    exact ⟨fun _ => [], fun _ _ => List.Forall₂.nil, fun _ => continuous_const, fun _ => rfl⟩
  | cons p w ih =>
    obtain ⟨ha, hb⟩ := hw p List.mem_cons_self
    have ih := ih fun q hq => hw q (List.mem_cons_of_mem _ hq)
    -- strength of a letter: `1` if chosen, `η` if not
    have step : ∀ (f g : ℝ → ℝ) (L : List (ℝ × ℝ)), L.Sublist (flat 1 w) →
        (∀ η, 0 < η → 0 < f η) → (∀ η, 0 < η → 0 < g η) → Continuous f → Continuous g →
        ∃ W : ℝ → List (ℝ × ℝ), (∀ η, 0 < η → SameSigns (W η) (p :: w)) ∧
          (∀ φ, Continuous fun η => F (flat x (W η)) φ) ∧
          ∀ φ, F (flat x (W 0)) φ = st 0 (x * (f 0 * p.1)) (st (Real.pi / 4) (x * (g 0 * p.2))
            (F (L.map fun p => (p.1, x * p.2)) φ)) := by
      intro f g L hL hf hg cf cg
      obtain ⟨W, h1, h2, h3⟩ := ih L hL
      refine ⟨fun η => (f η * p.1, g η * p.2) :: W η, fun η hη => ?_, fun φ => ?_, fun φ => ?_⟩
      · exact List.Forall₂.cons ⟨sg_mul (hf η hη), sg_mul (hg η hη),
          mul_ne_zero (hf η hη).ne' ha, mul_ne_zero (hg η hη).ne' hb⟩ (h1 η hη)
      · simp only [flat_cons, F]
        exact st_cont' _ (continuous_const.mul (cf.mul continuous_const))
          (st_cont' _ (continuous_const.mul (cg.mul continuous_const)) (h2 φ))
      · simp only [flat_cons, F, h3]
    intro L hL
    rw [flat_cons, one_mul, one_mul, List.sublist_cons_iff] at hL
    rcases hL with hL | ⟨L1, rfl, hL⟩ <;> rw [List.sublist_cons_iff] at hL <;>
      rcases hL with hL | ⟨L2, rfl, hL⟩
    · obtain ⟨W, h1, h2, h3⟩ := step id id L hL (fun _ h => h) (fun _ h => h) continuous_id
        continuous_id
      exact ⟨W, h1, h2, fun φ => by rw [h3]; simp [st_zero]⟩
    · obtain ⟨W, h1, h2, h3⟩ := step id 1 L2 hL (fun _ h => h) (fun _ _ => one_pos) continuous_id
        continuous_one
      exact ⟨W, h1, h2, fun φ => by rw [h3]; simp [st_zero, F]⟩
    · obtain ⟨W, h1, h2, h3⟩ := step 1 id L1 hL (fun _ _ => one_pos) (fun _ h => h) continuous_one
        continuous_id
      exact ⟨W, h1, h2, fun φ => by rw [h3]; simp [st_zero, F]⟩
    · obtain ⟨W, h1, h2, h3⟩ := step 1 1 L2 hL (fun _ _ => one_pos) (fun _ _ => one_pos)
        continuous_one continuous_one
      exact ⟨W, h1, h2, fun φ => by rw [h3]; simp [F]⟩

/-- An alternating choice of four letters gives a bad word with the same signs. -/
lemma bad_of_sublist {w : List (ℝ × ℝ)} (hw : ∀ p ∈ w, p.1 ≠ 0 ∧ p.2 ≠ 0) {a b a' b' : ℝ}
    (ha : sg a' = -sg a) (hb : sg b' = -sg b) (h0 : a ≠ 0 ∧ b ≠ 0) (h0' : a' ≠ 0 ∧ b' ≠ 0)
    (hL : (flat 1 [(a, b), (a', b')]).Sublist (flat 1 w)) :
    ∃ v, SameSigns v w ∧ ¬ Good 2 v := by
  have hwind : winding [(a, b), (a', b')] ≠ 0 := by
    simp only [winding, turn, hd, ha, hb]
    rcases sg_cases a with h | h <;> rcases sg_cases b with h' | h' <;> rw [h, h'] <;> decide
  obtain ⟨φ, X, h⟩ := far (w := [(a, b), (a', b')]) (by simp [h0, h0']) hwind
  obtain ⟨W, h1, h2, h3⟩ := family w hw X _ hL
  have e : (flat 1 [(a, b), (a', b')]).map (fun p => (p.1, X * p.2)) = flat X [(a, b), (a', b')] := by
    simp [flat]
  rw [← e, ← h3] at h
  have c : Continuous fun η => |F (flat X (W η)) φ - φ| := ((h2 φ).sub continuous_const).abs
  have ev : ∀ᶠ η in 𝓝[>] (0 : ℝ), Real.pi < |F (flat X (W η)) φ - φ| :=
    ((c.tendsto 0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, h4, h5⟩ := (ev.and self_mem_nhdsWithin).exists
  exact ⟨W η, h1 η h5, not_good_of_far ⟨φ, X, h4⟩⟩

lemma flat_append (x : ℝ) (v w : List (ℝ × ℝ)) : flat x (v ++ w) = flat x v ++ flat x w := by
  simp [flat]

lemma flat_sublist (x : ℝ) {v w : List (ℝ × ℝ)} (h : v.Sublist w) :
    (flat x v).Sublist (flat x w) := by
  induction h with
  | slnil => simp
  | cons a _ ih =>
    rw [flat_cons]; exact (ih.cons _).cons _
  | cons_cons a _ ih =>
    rw [flat_cons, flat_cons]; exact (ih.cons_cons _).cons_cons _

lemma sg_neg_of_ne {x y : ℝ} (h : sg x ≠ sg y) : sg x = -sg y := by
  rcases sg_cases x with h1 | h1 <;> rcases sg_cases y with h2 | h2 <;>
  first
    | exact absurd (h1.trans h2.symm) h
    | simp [h1, h2]

/-- **Mixed signs in both sequences**: some word with the same signs is not `2`-good. -/
theorem exists_bad {w : List (ℝ × ℝ)} (hw : ∀ p ∈ w, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hα : ∃ p ∈ w, ∃ q ∈ w, sg p.1 ≠ sg q.1) (hβ : ∃ p ∈ w, ∃ q ∈ w, sg p.2 ≠ sg q.2) :
    ∃ v, SameSigns v w ∧ ¬ Good 2 v := by
  cases w with
  | nil => simp at hα
  | cons r w =>
    -- the first `α` whose sign differs from that of the first one
    have : ∃ q ∈ r :: w, sg q.1 ≠ sg r.1 := by
      obtain ⟨p, hp, q, hq, h⟩ := hα
      by_contra hc
      push Not at hc
      exact h ((hc p hp).trans (hc q hq).symm)
    obtain ⟨q, hq, hqr⟩ := this
    have hq' : q ∈ w := by
      rcases List.mem_cons.1 hq with rfl | h
      · exact absurd rfl hqr
      · exact h
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hq'
    -- a `β` before `q` and a `β` after it with opposite signs
    have key : ∃ s ∈ r :: l1, ∃ t ∈ q :: l2, sg t.2 ≠ sg s.2 := by
      by_contra hc
      push Not at hc
      have e1 := hc r List.mem_cons_self
      have e2 : ∀ s ∈ r :: l1, sg s.2 = sg r.2 := fun s hs =>
        (hc s hs q List.mem_cons_self).symm.trans (e1 q List.mem_cons_self)
      obtain ⟨p, hp, p', hp', h⟩ := hβ
      have all : ∀ s ∈ r :: (l1 ++ q :: l2), sg s.2 = sg r.2 := by
        intro s hs
        rw [← List.cons_append, List.mem_append] at hs
        rcases hs with hs | hs
        · exact e2 s hs
        · exact e1 s hs
      exact h ((all p hp).trans (all p' hp').symm)
    obtain ⟨s, hs, t, ht, hst⟩ := key
    have hsw : s ∈ r :: (l1 ++ q :: l2) := by
      rw [← List.cons_append]; exact List.mem_append_left _ hs
    have htw : t ∈ r :: (l1 ++ q :: l2) := by
      rw [← List.cons_append]; exact List.mem_append_right _ ht
    refine bad_of_sublist hw (a := r.1) (b := s.2) (a' := q.1) (b' := t.2)
      (sg_neg_of_ne hqr) (sg_neg_of_ne hst) ⟨(hw r List.mem_cons_self).1, (hw s hsw).2⟩
      ⟨(hw q hq).1, (hw t htw).2⟩ ?_
    have pair : ∀ (r : ℝ × ℝ) (l : List (ℝ × ℝ)) (s : ℝ × ℝ), s ∈ r :: l →
        (flat 1 [(r.1, s.2)]).Sublist (flat 1 (r :: l)) := by
      intro r l s hs
      simp only [flat_cons, one_mul]
      refine List.Sublist.cons_cons _ ?_
      have : ((Real.pi / 4, s.2) : ℝ × ℝ) ∈ (Real.pi / 4, r.2) :: flat 1 l := by
        rcases List.mem_cons.1 hs with rfl | h
        · exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨s, h, by simp⟩)
      simpa [flat] using List.singleton_sublist.2 this
    have := (pair r l1 s hs).append (pair q l2 t ht)
    rw [← flat_append, ← flat_append] at this
    simpa using this

lemma SameSigns.sg_mem {v w : List (ℝ × ℝ)} (h : SameSigns v w) {p : ℝ × ℝ} (hp : p ∈ v) :
    ∃ q ∈ w, sg p.1 = sg q.1 ∧ sg p.2 = sg q.2 := by
  induction h with
  | nil => simp at hp
  | cons h _ ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, List.mem_cons_self, h.1, h.2.1⟩
    · obtain ⟨q, hq, h⟩ := ih hp
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

lemma const_sign {w : List (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (h : ∀ p ∈ w, ∀ q ∈ w, sg (f p) = sg (f q)) :
    (∀ p ∈ w, 0 ≤ f p) ∨ (∀ p ∈ w, f p ≤ 0) := by
  by_cases hc : ∃ p ∈ w, 0 < f p
  · obtain ⟨p, hp, h1⟩ := hc
    left
    intro q hq
    have := h p hp q hq
    by_contra h2
    rw [not_le] at h2
    simp [sg, h1, not_lt.2 h2.le] at this
  · push Not at hc
    exact Or.inr hc

/-- **Which sign patterns guarantee positive eigenvalues.** Every word with the signs of `w` is
`2`-good if and only if all `α`s have one sign or all `β`s have one sign. -/
theorem pattern_good_iff {w : List (ℝ × ℝ)} (hw : ∀ p ∈ w, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    (∀ v, SameSigns v w → Good 2 v) ↔
      (∀ p ∈ w, ∀ q ∈ w, sg p.1 = sg q.1) ∨ (∀ p ∈ w, ∀ q ∈ w, sg p.2 = sg q.2) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨v, h1, h2⟩ := exists_bad hw hc.1 hc.2
    exact h2 (h v h1)
  · rintro (h | h) v hv
    · have : ∀ p ∈ v, ∀ q ∈ v, sg p.1 = sg q.1 := by
        intro p hp q hq
        obtain ⟨p', hp', e, -⟩ := hv.sg_mem hp
        obtain ⟨q', hq', e', -⟩ := hv.sg_mem hq
        rw [e, e', h p' hp' q' hq']
      rcases const_sign (f := Prod.fst) this with h | h
      · exact good_of_const v (Or.inl h)
      · exact good_of_const v (Or.inr (Or.inl h))
    · have : ∀ p ∈ v, ∀ q ∈ v, sg p.2 = sg q.2 := by
        intro p hp q hq
        obtain ⟨p', hp', -, e⟩ := hv.sg_mem hp
        obtain ⟨q', hq', -, e'⟩ := hv.sg_mem hq
        rw [e, e', h p' hp' q' hq']
      rcases const_sign (f := Prod.snd) this with h | h
      · exact good_of_const v (Or.inr (Or.inr (Or.inl h)))
      · exact good_of_const v (Or.inr (Or.inr (Or.inr h)))

/-- **Answer to the question**: `2`-goodness is not determined by the signs of the exponents. -/
theorem signs_do_not_decide : ∃ v w : List (ℝ × ℝ), SameSigns v w ∧
    (∀ p ∈ w, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ (∀ n, Good n w) ∧ ¬ Good 2 v := by
  have hw : ∀ p ∈ [((1 : ℝ), (-1 : ℝ)), (1, 1), (-1, 1)], p.1 ≠ 0 ∧ p.2 ≠ 0 := by simp
  obtain ⟨v, h1, h2⟩ := exists_bad hw
    ⟨(1, -1), by simp, (-1, 1), by simp, by norm_num [sg]⟩
    ⟨(1, -1), by simp, (-1, 1), by simp, by norm_num [sg]⟩
  exact ⟨v, _, h1, hw, fun n => good_six n 1 1 1 1, h2⟩

/-! ### The reduced class -/

/-- One step of the cancellation rule of the paper (indices are cyclic). -/
inductive Cancel : List (ℝ × ℝ) → List (ℝ × ℝ) → Prop
  | alpha (l₁ l₂ : List (ℝ × ℝ)) (p q : ℝ × ℝ) : 0 < p.1 * q.1 →
      Cancel (l₁ ++ p :: q :: l₂) (l₁ ++ q :: l₂)
  | alphaWrap (l : List (ℝ × ℝ)) (q p : ℝ × ℝ) : 0 < p.1 * q.1 →
      Cancel (q :: l ++ [p]) (q :: l)
  | beta (l₁ l₂ : List (ℝ × ℝ)) (p q : ℝ × ℝ) : 0 < p.2 * q.2 →
      Cancel (l₁ ++ p :: q :: l₂) (l₁ ++ p :: l₂)
  | betaWrap (l : List (ℝ × ℝ)) (q p : ℝ × ℝ) : 0 < p.2 * q.2 →
      Cancel (q :: (l ++ [p])) (l ++ [p])

lemma sg_eq_of_mul_pos {x y : ℝ} (h : 0 < x * y) : sg x = sg y := by
  rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [sg, h1, h2]
  · simp [sg, not_lt.2 h1.le, not_lt.2 h2.le]

lemma hd_append (s : ℤ) (l₁ l₂ : List (ℝ × ℝ)) : hd s (l₁ ++ l₂) = hd (hd s l₂) l₁ := by
  cases l₁ <;> rfl

lemma turn_append (s : ℤ) (l₁ l₂ : List (ℝ × ℝ)) :
    turn s (l₁ ++ l₂) = turn (hd s l₂) l₁ + turn s l₂ := by
  induction l₁ with
  | nil => simp [turn]
  | cons p l ih => simp only [List.cons_append, turn, ih, hd_append]; ring

lemma Cancel.winding_eq {v w : List (ℝ × ℝ)} (h : Cancel v w) : winding v = winding w := by
  cases h with
  | alpha l₁ l₂ p q h =>
    have e := sg_eq_of_mul_pos h
    have e1 : ∀ s, hd s (p :: q :: l₂) = hd s (q :: l₂) := fun s => e
    simp only [winding, hd_append, turn_append, e1]
    simp only [turn, hd, e]; ring
  | alphaWrap l q p h =>
    have e := sg_eq_of_mul_pos h
    simp only [winding, turn_append]
    simp only [List.cons_append, turn, hd, e]; ring
  | beta l₁ l₂ p q h =>
    have e := sg_eq_of_mul_pos h
    have e1 : ∀ s, hd s (p :: q :: l₂) = hd s (p :: l₂) := fun s => rfl
    simp only [winding, hd_append, turn_append, e1]
    simp only [turn, hd, e]; ring
  | betaWrap l q p h =>
    have e := sg_eq_of_mul_pos h
    have e1 : ∀ s, hd s (l ++ [p]) = hd (sg p.1) l := fun s => by rw [hd_append]; rfl
    have e2 : ∀ s, hd s (q :: (l ++ [p])) = sg q.1 := fun s => rfl
    have e3 : ∀ s, hd s [p] = sg p.1 := fun s => rfl
    have e4 : ∀ s, hd s [] = s := fun s => rfl
    simp only [winding, turn, turn_append, e1, e2, e3, e4, e]; ring

lemma turn_alternating {w : List (ℝ × ℝ)} {s κ : ℤ}
    (h : ∀ l₁ l₂ p, w = l₁ ++ p :: l₂ → sg p.2 * (hd s l₂ - sg p.1) = κ) :
    turn s w = w.length * κ := by
  induction w with
  | nil => simp [turn]
  | cons p l ih =>
    rw [turn, ih fun l₁ l₂ q e => h (p :: l₁) l₂ q (by rw [e]; rfl), h [] l p rfl]
    push_cast [List.length_cons]; ring

/-- An irreducible word of class at least two has nonzero winding number. -/
lemma winding_irreducible {w : List (ℝ × ℝ)} (hw : ∀ p ∈ w, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (h2 : 2 ≤ w.length) (hirr : ∀ v, ¬ Cancel w v) : winding w ≠ 0 := by
  have opp : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → ¬ 0 < x * y → sg y = -sg x := by
    intro x y hx hy h
    apply sg_neg_of_ne
    intro e
    apply h
    rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h3 | h3
    · exact mul_pos_of_neg_of_neg h1 h3
    · simp [sg, h3, not_lt.2 h1.le] at e
    · simp [sg, h1, not_lt.2 h3.le] at e
    · exact mul_pos h1 h3
  have adj : ∀ l₁ l₂ p q, w = l₁ ++ p :: q :: l₂ → sg q.1 = -sg p.1 ∧ sg q.2 = -sg p.2 := by
    intro l₁ l₂ p q e
    have hp : p ∈ w := by rw [e]; simp
    have hq : q ∈ w := by rw [e]; simp
    exact ⟨opp _ _ (hw p hp).1 (hw q hq).1 fun h => hirr _ (e ▸ Cancel.alpha l₁ l₂ p q h),
      opp _ _ (hw p hp).2 (hw q hq).2 fun h => hirr _ (e ▸ Cancel.beta l₁ l₂ p q h)⟩
  obtain ⟨q, l, rfl⟩ : ∃ q l, w = q :: l := by
    cases w with
    | nil => simp at h2
    | cons q l => exact ⟨q, l, rfl⟩
  have pos1 : ∀ x : ℝ, sg x * sg x = 1 := fun x => by rcases sg_cases x with h | h <;> rw [h] <;> rfl
  -- the product of the two signs in a pair does not change along the word
  have prod : ∀ l₁ l₂ p, q :: l = l₁ ++ p :: l₂ → sg p.2 * sg p.1 = sg q.2 * sg q.1 := by
    intro l₁
    induction l₁ using List.reverseRecOn with
    | nil => intro l₂ p e; simp at e; rw [e.1]
    | append_singleton l₁ r ih =>
      intro l₂ p e
      have e' : q :: l = l₁ ++ r :: p :: l₂ := by rw [e]; simp
      obtain ⟨h1, h3⟩ := adj _ _ _ _ e'
      rw [h1, h3, ← ih _ r e']; ring
  have hκ : turn (sg q.1) (q :: l) = (q :: l).length * (-2 * (sg q.2 * sg q.1)) := by
    apply turn_alternating
    intro l₁ l₂ p e
    have hh : hd (sg q.1) l₂ = -sg p.1 := by
      cases l₂ with
      | cons r l₂ => exact (adj _ _ _ _ e).1
      | nil =>
        cases l₁ with
        | nil => simp at e; simp [e.2] at h2
        | cons r l₁ =>
          have e1 : q = r ∧ l = l₁ ++ [p] := by simpa using e
          have hp : p ∈ q :: l := by rw [e1.2]; simp
          refine opp _ _ (hw p hp).1 (hw q List.mem_cons_self).1 fun h => hirr (q :: l₁) ?_
          rw [e1.2]; exact Cancel.alphaWrap l₁ q p h
    rw [hh, ← prod _ _ _ e]; ring
  change turn (sg q.1) (q :: l) ≠ 0
  rw [hκ]
  have : ((q :: l).length : ℤ) ≠ 0 := by simp; omega
  refine mul_ne_zero this (mul_ne_zero (by norm_num) ?_)
  rcases sg_cases q.2 with h | h <;> rcases sg_cases q.1 with h' | h' <;> rw [h, h'] <;> decide

/-- **Reduced class at least two is never `2`-good** (Theorem 6 of the paper treats classes
`2` and `3` modulo `4`; since such a class is always even, the new classes are the multiples of
`4`). -/
theorem not_good_of_reduced {w v : List (ℝ × ℝ)} (hw : ∀ p ∈ w, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hv : Relation.ReflTransGen Cancel w v) (h2 : 2 ≤ v.length) (hirr : ∀ v', ¬ Cancel v v') :
    ¬ Good 2 w := by
  have hsub : ∀ {a b : List (ℝ × ℝ)}, Cancel a b → ∀ p ∈ b, p ∈ a := by
    intro a b h p hp
    cases h <;> simp at hp ⊢ <;> tauto
  have : winding w = winding v ∧ ∀ p ∈ v, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    clear h2 hirr
    induction hv with
    | refl => exact ⟨rfl, hw⟩
    | tail _ h ih => exact ⟨ih.1.trans h.winding_eq, fun p hp => ih.2 p (hsub h p hp)⟩
  exact not_good_of_winding hw (this.1 ▸ winding_irreducible this.2 h2 hirr)

end GW

#print axioms GW.signs_do_not_decide
#print axioms GW.pattern_good_iff
#print axioms GW.not_good_of_reduced
