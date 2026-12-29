import Mathlib

/-!
# Malamud's conditions (3.9) for compressions of normal matrices are not sufficient

Answer to Final remark 2 of S. M. Malamud, arXiv math/0304158 (Trans. AMS 357 (2005)).
Main theorem: `Malamud.conditions_not_sufficient`.
-/

/-! ## Part 1 -/
section part1

/-! Malamud: no 2-dimensional compression of a normal matrix with spectrum (0,1,2,3)
has spectrum (3/4, 1/2). -/

open Matrix Finset Polynomial
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Malamud

/-- The 2×2 bound: a Hermitian `B` with trace `5/4` and determinant `3/8`
satisfies `c* B c ≤ (3/4)|c|²`. -/
lemma form_le (B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.IsHermitian)
    (htr : B.trace = 5/4) (hdet : B.det = 3/8) (c : Fin 2 → ℂ) :
    (star c ⬝ᵥ (B *ᵥ c)).re ≤ 3/4 * (star c ⬝ᵥ c).re := by
  have h00 : star (B 0 0) = B 0 0 := by
    have := congrFun (congrFun hB 0) 0; simpa [conjTranspose_apply] using this
  have h11 : star (B 1 1) = B 1 1 := by
    have := congrFun (congrFun hB 1) 1; simpa [conjTranspose_apply] using this
  have h10 : B 1 0 = star (B 0 1) := by
    have := congrFun (congrFun hB 1) 0; simp [conjTranspose_apply] at this; rw [← this]; rfl
  have i00 : (B 0 0).im = 0 := by
    have := congrArg Complex.im h00; simp at this; linarith
  have i11 : (B 1 1).im = 0 := by
    have := congrArg Complex.im h11; simp at this; linarith
  rw [trace_fin_two] at htr
  rw [det_fin_two] at hdet
  have tr' := congrArg Complex.re htr
  have dt' := congrArg Complex.re hdet
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, h10, i00, i11] at tr' dt'
  norm_num at tr' dt'
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, h10,
    Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.add_im, Complex.mul_im, i00, i11]
  set p := (B 0 0).re
  set r := (B 1 1).re
  set u := (B 0 1).re
  set v := (B 0 1).im
  set x1 := (c 0).re
  set y1 := (c 0).im
  set x2 := (c 1).re
  set y2 := (c 1).im
  -- P = 3/4 - p, R = 3/4 - r, P + R = 1/4, P R = u² + v²
  have hPR : (3/4 - p) * (3/4 - r) = u ^ 2 + v ^ 2 := by nlinarith
  have hP : 0 ≤ 3/4 - p := by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (p - r)]
  have hR : 0 ≤ 3/4 - r := by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (p - r)]
  have key : (3/4 - p) * ((3/4 - p) * (x1^2 + y1^2) + (3/4 - r) * (x2^2 + y2^2)
      - 2 * u * (x1 * x2 + y1 * y2) - 2 * v * (y1 * x2 - x1 * y2)) =
      ((3/4 - p) * x1 - u * x2 + v * y2) ^ 2 + ((3/4 - p) * y1 - u * y2 - v * x2) ^ 2 := by
    linear_combination (x2^2 + y2^2) * hPR
  have hQ : 0 ≤ (3/4 - p) * (x1^2 + y1^2) + (3/4 - r) * (x2^2 + y2^2)
      - 2 * u * (x1 * x2 + y1 * y2) - 2 * v * (y1 * x2 - x1 * y2) := by
    rcases hP.lt_or_eq with hP' | hP'
    · have := key ▸ add_nonneg (sq_nonneg ((3/4 - p) * x1 - u * x2 + v * y2))
        (sq_nonneg ((3/4 - p) * y1 - u * y2 - v * x2))
      exact (mul_nonneg_iff_of_pos_left hP').mp this
    · have hu : u ^ 2 + v ^ 2 = 0 := by rw [← hPR, ← hP']; ring
      have hu' : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      have hv' : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      rw [hu', hv', ← hP']
      nlinarith [sq_nonneg x2, sq_nonneg y2]
  nlinarith [hQ]

end Malamud

end part1

/-! ## Part 2 -/
section part2

open Matrix Finset Polynomial
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Malamud

lemma qf_diag (d : Fin 4 → ℝ) (w : Fin 4 → ℂ) :
    (star w ⬝ᵥ (diagonal (fun j => (d j : ℂ)) *ᵥ w)).re = ∑ j, d j * ‖w j‖ ^ 2 := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]; ring

lemma nsq (w : Fin 4 → ℂ) : (star w ⬝ᵥ w).re = ∑ j, ‖w j‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- The diagonal core: if at most one diagonal entry is `< 1`, then a 2-dimensional
compression cannot have trace `5/4` and determinant `3/8`. -/
lemma core (d : Fin 4 → ℝ) (hd : ∀ j j', d j < 1 → d j' < 1 → j = j')
    (W : Matrix (Fin 4) (Fin 2) ℂ) (hW : Wᴴ * W = 1)
    (htr : (Wᴴ * diagonal (fun j => (d j : ℂ)) * W).trace = 5/4)
    (hdet : (Wᴴ * diagonal (fun j => (d j : ℂ)) * W).det = 3/8) : False := by
  set D := diagonal (fun j => (d j : ℂ))
  have hB : (Wᴴ * D * W).IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, D, diagonal_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    congr 3
  -- choose c with (W c) vanishing at the possible bad index
  obtain ⟨c, hc0, hgood⟩ : ∃ c : Fin 2 → ℂ, c ≠ 0 ∧ ∀ j, d j < 1 → (W *ᵥ c) j = 0 := by
    by_cases hex : ∃ j0, d j0 < 1
    · obtain ⟨j0, hj0⟩ := hex
      by_cases hz : W j0 1 = 0 ∧ W j0 0 = 0
      · refine ⟨![1, 0], ?_, fun j hj => ?_⟩
        · intro h; have := congrFun h 0; simp at this
        · rw [hd j j0 hj hj0]; simp [mulVec, dotProduct, Fin.sum_univ_two, hz.2]
      · refine ⟨![W j0 1, -W j0 0], ?_, fun j hj => ?_⟩
        · intro h
          apply hz
          have h0 := congrFun h 0; have h1 := congrFun h 1
          simp at h0 h1; exact ⟨h0, h1⟩
        · rw [hd j j0 hj hj0]; simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    · push Not at hex
      refine ⟨![1, 0], ?_, fun j hj => absurd hj (not_lt.mpr (hex j))⟩
      intro h; have := congrFun h 0; simp at this
  set w := W *ᵥ c
  have hform := form_le _ hB htr hdet c
  have e1 : star c ⬝ᵥ ((Wᴴ * D * W) *ᵥ c) = star w ⬝ᵥ (D *ᵥ w) := by
    simp only [w, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, vecMul_vecMul]
  have e2 : star c ⬝ᵥ c = star w ⬝ᵥ w := by
    have : star w ⬝ᵥ w = star c ⬝ᵥ ((Wᴴ * W) *ᵥ c) := by
      simp only [w, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
    rw [this, hW, one_mulVec]
  rw [e1, e2, qf_diag, nsq] at hform
  have hlow : ∑ j, ‖w j‖ ^ 2 ≤ ∑ j, d j * ‖w j‖ ^ 2 := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hj : d j < 1
    · simp [w, hgood j hj]
    · nlinarith [sq_nonneg ‖w j‖, not_lt.mp hj]
  have hpos : 0 < ∑ j, ‖w j‖ ^ 2 := by
    rw [← nsq, ← e2]
    have : (star c ⬝ᵥ c).re = ∑ i, ‖c i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Complex.mul_re]
    rw [this]
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h; push Not at h; exact hc0 (funext h)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => ‖c i‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i))
  linarith

end Malamud

end part2

/-! ## Part 3 -/
section part3

open Matrix Finset Polynomial
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Malamud

/-- The spectrum `λ = (0,1,2,3)`. -/
noncomputable def lam : Fin 4 → ℂ := ![0, 1, 2, 3]
/-- The compression spectrum `μ = (3/4, 1/2)`. -/
noncomputable def mu : Fin 2 → ℂ := ![3/4, 1/2]

lemma tr_det_of_charpoly (B : Matrix (Fin 2) (Fin 2) ℂ)
    (h : B.charpoly = ∏ i, (X - C (mu i))) : B.trace = 5/4 ∧ B.det = 3/8 := by
  rw [charpoly_fin_two, Fin.prod_univ_two] at h
  have e : (X - C (mu 0)) * (X - C (mu 1)) = X ^ 2 - C (mu 0 + mu 1) * X + C (mu 0 * mu 1) := by
    simp only [C_add, C_mul]; ring
  rw [e] at h
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) h
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) h
  simp only [coeff_add, coeff_sub, coeff_C_mul_X, coeff_X_pow, coeff_C] at h1 h0
  simp only [mu] at h1 h0
  norm_num at h1 h0
  constructor
  · linear_combination h1
  · linear_combination h0

/-- A normal matrix whose characteristic polynomial splits with real roots is Hermitian. -/
lemma isHermitian_of_normal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) [IsStarNormal A]
    (r : Fin n → ℝ) (hA : A.charpoly = ∏ i, (X - C (r i : ℂ))) : A.IsHermitian := by
  have hsp : ∀ x ∈ spectrum ℂ A, x = (x.re : ℂ) := by
    intro x hx
    rw [mem_spectrum_iff_isRoot_charpoly, hA, IsRoot, eval_prod,
      Finset.prod_eq_zero_iff] at hx
    obtain ⟨i, -, hi⟩ := hx
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    rw [hi]; simp
  have hq : QuasispectrumRestricts A Complex.reCLM := by
    rw [QuasispectrumRestricts.real_iff]
    intro x hx
    rw [quasispectrum_eq_spectrum_union_zero] at hx
    rcases hx with hx | hx
    · exact hsp x hx
    · rw [Set.mem_singleton_iff.mp hx]; simp
  have := QuasispectrumRestricts.isSelfAdjoint A hq
  exact this

/-- At most one eigenvalue is below `1`. -/
lemma at_most_one (d : Fin 4 → ℝ)
    (h : ∏ i, (X - C ((d i : ℂ))) = ∏ i, (X - C (lam i))) :
    ∀ j j', d j < 1 → d j' < 1 → j = j' := by
  have hr := congrArg Polynomial.roots h
  rw [Polynomial.roots_prod, Polynomial.roots_prod] at hr
  rotate_left
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
  have hc := congrArg (fun s => Multiset.card (Multiset.filter (fun z : ℂ => z.re < 1) s)) hr
  simp only [Multiset.filter_map, Multiset.card_map] at hc
  have hR : Multiset.card (Multiset.filter ((fun z : ℂ => z.re < 1) ∘ lam)
      (Finset.univ : Finset (Fin 4)).val) = 1 := by
    show (Finset.univ.filter ((fun z : ℂ => z.re < 1) ∘ lam)).card = 1
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext i; rw [Finset.mem_filter, Finset.mem_singleton]
    fin_cases i <;> simp [lam, Function.comp]
  intro j j' hj hj'
  by_contra hne
  have h2 : 2 ≤ Multiset.card (Multiset.filter ((fun z : ℂ => z.re < 1) ∘ (fun i => (d i : ℂ)))
      (Finset.univ : Finset (Fin 4)).val) := by
    have : ({j, j'} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun i => d i < 1) := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [hj, hj']
    have hcard := Finset.card_le_card this
    rw [Finset.card_pair hne] at hcard
    exact hcard
  omega

/-- **No compression.** No 2-dimensional compression `Vᴴ A V` (`V` an isometry) of a normal
4×4 matrix `A` with spectrum `(0,1,2,3)` has spectrum `(3/4, 1/2)`. -/
theorem no_compression (A : Matrix (Fin 4) (Fin 4) ℂ) [IsStarNormal A]
    (hA : A.charpoly = ∏ i, (X - C (lam i)))
    (V : Matrix (Fin 4) (Fin 2) ℂ) (hV : Vᴴ * V = 1) :
    (Vᴴ * A * V).charpoly ≠ ∏ i, (X - C (mu i)) := by
  intro hB
  obtain ⟨htr, hdet⟩ := tr_det_of_charpoly _ hB
  have hA' : A.charpoly = ∏ i, (X - C (((![0, 1, 2, 3] : Fin 4 → ℝ) i : ℂ))) := by
    rw [hA]; congr 1; funext i; fin_cases i <;> simp [lam]
  have hH := isHermitian_of_normal A _ hA'
  set U : Matrix (Fin 4) (Fin 4) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set d := hH.eigenvalues
  set W := star U * V
  have hW : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_mul, ← star_eq_conjTranspose, star_star]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hU', Matrix.one_mul]
    simpa [star_eq_conjTranspose] using hV
  have hBW : Vᴴ * A * V = Wᴴ * diagonal (fun j => (d j : ℂ)) * W := by
    conv_lhs => rw [hspec]
    simp only [W, Matrix.conjTranspose_mul, ← star_eq_conjTranspose, star_star, Matrix.mul_assoc]
    rfl
  have hd := at_most_one d (by have h := hH.charpoly_eq; rw [hA] at h; exact h.symm)
  rw [hBW] at htr hdet
  exact core d hd W hW htr hdet

end Malamud

end part3

/-! ## Part 4 -/
section part4

/-! Malamud's conditions (3.9) hold for `λ = (0,1,2,3)`, `μ = (3/4, 1/2)`. -/

open Matrix Finset Polynomial
open scoped ComplexOrder Kronecker

namespace Malamud

/-- `C_k(z)`: the products of `k` distinct entries of `z`, indexed by `k`-subsets
(Malamud, formula (3.6)). -/
def Ck {m : ℕ} (k : ℕ) (z : Fin m → ℂ) : {s : Finset (Fin m) // s.card = k} → ℂ :=
  fun s => ∏ i ∈ s.1, z i

/-- Malamud's Definition 2.3 with unitary-stochastic matrices: `x ≺_uds y` iff `x` extends
to `x̃ = O y` with `O = (|U_ab|²)`, `U` unitary. The extension is encoded by the embedding `e`
that says which coordinates of `x̃` are the given ones. -/
def UdsMaj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℂ) (y : κ → ℂ) :
    Prop :=
  ∃ (e : ι ↪ κ) (U : Matrix κ κ ℂ), U ∈ unitary (Matrix κ κ ℂ) ∧
    ∀ i, x i = ∑ j, ((‖U (e i) j‖ ^ 2 : ℝ) : ℂ) * y j

/-- Malamud's conditions (3.9) for spectra `λ` (length `n`) and `μ` (length `m`). -/
def Cond39 {n m : ℕ} (lam : Fin n → ℂ) (mu : Fin m → ℂ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ m → ∀ α : ℂ,
    UdsMaj (Ck k (fun i => mu i - α)) (Ck k (fun i => lam i - α))

/-! ### Rotations -/

/-- The rotation with cosine `c` and sine `s`. -/
noncomputable def rot (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![c, s; -s, c]

lemma rot_mem (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : rot c s ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  have h' : ((c : ℂ)) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [Unitary.mem_iff]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose] <;>
    first | ring1 | linear_combination h'

/-! ### Singletons -/

/-- `1`-subsets of `Fin n` are points. -/
noncomputable def eqv1 (n : ℕ) : {s : Finset (Fin n) // s.card = 1} ≃ Fin n where
  toFun s := (Finset.card_eq_one.mp s.2).choose
  invFun a := ⟨{a}, Finset.card_singleton a⟩
  left_inv s := by
    apply Subtype.ext
    exact ((Finset.card_eq_one.mp s.2).choose_spec).symm
  right_inv a := by
    have h := (Finset.card_eq_one.mp (Finset.card_singleton a)).choose_spec
    exact (Finset.singleton_inj.mp h).symm

lemma eqv1_spec {n : ℕ} (s : {s : Finset (Fin n) // s.card = 1}) : s.1 = {eqv1 n s} :=
  (Finset.card_eq_one.mp s.2).choose_spec

lemma Ck1 {n : ℕ} (z : Fin n → ℂ) (s : {s : Finset (Fin n) // s.card = 1}) :
    Ck 1 z s = z (eqv1 n s) := by
  simp [Ck, eqv1_spec s]

/-- `Fin 4 ≃ Fin 2 × Fin 2`, `2p + q ↔ (p, q)`. -/
def f22 : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun := ![(0, 0), (0, 1), (1, 0), (1, 1)]
  invFun pq := ![![0, 1], ![2, 3]] pq.1 pq.2
  left_inv := by decide
  right_inv := by decide

noncomputable def ct : ℝ := Real.sqrt (15/16)
noncomputable def st : ℝ := Real.sqrt (1/16)
noncomputable def cp : ℝ := Real.sqrt (3/8)
noncomputable def sp : ℝ := Real.sqrt (5/8)
lemma ct2 : ct ^ 2 = 15/16 := Real.sq_sqrt (by norm_num)
lemma st2 : st ^ 2 = 1/16 := Real.sq_sqrt (by norm_num)
lemma cp2 : cp ^ 2 = 3/8 := Real.sq_sqrt (by norm_num)
lemma sp2 : sp ^ 2 = 5/8 := Real.sq_sqrt (by norm_num)

lemma nrot (c s : ℝ) (a b : Fin 2) :
    ‖rot c s a b‖ ^ 2 = ![![c ^ 2, s ^ 2], ![s ^ 2, c ^ 2]] a b := by
  fin_cases a <;> fin_cases b <;> simp [rot, Complex.norm_real, sq_abs]

/-- The `k = 1` condition. -/
lemma cond_k1 (α : ℂ) :
    UdsMaj (Ck 1 (fun i => mu i - α)) (Ck 1 (fun i => lam i - α)) := by
  set E : {s : Finset (Fin 4) // s.card = 1} ≃ Fin 2 × Fin 2 := (eqv1 4).trans f22
  let e : {s : Finset (Fin 2) // s.card = 1} ↪ {s : Finset (Fin 4) // s.card = 1} :=
    ⟨fun s => (eqv1 4).symm (Fin.castLE (by norm_num) (eqv1 2 s)), by
      intro s t h
      have := (eqv1 4).symm.injective h
      have h2 := Fin.castLE_injective _ this
      exact (eqv1 2).injective h2⟩
  refine ⟨e, (rot ct st ⊗ₖ rot cp sp).submatrix E E, ?_, ?_⟩
  · rw [submatrix_equiv_mem_unitary]
    exact kronecker_mem_unitary (rot_mem _ _ (by rw [ct2, st2]; norm_num))
      (rot_mem _ _ (by rw [cp2, sp2]; norm_num))
  · intro i
    rw [Ck1]
    rw [← E.symm.sum_comp]
    simp only [submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, norm_mul, mul_pow,
      Ck1]
    have hEi : E (e i) = (0, eqv1 2 i) := by
      simp only [E, Equiv.trans_apply]
      rw [show eqv1 4 (e i) = Fin.castLE (by norm_num) (eqv1 2 i) from
        (eqv1 4).apply_symm_apply _]
      generalize eqv1 2 i = t
      fin_cases t <;> rfl
    rw [hEi]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, nrot]
    have hl : ∀ pq : Fin 2 × Fin 2, eqv1 4 (E.symm pq) = f22.symm pq := by
      intro pq; simp [E]
    simp only [hl]
    generalize eqv1 2 i = t
    fin_cases t <;>
    · simp [f22, lam, mu, ct2, st2, cp2, sp2]
      ring_nf

end Malamud

end part4

/-! ## Part 5 -/
section part5

open Matrix Finset Polynomial
open scoped ComplexOrder Kronecker

namespace Malamud

/-- The pairs `{0,1}` and `{2,3}`. -/
def pa : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 1}, by decide⟩
def pb : {s : Finset (Fin 4) // s.card = 2} := ⟨{2, 3}, by decide⟩

lemma pa_ne_pb : pa ≠ pb := by decide

lemma fix_two {α β : Type*} [DecidableEq α] [DecidableEq β] (E0 : α ≃ β) (a b : α) (hab : a ≠ b)
    (x y : β) (hxy : x ≠ y) : ∃ E : α ≃ β, E a = x ∧ E b = y := by
  set E1 := E0.trans (Equiv.swap (E0 a) x)
  have h1 : E1 a = x := by simp [E1]
  refine ⟨E1.trans (Equiv.swap (E1 b) y), ?_, by simp⟩
  simp only [Equiv.trans_apply, h1]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; exact hab (E1.injective (h1.trans h))
  · exact hxy

lemma card_pairs : Fintype.card {s : Finset (Fin 4) // s.card = 2} = Fintype.card (Fin 2 × Fin 3) := by
  rw [Fintype.card_finset_len]; simp; decide

lemma exists_E2 : ∃ E : {s : Finset (Fin 4) // s.card = 2} ≃ Fin 2 × Fin 3,
    E pa = (0, 0) ∧ E pb = (1, 0) :=
  fix_two (Fintype.equivOfCardEq card_pairs) pa pb pa_ne_pb _ _ (by decide)

lemma pair_univ (s : {s : Finset (Fin 2) // s.card = 2}) : s.1 = Finset.univ :=
  Finset.eq_univ_of_card _ (by simp [s.2])

noncomputable def c2 : ℝ := Real.sqrt (15/16)
noncomputable def s2 : ℝ := Real.sqrt (1/16)
lemma c22 : c2 ^ 2 = 15/16 := Real.sq_sqrt (by norm_num)
lemma s22 : s2 ^ 2 = 1/16 := Real.sq_sqrt (by norm_num)

/-- The `k = 2` condition. -/
lemma cond_k2 (α : ℂ) :
    UdsMaj (Ck 2 (fun i => mu i - α)) (Ck 2 (fun i => lam i - α)) := by
  obtain ⟨E, hEa, hEb⟩ := exists_E2
  let e : {s : Finset (Fin 2) // s.card = 2} ↪ {s : Finset (Fin 4) // s.card = 2} :=
    ⟨fun _ => pa, by
      intro s t _
      exact Subtype.ext ((pair_univ s).trans (pair_univ t).symm)⟩
  refine ⟨e, (rot c2 s2 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)).submatrix E E, ?_, ?_⟩
  · rw [submatrix_equiv_mem_unitary]
    exact kronecker_mem_unitary (rot_mem _ _ (by rw [c22, s22]; norm_num))
      (one_mem _)
  · intro i
    rw [← E.symm.sum_comp]
    simp only [submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, norm_mul, mul_pow]
    have hEi : E (e i) = (0, 0) := hEa
    rw [hEi, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, nrot, Matrix.one_apply]
    have ha : E.symm (0, 0) = pa := by rw [← hEa, Equiv.symm_apply_apply]
    have hb : E.symm (1, 0) = pb := by rw [← hEb, Equiv.symm_apply_apply]
    simp only [ha, hb]
    simp [Ck, pair_univ i, pa, pb, lam, mu, c22, s22]
    ring

/-- **Malamud's conditions (3.9) hold** for `λ = (0,1,2,3)` and `μ = (3/4, 1/2)`. -/
theorem cond39 : Cond39 lam mu := by
  intro k hk1 hk2 α
  interval_cases k
  · exact cond_k1 α
  · exact cond_k2 α

end Malamud

end part5

/-! ## Part 6 -/
section part6

open Matrix Polynomial

namespace Malamud

/-- **Answer to Malamud's question (Final remark 2 of arXiv math/0304158):** the necessary
conditions (3.9) are not sufficient. For `λ = (0,1,2,3)` and `μ = (3/4, 1/2)` all of (3.9)
holds, yet no 2-dimensional compression of a normal matrix with spectrum `λ` has spectrum `μ`. -/
theorem conditions_not_sufficient :
    ∃ (lam : Fin 4 → ℂ) (mu : Fin 2 → ℂ), Cond39 lam mu ∧
      ∀ A : Matrix (Fin 4) (Fin 4) ℂ, IsStarNormal A → A.charpoly = ∏ i, (X - C (lam i)) →
        ∀ V : Matrix (Fin 4) (Fin 2) ℂ, Vᴴ * V = 1 →
          (Vᴴ * A * V).charpoly ≠ ∏ i, (X - C (mu i)) :=
  ⟨lam, mu, cond39, fun A _ hA V hV => no_compression A hA V hV⟩

end Malamud

end part6
#print axioms Malamud.conditions_not_sufficient
