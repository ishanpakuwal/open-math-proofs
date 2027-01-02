import Mathlib
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Matrix

namespace GNR
variable {k m : Type*} [Fintype k] [Fintype m] [DecidableEq k] [DecidableEq m]

/-- squared Frobenius norm -/
noncomputable def frob {n : Type*} [Fintype n] (M : Matrix n n ℝ) : ℝ := trace (Mᵀ * M)

lemma frob_eq {n : Type*} [Fintype n] (M : Matrix n n ℝ) : frob M = ∑ i, ∑ j, M i j ^ 2 := by
  simp only [frob, trace, diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

variable (p : k → ℝ) (q : m → ℝ) (Y : Matrix m k ℝ)

def U : Matrix (k ⊕ m) k ℝ := fromRows 1 Y
def W : Matrix (k ⊕ m) m ℝ := fromRows (-Yᵀ) 1
noncomputable def Z : Matrix (k ⊕ m) (k ⊕ m) ℝ := U Y * diagonal p * (U Y)ᵀ
noncomputable def Nn : Matrix (k ⊕ m) (k ⊕ m) ℝ := W Y * diagonal q * (W Y)ᵀ
noncomputable def A : Matrix (k ⊕ m) (k ⊕ m) ℝ := Z p Y - Nn q Y

lemma WtU : (W Y)ᵀ * U Y = 0 := by
  simp [W, U, transpose_fromRows, fromCols_mul_fromRows]

lemma trace_Nn_Z : trace (Nn q Y * Z p Y) = 0 := by
  have : Nn q Y * Z p Y = W Y * diagonal q * ((W Y)ᵀ * U Y) * diagonal p * (U Y)ᵀ := by
    simp only [Nn, Z, Matrix.mul_assoc]
  rw [this, WtU]; simp

lemma trace_Nn_S (hq : ∀ j, 0 ≤ q j) (S : Matrix (k ⊕ m) (k ⊕ m) ℝ) (hS : S.PosSemidef) :
    0 ≤ trace (Nn q Y * S) := by
  have : trace (Nn q Y * S) = trace (diagonal q * ((W Y)ᵀ * S * W Y)) := by
    simp only [Nn]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [this, trace]
  refine Finset.sum_nonneg fun j _ => ?_
  simp only [diag, diagonal_mul]
  refine mul_nonneg (hq j) ?_
  have h := hS.dotProduct_mulVec_nonneg (fun i => W Y i j)
  have e : ((W Y)ᵀ * S * W Y) j j = (fun i => W Y i j) ⬝ᵥ S *ᵥ (fun i => W Y i j) := by
    simp only [Matrix.mul_assoc, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec]
    simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e]; simpa using h

lemma Z_posSemidef (hp : ∀ i, 0 ≤ p i) : (Z p Y).PosSemidef := by
  have := (PosSemidef.diagonal (d := p) (fun i => hp i)).mul_mul_conjTranspose_same (U Y)
  simpa [Z] using this

lemma Nn_symm : (Nn q Y)ᵀ = Nn q Y := by
  simp [Nn, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Z is the (unique) Frobenius-nearest positive semidefinite matrix to A. -/
theorem projection (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    (Z p Y).PosSemidef ∧ ∀ S : Matrix (k ⊕ m) (k ⊕ m) ℝ, S.PosSemidef →
      frob (A p q Y - S) ≥ frob (A p q Y - Z p Y) + frob (Z p Y - S) := by
  refine ⟨Z_posSemidef p Y hp, fun S hS => ?_⟩
  have hA : A p q Y - Z p Y = - Nn q Y := by simp [A]
  have key : A p q Y - S = -Nn q Y + (Z p Y - S) := by rw [← hA]; abel
  rw [key, hA]
  simp only [frob, transpose_add, transpose_neg, Nn_symm, Matrix.add_mul, Matrix.mul_add,
    Matrix.neg_mul, trace_add, trace_neg]
  have h1 : trace ((Z p Y - S)ᵀ * -Nn q Y) = trace (-Nn q Y * (Z p Y - S)) := by
    rw [← trace_transpose]; simp [Matrix.transpose_mul, Nn_symm]
  have h2 : trace (Nn q Y * (Z p Y - S)) = - trace (Nn q Y * S) := by
    rw [Matrix.mul_sub, trace_sub, trace_Nn_Z]; ring
  have h3 := trace_Nn_S q Y hq S hS
  rw [Matrix.neg_mul] at h1
  simp only [Matrix.mul_neg, trace_neg] at *
  rw [h1, h2]
  linarith

open scoped Matrix.Norms.L2Operator in
lemma mulVec_sq_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (x : n → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ ^ 2 * (x ⬝ᵥ x) := by
  have h := M.l2_opNorm_mulVec ((EuclideanSpace.equiv n ℝ).symm x)
  have e1 : ‖(EuclideanSpace.equiv n ℝ).symm (M *ᵥ x)‖ ^ 2 = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have e2 : ‖(EuclideanSpace.equiv n ℝ).symm x‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [← e1, ← e2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

open scoped Matrix.Norms.L2Operator in
lemma quad_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ M *ᵥ x ≤ ‖M‖ * (x ⬝ᵥ x) := by
  have h := mulVec_sq_le M x
  set y := M *ᵥ x
  have hx : 0 ≤ x ⬝ᵥ x := by simp [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hN := norm_nonneg M
  -- 0 ≤ Σ (t x_i - y_i)^2 with t = ‖M‖
  have hsq : 0 ≤ (‖M‖ • x - y) ⬝ᵥ (‖M‖ • x - y) := by
    simp [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have expand : (‖M‖ • x - y) ⬝ᵥ (‖M‖ • x - y) = ‖M‖^2 * (x ⬝ᵥ x) - 2 * ‖M‖ * (x ⬝ᵥ y) + y ⬝ᵥ y := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm y x]; ring
  rcases hN.eq_or_lt with h0 | hpos
  · rw [← h0] at h ⊢
    have : y ⬝ᵥ y = 0 := le_antisymm (by simpa using h) (by simp [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have hy : y = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (y i))).1 (by simpa [dotProduct] using this)
      funext i; simpa using this i (Finset.mem_univ _)
    simp [hy]
  · nlinarith

variable (p : k → ℝ) (q : m → ℝ) (Y : Matrix m k ℝ)

def Vh (k m : Type*) [DecidableEq k] : Matrix (k ⊕ m) k ℝ := fromRows 1 0
noncomputable def Lam : Matrix k k ℝ := (Vh k m)ᵀ * A p q Y * (Vh k m)
noncomputable def R : Matrix (k ⊕ m) k ℝ := A p q Y * (Vh k m) - (Vh k m) * Lam p q Y
noncomputable def E : Matrix (k ⊕ m) (k ⊕ m) ℝ := (Vh k m) * Lam p q Y * (Vh k m)ᵀ - Z p Y

lemma quad_BCBt {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) (C : Matrix κ κ ℝ)
    (x : ι → ℝ) : x ⬝ᵥ (B * C * Bᵀ) *ᵥ x = (Bᵀ *ᵥ x) ⬝ᵥ C *ᵥ (Bᵀ *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

lemma Ut_mulVec (a : k → ℝ) (b : m → ℝ) : (U Y)ᵀ *ᵥ Sum.elim a b = a + Yᵀ *ᵥ b := by
  simp [U, transpose_fromRows, fromCols_mulVec_sumElim]

lemma Wt_mulVec (a : k → ℝ) (b : m → ℝ) : (W Y)ᵀ *ᵥ Sum.elim a b = -(Y *ᵥ a) + b := by
  simp [W, transpose_fromRows, fromCols_mulVec_sumElim, neg_mulVec]

lemma Vh_mulVec (a : k → ℝ) : (Vh k m) *ᵥ a = Sum.elim a 0 := by
  simp [Vh, fromRows_mulVec]

lemma Vht_mulVec (a : k → ℝ) (b : m → ℝ) : (Vh k m)ᵀ *ᵥ Sum.elim a b = a := by
  simp [Vh, transpose_fromRows, fromCols_mulVec_sumElim]

lemma diag_quad {ι : Type*} [Fintype ι] [DecidableEq ι] (d v : ι → ℝ) :
    v ⬝ᵥ diagonal d *ᵥ v = ∑ i, d i * v i ^ 2 := by
  simp [dotProduct, mulVec_diagonal, sq]; exact Finset.sum_congr rfl fun i _ => by ring

/-- The key quadratic-form inequality. -/
lemma negE_quad (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (a : k → ℝ) (b : m → ℝ) :
    2 * (b ⬝ᵥ (Y * diagonal p) *ᵥ a) ≤ Sum.elim a b ⬝ᵥ (-E p q Y) *ᵥ Sum.elim a b := by
  have hZ : Sum.elim a b ⬝ᵥ Z p Y *ᵥ Sum.elim a b = ∑ i, p i * (a + Yᵀ *ᵥ b) i ^ 2 := by
    rw [Z, quad_BCBt, Ut_mulVec, diag_quad]
  have hL : Sum.elim a b ⬝ᵥ ((Vh k m) * Lam p q Y * (Vh k m)ᵀ) *ᵥ Sum.elim a b
      = ∑ i, p i * a i ^ 2 - ∑ j, q j * (Y *ᵥ a) j ^ 2 := by
    rw [quad_BCBt, Vht_mulVec, Lam, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, Vh_mulVec, A, sub_mulVec, dotProduct_sub, Z, Nn, quad_BCBt,
      quad_BCBt, Ut_mulVec, Wt_mulVec, diag_quad, diag_quad]
    simp
  have hE : Sum.elim a b ⬝ᵥ (-E p q Y) *ᵥ Sum.elim a b =
      ∑ i, p i * (a + Yᵀ *ᵥ b) i ^ 2 - (∑ i, p i * a i ^ 2 - ∑ j, q j * (Y *ᵥ a) j ^ 2) := by
    rw [E, neg_sub, sub_mulVec, dotProduct_sub, hZ, hL]
  rw [hE]
  have hcross : b ⬝ᵥ (Y * diagonal p) *ᵥ a = ∑ i, p i * a i * (Yᵀ *ᵥ b) i := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hcross]
  have h1 : ∀ i, p i * (a + Yᵀ *ᵥ b) i ^ 2 - p i * a i ^ 2 - 2 * (p i * a i * (Yᵀ *ᵥ b) i)
      = p i * (Yᵀ *ᵥ b) i ^ 2 := fun i => by simp [Pi.add_apply]; ring
  have h2 : 0 ≤ ∑ i, p i * (Yᵀ *ᵥ b) i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have h3 : 0 ≤ ∑ j, q j * (Y *ᵥ a) j ^ 2 := Finset.sum_nonneg fun j _ => mul_nonneg (hq j) (sq_nonneg _)
  have : ∑ i, p i * (a + Yᵀ *ᵥ b) i ^ 2 - ∑ i, p i * a i ^ 2 - 2 * ∑ i, p i * a i * (Yᵀ *ᵥ b) i
      = ∑ i, p i * (Yᵀ *ᵥ b) i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => h1 i
  linarith


lemma UtVh : (U Y)ᵀ * (Vh k m) = 1 := by
  simp [U, Vh, transpose_fromRows, fromCols_mul_fromRows]

lemma WtVh : (W Y)ᵀ * (Vh k m) = -Y := by
  simp [W, Vh, transpose_fromRows, fromCols_mul_fromRows]

lemma VhtU : (Vh k m)ᵀ * U Y = 1 := by
  rw [← transpose_transpose ((Vh k m)ᵀ * U Y), transpose_mul, transpose_transpose,
    UtVh, transpose_one]

lemma VhtW : (Vh k m)ᵀ * W Y = -Yᵀ := by
  rw [← transpose_transpose ((Vh k m)ᵀ * W Y), transpose_mul, transpose_transpose,
    WtVh, transpose_neg]

lemma Lam_eq : Lam p q Y = diagonal p - Yᵀ * diagonal q * Y := by
  simp only [Lam, A, Z, Nn, Matrix.mul_sub, Matrix.sub_mul]
  have h1 : (Vh k m)ᵀ * (U Y * diagonal p * (U Y)ᵀ) * (Vh k m) = diagonal p := by
    rw [show (Vh k m)ᵀ * (U Y * diagonal p * (U Y)ᵀ) * (Vh k m)
        = ((Vh k m)ᵀ * U Y) * diagonal p * ((U Y)ᵀ * (Vh k m)) by simp only [Matrix.mul_assoc],
      VhtU, UtVh]; simp
  have h2 : (Vh k m)ᵀ * (W Y * diagonal q * (W Y)ᵀ) * (Vh k m) = Yᵀ * diagonal q * Y := by
    rw [show (Vh k m)ᵀ * (W Y * diagonal q * (W Y)ᵀ) * (Vh k m)
        = ((Vh k m)ᵀ * W Y) * diagonal q * ((W Y)ᵀ * (Vh k m)) by simp only [Matrix.mul_assoc],
      VhtW, WtVh]; simp
  rw [h1, h2]

lemma fromRows_sub' {a b c : Type*} (A₁ B₁ : Matrix a c ℝ) (A₂ B₂ : Matrix b c ℝ) :
    fromRows A₁ A₂ - fromRows B₁ B₂ = fromRows (A₁ - B₁) (A₂ - B₂) := by
  ext (i | i) j <;> rfl

lemma R_eq : R p q Y = fromRows 0 (Y * diagonal p + diagonal q * Y) := by
  have hA : A p q Y * (Vh k m) = U Y * diagonal p - W Y * diagonal q * (-Y) := by
    simp only [A, Z, Nn, Matrix.sub_mul]
    rw [Matrix.mul_assoc (U Y * diagonal p), UtVh, Matrix.mul_assoc (W Y * diagonal q), WtVh,
      Matrix.mul_one]
  rw [R, hA, Lam_eq]
  simp only [U, W, Vh, fromRows_mul, fromRows_sub']
  congr 1
  · simp only [Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]; abel
  · simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_neg, sub_neg_eq_add, sub_zero]

open scoped Matrix.Norms.L2Operator

theorem E_lower (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (a : k → ℝ) (b : m → ℝ) :
    2 * (b ⬝ᵥ (Y * diagonal p) *ᵥ a) ≤ ‖E p q Y‖ * (a ⬝ᵥ a + b ⬝ᵥ b) := by
  have h1 := negE_quad p q Y hp hq a b
  have h2 := quad_le (-E p q Y) (Sum.elim a b)
  rw [norm_neg] at h2
  have h3 : Sum.elim a b ⬝ᵥ Sum.elim a b = a ⬝ᵥ a + b ⬝ᵥ b := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [h3] at h2; linarith

theorem R_upper (ε : ℝ) (hε : 0 ≤ ε) (X : Matrix m k ℝ)
    (hY : Y * diagonal p + diagonal q * Y = ε • X) (hX : Xᵀ * X = 1) : ‖R p q Y‖ ≤ ε := by
  have h := l2_opNorm_conjTranspose_mul_self (R p q Y)
  have hRR : (R p q Y)ᴴ * R p q Y = (ε ^ 2) • (1 : Matrix k k ℝ) := by
    rw [conjTranspose_eq_transpose_of_trivial, R_eq, hY, transpose_fromRows, fromCols_mul_fromRows]
    simp [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hX, smul_smul, sq]
  rw [hRR, norm_smul] at h
  have h1 : ‖(1 : Matrix k k ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by simp)
  have he : ‖ε ^ 2‖ = ε ^ 2 := by simp [sq_nonneg]
  rw [he] at h
  have : ‖R p q Y‖ * ‖R p q Y‖ ≤ ε ^ 2 := by
    rw [← h]; nlinarith [sq_nonneg ε]
  nlinarith [norm_nonneg (R p q Y)]


def Vp (k m : Type*) [DecidableEq m] : Matrix (k ⊕ m) m ℝ := fromRows 0 1
/-- the complement block `V̂⊥ᵀ A V̂⊥` -/
noncomputable def D : Matrix m m ℝ := (Vp k m)ᵀ * A p q Y * (Vp k m)

lemma UtVp : (U Y)ᵀ * (Vp k m) = Yᵀ := by
  simp [U, Vp, transpose_fromRows, fromCols_mul_fromRows]
lemma WtVp : (W Y)ᵀ * (Vp k m) = 1 := by
  simp [W, Vp, transpose_fromRows, fromCols_mul_fromRows]
lemma VptU : (Vp k m)ᵀ * U Y = Y := by
  rw [← transpose_transpose ((Vp k m)ᵀ * U Y), transpose_mul, transpose_transpose, UtVp,
    transpose_transpose]
lemma VptW : (Vp k m)ᵀ * W Y = 1 := by
  rw [← transpose_transpose ((Vp k m)ᵀ * W Y), transpose_mul, transpose_transpose, WtVp,
    transpose_one]

lemma D_eq : D p q Y = Y * diagonal p * Yᵀ - diagonal q := by
  simp only [D, A, Z, Nn, Matrix.mul_sub, Matrix.sub_mul]
  rw [show (Vp k m)ᵀ * (U Y * diagonal p * (U Y)ᵀ) * Vp k m
        = ((Vp k m)ᵀ * U Y) * diagonal p * ((U Y)ᵀ * Vp k m) by simp only [Matrix.mul_assoc],
      show (Vp k m)ᵀ * (W Y * diagonal q * (W Y)ᵀ) * Vp k m
        = ((Vp k m)ᵀ * W Y) * diagonal q * ((W Y)ᵀ * Vp k m) by simp only [Matrix.mul_assoc],
      VptU, UtVp, VptW, WtVp]
  simp

lemma cs_row {ι : Type*} [Fintype ι] (y a : ι → ℝ) :
    (∑ i, y i * a i) ^ 2 ≤ (∑ i, y i ^ 2) * (∑ i, a i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma dot_self_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) : a ⬝ᵥ a = ∑ i, a i ^ 2 := by
  simp [dotProduct, sq]

lemma Lam_quad (a : k → ℝ) : a ⬝ᵥ Lam p q Y *ᵥ a = ∑ i, p i * a i ^ 2 - ∑ j, q j * (Y *ᵥ a) j ^ 2 := by
  rw [Lam_eq, sub_mulVec, dotProduct_sub, diag_quad, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, diag_quad]

lemma D_quad (b : m → ℝ) : b ⬝ᵥ D p q Y *ᵥ b = ∑ i, p i * (Yᵀ *ᵥ b) i ^ 2 - ∑ j, q j * b j ^ 2 := by
  rw [D_eq, sub_mulVec, dotProduct_sub, diag_quad, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, diag_quad]

/-- crude sufficient condition for `Λ̂ ≻ 0`. -/
theorem Lam_posDef (p0 : ℝ) (hp : ∀ i, p0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hS : ∑ j, q j * ∑ i, Y j i ^ 2 < p0) : (Lam p q Y).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun a ha => ?_
  · rw [Lam_eq]; simp [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_sub,
      Matrix.transpose_mul, Matrix.mul_assoc]
  · simp only [star_trivial]
    rw [Lam_quad]
    have hsa : 0 < ∑ i, a i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
      exact lt_of_lt_of_le (by simpa using sq_pos_of_ne_zero (by simpa using hi) : 0 < a i ^ 2)
        (Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i))
    have h1 : p0 * ∑ i, a i ^ 2 ≤ ∑ i, p i * a i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (sq_nonneg _)
    have h2 : ∑ j, q j * (Y *ᵥ a) j ^ 2 ≤ (∑ j, q j * ∑ i, Y j i ^ 2) * ∑ i, a i ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [mulVec, dotProduct] using cs_row (Y j) a) (hq j)
    nlinarith

/-- crude sufficient condition for `V̂⊥ᵀ A V̂⊥ ≺ 0`. -/
theorem D_negDef (q0 : ℝ) (hq : ∀ j, q0 ≤ q j) (hp : ∀ i, 0 ≤ p i)
    (hS : ∑ i, p i * ∑ j, Y j i ^ 2 < q0) : (-D p q Y).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun b hb => ?_
  · rw [D_eq]; simp [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_sub,
      Matrix.transpose_mul, Matrix.mul_assoc]
  · simp only [star_trivial, neg_mulVec, dotProduct_neg]
    rw [D_quad]
    have hsb : 0 < ∑ j, b j ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact lt_of_lt_of_le (by simpa using sq_pos_of_ne_zero (by simpa using hi) : 0 < b i ^ 2)
        (Finset.single_le_sum (fun j _ => sq_nonneg (b j)) (Finset.mem_univ i))
    have h1 : q0 * ∑ j, b j ^ 2 ≤ ∑ j, q j * b j ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hq j) (sq_nonneg _)
    have h2 : ∑ i, p i * (Yᵀ *ᵥ b) i ^ 2 ≤ (∑ i, p i * ∑ j, Y j i ^ 2) * ∑ j, b j ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [mulVec, dotProduct] using cs_row (fun j => Y j i) b) (hp i)
    nlinarith


/-! ## Turning a target residual `ε X` into `Y` -/

noncomputable def Yof (ε : ℝ) (X : Matrix m k ℝ) : Matrix m k ℝ := fun j i => ε * X j i / (p i + q j)

lemma Yof_spec (ε : ℝ) (X : Matrix m k ℝ) (hpq : ∀ i j, 0 < p i + q j) :
    Yof p q ε X * diagonal p + diagonal q * Yof p q ε X = ε • X := by
  ext j i
  simp only [Yof, Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  have := (hpq i j).ne'
  field_simp

lemma sumsq_eq_card (X : Matrix m k ℝ) (hX : Xᵀ * X = 1) :
    ∑ j, ∑ i, X j i ^ 2 = Fintype.card k := by
  have h := congrArg Matrix.trace hX
  rw [trace_one] at h
  rw [← h, trace, Finset.sum_comm]
  simp [Matrix.mul_apply, sq]

lemma aux_le (e x a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) :
    c * (e ^ 2 * x ^ 2) / (b + c) ^ 2 ≤ e ^ 2 * (x ^ 2 / a) := by
  have hb : 0 < b + c := by linarith
  have h1 : c ≤ (b + c) ^ 2 / a := by rw [le_div_iff₀ ha]; nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hx : 0 ≤ e ^ 2 * x ^ 2 := by positivity
  have : e ^ 2 * (x ^ 2 / a) * (b + c) ^ 2 = e ^ 2 * x ^ 2 * ((b + c) ^ 2 / a) := by
    field_simp
  rw [this]; nlinarith [mul_le_mul_of_nonneg_left h1 hx]

lemma bound_q (ε p0 : ℝ) (hp0 : 0 < p0) (X : Matrix m k ℝ) (hp : ∀ i, p0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    ∑ j, q j * ∑ i, Yof p q ε X j i ^ 2 ≤ ε ^ 2 * (∑ j, ∑ i, X j i ^ 2) / p0 := by
  rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hpi : 0 < p i := lt_of_lt_of_le hp0 (hp i)
  have hs : 0 < p i + q j := by linarith [hq j]
  simp only [Yof, div_pow, mul_pow]
  rw [← mul_div_assoc]; exact aux_le ε (X j i) p0 (p i) (q j) hp0 (hp i) (hq j)

lemma bound_p (ε q0 : ℝ) (hq0 : 0 < q0) (X : Matrix m k ℝ) (hq : ∀ j, q0 ≤ q j) (hp : ∀ i, 0 ≤ p i) :
    ∑ i, p i * ∑ j, Yof p q ε X j i ^ 2 ≤ ε ^ 2 * (∑ j, ∑ i, X j i ^ 2) / q0 := by
  rw [Finset.sum_comm (f := fun j i => X j i ^ 2)]
  rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hqj : 0 < q j := lt_of_lt_of_le hq0 (hq j)
  have hs : 0 < p i + q j := by linarith [hp i]
  simp only [Yof, div_pow, mul_pow]
  rw [add_comm (p i) (q j)]
  rw [← mul_div_assoc]; exact aux_le ε (X j i) q0 (q j) (p i) hq0 (hq j) (hp i)


/-! ## The explicit counterexample (n = 14) -/

open scoped Matrix.Norms.L2Operator

def Xn : Matrix (Fin 7) (Fin 7) ℝ := !![36811, 28558, 11622, 2382, -96, 3196, 2450;
    15390, -33215, 30180, 7680, -2740, 2770, 1580;
    14762, -10524, -28701, 31254, -13412, 4262, 550;
    -10650, 8220, 10150, 31645, 31050, -8500, -2410;
    8964, -9528, -12892, -10762, 29721, 29714, 10400;
    10160, -7570, -9230, -7720, 9790, -32435, 29570;
    -14858, 9076, 10174, 10454, -14032, 16862, 36475]
noncomputable def av : Fin 7 → ℝ := ![(-139/250 : ℝ), (197/500 : ℝ), (19/50 : ℝ), (329/1000 : ℝ), (-323/1000 : ℝ), (39/125 : ℝ), (71/250 : ℝ)]
noncomputable def bv : Fin 7 → ℝ := ![(-287/1000 : ℝ), (-38/125 : ℝ), (-41/125 : ℝ), (33/100 : ℝ), (-189/500 : ℝ), (-79/200 : ℝ), (557/1000 : ℝ)]

noncomputable def X : Matrix (Fin 7) (Fin 7) ℝ := fun j i => Xn j i / 48245

lemma X_orth : Xᵀ * X = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Xn, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> norm_num

noncomputable def pp : Fin 7 → ℝ := fun i => 100 ^ (2 * (6 - i.val) + 1)
noncomputable def qq : Fin 7 → ℝ := fun j => 100 ^ (2 * (6 - j.val))
noncomputable def YY : Matrix (Fin 7) (Fin 7) ℝ := Yof pp qq (1/4) X

lemma pp_ge (i : Fin 7) : 100 ≤ pp i := by
  simp only [pp]
  calc (100:ℝ) = 100 ^ 1 := by norm_num
    _ ≤ 100 ^ (2 * (6 - i.val) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
lemma qq_ge (j : Fin 7) : 1 ≤ qq j := by
  simp only [qq]; exact one_le_pow₀ (by norm_num)

lemma key_num : (4:ℝ) * (bv ⬝ᵥ (YY * diagonal pp) *ᵥ av) ^ 2 >
    2 * (1/4) ^ 2 * (av ⬝ᵥ av + bv ⬝ᵥ bv) ^ 2 := by
  simp [YY, Yof, X, Xn, pp, qq, av, bv, dotProduct, mulVec, mul_diagonal, Fin.sum_univ_succ]
  norm_num

lemma c_pos : 0 < bv ⬝ᵥ (YY * diagonal pp) *ᵥ av := by
  simp [YY, Yof, X, Xn, pp, qq, av, bv, dotProduct, mulVec, mul_diagonal, Fin.sum_univ_succ]
  norm_num

lemma s_pos : 0 < av ⬝ᵥ av + bv ⬝ᵥ bv := by
  simp [av, bv, dotProduct, Fin.sum_univ_succ]; norm_num

/-- **Main theorem.** For the explicit 14 × 14 symmetric matrix `A = A pp qq YY`, with
`V̂` the first seven coordinate vectors, `Λ̂ = V̂ᵀ A V̂` and `R = A V̂ − V̂ Λ̂`:
`Λ̂` is positive definite, the complementary block `V̂⊥ᵀ A V̂⊥` is negative definite,
`Z` is the Frobenius projection of `A` onto the positive semidefinite cone (it is PSD and
`‖A − S‖_F² ≥ ‖A − Z‖_F² + ‖Z − S‖_F²` for every PSD `S`, so it is the unique nearest one),
and yet `‖V̂ Λ̂ V̂ᵀ − Π₊(A)‖₂² > 2 ‖R‖₂²` (spectral norms). -/
theorem gnr_spectral_conjecture_false :
    (Lam pp qq YY).PosDef ∧ (-D pp qq YY).PosDef ∧
    (Z pp YY).PosSemidef ∧
    (∀ S : Matrix (Fin 7 ⊕ Fin 7) (Fin 7 ⊕ Fin 7) ℝ, S.PosSemidef →
      frob (A pp qq YY - S) ≥ frob (A pp qq YY - Z pp YY) + frob (Z pp YY - S)) ∧
    E pp qq YY = (Vh (Fin 7) (Fin 7)) * Lam pp qq YY * (Vh (Fin 7) (Fin 7))ᵀ - Z pp YY ∧
    2 * ‖R pp qq YY‖ ^ 2 < ‖E pp qq YY‖ ^ 2 := by
  have hp : ∀ i, 0 ≤ pp i := fun i => le_trans (by norm_num) (pp_ge i)
  have hq : ∀ j, 0 ≤ qq j := fun j => le_trans (by norm_num) (qq_ge j)
  have hpq : ∀ i j, 0 < pp i + qq j := fun i j => by linarith [pp_ge i, qq_ge j]
  have hY := Yof_spec pp qq (1/4) X hpq
  have hcard : ∑ j, ∑ i, X j i ^ 2 = 7 := by rw [sumsq_eq_card X X_orth]; simp
  have hb1 := bound_q pp qq (1/4) 100 (by norm_num) X pp_ge hq
  have hb2 := bound_p pp qq (1/4) 1 (by norm_num) X qq_ge hp
  rw [hcard] at hb1 hb2
  refine ⟨Lam_posDef pp qq YY 100 pp_ge hq (by unfold YY; linarith),
    D_negDef pp qq YY 1 qq_ge hp (by unfold YY; linarith),
    (projection pp qq YY hp hq).1, (projection pp qq YY hp hq).2, rfl, ?_⟩
  have hR := R_upper pp qq YY (1/4) (by norm_num) X hY X_orth
  have hE := E_lower pp qq YY hp hq av bv
  have hk := key_num
  have hc := c_pos
  have hs := s_pos
  set c := bv ⬝ᵥ (YY * diagonal pp) *ᵥ av
  set s := av ⬝ᵥ av + bv ⬝ᵥ bv
  have hRn := norm_nonneg (R pp qq YY)
  have hEn := norm_nonneg (E pp qq YY)
  have h1 : (2 * c) ^ 2 ≤ (‖E pp qq YY‖ * s) ^ 2 := pow_le_pow_left₀ (by linarith) hE 2
  have h2 : ‖R pp qq YY‖ ^ 2 ≤ (1/4) ^ 2 := pow_le_pow_left₀ hRn hR 2
  have h3 : 2 * ‖R pp qq YY‖ ^ 2 * s ^ 2 < ‖E pp qq YY‖ ^ 2 * s ^ 2 := by nlinarith
  exact lt_of_mul_lt_mul_right h3 (by positivity)

end GNR

open Real intervalIntegral
namespace Hil

lemma int_sin (m : ℤ) (hm : m ≠ 0) :
    ∫ θ in (0:ℝ)..2*π, (π - θ) * sin (m * θ) = 2 * π / m := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have key : ∀ θ ∈ Set.uIcc (0:ℝ) (2*π),
      HasDerivAt (fun θ => (θ - π) * cos (m*θ) / m - sin (m*θ) / m^2) ((π - θ) * sin (m*θ)) θ := by
    intro θ _
    have hl : HasDerivAt (fun θ : ℝ => (m:ℝ) * θ) m θ := by
      simpa using (hasDerivAt_id θ).const_mul (m:ℝ)
    have h1 := ((hasDerivAt_id θ).sub_const π).mul ((hasDerivAt_cos (m*θ)).comp θ hl)
    have h2 := (hasDerivAt_sin (m*θ)).comp θ hl
    have h3 := (h1.div_const (m:ℝ)).sub (h2.div_const ((m:ℝ)^2))
    convert h3 using 1
    · funext x; simp [Function.comp_def]
    · simp [Function.comp_def]; field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt key (by apply Continuous.intervalIntegrable; fun_prop)]
  have c1 : cos (m * (2*π)) = 1 := cos_int_mul_two_pi m
  have s1 : sin (m * (2*π)) = 0 := by
    rw [show (m:ℝ)*(2*π) = ((2*m : ℤ):ℝ) * π by push_cast; ring]; exact sin_int_mul_pi _
  simp only [c1, s1, mul_zero, cos_zero, sin_zero]
  field_simp; ring

lemma int_cos (m : ℤ) :
    ∫ θ in (0:ℝ)..2*π, cos (m * θ) = if m = 0 then 2 * π else 0 := by
  split_ifs with hm
  · simp [hm]
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have key : ∀ θ ∈ Set.uIcc (0:ℝ) (2*π),
      HasDerivAt (fun θ => sin (m*θ) / m) (cos (m*θ)) θ := by
    intro θ _
    have hl : HasDerivAt (fun θ : ℝ => (m:ℝ) * θ) m θ := by
      simpa using (hasDerivAt_id θ).const_mul (m:ℝ)
    convert ((hasDerivAt_sin (m*θ)).comp θ hl).div_const (m:ℝ) using 1
    · funext x; simp [Function.comp_def]
    · field_simp
  rw [integral_eq_sub_of_hasDerivAt key (by apply Continuous.intervalIntegrable; fun_prop)]
  have s1 : sin (m * (2*π)) = 0 := by
    rw [show (m:ℝ)*(2*π) = ((2*m : ℤ):ℝ) * π by push_cast; ring]; exact sin_int_mul_pi _
  simp [s1]

variable {n : ℕ}

noncomputable def Cf (a : Fin n → ℝ) (θ : ℝ) : ℝ := ∑ i, a i * cos ((i:ℝ) * θ)
noncomputable def Sf (a : Fin n → ℝ) (θ : ℝ) : ℝ := ∑ i, a i * sin ((i:ℝ) * θ)

lemma CS_sq (a : Fin n → ℝ) (θ : ℝ) :
    Cf a θ ^ 2 + Sf a θ ^ 2 = ∑ i, ∑ i', a i * a i' * cos ((((i:ℤ) - (i':ℤ) : ℤ):ℝ) * θ) := by
  simp only [Cf, Sf, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  push_cast
  rw [show ((i:ℝ) - i') * θ = i * θ - i' * θ by ring, cos_sub]; ring

lemma SC_diff (a b : Fin n → ℝ) (θ : ℝ) :
    Sf b θ * Cf a θ - Cf b θ * Sf a θ =
      ∑ j, ∑ i, b j * a i * sin ((((j:ℤ) - (i:ℤ) : ℤ):ℝ) * θ) := by
  simp only [Cf, Sf, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [show ((j:ℝ) - i) * θ = j * θ - i * θ by ring, sin_sub]; ring

lemma int_CS (a : Fin n → ℝ) :
    ∫ θ in (0:ℝ)..2*π, (Cf a θ ^ 2 + Sf a θ ^ 2) = 2 * π * ∑ i, a i ^ 2 := by
  simp_rw [CS_sq]
  rw [integral_finsetSum (fun i _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum (fun i' _ => by apply Continuous.intervalIntegrable; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, int_cos]
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro i' _ hne
    have : ((i:ℤ) - (i':ℤ)) ≠ 0 := by
      intro h; apply hne; ext; omega
    simp [this]
  · simp

noncomputable def Hm (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun j i => if j = i then 0 else 1 / (π * ((j:ℝ) - i))

lemma int_SC (a b : Fin n → ℝ) :
    ∫ θ in (0:ℝ)..2*π, (π - θ) * (Sf b θ * Cf a θ - Cf b θ * Sf a θ) =
      2 * π ^ 2 * (b ⬝ᵥ (Hm n *ᵥ a)) := by
  simp_rw [SC_diff, Finset.mul_sum]
  rw [integral_finsetSum (fun j _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum (fun i _ => by apply Continuous.intervalIntegrable; fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [show ∀ θ, (π - θ) * (b j * a i * sin ((((j:ℤ) - (i:ℤ) : ℤ):ℝ) * θ)) =
    b j * a i * ((π - θ) * sin ((((j:ℤ) - (i:ℤ) : ℤ):ℝ) * θ)) from fun θ => by ring]
  rw [intervalIntegral.integral_const_mul]
  by_cases h : j = i
  · subst h; simp [Hm]
  · have hz : ((j:ℤ) - (i:ℤ)) ≠ 0 := by intro h'; apply h; ext; omega
    rw [int_sin _ hz]
    have hz' : ((j:ℝ) - i) ≠ 0 := by
      intro h'; apply hz; exact_mod_cast (by push_cast; linarith : ((j:ℤ):ℝ) - (i:ℤ) = 0)
    simp only [Hm, h, if_false]
    push_cast
    field_simp

lemma pt_bound (x y z w t : ℝ) (ht : |t| ≤ π) :
    |t * (x * y - z * w)| ≤ π / 2 * ((y^2 + w^2) + (z^2 + x^2)) := by
  rw [abs_mul]
  have h1 : |x * y - z * w| ≤ ((y^2 + w^2) + (z^2 + x^2)) / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y), sq_nonneg (z+w), sq_nonneg (z-w)]
  calc |t| * |x * y - z * w| ≤ π * (((y^2 + w^2) + (z^2 + x^2)) / 2) :=
        mul_le_mul ht h1 (abs_nonneg _) pi_pos.le
    _ = _ := by ring

theorem hilbert_bil (a b : Fin n → ℝ) :
    2 * |b ⬝ᵥ (Hm n *ᵥ a)| ≤ ∑ i, a i ^ 2 + ∑ i, b i ^ 2 := by
  have hI := int_SC a b
  have hA := int_CS a
  have hB := int_CS b
  have hint1 : IntervalIntegrable (fun θ => (π - θ) * (Sf b θ * Cf a θ - Cf b θ * Sf a θ))
      MeasureTheory.volume 0 (2*π) := by
    apply Continuous.intervalIntegrable; simp only [Cf, Sf]; fun_prop
  have hint2 : IntervalIntegrable (fun θ => π / 2 * ((Cf a θ ^ 2 + Sf a θ ^ 2) + (Cf b θ ^ 2 + Sf b θ ^ 2)))
      MeasureTheory.volume 0 (2*π) := by
    apply Continuous.intervalIntegrable; simp only [Cf, Sf]; fun_prop
  have hpt : ∀ θ ∈ Set.Icc (0:ℝ) (2*π),
      |(π - θ) * (Sf b θ * Cf a θ - Cf b θ * Sf a θ)| ≤
        π / 2 * ((Cf a θ ^ 2 + Sf a θ ^ 2) + (Cf b θ ^ 2 + Sf b θ ^ 2)) := by
    intro θ hθ
    apply pt_bound
    rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
  have hup := integral_mono_on (by linarith [pi_pos]) hint1 hint2 (fun θ hθ => (abs_le.1 (hpt θ hθ)).2)
  have hlo := integral_mono_on (by linarith [pi_pos]) hint1.neg hint2 (fun θ hθ => by
    have := (abs_le.1 (hpt θ hθ)).1; simp only [Pi.neg_apply]; linarith)
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hlo
  have hsum : ∫ θ in (0:ℝ)..2*π, π / 2 * ((Cf a θ ^ 2 + Sf a θ ^ 2) + (Cf b θ ^ 2 + Sf b θ ^ 2)) =
      π ^ 2 * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) := by
    have hia : IntervalIntegrable (fun θ => Cf a θ ^ 2 + Sf a θ ^ 2) MeasureTheory.volume 0 (2*π) := by
      apply Continuous.intervalIntegrable; simp only [Cf, Sf]; fun_prop
    have hib : IntervalIntegrable (fun θ => Cf b θ ^ 2 + Sf b θ ^ 2) MeasureTheory.volume 0 (2*π) := by
      apply Continuous.intervalIntegrable; simp only [Cf, Sf]; fun_prop
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hia hib, hA, hB]; ring
  rw [hsum, hI] at hup hlo
  have hpi : 0 < π ^ 2 := by positivity
  have h1 : 2 * (b ⬝ᵥ Hm n *ᵥ a) ≤ ∑ i, a i ^ 2 + ∑ i, b i ^ 2 := by
    by_contra hc; push_neg at hc; nlinarith
  have h2 : -(2 * (b ⬝ᵥ Hm n *ᵥ a)) ≤ ∑ i, a i ^ 2 + ∑ i, b i ^ 2 := by
    by_contra hc; push_neg at hc; nlinarith
  rcases abs_cases (b ⬝ᵥ Hm n *ᵥ a) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end Hil

/-! ## Part 3: no constant works (unbounded ratio) -/

namespace GNR

open Hil
open scoped Matrix.Norms.L2Operator

lemma Z_mul_Nn {k m : Type*} [Fintype k] [Fintype m] [DecidableEq k] [DecidableEq m]
    (p : k → ℝ) (q : m → ℝ) (Y : Matrix m k ℝ) : Z p Y * Nn q Y = 0 := by
  have h : (U Y)ᵀ * W Y = 0 := by
    have := congrArg Matrix.transpose (WtU Y); rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  simp only [Z, Nn, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((U Y)ᵀ), h]; simp

lemma Nn_posSemidef {k m : Type*} [Fintype k] [Fintype m] [DecidableEq k] [DecidableEq m]
    (q : m → ℝ) (Y : Matrix m k ℝ) (hq : ∀ j, 0 ≤ q j) : (Nn q Y).PosSemidef := by
  unfold Nn
  have := (posSemidef_diagonal_iff.2 hq).mul_mul_conjTranspose_same (W Y)
  simpa [conjTranspose_eq_transpose_of_trivial] using this

lemma opNorm_le_of_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x : κ → ℝ, ∑ i, (A *ᵥ x) i ^ 2 ≤ c ^ 2 * ∑ j, x j ^ 2) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt (h _)

/-- `R` has norm at most `ε` whenever `‖X‖ ≤ 1` in the sense of sums of squares. -/
theorem R_upper' {k m : Type*} [Fintype k] [Fintype m] [DecidableEq k] [DecidableEq m]
    (p : k → ℝ) (q : m → ℝ) (Y : Matrix m k ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (X : Matrix m k ℝ)
    (hY : Y * diagonal p + diagonal q * Y = ε • X)
    (hX : ∀ x : k → ℝ, ∑ j, (X *ᵥ x) j ^ 2 ≤ ∑ i, x i ^ 2) : ‖R p q Y‖ ≤ ε := by
  apply opNorm_le_of_sq _ ε hε
  intro x
  rw [R_eq, hY]
  have : (fromRows (0 : Matrix k k ℝ) (ε • X)) *ᵥ x = Sum.elim (0 : k → ℝ) (ε • (X *ᵥ x)) := by
    ext (i | j)
    · simp [mulVec, dotProduct, fromRows_apply_inl]
    · simp [mulVec, dotProduct, fromRows_apply_inr, Matrix.smul_apply, Finset.mul_sum, mul_assoc]
  rw [this, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, zero_add, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hX x) (sq_nonneg ε)

/-- The (transposed) Hilbert matrix has norm at most one, in sums of squares. -/
lemma Ht_bound (n : ℕ) (x : Fin n → ℝ) : ∑ j, ((Hm n)ᵀ *ᵥ x) j ^ 2 ≤ ∑ i, x i ^ 2 := by
  set b := (Hm n)ᵀ *ᵥ x
  have h := hilbert_bil b x
  have e : x ⬝ᵥ (Hm n *ᵥ b) = ∑ j, b j ^ 2 := by
    rw [dotProduct_mulVec, ← mulVec_transpose]; simp [b, dotProduct, sq]
  rw [e, abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)] at h
  linarith

lemma Hm_abs (n : ℕ) (i j : Fin n) : |Hm n i j| ≤ 1 := by
  unfold Hm
  split_ifs with h
  · simp
  · have hne : (i:ℝ) - j ≠ 0 := by
      intro h'; apply h; ext; exact_mod_cast (by linarith : (i.val:ℝ) = j.val)
    have h1 : (1:ℝ) ≤ |(i:ℝ) - j| := by
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => h (Fin.ext e)) with hl | hl
      · have : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast hl
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast hl
        rw [abs_of_pos (by linarith)]; linarith
    rw [abs_div, abs_one, abs_mul, abs_of_pos pi_pos, div_le_one (by positivity)]
    nlinarith [pi_gt_three]

lemma Hm_pos (n : ℕ) (i j : Fin n) (h : j < i) : 0 ≤ Hm n i j := by
  unfold Hm
  rw [if_neg (ne_of_gt h)]
  have : (j.val:ℝ) < i.val := by exact_mod_cast h
  have : 0 < π * ((i:ℝ) - j) := mul_pos pi_pos (by simp only [sub_pos]; exact_mod_cast h)
  positivity

lemma inner_harm (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, (if j < i then Hm n i j else 0) = (harmonic i.val : ℝ) / π := by
  have e : ∀ j : Fin n, (if j < i then Hm n i j else 0) =
      (fun t : ℕ => if t < i.val then 1 / (π * ((i.val:ℝ) - t)) else 0) j.val := by
    intro j
    simp only [Hm]
    by_cases h : j < i
    · have h' : j.val < i.val := h
      simp [h, h', ne_of_gt h]
    · have h' : ¬ j.val < i.val := h
      simp [h, h']
  rw [Finset.sum_congr rfl (fun j _ => e j), Fin.sum_univ_eq_sum_range
    (fun t : ℕ => if t < i.val then 1 / (π * ((i.val:ℝ) - t)) else 0) n]
  have hsplit : Finset.range n = Finset.range i.val ∪ Finset.Ico i.val n := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) i.isLt.le]
  rw [hsplit, Finset.sum_union (by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  rw [Finset.sum_eq_zero (s := Finset.Ico i.val n) (fun t ht => by
    simp only [Finset.mem_Ico] at ht; simp [not_lt.2 ht.1]), add_zero]
  rw [Finset.sum_congr rfl (fun t ht => by
    simp only [Finset.mem_range] at ht; rw [if_pos ht])]
  rw [← Finset.sum_range_reflect, harmonic, Rat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [Finset.mem_range] at ht
  have : ((i.val - 1 - t : ℕ):ℝ) = (i.val:ℝ) - 1 - t := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [this]; push_cast
  rw [show (i.val:ℝ) - (i.val - 1 - t) = t + 1 by ring]
  field_simp

lemma harm_mono {a b : ℕ} (h : a ≤ b) : (harmonic a : ℝ) ≤ harmonic b := by
  have : harmonic a ≤ harmonic b := by
    unfold harmonic
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by positivity)
  exact_mod_cast this

lemma harm_sum (N : ℕ) : (N:ℝ) * harmonic N ≤ ∑ i : Fin (2*N), (harmonic i.val : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun t => (harmonic t : ℝ)) (2*N)]
  have hsplit : Finset.range (2*N) = Finset.range N ∪ Finset.Ico N (2*N) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
  rw [hsplit, Finset.sum_union (by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  have h0 : 0 ≤ ∑ t ∈ Finset.range N, (harmonic t : ℝ) :=
    Finset.sum_nonneg fun t _ => by simpa using harm_mono (Nat.zero_le t)
  have h1 : ∑ t ∈ Finset.Ico N (2*N), (harmonic N : ℝ) ≤ ∑ t ∈ Finset.Ico N (2*N), (harmonic t : ℝ) :=
    Finset.sum_le_sum fun t ht => by
      simp only [Finset.mem_Ico] at ht
      exact harm_mono ht.1
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
  rw [show 2 * N - N = N by omega] at h1
  linarith

lemma key_arith (ε N H Sh S e : ℝ) (hε : 0 < ε) (hN : 1 ≤ N) (hhs : N * H ≤ Sh)
    (hlow : Sh / π - 1 ≤ S) (hE : 2 * (ε * S) ≤ e * (2 * (2 * N))) :
    ε * (H / (2 * π) - 1) ≤ e := by
  have h1 : N * H / π ≤ Sh / π := div_le_div_of_nonneg_right hhs pi_pos.le
  have h2 : ε * (N * H / π - 1) ≤ e * (2 * N) := by nlinarith
  have h3 : ε * (H / (2 * π) - 1) * (2 * N) ≤ ε * (N * H / π - 1) := by
    have e1 : ε * (H / (2 * π) - 1) * (2 * N) = ε * (N * H / π - 1) - ε * (2 * N - 1) := by
      field_simp; ring
    rw [e1]; nlinarith
  have h4 : ε * (H / (2 * π) - 1) * (2 * N) ≤ e * (2 * N) := le_trans h3 h2
  exact le_of_mul_le_mul_right h4 (by linarith)

/-- **No constant works.** For every real `δ` there are a size `n`, positive weights `p`, `q` and a
matrix `Y` such that, for `A = A p q Y` (a real symmetric `2n × 2n` matrix) with `V̂` the first `n`
coordinate vectors: `Λ̂ = V̂ᵀAV̂ ≻ 0`, the complementary block `V̂⊥ᵀAV̂⊥ ≺ 0`,
`A = Z − N′` with `Z, N′ ⪰ 0` and `Z N′ = 0` (so `Z` is the positive part of `A`, and it is also
the Frobenius-nearest PSD matrix), and `‖V̂Λ̂V̂ᵀ − Z‖₂² > δ ‖AV̂ − V̂Λ̂‖₂²`. -/
theorem gnr_no_constant (δ : ℝ) :
    ∃ (n : ℕ) (p q : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ),
      (Lam p q Y).PosDef ∧ (-D p q Y).PosDef ∧
      A p q Y = Z p Y - Nn q Y ∧ (Z p Y).PosSemidef ∧ (Nn q Y).PosSemidef ∧ Z p Y * Nn q Y = 0 ∧
      (∀ S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, S.PosSemidef →
        frob (A p q Y - S) ≥ frob (A p q Y - Z p Y) + frob (Z p Y - S)) ∧
      E p q Y = (Vh (Fin n) (Fin n)) * Lam p q Y * (Vh (Fin n) (Fin n))ᵀ - Z p Y ∧
      δ * ‖R p q Y‖ ^ 2 < ‖E p q Y‖ ^ 2 := by
  set T := max δ 1 with hT
  have hT1 : 1 ≤ T := le_max_right _ _
  set N : ℕ := ⌈Real.exp (2 * π * (Real.sqrt T + 1))⌉₊ with hN
  have hNpos : 1 ≤ N := by
    rw [hN, Nat.one_le_ceil_iff]; exact Real.exp_pos _
  have hlog : 2 * π * (Real.sqrt T + 1) < harmonic N := by
    have h1 := log_add_one_le_harmonic N
    have h2 : Real.exp (2 * π * (Real.sqrt T + 1)) < (N:ℝ) + 1 := by
      have := Nat.le_ceil (Real.exp (2 * π * (Real.sqrt T + 1))); rw [← hN] at this; linarith
    have h3 : 2 * π * (Real.sqrt T + 1) < Real.log ((N:ℝ) + 1) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]; exact h2
    push_cast at h1; linarith
  set n := 2 * N with hn
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hNpos
  have hn2 : (2:ℝ) ≤ n := by rw [hn]; push_cast; linarith
  set K : ℝ := (n:ℝ) ^ 2 with hK
  have hK4 : 4 ≤ K := by rw [hK]; nlinarith
  have hK1 : 1 ≤ K := by linarith
  set ε : ℝ := 1 / (2 * n) with hε
  have hεpos : 0 < ε := by positivity
  let p : Fin n → ℝ := fun i => K ^ (2 * i.val + 1)
  let q : Fin n → ℝ := fun j => K ^ (2 * j.val)
  let X : Matrix (Fin n) (Fin n) ℝ := (Hm n)ᵀ
  let Y := Yof p q ε X
  have hp0 : ∀ i, K ≤ p i := fun i => by
    show K ≤ K ^ (2 * i.val + 1)
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ _ := pow_le_pow_right₀ hK1 (by omega)
  have hq0 : ∀ j, 1 ≤ q j := fun j => one_le_pow₀ hK1
  have hp : ∀ i, 0 ≤ p i := fun i => by linarith [hp0 i]
  have hq : ∀ j, 0 ≤ q j := fun j => by linarith [hq0 j]
  have hpq : ∀ i j, 0 < p i + q j := fun i j => by linarith [hp0 i, hq0 j]
  have hYs := Yof_spec p q ε X hpq
  have hXsq : ∑ j, ∑ i, X j i ^ 2 ≤ (n:ℝ) ^ 2 := by
    have : ∀ j i, X j i ^ 2 ≤ 1 := fun j i => by
      have := Hm_abs n i j
      simp only [X, transpose_apply]; nlinarith [abs_nonneg (Hm n i j), sq_abs (Hm n i j)]
    calc ∑ j, ∑ i, X j i ^ 2 ≤ ∑ j : Fin n, ∑ i : Fin n, (1:ℝ) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => this j i
      _ = (n:ℝ) ^ 2 := by simp [sq]
  have hεn : ε ^ 2 * (n:ℝ) ^ 2 = 1 / 4 := by rw [hε]; field_simp; ring
  have hb1 := bound_q p q ε K (by linarith) X hp0 hq
  have hb2 := bound_p p q ε 1 one_pos X hq0 hp
  have hL : ∑ j, q j * ∑ i, Y j i ^ 2 < K := by
    have : ε ^ 2 * (∑ j, ∑ i, X j i ^ 2) / K ≤ 1 / 4 / K := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      rw [← hεn]; exact mul_le_mul_of_nonneg_left hXsq (sq_nonneg ε)
    have h2 : 1 / 4 / K < K := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact lt_of_le_of_lt (le_trans hb1 this) h2
  have hD : ∑ i, p i * ∑ j, Y j i ^ 2 < 1 := by
    have : ε ^ 2 * (∑ j, ∑ i, X j i ^ 2) / 1 ≤ 1 / 4 := by
      rw [div_one, ← hεn]; exact mul_le_mul_of_nonneg_left hXsq (sq_nonneg ε)
    linarith
  refine ⟨n, p, q, Y, Lam_posDef p q Y K hp0 hq hL, D_negDef p q Y 1 hq0 hp hD, rfl,
    (projection p q Y hp hq).1, Nn_posSemidef q Y hq, Z_mul_Nn p q Y,
    (projection p q Y hp hq).2, rfl, ?_⟩
  -- upper bound on ‖R‖
  have hR : ‖R p q Y‖ ≤ ε := R_upper' p q Y ε hεpos.le X hYs (Ht_bound n)
  -- lower bound on ‖E‖ with the all-ones vectors
  let one : Fin n → ℝ := fun _ => 1
  have hE := E_lower p q Y hp hq one one
  have hs : one ⬝ᵥ one + one ⬝ᵥ one = 2 * n := by simp [one, dotProduct]; ring
  -- entrywise lower bound
  have hterm : ∀ j i : Fin n, (if j < i then Hm n i j else 0) - 1 / K ≤ X j i * (p i / (p i + q j)) := by
    intro j i
    have hpi := hp0 i; have hqj := hq0 j
    have hsum : 0 < p i + q j := hpq i j
    rcases lt_trichotomy j i with hji | hji | hji
    · rw [if_pos hji]
      have hX0 : 0 ≤ X j i := Hm_pos n i j hji
      have hX1 : X j i ≤ 1 := le_trans (le_abs_self _) (Hm_abs n i j)
      have hqp : K * q j ≤ p i := by
        show K * K ^ (2 * j.val) ≤ K ^ (2 * i.val + 1)
        rw [← pow_succ']; exact pow_le_pow_right₀ hK1 (by have : j.val < i.val := hji; omega)
      have hfrac : q j / (p i + q j) ≤ 1 / K := by
        rw [div_le_div_iff₀ hsum (by linarith)]; nlinarith
      have e : X j i * (p i / (p i + q j)) = X j i - X j i * (q j / (p i + q j)) := by
        field_simp; ring
      rw [e]
      have : X j i * (q j / (p i + q j)) ≤ 1 / K := by
        calc X j i * (q j / (p i + q j)) ≤ 1 * (1 / K) :=
              mul_le_mul hX1 hfrac (div_nonneg (hq j) hsum.le) zero_le_one
          _ = 1 / K := one_mul _
      show Hm n i j - 1 / K ≤ _
      have : X j i = Hm n i j := rfl
      linarith
    · subst hji
      simp [X, Hm]; positivity
    · rw [if_neg (not_lt.2 hji.le)]
      have hX1 : -1 ≤ X j i := (abs_le.1 (Hm_abs n i j)).1
      have hpq' : K * p i ≤ q j := by
        show K * K ^ (2 * i.val + 1) ≤ K ^ (2 * j.val)
        rw [← pow_succ']; exact pow_le_pow_right₀ hK1 (by have : i.val < j.val := hji; omega)
      have hfrac : p i / (p i + q j) ≤ 1 / K := by
        rw [div_le_div_iff₀ hsum (by linarith)]; nlinarith
      have hf0 : 0 ≤ p i / (p i + q j) := div_nonneg (hp i) hsum.le
      nlinarith
  have hval : one ⬝ᵥ (Y * diagonal p) *ᵥ one = ε * ∑ j, ∑ i, X j i * (p i / (p i + q j)) := by
    simp only [one, dotProduct, mulVec, mul_diagonal, Y, Yof, one_mul, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hlow : (∑ i : Fin n, (harmonic i.val : ℝ)) / π - (n:ℝ) ^ 2 / K ≤
      ∑ j, ∑ i, X j i * (p i / (p i + q j)) := by
    have h1 : ∑ j : Fin n, ∑ i : Fin n, ((if j < i then Hm n i j else 0) - 1 / K) ≤
        ∑ j, ∑ i, X j i * (p i / (p i + q j)) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hterm j i
    have h2 : ∑ j : Fin n, ∑ i : Fin n, ((if j < i then Hm n i j else 0) - 1 / K) =
        (∑ i : Fin n, (harmonic i.val : ℝ)) / π - (n:ℝ) ^ 2 / K := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => inner_harm n i), ← Finset.sum_div]
      ring
    linarith
  have hKn : (n:ℝ) ^ 2 / K = 1 := by rw [hK]; field_simp
  have hhs := harm_sum N
  -- combine
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  have hnN : (n:ℝ) = 2 * N := by rw [hn]; push_cast; ring
  have key : ε * (harmonic N / (2 * π) - 1) ≤ ‖E p q Y‖ := by
    rw [hval, hs, hnN] at hE
    rw [hKn] at hlow
    exact key_arith ε N (harmonic N) _ _ _ hεpos hN1 hhs hlow hE
  have hsT : Real.sqrt T < harmonic N / (2 * π) - 1 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]; linarith
  have hsq0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hRn := norm_nonneg (R p q Y)
  have hEn := norm_nonneg (E p q Y)
  have hc : ε * Real.sqrt T < ‖E p q Y‖ := lt_of_lt_of_le (mul_lt_mul_of_pos_left hsT hεpos) key
  have hT' : T * ε ^ 2 < ‖E p q Y‖ ^ 2 := by
    have : (ε * Real.sqrt T) ^ 2 < ‖E p q Y‖ ^ 2 := pow_lt_pow_left₀ hc (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by linarith), mul_comm] at this
  have hRsq : ‖R p q Y‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hRn hR 2
  have hδT : δ ≤ T := le_max_left _ _
  calc δ * ‖R p q Y‖ ^ 2 ≤ T * ‖R p q Y‖ ^ 2 := mul_le_mul_of_nonneg_right hδT (sq_nonneg _)
    _ ≤ T * ε ^ 2 := mul_le_mul_of_nonneg_left hRsq (by linarith)
    _ < _ := hT'

end GNR
