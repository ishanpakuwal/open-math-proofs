import Mathlib
open Matrix Finset
open scoped InnerProductSpace

namespace CommutatorDiscrepancy

variable {n : ℕ}

/-- the singular values, in decreasing order, from index 0 (Mathlib's `LinearMap.singularValues`) -/
noncomputable def sv (X : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) : ℝ := (toEuclideanLin X).singularValues i

/-- the Ky Fan norm: the sum of the `k` largest singular values -/
noncomputable def kyFan (X : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℝ := ∑ i ∈ range k, sv X i

/-- `s_k(A) = min_α ‖A - α I‖_(k)` -/
noncomputable def discNorm (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℝ := ⨅ α : ℂ, kyFan (A - α • (1 : Matrix (Fin n) (Fin n) ℂ)) k

/-- the discrepancy values, from index 0 -/
noncomputable def disc (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℝ := discNorm A (k + 1) - discNorm A k

lemma sv_nonneg (X : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) : 0 ≤ sv X i := LinearMap.singularValues_nonneg _ _

lemma sv_antitone (X : Matrix (Fin n) (Fin n) ℂ) : Antitone (sv X) := LinearMap.singularValues_antitone _

lemma kyFan_nonneg (X : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : 0 ≤ kyFan X k := sum_nonneg fun i _ => sv_nonneg X i

lemma bdd (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    BddBelow (Set.range fun α : ℂ => kyFan (A - α • (1 : Matrix (Fin n) (Fin n) ℂ)) k) :=
  ⟨0, by rintro _ ⟨α, rfl⟩; exact kyFan_nonneg _ _⟩

lemma discNorm_le (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (α : ℂ) : discNorm A k ≤ kyFan (A - α • (1 : Matrix (Fin n) (Fin n) ℂ)) k :=
  ciInf_le (bdd A k) α

lemma discNorm_zero (A : Matrix (Fin n) (Fin n) ℂ) : discNorm A 0 = 0 := by simp [discNorm, kyFan]

/-- the discrepancy values are nonnegative -/
lemma disc_nonneg (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : 0 ≤ disc A k := by
  unfold disc
  rw [sub_nonneg]
  refine le_ciInf fun α => (discNorm_le A k α).trans ?_
  rw [kyFan, kyFan, sum_range_succ]; linarith [sv_nonneg (A - α • (1 : Matrix (Fin n) (Fin n) ℂ)) k]

/-- the discrepancy values are automatically in decreasing order -/
lemma disc_antitone (A : Matrix (Fin n) (Fin n) ℂ) : Antitone (disc A) := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold disc
  have : (discNorm A k + discNorm A (k + 2)) / 2 ≤ discNorm A (k + 1) := by
    refine le_ciInf fun α => ?_
    have h1 := discNorm_le A k α
    have h2 := discNorm_le A (k + 2) α
    have h3 := sv_antitone (A - α • (1 : Matrix (Fin n) (Fin n) ℂ)) (Nat.le_succ k)
    rw [kyFan, sum_range_succ, sum_range_succ] at h2
    rw [kyFan, sum_range_succ]
    rw [kyFan] at h1
    simp only [Nat.succ_eq_add_one] at h3
    linarith
  rw [show k + 1 + 1 = k + 2 from rfl]
  linarith

/-- the squares of the singular values are the eigenvalues of `Xᴴ X` -/
lemma sv_det (X : Matrix (Fin n) (Fin n) ℂ) (x : ℝ) :
    ((∏ i ∈ range n, (x - sv X i ^ 2) : ℝ) : ℂ) = ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Xᴴ * X).det := by
  have hH : (Xᴴ * X).IsHermitian := isHermitian_conjTranspose_mul_self X
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := finrank_euclideanSpace
  have h1 : ∀ i : Fin (Fintype.card (Fin n)), sv X i ^ 2 = hH.eigenvalues₀ i := by
    intro i
    unfold sv
    rw [LinearMap.sq_singularValues_fin _ hn i]
    have e : toEuclideanLin (Xᴴ * X) = (toEuclideanLin X).adjoint ∘ₗ toEuclideanLin X := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]
      ext v; simp [toEuclideanLin, Matrix.mulVec_mulVec]
    unfold IsHermitian.eigenvalues₀
    simp only [e]
  have h2 : ∏ i ∈ range n, (x - sv X i ^ 2) = ∏ i, (x - hH.eigenvalues i) := by
    unfold IsHermitian.eigenvalues
    rw [Equiv.prod_comp ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm : Fin n ≃ Fin (Fintype.card (Fin n))) (fun j => x - hH.eigenvalues₀ j)]
    simp only [← h1]
    rw [Fin.prod_univ_eq_prod_range (fun i => x - sv X i ^ 2), Fintype.card_fin]
  have h3 := congrArg (Polynomial.eval (x : ℂ)) hH.charpoly_eq
  rw [Matrix.eval_charpoly, Polynomial.eval_prod] at h3
  rw [h2, smul_one_eq_diagonal, ← Matrix.scalar_apply, h3]; push_cast
  simp

/-! ### Locating the singular values of a 3 × 3 matrix -/

lemma locate_upper {a b c u v w : ℝ} (h1 : b ≤ a) (h2 : c ≤ b) (hwv : w < v) (hvu : v < u)
    (pu : 0 < (u - a) * (u - b) * (u - c)) (pv : (v - a) * (v - b) * (v - c) < 0)
    (pw : 0 < (w - a) * (w - b) * (w - c)) : a < u ∧ b < v ∧ c < w := by
  have sgn : ∀ x, x ≤ c → (x - a) * (x - b) * (x - c) ≤ 0 := fun x hx => by
    have := mul_nonneg (mul_nonneg (show 0 ≤ a - x by linarith) (show 0 ≤ b - x by linarith)) (show 0 ≤ c - x by linarith)
    linarith [show (x - a) * (x - b) * (x - c) = -((a - x) * (b - x) * (c - x)) by ring]
  have mid : ∀ x, c ≤ x → x ≤ b → 0 ≤ (x - a) * (x - b) * (x - c) := fun x hx hx' => by
    have := mul_nonneg (mul_nonneg (show 0 ≤ a - x by linarith) (show 0 ≤ b - x by linarith)) (show 0 ≤ x - c by linarith)
    linarith [show (x - a) * (x - b) * (x - c) = (a - x) * (b - x) * (x - c) by ring]
  have top : ∀ x, b ≤ x → x ≤ a → (x - a) * (x - b) * (x - c) ≤ 0 := fun x hx hx' => by
    have := mul_nonneg (mul_nonneg (show 0 ≤ a - x by linarith) (show 0 ≤ x - b by linarith)) (show 0 ≤ x - c by linarith)
    linarith [show (x - a) * (x - b) * (x - c) = -((a - x) * (x - b) * (x - c)) by ring]
  have hc : c < w := by by_contra h; exact absurd (sgn w (not_lt.1 h)) (not_le.2 pw)
  have hb : b < v := by by_contra h; exact absurd (mid v (by linarith) (not_lt.1 h)) (not_le.2 pv)
  have ha : a < u := by by_contra h; exact absurd (top u (by linarith) (not_lt.1 h)) (not_le.2 pu)
  exact ⟨ha, hb, hc⟩

lemma locate_lower {a b c u v w : ℝ} (h1 : b ≤ a) (h2 : c ≤ b) (hwv : w < v) (hvu : v < u)
    (pu : (u - a) * (u - b) * (u - c) < 0) (pv : 0 < (v - a) * (v - b) * (v - c))
    (pw : (w - a) * (w - b) * (w - c) < 0) : u < a ∧ v < b ∧ w < c := by
  have big : ∀ x, a ≤ x → 0 ≤ (x - a) * (x - b) * (x - c) := fun x hx =>
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have mid : ∀ x, c ≤ x → x ≤ b → 0 ≤ (x - a) * (x - b) * (x - c) := fun x hx hx' => by
    have := mul_nonneg (mul_nonneg (show 0 ≤ a - x by linarith) (show 0 ≤ b - x by linarith)) (show 0 ≤ x - c by linarith)
    linarith [show (x - a) * (x - b) * (x - c) = (a - x) * (b - x) * (x - c) by ring]
  have top : ∀ x, b ≤ x → x ≤ a → (x - a) * (x - b) * (x - c) ≤ 0 := fun x hx hx' => by
    have := mul_nonneg (mul_nonneg (show 0 ≤ a - x by linarith) (show 0 ≤ x - b by linarith)) (show 0 ≤ x - c by linarith)
    linarith [show (x - a) * (x - b) * (x - c) = -((a - x) * (x - b) * (x - c)) by ring]
  have ha : u < a := by by_contra h; exact absurd (big u (not_lt.1 h)) (not_le.2 pu)
  have hb : v < b := by by_contra h; exact absurd (top v (not_lt.1 h) (by linarith)) (not_le.2 pv)
  have hc : w < c := by by_contra h; exact absurd (mid w (not_lt.1 h) (by linarith)) (not_le.2 pw)
  exact ⟨ha, hb, hc⟩

lemma sq_mono {X : Matrix (Fin 3) (Fin 3) ℂ} : sv X 1 ^ 2 ≤ sv X 0 ^ 2 ∧ sv X 2 ^ 2 ≤ sv X 1 ^ 2 :=
  ⟨pow_le_pow_left₀ (sv_nonneg _ _) (sv_antitone X (by norm_num)) 2,
   pow_le_pow_left₀ (sv_nonneg _ _) (sv_antitone X (by norm_num)) 2⟩

lemma cubic {X : Matrix (Fin 3) (Fin 3) ℂ} {e1 e2 e3 : ℝ}
    (h : ∀ x : ℝ, ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Xᴴ * X).det = ((x ^ 3 - e1 * x ^ 2 + e2 * x - e3 : ℝ) : ℂ)) (x : ℝ) :
    (x - sv X 0 ^ 2) * (x - sv X 1 ^ 2) * (x - sv X 2 ^ 2) = x ^ 3 - e1 * x ^ 2 + e2 * x - e3 := by
  have h1 := sv_det X x
  rw [h x] at h1
  have := Complex.ofReal_injective h1
  rw [← this]; simp [prod_range_succ]

lemma upper {X : Matrix (Fin 3) (Fin 3) ℂ} {e1 e2 e3 : ℝ}
    (h : ∀ x : ℝ, ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Xᴴ * X).det = ((x ^ 3 - e1 * x ^ 2 + e2 * x - e3 : ℝ) : ℂ))
    {u v w : ℝ} (hw : 0 < w) (hwv : w < v) (hvu : v < u)
    (pu : 0 < (u ^ 2) ^ 3 - e1 * (u ^ 2) ^ 2 + e2 * u ^ 2 - e3)
    (pv : (v ^ 2) ^ 3 - e1 * (v ^ 2) ^ 2 + e2 * v ^ 2 - e3 < 0)
    (pw : 0 < (w ^ 2) ^ 3 - e1 * (w ^ 2) ^ 2 + e2 * w ^ 2 - e3) : sv X 0 < u ∧ sv X 1 < v ∧ sv X 2 < w := by
  rw [← cubic h] at pu pv pw
  obtain ⟨a, b, c⟩ := locate_upper sq_mono.1 sq_mono.2 (by nlinarith) (by nlinarith) pu pv pw
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (by linarith) a, lt_of_pow_lt_pow_left₀ 2 (by linarith) b, lt_of_pow_lt_pow_left₀ 2 hw.le c⟩

lemma lower {X : Matrix (Fin 3) (Fin 3) ℂ} {e1 e2 e3 : ℝ}
    (h : ∀ x : ℝ, ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Xᴴ * X).det = ((x ^ 3 - e1 * x ^ 2 + e2 * x - e3 : ℝ) : ℂ))
    {u v w : ℝ} (hw : 0 < w) (hwv : w < v) (hvu : v < u)
    (pu : (u ^ 2) ^ 3 - e1 * (u ^ 2) ^ 2 + e2 * u ^ 2 - e3 < 0)
    (pv : 0 < (v ^ 2) ^ 3 - e1 * (v ^ 2) ^ 2 + e2 * v ^ 2 - e3)
    (pw : (w ^ 2) ^ 3 - e1 * (w ^ 2) ^ 2 + e2 * w ^ 2 - e3 < 0) : u < sv X 0 ∧ v < sv X 1 ∧ w < sv X 2 := by
  rw [← cubic h] at pu pv pw
  obtain ⟨a, b, c⟩ := locate_lower sq_mono.1 sq_mono.2 (by nlinarith) (by nlinarith) pu pv pw
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (sv_nonneg _ _) a, lt_of_pow_lt_pow_left₀ 2 (sv_nonneg _ _) b,
    lt_of_pow_lt_pow_left₀ 2 (sv_nonneg _ _) c⟩

/-! ### The counterexample -/

open Complex in
def A : Matrix (Fin 3) (Fin 3) ℂ :=
  !![13 + 8 * I, -7 + 15 * I, -3 + 24 * I; 3 + 3 * I, 1 + 8 * I, -6 + 21 * I; -6 - 13 * I, -22 * I, 30 - 5 * I]

open Complex in
def B : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-9 - 24 * I, -9 - 8 * I, -10 - 17 * I; -10 + 3 * I, -26 - 11 * I, 9 - 17 * I; -21 - 3 * I, -6 + 18 * I, 39 + 7 * I]

open Complex in
lemma comm_eq : A * B - B * A = !![324 - 847 * I, -224 - 860 * I, -527 + 1613 * I; 674 - 432 * I, 4 + 84 * I, -745 + 2035 * I;
    -373 + 1216 * I, -578 + 2489 * I, -328 + 763 * I] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> simp <;> ring

/-- expansion of the characteristic polynomial from real and imaginary parts -/
lemma det_expand (X : Matrix (Fin 3) (Fin 3) ℂ) (p q : Fin 3 → Fin 3 → ℝ) (hX : ∀ i j, X i j = p i j + q i j * Complex.I)
    (e1 e2 e3 : ℝ)
    (h : ∀ x : ℝ, let P := fun i j => (if i = j then x else 0) - ∑ k, (p k i * p k j + q k i * q k j)
      let Q := fun i j => - ∑ k, (p k i * q k j - q k i * p k j)
      (!![(⟨P 0 0, Q 0 0⟩ : ℂ), ⟨P 0 1, Q 0 1⟩, ⟨P 0 2, Q 0 2⟩; ⟨P 1 0, Q 1 0⟩, ⟨P 1 1, Q 1 1⟩, ⟨P 1 2, Q 1 2⟩;
        ⟨P 2 0, Q 2 0⟩, ⟨P 2 1, Q 2 1⟩, ⟨P 2 2, Q 2 2⟩] : Matrix (Fin 3) (Fin 3) ℂ).det
        = ((x ^ 3 - e1 * x ^ 2 + e2 * x - e3 : ℝ) : ℂ)) (x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Xᴴ * X).det = ((x ^ 3 - e1 * x ^ 2 + e2 * x - e3 : ℝ) : ℂ) := by
  rw [← h x]
  congr 1
  ext i j
  apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hX, Matrix.one_apply] <;> ring

lemma det_A1 (x : ℝ) : ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (A - ((16 : ℂ) + 4 * Complex.I) • 1)ᴴ * (A - ((16 : ℂ) + 4 * Complex.I) • 1)).det
    = ((x ^ 3 - (2586) * x ^ 2 + (1098562) * x - (47006458) : ℝ) : ℂ) := by
  refine det_expand _ (![![13 - 16, -7, -3], ![3, 1 - 16, -6], ![-6, 0, 30 - 16]]) (![![8 - 4, 15, 24], ![3, 8 - 4, 21], ![-13, -22, -5 - 4]]) (fun i j => ?_) _ _ _ (fun x => ?_) x
  · fin_cases i <;> fin_cases j <;> simp [A, Matrix.one_apply] <;> ring
  · intro P Q
    rw [Matrix.det_fin_three]
    simp only [P, Q, Fin.sum_univ_three]
    apply Complex.ext
    · rw [Complex.ofReal_re]; simp; ring
    · rw [Complex.ofReal_im]; simp; ring

lemma s_A1 : discNorm A 1 ≤ 909/20 := by
  obtain ⟨h0, h1, h2⟩ := upper det_A1 (u := 909/20) (v := 87/4) (w := 1389/200) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine (discNorm_le A 1 ((16 : ℂ) + 4 * Complex.I)).trans ?_
  simp only [kyFan, sum_range_succ, range_zero, sum_empty]
  linarith

lemma det_A2 (x : ℝ) : ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (A - ((25 : ℂ) + 3 * Complex.I) • 1)ᴴ * (A - ((25 : ℂ) + 3 * Complex.I) • 1)).det
    = ((x ^ 3 - (2902) * x ^ 2 + (1423438) * x - (186960050) : ℝ) : ℂ) := by
  refine det_expand _ (![![13 - 25, -7, -3], ![3, 1 - 25, -6], ![-6, 0, 30 - 25]]) (![![8 - 3, 15, 24], ![3, 8 - 3, 21], ![-13, -22, -5 - 3]]) (fun i j => ?_) _ _ _ (fun x => ?_) x
  · fin_cases i <;> fin_cases j <;> simp [A, Matrix.one_apply] <;> ring
  · intro P Q
    rw [Matrix.det_fin_three]
    simp only [P, Q, Fin.sum_univ_three]
    apply Complex.ext
    · rw [Complex.ofReal_re]; simp; ring
    · rw [Complex.ofReal_im]; simp; ring

lemma s_A2 : discNorm A 2 ≤ 6677/100 := by
  obtain ⟨h0, h1, h2⟩ := upper det_A2 (u := 9643/200) (v := 3711/200) (w := 153/10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine (discNorm_le A 2 ((25 : ℂ) + 3 * Complex.I)).trans ?_
  simp only [kyFan, sum_range_succ, range_zero, sum_empty]
  linarith

lemma det_A3 (x : ℝ) : ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (A - ((17/2 : ℂ) + 5/2 * Complex.I) • 1)ᴴ * (A - ((17/2 : ℂ) + 5/2 * Complex.I) • 1)).det
    = ((x ^ 3 - (5397/2) * x ^ 2 + (3853453/4) * x - (546005/8) : ℝ) : ℂ) := by
  refine det_expand _ (![![13 - 17/2, -7, -3], ![3, 1 - 17/2, -6], ![-6, 0, 30 - 17/2]]) (![![8 - 5/2, 15, 24], ![3, 8 - 5/2, 21], ![-13, -22, -5 - 5/2]]) (fun i j => ?_) _ _ _ (fun x => ?_) x
  · fin_cases i <;> fin_cases j <;> simp [A, Matrix.one_apply] <;> ring
  · intro P Q
    rw [Matrix.det_fin_three]
    simp only [P, Q, Fin.sum_univ_three]
    apply Complex.ext
    · rw [Complex.ofReal_re]; simp; ring
    · rw [Complex.ofReal_im]; simp; ring

lemma s_A3 : discNorm A 3 ≤ 13713/200 := by
  obtain ⟨h0, h1, h2⟩ := upper det_A3 (u := 9541/200) (v := 4117/200) (w := 11/40) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine (discNorm_le A 3 ((17/2 : ℂ) + 5/2 * Complex.I)).trans ?_
  simp only [kyFan, sum_range_succ, range_zero, sum_empty]
  linarith

lemma det_B1 (x : ℝ) : ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (B - ((7 : ℂ) + (-5) * Complex.I) • 1)ᴴ * (B - ((7 : ℂ) + (-5) * Complex.I) • 1)).det
    = ((x ^ 3 - (4733) * x ^ 2 + (6639900) * x - (2386211650) : ℝ) : ℂ) := by
  refine det_expand _ (![![-9 - 7, -9, -10], ![-10, -26 - 7, 9], ![-21, -6, 39 - 7]]) (![![-24 - (-5), -8, -17], ![3, -11 - (-5), -17], ![-3, 18, 7 - (-5)]]) (fun i j => ?_) _ _ _ (fun x => ?_) x
  · fin_cases i <;> fin_cases j <;> simp [B, Matrix.one_apply] <;> ring
  · intro P Q
    rw [Matrix.det_fin_three]
    simp only [P, Q, Fin.sum_univ_three]
    apply Complex.ext
    · rw [Complex.ofReal_re]; simp; ring
    · rw [Complex.ofReal_im]; simp; ring

lemma s_B1 : discNorm B 1 ≤ 2387/50 := by
  obtain ⟨h0, h1, h2⟩ := upper det_B1 (u := 2387/50) (v := 873/20) (w := 4691/200) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine (discNorm_le B 1 ((7 : ℂ) + (-5) * Complex.I)).trans ?_
  simp only [kyFan, sum_range_succ, range_zero, sum_empty]
  linarith

lemma det_B2 (x : ℝ) : ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (B - ((14 : ℂ) + (-2) * Complex.I) • 1)ᴴ * (B - ((14 : ℂ) + (-2) * Complex.I) • 1)).det
    = ((x ^ 3 - (5223) * x ^ 2 + (8058496) * x - (3784376018) : ℝ) : ℂ) := by
  refine det_expand _ (![![-9 - 14, -9, -10], ![-10, -26 - 14, 9], ![-21, -6, 39 - 14]]) (![![-24 - (-2), -8, -17], ![3, -11 - (-2), -17], ![-3, 18, 7 - (-2)]]) (fun i j => ?_) _ _ _ (fun x => ?_) x
  · fin_cases i <;> fin_cases j <;> simp [B, Matrix.one_apply] <;> ring
  · intro P Q
    rw [Matrix.det_fin_three]
    simp only [P, Q, Fin.sum_univ_three]
    apply Complex.ext
    · rw [Complex.ofReal_re]; simp; ring
    · rw [Complex.ofReal_im]; simp; ring

lemma s_B2 : discNorm B 2 ≤ 18243/200 := by
  obtain ⟨h0, h1, h2⟩ := upper det_B2 (u := 10741/200) (v := 3751/100) (w := 6111/200) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine (discNorm_le B 2 ((14 : ℂ) + (-2) * Complex.I)).trans ?_
  simp only [kyFan, sum_range_succ, range_zero, sum_empty]
  linarith

lemma det_B3 (x : ℝ) : ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (B - (((-12) : ℂ) + (-45/2) * Complex.I) • 1)ᴴ * (B - (((-12) : ℂ) + (-45/2) * Complex.I) • 1)).det
    = ((x ^ 3 - (22535/4) * x ^ 2 + (55088327/16) * x - (4139953/64) : ℝ) : ℂ) := by
  refine det_expand _ (![![-9 - (-12), -9, -10], ![-10, -26 - (-12), 9], ![-21, -6, 39 - (-12)]]) (![![-24 - (-45/2), -8, -17], ![3, -11 - (-45/2), -17], ![-3, 18, 7 - (-45/2)]]) (fun i j => ?_) _ _ _ (fun x => ?_) x
  · fin_cases i <;> fin_cases j <;> simp [B, Matrix.one_apply] <;> ring
  · intro P Q
    rw [Matrix.det_fin_three]
    simp only [P, Q, Fin.sum_univ_three]
    apply Complex.ext
    · rw [Complex.ofReal_re]; simp; ring
    · rw [Complex.ofReal_im]; simp; ring

lemma s_B3 : discNorm B 3 ≤ 3873/40 := by
  obtain ⟨h0, h1, h2⟩ := upper det_B3 (u := 14053/200) (v := 5283/200) (w := 29/200) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine (discNorm_le B 3 (((-12) : ℂ) + (-45/2) * Complex.I)).trans ?_
  simp only [kyFan, sum_range_succ, range_zero, sum_empty]
  linarith

lemma det_C (x : ℝ) : ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (A * B - B * A)ᴴ * (A * B - B * A)).det
    = ((x ^ 3 - 18672624 * x ^ 2 + 87115311699574 * x - 1063967059191331802 : ℝ) : ℂ) := by
  rw [comm_eq]
  refine det_expand _ (![![324, -224, -527], ![674, 4, -745], ![-373, -578, -328]]) (![![-847, -860, 1613], ![-432, 84, 2035], ![1216, 2489, 763]]) (fun i j => ?_) _ _ _ (fun x => ?_) x
  · fin_cases i <;> fin_cases j <;> simp <;> ring
  · intro P Q
    rw [Matrix.det_fin_three]
    simp only [P, Q, Fin.sum_univ_three]
    apply Complex.ext
    · rw [Complex.ofReal_re]; simp; ring
    · rw [Complex.ofReal_im]; simp; ring

lemma lhs : 6217 < kyFan (A * B - B * A) 3 := by
  obtain ⟨h0, h1, h2⟩ := lower det_C (u := 31203/10) (v := 2987) (w := 221/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [kyFan, sum_range_succ, range_zero, sum_empty]
  linarith

lemma rhs : 2 * ∑ i ∈ range 3, disc A i * disc B i ≤ 6214 := by
  have a1 := s_A1; have a2 := s_A2; have a3 := s_A3
  have b1 := s_B1; have b2 := s_B2; have b3 := s_B3
  have p := disc_antitone A (show 0 ≤ 1 by norm_num); have p' := disc_antitone A (show 1 ≤ 2 by norm_num)
  have q := disc_antitone B (show 0 ≤ 1 by norm_num); have q' := disc_antitone B (show 1 ≤ 2 by norm_num)
  have r := disc_nonneg B 2
  simp only [sum_range_succ, range_zero, sum_empty]
  unfold disc at *
  simp only [zero_add, Nat.reduceAdd, discNorm_zero, sub_zero] at *
  generalize discNorm A 1 = x1 at *
  generalize discNorm A 2 = x2 at *
  generalize discNorm A 3 = x3 at *
  generalize discNorm B 1 = y1 at *
  generalize discNorm B 2 = y2 at *
  generalize discNorm B 3 = y3 at *
  have m1 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ y1 - (y2 - y1) by linarith)
  have m2 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ (y2 - y1) - (y3 - y2) by linarith)
  have m3 := mul_le_mul_of_nonneg_right a3 r
  nlinarith

/-- **The conjecture of Habib Zadeh and Sra is false**, with `s_k(A) = min_α ‖A - αI‖_(k)`. -/
theorem conjecture_false : ¬ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ), k ≤ n →
    ∑ i ∈ range k, sv (A * B - B * A) i ≤ 2 * ∑ i ∈ range k, disc A i * disc B i := by
  intro h
  have h1 := h 3 A B 3 le_rfl
  have h2 := lhs
  have h3 := rhs
  rw [kyFan] at h2
  linarith

/-! ### The paper's own Definition 3.1 -/

/-- `x_1, …, x_k` is an orthonormal system -/
def OrthSystem {k : ℕ} (x : Fin k → Fin n → ℂ) : Prop := ∀ i j, star (x i) ⬝ᵥ x j = if i = j then 1 else 0

/-- Definition 3.1: `s_k(A)` is the maximum of `Σ Re ⟨A x_j, y_j⟩` over orthonormal systems `x`, `y`
of length `k` with `Σ ⟨x_j, y_j⟩ = 0` -/
noncomputable def paperNorm (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℝ :=
  sSup {r | ∃ x y : Fin k → Fin n → ℂ, OrthSystem x ∧ OrthSystem y ∧ ∑ j, star (y j) ⬝ᵥ x j = 0 ∧
    r = (∑ j, star (y j) ⬝ᵥ (A *ᵥ x j)).re}

noncomputable def paperDisc (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℝ := paperNorm A (k + 1) - paperNorm A k

lemma weights {n k : ℕ} {s : ℕ → ℝ} (hs : Antitone s) (h0 : ∀ i, 0 ≤ s i) {w : ℕ → ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∀ i, w i ≤ 1)
    (hw : ∑ i ∈ range n, w i ≤ k) : ∑ i ∈ range n, s i * w i ≤ ∑ i ∈ range k, s i := by
  have h1 : ∑ i ∈ range n, (s i - s k) * w i ≤ ∑ i ∈ range k, (s i - s k) := by
    calc ∑ i ∈ range n, (s i - s k) * w i ≤ ∑ i ∈ range n, if i < k then s i - s k else 0 := by
          refine sum_le_sum fun i _ => ?_
          split_ifs with h
          · have := hs h.le; nlinarith [w0 i, w1 i]
          · have := hs (not_lt.1 h); nlinarith [w0 i]
      _ = ∑ i ∈ (range n).filter (· < k), (s i - s k) := by rw [sum_filter]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun i hi => by simp at hi ⊢; exact hi.2)
          fun i hi _ => sub_nonneg.2 (hs (mem_range.1 hi).le)
  have h2 : ∑ i ∈ range n, s i * w i = ∑ i ∈ range n, (s i - s k) * w i + s k * ∑ i ∈ range n, w i := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have h3 : ∑ i ∈ range k, (s i - s k) = ∑ i ∈ range k, s i - k * s k := by simp [sum_sub_distrib]
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left hw (h0 k)]

/-- Ky Fan's inequality -/
theorem ky_fan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (T : E →ₗ[ℂ] E) {x y : Fin k → E} (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    (∑ j, ⟪y j, T (x j)⟫_ℂ).re ≤ ∑ i ∈ range k, T.singularValues i := by
  have hS := T.isSymmetric_adjoint_comp_self
  let b := hS.eigenvectorBasis hn
  let σ : ℕ → ℝ := T.singularValues
  have hσ0 : ∀ i, 0 ≤ σ i := T.singularValues_nonneg
  have hT : ∀ i l : Fin n, ⟪T (b i), T (b l)⟫_ℂ = if i = l then ((σ i ^ 2 : ℝ) : ℂ) else 0 := by
    intro i l
    have h1 : ⟪T (b i), T (b l)⟫_ℂ = ⟪b i, (T.adjoint ∘ₗ T) (b l)⟫_ℂ := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    have h2 : (T.adjoint ∘ₗ T) (b l) = ((hS.eigenvalues hn l : ℝ) : ℂ) • b l := hS.apply_eigenvectorBasis hn l
    rw [h1, h2, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
    split_ifs with h
    · subst h; rw [mul_one]; congr 1; exact (T.sq_singularValues_fin hn i).symm
    · simp
  let u : Fin n → E := fun i => ((σ i : ℂ))⁻¹ • T (b i)
  have hTu : ∀ i, T (b i) = (σ i : ℂ) • u i := by
    intro i
    by_cases h : σ i = 0
    · have h1 := hT i i
      rw [if_pos rfl, h] at h1
      have h2 : T (b i) = 0 := by rw [← inner_self_eq_zero (𝕜 := ℂ), h1]; simp
      simp [h, h2]
    · simp only [u]; rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h), one_smul]
  have huu : ∀ i l : Fin n, σ i ≠ 0 → ⟪u i, u l⟫_ℂ = if i = l then 1 else 0 := by
    intro i l h
    simp only [u, inner_smul_left, inner_smul_right, hT]
    split_ifs with hil
    · subst hil
      have : (σ i : ℂ) ≠ 0 := by exact_mod_cast h
      simp; field_simp
    · simp
  have hu1 : ∀ i, ‖u i‖ ^ 2 ≤ 1 := by
    intro i
    by_cases h : σ i = 0
    · simp [u, h]
    · have h1 := huu i i h
      rw [if_pos rfl] at h1
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1]; simp
  let c : Fin n → Fin k → ℝ := fun i j => ‖⟪b i, x j⟫_ℂ‖
  let t : Fin n → Fin k → ℝ := fun i j => ‖⟪y j, u i⟫_ℂ‖
  have hterm : ∀ j, (⟪y j, T (x j)⟫_ℂ).re ≤ ∑ i : Fin n, σ i * ((c i j ^ 2 + t i j ^ 2) / 2) := by
    intro j
    have h1 : T (x j) = ∑ i, ⟪b i, x j⟫_ℂ • T (b i) := by
      conv_lhs => rw [← b.sum_repr (x j)]
      simp [map_sum, b.repr_apply_apply]
    rw [h1, inner_sum, Complex.re_sum]
    refine sum_le_sum fun i _ => ?_
    rw [hTu, inner_smul_right, inner_smul_right]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ0 i)]
    have : c i j * t i j ≤ (c i j ^ 2 + t i j ^ 2) / 2 := by nlinarith [sq_nonneg (c i j - t i j)]
    calc _ = σ i * (c i j * t i j) := by simp only [c, t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (hσ0 i)
  have hcj : ∀ i, ∑ j, c i j ^ 2 ≤ 1 := by
    intro i
    have := hx.sum_inner_products_le (b i) (s := univ)
    simp only [b.orthonormal.1 i, one_pow] at this
    calc _ = ∑ j, ‖⟪x j, b i⟫_ℂ‖ ^ 2 := sum_congr rfl fun j _ => by simp only [c]; rw [norm_inner_symm]
      _ ≤ 1 := this
  have htj : ∀ i, ∑ j, t i j ^ 2 ≤ 1 := fun i => (hy.sum_inner_products_le (u i) (s := univ)).trans (hu1 i)
  have hci : ∀ j, ∑ i, c i j ^ 2 ≤ 1 := by
    intro j
    have := b.orthonormal.sum_inner_products_le (x j) (s := univ)
    simpa [hx.1 j] using this
  have hti : ∀ j, ∑ i, t i j ^ 2 ≤ 1 := by
    intro j
    have ho : Orthonormal ℂ fun i : {i : Fin n // σ i ≠ 0} => u i := by
      rw [orthonormal_iff_ite]; intro i l; rw [huu _ _ i.2]; simp [Subtype.ext_iff]
    have := ho.sum_inner_products_le (y j) (s := univ)
    rw [hy.1 j, one_pow] at this
    refine le_trans (le_of_eq ?_) this
    rw [← sum_filter_add_sum_filter_not univ fun i : Fin n => σ i ≠ 0]
    rw [sum_eq_zero (s := univ.filter fun i : Fin n => ¬ σ i ≠ 0) fun i hi => by
      have h : σ i = 0 := by simpa using hi
      simp [t, u, h], add_zero]
    rw [← sum_subtype_eq_sum_filter]
    simp only [subtype_univ]
    exact sum_congr rfl fun i _ => by simp only [t]; rw [norm_inner_symm]
  let w : ℕ → ℝ := fun i => if h : i < n then ∑ j, (c ⟨i, h⟩ j ^ 2 + t ⟨i, h⟩ j ^ 2) / 2 else 0
  have hw : ∀ i : Fin n, w i = ∑ j, (c i j ^ 2 + t i j ^ 2) / 2 := fun i => by simp [w]
  have h2 : ∑ i ∈ range n, σ i * w i ≤ ∑ i ∈ range k, σ i := by
    refine weights T.singularValues_antitone hσ0 (fun i => ?_) (fun i => ?_) ?_
    · simp only [w]; split_ifs
      · positivity
      · exact le_rfl
    · simp only [w]; split_ifs with h
      · rw [← sum_div, sum_add_distrib]; linarith [hcj ⟨i, h⟩, htj ⟨i, h⟩]
      · exact zero_le_one
    · rw [← Fin.sum_univ_eq_sum_range]
      simp only [hw]
      rw [sum_comm]
      calc _ ≤ ∑ j : Fin k, (1 : ℝ) := sum_le_sum fun j _ => by
            rw [← sum_div, sum_add_distrib]; linarith [hci j, hti j]
        _ = k := by simp
  refine le_trans ?_ h2
  rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range (fun i => σ i * w i)]
  refine (sum_le_sum fun j _ => hterm j).trans (le_of_eq ?_)
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [hw, mul_sum]


lemma orth_iff {k : ℕ} {x : Fin k → Fin n → ℂ} : OrthSystem x ↔ Orthonormal ℂ fun j => WithLp.toLp 2 (x j) := by
  rw [orthonormal_iff_ite]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

lemma feasible_le (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (α : ℂ) {x y : Fin k → Fin n → ℂ} (hx : OrthSystem x) (hy : OrthSystem y)
    (h0 : ∑ j, star (y j) ⬝ᵥ x j = 0) :
    (∑ j, star (y j) ⬝ᵥ (A *ᵥ x j)).re ≤ kyFan (A - α • (1 : Matrix (Fin n) (Fin n) ℂ)) k := by
  have h := ky_fan (n := n) (by simp) (toEuclideanLin (A - α • (1 : Matrix (Fin n) (Fin n) ℂ))) (orth_iff.1 hx) (orth_iff.1 hy)
  refine le_trans (le_of_eq ?_) h
  congr 1
  have h1 : ∀ j, ⟪WithLp.toLp 2 (y j), toEuclideanLin (A - α • (1 : Matrix (Fin n) (Fin n) ℂ)) (WithLp.toLp 2 (x j))⟫_ℂ
      = star (y j) ⬝ᵥ (A *ᵥ x j) - α * (star (y j) ⬝ᵥ x j) := by
    intro j
    change ⟪WithLp.toLp 2 (y j), WithLp.toLp 2 ((A - α • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x j)⟫_ℂ = _
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [sum_congr rfl fun j _ => h1 j, sum_sub_distrib, ← mul_sum, h0]; simp

lemma paper_bdd (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : BddAbove {r | ∃ x y : Fin k → Fin n → ℂ, OrthSystem x ∧ OrthSystem y ∧
    ∑ j, star (y j) ⬝ᵥ x j = 0 ∧ r = (∑ j, star (y j) ⬝ᵥ (A *ᵥ x j)).re} :=
  ⟨_, by rintro _ ⟨x, y, hx, hy, h0, rfl⟩; exact feasible_le A 0 hx hy h0⟩

/-- the easy half of the paper's Theorem 4.3 -/
lemma paper_le (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : paperNorm A k ≤ discNorm A k := by
  refine le_ciInf fun α => Real.sSup_le ?_ (kyFan_nonneg _ _)
  rintro _ ⟨x, y, hx, hy, h0, rfl⟩
  exact feasible_le A α hx hy h0

lemma paper_zero (A : Matrix (Fin n) (Fin n) ℂ) : paperNorm A 0 = 0 := by
  have : {r | ∃ x y : Fin 0 → Fin n → ℂ, OrthSystem x ∧ OrthSystem y ∧ ∑ j, star (y j) ⬝ᵥ x j = 0 ∧
      r = (∑ j, star (y j) ⬝ᵥ (A *ᵥ x j)).re} = {0} := by
    ext r
    simp only [univ_eq_empty, sum_empty, true_and, Complex.zero_re, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, _, _, h⟩; exact h
    · intro h; exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, h⟩
  rw [paperNorm, this, csSup_singleton]

/-- lower bounds from orthogonal, not normalised, systems with every `⟨x_j, y_j⟩ = 0` -/
lemma lower_bound (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (x y : Fin k → Fin n → ℂ) (a b c p : Fin k → ℝ)
    (hpos : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 ≤ c i)
    (hx : ∀ i j, star (x i) ⬝ᵥ x j = if i = j then (a i : ℂ) else 0)
    (hy : ∀ i j, star (y i) ⬝ᵥ y j = if i = j then (b i : ℂ) else 0)
    (h0 : ∀ j, star (y j) ⬝ᵥ x j = 0)
    (hp : ∀ j, (star (y j) ⬝ᵥ (A *ᵥ x j)).re = p j)
    (hc : ∀ j, 0 ≤ p j ∧ c j ^ 2 * (a j * b j) ≤ p j ^ 2) : ∑ j, c j ≤ paperNorm A k := by
  let x' : Fin k → Fin n → ℂ := fun j => ((√(a j))⁻¹ : ℝ) • x j
  let y' : Fin k → Fin n → ℂ := fun j => ((√(b j))⁻¹ : ℝ) • y j
  have norm : ∀ (z : Fin k → Fin n → ℂ) (d : Fin k → ℝ), (∀ i, 0 < d i) → (∀ i j, star (z i) ⬝ᵥ z j = if i = j then (d i : ℂ) else 0) →
      OrthSystem fun j => ((√(d j))⁻¹ : ℝ) • z j := by
    intro z d hd hz i j
    rw [star_smul, smul_dotProduct, dotProduct_smul, hz, star_trivial]
    split_ifs with h
    · subst h
      have h1 := Real.sq_sqrt (hd i).le
      have h2 := (Real.sqrt_pos.2 (hd i)).ne'
      have h3 : (√(d i))⁻¹ * ((√(d i))⁻¹ * d i) = 1 := by field_simp; exact h1.symm
      rw [Complex.real_smul, Complex.real_smul]
      exact_mod_cast h3
    · simp
  have h1 : ∀ j, star (y' j) ⬝ᵥ x' j = 0 := fun j => by
    simp only [x', y']; rw [star_smul, smul_dotProduct, dotProduct_smul, h0]; simp
  have h2 : ∀ j, (star (y' j) ⬝ᵥ (A *ᵥ x' j)).re = (√(b j))⁻¹ * ((√(a j))⁻¹ * p j) := fun j => by
    simp only [x', y']
    rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, star_trivial, Complex.smul_re, Complex.smul_re, hp]; rfl
  refine le_trans ?_ (le_csSup (paper_bdd A k) ⟨x', y', norm x a (fun i => (hpos i).1) hx, norm y b (fun i => (hpos i).2.1) hy,
    sum_eq_zero fun j _ => h1 j, rfl⟩)
  rw [Complex.re_sum]
  refine sum_le_sum fun j _ => ?_
  rw [h2]
  obtain ⟨ha, hb, hc0⟩ := hpos j
  have h3 : c j * √(a j * b j) ≤ p j := by
    refine abs_le_of_sq_le_sq' ?_ (hc j).1 |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact (hc j).2
  rw [Real.sqrt_mul ha.le] at h3
  have := Real.sqrt_pos.2 ha
  have := Real.sqrt_pos.2 hb
  rw [inv_mul_eq_div, inv_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
  exact h3

open Complex in
lemma l_B1 : 4621/100 ≤ paperNorm B 1 := by
  refine le_trans (le_of_eq ?_) (lower_bound B ![![-1 + -2 * I, 0 + -2 * I, 1 + 2 * I]] ![![-1 + 8 * I, 10 + 20 * I, 15 + 20 * I]]
    ![14] ![1190] ![4621/100] ![5965] ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i; fin_cases i <;> simp [B, dotProduct, mulVec, Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> norm_num

open Complex in
lemma l_B2 : 8239/100 ≤ paperNorm B 2 := by
  refine le_trans (le_of_eq ?_) (lower_bound B ![![1 + -1 * I, 1 + -1 * I, -1 + 1 * I], ![-1 + -1 * I, 2 + -1 * I, 1 + -2 * I]] ![![-1 + -1 * I, -1 + 2 * I, -2 + 1 * I], ![-1 + 0 * I, -1 + 0 * I, 1 + 0 * I]]
    ![6, 12] ![12, 3] ![4289/100, 79/2] ![364, 237] ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [Fin.sum_univ_succ] <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i; fin_cases i <;> simp [B, dotProduct, mulVec, Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> norm_num

open Complex in
lemma l_B3 : 9269/100 ≤ paperNorm B 3 := by
  refine le_trans (le_of_eq ?_) (lower_bound B ![![9 + -13 * I, -24 + -4 * I, 13 + -17 * I], ![-1 + 7 * I, 0 + 4 * I, 5 + -3 * I], ![-2 + 0 * I, 1 + -2 * I, 0 + -2 * I]] ![![-2 + -2 * I, 3 + -1 * I, 2 + -2 * I], ![11 + -2 * I, -10 + -14 * I, 15 + -2 * I], ![-4 + 3 * I, -2 + 2 * I, 4 + 1 * I]]
    ![1300, 100, 13] ![26, 650, 50] ![513/20, 3339/100, 673/20] ![4716, 8514, 858] ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [Fin.sum_univ_succ] <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i; fin_cases i <;> simp [B, dotProduct, mulVec, Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> norm_num

open Complex in
lemma l_A1 : 2159/50 ≤ paperNorm A 1 := by
  refine le_trans (le_of_eq ?_) (lower_bound A ![![0 + 1 * I, 1 + 1 * I, 1 + 2 * I]] ![![-10 + 3 * I, -7 + -3 * I, 7 + 0 * I]]
    ![8] ![216] ![2159/50] ![1795] ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i; fin_cases i <;> simp [A, dotProduct, mulVec, Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> norm_num

open Complex in
lemma l_A2 : 1486/25 ≤ paperNorm A 2 := by
  refine le_trans (le_of_eq ?_) (lower_bound A ![![0 + 1 * I, 0 + 1 * I, 0 + -1 * I], ![0 + 0 * I, 1 + 1 * I, 1 + 1 * I]] ![![1 + -1 * I, 1 + -1 * I, 2 + -2 * I], ![-1 + 1 * I, -1 + 1 * I, 1 + -1 * I]]
    ![3, 4] ![12, 6] ![1033/50, 1939/50] ![124, 190] ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [Fin.sum_univ_succ] <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  · intro i; fin_cases i <;> simp [A, dotProduct, mulVec, Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> norm_num

/-- under Definition 3.1 too, the discrepancy values of `A` and `B` are in decreasing order -/
lemma paper_order : (paperDisc A 1 ≤ paperDisc A 0 ∧ paperDisc A 2 ≤ paperDisc A 1) ∧
    (paperDisc B 1 ≤ paperDisc B 0 ∧ paperDisc B 2 ≤ paperDisc B 1 ∧ 0 ≤ paperDisc B 2) := by
  have a1 := (paper_le A 1).trans s_A1; have a2 := (paper_le A 2).trans s_A2; have a3 := (paper_le A 3).trans s_A3
  have b1 := (paper_le B 1).trans s_B1; have b2 := (paper_le B 2).trans s_B2; have b3 := (paper_le B 3).trans s_B3
  have la1 := l_A1; have la2 := l_A2; have lb1 := l_B1; have lb2 := l_B2; have lb3 := l_B3
  unfold paperDisc
  simp only [zero_add, Nat.reduceAdd, paper_zero, sub_zero]
  norm_num at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

lemma paper_rhs : 2 * ∑ i ∈ range 3, paperDisc A i * paperDisc B i ≤ 6214 := by
  have a1 := (paper_le A 1).trans s_A1; have a2 := (paper_le A 2).trans s_A2; have a3 := (paper_le A 3).trans s_A3
  have b1 := (paper_le B 1).trans s_B1; have b2 := (paper_le B 2).trans s_B2; have b3 := (paper_le B 3).trans s_B3
  obtain ⟨-, q, q', r⟩ := paper_order
  simp only [sum_range_succ, range_zero, sum_empty]
  unfold paperDisc at *
  simp only [zero_add, Nat.reduceAdd, paper_zero, sub_zero] at *
  generalize paperNorm A 1 = x1 at *
  generalize paperNorm A 2 = x2 at *
  generalize paperNorm A 3 = x3 at *
  generalize paperNorm B 1 = y1 at *
  generalize paperNorm B 2 = y2 at *
  generalize paperNorm B 3 = y3 at *
  have m1 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ y1 - (y2 - y1) by linarith)
  have m2 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ (y2 - y1) - (y3 - y2) by linarith)
  have m3 := mul_le_mul_of_nonneg_right a3 r
  nlinarith

/-- **The conjecture is false with the paper's Definition 3.1 as well**, even for matrices whose
discrepancy values are already in decreasing order. -/
theorem conjecture_false_def31 : ¬ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ), k ≤ n →
    (∀ i, i + 1 < n → paperDisc A (i + 1) ≤ paperDisc A i) → (∀ i, i + 1 < n → paperDisc B (i + 1) ≤ paperDisc B i) →
    ∑ i ∈ range k, sv (A * B - B * A) i ≤ 2 * ∑ i ∈ range k, paperDisc A i * paperDisc B i := by
  intro h
  obtain ⟨⟨p, p'⟩, q, q', -⟩ := paper_order
  have h1 := h 3 A B 3 le_rfl
    (fun i hi => by obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
                    exacts [p, p'])
    (fun i hi => by obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
                    exacts [q, q'])
  have h2 := lhs
  have h3 := paper_rhs
  rw [kyFan] at h2
  linarith

end CommutatorDiscrepancy
#print axioms CommutatorDiscrepancy.conjecture_false
#print axioms CommutatorDiscrepancy.conjecture_false_def31
