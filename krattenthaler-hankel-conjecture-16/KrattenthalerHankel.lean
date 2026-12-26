import Mathlib

/-!
# Corrected evaluations of two Hankel determinants (Krattenthaler, arXiv 2103.03969, Conjecture 16)

AI-assisted proof (Claude)

`KH.D_eq` and `KH.E_eq` evaluate the determinants of (7.17) and (7.18) for all `n ≥ 1`;
`KH.printed717_false` and `KH.printed718_false` show that the printed formulas are false.
-/

open Polynomial Finset
open Polynomial.Chebyshev (T)

namespace KH

/-- `P` is a monic orthogonal system for the functional `F`, with norms `h` -/
structure OPS (F : ℚ[X] →ₗ[ℚ] ℚ) (P : ℕ → ℚ[X]) (h : ℕ → ℚ) : Prop where
  monic : ∀ k, (P k).Monic
  deg : ∀ k, (P k).natDegree = k
  orth : ∀ k j, j < k → F (P k * X ^ j) = 0
  norm : ∀ k, F (P k * X ^ k) = h k

variable {F : ℚ[X] →ₗ[ℚ] ℚ} {P : ℕ → ℚ[X]} {h : ℕ → ℚ}

lemma OPS.apply (H : OPS F P h) (k : ℕ) (f : ℚ[X]) (hf : f.natDegree ≤ k) : F (P k * f) = f.coeff k * h k := by
  conv_lhs => rw [f.as_sum_range' (k + 1) (by omega)]
  rw [mul_sum, map_sum, sum_range_succ, sum_eq_zero]
  · rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← smul_eq_C_mul, map_smul, H.norm, smul_eq_mul, zero_add]
  · intro j hj
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← smul_eq_C_mul, map_smul, H.orth k j (mem_range.1 hj), smul_zero]

lemma OPS.gram (H : OPS F P h) (i j : ℕ) : F (P i * P j) = if i = j then h i else 0 := by
  split_ifs with e
  · subst e; rw [H.apply i _ (H.deg i).le]
    have := (H.monic i).coeff_natDegree; rw [H.deg] at this; rw [this, one_mul]
  · rcases lt_or_gt_of_ne e with g | g
    · rw [mul_comm, H.apply j _ (by rw [H.deg]; exact g.le), coeff_eq_zero_of_natDegree_lt (by rw [H.deg]; exact g), zero_mul]
    · rw [H.apply i _ (by rw [H.deg]; exact g.le), coeff_eq_zero_of_natDegree_lt (by rw [H.deg]; exact g), zero_mul]

/-- Hankel determinant with a point mass `Y` at `1` -/
lemma OPS.hankel (H : OPS F P h) (h0 : ∀ k, h k ≠ 0) (Y : ℚ) (n : ℕ) :
    (Matrix.of fun i j : Fin n => Y + F (X ^ ((i : ℕ) + j))).det = (∏ k ∈ range n, h k) * (1 + Y * ∑ k ∈ range n, (P k).eval 1 ^ 2 / h k) := by
  set A : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => Y + F (X ^ ((i : ℕ) + j)) with hA
  set U : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => (P i).coeff j with hU
  have dU : U.det = 1 := by
    rw [Matrix.det_of_lowerTriangular]
    · refine prod_eq_one fun i _ => ?_
      have := (H.monic i).coeff_natDegree; rw [H.deg] at this; exact this
    · intro i j hij
      exact coeff_eq_zero_of_natDegree_lt (by rw [H.deg]; exact hij)
  have hs : ∀ i : Fin n, ∑ j : Fin n, (P i).coeff j • X ^ (j : ℕ) = P i := by
    intro i
    conv_rhs => rw [(P i).as_sum_range' n (by rw [H.deg]; exact i.2)]
    rw [← Fin.sum_univ_eq_sum_range (fun j => monomial j ((P i).coeff j))]
    exact sum_congr rfl fun j _ => by rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
  have e : U * A * U.transpose = Matrix.of fun i j : Fin n => (if i = j then h i else 0) + Y * ((P i).eval 1 * (P j).eval 1) := by
    ext i j
    have hG : ∀ f g : ℚ[X], F (f * g) + Y * (f.eval 1 * g.eval 1) = (F + Y • (Polynomial.leval (R := ℚ) 1) : ℚ[X] →ₗ[ℚ] ℚ) (f * g) := by
      intro f g; simp [leval]
    have e1 := H.gram i j
    have e2 : (if i = j then h i else 0) = if (i : ℕ) = j then h i else 0 := by simp [Fin.ext_iff]
    rw [Matrix.of_apply, e2, ← e1, hG, ← hs i, ← hs j, sum_mul_sum, map_sum, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul, map_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [smul_mul_smul_comm, map_smul, ← pow_add]
    simp [hA, hU, leval]; ring
  have e3 : (Matrix.of fun i j : Fin n => (if i = j then h i else 0) + Y * ((P i).eval 1 * (P j).eval 1)) =
      Matrix.diagonal (fun i : Fin n => h i) * (1 + Matrix.replicateCol Unit (fun i : Fin n => Y * (P i).eval 1 / h i) * Matrix.replicateRow Unit (fun j : Fin n => (P j).eval 1)) := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, univ_unique, sum_singleton, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    have := h0 i
    split_ifs <;> field_simp <;> ring
  have h1 := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, dU, one_mul, mul_one, e3, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_one_add_replicateCol_mul_replicateRow] at h1
  rw [h1, ← Fin.prod_univ_eq_prod_range, ← Fin.sum_univ_eq_sum_range (fun k => (P k).eval 1 ^ 2 / h k), dotProduct, mul_sum]
  congr 2
  exact sum_congr rfl fun i _ => by ring

/-- the functional `f ↦ s F((X - z) f)` -/
noncomputable def tr (F : ℚ[X] →ₗ[ℚ] ℚ) (s z : ℚ) : ℚ[X] →ₗ[ℚ] ℚ := s • F ∘ₗ LinearMap.mulLeft ℚ (X - C z)

lemma tr_apply (F : ℚ[X] →ₗ[ℚ] ℚ) (s z : ℚ) (f : ℚ[X]) : tr F s z f = s * F ((X - C z) * f) := by simp [tr]

/-- Christoffel's theorem -/
lemma OPS.christoffel (H : OPS F P h) (s z : ℚ) (hz : ∀ k, (P k).eval z ≠ 0) :
    ∃ Q, OPS (tr F s z) Q (fun k => - s * ((P (k + 1)).eval z / (P k).eval z) * h k) ∧
      ∀ k, (X - C z) * Q k = P (k + 1) - C ((P (k + 1)).eval z / (P k).eval z) * P k := by
  have hd : ∀ k, ∃ Q, P (k + 1) - C ((P (k + 1)).eval z / (P k).eval z) * P k = (X - C z) * Q := by
    intro k
    apply dvd_iff_isRoot.2
    have := hz k
    simp only [IsRoot, eval_sub, eval_mul, eval_C]; field_simp; ring
  choose Q hQ using hd
  have hdeg : ∀ k (a : ℚ), (C a * P k).degree < (P (k + 1)).degree := by
    intro k a
    refine degree_lt_degree (lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_)
    rw [H.deg, H.deg]; omega
  have hm : ∀ k, (P (k + 1) - C ((P (k + 1)).eval z / (P k).eval z) * P k).Monic := fun k => (H.monic _).sub_of_left (hdeg _ _)
  have hQm : ∀ k, (Q k).Monic := fun k => (monic_X_sub_C z).of_mul_monic_left (by rw [← hQ]; exact hm k)
  refine ⟨Q, ⟨hQm, fun k => ?_, fun k j hj => ?_, fun k => ?_⟩, fun k => (hQ k).symm⟩
  · have h1 := (monic_X_sub_C z).natDegree_mul (hQm k)
    rw [← hQ, natDegree_X_sub_C, natDegree_sub_eq_left_of_natDegree_lt, H.deg] at h1
    · omega
    · refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_; rw [H.deg, H.deg]; omega
  · rw [tr_apply, ← mul_assoc, ← hQ, sub_mul, map_sub, H.orth _ _ (by omega), mul_assoc, ← smul_eq_C_mul, map_smul, H.orth _ _ hj]; simp
  · rw [tr_apply, ← mul_assoc, ← hQ, sub_mul, map_sub, H.orth _ _ (by omega), mul_assoc, ← smul_eq_C_mul, map_smul, H.norm]; simp; ring

/-! ### The arcsine functional -/

/-- moments of the arcsine measure: `4^(-k) binom(2k, k)` for `m = 2k`, else `0` -/
def b (m : ℕ) : ℚ := if Even m then (m / 2).centralBinom / 4 ^ (m / 2) else 0

noncomputable def L : ℚ[X] →ₗ[ℚ] ℚ := Polynomial.lsum fun m => (b m) • LinearMap.id

lemma L_X (m : ℕ) : L (X ^ m) = b m := by
  rw [L, lsum_apply, ← monomial_one_right_eq_X_pow, sum_monomial_index]
  · simp
  · simp

lemma b_rec (m : ℕ) : ((m : ℚ) + 2) * b (m + 2) = (m + 1) * b m := by
  unfold b
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hm
  · rw [if_pos ⟨k + 1, by ring⟩, if_pos ⟨k, rfl⟩, show (k + k + 2) / 2 = k + 1 by omega, show (k + k) / 2 = k by omega]
    have := Nat.succ_mul_centralBinom_succ k
    have h : ((k : ℚ) + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by exact_mod_cast this
    rw [pow_succ]; push_cast; field_simp; linear_combination (1/2 : ℚ) * h * 4
  · have h1 : ¬ Even m := Nat.not_even_iff_odd.2 hm
    have h2 : ¬ Even (m + 2) := by rw [Nat.even_add]; simp [h1]
    rw [if_neg h1, if_neg h2]; simp

/-- integration by parts -/
lemma L_parts (f : ℚ[X]) : L ((1 - X ^ 2) * derivative f) = L (X * f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, mul_add, map_add, hp, hq, mul_add, map_add]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul, mul_left_comm, mul_left_comm X, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul]
    congr 1
    rw [derivative_X_pow, ← pow_succ', L_X]
    cases m with
    | zero => simp [b]
    | succ m =>
      have e : (1 - X ^ 2) * (C ((m + 1 : ℕ) : ℚ) * X ^ (m + 1 - 1)) = ((m + 1 : ℕ) : ℚ) • X ^ m - ((m + 1 : ℕ) : ℚ) • X ^ (m + 2) := by
        rw [smul_eq_C_mul, smul_eq_C_mul, Nat.add_sub_cancel]; ring
      rw [e, map_sub, map_smul, map_smul, L_X, L_X, smul_eq_mul, smul_eq_mul]
      have := b_rec m
      push_cast; linear_combination -this

lemma L_T (n : ℤ) (hn : n ≠ 0) : L (T ℚ n) = 0 := by
  have h := Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℚ) n
  have h1 := L_parts (derivative (T ℚ n))
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id] at h
  rw [h, map_sub] at h1
  have h2 : ((n : ℚ[X]) ^ 2 * T ℚ n) = ((n : ℚ) ^ 2) • T ℚ n := by rw [smul_eq_C_mul]; simp
  rw [h2, map_smul, sub_eq_self, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by positivity)

lemma L_TX : ∀ (j : ℕ) (n : ℤ), (j : ℤ) < |n| → L (T ℚ n * X ^ j) = 0
  | 0, n, h => by rw [pow_zero, mul_one]; exact L_T n (by rintro rfl; simp at h)
  | j + 1, n, h => by
    have e : T ℚ n * X ^ (j + 1) = (1 / 2 : ℚ) • (T ℚ (n + 1) * X ^ j + T ℚ (n - 1) * X ^ j) := by
      have := Polynomial.Chebyshev.T_add_one ℚ n
      rw [this, smul_eq_C_mul]
      have h2 : (C (1 / 2 : ℚ)) * 2 = 1 := by rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
      linear_combination (-(T ℚ n * X ^ (j + 1))) * h2
    push_cast at h
    rw [e, map_smul, map_add, L_TX j _ (by rcases abs_cases n with a | a <;> rcases abs_cases (n + 1) with b | b <;> omega),
      L_TX j _ (by rcases abs_cases n with a | a <;> rcases abs_cases (n - 1) with b | b <;> omega)]; simp

lemma L_norm : ∀ k : ℕ, L (T ℚ (k + 1 : ℕ) * X ^ (k + 1)) = (1 / 2) ^ (k + 1)
  | 0 => by
    have := L_X 2
    simp only [zero_add, Nat.cast_one, Polynomial.Chebyshev.T_one, pow_one, ← sq]; rw [this]; norm_num [b, Nat.centralBinom, Nat.choose]
  | k + 1 => by
    have e : T ℚ (k + 1 + 1 : ℕ) * X ^ (k + 1 + 1) = (1 / 2 : ℚ) • (T ℚ ((k + 1 + 1 : ℕ) + 1) * X ^ (k + 1) + T ℚ (k + 1 : ℕ) * X ^ (k + 1)) := by
      have := Polynomial.Chebyshev.T_add_one ℚ ((k + 1 + 1 : ℕ) : ℤ)
      rw [show (((k + 1 + 1 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this
      rw [this, smul_eq_C_mul]
      have h2 : (C (1 / 2 : ℚ)) * 2 = 1 := by rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
      linear_combination (-(T ℚ (k + 1 + 1 : ℕ) * X ^ (k + 1 + 1))) * h2
    rw [e, map_smul, map_add, L_norm k, L_TX (k + 1) _ (by rw [abs_of_nonneg (by positivity)]; push_cast; omega), zero_add, smul_eq_mul, pow_succ _ (k + 1)]; ring

noncomputable def p (k : ℕ) : ℚ[X] := if k = 0 then 1 else C (2 * (1 / 2) ^ k) * T ℚ k
def h0 (k : ℕ) : ℚ := if k = 0 then 1 else 2 * (1 / 4) ^ k

lemma ops0 : OPS L p h0 := by
  have hne : ∀ k : ℕ, (2 * (1 / 2 : ℚ) ^ k) ≠ 0 := fun k => by positivity
  refine ⟨fun k => ?_, fun k => ?_, fun k j hj => ?_, fun k => ?_⟩
  · unfold p; split_ifs with h
    · exact monic_one
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C, Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ, one_div, inv_pow]; field_simp
  · unfold p; split_ifs with h
    · simp [h]
    · rw [natDegree_C_mul (hne k), Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  · unfold p; rw [if_neg (by omega), mul_assoc, ← smul_eq_C_mul, map_smul, L_TX j k (by simpa using hj), smul_zero]
  · unfold p h0; split_ifs with h
    · subst h; have := L_X 0; simp only [pow_zero, mul_one] at this ⊢; rw [this]; norm_num [b, Nat.centralBinom]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [mul_assoc, ← smul_eq_C_mul, map_smul, Nat.succ_eq_add_one, L_norm, smul_eq_mul, mul_assoc, ← mul_pow]; norm_num

end KH

open Polynomial Finset
open Polynomial.Chebyshev (T)

namespace KH

lemma p_eval (k : ℕ) (hk : 1 ≤ k) (x : ℚ) : (p k).eval x = 2 * (1 / 2) ^ k * (T ℚ k).eval x := by
  rw [p, if_neg (by omega), eval_mul, eval_C]
lemma p_zero (x : ℚ) : (p 0).eval x = 1 := by simp [p]

lemma T_step (x : ℚ) (k : ℕ) : (T ℚ (k + 2 : ℕ)).eval x = 2 * x * (T ℚ (k + 1 : ℕ)).eval x - (T ℚ k).eval x := by
  have := Polynomial.Chebyshev.T_add_two ℚ (k : ℤ)
  push_cast; rw [this]; simp

/-- `T_k(-1/2)` -/
def t (k : ℕ) : ℚ := if k % 3 = 0 then 1 else -1 / 2
/-- `T_k(0)` -/
def e (k : ℕ) : ℚ := if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0

lemma T_t : ∀ k : ℕ, (T ℚ k).eval (-1 / 2) = t k ∧ (T ℚ (k + 1 : ℕ)).eval (-1 / 2) = t (k + 1)
  | 0 => by simp [t]
  | k + 1 => by
    obtain ⟨a, b⟩ := T_t k
    refine ⟨b, ?_⟩
    rw [show k + 1 + 1 = k + 2 by ring, T_step, a, b]
    unfold t
    have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [Nat.add_mod, h] <;> norm_num
lemma T_e : ∀ k : ℕ, (T ℚ k).eval 0 = e k ∧ (T ℚ (k + 1 : ℕ)).eval 0 = e (k + 1)
  | 0 => by simp [e]
  | k + 1 => by
    obtain ⟨a, b⟩ := T_e k
    refine ⟨b, ?_⟩
    rw [show k + 1 + 1 = k + 2 by ring, T_step, a, b]
    unfold e
    have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [Nat.add_mod, h]

lemma t_ne (k : ℕ) : t k ≠ 0 := by unfold t; split_ifs <;> norm_num

lemma pz (k : ℕ) : (p k).eval (-1 / 2) = (if k = 0 then 1 else 2) * (1 / 2) ^ k * t k := by
  split_ifs with h
  · subst h; rw [p_zero]; simp [t]
  · rw [p_eval k (by omega), (T_t k).1]

lemma pz_ne (k : ℕ) : (p k).eval (-1 / 2) ≠ 0 := by
  rw [pz]; have := t_ne k; split_ifs <;> positivity

/-- `c_m = binom(2⌈m/2⌉, ⌈m/2⌉)` -/
def c (m : ℕ) : ℕ := ((m + 1) / 2).centralBinom

lemma L_mom (m : ℕ) : tr L 2 (-1 / 2) (X ^ m) = c m / 2 ^ m := by
  rw [tr_apply, sub_mul, map_sub, ← pow_succ', ← smul_eq_C_mul, map_smul, L_X, L_X]
  unfold b c
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨k, by ring⟩), if_pos ⟨k, rfl⟩, show (k + k + 1) / 2 = k by omega, show (k + k) / 2 = k by omega,
      ← two_mul, pow_mul]; norm_num; ring
  · rw [if_pos ⟨k + 1, by ring⟩, if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩), show (2 * k + 1 + 1) / 2 = k + 1 by omega, smul_zero, pow_succ, pow_succ 2 (2 * k), pow_mul]
    norm_num; field_simp; ring

lemma L_mom' (m : ℕ) : tr (tr L 2 (-1 / 2)) 1 0 (X ^ m) = c (m + 1) / 2 ^ (m + 1) := by
  rw [tr_apply, C_0, sub_zero, one_mul, ← pow_succ', L_mom]

/-- `D_n` of (7.17) -/
def D (Y : ℚ) (n : ℕ) : ℚ := (Matrix.of fun i j : Fin n => Y + c (i + j) / 2 ^ ((i : ℕ) + j)).det
/-- `E_n` of (7.18) -/
def E (Y : ℚ) (n : ℕ) : ℚ := (Matrix.of fun i j : Fin n => Y + c (i + j + 1) / 2 ^ ((i : ℕ) + j + 1)).det

/-- **(7.17), corrected** -/
theorem D_eq (Y : ℚ) (n : ℕ) (hn : 1 ≤ n) :
    D Y n = (-1) ^ ((n + 1) / 3) * (if 3 ∣ n then 2 else 1) * (1 / 2) ^ ((n - 1) ^ 2) * (((2 * n + 1) / 3 : ℕ) * Y + 1) := by
  obtain ⟨Q, hO, hQ⟩ := ops0.christoffel 2 (-1 / 2) pz_ne
  set h : ℕ → ℚ := fun k => - 2 * ((p (k + 1)).eval (-1 / 2) / (p k).eval (-1 / 2)) * h0 k with hh
  have h00 : h 0 = 1 := by simp only [hh, pz, h0]; norm_num [t]
  have hk : ∀ k, 1 ≤ k → h k = -2 * (t (k + 1) / t k) * (1 / 4) ^ k := by
    intro k hk
    have := t_ne k
    simp only [hh, pz, h0]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), pow_succ]
    field_simp
  have hne : ∀ k, h k ≠ 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [h00]; norm_num
    · rw [hk k h]; have := t_ne k; have := t_ne (k + 1); positivity
  have q0 : (Q 0).eval 1 = 1 := by
    have := hO.monic 0
    rw [(this.natDegree_eq_zero).1 (hO.deg 0)]; simp
  have qk : ∀ k, 1 ≤ k → (Q k).eval 1 = 2 / 3 * (1 / 2) ^ k * (1 - t (k + 1) / t k) := by
    intro k hk
    have h1 := congrArg (eval 1) (hQ k)
    rw [eval_mul, eval_sub, eval_sub, eval_mul, eval_X, eval_C, eval_C, pz, pz, p_eval _ (by omega), p_eval _ hk, if_neg (by omega), if_neg (by omega),
      Polynomial.Chebyshev.T_eval_one, Polynomial.Chebyshev.T_eval_one, pow_succ] at h1
    have := t_ne k
    field_simp at h1 ⊢; linarith
  have hk3 : ∀ k, 1 ≤ k → h k = (if k % 3 = 0 then 1 else if k % 3 = 1 then -2 else 4) * (1 / 4) ^ k ∧ (Q k).eval 1 ^ 2 / h k = if k % 3 = 1 then 0 else 1 := by
    intro k h1
    have h4 : ((1 / 2 : ℚ) ^ k) ^ 2 = (1 / 4) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h5 : ((1 / 4 : ℚ) ^ k) ≠ 0 := by positivity
    have e1 : h k = (if k % 3 = 0 then 1 else if k % 3 = 1 then -2 else 4) * (1 / 4) ^ k := by
      rw [hk k h1]; unfold t
      have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases this with h | h | h <;> simp [Nat.add_mod, h] <;> norm_num
    refine ⟨e1, ?_⟩
    rw [e1, qk k h1, mul_pow, mul_pow, h4]; unfold t
    have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [Nat.add_mod, h] <;> field_simp <;> norm_num
  have key : ∏ k ∈ range n, h k = (-1) ^ ((n + 1) / 3) * (if 3 ∣ n then 2 else 1) * (1 / 2) ^ ((n - 1) ^ 2) ∧
      ∑ k ∈ range n, (Q k).eval 1 ^ 2 / h k = ((2 * n + 1) / 3 : ℕ) := by
    induction n, hn using Nat.le_induction with
    | base => simp [h00, q0]
    | succ n hn ih =>
      rw [prod_range_succ, sum_range_succ, ih.1, ih.2, (hk3 n hn).2, (hk3 n hn).1]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h6 : (1 / 2 : ℚ) ^ ((m + 1 + 1 - 1) ^ 2) = 2 * (1 / 2) ^ ((m + 1 - 1) ^ 2) * (1 / 4) ^ (m + 1) := by
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, show (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) by ring, pow_add, pow_succ _ (2 * m), pow_mul, pow_succ _ m]; norm_num; ring
      rw [h6]
      obtain ⟨q, hq⟩ : ∃ q, m = 3 * q ∨ m = 3 * q + 1 ∨ m = 3 * q + 2 := ⟨m / 3, by omega⟩
      rcases hq with rfl | rfl | rfl
      · have d1 : ¬ 3 ∣ 3 * q + 1 := by omega
        have d2 : ¬ 3 ∣ 3 * q + 1 + 1 := by omega
        rw [if_neg d1, if_neg d2, show (3 * q + 1 + 1) / 3 = q by omega, show (3 * q + 1 + 1 + 1) / 3 = q + 1 by omega, show (3 * q + 1) % 3 = 1 by omega,
          show (2 * (3 * q + 1) + 1) / 3 = 2 * q + 1 by omega, show (2 * (3 * q + 1 + 1) + 1) / 3 = 2 * q + 1 by omega]
        generalize (1 / 4 : ℚ) ^ (3 * q + 1) = y
        generalize (1 / 2 : ℚ) ^ ((3 * q + 1 - 1) ^ 2) = x
        constructor
        · norm_num <;> ring
        · push_cast; norm_num <;> ring
      · have d1 : ¬ 3 ∣ 3 * q + 1 + 1 := by omega
        have d2 : 3 ∣ 3 * q + 1 + 1 + 1 := by omega
        rw [if_neg d1, if_pos d2, show (3 * q + 1 + 1 + 1) / 3 = q + 1 by omega, show (3 * q + 1 + 1 + 1 + 1) / 3 = q + 1 by omega, show (3 * q + 1 + 1) % 3 = 2 by omega,
          show (2 * (3 * q + 1 + 1) + 1) / 3 = 2 * q + 1 by omega, show (2 * (3 * q + 1 + 1 + 1) + 1) / 3 = 2 * q + 2 by omega]
        generalize (1 / 4 : ℚ) ^ (3 * q + 1 + 1) = y
        generalize (1 / 2 : ℚ) ^ ((3 * q + 1 + 1 - 1) ^ 2) = x
        constructor
        · norm_num <;> ring
        · push_cast; norm_num <;> ring
      · have d1 : 3 ∣ 3 * q + 2 + 1 := by omega
        have d2 : ¬ 3 ∣ 3 * q + 2 + 1 + 1 := by omega
        rw [if_pos d1, if_neg d2, show (3 * q + 2 + 1 + 1) / 3 = q + 1 by omega, show (3 * q + 2 + 1 + 1 + 1) / 3 = q + 1 by omega, show (3 * q + 2 + 1) % 3 = 0 by omega,
          show (2 * (3 * q + 2 + 1) + 1) / 3 = 2 * q + 2 by omega, show (2 * (3 * q + 2 + 1 + 1) + 1) / 3 = 2 * q + 3 by omega]
        generalize (1 / 4 : ℚ) ^ (3 * q + 2 + 1) = y
        generalize (1 / 2 : ℚ) ^ ((3 * q + 2 + 1 - 1) ^ 2) = x
        constructor
        · norm_num <;> ring
        · push_cast; norm_num <;> ring
  have hD : D Y n = (∏ k ∈ range n, h k) * (1 + Y * ∑ k ∈ range n, (Q k).eval 1 ^ 2 / h k) := by
    rw [← hO.hankel hne Y n]; unfold D; congr 1; ext i j; simp only [Matrix.of_apply]; rw [L_mom]
  rw [hD, key.1, key.2]; ring

def A (k : ℕ) : ℚ := 2 * (e (k + 1) - t (k + 1) / t k * e k)

lemma t_mod (k i : ℕ) : t (k + i) = t (k % 12 + i) := by unfold t; rw [show (k + i) % 3 = (k % 12 + i) % 3 by omega]
lemma e_mod (k i : ℕ) : e (k + i) = e (k % 12 + i) := by unfold e; rw [show (k + i) % 4 = (k % 12 + i) % 4 by omega]
lemma A_mod (k i : ℕ) : A (k + i) = A (k % 12 + i) := by
  unfold A; rw [add_assoc, add_assoc, t_mod k, t_mod k, e_mod k, e_mod k]

lemma A_ne (k : ℕ) : A k ≠ 0 := by
  have h := A_mod k 0
  rw [add_zero, add_zero] at h
  rw [h]
  have : k % 12 < 12 := Nat.mod_lt _ (by norm_num)
  generalize k % 12 = r at this
  interval_cases r <;> norm_num [A, t, e]

lemma gval1 (k : ℕ) : A (k + 1) / A k * (t (k + 1) / t k) = if k % 6 = 1 then 2 else if k % 6 = 3 then 1 / 2 else if k % 6 = 5 then -1 else 1 := by
  rw [show A k = A (k + 0) from rfl, show t k = t (k + 0) from rfl, A_mod k 1, A_mod k 0, t_mod k 1, t_mod k 0, show k % 6 = (k % 12) % 6 by omega]
  have : k % 12 < 12 := Nat.mod_lt _ (by norm_num)
  generalize k % 12 = r at this
  interval_cases r <;> norm_num [A, t, e]

lemma gval2 (k : ℕ) : (1 / 3 * ((1 - t (k + 2) / t (k + 1)) - A (k + 1) / A k * (1 - t (k + 1) / t k))) ^ 2 / (A (k + 1) / A k * (t (k + 1) / t k)) =
    if k % 6 = 1 ∨ k % 6 = 3 then 1 / 2 else if k % 6 = 5 then 0 else 1 := by
  rw [show A k = A (k + 0) from rfl, show t k = t (k + 0) from rfl, A_mod k 1, A_mod k 0, t_mod k 2, t_mod k 1, t_mod k 0, show k % 6 = (k % 12) % 6 by omega]
  have : k % 12 < 12 := Nat.mod_lt _ (by norm_num)
  generalize k % 12 = r at this
  interval_cases r <;> norm_num [A, t, e]

/-- **(7.18), corrected** -/
theorem E_eq (Y : ℚ) (n : ℕ) (hn : 1 ≤ n) :
    E Y n = (-1) ^ (n / 6) * (if n % 6 = 2 ∨ n % 6 = 3 then 2 else 1) * (1 / 2) ^ (n * (n - 1)) *
      (((if Even n then (4 * n + 2) / 3 else (4 * n + 4) / 3 : ℕ) : ℚ) / 2 * Y + 1) := by
  obtain ⟨Q, hO, hQ⟩ := ops0.christoffel 2 (-1 / 2) pz_ne
  set h : ℕ → ℚ := fun k => - 2 * ((p (k + 1)).eval (-1 / 2) / (p k).eval (-1 / 2)) * h0 k with hh
  have h00 : h 0 = 1 := by simp only [hh, pz, h0]; norm_num [t]
  have hk : ∀ k, 1 ≤ k → h k = -2 * (t (k + 1) / t k) * (1 / 4) ^ k := by
    intro k hk
    have := t_ne k
    simp only [hh, pz, h0]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), pow_succ]
    field_simp
  have hne : ∀ k, h k ≠ 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [h00]; norm_num
    · rw [hk k h]; have := t_ne k; have := t_ne (k + 1); positivity
  have q0 : (Q 0).eval 1 = 1 := by
    have := hO.monic 0
    rw [(this.natDegree_eq_zero).1 (hO.deg 0)]; simp
  have qk : ∀ k, 1 ≤ k → (Q k).eval 1 = 2 / 3 * (1 / 2) ^ k * (1 - t (k + 1) / t k) := by
    intro k hk
    have h1 := congrArg (eval 1) (hQ k)
    rw [eval_mul, eval_sub, eval_sub, eval_mul, eval_X, eval_C, eval_C, pz, pz, p_eval _ (by omega), p_eval _ hk, if_neg (by omega), if_neg (by omega),
      Polynomial.Chebyshev.T_eval_one, Polynomial.Chebyshev.T_eval_one, pow_succ] at h1
    have := t_ne k
    field_simp at h1 ⊢; linarith
  have z0 : (Q 0).eval 0 = 1 := by
    have := hO.monic 0
    rw [(this.natDegree_eq_zero).1 (hO.deg 0)]; simp
  have zk : ∀ k, 1 ≤ k → (Q k).eval 0 = (1 / 2) ^ k * A k := by
    intro k hk
    have h1 := congrArg (eval 0) (hQ k)
    rw [eval_mul, eval_sub, eval_sub, eval_mul, eval_X, eval_C, eval_C, pz, pz, p_eval _ (by omega), p_eval _ hk, if_neg (by omega), if_neg (by omega),
      (T_e k).1, (T_e k).2, pow_succ] at h1
    have := t_ne k
    unfold A
    field_simp at h1 ⊢; linarith
  have zne : ∀ k, (Q k).eval 0 ≠ 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [z0]; norm_num
    · rw [zk k h]; exact mul_ne_zero (by positivity) (A_ne k)
  obtain ⟨S, hS, hSQ⟩ := hO.christoffel 1 0 zne
  set g : ℕ → ℚ := fun k => -1 * ((Q (k + 1)).eval 0 / (Q k).eval 0) * h k with hg
  have g0 : g 0 = 1 := by simp only [hg]; rw [z0, zk 1 le_rfl, h00]; norm_num [A, t, e]
  have S0 : (S 0).eval 1 = 1 := by
    have := hS.monic 0
    rw [(this.natDegree_eq_zero).1 (hS.deg 0)]; simp
  have hgk : ∀ k, 1 ≤ k → g k = A (k + 1) / A k * (t (k + 1) / t k) * (1 / 4) ^ k := by
    intro k h1
    have := A_ne k
    simp only [hg]; rw [zk k h1, zk _ (by omega), hk k h1, pow_succ]; field_simp
  have Sk : ∀ k, 1 ≤ k → (S k).eval 1 = 1 / 3 * (1 / 2) ^ k * ((1 - t (k + 2) / t (k + 1)) - A (k + 1) / A k * (1 - t (k + 1) / t k)) := by
    intro k h1
    have h2 := congrArg (eval 1) (hSQ k)
    rw [eval_mul, eval_sub, eval_sub, eval_mul, eval_X, eval_C, eval_C, zk k h1, zk _ (by omega), qk k h1, qk _ (by omega), pow_succ] at h2
    have := A_ne k; have := t_ne k; have := t_ne (k + 1)
    have h3 : (1 / 2 : ℚ) ^ k * (1 / 2) * A (k + 1) / ((1 / 2) ^ k * A k) = 1 / 2 * (A (k + 1) / A k) := by field_simp
    rw [h3] at h2
    linear_combination h2
  have gne : ∀ k, g k ≠ 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [g0]; norm_num
    · rw [hgk k h]; have := t_ne k; have := t_ne (k + 1); have := A_ne k; have := A_ne (k + 1); positivity
  have G : ∀ k, 1 ≤ k → g k = (if k % 6 = 1 then 2 else if k % 6 = 3 then 1 / 2 else if k % 6 = 5 then -1 else 1) * (1 / 4) ^ k ∧
      (S k).eval 1 ^ 2 / g k = if k % 6 = 1 ∨ k % 6 = 3 then 1 / 2 else if k % 6 = 5 then 0 else 1 := by
    intro k h1
    have h4 : ((1 / 2 : ℚ) ^ k) ^ 2 = (1 / 4) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h5 : ((1 / 4 : ℚ) ^ k) ≠ 0 := by positivity
    refine ⟨by rw [hgk k h1, gval1], ?_⟩
    rw [Sk k h1, hgk k h1, ← gval2, ← h4]
    have := pow_ne_zero k (by norm_num : (1 / 2 : ℚ) ≠ 0)
    generalize (1 / 2 : ℚ) ^ k = x at this
    generalize A (k + 1) / A k * (t (k + 1) / t k) = w
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · field_simp
  have key : ∏ k ∈ range n, g k = (-1) ^ (n / 6) * (if n % 6 = 2 ∨ n % 6 = 3 then 2 else 1) * (1 / 2) ^ (n * (n - 1)) ∧
      ∑ k ∈ range n, (S k).eval 1 ^ 2 / g k = ((if Even n then (4 * n + 2) / 3 else (4 * n + 4) / 3 : ℕ) : ℚ) / 2 := by
    induction n, hn using Nat.le_induction with
    | base => simp [g0, S0]
    | succ n hn ih =>
      rw [prod_range_succ, sum_range_succ, ih.1, ih.2, (G n hn).2, (G n hn).1]
      have h6 : (1 / 2 : ℚ) ^ ((n + 1) * (n + 1 - 1)) = (1 / 2) ^ (n * (n - 1)) * (1 / 4) ^ n := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring, pow_add, pow_mul _ 2]; norm_num
      rw [h6]
      obtain ⟨q, hq⟩ : ∃ q, n = 6 * q ∨ n = 6 * q + 1 ∨ n = 6 * q + 2 ∨ n = 6 * q + 3 ∨ n = 6 * q + 4 ∨ n = 6 * q + 5 := ⟨n / 6, by omega⟩
      have E0 : ∀ r, Even (6 * q + r) ↔ Even r := fun r => by rw [Nat.even_add]; simp [show Even (6 * q) from ⟨3 * q, by ring⟩]
      have E00 : Even (6 * q) := ⟨3 * q, by ring⟩
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · have d1 : Even (6 * q) := by exact E00
        have d2 : ¬ Even (6 * q + 1) := by rw [Nat.even_add_one]; exact not_not.2 d1
        rw [if_pos d1, if_neg d2, show (6 * q) / 6 = q by omega, show (6 * q + 1) / 6 = q by omega, show (6 * q) % 6 = 0 by omega, show (6 * q + 1) % 6 = 1 by omega,
          show (4 * (6 * q) + 2) / 3 = 8 * q by omega, show (4 * (6 * q + 1) + 4) / 3 = 8 * q + 2 by omega]
        generalize (1 / 4 : ℚ) ^ (6 * q) = y
        generalize (1 / 2 : ℚ) ^ ((6 * q) * (6 * q - 1)) = x
        constructor
        · norm_num <;> ring
        · push_cast; norm_num <;> ring
      · have d1 : ¬ Even (6 * q + 1) := by rw [E0]; decide
        have d2 : Even (6 * q + 1 + 1) := by rw [Nat.even_add_one]; exact d1
        rw [if_neg d1, if_pos d2, show (6 * q + 1) / 6 = q by omega, show (6 * q + 1 + 1) / 6 = q by omega, show (6 * q + 1) % 6 = 1 by omega, show (6 * q + 1 + 1) % 6 = 2 by omega,
          show (4 * (6 * q + 1) + 4) / 3 = 8 * q + 2 by omega, show (4 * (6 * q + 1 + 1) + 2) / 3 = 8 * q + 3 by omega]
        generalize (1 / 4 : ℚ) ^ (6 * q + 1) = y
        generalize (1 / 2 : ℚ) ^ ((6 * q + 1) * (6 * q + 1 - 1)) = x
        constructor
        · norm_num <;> ring
        · push_cast; norm_num <;> ring
      · have d1 : Even (6 * q + 2) := by rw [E0]; decide
        have d2 : ¬ Even (6 * q + 2 + 1) := by rw [Nat.even_add_one]; exact not_not.2 d1
        rw [if_pos d1, if_neg d2, show (6 * q + 2) / 6 = q by omega, show (6 * q + 2 + 1) / 6 = q by omega, show (6 * q + 2) % 6 = 2 by omega, show (6 * q + 2 + 1) % 6 = 3 by omega,
          show (4 * (6 * q + 2) + 2) / 3 = 8 * q + 3 by omega, show (4 * (6 * q + 2 + 1) + 4) / 3 = 8 * q + 5 by omega]
        generalize (1 / 4 : ℚ) ^ (6 * q + 2) = y
        generalize (1 / 2 : ℚ) ^ ((6 * q + 2) * (6 * q + 2 - 1)) = x
        constructor
        · norm_num <;> ring
        · push_cast; norm_num <;> ring
      · have d1 : ¬ Even (6 * q + 3) := by rw [E0]; decide
        have d2 : Even (6 * q + 3 + 1) := by rw [Nat.even_add_one]; exact d1
        rw [if_neg d1, if_pos d2, show (6 * q + 3) / 6 = q by omega, show (6 * q + 3 + 1) / 6 = q by omega, show (6 * q + 3) % 6 = 3 by omega, show (6 * q + 3 + 1) % 6 = 4 by omega,
          show (4 * (6 * q + 3) + 4) / 3 = 8 * q + 5 by omega, show (4 * (6 * q + 3 + 1) + 2) / 3 = 8 * q + 6 by omega]
        generalize (1 / 4 : ℚ) ^ (6 * q + 3) = y
        generalize (1 / 2 : ℚ) ^ ((6 * q + 3) * (6 * q + 3 - 1)) = x
        constructor
        · norm_num <;> ring
        · push_cast; norm_num <;> ring
      · have d1 : Even (6 * q + 4) := by rw [E0]; decide
        have d2 : ¬ Even (6 * q + 4 + 1) := by rw [Nat.even_add_one]; exact not_not.2 d1
        rw [if_pos d1, if_neg d2, show (6 * q + 4) / 6 = q by omega, show (6 * q + 4 + 1) / 6 = q by omega, show (6 * q + 4) % 6 = 4 by omega, show (6 * q + 4 + 1) % 6 = 5 by omega,
          show (4 * (6 * q + 4) + 2) / 3 = 8 * q + 6 by omega, show (4 * (6 * q + 4 + 1) + 4) / 3 = 8 * q + 8 by omega]
        generalize (1 / 4 : ℚ) ^ (6 * q + 4) = y
        generalize (1 / 2 : ℚ) ^ ((6 * q + 4) * (6 * q + 4 - 1)) = x
        constructor
        · norm_num <;> ring
        · push_cast; norm_num <;> ring
      · have d1 : ¬ Even (6 * q + 5) := by rw [E0]; decide
        have d2 : Even (6 * q + 5 + 1) := by rw [Nat.even_add_one]; exact d1
        rw [if_neg d1, if_pos d2, show (6 * q + 5) / 6 = q by omega, show (6 * q + 5 + 1) / 6 = q + 1 by omega, show (6 * q + 5) % 6 = 5 by omega, show (6 * q + 5 + 1) % 6 = 0 by omega,
          show (4 * (6 * q + 5) + 4) / 3 = 8 * q + 8 by omega, show (4 * (6 * q + 5 + 1) + 2) / 3 = 8 * q + 8 by omega]
        generalize (1 / 4 : ℚ) ^ (6 * q + 5) = y
        generalize (1 / 2 : ℚ) ^ ((6 * q + 5) * (6 * q + 5 - 1)) = x
        constructor
        · norm_num <;> ring
        · push_cast; norm_num <;> ring
  have hE : E Y n = (∏ k ∈ range n, g k) * (1 + Y * ∑ k ∈ range n, (S k).eval 1 ^ 2 / g k) := by
    rw [← hS.hankel gne Y n]; unfold E; congr 1; ext i j; simp only [Matrix.of_apply]; rw [L_mom']
  rw [hE, key.1, key.2]; ring

/-- the formulas as printed in Conjecture 16 -/
def Printed717 : Prop := ∀ (Y : ℚ) (n : ℕ), 1 ≤ n → D Y n = -(1 / 2) ^ ((n - 1) ^ 2) * (Y * (n - 3) + 1)
def Printed718 : Prop := ∀ (Y : ℚ) (n : ℕ), 1 ≤ n → E Y n = (-1) ^ (n / 6) * (1 / 2) ^ (n * (n - 1)) *
      (((if Even n then (4 * n + 2) / 3 else (4 * n + 4) / 3 : ℕ) : ℚ) / 2 * Y + 1)

theorem printed717_false : ¬ Printed717 := fun h => by
  have h1 := h 0 1 le_rfl
  rw [D_eq 0 1 le_rfl] at h1; norm_num at h1

theorem printed718_false : ¬ Printed718 := fun h => by
  have h1 := h 0 2 (by norm_num)
  rw [E_eq 0 2 (by norm_num)] at h1; norm_num at h1

end KH

#print axioms KH.D_eq
#print axioms KH.E_eq
#print axioms KH.printed717_false
#print axioms KH.printed718_false
