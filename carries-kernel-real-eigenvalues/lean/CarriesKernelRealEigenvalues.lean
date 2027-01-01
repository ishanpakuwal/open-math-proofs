import Mathlib

open Matrix Finset

namespace CarryK

/-- Toeplitz matrix with symbol `a`: entry `(i,j)` is `a (j - i)`. -/
def toep (n : ℕ) (a : ℤ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => a ((j : ℤ) - (i : ℤ))

/-- Same, but with first row replaced by `u`. -/
def hess (n : ℕ) (u : ℕ → ℝ) (a : ℤ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) = 0 then u j else a ((j : ℤ) - (i : ℤ))

lemma toep_eq_hess (n : ℕ) (a : ℤ → ℝ) : toep n a = hess n (fun j => a j) a := by
  ext i j
  unfold toep hess
  split_ifs with h
  · simp [h]
  · rfl

lemma det_hess_one (u : ℕ → ℝ) (a : ℤ → ℝ) : (hess 1 u a).det = u 0 := by
  rw [Matrix.det_unique]
  simp [hess]

lemma det_hess_succ_succ (n : ℕ) (u : ℕ → ℝ) (a : ℤ → ℝ)
    (ha : ∀ m : ℤ, m < -1 → a m = 0) :
    (hess (n + 2) u a).det =
      u 0 * (toep (n + 1) a).det - a (-1) * (hess (n + 1) (fun j => u (j + 1)) a).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ i : Fin n, (-1 : ℝ) ^ ((i.succ.succ : Fin (n+2)) : ℕ) *
      hess (n + 2) u a i.succ.succ 0 *
      ((hess (n + 2) u a).submatrix (i.succ.succ).succAbove Fin.succ).det = 0 := by
    intro i
    have : hess (n + 2) u a i.succ.succ 0 = 0 := by
      unfold hess
      simp only [Fin.val_succ, Fin.val_zero, Nat.cast_zero]
      rw [if_neg (by omega)]
      apply ha
      push_cast
      omega
    rw [this]; ring
  rw [Finset.sum_eq_zero (fun i _ => hrest i), add_zero]
  have h0 : (hess (n + 2) u a).submatrix (Fin.succAbove 0) Fin.succ = toep (n + 1) a := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hess, toep, Fin.val_succ]
    rw [if_neg (by omega)]
    congr 1
    push_cast; ring
  have h1 : (hess (n + 2) u a).submatrix (Fin.succAbove (Fin.succ (0 : Fin (n+1)))) Fin.succ =
      hess (n + 1) (fun j => u (j + 1)) a := by
    ext i j
    simp only [Matrix.submatrix_apply, hess, Fin.val_succ]
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨k, rfl⟩
    · subst hi
      have : (Fin.succAbove (Fin.succ (0 : Fin (n+1))) (0 : Fin (n + 1))) = 0 := rfl
      rw [this]; simp
    · have : (Fin.succAbove (Fin.succ (0 : Fin (n+1))) k.succ) = k.succ.succ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]
      rw [this]
      simp only [Fin.val_succ]
      rw [if_neg (by omega), if_neg (by omega)]
      congr 1
      push_cast; ring
  rw [h0, h1]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succ_zero_eq_one, Fin.val_one, pow_one]
  have e0 : hess (n + 2) u a 0 0 = u 0 := by simp [hess]
  have e1 : hess (n + 2) u a 1 0 = a (-1) := by
    simp [hess]
  rw [e0, e1]
  ring

/-- Expansion of the generalized Hessenberg determinant. -/
lemma det_hess_formula (a : ℤ → ℝ) (ha : ∀ m : ℤ, m < -1 → a m = 0) :
    ∀ (n : ℕ) (u : ℕ → ℝ), (hess (n + 1) u a).det =
      ∑ k ∈ range (n + 1), (-a (-1)) ^ k * u k * (toep (n - k) a).det := by
  intro n
  induction n with
  | zero =>
    intro u
    rw [det_hess_one]
    simp [toep]
  | succ n ih =>
    intro u
    rw [det_hess_succ_succ n u a ha, ih, Finset.sum_range_succ' _ (n + 1)]
    simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ]
    rw [Finset.mul_sum]
    have : ∀ k ∈ range (n + 1), a (-1) * ((-a (-1)) ^ k * u (k + 1) * (toep (n - k) a).det) =
        -((-a (-1)) ^ k * -a (-1) * u (k + 1) * (toep (n + 1 - (k + 1)) a).det) := by
      intro k _
      rw [show n + 1 - (k + 1) = n - k by omega]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
    ring

lemma det_toep_succ (a : ℤ → ℝ) (ha : ∀ m : ℤ, m < -1 → a m = 0) (n : ℕ) :
    (toep (n + 1) a).det =
      ∑ k ∈ range (n + 1), (-a (-1)) ^ k * a k * (toep (n - k) a).det := by
  rw [toep_eq_hess, det_hess_formula a ha]

end CarryK

namespace CarryK
open PowerSeries

noncomputable def g (b : ℕ) (j : ℕ) : ℝ := (-1) ^ j * (b.choose (j + 1) : ℝ)
noncomputable def G (b : ℕ) : PowerSeries ℝ := PowerSeries.mk (g b)
noncomputable def e (b : ℕ) (m : ℕ) : ℝ := coeff m (G b)⁻¹

/-- The carries kernel `K(i,j) = k(j-i)`, where `∑ k(m) t^m = 1/(1-(1-t)^b)`;
here `k(m) = e b (m+1)` and `t * G b = 1 - (1-t)^b`. -/
noncomputable def kmat (b n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) ≤ (j : ℕ) + 1 then e b ((j : ℕ) + 1 - i) else 0

noncomputable def sym (b : ℕ) (x : ℝ) : ℤ → ℝ := fun m =>
  (if m = 0 then x else 0) - (if -1 ≤ m then e b (m + 1).toNat else 0)

lemma G_const (b : ℕ) : constantCoeff (G b) = b := by
  simp [G, g, ← coeff_zero_eq_constantCoeff_apply]

lemma e_zero (b : ℕ) : e b 0 = (b : ℝ)⁻¹ := by
  simp [e, coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, G_const]

lemma sym_lt (b : ℕ) (x : ℝ) : ∀ m : ℤ, m < -1 → sym b x m = 0 := by
  intro m hm
  simp [sym, show m ≠ 0 by omega, show ¬ (-1 ≤ m) by omega]

lemma sym_neg_one (b : ℕ) (x : ℝ) : sym b x (-1) = -(b : ℝ)⁻¹ := by
  simp [sym, e_zero]

lemma sym_nat (b : ℕ) (x : ℝ) (k : ℕ) :
    sym b x k = (if k = 0 then x else 0) - e b (k + 1) := by
  have h1 : (-1 : ℤ) ≤ k := by omega
  have h2 : ((k : ℤ) + 1).toNat = k + 1 := by omega
  simp [sym, h1, h2]

lemma charmat_eq (b n : ℕ) (x : ℝ) :
    Matrix.scalar (Fin n) x - kmat b n = toep n (sym b x) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, kmat, toep, sym]
  have hij : (i = j) ↔ ((j : ℤ) - (i : ℤ) = 0) := by
    rw [Fin.ext_iff]; omega
  by_cases h : i = j
  · subst h; simp
  · have h' : ¬ ((j : ℤ) - (i : ℤ) = 0) := by rwa [hij] at h
    rw [if_neg h, if_neg h']
    by_cases h2 : (i : ℕ) ≤ (j : ℕ) + 1
    · rw [if_pos h2, if_pos (show (-1 : ℤ) ≤ (j : ℤ) - (i : ℤ) by omega)]
      rw [show ((j : ℤ) - (i : ℤ) + 1).toNat = (j : ℕ) + 1 - i by omega]
    · rw [if_neg h2, if_neg (show ¬ ((-1 : ℤ) ≤ (j : ℤ) - (i : ℤ)) by omega)]

lemma Dser_mul (b : ℕ) (x : ℝ) :
    PowerSeries.mk (fun n => (toep n (sym b x)).det) *
      (1 - X * PowerSeries.mk (fun k => (e b 0) ^ k * sym b x k)) = 1 := by
  ext n
  rcases n with _ | n
  · simp [toep, coeff_zero_eq_constantCoeff_apply]
  · rw [mul_sub, mul_one, map_sub, coeff_one, if_neg (by omega), coeff_mk,
      show PowerSeries.mk (fun n => (toep n (sym b x)).det) *
        (X * PowerSeries.mk (fun k => (e b 0) ^ k * sym b x k)) =
        X * (PowerSeries.mk (fun k => (e b 0) ^ k * sym b x k) *
          PowerSeries.mk (fun n => (toep n (sym b x)).det)) by ring,
      coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      det_toep_succ _ (sym_lt b x) n, sym_neg_one, neg_neg, ← e_zero]
    simp only [coeff_mk]
    rw [sub_eq_zero]

noncomputable def T (b : ℕ) (x : ℝ) : PowerSeries ℝ := (1 - C x * X * G b)⁻¹

lemma T_mul (b : ℕ) (x : ℝ) : T b x * (1 - C x * X * G b) = 1 := by
  apply PowerSeries.inv_mul_cancel
  simp

noncomputable def tau (b : ℕ) (x : ℝ) (m : ℕ) : ℝ := coeff m (T b x)
noncomputable def sig (b : ℕ) (x : ℝ) (n : ℕ) : ℝ := coeff n (G b * T b x)

lemma Xc (b : ℕ) (x : ℝ) :
    X * PowerSeries.mk (fun k => sym b x k) = C x * X - (G b)⁻¹ + C (e b 0) := by
  ext n
  rcases n with _ | n
  · simp [coeff_zero_eq_constantCoeff_apply, e]
  · rw [coeff_succ_X_mul, coeff_mk, sym_nat, map_add, map_sub, coeff_C,
      if_neg (show n + 1 ≠ 0 by omega), add_zero, coeff_C_mul, coeff_X]
    simp only [e]
    by_cases h : n = 0
    · subst h; simp
    · rw [if_neg h, if_neg (show n + 1 ≠ 1 by omega)]; ring

lemma key (b : ℕ) (hb : 1 ≤ b) (x : ℝ) :
    (G b * T b x) * (1 - C (b : ℝ) * X * PowerSeries.mk (fun k => sym b x k)) = C (b : ℝ) := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hGG : G b * (G b)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [G_const]; exact hb0)
  have hbe : C (b : ℝ) * C (e b 0) = 1 := by
    rw [← map_mul, e_zero, mul_inv_cancel₀ hb0, map_one]
  have hT := T_mul b x
  rw [mul_assoc (C (b:ℝ)), Xc]
  linear_combination (C (b:ℝ) * T b x) * hGG + C (b:ℝ) * hT - (G b * T b x) * hbe

lemma det_eq_sig (b : ℕ) (hb : 1 ≤ b) (x : ℝ) (n : ℕ) :
    (b : ℝ) ^ (n + 1) * (toep n (sym b x)).det = sig b x n := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hC : ∀ r : ℝ, rescale ((b : ℝ)⁻¹) (C r) = C r := by
    intro r; ext m; rcases m with _ | m <;> simp [coeff_C]
  have hr : rescale ((b : ℝ)⁻¹) (C (b : ℝ) * X * PowerSeries.mk (fun k => sym b x k)) =
      X * PowerSeries.mk (fun k => (e b 0) ^ k * sym b x k) := by
    ext m
    rcases m with _ | m
    · simp [coeff_zero_eq_constantCoeff_apply]
    · rw [coeff_rescale, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_mk,
        coeff_mk, e_zero, pow_succ]
      field_simp
  have h2 : rescale ((b : ℝ)⁻¹) (G b * T b x) *
      (1 - X * PowerSeries.mk (fun k => (e b 0) ^ k * sym b x k)) = C (b : ℝ) := by
    have h := congrArg (rescale ((b : ℝ)⁻¹)) (key b hb x)
    rw [map_mul (rescale _) (G b * T b x), map_sub, map_one, hr, hC] at h
    exact h
  have hu : constantCoeff (1 - X * PowerSeries.mk (fun k => (e b 0) ^ k * sym b x k)) ≠ 0 := by
    simp
  have hD := (PowerSeries.eq_inv_iff_mul_eq_one hu).mpr (Dser_mul b x)
  have hS : C (b : ℝ)⁻¹ * rescale ((b : ℝ)⁻¹) (G b * T b x) =
      (1 - X * PowerSeries.mk (fun k => (e b 0) ^ k * sym b x k))⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hu, mul_assoc, h2, ← map_mul, inv_mul_cancel₀ hb0,
      map_one]
  have := congrArg (coeff n) (hD.trans hS.symm)
  rw [coeff_mk, coeff_C_mul, coeff_rescale] at this
  rw [this, sig, inv_pow, ← mul_assoc, ← mul_assoc, pow_succ, mul_assoc ((b:ℝ)^n),
    mul_inv_cancel₀ hb0, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hb0), one_mul]

lemma tau_zero (b : ℕ) (x : ℝ) : tau b x 0 = 1 := by
  have h := congrArg (coeff 0) (T_mul b x)
  simpa [tau, coeff_zero_eq_constantCoeff_apply] using h

lemma tau_succ (b : ℕ) (x : ℝ) (m : ℕ) :
    tau b x (m + 1) = x * ∑ j ∈ Finset.range (m + 1), g b j * tau b x (m - j) := by
  have h := congrArg (coeff (m + 1)) (T_mul b x)
  rw [mul_sub, mul_one, map_sub, coeff_one, if_neg (by omega),
    show T b x * (C x * X * G b) = C x * (X * (G b * T b x)) by ring,
    coeff_C_mul, coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at h
  simp only [G, coeff_mk] at h
  simp only [tau]
  linarith

lemma sig_eq (b : ℕ) (x : ℝ) (n : ℕ) :
    sig b x n = ∑ j ∈ Finset.range (n + 1), g b j * tau b x (n - j) := by
  simp only [sig, tau, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, G, coeff_mk]

lemma x_sig (b : ℕ) (x : ℝ) (n : ℕ) : x * sig b x n = tau b x (n + 1) := by
  rw [sig_eq, tau_succ]

end CarryK

namespace CarryK
open Polynomial Finset

/-- `N` times the Frobenius-type operator. -/
noncomputable def Lop (b N : ℕ) (F : ℝ[X]) : ℝ[X] :=
  (C ((b : ℝ) - 1 + N) + C (((b : ℝ) - 1) * ((N : ℝ) - 1)) * X) * F +
    C (b : ℝ) * X * (1 - X) * derivative F

/-- The Eulerian-type polynomials `A_N` (residue class `b-1`). -/
noncomputable def A (b : ℕ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | (N + 2) => C ((N : ℝ) + 1)⁻¹ * Lop b (N + 1) (A b (N + 1))

lemma A_zero (b : ℕ) : A b 0 = 0 := rfl
lemma A_one (b : ℕ) : A b 1 = 1 := rfl

lemma A_rec (b N : ℕ) (hN : 1 ≤ N) : C (N : ℝ) * A b (N + 1) = Lop b N (A b N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  show C ((M + 1 : ℕ) : ℝ) * (C ((M : ℝ) + 1)⁻¹ * Lop b (M + 1) (A b (M + 1))) = _
  rw [← mul_assoc, ← map_mul, Nat.cast_succ, mul_inv_cancel₀ (by positivity), map_one, one_mul]

lemma Lop_add (b N : ℕ) (F H : ℝ[X]) : Lop b N (F + H) = Lop b N F + Lop b N H := by
  simp only [Lop, derivative_add]; ring

lemma Lop_sub (b N : ℕ) (F H : ℝ[X]) : Lop b N (F - H) = Lop b N F - Lop b N H := by
  simp only [Lop, derivative_sub]; ring

lemma Lop_Cmul (b N : ℕ) (r : ℝ) (F : ℝ[X]) : Lop b N (C r * F) = C r * Lop b N F := by
  simp only [Lop, derivative_mul, derivative_C, zero_mul, zero_add]; ring

lemma Lop_sum (b N : ℕ) (s : Finset ℕ) (f : ℕ → ℝ[X]) :
    Lop b N (∑ i ∈ s, f i) = ∑ i ∈ s, Lop b N (f i) := by
  simp only [Lop, derivative_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma Lop_X (b N : ℕ) (F : ℝ[X]) :
    Lop b N (X * F) = X * Lop b N F + C (b : ℝ) * X * (1 - X) * F := by
  simp only [Lop, derivative_mul, derivative_X, one_mul]; ring

lemma Lop_zero (b N : ℕ) : Lop b N 0 = 0 := by simp [Lop]

/-- Per-term identity. -/
lemma Lop_term (b N i : ℕ) (hN : 1 ≤ N) :
    Lop b N ((1 - X) ^ i * A b (N - i)) =
      (1 - X) ^ i * (C ((N : ℝ) - i) * A b (N + 1 - i) + C (i : ℝ) * (1 - X) * A b (N - i)) := by
  rcases lt_trichotomy i N with h | h | h
  · have hr := A_rec b (N - i) (by omega)
    rw [show N + 1 - i = N - i + 1 by omega]
    have hc : ((N - i : ℕ) : ℝ) = (N : ℝ) - i := by push_cast [Nat.cast_sub h.le]; ring
    rw [hc] at hr
    rw [hr]
    simp only [Lop, derivative_mul, derivative_pow, derivative_sub, derivative_one,
      derivative_X, zero_sub, hc]
    rcases i with _ | k
    · simp
    · rw [show k + 1 - 1 = k by omega]
      simp only [map_add, map_sub, map_mul, map_natCast, map_one, pow_succ]
      push_cast
      ring
  · subst h; simp [A_zero, Lop_zero]
  · rw [show N - i = 0 by omega, show N + 1 - i = 0 by omega]; simp [A_zero, Lop_zero]

noncomputable def coef (b i : ℕ) : ℝ := (b.choose i : ℝ) * (-1) ^ i

noncomputable def Phi (b N : ℕ) : ℝ[X] :=
  (∑ i ∈ range (b + 1), C (coef b i) * ((1 - X) ^ i * A b (N - i))) - X * A b N

lemma sum_shift (b : ℕ) (u : ℕ → ℝ[X]) :
    ∑ i ∈ range (b + 1), C (coef b i) * (C ((i : ℝ) - b) * u (i + 1)) =
      ∑ i ∈ range (b + 1), C (coef b i) * (C (i : ℝ) * u i) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ' _ b]
  simp only [sub_self, map_zero, zero_mul, mul_zero, add_zero, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have h := Nat.choose_succ_right_eq b i
  have h' : ((b.choose (i + 1) : ℝ)) * ((i : ℝ) + 1) = (b.choose i : ℝ) * ((b : ℝ) - i) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast [Nat.cast_sub hi.le] at this
    linarith
  simp only [coef, ← mul_assoc, ← map_mul]
  congr 2
  push_cast
  linear_combination ((-1 : ℝ) ^ i) * h'

lemma Phi_step (b N : ℕ) (hN : 1 ≤ N) :
    C (N : ℝ) * Phi b (N + 1) + C (b : ℝ) * (1 - X) * Phi b N = Lop b N (Phi b N) := by
  set u : ℕ → ℝ[X] := fun i => (1 - X) ^ i * A b (N + 1 - i) with hu
  have hsum := sum_shift b u
  have hterm : ∀ i ∈ range (b + 1), C (coef b i) * Lop b N ((1 - X) ^ i * A b (N - i)) =
      C (coef b i) * (C (N : ℝ) * u i + C (b : ℝ) * u (i + 1)) +
      (C (coef b i) * (C ((i : ℝ) - b) * u (i + 1)) - C (coef b i) * (C (i : ℝ) * u i)) := by
    intro i _
    rw [Lop_term b N i hN]
    simp only [hu, show N + 1 - (i + 1) = N - i by omega]
    simp only [map_sub, map_natCast, pow_succ]
    ring
  have hL : Lop b N (Phi b N) =
      ∑ i ∈ range (b + 1), C (coef b i) * Lop b N ((1 - X) ^ i * A b (N - i)) -
        (X * Lop b N (A b N) + C (b : ℝ) * X * (1 - X) * A b N) := by
    simp only [Phi, Lop_sub, Lop_sum, Lop_Cmul, Lop_X]
  have S1 : ∑ i ∈ range (b + 1), C (coef b i) * (C (N : ℝ) * u i + C (b : ℝ) * u (i + 1)) =
      C (N : ℝ) * ∑ i ∈ range (b + 1), C (coef b i) * u i +
        C (b : ℝ) * (1 - X) * ∑ i ∈ range (b + 1), C (coef b i) * ((1 - X) ^ i * A b (N - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hu, show N + 1 - (i + 1) = N - i by omega, pow_succ]
    ring
  have hP1 : Phi b (N + 1) = ∑ i ∈ range (b + 1), C (coef b i) * u i - X * A b (N + 1) := by
    simp only [Phi, hu]
  rw [hL, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum,
    sub_self, add_zero, S1, ← A_rec b N hN, hP1]
  simp only [Phi]
  ring

lemma A_two (b : ℕ) : A b 2 = C (b : ℝ) := by
  show C ((0 : ℕ) + (1 : ℝ))⁻¹ * Lop b (0 + 1) (A b (0 + 1)) = _
  simp [Lop, A_one]

lemma Phi_two (b : ℕ) (hb : 1 ≤ b) : Phi b 2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  simp only [Phi]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∀ i ∈ range m, C (coef (m + 1) (i + 1 + 1)) *
      ((1 - X) ^ (i + 1 + 1) * A (m + 1) (2 - (i + 1 + 1))) = 0 := by
    intro i _; rw [show 2 - (i + 1 + 1) = 0 by omega]; simp [A_zero]
  rw [Finset.sum_eq_zero hz, A_two]
  simp [coef, A_one]
  ring

lemma Phi_zero (b : ℕ) (hb : 1 ≤ b) : ∀ N, 2 ≤ N → Phi b N = 0 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact Phi_two b hb
  | succ N hN ih =>
    have h := Phi_step b N (by omega)
    rw [ih, mul_zero, add_zero, Lop_zero] at h
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have := congrArg (fun p => C (N : ℝ)⁻¹ * p) h
    simp only [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hN0, map_one, one_mul] at this
    exact this

end CarryK

namespace CarryK
open Polynomial Finset

lemma g_eq_zero (b i : ℕ) (h : b ≤ i) : g b i = 0 := by
  simp [g, Nat.choose_eq_zero_of_lt (show b < i + 1 by omega)]

lemma order_b_eval (b N : ℕ) (hb : 1 ≤ b) (hN : 2 ≤ N) (x : ℝ) (hx : x ≠ 0) :
    eval (1 - x⁻¹) (A b N) =
      ∑ i ∈ range b, g b i * x⁻¹ ^ i * eval (1 - x⁻¹) (A b (N - 1 - i)) := by
  have h := congrArg (eval (1 - x⁻¹)) (Phi_zero b hb N hN)
  simp only [Phi, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_one,
    eval_zero, sub_sub_cancel] at h
  rw [Finset.sum_range_succ'] at h
  simp only [coef, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
    Nat.sub_zero] at h
  have e : ∀ i ∈ range b, (b.choose (i + 1) : ℝ) * (-1) ^ (i + 1) * (x⁻¹ ^ (i + 1) *
      eval (1 - x⁻¹) (A b (N - (i + 1)))) =
      -(x⁻¹ * (g b i * x⁻¹ ^ i * eval (1 - x⁻¹) (A b (N - 1 - i)))) := by
    intro i _
    rw [show N - (i + 1) = N - 1 - i by omega]
    simp only [g]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib, ← Finset.mul_sum] at h
  have hx' : x⁻¹ ≠ 0 := inv_ne_zero hx
  have : x⁻¹ * eval (1 - x⁻¹) (A b N) =
      x⁻¹ * ∑ i ∈ range b, g b i * x⁻¹ ^ i * eval (1 - x⁻¹) (A b (N - 1 - i)) := by
    linear_combination h
  exact mul_left_cancel₀ hx' this

lemma tau_link (b : ℕ) (hb : 1 ≤ b) (x : ℝ) (hx : x ≠ 0) :
    ∀ N, 1 ≤ N → tau b x (N - 1) = x ^ (N - 1) * eval (1 - x⁻¹) (A b N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rcases (show N = 1 ∨ 2 ≤ N by omega) with h | h
    · subst h; simp [tau_zero, A_one]
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
      rw [show M + 2 - 1 = M + 1 by omega, tau_succ, order_b_eval b (M + 2) hb h x hx,
        Finset.mul_sum, Finset.mul_sum]
      set F : ℕ → ℝ := fun i => g b i * (x ^ (M + 1) * x⁻¹ ^ i) *
        eval (1 - x⁻¹) (A b (M + 1 - i)) with hF
      have hL : ∑ j ∈ range (M + 1), x * (g b j * tau b x (M - j)) =
          ∑ j ∈ range (M + 1 + b), F j := by
        rw [← Finset.sum_subset (f := F) (s₁ := range (M + 1)) (s₂ := range (M + 1 + b))
          (by intro j; simp only [Finset.mem_range]; omega)
          (by
            intro j _ hj
            simp only [Finset.mem_range, not_lt] at hj
            simp [hF, show M + 1 - j = 0 by omega, A_zero])]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hih := ih (M + 1 - j) (by omega) (by omega)
        rw [show M + 1 - j - 1 = M - j by omega] at hih
        rw [hih, hF]
        simp only
        rw [show x ^ (M + 1) = x ^ (M - j) * x * x ^ j by
          rw [← pow_succ, ← pow_add]; congr 1; omega]
        have hj1 : x ^ j * x⁻¹ ^ j = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
        linear_combination (-(g b j) * x ^ (M - j) * x * eval (1 - x⁻¹) (A b (M + 1 - j))) * hj1
      have hR : ∑ i ∈ range b, x ^ (M + 1) *
          (g b i * x⁻¹ ^ i * eval (1 - x⁻¹) (A b (M + 2 - 1 - i))) =
          ∑ j ∈ range (M + 1 + b), F j := by
        rw [← Finset.sum_subset (f := F) (s₁ := range b) (s₂ := range (M + 1 + b))
          (by intro j; simp only [Finset.mem_range]; omega)
          (by
            intro j _ hj
            simp only [Finset.mem_range, not_lt] at hj
            simp [hF, g_eq_zero b j hj])]
        apply Finset.sum_congr rfl
        intro j _
        rw [hF, show M + 2 - 1 - j = M + 1 - j by omega]
        ring
      rw [hL, hR]

theorem charpoly_eval (b n : ℕ) (hb : 1 ≤ b) (x : ℝ) (hx : x ≠ 0) :
    (b : ℝ) ^ (n + 1) * x * (kmat b n).charpoly.eval x =
      x ^ (n + 1) * eval (1 - x⁻¹) (A b (n + 2)) := by
  rw [Matrix.eval_charpoly, charmat_eq, mul_comm ((b : ℝ) ^ (n + 1)) x, mul_assoc,
    det_eq_sig b hb, x_sig]
  have := tau_link b hb x hx (n + 2) (by omega)
  rw [show n + 2 - 1 = n + 1 by omega] at this
  exact this

end CarryK

namespace CarryK
open Polynomial Finset

/-- Real-rootedness invariant for `A b N`: positive multiple of `∏ (X - r i)` with
`r 0 > r 1 > ... > r (d-1)`, all negative, plus a degree bound. -/
def RR (b N : ℕ) : Prop := ∃ (a : ℝ) (d : ℕ) (r : ℕ → ℝ), 0 < a ∧
  (∀ i j, i < j → j < d → r j < r i) ∧ (∀ i, i < d → r i < 0) ∧
  A b N = C a * ∏ i ∈ range d, (X - C (r i)) ∧ b - 1 + N ≤ b * (N - d)

lemma RR_one (b : ℕ) (hb : 1 ≤ b) : RR b 1 :=
  ⟨1, 0, fun _ => 0, one_pos, by intros; omega, by intros; omega, by simp [A_one],
    by simp; omega⟩

lemma ivt_root (f : ℝ[X]) (x y : ℝ) (hxy : x < y) (h : eval x f * eval y f < 0) :
    ∃ c, x < c ∧ c < y ∧ eval c f = 0 := by
  have hc : ContinuousOn (fun t => eval t f) (Set.Icc x y) := f.continuous.continuousOn
  rcases lt_or_gt_of_ne (show eval x f ≠ 0 by intro h0; rw [h0, zero_mul] at h; exact lt_irrefl _ h)
    with hx | hx
  · have hy : 0 < eval y f := by
      by_contra hy; push Not at hy; nlinarith
    obtain ⟨c, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo hxy.le hc ⟨hx, hy⟩
    exact ⟨c, h1, h2, h3⟩
  · have hy : eval y f < 0 := by
      by_contra hy; push Not at hy; nlinarith
    obtain ⟨c, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo' hxy.le hc ⟨hy, hx⟩
    exact ⟨c, h1, h2, h3⟩

lemma prod_neg_sign (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ j ∈ s, f j < 0) :
    0 < (-1) ^ s.card * ∏ j ∈ s, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have h2 := hf a (Finset.mem_insert_self a s)
    nlinarith

lemma erase_sign (d k : ℕ) (hk : k < d) (r : ℕ → ℝ)
    (hdec : ∀ i j, i < j → j < d → r j < r i) :
    0 < (-1) ^ k * ∏ j ∈ (range d).erase k, (r k - r j) := by
  rw [← Finset.prod_filter_mul_prod_filter_not ((range d).erase k) (fun j => j < k)]
  have hf : ((range d).erase k).filter (fun j => j < k) = range k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega
  rw [hf]
  have h1 := prod_neg_sign (range k) (fun j => r k - r j)
    (fun j hj => by rw [Finset.mem_range] at hj; have := hdec j k hj hk; linarith)
  rw [Finset.card_range] at h1
  have h2 : 0 < ∏ j ∈ ((range d).erase k).filter (fun j => ¬ j < k), (r k - r j) := by
    apply Finset.prod_pos
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hj
    have := hdec k j (by omega) hj.1.2
    linarith
  rw [← mul_assoc]
  exact mul_pos h1 h2

lemma coeff_Lop_succ (b N : ℕ) (F : ℝ[X]) (m : ℕ) :
    (Lop b N F).coeff (m + 1) =
      ((b : ℝ) - 1 + N) * F.coeff (m + 1) + ((b - 1) * (N - 1)) * F.coeff m +
        b * (m + 1) * F.coeff (m + 1) - b * m * F.coeff m := by
  have e : Lop b N F = C ((b : ℝ) - 1 + N) * F + C (((b : ℝ) - 1) * ((N : ℝ) - 1)) * (X * F) +
      C (b : ℝ) * (X * derivative F) - C (b : ℝ) * (X * (X * derivative F)) := by
    simp only [Lop]; ring
  rw [e]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative]
  rcases m with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma natDeg_Lop (b N : ℕ) (F : ℝ[X]) (d : ℕ) (hF : F.natDegree ≤ d) :
    (Lop b N F).natDegree ≤ d + 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [coeff_Lop_succ, coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k + 1),
    coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k)]
  ring

lemma coeff_Lop_top (b N : ℕ) (F : ℝ[X]) (d : ℕ) (hF : F.natDegree ≤ d) :
    (Lop b N F).coeff (d + 1) = (((b : ℝ) - 1) * ((N : ℝ) - 1) - b * d) * F.coeff d := by
  rw [coeff_Lop_succ, coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < d + 1)]
  ring

lemma RR_step (b N : ℕ) (hb : 1 ≤ b) (hN : 1 ≤ N) (h : RR b N) : RR b (N + 1) := by
  obtain ⟨a, d, r, ha, hdec, hneg, hA, hinv⟩ := h
  have hdN : d ≤ N := by
    by_contra hc; push Not at hc
    rw [show N - d = 0 by omega, mul_zero] at hinv; omega
  set P : ℝ[X] := ∏ i ∈ range d, (X - C (r i)) with hP
  set B : ℝ[X] := Lop b N (A b N) with hB
  have hAN1 : A b (N + 1) = C (N : ℝ)⁻¹ * B := by
    have hr := A_rec b N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [hB, ← hr, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hN0, map_one, one_mul]
  have hPmon : P.Monic := monic_prod_X_sub_C _ _
  have hPdeg : P.natDegree = d := by
    rw [hP, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp [natDegree_X_sub_C]
  -- value at 0
  have hA0 : 0 < eval 0 (A b N) := by
    rw [hA, eval_mul, eval_C, eval_prod]
    apply mul_pos ha
    apply Finset.prod_pos
    intro i hi; rw [Finset.mem_range] at hi
    simp only [eval_sub, eval_X, eval_C, zero_sub]
    linarith [hneg i hi]
  have hB0 : 0 < eval 0 B := by
    have : eval 0 B = ((b : ℝ) - 1 + N) * eval 0 (A b N) := by
      simp [hB, Lop]
    rw [this]
    apply mul_pos _ hA0
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  -- values at the roots
  have hBr : ∀ k, k < d → 0 < (-1) ^ (k + 1) * eval (r k) B := by
    intro k hk
    have hsplit : A b N = C a * ((X - C (r k)) * ∏ j ∈ (range d).erase k, (X - C (r j))) := by
      rw [hA, hP, Finset.mul_prod_erase _ (fun j => X - C (r j)) (Finset.mem_range.mpr hk)]
    have hAr : eval (r k) (A b N) = 0 := by
      rw [hsplit]; simp
    have hdA : eval (r k) (derivative (A b N)) =
        a * ∏ j ∈ (range d).erase k, (r k - r j) := by
      rw [hsplit, derivative_mul, derivative_C, zero_mul, zero_add, derivative_mul]
      simp [eval_prod]
    have hval : eval (r k) B = (b : ℝ) * r k * (1 - r k) * (a * ∏ j ∈ (range d).erase k, (r k - r j)) := by
      rw [hB]; simp only [Lop, eval_add, eval_mul, hAr, eval_C, eval_X, eval_sub, eval_one, hdA]
      ring
    rw [hval]
    have hs := erase_sign d k hk r hdec
    have hrk := hneg k hk
    have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have : 0 < (b : ℝ) * (-r k) * (1 - r k) * a := by
      apply mul_pos (mul_pos (mul_pos hbpos (by linarith)) (by linarith)) ha
    calc (0 : ℝ) < ((b : ℝ) * (-r k) * (1 - r k) * a) *
          ((-1) ^ k * ∏ j ∈ (range d).erase k, (r k - r j)) := mul_pos this hs
      _ = _ := by ring
  -- sign pattern at the points t
  let t : ℕ → ℝ := fun k => if k = 0 then 0 else r (k - 1)
  have ht0 : t 0 = 0 := by simp [t]
  have htS : ∀ k, t (k + 1) = r k := by intro k; simp [t]
  have hS : ∀ k, k ≤ d → 0 < (-1) ^ k * eval (t k) B := by
    intro k hk
    rcases k with _ | j
    · rw [ht0]; simpa using hB0
    · rw [htS]; exact hBr j (by omega)
  have htle : ∀ i j, i ≤ j → j ≤ d → t j ≤ t i := by
    intro i j hij hj
    rcases i with _ | i
    · rcases j with _ | j
      · rfl
      · rw [ht0, htS]; exact (hneg j (by omega)).le
    · rcases j with _ | j
      · omega
      · rw [htS, htS]
        rcases (show i = j ∨ i < j by omega) with h | h
        · rw [h]
        · exact (hdec i j h (by omega)).le
  have hex : ∀ k, ∃ u, k < d → (t (k + 1) < u ∧ u < t k ∧ eval u B = 0) := by
    intro k
    by_cases hk : k < d
    · have hlt : t (k + 1) < t k := by
        rw [htS]
        rcases k with _ | j
        · rw [ht0]; exact hneg 0 hk
        · rw [htS]; exact hdec j (j + 1) (by omega) hk
      have h1 := hS (k + 1) (by omega)
      have h2 := hS k (by omega)
      have hprod : eval (t (k + 1)) B * eval (t k) B < 0 := by
        have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hm : ((-1 : ℝ) ^ (k + 1) * eval (t (k + 1)) B) * ((-1) ^ k * eval (t k) B) =
            -(eval (t (k + 1)) B * eval (t k) B) := by
          rw [pow_succ]
          linear_combination (-(eval (t (k + 1)) B * eval (t k) B)) * hsq
        nlinarith [mul_pos h1 h2]
      obtain ⟨c, hc1, hc2, hc3⟩ := ivt_root B _ _ hlt hprod
      exact ⟨c, fun _ => ⟨hc1, hc2, hc3⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose u hu using hex
  have hudec : ∀ i j, i < j → j < d → u j < u i := by
    intro i j hij hj
    have h1 := (hu j hj).2.1
    have h2 := (hu i (by omega)).1
    have h3 := htle (i + 1) j (by omega) (by omega)
    linarith
  have huneg : ∀ i, i < d → u i < 0 := by
    intro i hi
    have := (hu i hi).2.1
    have := htle 0 i (by omega) (by omega)
    rw [ht0] at this; linarith
  set Pu : ℝ[X] := ∏ i ∈ range d, (X - C (u i)) with hPu
  have hPumon : Pu.Monic := monic_prod_X_sub_C _ _
  have hPudeg : Pu.natDegree = d := by
    rw [hPu, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp [natDegree_X_sub_C]
  have hdvd : Pu ∣ B := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      apply isCoprime_X_sub_C_of_isUnit_sub
      apply Ne.isUnit
      intro h0
      rcases lt_or_gt_of_ne hij with h | h
      · have := hudec i j h hj; linarith
      · have := hudec j i h hi; linarith
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [dvd_iff_isRoot]
      exact (hu i hi).2.2
  obtain ⟨Q, hQ⟩ := hdvd
  have hBne : B ≠ 0 := by intro h0; rw [h0, eval_zero] at hB0; exact lt_irrefl _ hB0
  have hQne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hBne hQ
  have hAdeg : (A b N).natDegree ≤ d := by
    rw [hA]
    calc (C a * P).natDegree ≤ (C a).natDegree + P.natDegree := natDegree_mul_le
      _ = d := by rw [natDegree_C, hPdeg, zero_add]
  have hBdeg : B.natDegree ≤ d + 1 := natDeg_Lop b N _ d hAdeg
  have hQdeg : Q.natDegree ≤ 1 := by
    have := natDegree_mul hPumon.ne_zero hQne
    rw [← hQ, hPudeg] at this
    omega
  have hQform := eq_X_add_C_of_natDegree_le_one hQdeg
  set q1 := Q.coeff 1 with hq1
  set q0 := Q.coeff 0 with hq0
  have hcoefB : B.coeff (d + 1) = q1 := by
    rw [hQ, hQform, show Pu * (C q1 * X + C q0) = C q1 * (X * Pu) + C q0 * Pu by ring,
      coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show Pu.natDegree < d + 1 by omega), ← hPudeg,
      hPumon.coeff_natDegree]
    ring
  have hAd : (A b N).coeff d = a := by
    rw [hA, coeff_C_mul, ← hPdeg, hPmon.coeff_natDegree, mul_one]
  have hcoefB' : B.coeff (d + 1) = (((b : ℝ) - 1) * ((N : ℝ) - 1) - b * d) * a := by
    rw [hB, coeff_Lop_top b N _ d hAdeg, hAd]
  have hkey : ((b : ℝ) - 1) * ((N : ℝ) - 1) - b * d = (b * (N - d) : ℕ) - (b - 1 + N : ℕ) := by
    push_cast [Nat.cast_sub hdN, Nat.cast_sub hb]; ring
  have hq1nn : 0 ≤ q1 := by
    rw [← hcoefB, hcoefB', hkey]
    apply mul_nonneg _ ha.le
    have : ((b - 1 + N : ℕ) : ℝ) ≤ ((b * (N - d) : ℕ) : ℝ) := by exact_mod_cast hinv
    linarith
  have hPu0 : 0 < eval 0 Pu := by
    rw [hPu, eval_prod]
    apply Finset.prod_pos
    intro i hi; rw [Finset.mem_range] at hi
    simp only [eval_sub, eval_X, eval_C, zero_sub]
    linarith [huneg i hi]
  have hq0pos : 0 < q0 := by
    have : eval 0 B = eval 0 Pu * q0 := by
      rw [hQ, eval_mul, hQform]; simp
    rw [this] at hB0
    exact pos_of_mul_pos_right hB0 hPu0.le
  have hN0 : (0 : ℝ) < (N : ℝ)⁻¹ := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  rcases hq1nn.lt_or_eq with hq1pos | hq1z
  · -- degree goes up: one more root below t d
    set z : ℝ := -q0 / q1 with hz
    have hQz : Q = C q1 * (X - C z) := by
      have hzz : q1 * z = -q0 := by rw [hz]; field_simp
      rw [hQform, mul_sub, ← map_mul, hzz, map_neg]; ring
    have hPutd : 0 < (-1) ^ d * eval (t d) Pu := by
      rw [hPu, eval_prod]
      have := prod_neg_sign (range d) (fun i => t d - u i) (by
        intro i hi; rw [Finset.mem_range] at hi
        have h1 := (hu i hi).1
        have h2 := htle (i + 1) d (by omega) le_rfl
        linarith)
      rw [Finset.card_range] at this
      simpa [eval_sub, eval_X, eval_C] using this
    have hzt : z < t d := by
      have h1 := hS d le_rfl
      have hev : eval (t d) B = eval (t d) Pu * (q1 * (t d - z)) := by
        rw [hQ, eval_mul, hQz]; simp
      rw [hev] at h1
      have h3 : 0 < q1 * (t d - z) := by
        by_contra hc; push Not at hc
        have : (-1) ^ d * (eval (t d) Pu * (q1 * (t d - z))) =
            ((-1) ^ d * eval (t d) Pu) * (q1 * (t d - z)) := by ring
        rw [this] at h1
        nlinarith
      have := (mul_pos_iff_of_pos_left hq1pos).mp h3
      linarith
    let u' : ℕ → ℝ := fun k => if k < d then u k else z
    refine ⟨(N : ℝ)⁻¹ * q1, d + 1, u', mul_pos hN0 hq1pos, ?_, ?_, ?_, ?_⟩
    · intro i j hij hj
      simp only [u']
      rcases (show j < d ∨ j = d by omega) with h | h
      · rw [if_pos h, if_pos (by omega)]; exact hudec i j hij h
      · rw [if_neg (by omega), if_pos (by omega)]
        have h1 := (hu i (by omega)).1
        have h2 := htle (i + 1) d (by omega) le_rfl
        linarith
    · intro i hi
      simp only [u']
      rcases (show i < d ∨ i = d by omega) with h | h
      · rw [if_pos h]; exact huneg i h
      · rw [if_neg (by omega)]
        have := htle 0 d (by omega) le_rfl
        rw [ht0] at this; linarith
    · rw [hAN1, hQ, hQz, Finset.prod_range_succ]
      have : ∏ x ∈ range d, (X - C (u' x)) = Pu := by
        apply Finset.prod_congr rfl
        intro i hi; rw [Finset.mem_range] at hi; simp [u', hi]
      rw [this]
      simp only [u', lt_irrefl, if_false, map_mul]
      ring
    · have hgt : (b - 1 + N : ℕ) < b * (N - d) := by
        have h1 : 0 < ((b * (N - d) : ℕ) : ℝ) - (b - 1 + N : ℕ) := by
          rw [← hkey]
          have := hcoefB'; rw [hcoefB] at this
          rw [this] at hq1pos
          by_contra hc; push Not at hc
          nlinarith [hq1pos, ha]
        have : ((b - 1 + N : ℕ) : ℝ) < ((b * (N - d) : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      rw [show N + 1 - (d + 1) = N - d by omega]
      omega
  · -- degree stays
    refine ⟨(N : ℝ)⁻¹ * q0, d, u, mul_pos hN0 hq0pos, hudec, huneg, ?_, ?_⟩
    · rw [hAN1, hQ, hQform, ← hq1z]
      simp only [map_zero, zero_mul, zero_add, map_mul]
      ring
    · rw [show N + 1 - d = (N - d) + 1 by omega, mul_add, mul_one]
      omega

lemma RR_all (b : ℕ) (hb : 1 ≤ b) : ∀ N, 1 ≤ N → RR b N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact RR_one b hb
  | succ N hN ih => exact RR_step b N hb hN ih

end CarryK

namespace CarryK
open Polynomial Finset

lemma coeff_one_sub_X_pow (b m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.X : PowerSeries ℝ) ^ b) = (-1) ^ m * (b.choose m : ℝ) := by
  induction b generalizing m with
  | zero => rcases m with _ | m <;> simp [PowerSeries.coeff_one]
  | succ b ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub, mul_comm]
    rcases m with _ | m
    · simp [ih]
    · rw [PowerSeries.coeff_succ_X_mul, ih, ih, Nat.choose_succ_succ]
      push_cast; ring

/-- Sanity check that `kmat` is the Borodin–Diaconis–Fulman kernel:
`t * G b(t) = 1 - (1-t)^b`, so `∑ k(m) t^m = t⁻¹ (G b)⁻¹ = 1/(1-(1-t)^b)` with `k(m) = e b (m+1)`. -/
theorem X_mul_G (b : ℕ) : (PowerSeries.X : PowerSeries ℝ) * G b = 1 - (1 - PowerSeries.X) ^ b := by
  ext n
  rw [map_sub, coeff_one_sub_X_pow]
  rcases n with _ | n
  · simp [PowerSeries.coeff_one]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, if_neg (by omega)]
    simp only [G, g, PowerSeries.coeff_mk, pow_succ]
    ring

/-- **Main theorem.** For every base `b ≥ 1` (in particular `b ≥ 2`) and every size `n`, the
characteristic polynomial of the `n × n` carries kernel splits over `ℝ`, with every root in
`[0, 1)`. -/
theorem carries_kernel_charpoly_splits (b n : ℕ) (hb : 1 ≤ b) :
    ∃ s : Multiset ℝ, (∀ x ∈ s, 0 ≤ x ∧ x < 1) ∧
      (kmat b n).charpoly = (s.map (fun x => X - C x)).prod := by
  obtain ⟨a, d, r, ha, hdec, hneg, hA, hinv⟩ := RR_all b hb (n + 2) (by omega)
  have hd : d ≤ n + 1 := by
    by_contra hc; push Not at hc
    rw [show n + 2 - d = 0 by omega, mul_zero] at hinv; omega
  set Rp : ℝ[X] := C a * X ^ (n + 1 - d) * ∏ i ∈ range d, (C (1 - r i) * X - 1) with hRp
  have hEq : C ((b : ℝ) ^ (n + 1)) * X * (kmat b n).charpoly = Rp := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℝ)).infinite_compl
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    simp only [Set.mem_setOf_eq, eval_mul, eval_C, eval_X]
    rw [charpoly_eval b n hb x hx, hA, hRp]
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_prod, eval_sub, eval_one]
    have hx1 : x ^ (n + 1) = x ^ (n + 1 - d) * x ^ d := by rw [← pow_add]; congr 1; omega
    rw [hx1]
    have : x ^ d * ∏ i ∈ range d, (1 - x⁻¹ - r i) = ∏ i ∈ range d, ((1 - r i) * x - 1) := by
      rw [← Finset.card_range d, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      field_simp
      ring
    rw [← this]; ring
  have hd' : d ≤ n := by
    by_contra hc
    have hdn : d = n + 1 := by omega
    have h0 := congrArg (eval 0) hEq
    rw [hRp, hdn, Nat.sub_self] at h0
    simp only [eval_mul, eval_C, eval_X, mul_zero, zero_mul, pow_zero, eval_one, mul_one,
      eval_prod, eval_sub] at h0
    have : ∏ _i ∈ range (n + 1), ((0 : ℝ) - 1) = (-1 : ℝ) ^ (n + 1) := by
      simp
    rw [this] at h0
    have : a * (-1 : ℝ) ^ (n + 1) ≠ 0 := mul_ne_zero ha.ne' (pow_ne_zero _ (by norm_num))
    exact this h0.symm
  -- cancel X
  set sfun : ℕ → ℝ := fun i => (1 - r i)⁻¹ with hsfun
  have hpos : ∀ i, i < d → 0 < 1 - r i := fun i hi => by linarith [hneg i hi]
  have hfac : ∀ i ∈ range d, C (1 - r i) * X - 1 = C (1 - r i) * (X - C (sfun i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [mul_sub, ← map_mul, hsfun]
    simp only
    rw [mul_inv_cancel₀ (hpos i hi).ne', map_one]
  set M : ℝ[X] := X ^ (n - d) * ∏ i ∈ range d, (X - C (sfun i)) with hM
  set κ : ℝ := a * ∏ i ∈ range d, (1 - r i) with hκ
  have hRp2 : Rp = X * (C κ * M) := by
    rw [hRp, Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, hM, hκ,
      show n + 1 - d = (n - d) + 1 by omega, pow_succ, map_mul, map_prod]
    ring
  have hb0 : ((b : ℝ) ^ (n + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show b ≠ 0 by omega))
  have hEq2 : C ((b : ℝ) ^ (n + 1)) * (kmat b n).charpoly = C κ * M := by
    rw [hRp2, mul_comm (C _) X, mul_assoc] at hEq
    exact mul_left_cancel₀ X_ne_zero hEq
  have hMmon : M.Monic := (monic_X_pow _).mul (monic_prod_X_sub_C _ _)
  have hcp : (kmat b n).charpoly = C (κ / (b : ℝ) ^ (n + 1)) * M := by
    have := congrArg (fun p => C ((b : ℝ) ^ (n + 1))⁻¹ * p) hEq2
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb0, map_one, one_mul] at this
    rw [this, div_eq_inv_mul]
  have hκ1 : κ / (b : ℝ) ^ (n + 1) = 1 := by
    have h1 := (Matrix.charpoly_monic (kmat b n)).leadingCoeff
    rw [hcp, leadingCoeff_mul, leadingCoeff_C, hMmon.leadingCoeff, mul_one] at h1
    exact h1
  rw [hκ1, map_one, one_mul] at hcp
  refine ⟨Multiset.replicate (n - d) 0 + (range d).val.map sfun, ?_, ?_⟩
  · intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · rw [Multiset.eq_of_mem_replicate hx]; norm_num
    · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
      have hi' : i < d := Finset.mem_range.mp hi
      have h1 := hpos i hi'
      have h2 := hneg i hi'
      simp only [hsfun]
      constructor
      · positivity
      · rw [inv_lt_one₀ h1]; linarith
  · rw [hcp, hM, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, map_zero, sub_zero, Multiset.map_map]
    congr 1

/-- All eigenvalues of the carries kernel (over `ℂ`) are real and lie in `[0, 1)`. -/
theorem carries_kernel_eigenvalues_real (b n : ℕ) (hb : 2 ≤ b) (_hn : 1 ≤ n) (μ : ℂ)
    (hμ : ((kmat b n).map (algebraMap ℝ ℂ)).charpoly.eval μ = 0) :
    μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re < 1 := by
  obtain ⟨s, hs, hcp⟩ := carries_kernel_charpoly_splits b n (by omega)
  rw [Matrix.charpoly_map, hcp, Polynomial.map_multiset_prod, Multiset.map_map,
    eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at hμ
  obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp hμ
  simp only [Function.comp, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hx0
  have : μ = (x : ℂ) := by rw [sub_eq_zero] at hx0; rw [hx0]; rfl
  subst this
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  exact hs x hx

end CarryK
