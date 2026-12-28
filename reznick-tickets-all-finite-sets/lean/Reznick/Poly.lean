import Mathlib

/-! Part A: the one-variable polynomial `R a`, the degree-`a` truncation of `(1 + a X)^(1/a)`. -/

open Polynomial

namespace Reznick

lemma binomialSeries_pow (r : ℂ) (n : ℕ) :
    (PowerSeries.binomialSeries ℂ r) ^ n = PowerSeries.binomialSeries ℂ ((n : ℂ) * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]
    congr 1; push_cast; ring

/-- The power series `(1 + a X)^(1/a)`. -/
noncomputable def ser (a : ℕ) : PowerSeries ℂ :=
  PowerSeries.rescale (a : ℂ) (PowerSeries.binomialSeries ℂ ((a : ℂ)⁻¹))

lemma ser_pow (a : ℕ) (ha : 0 < a) :
    (ser a) ^ a = 1 + PowerSeries.C (a : ℂ) * PowerSeries.X := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [ser, ← map_pow, binomialSeries_pow, mul_inv_cancel₀ ha']
  have h1 : PowerSeries.binomialSeries ℂ (1 : ℂ) = 1 + PowerSeries.X := by
    simpa using PowerSeries.binomialSeries_nat (A := ℂ) (R := ℂ) 1
  rw [h1, map_add, map_one, PowerSeries.rescale_X]

lemma coeff_ser_zero (a : ℕ) : PowerSeries.coeff 0 (ser a) = 1 := by
  simp [ser, PowerSeries.coeff_rescale]

lemma coeff_ser_one (a : ℕ) (ha : 0 < a) : PowerSeries.coeff 1 (ser a) = 1 := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp [ser, PowerSeries.coeff_rescale, ha']

/-- `R a`: the truncation of `ser a` to degree `a`. -/
noncomputable def R (a : ℕ) : ℂ[X] := PowerSeries.trunc (a + 1) (ser a)

lemma natDegree_R (a : ℕ) : (R a).natDegree ≤ a :=
  Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _)

lemma R_coeff_zero (a : ℕ) : (R a).coeff 0 = 1 := by
  simp [R, PowerSeries.coeff_trunc, coeff_ser_zero]

lemma R_coeff_one (a : ℕ) (ha : 0 < a) : (R a).coeff 1 = 1 := by
  rw [R, PowerSeries.coeff_trunc]
  simp [coeff_ser_one a ha, ha.ne']

/-- The key property: `(R a)^a = 1 + a X + O(X^(a+1))`. -/
lemma R_pow_coeff (a : ℕ) (ha : 0 < a) (k : ℕ) (hk : k ≤ a) :
    ((R a) ^ a).coeff k = if k = 0 then 1 else if k = 1 then (a : ℂ) else 0 := by
  have h := congrArg (fun p : ℂ[X] => p.coeff k) (PowerSeries.trunc_trunc_pow (ser a) (a + 1) a)
  have hk' : k < a + 1 := by omega
  simp only [PowerSeries.coeff_trunc, hk', ite_true, ← Polynomial.coe_pow,
    Polynomial.coeff_coe, ser_pow a ha] at h
  rw [R, h]
  rcases k with _ | _ | k
  · simp
  · simp
  · simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    simp

lemma natDegree_R_pow (a m : ℕ) : ((R a) ^ m).natDegree ≤ m * a :=
  (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (natDegree_R a))

/-- If `p 0 = 1` then the linear coefficient of `p ^ m` is `m * p 1`. -/
lemma coeff_one_pow_of_coeff_zero (p : ℂ[X]) (h0 : p.coeff 0 = 1) (m : ℕ) :
    (p ^ m).coeff 1 = m * p.coeff 1 := by
  have he : eval 0 p = 1 := by rw [← coeff_zero_eq_eval_zero, h0]
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [ih, h0, coeff_zero_eq_eval_zero, eval_pow, he]
    ring

lemma R_pow_coeff_one (a m : ℕ) (ha : 0 < a) : ((R a) ^ m).coeff 1 = m := by
  rw [coeff_one_pow_of_coeff_zero _ (R_coeff_zero a), R_coeff_one a ha, mul_one]

end Reznick
