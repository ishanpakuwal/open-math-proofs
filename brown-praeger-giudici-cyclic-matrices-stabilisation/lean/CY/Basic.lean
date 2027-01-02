import Mathlib

/-!
# Brown–Praeger–Giudici stabilisation: the formal-series part

`S = ℚ⟦x⟧` and `R = S⟦y⟧`.  A series `F : R` is written `Σ_K (coeff K F) y^K` with
`coeff K F : S`.

* `T F` : every monomial `y^K x^i` of `F` has `i ≥ 2K + 1`.
* `W F` : every monomial `y^K x^i` of `F` has `i ≥ 2K`.
-/

open PowerSeries Finset

namespace CY

abbrev S := PowerSeries ℚ
abbrev R := PowerSeries S

/-- the variable `x = 1/q` -/
noncomputable abbrev x : S := PowerSeries.X
/-- the variable `y` marking the subspace dimension -/
noncomputable abbrev y : R := PowerSeries.X

def T (F : R) : Prop := ∀ K, x ^ (2 * K + 1) ∣ coeff K F
def W (F : R) : Prop := ∀ K, x ^ (2 * K) ∣ coeff K F

lemma W_of_T {F : R} (h : T F) : W F := fun K =>
  (pow_dvd_pow x (Nat.le_succ _)).trans (h K)

lemma W_C (s : S) : W (C s) := by
  intro K
  rw [coeff_C]
  split_ifs with h
  · subst h; simp
  · exact dvd_zero _

lemma W_one : W 1 := by simpa using W_C 1

lemma W_mul {F G : R} (hF : W F) (hG : W G) : W (F * G) := by
  intro K
  rw [coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  have := mem_antidiagonal.mp hp
  have e : 2 * K = 2 * p.1 + 2 * p.2 := by omega
  rw [e, pow_add]
  exact mul_dvd_mul (hF _) (hG _)

lemma T_mul_W {F G : R} (hF : T F) (hG : W G) : T (F * G) := by
  intro K
  rw [coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  have := mem_antidiagonal.mp hp
  have e : 2 * K + 1 = (2 * p.1 + 1) + 2 * p.2 := by omega
  rw [e, pow_add]
  exact mul_dvd_mul (hF _) (hG _)

lemma W_mul_T {F G : R} (hF : W F) (hG : T G) : T (F * G) := by
  rw [mul_comm]; exact T_mul_W hG hF

lemma T_mul {F G : R} (hF : T F) (hG : T G) : T (F * G) := T_mul_W hF (W_of_T hG)

lemma T_add {F G : R} (hF : T F) (hG : T G) : T (F + G) := fun K => by
  rw [map_add]; exact dvd_add (hF K) (hG K)

lemma T_neg {F : R} (hF : T F) : T (-F) := fun K => by
  rw [map_neg]; exact (dvd_neg).2 (hF K)

lemma T_zero : T 0 := fun K => by simp

lemma T_sum {ι : Type*} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, T (f i)) :
    T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using T_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact T_add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma T_pow_succ {V : R} (hV : T V) (n : ℕ) : T (V ^ (n + 1)) := by
  induction n with
  | zero => simpa using hV
  | succ n ih => rw [pow_succ]; exact T_mul ih hV

/-- `F - 1 ∈ T` -/
def OneT (F : R) : Prop := T (F - 1)

lemma OneT_one : OneT 1 := by simpa [OneT] using T_zero

lemma OneT_mul {F G : R} (hF : OneT F) (hG : OneT G) : OneT (F * G) := by
  have e : F * G - 1 = (F - 1) + (G - 1) + (F - 1) * (G - 1) := by ring
  unfold OneT; rw [e]
  exact T_add (T_add hF hG) (T_mul hF hG)

lemma OneT_prod {ι : Type*} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, OneT (f i)) :
    OneT (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OneT_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact OneT_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

/-! ## The monomial `y^m · C s` -/

lemma coeff_y_pow_mul (m K : ℕ) (F : R) :
    coeff K (y ^ m * F) = if m ≤ K then coeff (K - m) F else 0 :=
  coeff_X_pow_mul' F m K

lemma coeff_y_pow_C (m K : ℕ) (s : S) :
    coeff K (y ^ m * C s) = if K = m then s else 0 := by
  rw [coeff_y_pow_mul, coeff_C]
  by_cases h : K = m
  · subst h; simp
  · by_cases h2 : m ≤ K
    · simp [h2, h, show K - m ≠ 0 by omega]
    · simp [h2, h]

lemma T_monomial {m e : ℕ} (he : 2 * m + 1 ≤ e) (s : S) : T (y ^ m * C (x ^ e * s)) := by
  intro K
  rw [coeff_y_pow_C]
  split_ifs with h
  · subst h; exact Dvd.dvd.mul_right (pow_dvd_pow _ he) _
  · exact dvd_zero _

end CY
