import Mathlib

/-!
# Conde–Moslehian–Seddik, Conjecture 2.8 (arXiv 1109.1778, Linear Algebra Appl. 2012)

Conjecture 2.8. Let `0 ≤ k ≤ 2`. For every `n` and all nonzero reals `λ₁, …, λₙ` with
`|λᵢ/λⱼ + λⱼ/λᵢ + k| ≥ k + 2` for all `i, j`, the matrix
`(λᵢ λⱼ / (λᵢ² + λⱼ² + k λᵢ λⱼ))ᵢⱼ` is positive (semidefinite).

We show the conjecture is FALSE for every `k` with `0 < k ≤ 2`, already for `n = 3`.
-/

open Matrix

namespace CMS

/-- The hypothesis of Conjecture 2.8 on the numbers `λ`. -/
def Cond (k : ℝ) {n : ℕ} (l : Fin n → ℝ) : Prop :=
  (∀ i, l i ≠ 0) ∧ ∀ i j, k + 2 ≤ |l i / l j + l j / l i + k|

/-- The matrix of Conjecture 2.8. -/
noncomputable def mat (k : ℝ) {n : ℕ} (l : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => l i * l j / (l i ^ 2 + l j ^ 2 + k * l i * l j)

/-- Conjecture 2.8 for a fixed `k`. -/
def Conj28 (k : ℝ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → ℝ), Cond k l → (mat k l).PosSemidef

section
variable (k : ℝ)

/-- `t = k + 1 + √(k² + 2k)`, the larger root of `t² - (2k+2) t + 1 = 0`. -/
noncomputable def tt : ℝ := k + 1 + Real.sqrt (k ^ 2 + 2 * k)

variable {k}

lemma tt_pos (hk : 0 < k) : 0 < tt k := by
  unfold tt; positivity

lemma tt_gt_one (hk : 0 < k) : 1 < tt k := by
  unfold tt
  have : 0 ≤ Real.sqrt (k ^ 2 + 2 * k) := Real.sqrt_nonneg _
  linarith

lemma tt_quad (hk : 0 < k) : tt k ^ 2 + 1 = (2 * k + 2) * tt k := by
  unfold tt
  have h : Real.sqrt (k ^ 2 + 2 * k) ^ 2 = k ^ 2 + 2 * k :=
    Real.sq_sqrt (by positivity)
  nlinarith [h]

lemma tt_add_inv (hk : 0 < k) : tt k + 1 / tt k = 2 * k + 2 := by
  have h0 := (tt_pos hk).ne'
  have hq := tt_quad hk
  field_simp
  nlinarith [hq]

end

/-- The counterexample `λ = (1, -t, -1/t)`. -/
noncomputable def lam (k : ℝ) : Fin 3 → ℝ := ![1, -tt k, -(1 / tt k)]

lemma cond_lam (hk : 0 < k) : Cond k (lam k) := by
  have t0 := tt_pos hk
  have t0' := t0.ne'
  have hs := tt_add_inv hk
  have hq := tt_quad hk
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [lam, t0']
  · -- the three kinds of pairs
    have e1 : |(1:ℝ) / 1 + 1 / 1 + k| = k + 2 := by
      rw [abs_of_nonneg (by linarith)]; ring
    have e2 : |(1:ℝ) / (-tt k) + (-tt k) / 1 + k| = k + 2 := by
      have : (1:ℝ) / (-tt k) + (-tt k) / 1 + k = -(k + 2) := by
        have : (1:ℝ) / (-tt k) = -(1 / tt k) := by rw [div_neg]
        rw [this]; linarith
      rw [this, abs_neg, abs_of_nonneg (by linarith)]
    have e3 : |(1:ℝ) / (-(1 / tt k)) + (-(1 / tt k)) / 1 + k| = k + 2 := by
      have : (1:ℝ) / (-(1 / tt k)) + (-(1 / tt k)) / 1 + k = -(k + 2) := by
        have : (1:ℝ) / (-(1 / tt k)) = -tt k := by field_simp
        rw [this]; linarith
      rw [this, abs_neg, abs_of_nonneg (by linarith)]
    have e4 : k + 2 ≤ |(-tt k) / (-(1 / tt k)) + (-(1 / tt k)) / (-tt k) + k| := by
      have h1 : (-tt k) / (-(1 / tt k)) = tt k ^ 2 := by field_simp
      have h2 : (-(1 / tt k)) / (-tt k) = 1 / tt k ^ 2 := by field_simp
      rw [h1, h2]
      have hpos : 0 < tt k ^ 2 + 1 / tt k ^ 2 + k := by positivity
      rw [abs_of_pos hpos]
      -- t² + 1/t² ≥ 2
      have : 2 ≤ tt k ^ 2 + 1 / tt k ^ 2 := by
        have h3 : 0 < tt k ^ 2 := by positivity
        have : tt k ^ 2 + 1 / tt k ^ 2 - 2 = (tt k ^ 2 - 1) ^ 2 / tt k ^ 2 := by
          field_simp; ring
        have : 0 ≤ (tt k ^ 2 - 1) ^ 2 / tt k ^ 2 := by positivity
        linarith
      linarith
    have e5 : |(-tt k) / (-tt k) + (-tt k) / (-tt k) + k| = k + 2 := by
      rw [div_self (neg_ne_zero.mpr t0'), abs_of_nonneg (by linarith)]; ring
    have e6 : |(-(1 / tt k)) / (-(1 / tt k)) + (-(1 / tt k)) / (-(1 / tt k)) + k| = k + 2 := by
      have : (-(1 / tt k)) ≠ 0 := by simp [t0']
      rw [div_self this, abs_of_nonneg (by linarith)]; ring
    have l0 : lam k 0 = 1 := rfl
    have l1 : lam k 1 = -tt k := rfl
    have l2 : lam k 2 = -(1 / tt k) := rfl
    have sym : ∀ a b : ℝ, |a / b + b / a + k| = |b / a + a / b + k| := by
      intro a b; rw [add_comm (a / b)]
    intro i j
    fin_cases i <;> fin_cases j
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, l0, l1, l2]
    · exact e1.ge
    · exact e2.ge
    · exact e3.ge
    · rw [sym]; exact e2.ge
    · exact e5.ge
    · exact e4
    · rw [sym]; exact e3.ge
    · rw [sym]; exact e4
    · exact e6.ge

/-- The quadratic form at `v = (2,1,1)` is `2 (c - a) < 0`. -/
theorem quad_neg (hk : 0 < k) :
    star (![2, 1, 1] : Fin 3 → ℝ) ⬝ᵥ (mat k (lam k) *ᵥ ![2, 1, 1]) < 0 := by
  have t0 := tt_pos hk
  have t0' := t0.ne'
  have hq := tt_quad hk
  set t := tt k with ht
  -- entries
  have a11 : (1:ℝ) * 1 / (1 ^ 2 + 1 ^ 2 + k * 1 * 1) = 1 / (k + 2) := by ring_nf
  have hk2 : (k + 2) ≠ 0 := by linarith
  have a12 : (1:ℝ) * (-t) / (1 ^ 2 + (-t) ^ 2 + k * 1 * (-t)) = -(1 / (k + 2)) := by
    have : (1:ℝ) ^ 2 + (-t) ^ 2 + k * 1 * (-t) = (k + 2) * t := by nlinarith [hq]
    rw [this]; field_simp
  have a13 : (1:ℝ) * (-(1 / t)) / (1 ^ 2 + (-(1 / t)) ^ 2 + k * 1 * (-(1 / t))) = -(1 / (k + 2)) := by
    have : (1:ℝ) ^ 2 + (-(1 / t)) ^ 2 + k * 1 * (-(1 / t)) = (k + 2) / t := by
      field_simp; nlinarith [hq]
    rw [this]; field_simp
  have a22 : (-t) * (-t) / ((-t) ^ 2 + (-t) ^ 2 + k * (-t) * (-t)) = 1 / (k + 2) := by
    have : (-t) ^ 2 + (-t) ^ 2 + k * (-t) * (-t) = (k + 2) * (t * t) := by ring
    rw [this]; field_simp
  have a33 : (-(1 / t)) * (-(1 / t)) / ((-(1 / t)) ^ 2 + (-(1 / t)) ^ 2 + k * (-(1 / t)) * (-(1 / t)))
      = 1 / (k + 2) := by
    field_simp; ring
  set c := (-t) * (-(1 / t)) / ((-t) ^ 2 + (-(1 / t)) ^ 2 + k * (-t) * (-(1 / t))) with hc
  have c' : (-(1 / t)) * (-t) / ((-(1 / t)) ^ 2 + (-t) ^ 2 + k * (-(1 / t)) * (-t)) = c := by
    rw [hc]; ring_nf
  have a21 : (-t) * 1 / ((-t) ^ 2 + 1 ^ 2 + k * (-t) * 1) = -(1 / (k + 2)) := by
    rw [← a12]; ring_nf
  have a31 : (-(1 / t)) * 1 / ((-(1 / t)) ^ 2 + 1 ^ 2 + k * (-(1 / t)) * 1) = -(1 / (k + 2)) := by
    rw [← a13]; ring_nf
  -- c < 1/(k+2)
  have hcv : c = 1 / (t ^ 2 + 1 / t ^ 2 + k) := by
    rw [hc]; field_simp; try ring
  have hlt : c < 1 / (k + 2) := by
    rw [hcv]
    have h3 : 0 < t ^ 2 := by positivity
    have : 2 < t ^ 2 + 1 / t ^ 2 := by
      have h1 : 1 < t := tt_gt_one hk
      have : t ^ 2 + 1 / t ^ 2 - 2 = (t ^ 2 - 1) ^ 2 / t ^ 2 := by field_simp; ring
      have h4 : 0 < (t ^ 2 - 1) ^ 2 / t ^ 2 := by
        apply div_pos _ h3
        have : 1 < t ^ 2 := by nlinarith
        positivity
      linarith
    apply one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have key : star (![2, 1, 1] : Fin 3 → ℝ) ⬝ᵥ (mat k (lam k) *ᵥ ![2, 1, 1])
      = 2 * (c - 1 / (k + 2)) := by
    simp only [star_trivial, dotProduct, mulVec, mat, lam, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.cons_val, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [← ht] at *
    rw [a11, a12, a13, a21, a22, a31, a33, c']
    ring
  rw [key]; linarith

/-- **Conjecture 2.8 is false for every `0 < k ≤ 2`** (indeed for every `k > 0`). -/
theorem conj28_false {k : ℝ} (hk : 0 < k) : ¬ Conj28 k := by
  intro h
  have hp := h 3 (lam k) (cond_lam hk)
  have := hp.dotProduct_mulVec_nonneg ![2, 1, 1]
  linarith [quad_neg hk]

theorem conj28_false_range : ∀ k : ℝ, 0 < k → k ≤ 2 → ¬ Conj28 k :=
  fun _ hk _ => conj28_false hk

/-! ## The case `k = 0` holds -/

open MeasureTheory Set in
lemma entry_integral {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b / (a ^ 2 + b ^ 2 + 0 * a * b)
      = ∫ s in Ioi (0:ℝ), (a * Real.exp (-(a ^ 2) * s)) * (b * Real.exp (-(b ^ 2) * s)) := by
  have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
  have h1 : ∀ s : ℝ, (a * Real.exp (-(a ^ 2) * s)) * (b * Real.exp (-(b ^ 2) * s))
      = (a * b) * Real.exp (-(a ^ 2 + b ^ 2) * s) := by
    intro s; rw [show -(a ^ 2 + b ^ 2) * s = -(a ^ 2) * s + -(b ^ 2) * s by ring, Real.exp_add]; ring
  simp_rw [h1]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero, zero_mul, add_zero]
  field_simp

open MeasureTheory Set in
theorem conj28_zero : Conj28 0 := by
  intro n l hl
  have hne := hl.1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, mat]
    ring
  · intro x
    set f : Fin n → ℝ → ℝ := fun i s => l i * Real.exp (-(l i ^ 2) * s) with hf
    have hint : ∀ i j, IntegrableOn (fun s => f i s * f j s) (Ioi (0:ℝ)) := by
      intro i j
      have hpos : 0 < l i ^ 2 + l j ^ 2 := by
        have := hne i; positivity
      have : (fun s => f i s * f j s)
          = fun s => (l i * l j) * Real.exp (-(l i ^ 2 + l j ^ 2) * s) := by
        funext s; simp only [hf]
        rw [show -(l i ^ 2 + l j ^ 2) * s = -(l i ^ 2) * s + -(l j ^ 2) * s by ring, Real.exp_add]
        ring
      rw [this]
      exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
    have key : star x ⬝ᵥ (mat 0 l *ᵥ x)
        = ∫ s in Ioi (0:ℝ), (∑ i, x i * f i s) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, mat]
      have e : ∀ i j, l i * l j / (l i ^ 2 + l j ^ 2 + 0 * l i * l j)
          = ∫ s in Ioi (0:ℝ), f i s * f j s := fun i j => entry_integral (hne i) (hne j)
      simp_rw [e]
      have : ∀ s, (∑ i, x i * f i s) ^ 2 = ∑ i, ∑ j, x i * ((f i s * f j s) * x j) := by
        intro s; rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← integral_mul_const, ← integral_const_mul]
        · intro j _
          exact ((hint i j).mul_const _).const_mul _
      · intro i _
        exact integrable_finsetSum _ fun j _ => ((hint i j).mul_const _).const_mul _
    rw [key]
    exact setIntegral_nonneg measurableSet_Ioi fun s _ => sq_nonneg _

/-- Conjecture 2.8 holds for `k = 0` and fails for every `0 < k ≤ 2`. -/
theorem conj28_iff (k : ℝ) (hk0 : 0 ≤ k) (_hk2 : k ≤ 2) : Conj28 k ↔ k = 0 := by
  constructor
  · intro h
    by_contra hne
    exact conj28_false (lt_of_le_of_ne hk0 (Ne.symm hne)) h
  · rintro rfl; exact conj28_zero

end CMS

#print axioms CMS.conj28_iff
