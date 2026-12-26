import Mathlib

/-!
# Smallest eigenvalues of isogeometric stiffness matrices

AI-assisted proof (Claude)

Conjecture 1 of C. Garoni, C. Manni, F. Pelosi, S. Serra-Capizzano, H. Speleers, *On the spectrum of
stiffness matrices arising from isogeometric analysis*, Numer. Math. 127 (2014): for every degree
`p ≥ 1` and every fixed `j ≥ 1`, `n² λ_j(K_n^[p]) → j² π²`.

* `IGA.B`: B-splines by the Cox–de Boor recursion; `IGA.kn`: the open uniform knot vector.
* `IGA.stiff`: the matrix `K_n^[p]`, with entries `(1/n) ∫₀¹ N'_{i+1} N'_{j+1}`.
* `IGA.low`: the `j`-th smallest eigenvalue, counted from `0`.
* `IGA.conjecture1`: the theorem.

Lower bound: a spline is compared with its values at the grid points, and those with the path
Laplacian. Upper bound: trial coefficients are sines sampled at the Greville points.
-/

section
open Finset Polynomial
noncomputable section
namespace IGA

/-- B-splines by the Cox–de Boor recursion, with the convention `x / 0 = 0`. -/
def B (t : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, x => if t i ≤ x ∧ x < t (i + 1) then 1 else 0
  | q + 1, i, x => (x - t i) / (t (i + q + 1) - t i) * B t q i x
      + (t (i + q + 2) - x) / (t (i + q + 2) - t (i + 1)) * B t q (i + 1) x

/-- The polynomial that agrees with the B-spline on `[t k, t (k+1))`. -/
def P (t : ℕ → ℝ) (k : ℕ) : ℕ → ℕ → ℝ[X]
  | 0, i => if i = k then 1 else 0
  | q + 1, i => C (t (i + q + 1) - t i)⁻¹ * (X - C (t i)) * P t k q i
      + C (t (i + q + 2) - t (i + 1))⁻¹ * (C (t (i + q + 2)) - X) * P t k q (i + 1)

variable {t : ℕ → ℝ} {k : ℕ}

lemma B_eq (ht : Monotone t) {x : ℝ} (h1 : t k ≤ x) (h2 : x < t (k + 1)) (q i : ℕ) :
    B t q i x = (P t k q i).eval x := by
  induction q generalizing i with
  | zero =>
    simp only [B, P]
    by_cases h : i = k
    · subst h; simp [h1, h2]
    · rw [if_neg h, if_neg]; · simp
      rintro ⟨h3, h4⟩
      rcases lt_or_gt_of_ne h with h5 | h5
      · exact absurd (h4.trans_le (ht (by omega : i + 1 ≤ k))) (not_lt.2 h1)
      · exact absurd (h2.trans_le (ht (by omega : k + 1 ≤ i))) (not_lt.2 h3)
  | succ q ih =>
    simp only [B, P, ih, eval_add, eval_mul, eval_C, eval_sub, eval_X]; ring

lemma P_supp (q i : ℕ) (h : ¬ (i ≤ k ∧ k ≤ i + q)) : P t k q i = 0 := by
  induction q generalizing i with
  | zero => simp only [P]; rw [if_neg]; omega
  | succ q ih => simp only [P]; rw [ih i (by omega), ih (i + 1) (by omega)]; simp

lemma P_deg (q i : ℕ) : (P t k q i).natDegree ≤ q := by
  induction q generalizing i with
  | zero => simp only [P]; split_ifs <;> simp
  | succ q ih =>
    simp only [P]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · refine (natDegree_mul_le).trans ?_
      have : (C (t (i + q + 1) - t i)⁻¹ * (X - C (t i))).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
      have := ih i; omega
    · refine (natDegree_mul_le).trans ?_
      have : (C (t (i + q + 2) - t (i + 1))⁻¹ * (C (t (i + q + 2)) - X)).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (by compute_degree)
      have := ih (i + 1); omega

lemma P_nonneg (ht : Monotone t) {x : ℝ} (h1 : t k ≤ x) (h2 : x ≤ t (k + 1)) (q i : ℕ) :
    0 ≤ (P t k q i).eval x := by
  induction q generalizing i with
  | zero => simp only [P]; split_ifs <;> simp
  | succ q ih =>
    simp only [P, eval_add, eval_mul, eval_C, eval_sub, eval_X]
    refine add_nonneg ?_ ?_
    · by_cases h : i ≤ k ∧ k ≤ i + q
      · exact mul_nonneg (mul_nonneg (inv_nonneg.2 (sub_nonneg.2 (ht (by omega)))) (sub_nonneg.2 ((ht h.1).trans h1))) (ih i)
      · rw [P_supp q i h]; simp
    · by_cases h : i + 1 ≤ k ∧ k ≤ i + 1 + q
      · exact mul_nonneg (mul_nonneg (inv_nonneg.2 (sub_nonneg.2 (ht (by omega)))) (sub_nonneg.2 (h2.trans (ht (by omega))))) (ih _)
      · rw [P_supp q _ h]; simp

/-- Summation by parts behind the partition of unity and the derivative formula. -/
lemma sum_shift (q : ℕ) (hk : q + 1 ≤ k) (f : ℕ → ℝ[X]) :
    ∑ i ∈ range (k + 1), f i * P t k q (i + 1) = ∑ i ∈ range (k + 1), f (i - 1) * P t k q i := by
  rw [Finset.sum_range_succ, P_supp q (k + 1) (by omega), mul_zero, add_zero, Finset.sum_range_succ',
    P_supp q 0 (by omega), mul_zero, add_zero]
  simp

lemma P_sum (ht : Monotone t) (hk0 : t k < t (k + 1)) (q : ℕ) (hk : q ≤ k) : ∑ i ∈ range (k + 1), P t k q i = 1 := by
  induction q with
  | zero => simp [P]
  | succ q ih =>
    simp only [P]
    rw [Finset.sum_add_distrib, sum_shift q hk (fun i => C (t (i + q + 2) - t (i + 1))⁻¹ * (C (t (i + q + 2)) - X)),
      ← Finset.sum_add_distrib, ← ih (by omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases h : i ≤ k ∧ k ≤ i + q
    · have h0 : 1 ≤ i := by omega
      obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      have h3 : t (i + 1 + q + 1) - t (i + 1) ≠ 0 := by
        have := ht h.1; have := ht (by omega : k + 1 ≤ i + 1 + q + 1); intro; linarith
      simp only [Nat.add_sub_cancel]
      rw [show i + q + 2 = i + 1 + q + 1 by ring, ← add_mul, ← mul_add, show (X - C (t (i + 1)) + (C (t (i + 1 + q + 1)) - X)) = C (t (i + 1 + q + 1) - t (i + 1)) by rw [C_sub]; ring,
        ← C_mul, inv_mul_cancel₀ h3, C_1, one_mul]
    · rw [P_supp q i h]; simp

lemma P_deriv (ht : Monotone t) (q i : ℕ) : derivative (P t k (q + 1) i) =
    C ((q : ℝ) + 1) * (C (t (i + q + 1) - t i)⁻¹ * P t k q i - C (t (i + q + 2) - t (i + 1))⁻¹ * P t k q (i + 1)) := by
  induction q generalizing i with
  | zero =>
    simp only [P]
    split_ifs <;> simp [sub_eq_add_neg]
  | succ q ih =>
    rw [P]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X, ih]
    have e1 : i + 1 + q + 1 = i + q + 2 := by ring
    have e2 : i + 1 + q + 2 = i + q + 3 := by ring
    have e3 : i + (q + 1) + 1 = i + q + 2 := by ring
    have e4 : i + (q + 1) + 2 = i + q + 3 := by ring
    have E1 : P t k (q + 1) i = C (t (i + q + 1) - t i)⁻¹ * (X - C (t i)) * P t k q i
      + C (t (i + q + 2) - t (i + 1))⁻¹ * (C (t (i + q + 2)) - X) * P t k q (i + 1) := by rw [P]
    have E2 : P t k (q + 1) (i + 1) = C (t (i + q + 2) - t (i + 1))⁻¹ * (X - C (t (i + 1))) * P t k q (i + 1)
      + C (t (i + q + 3) - t (i + 1 + 1))⁻¹ * (C (t (i + q + 3)) - X) * P t k q (i + 1 + 1) := by rw [P, e1, e2]
    rw [e1, e2, e3, e4]
    push_cast
    have key : C (t (i + q + 2) - t (i + 1))⁻¹ * (C (t (i + q + 2) - t i)⁻¹ * C (t (i + q + 2) - t i)
        - C (t (i + q + 3) - t (i + 1))⁻¹ * C (t (i + q + 3) - t (i + 1))) = (0 : ℝ[X]) := by
      by_cases h : t (i + q + 2) - t (i + 1) = 0
      · rw [h]; simp
      · have a1 := ht (by omega : i ≤ i + 1); have a2 := ht (by omega : i + 1 ≤ i + q + 2); have a3 := ht (by omega : i + q + 2 ≤ i + q + 3)
        have h' : 0 < t (i + q + 2) - t (i + 1) := lt_of_le_of_ne (by linarith) (Ne.symm h)
        rw [← C_mul, ← C_mul, inv_mul_cancel₀ (by linarith), inv_mul_cancel₀ (by linarith)]; simp
    simp only [C_sub] at key
    rw [E1, E2]
    simp only [C_add, C_1]
    linear_combination ((C (q : ℝ) + 1) * P t k q (i + 1)) * (-key)

lemma P_cont (ht : Monotone t) (h1 : t k < t (k + 1)) (h2 : t (k + 1) < t (k + 2)) (q i : ℕ) :
    (P t k (q + 1) i).eval (t (k + 1)) = (P t (k + 1) (q + 1) i).eval (t (k + 1)) := by
  induction q generalizing i with
  | zero =>
    simp only [P, eval_add, eval_mul, eval_C, eval_sub, eval_X]
    rcases lt_trichotomy i k with h | rfl | h
    · rw [if_neg (by omega), if_neg (by omega : ¬ i = k + 1), if_neg (by omega : ¬ i + 1 = k + 1)]
      by_cases h' : i + 1 = k
      · subst h'; simp
      · simp [h']
    · have : t (i + 1) - t i ≠ 0 := by linarith
      have : t (i + 2) - t (i + 1) ≠ 0 := by linarith
      simp [this, *]
    · rw [if_neg (by omega), if_neg (by omega : ¬ i + 1 = k), if_neg (by omega : ¬ i + 1 = k + 1)]
      by_cases h' : i = k + 1
      · subst h'; simp
      · simp [h']
  | succ q ih =>
    rw [P.eq_def t k (q+1+1), P.eq_def t (k+1) (q+1+1)]
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, ih]

/-- the spline piece on element `k` -/
def S (t : ℕ → ℝ) (k q : ℕ) (d : ℕ → ℝ) : ℝ[X] := ∑ i ∈ range (k + 1), C (d i) * P t k q i

lemma S_deg (q : ℕ) (d : ℕ → ℝ) : (S t k q d).natDegree ≤ q :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (P_deg q i)

lemma S_near (ht : Monotone t) (hk0 : t k < t (k + 1)) {q : ℕ} (hk : q ≤ k) (d : ℕ → ℝ) (y r : ℝ)
    (h : ∀ i, i ≤ k → k ≤ i + q → |d i - y| ≤ r) {x : ℝ} (h1 : t k ≤ x) (h2 : x ≤ t (k + 1)) :
    |(S t k q d).eval x - y| ≤ r := by
  have hs : ∑ i ∈ range (k + 1), (P t k q i).eval x = 1 := by
    rw [← eval_finsetSum, P_sum ht hk0 q hk, eval_one]
  have : (S t k q d).eval x - y = ∑ i ∈ range (k + 1), (d i - y) * (P t k q i).eval x := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, S, eval_finsetSum, eval_mul, eval_C]; ring
  rw [this]
  calc _ ≤ ∑ i ∈ range (k + 1), r * (P t k q i).eval x := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [abs_mul, abs_of_nonneg (P_nonneg ht h1 h2 q i)]
        by_cases h' : i ≤ k ∧ k ≤ i + q
        · exact mul_le_mul_of_nonneg_right (h i h'.1 h'.2) (P_nonneg ht h1 h2 q i)
        · rw [P_supp q i h']; simp
    _ = r := by rw [← Finset.mul_sum, hs, mul_one]

/-- coefficients of the derivative -/
def dd (t : ℕ → ℝ) (q : ℕ) (d : ℕ → ℝ) (i : ℕ) : ℝ := (q + 1) * (d i - d (i - 1)) * (t (i + q + 1) - t i)⁻¹

lemma S_deriv (ht : Monotone t) {q : ℕ} (hk : q + 1 ≤ k) (d : ℕ → ℝ) :
    derivative (S t k (q + 1) d) = S t k q (dd t q d) := by
  unfold S
  rw [derivative_sum]
  simp only [derivative_C_mul, P_deriv ht]
  have h1 := sum_shift (t := t) q hk (fun i => C (d i) * C ((q : ℝ) + 1) * C (t (i + q + 2) - t (i + 1))⁻¹)
  have : ∀ i, C (d i) * (C ((q : ℝ) + 1) * (C (t (i + q + 1) - t i)⁻¹ * P t k q i - C (t (i + q + 2) - t (i + 1))⁻¹ * P t k q (i + 1)))
     = C (d i) * C ((q : ℝ) + 1) * C (t (i + q + 1) - t i)⁻¹ * P t k q i - C (d i) * C ((q : ℝ) + 1) * C (t (i + q + 2) - t (i + 1))⁻¹ * P t k q (i + 1) := by intro i; ring
  simp only [this]
  rw [Finset.sum_sub_distrib, h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases i with _ | i
  · rw [P_supp q 0 (by omega)]; simp
  · simp only [Nat.add_sub_cancel, dd]
    rw [show i + q + 2 = i + 1 + q + 1 by ring]
    simp only [C_mul, C_sub]; ring

end IGA
end
end

section
open Finset Polynomial MeasureTheory intervalIntegral
noncomputable section
namespace IGA

/-- mean square on `[a,b]` -/
def ms (a b : ℝ) (s : ℝ[X]) : ℝ := (b - a)⁻¹ * ∫ x in a..b, (s.eval x) ^ 2

lemma ms_nonneg {a b : ℝ} (h : a < b) (s : ℝ[X]) : 0 ≤ ms a b s :=
  mul_nonneg (inv_nonneg.2 (by linarith)) (integral_nonneg h.le fun x _ => sq_nonneg _)

lemma ms_affine {a b : ℝ} (h : a < b) (s : ℝ[X]) : ms a b s = ms 0 1 (s.comp (C a + C (b - a) * X)) := by
  have h0 : b - a ≠ 0 := by linarith
  have := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (fun x => (s.eval x) ^ 2) h0 a
  simp only [ms, eval_comp, eval_add, eval_mul, eval_C, eval_X, sub_zero, inv_one, one_mul]
  rw [show (∫ x in (0 : ℝ)..1, (s.eval (a + (b - a) * x)) ^ 2) = ∫ x in (0 : ℝ)..1, (s.eval ((b - a) * x + a)) ^ 2 by
    congr 1; ext x; rw [add_comm], this]
  simp

/-- all norms on polynomials of degree at most `q` are equivalent -/
lemma poly_bound (q : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ[X], s.natDegree ≤ q → ∀ x ∈ Set.Icc (0 : ℝ) 1,
    (s.eval x) ^ 2 ≤ K * ms 0 1 s ∧ (s.derivative.eval x) ^ 2 ≤ K * ms 0 1 s := by
  let p : EuclideanSpace ℝ (Fin (q + 1)) → ℝ[X] := fun c => ∑ i : Fin (q + 1), C (c i) * X ^ (i : ℕ)
  have pe : ∀ c x, (p c).eval x = ∑ i : Fin (q + 1), c i * x ^ (i : ℕ) := by
    intro c x; simp [p, eval_finsetSum]
  have pc : ∀ c (i : Fin (q + 1)), (p c).coeff i = c i := by
    intro c i
    simp only [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]
    · simp
  have psm : ∀ (r : ℝ) c, p (r • c) = C r * p c := by
    intro r c; simp only [p, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  have msm : ∀ (r : ℝ) s, ms 0 1 (C r * s) = r ^ 2 * ms 0 1 s := by
    intro r s
    simp only [ms, eval_mul, eval_C, mul_pow, intervalIntegral.integral_const_mul]; ring
  have cont : Continuous fun c => ms 0 1 (p c) := by
    unfold ms
    refine continuous_const.mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    simp only [Function.uncurry_def, pe]
    fun_prop
  have pos : ∀ c, c ≠ 0 → 0 < ms 0 1 (p c) := by
    intro c hc
    refine lt_of_le_of_ne (ms_nonneg one_pos _) fun h0 => hc ?_
    have h1 : ∫ x in (0 : ℝ)..1, ((p c).eval x) ^ 2 = 0 := by
      have := h0; simp only [ms] at this; simpa using this.symm
    have h2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (p c).eval x = 0 := by
      intro x hx
      by_contra hne
      have : 0 < ∫ x in (0 : ℝ)..1, ((p c).eval x) ^ 2 :=
        intervalIntegral.integral_pos one_pos (by fun_prop) (fun x _ => sq_nonneg _)
          ⟨x, ⟨hx.1.le, hx.2.le⟩, by positivity⟩
      linarith
    have h3 : p c = 0 := Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite one_pos).mono h2)
    ext i; rw [← pc c i, h3]; simp
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ c, m * ‖c‖ ^ 2 ≤ ms 0 1 (p c) := by
    obtain ⟨c0, hc0, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) cont.continuousOn
    refine ⟨ms 0 1 (p c0), pos c0 ?_, fun c => ?_⟩
    · rintro rfl; simp at hc0
    · by_cases hc : c = 0
      · subst hc; simp [ms_nonneg one_pos]
      · have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
        have h1 := hmin (show ‖c‖⁻¹ • c ∈ Metric.sphere 0 1 by simp [norm_smul, hn])
        simp only [Set.mem_setOf_eq, psm, msm] at h1
        calc _ ≤ (‖c‖⁻¹ ^ 2 * ms 0 1 (p c)) * ‖c‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = _ := by field_simp
  have ci : ∀ (c : EuclideanSpace ℝ (Fin (q + 1))) (i : Fin (q + 1)), |c i| ≤ ‖c‖ := fun c i => by
    simpa using PiLp.norm_apply_le c i
  set N : ℝ := (q + 1) * (q + 1) with hN
  refine ⟨N ^ 2 / m, by positivity, fun s hs x hx => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, s = p c := by
    refine ⟨WithLp.toLp 2 fun i => s.coeff i, ?_⟩
    simp only [p]
    rw [Fin.sum_univ_eq_sum_range (fun i => C (s.coeff i) * X ^ i)]
    exact s.as_sum_range_C_mul_X_pow' (by omega)
  have e1 : |(p c).eval x| ≤ N * ‖c‖ := by
    rw [pe]
    calc _ ≤ ∑ i : Fin (q + 1), ‖c‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans (ci c i)
      _ = (q + 1) * ‖c‖ := by simp
      _ ≤ _ := by
          have : (0 : ℝ) ≤ q := by positivity
          exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  have e2 : |(p c).derivative.eval x| ≤ N * ‖c‖ := by
    have : (p c).derivative.eval x = ∑ i : Fin (q + 1), c i * ((i : ℕ) * x ^ ((i : ℕ) - 1)) := by
      simp [p, derivative_sum, eval_finsetSum, derivative_X_pow]
    rw [this]
    calc _ ≤ ∑ i : Fin (q + 1), ‖c‖ * (q + 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))]
          have h1 : ((i : ℕ) : ℝ) ≤ q + 1 := by exact_mod_cast i.2.le
          exact mul_le_mul (ci c i) ((mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans h1)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _)) (norm_nonneg _)
      _ = _ := by simp [hN]; ring
  have fin : ∀ z : ℝ, |z| ≤ N * ‖c‖ → z ^ 2 ≤ N ^ 2 / m * ms 0 1 (p c) := by
    intro z hz
    have h1 : z ^ 2 ≤ (N * ‖c‖) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    have h2 := mul_le_mul_of_nonneg_left (hmin c) (by positivity : 0 ≤ N ^ 2 / m)
    calc _ ≤ _ := h1
      _ = N ^ 2 / m * (m * ‖c‖ ^ 2) := by field_simp
      _ ≤ _ := h2
  exact ⟨fin _ e1, fin _ e2⟩

lemma poly_bound' (q : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ[X], s.natDegree ≤ q → ∀ a b : ℝ, a < b →
    (∀ x ∈ Set.Icc a b, (s.eval x) ^ 2 ≤ K * ms a b s) ∧ (b - a) ^ 2 * ms a b s.derivative ≤ K * ms a b s := by
  obtain ⟨K, hK, H⟩ := poly_bound q
  refine ⟨K, hK, fun s hs a b hab => ?_⟩
  have h0 : 0 < b - a := by linarith
  set A : ℝ[X] := C a + C (b - a) * X
  have hd : (s.comp A).natDegree ≤ q := by
    rw [natDegree_comp]
    have : A.natDegree ≤ 1 := by simp only [A]; compute_degree
    nlinarith
  have H' := H _ hd
  rw [ms_affine hab s, ms_affine hab s.derivative]
  constructor
  · intro x hx
    have := (H' ((x - a) / (b - a)) ⟨div_nonneg (by linarith [hx.1]) h0.le, (div_le_one h0).2 (by linarith [hx.2])⟩).1
    rw [eval_comp] at this
    simp only [A, eval_add, eval_mul, eval_C, eval_X] at this
    rwa [show a + (b - a) * ((x - a) / (b - a)) = x by field_simp; ring] at this
  · have hder : ∀ x, (s.comp A).derivative.eval x = (b - a) * (s.derivative.comp A).eval x := by
      intro x; rw [derivative_comp]; simp [A]
    have : (b - a) ^ 2 * ms 0 1 (s.derivative.comp A) = ∫ x in (0 : ℝ)..1, ((s.comp A).derivative.eval x) ^ 2 := by
      simp only [hder, mul_pow, intervalIntegral.integral_const_mul, ms]; ring
    rw [this]
    calc _ ≤ ∫ x in (0 : ℝ)..1, K * ms 0 1 (s.comp A) :=
          intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp) (fun x hx => (H' x hx).2)
      _ = K * ms 0 1 (s.comp A) := by simp only [intervalIntegral.integral_const, sub_zero, one_smul]

lemma chain (d : ℕ → ℝ) (r : ℝ) (k q : ℕ) (h : ∀ i, 1 ≤ i → i ≤ k → k + 1 ≤ i + q → |d i - d (i - 1)| ≤ r) :
    ∀ j, j ≤ q → j ≤ k → |d (k - j) - d k| ≤ j * r := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro h1 h2
    have a := ih (by omega) (by omega)
    have b := h (k - j) (by omega) (by omega) (by omega)
    rw [show k - j - 1 = k - (j + 1) by omega, abs_sub_comm] at b
    have := abs_sub_le (d (k - (j + 1))) (d (k - j)) (d k)
    push_cast; linarith

/-- quantitative local linear independence, uniform over all uniform-type knot vectors -/
lemma stab (q : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℕ → ℝ) (k : ℕ) (d : ℕ → ℝ), Monotone t → t k < t (k + 1) → q ≤ k →
    (∀ i, t (i + 1) - t i ≤ t (k + 1) - t k) →
    ∀ i, i ≤ k → k ≤ i + q → (d i) ^ 2 ≤ K * ms (t k) (t (k + 1)) (S t k q d) := by
  induction q with
  | zero =>
    refine ⟨1, zero_le_one, fun t k d ht h0 _ _ i h1 h2 => ?_⟩
    obtain rfl : i = k := by omega
    have : S t i 0 d = C (d i) := by simp [S, P]
    rw [this]; simp only [ms, eval_C, intervalIntegral.integral_const, smul_eq_mul]
    have : t (i + 1) - t i ≠ 0 := by linarith
    field_simp; exact le_rfl
  | succ q ih =>
    obtain ⟨K0, hK0, H0⟩ := ih
    obtain ⟨K1, hK1, H1⟩ := poly_bound' (q + 1)
    set R := K0 * K1 with hR
    have hR0 : 0 ≤ R := by positivity
    refine ⟨(√K1 + 2 * (q + 1) * √R) ^ 2, by positivity, fun t k d ht h0 hk hu i h1 h2 => ?_⟩
    set I := ms (t k) (t (k + 1)) (S t k (q + 1) d)
    have hI : 0 ≤ I := ms_nonneg h0 _
    obtain ⟨b1, b2⟩ := H1 (S t k (q + 1) d) (S_deg _ _) _ _ h0
    rw [S_deriv ht hk] at b2
    have hh : 0 < t (k + 1) - t k := by linarith
    have wid : ∀ i m, t (i + m) - t i ≤ m * (t (k + 1) - t k) := by
      intro i m; induction m with
      | zero => simp
      | succ m ihm => have := hu (i + m); push_cast; rw [← add_assoc]; linarith
    have dif : ∀ i, 1 ≤ i → i ≤ k → k + 1 ≤ i + (q + 1) → |d i - d (i - 1)| ≤ √R * √I := by
      intro i a1 a2 a3
      have c1 := H0 t k (dd t q d) ht h0 (by omega) hu i a2 (by omega)
      have w := wid i (q + 1)
      have w0 : 0 < t (i + q + 1) - t i := by
        have := ht a2; have := ht (by omega : k + 1 ≤ i + q + 1); linarith
      rw [← Real.sqrt_mul hR0]
      refine Real.abs_le_sqrt ?_
      have c2 : (d i - d (i - 1)) ^ 2 ≤ (t (k + 1) - t k) ^ 2 * (dd t q d i) ^ 2 := by
        rw [← mul_pow]
        have : d i - d (i - 1) = dd t q d i * ((t (i + q + 1) - t i) / (q + 1)) := by
          unfold dd; field_simp
        have w2 : (t (i + q + 1) - t i) / (q + 1) ≤ t (k + 1) - t k := by
          rw [div_le_iff₀ (by positivity)]; push_cast at w; rw [← add_assoc] at w; linarith
        rw [this, mul_pow, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) w2 2) (sq_nonneg _)
      calc _ ≤ _ := c2
        _ ≤ (t (k + 1) - t k) ^ 2 * (K0 * ms (t k) (t (k + 1)) (S t k q (dd t q d))) := mul_le_mul_of_nonneg_left c1 (sq_nonneg _)
        _ = K0 * ((t (k + 1) - t k) ^ 2 * ms (t k) (t (k + 1)) (S t k q (dd t q d))) := by ring
        _ ≤ K0 * (K1 * I) := mul_le_mul_of_nonneg_left b2 hK0
        _ = _ := by rw [hR]; ring
    have ch := chain d _ k (q + 1) dif
    have hr : 0 ≤ √R * √I := by positivity
    have near : ∀ i, i ≤ k → k ≤ i + (q + 1) → |d i - d k| ≤ (q + 1) * (√R * √I) := by
      intro i a1 a2
      have := ch (k - i) (by omega) (by omega)
      rw [show k - (k - i) = i by omega] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ hr)
      exact_mod_cast (by omega : k - i ≤ q + 1)
    have s1 := S_near ht h0 hk d (d k) _ near le_rfl h0.le
    have s2 : |(S t k (q + 1) d).eval (t k)| ≤ √K1 * √I := by
      rw [← Real.sqrt_mul hK1]; exact Real.abs_le_sqrt (b1 _ ⟨le_rfl, h0.le⟩)
    have s3 : |d i| ≤ (√K1 + 2 * (q + 1) * √R) * √I := by
      have := near i h1 h2
      rw [abs_le] at *
      constructor <;> nlinarith [s1.1, s1.2, s2.1, s2.2, this.1, this.2]
    calc _ = |d i| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) s3 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hI]

end IGA
end
end

section
open Finset Matrix
noncomputable section
namespace IGA

lemma kern {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Fintype ι]
    (l : ι → V →ₗ[ℝ] ℝ) (h : Fintype.card ι < Module.finrank ℝ V) : ∃ x : V, x ≠ 0 ∧ ∀ i, l i x = 0 := by
  have := LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi l) (by simpa using h)
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  exact ⟨x, h0, fun i => congrFun (LinearMap.mem_ker.1 hx) i⟩

/-- The `(j+1)`-st smallest eigenvalue (with multiplicity) of a real symmetric matrix; `0` if out of range. -/
def low {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (j : ℕ) : ℝ :=
  if h : j < Fintype.card n then hA.eigenvalues₀ ⟨Fintype.card n - 1 - j, by omega⟩ else 0

section
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)

def idx : n ≃ Fin (Fintype.card n) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm

lemma ev_eq (i : n) : hA.eigenvalues i = hA.eigenvalues₀ (idx i) := rfl

def co (i : n) : (n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (hA.eigenvectorBasis i : n → ℝ) ⬝ᵥ x
  map_add' x y := dotProduct_add _ _ _
  map_smul' r x := by simp

lemma co_eq (i : n) (x : n → ℝ) : co hA i x = inner ℝ (hA.eigenvectorBasis i) (WithLp.toLp 2 x) := by
  simp [co, PiLp.inner_apply, dotProduct, mul_comm]

lemma sq_exp (x : n → ℝ) : x ⬝ᵥ x = ∑ i, (co hA i x) ^ 2 := by
  have := hA.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 x)
  simp only [co_eq]
  simp only [Real.norm_eq_abs, sq_abs] at this
  rw [this, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

lemma quad_exp (x : n → ℝ) : x ⬝ᵥ A *ᵥ x = ∑ i, hA.eigenvalues i * (co hA i x) ^ 2 := by
  have h1 : ∀ i, co hA i (A *ᵥ x) = hA.eigenvalues i * co hA i x := by
    intro i
    simp only [co, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dotProduct_mulVec, ← mulVec_transpose, show Aᵀ = A by simpa using hA.eq, hA.mulVec_eigenvectorBasis, smul_dotProduct]; rfl
  have h2 := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 (A *ᵥ x))
  have h3 : inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (A *ᵥ x)) = x ⬝ᵥ A *ᵥ x := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [← h3, ← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← co_eq hA, h1, real_inner_comm, ← co_eq hA]; ring

lemma low_upper (j : ℕ) (hj : j < Fintype.card n) (x : n → ℝ)
    (hx : ∀ i : {i : n // ((idx i : Fin _) : ℕ) < Fintype.card n - 1 - j}, co hA i x = 0) :
    x ⬝ᵥ A *ᵥ x ≤ low hA j * (x ⬝ᵥ x) := by
  rw [quad_exp hA, sq_exp hA, Finset.mul_sum, low, dif_pos hj]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : ((idx i : Fin _) : ℕ) < Fintype.card n - 1 - j
  · rw [hx ⟨i, h⟩]; simp
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Fin.le_def.2 (not_lt.1 h))) (sq_nonneg _)

lemma low_lower (j : ℕ) (hj : j < Fintype.card n) (x : n → ℝ)
    (hx : ∀ i : {i : n // Fintype.card n - 1 - j < ((idx i : Fin _) : ℕ)}, co hA i x = 0) :
    low hA j * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  rw [quad_exp hA, sq_exp hA, Finset.mul_sum, low, dif_pos hj]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : Fintype.card n - 1 - j < ((idx i : Fin _) : ℕ)
  · rw [hx ⟨i, h⟩]; simp
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Fin.le_def.2 (not_lt.1 h))) (sq_nonneg _)

lemma card_lt (a : ℕ) (ha : a < Fintype.card n) : Fintype.card {i : n // ((idx i : Fin _) : ℕ) < a} = a := by
  rw [Fintype.card_congr (idx.subtypeEquiv (q := fun y : Fin (Fintype.card n) => (y : ℕ) < a) (fun _ => Iff.rfl)),
    Fintype.card_congr (⟨fun y => ⟨y.1.1, y.2⟩, fun y => ⟨⟨y.1, y.2.trans ha⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩ : {y : Fin (Fintype.card n) // (y : ℕ) < a} ≃ Fin a), Fintype.card_fin]

lemma card_gt (a : ℕ) (ha : a < Fintype.card n) : Fintype.card {i : n // a < ((idx i : Fin _) : ℕ)} = Fintype.card n - 1 - a := by
  have h1 := card_lt (n := n) a ha
  have h2 : Fintype.card {i : n // ¬ ((idx i : Fin _) : ℕ) < a + 1} = Fintype.card n - (a + 1) := by
    rw [Fintype.card_subtype_compl]
    by_cases h : a + 1 < Fintype.card n
    · rw [card_lt _ h]
    · have : Fintype.card {i : n // ((idx i : Fin _) : ℕ) < a + 1} = Fintype.card n :=
        Fintype.card_congr (Equiv.subtypeUnivEquiv fun i => by have := (idx i).2; omega)
      rw [this]; omega
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun i : n => ¬ ((idx i : Fin _) : ℕ) < a + 1) fun i => by omega), h2]; omega

/-- upper bound from a trial map -/
lemma low_le (j : ℕ) (hj : j < Fintype.card n) (f : (Fin (j + 1) → ℝ) →ₗ[ℝ] (n → ℝ)) :
    ∃ a : Fin (j + 1) → ℝ, a ≠ 0 ∧ low hA j * (f a ⬝ᵥ f a) ≤ f a ⬝ᵥ A *ᵥ f a := by
  obtain ⟨a, h0, h⟩ := kern (fun i : {i : n // Fintype.card n - 1 - j < ((idx i : Fin _) : ℕ)} => co hA i ∘ₗ f)
    (by rw [card_gt _ (by omega)]; simp; omega)
  exact ⟨a, h0, low_lower hA j hj _ h⟩

/-- lower bound from `j` constraints -/
lemma le_low (j : ℕ) (hj : j < Fintype.card n) (l : Fin j → (n → ℝ) →ₗ[ℝ] ℝ) :
    ∃ x : n → ℝ, x ≠ 0 ∧ (∀ i, l i x = 0) ∧ x ⬝ᵥ A *ᵥ x ≤ low hA j * (x ⬝ᵥ x) := by
  obtain ⟨x, h0, h⟩ := kern (Sum.elim (fun i : {i : n // ((idx i : Fin _) : ℕ) < Fintype.card n - 1 - j} => co hA i) l)
    (by rw [Fintype.card_sum, card_lt _ (by omega)]; simp; omega)
  exact ⟨x, h0, fun i => h (Sum.inr i), low_upper hA j hj x fun i => h (Sum.inl i)⟩
end

/-! ### the path Laplacian -/

lemma parts (y z : ℕ → ℝ) (M : ℕ) : ∑ k ∈ range M, (y (k + 1) - y k) * (z (k + 1) - z k) =
    ∑ k ∈ range M, y (k + 1) * (2 * z (k + 1) - z k - z (k + 2)) + y M * (z (M + 1) - z M) - y 0 * (z 1 - z 0) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

def sn (N m k : ℕ) : ℝ := Real.sin ((m + 1) * Real.pi / (N + 1) * k)
def sg (N m : ℕ) : ℝ := 2 - 2 * Real.cos ((m + 1) * Real.pi / (N + 1))

lemma sn_eq (N m k : ℕ) : 2 * sn N m (k + 1) - sn N m k - sn N m (k + 2) = sg N m * sn N m (k + 1) := by
  unfold sn sg
  set θ := (m + 1) * Real.pi / (N + 1 : ℝ)
  push_cast
  rw [show θ * k = θ * (k + 1) - θ by ring, show θ * ((k : ℝ) + 2) = θ * (k + 1) + θ by ring, Real.sin_sub, Real.sin_add]; ring

lemma sn_zero (N m : ℕ) : sn N m 0 = 0 := by simp [sn]
lemma sn_last (N m : ℕ) : sn N m (N + 1) = 0 := by
  unfold sn; push_cast
  rw [div_mul_cancel₀ _ (by positivity)]; exact_mod_cast Real.sin_nat_mul_pi (m + 1)

lemma D_sn (N m : ℕ) (y : ℕ → ℝ) (h0 : y 0 = 0) (h1 : y (N + 1) = 0) :
    ∑ k ∈ range (N + 1), (y (k + 1) - y k) * (sn N m (k + 1) - sn N m k) = sg N m * ∑ k ∈ range N, y (k + 1) * sn N m (k + 1) := by
  rw [parts, h0, h1, Finset.sum_range_succ, h1, Finset.mul_sum]
  simp only [sn_eq]
  simp only [zero_mul, add_zero, sub_zero]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma sg_lt (N : ℕ) {m l : ℕ} (h : m < l) (hl : l < N) : sg N m < sg N l := by
  have hp := Real.pi_pos
  have hN : (0 : ℝ) < N + 1 := by positivity
  have h1 : (m : ℝ) < l := by exact_mod_cast h
  have h2 : (l : ℝ) < N := by exact_mod_cast hl
  have := Real.strictAntiOn_cos (a := (m + 1) * Real.pi / (N + 1 : ℝ)) (b := (l + 1) * Real.pi / (N + 1 : ℝ))
    ⟨by positivity, by rw [div_le_iff₀ hN]; nlinarith⟩ ⟨by positivity, by rw [div_le_iff₀ hN]; nlinarith⟩
    (by apply div_lt_div_of_pos_right _ hN; nlinarith)
  unfold sg; linarith

def vs (N : ℕ) (m : Fin N) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun k => sn N m (k + 1)

lemma vs_orth (N : ℕ) : Pairwise fun m l => inner ℝ (vs N m) (vs N l) = 0 := by
  have key : ∀ m l : Fin N, inner ℝ (vs N m) (vs N l) = ∑ k ∈ range N, sn N m (k + 1) * sn N l (k + 1) := by
    intro m l
    rw [← Fin.sum_univ_eq_sum_range (fun k => sn N m (k + 1) * sn N l (k + 1))]
    simp [PiLp.inner_apply, vs, mul_comm]
  intro m l hml
  rw [key]
  have a := D_sn N l (sn N m) (sn_zero _ _) (sn_last _ _)
  have b := D_sn N m (sn N l) (sn_zero _ _) (sn_last _ _)
  have c : ∑ k ∈ range N, sn N l (k + 1) * sn N m (k + 1) = ∑ k ∈ range N, sn N m (k + 1) * sn N l (k + 1) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have d : sg N l ≠ sg N m := by
    rcases lt_or_gt_of_ne (fun h => hml (Fin.ext h) : (m : ℕ) ≠ l) with h | h
    · exact (sg_lt N h l.2).ne'
    · exact (sg_lt N h m.2).ne
  simp only [mul_comm (sn N l (_ + 1) - sn N l _)] at b
  rw [c, ← a.symm.trans rfl] at b
  have : (sg N l - sg N m) * ∑ k ∈ range N, sn N m (k + 1) * sn N l (k + 1) = 0 := by rw [sub_mul]; linarith
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 d)

lemma vs_ne (N : ℕ) (m : Fin N) : vs N m ≠ 0 := by
  intro h
  have h1 : sn N m 1 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v ⟨0, m.pos⟩) h
    simpa [vs] using this
  unfold sn at h1
  have hN : (0 : ℝ) < N + 1 := by positivity
  have h2 : (m : ℝ) < N := by exact_mod_cast m.2
  have := Real.pi_pos
  refine absurd h1 (Real.sin_pos_of_pos_of_lt_pi (by push_cast; positivity) ?_).ne'
  push_cast; rw [mul_one, div_lt_iff₀ hN]; nlinarith

/-- discrete Poincaré–Courant inequality -/
lemma path_ineq (N J : ℕ) (hJ : J < N) (y : ℕ → ℝ) (h0 : y 0 = 0) (h1 : y (N + 1) = 0)
    (ho : ∀ m < J, ∑ k ∈ range N, y (k + 1) * sn N m (k + 1) = 0) :
    sg N J * ∑ k ∈ range N, y (k + 1) ^ 2 ≤ ∑ k ∈ range (N + 1), (y (k + 1) - y k) ^ 2 := by
  let w : Fin N → EuclideanSpace ℝ (Fin N) := fun m => (‖vs N m‖⁻¹ : ℝ) • vs N m
  have won : Orthonormal ℝ w := by
    refine ⟨fun m => ?_, fun m l h => ?_⟩
    · simp [w, norm_smul, vs_ne]
    · simp [w, inner_smul_left, inner_smul_right, vs_orth N h]
  let b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
    OrthonormalBasis.mk won (by
      haveI : Nonempty (Fin N) := ⟨⟨J, hJ⟩⟩
      rw [won.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)])
  have hb : ∀ m, b m = w m := fun m => by simp [b]
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun k => y (k + 1)
  let a : Fin N → ℝ := fun m => inner ℝ (w m) v
  have ha : ∀ m, a m = ‖vs N m‖⁻¹ * ∑ k ∈ range N, y (k + 1) * sn N m (k + 1) := by
    intro m
    rw [← Fin.sum_univ_eq_sum_range (fun k => y (k + 1) * sn N m (k + 1))]
    simp [a, w, inner_smul_left, PiLp.inner_apply, vs, v]
  have hsq : ∑ k ∈ range N, y (k + 1) ^ 2 = ∑ m, a m ^ 2 := by
    have := b.sum_sq_norm_inner_right v
    simp only [hb, Real.norm_eq_abs, sq_abs] at this
    rw [this, EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun k => y (k + 1) ^ 2)]
    simp [v]
  have hy : ∀ k ≤ N + 1, y k = ∑ m, a m * (‖vs N m‖⁻¹ * sn N m k) := by
    intro k hk
    rcases k with _ | k
    · simp [h0, sn_zero]
    · by_cases hk' : k = N
      · subst hk'; simp [h1, sn_last]
      · have := b.sum_repr v
        have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin N) => u ⟨k, by omega⟩) this
        simp only [b.repr_apply_apply, hb] at h2
        have h3 : v ⟨k, by omega⟩ = y (k + 1) := rfl
        rw [h3] at h2
        rw [← h2]
        simp [a, w, vs]
  have hD : ∑ k ∈ range (N + 1), (y (k + 1) - y k) ^ 2 = ∑ m : Fin N, sg N m * a m ^ 2 := by
    have : ∀ k ∈ range (N + 1), (y (k + 1) - y k) ^ 2 = ∑ m : Fin N, a m * ‖vs N m‖⁻¹ * ((y (k + 1) - y k) * (sn N m (k + 1) - sn N m k)) := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      rw [sq]
      nth_rw 2 [hy (k + 1) (by omega), hy k (by omega)]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, D_sn N m y h0 h1, ha]; ring
  rw [hsq, hD, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hm : (m : ℕ) < J
  · rw [ha, ho m hm]; simp
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rcases (not_lt.1 hm).eq_or_lt with h | h
    · rw [h]
    · exact (sg_lt N h m.2).le

end IGA
end
end

section
open Finset Polynomial MeasureTheory intervalIntegral Matrix
noncomputable section
namespace IGA

/-- open uniform knot vector on `[0,1]` with `n` elements, degree `p` (indices from `0`) -/
def kn (p n i : ℕ) : ℝ := ((min (i - p) n : ℕ) : ℝ) / n

/-- The stiffness matrix `K_n^[p]`, with entries `(1/n) ∫₀¹ N'_{i+1} N'_{j+1}`; first and last B-spline removed. -/
def stiff (p n : ℕ) : Matrix (Fin (n + p - 2)) (Fin (n + p - 2)) ℝ := fun i j =>
  (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..1, deriv (B (kn p n) p (i + 1)) x * deriv (B (kn p n) p (j + 1)) x

lemma stiff_herm (p n : ℕ) : (stiff p n).IsHermitian := by
  ext i j; simp [stiff, mul_comm]

lemma kn_mono (p n : ℕ) : Monotone (kn p n) := fun i j h => by
  unfold kn
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (by omega : min (i - p) n ≤ min (j - p) n)

lemma kn_step (p n i : ℕ) : kn p n (i + 1) - kn p n i ≤ 1 / n := by
  unfold kn
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : min (i + 1 - p) n ≤ min (i - p) n + 1 := by omega
  have : ((min (i + 1 - p) n : ℕ) : ℝ) ≤ (min (i - p) n : ℕ) + 1 := by exact_mod_cast this
  linarith

lemma kn_in (p n e : ℕ) (h : e ≤ n) : kn p n (p + e) = e / n := by
  unfold kn; rw [show min (p + e - p) n = e by omega]

lemma kn_diff (p n e : ℕ) (h : e < n) : kn p n (p + e + 1) - kn p n (p + e) = 1 / n := by
  rw [add_assoc, kn_in p n _ h, kn_in p n _ h.le]; push_cast; ring

lemma kn_lt (p n e : ℕ) (h : e < n) : kn p n (p + e) < kn p n (p + e + 1) := by
  have := kn_diff p n e h
  have : (0 : ℝ) < 1 / n := by have : 0 < n := by omega
                               positivity
  linarith

/-- coefficient sequence, extended by zero -/
def ce {M : ℕ} (x : Fin M → ℝ) (i : ℕ) : ℝ := if h : 1 ≤ i ∧ i - 1 < M then x ⟨i - 1, h.2⟩ else 0

lemma ce_sum {M : ℕ} (x : Fin M → ℝ) (g : ℕ → ℝ) : ∑ i : Fin M, x i * g (i + 1) = ∑ i ∈ range (M + 2), ce x i * g i := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range (fun i => ce x (i + 1) * g (i + 1))]
  have a : ce x 0 = 0 := by simp [ce]
  have b : ce x (M + 1) = 0 := by simp [ce]
  rw [a, b]; simp [ce]

lemma ce_sq {M : ℕ} (x : Fin M → ℝ) : x ⬝ᵥ x = ∑ i ∈ range (M + 2), ce x i ^ 2 := by
  have := ce_sum x (ce x)
  simp only [sq]; rw [← this]; simp [dotProduct, ce]

section
variable (p n : ℕ)

lemma deriv_B (e : ℕ) (i : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (kn p n (p + e)) (kn p n (p + e + 1))) :
    deriv (B (kn p n) p i) x = (derivative (P (kn p n) (p + e) p i)).eval x := by
  have : B (kn p n) p i =ᶠ[nhds x] fun x => (P (kn p n) (p + e) p i).eval x := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact B_eq (kn_mono p n) hz.1.le hz.2 p i
  rw [this.deriv_eq]; simp

lemma int_split (i j : ℕ) (hn : 0 < n) : ∫ x in (0 : ℝ)..1, deriv (B (kn p n) p i) x * deriv (B (kn p n) p j) x =
    ∑ e ∈ range n, ∫ x in (kn p n (p + e))..(kn p n (p + e + 1)),
      (derivative (P (kn p n) (p + e) p i)).eval x * (derivative (P (kn p n) (p + e) p j)).eval x := by
  have hc : ∀ e < n, ∀ x ∈ Set.Ioo (kn p n (p + e)) (kn p n (p + e + 1)),
      (derivative (P (kn p n) (p + e) p i)).eval x * (derivative (P (kn p n) (p + e) p j)).eval x =
      deriv (B (kn p n) p i) x * deriv (B (kn p n) p j) x := by
    intro e _ x hx; rw [deriv_B p n e i hx, deriv_B p n e j hx]
  have hii : ∀ e < n, IntervalIntegrable (fun x => deriv (B (kn p n) p i) x * deriv (B (kn p n) p j) x) volume
      (kn p n (p + e)) (kn p n (p + (e + 1))) := by
    intro e he
    have h1 : IntervalIntegrable (fun x => (derivative (P (kn p n) (p + e) p i)).eval x * (derivative (P (kn p n) (p + e) p j)).eval x) volume
      (kn p n (p + e)) (kn p n (p + (e + 1))) := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← add_assoc] at h1 ⊢
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (kn_lt p n e he).le] at h1 ⊢
    exact h1.congr_fun (hc e he) measurableSet_Ioo
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun e => kn p n (p + e)) hii
  have h0 : kn p n (p + 0) = 0 := by simp [kn]
  have h1 : kn p n (p + n) = 1 := by rw [kn_in p n n le_rfl]; field_simp
  rw [h0, h1] at this
  rw [← this]
  refine Finset.sum_congr rfl fun e he => ?_
  have he := Finset.mem_range.1 he
  rw [← add_assoc, intervalIntegral.integral_of_le (kn_lt p n e he).le, intervalIntegral.integral_of_le (kn_lt p n e he).le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact (setIntegral_congr_fun measurableSet_Ioo (hc e he)).symm

/-- the spline with coefficients `x` on element `e` -/
def pc (x : Fin (n + p - 2) → ℝ) (e : ℕ) : ℝ[X] := S (kn p n) (p + e) p (ce x)

/-- local energy -/
def en (x : Fin (n + p - 2) → ℝ) (e : ℕ) : ℝ :=
  1 / n * ∫ y in (kn p n (p + e))..(kn p n (p + e + 1)), ((derivative (pc p n x e)).eval y) ^ 2

lemma en_nonneg (x) (e : ℕ) (h : e < n) : 0 ≤ en p n x e :=
  mul_nonneg (by positivity) (integral_nonneg (kn_lt p n e h).le fun _ _ => sq_nonneg _)

lemma en_ms (x) (e : ℕ) (h : e < n) : en p n x e = (1 / n) ^ 2 * ms (kn p n (p + e)) (kn p n (p + e + 1)) (derivative (pc p n x e)) := by
  have : (n : ℝ) ≠ 0 := by have : n ≠ 0 := by omega
                           exact_mod_cast this
  unfold en ms; rw [kn_diff p n e h]; field_simp

lemma quad (hn : 2 ≤ n) (x : Fin (n + p - 2) → ℝ) : x ⬝ᵥ stiff p n *ᵥ x = ∑ e ∈ range n, en p n x e := by
  have hM : n + p - 2 + 2 = n + p := by omega
  have h1 : ∀ e ∈ range n, ∀ y, (derivative (pc p n x e)).eval y = ∑ i : Fin (n + p - 2), x i * (derivative (P (kn p n) (p + e) p (i + 1))).eval y := by
    intro e he y
    have he := Finset.mem_range.1 he
    rw [ce_sum x (fun i => (derivative (P (kn p n) (p + e) p i)).eval y), hM]
    simp only [pc, S, derivative_sum, derivative_C_mul, eval_finsetSum, eval_mul, eval_C]
    refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
    · have := Finset.mem_range.1 hi; exact Finset.mem_range.2 (by omega)
    · rw [P_supp p i (fun h => hi (Finset.mem_range.2 (by omega)))]; simp
  have h2 : ∀ e ∈ range n, en p n x e = ∑ i, ∑ j, x i * x j * (1 / n * ∫ y in (kn p n (p + e))..(kn p n (p + e + 1)),
      (derivative (P (kn p n) (p + e) p (i + 1))).eval y * (derivative (P (kn p n) (p + e) p (j + 1))).eval y) := by
    intro e he
    unfold en
    simp only [h1 e he, sq, Finset.sum_mul_sum]
    rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; ext y; ring
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  simp only [dotProduct, mulVec, stiff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [int_split p n _ _ (by omega), ← Finset.mul_sum, ← Finset.mul_sum]; ring
end
end IGA
end
end

section
open Finset Polynomial MeasureTheory intervalIntegral Matrix
noncomputable section
namespace IGA

lemma cs_int {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  set m := ∫ x in a..b, f x with hm
  have h0 : 0 < b - a := by linarith
  have h1 : 0 ≤ ∫ x in a..b, ((b - a) * f x - m) ^ 2 := integral_nonneg hab.le fun _ _ => sq_nonneg _
  have h2 : ∫ x in a..b, ((b - a) * f x - m) ^ 2 = (b - a) ^ 2 * (∫ x in a..b, f x ^ 2) - 2 * (b - a) * m * m + (b - a) * m ^ 2 := by
    have : ∀ x, ((b - a) * f x - m) ^ 2 = (b - a) ^ 2 * f x ^ 2 - 2 * (b - a) * m * f x + m ^ 2 := by intro x; ring
    simp only [this]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp [← hm]
  rw [h2] at h1
  have : 0 ≤ (b - a) * ((b - a) * (∫ x in a..b, f x ^ 2) - m ^ 2) := by linarith
  have := nonneg_of_mul_nonneg_right this h0
  linarith

section
variable (q n : ℕ)

/-- grid values of the spline -/
def yy (x : Fin (n + (q + 1) - 2) → ℝ) (e : ℕ) : ℝ :=
  if e < n then (pc (q + 1) n x e).eval (kn (q + 1) n (q + 1 + e)) else 0

lemma left_val (hn : 0 < n) (r i : ℕ) (hr : r ≤ q + 1) :
    (P (kn (q + 1) n) (q + 1) r i).eval 0 = if i + r = q + 1 then 1 else 0 := by
  have t0 : ∀ i ≤ q + 1, kn (q + 1) n i = 0 := by
    intro i hi; unfold kn; rw [show min (i - (q + 1)) n = 0 by omega]; simp
  induction r generalizing i with
  | zero => simp only [P, add_zero]; split_ifs <;> simp
  | succ r ih =>
    simp only [P, eval_add, eval_mul, eval_C, eval_sub, eval_X, ih _ (by omega : r ≤ q + 1)]
    have h1 : (kn (q + 1) n (i + r + 1) - kn (q + 1) n i)⁻¹ * (0 - kn (q + 1) n i) * (if i + r = q + 1 then (1 : ℝ) else 0) = 0 := by
      split_ifs with h
      · rw [t0 i (by omega)]; simp
      · simp
    rw [h1, zero_add]
    by_cases h : i + 1 + r = q + 1
    · rw [if_pos h, if_pos (by omega), t0 (i + 1) (by omega), show i + r + 2 = q + 1 + 1 by omega]
      have : kn (q + 1) n (q + 1 + 1) ≠ 0 := by rw [kn_in _ _ 1 (by omega)]; positivity
      field_simp
    · rw [if_neg h, if_neg (by omega), mul_zero]

lemma right_val (hn : 0 < n) (r i : ℕ) :
    (P (kn (q + 1) n) (q + n) r i).eval 1 = if i = q + n then 1 else 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have t1 : ∀ i, q + 1 + n ≤ i → kn (q + 1) n i = 1 := by
    intro i hi; unfold kn; rw [show min (i - (q + 1)) n = n by omega, div_self hn']
  induction r generalizing i with
  | zero => simp only [P]; split_ifs <;> simp
  | succ r ih =>
    simp only [P, eval_add, eval_mul, eval_C, eval_sub, eval_X, ih]
    have h1 : (kn (q + 1) n (i + r + 2) - kn (q + 1) n (i + 1))⁻¹ * (kn (q + 1) n (i + r + 2) - 1) * (if i + 1 = q + n then (1 : ℝ) else 0) = 0 := by
      split_ifs with h
      · rw [t1 (i + r + 2) (by omega)]; simp
      · simp
    rw [h1, add_zero]
    by_cases h : i = q + n
    · subst h
      have a := kn_lt (q + 1) n (n - 1) (by omega)
      rw [show q + 1 + (n - 1) = q + n by omega, t1 (q + n + 1) (by omega)] at a
      rw [if_pos rfl, t1 (q + n + r + 1) (by omega), mul_one, inv_mul_cancel₀ (by linarith)]
    · simp [h]

lemma yy_zero (hn : 0 < n) (x) : yy q n x 0 = 0 := by
  unfold yy; rw [if_pos hn, add_zero, show kn (q + 1) n (q + 1) = 0 by simp [kn]]
  simp only [pc, S, add_zero, eval_finsetSum, eval_mul, eval_C, left_val q n hn _ _ le_rfl]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i = 0
  · subst h; simp [ce]
  · rw [if_neg (by omega), mul_zero]

lemma yy_last (x) : yy q n x n = 0 := by simp [yy]

lemma yy_next (hn : 0 < n) (x) (e : ℕ) (he : e < n) : yy q n x (e + 1) = (pc (q + 1) n x e).eval (kn (q + 1) n (q + 1 + e + 1)) := by
  unfold yy
  split_ifs with h
  · have hc := fun i => P_cont (t := kn (q + 1) n) (k := q + 1 + e) (kn_mono _ _) (kn_lt _ n e he) (kn_lt _ n (e + 1) h) q i
    simp only [pc, S, eval_finsetSum, eval_mul, eval_C]
    rw [show q + 1 + (e + 1) = q + 1 + e + 1 by ring, Finset.sum_range_succ, ← hc (q + 1 + e + 1), P_supp _ _ (by omega)]
    simp only [hc, eval_zero, mul_zero, add_zero]
  · obtain rfl : n = e + 1 := by omega
    have h1 : kn (q + 1) (e + 1) (q + 1 + e + 1) = 1 := by
      rw [add_assoc, kn_in _ _ _ le_rfl]; push_cast; field_simp
    rw [h1]
    simp only [pc, S, eval_finsetSum, eval_mul, eval_C]
    rw [show q + 1 + e = q + (e + 1) by ring]
    simp only [right_val q (e + 1) hn]
    symm; refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : i = q + (e + 1)
    · subst h; simp only [ce]; rw [dif_neg (by omega)]; simp
    · rw [if_neg h, mul_zero]

lemma dy_sq (hn : 0 < n) (x) (e : ℕ) (he : e < n) : (yy q n x (e + 1) - yy q n x e) ^ 2 ≤ en (q + 1) n x e := by
  rw [yy_next q n hn x e he, yy, if_pos he]
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := kn (q + 1) n (q + 1 + e)) (b := kn (q + 1) n (q + 1 + e + 1))
    (f := fun y => (pc (q + 1) n x e).eval y) (fun y _ => (pc (q + 1) n x e).hasDerivAt y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← h1]
  have := cs_int (kn_lt (q + 1) n e he) (fun y => (derivative (pc (q + 1) n x e)).eval y) (by fun_prop)
  rwa [kn_diff _ _ _ he] at this
end

/-- coefficients are close to grid values, controlled by the energy -/
lemma coef_near (q : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 2 ≤ n → ∀ x : Fin (n + (q + 1) - 2) → ℝ, ∀ e < n,
    ∀ i, i ≤ q + 1 + e → e ≤ i → (ce x i - yy q n x e) ^ 2 ≤ K * en (q + 1) n x e := by
  obtain ⟨K, hK, H⟩ := stab q
  refine ⟨(2 * (q + 1)) ^ 2 * K, by positivity, fun n hn x e he i h1 h2 => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have mono := kn_mono (q + 1) n
  have lt := kn_lt (q + 1) n e he
  have hE := en_nonneg (q + 1) n x e he
  have wid : ∀ i m, kn (q + 1) n (i + m) - kn (q + 1) n i ≤ m * (1 / n) := by
    intro i m; induction m with
    | zero => simp
    | succ m ihm => have := kn_step (q + 1) n (i + m); push_cast; rw [← add_assoc]; linarith
  have dif : ∀ i, 1 ≤ i → i ≤ q + 1 + e → q + 1 + e + 1 ≤ i + (q + 1) → |ce x i - ce x (i - 1)| ≤ √(K * en (q + 1) n x e) := by
    intro i a1 a2 a3
    refine Real.abs_le_sqrt ?_
    have c1 := H (kn (q + 1) n) (q + 1 + e) (dd (kn (q + 1) n) q (ce x)) mono lt (by omega)
      (fun i => (kn_step _ _ i).trans (kn_diff _ _ _ he).ge) i a2 (by omega)
    rw [← S_deriv mono (by omega)] at c1
    have w := wid i (q + 1)
    have w0 : 0 < kn (q + 1) n (i + q + 1) - kn (q + 1) n i := by
      have := mono a2; have := mono (by omega : q + 1 + e + 1 ≤ i + q + 1); linarith
    have : ce x i - ce x (i - 1) = dd (kn (q + 1) n) q (ce x) i * ((kn (q + 1) n (i + q + 1) - kn (q + 1) n i) / (q + 1)) := by
      unfold dd; field_simp
    have w2 : (kn (q + 1) n (i + q + 1) - kn (q + 1) n i) / (q + 1) ≤ 1 / n := by
      rw [div_le_iff₀ (by positivity)]; push_cast at w; rw [← add_assoc] at w; linarith
    rw [this, mul_pow, en_ms _ _ _ _ he]
    calc _ ≤ (K * ms (kn (q + 1) n (q + 1 + e)) (kn (q + 1) n (q + 1 + e + 1)) (derivative (pc (q + 1) n x e))) * (1 / n) ^ 2 :=
          mul_le_mul c1 (pow_le_pow_left₀ (by positivity) w2 2) (by positivity) ((sq_nonneg _).trans c1)
      _ = _ := by ring
  have ch := chain (ce x) _ (q + 1 + e) (q + 1) dif
  set r := √(K * en (q + 1) n x e)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have near : ∀ i, i ≤ q + 1 + e → q + 1 + e ≤ i + (q + 1) → |ce x i - ce x (q + 1 + e)| ≤ (q + 1) * r := by
    intro i a1 a2
    have := ch (q + 1 + e - i) (by omega) (by omega)
    rw [show q + 1 + e - (q + 1 + e - i) = i by omega] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hr)
    exact_mod_cast (by omega : q + 1 + e - i ≤ q + 1)
  have s1 := S_near mono lt (by omega : q + 1 ≤ q + 1 + e) (ce x) _ _ near le_rfl lt.le
  have s2 := near i h1 (by omega)
  have : yy q n x e = (S (kn (q + 1) n) (q + 1 + e) (q + 1) (ce x)).eval (kn (q + 1) n (q + 1 + e)) := by rw [yy, if_pos he]; rfl
  rw [← this] at s1
  have s3 : |ce x i - yy q n x e| ≤ 2 * (q + 1) * r := by
    rw [abs_le] at *; constructor <;> linarith [s1.1, s1.2, s2.1, s2.2]
  calc _ = |ce x i - yy q n x e| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * (q + 1) * r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) s3 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hK hE)]; ring

lemma norm_cmp (q : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 2 ≤ n → ∀ x : Fin (n + (q + 1) - 2) → ℝ, ∀ ε : ℝ, 0 < ε →
    x ⬝ᵥ x ≤ (1 + ε) * ∑ e ∈ range n, yy q n x e ^ 2 + K * (1 + 1 / ε) * (x ⬝ᵥ stiff (q + 1) n *ᵥ x) := by
  obtain ⟨K, hK, H⟩ := coef_near q
  refine ⟨K * (q + 2), by positivity, fun n hn x ε hε => ?_⟩
  have hE : ∀ e ∈ range n, 0 ≤ en (q + 1) n x e := fun e he => en_nonneg _ _ _ _ (Finset.mem_range.1 he)
  rw [quad (q + 1) n hn, ce_sq, show n + (q + 1) - 2 + 2 = (q + 1) + n by omega, Finset.sum_range_add]
  set Q := ∑ e ∈ range n, en (q + 1) n x e
  have hQ : 0 ≤ Q := Finset.sum_nonneg hE
  have h1 : ∑ i ∈ range (q + 1), ce x i ^ 2 ≤ (q + 1) * (K * Q) := by
    calc _ ≤ ∑ i ∈ range (q + 1), K * Q := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := H n hn x 0 (by omega) i (by have := Finset.mem_range.1 hi; omega) (Nat.zero_le _)
          rw [yy_zero q n (by omega), sub_zero] at this
          exact this.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum hE (Finset.mem_range.2 (by omega))) hK)
      _ = _ := by simp
  have h2 : ∑ e ∈ range n, ce x (q + 1 + e) ^ 2 ≤ (1 + ε) * ∑ e ∈ range n, yy q n x e ^ 2 + (1 + 1 / ε) * (K * Q) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have := H n hn x e (Finset.mem_range.1 he) (q + 1 + e) le_rfl (by omega)
    have h3 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 + 1 / ε)
    refine le_trans ?_ (add_le_add_right h3 _)
    generalize ce x (q + 1 + e) = c; generalize yy q n x e = y
    have : (1 + ε) * y ^ 2 + (1 + 1 / ε) * (c - y) ^ 2 - c ^ 2 = (ε * y - (c - y)) ^ 2 / ε := by field_simp; ring
    have : 0 ≤ (ε * y - (c - y)) ^ 2 / ε := by positivity
    linarith
  have h4 : 0 < 1 / ε := by positivity
  have h3 : (q + 1) * (K * Q) ≤ (q + 1) * (K * Q) * (1 + 1 / ε) := le_mul_of_one_le_right (by positivity) (by linarith)
  calc _ ≤ _ := add_le_add h1 h2
    _ ≤ (q + 1) * (K * Q) * (1 + 1 / ε) + ((1 + ε) * ∑ e ∈ range n, yy q n x e ^ 2 + (1 + 1 / ε) * (K * Q)) := by linarith
    _ = _ := by ring_nf

/-- grid value as a linear functional -/
def yl (q n e : ℕ) : (Fin (n + (q + 1) - 2) → ℝ) →ₗ[ℝ] ℝ where
  toFun x := yy q n x e
  map_add' x y := by
    have : ∀ i, ce (x + y) i = ce x i + ce y i := by intro i; unfold ce; split_ifs <;> simp
    unfold yy; split_ifs
    · simp only [pc, S, eval_finsetSum, eval_mul, eval_C, this, add_mul, Finset.sum_add_distrib]
    · simp
  map_smul' r x := by
    have : ∀ i, ce (r • x) i = r * ce x i := by intro i; unfold ce; split_ifs <;> simp
    unfold yy; split_ifs
    · simp only [pc, S, eval_finsetSum, eval_mul, eval_C, this, mul_assoc, Finset.mul_sum, smul_eq_mul, RingHom.id_apply]
    · simp

/-- `λ_{j+1}(K_n^[p])`, eigenvalues in increasing order -/
def lam (p n j : ℕ) : ℝ := low (stiff_herm p n) j

lemma lam_nonneg (p n j : ℕ) (hn : 2 ≤ n) (hj : j < n + p - 2) : 0 ≤ lam p n j := by
  obtain ⟨x, h0, -, h⟩ := le_low (stiff_herm p n) j (by simpa using hj) (fun _ => 0)
  have h1 : 0 < x ⬝ᵥ x := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => h0 (dotProduct_self_eq_zero.1 h.symm)
  rw [quad p n hn] at h
  exact nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun e he => en_nonneg _ _ _ _ (Finset.mem_range.1 he)).trans h) h1

theorem lower (q : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n j, j + 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    sg (n - 1) j * (1 - K * (1 + 1 / ε) * lam (q + 1) n j) ≤ (1 + ε) * lam (q + 1) n j := by
  obtain ⟨K, hK, H⟩ := norm_cmp q
  refine ⟨K, hK, fun n j hj ε hε => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨x, h0, hl, h⟩ := le_low (stiff_herm (q + 1) (N + 1)) j (by simp; omega)
    (fun m => ∑ k ∈ range N, sn N m (k + 1) • yl q (N + 1) (k + 1))
  have h1 : 0 < x ⬝ᵥ x := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => h0 (dotProduct_self_eq_zero.1 h.symm)
  change _ ≤ lam (q + 1) (N + 1) j * _ at h
  have hlam := lam_nonneg (q + 1) (N + 1) j (by omega) (by omega)
  set l := lam (q + 1) (N + 1) j
  have hc := H (N + 1) (by omega) x ε hε
  have hp := path_ineq N j (by omega) (yy q (N + 1) x) (yy_zero q _ (by omega) x) (yy_last q _ x) (by
    intro m hm
    have := hl ⟨m, hm⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [← this]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have hp2 : ∑ k ∈ range (N + 1), (yy q (N + 1) x (k + 1) - yy q (N + 1) x k) ^ 2 ≤ x ⬝ᵥ stiff (q + 1) (N + 1) *ᵥ x := by
    rw [quad _ _ (by omega)]
    exact Finset.sum_le_sum fun e he => dy_sq q _ (by omega) x e (Finset.mem_range.1 he)
  rw [Finset.sum_range_succ', yy_zero q _ (by omega)] at hc
  set Y := ∑ k ∈ range N, yy q (N + 1) x (k + 1) ^ 2
  set Q := x ⬝ᵥ stiff (q + 1) (N + 1) *ᵥ x
  have hs : 0 ≤ sg N j := by unfold sg; linarith [Real.cos_le_one ((j + 1) * Real.pi / (N + 1 : ℝ))]
  have hKe : 0 ≤ K * (1 + 1 / ε) := by positivity
  have a1 : x ⬝ᵥ x * (1 - K * (1 + 1 / ε) * l) ≤ (1 + ε) * Y := by
    have := mul_le_mul_of_nonneg_left h hKe
    linarith
  have a2 := mul_le_mul_of_nonneg_left a1 hs
  have a3 : (1 + ε) * (sg N j * Y) ≤ (1 + ε) * (l * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left ((hp.trans hp2).trans h) (by linarith)
  refine le_of_mul_le_mul_right ?_ h1
  linarith

end IGA
end
end

section
open Finset Polynomial MeasureTheory intervalIntegral Matrix Real
noncomputable section
namespace IGA

section trig
variable {j : ℕ} (a : Fin (j + 1) → ℝ)
def w (m : Fin (j + 1)) : ℝ := ((m : ℕ) + 1) * π
def f0 (x : ℝ) : ℝ := ∑ m, a m * sin (w m * x)
def f1 (x : ℝ) : ℝ := ∑ m, a m * (w m * cos (w m * x))
def f2 (x : ℝ) : ℝ := ∑ m, a m * (w m * (w m * -sin (w m * x)))
def A1 : ℝ := ∑ m, |a m|
def Mj (j : ℕ) : ℝ := (j + 1) * π

lemma w_pos (m : Fin (j + 1)) : 0 < w m := by unfold w; positivity
lemma w_le (m : Fin (j + 1)) : w m ≤ Mj j := by
  unfold w Mj
  refine mul_le_mul_of_nonneg_right ?_ pi_pos.le
  exact_mod_cast m.2
lemma Mj_pos (j : ℕ) : 0 < Mj j := by unfold Mj; positivity
lemma A1_nonneg : 0 ≤ A1 a := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma trig_bd (B : ℝ) (g : Fin (j + 1) → ℝ) (h : ∀ m, |g m| ≤ B) : |∑ m, a m * g m| ≤ B * A1 a := by
  unfold A1; rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (h m) (abs_nonneg _)

lemma f0_bd (x : ℝ) : |f0 a x| ≤ 1 * A1 a := trig_bd a 1 _ fun _ => abs_sin_le_one _
lemma f1_bd (x : ℝ) : |f1 a x| ≤ Mj j * A1 a := trig_bd a _ _ fun m => by
  rw [abs_mul, abs_of_pos (w_pos m)]
  exact (mul_le_of_le_one_right (w_pos m).le (abs_cos_le_one _)).trans (w_le m)
lemma f2_bd (x : ℝ) : |f2 a x| ≤ Mj j ^ 2 * A1 a := trig_bd a _ _ fun m => by
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (w_pos m), sq]
  exact mul_le_mul (w_le m) ((mul_le_of_le_one_right (w_pos m).le (abs_sin_le_one _)).trans (w_le m)) (mul_nonneg (w_pos m).le (abs_nonneg _)) (Mj_pos j).le

lemma d0 (x : ℝ) : HasDerivAt (f0 a) (f1 a x) x := by
  unfold f0 f1
  refine HasDerivAt.fun_sum fun m _ => HasDerivAt.const_mul _ ?_
  have := ((hasDerivAt_id x).const_mul (w m)).sin
  simpa [mul_comm] using this
lemma d1 (x : ℝ) : HasDerivAt (f1 a) (f2 a x) x := by
  unfold f1 f2
  refine HasDerivAt.fun_sum fun m _ => HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
  have := ((hasDerivAt_id x).const_mul (w m)).cos
  simpa [mul_comm] using this

lemma mv {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (s : Set ℝ) (hs : Convex ℝ s) (L : ℝ) (hL : ∀ x ∈ s, |g' x| ≤ L)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : |g y - g x| ≤ L * |y - x| :=
  hs.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (hg x).hasDerivWithinAt) hL hx hy

lemma f0_lip (x y : ℝ) : |f0 a y - f0 a x| ≤ Mj j * A1 a * |y - x| :=
  mv (d0 a) Set.univ convex_univ _ (fun x _ => f1_bd a x) trivial trivial

lemma f0_tay (z δ : ℝ) {x y : ℝ} (hx : |x - z| ≤ δ) (hy : |y - z| ≤ δ) :
    |f0 a y - f0 a x - f1 a z * (y - x)| ≤ Mj j ^ 2 * A1 a * δ * |y - x| := by
  have h := mv (g := fun x => f0 a x - f1 a z * x) (g' := fun x => f1 a x - f1 a z)
    (fun x => (d0 a x).sub (by simpa using (hasDerivAt_id x).const_mul (f1 a z))) (Metric.closedBall z δ) (convex_closedBall _ _)
    (Mj j ^ 2 * A1 a * δ) (fun x hx => by
      have h1 := mv (d1 a) Set.univ convex_univ _ (fun x _ => f2_bd a x) (x := z) (y := x) trivial trivial
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (A1_nonneg a)))
      simpa [Real.dist_eq] using hx) (x := x) (y := y) (by simpa [Real.dist_eq] using hx) (by simpa [Real.dist_eq] using hy)
  rwa [show f0 a y - f1 a z * y - (f0 a x - f1 a z * x) = f0 a y - f0 a x - f1 a z * (y - x) by ring] at h

lemma f0_zero : f0 a 0 = 0 := by simp [f0]
lemma f0_one : f0 a 1 = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  have := Real.sin_nat_mul_pi ((m : ℕ) + 1)
  push_cast at this
  simp [w, this]

lemma int_cos (k : ℤ) : ∫ x in (0 : ℝ)..1, cos (k * π * x) = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · have h0 : (k : ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast h) pi_ne_zero
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) h0, integral_cos]
    simp [Real.sin_int_mul_pi]

lemma orth (m l : Fin (j + 1)) : ∫ x in (0 : ℝ)..1, sin (w m * x) * sin (w l * x) = if m = l then 1 / 2 else 0 := by
  have e : ∀ x : ℝ, sin (w m * x) * sin (w l * x) = 1 / 2 * cos (((m : ℤ) - (l : ℤ) : ℤ) * π * x) - 1 / 2 * cos (((m : ℤ) + (l : ℤ) + 2 : ℤ) * π * x) := by
    intro x; push_cast; unfold w
    rw [show ((m : ℕ) - (l : ℕ) : ℝ) * π * x = ((m : ℕ) + 1) * π * x - ((l : ℕ) + 1) * π * x by ring,
      show ((m : ℕ) + (l : ℕ) + 2 : ℝ) * π * x = ((m : ℕ) + 1) * π * x + ((l : ℕ) + 1) * π * x by ring, cos_sub, cos_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_cos, int_cos, if_neg (by omega : ¬ ((m : ℤ) + (l : ℤ) + 2 : ℤ) = 0)]
  by_cases h : m = l
  · subst h; simp
  · rw [if_neg h, if_neg]; · simp
    intro h'; exact h (Fin.ext (by omega))

lemma orth' (m l : Fin (j + 1)) : ∫ x in (0 : ℝ)..1, cos (w m * x) * cos (w l * x) = if m = l then 1 / 2 else 0 := by
  have e : ∀ x : ℝ, cos (w m * x) * cos (w l * x) = 1 / 2 * cos (((m : ℤ) - (l : ℤ) : ℤ) * π * x) + 1 / 2 * cos (((m : ℤ) + (l : ℤ) + 2 : ℤ) * π * x) := by
    intro x; push_cast; unfold w
    rw [show ((m : ℕ) - (l : ℕ) : ℝ) * π * x = ((m : ℕ) + 1) * π * x - ((l : ℕ) + 1) * π * x by ring,
      show ((m : ℕ) + (l : ℕ) + 2 : ℝ) * π * x = ((m : ℕ) + 1) * π * x + ((l : ℕ) + 1) * π * x by ring, cos_sub, cos_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_cos, int_cos, if_neg (by omega : ¬ ((m : ℤ) + (l : ℤ) + 2 : ℤ) = 0)]
  by_cases h : m = l
  · subst h; simp
  · rw [if_neg h, if_neg]; · simp
    intro h'; exact h (Fin.ext (by omega))

lemma pars (b : Fin (j + 1) → ℝ) (g : Fin (j + 1) → ℝ → ℝ) (hg : ∀ m, Continuous (g m))
    (ho : ∀ m l, ∫ x in (0 : ℝ)..1, g m x * g l x = if m = l then 1 / 2 else 0) :
    ∫ x in (0 : ℝ)..1, (∑ m, b m * g m x) ^ 2 = 1 / 2 * ∑ m, b m ^ 2 := by
  have : ∀ x, (∑ m, b m * g m x) ^ 2 = ∑ m, ∑ l, b m * b l * (g m x * g l x) := by
    intro x; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [this]
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, ho]
  simp; ring

lemma pars0 : ∫ x in (0 : ℝ)..1, f0 a x ^ 2 = 1 / 2 * ∑ m, a m ^ 2 :=
  pars a (fun m x => sin (w m * x)) (fun m => by fun_prop) orth

lemma pars1 : ∫ x in (0 : ℝ)..1, f1 a x ^ 2 ≤ Mj j ^ 2 * (1 / 2 * ∑ m, a m ^ 2) := by
  have := pars (fun m => a m * w m) (fun m x => cos (w m * x)) (fun m => by fun_prop) orth'
  have e : ∀ x, f1 a x = ∑ m, a m * w m * cos (w m * x) := fun x => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e, this]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (w_pos m).le (w_le m) 2) (sq_nonneg (a m))
  rw [mul_pow]; linarith

lemma A1_sq : A1 a ^ 2 ≤ (j + 1) * ∑ m, a m ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun m => |a m|)
  simpa [A1] using this
end trig

section
variable (q n : ℕ)

/-- Greville points -/
def gr (i : ℕ) : ℝ := (∑ l ∈ range (q + 1), kn (q + 1) n (i + 1 + l)) / (q + 1)

lemma gr_diff (i : ℕ) (hi : 1 ≤ i) : gr q n i - gr q n (i - 1) = (kn (q + 1) n (i + q + 1) - kn (q + 1) n i) / (q + 1) := by
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  unfold gr
  rw [Nat.add_sub_cancel, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  have := Finset.sum_range_sub (fun l => kn (q + 1) n (i + 1 + l)) (q + 1)
  simp only [add_zero] at this
  rw [show i + 1 + q + 1 = i + 1 + (q + 1) by ring, ← this]
  exact Finset.sum_congr rfl fun l _ => by rw [show i + 1 + 1 + l = i + 1 + (l + 1) by ring]

lemma kn_near (hn : 0 < n) (e m : ℕ) (he : e < n) (h1 : e + 1 ≤ m) (h2 : m ≤ q + 1 + e + (q + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (kn (q + 1) n (q + 1 + e)) (kn (q + 1) n (q + 1 + e + 1))) : |kn (q + 1) n m - x| ≤ (q + 1) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show q + 1 + e + 1 = q + 1 + (e + 1) by ring, kn_in _ _ _ he.le, kn_in _ _ _ he] at hx
  push_cast at hx
  obtain ⟨x1, x2⟩ := hx
  rw [div_le_iff₀ hn0] at x1
  rw [le_div_iff₀ hn0] at x2
  have a1 : min (m - (q + 1)) n ≤ e + (q + 1) := by omega
  have a2 : e + 1 ≤ min (m - (q + 1)) n + (q + 1) := by omega
  have a1' : ((min (m - (q + 1)) n : ℕ) : ℝ) ≤ e + (q + 1) := by exact_mod_cast a1
  have a2' : (e : ℝ) + 1 ≤ (min (m - (q + 1)) n : ℕ) + (q + 1) := by exact_mod_cast a2
  unfold kn
  rw [show ((min (m - (q + 1)) n : ℕ) : ℝ) / n - x = (((min (m - (q + 1)) n : ℕ) : ℝ) - x * n) / n by field_simp, abs_div, abs_of_pos hn0]
  refine div_le_div_of_nonneg_right ?_ hn0.le
  rw [abs_le]; constructor <;> linarith

lemma gr_near (hn : 0 < n) (e i : ℕ) (he : e < n) (h1 : e ≤ i) (h2 : i ≤ q + 1 + e) {x : ℝ}
    (hx : x ∈ Set.Icc (kn (q + 1) n (q + 1 + e)) (kn (q + 1) n (q + 1 + e + 1))) : |gr q n i - x| ≤ (q + 1) / n := by
  have hq : (0 : ℝ) < q + 1 := by positivity
  have : gr q n i - x = (∑ l ∈ range (q + 1), (kn (q + 1) n (i + 1 + l) - x)) / (q + 1) := by
    unfold gr; rw [Finset.sum_sub_distrib]; simp; field_simp
  rw [this, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  calc _ ≤ ∑ l ∈ range (q + 1), ((q : ℝ) + 1) / n := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun l hl => kn_near q n hn e _ he (by omega) (by have := Finset.mem_range.1 hl; omega) hx)
    _ = _ := by simp; ring

lemma gr_zero : gr q n 0 = 0 := by
  unfold gr
  rw [Finset.sum_eq_zero, zero_div]
  intro l hl; have := Finset.mem_range.1 hl
  unfold kn; rw [show min (0 + 1 + l - (q + 1)) n = 0 by omega]; simp

lemma gr_last (hn : 0 < n) : gr q n (n + q) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold gr
  have : ∀ l ∈ range (q + 1), kn (q + 1) n (n + q + 1 + l) = 1 := by
    intro l _; unfold kn; rw [show min (n + q + 1 + l - (q + 1)) n = n by omega, div_self hn']
  rw [Finset.sum_congr rfl this]
  have : (q : ℝ) + 1 ≠ 0 := by positivity
  simp [this]

/-- trial map: sample at the Greville points -/
def tr (j : ℕ) : (Fin (j + 1) → ℝ) →ₗ[ℝ] (Fin (n + (q + 1) - 2) → ℝ) where
  toFun a i := f0 a (gr q n (i + 1))
  map_add' a b := by ext i; simp [f0, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by ext i; simp [f0, Finset.mul_sum, mul_assoc]

lemma ce_tr (hn : 2 ≤ n) (j : ℕ) (a : Fin (j + 1) → ℝ) (i : ℕ) (hi : i < n + q + 1) : ce (tr q n j a) i = f0 a (gr q n i) := by
  unfold ce
  split_ifs with h
  · simp only [tr, LinearMap.coe_mk, AddHom.coe_mk]; rw [show i - 1 + 1 = i by omega]
  · by_cases h0 : i = 0
    · subst h0; rw [gr_zero, f0_zero]
    · rw [show i = n + q by omega, gr_last q n (by omega), f0_one]

lemma tr_en (hn : 2 ≤ n) (j : ℕ) (a : Fin (j + 1) → ℝ) (e : ℕ) (he : e < n) {x : ℝ}
    (hx : x ∈ Set.Icc (kn (q + 1) n (q + 1 + e)) (kn (q + 1) n (q + 1 + e + 1))) :
    |(derivative (pc (q + 1) n (tr q n j a) e)).eval x - f1 a x| ≤ Mj j ^ 2 * A1 a * ((q + 1) / n) := by
  have mono := kn_mono (q + 1) n
  have lt := kn_lt (q + 1) n e he
  rw [pc, S_deriv mono (by omega)]
  refine S_near mono lt (by omega) _ _ _ (fun i h1 h2 => ?_) hx.1 hx.2
  have w0 : 0 < kn (q + 1) n (i + q + 1) - kn (q + 1) n i := by
    have := mono h1; have := mono (by omega : q + 1 + e + 1 ≤ i + q + 1); linarith
  have hd := gr_diff q n i (by omega)
  have ht := f0_tay a x _ (gr_near q n (by omega) e (i - 1) he (by omega) (by omega) hx) (gr_near q n (by omega) e i he (by omega) (by omega) hx)
  have hpos : 0 < gr q n i - gr q n (i - 1) := by rw [hd]; positivity
  rw [← ce_tr q n hn j a i (by omega), ← ce_tr q n hn j a (i - 1) (by omega), abs_of_pos hpos] at ht
  have : dd (kn (q + 1) n) q (ce (tr q n j a)) i - f1 a x =
      (ce (tr q n j a) i - ce (tr q n j a) (i - 1) - f1 a x * (gr q n i - gr q n (i - 1))) / (gr q n i - gr q n (i - 1)) := by
    rw [hd]; unfold dd; field_simp
  rw [this, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact ht

lemma sum_int (g : ℝ → ℝ) (hg : Continuous g) (hn : 0 < n) :
    ∑ e ∈ range n, ∫ x in (kn (q + 1) n (q + 1 + e))..(kn (q + 1) n (q + 1 + e + 1)), g x = ∫ x in (0 : ℝ)..1, g x := by
  have := intervalIntegral.sum_integral_adjacent_intervals (n := n) (μ := volume) (f := g) (a := fun e => kn (q + 1) n (q + 1 + e))
    (fun e _ => hg.intervalIntegrable _ _)
  have h1 : kn (q + 1) n (q + 1 + n) = 1 := by rw [kn_in _ n n le_rfl]; field_simp
  rw [h1, show kn (q + 1) n (q + 1 + 0) = 0 by simp [kn]] at this
  exact this

lemma f0c {j} (a : Fin (j + 1) → ℝ) : Continuous (f0 a) := by unfold f0; fun_prop
lemma f1c {j} (a : Fin (j + 1) → ℝ) : Continuous (f1 a) := by unfold f1; fun_prop

lemma tr_quad (hn : 2 ≤ n) (j : ℕ) (a : Fin (j + 1) → ℝ) :
    n * (tr q n j a ⬝ᵥ stiff (q + 1) n *ᵥ tr q n j a) ≤ (∫ x in (0 : ℝ)..1, f1 a x ^ 2) +
      (2 * Mj j ^ 3 * (q + 1) + Mj j ^ 4 * (q + 1) ^ 2) * A1 a ^ 2 / n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  set c := (2 * Mj j ^ 3 * (q + 1) + Mj j ^ 4 * (q + 1) ^ 2) * A1 a ^ 2 / n
  rw [quad _ _ hn, Finset.mul_sum]
  have h1 : ∀ e ∈ range n, n * en (q + 1) n (tr q n j a) e ≤ ∫ x in (kn (q + 1) n (q + 1 + e))..(kn (q + 1) n (q + 1 + e + 1)), (f1 a x ^ 2 + c) := by
    intro e he
    have he := Finset.mem_range.1 he
    unfold en
    rw [← mul_assoc, mul_one_div_cancel hn0.ne', one_mul]
    refine intervalIntegral.integral_mono_on (kn_lt _ _ _ he).le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (((f1c a).pow 2 |>.add continuous_const).intervalIntegrable _ _) fun x hx => ?_
    have t1 := tr_en q n hn j a e he hx
    have t2 := f1_bd a x
    generalize (derivative (pc (q + 1) n (tr q n j a) e)).eval x = s at *
    generalize f1 a x = y at *
    have hA := A1_nonneg a
    have hM := (Mj_pos j).le
    have hη : 0 ≤ Mj j ^ 2 * A1 a * ((q + 1) / n) := by positivity
    have t3 : s ^ 2 = y ^ 2 + 2 * (y * (s - y)) + (s - y) ^ 2 := by ring
    have t4 : y * (s - y) ≤ Mj j * A1 a * (Mj j ^ 2 * A1 a * ((q + 1) / n)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul t2 t1 (abs_nonneg _) (by positivity)
    have t5 : (s - y) ^ 2 ≤ (Mj j ^ 2 * A1 a * ((q + 1) / n)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) t1 2
    have t6 : (Mj j ^ 2 * A1 a * ((q + 1) / n)) ^ 2 ≤ Mj j ^ 4 * (q + 1) ^ 2 * A1 a ^ 2 / n := by
      rw [show (Mj j ^ 2 * A1 a * ((q + 1) / n)) ^ 2 = Mj j ^ 4 * (q + 1) ^ 2 * A1 a ^ 2 / (n * n) by field_simp]
      exact div_le_div_of_nonneg_left (by positivity) hn0 (by nlinarith)
    have t7 : c = 2 * (Mj j * A1 a * (Mj j ^ 2 * A1 a * ((q + 1) / n))) + Mj j ^ 4 * (q + 1) ^ 2 * A1 a ^ 2 / n := by
      simp only [c]; ring
    rw [t3, t7]; linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [sum_int q n (fun x => f1 a x ^ 2 + c) ((f1c a).pow 2 |>.add continuous_const) (by omega),
    intervalIntegral.integral_add (f := fun x => f1 a x ^ 2) (((f1c a).pow 2).intervalIntegrable _ _) (by simp)]
  simp

lemma tr_norm (hn : 2 ≤ n) (j : ℕ) (a : Fin (j + 1) → ℝ) :
    ∫ x in (0 : ℝ)..1, f0 a x ^ 2 ≤ (tr q n j a ⬝ᵥ tr q n j a) / n + 2 * Mj j * (q + 1) * A1 a ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set c := 2 * Mj j * (q + 1) * A1 a ^ 2 / n
  set x := tr q n j a with hxd
  have h1 : ∀ e ∈ range n, ∫ y in (kn (q + 1) n (q + 1 + e))..(kn (q + 1) n (q + 1 + e + 1)), f0 a y ^ 2 ≤ (ce x (q + 1 + e) ^ 2 + c) / n := by
    intro e he
    have he := Finset.mem_range.1 he
    have : (ce x (q + 1 + e) ^ 2 + c) / n = ∫ y in (kn (q + 1) n (q + 1 + e))..(kn (q + 1) n (q + 1 + e + 1)), (ce x (q + 1 + e) ^ 2 + c) := by
      rw [intervalIntegral.integral_const, kn_diff _ _ _ he, smul_eq_mul]; ring
    rw [this]
    refine intervalIntegral.integral_mono_on (kn_lt _ _ _ he).le (((f0c a).pow 2).intervalIntegrable _ _) (by simp) fun y hy => ?_
    rw [hxd, ce_tr q n hn j a _ (by omega)]
    have t1 := f0_lip a (gr q n (q + 1 + e)) y
    have t2 := gr_near q n (by omega) e (q + 1 + e) he (by omega) le_rfl hy
    rw [abs_sub_comm] at t2
    have hA := A1_nonneg a
    have hM := (Mj_pos j).le
    have t3 := t1.trans (mul_le_mul_of_nonneg_left t2 (by positivity))
    have t4 := f0_bd a y
    have t5 := f0_bd a (gr q n (q + 1 + e))
    generalize f0 a y = u at *
    generalize f0 a (gr q n (q + 1 + e)) = v at *
    have t6 : |u + v| ≤ 2 * A1 a := (abs_add_le _ _).trans (by linarith)
    have t7 : (u - v) * (u + v) ≤ Mj j * A1 a * ((q + 1) / n) * (2 * A1 a) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul t3 t6 (abs_nonneg _) (by positivity)
    have t8 : c = Mj j * A1 a * ((q + 1) / n) * (2 * A1 a) := by simp only [c]; ring
    rw [t8]; linarith
  rw [← sum_int q n (fun x => f0 a x ^ 2) ((f0c a).pow 2) (by omega)]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, ce_sq, show n + (q + 1) - 2 + 2 = (q + 1) + n by omega, Finset.sum_range_add]
  have : 0 ≤ ∑ i ∈ range (q + 1), ce x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (∑ e ∈ range n, ce x (q + 1 + e) ^ 2 + ∑ e ∈ range n, c) / n = (∑ e ∈ range n, ce x (q + 1 + e) ^ 2) / n + c := by
    simp; field_simp
  rw [h2]
  have := div_le_div_of_nonneg_right (by linarith : ∑ e ∈ range n, ce x (q + 1 + e) ^ 2 ≤ ∑ i ∈ range (q + 1), ce x i ^ 2 + ∑ e ∈ range n, ce x (q + 1 + e) ^ 2) hn0.le
  linarith
end

theorem upper (q j : ℕ) : ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ n, j + 2 ≤ n →
    (n : ℝ) ^ 2 * lam (q + 1) n j * (1 - C2 / n) ≤ Mj j ^ 2 + C1 / n := by
  have hM := Mj_pos j
  refine ⟨2 * ((2 * Mj j ^ 3 * (q + 1) + Mj j ^ 4 * (q + 1) ^ 2) * (j + 1)), 2 * (2 * Mj j * (q + 1) * (j + 1)), by positivity, by positivity, fun n hj => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨a, h0, h⟩ := low_le (stiff_herm (q + 1) n) j (by simp; omega) (tr q n j)
  change lam (q + 1) n j * _ ≤ _ at h
  have hl := lam_nonneg (q + 1) n j (by omega) (by omega)
  have b1 := tr_quad q n (by omega) j a
  have b2 := tr_norm q n (by omega) j a
  have b3 := pars1 a
  rw [pars0] at b2
  have b4 := A1_sq a
  have hs : 0 < ∑ m, a m ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h => h0 ?_
    ext m
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h.symm m (Finset.mem_univ m)
    simpa using this
  set s := ∑ m, a m ^ 2
  set N := tr q n j a ⬝ᵥ tr q n j a
  set Q := tr q n j a ⬝ᵥ stiff (q + 1) n *ᵥ tr q n j a
  set l := lam (q + 1) n j
  set c1 := (2 * Mj j ^ 3 * (q + 1) + Mj j ^ 4 * (q + 1) ^ 2) with hc1
  set c2 := 2 * Mj j * (q + 1) with hc2
  have p1 : 0 ≤ c1 := by positivity
  have p2 : 0 ≤ c2 := by positivity
  have e1 : c1 * A1 a ^ 2 / n ≤ c1 * ((j + 1) * s) / n := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b4 p1) hn0.le
  have e2 : c2 * A1 a ^ 2 / n ≤ c2 * ((j + 1) * s) / n := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b4 p2) hn0.le
  have g1 : n * Q ≤ Mj j ^ 2 * (1 / 2 * s) + c1 * ((j + 1) * s) / n := by linarith
  have g2 : (n : ℝ) * (1 / 2 * s - c2 * ((j + 1) * s) / n) ≤ N := by
    have : 1 / 2 * s - c2 * ((j + 1) * s) / n ≤ N / n := by linarith
    rw [le_div_iff₀ hn0] at this; linarith
  have g3 : n * (l * (n * (1 / 2 * s - c2 * ((j + 1) * s) / n))) ≤ Mj j ^ 2 * (1 / 2 * s) + c1 * ((j + 1) * s) / n :=
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left g2 hl).trans h) hn0.le).trans g1
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 1 / 2 * s)
  calc _ = n * (l * (n * (1 / 2 * s - c2 * ((j + 1) * s) / n))) := by field_simp
    _ ≤ _ := g3
    _ = _ := by field_simp

end IGA
end
end

section
open Finset Filter Topology Real
noncomputable section
namespace IGA

lemma sg_tendsto (j : ℕ) : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * sg (n - 1) j) atTop (𝓝 (Mj j ^ 2)) := by
  have h1 : Tendsto (fun n : ℕ => Mj j / 2 / (n : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have := Mj_pos j
    exact (by positivity : Mj j / 2 / (n : ℝ) ≠ 0)
  have h2 : Tendsto (fun x : ℝ => x⁻¹ * sin x) (𝓝[≠] 0) (𝓝 1) := by
    have := hasDerivAt_iff_tendsto_slope_zero.1 (Real.hasDerivAt_sin 0)
    simpa using this
  have h3 := ((h2.comp h1).pow 2).const_mul (Mj j ^ 2)
  rw [one_pow, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := Mj_pos j
  have e : ((j : ℝ) + 1) * π / (((n - 1 : ℕ) : ℝ) + 1) = 2 * (Mj j / 2 / n) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; unfold Mj; push_cast; rw [sub_add_cancel]; ring
  simp only [Function.comp, sg]
  rw [e, cos_two_mul, ← sin_sq_add_cos_sq (Mj j / 2 / (n : ℝ))]
  have c := sin_sq_add_cos_sq (Mj j / 2 / (n : ℝ))
  rw [show 2 - 2 * (2 * cos (Mj j / 2 / (n : ℝ)) ^ 2 - (sin (Mj j / 2 / (n : ℝ)) ^ 2 + cos (Mj j / 2 / (n : ℝ)) ^ 2)) = 4 * sin (Mj j / 2 / (n : ℝ)) ^ 2 by linarith]
  field_simp; ring

theorem main' (q j : ℕ) : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * lam (q + 1) n j) atTop (𝓝 (Mj j ^ 2)) := by
  obtain ⟨C1, C2, h1, h2, U⟩ := upper q j
  obtain ⟨K, hK, L⟩ := lower q
  have z : ∀ c : ℝ, Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) := fun c => tendsto_const_div_atTop_nhds_zero_nat c
  have d1 : Tendsto (fun n : ℕ => 1 - C2 / (n : ℝ)) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (z C2)
  have hu : Tendsto (fun n : ℕ => (Mj j ^ 2 + C1 / n) / (1 - C2 / n)) atTop (𝓝 (Mj j ^ 2)) := by
    have := (tendsto_const_nhds (x := Mj j ^ 2) |>.add (z C1)).div d1 one_ne_zero
    rw [add_zero, div_one] at this
    exact this
  have ub : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * lam (q + 1) n j ≤ (Mj j ^ 2 + C1 / n) / (1 - C2 / n) := by
    filter_upwards [eventually_ge_atTop (j + 2), d1.eventually (lt_mem_nhds zero_lt_one)] with n hn hp
    rw [le_div_iff₀ hp]; exact U n hn
  have lz : Tendsto (fun n : ℕ => lam (q + 1) n j) atTop (𝓝 0) := by
    have z2 : Tendsto (fun n : ℕ => (Mj j ^ 2 + C1 / n) / (1 - C2 / n) * (1 / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using hu.mul ((z 1).pow 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z2 ?_ ?_
    · filter_upwards [eventually_ge_atTop (j + 2)] with n hn
      exact lam_nonneg _ n j (by omega) (by omega)
    · filter_upwards [ub, eventually_gt_atTop 0] with n hn h0
      have h0 : (0 : ℝ) < n := by exact_mod_cast h0
      have := mul_le_mul_of_nonneg_right hn (sq_nonneg (1 / (n : ℝ)))
      calc _ = (n : ℝ) ^ 2 * lam (q + 1) n j * (1 / n) ^ 2 := by field_simp
        _ ≤ _ := this
  have hM : 0 < Mj j ^ 2 := pow_pos (Mj_pos j) 2
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨ε, hε, hbε⟩ : ∃ ε : ℝ, 0 < ε ∧ b < Mj j ^ 2 / (1 + ε) := by
      have : Tendsto (fun ε : ℝ => Mj j ^ 2 / (1 + ε)) (𝓝[>] 0) (𝓝 (Mj j ^ 2)) := by
        have : ContinuousAt (fun ε : ℝ => Mj j ^ 2 / (1 + ε)) 0 := by fun_prop (disch := norm_num)
        have := this.tendsto
        simp only [add_zero, div_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨ε, h3, h4⟩ := ((this.eventually (lt_mem_nhds hb)).and self_mem_nhdsWithin).exists
      exact ⟨ε, h4, h3⟩
    have ll : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * sg (n - 1) j * (1 - K * (1 + 1 / ε) * lam (q + 1) n j) / (1 + ε)) atTop (𝓝 (Mj j ^ 2 / (1 + ε))) := by
      have := ((sg_tendsto j).mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (lz.const_mul (K * (1 + 1 / ε))))).div_const (1 + ε)
      simpa using this
    filter_upwards [ll.eventually (lt_mem_nhds hbε), eventually_ge_atTop (j + 2)] with n hn hj
    refine hn.trans_le ?_
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (L n j hj ε hε) (sq_nonneg (n : ℝ))
    linarith
  · filter_upwards [ub, hu.eventually (gt_mem_nhds hb)] with n h3 h4
    exact h3.trans_lt h4

/-- **Conjecture 1 of Garoni, Manni, Pelosi, Serra-Capizzano and Speleers (2014).** For every degree
`p ≥ 1` and every fixed `j ≥ 1`, `n² λ_j(K_n^[p]) → j² π²`, where `λ_j` is the `j`-th smallest eigenvalue. -/
theorem conjecture1 (p j : ℕ) (hp : 1 ≤ p) (hj : 1 ≤ j) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * low (stiff_herm p n) (j - 1)) atTop (𝓝 ((j : ℝ) ^ 2 * π ^ 2)) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have := main' q i
  rw [Mj, mul_pow] at this
  push_cast
  exact this

end IGA
end
end

#print axioms IGA.conjecture1