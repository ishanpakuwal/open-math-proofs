import CY.Series

open PowerSeries Finset

namespace CY

lemma x_ne_zero : (x : S) ≠ 0 := PowerSeries.X_ne_zero

/-- the prefactor has weight `≥ -1`: every monomial `y^k x^i` of `P` has `i + 1 ≥ 2k`. -/
lemma P_weight (k : ℕ) : x ^ (2 * k) ∣ x * coeff k P := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp
    · rw [coeff_P_one]; exact ⟨-x, by ring⟩
  · rw [coeff_P k hk]
    refine ⟨(-1) ^ k * (x - 1), ?_⟩
    have : 2 * k = (2 * k - 1) + 1 := by omega
    rw [this, Nat.add_sub_cancel]; ring

/-- `P · F` has every monomial `y^k x^i` with `i ≥ 2k` when `F ∈ T`. -/
lemma PT_dvd {F : R} (hF : T F) (k : ℕ) : x ^ (2 * k) ∣ coeff k (P * F) := by
  have h : x ^ (2 * k + 1) ∣ x * coeff k (P * F) := by
    rw [coeff_mul, Finset.mul_sum]
    refine Finset.dvd_sum fun p hp => ?_
    have := mem_antidiagonal.mp hp
    rw [show 2 * k + 1 = 2 * p.1 + (2 * p.2 + 1) by omega, pow_add, ← mul_assoc]
    exact mul_dvd_mul (P_weight _) (hF _)
  rw [pow_succ'] at h
  exact (mul_dvd_mul_iff_left x_ne_zero).1 h

/-- `g_k = [y^k] (P · E)` -/
noncomputable def g (E : R) (k : ℕ) : S := coeff k (P * E)

lemma g_split (E : R) (k : ℕ) : g E k = coeff k P + coeff k (P * (E - 1)) := by
  unfold g; rw [mul_sub, mul_one, map_sub]; ring

lemma g_one_dvd {E : R} (hE : OneT E) : x ^ 2 ∣ g E 1 := by
  rw [g_split, coeff_P_one]
  exact dvd_add ⟨-1, by ring⟩ (by simpa using PT_dvd hE 1)

/-- for `k ≥ 2`, `g_k = x^{2k-1} · u` with `u(0) = (-1)^{k-1}` -/
lemma g_form {E : R} (hE : OneT E) (k : ℕ) (hk : 2 ≤ k) :
    ∃ u : S, g E k = x ^ (2 * k - 1) * u ∧ constantCoeff u = -(-1) ^ k := by
  obtain ⟨w, hw⟩ := PT_dvd hE k
  refine ⟨(-1) ^ k * (x - 1) + x * w, ?_, ?_⟩
  · rw [g_split, coeff_P k hk, hw]
    have : 2 * k = (2 * k - 1) + 1 := by omega
    rw [this, Nat.add_sub_cancel]; ring
  · simp

lemma g_dvd {E : R} (hE : OneT E) (k : ℕ) (hk : 1 ≤ k) : x ^ (2 * k - 1) ∣ g E k := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    exact (pow_dvd_pow x (by norm_num)).trans (g_one_dvd hE)
  · obtain ⟨u, hu, -⟩ := g_form hE k h
    exact ⟨u, hu⟩

/-- `c_r = L(0) · (g_0 + … + g_r)`, as a power series in `x = 1/q` -/
noncomputable def c (L0 : S) (E : R) (r : ℕ) : S := L0 * ∑ k ∈ range (r + 1), g E k

/-- **Stabilisation.** The coefficient of `x^d` in `c_r` is the same for all `r ≥ ⌈d/2⌉`
(i.e. all `r` with `d ≤ 2r`). -/
theorem stabilisation {E : R} (hE : OneT E) (L0 : S) {d r r' : ℕ} (hd : d ≤ 2 * r)
    (hr : r ≤ r') : coeff d (c L0 E r') = coeff d (c L0 E r) := by
  induction r', hr using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    have e : c L0 E (n + 1) = c L0 E n + L0 * g E (n + 1) := by
      unfold c; rw [Finset.sum_range_succ _ (n + 1), mul_add]
    rw [e, map_add, add_eq_left]
    have hdv : x ^ (2 * r + 1) ∣ L0 * g E (n + 1) :=
      Dvd.dvd.mul_left ((pow_dvd_pow x (by omega)).trans (g_dvd hE (n + 1) (by omega))) _
    exact X_pow_dvd_iff.1 hdv d (by omega)

/-- **Sharpness for odd `d ≥ 3`.** If `L(0)` has constant term `1`, the coefficient of
`x^{2k-1}` changes between `r = k - 1` and `r = k`. -/
theorem not_stable_before {E : R} (hE : OneT E) (L0 : S) (hL : constantCoeff L0 = 1)
    (k : ℕ) (hk : 2 ≤ k) :
    coeff (2 * k - 1) (c L0 E k) - coeff (2 * k - 1) (c L0 E (k - 1)) = -(-1) ^ k := by
  obtain ⟨u, hu, hu0⟩ := g_form hE k hk
  have e : c L0 E k = c L0 E (k - 1) + L0 * g E k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    unfold c
    rw [Finset.sum_range_succ _ (j + 1), mul_add]
  rw [e, map_add, add_sub_cancel_left, hu, mul_left_comm, coeff_X_pow_mul', if_pos le_rfl,
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul, hL, hu0, one_mul]

lemma stable_value_ne {E : R} (hE : OneT E) (L0 : S) (hL : constantCoeff L0 = 1)
    (k : ℕ) (hk : 2 ≤ k) :
    coeff (2 * k - 1) (c L0 E k) ≠ coeff (2 * k - 1) (c L0 E (k - 1)) := by
  intro h
  have := not_stable_before hE L0 hL k hk
  rw [h, sub_self] at this
  rcases neg_one_pow_eq_or ℚ k with h1 | h1 <;> rw [h1] at this <;> norm_num at this

/-! ## Headline statement, for the block product `E = ∏_{1≤d≤D} block_d` -/

/-- For every choice of block coefficients `β`, every truncation `D, N` and every `L(0)`:
the `x^d` coefficient of `c_r = [y^r] L(0) P E / (1-y)` is independent of `r ≥ ⌈d/2⌉`, and for
odd `d = 2k-1 ≥ 3` it is not yet fixed at `r = k - 1` when `L(0) ≡ 1 mod x`. -/
theorem main (β : ℕ → ℕ → S) (D N : ℕ) (L0 : S) :
    (∀ d r r', d ≤ 2 * r → r ≤ r' →
      coeff d (c L0 (E β D N) r') = coeff d (c L0 (E β D N) r)) ∧
    (constantCoeff L0 = 1 → ∀ k, 2 ≤ k →
      coeff (2 * k - 1) (c L0 (E β D N) k) ≠ coeff (2 * k - 1) (c L0 (E β D N) (k - 1))) :=
  ⟨fun _ _ _ hd hr => stabilisation (OneT_E β D N) L0 hd hr,
   fun hL k hk => stable_value_ne (OneT_E β D N) L0 hL k hk⟩

end CY
