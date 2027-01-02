import CY.Main

/-!
# The infinite product, and the algebraic identities behind the factorisation

* `Einf β` is the coefficientwise limit of the finite products `E β D N`; the `y^K`
  coefficient of `E β D N` is the same for all `D, N ≥ K` (`coeff_E_stable`).
* `main_inf`: the stabilisation and sharpness statements for `Einf β`.
* `factor_identity`: the rational-function identity of steps 4–5 of the write-up,
  `1/((1-a)(1-sa)) - a = (1/(1-a) - a) · (1 - s²a⁴)(1 + a·V') / ((1-sa)(1-sa²))`.
* `Dinv_mul`, `Q_mul`, `P_mul`: the series used are the stated inverses.
* `block_eq_pow`: for a natural number `M`, `(1 + x^d V'_d)^M` is the block with
  `β_n = binom(M, n+1) x^{d(n+1)}`.
-/

open PowerSeries Finset

namespace CY

/-! ## `y`-adic bookkeeping -/

lemma y_pow_dvd_Vp (d : ℕ) : y ^ d ∣ Vp d := by
  unfold Vp
  refine Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _
  refine dvd_add (dvd_neg.2 (Dvd.dvd.mul_right dvd_rfl _)) (Dvd.dvd.mul_right ?_ _)
  exact pow_dvd_pow _ (by omega)

lemma y_pow_dvd_block_sub_one (d : ℕ) (β : ℕ → S) (N : ℕ) : y ^ d ∣ block d β N - 1 := by
  unfold block
  rw [add_sub_cancel_left]
  refine Finset.dvd_sum fun n _ => Dvd.dvd.mul_left ?_ _
  exact (y_pow_dvd_Vp d).trans (dvd_pow_self _ (by omega))

lemma block_trunc (d : ℕ) (hd : 1 ≤ d) (β : ℕ → S) {N N' : ℕ} (h : N ≤ N') :
    y ^ (N + 1) ∣ block d β N' - block d β N := by
  have e : block d β N' - block d β N = ∑ n ∈ Ico N N', C (β n) * Vp d ^ (n + 1) := by
    unfold block
    rw [← Finset.sum_range_add_sum_Ico _ h]
    ring
  rw [e]
  refine Finset.dvd_sum fun n hn => Dvd.dvd.mul_left ?_ _
  have hn : N ≤ n := (Finset.mem_Ico.1 hn).1
  have h1 : N + 1 ≤ d * (n + 1) := by
    have : n + 1 ≤ d * (n + 1) := Nat.le_mul_of_pos_left (n + 1) (by omega)
    omega
  have h2 : y ^ (d * (n + 1)) ∣ Vp d ^ (n + 1) := by
    rw [pow_mul]; exact pow_dvd_pow_of_dvd (y_pow_dvd_Vp d) (n + 1)
  exact (pow_dvd_pow y h1).trans h2

/-- products of congruent factors are congruent -/
lemma prod_congr_dvd {ι : Type*} (s : Finset ι) (f g : ι → R) (m : R)
    (h : ∀ i ∈ s, m ∣ f i - g i) : m ∣ ∏ i ∈ s, f i - ∏ i ∈ s, g i := by
  classical
  have hq : ∀ i ∈ s, Ideal.Quotient.mk (Ideal.span {m}) (f i) =
      Ideal.Quotient.mk (Ideal.span {m}) (g i) := fun i hi =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h i hi))
  have := Finset.prod_congr rfl hq
  rw [← map_prod, ← map_prod] at this
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 this)

lemma E_trunc_N (β : ℕ → ℕ → S) (D : ℕ) {N N' : ℕ} (h : N ≤ N') :
    y ^ (N + 1) ∣ E β D N' - E β D N :=
  prod_congr_dvd _ _ _ _ fun d _ => block_trunc (d + 1) (by omega) _ h

lemma E_trunc_D (β : ℕ → ℕ → S) (N : ℕ) {D D' : ℕ} (h : D ≤ D') :
    y ^ (D + 1) ∣ E β D' N - E β D N := by
  unfold E
  rw [← Finset.prod_range_mul_prod_Ico _ h]
  have h1 : y ^ (D + 1) ∣ ∏ d ∈ Ico D D', block (d + 1) (β (d + 1)) N - ∏ d ∈ Ico D D', 1 :=
    prod_congr_dvd _ _ _ _ fun d hd =>
      (pow_dvd_pow y (by have := (Finset.mem_Ico.1 hd).1; omega)).trans
        (y_pow_dvd_block_sub_one _ _ _)
  rw [Finset.prod_const_one] at h1
  have e : (∏ d ∈ range D, block (d + 1) (β (d + 1)) N) *
      (∏ d ∈ Ico D D', block (d + 1) (β (d + 1)) N) - ∏ d ∈ range D, block (d + 1) (β (d + 1)) N
      = (∏ d ∈ range D, block (d + 1) (β (d + 1)) N) *
      (∏ d ∈ Ico D D', block (d + 1) (β (d + 1)) N - 1) := by ring
  rw [e]; exact Dvd.dvd.mul_left h1 _

/-- the `y^K` coefficient of the finite product is the same for all `D, N ≥ K` -/
theorem coeff_E_stable (β : ℕ → ℕ → S) {K D N D' N' : ℕ} (hD : K ≤ D) (hN : K ≤ N)
    (hD' : K ≤ D') (hN' : K ≤ N') : coeff K (E β D N) = coeff K (E β D' N') := by
  have key : ∀ {D₁ N₁ D₂ N₂ : ℕ}, K ≤ D₁ → K ≤ N₁ → D₁ ≤ D₂ → N₁ ≤ N₂ →
      coeff K (E β D₂ N₂) = coeff K (E β D₁ N₁) := by
    intro D₁ N₁ D₂ N₂ h1 h2 h3 h4
    have a := X_pow_dvd_iff.1 (E_trunc_N β D₂ h4) K (by omega)
    have b := X_pow_dvd_iff.1 (E_trunc_D β N₁ h3) K (by omega)
    rw [map_sub, sub_eq_zero] at a b
    rw [a, b]
  rw [← key hD hN (le_max_left D D') (le_max_left N N'),
    ← key hD' hN' (le_max_right D D') (le_max_right N N')]

/-- the infinite product `∏_{d ≥ 1} block_d` (with untruncated blocks), as the coefficientwise
limit of the finite products -/
noncomputable def Einf (β : ℕ → ℕ → S) : R := PowerSeries.mk fun K => coeff K (E β K K)

lemma coeff_Einf (β : ℕ → ℕ → S) {K D N : ℕ} (hD : K ≤ D) (hN : K ≤ N) :
    coeff K (Einf β) = coeff K (E β D N) := by
  simp only [Einf, coeff_mk]; exact coeff_E_stable β le_rfl le_rfl hD hN

lemma OneT_Einf (β : ℕ → ℕ → S) : OneT (Einf β) := by
  intro K
  rw [map_sub, coeff_Einf β (le_refl K) (le_refl K), ← map_sub]
  exact OneT_E β K K K

/-- **Headline.** For `L(y) = L(0) · P(y) · ∏_{d≥1} block_d / (1 - y)`, with any `L(0)` and any block
coefficients `β`, the coefficient of `x^d` in `c_r = [y^r] L(y)` is the same for all `r ≥ ⌈d/2⌉`;
and if `L(0) ≡ 1 mod x`, then for `k ≥ 2` the coefficient of `x^{2k-1}` differs between
`r = k - 1` and `r = k`. -/
theorem main_inf (β : ℕ → ℕ → S) (L0 : S) :
    (∀ d r r', d ≤ 2 * r → r ≤ r' → coeff d (c L0 (Einf β) r') = coeff d (c L0 (Einf β) r)) ∧
    (constantCoeff L0 = 1 → ∀ k, 2 ≤ k →
      coeff (2 * k - 1) (c L0 (Einf β) k) ≠ coeff (2 * k - 1) (c L0 (Einf β) (k - 1))) :=
  ⟨fun _ _ _ hd hr => stabilisation (OneT_Einf β) L0 hd hr,
   fun hL k hk => stable_value_ne (OneT_Einf β) L0 hL k hk⟩

/-! ## Identities -/

lemma Dinv_mul (d : ℕ) (hd : 1 ≤ d) : Dinv d * (1 - x ^ d + x ^ (2 * d)) = 1 := by
  unfold Dinv
  apply PowerSeries.inv_mul_cancel
  have h1 : (constantCoeff (x ^ d) : ℚ) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow (by omega)]
  have h2 : (constantCoeff (x ^ (2 * d)) : ℚ) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow (by omega)]
  rw [map_add, map_sub, map_one, h1, h2]; norm_num

/-- the factorisation used in steps 4 and 5 (in any field, away from the poles) -/
theorem factor_identity {K : Type*} [Field K] (a s : K) (h1 : 1 - a ≠ 0) (h2 : 1 - s * a ≠ 0)
    (h3 : 1 - a + a ^ 2 ≠ 0) (h4 : 1 - s ^ 2 * a ^ 4 ≠ 0) (h5 : 1 - s * a ^ 2 ≠ 0) :
    1 / ((1 - a) * (1 - s * a)) - a =
      (1 / (1 - a) - a) * (1 - s ^ 2 * a ^ 4) *
        (1 + a * ((-s * a ^ 3 + s ^ 2 * a ^ 5) / ((1 - a + a ^ 2) * (1 - s ^ 2 * a ^ 4)))) /
        ((1 - s * a) * (1 - s * a ^ 2)) := by
  have e1 : 1 / (1 - a) - a = (1 - a + a ^ 2) / (1 - a) := by
    field_simp; ring
  have e2 : 1 + a * ((-s * a ^ 3 + s ^ 2 * a ^ 5) / ((1 - a + a ^ 2) * (1 - s ^ 2 * a ^ 4)))
      = ((1 - a + a ^ 2) * (1 - s ^ 2 * a ^ 4) + a * (-s * a ^ 3 + s ^ 2 * a ^ 5)) /
        ((1 - a + a ^ 2) * (1 - s ^ 2 * a ^ 4)) := by
    rw [eq_div_iff (mul_ne_zero h3 h4), add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero h3 h4)]
  have e3 : 1 / ((1 - a) * (1 - s * a)) - a = (1 - a * (1 - a) * (1 - s * a)) / ((1 - a) * (1 - s * a)) := by
    rw [eq_div_iff (mul_ne_zero h1 h2), sub_mul, one_div_mul_cancel (mul_ne_zero h1 h2)]; ring
  rw [e1, e2, e3, div_mul_eq_mul_div, div_mul_div_comm, div_div, div_eq_div_iff
    (mul_ne_zero h1 h2) (mul_ne_zero (mul_ne_zero h1 (mul_ne_zero h3 h4)) (mul_ne_zero h2 h5))]
  ring

/-- a block with binomial coefficients is a power: `(1 + x^d V'_d)^M` -/
theorem block_eq_pow (d M : ℕ) :
    (1 + C (x ^ d) * Vp d) ^ M =
      block d (fun n => (M.choose (n + 1) : S) * x ^ (d * (n + 1))) M := by
  unfold block
  rw [add_comm, add_pow, Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [one_pow, mul_one, mul_pow, ← map_pow, ← pow_mul, map_mul, map_natCast]
    ring

end CY

namespace CY

/-- `1/(1 - y)` -/
noncomputable def geom : R := PowerSeries.mk fun _ => 1

lemma geom_mul : geom * (1 - y) = 1 := by
  ext K
  rw [mul_sub, mul_one, map_sub, coeff_one]
  rcases K with _ | K
  · simp [geom, coeff_mk]
  · rw [show geom * y = y ^ 1 * geom by ring, coeff_y_pow_mul]
    simp [geom, coeff_mk]

lemma coeff_mul_geom (F : R) (r : ℕ) : coeff r (F * geom) = ∑ k ∈ range (r + 1), coeff k F := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [geom, coeff_mk]

/-- `c_r` is the `y^r` coefficient of `L(y) = L(0) · P(y) · E(y) / (1 - y)` -/
theorem c_eq_coeff (L0 : S) (E : R) (r : ℕ) : c L0 E r = coeff r (C L0 * (P * E) * geom) := by
  rw [mul_assoc, coeff_C_mul, coeff_mul_geom]
  rfl

end CY
