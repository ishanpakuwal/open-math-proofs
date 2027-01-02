import CY.Basic

open PowerSeries Finset

namespace CY

/-- `Q d = 1/(1 - y^{2d} x^{4d})` -/
noncomputable def Q (d : ℕ) : R := PowerSeries.mk fun K => if 2 * d ∣ K then x ^ (2 * K) else 0

lemma coeff_Q (d K : ℕ) : coeff K (Q d) = if 2 * d ∣ K then x ^ (2 * K) else 0 := by
  simp [Q, coeff_mk]

lemma W_Q (d : ℕ) : W (Q d) := by
  intro K
  rw [coeff_Q]
  split_ifs
  · exact dvd_rfl
  · exact dvd_zero _

lemma Q_mul (d : ℕ) (hd : 1 ≤ d) : Q d * (1 - y ^ (2 * d) * C (x ^ (4 * d))) = 1 := by
  ext K
  rw [mul_sub, mul_one, map_sub, coeff_one,
    show Q d * (y ^ (2 * d) * C (x ^ (4 * d))) = y ^ (2 * d) * (C (x ^ (4 * d)) * Q d) by ring,
    coeff_y_pow_mul, coeff_C_mul, coeff_Q, coeff_Q]
  by_cases hK : 2 * d ≤ K
  · rw [if_pos hK]
    have hiff : 2 * d ∣ K - 2 * d ↔ 2 * d ∣ K := by
      constructor
      · intro h; have := Nat.dvd_add h (dvd_refl (2 * d)); rwa [Nat.sub_add_cancel hK] at this
      · intro h; exact Nat.dvd_sub h (dvd_refl _)
    by_cases h : 2 * d ∣ K
    · rw [if_pos h, if_pos (hiff.2 h), ← pow_add, if_neg (by omega)]
      rw [show 4 * d + 2 * (K - 2 * d) = 2 * K by omega]; ring_nf
    · rw [if_neg h, if_neg (fun h' => h (hiff.1 h')), if_neg (by omega)]; ring_nf
  · rw [if_neg hK, sub_zero]
    by_cases h0 : K = 0
    · subst h0; simp
    · rw [if_neg h0, if_neg]
      intro h
      obtain ⟨c, hc⟩ := h
      rcases c with _ | c
      · omega
      · have : 2 * d * (c + 1) ≥ 2 * d := Nat.le_mul_of_pos_right _ (by omega)
        omega

/-- `1/D(x^d)`, `D(a) = 1 - a + a²` -/
noncomputable def Dinv (d : ℕ) : S := (1 - x ^ d + x ^ (2 * d))⁻¹

/-- `V'(x^d, y^d)` where `V' = (-s a³ + s² a⁵) / (D(a) (1 - s² a⁴))` -/
noncomputable def Vp (d : ℕ) : R :=
  (-(y ^ d * C (x ^ (3 * d) * 1)) + y ^ (2 * d) * C (x ^ (5 * d) * 1)) * C (Dinv d) * Q d

lemma T_Vp (d : ℕ) (hd : 1 ≤ d) : T (Vp d) := by
  unfold Vp
  refine T_mul_W (T_mul_W (T_add (T_neg (T_monomial (by omega) _)) (T_monomial (by omega) _))
    (W_C _)) (W_Q d)

/-- the degree-`d` block `1 + Σ_{n<N} β_n · V'(x^d,y^d)^{n+1}` for arbitrary coefficients `β_n ∈ ℚ⟦x⟧`;
in the paper's setting `β_n = x^{d(n+1)} · binom(N_d, n+1)`, `N_d` the number of monic irreducibles of
degree `d` other than `t` (with `q = 1/x`). -/
noncomputable def block (d : ℕ) (β : ℕ → S) (N : ℕ) : R :=
  1 + ∑ n ∈ range N, C (β n) * Vp d ^ (n + 1)

lemma OneT_block (d : ℕ) (hd : 1 ≤ d) (β : ℕ → S) (N : ℕ) : OneT (block d β N) := by
  unfold OneT block
  rw [add_sub_cancel_left]
  exact T_sum _ _ fun n _ => W_mul_T (W_C _) (T_pow_succ (T_Vp d hd) n)

/-- `E = ∏_{1 ≤ d ≤ D} block d` -/
noncomputable def E (β : ℕ → ℕ → S) (D N : ℕ) : R :=
  ∏ d ∈ range D, block (d + 1) (β (d + 1)) N

lemma OneT_E (β : ℕ → ℕ → S) (D N : ℕ) : OneT (E β D N) :=
  OneT_prod _ _ fun d _ => OneT_block (d + 1) (by omega) _ _

/-- the prefactor `P = (1 - x² y)(1 - x³ y²)/(1 - x⁴ y²)` -/
noncomputable def P : R := (1 - y * C (x ^ 2)) * (1 - y ^ 2 * C (x ^ 3)) * Q 1

lemma P_mul : P * (1 - y ^ 2 * C (x ^ 4)) = (1 - y * C (x ^ 2)) * (1 - y ^ 2 * C (x ^ 3)) := by
  have := Q_mul 1 le_rfl
  simp only [mul_one] at this
  unfold P; rw [mul_assoc, this, mul_one]

lemma P_expand : P = y ^ 0 * (C (x ^ 0) * Q 1) - y ^ 1 * (C (x ^ 2) * Q 1)
    - y ^ 2 * (C (x ^ 3) * Q 1) + y ^ 3 * (C (x ^ 5) * Q 1) := by
  unfold P
  rw [show (x : S) ^ 5 = x ^ 2 * x ^ 3 by ring, map_mul, pow_zero, pow_zero, map_one]
  ring

lemma coeff_term (m K e : ℕ) : coeff K (y ^ m * (C (x ^ e) * Q 1)) =
    if m ≤ K then x ^ e * (if 2 ∣ K - m then x ^ (2 * (K - m)) else 0) else 0 := by
  rw [coeff_y_pow_mul, coeff_C_mul, coeff_Q, mul_one]

lemma coeff_P_zero : coeff 0 P = 1 := by
  rw [P_expand]; simp only [map_add, map_sub, coeff_term]; norm_num

lemma coeff_P_one : coeff 1 P = -x ^ 2 := by
  rw [P_expand]; simp only [map_add, map_sub, coeff_term]; norm_num

lemma coeff_P (k : ℕ) (hk : 2 ≤ k) : coeff k P = (-1) ^ k * (x ^ (2 * k) - x ^ (2 * k - 1)) := by
  rw [P_expand]
  simp only [map_add, map_sub, coeff_term]
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · rcases t with _ | _ | u
    · omega
    · norm_num
    · have h0 : 0 ≤ 2 * (u + 1 + 1) := by omega
      have h0' : 2 ∣ 2 * (u + 1 + 1) - 0 := by omega
      have h1 : 1 ≤ 2 * (u + 1 + 1) := by omega
      have h1' : ¬ 2 ∣ 2 * (u + 1 + 1) - 1 := by omega
      have h2 : 2 ≤ 2 * (u + 1 + 1) := by omega
      have h2' : 2 ∣ 2 * (u + 1 + 1) - 2 := by omega
      have h3 : 3 ≤ 2 * (u + 1 + 1) := by omega
      have h3' : ¬ 2 ∣ 2 * (u + 1 + 1) - 3 := by omega
      simp only [if_pos h0, if_pos h0', if_pos h1, if_neg h1', if_pos h2, if_pos h2', if_pos h3,
        if_neg h3']
      rw [show (-1 : S) ^ (2 * (u + 1 + 1)) = 1 by rw [pow_mul]; norm_num]
      rw [show 2 * (2 * (u + 1 + 1) - 0) = 4 * u + 8 by omega,
        show 2 * (2 * (u + 1 + 1) - 2) = 4 * u + 4 by omega,
        show 2 * (2 * (u + 1 + 1)) - 1 = 4 * u + 7 by omega,
        show 2 * (2 * (u + 1 + 1)) = 4 * u + 8 by omega]
      ring
  · rcases t with _ | u
    · omega
    · have h0 : 0 ≤ 2 * (u + 1) + 1 := by omega
      have h0' : ¬ 2 ∣ 2 * (u + 1) + 1 - 0 := by omega
      have h1 : 1 ≤ 2 * (u + 1) + 1 := by omega
      have h1' : 2 ∣ 2 * (u + 1) + 1 - 1 := by omega
      have h2 : 2 ≤ 2 * (u + 1) + 1 := by omega
      have h2' : ¬ 2 ∣ 2 * (u + 1) + 1 - 2 := by omega
      have h3 : 3 ≤ 2 * (u + 1) + 1 := by omega
      have h3' : 2 ∣ 2 * (u + 1) + 1 - 3 := by omega
      simp only [if_pos h0, if_neg h0', if_pos h1, if_pos h1', if_pos h2, if_neg h2', if_pos h3,
        if_pos h3']
      rw [show (-1 : S) ^ (2 * (u + 1) + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
      rw [show 2 * (2 * (u + 1) + 1 - 1) = 4 * u + 4 by omega,
        show 2 * (2 * (u + 1) + 1 - 3) = 4 * u by omega,
        show 2 * (2 * (u + 1) + 1) - 1 = 4 * u + 5 by omega,
        show 2 * (2 * (u + 1) + 1) = 4 * u + 6 by omega]
      ring

end CY
