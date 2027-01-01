import Mathlib

/-! Lemma C: a realisation of σ_m under the full tent map has an orbit value ≥ c_m. -/

namespace TM

noncomputable def T (x : ℝ) : ℝ := 2 * min x (1 - x)

lemma T_left {x : ℝ} (h : x ≤ 1 / 2) : T x = 2 * x := by
  unfold T; rw [min_eq_left (by linarith)]
lemma T_right {x : ℝ} (h : 1 / 2 ≤ x) : T x = 2 - 2 * x := by
  unfold T; rw [min_eq_right (by linarith)]; ring
lemma T_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ T x ∧ T x ≤ 1 := by
  rcases le_total x (1 / 2) with h | h
  · rw [T_left h]; constructor <;> linarith
  · rw [T_right h]; constructor <;> linarith
lemma Tit_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) : 0 ≤ T^[k] x ∧ T^[k] x ≤ 1 := by
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_mem ih.1 ih.2

/-- On `(1/2, r]` with `r = q/(2q-1)`, `q = 2^(m-2)`: `T^[m-1] z = q(2z-1)`. -/
lemma Tg {m : ℕ} (hm : 4 ≤ m) {z : ℝ} (h1 : 1 / 2 < z)
    (h2 : z ≤ (2:ℝ) ^ (m - 2) / (2 * (2:ℝ) ^ (m - 2) - 1)) :
    T^[m - 1] z = (2:ℝ) ^ (m - 2) * (2 * z - 1) := by
  set q : ℝ := (2:ℝ) ^ (m - 2) with hq
  have hq4 : (4:ℝ) ≤ q := by
    rw [hq]
    calc (4:ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hden : 0 < 2 * q - 1 := by linarith
  have hzr : z * (2 * q - 1) ≤ q := by rwa [le_div_iff₀ hden] at h2
  have hz34 : z ≤ 3 / 4 := by
    by_contra hc
    push Not at hc
    nlinarith
  -- T^[k] z = 2^k (z - 1/2) for 2 ≤ k ≤ m - 1
  have key : ∀ k, 2 ≤ k → k ≤ m - 1 → T^[k] z = (2:ℝ) ^ k * (z - 1 / 2) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_ge k 2 with hk | hk
      · have : k = 1 := by omega
        subst this
        show T (T z) = _
        rw [T_right h1.le, T_right (by linarith)]; norm_num; ring
      · rw [Function.iterate_succ_apply', ih hk (by omega)]
        have hpow : (2:ℝ) ^ k ≤ q := by
          rw [hq]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hz0 : 0 < z - 1 / 2 := by linarith
        have : (2:ℝ) ^ k * (z - 1 / 2) ≤ 1 / 2 := by
          have h3 : q * (z - 1 / 2) ≤ 1 / 2 := by nlinarith
          nlinarith
        rw [T_left this]; ring
  rw [key (m - 1) (by omega) le_rfl, show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring

/-- σ_m in raw form: x_1 is the largest, then x_2 < x_3 < … < x_{m-1} < x_0. -/
def SigmaReal (m : ℕ) (y : ℝ) : Prop :=
  (∀ i, i < m → i ≠ 1 → T^[i] y < T^[1] y) ∧
  (∀ i, 2 ≤ i → i + 1 < m → T^[i] y < T^[i + 1] y) ∧ T^[m - 1] y < y

theorem lemmaC {m : ℕ} (hm : 4 ≤ m) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hS : SigmaReal m y) :
    ∃ k, 1 ≤ k ∧ (2:ℝ) ^ (m - 1) / ((2:ℝ) ^ (m - 1) + 1) ≤ T^[k] y := by
  obtain ⟨hmax, hch, hlast⟩ := hS
  set q : ℝ := (2:ℝ) ^ (m - 2) with hq
  have hq4 : (4:ℝ) ≤ q := by
    rw [hq]
    calc (4:ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hc : (2:ℝ) ^ (m - 1) / ((2:ℝ) ^ (m - 1) + 1) = 2 * q / (2 * q + 1) := by
    rw [hq, show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring_nf
  rw [hc]
  set M := T^[1] y with hM
  have hM1 : T y = M := rfl
  have hx2 : T^[2] y = T M := by
    rw [show (2:ℕ) = 1 + 1 from rfl, Function.iterate_add_apply]; rfl
  -- M ≥ 1/2
  have hMh : 1 / 2 ≤ M := by
    by_contra h
    push Not at h
    have := hmax 2 (by omega) (by omega)
    rw [hx2, T_left h.le] at this
    have hM0 : 0 ≤ M := (Tit_mem hy0 hy1 1).1
    linarith
  have hx2' : T^[2] y = 2 - 2 * M := by rw [hx2, T_right hMh]
  have hy23 : y < 2 / 3 := by
    rcases le_total y (1 / 2) with h | h
    · linarith
    · have := hmax 0 (by omega) (by omega)
      simp only [Function.iterate_zero, id_eq] at this
      rw [← hM1, T_right h] at this
      linarith
  -- chain monotone
  have hmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ m - 1 → T^[i] y ≤ T^[j] y := by
    intro i j hi hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (hch j (by omega) (by omega)).le
  have hsmall : ∀ k, 2 ≤ k → k ≤ m - 2 → T^[k] y < 1 / 2 := by
    intro k hk1 hk2
    by_contra h
    push Not at h
    have h1 := hch k hk1 (by omega)
    rw [Function.iterate_succ_apply', T_right h] at h1
    have h2 : T^[k + 1] y ≤ T^[m - 1] y := hmono _ _ (by omega) (by omega) le_rfl
    rw [Function.iterate_succ_apply', T_right h] at h2
    linarith
  have hdbl : ∀ k, 2 ≤ k → k ≤ m - 1 → T^[k] y = (2:ℝ) ^ (k - 2) * (2 - 2 * M) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_ge k 2 with hk | hk
      · have : k = 1 := by omega
        subst this; rw [hx2']; simp
      · rw [Function.iterate_succ_apply', T_left (hsmall k hk (by omega)).le,
          ih hk (by omega), show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]; ring
  have hlastv : T^[m - 1] y = q * (1 - M) := by
    rw [hdbl (m - 1) (by omega) le_rfl, hq, show m - 2 = (m - 1 - 2) + 1 by omega, pow_succ]; ring
  rw [hlastv] at hlast
  rcases lt_or_ge y (1 / 2) with hyl | hyr
  · -- y < 1/2: M = 2y
    refine ⟨1, le_rfl, ?_⟩
    have : M = 2 * y := by rw [← hM1, T_left hyl.le]
    rw [div_le_iff₀ (by positivity)]
    show 2 * q ≤ M * (2 * q + 1)
    nlinarith
  · have hMy : M = 2 - 2 * y := by rw [← hM1, T_right hyr]
    by_cases hMc : 2 * q / (2 * q + 1) ≤ M
    · exact ⟨1, le_rfl, hMc⟩
    push Not at hMc
    rw [lt_div_iff₀ (by positivity)] at hMc
    -- y* < y < r
    have hystar : (q + 1) / (2 * q + 1) < y := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hyr' : y * (2 * q - 1) < q := by nlinarith
    have hden : 0 < 2 * q - 1 := by linarith
    by_contra hall
    push Not at hall
    -- z_j = T^[j(m-1)] y stays in (y*, r) and r - z_j = (2q)^j (r - y)
    set r := q / (2 * q - 1) with hr
    have hyr2 : y < r := by rw [hr, lt_div_iff₀ hden]; exact hyr'
    have inv : ∀ j : ℕ, (q + 1) / (2 * q + 1) < T^[j * (m - 1)] y ∧
        r - T^[j * (m - 1)] y = (2 * q) ^ j * (r - y) := by
      intro j
      induction j with
      | zero => simp [hystar]
      | succ j ih =>
        obtain ⟨h1, h2⟩ := ih
        set z := T^[j * (m - 1)] y with hz
        have hzr : z ≤ r := by
          have : 0 ≤ (2 * q) ^ j * (r - y) := by
            apply mul_nonneg (by positivity); linarith
          linarith
        have hzh : 1 / 2 < z := by
          have : 1 / 2 < (q + 1) / (2 * q + 1) := by
            rw [lt_div_iff₀ (by positivity)]; linarith
          linarith
        have hstep : T^[(j + 1) * (m - 1)] y = q * (2 * z - 1) := by
          rw [show (j + 1) * (m - 1) = (m - 1) + j * (m - 1) by ring, Function.iterate_add_apply,
            ← hz, Tg hm hzh hzr]
        have hgr : q * (2 * z - 1) - r = 2 * q * (z - r) := by
          have hrq : r * (2 * q - 1) = q := by rw [hr]; exact div_mul_cancel₀ q hden.ne'
          linear_combination hrq
        refine ⟨?_, ?_⟩
        · rw [hstep]
          by_contra hle
          push Not at hle
          set z' := q * (2 * z - 1) with hz'
          have hidx : T^[(j + 1) * (m - 1) + 1] y = T z' := by
            rw [Function.iterate_succ_apply', hstep]
          have hb := hall ((j + 1) * (m - 1) + 1) (by omega)
          rw [hidx] at hb
          rcases lt_or_ge z' (1 / 2) with hlo | hhi
          · rw [T_left hlo.le] at hb
            -- z' > ℓ = q/(2q+1)
            have : q / (2 * q + 1) < z' := by
              have hg : q * (2 * ((q + 1) / (2 * q + 1)) - 1) = q / (2 * q + 1) := by
                field_simp; ring
              rw [hz', ← hg]
              have := mul_lt_mul_of_pos_left (show 2 * ((q + 1) / (2 * q + 1)) - 1 < 2 * z - 1 by
                linarith) (show (0:ℝ) < q by linarith)
              exact this
            rw [div_lt_iff₀ (by positivity)] at this
            rw [lt_div_iff₀ (by positivity)] at hb
            nlinarith
          · rw [T_right hhi] at hb
            rw [lt_div_iff₀ (by positivity)] at hb
            rw [le_div_iff₀ (by positivity)] at hle
            nlinarith
        · rw [hstep, show r - q * (2 * z - 1) = -(q * (2 * z - 1) - r) by ring, hgr, pow_succ]
          have : r - z = (2 * q) ^ j * (r - y) := h2
          nlinarith
    -- contradiction: (2q)^j (r - y) grows without bound
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (r / (r - y)) (show (1:ℝ) < 2 * q by linarith)
    obtain ⟨h1, h2⟩ := inv j
    have hry : 0 < r - y := by linarith
    rw [div_lt_iff₀ hry] at hj
    have hpos : 0 < (q + 1) / (2 * q + 1) := by positivity
    nlinarith

end TM
