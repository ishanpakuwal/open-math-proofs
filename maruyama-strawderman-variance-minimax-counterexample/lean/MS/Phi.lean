import MS.Tele

open MeasureTheory Set intervalIntegral Real

namespace MS

/-- φ^{GB}_a(R²) exactly as in (2.3) of Maruyama–Strawderman -/
noncomputable def phiGB (n p : ℕ) (a R2 : ℝ) : ℝ :=
  ((n:ℝ) - p - 1) / ((n:ℝ) - a - 1) *
    ((∫ t in (0:ℝ)..1, t ^ ((p:ℝ)/2 - a/2 - 1) * (1 - t) ^ (a/2 - 1) *
        (1 - R2 * t) ^ (((n:ℝ) - p - a - 1) / 2)) /
     (∫ t in (0:ℝ)..1, t ^ ((p:ℝ)/2 - a/2 - 1) * (1 - t) ^ (a/2 - 1) *
        (1 - R2 * t) ^ (((n:ℝ) - p - a + 1) / 2)))

lemma q_final {A B H r : ℝ} (hA : 0 < A) (hB : 0 < B) (hH : 1 ≤ H) (hk : 0 < B - 1 - H)
    (hr0 : 0 ≤ r) (hr : r < 1) :
    Mi A B H r / D A B H r ≤ 12 + 6 / sqrt (H * (1 - r) / A) := by
  have hDr := D_pos hA hB (by linarith) hk hr0 hr.le
  set q := Mi A B H r / D A B H r
  have hε : 0 < 1 - r := by linarith
  have hHε : 0 < H * (1 - r) := by positivity
  set s := sqrt (H * (1 - r) / A)
  have hs : 0 < s := sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = H * (1 - r) / A := sq_sqrt (by positivity)
  have hsq : 0 ≤ 6 / s := by positivity
  by_cases hc : s ≤ 1 / 2
  · have hb := q_bound (B := B) hA hB hH hk hr0 hr hs (by linarith)
    have hl : -log (1 - s) ≤ 2 * s := by
      have h := log_le_sub_one_of_pos (x := 1 / (1 - s)) (by
        have : 0 < 1 - s := by linarith
        positivity)
      rw [one_div, log_inv] at h
      have : (1 - s)⁻¹ - 1 ≤ 2 * s := by
        rw [inv_eq_one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hHe : H * (1 - r) = A * s ^ 2 := by rw [hs2]; field_simp
    rw [hHe] at hb
    have e1 : A * s ^ 2 / s = A * s := by field_simp
    rw [e1] at hb
    have : A * s ^ 2 * q / 2 ≤ 3 * A * s := by nlinarith
    have hq6 : q ≤ 6 / s := by
      rw [le_div_iff₀ hs]
      have hAs : 0 < A * s := by positivity
      nlinarith
    linarith
  · push Not at hc
    have hb := q_bound (B := B) hA hB hH hk hr0 hr (x0 := 1/2) (by norm_num) (by norm_num)
    have hl2 : log (1 - 1/2 : ℝ) ≥ -1 := by
      rw [show (1 - 1/2 : ℝ) = 2⁻¹ by norm_num, log_inv]
      linarith [log_two_lt_d9]
    have hA4 : A < 4 * (H * (1 - r)) := by
      have : (1/2)^2 < s ^ 2 := by nlinarith
      rw [hs2, lt_div_iff₀ hA] at this; linarith
    have : H * (1 - r) * q / 2 ≤ 6 * (H * (1 - r)) := by
      have : H * (1 - r) / (1/2) = 2 * (H * (1 - r)) := by field_simp
      nlinarith
    have : q ≤ 12 := by nlinarith
    linarith

/-- pointwise bounds on φ^{GB}_a: c ≤ φ ≤ c (13 + 6/√(Hε/A)) -/
theorem phi_bounds (n p : ℕ) (a r : ℝ) (hpa : a < p) (hH : 1 ≤ (a - ((n:ℝ) - p - 1) - 2) / 2)
    (hkp : 0 < (n:ℝ) - p - 1) (hr0 : 0 ≤ r) (hr : r < 1) :
    let c := ((n:ℝ) - p - 1) / ((n:ℝ) - a - 1)
    let A := (p:ℝ) / 2 - a / 2
    let H := (a - ((n:ℝ) - p - 1) - 2) / 2
    c ≤ phiGB n p a r ∧ phiGB n p a r ≤ c * (13 + 6 / sqrt (H * (1 - r) / A)) := by
  intro c A H
  set B := a / 2
  have hA : 0 < A := by simp [A]; linarith
  have hB : 0 < B := by simp [B]; linarith
  have hk : 0 < B - 1 - H := by simp [B, H]; linarith
  have hc : 0 < c := div_pos hkp (by linarith)
  have eD : (∫ t in (0:ℝ)..1, t ^ ((p:ℝ)/2 - a/2 - 1) * (1 - t) ^ (a/2 - 1) *
        (1 - r * t) ^ (((n:ℝ) - p - a + 1) / 2)) = D A B H r := by
    unfold D g
    congr 1; funext t; congr 2; simp [H]; ring
  have eN : (∫ t in (0:ℝ)..1, t ^ ((p:ℝ)/2 - a/2 - 1) * (1 - t) ^ (a/2 - 1) *
        (1 - r * t) ^ (((n:ℝ) - p - a - 1) / 2)) = D A B H r + r * Mi A B H r := by
    unfold D Mi
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (g_int hA hB hr0 hr) ((gt_int hA hB hr0 hr).const_mul _)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 - r * t := by nlinarith [ht.1, ht.2]
    simp only [g]
    have e : ((n:ℝ) - p - a - 1) / 2 = -H - 1 := by simp [H]; ring
    have eA : (p:ℝ)/2 - a/2 - 1 = A - 1 := by simp [A]
    rw [e, rpow_sub_one hpos.ne', eA]
    set W := t ^ (A - 1) * (1 - t) ^ (B - 1)
    set K := (1 - r * t) ^ (-H)
    field_simp
    ring
  have hH' : 1 ≤ H := hH
  have hDr := D_pos hA hB (by linarith) hk hr0 hr.le
  have hMi := Mi_nonneg (A := A) (B := B) (H := H) hr0 hr
  have hq := q_final hA hB hH' hk hr0 hr
  unfold phiGB
  rw [eD, eN]
  constructor
  · have : 1 ≤ (D A B H r + r * Mi A B H r) / D A B H r := by
      rw [le_div_iff₀ hDr]; nlinarith [mul_nonneg hr0 hMi]
    calc c = c * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hc.le
  · have : (D A B H r + r * Mi A B H r) / D A B H r ≤ 13 + 6 / sqrt (H * (1 - r) / A) := by
      rw [add_div, div_self hDr.ne', mul_div_assoc]
      have : r * (Mi A B H r / D A B H r) ≤ Mi A B H r / D A B H r := by
        have := div_nonneg hMi hDr.le
        nlinarith
      linarith
    exact mul_le_mul_of_nonneg_left this hc.le

end MS
