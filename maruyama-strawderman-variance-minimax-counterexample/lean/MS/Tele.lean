import MS.Lower

open MeasureTheory Set intervalIntegral Real

namespace MS

lemma tele {A B H r : ℝ} (hA : 0 < A) (hB : 0 < B) (hH : 1 ≤ H) (hk : 0 < B - 1 - H)
    (hr0 : 0 ≤ r) (hr : r < 1) (m : ℕ) (hm : 0 < m) :
    ∀ j : ℕ, j ≤ m → D A B H r * (1 + H * ((1 - r) / m) * (Mi A B H r / D A B H r)) ^ j ≤
      D A B H (r + j * ((1 - r) / m)) := by
  have hDr := D_pos hA hB (by linarith) hk hr0 hr.le
  set q := Mi A B H r / D A B H r
  have hq : 0 ≤ q := div_nonneg (Mi_nonneg hr0 hr) hDr.le
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  set δ := (1 - r) / m
  have hδ : 0 < δ := div_pos (by linarith) hmR
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hjm : (j:ℝ) < m := by exact_mod_cast hj
    have hjm' : ((j:ℝ) + 1) ≤ m := by exact_mod_cast hj
    have rj0 : 0 ≤ r + j * δ := by positivity
    have rj1 : r + j * δ < 1 := by
      have : (j:ℝ) * δ < m * δ := mul_lt_mul_of_pos_right hjm hδ
      have e : (m:ℝ) * δ = 1 - r := by simp [δ]; field_simp
      linarith
    have rj2 : r + (j + 1 : ℕ) * δ ≤ 1 := by
      have : ((j:ℝ) + 1) * δ ≤ m * δ := mul_le_mul_of_nonneg_right hjm' hδ.le
      have e : (m:ℝ) * δ = 1 - r := by simp [δ]; field_simp
      push_cast; linarith
    have step := fd hA hB hH hk rj0 (by push_cast; nlinarith) rj2 rj1
    have hmono := mono (A := A) (B := B) (H := H) hA hB (by linarith) hr0 (by nlinarith : r ≤ r + j * δ) rj1
    have hDj := D_pos hA hB (by linarith) hk rj0 rj1.le
    have hMj : q * D A B H (r + j * δ) ≤ Mi A B H (r + j * δ) := by
      simp only [q]; rw [div_mul_eq_mul_div, div_le_iff₀ hDr]; linarith
    have e2 : r + (j + 1 : ℕ) * δ - (r + j * δ) = δ := by push_cast; ring
    rw [e2] at step
    have ih' := ih (by omega)
    have hb : 0 ≤ 1 + H * δ * q := by positivity
    calc D A B H r * (1 + H * δ * q) ^ (j + 1)
        = (D A B H r * (1 + H * δ * q) ^ j) * (1 + H * δ * q) := by ring
      _ ≤ D A B H (r + j * δ) * (1 + H * δ * q) := mul_le_mul_of_nonneg_right ih' hb
      _ = D A B H (r + j * δ) + H * δ * (q * D A B H (r + j * δ)) := by ring
      _ ≤ D A B H (r + j * δ) + H * δ * Mi A B H (r + j * δ) := by
          have : 0 ≤ H * δ := by positivity
          nlinarith
      _ ≤ _ := step

lemma log_lower {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : y / 2 ≤ log (1 + y) := by
  have h := log_le_sub_one_of_pos (x := 1 / (1 + y)) (by positivity)
  rw [one_div, log_inv] at h
  have : 1 / (1 + y) - 1 = -(y / (1 + y)) := by field_simp; ring
  have h2 : y / 2 ≤ y / (1 + y) := div_le_div_of_nonneg_left hy0 (by linarith) (by linarith)
  rw [← one_div, this] at h
  linarith

/-- key consequence: H ε q / 2 ≤ H ε / x0 - A log (1 - x0) -/
lemma q_bound {A B H r x0 : ℝ} (hA : 0 < A) (hB : 0 < B) (hH : 1 ≤ H) (hk : 0 < B - 1 - H)
    (hr0 : 0 ≤ r) (hr : r < 1) (hx0 : 0 < x0) (hx1 : x0 < 1) :
    H * (1 - r) * (Mi A B H r / D A B H r) / 2 ≤ H * (1 - r) / x0 - A * log (1 - x0) := by
  have hDr := D_pos hA hB (by linarith) hk hr0 hr.le
  have hD1 := D_pos hA hB (by linarith) hk zero_le_one le_rfl
  set q := Mi A B H r / D A B H r
  have hq : 0 ≤ q := div_nonneg (Mi_nonneg hr0 hr) hDr.le
  set Y := H * (1 - r) * q
  have hY : 0 ≤ Y := by have : 0 ≤ 1 - r := by linarith
                        positivity
  set m : ℕ := ⌈Y⌉₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hYm : Y ≤ m := by
    have := Nat.le_ceil Y
    simp only [m]; push_cast; linarith
  have t := tele hA hB hH hk hr0 hr m hm m le_rfl
  have e1 : r + (m:ℝ) * ((1 - r) / m) = 1 := by field_simp; ring
  rw [e1] at t
  set y := H * ((1 - r) / m) * q
  have hyY : y = Y / m := by simp only [y, Y]; field_simp
  have hy0 : 0 ≤ y := by rw [hyY]; positivity
  have hy1 : y ≤ 1 := by rw [hyY, div_le_one hmR]; exact hYm
  have low := D_lower (B := B) hA hB (by linarith) hk hr0 hr hx0 hx1
  set E := exp (-(H * (1 - r) / x0))
  set c := 1 - x0
  have hc : 0 < c := by simp [c]; linarith
  -- combine: D1 ≥ E c^A D1 (1+y)^m
  have comb : E * c ^ A * (1 + y) ^ m ≤ 1 := by
    have : D A B H r * (1 + y) ^ m ≤ D A B H 1 := t
    have h2 : E * (c ^ A * D A B H 1) * (1 + y) ^ m ≤ D A B H 1 :=
      le_trans (mul_le_mul_of_nonneg_right low (by positivity)) this
    have : (E * c ^ A * (1 + y) ^ m) * D A B H 1 ≤ 1 * D A B H 1 := by linarith
    exact le_of_mul_le_mul_right this hD1
  have hpos : 0 < E * c ^ A * (1 + y) ^ m := by positivity
  have hl := log_nonpos hpos.le comb
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_rpow hc, log_pow] at hl
  have hlog := log_lower hy0 hy1
  have : Y / 2 ≤ (m:ℝ) * log (1 + y) := by
    have := mul_le_mul_of_nonneg_left hlog hmR.le
    have e : (m:ℝ) * (y / 2) = Y / 2 := by rw [hyY]; field_simp
    linarith
  have e3 : -(H * (1 - r) / x0) = -(H * (1 - r) / x0) := rfl
  linarith

end MS
