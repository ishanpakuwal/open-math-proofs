import MS.Mono

open MeasureTheory Set intervalIntegral Real

namespace MS

/-- pointwise comparison with r = 1 on t ≤ 1 - x0 -/
lemma cmp_pt {A B H r x0 t : ℝ} (hH : 0 < H) (hr0 : 0 ≤ r) (hr : r ≤ 1) (hx0 : 0 < x0)
    (ht : t ∈ Ioo 0 (1 - x0)) :
    exp (-(H * (1 - r) / x0)) * g A B H 1 t ≤ g A B H r t := by
  obtain ⟨ht0, ht1⟩ := ht
  have h1t : x0 < 1 - t := by linarith
  have hpos1 : 0 < 1 - t := by linarith
  set ε := 1 - r
  have hε : 0 ≤ ε := by simp [ε]; linarith
  set W := t ^ (A - 1) * (1 - t) ^ (B - 1)
  have hW : 0 ≤ W := mul_nonneg (rpow_nonneg ht0.le _) (rpow_nonneg hpos1.le _)
  rw [g_eq_mul, g_eq_mul, one_mul]
  have ha : 0 < 1 - r * t := by nlinarith
  have hle : 1 - r * t ≤ (1 - t) * (1 + ε / x0) := by
    have : ε * t ≤ ε * (1 - t) / x0 := by
      rw [le_div_iff₀ hx0]
      have htx : t * x0 ≤ 1 - t := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left htx hε]
    have e : 1 - r * t = (1 - t) + ε * t := by simp [ε]; ring
    rw [e]
    have : (1 - t) * (1 + ε / x0) = (1 - t) + ε * (1 - t) / x0 := by field_simp
    linarith
  have hz : 0 ≤ ε / x0 := div_nonneg hε hx0.le
  have k1 : ((1 - t) * (1 + ε / x0)) ^ (-H) ≤ (1 - r * t) ^ (-H) :=
    rpow_le_rpow_of_nonpos ha hle (by linarith)
  rw [mul_rpow hpos1.le (by linarith)] at k1
  have k2 : exp (-(H * ε / x0)) ≤ (1 + ε / x0) ^ (-H) := by
    rw [rpow_neg (by linarith), show -(H * ε / x0) = -(ε / x0 * H) by ring, exp_neg, exp_mul]
    refine inv_anti₀ (rpow_pos_of_pos (by linarith) _) ?_
    exact rpow_le_rpow (by linarith) (by linarith [add_one_le_exp (ε / x0)]) hH.le
  have hp : 0 ≤ (1 - t) ^ (-H) := rpow_nonneg hpos1.le _
  calc exp (-(H * ε / x0)) * (W * (1 - t) ^ (-H))
      = W * ((1 - t) ^ (-H) * exp (-(H * ε / x0))) := by ring
    _ ≤ W * ((1 - t) ^ (-H) * (1 + ε / x0) ^ (-H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k2 hp) hW
    _ ≤ W * (1 - r * t) ^ (-H) := mul_le_mul_of_nonneg_left k1 hW

/-- substitution: ∫_0^c g(1,·) ≥ c^A D(1) -/
lemma subst_bound {A B H c : ℝ} (hA : 0 < A) (hH : 0 < H) (hk : 0 < B - 1 - H)
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    c ^ A * D A B H 1 ≤ ∫ t in (0:ℝ)..c, g A B H 1 t := by
  have hsub : ∫ t in (0:ℝ)..c, g A B H 1 t = c * ∫ s in (0:ℝ)..1, g A B H 1 (c * s) := by
    rw [intervalIntegral.integral_comp_mul_left (g A B H 1) hc0.ne', mul_zero, mul_one, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  rw [hsub]
  set k' := B - 1 - H
  have icomp : IntervalIntegrable (fun s => g A B H 1 (c * s)) volume 0 1 := by
    have : IntervalIntegrable (fun s : ℝ => c ^ (A - 1) * (s ^ (A - 1) * (1 - c * s) ^ k'))
        volume 0 1 := by
      refine ((intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_).const_mul _
      exact ((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
        (fun _ => Or.inr hk.le)).continuousOn
    refine this.congr ?_
    rw [uIoc_of_le zero_le_one]
    intro s hs
    simp only
    rw [g_one_eq hH hk (by nlinarith [hs.1, hs.2]), mul_rpow hc0.le hs.1.le]
    ring
  have hpt : ∀ s ∈ Ioo (0:ℝ) 1, c ^ (A - 1) * g A B H 1 s ≤ g A B H 1 (c * s) := by
    intro s hs
    rw [g_one_eq hH hk hs.2.le, g_one_eq hH hk (by nlinarith [hs.1, hs.2]),
      mul_rpow hc0.le hs.1.le]
    have : (1 - s) ^ k' ≤ (1 - c * s) ^ k' :=
      rpow_le_rpow (by linarith [hs.2]) (by nlinarith [hs.1]) hk.le
    have h0 : 0 ≤ c ^ (A - 1) * s ^ (A - 1) :=
      mul_nonneg (rpow_nonneg hc0.le _) (rpow_nonneg hs.1.le _)
    calc c ^ (A - 1) * (s ^ (A - 1) * (1 - s) ^ k') = (c ^ (A - 1) * s ^ (A - 1)) * (1 - s) ^ k' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this h0
  have hm := integral_mono_on_of_le_Ioo zero_le_one ((g1_int hA hH hk).const_mul (c ^ (A - 1)))
    icomp hpt
  rw [intervalIntegral.integral_const_mul] at hm
  have hcA : c ^ A = c * c ^ (A - 1) := by
    rw [← rpow_one_add' hc0.le (by linarith)]; ring_nf
  rw [hcA, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm hc0.le

/-- Step 3: lower bound for D(r) -/
lemma D_lower {A B H r x0 : ℝ} (hA : 0 < A) (hB : 0 < B) (hH : 0 < H) (hk : 0 < B - 1 - H)
    (hr0 : 0 ≤ r) (hr : r < 1) (hx0 : 0 < x0) (hx1 : x0 < 1) :
    exp (-(H * (1 - r) / x0)) * ((1 - x0) ^ A * D A B H 1) ≤ D A B H r := by
  have ir := g_int (H := H) hA hB hr0 hr
  have split : D A B H r = (∫ t in (0:ℝ)..(1 - x0), g A B H r t) +
      ∫ t in (1 - x0)..1, g A B H r t :=
    (integral_add_adjacent_intervals (ir.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)))
      (ir.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl))).symm
  have h2 : 0 ≤ ∫ t in (1 - x0)..1, g A B H r t :=
    integral_nonneg (by linarith) fun t ht => g_nonneg hr0 hr.le ⟨by linarith [ht.1], ht.2⟩
  have i1 : IntervalIntegrable (g A B H 1) volume 0 (1 - x0) :=
    (g1_int hA hH hk).mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith))
  have h1 : exp (-(H * (1 - r) / x0)) * ∫ t in (0:ℝ)..(1 - x0), g A B H 1 t ≤
      ∫ t in (0:ℝ)..(1 - x0), g A B H r t := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on_of_le_Ioo (by linarith) (i1.const_mul _)
      (ir.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)))
      fun t ht => cmp_pt hH hr0 hr.le hx0 ht
  have h3 := subst_bound (B := B) hA hH hk (c := 1 - x0) (by linarith) (by linarith)
  have he : 0 ≤ exp (-(H * (1 - r) / x0)) := (exp_pos _).le
  calc exp (-(H * (1 - r) / x0)) * ((1 - x0) ^ A * D A B H 1)
      ≤ exp (-(H * (1 - r) / x0)) * ∫ t in (0:ℝ)..(1 - x0), g A B H 1 t :=
        mul_le_mul_of_nonneg_left h3 he
    _ ≤ _ := h1
    _ ≤ _ := by rw [split]; linarith

end MS
