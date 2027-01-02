import MS.Cheb

open MeasureTheory Set intervalIntegral Real

namespace MS

lemma g_nonneg {A B H r t : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ g A B H r t := by
  unfold g
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h2 : 0 ≤ 1 - r * t := by nlinarith [ht.1, ht.2]
  exact mul_nonneg (mul_nonneg (rpow_nonneg ht.1 _) (rpow_nonneg h1 _)) (rpow_nonneg h2 _)

lemma kern_id {a b H : ℝ} (ha : 0 < a) (hb : 0 < b) : a ^ (-H) * (a / b) ^ H = b ^ (-H) := by
  rw [div_rpow ha.le hb.le, rpow_neg ha.le, rpow_neg hb.le]
  have := (rpow_pos_of_pos ha H).ne'
  have := (rpow_pos_of_pos hb H).ne'
  field_simp

lemma g_eq_mul {A B H r t : ℝ} :
    g A B H r t = (t ^ (A - 1) * (1 - t) ^ (B - 1)) * (1 - r * t) ^ (-H) := rfl

/-- pointwise finite-difference inequality -/
lemma fd_pt {A B H r r' t : ℝ} (hH : 1 ≤ H) (_hr0 : 0 ≤ r) (hrr : r ≤ r') (hr' : r' ≤ 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    g A B H r t + H * (r' - r) * (g A B H r t * (t / (1 - r * t))) ≤ g A B H r' t := by
  obtain ⟨ht0, ht1⟩ := ht
  set W := t ^ (A - 1) * (1 - t) ^ (B - 1)
  have hW : 0 ≤ W := mul_nonneg (rpow_nonneg ht0.le _) (rpow_nonneg (by linarith) _)
  set a := 1 - r * t
  set b := 1 - r' * t
  have hb : 0 < b := by nlinarith
  have ha : 0 < a := by nlinarith
  have hba : b ≤ a := by nlinarith
  rw [g_eq_mul, g_eq_mul]
  have e := kern_id (H := H) ha hb
  have bern := one_add_mul_self_le_rpow_one_add (s := a / b - 1)
    (by have : 0 ≤ a / b := div_nonneg ha.le hb.le; linarith) hH
  rw [add_sub_cancel] at bern
  have h2 : (r' - r) * t / a ≤ a / b - 1 := by
    have : a / b - 1 = (r' - r) * t / b := by field_simp; ring
    rw [this]
    exact div_le_div_of_nonneg_left (by nlinarith) hb hba
  have hapos : 0 ≤ a ^ (-H) := rpow_nonneg ha.le _
  have : a ^ (-H) * (1 + H * ((r' - r) * t / a)) ≤ b ^ (-H) := by
    rw [← e]
    refine mul_le_mul_of_nonneg_left ?_ hapos
    nlinarith
  have hfin : W * a ^ (-H) + H * (r' - r) * (W * a ^ (-H) * (t / a)) =
      W * (a ^ (-H) * (1 + H * ((r' - r) * t / a))) := by ring
  rw [hfin]
  exact mul_le_mul_of_nonneg_left this hW

lemma fd {A B H r r' : ℝ} (hA : 0 < A) (hB : 0 < B) (hH : 1 ≤ H) (hk : 0 < B - 1 - H)
    (hr0 : 0 ≤ r) (hrr : r ≤ r') (hr' : r' ≤ 1) (hr1 : r < 1) :
    D A B H r + H * (r' - r) * Mi A B H r ≤ D A B H r' := by
  have ir' : IntervalIntegrable (g A B H r') volume 0 1 := by
    rcases eq_or_lt_of_le hr' with h | h
    · subst h; exact g1_int hA (by linarith) hk
    · exact g_int hA hB (by linarith) h
  unfold D Mi
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (g_int hA hB hr0 hr1)
    ((gt_int hA hB hr0 hr1).const_mul _)]
  exact integral_mono_on_of_le_Ioo zero_le_one ((g_int hA hB hr0 hr1).add
    ((gt_int hA hB hr0 hr1).const_mul _)) ir' fun t ht => fd_pt hH hr0 hrr hr' ht

lemma D_pos {A B H r : ℝ} (hA : 0 < A) (hB : 0 < B) (hH : 0 < H) (hk : 0 < B - 1 - H)
    (hr0 : 0 ≤ r) (hr : r ≤ 1) : 0 < D A B H r := by
  have ir : IntervalIntegrable (g A B H r) volume 0 1 := by
    rcases eq_or_lt_of_le hr with h | h
    · subst h; exact g1_int hA hH hk
    · exact g_int hA hB hr0 h
  exact intervalIntegral_pos_of_pos_on ir (fun t ht => g_pos hr ht) zero_lt_one

lemma Mi_nonneg {A B H r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) : 0 ≤ Mi A B H r := by
  refine integral_nonneg zero_le_one fun t ht => mul_nonneg (g_nonneg hr0 hr.le ht) ?_
  exact div_nonneg ht.1 (by nlinarith [ht.2])

/-- the ratio Mi/D is nondecreasing (correlation inequality) -/
lemma mono {A B H r r' : ℝ} (hA : 0 < A) (hB : 0 < B) (hH : 0 < H)
    (hr0 : 0 ≤ r) (hrr : r ≤ r') (hr' : r' < 1) :
    Mi A B H r * D A B H r' ≤ Mi A B H r' * D A B H r := by
  have hr1 : r < 1 := lt_of_le_of_lt hrr hr'
  set f : ℝ → ℝ := fun t => ((1 - r * t) / (1 - r' * t)) ^ H
  set h : ℝ → ℝ := fun t => t / (1 - r' * t)
  have pos' : ∀ t ∈ Icc (0:ℝ) 1, 0 < 1 - r' * t := fun t ht => by nlinarith [ht.1, ht.2]
  have pos : ∀ t ∈ Icc (0:ℝ) 1, 0 < 1 - r * t := fun t ht => by nlinarith [ht.1, ht.2]
  have hf : MonotoneOn f (Icc 0 1) := by
    intro s hs t ht hst
    have h1 := pos s hs; have h2 := pos' s hs; have h3 := pos t ht; have h4 := pos' t ht
    refine rpow_le_rpow (div_nonneg h1.le h2.le) ?_ hH.le
    rw [div_le_div_iff₀ h2 h4]; nlinarith
  have hh : MonotoneOn h (Icc 0 1) := by
    intro s hs t ht hst
    have h2 := pos' s hs; have h4 := pos' t ht
    show s / (1 - r' * s) ≤ t / (1 - r' * t)
    rw [div_le_div_iff₀ h2 h4]; nlinarith [hs.1]
  have eqf : EqOn (fun t => g A B H r t * f t) (g A B H r') (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [f, g_eq_mul]
    rw [mul_assoc, kern_id (pos t ht) (pos' t ht)]
  have eqfh : EqOn (fun t => g A B H r t * f t * h t)
      (fun t => g A B H r' t * (t / (1 - r' * t))) (uIcc 0 1) := by
    intro t ht
    have := eqf ht
    simp only at this
    simp only [h]
    rw [this]
  have i0 := g_int (H := H) hA hB hr0 hr1
  have i1 : IntervalIntegrable (fun t => g A B H r t * f t) volume 0 1 :=
    (g_int hA hB (hr0.trans hrr) hr').congr (by
      rw [uIoc_of_le zero_le_one]; intro t ht
      exact (eqf (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self ht)).symm)
  have i3 : IntervalIntegrable (fun t => g A B H r t * f t * h t) volume 0 1 :=
    (gt_int hA hB (hr0.trans hrr) hr').congr (by
      rw [uIoc_of_le zero_le_one]; intro t ht
      exact (eqfh (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self ht)).symm)
  have i2 : IntervalIntegrable (fun t => g A B H r t * h t) volume 0 1 := by
    refine i0.mul_continuousOn ?_
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact (continuousAt_id.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (pos' x hx).ne').continuousWithinAt
  have c := cheb (fun t ht => g_nonneg hr0 hr1.le ht) hf hh i0 i1 i2 i3
  rw [intervalIntegral.integral_congr eqf, intervalIntegral.integral_congr eqfh] at c
  have hMi : Mi A B H r ≤ ∫ t in (0:ℝ)..1, g A B H r t * h t := by
    refine integral_mono_on zero_le_one (gt_int hA hB hr0 hr1) i2 fun t ht => ?_
    refine mul_le_mul_of_nonneg_left ?_ (g_nonneg hr0 hr1.le ht)
    exact div_le_div_of_nonneg_left ht.1 (pos' t ht) (by nlinarith [ht.1])
  have hD : 0 ≤ D A B H r' := integral_nonneg zero_le_one fun t ht =>
    g_nonneg (hr0.trans hrr) hr'.le ht
  calc Mi A B H r * D A B H r' ≤ (∫ t in (0:ℝ)..1, g A B H r t * h t) * D A B H r' :=
        mul_le_mul_of_nonneg_right hMi hD
    _ = D A B H r' * (∫ t in (0:ℝ)..1, g A B H r t * h t) := by ring
    _ ≤ _ := c

end MS
