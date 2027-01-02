import Mathlib

open MeasureTheory Set intervalIntegral Real

namespace MS

/-- integrand of the denominator of (2.3) -/
noncomputable def g (A B H r t : ℝ) : ℝ := t ^ (A - 1) * (1 - t) ^ (B - 1) * (1 - r * t) ^ (-H)

noncomputable def D (A B H r : ℝ) : ℝ := ∫ t in (0:ℝ)..1, g A B H r t

noncomputable def Mi (A B H r : ℝ) : ℝ := ∫ t in (0:ℝ)..1, g A B H r t * (t / (1 - r * t))

lemma w_int {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IntervalIntegrable (fun t : ℝ => t ^ (A - 1) * (1 - t) ^ (B - 1)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (A - 1) * (1 - t) ^ (B - 1)) volume 0 (1/2) := by
    refine (intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have hx0 : (1:ℝ) - x ≠ 0 := by linarith [hx.2]
    exact ((continuousAt_const.sub continuousAt_id).rpow_const (f := fun x : ℝ => 1 - x) (Or.inl hx0)).continuousWithinAt
  have h2 : IntervalIntegrable (fun t : ℝ => t ^ (A - 1) * (1 - t) ^ (B - 1)) volume (1/2) 1 := by
    have hb : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (B - 1)) volume (1/2) 1 := by
      have := (intervalIntegrable_rpow' (a := (1:ℝ) - 1/2) (b := (1:ℝ) - 1) (r := B - 1) (by linarith)).comp_sub_left 1
      simp only [sub_sub_cancel] at this
      exact this
    refine hb.continuousOn_mul ?_
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact (continuousAt_id.rpow_const (Or.inl (by simp; linarith [hx.1]))).continuousWithinAt
  exact h1.trans h2

lemma kern_cont {H r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ContinuousOn (fun t : ℝ => (1 - r * t) ^ (-H)) (uIcc 0 1) := by
  intro x hx
  rw [uIcc_of_le (by norm_num)] at hx
  have : 0 < 1 - r * x := by nlinarith [hx.1, hx.2]
  exact ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const
    (Or.inl this.ne')).continuousWithinAt

lemma g_int {A B H r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr0 : 0 ≤ r) (hr : r < 1) :
    IntervalIntegrable (g A B H r) volume 0 1 :=
  (w_int hA hB).mul_continuousOn (kern_cont hr0 hr)

lemma gt_int {A B H r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr0 : 0 ≤ r) (hr : r < 1) :
    IntervalIntegrable (fun t => g A B H r t * (t / (1 - r * t))) volume 0 1 := by
  refine (g_int hA hB hr0 hr).mul_continuousOn ?_
  intro x hx
  rw [uIcc_of_le (by norm_num)] at hx
  have : 0 < 1 - r * x := by nlinarith [hx.1, hx.2]
  exact (continuousAt_id.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
    this.ne').continuousWithinAt

/-- at r = 1 -/
lemma g_one_eq {A B H t : ℝ} (hH : 0 < H) (hk : 0 < B - 1 - H) (ht : t ≤ 1) :
    g A B H 1 t = t ^ (A - 1) * (1 - t) ^ (B - 1 - H) := by
  unfold g
  rcases eq_or_lt_of_le ht with h | h
  · subst h; simp [Real.zero_rpow hk.ne', Real.zero_rpow (neg_ne_zero.mpr hH.ne')]
  · rw [one_mul, mul_assoc, ← Real.rpow_add (by linarith)]; ring_nf

lemma g1_int {A B H : ℝ} (hA : 0 < A) (hH : 0 < H) (hk : 0 < B - 1 - H) :
    IntervalIntegrable (g A B H 1) volume 0 1 := by
  have : IntervalIntegrable (fun t : ℝ => t ^ (A - 1) * (1 - t) ^ (B - 1 - H)) volume 0 1 := by
    refine (intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_
    exact ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hk.le)).continuousOn
  refine this.congr ?_
  rw [uIoc_of_le zero_le_one]
  intro t ht
  exact (g_one_eq hH hk ht.2).symm

lemma g_pos {A B H r t : ℝ} (hr : r ≤ 1) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < g A B H r t := by
  unfold g
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 - r * t := by nlinarith [ht.1, ht.2]
  have := ht.1
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos this _) (Real.rpow_pos_of_pos h1 _)) (Real.rpow_pos_of_pos h2 _)

end MS
