import MS.Basic

open MeasureTheory Set intervalIntegral Real

namespace MS

lemma cheb {μ f h : ℝ → ℝ} (hμ : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ μ t)
    (hf : MonotoneOn f (Icc 0 1)) (hh : MonotoneOn h (Icc 0 1))
    (i0 : IntervalIntegrable μ volume 0 1)
    (i1 : IntervalIntegrable (fun t => μ t * f t) volume 0 1)
    (i2 : IntervalIntegrable (fun t => μ t * h t) volume 0 1)
    (i3 : IntervalIntegrable (fun t => μ t * f t * h t) volume 0 1) :
    (∫ t in (0:ℝ)..1, μ t * f t) * (∫ t in (0:ℝ)..1, μ t * h t) ≤
      (∫ t in (0:ℝ)..1, μ t * f t * h t) * (∫ t in (0:ℝ)..1, μ t) := by
  set I0 := ∫ t in (0:ℝ)..1, μ t
  set If := ∫ t in (0:ℝ)..1, μ t * f t
  set Ih := ∫ t in (0:ℝ)..1, μ t * h t
  set Ifh := ∫ t in (0:ℝ)..1, μ t * f t * h t
  have inner : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ Ifh - h s * If - f s * Ih + f s * h s * I0 := by
    intro s hs
    have e : ∫ t in (0:ℝ)..1, μ t * ((f t - f s) * (h t - h s)) =
        Ifh - h s * If - f s * Ih + f s * h s * I0 := by
      have : (fun t => μ t * ((f t - f s) * (h t - h s))) =
          fun t => μ t * f t * h t - h s * (μ t * f t) - f s * (μ t * h t) + f s * h s * μ t := by
        funext t; ring
      rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      · exact i3
      · exact i1.const_mul _
      · exact i3.sub (i1.const_mul _)
      · exact i2.const_mul _
      · exact (i3.sub (i1.const_mul _)).sub (i2.const_mul _)
      · exact i0.const_mul _
    rw [← e]
    refine integral_nonneg zero_le_one fun t ht => mul_nonneg (hμ t ht) ?_
    rcases le_total t s with hts | hst
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf ht hs hts))
        (sub_nonpos.mpr (hh ht hs hts))
    · exact mul_nonneg (sub_nonneg.mpr (hf hs ht hst)) (sub_nonneg.mpr (hh hs ht hst))
  have outer : 0 ≤ ∫ s in (0:ℝ)..1, μ s * (Ifh - h s * If - f s * Ih + f s * h s * I0) :=
    integral_nonneg zero_le_one fun s hs => mul_nonneg (hμ s hs) (inner s hs)
  have e2 : ∫ s in (0:ℝ)..1, μ s * (Ifh - h s * If - f s * Ih + f s * h s * I0) =
      2 * (Ifh * I0 - If * Ih) := by
    have : (fun s => μ s * (Ifh - h s * If - f s * Ih + f s * h s * I0)) =
        fun s => Ifh * μ s - If * (μ s * h s) - Ih * (μ s * f s) + I0 * (μ s * f s * h s) := by
      funext s; ring
    rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · ring
    · exact i0.const_mul _
    · exact i2.const_mul _
    · exact (i0.const_mul _).sub (i2.const_mul _)
    · exact i1.const_mul _
    · exact ((i0.const_mul _).sub (i2.const_mul _)).sub (i1.const_mul _)
    · exact i3.const_mul _
  linarith

end MS
