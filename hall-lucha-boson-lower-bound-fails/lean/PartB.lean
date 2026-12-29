import Mathlib

open Real

namespace HallLucha

lemma hasSum_exp_mul (c z : ℝ) :
    HasSum (fun k : ℕ => (c * z) ^ k / (Nat.factorial k)) (Real.exp (c * z)) := by
  rw [Real.exp_eq_exp_ℝ]
  have := NormedSpace.expSeries_div_hasSum_exp (c * z)
  simpa using this

/-- coefficient bound: for `k ≥ 2`, `2 κ^(2k) ≤ 1 + (N-1)^(1-2k)` with `κ² = N/(2(N-1))`. -/
lemma coef_nonneg (n : ℕ) (k : ℕ) (hk : 2 ≤ k) :
    2 * (((n + 3 : ℝ)) / (2 * (n + 2))) ^ k ≤ 1 + (n + 2 : ℝ) * (1 / ((n + 2 : ℝ) ^ 2)) ^ k := by
  have hpos : 0 ≤ (n + 2 : ℝ) * (1 / ((n + 2 : ℝ) ^ 2)) ^ k := by positivity
  set κ2 : ℝ := (n + 3 : ℝ) / (2 * (n + 2)) with hκ
  have k0 : 0 ≤ κ2 := by positivity
  have k1 : κ2 ≤ 3 / 4 := by rw [hκ, div_le_iff₀ (by positivity)]; nlinarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- N = 3: κ² = 3/4
    have : κ2 = 3 / 4 := by rw [hκ]; norm_num
    rw [this]
    rcases Nat.lt_or_ge k 3 with h | h
    · have : k = 2 := by omega
      subst this; norm_num
    · have : (3 / 4 : ℝ) ^ k ≤ (3 / 4) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      norm_num at this ⊢; nlinarith
  · -- N ≥ 4: κ² ≤ 2/3
    have k2 : κ2 ≤ 2 / 3 := by
      rw [hκ, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have : κ2 ^ k ≤ κ2 ^ 2 := pow_le_pow_of_le_one k0 (by linarith) hk
    have : κ2 ^ 2 ≤ (2 / 3) ^ 2 := pow_le_pow_left₀ k0 k2 2
    nlinarith

/-- The bracket along the ray: `f(z) = e^z + (N-1) e^{z/(N-1)²} - 2 e^{κ² z} - (N-2) > 0` for `z > 0`. -/
theorem bracket_pos (n : ℕ) (z : ℝ) (hz : 0 < z) :
    0 < Real.exp z + (n + 2 : ℝ) * Real.exp (z / (n + 2 : ℝ) ^ 2)
      - 2 * Real.exp (((n + 3 : ℝ) / (2 * (n + 2))) * z) - (n + 1 : ℝ) := by
  set κ2 : ℝ := (n + 3 : ℝ) / (2 * (n + 2)) with hκ
  set u : ℝ := 1 / (n + 2 : ℝ) ^ 2 with hu
  have h1 := hasSum_exp_mul 1 z
  have h2 := (hasSum_exp_mul u z).mul_left (n + 2 : ℝ)
  have h3 := (hasSum_exp_mul κ2 z).mul_left 2
  have h4 : HasSum (fun k : ℕ => if k = 0 then (n + 1 : ℝ) else 0) (n + 1 : ℝ) :=
    hasSum_ite_eq 0 _
  have H := ((h1.add h2).sub h3).sub h4
  have e2 : Real.exp (z / (n + 2 : ℝ) ^ 2) = Real.exp (u * z) := by rw [hu]; ring_nf
  simp only [one_mul] at H
  rw [e2]
  set T : ℕ → ℝ := fun k => z ^ k / (Nat.factorial k) + (n + 2 : ℝ) * ((u * z) ^ k / (Nat.factorial k))
      - 2 * ((κ2 * z) ^ k / (Nat.factorial k)) - (if k = 0 then (n + 1 : ℝ) else 0) with hT
  have Tform : ∀ k, 2 ≤ k → T k = z ^ k / (Nat.factorial k) *
      (1 + (n + 2 : ℝ) * u ^ k - 2 * κ2 ^ k) := by
    intro k hk
    simp only [hT, if_neg (by omega : k ≠ 0), mul_pow]; ring
  have T0 : T 0 = 0 := by simp [hT]; ring
  have T1 : T 1 = 0 := by
    simp only [hT, if_neg (by norm_num : (1:ℕ) ≠ 0), pow_one, Nat.factorial_one, Nat.cast_one,
      div_one, hu, hκ]
    field_simp; ring
  have Tnn : ∀ k, 0 ≤ T k := by
    intro k
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · rw [T0]
      · rw [T1]
    · rw [Tform k h]
      have := coef_nonneg n k h
      apply mul_nonneg (by positivity)
      rw [hu]; linarith
  have T3 : 0 < T 3 := by
    rw [Tform 3 (by norm_num)]
    apply mul_pos (by positivity)
    have hk1 : κ2 ≤ 3 / 4 := by rw [hκ, div_le_iff₀ (by positivity)]; nlinarith
    have : κ2 ^ 3 ≤ (3 / 4) ^ 3 := pow_le_pow_left₀ (by positivity) hk1 3
    have : 0 ≤ (n + 2 : ℝ) * u ^ 3 := by positivity
    nlinarith
  have := H.summable.tsum_pos Tnn 3 T3
  rw [H.tsum_eq] at this
  linarith


open MeasureTheory Set

/-- `h(s) = e^{-sm²} (1+2sa)^{-3/2} exp(x² sa/(1+2sa))`, the heat flow of `e^{-|X|²/2}`
divided by itself. -/
noncomputable def hfun (a m x s : ℝ) : ℝ :=
  Real.exp (-s * m ^ 2 - 3 / 2 * Real.log (1 + 2 * s * a) + x ^ 2 * (s * a / (1 + 2 * s * a)))

noncomputable def Kint (a m x s : ℝ) : ℝ := (1 - hfun a m x s) * s ^ (-(3 / 2 : ℝ))

/-- `K(x) = [√(aP²+m²) e^{-|X|²/2}] / e^{-|X|²/2}` at `|X| = x`, by subordination. -/
noncomputable def K (a m x : ℝ) : ℝ := (2 * Real.sqrt π)⁻¹ * ∫ s in Ioi 0, Kint a m x s

lemma g_abs_le (a m x s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) :
    |-s * m ^ 2 - 3 / 2 * Real.log (1 + 2 * s * a) + x ^ 2 * (s * a / (1 + 2 * s * a))|
      ≤ s * (m ^ 2 + 3 * a + a * x ^ 2) := by
  have h1 : 0 < 1 + 2 * s * a := by positivity
  have hl0 : 0 ≤ Real.log (1 + 2 * s * a) := Real.log_nonneg (by nlinarith)
  have hl1 : Real.log (1 + 2 * s * a) ≤ 2 * s * a := by
    have := Real.log_le_sub_one_of_pos h1; linarith
  have hq0 : 0 ≤ s * a / (1 + 2 * s * a) := by positivity
  have hq1 : s * a / (1 + 2 * s * a) ≤ s * a := by
    rw [div_le_iff₀ h1]; nlinarith [mul_nonneg hs ha.le]
  have hx : 0 ≤ x ^ 2 := sq_nonneg x
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg hx hq0, mul_le_mul_of_nonneg_left hq1 hx]

lemma one_sub_exp_abs_le (g A : ℝ) (hg : |g| ≤ A) : |1 - Real.exp g| ≤ A * Real.exp A := by
  have hA : 0 ≤ A := (abs_nonneg g).trans hg
  rw [abs_le] at hg
  have e1 := Real.add_one_le_exp g
  have e2 : Real.exp g ≤ Real.exp A := Real.exp_le_exp.mpr hg.2
  have e3 : Real.exp g - 1 ≤ g * Real.exp g := by
    have := Real.add_one_le_exp (-g)
    have h := Real.exp_pos g
    have : Real.exp (-g) * Real.exp g = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hA1 : 1 ≤ Real.exp A := Real.one_le_exp hA
  rw [abs_le]; constructor
  · -- 1 - e^g ≥ -(A e^A)
    have : g * Real.exp g ≤ A * Real.exp A := by
      rcases le_or_gt 0 g with h | h
      · exact mul_le_mul hg.2 e2 (Real.exp_pos g).le hA
      · nlinarith [Real.exp_pos g, Real.exp_pos A]
    linarith
  · nlinarith

lemma hfun_le (a m x s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) : hfun a m x s ≤ Real.exp (x ^ 2 / 2) := by
  unfold hfun; apply Real.exp_le_exp.mpr
  have h1 : 0 < 1 + 2 * s * a := by positivity
  have hl0 : 0 ≤ Real.log (1 + 2 * s * a) := Real.log_nonneg (by nlinarith)
  have hq : s * a / (1 + 2 * s * a) ≤ 1 / 2 := by
    rw [div_le_iff₀ h1]; linarith
  nlinarith [sq_nonneg x, sq_nonneg m, mul_le_mul_of_nonneg_left hq (sq_nonneg x), mul_nonneg hs (sq_nonneg m)]

lemma Kint_cont (a m x : ℝ) (ha : 0 < a) : ContinuousOn (Kint a m x) (Ioi 0) := by
  have h1 : ∀ s ∈ Ioi (0:ℝ), 1 + 2 * s * a ≠ 0 := by
    intro s hs; have : (0:ℝ) < s := hs; positivity
  have hlog : ContinuousOn (fun s : ℝ => Real.log (1 + 2 * s * a)) (Ioi 0) :=
    ContinuousOn.log (continuousOn_const.add ((continuousOn_const.mul continuousOn_id).mul
      continuousOn_const)) h1
  have hq : ContinuousOn (fun s : ℝ => s * a / (1 + 2 * s * a)) (Ioi 0) :=
    ContinuousOn.div (continuousOn_id.mul continuousOn_const) (continuousOn_const.add
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)) h1
  have hr : ContinuousOn (fun s : ℝ => s ^ (-(3 / 2 : ℝ))) (Ioi 0) :=
    fun s hs => (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hs))).continuousWithinAt
  have : Kint a m x = fun s => (1 - Real.exp (-s * m ^ 2 - 3 / 2 * Real.log (1 + 2 * s * a)
      + x ^ 2 * (s * a / (1 + 2 * s * a)))) * s ^ (-(3 / 2 : ℝ)) := rfl
  rw [this]
  refine ContinuousOn.mul (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn ?_)) hr
  exact ((continuousOn_id.neg.mul continuousOn_const).sub (continuousOn_const.mul hlog)).add
    (continuousOn_const.mul hq)

lemma Kint_integrable (a m x : ℝ) (ha : 0 < a) : IntegrableOn (Kint a m x) (Ioi 0) := by
  have split : Ioi (0:ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext s; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]; constructor
    · intro h; by_cases h1 : s < 1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr (not_lt.mp h1)
    · rintro (h | h) <;> [exact h.1; linarith]
  rw [split]
  set A := m ^ 2 + 3 * a + a * x ^ 2
  refine IntegrableOn.union ?_ ?_
  · -- near 0: |Kint| ≤ A e^A s^{-1/2}
    have hi : IntegrableOn (fun s : ℝ => A * Real.exp A * s ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).2 (by norm_num)).const_mul _
    refine hi.mono' ?_ ?_
    · exact ((Kint_cont a m x ha).mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs => ?_)
      have hs0 : 0 < s := hs.1
      have hs1 : s < 1 := hs.2
      unfold Kint
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
      have hg := g_abs_le a m x s ha hs0.le
      have hA : 0 ≤ A := by positivity
      have b1 : |1 - hfun a m x s| ≤ (s * A) * Real.exp (s * A) := one_sub_exp_abs_le _ _ hg
      have b2 : (s * A) * Real.exp (s * A) ≤ s * (A * Real.exp A) := by
        have : Real.exp (s * A) ≤ Real.exp A :=
          Real.exp_le_exp.mpr (by nlinarith)
        have := mul_le_mul_of_nonneg_left this (mul_nonneg hs0.le hA)
        linarith [show s * (A * Real.exp A) = s * A * Real.exp A by ring]
      have e : s * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_one_add' hs0.le (by norm_num)]; norm_num
      calc |1 - hfun a m x s| * s ^ (-(3 / 2 : ℝ)) ≤ s * (A * Real.exp A) * s ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (b1.trans b2) (Real.rpow_pos_of_pos hs0 _).le
        _ = A * Real.exp A * s ^ (-(1 / 2 : ℝ)) := by rw [← e]; ring
  · -- at ∞: |Kint| ≤ (1 + e^{x²/2}) s^{-3/2}
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hi : IntegrableOn (fun s : ℝ => (1 + Real.exp (x ^ 2 / 2)) * s ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _
    refine hi.mono' ?_ ?_
    · exact ((Kint_cont a m x ha).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
      have hs0 : (0:ℝ) < s := by have : (1:ℝ) < s := hs; linarith
      unfold Kint
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
      have h0 : 0 < hfun a m x s := Real.exp_pos _
      have := hfun_le a m x s ha hs0.le
      have : |1 - hfun a m x s| ≤ 1 + Real.exp (x ^ 2 / 2) := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right this (Real.rpow_pos_of_pos hs0 _).le


/-- Along the ray `ρ = t b̂₁ ⊗ e`, the defect `W = Σ_i K(|b̂_i·ρ|) - (2/(N-1)) Σ_{i<j} K(|b̂_ij·ρ|)`
equals this combination; it is strictly negative for every `t > 0` (`N = n + 3 ≥ 3`). -/
theorem W_ray_neg (n : ℕ) (a m t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    K a m t + (n + 2 : ℝ) * K a m (t / (n + 2)) - 2 * K a m (Real.sqrt ((n + 3 : ℝ) / (2 * (n + 2))) * t)
      - (n + 1 : ℝ) * K a m 0 < 0 := by
  set κ2 : ℝ := (n + 3 : ℝ) / (2 * (n + 2)) with hκ
  have I := fun x => Kint_integrable a m x ha
  unfold K
  have comb : K a m t + (n + 2 : ℝ) * K a m (t / (n + 2)) - 2 * K a m (Real.sqrt κ2 * t)
      - (n + 1 : ℝ) * K a m 0 = (2 * Real.sqrt π)⁻¹ * ∫ s in Ioi 0,
        (Kint a m t s + (n + 2 : ℝ) * Kint a m (t / (n + 2)) s - 2 * Kint a m (Real.sqrt κ2 * t) s
          - (n + 1 : ℝ) * Kint a m 0 s) := by
    unfold K
    rw [integral_sub, integral_sub, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
    · ring
    · exact I t
    · exact (I _).const_mul _
    · exact (I t).add ((I _).const_mul _)
    · exact (I _).const_mul _
    · exact ((I t).add ((I _).const_mul _)).sub ((I _).const_mul _)
    · exact (I _).const_mul _
  show K a m t + (n + 2 : ℝ) * K a m (t / (n + 2)) - 2 * K a m (Real.sqrt κ2 * t)
      - (n + 1 : ℝ) * K a m 0 < 0
  rw [comb]
  have neg : ∀ s ∈ Ioi (0:ℝ), Kint a m t s + (n + 2 : ℝ) * Kint a m (t / (n + 2)) s
      - 2 * Kint a m (Real.sqrt κ2 * t) s - (n + 1 : ℝ) * Kint a m 0 s < 0 := by
    intro s hs
    have hs0 : (0:ℝ) < s := hs
    set B := -s * m ^ 2 - 3 / 2 * Real.log (1 + 2 * s * a)
    set u := s * a / (1 + 2 * s * a)
    have hu : 0 < u := by positivity
    have hz : 0 < t ^ 2 * u := by positivity
    have hb := bracket_pos n (t ^ 2 * u) hz
    have e : Kint a m t s + (n + 2 : ℝ) * Kint a m (t / (n + 2)) s
        - 2 * Kint a m (Real.sqrt κ2 * t) s - (n + 1 : ℝ) * Kint a m 0 s
        = -(s ^ (-(3 / 2 : ℝ)) * Real.exp B * (Real.exp (t ^ 2 * u)
          + (n + 2 : ℝ) * Real.exp (t ^ 2 * u / (n + 2 : ℝ) ^ 2)
          - 2 * Real.exp (κ2 * (t ^ 2 * u)) - (n + 1 : ℝ))) := by
      have hK : ∀ x, Kint a m x s = (1 - Real.exp B * Real.exp (x ^ 2 * u)) * s ^ (-(3 / 2 : ℝ)) := by
        intro x; simp only [Kint, hfun, B, u]; rw [← Real.exp_add]
      rw [hK, hK, hK, hK]
      have s1 : (Real.sqrt κ2 * t) ^ 2 * u = κ2 * (t ^ 2 * u) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have s2 : (t / (n + 2 : ℝ)) ^ 2 * u = t ^ 2 * u / (n + 2 : ℝ) ^ 2 := by rw [div_pow]; ring
      have s3 : (0:ℝ) ^ 2 * u = 0 := by ring
      rw [s1, s2, s3, Real.exp_zero]
      ring
    rw [e]
    have : 0 < s ^ (-(3 / 2 : ℝ)) * Real.exp B := mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.exp_pos _)
    have := mul_pos this hb
    linarith
  have hint : IntegrableOn (fun s => Kint a m t s + (n + 2 : ℝ) * Kint a m (t / (n + 2)) s
      - 2 * Kint a m (Real.sqrt κ2 * t) s - (n + 1 : ℝ) * Kint a m 0 s) (Ioi 0) :=
    (((I t).add ((I _).const_mul _)).sub ((I _).const_mul _)).sub ((I _).const_mul _)
  have pos : 0 < ∫ s in Ioi 0, -(Kint a m t s + (n + 2 : ℝ) * Kint a m (t / (n + 2)) s
      - 2 * Kint a m (Real.sqrt κ2 * t) s - (n + 1 : ℝ) * Kint a m 0 s) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have : Function.support (fun s => -(Kint a m t s + (n + 2 : ℝ) * Kint a m (t / (n + 2)) s
          - 2 * Kint a m (Real.sqrt κ2 * t) s - (n + 1 : ℝ) * Kint a m 0 s)) ∩ Ioi 0 = Ioi 0 := by
        ext s; constructor
        · exact fun h => h.2
        · intro h; refine ⟨?_, h⟩; simp only [Function.mem_support]; linarith [neg s h]
      rw [this]; simp
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall fun s hs => by simp only [Pi.zero_apply]; linarith [neg s hs]
    · exact hint.neg
  rw [integral_neg] at pos
  have : 0 < (2 * Real.sqrt π)⁻¹ := by positivity
  nlinarith

abbrev E3 := EuclideanSpace ℝ (Fin 3)


lemma gauss_shift (b : ℝ) (hb : 0 < b) (x : E3) :
    ∫ y : E3, Real.exp (-b * ‖y‖ ^ 2 + inner ℝ x y) = (π / b) ^ (3 / 2 : ℝ) * Real.exp (‖x‖ ^ 2 / (4 * b)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E3) (b := (b : ℂ))
    (by simpa using hb) 1 x
  have fr : Module.finrank ℝ E3 = 3 := by simp
  rw [fr] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  convert h using 1
  · congr 1; funext y; push_cast; ring_nf
  · rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf


/-- Heat kernel of `e^{-s a P²}` on `ℝ³`. -/
noncomputable def kern (a s : ℝ) (z : E3) : ℝ :=
  (4 * π * s * a) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖z‖ ^ 2 / (4 * s * a))

lemma kern_nonneg (a s : ℝ) (z : E3) (ha : 0 < a) (hs : 0 < s) : 0 ≤ kern a s z := by
  unfold kern; positivity

lemma kern_neg (a s : ℝ) (z : E3) : kern a s (-z) = kern a s z := by simp [kern]

/-- Heat flow of the Gaussian `e^{-|x|²/2}`. -/
lemma heat_gauss (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (x : E3) :
    ∫ y : E3, kern a s (x - y) * Real.exp (-‖y‖ ^ 2 / 2) =
      Real.exp (-‖x‖ ^ 2 / 2) * ((1 + 2 * s * a) ^ (-(3 / 2 : ℝ)) *
        Real.exp (‖x‖ ^ 2 * (s * a / (1 + 2 * s * a)))) := by
  set b : ℝ := 1 / (4 * s * a) + 1 / 2 with hb
  have hb0 : 0 < b := by positivity
  have key : ∀ y : E3, kern a s (x - y) * Real.exp (-‖y‖ ^ 2 / 2) =
      (4 * π * s * a) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * s * a)) *
        Real.exp (-b * ‖y‖ ^ 2 + inner ℝ ((1 / (2 * s * a)) • x) y) := by
    intro y
    unfold kern
    have hn : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
    rw [hn, mul_assoc, ← Real.exp_add]
    conv_rhs => rw [mul_assoc, ← Real.exp_add]
    rw [inner_smul_left]
    congr 2
    simp only [hb, conj_trivial]
    field_simp; ring
  simp_rw [key]
  rw [integral_const_mul, gauss_shift b hb0]
  have hns : ‖(1 / (2 * s * a)) • x‖ ^ 2 = (1 / (2 * s * a)) ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hns]
  have h1 : 0 < 1 + 2 * s * a := by positivity
  -- constants
  have c1 : (4 * π * s * a) ^ (-(3 / 2 : ℝ)) * (π / b) ^ (3 / 2 : ℝ) = (1 + 2 * s * a) ^ (-(3 / 2 : ℝ)) := by
    have : π / b = (4 * π * s * a) / (1 + 2 * s * a) := by
      rw [hb]; field_simp; ring
    rw [this, Real.div_rpow (by positivity) h1.le, Real.rpow_neg (by positivity), Real.rpow_neg h1.le]
    have : (0:ℝ) < (4 * π * s * a) ^ (3 / 2 : ℝ) := by positivity
    field_simp
  have c2 : -‖x‖ ^ 2 / (4 * s * a) + (1 / (2 * s * a)) ^ 2 * ‖x‖ ^ 2 / (4 * b) =
      -‖x‖ ^ 2 / 2 + ‖x‖ ^ 2 * (s * a / (1 + 2 * s * a)) := by
    rw [hb]; field_simp; ring
  calc (4 * π * s * a) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * s * a)) *
        ((π / b) ^ (3 / 2 : ℝ) * Real.exp ((1 / (2 * s * a)) ^ 2 * ‖x‖ ^ 2 / (4 * b)))
      = ((4 * π * s * a) ^ (-(3 / 2 : ℝ)) * (π / b) ^ (3 / 2 : ℝ)) *
        Real.exp (-‖x‖ ^ 2 / (4 * s * a) + (1 / (2 * s * a)) ^ 2 * ‖x‖ ^ 2 / (4 * b)) := by
          rw [Real.exp_add]; ring
    _ = _ := by rw [c1, c2, Real.exp_add]; ring


lemma amgm_pt (p q u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    2 * (p * q) ≤ p ^ 2 * v / u + q ^ 2 * u / v := by
  rw [div_add_div _ _ hu.ne' hv.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (p * v - q * u)]

/-- Symmetric-kernel inequality: `∬ k(x-y) ψ(x)ψ(y) ≤ ∬ k(x-y) ψ(x)² φ(y)/φ(x)`. -/
lemma kernel_amgm (k : E3 → ℝ) (hk0 : ∀ z, 0 ≤ k z) (hks : ∀ z, k (-z) = k z)
    (φ ψ : E3 → ℝ) (hφ : ∀ x, 0 < φ x)
    (hHm : AEStronglyMeasurable (fun p : E3 × E3 => k (p.1 - p.2) * (ψ p.1 * ψ p.2)) (volume.prod volume))
    (hI : Integrable (fun p : E3 × E3 => k (p.1 - p.2) * (ψ p.1 ^ 2 * φ p.2 / φ p.1))
      (volume.prod volume)) :
    ∫ p : E3 × E3, k (p.1 - p.2) * (ψ p.1 * ψ p.2) ∂(volume.prod volume) ≤
      ∫ p : E3 × E3, k (p.1 - p.2) * (ψ p.1 ^ 2 * φ p.2 / φ p.1) ∂(volume.prod volume) := by
  set F := fun p : E3 × E3 => k (p.1 - p.2) * (ψ p.1 ^ 2 * φ p.2 / φ p.1)
  set G := fun p : E3 × E3 => k (p.1 - p.2) * (ψ p.2 ^ 2 * φ p.1 / φ p.2)
  have hG : Integrable G (volume.prod volume) := by
    have := hI.swap
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [F, G, Function.comp, Prod.fst_swap, Prod.snd_swap]
    rw [← hks, neg_sub]
  have hGF : ∫ p, G p ∂(volume.prod volume) = ∫ p, F p ∂(volume.prod volume) := by
    rw [← integral_prod_swap]
    congr 1; funext p
    simp only [F, G, Prod.fst_swap, Prod.snd_swap]
    rw [← hks, neg_sub]
  have bound : ∀ p : E3 × E3, k (p.1 - p.2) * (ψ p.1 * ψ p.2) ≤ (F p + G p) / 2 := by
    intro p
    simp only [F, G]
    have := amgm_pt (ψ p.1) (ψ p.2) (φ p.1) (φ p.2) (hφ _) (hφ _)
    have hk := hk0 (p.1 - p.2)
    nlinarith [mul_le_mul_of_nonneg_left this hk]
  have habs : ∀ p : E3 × E3, |k (p.1 - p.2) * (ψ p.1 * ψ p.2)| ≤ (F p + G p) / 2 := by
    intro p
    have := amgm_pt (-ψ p.1) (ψ p.2) (φ p.1) (φ p.2) (hφ _) (hφ _)
    have hk := hk0 (p.1 - p.2)
    rw [abs_le]; constructor
    · simp only [F, G]
      have h2 := mul_le_mul_of_nonneg_left this hk
      rw [neg_sq] at h2
      nlinarith
    · exact bound p
  have hFG : Integrable (fun p => (F p + G p) / 2) (volume.prod volume) := (hI.add hG).div_const 2
  have hH : Integrable (fun p : E3 × E3 => k (p.1 - p.2) * (ψ p.1 * ψ p.2)) (volume.prod volume) :=
    hFG.mono' hHm (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact habs p)
  calc ∫ p, k (p.1 - p.2) * (ψ p.1 * ψ p.2) ∂(volume.prod volume)
      ≤ ∫ p, (F p + G p) / 2 ∂(volume.prod volume) := integral_mono hH hFG bound
    _ = ∫ p, F p ∂(volume.prod volume) := by
        rw [integral_div, integral_add hI hG, hGF]; ring


/-- the Gaussian `g(x) = e^{-|x|²/2}` -/
noncomputable def gss (x : E3) : ℝ := Real.exp (-‖x‖ ^ 2 / 2)

/-- `⟨ψ, P_s ψ⟩` with `P_s` the heat semigroup `e^{-s a P²}` (explicit Gaussian kernel). -/
noncomputable def Pform (a s : ℝ) (ψ : E3 → ℝ) : ℝ :=
  ∫ p : E3 × E3, kern a s (p.1 - p.2) * (ψ p.1 * ψ p.2) ∂(volume.prod volume)

/-- Kinetic form `⟨ψ, √(aP²+m²) ψ⟩` by subordination. -/
noncomputable def Tform (a m : ℝ) (ψ : E3 → ℝ) : ℝ :=
  (2 * Real.sqrt π)⁻¹ * ∫ s in Ioi 0, s ^ (-(3 / 2 : ℝ)) *
    ((∫ x, ψ x ^ 2) - Real.exp (-s * m ^ 2) * Pform a s ψ)

lemma hfun_eq (a m s : ℝ) (ha : 0 < a) (hs : 0 < s) (x : E3) :
    hfun a m ‖x‖ s = Real.exp (-s * m ^ 2) * ((1 + 2 * s * a) ^ (-(3 / 2 : ℝ)) *
      Real.exp (‖x‖ ^ 2 * (s * a / (1 + 2 * s * a)))) := by
  have h1 : 0 < 1 + 2 * s * a := by positivity
  unfold hfun
  rw [Real.rpow_def_of_pos h1, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma kern_cont (a s : ℝ) : Continuous (kern a s) := by unfold kern; fun_prop

/-- **One-body lower bound** (`E_c^L ≥ 0` for our potential): `⟨ψ, √(aP²+m²) ψ⟩ ≥ ∫ K(|x|) ψ²`,
for every `ψ` satisfying the integrability conditions below. -/
theorem kinetic_ge_K (a m : ℝ) (ha : 0 < a) (ψ : E3 → ℝ) (hψ : Measurable ψ)
    (h2 : Integrable (fun x => ψ x ^ 2))
    (hT : IntegrableOn (fun s => s ^ (-(3 / 2 : ℝ)) *
      ((∫ x, ψ x ^ 2) - Real.exp (-s * m ^ 2) * Pform a s ψ)) (Ioi 0))
    (hJ : Integrable (fun p : ℝ × E3 => Kint a m ‖p.2‖ p.1 * ψ p.2 ^ 2)
      ((volume.restrict (Ioi 0)).prod volume))
    (hR : ∀ s, 0 < s → Integrable (fun p : E3 × E3 => kern a s (p.1 - p.2) *
      (ψ p.1 ^ 2 * gss p.2 / gss p.1)) (volume.prod volume)) :
    ∫ x, K a m ‖x‖ * ψ x ^ 2 ≤ Tform a m ψ := by
  have gpos : ∀ x, 0 < gss x := fun x => Real.exp_pos _
  -- step 1: the comparison integral
  have step1 : ∀ s, 0 < s → ∫ p : E3 × E3, kern a s (p.1 - p.2) * (ψ p.1 ^ 2 * gss p.2 / gss p.1)
      ∂(volume.prod volume) = ∫ x, ψ x ^ 2 * ((1 + 2 * s * a) ^ (-(3 / 2 : ℝ)) *
        Real.exp (‖x‖ ^ 2 * (s * a / (1 + 2 * s * a)))) := by
    intro s hs
    rw [integral_prod _ (hR s hs)]
    congr 1; funext x
    have : ∀ y, kern a s (x - y) * (ψ x ^ 2 * gss y / gss x) =
        (ψ x ^ 2 / gss x) * (kern a s (x - y) * Real.exp (-‖y‖ ^ 2 / 2)) := by
      intro y; simp only [gss]; ring
    simp_rw [this]
    rw [integral_const_mul, heat_gauss a s ha hs x]
    simp only [gss]; field_simp
  -- step 2: pointwise-in-s inequality
  have step2 : ∀ s, 0 < s → ∫ x, Kint a m ‖x‖ s * ψ x ^ 2 ≤
      s ^ (-(3 / 2 : ℝ)) * ((∫ x, ψ x ^ 2) - Real.exp (-s * m ^ 2) * Pform a s ψ) := by
    intro s hs
    have hm : AEStronglyMeasurable (fun p : E3 × E3 => kern a s (p.1 - p.2) * (ψ p.1 * ψ p.2))
        (volume.prod volume) :=
      (((kern_cont a s).measurable.comp (measurable_fst.sub measurable_snd)).mul
        ((hψ.comp measurable_fst).mul (hψ.comp measurable_snd))).aestronglyMeasurable
    have am := kernel_amgm (kern a s) (fun z => kern_nonneg a s z ha hs) (kern_neg a s)
      gss ψ gpos hm (hR s hs)
    rw [step1 s hs] at am
    have hint : Integrable (fun x => ψ x ^ 2 * ((1 + 2 * s * a) ^ (-(3 / 2 : ℝ)) *
        Real.exp (‖x‖ ^ 2 * (s * a / (1 + 2 * s * a))))) := by
      have := (hR s hs).integral_prod_left
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only
      have e : ∀ y, kern a s (x - y) * (ψ x ^ 2 * gss y / gss x) =
          (ψ x ^ 2 / gss x) * (kern a s (x - y) * Real.exp (-‖y‖ ^ 2 / 2)) := by
        intro y; simp only [gss]; ring
      simp_rw [e]
      rw [integral_const_mul, heat_gauss a s ha hs x]
      simp only [gss]; field_simp
    have e2 : ∀ x, Kint a m ‖x‖ s * ψ x ^ 2 = s ^ (-(3 / 2 : ℝ)) * (ψ x ^ 2 -
        Real.exp (-s * m ^ 2) * (ψ x ^ 2 * ((1 + 2 * s * a) ^ (-(3 / 2 : ℝ)) *
          Real.exp (‖x‖ ^ 2 * (s * a / (1 + 2 * s * a)))))) := by
      intro x; unfold Kint; rw [hfun_eq a m s ha hs x]; ring
    simp_rw [e2]
    rw [integral_const_mul, integral_sub h2 (hint.const_mul _), integral_const_mul]
    have hsp : 0 < s ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hs _
    apply mul_le_mul_of_nonneg_left _ hsp.le
    have := mul_le_mul_of_nonneg_left am (Real.exp_pos (-s * m ^ 2)).le
    unfold Pform; linarith
  -- step 3: integrate over s, then Fubini
  have hL : IntegrableOn (fun s => ∫ x, Kint a m ‖x‖ s * ψ x ^ 2) (Ioi 0) := hJ.integral_prod_left
  have step3 := setIntegral_mono_on hL hT measurableSet_Ioi step2
  have fub : ∫ s in Ioi 0, ∫ x, Kint a m ‖x‖ s * ψ x ^ 2 = ∫ x, ∫ s in Ioi 0, Kint a m ‖x‖ s * ψ x ^ 2 :=
    integral_integral_swap hJ
  rw [fub] at step3
  have : ∀ x, ∫ s in Ioi 0, Kint a m ‖x‖ s * ψ x ^ 2 = (2 * Real.sqrt π) * (K a m ‖x‖ * ψ x ^ 2) := by
    intro x; rw [integral_mul_const]; unfold K; field_simp
  simp_rw [this] at step3
  rw [integral_const_mul] at step3
  unfold Tform
  have hp : 0 < 2 * Real.sqrt π := by positivity
  rw [← mul_le_mul_iff_of_pos_left hp, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  exact step3


/-! ### The defect `W` at an explicit centre-of-mass configuration -/

lemma sym_pair_sum {M : ℕ} (G : Fin M → Fin M → ℝ) (hG : ∀ i j, G i j = G j i) :
    2 * (∑ i, ∑ j, if i < j then G i j else 0) = (∑ i, ∑ j, G i j) - ∑ i, G i i := by
  have split : ∀ i j, G i j = (if i < j then G i j else 0) + (if j < i then G i j else 0)
      + (if i = j then G i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le]
  have e1 : ∑ i, ∑ j, G i j = ∑ i, ∑ j, ((if i < j then G i j else 0) + (if j < i then G i j else 0)
      + (if i = j then G i j else 0)) := by
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; exact split i j
  have e2 : ∑ i, ∑ j, (if j < i then G i j else 0) = ∑ i, ∑ j, (if i < j then G i j else 0) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl
    intro j _; split_ifs <;> simp [hG]
  have e3 : ∑ i, ∑ j, (if i = j then G i j else 0) = ∑ i, G i i := by simp
  simp only [Finset.sum_add_distrib] at e1
  rw [e1, e2, e3]; ring

/-- `W(r) = Σ_i K(|r_i|/√a) - (2/(N-1)) Σ_{i<j} K(|r_i - r_j|/√2)`, `a = (N-1)/N`,
for a configuration in the centre-of-mass frame (`r_i = b_i·ρ`). This is `HΨ/Ψ` in Step 3. -/
noncomputable def Wfun (n : ℕ) (m : ℝ) (r : Fin (n + 3) → E3) : ℝ :=
  let a : ℝ := (n + 2) / (n + 3)
  (∑ i, K a m (‖r i‖ / Real.sqrt a)) - (2 / (n + 2 : ℝ)) *
    ∑ i, ∑ j, if i < j then K a m (‖r i - r j‖ / Real.sqrt 2) else 0

/-- unit vector -/
noncomputable def e0 : E3 := EuclideanSpace.single 0 1

/-- the configuration `ρ = t b̂₁ ⊗ e` in particle coordinates. -/
noncomputable def rconf (n : ℕ) (t : ℝ) : Fin (n + 3) → E3 :=
  let a : ℝ := (n + 2) / (n + 3)
  fun i => if i = 0 then (t * Real.sqrt a) • e0 else (-(t / ((n + 3) * Real.sqrt a))) • e0

lemma norm_e0' : ‖e0‖ = 1 := by simp [e0]

lemma sqrt_a_facts (n : ℕ) :
    0 < Real.sqrt ((n + 2 : ℝ) / (n + 3)) ∧ Real.sqrt ((n + 2 : ℝ) / (n + 3)) ^ 2 = (n + 2) / (n + 3) :=
  ⟨Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩

theorem rconf_sum (n : ℕ) (t : ℝ) : ∑ i, rconf n t i = 0 := by
  obtain ⟨h0, h2⟩ := sqrt_a_facts n
  set q := Real.sqrt ((n + 2 : ℝ) / (n + 3))
  rw [Fin.sum_univ_succ]
  have : ∀ i : Fin (n + 2), rconf n t i.succ = (-(t / ((n + 3) * q))) • e0 := by
    intro i; simp [rconf, Fin.succ_ne_zero, q]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have r0 : rconf n t 0 = (t * q) • e0 := by simp [rconf, q]
  rw [r0, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul]
  have : t * q + ((n + 2 : ℕ) : ℝ) * -(t / ((n + 3) * q)) = 0 := by
    have h3 : q ^ 2 * (n + 3) = n + 2 := by rw [h2]; field_simp
    push_cast
    field_simp
    linear_combination t * h3
  rw [this, zero_smul]

/-- **`W < 0` at the configuration `ρ = t b̂₁ ⊗ e`, for every `N ≥ 3`, `m`, `t > 0`.** -/
theorem W_rconf_neg (n : ℕ) (m t : ℝ) (ht : 0 < t) : Wfun n m (rconf n t) < 0 := by
  obtain ⟨h0, h2⟩ := sqrt_a_facts n
  set a : ℝ := (n + 2) / (n + 3) with ha_def
  have ha : 0 < a := by positivity
  set q := Real.sqrt a with hq
  have na : (n + 3 : ℝ) * a = n + 2 := by rw [ha_def]; field_simp
  have r0 : rconf n t 0 = (t * q) • e0 := by simp [rconf, q, a]
  have rs : ∀ i : Fin (n + 2), rconf n t i.succ = (-(t / ((n + 3) * q))) • e0 := by
    intro i; simp [rconf, Fin.succ_ne_zero, q, a]
  -- norms
  have n0 : ‖rconf n t 0‖ / q = t := by
    rw [r0, norm_smul, norm_e0', mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  have ns : ∀ i : Fin (n + 2), ‖rconf n t i.succ‖ / q = t / (n + 2) := by
    intro i; rw [rs, norm_smul, norm_e0', mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    have hh : q * q = a := by rw [← sq]; exact h2
    rw [mul_assoc ((n:ℝ) + 3) q q, hh, na]
  have n0s : ∀ i : Fin (n + 2), ‖rconf n t 0 - rconf n t i.succ‖ / Real.sqrt 2 =
      Real.sqrt ((n + 3 : ℝ) / (2 * (n + 2))) * t := by
    intro i
    rw [r0, rs, ← sub_smul, norm_smul, norm_e0', mul_one, Real.norm_eq_abs]
    have hv : t * q - -(t / ((n + 3) * q)) = t / q := by
      field_simp; nlinarith [h2, na]
    rw [hv, abs_of_pos (by positivity)]
    have : Real.sqrt ((n + 3 : ℝ) / (2 * (n + 2))) = 1 / (q * Real.sqrt 2) := by
      rw [hq, ← Real.sqrt_mul ha.le, ha_def, eq_div_iff (by positivity), ← Real.sqrt_mul (by positivity)]
      rw [show (n + 3 : ℝ) / (2 * (n + 2)) * ((n + 2) / (n + 3) * 2) = 1 by field_simp]
      simp
    rw [this]; field_simp
  have nss : ∀ i j : Fin (n + 2), ‖rconf n t i.succ - rconf n t j.succ‖ / Real.sqrt 2 = 0 := by
    intro i j; rw [rs, rs]; simp
  -- the pair sum
  set G : Fin (n + 3) → Fin (n + 3) → ℝ := fun i j => K a m (‖rconf n t i - rconf n t j‖ / Real.sqrt 2)
  have hG : ∀ i j, G i j = G j i := by intro i j; simp only [G]; rw [norm_sub_rev]
  have tot : ∑ i, ∑ j, G i j = K a m 0 + 2 * (n + 2) * K a m (Real.sqrt ((n + 3 : ℝ) / (2 * (n + 2))) * t)
      + (n + 2) ^ 2 * K a m 0 := by
    rw [Fin.sum_univ_succ]
    simp only [G, Fin.sum_univ_succ (n := n + 2)]
    simp only [sub_self, norm_zero, zero_div, n0s, nss]
    have n0s' : ∀ i : Fin (n + 2), ‖rconf n t i.succ - rconf n t 0‖ / Real.sqrt 2 =
        Real.sqrt ((n + 3 : ℝ) / (2 * (n + 2))) * t := by
      intro i; rw [norm_sub_rev]; exact n0s i
    simp only [n0s', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib]
    push_cast; ring
  have dia : ∑ i, G i i = (n + 3) * K a m 0 := by
    simp [G]
  have pair := sym_pair_sum G hG
  rw [tot, dia] at pair
  have W_eq : Wfun n m (rconf n t) = K a m t + (n + 2 : ℝ) * K a m (t / (n + 2))
      - 2 * K a m (Real.sqrt ((n + 3 : ℝ) / (2 * (n + 2))) * t) - (n + 1 : ℝ) * K a m 0 := by
    have hW : Wfun n m (rconf n t) = (∑ i, K a m (‖rconf n t i‖ / q)) - (2 / (n + 2 : ℝ)) *
        ∑ i, ∑ j, if i < j then G i j else 0 := rfl
    rw [hW, Fin.sum_univ_succ, n0]
    simp only [ns, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (∑ i, ∑ j, if i < j then G i j else 0) = ((n + 2) * K a m (Real.sqrt ((n + 3 : ℝ) / (2 * (n + 2))) * t)
        + (n + 2) * (n + 1) / 2 * K a m 0) := by linarith
    rw [this]; push_cast; field_simp; ring
  rw [W_eq]
  exact W_ray_neg n a m t ha ht

open MeasureTheory Real Set
abbrev Cfg (N : ℕ) := PiLp 2 (fun _ : Fin N => E3)

/-- configurations in the centre-of-mass frame -/
noncomputable def CM (N : ℕ) : Submodule ℝ (Cfg N) where
  carrier := {r | ∑ i, r i = 0}
  add_mem' := by intro a b ha hb; simp_all [Finset.sum_add_distrib]
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all [← Finset.smul_sum]

/-- the centre-of-mass configuration space, with Lebesgue measure from its inner product -/
def CMs (N : ℕ) : Type := CM N
noncomputable instance (N : ℕ) : NormedAddCommGroup (CMs N) := inferInstanceAs (NormedAddCommGroup (CM N))
noncomputable instance (N : ℕ) : InnerProductSpace ℝ (CMs N) := inferInstanceAs (InnerProductSpace ℝ (CM N))
noncomputable instance (N : ℕ) : FiniteDimensional ℝ (CMs N) := inferInstanceAs (FiniteDimensional ℝ (CM N))
noncomputable instance (N : ℕ) : MeasurableSpace (CMs N) := borel _
instance (N : ℕ) : BorelSpace (CMs N) := ⟨rfl⟩
noncomputable instance (N : ℕ) : MeasureSpace (CMs N) := measureSpaceOfInnerProductSpace

namespace CMs
variable {N : ℕ}
/-- position of particle `i` -/
def pos (r : CMs N) (i : Fin N) : E3 := (show CM N from r).1 i

lemma sum_pos (r : CMs N) : ∑ i, r.pos i = 0 := (show CM N from r).2

/-- build a configuration from positions summing to zero -/
def mk (f : Fin N → E3) (h : ∑ i, f i = 0) : CMs N :=
  show CM N from ⟨WithLp.toLp 2 f, h⟩

@[simp] lemma pos_mk (f : Fin N → E3) (h : ∑ i, f i = 0) (i : Fin N) : (mk f h).pos i = f i := rfl

@[simp] lemma pos_add (r s : CMs N) (i : Fin N) : (r + s).pos i = r.pos i + s.pos i := rfl
@[simp] lemma pos_sub (r s : CMs N) (i : Fin N) : (r - s).pos i = r.pos i - s.pos i := rfl
@[simp] lemma pos_neg (r : CMs N) (i : Fin N) : (-r).pos i = -r.pos i := rfl
@[simp] lemma pos_smul (c : ℝ) (r : CMs N) (i : Fin N) : (c • r).pos i = c • r.pos i := rfl
@[simp] lemma pos_zero (i : Fin N) : (0 : CMs N).pos i = 0 := rfl

lemma ext' {r s : CMs N} (h : ∀ i, r.pos i = s.pos i) : r = s := by
  have : (show CM N from r) = (show CM N from s) := by
    apply Subtype.ext; apply PiLp.ext; exact h
  exact this

lemma norm_sq (r : CMs N) : ‖r‖ ^ 2 = ∑ i, ‖r.pos i‖ ^ 2 := by
  have : ‖r‖ = ‖(show CM N from r).1‖ := rfl
  rw [this, PiLp.norm_sq_eq_of_L2]; rfl

lemma inner_eq (r s : CMs N) : inner ℝ r s = ∑ i, inner ℝ (r.pos i) (s.pos i) := by
  have : inner ℝ r s = inner ℝ (show CM N from r).1 (show CM N from s).1 := rfl
  rw [this, PiLp.inner_apply]; rfl
end CMs

namespace CMs
variable {N : ℕ}

/-- `L u r = Σ_k u_k r_k` -/
noncomputable def L (u : Fin N → ℝ) (r : CMs N) : E3 := ∑ k, u k • r.pos k

/-- reflection `r_j ↦ r_j - α w_j Σ_k w_k r_k` (for `Σ w = 0`) -/
noncomputable def reflF (w : Fin N → ℝ) (α : ℝ) (hw : ∑ j, w j = 0) (r : CMs N) : CMs N :=
  mk (fun j => r.pos j - (α * w j) • L w r) (by
    rw [Finset.sum_sub_distrib, sum_pos, ← Finset.sum_smul, ← Finset.mul_sum, hw]; simp)

lemma L_add (u : Fin N → ℝ) (r s : CMs N) : L u (r + s) = L u r + L u s := by
  simp [L, smul_add, Finset.sum_add_distrib]
lemma L_smul (u : Fin N → ℝ) (c : ℝ) (r : CMs N) : L u (c • r) = c • L u r := by
  simp [L, Finset.smul_sum, smul_smul, mul_comm]

lemma L_reflF (u w : Fin N → ℝ) (α : ℝ) (hw : ∑ j, w j = 0) (r : CMs N) :
    L u (reflF w α hw r) = L u r - (α * ∑ j, u j * w j) • L w r := by
  simp only [L, reflF, pos_mk, smul_sub, Finset.sum_sub_distrib, smul_smul]
  congr 1; rw [Finset.mul_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl; intro j _; congr 1; ring

lemma norm_reflF (w : Fin N → ℝ) (α : ℝ) (hw : ∑ j, w j = 0)
    (hα : α * (∑ j, w j ^ 2) = 2) (r : CMs N) : ‖reflF w α hw r‖ = ‖r‖ := by
  have key : ‖reflF w α hw r‖ ^ 2 = ‖r‖ ^ 2 := by
    rw [norm_sq, norm_sq]
    simp only [reflF, pos_mk]
    have e : ∀ j, ‖r.pos j - (α * w j) • L w r‖ ^ 2 = ‖r.pos j‖ ^ 2
        - 2 * (α * w j) * inner ℝ (r.pos j) (L w r) + (α * w j) ^ 2 * ‖L w r‖ ^ 2 := by
      intro j; rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ j, 2 * (α * w j) * inner ℝ (r.pos j) (L w r) = 2 * α * ‖L w r‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_rhs => rw [show inner ℝ (L w r) (L w r) = inner ℝ (∑ k, w k • r.pos k) (L w r) from rfl]
      rw [sum_inner, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; rw [inner_smul_left]; simp; ring
    have h2 : ∑ j, (α * w j) ^ 2 * ‖L w r‖ ^ 2 = α * (α * ∑ j, w j ^ 2) * ‖L w r‖ ^ 2 := by
      rw [← Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, h2, hα]; ring
  have := congrArg Real.sqrt key
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

/-- the reflection as a linear isometry equivalence -/
noncomputable def reflLI (w : Fin N → ℝ) (α : ℝ) (hw : ∑ j, w j = 0)
    (hα : α * (∑ j, w j ^ 2) = 2) : CMs N ≃ₗᵢ[ℝ] CMs N :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := reflF w α hw
      map_add' := fun r s => by
        apply ext'; intro j; simp only [reflF, pos_mk, pos_add, L_add, smul_add]; abel
      map_smul' := fun c r => by
        apply ext'; intro j; simp only [reflF, pos_mk, pos_smul, L_smul, RingHom.id_apply, smul_sub,
          smul_smul]; congr 1; ring_nf
      norm_map' := norm_reflF w α hw hα } rfl

/-- **Rotation invariance**: for unit vectors `u, v` orthogonal to `𝟙`,
`∫ F(Σ u_k r_k) G(‖r‖) = ∫ F(Σ v_k r_k) G(‖r‖)`. -/
theorem integral_L_eq (u v : Fin N → ℝ) (hu : ∑ j, u j = 0) (hv : ∑ j, v j = 0)
    (hu2 : ∑ j, u j ^ 2 = 1) (hv2 : ∑ j, v j ^ 2 = 1) (F : E3 → ℝ) (G : ℝ → ℝ) :
    ∫ r : CMs N, F (L u r) * G ‖r‖ = ∫ r : CMs N, F (L v r) * G ‖r‖ := by
  by_cases huv : u = v
  · rw [huv]
  set w : Fin N → ℝ := fun j => u j - v j with hwdef
  have hw : ∑ j, w j = 0 := by simp [w, Finset.sum_sub_distrib, hu, hv]
  have hc : ∑ j, w j ^ 2 = 2 - 2 * ∑ j, u j * v j := by
    have e : ∀ j, w j ^ 2 = u j ^ 2 + v j ^ 2 - 2 * (u j * v j) := by intro j; simp only [w]; ring
    simp_rw [e]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hu2, hv2]; ring
  have hcpos : 0 < ∑ j, w j ^ 2 := by
    rcases (Finset.sum_nonneg (fun j _ => sq_nonneg (w j))).lt_or_eq with h | h
    · exact h
    · exfalso; apply huv; funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j))).1 h.symm j (by simp)
      have h0 : u j - v j = 0 := (pow_eq_zero_iff two_ne_zero).1 this
      linarith
  set α : ℝ := 2 / ∑ j, w j ^ 2
  have hα : α * (∑ j, w j ^ 2) = 2 := by simp only [α]; field_simp
  set R := reflLI w α hw hα
  have hR : ∀ r, R r = reflF w α hw r := fun r => rfl
  rw [← MeasureTheory.integral_comp R (fun r => F (L v r) * G ‖r‖)]
  congr 1; funext r
  rw [R.norm_map, hR, L_reflF]
  congr 2
  have hvw : ∑ j, v j * w j = -(∑ j, w j ^ 2) / 2 := by
    rw [hc]; simp only [w, mul_sub, Finset.sum_sub_distrib]
    have : ∑ j, v j * v j = 1 := by rw [← hv2]; congr 1; funext j; ring
    rw [this]; rw [Finset.sum_congr rfl (fun j _ => mul_comm (v j) (u j))]; ring
  rw [hvw]
  have : α * (-(∑ j, w j ^ 2) / 2) = -1 := by
    rw [mul_div_assoc', mul_neg, hα]; norm_num
  rw [this]
  simp only [L, w, sub_smul, Finset.sum_sub_distrib, neg_one_smul, sub_neg_eq_add]
  abel
end CMs

namespace CMs
variable {N : ℕ}

/-- the shift of particle `i` by `z` in the centre-of-mass frame: `(δ_ik - 1/N) z` -/
noncomputable def D (i : Fin N) (z : E3) : CMs N :=
  mk (fun k => ((if k = i then 1 else 0) - 1 / (N : ℝ)) • z) (by
    rw [← Finset.sum_smul, Finset.sum_sub_distrib]; simp
    left; have : (N : ℝ) ≠ 0 := by have := i.pos; positivity
    field_simp; ring)

lemma D_neg (i : Fin N) (z : E3) : D i (-z) = -D i z := by
  apply ext'; intro k; simp [D]

lemma inner_D (i : Fin N) (r : CMs N) (z : E3) : inner ℝ r (D i z) = inner ℝ (r.pos i) z := by
  rw [inner_eq]; simp only [D, pos_mk, inner_smul_right]
  have : ∑ k, ((if k = i then (1:ℝ) else 0) - 1 / (N : ℝ)) * inner ℝ (r.pos k) z
      = inner ℝ (r.pos i) z - (1 / (N : ℝ)) * inner ℝ (∑ k, r.pos k) z := by
    rw [sum_inner, Finset.mul_sum]; simp [sub_mul, Finset.sum_sub_distrib]
  rw [this, sum_pos]; simp

lemma norm_D_sq (i : Fin N) (z : E3) (hN : 0 < N) :
    ‖D i z‖ ^ 2 = ((N - 1 : ℝ) / N) * ‖z‖ ^ 2 := by
  rw [norm_sq]; simp only [D, pos_mk, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul]; congr 1
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have e : ∀ k : Fin N, ((if k = i then (1:ℝ) else 0) - 1 / N) ^ 2 =
      (if k = i then (1:ℝ) - 2 / (N:ℝ) else 0) + 1 / (N : ℝ) ^ 2 := by
    intro k; split_ifs <;> field_simp <;> ring
  simp_rw [e]; rw [Finset.sum_add_distrib]; simp; field_simp; ring

lemma pos_sq_le (i : Fin N) (r : CMs N) (hN : 0 < N) :
    ‖r.pos i‖ ^ 2 ≤ ((N - 1 : ℝ) / N) * ‖r‖ ^ 2 := by
  have h := real_inner_le_norm r (D i (r.pos i))
  rw [inner_D, real_inner_self_eq_norm_sq] at h
  have hD : ‖D i (r.pos i)‖ = Real.sqrt ((N - 1 : ℝ) / N) * ‖r.pos i‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (D i _)), norm_D_sq i _ hN, Real.sqrt_mul' _ (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  rw [hD] at h
  have ha : 0 ≤ ((N - 1 : ℝ) / N) := by
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    positivity
  set p := ‖r.pos i‖
  set q := ‖r‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hs := Real.sq_sqrt ha
  set c := Real.sqrt ((N - 1 : ℝ) / N)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  -- p² ≤ q c p  ⇒  p ≤ c q ⇒ p² ≤ c² q²
  have h1 : p ≤ q * c := by
    rcases hp.lt_or_eq with hp' | hp'
    · nlinarith
    · rw [← hp']; positivity
  calc p ^ 2 ≤ (q * c) ^ 2 := pow_le_pow_left₀ hp h1 2
    _ = _ := by rw [mul_pow, hs]; ring

/-- the Gaussian ground-state candidate `Ψ(r) = exp(-‖r‖²/2) = exp(-Σ|r_k|²/2)` -/
noncomputable def Ψ (r : CMs N) : ℝ := Real.exp (-‖r‖ ^ 2 / 2)

end CMs

open CMs in
/-- heat flow of `Ψ` along the shift of particle `i`:
`∫ k_s(z) Ψ(r - D_i z) dz = Ψ(r) (1+2sa)^{-3/2} exp((|r_i|²/a) · sa/(1+2sa))`. -/
lemma heatN {N : ℕ} (hN : 0 < N) (i : Fin N) (s : ℝ) (hs : 0 < s) (r : CMs N) :
    ∫ z : E3, kern 1 s z * Ψ (r - D i z) =
      Ψ r * ((1 + 2 * s * ((N - 1 : ℝ) / N)) ^ (-(3 / 2 : ℝ)) *
        Real.exp ((‖r.pos i‖ ^ 2 / ((N - 1 : ℝ) / N)) * (s * ((N - 1 : ℝ) / N) /
          (1 + 2 * s * ((N - 1 : ℝ) / N))))) := by
  set a : ℝ := (N - 1 : ℝ) / N with ha_def
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ha0 : 0 ≤ a := by positivity
  set b : ℝ := 1 / (4 * s) + a / 2 with hb
  have hb0 : 0 < b := by positivity
  have key : ∀ z : E3, kern 1 s z * Ψ (r - D i z) =
      (4 * π * s) ^ (-(3 / 2 : ℝ)) * Ψ r * Real.exp (-b * ‖z‖ ^ 2 + inner ℝ (r.pos i) z) := by
    intro z
    unfold kern Ψ
    have hn : ‖r - D i z‖ ^ 2 = ‖r‖ ^ 2 - 2 * inner ℝ (r.pos i) z + a * ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_D, norm_D_sq i z hN]
    rw [hn, mul_one, mul_assoc, ← Real.exp_add]
    conv_rhs => rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [hb]; field_simp; ring
  simp_rw [key]
  rw [integral_const_mul, gauss_shift b hb0]
  have h1 : 0 < 1 + 2 * s * a := by positivity
  have c1 : (4 * π * s) ^ (-(3 / 2 : ℝ)) * (π / b) ^ (3 / 2 : ℝ) = (1 + 2 * s * a) ^ (-(3 / 2 : ℝ)) := by
    have : π / b = (4 * π * s) / (1 + 2 * s * a) := by
      rw [hb]; field_simp; ring
    rw [this, Real.div_rpow (by positivity) h1.le, Real.rpow_neg (by positivity), Real.rpow_neg h1.le]
    have : (0:ℝ) < (4 * π * s) ^ (3 / 2 : ℝ) := by positivity
    field_simp
  rcases ha0.lt_or_eq with ha | ha
  · have c2 : ‖r.pos i‖ ^ 2 / (4 * b) = (‖r.pos i‖ ^ 2 / a) * (s * a / (1 + 2 * s * a)) := by
      rw [hb]; field_simp; ring
    rw [c2]
    calc (4 * π * s) ^ (-(3 / 2 : ℝ)) * Ψ r * ((π / b) ^ (3 / 2 : ℝ) *
          Real.exp (‖r.pos i‖ ^ 2 / a * (s * a / (1 + 2 * s * a))))
        = Ψ r * (((4 * π * s) ^ (-(3 / 2 : ℝ)) * (π / b) ^ (3 / 2 : ℝ)) *
          Real.exp (‖r.pos i‖ ^ 2 / a * (s * a / (1 + 2 * s * a)))) := by ring
      _ = _ := by rw [c1]
  · -- a = 0 impossible unless N = 1; then r.pos i = 0
    have hp : ‖r.pos i‖ ^ 2 = 0 := by
      have := pos_sq_le i r hN; rw [← ha_def, ← ha, zero_mul] at this
      exact le_antisymm this (sq_nonneg _)
    rw [hp]; simp only [zero_div, zero_mul, Real.exp_zero, mul_one]
    calc (4 * π * s) ^ (-(3 / 2 : ℝ)) * Ψ r * (π / b) ^ (3 / 2 : ℝ)
        = Ψ r * ((4 * π * s) ^ (-(3 / 2 : ℝ)) * (π / b) ^ (3 / 2 : ℝ)) := by ring
      _ = _ := by rw [c1]

namespace CMs
variable {N : ℕ}

noncomputable def posL (i : Fin N) : CMs N →ₗ[ℝ] E3 where
  toFun r := r.pos i
  map_add' r s := pos_add r s i
  map_smul' c r := pos_smul c r i

lemma continuous_pos (i : Fin N) : Continuous (fun r : CMs N => r.pos i) :=
  (posL i).continuous_of_finiteDimensional

lemma continuous_L (u : Fin N → ℝ) : Continuous (L u : CMs N → E3) := by
  unfold L; exact continuous_finsetSum _ (fun k _ => (continuous_pos k).const_smul (u k))

noncomputable def DL (i : Fin N) : E3 →ₗ[ℝ] CMs N where
  toFun z := D i z
  map_add' z w := by apply ext'; intro k; simp [D, smul_add]
  map_smul' c z := by apply ext'; intro k; simp [D, smul_smul, mul_comm]

lemma continuous_D (i : Fin N) : Continuous (D i : E3 → CMs N) :=
  (DL i).continuous_of_finiteDimensional

lemma continuous_Ψ : Continuous (Ψ : CMs N → ℝ) := by unfold Ψ; fun_prop

lemma Ψ_pos (r : CMs N) : 0 < Ψ r := Real.exp_pos _
lemma Ψ_le_one (r : CMs N) : Ψ r ≤ 1 := by
  unfold Ψ; rw [Real.exp_le_one_iff]; have := sq_nonneg ‖r‖; linarith
lemma Ψ_sq (r : CMs N) : Ψ r ^ 2 = Real.exp (-‖r‖ ^ 2) := by
  unfold Ψ; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- `‖Σ u_k r_k‖ ≤ ‖r‖` for `Σ u_k² = 1` -/
lemma norm_L_le (u : Fin N → ℝ) (hu2 : ∑ j, u j ^ 2 = 1) (r : CMs N) : ‖L u r‖ ≤ ‖r‖ := by
  have h1 : ‖L u r‖ ≤ ∑ k, |u k| * ‖r.pos k‖ := by
    unfold L; refine (norm_sum_le _ _).trans (le_of_eq ?_)
    congr 1; funext k; rw [norm_smul, Real.norm_eq_abs]
  have h2 : (∑ k, |u k| * ‖r.pos k‖) ^ 2 ≤ (∑ k, |u k| ^ 2) * ∑ k, ‖r.pos k‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ k, |u k| ^ 2 = 1 := by simp_rw [sq_abs]; exact hu2
  rw [h3, one_mul, ← norm_sq] at h2
  have h0 : 0 ≤ ∑ k, |u k| * ‖r.pos k‖ := Finset.sum_nonneg (fun k _ => by positivity)
  have : ∑ k, |u k| * ‖r.pos k‖ ≤ ‖r‖ := by
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq h0, Real.sqrt_sq (norm_nonneg _)] at this
  linarith
end CMs

/-- real Gaussian integrability on any finite-dimensional inner product space -/
lemma gauss_int {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : V => Real.exp (-c * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (c : ℂ))
    (by simpa using hc) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1; simp [← Complex.ofReal_pow]

/-- polynomial times Gaussian -/
lemma poly_gauss_int {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {c : ℝ} (hc : 0 < c) (P Q : ℝ) :
    Integrable (fun v : V => (P + Q * ‖v‖ ^ 2) * Real.exp (-c * ‖v‖ ^ 2)) := by
  have hg := (gauss_int (V := V) (half_pos hc)).const_mul (|P| + |Q| * (2 / c))
  refine hg.mono' (by fun_prop) (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  set t := ‖v‖ ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have e1 : t ≤ (2 / c) * Real.exp (c / 2 * t) := by
    have h := Real.add_one_le_exp (c / 2 * t)
    have h' : c / 2 * t ≤ Real.exp (c / 2 * t) := by linarith
    calc t = (2 / c) * (c / 2 * t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)
  have e4 : Real.exp (c / 2 * t) * Real.exp (-c * t) = Real.exp (-(c / 2) * t) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : |P + Q * t| ≤ |P| + |Q| * t := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg ht]
  have hE : 1 ≤ Real.exp (c / 2 * t) := Real.one_le_exp (by positivity)
  calc |P + Q * t| * Real.exp (-c * t) ≤ (|P| + |Q| * t) * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le
    _ ≤ (|P| * Real.exp (c / 2 * t) + |Q| * ((2 / c) * Real.exp (c / 2 * t))) * Real.exp (-c * t) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        gcongr
        · nlinarith [abs_nonneg P]
    _ = (|P| + |Q| * (2 / c)) * Real.exp (-(c / 2) * t) := by linear_combination (|P| + |Q| * (2 / c)) * e4

lemma one_sub_exp_le' (g : ℝ) : |1 - Real.exp g| ≤ |g| * (1 + Real.exp g) := by
  rcases le_or_gt 0 g with h | h
  · have e3 : Real.exp g - 1 ≤ g * Real.exp g := by
      have := Real.add_one_le_exp (-g)
      have h' := Real.exp_pos g
      have : Real.exp (-g) * Real.exp g = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have : 1 ≤ Real.exp g := Real.one_le_exp h
    rw [abs_of_nonpos (by linarith), abs_of_nonneg h]; nlinarith
  · have := Real.add_one_le_exp g
    have h1 : Real.exp g < 1 := Real.exp_lt_one_iff.mpr h
    rw [abs_of_pos (by linarith), abs_of_neg h]; nlinarith [Real.exp_pos g]

/-- the `x`-dependent factor of the bound on `Kint` -/
noncomputable def Bf (a m y : ℝ) : ℝ := (m ^ 2 + 3 * a + a * y ^ 2 + 1) * (1 + Real.exp (y ^ 2 / 2))
/-- the `s`-dependent factor -/
noncomputable def gS (s : ℝ) : ℝ := min (s ^ (-(1 / 2 : ℝ))) (s ^ (-(3 / 2 : ℝ)))

lemma Bf_nonneg (a m y : ℝ) (ha : 0 ≤ a) : 0 ≤ Bf a m y := by unfold Bf; positivity

lemma Bf_mono (a m y Y : ℝ) (ha : 0 ≤ a) (h : y ^ 2 ≤ Y ^ 2) : Bf a m y ≤ Bf a m Y := by
  unfold Bf
  have h1 : Real.exp (y ^ 2 / 2) ≤ Real.exp (Y ^ 2 / 2) := Real.exp_le_exp.mpr (by linarith)
  have h2 : a * y ^ 2 ≤ a * Y ^ 2 := mul_le_mul_of_nonneg_left h ha
  apply mul_le_mul <;> [linarith; linarith; positivity; positivity]

lemma Kint_bound (a m y s : ℝ) (ha : 0 < a) (hs : 0 < s) : |Kint a m y s| ≤ Bf a m y * gS s := by
  unfold Kint
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _)]
  have hfl := hfun_le a m y s ha hs.le
  have hf0 : 0 < hfun a m y s := Real.exp_pos _
  rcases lt_or_ge s 1 with h1 | h1
  · have hmin : gS s = s ^ (-(1 / 2 : ℝ)) := by
      unfold gS; apply min_eq_left
      exact Real.rpow_le_rpow_of_exponent_ge hs h1.le (by norm_num)
    rw [hmin]
    have b1 : |1 - hfun a m y s| ≤ s * (m ^ 2 + 3 * a + a * y ^ 2) * (1 + Real.exp (y ^ 2 / 2)) := by
      have := one_sub_exp_le' (-s * m ^ 2 - 3 / 2 * Real.log (1 + 2 * s * a) + y ^ 2 * (s * a / (1 + 2 * s * a)))
      have hg := g_abs_le a m y s ha hs.le
      refine this.trans ?_
      apply mul_le_mul hg _ (by positivity) (by positivity)
      have : hfun a m y s = Real.exp (-s * m ^ 2 - 3 / 2 * Real.log (1 + 2 * s * a) + y ^ 2 * (s * a / (1 + 2 * s * a))) := rfl
      rw [← this]; linarith
    have e : s * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' hs.le (by norm_num)]; norm_num
    calc |1 - hfun a m y s| * s ^ (-(3 / 2 : ℝ))
        ≤ s * (m ^ 2 + 3 * a + a * y ^ 2) * (1 + Real.exp (y ^ 2 / 2)) * s ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right b1 (Real.rpow_pos_of_pos hs _).le
      _ = (m ^ 2 + 3 * a + a * y ^ 2) * (1 + Real.exp (y ^ 2 / 2)) * s ^ (-(1 / 2 : ℝ)) := by
          rw [← e]; ring
      _ ≤ Bf a m y * s ^ (-(1 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hs _).le
          unfold Bf; apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  · have hmin : gS s = s ^ (-(3 / 2 : ℝ)) := by
      unfold gS; apply min_eq_right
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [hmin]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hs _).le
    have : |1 - hfun a m y s| ≤ 1 + Real.exp (y ^ 2 / 2) := by
      rw [abs_le]; constructor <;> linarith
    refine this.trans ?_
    unfold Bf
    have : 1 ≤ m ^ 2 + 3 * a + a * y ^ 2 + 1 := by nlinarith [sq_nonneg m, sq_nonneg y]
    nlinarith [Real.exp_pos (y ^ 2 / 2)]

lemma gS_cont : ContinuousOn gS (Ioi 0) := by
  have h1 : ContinuousOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
    fun s hs => (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hs))).continuousWithinAt
  have h2 : ContinuousOn (fun s : ℝ => s ^ (-(3 / 2 : ℝ))) (Ioi 0) :=
    fun s hs => (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hs))).continuousWithinAt
  exact (ContinuousOn.inf' h1 h2 : ContinuousOn (fun s => s ^ (-(1 / 2 : ℝ)) ⊓ s ^ (-(3 / 2 : ℝ))) _)

lemma gS_integrable : IntegrableOn gS (Ioi 0) := by
  have split : Ioi (0:ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext s; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]; constructor
    · intro h; by_cases h1 : s < 1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr (not_lt.mp h1)
    · rintro (h | h) <;> [exact h.1; linarith]
  rw [split]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).2 (by norm_num)
    refine hi.mono' ((gS_cont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have hs0 : 0 < s := hs.1
    unfold gS
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.rpow_pos_of_pos hs0 _).le (Real.rpow_pos_of_pos hs0 _).le)]
    exact min_le_left _ _
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hi : IntegrableOn (fun s : ℝ => s ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine hi.mono' ((gS_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have hs0 : (0:ℝ) < s := by have : (1:ℝ) < s := hs; linarith
    unfold gS
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.rpow_pos_of_pos hs0 _).le (Real.rpow_pos_of_pos hs0 _).le)]
    exact min_le_right _ _

lemma measurable_Kint (a m : ℝ) : Measurable (fun p : ℝ × ℝ => Kint a m p.1 p.2) := by
  unfold Kint hfun; fun_prop

lemma measurable_K (a m : ℝ) : Measurable (K a m) := by
  have h := (measurable_Kint a m).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0:ℝ)))
  unfold K
  exact (h.measurable.const_mul _)

lemma K_bound (a m y : ℝ) (ha : 0 < a) :
    |K a m y| ≤ (2 * Real.sqrt π)⁻¹ * (Bf a m y * ∫ s in Ioi 0, gS s) := by
  unfold K
  rw [abs_mul, abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  apply setIntegral_mono_on (Kint_integrable a m y ha).abs (gS_integrable.const_mul _) measurableSet_Ioi
  intro s hs; exact Kint_bound a m y s ha hs

/-- `Bf(t) e^{-t²}` is dominated by a polynomial times `e^{-t²/2}` -/
lemma Bf_gauss_le (a m t : ℝ) (ha : 0 ≤ a) :
    Bf a m t * Real.exp (-t ^ 2) ≤ (2 * (m ^ 2 + 3 * a + 1) + 2 * a * t ^ 2) * Real.exp (-(1 / 2) * t ^ 2) := by
  unfold Bf
  have e : (1 + Real.exp (t ^ 2 / 2)) * Real.exp (-t ^ 2) ≤ 2 * Real.exp (-(1 / 2) * t ^ 2) := by
    have h1 : Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2) = Real.exp (-(1 / 2) * t ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-t ^ 2) ≤ Real.exp (-(1 / 2) * t ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    nlinarith
  have hp : 0 ≤ m ^ 2 + 3 * a + a * t ^ 2 + 1 := by positivity
  calc (m ^ 2 + 3 * a + a * t ^ 2 + 1) * (1 + Real.exp (t ^ 2 / 2)) * Real.exp (-t ^ 2)
      = (m ^ 2 + 3 * a + a * t ^ 2 + 1) * ((1 + Real.exp (t ^ 2 / 2)) * Real.exp (-t ^ 2)) := by ring
    _ ≤ (m ^ 2 + 3 * a + a * t ^ 2 + 1) * (2 * Real.exp (-(1 / 2) * t ^ 2)) :=
        mul_le_mul_of_nonneg_left e hp
    _ = _ := by ring

lemma hfun_eq' (a m s x : ℝ) (ha : 0 < a) (hs : 0 < s) :
    hfun a m x s = Real.exp (-s * m ^ 2) * ((1 + 2 * s * a) ^ (-(3 / 2 : ℝ)) *
      Real.exp (x ^ 2 * (s * a / (1 + 2 * s * a)))) := by
  have h1 : 0 < 1 + 2 * s * a := by positivity
  unfold hfun
  rw [Real.rpow_def_of_pos h1, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma continuous_Bf (a m : ℝ) : Continuous (Bf a m) := by unfold Bf; fun_prop

lemma kern_int (s : ℝ) (hs : 0 < s) : Integrable (kern 1 s) := by
  have := (gauss_int (V := E3) (c := 1 / (4 * s)) (by positivity)).const_mul ((4 * π * s * 1) ^ (-(3 / 2 : ℝ)))
  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [kern]; congr 2; ring

namespace CMs
variable {N : ℕ}

/-- `a = (N-1)/N` -/
noncomputable def aN (N : ℕ) : ℝ := (N - 1 : ℝ) / N

lemma aN_pos (hN : 2 ≤ N) : 0 < aN N := by
  unfold aN; have : (2:ℝ) ≤ N := by exact_mod_cast hN
  apply div_pos <;> linarith

lemma sumsq_delta (i : Fin N) :
    ∑ k : Fin N, ((if k = i then (1:ℝ) else 0) - 1 / (N : ℝ)) ^ 2 = aN N := by
  have hN : 0 < N := i.pos
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have e : ∀ k : Fin N, ((if k = i then (1:ℝ) else 0) - 1 / N) ^ 2 =
      (if k = i then (1:ℝ) - 2 / (N:ℝ) else 0) + 1 / (N : ℝ) ^ 2 := by
    intro k; split_ifs <;> field_simp <;> ring
  simp_rw [e]; rw [Finset.sum_add_distrib]; simp [aN]; field_simp; ring

/-- unit vector of particle `i` in the centre-of-mass frame -/
noncomputable def uI (i : Fin N) : Fin N → ℝ :=
  fun k => ((if k = i then 1 else 0) - 1 / (N : ℝ)) / Real.sqrt (aN N)

/-- unit vector of the pair `i, j` -/
noncomputable def vP (i j : Fin N) : Fin N → ℝ :=
  fun k => ((if k = i then 1 else 0) - (if k = j then 1 else 0)) / Real.sqrt 2

lemma uI_sum (i : Fin N) : ∑ k, uI i k = 0 := by
  have hN' : (N : ℝ) ≠ 0 := by have := i.pos; positivity
  simp only [uI, ← Finset.sum_div, Finset.sum_sub_distrib]; simp [hN']

lemma uI_sq (i : Fin N) (hN : 2 ≤ N) : ∑ k, uI i k ^ 2 = 1 := by
  simp only [uI, div_pow, ← Finset.sum_div, sumsq_delta, Real.sq_sqrt (aN_pos hN).le]
  exact div_self (aN_pos hN).ne'

lemma vP_sum (i j : Fin N) : ∑ k, vP i j k = 0 := by
  simp only [vP, ← Finset.sum_div, Finset.sum_sub_distrib]; simp

lemma vP_sq (i j : Fin N) (hij : i ≠ j) : ∑ k, vP i j k ^ 2 = 1 := by
  simp only [vP, div_pow, ← Finset.sum_div, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have e : ∀ k : Fin N, ((if k = i then (1:ℝ) else 0) - (if k = j then 1 else 0)) ^ 2 =
      (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    intro k; by_cases h1 : k = i <;> by_cases h2 : k = j
    · exact absurd (h1.symm.trans h2) hij
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  simp_rw [e]; rw [Finset.sum_add_distrib]; simp

lemma L_uI (i : Fin N) (r : CMs N) : L (uI i) r = (1 / Real.sqrt (aN N)) • r.pos i := by
  unfold L uI
  have : ∑ k, (((if k = i then (1:ℝ) else 0) - 1 / (N : ℝ)) / Real.sqrt (aN N)) • r.pos k =
      (1 / Real.sqrt (aN N)) • (r.pos i - (1 / (N : ℝ)) • ∑ k, r.pos k) := by
    rw [Finset.smul_sum, smul_sub, Finset.smul_sum]
    rw [show (1 / Real.sqrt (aN N)) • r.pos i = ∑ k, (if k = i then (1 / Real.sqrt (aN N)) else 0) • r.pos k by simp]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [smul_smul, ← sub_smul]; congr 1; split_ifs <;> ring
  rw [this, sum_pos]; simp

lemma norm_L_uI_sq (i : Fin N) (r : CMs N) (hN : 2 ≤ N) :
    ‖L (uI i) r‖ ^ 2 = ‖r.pos i‖ ^ 2 / aN N := by
  rw [L_uI, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (aN_pos hN).le]; ring

lemma L_vP (i j : Fin N) (r : CMs N) : L (vP i j) r = (1 / Real.sqrt 2) • (r.pos i - r.pos j) := by
  unfold L vP
  rw [smul_sub]
  rw [show (1 / Real.sqrt 2) • r.pos i = ∑ k, (if k = i then (1 / Real.sqrt 2) else 0) • r.pos k by simp,
    show (1 / Real.sqrt 2) • r.pos j = ∑ k, (if k = j then (1 / Real.sqrt 2) else 0) • r.pos k by simp,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [← sub_smul]; congr 1; split_ifs <;> ring

lemma norm_L_vP (i j : Fin N) (r : CMs N) : ‖L (vP i j) r‖ = ‖r.pos i - r.pos j‖ / Real.sqrt 2 := by
  rw [L_vP, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring

/-! ### N-body quadratic forms -/

/-- `⟨φ, e^{-s p_i²} ψ⟩`, `p_i` the momentum of particle `i` in the centre-of-mass frame -/
noncomputable def PbN (i : Fin N) (s : ℝ) (φ ψ : CMs N → ℝ) : ℝ :=
  ∫ p : CMs N × E3, kern 1 s p.2 * (φ p.1 * ψ (p.1 - D i p.2))

/-- `⟨ψ, √(p_i² + m²) ψ⟩` by subordination -/
noncomputable def TiN (m : ℝ) (i : Fin N) (ψ : CMs N → ℝ) : ℝ :=
  (2 * Real.sqrt π)⁻¹ * ∫ s in Ioi 0, s ^ (-(3 / 2 : ℝ)) *
    ((∫ r, ψ r ^ 2) - Real.exp (-s * m ^ 2) * PbN i s ψ ψ)

/-- kinetic energy `⟨ψ, Σ_i √(p_i² + m²) ψ⟩` -/
noncomputable def TN (m : ℝ) (ψ : CMs N → ℝ) : ℝ := ∑ i, TiN m i ψ

/-- `Σ_{i<j} V(|r_i - r_j|)` -/
noncomputable def pairV (V : ℝ → ℝ) (r : CMs N) : ℝ :=
  ∑ i, ∑ j, if i < j then V ‖r.pos i - r.pos j‖ else 0

/-- `⟨ψ, H ψ⟩` -/
noncomputable def QN (m : ℝ) (V : ℝ → ℝ) (ψ : CMs N → ℝ) : ℝ :=
  TN m ψ + ∫ r, pairV V r * ψ r ^ 2

/-- integrability of `K(|Σ u_k r_k|) Ψ²` for unit `u` -/
lemma intK (hN : 2 ≤ N) (m : ℝ) (u : Fin N → ℝ) (hu2 : ∑ j, u j ^ 2 = 1) :
    Integrable (fun r : CMs N => K (aN N) m ‖L u r‖ * Ψ r ^ 2) := by
  set a := aN N
  have ha := aN_pos hN
  set C := (2 * Real.sqrt π)⁻¹ * ∫ s in Ioi 0, gS s
  have hC : 0 ≤ C := by
    have : 0 ≤ ∫ s in Ioi 0, gS s := setIntegral_nonneg measurableSet_Ioi (fun s hs =>
      le_min (Real.rpow_pos_of_pos hs _).le (Real.rpow_pos_of_pos hs _).le)
    positivity
  have hP := (poly_gauss_int (V := CMs N) (c := 1 / 2) (by norm_num) (2 * (m ^ 2 + 3 * a + 1)) (2 * a)).const_mul C
  refine hP.mono' ?_ (Filter.Eventually.of_forall fun r => ?_)
  · exact (((measurable_K a m).comp (continuous_L u).norm.measurable).mul
      (continuous_Ψ.pow 2).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (Ψ_pos r) 2), Ψ_sq]
    have h1 := K_bound a m ‖L u r‖ ha
    have h2 : Bf a m ‖L u r‖ ≤ Bf a m ‖r‖ :=
      Bf_mono a m _ _ ha.le (pow_le_pow_left₀ (norm_nonneg _) (norm_L_le u hu2 r) 2)
    have h3 := Bf_gauss_le a m ‖r‖ ha.le
    have e : (2 * Real.sqrt π)⁻¹ * (Bf a m ‖L u r‖ * ∫ s in Ioi 0, gS s) = C * Bf a m ‖L u r‖ := by ring
    rw [e] at h1
    calc |K a m ‖L u r‖| * Real.exp (-‖r‖ ^ 2) ≤ C * Bf a m ‖L u r‖ * Real.exp (-‖r‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ C * (Bf a m ‖r‖ * Real.exp (-‖r‖ ^ 2)) := by
          rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hC
          exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hC

/-- integrability for the Fubini step in `s` -/
lemma intJ (hN : 2 ≤ N) (m : ℝ) (u : Fin N → ℝ) (hu2 : ∑ j, u j ^ 2 = 1) :
    Integrable (fun p : ℝ × CMs N => Kint (aN N) m ‖L u p.2‖ p.1 * Ψ p.2 ^ 2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  set a := aN N
  have ha := aN_pos hN
  have hB : Integrable (fun r : CMs N => Bf a m ‖r‖ * Real.exp (-‖r‖ ^ 2)) := by
    refine (poly_gauss_int (V := CMs N) (c := 1 / 2) (by norm_num) (2 * (m ^ 2 + 3 * a + 1)) (2 * a)).mono'
      (((continuous_Bf a m).comp continuous_norm).mul (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Bf_nonneg a m _ ha.le) (Real.exp_pos _).le)]
    exact Bf_gauss_le a m ‖r‖ ha.le
  have hD := gS_integrable.mul_prod hB
  refine hD.mono' ?_ ?_
  · exact (((measurable_Kint a m).comp (((continuous_L u).norm.measurable.comp measurable_snd).prodMk
      measurable_fst)).mul ((continuous_Ψ.pow 2).measurable.comp measurable_snd)).aestronglyMeasurable
  · have hμ : (volume.restrict (Ioi (0:ℝ))).prod (volume : Measure (CMs N)) =
        (volume.prod volume).restrict (Ioi 0 ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hμ, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
    refine Filter.Eventually.of_forall fun p hp => ?_
    have hs : 0 < p.1 := hp.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (Ψ_pos _) 2), Ψ_sq]
    have h1 := Kint_bound a m ‖L u p.2‖ p.1 ha hs
    have h2 : Bf a m ‖L u p.2‖ ≤ Bf a m ‖p.2‖ :=
      Bf_mono a m _ _ ha.le (pow_le_pow_left₀ (norm_nonneg _) (norm_L_le u hu2 p.2) 2)
    have hg : 0 ≤ gS p.1 := le_min (Real.rpow_pos_of_pos hs _).le (Real.rpow_pos_of_pos hs _).le
    calc |Kint a m ‖L u p.2‖ p.1| * Real.exp (-‖p.2‖ ^ 2)
        ≤ Bf a m ‖L u p.2‖ * gS p.1 * Real.exp (-‖p.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ Bf a m ‖p.2‖ * gS p.1 * Real.exp (-‖p.2‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right h2 hg
      _ = gS p.1 * (Bf a m ‖p.2‖ * Real.exp (-‖p.2‖ ^ 2)) := by ring
end CMs

namespace CMs
variable {N : ℕ}

/-- `h_s(r) = (1+2sa)^{-3/2} exp(x² sa/(1+2sa))`, `x = |r_i|/√a` -/
noncomputable def hS (i : Fin N) (s : ℝ) (r : CMs N) : ℝ :=
  (1 + 2 * s * aN N) ^ (-(3 / 2 : ℝ)) *
    Real.exp (‖L (uI i) r‖ ^ 2 * (s * aN N / (1 + 2 * s * aN N)))

lemma continuous_hS (i : Fin N) (s : ℝ) : Continuous (hS i s : CMs N → ℝ) := by
  unfold hS; have := continuous_L (uI i : Fin N → ℝ); fun_prop

lemma hS_pos (i : Fin N) (s : ℝ) (r : CMs N) (hN : 2 ≤ N) (hs : 0 < s) : 0 < hS i s r := by
  have := aN_pos hN; unfold hS; positivity

lemma heatN' (hN : 2 ≤ N) (i : Fin N) (s : ℝ) (hs : 0 < s) (r : CMs N) :
    ∫ z : E3, kern 1 s z * Ψ (r - D i z) = Ψ r * hS i s r := by
  rw [heatN (by omega) i s hs r, hS, norm_L_uI_sq i r hN]; rfl

lemma Ψsq_hS_le (hN : 2 ≤ N) (i : Fin N) (s : ℝ) (hs : 0 < s) (r : CMs N) :
    Ψ r * (Ψ r * hS i s r) ≤ Real.exp (-(1 / 2) * ‖r‖ ^ 2) := by
  have ha := aN_pos hN
  have h1 : (1 + 2 * s * aN N) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [mul_pos hs ha]) (by norm_num)
  have hq : s * aN N / (1 + 2 * s * aN N) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hx : ‖L (uI i) r‖ ^ 2 ≤ ‖r‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_L_le _ (uI_sq i hN) r) 2
  have h2 : Real.exp (‖L (uI i) r‖ ^ 2 * (s * aN N / (1 + 2 * s * aN N))) ≤ Real.exp (‖r‖ ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ s * aN N / (1 + 2 * s * aN N) := by positivity
    nlinarith [sq_nonneg ‖L (uI i) r‖]
  have hh : hS i s r ≤ Real.exp (‖r‖ ^ 2 / 2) := by
    unfold hS
    have := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    linarith
  have e : Ψ r * Ψ r = Real.exp (-‖r‖ ^ 2) := by rw [← sq, Ψ_sq]
  calc Ψ r * (Ψ r * hS i s r) = Real.exp (-‖r‖ ^ 2) * hS i s r := by rw [← e]; ring
    _ ≤ Real.exp (-‖r‖ ^ 2) * Real.exp (‖r‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma int_Ψsq_hS (hN : 2 ≤ N) (i : Fin N) (s : ℝ) (hs : 0 < s) :
    Integrable (fun r : CMs N => Ψ r * (Ψ r * hS i s r)) := by
  refine (gauss_int (V := CMs N) (c := 1 / 2) (by norm_num)).mono'
    ((continuous_Ψ.mul (continuous_Ψ.mul (continuous_hS i s))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Ψ_pos r) (mul_pos (Ψ_pos r) (hS_pos i s r hN hs)))]
  exact Ψsq_hS_le hN i s hs r

lemma int_Ψsq : Integrable (fun r : CMs N => Ψ r ^ 2) := by
  refine (gauss_int (V := CMs N) (c := 1) one_pos).congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [Ψ_sq]; ring_nf

lemma measurable_PbN_integrand (i : Fin N) (s : ℝ) {φ ψ : CMs N → ℝ} (hφ : Continuous φ)
    (hψ : Continuous ψ) :
    Continuous (fun p : CMs N × E3 => kern 1 s p.2 * (φ p.1 * ψ (p.1 - D i p.2))) :=
  ((kern_cont 1 s).comp continuous_snd).mul ((hφ.comp continuous_fst).mul
    (hψ.comp (continuous_fst.sub ((continuous_D i).comp continuous_snd))))

lemma intP (hN : 2 ≤ N) (i : Fin N) (s : ℝ) (hs : 0 < s) :
    Integrable (fun p : CMs N × E3 => kern 1 s p.2 * (Ψ p.1 * Ψ (p.1 - D i p.2)))
      (volume.prod volume) := by
  rw [integrable_prod_iff (measurable_PbN_integrand i s continuous_Ψ continuous_Ψ).aestronglyMeasurable]
  constructor
  · refine Filter.Eventually.of_forall fun r => ?_
    refine (kern_int s hs).mono' ((measurable_PbN_integrand i s continuous_Ψ continuous_Ψ).comp
      (Continuous.prodMk_right r)).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have hk := kern_nonneg 1 s z one_pos hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (mul_pos (Ψ_pos _) (Ψ_pos _)).le)]
    have : Ψ r * Ψ (r - D i z) ≤ 1 := by
      have := Ψ_le_one r; have := Ψ_le_one (r - D i z); have := Ψ_pos r; have := Ψ_pos (r - D i z); nlinarith
    calc kern 1 s z * (Ψ r * Ψ (r - D i z)) ≤ kern 1 s z * 1 := mul_le_mul_of_nonneg_left this hk
      _ = kern 1 s z := mul_one _
  · refine (int_Ψsq_hS hN i s hs).congr (Filter.Eventually.of_forall fun r => ?_)
    simp only
    have : ∀ z, ‖kern 1 s z * (Ψ r * Ψ (r - D i z))‖ = Ψ r * (kern 1 s z * Ψ (r - D i z)) := by
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kern_nonneg 1 s z one_pos hs)
        (mul_pos (Ψ_pos _) (Ψ_pos _)).le)]; ring
    simp_rw [this]; rw [integral_const_mul, heatN' hN i s hs r]

lemma PbN_Ψ (hN : 2 ≤ N) (i : Fin N) (s : ℝ) (hs : 0 < s) :
    PbN i s Ψ Ψ = ∫ r : CMs N, Ψ r * (Ψ r * hS i s r) := by
  unfold PbN
  rw [Measure.volume_eq_prod, integral_prod _ (intP hN i s hs)]
  congr 1; funext r
  have : ∀ z, kern 1 s z * (Ψ r * Ψ (r - D i z)) = Ψ r * (kern 1 s z * Ψ (r - D i z)) := by
    intro z; ring
  simp only; simp_rw [this]; rw [integral_const_mul, heatN' hN i s hs r]

/-- **Kinetic energy of `Ψ`**: `⟨Ψ, √(p_i²+m²) Ψ⟩ = ∫ K(|r_i|/√a) Ψ²`. -/
theorem TiN_Ψ (hN : 2 ≤ N) (m : ℝ) (i : Fin N) :
    TiN m i Ψ = ∫ r : CMs N, K (aN N) m ‖L (uI i) r‖ * Ψ r ^ 2 := by
  have ha := aN_pos hN
  have step : ∀ s ∈ Ioi (0:ℝ), s ^ (-(3 / 2 : ℝ)) * ((∫ r : CMs N, Ψ r ^ 2) -
      Real.exp (-s * m ^ 2) * PbN i s Ψ Ψ) = ∫ r : CMs N, Kint (aN N) m ‖L (uI i) r‖ s * Ψ r ^ 2 := by
    intro s hs
    have hs0 : 0 < s := hs
    rw [PbN_Ψ hN i s hs0, ← integral_const_mul, ← integral_sub int_Ψsq ((int_Ψsq_hS hN i s hs0).const_mul _),
      ← integral_const_mul]
    congr 1; funext r
    unfold Kint; rw [hfun_eq' _ m s _ ha hs0]
    simp only [hS]; ring
  unfold TiN
  rw [setIntegral_congr_fun measurableSet_Ioi step]
  rw [integral_integral_swap (intJ hN m (uI i) (uI_sq i hN))]
  rw [← integral_const_mul]
  congr 1; funext r
  rw [integral_mul_const, ← mul_assoc]; unfold K; ring
end CMs

namespace CMs
variable {N : ℕ}

/-- the potential `V(r) = -(2/(N-1)) K(r/√2)` -/
noncomputable def Vpot (N : ℕ) (m : ℝ) (t : ℝ) : ℝ := -(2 / ((N : ℝ) - 1)) * K (aN N) m (t / Real.sqrt 2)

lemma intI (hN : 2 ≤ N) (m : ℝ) (u : Fin N → ℝ) (hu : ∑ j, u j = 0) (hu2 : ∑ j, u j ^ 2 = 1) :
    ∫ r : CMs N, K (aN N) m ‖L u r‖ * Ψ r ^ 2 =
      ∫ r : CMs N, K (aN N) m ‖L (uI ⟨0, by omega⟩) r‖ * Ψ r ^ 2 := by
  simp_rw [Ψ_sq]
  exact integral_L_eq u (uI ⟨0, by omega⟩) hu (uI_sum _) hu2 (uI_sq _ hN)
    (fun z => K (aN N) m ‖z‖) (fun t => Real.exp (-t ^ 2))

lemma count_pairs (c : ℝ) : (∑ i : Fin N, ∑ j : Fin N, if i < j then c else 0) =
    c * ((N : ℝ) * (N - 1) / 2) := by
  have := sym_pair_sum (M := N) (fun _ _ => c) (fun _ _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

/-- **`⟨Ψ, H Ψ⟩ = 0`** for the potential `Vpot`. -/
theorem QN_Ψ (hN : 2 ≤ N) (m : ℝ) : QN m (Vpot N m) (Ψ : CMs N → ℝ) = 0 := by
  set I := ∫ r : CMs N, K (aN N) m ‖L (uI ⟨0, by omega⟩) r‖ * Ψ r ^ 2
  have hT : TN m (Ψ : CMs N → ℝ) = N * I := by
    unfold TN
    simp_rw [TiN_Ψ hN m, intI hN m _ (uI_sum _) (uI_sq _ hN)]
    simp [I]
  have hpair : ∀ i j : Fin N, i < j → ∫ r : CMs N, Vpot N m ‖r.pos i - r.pos j‖ * Ψ r ^ 2 =
      -(2 / ((N : ℝ) - 1)) * I := by
    intro i j hij
    have e : ∀ r : CMs N, Vpot N m ‖r.pos i - r.pos j‖ * Ψ r ^ 2 =
        -(2 / ((N : ℝ) - 1)) * (K (aN N) m ‖L (vP i j) r‖ * Ψ r ^ 2) := by
      intro r; rw [norm_L_vP]; unfold Vpot; ring
    simp_rw [e]; rw [integral_const_mul, intI hN m _ (vP_sum i j) (vP_sq i j hij.ne)]
  have hpi : ∀ i j : Fin N, i < j → Integrable (fun r : CMs N => Vpot N m ‖r.pos i - r.pos j‖ * Ψ r ^ 2) := by
    intro i j hij
    have e : ∀ r : CMs N, Vpot N m ‖r.pos i - r.pos j‖ * Ψ r ^ 2 =
        -(2 / ((N : ℝ) - 1)) * (K (aN N) m ‖L (vP i j) r‖ * Ψ r ^ 2) := by
      intro r; rw [norm_L_vP]; unfold Vpot; ring
    simp_rw [e]; exact (intK hN m _ (vP_sq i j hij.ne)).const_mul _
  have hV : ∫ r : CMs N, pairV (Vpot N m) r * Ψ r ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then -(2 / ((N : ℝ) - 1)) * I else 0 := by
    have e : ∀ r : CMs N, pairV (Vpot N m) r * Ψ r ^ 2 = ∑ i : Fin N, ∑ j : Fin N,
        (if i < j then Vpot N m ‖r.pos i - r.pos j‖ * Ψ r ^ 2 else 0) := by
      intro r; unfold pairV; rw [Finset.sum_mul]; congr 1; funext i; rw [Finset.sum_mul]
      congr 1; funext j; split_ifs <;> simp
    have hint : ∀ i j : Fin N, Integrable (fun r : CMs N =>
        if i < j then Vpot N m ‖r.pos i - r.pos j‖ * Ψ r ^ 2 else 0) := by
      intro i j; by_cases h : i < j
      · simp only [h, if_true]; exact hpi i j h
      · simp only [h, if_false]; exact integrable_zero _ _ _
    simp_rw [e]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
    congr 1; funext i
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    congr 1; funext j
    by_cases h : i < j
    · simp only [h, if_true]; exact hpair i j h
    · simp [h]
  unfold QN
  rw [hT, hV, count_pairs]
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  field_simp; ring
end CMs

lemma continuous_K (a m : ℝ) (ha : 0 < a) : Continuous (K a m) := by
  rw [continuous_iff_continuousAt]; intro y0
  unfold K
  apply ContinuousAt.const_mul
  set Y := |y0| + 1
  apply continuousAt_of_dominated (bound := fun s => Bf a m Y * gS s)
  · exact Filter.Eventually.of_forall fun y =>
      ((measurable_Kint a m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · have hn : ∀ᶠ y in nhds y0, |y| ≤ Y := by
      have : ∀ᶠ y in nhds y0, |y - y0| < 1 := by
        have := Metric.ball_mem_nhds y0 one_pos
        filter_upwards [this] with y hy; rwa [Metric.mem_ball, Real.dist_eq] at hy
      filter_upwards [this] with y hy
      have := abs_sub_abs_le_abs_sub y y0; simp only [Y]; linarith
    filter_upwards [hn] with y hy
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Real.norm_eq_abs]
    refine (Kint_bound a m y s ha hs).trans ?_
    apply mul_le_mul_of_nonneg_right _ (le_min (Real.rpow_pos_of_pos hs _).le (Real.rpow_pos_of_pos hs _).le)
    apply Bf_mono a m _ _ ha.le
    have := abs_nonneg y
    nlinarith [sq_abs y, sq_abs Y]
  · exact gS_integrable.const_mul _
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hs0 : (0:ℝ) < s := hs
    have h1 : 0 < 1 + 2 * s * a := by positivity
    unfold Kint hfun
    fun_prop

lemma kern_integral (s : ℝ) (hs : 0 < s) : ∫ z : E3, kern 1 s z = 1 := by
  have h := gauss_shift (1 / (4 * s)) (by positivity) 0
  simp only [inner_zero_left, add_zero, norm_zero] at h
  unfold kern
  rw [integral_const_mul]
  have e : ∀ z : E3, Real.exp (-‖z‖ ^ 2 / (4 * s * 1)) = Real.exp (-(1 / (4 * s)) * ‖z‖ ^ 2) := by
    intro z; congr 1; field_simp
  simp_rw [e, h]
  have : π / (1 / (4 * s)) = 4 * π * s * 1 := by field_simp
  rw [this]; simp
  rw [← Real.rpow_add (by positivity)]; norm_num

lemma measurable_kern : Measurable (fun p : ℝ × E3 => kern 1 p.1 p.2) := by
  unfold kern; fun_prop

/-- second moment: `∫ k_s(z) ‖z‖² ≤ 8 · 2^{3/2} s` -/
lemma kern_moment (s : ℝ) (hs : 0 < s) :
    Integrable (fun z : E3 => kern 1 s z * ‖z‖ ^ 2) ∧
      ∫ z : E3, kern 1 s z * ‖z‖ ^ 2 ≤ 8 * 2 ^ (3 / 2 : ℝ) * s := by
  set c := (4 * π * s * 1) ^ (-(3 / 2 : ℝ))
  have hc : 0 < c := by positivity
  have hb : Integrable (fun z : E3 => (8 * s * c) * Real.exp (-(1 / (8 * s)) * ‖z‖ ^ 2)) :=
    (gauss_int (by positivity)).const_mul _
  have bd : ∀ z : E3, kern 1 s z * ‖z‖ ^ 2 ≤ (8 * s * c) * Real.exp (-(1 / (8 * s)) * ‖z‖ ^ 2) := by
    intro z
    unfold kern
    set t := ‖z‖ ^ 2 / (8 * s)
    have ht : 0 ≤ t := by positivity
    have e1 : ‖z‖ ^ 2 = 8 * s * t := by simp only [t]; field_simp
    have e2 : -‖z‖ ^ 2 / (4 * s * 1) = -t + -t := by rw [e1]; field_simp; ring
    have e3 : -(1 / (8 * s)) * ‖z‖ ^ 2 = -t := by rw [e1]; field_simp
    rw [e2, e3, Real.exp_add, e1]
    have : t * Real.exp (-t) ≤ 1 := by
      have := Real.add_one_le_exp t
      have h' : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-t)]
    have h0 := Real.exp_pos (-t)
    calc c * (Real.exp (-t) * Real.exp (-t)) * (8 * s * t) = (8 * s * c) * Real.exp (-t) * (t * Real.exp (-t)) := by ring
      _ ≤ (8 * s * c) * Real.exp (-t) * 1 := by
          apply mul_le_mul_of_nonneg_left this; positivity
      _ = _ := by ring
  have hm : Integrable (fun z : E3 => kern 1 s z * ‖z‖ ^ 2) :=
    hb.mono' ((kern_cont 1 s).mul (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kern_nonneg 1 s z one_pos hs) (sq_nonneg _))]
        exact bd z)
  refine ⟨hm, ?_⟩
  refine (integral_mono hm hb bd).trans (le_of_eq ?_)
  rw [integral_const_mul]
  have h := gauss_shift (1 / (8 * s)) (by positivity) 0
  simp only [inner_zero_left, add_zero, norm_zero, zero_div, Real.exp_zero, mul_one] at h
  rw [h]
  have e : π / (1 / (8 * s)) = 2 * (4 * π * s * 1) := by field_simp; ring
  rw [e, Real.mul_rpow (by norm_num) (by positivity)]
  simp only [c]
  have hp : (4 * π * s * 1) ^ (-(3 / 2 : ℝ)) * (4 * π * s * 1) ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have h0 : Real.exp ((0:ℝ) ^ 2 / (4 * (1 / (8 * s)))) = 1 := by simp
  rw [h0]
  linear_combination (8 * s * 2 ^ (3 / 2 : ℝ)) * hp

lemma neg_int_E3 (f : E3 → ℝ) : ∫ z, f (-z) = ∫ z, f z := integral_neg_eq_self f volume

namespace CMs
variable {N : ℕ}

lemma int_Ψ : Integrable (Ψ : CMs N → ℝ) := by
  refine (gauss_int (V := CMs N) (c := 1 / 2) (by norm_num)).congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [Ψ]; ring_nf

/-- integrability of the `PbN` integrand when `|ψ| ≤ B` and `φ` is integrable -/
lemma intPgen (i : Fin N) (s : ℝ) (hs : 0 < s) {φ ψ : CMs N → ℝ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (hφi : Integrable φ) (B : ℝ) (hB : ∀ r, |ψ r| ≤ B) :
    Integrable (fun p : CMs N × E3 => kern 1 s p.2 * (φ p.1 * ψ (p.1 - D i p.2)))
      (volume.prod volume) := by
  have hD := (hφi.norm.mul_prod (kern_int s hs)).const_mul B
  refine hD.mono' (measurable_PbN_integrand i s hφ hψ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  have hk := kern_nonneg 1 s p.2 one_pos hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk, abs_mul, Real.norm_eq_abs]
  have := hB (p.1 - D i p.2)
  have h0 := abs_nonneg (φ p.1)
  calc kern 1 s p.2 * (|φ p.1| * |ψ (p.1 - D i p.2)|) ≤ kern 1 s p.2 * (|φ p.1| * B) := by
        apply mul_le_mul_of_nonneg_left _ hk; exact mul_le_mul_of_nonneg_left this h0
    _ = B * (|φ p.1| * kern 1 s p.2) := by ring

/-- symmetry of the heat form -/
lemma PbN_symm (i : Fin N) (s : ℝ) (φ ψ : CMs N → ℝ)
    (h1 : Integrable (fun p : CMs N × E3 => kern 1 s p.2 * (φ p.1 * ψ (p.1 - D i p.2))) (volume.prod volume))
    (h2 : Integrable (fun p : CMs N × E3 => kern 1 s p.2 * (ψ p.1 * φ (p.1 - D i p.2))) (volume.prod volume)) :
    PbN i s φ ψ = PbN i s ψ φ := by
  unfold PbN
  rw [Measure.volume_eq_prod, integral_prod_symm _ h1, integral_prod_symm _ h2]
  have step : ∀ z : E3, ∫ r : CMs N, kern 1 s z * (φ r * ψ (r - D i z)) =
      ∫ r : CMs N, kern 1 s (-z) * (ψ r * φ (r - D i (-z))) := by
    intro z
    rw [← integral_add_right_eq_self (fun r => kern 1 s z * (φ r * ψ (r - D i z))) (D i z)]
    congr 1; funext r
    rw [kern_neg, D_neg, sub_neg_eq_add, add_sub_cancel_right]; ring
  simp_rw [step]
  exact neg_int_E3 (fun z : E3 => ∫ r : CMs N, kern 1 s z * (ψ r * φ (r - D i z)))

lemma PbN_χΨ (hN : 2 ≤ N) (i : Fin N) (s : ℝ) (hs : 0 < s) (χ : CMs N → ℝ)
    (h : Integrable (fun p : CMs N × E3 => kern 1 s p.2 * (χ p.1 * Ψ (p.1 - D i p.2))) (volume.prod volume)) :
    PbN i s χ Ψ = ∫ r : CMs N, χ r * (Ψ r * hS i s r) := by
  unfold PbN
  rw [Measure.volume_eq_prod, integral_prod _ h]
  congr 1; funext r
  have : ∀ z, kern 1 s z * (χ r * Ψ (r - D i z)) = χ r * (kern 1 s z * Ψ (r - D i z)) := by
    intro z; ring
  simp only; simp_rw [this]; rw [integral_const_mul, heatN' hN i s hs r]

lemma PbN_expand (i : Fin N) (s : ℝ) (t : ℝ) (φ χ : CMs N → ℝ)
    (h11 : Integrable (fun p : CMs N × E3 => kern 1 s p.2 * (φ p.1 * φ (p.1 - D i p.2))) (volume.prod volume))
    (h12 : Integrable (fun p : CMs N × E3 => kern 1 s p.2 * (φ p.1 * χ (p.1 - D i p.2))) (volume.prod volume))
    (h21 : Integrable (fun p : CMs N × E3 => kern 1 s p.2 * (χ p.1 * φ (p.1 - D i p.2))) (volume.prod volume))
    (h22 : Integrable (fun p : CMs N × E3 => kern 1 s p.2 * (χ p.1 * χ (p.1 - D i p.2))) (volume.prod volume)) :
    PbN i s (fun r => φ r + t * χ r) (fun r => φ r + t * χ r) =
      PbN i s φ φ + t * PbN i s φ χ + t * PbN i s χ φ + t ^ 2 * PbN i s χ χ := by
  unfold PbN
  have e : ∀ p : CMs N × E3, kern 1 s p.2 * ((φ p.1 + t * χ p.1) * (φ (p.1 - D i p.2) + t * χ (p.1 - D i p.2))) =
      kern 1 s p.2 * (φ p.1 * φ (p.1 - D i p.2)) + t * (kern 1 s p.2 * (φ p.1 * χ (p.1 - D i p.2)))
      + t * (kern 1 s p.2 * (χ p.1 * φ (p.1 - D i p.2))) + t ^ 2 * (kern 1 s p.2 * (χ p.1 * χ (p.1 - D i p.2))) := by
    intro p; ring
  simp_rw [e]
  rw [Measure.volume_eq_prod]
  have i1 : Integrable (fun p : CMs N × E3 => kern 1 s p.2 * (φ p.1 * φ (p.1 - D i p.2)) +
      t * (kern 1 s p.2 * (φ p.1 * χ (p.1 - D i p.2)))) (volume.prod volume) := h11.add (h12.const_mul t)
  have i2 : Integrable (fun p : CMs N × E3 => kern 1 s p.2 * (φ p.1 * φ (p.1 - D i p.2)) +
      t * (kern 1 s p.2 * (φ p.1 * χ (p.1 - D i p.2))) +
      t * (kern 1 s p.2 * (χ p.1 * φ (p.1 - D i p.2)))) (volume.prod volume) := i1.add (h21.const_mul t)
  rw [integral_add i2 (h22.const_mul _), integral_add i1 (h21.const_mul t),
    integral_add h11 (h12.const_mul t), integral_const_mul, integral_const_mul, integral_const_mul]
end CMs

namespace CMs
variable {N : ℕ}

/-- hypotheses on the perturbation `χ` -/
structure Bump (χ : CMs N → ℝ) (C R Lc : ℝ) : Prop where
  cont : Continuous χ
  bd : ∀ r, |χ r| ≤ C
  supp : ∀ r, R < ‖r‖ → χ r = 0
  lip : ∀ r r', |χ r - χ r'| ≤ Lc * ‖r - r'‖

lemma Bump.hcs {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) : HasCompactSupport χ :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) (fun r hr => h.supp r (by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hr))

lemma Bump.int_mul {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) {g : CMs N → ℝ}
    (hg : Continuous g) : Integrable (fun r => g r * χ r) :=
  (hg.mul h.cont).integrable_of_hasCompactSupport (h.hcs.mul_left)

lemma Bump.int {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) : Integrable χ := by
  simpa using h.int_mul (g := fun _ => (1:ℝ)) continuous_const

lemma Bump.int_sq {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) : Integrable (fun r => χ r ^ 2) := by
  simpa [sq] using h.int_mul h.cont

lemma Bump.C_nonneg {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) : 0 ≤ C :=
  (abs_nonneg _).trans (h.bd 0)

lemma Bump.delta_sq {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) (hN : 2 ≤ N) (i : Fin N)
    (r : CMs N) (z : E3) :
    (χ r - χ (r - D i z)) ^ 2 ≤ Lc ^ 2 * aN N * ‖z‖ ^ 2 *
      ((Metric.closedBall (0 : CMs N) R).indicator 1 r +
        (Metric.closedBall (0 : CMs N) R).indicator 1 (r - D i z)) := by
  have hL := h.lip r (r - D i z)
  rw [sub_sub_cancel] at hL
  have hD : ‖D i z‖ ^ 2 = aN N * ‖z‖ ^ 2 := norm_D_sq i z (by omega)
  have hsq : (χ r - χ (r - D i z)) ^ 2 ≤ Lc ^ 2 * aN N * ‖z‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hL 2
    rw [sq_abs, mul_pow, hD] at this; linarith
  have h0 : 0 ≤ Lc ^ 2 * aN N * ‖z‖ ^ 2 := by have := aN_pos hN; positivity
  by_cases h1 : r ∈ Metric.closedBall (0 : CMs N) R
  · rw [Set.indicator_of_mem h1]
    have : 0 ≤ (Metric.closedBall (0 : CMs N) R).indicator (1 : CMs N → ℝ) (r - D i z) :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    simp only [Pi.one_apply]; nlinarith
  by_cases h2 : r - D i z ∈ Metric.closedBall (0 : CMs N) R
  · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
    simp only [Pi.one_apply]; linarith
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at h1 h2
    have e0 : (χ r - χ (r - D i z)) ^ 2 = 0 := by rw [h.supp r h1, h.supp _ h2]; ring
    rw [e0]
    exact mul_nonneg h0 (add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _))

lemma int_kern_sq_shift (i : Fin N) (s : ℝ) (hs : 0 < s) {χ : CMs N → ℝ} (hc : Continuous χ)
    (h2 : Integrable (fun r => χ r ^ 2)) :
    Integrable (fun p : CMs N × E3 => kern 1 s p.2 * χ (p.1 - D i p.2) ^ 2) (volume.prod volume) := by
  have hm : Continuous (fun p : CMs N × E3 => kern 1 s p.2 * χ (p.1 - D i p.2) ^ 2) :=
    ((kern_cont 1 s).comp continuous_snd).mul ((hc.comp (continuous_fst.sub
      ((continuous_D i).comp continuous_snd))).pow 2)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · refine Filter.Eventually.of_forall fun z => ?_
    exact ((h2.comp_sub_right (D i z)).const_mul (kern 1 s z))
  · refine ((kern_int s hs).mul_const (∫ r, χ r ^ 2)).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only
    have : ∀ r : CMs N, ‖kern 1 s z * χ (r - D i z) ^ 2‖ = kern 1 s z * χ (r - D i z) ^ 2 := fun r =>
      by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kern_nonneg 1 s z one_pos hs) (sq_nonneg _))]
    simp_rw [this]; rw [integral_const_mul, integral_sub_right_eq_self (fun r => χ r ^ 2) (D i z)]

set_option maxHeartbeats 1000000 in
/-- `∫ χ² - ⟨χ, e^{-s p_i²} χ⟩ ≤ M s` and `≥ 0` -/
lemma Bump.E_bound {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) (hN : 2 ≤ N) (i : Fin N)
    (s : ℝ) (hs : 0 < s) :
    0 ≤ (∫ r, χ r ^ 2) - PbN i s χ χ ∧ (∫ r, χ r ^ 2) - PbN i s χ χ ≤
      Lc ^ 2 * aN N * (2 * (volume (Metric.closedBall (0 : CMs N) R)).toReal) *
        (8 * 2 ^ (3 / 2 : ℝ) * s) := by
  set B := Metric.closedBall (0 : CMs N) R
  set μB := (volume B).toReal
  have hB : volume B < ⊤ := measure_closedBall_lt_top
  have J1 : Integrable (fun p : CMs N × E3 => kern 1 s p.2 * χ p.1 ^ 2) (volume.prod volume) := by
    refine (h.int_sq.mul_prod (kern_int s hs)).congr (Filter.Eventually.of_forall fun p => ?_)
    simp only; ring
  have J2 := int_kern_sq_shift i s hs h.cont h.int_sq
  have J3 := intPgen i s hs h.cont h.cont h.int C h.bd
  have J12 : Integrable (fun p : CMs N × E3 => kern 1 s p.2 * χ p.1 ^ 2 +
      kern 1 s p.2 * χ (p.1 - D i p.2) ^ 2) (volume.prod volume) := J1.add J2
  set Fd := fun p : CMs N × E3 => kern 1 s p.2 * (χ p.1 - χ (p.1 - D i p.2)) ^ 2
  have eF : ∀ p, Fd p = kern 1 s p.2 * χ p.1 ^ 2 + kern 1 s p.2 * χ (p.1 - D i p.2) ^ 2
      - 2 * (kern 1 s p.2 * (χ p.1 * χ (p.1 - D i p.2))) := by intro p; simp only [Fd]; ring
  have JF : Integrable Fd (volume.prod volume) :=
    (J12.sub (J3.const_mul 2)).congr (Filter.Eventually.of_forall fun p => (eF p).symm)
  have I1 : ∫ p, kern 1 s p.2 * χ p.1 ^ 2 ∂(volume.prod volume) = ∫ r, χ r ^ 2 := by
    rw [integral_prod _ J1]; congr 1; funext r; simp only
    rw [integral_mul_const, kern_integral s hs, one_mul]
  have I2 : ∫ p, kern 1 s p.2 * χ (p.1 - D i p.2) ^ 2 ∂(volume.prod volume) = ∫ r, χ r ^ 2 := by
    rw [integral_prod_symm _ J2]
    simp only
    have : ∀ z : E3, ∫ r : CMs N, kern 1 s z * χ (r - D i z) ^ 2 = kern 1 s z * ∫ r, χ r ^ 2 := by
      intro z; rw [integral_const_mul, integral_sub_right_eq_self (fun r => χ r ^ 2) (D i z)]
    simp_rw [this]; rw [integral_mul_const, kern_integral s hs, one_mul]
  have IF : ∫ p, Fd p ∂(volume.prod volume) = 2 * ((∫ r, χ r ^ 2) - PbN i s χ χ) := by
    simp_rw [eF]
    rw [integral_sub J12 (J3.const_mul 2), integral_add J1 J2, I1, I2, integral_const_mul]
    unfold PbN; rw [Measure.volume_eq_prod]; ring
  have Fnn : 0 ≤ ∫ p, Fd p ∂(volume.prod volume) :=
    integral_nonneg (fun p => mul_nonneg (kern_nonneg 1 s p.2 one_pos hs) (sq_nonneg _))
  refine ⟨by linarith, ?_⟩
  -- the upper bound
  have hmom := kern_moment s hs
  set M0 := Lc ^ 2 * aN N
  have inner : ∀ z : E3, ∫ r : CMs N, Fd (r, z) ≤ kern 1 s z * ‖z‖ ^ 2 * (M0 * (2 * μB)) := by
    intro z
    have hk := kern_nonneg 1 s z one_pos hs
    have hind : Integrable (fun r : CMs N => B.indicator (1 : CMs N → ℝ) r) :=
      (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hB.ne)
    have hind2 : Integrable (fun r : CMs N => B.indicator (1 : CMs N → ℝ) (r - D i z)) :=
      hind.comp_sub_right (D i z)
    have hdom : Integrable (fun r : CMs N => kern 1 s z * (M0 * ‖z‖ ^ 2 *
        (B.indicator 1 r + B.indicator 1 (r - D i z)))) :=
      ((hind.add hind2).const_mul _).const_mul _
    have hFz : Integrable (fun r : CMs N => Fd (r, z)) := by
      have e : (fun r : CMs N => Fd (r, z)) = fun r => kern 1 s z * (χ r - χ (r - D i z)) ^ 2 := rfl
      rw [e]
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun r => ?_)
      · have hc : Continuous (fun r : CMs N => kern 1 s z * (χ r - χ (r - D i z)) ^ 2) :=
          continuous_const.mul ((h.cont.sub (h.cont.comp (continuous_id.sub continuous_const))).pow 2)
        exact hc.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (h.delta_sq hN i r z) hk
    refine (integral_mono hFz hdom (fun r => ?_)).trans (le_of_eq ?_)
    · show kern 1 s z * (χ r - χ (r - D i z)) ^ 2 ≤ _
      exact mul_le_mul_of_nonneg_left (h.delta_sq hN i r z) hk
    · rw [integral_const_mul, integral_const_mul, integral_add hind hind2,
        integral_sub_right_eq_self (fun r => B.indicator (1 : CMs N → ℝ) r) (D i z)]
      rw [integral_indicator_one measurableSet_closedBall]
      simp only [μB, measureReal_def]; ring
  have outerI : Integrable (fun z : E3 => kern 1 s z * ‖z‖ ^ 2 * (M0 * (2 * μB))) :=
    hmom.1.mul_const _
  have hswap := integral_prod_symm Fd JF
  have : ∫ p, Fd p ∂(volume.prod volume) ≤ ∫ z : E3, kern 1 s z * ‖z‖ ^ 2 * (M0 * (2 * μB)) := by
    rw [hswap]
    exact integral_mono JF.integral_prod_right outerI inner
  rw [integral_mul_const] at this
  have hM : 0 ≤ M0 * (2 * μB) := by have := aN_pos hN; positivity
  have := this.trans (mul_le_mul_of_nonneg_right hmom.2 hM)
  nlinarith
end CMs

namespace CMs
variable {N : ℕ}

lemma A_eq (hN : 2 ≤ N) (m : ℝ) (i : Fin N) (s : ℝ) (hs : 0 < s) :
    s ^ (-(3 / 2 : ℝ)) * ((∫ r : CMs N, Ψ r ^ 2) - Real.exp (-s * m ^ 2) * PbN i s Ψ Ψ) =
      ∫ r : CMs N, Kint (aN N) m ‖L (uI i) r‖ s * Ψ r ^ 2 := by
  have ha := aN_pos hN
  rw [PbN_Ψ hN i s hs, ← integral_const_mul, ← integral_sub int_Ψsq ((int_Ψsq_hS hN i s hs).const_mul _),
    ← integral_const_mul]
  congr 1; funext r
  unfold Kint; rw [hfun_eq' _ m s _ ha hs]
  simp only [hS]; ring

lemma A_int (hN : 2 ≤ N) (m : ℝ) (i : Fin N) :
    IntegrableOn (fun s => s ^ (-(3 / 2 : ℝ)) * ((∫ r : CMs N, Ψ r ^ 2) -
      Real.exp (-s * m ^ 2) * PbN i s Ψ Ψ)) (Ioi 0) := by
  have : IntegrableOn (fun s => ∫ r : CMs N, Kint (aN N) m ‖L (uI i) r‖ s * Ψ r ^ 2) (Ioi 0) :=
    (intJ hN m (uI i) (uI_sq i hN)).integral_prod_left
  exact IntegrableOn.congr_fun this (fun s hs => (A_eq hN m i s hs).symm) measurableSet_Ioi

lemma Bump.PbN_abs {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) (i : Fin N) (s : ℝ) (hs : 0 < s) :
    |PbN i s χ χ| ≤ C * ∫ r, |χ r| := by
  unfold PbN
  have hb : Integrable (fun p : CMs N × E3 => C * (|χ p.1| * kern 1 s p.2)) (volume.prod volume) :=
    (h.int.norm.mul_prod (kern_int s hs)).const_mul C
  rw [Measure.volume_eq_prod, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun p => ?_)).trans (le_of_eq ?_)
  · have hk := kern_nonneg 1 s p.2 one_pos hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk, abs_mul]
    have := h.bd (p.1 - D i p.2)
    have h0 := abs_nonneg (χ p.1)
    calc kern 1 s p.2 * (|χ p.1| * |χ (p.1 - D i p.2)|) ≤ kern 1 s p.2 * (|χ p.1| * C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this h0) hk
      _ = C * (|χ p.1| * kern 1 s p.2) := by ring
  · rw [integral_const_mul, integral_prod_mul (fun r => |χ r|) (kern 1 s), kern_integral s hs, mul_one]

lemma Bump.PbN_meas {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) (i : Fin N) :
    Measurable (fun s => PbN i s χ χ) := by
  have hF : Measurable (fun q : ℝ × (CMs N × E3) => kern 1 q.1 q.2.2 * (χ q.2.1 * χ (q.2.1 - D i q.2.2))) :=
    (measurable_kern.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul
      ((h.cont.measurable.comp (measurable_fst.comp measurable_snd)).mul
        (h.cont.measurable.comp ((continuous_fst.sub ((continuous_D i).comp continuous_snd)).measurable.comp
          measurable_snd)))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (CMs N × E3)))).measurable

/-- **Finite kinetic energy of the perturbation** -/
lemma Bump.C_int {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) (hN : 2 ≤ N) (m : ℝ) (i : Fin N) :
    IntegrableOn (fun s => s ^ (-(3 / 2 : ℝ)) * ((∫ r, χ r ^ 2) -
      Real.exp (-s * m ^ 2) * PbN i s χ χ)) (Ioi 0) := by
  set M := Lc ^ 2 * aN N * (2 * (volume (Metric.closedBall (0 : CMs N) R)).toReal) * (8 * 2 ^ (3 / 2 : ℝ))
  set P := C * ∫ r, |χ r|
  set Q := ∫ r, χ r ^ 2
  have hP : 0 ≤ P := mul_nonneg h.C_nonneg (integral_nonneg fun r => abs_nonneg _)
  have hQ : 0 ≤ Q := integral_nonneg fun r => sq_nonneg _
  have hM : 0 ≤ M := by have := aN_pos hN; positivity
  set M' := M + m ^ 2 * P + Q + P
  refine (gS_integrable.const_mul M').mono' ?_ ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    exact (measurable_id.pow_const _).mul (measurable_const.sub
      ((by fun_prop : Measurable fun s : ℝ => Real.exp (-s * m ^ 2)).mul (h.PbN_meas i)))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have hs0 : (0:ℝ) < s := hs
    have hpb := h.PbN_abs i s hs0
    have hE := h.E_bound hN i s hs0
    have he0 := Real.exp_pos (-s * m ^ 2)
    have he1 : Real.exp (-s * m ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m])
    have he2 : 1 - Real.exp (-s * m ^ 2) ≤ s * m ^ 2 := by
      have := Real.add_one_le_exp (-s * m ^ 2); linarith
    have hsp := Real.rpow_pos_of_pos hs0 (-(3 / 2 : ℝ))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hsp]
    rcases lt_or_ge s 1 with h1 | h1
    · have hmin : gS s = s ^ (-(1 / 2 : ℝ)) := by
        unfold gS; apply min_eq_left
        exact Real.rpow_le_rpow_of_exponent_ge hs0 h1.le (by norm_num)
      rw [hmin]
      have e : s * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_one_add' hs0.le (by norm_num)]; norm_num
      have key : |Q - Real.exp (-s * m ^ 2) * PbN i s χ χ| ≤ s * (M + m ^ 2 * P) := by
        have eq : Q - Real.exp (-s * m ^ 2) * PbN i s χ χ =
            (Q - PbN i s χ χ) + (1 - Real.exp (-s * m ^ 2)) * PbN i s χ χ := by ring
        rw [eq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg hE.1, abs_mul, abs_of_nonneg (by linarith)]
        have h2 : (1 - Real.exp (-s * m ^ 2)) * |PbN i s χ χ| ≤ (s * m ^ 2) * P :=
          mul_le_mul he2 hpb (abs_nonneg _) (by positivity)
        have h3 : Q - PbN i s χ χ ≤ M * s := by simp only [M, Q] at hE ⊢; linarith [hE.2]
        nlinarith
      calc s ^ (-(3 / 2 : ℝ)) * |Q - Real.exp (-s * m ^ 2) * PbN i s χ χ|
          ≤ s ^ (-(3 / 2 : ℝ)) * (s * (M + m ^ 2 * P)) := mul_le_mul_of_nonneg_left key hsp.le
        _ = (M + m ^ 2 * P) * s ^ (-(1 / 2 : ℝ)) := by rw [← e]; ring
        _ ≤ M' * s ^ (-(1 / 2 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hs0 _).le
            simp only [M']; linarith
    · have hmin : gS s = s ^ (-(3 / 2 : ℝ)) := by
        unfold gS; apply min_eq_right
        exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      rw [hmin]
      have key : |Q - Real.exp (-s * m ^ 2) * PbN i s χ χ| ≤ Q + P := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hQ, abs_mul, abs_of_pos he0]
        have := mul_le_mul he1 hpb (abs_nonneg _) zero_le_one
        linarith
      calc s ^ (-(3 / 2 : ℝ)) * |Q - Real.exp (-s * m ^ 2) * PbN i s χ χ|
          ≤ s ^ (-(3 / 2 : ℝ)) * (Q + P) := mul_le_mul_of_nonneg_left key hsp.le
        _ ≤ M' * s ^ (-(3 / 2 : ℝ)) := by
            rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ hsp.le
            simp only [M']; nlinarith [sq_nonneg m]
end CMs

namespace CMs
variable {N : ℕ}

lemma Ψ_abs_le (r : CMs N) : |Ψ r| ≤ 1 := by rw [abs_of_pos (Ψ_pos r)]; exact Ψ_le_one r

lemma Bump.B_eq {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) (hN : 2 ≤ N) (m : ℝ) (i : Fin N)
    (s : ℝ) (hs : 0 < s) :
    s ^ (-(3 / 2 : ℝ)) * ((∫ r : CMs N, Ψ r * χ r) - Real.exp (-s * m ^ 2) * PbN i s χ Ψ) =
      ∫ r : CMs N, Kint (aN N) m ‖L (uI i) r‖ s * (Ψ r * χ r) := by
  have ha := aN_pos hN
  have h21 := intPgen i s hs h.cont continuous_Ψ h.int 1 Ψ_abs_le
  have hc : Integrable (fun r : CMs N => χ r * (Ψ r * hS i s r)) := by
    have := h.int_mul (continuous_Ψ.mul (continuous_hS i s))
    refine this.congr (Filter.Eventually.of_forall fun r => ?_); simp only [Pi.mul_apply]; ring
  have hΨχ : Integrable (fun r : CMs N => Ψ r * χ r) := h.int_mul continuous_Ψ
  rw [PbN_χΨ hN i s hs χ h21, ← integral_const_mul, ← integral_sub hΨχ (hc.const_mul _),
    ← integral_const_mul]
  congr 1; funext r
  unfold Kint; rw [hfun_eq' _ m s _ ha hs]
  simp only [hS]; ring

lemma Bump.intJχ {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) (hN : 2 ≤ N) (m : ℝ) (i : Fin N) :
    Integrable (fun p : ℝ × CMs N => Kint (aN N) m ‖L (uI i) p.2‖ p.1 * (Ψ p.2 * χ p.2))
      ((volume.restrict (Ioi 0)).prod volume) := by
  set a := aN N
  have ha := aN_pos hN
  have hB : Integrable (fun r : CMs N => ‖(Bf a m ‖r‖ * Ψ r) * χ r‖) :=
    (h.int_mul (((continuous_Bf a m).comp continuous_norm).mul continuous_Ψ)).norm
  have hD := gS_integrable.mul_prod hB
  refine hD.mono' ?_ ?_
  · exact (((measurable_Kint a m).comp (((continuous_L (uI i)).norm.measurable.comp measurable_snd).prodMk
      measurable_fst)).mul ((continuous_Ψ.mul h.cont).measurable.comp measurable_snd)).aestronglyMeasurable
  · have hμ : (volume.restrict (Ioi (0:ℝ))).prod (volume : Measure (CMs N)) =
        (volume.prod volume).restrict (Ioi 0 ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hμ, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
    refine Filter.Eventually.of_forall fun p hp => ?_
    have hs : 0 < p.1 := hp.1
    have h1 := Kint_bound a m ‖L (uI i) p.2‖ p.1 ha hs
    have h2 : Bf a m ‖L (uI i) p.2‖ ≤ Bf a m ‖p.2‖ :=
      Bf_mono a m _ _ ha.le (pow_le_pow_left₀ (norm_nonneg _) (norm_L_le _ (uI_sq i hN) p.2) 2)
    have hg : 0 ≤ gS p.1 := le_min (Real.rpow_pos_of_pos hs _).le (Real.rpow_pos_of_pos hs _).le
    have hBf := Bf_nonneg a m ‖p.2‖ ha.le
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Ψ_pos p.2), abs_of_nonneg hBf]
    have hq : 0 ≤ Ψ p.2 * |χ p.2| := mul_nonneg (Ψ_pos _).le (abs_nonneg _)
    calc |Kint a m ‖L (uI i) p.2‖ p.1| * (Ψ p.2 * |χ p.2|)
        ≤ Bf a m ‖L (uI i) p.2‖ * gS p.1 * (Ψ p.2 * |χ p.2|) := mul_le_mul_of_nonneg_right h1 hq
      _ ≤ Bf a m ‖p.2‖ * gS p.1 * (Ψ p.2 * |χ p.2|) := by
          apply mul_le_mul_of_nonneg_right _ hq; exact mul_le_mul_of_nonneg_right h2 hg
      _ = gS p.1 * (Bf a m ‖p.2‖ * Ψ p.2 * |χ p.2|) := by ring

/-- **Kinetic energy of the perturbed state** `Ψ + tχ`. -/
theorem Bump.TiN_expand {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) (hN : 2 ≤ N) (m : ℝ)
    (i : Fin N) (t : ℝ) :
    TiN m i (fun r => Ψ r + t * χ r) = TiN m i Ψ +
      2 * t * (∫ r : CMs N, K (aN N) m ‖L (uI i) r‖ * (Ψ r * χ r)) + t ^ 2 * TiN m i χ := by
  unfold TiN
  have hΨχ : Integrable (fun r : CMs N => Ψ r * χ r) := h.int_mul continuous_Ψ
  have hsq : ∫ r : CMs N, (Ψ r + t * χ r) ^ 2 = (∫ r : CMs N, Ψ r ^ 2) + 2 * t * (∫ r, Ψ r * χ r) +
      t ^ 2 * ∫ r, χ r ^ 2 := by
    have e : ∀ r : CMs N, (Ψ r + t * χ r) ^ 2 = Ψ r ^ 2 + 2 * t * (Ψ r * χ r) + t ^ 2 * χ r ^ 2 := by
      intro r; ring
    simp_rw [e]
    have i1 : Integrable (fun r : CMs N => Ψ r ^ 2 + 2 * t * (Ψ r * χ r)) := int_Ψsq.add (hΨχ.const_mul _)
    rw [integral_add i1 (h.int_sq.const_mul _), integral_add int_Ψsq (hΨχ.const_mul _),
      integral_const_mul, integral_const_mul]
  set B : ℝ → ℝ := fun s => s ^ (-(3 / 2 : ℝ)) * ((∫ r : CMs N, Ψ r * χ r) - Real.exp (-s * m ^ 2) * PbN i s χ Ψ)
  set A : ℝ → ℝ := fun s => s ^ (-(3 / 2 : ℝ)) * ((∫ r : CMs N, Ψ r ^ 2) - Real.exp (-s * m ^ 2) * PbN i s Ψ Ψ)
  set Cc : ℝ → ℝ := fun s => s ^ (-(3 / 2 : ℝ)) * ((∫ r, χ r ^ 2) - Real.exp (-s * m ^ 2) * PbN i s χ χ)
  have hBint : IntegrableOn B (Ioi 0) := by
    have : IntegrableOn (fun s => ∫ r : CMs N, Kint (aN N) m ‖L (uI i) r‖ s * (Ψ r * χ r)) (Ioi 0) :=
      (h.intJχ hN m i).integral_prod_left
    exact IntegrableOn.congr_fun this (fun s hs => (h.B_eq hN m i s hs).symm) measurableSet_Ioi
  have hpt : ∀ s ∈ Ioi (0:ℝ), s ^ (-(3 / 2 : ℝ)) * ((∫ r : CMs N, (Ψ r + t * χ r) ^ 2) -
      Real.exp (-s * m ^ 2) * PbN i s (fun r => Ψ r + t * χ r) (fun r => Ψ r + t * χ r)) =
      A s + 2 * t * B s + t ^ 2 * Cc s := by
    intro s hs
    have hs0 : (0:ℝ) < s := hs
    have h11 := intP hN i s hs0
    have h12 := intPgen i s hs0 continuous_Ψ h.cont int_Ψ C h.bd
    have h21 := intPgen i s hs0 h.cont continuous_Ψ h.int 1 Ψ_abs_le
    have h22 := intPgen i s hs0 h.cont h.cont h.int C h.bd
    rw [hsq, PbN_expand i s t Ψ χ h11 h12 h21 h22, PbN_symm i s Ψ χ h12 h21]
    simp only [A, B, Cc]; ring
  have hcross : ∫ s in Ioi 0, B s = 2 * Real.sqrt π * ∫ r : CMs N, K (aN N) m ‖L (uI i) r‖ * (Ψ r * χ r) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => h.B_eq hN m i s (mem_Ioi.mp hs))]
    rw [integral_integral_swap (h.intJχ hN m i), ← integral_const_mul]
    congr 1; funext r
    rw [integral_mul_const]; unfold K; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have i1 : IntegrableOn (fun s => A s + 2 * t * B s) (Ioi 0) := (A_int hN m i).add (hBint.const_mul _)
  rw [integral_add i1 ((h.C_int hN m i).const_mul _), integral_add (A_int hN m i) (hBint.const_mul _),
    integral_const_mul, integral_const_mul, hcross]
  have hp : (2 * Real.sqrt π) ≠ 0 := by positivity
  have key : (2 * Real.sqrt π)⁻¹ * (2 * Real.sqrt π) = 1 := inv_mul_cancel₀ hp
  linear_combination (2 * t * ∫ r : CMs N, K (aN N) m ‖L (uI i) r‖ * (Ψ r * χ r)) * key
end CMs

namespace CMs
variable {N : ℕ}

lemma continuous_Vpot (hN : 2 ≤ N) (m : ℝ) : Continuous (Vpot N m) := by
  unfold Vpot; exact continuous_const.mul ((continuous_K _ m (aN_pos hN)).comp (continuous_id.div_const _))

lemma continuous_pairV {V : ℝ → ℝ} (hV : Continuous V) : Continuous (pairV V : CMs N → ℝ) := by
  unfold pairV
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
  by_cases h : i < j
  · simp only [h, if_true]; exact hV.comp ((continuous_pos i).sub (continuous_pos j)).norm
  · simp only [h, if_false]; exact continuous_const

lemma int_pairV_Ψsq (hN : 2 ≤ N) (m : ℝ) :
    Integrable (fun r : CMs N => pairV (Vpot N m) r * Ψ r ^ 2) := by
  have hpi : ∀ i j : Fin N, i < j → Integrable (fun r : CMs N => Vpot N m ‖r.pos i - r.pos j‖ * Ψ r ^ 2) := by
    intro i j hij
    have e : ∀ r : CMs N, Vpot N m ‖r.pos i - r.pos j‖ * Ψ r ^ 2 =
        -(2 / ((N : ℝ) - 1)) * (K (aN N) m ‖L (vP i j) r‖ * Ψ r ^ 2) := by
      intro r; rw [norm_L_vP]; unfold Vpot; ring
    simp_rw [e]; exact (intK hN m _ (vP_sq i j hij.ne)).const_mul _
  have e : ∀ r : CMs N, pairV (Vpot N m) r * Ψ r ^ 2 = ∑ i : Fin N, ∑ j : Fin N,
      (if i < j then Vpot N m ‖r.pos i - r.pos j‖ * Ψ r ^ 2 else 0) := by
    intro r; unfold pairV; rw [Finset.sum_mul]; congr 1; funext i; rw [Finset.sum_mul]
    congr 1; funext j; split_ifs <;> simp
  simp_rw [e]
  refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ?_))
  by_cases h : i < j
  · simp only [h, if_true]; exact hpi i j h
  · simp only [h, if_false]; exact integrable_zero _ _ _

/-- the defect `W = Σ_i K(|r_i|/√a) + Σ_{i<j} V(|r_i - r_j|)` (so that `HΨ = WΨ`) -/
noncomputable def Wf (N : ℕ) (m : ℝ) (r : CMs N) : ℝ :=
  (∑ i, K (aN N) m ‖L (uI i) r‖) + pairV (Vpot N m) r

lemma continuous_Wf (hN : 2 ≤ N) (m : ℝ) : Continuous (Wf N m) := by
  unfold Wf
  exact (continuous_finsetSum _ (fun i _ => (continuous_K _ m (aN_pos hN)).comp (continuous_L _).norm)).add
    (continuous_pairV (continuous_Vpot hN m))

/-- **Energy of the perturbed state**: `⟨Ψ+tχ, H(Ψ+tχ)⟩ = 2t ∫ W Ψ χ + t² ⟨χ, Hχ⟩`. -/
theorem Bump.QN_expand {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) (hN : 2 ≤ N) (m t : ℝ) :
    QN m (Vpot N m) (fun r => Ψ r + t * χ r) =
      2 * t * (∫ r, Wf N m r * (Ψ r * χ r)) + t ^ 2 * QN m (Vpot N m) χ := by
  have h0 := QN_Ψ (N := N) hN m
  have hPc := continuous_pairV (N := N) (continuous_Vpot hN m)
  have hX : ∫ r, Wf N m r * (Ψ r * χ r) = (∑ i, ∫ r : CMs N, K (aN N) m ‖L (uI i) r‖ * (Ψ r * χ r)) +
      ∫ r, pairV (Vpot N m) r * (Ψ r * χ r) := by
    have hi : ∀ i : Fin N, Integrable (fun r : CMs N => K (aN N) m ‖L (uI i) r‖ * (Ψ r * χ r)) := by
      intro i
      have := h.int_mul (((continuous_K _ m (aN_pos hN)).comp (continuous_L (uI i)).norm).mul continuous_Ψ)
      refine this.congr (Filter.Eventually.of_forall fun r => ?_); simp only [Pi.mul_apply, Function.comp]; ring
    have hp : Integrable (fun r : CMs N => pairV (Vpot N m) r * (Ψ r * χ r)) := by
      have := h.int_mul (hPc.mul continuous_Ψ)
      refine this.congr (Filter.Eventually.of_forall fun r => ?_); simp only [Pi.mul_apply, Function.comp]; ring
    rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_add (integrable_finsetSum _ (fun i _ => hi i)) hp]
    congr 1; funext r; unfold Wf; rw [add_mul, Finset.sum_mul]
  have hV : ∫ r : CMs N, pairV (Vpot N m) r * (Ψ r + t * χ r) ^ 2 = (∫ r : CMs N, pairV (Vpot N m) r * Ψ r ^ 2) +
      2 * t * (∫ r : CMs N, pairV (Vpot N m) r * (Ψ r * χ r)) + t ^ 2 * ∫ r : CMs N, pairV (Vpot N m) r * χ r ^ 2 := by
    have i1 := int_pairV_Ψsq (N := N) hN m
    have i2 : Integrable (fun r : CMs N => pairV (Vpot N m) r * (Ψ r * χ r)) := by
      have := h.int_mul (hPc.mul continuous_Ψ)
      refine this.congr (Filter.Eventually.of_forall fun r => ?_); simp only [Pi.mul_apply, Function.comp]; ring
    have i3 : Integrable (fun r : CMs N => pairV (Vpot N m) r * χ r ^ 2) := by
      have := h.int_mul (hPc.mul h.cont)
      refine this.congr (Filter.Eventually.of_forall fun r => ?_); simp only [Pi.mul_apply, Function.comp]; ring
    have e : ∀ r : CMs N, pairV (Vpot N m) r * (Ψ r + t * χ r) ^ 2 = pairV (Vpot N m) r * Ψ r ^ 2 +
        2 * t * (pairV (Vpot N m) r * (Ψ r * χ r)) + t ^ 2 * (pairV (Vpot N m) r * χ r ^ 2) := by
      intro r; ring
    simp_rw [e]
    have i12 : Integrable (fun r : CMs N => pairV (Vpot N m) r * Ψ r ^ 2 +
        2 * t * (pairV (Vpot N m) r * (Ψ r * χ r))) := i1.add (i2.const_mul _)
    rw [integral_add i12 (i3.const_mul _), integral_add i1 (i2.const_mul _), integral_const_mul,
      integral_const_mul]
  unfold QN at h0 ⊢
  unfold TN at h0 ⊢
  simp_rw [h.TiN_expand hN m _ t]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hV, hX]
  linear_combination h0
end CMs

namespace CMs
variable {N : ℕ}

/-- relabelling the particles by `σ` -/
def perm (σ : Equiv.Perm (Fin N)) (r : CMs N) : CMs N :=
  mk (fun i => r.pos (σ i)) (by rw [Equiv.sum_comp σ (fun i => r.pos i)]; exact sum_pos r)

@[simp] lemma pos_perm (σ : Equiv.Perm (Fin N)) (r : CMs N) (i : Fin N) : (perm σ r).pos i = r.pos (σ i) := rfl

lemma norm_perm (σ : Equiv.Perm (Fin N)) (r : CMs N) : ‖perm σ r‖ = ‖r‖ := by
  have : ‖perm σ r‖ ^ 2 = ‖r‖ ^ 2 := by
    rw [norm_sq, norm_sq]; simp only [pos_perm]; exact Equiv.sum_comp σ (fun i => ‖r.pos i‖ ^ 2)
  have := congrArg Real.sqrt this
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

lemma perm_sub (σ : Equiv.Perm (Fin N)) (r s : CMs N) : perm σ (r - s) = perm σ r - perm σ s := by
  apply ext'; intro i; simp

noncomputable def permL (σ : Equiv.Perm (Fin N)) : CMs N →ₗ[ℝ] CMs N where
  toFun := perm σ
  map_add' r s := by apply ext'; intro i; simp
  map_smul' c r := by apply ext'; intro i; simp

lemma continuous_perm (σ : Equiv.Perm (Fin N)) : Continuous (perm σ : CMs N → CMs N) :=
  (permL σ).continuous_of_finiteDimensional

lemma perm_perm (σ τ : Equiv.Perm (Fin N)) (r : CMs N) : perm σ (perm τ r) = perm (τ * σ) r := by
  apply ext'; intro i; simp [Equiv.Perm.mul_apply]

lemma Ψ_perm (σ : Equiv.Perm (Fin N)) (r : CMs N) : Ψ (perm σ r) = Ψ r := by
  unfold Ψ; rw [norm_perm]

lemma norm_L_uI (hN : 2 ≤ N) (i : Fin N) (r : CMs N) : ‖L (uI i) r‖ = ‖r.pos i‖ / Real.sqrt (aN N) := by
  rw [L_uI, norm_smul, Real.norm_eq_abs, abs_of_pos (by have := aN_pos hN; positivity)]; ring

lemma pairV_eq (V : ℝ → ℝ) (r : CMs N) :
    2 * pairV V r = (∑ i, ∑ j, V ‖r.pos i - r.pos j‖) - ∑ i, V ‖r.pos i - r.pos i‖ :=
  sym_pair_sum (fun i j => V ‖r.pos i - r.pos j‖) (fun i j => by rw [norm_sub_rev])

lemma pairV_perm (V : ℝ → ℝ) (σ : Equiv.Perm (Fin N)) (r : CMs N) : pairV V (perm σ r) = pairV V r := by
  have h1 := pairV_eq V (perm σ r)
  have h2 := pairV_eq V r
  simp only [pos_perm] at h1
  have e1 : ∑ i, ∑ j, V ‖r.pos (σ i) - r.pos (σ j)‖ = ∑ i, ∑ j, V ‖r.pos i - r.pos j‖ := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j, V ‖r.pos i - r.pos j‖)]
    congr 1; funext i; exact Equiv.sum_comp σ (fun j => V ‖r.pos (σ i) - r.pos j‖)
  have e2 : ∑ i, V ‖r.pos (σ i) - r.pos (σ i)‖ = ∑ i, V ‖r.pos i - r.pos i‖ :=
    Equiv.sum_comp σ (fun i => V ‖r.pos i - r.pos i‖)
  rw [e1, e2] at h1; linarith

lemma Wf_perm (hN : 2 ≤ N) (m : ℝ) (σ : Equiv.Perm (Fin N)) (r : CMs N) : Wf N m (perm σ r) = Wf N m r := by
  have h1 := pairV_perm (Vpot N m) σ r
  have h2 : ∑ i, K (aN N) m ‖L (uI i) (perm σ r)‖ = ∑ i, K (aN N) m ‖L (uI i) r‖ := by
    simp only [norm_L_uI hN, pos_perm]
    exact Equiv.sum_comp σ (fun i => K (aN N) m (‖r.pos i‖ / Real.sqrt (aN N)))
  simp only [Wf]; rw [h1, h2]

/-- the symmetrised bump around `r₀` -/
noncomputable def bump (r0 : CMs N) (δ : ℝ) (r : CMs N) : ℝ :=
  ∑ σ : Equiv.Perm (Fin N), max 0 (δ - ‖perm σ r - r0‖)

lemma bump_perm (r0 : CMs N) (δ : ℝ) (τ : Equiv.Perm (Fin N)) (r : CMs N) :
    bump r0 δ (perm τ r) = bump r0 δ r := by
  unfold bump; simp_rw [perm_perm]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => rfl)

lemma bump_nonneg (r0 : CMs N) (δ : ℝ) (r : CMs N) : 0 ≤ bump r0 δ r :=
  Finset.sum_nonneg (fun σ _ => le_max_left _ _)

lemma bump_Bump (r0 : CMs N) (δ : ℝ) (hδ : 0 < δ) :
    Bump (bump r0 δ) (Fintype.card (Equiv.Perm (Fin N)) * δ) (‖r0‖ + δ)
      (Fintype.card (Equiv.Perm (Fin N))) where
  cont := continuous_finsetSum _ (fun σ _ => continuous_const.max (continuous_const.sub
    (((continuous_perm σ).sub continuous_const).norm)))
  bd r := by
    rw [abs_of_nonneg (bump_nonneg r0 δ r)]
    unfold bump
    calc ∑ σ : Equiv.Perm (Fin N), max 0 (δ - ‖perm σ r - r0‖) ≤ ∑ σ : Equiv.Perm (Fin N), δ :=
          Finset.sum_le_sum (fun σ _ => max_le hδ.le (by linarith [norm_nonneg (perm σ r - r0)]))
      _ = _ := by simp
  supp r hr := by
    unfold bump
    refine Finset.sum_eq_zero (fun σ _ => max_eq_left ?_)
    have := norm_sub_norm_le (perm σ r) r0
    rw [norm_perm] at this; linarith
  lip r r' := by
    unfold bump
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin N), |max 0 (δ - ‖perm σ r - r0‖) - max 0 (δ - ‖perm σ r' - r0‖)|
        ≤ ∑ σ : Equiv.Perm (Fin N), ‖r - r'‖ := by
          refine Finset.sum_le_sum (fun σ _ => ?_)
          rw [max_comm 0, max_comm 0]
          refine (abs_max_sub_max_le_abs _ _ _).trans ?_
          rw [show δ - ‖perm σ r - r0‖ - (δ - ‖perm σ r' - r0‖) = ‖perm σ r' - r0‖ - ‖perm σ r - r0‖ by ring]
          refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
          rw [show perm σ r' - r0 - (perm σ r - r0) = perm σ (r' - r) by rw [perm_sub]; abel,
            norm_perm, norm_sub_rev]
      _ = _ := by simp

/-- **The cross term is negative**: if `W < 0` on the ball `B(r₀, δ)` then `∫ W Ψ χ < 0`. -/
theorem cross_neg (hN : 2 ≤ N) (m : ℝ) (r0 : CMs N) (δ : ℝ) (hδ : 0 < δ)
    (hW : ∀ r, ‖r - r0‖ < δ → Wf N m r < 0) :
    ∫ r, Wf N m r * (Ψ r * bump r0 δ r) < 0 := by
  have hB := bump_Bump r0 δ hδ
  set f := fun r : CMs N => -(Wf N m r * (Ψ r * bump r0 δ r))
  have fc : Continuous f := ((continuous_Wf hN m).mul (continuous_Ψ.mul hB.cont)).neg
  have fcs : HasCompactSupport f := (hB.hcs.mul_left.mul_left).neg
  have fnn : 0 ≤ f := by
    intro r; simp only [f, Pi.zero_apply]
    have : Wf N m r * bump r0 δ r ≤ 0 := by
      unfold bump; rw [Finset.mul_sum]
      refine Finset.sum_nonpos (fun σ _ => ?_)
      by_cases h : δ - ‖perm σ r - r0‖ ≤ 0
      · rw [max_eq_left h, mul_zero]
      · have h' : ‖perm σ r - r0‖ < δ := by linarith
        have := hW _ h'
        rw [Wf_perm hN] at this
        exact mul_nonpos_of_nonpos_of_nonneg this.le (le_max_left _ _)
    have := Ψ_pos r
    nlinarith
  have fx : f r0 ≠ 0 := by
    simp only [f]
    have h1 : Wf N m r0 < 0 := hW r0 (by simpa using hδ)
    have h2 : δ ≤ bump r0 δ r0 := by
      unfold bump
      have := Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin N) => max 0 (δ - ‖perm σ r0 - r0‖))
        (fun σ _ => le_max_left _ _) (Finset.mem_univ 1)
      have e : perm 1 r0 = r0 := by apply ext'; intro i; simp
      simp only [e, sub_self, norm_zero, sub_zero] at this
      exact (le_max_right _ _).trans this
    have := Ψ_pos r0
    have : 0 < Ψ r0 * bump r0 δ r0 := mul_pos this (by linarith)
    have : Wf N m r0 * (Ψ r0 * bump r0 δ r0) < 0 := mul_neg_of_neg_of_pos h1 this
    linarith
  have := fc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume) fcs fnn fx
  simp only [f] at this
  rw [integral_neg] at this; linarith
end CMs

namespace CMs
variable {N : ℕ}

lemma aN_cast (n : ℕ) : aN (n + 3) = ((n : ℝ) + 2) / (n + 3) := by unfold aN; push_cast; ring

lemma Wf_rconf (n : ℕ) (m t : ℝ) :
    Wf (n + 3) m (mk (rconf n t) (rconf_sum n t)) = Wfun n m (rconf n t) := by
  have hN : 2 ≤ n + 3 := by omega
  unfold Wf Wfun pairV Vpot
  simp only [norm_L_uI hN, pos_mk, aN_cast]
  have e : ((n + 3 : ℕ) : ℝ) - 1 = (n : ℝ) + 2 := by push_cast; ring
  rw [e, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1; apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _
  split_ifs <;> ring

lemma Bump.B_int {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) (hN : 2 ≤ N) (m : ℝ) (i : Fin N) :
    IntegrableOn (fun s => s ^ (-(3 / 2 : ℝ)) * ((∫ r : CMs N, Ψ r * χ r) -
      Real.exp (-s * m ^ 2) * PbN i s χ Ψ)) (Ioi 0) := by
  have : IntegrableOn (fun s => ∫ r : CMs N, Kint (aN N) m ‖L (uI i) r‖ s * (Ψ r * χ r)) (Ioi 0) :=
    (h.intJχ hN m i).integral_prod_left
  exact IntegrableOn.congr_fun this (fun s hs => (h.B_eq hN m i s hs).symm) measurableSet_Ioi

/-- the perturbed state has finite kinetic form -/
lemma Bump.kin_int {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) (hN : 2 ≤ N) (m t : ℝ) (i : Fin N) :
    IntegrableOn (fun s => s ^ (-(3 / 2 : ℝ)) * ((∫ r : CMs N, (Ψ r + t * χ r) ^ 2) -
      Real.exp (-s * m ^ 2) * PbN i s (fun r => Ψ r + t * χ r) (fun r => Ψ r + t * χ r))) (Ioi 0) := by
  have hΨχ : Integrable (fun r : CMs N => Ψ r * χ r) := h.int_mul continuous_Ψ
  have hsq : ∫ r : CMs N, (Ψ r + t * χ r) ^ 2 = (∫ r : CMs N, Ψ r ^ 2) + 2 * t * (∫ r, Ψ r * χ r) +
      t ^ 2 * ∫ r, χ r ^ 2 := by
    have e : ∀ r : CMs N, (Ψ r + t * χ r) ^ 2 = Ψ r ^ 2 + 2 * t * (Ψ r * χ r) + t ^ 2 * χ r ^ 2 := by
      intro r; ring
    simp_rw [e]
    have i1 : Integrable (fun r : CMs N => Ψ r ^ 2 + 2 * t * (Ψ r * χ r)) := int_Ψsq.add (hΨχ.const_mul _)
    rw [integral_add i1 (h.int_sq.const_mul _), integral_add int_Ψsq (hΨχ.const_mul _),
      integral_const_mul, integral_const_mul]
  have hsum := ((A_int hN m i).add ((h.B_int hN m i).const_mul (2 * t))).add ((h.C_int hN m i).const_mul (t ^ 2))
  refine IntegrableOn.congr_fun hsum (fun s hs => ?_) measurableSet_Ioi
  have hs0 : (0:ℝ) < s := hs
  have h11 := intP hN i s hs0
  have h12 := intPgen i s hs0 continuous_Ψ h.cont int_Ψ C h.bd
  have h21 := intPgen i s hs0 h.cont continuous_Ψ h.int 1 Ψ_abs_le
  have h22 := intPgen i s hs0 h.cont h.cont h.int C h.bd
  simp only [Pi.add_apply]
  rw [hsq, PbN_expand i s t Ψ χ h11 h12 h21 h22, PbN_symm i s Ψ χ h12 h21]
  ring

lemma Bump.pairV_int {χ : CMs N → ℝ} {C R Lc : ℝ} (h : Bump χ C R Lc) (hN : 2 ≤ N) (m t : ℝ) :
    Integrable (fun r : CMs N => pairV (Vpot N m) r * (Ψ r + t * χ r) ^ 2) := by
  have hPc := continuous_pairV (N := N) (continuous_Vpot hN m)
  have i1 := int_pairV_Ψsq (N := N) hN m
  have i2 : Integrable (fun r : CMs N => pairV (Vpot N m) r * (Ψ r * χ r)) := by
    have := h.int_mul (hPc.mul continuous_Ψ)
    refine this.congr (Filter.Eventually.of_forall fun r => ?_); simp only [Pi.mul_apply]; ring
  have i3 : Integrable (fun r : CMs N => pairV (Vpot N m) r * χ r ^ 2) := by
    have := h.int_mul (hPc.mul h.cont)
    refine this.congr (Filter.Eventually.of_forall fun r => ?_); simp only [Pi.mul_apply]; ring
  refine ((i1.add (i2.const_mul (2 * t))).add (i3.const_mul (t ^ 2))).congr
    (Filter.Eventually.of_forall fun r => ?_)
  simp only [Pi.add_apply]; ring

/-- **The N-body state.** For every `N = n + 3 ≥ 3` and `m`, there is a continuous, bosonic
(permutation-invariant), nonzero state with finite kinetic and potential forms whose energy
`⟨ψ, Hψ⟩` is negative, for the potential `Vpot`. -/
theorem nbody_state (n : ℕ) (m : ℝ) :
    ∃ ψ : CMs (n + 3) → ℝ, Continuous ψ ∧ (∀ σ r, ψ (perm σ r) = ψ r) ∧
      Integrable (fun r => ψ r ^ 2) ∧ 0 < ∫ r, ψ r ^ 2 ∧
      (∀ i, IntegrableOn (fun s => s ^ (-(3 / 2 : ℝ)) * ((∫ r, ψ r ^ 2) -
        Real.exp (-s * m ^ 2) * PbN i s ψ ψ)) (Ioi 0)) ∧
      Integrable (fun r => pairV (Vpot (n + 3) m) r * ψ r ^ 2) ∧
      QN m (Vpot (n + 3) m) ψ < 0 := by
  have hN : 2 ≤ n + 3 := by omega
  set r0 : CMs (n + 3) := mk (rconf n 1) (rconf_sum n 1)
  have hW0 : Wf (n + 3) m r0 < 0 := by rw [Wf_rconf]; exact W_rconf_neg n m 1 one_pos
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ r, ‖r - r0‖ < δ → Wf (n + 3) m r < 0 := by
    have := (continuous_Wf hN m).continuousAt (x := r0) |>.eventually (gt_mem_nhds hW0)
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨ε, hε, fun r hr => hεb (by rwa [dist_eq_norm])⟩
  set χ := bump r0 δ
  have hB := bump_Bump r0 δ hδ
  set X := ∫ r, Wf (n + 3) m r * (Ψ r * χ r)
  have hX : X < 0 := cross_neg hN m r0 δ hδ hball
  set Y := QN m (Vpot (n + 3) m) χ
  set t := -X / (|Y| + 1)
  have hY1 : 0 < |Y| + 1 := by positivity
  have ht : 0 < t := div_pos (by linarith) hY1
  have htY : t * |Y| < -X := by
    simp only [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ hY1]; nlinarith [abs_nonneg Y]
  refine ⟨fun r => Ψ r + t * χ r, continuous_Ψ.add (continuous_const.mul hB.cont), ?_, ?_, ?_,
    fun i => hB.kin_int hN m t i, hB.pairV_int hN m t, ?_⟩
  · intro σ r; simp only [χ, Ψ_perm, bump_perm]
  · have hΨχ : Integrable (fun r : CMs (n + 3) => Ψ r * χ r) := hB.int_mul continuous_Ψ
    refine ((int_Ψsq.add (hΨχ.const_mul (2 * t))).add (hB.int_sq.const_mul (t ^ 2))).congr
      (Filter.Eventually.of_forall fun r => ?_)
    simp only [Pi.add_apply]; ring
  · have hint : Integrable (fun r : CMs (n + 3) => (Ψ r + t * χ r) ^ 2) := by
      have hΨχ : Integrable (fun r : CMs (n + 3) => Ψ r * χ r) := hB.int_mul continuous_Ψ
      refine ((int_Ψsq.add (hΨχ.const_mul (2 * t))).add (hB.int_sq.const_mul (t ^ 2))).congr
        (Filter.Eventually.of_forall fun r => ?_)
      simp only [Pi.add_apply]; ring
    have hpos : ∀ r : CMs (n + 3), 0 < (Ψ r + t * χ r) ^ 2 := by
      intro r; have := Ψ_pos r; have := bump_nonneg r0 δ r; positivity
    rw [integral_pos_iff_support_of_nonneg (fun r => (hpos r).le) hint]
    have : Function.support (fun r : CMs (n + 3) => (Ψ r + t * χ r) ^ 2) = univ := by
      ext r; simp only [Function.mem_support, mem_univ, iff_true]; exact (hpos r).ne'
    rw [this]; exact isOpen_univ.measure_pos volume univ_nonempty
  · rw [hB.QN_expand hN m t]
    have : t ^ 2 * Y ≤ t * (t * |Y|) := by
      have := le_abs_self Y; nlinarith [sq_nonneg t]
    nlinarith
end CMs

/-! ### The one-body (reduced) problem over the full form class -/

lemma kern_int' (A s : ℝ) (hA : 0 < A) (hs : 0 < s) : Integrable (kern A s) := by
  have := (gauss_int (V := E3) (c := 1 / (4 * s * A)) (by positivity)).const_mul ((4 * π * s * A) ^ (-(3 / 2 : ℝ)))
  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [kern]; congr 2; ring

/-- the comparison Gaussian `G(r) = e^{-|r|²/4}` -/
noncomputable def G4 (x : E3) : ℝ := Real.exp (-‖x‖ ^ 2 / 4)

/-- heat flow of `G` under `e^{-s A P²}` -/
lemma heat_gauss_gen (A β s : ℝ) (hA : 0 < A) (hβ : 0 < β) (hs : 0 < s) (x : E3) :
    ∫ y : E3, kern A s (x - y) * Real.exp (-β * ‖y‖ ^ 2) =
      Real.exp (-β * ‖x‖ ^ 2) * ((1 + 4 * s * A * β) ^ (-(3 / 2 : ℝ)) *
        Real.exp (‖x‖ ^ 2 * (4 * s * A * β ^ 2 / (1 + 4 * s * A * β)))) := by
  set b : ℝ := 1 / (4 * s * A) + β with hb
  have hb0 : 0 < b := by positivity
  have key : ∀ y : E3, kern A s (x - y) * Real.exp (-β * ‖y‖ ^ 2) =
      (4 * π * s * A) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * s * A)) *
        Real.exp (-b * ‖y‖ ^ 2 + inner ℝ ((1 / (2 * s * A)) • x) y) := by
    intro y
    unfold kern
    have hn : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
    rw [hn, mul_assoc, ← Real.exp_add]
    conv_rhs => rw [mul_assoc, ← Real.exp_add]
    rw [inner_smul_left]
    congr 2
    simp only [hb, conj_trivial]
    field_simp; ring
  simp_rw [key]
  rw [integral_const_mul, gauss_shift b hb0]
  have hns : ‖(1 / (2 * s * A)) • x‖ ^ 2 = (1 / (2 * s * A)) ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hns]
  have h1 : 0 < 1 + 4 * s * A * β := by positivity
  have c1 : (4 * π * s * A) ^ (-(3 / 2 : ℝ)) * (π / b) ^ (3 / 2 : ℝ) = (1 + 4 * s * A * β) ^ (-(3 / 2 : ℝ)) := by
    have : π / b = (4 * π * s * A) / (1 + 4 * s * A * β) := by
      rw [hb]; field_simp
    rw [this, Real.div_rpow (by positivity) h1.le, Real.rpow_neg (by positivity), Real.rpow_neg h1.le]
    have : (0:ℝ) < (4 * π * s * A) ^ (3 / 2 : ℝ) := by positivity
    field_simp
  have c2 : -‖x‖ ^ 2 / (4 * s * A) + (1 / (2 * s * A)) ^ 2 * ‖x‖ ^ 2 / (4 * b) =
      -β * ‖x‖ ^ 2 + ‖x‖ ^ 2 * (4 * s * A * β ^ 2 / (1 + 4 * s * A * β)) := by
    rw [hb]; field_simp; ring
  calc (4 * π * s * A) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * s * A)) *
        ((π / b) ^ (3 / 2 : ℝ) * Real.exp ((1 / (2 * s * A)) ^ 2 * ‖x‖ ^ 2 / (4 * b)))
      = ((4 * π * s * A) ^ (-(3 / 2 : ℝ)) * (π / b) ^ (3 / 2 : ℝ)) *
        Real.exp (-‖x‖ ^ 2 / (4 * s * A) + (1 / (2 * s * A)) ^ 2 * ‖x‖ ^ 2 / (4 * b)) := by
          rw [Real.exp_add]; ring
    _ = _ := by rw [c1, c2, Real.exp_add]; ring

/-- with `A = 2a`, `β = 1/4`: `e^{-sm²}(e^{-2saP²}G)/G = h(|x|/√2)` -/
lemma heat_G4 (a m s : ℝ) (ha : 0 < a) (hs : 0 < s) (x : E3) :
    ∫ y : E3, kern (2 * a) s (x - y) * G4 y =
      G4 x * (Real.exp (s * m ^ 2) * hfun a m (‖x‖ / Real.sqrt 2) s) := by
  have h := heat_gauss_gen (2 * a) (1 / 4) s (by positivity) (by norm_num) hs x
  have e1 : ∀ y : E3, G4 y = Real.exp (-(1 / 4) * ‖y‖ ^ 2) := fun y => by unfold G4; ring_nf
  simp_rw [e1]; rw [h, hfun_eq' a m s _ ha hs]
  rw [← mul_assoc (Real.exp (s * m ^ 2)), ← Real.exp_add]
  have e2 : s * m ^ 2 + -s * m ^ 2 = 0 := by ring
  have e3 : (‖x‖ / Real.sqrt 2) ^ 2 = ‖x‖ ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have e4 : 1 + 4 * s * (2 * a) * (1 / 4) = 1 + 2 * s * a := by ring
  have e5 : ‖x‖ ^ 2 * (4 * s * (2 * a) * (1 / 4) ^ 2 / (1 + 4 * s * (2 * a) * (1 / 4))) =
      ‖x‖ ^ 2 / 2 * (s * a / (1 + 2 * s * a)) := by rw [e4]; field_simp; ring
  rw [e2, Real.exp_zero, one_mul, e3, e5, e4]

lemma Kint_le_zero_arg (a m y s : ℝ) (ha : 0 < a) (hs : 0 < s) : Kint a m y s ≤ Kint a m 0 s := by
  unfold Kint
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hs _).le
  have : hfun a m 0 s ≤ hfun a m y s := by
    unfold hfun; apply Real.exp_le_exp.mpr
    have : 0 ≤ y ^ 2 * (s * a / (1 + 2 * s * a)) := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]; linarith
  linarith

lemma Kint_zero_nonneg (a m s : ℝ) (ha : 0 < a) (hs : 0 < s) : 0 ≤ Kint a m 0 s := by
  unfold Kint
  apply mul_nonneg _ (Real.rpow_pos_of_pos hs _).le
  have : hfun a m 0 s ≤ 1 := by
    unfold hfun; rw [Real.exp_le_one_iff]
    have : 0 ≤ Real.log (1 + 2 * s * a) := Real.log_nonneg (by nlinarith [mul_pos hs ha])
    nlinarith [sq_nonneg m, mul_nonneg hs.le (sq_nonneg m)]
  linarith

lemma measurable_Pform_integrand (A s : ℝ) {φ : E3 → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : E3 × E3 => kern A s (p.1 - p.2) * (φ p.1 * φ p.2)) :=
  ((kern_cont A s).measurable.comp (measurable_fst.sub measurable_snd)).mul
    ((hφ.comp measurable_fst).mul (hφ.comp measurable_snd))

set_option maxHeartbeats 1000000 in
/-- **One-body lower bound over the full form class**: for every measurable `φ` with
`∫ φ² < ∞`, finite kinetic form and `∫ |K(|r|/√2)| φ² < ∞`,
`⟨φ, √(2a P² + m²) φ⟩ ≥ ∫ K(|r|/√2) φ²`. -/
theorem kinetic_ge_K_full (a m : ℝ) (ha : 0 < a) (φ : E3 → ℝ) (hφ : Measurable φ)
    (h2 : Integrable (fun x => φ x ^ 2))
    (hT : IntegrableOn (fun s => s ^ (-(3 / 2 : ℝ)) *
      ((∫ x, φ x ^ 2) - Real.exp (-s * m ^ 2) * Pform (2 * a) s φ)) (Ioi 0))
    (hK : Integrable (fun x => K a m (‖x‖ / Real.sqrt 2) * φ x ^ 2)) :
    ∫ x, K a m (‖x‖ / Real.sqrt 2) * φ x ^ 2 ≤ Tform (2 * a) m φ := by
  have gpos : ∀ x, 0 < G4 x := fun x => Real.exp_pos _
  set κ : ℝ → E3 → ℝ := fun s x => Kint a m (‖x‖ / Real.sqrt 2) s
  set c0 := ∫ s in Ioi 0, Kint a m 0 s
  have hmeasκ : Measurable (fun p : ℝ × E3 => κ p.1 p.2 * φ p.2 ^ 2) :=
    ((measurable_Kint a m).comp (((continuous_norm.div_const _).measurable.comp measurable_snd).prodMk
      measurable_fst)).mul ((hφ.comp measurable_snd).pow_const 2)
  -- (J): Fubini integrability
  have hJ : Integrable (fun p : ℝ × E3 => κ p.1 p.2 * φ p.2 ^ 2) ((volume.restrict (Ioi 0)).prod volume) := by
    rw [integrable_prod_iff' hmeasκ.aestronglyMeasurable]
    constructor
    · exact Filter.Eventually.of_forall fun x =>
        (Kint_integrable a m (‖x‖ / Real.sqrt 2) ha).mul_const (φ x ^ 2)
    · have hdom : Integrable (fun x : E3 => (2 * c0) * φ x ^ 2 + (2 * Real.sqrt π) * |K a m (‖x‖ / Real.sqrt 2) * φ x ^ 2|) :=
        (h2.const_mul _).add (hK.abs.const_mul _)
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact (hmeasκ.norm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi 0))).aestronglyMeasurable
      · have hint := Kint_integrable a m (‖x‖ / Real.sqrt 2) ha
        have hint0 := Kint_integrable a m 0 ha
        have hpt : ∀ s ∈ Ioi (0:ℝ), ‖κ s x * φ x ^ 2‖ ≤ (2 * Kint a m 0 s - κ s x) * φ x ^ 2 := by
          intro s hs
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (φ x))]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have h1 := Kint_le_zero_arg a m (‖x‖ / Real.sqrt 2) s ha hs
          have h0 := Kint_zero_nonneg a m s ha hs
          rw [abs_le]; constructor <;> simp only [κ] <;> linarith
        have hi1 : Integrable (fun s => ‖κ s x * φ x ^ 2‖) (volume.restrict (Ioi 0)) :=
          ((hint.mul_const _)).norm
        have hi2 : IntegrableOn (fun s => (2 * Kint a m 0 s - κ s x) * φ x ^ 2) (Ioi 0) :=
          ((hint0.const_mul 2).sub hint).mul_const _
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun s => norm_nonneg _)]
        refine (setIntegral_mono_on hi1 hi2 measurableSet_Ioi hpt).trans ?_
        have e : ∫ s in Ioi 0, (2 * Kint a m 0 s - κ s x) * φ x ^ 2 =
            (2 * c0 - 2 * Real.sqrt π * K a m (‖x‖ / Real.sqrt 2)) * φ x ^ 2 := by
          rw [integral_mul_const, integral_sub (hint0.const_mul 2) hint, integral_const_mul]
          unfold K; simp only [κ, c0]; field_simp
        rw [e]
        · have : -(K a m (‖x‖ / Real.sqrt 2) * φ x ^ 2) ≤ |K a m (‖x‖ / Real.sqrt 2) * φ x ^ 2| := neg_le_abs _
          nlinarith [Real.sqrt_nonneg π]
  -- for a.e. s, `φ² ρ_s` is integrable
  have hae : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), Integrable (fun x => κ s x * φ x ^ 2) := hJ.prod_right_ae
  have hpos_ae : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), 0 < s := ae_restrict_mem measurableSet_Ioi
  -- step 2 for a.e. s
  have step2 : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), ∫ x, κ s x * φ x ^ 2 ≤
      s ^ (-(3 / 2 : ℝ)) * ((∫ x, φ x ^ 2) - Real.exp (-s * m ^ 2) * Pform (2 * a) s φ) := by
    filter_upwards [hae, hpos_ae] with s hsi hs
    set ρ : E3 → ℝ := fun x => Real.exp (s * m ^ 2) * hfun a m (‖x‖ / Real.sqrt 2) s
    have hsp : 0 < s ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hs _
    have eκ : ∀ x, κ s x * φ x ^ 2 = s ^ (-(3 / 2 : ℝ)) * (φ x ^ 2 - Real.exp (-s * m ^ 2) * (φ x ^ 2 * ρ x)) := by
      intro x; simp only [κ, ρ, Kint]
      have h2 : Real.exp (-s * m ^ 2) * Real.exp (s * m ^ 2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
      linear_combination (s ^ (-(3 / 2 : ℝ)) * φ x ^ 2 * hfun a m (‖x‖ / Real.sqrt 2) s) * h2
    have hρint : Integrable (fun x => φ x ^ 2 * ρ x) := by
      have h3 : Integrable (fun x => φ x ^ 2 - s ^ (3 / 2 : ℝ) * (κ s x * φ x ^ 2)) := h2.sub (hsi.const_mul _)
      have hc : Real.exp (s * m ^ 2) * (s ^ (3 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ))) = Real.exp (s * m ^ 2) := by
        rw [← Real.rpow_add hs]; norm_num
      refine (h3.const_mul (Real.exp (s * m ^ 2))).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only; rw [eκ x]
      have h1 : s ^ (3 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) = 1 := by rw [← Real.rpow_add hs]; norm_num
      have h2 : Real.exp (s * m ^ 2) * Real.exp (-s * m ^ 2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
      linear_combination (-(Real.exp (s * m ^ 2)) * (φ x ^ 2 - Real.exp (-s * m ^ 2) * (φ x ^ 2 * ρ x))) * h1
        + (φ x ^ 2 * ρ x) * h2
    -- hR at s
    have hR : Integrable (fun p : E3 × E3 => kern (2 * a) s (p.1 - p.2) * (φ p.1 ^ 2 * G4 p.2 / G4 p.1))
        (volume.prod volume) := by
      have hm : Measurable (fun p : E3 × E3 => kern (2 * a) s (p.1 - p.2) * (φ p.1 ^ 2 * G4 p.2 / G4 p.1)) := by
        unfold G4
        exact ((kern_cont (2 * a) s).measurable.comp (measurable_fst.sub measurable_snd)).mul
          ((((hφ.comp measurable_fst).pow_const 2).mul (by fun_prop)).div (by fun_prop))
      rw [integrable_prod_iff hm.aestronglyMeasurable]
      constructor
      · refine Filter.Eventually.of_forall fun x => ?_
        have hk : Integrable (fun y : E3 => kern (2 * a) s (x - y)) := by
          have := (kern_int' (2 * a) s (by positivity) hs).comp_sub_left x
          exact this
        refine (hk.mul_const (φ x ^ 2 / G4 x)).mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => ?_)
        have hk0 := kern_nonneg (2 * a) s (x - y) (by positivity) hs
        have hG : G4 y ≤ 1 := by unfold G4; rw [Real.exp_le_one_iff]; have := sq_nonneg ‖y‖; linarith
        simp only
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk0 (div_nonneg (mul_nonneg (sq_nonneg _)
          (gpos y).le) (gpos x).le))]
        have : φ x ^ 2 * G4 y / G4 x ≤ φ x ^ 2 / G4 x :=
          div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hG) (gpos x).le
        calc kern (2 * a) s (x - y) * (φ x ^ 2 * G4 y / G4 x) ≤ kern (2 * a) s (x - y) * (φ x ^ 2 / G4 x) :=
              mul_le_mul_of_nonneg_left this hk0
          _ = _ := by ring
      · refine hρint.congr (Filter.Eventually.of_forall fun x => ?_)
        simp only
        have : ∀ y, ‖kern (2 * a) s (x - y) * (φ x ^ 2 * G4 y / G4 x)‖ =
            (φ x ^ 2 / G4 x) * (kern (2 * a) s (x - y) * G4 y) := by
          intro y
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kern_nonneg (2 * a) s (x - y) (by positivity) hs)
            (div_nonneg (mul_nonneg (sq_nonneg _) (gpos y).le) (gpos x).le))]; ring
        simp_rw [this]; rw [integral_const_mul, heat_G4 a m s ha hs x]
        simp only [ρ]; have hg := (gpos x).ne'; field_simp
    have step1 : ∫ p : E3 × E3, kern (2 * a) s (p.1 - p.2) * (φ p.1 ^ 2 * G4 p.2 / G4 p.1)
        ∂(volume.prod volume) = ∫ x, φ x ^ 2 * ρ x := by
      rw [integral_prod _ hR]
      congr 1; funext x
      have : ∀ y, kern (2 * a) s (x - y) * (φ x ^ 2 * G4 y / G4 x) =
          (φ x ^ 2 / G4 x) * (kern (2 * a) s (x - y) * G4 y) := by intro y; ring
      simp_rw [this]; rw [integral_const_mul, heat_G4 a m s ha hs x]
      simp only [ρ]; have hg := (gpos x).ne'; field_simp
    have am := kernel_amgm (kern (2 * a) s) (fun z => kern_nonneg (2 * a) s z (by positivity) hs)
      (kern_neg (2 * a) s) G4 φ gpos (measurable_Pform_integrand (2 * a) s hφ).aestronglyMeasurable hR
    rw [step1] at am
    simp_rw [eκ]
    rw [integral_const_mul, integral_sub h2 (hρint.const_mul _), integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hsp.le
    have := mul_le_mul_of_nonneg_left am (Real.exp_pos (-s * m ^ 2)).le
    unfold Pform; linarith
  -- step 3
  have hL : Integrable (fun s => ∫ x, κ s x * φ x ^ 2) (volume.restrict (Ioi 0)) := hJ.integral_prod_left
  have step3 := integral_mono_ae hL hT step2
  have fub : ∫ s in Ioi 0, ∫ x, κ s x * φ x ^ 2 = ∫ x, ∫ s in Ioi 0, κ s x * φ x ^ 2 :=
    integral_integral_swap hJ
  rw [fub] at step3
  have : ∀ x, ∫ s in Ioi 0, κ s x * φ x ^ 2 = (2 * Real.sqrt π) * (K a m (‖x‖ / Real.sqrt 2) * φ x ^ 2) := by
    intro x; rw [integral_mul_const]; unfold K; simp only [κ]; field_simp
  simp_rw [this] at step3
  rw [integral_const_mul] at step3
  unfold Tform
  have hp : 0 < 2 * Real.sqrt π := by positivity
  rw [← mul_le_mul_iff_of_pos_left hp, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  exact step3

lemma Kint_anti (a m y y' s : ℝ) (ha : 0 < a) (hs : 0 < s) (h : y ^ 2 ≤ y' ^ 2) :
    Kint a m y' s ≤ Kint a m y s := by
  unfold Kint
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hs _).le
  have : hfun a m y s ≤ hfun a m y' s := by
    unfold hfun; apply Real.exp_le_exp.mpr
    have : 0 ≤ s * a / (1 + 2 * s * a) := by positivity
    nlinarith
  linarith

lemma K_anti (a m y y' : ℝ) (ha : 0 < a) (h : y ^ 2 ≤ y' ^ 2) : K a m y' ≤ K a m y := by
  unfold K
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact setIntegral_mono_on (Kint_integrable a m y' ha) (Kint_integrable a m y ha) measurableSet_Ioi
    (fun s hs => Kint_anti a m y y' s ha hs h)

namespace CMs

lemma Vpot_mono (N : ℕ) (hN : 2 ≤ N) (m : ℝ) : MonotoneOn (Vpot N m) (Ici 0) := by
  intro t ht t' ht' htt
  have ht0 : (0:ℝ) ≤ t := ht
  unfold Vpot
  have hc : 0 < 2 / ((N : ℝ) - 1) := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    apply div_pos <;> linarith
  have : K (aN N) m (t' / Real.sqrt 2) ≤ K (aN N) m (t / Real.sqrt 2) := by
    apply K_anti _ m _ _ (aN_pos hN)
    have : t / Real.sqrt 2 ≤ t' / Real.sqrt 2 := div_le_div_of_nonneg_right htt (Real.sqrt_nonneg _)
    have h0 : 0 ≤ t / Real.sqrt 2 := div_nonneg ht0 (Real.sqrt_nonneg _)
    exact pow_le_pow_left₀ h0 this 2
  nlinarith

end CMs

open CMs in
/-- the reduced one-body form `⟨φ, 𝓗 φ⟩`, `𝓗 = N √(λ p² + m²) + γ V(r)`, `λ = 2(N-1)/N`,
`γ = N(N-1)/2` (Hall–Lucha eq. (2.5) reduced to the relative coordinate) -/
noncomputable def Q1 (N : ℕ) (m : ℝ) (V : ℝ → ℝ) (φ : E3 → ℝ) : ℝ :=
  N * Tform (2 * aN N) m φ + ((N : ℝ) * (N - 1) / 2) * ∫ x, V ‖x‖ * φ x ^ 2

open CMs in
/-- **`E_c^L ≥ 0`**: the reduced form is nonnegative on the full form class. -/
theorem Q1_nonneg (N : ℕ) (hN : 2 ≤ N) (m : ℝ) (φ : E3 → ℝ) (hφ : Measurable φ)
    (h2 : Integrable (fun x => φ x ^ 2))
    (hT : IntegrableOn (fun s => s ^ (-(3 / 2 : ℝ)) *
      ((∫ x, φ x ^ 2) - Real.exp (-s * m ^ 2) * Pform (2 * aN N) s φ)) (Ioi 0))
    (hV : Integrable (fun x : E3 => Vpot N m ‖x‖ * φ x ^ 2)) :
    0 ≤ Q1 N m (Vpot N m) φ := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have e : ∀ x : E3, K (aN N) m (‖x‖ / Real.sqrt 2) * φ x ^ 2 =
      -(((N : ℝ) - 1) / 2) * (Vpot N m ‖x‖ * φ x ^ 2) := by
    intro x; unfold Vpot; field_simp
  have hK : Integrable (fun x : E3 => K (aN N) m (‖x‖ / Real.sqrt 2) * φ x ^ 2) := by
    simp_rw [e]; exact hV.const_mul _
  have key := kinetic_ge_K_full (aN N) m (aN_pos hN) φ hφ h2 hT hK
  have e2 : ((N : ℝ) * (N - 1) / 2) * ∫ x, Vpot N m ‖x‖ * φ x ^ 2 =
      -(N : ℝ) * ∫ x, K (aN N) m (‖x‖ / Real.sqrt 2) * φ x ^ 2 := by
    simp_rw [e]; rw [integral_const_mul]; field_simp
  unfold Q1; rw [e2]
  have : (0:ℝ) ≤ N := by positivity
  nlinarith

open CMs in
/-- **Main theorem (Part B).** For every `N = n + 3 ≥ 3` and every `m`, there is a continuous
potential `V`, nondecreasing on `[0, ∞)`, such that
* some bosonic N-body state `ψ` (continuous, permutation-invariant, `∫ψ² > 0`, finite kinetic
  and potential forms) has `⟨ψ, H ψ⟩ < 0`, so `E < 0`; and
* every one-body state `φ` with `∫φ² < ∞`, finite kinetic form and `∫ |V| φ² < ∞` has
  `⟨φ, 𝓗 φ⟩ ≥ 0`, so `E_c^L ≥ 0`.
Hence the Hall–Lucha lower bound `E ≥ E_c^L` fails. -/
theorem hall_lucha_energy_bound_fails (n : ℕ) (m : ℝ) :
    ∃ V : ℝ → ℝ, Continuous V ∧ MonotoneOn V (Ici 0) ∧
      (∃ ψ : CMs (n + 3) → ℝ, Continuous ψ ∧ (∀ σ r, ψ (perm σ r) = ψ r) ∧
        Integrable (fun r => ψ r ^ 2) ∧ 0 < ∫ r, ψ r ^ 2 ∧
        (∀ i, IntegrableOn (fun s => s ^ (-(3 / 2 : ℝ)) * ((∫ r, ψ r ^ 2) -
          Real.exp (-s * m ^ 2) * PbN i s ψ ψ)) (Ioi 0)) ∧
        Integrable (fun r => pairV V r * ψ r ^ 2) ∧ QN m V ψ < 0) ∧
      (∀ φ : E3 → ℝ, Measurable φ → Integrable (fun x => φ x ^ 2) →
        IntegrableOn (fun s => s ^ (-(3 / 2 : ℝ)) *
          ((∫ x, φ x ^ 2) - Real.exp (-s * m ^ 2) * Pform (2 * aN (n + 3)) s φ)) (Ioi 0) →
        Integrable (fun x : E3 => V ‖x‖ * φ x ^ 2) → 0 ≤ Q1 (n + 3) m V φ) := by
  have hN : 2 ≤ n + 3 := by omega
  exact ⟨Vpot (n + 3) m, continuous_Vpot hN m, Vpot_mono _ hN m, nbody_state n m,
    fun φ hφ h2 hT hV => Q1_nonneg _ hN m φ hφ h2 hT hV⟩
end HallLucha

#print axioms HallLucha.hall_lucha_energy_bound_fails
#print axioms HallLucha.CMs.nbody_state
#print axioms HallLucha.Q1_nonneg
#print axioms HallLucha.kinetic_ge_K_full
#print axioms HallLucha.CMs.QN_Ψ
#print axioms HallLucha.CMs.Bump.QN_expand
#print axioms HallLucha.CMs.cross_neg
#print axioms HallLucha.W_rconf_neg
#print axioms HallLucha.kinetic_ge_K
