import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology Set

namespace ViolationFraction

/-- Trap centre, as a function of `s = t/τ`: up from 0 to 2, then back to 1. -/
noncomputable def lam (s : ℝ) : ℝ := if s ≤ 1/5 then 10*s else 2 - (s - 1/5)*(5/4)
/-- Its slope. -/
noncomputable def slope (s : ℝ) : ℝ := if s ≤ 1/5 then 10 else -(5/4)

/-- Fraction of `[0,τ]` during which `σ(t) = (1/T) λ'(t) (λ(t) - x(t))` is negative,
for a protocol `L (t/τ)` with slope `D (t/τ) / τ`. -/
noncomputable def frac (T : ℝ) (L D : ℝ → ℝ) (τ : ℝ) (x : ℝ → ℝ) : ℝ :=
  (1/τ) * ∫ t in (0:ℝ)..τ, if (1/T) * (D (t/τ)/τ) * (L (t/τ) - x t) < 0 then (1:ℝ) else 0

/-- `x` solves `dx = -(x - L(t/τ)) dt + √(2T) dB` on `[0,τ]`, `x(0) = x0`. -/
def Solves (T : ℝ) (L : ℝ → ℝ) (τ : ℝ) (x0 : ℝ) (B x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 τ, x t = x0 - (∫ u in (0:ℝ)..t, (x u - L (u/τ))) + √(2*T) * B t

/-- The value of the fraction when the particle does not move. -/
noncomputable def frozen (L D : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, if D s * (L s - x) < 0 then (1:ℝ) else 0

lemma frac_rescale {T : ℝ} (hT : 0 < T) (L D x : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    frac T L D τ x = ∫ s in (0:ℝ)..1, if D s * (L s - x (τ*s)) < 0 then (1:ℝ) else 0 := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t => if (1/T) * (D (t/τ)/τ) * (L (t/τ) - x t) < 0 then (1:ℝ) else 0) hτ.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  rw [frac, one_div, ← h]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have e : τ * s / τ = s := by field_simp
  simp only [e]
  have : (1/T) * (D s/τ) * (L s - x (τ*s)) = (1/(T*τ)) * (D s * (L s - x (τ*s))) := by
    field_simp
  rw [this]
  have hp : 0 < 1/(T*τ) := by positivity
  simp only [mul_neg_iff, hp, hp.not_gt, true_and, false_and, or_false]

/-- Gronwall-free smallness: a solution stays near its start for small `τ`. -/
lemma near {T : ℝ} {L : ℝ → ℝ} (hL : ∀ s, |L s| ≤ 200 ∨ s ∉ Icc (0:ℝ) 1) (x0 : ℝ) {B : ℝ → ℝ}
    (hB : Continuous B) (hB0 : B 0 = 0) (x : ℝ → ℝ → ℝ) (hx : ∀ τ, Continuous (x τ))
    (hs : ∀ τ > 0, Solves T L τ x0 B (x τ)) {s : ℝ} (hs01 : s ∈ Icc (0:ℝ) 1) :
    Tendsto (fun τ => x τ (τ*s)) (𝓝[>] 0) (𝓝 x0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set c := √(2*T)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hBs : ∀ᶠ t in 𝓝 (0:ℝ), |B t| < ε/(4*(c+1)) := by
    have := (hB.tendsto 0).abs
    rw [hB0, abs_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hδB⟩ := Metric.eventually_nhds_iff.1 hBs
  have hK : 0 < |x0| + ε + 200 := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds hδ),
    nhdsWithin_le_nhds (gt_mem_nhds (show 0 < ε/(4*(|x0|+ε+200)) by positivity))] with τ hτ h1 h2
  have hτ : 0 < τ := hτ
  -- maximum of the displacement
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hτ.le)
    (((hx τ).sub continuous_const).abs.continuousOn : ContinuousOn (fun t => |x τ t - x0|) _)
  set M := |x τ m - x0| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  have key : ∀ t ∈ Icc 0 τ, |x τ t - x0| ≤ (M + |x0| + 200) * τ + ε/4 := by
    intro t ht
    have e := hs τ hτ t ht
    have i1 : |∫ u in (0:ℝ)..t, (x τ u - L (u/τ))| ≤ (M + |x0| + 200) * |t - 0| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [uIoc_of_le ht.1] at hu
      have hu' : u ∈ Icc 0 τ := ⟨hu.1.le, hu.2.trans ht.2⟩
      have a1 : |x τ u - x0| ≤ M := hmax hu'
      have a2 : |L (u/τ)| ≤ 200 := by
        rcases hL (u/τ) with h | h
        · exact h
        · exact absurd ⟨by have := hu'.1; positivity, (div_le_one hτ).2 hu'.2⟩ h
      rw [Real.norm_eq_abs]
      have := abs_le.1 a1; have := abs_le.1 a2
      have := neg_abs_le x0; have := le_abs_self x0
      rw [abs_le]; constructor <;> linarith
    have i2 : |c * B t| ≤ ε/4 := by
      have : |B t| < ε/(4*(c+1)) := hδB (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
      rw [abs_mul, abs_of_nonneg hc]
      calc c * |B t| ≤ (c+1) * (ε/(4*(c+1))) := by gcongr; linarith
        _ = ε/4 := by field_simp
    have i3 : (M + |x0| + 200) * |t - 0| ≤ (M + |x0| + 200) * τ := by
      rw [sub_zero, abs_of_nonneg ht.1]; gcongr; exact ht.2
    have : x τ t - x0 = -(∫ u in (0:ℝ)..t, (x τ u - L (u/τ))) + c * B t := by rw [e]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; linarith
  have h3 : τ * (|x0|+ε+200) < ε/4 := by
    rw [lt_div_iff₀ (by positivity)] at h2; linarith
  have hMb : M < ε := by
    have k := key m hm
    by_contra hcon
    push Not at hcon
    have hτ4 : τ < 1/4 := by
      by_contra h; push Not at h
      nlinarith [abs_nonneg x0]
    have : (M + |x0| + 200)*τ = (M-ε)*τ + τ*(|x0|+ε+200) := by ring
    rw [this] at k
    nlinarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hmax ⟨by have := hs01.1; positivity, by nlinarith [hs01.2]⟩) hMb

/-- For fast protocols the violation fraction tends to that of a particle at rest. -/
lemma frac_tendsto {T : ℝ} (hT : 0 < T) {L D : ℝ → ℝ}
    (hL : ∀ s, |L s| ≤ 200 ∨ s ∉ Icc (0:ℝ) 1) (hLm : Measurable L) (hDm : Measurable D)
    (hD : ∀ s, D s ≠ 0) (x0 : ℝ) (hne : ∀ᵐ s : ℝ, L s ≠ x0) {B : ℝ → ℝ}
    (hB : Continuous B) (hB0 : B 0 = 0) (x : ℝ → ℝ → ℝ) (hx : ∀ τ, Continuous (x τ))
    (hs : ∀ τ > 0, Solves T L τ x0 B (x τ)) :
    Tendsto (fun τ => frac T L D τ (x τ)) (𝓝[>] 0) (𝓝 (frozen L D x0)) := by
  have h : Tendsto (fun τ => ∫ s in (0:ℝ)..1, if D s * (L s - x τ (τ*s)) < 0 then (1:ℝ) else 0)
      (𝓝[>] 0) (𝓝 (frozen L D x0)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun τ => Measurable.aestronglyMeasurable ?_
      refine Measurable.ite (measurableSet_lt ?_ measurable_const) measurable_const measurable_const
      exact hDm.mul (hLm.sub ((hx τ).measurable.comp (measurable_const.mul measurable_id)))
    · refine Eventually.of_forall fun τ => Eventually.of_forall fun s _ => ?_
      split_ifs <;> simp
    · exact intervalIntegrable_const
    · filter_upwards [hne] with s hsn hs1
      rw [uIoc_of_le zero_le_one] at hs1
      have n := near hL x0 hB hB0 x hx hs (Ioc_subset_Icc_self hs1)
      have n2 : Tendsto (fun τ => D s * (L s - x τ (τ*s))) (𝓝[>] 0) (𝓝 (D s * (L s - x0))) :=
        (tendsto_const_nhds.sub n).const_mul _
      have h0 : D s * (L s - x0) ≠ 0 := mul_ne_zero (hD s) (sub_ne_zero.2 hsn)
      refine tendsto_const_nhds.congr' ?_
      rcases lt_or_gt_of_ne h0 with h | h
      · filter_upwards [n2.eventually (gt_mem_nhds h)] with τ hτ
        rw [ite_eq_left h, ite_eq_left hτ]
      · filter_upwards [n2.eventually (lt_mem_nhds h)] with τ hτ
        rw [ite_eq_right h.not_gt, ite_eq_right hτ.not_gt]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (frac_rescale hT L D (x τ) hτ).symm

/-! ### The particle at rest -/

lemma lam_measurable : Measurable lam := by
  unfold lam
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)
lemma slope_measurable : Measurable slope := by
  unfold slope
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const
lemma slope_ne (s : ℝ) : slope s ≠ 0 := by unfold slope; split_ifs <;> norm_num
lemma lam_bdd (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : |lam s| ≤ 200 := by
  obtain ⟨h0, h1⟩ := h
  unfold lam; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
lemma lam_ne (x : ℝ) : ∀ᵐ s : ℝ, lam s ≠ x := by
  have hf : ({x/10, 1/5 + (4/5)*(2-x)} : Set ℝ).Finite := by simp
  have h := hf.measure_zero (volume : Measure ℝ)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with s hs hx
  apply hs
  unfold lam at hx
  split_ifs at hx
  · left; linarith
  · right; simp only [mem_singleton_iff]; linarith

lemma int_ind {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ s in a..b, (if s < c then (1:ℝ) else 0) = max 0 (min (b-a) (c-a)) := by
  have e : (fun s : ℝ => if s < c then (1:ℝ) else 0) = (Iio c).indicator 1 := by
    ext s; simp [indicator_apply]
  rw [e, intervalIntegral.integral_of_le hab, integral_indicator_one measurableSet_Iio,
    measureReal_restrict_apply measurableSet_Iio]
  rcases le_or_gt c b with h | h
  · have : Iio c ∩ Ioc a b = Ioo a c := by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [this, Real.volume_real_Ioo, min_eq_right (by linarith), max_comm]
  · have : Iio c ∩ Ioc a b = Ioc a b := by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; exact h2
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1, h2⟩
    rw [this, Real.volume_real_Ioc, min_eq_left (by linarith), max_comm]

lemma ind_intervalIntegrable {f : ℝ → ℝ} (hf : Measurable f) (a b : ℝ) :
    IntervalIntegrable (fun s => if f s < 0 then (1:ℝ) else 0) volume a b := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun ?_ ?_
  · exact (Measurable.ite (measurableSet_lt hf measurable_const) measurable_const
      measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun s => by dsimp only; split_ifs <;> simp

lemma meas_f (x : ℝ) : Measurable fun s => slope s * (lam s - x) :=
  slope_measurable.mul (lam_measurable.sub measurable_const)

lemma frozen_eq (x : ℝ) : frozen lam slope x =
    max 0 (min (1/5) (x/10)) + max 0 (min (4/5) ((4/5)*(2-x))) := by
  unfold frozen
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ind_intervalIntegrable (meas_f x) 0 (1/5)) (ind_intervalIntegrable (meas_f x) (1/5) 1)]
  congr 1
  · have : ∀ s ∈ uIcc (0:ℝ) (1/5), (if slope s * (lam s - x) < 0 then (1:ℝ) else 0)
        = if s < x/10 then 1 else 0 := by
      intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      have h : (slope s * (lam s - x) < 0) ↔ s < x/10 := by
        rw [slope, lam, ite_eq_left hs.2, ite_eq_left hs.2]
        constructor <;> intro h <;> linarith
      simp only [h]
    rw [intervalIntegral.integral_congr this, int_ind (by norm_num)]
    norm_num
  · have : ∀ᵐ s : ℝ, s ∈ uIoc (1/5:ℝ) 1 → (if slope s * (lam s - x) < 0 then (1:ℝ) else 0)
        = if s < 1/5 + (4/5)*(2-x) then 1 else 0 := by
      refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le (by norm_num)] at hs
      have h : (slope s * (lam s - x) < 0) ↔ s < 1/5 + (4/5)*(2-x) := by
        rw [slope, lam, ite_eq_right hs.1.not_ge, ite_eq_right hs.1.not_ge]
        constructor <;> intro h <;> linarith
      simp only [h]
    rw [intervalIntegral.integral_congr_ae this, int_ind (by norm_num)]
    norm_num

/-- The reversed protocol and its slope. -/
noncomputable def lamR (s : ℝ) : ℝ := lam (1 - s)
noncomputable def slopeR (s : ℝ) : ℝ := -slope (1 - s)

lemma frozen_rev (x : ℝ) : frozen lamR slopeR x = 1 - frozen lam slope x := by
  have h1 : frozen lamR slopeR x
      = ∫ s in (0:ℝ)..1, if -slope s * (lam s - x) < 0 then (1:ℝ) else 0 := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun s => if -slope s * (lam s - x) < 0 then (1:ℝ) else 0) 1
    simpa [frozen, lamR, slopeR] using this
  have h2 : 1 - frozen lam slope x = (∫ _s in (0:ℝ)..1, (1:ℝ)) - frozen lam slope x := by simp
  rw [h1, h2, frozen, ← intervalIntegral.integral_sub intervalIntegrable_const
    (ind_intervalIntegrable (meas_f x) 0 1)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [lam_ne x] with s hs _
  have h0 : slope s * (lam s - x) ≠ 0 := mul_ne_zero (slope_ne s) (sub_ne_zero.2 hs)
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [ite_eq_left h, ite_eq_right (by linarith)]; ring
  · rw [ite_eq_right h.not_gt, ite_eq_left (by linarith)]; ring

lemma lamR_ne (x : ℝ) : ∀ᵐ s : ℝ, lamR s ≠ x := by
  have hf : ({1 - x/10, 1 - (1/5 + (4/5)*(2-x))} : Set ℝ).Finite := by simp
  have h := hf.measure_zero (volume : Measure ℝ)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with s hs hx
  apply hs
  unfold lamR lam at hx
  split_ifs at hx
  · left; linarith
  · right; simp only [mem_singleton_iff]; linarith

/-- The fraction determines the starting point between 1/5 and 4/5. -/
lemma frozen_eq_iff {v : ℝ} (h1 : 1/5 < v) (h2 : v < 4/5) (y : ℝ) :
    frozen lam slope y = v ↔ y = (16 - 10*v)/7 := by
  rw [frozen_eq]
  rcases le_total (1/5) (y/10) with a | a <;> rcases le_total (4/5) ((4/5)*(2-y)) with b | b <;>
    rcases le_total 0 (y/10) with c | c <;> rcases le_total 0 ((4/5)*(2-y)) with d | d <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, a, b, c, d,
      show (0:ℝ) ≤ 1/5 by norm_num, show (0:ℝ) ≤ 4/5 by norm_num] <;>
    constructor <;> intro h <;> linarith

lemma frozen_lt_iff {v : ℝ} (h1 : 1/5 < v) (h2 : v < 4/5) (y : ℝ) :
    frozen lam slope y < v ↔ (16 - 10*v)/7 < y := by
  rw [frozen_eq]
  rcases le_total (1/5) (y/10) with a | a <;> rcases le_total (4/5) ((4/5)*(2-y)) with b | b <;>
    rcases le_total 0 (y/10) with c | c <;> rcases le_total 0 ((4/5)*(2-y)) with d | d <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, a, b, c, d,
      show (0:ℝ) ≤ 1/5 by norm_num, show (0:ℝ) ≤ 4/5 by norm_num] <;>
    constructor <;> intro h <;> linarith

lemma frozen_lt_one (y : ℝ) : frozen lam slope y < 1 := by
  rw [frozen_eq]
  rcases le_total (1/5) (y/10) with a | a <;> rcases le_total (4/5) ((4/5)*(2-y)) with b | b <;>
    rcases le_total 0 (y/10) with c | c <;> rcases le_total 0 ((4/5)*(2-y)) with d | d <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, a, b, c, d,
      show (0:ℝ) ≤ 1/5 by norm_num, show (0:ℝ) ≤ 4/5 by norm_num] <;>
    linarith

lemma frozen_measurable : Measurable (frozen lam slope) := by
  have : frozen lam slope = fun x => max 0 (min (1/5) (x/10)) + max 0 (min (4/5) ((4/5)*(2-x))) :=
    funext frozen_eq
  rw [this]; fun_prop

/-! ### Gaussian comparison -/

lemma gauss_lt {v : NNReal} (hv : v ≠ 0) {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Ici (9/7)) (hpos : volume S ≠ 0) :
    gaussianReal 0 v S < ENNReal.ofReal (Real.exp (-(3/(4*v)))) * gaussianReal 1 v S := by
  have hv0 : (0:ℝ) < v := by positivity
  rw [gaussianReal_apply _ hv, gaussianReal_apply _ hv, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_strict_mono hS hpos (by fun_prop) ?_ ?_
  · rw [← gaussianReal_apply _ hv]; exact measure_ne_top _ _
  · refine Eventually.of_forall fun y hy => ?_
    have hy : 9/7 ≤ y := hsub hy
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos (Real.exp_pos _) (gaussianPDFReal_pos _ _ _ hv))).2 ?_
    rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (by positivity)
    have : -(3/(4*(v:ℝ))) + -(y-1)^2/(2*v) - -(y-0)^2/(2*v) = (2*y - 1 - 3/2)/(2*v) := by
      field_simp; ring
    have : 0 < (2*y - 1 - 3/2)/(2*(v:ℝ)) := div_pos (by linarith) (by positivity)
    linarith

/-! ### The Langevin dynamics -/

/-- An overdamped particle at temperature `T` in the trap `(x - L(t/τ))²/2`, for every duration
`τ`, started in equilibrium at trap centre `m`. `B` may be any noise with continuous paths, in
particular Brownian motion. -/
structure Particle (T : ℝ) (m : ℝ) (L : ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) where
  start : Ω → ℝ
  start_meas : Measurable start
  start_law : P.map start = gaussianReal m T.toNNReal
  B : ℝ → Ω → ℝ
  B_cont : ∀ ω, Continuous fun t => B t ω
  B_zero : ∀ ω, B 0 ω = 0
  x : ℝ → ℝ → Ω → ℝ
  x_meas : ∀ τ t, Measurable (x τ t)
  x_cont : ∀ τ ω, Continuous fun t => x τ t ω
  solves : ∀ ω, ∀ τ > 0, Solves T L τ (start ω) (fun t => B t ω) (fun t => x τ t ω)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- The violation fraction, a random variable. -/
noncomputable def Particle.viol {T m : ℝ} {L : ℝ → ℝ} (p : Particle T m L P) (D : ℝ → ℝ) (τ : ℝ)
    (ω : Ω) : ℝ := frac T L D τ (fun t => p.x τ t ω)

lemma Particle.viol_meas {T m : ℝ} {L D : ℝ → ℝ} (hL : Measurable L) (hD : Measurable D)
    (p : Particle T m L P) (τ : ℝ) : Measurable (p.viol D τ) := by
  have hx : Measurable (Function.uncurry fun ω t => p.x τ t ω) := by
    have h := measurable_uncurry_of_continuous_of_measurable (u := fun t ω => p.x τ t ω)
      (fun ω => p.x_cont τ ω) (p.x_meas τ)
    exact h.comp measurable_swap
  have hf : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) =>
      if (1/T) * (D (t/τ)/τ) * (L (t/τ) - p.x τ t ω) < 0 then (1:ℝ) else 0) := by
    refine Measurable.ite (measurableSet_lt ?_ measurable_const) measurable_const measurable_const
    refine Measurable.mul ?_ (Measurable.sub ?_ hx)
    · exact ((hD.comp (measurable_snd.div_const τ)).div_const τ).const_mul _
    · exact hL.comp (measurable_snd.div_const τ)
  unfold Particle.viol frac
  simp only [intervalIntegral]
  exact ((hf.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 τ))).measurable.sub
    (hf.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc τ 0))).measurable).const_mul _

lemma Particle.limit [IsProbabilityMeasure P] {T m : ℝ} (hT : 0 < T) {L D : ℝ → ℝ}
    (hL : ∀ s ∈ Icc (0:ℝ) 1, |L s| ≤ 200) (hLm : Measurable L) (hDm : Measurable D)
    (hD : ∀ s, D s ≠ 0) (hne : ∀ x, ∀ᵐ s : ℝ, L s ≠ x) (p : Particle T m L P)
    (hfm : Measurable (frozen L D)) {A : Set ℝ} (hA : MeasurableSet A)
    (hfr : (frozen L D ⁻¹' frontier A).Countable) :
    Tendsto (fun τ => P {ω | p.viol D τ ω ∈ A}) (𝓝[>] 0)
      (𝓝 (gaussianReal m T.toNNReal {y | frozen L D y ∈ A})) := by
  have hv : T.toNNReal ≠ 0 := by simpa using hT
  have := nullSingletonClass_gaussianReal (μ := m) hv
  have e : gaussianReal m T.toNNReal {y | frozen L D y ∈ A}
      = P {ω | frozen L D (p.start ω) ∈ A} := by
    rw [← p.start_law]; exact Measure.map_apply p.start_meas (hfm hA)
  rw [e]
  have hnull : ∀ᵐ ω ∂P, frozen L D (p.start ω) ∉ frontier A := by
    have h0 : gaussianReal m T.toNNReal (frozen L D ⁻¹' frontier A) = 0 := hfr.measure_zero _
    rw [← p.start_law, Measure.map_apply p.start_meas (hfm isClosed_frontier.measurableSet)] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
    ((hfm.comp p.start_meas) hA) (fun τ => (p.viol_meas hLm hDm τ) hA) ?_
  filter_upwards [hnull] with ω hω
  have ht : Tendsto (fun τ => p.viol D τ ω) (𝓝[>] 0) (𝓝 (frozen L D (p.start ω))) :=
    frac_tendsto hT (fun s => by
      by_cases h : s ∈ Icc (0:ℝ) 1
      · exact Or.inl (hL s h)
      · exact Or.inr h) hLm hDm hD _ (hne _) (p.B_cont ω) (p.B_zero ω) (fun τ t => p.x τ t ω)
      (fun τ => p.x_cont τ ω) (p.solves ω)
  by_cases h : frozen L D (p.start ω) ∈ A
  · have hi : frozen L D (p.start ω) ∈ interior A := by
      by_contra hc; exact hω ⟨subset_closure h, hc⟩
    filter_upwards [ht.eventually (isOpen_interior.mem_nhds hi)] with τ hτ
    exact iff_of_true (interior_subset hτ) h
  · have hi : frozen L D (p.start ω) ∈ (closure A)ᶜ := by
      intro hc; exact hω ⟨hc, fun hh => h (interior_subset hh)⟩
    filter_upwards [ht.eventually (isClosed_closure.isOpen_compl.mem_nhds hi)] with τ hτ
    exact iff_of_false (fun hh => hτ (subset_closure hh)) h

/-! ### Such particles exist for every noise with continuous paths -/

lemma lam_continuous : Continuous lam := by
  unfold lam
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    (fun s hs => by rw [hs]; norm_num)
lemma lamR_continuous : Continuous lamR :=
  lam_continuous.comp (continuous_const.sub continuous_id)

/-- The explicit solution of the Langevin equation. -/
noncomputable def sol (T : ℝ) (L : ℝ → ℝ) (τ x0 : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  x0 + √(2*T) * b t
    + Real.exp (-t) * ∫ u in (0:ℝ)..t, Real.exp u * (L (u/τ) - x0 - √(2*T) * b u)

lemma sol_cont {T : ℝ} {L : ℝ → ℝ} (hL : Continuous L) (τ x0 : ℝ) {b : ℝ → ℝ}
    (hb : Continuous b) : Continuous (sol T L τ x0 b) := by
  have h1 : Continuous fun u => Real.exp u * (L (u/τ) - x0 - √(2*T) * b u) := by fun_prop
  have h2 := intervalIntegral.continuous_primitive (μ := volume)
    (fun a c => h1.intervalIntegrable a c) 0
  unfold sol
  fun_prop

lemma sol_solves {T : ℝ} {L : ℝ → ℝ} (hL : Continuous L) (τ x0 : ℝ) {b : ℝ → ℝ}
    (hb : Continuous b) : Solves T L τ x0 b (sol T L τ x0 b) := by
  intro t _
  have h1 : Continuous fun u => Real.exp u * (L (u/τ) - x0 - √(2*T) * b u) := by fun_prop
  set Y : ℝ → ℝ := fun t =>
    Real.exp (-t) * ∫ u in (0:ℝ)..t, Real.exp u * (L (u/τ) - x0 - √(2*T) * b u) with hY
  have hd : ∀ u, HasDerivAt Y (-(sol T L τ x0 b u - L (u/τ))) u := by
    intro u
    have d1 := (h1.integral_hasStrictDerivAt 0 u).hasDerivAt
    have d2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    refine (d2.mul d1).congr_deriv ?_
    have e : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    unfold sol
    linear_combination (L (u/τ) - x0 - √(2*T) * b u) * e
  have hc : Continuous fun u => -(sol T L τ x0 b u - L (u/τ)) :=
    ((sol_cont hL τ x0 hb).sub (hL.comp (continuous_id.div_const τ))).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun u _ => hd u) (hc.intervalIntegrable 0 t)
  have h0 : Y 0 = 0 := by simp [hY]
  rw [intervalIntegral.integral_neg, h0, sub_zero] at h
  have e : sol T L τ x0 b t = x0 + √(2*T) * b t + Y t := rfl
  rw [e, ← h]; ring

/-- Given an equilibrium starting point and a noise with continuous paths, for example a Brownian
motion, there is a particle driven by them, so the theorems below are not empty. -/
noncomputable def Particle.ofNoise {T m : ℝ} {L : ℝ → ℝ} (hL : Continuous L) (start : Ω → ℝ)
    (hstart : Measurable start) (hlaw : P.map start = gaussianReal m T.toNNReal) (B : ℝ → Ω → ℝ)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t => B t ω) (hB0 : ∀ ω, B 0 ω = 0) :
    Particle T m L P where
  start := start
  start_meas := hstart
  start_law := hlaw
  B := B
  B_cont := hBc
  B_zero := hB0
  x := fun τ t ω => sol T L τ (start ω) (fun t => B t ω) t
  x_cont := fun τ ω => sol_cont hL τ _ (hBc ω)
  solves := fun ω τ _ => sol_solves hL τ _ (hBc ω)
  x_meas := by
    intro τ t
    have hB : Measurable (Function.uncurry fun ω t => B t ω) :=
      (measurable_uncurry_of_continuous_of_measurable (u := B) hBc hBm).comp measurable_swap
    have hf : Measurable (Function.uncurry fun (ω : Ω) (u : ℝ) =>
        Real.exp u * (L (u/τ) - start ω - √(2*T) * B u ω)) := by
      refine (Real.measurable_exp.comp measurable_snd).mul (Measurable.sub (Measurable.sub ?_ ?_) ?_)
      · exact hL.measurable.comp (measurable_snd.div_const τ)
      · exact hstart.comp measurable_fst
      · exact hB.const_mul _
    unfold sol
    simp only [intervalIntegral]
    exact (hstart.add ((hBm t).const_mul _)).add
      (((hf.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 t))).measurable.sub
      (hf.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc t 0))).measurable).const_mul _)

/-! ### The counterexample -/

lemma frontier_forward {a b : ℝ} (ha : 1/5 < a) (hab : a ≤ b) (hb : b < 4/5) :
    (frozen lam slope ⁻¹' frontier (Ico a b)).Countable := by
  refine Countable.mono (s₂ := {(16-10*a)/7, (16-10*b)/7}) ?_ (by simp)
  intro y hy
  have hy' : frozen lam slope y ∈ closure (Ico a b) \ interior (Ico a b) := hy
  rw [interior_Ico] at hy'
  have h1 := closure_minimal Ico_subset_Icc_self isClosed_Icc hy'.1
  rcases eq_or_lt_of_le h1.1 with h | h
  · left; exact (frozen_eq_iff ha (by linarith) y).1 h.symm
  · rcases eq_or_lt_of_le h1.2 with h' | h'
    · right; exact (frozen_eq_iff (by linarith) hb y).1 h'
    · exact absurd ⟨h, h'⟩ hy'.2

lemma frontier_high : (frozen lam slope ⁻¹' frontier (Icc (7/10) 1)).Countable := by
  refine Countable.mono (s₂ := {(16-10*(7/10:ℝ))/7}) ?_ (by simp)
  intro y hy
  have hy' : frozen lam slope y ∈ frontier (Icc (7/10:ℝ) 1) := hy
  rw [frontier_Icc (by norm_num)] at hy'
  rcases hy' with h | h
  · exact (frozen_eq_iff (by norm_num) (by norm_num) y).1 h
  · exact absurd h (frozen_lt_one y).ne

lemma forward_limit [IsProbabilityMeasure P] {T : ℝ} (hT : 0 < T) (p : Particle T 0 lam P)
    {A : Set ℝ} (hA : MeasurableSet A) (hfr : (frozen lam slope ⁻¹' frontier A).Countable) :
    Tendsto (fun τ => P {ω | p.viol slope τ ω ∈ A}) (𝓝[>] 0)
      (𝓝 (gaussianReal 0 T.toNNReal {y | frozen lam slope y ∈ A})) :=
  p.limit hT lam_bdd lam_measurable slope_measurable slope_ne lam_ne frozen_measurable hA hfr

lemma reverse_limit [IsProbabilityMeasure P'] {T : ℝ} (hT : 0 < T) (q : Particle T 1 lamR P')
    {A : Set ℝ} (hA : MeasurableSet A) (hfr : (frozen lam slope ⁻¹' frontier A).Countable) :
    Tendsto (fun τ => P' {ω | 1 - q.viol slopeR τ ω ∈ A}) (𝓝[>] 0)
      (𝓝 (gaussianReal 1 T.toNNReal {y | frozen lam slope y ∈ A})) := by
  have hm : Measurable lamR := lam_measurable.comp (measurable_const.sub measurable_id)
  have hms : Measurable slopeR := (slope_measurable.comp (measurable_const.sub measurable_id)).neg
  have e : frozen lamR slopeR = fun x => 1 - frozen lam slope x := funext frozen_rev
  have hfm : Measurable (frozen lamR slopeR) := by
    rw [e]; exact measurable_const.sub frozen_measurable
  have hc : (fun v : ℝ => 1 - v) ⁻¹' frontier A = frontier ((fun v : ℝ => 1 - v) ⁻¹' A) :=
    (Homeomorph.subLeft (1:ℝ)).preimage_frontier A
  have h := q.limit (L := lamR) hT (D := slopeR) (A := (fun v : ℝ => 1 - v) ⁻¹' A)
    (fun s hs => lam_bdd (1-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) hm hms
    (fun s => neg_ne_zero.2 (slope_ne _)) lamR_ne hfm
    ((measurable_const.sub measurable_id) hA) (by
      rw [← hc, ← preimage_comp, e]
      simpa [Function.comp_def] using hfr)
  have e2 : {y | frozen lamR slopeR y ∈ (fun v : ℝ => 1 - v) ⁻¹' A}
      = {y | frozen lam slope y ∈ A} := by
    ext y; simp [e]
  rw [e2] at h
  exact h

lemma lt_const_mul_limit {f g : ℝ → ENNReal} {a b : ENNReal} {c : ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) (hg : Tendsto g (𝓝[>] 0) (𝓝 b))
    (h : a < ENNReal.ofReal c * b) : ∀ᶠ τ in 𝓝[>] (0:ℝ), f τ < ENNReal.ofReal c * g τ :=
  hf.eventually_lt (ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top)) h

/-- **Low band.** In every band `[a,b)` between 1/5 and 7/10, however narrow, and in particular
around 1/2, a fast forward process is less likely than the reversed one by more than a factor
`exp (-3/(4T))`. -/
theorem low_band [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {T : ℝ} (hT : 0 < T)
    (p : Particle T 0 lam P) (q : Particle T 1 lamR P') {a b : ℝ}
    (ha : 1/5 < a) (hab : a < b) (hb : b ≤ 7/10) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), P {ω | p.viol slope τ ω ∈ Ico a b}
      < ENNReal.ofReal (Real.exp (-(3/(4*T)))) * P' {ω | 1 - q.viol slopeR τ ω ∈ Ico a b} := by
  have hfr := frontier_forward ha hab.le (by linarith : b < 4/5)
  refine lt_const_mul_limit (forward_limit hT p measurableSet_Ico hfr)
    (reverse_limit hT q measurableSet_Ico hfr) ?_
  have h := gauss_lt (v := T.toNNReal) (by simpa using hT)
    (S := {y | frozen lam slope y ∈ Ico a b}) (frozen_measurable measurableSet_Ico) ?_ ?_
  · rwa [Real.coe_toNNReal T hT.le] at h
  · intro y hy
    have := (frozen_lt_iff (by linarith) (by linarith) y).1 hy.2
    simp only [mem_Ici]; linarith
  · have hs : Ioo ((16-10*b)/7) ((16-10*a)/7) ⊆ {y | frozen lam slope y ∈ Ico a b} := by
      intro y hy
      refine ⟨?_, (frozen_lt_iff (by linarith) (by linarith) y).2 hy.1⟩
      by_contra h
      exact absurd ((frozen_lt_iff ha (by linarith) y).1 (not_le.1 h)) hy.2.not_gt
    intro h0
    have := measure_mono_null hs h0
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith

/-- **High band.** Violation fractions of at least 7/10 are more likely in the forward process. -/
theorem high_band [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {T : ℝ} (hT : 0 < T)
    (p : Particle T 0 lam P) (q : Particle T 1 lamR P') :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), P' {ω | 1 - q.viol slopeR τ ω ∈ Icc (7/10) 1}
      < P {ω | p.viol slope τ ω ∈ Icc (7/10) 1} := by
  refine (reverse_limit hT q measurableSet_Icc frontier_high).eventually_lt
    (forward_limit hT p measurableSet_Icc frontier_high) ?_
  set S := {y | frozen lam slope y ∈ Icc (7/10) 1}
  have hS : MeasurableSet S := frozen_measurable measurableSet_Icc
  have hc : Sᶜ = Ioi (9/7) := by
    ext y
    have h := frozen_lt_iff (v := 7/10) (by norm_num) (by norm_num) y
    have h1 := (frozen_lt_one y).le
    simp only [S, mem_compl_iff, mem_ofPred_eq, mem_Icc, h1, and_true, not_le, h, mem_Ioi]
    norm_num
  have g := gauss_lt (v := T.toNNReal) (by simpa using hT) hS.compl
    (by rw [hc]; exact Ioi_subset_Ici_self) (by rw [hc]; simp)
  have g' : gaussianReal 0 T.toNNReal Sᶜ < gaussianReal 1 T.toNNReal Sᶜ := by
    refine g.trans_le (mul_le_of_le_one_left' ?_)
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    exact neg_nonpos.2 (by positivity)
  rw [prob_compl_eq_one_sub hS, prob_compl_eq_one_sub hS] at g'
  by_contra hcon
  exact absurd (tsub_le_tsub_left (not_lt.1 hcon) 1) g'.not_ge

/-- `Φ` is an asymmetry function, Eq. (2): `ρ(v) = exp (Φ v) ρᵀ(1 - v)`, in integrated form. -/
def Symmetry (P : Measure Ω) (P' : Measure Ω') (v : Ω → ℝ) (vR : Ω' → ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ A : Set ℝ, MeasurableSet A →
    P {ω | v ω ∈ A} = ∫⁻ y in A, ENNReal.ofReal (Real.exp (Φ y)) ∂(P'.map fun ω => 1 - vR ω)

lemma exists_lt {v : Ω → ℝ} {vR : Ω' → ℝ} (hvR : Measurable vR) {Φ : ℝ → ℝ}
    (h : Symmetry P P' v vR Φ) {A : Set ℝ} (hA : MeasurableSet A) {c : ℝ}
    (hlt : P {ω | v ω ∈ A} < ENNReal.ofReal (Real.exp c) * P' {ω | 1 - vR ω ∈ A}) :
    ∃ y ∈ A, Φ y < c := by
  by_contra hcon
  push Not at hcon
  refine absurd hlt (not_lt.2 ?_)
  have e : P' {ω | 1 - vR ω ∈ A} = (P'.map fun ω => 1 - vR ω) A :=
    (Measure.map_apply (measurable_const.sub hvR) hA).symm
  rw [h A hA, e, ← setLIntegral_const]
  exact setLIntegral_mono' hA fun y hy => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hcon y hy))

lemma exists_pos {v : Ω → ℝ} {vR : Ω' → ℝ} (hvR : Measurable vR) {Φ : ℝ → ℝ}
    (h : Symmetry P P' v vR Φ) {A : Set ℝ} (hA : MeasurableSet A)
    (hlt : P' {ω | 1 - vR ω ∈ A} < P {ω | v ω ∈ A}) : ∃ y ∈ A, 0 < Φ y := by
  by_contra hcon
  push Not at hcon
  refine absurd hlt (not_lt.2 ?_)
  have e : P' {ω | 1 - vR ω ∈ A} = (P'.map fun ω => 1 - vR ω) A :=
    (Measure.map_apply (measurable_const.sub hvR) hA).symm
  rw [h A hA, e, ← setLIntegral_one]
  exact setLIntegral_mono' hA fun y hy => by
    rw [ENNReal.ofReal_le_one]; exact Real.exp_le_one_iff.2 (hcon y hy)

/-- **The conjecture is false.** For every temperature and every sufficiently short duration, no
asymmetry function `Φ` is decreasing on `[0,1]`, and a continuous one has a zero in `(1/2, 1)`,
so that 1/2 is not its only zero. -/
theorem conjecture_false [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {T : ℝ} (hT : 0 < T)
    (p : Particle T 0 lam P) (q : Particle T 1 lamR P') :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ Φ : ℝ → ℝ, Symmetry P P' (p.viol slope τ) (q.viol slopeR τ) Φ →
      ¬ AntitoneOn Φ (Icc 0 1) ∧
      (ContinuousOn Φ (Icc 0 1) → ∃ v ∈ Ioo (1/2:ℝ) 1, Φ v = 0) := by
  have hmR : Measurable lamR := lam_measurable.comp (measurable_const.sub measurable_id)
  have hmsR : Measurable slopeR := (slope_measurable.comp (measurable_const.sub measurable_id)).neg
  filter_upwards [low_band hT p q (a := 11/20) (b := 7/10) (by norm_num) (by norm_num) le_rfl,
    high_band hT p q] with τ h1 h2 Φ hΦ
  obtain ⟨y, hy, hy0⟩ := exists_lt (q.viol_meas hmR hmsR τ) hΦ measurableSet_Ico h1
  obtain ⟨z, hz, hz0⟩ := exists_pos (q.viol_meas hmR hmsR τ) hΦ measurableSet_Icc h2
  have hy1 : Φ y < 0 := hy0.trans (neg_neg_of_pos (by positivity))
  have hyz : y < z := hy.2.trans_le hz.1
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hz' : z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
  refine ⟨fun ha => ?_, fun hc => ?_⟩
  · have := ha hy' hz' hyz.le
    linarith
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Ioo hyz.le
      (hc.mono (Icc_subset_Icc hy'.1 hz'.2)) ⟨hy1, hz0⟩
    exact ⟨w, ⟨by linarith [hw.1, hy.1], by linarith [hw.2, hz.2]⟩, hw0⟩

/-- Arbitrarily close to 1/2 there are values with `Φ < -3/(4T)`: the paper's `Φ(1/2) = 0` fails
in this sense as well. -/
theorem near_half [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {T : ℝ} (hT : 0 < T)
    (p : Particle T 0 lam P) (q : Particle T 1 lamR P') {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/5) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ Φ : ℝ → ℝ, Symmetry P P' (p.viol slope τ) (q.viol slopeR τ) Φ →
      ∃ v, |v - 1/2| ≤ δ ∧ Φ v < -(3/(4*T)) := by
  have hmR : Measurable lamR := lam_measurable.comp (measurable_const.sub measurable_id)
  have hmsR : Measurable slopeR := (slope_measurable.comp (measurable_const.sub measurable_id)).neg
  filter_upwards [low_band hT p q (a := 1/2 - δ) (b := 1/2 + δ) (by linarith) (by linarith)
    (by linarith)] with τ h1 Φ hΦ
  obtain ⟨y, hy, hy0⟩ := exists_lt (q.viol_meas hmR hmsR τ) hΦ measurableSet_Ico h1
  exact ⟨y, abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩, hy0⟩

end ViolationFraction

#print axioms ViolationFraction.conjecture_false
#print axioms ViolationFraction.near_half
#print axioms ViolationFraction.low_band
#print axioms ViolationFraction.high_band
#print axioms ViolationFraction.Particle.ofNoise
