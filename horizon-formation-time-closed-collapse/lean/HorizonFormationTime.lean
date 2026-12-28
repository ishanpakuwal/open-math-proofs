import Mathlib
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace HorizonTime

/-- Metric function `f = 1 - 2 m(r)/r`. -/
noncomputable def F (m : ℝ → ℝ) (r : ℝ) : ℝ := 1 - 2 * m r / r

/-- Eq. (87)/(91), `k = 1`. -/
noncomputable def crit (m : ℝ → ℝ) (Rp Rm R0 : ℝ) : ℝ :=
  ∫ R in Rp..R0, √(F m Rm / (F m Rm - F m R)) / R

/-- Eq. (88)/(92), `k = 1`. -/
noncomputable def dT (m : ℝ → ℝ) (Rp Rm R0 : ℝ) : ℝ :=
  ∫ R in Rp..R0, 1 / √(F m Rm - F m R)

/-! ### Closed forms for `f = d (1 - a/r)` -/

lemma crit_model {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IntervalIntegrable (fun R => √((1 - 1/(1+t^2)) / (a/R - 1/(1+t^2))) / R) volume a (a*(1+t^2)) ∧
    ∫ R in a..a*(1+t^2), √((1 - 1/(1+t^2)) / (a/R - 1/(1+t^2))) / R = 2 * t * arctan t := by
  have hx : 0 < 1 + t^2 := by positivity
  have hle : a ≤ a*(1+t^2) := by nlinarith [mul_pos ha (pow_pos ht 2)]
  let G : ℝ → ℝ := fun R => -(2 * t * arctan √(a*(1+t^2)/R - 1))
  have hcont : ContinuousOn G (Icc a (a*(1+t^2))) := by
    intro R hR
    have hR0 : R ≠ 0 := (lt_of_lt_of_le ha hR.1).ne'
    apply ContinuousAt.continuousWithinAt
    have : ContinuousAt (fun R => a*(1+t^2)/R - 1) R := by fun_prop (disch := assumption)
    exact ((continuous_arctan.continuousAt.comp (continuous_sqrt.continuousAt.comp this)).const_mul (2*t)).neg
  have hder : ∀ R ∈ Ioo a (a*(1+t^2)), HasDerivAt G (√((1 - 1/(1+t^2)) / (a/R - 1/(1+t^2))) / R) R := by
    intro R hR
    have hR0 : 0 < R := ha.trans hR.1
    set y := a*(1+t^2)/R - 1 with hy
    have hy0 : 0 < y := by rw [hy, sub_pos, lt_div_iff₀ hR0]; linarith [hR.2]
    have h1 : HasDerivAt (fun R => a*(1+t^2)/R - 1) (-(a*(1+t^2))/R^2) R := by
      have := ((hasDerivAt_inv hR0.ne').const_mul (a*(1+t^2))).sub_const 1
      convert this using 1
      · funext x; rw [div_eq_mul_inv]
      · rw [div_eq_mul_inv]; ring
    have h2 := ((h1.sqrt hy0.ne').arctan.const_mul (2*t)).neg
    refine h2.congr_deriv ?_
    have e1 : (1 - 1/(1+t^2)) / (a/R - 1/(1+t^2)) = t^2 / y := by
      have : a/R - 1/(1+t^2) = y/(1+t^2) := by rw [hy]; field_simp
      rw [this]; field_simp; ring
    rw [e1, sqrt_div (sq_nonneg t), sqrt_sq ht.le, ← hy, sq_sqrt hy0.le]
    have hs : 0 < √y := sqrt_pos.2 hy0
    have e2 : 1 + y = a*(1+t^2)/R := by rw [hy]; ring
    rw [e2]; field_simp
  have hpos : ∀ R ∈ Ioo a (a*(1+t^2)), 0 ≤ √((1 - 1/(1+t^2)) / (a/R - 1/(1+t^2))) / R := by
    intro R hR; have := ha.trans hR.1; positivity
  have hi : IntervalIntegrable (fun R => √((1 - 1/(1+t^2)) / (a/R - 1/(1+t^2))) / R) volume a (a*(1+t^2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hder hpos)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont hder hi]
  have e1 : a*(1+t^2)/(a*(1+t^2)) - 1 = 0 := by field_simp; ring
  have e2 : a*(1+t^2)/a - 1 = t^2 := by field_simp; ring
  simp only [G, e1, e2, sqrt_zero, arctan_zero, sqrt_sq ht.le]; ring

lemma dT_model {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IntervalIntegrable (fun R => 1 / √(a/R - 1/(1+t^2))) volume a (a*(1+t^2)) ∧
    ∫ R in a..a*(1+t^2), 1 / √(a/R - 1/(1+t^2)) = a * (√(1+t^2) * (t + (1+t^2) * arctan t)) := by
  have hx : 0 < 1 + t^2 := by positivity
  have hle : a ≤ a*(1+t^2) := by nlinarith [mul_pos ha (pow_pos ht 2)]
  let G : ℝ → ℝ := fun R => -(√(1+t^2) * (R * √(a*(1+t^2)/R - 1) + a*(1+t^2) * arctan √(a*(1+t^2)/R - 1)))
  have hcont : ContinuousOn G (Icc a (a*(1+t^2))) := by
    intro R hR
    have hR0 : R ≠ 0 := (lt_of_lt_of_le ha hR.1).ne'
    apply ContinuousAt.continuousWithinAt
    have : ContinuousAt (fun R => a*(1+t^2)/R - 1) R := by fun_prop (disch := assumption)
    have hs := continuous_sqrt.continuousAt.comp this
    exact (((continuousAt_id.mul hs).add
      ((continuous_arctan.continuousAt.comp hs).const_mul (a*(1+t^2)))).const_mul (√(1+t^2))).neg
  have hder : ∀ R ∈ Ioo a (a*(1+t^2)), HasDerivAt G (1 / √(a/R - 1/(1+t^2))) R := by
    intro R hR
    have hR0 : 0 < R := ha.trans hR.1
    set y := a*(1+t^2)/R - 1 with hy
    have hy0 : 0 < y := by rw [hy, sub_pos, lt_div_iff₀ hR0]; linarith [hR.2]
    have h1 : HasDerivAt (fun R => a*(1+t^2)/R - 1) (-(a*(1+t^2))/R^2) R := by
      have := ((hasDerivAt_inv hR0.ne').const_mul (a*(1+t^2))).sub_const 1
      convert this using 1
      · funext x; rw [div_eq_mul_inv]
      · rw [div_eq_mul_inv]; ring
    have hs' := h1.sqrt hy0.ne'
    have h2 := ((((hasDerivAt_id R).mul hs').add (hs'.arctan.const_mul (a*(1+t^2)))).const_mul (√(1+t^2))).neg
    refine h2.congr_deriv ?_
    have e1 : a/R - 1/(1+t^2) = y/(1+t^2) := by rw [hy]; field_simp
    have e2 : a*(1+t^2) = R * (1+y) := by rw [hy]; field_simp; ring
    rw [e1, sqrt_div hy0.le, ← hy, sq_sqrt hy0.le, e2]
    have hs : 0 < √y := sqrt_pos.2 hy0
    have hs2 : √y ^ 2 = y := sq_sqrt hy0.le
    have h3 : 0 < √(1+t^2) := sqrt_pos.2 hx
    simp only [id]
    field_simp
    rw [hs2]; ring
  have hpos : ∀ R ∈ Ioo a (a*(1+t^2)), 0 ≤ 1 / √(a/R - 1/(1+t^2)) := by
    intro R hR; positivity
  have hi : IntervalIntegrable (fun R => 1 / √(a/R - 1/(1+t^2))) volume a (a*(1+t^2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hder hpos)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont hder hi]
  have e1 : a*(1+t^2)/(a*(1+t^2)) - 1 = 0 := by field_simp; ring
  have e2 : a*(1+t^2)/a - 1 = t^2 := by field_simp; ring
  simp only [G, e1, e2, sqrt_zero, arctan_zero, sqrt_sq ht.le]; ring

/-- The critical value: `2 t arctan t = 1` has a solution in `(0,1)`. -/
lemma exists_t : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * t * arctan t = 1 := by
  have hc : ContinuousOn (fun t : ℝ => 2 * t * arctan t) (Icc 0 1) := by fun_prop
  have h1 : (1:ℝ) ∈ Ioo ((fun t : ℝ => 2 * t * arctan t) 0) ((fun t : ℝ => 2 * t * arctan t) 1) := by
    constructor
    · simp
    · simp only [arctan_one]; linarith [pi_gt_three]
  obtain ⟨t, ht, h⟩ := intermediate_value_Ioo (by norm_num) hc h1
  exact ⟨t, ht.1, ht.2, h⟩

/-! ### Exterior spacetimes: energy conditions, horizon, asymptotics -/

/-- Energy density, from `f`; the radial pressure is `-rho`. -/
noncomputable def rho (m : ℝ → ℝ) (r : ℝ) : ℝ := (1 - F m r - r * deriv (F m) r) / (8 * π * r^2)
/-- Tangential pressure. -/
noncomputable def pt (m : ℝ → ℝ) (r : ℝ) : ℝ := (deriv (F m) r / r + deriv (deriv (F m)) r / 2) / (8 * π)

/-- Weak, dominant and strong energy conditions for density `ρ`, principal pressures `p₁, p₂, p₂`. -/
def EnergyConditions (ρ p₁ p₂ : ℝ) : Prop :=
  (0 ≤ ρ ∧ 0 ≤ ρ + p₁ ∧ 0 ≤ ρ + p₂) ∧ (|p₁| ≤ ρ ∧ |p₂| ≤ ρ) ∧
  (0 ≤ ρ + p₁ ∧ 0 ≤ ρ + p₂ ∧ 0 ≤ ρ + p₁ + 2 * p₂)

/-- Static, spherically symmetric, asymptotically flat black hole `f = 1 - 2m(r)/r` of ADM mass `M`
with outermost, non-degenerate horizon `Rp`, smooth, satisfying all energy conditions. -/
structure Exterior (m : ℝ → ℝ) (M Rp : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ m (Ioi 0)
  mass : Tendsto m atTop (𝓝 M)
  Rp_pos : 0 < Rp
  horizon : F m Rp = 0
  outside : ∀ r, Rp < r → 0 < F m r
  surface_gravity : 0 < deriv (F m) Rp
  energy : ∀ r, 0 < r → EnergyConditions (rho m r) (-rho m r) (pt m r)

/-- Star with closed (`k = 1`) interior released from rest at `Rm`, with `Rm` the critical radius:
eq. (87) holds, and the radius decreases from `Rm` to `Rp`. -/
structure Critical (m : ℝ → ℝ) (Rp Rm : ℝ) : Prop where
  lt : Rp < Rm
  turning : ∀ R, Rp ≤ R → R < Rm → F m R < F m Rm
  crit : crit m Rp Rm Rm = 1
  integrable : IntervalIntegrable (fun R => 1 / √(F m Rm - F m R)) volume Rp Rm

/-- Density (10) and pressure (11) of the star when its surface has radius `R`. -/
noncomputable def rhoStar (m : ℝ → ℝ) (R : ℝ) : ℝ := 3 * (1 - F m R) / (8 * π * R^2)
noncomputable def pStar (m : ℝ → ℝ) (R : ℝ) : ℝ := (-1 + F m R + R * deriv (F m) R) / (8 * π * R^2)

/-! ### The profile -/

noncomputable def q (y : ℝ) : ℝ := 2 * smoothTransition (y - 2) * y / (1 + y^2)
noncomputable def g (x : ℝ) : ℝ := exp (-∫ y in (0:ℝ)..x, q y)
noncomputable def H (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, g y

lemma q_smooth : ContDiff ℝ ∞ q := by
  unfold q
  refine ContDiff.div ?_ (by fun_prop) (fun y => by positivity)
  have : ContDiff ℝ ∞ (fun y : ℝ => smoothTransition (y - 2)) :=
    smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (contDiff_const.mul this).mul contDiff_id

lemma q_zero {y : ℝ} (h : y ≤ 2) : q y = 0 := by
  simp [q, smoothTransition.zero_of_nonpos (by linarith : y - 2 ≤ 0)]

lemma q_nonneg {y : ℝ} (h : 0 ≤ y) : 0 ≤ q y := by
  have := smoothTransition.nonneg (y - 2); unfold q; positivity

lemma mul_q_le (y : ℝ) : y * q y ≤ 2 := by
  have h1 := smoothTransition.nonneg (y - 2)
  have h2 := smoothTransition.le_one (y - 2)
  have : y * q y = 2 * smoothTransition (y-2) * y^2 / (1+y^2) := by unfold q; ring
  rw [this, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg y)]

lemma g_deriv (x : ℝ) : HasDerivAt g (-(q x * g x)) x := by
  have h := (q_smooth.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.neg.exp
  refine h.congr_deriv ?_
  change exp (-∫ y in (0:ℝ)..x, q y) * -q x = -(q x * exp (-∫ y in (0:ℝ)..x, q y))
  ring

lemma smooth_of_deriv {u v : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (v x) x) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ u := by
  have : deriv u = v := funext fun x => (hu x).deriv
  exact contDiff_infty_iff_deriv.2 ⟨fun x => (hu x).differentiableAt, this ▸ hv⟩

lemma g_smooth : ContDiff ℝ ∞ g := by
  exact (smooth_of_deriv (fun x => (q_smooth.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt) q_smooth).neg.exp

lemma H_deriv (x : ℝ) : HasDerivAt H (g x) x :=
  (g_smooth.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
lemma H_smooth : ContDiff ℝ ∞ H := smooth_of_deriv H_deriv g_smooth
lemma g_pos (x : ℝ) : 0 < g x := exp_pos _

lemma g_one {x : ℝ} (h : x ≤ 2) : g x = 1 := by
  have : ∫ y in (0:ℝ)..x, q y = ∫ y in (0:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    exact q_zero ((mem_uIcc.1 hy).elim (fun h' => h'.2.trans h) (fun h' => h'.2.trans (by norm_num)))
  simp [g, this]

lemma g_le_one {x : ℝ} (h : 0 ≤ x) : g x ≤ 1 := by
  unfold g; rw [exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg h fun y hy => q_nonneg hy.1

lemma H_eq {x : ℝ} (h : x ≤ 2) : H x = x := by
  have : ∫ y in (0:ℝ)..x, g y = ∫ y in (0:ℝ)..x, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    exact g_one ((mem_uIcc.1 hy).elim (fun h' => h'.2.trans h) (fun h' => h'.2.trans (by norm_num)))
  simp [H, this]

lemma H_le {x : ℝ} (h : 0 ≤ x) : H x ≤ x := by
  have := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => (1:ℝ)) h
    (g_smooth.continuous.intervalIntegrable 0 x)
    (continuous_const.intervalIntegrable 0 x) (fun y hy => g_le_one hy.1)
  simpa [H] using this

lemma g_decay {x : ℝ} (h : 3 ≤ x) : g x ≤ 10 * (1 + x^2)⁻¹ := by
  have hd : ∀ y, HasDerivAt (fun x => (1+x^2) * g x) (2 * y * g y + (1+y^2) * (-(q y * g y))) y := by
    intro y
    have := ((hasDerivAt_pow 2 y).const_add 1).mul (g_deriv y)
    refine this.congr_deriv ?_
    simp
  have ha : AntitoneOn (fun x => (1+x^2) * g x) (Ici 3) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 3)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : (3:ℝ) < y := hy
      rw [(hd y).deriv]
      have : q y = 2 * y / (1 + y^2) := by
        simp [q, smoothTransition.one_of_one_le (by linarith : 1 ≤ y - 2)]
      have h0 : (1 + y^2) ≠ 0 := by positivity
      rw [this]; apply le_of_eq; field_simp; ring
  have h3 := ha (mem_Ici.2 le_rfl) (mem_Ici.2 h) h
  have h4 := g_le_one (by norm_num : (0:ℝ) ≤ 3)
  simp only at h3
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith

lemma H_lim : ∃ S : ℝ, 2 ≤ S ∧ Tendsto H atTop (𝓝 S) := by
  have hi : IntegrableOn g (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 3)]
    refine IntegrableOn.union (g_smooth.continuous.integrableOn_Ioc) ?_
    refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul 10).integrableOn) 
      g_smooth.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_eq_abs, abs_of_pos (g_pos x)]; exact g_decay (le_of_lt hx)
  have ht : Tendsto H atTop (𝓝 (∫ y in Ioi 0, g y)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  refine ⟨_, ?_, ht⟩
  have hm : Monotone H := monotone_of_deriv_nonneg (fun x => (H_deriv x).differentiableAt)
    (fun x => by rw [(H_deriv x).deriv]; exact (g_pos x).le)
  have := hm.ge_of_tendsto ht 2
  rwa [H_eq le_rfl] at this

/-- The counterexample mass function: size `a`, small parameter `d`. -/
noncomputable def mm (a d r : ℝ) : ℝ := a * (d / 2 + (1 - d) / 2 * H (r / a))

section general
variable {m m1 m2 : ℝ → ℝ}

lemma F_deriv {r d1 : ℝ} (hr : 0 < r) (h : HasDerivAt m d1 r) :
    HasDerivAt (F m) (2 * m r / r^2 - 2 * d1 / r) r := by
  have := ((h.const_mul 2).div (hasDerivAt_id r) hr.ne').const_sub 1
  refine this.congr_deriv ?_
  simp only [id]; field_simp; ring

lemma rho_eq {r : ℝ} (hr : 0 < r) (h : HasDerivAt m (m1 r) r) : rho m r = m1 r / (4 * π * r^2) := by
  have := pi_pos
  rw [rho, (F_deriv hr h).deriv, F]; field_simp; ring

lemma pt_eq (h1 : ∀ r, 0 < r → HasDerivAt m (m1 r) r) (h2 : ∀ r, 0 < r → HasDerivAt m1 (m2 r) r)
    {r : ℝ} (hr : 0 < r) : pt m r = -m2 r / (8 * π * r) := by
  have := pi_pos
  have e : deriv (F m) =ᶠ[𝓝 r] fun r => 2 * m r / r^2 - 2 * m1 r / r := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (F_deriv hx (h1 x hx)).deriv
  have h3 : HasDerivAt (fun r => 2 * m r / r^2 - 2 * m1 r / r)
      ((2 * m1 r * r^2 - 2 * m r * (2 * r)) / (r^2)^2 - (2 * m2 r * r - 2 * m1 r * 1) / r^2) r := by
    have a1 := ((h1 r hr).const_mul 2).div (hasDerivAt_pow 2 r) (by positivity)
    have a2 := ((h2 r hr).const_mul 2).div (hasDerivAt_id r) hr.ne'
    refine (a1.sub a2).congr_deriv ?_
    simp
  rw [pt, e.deriv_eq, h3.deriv, (F_deriv hr (h1 r hr)).deriv]; field_simp; ring

lemma energy_of (h1 : ∀ r, 0 < r → HasDerivAt m (m1 r) r) (h2 : ∀ r, 0 < r → HasDerivAt m1 (m2 r) r)
    {r : ℝ} (hr : 0 < r) (a : 0 ≤ m1 r) (b : m2 r ≤ 0) (c : -(r * m2 r) ≤ 2 * m1 r) :
    EnergyConditions (rho m r) (-rho m r) (pt m r) := by
  have := pi_pos
  have e1 := rho_eq hr (h1 r hr)
  have e2 := pt_eq h1 h2 hr
  have p1 : 0 ≤ rho m r := by rw [e1]; positivity
  have p2 : 0 ≤ pt m r := by rw [e2]; apply div_nonneg <;> [linarith; positivity]
  have p3 : pt m r ≤ rho m r := by
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 4 * π * r)]
  refine ⟨⟨p1, by linarith, by linarith⟩, ⟨?_, ?_⟩, by linarith, by linarith, by linarith⟩
  · rw [abs_neg, abs_of_nonneg p1]
  · rwa [abs_of_nonneg p2]

lemma star_energy {r d1 : ℝ} (hr : 0 < r) (h : HasDerivAt m d1 r) (a : 0 ≤ d1) (b : r * d1 ≤ m r) :
    EnergyConditions (rhoStar m r) (pStar m r) (pStar m r) := by
  have := pi_pos
  have e1 : rhoStar m r = 3 * m r / (4 * π * r^3) := by rw [rhoStar, F]; field_simp; ring
  have e2 : pStar m r = -(r * d1) / (4 * π * r^3) := by
    rw [pStar, (F_deriv hr h).deriv, F]; field_simp; ring
  have hD : 0 < 4 * π * r^3 := by positivity
  have hm : 0 ≤ r * d1 := by positivity
  have p0 : pStar m r ≤ 0 := by rw [e2]; apply div_nonpos_of_nonpos_of_nonneg <;> linarith
  have p1 : 0 ≤ rhoStar m r + 3 * pStar m r := by
    rw [e1, e2, ← mul_div_assoc, ← add_div]; apply div_nonneg <;> nlinarith
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> first | linarith | (rw [abs_of_nonpos p0]; linarith)
end general

section family
variable {a d : ℝ}

lemma mm_deriv (ha : 0 < a) (r : ℝ) : HasDerivAt (mm a d) ((1 - d) / 2 * g (r / a)) r := by
  have h1 : HasDerivAt (fun r => r / a) (1 / a) r := (hasDerivAt_id r).div_const a
  have := ((((H_deriv (r / a)).comp r h1).const_mul ((1 - d) / 2)).const_add (d / 2)).const_mul a
  refine this.congr_deriv ?_
  field_simp

lemma mm_deriv2 (ha : 0 < a) (r : ℝ) : HasDerivAt (fun r => (1 - d) / 2 * g (r / a))
    (-((1 - d) / (2 * a) * (q (r / a) * g (r / a)))) r := by
  have h1 : HasDerivAt (fun r => r / a) (1 / a) r := (hasDerivAt_id r).div_const a
  have := ((g_deriv (r / a)).comp r h1).const_mul ((1 - d) / 2)
  refine this.congr_deriv ?_
  field_simp

lemma mm_lin (ha : 0 < a) {r : ℝ} (h : r ≤ 2 * a) : mm a d r = a * d / 2 + (1 - d) / 2 * r := by
  rw [mm, H_eq (by rwa [div_le_iff₀ ha])]; field_simp

lemma F_mm (ha : 0 < a) {r : ℝ} (hr : 0 < r) (h : r ≤ 2 * a) : F (mm a d) r = d * (1 - a / r) := by
  rw [F, mm_lin ha h]; field_simp; ring

lemma mm_exterior (ha : 0 < a) (hd : 0 < d) (hd1 : d < 1) {S : ℝ} (hS : Tendsto H atTop (𝓝 S)) :
    Exterior (mm a d) (a * (d / 2 + (1 - d) / 2 * S)) a where
  smooth := by
    unfold mm
    have : ContDiff ℝ ∞ (fun r => H (r / a)) := H_smooth.comp (contDiff_id.div_const a)
    exact (contDiff_const.mul (contDiff_const.add (contDiff_const.mul this))).contDiffOn
  mass := ((hS.comp (tendsto_id.atTop_div_const ha)).const_mul _ |>.const_add _).const_mul _
  Rp_pos := ha
  horizon := by rw [F_mm ha ha (by linarith)]; field_simp; simp
  outside := by
    intro r hr
    have hr0 := ha.trans hr
    have h := H_le (div_pos hr0 ha).le
    have h2 : a * H (r / a) ≤ r := by
      calc a * H (r/a) ≤ a * (r / a) := by gcongr
        _ = r := by field_simp
    rw [F, sub_pos, div_lt_one hr0, mm]
    nlinarith
  surface_gravity := by
    rw [(F_deriv ha (mm_deriv ha a)).deriv, mm_lin ha (by linarith), div_self ha.ne', g_one (by norm_num)]
    have : 2 * (a * d / 2 + (1 - d) / 2 * a) / a ^ 2 - 2 * ((1 - d) / 2 * 1) / a = d / a := by
      field_simp; ring
    rw [this]; positivity
  energy := by
    intro r hr
    have h0 : 0 < r / a := div_pos hr ha
    have hg := g_pos (r / a)
    have hq := q_nonneg h0.le
    have h1d : 0 < 1 - d := by linarith
    refine energy_of (fun r _ => mm_deriv ha r) (fun r _ => mm_deriv2 ha r) hr (by positivity) ?_ ?_
    · rw [neg_nonpos]; positivity
    · have h2 := mul_q_le (r / a)
      calc -(r * -((1 - d) / (2 * a) * (q (r / a) * g (r / a))))
          = (1 - d) / 2 * g (r / a) * (r / a * q (r / a)) := by field_simp
        _ ≤ (1 - d) / 2 * g (r / a) * 2 := by gcongr
        _ = _ := by ring

variable {t : ℝ}
lemma ge_a (ha : 0 < a) (ht : 0 < t) : a < a * (1 + t^2) := by nlinarith [mul_pos ha (pow_pos ht 2)]

/-- Any `f` that equals `d (1 - a/r)` between horizon and `a (1+t²)` is critical there. -/
lemma critical_of {m : ℝ → ℝ} (ha : 0 < a) (hd : 0 < d) (ht : 0 < t) (h1 : 2 * t * arctan t = 1)
    (hF : ∀ r, a ≤ r → r ≤ a * (1 + t^2) → F m r = d * (1 - a / r)) :
    Critical m a (a * (1 + t^2)) ∧
      dT m a (a * (1 + t^2)) (a * (1 + t^2)) = a / √d * (√(1+t^2) * (t + (1+t^2) * arctan t)) := by
  have hlt := ge_a ha ht
  set x := a * (1 + t^2) with hx
  have hx0 : 0 < x := ha.trans hlt
  have ex : a / x = 1 / (1 + t^2) := by rw [hx]; field_simp
  have hFx : F m x = d * (1 - 1 / (1 + t^2)) := by rw [hF x hlt.le le_rfl, ex]
  have hdiff : ∀ r, a ≤ r → r ≤ x → F m x - F m r = d * (a / r - 1 / (1 + t^2)) := by
    intro r h h'; rw [hFx, hF r h h']; ring
  obtain ⟨-, c2⟩ := crit_model ha ht
  obtain ⟨t1, t2⟩ := dT_model ha ht
  rw [← hx] at c2 t1 t2
  have eq2 : EqOn (fun R => 1 / √d * (1 / √(a / R - 1 / (1 + t^2)))) (fun R => 1 / √(F m x - F m R)) (uIcc a x) := by
    intro R hR
    rw [uIcc_of_le hlt.le] at hR
    simp only
    rw [hdiff R hR.1 hR.2, sqrt_mul hd.le, div_mul_div_comm, one_mul]
  refine ⟨⟨hlt, ?_, ?_, ?_⟩, ?_⟩
  · intro R h h'
    have hR : 0 < R := lt_of_lt_of_le ha h
    have := hdiff R h h'.le
    have : 1 / (1 + t^2) < a / R := by rw [← ex]; exact div_lt_div_of_pos_left ha hR h'
    nlinarith [mul_pos hd (sub_pos.2 this)]
  · rw [crit, ← h1, ← c2]
    apply intervalIntegral.integral_congr
    intro R hR
    rw [uIcc_of_le hlt.le] at hR
    simp only
    rw [hdiff R hR.1 hR.2, hFx, mul_div_mul_left _ _ hd.ne']
  · exact (t1.const_mul (1 / √d)).congr (fun R hR => eq2 (uIoc_subset_uIcc hR))
  · rw [dT, ← intervalIntegral.integral_congr eq2, intervalIntegral.integral_const_mul, t2]; ring
end family

/-- **The `k = 1` conjecture (90) fails, and no constant can replace `2.268 R₊ = 4.536 M`.**
For every mass `M` and every constant `C` there is a smooth, asymptotically flat, static black hole
exterior of ADM mass `M` satisfying the weak, dominant and strong energy conditions, and a star
collapsing from rest at the critical radius, itself satisfying all energy conditions,
whose event horizon needs more than `C * M` to form. -/
theorem formation_time_unbounded (M C : ℝ) (hM : 0 < M) :
    ∃ (m : ℝ → ℝ) (Rp Rm : ℝ), Exterior m M Rp ∧ Critical m Rp Rm ∧
      (∀ R, 0 < R → R ≤ Rm → EnergyConditions (rhoStar m R) (pStar m R) (pStar m R)) ∧
      C * M < dT m Rp Rm Rm := by
  obtain ⟨t, t0, t1, ht⟩ := exists_t
  obtain ⟨S, hS2, hS⟩ := H_lim
  set K := √(1+t^2) * (t + (1+t^2) * arctan t) with hK
  have hat : 0 < arctan t := arctan_pos.2 t0
  have hK0 : 0 < K := by positivity
  -- choose `d`
  set e := K / (S * (|C| + 1) + 2 * K) with he
  have hC := abs_nonneg C
  have hden : 0 < S * (|C| + 1) + 2 * K := by positivity
  have e0 : 0 < e := by positivity
  have e1 : e < 1 := by
    rw [he, div_lt_one hden]; nlinarith [mul_nonneg (by linarith : 0 ≤ S) hC]
  have hd1 : e^2 < 1 := by nlinarith
  have hd0 : 0 < e^2 := by positivity
  set μ := e^2 / 2 + (1 - e^2) / 2 * S with hμ
  have hμ0 : 0 < μ := by have : 0 < 1 - e^2 := by linarith
                         positivity
  have hμS : μ ≤ S := by nlinarith
  set a := M / μ with ha
  have ha0 : 0 < a := by positivity
  have hx2 : a * (1 + t^2) ≤ 2 * a := by
    have : t^2 ≤ 1 := by nlinarith
    nlinarith
  obtain ⟨c1, c2⟩ := critical_of (m := mm a (e^2)) ha0 hd0 t0 ht
    (fun r h h' => F_mm ha0 (lt_of_lt_of_le ha0 h) (h'.trans hx2))
  have hE := mm_exterior ha0 hd0 hd1 hS
  have eM : a * (e^2 / 2 + (1 - e^2) / 2 * S) = M := by rw [← hμ, ha]; field_simp
  rw [eM] at hE
  refine ⟨mm a (e^2), a, a * (1 + t^2), hE, c1, ?_, ?_⟩
  · intro R hR hR'
    have h2 : R ≤ 2 * a := hR'.trans hx2
    have hg : g (R / a) = 1 := g_one (by rwa [div_le_iff₀ ha0])
    refine star_energy hR (mm_deriv ha0 R) ?_ ?_
    · rw [hg]; linarith
    · rw [hg, mm_lin ha0 h2]; nlinarith [mul_pos ha0 hd0]
  · rw [c2, sqrt_sq e0.le, ← hK, ha]
    have h3 : M / μ / e * K = M * (K / (μ * e)) := by field_simp
    rw [h3, mul_comm C M]
    apply mul_lt_mul_of_pos_left _ hM
    have h4 : K / e = S * (|C| + 1) + 2 * K := by rw [he]; field_simp
    have h5 : K / (μ * e) = (S * (|C| + 1) + 2 * K) / μ := by rw [← h4]; field_simp
    rw [h5, lt_div_iff₀ hμ0]
    have := le_abs_self C
    nlinarith [mul_le_mul_of_nonneg_left hμS hC, mul_le_mul_of_nonneg_right this hμ0.le]

/-- Schwarzschild itself: the critical radius exists, with a finite formation time proportional to
the mass, so the conjectured bound is meaningful. -/
theorem schwarzschild (M : ℝ) (hM : 0 < M) :
    ∃ t, 0 < t ∧ 2 * t * arctan t = 1 ∧ Exterior (fun _ => M) M (2 * M) ∧
      Critical (fun _ => M) (2 * M) (2 * M * (1 + t^2)) ∧
      dT (fun _ => M) (2 * M) (2 * M * (1 + t^2)) (2 * M * (1 + t^2)) =
        2 * M * (√(1+t^2) * (t + (1+t^2) * arctan t)) := by
  obtain ⟨t, t0, -, ht⟩ := exists_t
  have h2 : 0 < 2 * M := by positivity
  obtain ⟨c1, c2⟩ := critical_of (m := fun _ => M) (d := 1) h2 one_pos t0 ht
    (fun r h _ => by rw [F, one_mul])
  refine ⟨t, t0, ht, ⟨contDiffOn_const, tendsto_const_nhds, h2, ?_, ?_, ?_, ?_⟩, c1, by simpa using c2⟩
  · rw [F]; field_simp; simp
  · intro r hr; rw [F, sub_pos, div_lt_one (h2.trans hr)]; exact hr
  · rw [(F_deriv h2 (hasDerivAt_const _ M)).deriv]
    have : 2 * M / (2 * M)^2 - 2 * 0 / (2 * M) = 1 / (2 * M) := by field_simp; ring
    rw [this]; positivity
  · intro r hr
    exact energy_of (m1 := fun _ => 0) (m2 := fun _ => 0) (fun r _ => hasDerivAt_const r M)
      (fun r _ => hasDerivAt_const r 0) hr le_rfl le_rfl (by simp)

/-- Negation of conjecture (90) of arXiv:2506.03702 as stated there. -/
theorem conjecture_90_false :
    ¬ ∀ (M : ℝ) (m : ℝ → ℝ) (Rp Rm Rs : ℝ), 0 < M → Exterior m M Rp → Critical m Rp Rm →
      Critical (fun _ => M) (2 * M) Rs → dT m Rp Rm Rm ≤ dT (fun _ => M) (2 * M) Rs Rs := by
  intro h
  obtain ⟨t, -, -, -, hc, -⟩ := schwarzschild 1 one_pos
  obtain ⟨m, Rp, Rm, h1, h2, -, h3⟩ := formation_time_unbounded 1
    (dT (fun _ => (1:ℝ)) (2 * 1) (2 * 1 * (1 + t^2)) (2 * 1 * (1 + t^2))) one_pos
  have := h 1 m Rp Rm _ one_pos h1 h2 hc
  linarith

/-! ### The corrected statement: compare stars released from the same radius -/

section comparison

noncomputable def hh (m : ℝ → ℝ) (Rm R : ℝ) : ℝ := √(F m Rm / (F m Rm - F m R)) / R

lemma dT_eq {m : ℝ → ℝ} {Rp Rm R0 : ℝ} (h0 : 0 < Rp) (h1 : Rp ≤ R0) (hF : 0 < F m Rm) :
    dT m Rp Rm R0 = 1 / √(F m Rm) * ∫ R in Rp..R0, R * hh m Rm R := by
  rw [dT, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro R hR
  rw [uIcc_of_le h1] at hR
  have hR0 : 0 < R := lt_of_lt_of_le h0 hR.1
  have hs : 0 < √(F m Rm) := sqrt_pos.2 hF
  simp only [hh]
  rw [sqrt_div hF.le]
  field_simp

/-- **Corrected bound.** Let the exterior mass function be nondecreasing (weak energy condition) with
`m(Rm) ≤ M`. For stars with `k = 1` and the same maximal radius `Rm > 2M`, the critical radius and the
formation time of the event horizon are at most those of the Schwarzschild black hole of mass `M`. -/
theorem same_radius_bound {m : ℝ → ℝ} {M Rp Rm R0 S0 : ℝ} (hRp : 0 < Rp) (hor : F m Rp = 0)
    (mono : MonotoneOn m (Icc Rp Rm)) (hM : m Rm ≤ M) (hRm : 2 * M < Rm)
    (turning : ∀ R, Rp ≤ R → R < Rm → F m R < F m Rm)
    (h1 : Rp < R0) (h2 : R0 ≤ Rm) (hc : crit m Rp Rm R0 = 1)
    (h3 : 2 * M < S0) (h4 : S0 ≤ Rm) (hcS : crit (fun _ => M) (2 * M) Rm S0 = 1) :
    R0 ≤ S0 ∧ dT m Rp Rm R0 ≤ dT (fun _ => M) (2 * M) Rm S0 := by
  have hlt : Rp < Rm := h1.trans_le h2
  have hRm0 : 0 < Rm := hRp.trans hlt
  have hmRp : m Rp = Rp / 2 := by
    rw [F] at hor; field_simp at hor; linarith
  have hμp : Rp / 2 ≤ m Rm := hmRp ▸ mono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  have hM0 : 0 < 2 * M := by linarith
  have hRpM : Rp ≤ 2 * M := by linarith
  have hFm : 0 < F m Rm := hor ▸ turning Rp le_rfl hlt
  have hFS : 0 < F (fun _ => M) Rm := by rw [F, sub_pos, div_lt_one hRm0]; exact hRm
  have hFF : F (fun _ => M) Rm ≤ F m Rm := by unfold F; gcongr
  have pos : ∀ R, Rp ≤ R → R < Rm → 0 < hh m Rm R := fun R h h' => by
    have := sub_pos.2 (turning R h h'); have := hRp.trans_le h; unfold hh; positivity
  have posS : ∀ R, 2 * M ≤ R → 0 ≤ hh (fun _ => M) Rm R := fun R h => by
    have := hM0.trans_le h; unfold hh; positivity
  have nn : ∀ R, Rp ≤ R → 0 ≤ hh m Rm R := fun R h => by
    have := hRp.trans_le h; unfold hh; positivity
  have key : ∀ R, 2 * M ≤ R → R < Rm → hh (fun _ => M) Rm R ≤ hh m Rm R := by
    intro R h h'
    have hR0 := hM0.trans_le h
    have hD := sub_pos.2 (turning R (hRpM.trans h) h')
    have hw : 0 < 1 / R - 1 / Rm := sub_pos.2 (one_div_lt_one_div_of_lt hR0 h')
    have hDS : F (fun _ => M) Rm - F (fun _ => M) R = 2 * M * (1 / R - 1 / Rm) := by unfold F; ring
    have hmR : m R ≤ m Rm := mono ⟨hRpM.trans h, h'.le⟩ ⟨hlt.le, le_rfl⟩ h'.le
    have hDle : F m Rm - F m R ≤ 2 * m Rm * (1 / R - 1 / Rm) := by
      have : 2 * m R / R ≤ 2 * m Rm / R := by gcongr
      have e : 2 * m Rm * (1 / R - 1 / Rm) = 2 * m Rm / R - 2 * m Rm / Rm := by ring
      rw [e]; unfold F; linarith
    unfold hh
    gcongr ?_ / R
    apply sqrt_le_sqrt
    rw [hDS, div_le_div_iff₀ (by positivity) hD]
    calc F (fun _ => M) Rm * (F m Rm - F m R)
        ≤ F (fun _ => M) Rm * (2 * m Rm * (1 / R - 1 / Rm)) := by gcongr
      _ ≤ F m Rm * (2 * M * (1 / R - 1 / Rm)) := by
          have e : F m Rm * (2 * M * (1 / R - 1 / Rm)) - F (fun _ => M) Rm * (2 * m Rm * (1 / R - 1 / Rm))
              = 2 * (1 / R - 1 / Rm) * (M - m Rm) := by unfold F; ring
          have : 0 ≤ 2 * (1 / R - 1 / Rm) * (M - m Rm) := mul_nonneg (by linarith) (by linarith)
          linarith
  have hi : IntervalIntegrable (hh m Rm) volume Rp R0 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by change crit m Rp Rm R0 ≠ 0; rw [hc]; norm_num)
  have hiS : IntervalIntegrable (hh (fun _ => M) Rm) volume (2*M) S0 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero
      (by change crit (fun _ => M) (2*M) Rm S0 ≠ 0; rw [hcS]; norm_num)
  have hc' : ∫ R in Rp..R0, hh m Rm R = 1 := hc
  have hcS' : ∫ R in (2*M)..S0, hh (fun _ => M) Rm R = 1 := hcS
  have sub : ∀ {x y : ℝ}, Rp ≤ x → x ≤ y → y ≤ R0 → IntervalIntegrable (hh m Rm) volume x y :=
    fun a b c => hi.mono_set (by rw [uIcc_of_le b, uIcc_of_le h1.le]; exact Icc_subset_Icc a c)
  have subS : ∀ {x y : ℝ}, 2*M ≤ x → x ≤ y → y ≤ S0 → IntervalIntegrable (hh (fun _ => M) Rm) volume x y :=
    fun a b c => hiS.mono_set (by rw [uIcc_of_le b, uIcc_of_le h3.le]; exact Icc_subset_Icc a c)
  have hle : R0 ≤ S0 := by
    by_contra hcon
    push Not at hcon
    have a1 := sub hRpM (h3.le.trans hcon.le) le_rfl
    have b0 := sub le_rfl hRpM (h3.le.trans hcon.le)
    have b1 := sub hRpM h3.le hcon.le
    have b2 := sub (hRpM.trans h3.le) hcon.le le_rfl
    have e1 := intervalIntegral.integral_add_adjacent_intervals b0 (b1.trans b2)
    have e2 := intervalIntegral.integral_add_adjacent_intervals b1 b2
    have p0 : 0 ≤ ∫ R in Rp..(2*M), hh m Rm R :=
      intervalIntegral.integral_nonneg hRpM fun R hR => nn R hR.1
    have p1 : 0 < ∫ R in S0..R0, hh m Rm R :=
      intervalIntegral.intervalIntegral_pos_of_pos_on b2
        (fun R hR => pos R ((hRpM.trans h3.le).trans hR.1.le) (hR.2.trans_le h2)) hcon
    have p2 : ∫ R in (2*M)..S0, hh (fun _ => M) Rm R ≤ ∫ R in (2*M)..S0, hh m Rm R :=
      intervalIntegral.integral_mono_on h3.le hiS b1
        fun R hR => key R hR.1 (hR.2.trans_lt (hcon.trans_le h2))
    linarith
  refine ⟨hle, ?_⟩
  -- first moments
  have w1 : ∀ {x y : ℝ}, IntervalIntegrable (hh m Rm) volume x y →
      IntervalIntegrable (fun R => (R - R0) * hh m Rm R) volume x y :=
    fun h => h.continuousOn_mul (by fun_prop)
  have w2 : ∀ {x y : ℝ}, IntervalIntegrable (hh (fun _ => M) Rm) volume x y →
      IntervalIntegrable (fun R => (R - R0) * hh (fun _ => M) Rm R) volume x y :=
    fun h => h.continuousOn_mul (by fun_prop)
  have mom : ∫ R in Rp..R0, (R - R0) * hh m Rm R ≤ ∫ R in (2*M)..S0, (R - R0) * hh (fun _ => M) Rm R := by
    rcases le_total R0 (2*M) with h | h
    · have a1 : ∫ R in Rp..R0, (R - R0) * hh m Rm R ≤ 0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_nonneg h1.le fun R hR => by
          have := mul_nonneg (sub_nonneg.2 hR.2) (nn R hR.1); linarith
      have a2 : 0 ≤ ∫ R in (2*M)..S0, (R - R0) * hh (fun _ => M) Rm R :=
        intervalIntegral.integral_nonneg h3.le fun R hR =>
          mul_nonneg (sub_nonneg.2 (h.trans hR.1)) (posS R hR.1)
      linarith
    · have e1 := intervalIntegral.integral_add_adjacent_intervals (w1 (sub le_rfl hRpM h)) (w1 (sub hRpM h le_rfl))
      have e2 := intervalIntegral.integral_add_adjacent_intervals (w2 (subS le_rfl h hle)) (w2 (subS h hle le_rfl))
      have a1 : ∫ R in Rp..(2*M), (R - R0) * hh m Rm R ≤ 0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_nonneg hRpM fun R hR => by
          have := mul_nonneg (sub_nonneg.2 (hR.2.trans h)) (nn R hR.1); linarith
      have a2 : 0 ≤ ∫ R in R0..S0, (R - R0) * hh (fun _ => M) Rm R :=
        intervalIntegral.integral_nonneg hle fun R hR =>
          mul_nonneg (sub_nonneg.2 hR.1) (posS R (h.trans hR.1))
      have a3 : ∫ R in (2*M)..R0, (R - R0) * hh m Rm R ≤ ∫ R in (2*M)..R0, (R - R0) * hh (fun _ => M) Rm R := by
        refine intervalIntegral.integral_mono_on h (w1 (sub hRpM h le_rfl)) (w2 (subS le_rfl h hle)) ?_
        intro R hR
        rcases eq_or_lt_of_le hR.2 with h5 | h5
        · simp [h5]
        · exact mul_le_mul_of_nonpos_left (key R hR.1 (h5.trans_le h2)) (by linarith)
      linarith
  have v1 : ∫ R in Rp..R0, R * hh m Rm R = (∫ R in Rp..R0, (R - R0) * hh m Rm R) + R0 := by
    have := intervalIntegral.integral_add (w1 hi) (hi.const_mul R0)
    rw [intervalIntegral.integral_const_mul, hc', mul_one] at this
    rw [← this]; congr 1; ext R; ring
  have v2 : ∫ R in (2*M)..S0, R * hh (fun _ => M) Rm R
      = (∫ R in (2*M)..S0, (R - R0) * hh (fun _ => M) Rm R) + R0 := by
    have := intervalIntegral.integral_add (w2 hiS) (hiS.const_mul R0)
    rw [intervalIntegral.integral_const_mul, hcS', mul_one] at this
    rw [← this]; congr 1; ext R; ring
  have p : 0 ≤ ∫ R in (2*M)..S0, R * hh (fun _ => M) Rm R :=
    intervalIntegral.integral_nonneg h3.le fun R hR => mul_nonneg (hM0.le.trans hR.1) (posS R hR.1)
  rw [dT_eq hRp h1.le hFm, dT_eq hM0 h3.le hFS]
  calc 1 / √(F m Rm) * ∫ R in Rp..R0, R * hh m Rm R
      ≤ 1 / √(F m Rm) * ∫ R in (2*M)..S0, R * hh (fun _ => M) Rm R := by
        gcongr; linarith
    _ ≤ _ := by gcongr
end comparison
end HorizonTime
#print axioms HorizonTime.formation_time_unbounded
#print axioms HorizonTime.conjecture_90_false
#print axioms HorizonTime.same_radius_bound
#print axioms HorizonTime.schwarzschild
