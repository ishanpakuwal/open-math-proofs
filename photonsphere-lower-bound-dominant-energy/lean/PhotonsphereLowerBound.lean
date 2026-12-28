import Mathlib

/-!
# The photon sphere of a black hole can lie below 3/2 horizon radii

AI-assisted proof (Claude).

Lü and Lyu (arXiv:1911.02019, eq. (1.3)) proposed `r_ph ≥ (3/2) r_H`; Hod (arXiv:2012.03962)
proved it for black holes obeying the dominant energy condition and `T ≤ 0` under the extra
assumption that `|r³ p|` decreases. We give a black hole obeying all of Hod's conditions
everywhere outside the horizon whose only photon sphere lies at `1.33 r_H`.
-/

open Set Real Filter Topology
open scoped ContDiff
namespace PhotonLB

def trace (ρ p pT : ℝ → ℝ) (r : ℝ) : ℝ := -ρ r + p r + 2 * pT r
noncomputable def mass (μ : ℝ → ℝ) (r : ℝ) : ℝ := r * (1 - μ r) / 2

noncomputable def D (r : ℝ) : ℝ := r ^ 2 + 3 * r + 4
noncomputable def m (r : ℝ) : ℝ := 7 / 2 - 12 * (r + 1) / D r
noncomputable def μ (r : ℝ) : ℝ := 1 - 2 * m r / r
noncomputable def ρ (r : ℝ) : ℝ := 3 * (r ^ 2 + 2 * r - 1) / (π * r ^ 2 * D r ^ 2)
noncomputable def p (r : ℝ) : ℝ := -ρ r
noncomputable def pT (r : ℝ) : ℝ := 3 * (r ^ 3 + 3 * r ^ 2 - 3 * r - 7) / (π * r * D r ^ 3)
def Q (r : ℝ) : ℝ := 2 * r ^ 5 - 9 * r ^ 4 + 4 * r ^ 3 + 27 * r ^ 2 + 8 * r - 48

lemma D_pos (r : ℝ) : 0 < D r := by unfold D; nlinarith [sq_nonneg (r + 3/2)]

lemma μ_eq {r : ℝ} (hr : r ≠ 0) : μ r = (r - 1) * (r ^ 2 - 3 * r + 4) / (r * D r) := by
  have := (D_pos r).ne'
  unfold μ m; field_simp; unfold D; ring

lemma m_hd (r : ℝ) : HasDerivAt m (12 * (r ^ 2 + 2 * r - 1) / D r ^ 2) r := by
  have hD : HasDerivAt D (2 * r + 3) r := by
    unfold D; have := ((hasDerivAt_pow 2 r).add ((hasDerivAt_id r).const_mul 3)).add_const 4
    convert this using 1; simp; ring
  have h := ((((hasDerivAt_id r).add_const 1).const_mul 12).div hD (D_pos r).ne').const_sub (7/2)
  convert h using 1
  · ext x; simp [m, mul_div_assoc]
  · have := (D_pos r).ne'; simp only [id]; field_simp; unfold D; ring


lemma D_hd (r : ℝ) : HasDerivAt D (2 * r + 3) r := by
  unfold D; have := ((hasDerivAt_pow 2 r).add ((hasDerivAt_id r).const_mul 3)).add_const 4
  convert this using 1; simp; ring

lemma μ_hd {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt μ (-2 * (12 * (r ^ 2 + 2 * r - 1) / D r ^ 2) / r + 2 * m r / r ^ 2) r := by
  have h := ((m_hd r).const_mul 2).div (hasDerivAt_id r) hr
  have h2 := h.const_sub 1
  convert h2 using 1
  · ext x; simp [μ]
  · simp only [id]; field_simp; ring

lemma ρ_hd {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt ρ (-(2 * ρ r + 2 * pT r) / r) r := by
  have hD := D_hd r
  have hn : HasDerivAt (fun x => 3 * (x ^ 2 + 2 * x - 1)) (3 * (2 * r + 2)) r := by
    have := ((((hasDerivAt_pow 2 r).add ((hasDerivAt_id r).const_mul 2)).sub_const 1).const_mul 3)
    convert this using 1; simp; ring
  have hd : HasDerivAt (fun x => π * x ^ 2 * D x ^ 2)
      (π * (2 * r) * D r ^ 2 + π * r ^ 2 * (2 * D r * (2 * r + 3))) r := by
    have := (((hasDerivAt_pow 2 r).const_mul π).mul (hD.pow 2))
    convert this using 1; simp
  have hne : π * r ^ 2 * D r ^ 2 ≠ 0 := by
    have := (D_pos r).ne'; have := Real.pi_pos.ne'; positivity
  have h := hn.div hd hne
  convert h using 1
  · funext x; simp [ρ]
  have := (D_pos r).ne'; have := Real.pi_pos.ne'
  simp only [ρ, pT]; field_simp; unfold D; ring

lemma num1_pos {r : ℝ} (hr : 1 ≤ r) : 0 < r ^ 2 + 2 * r - 1 := by nlinarith
lemma num2_pos {r : ℝ} (hr : 1 ≤ r) : 0 < r ^ 3 + 6 * r ^ 2 + 6 * r - 2 := by nlinarith [mul_pos (by linarith : (0:ℝ) < r) (by linarith : (0:ℝ) < r)]
lemma num3_pos {r : ℝ} (hr : 1 ≤ r) : 0 < r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 - r - 2 := by
  have h1 : 1 ≤ r ^ 2 := by nlinarith
  have h2 : 1 ≤ r ^ 3 := by nlinarith
  have h3 : 1 ≤ r ^ 4 := by nlinarith
  nlinarith

lemma ρ_sub_pT {r : ℝ} (hr : r ≠ 0) :
    ρ r - pT r = 6 * (r ^ 3 + 6 * r ^ 2 + 6 * r - 2) / (π * r ^ 2 * D r ^ 3) := by
  have := (D_pos r).ne'; have := Real.pi_pos.ne'
  simp only [ρ, pT]; field_simp; unfold D; ring

lemma ρ_add_pT {r : ℝ} (hr : r ≠ 0) :
    ρ r + pT r = 6 * (r ^ 4 + 4 * r ^ 3 + 3 * r ^ 2 - r - 2) / (π * r ^ 2 * D r ^ 3) := by
  have := (D_pos r).ne'; have := Real.pi_pos.ne'
  simp only [ρ, pT]; field_simp; unfold D; ring

lemma ρ_pos {r : ℝ} (hr : 1 ≤ r) : 0 < ρ r := by
  have := D_pos r; have := num1_pos hr; unfold ρ; positivity

lemma pT_abs {r : ℝ} (hr : 1 ≤ r) : |pT r| ≤ ρ r := by
  have h0 : r ≠ 0 := by positivity
  have hD := D_pos r
  have a := ρ_sub_pT h0; have b := ρ_add_pT h0
  have a' : 0 ≤ ρ r - pT r := by rw [a]; have := num2_pos hr; positivity
  have b' : 0 ≤ ρ r + pT r := by rw [b]; have := num3_pos hr; positivity
  rw [abs_le]; constructor <;> linarith

lemma trace_eq (r : ℝ) :
    trace ρ p pT r = -2 * (ρ r - pT r) := by unfold trace p; ring

lemma trace_nonpos {r : ℝ} (hr : 1 ≤ r) : trace ρ p pT r ≤ 0 := by
  have h0 : r ≠ 0 := by positivity
  rw [trace_eq r, ρ_sub_pT h0]
  have := D_pos r; have := num2_pos hr
  have : 0 ≤ 6 * (r ^ 3 + 6 * r ^ 2 + 6 * r - 2) / (π * r ^ 2 * D r ^ 3) := by positivity
  linarith


lemma D_ne (x : ℝ) : x ^ 2 + 3 * x + 4 ≠ 0 := (D_pos x).ne'

lemma m_smooth : ContDiff ℝ ∞ m := by
  unfold m D
  exact contDiff_const.sub ((by fun_prop : ContDiff ℝ ∞ fun x : ℝ => 12 * (x + 1)).div
    (by fun_prop) D_ne)

lemma μ_smooth : ContDiffOn ℝ ∞ μ (Ioi 0) := by
  unfold μ
  have h : ContDiffOn ℝ ∞ (fun r => 2 * m r) (Ioi 0) := (contDiff_const.mul m_smooth).contDiffOn
  exact contDiffOn_const.sub (h.div contDiffOn_id (fun x hx => (ne_of_gt (mem_Ioi.mp hx))))

lemma ρ_smooth : ContDiffOn ℝ ∞ ρ (Ioi 0) := by
  unfold ρ D
  refine ContDiffOn.div (by fun_prop) (by fun_prop) (fun x hx => ?_)
  have := Real.pi_pos; have := D_pos x; unfold D at this; have := mem_Ioi.mp hx; positivity

lemma pT_smooth : ContDiffOn ℝ ∞ pT (Ioi 0) := by
  unfold pT D
  refine ContDiffOn.div (by fun_prop) (by fun_prop) (fun x hx => ?_)
  have := Real.pi_pos; have := D_pos x; unfold D at this; have := mem_Ioi.mp hx; positivity

lemma Q_hd (x : ℝ) : HasDerivAt Q (10 * x ^ 4 - 36 * x ^ 3 + 12 * x ^ 2 + 54 * x + 8) x := by
  unfold Q
  have := (((((((hasDerivAt_pow 5 x).const_mul 2).sub ((hasDerivAt_pow 4 x).const_mul 9)).add
    ((hasDerivAt_pow 3 x).const_mul 4)).add ((hasDerivAt_pow 2 x).const_mul 27)).add
    ((hasDerivAt_id x).const_mul 8)).sub_const 48)
  convert this using 1
  · funext y; simp
  · simp; ring

lemma Q_cont : Continuous Q := by unfold Q; fun_prop

lemma Q_strictMono : StrictMonoOn Q (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) Q_cont.continuousOn (fun x hx => ?_)
  rw [interior_Ici] at hx
  rw [(Q_hd x).deriv]
  have ht : 0 < x - 1 := sub_pos.mpr hx
  set t := x - 1 with ht'
  have hx' : x = t + 1 := by rw [ht']; ring
  rw [hx']
  nlinarith [sq_nonneg (t ^ 2 - 9/5), pow_pos ht 3]

lemma Q_root : ∃ r0, 133/100 < r0 ∧ r0 < 134/100 ∧ Q r0 = 0 := by
  have h1 : Q (133/100) < 0 := by norm_num [Q]
  have h2 : 0 < Q (134/100) := by norm_num [Q]
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo (by norm_num : (133/100:ℝ) ≤ 134/100)
    Q_cont.continuousOn ⟨h1, h2⟩
  exact ⟨c, hc.1, hc.2, hc0⟩


lemma photon_hd {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => μ x / x ^ 2) (-Q r / (r ^ 4 * D r ^ 2)) r := by
  have h0 := hr.ne'
  have h := (μ_hd h0).div (hasDerivAt_pow 2 r) (by positivity)
  convert h using 1
  have := (D_pos r).ne'
  simp only [μ, m, Q]; field_simp; unfold D; ring

lemma photon_iff {r : ℝ} (hr : 0 < r) :
    deriv (fun x => exp (-2 * (fun _ : ℝ => (0:ℝ)) x) * μ x / x ^ 2) r = 0 ↔ Q r = 0 := by
  have : (fun x => exp (-2 * (fun _ : ℝ => (0:ℝ)) x) * μ x / x ^ 2) = fun x => μ x / x ^ 2 := by
    funext x; simp
  rw [this, (photon_hd hr).deriv]
  have := D_pos r
  constructor
  · intro h; rcases div_eq_zero_iff.mp h with h | h
    · linarith
    · exfalso; have : 0 < r ^ 4 * D r ^ 2 := by positivity
      linarith
  · intro h; rw [h]; simp

lemma m_tendsto : Tendsto m atTop (𝓝 (7/2)) := by
  have h : Tendsto (fun r => 12 * (r + 1) / D r) atTop (𝓝 0) := by
    have hb : Tendsto (fun r : ℝ => 24 * r⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 24
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have := D_pos r; have : 0 < r + 1 := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have hD := D_pos r; have h0 : 0 < r := by linarith
      rw [div_le_iff₀ hD]
      have e : 24 * r⁻¹ * D r = 24 * D r / r := by field_simp
      rw [e, le_div_iff₀ h0]
      unfold D; nlinarith
  have := h.const_sub (7/2)
  simp only [sub_zero] at this
  exact this.congr (fun r => by simp [m])

lemma mass_eq {r : ℝ} (hr : r ≠ 0) : mass μ r = m r := by
  unfold mass μ; field_simp; ring

lemma μ_tendsto : Tendsto μ atTop (𝓝 1) := by
  have h : Tendsto (fun r => 2 * m r * r⁻¹) atTop (𝓝 (2 * (7/2) * 0)) :=
    (m_tendsto.const_mul 2).mul tendsto_inv_atTop_zero
  have := h.const_sub 1
  simp only [mul_zero, sub_zero] at this
  refine this.congr (fun r => ?_)
  simp [μ, div_eq_mul_inv]

/-- A static, spherically symmetric, asymptotically flat black hole
`ds² = -e^{-2δ} μ dt² + μ⁻¹ dr² + r² dΩ²` (Hod, arXiv:2012.03962, eq. (3)) with outer horizon `rH`
and total mass `M`, satisfying the Einstein equations (4)-(5), energy-momentum conservation,
the horizon conditions (6)-(9), the dominant energy condition (10) and the trace condition (11)
everywhere outside the horizon. -/
structure HodBlackHole (μ δ ρ p pT : ℝ → ℝ) (rH M : ℝ) : Prop where
  rH_pos : 0 < rH
  smooth_μ : ContDiffOn ℝ ∞ μ (Ioi 0)
  smooth_δ : ContDiffOn ℝ ∞ δ (Ioi 0)
  smooth_ρ : ContDiffOn ℝ ∞ ρ (Ioi 0)
  smooth_p : ContDiffOn ℝ ∞ p (Ioi 0)
  smooth_pT : ContDiffOn ℝ ∞ pT (Ioi 0)
  horizon : μ rH = 0
  horizon_slope : 0 < deriv μ rH
  outside : ∀ r, rH < r → 0 < μ r
  einstein_μ : ∀ r, rH ≤ r → HasDerivAt μ (-8 * π * r * ρ r + (1 - μ r) / r) r
  einstein_δ : ∀ r, rH < r → HasDerivAt δ (-4 * π * r * (ρ r + p r) / μ r) r
  conservation : ∀ r, rH < r → HasDerivAt p (1 / (2 * μ r * r) *
    ((3 * μ r - 1 - 8 * π * r ^ 2 * p r) * (ρ r + p r)
      + 2 * μ r * trace ρ p pT r - 8 * μ r * p r)) r
  flat_μ : Tendsto μ atTop (𝓝 1)
  flat_δ : Tendsto δ atTop (𝓝 0)
  total_mass : Tendsto (mass μ) atTop (𝓝 M)
  horizon_pressure : p rH = -ρ rH
  horizon_bound : -8 * π * rH ^ 2 * p rH ≤ 1
  density_pos : ∀ r, rH ≤ r → 0 < ρ r
  radial_pressure : ∀ r, rH ≤ r → |p r| ≤ ρ r
  tangential_pressure : ∀ r, rH ≤ r → |pT r| ≤ ρ r
  trace_nonpos : ∀ r, rH ≤ r → trace ρ p pT r ≤ 0

/-- Null circular orbits: critical points of `e^{-2δ} μ / r²` outside the horizon. -/
def IsPhotonsphere (μ δ : ℝ → ℝ) (rH r : ℝ) : Prop :=
  rH < r ∧ deriv (fun x => exp (-2 * δ x) * μ x / x ^ 2) r = 0

lemma μ_one : μ 1 = 0 := by rw [μ_eq one_ne_zero]; norm_num

lemma μ_pos {r : ℝ} (hr : 1 < r) : 0 < μ r := by
  rw [μ_eq (by positivity)]
  have := D_pos r; have : 0 < r - 1 := by linarith
  have : 0 < r ^ 2 - 3 * r + 4 := by nlinarith [sq_nonneg (r - 3/2)]
  have : 0 < r := by linarith
  positivity

theorem example_is_black_hole :
    HodBlackHole μ (fun _ => 0) ρ p pT 1 (7/2) where
  rH_pos := one_pos
  smooth_μ := μ_smooth
  smooth_δ := contDiffOn_const
  smooth_ρ := ρ_smooth
  smooth_p := ρ_smooth.neg
  smooth_pT := pT_smooth
  horizon := μ_one
  horizon_slope := by
    rw [(μ_hd one_ne_zero).deriv]; norm_num [m, D]
  outside := fun r hr => μ_pos hr
  einstein_μ := fun r hr => by
    have h0 : r ≠ 0 := by positivity
    convert μ_hd h0 using 1
    have := (D_pos r).ne'; have := Real.pi_pos.ne'
    unfold ρ μ; field_simp; ring
  einstein_δ := fun r hr => by
    simp only [p, add_neg_cancel, mul_zero, zero_div]; exact hasDerivAt_const _ _
  conservation := fun r hr => by
    have h0 : r ≠ 0 := by positivity
    have hm := (μ_pos hr).ne'
    show HasDerivAt (fun x => -ρ x) _ r
    convert (ρ_hd h0).neg using 1
    simp only [p, trace]; field_simp; ring
  flat_μ := μ_tendsto
  flat_δ := tendsto_const_nhds
  total_mass := m_tendsto.congr' (by
    filter_upwards [eventually_ne_atTop 0] with r hr using (mass_eq hr).symm)
  horizon_pressure := rfl
  horizon_bound := by
    have := Real.pi_pos.ne'
    have e : -8 * π * 1 ^ 2 * p 1 = 3 / 4 := by
      simp only [p, ρ, D]; field_simp; norm_num
    rw [e]; norm_num
  density_pos := fun r hr => ρ_pos hr
  radial_pressure := fun r hr => by simp [p, abs_of_pos (ρ_pos hr)]
  tangential_pressure := fun r hr => pT_abs hr
  trace_nonpos := fun r hr => trace_nonpos hr

/-- **Main theorem.** There is a black hole satisfying all assumptions of Hod (arXiv:2012.03962),
in particular the dominant energy condition and `T ≤ 0` everywhere outside the horizon,
with exactly one photon sphere, of radius `r₀ < 1.34 rH < (3/2) rH`. So the lower bound
`r_ph ≥ (3/2) r_H` conjectured by Lü and Lyu (arXiv:1911.02019, eq. (1.3)) fails in this class,
and Hod's extra monotonicity assumption on `|r³ p|` cannot be dropped. -/
theorem photonsphere_lower_bound_fails :
    ∃ (μ δ ρ p pT : ℝ → ℝ) (M : ℝ), HodBlackHole μ δ ρ p pT 1 M ∧
      ∃ r₀, 133/100 < r₀ ∧ r₀ < 134/100 ∧ ∀ r, IsPhotonsphere μ δ 1 r ↔ r = r₀ := by
  obtain ⟨r₀, h1, h2, h3⟩ := Q_root
  refine ⟨μ, fun _ => 0, ρ, p, pT, 7/2, example_is_black_hole, r₀, h1, h2, fun r => ?_⟩
  constructor
  · rintro ⟨hr, hd⟩
    have hQ := (photon_iff (by linarith)).mp hd
    exact Q_strictMono.injOn (mem_Ici.mpr hr.le) (mem_Ici.mpr (by linarith)) (hQ.trans h3.symm)
  · rintro rfl
    exact ⟨by linarith, (photon_iff (by linarith)).mpr h3⟩

theorem not_three_halves :
    ¬ ∀ (μ δ ρ p pT : ℝ → ℝ) (rH M : ℝ), HodBlackHole μ δ ρ p pT rH M →
      ∀ r, IsPhotonsphere μ δ rH r → 3 / 2 * rH ≤ r := by
  intro h
  obtain ⟨μ, δ, ρ, p, pT, M, hb, r₀, -, h2, h3⟩ := photonsphere_lower_bound_fails
  have := h μ δ ρ p pT 1 M hb r₀ ((h3 r₀).mpr rfl)
  linarith

end PhotonLB
