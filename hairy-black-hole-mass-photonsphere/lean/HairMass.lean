import Mathlib

/-!
# Hair of black holes below the photonsphere

AI-assisted proof (Claude).
Counterexamples to the conjecture (31) of S. Hod, arXiv:1112.3286 (PRD 84, 124030, 2011).
-/

open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace HairMass

/-! ## Definitions, following Hod, arXiv:1112.3286 (`G = c = 1`) -/

/-- Trace of the energy-momentum tensor, `T = -ρ + p + 2 p_T`. -/
def trace (ρ p pT : ℝ → ℝ) (r : ℝ) : ℝ := -ρ r + p r + 2 * pT r

/-- The mass inside radius `r`, from `μ = 1 - 2 m(r)/r`. -/
noncomputable def mass (μ : ℝ → ℝ) (r : ℝ) : ℝ := r * (1 - μ r) / 2

/-- A static, spherically symmetric, asymptotically flat hairy black hole
`ds² = -e^{-2δ} μ dt² + μ⁻¹ dr² + r² dΩ²` with horizon radius `rH` and total mass `M`,
satisfying the Einstein equations and all assumptions made in the paper. -/
structure HairyBlackHole (μ δ ρ p pT : ℝ → ℝ) (rH M : ℝ) : Prop where
  rH_pos : 0 < rH
  /-- everything is smooth up to and across the horizon -/
  smooth_μ : ContDiffOn ℝ ∞ μ (Ioi 0)
  smooth_δ : ContDiffOn ℝ ∞ δ (Ioi 0)
  smooth_ρ : ContDiffOn ℝ ∞ ρ (Ioi 0)
  smooth_p : ContDiffOn ℝ ∞ p (Ioi 0)
  smooth_pT : ContDiffOn ℝ ∞ pT (Ioi 0)
  /-- `rH` is a non-degenerate horizon and `μ > 0` outside, eq. (3) -/
  horizon : μ rH = 0
  nonextremal : 0 < deriv μ rH
  outside : ∀ r, rH < r → 0 < μ r
  /-- Einstein equation (4) -/
  einstein_μ : ∀ r, rH ≤ r → HasDerivAt μ (-8 * π * r * ρ r + (1 - μ r) / r) r
  /-- Einstein equation (5) -/
  einstein_δ : ∀ r, rH < r → HasDerivAt δ (-4 * π * r * (ρ r + p r) / μ r) r
  /-- energy-momentum conservation, eq. (8) -/
  conservation : ∀ r, rH < r → HasDerivAt p (1 / (2 * μ r * r) *
    ((3 * μ r - 1 - 8 * π * r ^ 2 * p r) * (ρ r + p r)
      + 2 * μ r * trace ρ p pT r - 8 * μ r * p r)) r
  /-- asymptotic flatness, eq. (2), and total mass -/
  flat_μ : Tendsto μ atTop (𝓝 1)
  flat_δ : Tendsto δ atTop (𝓝 0)
  total_mass : Tendsto (mass μ) atTop (𝓝 M)
  /-- the hair is present everywhere outside the horizon, with positive energy density -/
  density_pos : ∀ r, rH ≤ r → 0 < ρ r
  /-- the energy density bounds the pressures, condition (1) -/
  radial_pressure : ∀ r, rH ≤ r → |p r| ≤ ρ r
  tangential_pressure : ∀ r, rH ≤ r → |pT r| ≤ ρ r
  /-- non-positive trace, condition (2), eq. (11) -/
  trace_nonpos : ∀ r, rH ≤ r → trace ρ p pT r ≤ 0
  /-- the density decays faster than `r⁻⁴`, condition (3) -/
  decay : Tendsto (fun r => r ^ 4 * ρ r) atTop (𝓝 0)
  /-- regularity at the horizon, eq. (13) -/
  horizon_pressure : p rH = -ρ rH
  horizon_density : ρ rH < 1 / (8 * π * rH ^ 2)
  /-- `P = r⁴ p` is strictly decreasing at the horizon, eq. (14) -/
  horizon_slope : deriv (fun r => r ^ 4 * p r) rH < 0

/-- Null circular orbits: critical points of `e^{-2δ} μ / r²` outside the horizon
(equivalent to eq. (23), `r = 2 e^{-2δ} μ / (e^{-2δ} μ)'`). -/
def IsPhotonsphere (μ δ : ℝ → ℝ) (rH r : ℝ) : Prop :=
  rH < r ∧ deriv (fun x => exp (-2 * δ x) * μ x / x ^ 2) r = 0

/-! ## The family of examples -/

/-- smooth step from `0` (for `r ≤ 3 - D`) to `1` (for `r ≥ 3`) -/
noncomputable def s (D r : ℝ) : ℝ := smoothTransition ((r - 3) / D + 1)

noncomputable def q (D r : ℝ) : ℝ := s D r * (600 / r ^ 3) + (1 - s D r) / (2 * r)
noncomputable def I (D r : ℝ) : ℝ := ∫ t in (2:ℝ)..r, q D t
/-- mass function -/
noncomputable def m (D r : ℝ) : ℝ := 1 + D * s D r + D ^ 2 * I D r
/-- `4 π r² ρ` -/
noncomputable def u (D r : ℝ) : ℝ := D * deriv (s D) r + D ^ 2 * q D r
/-- `- 4 π r⁴ p` -/
noncomputable def h (D r : ℝ) : ℝ := D ^ 2 * (s D r * (150 * r / (r ^ 2 + 16)) + (1 - s D r) * (r / 2))
noncomputable def h' (D r : ℝ) : ℝ :=
  D ^ 2 * (deriv (s D) r * (150 * r / (r ^ 2 + 16) - r / 2)
    + s D r * (150 * (16 - r ^ 2) / (r ^ 2 + 16) ^ 2) + (1 - s D r) / 2)
noncomputable def j (r : ℝ) : ℝ := 600 / r ^ 3 - 150 / (r * (r ^ 2 + 16))
/-- `4 π r² (ρ + p)` -/
noncomputable def g (D r : ℝ) : ℝ := D * deriv (s D) r + D ^ 2 * (s D r * j r)
noncomputable def mu (D r : ℝ) : ℝ := 1 - 2 * m D r / r
noncomputable def N (D r : ℝ) : ℝ := 3 * mu D r - 1 + 2 * h D r / r ^ 2
/-- `4 π r² T` -/
noncomputable def tr (D r : ℝ) : ℝ := -(h' D r / r + N D r * (g D r / mu D r) / 2)
noncomputable def rho (D r : ℝ) : ℝ := u D r / (4 * π * r ^ 2)
noncomputable def pr (D r : ℝ) : ℝ := -h D r / (4 * π * r ^ 4)
noncomputable def pt (D r : ℝ) : ℝ := (tr D r + u D r + h D r / r ^ 2) / (8 * π * r ^ 2)
noncomputable def del0 (D r : ℝ) : ℝ := ∫ t in (2:ℝ)..r, -(g D t / mu D t) / t

section
variable {D : ℝ}

/-! ### The step -/
lemma s_smooth : ContDiff ℝ ∞ (s D) := by
  have : ContDiff ℝ ∞ (fun r : ℝ => (r - 3) / D + 1) := by fun_prop
  exact (smoothTransition.contDiff (n := ⊤)).comp this
lemma s_nonneg (r : ℝ) : 0 ≤ s D r := smoothTransition.nonneg _
lemma s_le (r : ℝ) : s D r ≤ 1 := smoothTransition.le_one _
lemma s_mono (hD : 0 < D) : Monotone (s D) := by
  intro x y hxy
  apply smoothTransition.monotone
  gcongr
lemma ds_smooth : ContDiff ℝ ∞ (deriv (s D)) :=
  (contDiff_infty_iff_deriv.1 s_smooth).2
lemma ds_nonneg (hD : 0 < D) (r : ℝ) : 0 ≤ deriv (s D) r := (s_mono hD).deriv_nonneg
lemma s_hd (r : ℝ) : HasDerivAt (s D) (deriv (s D) r) r :=
  ((contDiff_infty_iff_deriv.1 s_smooth).1 r).hasDerivAt
lemma s_zero (hD : 0 < D) {r : ℝ} (hr : r ≤ 3 - D) : s D r = 0 := by
  apply smoothTransition.zero_of_nonpos
  have : (r - 3) / D ≤ -1 := by rw [div_le_iff₀ hD]; linarith
  linarith
lemma s_one (hD : 0 < D) {r : ℝ} (hr : 3 ≤ r) : s D r = 1 := by
  apply smoothTransition.one_of_one_le
  have : 0 ≤ (r - 3) / D := div_nonneg (by linarith) hD.le
  linarith
lemma s_half (hD : 0 < D) {r : ℝ} (hr : 3 - D / 2 ≤ r) : 1 / 2 ≤ s D r := by
  have hx : 1 / 2 ≤ (r - 3) / D + 1 := by
    have : -(1/2) ≤ (r - 3) / D := by rw [le_div_iff₀ hD]; linarith
    linarith
  unfold s
  set x := (r - 3) / D + 1
  have h1 : expNegInvGlue (1 - x) ≤ expNegInvGlue x := expNegInvGlue.monotone (by linarith)
  unfold smoothTransition
  rw [div_le_div_iff₀ (by norm_num) (smoothTransition.pos_denom x)]
  linarith
lemma ds_zero_left (hD : 0 < D) {r : ℝ} (hr : r ≤ 3 - D) : deriv (s D) r = 0 := by
  have hmin : IsLocalMin (s D) r := by
    apply Eventually.of_forall; intro y; rw [s_zero hD hr]; exact s_nonneg y
  exact hmin.deriv_eq_zero
lemma ds_zero_right (hD : 0 < D) {r : ℝ} (hr : 3 ≤ r) : deriv (s D) r = 0 := by
  have hmax : IsLocalMax (s D) r := by
    apply Eventually.of_forall; intro y; rw [s_one hD hr]; exact s_le y
  exact hmax.deriv_eq_zero

/-! ### The integral part of the mass -/
lemma q_smooth : ContDiffOn ℝ ∞ (q D) (Ioi 0) := by
  have h1 : ContDiffOn ℝ ∞ (s D) (Ioi 0) := s_smooth.contDiffOn
  have hid : ContDiffOn ℝ ∞ (fun x : ℝ => x) (Ioi 0) := contDiffOn_id
  unfold q
  exact (h1.mul (contDiffOn_const.div (hid.pow 3) fun x hx => pow_ne_zero _ (ne_of_gt hx))).add
    ((contDiffOn_const.sub h1).div (contDiffOn_const.mul hid) fun x hx => mul_ne_zero two_ne_zero (ne_of_gt hx))

lemma prim {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    (∀ r, 0 < r → HasDerivAt (fun x => ∫ t in (2:ℝ)..x, f t) (f r) r) ∧
    ContDiffOn ℝ ∞ (fun x => ∫ t in (2:ℝ)..x, f t) (Ioi 0) := by
  have key : ∀ r, 0 < r → HasDerivAt (fun x => ∫ t in (2:ℝ)..x, f t) (f r) r := by
    intro r hr
    have hc := hf.continuousOn
    have hsub : uIcc (2:ℝ) r ⊆ Ioi 0 := by
      intro x hx; exact lt_of_lt_of_le (lt_min two_pos hr) hx.1
    refine intervalIntegral.integral_hasDerivAt_right ((hc.mono hsub).intervalIntegrable) ?_
      (hc.continuousAt (Ioi_mem_nhds hr))
    exact hc.stronglyMeasurableAtFilter isOpen_Ioi r hr
  refine ⟨key, ?_⟩
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r hr => (key r hr).differentiableAt.differentiableWithinAt, ?_⟩
  exact hf.congr fun r hr => (key r hr).deriv

lemma I_hd {r : ℝ} (hr : 0 < r) : HasDerivAt (I D) (q D r) r := (prim q_smooth).1 r hr
lemma I_smooth : ContDiffOn ℝ ∞ (I D) (Ioi 0) := (prim q_smooth).2

lemma q_pos {r : ℝ} (hr : 0 < r) : 0 < q D r := by
  have h0 := s_nonneg (D := D) r
  have h1 := s_le (D := D) r
  unfold q
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; simp; positivity
  · have := div_nonneg (sub_nonneg.2 h1) (mul_pos two_pos hr).le
    have : 0 < s D r * (600 / r ^ 3) := by positivity
    linarith

lemma I_mono : MonotoneOn (I D) (Ici 2) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
  · exact fun x hx => (I_hd (two_pos.trans_le hx)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun x hx => (I_hd (two_pos.trans hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun x hx => by rw [(I_hd (two_pos.trans hx)).deriv]; exact (q_pos (two_pos.trans hx)).le
lemma I_two : I D 2 = 0 := by simp [I]
lemma I_nonneg {r : ℝ} (hr : 2 ≤ r) : 0 ≤ I D r := by
  rw [← I_two (D := D)]; exact I_mono (mem_Ici.2 le_rfl) hr hr

/-- comparison with an explicit primitive -/
lemma I_le_of {G G' : ℝ → ℝ} {b : ℝ} (hb : 2 ≤ b)
    (hG : ∀ r ∈ Icc 2 b, HasDerivAt G (G' r) r) (hq : ∀ r ∈ Icc 2 b, q D r ≤ G' r) (h2 : 0 ≤ G 2) :
    I D b ≤ G b := by
  have : MonotoneOn (fun r => G r - I D r) (Icc 2 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 2 b)
    · exact fun x hx => ((hG x hx).sub (I_hd (two_pos.trans_le hx.1))).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx => ((hG x (Ioo_subset_Icc_self hx)).sub
        (I_hd (two_pos.trans hx.1))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      have := ((hG x (Ioo_subset_Icc_self hx)).sub (I_hd (D := D) (two_pos.trans hx.1))).deriv
      change 0 ≤ deriv (G - I D) x
      rw [this]; linarith [hq x (Ioo_subset_Icc_self hx)]
  have := this (left_mem_Icc.2 hb) (right_mem_Icc.2 hb) hb
  simp only [I_two] at this
  linarith

lemma I_le (hD : 0 < D) {r : ℝ} (hr : 2 ≤ r) : I D r ≤ 76 := by
  have : I D r ≤ 300 * (1/4 - 1/r^2) + 3/2 * (1/2 - 1/r) := by
    apply I_le_of (G := fun r => 300 * (1/4 - 1/r^2) + 3/2 * (1/2 - 1/r))
      (G' := fun r => 600 / r^3 + 3/2 * (1 / r^2)) hr
    · intro x hx
      have hx0 : x ≠ 0 := (two_pos.trans_le hx.1).ne'
      have h1 : HasDerivAt (fun r : ℝ => 1 / r ^ 2) (-(2 / x ^ 3)) x := by
        have := ((hasDerivAt_id x).pow 2).fun_inv (pow_ne_zero 2 hx0)
        simp only [id] at this
        convert this using 1
        · funext y; simp
        · simp only [Pi.pow_apply, id]; field_simp; norm_num
      have h2 : HasDerivAt (fun r : ℝ => 1 / r) (-(1 / x ^ 2)) x := by
        have := hasDerivAt_inv hx0
        convert this using 1
        · funext y; simp
        · simp
      convert ((h1.const_sub (1/4)).const_mul 300).add ((h2.const_sub (1/2)).const_mul (3/2)) using 1
      ring
    · intro x hx
      have hx0 : 0 < x := two_pos.trans_le hx.1
      unfold q
      have a1 : s D x * (600 / x ^ 3) ≤ 600 / x ^ 3 :=
        mul_le_of_le_one_left (by positivity) (s_le x)
      have a2 : (1 - s D x) / (2 * x) ≤ 3/2 * (1 / x ^ 2) := by
        rcases le_total 3 x with h3 | h3
        · rw [s_one hD h3]; simp; positivity
        · have : (1 - s D x) / (2 * x) ≤ 1 / (2 * x) := by
            gcongr; linarith [s_nonneg (D := D) x]
          refine this.trans ?_
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      linarith
    · norm_num
  have h0 : 0 < r := by linarith
  have h1 : 0 ≤ 1 / r ^ 2 := by positivity
  have h2 : 0 ≤ 1 / r := by positivity
  linarith

lemma I_le_near (hD : 0 < D) {r : ℝ} (hr : 2 ≤ r) (hr3 : r ≤ 3 - D) : I D r ≤ (r - 2) / 4 := by
  apply I_le_of (G := fun r => (r - 2) / 4) (G' := fun _ => 1 / 4) hr
  · intro x _
    exact ((hasDerivAt_id x).sub_const 2).div_const 4
  · intro x hx
    rw [q, s_zero hD (hx.2.trans hr3)]
    have : 4 ≤ 2 * x := by linarith [hx.1]
    simp only [zero_mul, sub_zero, zero_add]
    exact one_div_le_one_div_of_le (by norm_num) this
  · norm_num
/-! ### Pointwise bounds -/
lemma m_ge {r : ℝ} (hr : 2 ≤ r) : 1 + D * s D r ≤ m D r := by
  have := mul_nonneg (sq_nonneg D) (I_nonneg (D := D) hr)
  unfold m; linarith
lemma m_le (hD : 0 < D) {r : ℝ} (hr : 2 ≤ r) :
    m D r ≤ 1 + D * s D r + 76 * D ^ 2 := by
  have := mul_le_mul_of_nonneg_left (I_le hD hr) (sq_nonneg D)
  unfold m; linarith
lemma m_le' (hD : 0 < D) (hD1 : D ≤ 1/1000) {r : ℝ} (hr : 2 ≤ r) :
    m D r ≤ 1 + 1.1 * D := by
  have h1 := m_le hD hr
  have h2 := mul_le_mul_of_nonneg_left (s_le (D := D) r) hD.le
  nlinarith

lemma H_bounds {r : ℝ} (hr : 0 < r) :
    0 ≤ 150 * r / (r ^ 2 + 16) ∧ 150 * r / (r ^ 2 + 16) ≤ 75 / 4 ∧
    150 * r / (r ^ 2 + 16) ≤ 150 / r := by
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (r - 4)]
  · rw [div_le_div_iff₀ (by positivity) hr]; nlinarith

lemma h_pos {r : ℝ} (hr : 0 < r) : 0 ≤ h D r := by
  have a := (H_bounds hr).1
  have b := s_nonneg (D := D) r
  have c := s_le (D := D) r
  unfold h
  have := mul_nonneg b a
  have : 0 ≤ 1 - s D r := by linarith
  positivity
lemma h_le (hD : 0 < D) {r : ℝ} (hr : 0 < r) :
    h D r ≤ D ^ 2 * (75 / 4 * s D r + 3 / 2 * (1 - s D r)) := by
  have := mul_le_mul_of_nonneg_left (H_bounds hr).2.1 (s_nonneg (D := D) r)
  have h2 : (1 - s D r) * (r / 2) ≤ 3 / 2 * (1 - s D r) := by
    rcases le_total 3 r with h3 | h3
    · rw [s_one hD h3]; simp
    · nlinarith [s_le (D := D) r]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg D)
lemma h_le' (hD : 0 < D) {r : ℝ} (hr : 0 < r) : h D r ≤ 19 * D ^ 2 := by
  refine (h_le hD hr).trans ?_
  have b := s_le (D := D) r
  nlinarith [sq_nonneg D]

lemma mu_pos (hD : 0 < D) (hD1 : D ≤ 1/1000) {r : ℝ} (hr : 2 < r) : 0 < mu D r := by
  have h0 : 0 < r := by linarith
  unfold mu
  rw [sub_pos, div_lt_one h0]
  rcases le_total r (3 - D) with h | h
  · have := I_le_near hD hr.le h
    unfold m; rw [s_zero hD h]
    have h2 : D ^ 2 ≤ 1 := by nlinarith
    have h3 : D ^ 2 * I D r ≤ 1 * ((r - 2) / 4) :=
      mul_le_mul h2 this (I_nonneg hr.le) zero_le_one
    linarith
  · have := m_le' hD hD1 hr.le
    linarith
lemma mu_ge (hD : 0 < D) (hD1 : D ≤ 1/1000) {r : ℝ} (hr : 3 - D ≤ r) : 0.33 ≤ mu D r := by
  have h0 : 0 < r := by linarith
  have := m_le' hD hD1 (r := r) (by linarith)
  unfold mu
  have : 2 * m D r / r ≤ 0.67 := by rw [div_le_iff₀ h0]; linarith
  linarith
lemma mu_le (hD : 0 < D) {r : ℝ} (hr : 2 ≤ r) : mu D r ≤ 1 := by
  have h0 : 0 < r := by linarith
  have := m_ge (D := D) hr
  have h2 := mul_nonneg hD.le (s_nonneg (D := D) r)
  unfold mu
  have : 0 ≤ 2 * m D r / r := by apply div_nonneg _ h0.le; linarith
  linarith

lemma j_bounds {r : ℝ} (hr : 0 < r) : 450 / r ^ 3 ≤ j r ∧ j r ≤ 600 / r ^ 3 := by
  have h1 : 150 / (r * (r ^ 2 + 16)) ≤ 150 / r ^ 3 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity); nlinarith
  have h2 : 0 ≤ 150 / (r * (r ^ 2 + 16)) := by positivity
  have h3 : 450 / r ^ 3 = 600 / r ^ 3 - 150 / r ^ 3 := by ring
  unfold j; constructor <;> linarith

/-- `ρ + p` in terms of `ρ` and `p` -/
lemma u_sub {r : ℝ} (hr : 0 < r) : u D r - h D r / r ^ 2 = g D r := by
  unfold u h g q j; field_simp; ring

lemma g_nonneg (hD : 0 < D) {r : ℝ} (hr : 0 < r) : 0 ≤ g D r := by
  have a := ds_nonneg hD r
  have b := s_nonneg (D := D) r
  have c : 0 ≤ j r := le_trans (by positivity) (j_bounds hr).1
  unfold g; positivity

lemma u_pos (hD : 0 < D) {r : ℝ} (hr : 0 < r) : 0 < u D r := by
  have a := ds_nonneg hD r
  have b := q_pos (D := D) hr
  unfold u; positivity

/-- the key inequality `T ≤ 0` -/
lemma tr_nonpos (hD : 0 < D) (hD1 : D ≤ 1/1000) {r : ℝ} (hr : 2 ≤ r) : tr D r ≤ 0 := by
  have h0 : 0 < r := by linarith
  have hd := ds_nonneg hD r
  have hs := s_nonneg (D := D) r
  have hs1 := s_le (D := D) r
  suffices H : 0 ≤ h' D r + r * (N D r * (g D r / mu D r) / 2) by
    have : tr D r = -((h' D r + r * (N D r * (g D r / mu D r) / 2)) / r) := by
      unfold tr; field_simp
    rw [this, neg_nonpos]; exact div_nonneg H h0.le
  rcases le_total r (3 - D) with hl | hl
  · have e1 : g D r = 0 := by unfold g; rw [s_zero hD hl, ds_zero_left hD hl]; ring
    have e2 : h' D r = D ^ 2 / 2 := by unfold h'; rw [s_zero hD hl, ds_zero_left hD hl]; ring
    rw [e1, e2]; simp; positivity
  have hmu := mu_ge hD hD1 hl
  have hmu1 := mu_le hD hr
  have hmu0 : 0 < mu D r := by linarith
  have hg := g_nonneg hD h0
  have hh := h_pos (D := D) h0
  have hjb := j_bounds h0
  have hm := m_le' hD hD1 hr
  have hN : 2 * (r - 3 - 3.3 * D) ≤ r * N D r := by
    have : r * N D r = 2 * r - 6 * m D r + 2 * (h D r / r) := by unfold N mu; field_simp; ring
    rw [this]
    have : 0 ≤ h D r / r := by positivity
    linarith
  have hX : r * (N D r * (g D r / mu D r) / 2) = (r * N D r) / (2 * mu D r) * g D r := by
    field_simp
  rw [hX]
  rcases le_total r 3.5 with h35 | h35
  · -- near the shell
    have hc : -(14 * D) ≤ (r * N D r) / (2 * mu D r) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hH : 17.9 ≤ 150 * r / (r ^ 2 + 16) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hH' : 0.6 ≤ 150 * (16 - r ^ 2) / (r ^ 2 + 16) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hr2 : r ^ 2 ≤ 12.25 := by nlinarith
      have : (r ^ 2 + 16) ^ 2 ≤ 28.25 ^ 2 := by gcongr; linarith
      nlinarith
    have hj : j r ≤ 30 := by
      refine hjb.2.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : (2.9:ℝ) ^ 3 ≤ r ^ 3 := by gcongr; linarith
      nlinarith
    have k1 : -(14 * D) * g D r ≤ (r * N D r) / (2 * mu D r) * g D r :=
      mul_le_mul_of_nonneg_right hc hg
    have k2 : D ^ 2 * (deriv (s D) r * 16.1 + s D r * 0.6) ≤ h' D r := by
      have z : 0 ≤ (1 - s D r) / 2 := by linarith
      unfold h'
      have z1 : deriv (s D) r * 16.1 ≤ deriv (s D) r * (150 * r / (r ^ 2 + 16) - r / 2) := by
        gcongr; linarith
      have z2 : s D r * 0.6 ≤ s D r * (150 * (16 - r ^ 2) / (r ^ 2 + 16) ^ 2) := by gcongr
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg D)
    have k3 : g D r ≤ D * deriv (s D) r + D ^ 2 * (s D r * 30) := by unfold g; gcongr
    have k4 : 14 * D * g D r ≤ 14 * D * (D * deriv (s D) r + D ^ 2 * (s D r * 30)) := by gcongr
    have k5 : 0 ≤ D ^ 2 * deriv (s D) r := by positivity
    have k6 : 0 ≤ D ^ 2 * s D r := by positivity
    have k7 : D * (D ^ 2 * s D r) ≤ 1/1000 * (D ^ 2 * s D r) := by gcongr
    nlinarith
  · have hr3 : 3 ≤ r := by linarith
    have e1 : g D r = D ^ 2 * j r := by unfold g; rw [s_one hD hr3, ds_zero_right hD hr3]; ring
    have e2 : h' D r = D ^ 2 * (150 * (16 - r ^ 2) / (r ^ 2 + 16) ^ 2) := by
      unfold h'; rw [s_one hD hr3, ds_zero_right hD hr3]; ring
    have hc : r - 3.01 ≤ (r * N D r) / (2 * mu D r) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    rw [e1, e2]
    have hj0 : 0 ≤ j r := le_trans (by positivity) hjb.1
    have k1 : (r - 3.01) * (450 / r ^ 3) ≤ (r * N D r) / (2 * mu D r) * j r := by
      apply mul_le_mul hc hjb.1 (by positivity)
      linarith
    have k2 : 0 ≤ 150 * (16 - r ^ 2) / (r ^ 2 + 16) ^ 2 + (r - 3.01) * (450 / r ^ 3) := by
      rcases le_total r 4 with h4 | h4
      · have : 0 ≤ 16 - r ^ 2 := by nlinarith
        have : 0 ≤ r - 3.01 := by linarith
        positivity
      · have a1 : -(150 / (r ^ 2 + 16)) ≤ 150 * (16 - r ^ 2) / (r ^ 2 + 16) ^ 2 := by
          rw [← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg r, sq_nonneg (r ^ 2 + 16)]
        have a2 : 150 / (r ^ 2 + 16) ≤ (r - 3.01) * (450 / r ^ 3) := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ r = 4 + y := ⟨r - 4, by linarith, by ring⟩
          nlinarith [pow_nonneg hy 2, pow_nonneg hy 3]
        linarith
    have := mul_nonneg (sq_nonneg D) (add_nonneg k2 (sub_nonneg.2 k1))
    linarith

/-- lower bound for the trace, giving `p_T ≥ -ρ` -/
lemma tr_ge (hD : 0 < D) (hD1 : D ≤ 1/1000) {r : ℝ} (hr : 2 ≤ r) :
    -(3 * u D r) - h D r / r ^ 2 ≤ tr D r := by
  have h0 : 0 < r := by linarith
  have hd := ds_nonneg hD r
  have hs := s_nonneg (D := D) r
  have hs1 := s_le (D := D) r
  have hh := h_pos (D := D) h0
  have hu := u_pos hD h0
  have hhr : 0 ≤ h D r / r ^ 2 := by positivity
  have hu3 : D * deriv (s D) r + D ^ 2 * (s D r * (600 / r ^ 3) + (1 - s D r) / (2 * r)) ≤ u D r := by
    unfold u q; exact le_rfl
  have k1 : h' D r / r ≤ 3 / 2 * u D r := by
    rw [div_le_iff₀ h0]
    have hb := (H_bounds h0).2.1
    have hH' : 150 * (16 - r ^ 2) / (r ^ 2 + 16) ^ 2 ≤ 900 / r ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (r ^ 2)]
    have a1 : h' D r ≤ D ^ 2 * (deriv (s D) r * 20 + s D r * (900 / r ^ 2)
        + (1 - s D r) / 2) := by
      unfold h'; gcongr; linarith
    have a2 : (3 / 2 * (D * deriv (s D) r + D ^ 2 * (s D r * (600 / r ^ 3)
        + (1 - s D r) / (2 * r)))) * r ≤
      3 / 2 * u D r * r := by gcongr
    have a3 : (3 / 2 * (D * deriv (s D) r + D ^ 2 * (s D r * (600 / r ^ 3)
        + (1 - s D r) / (2 * r)))) * r
      = 3 / 2 * r * (D * deriv (s D) r) + D ^ 2 * (s D r * (900 / r ^ 2)
        + 3 / 2 * ((1 - s D r) / 2)) := by
      field_simp; ring
    have a4 : D ^ 2 * (deriv (s D) r * 20) ≤ 3 / 2 * r * (D * deriv (s D) r) := by
      have : 0 ≤ D * deriv (s D) r := by positivity
      nlinarith
    have a5 : 0 ≤ D ^ 2 * ((1 - s D r) / 2) :=
      mul_nonneg (sq_nonneg D) (by linarith)
    linarith
  have k2 : N D r * (g D r / mu D r) / 2 ≤ 3 / 2 * u D r := by
    have hgu : g D r ≤ u D r := by rw [← u_sub h0]; linarith
    rcases eq_or_lt_of_le hr with h2 | h2
    · have : g D r = 0 := by
        have hl : r ≤ 3 - D := by linarith
        unfold g; rw [s_zero hD hl, ds_zero_left hD hl]; ring
      rw [this]; simp; positivity
    have hmu := mu_pos hD hD1 h2
    have hg := g_nonneg hD h0
    have : N D r ≤ 3 * mu D r := by
      have a : h D r / r ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have := h_le' hD h0
        nlinarith
      have b : N D r = 3 * mu D r - 1 + 2 * (h D r / r ^ 2) := by unfold N; ring
      linarith
    have a : N D r * (g D r / mu D r) ≤ 3 * mu D r * (g D r / mu D r) := by gcongr
    have b : 3 * mu D r * (g D r / mu D r) = 3 * g D r := by field_simp
    linarith
  unfold tr; linarith
/-! ### Derivatives and smoothness -/
lemma m_hd {r : ℝ} (hr : 0 < r) : HasDerivAt (m D) (u D r) r := by
  have := (((s_hd (D := D) r).const_mul D).const_add 1).add ((I_hd (D := D) hr).const_mul (D ^ 2))
  exact this
lemma h_hd (r : ℝ) : HasDerivAt (h D) (h' D r) r := by
  have hne : r ^ 2 + 16 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun r : ℝ => 150 * r / (r ^ 2 + 16))
      (150 * (16 - r ^ 2) / (r ^ 2 + 16) ^ 2) r := by
    have a : HasDerivAt (fun r : ℝ => 150 * r) 150 r := by
      simpa using (hasDerivAt_id r).const_mul (150:ℝ)
    have b : HasDerivAt (fun r : ℝ => r ^ 2 + 16) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (16:ℝ)
    convert a.div b hne using 1
    field_simp; ring
  have := (((s_hd (D := D) r).mul h1).add (((s_hd (D := D) r).const_sub 1).mul
    ((hasDerivAt_id r).div_const 2))).const_mul (D ^ 2)
  convert this using 1
  · funext y; simp only [h, Pi.add_apply, Pi.mul_apply, id]
  · simp only [h', id]; ring

lemma id_smooth : ContDiffOn ℝ ∞ (fun x : ℝ => x) (Ioi 0) := contDiffOn_id
lemma pow_ne {n : ℕ} : ∀ x ∈ Ioi (0:ℝ), x ^ n ≠ 0 := fun _ hx => pow_ne_zero _ (ne_of_gt hx)
lemma m_smooth : ContDiffOn ℝ ∞ (m D) (Ioi 0) :=
  (contDiffOn_const.add (contDiffOn_const.mul s_smooth.contDiffOn)).add
    (contDiffOn_const.mul I_smooth)
lemma u_smooth : ContDiffOn ℝ ∞ (u D) (Ioi 0) :=
  (contDiffOn_const.mul ds_smooth.contDiffOn).add (contDiffOn_const.mul q_smooth)
lemma h_smooth : ContDiff ℝ ∞ (h D) := by
  have h1 : ContDiff ℝ ∞ (fun r : ℝ => 150 * r / (r ^ 2 + 16)) :=
    ContDiff.div (by fun_prop) (by fun_prop) (fun x => by positivity)
  exact contDiff_const.mul ((s_smooth.mul h1).add ((contDiff_const.sub s_smooth).mul (by fun_prop)))
lemma h'_smooth : ContDiff ℝ ∞ (h' D) := by
  have : deriv (h D) = h' D := funext fun r => (h_hd r).deriv
  rw [← this]; exact (contDiff_infty_iff_deriv.1 h_smooth).2
lemma mu_smooth : ContDiffOn ℝ ∞ (mu D) (Ioi 0) :=
  contDiffOn_const.sub ((contDiffOn_const.mul m_smooth).div id_smooth fun _ hx => ne_of_gt hx)
lemma hr2_smooth : ContDiffOn ℝ ∞ (fun r => h D r / r ^ 2) (Ioi 0) :=
  h_smooth.contDiffOn.div (id_smooth.pow 2) pow_ne
lemma g_smooth : ContDiffOn ℝ ∞ (g D) (Ioi 0) :=
  (u_smooth.sub hr2_smooth).congr fun _ hr => (u_sub hr).symm
lemma N_smooth : ContDiffOn ℝ ∞ (N D) (Ioi 0) := by
  have := ((contDiffOn_const (c := (3:ℝ))).mul (mu_smooth (D := D))).sub
    (contDiffOn_const (c := (1:ℝ)))
  exact this.add ((contDiffOn_const.mul h_smooth.contDiffOn).div (id_smooth.pow 2) pow_ne)

lemma g_zero (hD : 0 < D) {r : ℝ} (hl : r ≤ 3 - D) : g D r = 0 := by
  unfold g; rw [s_zero hD hl, ds_zero_left hD hl]; ring

lemma gmu_smooth (hD : 0 < D) (hD1 : D ≤ 1/1000) :
    ContDiffOn ℝ ∞ (fun r => g D r / mu D r) (Ioi 0) := by
  intro r hr
  apply ContDiffAt.contDiffWithinAt
  rcases lt_or_ge r (3 - D) with h | h
  · have : (fun r => g D r / mu D r) =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with x hx
      rw [g_zero hD (le_of_lt hx)]; simp
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have hn := Ioi_mem_nhds (a := (0:ℝ)) hr
    exact (g_smooth.contDiffAt hn).div (mu_smooth.contDiffAt hn)
      (by have := mu_ge hD hD1 h; linarith)

lemma tr_smooth (hD : 0 < D) (hD1 : D ≤ 1/1000) : ContDiffOn ℝ ∞ (tr D) (Ioi 0) :=
  ((h'_smooth.contDiffOn.div id_smooth fun _ hx => ne_of_gt hx).add
    ((N_smooth.mul (gmu_smooth hD hD1)).div contDiffOn_const (by norm_num))).neg

lemma mu_hd {r : ℝ} (hr : 0 < r) : HasDerivAt (mu D) (2 * m D r / r ^ 2 - 2 * u D r / r) r := by
  have := (((m_hd (D := D) hr).const_mul 2).div (hasDerivAt_id r) hr.ne').const_sub 1
  convert this using 1
  · funext y; simp [mu]
  · simp only [id]; field_simp; ring

lemma mass_mu {r : ℝ} (hr : 0 < r) : mass (mu D) r = m D r := by
  unfold mass mu; field_simp; ring

/-! ### Behaviour at infinity -/
lemma I_lim (hD : 0 < D) : ∃ L, Tendsto (I D) atTop (𝓝 L) ∧ L ≤ 76 := by
  have hmono : Monotone (fun r => I D (max 2 r)) := fun x y hxy =>
    I_mono (mem_Ici.2 (le_max_left _ _)) (mem_Ici.2 (le_max_left _ _)) (max_le_max le_rfl hxy)
  have hb : BddAbove (range (fun r => I D (max 2 r))) :=
    ⟨76, by rintro _ ⟨r, rfl⟩; exact I_le hD (le_max_left _ _)⟩
  have ht := tendsto_atTop_ciSup hmono hb
  have ht' : Tendsto (I D) atTop (𝓝 (⨆ r, I D (max 2 r))) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with r hr
    rw [max_eq_right hr]
  refine ⟨_, ht', le_of_tendsto ht' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with r hr using I_le hD hr

lemma u_far (hD : 0 < D) {r : ℝ} (hr : 3 ≤ r) : u D r = D ^ 2 * (600 / r ^ 3) := by
  unfold u q; rw [s_one hD hr, ds_zero_right hD hr]; ring

lemma del0_props (hD : 0 < D) (hD1 : D ≤ 1/1000) :
    (∀ r, 0 < r → HasDerivAt (del0 D) (-(g D r / mu D r) / r) r) ∧
    ContDiffOn ℝ ∞ (del0 D) (Ioi 0) :=
  prim ((gmu_smooth hD hD1).neg.div id_smooth fun _ hx => ne_of_gt hx)

lemma del0_lim (hD : 0 < D) (hD1 : D ≤ 1/1000) : ∃ L, Tendsto (del0 D) atTop (𝓝 L) := by
  obtain ⟨hd, -⟩ := del0_props hD hD1
  have hb : MonotoneOn (fun r => del0 D r - 1 / r) (Ici 3) := by
    have hd2 : ∀ x, 3 ≤ x → HasDerivAt (fun r => del0 D r - 1 / r)
        (-(g D x / mu D x) / x + 1 / x ^ 2) x := by
      intro x hx
      have hx0 : 0 < x := by linarith
      have := (hd x hx0).sub (hasDerivAt_inv hx0.ne')
      convert this using 1
      · funext y; simp
      · simp
    apply monotoneOn_of_deriv_nonneg (convex_Ici 3)
    · exact fun x hx => (hd2 x hx).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx => (hd2 x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx3 : 3 ≤ x := le_of_lt hx
      have hx0 : 0 < x := by linarith
      rw [(hd2 x hx3).deriv]
      have hmu := mu_ge hD hD1 (r := x) (by linarith)
      have hgu : g D x ≤ D ^ 2 * (600 / x ^ 3) := by
        rw [← u_far hD hx3, ← u_sub hx0]
        have : 0 ≤ h D x / x ^ 2 := div_nonneg (h_pos hx0) (by positivity)
        linarith
      have h1 : g D x / mu D x ≤ 1 / x := by
        rw [div_le_div_iff₀ (by linarith) hx0]
        have a : D ^ 2 * (600 / x ^ 3) * x = 600 * D ^ 2 / x ^ 2 := by field_simp
        have b : 600 * D ^ 2 / x ^ 2 ≤ 0.33 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        nlinarith
      have h2 : g D x / mu D x / x ≤ 1 / x ^ 2 := by
        calc _ ≤ 1 / x / x := by gcongr
          _ = _ := by field_simp
      rw [neg_div]; linarith
  have ha : AntitoneOn (del0 D) (Ici 3) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 3)
    · exact fun x hx => (hd x (by have := mem_Ici.1 hx; linarith)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx => (hd x (by have := mem_Ioi.1 hx; linarith)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx3 : 3 ≤ x := le_of_lt hx
      have hx0 : 0 < x := by linarith
      rw [(hd x hx0).deriv, neg_div, neg_nonpos]
      exact div_nonneg (div_nonneg (g_nonneg hD hx0) (mu_pos hD hD1 (by linarith)).le) hx0.le
  have hmono : Antitone (fun r => del0 D (max 3 r)) := fun x y hxy =>
    ha (mem_Ici.2 (le_max_left _ _)) (mem_Ici.2 (le_max_left _ _)) (max_le_max le_rfl hxy)
  have hbd : BddBelow (range (fun r => del0 D (max 3 r))) := by
    refine ⟨del0 D 3 - 1 / 3, ?_⟩
    rintro _ ⟨r, rfl⟩
    have := hb (mem_Ici.2 le_rfl) (mem_Ici.2 (le_max_left 3 r)) (le_max_left 3 r)
    simp only at this ⊢
    have h2 : 0 ≤ 1 / max 3 r := by positivity
    linarith
  refine ⟨_, (tendsto_atTop_ciInf hmono hbd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 3] with r hr
  rw [max_eq_right hr]

/-! ### The photonsphere -/
lemma N_neg (hD : 0 < D) (hD1 : D ≤ 1/1000) {r : ℝ} (hr : 2 < r) (hr3 : r ≤ 3) : N D r < 0 := by
  have h0 : 0 < r := by linarith
  have e : N D r = (2 * r - 6 * m D r + 2 * h D r / r) / r := by unfold N mu; field_simp; ring
  rw [e, div_neg_iff]; right
  refine ⟨?_, h0⟩
  have h1 := m_ge (D := D) hr.le
  have h2 : 2 * h D r / r ≤ 19 * D ^ 2 := by
    rw [div_le_iff₀ h0]
    have := h_le' hD h0
    nlinarith [sq_nonneg D]
  have hs := mul_nonneg hD.le (s_nonneg (D := D) r)
  rcases le_total r (3 - D / 2) with h | h
  · nlinarith
  · have := mul_le_mul_of_nonneg_left (s_half hD h) hD.le
    nlinarith

/-- `r N(r)` for `r ≥ 3` -/
noncomputable def R (D r : ℝ) : ℝ := 2 * r - 6 * m D r + 2 * (h D r / r)
lemma N_eq {r : ℝ} (hr : 0 < r) : N D r = R D r / r := by unfold N mu R; field_simp; ring
lemma R_hd {r : ℝ} (hr : 0 < r) :
    HasDerivAt (R D) (2 - 6 * u D r + 2 * ((h' D r * r - h D r) / r ^ 2)) r := by
  have := ((((hasDerivAt_id r).const_mul 2)).sub ((m_hd (D := D) hr).const_mul 6)).add
    (((h_hd (D := D) r).div (hasDerivAt_id r) hr.ne').const_mul 2)
  convert this using 1
  · funext y; simp [R]
  · simp only [id]; ring
lemma R_mono (hD : 0 < D) (hD1 : D ≤ 1/1000) : StrictMonoOn (R D) (Ici 3) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 3)
  · exact fun x hx => (R_hd (by have := mem_Ici.1 hx; linarith)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro x hx
    have hx3 : 3 ≤ x := le_of_lt hx
    have h0 : 0 < x := by linarith
    rw [(R_hd h0).deriv, u_far hD hx3]
    have e2 : h' D x = D ^ 2 * (150 * (16 - x ^ 2) / (x ^ 2 + 16) ^ 2) := by
      unfold h'; rw [s_one hD hx3, ds_zero_right hD hx3]; ring
    have b1 : -150 ≤ 150 * (16 - x ^ 2) / (x ^ 2 + 16) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg x, sq_nonneg (x ^ 2 + 16)]
    have b2 : -(150 * D ^ 2) ≤ h' D x := by
      rw [e2]; nlinarith [mul_le_mul_of_nonneg_left b1 (sq_nonneg D)]
    have b3 := h_le' hD h0
    have b4 : -(150 * D ^ 2) ≤ (h' D x * x - h D x) / x ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : -(150 * D ^ 2) * x ≤ h' D x * x := by gcongr
      nlinarith [mul_nonneg (sq_nonneg D) (by nlinarith : (0:ℝ) ≤ x ^ 2 - x - 1)]
    have b5 : 600 / x ^ 3 ≤ 600 := div_le_self (by norm_num) (one_le_pow₀ (by linarith))
    have b6 : D ^ 2 * (600 / x ^ 3) ≤ D ^ 2 * 600 := by gcongr
    nlinarith

lemma exists_photon (hD : 0 < D) (hD1 : D ≤ 1/1000) :
    ∃ x, 3 < x ∧ ∀ r, 2 < r → (N D r = 0 ↔ r = x) := by
  have h3 : R D 3 < 0 := by
    have := N_neg hD hD1 (r := 3) (by norm_num) le_rfl
    rw [N_eq (by norm_num)] at this
    linarith
  have h4 : 0 < R D 4 := by
    have a := m_le' hD hD1 (r := 4) (by norm_num)
    have b := h_pos (D := D) (r := 4) (by norm_num)
    unfold R; linarith
  have hc : ContinuousOn (R D) (Icc 3 4) := fun x hx =>
    (R_hd (by have := hx.1; linarith)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by norm_num : (3:ℝ) ≤ 4) hc ⟨h3.le, h4.le⟩
  have hx3 : 3 < x := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h] at hx0; linarith
    · exact h
  refine ⟨x, hx3, fun r hr => ?_⟩
  constructor
  · intro hN
    rcases le_total r 3 with h | h
    · have := N_neg hD hD1 hr h; linarith
    · rw [N_eq (by linarith), div_eq_zero_iff] at hN
      have hR : R D r = 0 := by rcases hN with h' | h' <;> [exact h'; linarith]
      exact (R_mono hD hD1).injOn h hx3.le (hR.trans hx0.symm)
  · rintro rfl
    rw [N_eq (by linarith), hx0, zero_div]

lemma photon_iff (hD : 0 < D) (hD1 : D ≤ 1/1000) (L : ℝ) {r : ℝ} (hr : 2 < r) :
    deriv (fun x => exp (-2 * (del0 D x - L)) * mu D x / x ^ 2) r = 0 ↔ N D r = 0 := by
  have h0 : 0 < r := by linarith
  have hmu := mu_pos hD hD1 hr
  have h1 := ((((del0_props hD hD1).1 r h0).sub_const L).const_mul (-2)).exp
  have h2 := (h1.mul (mu_hd (D := D) h0)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 h0.ne')
  have h3 := h2.deriv
  have h4 : deriv (fun x => exp (-2 * (del0 D x - L)) * mu D x / x ^ 2) r
      = -(exp (-2 * (del0 D r - L)) / r ^ 3) * N D r := by
    refine h3.trans ?_
    simp only [Pi.mul_apply]
    rw [← u_sub h0]
    unfold N
    have hm : m D r = r * (1 - mu D r) / 2 := by unfold mu; field_simp; ring
    rw [hm]
    field_simp
    push_cast
    ring
  rw [h4]
  have : exp (-2 * (del0 D r - L)) / r ^ 3 ≠ 0 := by positivity
  rw [mul_eq_zero, neg_eq_zero]
  exact or_iff_right this

/-! ### Assembly -/
lemma sum_eq {r : ℝ} (hr : 0 < r) : rho D r + pr D r = g D r / (4 * π * r ^ 2) := by
  rw [← u_sub hr]; unfold rho pr; field_simp; ring
lemma trace_eq {r : ℝ} (hr : 0 < r) : trace (rho D) (pr D) (pt D) r = tr D r / (4 * π * r ^ 2) := by
  unfold trace rho pr pt; field_simp; ring

theorem family (hD : 0 < D) (hD1 : D ≤ 1/1000) : ∃ L K, K ≤ 76 ∧
    HairyBlackHole (mu D) (fun r => del0 D r - L) (rho D) (pr D) (pt D) 2 (1 + D + D ^ 2 * K) := by
  obtain ⟨L, hL⟩ := del0_lim hD hD1
  obtain ⟨K, hK, hK76⟩ := I_lim hD
  have hs2 : s D 2 = 0 := s_zero hD (by linarith)
  have hds2 : deriv (s D) 2 = 0 := ds_zero_left hD (by linarith)
  have hm2 : m D 2 = 1 := by unfold m; rw [hs2, I_two]; ring
  have hu2 : u D 2 = D ^ 2 / 4 := by unfold u q; rw [hs2, hds2]; ring
  have hh2 : h D 2 = D ^ 2 := by unfold h; rw [hs2]; ring
  have hπ := pi_pos
  have hmlim : Tendsto (m D) atTop (𝓝 (1 + D + D ^ 2 * K)) := by
    have : Tendsto (fun r => 1 + D + D ^ 2 * I D r) atTop (𝓝 (1 + D + D ^ 2 * K)) :=
      (hK.const_mul _).const_add _
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with r hr
    unfold m; rw [s_one hD hr]; ring
  have hinv : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have cont4 : ∀ n : ℕ, ContDiffOn ℝ ∞ (fun r : ℝ => 4 * π * r ^ n) (Ioi 0) :=
    fun n => contDiffOn_const.mul (id_smooth.pow n)
  refine ⟨L, K, hK76, ?_⟩
  constructor
  · norm_num
  · exact mu_smooth
  · exact (del0_props hD hD1).2.sub contDiffOn_const
  · exact u_smooth.div (cont4 2) fun x hx => by have := mem_Ioi.1 hx; positivity
  · exact h_smooth.contDiffOn.neg.div (cont4 4) fun x hx => by have := mem_Ioi.1 hx; positivity
  · exact (((tr_smooth hD hD1).add u_smooth).add hr2_smooth).div
      (contDiffOn_const.mul (id_smooth.pow 2)) fun x hx => by have := mem_Ioi.1 hx; positivity
  · unfold mu; rw [hm2]; norm_num
  · rw [(mu_hd two_pos).deriv, hm2, hu2]; nlinarith
  · exact fun r hr => mu_pos hD hD1 hr
  · intro r hr
    have h0 : 0 < r := by linarith
    convert mu_hd (D := D) h0 using 1
    unfold rho mu; field_simp; ring
  · intro r hr
    have h0 : 0 < r := by linarith
    have hmu := mu_pos hD hD1 hr
    convert ((del0_props hD hD1).1 r h0).sub_const L using 1
    rw [sum_eq h0]; field_simp
  · intro r hr
    have h0 : 0 < r := by linarith
    have hmu := mu_pos hD hD1 hr
    have hd : HasDerivAt (pr D) (-h' D r / (4 * π * r ^ 4) + 4 * h D r / (4 * π * r ^ 5)) r := by
      have := (h_hd (D := D) r).neg.div ((hasDerivAt_pow 4 r).const_mul (4 * π))
        (by positivity)
      convert this using 1
      · rfl
      · simp only [Pi.neg_apply]
        push_cast
        field_simp
        ring
    convert hd using 1
    rw [sum_eq h0, trace_eq h0]
    have hN : 3 * mu D r - 1 - 8 * π * r ^ 2 * pr D r = N D r := by
      unfold N pr; field_simp; ring
    rw [hN]
    unfold tr pr; field_simp; ring
  · have := (hmlim.const_mul 2).mul hinv
    have h2 := this.const_sub 1
    simp only [mul_zero, sub_zero] at h2
    refine h2.congr fun r => ?_
    unfold mu; ring
  · simpa using hL.sub_const L
  · refine hmlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr using (mass_mu hr).symm
  · intro r hr
    have h0 : 0 < r := by linarith
    have := u_pos hD h0
    unfold rho; positivity
  · intro r hr
    have h0 : 0 < r := by linarith
    have a := g_nonneg hD h0
    have b := h_pos (D := D) h0
    have c := sum_eq (D := D) h0
    have d : 0 ≤ g D r / (4 * π * r ^ 2) := by positivity
    have e : pr D r ≤ 0 := by unfold pr; rw [neg_div, neg_nonpos]; positivity
    rw [abs_of_nonpos e]; linarith
  · intro r hr
    have h0 : 0 < r := by linarith
    have a := g_nonneg hD h0
    have a' := u_sub (D := D) h0
    have b := tr_nonpos hD hD1 hr
    have c := tr_ge hD hD1 hr
    have e1 : rho D r = 2 * u D r / (8 * π * r ^ 2) := by unfold rho; field_simp; ring
    rw [abs_le, e1]
    unfold pt
    constructor
    · rw [← neg_div]; gcongr; linarith
    · gcongr; linarith
  · intro r hr
    have h0 : 0 < r := by linarith
    rw [trace_eq h0]
    exact div_nonpos_of_nonpos_of_nonneg (tr_nonpos hD hD1 hr) (by positivity)
  · have := hinv.const_mul (D ^ 2 * 600 / (4 * π))
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with r hr
    have h0 : 0 < r := by linarith
    unfold rho; rw [u_far hD hr]; field_simp
  · unfold pr rho; rw [hh2, hu2]; ring
  · unfold rho; rw [hu2, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : D ^ 2 < 1 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right this hπ]
  · have he : (fun r => r ^ 4 * pr D r) =ᶠ[𝓝 2] fun r => -h D r / (4 * π) := by
      filter_upwards [Ioi_mem_nhds (two_pos : (0:ℝ) < 2)] with r hr
      have : r ≠ 0 := ne_of_gt hr
      unfold pr; field_simp
    have hd : HasDerivAt (fun r => -h D r / (4 * π)) (-h' D 2 / (4 * π)) 2 :=
      (h_hd (D := D) 2).neg.div_const (4 * π)
    rw [he.deriv_eq, hd.deriv]
    have : h' D 2 = D ^ 2 / 2 := by unfold h'; rw [hs2, hds2]; ring
    rw [this]
    exact div_neg_of_neg_of_pos (by have := pow_pos hD 2; linarith) (by positivity)
end

/-- **Main theorem.** For every `ε > 0` there is a hairy black hole satisfying the Einstein
equations and every assumption of the paper, with exactly one photonsphere `rγ`, such that the mass
of the hair above the photonsphere is at most `ε` times the mass of the hair below it. -/
theorem hair_below_photonsphere (ε : ℝ) (hε : 0 < ε) :
    ∃ (μ δ ρ p pT : ℝ → ℝ) (rH M rγ : ℝ), HairyBlackHole μ δ ρ p pT rH M ∧
      (∀ r, IsPhotonsphere μ δ rH r ↔ r = rγ) ∧
      0 < mass μ rγ - mass μ rH ∧
      M - mass μ rγ ≤ ε * (mass μ rγ - mass μ rH) := by
  set D := min (1/1000) (ε / 76) with hDdef
  have hD : 0 < D := lt_min (by norm_num) (by positivity)
  have hD1 : D ≤ 1/1000 := min_le_left _ _
  have hD2 : 76 * D ≤ ε := by
    have : D ≤ ε / 76 := min_le_right _ _
    linarith
  obtain ⟨L, K, hK, hB⟩ := family hD hD1
  obtain ⟨x, hx3, hx⟩ := exists_photon hD hD1
  have hx0 : 0 < x := by linarith
  have hmx : m D x = 1 + D + D ^ 2 * I D x := by unfold m; rw [s_one hD hx3.le]; ring
  have hm2 : m D 2 = 1 := by unfold m; rw [s_zero hD (by linarith), I_two]; ring
  have hI := I_nonneg (D := D) (r := x) (by linarith)
  have hI2 : 0 ≤ D ^ 2 * I D x := by positivity
  refine ⟨_, _, _, _, _, 2, _, x, hB, ?_, ?_, ?_⟩
  · intro r
    constructor
    · rintro ⟨h1, h2⟩
      exact (hx r h1).1 ((photon_iff hD hD1 L h1).1 h2)
    · rintro rfl
      exact ⟨by linarith, (photon_iff hD hD1 L (by linarith)).2 ((hx r (by linarith)).2 rfl)⟩
  · rw [mass_mu hx0, mass_mu two_pos, hmx, hm2]; linarith
  · rw [mass_mu hx0, mass_mu two_pos, hmx, hm2]
    have a : D ^ 2 * K ≤ D ^ 2 * 76 := by gcongr
    have b : 76 * D * D ≤ ε * D := by gcongr
    have c : 0 ≤ ε * (D ^ 2 * I D x) := by positivity
    nlinarith

/-- Hod's conjecture, eq. (31): `m⁺_hair / m⁻_hair ≥ 1`, i.e. at least half of the mass of the
hair lies above the photonsphere. -/
def HodConjecture : Prop :=
  ∀ (μ δ ρ p pT : ℝ → ℝ) (rH M rγ : ℝ), HairyBlackHole μ δ ρ p pT rH M →
    (∀ r, IsPhotonsphere μ δ rH r ↔ r = rγ) →
      mass μ rγ - mass μ rH ≤ M - mass μ rγ

theorem hodConjecture_false : ¬ HodConjecture := by
  intro H
  obtain ⟨μ, δ, ρ, p, pT, rH, M, rγ, h1, h2, h3, h4⟩ := hair_below_photonsphere (1/2) (by norm_num)
  have := H μ δ ρ p pT rH M rγ h1 h2
  linarith

end HairMass
#print axioms HairMass.hair_below_photonsphere
#print axioms HairMass.hodConjecture_false
