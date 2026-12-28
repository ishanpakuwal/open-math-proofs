import Mathlib

open Real Set

noncomputable section

namespace PhotonSphereSEC

/-- A static spherically symmetric black hole
`ds² = -e^{-2δ} μ dt² + μ⁻¹ dr² + r² dΩ²` with anisotropic matter
(density `ρ`, radial pressure `p`, tangential pressure `pT`), outer horizon at `rH`.
The fields are the Einstein equations and conservation of energy-momentum,
the horizon conditions, the null energy condition and the strong energy condition. -/
structure SecBlackHole (μ δ ρ p pT : ℝ → ℝ) (rH : ℝ) : Prop where
  rH_pos : 0 < rH
  /-- Einstein equation `G^t_t`: `μ' = -8π r ρ + (1-μ)/r`, for `r ≥ rH`. -/
  einstein_μ : ∀ r, rH ≤ r → HasDerivAt μ (-8 * π * r * ρ r + (1 - μ r) / r) r
  /-- Einstein equation `G^r_r - G^t_t`: `δ' = -4π r (ρ + p)/μ`, for `r > rH`. -/
  einstein_δ : ∀ r, rH < r → HasDerivAt δ (-4 * π * r * (ρ r + p r) / μ r) r
  /-- Conservation `∇_μ T^{μ r} = 0`, written as
  `p' = [N(ρ+p) + 2μT - 8μp]/(2μr)`, with `N = 3μ - 1 - 8πr²p`, `T = -ρ + p + 2pT`. -/
  conservation : ∀ r, rH < r → HasDerivAt p
    (((3 * μ r - 1 - 8 * π * r ^ 2 * p r) * (ρ r + p r)
      + 2 * μ r * (-ρ r + p r + 2 * pT r) - 8 * μ r * p r) / (2 * μ r * r)) r
  /-- Regularity at the horizon: the lapse exponent and the pressure are continuous there. -/
  δ_cont : ContinuousAt δ rH
  p_cont : ContinuousAt p rH
  horizon : μ rH = 0
  /-- `rH` is the outermost horizon. -/
  outside : ∀ r, rH < r → 0 < μ r
  /-- Outer horizon: `μ'(rH) ≥ 0` (non-degenerate or extremal). -/
  horizon_slope : 0 ≤ -8 * π * rH * ρ rH + (1 - μ rH) / rH
  /-- Null energy condition (radial). -/
  nec : ∀ r, rH ≤ r → 0 ≤ ρ r + p r
  /-- Strong energy condition (the `tt` part): `ρ + p + 2 pT ≥ 0`. -/
  sec : ∀ r, rH < r → 0 ≤ ρ r + p r + 2 * pT r

/-- The squared lapse `g_tt = -e^{-2δ} μ`. -/
def lapse2 (μ δ : ℝ → ℝ) (r : ℝ) : ℝ := Real.exp (-2 * δ r) * μ r

/-- A photon sphere: a radius outside the horizon where `e^{-2δ}μ/r²` is stationary
(circular null geodesics). -/
def IsPhotonSphere (μ δ : ℝ → ℝ) (rH r₀ : ℝ) : Prop :=
  rH < r₀ ∧ deriv (fun r => lapse2 μ δ r / r ^ 2) r₀ = 0

/-- `Φ = m + 4π r³ p` with `m = r(1-μ)/2`. -/
def Φ (μ p : ℝ → ℝ) (r : ℝ) : ℝ := r * (1 - μ r) / 2 + 4 * π * r ^ 3 * p r

/-- Komar mass `K = e^{-δ} (m + 4π r³ p)`. -/
def K (μ δ p : ℝ → ℝ) (r : ℝ) : ℝ := Real.exp (-δ r) * Φ μ p r

/-- `G = e^{-2δ}(m + 4π r³ p) = r² (g_tt)'/2` (up to sign). -/
def G (μ δ p : ℝ → ℝ) (r : ℝ) : ℝ := Real.exp (-2 * δ r) * Φ μ p r

variable {μ δ ρ p pT : ℝ → ℝ} {rH : ℝ}

lemma Φ_hasDeriv (h : SecBlackHole μ δ ρ p pT rH) {r : ℝ} (hr : rH < r) :
    HasDerivAt (Φ μ p)
      ((1 - μ r) / 2 + r * (-(-8 * π * r * ρ r + (1 - μ r) / r)) / 2
        + (4 * π * (3 * r ^ 2) * p r + 4 * π * r ^ 3 *
          (((3 * μ r - 1 - 8 * π * r ^ 2 * p r) * (ρ r + p r)
            + 2 * μ r * (-ρ r + p r + 2 * pT r) - 8 * μ r * p r) / (2 * μ r * r)))) r := by
  have hμ := h.einstein_μ r hr.le
  have hp := h.conservation r hr
  have h1 : HasDerivAt (fun x => x * (1 - μ x) / 2)
      ((1 * (1 - μ r) + r * (-(-8 * π * r * ρ r + (1 - μ r) / r))) / 2) r :=
    ((hasDerivAt_id r).mul ((hasDerivAt_const r (1:ℝ)).sub hμ |>.congr_deriv (by ring))).div_const 2
  have h2 : HasDerivAt (fun x => 4 * π * x ^ 3 * p x)
      (4 * π * (3 * r ^ 2) * p r + 4 * π * r ^ 3 *
          (((3 * μ r - 1 - 8 * π * r ^ 2 * p r) * (ρ r + p r)
            + 2 * μ r * (-ρ r + p r + 2 * pT r) - 8 * μ r * p r) / (2 * μ r * r))) r := by
    have := ((hasDerivAt_pow 3 r).const_mul (4 * π)).mul hp
    convert this using 1
  exact (h1.add h2).congr_deriv (by ring)

lemma K_hasDeriv (h : SecBlackHole μ δ ρ p pT rH) {r : ℝ} (hr : rH < r) :
    HasDerivAt (K μ δ p) (Real.exp (-δ r) * (4 * π * r ^ 2 * (ρ r + p r + 2 * pT r))) r := by
  have hδ := h.einstein_δ r hr
  have hμr := h.outside r hr
  have hr0 : 0 < r := h.rH_pos.trans hr
  have he : HasDerivAt (fun x => Real.exp (-δ x)) (Real.exp (-δ r) * (-(-4 * π * r * (ρ r + p r) / μ r))) r :=
    (hδ.neg).exp
  exact (he.mul (Φ_hasDeriv h hr)).congr_deriv (by unfold Φ; field_simp; ring)

lemma G_hasDeriv (h : SecBlackHole μ δ ρ p pT rH) {r : ℝ} (hr : rH < r) :
    HasDerivAt (G μ δ p) (Real.exp (-2 * δ r) * ((4 * π * r * (ρ r + p r) / μ r) * Φ μ p r
      + 4 * π * r ^ 2 * (ρ r + p r + 2 * pT r))) r := by
  have hδ := h.einstein_δ r hr
  have hμr := h.outside r hr
  have hr0 : 0 < r := h.rH_pos.trans hr
  have he : HasDerivAt (fun x => Real.exp (-2 * δ x))
      (Real.exp (-2 * δ r) * (-2 * (-4 * π * r * (ρ r + p r) / μ r))) r :=
    (hδ.const_mul (-2)).exp
  exact (he.mul (Φ_hasDeriv h hr)).congr_deriv (by unfold Φ; field_simp; ring)

lemma lapse2_hasDeriv (h : SecBlackHole μ δ ρ p pT rH) {r : ℝ} (hr : rH < r) :
    HasDerivAt (lapse2 μ δ) (2 * G μ δ p r / r ^ 2) r := by
  have hδ := h.einstein_δ r hr
  have hμ := h.einstein_μ r hr.le
  have hμr := h.outside r hr
  have hr0 : 0 < r := h.rH_pos.trans hr
  have he : HasDerivAt (fun x => Real.exp (-2 * δ x))
      (Real.exp (-2 * δ r) * (-2 * (-4 * π * r * (ρ r + p r) / μ r))) r :=
    (hδ.const_mul (-2)).exp
  exact (he.mul hμ).congr_deriv (by unfold G Φ; field_simp; ring)

lemma contAt_δ (h : SecBlackHole μ δ ρ p pT rH) {r : ℝ} (hr : rH ≤ r) : ContinuousAt δ r := by
  rcases hr.lt_or_eq with hr | hr
  · exact (h.einstein_δ r hr).continuousAt
  · exact hr ▸ h.δ_cont

lemma contAt_p (h : SecBlackHole μ δ ρ p pT rH) {r : ℝ} (hr : rH ≤ r) : ContinuousAt p r := by
  rcases hr.lt_or_eq with hr | hr
  · exact (h.conservation r hr).continuousAt
  · exact hr ▸ h.p_cont

lemma contAt_Φ (h : SecBlackHole μ δ ρ p pT rH) {r : ℝ} (hr : rH ≤ r) :
    ContinuousAt (Φ μ p) r := by
  have hμ := (h.einstein_μ r hr).continuousAt
  have hp := contAt_p h hr
  unfold Φ
  exact ((continuousAt_id.mul (continuousAt_const.sub hμ)).div_const 2).add
    ((continuousAt_const.mul (continuousAt_id.pow 3)).mul hp)

lemma K_mono (h : SecBlackHole μ δ ρ p pT rH) : MonotoneOn (K μ δ p) (Ici rH) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici rH)
    (f' := fun r => Real.exp (-δ r) * (4 * π * r ^ 2 * (ρ r + p r + 2 * pT r)))
  · intro r hr
    exact (((contAt_δ h hr).neg.rexp).mul (contAt_Φ h hr)).continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    exact (K_hasDeriv h hr).hasDerivWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    have := h.sec r hr
    positivity

lemma Φ_horizon_nonneg (h : SecBlackHole μ δ ρ p pT rH) : 0 ≤ Φ μ p rH := by
  have hs := h.horizon_slope
  have hn := h.nec rH le_rfl
  have hr := h.rH_pos
  rw [h.horizon] at hs
  unfold Φ
  rw [h.horizon]
  have hs' : 0 ≤ 1 - 8 * π * rH ^ 2 * ρ rH := by
    have : -8 * π * rH * ρ rH + (1 - 0) / rH = (1 - 8 * π * rH ^ 2 * ρ rH) / rH := by
      field_simp; ring
    rw [this] at hs
    exact (div_nonneg_iff.mp hs).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hr))
  have : rH * (1 - 0) / 2 + 4 * π * rH ^ 3 * p rH
      = rH * (1 - 8 * π * rH ^ 2 * ρ rH) / 2 + 4 * π * rH ^ 3 * (ρ rH + p rH) := by ring
  rw [this]
  have := pi_pos
  positivity

lemma Φ_nonneg (h : SecBlackHole μ δ ρ p pT rH) {r : ℝ} (hr : rH ≤ r) : 0 ≤ Φ μ p r := by
  have hK : K μ δ p rH ≤ K μ δ p r := K_mono h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr
  have h0 : 0 ≤ K μ δ p rH := by
    unfold K; exact mul_nonneg (Real.exp_pos _).le (Φ_horizon_nonneg h)
  have : 0 ≤ K μ δ p r := h0.trans hK
  unfold K at this
  exact nonneg_of_mul_nonneg_right (by linarith [this]) (Real.exp_pos _) |> fun h' => by
    rcases (mul_nonneg_iff.mp this) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 (not_le.mpr (Real.exp_pos _))

lemma G_mono (h : SecBlackHole μ δ ρ p pT rH) : MonotoneOn (G μ δ p) (Ici rH) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici rH)
    (f' := fun r => Real.exp (-2 * δ r) * ((4 * π * r * (ρ r + p r) / μ r) * Φ μ p r
      + 4 * π * r ^ 2 * (ρ r + p r + 2 * pT r)))
  · intro r hr
    exact ((((contAt_δ h hr).const_mul (-2)).rexp).mul (contAt_Φ h hr)).continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    exact (G_hasDeriv h hr).hasDerivWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    have h1 := h.sec r hr
    have h2 := h.nec r hr.le
    have h3 := h.outside r hr
    have h4 := Φ_nonneg h hr.le
    have h5 : 0 < r := h.rH_pos.trans hr
    have := pi_pos
    positivity

/-- **Main theorem.** Under the null and strong energy conditions, every photon sphere of a
static spherically symmetric black hole satisfies `r₀ ≥ (3/2) rH`. -/
theorem photonsphere_ge (h : SecBlackHole μ δ ρ p pT rH) {r₀ : ℝ}
    (hps : IsPhotonSphere μ δ rH r₀) : 3 / 2 * rH ≤ r₀ := by
  obtain ⟨hr₀, hd⟩ := hps
  have hrH := h.rH_pos
  have hr₀p : 0 < r₀ := hrH.trans hr₀
  -- the photon sphere condition gives G(r₀) = r₀ · lapse2(r₀)
  have hq : HasDerivAt (fun r => lapse2 μ δ r / r ^ 2)
      ((2 * G μ δ p r₀ / r₀ ^ 2 * r₀ ^ 2 - lapse2 μ δ r₀ * (2 * r₀)) / (r₀ ^ 2) ^ 2) r₀ := by
    have := (lapse2_hasDeriv h hr₀).div (hasDerivAt_pow 2 r₀) (by positivity)
    convert this using 1; push_cast; ring
  rw [hq.deriv] at hd
  have hGeq : G μ δ p r₀ = r₀ * lapse2 μ δ r₀ := by
    have h' : 2 * G μ δ p r₀ / r₀ ^ 2 * r₀ ^ 2 - lapse2 μ δ r₀ * (2 * r₀) = 0 := by
      rcases div_eq_zero_iff.mp hd with h1 | h1
      · exact h1
      · exact absurd h1 (by positivity)
    field_simp at h'
    nlinarith [h']
  -- H(r) = 2 G(r₀) (1/rH - 1/r) - lapse2(r) is monotone on [rH, r₀]
  generalize hc : G μ δ p r₀ = c at hGeq
  have hH : MonotoneOn (fun r => 2 * c * (rH⁻¹ - r⁻¹) - lapse2 μ δ r) (Icc rH r₀) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc rH r₀)
      (f' := fun r => 2 * c / r ^ 2 - 2 * G μ δ p r / r ^ 2)
    · intro r hr
      have hr' : rH ≤ r := hr.1
      have hrp : 0 < r := hrH.trans_le hr'
      have hl : ContinuousAt (lapse2 μ δ) r := by
        unfold lapse2
        exact (((contAt_δ h hr').const_mul (-2)).rexp).mul (h.einstein_μ r hr').continuousAt
      have hc' : ContinuousAt (fun x : ℝ => 2 * c * (rH⁻¹ - x⁻¹)) r := by
        fun_prop (disch := exact hrp.ne')
      exact (hc'.sub hl).continuousWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hrp : 0 < r := hrH.trans hr.1
      have h1 : HasDerivAt (fun x => 2 * c * (rH⁻¹ - x⁻¹)) (2 * c * (0 - (-(r ^ 2)⁻¹))) r :=
        ((hasDerivAt_const r rH⁻¹).sub (hasDerivAt_inv hrp.ne')).const_mul (2 * c)
      have := h1.sub (lapse2_hasDeriv h hr.1)
      exact (this.congr_deriv (by ring)).hasDerivWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hrp : 0 < r := hrH.trans hr.1
      have hG : G μ δ p r ≤ c := hc ▸ G_mono h (mem_Ici.mpr hr.1.le) (mem_Ici.mpr (hr₀.le))
        hr.2.le
      have : 2 * G μ δ p r / r ^ 2 ≤ 2 * c / r ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      linarith
  have hmono := hH (left_mem_Icc.mpr hr₀.le) (right_mem_Icc.mpr hr₀.le) hr₀.le
  simp only at hmono
  have hl0 : lapse2 μ δ rH = 0 := by unfold lapse2; rw [h.horizon]; ring
  rw [hl0, sub_self, mul_zero, sub_zero] at hmono
  -- so lapse2(r₀) ≤ 2 r₀ lapse2(r₀) (1/rH - 1/r₀)
  have hpos : 0 < lapse2 μ δ r₀ := by unfold lapse2; exact mul_pos (Real.exp_pos _) (h.outside r₀ hr₀)
  rw [hGeq] at hmono
  have key : lapse2 μ δ r₀ * rH ≤ lapse2 μ δ r₀ * (2 * r₀ - 2 * rH) := by
    have e : 2 * (r₀ * lapse2 μ δ r₀) * (rH⁻¹ - r₀⁻¹) = lapse2 μ δ r₀ * (2 * r₀ - 2 * rH) / rH := by
      field_simp
    have h3 : lapse2 μ δ r₀ ≤ lapse2 μ δ r₀ * (2 * r₀ - 2 * rH) / rH := by
      rw [← e]; linarith
    rw [le_div_iff₀ hrH] at h3
    linarith
  have := le_of_mul_le_mul_left key hpos
  linarith

/-! ## Sharpness: Schwarzschild -/

/-- Schwarzschild with horizon `rH`: `μ = 1 - rH/r`, `δ = 0`, vacuum. -/
theorem schwarzschild (rH : ℝ) (hrH : 0 < rH) :
    SecBlackHole (fun r => 1 - rH / r) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) rH ∧
    IsPhotonSphere (fun r => 1 - rH / r) (fun _ => 0) rH (3 / 2 * rH) := by
  refine ⟨⟨hrH, ?_, ?_, ?_, continuousAt_const, continuousAt_const, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    have hr0 : r ≠ 0 := (hrH.trans_le hr).ne'
    have := ((hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_inv hr0).const_mul rH))
    convert this using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp; ring
  · intro r hr; simpa using hasDerivAt_const r (0:ℝ)
  · intro r hr; simpa using hasDerivAt_const r (0:ℝ)
  · show 1 - rH / rH = 0
    rw [div_self hrH.ne']; ring
  · intro r hr
    show 0 < 1 - rH / r
    have : rH / r < 1 := (div_lt_one (hrH.trans hr)).mpr hr
    linarith
  · show (0:ℝ) ≤ -8 * π * rH * 0 + (1 - (1 - rH / rH)) / rH
    rw [div_self hrH.ne']; simp; exact hrH.le
  · intro r _; norm_num
  · intro r _; norm_num
  · linarith
  · -- derivative of (1 - rH/r)/r² vanishes at 3rH/2
    have hr0 : (3 / 2 * rH) ≠ 0 := by positivity
    have hfun : (fun r => lapse2 (fun r => 1 - rH / r) (fun _ => 0) r / r ^ 2)
        = fun r => (1 - rH / r) / r ^ 2 := by
      ext r; simp [lapse2]
    rw [hfun]
    have h1 : HasDerivAt (fun r => 1 - rH / r) (rH / (3 / 2 * rH) ^ 2) (3 / 2 * rH) := by
      have := ((hasDerivAt_const (3 / 2 * rH) (1:ℝ)).sub ((hasDerivAt_inv hr0).const_mul rH))
      convert this using 1
      · ext x; simp [div_eq_mul_inv]
      · field_simp; ring
    have h2 : HasDerivAt (fun r => (1 - rH / r) / r ^ 2)
        _ (3 / 2 * rH) := h1.div (hasDerivAt_pow 2 (3 / 2 * rH)) (by positivity)
    rw [h2.deriv]
    push_cast
    field_simp
    ring

end PhotonSphereSEC

#print axioms PhotonSphereSEC.photonsphere_ge
#print axioms PhotonSphereSEC.schwarzschild
