import Mathlib

open Real Set

noncomputable section

namespace PhotonSphereSECn

/-- A static spherically symmetric black hole in `n = k + 3` dimensions,
`ds² = -e^{-2δ} μ dt² + μ⁻¹ dr² + r² dΩ²_{n-2}`, with anisotropic matter
`T^μ_ν = diag(-ρ, p, pT, …, pT)`, outer horizon at `rH`. The fields are the Einstein equations
(as in Song–Fu–Cen, arXiv:2601.01451, eqs. (2.20)–(2.21)), conservation `∇_μ T^μ_r = 0`, the
horizon conditions, the null energy condition and the strong energy condition. -/
structure SecBlackHole (k : ℕ) (μ δ ρ p pT : ℝ → ℝ) (rH : ℝ) : Prop where
  k_pos : 1 ≤ k
  rH_pos : 0 < rH
  /-- `μ' = (n-3)(1-μ)/r - 16π r ρ/(n-2)`, for `r ≥ rH`. -/
  einstein_μ : ∀ r, rH ≤ r → HasDerivAt μ (k * (1 - μ r) / r - 16 * π * r * ρ r / (k + 1)) r
  /-- `δ' = -8π r (ρ + p)/((n-2) μ)`, for `r > rH`. -/
  einstein_δ : ∀ r, rH < r → HasDerivAt δ (-8 * π * r * (ρ r + p r) / ((k + 1) * μ r)) r
  /-- Conservation: `p' = -(ρ + p) (ln √(-g_tt))' - (n-2)(p - pT)/r`, where
  `(ln √(-g_tt))' = (μ' - 2δ'μ)/(2μ) = ((n-3)(1-μ)/r + 16π r p/(n-2))/(2μ)`. -/
  conservation : ∀ r, rH < r → HasDerivAt p
    (-(ρ r + p r) * ((k * (1 - μ r) / r + 16 * π * r * p r / (k + 1)) / (2 * μ r))
      - (k + 1) * (p r - pT r) / r) r
  δ_cont : ContinuousAt δ rH
  p_cont : ContinuousAt p rH
  horizon : μ rH = 0
  outside : ∀ r, rH < r → 0 < μ r
  /-- Outer horizon: `μ'(rH) ≥ 0`. -/
  horizon_slope : 0 ≤ k * (1 - μ rH) / rH - 16 * π * rH * ρ rH / (k + 1)
  /-- Null energy condition (radial). -/
  nec : ∀ r, rH ≤ r → 0 ≤ ρ r + p r
  /-- Strong energy condition (`tt` part): `(n-3)ρ + p + (n-2) pT ≥ 0`. -/
  sec : ∀ r, rH < r → 0 ≤ k * ρ r + p r + (k + 1) * pT r

def lapse2 (μ δ : ℝ → ℝ) (r : ℝ) : ℝ := Real.exp (-2 * δ r) * μ r

/-- A photon sphere: a radius outside the horizon where `e^{-2δ}μ/r²` is stationary. -/
def IsPhotonSphere (μ δ : ℝ → ℝ) (rH r₀ : ℝ) : Prop :=
  rH < r₀ ∧ deriv (fun r => lapse2 μ δ r / r ^ 2) r₀ = 0

def Φ (k : ℕ) (μ p : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ k * (k * (1 - μ r) / 2 + 8 * π * r ^ 2 * p r / (k + 1))

/-- Komar mass (up to a constant). -/
def K (k : ℕ) (μ δ p : ℝ → ℝ) (r : ℝ) : ℝ := Real.exp (-δ r) * Φ k μ p r

def G (k : ℕ) (μ δ p : ℝ → ℝ) (r : ℝ) : ℝ := Real.exp (-2 * δ r) * Φ k μ p r

variable {k : ℕ} {μ δ ρ p pT : ℝ → ℝ} {rH : ℝ}

lemma Φ_hasDeriv (h : SecBlackHole k μ δ ρ p pT rH) {r : ℝ} (hr : rH < r) :
    HasDerivAt (Φ k μ p)
      ((k * r ^ (k - 1)) * (k * (1 - μ r) / 2 + 8 * π * r ^ 2 * p r / (k + 1))
        + r ^ k * (k * (-(k * (1 - μ r) / r - 16 * π * r * ρ r / (k + 1))) / 2
          + 8 * π * ((2 * r) * p r + r ^ 2 *
            (-(ρ r + p r) * ((k * (1 - μ r) / r + 16 * π * r * p r / (k + 1)) / (2 * μ r))
              - (k + 1) * (p r - pT r) / r)) / (k + 1))) r := by
  have hμ := h.einstein_μ r hr.le
  have hp := h.conservation r hr
  have h1 : HasDerivAt (fun x => k * (1 - μ x) / 2)
      (k * (-(k * (1 - μ r) / r - 16 * π * r * ρ r / (k + 1))) / 2) r :=
    ((((hasDerivAt_const r (1:ℝ)).sub hμ).const_mul (k:ℝ)).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x => 8 * π * x ^ 2 * p x / (k + 1))
      (8 * π * ((2 * r) * p r + r ^ 2 *
            (-(ρ r + p r) * ((k * (1 - μ r) / r + 16 * π * r * p r / (k + 1)) / (2 * μ r))
              - (k + 1) * (p r - pT r) / r)) / (k + 1)) r := by
    have := ((((hasDerivAt_pow 2 r).mul hp).const_mul (8 * π)).div_const ((k:ℝ) + 1))
    convert this using 1
    · ext x; simp only [Pi.mul_apply]; ring
    · push_cast; ring
  have h3 := (hasDerivAt_pow k r).mul (h1.add h2)
  refine h3.congr_deriv ?_
  have hk := h.k_pos
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Pi.add_apply]

lemma K_hasDeriv (h : SecBlackHole k μ δ ρ p pT rH) {r : ℝ} (hr : rH < r) :
    HasDerivAt (K k μ δ p)
      (Real.exp (-δ r) * (8 * π / (k + 1) * r ^ (k + 1) * (k * ρ r + p r + (k + 1) * pT r))) r := by
  have hδ := h.einstein_δ r hr
  have hμr := h.outside r hr
  have hr0 : 0 < r := h.rH_pos.trans hr
  have hk : 1 ≤ k := h.k_pos
  have he : HasDerivAt (fun x => Real.exp (-δ x))
      (Real.exp (-δ r) * (-(-8 * π * r * (ρ r + p r) / ((k + 1) * μ r)))) r := (hδ.neg).exp
  refine (he.mul (Φ_hasDeriv h hr)).congr_deriv ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold Φ
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

lemma G_eq (r : ℝ) : G k μ δ p r = Real.exp (-δ r) * K k μ δ p r := by
  unfold G K
  rw [← mul_assoc, ← Real.exp_add]; ring_nf

lemma lapse2_hasDeriv (h : SecBlackHole k μ δ ρ p pT rH) {r : ℝ} (hr : rH < r) :
    HasDerivAt (lapse2 μ δ) (2 * G k μ δ p r / r ^ (k + 1)) r := by
  have hδ := h.einstein_δ r hr
  have hμ := h.einstein_μ r hr.le
  have hμr := h.outside r hr
  have hr0 : 0 < r := h.rH_pos.trans hr
  have he : HasDerivAt (fun x => Real.exp (-2 * δ x))
      (Real.exp (-2 * δ r) * (-2 * (-8 * π * r * (ρ r + p r) / ((k + 1) * μ r)))) r :=
    (hδ.const_mul (-2)).exp
  exact (he.mul hμ).congr_deriv (by unfold G Φ; field_simp; ring)

lemma contAt_δ (h : SecBlackHole k μ δ ρ p pT rH) {r : ℝ} (hr : rH ≤ r) : ContinuousAt δ r := by
  rcases hr.lt_or_eq with hr | hr
  · exact (h.einstein_δ r hr).continuousAt
  · exact hr ▸ h.δ_cont

lemma contAt_p (h : SecBlackHole k μ δ ρ p pT rH) {r : ℝ} (hr : rH ≤ r) : ContinuousAt p r := by
  rcases hr.lt_or_eq with hr | hr
  · exact (h.conservation r hr).continuousAt
  · exact hr ▸ h.p_cont

lemma contAt_Φ (h : SecBlackHole k μ δ ρ p pT rH) {r : ℝ} (hr : rH ≤ r) :
    ContinuousAt (Φ k μ p) r := by
  have hμ := (h.einstein_μ r hr).continuousAt
  have hp := contAt_p h hr
  unfold Φ
  fun_prop

lemma K_mono (h : SecBlackHole k μ δ ρ p pT rH) : MonotoneOn (K k μ δ p) (Ici rH) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici rH)
    (f' := fun r => Real.exp (-δ r) * (8 * π / (k + 1) * r ^ (k + 1) * (k * ρ r + p r + (k + 1) * pT r)))
  · intro r hr
    exact (((contAt_δ h hr).neg.rexp).mul (contAt_Φ h hr)).continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    exact (K_hasDeriv h hr).hasDerivWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    have := h.sec r hr
    have : 0 < r := h.rH_pos.trans hr
    positivity

lemma Φ_horizon_nonneg (h : SecBlackHole k μ δ ρ p pT rH) : 0 ≤ Φ k μ p rH := by
  have hs := h.horizon_slope
  have hn := h.nec rH le_rfl
  have hr := h.rH_pos
  rw [h.horizon] at hs
  unfold Φ
  rw [h.horizon]
  have e : (k:ℝ) * (1 - 0) / 2 + 8 * π * rH ^ 2 * p rH / (k + 1)
      = rH / 2 * ((k:ℝ) * (1 - 0) / rH - 16 * π * rH * ρ rH / (k + 1))
        + 8 * π * rH ^ 2 * (ρ rH + p rH) / (k + 1) := by
    field_simp; ring
  rw [e]
  have := pi_pos
  positivity

lemma K_nonneg (h : SecBlackHole k μ δ ρ p pT rH) {r : ℝ} (hr : rH ≤ r) : 0 ≤ K k μ δ p r := by
  have hK : K k μ δ p rH ≤ K k μ δ p r := K_mono h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr
  have h0 : 0 ≤ K k μ δ p rH := mul_nonneg (Real.exp_pos _).le (Φ_horizon_nonneg h)
  linarith

lemma G_mono (h : SecBlackHole k μ δ ρ p pT rH) : MonotoneOn (G k μ δ p) (Ici rH) := by
  intro a ha b hb hab
  rw [G_eq, G_eq]
  have hKa := K_nonneg h ha
  have hK := K_mono h ha hb hab
  -- e^{-δ} is non-decreasing on [rH, ∞) by the null energy condition
  have hδ : δ b ≤ δ a := by
    have : AntitoneOn δ (Ici rH) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici rH)
        (f' := fun r => -8 * π * r * (ρ r + p r) / ((k + 1) * μ r))
      · intro r hr; exact (contAt_δ h hr).continuousWithinAt
      · intro r hr; rw [interior_Ici] at hr; exact (h.einstein_δ r hr).hasDerivWithinAt
      · intro r hr
        rw [interior_Ici] at hr
        have h1 := h.nec r hr.le
        have h2 := h.outside r hr
        have h3 : 0 < r := h.rH_pos.trans hr
        have : 0 ≤ 8 * π * r * (ρ r + p r) / ((k + 1) * μ r) := by positivity
        have e : -8 * π * r * (ρ r + p r) / ((k + 1) * μ r) = -(8 * π * r * (ρ r + p r) / ((k + 1) * μ r)) := by ring
        rw [e]; linarith
    exact this ha hb hab
  have he : Real.exp (-δ a) ≤ Real.exp (-δ b) := Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul he hK hKa (Real.exp_pos _).le

/-- **Main theorem (n = k + 3 dimensions).** Under the null and strong energy conditions, every
photon sphere satisfies `(n-1) rH^{n-3} ≤ 2 r₀^{n-3}`, i.e. `r₀ ≥ ((n-1)/2)^{1/(n-3)} rH`. -/
theorem photonsphere_ge (h : SecBlackHole k μ δ ρ p pT rH) {r₀ : ℝ}
    (hps : IsPhotonSphere μ δ rH r₀) : ((k:ℝ) + 2) * rH ^ k ≤ 2 * r₀ ^ k := by
  obtain ⟨hr₀, hd⟩ := hps
  have hrH := h.rH_pos
  have hk : 1 ≤ k := h.k_pos
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hr₀p : 0 < r₀ := hrH.trans hr₀
  have hq : HasDerivAt (fun r => lapse2 μ δ r / r ^ 2)
      ((2 * G k μ δ p r₀ / r₀ ^ (k + 1) * r₀ ^ 2 - lapse2 μ δ r₀ * (2 * r₀)) / (r₀ ^ 2) ^ 2) r₀ := by
    have := (lapse2_hasDeriv h hr₀).div (hasDerivAt_pow 2 r₀) (by positivity)
    convert this using 1; push_cast; ring
  rw [hq.deriv] at hd
  have hGeq : G k μ δ p r₀ = r₀ ^ k * lapse2 μ δ r₀ := by
    have h' : 2 * G k μ δ p r₀ / r₀ ^ (k + 1) * r₀ ^ 2 - lapse2 μ δ r₀ * (2 * r₀) = 0 := by
      rcases div_eq_zero_iff.mp hd with h1 | h1
      · exact h1
      · exact absurd h1 (by positivity)
    rw [pow_succ] at h'
    field_simp at h'
    have h'' : r₀ * (G k μ δ p r₀ - r₀ ^ k * lapse2 μ δ r₀) = 0 := by linear_combination h' / 2
    rcases mul_eq_zero.mp h'' with h1 | h1
    · exact absurd h1 hr₀p.ne'
    · linarith
  generalize hc : G k μ δ p r₀ = c at hGeq
  have hH : MonotoneOn (fun r => 2 * c * ((rH ^ k)⁻¹ - (r ^ k)⁻¹) / k - lapse2 μ δ r) (Icc rH r₀) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc rH r₀)
      (f' := fun r => 2 * c * (0 - -(k * r ^ (k - 1) / (r ^ k) ^ 2)) / k - 2 * G k μ δ p r / r ^ (k + 1))
    · intro r hr
      have hr' : rH ≤ r := hr.1
      have hrp : 0 < r := hrH.trans_le hr'
      have hl : ContinuousAt (lapse2 μ δ) r := by
        unfold lapse2
        exact (((contAt_δ h hr').const_mul (-2)).rexp).mul (h.einstein_μ r hr').continuousAt
      have hrk : r ^ k ≠ 0 := by positivity
      have hc' : ContinuousAt (fun x : ℝ => 2 * c * ((rH ^ k)⁻¹ - (x ^ k)⁻¹) / k) r := by
        fun_prop (disch := exact hrk)
      exact (hc'.sub hl).continuousWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hrp : 0 < r := hrH.trans hr.1
      have h1 : HasDerivAt (fun x => 2 * c * ((rH ^ k)⁻¹ - (x ^ k)⁻¹) / k)
          (2 * c * (0 - -(k * r ^ (k - 1) / (r ^ k) ^ 2)) / k) r := by
        have hp := (hasDerivAt_pow k r).inv (by positivity)
        have := (((hasDerivAt_const r (rH ^ k)⁻¹).sub hp).const_mul (2 * c)).div_const (k:ℝ)
        convert this using 1
        push_cast; ring
      exact (h1.sub (lapse2_hasDeriv h hr.1)).hasDerivWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hrp : 0 < r := hrH.trans hr.1
      have hG : G k μ δ p r ≤ c := hc ▸ G_mono h (mem_Ici.mpr hr.1.le) (mem_Ici.mpr hr₀.le) hr.2.le
      have e : 2 * c * (0 - -(k * r ^ (k - 1) / (r ^ k) ^ 2)) / k = 2 * c / r ^ (k + 1) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        field_simp
        ring
      rw [e]
      have : 2 * G k μ δ p r / r ^ (k + 1) ≤ 2 * c / r ^ (k + 1) := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      linarith
  have hmono := hH (left_mem_Icc.mpr hr₀.le) (right_mem_Icc.mpr hr₀.le) hr₀.le
  simp only at hmono
  have hl0 : lapse2 μ δ rH = 0 := by unfold lapse2; rw [h.horizon]; ring
  rw [hl0, sub_self, mul_zero, zero_div, sub_zero] at hmono
  have hpos : 0 < lapse2 μ δ r₀ := by unfold lapse2; exact mul_pos (Real.exp_pos _) (h.outside r₀ hr₀)
  rw [hGeq] at hmono
  set L := lapse2 μ δ r₀
  have hrHk : 0 < rH ^ k := by positivity
  have hr₀k : 0 < r₀ ^ k := by positivity
  have e : 2 * (r₀ ^ k * L) * ((rH ^ k)⁻¹ - (r₀ ^ k)⁻¹) / k = L * (2 * r₀ ^ k - 2 * rH ^ k) / (k * rH ^ k) := by
    field_simp
  rw [e] at hmono
  have h3 : L ≤ L * (2 * r₀ ^ k - 2 * rH ^ k) / (k * rH ^ k) := by linarith
  rw [le_div_iff₀ (by positivity)] at h3
  have key : L * (k * rH ^ k) ≤ L * (2 * r₀ ^ k - 2 * rH ^ k) := by linarith
  have := le_of_mul_le_mul_left key hpos
  linarith

end PhotonSphereSECn

#print axioms PhotonSphereSECn.photonsphere_ge
