import Mathlib
open Filter Topology MeasureTheory
open Complex (exp I I_sq)

namespace SmoothPT

/-! ### Definitions for a potential `V : ℝ → ℂ` -/

/-- `ψ` solves `-ψ'' + V ψ = E ψ` on the line, and `φ` is its derivative. -/
def Solves (V : ℝ → ℂ) (E : ℂ) (ψ φ : ℝ → ℂ) : Prop :=
  (∀ x, HasDerivAt ψ (φ x) x) ∧ ∀ x, HasDerivAt φ ((V x - E) * ψ x) x

/-- `E` is a discrete eigenvalue: there is a nonzero solution that vanishes at `±∞`. -/
def IsEigenvalue (V : ℝ → ℂ) (E : ℂ) : Prop :=
  ∃ ψ φ, Solves V E ψ φ ∧ (∃ x, ψ x ≠ 0) ∧ Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ atBot (𝓝 0)

/-- `E = k²`, `k > 0`, is a spectral singularity: some solution is asymptotic to a nonzero multiple
of the outgoing wave on both sides, `exp (ikx)` at `+∞` and `exp (-ikx)` at `-∞`. -/
def IsSpectralSingularity (V : ℝ → ℂ) (k : ℝ) : Prop :=
  0 < k ∧ ∃ ψ φ, Solves V ((k : ℂ) ^ 2) ψ φ ∧ ∃ A B : ℂ, A ≠ 0 ∧ B ≠ 0 ∧
    Tendsto (fun x : ℝ => ψ x * exp (-(I * k * x))) atTop (𝓝 B) ∧
    Tendsto (fun x : ℝ => ψ x * exp (I * k * x)) atBot (𝓝 A)

/-- Coherent perfect absorption: the same with incoming waves. -/
def IsPerfectAbsorption (V : ℝ → ℂ) (k : ℝ) : Prop :=
  0 < k ∧ ∃ ψ φ, Solves V ((k : ℂ) ^ 2) ψ φ ∧ ∃ A B : ℂ, A ≠ 0 ∧ B ≠ 0 ∧
    Tendsto (fun x : ℝ => ψ x * exp (I * k * x)) atTop (𝓝 B) ∧
    Tendsto (fun x : ℝ => ψ x * exp (-(I * k * x))) atBot (𝓝 A)

/-! ### Solutions from a logarithmic derivative -/

/-- `exp (∫₀ˣ L)`. -/
noncomputable def sol (L : ℝ → ℂ) (x : ℝ) : ℂ := exp (∫ y in (0:ℝ)..x, L y)

lemma sol_solves {L V : ℝ → ℂ} {E : ℂ} (h : ∀ x, HasDerivAt L (V x - E - L x ^ 2) x) :
    Solves V E (sol L) (fun x => L x * sol L x) := by
  have hc : Continuous L := continuous_iff_continuousAt.2 fun x => (h x).continuousAt
  have h1 : ∀ x, HasDerivAt (sol L) (L x * sol L x) x := fun x =>
    ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt.cexp).congr_deriv (by rw [sol]; ring)
  exact ⟨h1, fun x => ((h x).mul (h1 x)).congr_deriv (by ring)⟩

/-- If `L - l` is bounded by an integrable function, the solution behaves like `exp (l x)`. -/
lemma sol_top {L : ℝ → ℂ} (hc : Continuous L) {l : ℂ} {C : ℝ}
    (hb : ∀ x : ℝ, 0 < x → ‖L x - l‖ ≤ C * Real.exp (-x)) :
    ∃ B : ℂ, B ≠ 0 ∧ Tendsto (fun x : ℝ => sol L x * exp (-(l * x))) atTop (𝓝 B) := by
  have hi : IntegrableOn (fun x => L x - l) (Set.Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul C)
      (hc.sub continuous_const).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => hb x hx)
  have ht := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  refine ⟨_, Complex.exp_ne_zero _, ((Complex.continuous_exp.tendsto _).comp ht).congr fun x => ?_⟩
  simp only [Function.comp, id, sol]
  rw [← Complex.exp_add, intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)]
  congr 1
  simp; ring

lemma sol_bot {L : ℝ → ℂ} (hc : Continuous L) {l : ℂ} {C : ℝ}
    (hb : ∀ x : ℝ, x < 0 → ‖L x - l‖ ≤ C * Real.exp x) :
    ∃ A : ℂ, A ≠ 0 ∧ Tendsto (fun x : ℝ => sol L x * exp (-(l * x))) atBot (𝓝 A) := by
  obtain ⟨A, hA, h⟩ := sol_top (L := fun x => -L (-x)) (by fun_prop) (l := -l) (C := C)
    (fun x hx => by
      have := hb (-x) (by linarith)
      rwa [show -L (-x) - -l = -(L (-x) - l) by ring, norm_neg])
  refine ⟨A, hA, (h.comp tendsto_neg_atBot_atTop).congr fun x => ?_⟩
  simp only [Function.comp, sol]
  congr 2
  · rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun y => L y),
      neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]
  · push_cast; ring

/-! ### The potential -/

noncomputable def S (x : ℝ) : ℝ := (Real.cosh x)⁻¹
noncomputable def T (x : ℝ) : ℝ := Real.sinh x / Real.cosh x

lemma circ (x : ℝ) : T x ^ 2 + S x ^ 2 = 1 := by
  have := Real.cosh_sq x
  have h := (Real.cosh_pos x).ne'
  rw [S, T]; field_simp; linarith

lemma S_pos (x : ℝ) : 0 < S x := inv_pos.2 (Real.cosh_pos x)
lemma S_neg (x : ℝ) : S (-x) = S x := by simp [S]
lemma T_neg (x : ℝ) : T (-x) = -T x := by simp [T, neg_div]

lemma dS (x : ℝ) : HasDerivAt S (-(S x * T x)) x := by
  have h := (Real.cosh_pos x).ne'
  exact ((Real.hasDerivAt_cosh x).inv h).congr_deriv (by rw [S, T]; field_simp)

lemma dT (x : ℝ) : HasDerivAt T (S x ^ 2) x := by
  have h := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) h).congr_deriv ?_
  have := Real.cosh_sq x
  rw [S]; field_simp; linarith

lemma S_le_exp_neg (x : ℝ) : S x ≤ 2 * Real.exp (-x) := by
  have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [S, inv_le_iff_one_le_mul₀ (Real.cosh_pos x), Real.cosh_eq]
  nlinarith [mul_pos (Real.exp_pos (-x)) (Real.exp_pos (-x))]

lemma S_le_exp (x : ℝ) : S x ≤ 2 * Real.exp x := by
  have := S_le_exp_neg (-x)
  rwa [S_neg, neg_neg] at this

lemma q_pos (y : ℝ) : 0 < 100 * y ^ 4 - 100 * y ^ 2 + 169 := by nlinarith [sq_nonneg (2 * y ^ 2 - 1)]

/-- The even part: positive, smooth, vanishing at infinity. -/
noncomputable def fEven (x : ℝ) : ℝ :=
  S x ^ 2 * (15210000 * S x ^ 8 - 34800000 * S x ^ 6 + 11159800 * S x ^ 4 + 41588000 * S x ^ 2 +
    5942209) / (676 * (100 * S x ^ 4 - 100 * S x ^ 2 + 169) ^ 2)

/-- The odd part. -/
noncomputable def fOdd (x : ℝ) : ℝ :=
  S x * T x * (30000 * S x ^ 8 - 50000 * S x ^ 6 + 306400 * S x ^ 4 - 300700 * S x ^ 2 + 129389) /
    (2 * (100 * S x ^ 4 - 100 * S x ^ 2 + 169) ^ 2)

/-- `V = V₁ fEven + i V₂ fOdd` with `V₁ = -1`, `V₂ = 1`. -/
noncomputable def V (x : ℝ) : ℂ := -(fEven x : ℂ) + I * fOdd x

theorem fEven_even (x : ℝ) : fEven (-x) = fEven x := by simp [fEven, S_neg]
theorem fOdd_odd (x : ℝ) : fOdd (-x) = -fOdd x := by simp [fOdd, S_neg, T_neg]; ring

theorem fEven_pos (x : ℝ) : 0 < fEven x := by
  have h := S_pos x
  have hq := q_pos (S x)
  have h1 : S x ^ 2 ≤ 1 := by nlinarith [circ x, sq_nonneg (T x)]
  unfold fEven
  refine div_pos (mul_pos (by positivity) ?_) (by positivity)
  set y := S x ^ 2 with hy
  have y0 : 0 ≤ y := by positivity
  rw [show S x ^ 8 = y ^ 4 by rw [hy]; ring, show S x ^ 6 = y ^ 3 by rw [hy]; ring,
    show S x ^ 4 = y ^ 2 by rw [hy]; ring]
  have a1 : y ^ 3 ≤ y := by nlinarith [mul_nonneg y0 (by nlinarith : 0 ≤ 1 - y ^ 2)]
  nlinarith [sq_nonneg (y ^ 2), sq_nonneg y]

theorem f_smooth : ContDiff ℝ ⊤ fEven ∧ ContDiff ℝ ⊤ fOdd := by
  have hS : ContDiff ℝ ⊤ S := Real.contDiff_cosh.inv fun x => (Real.cosh_pos x).ne'
  have hT : ContDiff ℝ ⊤ T := Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'
  constructor
  · unfold fEven
    refine ContDiff.div (by fun_prop) (by fun_prop) fun x => ?_
    have := q_pos (S x); positivity
  · unfold fOdd
    refine ContDiff.div (by fun_prop) (by fun_prop) fun x => ?_
    have := q_pos (S x); positivity

lemma S_top : Tendsto S atTop (𝓝 0) := by
  refine squeeze_zero (fun x => (S_pos x).le) S_le_exp_neg ?_
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 2

/-- Both parts vanish at `+∞` (hence, by parity, at `-∞`). -/
theorem f_decay : Tendsto fEven atTop (𝓝 0) ∧ Tendsto fOdd atTop (𝓝 0) := by
  have b : ∀ x, |T x| ≤ 1 := fun x => by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [circ x, sq_nonneg (S x)]
  have h2 := S_top.pow 2
  have h4 := S_top.pow 4
  have h6 := S_top.pow 6
  have h8 := S_top.pow 8
  have hq := (((h4.const_mul 100).sub (h2.const_mul 100)).add_const 169).pow 2
  constructor
  · have h := (h2.mul ((((h8.const_mul 15210000).sub (h6.const_mul 34800000)).add
      (h4.const_mul 11159800)).add (h2.const_mul 41588000) |>.add_const 5942209)).div
      (hq.const_mul 676) (by norm_num)
    norm_num at h
    exact h
  · have h := (S_top.mul ((((h8.const_mul 30000).sub (h6.const_mul 50000)).add
      (h4.const_mul 306400)).sub (h2.const_mul 300700) |>.add_const 129389)).div
      (hq.const_mul 2) (by norm_num)
    norm_num at h
    have h' := h.norm
    rw [norm_zero] at h'
    refine squeeze_zero_norm (fun x => ?_) h'
    have : fOdd x = T x * (S x * (30000 * S x ^ 8 - 50000 * S x ^ 6 + 306400 * S x ^ 4 -
        300700 * S x ^ 2 + 129389) / (2 * (100 * S x ^ 4 - 100 * S x ^ 2 + 169) ^ 2)) := by
      unfold fOdd; ring
    rw [this, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (b x)

/-! ### The two logarithmic derivatives -/

/-- Logarithmic derivative of the bound state. -/
noncomputable def u (x : ℝ) : ℂ :=
  -((156 - 50 * I * (S x * T x * (2 * (S x : ℂ) ^ 2 - 1))) * T x /
    (100 * (S x : ℂ) ^ 4 - 100 * (S x : ℂ) ^ 2 + 169)) - I / 2 * S x

noncomputable def r (x : ℝ) : ℂ :=
  (12 - 5 * I * (2 * (S x : ℂ) ^ 2 - 1)) * (I * S x - T x) / (13 - 10 * (S x * T x))

/-- Logarithmic derivative of the outgoing solution. -/
noncomputable def w (x : ℝ) : ℂ := u x - r x

lemma q_ne (x : ℝ) : 100 * (S x : ℂ) ^ 4 - 100 * (S x : ℂ) ^ 2 + 169 ≠ 0 := by
  have := (q_pos (S x)).ne'
  exact_mod_cast this

lemma e_pos (x : ℝ) : 8 ≤ 13 - 10 * (S x * T x) := by nlinarith [circ x, sq_nonneg (S x - T x)]

lemma e_ne (x : ℝ) : 13 - 10 * ((S x : ℂ) * T x) ≠ 0 := by
  have : 13 - 10 * (S x * T x) ≠ 0 := by have := e_pos x; linarith
  exact_mod_cast this

lemma dSc (x : ℝ) : HasDerivAt (fun x => (S x : ℂ)) (-(S x * T x)) x := by
  simpa using (dS x).ofReal_comp
lemma dTc (x : ℝ) : HasDerivAt (fun x => (T x : ℂ)) ((S x : ℂ) ^ 2) x := by
  simpa using (dT x).ofReal_comp

lemma circ' (x : ℝ) : (T x : ℂ) ^ 2 + (S x : ℂ) ^ 2 - 1 = 0 := by
  rw [sub_eq_zero]; exact_mod_cast circ x

set_option maxHeartbeats 2000000 in
lemma du (x : ℝ) : HasDerivAt u (V x - ((-(144 / 169) : ℝ) : ℂ) - u x ^ 2) x := by
  have hs := dSc x
  have ht := dTc x
  have hw := (hs.mul ht).mul (((hs.pow 2).const_mul 2).sub_const 1)
  have hn := (hw.const_mul (50 * I)).const_sub 156
  have hq := (((hs.pow 4).const_mul 100).sub ((hs.pow 2).const_mul 100)).add_const 169
  have h := (((hn.mul ht).div hq (q_ne x)).neg).sub (hs.const_mul (I / 2))
  refine h.congr_deriv ?_
  have q0 := q_ne x
  have c := circ' x
  rw [← sub_eq_zero]
  simp only [V, u, fEven, fOdd, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  push_cast
  generalize (S x : ℂ) = s at *
  generalize (T x : ℂ) = t at *
  have j : I ^ 2 + 1 = 0 := by rw [I_sq]; ring
  generalize hQ : 100 * s ^ 4 - 100 * s ^ 2 + 169 = Q at q0 ⊢
  trans ((1352*(10000*s^8 + 5000*s^7*t*Complex.I - 5000*s^6*t^2 - 17500*s^6 - 2500*s^5*t*Complex.I + 5000*s^4*t^2 - 14000*s^4 - 38450*s^3*t*Complex.I - 1250*s^2*t^2 + 10125*s^2 + 12025*s*t*Complex.I + 12168)) * (t ^ 2 + s ^ 2 - 1) + (169*s^2*(100*s^4 - 200*s^2*t^2 - 100*s^2 + 100*t^2 + 169)^2) * (I ^ 2 + 1)) /
    (676 * Q ^ 2)
  · field_simp
    subst hQ
    ring
  · rw [c, j]; simp

set_option maxHeartbeats 2000000 in
lemma dr (x : ℝ) : HasDerivAt r (r x ^ 2 - 2 * u x * r x + 1) x := by
  have hs := dSc x
  have ht := dTc x
  have h1 := ((((hs.pow 2).const_mul 2).sub_const 1).const_mul (5 * I)).const_sub 12
  have h := (h1.mul ((hs.const_mul I).sub ht)).div (((hs.mul ht).const_mul 10).const_sub 13) (e_ne x)
  refine h.congr_deriv ?_
  have q0 := q_ne x
  have e0 := e_ne x
  have c := circ' x
  rw [← sub_eq_zero, ← neg_eq_zero]
  simp only [r, u, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  generalize (S x : ℂ) = s at *
  generalize (T x : ℂ) = t at *
  have j : I ^ 2 + 1 = 0 := by rw [I_sq]; ring
  generalize hQ : 100 * s ^ 4 - 100 * s ^ 2 + 169 = Q at q0 ⊢
  generalize hR : 13 - 10 * (s * t) = R at e0 ⊢
  trans ((10000*s^7*t*Complex.I - 20000*s^6*t^2 + 12000*s^6*Complex.I - 5000*s^6 - 15000*s^5*t*Complex.I - 10000*s^5*t - 24000*s^4*t^2*Complex.I + 20000*s^4*t^2 - 12000*s^4*Complex.I - 11900*s^4 - 6900*s^3*t*Complex.I - 2000*s^3*t + 12000*s^2*t^2*Complex.I - 5000*s^2*t^2 + 20280*s^2*Complex.I + 8450*s^2 - 8450*s*t*Complex.I + 23660*s*t - 28561) * (t ^ 2 + s ^ 2 - 1) + (5*(2000*s^10*Complex.I^2 - 2000*s^9*t*Complex.I + 4000*s^8*t^2 - 4000*s^8*Complex.I^2 - 7400*s^8*Complex.I + 1000*s^8 - 4000*s^7*t^3*Complex.I + 5000*s^7*t*Complex.I + 2000*s^7*t + 4000*s^6*t^4 + 5200*s^6*t^2*Complex.I - 5000*s^6*t^2 + 5880*s^6*Complex.I^2 + 11100*s^6*Complex.I + 4500*s^6 + 4000*s^5*t^3*Complex.I - 400*s^5*t^3 - 7380*s^5*t*Complex.I - 6800*s^5*t - 4000*s^4*t^4 - 5200*s^4*t^2*Complex.I + 8260*s^4*t^2 - 3880*s^4*Complex.I^2 - 16206*s^4*Complex.I - 3810*s^4 - 1000*s^3*t^3*Complex.I + 2800*s^3*t^3 + 6070*s^3*t*Complex.I + 68*s^3*t + 1000*s^2*t^4 + 1300*s^2*t^2*Complex.I - 2190*s^2*t^2 + 845*s^2*Complex.I^2 + 6253*s^2*Complex.I + 9295*s^2 - 1300*s*t^3 - 1690*s*t*Complex.I - 4056*s*t + 845*t^2)) * (I ^ 2 + 1)) /
    (Q * R ^ 2)
  · field_simp
    subst hQ hR
    ring
  · rw [c, j]; simp

lemma dw (x : ℝ) : HasDerivAt w (V x - (((5 / 13 : ℝ) : ℂ)) ^ 2 - w x ^ 2) x :=
  ((du x).sub (dr x)).congr_deriv (by rw [w]; push_cast; ring)

lemma u_cont : Continuous u := continuous_iff_continuousAt.2 fun x => (du x).continuousAt
lemma w_cont : Continuous w := continuous_iff_continuousAt.2 fun x => (dw x).continuousAt

/-! ### Exponential approach to the limits -/

lemma T_abs (x : ℝ) : |T x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]; nlinarith [circ x, sq_nonneg (S x)]
lemma S_le_one (x : ℝ) : S x ≤ 1 := by nlinarith [circ x, sq_nonneg (T x), S_pos x]

lemma one_sub_T {x : ℝ} (hx : 0 < x) : 0 ≤ 1 - T x ∧ 1 - T x ≤ S x := by
  have h0 : 0 ≤ T x := div_nonneg (Real.sinh_nonneg_iff.2 hx.le) (Real.cosh_pos x).le
  have h1 := (abs_le.1 (T_abs x)).2
  have := S_pos x
  exact ⟨by linarith, by nlinarith [circ x, S_le_one x]⟩

lemma nS (x : ℝ) : ‖(S x : ℂ)‖ = S x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (S_pos x)]
lemma nT (x : ℝ) : ‖(T x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact T_abs x
lemma nQ (x : ℝ) : ‖2 * (S x : ℂ) ^ 2 - 1‖ ≤ 1 := by
  have : 2 * (S x : ℂ) ^ 2 - 1 = ((2 * S x ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [S_pos x, S_le_one x]

lemma A_bound (x : ℝ) : ‖(156 - 50 * I * (S x * T x * (2 * (S x : ℂ) ^ 2 - 1))) /
    (100 * (S x : ℂ) ^ 4 - 100 * (S x : ℂ) ^ 2 + 169) - 12 / 13‖ ≤ S x := by
  have q0 := q_ne x
  have c := circ' x
  have e : (156 - 50 * I * (S x * T x * (2 * (S x : ℂ) ^ 2 - 1))) /
      (100 * (S x : ℂ) ^ 4 - 100 * (S x : ℂ) ^ 2 + 169) - 12 / 13 =
      S x * (1200 * (S x * (T x * T x)) - 650 * (I * (T x * (2 * (S x : ℂ) ^ 2 - 1)))) /
        ((13 * (100 * S x ^ 4 - 100 * S x ^ 2 + 169) : ℝ) : ℂ) := by
    push_cast
    rw [div_sub_div _ _ q0 (by norm_num), div_eq_div_iff (mul_ne_zero q0 (by norm_num))
      (mul_ne_zero (by norm_num) q0)]
    linear_combination (-(S x : ℂ) ^ 2 * 1200 *
      (13 * (100 * (S x : ℂ) ^ 4 - 100 * (S x : ℂ) ^ 2 + 169))) * c
  have hq : 144 ≤ 100 * S x ^ 4 - 100 * S x ^ 2 + 169 := by nlinarith [sq_nonneg (2 * S x ^ 2 - 1)]
  rw [e, norm_div, norm_mul, nS, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
    div_le_iff₀ (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (S_pos x).le
  have n1 : ‖(S x : ℂ) * (T x * T x)‖ ≤ 1 := by
    rw [norm_mul, norm_mul, nS]
    exact mul_le_one₀ (S_le_one x) (by positivity) (mul_le_one₀ (nT x) (norm_nonneg _) (nT x))
  have n2 : ‖I * ((T x : ℂ) * (2 * (S x : ℂ) ^ 2 - 1))‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul]
    exact mul_le_one₀ (nT x) (norm_nonneg _) (nQ x)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul (1200 : ℂ), norm_mul (650 : ℂ), Complex.norm_ofNat, Complex.norm_ofNat]
  linarith

lemma u_right {x : ℝ} (hx : 0 < x) : ‖u x - (-(12 / 13))‖ ≤ 3 * S x := by
  have hA := A_bound x
  set A := (156 - 50 * I * (S x * T x * (2 * (S x : ℂ) ^ 2 - 1))) /
    (100 * (S x : ℂ) ^ 4 - 100 * (S x : ℂ) ^ 2 + 169) with hAd
  have e : u x - (-(12 / 13)) = -((A - 12 / 13) * T x) + 12 / 13 * ((1 - T x : ℝ) : ℂ) -
      I / 2 * S x := by
    rw [u, hAd]; push_cast; ring
  obtain ⟨t0, t1⟩ := one_sub_T hx
  have n1 : ‖-((A - 12 / 13) * T x)‖ ≤ S x := by
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (nT x)).trans hA
  have n2 : ‖(12 / 13 : ℂ) * ((1 - T x : ℝ) : ℂ)‖ ≤ S x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t0]
    norm_num; linarith
  have n3 : ‖I / 2 * (S x : ℂ)‖ ≤ S x := by
    rw [norm_mul, nS]; norm_num; linarith [S_pos x]
  rw [e]
  have n4 := norm_add_le (-((A - 12 / 13) * T x)) ((12 / 13 : ℂ) * ((1 - T x : ℝ) : ℂ))
  exact (norm_sub_le _ _).trans (by linarith)

lemma u_neg (x : ℝ) : u (-x) = -(starRingEnd ℂ) (u x) := by
  simp only [u, S_neg, T_neg, map_sub, map_neg, map_mul, map_div₀, map_add, map_pow,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_one, Complex.ofReal_neg]
  ring

lemma u_left {x : ℝ} (hx : x < 0) : ‖u x - 12 / 13‖ ≤ 3 * S x := by
  have h := u_right (x := -x) (by linarith)
  have e : u (-x) - (-(12 / 13)) = -(starRingEnd ℂ) (u x - 12 / 13) := by
    rw [u_neg, map_sub, map_div₀, map_ofNat, map_ofNat]; ring
  rwa [e, S_neg, norm_neg, Complex.norm_conj] at h

lemma n0 : ‖((12 + 5 * I) / 13 : ℂ)‖ ≤ 2 := by
  have : ‖(12 + 5 * I : ℂ)‖ ≤ 17 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I]; norm_num
  rw [norm_div, Complex.norm_ofNat]
  linarith

lemma r_bounds (x : ℝ) : ∃ g : ℂ, r x = g * (I * S x - T x) ∧ ‖g‖ ≤ 3 ∧
    ‖g - (12 + 5 * I) / 13‖ ≤ 3 * S x := by
  have e0 := e_ne x
  have ep := e_pos x
  refine ⟨(12 - 5 * I * (2 * (S x : ℂ) ^ 2 - 1)) / (13 - 10 * (S x * T x)), by rw [r]; ring, ?_, ?_⟩
  · have : 13 - 10 * ((S x : ℂ) * T x) = ((13 - 10 * (S x * T x) : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      div_le_iff₀ (by linarith)]
    have : ‖5 * I * (2 * (S x : ℂ) ^ 2 - 1)‖ ≤ 5 := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat]; linarith [nQ x]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_ofNat]; linarith
  · have e : (12 - 5 * I * (2 * (S x : ℂ) ^ 2 - 1)) / (13 - 10 * (S x * T x)) - (12 + 5 * I) / 13 =
        S x * ((120 + 50 * I) * T x - 130 * I * S x) / ((13 * (13 - 10 * (S x * T x)) : ℝ) : ℂ) := by
      push_cast
      rw [div_sub_div _ _ e0 (by norm_num), div_eq_div_iff (mul_ne_zero e0 (by norm_num))
        (mul_ne_zero (by norm_num) e0)]
      ring
    rw [e, norm_div, norm_mul, nS, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      div_le_iff₀ (by linarith)]
    have n1 : ‖(120 + 50 * I) * (T x : ℂ)‖ ≤ 170 := by
      rw [norm_mul]
      have : ‖(120 + 50 * I : ℂ)‖ ≤ 170 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I]; norm_num
      exact (mul_le_of_le_one_right (norm_nonneg _) (nT x)).trans this
    have n2 : ‖130 * I * (S x : ℂ)‖ ≤ 130 := by
      rw [norm_mul, norm_mul, Complex.norm_I, nS, Complex.norm_ofNat]; linarith [S_le_one x]
    have n3 := (norm_sub_le ((120 + 50 * I) * (T x : ℂ)) (130 * I * (S x : ℂ)))
    have := S_pos x
    have k := mul_le_mul_of_nonneg_left (n3.trans (add_le_add n1 n2)) this.le
    refine k.trans ?_
    nlinarith

lemma w_right {x : ℝ} (hx : 0 < x) : ‖w x - I * ((5 / 13 : ℝ) : ℂ)‖ ≤ 22 * Real.exp (-x) := by
  obtain ⟨g, hr, h1, h2⟩ := r_bounds x
  obtain ⟨t0, t1⟩ := one_sub_T hx
  have e : w x - I * ((5 / 13 : ℝ) : ℂ) = (u x - (-(12 / 13))) - g * (I * S x) +
      (g - (12 + 5 * I) / 13) * T x - (12 + 5 * I) / 13 * ((1 - T x : ℝ) : ℂ) := by
    rw [w, hr]; push_cast; ring
  have m1 : ‖g * (I * (S x : ℂ))‖ ≤ 3 * S x := by
    rw [norm_mul, norm_mul, Complex.norm_I, nS, one_mul]
    exact mul_le_mul_of_nonneg_right h1 (S_pos x).le
  have m2 : ‖(g - (12 + 5 * I) / 13) * (T x : ℂ)‖ ≤ 3 * S x := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (nT x)).trans h2
  have m3 : ‖(12 + 5 * I) / 13 * ((1 - T x : ℝ) : ℂ)‖ ≤ 2 * S x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t0]
    exact mul_le_mul n0 t1 t0 (by norm_num)
  rw [e]
  have a1 := norm_sub_le (u x - (-(12 / 13)) - g * (I * S x) + (g - (12 + 5 * I) / 13) * T x)
    ((12 + 5 * I) / 13 * ((1 - T x : ℝ) : ℂ))
  have a2 := norm_add_le (u x - (-(12 / 13)) - g * (I * S x)) ((g - (12 + 5 * I) / 13) * T x)
  have a3 := norm_sub_le (u x - (-(12 / 13))) (g * (I * S x))
  linarith [u_right hx, S_le_exp_neg x]

lemma w_left {x : ℝ} (hx : x < 0) : ‖w x - -(I * ((5 / 13 : ℝ) : ℂ))‖ ≤ 22 * Real.exp x := by
  obtain ⟨g, hr, h1, h2⟩ := r_bounds x
  obtain ⟨t0, t1⟩ := one_sub_T (x := -x) (by linarith)
  rw [T_neg] at t0 t1
  rw [S_neg] at t1
  have e : w x - -(I * ((5 / 13 : ℝ) : ℂ)) = (u x - 12 / 13) - g * (I * S x) +
      (g - (12 + 5 * I) / 13) * T x + (12 + 5 * I) / 13 * ((1 - -T x : ℝ) : ℂ) := by
    rw [w, hr]; push_cast; ring
  have m1 : ‖g * (I * (S x : ℂ))‖ ≤ 3 * S x := by
    rw [norm_mul, norm_mul, Complex.norm_I, nS, one_mul]
    exact mul_le_mul_of_nonneg_right h1 (S_pos x).le
  have m2 : ‖(g - (12 + 5 * I) / 13) * (T x : ℂ)‖ ≤ 3 * S x := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (nT x)).trans h2
  have m3 : ‖(12 + 5 * I) / 13 * ((1 - -T x : ℝ) : ℂ)‖ ≤ 2 * S x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t0]
    exact mul_le_mul n0 t1 t0 (by norm_num)
  rw [e]
  have a1 := norm_add_le (u x - 12 / 13 - g * (I * S x) + (g - (12 + 5 * I) / 13) * T x)
    ((12 + 5 * I) / 13 * ((1 - -T x : ℝ) : ℂ))
  have a2 := norm_add_le (u x - 12 / 13 - g * (I * S x)) ((g - (12 + 5 * I) / 13) * T x)
  have a3 := norm_sub_le (u x - 12 / 13) (g * (I * S x))
  linarith [u_left hx, S_le_exp x]

/-! ### Main theorem -/

lemma exp_top : Tendsto (fun x : ℝ => exp (-(12 / 13) * x)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have e : ∀ x : ℝ, ‖exp (-(12 / 13) * x)‖ = Real.exp (-(12 / 13) * x) := fun x => by
    rw [show (-(12 / 13) * (x : ℂ)) = ((-(12 / 13) * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [e]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))

theorem bound_state : IsEigenvalue V ((-(144 / 169) : ℝ) : ℂ) := by
  refine ⟨_, _, sol_solves du, ⟨0, Complex.exp_ne_zero _⟩, ?_, ?_⟩
  · obtain ⟨B, -, h⟩ := sol_top u_cont (l := -(12 / 13)) (C := 6)
      (fun x hx => (u_right hx).trans (by linarith [S_le_exp_neg x]))
    have := h.mul exp_top
    rw [mul_zero] at this
    refine this.congr fun x => ?_
    rw [mul_assoc, ← Complex.exp_add]; simp
  · obtain ⟨B, -, h⟩ := sol_bot u_cont (l := 12 / 13) (C := 6)
      (fun x hx => (u_left hx).trans (by linarith [S_le_exp x]))
    have := h.mul (exp_top.comp tendsto_neg_atBot_atTop)
    rw [mul_zero] at this
    refine this.congr fun x => ?_
    simp only [Function.comp]
    rw [mul_assoc, ← Complex.exp_add]; simp

theorem spectral_singularity : IsSpectralSingularity V (5 / 13) := by
  obtain ⟨B, hB, h⟩ := sol_top w_cont (fun x hx => w_right hx)
  obtain ⟨A, hA, h'⟩ := sol_bot w_cont (fun x hx => w_left hx)
  refine ⟨by norm_num, _, _, sol_solves dw, A, B, hA, hB, h, h'.congr fun x => ?_⟩
  rw [neg_mul, neg_neg]

/-- PT symmetry. -/
theorem V_pt (x : ℝ) : (starRingEnd ℂ) (V (-x)) = V x := by
  simp [V, fEven_even, fOdd_odd]

/-- Time reversal turns the lasing solution into the absorbing one. -/
theorem perfect_absorption : IsPerfectAbsorption V (5 / 13) := by
  obtain ⟨hk, ψ, φ, ⟨h1, h2⟩, A, B, hA, hB, ht, hb⟩ := spectral_singularity
  generalize (5 / 13 : ℝ) = k at *
  have cj : ∀ f : ℝ → ℂ, ∀ f' : ℂ, ∀ x : ℝ, HasDerivAt f f' (-x) →
      HasDerivAt (fun y => (starRingEnd ℂ) (f (-y))) (-(starRingEnd ℂ) f') x := by
    intro f f' x h
    have h3 := h.scomp x (hasDerivAt_neg x)
    have h4 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h3)
    refine h4.congr_deriv ?_
    simp
  refine ⟨hk, fun x => (starRingEnd ℂ) (ψ (-x)), fun x => -(starRingEnd ℂ) (φ (-x)),
    ⟨fun x => cj _ _ x (h1 (-x)), fun x => ((cj _ _ x (h2 (-x))).neg).congr_deriv ?_⟩,
    (starRingEnd ℂ) B, (starRingEnd ℂ) A, by simpa using hB, by simpa using hA, ?_, ?_⟩
  · rw [map_mul, map_sub, V_pt]; simp
  · refine ((Complex.continuous_conj.tendsto A).comp (hb.comp tendsto_neg_atTop_atBot)).congr
      fun x => ?_
    simp only [Function.comp, map_mul, ← Complex.exp_conj]
    simp
  · refine ((Complex.continuous_conj.tendsto B).comp (ht.comp tendsto_neg_atBot_atTop)).congr
      fun x => ?_
    simp only [Function.comp, map_mul, ← Complex.exp_conj]
    simp

/-- **Smooth counterexample.** `V = -fEven + i fOdd` is smooth, `fEven` is even and positive,
`fOdd` is odd, both vanish at infinity; `V` has the real discrete eigenvalue `-144/169` and,
at the energy `25/169`, a self-dual spectral singularity. -/
theorem smooth_counterexample :
    (ContDiff ℝ ⊤ fEven ∧ ContDiff ℝ ⊤ fOdd) ∧ (∀ x, fEven (-x) = fEven x ∧ 0 < fEven x) ∧
    (∀ x, fOdd (-x) = -fOdd x) ∧ (Tendsto fEven atTop (𝓝 0) ∧ Tendsto fOdd atTop (𝓝 0)) ∧
    IsEigenvalue V ((-(144 / 169) : ℝ) : ℂ) ∧
    IsSpectralSingularity V (5 / 13) ∧ IsPerfectAbsorption V (5 / 13) :=
  ⟨f_smooth, fun x => ⟨fEven_even x, fEven_pos x⟩, fOdd_odd, f_decay, bound_state,
    spectral_singularity, perfect_absorption⟩

end SmoothPT

#print axioms SmoothPT.smooth_counterexample
