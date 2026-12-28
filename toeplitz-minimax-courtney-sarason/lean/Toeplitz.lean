import Mathlib
open MeasureTheory intervalIntegral
open scoped ENNReal Real

noncomputable section
namespace CS
section Part1
open Complex

/-- Fourier coefficient on `[-π, π]` (normalised Lebesgue measure). -/
def fc (f : ℝ → ℂ) (m : ℤ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ θ in (-π)..π, f θ * exp (-(m : ℂ) * θ * I)

/-- `f` induces the self-adjoint Toeplitz matrix with entries `a (j - k)`, `0 ≤ j, k ≤ N`:
its Fourier coefficients of index `|m| ≤ N` are the `a m`. -/
def Induces (N : ℕ) (a : ℤ → ℂ) (f : ℝ → ℂ) : Prop :=
  IntervalIntegrable f volume (-π) π ∧ ∀ m : ℤ, |m| ≤ N → fc f m = a m

/-- Courtney–Sarason's `c_A`: the least `L∞` norm of a function inducing `A`. -/
def cA (N : ℕ) (a : ℤ → ℂ) : ℝ≥0∞ :=
  ⨅ (f : ℝ → ℂ) (_ : Induces N a f), eLpNorm f ∞ (volume.restrict (Set.Ioc (-π) π))

lemma integral_mul_exp (f : ℝ → ℂ) (m : ℤ) :
    ∫ θ in (-π)..π, f θ * exp (-(m : ℂ) * θ * I) = 2 * π * fc f m := by
  unfold fc
  have : (2 * π : ℂ) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  rw [← mul_assoc, mul_one_div_cancel this, one_mul]

lemma intInt_mul_exp {f : ℝ → ℂ} (hf : IntervalIntegrable f volume (-π) π) (c : ℂ) :
    IntervalIntegrable (fun θ : ℝ => f θ * exp (c * θ * I)) volume (-π) π := by
  apply hf.mul_continuousOn
  exact (Continuous.continuousOn (by fun_prop))

lemma cos_eq_exp (x : ℝ) : ((Real.cos x : ℝ) : ℂ) = (exp (x * I) + exp (-(x : ℂ) * I)) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]

/-- `∫ f(θ) cos(nθ) dθ = π (f̂(n) + f̂(-n))`. -/
lemma integral_mul_cos {f : ℝ → ℂ} (hf : IntervalIntegrable f volume (-π) π) (n : ℤ) :
    ∫ θ in (-π)..π, f θ * ((Real.cos (n * θ) : ℝ) : ℂ) = π * (fc f n + fc f (-n)) := by
  have h1 := integral_mul_exp f n
  have h2 := integral_mul_exp f (-n)
  have e : ∀ θ : ℝ, f θ * ((Real.cos (n * θ) : ℝ) : ℂ)
      = (f θ * exp (-((-n : ℤ) : ℂ) * θ * I) + f θ * exp (-(n : ℂ) * θ * I)) / 2 := by
    intro θ; rw [cos_eq_exp]; push_cast; ring_nf
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (intInt_mul_exp hf _)
    (intInt_mul_exp hf _), h1, h2]
  ring


/-- A real cosine polynomial `T θ = Σ_{j ≤ M} τ j cos (k j θ)`. -/
def trig (τ : ℕ → ℝ) (M k : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 1), τ j * Real.cos (((k * j : ℕ) : ℝ) * θ)

lemma continuous_trig (τ : ℕ → ℝ) (M k : ℕ) : Continuous (trig τ M k) := by
  unfold trig; fun_prop

lemma integral_mul_trig {N M k : ℕ} (hk : k * M ≤ N) {a b : ℤ → ℂ}
    (hb : ∀ j : ℕ, j ≤ M → b ((k * j : ℕ) : ℤ) = a j ∧ b (-((k * j : ℕ) : ℤ)) = a (-(j : ℤ)))
    (τ : ℕ → ℝ) {f : ℝ → ℂ} (hf : Induces N b f) :
    ∫ θ in (-π)..π, f θ * ((trig τ M k θ : ℝ) : ℂ)
      = π * ∑ j ∈ Finset.range (M + 1), (τ j : ℂ) * (a j + a (-(j : ℤ))) := by
  unfold trig
  push_cast
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e : ∀ θ : ℝ, f θ * ((τ j : ℂ) * Complex.cos ((k : ℂ) * (j : ℂ) * θ))
        = (τ j : ℂ) * (f θ * ((Real.cos (((k * j : ℕ) : ℤ) * θ) : ℝ) : ℂ)) := by
      intro θ; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_mul_cos hf.1]
    have hle : |(((k * j : ℕ) : ℤ))| ≤ (N : ℤ) := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast le_trans (Nat.mul_le_mul_left k hjM) hk
    have hle' : |(-((k * j : ℕ) : ℤ))| ≤ (N : ℤ) := by rwa [abs_neg]
    rw [hf.2 _ hle, hf.2 _ hle', (hb j hjM).1, (hb j hjM).2]
    ring
  · intro j _
    have e : (fun θ : ℝ => f θ * ((τ j : ℂ) * Complex.cos ((k : ℂ) * (j : ℂ) * θ)))
        = fun θ => f θ * (((τ j * Real.cos (((k * j : ℕ) : ℝ) * θ)) : ℝ) : ℂ) := by
      funext θ; push_cast; ring
    rw [e]
    exact hf.1.mul_continuousOn (Continuous.continuousOn (by fun_prop))

/-- The duality lower bound: if every inducer `f` of `b` satisfies `∫ f T = P`,
then `c_A ≥ ‖P‖ / ∫ |T|`. -/
lemma le_cA {N : ℕ} {b : ℤ → ℂ} {T : ℝ → ℝ} (hT : Continuous T) {P : ℂ}
    (hP : ∀ f, Induces N b f → ∫ θ in (-π)..π, f θ * ((T θ : ℝ) : ℂ) = P)
    (hpos : 0 < ∫ θ in (-π)..π, |T θ|) :
    ENNReal.ofReal (‖P‖ / ∫ θ in (-π)..π, |T θ|) ≤ cA N b := by
  unfold cA
  refine le_iInf₂ (fun f hf => ?_)
  set μ := volume.restrict (Set.Ioc (-π) π)
  by_cases htop : eLpNorm f ∞ μ = ⊤
  · rw [htop]; exact le_top
  set K := (eLpNorm f ∞ μ).toReal
  have hae : ∀ᵐ θ ∂μ, ‖f θ‖ ≤ K := by
    have h := ae_le_eLpNormEssSup (f := f) (μ := μ)
    have hm : AEStronglyMeasurable f μ := hf.1.1.aestronglyMeasurable
    rw [← eLpNorm_exponent_top hm] at h
    filter_upwards [h] with θ hθ
    have := ENNReal.toReal_mono htop hθ
    simpa using this
  have hae' : ∀ᵐ θ ∂volume, θ ∈ Set.Ioc (-π) π → ‖f θ * ((T θ : ℝ) : ℂ)‖ ≤ K * |T θ| := by
    rw [ae_restrict_iff' measurableSet_Ioc] at hae
    filter_upwards [hae] with θ hθ hmem
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hθ hmem) (abs_nonneg _)
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le hpi hae'
    ((hT.abs.const_smul K).intervalIntegrable _ _)
  rw [hP f hf, intervalIntegral.integral_const_mul] at hbound
  have hK : ‖P‖ / (∫ θ in (-π)..π, |T θ|) ≤ K := by
    rw [div_le_iff₀ hpos]; exact hbound
  calc ENNReal.ofReal (‖P‖ / ∫ θ in (-π)..π, |T θ|) ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal hK
    _ = eLpNorm f ∞ μ := ENNReal.ofReal_toReal htop

end Part1
open Real

/-! ### Scaling: `∫_{-π}^{π} |T(kθ)| = ∫_{-π}^{π} |T(θ)|` -/

lemma trig_k (τ : ℕ → ℝ) (M k : ℕ) (θ : ℝ) : trig τ M k θ = trig τ M 1 (k * θ) := by
  unfold trig; refine Finset.sum_congr rfl (fun j _ => ?_); push_cast; ring_nf

lemma periodic_abs_trig (τ : ℕ → ℝ) (M : ℕ) :
    Function.Periodic (fun θ => |trig τ M 1 θ|) (2 * π) := by
  intro θ
  show |trig τ M 1 (θ + 2 * π)| = |trig τ M 1 θ|
  have h : trig τ M 1 (θ + 2 * π) = trig τ M 1 θ := by
    unfold trig; refine Finset.sum_congr rfl (fun j _ => ?_)
    have : ((1 * j : ℕ) : ℝ) * (θ + 2 * π) = ((1 * j : ℕ) : ℝ) * θ + (j : ℤ) * (2 * π) := by
      push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  rw [h]

lemma integral_abs_trig_k (τ : ℕ → ℝ) (M k : ℕ) (hk : 1 ≤ k) :
    ∫ θ in (-π)..π, |trig τ M k θ| = ∫ θ in (-π)..π, |trig τ M 1 θ| := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp_rw [trig_k τ M k]
  rw [intervalIntegral.integral_comp_mul_left (fun θ => |trig τ M 1 θ|) hk0]
  have hper := periodic_abs_trig τ M
  have hint : ∀ t₁ t₂ : ℝ, IntervalIntegrable (fun θ => |trig τ M 1 θ|) volume t₁ t₂ :=
    fun _ _ => ((continuous_trig τ M 1).abs).intervalIntegrable _ _
  have h1 := hper.intervalIntegral_add_zsmul_eq (k : ℤ) (k * -π) hint
  have e1 : (k : ℝ) * -π + (k : ℤ) • (2 * π) = k * π := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e1] at h1
  rw [h1, hper.intervalIntegral_add_eq (k * -π) (-π)]
  have e2 : -π + 2 * π = π := by ring
  rw [e2, zsmul_eq_mul, smul_eq_mul]; push_cast
  field_simp

/-! ### Pieces -/

lemma integral_abs_piece {T F : ℝ → ℝ} (hT : Continuous T) (hF : ∀ x, HasDerivAt F (T x) x)
    {a b σ : ℝ} (hab : a ≤ b) (hσ : σ = 1 ∨ σ = -1) (hs : ∀ x ∈ Set.Icc a b, 0 ≤ σ * T x) :
    ∫ x in a..b, |T x| = σ * (F b - F a) := by
  have e : ∀ x ∈ Set.uIcc a b, |T x| = σ * T x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have := hs x hx
    rcases hσ with h | h <;> subst h
    · rw [one_mul] at this ⊢; exact abs_of_nonneg this
    · rw [neg_one_mul] at this ⊢; rw [abs_of_nonpos (by linarith)]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hT.intervalIntegrable _ _)]

lemma cos_ge_of_abs_le {θ β : ℝ} (hβ : β ≤ π) (h : |θ| ≤ β) : cos β ≤ cos θ := by
  rw [← Real.cos_abs θ]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hβ h

lemma cos_le_of_le_abs {θ β : ℝ} (hβ : 0 ≤ β) (hθ : |θ| ≤ π) (h : β ≤ |θ|) : cos θ ≤ cos β := by
  rw [← Real.cos_abs θ]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hβ hθ h

/-! ### The constants `c = cos(π/12)`, `s = sin(π/12)` -/

lemma c_sq : cos (π / 12) ^ 2 = (2 + √3) / 4 := by
  have h := Real.cos_sq (π / 12)
  have : 2 * (π / 12) = π / 6 := by ring
  rw [this, Real.cos_pi_div_six] at h; linarith

lemma s_sq : sin (π / 12) ^ 2 = (2 - √3) / 4 := by
  have := Real.sin_sq_add_cos_sq (π / 12); rw [c_sq] at this; linarith

lemma c_pos : 0 < cos (π / 12) := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
lemma s_pos : 0 < sin (π / 12) := Real.sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])

lemma sqrt3_bounds : 1.73205 < √3 ∧ √3 < 1.73206 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma c_bounds : 0.96592 < cos (π / 12) ∧ cos (π / 12) < 0.96593 := by
  have h := c_sq; have hp := c_pos; have ⟨h1, h2⟩ := sqrt3_bounds
  constructor <;> nlinarith

lemma s_bounds : 0.25881 < sin (π / 12) ∧ sin (π / 12) < 0.25882 := by
  have h := s_sq; have hp := s_pos; have ⟨h1, h2⟩ := sqrt3_bounds
  constructor <;> nlinarith

/-! ### Base case `M = 3` -/

/-- `t₃ θ = cos θ (cos² θ - c²)`, zeros at `±π/12, ±π/2, ±11π/12`. -/
def τ3 : ℕ → ℝ := fun j => if j = 1 then 3 / 4 - cos (π / 12) ^ 2 else if j = 3 then 1 / 4 else 0

lemma trig_τ3 (θ : ℝ) : trig τ3 3 1 θ = cos θ ^ 3 - cos (π / 12) ^ 2 * cos θ := by
  unfold trig τ3
  simp [Finset.sum_range_succ]
  have h3 : cos (3 * θ) = 4 * cos θ ^ 3 - 3 * cos θ := Real.cos_three_mul θ
  rw [h3]; ring

def G3 (θ : ℝ) : ℝ := sin θ - sin θ ^ 3 / 3 - cos (π / 12) ^ 2 * sin θ

lemma hasDerivAt_G3 (x : ℝ) :
    HasDerivAt G3 (cos x ^ 3 - cos (π / 12) ^ 2 * cos x) x := by
  have h := (((Real.hasDerivAt_sin x).sub (((Real.hasDerivAt_sin x).pow 3).div_const 3)).sub
    ((Real.hasDerivAt_sin x).const_mul (cos (π / 12) ^ 2)))
  convert h using 1
  · funext y; simp [G3]
  · have := Real.sin_sq_add_cos_sq x
    norm_num
    linear_combination (cos x) * this

lemma cos_11 : cos (11 * π / 12) = - cos (π / 12) := by
  rw [show 11 * π / 12 = π - π / 12 by ring, Real.cos_pi_sub]
lemma sin_11 : sin (11 * π / 12) = sin (π / 12) := by
  rw [show 11 * π / 12 = π - π / 12 by ring, Real.sin_pi_sub]

lemma integral_abs_t3 :
    ∫ θ in (-π)..π, |trig τ3 3 1 θ| = 16 / 3 * sin (π / 12) ^ 3 - 4 * sin (π / 12) ^ 2 + 4 / 3 := by
  simp_rw [trig_τ3]
  set T : ℝ → ℝ := fun θ => cos θ ^ 3 - cos (π / 12) ^ 2 * cos θ with hTdef
  have hT : Continuous T := by fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ => |T θ|) volume a b :=
    fun a b => hT.abs.intervalIntegrable a b
  have hpi := pi_pos
  have c0 := c_pos
  have hc := c_bounds
  -- pieces
  have p1 : ∫ θ in (-π)..(-(11 * π / 12)), |T θ| = (-1) * (G3 (-(11 * π / 12)) - G3 (-π)) := by
    refine integral_abs_piece hT hasDerivAt_G3 (by linarith) (Or.inr rfl) (fun x hx => ?_)
    have hx' : |x| ≤ π := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h1 : cos x ≤ - cos (π / 12) := by
      rw [← cos_11]; apply cos_le_of_le_abs (by linarith) hx'
      rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
    simp only [hTdef]; nlinarith [mul_self_nonneg (cos x + cos (π / 12))]
  have p2 : ∫ θ in (-(11 * π / 12))..(-(π / 2)), |T θ| = 1 * (G3 (-(π / 2)) - G3 (-(11 * π / 12))) := by
    refine integral_abs_piece hT hasDerivAt_G3 (by linarith) (Or.inl rfl) (fun x hx => ?_)
    have hx' : |x| ≤ π := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hax : |x| = -x := abs_of_nonpos (by linarith [hx.2])
    have h1 : - cos (π / 12) ≤ cos x := by
      rw [← cos_11]; apply cos_ge_of_abs_le (by linarith); rw [hax]; linarith [hx.1]
    have h2 : cos x ≤ 0 := by
      rw [← Real.cos_pi_div_two]; apply cos_le_of_le_abs (by linarith) hx'; rw [hax]; linarith [hx.2]
    simp only [hTdef]; nlinarith [mul_nonneg (neg_nonneg.mpr h2) (by linarith : 0 ≤ cos x + cos (π / 12))]
  have p3 : ∫ θ in (-(π / 2))..(-(π / 12)), |T θ| = (-1) * (G3 (-(π / 12)) - G3 (-(π / 2))) := by
    refine integral_abs_piece hT hasDerivAt_G3 (by linarith) (Or.inr rfl) (fun x hx => ?_)
    have hx' : |x| ≤ π := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hax : |x| = -x := abs_of_nonpos (by linarith [hx.2])
    have h1 : cos x ≤ cos (π / 12) := by
      apply cos_le_of_le_abs (by linarith) hx'; rw [hax]; linarith [hx.2]
    have h2 : 0 ≤ cos x := by
      rw [← Real.cos_pi_div_two]; apply cos_ge_of_abs_le (by linarith); rw [hax]; linarith [hx.1]
    simp only [hTdef]; nlinarith [mul_nonneg h2 (by linarith : 0 ≤ cos (π / 12) - cos x)]
  have p4 : ∫ θ in (-(π / 12))..(π / 12), |T θ| = 1 * (G3 (π / 12) - G3 (-(π / 12))) := by
    refine integral_abs_piece hT hasDerivAt_G3 (by linarith) (Or.inl rfl) (fun x hx => ?_)
    have h1 : cos (π / 12) ≤ cos x := by
      apply cos_ge_of_abs_le (by linarith); rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    simp only [hTdef]; nlinarith [mul_nonneg (by linarith : 0 ≤ cos x) (by linarith : 0 ≤ cos x - cos (π / 12))]
  have p5 : ∫ θ in (π / 12)..(π / 2), |T θ| = (-1) * (G3 (π / 2) - G3 (π / 12)) := by
    refine integral_abs_piece hT hasDerivAt_G3 (by linarith) (Or.inr rfl) (fun x hx => ?_)
    have hx' : |x| ≤ π := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hax : |x| = x := abs_of_nonneg (by linarith [hx.1])
    have h1 : cos x ≤ cos (π / 12) := by
      apply cos_le_of_le_abs (by linarith) hx'; rw [hax]; linarith [hx.1]
    have h2 : 0 ≤ cos x := by
      rw [← Real.cos_pi_div_two]; apply cos_ge_of_abs_le (by linarith); rw [hax]; linarith [hx.2]
    simp only [hTdef]; nlinarith [mul_nonneg h2 (by linarith : 0 ≤ cos (π / 12) - cos x)]
  have p6 : ∫ θ in (π / 2)..(11 * π / 12), |T θ| = 1 * (G3 (11 * π / 12) - G3 (π / 2)) := by
    refine integral_abs_piece hT hasDerivAt_G3 (by linarith) (Or.inl rfl) (fun x hx => ?_)
    have hx' : |x| ≤ π := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hax : |x| = x := abs_of_nonneg (by linarith [hx.1])
    have h1 : - cos (π / 12) ≤ cos x := by
      rw [← cos_11]; apply cos_ge_of_abs_le (by linarith); rw [hax]; linarith [hx.2]
    have h2 : cos x ≤ 0 := by
      rw [← Real.cos_pi_div_two]; apply cos_le_of_le_abs (by linarith) hx'; rw [hax]; linarith [hx.1]
    simp only [hTdef]; nlinarith [mul_nonneg (neg_nonneg.mpr h2) (by linarith : 0 ≤ cos x + cos (π / 12))]
  have p7 : ∫ θ in (11 * π / 12)..π, |T θ| = (-1) * (G3 π - G3 (11 * π / 12)) := by
    refine integral_abs_piece hT hasDerivAt_G3 (by linarith) (Or.inr rfl) (fun x hx => ?_)
    have hx' : |x| ≤ π := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h1 : cos x ≤ - cos (π / 12) := by
      rw [← cos_11]; apply cos_le_of_le_abs (by linarith) hx'
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
    simp only [hTdef]; nlinarith [mul_self_nonneg (cos x + cos (π / 12))]
  show ∫ θ in (-π)..π, |T θ| = _
  have hsum : ∫ θ in (-π)..π, |T θ| =
      (∫ θ in (-π)..(-(11 * π / 12)), |T θ|) + (∫ θ in (-(11 * π / 12))..(-(π / 2)), |T θ|)
      + (∫ θ in (-(π / 2))..(-(π / 12)), |T θ|) + (∫ θ in (-(π / 12))..(π / 12), |T θ|)
      + (∫ θ in (π / 12)..(π / 2), |T θ|) + (∫ θ in (π / 2)..(11 * π / 12), |T θ|)
      + (∫ θ in (11 * π / 12)..π, |T θ|) := by
    simp only [integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  rw [hsum, p1, p2, p3, p4, p5, p6, p7]
  have sn : ∀ y, sin (-y) = - sin y := Real.sin_neg
  unfold G3
  rw [sn, sn, sn, sn, sin_11, Real.sin_pi, Real.sin_pi_div_two]
  have hs2 := Real.sin_sq_add_cos_sq (π / 12)
  linear_combination (4 - 8 * sin (π / 12)) * hs2

/-! ### Base case `M = 2` -/

/-- `t₂ θ = (cos θ - c)(cos θ + 1/2)`, zeros at `±π/12, ±2π/3`. -/
def τ2 : ℕ → ℝ := fun j =>
  if j = 0 then (1 - cos (π / 12)) / 2 else if j = 1 then 1 / 2 - cos (π / 12) else if j = 2 then 1 / 2 else 0

lemma trig_τ2 (θ : ℝ) : trig τ2 2 1 θ = (cos θ - cos (π / 12)) * (cos θ + 1 / 2) := by
  unfold trig τ2
  simp [Finset.sum_range_succ]
  rw [Real.cos_two_mul]; ring

def F2 (θ : ℝ) : ℝ := (1 - cos (π / 12)) / 2 * θ + (1 / 2 - cos (π / 12)) * sin θ + sin (2 * θ) / 4

lemma hasDerivAt_F2 (x : ℝ) :
    HasDerivAt F2 ((cos x - cos (π / 12)) * (cos x + 1 / 2)) x := by
  have h2 : HasDerivAt (fun y => sin (2 * y)) (cos (2 * x) * 2) x := by
    have := (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    simp only [mul_one] at this
    exact this
  have h := (((hasDerivAt_id x).const_mul ((1 - cos (π / 12)) / 2)).add
    ((Real.hasDerivAt_sin x).const_mul (1 / 2 - cos (π / 12)))).add (h2.div_const 4)
  convert h using 1
  · funext y; simp [F2]
  · rw [Real.cos_two_mul]; simp; ring

lemma F2_neg (x : ℝ) : F2 (-x) = - F2 x := by
  unfold F2; rw [Real.sin_neg, show 2 * -x = -(2 * x) by ring, Real.sin_neg]; ring

lemma cos_2pi3 : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

lemma integral_abs_t2 :
    ∫ θ in (-π)..π, |trig τ2 2 1 θ| = 2 * F2 π + 4 * F2 (π / 12) - 4 * F2 (2 * π / 3) := by
  simp_rw [trig_τ2]
  set T : ℝ → ℝ := fun θ => (cos θ - cos (π / 12)) * (cos θ + 1 / 2) with hTdef
  show ∫ θ in (-π)..π, |T θ| = _
  have hT : Continuous T := by fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ => |T θ|) volume a b :=
    fun a b => hT.abs.intervalIntegrable a b
  have hpi := pi_pos
  have hc := c_bounds
  have p1 : ∫ θ in (-π)..(-(2 * π / 3)), |T θ| = 1 * (F2 (-(2 * π / 3)) - F2 (-π)) := by
    refine integral_abs_piece hT hasDerivAt_F2 (by linarith) (Or.inl rfl) (fun x hx => ?_)
    have hx' : |x| ≤ π := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h1 : cos x ≤ -1 / 2 := by
      rw [← cos_2pi3]; apply cos_le_of_le_abs (by linarith) hx'
      rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
    simp only [hTdef]; nlinarith [mul_nonneg (by linarith : 0 ≤ cos (π / 12) - cos x) (by linarith : 0 ≤ -1/2 - cos x)]
  have p2 : ∫ θ in (-(2 * π / 3))..(-(π / 12)), |T θ| = (-1) * (F2 (-(π / 12)) - F2 (-(2 * π / 3))) := by
    refine integral_abs_piece hT hasDerivAt_F2 (by linarith) (Or.inr rfl) (fun x hx => ?_)
    have hx' : |x| ≤ π := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hax : |x| = -x := abs_of_nonpos (by linarith [hx.2])
    have h1 : -1 / 2 ≤ cos x := by
      rw [← cos_2pi3]; apply cos_ge_of_abs_le (by linarith); rw [hax]; linarith [hx.1]
    have h2 : cos x ≤ cos (π / 12) := by
      apply cos_le_of_le_abs (by linarith) hx'; rw [hax]; linarith [hx.2]
    simp only [hTdef]; nlinarith [mul_nonneg (by linarith : 0 ≤ cos (π / 12) - cos x) (by linarith : 0 ≤ cos x + 1/2)]
  have p3 : ∫ θ in (-(π / 12))..(π / 12), |T θ| = 1 * (F2 (π / 12) - F2 (-(π / 12))) := by
    refine integral_abs_piece hT hasDerivAt_F2 (by linarith) (Or.inl rfl) (fun x hx => ?_)
    have h1 : cos (π / 12) ≤ cos x := by
      apply cos_ge_of_abs_le (by linarith); rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    simp only [hTdef]; nlinarith [mul_nonneg (by linarith : 0 ≤ cos x - cos (π / 12)) (by linarith : 0 ≤ cos x + 1/2)]
  have p4 : ∫ θ in (π / 12)..(2 * π / 3), |T θ| = (-1) * (F2 (2 * π / 3) - F2 (π / 12)) := by
    refine integral_abs_piece hT hasDerivAt_F2 (by linarith) (Or.inr rfl) (fun x hx => ?_)
    have hx' : |x| ≤ π := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hax : |x| = x := abs_of_nonneg (by linarith [hx.1])
    have h1 : -1 / 2 ≤ cos x := by
      rw [← cos_2pi3]; apply cos_ge_of_abs_le (by linarith); rw [hax]; linarith [hx.2]
    have h2 : cos x ≤ cos (π / 12) := by
      apply cos_le_of_le_abs (by linarith) hx'; rw [hax]; linarith [hx.1]
    simp only [hTdef]; nlinarith [mul_nonneg (by linarith : 0 ≤ cos (π / 12) - cos x) (by linarith : 0 ≤ cos x + 1/2)]
  have p5 : ∫ θ in (2 * π / 3)..π, |T θ| = 1 * (F2 π - F2 (2 * π / 3)) := by
    refine integral_abs_piece hT hasDerivAt_F2 (by linarith) (Or.inl rfl) (fun x hx => ?_)
    have hx' : |x| ≤ π := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h1 : cos x ≤ -1 / 2 := by
      rw [← cos_2pi3]; apply cos_le_of_le_abs (by linarith) hx'
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
    simp only [hTdef]; nlinarith [mul_nonneg (by linarith : 0 ≤ cos (π / 12) - cos x) (by linarith : 0 ≤ -1/2 - cos x)]
  have hsum : ∫ θ in (-π)..π, |T θ| =
      (∫ θ in (-π)..(-(2 * π / 3)), |T θ|) + (∫ θ in (-(2 * π / 3))..(-(π / 12)), |T θ|)
      + (∫ θ in (-(π / 12))..(π / 12), |T θ|) + (∫ θ in (π / 12)..(2 * π / 3), |T θ|)
      + (∫ θ in (2 * π / 3)..π, |T θ|) := by
    simp only [integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  rw [hsum, p1, p2, p3, p4, p5, F2_neg, F2_neg, F2_neg]
  ring

lemma integral_abs_t2_lt :
    ∫ θ in (-π)..π, |trig τ2 2 1 θ| < 2 * (5 * cos (π / 12) - 1) / 3 := by
  rw [integral_abs_t2]
  unfold F2
  have e1 : sin (2 * (π / 12)) = 1 / 2 := by rw [show 2 * (π / 12) = π / 6 by ring, Real.sin_pi_div_six]
  have e2 : sin (2 * (2 * π / 3)) = -(√3 / 2) := by
    rw [show 2 * (2 * π / 3) = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have e3 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have e4 : sin (2 * π) = 0 := Real.sin_two_pi
  rw [e1, e2, e3, e4, Real.sin_pi]
  have hc := c_bounds; have hs := s_bounds; have h3 := sqrt3_bounds
  have hp1 := Real.pi_gt_d2; have hp2 := Real.pi_lt_d2
  nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - cos (π / 12)) pi_pos]

lemma integral_abs_t3_lt :
    √2 * ∫ θ in (-π)..π, |trig τ3 3 1 θ| < √3 := by
  rw [integral_abs_t3]
  have hs := s_bounds; have h3 := sqrt3_bounds
  have h2 : √2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2' : 0 < √2 := by positivity
  have hI : 16 / 3 * sin (π / 12) ^ 3 - 4 * sin (π / 12) ^ 2 + 4 / 3 < 1.1579 := by nlinarith
  have hI' : 0 < 16 / 3 * sin (π / 12) ^ 3 - 4 * sin (π / 12) ^ 2 + 4 / 3 := by nlinarith
  nlinarith

lemma integral_abs_t2_pos : 0 < ∫ θ in (-π)..π, |trig τ2 2 1 θ| := by
  rw [integral_abs_t2]
  unfold F2
  have e1 : sin (2 * (π / 12)) = 1 / 2 := by rw [show 2 * (π / 12) = π / 6 by ring, Real.sin_pi_div_six]
  have e2 : sin (2 * (2 * π / 3)) = -(√3 / 2) := by
    rw [show 2 * (2 * π / 3) = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have e3 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have e4 : sin (2 * π) = 0 := Real.sin_two_pi
  rw [e1, e2, e3, e4, Real.sin_pi]
  have hc := c_bounds; have hs := s_bounds; have h3 := sqrt3_bounds
  have hp1 := Real.pi_gt_d2; have hp2 := Real.pi_lt_d2
  nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - cos (π / 12)) pi_pos]

lemma integral_abs_t3_pos : 0 < ∫ θ in (-π)..π, |trig τ3 3 1 θ| := by
  rw [integral_abs_t3]
  have hs := s_bounds
  nlinarith

/-! ### Assembling the lower bound -/

lemma ratio_bound {N M k : ℕ} (hk1 : 1 ≤ k) (hk : k * M ≤ N) {a b : ℤ → ℂ}
    (hb : ∀ j : ℕ, j ≤ M → b ((k * j : ℕ) : ℤ) = a j ∧ b (-((k * j : ℕ) : ℤ)) = a (-(j : ℤ)))
    (τ : ℕ → ℝ) {r p : ℝ} (hr : 0 < r)
    (hp : ‖(π : ℂ) * ∑ j ∈ Finset.range (M + 1), (τ j : ℂ) * (a j + a (-(j : ℤ)))‖ = p)
    (hpos : 0 < ∫ θ in (-π)..π, |trig τ M 1 θ|)
    (hlt : π / 2 * r * ∫ θ in (-π)..π, |trig τ M 1 θ| < p) :
    ENNReal.ofReal (π / 2 * r) < cA N b := by
  have h := le_cA (continuous_trig τ M k) (fun f hf => integral_mul_trig hk hb τ hf)
    (by rw [integral_abs_trig_k τ M k hk1]; exact hpos)
  rw [integral_abs_trig_k τ M k hk1, hp] at h
  refine lt_of_lt_of_le ?_ h
  have hp0 : 0 < p := lt_of_le_of_lt (by have := pi_pos; positivity) hlt
  rw [ENNReal.ofReal_lt_ofReal_iff (div_pos hp0 hpos)]
  rw [lt_div_iff₀ hpos]; exact hlt

/-! ### Matrix part -/

open Matrix

/-- The `(N+1) × (N+1)` Toeplitz matrix with entries `a (j - k)`. -/
def toep (N : ℕ) (a : ℤ → ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun j l => a ((j : ℤ) - (l : ℤ))

lemma qf_gram {n m : Type*} [Fintype n] [Fintype m] (D : Matrix m n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((D.conjTranspose * D) *ᵥ x) = ((∑ i, ‖(D *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

lemma qf_self {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℂ) :
    star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  have := qf_gram (1 : Matrix n n ℂ) x
  simpa using this

/-- If `r I - A = α DᴴD` and `r I + A = β EᴴE` with `α, β ≥ 0`, then `|x* A x| ≤ r ‖x‖²`. -/
lemma qf_bound {n m m' : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype m']
    (A : Matrix n n ℂ) {r α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (D : Matrix m n ℂ) (E : Matrix m' n ℂ)
    (h1 : (r : ℂ) • (1 : Matrix n n ℂ) - A = (α : ℂ) • (D.conjTranspose * D))
    (h2 : (r : ℂ) • (1 : Matrix n n ℂ) + A = (β : ℂ) • (E.conjTranspose * E)) (x : n → ℂ) :
    ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ r * ∑ i, ‖x i‖ ^ 2 := by
  set S := ∑ i, ‖x i‖ ^ 2
  set d := ∑ i, ‖(D *ᵥ x) i‖ ^ 2
  set e := ∑ i, ‖(E *ᵥ x) i‖ ^ 2
  have hd : 0 ≤ d := Finset.sum_nonneg (fun _ _ => by positivity)
  have he : 0 ≤ e := Finset.sum_nonneg (fun _ _ => by positivity)
  have k1 : star x ⬝ᵥ (((r : ℂ) • (1 : Matrix n n ℂ) - A) *ᵥ x) = (r : ℂ) * S - star x ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      qf_self]; simp [S]
  have k2 : star x ⬝ᵥ (((r : ℂ) • (1 : Matrix n n ℂ) + A) *ᵥ x) = (r : ℂ) * S + star x ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      qf_self]; simp [S]
  rw [h1, Matrix.smul_mulVec, dotProduct_smul, qf_gram] at k1
  rw [h2, Matrix.smul_mulVec, dotProduct_smul, qf_gram] at k2
  rw [show (∑ i, ‖(D *ᵥ x) i‖ ^ 2) = d from rfl] at k1
  rw [show (∑ i, ‖(E *ᵥ x) i‖ ^ 2) = e from rfl] at k2
  have hQ : star x ⬝ᵥ (A *ᵥ x) = ((r * S - α * d : ℝ) : ℂ) := by
    push_cast; simp only [smul_eq_mul] at k1; linear_combination k1
  have hQ' : ((r * S - α * d : ℝ) : ℂ) = ((β * e - r * S : ℝ) : ℂ) := by
    rw [← hQ]; push_cast; simp only [smul_eq_mul] at k2; linear_combination (-1 : ℂ) * k2
  have hQ'' : r * S - α * d = β * e - r * S := by exact_mod_cast hQ'
  rw [hQ, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [mul_nonneg hα hd, mul_nonneg hβ he]

/-! ### The family for `M = 2` and the block structure -/

/-- Coefficients `b(0) = -1/3`, `b(±k) = -2/3`, `b(±2k) = 2/3`, zero otherwise. -/
def bk (k : ℕ) : ℤ → ℂ := fun m =>
  if m = 0 then -1 / 3 else if m = k ∨ m = -(k : ℤ) then -2 / 3
  else if m = 2 * k ∨ m = -(2 * (k : ℤ)) then 2 / 3 else 0

/-- Row `c` of `D` has `1, -1, 1` in the columns `c, c + k, c + 2k`. -/
def Dk (N k : ℕ) : Matrix (Fin k) (Fin (N + 1)) ℂ := fun c j =>
  if (j : ℕ) = c then 1 else if (j : ℕ) = c + k then -1 else if (j : ℕ) = c + 2 * k then 1 else 0

lemma Dk_zero {N k : ℕ} (c : Fin k) (j : Fin (N + 1)) (hc : (c : ℕ) ≠ (j : ℕ) % k) :
    Dk N k c j = 0 := by
  unfold Dk
  have hc' := c.2
  split_ifs with h1 h2 h3
  · exfalso; apply hc; rw [h1, Nat.mod_eq_of_lt hc']
  · exfalso; apply hc; rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hc']
  · exfalso; apply hc; rw [h3, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc']
  · rfl

lemma toep_bk {N k : ℕ} (hk : 1 ≤ k) (hN : N < 3 * k) :
    toep N (bk k) = -(1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
      + (2 / 3 : ℂ) • ((Dk N k).conjTranspose * Dk N k) := by
  ext j l
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (⟨(j : ℕ) % k, Nat.mod_lt _ (by omega)⟩ : Fin k)]
  · obtain ⟨r, q, hr, hq, hj, hjr⟩ : ∃ r q, r < k ∧ q < 3 ∧ (j : ℕ) = r + k * q ∧ (j : ℕ) % k = r := by
      refine ⟨_, _, Nat.mod_lt _ (by omega), ?_, (Nat.mod_add_div (j : ℕ) k).symm, rfl⟩
      rw [Nat.div_lt_iff_lt_mul (by omega)]; have := j.2; omega
    have hl := l.2
    simp only [toep, bk, Dk, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.one_apply,
      Fin.ext_iff, hjr]
    interval_cases q <;> split_ifs <;> (try (exfalso; omega)) <;>
      (simp only [star_one, star_neg, star_zero, smul_eq_mul]; norm_num)
  · intro c _ hc
    rw [Matrix.conjTranspose_apply, Dk_zero c j (fun h => hc (Fin.ext h)), star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Zero extension of a vector to `ℕ`. -/
def Xe {N : ℕ} (x : Fin (N + 1) → ℂ) (n : ℕ) : ℂ := if h : n < N + 1 then x ⟨n, h⟩ else 0

lemma sum_ind {N : ℕ} (x : Fin (N + 1) → ℂ) (n : ℕ) :
    ∑ j : Fin (N + 1), (if (j : ℕ) = n then x j else 0) = Xe x n := by
  unfold Xe
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨n, h⟩ : Fin (N + 1))]
    · simp
    · intro b _ hb; rw [if_neg]; intro h'; exact hb (Fin.ext h')
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [if_neg]; intro h'; have := j.2; omega

lemma Dk_mulVec {N k : ℕ} (hk : 1 ≤ k) (x : Fin (N + 1) → ℂ) (c : Fin k) :
    (Dk N k *ᵥ x) c = Xe x c - Xe x (c + k) + Xe x (c + 2 * k) := by
  rw [← sum_ind, ← sum_ind, ← sum_ind, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold Dk
  split_ifs <;> first | (exfalso; omega) | simp

lemma norm_sq_three (a b c : ℂ) : ‖a - b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a - b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    calc ‖a - b + c‖ ≤ ‖a - b‖ + ‖c‖ := norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by linarith [norm_sub_le a b]
  have h0 : 0 ≤ ‖a - b + c‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖),
    norm_nonneg a, norm_nonneg b, norm_nonneg c]

lemma sum_Dk_le {N k : ℕ} (hk : 1 ≤ k) (hN : N < 3 * k) (x : Fin (N + 1) → ℂ) :
    ∑ c, ‖(Dk N k *ᵥ x) c‖ ^ 2 ≤ 3 * ∑ j, ‖x j‖ ^ 2 := by
  have hS : ∑ j, ‖x j‖ ^ 2 = ∑ n ∈ Finset.range (k + k + k), ‖Xe x n‖ ^ 2 := by
    rw [show ∑ j, ‖x j‖ ^ 2 = ∑ n ∈ Finset.range (N + 1), ‖Xe x n‖ ^ 2 by
      rw [← Fin.sum_univ_eq_sum_range (fun n => ‖Xe x n‖ ^ 2)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [Xe, j.2]]
    refine Finset.sum_subset (fun n hn => by simp only [Finset.mem_range] at hn ⊢; omega) (fun n _ hn => ?_)
    rw [Finset.mem_range] at hn
    simp [Xe, hn]
  rw [hS, Finset.sum_range_add, Finset.sum_range_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun c => 3 * (‖Xe x c‖ ^ 2 + ‖Xe x (k + c)‖ ^ 2 + ‖Xe x (k + k + c)‖ ^ 2))]
  refine Finset.sum_le_sum (fun c _ => ?_)
  rw [Dk_mulVec hk]
  have := norm_sq_three (Xe x c) (Xe x (c + k)) (Xe x (c + 2 * k))
  rw [show (c : ℕ) + k = k + c by ring, show (c : ℕ) + 2 * k = k + k + c by ring] at this ⊢
  exact this

lemma qf_bk {N k : ℕ} (hk : 1 ≤ k) (hN : N < 3 * k) (x : Fin (N + 1) → ℂ) :
    ‖star x ⬝ᵥ (toep N (bk k) *ᵥ x)‖ ≤ 1 * ∑ i, ‖x i‖ ^ 2 := by
  rw [toep_bk hk hN, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_neg, dotProduct_smul, qf_self, qf_gram]
  have hd := sum_Dk_le hk hN x
  have hd0 : 0 ≤ ∑ c, ‖(Dk N k *ᵥ x) c‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  rw [smul_eq_mul, show -((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) + 2 / 3 * ((∑ c, ‖(Dk N k *ᵥ x) c‖ ^ 2 : ℝ) : ℂ)
    = ((-(∑ i, ‖x i‖ ^ 2) + 2 / 3 * ∑ c, ‖(Dk N k *ᵥ x) c‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-! ### The base matrix for `N = 3` -/

def a3 : ℤ → ℂ := fun m => if m = 1 ∨ m = -1 then -1 else if m = 3 ∨ m = -3 then 1 else 0

lemma a3_sq : toep 3 a3 * toep 3 a3 = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toep, a3, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma a3_herm : (toep 3 a3).conjTranspose = toep 3 a3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toep, a3, Matrix.conjTranspose_apply] <;> norm_num

lemma a3_cert (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) :
    ((√2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - σ • toep 3 a3 =
      ((1 / (2 * √2) : ℝ) : ℂ) • ((((√2 : ℝ) : ℂ) • 1 - σ • toep 3 a3).conjTranspose *
        (((√2 : ℝ) : ℂ) • 1 - σ • toep 3 a3)) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have hσs : star σ = σ := by rcases hσ with h | h <;> simp [h]
  set s : ℂ := ((√2 : ℝ) : ℂ) with hsdef
  have hs2 : s * s = 2 := by
    rw [hsdef, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs2; norm_num at hs2
  have hst : star s = s := by rw [hsdef]; exact Complex.conj_ofReal _
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, a3_herm, hst, hσs]
  have hexp : (s • (1 : Matrix (Fin 4) (Fin 4) ℂ) - σ • toep 3 a3) * (s • 1 - σ • toep 3 a3)
      = (s * s + σ * σ * 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (2 * s * σ) • toep 3 a3 := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      a3_sq, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, hs2, hσ2, show ((1 / (2 * √2) : ℝ) : ℂ) = 1 / (2 * s) by rw [hsdef]; push_cast; ring]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  linear_combination ((1 : Matrix (Fin 4) (Fin 4) ℂ) i j) * hs2

lemma qf_a3 (x : Fin 4 → ℂ) :
    ‖star x ⬝ᵥ (toep 3 a3 *ᵥ x)‖ ≤ √2 * ∑ i, ‖x i‖ ^ 2 := by
  have h1 := a3_cert 1 (Or.inl rfl)
  have h2 := a3_cert (-1) (Or.inr rfl)
  rw [one_smul] at h1
  rw [neg_smul, one_smul, sub_neg_eq_add] at h2
  exact qf_bound (toep 3 a3) (by positivity) (by positivity) _ _ h1 h2 x

/-! ### Main theorem -/

lemma bk_hb {k : ℕ} (hk1 : 1 ≤ k) : ∀ j : ℕ, j ≤ 2 →
    bk k ((k * j : ℕ) : ℤ) = bk 1 j ∧ bk k (-((k * j : ℕ) : ℤ)) = bk 1 (-(j : ℤ)) := by
  intro j hj
  interval_cases j <;> constructor <;> unfold bk <;> push_cast <;> split_ifs <;>
    first | rfl | (exfalso; simp at *; done) | (exfalso; omega) | norm_num

lemma lower_bk {N k : ℕ} (hk1 : 1 ≤ k) (hk : k * 2 ≤ N) :
    ENNReal.ofReal (π / 2 * 1) < cA N (bk k) := by
  have hc := c_bounds
  refine ratio_bound hk1 hk (bk_hb hk1) τ2 one_pos (p := π * ((5 * cos (π / 12) - 1) / 3)) ?_
    integral_abs_t2_pos ?_
  · rw [show (π : ℂ) * ∑ j ∈ Finset.range (2 + 1), (τ2 j : ℂ) * (bk 1 j + bk 1 (-(j : ℤ)))
        = ((π * ((5 * cos (π / 12) - 1) / 3) : ℝ) : ℂ) by
      simp [Finset.sum_range_succ, τ2, bk]; push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos pi_pos (by linarith [hc.1]))]
  · have := integral_abs_t2_lt
    nlinarith [pi_pos]

lemma lower_a3 : ENNReal.ofReal (π / 2 * √2) < cA 3 a3 := by
  have hc := c_sq
  refine ratio_bound (k := 1) le_rfl (by norm_num) (a := a3)
    (fun j _ => by simp) τ3 (by positivity) (p := π * (√3 / 2)) ?_ integral_abs_t3_pos ?_
  · rw [show (π : ℂ) * ∑ j ∈ Finset.range (3 + 1), (τ3 j : ℂ) * (a3 j + a3 (-(j : ℤ)))
        = ((π * (√3 / 2)) : ℝ) by
      simp [Finset.sum_range_succ, τ3, a3]; push_cast
      have hcC : Complex.cos ((π : ℂ) / 12) ^ 2 = (2 + (√3 : ℂ)) / 4 := by
        have := congrArg (fun x : ℝ => (x : ℂ)) hc; push_cast at this; exact this
      rw [hcC]; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  · have := integral_abs_t3_lt
    nlinarith [pi_pos]

/-- **Courtney–Sarason, Question 1.** For every `N ≥ 2` there is a non-zero self-adjoint
`(N+1) × (N+1)` Toeplitz matrix `A = (a (j - k))` and `r > 0` with `|x* A x| ≤ r ‖x‖²` for all `x`
(so `‖A‖ ≤ r`) and `c_A > (π/2) r`; hence `c_A / ‖A‖ > π/2`. -/
theorem courtney_sarason_q1 (N : ℕ) (hN : 2 ≤ N) :
    ∃ a : ℤ → ℂ, (∀ m, a (-m) = star (a m)) ∧ (∃ m : ℤ, |m| ≤ N ∧ a m ≠ 0) ∧
      ∃ r > 0, (∀ x : Fin (N + 1) → ℂ, ‖star x ⬝ᵥ (toep N a *ᵥ x)‖ ≤ r * ∑ i, ‖x i‖ ^ 2) ∧
        ENNReal.ofReal (π / 2 * r) < cA N a := by
  by_cases h3 : N = 3
  · subst h3
    refine ⟨a3, fun m => ?_, ⟨1, by norm_num, by simp [a3]⟩, √2, by positivity, qf_a3, lower_a3⟩
    unfold a3; split_ifs <;> first | (exfalso; omega) | simp
  · have hk1 : 1 ≤ N / 2 := by omega
    have hk : N / 2 * 2 ≤ N := Nat.div_mul_le_self N 2
    have h3k : N < 3 * (N / 2) := by omega
    refine ⟨bk (N / 2), fun m => ?_, ⟨0, by simp, by simp [bk]⟩, 1, one_pos,
      qf_bk hk1 h3k, lower_bk hk1 hk⟩
    unfold bk; split_ifs <;> first | (exfalso; omega) | simp

/-! ### From the quadratic form to the operator norm -/

lemma opnorm_of_qf {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.conjTranspose = A) {r : ℝ} (hr : 0 < r)
    (hq : ∀ x : n → ℂ, ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ r * ∑ i, ‖x i‖ ^ 2) (x : n → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ r ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  set y := A *ᵥ x with hy
  set X := ∑ i, ‖x i‖ ^ 2
  set Y := ∑ i, ‖y i‖ ^ 2
  set t : ℝ := 1 / r with ht
  have ht0 : 0 < t := by positivity
  have hsym : ∀ v w : n → ℂ, star v ⬝ᵥ (A *ᵥ w) = star (A *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hA]
  have hxy : star x ⬝ᵥ (A *ᵥ y) = (Y : ℂ) := by rw [hsym, ← hy, qf_self]
  have hyx : star y ⬝ᵥ (A *ᵥ x) = (Y : ℂ) := by rw [← hy, qf_self]
  have hstar : star (t : ℂ) = t := Complex.conj_ofReal _
  have key : star (x + (t : ℂ) • y) ⬝ᵥ (A *ᵥ (x + (t : ℂ) • y))
      - star (x - (t : ℂ) • y) ⬝ᵥ (A *ᵥ (x - (t : ℂ) • y)) = ((4 * t * Y : ℝ) : ℂ) := by
    simp only [star_add, star_sub, star_smul, hstar, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, hxy, hyx, smul_eq_mul]
    push_cast; ring
  have hpar : ∀ (a b : n → ℂ), ∑ i, ‖(a + b) i‖ ^ 2 + ∑ i, ‖(a - b) i‖ ^ 2
      = 2 * ∑ i, ‖a i‖ ^ 2 + 2 * ∑ i, ‖b i‖ ^ 2 := by
    intro a b
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    have := parallelogram_law_with_norm ℝ (a i) (b i)
    nlinarith [this]
  have hsm : ∑ i, ‖((t : ℂ) • y) i‖ ^ 2 = t ^ 2 * Y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    ring
  have h1 := hq (x + (t : ℂ) • y)
  have h2 := hq (x - (t : ℂ) • y)
  have hP := hpar x ((t : ℂ) • y)
  rw [hsm] at hP
  have h4 : 4 * t * Y ≤ r * (2 * X + 2 * (t ^ 2 * Y)) := by
    have := norm_sub_le (star (x + (t : ℂ) • y) ⬝ᵥ (A *ᵥ (x + (t : ℂ) • y)))
      (star (x - (t : ℂ) • y) ⬝ᵥ (A *ᵥ (x - (t : ℂ) • y)))
    rw [key, Complex.norm_real, Real.norm_eq_abs] at this
    have hY : 0 ≤ Y := Finset.sum_nonneg (fun _ _ => by positivity)
    rw [abs_of_nonneg (by positivity)] at this
    nlinarith
  have hrt : r * t = 1 := by rw [ht]; field_simp
  have hY : 0 ≤ Y := Finset.sum_nonneg (fun _ _ => by positivity)
  -- multiply by r: 4Y ≤ 2 r² X + 2 Y
  have h5 : 4 * (r * t) * Y ≤ r * (r * (2 * X)) + 2 * (r * t) * (r * t) * Y := by nlinarith
  rw [hrt] at h5
  nlinarith

/-- Operator-norm form: `‖A x‖₂ ≤ r ‖x‖₂` (squared) for the matrices of the main theorem. -/
theorem courtney_sarason_q1' (N : ℕ) (hN : 2 ≤ N) :
    ∃ a : ℤ → ℂ, (toep N a).conjTranspose = toep N a ∧ (∃ m : ℤ, |m| ≤ N ∧ a m ≠ 0) ∧
      ∃ r > 0, (∀ x : Fin (N + 1) → ℂ, ∑ i, ‖(toep N a *ᵥ x) i‖ ^ 2 ≤ r ^ 2 * ∑ i, ‖x i‖ ^ 2) ∧
        ENNReal.ofReal (π / 2 * r) < cA N a := by
  obtain ⟨a, ha, hne, r, hr, hq, hc⟩ := courtney_sarason_q1 N hN
  have hH : (toep N a).conjTranspose = toep N a := by
    ext j l
    simp only [Matrix.conjTranspose_apply, toep]
    rw [show ((l : ℤ) - j) = -((j : ℤ) - l) by ring, ha, star_star]
  exact ⟨a, hH, hne, r, hr, fun x => opnorm_of_qf _ hH hr hq x, hc⟩

end CS
