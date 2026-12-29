import Mathlib

/-!
AI-assisted proof (Claude).
The improper isotropic kernels of L. Ambrogioni, "Stationarity without mean reversion in improper
Gaussian processes" (ICML 2024), are conditionally positive definite in every dimension.
-/

open Real MeasureTheory Finset
open scoped Matrix InnerProductSpace

namespace ImproperKernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The isotropic kernel `s(x, y) = F ‖x - y‖` is positive (semi)definite on `E`. -/
def PD (E : Type*) [NormedAddCommGroup E] (F : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → E) (u : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, u i * u j * F ‖x i - x j‖

/-- The isotropic kernel `s(x, y) = F ‖x - y‖` is conditionally positive definite on `E`
(Definition 5.1 of the paper): `uᵀ S u ≥ 0` for every finite matrix `S` of the kernel and every
`u` orthogonal to the constant vector. (Symmetry of `S` is automatic, since `‖x - y‖ = ‖y - x‖`.) -/
def CPD (E : Type*) [NormedAddCommGroup E] (F : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → E) (u : Fin n → ℝ), ∑ i, u i = 0 →
    0 ≤ ∑ i, ∑ j, u i * u j * F ‖x i - x j‖

/-! ### The Gaussian kernel -/

lemma inner_pow_nonneg {n : ℕ} (x : Fin n → E) (v : Fin n → ℝ) (m : ℕ) :
    0 ≤ ∑ i, ∑ j, v i * v j * (⟪x i, x j⟫_ℝ) ^ m := by
  have key : (Matrix.of fun i j => (⟪x i, x j⟫_ℝ) ^ m).PosSemidef := by
    induction m with
    | zero =>
      have := Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin n => (1:ℝ))
      convert this using 1
      ext i j; simp [Matrix.vecMulVec_apply]
    | succ m ih =>
      have := ih.hadamard (Matrix.posSemidef_gram ℝ x)
      convert this using 1
      ext i j
      simp [Matrix.hadamard_apply, Matrix.gram_apply, pow_succ]
  have := key.dotProduct_mulVec_nonneg v
  convert this using 1
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, star_trivial]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    ring

lemma gauss_pd {c : ℝ} (hc : 0 ≤ c) : PD E (fun r => exp (-(c * r ^ 2))) := by
  intro n x u
  set v : Fin n → ℝ := fun i => u i * exp (-(c * ‖x i‖ ^ 2)) with hv
  have e : ∀ i j, u i * u j * exp (-(c * ‖x i - x j‖ ^ 2)) =
      v i * v j * exp (2 * c * ⟪x i, x j⟫_ℝ) := by
    intro i j
    have h : exp (-(c * ‖x i - x j‖ ^ 2)) =
        exp (-(c * ‖x i‖ ^ 2)) * exp (-(c * ‖x j‖ ^ 2)) * exp (2 * c * ⟪x i, x j⟫_ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]; ring_nf
    rw [h]; simp only [hv]; ring
  simp_rw [e]
  have hs : HasSum (fun m : ℕ => ∑ i, ∑ j, v i * v j * ((2 * c * ⟪x i, x j⟫_ℝ) ^ m / m.factorial))
      (∑ i, ∑ j, v i * v j * exp (2 * c * ⟪x i, x j⟫_ℝ)) := by
    refine hasSum_sum fun i _ => hasSum_sum fun j _ => HasSum.mul_left _ ?_
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine hs.nonneg fun m => ?_
  have h := inner_pow_nonneg x v m
  have : ∑ i, ∑ j, v i * v j * ((2 * c * ⟪x i, x j⟫_ℝ) ^ m / m.factorial) =
      (2 * c) ^ m / m.factorial * ∑ i, ∑ j, v i * v j * (⟪x i, x j⟫_ℝ) ^ m := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
  rw [this]
  positivity

/-! ### The Smooth Walk kernel -/

lemma inv_pd {a : ℝ} (ha : 0 < a) : PD E (fun r => (4 * r ^ 2 + a)⁻¹) := by
  intro n x u
  have h1 : ∀ r : ℝ, IntegrableOn (fun t => exp (-(4 * r ^ 2 + a) * t)) (Set.Ioi 0) := fun r =>
    integrableOn_exp_mul_Ioi (by nlinarith [sq_nonneg r]) 0
  have h2 : ∀ r : ℝ, ∫ t in Set.Ioi (0:ℝ), exp (-(4 * r ^ 2 + a) * t) = (4 * r ^ 2 + a)⁻¹ := by
    intro r
    rw [integral_exp_mul_Ioi (by nlinarith [sq_nonneg r])]
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  have h3 : ∑ i, ∑ j, u i * u j * (4 * ‖x i - x j‖ ^ 2 + a)⁻¹ =
      ∫ t in Set.Ioi (0:ℝ), ∑ i, ∑ j, u i * u j * exp (-(4 * ‖x i - x j‖ ^ 2 + a) * t) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h1 _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (h1 _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, h2]
  rw [h3]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have ht' : (0:ℝ) < t := ht
  have h := gauss_pd (E := E) (c := 4 * t) (by linarith) n x u
  have : ∑ i, ∑ j, u i * u j * exp (-(4 * ‖x i - x j‖ ^ 2 + a) * t) =
      exp (-(a * t)) * ∑ i, ∑ j, u i * u j * exp (-(4 * t * ‖x i - x j‖ ^ 2)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : exp (-(4 * ‖x i - x j‖ ^ 2 + a) * t) =
        exp (-(a * t)) * exp (-(4 * t * ‖x i - x j‖ ^ 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  rw [this]
  positivity

/-- Partial fractions of `tanh`. -/
lemma hasSum_tanh (r : ℝ) :
    HasSum (fun m : ℕ => 8 * r / (4 * r ^ 2 + (π * (2 * m + 1)) ^ 2)) (tanh r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  set z : ℂ := r * Complex.I / π with hz
  have him : ∀ c : ℝ, c ≠ 0 → (c : ℂ) * z ∈ Complex.integerComplement := by
    intro c hc
    rintro ⟨k, hk⟩
    have : ((c : ℂ) * z).im = c * r / π := by
      have : (c:ℂ) * z = ((c * r / π : ℝ) : ℂ) * Complex.I := by rw [hz]; push_cast; ring
      rw [this]; simp
    rw [← hk, Complex.intCast_im] at this
    exact (div_ne_zero (mul_ne_zero hc hr) pi_ne_zero) this.symm
  have hz1 : z ∈ Complex.integerComplement := by simpa using him 1 one_ne_zero
  have hz2 : 2 * z ∈ Complex.integerComplement := by simpa using him 2 two_ne_zero
  have s1 : HasSum (fun n => cotTerm z n) (π * Complex.cot (π * z) - 1 / z) := by
    rw [cot_series_rep' hz1]; exact (summable_cotTerm hz1).hasSum
  have s2 : HasSum (fun n => cotTerm (2 * z) n) (π * Complex.cot (π * (2 * z)) - 1 / (2 * z)) := by
    rw [cot_series_rep' hz2]; exact (summable_cotTerm hz2).hasSum
  have hodd : ∀ n : ℕ, 2 * cotTerm (2 * z) (2 * n + 1) = cotTerm z n := by
    intro n
    simp only [cotTerm]
    have e1 : 2 * z - (((2 * n + 1 : ℕ) : ℂ) + 1) = 2 * (z - (n + 1)) := by push_cast; ring
    have e2 : 2 * z + (((2 * n + 1 : ℕ) : ℂ) + 1) = 2 * (z + (n + 1)) := by push_cast; ring
    rw [e1, e2, one_div, one_div, mul_inv, mul_inv]
    ring
  have s2' := s2.mul_left 2
  have hev : Summable (fun n : ℕ => 2 * cotTerm (2 * z) (2 * n)) :=
    s2'.summable.comp_injective (i := fun n : ℕ => 2 * n) (fun a b h => by simpa using h)
  have hsum := hev.hasSum.even_add_odd (f := fun n => 2 * cotTerm (2 * z) n)
    (by simpa only [hodd] using s1)
  have huniq := hsum.unique s2'
  have hE : HasSum (fun n : ℕ => 2 * cotTerm (2 * z) (2 * n))
      (2 * (π * Complex.cot (π * (2 * z)) - 1 / (2 * z)) - (π * Complex.cot (π * z) - 1 / z)) := by
    rw [← huniq]; simpa using hev.hasSum
  -- trigonometric identity
  have hpz : (π : ℂ) * z = r * Complex.I := by rw [hz]; field_simp
  have hsinh : Complex.sinh r ≠ 0 := by
    rw [← Complex.ofReal_sinh]; exact_mod_cast (Real.sinh_ne_zero.mpr hr)
  have hcosh : Complex.cosh r ≠ 0 := by
    rw [← Complex.ofReal_cosh]; exact_mod_cast (Real.cosh_pos r).ne'
  have hz0 : z ≠ 0 := by rw [hz]; simp [hrC, hpi]
  have hval : 2 * (π * Complex.cot (π * (2 * z)) - 1 / (2 * z)) - (π * Complex.cot (π * z) - 1 / z)
      = -(π * Complex.I) * Complex.tanh r := by
    have e : (π : ℂ) * (2 * z) = 2 * (r * Complex.I) := by rw [← hpz]; ring
    have e0 : ∀ A B : ℂ, 2 * (A - 1 / (2 * z)) - (B - 1 / z) = 2 * A - B := by
      intro A B; field_simp; ring
    rw [e0, e, hpz, Complex.cot, Complex.cot, Complex.sin_two_mul, Complex.cos_two_mul,
      Complex.sin_mul_I, Complex.cos_mul_I, Complex.tanh_eq_sinh_div_cosh]
    have h1 := Complex.cosh_sq (r : ℂ)
    have hI := Complex.I_ne_zero
    have hI2 := Complex.I_sq
    field_simp
    rw [h1]
    linear_combination (Complex.sinh (r:ℂ)) ^ 2 * hI2
  rw [hval] at hE
  have hE2 := hE.mul_left (Complex.I / π)
  have e2 : Complex.I / π * (-(π * Complex.I) * Complex.tanh r) = ((tanh r : ℝ) : ℂ) := by
    rw [Complex.ofReal_tanh]
    field_simp
    rw [Complex.I_sq]; ring
  rw [e2] at hE2
  rw [← Complex.hasSum_ofReal]
  convert hE2 using 2 with n
  simp only [cotTerm]
  set q : ℝ := 2 * n + 1 with hq
  have hq0 : 0 < q := by positivity
  have hqC : (((2 * n : ℕ) : ℂ) + 1) = (q : ℂ) := by rw [hq]; push_cast; ring
  have d : ∀ c : ℝ, 2 * (r : ℂ) * Complex.I + (c : ℂ) ≠ 0 := by
    intro c h
    have := congrArg Complex.im h
    simp at this
    exact hr this
  have d1 : 2 * (r : ℂ) * Complex.I - π * q ≠ 0 := by
    have := d (-(π * q)); push_cast at this; rwa [← sub_eq_add_neg] at this
  have d2 : 2 * (r : ℂ) * Complex.I + π * q ≠ 0 := by
    have := d (π * q); push_cast at this; exact this
  have d3 : (4 * (r:ℂ) ^ 2 + (π * q) ^ 2) ≠ 0 := by
    have : (4 * r ^ 2 + (π * q) ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have e3 : 2 * z - q = (2 * (r : ℂ) * Complex.I - π * q) / π := by rw [hz]; field_simp
  have e4 : 2 * z + q = (2 * (r : ℂ) * Complex.I + π * q) / π := by rw [hz]; field_simp
  rw [hqC, e3, e4]
  push_cast
  have hqc : (2 * (n:ℂ) + 1) = q := by rw [hq]; push_cast; ring
  have hI2 := Complex.I_sq
  rw [one_div, one_div, inv_div, inv_div, div_add_div _ _ d1 d2, ← mul_assoc]
  have hprod : (2 * (r : ℂ) * Complex.I - π * q) * (2 * (r : ℂ) * Complex.I + π * q) =
      -(4 * (r:ℂ) ^ 2 + (π * q) ^ 2) := by linear_combination 4 * (r:ℂ) ^ 2 * hI2
  rw [hprod, div_neg, mul_neg, eq_comm, ← mul_div_assoc, ← neg_div]
  congr 1
  field_simp
  linear_combination (-8 * (r:ℂ)) * hI2

theorem smoothWalk_cpd {l : ℝ} (hl : 0 < l) : CPD E (fun r => -r * tanh (r / l)) := by
  intro n x u hu
  have hsum : HasSum (fun m : ℕ => ∑ i, ∑ j, u i * u j *
      (-‖x i - x j‖ * (8 * (‖x i - x j‖ / l) / (4 * (‖x i - x j‖ / l) ^ 2 + (π * (2 * m + 1)) ^ 2))))
      (∑ i, ∑ j, u i * u j * (-‖x i - x j‖ * tanh (‖x i - x j‖ / l))) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => ((hasSum_tanh _).mul_left _).mul_left _
  refine hsum.nonneg fun m => ?_
  set a := (π * (2 * m + 1)) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have h := inv_pd (E := E) (a := a) ha0 n (fun i => l⁻¹ • x i) u
  have hr : ∀ i j, ‖l⁻¹ • x i - l⁻¹ • x j‖ = ‖x i - x j‖ / l := by
    intro i j
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hl]; ring
  simp only [hr] at h
  have hc : ∑ i, ∑ j, u i * u j = 0 := by
    simp_rw [← Finset.mul_sum, hu]; simp
  have e : ∑ i, ∑ j, u i * u j *
      (-‖x i - x j‖ * (8 * (‖x i - x j‖ / l) / (4 * (‖x i - x j‖ / l) ^ 2 + a))) =
      2 * l * a * (∑ i, ∑ j, u i * u j * (4 * (‖x i - x j‖ / l) ^ 2 + a)⁻¹)
        - 2 * l * ∑ i, ∑ j, u i * u j := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : 4 * (‖x i - x j‖ / l) ^ 2 + a ≠ 0 := by positivity
    have h2 : ‖x i - x j‖ = l * (‖x i - x j‖ / l) := by field_simp
    generalize ‖x i - x j‖ / l = q at *
    rw [h2]
    field_simp
    ring
  rw [e, hc]
  have : 0 ≤ 2 * l * a := by positivity
  nlinarith [mul_nonneg this h]

/-! ### Convolution of `-|·|` with a kernel -/

/-- `-∫ |w| k(r - w) dw`, the kernel built from `k` in equation (26) of the paper. -/
noncomputable def walk (k : ℝ → ℝ) (r : ℝ) : ℝ := -∫ w : ℝ, |w| * k (r - w)

lemma one_sub_exp_le (c : ℝ) : 1 - exp (-c) ≤ c := by
  linarith [add_one_le_exp (-c)]

/-- Integration by parts. -/
lemma parts {c : ℝ} (hc : 0 ≤ c) :
    IntervalIntegrable (fun v : ℝ => (1 - exp (-(c * v ^ 2))) / v ^ 2) volume 0 1 ∧
    ∫ v in (0:ℝ)..1, (1 - exp (-(c * v ^ 2))) / v ^ 2 =
      2 * c * ∫ v in (0:ℝ)..1, (1 - v) * exp (-(c * v ^ 2)) := by
  have hbound : ∀ v : ℝ, ‖(1 - exp (-(c * v ^ 2))) / v ^ 2‖ ≤ c := by
    intro v
    have h0 : 0 ≤ 1 - exp (-(c * v ^ 2)) := by
      have : exp (-(c * v ^ 2)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc (sq_nonneg v)])
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases eq_or_ne v 0 with rfl | hv
    · simpa using hc
    · rw [div_le_iff₀ (by positivity)]; exact one_sub_exp_le _
  have hint : IntervalIntegrable (fun v : ℝ => (1 - exp (-(c * v ^ 2))) / v ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := c) (by simp)
      (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  have hi1 : IntervalIntegrable (fun v : ℝ => exp (-(c * v ^ 2))) volume 0 1 :=
    (by fun_prop : Continuous fun v : ℝ => exp (-(c * v ^ 2))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun v : ℝ => v * exp (-(c * v ^ 2))) volume 0 1 :=
    (by fun_prop : Continuous fun v : ℝ => v * exp (-(c * v ^ 2))).intervalIntegrable _ _
  -- first primitive
  have h1 : ∫ v in (0:ℝ)..1, (2 * c * exp (-(c * v ^ 2)) - (1 - exp (-(c * v ^ 2))) / v ^ 2) =
      1 - exp (-c) := by
    have hder : ∀ v ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (fun v : ℝ => (1 - exp (-(c * v ^ 2))) / v)
        (2 * c * exp (-(c * v ^ 2)) - (1 - exp (-(c * v ^ 2))) / v ^ 2) v := by
      intro v hv
      have hv0 : v ≠ 0 := hv.1.ne'
      have a1 : HasDerivAt (fun v : ℝ => -(c * v ^ 2)) (-(c * (2 * v))) v := 
        ((hasDerivAt_pow 2 v).const_mul c).fun_neg.congr_deriv (by norm_num)
      have a2 := (a1.exp.const_sub 1).fun_div (hasDerivAt_id' v) hv0
      convert a2 using 1
      field_simp
    have hcont : ContinuousOn (fun v : ℝ => (1 - exp (-(c * v ^ 2))) / v) (Set.Icc 0 1) := by
      intro v hv
      rcases eq_or_ne v 0 with rfl | hv0
      · apply ContinuousAt.continuousWithinAt
        rw [ContinuousAt, div_zero]
        have hz : Filter.Tendsto (fun v : ℝ => c * |v|) (nhds 0) (nhds 0) := by
          have : Continuous fun v : ℝ => c * |v| := by fun_prop
          simpa using this.tendsto 0
        refine squeeze_zero_norm (fun v => ?_) hz
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        have := hbound v
        rw [norm_div, norm_pow, Real.norm_eq_abs v, div_le_iff₀ (by positivity)] at this
        rw [norm_div, Real.norm_eq_abs v, div_le_iff₀ (by positivity)]
        nlinarith
      · apply ContinuousAt.continuousWithinAt
        have hc' : Continuous fun v : ℝ => 1 - exp (-(c * v ^ 2)) := by fun_prop
        exact hc'.continuousAt.div continuousAt_id hv0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder
      ((hi1.const_mul (2 * c)).sub hint)]
    simp
  -- second primitive
  have h2 : ∫ v in (0:ℝ)..1, 2 * c * (v * exp (-(c * v ^ 2))) = 1 - exp (-c) := by
    have hder : ∀ v ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun v : ℝ => 1 - exp (-(c * v ^ 2)))
        (2 * c * (v * exp (-(c * v ^ 2)))) v := by
      intro v _
      have a1 : HasDerivAt (fun v : ℝ => -(c * v ^ 2)) (-(c * (2 * v))) v := 
        ((hasDerivAt_pow 2 v).const_mul c).fun_neg.congr_deriv (by norm_num)
      convert a1.exp.const_sub 1 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hi2.const_mul _)]
    simp
  rw [intervalIntegral.integral_sub (hi1.const_mul _) hint, intervalIntegral.integral_const_mul]
    at h1
  rw [intervalIntegral.integral_const_mul] at h2
  have h3 : ∫ v in (0:ℝ)..1, (1 - v) * exp (-(c * v ^ 2)) =
      (∫ v in (0:ℝ)..1, exp (-(c * v ^ 2))) - ∫ v in (0:ℝ)..1, v * exp (-(c * v ^ 2)) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    congr 1; ext v; ring
  rw [h3]; linarith

/-- The function `w ↦ (r - |w|)₊`. -/
noncomputable def tent (r w : ℝ) : ℝ := max (r - |w|) 0

lemma tent_nonneg (r w : ℝ) : 0 ≤ tent r w := le_max_right _ _

lemma continuous_tent (r : ℝ) : Continuous (tent r) := by unfold tent; fun_prop

lemma integrable_tent (r : ℝ) : Integrable (tent r) := by
  refine (continuous_tent r).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (K := Set.Icc (-|r|) |r|) isCompact_Icc fun w hw => ?_
  have : |r| < |w| := by
    by_contra h
    exact hw (abs_le.mp (not_lt.mp h))
  exact max_eq_right (by linarith [le_abs_self r])

lemma tent_gauss {s r : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    ∫ w, tent r w * exp (-(s * w ^ 2)) =
      s⁻¹ * ∫ v in (0:ℝ)..1, (1 - exp (-(s * r ^ 2 * v ^ 2))) / v ^ 2 := by
  have h1 : ∫ w, tent r w * exp (-(s * w ^ 2)) =
      2 * ∫ w in Set.Ioi (0:ℝ), max (r - w) 0 * exp (-(s * w ^ 2)) := by
    rw [← integral_comp_abs (f := fun w => max (r - w) 0 * exp (-(s * w ^ 2)))]
    simp [tent, sq_abs]
  have h2 : ∫ w in Set.Ioi (0:ℝ), max (r - w) 0 * exp (-(s * w ^ 2)) =
      ∫ w in (0:ℝ)..r, (r - w) * exp (-(s * w ^ 2)) := by
    rw [intervalIntegral.integral_of_le hr, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      measurableSet_Ioi (show Set.Ioc 0 r ⊆ Set.Ioi 0 from fun w hw => hw.1)]
    · refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
      rw [max_eq_left (by linarith [hw.2])]
    · intro w hw
      have : r < w := by
        by_contra h
        exact hw.2 ⟨hw.1, not_lt.mp h⟩
      rw [max_eq_right (by linarith), zero_mul]
  have h3 : ∫ w in (0:ℝ)..r, (r - w) * exp (-(s * w ^ 2)) =
      r ^ 2 * ∫ v in (0:ℝ)..1, (1 - v) * exp (-(s * r ^ 2 * v ^ 2)) := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun w => (r - w) * exp (-(s * w ^ 2))) (c := r)
    rw [mul_zero, mul_one] at this
    rw [← this, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [show s * (r * v) ^ 2 = s * r ^ 2 * v ^ 2 by ring]
    ring
  rw [h1, h2, h3, (parts (c := s * r ^ 2) (by positivity)).2]
  generalize ∫ v in (0:ℝ)..1, (1 - v) * exp (-(s * r ^ 2 * v ^ 2)) = J
  field_simp

lemma integral_sum_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (c : Fin n → Fin n → ℝ) (f : Fin n → Fin n → Ω → ℝ) (hf : ∀ i j, Integrable (f i j) μ) :
    ∫ ω, ∑ i, ∑ j, c i j * f i j ω ∂μ = ∑ i, ∑ j, c i j * ∫ ω, f i j ω ∂μ := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hf i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hf i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- The Gaussian case. -/
lemma tent_gauss_cnd {s : ℝ} (hs : 0 < s) (n : ℕ) (x : Fin n → E) (u : Fin n → ℝ)
    (hu : ∑ i, u i = 0) :
    ∑ i, ∑ j, u i * u j * ∫ w, tent ‖x i - x j‖ w * exp (-(s * w ^ 2)) ≤ 0 := by
  have hc : ∑ i, ∑ j, u i * u j = 0 := by
    simp_rw [← Finset.mul_sum, hu]; simp
  simp_rw [tent_gauss (norm_nonneg _) hs]
  have hI : ∀ i j, IntervalIntegrable
      (fun v : ℝ => (1 - exp (-(s * ‖x i - x j‖ ^ 2 * v ^ 2))) / v ^ 2) volume 0 1 :=
    fun i j => (parts (by positivity)).1
  have e : ∑ i, ∑ j, u i * u j * (s⁻¹ * ∫ v in (0:ℝ)..1,
        (1 - exp (-(s * ‖x i - x j‖ ^ 2 * v ^ 2))) / v ^ 2) =
      -(s⁻¹ * ∫ v in (0:ℝ)..1, ∑ i, ∑ j, -(u i * u j) *
        ((1 - exp (-(s * ‖x i - x j‖ ^ 2 * v ^ 2))) / v ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le (zero_le_one (α := ℝ))]
    rw [integral_sum_sum _ _ _ fun i j =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hI i j)]
    simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, neg_nonpos]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun v _ => ?_)
  have h := gauss_pd (E := E) (c := s * v ^ 2) (by positivity) n x u
  have e2 : ∑ i, ∑ j, -(u i * u j) * ((1 - exp (-(s * ‖x i - x j‖ ^ 2 * v ^ 2))) / v ^ 2) =
      (v ^ 2)⁻¹ * (∑ i, ∑ j, u i * u j * exp (-(s * v ^ 2 * ‖x i - x j‖ ^ 2))
        - ∑ i, ∑ j, u i * u j) := by
    simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : s * v ^ 2 * ‖x i - x j‖ ^ 2 = s * ‖x i - x j‖ ^ 2 * v ^ 2 := by ring
    rw [this]; ring
  rw [e2, hc, sub_zero]
  positivity

/-- Removing the constant: the walk kernel is `-C - ∫ (r - |w|)₊ k(w) dw`. -/
lemma walk_eq {k : ℝ → ℝ} (heven : ∀ t, k (-t) = k t) (hk : Integrable k)
    (hk' : Integrable fun w => |w| * k w) {r : ℝ} (hr : 0 ≤ r) :
    walk k r = -(∫ w, |w| * k w) - ∫ w, tent r w * k w := by
  have hs : ∀ a : ℝ, Integrable fun w => |a - w| * k w := by
    intro a
    refine ((hk.norm.const_mul |a|).add hk'.norm).mono'
      ((by fun_prop : Continuous fun w : ℝ => |a - w|).aestronglyMeasurable.mul hk.1)
      (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_abs]
    have := abs_sub a w
    nlinarith [abs_nonneg (k w)]
  have ht : Integrable fun w => tent r w * k w := by
    refine (hk.norm.const_mul r).mono' ((continuous_tent r).aestronglyMeasurable.mul hk.1)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg r w)]
    have : tent r w ≤ r := max_le (by linarith [abs_nonneg w]) hr
    gcongr
  have h1 : ∫ w : ℝ, |w| * k (r - w) = ∫ w, |r - w| * k w := by
    rw [← integral_sub_left_eq_self (fun w => |r - w| * k w) volume r]
    simp
  have h2 : ∫ w, |r - w| * k w = ∫ w, |r + w| * k w := by
    rw [← integral_neg_eq_self (fun w => |r - w| * k w)]
    simp [heven]
  have hs2 : Integrable fun w => |r + w| * k w := by
    have := (hs r).comp_neg
    simpa [heven] using this
  have h3 : (∫ w, |r - w| * k w) + ∫ w, |r + w| * k w =
      2 * (∫ w, |w| * k w) + 2 * ∫ w, tent r w * k w := by
    rw [← integral_add (hs r) hs2, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hk'.const_mul 2) (ht.const_mul 2)]
    congr 1; ext w
    have : |r - w| + |r + w| = 2 * |w| + 2 * tent r w := by
      unfold tent
      rcases le_total 0 w with hw | hw <;> rcases le_total |w| r with h | h
      all_goals
        first
        | rw [max_eq_left (by linarith)]
        | rw [max_eq_right (by linarith)]
      all_goals
        first
        | rw [abs_of_nonneg hw] at *
        | rw [abs_of_nonpos hw] at *
      all_goals
        rcases abs_cases (r - w) with ⟨a, _⟩ | ⟨a, _⟩ <;>
        rcases abs_cases (r + w) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> linarith
    rw [← add_mul, this]; ring
  unfold walk
  rw [h1]; linarith

/-- **Main theorem.** If `k(t) = ∫ exp(-σ t²) dμ` is a finite mixture of Gaussians (by Schoenberg's
theorem these are the continuous isotropic kernels valid in every dimension), then its walk kernel
is conditionally positive definite in every dimension. -/
theorem walk_cpd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (σ : Ω → ℝ) (hσ : Measurable σ) (hpos : ∀ᵐ ω ∂μ, 0 < σ ω) (k : ℝ → ℝ)
    (hk : ∀ t, k t = ∫ ω, exp (-(σ ω * t ^ 2)) ∂μ) (hint : Integrable fun w => |w| * k w) :
    CPD E (walk k) := by
  have hev : ∀ t, k (-t) = k t := fun t => by rw [hk, hk, neg_sq]
  have hmeas : StronglyMeasurable k := by
    have : k = fun t => ∫ ω, exp (-(σ ω * t ^ 2)) ∂μ := funext hk
    rw [this]
    have hm : StronglyMeasurable (Function.uncurry fun (t : ℝ) (ω : Ω) => exp (-(σ ω * t ^ 2))) :=
      (by fun_prop : Measurable _).stronglyMeasurable
    exact hm.integral_prod_right
  have hk0 : ∀ t, 0 ≤ k t := fun t => by
    rw [hk]; exact integral_nonneg fun ω => (exp_pos _).le
  have hkb : ∀ t, k t ≤ μ.real Set.univ := by
    intro t
    rw [hk, ← mul_one (μ.real Set.univ), ← smul_eq_mul, ← integral_const]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => (exp_pos _).le)
      (integrable_const _) ?_
    filter_upwards [hpos] with ω hω
    exact exp_le_one_iff.mpr (by nlinarith [mul_nonneg hω.le (sq_nonneg t)])
  have hki : Integrable k := by
    have h1 : Integrable (Set.indicator (Set.Icc (-1:ℝ) 1) fun _ => μ.real Set.univ) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (by simp)
    refine (h1.add hint).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hk0 w)]
    simp only [Pi.add_apply]
    by_cases hw : w ∈ Set.Icc (-1:ℝ) 1
    · rw [Set.indicator_of_mem hw]
      have := mul_nonneg (abs_nonneg w) (hk0 w)
      linarith [hkb w]
    · rw [Set.indicator_of_notMem hw]
      have : 1 < |w| := by
        by_contra h; exact hw (abs_le.mp (not_lt.mp h))
      nlinarith [hk0 w]
  have hprod : ∀ r, Integrable (fun p : ℝ × Ω => tent r p.1 * exp (-(σ p.2 * p.1 ^ 2)))
      (volume.prod μ) := by
    intro r
    have hg : Integrable (fun p : ℝ × Ω => tent r p.1 * (1:ℝ)) (volume.prod μ) :=
      (integrable_tent r).mul_prod (integrable_const 1)
    refine hg.mono' (((continuous_tent r).measurable.comp measurable_fst).mul
      (by fun_prop)).aestronglyMeasurable ?_
    have := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := μ)).ae hpos
    filter_upwards [this] with p hp
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg r _), Real.norm_eq_abs,
      abs_of_pos (exp_pos _)]
    refine mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr ?_) (tent_nonneg r _)
    nlinarith [mul_nonneg hp.le (sq_nonneg p.1)]
  have hswap : ∀ r, ∫ w, tent r w * k w =
      ∫ ω, (∫ w, tent r w * exp (-(σ ω * w ^ 2))) ∂μ := by
    intro r
    rw [← integral_integral_swap (hprod r)]
    congr 1; ext w
    rw [integral_const_mul, hk]
  have hω : ∀ r, Integrable (fun ω => ∫ w, tent r w * exp (-(σ ω * w ^ 2))) μ :=
    fun r => (hprod r).integral_prod_right
  intro n x u hu
  have hc : ∑ i, ∑ j, u i * u j = 0 := by
    simp_rw [← Finset.mul_sum, hu]; simp
  have e1 : ∑ i, ∑ j, u i * u j * walk k ‖x i - x j‖ =
      -(∫ w, |w| * k w) * (∑ i, ∑ j, u i * u j) -
        ∑ i, ∑ j, u i * u j * ∫ w, tent ‖x i - x j‖ w * k w := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [walk_eq hev hki hint (norm_nonneg _)]; ring
  have e2 : ∑ i, ∑ j, u i * u j * ∫ w, tent ‖x i - x j‖ w * k w =
      ∫ ω, (∑ i, ∑ j, u i * u j * ∫ w, tent ‖x i - x j‖ w * exp (-(σ ω * w ^ 2))) ∂μ := by
    rw [integral_sum_sum μ _ _ fun i j => hω ‖x i - x j‖]
    simp_rw [hswap]
  rw [e1, hc, mul_zero, zero_sub, e2, neg_nonneg]
  refine integral_nonpos_of_ae ?_
  filter_upwards [hpos] with ω hω'
  exact tent_gauss_cnd hω' n x u hu

/-- The Gaussian Walk is conditionally positive definite in every dimension. -/
theorem gaussianWalk_cpd {l : ℝ} (hl : 0 < l) :
    CPD E (walk fun t => exp (-(t ^ 2 / (2 * l ^ 2)))) := by
  refine walk_cpd (Measure.dirac ()) (fun _ => (2 * l ^ 2)⁻¹) measurable_const
    (Filter.Eventually.of_forall fun _ => by positivity) _ (fun t => ?_) ?_
  · rw [integral_dirac]; congr 2; ring
  · have := (integrable_mul_exp_neg_mul_sq (b := (2 * l ^ 2)⁻¹) (by positivity)).norm
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    congr 2; ring

/-! ### The Matérn class -/

/-- The modified Bessel function of the second kind, `K_ν(x) = ∫₀^∞ exp(-x cosh t) cosh(ν t) dt`
for `x > 0`. -/
noncomputable def besselK (ν x : ℝ) : ℝ := ∫ t in Set.Ioi (0:ℝ), exp (-(x * cosh t)) * cosh (ν * t)

/-- The Matérn kernel `2^(1-ν)/Γ(ν) |t|^ν K_ν(|t|)`, equal to `1` at `t = 0`. -/
noncomputable def matern (ν t : ℝ) : ℝ :=
  if t = 0 then 1 else 2 ^ (1 - ν) / Gamma ν * |t| ^ ν * besselK ν |t|

lemma integral_gammaMeasure {ν : ℝ} (hν : 0 < ν) (f : ℝ → ℝ) :
    ∫ y, f y ∂(ProbabilityTheory.gammaMeasure ν 1) =
      ∫ y in Set.Ioi (0:ℝ), (y ^ (ν - 1) * exp (-y) / Gamma ν) * f y := by
  have hm : Measurable fun x => ProbabilityTheory.gammaPDF ν 1 x :=
    (ProbabilityTheory.measurable_gammaPDFReal ν 1).ennreal_ofReal
  rw [ProbabilityTheory.gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have h1 : ∀ x, (ProbabilityTheory.gammaPDF ν 1 x).toReal = ProbabilityTheory.gammaPDFReal ν 1 x :=
    fun x => ENNReal.toReal_ofReal (ProbabilityTheory.gammaPDFReal_nonneg hν one_pos x)
  simp_rw [h1]
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1; ext x
  by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx), ProbabilityTheory.gammaPDFReal, ite_eq_left hx]
    rw [one_rpow, one_mul, smul_eq_mul]; ring
  · rw [Set.indicator_of_notMem (by simpa using hx), ProbabilityTheory.gammaPDFReal,
      ite_eq_right hx, zero_smul]

lemma integrable_gammaMeasure {ν : ℝ} (hν : 0 < ν) (f : ℝ → ℝ)
    (h : IntegrableOn (fun y => (y ^ (ν - 1) * exp (-y) / Gamma ν) * f y) (Set.Ioi 0)) :
    Integrable f (ProbabilityTheory.gammaMeasure ν 1) := by
  have hm : Measurable fun x => ProbabilityTheory.gammaPDF ν 1 x :=
    (ProbabilityTheory.measurable_gammaPDFReal ν 1).ennreal_ofReal
  rw [ProbabilityTheory.gammaMeasure, integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have h1 : ∀ x, (ProbabilityTheory.gammaPDF ν 1 x).toReal = ProbabilityTheory.gammaPDFReal ν 1 x :=
    fun x => ENNReal.toReal_ofReal (ProbabilityTheory.gammaPDFReal_nonneg hν one_pos x)
  simp_rw [h1]
  rw [← integrableOn_Ici_iff_integrableOn_Ioi, ← integrable_indicator_iff measurableSet_Ici] at h
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  beta_reduce
  by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx), ProbabilityTheory.gammaPDFReal, ite_eq_left hx]
    rw [one_rpow, one_mul, smul_eq_mul]; ring
  · rw [Set.indicator_of_notMem (by simpa using hx), ProbabilityTheory.gammaPDFReal,
      ite_eq_right hx, zero_smul]

lemma ae_pos_gammaMeasure (ν : ℝ) : ∀ᵐ y ∂(ProbabilityTheory.gammaMeasure ν 1), 0 < y := by
  have hm : Measurable fun x => ProbabilityTheory.gammaPDF ν 1 x :=
    (ProbabilityTheory.measurable_gammaPDFReal ν 1).ennreal_ofReal
  rw [ProbabilityTheory.gammaMeasure, ae_withDensity_iff hm]
  have h0 : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with y hy h
  by_contra hc
  exact h (ProbabilityTheory.gammaPDF_of_neg (lt_of_le_of_ne (not_lt.mp hc) hy))

/-- The Matérn kernel is a mixture of Gaussians. -/
lemma matern_mixture {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    matern ν t = ∫ y, exp (-((4 * y)⁻¹ * t ^ 2)) ∂(ProbabilityTheory.gammaMeasure ν 1) := by
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hν one_pos
  rcases eq_or_ne t 0 with rfl | ht
  · simp [matern]
  rw [matern, ite_eq_right ht, integral_gammaMeasure hν]
  have hx : 0 < |t| := abs_pos.mpr ht
  rw [← sq_abs t]
  set x := |t|
  have hG := Gamma_pos_of_pos hν
  set g : ℝ → ℝ := fun y => y ^ (ν - 1) * exp (-y) / Gamma ν * exp (-((4 * y)⁻¹ * x ^ 2)) with hg
  have hgi : IntegrableOn g (Set.Ioi 0) := by
    have h1 := (GammaIntegral_convergent hν).div_const (Gamma ν)
    refine Integrable.mono' h1 (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : (0:ℝ) < y := hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : exp (-((4 * y)⁻¹ * x ^ 2)) ≤ 1 := exp_le_one_iff.mpr (by
      have : 0 ≤ (4 * y)⁻¹ * x ^ 2 := by positivity
      linarith)
    calc g y ≤ y ^ (ν - 1) * exp (-y) / Gamma ν * 1 := by
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  -- substitution `y = (x/2) e^s`
  have himg : (fun s : ℝ => x / 2 * exp s) '' Set.univ = Set.Ioi 0 := by
    ext y
    simp only [Set.image_univ, Set.mem_range, Set.mem_Ioi]
    constructor
    · rintro ⟨s, rfl⟩; positivity
    · intro hy
      exact ⟨log (y / (x / 2)), by rw [exp_log (by positivity)]; field_simp⟩
  have hder : ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun s : ℝ => x / 2 * exp s) (x / 2 * exp s) Set.univ s :=
    fun s _ => ((Real.hasDerivAt_exp s).const_mul _).hasDerivWithinAt
  have hinj : Set.InjOn (fun s : ℝ => x / 2 * exp s) Set.univ := by
    intro a _ b _ h
    have h' : x / 2 * exp a = x / 2 * exp b := h
    exact exp_injective (mul_left_cancel₀ (by positivity) h')
  set A := (x / 2) ^ ν / Gamma ν with hA
  have hval : ∀ s : ℝ, |x / 2 * exp s| • g (x / 2 * exp s) =
      A * (exp (-(x * cosh s)) * exp (ν * s)) := by
    intro s
    have hp : 0 < x / 2 * exp s := by positivity
    rw [abs_of_pos hp, smul_eq_mul, hg]
    simp only
    have e1 : (x / 2 * exp s) * (x / 2 * exp s) ^ (ν - 1) = (x / 2) ^ ν * exp (ν * s) := by
      rw [mul_comm, ← rpow_add_one hp.ne', sub_add_cancel, mul_rpow (by positivity) (exp_pos s).le,
        ← exp_mul, mul_comm s ν]
    have e2 : exp (-(x / 2 * exp s)) * exp (-((4 * (x / 2 * exp s))⁻¹ * x ^ 2)) =
        exp (-(x * cosh s)) := by
      rw [← Real.exp_add]; congr 1
      rw [cosh_eq, Real.exp_neg]; field_simp; ring
    calc _ = ((x / 2 * exp s) * (x / 2 * exp s) ^ (ν - 1)) / Gamma ν *
          (exp (-(x / 2 * exp s)) * exp (-((4 * (x / 2 * exp s))⁻¹ * x ^ 2))) := by ring
      _ = _ := by rw [e1, e2, hA]; ring
  have hsub := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hder hinj g
  rw [himg, setIntegral_univ] at hsub
  simp_rw [hval] at hsub
  have hint : Integrable fun s : ℝ => A * (exp (-(x * cosh s)) * exp (ν * s)) := by
    have := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hder hinj g).mp
      (by rw [himg]; exact hgi)
    rw [integrableOn_univ] at this
    simpa only [hval] using this
  rw [hsub]
  have hneg := integral_neg_eq_self (fun s : ℝ => A * (exp (-(x * cosh s)) * exp (ν * s))) volume
  have hintn := hint.comp_neg
  have hsym : 2 * ∫ s : ℝ, A * (exp (-(x * cosh s)) * exp (ν * s)) =
      2 * ∫ s : ℝ, A * (exp (-(x * cosh |s|)) * cosh (ν * |s|)) := by
    rw [two_mul]
    nth_rewrite 2 [← hneg]
    rw [← integral_add hint hintn, ← integral_const_mul]
    congr 1; ext s
    have e1 : cosh |s| = cosh s := cosh_abs s
    have e2 : cosh (ν * |s|) = cosh (ν * s) := by
      rw [← cosh_abs (ν * |s|), abs_mul, abs_abs, ← abs_mul, cosh_abs]
    rw [e1, e2, cosh_neg, cosh_eq (ν * s), mul_neg]
    ring
  have hsym' := mul_left_cancel₀ two_ne_zero hsym
  rw [hsym', integral_comp_abs (f := fun s => A * (exp (-(x * cosh s)) * cosh (ν * s))),
    integral_const_mul, besselK, hA, div_rpow hx.le (by norm_num), rpow_sub (by norm_num), rpow_one]
  have : (2:ℝ) ^ ν ≠ 0 := by positivity
  field_simp

lemma integral_abs_gauss {b : ℝ} (hb : 0 < b) : ∫ w : ℝ, |w| * exp (-(b * w ^ 2)) = b⁻¹ := by
  have h1 : ∫ w : ℝ, |w| * exp (-(b * w ^ 2)) =
      2 * ∫ w in Set.Ioi (0:ℝ), w * exp (-(b * w ^ 2)) := by
    rw [← integral_comp_abs (f := fun w => w * exp (-(b * w ^ 2)))]
    simp [sq_abs]
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := b) two_pos (by norm_num) hb
  have h3 : ∫ w in Set.Ioi (0:ℝ), w * exp (-(b * w ^ 2)) = b⁻¹ * (1 / 2) := by
    have e : (-(1 + 1) / 2 : ℝ) = -1 := by norm_num
    have e' : ((1 + 1) / 2 : ℝ) = 1 := by norm_num
    rw [e, e', Gamma_one, mul_one, rpow_neg_one] at h2
    rw [← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    simp
  rw [h1, h3]; ring

/-- The Matérn Walk, for every smoothness `ν > 0` and length scale `l > 0`, is conditionally
positive definite in every dimension. -/
theorem maternWalk_cpd {ν l : ℝ} (hν : 0 < ν) (hl : 0 < l) :
    CPD E (walk fun t => matern ν (t / l)) := by
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hν one_pos
  set μ := ProbabilityTheory.gammaMeasure ν 1 with hμ
  have hpos : ∀ᵐ y ∂μ, 0 < (4 * y * l ^ 2)⁻¹ := by
    filter_upwards [ae_pos_gammaMeasure ν] with y hy
    positivity
  have hk : ∀ t, matern ν (t / l) = ∫ y, exp (-((4 * y * l ^ 2)⁻¹ * t ^ 2)) ∂μ := by
    intro t
    rw [matern_mixture hν]
    congr 1; ext y; congr 2
    rw [div_pow, mul_inv, div_eq_mul_inv]; ring
  refine walk_cpd μ (fun y => (4 * y * l ^ 2)⁻¹) (by fun_prop) hpos _ hk ?_
  have hprod : Integrable (fun p : ℝ × ℝ => |p.1| * exp (-((4 * p.2 * l ^ 2)⁻¹ * p.1 ^ 2)))
      (volume.prod μ) := by
    rw [integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))]
    constructor
    · filter_upwards [hpos] with y hy
      have h := (integrable_mul_exp_neg_mul_sq hy).norm
      refine h.congr (Filter.Eventually.of_forall fun w => ?_)
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      congr 2; ring
    · have h1 : Integrable (fun y : ℝ => 4 * y * l ^ 2) μ := by
        refine integrable_gammaMeasure hν _ ?_
        have h := (GammaIntegral_convergent (s := ν + 1) (by linarith)).const_mul
          (4 * l ^ 2 / Gamma ν)
        refine IntegrableOn.congr_fun h (fun y hy => ?_) measurableSet_Ioi
        have hy' : (0:ℝ) < y := hy
        rw [add_sub_cancel_right]
        have : y ^ ν = y ^ (ν - 1) * y := by rw [← rpow_add_one hy'.ne', sub_add_cancel]
        rw [this]; ring
      refine h1.congr ?_
      filter_upwards [hpos] with y hy
      have : ∀ w : ℝ, ‖|w| * exp (-((4 * y * l ^ 2)⁻¹ * w ^ 2))‖ =
          |w| * exp (-((4 * y * l ^ 2)⁻¹ * w ^ 2)) := fun w => by
        rw [norm_mul, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      simp_rw [this]
      rw [integral_abs_gauss hy, inv_inv]
  refine hprod.integral_prod_left.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [integral_const_mul, hk]

end ImproperKernels

#print axioms ImproperKernels.smoothWalk_cpd
#print axioms ImproperKernels.gaussianWalk_cpd
#print axioms ImproperKernels.maternWalk_cpd
#print axioms ImproperKernels.walk_cpd
