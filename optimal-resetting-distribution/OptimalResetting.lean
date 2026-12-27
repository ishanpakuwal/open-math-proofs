import Mathlib

/-!
# Where should a random search restart?

Evans and Majumdar, "Diffusion with optimal resetting", J. Phys. A 44 (2011) 435001, arXiv:1107.4225.
A diffusing searcher restarts at rate `r` from a point drawn from a distribution `μ`; the target is
drawn from a density `P_T`. With `a = √(r/D)`, the mean search time is `(1/r)((a/2)∫P_T/p* - 1)`,
where `p*` is the stationary density (Eq. (49), (50)). The paper leaves open which `μ` is best when
its formula (56) becomes negative.

Main results: `mean_time_formula`, `optimal_iff_meanTime`, `exists_optimal`, `IsOptimal.unique`,
`paper_question`, `formula_optimal`, `single_point_optimal`, `interval_optimal`,
`optimum_has_atoms`, `gaussian_optimum`, `exponential_narrow`, `exponential_broad`.
-/

open MeasureTheory Set Filter Topology Real
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section Part1
namespace Resetting

/-- Stationary density of diffusion that restarts at `0`: `(a/2) e^{-a|x|}`, `a = √(r/D)`. -/
def K (a x : ℝ) : ℝ := a / 2 * exp (-(a * |x|))

/-- Stationary density `p*` when restarts are drawn from `μ` (Eq. (50) of the paper). -/
def pst (a : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ z, K a (x - z) ∂μ

/-- `∫ P_T / p*`, the quantity to be minimised. -/
def cost (a : ℝ) (PT : ℝ → ℝ) (μ : Measure ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (PT x / pst a μ x)

/-- First variation of the cost. -/
def phi (a : ℝ) (PT : ℝ → ℝ) (μ : Measure ℝ) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (PT x / pst a μ x ^ 2 * K a (x - y))

variable {a : ℝ}

lemma K_pos (ha : 0 < a) (x : ℝ) : 0 < K a x := by unfold K; positivity
lemma K_le (ha : 0 < a) (x : ℝ) : K a x ≤ a / 2 := by
  have : exp (-(a * |x|)) ≤ 1 := exp_le_one_iff.2 (by have := abs_nonneg x; nlinarith)
  unfold K; nlinarith
lemma K_cont (a : ℝ) : Continuous (K a) := by unfold K; fun_prop
lemma K_neg (a x : ℝ) : K a (-x) = K a x := by simp [K]
lemma K_symm (a x y : ℝ) : K a (x - y) = K a (y - x) := by rw [← K_neg, neg_sub]

lemma K_harnack (ha : 0 < a) (x y y' : ℝ) :
    K a (x - y') ≤ exp (a * |y - y'|) * K a (x - y) := by
  have h : |x - y| ≤ |x - y'| + |y - y'| := by
    have := abs_sub_abs_le_abs_sub (x - y) (x - y')
    have h2 : x - y - (x - y') = -(y - y') := by ring
    rw [h2, abs_neg] at this; linarith
  unfold K
  have : exp (-(a * |x - y'|)) ≤ exp (a * |y - y'|) * exp (-(a * |x - y|)) := by
    rw [← exp_add]; apply exp_le_exp.2; nlinarith
  calc a / 2 * exp (-(a * |x - y'|)) ≤ a / 2 * (exp (a * |y - y'|) * exp (-(a * |x - y|))) := by gcongr
    _ = _ := by ring

lemma K_int (ha : 0 < a) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (fun z => K a (x - z)) μ := by
  refine Integrable.of_bound (C := a / 2) ((K_cont a).comp (by fun_prop)).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by rw [norm_eq_abs, abs_of_pos (K_pos ha _)]; exact K_le ha _

lemma pst_cont (ha : 0 < a) (μ : Measure ℝ) [IsFiniteMeasure μ] : Continuous (pst a μ) := by
  unfold pst
  refine continuous_of_dominated (bound := fun _ => a / 2) ?_ ?_ (integrable_const _) ?_
  · exact fun x => ((K_cont a).comp (by fun_prop)).aestronglyMeasurable
  · exact fun x => ae_of_all _ fun z => by
      rw [norm_eq_abs, abs_of_pos (K_pos ha _)]; exact K_le ha _
  · exact ae_of_all _ fun z => (K_cont a).comp (by fun_prop)

lemma pst_pos (ha : 0 < a) (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : 0 < pst a μ x := by
  unfold pst
  rw [integral_pos_iff_support_of_nonneg (fun z => (K_pos ha _).le) (K_int ha μ x)]
  have : Function.support (fun z => K a (x - z)) = univ := by
    ext z; simp [(K_pos ha _).ne']
  rw [this]; simp

lemma pst_le (ha : 0 < a) (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : pst a μ x ≤ a / 2 := by
  unfold pst
  calc ∫ z, K a (x - z) ∂μ ≤ ∫ z, a / 2 ∂μ :=
        integral_mono (K_int ha μ x) (integrable_const _) fun z => K_le ha _
    _ = a / 2 := by simp

lemma ofReal_pst (ha : 0 < a) (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ENNReal.ofReal (pst a μ x) = ∫⁻ z, ENNReal.ofReal (K a (x - z)) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (K_int ha μ x) (ae_of_all _ fun z => (K_pos ha _).le)

section cost
variable {PT : ℝ → ℝ} (hPc : Continuous PT) (hP : ∀ x, 0 ≤ PT x)
include hPc hP

lemma phi_meas (ha : 0 < a) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (Function.uncurry fun x y => ENNReal.ofReal (PT x / pst a μ x ^ 2 * K a (x - y))) := by
  have h1 := pst_cont ha μ
  have h2 := fun x => (pst_pos ha μ x).ne'
  have h3 := K_cont a
  apply ENNReal.measurable_ofReal.comp
  apply Continuous.measurable
  exact ((hPc.comp continuous_fst).div ((h1.comp continuous_fst).pow 2)
    (fun x => pow_ne_zero 2 (h2 _))).mul (h3.comp (continuous_fst.sub continuous_snd))

/-- Tonelli: averaging the first variation at `μ₀` over restart points drawn from `μ`. -/
lemma lintegral_phi (ha : 0 < a) (μ₀ μ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] :
    ∫⁻ y, phi a PT μ₀ y ∂μ = ∫⁻ x, ENNReal.ofReal (PT x / pst a μ₀ x ^ 2 * pst a μ x) := by
  unfold phi
  have hm : AEMeasurable (Function.uncurry fun y x =>
      ENNReal.ofReal (PT x / pst a μ₀ x ^ 2 * K a (x - y))) (μ.prod volume) :=
    ((phi_meas hPc hP ha μ₀).comp measurable_swap).aemeasurable
  rw [lintegral_lintegral_swap hm]
  refine lintegral_congr fun x => ?_
  have h0 : 0 ≤ PT x / pst a μ₀ x ^ 2 := div_nonneg (hP x) (by positivity)
  rw [ENNReal.ofReal_mul h0, ofReal_pst ha]
  simp_rw [ENNReal.ofReal_mul h0]
  have hKm : Measurable fun z => ENNReal.ofReal (K a (x - z)) := ENNReal.measurable_ofReal.comp
    ((K_cont a).comp (by fun_prop : Continuous fun z => x - z)).measurable
  rw [lintegral_const_mul _ hKm]

lemma lintegral_phi_self (ha : 0 < a) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫⁻ y, phi a PT μ y ∂μ = cost a PT μ := by
  rw [lintegral_phi hPc hP ha]
  refine lintegral_congr fun x => ?_
  have := (pst_pos ha μ x).ne'
  congr 1; field_simp

lemma cost_meas (ha : 0 < a) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable fun x => ENNReal.ofReal (PT x / pst a μ x) :=
  ENNReal.measurable_ofReal.comp
    (hPc.div (pst_cont ha μ) fun x => (pst_pos ha μ x).ne').measurable

lemma key_ineq (ha : 0 < a) (μ₀ μ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] :
    2 * cost a PT μ₀ ≤ cost a PT μ + ∫⁻ y, phi a PT μ₀ y ∂μ := by
  rw [lintegral_phi hPc hP ha]
  unfold cost
  rw [← lintegral_const_mul _ (cost_meas hPc hP ha μ₀), ← lintegral_add_left (cost_meas hPc hP ha μ)]
  refine lintegral_mono fun x => ?_
  have h0 := pst_pos ha μ₀ x
  have h1 := pst_pos ha μ x
  have h2 := hP x
  dsimp only
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  generalize pst a μ₀ x = u at *
  generalize pst a μ x = v at *
  have : PT x / v + PT x / u ^ 2 * v - 2 * (PT x / u) = PT x * (u - v) ^ 2 / (v * u ^ 2) := by
    field_simp; ring
  have : 0 ≤ PT x * (u - v) ^ 2 / (v * u ^ 2) := by positivity
  linarith

/-- **Sufficient condition.** If the first variation never exceeds the cost, `μ₀` is optimal. -/
theorem optimal_of_phi_le (ha : 0 < a) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (hf : cost a PT μ₀ ≠ ∞) (h : ∀ y, phi a PT μ₀ y ≤ cost a PT μ₀) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    cost a PT μ₀ ≤ cost a PT μ := by
  have h1 := key_ineq hPc hP ha μ₀ μ
  have h2 : ∫⁻ y, phi a PT μ₀ y ∂μ ≤ cost a PT μ₀ := by
    calc _ ≤ ∫⁻ y, cost a PT μ₀ ∂μ := lintegral_mono h
      _ = _ := by simp
  have h3 : cost a PT μ₀ + cost a PT μ₀ ≤ cost a PT μ + cost a PT μ₀ := by
    rw [← two_mul]; exact h1.trans (by gcongr)
  exact (ENNReal.add_le_add_iff_right hf).1 h3

lemma pst_mix (ha : 0 < a) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (y : ℝ) {e : ℝ}
    (h0 : 0 ≤ e) (h1 : e ≤ 1) (x : ℝ) :
    pst a (ENNReal.ofReal (1 - e) • μ₀ + ENNReal.ofReal e • Measure.dirac y) x
      = (1 - e) * pst a μ₀ x + e * K a (x - y) := by
  unfold pst
  rw [integral_add_measure ((K_int ha μ₀ x).smul_measure (by simp))
    ((K_int ha _ x).smul_measure (by simp)), integral_smul_measure, integral_smul_measure]
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]
  simp

/-- **Necessary condition.** At an optimum with finite cost, no restart point improves things. -/
theorem phi_le_of_optimal (ha : 0 < a) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (hf : cost a PT μ₀ ≠ ∞)
    (h : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → cost a PT μ₀ ≤ cost a PT μ) (y : ℝ) :
    phi a PT μ₀ y ≤ cost a PT μ₀ := by
  set k : ℝ → ℝ := fun x => K a (x - y) with hk
  have hkp : ∀ x, 0 < k x := fun x => K_pos ha _
  have hkc : Continuous k := (K_cont a).comp (by fun_prop)
  set e : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 2) with he
  have he0 : ∀ n, 0 < e n := fun n => by simp only [he]; positivity
  have he1 : ∀ n, e n < 1 := fun n => by
    simp only [he]; rw [div_lt_one (by positivity)]; have := n.cast_nonneg (α := ℝ); linarith
  set q : ℕ → ℝ → ℝ := fun n x => (1 - e n) * pst a μ₀ x + e n * k x with hq
  have hqp : ∀ n x, 0 < q n x := fun n x => by
    have := pst_pos ha μ₀ x; have := hkp x; have := he0 n; have := he1 n
    have h5 : 0 < 1 - e n := by linarith
    simp only [hq]; positivity
  have hqc : ∀ n, Continuous (q n) := fun n =>
    (continuous_const.mul (pst_cont ha μ₀)).add (continuous_const.mul hkc)
  have step : ∀ n, ∫⁻ x, ENNReal.ofReal (PT x * k x / (pst a μ₀ x * q n x)) ≤ cost a PT μ₀ := by
    intro n
    have hn0 := he0 n
    have hn1 := he1 n
    have hprob : IsProbabilityMeasure
        (ENNReal.ofReal (1 - e n) • μ₀ + ENNReal.ofReal (e n) • Measure.dirac y) := ⟨by
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) hn0.le]; simp⟩
    have h1 := h _ hprob
    have h2 : cost a PT (ENNReal.ofReal (1 - e n) • μ₀ + ENNReal.ofReal (e n) • Measure.dirac y)
        = ∫⁻ x, ENNReal.ofReal (PT x / q n x) := by
      unfold cost; refine lintegral_congr fun x => ?_
      rw [pst_mix hPc hP ha μ₀ y hn0.le hn1.le]
    rw [h2] at h1
    have hm1 : Measurable fun x => ENNReal.ofReal (PT x / q n x) :=
      ENNReal.measurable_ofReal.comp (hPc.div (hqc n) fun x => (hqp n x).ne').measurable
    have hm2 : Measurable fun x => ENNReal.ofReal (PT x * k x / (pst a μ₀ x * q n x)) :=
      ENNReal.measurable_ofReal.comp ((hPc.mul hkc).div ((pst_cont ha μ₀).mul (hqc n))
        fun x => (mul_pos (pst_pos ha μ₀ x) (hqp n x)).ne').measurable
    have h3 : cost a PT μ₀ = ENNReal.ofReal (1 - e n) * (∫⁻ x, ENNReal.ofReal (PT x / q n x))
        + ENNReal.ofReal (e n) * ∫⁻ x, ENNReal.ofReal (PT x * k x / (pst a μ₀ x * q n x)) := by
      rw [← lintegral_const_mul _ hm1, ← lintegral_const_mul _ hm2, ← lintegral_add_left
        (hm1.const_mul _)]
      unfold cost
      refine lintegral_congr fun x => ?_
      have a1 := pst_pos ha μ₀ x
      have a2 := hqp n x
      have a3 := hkp x
      have a4 := hP x
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hn0.le,
        ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity)) (by positivity)]
      congr 1
      have a5 : q n x = (1 - e n) * pst a μ₀ x + e n * k x := rfl
      field_simp
      rw [a5]; ring
    set I := ∫⁻ x, ENNReal.ofReal (PT x * k x / (pst a μ₀ x * q n x))
    have h4 : ENNReal.ofReal (1 - e n) * cost a PT μ₀ + ENNReal.ofReal (e n) * I
        ≤ ENNReal.ofReal (1 - e n) * cost a PT μ₀ + ENNReal.ofReal (e n) * cost a PT μ₀ := by
      calc _ ≤ cost a PT μ₀ := by conv_rhs => rw [h3]
                                  gcongr
        _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hn0.le]; simp
    have h5 := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (by simp) hf)).1 h4
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hn0) (by simp)).1 h5
  have helim : Tendsto e atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun n => ?_
    simp [he]
  have hlim : ∀ x, Tendsto (fun n => ENNReal.ofReal (PT x * k x / (pst a μ₀ x * q n x))) atTop
      (𝓝 (ENNReal.ofReal (PT x / pst a μ₀ x ^ 2 * K a (x - y)))) := by
    intro x
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    have a1 := (pst_pos ha μ₀ x).ne'
    have hqlim : Tendsto (fun n => q n x) atTop (𝓝 (pst a μ₀ x)) := by
      have := ((tendsto_const_nhds (x := (1:ℝ)).sub helim).mul_const (pst a μ₀ x)).add
        (helim.mul_const (k x))
      simpa using this
    have := (tendsto_const_nhds (x := PT x * k x)).div
      ((tendsto_const_nhds (x := pst a μ₀ x)).mul hqlim) (by simpa using a1)
    convert this using 2
    simp only [hk]; field_simp
  calc phi a PT μ₀ y
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal (PT x * k x / (pst a μ₀ x * q n x))) atTop := by
        unfold phi; exact lintegral_congr fun x => (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (PT x * k x / (pst a μ₀ x * q n x))) atTop :=
        lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp
          ((hPc.mul hkc).div ((pst_cont ha μ₀).mul (hqc n))
            fun x => (mul_pos (pst_pos ha μ₀ x) (hqp n x)).ne').measurable
    _ ≤ liminf (fun _ : ℕ => cost a PT μ₀) atTop := liminf_le_liminf (Eventually.of_forall step)
    _ = _ := by simp

lemma phi_harnack (ha : 0 < a) (μ : Measure ℝ) [IsProbabilityMeasure μ] (y y' : ℝ) :
    phi a PT μ y' ≤ ENNReal.ofReal (exp (a * |y - y'|)) * phi a PT μ y := by
  have hm : Measurable fun x => ENNReal.ofReal (PT x / pst a μ x ^ 2 * K a (x - y)) :=
    ENNReal.measurable_ofReal.comp ((hPc.div ((pst_cont ha μ).pow 2)
      fun x => (pow_pos (pst_pos ha μ x) 2).ne').mul ((K_cont a).comp (by fun_prop))).measurable
  have hx : ∀ x, ENNReal.ofReal (PT x / pst a μ x ^ 2 * K a (x - y')) ≤
      ENNReal.ofReal (exp (a * |y - y'|)) * ENNReal.ofReal (PT x / pst a μ x ^ 2 * K a (x - y)) := by
    intro x
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have h0 : 0 ≤ PT x / pst a μ x ^ 2 := div_nonneg (hP x) (by positivity)
    calc _ ≤ PT x / pst a μ x ^ 2 * (exp (a * |y - y'|) * K a (x - y)) := by
          gcongr; exact K_harnack ha x y y'
      _ = _ := by ring
  calc phi a PT μ y' ≤ ∫⁻ x, ENNReal.ofReal (exp (a * |y - y'|)) *
          ENNReal.ofReal (PT x / pst a μ x ^ 2 * K a (x - y)) := lintegral_mono hx
    _ = _ := lintegral_const_mul _ hm

/-- At an optimum the first variation equals the cost on the support of the distribution. -/
theorem phi_eq_on_support (ha : 0 < a) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (hf : cost a PT μ₀ ≠ ∞) (h : ∀ y, phi a PT μ₀ y ≤ cost a PT μ₀) {y : ℝ}
    (hy : y ∈ μ₀.support) : phi a PT μ₀ y = cost a PT μ₀ := by
  refine le_antisymm (h y) (not_lt.1 fun hlt => ?_)
  have hphim : Measurable (phi a PT μ₀) := (phi_meas hPc hP ha μ₀).lintegral_prod_left
  -- a neighbourhood where `phi < cost`
  have hnb : ∀ᶠ y' in 𝓝 y, phi a PT μ₀ y' < cost a PT μ₀ := by
    have hfin : phi a PT μ₀ y ≠ ∞ := (hlt.trans_le le_top).ne
    have ht : Tendsto (fun y' => ENNReal.ofReal (exp (a * |y - y'|)) * phi a PT μ₀ y) (𝓝 y)
        (𝓝 (ENNReal.ofReal (exp (a * |y - y|)) * phi a PT μ₀ y)) := by
      apply ENNReal.Tendsto.mul_const _ (Or.inr hfin)
      apply (ENNReal.continuous_ofReal.tendsto _).comp
      exact Continuous.tendsto (by fun_prop) y
    have hv : ENNReal.ofReal (exp (a * |y - y|)) * phi a PT μ₀ y < cost a PT μ₀ := by simpa using hlt
    filter_upwards [ht.eventually_lt_const hv] with y' hy'
    exact (phi_harnack hPc hP ha μ₀ y y').trans_lt hy'
  have hpos := (Measure.mem_support_iff_forall y).1 hy _ hnb
  have hae : ∀ᵐ z ∂μ₀, phi a PT μ₀ z = cost a PT μ₀ := by
    have h1 : ∫⁻ z, phi a PT μ₀ z ∂μ₀ = ∫⁻ z, cost a PT μ₀ ∂μ₀ := by
      rw [lintegral_phi_self hPc hP ha]; simp
    exact ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ h) (by rw [lintegral_phi_self hPc hP ha]; exact hf)
      aemeasurable_const h1.ge
  have : μ₀ {z | phi a PT μ₀ z < cost a PT μ₀} = 0 := by
    refine measure_mono_null ?_ hae
    intro z hz; exact ne_of_lt hz
  exact hpos.ne' this

end cost
end Resetting
end Part1

section Part2
namespace Resetting
variable {a : ℝ}

/-! ### The stationary density determines the restart distribution -/

lemma exp_int_Ioi {b : ℝ} (hb : 0 < b) : IntegrableOn (fun x => exp (-(b * x))) (Ioi 0) := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0

lemma K_integrable (ha : 0 < a) : Integrable (K a) := by
  have h : IntegrableOn (K a) (Ioi 0) := by
    have h0 : IntegrableOn (fun x => a / 2 * exp (-(a * x))) (Ioi 0) := (exp_int_Ioi ha).const_mul (a/2)
    refine h0.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [K, abs_of_pos (mem_Ioi.1 hx)]
  have h2 : IntegrableOn (K a) (Iic 0) := by
    have := IntegrableOn.comp_neg ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr h)
    rw [show -(Ici (0:ℝ)) = Iic 0 by ext; simp] at this
    exact this.congr_fun (fun x _ => K_neg a x) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  exact h2.union h

/-- Fourier integral of the kernel. -/
def cK (a t : ℝ) : ℂ := ∫ x, (K a x : ℂ) * Complex.exp (t * x * Complex.I)

lemma cK_eq (ha : 0 < a) (t : ℝ) : cK a t = a ^ 2 / (a ^ 2 + t ^ 2) := by
  have hi : Integrable (fun x : ℝ => (K a x : ℂ) * Complex.exp (t * x * Complex.I)) := by
    refine (K_integrable ha).ofReal.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [show (t * x * Complex.I : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  unfold cK
  rw [← integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hi, compl_Iic]
  have h1 : ∫ x in Iic (0:ℝ), (K a x : ℂ) * Complex.exp (t * x * Complex.I)
      = a / 2 * (1 / (a + t * Complex.I)) := by
    have := integral_exp_mul_complex_Iic (a := (a + t * Complex.I : ℂ)) (by simpa using ha) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at this
    rw [← this, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
    simp only [K, abs_of_nonpos (mem_Iic.1 hx)]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have h2 : ∫ x in Ioi (0:ℝ), (K a x : ℂ) * Complex.exp (t * x * Complex.I)
      = a / 2 * (1 / (a - t * Complex.I)) := by
    have := integral_exp_mul_complex_Ioi (a := (-a + t * Complex.I : ℂ)) (by simpa using ha) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at this
    rw [show (1 / (a - t * Complex.I) : ℂ) = -1 / (-a + t * Complex.I) by
      rw [show (-a + t * Complex.I : ℂ) = -(a - t * Complex.I) by ring, div_neg, neg_div, neg_neg],
      ← this, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [K, abs_of_pos (mem_Ioi.1 hx)]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [h1, h2]
  have e1 : (a + t * Complex.I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have e2 : (a - t * Complex.I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have e3 : (a ^ 2 + t ^ 2 : ℂ) = (a + t * Complex.I) * (a - t * Complex.I) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [e3]; field_simp; ring

lemma cK_ne (ha : 0 < a) (t : ℝ) : cK a t ≠ 0 := by
  rw [cK_eq ha]
  have : (a ^ 2 + t ^ 2 : ℂ) ≠ 0 := by
    have : a ^ 2 + t ^ 2 ≠ 0 := by positivity
    exact_mod_cast this
  have h2 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  positivity

lemma K_integral (ha : 0 < a) : ∫ x, K a x = 1 := by
  have := cK_eq ha 0
  unfold cK at this
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at this
  rw [integral_complex_ofReal] at this
  have h2 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h3 : ((a:ℂ) ^ 2 / (a ^ 2 + 0 ^ 2)) = 1 := by field_simp; simp
  rw [h3] at this; exact_mod_cast this

lemma prod_int (ha : 0 < a) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry fun (x z : ℝ) => K a (x - z)) (volume.prod μ) := by
  have hc : Continuous (Function.uncurry fun (x z : ℝ) => K a (x - z)) :=
    (K_cont a).comp (continuous_fst.sub continuous_snd)
  rw [integrable_prod_iff' hc.aestronglyMeasurable]
  constructor
  · exact ae_of_all _ fun z => (K_integrable ha).comp_sub_right z
  · have : (fun z => ∫ x, ‖Function.uncurry (fun (x z : ℝ) => K a (x - z)) (x, z)‖) = fun _ => 1 := by
      ext z
      simp only [Function.uncurry, norm_eq_abs, abs_of_pos (K_pos ha _)]
      rw [integral_sub_right_eq_self (K a) z, K_integral ha]
    rw [this]; exact integrable_const _

lemma pst_integrable (ha : 0 < a) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (pst a μ) :=
  (prod_int ha μ).integral_prod_left

lemma pst_integral (ha : 0 < a) (μ : Measure ℝ) [IsProbabilityMeasure μ] : ∫ x, pst a μ x = 1 := by
  unfold pst
  rw [integral_integral_swap (prod_int ha μ)]
  have : ∀ z, ∫ x, K a (x - z) = 1 := fun z => by
    rw [integral_sub_right_eq_self (K a) z, K_integral ha]
  simp [this]

lemma fourier_pst (ha : 0 < a) (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    ∫ x, (pst a μ x : ℂ) * Complex.exp (t * x * Complex.I) = cK a t * charFun μ t := by
  have h1 : ∀ x, (pst a μ x : ℂ) * Complex.exp (t * x * Complex.I)
      = ∫ z, (K a (x - z) : ℂ) * Complex.exp (t * x * Complex.I) ∂μ := by
    intro x; unfold pst
    rw [integral_mul_const, integral_complex_ofReal]
  simp_rw [h1]
  rw [integral_integral_swap]
  · rw [charFun_apply_real, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have := integral_sub_right_eq_self (μ := volume)
      (fun x : ℝ => (K a x : ℂ) * Complex.exp (t * (x + z) * Complex.I)) z
    dsimp only at this ⊢
    push_cast at this
    simp only [sub_add_cancel] at this
    rw [this]; unfold cK
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [mul_assoc (K a x : ℂ), ← Complex.exp_add]; congr 2; ring
  · refine (prod_int ha μ).ofReal.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [show (t * x.1 * Complex.I : ℂ) = ((t * x.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

/-- The restart distribution can be read off from the stationary density. -/
theorem pst_injective (ha : 0 < a) (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : pst a μ = pst a ν) : μ = ν := by
  apply Measure.ext_of_charFun
  ext t
  have h1 := fourier_pst ha μ t
  rw [h, fourier_pst ha ν t] at h1
  exact (mul_left_cancel₀ (cK_ne ha t) h1).symm

variable {PT : ℝ → ℝ}

/-- **Uniqueness.** Two optimal restart distributions with finite cost coincide. -/
theorem optimal_unique (ha : 0 < a) (hPc : Continuous PT) (hP : ∀ x, 0 < PT x)
    (μ₀ μ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (hf : cost a PT μ₀ ≠ ∞)
    (h : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → cost a PT μ₀ ≤ cost a PT ν)
    (he : cost a PT μ = cost a PT μ₀) : μ = μ₀ := by
  have hP' := fun x => (hP x).le
  have hphi := phi_le_of_optimal hPc hP' ha μ₀ hf h
  have h2 : ∫⁻ y, phi a PT μ₀ y ∂μ ≤ cost a PT μ₀ := by
    calc _ ≤ ∫⁻ y, cost a PT μ₀ ∂μ := lintegral_mono hphi
      _ = _ := by simp
  rw [lintegral_phi hPc hP' ha] at h2
  have m1 := cost_meas hPc hP' ha μ₀
  have m2 := cost_meas hPc hP' ha μ
  have hsum : ∫⁻ x, (ENNReal.ofReal (PT x / pst a μ x)
      + ENNReal.ofReal (PT x / pst a μ₀ x ^ 2 * pst a μ x)) ≤
      ∫⁻ x, 2 * ENNReal.ofReal (PT x / pst a μ₀ x) := by
    rw [lintegral_add_left m2, lintegral_const_mul _ m1, two_mul]
    exact add_le_add he.le h2
  have hfin : ∫⁻ x, 2 * ENNReal.ofReal (PT x / pst a μ₀ x) ≠ ∞ := by
    rw [lintegral_const_mul _ m1]; exact ENNReal.mul_ne_top (by simp) hf
  have q := fun x => pst_pos ha μ₀ x
  have q' := fun x => pst_pos ha μ x
  have hid : ∀ x, PT x / pst a μ x + PT x / pst a μ₀ x ^ 2 * pst a μ x = 2 * (PT x / pst a μ₀ x)
      + PT x * (pst a μ₀ x - pst a μ x) ^ 2 / (pst a μ x * pst a μ₀ x ^ 2) := fun x => by
    have := (q x).ne'; have := (q' x).ne'
    field_simp; ring
  have hR : ∀ x, ENNReal.ofReal (PT x / pst a μ x) + ENNReal.ofReal (PT x / pst a μ₀ x ^ 2 * pst a μ x)
      = ENNReal.ofReal (PT x / pst a μ x + PT x / pst a μ₀ x ^ 2 * pst a μ x) := fun x => by
    have := q x; have := q' x; have := hP x
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  have hL : ∀ x, 2 * ENNReal.ofReal (PT x / pst a μ₀ x) = ENNReal.ofReal (2 * (PT x / pst a μ₀ x)) :=
    fun x => by rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have hle : ∀ x, 2 * ENNReal.ofReal (PT x / pst a μ₀ x) ≤ ENNReal.ofReal (PT x / pst a μ x)
      + ENNReal.ofReal (PT x / pst a μ₀ x ^ 2 * pst a μ x) := fun x => by
    rw [hR, hL, hid]
    apply ENNReal.ofReal_le_ofReal
    have := q x; have := q' x; have := hP x
    have : 0 ≤ PT x * (pst a μ₀ x - pst a μ x) ^ 2 / (pst a μ x * pst a μ₀ x ^ 2) := by positivity
    linarith
  have m3 : Measurable fun x => ENNReal.ofReal (PT x / pst a μ₀ x ^ 2 * pst a μ x) :=
    ENNReal.measurable_ofReal.comp ((hPc.div ((pst_cont ha μ₀).pow 2)
      fun x => (pow_pos (q x) 2).ne').mul (pst_cont ha μ)).measurable
  have hae := ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hle) hfin (m2.add m3).aemeasurable hsum
  have hae2 : pst a μ =ᵐ[volume] pst a μ₀ := by
    filter_upwards [hae] with x hx
    rw [hR, hL, hid] at hx
    have h1 := q x; have h2 := q' x; have h3 := hP x
    have h4 := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 hx
    have h5 : PT x * (pst a μ₀ x - pst a μ x) ^ 2 / (pst a μ x * pst a μ₀ x ^ 2) = 0 := by linarith
    have h6 : (pst a μ₀ x - pst a μ x) ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 h5 with h | h
      · exact (mul_eq_zero.1 h).resolve_left h3.ne'
      · exact absurd h (by positivity)
    have := pow_eq_zero_iff (two_ne_zero) |>.1 h6
    linarith
  exact pst_injective ha μ μ₀ (Continuous.ae_eq_iff_eq volume (pst_cont ha μ) (pst_cont ha μ₀) |>.1 hae2)

end Resetting
end Part2

section Part3
namespace Resetting
variable {a : ℝ}

/-! ### Where restarts are never made -/

/-- Second difference of the kernel. -/
lemma K_second (ha : 0 < a) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    2 * cosh (a * s) * K a x - K a (x - s) - K a (x + s) = a * max 0 (sinh (a * (s - |x|))) := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    rw [abs_neg, K_neg, show -x - s = -(x + s) by ring, show -x + s = -(x - s) by ring, K_neg, K_neg] at this
    linarith
  have e1 : ∀ u v : ℝ, exp (u + v) = exp u * exp v := exp_add
  unfold K
  rw [abs_of_nonneg hx, abs_of_nonneg (by linarith : 0 ≤ x + s), cosh_eq]
  rcases le_total s x with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - s), max_eq_left]
    · rw [show -(a * (x - s)) = a * s + -(a * x) by ring, show -(a * (x + s)) = -(a * s) + -(a * x) by ring,
        e1, e1]; ring
    · rw [sinh_nonpos_iff]; nlinarith
  · rw [abs_of_nonpos (by linarith : x - s ≤ 0), max_eq_right, sinh_eq]
    · rw [show -(a * -(x - s)) = -(a * s) + a * x by ring, show -(a * (x + s)) = -(a * s) + -(a * x) by ring,
        show a * (s - x) = a * s + -(a * x) by ring, show -(a * s + -(a * x)) = -(a * s) + a * x by ring,
        e1, e1, e1]; ring
    · rw [sinh_nonneg_iff]; nlinarith

/-- A stationary density under resetting is never too concave: the discrete form of
`p* - p*''/a² ≥ 0`. -/
lemma pst_second (ha : 0 < a) (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 < s) (x : ℝ) :
    pst a μ (x - s) + pst a μ (x + s) ≤ 2 * cosh (a * s) * pst a μ x := by
  unfold pst
  rw [← integral_const_mul, ← integral_add (K_int ha μ _) (K_int ha μ _)]
  refine integral_mono ((K_int ha μ _).add (K_int ha μ _)) ((K_int ha μ x).const_mul _) fun z => ?_
  have := K_second ha hs (x - z)
  have h2 : 0 ≤ a * max 0 (sinh (a * (s - |x - z|))) := by positivity
  rw [show x - z - s = x - s - z by ring, show x - z + s = x + s - z by ring] at this
  dsimp only; linarith

/-- If a weighted average of `h` against the kernel is constant near `y`, then `h y` is that constant. -/
lemma eq_of_conv_const (ha : 0 < a) {h : ℝ → ℝ} (hc : Continuous h) {C y δ : ℝ} (hδ : 0 < δ)
    (hi : ∀ w, Integrable fun x => h x * K a (x - w))
    (hC : ∀ w, |w - y| ≤ δ → ∫ x, h x * K a (x - w) = C) : h y = C := by
  -- the window function
  have key : ∀ s, 0 < s → s ≤ δ → ∫ x, (h x - C) * max 0 (sinh (a * (s - |x - y|))) = 0 := by
    intro s hs hsd
    have hk : ∀ w, Integrable fun x => K a (x - w) := fun w => (K_integrable ha).comp_sub_right w
    have hk1 : ∀ w, ∫ x, K a (x - w) = 1 := fun w => by
      rw [integral_sub_right_eq_self (K a) w, K_integral ha]
    have hg : ∀ w, Integrable fun x => (h x - C) * K a (x - w) := fun w => by
      refine ((hi w).sub ((hk w).const_mul C)).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply]; ring
    have hg0 : ∀ w, |w - y| ≤ δ → ∫ x, (h x - C) * K a (x - w) = 0 := fun w hw => by
      simp only [sub_mul]
      rw [integral_sub (hi w) ((hk w).const_mul C), hC w hw, integral_const_mul, hk1]; ring
    have e : ∀ x, (h x - C) * max 0 (sinh (a * (s - |x - y|))) = a⁻¹ * (2 * cosh (a * s) *
        ((h x - C) * K a (x - y)) - (h x - C) * K a (x - (y + s)) - (h x - C) * K a (x - (y - s))) := by
      intro x
      have := K_second ha hs (x - y)
      rw [show x - y - s = x - (y + s) by ring, show x - y + s = x - (y - s) by ring] at this
      have h2 : max 0 (sinh (a * (s - |x - y|))) = a⁻¹ * (2 * cosh (a * s) * K a (x - y)
        - K a (x - (y + s)) - K a (x - (y - s))) := by rw [this]; field_simp
      rw [h2]; ring
    simp_rw [e]
    have g1 := (hg y).const_mul (2 * cosh (a * s))
    have g2 := hg (y + s)
    have g3 := hg (y - s)
    have g4 : Integrable fun x => 2 * cosh (a * s) * ((h x - C) * K a (x - y))
        - (h x - C) * K a (x - (y + s)) := g1.sub g2
    rw [integral_const_mul, integral_sub g4 g3, integral_sub g1 g2, integral_const_mul,
      hg0 y (by simpa using hδ.le),
      hg0 (y + s) (by simpa [abs_of_pos hs] using hsd), hg0 (y - s) (by simpa [abs_of_pos hs] using hsd)]
    simp
  by_contra hne
  -- near `y` the function `h - C` keeps its sign
  obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, ∀ x, |x - y| < ε → 0 < (h x - C) * (h y - C) := by
    have hct : Continuous fun x => (h x - C) * (h y - C) := by fun_prop
    have h0 : 0 < (h y - C) * (h y - C) := mul_self_pos.2 (sub_ne_zero.2 hne)
    have := hct.tendsto y |>.eventually_const_lt h0
    obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨ε, hε, fun x hx => hh (by rwa [Real.dist_eq])⟩
  set s := min ε δ
  have hs : 0 < s := lt_min hε hδ
  have h0 := key s hs (min_le_right _ _)
  have h1 : ∫ x, (h x - C) * (h y - C) * max 0 (sinh (a * (s - |x - y|))) = 0 := by
    have : ∀ x, (h x - C) * (h y - C) * max 0 (sinh (a * (s - |x - y|)))
        = (h y - C) * ((h x - C) * max 0 (sinh (a * (s - |x - y|)))) := fun x => by ring
    simp_rw [this]; rw [integral_const_mul, h0, mul_zero]
  have hF : Continuous fun x => (h x - C) * (h y - C) * max 0 (sinh (a * (s - |x - y|))) :=
    ((hc.sub continuous_const).mul continuous_const).mul
      (continuous_const.max (continuous_sinh.comp (by fun_prop)))
  have hnn : ∀ x, 0 ≤ (h x - C) * (h y - C) * max 0 (sinh (a * (s - |x - y|))) := by
    intro x
    by_cases hx : |x - y| < s
    · exact mul_nonneg (hεs x (hx.trans_le (min_le_left _ _))).le (le_max_left _ _)
    · rw [max_eq_left, mul_zero]
      rw [sinh_nonpos_iff]; push Not at hx; nlinarith
  have hcs : HasCompactSupport fun x => (h x - C) * (h y - C) * max 0 (sinh (a * (s - |x - y|))) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := y - s) (b := y + s)) fun x hx => ?_
    rw [max_eq_left, mul_zero]
    rw [sinh_nonpos_iff]
    have : s ≤ |x - y| := by
      by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
      exact hx ⟨by linarith, by linarith⟩
    nlinarith
  have hpos : 0 < ∫ x, (h x - C) * (h y - C) * max 0 (sinh (a * (s - |x - y|))) := by
    refine hF.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs hnn (x := y) ?_
    have : 0 < sinh (a * (s - |y - y|)) := by rw [sinh_pos_iff]; simp; positivity
    rw [max_eq_right this.le]
    exact (mul_pos (hεs y (by simpa using hε)) this).ne'
  linarith

variable {PT : ℝ → ℝ}

/-- On any open interval contained in the support of an optimal distribution, the stationary
density is proportional to the square root of the target density. -/
theorem sqrt_law_on_support (ha : 0 < a) (hPc : Continuous PT) (hP : ∀ x, 0 < PT x)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (hf : cost a PT μ₀ ≠ ∞)
    (h : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → cost a PT μ₀ ≤ cost a PT ν)
    {y : ℝ} (hy : μ₀.support ∈ 𝓝 y) :
    PT y = (cost a PT μ₀).toReal * pst a μ₀ y ^ 2 := by
  have hP' := fun x => (hP x).le
  have hphi := phi_le_of_optimal hPc hP' ha μ₀ hf h
  have q := fun x => pst_pos ha μ₀ x
  have hc : Continuous fun x => PT x / pst a μ₀ x ^ 2 :=
    hPc.div ((pst_cont ha μ₀).pow 2) fun x => (pow_pos (q x) 2).ne'
  have hnn : ∀ w x, 0 ≤ PT x / pst a μ₀ x ^ 2 * K a (x - w) := fun w x =>
    mul_nonneg (div_nonneg (hP' x) (by positivity)) (K_pos ha _).le
  have hcc : ∀ w, Continuous fun x => PT x / pst a μ₀ x ^ 2 * K a (x - w) := fun w =>
    hc.mul ((K_cont a).comp (by fun_prop))
  obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hy
  have := eq_of_conv_const ha hc (C := (cost a PT μ₀).toReal) (y := y) hδ
    (fun w => by
      refine ⟨(hcc w).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hnn w))]
      exact (hphi w).trans_lt hf.lt_top)
    (fun w hw => by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hnn w)) (hcc w).aestronglyMeasurable]
      congr 1
      exact phi_eq_on_support hPc hP' ha μ₀ hf hphi (hb (by simpa [Real.dist_eq] using hw)))
  have q2 := q y
  field_simp at this
  linarith

/-- **The question of Evans and Majumdar.** If no restart distribution has a stationary density
proportional to `√P_T` (the unconstrained optimum (54) of the paper is unphysical), then an optimal
distribution vanishes on some open interval. -/
theorem vanishes_on_interval (ha : 0 < a) (hPc : Continuous PT) (hP : ∀ x, 0 < PT x)
    (hun : ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ c > 0, ∀ x, pst a μ x = c * √(PT x))
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (hf : cost a PT μ₀ ≠ ∞)
    (h : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → cost a PT μ₀ ≤ cost a PT ν) :
    ∃ u v : ℝ, u < v ∧ μ₀ (Ioo u v) = 0 := by
  by_contra hno
  push Not at hno
  have hfull : μ₀.support = univ := by
    ext y; simp only [mem_univ, iff_true]
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hU
    rw [Real.ball_eq_Ioo] at hb
    exact (pos_iff_ne_zero.2 (hno _ _ (by linarith))).trans_le (measure_mono hb)
  have hs := fun y => sqrt_law_on_support ha hPc hP μ₀ hf h (y := y) (by rw [hfull]; exact univ_mem)
  set J := (cost a PT μ₀).toReal
  have hJ : 0 < J := by
    have h1 := hs 0; have h2 := hP 0
    have h3 : 0 ≤ J := ENNReal.toReal_nonneg
    rcases h3.eq_or_lt with h | h
    · rw [← h] at h1; simp at h1; linarith
    · exact h
  refine hun ⟨μ₀, inferInstance, 1 / √J, by positivity, fun x => ?_⟩
  rw [hs x, sqrt_mul hJ.le, sqrt_sq (pst_pos ha μ₀ x).le]
  field_simp

/-- If `√P_T` is twice differentiable and Eq. (56) of the paper is negative at one point, then it is
not the stationary density of any restart distribution. -/
theorem not_realisable (ha : 0 < a) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {x : ℝ}
    (hneg : g x - deriv (deriv g) x / a ^ 2 < 0) :
    ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ c > 0, ∀ x, pst a μ x = c * g x := by
  rintro ⟨μ, hμ, c, hc, hp⟩
  -- compare second derivatives at `s = 0` of `2 cosh(as) g(x) - g(x-s) - g(x+s) ≥ 0`
  set G : ℝ → ℝ := fun s => 2 * cosh (a * s) * g x - g (x - s) - g (x + s) with hG
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) g by simpa [one_add_one_eq_two] using hg)).2.2.differentiable
      (by norm_num)
  have h1 : ∀ s, HasDerivAt G (2 * (a * sinh (a * s)) * g x + deriv g (x - s) - deriv g (x + s)) s := by
    intro s
    have e1 : HasDerivAt (fun s => cosh (a * s)) (sinh (a * s) * a) s := by
      simpa using (hasDerivAt_id s |>.const_mul a).cosh
    have e2 : HasDerivAt (fun s => g (x - s)) (-deriv g (x - s)) s :=
      (hd (x - s)).hasDerivAt.comp_const_sub x s
    have e3 : HasDerivAt (fun s => g (x + s)) (deriv g (x + s)) s :=
      (hd (x + s)).hasDerivAt.comp_const_add x s
    convert (((e1.const_mul 2).mul_const (g x)).sub e2).sub e3 using 1; ring
  have h2 : HasDerivAt (fun s => 2 * (a * sinh (a * s)) * g x + deriv g (x - s) - deriv g (x + s))
      (2 * a ^ 2 * g x - 2 * deriv (deriv g) x) 0 := by
    have e1 : HasDerivAt (fun s => sinh (a * s)) (cosh (a * 0) * a) 0 := by
      simpa using (hasDerivAt_id (0:ℝ) |>.const_mul a).sinh
    have e2 : HasDerivAt (fun s => deriv g (x - s)) (-deriv (deriv g) x) 0 := by
      have := (hd2 (x - 0)).hasDerivAt.comp_const_sub x 0
      simpa using this
    have e3 : HasDerivAt (fun s => deriv g (x + s)) (deriv (deriv g) x) 0 := by
      have := (hd2 (x + 0)).hasDerivAt.comp_const_add x 0
      simpa using this
    convert ((((e1.const_mul a).const_mul 2).mul_const (g x)).add e2).sub e3 using 1
    simp; ring
  have hlt : 2 * a ^ 2 * g x - 2 * deriv (deriv g) x < 0 := by
    have : g x - deriv (deriv g) x / a ^ 2 = (2 * a ^ 2 * g x - 2 * deriv (deriv g) x) / (2 * a ^ 2) := by
      field_simp
    rw [this, div_neg_iff] at hneg
    rcases hneg with h | h
    · nlinarith [sq_nonneg a, h.2]
    · exact h.1
  -- the derivative of `G` is negative just to the right of zero
  have h3 : ∀ᶠ s in 𝓝[>] (0:ℝ), 2 * (a * sinh (a * s)) * g x + deriv g (x - s) - deriv g (x + s) < 0 := by
    have := (hasDerivAt_iff_tendsto_slope.1 h2).eventually_lt_const hlt
    have hsub : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun y hy => ne_of_gt hy
    filter_upwards [hsub this, self_mem_nhdsWithin] with s hs hs0
    rw [slope_def_field] at hs
    have hs0 : 0 < s := hs0
    simp only [mul_zero, sinh_zero, zero_mul, zero_add, sub_zero, add_zero, sub_self] at hs
    rw [div_neg_iff] at hs
    rcases hs with h | h
    · linarith [h.2]
    · exact h.1
  obtain ⟨ε, hε, hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
  have hε : (0:ℝ) < ε := hε
  have hanti : StrictAntiOn G (Icc 0 (ε / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s _ => (h1 s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(h1 s).deriv]; exact hh ⟨hs.1, by linarith [hs.2]⟩
  have h4 := hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith : (0:ℝ) < ε / 2)
  have h5 : G 0 = 0 := by simp [hG]; ring
  have h6 := pst_second ha μ (by linarith : 0 < ε / 2) x
  rw [hp, hp, hp] at h6
  have h7 : 0 ≤ c * G (ε / 2) := by simp only [hG]; linarith
  rw [h5] at h4
  nlinarith

end Resetting
end Part3

section Part4
namespace Resetting
variable {a : ℝ}

/-! ### Existence of an optimal restart distribution

Restart distributions are pushed to the extended line, where they form a compact space. Mass that
escapes to `±∞` never helps, so it can be put back. -/

/-- The kernel, extended by zero to `±∞`. -/
def KE (a x : ℝ) (u : EReal) : ℝ := if u = ⊤ ∨ u = ⊥ then 0 else K a (x - u.toReal)

lemma KE_coe (a x z : ℝ) : KE a x z = K a (x - z) := by simp [KE]
lemma KE_nonneg (ha : 0 < a) (x : ℝ) (u : EReal) : 0 ≤ KE a x u := by
  unfold KE; split_ifs; exacts [le_rfl, (K_pos ha _).le]
lemma KE_le (ha : 0 < a) (x : ℝ) (u : EReal) : KE a x u ≤ a / 2 := by
  unfold KE; split_ifs; exacts [by positivity, K_le ha _]

lemma K_tendsto (ha : 0 < a) (x : ℝ) : Tendsto (fun z => K a (x - z)) (cocompact ℝ) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ => a * |x - z|) (cocompact ℝ) atTop := by
    have : Tendsto (fun z : ℝ => ‖x - z‖) (cocompact ℝ) atTop :=
      (tendsto_norm_cocompact_atTop (E := ℝ)).comp
        ((Homeomorph.subLeft x).isClosedEmbedding.tendsto_cocompact)
    exact this.const_mul_atTop ha
  have := (tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (a / 2)
  simpa [K, Function.comp_def] using this

lemma KE_cont (ha : 0 < a) (x : ℝ) : Continuous (KE a x) := by
  rw [continuous_iff_continuousAt]
  have hcc := K_tendsto ha x
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hcc
  intro u
  induction u with
  | coe z =>
    rw [← EReal.isOpenEmbedding_coe.continuousAt_iff]
    have : KE a x ∘ ((↑) : ℝ → EReal) = fun z => K a (x - z) := by ext z; exact KE_coe a x z
    rw [this]; exact ((K_cont a).comp (by fun_prop)).continuousAt
  | top =>
    rw [ContinuousAt, show KE a x ⊤ = 0 by simp [KE], tendsto_order]
    refine ⟨fun b hb => Eventually.of_forall fun u => hb.trans_le (KE_nonneg ha x u), fun b hb => ?_⟩
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hcc.2.eventually_lt_const hb)
    filter_upwards [Ioi_mem_nhds (EReal.coe_lt_top M)] with u hu
    induction u with
    | coe z => rw [KE_coe]; exact hM z (EReal.coe_lt_coe_iff.1 hu).le
    | top => simpa [KE] using hb
    | bot => simpa [KE] using hb
  | bot =>
    rw [ContinuousAt, show KE a x ⊥ = 0 by simp [KE], tendsto_order]
    refine ⟨fun b hb => Eventually.of_forall fun u => hb.trans_le (KE_nonneg ha x u), fun b hb => ?_⟩
    obtain ⟨M, hM⟩ := eventually_atBot.1 (hcc.1.eventually_lt_const hb)
    filter_upwards [Iio_mem_nhds (EReal.bot_lt_coe M)] with u hu
    induction u with
    | coe z => rw [KE_coe]; exact hM z (EReal.coe_lt_coe_iff.1 hu).le
    | top => simpa [KE] using hb
    | bot => simpa [KE] using hb

/-- Stationary density for a distribution on the extended line. -/
def pE (a : ℝ) (ν : Measure EReal) (x : ℝ) : ℝ := ∫ u, KE a x u ∂ν

lemma pE_map (ha : 0 < a) (μ : Measure ℝ) (x : ℝ) : pE a (μ.map (↑)) x = pst a μ x := by
  unfold pE pst
  rw [EReal.measurableEmbedding_coe.integral_map]
  simp only [KE_coe]

lemma KE_int (ha : 0 < a) (ν : Measure EReal) [IsFiniteMeasure ν] (x : ℝ) : Integrable (KE a x) ν :=
  Integrable.of_bound (C := a / 2) (KE_cont ha x).aestronglyMeasurable
    (ae_of_all _ fun u => by rw [norm_eq_abs, abs_of_nonneg (KE_nonneg ha x u)]; exact KE_le ha x u)

lemma pE_eq (ha : 0 < a) (ν : Measure EReal) [IsFiniteMeasure ν] (x : ℝ) :
    pE a ν x = pst a (ν.comap (↑)) x := by
  have h1 : (ν.comap ((↑) : ℝ → EReal)).map (↑) = ν.restrict (range ((↑) : ℝ → EReal)) :=
    EReal.measurableEmbedding_coe.map_comap ν
  rw [← pE_map ha, h1]
  unfold pE
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro u hu
  induction u with
  | coe z => exact absurd (mem_range_self z) hu
  | top => simp [KE]
  | bot => simp [KE]

lemma pE_tendsto (ha : 0 < a) {ν : ℕ → ProbabilityMeasure EReal} {ν₀ : ProbabilityMeasure EReal}
    (h : Tendsto ν atTop (𝓝 ν₀)) (x : ℝ) :
    Tendsto (fun n => pE a (ν n) x) atTop (𝓝 (pE a ν₀ x)) := by
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h
    (BoundedContinuousFunction.mkOfCompact ⟨KE a x, KE_cont ha x⟩)
  simpa [pE] using this

variable {PT : ℝ → ℝ}

/-- **Existence.** If some restart distribution has finite cost, an optimal one exists. -/
theorem exists_optimal (ha : 0 < a) (hPc : Continuous PT) (hP : ∀ x, 0 < PT x)
    (hfin : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ cost a PT μ ≠ ∞) :
    ∃ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ ∧ cost a PT μ₀ ≠ ∞ ∧
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ → cost a PT μ₀ ≤ cost a PT μ := by
  have hP' := fun x => (hP x).le
  set S : Set ℝ≥0∞ := {c | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ cost a PT μ = c} with hS
  obtain ⟨μf, hμf, hμff⟩ := hfin
  have hne : S.Nonempty := ⟨_, μf, hμf, rfl⟩
  have hI : sInf S ≠ ∞ := ((sInf_le (show cost a PT μf ∈ S from ⟨μf, hμf, rfl⟩)).trans_lt hμff.lt_top).ne
  obtain ⟨c, -, hc, hcS⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow S)
  have hcS' : ∀ n, ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ cost a PT μ = c n := hcS
  choose m hm hmc using hcS'
  let ν : ℕ → ProbabilityMeasure EReal := fun n =>
    ⟨(m n).map ((↑) : ℝ → EReal), (Measure.isProbabilityMeasure_map_iff EReal.measurableEmbedding_coe.measurable.aemeasurable).2 (hm n)⟩
  obtain ⟨ν₀, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := ν) fun n => mem_univ _
  -- the cost of the limit, computed with extended division
  set L : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (PT x) * (ENNReal.ofReal (pE a ν₀ x))⁻¹ with hL
  have hLle : L ≤ sInf S := by
    have hx : ∀ x, Tendsto (fun n => ENNReal.ofReal (PT x / pst a (m (φ n)) x)) atTop
        (𝓝 (ENNReal.ofReal (PT x) * (ENNReal.ofReal (pE a ν₀ x))⁻¹)) := by
      intro x
      have h1 := pE_tendsto ha hlim x
      have h2 : Tendsto (fun n => ENNReal.ofReal (PT x) * (ENNReal.ofReal (pE a (ν (φ n)) x))⁻¹) atTop
          (𝓝 (ENNReal.ofReal (PT x) * (ENNReal.ofReal (pE a ν₀ x))⁻¹)) := by
        refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by simp))
        exact ((ContinuousInv.continuous_inv (G := ℝ≥0∞)).tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp h1)
      refine h2.congr fun n => ?_
      have h3 : pE a (ν (φ n)) x = pst a (m (φ n)) x := pE_map ha _ x
      have := pst_pos ha (m (φ n)) x
      rw [h3, ← ENNReal.ofReal_inv_of_pos this, ← ENNReal.ofReal_mul (hP' x), div_eq_mul_inv]
    calc L = ∫⁻ x, liminf (fun n => ENNReal.ofReal (PT x / pst a (m (φ n)) x)) atTop :=
          lintegral_congr fun x => (hx x).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (PT x / pst a (m (φ n)) x)) atTop :=
          lintegral_liminf_le fun n => cost_meas hPc hP' ha _
      _ = sInf S := by
          have : (fun n => ∫⁻ x, ENNReal.ofReal (PT x / pst a (m (φ n)) x)) = c ∘ φ := by
            ext n; exact hmc (φ n)
          rw [this]; exact (hc.comp hφ.tendsto_atTop).liminf_eq
  -- the part of the limit that did not escape
  set ρ : Measure ℝ := (ν₀ : Measure EReal).comap (↑) with hρ
  have hρ1 : ρ univ ≤ 1 := by
    rw [hρ, EReal.measurableEmbedding_coe.comap_apply]; exact prob_le_one
  have : IsFiniteMeasure ρ := ⟨hρ1.trans_lt ENNReal.one_lt_top⟩
  have hpρ : ∀ x, pE a ν₀ x = pst a ρ x := fun x => pE_eq ha _ x
  have hρ0 : ρ univ ≠ 0 := by
    intro h0
    have : ρ = 0 := Measure.measure_univ_eq_zero.1 h0
    have hLtop : L = ∞ := by
      rw [hL]
      have : ∀ x, ENNReal.ofReal (PT x) * (ENNReal.ofReal (pE a ν₀ x))⁻¹ = ∞ := fun x => by
        rw [hpρ, this]; simp [pst, ENNReal.mul_top, hP x]
      simp [this]
    exact hI (top_le_iff.1 (hLtop ▸ hLle))
  have hρt : ρ univ ≠ ∞ := measure_ne_top _ _
  have hprob : IsProbabilityMeasure ((ρ univ)⁻¹ • ρ) := ⟨by
    simp [ENNReal.inv_mul_cancel hρ0 hρt]⟩
  have hple : ∀ x, pst a ρ x ≤ pst a ((ρ univ)⁻¹ • ρ) x := by
    intro x; unfold pst
    rw [integral_smul_measure, smul_eq_mul]
    have h1 : 0 ≤ ∫ z, K a (x - z) ∂ρ := integral_nonneg fun z => (K_pos ha _).le
    have h2 : 1 ≤ ((ρ univ)⁻¹).toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono (by simpa using hρ0) (by simpa using hρ1)
    nlinarith
  have hcost : cost a PT ((ρ univ)⁻¹ • ρ) ≤ sInf S := by
    refine le_trans ?_ hLle
    refine lintegral_mono fun x => ?_
    have h1 := pst_pos ha ((ρ univ)⁻¹ • ρ) x
    dsimp only
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (hP' x), ENNReal.ofReal_inv_of_pos h1, hpρ]
    gcongr; exact hple x
  exact ⟨_, hprob, (hcost.trans_lt hI.lt_top).ne, fun μ hμ => hcost.trans (sInf_le ⟨μ, hμ, rfl⟩)⟩

end Resetting
end Part4

section Part5
namespace Resetting
variable {a : ℝ}

/-! ### A single-crossing comparison -/

/-- If `H` starts above the level `c`, crosses it at most once, and has exponential average `c` on
`(y, ∞)`, then its average against the shifted kernel is at most the one of `c`. -/
lemma tail_nonneg (ha : 0 < a) {H : ℝ → ℝ} {c y : ℝ}
    (hH : ∀ x x', y < x → x < x' → c ≤ H x' → c ≤ H x)
    (hi : ∀ w, IntegrableOn (fun x => (c - H x) * K a (x - w)) (Ioi y))
    (h0 : ∫ x in Ioi y, (c - H x) * K a (x - y) = 0) (w : ℝ) :
    0 ≤ ∫ x in Ioi y, (c - H x) * K a (x - w) := by
  have hKy : ∀ x ∈ Ioi y, 0 < K a (x - y) := fun x _ => K_pos ha _
  by_cases hall : ∀ x ∈ Ioi y, c ≤ H x
  · -- then the integrand of `h0` is nonpositive with zero integral
    have h1 : (fun x => -((c - H x) * K a (x - y))) =ᵐ[volume.restrict (Ioi y)] 0 := by
      refine (setIntegral_eq_zero_iff_of_nonneg_ae ?_ (hi y).neg).1 ?_
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
        have := hall x hx; have := hKy x hx
        show 0 ≤ -((c - H x) * K a (x - y)); nlinarith
      · show ∫ x in Ioi y, -((c - H x) * K a (x - y)) = 0
        rw [integral_neg, h0, neg_zero]
    have h2 : ∫ x in Ioi y, (c - H x) * K a (x - w) = 0 := by
      rw [← integral_zero ℝ ℝ (μ := volume.restrict (Ioi y))]
      refine integral_congr_ae ?_
      filter_upwards [h1] with x hx
      have h3 := K_pos ha (x - y)
      have : c - H x = 0 := by
        simp only [Pi.zero_apply, neg_eq_zero] at hx
        exact (mul_eq_zero.1 hx).resolve_right h3.ne'
      rw [this, zero_mul]
    rw [h2]
  push Not at hall
  obtain ⟨b, hb, hbH⟩ := hall
  -- the crossing point
  set S : Set ℝ := insert y {x | y < x ∧ c ≤ H x}
  have hSb : BddAbove S := ⟨b, by
    rintro x (rfl | ⟨hx, hxH⟩)
    · exact (mem_Ioi.1 hb).le
    · by_contra hlt; push Not at hlt
      exact absurd (hH b x hb hlt hxH) (not_le.2 hbH)⟩
  set s := sSup S
  have hys : y ≤ s := le_csSup hSb (mem_insert _ _)
  have hlt : ∀ x, y < x → x < s → c ≤ H x := fun x hx hxs => by
    obtain ⟨x', hx', hxx'⟩ := exists_lt_of_lt_csSup ⟨y, mem_insert _ _⟩ hxs
    rcases hx' with rfl | ⟨h1, h2⟩
    · exact absurd hx (not_lt.2 hxx'.le)
    · exact hH x x' hx hxx' h2
  have hgt : ∀ x, y < x → s < x → H x < c := fun x hx hxs => by
    by_contra hn; push Not at hn
    exact absurd (le_csSup hSb (show x ∈ S from Or.inr ⟨hx, hn⟩)) (not_le.2 hxs)
  -- the ratio of the two kernels is monotone on `(y, ∞)`
  set r : ℝ → ℝ := fun x => exp (a * (x - y) - a * |x - w|) with hr
  have hrK : ∀ x, y < x → K a (x - w) = r x * K a (x - y) := fun x hx => by
    simp only [hr, K, abs_of_pos (sub_pos.2 hx)]
    rw [mul_left_comm, ← exp_add]; congr 2; ring
  have hrm : Monotone r := by
    intro u v huv
    apply exp_le_exp.2
    have : |v - w| ≤ |u - w| + (v - u) := by
      have := abs_add_le (u - w) (v - u)
      rw [abs_of_nonneg (by linarith : 0 ≤ v - u)] at this
      rwa [show u - w + (v - u) = v - w by ring] at this
    nlinarith
  have h1 : ∫ x in Ioi y, (c - H x) * K a (x - w)
      = ∫ x in Ioi y, (r x - r s) * ((c - H x) * K a (x - y)) := by
    have h2 : ∫ x in Ioi y, (r x - r s) * ((c - H x) * K a (x - y))
        = ∫ x in Ioi y, ((c - H x) * K a (x - w) - r s * ((c - H x) * K a (x - y))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [hrK x hx]; ring
    rw [h2, integral_sub (hi w) ((hi y).const_mul _), integral_const_mul, h0]; ring
  rw [h1]
  refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
  have h3 := hKy x hx
  rcases lt_trichotomy x s with h | h | h
  · have h4 := hrm h.le; have h5 := hlt x hx h
    have : 0 ≤ (r x - r s) * (c - H x) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    rw [← mul_assoc]; positivity
  · rw [h]; simp
  · have h4 := hrm h.le; have h5 := hgt x hx h
    have : 0 ≤ (r x - r s) * (c - H x) := mul_nonneg (by linarith) (by linarith)
    rw [← mul_assoc]; positivity

/-- Left of `y` the shifted kernel is a multiple of the unshifted one. -/
lemma tail_zero (ha : 0 < a) {H : ℝ → ℝ} {c y : ℝ}
    (h0 : ∫ x in Ioi y, (c - H x) * K a (x - y) = 0) {w : ℝ} (hw : w ≤ y) :
    ∫ x in Ioi y, (c - H x) * K a (x - w) = 0 := by
  have : ∫ x in Ioi y, (c - H x) * K a (x - w)
      = ∫ x in Ioi y, exp (-(a * (y - w))) * ((c - H x) * K a (x - y)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : y < x := hx
    simp only [K, abs_of_pos (sub_pos.2 hx), abs_of_pos (by linarith : 0 < x - w)]
    rw [show -(a * (x - w)) = -(a * (y - w)) + -(a * (x - y)) by ring, exp_add]; ring
  rw [this, integral_const_mul, h0, mul_zero]

/-- Stationary density (up to normalisation) of the proposed optimum: `e^{-V}` on `[-y, y]`,
exponential decay outside. -/
def q (a : ℝ) (V : ℝ → ℝ) (y x : ℝ) : ℝ := exp (-V (min |x| y) - a * (|x| - min |x| y))

/-- The function whose value `1` marks the edge of the optimal interval. -/
def F (a : ℝ) (V : ℝ → ℝ) (y : ℝ) : ℝ := ∫ x in Ioi y, a * exp (2 * (V y - V x) + a * (x - y))

variable {V : ℝ → ℝ} {y : ℝ}

lemma q_in {x : ℝ} (h : |x| ≤ y) : q a V y x = exp (-V |x|) := by simp [q, min_eq_left h]
lemma q_out {x : ℝ} (h : y ≤ |x|) : q a V y x = exp (-V y - a * (|x| - y)) := by
  simp [q, min_eq_right h]
lemma q_pos (x : ℝ) : 0 < q a V y x := exp_pos _
lemma q_cont (hV : Continuous V) : Continuous (q a V y) := by unfold q; fun_prop

/-- **Optimality from the edge condition.** `μ` has stationary density proportional to `q`, is
carried by `[-y, y]`, and `F y ≤ 1`, with equality unless `y = 0`. -/
theorem optimal_of_edge (ha : 0 < a) (hVc : Continuous V) (hev : ∀ x, V (-x) = V x) (hy : 0 ≤ y)
    (hconv : ConvexOn ℝ (Ici y) V)
    (hint : IntegrableOn (fun x => exp (2 * (V y - V x) + a * (x - y))) (Ioi y))
    (hF : F a V y ≤ 1) (hF' : 0 < y → F a V y = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℝ} (hm : 0 < m)
    (hp : ∀ x, pst a μ x = q a V y x / m) (hsupp : ∀ᵐ w ∂μ, |w| ≤ y) :
    cost a (fun x => exp (-(2 * V x))) μ ≠ ∞ ∧ ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      cost a (fun x => exp (-(2 * V x))) μ ≤ cost a (fun x => exp (-(2 * V x))) ν := by
  set PT : ℝ → ℝ := fun x => exp (-(2 * V x)) with hPT
  have hPc : Continuous PT := by fun_prop
  have hP : ∀ x, 0 ≤ PT x := fun x => (exp_pos _).le
  have hVabs : ∀ x, V |x| = V x := fun x => by
    rcases abs_choice x with h | h <;> rw [h]; exact hev x
  set c := F a V y with hc
  have hc0 : 0 ≤ c := setIntegral_nonneg measurableSet_Ioi fun x _ => by positivity
  set H : ℝ → ℝ := fun x => PT x / q a V y x ^ 2 with hHdef
  have hHc : Continuous H := hPc.div ((q_cont hVc).pow 2) fun x => (pow_pos (q_pos x) 2).ne'
  have hHin : ∀ x, |x| ≤ y → H x = 1 := fun x hx => by
    simp only [hHdef, hPT, q_in hx, hVabs, ← exp_nat_mul, ← exp_sub]
    rw [exp_eq_one_iff]; push_cast; ring
  have hHout : ∀ x, y < x → H x = exp (2 * (V y - V x) + 2 * (a * (x - y))) := fun x hx => by
    have hx0 : 0 < x := hy.trans_lt hx
    simp only [hHdef, hPT, q_out (by rw [abs_of_pos hx0]; exact hx.le : y ≤ |x|), abs_of_pos hx0,
      ← exp_nat_mul, ← exp_sub]
    congr 1; push_cast; ring
  have hHev : ∀ x, H (-x) = H x := fun x => by simp only [hHdef, hPT, q, abs_neg, hev]
  have hHnn : ∀ x, 0 ≤ H x := fun x => by simp only [hHdef, hPT]; positivity
  -- integrability of the tail
  have hKe : ∀ x w, K a (x - w) ≤ exp (a * |y - w|) * K a (x - y) := fun x w => K_harnack ha x y w
  have htailH : ∀ w, IntegrableOn (fun x => H x * K a (x - w)) (Ioi y) := fun w => by
    have h1 : IntegrableOn (fun x => (a / 2 * exp (a * |y - w|)) *
        exp (2 * (V y - V x) + a * (x - y))) (Ioi y) := hint.const_mul _
    refine Integrable.mono' h1 ((hHc.mul ((K_cont a).comp (by fun_prop))).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have hx : y < x := hx
    rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (hHnn x) (K_pos ha _).le)]
    calc H x * K a (x - w) ≤ H x * (exp (a * |y - w|) * K a (x - y)) := by
          exact mul_le_mul_of_nonneg_left (hKe x w) (hHnn x)
      _ = _ := by
        rw [hHout x hx]; simp only [K, abs_of_pos (sub_pos.2 hx)]
        rw [show 2 * (V y - V x) + a * (x - y) = (2 * (V y - V x) + 2 * (a * (x - y)))
          + -(a * (x - y)) by ring, exp_add (2 * (V y - V x) + 2 * (a * (x - y)))]; ring
  have htail : ∀ w, IntegrableOn (fun x => (c - H x) * K a (x - w)) (Ioi y) := fun w => by
    have h1 : IntegrableOn (fun x => c * K a (x - w)) (Ioi y) :=
      (((K_integrable ha).comp_sub_right w).const_mul c).integrableOn
    refine (h1.sub (htailH w)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hKhalf : ∫ x in Ioi y, K a (x - y) = 1 / 2 := by
    have h1 := integral_exp_mul_Ioi (a := -a) (by linarith) y
    have h2 : ∫ x in Ioi y, K a (x - y) = ∫ x in Ioi y, (a / 2 * exp (a * y)) * exp (-a * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      simp only [K, abs_of_pos (sub_pos.2 (mem_Ioi.1 hx))]
      rw [mul_assoc, ← exp_add]; congr 2; ring
    rw [h2, integral_const_mul, h1, neg_mul]
    have : exp (a * y) * exp (-(a * y)) = 1 := by rw [← exp_add]; simp
    field_simp; linear_combination this
  have hz : ∫ x in Ioi y, (c - H x) * K a (x - y) = 0 := by
    have h1 : ∫ x in Ioi y, (c - H x) * K a (x - y)
        = ∫ x in Ioi y, (c * K a (x - y) - H x * K a (x - y)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [h1, integral_sub (((K_integrable ha).comp_sub_right y).const_mul c).integrableOn (htailH y),
      integral_const_mul, hKhalf]
    have h2 : ∫ x in Ioi y, H x * K a (x - y) = 1 / 2 * c := by
      rw [hc, F, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx : y < x := hx
      rw [hHout x hx]; simp only [K, abs_of_pos (sub_pos.2 hx)]
      rw [show 2 * (V y - V x) + a * (x - y) = (2 * (V y - V x) + 2 * (a * (x - y)))
          + -(a * (x - y)) by ring, exp_add (2 * (V y - V x) + 2 * (a * (x - y)))]; ring
    rw [h2]; ring
  -- single crossing
  have hcross : ∀ x x', y < x → x < x' → c ≤ H x' → c ≤ H x := by
    intro x x' hx hxx' hcx
    rw [hHout x' (hx.trans hxx')] at hcx
    rw [hHout x hx]
    -- the exponent is concave and vanishes at `y`
    have ht : V x ≤ (x' - x) / (x' - y) * V y + (x - y) / (x' - y) * V x' := by
      have hd : 0 < x' - y := by linarith
      have := hconv.2 (Set.mem_Ici.2 (le_refl y)) (show x' ∈ Ici y from (hx.trans hxx').le)
        (show 0 ≤ (x' - x) / (x' - y) by apply div_nonneg <;> linarith)
        (show 0 ≤ (x - y) / (x' - y) by apply div_nonneg <;> linarith)
        (by field_simp; ring)
      simp only [smul_eq_mul] at this
      rwa [show (x' - x) / (x' - y) * y + (x - y) / (x' - y) * x' = x by field_simp; ring] at this
    have hd : 0 < x' - y := by linarith
    set t := (x - y) / (x' - y) with htdef
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := by rw [htdef, div_le_one hd]; linarith
    have e1 : (x' - x) / (x' - y) = 1 - t := by rw [htdef]; field_simp; ring
    have e2 : x - y = t * (x' - y) := by rw [htdef]; field_simp
    rw [e1] at ht
    set E := 2 * (V y - V x') + 2 * (a * (x' - y))
    have h3 : t * E ≤ 2 * (V y - V x) + 2 * (a * (x - y)) := by
      rw [e2]; simp only [E]; nlinarith
    by_cases hE : 0 ≤ E
    · calc c ≤ 1 := hF
        _ ≤ _ := one_le_exp ((mul_nonneg ht0 hE).trans h3)
    · push Not at hE
      refine hcx.trans (exp_le_exp.2 (le_trans ?_ h3)); nlinarith
  have hT := tail_nonneg ha hcross htail hz
  have hT0 := fun w (hw : w ≤ y) => tail_zero (H := H) ha hz hw
  -- the whole integral
  have hleft : ∀ w, IntegrableOn (fun x => (c - H x) * K a (x - w)) (Iio (-y)) ∧
      ∫ x in Iio (-y), (c - H x) * K a (x - w) = ∫ x in Ioi y, (c - H x) * K a (x - -w) := fun w => by
    have e : ∀ x, (c - H (-x)) * K a (-x - w) = (c - H x) * K a (x - -w) := fun x => by
      rw [hHev, ← K_neg a (-x - w)]; congr 2; ring
    constructor
    · have h1 := (htail (-w)).comp_neg
      have h2 : -(Ioi y) = Iio (-y) := by ext x; simp
      rw [h2] at h1
      refine h1.congr_fun (fun x _ => ?_) measurableSet_Iio
      have := e (-x); rw [neg_neg] at this; exact this.symm
    · have h1 := integral_comp_neg_Ioi (y) (fun x => (c - H x) * K a (x - w))
      rw [integral_Iic_eq_integral_Iio] at h1
      rw [← h1]; exact integral_congr_ae (ae_of_all _ e)
  have hmid : ∀ w x, x ∈ Icc (-y) y → (c - H x) * K a (x - w) = (c - 1) * K a (x - w) := fun w x hx => by
    rw [hHin x (abs_le.2 hx)]
  have hmid0 : ∀ w, ∫ x in Icc (-y) y, (c - H x) * K a (x - w) = 0 := fun w => by
    rcases hy.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [setIntegral_congr_fun measurableSet_Icc (hmid w), hF' h]; simp
  have hall : ∀ w, Integrable (fun x => (c - H x) * K a (x - w)) := fun w => by
    rw [← integrableOn_univ, show (univ : Set ℝ) = (Iio (-y) ∪ Icc (-y) y) ∪ Ioi y by
      rw [Iio_union_Icc_eq_Iic (by linarith), Iic_union_Ioi]]
    refine ((hleft w).1.union ?_).union (htail w)
    exact (Continuous.integrableOn_Icc
      ((continuous_const.sub hHc).mul ((K_cont a).comp (by fun_prop))))
  have htot : ∀ w, ∫ x, (c - H x) * K a (x - w)
      = (∫ x in Ioi y, (c - H x) * K a (x - -w)) + ∫ x in Ioi y, (c - H x) * K a (x - w) := fun w => by
    rw [← setIntegral_univ, show (univ : Set ℝ) = (Iio (-y) ∪ Icc (-y) y) ∪ Ioi y by
      rw [Iio_union_Icc_eq_Iic (by linarith), Iic_union_Ioi],
      setIntegral_union (by
        rw [Iio_union_Icc_eq_Iic (by linarith)]; exact Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hall w).integrableOn (hall w).integrableOn,
      setIntegral_union (by
        rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx'.1 (not_le.2 hx)) measurableSet_Icc
        (hall w).integrableOn (hall w).integrableOn, hmid0, (hleft w).2, add_zero]
  have hHK : ∀ w, Integrable (fun x => H x * K a (x - w)) := fun w => by
    refine ((((K_integrable ha).comp_sub_right w).const_mul c).sub (hall w)).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hPhi : ∀ w, ∫ x, H x * K a (x - w) = c - ∫ x, (c - H x) * K a (x - w) := fun w => by
    have h1 : ∫ x, (c - H x) * K a (x - w) = ∫ x, (c * K a (x - w) - H x * K a (x - w)) :=
      integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [h1, integral_sub (((K_integrable ha).comp_sub_right w).const_mul c) (hHK w),
      integral_const_mul, integral_sub_right_eq_self (K a) w, K_integral ha]; ring
  have hphi : ∀ w, phi a PT μ w = ENNReal.ofReal (m ^ 2 * ∫ x, H x * K a (x - w)) := fun w => by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hHK w).const_mul _)
      (ae_of_all _ fun x => mul_nonneg (by positivity) (mul_nonneg (hHnn x) (K_pos ha _).le))]
    unfold phi
    refine lintegral_congr fun x => ?_
    congr 1; rw [hp]
    have := q_pos (a := a) (V := V) (y := y) x
    simp only [hHdef]; field_simp
  have hle : ∀ w, phi a PT μ w ≤ ENNReal.ofReal (m ^ 2 * c) := fun w => by
    rw [hphi, hPhi, htot]
    apply ENNReal.ofReal_le_ofReal
    have h1 := hT w; have h2 := hT (-w)
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have hcost : cost a PT μ = ENNReal.ofReal (m ^ 2 * c) := by
    rw [← lintegral_phi_self hPc hP ha μ]
    have : ∀ᵐ w ∂μ, phi a PT μ w = ENNReal.ofReal (m ^ 2 * c) := by
      filter_upwards [hsupp] with w hw
      rw [abs_le] at hw
      rw [hphi, hPhi, htot, hT0 w hw.2, hT0 (-w) (by linarith)]; simp
    rw [lintegral_congr_ae this]; simp
  have hfin : cost a PT μ ≠ ∞ := by rw [hcost]; simp
  exact ⟨hfin, fun ν hν => optimal_of_phi_le hPc hP ha μ hfin (fun w => by rw [hcost]; exact hle w) ν⟩

end Resetting
end Part5

section Part6
namespace Resetting
variable {a : ℝ}

/-- Smooth symmetric log-concave target: `P_T = e^{-2V}` up to a constant factor, `V` even with
derivatives `V1`, `V2`, `V2 ≥ 0` continuous. -/
structure Target (V V1 V2 : ℝ → ℝ) : Prop where
  even : ∀ x, V (-x) = V x
  d1 : ∀ x, HasDerivAt V (V1 x) x
  d2 : ∀ x, HasDerivAt V1 (V2 x) x
  cont : Continuous V2
  nonneg : ∀ x, 0 ≤ V2 x

variable {V V1 V2 : ℝ → ℝ}

namespace Target
variable (T : Target V V1 V2)
include T

lemma cV : Continuous V := continuous_iff_continuousAt.2 fun x => (T.d1 x).continuousAt
lemma cV1 : Continuous V1 := continuous_iff_continuousAt.2 fun x => (T.d2 x).continuousAt
lemma odd (x : ℝ) : V1 (-x) = -V1 x := by
  have h1 := (T.d1 (0 - x)).comp_const_sub 0 x
  have h2 : (fun x => V (0 - x)) = V := funext fun x => by rw [zero_sub]; exact T.even x
  rw [h2, zero_sub] at h1
  have := (T.d1 x).unique h1
  linarith
lemma zero : V1 0 = 0 := by have := T.odd 0; rw [neg_zero] at this; linarith
lemma mono : Monotone V1 :=
  monotone_of_deriv_nonneg (fun x => (T.d2 x).differentiableAt) fun x => by
    rw [(T.d2 x).deriv]; exact T.nonneg x
lemma convex : ConvexOn ℝ univ V :=
  Monotone.convexOn_univ_of_deriv (fun x => (T.d1 x).differentiableAt) (by
    rw [show deriv V = V1 from funext fun x => (T.d1 x).deriv]; exact T.mono)
lemma tangent (x₀ x : ℝ) : V x₀ + V1 x₀ * (x - x₀) ≤ V x := by
  rcases lt_trichotomy x x₀ with h | h | h
  · have := T.convex.slope_le_of_hasDerivAt (mem_univ x) (mem_univ x₀) h (T.d1 x₀)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this; linarith
  · rw [h]; simp
  · have := T.convex.le_slope_of_hasDerivAt (mem_univ x₀) (mem_univ x) h (T.d1 x₀)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this; linarith
end Target

/-- Eq. (56) of the paper for `g = e^{-V}`: `g - g''/a²`. -/
def rho (a : ℝ) (V V1 V2 : ℝ → ℝ) (z : ℝ) : ℝ := exp (-V z) * (1 + (V2 z - V1 z ^ 2) / a ^ 2)

/-- Weight of the two point masses. -/
def atom (a : ℝ) (V V1 : ℝ → ℝ) (y : ℝ) : ℝ := exp (-V y) * (1 - V1 y / a) / a

/-- The proposed optimum before normalisation: density (56) on `[-y, y]`, point masses at `±y`. -/
def optRaw (a : ℝ) (V V1 V2 : ℝ → ℝ) (y : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (-y) y)).withDensity (fun z => ENNReal.ofReal (rho a V V1 V2 z))
    + (ENNReal.ofReal (atom a V V1 y) • Measure.dirac (-y)
      + ENNReal.ofReal (atom a V V1 y) • Measure.dirac y)

/-- The proposed optimum. -/
def opt (a : ℝ) (V V1 V2 : ℝ → ℝ) (y : ℝ) : Measure ℝ :=
  (optRaw a V V1 V2 y univ)⁻¹ • optRaw a V V1 V2 y

section
variable (T : Target V V1 V2)
include T

lemma rho_cont : Continuous (rho a V V1 V2) := by
  have := T.cV; have := T.cV1; have := T.cont
  unfold rho; fun_prop

lemma rho_nonneg (ha : 0 < a) {z : ℝ} (h : |V1 z| ≤ a) : 0 ≤ rho a V V1 V2 z := by
  unfold rho
  have h1 : V1 z ^ 2 ≤ a ^ 2 := by rw [← sq_abs (V1 z)]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 := T.nonneg z
  have : 0 ≤ 1 + (V2 z - V1 z ^ 2) / a ^ 2 := by
    rw [show 1 + (V2 z - V1 z ^ 2) / a ^ 2 = (a ^ 2 + V2 z - V1 z ^ 2) / a ^ 2 by field_simp; ring]
    apply div_nonneg _ (by positivity); linarith
  positivity

/-- Antiderivative on the left of `x`. -/
def primL (a : ℝ) (V V1 : ℝ → ℝ) (x z : ℝ) : ℝ := 1 / 2 * exp (-(a * (x - z)) + -V z) * (1 + V1 z / a)
/-- Antiderivative on the right of `x`. -/
def primR (a : ℝ) (V V1 : ℝ → ℝ) (x z : ℝ) : ℝ := -(1 / 2 * exp (-(a * (z - x)) + -V z) * (1 - V1 z / a))

lemma primL_deriv (ha : 0 < a) (x z : ℝ) :
    HasDerivAt (primL a V V1 x) (a / 2 * exp (-(a * (x - z))) * rho a V V1 V2 z) z := by
  have h1 : HasDerivAt (fun z => -(a * (x - z)) + -V z) (a + -V1 z) z :=
    ((((hasDerivAt_id z).const_sub x).const_mul a).neg.add (T.d1 z).neg).congr_deriv (by ring)
  have h2 : HasDerivAt (primL a V V1 x) _ z :=
    (h1.exp.const_mul (1/2)).mul (((T.d2 z).div_const a).const_add 1)
  refine h2.congr_deriv ?_
  simp only [rho, exp_add]; field_simp; ring

lemma primR_deriv (ha : 0 < a) (x z : ℝ) :
    HasDerivAt (primR a V V1 x) (a / 2 * exp (-(a * (z - x))) * rho a V V1 V2 z) z := by
  have h1 : HasDerivAt (fun z => -(a * (z - x)) + -V z) (-a + -V1 z) z :=
    ((((hasDerivAt_id z).sub_const x).const_mul a).neg.add (T.d1 z).neg).congr_deriv (by ring)
  have h2 : HasDerivAt (primR a V V1 x) _ z :=
    ((h1.exp.const_mul (1/2)).mul (((T.d2 z).div_const a).const_sub 1)).neg
  refine h2.congr_deriv ?_
  simp only [rho, exp_add]; field_simp; ring

lemma int_left (ha : 0 < a) {x c d : ℝ} (hcd : c ≤ d) (hdx : d ≤ x) :
    ∫ z in c..d, K a (x - z) * rho a V V1 V2 z = primL a V V1 x d - primL a V V1 x c := by
  have hc := rho_cont (a := a) T
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => primL_deriv T ha x z)
    ((Continuous.intervalIntegrable (by fun_prop) _ _))]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le hcd] at hz
  simp only [K, abs_of_nonneg (by linarith [hz.2] : 0 ≤ x - z)]

lemma int_right (ha : 0 < a) {x c d : ℝ} (hcd : c ≤ d) (hxc : x ≤ c) :
    ∫ z in c..d, K a (x - z) * rho a V V1 V2 z = primR a V V1 x d - primR a V V1 x c := by
  have hc := rho_cont (a := a) T
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => primR_deriv T ha x z)
    ((Continuous.intervalIntegrable (by fun_prop) _ _))]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le hcd] at hz
  simp only [K, abs_of_nonpos (by linarith [hz.1] : x - z ≤ 0), neg_sub]

variable {y : ℝ}

lemma V1_abs (hy : 0 ≤ y) (h : V1 y ≤ a) {z : ℝ} (hz : |z| ≤ y) : |V1 z| ≤ a := by
  rw [abs_le] at hz ⊢
  have h1 := T.mono hz.2; have h2 := T.mono hz.1
  rw [T.odd] at h2
  constructor <;> linarith

lemma atom_nonneg (ha : 0 < a) (h : V1 y ≤ a) : 0 ≤ atom a V V1 y := by
  unfold atom
  have : 0 ≤ 1 - V1 y / a := by rw [sub_nonneg, div_le_one ha]; exact h
  positivity

lemma optRaw_finite : IsFiniteMeasure (optRaw a V V1 V2 y) := by
  have h1 : IsFiniteMeasure ((volume.restrict (Ioc (-y) y)).withDensity
      (fun z => ENNReal.ofReal (rho a V V1 V2 z))) := by
    apply isFiniteMeasure_withDensity_ofReal
    exact (((rho_cont T).integrableOn_Icc (a := -y) (b := y)).mono_set Ioc_subset_Icc_self).2
  have h2 : IsFiniteMeasure (ENNReal.ofReal (atom a V V1 y) • Measure.dirac (-y)
      + ENNReal.ofReal (atom a V V1 y) • Measure.dirac y) :=
    ⟨by simp [ENNReal.add_lt_top]⟩
  unfold optRaw; infer_instance

/-- The proposed optimum has stationary density `e^{-V}` inside and pure exponential decay outside. -/
lemma pst_optRaw (ha : 0 < a) (hy : 0 ≤ y) (h : V1 y ≤ a) (x : ℝ) :
    pst a (optRaw a V V1 V2 y) x = q a V y x := by
  have hc := rho_cont (a := a) T
  have hA := atom_nonneg T ha h
  have h1 : IsFiniteMeasure ((volume.restrict (Ioc (-y) y)).withDensity
      (fun z => ENNReal.ofReal (rho a V V1 V2 z))) := by
    apply isFiniteMeasure_withDensity_ofReal
    exact (((rho_cont T).integrableOn_Icc (a := -y) (b := y)).mono_set Ioc_subset_Icc_self).2
  have h2 : pst a (optRaw a V V1 V2 y) x = (∫ z in (-y)..y, K a (x - z) * rho a V V1 V2 z)
      + atom a V V1 y * (K a (x + y) + K a (x - y)) := by
    unfold pst optRaw
    rw [integral_add_measure (K_int ha _ x) (((K_int ha _ x).smul_measure (by simp)).add_measure
        ((K_int ha _ x).smul_measure (by simp))),
      integral_add_measure ((K_int ha _ x).smul_measure (by simp)) ((K_int ha _ x).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hA, intervalIntegral.integral_of_le (by linarith),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
      have : 0 ≤ rho a V V1 V2 z := rho_nonneg T ha (V1_abs T hy h (abs_le.2 ⟨hz.1.le, hz.2⟩))
      simp only [ENNReal.toReal_ofReal this, smul_eq_mul]; ring
    · simp only [smul_eq_mul, sub_neg_eq_add]; ring
  rw [h2]
  have hVm := T.even y
  have hV1m := T.odd y
  rcases le_total |x| y with hx | hx
  · obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    have hcI : ∀ c d, IntervalIntegrable (fun z => K a (x - z) * rho a V V1 V2 z) volume c d := fun c d =>
      (((K_cont a).comp (by fun_prop : Continuous fun z => x - z)).mul hc).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcI (-y) x) (hcI x y),
      int_left T ha hx1 le_rfl, int_right T ha hx2 le_rfl, q_in hx,
      show V |x| = V x by rcases abs_choice x with h | h <;> rw [h]; exact T.even x]
    simp only [primL, primR, atom, K, hVm, hV1m, abs_of_nonneg (by linarith : 0 ≤ x + y),
      abs_of_nonpos (by linarith : x - y ≤ 0), sub_neg_eq_add, sub_self, mul_zero, neg_zero, zero_add,
      neg_sub, exp_add]
    field_simp; ring
  · rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx
      rw [int_left T ha (by linarith) hx, q_out (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]
      rw [show -V y - a * (x - y) = -(a * (x - y)) + -V y by ring]
      simp only [primL, atom, K, hVm, hV1m, abs_of_nonneg (by linarith : 0 ≤ x + y),
        abs_of_nonneg (by linarith : 0 ≤ x - y), sub_neg_eq_add, exp_add]
      field_simp; ring
    · rw [abs_of_nonpos h0] at hx
      rw [int_right T ha (by linarith) (by linarith), q_out (by rwa [abs_of_nonpos h0]), abs_of_nonpos h0]
      simp only [primR, atom, K, hVm, hV1m, abs_of_nonpos (by linarith : x + y ≤ 0),
        abs_of_nonpos (by linarith : x - y ≤ 0)]
      rw [show -(a * (y - x)) = -(a * -(x - y)) by ring, show -(a * (-y - x)) = -(a * -(x + y)) by ring,
        show -V y - a * (-x - y) = -(a * -(x + y)) + -V y by ring]
      simp only [exp_add]
      field_simp; ring

lemma optRaw_ne (ha : 0 < a) (hy : 0 ≤ y) (h : V1 y ≤ a) : optRaw a V V1 V2 y univ ≠ 0 := by
  intro h0
  have h1 := pst_optRaw T ha hy h 0
  rw [Measure.measure_univ_eq_zero.1 h0] at h1
  simp only [pst, integral_zero_measure] at h1
  exact (q_pos 0).ne h1

lemma opt_prob (ha : 0 < a) (hy : 0 ≤ y) (h : V1 y ≤ a) : IsProbabilityMeasure (opt a V V1 V2 y) := by
  have := optRaw_finite (a := a) (y := y) T
  exact ⟨by simp [opt, ENNReal.inv_mul_cancel (optRaw_ne T ha hy h) (measure_ne_top _ _)]⟩

lemma pst_opt (ha : 0 < a) (hy : 0 ≤ y) (h : V1 y ≤ a) (x : ℝ) :
    pst a (opt a V V1 V2 y) x = q a V y x / (optRaw a V V1 V2 y univ).toReal := by
  rw [← pst_optRaw T ha hy h x]
  unfold pst opt
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]; ring

lemma opt_supp (hy : 0 ≤ y) : ∀ᵐ w ∂(opt a V V1 V2 y), |w| ≤ y := by
  unfold opt
  refine Measure.ae_smul_measure ?_ _
  unfold optRaw
  rw [ae_add_measure_iff, ae_add_measure_iff]
  refine ⟨?_, Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun z hz => abs_le.2 ⟨hz.1.le, hz.2⟩)
  · rw [ae_dirac_eq]; simp [abs_of_nonneg hy]
  · rw [ae_dirac_eq]; simp [abs_of_nonneg hy]
end
end Resetting
end Part6

section Part7
namespace Resetting
variable {a : ℝ}

/-- `μ` minimises the cost among all probability measures, and its cost is finite. -/
def IsOptimal (a : ℝ) (PT : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ cost a PT μ ≠ ∞ ∧
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν → cost a PT μ ≤ cost a PT ν

lemma IsOptimal.unique (ha : 0 < a) {PT : ℝ → ℝ} (hPc : Continuous PT) (hP : ∀ x, 0 < PT x)
    {μ ν : Measure ℝ} (hμ : IsOptimal a PT μ) (hν : IsOptimal a PT ν) : ν = μ := by
  have := hμ.1; have := hν.1
  exact optimal_unique ha hPc hP μ ν hμ.2.1 hμ.2.2 (le_antisymm (hν.2.2 μ hμ.1) (hμ.2.2 ν hν.1))

/-- If the square root law (54) of the paper is attained, it is optimal. -/
theorem optimal_of_sqrt_law (ha : 0 < a) {PT : ℝ → ℝ} (hPc : Continuous PT) (hP : ∀ x, 0 < PT x)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    (hp : ∀ x, pst a μ x = c * √(PT x)) : IsOptimal a PT μ := by
  have hP' := fun x => (hP x).le
  have hphi : ∀ w, phi a PT μ w = ENNReal.ofReal (1 / c ^ 2) := fun w => by
    have h1 : ∀ x, PT x / pst a μ x ^ 2 * K a (x - w) = 1 / c ^ 2 * K a (x - w) := fun x => by
      rw [hp, mul_pow, sq_sqrt (hP' x)]; have := (hP x).ne'; field_simp
    unfold phi; simp_rw [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal (((K_integrable ha).comp_sub_right w).const_mul _)
      (ae_of_all _ fun x => mul_nonneg (by positivity) (K_pos ha _).le), integral_const_mul,
      integral_sub_right_eq_self (K a) w, K_integral ha, mul_one]
  have hcost : cost a PT μ = ENNReal.ofReal (1 / c ^ 2) := by
    rw [← lintegral_phi_self hPc hP' ha μ]; simp_rw [hphi]; simp
  have hf : cost a PT μ ≠ ∞ := by rw [hcost]; simp
  exact ⟨inferInstance, hf, fun ν hν =>
    optimal_of_phi_le hPc hP' ha μ hf (fun w => by rw [hphi, hcost]) ν⟩

/-- **When the paper's formula is physical and when it is not.** The optimal distribution charges
every interval exactly when the square root law can be realised. -/
theorem full_support_iff (ha : 0 < a) {PT : ℝ → ℝ} (hPc : Continuous PT) (hP : ∀ x, 0 < PT x)
    {μ₀ : Measure ℝ} (h : IsOptimal a PT μ₀) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ c > 0, ∀ x, pst a μ x = c * √(PT x)) ∨
      ∃ u v : ℝ, u < v ∧ μ₀ (Ioo u v) = 0 := by
  have := h.1
  by_cases hr : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ c > 0, ∀ x, pst a μ x = c * √(PT x)
  · exact Or.inl hr
  · exact Or.inr (vanishes_on_interval ha hPc hP hr μ₀ h.2.1 h.2.2)

variable {V V1 V2 : ℝ → ℝ}

/-- The target density for the potential `V`, up to a constant factor. -/
def PTof (V : ℝ → ℝ) (x : ℝ) : ℝ := exp (-(2 * V x))

section
variable (T : Target V V1 V2)
include T

lemma exp_int_aux (ha : 0 < a) {x₀ : ℝ} (hx : a < V1 x₀) (y : ℝ) :
    IntegrableOn (fun x => exp (2 * (V y - V x) + a * (x - y))) (Ioi y) := by
  have h1 : IntegrableOn (fun x => exp (2 * V y - 2 * V x₀ + 2 * V1 x₀ * x₀ - a * y) *
      exp (-(2 * V1 x₀ - a) * x)) (Ioi y) :=
    (integrableOn_exp_mul_Ioi (by linarith) y).const_mul _
  have hc := T.cV
  refine Integrable.mono' h1 (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  rw [norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
  apply exp_le_exp.2
  have := T.tangent x₀ x
  nlinarith

lemma F_shift (y : ℝ) : F a V y = ∫ t in Ioi 0, a * exp (2 * (V y - V (y + t)) + a * t) := by
  have := (measurePreserving_add_left volume y).setIntegral_preimage_emb
    (measurableEmbedding_addLeft y) (fun x => a * exp (2 * (V y - V x) + a * (x - y))) (Ioi y)
  rw [show (fun x => y + x) ⁻¹' Ioi y = Ioi 0 by ext; simp] at this
  unfold F; rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp

lemma F_int (ha : 0 < a) {x₀ : ℝ} (hx : a < V1 x₀) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun t => a * exp (2 * (V y - V (y + t)) + a * t)) (Ioi 0) ∧
    ∀ t ∈ Ioi (0:ℝ), a * exp (2 * (V y - V (y + t)) + a * t) ≤ a * exp (2 * (V 0 - V t) + a * t) := by
  have hb : ∀ t ∈ Ioi (0:ℝ), a * exp (2 * (V y - V (y + t)) + a * t) ≤
      a * exp (2 * (V 0 - V t) + a * t) := by
    intro t ht
    have ht : 0 < t := ht
    have hmon : MonotoneOn (fun y => V (y + t) - V y) (Ici 0) := by
      have hd : ∀ s, HasDerivAt (fun y => V (y + t) - V y) (V1 (s + t) - V1 s) s := fun s =>
        ((T.d1 (s + t)).comp_add_const s t).sub (T.d1 s)
      refine (monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt) fun s => ?_).monotoneOn _
      rw [(hd s).deriv, sub_nonneg]
      exact T.mono (by linarith)
    have := hmon (self_mem_Ici) (show y ∈ Ici 0 from hy) hy
    simp only [zero_add] at this
    have : exp (2 * (V y - V (y + t)) + a * t) ≤ exp (2 * (V 0 - V t) + a * t) :=
      exp_le_exp.2 (by linarith)
    gcongr
  refine ⟨?_, hb⟩
  have h1 : IntegrableOn (fun t => a * exp (2 * (V 0 - V t) + a * t)) (Ioi 0) := by
    have := (exp_int_aux T ha hx 0).const_mul a
    simp only [sub_zero] at this; exact this
  have hc := T.cV
  refine Integrable.mono' h1 (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
  rw [norm_eq_abs, abs_of_pos (by positivity)]; exact hb t ht

lemma F_contOn (ha : 0 < a) {x₀ : ℝ} (hx : a < V1 x₀) : ContinuousOn (F a V) (Ici 0) := by
  have h1 : IntegrableOn (fun t => a * exp (2 * (V 0 - V t) + a * t)) (Ioi 0) := by
    have := (exp_int_aux T ha hx 0).const_mul a
    simp only [sub_zero] at this; exact this
  have hc := T.cV
  rw [show F a V = fun y => ∫ t in Ioi 0, a * exp (2 * (V y - V (y + t)) + a * t) from
    funext fun y => F_shift T y]
  refine continuousOn_of_dominated (bound := fun t => a * exp (2 * (V 0 - V t) + a * t))
    (fun y _ => Continuous.aestronglyMeasurable (by fun_prop)) (fun y hy => ?_) h1
    (ae_of_all _ fun t => Continuous.continuousOn (by fun_prop))
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
  rw [norm_eq_abs, abs_of_pos (by positivity)]; exact (F_int T ha hx hy).2 t ht

/-- Where the slope of `V` equals `a` the edge function is below one. -/
lemma F_lt_one (ha : 0 < a) {x₀ : ℝ} (hx : a < V1 x₀) {y : ℝ} (hy : 0 ≤ y) (h : V1 y = a) :
    F a V y < 1 := by
  have hi := (F_int T ha hx hy).1
  have he : IntegrableOn (fun t => a * exp (-a * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul a
  have he1 : ∫ t in Ioi 0, a * exp (-a * t) = 1 := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]; simp; field_simp
  have hle : ∀ t, a * exp (2 * (V y - V (y + t)) + a * t) ≤ a * exp (-a * t) := fun t => by
    have h1 := T.tangent y (y + t)
    rw [h] at h1
    have : exp (2 * (V y - V (y + t)) + a * t) ≤ exp (-a * t) := exp_le_exp.2 (by linarith)
    gcongr
  rw [F_shift T, ← he1]
  refine lt_of_le_of_ne (setIntegral_mono hi he hle) fun heq => ?_
  have h0 : ∫ t in Ioi 0, (a * exp (-a * t) - a * exp (2 * (V y - V (y + t)) + a * t)) = 0 := by
    rw [integral_sub he hi, heq, sub_self]
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t => sub_nonneg.2 (hle t))
    (he.sub hi)).1 h0
  have hyx : y < x₀ := by
    by_contra hn; push Not at hn
    have := T.mono hn; linarith
  have hnull := (ae_restrict_iff' measurableSet_Ioi).1 hae
  have : volume (Ioi (x₀ - y)) = 0 := by
    refine measure_mono_null (fun t ht => ?_) hnull
    have ht : x₀ - y < t := ht
    simp only [mem_compl_iff, mem_ofPred_eq, mem_Ioi, Pi.zero_apply]
    intro hh
    have hh := hh (by linarith)
    have h1 := T.tangent y x₀
    have h2 := T.tangent x₀ (y + t)
    rw [h] at h1
    have h3 : V y + a * t < V (y + t) := by nlinarith
    have : exp (2 * (V y - V (y + t)) + a * t) < exp (-a * t) := exp_lt_exp.2 (by linarith)
    nlinarith
  simp at this

/-- Case 1: a narrow target. Always restart at the centre. -/
theorem single_point_optimal (ha : 0 < a) {x₀ : ℝ} (hx : a < V1 x₀) (hF : F a V 0 ≤ 1) :
    IsOptimal a (PTof V) (Measure.dirac 0) := by
  have := optimal_of_edge ha T.cV T.even le_rfl (T.convex.subset (subset_univ _) (convex_Ici 0))
    (exp_int_aux T ha hx 0) hF (fun h => absurd h (lt_irrefl _)) (Measure.dirac 0)
    (m := 2 * exp (-V 0) / a) (by positivity) (fun x => by
      simp only [pst, integral_dirac, sub_zero, K, q, min_eq_right (abs_nonneg x)]
      rw [sub_eq_add_neg, exp_add]; field_simp) (by rw [ae_dirac_eq]; simp)
  exact ⟨inferInstance, this⟩

/-- **Case 2: the general answer.** Restarts are spread over an interval `[-y, y]` with density
(56), and a finite fraction of them is made exactly at the two ends. -/
theorem interval_optimal (ha : 0 < a) {x₀ : ℝ} (hx : a < V1 x₀) (hF : 1 < F a V 0) :
    ∃ y, 0 < y ∧ V1 y < a ∧ F a V y = 1 ∧ 0 < atom a V V1 y ∧
      IsOptimal a (PTof V) (opt a V V1 V2 y) := by
  have hx0 : 0 < x₀ := by
    by_contra hn; push Not at hn
    have := T.mono hn; rw [T.zero] at this; linarith
  obtain ⟨y0, hy0, hy0a⟩ : ∃ y0 ∈ Icc 0 x₀, V1 y0 = a :=
    intermediate_value_Icc hx0.le T.cV1.continuousOn ⟨by rw [T.zero]; exact ha.le, hx.le⟩
  have hF0 := F_lt_one T ha hx hy0.1 hy0a
  obtain ⟨y, hy, hyF⟩ : ∃ y ∈ Icc 0 y0, F a V y = 1 :=
    intermediate_value_Icc' hy0.1 ((F_contOn T ha hx).mono Icc_subset_Ici_self) ⟨hF0.le, hF.le⟩
  have hypos : 0 < y := hy.1.lt_of_ne fun h => by rw [← h] at hyF; linarith
  have hle : V1 y ≤ a := hy0a ▸ T.mono hy.2
  have hlt : V1 y < a := hle.lt_of_ne fun h => by
    have := F_lt_one T ha hx hy.1 h; linarith
  have hprob := opt_prob T ha hy.1 hle
  have hfin := optRaw_finite (a := a) (y := y) T
  have := optimal_of_edge ha T.cV T.even hy.1 (T.convex.subset (subset_univ _) (convex_Ici y))
    (exp_int_aux T ha hx y) hyF.le (fun _ => hyF) (opt a V V1 V2 y)
    (ENNReal.toReal_pos (optRaw_ne T ha hy.1 hle) (measure_ne_top _ _)) (pst_opt T ha hy.1 hle)
    (opt_supp T hy.1)
  refine ⟨y, hypos, hlt, hyF, ?_, hprob, this⟩
  unfold atom
  have : 0 < 1 - V1 y / a := by rw [sub_pos, div_lt_one ha]; exact hlt
  positivity

/-- In case 2 every optimal distribution has a point mass at each end of its support. In particular
no distribution given by a density, such as the paper's candidate with compact support, is optimal. -/
theorem optimum_has_atoms (ha : 0 < a) {x₀ : ℝ} (hx : a < V1 x₀) (hF : 1 < F a V 0)
    {μ : Measure ℝ} (hμ : IsOptimal a (PTof V) μ) :
    ∃ y, 0 < y ∧ 0 < μ {y} ∧ 0 < μ {-y} ∧ ∀ᵐ w ∂μ, |w| ≤ y := by
  obtain ⟨y, hy, hya, -, hA, hopt⟩ := interval_optimal T ha hx hF
  have hc := T.cV
  have hPc : Continuous (PTof V) := by
    show Continuous fun x => exp (-(2 * V x)); fun_prop
  have he := hopt.unique ha hPc (fun x => exp_pos _) hμ
  have hfin := optRaw_finite (a := a) (y := y) T
  have hinv : (optRaw a V V1 V2 y univ)⁻¹ ≠ 0 := by simp
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · rw [he]; unfold opt
    refine ENNReal.mul_pos hinv ?_
    refine (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hA) ?_).ne'
    simp [optRaw]
  · rw [he]; unfold opt
    refine ENNReal.mul_pos hinv ?_
    refine (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hA) ?_).ne'
    simp [optRaw]
  · rw [he]; exact opt_supp T hy.le

end
end Resetting
end Part7

section Part8
namespace Resetting
variable {a : ℝ} {V V1 V2 : ℝ → ℝ}

section
variable (T : Target V V1 V2)
include T

/-- `e^{-V}` is integrable for a non-constant `V`. -/
lemma exp_neg_int {x₁ : ℝ} (h1 : 0 < V1 x₁) : Integrable fun x => exp (-V x) := by
  have h2 := ((K_integrable h1).const_mul (2 / V1 x₁)).const_mul (exp (-V x₁ + V1 x₁ * x₁))
  refine Integrable.mono' h2 (Continuous.aestronglyMeasurable (by have := T.cV; fun_prop))
    (ae_of_all _ fun x => ?_)
  rw [norm_eq_abs, abs_of_pos (exp_pos _)]
  have h3 : V x₁ + V1 x₁ * (|x| - x₁) ≤ V x := by
    have := T.tangent x₁ |x|
    have h4 : V |x| = V x := by rcases abs_choice x with h | h <;> rw [h]; exact T.even x
    rwa [h4] at this
  have h5 : exp (-V x₁ + V1 x₁ * x₁) * (2 / V1 x₁ * K (V1 x₁) x)
      = exp ((-V x₁ + V1 x₁ * x₁) + -(V1 x₁ * |x|)) := by
    rw [exp_add (-V x₁ + V1 x₁ * x₁)]; unfold K; field_simp
  rw [h5]; apply exp_le_exp.2; linarith

/-- Stationary density for restarts drawn from the full formula (56). -/
lemma pst_full (ha : 0 < a) (hs : ∀ x, V1 x ≤ a) (x : ℝ) :
    Integrable (fun z => K a (x - z) * rho a V V1 V2 z) ∧
      ∫ z, K a (x - z) * rho a V V1 V2 z = exp (-V x) := by
  have habs : ∀ z, |V1 z| ≤ a := fun z => by
    have h1 := hs z; have h2 := hs (-z); rw [T.odd] at h2; exact abs_le.2 ⟨by linarith, h1⟩
  have hr : ∀ z, 0 ≤ rho a V V1 V2 z := fun z => rho_nonneg T ha (habs z)
  have hV0 : ∀ z, exp (-V z) ≤ exp (-V 0) := fun z => by
    have := T.tangent 0 z; rw [T.zero] at this; exact exp_le_exp.2 (by linarith)
  have hb1 : ∀ z, 0 ≤ 1 + V1 z / a ∧ 1 + V1 z / a ≤ 2 := fun z => by
    have := abs_le.1 (habs z)
    have h1 : V1 z / a ≤ 1 := by rw [div_le_one ha]; exact this.2
    have h2 : -1 ≤ V1 z / a := by rw [le_div_iff₀ ha]; linarith [this.1]
    constructor <;> linarith
  have hb2 : ∀ z, 0 ≤ 1 - V1 z / a ∧ 1 - V1 z / a ≤ 2 := fun z => by
    have := hb1 z; constructor <;> linarith
  -- left half line
  have hlimL : Tendsto (primL a V V1 x) atBot (𝓝 0) := by
    have h1 : Tendsto (fun z => exp (-V 0) * exp (-(a * (x - z)))) atBot (𝓝 (exp (-V 0) * 0)) := by
      refine (tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul _
      exact (tendsto_atTop_add_const_left atBot x tendsto_neg_atBot_atTop).const_mul_atTop ha
    rw [mul_zero] at h1
    refine squeeze_zero (fun z => ?_) (fun z => ?_) h1
    · unfold primL; have := (hb1 z).1; positivity
    · unfold primL
      have h2 := (hb1 z).2; have h3 := (hb1 z).1
      rw [exp_add]
      have h4 := hV0 z
      have h5 := exp_pos (-(a * (x - z)))
      calc _ ≤ 1 / 2 * (exp (-(a * (x - z))) * exp (-V 0)) * 2 := by gcongr
        _ = _ := by ring
  have hlimR : Tendsto (primR a V V1 x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z => exp (-V 0) * exp (-(a * (z - x)))) atTop (𝓝 (exp (-V 0) * 0)) := by
      refine (tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul _
      exact (tendsto_atTop_add_const_right atTop (-x) tendsto_id).const_mul_atTop ha
    rw [mul_zero] at h1
    have h0 : Tendsto (fun z => -primR a V V1 x z) atTop (𝓝 0) := by
      refine squeeze_zero (fun z => ?_) (fun z => ?_) h1
      · unfold primR; have := (hb2 z).1; rw [neg_neg]; positivity
      · unfold primR
        have h2 := (hb2 z).2; have h3 := (hb2 z).1
        rw [exp_add, neg_neg]
        have h4 := hV0 z
        have h5 := exp_pos (-(a * (z - x)))
        calc _ ≤ 1 / 2 * (exp (-(a * (z - x))) * exp (-V 0)) * 2 := by gcongr
          _ = _ := by ring
    simpa using h0.neg
  have eR : ∀ z ∈ Ioi x, a / 2 * exp (-(a * (z - x))) * rho a V V1 V2 z = K a (x - z) * rho a V V1 V2 z :=
    fun z hz => by
      have hz : x < z := hz
      simp only [K, abs_of_neg (by linarith : x - z < 0), neg_sub]
  have eL : ∀ z ∈ Iic x, a / 2 * exp (-(a * (x - z))) * rho a V V1 V2 z = K a (x - z) * rho a V V1 V2 z :=
    fun z hz => by
      have hz : z ≤ x := hz
      simp only [K, abs_of_nonneg (by linarith : 0 ≤ x - z)]
  have iR0 : IntegrableOn (fun z => a / 2 * exp (-(a * (z - x))) * rho a V V1 V2 z) (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun z _ => primR_deriv T ha x z)
      (fun z _ => mul_nonneg (by positivity) (hr z)) hlimR
  have vR := integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => primR_deriv T ha x z) iR0 hlimR
  have iL0 : IntegrableOn (fun z => a / 2 * exp (-(a * (x - z))) * rho a V V1 V2 z) (Iic x) := by
    -- reflect to a right half line
    have h1 : ∀ z, HasDerivAt (fun z => -primL a V V1 x (-z))
        (a / 2 * exp (-(a * (x - -z))) * rho a V V1 V2 (-z)) z := fun z => by
      have h := (primL_deriv T ha x (0 - z)).comp_const_sub 0 z
      simp only [zero_sub] at h
      exact h.neg.congr_deriv (by ring)
    have h2 : Tendsto (fun z => -primL a V V1 x (-z)) atTop (𝓝 0) := by
      simpa using (hlimL.comp tendsto_neg_atTop_atBot).neg
    have h3 := integrableOn_Ioi_deriv_of_nonneg' (a := -x) (fun z _ => h1 z)
      (fun z _ => mul_nonneg (by positivity) (hr _)) h2
    have h4 := IntegrableOn.comp_neg h3
    simp only [neg_neg] at h4
    rw [show -(Ioi (-x)) = Iio x by ext; simp] at h4
    exact (integrableOn_Iic_iff_integrableOn_Iio eNorm_ne_top).2 h4
  have vL := integral_Iic_of_hasDerivAt_of_tendsto' (fun z _ => primL_deriv T ha x z) iL0 hlimL
  have iR := iR0.congr_fun eR measurableSet_Ioi
  have iL := iL0.congr_fun eL measurableSet_Iic
  rw [setIntegral_congr_fun measurableSet_Ioi eR] at vR
  rw [setIntegral_congr_fun measurableSet_Iic eL] at vL
  have hI : Integrable (fun z => K a (x - z) * rho a V V1 V2 z) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := x)]; exact iL.union iR
  refine ⟨hI, ?_⟩
  rw [← integral_add_compl measurableSet_Iic hI, compl_Iic, vL, vR]
  simp only [primL, primR, sub_self, mul_zero, neg_zero, zero_add]; ring

/-- **Case 0: a broad target.** If the slope of `V` never exceeds `a`, the paper's formula (56),
normalised, is a genuine distribution and it is optimal. -/
theorem formula_optimal (ha : 0 < a) (hs : ∀ x, V1 x ≤ a) {x₁ : ℝ} (h1 : 0 < V1 x₁) :
    IsOptimal a (PTof V) ((volume.withDensity (fun z => ENNReal.ofReal (rho a V V1 V2 z)) univ)⁻¹ •
      volume.withDensity (fun z => ENNReal.ofReal (rho a V V1 V2 z))) := by
  have habs : ∀ z, |V1 z| ≤ a := fun z => by
    have h1 := hs z; have h2 := hs (-z); rw [T.odd] at h2; exact abs_le.2 ⟨by linarith, h1⟩
  have hr : ∀ z, 0 ≤ rho a V V1 V2 z := fun z => rho_nonneg T ha (habs z)
  have hrc := rho_cont (a := a) T
  set M := volume.withDensity (fun z => ENNReal.ofReal (rho a V V1 V2 z)) with hM
  have hpt : ∀ x, ENNReal.ofReal (exp (-V x)) = ∫⁻ z, ENNReal.ofReal (K a (x - z) * rho a V V1 V2 z) :=
    fun x => by
      rw [← (pst_full T ha hs x).2]
      exact ofReal_integral_eq_lintegral_ofReal (pst_full T ha hs x).1
        (ae_of_all _ fun z => mul_nonneg (K_pos ha _).le (hr z))
  -- total mass, by Tonelli
  have hmass : M univ = ∫⁻ x, ENNReal.ofReal (exp (-V x)) := by
    simp_rw [hpt]
    rw [lintegral_lintegral_swap (by
      apply Measurable.aemeasurable
      apply ENNReal.measurable_ofReal.comp
      apply Continuous.measurable
      exact ((K_cont a).comp (continuous_fst.sub continuous_snd)).mul (hrc.comp continuous_snd))]
    rw [hM, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    refine lintegral_congr fun z => ?_
    simp_rw [ENNReal.ofReal_mul (K_pos ha _).le]
    have hKm : Measurable fun x => ENNReal.ofReal (K a (x - z)) := ENNReal.measurable_ofReal.comp
      ((K_cont a).comp (by fun_prop : Continuous fun x => x - z)).measurable
    rw [lintegral_mul_const _ hKm,
      ← ofReal_integral_eq_lintegral_ofReal ((K_integrable ha).comp_sub_right z)
      (ae_of_all _ fun x => (K_pos ha _).le), integral_sub_right_eq_self (K a) z, K_integral ha]
    simp
  have hfin : M univ ≠ ∞ := by
    rw [hmass, ← ofReal_integral_eq_lintegral_ofReal (exp_neg_int T h1)
      (ae_of_all _ fun x => (exp_pos _).le)]; simp
  have hne : M univ ≠ 0 := by
    rw [hmass]
    refine (lintegral_pos_iff_support ?_).2 ?_ |>.ne'
    · have := T.cV; fun_prop
    · rw [show (Function.support fun x => ENNReal.ofReal (exp (-V x))) = univ by
        ext x; simp [exp_pos]]; simp
  have hprob : IsProbabilityMeasure ((M univ)⁻¹ • M) :=
    ⟨by simp [ENNReal.inv_mul_cancel hne hfin]⟩
  have hc := T.cV
  have hPc : Continuous (PTof V) := by
    show Continuous fun x => exp (-(2 * V x)); fun_prop
  refine optimal_of_sqrt_law ha hPc (fun x => exp_pos _) _
    (c := ((M univ).toReal)⁻¹) (inv_pos.2 (ENNReal.toReal_pos hne hfin)) fun x => ?_
  have h2 : √(PTof V x) = exp (-V x) := by
    rw [PTof, show -(2 * V x) = -V x + -V x by ring, exp_add, sqrt_mul_self (exp_pos _).le]
  rw [h2, ← (pst_full T ha hs x).2]
  unfold pst
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, hM,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (hr z), smul_eq_mul]; ring

end

/-! ### Gaussian target -/

lemma gaussian_target {b : ℝ} (hb : 0 < b) :
    Target (fun x => b * x ^ 2) (fun x => 2 * b * x) (fun _ => 2 * b) where
  even x := by ring
  d1 x := ((hasDerivAt_pow 2 x).const_mul b).congr_deriv (by push_cast; ring)
  d2 x := ((hasDerivAt_id x).const_mul (2 * b)).congr_deriv (by simp)
  cont := continuous_const
  nonneg _ := by positivity

/-- **Gaussian target** `P_T ∝ e^{-2b x²}`, the paper's example (68)–(71). If
`a ∫₀^∞ e^{ax - 2bx²} dx ≤ 1` restart always at the centre. Otherwise the unique optimum is the
density (69) cut off at some `y < a/(2b)`, plus equal point masses at `±y`. -/
theorem gaussian_optimum (ha : 0 < a) {b : ℝ} (hb : 0 < b) :
    (a * (∫ x in Ioi 0, exp (a * x - 2 * b * x ^ 2)) ≤ 1 →
      IsOptimal a (fun x => exp (-(2 * (b * x ^ 2)))) (Measure.dirac 0)) ∧
    (1 < a * (∫ x in Ioi 0, exp (a * x - 2 * b * x ^ 2)) →
      ∃ y, 0 < y ∧ y < a / (2 * b) ∧
        IsOptimal a (fun x => exp (-(2 * (b * x ^ 2))))
          (opt a (fun x => b * x ^ 2) (fun x => 2 * b * x) (fun _ => 2 * b) y) ∧
        ∀ μ, IsOptimal a (fun x => exp (-(2 * (b * x ^ 2)))) μ → 0 < μ {y} ∧ 0 < μ {-y}) := by
  have T := gaussian_target hb
  have hx : a < 2 * b * (a / b) := by rw [show 2 * b * (a / b) = 2 * a by field_simp]; linarith
  have hF : F a (fun x => b * x ^ 2) 0 = a * ∫ x in Ioi 0, exp (a * x - 2 * b * x ^ 2) := by
    unfold F; rw [integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; congr 1; ring
  rw [← hF]
  refine ⟨fun h => single_point_optimal T ha hx h, fun h => ?_⟩
  obtain ⟨y, hy, hya, -, hA, hopt⟩ := interval_optimal T ha hx h
  refine ⟨y, hy, by rw [lt_div_iff₀ (by positivity)]; linarith, hopt, fun μ hμ => ?_⟩
  have hPc : Continuous (PTof fun x => b * x ^ 2) := by
    show Continuous fun x => exp (-(2 * (b * x ^ 2))); fun_prop
  have he := hopt.unique ha hPc (fun x => exp_pos _) hμ
  have hfin := optRaw_finite (a := a) (y := y) T
  have hinv : (optRaw a (fun x => b * x ^ 2) (fun x => 2 * b * x) (fun _ => 2 * b) y univ)⁻¹ ≠ 0 := by simp
  rw [he]; unfold opt
  constructor
  · refine ENNReal.mul_pos hinv (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hA) ?_).ne'
    simp [optRaw]
  · refine ENNReal.mul_pos hinv (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hA) ?_).ne'
    simp [optRaw]

end Resetting
end Part8

section Part9
namespace Resetting
variable {a : ℝ}

/-! ### Exponential target: the paper's transition is global -/

lemma exp_mul_int_Ioi {s : ℝ} (hs : 0 < s) : ∫ x in Ioi (0:ℝ), exp (-(s * x)) = 1 / s := by
  have := integral_exp_mul_Ioi (a := -s) (by linarith) 0
  simp only [neg_mul, mul_zero, exp_zero] at this
  rw [this]; field_simp

/-- Narrow exponential target, `β ≥ 2a`: restarting always at the centre is optimal among all
distributions (the paper asserts local optimality for `β > 2a`, without the proof). -/
theorem exponential_narrow (ha : 0 < a) {β : ℝ} (hβ : 2 * a ≤ β) :
    IsOptimal a (fun x => exp (-(β * |x|))) (Measure.dirac 0) := by
  have hβ0 : 0 < β := by linarith
  have hcont : Continuous fun x : ℝ => β / 2 * |x| := by fun_prop
  have hconv : ConvexOn ℝ (Ici (0:ℝ)) fun x => β / 2 * |x| :=
    ((convexOn_norm (convex_Ici (0:ℝ))).smul (by positivity : 0 ≤ β / 2))
  have e : ∀ x ∈ Ioi (0:ℝ), exp (2 * (β / 2 * |(0:ℝ)| - β / 2 * |x|) + a * (x - 0))
      = exp (-((β - a) * x)) := fun x hx => by
    rw [abs_of_pos (show 0 < x from hx)]; congr 1; simp; ring
  have hs : 0 < β - a := by linarith
  have hint : IntegrableOn (fun x => exp (2 * (β / 2 * |(0:ℝ)| - β / 2 * |x|) + a * (x - 0))) (Ioi 0) :=
    (exp_int_Ioi hs).congr_fun (fun x hx => (e x hx).symm) measurableSet_Ioi
  have hF : F a (fun x => β / 2 * |x|) 0 ≤ 1 := by
    unfold F
    rw [integral_const_mul, setIntegral_congr_fun measurableSet_Ioi e, exp_mul_int_Ioi hs,
      mul_one_div, div_le_one hs]; linarith
  have := optimal_of_edge ha hcont (fun x => by simp) le_rfl hconv hint hF
    (fun h => absurd h (lt_irrefl _)) (Measure.dirac 0) (m := 2 / a) (by positivity) (fun x => by
      simp only [pst, integral_dirac, sub_zero, K, q, min_eq_right (abs_nonneg x)]
      simp; field_simp) (by rw [ae_dirac_eq]; simp)
  have h2 : (fun x : ℝ => exp (-(β * |x|))) = fun x => exp (-(2 * (β / 2 * |x|))) := by
    ext x; congr 1; ring
  rw [h2]; exact ⟨inferInstance, this⟩

/-- Restart distribution (59) of the paper with `b = β/2`: a point mass `b²/a²` at the centre plus
an exponential density. -/
def expRestart (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (b ^ 2 / a ^ 2) • Measure.dirac 0
    + ENNReal.ofReal (1 - b ^ 2 / a ^ 2) • volume.withDensity fun x => ENNReal.ofReal (K b x)

lemma lap_prob {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (K b x)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (K_integrable hb) (ae_of_all _ fun x => (K_pos hb x).le),
    K_integral hb]; simp⟩

lemma charFun_lap {b : ℝ} (hb : 0 < b) (t : ℝ) :
    charFun (volume.withDensity fun x => ENNReal.ofReal (K b x)) t = cK b t := by
  have hm : Measurable fun x => ENNReal.ofReal (K b x) :=
    ENNReal.measurable_ofReal.comp (K_cont b).measurable
  rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  unfold cK
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (K_pos hb x).le, Complex.real_smul]

lemma expRestart_prob (ha : 0 < a) {b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    IsProbabilityMeasure (expRestart a b) := by
  have := lap_prob hb
  have h1 : b ^ 2 / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; gcongr
  refine ⟨?_⟩
  unfold expRestart
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by linarith)]; simp

/-- The stationary density of (59) is the exponential law with rate `b = β/2`. -/
lemma pst_expRestart (ha : 0 < a) {b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    pst a (expRestart a b) = K b := by
  have hp1 := lap_prob hb
  have hp2 := expRestart_prob ha hb hba
  have h1 : b ^ 2 / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; gcongr
  -- compare the two densities as measures, through their characteristic functions
  have hfin : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (pst a (expRestart a b) x)) :=
    isFiniteMeasure_withDensity_ofReal (pst_integrable ha _).2
  have hmeas : (volume.withDensity fun x => ENNReal.ofReal (pst a (expRestart a b) x))
      = volume.withDensity fun x => ENNReal.ofReal (K b x) := by
    apply Measure.ext_of_charFun
    ext t
    have hm : Measurable fun x => ENNReal.ofReal (pst a (expRestart a b) x) :=
      ENNReal.measurable_ofReal.comp (pst_cont ha _).measurable
    rw [charFun_lap hb, charFun_apply_real, integral_withDensity_eq_integral_toReal_smul hm (by simp)]
    have h2 := fourier_pst ha (expRestart a b) t
    have h3 : ∫ x, (ENNReal.ofReal (pst a (expRestart a b) x)).toReal • Complex.exp (t * x * Complex.I)
        = ∫ x, (pst a (expRestart a b) x : ℂ) * Complex.exp (t * x * Complex.I) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [ENNReal.toReal_ofReal (pst_pos ha _ x).le, Complex.real_smul]
    rw [h3, h2]
    have h4 : charFun (expRestart a b) t = b ^ 2 / a ^ 2 + (1 - b ^ 2 / a ^ 2) * cK b t := by
      have hi : ∀ μ : Measure ℝ, IsFiniteMeasure μ →
          Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) μ := fun μ _ =>
        Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => by
          rw [show (t * x * Complex.I : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I])
      rw [← charFun_lap hb, charFun_apply_real, charFun_apply_real]
      unfold expRestart
      rw [integral_add_measure ((hi _ inferInstance).smul_measure (by simp))
        ((hi (volume.withDensity fun x => ENNReal.ofReal (K b x)) inferInstance).smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith), integral_dirac]
      simp [Complex.real_smul]
    rw [h4, cK_eq ha, cK_eq hb]
    have e1 : (a ^ 2 + t ^ 2 : ℂ) ≠ 0 := by
      have : a ^ 2 + t ^ 2 ≠ 0 := by positivity
      exact_mod_cast this
    have e2 : (b ^ 2 + t ^ 2 : ℂ) ≠ 0 := by
      have : b ^ 2 + t ^ 2 ≠ 0 := by positivity
      exact_mod_cast this
    have e3 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp; ring
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.measurable_ofReal.comp (pst_cont ha (expRestart a b)).measurable).aemeasurable
    (ENNReal.measurable_ofReal.comp (K_cont b).measurable).aemeasurable).1 hmeas
  refine (Continuous.ae_eq_iff_eq volume (pst_cont ha _) (K_cont b)).1 ?_
  filter_upwards [hae] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (pst_pos ha _ x).le (K_pos hb x).le).1 hx

/-- Broad exponential target, `β ≤ 2a`: the paper's distribution (59) is optimal among all. -/
theorem exponential_broad (ha : 0 < a) {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2 * a) :
    IsOptimal a (fun x => exp (-(β * |x|))) (expRestart a (β / 2)) := by
  have hb : 0 < β / 2 := by positivity
  have := expRestart_prob ha hb (by linarith)
  refine optimal_of_sqrt_law ha (by fun_prop) (fun x => exp_pos _) _ (c := β / 2 / 2) (by positivity)
    fun x => ?_
  rw [pst_expRestart ha hb (by linarith), K,
    show -(β * |x|) = -(β / 2 * |x|) + -(β / 2 * |x|) by ring, exp_add, sqrt_mul_self (exp_pos _).le]

/-! ### The mean search time -/

lemma bounded_decay (ha : 0 < a) {w w' : ℝ → ℝ} (h1 : ∀ x, 0 < x → HasDerivAt w (w' x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt w' (a ^ 2 * w x) x) (hc : ContinuousWithinAt w (Ici 0) 0) {B : ℝ}
    (hB : ∀ x, |w x| ≤ B) : ∀ x, 0 ≤ x → w x = w 0 * exp (-(a * x)) := by
  -- `(w' + a w) e^{-ax}` and `(w' - a w) e^{ax}` are constant
  have hconst : ∀ f : ℝ → ℝ, (∀ x, 0 < x → HasDerivAt f 0 x) → ∀ x y, 0 < x → 0 < y → f x = f y := by
    intro f hf x y hx hy
    exact (convex_Ioi (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_Ioi hz]
        have := (hf z hz).hasFDerivAt.fderiv
        rw [this]; ext; simp) hx hy
  have d1 : ∀ x, 0 < x → HasDerivAt (fun x => (w' x + a * w x) * exp (-(a * x))) 0 x := fun x hx =>
    (((h2 x hx).add ((h1 x hx).const_mul a)).mul
      (((hasDerivAt_id x).const_mul a).neg.exp)).congr_deriv (by simp; ring)
  have d2 : ∀ x, 0 < x → HasDerivAt (fun x => (w' x - a * w x) * exp (a * x)) 0 x := fun x hx =>
    (((h2 x hx).sub ((h1 x hx).const_mul a)).mul
      (((hasDerivAt_id x).const_mul a).exp)).congr_deriv (by simp; ring)
  set A := (w' 1 + a * w 1) * exp (-(a * 1))
  set C := (w' 1 - a * w 1) * exp (a * 1)
  have hA : ∀ x, 0 < x → w' x + a * w x = A * exp (a * x) := fun x hx => by
    have := hconst _ d1 x 1 hx one_pos
    rw [show A = _ from this.symm, mul_assoc, ← exp_add]; simp
  have hC : ∀ x, 0 < x → w' x - a * w x = C * exp (-(a * x)) := fun x hx => by
    have := hconst _ d2 x 1 hx one_pos
    rw [show C = _ from this.symm, mul_assoc, ← exp_add]; simp
  clear_value A C
  have hw : ∀ x, 0 < x → 2 * a * w x = A * exp (a * x) - C * exp (-(a * x)) := fun x hx => by
    rw [← hA x hx, ← hC x hx]; ring
  have hA0 : A = 0 := by
    by_contra hne
    have h3 : Tendsto (fun x => |A| * exp (a * x)) atTop atTop :=
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).const_mul_atTop (abs_pos.2 hne)
    obtain ⟨x, hx, hx0⟩ := ((h3.eventually_gt_atTop (2 * a * B + |C|)).and (eventually_gt_atTop 0)).exists
    have h4 := hw x hx0
    have h5 : |A| * exp (a * x) ≤ 2 * a * B + |C| := by
      calc |A| * exp (a * x) = |2 * a * w x + C * exp (-(a * x))| := by
            rw [h4, sub_add_cancel, abs_mul, abs_of_pos (exp_pos (a * x))]
        _ ≤ |2 * a * w x| + |C * exp (-(a * x))| := abs_add_le _ _
        _ ≤ 2 * a * B + |C| := by
            rw [abs_mul (2 * a), abs_mul C, abs_of_pos (by positivity : 0 < 2 * a), abs_of_pos (exp_pos _)]
            have h6 : exp (-(a * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
            have h7 := hB x; have h8 := abs_nonneg C
            nlinarith
    linarith
  have hw2 : ∀ x, 0 < x → w x = (-C / (2 * a)) * exp (-(a * x)) := fun x hx => by
    have := hw x hx; rw [hA0] at this; field_simp; linarith
  have h0 : w 0 = -C / (2 * a) := by
    have t1 : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) := hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have t2 : Tendsto (fun x => (-C / (2 * a)) * exp (-(a * x))) (𝓝[>] 0) (𝓝 ((-C / (2 * a)) * exp (-(a * 0)))) :=
      (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    have := tendsto_nhds_unique (t1.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx; exact hw2 x hx)) t2
    rw [this]; simp
  intro x hx
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · rw [hw2 x h, h0]

/-- **Mean search time.** Let `u x` be the mean time to reach the target at `s` from `x`: bounded,
continuous, zero at `s`, and solving the backward equation `D u'' - r u + r ⟨u⟩_μ = -1` elsewhere.
Then the time averaged over the restart distribution is Eq. (49) of the paper for a fixed target. -/
theorem mean_time_formula {r D : ℝ} (hr : 0 < r) (hD : 0 < D) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : ℝ} {u u' : ℝ → ℝ} (hu : Continuous u) {B : ℝ} (hB : ∀ x, |u x| ≤ B) (hs : u s = 0)
    (h1 : ∀ x, x ≠ s → HasDerivAt u (u' x) x)
    (h2 : ∀ x, x ≠ s → ∃ u'', HasDerivAt u' u'' x ∧ D * u'' - r * u x + r * (∫ z, u z ∂μ) = -1) :
    ∫ z, u z ∂μ = (√(r / D) / (2 * pst (√(r / D)) μ s) - 1) / r := by
  set a := √(r / D) with ha'
  have ha : 0 < a := sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = r / D := sq_sqrt (by positivity)
  set m := ∫ z, u z ∂μ with hm
  set k := m + 1 / r with hk
  have hB' : ∀ x, |u x - k| ≤ B + |k| := fun x => (abs_sub _ _).trans (by gcongr; exact hB x)
  have h2' : ∀ x, x ≠ s → HasDerivAt u' (a ^ 2 * (u x - k)) x := fun x hx => by
    obtain ⟨v, hv, he⟩ := h2 x hx
    refine hv.congr_deriv ?_
    rw [ha2, hk]; field_simp; linarith
  have hright : ∀ x, 0 ≤ x → u (s + x) - k = -k * exp (-(a * x)) := by
    have := bounded_decay ha (w := fun x => u (s + x) - k) (w' := fun x => u' (s + x))
      (fun x hx => ((h1 (s + x) (by linarith)).comp_const_add s x).sub_const k)
      (fun x hx => (h2' (s + x) (by linarith)).comp_const_add s x)
      (Continuous.continuousWithinAt (by fun_prop)) (fun x => hB' _)
    simpa [hs] using this
  have hleft : ∀ x, 0 ≤ x → u (s - x) - k = -k * exp (-(a * x)) := by
    have := bounded_decay ha (w := fun x => u (s - x) - k) (w' := fun x => -u' (s - x))
      (fun x hx => ((h1 (s - x) (by linarith)).comp_const_sub s x).sub_const k)
      (fun x hx => ((h2' (s - x) (by linarith)).comp_const_sub s x).neg.congr_deriv (by ring))
      (Continuous.continuousWithinAt (by fun_prop)) (fun x => hB' _)
    simpa [hs] using this
  have hall : ∀ x, u x = k - k * (2 / a) * K a (s - x) := fun x => by
    have e : k * (2 / a) * K a (s - x) = k * exp (-(a * |s - x|)) := by unfold K; field_simp
    rw [e]
    rcases le_total s x with h | h
    · have := hright (x - s) (by linarith)
      rw [add_sub_cancel] at this
      rw [abs_of_nonpos (by linarith), neg_sub]; linarith
    · have := hleft (s - x) (by linarith)
      rw [sub_sub_cancel] at this
      rw [abs_of_nonneg (by linarith)]; linarith
  have h3 : m = k - k * (2 / a) * pst a μ s := by
    rw [hm]; simp_rw [hall]
    rw [integral_sub (integrable_const _) ((K_int ha μ s).const_mul _), integral_const_mul]
    simp [pst]
  have hp := pst_pos ha μ s
  have h4 : k * (2 / a) * pst a μ s = 1 / r := by rw [hk] at h3 ⊢; linarith
  have h5 : k = a / (2 * pst a μ s) / r := by
    field_simp; field_simp at h4; linarith
  rw [show m = k - 1 / r by rw [hk]; ring, h5]; ring

/-- Mean search time averaged over a target density, Eq. (49), as an extended nonnegative number. -/
def meanTime (r a : ℝ) (PT : ℝ → ℝ) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (PT x * ((a / (2 * pst a μ x) - 1) / r))

/-- The mean search time is an increasing affine function of the cost, so both have the same
minimisers. -/
theorem meanTime_add (ha : 0 < a) {r : ℝ} (hr : 0 < r) {PT : ℝ → ℝ} (hPc : Continuous PT)
    (hP : ∀ x, 0 ≤ PT x) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    meanTime r a PT μ + ENNReal.ofReal (1 / r) * ∫⁻ x, ENNReal.ofReal (PT x)
      = ENNReal.ofReal (a / (2 * r)) * cost a PT μ := by
  unfold meanTime cost
  have m1 : Measurable fun x => ENNReal.ofReal (PT x) := (ENNReal.continuous_ofReal.comp hPc).measurable
  rw [← lintegral_const_mul _ m1, ← lintegral_const_mul _ (cost_meas hPc hP ha μ),
    ← lintegral_add_right _ (m1.const_mul _)]
  refine lintegral_congr fun x => ?_
  have hp := pst_pos ha μ x; have hl := pst_le ha μ x; have h0 := hP x
  have h1 : 0 ≤ (a / (2 * pst a μ x) - 1) / r := by
    apply div_nonneg _ hr.le; rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; field_simp; ring

theorem optimal_iff_meanTime (ha : 0 < a) {r : ℝ} (hr : 0 < r) {PT : ℝ → ℝ} (hPc : Continuous PT)
    (hP : ∀ x, 0 ≤ PT x) (hPi : Integrable PT) (μ : Measure ℝ) (hμ : IsProbabilityMeasure μ) :
    IsOptimal a PT μ ↔ meanTime r a PT μ ≠ ∞ ∧
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → meanTime r a PT μ ≤ meanTime r a PT ν := by
  have hc : ENNReal.ofReal (1 / r) * ∫⁻ x, ENNReal.ofReal (PT x) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hPi (ae_of_all _ hP)]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hk0 : ENNReal.ofReal (a / (2 * r)) ≠ 0 := by simp; positivity
  have hkt : ENNReal.ofReal (a / (2 * r)) ≠ ∞ := by simp
  have key := fun (ν : Measure ℝ) (hν : IsProbabilityMeasure ν) => meanTime_add ha hr hPc hP ν
  have hfin : cost a PT μ ≠ ∞ ↔ meanTime r a PT μ ≠ ∞ := by
    rw [not_iff_not]
    constructor
    · intro h
      have := key μ hμ
      rw [h, ENNReal.mul_top hk0, ENNReal.add_eq_top] at this
      exact this.resolve_right hc
    · intro h
      have := key μ hμ
      rw [h, top_add] at this
      by_contra hn
      exact ENNReal.mul_ne_top hkt hn this.symm
  have hle : ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      (cost a PT μ ≤ cost a PT ν ↔ meanTime r a PT μ ≤ meanTime r a PT ν) := fun ν hν => by
    rw [← ENNReal.mul_le_mul_iff_right hk0 hkt, ← key μ hμ, ← key ν hν, ENNReal.add_le_add_iff_right hc]
  unfold IsOptimal
  rw [hfin]
  exact ⟨fun h => ⟨h.2.1, fun ν hν => (hle ν hν).1 (h.2.2 ν hν)⟩,
    fun h => ⟨hμ, h.1, fun ν hν => (hle ν hν).2 (h.2 ν hν)⟩⟩

end Resetting
end Part9

namespace Resetting

/-- **The open question of the paper.** Let `√P_T` be twice differentiable and suppose formula (56)
is negative at some point. Then the optimal restart distribution leaves an interval empty. -/
theorem paper_question {a : ℝ} (ha : 0 < a) {PT : ℝ → ℝ} (hPc : Continuous PT) (hP : ∀ x, 0 < PT x)
    (hg : ContDiff ℝ 2 fun x => √(PT x)) {x : ℝ}
    (hneg : √(PT x) - deriv (deriv fun x => √(PT x)) x / a ^ 2 < 0)
    {μ : Measure ℝ} (h : IsOptimal a PT μ) : ∃ u v : ℝ, u < v ∧ μ (Ioo u v) = 0 :=
  (full_support_iff ha hPc hP h).resolve_left (not_realisable ha hg hneg)

end Resetting

#print axioms Resetting.mean_time_formula
#print axioms Resetting.optimal_iff_meanTime
#print axioms Resetting.exists_optimal
#print axioms Resetting.IsOptimal.unique
#print axioms Resetting.paper_question
#print axioms Resetting.full_support_iff
#print axioms Resetting.formula_optimal
#print axioms Resetting.single_point_optimal
#print axioms Resetting.interval_optimal
#print axioms Resetting.optimum_has_atoms
#print axioms Resetting.gaussian_optimum
#print axioms Resetting.exponential_narrow
#print axioms Resetting.exponential_broad
