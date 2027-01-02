import MS.Phi

open MeasureTheory Set intervalIntegral Real

namespace MS

/-- Stein's loss L(δ/σ²) with σ = 1 -/
noncomputable def stein (x : ℝ) : ℝ := x - log x - 1

lemma phiGB_meas (n p : ℕ) (a : ℝ) : Measurable (phiGB n p a) := by
  have h : ∀ e : ℝ, Measurable (fun R2 : ℝ => ∫ t in (0:ℝ)..1,
      t ^ ((p:ℝ)/2 - a/2 - 1) * (1 - t) ^ (a/2 - 1) * (1 - R2 * t) ^ e) := by
    intro e
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine (StronglyMeasurable.integral_prod_right
      (f := fun R2 t : ℝ => t ^ ((p:ℝ)/2 - a/2 - 1) * (1 - t) ^ (a/2 - 1) * (1 - R2 * t) ^ e)
      ?_).measurable
    exact (by fun_prop : Measurable (fun x : ℝ × ℝ =>
      x.2 ^ ((p:ℝ)/2 - a/2 - 1) * (1 - x.2) ^ (a/2 - 1) * (1 - x.1 * x.2) ^ e)).stronglyMeasurable
  unfold phiGB
  exact measurable_const.mul ((h _).div (h _))

/-- Lower bound for the risk difference at β = 0, for any positive S, T with
E S = k = n - p - 1 and E T = p (e.g. S ∼ χ²_k, T ∼ χ²_p independent). -/
theorem risk_bound (n p : ℕ) (a : ℝ) (hpa : a < p) (hH : 1 ≤ (a - ((n:ℝ) - p - 1) - 2) / 2)
    (hkp : 0 < (n:ℝ) - p - 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S T : Ω → ℝ) (hSm : Measurable S) (hTm : Measurable T)
    (hS : ∀ ω, 0 < S ω) (hT : ∀ ω, 0 ≤ T ω) (iS : Integrable S μ) (iT : Integrable T μ)
    (eS : ∫ ω, S ω ∂μ = (n:ℝ) - p - 1) (eT : ∫ ω, T ω ∂μ = p)
    (iL : Integrable (fun ω => log (S ω)) μ) :
    let k := (n:ℝ) - p - 1;
    let c := k / ((n:ℝ) - a - 1);
    let m := ((p:ℝ) / 2 - a / 2) / ((a - ((n:ℝ) - p - 1) - 2) / 2);
    -1 - log c - log (13 + 6 * sqrt m) - log (p + k) / 2 + (∫ ω, log (S ω) ∂μ) / 2 ≤
      (∫ ω, stein (phiGB n p a (T ω / (S ω + T ω)) * S ω / k) ∂μ) - ∫ ω, stein (S ω / k) ∂μ := by
  intro k c m
  set A := (p:ℝ) / 2 - a / 2
  set H := (a - ((n:ℝ) - p - 1) - 2) / 2
  have hA : 0 < A := by simp [A]; linarith
  have hH0 : 0 < H := by linarith
  have hm : 0 < m := div_pos hA hH0
  have hc : 0 < c := div_pos hkp (by linarith)
  have hk : 0 < k := hkp
  set Φ : Ω → ℝ := fun ω => phiGB n p a (T ω / (S ω + T ω))
  have hΦm : Measurable Φ := (phiGB_meas n p a).comp (hTm.div (hSm.add hTm))
  set C0 := 13 + 6 * sqrt m
  have hC0 : 0 < C0 := by positivity
  -- pointwise bounds
  have hb : ∀ ω, c ≤ Φ ω ∧ log (Φ ω) ≤ log c + log C0 + (log (S ω + T ω) - log (S ω)) / 2 := by
    intro ω
    have hSω := hS ω; have hTω := hT ω
    have hr0 : 0 ≤ T ω / (S ω + T ω) := div_nonneg hTω (by linarith)
    have hr1 : T ω / (S ω + T ω) < 1 := by rw [div_lt_one (by linarith)]; linarith
    obtain ⟨h1, h2⟩ := phi_bounds n p a _ hpa hH hkp hr0 hr1
    refine ⟨h1, ?_⟩
    set X := (S ω + T ω) / S ω
    have hX : 1 ≤ X := by rw [le_div_iff₀ hSω]; linarith
    have e1 : H * (1 - T ω / (S ω + T ω)) / A = (m * X)⁻¹ := by
      simp only [m, X, A, H]; field_simp; ring
    have e2 : 6 / sqrt (H * (1 - T ω / (S ω + T ω)) / A) = 6 * sqrt m * sqrt X := by
      rw [e1, sqrt_inv, div_inv_eq_mul, sqrt_mul hm.le]; ring
    have hsX : 1 ≤ sqrt X := by rw [show (1:ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt hX
    have hU : 13 + 6 * sqrt m * sqrt X ≤ C0 * sqrt X := by
      simp only [C0]; nlinarith [sqrt_nonneg m]
    have hΦpos : 0 < Φ ω := lt_of_lt_of_le hc h1
    have h3 : Φ ω ≤ c * (C0 * sqrt X) := by
      calc Φ ω ≤ _ := h2
        _ = c * (13 + 6 * sqrt m * sqrt X) := by rw [e2]
        _ ≤ _ := mul_le_mul_of_nonneg_left hU hc.le
    have h4 := log_le_log hΦpos h3
    rw [log_mul hc.ne' (by positivity), log_mul hC0.ne' (by positivity), log_sqrt (by positivity),
      log_div (by linarith) hSω.ne'] at h4
    linarith
  -- the difference integrand
  set gd : Ω → ℝ := fun ω => (Φ ω - 1) * S ω / k - log (Φ ω)
  have hsplit : ∀ ω, stein (Φ ω * S ω / k) = stein (S ω / k) + gd ω := by
    intro ω
    have hΦpos : 0 < Φ ω := lt_of_lt_of_le hc (hb ω).1
    simp only [stein, gd]
    rw [mul_div_assoc, log_mul hΦpos.ne' (div_pos (hS ω) hk).ne']
    ring
  -- integrability
  have iST : Integrable (fun ω => S ω + T ω) μ := iS.add iT
  have iLST : Integrable (fun ω => log (S ω + T ω)) μ := by
    refine Integrable.mono' ((iL.abs.add iST)) ((hSm.add hTm).log.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    have hSω := hS ω; have hTω := hT ω
    show ‖log (S ω + T ω)‖ ≤ |log (S ω)| + (S ω + T ω)
    rw [Real.norm_eq_abs, abs_le]
    have l1 := log_le_log hSω (by linarith : S ω ≤ S ω + T ω)
    have l2 := log_le_sub_one_of_pos (by linarith : 0 < S ω + T ω)
    constructor <;> [linarith [neg_abs_le (log (S ω))]; linarith [abs_nonneg (log (S ω))]]
  have igd : Integrable gd μ := by
    have dom : Integrable (fun ω => c * (C0 * (S ω + T ω)) / k + S ω / k + |log c| + log C0 +
        (|log (S ω + T ω)| + |log (S ω)|)) μ := by
      refine ((((iST.const_mul C0).const_mul c).div_const k).add (iS.div_const k)).add (integrable_const _)
        |>.add (integrable_const _) |>.add (iLST.abs.add iL.abs)
    refine Integrable.mono' dom ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (((hΦm.sub measurable_const).mul hSm).div_const k).sub hΦm.log |>.aestronglyMeasurable
    have hSω := hS ω; have hTω := hT ω
    obtain ⟨h1, h2⟩ := hb ω
    have hΦpos : 0 < Φ ω := lt_of_lt_of_le hc h1
    have hX : 1 ≤ (S ω + T ω) / S ω := by rw [le_div_iff₀ hSω]; linarith
    -- Φ S ≤ c C0 (S+T): from log bound
    have hΦS : Φ ω * S ω ≤ c * (C0 * (S ω + T ω)) := by
      have hsX : sqrt ((S ω + T ω) / S ω) ≤ (S ω + T ω) / S ω := by
        rw [sqrt_le_left (by linarith)]; nlinarith
      have hlog : log (Φ ω) ≤ log (c * (C0 * sqrt ((S ω + T ω) / S ω))) := by
        rw [log_mul hc.ne' (by positivity), log_mul hC0.ne' (by positivity), log_sqrt (by positivity),
          log_div (by linarith) hSω.ne']; linarith
      have := (log_le_log_iff hΦpos (by positivity)).mp hlog
      have h5 : Φ ω ≤ c * (C0 * ((S ω + T ω) / S ω)) :=
        this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsX hC0.le) hc.le)
      have := mul_le_mul_of_nonneg_right h5 hSω.le
      rw [show c * (C0 * ((S ω + T ω) / S ω)) * S ω = c * (C0 * (S ω + T ω)) by
        field_simp] at this
      exact this
    have hlc := log_le_log hc h1
    have hl0 : 0 ≤ log C0 := log_nonneg (by simp only [C0]; nlinarith [sqrt_nonneg m])
    rw [Real.norm_eq_abs, abs_le]
    simp only [gd]
    have e : (Φ ω - 1) * S ω / k = Φ ω * S ω / k - S ω / k := by ring
    rw [e]
    have q1 : Φ ω * S ω / k ≤ c * (C0 * (S ω + T ω)) / k := div_le_div_of_nonneg_right hΦS hk.le
    have q2 : 0 ≤ Φ ω * S ω / k := by positivity
    have q3 : 0 ≤ S ω / k := by positivity
    constructor
    · nlinarith [le_abs_self (log c), abs_nonneg (log c), le_abs_self (log (S ω + T ω)),
        neg_abs_le (log (S ω)), abs_nonneg (log (S ω + T ω)), abs_nonneg (log (S ω))]
    · nlinarith [neg_abs_le (log c), abs_nonneg (log c), abs_nonneg (log (S ω + T ω)),
        abs_nonneg (log (S ω))]
  have iU : Integrable (fun ω => stein (S ω / k)) μ := by
    have : (fun ω => stein (S ω / k)) = fun ω => S ω / k - log (S ω) + (log k - 1) := by
      funext ω; simp only [stein]; rw [log_div (hS ω).ne' hk.ne']; ring
    rw [this]; exact ((iS.div_const k).sub iL).add (integrable_const _)
  have eq1 : (∫ ω, stein (Φ ω * S ω / k) ∂μ) - ∫ ω, stein (S ω / k) ∂μ = ∫ ω, gd ω ∂μ := by
    simp_rw [hsplit]; rw [MeasureTheory.integral_add iU igd]; ring
  change _ ≤ (∫ ω, stein (Φ ω * S ω / k) ∂μ) - ∫ ω, stein (S ω / k) ∂μ
  rw [eq1]
  -- lower bound integrand
  set Lf : Ω → ℝ := fun ω => -(S ω / k) - log c - log C0 - log (S ω + T ω) / 2 + log (S ω) / 2
  have hL : ∀ ω, Lf ω ≤ gd ω := by
    intro ω
    obtain ⟨h1, h2⟩ := hb ω
    have : 0 ≤ Φ ω * S ω / k := by have := hS ω; have := lt_of_lt_of_le hc h1; positivity
    simp only [Lf, gd]
    have e : (Φ ω - 1) * S ω / k = Φ ω * S ω / k - S ω / k := by ring
    rw [e]; linarith
  have iLf : Integrable Lf μ :=
    ((((iS.div_const k).neg.sub (integrable_const _)).sub (integrable_const _)).sub (iLST.div_const 2)).add (iL.div_const 2)
  have hint := MeasureTheory.integral_mono iLf igd hL
  have eL : ∫ ω, Lf ω ∂μ = -1 - log c - log C0 - (∫ ω, log (S ω + T ω) ∂μ) / 2 +
      (∫ ω, log (S ω) ∂μ) / 2 := by
    simp only [Lf]
    rw [MeasureTheory.integral_add _ (iL.div_const 2), MeasureTheory.integral_sub _ (iLST.div_const 2), MeasureTheory.integral_sub _
      (integrable_const _), MeasureTheory.integral_sub _ (integrable_const _), MeasureTheory.integral_neg, MeasureTheory.integral_div,
      MeasureTheory.integral_div, MeasureTheory.integral_div, eS, MeasureTheory.integral_const, MeasureTheory.integral_const]
    · have : ((n:ℝ) - p - 1) / k = 1 := div_self hk.ne'
      simp [this]
    · exact (iS.div_const k).neg
    · exact (iS.div_const k).neg.sub (integrable_const _)
    · exact ((iS.div_const k).neg.sub (integrable_const _)).sub (integrable_const _)
    · exact (((iS.div_const k).neg.sub (integrable_const _)).sub (integrable_const _)).sub (iLST.div_const 2)
  -- Jensen-type bound
  have hJ : ∫ ω, log (S ω + T ω) ∂μ ≤ log (p + k) := by
    have hM : (0:ℝ) < p + k := by have : (0:ℝ) ≤ p := by positivity
                                  linarith
    have pt : ∀ ω, log (S ω + T ω) ≤ log (p + k) + ((S ω + T ω) / (p + k) - 1) := by
      intro ω
      have hpos : 0 < S ω + T ω := by linarith [hS ω, hT ω]
      have := log_le_sub_one_of_pos (div_pos hpos hM)
      rw [log_div hpos.ne' hM.ne'] at this; linarith
    have ih : Integrable (fun ω => log (p + k) + ((S ω + T ω) / (p + k) - 1)) μ :=
      (integrable_const _).add ((iST.div_const _).sub (integrable_const 1))
    have := MeasureTheory.integral_mono iLST ih pt
    have h3 : Integrable (fun ω => (S ω + T ω) / (p + k)) μ := iST.div_const _
    have h2 : Integrable (fun ω => (S ω + T ω) / (p + k) - 1) μ := h3.sub (integrable_const 1)
    rw [MeasureTheory.integral_add (integrable_const _) h2, MeasureTheory.integral_sub h3
      (integrable_const _), MeasureTheory.integral_div, MeasureTheory.integral_add iS iT, eS, eT,
      MeasureTheory.integral_const, MeasureTheory.integral_const] at this
    simp only [probReal_univ, one_smul, smul_eq_mul, one_mul] at this
    have e : ((n:ℝ) - p - 1 + p) / (p + k) = 1 := by simp only [k]; field_simp; ring
    rw [e] at this; linarith
  rw [eL] at hint
  linarith

end MS
