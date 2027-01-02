import MS.Main

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace MS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma law_inner (u : E) (hu : ‖u‖ = 1) :
    (stdGaussian E).map (fun x => ⟪u, x⟫) = gaussianReal 0 1 := by
  haveI : IsGaussian ((stdGaussian E).map id) := by rw [Measure.map_id]; infer_instance
  have h0 : HasGaussianLaw (id : E → E) (stdGaussian E) :=
    IsGaussian.hasGaussianLaw measurable_id.aemeasurable
  have h1 := h0.map (innerSL ℝ u)
  have h2 := h1.map_eq_gaussianReal
  have e : (innerSL ℝ u ∘ id : E → ℝ) = fun x => ⟪u, x⟫ := by funext x; simp
  rw [e] at h2
  rw [h2]
  have m0 : ∫ x, ⟪u, x⟫ ∂(stdGaussian E) = 0 := by
    have := integral_strongDual_stdGaussian (E := E) (innerSL ℝ u)
    simpa using this
  have v1 : Var[fun x => ⟪u, x⟫; stdGaussian E] = 1 := by
    have := variance_dual_stdGaussian (E := E) (innerSL ℝ u)
    simp only [innerSL_apply_norm, hu, one_pow] at this
    simpa using this
  rw [m0, v1]; simp

lemma gauss_sq : ∫ z, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at this
  simp only [id] at this
  rw [integral_id_gaussianReal] at this
  simpa using this

lemma gauss_sq_int : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
  (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq

lemma inner_sq_int (u : E) (hu : ‖u‖ = 1) :
    Integrable (fun x => ⟪u, x⟫ ^ 2) (stdGaussian E) := by
  have hm : Measurable (fun x : E => ⟪u, x⟫) := by fun_prop
  have := gauss_sq_int
  rw [← law_inner u hu] at this
  exact this.comp_measurable hm

lemma inner_sq_integral (u : E) (hu : ‖u‖ = 1) :
    ∫ x, ⟪u, x⟫ ^ 2 ∂(stdGaussian E) = 1 := by
  have hm : Measurable (fun x : E => ⟪u, x⟫) := by fun_prop
  rw [← gauss_sq, ← law_inner u hu, integral_map hm.aemeasurable (by fun_prop)]

lemma inner_ae_ne (u : E) (hu : ‖u‖ = 1) : ∀ᵐ x ∂(stdGaussian E), ⟪u, x⟫ ≠ 0 := by
  have hm : Measurable (fun x : E => ⟪u, x⟫) := by fun_prop
  have h : ∀ᵐ z ∂(gaussianReal 0 1), z ≠ 0 := by
    haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [ae_iff]; simpa using measure_singleton (μ := gaussianReal 0 1) 0
  rw [← law_inner u hu] at h
  exact ae_of_ae_map hm.aemeasurable h

/-- log z² is integrable for a standard Gaussian -/
lemma gauss_log_int : Integrable (fun z : ℝ => log (z ^ 2)) (gaussianReal 0 1) := by
  have hle : gaussianReal 0 1 ≤ volume := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    conv_rhs => rw [← withDensity_one (μ := (volume : Measure ℝ))]
    refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
    simp only [gaussianPDF, Pi.one_apply]
    rw [ENNReal.ofReal_le_one]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have h1 : 1 ≤ sqrt (2 * π) := by
      rw [show (1:ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt (by linarith [pi_gt_three])
    have h2 : exp (-x ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    calc (sqrt (2 * π))⁻¹ * exp (-x ^ 2 / 2) ≤ 1 * 1 :=
          mul_le_mul (inv_le_one_of_one_le₀ h1) h2 (exp_pos _).le zero_le_one
      _ = 1 := by ring
  set s := Set.Icc (-1 : ℝ) 1
  have hlog_vol : IntegrableOn (fun z : ℝ => log (z ^ 2)) s volume := by
    have : IntervalIntegrable (fun z : ℝ => 2 * log z) volume (-1) 1 :=
      (intervalIntegral.intervalIntegrable_log').const_mul 2
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at this
    refine this.congr_fun (fun z _ => ?_) measurableSet_Icc
    simp [log_pow]
  have i1 : IntegrableOn (fun z : ℝ => log (z ^ 2)) s (gaussianReal 0 1) :=
    hlog_vol.mono_measure hle
  have i2 : IntegrableOn (fun z : ℝ => log (z ^ 2)) sᶜ (gaussianReal 0 1) := by
    refine Integrable.mono' gauss_sq_int.integrableOn
      (Real.measurable_log.comp (by fun_prop : Measurable fun z : ℝ => z ^ 2)).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc.compl]
    refine Filter.Eventually.of_forall fun z hz => ?_
    have hz1 : 1 < z ^ 2 := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hz
      rcases hz with h | h <;> nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hz1.le)]
    linarith [log_le_sub_one_of_pos (by linarith : (0:ℝ) < z ^ 2)]
  have := i1.union i2
  rwa [Set.union_compl_self, integrableOn_univ] at this

/-- the universal constant E log Z² for Z ∼ N(0,1) -/
noncomputable def c0 : ℝ := ∫ z, log (z ^ 2) ∂(gaussianReal 0 1)

lemma inner_log_int (u : E) (hu : ‖u‖ = 1) :
    Integrable (fun x => log (⟪u, x⟫ ^ 2)) (stdGaussian E) := by
  have hm : Measurable (fun x : E => ⟪u, x⟫) := by fun_prop
  have := gauss_log_int
  rw [← law_inner u hu] at this
  exact this.comp_measurable hm

lemma inner_log_integral (u : E) (hu : ‖u‖ = 1) :
    ∫ x, log (⟪u, x⟫ ^ 2) ∂(stdGaussian E) = c0 := by
  have hm : Measurable (fun x : E => ⟪u, x⟫) := by fun_prop
  have hg : Measurable (fun z : ℝ => log (z ^ 2)) := Real.measurable_log.comp (by fun_prop)
  rw [c0, ← law_inner u hu, integral_map hm.aemeasurable hg.aestronglyMeasurable]

/-- E ‖P_U ε‖² = dim U, and integrability -/
lemma proj_sq_eq (U : Submodule ℝ E) (x : E) :
    ‖U.starProjection x‖ ^ 2 = ∑ i, ⟪((stdOrthonormalBasis ℝ U i : U) : E), x⟫ ^ 2 := by
  rw [Submodule.starProjection_apply, Submodule.norm_coe,
    ← (stdOrthonormalBasis ℝ U).sum_sq_inner_right]
  simp

lemma norm_basis (U : Submodule ℝ E) (i) : ‖((stdOrthonormalBasis ℝ U i : U) : E)‖ = 1 := by
  rw [Submodule.norm_coe]; exact (stdOrthonormalBasis ℝ U).orthonormal.1 i

lemma proj_int (U : Submodule ℝ E) :
    Integrable (fun x => ‖U.starProjection x‖ ^ 2) (stdGaussian E) := by
  simp_rw [proj_sq_eq]
  exact integrable_finsetSum _ fun i _ => inner_sq_int _ (norm_basis U i)

lemma proj_integral (U : Submodule ℝ E) :
    ∫ x, ‖U.starProjection x‖ ^ 2 ∂(stdGaussian E) = Module.finrank ℝ U := by
  simp_rw [proj_sq_eq]
  rw [integral_finsetSum _ fun i _ => inner_sq_int _ (norm_basis U i)]
  simp [inner_sq_integral _ (norm_basis U _)]

end MS
