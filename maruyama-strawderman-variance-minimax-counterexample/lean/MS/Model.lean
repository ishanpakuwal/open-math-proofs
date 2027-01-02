import MS.Gauss

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace MS

/-- the vector 1_n -/
noncomputable def oneV (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => 1)

/-- residual sum of squares for the model space W = span(1_n, columns of X) -/
noncomputable def RSS {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ := ‖y - W.starProjection y‖ ^ 2

/-- total (centred) sum of squares ‖y - ȳ 1_n‖² -/
noncomputable def TSS {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖y - (ℝ ∙ oneV n).starProjection y‖ ^ 2

/-- coefficient of determination R² = 1 - RSS/TSS -/
noncomputable def Rsq {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ := 1 - RSS W y / TSS y

/-- the usual estimator δ_U = RSS/(n-p-1) -/
noncomputable def deltaU {n : ℕ} (p : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ := RSS W y / ((n:ℝ) - p - 1)

/-- the generalized Bayes estimator δ^{GB}_a = φ^{GB}_a(R²) RSS/(n-p-1) -/
noncomputable def deltaGB {n : ℕ} (p : ℕ) (a : ℝ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ := phiGB n p a (Rsq W y) * (RSS W y / ((n:ℝ) - p - 1))

/-- Stein-loss risk of an estimator δ of σ² when y = m + σ ε, ε ∼ N(0, I_n);
m = α 1_n + X β ranges over W. -/
noncomputable def risk {n : ℕ} (δ : EuclideanSpace ℝ (Fin n) → ℝ) (m : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) : ℝ :=
  ∫ ε, stein (δ (m + σ • ε) / σ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))

lemma oneV_ne {n : ℕ} (hn : 0 < n) : oneV n ≠ 0 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h
  simp [oneV] at this

lemma RSS_model {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {m} (hm : m ∈ W) (σ : ℝ) (ε) :
    RSS W (m + σ • ε) = σ ^ 2 * RSS W ε := by
  unfold RSS
  rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr hm]
  rw [show m + σ • ε - (m + σ • W.starProjection ε) = σ • (ε - W.starProjection ε) by
    rw [smul_sub]; abel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- **Theorem (Maruyama–Strawderman, Remark 3.2, is false).** For every number
k ≥ 1 of residual degrees of freedom there is P such that for all p ≥ P, n = p + k + 1,
every model space W ∋ 1_n of dimension p + 1 (the span of 1_n and p linearly independent
regressors), and a = p/2: the risk of δ^{GB}_a at β = 0, σ = 1 exceeds the risk of δ_U at
every (α, β, σ).  Since the risk of δ_U is constant, sup risk δ^{GB}_a > sup risk δ_U,
so δ^{GB}_a is not minimax. -/
theorem maruyama_strawderman_not_minimax (k : ℕ) (hk : 1 ≤ k) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p →
      ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin (p + k + 1))),
        oneV (p + k + 1) ∈ W → Module.finrank ℝ W = p + 1 →
        ∀ m ∈ W, ∀ σ : ℝ, 0 < σ →
          risk (deltaU p W) m σ < risk (deltaGB p ((p:ℝ) / 2) W) 0 1 := by
  obtain ⟨P, hP⟩ := maruyama_strawderman_fails k hk (-c0)
  refine ⟨P, fun p hp W h1 hW m hm σ hσ => ?_⟩
  set μ := stdGaussian (EuclideanSpace ℝ (Fin (p + k + 1)))
  have hnk : ((p + k + 1 : ℕ):ℝ) - p - 1 = k := by push_cast; ring
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  set L0 : Submodule ℝ (EuclideanSpace ℝ (Fin (p + k + 1))) := ℝ ∙ oneV (p + k + 1)
  have hL0W : L0 ≤ W := (Submodule.span_singleton_le_iff_mem _ _).mpr h1
  set S : EuclideanSpace ℝ (Fin (p + k + 1)) → ℝ := fun ε => RSS W ε
  set T : EuclideanSpace ℝ (Fin (p + k + 1)) → ℝ := fun ε => ‖W.starProjection ε - L0.starProjection ε‖ ^ 2
  -- risk of δ_U is constant
  have hU : risk (deltaU p W) m σ = ∫ ε, stein (S ε / k) ∂μ := by
    unfold risk deltaU
    refine integral_congr_ae (Filter.Eventually.of_forall fun ε => ?_)
    show stein (RSS W (m + σ • ε) / (((p + k + 1 : ℕ) : ℝ) - p - 1) / σ ^ 2) = stein (RSS W ε / k)
    rw [RSS_model W hm, hnk]
    congr 1; field_simp
  have hGB : risk (deltaGB p ((p:ℝ) / 2) W) 0 1 =
      ∫ ε, stein (phiGB (p + k + 1) p ((p:ℝ) / 2) (Rsq W ε) * S ε / k) ∂μ := by
    unfold risk deltaGB
    refine integral_congr_ae (Filter.Eventually.of_forall fun ε => ?_)
    show stein (phiGB (p + k + 1) p ((p:ℝ) / 2) (Rsq W (0 + (1:ℝ) • ε)) *
      (RSS W (0 + (1:ℝ) • ε) / (((p + k + 1 : ℕ) : ℝ) - p - 1)) / 1 ^ 2) =
      stein (phiGB (p + k + 1) p ((p:ℝ) / 2) (Rsq W ε) * RSS W ε / k)
    rw [zero_add, one_smul, one_pow, div_one, hnk, mul_div_assoc]
  -- dimension facts
  have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (p + k + 1))) = p + k + 1 := finrank_euclideanSpace_fin
  have hWo : Module.finrank ℝ Wᗮ = k := by
    have := W.finrank_add_finrank_orthogonal
    rw [hW, hfinE] at this; omega
  have hL0 : Module.finrank ℝ L0 = 1 := finrank_span_singleton (oneV_ne (by omega))
  -- S = ‖P_{W⊥} ε‖²
  have hSo : ∀ ε, S ε = ‖Wᗮ.starProjection ε‖ ^ 2 := by
    intro ε; simp [S, RSS]
  have hTo : ∀ ε, T ε = ‖W.starProjection ε‖ ^ 2 - ‖L0.starProjection ε‖ ^ 2 := by
    intro ε
    have hc : L0.starProjection (W.starProjection ε) = L0.starProjection ε := by
      have := Submodule.starProjection_comp_starProjection_of_le hL0W
      exact congrArg (fun f => f ε) this
    have horth : ⟪L0.starProjection ε, W.starProjection ε - L0.starProjection ε⟫ = 0 := by
      refine Submodule.inner_right_of_mem_orthogonal (L0.starProjection_apply_mem ε) ?_
      have := L0.sub_starProjection_mem_orthogonal (W.starProjection ε)
      rwa [hc] at this
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [add_sub_cancel] at this
    simp only [T]; rw [sq, sq, sq, this]; ring
  have hSm : Measurable S := by
    have : Continuous S := by
      simp only [S, RSS]; exact ((continuous_id.sub W.starProjection.continuous).norm).pow 2
    exact this.measurable
  have hTm : Measurable T := by
    have : Continuous T := by
      simp only [T]
      exact ((W.starProjection.continuous.sub L0.starProjection.continuous).norm).pow 2
    exact this.measurable
  have iS : Integrable S μ := by
    have := proj_int (E := EuclideanSpace ℝ (Fin (p + k + 1))) Wᗮ
    refine this.congr (Filter.Eventually.of_forall fun ε => ?_)
    simp only; rw [hSo]
  have eS : ∫ ε, S ε ∂μ = k := by
    simp_rw [hSo]; rw [proj_integral, hWo]
  have iT : Integrable T μ := by
    refine ((proj_int (E := EuclideanSpace ℝ (Fin (p + k + 1))) W).sub (proj_int (E := EuclideanSpace ℝ (Fin (p + k + 1))) L0)).congr
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [Pi.sub_apply]; rw [hTo]
  have eT : ∫ ε, T ε ∂μ = p := by
    simp_rw [hTo]
    rw [integral_sub (proj_int W) (proj_int L0), proj_integral, proj_integral, hW, hL0]
    push_cast; ring
  -- a unit vector in W⊥
  have hne : Wᗮ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hWo; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp only [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have huW : u ∈ Wᗮ := Wᗮ.smul_mem _ hv
  have hSu : ∀ ε, ⟪u, ε⟫ ^ 2 ≤ S ε := by
    intro ε
    rw [hSo]
    have e : ⟪u, Wᗮ.starProjection ε⟫ = ⟪u, ε⟫ := by
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr huW]
    rw [← e]
    have := abs_real_inner_le_norm u (Wᗮ.starProjection ε)
    rw [hu, one_mul] at this
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hSpos : ∀ᵐ ε ∂μ, 0 < S ε := by
    filter_upwards [inner_ae_ne u hu] with ε hε
    exact lt_of_lt_of_le (by positivity) (hSu ε)
  -- modify S on a null set
  set S' : EuclideanSpace ℝ (Fin (p + k + 1)) → ℝ := fun ε => if 0 < S ε then S ε else 1
  have hS'm : Measurable S' := Measurable.ite (measurableSet_lt measurable_const hSm) hSm
    measurable_const
  have hS'pos : ∀ ε, 0 < S' ε := by
    intro ε; simp only [S']; split_ifs with h <;> [exact h; norm_num]
  have hSS' : ∀ᵐ ε ∂μ, S' ε = S ε := by
    filter_upwards [hSpos] with ε hε; simp [S', hε]
  have iS' : Integrable S' μ := iS.congr (by filter_upwards [hSS'] with ε h; exact h.symm)
  have eS' : ∫ ε, S' ε ∂μ = k := by rw [integral_congr_ae hSS', eS]
  have hlow : ∀ᵐ ε ∂μ, log (⟪u, ε⟫ ^ 2) ≤ log (S' ε) := by
    filter_upwards [hSS', inner_ae_ne u hu] with ε h hε
    rw [h]; exact log_le_log (by positivity) (hSu ε)
  have iL : Integrable (fun ε => log (S' ε)) μ := by
    refine Integrable.mono' ((inner_log_int u hu).abs.add iS')
      (Real.measurable_log.comp hS'm).aestronglyMeasurable ?_
    filter_upwards [hlow] with ε h
    show ‖log (S' ε)‖ ≤ |log (⟪u, ε⟫ ^ 2)| + S' ε
    rw [Real.norm_eq_abs, abs_le]
    have := log_le_sub_one_of_pos (hS'pos ε)
    constructor
    · linarith [neg_abs_le (log (⟪u, ε⟫ ^ 2)), hS'pos ε]
    · linarith [abs_nonneg (log (⟪u, ε⟫ ^ 2))]
  have hLb : -(-c0) ≤ ∫ ε, log (S' ε) ∂μ := by
    rw [neg_neg, ← inner_log_integral u hu]
    exact integral_mono_ae (inner_log_int u hu) iL hlow
  have main := hP p hp μ S' T hS'm hTm hS'pos (fun ε => by positivity) iS' iT eS' eT iL hLb
  simp only at main
  -- back to the model
  have hR : ∀ᵐ ε ∂μ, Rsq W ε = T ε / (S' ε + T ε) := by
    filter_upwards [hSS', hSpos] with ε h hε
    rw [h]
    have hTSS : TSS ε = S ε + T ε := by
      have hc : ε - L0.starProjection ε =
          (ε - W.starProjection ε) + (W.starProjection ε - L0.starProjection ε) := by abel
      have horth : ⟪ε - W.starProjection ε, W.starProjection ε - L0.starProjection ε⟫ = 0 := by
        refine Submodule.inner_left_of_mem_orthogonal ?_ (W.sub_starProjection_mem_orthogonal ε)
        exact W.sub_mem (W.starProjection_apply_mem ε) (hL0W (L0.starProjection_apply_mem ε))
      simp only [TSS, S, T, RSS]
      rw [hc, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    have hT0 : 0 ≤ T ε := by positivity
    unfold Rsq; rw [hTSS]
    field_simp
    ring
  rw [hU, hGB]
  have c1 : ∫ ε, stein (S ε / k) ∂μ = ∫ ε, stein (S' ε / k) ∂μ :=
    integral_congr_ae (by filter_upwards [hSS'] with ε h; rw [h])
  have c2 : ∫ ε, stein (phiGB (p + k + 1) p ((p:ℝ) / 2) (Rsq W ε) * S ε / k) ∂μ =
      ∫ ε, stein (phiGB (p + k + 1) p ((p:ℝ) / 2) (T ε / (S' ε + T ε)) * S' ε / k) ∂μ :=
    integral_congr_ae (by filter_upwards [hSS', hR] with ε h h2; rw [h2, h])
  rw [c1, c2]
  linarith

end MS
