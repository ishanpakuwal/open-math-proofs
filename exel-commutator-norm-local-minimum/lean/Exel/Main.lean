import Exel.Norm
open Matrix Complex Filter Topology Real
noncomputable section
namespace Exel

/-- Voiculescu's unitary `Ω₃ = diag(1, ω, ω²)` with `ω = e^{2πi/3}`, plus a `1 × 1` identity block. -/
def Ω₃I : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, cexp (2 * (Real.pi : ℂ) * I / 3), 0, 0;
     0, 0, cexp (2 * (Real.pi : ℂ) * I / 3) ^ 2, 0;
     0, 0, 0, 1]

/-- The cyclic shift `S₃` (`e₀ ↦ e₁ ↦ e₂ ↦ e₀`), plus a `1 × 1` identity block. -/
def S₃I : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 1]

lemma ω_eq : ω = cexp (2 * (Real.pi : ℂ) * I / 3) := by
  have hre : (2 * (Real.pi : ℂ) * I / 3).re = 0 := by simp
  have him : (2 * (Real.pi : ℂ) * I / 3).im = 2 * Real.pi / 3 := by simp
  have hc : Real.cos (2 * Real.pi / 3) = -1/2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hs : Real.sin (2 * Real.pi / 3) = s3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]; rfl
  apply Complex.ext
  · rw [Complex.exp_re, hre, him, hc]; simp [ω]
  · rw [Complex.exp_im, hre, him, hs]; simp [ω]

lemma U_zero : U 0 = Ω₃I := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U, Ω₃I, cc, ss, pp, pr, pim, ← ω_eq, Complex.ext_iff]

lemma V_zero : V 0 = S₃I := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [V, S₃I, C2, S2, cc, ss]

lemma Ω₃I_mem : Ω₃I ∈ unitary (Matrix (Fin 4) (Fin 4) ℂ) := U_zero ▸ U_unitary 0
lemma S₃I_mem : S₃I ∈ unitary (Matrix (Fin 4) (Fin 4) ℂ) := V_zero ▸ V_unitary 0

lemma real_cont : Continuous cc ∧ Continuous ss ∧ Continuous pr ∧ Continuous pim := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cc; fun_prop (disch := (intro x; positivity))
  · unfold ss; fun_prop (disch := (intro x; positivity))
  · unfold pr; fun_prop (disch := (intro x; positivity))
  · unfold pim; fun_prop (disch := (intro x; positivity))

lemma U_cont : Continuous U := by
  obtain ⟨h1, h2, h3, h4⟩ := real_cont
  have hp : Continuous pp := cont_mk h3 h4
  have hps : Continuous (fun r => star (pp r)) := continuous_star.comp hp
  have hc : Continuous (fun r => (cc r : ℂ)) := continuous_ofReal.comp h1
  have hs : Continuous (fun r => (ss r : ℂ)) := continuous_ofReal.comp h2
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [U] <;> fun_prop

lemma V_cont : Continuous V := by
  obtain ⟨h1, h2, h3, h4⟩ := real_cont
  have hC : Continuous (fun r => (C2 r : ℂ)) := continuous_ofReal.comp (by unfold C2; fun_prop)
  have hS : Continuous (fun r => (S2 r : ℂ)) := continuous_ofReal.comp (by unfold S2; fun_prop)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [V] <;> fun_prop

/-- The base value: `‖Ω₃I S₃I - S₃I Ω₃I‖ ≥ √3`. -/
lemma base_ge : Real.sqrt 3 ≤ l2norm (Ω₃I * S₃I - S₃I * Ω₃I) := by
  have h := nsq_le (Ω₃I * S₃I - S₃I * Ω₃I) ((![1, 0, 0, 0] : Fin 4 → ℂ))
  have h1 : nsq ((![1, 0, 0, 0] : Fin 4 → ℂ)) = 1 := by
    simp [nsq, Fin.sum_univ_four, Pi.single_apply]
  have h3 : nsq ((Ω₃I * S₃I - S₃I * Ω₃I) *ᵥ (![1, 0, 0, 0] : Fin 4 → ℂ)) = 3 := by
    rw [← U_zero, ← V_zero, UV_eq, VU_eq]
    simp only [nsq, Fin.sum_univ_four, Matrix.mulVec, dotProduct]
    simp [Pi.single_apply, u00, u03, u11, u22, u30, u33, v10, v13, cc, ss, pp, pr, pim, C2, S2,
      Complex.normSq_apply, ω]
    nlinarith [s3_sq]
  rw [h1, h3, mul_one] at h
  have h0 : 0 ≤ l2norm (Ω₃I * S₃I - S₃I * Ω₃I) := by
    exact l2norm_nonneg _
  calc Real.sqrt 3 ≤ Real.sqrt (l2norm (Ω₃I * S₃I - S₃I * Ω₃I) ^ 2) := Real.sqrt_le_sqrt h
    _ = _ := Real.sqrt_sq h0

/-- **Exel's Conjecture 5.5 is false.** The pair `(Ω₃ ⊕ 1, S₃ ⊕ 1)` is not a local minimum of the
commutator norm `‖uv - vu‖` (operator norm) on pairs of `4 × 4` unitaries, although it satisfies
the conclusion of Exel's Theorem 5.4 (its only block of maximal commutator norm, `(Ω₃, S₃)`, has the
scalar multiplicative commutator `ω I`). -/
theorem exel_conjecture_5_5_false :
    ¬ IsLocalMin
      (fun p : unitary (Matrix (Fin 4) (Fin 4) ℂ) × unitary (Matrix (Fin 4) (Fin 4) ℂ) =>
        l2norm ((p.1 : Matrix (Fin 4) (Fin 4) ℂ) * p.2 - p.2 * p.1))
      (⟨Ω₃I, Ω₃I_mem⟩, ⟨S₃I, S₃I_mem⟩) := by
  intro h
  set γ : ℝ → unitary (Matrix (Fin 4) (Fin 4) ℂ) × unitary (Matrix (Fin 4) (Fin 4) ℂ) :=
    fun r => (⟨U r, U_unitary r⟩, ⟨V r, V_unitary r⟩) with hγ
  have hγ0 : γ 0 = (⟨Ω₃I, Ω₃I_mem⟩, ⟨S₃I, S₃I_mem⟩) := by
    simp only [hγ]; congr 1 <;> apply Subtype.ext
    · exact U_zero
    · exact V_zero
  have hc : Continuous γ :=
    (U_cont.subtype_mk U_unitary).prodMk (V_cont.subtype_mk V_unitary)
  have hT : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [hγ0] at hT
  have e1 := hT.eventually h
  have e2 : ∀ᶠ r in 𝓝[>] (0:ℝ),
      l2norm (U r * V r - V r * U r) < Real.sqrt 3 := by
    have hlt : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [X_lower, self_mem_nhdsWithin, hlt] with r hX hr hr1
    have hr' : (0:ℝ) < r := hr
    have hpos : 0 ≤ 3 - r ^ 2 / 20 := by nlinarith
    have hb : l2norm (U r * V r - V r * U r) ≤ Real.sqrt (3 - r ^ 2 / 20) := by
      apply opnorm_le _ _ (Real.sqrt_nonneg _)
      intro y
      rw [Real.sq_sqrt hpos]
      exact nsq_comm_bound r (r ^ 2 / 20) hX y
    have : Real.sqrt (3 - r ^ 2 / 20) < Real.sqrt 3 :=
      Real.sqrt_lt_sqrt hpos (by nlinarith)
    linarith
  obtain ⟨r, h1, h2⟩ := (e1.and e2).exists
  have := base_ge
  simp only [hγ] at h1
  linarith

end Exel
end
