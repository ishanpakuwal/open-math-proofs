import MS.Risk

open MeasureTheory Set Real

namespace MS

/-- **Main theorem.** For every number k ≥ 1 of residual degrees of freedom the
Maruyama–Strawderman estimator δ^{GB}_a with a = p/2 has, once p is large, a larger
risk at β = 0 than the minimax estimator δ_U = RSS/k.  Here S = RSS/σ² and
T = ‖projection of y onto the regressors‖²/σ², which at β = 0 satisfy S ∼ χ²_k and
T ∼ χ²_p; only E S = k, E T = p and a lower bound on E log S are used. -/
theorem maruyama_strawderman_fails (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (S T : Ω → ℝ), Measurable S → Measurable T → (∀ ω, 0 < S ω) → (∀ ω, 0 < T ω) →
        Integrable S μ → Integrable T μ → ∫ ω, S ω ∂μ = k → ∫ ω, T ω ∂μ = p →
        Integrable (fun ω => log (S ω)) μ → -lam ≤ ∫ ω, log (S ω) ∂μ →
        let n := p + k + 1
        let a : ℝ := p / 2
        0 < (∫ ω, stein (phiGB n p a (T ω / (S ω + T ω)) * S ω / k) ∂μ) -
            ∫ ω, stein (S ω / k) ∂μ := by
  set C := 1 + log (2 * k) + log 22 + log 2 / 2 + lam / 2
  refine ⟨max (4 * k + 8) (⌈exp (2 * C)⌉₊ + 1), ?_⟩
  intro p hp Ω _ μ _ S T hSm hTm hS hT iS iT eS eT iL hL n a
  have hp1 : 4 * k + 8 ≤ p := le_of_max_le_left hp
  have hp2 : ⌈exp (2 * C)⌉₊ + 1 ≤ p := le_of_max_le_right hp
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hpR : (4:ℝ) * k + 8 ≤ p := by exact_mod_cast hp1
  have hpC : exp (2 * C) < p := by
    have := Nat.le_ceil (exp (2 * C))
    have : ((⌈exp (2 * C)⌉₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp2
    push_cast at this; linarith
  have hnR : (n:ℝ) = p + k + 1 := by simp [n]
  have ek : (n:ℝ) - p - 1 = k := by rw [hnR]; ring
  have hpa : a < p := by simp only [a]; linarith
  have hH : 1 ≤ (a - ((n:ℝ) - p - 1) - 2) / 2 := by rw [ek]; simp only [a]; linarith
  have hkp : 0 < (n:ℝ) - p - 1 := by rw [ek]; linarith
  have hb := risk_bound n p a hpa hH hkp μ S T hSm hTm hS hT iS iT (by rw [ek]; exact eS) eT iL
  simp only at hb
  rw [ek] at hb
  refine lt_of_lt_of_le ?_ hb
  -- estimate each term
  have hp0 : (0:ℝ) < p := by linarith
  have e1 : (n:ℝ) - a - 1 = p / 2 + k := by rw [hnR]; simp only [a]; ring
  rw [e1]
  have hc1 : -log (k / (p / 2 + k)) ≥ log p - log (2 * k) := by
    have e : log (k / (p / 2 + k)) = -log ((p / 2 + k) / k) := by rw [← log_inv, inv_div]
    have : (p:ℝ) / (2 * k) ≤ (p / 2 + k) / k := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have := log_le_log (by positivity) this
    rw [log_div (by positivity) (by positivity)] at this
    linarith
  set m := ((p:ℝ) / 2 - a / 2) / ((a - k - 2) / 2)
  have hm2 : m ≤ 2 := by
    simp only [m, a]
    rw [div_le_iff₀ (by linarith)]; linarith
  have hsm : sqrt m ≤ 3 / 2 := by
    rw [sqrt_le_left (by norm_num)]; linarith
  have hC0 : log (13 + 6 * sqrt m) ≤ log 22 := log_le_log (by positivity) (by linarith)
  have hpk : log (p + k) ≤ log 2 + log p := by
    rw [← log_mul (by norm_num) hp0.ne']
    exact log_le_log (by positivity) (by linarith)
  have hlogp : 2 * C < log p := by
    rw [← log_exp (2 * C)]; exact log_lt_log (exp_pos _) hpC
  have hCd : C = 1 + log (2 * k) + log 22 + log 2 / 2 + lam / 2 := rfl
  linarith

end MS
