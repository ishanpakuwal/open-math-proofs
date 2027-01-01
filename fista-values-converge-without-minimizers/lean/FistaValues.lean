import Mathlib

open Filter Topology Finset

namespace FISTA

/-- Telescoping over `Ico`. -/
theorem sum_Ico_telescope (u : ℕ → ℝ) (N M : ℕ) (h : N ≤ M) :
    ∑ n ∈ Ico N M, (u (n+1) - u n) = u M - u N := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih => rw [sum_Ico_succ_top hM, ih]; ring

/-- The abstract real-sequence contradiction behind the FISTA value theorem. -/
theorem seq_contra (τ a R D : ℕ → ℝ) (κ γ : ℝ)
    (hτ1 : 1 ≤ τ 1) (hmono : ∀ n ≥ 1, τ n ≤ τ (n+1))
    (h39 : ∀ n ≥ 1, τ (n+1) ^ 2 - τ (n+1) ≤ τ n ^ 2)
    (hinc : ∀ n ≥ 1, τ (n+1) ≤ τ n + 1)
    (hD : ∀ n, 0 ≤ D n) (hR : ∀ n, 0 ≤ R n) (hκ : 0 < κ) (hγ : 0 < γ)
    (H1 : ∀ n ≥ 1, τ (n+1) ^ 2 * a (n+1) + R (n+1) ≤ (τ (n+1) ^ 2 - τ (n+1)) * a n + R n)
    (H2 : ∀ n ≥ 1, κ - D n / (2 * γ) ≤ a n)
    (H3 : Summable (fun n => D n / τ n)) : False := by
  -- τ ≥ 1
  have hτge : ∀ n ≥ 1, 1 ≤ τ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hτ1
    | succ n hn ih => exact ih.trans (hmono n hn)
  have hτpos : ∀ n ≥ 1, 0 < τ n := fun n hn => lt_of_lt_of_le one_pos (hτge n hn)
  have hτmono : ∀ n ≥ 1, ∀ m, n ≤ m → τ n ≤ τ m := by
    intro n hn m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact ih.trans (hmono m (le_trans hn hm))
  have hτub : ∀ n ≥ 1, τ n ≤ τ 1 + n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => have := hinc n hn; push_cast; linarith
  set c : ℕ → ℝ := fun n => τ n ^ 2 - τ (n+1) ^ 2 + τ (n+1) with hc
  have hc0 : ∀ n ≥ 1, 0 ≤ c n := fun n hn => by simp only [hc]; linarith [h39 n hn]
  have hc1 : ∀ n ≥ 1, c n ≤ τ (n+1) := fun n hn => by
    simp only [hc]; nlinarith [hmono n hn, hτge n hn]
  -- Step A: summation
  have stepA : ∀ N ≥ 1, ∀ M, N + 1 ≤ M →
      τ M ^ 2 * a M + ∑ n ∈ Ico (N+1) M, c n * a n + R M
        ≤ (τ (N+1) ^ 2 - τ (N+1)) * a N + R N := by
    intro N hN M hM
    induction M, hM using Nat.le_induction with
    | base => simpa using H1 N hN
    | succ M hM ih =>
      rw [sum_Ico_succ_top hM]
      have := H1 M (by omega)
      simp only [hc] at *
      nlinarith
  -- tail of the summable series
  set u : ℕ → ℝ := fun n => D n / τ n with hu
  have hu0 : ∀ n ≥ 1, 0 ≤ u n := fun n hn => div_nonneg (hD n) (hτpos n hn).le
  obtain ⟨N0, hN0⟩ : ∃ N0, ∀ N ≥ N0, ∀ M, ∑ n ∈ Ico N M, u n ≤ γ * κ / 2 := by
    have hlim : Tendsto (fun N => ∑' n, u (n + N)) atTop (𝓝 0) :=
      tendsto_sum_nat_add u
    obtain ⟨N0, hN0⟩ := (hlim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < γ * κ / 2))).exists_forall_of_atTop
    refine ⟨N0 + 1, fun N hN M => ?_⟩
    have hsN : Summable (fun n => u (n + N)) := (summable_nat_add_iff N).2 H3
    have key := hN0 N (by omega)
    by_cases hNM : N ≤ M
    · have : ∑ n ∈ Ico N M, u n = ∑ k ∈ range (M - N), u (k + N) := by
        rw [sum_Ico_eq_sum_range]; apply sum_congr rfl; intro k _; rw [add_comm]
      rw [this]
      refine le_trans (hsN.sum_le_tsum _ (fun k _ => hu0 (k + N) (by omega))) key.le
    · rw [Ico_eq_empty (by omega)]; simp; positivity
  -- fix N
  set N := max N0 1 with hNdef
  have hN1 : 1 ≤ N := le_max_right _ _
  have hNN0 : N0 ≤ N + 1 := by omega
  -- Step C/E: for large M, D M ≥ γκ/2
  set K := (τ (N+1) ^ 2 - τ (N+1)) * a N + R N with hK
  have bigD : ∀ M, N + 1 ≤ M → κ * (M - N - 1 : ℝ) / 2 ≥ K - κ * τ (N+1) ^ 2 + κ * τ (N+1) ^ 2 / 2 →
      γ * κ / 2 ≤ D M := by
    intro M hM hbig
    have hA := stepA N hN1 M hM
    have hMpos : 0 < τ M := hτpos M (by omega)
    -- lower bound on the sum
    have hlow : ∀ n ∈ Ico (N+1) M, c n * (κ - D n / (2 * γ)) ≤ c n * a n := fun n hn =>
      mul_le_mul_of_nonneg_left (H2 n (by simp at hn; omega)) (hc0 n (by simp at hn; omega))
    have hsum1 : ∑ n ∈ Ico (N+1) M, c n * (κ - D n / (2 * γ)) ≤ ∑ n ∈ Ico (N+1) M, c n * a n :=
      sum_le_sum hlow
    have hsplit : ∑ n ∈ Ico (N+1) M, c n * (κ - D n / (2 * γ)) =
        κ * ∑ n ∈ Ico (N+1) M, c n - (∑ n ∈ Ico (N+1) M, c n * D n) / (2 * γ) := by
      rw [mul_sum, sum_div, ← sum_sub_distrib]; apply sum_congr rfl; intro n _; ring
    -- sum of c
    have hcsum : ∑ n ∈ Ico (N+1) M, c n = τ (N+1) ^ 2 - τ M ^ 2 + ∑ n ∈ Ico (N+1) M, τ (n+1) := by
      have := sum_Ico_telescope (fun n => τ n ^ 2) (N+1) M hM
      show ∑ n ∈ Ico (N+1) M, (τ n ^ 2 - τ (n+1) ^ 2 + τ (n+1)) = _
      rw [sum_add_distrib]
      have e : ∑ n ∈ Ico (N+1) M, (τ n ^ 2 - τ (n+1) ^ 2) = -(∑ n ∈ Ico (N+1) M, (τ (n+1) ^ 2 - τ n ^ 2)) := by
        rw [← sum_neg_distrib]; apply sum_congr rfl; intro n _; ring
      rw [e, this]; ring
    -- P_M ≥ τ_M² - τ_{N+1}²
    have hP1 : τ M ^ 2 - τ (N+1) ^ 2 ≤ ∑ n ∈ Ico (N+1) M, τ (n+1) := by
      rw [← sum_Ico_telescope (fun n => τ n ^ 2) (N+1) M hM]
      apply sum_le_sum; intro n hn; simp at hn; have := h39 n (by omega); linarith
    have hP2 : (M - N - 1 : ℝ) ≤ ∑ n ∈ Ico (N+1) M, τ (n+1) := by
      have : ∑ n ∈ Ico (N+1) M, (1:ℝ) ≤ ∑ n ∈ Ico (N+1) M, τ (n+1) :=
        sum_le_sum fun n hn => hτge (n+1) (by simp at hn; omega)
      simp at this
      have hcast : ((M - (N+1) : ℕ) : ℝ) = (M : ℝ) - N - 1 := by
        rw [Nat.cast_sub hM]; push_cast; ring
      linarith [hcast ▸ this]
    -- c D bound
    have hcD : ∑ n ∈ Ico (N+1) M, c n * D n ≤ τ M ^ 2 * (γ * κ / 2) := by
      have h1 : ∀ n ∈ Ico (N+1) M, c n * D n ≤ τ M ^ 2 * u n := by
        intro n hn
        simp at hn
        have hn1 : 1 ≤ n := by omega
        have hτn := hτpos n hn1
        have hτle : τ (n+1) ≤ τ M := hτmono (n+1) (by omega) M (by omega)
        have hτn1 : τ n ≤ τ (n+1) := hmono n hn1
        have hcn := hc1 n hn1
        have hc0n := hc0 n hn1
        simp only [hu]
        rw [mul_div_assoc']
        rw [le_div_iff₀ hτn]
        have hDn := hD n
        calc c n * D n * τ n ≤ τ (n+1) * D n * τ (n+1) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hcn hDn) hτn1 hτn.le (mul_nonneg (by linarith) hDn)
          _ = τ (n+1) ^ 2 * D n := by ring
          _ ≤ τ M ^ 2 * D n := by
              apply mul_le_mul_of_nonneg_right _ hDn
              exact pow_le_pow_left₀ (by linarith) hτle 2
      calc ∑ n ∈ Ico (N+1) M, c n * D n ≤ ∑ n ∈ Ico (N+1) M, τ M ^ 2 * u n := sum_le_sum h1
        _ = τ M ^ 2 * ∑ n ∈ Ico (N+1) M, u n := by rw [mul_sum]
        _ ≤ τ M ^ 2 * (γ * κ / 2) := mul_le_mul_of_nonneg_left (hN0 (N+1) hNN0 M) (by positivity)
    have hRM := hR M
    have haM := H2 M (by omega)
    -- combine
    have hmain : κ * (τ (N+1) ^ 2 - τ M ^ 2 + ∑ n ∈ Ico (N+1) M, τ (n+1)) - τ M ^ 2 * (γ * κ / 2) / (2 * γ)
        ≤ K - τ M ^ 2 * (κ - D M / (2 * γ)) := by
      have e1 : κ * (τ (N+1) ^ 2 - τ M ^ 2 + ∑ n ∈ Ico (N+1) M, τ (n+1)) - τ M ^ 2 * (γ * κ / 2) / (2 * γ)
          ≤ ∑ n ∈ Ico (N+1) M, c n * a n := by
        rw [← hcsum]
        have : (∑ n ∈ Ico (N+1) M, c n * D n) / (2 * γ) ≤ τ M ^ 2 * (γ * κ / 2) / (2 * γ) :=
          div_le_div_of_nonneg_right hcD (by positivity)
        linarith [hsplit ▸ hsum1]
      have e2 : ∑ n ∈ Ico (N+1) M, c n * a n ≤ K - τ M ^ 2 * a M := by linarith
      have e3 : K - τ M ^ 2 * a M ≤ K - τ M ^ 2 * (κ - D M / (2 * γ)) := by
        have := mul_le_mul_of_nonneg_left haM (by positivity : (0:ℝ) ≤ τ M ^ 2); linarith
      linarith
    -- simplify: κ P ≤ K - κ τ_{N+1}² + τ_M² (γκ/2 + D_M)/(2γ)
    have hsimp : τ M ^ 2 * (γ * κ / 2) / (2 * γ) = τ M ^ 2 * κ / 4 := by field_simp; ring
    have hsimp2 : τ M ^ 2 * (κ - D M / (2 * γ)) = τ M ^ 2 * κ - τ M ^ 2 * D M / (2 * γ) := by ring
    rw [hsimp, hsimp2] at hmain
    -- κ P ≥ κ τ_M²/2 + (K - κ τ_{N+1}²) + ... using hP1, hP2, hbig
    have hPbig : κ * τ M ^ 2 / 2 + (K - κ * τ (N+1) ^ 2) ≤ κ * ∑ n ∈ Ico (N+1) M, τ (n+1) := by
      nlinarith
    have hfin : τ M ^ 2 * κ / 4 ≤ τ M ^ 2 * D M / (2 * γ) := by nlinarith
    have hτM2 : 0 < τ M ^ 2 := by positivity
    rw [mul_div_assoc] at hfin
    have h3 : κ / 4 ≤ D M / (2 * γ) := by
      have := (mul_le_mul_iff_of_pos_left hτM2).1 (by linarith [hfin] : τ M ^ 2 * (κ / 4) ≤ τ M ^ 2 * (D M / (2 * γ)))
      exact this
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  -- choose M1
  obtain ⟨M1, hM1⟩ : ∃ M1 : ℕ, ∀ M ≥ M1, N + 1 ≤ M ∧
      κ * (M - N - 1 : ℝ) / 2 ≥ K - κ * τ (N+1) ^ 2 + κ * τ (N+1) ^ 2 / 2 := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((K - κ * τ (N+1) ^ 2 + κ * τ (N+1) ^ 2 / 2) * 2 / κ + N + 1)
    refine ⟨max m (N+1), fun M hM => ⟨le_trans (le_max_right _ _) hM, ?_⟩⟩
    have hMm : (m : ℝ) ≤ M := by exact_mod_cast le_trans (le_max_left _ _) hM
    rw [ge_iff_le, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have : (K - κ * τ (N+1) ^ 2 + κ * τ (N+1) ^ 2 / 2) * 2 / κ ≤ M - N - 1 := by linarith
    rw [div_le_iff₀ hκ] at this
    linarith
  -- contradiction with harmonic series
  have hbound : ∀ M ≥ M1, (γ * κ / 2) * (1 / (τ 1 * ((M:ℝ) + 1))) ≤ u M := by
    intro M hM
    obtain ⟨hM1', hM2'⟩ := hM1 M hM
    have hDM := bigD M hM1' hM2'
    have hM1pos : 1 ≤ M := by omega
    have hτM := hτpos M hM1pos
    have hub := hτub M hM1pos
    simp only [hu]
    have h1 : τ M ≤ τ 1 * ((M:ℝ) + 1) := by nlinarith [hτ1, (Nat.cast_nonneg M : (0:ℝ) ≤ M)]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hτM]
    nlinarith [hD M]
  have hsum2 : Summable (fun M : ℕ => (γ * κ / 2) * (1 / (τ 1 * ((M:ℝ) + 1)))) := by
    have hs := (summable_nat_add_iff M1).2 H3
    have : Summable (fun k : ℕ => (γ * κ / 2) * (1 / (τ 1 * (((k + M1 : ℕ):ℝ) + 1)))) :=
      Summable.of_nonneg_of_le (fun k => by
          have : (0:ℝ) < τ 1 * (((k + M1 : ℕ):ℝ) + 1) := by positivity
          positivity)
        (fun k => hbound (k + M1) (by omega)) hs
    exact (summable_nat_add_iff M1).1 this
  have hharm : Summable (fun M : ℕ => 1 / ((M:ℝ) + 1)) := by
    have h := hsum2.mul_left (2 * τ 1 / (γ * κ))
    refine h.congr (fun M => ?_)
    have : (0:ℝ) < τ 1 := by linarith
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (by simpa using hharm))

open scoped RealInnerProductSpace
open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Derivative of `f` along a line. -/
theorem line_deriv {f : E → ℝ} {gf : E → E} (hgrad : ∀ x, HasGradientAt f (gf x) x)
    (y d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (y + s • d)) ⟪gf (y + t • d), d⟫ t := by
  have h1 : HasDerivAt (fun s : ℝ => y + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add y
  have h2 := (hgrad (y + t • d)).hasFDerivAt.comp_hasDerivAt t h1
  simpa [Function.comp_def, toDual_apply_apply] using h2

/-- Descent lemma for a `β`-Lipschitz gradient. -/
theorem descent {f : E → ℝ} {gf : E → E} {β : ℝ} (hgrad : ∀ x, HasGradientAt f (gf x) x)
    (hlip : ∀ x y, ‖gf x - gf y‖ ≤ β * ‖x - y‖) (y x : E) :
    f x ≤ f y + ⟪gf y, x - y⟫ + β / 2 * ‖x - y‖ ^ 2 := by
  set d := x - y
  let ψ : ℝ → ℝ := fun t => f (y + t • d) - t * ⟪gf y, d⟫ - β * t ^ 2 * ‖d‖ ^ 2 / 2
  have hψ : ∀ t, HasDerivAt ψ (⟪gf (y + t • d), d⟫ - ⟪gf y, d⟫ - β * t * ‖d‖ ^ 2) t := by
    intro t
    have h1 := line_deriv hgrad y d t
    have h2 : HasDerivAt (fun s : ℝ => s * ⟪gf y, d⟫) ⟪gf y, d⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gf y, d⟫
    have h3 : HasDerivAt (fun s : ℝ => β * s ^ 2 * ‖d‖ ^ 2 / 2) (β * t * ‖d‖ ^ 2) t := by
      have := (((hasDerivAt_pow 2 t).const_mul β).mul_const (‖d‖ ^ 2)).div_const 2
      convert this using 1; push_cast; ring
    exact (h1.sub h2).sub h3
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope ψ _ (zero_lt_one)
    (fun t _ => (hψ t).continuousAt.continuousWithinAt) (fun t _ => hψ t)
  have hneg : ⟪gf (y + c • d), d⟫ - ⟪gf y, d⟫ - β * c * ‖d‖ ^ 2 ≤ 0 := by
    rw [← inner_sub_left]
    have h1 := real_inner_le_norm (gf (y + c • d) - gf y) d
    have h2 := hlip (y + c • d) y
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc.1] at h2
    have h3 : ‖gf (y + c • d) - gf y‖ * ‖d‖ ≤ β * (c * ‖d‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    nlinarith
  rw [hcd] at hneg
  simp only [ψ, zero_smul, add_zero, one_smul, zero_mul, sub_zero, one_pow, mul_one] at hneg
  have : y + d = x := by simp [d]
  rw [this] at hneg
  simp at hneg
  nlinarith

/-- Gradient inequality for a convex differentiable function. -/
theorem grad_le {f : E → ℝ} {gf : E → E} (hfc : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x, HasGradientAt f (gf x) x) (y u : E) :
    f y + ⟪gf y, u - y⟫ ≤ f u := by
  set d := u - y
  let φ : ℝ → ℝ := fun s => f (y + s • d)
  have hφc : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun a _ b _ p q hp hq hpq => ?_⟩
    have e : y + (p * a + q * b) • d = p • (y + a • d) + q • (y + b • d) := by
      have hy : p • y + q • y = y := by rw [← add_smul, hpq, one_smul]
      rw [add_smul, smul_add, smul_add, smul_smul, smul_smul]
      nth_rewrite 1 [← hy]
      abel
    simp only [φ, smul_eq_mul]
    rw [e]
    exact hfc.2 (Set.mem_univ _) (Set.mem_univ _) hp hq hpq
  have hd := line_deriv hgrad y d 0
  rw [zero_smul, add_zero] at hd
  have := hφc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hd
  rw [slope_def_field] at this
  have e2 : y + (1:ℝ) • d = u := by simp [d]
  simp only [φ, e2, zero_smul, add_zero, sub_zero, div_one] at this
  linarith

omit [CompleteSpace E] in
/-- Optimality of the prox point. -/
theorem prox_opt {D : Set E} (hD : Convex ℝ D) {g : E → ℝ} (hgc : ConvexOn ℝ D g)
    {γ : ℝ} (hγ : 0 < γ) {v p : E} (hp : p ∈ D)
    (hmin : ∀ u ∈ D, g p + ‖p - v‖ ^ 2 / (2 * γ) ≤ g u + ‖u - v‖ ^ 2 / (2 * γ))
    (u : E) (hu : u ∈ D) : g p ≤ g u + ⟪p - v, u - p⟫ / γ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set A := ‖u - p‖ ^ 2
  set t : ℝ := min 1 (ε * γ / (A + 1)) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htA : t * A ≤ ε * γ := by
    have h1 : t ≤ ε * γ / (A + 1) := min_le_right _ _
    have hA : 0 ≤ A := by positivity
    calc t * A ≤ (ε * γ / (A + 1)) * A := mul_le_mul_of_nonneg_right h1 hA
      _ ≤ ε * γ := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [hε, hγ]
  set w := p + t • (u - p)
  have hw : w ∈ D := by
    have : w = (1 - t) • p + t • u := by simp only [w]; module
    rw [this]; exact hD hp hu (by linarith) ht0.le (by ring)
  have hgw : g w ≤ (1 - t) * g p + t * g u := by
    have : w = (1 - t) • p + t • u := by simp only [w]; module
    rw [this]; exact hgc.2 hp hu (by linarith) ht0.le (by ring)
  have hm := hmin w hw
  have hexp : ‖w - v‖ ^ 2 = ‖p - v‖ ^ 2 + 2 * t * ⟪p - v, u - p⟫ + t ^ 2 * A := by
    have : w - v = (p - v) + t • (u - p) := by simp only [w]; abel
    rw [this, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [hexp] at hm
  -- t (g p - g u) ≤ (2t⟪⟫ + t² A)/(2γ)
  have key : t * (g p - g u) ≤ t * (⟪p - v, u - p⟫ / γ + t * A / (2 * γ)) := by
    have : t * (g p - g u) ≤ (2 * t * ⟪p - v, u - p⟫ + t ^ 2 * A) / (2 * γ) := by
      have e : (‖p - v‖ ^ 2 + 2 * t * ⟪p - v, u - p⟫ + t ^ 2 * A) / (2 * γ) =
          ‖p - v‖ ^ 2 / (2 * γ) + (2 * t * ⟪p - v, u - p⟫ + t ^ 2 * A) / (2 * γ) := by ring
      linarith
    calc t * (g p - g u) ≤ (2 * t * ⟪p - v, u - p⟫ + t ^ 2 * A) / (2 * γ) := this
      _ = t * (⟪p - v, u - p⟫ / γ + t * A / (2 * γ)) := by field_simp
  have key2 := le_of_mul_le_mul_left key ht0
  have : t * A / (2 * γ) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- The one-step forward–backward inequality. -/
theorem fb_step {f : E → ℝ} {gf : E → E} {β : ℝ} (hfc : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x, HasGradientAt f (gf x) x) (hlip : ∀ x y, ‖gf x - gf y‖ ≤ β * ‖x - y‖)
    {D : Set E} (hD : Convex ℝ D) {g : E → ℝ} (hgc : ConvexOn ℝ D g)
    {γ : ℝ} (hγ : 0 < γ) (hγβ : γ * β ≤ 1) {y p : E} (hp : p ∈ D)
    (hmin : ∀ u ∈ D, g p + ‖p - (y - γ • gf y)‖ ^ 2 / (2 * γ) ≤
      g u + ‖u - (y - γ • gf y)‖ ^ 2 / (2 * γ))
    (u : E) (hu : u ∈ D) :
    f p + g p + ‖p - u‖ ^ 2 / (2 * γ) ≤ f u + g u + ‖y - u‖ ^ 2 / (2 * γ) := by
  have h1 := prox_opt hD hgc hγ hp hmin u hu
  have h2 := descent hgrad hlip y p
  have h3 := grad_le hfc hgrad y u
  have hβ : β / 2 * ‖p - y‖ ^ 2 ≤ ‖p - y‖ ^ 2 / (2 * γ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    have := sq_nonneg ‖p - y‖
    nlinarith
  have e1 : ⟪p - (y - γ • gf y), u - p⟫ / γ = ⟪p - y, u - p⟫ / γ + ⟪gf y, u - p⟫ := by
    rw [show p - (y - γ • gf y) = (p - y) + γ • gf y by abel, inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    field_simp
  have e2 : ‖y - u‖ ^ 2 = ‖p - y‖ ^ 2 + 2 * ⟪p - y, u - p⟫ + ‖p - u‖ ^ 2 := by
    rw [show y - u = -(p - y) + (p - u) by abel, norm_add_sq_real, norm_neg, inner_neg_left]
    rw [show u - p = -(p - u) by abel, inner_neg_right]
  have e3 : ⟪gf y, p - y⟫ + ⟪gf y, u - p⟫ = ⟪gf y, u - y⟫ := by
    rw [← inner_add_right]; congr 1; abel_nf
  rw [e2]
  have e4 : (‖p - y‖ ^ 2 + 2 * ⟪p - y, u - p⟫ + ‖p - u‖ ^ 2) / (2 * γ) =
      ‖p - y‖ ^ 2 / (2 * γ) + ⟪p - y, u - p⟫ / γ + ‖p - u‖ ^ 2 / (2 * γ) := by
    field_simp
  rw [e4]
  rw [e1] at h1
  linarith

/-- From the paper's condition (39): the two consequences used. -/
theorem tau_facts {t t' : ℝ} (ht : 1 ≤ t) (htt : t ≤ t')
    (h : t' ≤ (1 + Real.sqrt (1 + 4 * t ^ 2)) / 2) :
    t' ^ 2 - t' ≤ t ^ 2 ∧ t' ≤ t + 1 := by
  have hs : 2 * t' - 1 ≤ Real.sqrt (1 + 4 * t ^ 2) := by linarith
  have hsq : (2 * t' - 1) ^ 2 ≤ 1 + 4 * t ^ 2 := by
    have h0 : 0 ≤ 2 * t' - 1 := by linarith
    have := Real.sq_sqrt (show (0:ℝ) ≤ 1 + 4 * t ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg (1 + 4 * t ^ 2)]
  refine ⟨by nlinarith, ?_⟩
  by_contra hc
  push Not at hc
  nlinarith

/-- **FISTA values converge to the infimum, with no minimizer assumed.**
`f` convex with `β`-Lipschitz gradient on a real Hilbert space, `g` convex on its (convex) domain `D`,
`x n` a minimiser of the prox objective at `y n - γ ∇f (y n)`, `y` the FISTA extrapolation, and `τ`
nondecreasing with `τ 1 ≥ 1` satisfying (39). Then for every `z ∈ D` and `ε > 0`, eventually
`h (x n) < h z + ε`; so `h (x n) → inf_D h`, which may be `-∞`. -/
theorem fista_values {f : E → ℝ} {gf : E → E} {β : ℝ} (hfc : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x, HasGradientAt f (gf x) x) (hlip : ∀ x y, ‖gf x - gf y‖ ≤ β * ‖x - y‖)
    {D : Set E} (hD : Convex ℝ D) {g : E → ℝ} (hgc : ConvexOn ℝ D g)
    {γ : ℝ} (hγ : 0 < γ) (hγβ : γ * β ≤ 1)
    (x y : ℕ → E) (τ : ℕ → ℝ)
    (hxD : ∀ n ≥ 1, x n ∈ D)
    (hprox : ∀ n ≥ 1, ∀ u ∈ D, g (x n) + ‖x n - (y n - γ • gf (y n))‖ ^ 2 / (2 * γ) ≤
      g u + ‖u - (y n - γ • gf (y n))‖ ^ 2 / (2 * γ))
    (hy : ∀ n ≥ 1, y (n+1) = x n + ((τ n - 1) / τ (n+1)) • (x n - x (n-1)))
    (hτ1 : 1 ≤ τ 1) (hmono : ∀ n ≥ 1, τ n ≤ τ (n+1))
    (h39 : ∀ n ≥ 1, τ (n+1) ≤ (1 + Real.sqrt (1 + 4 * τ n ^ 2)) / 2)
    (z : E) (hz : z ∈ D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, f (x n) + g (x n) < f z + g z + ε := by
  set h : E → ℝ := fun v => f v + g v with hh
  have hτge : ∀ n ≥ 1, 1 ≤ τ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hτ1
    | succ n hn ih => exact ih.trans (hmono n hn)
  have hτpos : ∀ n ≥ 1, 0 < τ n := fun n hn => lt_of_lt_of_le one_pos (hτge n hn)
  have hstep : ∀ n ≥ 1, ∀ u ∈ D, h (x (n+1)) + ‖x (n+1) - u‖ ^ 2 / (2 * γ) ≤
      h u + ‖y (n+1) - u‖ ^ 2 / (2 * γ) := fun n hn u hu =>
    fb_step hfc hgrad hlip hD hgc hγ hγβ (hxD (n+1) (by omega)) (hprox (n+1) (by omega)) u hu
  have hconv : ∀ a ∈ D, ∀ b ∈ D, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      h ((1 - s) • a + s • b) ≤ (1 - s) * h a + s * h b := by
    intro a ha b hb s hs0 hs1
    have h1 := hfc.2 (Set.mem_univ a) (Set.mem_univ b) (by linarith : 0 ≤ 1 - s) hs0 (by ring)
    have h2 := hgc.2 ha hb (by linarith : 0 ≤ 1 - s) hs0 (by ring)
    simp only [smul_eq_mul] at h1 h2
    simp only [hh]; linarith
  set Dd : ℕ → ℝ := fun n => ‖x n - x (n-1)‖ ^ 2 with hDd
  set σ : ℕ → ℝ := fun n => h (x n) + Dd n / (2 * γ) with hσ
  -- sufficient decrease
  have hdesc : ∀ n ≥ 1, σ (n+1) + (Dd n / τ n) / (2 * γ) ≤ σ n := by
    intro n hn
    have k := hstep n hn (x n) (hxD n hn)
    set t := τ n; set t' := τ (n+1)
    set α := (t - 1) / t'
    have ht := hτge n hn
    have htt : t ≤ t' := hmono n hn
    have ht'0 : 0 < t' := by linarith
    have hα0 : 0 ≤ α := div_nonneg (by linarith) ht'0.le
    have hαt' : α * t' = t - 1 := by simp only [α]; field_simp
    have hα1 : α * t ≤ t - 1 := by nlinarith
    have hα2 : α ≤ 1 := by nlinarith
    have hαsq : α ^ 2 * t ≤ t - 1 := by nlinarith
    have e : y (n+1) - x n = α • (x n - x (n-1)) := by rw [hy n hn]; abel
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at k
    have e2 : n + 1 - 1 = n := by omega
    simp only [σ, Dd, e2]
    set A := ‖x n - x (n-1)‖ ^ 2
    have hA : 0 ≤ A := sq_nonneg _
    have key : A / t + α ^ 2 * A ≤ A := by
      rw [div_add' _ _ _ (by linarith), div_le_iff₀ (by linarith)]; nlinarith
    have e3 : A / t / (2 * γ) + α ^ 2 * A / (2 * γ) = (A / t + α ^ 2 * A) / (2 * γ) := by ring
    have e4 := div_le_div_of_nonneg_right key (by positivity : (0:ℝ) ≤ 2 * γ)
    linarith
  have hanti : ∀ N ≥ 1, ∀ m ≥ N, σ m ≤ σ N := by
    intro N hN m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have := hdesc m (by omega)
      have : 0 ≤ Dd m / τ m / (2 * γ) :=
        div_nonneg (div_nonneg (sq_nonneg _) (hτpos m (by omega)).le) (by positivity)
      linarith
  by_cases hex : ∃ N ≥ 1, σ N < h z + ε
  · obtain ⟨N, hN, hσN⟩ := hex
    filter_upwards [eventually_ge_atTop N] with m hm
    have h1 := hanti N hN m hm
    have h2 : 0 ≤ Dd m / (2 * γ) := div_nonneg (sq_nonneg _) (by positivity)
    have : h (x m) ≤ σ m := by simp only [σ]; linarith
    show h (x m) < h z + ε
    linarith
  · exfalso
    push Not at hex
    set a : ℕ → ℝ := fun n => h (x n) - h z
    set R : ℕ → ℝ := fun n => ‖x (n-1) + τ n • (x n - x (n-1)) - z‖ ^ 2 / (2 * γ)
    refine seq_contra τ a R Dd ε γ hτ1 hmono
      (fun n hn => (tau_facts (hτge n hn) (hmono n hn) (h39 n hn)).1)
      (fun n hn => (tau_facts (hτge n hn) (hmono n hn) (h39 n hn)).2)
      (fun n => sq_nonneg _) (fun n => div_nonneg (sq_nonneg _) (by positivity)) hε hγ
      ?_ ?_ ?_
    · -- Lyapunov inequality
      intro n hn
      set t := τ n; set t' := τ (n+1)
      have ht := hτge n hn
      have ht' : 1 ≤ t' := ht.trans (hmono n hn)
      set s := 1 / t'
      have hts : t' * s = 1 := by simp only [s]; field_simp
      have hs0 : 0 ≤ s := by positivity
      have hs1 : s ≤ 1 := by simp only [s]; rw [div_le_one (by linarith)]; exact ht'
      set u := (1 - s) • x n + s • z
      have hu : u ∈ D := hD (hxD n hn) hz (by linarith) hs0 (by ring)
      have k := hstep n hn u hu
      have hcv := hconv (x n) (hxD n hn) z hz s hs0 hs1
      have e2 : n + 1 - 1 = n := by omega
      have i1 : t' • (x (n+1) - u) = x n + t' • (x (n+1) - x n) - z := by
        simp only [u]
        rw [smul_sub, smul_add, smul_smul, smul_smul, mul_sub, mul_one, hts]
        module
      have hαt' : t' * ((t - 1) / t') = t - 1 := by field_simp
      have i2 : t' • (y (n+1) - u) = x (n-1) + t • (x n - x (n-1)) - z := by
        rw [hy n hn]; simp only [u]
        rw [smul_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_sub, mul_one,
          hts, hαt']
        module
      have n1 : t' ^ 2 * ‖x (n+1) - u‖ ^ 2 = ‖x n + t' • (x (n+1) - x n) - z‖ ^ 2 := by
        rw [← i1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have n2 : t' ^ 2 * ‖y (n+1) - u‖ ^ 2 = ‖x (n-1) + t • (x n - x (n-1)) - z‖ ^ 2 := by
        rw [← i2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have k2 := mul_le_mul_of_nonneg_left k (sq_nonneg t')
      have hcv2 : t' ^ 2 * h u ≤ (t' ^ 2 - t') * h (x n) + t' * h z := by
        calc t' ^ 2 * h u ≤ t' ^ 2 * ((1 - s) * h (x n) + s * h z) :=
              mul_le_mul_of_nonneg_left hcv (sq_nonneg t')
          _ = t' ^ 2 * h (x n) - t' * (t' * s) * h (x n) + t' * (t' * s) * h z := by ring
          _ = (t' ^ 2 - t') * h (x n) + t' * h z := by rw [hts]; ring
      simp only [a, R, e2]
      have f1 : t' ^ 2 * (h (x (n+1)) + ‖x (n+1) - u‖ ^ 2 / (2 * γ)) =
          t' ^ 2 * h (x (n+1)) + ‖x n + t' • (x (n+1) - x n) - z‖ ^ 2 / (2 * γ) := by
        rw [← n1]; ring
      have f2 : t' ^ 2 * (h u + ‖y (n+1) - u‖ ^ 2 / (2 * γ)) =
          t' ^ 2 * h u + ‖x (n-1) + t • (x n - x (n-1)) - z‖ ^ 2 / (2 * γ) := by
        rw [← n2]; ring
      rw [f1, f2] at k2
      nlinarith
    · intro n hn
      have := hex n hn
      simp only [σ] at this
      simp only [a]
      linarith
    · -- summability
      have hnn : ∀ n, 0 ≤ Dd n / τ n := by
        intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [Dd]
        · exact div_nonneg (sq_nonneg _) (hτpos n hn).le
      have hpart : ∀ N ≥ 1, σ N + (∑ i ∈ Finset.range N, Dd i / τ i) / (2 * γ) ≤ σ 1 := by
        intro N hN
        induction N, hN using Nat.le_induction with
        | base => simp [Dd]
        | succ N hN ih =>
          rw [Finset.sum_range_succ]
          have := hdesc N hN
          have e : (∑ i ∈ Finset.range N, Dd i / τ i + Dd N / τ N) / (2 * γ) =
              (∑ i ∈ Finset.range N, Dd i / τ i) / (2 * γ) + Dd N / τ N / (2 * γ) := by ring
          linarith
      refine summable_of_sum_range_le hnn (c := 2 * γ * (σ 1 - (h z + ε))) ?_
      intro N
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp; have := hex 1 le_rfl; nlinarith
      · have h1 := hpart N hN
        have h2 := hex N hN
        have h3 : (∑ i ∈ Finset.range N, Dd i / τ i) / (2 * γ) ≤ σ 1 - (h z + ε) := by linarith
        rwa [div_le_iff₀ (by positivity), mul_comm] at h3

/-- Corollary: if `h` is bounded below on `D ≠ ∅`, then `h (x n) → inf_D h`. -/
theorem fista_tendsto_inf {f : E → ℝ} {gf : E → E} {β : ℝ} (hfc : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x, HasGradientAt f (gf x) x) (hlip : ∀ x y, ‖gf x - gf y‖ ≤ β * ‖x - y‖)
    {D : Set E} (hD : Convex ℝ D) {g : E → ℝ} (hgc : ConvexOn ℝ D g)
    {γ : ℝ} (hγ : 0 < γ) (hγβ : γ * β ≤ 1)
    (x y : ℕ → E) (τ : ℕ → ℝ)
    (hxD : ∀ n ≥ 1, x n ∈ D)
    (hprox : ∀ n ≥ 1, ∀ u ∈ D, g (x n) + ‖x n - (y n - γ • gf (y n))‖ ^ 2 / (2 * γ) ≤
      g u + ‖u - (y n - γ • gf (y n))‖ ^ 2 / (2 * γ))
    (hy : ∀ n ≥ 1, y (n+1) = x n + ((τ n - 1) / τ (n+1)) • (x n - x (n-1)))
    (hτ1 : 1 ≤ τ 1) (hmono : ∀ n ≥ 1, τ n ≤ τ (n+1))
    (h39 : ∀ n ≥ 1, τ (n+1) ≤ (1 + Real.sqrt (1 + 4 * τ n ^ 2)) / 2)
    (hne : D.Nonempty) (hbdd : BddBelow ((fun v => f v + g v) '' D)) :
    Tendsto (fun n => f (x n) + g (x n)) atTop (𝓝 (sInf ((fun v => f v + g v) '' D))) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact lt_of_lt_of_le hb (csInf_le hbdd ⟨x n, hxD n hn, rfl⟩)
  · intro b hb
    obtain ⟨_, ⟨z, hz, rfl⟩, hzb⟩ := exists_lt_of_csInf_lt (hne.image _) hb
    have := fista_values hfc hgrad hlip hD hgc hγ hγβ x y τ hxD hprox hy hτ1 hmono h39 z hz
      (b - (f z + g z)) (by simp only at hzb; linarith)
    filter_upwards [this] with n hn
    linarith

/-- Corollary: if `h` is unbounded below on `D`, then `h (x n) → -∞`. -/
theorem fista_tendsto_atBot {f : E → ℝ} {gf : E → E} {β : ℝ} (hfc : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x, HasGradientAt f (gf x) x) (hlip : ∀ x y, ‖gf x - gf y‖ ≤ β * ‖x - y‖)
    {D : Set E} (hD : Convex ℝ D) {g : E → ℝ} (hgc : ConvexOn ℝ D g)
    {γ : ℝ} (hγ : 0 < γ) (hγβ : γ * β ≤ 1)
    (x y : ℕ → E) (τ : ℕ → ℝ)
    (hxD : ∀ n ≥ 1, x n ∈ D)
    (hprox : ∀ n ≥ 1, ∀ u ∈ D, g (x n) + ‖x n - (y n - γ • gf (y n))‖ ^ 2 / (2 * γ) ≤
      g u + ‖u - (y n - γ • gf (y n))‖ ^ 2 / (2 * γ))
    (hy : ∀ n ≥ 1, y (n+1) = x n + ((τ n - 1) / τ (n+1)) • (x n - x (n-1)))
    (hτ1 : 1 ≤ τ 1) (hmono : ∀ n ≥ 1, τ n ≤ τ (n+1))
    (h39 : ∀ n ≥ 1, τ (n+1) ≤ (1 + Real.sqrt (1 + 4 * τ n ^ 2)) / 2)
    (hunb : ¬ BddBelow ((fun v => f v + g v) '' D)) :
    Tendsto (fun n => f (x n) + g (x n)) atTop atBot := by
  rw [tendsto_atBot]
  intro b
  rw [not_bddBelow_iff] at hunb
  obtain ⟨_, ⟨z, hz, rfl⟩, hzb⟩ := hunb b
  have := fista_values hfc hgrad hlip hD hgc hγ hγβ x y τ hxD hprox hy hτ1 hmono h39 z hz
    (b - (f z + g z)) (by simp only at hzb; linarith)
  filter_upwards [this] with n hn
  linarith

end FISTA
#print axioms FISTA.fista_values
#print axioms FISTA.fista_tendsto_inf
#print axioms FISTA.fista_tendsto_atBot
