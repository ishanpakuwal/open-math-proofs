import Mathlib

/-!
# The free energy identity of the principal chiral field at finite N

Mariño and Reis, "Renormalons in integrable field theories" (arXiv:1909.12134), Eq. (2.102):
"We do not have an analytic proof of this identity". `PCF.main` proves it for every `N ≥ 2`.

AI-assisted proof (Claude).
-/
open Real Filter Topology Finset
namespace PCF

/-- The digamma function `ψ = Γ'/Γ` on the real line. -/
noncomputable def psi (x : ℝ) : ℝ := logDeriv Real.Gamma x

lemma psi_eq {x : ℝ} (hx : 0 < x) : psi x = deriv (log ∘ Gamma) x := by
  rw [psi, logDeriv_apply, Function.comp_def, deriv.log (differentiableAt_Gamma (fun m => by
    have : (0:ℝ) ≤ m := m.cast_nonneg
    linarith)) (Gamma_pos_of_pos hx).ne']

lemma logG_rec {x : ℝ} (hx : 0 < x) :
    (log ∘ Gamma) (x + 1) = (log ∘ Gamma) x + log x := by
  simp only [Function.comp_apply, Gamma_add_one hx.ne',
    log_mul hx.ne' (Gamma_pos_of_pos hx).ne', add_comm]

lemma logG_diff {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (log ∘ Gamma) x := by
  have h : ∀ m : ℕ, x ≠ -m := fun m => by
    have : (0:ℝ) ≤ m := m.cast_nonneg
    linarith
  exact (differentiableAt_Gamma h).log (Gamma_ne_zero h)

lemma psi_add_one {x : ℝ} (hx : 0 < x) : psi (x + 1) = psi x + 1 / x := by
  rw [psi_eq hx, psi_eq (by linarith), ← deriv_comp_add_const, one_div, ← deriv_log,
    ← deriv_add (logG_diff hx) (differentiableAt_log hx.ne')]
  apply EventuallyEq.deriv_eq
  filter_upwards [eventually_gt_nhds hx] with y hy using logG_rec hy

lemma psi_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    psi (x + n) = psi x + ∑ k ∈ range n, 1 / (x + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, ← psi_add_one (by positivity)]
    push_cast; ring_nf

lemma psi_lb {x : ℝ} (hx : 0 < x) : log x ≤ psi (x + 1) := by
  rw [psi_eq (by linarith)]
  refine (le_of_eq ?_).trans <| convexOn_log_Gamma.slope_le_deriv (Set.mem_Ioi.mpr hx)
      (Set.mem_Ioi.mpr (by linarith : (0:ℝ) < x + 1)) (by linarith) (logG_diff (by linarith))
  rw [slope_def_field, show x + 1 - x = (1 : ℝ) by ring, div_one, logG_rec hx, add_sub_cancel_left]

lemma psi_ub {x : ℝ} (hx : 0 < x) : psi x ≤ log x := by
  rw [psi_eq hx]
  refine (convexOn_log_Gamma.deriv_le_slope (Set.mem_Ioi.mpr hx)
      (Set.mem_Ioi.mpr (by linarith : (0:ℝ) < x + 1)) (by linarith) (logG_diff hx)).trans
      (le_of_eq ?_)
  rw [slope_def_field, show x + 1 - x = (1 : ℝ) by ring, div_one, logG_rec hx, add_sub_cancel_left]

/-- `ψ(x) = lim (log n - ∑_{k<n} 1/(x+k))`. -/
lemma psi_lim {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => ∑ k ∈ range n, 1 / (x + k) - log n) atTop (𝓝 (- psi x)) := by
  have h1 : Tendsto (fun n : ℕ => log ((n:ℝ) + x) - log n) atTop (𝓝 0) :=
    (tendsto_log_comp_add_sub_log x).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => log ((n:ℝ) + (x - 1)) - log n) atTop (𝓝 0) :=
    (tendsto_log_comp_add_sub_log (x-1)).comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => psi (x + n) - log n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have := psi_lb (x := (n:ℝ) + (x-1)) (by linarith)
      rw [show (n:ℝ) + (x-1) + 1 = x + n by ring] at this
      linarith
    · filter_upwards with n
      have := psi_ub (x := x + n) (by positivity)
      rw [add_comm x] at this ⊢
      linarith
  have h4 := h3.sub_const (psi x)
  rw [zero_sub] at h4
  refine h4.congr fun n => ?_
  rw [psi_add_nat hx]; ring

/-- The Fourier series `∑ cos(k c)/k = -log ‖1 - e^{ic}‖`, as a limit of partial sums. -/
lemma cos_series {c : ℝ} (hc : Complex.exp (c * Complex.I) ≠ 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ range n, cos ((k + 1) * c) / (k + 1)) atTop
      (𝓝 (- log ‖1 - Complex.exp (c * Complex.I)‖)) := by
  set w := Complex.exp (c * Complex.I) with hw
  have hwn : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I c
  have hw1 : (1:ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  have hcau : CauchySeq fun n => ∑ i ∈ range n, (1 / ((i:ℝ) + 1)) • w ^ (i + 1) := by
    refine Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded (b := 2 / ‖w - 1‖) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat ?_
    · intro a b hab
      have : (a:ℝ) ≤ b := by exact_mod_cast hab
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · intro n
      simp_rw [pow_succ]
      rw [← sum_mul, geom_sum_eq hc, norm_mul, hwn, mul_one, norm_div]
      gcongr
      calc ‖w ^ n - 1‖ ≤ ‖w ^ n‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hwn]; norm_num
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcau
  have hl' : Tendsto (fun n => ∑ i ∈ range n, (w ^ i / i : ℂ)) atTop (𝓝 l) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hl.congr fun n => ?_
    rw [sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul]; push_cast; ring
  have hab := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hl'
  rw [tendsto_map'_iff] at hab
  have hlog : Tendsto (fun x : ℝ => - log ‖1 - (x:ℂ) * w‖) (𝓝[<] 1)
      (𝓝 (- log ‖1 - w‖)) := by
    have : ContinuousAt (fun x : ℝ => - log ‖1 - (x:ℂ) * w‖) 1 := by
      refine ContinuousAt.neg (ContinuousAt.log (by fun_prop) ?_)
      simpa using hw1
    have h := this.tendsto
    simp only [Complex.ofReal_one, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hre : l.re = - log ‖1 - w‖ := by
    refine tendsto_nhds_unique (((Complex.continuous_re.tendsto l).comp hab)) (hlog.congr' ?_)
    have : Set.Ioo (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT one_pos
    filter_upwards [this] with x hx
    have hxn : ‖(x:ℂ) * w‖ < 1 := by
      rw [norm_mul, hwn, mul_one, Complex.norm_real, norm_eq_abs, abs_of_pos hx.1]; exact hx.2
    have := (Complex.hasSum_taylorSeries_neg_log hxn).tsum_eq
    simp only [Function.comp_apply]
    rw [show (fun n : ℕ => w ^ n / (n:ℂ) * (x:ℂ) ^ n) = fun n : ℕ => ((x:ℂ) * w) ^ n / n by
      ext n; rw [mul_pow]; ring, this, Complex.neg_re, Complex.log_re]
  rw [← hre]
  refine ((Complex.continuous_re.tendsto l).comp hl).congr fun n => ?_
  simp only [Function.comp_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.real_smul, Complex.re_ofReal_mul, hw, ← Complex.exp_nat_mul,
    show ((i + 1 : ℕ) : ℂ) * (c * Complex.I) = (((i + 1) * c : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  ring

lemma exp_ne_one {M j : ℕ} (hj : 0 < j) (hjM : j < M) :
    Complex.exp (((2 * π * j / M : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h2 : ((2 * π * j / M : ℝ) : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
    have := mul_right_cancel₀ Complex.I_ne_zero (hn.trans (by ring : _ = (n * (2 * π) : ℂ) * Complex.I))
    rw [this]; push_cast; ring
  have h3 : 2 * π * j / M = n * (2 * π) := by exact_mod_cast h2
  have h4 : (j:ℝ) = n * M := by
    field_simp at h3; linarith
  have h5 : (j:ℤ) = n * M := by exact_mod_cast h4
  have : (M:ℤ) ∣ j := ⟨n, by rw [h5]; ring⟩
  have := Nat.le_of_dvd hj (by exact_mod_cast this)
  omega

lemma norm_one_sub {M j : ℕ} (hjM : j ≤ M) :
    ‖1 - Complex.exp (((2 * π * j / M : ℝ) : ℂ) * Complex.I)‖ = 2 * sin (π * j / M) := by
  rw [norm_sub_rev, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, norm_eq_abs,
    show 2 * π * j / M / 2 = π * j / M by ring, abs_of_nonneg]
  have : π * j / M ≤ π := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp [pi_pos.le]
    have : (0:ℝ) < M := by exact_mod_cast h
    rw [div_le_iff₀ this]
    have : (j:ℝ) ≤ M := by exact_mod_cast hjM
    nlinarith [pi_pos]
  have := sin_nonneg_of_nonneg_of_le_pi (by positivity) this
  linarith

/-- Orthogonality of the cosines. -/
lemma cos_orth {M : ℕ} (hM : 0 < M) (n : ℕ) :
    ∑ j ∈ range M, cos (n * (2 * π * j / M)) = if M ∣ n then (M:ℝ) else 0 := by
  have hM' : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set z := Complex.exp (2 * π * Complex.I * (n / M)) with hz
  have key : ∀ j : ℕ, cos (n * (2 * π * j / M)) = (z ^ j).re := by
    intro j
    rw [hz, ← Complex.exp_nat_mul,
      show (j:ℂ) * (2 * π * Complex.I * (n / M)) = ((n * (2 * π * j / M) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
  simp_rw [key]
  rw [← Complex.re_sum]
  have hp := Complex.isPrimitiveRoot_exp M hM.ne'
  have hz' : z = Complex.exp (2 * π * Complex.I / M) ^ n := by
    rw [hz, ← Complex.exp_nat_mul]; congr 1; ring
  split_ifs with h
  · have : z = 1 := by rw [hz', hp.pow_eq_one_iff_dvd]; exact h
    simp [this]
  · have h1 : z ≠ 1 := by rw [hz', Ne, hp.pow_eq_one_iff_dvd]; exact h
    have h2 : z ^ M = 1 := by rw [hz', ← pow_mul, mul_comm n M, pow_mul, hp.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, h2]; simp

/-- Filtering a sum over blocks of length `M`. -/
lemma block (M : ℕ) (hM : 2 ≤ M) (K : ℕ) :
    ∑ k ∈ range (M * K), ((if M ∣ k then (M:ℝ) else 0) + (if M ∣ k + 2 then (M:ℝ) else 0)) / (k + 1)
      = ∑ n ∈ range K, 1 / (1 / (M:ℝ) + n) + ∑ n ∈ range K, 1 / (1 - 1 / (M:ℝ) + n) := by
  have hM0 : (0:ℝ) < M := by positivity
  have hM2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  induction K with
  | zero => simp
  | succ K ih =>
    rw [mul_add_one, sum_range_add, ih, sum_range_succ, sum_range_succ]
    have hs : ∑ x ∈ range M, ((if M ∣ M * K + x then (M:ℝ) else 0)
        + (if M ∣ M * K + x + 2 then (M:ℝ) else 0)) / (((M * K + x : ℕ):ℝ) + 1)
        = 1 / (1 / (M:ℝ) + K) + 1 / (1 - 1 / (M:ℝ) + K) := by
      simp_rw [add_div, sum_add_distrib]
      congr 1
      · rw [sum_eq_single 0]
        · simp; field_simp; ring
        · intro b hb hb0
          rw [ite_eq_right, zero_div]
          rw [Nat.dvd_add_right (dvd_mul_right _ _)]
          exact fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) h)
            (not_le.mpr (mem_range.mp hb))
        · intro h; exact absurd (mem_range.mpr (by omega)) h
      · rw [sum_eq_single (M - 2)]
        · rw [ite_eq_left]
          · push_cast [Nat.cast_sub hM]
            have : (0:ℝ) < 1 - 1 / M + K := by
              have : 1 / (M:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM2
              have : (0:ℝ) ≤ K := K.cast_nonneg
              linarith
            have h2 : (M:ℝ) * K + (M - 2) + 1 = M * (1 - 1 / M + K) := by field_simp; ring
            rw [h2]; field_simp
          · rw [show M * K + (M - 2) + 2 = M * (K + 1) by
              rw [mul_add_one]; omega]
            exact dvd_mul_right _ _
        · intro b hb hb0
          rw [ite_eq_right, zero_div]
          rw [add_assoc, Nat.dvd_add_right (dvd_mul_right _ _)]
          rintro ⟨q, hq⟩
          have hb := mem_range.mp hb
          rcases q with _ | _ | q
          · omega
          · omega
          · have : M * (q + 1 + 1) = M * q + M + M := by ring
            have := Nat.zero_le (M * q)
            omega
        · intro h; exact absurd (mem_range.mpr (by omega)) h
    rw [hs]; ring

lemma harm_lim (M : ℕ) (hM : 0 < M) :
    Tendsto (fun K : ℕ => ∑ k ∈ range (M * K), 1 / ((k:ℝ) + 1) - log K) atTop
      (𝓝 (eulerMascheroniConstant + log M)) := by
  have h := (tendsto_harmonic_sub_log.comp (tendsto_id.const_mul_atTop' hM)).add_const (log M)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  simp only [Function.comp_apply, id]
  rw [harmonic]
  push_cast
  rw [log_mul (by positivity) (by positivity)]
  simp only [one_div]; ring

/-- Gauss' digamma theorem in the symmetric case `1/M`, `1 - 1/M`. -/
theorem gauss (M : ℕ) (hM : 2 ≤ M) :
    psi (1 / M) + psi (1 - 1 / M) = -2 * eulerMascheroniConstant - 2 * log M
      + 2 * ∑ j ∈ range (M - 1), cos (2 * π * (j + 1) / M) * log (2 * sin (π * (j + 1) / M)) := by
  have hM0 : (0:ℝ) < M := by positivity
  have hM2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hx1 : (0:ℝ) < 1 / M := by positivity
  have hx2 : (0:ℝ) < 1 - 1 / M := by
    have : 1 / (M:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM2
    linarith
  have hA := (psi_lim hx1).add (psi_lim hx2)
  have hK : Tendsto (fun K : ℕ => M * K) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
  have hB : Tendsto (fun K : ℕ => 2 * (∑ k ∈ range (M * K), 1 / ((k:ℝ) + 1) - log K)
      + ∑ j ∈ range (M - 1), 2 * cos (2 * π * (j + 1) / M) *
        ∑ k ∈ range (M * K), cos ((k + 1) * (2 * π * (j + 1) / M)) / (k + 1)) atTop
      (𝓝 (2 * (eulerMascheroniConstant + log M)
      + ∑ j ∈ range (M - 1), 2 * cos (2 * π * (j + 1) / M) *
        (- log (2 * sin (π * (j + 1) / M))))) := by
    refine ((harm_lim M (by omega)).const_mul 2).add (tendsto_finsetSum _ fun j hj => ?_)
    refine Tendsto.const_mul _ ?_
    have hj' : j + 1 < M := by have := mem_range.mp hj; omega
    have h := (cos_series (exp_ne_one (Nat.succ_pos j) hj')).comp hK
    rw [norm_one_sub hj'.le] at h
    push_cast at h
    exact h
  have heq := tendsto_nhds_unique (hA.congr fun K => ?_) hB
  · rw [mul_add, sum_congr rfl (g := fun j : ℕ => -2 * (cos (2 * π * (j + 1) / M) *
      log (2 * sin (π * (j + 1) / M)))) (fun j _ => by ring), ← mul_sum] at heq
    linarith
  · have hb := block M hM K
    have h1 : ∀ k : ℕ, ((if M ∣ k then (M:ℝ) else 0) + (if M ∣ k + 2 then (M:ℝ) else 0))
        = 2 + ∑ j ∈ range (M - 1), 2 * cos (2 * π * (j + 1) / M) *
            cos ((k + 1) * (2 * π * (j + 1) / M)) := by
      intro k
      rw [← cos_orth (by omega : 0 < M) k, ← cos_orth (by omega : 0 < M) (k + 2), ← sum_add_distrib]
      obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      rw [sum_range_succ']
      simp only [Nat.add_sub_cancel]
      rw [add_comm]
      congr 1
      · simp; norm_num
      · refine sum_congr rfl fun j _ => ?_
        rw [two_mul_cos_mul_cos, add_comm (cos (_ : ℝ))]
        push_cast
        rw [← cos_neg (2 * π * (↑j + 1) / (↑m + 1) - _)]
        rw [add_comm (cos _)]
        congr 2 <;> ring
    simp_rw [h1] at hb
    have e : ∑ k ∈ range (M * K), (2 + ∑ j ∈ range (M - 1), 2 * cos (2 * π * (j + 1) / M) *
            cos (((k:ℝ) + 1) * (2 * π * (j + 1) / M))) / ((k:ℝ) + 1)
        = 2 * ∑ k ∈ range (M * K), 1 / ((k:ℝ) + 1)
          + ∑ j ∈ range (M - 1), 2 * cos (2 * π * (j + 1) / M) *
            ∑ k ∈ range (M * K), cos (((k:ℝ) + 1) * (2 * π * (j + 1) / M)) / ((k:ℝ) + 1) := by
      simp_rw [add_div, sum_add_distrib, sum_div, mul_sum]
      rw [sum_comm]
      congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e] at hb
    linarith


lemma sum_shift_one {M : ℕ} {h : ℤ → ℝ} (hp : ∀ m, h (m + M) = h m) (a : ℤ) :
    ∑ j ∈ range M, h (j + (a + 1)) = ∑ j ∈ range M, h (j + a) := by
  have h1 := sum_range_succ (fun j : ℕ => h (j + a)) M
  have h2 := sum_range_succ' (fun j : ℕ => h (j + a)) M
  rw [h1] at h2
  have h3 : h ((M:ℤ) + a) = h (((0:ℕ):ℤ) + a) := by
    rw [add_comm, hp]; simp
  rw [h3] at h2
  have h4 := add_right_cancel h2
  rw [h4]
  refine sum_congr rfl fun j _ => ?_
  push_cast; congr 1; ring

lemma sum_shift {M : ℕ} {h : ℤ → ℝ} (hp : ∀ m, h (m + M) = h m) (a : ℤ) :
    ∑ j ∈ range M, h (j + a) = ∑ j ∈ range M, h j := by
  induction a with
  | zero => simp
  | succ i ih => rw [sum_shift_one hp, ih]
  | pred i ih => rw [← ih, ← sum_shift_one hp (-(i:ℤ) - 1)]; simp

lemma sum_fold {N : ℕ} {h : ℤ → ℝ} (hp : ∀ m, h (m + (2 * N : ℕ)) = h m) :
    ∑ j ∈ range N, h j + ∑ j ∈ range N, h (-1 - j) = ∑ j ∈ range (2 * N), h j := by
  rw [two_mul, sum_range_add]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [← hp]; congr 1; push_cast; omega

lemma sum_fold_shift {N : ℕ} {h : ℤ → ℝ} (hp : ∀ m, h (m + (2 * N : ℕ)) = h m) (a : ℤ) :
    ∑ j ∈ range N, (h (j - a) + h (-1 - j - a)) = ∑ j ∈ range (2 * N), h j := by
  rw [sum_add_distrib, ← sum_shift hp (-a),
    ← sum_fold (h := fun m => h (m + -a)) (fun m => by
      rw [← hp (m + -a)]; congr 1; ring)]
  simp only [sub_eq_add_neg]

/-- `s(m) = sin²(π m / 2N)`. -/
noncomputable def s (N : ℕ) (m : ℤ) : ℝ := sin (π * m / (2 * N)) ^ 2
/-- `L(m) = log |2 sin(π m / 2N)|`. -/
noncomputable def L (N : ℕ) (m : ℤ) : ℝ := log |2 * sin (π * m / (2 * N))|

lemma arg_add {N : ℕ} (hN : 0 < N) (m : ℤ) :
    π * ((m + (2 * N : ℕ) : ℤ) : ℝ) / (2 * N) = π * m / (2 * N) + π := by
  have : (N:ℝ) ≠ 0 := by positivity
  push_cast; field_simp

lemma s_per {N : ℕ} (hN : 0 < N) (m : ℤ) : s N (m + (2 * N : ℕ)) = s N m := by
  rw [s, arg_add hN, sin_add_pi, neg_sq, s]
lemma L_per {N : ℕ} (hN : 0 < N) (m : ℤ) : L N (m + (2 * N : ℕ)) = L N m := by
  rw [L, arg_add hN, sin_add_pi, mul_neg, abs_neg, L]
lemma arg_neg (N : ℕ) (m : ℤ) : π * ((-m : ℤ) : ℝ) / (2 * N) = -(π * m / (2 * N)) := by
  push_cast; ring
lemma s_neg (N : ℕ) (m : ℤ) : s N (-m) = s N m := by rw [s, arg_neg, sin_neg, neg_sq, s]
lemma L_neg (N : ℕ) (m : ℤ) : L N (-m) = L N m := by rw [L, arg_neg, sin_neg, mul_neg, abs_neg, L]
lemma s_zero (N : ℕ) : s N 0 = 0 := by simp [s]

/-- `∑_{i<N} cos(x + 2π i/N) = 0` for `N ≥ 2`. -/
lemma cos_shift_sum {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    ∑ i ∈ range N, cos (x + 2 * π * i / N) = 0 := by
  have hp := Complex.isPrimitiveRoot_exp N (by omega)
  have key : ∀ i : ℕ, cos (x + 2 * π * i / N)
      = (Complex.exp (x * Complex.I) * Complex.exp (2 * π * Complex.I / N) ^ i).re := by
    intro i
    rw [← Complex.exp_nat_mul, ← Complex.exp_add,
      show (x:ℂ) * Complex.I + (i:ℂ) * (2 * π * Complex.I / N)
        = ((x + 2 * π * i / N : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [key]
  rw [← Complex.re_sum, ← mul_sum, hp.geom_sum_eq_zero (by omega)]; simp

lemma s_sum {N : ℕ} (hN : 2 ≤ N) (m : ℤ) :
    ∑ i ∈ range N, s N (m + 2 * i + 1) = N / 2 := by
  have hN' : (N:ℝ) ≠ 0 := by positivity
  have : ∀ i : ℕ, s N (m + 2 * i + 1) = 1 / 2 - cos (π * (m + 1) / N + 2 * π * i / N) / 2 := by
    intro i
    rw [s, sin_sq_eq_half_sub]
    congr 3; push_cast; field_simp; ring
  simp_rw [this]
  rw [sum_sub_distrib, ← sum_div _ _ (2:ℝ), ← sum_div, cos_shift_sum hN]
  simp

/-- The unfolding step: a double sum over particles becomes a single sum over a full period. -/
lemma unfold_sum {N : ℕ} (hN : 2 ≤ N) :
    ∑ i ∈ range N, ∑ j ∈ range N, (s N (j + i + 1) * s N (j - i) * (L N (j + i + 1) + L N (j - i)))
      = N / 2 * ∑ m ∈ range (2 * N), s N m * L N m := by
  have hN0 : 0 < N := by omega
  have h1 : ∀ i : ℕ, ∑ j ∈ range N,
      (s N (j + i + 1) * s N (j - i) * (L N (j + i + 1) + L N (j - i)))
      = ∑ m ∈ range (2 * N), s N (m + 2 * i + 1) * (s N m * L N m) := by
    intro i
    have h2 := sum_fold_shift (N := N) (h := fun m => s N (m + 2 * i + 1) * (s N m * L N m))
      (fun m => by
        rw [s_per hN0, L_per hN0,
          show m + ((2 * N : ℕ):ℤ) + 2 * i + 1 = (m + 2 * i + 1) + (2*N:ℕ) by ring, s_per hN0])
      (i:ℤ)
    refine Eq.trans ?_ h2
    refine sum_congr rfl fun j _ => ?_
    rw [show (j:ℤ) - i + 2 * i + 1 = j + i + 1 by ring,
      show (-1:ℤ) - j - i + 2 * i + 1 = -(j - i) by ring,
      show (-1:ℤ) - j - i = -(j + i + 1) by ring, s_neg, s_neg, L_neg]
    ring
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [← sum_mul, s_sum hN, mul_sum]

lemma s_mul_sum {N : ℕ} (hN : 2 ≤ N) :
    ∑ i ∈ range N, ∑ j ∈ range N, (cos (π * (j + 1 / 2) / N) - cos (π * (i + 1 / 2) / N)) ^ 2
      = N ^ 2 := by
  have hN' : (N:ℝ) ≠ 0 := by positivity
  have c1 : ∑ i ∈ range N, cos (π * (i + 1 / 2) / N) = 0 := by
    have hr := sum_range_reflect (fun i : ℕ => cos (π * (i + 1 / 2) / N)) N
    have : ∀ j ∈ range N, cos (π * (((N - 1 - j : ℕ):ℝ) + 1 / 2) / N)
        = - cos (π * (j + 1 / 2) / N) := by
      intro j hj
      have hj := mem_range.mp hj
      rw [← cos_pi_sub]
      congr 1
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; field_simp; ring
    rw [sum_congr rfl this, sum_neg_distrib] at hr
    linarith
  have c2 : ∑ i ∈ range N, cos (π * (i + 1 / 2) / N) ^ 2 = N / 2 := by
    have : ∀ i : ℕ, cos (π * (i + 1 / 2) / N) ^ 2 = 1 / 2 + cos (π / N + 2 * π * i / N) / 2 := by
      intro i
      rw [cos_sq]; congr 3; field_simp; ring
    simp_rw [this]
    rw [sum_add_distrib, ← sum_div _ _ (2:ℝ), ← sum_div, cos_shift_sum hN]; simp
  have : ∀ i : ℕ, ∑ j ∈ range N, (cos (π * (j + 1 / 2) / N) - cos (π * (i + 1 / 2) / N)) ^ 2
      = N / 2 + N * cos (π * (i + 1 / 2) / N) ^ 2 := by
    intro i
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, c2, ← sum_mul, ← mul_sum, c1]
    simp
  simp_rw [this]
  rw [sum_add_distrib, ← mul_sum, c2]; simp; ring

lemma diff_eq {N : ℕ} (i j : ℕ) :
    cos (π * (j + 1 / 2) / N) - cos (π * (i + 1 / 2) / N)
      = -2 * sin (π * ((j + i + 1 : ℤ) : ℝ) / (2 * N)) * sin (π * ((j - i : ℤ) : ℝ) / (2 * N)) := by
  rw [cos_sub_cos,
    show (π * ((j:ℝ) + 1 / 2) / N + π * (i + 1 / 2) / N) / 2
      = π * ((j + i + 1 : ℤ) : ℝ) / (2 * N) by push_cast; ring,
    show (π * ((j:ℝ) + 1 / 2) / N - π * (i + 1 / 2) / N) / 2
      = π * ((j - i : ℤ) : ℝ) / (2 * N) by push_cast; ring]

/-- One term of the sum. -/
lemma term {N : ℕ} (i j : ℕ) :
    (cos (π * (j + 1 / 2) / N) - cos (π * (i + 1 / 2) / N)) ^ 2
      * log |cos (π * (j + 1 / 2) / N) - cos (π * (i + 1 / 2) / N)|
    = 4 * (s N (j + i + 1) * s N (j - i) * (L N (j + i + 1) + L N (j - i)))
      - log 2 * (cos (π * (j + 1 / 2) / N) - cos (π * (i + 1 / 2) / N)) ^ 2 := by
  rw [diff_eq, s, s, L, L]
  set a := sin (π * ((j + i + 1 : ℤ) : ℝ) / (2 * N))
  set b := sin (π * ((j - i : ℤ) : ℝ) / (2 * N))
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have : log |2 * a| + log |2 * b| = log 2 + log |-2 * a * b| := by
    rw [← log_mul (by positivity) (by positivity), ← log_mul (by norm_num) (by positivity)]
    congr 1
    rw [← abs_mul, show (2:ℝ) * |-2 * a * b| = |2| * |-2 * a * b| by norm_num, ← abs_mul]
    rw [show 2 * (-2 * a * b) = -(2 * a * (2 * b)) by ring, abs_neg]
  rw [this]; ring

/-- `∑_{m=1}^{M-1} log(2 sin(π m/M)) = log M`. -/
lemma log_sin_sum {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ range (M - 1), log (2 * sin (π * (j + 1) / M)) = log M := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have h := (Complex.isPrimitiveRoot_exp (n + 1) (by omega)).prod_one_sub_pow_eq_order
  have h' := congrArg norm h
  rw [norm_prod] at h'
  have hnn : ‖((n:ℂ) + 1)‖ = n + 1 := by
    rw [show (n:ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; ring
  have hs : ∀ k ∈ range n, ‖1 - Complex.exp (2 * π * Complex.I / (n + 1 : ℕ)) ^ (k + 1)‖
      = 2 * sin (π * (k + 1) / (n + 1 : ℕ)) ∧ 0 < sin (π * (k + 1) / (n + 1 : ℕ)) := by
    intro k hk
    have hk : (k:ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ (mem_range.mp hk)
    have hpos : 0 < sin (π * (k + 1) / (n + 1 : ℕ)) := by
      apply sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ (by positivity)]; push_cast
      exact mul_lt_mul_of_pos_left hk pi_pos
    refine ⟨?_, hpos⟩
    rw [← Complex.exp_nat_mul, norm_sub_rev,
      show ((k + 1 : ℕ):ℂ) * (2 * π * Complex.I / (n + 1 : ℕ))
        = Complex.I * ((2 * π * (k + 1) / (n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal_sub_one, norm_eq_abs,
      show 2 * π * ((k:ℝ) + 1) / (n + 1 : ℕ) / 2 = π * (k + 1) / (n + 1 : ℕ) by ring,
      abs_of_pos (by linarith)]
  rw [prod_congr rfl fun k hk => (hs k hk).1, hnn] at h'
  rw [Nat.add_sub_cancel, ← log_prod (fun k hk => by have := (hs k hk).2; positivity), h']
  push_cast; ring_nf

/-- The remaining single sum. -/
lemma single {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ range (2 * N), s N m * L N m = 1 / 2 * log (2 * N)
      - 1 / 2 * ∑ j ∈ range (2 * N - 1), cos (2 * π * (j + 1) / (2 * N : ℕ))
          * log (2 * sin (π * (j + 1) / (2 * N : ℕ))) := by
  have h := log_sin_sum (M := 2 * N) (by omega)
  rw [show log (2 * (N:ℝ)) = log ((2 * N : ℕ) : ℝ) by push_cast; ring_nf, ← h]
  obtain ⟨n, hn⟩ : ∃ n, 2 * N = n + 1 := ⟨2 * N - 1, by omega⟩
  have hn' : (2:ℝ) * N = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  rw [hn, sum_range_succ', Nat.add_sub_cancel]
  rw [show s N ((0:ℕ):ℤ) = 0 by simpa using s_zero N, zero_mul, add_zero, mul_sum, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk : (k:ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ (mem_range.mp hk)
  have hpos : 0 < sin (π * (k + 1) / (n + 1 : ℕ)) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]; push_cast
    exact mul_lt_mul_of_pos_left hk pi_pos
  rw [s, L, hn']
  rw [show π * (((k + 1 : ℕ) : ℤ) : ℝ) / ((n + 1 : ℕ):ℝ) = π * (k + 1) / (n + 1 : ℕ) by push_cast; ring,
    abs_of_pos (by linarith), sin_sq_eq_half_sub,
    show 2 * (π * ((k:ℝ) + 1) / (n + 1 : ℕ)) = 2 * π * (k + 1) / (n + 1 : ℕ) by ring]
  ring

/-- A symmetric double sum with zero diagonal is twice the sum over pairs. -/
lemma pairs (N : ℕ) (f : ℕ → ℕ → ℝ) (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    ∑ i ∈ range N, ∑ j ∈ range N, f i j = 2 * ∑ j ∈ range N, ∑ i ∈ range j, f i j := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [sum_range_succ (fun j => f _ j)]
    rw [sum_range_succ, sum_add_distrib, ih, hd, sum_range_succ (fun j => ∑ i ∈ range j, f i j)]
    rw [sum_congr rfl (fun j _ => hs N j)]
    ring

/-- The charges of Fateev, Kazakov and Wiegmann, Eq. (2.100), with `Δ = 1/N`, `k = 1, …, N`. -/
noncomputable def q (N k : ℕ) : ℝ :=
  cos (π * (1 / N) * (k - 1 / 2)) / cos (π * (1 / N) / 2)

/-- `η_Δ = ψ(1 + Δ/2) + ψ(1 - Δ/2) + 2γ`, Eq. (2.97). -/
noncomputable def eta (D : ℝ) : ℝ := psi (1 + D / 2) + psi (1 - D / 2) + 2 * eulerMascheroniConstant

/-- `η_{1/N}` as a finite sum of elementary functions. -/
theorem eta_eq {N : ℕ} (hN : 1 ≤ N) :
    eta (1 / N) = 2 * N - 2 * log (2 * N) + 2 * ∑ j ∈ range (2 * N - 1),
      cos (2 * π * (j + 1) / (2 * N : ℕ)) * log (2 * sin (π * (j + 1) / (2 * N : ℕ))) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have h := gauss (2 * N) (by omega)
  have h1 := psi_add_one (x := 1 / ((2 * N : ℕ):ℝ)) (by positivity)
  rw [eta, show 1 + 1 / (N:ℝ) / 2 = 1 / ((2 * N : ℕ):ℝ) + 1 by push_cast; field_simp; ring,
    show 1 - 1 / (N:ℝ) / 2 = 1 - 1 / ((2 * N : ℕ):ℝ) by push_cast; field_simp, h1, one_div_one_div]
  rw [show log (2 * (N:ℝ)) = log ((2 * N : ℕ) : ℝ) by push_cast; ring_nf]
  have : ((2 * N : ℕ):ℝ) = 2 * N := by push_cast; ring
  linarith

/-- **Eq. (2.102) of Mariño and Reis**, "Renormalons in integrable field theories", for every
`N ≥ 2`, with `Δ = 1/N`. The sum is over pairs `1 ≤ i < j ≤ N`. -/
theorem main {N : ℕ} (hN : 2 ≤ N) :
    ∑ j ∈ Icc 1 N, ∑ i ∈ Ico 1 j, (q N j - q N i) ^ 2 * (log |q N j - q N i| - 1 / 2)
      = 1 / (2 * (1 / N * cos (π * (1 / N) / 2)) ^ 2) *
        (log (√(exp 1) / (2 * cos (π * (1 / N) / 2))) - 1 / N / 2 * eta (1 / N)) := by
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  set c := cos (π * (1 / N) / 2) with hc
  have hcpos : 0 < c := by
    apply cos_pos_of_mem_Ioo
    have h1 : 1 / (N:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN2
    have h0 : 0 < 1 / (N:ℝ) := by positivity
    constructor <;> nlinarith [pi_pos]
  let d : ℕ → ℕ → ℝ := fun i j => cos (π * (j + 1 / 2) / N) - cos (π * (i + 1 / 2) / N)
  let f : ℕ → ℕ → ℝ := fun i j => d i j ^ 2 * (log |d i j| - log c - 1 / 2) / c ^ 2
  have hqd : ∀ i j : ℕ, q N (j + 1) - q N (i + 1) = d i j / c := by
    intro i j
    simp only [q, d, ← hc]
    rw [← sub_div]
    push_cast
    congr 3 <;> ring_nf
  have hterm : ∀ i j : ℕ, (q N (j + 1) - q N (i + 1)) ^ 2
      * (log |q N (j + 1) - q N (i + 1)| - 1 / 2) = f i j := by
    intro i j
    rw [hqd]
    simp only [f]
    by_cases h : d i j = 0
    · simp [h]
    rw [abs_div, abs_of_pos hcpos, log_div (by positivity) hcpos.ne']; ring
  have hL : ∑ j ∈ Icc 1 N, ∑ i ∈ Ico 1 j, (q N j - q N i) ^ 2 * (log |q N j - q N i| - 1 / 2)
      = ∑ j ∈ range N, ∑ i ∈ range j, f i j := by
    rw [show Icc 1 N = Ico 1 (N + 1) by ext; simp, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i _ => ?_
    rw [← hterm, add_comm 1 j, add_comm 1 i]
  have hP := pairs N f (fun i j => by
      simp only [f]
      have : d j i = - d i j := by simp only [d]; ring
      rw [this, neg_sq, abs_neg]) (fun i => by simp [f, d])
  have hF : ∑ i ∈ range N, ∑ j ∈ range N, f i j
      = (4 * (N / 2 * ∑ m ∈ range (2 * N), s N m * L N m)
          - (log 2 + log c + 1 / 2) * N ^ 2) / c ^ 2 := by
    rw [← unfold_sum hN, ← s_mul_sum hN]
    simp_rw [mul_sum]
    rw [← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have := term (N := N) i j
    simp only [f, d]
    congr 1
    rw [mul_sub, mul_sub, this]; ring
  rw [hL, show ∑ j ∈ range N, ∑ i ∈ range j, f i j = (∑ i ∈ range N, ∑ j ∈ range N, f i j) / 2 by
    rw [hP]; ring, hF, single hN, eta_eq (by omega : 1 ≤ N),
    log_div (by positivity) (by positivity), log_mul (by norm_num) hcpos.ne', log_sqrt (exp_pos 1).le,
    log_exp]
  field_simp
  ring

/-- Eq. (2.101): the coefficients of the `h`-dependent terms agree. -/
theorem sum_sq {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Icc 1 N, cos (π * (1 / N) * (k - 1 / 2)) ^ 2 = 1 / (2 * (1 / N)) := by
  have hN' : (N:ℝ) ≠ 0 := by positivity
  rw [show Icc 1 N = Ico 1 (N + 1) by ext; simp, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have : ∀ i : ℕ, cos (π * (1 / N) * (((1 + i : ℕ):ℝ) - 1 / 2)) ^ 2
      = 1 / 2 + cos (π / N + 2 * π * i / N) / 2 := by
    intro i
    rw [cos_sq]; congr 3; push_cast; field_simp; ring
  simp_rw [this]
  rw [sum_add_distrib, ← sum_div _ _ (2:ℝ), ← sum_div, cos_shift_sum hN]; simp; ring

/-- The conclusion drawn from (2.101) and (2.102): the one-loop result (2.99) and the Bethe ansatz
result (2.98) for the free energy agree, up to the stated error terms, for every `N ≥ 2`.
Here `X = log(h/m) + (1/2) log log(h/m)`. -/
theorem free_energy_match {N : ℕ} (hN : 2 ≤ N) (X : ℝ) :
    2 * (1 / N) * (∑ k ∈ Icc 1 N, q N k ^ 2)
        * (X + log (√2 * sin (π * (1 / N)) / (√(π * exp 1) * (1 / N))))
      + 2 * (1 / N) ^ 2 *
        ∑ j ∈ Icc 1 N, ∑ i ∈ Ico 1 j, (q N j - q N i) ^ 2 * (log |q N j - q N i| - 1 / 2)
    = 1 / cos (π * (1 / N) / 2) ^ 2
        * (X + log (√2 * sin (π * (1 / N) / 2) / (√π * (1 / N))) - 1 / N / 2 * eta (1 / N)) := by
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have h1 : 1 / (N:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN2
  have h0 : 0 < 1 / (N:ℝ) := by positivity
  have hcpos : 0 < cos (π * (1 / N) / 2) := by
    apply cos_pos_of_mem_Ioo
    constructor <;> nlinarith [pi_pos]
  have hspos : 0 < sin (π * (1 / N) / 2) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    nlinarith [pi_pos]
  have hq : ∑ k ∈ Icc 1 N, q N k ^ 2 = N / 2 / cos (π * (1 / N) / 2) ^ 2 := by
    simp only [q, div_pow]
    rw [← sum_div, sum_sq hN]; congr 1; field_simp
  have hs : sin (π * (1 / N)) = 2 * sin (π * (1 / N) / 2) * cos (π * (1 / N) / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  have hlog : log (√2 * sin (π * (1 / N)) / (√(π * exp 1) * (1 / N)))
      + log (√(exp 1) / (2 * cos (π * (1 / N) / 2)))
      = log (√2 * sin (π * (1 / N) / 2) / (√π * (1 / N))) := by
    have he : 0 < exp 1 := exp_pos 1
    rw [hs, sqrt_mul pi_pos.le, ← log_mul (by positivity) (by positivity)]
    congr 1
    have h3 : 0 < √(exp 1) := sqrt_pos.mpr he
    have h4 : 0 < √π := sqrt_pos.mpr pi_pos
    generalize sin (π * (1 / N) / 2) = S at hspos ⊢
    generalize cos (π * (1 / N) / 2) = C at hcpos ⊢
    field_simp
  rw [main hN, hq, ← hlog]
  field_simp
  ring
end PCF
#print axioms PCF.main
#print axioms PCF.sum_sq
#print axioms PCF.free_energy_match
#print axioms PCF.gauss
#print axioms PCF.eta_eq
