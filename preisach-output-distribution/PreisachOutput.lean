import Mathlib
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
/-!
# The output distribution of the symmetric Preisach model (Schubert and Radons, arXiv:1706.05182, Eq. (22))
-/
section
open Real MeasureTheory intervalIntegral Set Finset
namespace Preisach

/-! ### The moments of the limit law and the fixed-point identity -/

/-- moments: `p 0 = 1`, `p 1 = 0`, `p (n+2) = (n+1)γ/((n+1)γ+1) p n` -/
noncomputable def p (γ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | (n+2) => ((n+1) * γ / ((n+1) * γ + 1)) * p γ n

/-- `∫₀¹ u^{γm} (1-u^γ)^k du` -/
noncomputable def e (γ : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 1 / (γ * m + 1)
  | (k+1) => ((k+1) * γ / (γ * (m + k + 1) + 1)) * e γ m k

/-- weights of the even and odd parts -/
noncomputable def w (k : ℕ) : ℝ := (1 + (-1)^k) / 2
noncomputable def w' (k : ℕ) : ℝ := (1 - (-1)^k) / 2

lemma w_succ (k : ℕ) : w (k+1) = w' k := by unfold w w'; rw [pow_succ]; ring
lemma w'_succ (k : ℕ) : w' (k+1) = w k := by unfold w w'; rw [pow_succ]; ring
lemma w_zero : w 0 = 1 := by norm_num [w]
lemma w'_zero : w' 0 = 0 := by norm_num [w']
lemma w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w; rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> norm_num
lemma w_le (k : ℕ) : w k ≤ 1 := by
  unfold w; rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> norm_num

variable {γ : ℝ} (hγ : 0 < γ)
include hγ

lemma p_nonneg : ∀ n, 0 ≤ p γ n
  | 0 => by simp [p]
  | 1 => by simp [p]
  | (n+2) => by rw [p]; have := p_nonneg n; positivity
lemma p_le : ∀ n, p γ n ≤ 1
  | 0 => by simp [p]
  | 1 => by simp [p]
  | (n+2) => by
    rw [p]
    refine mul_le_one₀ ?_ (p_nonneg hγ n) (p_le n)
    rw [div_le_one (by positivity)]; linarith

/-- one step of the recursion for the sums -/
lemma sum_step (v v' : ℕ → ℝ) (hv : ∀ k, v (k+1) = v' k) (n : ℕ) :
    (γ * (n+1) + 1) * ∑ k ∈ range (n+2), v k * ((n+1).choose k) * p γ (n+1-k) * e γ (n+1-k) k =
    v 0 * p γ (n+1) + (n+1) * γ * ∑ k ∈ range (n+1), v' k * (n.choose k) * p γ (n-k) * e γ (n-k) k := by
  rw [Finset.sum_range_succ', mul_add, add_comm, mul_sum, mul_sum]
  congr 1
  · simp only [Nat.choose_zero_right, Nat.sub_zero, e]
    push_cast; field_simp
  · refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [hv, show n + 1 - (k+1) = n - k by omega, e]
    have c : ((n+1).choose (k+1) : ℝ) * (k+1) = (n+1) * n.choose k := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
    have c2 : ((n - k : ℕ) : ℝ) = n - k := by push_cast [hk']; ring
    rw [c2]
    have hd : γ * ((n:ℝ) - k + k + 1) + 1 ≠ 0 := by
      rw [sub_add_cancel]; positivity
    rw [show γ * ((n:ℝ) - k + k + 1) + 1 = γ * (n+1) + 1 by ring] at hd ⊢
    field_simp
    linear_combination (v' k * p γ (n-k) * e γ (n-k) k) * c

/-- the fixed-point identity for the moments -/
lemma fixed (n : ℕ) :
    ∑ k ∈ range (n+1), w k * (n.choose k) * p γ (n-k) * e γ (n-k) k = p γ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [w_zero, p, e]
    | 1 =>
      have h := sum_step hγ w w' w_succ 0
      simp [w'_zero, p] at h
      rcases h with h | h
      · linarith
      · simpa [p] using h
    | (n+2) =>
      have h := sum_step hγ w w' w_succ (n+1)
      have h' := sum_step hγ w' w w'_succ n
      rw [ih n (by omega), w'_zero, zero_mul, zero_add] at h'
      rw [w_zero, one_mul] at h
      push_cast at h h'
      have q : γ * ((n:ℝ)+1) + 1 ≠ 0 := by positivity
      have q2 : γ * ((n:ℝ)+1+1) + 1 ≠ 0 := by positivity
      apply mul_left_cancel₀ q2
      rw [h]
      have : ∑ k ∈ range (n+1+1), w' k * ((n+1).choose k) * p γ (n+1-k) * e γ (n+1-k) k = p γ (n+2) := by
        apply mul_left_cancel₀ q
        rw [h', p]; field_simp
      rw [this]; ring

lemma e_nonneg (m k : ℕ) : 0 ≤ e γ m k := by
  induction k with
  | zero => rw [e]; positivity
  | succ k ih => rw [e]; positivity

/-- the integral behind `e` -/
lemma int_e (m k : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    ∫ u in (0:ℝ)..g, (u^γ)^m * (g^γ - u^γ)^k = e γ m k * (g * (g^γ)^(m+k)) := by
  have cγ : Continuous fun u : ℝ => u^γ := continuous_rpow_const hγ.le
  induction k with
  | zero =>
    simp only [pow_zero, mul_one, e, add_zero]
    have e1 : ∀ u ∈ uIcc 0 g, (u^γ)^m = u^(γ*m) := fun u hu => by
      rw [uIcc_of_le hg] at hu
      rw [← rpow_natCast, ← rpow_mul hu.1]
    rw [intervalIntegral.integral_congr e1, integral_rpow (Or.inl (by have : 0 ≤ γ * m := by positivity
                                                                      linarith)),
      e1 g right_mem_uIcc, zero_rpow (by positivity)]
    rcases hg.eq_or_lt with rfl | hg
    · rw [zero_rpow (by positivity)]; simp
    · rw [rpow_add_one hg.ne']; field_simp; ring
  | succ k ih =>
    -- integrate the derivative of `u * (u^γ)^m * (g^γ - u^γ)^(k+1)`
    have d : ∀ u ∈ Ioo 0 g, HasDerivAt (fun u => u * (u^γ)^m * (g^γ - u^γ)^(k+1))
        ((γ * (m+k+1) + 1) * ((u^γ)^m * (g^γ - u^γ)^(k+1)) - (k+1) * γ * g^γ * ((u^γ)^m * (g^γ - u^γ)^k)) u := by
      intro u hu
      have h1 : HasDerivAt (fun u : ℝ => u^γ) (γ * u^(γ-1)) u := hasDerivAt_rpow_const (Or.inl hu.1.ne')
      have h2 := ((hasDerivAt_id u).mul (h1.pow m)).mul ((h1.const_sub (g^γ)).pow (k+1))
      refine h2.congr_deriv ?_
      have e1 : u^(γ-1) = u^γ / u := by rw [rpow_sub_one hu.1.ne']
      have hu0 := hu.1.ne'
      simp only [Pi.mul_apply, Pi.pow_apply, id, e1, Nat.add_sub_cancel]
      rcases m with _ | m
      · field_simp; push_cast; ring
      · simp only [Nat.add_sub_cancel]; field_simp; push_cast; ring
    have c0 : ∀ j : ℕ, Continuous fun u : ℝ => (u^γ)^m * (g^γ - u^γ)^j := fun j => by fun_prop
    have I := integral_eq_sub_of_hasDerivAt_of_le hg
      (f := fun u => u * (u^γ)^m * (g^γ - u^γ)^(k+1)) (by fun_prop) d
      ((((c0 (k+1)).const_mul _).sub ((c0 k).const_mul _)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub ((c0 (k+1)).const_mul _ |>.intervalIntegrable _ _)
      ((c0 k).const_mul _ |>.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ih] at I
    simp only [sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_mul] at I
    rw [e]
    have q : γ * ((m:ℝ)+k+1) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ q
    rw [sub_eq_zero.1 I]
    field_simp
    ring
end Preisach
end

section
open Real MeasureTheory intervalIntegral Set Finset
namespace Preisach

/-! ### The limit density -/

/-- the density conjectured by Schubert and Radons, with `a = 1/(2γ)` -/
noncomputable def dens (a y : ℝ) : ℝ := Gamma (a + 1/2) / (Gamma a * √π) * (1 - y^2)^(a-1)

variable {a : ℝ} (ha : 0 < a)
include ha

/-- the unnormalised density is integrable -/
lemma wt_int : IntervalIntegrable (fun y : ℝ => (1 - y^2)^(a-1)) volume (-1) 1 := by
  -- half the interval at a time
  have h1 : IntervalIntegrable (fun y : ℝ => (1 - y)^(a-1)) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := a-1) (by linarith)).comp_sub_left 1
    simpa using this.symm
  have h2 : IntervalIntegrable (fun y : ℝ => (1 - y^2)^(a-1)) volume 0 1 := by
    have c : ContinuousOn (fun y : ℝ => (1 + y)^(a-1)) (uIcc 0 1) := by
      refine ContinuousOn.rpow_const (by fun_prop) fun y hy => Or.inl ?_
      rw [Set.uIcc_of_le zero_le_one] at hy; linarith [hy.1]
    refine (h1.continuousOn_mul c).congr ?_
    intro y hy
    rw [Set.uIoc_of_le zero_le_one] at hy
    dsimp only
    rw [← mul_rpow (by linarith [hy.1]) (by linarith [hy.2])]; congr 1; ring
  have h3 : IntervalIntegrable (fun y : ℝ => (1 - y^2)^(a-1)) volume (-1) 0 := by
    have := h2.comp_sub_left 0
    simpa using this.symm
  exact h3.trans h2

lemma moment_rec (n : ℕ) : (2 * a + n + 1) * ∫ y in (-1:ℝ)..1, y^(n+2) * (1 - y^2)^(a-1) =
    (n + 1) * ∫ y in (-1:ℝ)..1, y^n * (1 - y^2)^(a-1) := by
  have ii : ∀ m : ℕ, IntervalIntegrable (fun y : ℝ => y^m * (1 - y^2)^(a-1)) volume (-1) 1 := fun m =>
    (wt_int ha).continuousOn_mul (by fun_prop)
  have d : ∀ y ∈ Ioo (-1:ℝ) 1, HasDerivAt (fun y => y^(n+1) * (1 - y^2)^a)
      ((n+1) * (y^n * (1 - y^2)^(a-1)) - (2 * a + n + 1) * (y^(n+2) * (1 - y^2)^(a-1))) y := by
    intro y hy
    have pos : 0 < 1 - y^2 := by nlinarith [hy.1, hy.2]
    have h1 : HasDerivAt (fun y : ℝ => (1 - y^2)^a) (-(2*y) * a * (1-y^2)^(a-1)) y := by
      have := (((hasDerivAt_id y).pow 2).const_sub 1).rpow_const (p := a) (Or.inl pos.ne')
      refine this.congr_deriv ?_
      simp
    refine ((hasDerivAt_pow (n+1) y).mul h1).congr_deriv ?_
    have : (1 - y^2)^a = (1-y^2) * (1-y^2)^(a-1) := by
      rw [rpow_sub_one pos.ne']; field_simp
    rw [this]; simp only [Nat.add_sub_cancel]; push_cast; ring
  have I := integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
    (f := fun y => y^(n+1) * (1 - y^2)^a)
    (Continuous.continuousOn (by
      have : Continuous fun u : ℝ => u^a := continuous_rpow_const ha.le
      fun_prop)) d (((ii n).const_mul _).sub ((ii (n+2)).const_mul _))
  rw [intervalIntegral.integral_sub ((ii n).const_mul _) ((ii (n+2)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at I
  norm_num [zero_rpow ha.ne'] at I
  linarith

lemma moment_one : ∫ y in (-1:ℝ)..1, y^1 * (1 - y^2)^(a-1) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) (f := fun y : ℝ => y^1 * (1 - y^2)^(a-1))
  simp only [neg_neg, pow_one, neg_sq, neg_mul, intervalIntegral.integral_neg] at h
  simp only [pow_one]; linarith

lemma moment_zero : ∫ y in (-1:ℝ)..1, (1 - y^2)^(a-1) = Gamma a * √π / Gamma (a + 1/2) := by
  have s := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1) (c := 2) (f := fun y : ℝ => (1 - y^2)^(a-1))
    two_ne_zero 1
  norm_num at s
  have b : ∫ u in (0:ℝ)..1, (1 - (2*u-1)^2)^(a-1) = 4^(a-1) * ProbabilityTheory.beta a a := by
    have hc : (ProbabilityTheory.beta a a : ℂ) = ∫ u in (0:ℝ)..1, ((u^(a-1) * (1-u)^(a-1) : ℝ) : ℂ) := by
      have h := Complex.betaIntegral_eq_Gamma_mul_div (a:ℂ) (a:ℂ) (by simpa) (by simpa)
      rw [ProbabilityTheory.beta]; push_cast
      rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]; push_cast
      rw [← h, Complex.betaIntegral]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      rw [Complex.ofReal_cpow hu.1, Complex.ofReal_cpow (by linarith [hu.2])]
      push_cast; rfl
    rw [intervalIntegral.integral_ofReal] at hc
    rw [show ProbabilityTheory.beta a a = _ from Complex.ofReal_injective hc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [← mul_rpow hu.1 (by linarith [hu.2]), ← mul_rpow (by norm_num) (mul_nonneg hu.1 (by linarith [hu.2]))]
    congr 1; ring
  rw [b] at s
  have dup := Real.Gamma_mul_Gamma_add_half a
  have g1 := (Gamma_pos_of_pos ha).ne'
  have g2 := (Gamma_pos_of_pos (by linarith : 0 < a + 1/2)).ne'
  have g3 := (Gamma_pos_of_pos (by linarith : 0 < 2*a)).ne'
  have f : (4:ℝ)^(a-1) * 2 * (2:ℝ)^(1-2*a) = 1 := by
    have f4 : (4:ℝ)^(a-1) = 2^(2*(a-1)) := by rw [rpow_mul zero_le_two]; norm_num
    have f2 : (2:ℝ) = 2^(1:ℝ) := (rpow_one 2).symm
    calc (4:ℝ)^(a-1) * 2 * (2:ℝ)^(1-2*a) = 2^(2*(a-1)) * 2^(1:ℝ) * (2:ℝ)^(1-2*a) := by rw [f4, ← f2]
      _ = 1 := by
        rw [← rpow_add two_pos, ← rpow_add two_pos, show 2*(a-1)+1+(1-2*a) = 0 by ring, rpow_zero]
  have s' : ∫ y in (-1:ℝ)..1, (1 - y^2)^(a-1) = 2 * (4^(a-1) * ProbabilityTheory.beta a a) := by linarith
  rw [s', ProbabilityTheory.beta, ← two_mul, eq_div_iff g2]
  generalize Gamma (a + 1/2) = g at *
  field_simp
  linear_combination (2 * 4^(a-1) * 1) * dup + (Gamma (2*a) * √π) * f

omit ha in
/-- the moments of the density are the numbers `p` -/
lemma moment {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ∫ y in (-1:ℝ)..1, y^n * dens (1/(2*γ)) y = p γ n := by
  have ha : 0 < 1/(2*γ) := by positivity
  have g1 := (Gamma_pos_of_pos ha).ne'
  have g2 := (Gamma_pos_of_pos (by linarith : 0 < 1/(2*γ) + 1/2)).ne'
  have sp : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have key : ∀ n : ℕ, ∫ y in (-1:ℝ)..1, y^n * dens (1/(2*γ)) y =
      Gamma (1/(2*γ) + 1/2) / (Gamma (1/(2*γ)) * √π) * ∫ y in (-1:ℝ)..1, y^n * (1 - y^2)^(1/(2*γ)-1) := by
    intro n
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ => by simp only [dens]; ring
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [key]; simp only [pow_zero, one_mul]; rw [moment_zero ha, p]; field_simp
    | 1 => rw [key, moment_one ha, p, mul_zero]
    | (n+2) =>
      have r := moment_rec ha n
      have h := ih n (by omega)
      rw [key] at h ⊢
      rw [p, ← h]
      have q : 2 * (1/(2*γ)) + (n:ℝ) + 1 ≠ 0 := by positivity
      have q2 : ((n:ℝ)+1) * γ + 1 ≠ 0 := by positivity
      apply mul_left_cancel₀ q
      rw [mul_left_comm, r]
      field_simp
      ring

lemma dens_int : IntervalIntegrable (dens a) volume (-1) 1 := (wt_int ha).const_mul _
lemma dens_nonneg {y : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 1) : 0 ≤ dens a y := by
  have := Gamma_pos_of_pos ha
  have := Gamma_pos_of_pos (by linarith : 0 < a + 1/2)
  have : 0 ≤ 1 - y^2 := by nlinarith
  unfold dens; positivity
end Preisach
end

section
open Real MeasureTheory Set Finset
namespace Preisach

/-! ### Convergence of the moments: the analytic part -/

/-- probability that the size of the input exceeds `β` -/
noncomputable def tail (ρ : Measure ℝ) (β : ℝ) : ℝ := ρ.real {x | β < |x|}

lemma sumbound (n : ℕ) {q δ : ℝ} {T Tx qx : ℝ} (hq0 : 0 ≤ qx) (hq : qx ≤ q) (hq1 : q ≤ 1) (hδ : 0 ≤ δ)
    (hT : T = q^2) (hTx : Tx = qx^2) (r : ℕ → ℝ) (hr : ∀ k, 1 ≤ k → k ≤ n → |r (n-k)| ≤ δ * qx^(n-k)) :
    |∑ k ∈ range n, w (k+1) * (n.choose (k+1)) * (T - Tx)^(k+1) * r (n-(k+1))| ≤ 2^n * δ * q^n := by
  have h0 : 0 ≤ q := hq0.trans hq
  have b1 : 0 ≤ T - Tx := by rw [hT, hTx]; nlinarith
  have b2 : T - Tx ≤ q := by rw [hT, hTx]; nlinarith [sq_nonneg qx]
  calc |∑ k ∈ range n, w (k+1) * (n.choose (k+1)) * (T - Tx)^(k+1) * r (n-(k+1))|
      ≤ ∑ k ∈ range n, |w (k+1) * (n.choose (k+1)) * (T - Tx)^(k+1) * r (n-(k+1))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range n, (n.choose (k+1) : ℝ) * (δ * q^n) := by
        refine sum_le_sum fun k hk => ?_
        have hk' : k + 1 ≤ n := by simpa using hk
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (w_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (pow_nonneg b1 _)]
        have h1 := hr (k+1) (by omega) hk'
        have h2 : (T - Tx)^(k+1) ≤ q^(k+1) := pow_le_pow_left₀ b1 b2 _
        have h3 : qx^(n-(k+1)) ≤ q^(n-(k+1)) := pow_le_pow_left₀ hq0 hq _
        have h4 : q^n = q^(k+1) * q^(n-(k+1)) := by rw [← pow_add]; congr 1; omega
        have h5 := w_le (k+1)
        have h6 := w_nonneg (k+1)
        rw [h4]
        calc w (k+1) * (n.choose (k+1)) * (T - Tx)^(k+1) * |r (n-(k+1))|
            ≤ 1 * (n.choose (k+1)) * q^(k+1) * (δ * q^(n-(k+1))) := by
              gcongr
              exact h1.trans (by gcongr)
          _ = _ := by ring
    _ = (∑ k ∈ range n, (n.choose (k+1) : ℝ)) * (δ * q^n) := by rw [sum_mul]
    _ ≤ 2^n * (δ * q^n) := by
        gcongr
        have := Nat.sum_range_choose n
        rw [Finset.sum_range_succ'] at this
        have h : ∑ k ∈ range n, n.choose (k+1) ≤ 2^n := by omega
        exact_mod_cast h
    _ = _ := by ring

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {γ : ℝ}

lemma tail_nonneg (β : ℝ) : 0 ≤ tail ρ β := measureReal_nonneg
lemma tail_le (β : ℝ) : tail ρ β ≤ 1 := measureReal_le_one
lemma tail_anti : Antitone (tail ρ) := fun _ _ h =>
  measureReal_mono fun x (hx : _ < |x|) => lt_of_le_of_lt h hx
lemma tail_meas : Measurable (tail ρ) := tail_anti.measurable

/-- the hypotheses on the moments `E t n β` (time `t`, order `n`, units with threshold above `β`) -/
structure Rec (ρ : Measure ℝ) (γ : ℝ) (E : ℕ → ℕ → ℝ → ℝ) : Prop where
  bd : ∀ t n β, 0 ≤ β → |E t n β| ≤ (tail ρ β ^ γ) ^ n
  zero : ∀ t β, E t 0 β = 1
  meas : ∀ t n, Measurable (E t n)
  step : ∀ t n β, 0 ≤ β → E (t+1) n β = (1 - tail ρ β) * E t n β +
    ∫ x in {x | β < |x|}, ∑ k ∈ range (n+1), w k * (n.choose k) * (tail ρ β ^ γ - tail ρ |x| ^ γ)^k
      * E t (n-k) |x| ∂ρ

/-- uniformity of `tail ρ |X|` -/
def Unif (ρ : Measure ℝ) : Prop := ∀ β, 0 ≤ β → ∀ φ : ℝ → ℝ, Continuous φ →
  ∫ x in {x | β < |x|}, φ (tail ρ |x|) ∂ρ = ∫ u in (0:ℝ)..(tail ρ β), φ u

lemma mset (β : ℝ) : MeasurableSet {x : ℝ | β < |x|} := measurableSet_lt measurable_const measurable_norm

lemma fixed_int (hγ : 0 < γ) (U : Unif ρ) (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ x in {x | β < |x|}, ∑ k ∈ range (n+1), w k * (n.choose k) * (tail ρ β ^ γ - tail ρ |x| ^ γ)^k
      * (p γ (n-k) * (tail ρ |x| ^ γ)^(n-k)) ∂ρ = tail ρ β * (p γ n * (tail ρ β ^ γ)^n) := by
  have cγ : Continuous fun u : ℝ => u^γ := continuous_rpow_const hγ.le
  rw [U β hβ (fun u => ∑ k ∈ range (n+1), w k * (n.choose k) * (tail ρ β ^ γ - u ^ γ)^k
      * (p γ (n-k) * (u ^ γ)^(n-k))) (by fun_prop)]
  rw [intervalIntegral.integral_finsetSum fun k _ => (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [← fixed hγ n, sum_mul, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  have h := int_e hγ (n-k) k (tail_nonneg (ρ := ρ) β)
  rw [Nat.sub_add_cancel hk'] at h
  have : ∀ u : ℝ, w k * (n.choose k) * (tail ρ β ^ γ - u ^ γ)^k * (p γ (n-k) * (u ^ γ)^(n-k)) =
      (w k * (n.choose k) * p γ (n-k)) * ((u^γ)^(n-k) * (tail ρ β ^ γ - u ^ γ)^k) := fun u => by ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul, h]; ring

/-- the moments converge, uniformly on a weighted scale -/
theorem Rec.conv {E : ℕ → ℕ → ℝ → ℝ} (H : Rec ρ γ E) (hγ : 0 < γ) (U : Unif ρ) (n : ℕ) :
    ∀ ε > 0, ∃ t₀, ∀ t ≥ t₀, ∀ β, 0 ≤ β →
      |E t n β - p γ n * (tail ρ β ^ γ)^n| ≤ ε * (tail ρ β ^ (γ/2))^n := by
  have cγ : Continuous fun u : ℝ => u^γ := continuous_rpow_const hγ.le
  have hsq : ∀ β, tail ρ β ^ γ = (tail ρ β ^ (γ/2))^2 := fun β => by
    rw [← rpow_natCast, ← rpow_mul (tail_nonneg β)]; congr 1; push_cast; ring
  have q0 : ∀ β, 0 ≤ tail ρ β ^ (γ/2) := fun β => rpow_nonneg (tail_nonneg β) _
  have q1 : ∀ β, tail ρ β ^ (γ/2) ≤ 1 := fun β => rpow_le_one (tail_nonneg β) (tail_le β) (by positivity)
  have qm : ∀ {β β'}, β ≤ β' → tail ρ β' ^ (γ/2) ≤ tail ρ β ^ (γ/2) := fun h =>
    rpow_le_rpow (tail_nonneg _) (tail_anti h) (by positivity)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro ε hε; exact ⟨0, fun t _ β _ => by simp [H.zero, p]; exact hε.le⟩
  set r : ℕ → ℕ → ℝ → ℝ := fun t n β => E t n β - p γ n * (tail ρ β ^ γ)^n with hr
  have rmeas : ∀ t n, Measurable (r t n) := fun t n =>
    (H.meas t n).sub (((tail_meas.pow_const γ).pow_const n).const_mul _)
  -- a priori bound
  have ap : ∀ t n β, 0 ≤ β → |r t n β| ≤ 2 * (tail ρ β ^ (γ/2))^n * (tail ρ β ^ (γ/2))^n := by
    intro t n β hβ
    have h1 := H.bd t n β hβ
    have h2 : 0 ≤ (tail ρ β ^ γ)^n := pow_nonneg (rpow_nonneg (tail_nonneg _) _) _
    have h3 : |p γ n * (tail ρ β ^ γ)^n| ≤ (tail ρ β ^ γ)^n := by
      rw [abs_mul, abs_of_nonneg (p_nonneg hγ n), abs_of_nonneg h2]
      exact mul_le_of_le_one_left h2 (p_le hγ n)
    have h4 : (tail ρ β ^ γ)^n = (tail ρ β ^ (γ/2))^n * (tail ρ β ^ (γ/2))^n := by
      rw [hsq, ← mul_pow, ← sq]
    calc |r t n β| ≤ |E t n β| + |p γ n * (tail ρ β ^ γ)^n| := abs_sub _ _
      _ ≤ 2 * (tail ρ β ^ γ)^n := by linarith
      _ = _ := by rw [h4]; ring
  have rle2 : ∀ t n β, 0 ≤ β → |r t n β| ≤ 2 := fun t n β hβ => (ap t n β hβ).trans (by
    have a := pow_le_one₀ (q0 β) (q1 β) (n := n)
    have b := pow_nonneg (q0 β) n
    nlinarith)
  -- error recursion
  have er : ∀ t β, 0 ≤ β → r (t+1) n β = (1 - tail ρ β) * r t n β +
      ∫ x in {x | β < |x|}, (r t n |x| + ∑ k ∈ range n, w (k+1) * (n.choose (k+1))
        * (tail ρ β ^ γ - tail ρ |x| ^ γ)^(k+1) * r t (n-(k+1)) |x|) ∂ρ := by
    intro t β hβ
    have bT : ∀ x : ℝ, β < |x| → |tail ρ β ^ γ - tail ρ |x| ^ γ| ≤ 1 := fun x hx => by
      have a1 : tail ρ |x| ^ γ ≤ tail ρ β ^ γ := rpow_le_rpow (tail_nonneg _) (tail_anti hx.le) hγ.le
      have a2 : tail ρ β ^ γ ≤ 1 := rpow_le_one (tail_nonneg β) (tail_le β) hγ.le
      have a3 : 0 ≤ tail ρ |x| ^ γ := rpow_nonneg (tail_nonneg _) _
      rw [abs_of_nonneg (by linarith)]; linarith
    have I : ∀ (F : ℕ → ℝ → ℝ), (∀ k, Measurable (F k)) → (∀ k β, 0 ≤ β → |F k β| ≤ 2) →
        Integrable (fun x => ∑ k ∈ range (n+1), w k * (n.choose k) * (tail ρ β ^ γ - tail ρ |x| ^ γ)^k
          * F (n-k) |x|) (ρ.restrict {x | β < |x|}) := by
      intro F hF hb
      refine integrable_finsetSum _ fun k _ => ?_
      refine Integrable.of_bound (C := |w k * (n.choose k)| * 2) ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        have := (hF (n-k)).comp (measurable_norm (α := ℝ))
        have h2 := (tail_meas (ρ := ρ)).comp (measurable_norm (α := ℝ))
        exact ((((h2.pow_const γ).const_sub _).pow_const k).const_mul _).mul this
      · refine (ae_restrict_iff' (mset β)).2 (Filter.Eventually.of_forall fun x hx => ?_)
        rw [norm_eq_abs, abs_mul, abs_mul (w k * _), abs_pow]
        have h1 := pow_le_one₀ (abs_nonneg _) (bT x hx) (n := k)
        have h2 := hb (n-k) |x| (abs_nonneg _)
        calc |w k * (n.choose k)| * (abs (tail ρ β ^ γ - tail ρ |x| ^ γ))^k * abs (F (n-k) |x|)
            ≤ |w k * (n.choose k)| * 1 * 2 := by gcongr
          _ = _ := by ring
    have hE2 : ∀ k β, 0 ≤ β → |E t k β| ≤ 2 := fun k β hβ => (H.bd t k β hβ).trans (by
      have := pow_le_one₀ (rpow_nonneg (tail_nonneg β) γ) (rpow_le_one (tail_nonneg β) (tail_le (ρ := ρ) β) hγ.le) (n := k)
      linarith)
    have hP2 : ∀ k β, 0 ≤ β → |p γ k * (tail ρ β ^ γ)^k| ≤ 2 := fun k β _ => by
      have h1 := pow_le_one₀ (rpow_nonneg (tail_nonneg β) γ) (rpow_le_one (tail_nonneg β) (tail_le (ρ := ρ) β) hγ.le) (n := k)
      have h2 : 0 ≤ (tail ρ β ^ γ)^k := pow_nonneg (rpow_nonneg (tail_nonneg _) _) _
      rw [abs_mul, abs_of_nonneg (p_nonneg hγ k), abs_of_nonneg h2]
      have := mul_le_one₀ (p_le hγ k) h2 h1
      linarith
    have J1 := I (E t) (H.meas t) hE2
    have J2 := I (fun k β => p γ k * (tail ρ β ^ γ)^k)
      (fun k => ((tail_meas.pow_const γ).pow_const k).const_mul _) hP2
    have fx := fixed_int hγ U n hβ
    have e1 : r (t+1) n β = (1 - tail ρ β) * r t n β +
        ((∫ x in {x | β < |x|}, ∑ k ∈ range (n+1), w k * (n.choose k) * (tail ρ β ^ γ - tail ρ |x| ^ γ)^k
            * E t (n-k) |x| ∂ρ) - ∫ x in {x | β < |x|}, ∑ k ∈ range (n+1), w k * (n.choose k)
            * (tail ρ β ^ γ - tail ρ |x| ^ γ)^k * (p γ (n-k) * (tail ρ |x| ^ γ)^(n-k)) ∂ρ) := by
      rw [fx]; simp only [hr]; rw [H.step t n β hβ]; ring
    rw [e1, ← integral_sub J1 J2]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← sum_sub_distrib, Finset.sum_range_succ', add_comm]
    simp only [w_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero, hr]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  set θ : ℝ := 1 / (γ/2*n + 1) with hθ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have θ0 : 0 < θ := by positivity
  have θ1 : θ < 1 := by rw [hθ, div_lt_one (by positivity)]; nlinarith [mul_pos (half_pos hγ) hn']
  -- the averaged bound
  have avg : ∀ β, 0 ≤ β → ∫ x in {x | β < |x|}, (tail ρ |x| ^ (γ/2))^n ∂ρ =
      θ * (tail ρ β * (tail ρ β ^ (γ/2))^n) := by
    intro β hβ
    have c : Continuous fun u : ℝ => u^(γ/2) := continuous_rpow_const (by positivity)
    rw [U β hβ (fun u => (u^(γ/2))^n) (by fun_prop)]
    have := int_e (half_pos hγ) n 0 (tail_nonneg (ρ := ρ) β)
    simpa [e, hθ] using this
  -- contraction
  have contr : ∀ A > 0, (∃ t₀, ∀ t ≥ t₀, ∀ β, 0 ≤ β → |r t n β| ≤ A * (tail ρ β ^ (γ/2))^n) →
      ∃ t₀, ∀ t ≥ t₀, ∀ β, 0 ≤ β → |r t n β| ≤ ((1+θ)/2*A) * (tail ρ β ^ (γ/2))^n := by
    rintro A hA ⟨t₁, h₁⟩
    set δ := (1-θ)/4*A/2^n with hδ
    have δ0 : 0 < δ := by have : 0 < 1 - θ := by linarith
                          positivity
    have ex : ∃ t₂, ∀ t ≥ t₂, ∀ m < n, ∀ β, 0 ≤ β → |r t m β| ≤ δ * (tail ρ β ^ (γ/2))^m := by
      choose! τ hτ using fun m (hm : m < n) => ih m hm δ δ0
      refine ⟨(range n).sup τ, fun t ht m hm β hβ => hτ m hm t (le_trans ?_ ht) β hβ⟩
      exact Finset.le_sup (f := τ) (by simpa using hm)
    obtain ⟨t₂, h₂⟩ := ex
    set B := θ*A + (1-θ)/4*A with hB
    have B0 : 0 ≤ B := by have : 0 < 1 - θ := by linarith
                          positivity
    have hBA : B + (1-θ)/4*A = (1+θ)/2*A := by rw [hB]; ring
    set T := max t₁ t₂ with hT
    -- one step
    have st : ∀ t ≥ T, ∀ β, 0 ≤ β → |r (t+1) n β| ≤ (1 - tail ρ β) * |r t n β| +
        tail ρ β * (B * (tail ρ β ^ (γ/2))^n) := by
      intro t ht β hβ
      rw [er t β hβ]
      have g1 := tail_le (ρ := ρ) β
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by linarith)]
      · set Q := (tail ρ β ^ (γ/2))^n with hQ
        have cI0 : Integrable (fun x : ℝ => (tail ρ |x| ^ (γ/2))^n) (ρ.restrict {x | β < |x|}) := by
          refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun x => ?_)
          · exact ((((tail_meas (ρ := ρ)).comp (measurable_norm (α := ℝ))).pow_const _).pow_const n).aestronglyMeasurable
          · change |(tail ρ |x| ^ (γ/2))^n| ≤ 1
            rw [abs_of_nonneg (pow_nonneg (q0 _) _)]
            exact pow_le_one₀ (q0 _) (q1 _)
        have cI : Integrable (fun x => A * (tail ρ |x| ^ (γ/2))^n + 2^n * δ * Q) (ρ.restrict {x | β < |x|}) :=
          (cI0.const_mul _).add (integrable_const _)
        have sb : ∀ x : ℝ, β < |x| → |∑ k ∈ range n, w (k+1) * (n.choose (k+1))
          * (tail ρ β ^ γ - tail ρ (abs x) ^ γ)^(k+1) * r t (n-(k+1)) (abs x)| ≤ 2^n * δ * Q := fun x hx =>
          sumbound n (q0 _) (qm hx.le) (q1 _) δ0.le (hsq β) (hsq (abs x)) (fun j => r t j (abs x)) fun k k1 kn =>
            h₂ t (le_trans (le_max_right _ _) ht) (n-k) (by omega) _ (abs_nonneg _)
        have b := norm_integral_le_of_norm_le cI (f := fun x => r t n |x| + ∑ k ∈ range n, w (k+1) * (n.choose (k+1))
          * (tail ρ β ^ γ - tail ρ |x| ^ γ)^(k+1) * r t (n-(k+1)) |x|)
          ((ae_restrict_iff' (mset β)).2 (Filter.Eventually.of_forall fun x (hx : β < |x|) => by
            rw [norm_eq_abs]
            exact (abs_add_le _ _).trans (add_le_add (h₁ t (le_trans (le_max_left _ _) ht) _ (abs_nonneg _)) (sb x hx))))
        rw [norm_eq_abs] at b
        refine b.trans (le_of_eq ?_)
        rw [integral_add (cI0.const_mul _) (integrable_const _), MeasureTheory.integral_const_mul, avg β hβ,
          MeasureTheory.integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
        change A * (θ * (tail ρ β * Q)) + tail ρ β * (2^n * δ * Q) = _
        have : 2^n * δ = (1-θ)/4*A := by rw [hδ]; field_simp
        rw [this, hB]; ring
    -- iterate
    have it : ∀ j β, 0 ≤ β → |r (T+j) n β| ≤ (B + (1 - tail ρ β)^j * A) * (tail ρ β ^ (γ/2))^n := by
      intro j β hβ
      have Q0 := pow_nonneg (q0 β) n
      have g1 := tail_le (ρ := ρ) β
      have g0 := tail_nonneg (ρ := ρ) β
      induction j with
      | zero =>
        have := h₁ T (le_max_left _ _) β hβ
        simp only [pow_zero, one_mul, add_zero]
        nlinarith [mul_nonneg B0 Q0]
      | succ j ihj =>
        have := st (T+j) (Nat.le_add_right _ _) β hβ
        have h3 := mul_le_mul_of_nonneg_left ihj (sub_nonneg.2 g1)
        rw [← add_assoc]
        refine this.trans ((add_le_add_left h3 _).trans (le_of_eq ?_))
        rw [pow_succ]; ring
    set A' := (1-θ)/4*A with hA'
    have A'0 : 0 < A' := by have : 0 < 1 - θ := by linarith
                            positivity
    -- small tails
    obtain ⟨η, η0, η1, hη⟩ : ∃ η > 0, η ≤ 1 ∧ ∀ g, 0 ≤ g → g ≤ η → 2 * (g^(γ/2))^n ≤ A' := by
      have c : ContinuousAt (fun g : ℝ => 2 * (g^(γ/2))^n) 0 := by
        have c : Continuous fun u : ℝ => u^(γ/2) := continuous_rpow_const (by positivity)
        exact Continuous.continuousAt (by fun_prop)
      have z : 2 * ((0:ℝ)^(γ/2))^n < A' := by
        rw [zero_rpow (by positivity), zero_pow hn.ne', mul_zero]; exact A'0
      obtain ⟨η, η0, h⟩ := Metric.eventually_nhds_iff.1 (c.eventually (gt_mem_nhds z))
      refine ⟨min (η/2) 1, by positivity, min_le_right _ _, fun g g0 g1 => (h ?_).le⟩
      rw [dist_zero_right, norm_eq_abs, abs_of_nonneg g0]
      linarith [g1.trans (min_le_left _ _)]
    obtain ⟨j₀, hj₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1-η) (by linarith) (by linarith)).eventually
      (gt_mem_nhds (div_pos A'0 hA))).exists_forall_of_atTop
    refine ⟨T + j₀, fun t ht β hβ => ?_⟩
    have Q0 := pow_nonneg (q0 β) n
    have g1 := tail_le (ρ := ρ) β
    rcases le_total (tail ρ β) η with hs | hl
    · refine (ap t n β hβ).trans (mul_le_mul_of_nonneg_right ?_ Q0)
      have := hη _ (tail_nonneg β) hs
      linarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right T j₀).trans ht)
      refine (it j β hβ).trans ?_
      gcongr
      have h4 : (1 - tail ρ β)^j ≤ (1-η)^j := pow_le_pow_left₀ (by linarith) (by linarith) _
      have h5 := hj₀ j (by omega)
      rw [lt_div_iff₀ hA] at h5
      have h6 := mul_le_mul_of_nonneg_right h4 hA.le
      linarith
  -- iterate the contraction
  have κ1 : (1+θ)/2 < 1 := by linarith
  have κ0 : 0 < (1+θ)/2 := by linarith
  have all : ∀ j : ℕ, ∃ t₀, ∀ t ≥ t₀, ∀ β, 0 ≤ β → |r t n β| ≤ (((1+θ)/2)^j*2) * (tail ρ β ^ (γ/2))^n := by
    intro j
    induction j with
    | zero =>
      refine ⟨0, fun t _ β hβ => (ap t n β hβ).trans ?_⟩
      have := pow_le_one₀ (q0 β) (q1 β) (n := n)
      have := pow_nonneg (q0 β) n
      rw [pow_zero, one_mul]; nlinarith
    | succ j ihj =>
      have := contr _ (by positivity) ihj
      rwa [← mul_assoc, ← pow_succ'] at this
  intro ε hε
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one κ0.le κ1).eventually
    (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨t₀, h⟩ := all j
  refine ⟨t₀, fun t ht β hβ => (h t ht β hβ).trans ?_⟩
  gcongr
  · exact pow_nonneg (q0 β) n
  · linarith
end Preisach
end

section
open Real MeasureTheory Set Finset ProbabilityTheory Filter Topology
namespace Preisach

/-! ### The model -/

/-- A symmetric Preisach unit with threshold `α`, in state `s`, after the input `x`:
up if `x ≥ α`, down if `x ≤ -α`, unchanged otherwise. -/
noncomputable def upd (x s α : ℝ) : ℝ := if α ≤ x then 1 else if x ≤ -α then -1 else s

/-- the states of all units after the inputs `x 0, …, x (t-1)`, from the initial states `s₀` -/
noncomputable def state (s₀ : ℝ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => s₀
  | (t+1) => fun α => upd (x t) (state s₀ x t α) α

/-- the output: the superposition of all units with the Preisach weight `μ` on thresholds `α > 0` -/
noncomputable def output (μ : Measure ℝ) (s₀ : ℝ → ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∫ α in Ioi 0, state s₀ x t α ∂μ

/-- output of the units with threshold above `β` -/
noncomputable def Z (μ : Measure ℝ) (s₀ : ℝ → ℝ) (x : ℕ → ℝ) (t : ℕ) (β : ℝ) : ℝ :=
  ∫ α in Ioi β, state s₀ x t α ∂μ

section det
variable {μ : Measure ℝ} {s₀ : ℝ → ℝ} (hs : Measurable s₀) (hb : ∀ α, |s₀ α| ≤ 1)

include hb in
lemma state_bd (x : ℕ → ℝ) (t : ℕ) (α : ℝ) : |state s₀ x t α| ≤ 1 := by
  induction t with
  | zero => exact hb α
  | succ t ih => simp only [state, upd]; split_ifs <;> simp [ih]

lemma state_congr {x x' : ℕ → ℝ} (t : ℕ) (h : ∀ i < t, x i = x' i) : state s₀ x t = state s₀ x' t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [state]; rw [ih fun i hi => h i (by omega), h t (by omega)]

include hs in
lemma state_meas (t : ℕ) : Measurable fun q : (ℕ → ℝ) × ℝ => state s₀ q.1 t q.2 := by
  induction t with
  | zero => exact hs.comp measurable_snd
  | succ t ih =>
    have m1 : Measurable fun q : (ℕ → ℝ) × ℝ => q.1 t := (measurable_pi_apply t).comp measurable_fst
    simp only [state, upd]
    exact Measurable.ite (measurableSet_le measurable_snd m1) measurable_const
      (Measurable.ite (measurableSet_le m1 measurable_snd.neg) measurable_const ih)

include hs in
lemma state_meas' (x : ℕ → ℝ) (t : ℕ) : Measurable (state s₀ x t) :=
  (state_meas hs t).comp (measurable_const.prodMk measurable_id)

lemma Z_congr {x x' : ℕ → ℝ} (t : ℕ) (h : ∀ i < t, x i = x' i) : Z μ s₀ x t = Z μ s₀ x' t := by
  unfold Z; rw [state_congr t h]

include hs in
lemma Z_meas [SFinite μ] (t : ℕ) : Measurable fun q : (ℕ → ℝ) × ℝ => Z μ s₀ q.1 t q.2 := by
  have : (fun q : (ℕ → ℝ) × ℝ => Z μ s₀ q.1 t q.2) =
      fun q => ∫ α, (if q.2 < α then state s₀ q.1 t α else 0) ∂μ := by
    funext q
    unfold Z
    rw [← integral_indicator measurableSet_Ioi]
    rfl
  rw [this]
  have m : Measurable fun r : ((ℕ → ℝ) × ℝ) × ℝ => if r.1.2 < r.2 then state s₀ r.1.1 t r.2 else 0 :=
    Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd)
      ((state_meas hs t).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const
  exact (m.stronglyMeasurable.integral_prod_right').measurable

variable {T : ℝ → ℝ} (hT : ∀ β, 0 ≤ β → μ (Ioi β) = ENNReal.ofReal (T β)) (hT0 : ∀ β, 0 ≤ T β)

include hs hb hT in
lemma state_int (x : ℕ → ℝ) (t : ℕ) {β : ℝ} (hβ : 0 ≤ β) : IntegrableOn (state s₀ x t) (Ioi β) μ := by
  have : IsFiniteMeasure (μ.restrict (Ioi β)) := ⟨by rw [Measure.restrict_apply_univ, hT β hβ]; exact ENNReal.ofReal_lt_top⟩
  exact Integrable.of_bound (C := 1) (state_meas' hs x t).aestronglyMeasurable
    (Eventually.of_forall fun α => state_bd hb x t α)

include hb hT hT0 in
lemma Z_bd (x : ℕ → ℝ) (t : ℕ) {β : ℝ} (hβ : 0 ≤ β) : |Z μ s₀ x t β| ≤ T β := by
  have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := Ioi β) (f := state s₀ x t) (C := 1)
    (by rw [hT β hβ]; exact ENNReal.ofReal_lt_top) fun α _ => state_bd hb x t α
  rwa [one_mul, measureReal_def, hT β hβ, ENNReal.toReal_ofReal (hT0 β)] at this

lemma Z_step0 (x : ℕ → ℝ) (t : ℕ) {β : ℝ} (h : |x t| ≤ β) : Z μ s₀ x (t+1) β = Z μ s₀ x t β := by
  refine setIntegral_congr_fun measurableSet_Ioi fun α (hα : β < α) => ?_
  have := abs_le.1 h
  simp only [state, upd]
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

/-- sign -/
noncomputable def sg (x : ℝ) : ℝ := if 0 < x then 1 else -1

include hs hb hT hT0 in
lemma Z_step1 (x : ℕ → ℝ) (t : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : β < |x t|) :
    Z μ s₀ x (t+1) β = sg (x t) * (T β - T |x t|) + Z μ s₀ x t |x t| := by
  unfold Z
  have hu : Ioi β = Ioc β |x t| ∪ Ioi |x t| := (Ioc_union_Ioi_eq_Ioi h.le).symm
  have i1 := state_int hs hb hT x (t+1) hβ
  have dj : Disjoint (Ioc β |x t|) (Ioi |x t|) := Set.disjoint_left.2 fun a ha hb => not_lt.2 ha.2 hb
  rw [hu, setIntegral_union dj measurableSet_Ioi
    (i1.mono_set (by rw [hu]; exact subset_union_left)) (i1.mono_set (by rw [hu]; exact subset_union_right))]
  congr 1
  · have e : EqOn (state s₀ x (t+1)) (fun _ => sg (x t)) (Ioc β |x t|) := by
      intro α hα
      have a0 : 0 < α := hβ.trans_lt hα.1
      simp only [state, upd, sg]
      rcases lt_or_ge 0 (x t) with hx | hx
      · rw [abs_of_pos hx] at hα; rw [ite_eq_left hα.2, ite_eq_left hx]
      · have := hα.2; rw [abs_of_nonpos hx] at this
        rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_right (not_lt.2 hx)]
    rw [setIntegral_congr_fun measurableSet_Ioc e, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    have d : μ (Ioi β) = μ (Ioc β |x t|) + μ (Ioi |x t|) := by
      rw [hu]; exact measure_union dj measurableSet_Ioi
    have f1 : μ (Ioc β |x t|) ≠ ⊤ := ne_top_of_le_ne_top (by rw [hT β hβ]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun a ha => ha.1 : μ (Ioc β |x t|) ≤ μ (Ioi β))
    have := congrArg ENNReal.toReal d
    rw [ENNReal.toReal_add f1 (by rw [hT _ (abs_nonneg _)]; exact ENNReal.ofReal_ne_top), hT β hβ,
      hT _ (abs_nonneg _), ENNReal.toReal_ofReal (hT0 _), ENNReal.toReal_ofReal (hT0 _)] at this
    rw [measureReal_def]; linarith
  · refine setIntegral_congr_fun measurableSet_Ioi fun α (hα : |x t| < α) => ?_
    have := abs_lt.1 hα
    simp only [state, upd]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
end det

/-! ### The law of the size of the input -/
section unif
variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] [NullSingletonClass ρ]

lemma abs_null (a : ℝ) : ρ {x | |x| = a} = 0 := by
  refine measure_mono_null (t := {a} ∪ {-a}) (fun x hx => ?_) (measure_union_null (measure_singleton _) (measure_singleton _))
  rcases eq_or_eq_neg_of_abs_eq hx with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma mabs : Measurable (abs : ℝ → ℝ) := measurable_norm
omit [NullSingletonClass ρ] in
lemma pabs : IsProbabilityMeasure (ρ.map abs) :=
  (Measure.isProbabilityMeasure_map_iff mabs.aemeasurable).2 inferInstance

omit [NullSingletonClass ρ] in
lemma tail_eq_cdf (β : ℝ) : tail ρ β = 1 - cdf (ρ.map abs) β := by
  have := pabs (ρ := ρ)
  rw [cdf_eq_real, map_measureReal_apply mabs measurableSet_Iic]
  have : {x : ℝ | β < |x|} = (abs ⁻¹' Iic β)ᶜ := by ext x; simp
  rw [tail, this, measureReal_compl (mabs measurableSet_Iic)]; simp

lemma tail_cont : Continuous (tail ρ) := by
  have := pabs (ρ := ρ)
  have : tail ρ = fun β => 1 - cdf (ρ.map abs) β := funext tail_eq_cdf
  rw [this]
  refine continuous_const.sub (continuous_iff_continuousAt.2 fun a => ?_)
  rw [(monotone_cdf _).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h := StieltjesFunction.measure_singleton (cdf (ρ.map abs)) a
  rw [measure_cdf, Measure.map_apply mabs (measurableSet_singleton a)] at h
  have n : ρ (abs ⁻¹' {a}) = 0 := abs_null a
  rw [n] at h
  have h2 := ENNReal.ofReal_eq_zero.1 h.symm
  have h3 := (monotone_cdf (ρ.map abs)).leftLim_le (le_refl a)
  linarith

lemma tail_lim : Tendsto (tail ρ) atTop (𝓝 0) := by
  have := pabs (ρ := ρ)
  have : tail ρ = fun β => 1 - cdf (ρ.map abs) β := funext tail_eq_cdf
  rw [this]
  simpa using (tendsto_cdf_atTop (ρ.map abs)).const_sub 1

lemma tail_zero : tail ρ 0 = 1 := by
  have : {x : ℝ | 0 < |x|} = {x | |x| = 0}ᶜ := by ext x; simp
  rw [tail, this, measureReal_compl (by simpa using measurableSet_singleton (0:ℝ)), measureReal_def, measureReal_def, abs_null]
  simp

/-- every value strictly between `0` and `tail ρ β` is attained above `β` -/
lemma tail_surj {β v : ℝ} (h0 : 0 < v) (h1 : v ≤ tail ρ β) : ∃ a ≥ β, tail ρ a = v := by
  obtain ⟨b, hb, hβb⟩ := ((tail_lim (ρ := ρ)).eventually (gt_mem_nhds h0)).and (eventually_ge_atTop β) |>.exists
  obtain ⟨a, ha, h⟩ := intermediate_value_Icc' hβb (tail_cont (ρ := ρ)).continuousOn ⟨hb.le, h1⟩
  exact ⟨a, ha.1, h⟩

lemma unif : Unif ρ := by
  intro β hβ φ hφ
  set g := tail ρ β with hg
  have g0 : 0 ≤ g := tail_nonneg β
  have mt : Measurable fun x : ℝ => tail ρ |x| := tail_meas.comp measurable_norm
  have key : (ρ.restrict {x | β < |x|}).map (fun x => tail ρ |x|) = volume.restrict (Ioc 0 g) := by
    refine Measure.ext_of_Iic _ _ fun v => ?_
    rw [Measure.map_apply mt measurableSet_Iic, Measure.restrict_apply (mt measurableSet_Iic),
      Measure.restrict_apply measurableSet_Iic, Set.inter_comm (Iic v), Ioc_inter_Iic, Real.volume_Ioc, sub_zero]
    set S := (fun x : ℝ => tail ρ |x|) ⁻¹' Iic v ∩ {x | β < |x|} with hS
    have m0 : 0 ≤ ρ.real S := measureReal_nonneg
    have m1 : ρ.real S ≤ g := measureReal_mono inter_subset_right
    have up : ∀ v', 0 < v' → v < v' → v' ≤ g → ρ.real S ≤ v' := by
      intro v' h0 h1 h2
      obtain ⟨a, -, ha⟩ := tail_surj h0 h2
      rw [← ha]
      refine measureReal_mono fun x hx => ?_
      by_contra hc
      have hc' : |x| ≤ a := not_lt.1 hc
      have h3 : tail ρ |x| ≤ v := hx.1
      have := tail_anti (ρ := ρ) hc'
      linarith
    have lo : min g v ≤ ρ.real S := by
      rcases le_total g v with h | h
      · rw [min_eq_left h]
        exact measureReal_mono fun x hx => ⟨(tail_anti (ρ := ρ) (le_of_lt hx)).trans h, hx⟩
      · rw [min_eq_right h]
        rcases le_or_gt v 0 with h0 | h0
        · exact h0.trans m0
        · obtain ⟨a, hba, ha⟩ := tail_surj h0 h
          rw [← ha]
          exact measureReal_mono fun x (hx : a < |x|) =>
            ⟨(tail_anti (ρ := ρ) hx.le).trans ha.le, lt_of_le_of_lt hba hx⟩
    have hi : ρ.real S ≤ max 0 (min g v) := by
      by_contra hc
      have hc := not_le.1 hc
      have c0 := (max_lt_iff.1 hc).1
      have c1 : v < ρ.real S := by
        rcases min_lt_iff.1 (max_lt_iff.1 hc).2 with h | h
        · linarith
        · exact h
      have := up ((max 0 v + ρ.real S)/2) (by linarith [le_max_left 0 v]) (by linarith [le_max_right 0 v])
        (by linarith [max_lt c0 c1])
      linarith [max_lt c0 c1]
    rw [← ofReal_measureReal (μ := ρ) (s := S)]
    rcases le_total 0 (min g v) with h | h
    · rw [max_eq_right h] at hi; rw [le_antisymm hi lo]
    · rw [max_eq_left h] at hi; rw [ENNReal.ofReal_of_nonpos hi, ENNReal.ofReal_of_nonpos h]
  rw [intervalIntegral.integral_of_le g0, ← key, integral_map mt.aemeasurable hφ.aestronglyMeasurable]
end unif
end Preisach
end

section
open Real MeasureTheory Set Finset ProbabilityTheory Filter Topology
namespace Preisach

lemma sg_pow (k : ℕ) (x : ℝ) (hx : x ≠ 0) : sg x ^ k + sg (-x) ^ k = 2 * w k := by
  unfold sg w
  rcases lt_or_gt_of_ne hx with h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left (by linarith)]; ring
  · rw [ite_eq_left h, ite_eq_right (by linarith)]; ring

lemma sg_abs (x : ℝ) : |sg x| = 1 := by unfold sg; split_ifs <;> simp

lemma sg_meas : Measurable sg := Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- averaging over the sign of a symmetric input -/
lemma symm_avg {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (sym : ρ.map (fun x => -x) = ρ) {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) (h : ℕ → ℝ → ℝ) (hm : ∀ k, Measurable (h k)) (C : ℕ → ℝ) (hC : ∀ k x, β < x → |h k x| ≤ C k) :
    ∫ x in {x | β < |x|}, ∑ k ∈ range n, sg x ^ k * h k |x| ∂ρ =
    ∫ x in {x | β < |x|}, ∑ k ∈ range n, w k * h k |x| ∂ρ := by
  have ii : ∀ (s : ℝ → ℝ), Measurable s → (∀ x, |s x| = 1) →
      IntegrableOn (fun x => ∑ k ∈ range n, s x ^ k * h k |x|) {x | β < |x|} ρ := by
    intro s ms hs
    refine integrable_finsetSum _ fun k _ => ?_
    refine Integrable.of_bound (C := C k) ((ms.pow_const k).mul ((hm k).comp measurable_norm)).aestronglyMeasurable ?_
    refine (ae_restrict_mem (mset β)).mono fun x hx => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, hs, one_pow, one_mul]
    exact hC k _ hx
  have e : ∫ x in {x | β < |x|}, ∑ k ∈ range n, sg x ^ k * h k |x| ∂ρ =
      ∫ x in {x | β < |x|}, ∑ k ∈ range n, sg (-x) ^ k * h k |x| ∂ρ := by
    conv_lhs => rw [← sym]
    rw [setIntegral_map (mset β) ?_ measurable_neg.aemeasurable]
    · simp only [abs_neg]
      congr 2
      ext x; simp
    · exact (Finset.measurable_fun_sum _ fun k _ => (sg_meas.pow_const k).mul ((hm k).comp measurable_norm)).aestronglyMeasurable
  have s : ∫ x in {x | β < |x|}, ∑ k ∈ range n, sg x ^ k * h k |x| ∂ρ +
      ∫ x in {x | β < |x|}, ∑ k ∈ range n, sg (-x) ^ k * h k |x| ∂ρ =
      2 * ∫ x in {x | β < |x|}, ∑ k ∈ range n, w k * h k |x| ∂ρ := by
    rw [← integral_add (ii _ sg_meas sg_abs) (ii (fun x => sg (-x)) (sg_meas.comp measurable_neg) fun x => sg_abs _),
      ← integral_const_mul]
    refine setIntegral_congr_fun (mset β) fun x hx => ?_
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : β < |(0:ℝ)| := hx
      simp at this; linarith
    show _ + _ = 2 * _
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← add_mul, sg_pow k x hx0, mul_assoc]
  linarith

lemma Z_comp {A : Type*} [MeasurableSpace A] {μ : Measure ℝ} [SFinite μ] {s₀ : ℝ → ℝ} (hs : Measurable s₀) (t : ℕ)
    (g : A → ℕ → ℝ) (b : A → ℝ) (hg : Measurable g) (hb : Measurable b) :
    Measurable fun r => Z μ s₀ (g r) t (b r) :=
by
  have h1 : Measurable fun r : A => (g r, b r) := hg.prodMk hb
  have h2 := Z_meas (μ := μ) hs t
  generalize hF : (fun q : (ℕ → ℝ) × ℝ => Z μ s₀ q.1 t q.2) = F at h2
  have e : (fun r => Z μ s₀ (g r) t (b r)) = fun r => F (g r, b r) := by subst hF; rfl
  rw [e]
  exact h2.comp h1

section main
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  (mX : ∀ i, Measurable (X i)) (iX : iIndepFun X P)
  {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (lX : ∀ i, P.map (X i) = ρ)

/-- the inputs before time `t`, continued by zero -/
noncomputable def past (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℕ → ℝ := fun i => if i < t then X i ω else 0

include mX in
lemma past_meas (t : ℕ) : Measurable (past X t) := by
  refine Measurable.of_eval fun i => ?_
  unfold past; split_ifs
  · exact mX i
  · exact measurable_const

include mX iX lX in
lemma law_joint (t : ℕ) : P.map (fun ω => (past X t ω, X t ω)) = (P.map (past X t)).prod ρ := by
  have h := iX.indepFun_finset (range t) {t} (by simp) mX
  let f : (range t → ℝ) → (ℕ → ℝ) := fun g i => if h : i ∈ range t then g ⟨i, h⟩ else 0
  let g : (({t} : Finset ℕ) → ℝ) → ℝ := fun g => g ⟨t, by simp⟩
  have mf : Measurable f := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ range t
    · simp only [f, hi, dite_true]; exact measurable_pi_apply _
    · simp only [f, hi, dite_false]; exact measurable_const
  have mg : Measurable g := measurable_pi_apply _
  have h2 := h.comp mf mg
  have e1 : f ∘ (fun a (i : range t) => X i a) = past X t := by
    funext ω i
    by_cases hi : i < t <;> simp [f, past, hi]
  have e2 : g ∘ (fun a (i : ({t} : Finset ℕ)) => X i a) = X t := rfl
  rw [e1, e2] at h2
  rw [(indepFun_iff_map_prod_eq_prod_map_map (past_meas mX t).aemeasurable (mX t).aemeasurable).1 h2, lX]

variable {μ : Measure ℝ} [SFinite μ] {s₀ : ℝ → ℝ} (hs : Measurable s₀) (hb : ∀ α, |s₀ α| ≤ 1) {γ : ℝ} (hγ : 0 < γ)
  (hμ : ∀ β, 0 ≤ β → μ (Ioi β) = ENNReal.ofReal (tail ρ β ^ γ))

/-- moments of the output of the units above `β` -/
noncomputable def mom (P : Measure Ω) (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (s₀ : ℝ → ℝ) (t n : ℕ) (β : ℝ) : ℝ :=
  ∫ ω, Z μ s₀ (fun i => X i ω) t β ^ n ∂P

omit [IsProbabilityMeasure P] in
include mX hs in
lemma mom_past (t n : ℕ) (β : ℝ) : mom P X μ s₀ t n β = ∫ q, Z μ s₀ q t β ^ n ∂(P.map (past X t)) := by
  have m : Measurable fun q : ℕ → ℝ => Z μ s₀ q t β ^ n :=
    ((Z_meas hs t).comp (measurable_id.prodMk measurable_const)).pow_const n
  rw [integral_map (past_meas mX t).aemeasurable m.aestronglyMeasurable]
  unfold mom
  congr 1; funext ω
  rw [Z_congr (x := fun i => X i ω) (x' := past X t ω) t fun i hi => by simp [past, hi]]

set_option maxHeartbeats 1000000 in
include mX hs hb hμ hγ iX lX in
lemma mom_rec (sym : ρ.map (fun x => -x) = ρ) : Rec ρ γ (mom P X μ s₀) := by
  have T0 : ∀ β, 0 ≤ tail ρ β ^ γ := fun β => rpow_nonneg (tail_nonneg β) _
  have mT : Measurable fun β => tail ρ β ^ γ := tail_meas.pow_const γ
  have ZB : ∀ (x : ℕ → ℝ) t β, 0 ≤ β → |Z μ s₀ x t β| ≤ tail ρ β ^ γ := fun x t β hβ =>
    Z_bd (T := fun β => tail ρ β ^ γ) hb hμ T0 x t hβ
  have bd : ∀ (x : ℕ → ℝ) t n β, 0 ≤ β → ‖Z μ s₀ x t β ^ n‖ ≤ (tail ρ β ^ γ)^n := by
    intro x t n β hβ
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ZB x t _ hβ) n
  have bd' : ∀ t n β, 0 ≤ β → |mom P X μ s₀ t n β| ≤ (tail ρ β ^ γ) ^ n := by
    intro t n β hβ
    have := norm_integral_le_of_norm_le_const (μ := P) (Eventually.of_forall fun ω => bd (fun i => X i ω) t n β hβ)
    simpa [mom] using this
  have mm : ∀ t n, Measurable (mom P X μ s₀ t n) := by
    intro t n
    have : Measurable fun r : ℝ × Ω => Z μ s₀ (fun i => X i r.2) t r.1 ^ n :=
      (Z_comp hs t (fun r : ℝ × Ω => fun i => X i r.2) (fun r => r.1) (Measurable.of_eval fun i => (mX i).comp measurable_snd) measurable_fst).pow_const n
    exact (this.stronglyMeasurable.integral_prod_right').measurable
  refine ⟨bd', fun t β => by simp [mom], mm, ?_⟩
  intro t n β hβ
  have T1 : ∀ β, tail ρ β ^ γ ≤ 1 := fun β => rpow_le_one (tail_nonneg β) (tail_le β) hγ.le
  have mp := past_meas mX t
  have pν : IsProbabilityMeasure (P.map (past X t)) := (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance
  let G : (ℕ → ℝ) × ℝ → ℝ := fun r => (if β < |r.2| then
    sg r.2 * (tail ρ β ^ γ - tail ρ |r.2| ^ γ) + Z μ s₀ r.1 t |r.2| else Z μ s₀ r.1 t β)^n
  have ma : Measurable fun r : (ℕ → ℝ) × ℝ => |r.2| := measurable_norm.comp measurable_snd
  have mG : Measurable G := by
    refine Measurable.pow_const (Measurable.ite (measurableSet_lt measurable_const ma) ?_ ?_) n
    · exact ((sg_meas.comp measurable_snd).mul (measurable_const.sub (mT.comp ma))).add
        (Z_comp hs t (fun r : (ℕ → ℝ) × ℝ => r.1) (fun r => |r.2|) measurable_fst ma)
    · exact Z_comp hs t (fun r : (ℕ → ℝ) × ℝ => r.1) (fun _ => β) measurable_fst measurable_const
  have bG : ∀ r, ‖G r‖ ≤ 1 := by
    intro r
    simp only [G, norm_pow, Real.norm_eq_abs]
    refine pow_le_one₀ (abs_nonneg _) ?_
    split_ifs with h
    · have h1 := ZB r.1 t _ (abs_nonneg r.2)
      have h2 : tail ρ |r.2| ^ γ ≤ tail ρ β ^ γ := rpow_le_rpow (tail_nonneg _) (tail_anti h.le) hγ.le
      calc _ ≤ abs (sg r.2 * (tail ρ β ^ γ - tail ρ |r.2| ^ γ)) + abs (Z μ s₀ r.1 t |r.2|) := abs_add_le _ _
        _ ≤ (tail ρ β ^ γ - tail ρ |r.2| ^ γ) + tail ρ |r.2| ^ γ := by
          rw [abs_mul, sg_abs, one_mul, abs_of_nonneg (by linarith)]; linarith
        _ ≤ 1 := by linarith [T1 β]
    · exact (ZB r.1 t _ hβ).trans (T1 β)
  have s1 : mom P X μ s₀ (t+1) n β = ∫ ω, G (past X t ω, X t ω) ∂P := by
    unfold mom
    congr 1; funext ω
    simp only [G]
    congr 1
    have hc : Z μ s₀ (past X t ω) t = Z μ s₀ (fun i => X i ω) t :=
      Z_congr t fun i hi => by simp [past, hi]
    rw [hc]
    split_ifs with h
    · exact Z_step1 (T := fun β => tail ρ β ^ γ) hs hb hμ T0 (fun i => X i ω) t hβ h
    · exact Z_step0 (fun i => X i ω) t (not_lt.1 h)
  have iG : Integrable G ((P.map (past X t)).prod ρ) :=
    Integrable.of_bound (C := 1) mG.aestronglyMeasurable (Eventually.of_forall bG)
  have s2 : ∫ ω, G (past X t ω, X t ω) ∂P = ∫ x, ∫ q, G (q, x) ∂(P.map (past X t)) ∂ρ := by
    rw [← integral_prod_symm G iG, ← law_joint mX iX lX t, integral_map (mp.prodMk (mX t)).aemeasurable mG.aestronglyMeasurable]
  have iGx : Integrable (fun x => ∫ q, G (q, x) ∂(P.map (past X t))) ρ := iG.integral_prod_right
  rw [s1, s2, ← integral_add_compl (mset β) iGx, add_comm]
  congr 1
  · have : ∀ x ∈ {x : ℝ | β < |x|}ᶜ, ∫ q, G (q, x) ∂(P.map (past X t)) = mom P X μ s₀ t n β := by
      intro x hx
      have hx : ¬ β < |x| := hx
      simp only [G, hx, ite_false]
      exact (mom_past mX hs t n β).symm
    rw [setIntegral_congr_fun (mset β).compl this, setIntegral_const, smul_eq_mul, measureReal_compl (mset β)]
    simp [tail]
  · have h1 : ∀ x ∈ {x : ℝ | β < |x|}, ∫ q, G (q, x) ∂(P.map (past X t)) =
        ∑ k ∈ range (n+1), sg x ^ k * ((n.choose k) * (tail ρ β ^ γ - tail ρ |x| ^ γ)^k * mom P X μ s₀ t (n-k) |x|) := by
      intro x hx
      have hx : β < |x| := hx
      simp only [G, hx, ite_true]
      simp only [add_pow]
      rw [integral_finsetSum]
      · refine sum_congr rfl fun k _ => ?_
        rw [mom_past mX hs t (n-k) |x|, integral_mul_const, integral_const_mul, mul_pow]; ring
      · intro k _
        refine ((Integrable.of_bound (C := (tail ρ |x| ^ γ)^(n-k)) ?_ (Eventually.of_forall fun q => bd q t (n-k) _ (abs_nonneg x))).const_mul _).mul_const _
        exact ((Z_comp hs t (fun q : ℕ → ℝ => q) (fun _ => |x|) measurable_id measurable_const).pow_const _).aestronglyMeasurable
    rw [setIntegral_congr_fun (mset β) h1,
      symm_avg sym hβ (n+1) (fun k a => (n.choose k) * (tail ρ β ^ γ - tail ρ a ^ γ)^k * mom P X μ s₀ t (n-k) a)
        (fun k => ((measurable_const.sub mT).pow_const k |>.const_mul _).mul (mm t (n-k)))
        (fun k => n.choose k * 1 * 1) ?_]
    · refine setIntegral_congr_fun (mset β) fun x _ => sum_congr rfl fun k _ => ?_
      ring
    · intro k a ha
      have h2 : tail ρ a ^ γ ≤ tail ρ β ^ γ := rpow_le_rpow (tail_nonneg _) (tail_anti ha.le) hγ.le
      have h3 := bd' t (n-k) a (hβ.trans ha.le)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_of_nonneg (by linarith)]
      gcongr
      · exact pow_le_one₀ (by linarith) (by linarith [T1 β, T0 a])
      · exact h3.trans (pow_le_one₀ (T0 a) (T1 a))

set_option maxHeartbeats 1000000 in
include mX hs hb hμ hγ iX lX in
/-- **Theorem** (the conjecture (22) of Schubert and Radons). -/
theorem main [NullSingletonClass ρ] (sym : ρ.map (fun x => -x) = ρ) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun t => ∫ ω, f (output μ s₀ (fun i => X i ω) t) ∂P) atTop
      (𝓝 (∫ y in (-1:ℝ)..1, f y * dens (1/(2*γ)) y)) := by
  have R := mom_rec mX iX lX hs hb hγ hμ sym
  have t0 : tail ρ 0 = 1 := tail_zero
  have T0 : ∀ β, 0 ≤ tail ρ β ^ γ := fun β => rpow_nonneg (tail_nonneg β) _
  have ZB : ∀ (x : ℕ → ℝ) t β, 0 ≤ β → |Z μ s₀ x t β| ≤ tail ρ β ^ γ := fun x t β hβ =>
    Z_bd (T := fun β => tail ρ β ^ γ) hb hμ T0 x t hβ
  have o : ∀ t ω, output μ s₀ (fun i => X i ω) t = Z μ s₀ (fun i => X i ω) t 0 := fun _ _ => rfl
  have ob : ∀ t ω, output μ s₀ (fun i => X i ω) t ∈ Icc (-1:ℝ) 1 := by
    intro t ω
    have := ZB (fun i => X i ω) t _ le_rfl
    rw [t0, one_rpow] at this
    rw [o]; exact abs_le.1 this
  have mo : ∀ t, Measurable fun ω => output μ s₀ (fun i => X i ω) t := fun t =>
    Z_comp hs t (fun ω => fun i => X i ω) (fun _ => 0) (Measurable.of_eval mX) measurable_const
  have a0 : 0 < 1/(2*γ) := by positivity
  have M : ∀ n, Tendsto (fun t => ∫ ω, output μ s₀ (fun i => X i ω) t ^ n ∂P) atTop
      (𝓝 (∫ y in (-1:ℝ)..1, y^n * dens (1/(2*γ)) y)) := by
    intro n
    rw [moment hγ n, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := R.conv hγ (unif (ρ := ρ)) n (ε/2) (by positivity)
    refine ⟨N, fun t ht => ?_⟩
    have := hN t ht 0 le_rfl
    simp only [t0, one_rpow, one_pow, mul_one] at this
    rw [Real.dist_eq]
    exact lt_of_le_of_lt this (by linarith)
  have dI := dens_int a0
  have ci : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable (fun y => g y * dens (1/(2*γ)) y) volume (-1) 1 :=
    fun g hg => dI.continuousOn_mul hg.continuousOn
  have io : ∀ (g : ℝ → ℝ), Continuous g → ∀ t, Integrable (fun ω => g (output μ s₀ (fun i => X i ω) t)) P := by
    intro g hg t
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1:ℝ) 1) hg.continuousOn
    exact Integrable.of_bound (C := C) (hg.measurable.comp (mo t)).aestronglyMeasurable
      (Eventually.of_forall fun ω => hC _ (ob t ω))
  have Pol : ∀ q : Polynomial ℝ, Tendsto (fun t => ∫ ω, q.eval (output μ s₀ (fun i => X i ω) t) ∂P) atTop
      (𝓝 (∫ y in (-1:ℝ)..1, q.eval y * dens (1/(2*γ)) y)) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q r hq hr =>
      simp only [Polynomial.eval_add, add_mul]
      rw [intervalIntegral.integral_add (ci _ q.continuous) (ci _ r.continuous)]
      refine (hq.add hr).congr fun t => ?_
      exact (integral_add (io _ q.continuous t) (io _ r.continuous t)).symm
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      refine ((M n).const_mul a).congr fun t => ?_
      rw [integral_const_mul]
  have one : ∫ y in (-1:ℝ)..1, dens (1/(2*γ)) y = 1 := by
    have := moment hγ 0; simpa [p] using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn (ε/4) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (Pol q) (ε/4) (by positivity)
  refine ⟨N, fun t ht => ?_⟩
  have h1 := hN t ht
  rw [Real.dist_eq] at h1 ⊢
  have h2 : |(∫ ω, q.eval (output μ s₀ (fun i => X i ω) t) ∂P) - ∫ ω, f (output μ s₀ (fun i => X i ω) t) ∂P| ≤ ε/4 := by
    rw [← integral_sub (io _ q.continuous t) (io _ hf t)]
    have := norm_integral_le_of_norm_le_const (μ := P) (C := ε/4)
      (f := fun ω => q.eval (output μ s₀ (fun i => X i ω) t) - f (output μ s₀ (fun i => X i ω) t))
      (Eventually.of_forall fun ω => (hq _ (ob t ω)).le)
    simpa using this
  have h3 : |(∫ y in (-1:ℝ)..1, q.eval y * dens (1/(2*γ)) y) - ∫ y in (-1:ℝ)..1, f y * dens (1/(2*γ)) y| ≤ ε/4 := by
    rw [← intervalIntegral.integral_sub (ci _ q.continuous) (ci _ hf)]
    calc _ ≤ ∫ y in (-1:ℝ)..1, ε/4 * dens (1/(2*γ)) y := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ (dI.const_mul _)
          refine Eventually.of_forall fun y hy => ?_
          rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := dens _ _) (dens_nonneg a0 hy.1.le hy.2)]
          exact mul_le_mul_of_nonneg_right (hq y ⟨hy.1.le, hy.2⟩).le (dens_nonneg a0 hy.1.le hy.2)
      _ = ε/4 := by rw [intervalIntegral.integral_const_mul, one, mul_one]
  have h1 := abs_lt.1 h1
  have h2 := abs_le.1 h2
  have h3 := abs_le.1 h3
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
end main
end Preisach
end


section
open Real MeasureTheory Filter Topology
namespace Preisach
/-- A Preisach measure as in the theorem exists for every continuous input law and every `γ > 0`. -/
theorem exists_preisach_measure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] {γ : ℝ} (hγ : 0 < γ) :
    ∃ μ : Measure ℝ, SFinite μ ∧ ∀ β, μ (Set.Ioi β) = ENNReal.ofReal (tail ρ β ^ γ) := by
  have c : Continuous fun β => -(tail ρ β ^ γ) :=
    ((continuous_rpow_const hγ.le).comp (tail_cont (ρ := ρ))).neg
  let F : StieltjesFunction ℝ := ⟨fun β => -(tail ρ β ^ γ),
    fun a b h => neg_le_neg (rpow_le_rpow (tail_nonneg b) (tail_anti h) hγ.le), fun x => c.continuousWithinAt⟩
  have l : Tendsto F atTop (𝓝 0) := by
    have := ((continuous_rpow_const hγ.le).tendsto (0:ℝ)).comp (tail_lim (ρ := ρ))
    rw [zero_rpow hγ.ne'] at this
    simpa [Function.comp_def] using this.neg
  refine ⟨F.measure, inferInstance, fun β => ?_⟩
  rw [F.measure_Ioi l β]
  congr 1
  show 0 - -(tail ρ β ^ γ) = _
  ring
end Preisach
end

#print axioms Preisach.main
#print axioms Preisach.exists_preisach_measure
