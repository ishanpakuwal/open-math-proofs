import Mathlib

/-! Rainio, "Inclusion properties of the triangular ratio metric balls" (arXiv 2207.01495),
Conjecture 5.5: the sharp inclusions between balls of the triangular ratio metric s and of the
hyperbolic metric ρ in the unit ball. Proved in both directions, in every nontrivial real inner
product space (so in Bⁿ for every n). Nothing is assumed. -/

open Real

namespace TriangularRatio

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- s(x,y) = |x-y| / inf_{|ζ|=1} (|x-ζ| + |y-ζ|) -/
noncomputable def s (x y : V) : ℝ := ‖x - y‖ / ⨅ ζ : Metric.sphere (0:V) 1, (‖x - ζ‖ + ‖y - ζ‖)

/-- hyperbolic metric of the unit ball -/
noncomputable def rho (x y : V) : ℝ := 2 * arsinh (‖x - y‖ / √((1 - ‖x‖^2) * (1 - ‖y‖^2)))

/-! ### Upper and lower bounds for s -/

lemma bdd (x y : V) : BddBelow (Set.range fun ζ : Metric.sphere (0:V) 1 => ‖x - ζ‖ + ‖y - ζ‖) :=
  ⟨0, by rintro _ ⟨ζ, rfl⟩; positivity⟩

lemma sphere_nonempty [Nontrivial V] : Nonempty (Metric.sphere (0:V) 1) :=
  (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

lemma inf_pos [Nontrivial V] {x y : V} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    0 < 2 - ‖x + y‖ ∧ 2 - ‖x + y‖ ≤ ⨅ ζ : Metric.sphere (0:V) 1, (‖x - ζ‖ + ‖y - ζ‖) := by
  haveI := sphere_nonempty (V := V)
  refine ⟨by have := norm_add_le x y; linarith, le_ciInf fun ζ => ?_⟩
  have hz : ‖(ζ : V)‖ = 1 := by simpa using ζ.2
  have h1 : (2:ℝ) • (ζ:V) = (x + y) - ((x - ζ) + (y - ζ)) := by rw [two_smul]; abel
  have h2 : ‖(2:ℝ) • (ζ:V)‖ = 2 := by rw [norm_smul, hz]; norm_num
  have h3 := norm_sub_le (x + y) ((x - ζ) + (y - ζ))
  rw [← h1, h2] at h3
  have := norm_add_le (x - ζ) (y - ζ)
  linarith

lemma s_le [Nontrivial V] {x y : V} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : s x y ≤ ‖x - y‖ / (2 - ‖x + y‖) := by
  obtain ⟨h1, h2⟩ := inf_pos hx hy
  exact div_le_div_of_nonneg_left (norm_nonneg _) h1 h2

lemma le_s [Nontrivial V] {x y ζ : V} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖ζ‖ = 1) :
    ‖x - y‖ / (‖x - ζ‖ + ‖y - ζ‖) ≤ s x y := by
  obtain ⟨h1, h2⟩ := inf_pos hx hy
  exact div_le_div_of_nonneg_left (norm_nonneg _) (lt_of_lt_of_le h1 h2)
    (ciInf_le (bdd x y) ⟨ζ, by simpa using hz⟩)

/-- (L1) (|x-ζ| + |y-ζ|)² ≥ |x-y|² + 4(1-|x|)(1-|y|) for unit ζ -/
lemma L1 {x y ζ : V} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖ζ‖ = 1) :
    ‖x - y‖^2 + 4 * ((1 - ‖x‖) * (1 - ‖y‖)) ≤ (‖x - ζ‖ + ‖y - ζ‖)^2 := by
  have c1 : ‖x‖ ≥ inner ℝ x ζ := by have := real_inner_le_norm x ζ; rwa [hz, mul_one] at this
  have c2 : ‖y‖ ≥ inner ℝ y ζ := by have := real_inner_le_norm y ζ; rwa [hz, mul_one] at this
  have hzz : inner ℝ ζ ζ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  -- reflected vector
  set q : V := (2 * (inner ℝ y ζ - 1)) • ζ - (y - ζ) with hq
  have hqn : ‖q‖ = ‖y - ζ‖ := by
    have : ‖q‖^2 = ‖y - ζ‖^2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hzz, real_inner_comm ζ y, RCLike.conj_to_real]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  have hcs := real_inner_le_norm (x - ζ) q
  rw [hqn] at hcs
  have e1 : inner ℝ (x - ζ) q = 2 * ((1 - inner ℝ x ζ) * (1 - inner ℝ y ζ)) - inner ℝ (x - ζ) (y - ζ) := by
    rw [hq, inner_sub_right (x - ζ), inner_smul_right, inner_sub_left x ζ ζ, hzz]; ring
  have e2 : ‖x - y‖^2 = ‖x - ζ‖^2 - 2 * inner ℝ (x - ζ) (y - ζ) + ‖y - ζ‖^2 := by
    rw [← norm_sub_sq_real]; congr 2; abel
  have e3 : (1 - ‖x‖) * (1 - ‖y‖) ≤ (1 - inner ℝ x ζ) * (1 - inner ℝ y ζ) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  rw [e1] at hcs
  nlinarith

lemma s_le_sqrt [Nontrivial V] {x y : V} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    s x y ≤ ‖x - y‖ / √(‖x - y‖^2 + 4 * ((1 - ‖x‖) * (1 - ‖y‖))) := by
  haveI := sphere_nonempty (V := V)
  have hP : 0 < (1 - ‖x‖) * (1 - ‖y‖) := mul_pos (by linarith) (by linarith)
  refine div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.mpr (by positivity)) (le_ciInf fun ζ => ?_)
  exact Real.sqrt_le_iff.mpr ⟨by positivity, L1 hx hy (by simpa using ζ.2)⟩

/-- (L2), purely algebraic: a = |x|, b = |y|, d = |x-y|, D = √(d² + Q), S = √(d² + 4P). -/
lemma L2 {a b d D S : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (hd : 0 ≤ d) (hdab : |a - b| ≤ d)
    (hD : 0 ≤ D) (hD2 : D^2 = d^2 + (1-a^2)*(1-b^2)) (hS : 0 ≤ S) (hS2 : S^2 = d^2 + 4*((1-a)*(1-b))) :
    (1+b) * (S + d) ≤ 2*d + 2*D := by
  have key : 0 ≤ d^2 + d*D + (1-a)*(1+b)*(a-b) := by
    rcases le_total b a with h | h
    · have : 0 ≤ (1-a)*(1+b)*(a-b) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      positivity
    · have h1 : b - a ≤ d := by have := (abs_le.mp hdab).1; linarith
      have hab : 0 ≤ 1 - a*b := by nlinarith
      have h2 : 1 - a*b ≤ D := by
        apply le_of_sq_le_sq _ hD
        rw [hD2]; nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1)]
      have h3 : (b-a)*(b-a) ≤ d*d := mul_le_mul h1 h1 (by linarith) hd
      have h4 : (b-a)*(1-a*b) ≤ d*D := mul_le_mul h1 h2 hab hd
      nlinarith
  have h1 : (1+b)*S ≤ (1-b)*d + 2*D := by
    apply le_of_sq_le_sq _ (by nlinarith)
    have h2 : ((1-b)*d + 2*D)^2 - ((1+b)*S)^2 = 4*(1-b) * (d^2 + d*D + (1-a)*(1+b)*(a-b)) := by
      linear_combination 4 * hD2 - (1+b)^2 * hS2
    have : 0 ≤ 4*(1-b) * (d^2 + d*D + (1-a)*(1+b)*(a-b)) := mul_nonneg (by linarith) key
    linarith
  linarith

lemma exp_two_arsinh (z : ℝ) : exp (2 * arsinh z) = 1 + 2*z^2 + 2*z*√(1+z^2) := by
  rw [two_mul, exp_add, exp_arsinh]
  have := Real.sq_sqrt (show 0 ≤ 1 + z^2 by positivity)
  nlinarith

/-- hyperbolic radius of the inner ball -/
noncomputable def Rin (t a : ℝ) : ℝ := log (1 + 4*t/((1-t)*(1+a)))

lemma inner_alg {a b d t : ℝ} (a0 : 0 ≤ a) (ha1 : a < 1) (b0 : 0 ≤ b) (hb1 : b < 1) (d0 : 0 ≤ d) (hab : |a - b| ≤ d)
    (h0 : 0 < t) (h1 : t < 1)
    (h : 2 * arsinh (d / √((1-a^2)*(1-b^2))) < log (1 + 4*t/((1-t)*(1+a)))) :
    d / √(d^2 + 4 * ((1-a)*(1-b))) < t := by
  have hP : 0 < (1-a)*(1-b) := mul_pos (by linarith) (by linarith)
  have hQ : 0 < (1-a^2)*(1-b^2) := mul_pos (by nlinarith) (by nlinarith)
  obtain ⟨S, hS⟩ : ∃ S, S = √(d^2 + 4*((1-a)*(1-b))) := ⟨_, rfl⟩
  rw [← hS]
  have S0 : 0 < S := by first | (rw [hS]; exact Real.sqrt_pos.mpr (by positivity)) | (rw [hD]; exact Real.sqrt_pos.mpr (by positivity))
  have S2 : S^2 = d^2 + 4*((1-a)*(1-b)) := by first | (rw [hS]; exact Real.sq_sqrt (by positivity)) | (rw [hD]; exact Real.sq_sqrt (by positivity))
  obtain ⟨D, hD⟩ : ∃ D, D = √(d^2 + (1-a^2)*(1-b^2)) := ⟨_, rfl⟩
  have D0 : 0 < D := by first | (rw [hS]; exact Real.sqrt_pos.mpr (by positivity)) | (rw [hD]; exact Real.sqrt_pos.mpr (by positivity))
  have D2 : D^2 = d^2 + (1-a^2)*(1-b^2) := by first | (rw [hS]; exact Real.sq_sqrt (by positivity)) | (rw [hD]; exact Real.sq_sqrt (by positivity))
  have l2 := L2 a0 ha1 b0 hb1 d0 hab D0.le D2 S0.le S2
  have hden : 0 < (1-t)*(1+a) := mul_pos (by linarith) (by linarith)
  have hpos : 0 < 1 + 4*t/((1-t)*(1+a)) := by positivity
  rw [lt_log_iff_exp_lt hpos, exp_two_arsinh] at h
  have hz : 1 + (d / √((1-a^2)*(1-b^2)))^2 = D^2 / ((1-a^2)*(1-b^2)) := by
    rw [div_pow, Real.sq_sqrt hQ.le, D2, eq_div_iff hQ.ne', add_mul, div_mul_cancel₀ _ hQ.ne']; ring
  have hsq : √(1 + (d / √((1-a^2)*(1-b^2)))^2) = D / √((1-a^2)*(1-b^2)) := by
    rw [hz, Real.sqrt_div (by positivity), Real.sqrt_sq D0.le]
  rw [hsq] at h
  have hE : 1 + 2*(d / √((1-a^2)*(1-b^2)))^2 + 2*(d / √((1-a^2)*(1-b^2)))*(D / √((1-a^2)*(1-b^2))) =
      1 + 2*d*(d+D)/((1-a^2)*(1-b^2)) := by
    have : √((1-a^2)*(1-b^2)) * √((1-a^2)*(1-b^2)) = (1-a^2)*(1-b^2) := Real.mul_self_sqrt hQ.le
    rw [div_pow, Real.sq_sqrt hQ.le, mul_assoc 2 (d / _), div_mul_div_comm, this]; ring
  rw [hE] at h
  have h2 : 2*d*(d+D)/((1-a^2)*(1-b^2)) < 4*t/((1-t)*(1+a)) := by linarith
  rw [div_lt_div_iff₀ hQ hden] at h2
  -- divide by (1+a)
  have h3 : d*(d+D)*(1-t) < 2*t*((1-a)*(1-b)*(1+b)) := by
    have : (1+a) * (2 * (d*(d+D)*(1-t))) < (1+a) * (2 * (2*t*((1-a)*(1-b)*(1+b)))) := by nlinarith
    have := lt_of_mul_lt_mul_left this (by linarith)
    linarith
  rw [div_lt_iff₀ S0]
  -- (S-d)(S+d) = 4P
  have h4 : (S - d)*(S + d) = 4*((1-a)*(1-b)) := by nlinarith
  have hSd : 0 < S + d := by linarith
  by_contra hc
  push Not at hc
  have h5 : t * (S - d) ≤ d * (1-t) := by linarith
  have h6 : t * (4*((1-a)*(1-b))) ≤ d*(1-t)*(S+d) := by
    rw [← h4]; nlinarith
  have h7 : (1+b) * (t * (4*((1-a)*(1-b)))) ≤ d*(1-t)*(2*d+2*D) := by
    calc (1+b) * (t * (4*((1-a)*(1-b)))) ≤ (1+b) * (d*(1-t)*(S+d)) := mul_le_mul_of_nonneg_left h6 (by linarith)
      _ = d*(1-t)*((1+b)*(S+d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left l2 (mul_nonneg d0 (by linarith))
  nlinarith

theorem inner_suff [Nontrivial V] {x y : V} {t : ℝ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (h0 : 0 < t) (h1 : t < 1)
    (h : rho x y < Rin t ‖x‖) : s x y < t :=
  lt_of_le_of_lt (s_le_sqrt hx hy)
    (inner_alg (norm_nonneg _) hx (norm_nonneg _) hy (norm_nonneg _) (abs_norm_sub_norm_le x y) h0 h1 h)

/-! ### The Möbius map -/

noncomputable def N (x Z : V) : ℝ := 1 + 2 * inner ℝ x Z + ‖x‖^2 * ‖Z‖^2

/-- Möbius self-map of the ball with 0 ↦ x -/
noncomputable def phi (x Z : V) : V := (N x Z)⁻¹ • ((1 - ‖x‖^2) • (Z + x) + ‖Z + x‖^2 • x)

lemma phi_dist (x P Q : V) (hP : 0 < N x P) (hQ : 0 < N x Q) :
    ‖phi x P - phi x Q‖^2 = (1 - ‖x‖^2)^2 * ‖P - Q‖^2 / (N x P * N x Q) := by
  have hP' := hP.ne'
  have hQ' := hQ.ne'
  rw [phi, phi, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right,
    norm_add_sq_real, norm_add_sq_real]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, norm_sub_sq_real, norm_add_sq_real, real_inner_self_eq_norm_sq, real_inner_comm x P,
    real_inner_comm x Q]
  have e1 : N x P = 1 + 2 * inner ℝ x P + ‖x‖^2 * ‖P‖^2 := rfl
  have e2 : N x Q = 1 + 2 * inner ℝ x Q + ‖x‖^2 * ‖Q‖^2 := rfl
  field_simp
  rw [e1, e2]
  ring

lemma phi_zero (x : V) : phi x 0 = x := by
  simp only [phi, N, inner_zero_right, norm_zero, zero_add]
  norm_num
  rw [← add_smul]; simp

lemma phi_sphere (x W : V) (hN : 0 < N x W) (hW : ‖W‖ = 1) : ‖phi x W‖ = 1 := by
  have : ‖phi x W‖^2 = 1 := by
    rw [phi, norm_smul, mul_pow, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, real_inner_self_eq_norm_sq, norm_add_sq_real]
    simp only [Real.norm_eq_abs, sq_abs, real_inner_comm x W, hW]
    have e1 : N x W = 1 + 2 * inner ℝ x W + ‖x‖^2 := by rw [N, hW]; ring
    have h0 := hN.ne'
    field_simp
    rw [e1]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [this]; norm_num)

/-- the inverse image of y -/
noncomputable def psi (x y : V) : V :=
  (‖x - y‖^2 + (1 - ‖x‖^2)*(1 - ‖y‖^2))⁻¹ • ((1 - ‖x‖^2) • y - (1 + ‖y‖^2 - 2 * inner ℝ x y) • x)

lemma psi_facts {x y : V} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    0 < N x (psi x y) ∧ phi x (psi x y) = y ∧
    ‖psi x y‖^2 = ‖x - y‖^2 / (‖x - y‖^2 + (1 - ‖x‖^2)*(1 - ‖y‖^2)) := by
  have hA : 0 < 1 - ‖x‖^2 := by nlinarith [norm_nonneg x]
  have hB : 0 < 1 - ‖y‖^2 := by nlinarith [norm_nonneg y]
  have hM : 0 < ‖x - y‖^2 + (1 - ‖x‖^2)*(1 - ‖y‖^2) := by positivity
  have hM' := hM.ne'
  have eM : ‖x - y‖^2 + (1 - ‖x‖^2)*(1 - ‖y‖^2) = 1 - 2 * inner ℝ x y + ‖x‖^2*‖y‖^2 := by
    rw [norm_sub_sq_real]; ring
  have n1 : ‖psi x y‖^2 = ‖x - y‖^2 / (‖x - y‖^2 + (1 - ‖x‖^2)*(1 - ‖y‖^2)) := by
    rw [psi, norm_smul, mul_pow, norm_sub_sq_real ((1 - ‖x‖^2) • y), norm_smul, norm_smul, mul_pow, mul_pow, real_inner_smul_left,
      real_inner_smul_right]
    simp only [Real.norm_eq_abs, sq_abs, real_inner_comm x y]
    field_simp
    rw [eM, norm_sub_sq_real]; ring
  have n2 : N x (psi x y) = (1 - ‖x‖^2)^2 / (‖x - y‖^2 + (1 - ‖x‖^2)*(1 - ‖y‖^2)) := by
    rw [N, n1, psi, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    rw [eM, norm_sub_sq_real]; ring
  have hNp : 0 < N x (psi x y) := by rw [n2]; positivity
  have e3 : psi x y + x = ((1 - ‖x‖^2) / (‖x - y‖^2 + (1 - ‖x‖^2)*(1 - ‖y‖^2))) • (y - ‖y‖^2 • x) := by
    have : x = (‖x - y‖^2 + (1 - ‖x‖^2)*(1 - ‖y‖^2))⁻¹ • ((1 - 2 * inner ℝ x y + ‖x‖^2*‖y‖^2) • x) := by
      rw [← eM, smul_smul, inv_mul_cancel₀ hM', one_smul]
    nth_rewrite 2 [this]
    rw [psi, ← smul_add, div_eq_inv_mul, mul_smul]
    congr 1
    module
  have e4 : ‖psi x y + x‖^2 = (1 - ‖x‖^2)^2 * ‖y‖^2 / (‖x - y‖^2 + (1 - ‖x‖^2)*(1 - ‖y‖^2)) := by
    rw [e3, norm_smul, mul_pow, norm_sub_sq_real y, norm_smul, mul_pow, inner_smul_right]
    simp only [Real.norm_eq_abs, sq_abs, real_inner_comm x y]
    field_simp
    rw [eM]
  refine ⟨hNp, ?_, n1⟩
  have hA' := hA.ne'
  rw [phi, n2, e4, e3]
  generalize ‖x - y‖^2 + (1 - ‖x‖^2)*(1 - ‖y‖^2) = M at *
  have c1 : ((1 - ‖x‖^2)^2 / M)⁻¹ * ((1 - ‖x‖^2) * ((1 - ‖x‖^2) / M)) = 1 := by field_simp
  have c2 : (1 - ‖x‖^2) * ((1 - ‖x‖^2) / M) * ‖y‖^2 - (1 - ‖x‖^2)^2 * ‖y‖^2 / M = 0 := by ring
  have e5 : (1 - ‖x‖^2) • ((1 - ‖x‖^2) / M) • (y - ‖y‖^2 • x) + ((1 - ‖x‖^2)^2 * ‖y‖^2 / M) • x =
      ((1 - ‖x‖^2) * ((1 - ‖x‖^2) / M)) • y -
        ((1 - ‖x‖^2) * ((1 - ‖x‖^2) / M) * ‖y‖^2 - (1 - ‖x‖^2)^2 * ‖y‖^2 / M) • x := by module
  rw [e5, c2, zero_smul, sub_zero, smul_smul, c1, one_smul]

/-- lower bound for s from a unit vector W with n(Y) + |Y-W| ≤ c·n(W), where n(Z) = √N(Z) -/
lemma s_ge_of_W [Nontrivial V] {x y W : V} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hW : ‖W‖ = 1) (hNW : 0 < N x W)
    {c : ℝ} (hc : 0 < c) (h : √(N x (psi x y)) + ‖psi x y - W‖ ≤ c * √(N x W)) :
    ‖psi x y‖ / c ≤ s x y := by
  obtain ⟨hNY, hphi, hnorm⟩ := psi_facts hx hy
  have hA : 0 < 1 - ‖x‖^2 := by nlinarith [norm_nonneg x]
  have hN0 : N x 0 = 1 := by simp [N]
  have dist : ∀ P Q, 0 < N x P → 0 < N x Q →
      ‖phi x P - phi x Q‖ = (1 - ‖x‖^2) * ‖P - Q‖ / (√(N x P) * √(N x Q)) := by
    intro P Q hP hQ
    have h1 : 0 ≤ (1 - ‖x‖^2) * ‖P - Q‖ / (√(N x P) * √(N x Q)) := by positivity
    apply (sq_eq_sq₀ (norm_nonneg _) h1).mp
    rw [phi_dist x P Q hP hQ, div_pow, mul_pow, mul_pow, Real.sq_sqrt hP.le, Real.sq_sqrt hQ.le]
  have d1 := dist 0 W (by rw [hN0]; norm_num) hNW
  have d2 := dist (psi x y) W hNY hNW
  have d3 := dist 0 (psi x y) (by rw [hN0]; norm_num) hNY
  rw [phi_zero, hN0, Real.sqrt_one, one_mul, zero_sub, norm_neg] at d1 d3
  rw [hphi] at d2 d3
  rw [hW, mul_one] at d1
  refine le_trans ?_ (le_s hx hy (phi_sphere x W hNW hW))
  rw [d1, d2, d3]
  set nY := √(N x (psi x y))
  set nW := √(N x W)
  have pY : 0 < nY := Real.sqrt_pos.mpr hNY
  have pW : 0 < nW := Real.sqrt_pos.mpr hNW
  have e : (1 - ‖x‖^2) / nW + (1 - ‖x‖^2) * ‖psi x y - W‖ / (nY * nW) =
      (1 - ‖x‖^2) * (nY + ‖psi x y - W‖) / (nY * nW) := by field_simp
  rw [e, div_div_div_eq, div_le_div_iff₀ hc (by positivity)]
  have : ‖psi x y‖ * (1 - ‖x‖^2) * nY * (nY + ‖psi x y - W‖) ≤ ‖psi x y‖ * (1 - ‖x‖^2) * nY * (c * nW) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  nlinarith

/-- both lower bounds for s in terms of τ = |psi x y| = tanh(ρ/2) -/
lemma s_lower [Nontrivial V] {x y : V} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖psi x y‖ < 1 ∧
    ‖psi x y‖ * (1 + ‖x‖) / (2 + ‖psi x y‖ - ‖x‖ * ‖psi x y‖) ≤ s x y ∧
    ‖psi x y‖ * (1 - ‖x‖) / (2 - ‖psi x y‖ - ‖x‖ * ‖psi x y‖) ≤ s x y := by
  obtain ⟨hNY, hphi, hnorm⟩ := psi_facts hx hy
  have hA : 0 < 1 - ‖x‖^2 := by nlinarith [norm_nonneg x]
  have hB : 0 < 1 - ‖y‖^2 := by nlinarith [norm_nonneg y]
  obtain ⟨e, he, hxe⟩ : ∃ e : V, ‖e‖ = 1 ∧ x = ‖x‖ • e := by
    by_cases h0 : x = 0
    · obtain ⟨e, he⟩ := (sphere_nonempty (V := V))
      exact ⟨e, by simpa using he, by simp [h0]⟩
    · exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)],
        by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]⟩
  set a := ‖x‖ with ha
  have a0 : 0 ≤ a := norm_nonneg _
  have hN : ∀ Z, N x Z = ‖e + a • Z‖^2 := by
    intro Z
    rw [norm_add_sq_real, he, norm_smul, mul_pow, inner_smul_right, N, ← ha]
    nth_rewrite 1 [hxe]
    rw [inner_smul_left]; simp; try ring
  have hsq : ∀ Z, √(N x Z) = ‖e + a • Z‖ := fun Z => by rw [hN, Real.sqrt_sq (norm_nonneg _)]
  have hlow : ∀ Z, 1 - a * ‖Z‖ ≤ ‖e + a • Z‖ := by
    intro Z
    have := norm_sub_norm_le e (-(a • Z))
    rw [norm_neg, sub_neg_eq_add, he, norm_smul, Real.norm_of_nonneg a0] at this
    exact this
  set Y := psi x y with hY
  set τ := ‖Y‖ with hτ
  have τ0 : 0 ≤ τ := norm_nonneg _
  have τ1 : τ < 1 := by
    have : τ^2 < 1 := by
      rw [hnorm, div_lt_one (by positivity)]
      have := mul_pos hA hB; linarith
    nlinarith
  have hWpos : ∀ W : V, ‖W‖ = 1 → 0 < N x W := by
    intro W hW; rw [hN]
    have := hlow W; rw [hW, mul_one] at this
    have : 0 < ‖e + a • W‖ := by linarith
    positivity
  have aτ : a * τ ≤ a := by nlinarith
  refine ⟨τ1, ?_, ?_⟩
  · -- W on the ray in direction v = e + aY
    set v := e + a • Y with hv
    have v0 : 0 < ‖v‖ := by have := hlow Y; rw [← hτ] at this; linarith
    obtain ⟨μ, ⟨μ0, -⟩, hμ⟩ : ∃ μ ∈ Set.Icc (0:ℝ) (2/‖v‖), ‖Y + μ • v‖ = 1 := by
      have hcont : ContinuousOn (fun μ : ℝ => ‖Y + μ • v‖) (Set.Icc 0 (2/‖v‖)) := by fun_prop
      apply intermediate_value_Icc (by positivity) hcont
      constructor
      · simp only [zero_smul, add_zero]; exact τ1.le
      · have h1 : ‖(2/‖v‖) • v‖ = 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
        have h2 := norm_sub_norm_le ((2/‖v‖) • v) (-Y)
        rw [norm_neg, sub_neg_eq_add, h1] at h2
        rw [add_comm]; linarith
    have hW : e + a • (Y + μ • v) = (1 + a*μ) • v := by rw [hv]; module
    have hYW : ‖Y - (Y + μ • v)‖ = μ * ‖v‖ := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg μ0]
    have hμle : μ * ‖v‖ ≤ 1 + τ := by
      rw [← hYW]; have := norm_sub_le Y (Y + μ • v); rw [hμ] at this; linarith
    have hvl : 1 - a * τ ≤ ‖v‖ := hlow Y
    have hμ2 : μ * (1 - a*τ) ≤ 1 + τ := le_trans (mul_le_mul_of_nonneg_left hvl μ0) hμle
    have hden : 0 < 2 + τ - a*τ := by linarith
    have hc : 0 < (2 + τ - a*τ)/(1+a) := by positivity
    have := s_ge_of_W hx hy hμ (hWpos _ hμ) hc (by
      rw [hsq, hsq, ← hY, hW, hYW, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : (1+a)*(1+μ) ≤ (2+τ-a*τ)*(1+a*μ) := by
        have : 0 ≤ (1-a) * (1 + τ - μ*(1-a*τ)) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have h2 : 1 + μ ≤ (2+τ-a*τ)/(1+a)*(1+a*μ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
      have := mul_le_mul_of_nonneg_right h2 v0.le
      change ‖v‖ + μ * ‖v‖ ≤ _
      linarith)
    rwa [← hY, ← hτ, div_div_eq_mul_div] at this
  · rcases τ0.eq_or_lt with h0 | h0
    · rw [← h0]; simp only [zero_mul, zero_div]
      have := (inf_pos hx hy); exact div_nonneg (norm_nonneg _) (by linarith)
    set W := τ⁻¹ • Y with hW
    have hW1 : ‖W‖ = 1 := by rw [hW, norm_smul, norm_inv, Real.norm_of_nonneg τ0, inv_mul_cancel₀ h0.ne']
    have hYW : Y - W = (-(1-τ)) • W := by
      have : Y = τ • W := by rw [hW, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
      nth_rewrite 1 [this]; module
    have hYWn : ‖Y - W‖ = 1 - τ := by rw [hYW, norm_smul, hW1, mul_one, norm_neg, Real.norm_of_nonneg (by linarith)]
    have hden : 0 < 2 - τ - a*τ := by linarith
    have h1a : 0 < 1 - a := by linarith
    have hc : 0 < (2 - τ - a*τ)/(1-a) := by positivity
    have hm := hlow W; rw [hW1, mul_one] at hm
    have hn : ‖e + a • Y‖ ≤ ‖e + a • W‖ + a * (1-τ) := by
      have : e + a • Y = (e + a • W) + a • (Y - W) := by module
      rw [this]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hYWn, Real.norm_of_nonneg a0]
    have := s_ge_of_W hx hy hW1 (hWpos W hW1) hc (by
      rw [hsq, hsq, ← hY, hYWn, div_mul_eq_mul_div, le_div_iff₀ h1a]
      have : 0 ≤ (1+a)*(1-τ)*(‖e + a • W‖ - (1-a)) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have := mul_le_mul_of_nonneg_right hn h1a.le
      nlinarith)
    rwa [← hY, ← hτ, div_div_eq_mul_div] at this

def l1 (t a : ℝ) : ℝ := (1+t)*(1+a)*(1 - 3*t + a*(1+t))
def l2 (t a : ℝ) : ℝ := (1-t)*(1-a)*(1 + 3*t - a*(1-t))

/-- hyperbolic radius of the outer ball -/
noncomputable def Rout (t a : ℝ) : ℝ := 2 * arsinh (2*t / √(max (l1 t a) (l2 t a)))

lemma l2_pos {t a : ℝ} (h0 : 0 < t) (h1 : t < 1) (ha : 0 ≤ a) (ha1 : a < 1) : 0 < l2 t a :=
  mul_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)

theorem outer_suff [Nontrivial V] {x y : V} {t : ℝ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (h0 : 0 < t) (h1 : t < 1)
    (h : s x y < t) : rho x y < Rout t ‖x‖ := by
  obtain ⟨τ1, b1, b2⟩ := s_lower hx hy
  obtain ⟨-, -, hnorm⟩ := psi_facts hx hy
  have hA : 0 < 1 - ‖x‖^2 := by nlinarith [norm_nonneg x]
  have hB : 0 < 1 - ‖y‖^2 := by nlinarith [norm_nonneg y]
  have hQ := mul_pos hA hB
  have a0 : 0 ≤ ‖x‖ := norm_nonneg _
  have τ0 : 0 ≤ ‖psi x y‖ := norm_nonneg _
  have hL : 0 < max (l1 t ‖x‖) (l2 t ‖x‖) := lt_max_of_lt_right (l2_pos h0 h1 a0 hx)
  rw [rho, Rout]
  have key : ‖x - y‖^2 * max (l1 t ‖x‖) (l2 t ‖x‖) < (2*t)^2 * ((1 - ‖x‖^2) * (1 - ‖y‖^2)) := by
    rw [eq_div_iff (by positivity)] at hnorm
    generalize ‖x - y‖^2 = d2 at *
    generalize (1 - ‖x‖^2) * (1 - ‖y‖^2) = Q at *
    generalize ‖psi x y‖ = τ at *
    have aτ : ‖x‖ * τ ≤ ‖x‖ := by nlinarith
    generalize ‖x‖ = a at *
    have c1 := lt_of_le_of_lt b1 h
    have c2 := lt_of_le_of_lt b2 h
    rw [div_lt_iff₀ (by linarith)] at c1 c2
    -- d2 (1-τ²) = τ² Q
    have hτ2 : 0 < 1 - τ^2 := by nlinarith
    have hd2 : d2 * (1 - τ^2) = τ^2 * Q := by linarith
    have g1 : τ * ((1+a) - t*(1-a)) < 2*t := by linarith
    have g2 : τ * ((1-a) + t*(1+a)) < 2*t := by linarith
    have p1 : 0 ≤ (1+a) - t*(1-a) := by nlinarith
    have p2 : 0 ≤ (1-a) + t*(1+a) := by nlinarith
    have q1 : (τ * ((1+a) - t*(1-a)))^2 < (2*t)^2 := pow_lt_pow_left₀ g1 (mul_nonneg τ0 p1) (by norm_num)
    have q2 : (τ * ((1-a) + t*(1+a)))^2 < (2*t)^2 := pow_lt_pow_left₀ g2 (mul_nonneg τ0 p2) (by norm_num)
    have fin : ∀ l, τ^2 * l < (2*t)^2 * (1 - τ^2) → d2 * l < (2*t)^2 * Q := by
      intro l hl
      have : (1 - τ^2) * (d2 * l) < (1 - τ^2) * ((2*t)^2 * Q) := by
        calc (1 - τ^2) * (d2 * l) = Q * (τ^2 * l) := by linear_combination l * hd2
          _ < Q * ((2*t)^2 * (1 - τ^2)) := mul_lt_mul_of_pos_left hl hQ
          _ = _ := by ring
      exact lt_of_mul_lt_mul_left this hτ2.le
    rcases max_choice (l1 t a) (l2 t a) with hm | hm <;> rw [hm] <;> apply fin
    · unfold l1; nlinarith
    · unfold l2; nlinarith
  have : ‖x - y‖ / √((1 - ‖x‖^2) * (1 - ‖y‖^2)) < 2*t / √(max (l1 t ‖x‖) (l2 t ‖x‖)) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [div_pow, div_pow, Real.sq_sqrt hQ.le, Real.sq_sqrt hL.le, div_lt_div_iff₀ hQ hL]
    exact key
  have := arsinh_lt_arsinh.mpr this
  linarith

/-! ### Sharpness: points on the diameter through x -/

lemma diameter {x : V} : ∀ {e : V}, ‖e‖ = 1 → x = ‖x‖ • e → ∀ b : ℝ,
    ‖x - b • e‖ = |‖x‖ - b| ∧ ‖x + b • e‖ = |‖x‖ + b| ∧ ‖b • e‖ = |b| := by
  intro e he hx b
  refine ⟨?_, ?_, by rw [norm_smul, he, mul_one, Real.norm_eq_abs]⟩
  · nth_rewrite 1 [hx]; rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  · nth_rewrite 1 [hx]; rw [← add_smul, norm_smul, he, mul_one, Real.norm_eq_abs]

lemma exists_dir [Nontrivial V] (x : V) : ∃ e : V, ‖e‖ = 1 ∧ x = ‖x‖ • e := by
  by_cases h0 : x = 0
  · obtain ⟨e, he⟩ := (sphere_nonempty (V := V))
    exact ⟨e, by simpa using he, by simp [h0]⟩
  · exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)],
      by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]⟩

theorem inner_sharp [Nontrivial V] {x : V} {t : ℝ} (hx : ‖x‖ < 1) (h0 : 0 < t) (h1 : t < 1) :
    ∃ y : V, ‖y‖ < 1 ∧ rho x y = Rin t ‖x‖ ∧ t ≤ s x y := by
  obtain ⟨e, he, hxe⟩ := exists_dir x
  have dia := diameter he hxe
  have a0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hx0 := hx
  obtain ⟨a, ha⟩ : ∃ a, a = ‖x‖ := ⟨_, rfl⟩
  simp only [← ha] at hx hxe dia a0 ⊢
  obtain ⟨b, hb⟩ : ∃ b, b = (a + 2*t - a*t)/(1+t) := ⟨_, rfl⟩
  have ht : 0 < 1 + t := by linarith
  have e1 : 1 - b = (1-t)*(1-a)/(1+t) := by rw [hb]; field_simp; ring
  have e2 : 1 + b = (1 + a + 3*t - a*t)/(1+t) := by rw [hb]; field_simp; ring
  have e3 : b - a = 2*t*(1-a)/(1+t) := by rw [hb]; field_simp; ring
  have p1 : 0 < 1 - b := by rw [e1]; exact div_pos (mul_pos (by linarith) (by linarith)) ht
  have p3 : 0 < b - a := by rw [e3]; exact div_pos (mul_pos (by linarith) (by linarith)) ht
  have hyn : ‖b • e‖ = b := by rw [(dia b).2.2, abs_of_nonneg (by linarith)]
  have hy : ‖b • e‖ < 1 := by rw [hyn]; linarith
  refine ⟨b • e, hy, ?_, ?_⟩
  · have hden : 0 < (1-t)*(1+a) := mul_pos (by linarith) (by linarith)
    have hpos : 0 < 1 + 4*t/((1-t)*(1+a)) := by positivity
    apply Real.exp_injective
    rw [Rin, exp_log hpos, rho, ← ha, exp_two_arsinh, (dia b).1, hyn, abs_of_neg (by linarith : a - b < 0)]
    have hQ : 0 < (1-a^2)*(1-b^2) := mul_pos (by nlinarith) (by nlinarith)
    have hz : 1 + (-(a-b) / √((1-a^2)*(1-b^2)))^2 = ((1-a*b) / √((1-a^2)*(1-b^2)))^2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hQ.le, eq_div_iff hQ.ne', add_mul, div_mul_cancel₀ _ hQ.ne']; ring
    rw [hz, Real.sqrt_sq (div_nonneg (by nlinarith) (Real.sqrt_nonneg _))]
    have hs : √((1-a^2)*(1-b^2)) * √((1-a^2)*(1-b^2)) = (1-a^2)*(1-b^2) := Real.mul_self_sqrt hQ.le
    have : 1 + 2*(-(a-b) / √((1-a^2)*(1-b^2)))^2 + 2*(-(a-b) / √((1-a^2)*(1-b^2)))*((1-a*b) / √((1-a^2)*(1-b^2)))
        = 1 + (2*(b-a)^2 + 2*(b-a)*(1-a*b))/((1-a^2)*(1-b^2)) := by
      rw [div_pow, Real.sq_sqrt hQ.le, mul_assoc 2 (_ / _), div_mul_div_comm, hs]; ring
    rw [this]
    congr 1
    have hb1 : 0 < 1 + b := by linarith
    have ha1 : 0 < 1 - a := by linarith
    have ha2 : 0 < 1 + a := by linarith
    have hstep : (2*(b-a)^2 + 2*(b-a)*(1-a*b))/((1-a^2)*(1-b^2)) = 2*(b-a)/((1+a)*(1-b)) := by
      have f1 : (1-a^2)*(1-b^2) = (1-a)*(1+a)*((1-b)*(1+b)) := by ring
      have f2 : 2*(b-a)^2 + 2*(b-a)*(1-a*b) = 2*(b-a)*((1-a)*(1+b)) := by ring
      rw [f1, f2]; field_simp
    have ht1 : 0 < 1 - t := by linarith
    rw [hstep, e3, e1]; field_simp; ring
  · have hz := le_s hx0 hy he
    refine le_trans ?_ hz
    have g1 : ‖x - e‖ = 1 - a := by
      have := (dia 1).1; rw [one_smul] at this; rw [this, abs_of_neg (by linarith)]; ring
    have g2 : ‖b • e - e‖ = 1 - b := by
      have : b • e - e = (b - 1) • e := by module
      rw [this, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
    rw [g1, g2, (dia b).1, abs_of_neg (by linarith), le_div_iff₀ (by linarith), hb]
    field_simp; nlinarith

theorem outer_sharp [Nontrivial V] {x : V} {t R : ℝ} (hx : ‖x‖ < 1) (h0 : 0 < t) (h1 : t < 1)
    (hR : R < Rout t ‖x‖) : ∃ y : V, ‖y‖ < 1 ∧ s x y < t ∧ R ≤ rho x y := by
  obtain ⟨e, he, hxe⟩ := exists_dir x
  have dia := diameter he hxe
  have a0 : 0 ≤ ‖x‖ := norm_nonneg _
  have rhoval : ∀ b : ℝ, b < ‖x‖ → rho x (b • e) = 2 * arsinh ((‖x‖ - b) / √((1 - ‖x‖^2)*(1-b^2))) := by
    intro b hb
    rw [rho, (dia b).1, (dia b).2.2, abs_of_pos (by linarith), sq_abs]
  have hx0 := hx
  obtain ⟨a, ha⟩ : ∃ a, a = ‖x‖ := ⟨_, rfl⟩
  simp only [← ha] at hx hxe dia a0 rhoval ⊢
  have ident : l1 t a - l2 t a = 4*(a-t)*(1+a*t) := by unfold l1 l2; ring
  have hat : 0 ≤ a*t := by positivity
  have hA : 0 < 1 - a^2 := by nlinarith
  -- it suffices to give the extreme point b₀ and an interval to its right
  have main : ∀ b0 : ℝ, -1 < b0 → b0 < a → (a - b0)^2 * max (l1 t a) (l2 t a) = (2*t)^2 * ((1-a^2)*(1-b0^2)) →
      (∃ c > b0, ∀ b, b0 < b → b < c → s x (b • e) < t) →
      ∃ y : V, ‖y‖ < 1 ∧ s x y < t ∧ R ≤ rho x y := by
    rintro b0 hb1 hba hval ⟨c, hc, hs⟩
    have hQ : 0 < (1-a^2)*(1-b0^2) := mul_pos hA (by nlinarith)
    have hL : 0 < max (l1 t a) (l2 t a) := lt_max_of_lt_right (l2_pos h0 h1 a0 hx)
    have hz : (a - b0) / √((1-a^2)*(1-b0^2)) = 2*t / √(max (l1 t a) (l2 t a)) := by
      apply (sq_eq_sq₀ (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)).mp
      rw [div_pow, div_pow, Real.sq_sqrt hQ.le, Real.sq_sqrt hL.le, div_eq_div_iff hQ.ne' hL.ne']
      exact hval
    have hcont : ContinuousAt (fun b : ℝ => 2 * arsinh ((a - b) / √((1-a^2)*(1-b^2)))) b0 := by
      have h' : √((1-a^2)*(1-b0^2)) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
      have hd : ContinuousAt (fun b : ℝ => (a - b) / √((1-a^2)*(1-b^2))) b0 :=
        ContinuousAt.div (continuousAt_const.sub continuousAt_id) (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2)))) h'
      exact continuousAt_const.mul (Real.continuous_arsinh.continuousAt.comp hd)
    have hlim : R < 2 * arsinh ((a - b0) / √((1-a^2)*(1-b0^2))) := by 
      rw [hz]; have hR' := hR; rw [Rout, ← ha] at hR'; exact hR'
    have hev := (hcont.eventually (lt_mem_nhds hlim)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi b0))
    have hin : ∀ᶠ b in nhdsWithin b0 (Set.Ioi b0), b ∈ Set.Ioo b0 (min a c) :=
      Ioo_mem_nhdsGT (lt_min hba hc)
    obtain ⟨b, hb, hb2⟩ := (hev.and hin).exists
    have hba' := lt_of_lt_of_le hb2.2 (min_le_left _ _)
    refine ⟨b • e, ?_, hs b hb2.1 (lt_of_lt_of_le hb2.2 (min_le_right _ _)), ?_⟩
    · rw [(dia b).2.2, abs_lt]; constructor <;> linarith [hb2.1]
    · rw [rhoval b hba']; exact hb.le
  rcases le_or_gt t a with hta | hta
  · have hmax : max (l1 t a) (l2 t a) = l1 t a := max_eq_left (by nlinarith)
    have ht1 : 0 < 1 - t := by linarith
    refine main ((a - 2*t + a*t)/(1-t)) ?_ ?_ ?_ ⟨a, ?_, fun b hb hba => ?_⟩
    · rw [lt_div_iff₀ ht1]; nlinarith
    · rw [div_lt_iff₀ ht1]; nlinarith
    · rw [hmax, l1]; field_simp; ring
    · change _ < _; rw [div_lt_iff₀ ht1]; nlinarith
    · rw [div_lt_iff₀ ht1] at hb
      have hbl : -a < b := by nlinarith
      have hb1 : ‖b • e‖ < 1 := by rw [(dia b).2.2, abs_lt]; constructor <;> linarith
      refine lt_of_le_of_lt (s_le hx0 hb1) ?_
      rw [(dia b).1, (dia b).2.1, abs_of_pos (by linarith), abs_of_pos (by linarith), div_lt_iff₀ (by linarith)]
      nlinarith
  · have hmax : max (l1 t a) (l2 t a) = l2 t a := max_eq_right (by nlinarith)
    have ht1 : 0 < 1 + t := by linarith
    refine main ((a - 2*t - a*t)/(1+t)) ?_ ?_ ?_ ⟨-a, ?_, fun b hb hba => ?_⟩
    · rw [lt_div_iff₀ ht1]; nlinarith
    · rw [div_lt_iff₀ ht1]; nlinarith
    · rw [hmax, l2]; field_simp; ring
    · change _ < _; rw [div_lt_iff₀ ht1]; nlinarith
    · have hbm : -1 < b := by
        refine lt_trans ?_ hb
        rw [lt_div_iff₀ ht1]; nlinarith
      rw [div_lt_iff₀ ht1] at hb
      have hb1 : ‖b • e‖ < 1 := by rw [(dia b).2.2, abs_lt]; constructor <;> linarith
      refine lt_of_le_of_lt (s_le hx0 hb1) ?_
      rw [(dia b).1, (dia b).2.1, abs_of_pos (by linarith), abs_of_neg (by linarith), div_lt_iff₀ (by linarith)]
      nlinarith

/-- **Conjecture 5.5.** For x in the unit ball and 0 < t < 1:
B_ρ(x,R₀) ⊆ B_s(x,t) iff R₀ ≤ log(1 + 4t/((1-t)(1+|x|))), and
B_s(x,t) ⊆ B_ρ(x,R₁) iff R₁ ≥ 2 arsinh(2t/√max(l₁,l₂)). -/
theorem conjecture_5_5 [Nontrivial V] {x : V} (hx : ‖x‖ < 1) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (R0 R1 : ℝ) :
    ((∀ y : V, ‖y‖ < 1 → rho x y < R0 → s x y < t) ↔ R0 ≤ log (1 + 4*t/((1-t)*(1+‖x‖)))) ∧
    ((∀ y : V, ‖y‖ < 1 → s x y < t → rho x y < R1) ↔
      2 * arsinh (2*t / √(max ((1+t)*(1+‖x‖)*(1 - 3*t + ‖x‖*(1+t))) ((1-t)*(1-‖x‖)*(1 + 3*t - ‖x‖*(1-t))))) ≤ R1) := by
  constructor
  · constructor
    · intro h; by_contra hc; push Not at hc
      obtain ⟨y, hy, h2, h3⟩ := inner_sharp hx h0 h1
      exact absurd (h y hy (by rw [h2]; exact hc)) (not_lt.mpr h3)
    · intro h y hy hr; exact inner_suff hx hy h0 h1 (lt_of_lt_of_le hr h)
  · constructor
    · intro h; by_contra hc; push Not at hc
      obtain ⟨y, hy, h2, h3⟩ := outer_sharp hx h0 h1 hc
      exact absurd (h y hy h2) (not_lt.mpr h3)
    · intro h y hy hs; exact lt_of_lt_of_le (outer_suff hx hy h0 h1 hs) h

end TriangularRatio

#print axioms TriangularRatio.conjecture_5_5
