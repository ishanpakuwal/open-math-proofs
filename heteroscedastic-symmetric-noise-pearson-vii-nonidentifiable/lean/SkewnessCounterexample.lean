import Mathlib

/-!
# Lin et al. (ICLR 2025) skewness criterion: algebraic part of the counterexample
-/

open Real Polynomial

namespace SKW

/-- Completing the square: a biquadratic `Q = B y² + b y + c` with `B > 0` is a
location-scale kernel in `y`. -/
theorem complete_square (B b c y : ℝ) (hB : B ≠ 0) :
    B * y ^ 2 + b * y + c = B * (y - (-b / (2 * B))) ^ 2 + (c - b ^ 2 / (4 * B)) := by
  field_simp; ring

/-- The model polynomial `Q(x,y) = 1 + x + x² + y² + 2x²y²`. -/
def Q (x y : ℝ) : ℝ := 1 + x + x ^ 2 + y ^ 2 + 2 * x ^ 2 * y ^ 2

/-- In `y`: `Q = (1 + 2x²) y² + (1 + x + x²)`, location 0, scale² `(1+x+x²)/(1+2x²)`. -/
theorem Q_in_y (x y : ℝ) : Q x y = (1 + 2 * x ^ 2) * (y - 0) ^ 2 + (1 + x + x ^ 2) := by
  unfold Q; ring

/-- In `x`: `Q = (1 + 2y²)(x - μ(y))² + D(y)` with `μ = -1/(2(1+2y²))`. -/
theorem Q_in_x (x y : ℝ) :
    Q x y = (1 + 2 * y ^ 2) * (x - (-1 / (2 * (1 + 2 * y ^ 2)))) ^ 2 +
      ((1 + y ^ 2) - 1 / (4 * (1 + 2 * y ^ 2))) := by
  have h : (1 + 2 * y ^ 2) ≠ 0 := by positivity
  unfold Q; field_simp; ring

theorem D_x_pos (y : ℝ) : 0 < (1 + y ^ 2) - 1 / (4 * (1 + 2 * y ^ 2)) := by
  have h1 : 0 < 1 + 2 * y ^ 2 := by positivity
  have : 1 / (4 * (1 + 2 * y ^ 2)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  nlinarith [sq_nonneg y]

theorem c_pos (x : ℝ) : 0 < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]

/-- Lower bound used for integrability: `Q ≥ (1+x²)(1+y²)/2`. -/
theorem Q_lower (x y : ℝ) : (1 + x ^ 2) * (1 + y ^ 2) / 2 ≤ Q x y := by
  unfold Q; nlinarith [sq_nonneg (x + 1), sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]

/-- The forward scale `σ² = (1+x+x²)/(1+2x²)` is bounded above and below. -/
theorem sigma_sq_bounds (x : ℝ) :
    1 / 4 ≤ (1 + x + x ^ 2) / (1 + 2 * x ^ 2) ∧ (1 + x + x ^ 2) / (1 + 2 * x ^ 2) ≤ 2 := by
  have h : 0 < 1 + 2 * x ^ 2 := by positivity
  constructor
  · rw [div_le_div_iff₀ (by norm_num) h]; nlinarith [sq_nonneg (x + 2)]
  · rw [div_le_iff₀ h]; nlinarith [sq_nonneg (x - 1 / 3)]

/-- Sign of the exact leading coefficient `4π(56√2 − 45√3)/27`. -/
theorem lead_pos : 0 < 4 * π * (56 * √2 - 45 * √3) / 27 := by
  have h2 : (45 * √3) ^ 2 < (56 * √2) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by norm_num)]; norm_num
  have h3 : 45 * √3 < 56 * √2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  have := pi_pos
  apply div_pos _ (by norm_num)
  apply mul_pos (by positivity); linarith

/-- A cubic in `t = 1/k` with nonzero leading coefficient vanishes for at most three
values of `t`; in particular it is nonzero for some (indeed all but finitely many) `k > 0`. -/
theorem cubic_nonzero (a0 a1 a2 a3 : ℝ) (h : a3 ≠ 0) :
    {t : ℝ | a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 = 0}.Finite := by
  set p : ℝ[X] := C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 with hp
  have hdeg : p.natDegree = 3 := by
    rw [hp]; compute_degree!
  have hne : p ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; norm_num at hdeg
  apply (p.rootSet ℝ).toFinite.subset ?_
  intro t ht
  simp only [Set.mem_setOf_eq] at ht
  rw [mem_rootSet_of_ne hne]
  simp [hp, ht]

theorem exists_k (a0 a1 a2 a3 : ℝ) (h : a3 ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ a0 + a1 / k + a2 / k ^ 2 + a3 / k ^ 3 ≠ 0 := by
  have hf := cubic_nonzero a0 a1 a2 a3 h
  obtain ⟨t, ht, htS⟩ : ∃ t ∈ Set.Ioi (0:ℝ), t ∉ {t : ℝ | a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 = 0} := by
    by_contra hcon
    push Not at hcon
    exact (Set.Ioi_infinite (0:ℝ)) (hf.subset hcon)
  refine ⟨1 / t, ?_, ?_⟩
  · simp only [Set.mem_Ioi] at ht; positivity
  have ht0 : t ≠ 0 := ne_of_gt ht
  simp only [Set.mem_setOf_eq] at htS
  simp only [Set.mem_Ioi] at ht
  intro hc; apply htS
  have : a0 + a1 / (1 / t) + a2 / (1 / t) ^ 2 + a3 / (1 / t) ^ 3 =
      a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 := by field_simp
  rw [← this]; exact hc

end SKW
