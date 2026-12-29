import Mathlib
/-!
AI-assisted proof (Claude)

Avron, Kapralov, Musco, Musco, Velingker, Zandieh, "Random Fourier Features for Kernel Ridge
Regression: Approximation Bounds and Statistical Guarantees" (ICML 2017), Section 5: "we conjecture
that the upper bound is tight even for bounded domains". This file shows that it isn't.

Kernel `exp (-|x - y|² / 2)`, frequencies standard Gaussian on `ℝ^d`, features `exp (-i ⟨x, η⟩)`.
The paper's kernel is the same after replacing `x` by `2 π x`.
Main statements: `RFF.few_features`, `RFF.conjecture_false`, `RFF.upper_rate`, `RFF.lower_core`,
`RFF.lower_rate`.
-/

section part1
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal Topology ComplexConjugate Matrix

namespace RFF
variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- standard Gaussian law on `ℝ^d` -/
noncomputable def γ (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (γ d) := by unfold γ; infer_instance

/-- complex dot product with a real vector -/
noncomputable def dotc (x : Fin d → ℝ) (w : Fin d → ℂ) : ℂ := ∑ l, (x l : ℂ) * w l

/-- weighted moment tensor of level `k` -/
noncomputable def ten (x : ι → Fin d → ℝ) (b : ι → ℂ) (k : ℕ) (J : Fin k → Fin d) : ℂ :=
  ∑ i, b i * ∏ l, (x i (J l) : ℂ)

/-- energy of level `k` -/
noncomputable def q (x : ι → Fin d → ℝ) (b : ι → ℂ) (k : ℕ) : ℝ :=
  (∑ J, ‖ten x b k J‖ ^ 2) / k.factorial

variable (x : ι → Fin d → ℝ) (b : ι → ℂ)

lemma q_nonneg (k : ℕ) : 0 ≤ q x b k := by unfold q; positivity

lemma dot_pow (u v : Fin d → ℝ) (k : ℕ) :
    ((u ⬝ᵥ v) ^ k : ℝ) = ∑ J : Fin k → Fin d, (∏ l, u (J l)) * ∏ l, v (J l) := by
  simp only [dotProduct, Fintype.sum_pow, Finset.prod_mul_distrib]

lemma q_eq (k : ℕ) : (q x b k : ℂ) =
    ∑ i, ∑ j, conj (b i) * b j * ((((x i ⬝ᵥ x j) ^ k / k.factorial : ℝ)) : ℂ) := by
  have h1 : ∀ J : Fin k → Fin d, ((‖ten x b k J‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, conj (b i) * b j * (((∏ l, x i (J l)) * ∏ l, x j (J l) : ℝ) : ℂ) := fun J => by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', ten, map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_prod, Complex.conj_ofReal]
    push_cast; ring
  unfold q
  rw [Complex.ofReal_div, Complex.ofReal_sum]
  simp_rw [h1]
  rw [sum_comm, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [dot_pow, ← mul_sum]
  push_cast; ring

/-- the quadratic form of the kernel `exp (A ⟨x, y⟩)` -/
noncomputable def S (A : ℝ) : ℝ := (∑ i, ∑ j, conj (b i) * b j * (exp (A * (x i ⬝ᵥ x j)) : ℂ)).re

lemma hasSum_S (A : ℝ) : HasSum (fun k => A ^ k * q x b k) (S x b A) := by
  have h : HasSum (fun k => ((A ^ k * q x b k : ℝ) : ℂ))
      (∑ i, ∑ j, conj (b i) * b j * (exp (A * (x i ⬝ᵥ x j)) : ℂ)) := by
    have : ∀ k, ((A ^ k * q x b k : ℝ) : ℂ) = ∑ i, ∑ j, conj (b i) * b j *
        ((((A * (x i ⬝ᵥ x j)) ^ k / k.factorial : ℝ)) : ℂ) := fun k => by
      rw [Complex.ofReal_mul, q_eq, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      push_cast; ring
    simp_rw [this]
    refine hasSum_sum fun i _ => hasSum_sum fun j _ => ?_
    refine HasSum.mul_left _ ?_
    refine Complex.hasSum_ofReal.2 ?_
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (A * (x i ⬝ᵥ x j))
  have := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at this
  exact this

/-- the level-`k` part of `∑ b_i exp ⟨x_i, w⟩` -/
lemma level (w : Fin d → ℂ) (k : ℕ) :
    ‖∑ i, b i * (dotc (x i) w ^ k / k.factorial)‖ ^ 2 ≤ q x b k * ((∑ l, ‖w l‖ ^ 2) ^ k / k.factorial) := by
  have h1 : ∑ i, b i * (dotc (x i) w ^ k / k.factorial) =
      (∑ J : Fin k → Fin d, ten x b k J * ∏ l, w (J l)) / k.factorial := by
    simp only [ten, dotc, Fintype.sum_pow, Finset.prod_mul_distrib, sum_mul]
    rw [sum_comm, Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun J _ => by ring
  have h2 : (∑ l, ‖w l‖ ^ 2) ^ k = ∑ J : Fin k → Fin d, ‖∏ l, w (J l)‖ ^ 2 := by
    rw [Fintype.sum_pow]
    refine sum_congr rfl fun J _ => ?_
    rw [norm_prod, prod_pow]
  have h3 : ‖∑ J : Fin k → Fin d, ten x b k J * ∏ l, w (J l)‖ ^ 2 ≤
      (∑ J, ‖ten x b k J‖ ^ 2) * ∑ J : Fin k → Fin d, ‖∏ l, w (J l)‖ ^ 2 := by
    refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq _ _ _)
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul]
  rw [h1, h2, norm_div, div_pow, q, Complex.norm_natCast, div_mul_div_comm, ← sq]
  gcongr

/-- pointwise bound for `∑ b_i exp ⟨x_i, w⟩` -/
lemma point {A : ℝ} (hA : 0 < A) (w : Fin d → ℂ) :
    ‖∑ i, b i * Complex.exp (dotc (x i) w)‖ ^ 2 ≤ S x b A * exp ((∑ l, ‖w l‖ ^ 2) / A) := by
  set W := ∑ l, ‖w l‖ ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  have hS := hasSum_S x b A
  have hE : HasSum (fun k : ℕ => (W / A) ^ k / k.factorial) (exp (W / A)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have hF : HasSum (fun k : ℕ => ∑ i, b i * (dotc (x i) w ^ k / k.factorial))
      (∑ i, b i * Complex.exp (dotc (x i) w)) := by
    refine hasSum_sum fun i _ => HasSum.mul_left _ ?_
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have hS0 : 0 ≤ S x b A := hS.nonneg fun k => mul_nonneg (by positivity) (q_nonneg x b k)
  -- weighted AM-GM for each level
  have key : ∀ t : ℝ, 0 < t → ‖∑ i, b i * Complex.exp (dotc (x i) w)‖ ≤
      (t * S x b A + t⁻¹ * exp (W / A)) / 2 := by
    intro t ht
    have hs := ((hS.mul_left t).add (hE.mul_left t⁻¹)).div_const 2
    refine hF.norm_le_of_bounded hs fun k => ?_
    have h1 := level x b w k
    have hq := q_nonneg x b k
    set u := A ^ k * q x b k
    set v := (W / A) ^ k / k.factorial
    have hu : 0 ≤ u := by positivity
    have hv : 0 ≤ v := by positivity
    have huv : q x b k * (W ^ k / k.factorial) = u * v := by
      simp only [u, v, div_pow]; field_simp
    rw [huv] at h1
    refine le_of_sq_le_sq ?_ (by positivity) |>.trans le_rfl
    refine h1.trans ?_
    have : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    have h4 : u * v = (t * u) * (t⁻¹ * v) := by
      calc u * v = (t * t⁻¹) * (u * v) := by rw [this, one_mul]
        _ = _ := by ring
    rw [h4]; nlinarith [sq_nonneg (t * u - t⁻¹ * v)]
  set M := ‖∑ i, b i * Complex.exp (dotc (x i) w)‖
  have hM : 0 ≤ M := norm_nonneg _
  have he := exp_pos (W / A)
  rcases hS0.eq_or_lt with h0 | h0
  · -- energy zero
    rw [← h0, zero_mul]
    have : M ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := key (exp (W / A) / ε) (by positivity)
      rw [← h0, inv_div, div_mul_cancel₀ _ he.ne'] at this
      linarith
    nlinarith
  · have hr : 0 < √(exp (W / A) / S x b A) := by positivity
    have := key _ hr
    set r := √(exp (W / A) / S x b A)
    have hr2 : r ^ 2 = exp (W / A) / S x b A := Real.sq_sqrt (by positivity)
    have h5 : r⁻¹ * exp (W / A) = r * S x b A := by
      have : exp (W / A) = r ^ 2 * S x b A := by rw [hr2]; field_simp
      rw [this]; field_simp
    rw [h5] at this
    have h6 : M ≤ r * S x b A := by linarith
    calc M ^ 2 ≤ (r * S x b A) ^ 2 := by gcongr
      _ = S x b A * exp (W / A) := by rw [mul_pow, hr2]; field_simp

/-- interpolation between levels -/
lemma interp {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    S x b A ≤ t * S x b 1 + t * (t ^ m)⁻¹ * S x b (A ^ m) := by
  refine hasSum_le (fun k => ?_) (hasSum_S x b A)
    (((hasSum_S x b 1).mul_left t).add ((hasSum_S x b (A ^ m)).mul_left _))
  have hq := q_nonneg x b k
  have : A ^ k ≤ t * 1 ^ k + t * (t ^ m)⁻¹ * (A ^ m) ^ k := by
    rw [one_pow, mul_one]
    set u := A ^ k
    have hu : 0 ≤ u := by positivity
    have : (A ^ m) ^ k = u ^ m := by simp only [u]; rw [← pow_mul, ← pow_mul, mul_comm]
    rw [this]
    rcases le_total u t with h | h
    · have : 0 ≤ t * (t ^ m)⁻¹ * u ^ m := by positivity
      linarith
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      have h1 : t * (t ^ (p + 1))⁻¹ * u ^ (p + 1) = (u / t) ^ p * u := by
        rw [div_pow]; field_simp; ring
      have h2 : 1 ≤ (u / t) ^ p := one_le_pow₀ ((one_le_div ht).2 h)
      rw [h1]; nlinarith
  nlinarith

/-- crude bound for the energy -/
lemma S_le {R : ℝ} (A : ℝ) (hA : 0 ≤ A) (hR : ∀ i, x i ⬝ᵥ x i ≤ R ^ 2) :
    S x b A ≤ Fintype.card ι * (∑ i, ‖b i‖ ^ 2) * exp (A * R ^ 2) := by
  have hd : ∀ i j, x i ⬝ᵥ x j ≤ R ^ 2 := fun i j => by
    have h : 0 ≤ (x i - x j) ⬝ᵥ (x i - x j) := by
      simp only [dotProduct, Pi.sub_apply]; exact sum_nonneg fun l _ => mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (x j) (x i)] at h
    linarith [hR i, hR j]
  calc S x b A ≤ ‖∑ i, ∑ j, conj (b i) * b j * (exp (A * (x i ⬝ᵥ x j)) : ℂ)‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖b i‖ * ‖b j‖ * exp (A * R ^ 2) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (sum_le_sum fun j _ => ?_))
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
      gcongr; exact hd i j
    _ = (∑ i, ‖b i‖) ^ 2 * exp (A * R ^ 2) := by
      simp_rw [← sum_mul, ← mul_sum]; rw [← sum_mul]; ring
    _ ≤ _ := by
      gcongr
      have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖b i‖)
      simpa using this
end RFF

end part1

section part2
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal Topology ComplexConjugate Matrix

namespace RFF
variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- characteristic function -/
lemma int_char (v : Fin d → ℝ) :
    ∫ η, Complex.exp (Complex.I * (v ⬝ᵥ η : ℝ)) ∂γ d = (exp (-(v ⬝ᵥ v) / 2) : ℝ) := by
  have h1 : ∀ η : Fin d → ℝ, Complex.exp (Complex.I * (v ⬝ᵥ η : ℝ)) =
      ∏ l, Complex.exp ((v l : ℂ) * (η l : ℂ) * Complex.I) := fun η => by
    rw [← Complex.exp_sum]; congr 1
    simp only [dotProduct]; push_cast; rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  simp_rw [h1]
  rw [γ, integral_fintype_prod_eq_prod (fun l (y : ℝ) => Complex.exp ((v l : ℂ) * (y : ℂ) * Complex.I))]
  have h2 : ∀ l, ∫ y : ℝ, Complex.exp ((v l : ℂ) * (y : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(v l : ℂ) ^ 2 / 2) := fun l => by
    have := charFun_gaussianReal (μ := 0) (v := 1) (v l)
    rw [charFun_apply_real] at this
    rw [this]; congr 1; push_cast; ring
  simp_rw [h2]
  rw [← Complex.exp_sum, Complex.ofReal_exp]; congr 1
  simp only [dotProduct]; push_cast; rw [neg_div, sum_div, ← sum_neg_distrib]
  exact sum_congr rfl fun l _ => by ring

/-- moment generating function -/
lemma int_mgf (v : Fin d → ℝ) : ∫ y, exp (v ⬝ᵥ y) ∂γ d = exp ((v ⬝ᵥ v) / 2) := by
  have h1 : ∀ η : Fin d → ℝ, exp (v ⬝ᵥ η) = ∏ l, exp (v l * η l) := fun η => by
    rw [← Real.exp_sum]; rfl
  simp_rw [h1]
  rw [γ, integral_fintype_prod_eq_prod (fun l (y : ℝ) => exp (v l * y))]
  have h2 : ∀ l, ∫ y : ℝ, exp (v l * y) ∂gaussianReal 0 1 = exp (v l ^ 2 / 2) := fun l => by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (v l)
    simp only [mgf, id] at this
    rw [this]; congr 1; push_cast; ring
  simp_rw [h2]
  rw [← Real.exp_sum]; congr 1
  simp only [dotProduct]; rw [sum_div]
  exact sum_congr rfl fun l _ => by ring

lemma sq1 {c : ℝ} (hc : c < 1 / 2) : Integrable (fun y : ℝ => exp (c * y ^ 2)) (gaussianReal 0 1) ∧
    ∫ y : ℝ, exp (c * y ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * c))⁻¹ := by
  have hb : 0 < 1 / 2 - c := by linarith
  have he : ∀ y : ℝ, gaussianPDFReal 0 1 y * exp (c * y ^ 2) = (√(2 * π))⁻¹ * exp (-(1 / 2 - c) * y ^ 2) :=
    fun y => by
      rw [gaussianPDFReal]; push_cast
      rw [mul_assoc, ← exp_add]; congr 2
      · simp
      · ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have : (fun y : ℝ => exp (c * y ^ 2) * (gaussianPDF 0 1 y).toReal) =
        fun y => (√(2 * π))⁻¹ * exp (-(1 / 2 - c) * y ^ 2) := by
      ext y
      rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), mul_comm, he]
    rw [this]; exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, he]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_inv]
    congr 1; field_simp

lemma sqd {c : ℝ} (hc : c < 1 / 2) : Integrable (fun y : Fin d → ℝ => exp (c * (y ⬝ᵥ y))) (γ d) ∧
    ∫ y, exp (c * (y ⬝ᵥ y)) ∂γ d = (√(1 - 2 * c))⁻¹ ^ d := by
  have h1 : ∀ η : Fin d → ℝ, exp (c * (η ⬝ᵥ η)) = ∏ l, exp (c * η l ^ 2) := fun η => by
    rw [← Real.exp_sum, dotProduct, mul_sum]; congr 1
    exact sum_congr rfl fun l _ => by ring
  simp_rw [h1]
  constructor
  · exact Integrable.fintype_prod (f := fun _ (y : ℝ) => exp (c * y ^ 2)) fun _ => (sq1 hc).1
  · rw [γ, integral_fintype_prod_eq_prod (fun _ (y : ℝ) => exp (c * y ^ 2)), prod_congr rfl
      (fun _ _ => (sq1 hc).2)]
    simp

variable (x : ι → Fin d → ℝ)

/-- the Fourier feature vector paired with `α` -/
noncomputable def F (α : ι → ℂ) (η : Fin d → ℝ) : ℂ := ∑ i, α i * Complex.exp (Complex.I * (x i ⬝ᵥ η : ℝ))

/-- the Gaussian kernel quadratic form -/
noncomputable def Q (α : ι → ℂ) : ℝ :=
  (∑ i, ∑ j, conj (α i) * α j * (exp (-((x i - x j) ⬝ᵥ (x i - x j)) / 2) : ℂ)).re

/-- twisted coefficients -/
noncomputable def tw (α : ι → ℂ) (i : ι) : ℂ := α i * (exp (-(x i ⬝ᵥ x i) / 2) : ℝ)

lemma cont_F (α : ι → ℂ) : Continuous (F x α) := by unfold F dotProduct; fun_prop

lemma split_exp (u v : Fin d → ℝ) : exp (-((u - v) ⬝ᵥ (u - v)) / 2) =
    exp (-(u ⬝ᵥ u) / 2) * exp (-(v ⬝ᵥ v) / 2) * exp (1 * (u ⬝ᵥ v)) := by
  rw [← exp_add, ← exp_add]; congr 1
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u]; ring

lemma aux3 (a b : ℂ) (u v w : ℝ) :
    conj (a * (u : ℂ)) * (b * (v : ℂ)) * (w : ℂ) = conj a * b * ((u * v * w : ℝ) : ℂ) := by
  rw [map_mul, Complex.conj_ofReal]; push_cast; ring

lemma S_tw (α : ι → ℂ) : S x (tw x α) 1 = Q x α := by
  unfold S Q; refine congrArg Complex.re ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [split_exp]
  exact aux3 _ _ _ _ _

/-- the feature function as a Gaussian average of exponentials -/
lemma F_avg (α : ι → ℂ) (η : Fin d → ℝ) : F x α η =
    ∫ y, ∑ i, tw x α i * Complex.exp (dotc (x i) fun l => (y l : ℂ) + Complex.I * η l) ∂γ d := by
  have h1 : ∀ i (y : Fin d → ℝ), Complex.exp (dotc (x i) fun l => (y l : ℂ) + Complex.I * η l) =
      ((exp (x i ⬝ᵥ y) : ℝ) : ℂ) * Complex.exp (Complex.I * (x i ⬝ᵥ η : ℝ)) := fun i y => by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    simp only [dotc, dotProduct]; push_cast
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by ring
  have hi : ∀ i, Integrable (fun y => ((exp (x i ⬝ᵥ y) : ℝ) : ℂ)) (γ d) := fun i => by
    have : Integrable (fun y => exp (x i ⬝ᵥ y)) (γ d) := by
      refine Integrable.of_integral_ne_zero ?_
      rw [int_mgf]; exact (exp_pos _).ne'
    exact this.ofReal
  rw [integral_finsetSum _ fun i _ => by simp_rw [h1]; exact ((hi i).mul_const _).const_mul _, F]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [h1]
  rw [integral_const_mul, integral_mul_const, integral_complex_ofReal, int_mgf, tw, ← mul_assoc,
    mul_assoc (α i), ← Complex.ofReal_mul, ← exp_add]
  have : -(x i ⬝ᵥ x i) / 2 + (x i ⬝ᵥ x i) / 2 = 0 := by ring
  rw [this]; simp

/-- **Pointwise bound** for the feature function. -/
lemma F_le (α : ι → ℂ) (η : Fin d → ℝ) :
    ‖F x α η‖ ^ 2 ≤ S x (tw x α) 8 * exp ((η ⬝ᵥ η) / 8) * (√(3 / 4))⁻¹ ^ d := by
  set f : (Fin d → ℝ) → ℂ := fun y =>
    ∑ i, tw x α i * Complex.exp (dotc (x i) fun l => (y l : ℂ) + Complex.I * η l) with hf
  have hfc : Continuous f := by rw [hf]; unfold dotc; fun_prop
  have hb : ∀ y, ‖f y‖ ^ 2 ≤ S x (tw x α) 8 * exp ((η ⬝ᵥ η) / 8) * exp (1 / 8 * (y ⬝ᵥ y)) := fun y => by
    refine (point x (tw x α) (by norm_num : (0 : ℝ) < 8) _).trans (le_of_eq ?_)
    rw [mul_assoc, ← exp_add]; congr 2
    have : ∀ l, ‖(y l : ℂ) + Complex.I * η l‖ ^ 2 = y l * y l + η l * η l := fun l => by
      rw [mul_comm, Complex.sq_norm, Complex.normSq_add_mul_I]; ring
    simp_rw [this, sum_add_distrib, dotProduct]; ring
  obtain ⟨g1, g2⟩ := sqd (d := d) (c := 1 / 8) (by norm_num)
  have hi2 : Integrable (fun y => ‖f y‖ ^ 2) (γ d) :=
    (g1.const_mul _).mono' (by fun_prop) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hb y)
  have hm : MemLp (fun y => ‖f y‖) 2 (γ d) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hi2
  have h1 : ‖F x α η‖ ≤ ∫ y, ‖f y‖ ∂γ d := by rw [F_avg]; exact norm_integral_le_integral_norm _
  have h2 : (∫ y, ‖f y‖ ∂γ d) ^ 2 ≤ ∫ y, ‖f y‖ ^ 2 ∂γ d := by
    have := variance_nonneg (fun y => ‖f y‖) (γ d)
    rw [variance_eq_sub hm] at this
    simpa using this
  calc ‖F x α η‖ ^ 2 ≤ (∫ y, ‖f y‖ ∂γ d) ^ 2 := by gcongr
    _ ≤ ∫ y, ‖f y‖ ^ 2 ∂γ d := h2
    _ ≤ ∫ y, S x (tw x α) 8 * exp ((η ⬝ᵥ η) / 8) * exp (1 / 8 * (y ⬝ᵥ y)) ∂γ d :=
      integral_mono hi2 (g1.const_mul _) hb
    _ = _ := by rw [integral_const_mul, g2]; norm_num

/-- **Leverage bound**: with `N = n / lam`, `|F(η)|² ≤ T e^{|η|²/8} (Q(α) + lam |α|²)`. -/
lemma lev {R lam : ℝ} (hlam : 0 < lam) (hR : ∀ i, x i ⬝ᵥ x i ≤ R ^ 2) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (htm : Fintype.card ι / lam * exp (8 ^ m * R ^ 2) ≤ t ^ m) (α : ι → ℂ) (η : Fin d → ℝ) :
    ‖F x α η‖ ^ 2 ≤ t * (√(3 / 4))⁻¹ ^ d * exp ((η ⬝ᵥ η) / 8) * (Q x α + lam * ∑ i, ‖α i‖ ^ 2) := by
  have h1 := interp x (tw x α) (by norm_num : (0 : ℝ) ≤ 8) hm ht
  have h2 := S_le x (tw x α) (8 ^ m) (by positivity) hR
  have h3 : ∑ i, ‖tw x α i‖ ^ 2 ≤ ∑ i, ‖α i‖ ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ x i ⬝ᵥ x i := sum_nonneg fun l _ => mul_self_nonneg _
    have : exp (-(x i ⬝ᵥ x i) / 2) ≤ 1 := exp_le_one_iff.2 (by linarith)
    rw [tw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    gcongr; exact mul_le_of_le_one_right (norm_nonneg _) this
  rw [S_tw] at h1
  have h4 : S x (tw x α) 8 ≤ t * (Q x α + lam * ∑ i, ‖α i‖ ^ 2) := by
    have h5 : t * (t ^ m)⁻¹ * S x (tw x α) (8 ^ m) ≤ t * (lam * ∑ i, ‖α i‖ ^ 2) := by
      have hp : 0 < t ^ m := by positivity
      have h6 : S x (tw x α) (8 ^ m) ≤ t ^ m * (lam * ∑ i, ‖α i‖ ^ 2) := by
        calc _ ≤ Fintype.card ι * (∑ i, ‖α i‖ ^ 2) * exp (8 ^ m * R ^ 2) := h2.trans (by gcongr)
          _ = (Fintype.card ι / lam * exp (8 ^ m * R ^ 2)) * (lam * ∑ i, ‖α i‖ ^ 2) := by field_simp
          _ ≤ _ := by gcongr
      calc _ ≤ t * (t ^ m)⁻¹ * (t ^ m * (lam * ∑ i, ‖α i‖ ^ 2)) := by gcongr
        _ = _ := by field_simp
    linarith
  calc _ ≤ _ := F_le x α η
    _ ≤ t * (Q x α + lam * ∑ i, ‖α i‖ ^ 2) * exp ((η ⬝ᵥ η) / 8) * (√(3 / 4))⁻¹ ^ d := by gcongr
    _ = _ := by ring
end RFF

end part2

section part3
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal Topology ComplexConjugate Matrix ComplexOrder

namespace RFF
variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The Gaussian kernel matrix `exp (-|x_i - x_j|² / 2)`. -/
noncomputable def K (x : ι → Fin d → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ((exp (-((x i - x j) ⬝ᵥ (x i - x j)) / 2) : ℝ) : ℂ)

/-- The feature matrix of classical random Fourier features: `s` columns
`exp (-i ⟨x_i, η_j⟩) / √s`, one for each frequency `η_j`. -/
noncomputable def Z {s : ℕ} (x : ι → Fin d → ℝ) (η : Fin s → Fin d → ℝ) : Matrix ι (Fin s) ℂ :=
  Matrix.of fun i j => ((√s)⁻¹ : ℝ) * Complex.exp (-(Complex.I * (x i ⬝ᵥ η j : ℝ)))

/-- `A` is a `Δ`-spectral approximation of `B`: `(1 - Δ) B ≤ A ≤ (1 + Δ) B` as quadratic forms. -/
def SpecApprox (Δ : ℝ) (A B : Matrix ι ι ℂ) : Prop := ∀ v : ι → ℂ,
  (1 - Δ) * (star v ⬝ᵥ B *ᵥ v).re ≤ (star v ⬝ᵥ A *ᵥ v).re ∧
    (star v ⬝ᵥ A *ᵥ v).re ≤ (1 + Δ) * (star v ⬝ᵥ B *ᵥ v).re

variable (x : ι → Fin d → ℝ)

lemma F_norm_le (α : ι → ℂ) (η : Fin d → ℝ) : ‖F x α η‖ ≤ ∑ i, ‖α i‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma int_FF (α β : ι → ℂ) : Integrable (fun η => conj (F x α η) * F x β η) (γ d) := by
  have h1 := cont_F x α
  have h2 := cont_F x β
  refine Integrable.of_bound (C := (∑ i, ‖α i‖) * ∑ i, ‖β i‖)
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun η => ?_)
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (F_norm_le x α η) (F_norm_le x β η) (norm_nonneg _) (by positivity)

lemma exp_split (a b : ℂ) (u v : ℝ) :
    conj (a * Complex.exp (Complex.I * (u : ℂ))) * (b * Complex.exp (Complex.I * (v : ℂ))) =
      conj a * b * Complex.exp (Complex.I * ((v - u : ℝ) : ℂ)) := by
  have h : Complex.exp (Complex.I * ((v - u : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (u : ℂ)) * Complex.exp (Complex.I * (v : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, h]; ring

lemma int_e (v : Fin d → ℝ) :
    Integrable (fun η => Complex.exp (Complex.I * (v ⬝ᵥ η : ℝ))) (γ d) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [int_char]; exact_mod_cast (exp_pos _).ne'

lemma form_K (α : ι → ℂ) : star α ⬝ᵥ K x *ᵥ α = ((∫ η, ‖F x α η‖ ^ 2 ∂γ d : ℝ) : ℂ) := by
  have h1 : ∀ η, ((‖F x α η‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, conj (α i) * α j * Complex.exp (Complex.I * ((x j - x i) ⬝ᵥ η : ℝ)) := fun η => by
    have h2 : F x α η = ∑ i, α i * Complex.exp (Complex.I * ((x i ⬝ᵥ η : ℝ) : ℂ)) := rfl
    rw [Complex.ofReal_pow, ← Complex.conj_mul', h2, map_sum]
    refine (sum_mul_sum _ _ _ _).trans ?_
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [exp_split, ← sub_dotProduct]
  have hi : ∀ i j, Integrable (fun η => conj (α i) * α j *
      Complex.exp (Complex.I * ((x j - x i) ⬝ᵥ η : ℝ))) (γ d) := fun i j => by
    exact (int_e (x j - x i)).const_mul _
  rw [← integral_complex_ofReal]
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  change ∑ i, conj (α i) * ∑ j, K x i j * α j = _
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, int_char]
  have h3 : (x j - x i) ⬝ᵥ (x j - x i) = (x i - x j) ⬝ᵥ (x i - x j) := by
    rw [← neg_sub (x i) (x j), neg_dotProduct_neg]
  rw [h3, K, Matrix.of_apply]
  ring

lemma form_gram {κ : Type*} [Fintype κ] (M : Matrix κ ι ℂ) (α : ι → ℂ) :
    star α ⬝ᵥ (Mᴴ * M) *ᵥ α = ((∑ j, ‖(M *ᵥ α) j‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  generalize M *ᵥ α = w
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
  push_cast; rfl

lemma form_Z {s : ℕ} (η : Fin s → Fin d → ℝ) (α : ι → ℂ) :
    star α ⬝ᵥ (Z x η * (Z x η)ᴴ) *ᵥ α = (((∑ j, ‖F x α (η j)‖ ^ 2) / s : ℝ) : ℂ) := by
  have h1 : ∀ j, ((Z x η)ᴴ *ᵥ α) j = ((√s)⁻¹ : ℝ) * F x α (η j) := fun j => by
    simp only [Matrix.mulVec, Matrix.conjTranspose_apply, Z, Matrix.of_apply, F, mul_sum]
    simp only [dotProduct]
    refine sum_congr rfl fun i _ => ?_
    generalize ∑ l, x i l * η j l = u
    have : star (((√s)⁻¹ : ℝ) * Complex.exp (-(Complex.I * (u : ℂ)))) =
        ((√s)⁻¹ : ℝ) * Complex.exp (Complex.I * (u : ℂ)) := by
      change conj _ = _
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
        map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
    rw [this]; ring
  have h2 := form_gram (Z x η)ᴴ α
  rw [Matrix.conjTranspose_conjTranspose] at h2
  rw [h2]
  simp only [h1, norm_mul, mul_pow, Complex.norm_real, norm_inv, inv_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg s)]
  rw [← mul_sum, div_eq_inv_mul]

lemma Q_eq (α : ι → ℂ) : Q x α = ∫ η, ‖F x α η‖ ^ 2 ∂γ d := by
  have := form_K x α
  have h : (star α ⬝ᵥ K x *ᵥ α).re = Q x α := by
    unfold Q; refine congrArg Complex.re ?_
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [K, Matrix.of_apply, Pi.star_apply, RCLike.star_def, dotProduct]; ring
  rw [← h, this, Complex.ofReal_re]

variable [DecidableEq ι]

lemma form_one (lam : ℝ) (A : Matrix ι ι ℂ) (α : ι → ℂ) :
    star α ⬝ᵥ (A + (lam : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ α =
      star α ⬝ᵥ A *ᵥ α + ((lam * ∑ i, ‖α i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  congr 1
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', smul_eq_mul]
  push_cast; ring

/-- the regularised quadratic form -/
noncomputable def B (lam : ℝ) (α : ι → ℂ) : ℝ := Q x α + lam * ∑ i, ‖α i‖ ^ 2

lemma form_B (lam : ℝ) (α : ι → ℂ) :
    star α ⬝ᵥ (K x + (lam : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ α = (B x lam α : ℂ) := by
  rw [form_one, form_K, B, Q_eq]; push_cast; ring

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- coordinates in which the regularised form is the sum of squares -/
lemma exists_coord {lam : ℝ} (hlam : 0 < lam) : ∃ L L' : Matrix ι ι ℂ, L * L' = 1 ∧
    ∀ c, B x lam (L *ᵥ c) = ∑ a, ‖c a‖ ^ 2 := by
  have hpd : (K x + (lam : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun α hα => ?_
    · refine Matrix.IsHermitian.add ?_ ?_
      · ext i j
        simp only [K, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal]
        rw [← neg_sub (x i) (x j), neg_dotProduct_neg]
      · ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          RCLike.star_def, map_mul, Complex.conj_ofReal]
        by_cases h : i = j
        · simp [h]
        · simp [h, Ne.symm h]
    · rw [form_B]
      have h1 : 0 ≤ Q x α := by rw [Q_eq]; positivity
      have h2 : 0 < ∑ i, ‖α i‖ ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hα
        exact sum_pos' (fun _ _ => by positivity) ⟨i, mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩
      exact_mod_cast (by unfold B; positivity : 0 < B x lam α)
  obtain ⟨M, hM, he⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hpd.isStrictlyPositive
  lift M to (Matrix ι ι ℂ)ˣ using hM
  refine ⟨M⁻¹.val, M.val, by simp, fun c => ?_⟩
  have h1 := form_B x lam (M⁻¹.val *ᵥ c)
  rw [he, Matrix.star_eq_conjTranspose, form_gram, Matrix.mulVec_mulVec, Units.mul_inv,
    Matrix.one_mulVec] at h1
  exact_mod_cast h1.symm
end RFF

end part3

section part4
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal Topology ComplexConjugate Matrix ComplexOrder

namespace RFF

section avg
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {s : ℕ}

lemma avg_real (hs : 0 < s) {h : Ω → ℝ} (hh : MemLp h 2 μ) :
    MemLp (fun ω : Fin s → Ω => (∑ j, h (ω j)) / s - ∫ y, h y ∂μ) 2 (Measure.pi fun _ => μ) ∧
    ∫ ω : Fin s → Ω, ((∑ j, h (ω j)) / s - ∫ y, h y ∂μ) ^ 2 ∂(Measure.pi fun _ => μ) ≤
      (∫ y, h y ^ 2 ∂μ) / s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hc : ∀ j : Fin s, MemLp (fun ω : Fin s → Ω => h (ω j)) 2 (Measure.pi fun _ => μ) := fun j =>
    hh.comp_measurePreserving (measurePreserving_eval (fun _ : Fin s => μ) j)
  have hsum : MemLp (fun ω : Fin s → Ω => ∑ j, h (ω j)) 2 (Measure.pi fun _ => μ) :=
    memLp_finsetSum _ fun j _ => hc j
  have h1 : MemLp (fun ω : Fin s → Ω => (∑ j, h (ω j)) / s) 2 (Measure.pi fun _ => μ) := by
    simpa only [div_eq_inv_mul] using hsum.const_mul (s : ℝ)⁻¹
  refine ⟨h1.sub (memLp_const _), ?_⟩
  have hm : ∫ ω : Fin s → Ω, (∑ j, h (ω j)) / s ∂(Measure.pi fun _ => μ) = ∫ y, h y ∂μ := by
    rw [integral_div, integral_finsetSum _ fun j _ => (hc j).integrable one_le_two]
    have : ∀ j : Fin s, ∫ ω : Fin s → Ω, h (ω j) ∂(Measure.pi fun _ => μ) = ∫ y, h y ∂μ := fun j =>
      (integral_comp_eval (μ := fun _ : Fin s => μ) (i := j) hh.aestronglyMeasurable)
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hv : Var[fun ω : Fin s → Ω => (∑ j, h (ω j)) / s; Measure.pi fun _ => μ] = Var[h; μ] / s := by
    have h2 := variance_sum_pi (μ := fun _ : Fin s => μ) (X := fun _ => h) fun _ => hh
    have h3 : (fun ω : Fin s → Ω => (∑ j, h (ω j)) / s) =
        fun ω => (s : ℝ)⁻¹ * (∑ j, fun ω : Fin s → Ω => h (ω j)) ω := by
      ext ω; rw [Finset.sum_apply, div_eq_inv_mul]
    rw [h3, variance_const_mul, h2]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [variance_eq_integral h1.aemeasurable, hm] at hv
  rw [hv]
  gcongr
  rw [variance_eq_sub hh]
  have : 0 ≤ (∫ y, h y ∂μ) ^ 2 := sq_nonneg _
  simp only [Pi.pow_apply]
  linarith

lemma avg_complex (hs : 0 < s) {g : Ω → ℂ} (hg : MemLp g 2 μ) :
    Integrable (fun ω : Fin s → Ω => ‖(∑ j, g (ω j)) / s - ∫ y, g y ∂μ‖ ^ 2) (Measure.pi fun _ => μ) ∧
    ∫ ω : Fin s → Ω, ‖(∑ j, g (ω j)) / s - ∫ y, g y ∂μ‖ ^ 2 ∂(Measure.pi fun _ => μ) ≤
      (∫ y, ‖g y‖ ^ 2 ∂μ) / s := by
  have hgi : Integrable g μ := hg.integrable one_le_two
  obtain ⟨r1, r2⟩ := avg_real μ hs (h := fun y => (g y).re) hg.re
  obtain ⟨i1, i2⟩ := avg_real μ hs (h := fun y => (g y).im) hg.im
  have e : ∀ ω : Fin s → Ω, ‖(∑ j, g (ω j)) / s - ∫ y, g y ∂μ‖ ^ 2 =
      ((∑ j, (g (ω j)).re) / s - ∫ y, (g y).re ∂μ) ^ 2 +
      ((∑ j, (g (ω j)).im) / s - ∫ y, (g y).im ∂μ) ^ 2 := fun ω => by
    have hre : ∫ y, (g y).re ∂μ = (∫ y, g y ∂μ).re := integral_re hgi
    have him : ∫ y, (g y).im ∂μ = (∫ y, g y ∂μ).im := integral_im hgi
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Complex.sub_re, Complex.sub_im,
      Complex.div_natCast_re, Complex.div_natCast_im, Complex.re_sum, Complex.im_sum]
    ring
  simp_rw [e]
  have ir := r1.integrable_sq
  have ii := i1.integrable_sq
  refine ⟨ir.add ii, ?_⟩
  rw [integral_add ir ii]
  refine (add_le_add r2 i2).trans (le_of_eq ?_)
  have j1 : Integrable (fun y => (g y).re ^ 2) μ := hg.re.integrable_sq
  have j2 : Integrable (fun y => (g y).im ^ 2) μ := hg.im.integrable_sq
  rw [← add_div, ← integral_add j1 j2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Complex.sq_norm, Complex.normSq_apply]
  change (g y).re ^ 2 + (g y).im ^ 2 = _
  ring
end avg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (x : ι → Fin d → ℝ)

/-- **Main estimate.** If the leverage-type bound `‖F α η‖² ≤ C(η) B(α)` holds, then `s` features give a
`Δ`-spectral approximation except with probability `E C² / (s Δ²)`. -/
lemma approx_of_lev {lam : ℝ} (hlam : 0 < lam) {C : (Fin d → ℝ) → ℝ}
    (hC : ∀ α η, ‖F x α η‖ ^ 2 ≤ C η * B x lam α) (hC0 : ∀ η, 0 ≤ C η)
    (hCi : Integrable (fun η => C η ^ 2) (γ d)) {s : ℕ} (hs : 0 < s) {Δ : ℝ} (hΔ : 0 < Δ) :
    (Measure.pi fun _ : Fin s => γ d) {η | ¬ SpecApprox Δ
      (Z x η * (Z x η)ᴴ + (lam : ℂ) • (1 : Matrix ι ι ℂ)) (K x + (lam : ℂ) • (1 : Matrix ι ι ℂ))} ≤
      ENNReal.ofReal ((∫ η, C η ^ 2 ∂γ d) / (s * Δ ^ 2)) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨L, L', hL, hB⟩ := exists_coord x hlam
  set u : ι → ι → ℂ := fun a i => L i a with hu
  set Φ : ι → (Fin d → ℝ) → ℂ := fun a => F x (u a) with hΦ
  have hΦc : ∀ a, Continuous (Φ a) := fun a => cont_F x _
  have hlin : ∀ c η, F x (L *ᵥ c) η = ∑ a, c a * Φ a η := fun c η => by
    simp only [F, hΦ, Matrix.mulVec, dotProduct, hu, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  -- total leverage
  have hτ : ∀ η, ∑ a, ‖Φ a η‖ ^ 2 ≤ C η := fun η => by
    set τ := ∑ a, ‖Φ a η‖ ^ 2 with hτ
    have h1 := hC (L *ᵥ fun a => conj (Φ a η)) η
    rw [hB, hlin] at h1
    have h2 : ∑ a, conj (Φ a η) * Φ a η = ((τ : ℝ) : ℂ) := by
      rw [hτ]; push_cast; exact sum_congr rfl fun a _ => Complex.conj_mul' _
    have h3 : ∑ a, ‖conj (Φ a η)‖ ^ 2 = τ := by simp only [RCLike.norm_conj, hτ]
    have h0 : 0 ≤ τ := by positivity
    rw [h2, h3, Complex.norm_real, Real.norm_of_nonneg h0] at h1
    rcases h0.eq_or_lt with h | h
    · rw [← h]; exact hC0 η
    · nlinarith
  -- the error matrix
  set g : ι → ι → (Fin d → ℝ) → ℂ := fun a b η => conj (Φ a η) * Φ b η with hg
  set G : ι → ι → (Fin s → Fin d → ℝ) → ℂ := fun a b η =>
    (∑ j, g a b (η j)) / s - ∫ y, g a b y ∂γ d with hG
  have hgL : ∀ a b, MemLp (g a b) 2 (γ d) := fun a b => by
    have h1 := hΦc a
    have h2 := hΦc b
    refine MemLp.of_bound (C := (∑ i, ‖u a i‖) * ∑ i, ‖u b i‖)
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun η => ?_)
    rw [hg, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (F_norm_le x _ η) (F_norm_le x _ η) (norm_nonneg _) (by positivity)
  have hdiff : ∀ c η, ((∑ j, ‖F x (L *ᵥ c) (η j)‖ ^ 2) / s - Q x (L *ᵥ c) : ℝ) =
      ∑ a, ∑ b, conj (c a) * c b * G a b η := fun c η => by
    have h1 : ∀ y, ((‖F x (L *ᵥ c) y‖ ^ 2 : ℝ) : ℂ) = ∑ a, ∑ b, conj (c a) * c b * g a b y := fun y => by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', hlin, map_sum]
      refine (sum_mul_sum _ _ _ _).trans ?_
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [map_mul, hg]; ring
    have hgi : ∀ a b, Integrable (g a b) (γ d) := fun a b => (hgL a b).integrable one_le_two
    rw [Q_eq, Complex.ofReal_sub, ← integral_complex_ofReal, Complex.ofReal_div, Complex.ofReal_sum]
    simp_rw [h1]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hgi a b).const_mul _]
    have h2 : ∀ a, ∫ y, ∑ b, conj (c a) * c b * g a b y ∂γ d =
        ∑ b, conj (c a) * c b * ∫ y, g a b y ∂γ d := fun a => by
      rw [integral_finsetSum _ fun b _ => (hgi a b).const_mul _]
      exact sum_congr rfl fun b _ => integral_const_mul _ _
    simp_rw [h2]
    rw [sum_comm, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_sum, hG]
    push_cast; ring
  have hbound : ∀ c η, |(∑ j, ‖F x (L *ᵥ c) (η j)‖ ^ 2) / s - Q x (L *ᵥ c)| ≤
      √(∑ a, ∑ b, ‖G a b η‖ ^ 2) * ∑ a, ‖c a‖ ^ 2 := fun c η => by
    have h1 : |(∑ j, ‖F x (L *ᵥ c) (η j)‖ ^ 2) / s - Q x (L *ᵥ c)| ≤
        ∑ p : ι × ι, (‖c p.1‖ * ‖c p.2‖) * ‖G p.1 p.2 η‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, Fintype.sum_prod_type]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans
        (sum_le_sum fun b _ => ?_))
      rw [norm_mul, norm_mul, RCLike.norm_conj]
    refine h1.trans ?_
    have h2 := sum_mul_sq_le_sq_mul_sq univ (fun p : ι × ι => ‖c p.1‖ * ‖c p.2‖)
      (fun p => ‖G p.1 p.2 η‖)
    have h3 : ∑ p : ι × ι, (‖c p.1‖ * ‖c p.2‖) ^ 2 = (∑ a, ‖c a‖ ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type, sq, sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [h3, Fintype.sum_prod_type (f := fun p : ι × ι => ‖G p.1 p.2 η‖ ^ 2)] at h2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  -- the bad event
  have hsub : {η : Fin s → Fin d → ℝ | ¬ SpecApprox Δ
      (Z x η * (Z x η)ᴴ + (lam : ℂ) • (1 : Matrix ι ι ℂ)) (K x + (lam : ℂ) • (1 : Matrix ι ι ℂ))} ⊆
      {η | Δ ^ 2 ≤ ∑ a, ∑ b, ‖G a b η‖ ^ 2} := by
    intro η hη
    by_contra hcon
    rw [Set.mem_setOf_eq, not_le] at hcon
    refine hη fun v => ?_
    have hv : v = L *ᵥ (L' *ᵥ v) := by rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
    set c := L' *ᵥ v
    rw [hv, form_B, form_one, form_Z, Complex.ofReal_re, ← Complex.ofReal_add, Complex.ofReal_re]
    have h1 := hbound c η
    have h2 : √(∑ a, ∑ b, ‖G a b η‖ ^ 2) ≤ Δ := by
      rw [Real.sqrt_le_left hΔ.le]; exact hcon.le
    have h3 : 0 ≤ ∑ a, ‖c a‖ ^ 2 := by positivity
    have h4 := abs_le.1 (h1.trans (mul_le_mul_of_nonneg_right h2 h3))
    rw [← hB c] at h4
    have h5 : B x lam (L *ᵥ c) = Q x (L *ᵥ c) + lam * ∑ i, ‖(L *ᵥ c) i‖ ^ 2 := rfl
    constructor <;> nlinarith [h4.1, h4.2]
  refine (measure_mono hsub).trans ?_
  have hint : ∀ a b, Integrable (fun η => ‖G a b η‖ ^ 2) (Measure.pi fun _ : Fin s => γ d) :=
    fun a b => (avg_complex (γ d) hs (hgL a b)).1
  have hint2 : Integrable (fun η => ∑ a, ∑ b, ‖G a b η‖ ^ 2) (Measure.pi fun _ : Fin s => γ d) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b
  have hmean : ∫ η, ∑ a, ∑ b, ‖G a b η‖ ^ 2 ∂(Measure.pi fun _ : Fin s => γ d) ≤
      (∫ η, C η ^ 2 ∂γ d) / s := by
    have i1 : ∀ a b, Integrable (fun y => ‖g a b y‖ ^ 2) (γ d) := fun a b => (hgL a b).integrable_norm_pow two_ne_zero
    calc _ = ∑ a, ∑ b, ∫ η, ‖G a b η‖ ^ 2 ∂(Measure.pi fun _ : Fin s => γ d) := by
          rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
          exact sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hint a b
      _ ≤ ∑ a, ∑ b, (∫ y, ‖g a b y‖ ^ 2 ∂γ d) / s :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => (avg_complex (γ d) hs (hgL a b)).2
      _ = (∫ y, ∑ a, ∑ b, ‖g a b y‖ ^ 2 ∂γ d) / s := by
          rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i1 a b, sum_div]
          refine sum_congr rfl fun a _ => ?_
          rw [integral_finsetSum _ fun b _ => i1 a b, sum_div]
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ hs'.le
          refine integral_mono (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i1 a b)
            hCi fun y => ?_
          have h1 : ∑ a, ∑ b, ‖g a b y‖ ^ 2 = (∑ a, ‖Φ a y‖ ^ 2) ^ 2 := by
            rw [sq, sum_mul_sum]
            exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
              rw [hg]; simp only [norm_mul, RCLike.norm_conj]; ring
          simp only [h1]
          have := hτ y
          gcongr
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun η => by positivity) hint2 (Δ ^ 2)
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_div, le_div_iff₀ hΔ2, mul_comm]
  exact hmk.trans hmean
end RFF

end part4

section part5
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal Topology ComplexConjugate Matrix ComplexOrder

namespace RFF
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- **Number of features, explicit form.** For points with `|x_i| ≤ R`, any `m ≥ 1` and
`s ≥ 2^d (N exp (8^m R²))^(2/m) / (ρ Δ²)`, `N = n / lam`, classical random Fourier features give a
`Δ`-spectral approximation of the regularised kernel matrix with probability at least `1 - ρ`. -/
theorem few_features [Nonempty ι] (x : ι → Fin d → ℝ) {R lam Δ ρ : ℝ} (hlam : 0 < lam)
    (hΔ : 0 < Δ) (hρ : 0 < ρ) (hR : ∀ i, x i ⬝ᵥ x i ≤ R ^ 2) {m s : ℕ} (hm : 1 ≤ m)
    (hs : 2 ^ d * (Fintype.card ι / lam * exp (8 ^ m * R ^ 2)) ^ (2 / m : ℝ) / (ρ * Δ ^ 2) ≤ s) :
    (Measure.pi fun _ : Fin s => γ d) {η | ¬ SpecApprox Δ
      (Z x η * (Z x η)ᴴ + (lam : ℂ) • (1 : Matrix ι ι ℂ)) (K x + (lam : ℂ) • (1 : Matrix ι ι ℂ))} ≤
      ENNReal.ofReal ρ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set P := Fintype.card ι / lam * exp (8 ^ m * R ^ 2) with hP
  have hP0 : 0 < P := by positivity
  set t := P ^ (1 / m : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have htm : t ^ m = P := by
    rw [ht, ← rpow_natCast, ← rpow_mul hP0.le, one_div, inv_mul_cancel₀ hm'.ne', rpow_one]
  have ht2 : P ^ (2 / m : ℝ) = t ^ 2 := by
    rw [ht, ← rpow_natCast, ← rpow_mul hP0.le]; congr 1; push_cast; ring
  rw [ht2] at hs
  have hs0 : 0 < s := by
    have : 0 < 2 ^ d * t ^ 2 / (ρ * Δ ^ 2) := by positivity
    exact_mod_cast this.trans_le hs
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  set c := (√(3 / 4 : ℝ))⁻¹ with hc
  have hc2 : c ^ 2 = 4 / 3 := by rw [hc, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc0 : 0 < c := by positivity
  obtain ⟨g1, g2⟩ := sqd (d := d) (c := 1 / 4) (by norm_num)
  have hsq : ∀ η : Fin d → ℝ, (t * c ^ d * exp ((η ⬝ᵥ η) / 8)) ^ 2 =
      t ^ 2 * (4 / 3) ^ d * exp (1 / 4 * (η ⬝ᵥ η)) := fun η => by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm d 2, pow_mul, hc2, ← exp_nat_mul]
    congr 2; push_cast; ring
  have h := approx_of_lev x hlam (C := fun η => t * c ^ d * exp ((η ⬝ᵥ η) / 8))
    (fun α η => lev x hlam hR hm ht0 htm.ge α η) (fun η => by positivity)
    (by simp_rw [hsq]; exact g1.const_mul _) hs0 hΔ
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  simp_rw [hsq]
  rw [integral_const_mul, g2, mul_assoc, ← mul_pow]
  have h23 : (4 / 3 : ℝ) * (√(1 - 2 * (1 / 4)))⁻¹ ≤ 2 := by
    have : (2 / 3 : ℝ) ≤ √(1 - 2 * (1 / 4)) := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : (√(1 - 2 * (1 / 4) : ℝ))⁻¹ ≤ (2 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
    linarith
  have h24 : ((4 / 3 : ℝ) * (√(1 - 2 * (1 / 4)))⁻¹) ^ d ≤ 2 ^ d := by gcongr
  rw [div_le_iff₀ (by positivity)] at hs ⊢
  have := mul_le_mul_of_nonneg_left h24 (sq_nonneg t)
  linarith

/-- **The conjecture is false.** For points in a fixed ball, `C N^ε` features suffice for every `ε > 0`,
where `N = n / lam` and `C` depends only on the dimension, the radius, `Δ`, `ρ` and `ε`. -/
theorem conjecture_false (d : ℕ) (R : ℝ) {Δ ρ ε : ℝ} (hΔ : 0 < Δ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → Fin d → ℝ) (lam : ℝ), 0 < n → 0 < lam → 1 ≤ n / lam →
      (∀ i, x i ⬝ᵥ x i ≤ R ^ 2) → ∀ s : ℕ, C * (n / lam) ^ ε ≤ s →
      (Measure.pi fun _ : Fin s => γ d) {η | ¬ SpecApprox Δ
        (Z x η * (Z x η)ᴴ + (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
        (K x + (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))} ≤ ENNReal.ofReal ρ := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 / ε + 1)
  have hm' : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm'
  have hme : 2 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm']
    have : 2 / ε ≤ m := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  refine ⟨2 ^ d * (exp (8 ^ m * R ^ 2)) ^ (2 / m : ℝ) / (ρ * Δ ^ 2), by positivity,
    fun n x lam hn hlam hN hR s hs => ?_⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine few_features x hlam hΔ hρ hR hm1 (le_trans ?_ hs)
  rw [Fintype.card_fin, mul_rpow (by positivity) (exp_pos _).le, div_mul_eq_mul_div]
  have h1 : (n / lam : ℝ) ^ (2 / m : ℝ) ≤ (n / lam) ^ ε := rpow_le_rpow_of_exponent_le hN hme
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 ^ d * exp (8 ^ m * R ^ 2) ^ (2 / m : ℝ))
  calc _ ≤ 2 ^ d * exp (8 ^ m * R ^ 2) ^ (2 / m : ℝ) * (n / lam) ^ ε / (ρ * Δ ^ 2) := by
        refine div_le_div_of_nonneg_right (le_trans (le_of_eq (by ring)) h2) (by positivity)
    _ = _ := by ring
end RFF

end part5

section part6
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal Topology ComplexConjugate Matrix ComplexOrder

namespace RFF

/-- the bad dataset: `M` copies of each of the `k + 1` equally spaced points of `[-R, R]` -/
noncomputable def pts (R : ℝ) (M k : ℕ) (p : Fin M × Fin (k + 1)) (_ : Fin 1) : ℝ := R * (2 * p.2 / k - 1)

/-- the bad direction: a `k`-th finite difference -/
noncomputable def wts (M k : ℕ) (p : Fin M × Fin (k + 1)) : ℂ := (-1) ^ (p.2 : ℕ) * (k.choose p.2 : ℂ)

lemma F_pts (R : ℝ) (M k : ℕ) (η : Fin 1 → ℝ) :
    ‖F (pts R M k) (wts M k) η‖ = M * |2 * sin (R * η 0 / k)| ^ k := by
  set z : ℂ := Complex.exp (Complex.I * ((2 * (R * η 0 / k) : ℝ) : ℂ)) with hz
  have h1 : ∀ p : Fin M × Fin (k + 1), wts M k p * Complex.exp (Complex.I * (pts R M k p ⬝ᵥ η : ℝ)) =
      Complex.exp (Complex.I * ((-(R * η 0) : ℝ) : ℂ)) * ((-z) ^ (p.2 : ℕ) * (k.choose p.2 : ℂ)) := by
    intro p
    have : Complex.exp (Complex.I * (pts R M k p ⬝ᵥ η : ℝ)) =
        Complex.exp (Complex.I * ((-(R * η 0) : ℝ) : ℂ)) * z ^ (p.2 : ℕ) := by
      rw [hz, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
      simp only [dotProduct, pts, univ_unique, Fin.default_eq_zero, sum_singleton]
      push_cast; ring
    rw [this, wts, neg_pow z]; ring
  have h2 : F (pts R M k) (wts M k) η = Complex.exp (Complex.I * ((-(R * η 0) : ℝ) : ℂ)) * (M * (1 - z) ^ k) := by
    unfold F
    rw [sum_congr rfl fun p _ => h1 p, ← mul_sum, Fintype.sum_prod_type]
    congr 1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    have := add_pow (-z) 1 k
    simp only [one_pow, mul_one] at this
    rw [show 1 - z = -z + 1 by ring, this, Finset.sum_range]
  rw [h2, norm_mul, norm_mul, norm_pow, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_natCast, norm_sub_rev, hz, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    mul_div_cancel_left₀ (R * η 0 / k) (two_ne_zero)]

lemma sum_wts (M k : ℕ) : ∑ p, ‖wts M k p‖ ^ 2 ≤ M * 4 ^ k := by
  rw [Fintype.sum_prod_type]
  simp only [wts, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr
  have h1 : ∑ i : Fin (k + 1), ((k.choose i : ℕ) : ℝ) = 2 ^ k := by
    rw [← Finset.sum_range (fun i => ((k.choose i : ℕ) : ℝ))]
    exact_mod_cast Nat.sum_range_choose k
  have h2 : ∑ i : Fin (k + 1), ((k.choose i : ℕ) : ℝ) ^ 2 ≤ (∑ i : Fin (k + 1), ((k.choose i : ℕ) : ℝ)) ^ 2 :=
    sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity
  rw [h1] at h2
  refine h2.trans (le_of_eq ?_)
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma gauss_Icc {a : ℝ} (ha : 0 ≤ a) :
    (√(2 * π))⁻¹ * exp (-(a + 1) ^ 2 / 2) ≤ (gaussianReal 0 1).real (Set.Icc a (a + 1)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Icc fun y _ => gaussianPDFReal_nonneg _ _ _)]
  have h1 : ∫ _ in Set.Icc a (a + 1), (√(2 * π))⁻¹ * exp (-(a + 1) ^ 2 / 2) =
      (√(2 * π))⁻¹ * exp (-(a + 1) ^ 2 / 2) := by
    rw [setIntegral_const]; simp
  rw [← h1]
  refine setIntegral_mono_on (integrableOn_const (by simp)) (integrable_gaussianPDFReal _ _).integrableOn
    measurableSet_Icc fun y hy => ?_
  rw [gaussianPDFReal]
  have : exp (-(a + 1) ^ 2 / 2) ≤ exp (-y ^ 2 / 2) := by
    refine exp_le_exp.2 ?_
    have : y ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ (ha.trans hy.1) hy.2 2
    linarith
  simpa using mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (√(2 * π))⁻¹)

/-- numerical comparison -/
lemma numer {k : ℕ} (hk : 44 ≤ k) :
    (3 / 2 : ℝ) ^ k ≤ (6.48) ^ k * ((√(2 * π))⁻¹ * exp (-(√(2 * k) + 1) ^ 2 / 2)) := by
  have hk' : (44 : ℝ) ≤ k := by exact_mod_cast hk
  have he : exp (5 / 4) ≤ 4.32 := by
    have h1 : exp (5 / 4) ^ 4 = exp 1 ^ 5 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
    have h2 : exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 5
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [h1]; refine h2.trans (by norm_num)
  have hpi : √(2 * π) ≤ exp 1 := by
    rw [Real.sqrt_le_left (exp_pos _).le]
    have := exp_one_gt_d9; have := pi_lt_d2
    nlinarith
  have hs : √(2 * k : ℝ) ≤ k / 8 + 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ((k : ℝ) / 8 - 4)]
  have hs2 : √(2 * k : ℝ) ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
  have h3 : exp 1 * exp ((√(2 * k) + 1) ^ 2 / 2) ≤ exp (5 / 4) ^ k := by
    rw [← exp_add, ← exp_nat_mul]
    refine exp_le_exp.2 ?_
    nlinarith
  have h4 : √(2 * π) * exp ((√(2 * k) + 1) ^ 2 / 2) ≤ 4.32 ^ k :=
    (mul_le_mul_of_nonneg_right hpi (exp_pos _).le).trans (h3.trans (pow_le_pow_left₀ (exp_pos _).le he k))
  have h5 : (6.48 : ℝ) ^ k = (3 / 2) ^ k * 4.32 ^ k := by rw [← mul_pow]; norm_num
  have h6 : (√(2 * π))⁻¹ * exp (-(√(2 * k) + 1) ^ 2 / 2) = (√(2 * π) * exp ((√(2 * k) + 1) ^ 2 / 2))⁻¹ := by
    rw [mul_inv, ← exp_neg, neg_div]
  rw [h5, h6, mul_assoc]
  have hp : 0 < √(2 * π) * exp ((√(2 * k) + 1) ^ 2 / 2) := by positivity
  have : 1 ≤ (4.32 : ℝ) ^ k * (√(2 * π) * exp ((√(2 * k) + 1) ^ 2 / 2))⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hp]; exact h4
  exact le_mul_of_one_le_right (by positivity) this

/-- the kernel sees the bad direction -/
lemma Q_pts {R : ℝ} (hR : 0 < R) (M : ℕ) {k : ℕ} (hk : 44 ≤ k) (hkR : 12 * R ^ 2 ≤ k) :
    M ^ 2 * ((3 / 2) ^ k * (R ^ 2 / k) ^ k) ≤ Q (pts R M k) (wts M k) := by
  have hk' : (44 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set a := √(2 * k : ℝ) with ha
  have ha2 : a ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
  have ha0 : 0 < a := by positivity
  set E : Set (Fin 1 → ℝ) := (fun η => η 0) ⁻¹' Set.Icc a (a + 1) with hE
  have hEm : MeasurableSet E := measurable_pi_apply 0 measurableSet_Icc
  have hEg : (γ 1).real E = (gaussianReal 0 1).real (Set.Icc a (a + 1)) :=
    (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).measureReal_preimage
      measurableSet_Icc.nullMeasurableSet
  have hF : ∀ η ∈ E, M ^ 2 * (6.48 * R ^ 2 / k) ^ k ≤ ‖F (pts R M k) (wts M k) η‖ ^ 2 := by
    intro η hη
    have h1 : a ≤ η 0 := hη.1
    have h2 : η 0 ≤ a + 1 := hη.2
    set u := R * η 0 / k with hu
    have hu0 : 0 < u := by have := ha0.trans_le h1; positivity
    have hu2 : u ^ 2 ≤ 0.4 := by
      have h3 : (a + 1) ^ 2 ≤ 4 * k := by nlinarith [sq_nonneg (a - 4)]
      have h4 : (η 0) ^ 2 ≤ 4 * k := (pow_le_pow_left₀ (ha0.le.trans h1) h2 2).trans h3
      have h5 : u ^ 2 = R ^ 2 * (η 0) ^ 2 / k ^ 2 := by rw [hu]; ring
      rw [h5, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg R)]
    have hu1 : u ≤ 1 := by nlinarith
    have hsin : 0.9 * u ≤ sin u := by
      have := sin_gt_sub_cube hu0
      nlinarith
    rw [F_pts, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs]
    gcongr
    have h6 : 6.48 * R ^ 2 / k = (2 * 0.9 * (R * a / k)) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow R, ha2]; field_simp; norm_num
    rw [h6]
    have h7 : R * a / k ≤ u := by rw [hu]; gcongr
    have h8 : 0 ≤ R * a / k := by positivity
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hint : Integrable (fun η => ‖F (pts R M k) (wts M k) η‖ ^ 2) (γ 1) := by
    have := cont_F (pts R M k) (wts M k)
    refine Integrable.of_bound (C := (∑ i, ‖wts M k i‖) ^ 2) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun η => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (F_norm_le _ _ _) 2
  rw [Q_eq]
  calc _ = M ^ 2 * (R ^ 2 / k) ^ k * (3 / 2) ^ k := by ring
    _ ≤ M ^ 2 * (R ^ 2 / k) ^ k * ((6.48) ^ k * ((√(2 * π))⁻¹ * exp (-(a + 1) ^ 2 / 2))) := by
        gcongr; exact numer hk
    _ = M ^ 2 * (6.48 * R ^ 2 / k) ^ k * ((√(2 * π))⁻¹ * exp (-(a + 1) ^ 2 / 2)) := by
        rw [mul_div_assoc, mul_pow]; ring
    _ ≤ M ^ 2 * (6.48 * R ^ 2 / k) ^ k * (γ 1).real E := by rw [hEg]; gcongr; exact gauss_Icc ha0.le
    _ = ∫ _ in E, M ^ 2 * (6.48 * R ^ 2 / k) ^ k ∂γ 1 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ η in E, ‖F (pts R M k) (wts M k) η‖ ^ 2 ∂γ 1 :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn hEm hF
    _ ≤ _ := setIntegral_le_integral hint (ae_of_all _ fun η => by positivity)

/-- the frequencies of all features are moderate with probability at least `1 / 2` -/
lemma tail {k s : ℕ} (hs : (s : ℝ) ≤ exp (k / 16) / 4) :
    ENNReal.ofReal (1 / 2) ≤ (Measure.pi fun _ : Fin s => γ 1) {η | ∀ j, (η j 0) ^ 2 < k / 4} := by
  have hm : MeasurableSet {y : Fin 1 → ℝ | (k / 4 : ℝ) ≤ (y 0) ^ 2} :=
    measurableSet_le measurable_const ((measurable_pi_apply 0).pow_const 2)
  have h1 : (γ 1).real {y | (k / 4 : ℝ) ≤ (y 0) ^ 2} ≤ 2 * exp (-(k / 16)) := by
    obtain ⟨g1, g2⟩ := sqd (d := 1) (c := 1 / 4) (by norm_num)
    have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y => (exp_pos _).le) g1 (exp (k / 16))
    rw [g2] at h2
    have h3 : {y : Fin 1 → ℝ | (k / 4 : ℝ) ≤ (y 0) ^ 2} = {y | exp (k / 16) ≤ exp (1 / 4 * (y ⬝ᵥ y))} := by
      ext y
      simp only [Set.mem_setOf_eq, exp_le_exp, dotProduct, univ_unique, Fin.default_eq_zero, sum_singleton]
      constructor <;> intro h <;> nlinarith
    rw [← h3] at h2
    have h4 : (√(1 - 2 * (1 / 4) : ℝ))⁻¹ ^ 1 ≤ 2 := by
      have : (1 / 2 : ℝ) ≤ √(1 - 2 * (1 / 4)) := Real.le_sqrt_of_sq_le (by norm_num)
      rw [pow_one]
      calc _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
        _ = 2 := by norm_num
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
    exact h2.trans h4
  set μ := Measure.pi fun _ : Fin s => γ 1 with hμ
  have hG : MeasurableSet {η : Fin s → Fin 1 → ℝ | ∀ j, (η j 0) ^ 2 < k / 4} := by
    have : {η : Fin s → Fin 1 → ℝ | ∀ j, (η j 0) ^ 2 < k / 4} = ⋂ j, {η : Fin s → Fin 1 → ℝ | (η j 0) ^ 2 < (k : ℝ) / 4} := by
      ext; simp
    rw [this]
    refine MeasurableSet.iInter fun j => measurableSet_lt ?_ measurable_const
    fun_prop
  have h5 : μ.real {η : Fin s → Fin 1 → ℝ | ∀ j, (η j 0) ^ 2 < k / 4}ᶜ ≤ 1 / 2 := by
    have : {η : Fin s → Fin 1 → ℝ | ∀ j, (η j 0) ^ 2 < k / 4}ᶜ =
        ⋃ j, (fun η : Fin s → Fin 1 → ℝ => η j) ⁻¹' {y | (k / 4 : ℝ) ≤ (y 0) ^ 2} := by
      ext; simp
    rw [this]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have h6 : ∀ j : Fin s, μ.real ((fun η : Fin s → Fin 1 → ℝ => η j) ⁻¹' {y | (k / 4 : ℝ) ≤ (y 0) ^ 2}) ≤
        2 * exp (-(k / 16)) := fun j => by
      rw [(measurePreserving_eval (fun _ : Fin s => γ 1) j).measureReal_preimage hm.nullMeasurableSet]
      exact h1
    refine (sum_le_sum fun j _ => h6 j).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h7 : exp (k / 16 : ℝ) * exp (-(k / 16)) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-(k / 16 : ℝ))]
  rw [probReal_compl_eq_one_sub hG] at h5
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Lower limit, core form.** With at most `exp (k/16) / 4` features and `N = n / lam ≥ k^(2k)`,
classical random Fourier features fail on a set of `n = M (k+1)` points of `[-R, R]`. -/
theorem lower_core {R : ℝ} (hR : 0 < R) (M : ℕ) (hM : 1 ≤ M) {k : ℕ} (hk : 44 ≤ k)
    (hkR : 12 * R ^ 2 ≤ k) (hkR' : 8 / R ^ 2 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (hN : (k : ℝ) ^ (2 * k) ≤ (M * (k + 1) : ℕ) / lam) {s : ℕ} (hs0 : 0 < s)
    (hs : (s : ℝ) ≤ exp (k / 16) / 4) :
    ENNReal.ofReal (1 / 2) ≤ (Measure.pi fun _ : Fin s => γ 1) {η | ¬ SpecApprox (1 / 2)
      (Z (pts R M k) η * (Z (pts R M k) η)ᴴ + (lam : ℂ) • (1 : Matrix (Fin M × Fin (k + 1)) _ ℂ))
      (K (pts R M k) + (lam : ℂ) • (1 : Matrix (Fin M × Fin (k + 1)) _ ℂ))} := by
  refine (tail hs).trans (measure_mono fun η hη happ => ?_)
  have hk' : (44 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  have h1 := (happ (wts M k)).1
  rw [form_B, form_one, form_Z, Complex.ofReal_re, ← Complex.ofReal_add, Complex.ofReal_re, B] at h1
  set r := (R ^ 2 / k) ^ k with hr
  have hr0 : 0 < r := by positivity
  have h2 : (∑ j, ‖F (pts R M k) (wts M k) (η j)‖ ^ 2) / s ≤ M ^ 2 * r := by
    rw [div_le_iff₀ hs']
    have : ∀ j, ‖F (pts R M k) (wts M k) (η j)‖ ^ 2 ≤ M ^ 2 * r := fun j => by
      rw [F_pts, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, hr]
      gcongr
      have h3 : (sin (R * η j 0 / k)) ^ 2 ≤ (R * η j 0 / k) ^ 2 := by
        rw [← sq_abs, ← sq_abs (R * η j 0 / k)]
        exact pow_le_pow_left₀ (abs_nonneg _) abs_sin_le_abs 2
      have h4 : (R * η j 0 / k) ^ 2 ≤ R ^ 2 / (4 * k) := by
        rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have := (hη j).le
        nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ R ^ 2 * (4 * k))]
      have h5 : 4 * (R ^ 2 / (4 * k)) = R ^ 2 / k := by field_simp
      nlinarith
    refine (sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
    simp; ring
  have h3 := Q_pts hR M hk hkR
  have h4 : lam * ∑ p, ‖wts M k p‖ ^ 2 ≤ M ^ 2 * r := by
    have h5 : lam * (k : ℝ) ^ (2 * k) ≤ M * (k + 1) := by
      rw [le_div_iff₀ hlam] at hN; push_cast at hN; linarith
    have h6 : (k + 1 : ℝ) * 4 ^ k ≤ r * (k : ℝ) ^ (2 * k) := by
      have h7 : r * (k : ℝ) ^ (2 * k) = (R ^ 2 * k) ^ k := by
        rw [hr, pow_mul, ← mul_pow]; congr 1; field_simp
      rw [h7]
      have h8 : 8 ≤ R ^ 2 * k := by rw [div_le_iff₀ (by positivity)] at hkR'; linarith
      have h9 : (k + 1 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
      calc (k + 1 : ℝ) * 4 ^ k ≤ 2 ^ k * 4 ^ k := by gcongr
        _ = 8 ^ k := by rw [← mul_pow]; norm_num
        _ ≤ _ := by gcongr
    have hkp : 0 < (k : ℝ) ^ (2 * k) := by positivity
    have h10 : lam * (M * 4 ^ k) * (k : ℝ) ^ (2 * k) ≤ M ^ 2 * r * (k : ℝ) ^ (2 * k) := by
      calc _ = (lam * (k : ℝ) ^ (2 * k)) * (M * 4 ^ k) := by ring
        _ ≤ (M * (k + 1)) * (M * 4 ^ k) := by gcongr
        _ = M ^ 2 * ((k + 1) * 4 ^ k) := by ring
        _ ≤ M ^ 2 * (r * (k : ℝ) ^ (2 * k)) := by gcongr
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left (sum_wts M k) hlam.le).trans (le_of_mul_le_mul_right h10 hkp)
  have h11 : (4 : ℝ) ≤ (3 / 2) ^ k := by
    calc (4 : ℝ) ≤ (3 / 2) ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h12 : M ^ 2 * (4 * r) ≤ M ^ 2 * ((3 / 2) ^ k * r) := by gcongr
  have h13 : 0 < (M : ℝ) ^ 2 * r := by positivity
  nlinarith
end RFF

end part6

section part7
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped ENNReal Topology ComplexConjugate Matrix ComplexOrder

namespace RFF

/-- **Upper limit as a rate.** In a fixed dimension and a fixed ball, `exp (C log N / log log N)`
features suffice, `N = n / lam`. -/
theorem upper_rate (d : ℕ) (R : ℝ) {Δ ρ : ℝ} (hΔ : 0 < Δ) (hρ : 0 < ρ) :
    ∃ C N₀ : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → Fin d → ℝ) (lam : ℝ), 0 < n → 0 < lam → N₀ ≤ n / lam →
      (∀ i, x i ⬝ᵥ x i ≤ R ^ 2) → ∀ s : ℕ, exp (C * (log (n / lam) / log (log (n / lam)))) ≤ s →
      (Measure.pi fun _ : Fin s => γ d) {η | ¬ SpecApprox Δ
        (Z x η * (Z x η)ᴴ + (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
        (K x + (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))} ≤ ENNReal.ofReal ρ := by
  set D : ℝ := 2 ^ d / (ρ * Δ ^ 2) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨12 * (1 + R ^ 2) + D, exp (exp 6), by positivity, fun n x lam hn hlam hN hR s hs => ?_⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set N : ℝ := n / lam with hNd
  have hN0 : 0 < N := (exp_pos _).trans_le hN
  set L := log N with hL
  have hL1 : exp 6 ≤ L := (le_log_iff_exp_le hN0).2 hN
  have hL0 : 0 < L := (exp_pos _).trans_le hL1
  set l := log L with hl
  have hl6 : 6 ≤ l := (le_log_iff_exp_le hL0).2 hL1
  have hl0 : 0 < l := by linarith
  have hlL : l ≤ L := (log_le_sub_one_of_pos hL0).trans (by linarith)
  set m := ⌊l / 3⌋₊ with hm
  have hm1 : (m : ℝ) ≤ l / 3 := Nat.floor_le (by positivity)
  have hm2 : l / 6 ≤ m := by have := Nat.lt_floor_add_one (l / 3); rw [← hm] at this; linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have h8 : (8 : ℝ) ^ m ≤ L := by
    have he : (8 : ℝ) ≤ exp 3 := by
      have h1 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [h1]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 3
    calc (8 : ℝ) ^ m ≤ exp 3 ^ m := by gcongr
      _ = exp (3 * m) := by rw [← exp_nat_mul]; congr 1; ring
      _ ≤ exp l := exp_le_exp.2 (by linarith)
      _ = L := exp_log hL0
  refine few_features x hlam hΔ hρ hR (m := m) (by exact_mod_cast hm0) (le_trans ?_ hs)
  rw [Fintype.card_fin, ← hNd]
  have h1 : (N * exp (8 ^ m * R ^ 2)) ^ (2 / m : ℝ) ≤ exp (12 * (1 + R ^ 2) * (L / l)) := by
    have h2 : N * exp (8 ^ m * R ^ 2) = exp (L + 8 ^ m * R ^ 2) := by rw [exp_add, hL, exp_log hN0]
    rw [h2, ← exp_mul, exp_le_exp]
    have h3 : (2 / m : ℝ) ≤ 12 / l := by
      rw [div_le_div_iff₀ hm0 hl0]; linarith
    have h4 : L + 8 ^ m * R ^ 2 ≤ (1 + R ^ 2) * L := by nlinarith [mul_le_mul_of_nonneg_right h8 (sq_nonneg R)]
    calc _ ≤ ((1 + R ^ 2) * L) * (12 / l) := by gcongr
      _ = _ := by ring
  have h5 : D ≤ exp (D * (L / l)) := by
    have h6 : 1 ≤ L / l := (one_le_div hl0).2 hlL
    calc D ≤ exp D := by linarith [add_one_le_exp D]
      _ ≤ _ := exp_le_exp.2 (le_mul_of_one_le_right hD0.le h6)
  calc _ = D * (N * exp (8 ^ m * R ^ 2)) ^ (2 / m : ℝ) := by rw [hD]; ring
    _ ≤ exp (D * (L / l)) * exp (12 * (1 + R ^ 2) * (L / l)) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring

lemma tendsto_ratio : Tendsto (fun N : ℝ => log N / log (log N)) atTop atTop := by
  have h1 : Tendsto (fun y : ℝ => y / log y) atTop atTop := by
    have h2 : Tendsto (fun y : ℝ => log y / y) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (isLittleO_log_id_atTop).tendsto_div_nhds_zero
      · filter_upwards [eventually_gt_atTop 1] with y hy
        exact div_pos (log_pos hy) (by linarith)
    refine h2.inv_tendsto_nhdsGT_zero.congr fun y => ?_
    simp
  exact h1.comp tendsto_log_atTop

/-- **Lower limit as a rate.** For every radius there are point sets on the line for which
`exp (c log N / log log N)` features are too few. The set has `n = M (k + 1)` points, with `k`
depending on `N` only and any `M ≥ 1`, and `lam = n / N`. -/
theorem lower_rate {R : ℝ} (hR : 0 < R) : ∃ c N₀ : ℝ, 0 < c ∧ ∀ N : ℝ, N₀ ≤ N → ∃ k : ℕ, ∀ M : ℕ, 1 ≤ M →
    ∃ x : Fin M × Fin (k + 1) → Fin 1 → ℝ, (∀ i, x i ⬝ᵥ x i ≤ R ^ 2) ∧
      ∀ s : ℕ, 0 < s → (s : ℝ) ≤ exp (c * (log N / log (log N))) →
      ENNReal.ofReal (1 / 2) ≤ (Measure.pi fun _ : Fin s => γ 1) {η | ¬ SpecApprox (1 / 2)
        (Z x η * (Z x η)ᴴ + ((((M * (k + 1) : ℕ) : ℝ) / N : ℝ) : ℂ) • (1 : Matrix (Fin M × Fin (k + 1)) _ ℂ))
        (K x + ((((M * (k + 1) : ℕ) : ℝ) / N : ℝ) : ℂ) • (1 : Matrix (Fin M × Fin (k + 1)) _ ℂ))} := by
  set Y : ℝ := 200 + 24 * R ^ 2 + 16 / R ^ 2 with hY
  have hy1 : 0 < R ^ 2 := by positivity
  have hy2 : 0 < 16 / R ^ 2 := by positivity
  have hev : ∀ᶠ N : ℝ in atTop, Y ≤ log N / log (log N) ∧ exp (exp 1) ≤ N :=
    (tendsto_ratio.eventually_ge_atTop Y).and (eventually_ge_atTop _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨1 / 64, N₀, by norm_num, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  have hN0 : 0 < N := (exp_pos _).trans_le h2
  set L := log N with hL
  have hL1 : exp 1 ≤ L := (le_log_iff_exp_le hN0).2 h2
  have hL0 : 0 < L := (exp_pos _).trans_le hL1
  set l := log L with hl
  have hl1 : 1 ≤ l := (le_log_iff_exp_le hL0).2 hL1
  have hl0 : 0 < l := by linarith
  set y := L / l with hy
  have hyL : y * l = L := by rw [hy]; field_simp
  set k := ⌊y / 2⌋₊ with hk
  have hy0 : 0 < y := by positivity
  have hk1 : (k : ℝ) ≤ y / 2 := Nat.floor_le (by positivity)
  have hk2 : y / 2 - 1 ≤ k := by have := Nat.lt_floor_add_one (y / 2); rw [← hk] at this; linarith
  have hk3 : (44 : ℝ) ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hkN : (k : ℝ) ^ (2 * k) ≤ N := by
    have hkL : log k ≤ l := by
      refine log_le_log hk0 ?_
      have : y ≤ L := by rw [hy]; exact div_le_self hL0.le hl1
      linarith
    rw [← log_le_log_iff (by positivity) hN0, log_pow]
    push_cast
    calc 2 * (k : ℝ) * log k ≤ 2 * (y / 2) * l := by
          have : 0 ≤ log (k : ℝ) := log_nonneg (by linarith)
          gcongr
      _ = L := by rw [← hyL]; ring
  refine ⟨k, fun M hM => ⟨pts R M k, fun i => ?_, fun s hs0 hs => ?_⟩⟩
  · simp only [dotProduct, pts, univ_unique, sum_singleton]
    have h3 : ((i.2 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 i.2.2
    have h4 : 0 ≤ 2 * ((i.2 : ℕ) : ℝ) / k := by positivity
    have h5 : 2 * ((i.2 : ℕ) : ℝ) / k ≤ 2 := by rw [div_le_iff₀ hk0]; linarith
    set z := 2 * ((i.2 : ℕ) : ℝ) / k
    have : (z - 1) ^ 2 ≤ 1 := by nlinarith
    calc _ = R ^ 2 * (z - 1) ^ 2 := by ring
      _ ≤ R ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hn : (0 : ℝ) < ((M * (k + 1) : ℕ) : ℝ) := by push_cast; positivity
    refine lower_core hR M hM (by exact_mod_cast hk3) (by linarith) ?_ (by positivity) ?_ hs0 ?_
    · have : 8 / R ^ 2 = 16 / R ^ 2 / 2 := by ring
      rw [this]; linarith
    · rw [div_div_cancel₀ hn.ne']; exact hkN
    · refine hs.trans ?_
      rw [le_div_iff₀ (by norm_num)]
      have h4 : (4 : ℝ) ≤ exp 2 := by
        have h1 : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
        rw [h1]; nlinarith [exp_one_gt_d9]
      calc _ ≤ exp (1 / 64 * y) * exp 2 := by gcongr
        _ = exp (1 / 64 * y + 2) := by rw [exp_add]
        _ ≤ _ := exp_le_exp.2 (by linarith)
end RFF

end part7
#print axioms RFF.few_features
#print axioms RFF.conjecture_false
#print axioms RFF.upper_rate
#print axioms RFF.lower_core
#print axioms RFF.lower_rate
