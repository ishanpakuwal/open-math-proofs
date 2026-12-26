import Mathlib

/-!
# The equal split does not always minimise the cross-fit LRT diameter
(Dunn, Ramdas, Balakrishnan, Wasserman, arXiv:2104.14676, Section 3.1)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.
-/

open Finset MeasureTheory ProbabilityTheory Real

namespace CrossFit

variable {d n : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- mean of the data in the part `S` -/
noncomputable def mean (y : Fin n → E d) (S : Finset (Fin n)) : E d := (#S : ℝ)⁻¹ • ∑ i ∈ S, y i

/-- likelihood of `θ` for the data in the part `S`, model `N(θ, I_d)` -/
noncomputable def lik (y : Fin n → E d) (S : Finset (Fin n)) (θ : E d) : ℝ :=
  ∏ i ∈ S, ((√(2*π))^d)⁻¹ * exp (-‖y i - θ‖^2/2)

/-- the cross-fit set for the split `S, Sᶜ` -/
def C (y : Fin n → E d) (S : Finset (Fin n)) (α : ℝ) : Set (E d) :=
  {θ | (lik y S (mean y Sᶜ) / lik y S θ + lik y Sᶜ (mean y S) / lik y Sᶜ θ) / 2 < 1/α}

lemma sum_sq (y : Fin n → E d) {S : Finset (Fin n)} (hS : S.Nonempty) (θ : E d) :
    ∑ i ∈ S, ‖y i - θ‖^2 = ∑ i ∈ S, ‖y i - mean y S‖^2 + #S * ‖θ - mean y S‖^2 := by
  have hc : (#S : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hS).ne'
  have h0 : ∑ i ∈ S, (y i - mean y S) = 0 := by
    rw [sum_sub_distrib, sum_const, mean, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hc, one_smul, sub_self]
  have e : ∀ i, ‖y i - θ‖^2 = ‖y i - mean y S‖^2 - 2 * inner ℝ (y i - mean y S) (θ - mean y S) + ‖θ - mean y S‖^2 := by
    intro i; rw [← norm_sub_sq_real]; congr 2; abel
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, h0, inner_zero_left, sum_const, nsmul_eq_mul]; ring

lemma lik_ratio (y : Fin n → E d) {S : Finset (Fin n)} (hS : S.Nonempty) (θ θ' : E d) :
    lik y S θ' / lik y S θ = exp (#S/2 * (‖θ - mean y S‖^2 - ‖θ' - mean y S‖^2)) := by
  unfold lik
  rw [prod_mul_distrib, prod_mul_distrib, mul_div_mul_left _ _ (by positivity), ← exp_sum, ← exp_sum, ← exp_sub]
  congr 1
  rw [← sum_div, ← sum_div, sum_neg_distrib, sum_neg_distrib, sum_sq y hS θ, sum_sq y hS θ']; ring

/-- the set in terms of the two part means only -/
def K (a b : E d) (n0 n1 c : ℝ) : Set (E d) :=
  {θ | exp (n0/2 * (‖θ - a‖^2 - ‖a - b‖^2)) + exp (n1/2 * (‖θ - b‖^2 - ‖a - b‖^2)) < c}

lemma C_eq (y : Fin n → E d) {S : Finset (Fin n)} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (α : ℝ) :
    C y S α = K (mean y S) (mean y Sᶜ) #S #Sᶜ (2/α) := by
  ext θ; simp only [C, K, Set.mem_setOf_eq]
  rw [lik_ratio y hS, lik_ratio y hS', norm_sub_rev (mean y Sᶜ) (mean y S), div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
  rw [show 1/α*2 = 2/α by ring]

/-! ### Geometry -/

lemma K_sub {a b : E d} {n0 n1 c : ℝ} (h0 : 0 < n0) (h1 : 0 < n1) (hc : 0 < c) {θ : E d} (h : θ ∈ K a b n0 n1 c) :
    ‖θ - a‖^2 < ‖a - b‖^2 + 2 * log c / n0 ∧ ‖θ - b‖^2 < ‖a - b‖^2 + 2 * log c / n1 := by
  simp only [K, Set.mem_setOf_eq] at h
  have e1 := exp_pos (n0/2 * (‖θ - a‖^2 - ‖a - b‖^2))
  have e2 := exp_pos (n1/2 * (‖θ - b‖^2 - ‖a - b‖^2))
  have l1 := (lt_log_iff_exp_lt hc).mpr (by linarith : exp (n0/2 * (‖θ - a‖^2 - ‖a - b‖^2)) < c)
  have l2 := (lt_log_iff_exp_lt hc).mpr (by linarith : exp (n1/2 * (‖θ - b‖^2 - ‖a - b‖^2)) < c)
  constructor
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ h0]; linarith
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ h1]; linarith

lemma ball_bound {A : Set (E d)} {a : E d} {r2 : ℝ} (hr : 0 ≤ r2) (h : ∀ θ ∈ A, ‖θ - a‖^2 < r2) :
    Bornology.IsBounded A ∧ Metric.diam A ^ 2 ≤ 4 * r2 := by
  have hs : A ⊆ Metric.closedBall a √r2 := by
    intro θ hθ; rw [Metric.mem_closedBall, dist_eq_norm]; exact Real.le_sqrt_of_sq_le (h θ hθ).le
  refine ⟨Metric.isBounded_closedBall.subset hs, ?_⟩
  have h1 : Metric.diam A ≤ 2 * √r2 :=
    (Metric.diam_mono hs Metric.isBounded_closedBall).trans (Metric.diam_closedBall (Real.sqrt_nonneg _))
  calc Metric.diam A ^ 2 ≤ (2 * √r2)^2 := pow_le_pow_left₀ Metric.diam_nonneg h1 2
    _ = 4 * r2 := by rw [mul_pow, Real.sq_sqrt hr]; norm_num

lemma upper {a b : E d} {n0 n1 c : ℝ} (h0 : 0 < n0) (h1 : 0 < n1) (hc : 1 ≤ c) :
    Bornology.IsBounded (K a b n0 n1 c) ∧ Metric.diam (K a b n0 n1 c) ^ 2 ≤ 4 * ‖a - b‖^2 + 8 * log c / max n0 n1 := by
  have hl := log_nonneg hc
  rcases max_choice n0 n1 with h | h <;> rw [h]
  · obtain ⟨p, q⟩ := ball_bound (a := a) (r2 := ‖a - b‖^2 + 2 * log c / n0) (by positivity) fun θ hθ => (K_sub h0 h1 (by linarith) hθ).1
    exact ⟨p, q.trans (le_of_eq (by ring))⟩
  · obtain ⟨p, q⟩ := ball_bound (a := b) (r2 := ‖a - b‖^2 + 2 * log c / n1) (by positivity) fun θ hθ => (K_sub h0 h1 (by linarith) hθ).2
    exact ⟨p, q.trans (le_of_eq (by ring))⟩

lemma mem_K {a b θ : E d} {m c : ℝ} (hm : 0 < m) (hc : 0 < c)
    (h1 : ‖θ - a‖^2 < ‖a - b‖^2 + 2 * log (c/2) / m) (h2 : ‖θ - b‖^2 < ‖a - b‖^2 + 2 * log (c/2) / m) : θ ∈ K a b m m c := by
  have hc2 : 0 < c/2 := by linarith
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hm] at h1 h2
  have l1 := (lt_log_iff_exp_lt hc2).mp (by linarith : m/2 * (‖θ - a‖^2 - ‖a - b‖^2) < log (c/2))
  have l2 := (lt_log_iff_exp_lt hc2).mp (by linarith : m/2 * (‖θ - b‖^2 - ‖a - b‖^2) < log (c/2))
  simp only [K, Set.mem_setOf_eq]; linarith

/-- two points `mid ± t e` of the set give a lower bound for the diameter -/
lemma diam_ge {A : Set (E d)} (hA : Bornology.IsBounded A) {p e : E d} (he : ‖e‖ = 1) {R : ℝ}
    (h : ∀ t, 0 ≤ t → t < R → p + t • e ∈ A ∧ p - t • e ∈ A) : 2 * R ≤ Metric.diam A := by
  by_contra hcon; rw [not_le] at hcon
  have h0 : 0 ≤ Metric.diam A := Metric.diam_nonneg
  obtain ⟨t, ht1, ht2⟩ := exists_between (show Metric.diam A / 2 < R by linarith)
  obtain ⟨h1, h2⟩ := h t (by linarith) ht2
  have := Metric.dist_le_diam_of_mem hA h1 h2
  rw [dist_eq_norm, show p + t • e - (p - t • e) = (2*t) • e by module, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at this
  linarith

/-- `d ≥ 2`: use a direction perpendicular to `a - b` -/
lemma lower_two (hd : 2 ≤ d) {a b : E d} {m c : ℝ} (hm : 0 < m) (hc : 2 ≤ c) :
    8 * log (c/2) / m ≤ Metric.diam (K a b m m c) ^ 2 := by
  have hl : 0 ≤ log (c/2) := log_nonneg (by linarith)
  obtain ⟨v, hv, hvn⟩ : ∃ v : E d, v ≠ 0 ∧ inner ℝ (a - b) v = 0 := by
    have hfr : 0 < Module.finrank ℝ (ℝ ∙ (a - b))ᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (a - b))
      have h2 : Module.finrank ℝ (ℝ ∙ (a - b)) ≤ 1 := (finrank_span_le_card ({a - b} : Set (E d))).trans (by simp)
      rw [finrank_euclideanSpace_fin] at h1; omega
    have : Nontrivial (ℝ ∙ (a - b))ᗮ := Module.finrank_pos_iff.mp hfr
    obtain ⟨v, hv⟩ := exists_ne (0 : (ℝ ∙ (a - b))ᗮ)
    exact ⟨v, fun h => hv (Subtype.ext h), Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2⟩
  set e := ‖v‖⁻¹ • v with he
  have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hei : inner ℝ (a - b) e = 0 := by rw [he, inner_smul_right, hvn, mul_zero]
  clear_value e
  have hdiam := diam_ge (R := √(2 * log (c/2) / m)) (upper (a := a) (b := b) (c := c) hm hm (by linarith)).1 hen (p := (1/2:ℝ) • (a + b)) ?_
  · calc 8 * log (c/2) / m = (2 * √(2 * log (c/2) / m))^2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hdiam 2
  · intro t ht0 ht
    have ht2 : t^2 < 2 * log (c/2) / m := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * log (c/2) / m)]; exact pow_lt_pow_left₀ ht ht0 two_ne_zero
    have key : ∀ (σ : ℝ), σ^2 = 1 → ∀ τ : ℝ, ‖(τ * t) • e + (σ/2) • (a - b)‖^2 = τ^2 * t^2 + ‖a - b‖^2/4 := by
      intro σ hσ τ
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm, hei, norm_smul, norm_smul, hen, mul_pow, mul_pow]
      simp only [Real.norm_eq_abs, sq_abs]; linear_combination ‖a-b‖^2/4 * hσ
    have hD := sq_nonneg ‖a - b‖
    constructor <;> apply mem_K hm (by linarith)
    · have := key (-1) (by norm_num) 1
      rw [show (1/2:ℝ) • (a + b) + t • e - a = (1 * t) • e + (-1/2:ℝ) • (a - b) by module, this]; linarith
    · have := key 1 (by norm_num) 1
      rw [show (1/2:ℝ) • (a + b) + t • e - b = (1 * t) • e + (1/2:ℝ) • (a - b) by module, this]; linarith
    · have := key (-1) (by norm_num) (-1)
      rw [show (1/2:ℝ) • (a + b) - t • e - a = (-1 * t) • e + (-1/2:ℝ) • (a - b) by module, this]; linarith
    · have := key 1 (by norm_num) (-1)
      rw [show (1/2:ℝ) • (a + b) - t • e - b = (-1 * t) • e + (1/2:ℝ) • (a - b) by module, this]; linarith

/-- every `d ≥ 1`: use the direction of `a - b` -/
lemma lower_one (hd : 1 ≤ d) {a b : E d} {m c : ℝ} (hm : 0 < m) (hc : 2 ≤ c) :
    2 * √(2 * log (c/2) / m) - ‖a - b‖ ≤ Metric.diam (K a b m m c) := by
  have hl : 0 ≤ log (c/2) := log_nonneg (by linarith)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨e, hen, hee⟩ : ∃ e : E d, ‖e‖ = 1 ∧ a - b = ‖a - b‖ • e := by
    by_cases h0 : a - b = 0
    · obtain ⟨e, he⟩ := exists_norm_eq (E d) zero_le_one
      exact ⟨e, he, by simp [h0]⟩
    · exact ⟨‖a-b‖⁻¹ • (a-b), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)],
        by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]⟩
  set D := ‖a - b‖ with hDdef
  have hD : 0 ≤ D := norm_nonneg _
  have := diam_ge (R := √(2 * log (c/2) / m) - D/2) (upper (a := a) (b := b) (c := c) hm hm (by linarith)).1 hen (p := (1/2:ℝ) • (a + b)) ?_
  · linarith
  · intro t ht0 ht
    have key : ∀ s : ℝ, |s| ≤ t + D/2 → ‖s • e‖^2 < D^2 + 2 * log (c/2) / m := by
      intro s hs
      rw [norm_smul, hen, mul_one, Real.norm_eq_abs]
      have h1 : |s| < √(2 * log (c/2) / m) := by linarith
      have h2 := pow_lt_pow_left₀ h1 (abs_nonneg s) two_ne_zero
      rw [Real.sq_sqrt (by positivity)] at h2; nlinarith
    constructor <;> apply mem_K hm (by linarith) <;> rw [← hDdef]
    · rw [show (1/2:ℝ) • (a + b) + t • e - a = t • e - (1/2:ℝ) • (a - b) by module, hee, smul_smul, ← sub_smul]
      exact key _ (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [show (1/2:ℝ) • (a + b) + t • e - b = t • e + (1/2:ℝ) • (a - b) by module, hee, smul_smul, ← add_smul]
      exact key _ (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [show (1/2:ℝ) • (a + b) - t • e - a = (-t) • e - (1/2:ℝ) • (a - b) by module, hee, smul_smul, ← sub_smul]
      exact key _ (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [show (1/2:ℝ) • (a + b) - t • e - b = (-t) • e + (1/2:ℝ) • (a - b) by module, hee, smul_smul, ← add_smul]
      exact key _ (abs_le.mpr ⟨by linarith, by linarith⟩)

/-! ### The probability model -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `Y_1, …, Y_n` iid `N(θ, I_d)`: all `n·d` coordinates are independent, the `k`-th coordinate of
each `Y_i` is `N(θ_k, 1)`. -/
structure IsSample (P : Measure Ω) (Y : Fin n → Ω → E d) (θ : E d) : Prop where
  meas : ∀ i k, Measurable fun ω => Y i ω k
  indep : iIndepFun (fun (p : Fin n × Fin d) ω => Y p.1 ω p.2) P
  law : ∀ i k, P.map (fun ω => Y i ω k) = gaussianReal (θ k) 1

/-- expected squared diameter (as an integral in `[0,∞]`) -/
noncomputable def ED (P : Measure Ω) (Y : Fin n → Ω → E d) (S : Finset (Fin n)) (α : ℝ) : ENNReal :=
  ∫⁻ ω, ENNReal.ofReal (Metric.diam (C (fun i => Y i ω) S α) ^ 2) ∂P

/-- `E‖Ȳ₀ - Ȳ₁‖² = d (1/n₀ + 1/n₁)` -/
lemma second_moment {Y : Fin n → Ω → E d} {θ : E d} (hY : IsSample P Y θ) {S : Finset (Fin n)}
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) :
    Integrable (fun ω => ‖mean (fun i => Y i ω) S - mean (fun i => Y i ω) Sᶜ‖^2) P ∧
    ∫ ω, ‖mean (fun i => Y i ω) S - mean (fun i => Y i ω) Sᶜ‖^2 ∂P = d * (1/#S + 1/#Sᶜ) := by
  have hc : (#S : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hS).ne'
  have hc' : (#Sᶜ : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hS').ne'
  let w : Fin n → ℝ := fun i => if i ∈ S then (#S : ℝ)⁻¹ else -(#Sᶜ : ℝ)⁻¹
  have hsplit : ∀ f : Fin n → ℝ, ∑ i, w i * f i = (#S : ℝ)⁻¹ * ∑ i ∈ S, f i - (#Sᶜ : ℝ)⁻¹ * ∑ i ∈ Sᶜ, f i := by
    intro f
    rw [← sum_add_sum_compl S, mul_sum, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · apply sum_congr rfl; intro i hi; simp [w, hi]
    · apply sum_congr rfl; intro i hi; simp [w, mem_compl.mp hi]
  have hcoord : ∀ ω k, (mean (fun i => Y i ω) S - mean (fun i => Y i ω) Sᶜ) k = ∑ i, w i * Y i ω k := by
    intro ω k; rw [hsplit]; simp [mean, PiLp.sub_apply, PiLp.smul_apply]
  have hnorm : ∀ ω, ‖mean (fun i => Y i ω) S - mean (fun i => Y i ω) Sᶜ‖^2 = ∑ k, (∑ i, w i * Y i ω k)^2 := by
    intro ω; rw [EuclideanSpace.norm_sq_eq]; apply sum_congr rfl; intro k _
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  have hL2 : ∀ i k, MemLp (fun ω => Y i ω k) 2 P := by
    intro i k
    have h := memLp_id_gaussianReal (μ := θ k) (v := 1) 2
    rw [← hY.law i k] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hY.meas i k).aemeasurable).mp h
  have hL2' : ∀ i k, MemLp (fun ω => w i * Y i ω k) 2 P := fun i k => (hL2 i k).const_mul (w i)
  have hsum : ∀ k, MemLp (fun ω => ∑ i, w i * Y i ω k) 2 P := fun k => memLp_finsetSum _ fun i _ => hL2' i k
  have hint : ∀ i k, ∫ ω, Y i ω k ∂P = θ k := by
    intro i k
    have := integral_map (μ := P) (hY.meas i k).aemeasurable (f := fun x : ℝ => x) (by fun_prop)
    rw [hY.law i k, integral_id_gaussianReal] at this; exact this.symm
  have hvar : ∀ i k, variance (fun ω => Y i ω k) P = 1 := by
    intro i k
    have := variance_map (X := fun x : ℝ => x) (Y := fun ω => Y i ω k) (μ := P) (by fun_prop) (hY.meas i k).aemeasurable
    rw [hY.law i k, variance_fun_id_gaussianReal] at this
    exact this.symm.trans NNReal.coe_one
  have hk : ∀ k, ∫ ω, (∑ i, w i * Y i ω k)^2 ∂P = 1/#S + 1/#Sᶜ := by
    intro k
    have h0 : ∫ ω, (∑ i, w i * Y i ω k) ∂P = 0 := by
      rw [integral_finsetSum _ fun i _ => (hL2' i k).integrable one_le_two]
      simp_rw [integral_const_mul, hint]
      rw [hsplit fun _ => θ k, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; field_simp; ring
    have hv := variance_of_integral_eq_zero (hsum k).aemeasurable h0
    have hv2 : variance (fun ω => ∑ i, w i * Y i ω k) P = ∑ i, variance (fun ω => w i * Y i ω k) P := by
      have := IndepFun.variance_sum (μ := P) (X := fun i ω => w i * Y i ω k) (s := univ) (fun i _ => hL2' i k) ?_
      · rw [← this]; congr 1; funext ω; simp
      · intro i _ j _ hij
        have h1 := hY.indep.indepFun (show ((i,k) : Fin n × Fin d) ≠ (j,k) by simpa using hij)
        exact h1.comp (measurable_const_mul (w i)) (measurable_const_mul (w j))
    rw [← hv, hv2]
    have : ∀ i, variance (fun ω => w i * Y i ω k) P = w i * w i := by
      intro i; rw [variance_const_mul, hvar]; ring
    simp_rw [this]
    rw [hsplit w, sum_congr rfl (g := fun _ => (#S : ℝ)⁻¹) (fun i hi => by simp [w, hi]),
      sum_congr rfl (s₁ := Sᶜ) (g := fun _ => -(#Sᶜ : ℝ)⁻¹) (fun i hi => by simp [w, mem_compl.mp hi]),
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    field_simp; ring
  constructor
  · simp_rw [hnorm]; exact integrable_finsetSum _ fun k _ => (hsum k).integrable_sq
  · simp_rw [hnorm]; rw [integral_finsetSum _ fun k _ => (hsum k).integrable_sq]
    simp_rw [hk]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma ED_upper {Y : Fin n → Ω → E d} {θ : E d} (hY : IsSample P Y θ) {S : Finset (Fin n)}
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    ED P Y S α ≤ ENNReal.ofReal (4 * d * (1/#S + 1/#Sᶜ) + 8 * log (2/α) / max (#S : ℝ) #Sᶜ) := by
  have hc : 0 < (#S : ℝ) := by exact_mod_cast card_pos.mpr hS
  have hc' : 0 < (#Sᶜ : ℝ) := by exact_mod_cast card_pos.mpr hS'
  have h2 : 1 ≤ 2/α := by rw [le_div_iff₀ h0]; linarith
  have hl := log_nonneg h2
  obtain ⟨i1, i2⟩ := second_moment hY hS hS'
  have hint : Integrable (fun ω => 4 * ‖mean (fun i => Y i ω) S - mean (fun i => Y i ω) Sᶜ‖^2 + 8 * log (2/α) / max (#S : ℝ) #Sᶜ) P :=
    (i1.const_mul 4).add (integrable_const _)
  calc ED P Y S α ≤ ∫⁻ ω, ENNReal.ofReal (4 * ‖mean (fun i => Y i ω) S - mean (fun i => Y i ω) Sᶜ‖^2 + 8 * log (2/α) / max (#S : ℝ) #Sᶜ) ∂P := by
        apply lintegral_mono; intro ω
        apply ENNReal.ofReal_le_ofReal
        rw [C_eq _ hS hS']; exact (upper hc hc' h2).2
    _ = ENNReal.ofReal (∫ ω, (4 * ‖mean (fun i => Y i ω) S - mean (fun i => Y i ω) Sᶜ‖^2 + 8 * log (2/α) / max (#S : ℝ) #Sᶜ) ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by positivity)]
    _ = _ := by
        rw [integral_add (i1.const_mul 4) (integrable_const _), integral_const_mul, i2]; simp [mul_assoc]

lemma ED_lower_two (hd : 2 ≤ d) (Y : Fin n → Ω → E d) {S : Finset (Fin n)} (hS : S.Nonempty) (he : #S = #Sᶜ)
    {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) : ENNReal.ofReal (8 * log (1/α) / #S) ≤ ED P Y S α := by
  have hc : 0 < (#S : ℝ) := by exact_mod_cast card_pos.mpr hS
  have hS' : Sᶜ.Nonempty := card_pos.mp (he ▸ card_pos.mpr hS)
  have h2 : 2 ≤ 2/α := by rw [le_div_iff₀ h0]; linarith
  calc ENNReal.ofReal (8 * log (1/α) / #S) = ∫⁻ _, ENNReal.ofReal (8 * log (1/α) / #S) ∂P := by simp
    _ ≤ _ := by
      apply lintegral_mono; intro ω
      apply ENNReal.ofReal_le_ofReal
      rw [C_eq _ hS hS', ← he]
      have := lower_two hd (a := mean (fun i => Y i ω) S) (b := mean (fun i => Y i ω) Sᶜ) hc h2
      rwa [show 2/α/2 = 1/α by ring] at this

lemma ED_lower_one (hd : 1 ≤ d) {Y : Fin n → Ω → E d} {θ : E d} (hY : IsSample P Y θ) {S : Finset (Fin n)}
    (hS : S.Nonempty) (he : #S = #Sᶜ) {α ε : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hε : 0 < ε) :
    ENNReal.ofReal ((1-ε) * (8 * log (1/α) / #S) - d * (1/#S + 1/#Sᶜ) / ε) ≤ ED P Y S α := by
  have hc : 0 < (#S : ℝ) := by exact_mod_cast card_pos.mpr hS
  have hS' : Sᶜ.Nonempty := card_pos.mp (he ▸ card_pos.mpr hS)
  have h2 : 2 ≤ 2/α := by rw [le_div_iff₀ h0]; linarith
  have hl : 0 ≤ log (1/α) := log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  obtain ⟨i1, i2⟩ := second_moment hY hS hS'
  let G : Ω → ℝ := fun ω => (1-ε) * (8 * log (1/α) / #S) - ‖mean (fun i => Y i ω) S - mean (fun i => Y i ω) Sᶜ‖^2 / ε
  have hG : Integrable G P := (integrable_const _).sub (i1.div_const ε)
  have hGi : ∫ ω, G ω ∂P = (1-ε) * (8 * log (1/α) / #S) - d * (1/#S + 1/#Sᶜ) / ε := by
    simp only [G]; rw [integral_sub (integrable_const _) (i1.div_const ε), integral_div, i2]; simp
  rw [← hGi]
  calc ENNReal.ofReal (∫ ω, G ω ∂P) ≤ ENNReal.ofReal (∫ ω, max (G ω) 0 ∂P) :=
        ENNReal.ofReal_le_ofReal (integral_mono hG hG.pos_part fun ω => le_max_left _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (max (G ω) 0) ∂P := by
        rw [ofReal_integral_eq_lintegral_ofReal hG.pos_part (ae_of_all _ fun ω => le_max_right _ _)]
    _ ≤ _ := by
      apply lintegral_mono; intro ω
      apply ENNReal.ofReal_le_ofReal
      apply max_le _ (sq_nonneg _)
      rw [C_eq _ hS hS', ← he]
      have := lower_one hd (a := mean (fun i => Y i ω) S) (b := mean (fun i => Y i ω) Sᶜ) hc h2
      rw [show 2/α/2 = 1/α by ring] at this
      simp only [G]
      set D := ‖mean (fun i => Y i ω) S - mean (fun i => Y i ω) Sᶜ‖
      have hdm := Metric.diam_nonneg (s := K (mean (fun i => Y i ω) S) (mean (fun i => Y i ω) Sᶜ) #S #S (2/α))
      set T := Metric.diam (K (mean (fun i => Y i ω) S) (mean (fun i => Y i ω) Sᶜ) #S #S (2/α))
      set ρ := √(2 * log (1/α) / #S) with hρ
      have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
      have hρ2 : ρ^2 = 2 * log (1/α) / #S := Real.sq_sqrt (by positivity)
      have hD : 0 ≤ D := norm_nonneg _
      have e1 : (1-ε) * (8 * log (1/α) / #S) = (1-ε)*(4*ρ^2) := by rw [hρ2]; ring
      have e2 : 4 * ρ * D ≤ ε * (4*ρ^2) + D^2/ε := by
        have : 0 ≤ (2*ε*ρ - D)^2/ε := by positivity
        have e : (2*ε*ρ - D)^2/ε = ε*(4*ρ^2) - 4*ρ*D + D^2/ε := by field_simp; ring
        linarith
      rw [e1]
      rcases le_total D (2*ρ) with h | h
      · have : (2*ρ - D)^2 ≤ T^2 := pow_le_pow_left₀ (by linarith) this 2
        nlinarith
      · nlinarith [sq_nonneg T]

/-- **Explicit condition, `d ≥ 2`** (condition (1) of the write-up): the split `S` beats the equal split `S₀`. -/
theorem beats_two (hd : 2 ≤ d) {Y : Fin n → Ω → E d} {θ : E d} (hY : IsSample P Y θ) {S S₀ : Finset (Fin n)}
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (hS₀ : S₀.Nonempty) (he : #S₀ = #S₀ᶜ) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (h : 4 * d * (1/#S + 1/#Sᶜ) + 8 * log (2/α) / max (#S : ℝ) #Sᶜ < 8 * log (1/α) / #S₀) :
    ED P Y S α < ED P Y S₀ α := by
  refine (ED_upper hY hS hS' h0 h1).trans_lt (lt_of_lt_of_le ?_ (ED_lower_two hd Y hS₀ he h0 h1))
  have h2 : 0 ≤ log (2/α) := log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr h

/-- **Main theorem.** For every `d ≥ 1`, every `n`, every unequal split `S` into two nonempty parts,
there is `α₀ > 0` such that for all `0 < α < α₀` the split `S` has strictly smaller expected squared
diameter than every equal split. -/
theorem equal_split_not_optimal (hd : 1 ≤ d) (S : Finset (Fin n)) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (hne : #S ≠ #Sᶜ) : ∃ α₀ > 0, ∀ α, 0 < α → α < α₀ →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Fin n → Ω → E d) (θ : E d),
      IsSample P Y θ → ∀ S₀ : Finset (Fin n), #S₀ = #S₀ᶜ → ED P Y S α < ED P Y S₀ α := by
  have hc : 0 < (#S : ℝ) := by exact_mod_cast card_pos.mpr hS
  have hc' : 0 < (#Sᶜ : ℝ) := by exact_mod_cast card_pos.mpr hS'
  have hn : (#S : ℝ) + #Sᶜ = n := by exact_mod_cast (card_add_card_compl S).trans (Fintype.card_fin n)
  set N := max (#S : ℝ) #Sᶜ with hN
  have hNn : (n:ℝ)/2 < N := by
    have : (#S : ℝ) ≠ #Sᶜ := by exact_mod_cast hne
    rcases lt_or_gt_of_ne this with h | h
    · rw [hN, max_eq_right h.le]; linarith
    · rw [hN, max_eq_left h.le]; linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hN0 : 0 < N := by linarith
  -- ε with (1-ε)·2/n > 1/N
  set ε := (1 - n/(2*N))/2 with hε
  have hr : n/(2*N) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hε0 : 0 < ε := by rw [hε]; linarith
  set A := (1-ε) * (16/n) - 8/N with hA
  have hA0 : 0 < A := by
    have : A = (16/n) * ((1-ε) - n/(2*N)) := by rw [hA]; field_simp; ring
    rw [this]; apply mul_pos (by positivity); rw [hε]; linarith
  set B := 4 * d * (1/#S + 1/#Sᶜ) + 8 * log 2 / N + d * (4/n) / ε with hB
  have hB0 : 0 < B := by
    have : 0 < log 2 := log_pos (by norm_num)
    have : (0:ℝ) < d := by exact_mod_cast hd
    positivity
  refine ⟨exp (-(B/A)), exp_pos _, ?_⟩
  intro α h0 hα Ω _ P _ Y θ hY S₀ he
  have h1 : α ≤ 1 := hα.le.trans (exp_le_one_iff.mpr (by have : 0 < B/A := by positivity
                                                         linarith))
  have hm : (#S₀ : ℝ) = n/2 := by
    have : (#S₀ : ℝ) + #S₀ᶜ = n := by exact_mod_cast (card_add_card_compl S₀).trans (Fintype.card_fin n)
    rw [← he] at this; linarith
  have hS₀ : S₀.Nonempty := by
    apply card_pos.mp; have : (0:ℝ) < #S₀ := by rw [hm]; linarith
    exact_mod_cast this
  refine (ED_upper hY hS hS' h0 h1).trans_lt (lt_of_lt_of_le ?_ (ED_lower_one hd hY hS₀ he h0 h1 hε0))
  have hlog : B/A < log (1/α) := by
    rw [one_div, log_inv]; have := (log_lt_iff_lt_exp h0).mpr hα; linarith
  rw [div_lt_iff₀ hA0] at hlog
  have h2 : log (2/α) = log 2 + log (1/α) := by rw [← log_mul (by norm_num) (by positivity)]; congr 1; ring
  have h3 : 0 ≤ log (2/α) := log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
  rw [← hN, ← he, hm, h2]
  have e1 : 8 * (log 2 + log (1/α)) / N = 8 * log 2 / N + log (1/α) * (8/N) := by ring
  have e2 : (1-ε) * (8 * log (1/α) / (n/2)) = log (1/α) * ((1-ε) * (16/n)) := by field_simp; ring
  have e3 : (d:ℝ) * (1/(n/2) + 1/(n/2)) / ε = d * (4/n) / ε := by congr 2; field_simp; norm_num
  rw [e1, e2, e3]
  rw [hA, hB] at hlog
  linarith

end CrossFit

#print axioms CrossFit.beats_two
#print axioms CrossFit.equal_split_not_optimal
