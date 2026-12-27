import Mathlib

open Finset Topology

namespace Invisible

/-- Coefficients of `∑ (-w)^m / ((p)_m (q)_m)`. -/
noncomputable def c (p q : ℝ) (m : ℕ) : ℝ := (-1) ^ m / ∏ i ∈ range m, ((p + i) * (q + i))

/-- The series `∑ (-w)^m / ((p)_m (q)_m)`; for `p = 1` this is `₀F₁(; q; -w)`. -/
noncomputable def G {𝕜 : Type*} [RCLike 𝕜] (p q : ℝ) (w : 𝕜) : 𝕜 := ∑' m, (c p q m : 𝕜) * w ^ m

lemma c_zero (p q : ℝ) : c p q 0 = 1 := by simp [c]

lemma c_succ (p q : ℝ) (m : ℕ) : c p q (m + 1) = -c p q m / ((p + m) * (q + m)) := by
  unfold c
  rw [prod_range_succ, pow_succ, div_mul_eq_div_div]
  ring

lemma c_succ' (p q : ℝ) (m : ℕ) : c p q (m + 1) = -c (p + 1) (q + 1) m / (p * q) := by
  unfold c
  rw [prod_range_succ', pow_succ, div_mul_eq_div_div]
  have : ∏ k ∈ range m, ((p + ((k + 1 : ℕ) : ℝ)) * (q + ((k + 1 : ℕ) : ℝ)))
      = ∏ i ∈ range m, ((p + 1 + i) * (q + 1 + i)) :=
    prod_congr rfl fun i _ => by push_cast; ring
  rw [this]
  simp only [Nat.cast_zero, add_zero]
  ring

lemma c_bound {p q δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) (hq : ∀ i : ℕ, δ ≤ |q + i|) (m : ℕ) :
    |c p q m| ≤ (1 / δ) ^ m / m.factorial := by
  induction m with
  | zero => simp [c_zero]
  | succ m ih =>
    rw [c_succ, abs_div, abs_neg, abs_mul]
    have h1 : (m + 1 : ℝ) ≤ |p + m| := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [abs_of_nonneg (by linarith)]; linarith
    have h2 := hq m
    have hm : (0 : ℝ) < m + 1 := by positivity
    calc |c p q m| / (|p + m| * |q + m|) ≤ ((1 / δ) ^ m / m.factorial) / ((m + 1) * δ) := by
          gcongr
      _ = _ := by
          rw [Nat.factorial_succ, pow_succ]; push_cast
          field_simp

lemma summable_bound (r : ℝ) : Summable fun m : ℕ => r ^ m / m.factorial :=
  Real.summable_pow_div_factorial r

lemma norm_term {𝕜 : Type*} [RCLike 𝕜] {p q δ R : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ)
    (hq : ∀ i : ℕ, δ ≤ |q + i|) {w : 𝕜} (hw : ‖w‖ ≤ R) (m : ℕ) :
    ‖(c p q m : 𝕜) * w ^ m‖ ≤ (R / δ) ^ m / m.factorial := by
  rw [norm_mul, norm_pow, RCLike.norm_ofReal]
  have hR : 0 ≤ R := (norm_nonneg w).trans hw
  calc |c p q m| * ‖w‖ ^ m ≤ (1 / δ) ^ m / m.factorial * R ^ m := by
        gcongr; exact c_bound hp hδ hq m
    _ = _ := by rw [div_pow, div_pow]; ring

lemma summable_G {𝕜 : Type*} [RCLike 𝕜] {p q δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ)
    (hq : ∀ i : ℕ, δ ≤ |q + i|) (w : 𝕜) : Summable fun m => (c p q m : 𝕜) * w ^ m :=
  Summable.of_norm_bounded (summable_bound (‖w‖ / δ)) (norm_term hp hδ hq le_rfl)

/-- The recursion used for the numerical bounds. -/
lemma G_rec {𝕜 : Type*} [RCLike 𝕜] {p q δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ)
    (hq : ∀ i : ℕ, δ ≤ |q + i|) (w : 𝕜) :
    G p q w = 1 - w / ((p * q : ℝ) : 𝕜) * G (p + 1) (q + 1) w := by
  unfold G
  rw [(summable_G hp hδ hq w).tsum_eq_zero_add, ← tsum_mul_left, sub_eq_add_neg, ← tsum_neg]
  congr 1
  · simp [c_zero]
  · refine tsum_congr fun m => ?_
    rw [c_succ']; push_cast; ring

lemma shift {q δ : ℝ} (hq : ∀ i : ℕ, δ ≤ |q + i|) : ∀ i : ℕ, δ ≤ |q + 1 + i| := fun i => by
  have := hq (i + 1); push_cast at this; rwa [show q + 1 + (i : ℝ) = q + (i + 1) by ring]

lemma ne0 {q δ : ℝ} (hδ : 0 < δ) (hq : ∀ i : ℕ, δ ≤ |q + i|) (i : ℕ) : q + i ≠ 0 := fun h => by
  have := hq i; rw [h, abs_zero] at this; linarith

/-- `(q+1)_m = (q)_m (q+m)/q`. -/
lemma c_q {q δ : ℝ} (hδ : 0 < δ) (hq : ∀ i : ℕ, δ ≤ |q + i|) (m : ℕ) :
    c 1 (q + 1) m = c 1 q m * q / (q + m) := by
  induction m with
  | zero => have := ne0 hδ hq 0; simp at this; simp [c_zero, this]
  | succ m ih =>
    have h1 := ne0 hδ hq m
    have h2 := ne0 hδ hq (m + 1)
    have h3 : (1 + m : ℝ) ≠ 0 := by positivity
    have h4 : q + 1 + m ≠ 0 := by push_cast at h2; intro h; apply h2; linarith
    push_cast at h2
    rw [c_succ, c_succ, ih]; push_cast
    field_simp
    ring

lemma c_deriv {q δ : ℝ} (hδ : 0 < δ) (hq : ∀ i : ℕ, δ ≤ |q + i|) (m : ℕ) :
    c 1 q (m + 1) * (m + 1) = -(1 / q) * c 1 (q + 1) m := by
  have h0 := ne0 hδ hq 0; simp at h0
  have h1 := ne0 hδ hq m
  have h3 : (1 + m : ℝ) ≠ 0 := by positivity
  rw [c_q hδ hq, c_succ]
  field_simp
  ring

/-- Derivative of the series. -/
lemma hasDerivAt_G {𝕜 : Type*} [RCLike 𝕜] {q δ : ℝ} (hδ : 0 < δ)
    (hq : ∀ i : ℕ, δ ≤ |q + i|) (w : 𝕜) :
    HasDerivAt (fun w : 𝕜 => G 1 q w) (-(((1 / q : ℝ)) : 𝕜) * G 1 (q + 1) w) w := by
  set R := ‖w‖ + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hw : w ∈ Metric.ball (0 : 𝕜) R := by simp [hR]
  set g' : ℕ → 𝕜 → 𝕜 := fun m y => (c 1 q m : 𝕜) * (m * y ^ (m - 1)) with hg'
  have hg'succ : ∀ m y, g' (m + 1) y = -(((1 / q : ℝ)) : 𝕜) * ((c 1 (q + 1) m : 𝕜) * y ^ m) := by
    intro m y
    have := c_deriv hδ hq m
    have h2 : (c 1 q (m + 1) : 𝕜) * (m + 1) = -(((1 / q : ℝ)) : 𝕜) * (c 1 (q + 1) m : 𝕜) := by
      exact_mod_cast congrArg (fun x : ℝ => (x : 𝕜)) this
    simp only [hg', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, h2, mul_assoc]
  have hsum : Summable fun m : ℕ => if m = 0 then (0 : ℝ) else
      |1 / q| * ((R / δ) ^ (m - 1) / (m - 1).factorial) := by
    rw [← summable_nat_add_iff 1]
    simpa using (summable_bound (R / δ)).mul_left |1 / q|
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun m (y : 𝕜) => (c 1 q m : 𝕜) * y ^ m)
    (g' := g') (t := Metric.ball (0 : 𝕜) R) (y₀ := w) (y := w) hsum Metric.isOpen_ball
    (Metric.isPreconnected_ball) (fun m y _ => (hasDerivAt_pow m y).const_mul _) ?_ hw
    (summable_G le_rfl hδ hq w) hw
  · convert key using 1
    · rfl
    have hs : Summable fun m => g' m w := by
      rw [← summable_nat_add_iff 1]
      simp only [hg'succ]
      exact (summable_G le_rfl hδ (shift hq) w).mul_left _
    have e : ∑' m, g' m w = -(((1 / q : ℝ)) : 𝕜) * G 1 (q + 1) w := by
     rw [hs.tsum_eq_zero_add]
     simp only [hg'succ, tsum_mul_left]
     simp [hg', G]
    exact e.symm
  · intro m y hy
    rcases m with _ | m
    · simp [hg']
    · rw [hg'succ]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, norm_mul, norm_neg,
        RCLike.norm_ofReal]
      have := norm_term (𝕜 := 𝕜) le_rfl hδ (shift hq) (w := y) (R := R)
        (by simpa using (Metric.mem_ball.1 hy).le) m
      rw [norm_mul, RCLike.norm_ofReal] at this
      gcongr

/-- The differential equation of the series, as a three-term relation. -/
lemma G_ode {𝕜 : Type*} [RCLike 𝕜] {q δ : ℝ} (hδ : 0 < δ)
    (hq : ∀ i : ℕ, δ ≤ |q + i|) (w : 𝕜) :
    G 1 q w = G 1 (q + 1) w - w * ((1 / (q * (q + 1)) : ℝ) : 𝕜) * G 1 (q + 1 + 1) w := by
  have s0 := summable_G (𝕜 := 𝕜) le_rfl hδ hq w
  have s1 := summable_G (𝕜 := 𝕜) le_rfl hδ (shift hq) w
  unfold G
  rw [s0.tsum_eq_zero_add, s1.tsum_eq_zero_add, ← tsum_mul_left, add_sub_assoc,
    ← Summable.tsum_sub ((summable_nat_add_iff 1).2 s1)
      ((summable_G le_rfl hδ (shift (shift hq)) w).mul_left _)]
  refine congrArg₂ (· + ·) (by simp [c_zero]) ?_
  · refine tsum_congr fun m => ?_
    have h : c 1 q (m + 1) = c 1 (q + 1) (m + 1) - 1 / (q * (q + 1)) * c 1 (q + 1 + 1) m := by
      have h0 := ne0 hδ hq 0; simp at h0
      have h01 := ne0 hδ hq 1; simp at h01
      have h1 := ne0 hδ hq m
      have h2 := ne0 hδ hq (m + 1)
      have h4 : q + 1 + m ≠ 0 := by push_cast at h2; intro h; apply h2; linarith
      have h3 : (1 + m : ℝ) ≠ 0 := by positivity
      rw [c_q hδ (shift hq), c_succ 1 q, c_succ 1 (q + 1), c_q hδ hq]
      field_simp
      ring
    rw [h]; push_cast; ring

lemma pos_abs {q δ : ℝ} (h : δ ≤ q) : ∀ i : ℕ, δ ≤ |q + i| := fun i =>
  (h.trans (by linarith [Nat.cast_nonneg (α := ℝ) i])).trans (le_abs_self _)

/-! ### Verified numerical bounds -/

def ivl : ℕ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ × ℚ
  | 0, _, _, _, _, _ => (9 / 10, 11 / 10)
  | n + 1, p, q0, q1, t0, t1 =>
    let r := ivl n (p + 1) (q0 + 1) (q1 + 1) t0 t1
    (1 - max (t0 / (p * q1) * r.2) (t1 / (p * q0) * r.2),
     1 - min (t0 / (p * q1) * r.1) (t1 / (p * q0) * r.1))

lemma tail {p q t : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (ht : 0 ≤ t) (h : 11 * t ≤ p * q) :
    9 / 10 ≤ G p q t ∧ G p q t ≤ 11 / 10 := by
  have hb : ∀ m : ℕ, |c p q m * t ^ m| ≤ (1 / 11) ^ m := by
    intro m
    induction m with
    | zero => simp [c_zero]
    | succ m ih =>
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hpq : 0 < (p + m) * (q + m) := by positivity
      have h1 : t / ((p + m) * (q + m)) ≤ 1 / 11 := by
        rw [div_le_iff₀ hpq]
        nlinarith [mul_nonneg hm hq.le, mul_nonneg hm hm, mul_nonneg hm (by linarith : 0 ≤ p)]
      rw [c_succ, show -c p q m / ((p + m) * (q + m)) * t ^ (m + 1)
        = -(c p q m * t ^ m * (t / ((p + m) * (q + m)))) by ring, abs_neg, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ t / ((p + m) * (q + m))), pow_succ]
      gcongr
  have hs := summable_G (𝕜 := ℝ) hp hq (pos_abs le_rfl) t
  have hg : HasSum (fun m : ℕ => (1 / 11 : ℝ) ^ (m + 1)) (1 / 10) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 11 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 11 : ℝ)
    convert this using 1
    · ext m; ring
    · norm_num
  have h1 : |∑' m, c p q (m + 1) * t ^ (m + 1)| ≤ 1 / 10 := by
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hg fun m => hb (m + 1)
  have h2 : G p q t = 1 + ∑' m, c p q (m + 1) * t ^ (m + 1) := by
    unfold G; rw [hs.tsum_eq_zero_add]; simp [c_zero]
  rw [h2]
  constructor <;> linarith [abs_le.1 h1]

lemma step {r0 r1 r l u h : ℝ} (h0 : r0 ≤ r) (h1 : r ≤ r1) (hr : 0 ≤ r) (hl : l ≤ h) (hu : h ≤ u) :
    1 - max (r0 * u) (r1 * u) ≤ 1 - r * h ∧ 1 - r * h ≤ 1 - min (r0 * l) (r1 * l) := by
  constructor
  · have : r * h ≤ max (r0 * u) (r1 * u) := by
      refine (mul_le_mul_of_nonneg_left hu hr).trans ?_
      rcases le_total 0 u with hu0 | hu0
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_right h1 hu0)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_right h0 hu0)
    linarith
  · have : min (r0 * l) (r1 * l) ≤ r * h := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hr)
      rcases le_total 0 l with hl0 | hl0
      · exact min_le_of_left_le (mul_le_mul_of_nonneg_right h0 hl0)
      · exact min_le_of_right_le (mul_le_mul_of_nonpos_right h1 hl0)
    linarith

lemma ivl_sound (n : ℕ) : ∀ (p q0 q1 t0 t1 : ℚ) (q t : ℝ), 1 ≤ p → 0 < q0 → (q0 : ℝ) ≤ q → q ≤ q1 →
    0 ≤ t0 → (t0 : ℝ) ≤ t → t ≤ t1 → 11 * t1 ≤ (p + n) * (q0 + n) →
    ((ivl n p q0 q1 t0 t1).1 : ℝ) ≤ G (p : ℝ) q t ∧ G (p : ℝ) q t ≤ ((ivl n p q0 q1 t0 t1).2 : ℝ) := by
  induction n with
  | zero =>
    intro p q0 q1 t0 t1 q t hp hq0 h1 h2 ht0 h3 h4 h5
    have hq0' : (0 : ℝ) < q0 := by exact_mod_cast hq0
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have ht0' : (0 : ℝ) ≤ t0 := by exact_mod_cast ht0
    have h5' : 11 * (t1 : ℝ) ≤ p * q0 := by
      have : (11 : ℚ) * t1 ≤ p * q0 := by simpa using h5
      exact_mod_cast this
    have := tail hp' (hq0'.trans_le h1) (ht0'.trans h3) (by nlinarith)
    simpa [ivl] using this
  | succ n ih =>
    intro p q0 q1 t0 t1 q t hp hq0 h1 h2 ht0 h3 h4 h5
    have hq0' : (0 : ℝ) < q0 := by exact_mod_cast hq0
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have ht0' : (0 : ℝ) ≤ t0 := by exact_mod_cast ht0
    have hq : 0 < q := hq0'.trans_le h1
    have ht : 0 ≤ t := ht0'.trans h3
    have := ih (p + 1) (q0 + 1) (q1 + 1) t0 t1 (q + 1) t (by linarith) (by linarith)
      (by push_cast; linarith) (by push_cast; linarith) ht0 h3 h4
      (by push_cast at h5 ⊢; linarith)
    have hrec := G_rec (𝕜 := ℝ) hp' hq (pos_abs le_rfl) t
    simp only [RCLike.ofReal_real_eq_id, id] at hrec
    rw [hrec]
    have hp0 : (0 : ℝ) < p := by linarith
    have e0 : (t0 : ℝ) / (p * q1) ≤ t / (p * q) := by
      apply div_le_div₀ ht h3 (by positivity); gcongr
    have e1 : t / (p * q) ≤ (t1 : ℝ) / (p * q0) := by
      apply div_le_div₀ (ht.trans h4) h4 (by positivity); gcongr
    push_cast at this
    have := step e0 e1 (by positivity) this.1 this.2
    simp only [ivl]
    push_cast
    exact this

/-- `L ≤ ₀F₁(; q; -t) ≤ U` on a rational box, by rational arithmetic. -/
lemma box (q0 q1 t0 t1 L U : ℚ) (h : 0 < q0 ∧ 0 ≤ t0 ∧ 11 * t1 ≤ (1 + (10 : ℕ)) * (q0 + (10 : ℕ)) ∧
      L ≤ (ivl 10 1 q0 q1 t0 t1).1 ∧ (ivl 10 1 q0 q1 t0 t1).2 ≤ U) {q t : ℝ}
    (h1 : (q0 : ℝ) ≤ q) (h2 : q ≤ q1) (h3 : (t0 : ℝ) ≤ t) (h4 : t ≤ t1) :
    (L : ℝ) ≤ G 1 q t ∧ G 1 q t ≤ (U : ℝ) := by
  have := ivl_sound 10 1 q0 q1 t0 t1 q t le_rfl h.1 h1 h2 h.2.1 h3 h4 h.2.2.1
  rw [Rat.cast_one] at this
  exact ⟨le_trans (by exact_mod_cast h.2.2.2.1) this.1, this.2.trans (by exact_mod_cast h.2.2.2.2)⟩


lemma n1 {q : ℝ} (h1 : 3.13 ≤ q) (h2 : q ≤ 3.14) : 0 < G 1 q (6.9 : ℝ) := by
  have := (box 3.13 3.14 6.9 6.9 0.001 1 (by decide +kernel) (q := q) (t := 6.9)
    (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by norm_num)).1
  exact lt_of_lt_of_le (by norm_num) this
lemma n2 {q : ℝ} (h1 : 3.13 ≤ q) (h2 : q ≤ 3.14) : G 1 q (7.2 : ℝ) < 0 := by
  have := (box 3.13 3.14 7.2 7.2 (-1) (-0.001) (by decide +kernel) (q := q) (t := 7.2)
    (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by norm_num)).2
  exact lt_of_le_of_lt this (by norm_num)
lemma n3 {q t : ℝ} (h1 : 4.13 ≤ q) (h2 : q ≤ 4.14) (h3 : 6.9 ≤ t) (h4 : t ≤ 7.2) :
    0 < G 1 q t := by
  have := (box 4.13 4.14 6.9 7.2 0.01 1 (by decide +kernel) (q := q) (t := t)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith)).1
  exact lt_of_lt_of_le (by norm_num) this
lemma n4 : 0 < G 1 3.13 (7.022 : ℝ) := by
  have := (box 3.13 3.13 7.022 7.022 0.00001 1 (by decide +kernel) (q := 3.13) (t := 7.022)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  exact lt_of_lt_of_le (by norm_num) this
lemma n5 : G 1 3.13 (7.023 : ℝ) < 0 := by
  have := (box 3.13 3.13 7.023 7.023 (-1) (-0.000001) (by decide +kernel) (q := 3.13) (t := 7.023)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  exact lt_of_le_of_lt this (by norm_num)
lemma n6 : 0 < G 1 3.14 (7.056 : ℝ) := by
  have := (box 3.14 3.14 7.056 7.056 0.000001 1 (by decide +kernel) (q := 3.14) (t := 7.056)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  exact lt_of_lt_of_le (by norm_num) this
lemma n7 : G 1 3.14 (7.057 : ℝ) < 0 := by
  have := (box 3.14 3.14 7.057 7.057 (-1) (-0.000001) (by decide +kernel) (q := 3.14) (t := 7.057)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  exact lt_of_le_of_lt this (by norm_num)
lemma n8 {t : ℝ} (h3 : 7.022 ≤ t) (h4 : t ≤ 7.023) : G 1 0.87 t < 0 := by
  have := (box 0.87 0.87 7.022 7.023 (-1) (-0.001) (by decide +kernel) (q := 0.87) (t := t)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)).2
  exact lt_of_le_of_lt this (by norm_num)
lemma n9 {t : ℝ} (h3 : 7.056 ≤ t) (h4 : t ≤ 7.057) : 0 < G 1 0.86 t := by
  have := (box 0.86 0.86 7.056 7.057 0.001 1 (by decide +kernel) (q := 0.86) (t := t)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)).1
  exact lt_of_lt_of_le (by norm_num) this
lemma n10 {q t : ℝ} (h1 : 1.86 ≤ q) (h2 : q ≤ 1.87) (h3 : 6.9 ≤ t) (h4 : t ≤ 7.2) :
    G 1 q t < 0 := by
  rcases le_total t 7 with h | h
  · have := (box 1.86 1.87 6.9 7 (-1) (-0.001) (by decide +kernel) (q := q) (t := t)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith)).2
    exact lt_of_le_of_lt this (by norm_num)
  rcases le_total t 7.1 with h' | h'
  · have := (box 1.86 1.87 7 7.1 (-1) (-0.001) (by decide +kernel) (q := q) (t := t)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith)).2
    exact lt_of_le_of_lt this (by norm_num)
  · have := (box 1.86 1.87 7.1 7.2 (-1) (-0.001) (by decide +kernel) (q := q) (t := t)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith)).2
    exact lt_of_le_of_lt this (by norm_num)

/-! ### The common zero -/

lemma continuousOn_c {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ContinuousOn (fun b : ℝ => c 1 b m) {b | δ ≤ b} := by
  unfold c
  have hc : Continuous fun b : ℝ => ∏ i ∈ range m, (((1 : ℝ) + i) * (b + i)) :=
    continuous_finsetProd _ fun i _ => by fun_prop
  refine ContinuousOn.div continuousOn_const hc.continuousOn fun b hb => ?_
  show (∏ i ∈ range m, (((1 : ℝ) + i) * (b + i))) ≠ 0
  refine prod_ne_zero_iff.2 fun i _ => ?_
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : δ ≤ b := hb
  have : 0 < (1 + (i : ℝ)) * (b + i) := by apply mul_pos <;> linarith
  exact this.ne'

lemma continuousOn_G {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun x : ℝ × ℝ => G 1 x.1 x.2) {x | δ ≤ x.1 ∧ |x.2| ≤ 8} := by
  have hf : ∀ m : ℕ, ContinuousOn (fun x : ℝ × ℝ => c 1 x.1 m * x.2 ^ m)
      {x | δ ≤ x.1 ∧ |x.2| ≤ 8} := fun m =>
    ((continuousOn_c hδ m).comp (s := {x : ℝ × ℝ | δ ≤ x.1 ∧ |x.2| ≤ 8}) continuousOn_fst
      (fun _ hx => And.left hx)).mul (continuousOn_snd.pow m)
  have hb : ∀ (m : ℕ) (x : ℝ × ℝ), x ∈ {x : ℝ × ℝ | δ ≤ x.1 ∧ |x.2| ≤ 8} →
      ‖c 1 x.1 m * x.2 ^ m‖ ≤ (8 / δ) ^ m / m.factorial := fun m x hx =>
    norm_term (𝕜 := ℝ) (R := 8) le_rfl hδ (pos_abs hx.1) (w := x.2) hx.2 m
  exact continuousOn_tsum hf (summable_bound _) hb

lemma strictAnti {q : ℝ} (h1 : 3.13 ≤ q) (h2 : q ≤ 3.14) :
    StrictAntiOn (fun t : ℝ => G 1 q t) (Set.Icc 6.9 7.2) := by
  have hq : ∀ i : ℕ, (1 : ℝ) ≤ |q + i| := pos_abs (by linarith)
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t _ => (hasDerivAt_G one_pos hq t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_G one_pos hq t).deriv]
  have := n3 (q := q + 1) (t := t) (by linarith) (by linarith) ht.1.le ht.2.le
  have h0 : 0 < 1 / q := by apply one_div_pos.2; linarith
  simp only [RCLike.ofReal_real_eq_id, id]
  nlinarith [mul_pos h0 this]

/-- There are `γ ∈ [1.13, 1.14]` and `t ∈ [6.9, 7.2]` with both series zero. -/
theorem exists_common :
    ∃ γ t : ℝ, 1.13 ≤ γ ∧ γ ≤ 1.14 ∧ 6.9 ≤ t ∧ t ≤ 7.2 ∧ G 1 (2 + γ) t = 0 ∧ G 1 (2 - γ) t = 0 := by
  have cont : ∀ q : ℝ, 3.13 ≤ q → Continuous fun t : ℝ => G 1 q t := fun q hq =>
    continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_G one_pos (pos_abs (by linarith : (1 : ℝ) ≤ q)) t).continuousAt
  have ex : ∀ γ : Set.Icc (1.13 : ℝ) 1.14, ∃ t : Set.Icc (6.9 : ℝ) 7.2, G 1 (2 + γ.1) t.1 = 0 := by
    rintro ⟨γ, h1, h2⟩
    have := intermediate_value_Icc' (show (6.9 : ℝ) ≤ 7.2 by norm_num)
      (cont (2 + γ) (by linarith)).continuousOn
    obtain ⟨t, ht, h⟩ := this ⟨(n2 (by linarith) (by linarith)).le,
      (n1 (by linarith) (by linarith)).le⟩
    exact ⟨⟨t, ht⟩, h⟩
  choose f hf using ex
  have uniq : ∀ γ : Set.Icc (1.13 : ℝ) 1.14, ∀ t : Set.Icc (6.9 : ℝ) 7.2,
      G 1 (2 + γ.1) t.1 = 0 → t = f γ := fun γ t h =>
    Subtype.ext ((strictAnti (q := 2 + γ.1) (by have := γ.2.1; norm_num at this ⊢; linarith)
      (by have := γ.2.2; norm_num at this ⊢; linarith)).injOn t.2 (f γ).2 (h.trans (hf γ).symm))
  have hfc : Continuous f := by
    apply continuous_of_isClosed_graph
    have : f.graph
        = (fun p => G 1 (2 + p.1.1) p.2.1) ⁻¹' {(0 : ℝ)} := by
      ext p
      simp only [Function.graph, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => h ▸ hf p.1, fun h => (uniq _ _ h).symm⟩
    have hc : Continuous fun p : Set.Icc (1.13 : ℝ) 1.14 × Set.Icc (6.9 : ℝ) 7.2 =>
        G 1 (2 + p.1.1) p.2.1 :=
      (continuousOn_G one_pos).comp_continuous (f := fun p : Set.Icc (1.13 : ℝ) 1.14 ×
        Set.Icc (6.9 : ℝ) 7.2 => ((2 + p.1.1, p.2.1) : ℝ × ℝ)) (by fun_prop) fun p =>
        ⟨by linarith [p.1.2.1], by rw [abs_le]; constructor <;> linarith [p.2.2.1, p.2.2.2]⟩
    exact this ▸ isClosed_singleton.preimage hc
  have hgc : Continuous fun γ : Set.Icc (1.13 : ℝ) 1.14 => G 1 (2 - γ.1) (f γ).1 :=
    (continuousOn_G (δ := 1 / 2) (by norm_num)).comp_continuous
      (f := fun γ : Set.Icc (1.13 : ℝ) 1.14 => ((2 - γ.1, (f γ).1) : ℝ × ℝ)) (by fun_prop) fun γ =>
        ⟨by linarith [γ.2.2], by
          rw [abs_le]; constructor <;> linarith [(f γ).2.1, (f γ).2.2]⟩
  let a : Set.Icc (1.13 : ℝ) 1.14 := ⟨1.13, by norm_num, by norm_num⟩
  let b : Set.Icc (1.13 : ℝ) 1.14 := ⟨1.14, by norm_num, by norm_num⟩
  -- bracketing the zero at the two ends
  have br : ∀ (q s : ℝ) (t : Set.Icc (6.9 : ℝ) 7.2), 3.13 ≤ q → q ≤ 3.14 → 6.9 ≤ s → s ≤ 7.2 →
      G 1 q t.1 = 0 → (0 < G 1 q s → s ≤ t.1) ∧ (G 1 q s < 0 → t.1 ≤ s) := by
    intro q s t h1 h2 h3 h4 h
    have m := (strictAnti h1 h2).antitoneOn
    constructor
    · intro hs; by_contra hlt; push Not at hlt
      have := m t.2 ⟨h3, h4⟩ hlt.le
      simp only [h] at this; linarith
    · intro hs; by_contra hlt; push Not at hlt
      have := m ⟨h3, h4⟩ t.2 hlt.le
      simp only [h] at this; linarith
  have ha := hf a
  have hb := hf b
  have ea : (2 : ℝ) + a.1 = 3.13 := by simp only [a]; norm_num
  have eb : (2 : ℝ) + b.1 = 3.14 := by simp only [b]; norm_num
  rw [ea] at ha
  rw [eb] at hb
  have ga : G 1 (2 - a.1) (f a).1 < 0 := by
    rw [show (2 : ℝ) - a.1 = 0.87 by simp only [a]; norm_num]
    exact n8 ((br 3.13 7.022 _ le_rfl (by norm_num) (by norm_num) (by norm_num) ha).1 n4)
      ((br 3.13 7.023 _ le_rfl (by norm_num) (by norm_num) (by norm_num) ha).2 n5)
  have gb : 0 < G 1 (2 - b.1) (f b).1 := by
    rw [show (2 : ℝ) - b.1 = 0.86 by simp only [b]; norm_num]
    exact n9 ((br 3.14 7.056 _ (by norm_num) le_rfl (by norm_num) (by norm_num) hb).1 n6)
      ((br 3.14 7.057 _ (by norm_num) le_rfl (by norm_num) (by norm_num) hb).2 n7)
  have : PreconnectedSpace (Set.Icc (1.13 : ℝ) 1.14) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  obtain ⟨γ, hγ⟩ := mem_range_of_exists_le_of_exists_ge hgc ⟨a, ga.le⟩ ⟨b, gb.le⟩
  exact ⟨γ.1, (f γ).1, γ.2.1, γ.2.2, (f γ).2.1, (f γ).2.2, hf γ, hγ⟩


/-! ### Bessel functions -/

/-- The Bessel function `J_ν(x)` for real `ν` and `x > 0`. -/
noncomputable def besselJ (ν x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1) ^ m / (m.factorial * Real.Gamma (m + ν + 1)) * (x / 2) ^ (2 * (m : ℝ) + ν)

lemma c_gamma {q : ℝ} (hq : 0 < q) (m : ℕ) :
    c 1 q m = (-1) ^ m * Real.Gamma q / (m.factorial * Real.Gamma (m + q)) := by
  induction m with
  | zero => simp [c_zero, (Real.Gamma_pos_of_pos hq).ne']
  | succ m ih =>
    have h1 : (0 : ℝ) < m + q := by positivity
    have h2 := (Real.Gamma_pos_of_pos h1).ne'
    rw [c_succ, ih, Nat.factorial_succ, show ((m + 1 : ℕ) : ℝ) + q = (m + q) + 1 by push_cast; ring,
      Real.Gamma_add_one h1.ne', pow_succ]
    push_cast
    field_simp
    ring

lemma besselJ_eq {ν x : ℝ} (hν : 0 < ν + 1) (hx : 0 < x) :
    besselJ ν x = (x / 2) ^ ν / Real.Gamma (ν + 1) * G 1 (ν + 1) (x ^ 2 / 4) := by
  unfold besselJ G
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have h0 := (Real.Gamma_pos_of_pos hν).ne'
  have hx2 : 0 < x / 2 := by positivity
  rw [c_gamma hν, Real.rpow_add hx2, show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul, show (x / 2) ^ 2 = x ^ 2 / 4 by ring, add_assoc]
  simp only [RCLike.ofReal_real_eq_id, id]
  field_simp

/-- **Conjecture 1 of Mostafazadeh (arXiv:1605.06292) is false**: for some `ν > 0`, the functions
`J_{ν+1}` and `J_{1-ν}` have a common positive zero. -/
theorem conjecture1_false :
    ∃ ν x : ℝ, 1 < ν ∧ ν < 2 ∧ 0 < x ∧ besselJ (ν + 1) x = 0 ∧ besselJ (1 - ν) x = 0 := by
  obtain ⟨γ, t, h1, h2, h3, h4, h5, h6⟩ := exists_common
  have ht : 0 < t := by linarith
  have e : (2 * √t) ^ 2 / 4 = t := by rw [mul_pow, Real.sq_sqrt ht.le]; ring
  refine ⟨γ, 2 * √t, by linarith, by linarith, by positivity, ?_, ?_⟩
  · rw [besselJ_eq (by linarith) (by positivity), e, show γ + 1 + 1 = 2 + γ by ring, h5, mul_zero]
  · rw [besselJ_eq (by linarith) (by positivity), e, show 1 - γ + 1 = 2 - γ by ring, h6, mul_zero]

/-! ### Scattering -/

/-- The potential `z e^{-2 i k₀ x}` on `[0, L]`, and `0` elsewhere. -/
noncomputable def potential (z k₀ L x : ℝ) : ℂ :=
  if 0 ≤ x ∧ x ≤ L then z * Complex.exp (-2 * Complex.I * k₀ * x) else 0

/-- `ψ` is a solution of `-ψ'' + v ψ = k² ψ` on the line: continuously differentiable, and twice
differentiable away from the two ends `0`, `L` of the layer. -/
def IsWave (v : ℝ → ℂ) (k L : ℝ) (ψ : ℝ → ℂ) : Prop :=
  ∃ φ : ℝ → ℂ, (∀ x, HasDerivAt ψ (φ x) x) ∧ Continuous φ ∧
    ∀ x, x ≠ 0 → x ≠ L → HasDerivAt φ ((v x - k ^ 2) * ψ x) x

/-- A potential supported in `[0, L]` is invisible from both sides at wavenumber `k`: the waves
`e^{ikx}` and `e^{-ikx}` cross it with no reflection and with no change of the wave outside. -/
def BidirectionallyInvisible (v : ℝ → ℂ) (k L : ℝ) : Prop :=
  (∃ ψ, IsWave v k L ψ ∧ ∀ x, x < 0 ∨ L < x → ψ x = Complex.exp (Complex.I * k * x)) ∧
  (∃ ψ, IsWave v k L ψ ∧ ∀ x, x < 0 ∨ L < x → ψ x = Complex.exp (-(Complex.I * k * x)))

lemma glue {f g f' g' : ℝ → ℂ} {a : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h : f a = g a) (h' : f' a = g' a) (x : ℝ) :
    HasDerivAt (fun x => if x ≤ a then f x else g x) (if x ≤ a then f' x else g' x) x := by
  rcases lt_trichotomy x a with hx | hx | hx
  · rw [ite_eq_left hx.le]
    refine (hf x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [ite_eq_left (le_of_lt hy)]
  · subst hx
    rw [ite_eq_left le_rfl]
    have h1 : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) (f' x) (Set.Iic x) x :=
      (hf x).hasDerivWithinAt.congr (fun y hy => ite_eq_left hy) (ite_eq_left le_rfl)
    have h2 : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) (f' x) (Set.Ici x) x := by
      rw [h']
      refine (hg x).hasDerivWithinAt.congr (fun y hy => ?_) (by rw [ite_eq_left le_rfl, h])
      rcases eq_or_lt_of_le (Set.mem_Ici.1 hy) with rfl | hy
      · rw [ite_eq_left le_rfl, h]
      · rw [ite_eq_right (not_le.2 hy)]
    have := h1.union h2
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [ite_eq_right (not_le.2 hx)]
    refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [ite_eq_right (not_le.2 hy)]

/-- A wave that has the data of a plane wave `e^{κx}` at both ends of the layer can be continued by
the plane wave. -/
lemma glue_wave {v : ℝ → ℂ} {k L : ℝ} (hL : 0 < L) {κ : ℂ} (hκ : κ ^ 2 = -(k : ℂ) ^ 2)
    (hv : ∀ x, x < 0 ∨ L < x → v x = 0) {u u' w : ℝ → ℂ} (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (w x) x) (hw : ∀ x, 0 ≤ x → x ≤ L → w x = (v x - k ^ 2) * u x)
    (h0 : u 0 = 1) (h0' : u' 0 = κ) (h1 : u L = Complex.exp (κ * L))
    (h1' : u' L = κ * Complex.exp (κ * L)) :
    ∃ ψ, IsWave v k L ψ ∧ ∀ x, x < 0 ∨ L < x → ψ x = Complex.exp (κ * x) := by
  have he : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (κ * x)) (κ * Complex.exp (κ * x)) x := by
    intro x
    have := (((hasDerivAt_id (x : ℂ)).const_mul κ).cexp).comp_ofReal
    simpa [mul_comm] using this
  have he' : ∀ x : ℝ, HasDerivAt (fun x : ℝ => κ * Complex.exp (κ * x))
      (-(k : ℂ) ^ 2 * Complex.exp (κ * x)) x := by
    intro x
    have := (he x).const_mul κ
    rwa [← mul_assoc, ← sq, hκ] at this
  have in1 := glue (a := L) hu he h1 h1'
  have in2 := glue (a := 0) he in1 (by simp [hL.le, h0]) (by simp [hL.le, h0'])
  refine ⟨_, ⟨_, in2, ?_, ?_⟩, ?_⟩
  · refine Continuous.if_le (continuous_iff_continuousAt.2 fun x => (he' x).continuousAt)
      (Continuous.if_le (continuous_iff_continuousAt.2 fun x => (hu' x).continuousAt)
        (continuous_iff_continuousAt.2 fun x => (he' x).continuousAt) continuous_id
        continuous_const ?_) continuous_id continuous_const ?_
    · rintro x rfl; exact h1'
    · rintro x rfl; simp [hL.le, h0']
  · intro x hx0 hxL
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · rw [hv x (Or.inl hx), ite_eq_left hx.le, zero_sub]
      refine (he' x).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [ite_eq_left (le_of_lt hy)]
    · rcases lt_or_gt_of_ne hxL with hx' | hx'
      · rw [ite_eq_right (not_le.2 hx), ite_eq_left hx'.le]
        have := hu' x
        rw [hw x hx.le hx'.le] at this
        refine this.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hx hx'] with y hy
        rw [ite_eq_right (not_le.2 hy.1), ite_eq_left hy.2.le]
      · rw [hv x (Or.inr hx'), ite_eq_right (not_le.2 hx), ite_eq_right (not_le.2 hx'), zero_sub]
        refine (he' x).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hx'] with y hy
        rw [ite_eq_right (not_le.2 (hL.trans hy)), ite_eq_right (not_le.2 hy)]
  · rintro x (hx | hx)
    · simp only [ite_eq_left hx.le]
    · simp only [ite_eq_right (not_le.2 (hL.trans hx)), ite_eq_right (not_le.2 hx)]


lemma G_ofReal (q t : ℝ) : G 1 q (t : ℂ) = ((G 1 q t : ℝ) : ℂ) := by
  unfold G
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  push_cast
  rfl

lemma deriv_G_C {q δ : ℝ} (hδ : 0 < δ) (hq : ∀ i : ℕ, δ ≤ |q + i|) (w : ℂ) :
    HasDerivAt (fun w : ℂ => G 1 q w) (-(1 / (q : ℂ)) * G 1 (q + 1) w) w := by
  have := hasDerivAt_G (𝕜 := ℂ) hδ hq w
  convert this using 2
  simp

lemma ode_C {q δ : ℝ} (hδ : 0 < δ) (hq : ∀ i : ℕ, δ ≤ |q + i|) (w : ℂ) :
    G 1 q w = G 1 (q + 1) w - w * (1 / ((q : ℂ) * (q + 1))) * G 1 (q + 1 + 1) w := by
  have := G_ode (𝕜 := ℂ) hδ hq w
  convert this using 4
  simp

/-- One direction: if `G 1 (b+1) t = 0`, then the layer lets the wave `e^{i k₀ (1-b) x}` pass
unchanged. -/
lemma pass {b t δ k₀ L k : ℝ} (hδ : 0 < δ) (hb : ∀ i : ℕ, δ ≤ |b + i|) (hL : 0 < L)
    (hper : Complex.exp (-2 * Complex.I * k₀ * L) = 1) (hk : k ^ 2 = (k₀ * (1 - b)) ^ 2)
    (h1 : G 1 (b + 1) t = 0) (h2 : G 1 b t ≠ 0) :
    ∃ ψ, IsWave (potential (4 * t * k₀ ^ 2) k₀ L) k L ψ ∧
      ∀ x, x < 0 ∨ L < x → ψ x = Complex.exp (Complex.I * k₀ * (1 - b) * x) := by
  set κ : ℂ := Complex.I * k₀ * (1 - b) with hκ
  have hb0 : (b : ℂ) ≠ 0 := by
    have := ne0 hδ hb 0; simp at this; exact_mod_cast this
  have hb1 : (b : ℂ) + 1 ≠ 0 := by
    have := ne0 hδ hb 1; simp at this; exact_mod_cast this
  have hA : ((G 1 b t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2
  have hkC : (k : ℂ) ^ 2 = (k₀ * (1 - b)) ^ 2 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hk
  have hκ2 : κ ^ 2 = -(k : ℂ) ^ 2 := by
    rw [hkC, hκ, mul_assoc, mul_pow, Complex.I_sq]; ring
  -- the argument of the series
  set W : ℝ → ℂ := fun x => t * Complex.exp (-2 * Complex.I * k₀ * x) with hW
  have dexp : ∀ (a : ℂ) (x : ℝ), HasDerivAt (fun x : ℝ => Complex.exp (a * x))
      (a * Complex.exp (a * x)) x := by
    intro a x
    have := (((hasDerivAt_id (x : ℂ)).const_mul a).cexp).comp_ofReal
    simpa [mul_comm] using this
  have dW : ∀ x : ℝ, HasDerivAt W (-2 * Complex.I * k₀ * W x) x := by
    intro x
    have := (dexp (-2 * Complex.I * k₀) x).const_mul (t : ℂ)
    convert this using 1
    simp only [hW]; ring
  have dG : ∀ (q : ℝ), (∀ i : ℕ, δ ≤ |q + i|) → ∀ x : ℝ, HasDerivAt (fun x : ℝ => G 1 q (W x))
      (-(1 / (q : ℂ)) * G 1 (q + 1) (W x) * (-2 * Complex.I * k₀ * W x)) x := by
    intro q hq x
    exact (deriv_G_C hδ hq (W x)).comp x (dW x)
  set A : ℂ := ((G 1 b t : ℝ) : ℂ)⁻¹ with hAdef
  set u : ℝ → ℂ := fun x => A * (Complex.exp (κ * x) * G 1 b (W x)) with hu
  set u' : ℝ → ℂ := fun x => A * (Complex.exp (κ * x) *
    (κ * G 1 b (W x) + 2 * Complex.I * k₀ / b * (W x * G 1 (b + 1) (W x)))) with hu'
  have du : ∀ x, HasDerivAt u (u' x) x := by
    intro x
    have := (((dexp κ x).mul (dG b hb x))).const_mul A
    convert this using 1
    simp only [hu']; ring
  have du' : ∀ x, HasDerivAt u' (_) x := fun x =>
    ((dexp κ x).mul (((dG b hb x).const_mul κ).add
      (((dW x).mul (dG (b + 1) (shift hb) x)).const_mul (2 * Complex.I * k₀ / b)))).const_mul A
  have W0 : W 0 = t := by simp [hW]
  have WL : W L = t := by simp only [hW]; rw [hper, mul_one]
  have g1 : G 1 (b + 1) (t : ℂ) = 0 := by rw [G_ofReal, h1]; simp
  have main := glue_wave (v := potential (4 * t * k₀ ^ 2) k₀ L) (k := k) hL hκ2
    (fun x hx => by
      unfold potential
      rw [ite_eq_right]
      rintro ⟨h3, h4⟩
      rcases hx with hx | hx <;> linarith) du du' (fun x hx0 hxL => ?_)
    (by simp only [hu, W0, G_ofReal]; simp [hAdef, hA])
    (by simp only [hu', W0, g1]; rw [G_ofReal]; simp [hAdef]; field_simp)
    (by simp only [hu, WL, G_ofReal]; simp only [hAdef]; field_simp)
    (by simp only [hu', WL, g1]; rw [G_ofReal]; simp only [hAdef]; field_simp; ring)
  · exact main
  · have o := ode_C hδ hb (W x)
    have hv : potential (4 * t * k₀ ^ 2) k₀ L x = 4 * k₀ ^ 2 * W x := by
      unfold potential
      rw [ite_eq_left ⟨hx0, hxL⟩]; simp only [hW]; push_cast; ring
    rw [hv, sub_eq_add_neg, ← hκ2]
    simp only [hu]
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [one_div, mul_inv] at o
    have hI := Complex.I_sq
    have hbi : (b : ℂ) * (b : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize Complex.exp (κ * x) = E
    generalize G 1 b (W x) = G0 at o ⊢
    generalize G 1 (b + 1) (W x) = G1 at o ⊢
    generalize G 1 (b + 1 + 1) (W x) = G2 at o ⊢
    generalize W x = w at o ⊢
    rw [hκ]
    push_cast
    linear_combination (4 * Complex.I ^ 2 * k₀ ^ 2 * w * A * E) * o
      - (4 * k₀ ^ 2 * w * G0 * A * E) * hI
      - (4 * Complex.I ^ 2 * k₀ ^ 2 * w * G1 * A * E) * hbi


/-- **Exact invisibility from both sides.** There are numbers `γ ∈ (1, 2)` and `t > 0` such that for
all `k₀ > 0` and `m ≥ 1`, the potential `4 t k₀² e^{-2 i k₀ x}` on `[0, m π / k₀]` is invisible from
both sides at wavenumber `γ k₀`. -/
theorem exists_invisible :
    ∃ γ t : ℝ, 1.13 ≤ γ ∧ γ ≤ 1.14 ∧ 6.9 ≤ t ∧ t ≤ 7.2 ∧ ∀ (k₀ : ℝ) (m : ℕ), 0 < k₀ → 0 < m →
      BidirectionallyInvisible (potential (4 * t * k₀ ^ 2) k₀ (m * Real.pi / k₀)) (γ * k₀)
        (m * Real.pi / k₀) := by
  obtain ⟨γ, t, h1, h2, h3, h4, h5, h6⟩ := exists_common
  refine ⟨γ, t, h1, h2, h3, h4, fun k₀ m hk₀ hm => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 < m * Real.pi / k₀ := by have := Real.pi_pos; positivity
  have hper : Complex.exp (-2 * Complex.I * k₀ * ((m * Real.pi / k₀ : ℝ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨-m, ?_⟩
    have : (k₀ : ℂ) ≠ 0 := by exact_mod_cast hk₀.ne'
    push_cast; field_simp
  have ht : 0 < t := by linarith
  -- the values of the series at the ends are not zero
  have nz : ∀ (b : ℝ) (δ : ℝ), 0 < δ → (∀ i : ℕ, δ ≤ |b + i|) → G 1 (b + 1) t = 0 →
      G 1 (b + 1 + 1) t ≠ 0 → G 1 b t ≠ 0 := by
    intro b δ hδ hb h h'
    have o := G_ode (𝕜 := ℝ) hδ hb t
    simp only [RCLike.ofReal_real_eq_id, id] at o
    have e0 := ne0 hδ hb 0
    have e1 := ne0 hδ hb 1
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at e0 e1
    rw [o, h, zero_sub]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero ht.ne' (one_div_ne_zero (mul_ne_zero e0 e1))) h')
  constructor
  · have hb : ∀ i : ℕ, (1 / 8 : ℝ) ≤ |1 - γ + i| := by
      rintro (_ | i)
      · rw [abs_of_neg (by push_cast; linarith)]; push_cast; linarith
      · have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        rw [abs_of_nonneg (by push_cast; linarith)]; push_cast; linarith
    have e : 1 - γ + 1 = 2 - γ := by ring
    obtain ⟨ψ, hψ, h⟩ := pass (b := 1 - γ) (k := γ * k₀) (by norm_num) hb hL hper (by ring)
      (by rw [e, h6]) (nz _ _ (by norm_num) hb (by rw [e, h6])
        (n10 (by linarith) (by linarith) h3 h4).ne)
    refine ⟨ψ, hψ, fun x hx => (h x hx).trans ?_⟩
    congr 1; push_cast; ring
  · have hb : ∀ i : ℕ, (1 : ℝ) ≤ |1 + γ + i| := pos_abs (by linarith)
    have e : 1 + γ + 1 = 2 + γ := by ring
    obtain ⟨ψ, hψ, h⟩ := pass (b := 1 + γ) (k := γ * k₀) one_pos hb hL hper (by ring)
      (by rw [e, h5]) (nz _ _ one_pos hb (by rw [e, h5])
        (n3 (by linarith) (by linarith) h3 h4).ne')
    refine ⟨ψ, hψ, fun x hx => (h x hx).trans ?_⟩
    congr 1; push_cast; ring

/-- **The "only if" part of Theorem 2 of arXiv:1605.06292 fails**: the potential can be invisible from
both sides at a wavenumber that is not an integer multiple of `π / L`. -/
theorem theorem2_only_if_false :
    ∃ L z k : ℝ, 0 < L ∧ 0 < z ∧ 0 < k ∧
      BidirectionallyInvisible (potential z (Real.pi / L) L) k L ∧
      ¬ ∃ n : ℤ, k = n * (Real.pi / L) := by
  obtain ⟨γ, t, h1, h2, h3, -, h⟩ := exists_invisible
  have := h 1 1 one_pos one_pos
  have hp := Real.pi_pos
  refine ⟨Real.pi, 4 * t, γ, hp, by linarith, by linarith, ?_, ?_⟩
  · rw [div_self hp.ne']
    simpa using this
  · rintro ⟨n, hn⟩
    rw [div_self hp.ne', mul_one] at hn
    have a1 : (1 : ℝ) < n := by linarith
    have a2 : (n : ℝ) < 2 := by linarith
    have b1 : 1 < n := by exact_mod_cast a1
    have b2 : n < 2 := by exact_mod_cast a2
    omega

end Invisible

#print axioms Invisible.conjecture1_false
#print axioms Invisible.exists_invisible
#print axioms Invisible.theorem2_only_if_false
