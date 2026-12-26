import Mathlib

/-!
# A beta-function inequality (Jain et al., AISTATS 2022, arXiv:2109.05047, Appendix C.2)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed.
-/

open Real

namespace PPRBeta

/-- the Beta function `B(x, y) = Γ(x)Γ(y)/Γ(x+y)` -/
noncomputable def B (x y : ℝ) : ℝ := Gamma x * Gamma y / Gamma (x + y)

lemma B_nat (p q : ℕ) : B (p+1) (q+1) = (p.factorial * q.factorial : ℝ) / (p+q+1).factorial := by
  unfold B
  rw [show ((p:ℝ)+1+(q+1)) = ((p+q+1 : ℕ):ℝ)+1 by push_cast; ring, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]

/-- `1/B(a+1, b+f+1)` -/
noncomputable def c (a b f : ℕ) : ℝ := (a+b+f+1).factorial / (a.factorial * (b+f).factorial)

lemma c_pos (a b f : ℕ) : 0 < c a b f := by unfold c; positivity

lemma c_succ (a b f : ℕ) : c a b (f+1) = c a b f * ((a+b+f+2)/(b+f+1)) := by
  unfold c
  rw [show a+b+(f+1)+1 = (a+b+f+1)+1 by ring, show b+(f+1) = (b+f)+1 by ring, Nat.factorial_succ (a+b+f+1), Nat.factorial_succ (b+f)]
  push_cast; field_simp; ring

/-- the crossing point, for `t = a+b+f`: both Beta densities agree -/
def Cross (a b f : ℕ) (θ : ℝ) : Prop :=
  0 < θ ∧ θ < 1 ∧ c a b f * θ^a * (1-θ)^(b+f) = c b a f * θ^b * (1-θ)^(a+f)

noncomputable def G (a b f : ℕ) (θ : ℝ) : ℝ := c a b f * θ^a * (1-θ)^(b+f)

lemma gibbs {m n θ : ℝ} (hm : 0 < m) (hn : 0 < n) (h0 : 0 < θ) (h1 : θ < 1) :
    m * log θ + n * log (1-θ) ≤ m * log (m/(m+n)) + n * log (n/(m+n)) := by
  have hs : 0 < m + n := by linarith
  have e1 : log θ - log (m/(m+n)) ≤ θ/(m/(m+n)) - 1 := by
    rw [← log_div h0.ne' (by positivity)]; exact log_le_sub_one_of_pos (by positivity)
  have e2 : log (1-θ) - log (n/(m+n)) ≤ (1-θ)/(n/(m+n)) - 1 := by
    rw [← log_div (by linarith) (by positivity)]; exact log_le_sub_one_of_pos (div_pos (by linarith) (by positivity))
  have e3 := mul_le_mul_of_nonneg_left e1 hm.le
  have e4 := mul_le_mul_of_nonneg_left e2 hn.le
  have e5 : m * (θ/(m/(m+n)) - 1) + n * ((1-θ)/(n/(m+n)) - 1) = 0 := by field_simp; ring
  nlinarith

lemma log_upper {x : ℝ} (hx : 0 < x) : log (1+x) ≤ (x^2+2*x)/(2*(1+x)) := by
  have h1 : 0 ≤ log (1+x) := log_nonneg (by linarith)
  have h2 := self_le_sinh_iff.mpr h1
  rw [sinh_log (by linarith)] at h2
  refine h2.trans (le_of_eq ?_); field_simp; ring

/-- Step 3, the final numerical inequality -/
lemma final {t y : ℝ} (ht : 3 ≤ t) (hy : (t-1)/2 ≤ y) :
    0 < log ((t+2)/(t+1)) + y * log ((y+1)/y) - t * log ((t+1)/t) := by
  have hy0 : 0 < y := by linarith
  have h1 : 2/(2*t+3) ≤ log ((t+2)/(t+1)) := by
    have := le_log_one_add_of_nonneg (x := 1/(t+1)) (by positivity)
    rw [show 1 + 1/(t+1) = (t+2)/(t+1) by field_simp; ring] at this
    refine le_trans (le_of_eq ?_) this; field_simp; ring
  have h2 : 1 - 1/t ≤ y * log ((y+1)/y) := by
    have := le_log_one_add_of_nonneg (x := 1/y) (by positivity)
    rw [show 1 + 1/y = (y+1)/y by field_simp] at this
    have := mul_le_mul_of_nonneg_left this hy0.le
    refine le_trans ?_ this
    rw [show y * (2*(1/y)/(1/y+2)) = 1 - 1/(2*y+1) by field_simp; ring]
    have : 1/(2*y+1) ≤ 1/t := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have h3 : t * log ((t+1)/t) ≤ 1 - 1/(2*(t+1)) := by
    have := log_upper (x := 1/t) (by positivity)
    rw [show 1 + 1/t = (t+1)/t by field_simp] at this
    refine (mul_le_mul_of_nonneg_left this (by linarith)).trans (le_of_eq ?_); field_simp; ring
  have h4 : 0 < 2/(2*t+3) - 1/t + 1/(2*(t+1)) := by
    rw [show 2/(2*t+3) - 1/t + 1/(2*(t+1)) = (2*t^2 - 3*t - 6)/(2*t*(t+1)*(2*t+3)) by field_simp; ring]
    apply div_pos (by nlinarith) (by positivity)
  linarith

lemma fac_up (n d : ℕ) : (n+d).factorial ≤ n.factorial * (n+d)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n+(d+1) = (n+d)+1 by ring, Nat.factorial_succ, pow_succ]
    calc (n+d+1) * (n+d).factorial ≤ (n+d+1) * (n.factorial * (n+d)^d) := Nat.mul_le_mul_left _ ih
      _ ≤ (n+d+1) * (n.factorial * (n+d+1)^d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
      _ = _ := by ring

lemma fac_low (n d : ℕ) : n.factorial * n^d ≤ (n+d).factorial :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) d)).trans Nat.factorial_mul_pow_le_factorial

lemma fac_cross (b d f : ℕ) : (b+d).factorial * (b+f).factorial ≤ b.factorial * (b+d+f).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show b+(d+1) = (b+d)+1 by ring, show b+d+1+f = (b+d+f)+1 by ring, Nat.factorial_succ, Nat.factorial_succ (b+d+f)]
    calc (b+d+1) * (b+d).factorial * (b+f).factorial = (b+d+1) * ((b+d).factorial * (b+f).factorial) := by ring
      _ ≤ (b+d+f+1) * (b.factorial * (b+d+f).factorial) := Nat.mul_le_mul (by omega) ih
      _ = _ := by ring

/-- the crossing equation in the form used in the paper -/
lemma cross_iff {a b f : ℕ} (hab : b < a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    c a b f * θ^a * (1-θ)^(b+f) = c b a f * θ^b * (1-θ)^(a+f) ↔
    (θ/(1-θ))^(a-b) = (a.factorial * (b+f).factorial : ℝ) / (b.factorial * (a+f).factorial) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = b+d := ⟨a-b, by omega⟩
  have h2 : 0 < 1-θ := by linarith
  rw [show b+d-b = d by omega, div_pow, div_eq_div_iff (by positivity) (by positivity)]
  unfold c
  rw [show b+(b+d)+f+1 = b+d+b+f+1 by ring, show b+d+f = (b+f)+d by ring, pow_add θ b d, pow_add (1-θ) (b+f) d]
  have hb : 0 < θ^b := by positivity
  have hf : 0 < (1-θ)^(b+f) := by positivity
  have key : ((b+d+b+f+1).factorial : ℝ) / ((b+d).factorial * (b+f).factorial) * (θ^b * θ^d) * (1-θ)^(b+f)
      - ((b+d+b+f+1).factorial : ℝ) / (b.factorial * (b+f+d).factorial) * θ^b * ((1-θ)^(b+f) * (1-θ)^d) =
      ((b+d+b+f+1).factorial : ℝ) * θ^b * (1-θ)^(b+f) / ((b+d).factorial * (b+f).factorial * (b.factorial * (b+f+d).factorial)) *
      (θ^d * (b.factorial * (b+f+d).factorial) - (b+d).factorial * (b+f).factorial * (1-θ)^d) := by
    generalize (1-θ)^(b+f) = u
    generalize (1-θ)^d = v
    field_simp
  rw [← sub_eq_zero, key, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]

lemma cross_bounds {a b f : ℕ} (hb : 1 ≤ b) (hab : b < a) {θ : ℝ} (h : Cross a b f θ) :
    (b:ℝ) ≤ (a+b+f)*θ ∧ (a+b+f)*θ ≤ a ∧ θ ≤ 1/2 := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [cross_iff hab h0 h1] at h2
  obtain ⟨d, rfl⟩ : ∃ d, a = b+d := ⟨a-b, by omega⟩
  have hd : d ≠ 0 := by omega
  rw [show b+d-b = d by omega] at h2
  have hθ : 0 < 1-θ := by linarith
  have hx : 0 ≤ θ/(1-θ) := by positivity
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hbf : (0:ℝ) < b+f := by positivity
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · have : ((b:ℝ)/(b+d+f))^d ≤ (θ/(1-θ))^d := by
      rw [h2, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have a1 : (b.factorial * b^d : ℝ) ≤ (b+d).factorial := by exact_mod_cast fac_low b d
      have a2 : ((b+d+f).factorial : ℝ) ≤ (b+f).factorial * (b+d+f)^d := by
        have := fac_up (b+f) d; rw [show b+f+d = b+d+f by ring] at this; exact_mod_cast this
      calc (b:ℝ)^d * (b.factorial * (b+d+f).factorial) = (b.factorial * b^d) * (b+d+f).factorial := by ring
        _ ≤ (b+d).factorial * ((b+f).factorial * (b+d+f)^d) := by gcongr
        _ = _ := by ring
    have := le_of_pow_le_pow_left₀ hd hx this
    rw [div_le_div_iff₀ (by positivity) hθ] at this; linarith
  · have : (θ/(1-θ))^d ≤ (((b:ℝ)+d)/(b+f))^d := by
      rw [h2, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have a1 : ((b+d).factorial : ℝ) ≤ b.factorial * (b+d)^d := by exact_mod_cast fac_up b d
      have a2 : ((b+f).factorial * (b+f)^d : ℝ) ≤ (b+d+f).factorial := by
        have := fac_low (b+f) d; rw [show b+f+d = b+d+f by ring] at this; exact_mod_cast this
      calc ((b+d).factorial * (b+f).factorial : ℝ) * (b+f)^d = (b+d).factorial * ((b+f).factorial * (b+f)^d) := by ring
        _ ≤ (b.factorial * (b+d)^d) * (b+d+f).factorial := by gcongr
        _ = _ := by ring
    have := le_of_pow_le_pow_left₀ hd (by positivity) this
    rw [div_le_div_iff₀ hθ (by positivity)] at this; linarith
  · have : (θ/(1-θ))^d ≤ 1^d := by
      rw [h2, one_pow, div_le_one (by positivity)]; exact_mod_cast fac_cross b d f
    have := le_of_pow_le_pow_left₀ hd (by norm_num) this
    rw [div_le_one hθ] at this; linarith

lemma cross_exists {a b f : ℕ} (hab : b < a) : ∃ θ, Cross a b f θ := by
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r^(a-b) = (a.factorial * (b+f).factorial : ℝ) / (b.factorial * (a+f).factorial) := by
    have hp : (0:ℝ) < (a.factorial * (b+f).factorial : ℝ) / (b.factorial * (a+f).factorial) := by positivity
    exact ⟨_, rpow_pos_of_pos hp _, rpow_inv_natCast_pow hp.le (by omega)⟩
  have h0 : 0 < r/(1+r) := by positivity
  have h1 : r/(1+r) < 1 := by rw [div_lt_one (by positivity)]; linarith
  refine ⟨r/(1+r), h0, h1, (cross_iff hab h0 h1).mpr ?_⟩
  rw [← hr]; congr 1; field_simp; ring

lemma log_G {a b f : ℕ} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    log (c a b f * θ^a * (1-θ)^(b+f)) = log (c a b f) + a * log θ + (b+f) * log (1-θ) := by
  have h2 : 0 < 1-θ := by linarith
  rw [log_mul (by have := c_pos a b f; positivity) (by positivity), log_mul (c_pos a b f).ne' (by positivity), log_pow, log_pow]
  push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **Step 3**: `G` strictly increases with `f` -/
lemma G_lt {a b f : ℕ} (hb : 1 ≤ b) (hab : b < a) {θ θ' : ℝ} (h : Cross a b f θ) (h' : Cross a b (f+1) θ') :
    G a b f θ < G a b (f+1) θ' := by
  obtain ⟨k1, k2, k3⟩ := cross_bounds hb hab h'
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨h0', h1', h2'⟩ := h'
  have hθ : 0 < 1-θ := by linarith
  have hθ' : 0 < 1-θ' := by linarith
  have hG : 0 < G a b f θ := by unfold G; have := c_pos a b f; positivity
  have hG' : 0 < G a b (f+1) θ' := by unfold G; have := c_pos a b (f+1); positivity
  rw [← log_lt_log_iff hG hG']
  have g1 : log (G a b f θ) = log (c a b f) + a * log θ + (b+f) * log (1-θ) := log_G h0 h1
  have g2 : log (G a b f θ) = log (c b a f) + b * log θ + (a+f) * log (1-θ) := by unfold G; rw [h2]; exact log_G h0 h1
  have g1' : log (G a b (f+1) θ') = log (c a b (f+1)) + a * log θ' + (b+(f+1)) * log (1-θ') := by
    have := log_G (a := a) (b := b) (f := f+1) h0' h1'; push_cast at this; exact this
  have g2' : log (G a b (f+1) θ') = log (c b a (f+1)) + b * log θ' + (a+(f+1)) * log (1-θ') := by
    have := log_G (a := b) (b := a) (f := f+1) h0' h1'; push_cast at this; unfold G; rw [h2']; exact this
  have hba : (b:ℝ) + 1 ≤ a := by exact_mod_cast hab
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hf0 : (0:ℝ) ≤ f := by positivity
  push_cast at k1 k2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = a+b+f := ⟨_, rfl⟩
  have ht3 : 3 ≤ t := by rw [ht]; linarith
  obtain ⟨m, hm⟩ : ∃ m, m = (t+1)*θ' := ⟨_, rfl⟩
  have k1' : (b:ℝ) ≤ m := by rw [hm, ht]; linarith
  have k2' : m ≤ a := by rw [hm, ht]; linarith
  have k3' : m ≤ (t+1)/2 := by rw [hm]; nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = (m-b)/(a-b) := ⟨_, rfl⟩
  have hab' : (0:ℝ) < a-b := by linarith
  have hw0 : 0 ≤ w := by rw [hw]; exact div_nonneg (by linarith) hab'.le
  have hw1 : 0 ≤ 1-w := by rw [hw, sub_nonneg, div_le_one hab']; linarith
  have hwm : m = w*a + (1-w)*b := by rw [hw]; field_simp; ring
  have s1 : log (c a b (f+1)) = log (c a b f) + log (t+2) - log (b+f+1) := by
    rw [c_succ, log_mul (c_pos _ _ _).ne' (by positivity), log_div (by positivity) (by positivity), ht]; ring
  have s2 : log (c b a (f+1)) = log (c b a f) + log (t+2) - log (a+f+1) := by
    rw [c_succ, log_mul (c_pos _ _ _).ne' (by positivity), log_div (by positivity) (by positivity), ht,
      show (b:ℝ)+a+f+2 = a+b+f+2 by ring]; ring
  have conc : w * log (b+f+1) + (1-w) * log (a+f+1) ≤ log (t+1-m) := by
    have := strictConcaveOn_log_Ioi.concaveOn.2 (show (b:ℝ)+f+1 ∈ Set.Ioi (0:ℝ) from by simp only [Set.mem_Ioi]; positivity)
      (show (a:ℝ)+f+1 ∈ Set.Ioi (0:ℝ) from by simp only [Set.mem_Ioi]; positivity) hw0 hw1 (by ring)
    simp only [smul_eq_mul] at this
    refine this.trans (le_of_eq ?_); congr 1; rw [hwm, ht]; ring
  have hy : 0 < t - m := by linarith
  have hm0 : 0 < m := by linarith
  have gb := gibbs hm0 hy h0 h1
  rw [show m+(t-m) = t by ring] at gb
  have e1 : θ' = m/(t+1) := by rw [hm]; field_simp
  have e2 : 1-θ' = (t+1-m)/(t+1) := by rw [hm]; field_simp
  have fin := final ht3 (show (t-1)/2 ≤ t-m by linarith)
  have l1 : log θ' = log m - log (t+1) := by rw [e1, log_div hm0.ne' (by positivity)]
  have l2 : log (1-θ') = log (t+1-m) - log (t+1) := by rw [e2, log_div (by linarith) (by positivity)]
  rw [log_div hm0.ne' (by positivity), log_div hy.ne' (by positivity)] at gb
  rw [log_div (by positivity) (by positivity), log_div (by linarith) hy.ne', log_div (by positivity) (by positivity),
    show t-m+1 = t+1-m by ring] at fin
  have a1 : log (G a b f θ) = w * log (G a b f θ) + (1-w) * log (G a b f θ) := by ring
  have a2 : log (G a b (f+1) θ') = w * log (G a b (f+1) θ') + (1-w) * log (G a b (f+1) θ') := by ring
  have b1 : log (G a b f θ) = w * log (c a b f) + (1-w) * log (c b a f) + m * log θ + (t-m) * log (1-θ) := by
    rw [a1]; nth_rewrite 1 [g1]; rw [g2, hwm, ht]; ring
  have b2 : log (G a b (f+1) θ') = w * log (c a b f) + (1-w) * log (c b a f) + log (t+2)
      - (w * log (b+f+1) + (1-w) * log (a+f+1)) + m * log θ' + (t+1-m) * log (1-θ') := by
    rw [a2]; nth_rewrite 1 [g1']; rw [g2', s1, s2, hwm, ht]; ring
  rw [b1, b2, l1, l2]
  linarith

lemma G_zero {a b : ℕ} (hb : 1 ≤ b) (hab : b < a) {θ : ℝ} (h : Cross a b 0 θ) : G a b 0 θ = c a b 0 / 2^(a+b) := by
  obtain ⟨h0, h1, h2⟩ := h
  have h3 := (cross_iff hab h0 h1).mp h2
  have h4 : θ/(1-θ) = 1 := by
    rw [add_zero, add_zero, mul_comm (b.factorial:ℝ), div_self (by positivity)] at h3
    exact (pow_eq_one_iff_of_nonneg (div_nonneg h0.le (by linarith)) (by omega)).mp h3
  have h5 : θ = 1/2 := by rw [div_eq_one_iff_eq (by linarith)] at h4; linarith
  unfold G; rw [h5, add_zero, show (1:ℝ)-1/2 = 1/2 by norm_num, mul_assoc, ← pow_add, one_div, inv_pow]; rfl

/-- `G(f) ≥ G(0)` -/
lemma G_ge {a b : ℕ} (hb : 1 ≤ b) (hab : b < a) (f : ℕ) : ∀ θ, Cross a b f θ → c a b 0 / 2^(a+b) ≤ G a b f θ := by
  induction f with
  | zero => intro θ h; exact (G_zero hb hab h).ge
  | succ f ih =>
    intro θ h
    obtain ⟨θ0, h0⟩ := cross_exists (f := f) hab
    exact (ih θ0 h0).trans (G_lt hb hab h0 h).le

lemma cross_of_paper {a b f : ℕ} (hab : b < a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (h : (θ/(1-θ))^(a-b) = (a.factorial * (a+b+f-a).factorial : ℝ) / (b.factorial * (a+b+f-b).factorial)) : Cross a b f θ := by
  rw [show a+b+f-a = b+f by omega, show a+b+f-b = a+f by omega] at h
  exact ⟨h0, h1, (cross_iff hab h0 h1).mpr h⟩

/-- **The conjectured inequality**, in the paper's notation, with `t = a + b + f`; it is strict, and `K ≥ 1` is enough. -/
theorem beta_inequality {K a b f : ℕ} (hK : 1 ≤ K) (hb : 1 ≤ b) (hab : b < a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (h : (θ/(1-θ))^(a-b) = (a.factorial * (a+b+f-a).factorial : ℝ) / (b.factorial * (a+b+f-b).factorial)) :
    ((K:ℝ)-1) / (K * 2^(a+b) * B (a+1) (b+1)) < θ^a * (1-θ)^(a+b+f-a) / B (a+1) ((a+b+f-a : ℕ)+1) := by
  have hc := G_ge hb hab f θ (cross_of_paper hab h0 h1 h)
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  rw [show a+b+f-a = b+f by omega, B_nat, B_nat]
  have e1 : θ^a * (1-θ)^(b+f) / ((a.factorial * (b+f).factorial : ℝ) / (a+(b+f)+1).factorial) = G a b f θ := by
    unfold G c; rw [show a+(b+f)+1 = a+b+f+1 by ring]; field_simp
  have e2 : ((K:ℝ)-1) / (K * 2^(a+b) * ((a.factorial * b.factorial : ℝ) / (a+b+1).factorial)) = (K-1)/K * (c a b 0 / 2^(a+b)) := by
    unfold c; simp only [add_zero]; field_simp
  rw [e1, e2]
  have hp : 0 < c a b 0 / 2^(a+b) := div_pos (c_pos _ _ _) (by positivity)
  have : ((K:ℝ)-1)/K < 1 := by rw [div_lt_one hK0]; linarith
  calc _ < 1 * (c a b 0 / 2^(a+b)) := mul_lt_mul_of_pos_right this hp
    _ ≤ _ := by rw [one_mul]; exact hc

/-- the left side strictly increases with `f` -/
theorem strictly_increasing {a b f : ℕ} (hb : 1 ≤ b) (hab : b < a) {θ θ' : ℝ} (h : Cross a b f θ) (h' : Cross a b (f+1) θ') :
    G a b f θ < G a b (f+1) θ' := G_lt hb hab h h'

/-- the point `θ*` of the paper exists and is unique -/
theorem exists_unique_theta {a b f : ℕ} (hab : b < a) : ∃! θ : ℝ, 0 < θ ∧ θ < 1 ∧
    (θ/(1-θ))^(a-b) = (a.factorial * (a+b+f-a).factorial : ℝ) / (b.factorial * (a+b+f-b).factorial) := by
  rw [show a+b+f-a = b+f by omega, show a+b+f-b = a+f by omega]
  obtain ⟨θ, h0, h1, h2⟩ := cross_exists (f := f) hab
  refine ⟨θ, ⟨h0, h1, (cross_iff hab h0 h1).mp h2⟩, fun y ⟨y0, y1, y2⟩ => ?_⟩
  have h3 := (cross_iff hab h0 h1).mp h2
  have := (pow_left_inj₀ (div_nonneg y0.le (by linarith)) (div_nonneg h0.le (by linarith)) (by omega)).mp (y2.trans h3.symm)
  rw [div_eq_div_iff (by linarith) (by linarith)] at this; linarith

end PPRBeta

#print axioms PPRBeta.beta_inequality
#print axioms PPRBeta.strictly_increasing
#print axioms PPRBeta.exists_unique_theta
