import Mathlib

/-!
AI-assisted proof (Claude).
Lemma 13 of Boone and Gaujal, "The Regret of Exploration and the Control of Bad Episodes in
Reinforcement Learning" (ICML 2023), without the factor `log T`.
-/

open Real

namespace EpisodeCount

/-- The hypothesis of Lemma 13: an integer sequence `x 1, x 2, …` (the value `x 0` is unused)
with `x 1 = 1` and `x (n+1) ≥ (1 + (l * x n / T)^w) * x n`. -/
structure Grows (T l w : ℝ) (x : ℕ → ℕ) : Prop where
  one : x 1 = 1
  step : ∀ n, 1 ≤ n → (1 + (l * x n / T) ^ w) * x n ≤ x (n + 1)

variable {T l w : ℝ} {x : ℕ → ℕ}

lemma Grows.ge_self (h : Grows T l w x) (hT : 0 < T) (hl : 0 < l) :
    ∀ n, 1 ≤ n → n ≤ x n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [h.one]
  | succ n hn ih =>
    have hx : (0:ℝ) < x n := by exact_mod_cast (by omega : 0 < x n)
    have h1 := h.step n hn
    have h2 : (0:ℝ) < (l * x n / T) ^ w := by positivity
    have : (x n : ℝ) < x (n + 1) := by nlinarith [mul_pos h2 hx]
    have : x n < x (n+1) := by exact_mod_cast this
    omega

lemma Grows.lt_succ (h : Grows T l w x) (hT : 0 < T) (hl : 0 < l) (n : ℕ) (hn : 1 ≤ n) :
    x n < x (n+1) := by
  have := h.ge_self hT hl n hn
  have hx : (0:ℝ) < x n := by exact_mod_cast (by omega : 0 < x n)
  have h1 := h.step n hn
  have h2 : (0:ℝ) < (l * x n / T) ^ w := by positivity
  have : (x n : ℝ) < x (n + 1) := by nlinarith [mul_pos h2 hx]
  exact_mod_cast this

/-- `(1+u)^(-w) ≤ 1 - w u / 2` for `u, w ∈ [0,1]`. -/
lemma rpow_neg_le {u w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    (1 + u) ^ (-w) ≤ 1 - w * u / 2 := by
  have h1 : (1 + u) ^ (-w) = ((1 + u)⁻¹) ^ w := by
    rw [rpow_neg (by linarith), inv_rpow (by linarith)]
  have h2 : (1 + u)⁻¹ = 1 + (-(u / (1 + u))) := by field_simp; ring
  have h3 : u / (1+u) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h4 := rpow_one_add_le_one_add_mul_self (s := -(u / (1 + u))) (by linarith) hw0.le hw1
  have h5 : u / 2 ≤ u / (1 + u) := by
    apply div_le_div_of_nonneg_left hu0 (by linarith) (by linarith)
  rw [h1, h2]
  nlinarith

/-- One step decreases `x^(-w)` by at least `(w/2) (l/T)^w` as long as `l x / T ≤ 1`. -/
lemma potential_step (hT : 0 < T) (hl : 0 < l) (hw0 : 0 < w) (hw1 : w ≤ 1)
    {p q : ℝ} (hp : 0 < p) (hpq : (1 + (l * p / T) ^ w) * p ≤ q) (hle : l * p / T ≤ 1) :
    q ^ (-w) ≤ p ^ (-w) - w / 2 * (l / T) ^ w := by
  set u := (l * p / T) ^ w with hu
  have hz : 0 < l * p / T := by positivity
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := rpow_le_one hz.le hle hw0.le
  have h1 : q ^ (-w) ≤ ((1 + u) * p) ^ (-w) :=
    rpow_le_rpow_of_nonpos (by positivity) hpq (by linarith)
  have h2 : ((1 + u) * p) ^ (-w) = (1 + u) ^ (-w) * p ^ (-w) := by
    rw [mul_rpow (by linarith) hp.le]
  have h3 := rpow_neg_le hu0.le hu1 hw0 hw1
  have h4 : u * p ^ (-w) = (l / T) ^ w := by
    have : l * p / T = (l / T) * p := by ring
    rw [hu, this, mul_rpow (by positivity) hp.le, mul_assoc, ← rpow_add hp]
    simp
  have h5 : 0 < p ^ (-w) := by positivity
  calc q ^ (-w) ≤ (1 + u) ^ (-w) * p ^ (-w) := by rw [← h2]; exact h1
    _ ≤ (1 - w * u / 2) * p ^ (-w) := by gcongr
    _ = p ^ (-w) - w / 2 * (u * p ^ (-w)) := by ring
    _ = _ := by rw [h4]

/-- Main bound while `l x_k / T ≤ 1` for all `k < n`. -/
lemma small_phase (h : Grows T l w x) (hT : 0 < T) (hl : 0 < l) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (n : ℕ) (hsmall : ∀ k, 1 ≤ k → k < n → l * x k / T ≤ 1) :
    (n : ℝ) ≤ (1 + 2 / w) * (T / l) ^ (w / (w + 1)) + 1 := by
  set A := (T / l) ^ (w / (w + 1)) with hA
  have hA0 : 0 < A := by positivity
  set N := ⌈A⌉₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNA : (N:ℝ) < A + 1 := Nat.ceil_lt_add_one hA0.le
  have hAN : A ≤ N := Nat.le_ceil A
  have hpos : 0 < 2 / w * A := by positivity
  rcases le_or_gt n N with hnN | hnN
  · have : (n:ℝ) ≤ N := by exact_mod_cast hnN
    nlinarith
  -- telescoping
  have key : ∀ j, N + j ≤ n →
      (x (N + j) : ℝ) ^ (-w) ≤ (x N : ℝ) ^ (-w) - j * (w / 2 * (l / T) ^ w) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hge := h.ge_self hT hl (N + j) (by omega)
      have hxp : (0:ℝ) < x (N + j) := by exact_mod_cast (by omega : 0 < x (N+j))
      have h2 := potential_step hT hl hw0 hw1 hxp (h.step (N + j) (by omega))
        (hsmall (N + j) (by omega) (by omega))
      rw [← add_assoc]
      push_cast
      linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hnN
  have h1 := key (j + 1) (by omega)
  have h2 : (0:ℝ) ≤ (x (N + (j + 1)) : ℝ) ^ (-w) := by positivity
  have hxN : A ≤ x N := hAN.trans (by exact_mod_cast h.ge_self hT hl N hN1)
  have h3 : (x N : ℝ) ^ (-w) ≤ A ^ (-w) := rpow_le_rpow_of_nonpos hA0 hxN (by linarith)
  have h4 : A ^ (-w) = A * (l / T) ^ w := by
    have e1 : (l / T) ^ w = (T / l) ^ (-w) := by
      rw [rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div]
    rw [e1, hA, ← rpow_mul (by positivity), ← rpow_add (by positivity)]
    congr 1
    field_simp
    ring
  have h5 : 0 < (l / T) ^ w := by positivity
  have h6 : ((j + 1 : ℕ) : ℝ) * (w / 2) ≤ A := by
    have : ((j + 1 : ℕ) : ℝ) * (w / 2) * (l / T) ^ w ≤ A * (l / T) ^ w := by
      rw [← h4]; nlinarith
    exact le_of_mul_le_mul_right this h5
  have h7 : ((j + 1 : ℕ) : ℝ) ≤ 2 / w * A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hw0]; linarith
  push_cast at h7 ⊢
  linarith

/-- The correction term; it is `0` for `l ≤ 2`. -/
noncomputable def loglogTerm (l w : ℝ) : ℝ := log (max 1 (logb 2 l)) / log (1 + w)

lemma loglogTerm_nonneg (l : ℝ) {w : ℝ} (hw : 0 < w) : 0 ≤ loglogTerm l w :=
  div_nonneg (log_nonneg (le_max_left _ _)) (log_nonneg (by linarith))

/-- Lemma 13 with `log T` removed, explicit constants, valid for every `l > 0`. -/
theorem lemma13_sharp (h : Grows T l w x) (hT : 0 < T) (hl : 0 < l) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (n : ℕ) (hn : x n ≤ T) (hn1 : 1 ≤ n) :
    (n : ℝ) ≤ (1 + 2 / w) * (T / l) ^ (w / (w + 1)) + 3 + loglogTerm l w := by
  classical
  have hL := loglogTerm_nonneg l hw0
  by_cases hall : ∀ k, 1 ≤ k → k < n → l * x k / T ≤ 1
  · have := small_phase h hT hl hw0 hw1 n hall
    linarith
  push Not at hall
  -- `m` = first index in the large phase
  have hex : ∃ k, 1 ≤ k ∧ k < n ∧ 1 < l * x k / T := hall
  obtain ⟨m, hm1, hmn, hmz, hmin⟩ : ∃ m, 1 ≤ m ∧ m < n ∧ 1 < l * x m / T ∧
      ∀ k, 1 ≤ k → k < m → l * x k / T ≤ 1 := by
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, h1, h2, h3, fun k hk hkm => ?_⟩
    by_contra hc
    exact Nat.find_min hex hkm ⟨hk, by omega, not_le.mp hc⟩
  have hsm := small_phase h hT hl hw0 hw1 m hmin
  -- growth of `z k = l x k / T`
  have hz : ∀ k, 1 ≤ k → 1 ≤ l * x k / T →
      2 * (l * x k / T) ^ (0:ℝ) ≤ l * x (k+1) / T ∧
      (l * x k / T) ^ (1 + w) ≤ l * x (k+1) / T := by
    intro k hk hzk
    set z := l * x k / T with hzdef
    have hz0 : 0 < z := by linarith
    have hs := h.step k hk
    have h1 : (1 + z ^ w) * z ≤ l * x (k+1) / T := by
      have : (1 + z ^ w) * z = l * ((1 + z ^ w) * x k) / T := by rw [hzdef]; ring
      rw [this]
      gcongr
    have h2 : 1 ≤ z ^ w := one_le_rpow hzk hw0.le
    have h3 : z ^ (1 + w) = z * z ^ w := by rw [rpow_add hz0, rpow_one]
    constructor
    · rw [rpow_zero]; nlinarith
    · rw [h3]; nlinarith
  have grow : ∀ j, (2:ℝ) ^ ((1 + w) ^ j) ≤ l * x (m + 1 + j) / T := by
    intro j
    induction j with
    | zero =>
      have := (hz m hm1 hmz.le).1
      simpa using this
    | succ j ih =>
      have hone : (1:ℝ) ≤ 2 ^ ((1 + w) ^ j) := one_le_rpow (by norm_num) (by positivity)
      have h2 := (hz (m + 1 + j) (by omega) (hone.trans ih)).2
      rw [← add_assoc]
      refine le_trans ?_ h2
      rw [pow_succ, rpow_mul (by norm_num)]
      exact rpow_le_rpow (by positivity) ih (by linarith)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hg := grow j
  have e : m + 1 + j = m + j + 1 := by ring
  rw [e] at hg
  have hzl : l * x (m + j + 1) / T ≤ l := by
    rw [div_le_iff₀ hT]; gcongr
  have h1 : (2:ℝ) ^ ((1 + w) ^ j) ≤ l := hg.trans hzl
  have h2 : (1 + w) ^ j ≤ logb 2 l := (le_logb_iff_rpow_le (by norm_num) hl).mpr h1
  have h3 : (1 + w) ^ j ≤ max 1 (logb 2 l) := h2.trans (le_max_right _ _)
  have h4 : (j:ℝ) * log (1 + w) ≤ log (max 1 (logb 2 l)) := by
    rw [← log_pow]; exact log_le_log (by positivity) h3
  have h5 : (j:ℝ) ≤ loglogTerm l w := by
    rw [loglogTerm, le_div_iff₀ (log_pos (by linarith))]; exact h4
  push_cast
  linarith

/-- The conjecture after Lemma 13, with `l` and `w` fixed as in the lemma: it is true. -/
theorem conjecture_true (l w : ℝ) (hl : 0 < l) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → l ≤ T → ∀ x : ℕ → ℕ, Grows T l w x →
      ∀ n : ℕ, 1 ≤ n → x n ≤ T → (n : ℝ) ≤ C * (T / l) ^ (w / (w + 1)) := by
  refine ⟨1 + 2 / w + 3 + loglogTerm l w, fun T hT hlT x h n hn hxn => ?_⟩
  have h1 := lemma13_sharp h (by linarith) hl hw0 hw1 n hxn hn
  have h2 : 1 ≤ (T / l) ^ (w / (w + 1)) :=
    one_le_rpow ((one_le_div hl).mpr hlT) (by positivity)
  have h3 := loglogTerm_nonneg l hw0
  nlinarith

/-- One constant serves all `0 < l ≤ 2`: `7 * (T/l)^(1/2)` when `w = 1`. -/
theorem lemma13_one (h : Grows T l 1 x) (hT : 0 < T) (hl : 0 < l) (hl2 : l ≤ 2)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : x n ≤ T) :
    (n : ℝ) ≤ 3 * √(T / l) + 3 := by
  have h1 := lemma13_sharp h hT hl one_pos le_rfl n hn hn1
  have h2 : loglogTerm l 1 = 0 := by
    have : logb 2 l ≤ 1 := by
      rw [logb_le_iff_le_rpow (by norm_num) hl]; simpa using hl2
    simp [loglogTerm, max_eq_left this]
  rw [h2] at h1
  rw [sqrt_eq_rpow]
  norm_num at h1 ⊢
  linarith

/-- With one constant for all `l ≤ T` the conjecture is false, already for `w = 1`. -/
theorem not_uniform :
    ¬ ∃ C : ℝ, ∀ T l : ℝ, 3 ≤ T → 0 < l → l ≤ T → ∀ x : ℕ → ℕ, Grows T l 1 x →
      ∀ n : ℕ, 1 ≤ n → x n ≤ T → (n : ℝ) ≤ C * (T / l) ^ ((1:ℝ) / (1 + 1)) := by
  rintro ⟨C, hC⟩
  let y : ℕ → ℕ := fun n => Nat.rec 1 (fun k r => if k = 0 then 1 else (1 + r) * r) n
  have y1 : y 1 = 1 := rfl
  have ys : ∀ n, 1 ≤ n → y (n+1) = (1 + y n) * y n := by
    intro n hn
    change (if n = 0 then 1 else (1 + y n) * y n) = _
    rw [ite_eq_right (by omega)]
  have yge : ∀ n, 1 ≤ n → n ≤ y n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [y1]
    | succ n hn ih => rw [ys n hn]; nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt C
  set n := N + 3
  have hy3 : (3:ℝ) ≤ y n := by exact_mod_cast (by omega : 3 ≤ n).trans (yge n (by omega))
  have hy0 : (y n : ℝ) ≠ 0 := by linarith
  have hG : Grows (y n) (y n) 1 y := by
    refine ⟨y1, fun k hk => ?_⟩
    rw [ys k hk, rpow_one, mul_div_cancel_left₀ _ hy0]
    push_cast
    exact le_rfl
  have := hC (y n) (y n) hy3 (by linarith) le_rfl y hG n (by omega) le_rfl
  rw [div_self hy0, one_rpow] at this
  have e : ((n:ℕ):ℝ) = N + 3 := by simp [n]
  linarith

/-- The slowest admissible sequence that also satisfies `x n ≥ n`. -/
noncomputable def slow (T l w : ℝ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => if k = 0 then 1 else
      max (k + 1) ⌈(1 + (l * (slow T l w k : ℝ) / T) ^ w) * (slow T l w k : ℝ)⌉₊

lemma slow_one : slow T l w 1 = 1 := by rw [slow]; exact ite_eq_left rfl

lemma slow_succ (n : ℕ) (hn : 1 ≤ n) : slow T l w (n + 1) =
    max (n + 1) ⌈(1 + (l * (slow T l w n : ℝ) / T) ^ w) * (slow T l w n : ℝ)⌉₊ := by
  rw [slow]; exact ite_eq_right (by omega)

/-- The power of `T / l` cannot be improved: some admissible sequence is still `≤ T` at every
index `n ≤ (T/l)^(w/(w+1))`, as soon as `l ≥ 1/T`. -/
theorem order_optimal (hT : 1 ≤ T) (hl : 0 < l) (hlT : 1 ≤ l * T) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    ∃ x : ℕ → ℕ, Grows T l w x ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (T / l) ^ (w / (w + 1)) → (x n : ℝ) ≤ T := by
  have hT0 : 0 < T := by linarith
  set A := (T / l) ^ (w / (w + 1)) with hA
  have hA0 : 0 < A := by positivity
  have small : ∀ n : ℕ, (n:ℝ) ≤ A → 1 ≤ n → (1 + (l * (n:ℝ) / T) ^ w) * n ≤ n + 1 := by
    intro n hn h1
    have hn0 : (0:ℝ) < n := by exact_mod_cast h1
    have e : (l * (n:ℝ) / T) ^ w * n = (l / T) ^ w * (n:ℝ) ^ (w + 1) := by
      have : l * (n:ℝ) / T = (l / T) * n := by ring
      rw [this, mul_rpow (by positivity) hn0.le, rpow_add hn0, rpow_one]; ring
    have h2 : (n:ℝ) ^ (w+1) ≤ A ^ (w+1) := rpow_le_rpow hn0.le hn (by linarith)
    have h3 : A ^ (w+1) = (T / l) ^ w := by
      rw [hA, ← rpow_mul (by positivity)]; congr 1; field_simp
    have h4 : (l / T) ^ w * (T / l) ^ w = 1 := by
      rw [← mul_rpow (by positivity) (by positivity)]
      have : l / T * (T / l) = 1 := by field_simp
      rw [this, one_rpow]
    have h5 : (l * (n:ℝ) / T) ^ w * n ≤ 1 := by
      rw [h3] at h2
      calc _ = (l / T) ^ w * (n:ℝ) ^ (w + 1) := e
        _ ≤ (l / T) ^ w * (T / l) ^ w := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 := h4
    linarith
  have hAT : A ≤ T := by
    have h1 : T / l ≤ T ^ (2:ℝ) := by
      rw [div_le_iff₀ hl, rpow_two]; nlinarith
    calc A ≤ (T ^ (2:ℝ)) ^ (w / (w + 1)) := rpow_le_rpow (by positivity) h1 (by positivity)
      _ = T ^ (2 * (w / (w + 1))) := by rw [rpow_mul hT0.le]
      _ ≤ T ^ (1:ℝ) := by
          apply rpow_le_rpow_of_exponent_le hT
          rw [← mul_div_assoc, div_le_one (by linarith)]; linarith
      _ = T := rpow_one T
  have eq_self : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ A → slow T l w n = n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; exact slow_one
    | succ n hn ih =>
      intro hA'
      push_cast at hA'
      have hnA : (n:ℝ) ≤ A := by linarith
      rw [slow_succ n hn, ih hnA]
      apply max_eq_left
      rw [Nat.ceil_le]
      push_cast
      exact small n hnA hn
  refine ⟨slow T l w, ⟨slow_one, fun n hn => ?_⟩, fun n hn hnA => ?_⟩
  · rw [slow_succ n hn]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast le_max_right _ _
  · rw [eq_self n hn hnA]; exact hnA.trans hAT

end EpisodeCount

#print axioms EpisodeCount.lemma13_sharp
#print axioms EpisodeCount.conjecture_true
#print axioms EpisodeCount.not_uniform
#print axioms EpisodeCount.order_optimal
