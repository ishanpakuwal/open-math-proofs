import Mathlib

/-!
# Rooted trees with exactly three or four distinct level eigenvalues
(Question 1 of Dossou-Olory, arXiv 2309.11194, the cases k = 3 and k = 4)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed.
-/

open Finset

namespace LevelSpec

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the level matrix -/
def lev (l : V → ℕ) : Matrix V V ℝ := Matrix.of fun u v => |(l u : ℝ) - l v|

lemma lev_herm (l : V → ℕ) : (lev l).IsHermitian := Matrix.IsHermitian.ext fun u v => by simp [lev, abs_sub_comm]

/-- number of vertices on level `i` -/
def num (l : V → ℕ) (i : ℕ) : ℕ := #(univ.filter fun v => l v = i)

/-- the eigenvalue equations for a vector which only depends on the level -/
def Lev (n : ℕ → ℕ) (h : ℕ) (μ : ℝ) (y : ℕ → ℝ) : Prop := ∀ i ≤ h, μ * y i = ∑ j ∈ range (h + 1), |(i : ℝ) - j| * (n j * y j)

/-- `μ` is a double eigenvalue on the level side -/
def Dbl (n : ℕ → ℕ) (h : ℕ) (μ : ℝ) : Prop := ∃ v w : ℕ → ℝ, Lev n h μ v ∧ Lev n h μ w ∧ v 0 = 1 ∧ v 1 = 0 ∧ w 0 = 0 ∧ w 1 = 1

section Algebra
variable {n : ℕ → ℕ} {h : ℕ} {μ : ℝ}

lemma Lev.comb {y z : ℕ → ℝ} (hy : Lev n h μ y) (hz : Lev n h μ z) (a b : ℝ) : Lev n h μ fun i => a * y i + b * z i := by
  intro i hi
  have : ∑ j ∈ range (h + 1), |(i : ℝ) - j| * (n j * (a * y j + b * z j)) = a * (∑ j ∈ range (h + 1), |(i : ℝ) - j| * (n j * y j)) + b * ∑ j ∈ range (h + 1), |(i : ℝ) - j| * (n j * z j) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [this, ← hy i hi, ← hz i hi]; ring

/-- second differences -/
lemma second (g : ℕ → ℝ) {i : ℕ} (hi : i + 1 < h) :
    (∑ j ∈ range (h + 1), |((i + 2 : ℕ) : ℝ) - j| * g j) - 2 * (∑ j ∈ range (h + 1), |((i + 1 : ℕ) : ℝ) - j| * g j) + ∑ j ∈ range (h + 1), |(i : ℝ) - j| * g j = 2 * g (i + 1) := by
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  have : ∀ j ∈ range (h + 1), |((i + 2 : ℕ) : ℝ) - j| * g j - 2 * (|((i + 1 : ℕ) : ℝ) - j| * g j) + |(i : ℝ) - j| * g j = if j = i + 1 then 2 * g j else 0 := by
    intro j _
    push_cast
    rcases lt_trichotomy j (i + 1) with hj | hj | hj
    · have : (j : ℝ) ≤ i := by exact_mod_cast Nat.lt_succ_iff.mp hj
      rw [if_neg hj.ne, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · subst hj; rw [if_pos rfl]; push_cast
      rw [show (i : ℝ) + 2 - (i + 1) = 1 by ring, show (i : ℝ) + 1 - (i + 1) = 0 by ring, show (i : ℝ) - (i + 1) = -1 by ring]; simp; ring
    · have : (i : ℝ) + 2 ≤ j := by exact_mod_cast hj
      rw [if_neg hj.ne', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  rw [sum_congr rfl this, sum_ite_eq', if_pos (by simp; omega)]

lemma Lev.rec {y : ℕ → ℝ} (hy : Lev n h μ y) {i : ℕ} (hi : i + 1 < h) : μ * (y (i + 2) - 2 * y (i + 1) + y i) = 2 * (n (i + 1) * y (i + 1)) := by
  rw [← second (fun j => (n j : ℝ) * y j) hi, ← hy (i + 2) (by omega), ← hy (i + 1) (by omega), ← hy i (by omega)]; ring

lemma Lev.zero (hμ : μ ≠ 0) {y : ℕ → ℝ} (hy : Lev n h μ y) (h0 : y 0 = 0) (h1 : y 1 = 0) : ∀ i ≤ h, y i = 0 := by
  have key : ∀ i, (i ≤ h → y i = 0) ∧ (i + 1 ≤ h → y (i + 1) = 0) := by
    intro i
    induction i with
    | zero => exact ⟨fun _ => h0, fun _ => h1⟩
    | succ i ih =>
      refine ⟨ih.2, fun hi => ?_⟩
      have := hy.rec (i := i) (by omega)
      rw [ih.1 (by omega), ih.2 (by omega)] at this
      simpa [hμ] using this
  exact fun i hi => (key i).1 hi

/-- `D_h N` is injective -/
lemma lev_inj (h1 : 1 ≤ h) (hn : ∀ i ≤ h, n i ≠ 0) {y : ℕ → ℝ} (hy : ∀ i ≤ h, ∑ j ∈ range (h + 1), |(i : ℝ) - j| * (n j * y j) = 0) : ∀ i ≤ h, y i = 0 := by
  have hn' : ∀ i ≤ h, (n i : ℝ) ≠ 0 := fun i hi => by exact_mod_cast hn i hi
  have mid : ∀ i, 1 ≤ i → i < h → y i = 0 := by
    intro i hi hi'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have := second (fun j => (n j : ℝ) * y j) (h := h) (i := k) hi'
    simp only [hy (k + 2) (by omega), hy (k + 1) (by omega), hy k (by omega)] at this
    have : (n (k + 1) : ℝ) * y (k + 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (hn' _ (by omega))
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have top : y h = 0 := by
    have := hy 0 (by omega)
    rw [sum_eq_single h] at this
    · simpa [hh, hn' h le_rfl] using this
    · intro j hj hjh
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · rw [mid j hj0 (by simp at hj; omega)]; ring
    · intro hj; simp at hj
  have bot : y 0 = 0 := by
    have := hy h le_rfl
    rw [sum_eq_single 0] at this
    · simpa [hh, hn' 0 (by omega)] using this
    · intro j hj hj0
      rcases Nat.lt_or_ge j h with hj' | hj'
      · rw [mid j (by omega) hj']; ring
      · have : j = h := by simp at hj; omega
        rw [this]; simp
    · intro hj; simp at hj
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact bot
  · rcases hi.lt_or_eq with h' | rfl
    · exact mid i h0 h'
    · exact top

/-! ### Which profiles have double eigenvalues -/

/-- Lemma 2: for depth 2 only `(1,4,1)` -/
lemma dbl2 (hn0 : n 0 = 1) (hμ : μ ≠ 0) (hd : Dbl n 2 μ) : n 1 = 4 ∧ n 2 = 1 := by
  obtain ⟨v, w, hv, hw, v0, v1, w0, w1⟩ := hd
  have a0 := hv 0 (by omega); have a1 := hv 1 (by omega); have a2 := hv 2 (by omega)
  have b0 := hw 0 (by omega); have b1 := hw 1 (by omega); have b2 := hw 2 (by omega)
  simp only [sum_range_succ, range_zero, sum_empty, v0, v1, w0, w1, hn0] at a0 a1 a2 b0 b1 b2
  norm_num at a0 a1 a2 b0 b1 b2
  have hm : μ = -2 := by linarith
  subst hm
  have hv2 : v 2 = -1 := by linarith
  rw [hv2] at a0
  have h2 : (n 2 : ℝ) = 1 := by linarith
  rw [h2] at b1
  have h1 : (n 1 : ℝ) = 4 := by linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma dbl2' (h0 : n 0 = 1) (h1 : n 1 = 4) (h2 : n 2 = 1) : Dbl n 2 (-2) := by
  refine ⟨fun i => if i = 0 then 1 else if i = 1 then 0 else -1, fun i => if i = 0 then 0 else if i = 1 then 1 else -2, ?_, ?_, by simp, by simp, by simp, by simp⟩ <;>
  · intro i hi
    interval_cases i <;> simp [sum_range_succ, h0, h1, h2] <;> norm_num

/-- Lemma 3: never for depth 3 -/
lemma dbl3 (hn0 : n 0 = 1) (hn : ∀ i ≤ 3, n i ≠ 0) (hμ : μ < 0) (hd : Dbl n 3 μ) : False := by
  obtain ⟨v, w, hv, hw, v0, v1, w0, w1⟩ := hd
  have a0 := hv 0 (by omega); have a1 := hv 1 (by omega); have a2 := hv 2 (by omega); have a3 := hv 3 (by omega)
  have b0 := hw 0 (by omega); have b1 := hw 1 (by omega); have b2 := hw 2 (by omega); have b3 := hw 3 (by omega)
  simp only [sum_range_succ, range_zero, sum_empty, v0, v1, w0, w1, hn0] at a0 a1 a2 a3 b0 b1 b2 b3
  norm_num at a0 a1 a2 a3 b0 b1 b2 b3
  have hA : 1 ≤ n 1 := Nat.one_le_iff_ne_zero.mpr (hn 1 (by omega))
  have hB : 1 ≤ n 2 := Nat.one_le_iff_ne_zero.mpr (hn 2 (by omega))
  have hC : 1 ≤ n 3 := Nat.one_le_iff_ne_zero.mpr (hn 3 (by omega))
  have hv2 : v 2 = -1 := mul_left_cancel₀ hμ.ne (by linarith)
  rw [hv2] at a0 a1 a3
  have eB : 2 * μ = -(n 2 : ℝ) - 3 := by linarith
  have eC : (n 3 : ℝ) * (2 * μ + 6) = -μ * (μ + 2) := by
    have h1 : μ * v 3 = 2 * μ + 6 := by linarith
    have h2 : (n 3 : ℝ) * v 3 = -2 - μ := by linarith
    linear_combination (-(n 3 : ℝ)) * h1 + μ * h2
  have hw3 : w 3 = -3 := mul_left_cancel₀ hμ.ne (by linarith)
  rw [hw3] at b0 b1 b2
  have eA : (n 1 : ℝ) = -3 * n 3 - 2 * μ := by linarith
  -- in integers
  have eA' : (n 1 : ℤ) = -3 * n 3 + n 2 + 3 := by have : (n 1 : ℝ) = -3 * n 3 + n 2 + 3 := by linarith
                                                  exact_mod_cast this
  have eC' : 4 * (n 3 : ℤ) * (n 2 - 3) = (n 2 + 3) * (n 2 - 1) := by
    have hm : μ = (-(n 2 : ℝ) - 3) / 2 := by linarith
    rw [hm] at eC
    have : 4 * (n 3 : ℝ) * (n 2 - 3) = (n 2 + 3) * (n 2 - 1) := by linear_combination (-4) * eC
    exact_mod_cast this
  generalize n 1 = a at *; generalize n 2 = b at *; generalize n 3 = c at *
  -- `(b-3)` divides `12`
  have h3 : (b : ℤ) ≤ 15 := by
    have hd : ((b : ℤ) - 3) ∣ 12 := ⟨4 * c - b - 5, by linear_combination -eC'⟩
    have := Int.le_of_dvd (by norm_num) hd; omega
  have h4 : b ≤ 15 := by exact_mod_cast h3
  interval_cases b <;> omega

/-- Lemma 4: two double eigenvalues for depth 4 only for `(1,1,6,1,1)` -/
lemma dbl4 (hn0 : n 0 = 1) (hn : ∀ i ≤ 4, n i ≠ 0) {ν : ℝ} (hμ : μ < 0) (hν : ν < 0) (hne : μ ≠ ν) (hd : Dbl n 4 μ) (hd' : Dbl n 4 ν) :
    n 1 = 1 ∧ n 2 = 6 ∧ n 3 = 1 ∧ n 4 = 1 := by
  -- consequences of one double eigenvalue
  have one : ∀ μ : ℝ, μ < 0 → Dbl n 4 μ → ((n 2 : ℝ) + 3 + 2 * μ + 3 * n 4) * μ = - (8 * n 4) ∧ ((n 3 : ℝ) * 3 + 2 * μ + n 1 + 8 * n 4) * μ = - (8 * n 3 * n 4) ∧
      μ * (-3 * μ - 2 * n 1 - 4 * n 4) = n 2 * (2 * n 1 + 2 * μ) := by
    rintro μ hμ ⟨v, w, hv, hw, v0, v1, w0, w1⟩
    have a0 := hv 0 (by omega); have a1 := hv 1 (by omega); have a2 := hv 2 (by omega); have a3 := hv 3 (by omega); have a4 := hv 4 (by omega)
    have b0 := hw 0 (by omega); have b1 := hw 1 (by omega); have b2 := hw 2 (by omega); have b3 := hw 3 (by omega); have b4 := hw 4 (by omega)
    simp only [sum_range_succ, range_zero, sum_empty, v0, v1, w0, w1, hn0] at a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    norm_num at a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    have hv2 : v 2 = -1 := mul_left_cancel₀ hμ.ne (by linarith)
    have hw4 : w 4 = -4 := mul_left_cancel₀ hμ.ne (by linarith)
    rw [hv2] at a0 a1 a3 a4
    rw [hw4] at b0 b1 b2 b3
    refine ⟨?_, ?_, ?_⟩
    · have h1 : μ * v 4 = 8 + 3 * μ := by linarith
      have h2 : (n 4 : ℝ) * v 4 = -(n 2 : ℝ) - 3 - 2 * μ := by linarith
      linear_combination μ * h2 - (n 4 : ℝ) * h1
    · have h1 : μ * w 3 = -3 * μ - 8 * n 4 := by linarith
      have h2 : (n 3 : ℝ) * w 3 = 2 * μ + n 1 + 8 * n 4 := by linarith
      linear_combination (n 3 : ℝ) * h1 - μ * h2
    · have h1 : μ * w 2 = 2 * n 1 + 2 * μ := by linarith
      have h2 : (n 2 : ℝ) * w 2 = -3 * μ - 2 * n 1 - 4 * n 4 := by linarith
      linear_combination (n 2 : ℝ) * h1 - μ * h2
  obtain ⟨p1, p2, p3⟩ := one μ hμ hd; obtain ⟨q1, q2, q3⟩ := one ν hν hd'
  have hs : μ - ν ≠ 0 := sub_ne_zero.mpr hne
  have hD : (n 4 : ℝ) ≠ 0 := by exact_mod_cast hn 4 (by omega)
  have e1 : μ * ν = 4 * n 4 := mul_left_cancel₀ hs (by linear_combination (ν * p1 - μ * q1) / 2)
  have e2 : (n 3 : ℝ) = 1 := by
    have : (n 4 : ℝ) * (n 3 - 1) = 0 := mul_left_cancel₀ hs (by linear_combination (ν * p2 - μ * q2) / (-8) + (μ - ν) / 4 * e1)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hD
    · linarith
  rw [e2] at p2 q2
  have e3 : (n 1 : ℝ) + 3 + 8 * n 4 = -2 * (μ + ν) := mul_left_cancel₀ hs (by linear_combination p2 - q2)
  have e4 : (n 2 : ℝ) + 3 + 3 * n 4 = -2 * (μ + ν) := mul_left_cancel₀ hs (by linear_combination p1 - q1)
  have e5 : -3 * (μ + ν) - 2 * n 1 - 4 * n 4 = 2 * n 2 := mul_left_cancel₀ hs (by linear_combination p3 - q3)
  have e6 : (n 1 : ℝ) * n 2 = 6 * n 4 := mul_left_cancel₀ hs (by linear_combination (ν * p3 - μ * q3) / 2 + 3 / 2 * (μ - ν) * e1)
  have f3 : 3 * (n 1 : ℤ) + 9 + 24 * n 4 = 4 * n 1 + 8 * n 4 + 4 * n 2 := by
    have : 3 * (n 1 : ℝ) + 9 + 24 * n 4 = 4 * n 1 + 8 * n 4 + 4 * n 2 := by linarith
    exact_mod_cast this
  have f4 : (n 1 : ℤ) + 8 * n 4 = n 2 + 3 * n 4 := by
    have : (n 1 : ℝ) + 8 * n 4 = n 2 + 3 * n 4 := by linarith
    exact_mod_cast this
  have f6 : (n 1 : ℤ) * n 2 = 6 * n 4 := by exact_mod_cast e6
  have h3 : n 3 = 1 := by exact_mod_cast e2
  have h4 : (n 4 : ℤ) ≠ 0 := by exact_mod_cast hn 4 (by omega)
  have h1 := hn 1 (by omega)
  omega

lemma dbl4' (h0 : n 0 = 1) (h1 : n 1 = 1) (h2 : n 2 = 6) (h3 : n 3 = 1) (h4 : n 4 = 1) {s : ℝ} (hs : s ^ 2 = 5) : Dbl n 4 (-3 + s) := by
  refine ⟨fun i => if i = 0 then 1 else if i = 1 then 0 else if i = 2 then -1 else if i = 3 then 3 * s + 7 else -2 * s - 3,
    fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then (1 - s) / 2 else if i = 3 then 2 * s + 3 else -4, ?_, ?_, by simp, by simp, by simp, by simp⟩ <;>
  · intro i hi
    interval_cases i <;> simp [sum_range_succ, h0, h1, h2, h3, h4] <;> norm_num <;>
    first | (ring1) | (linear_combination hs) | (linear_combination 2 * hs) | (linear_combination 3 * hs) | (linear_combination (-2) * hs) | (linear_combination (-1/2) * hs) | (linear_combination (1/2) * hs) | (linear_combination (-1) * hs) | (linear_combination (-3) * hs)

/-- paths have no double eigenvalue -/
lemma dbl_path (h2 : 2 ≤ h) (hn : ∀ i ≤ h, n i = 1) (hμ : μ < 0) (hd : Dbl n h μ) : False := by
  obtain ⟨-, w, -, hw, -, -, w0, w1⟩ := hd
  have e : ∀ i ≤ h, μ * w i = ∑ j ∈ range (h + 1), |(i : ℝ) - j| * w j := fun i hi => by
    rw [hw i hi]; exact sum_congr rfl fun j hj => by rw [hn j (by simp at hj; omega)]; ring
  have E0 : ∑ j ∈ range (h + 1), (j : ℝ) * w j = 0 := by
    have := e 0 (by omega); rw [w0, mul_zero] at this; rw [this]
    exact sum_congr rfl fun j _ => by rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]
  have E1 : μ = - ∑ j ∈ range (h + 1), w j := by
    have := e 1 (by omega); rw [w1, mul_one] at this; rw [this]
    have h' : ∑ j ∈ range (h + 1), |((1 : ℕ) : ℝ) - j| * w j = ∑ j ∈ range (h + 1), ((j : ℝ) * w j - w j) := sum_congr rfl fun j _ => by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [w0]; ring
      · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
        rw [Nat.cast_one, abs_of_nonpos (by linarith)]; ring
    rw [h', sum_sub_distrib, E0]; ring
  have Eh : w h = -h := by
    have := e h le_rfl
    have h' : ∑ j ∈ range (h + 1), |(h : ℝ) - j| * w j = ∑ j ∈ range (h + 1), (h * w j - (j : ℝ) * w j) := sum_congr rfl fun j hj => by
      have : (j : ℝ) ≤ h := by exact_mod_cast (by simp at hj; omega : j ≤ h)
      rw [abs_of_nonneg (by linarith)]; ring
    rw [h', sum_sub_distrib, E0, ← mul_sum] at this
    exact mul_left_cancel₀ hμ.ne (by rw [this]; linear_combination (h : ℝ) * E1)
  set c := 1 + 1 / μ with hc
  have hc1 : c < 1 := by have := one_div_neg.mpr hμ; linarith
  have R : ∀ i, i + 1 < h → w (i + 2) = 2 * c * w (i + 1) - w i := fun i hi => by
    have := hw.rec hi
    rw [hn (i + 1) (by omega)] at this
    refine mul_left_cancel₀ hμ.ne ?_
    have hcμ : μ * c = μ + 1 := by rw [hc, mul_add, mul_one, mul_one_div_cancel hμ.ne]
    push_cast at this; linear_combination this - 2 * w (i + 1) * hcμ
  rcases lt_or_ge (-1) c with hc2 | hc2
  · -- trigonometric case
    have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc2.le hc1.le
    set θ := Real.arccos c
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hc1) (by
      refine lt_of_le_of_ne (Real.arccos_le_pi c) fun h => ?_
      have : Real.cos θ = -1 := by rw [show θ = Real.pi from h, Real.cos_pi]
      rw [hcos] at this; linarith)
    have key : ∀ i, (i ≤ h → Real.sin θ * w i = Real.sin (i * θ)) ∧ (i + 1 ≤ h → Real.sin θ * w (i + 1) = Real.sin ((i + 1 : ℕ) * θ)) := by
      intro i
      induction i with
      | zero => exact ⟨fun _ => by simp [w0], fun _ => by simp [w1]⟩
      | succ i ih =>
        refine ⟨ih.2, fun hi => ?_⟩
        rw [R i (by omega)]
        have h1 := ih.1 (by omega); have h2 := ih.2 (by omega)
        have e1 : Real.sin (((i + 1 + 1 : ℕ) : ℝ) * θ) = Real.sin ((i + 1 : ℕ) * θ) * Real.cos θ + Real.cos ((i + 1 : ℕ) * θ) * Real.sin θ := by
          rw [← Real.sin_add]; congr 1; push_cast; ring
        have e2 : Real.sin ((i : ℝ) * θ) = Real.sin ((i + 1 : ℕ) * θ) * Real.cos θ - Real.cos ((i + 1 : ℕ) * θ) * Real.sin θ := by
          rw [← Real.sin_sub]; congr 1; push_cast; ring
        rw [e1]; rw [e2] at h1; rw [hcos] at h1 ⊢; linear_combination 2 * c * h2 - h1
    have bound : ∀ i : ℕ, 2 ≤ i → |Real.sin (i * θ)| < i * Real.sin θ := by
      have hcl : |c| < 1 := abs_lt.mpr ⟨hc2, hc1⟩
      have hle : ∀ i : ℕ, |Real.sin (i * θ)| ≤ i * Real.sin θ := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          have : Real.sin (((i + 1 : ℕ) : ℝ) * θ) = Real.sin (i * θ) * Real.cos θ + Real.cos (i * θ) * Real.sin θ := by
            rw [← Real.sin_add]; congr 1; push_cast; ring
          rw [this]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hsin]
          have := Real.abs_cos_le_one θ; have := Real.abs_cos_le_one (i * θ); have := abs_nonneg (Real.sin (i * θ))
          push_cast; nlinarith
      intro i hi
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      have : Real.sin (((i + 2 : ℕ) : ℝ) * θ) = Real.sin ((i + 1 : ℕ) * θ) * Real.cos θ + Real.cos ((i + 1 : ℕ) * θ) * Real.sin θ := by
        rw [← Real.sin_add]; congr 1; push_cast; ring
      rw [this, hcos]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, abs_mul, abs_of_pos hsin]
      have h1 := hle (i + 1)
      have h2 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((i + 1 : ℕ) * θ)) hsin.le
      have h3 : |Real.sin ((i + 1 : ℕ) * θ)| * |c| < (i + 1 : ℕ) * Real.sin θ := by
        have hp : 0 < ((i + 1 : ℕ) : ℝ) * Real.sin θ := mul_pos (by positivity) hsin
        calc _ ≤ ((i + 1 : ℕ) * Real.sin θ) * |c| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ < _ := by nlinarith
      push_cast at h3 ⊢; push_cast at h2; linarith
    have h1 := bound h h2
    rw [← (key h).1 le_rfl, Eh, abs_mul, abs_neg, abs_of_pos hsin, abs_of_nonneg (Nat.cast_nonneg h)] at h1
    linarith
  · -- `c ≤ -1`
    have key : ∀ i, (i + 1 ≤ h → (-1) ^ i * w (i + 1) - (-1) ^ (i + 1) * w i ≥ 1 ∧ (-1) ^ i * w (i + 1) ≥ i + 1) := by
      intro i
      induction i with
      | zero => intro _; simp [w0, w1]
      | succ i ih =>
        intro hi
        obtain ⟨h1, h2⟩ := ih (by omega)
        rw [R i (by omega)]
        set z := (-1 : ℝ) ^ i * w (i + 1) with hz
        have e1 : (-1 : ℝ) ^ (i + 1) * (2 * c * w (i + 1) - w i) = -2 * c * z - (-1) ^ (i + 1) * w i := by rw [hz]; ring
        have e2 : (-1 : ℝ) ^ (i + 1 + 1) * w (i + 1) = z := by rw [hz]; ring
        rw [e1, e2]
        have hz0 : 0 ≤ z := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
        have : -2 * c * z ≥ 2 * z := by nlinarith
        push_cast; constructor <;> linarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rcases hc2.lt_or_eq with hc3 | hc3
    · -- strict growth
      obtain ⟨h1, h2⟩ := key m (by omega)
      have e1 : (-1 : ℝ) ^ (m + 1) * w (m + 2) = -2 * c * ((-1) ^ m * w (m + 1)) - (-1) ^ (m + 1) * w m := by rw [R m (by omega)]; ring
      have h3 : (m : ℝ) + 2 < (-1 : ℝ) ^ (m + 1) * w (m + 2) := by
        rw [e1]
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      rw [Eh] at h3
      rcases neg_one_pow_eq_or ℝ (m + 1) with h | h <;> rw [h] at h3 <;> push_cast at h3 <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · have cl : ∀ i, (i ≤ m + 2 → w i = (-1) ^ (i + 1) * i) ∧ (i + 1 ≤ m + 2 → w (i + 1) = (-1) ^ (i + 2) * (i + 1 : ℕ)) := by
        intro i
        induction i with
        | zero => exact ⟨fun _ => by simp [w0], fun _ => by simp [w1]⟩
        | succ i ih =>
          refine ⟨ih.2, fun hi => ?_⟩
          rw [R i (by omega), ih.1 (by omega), ih.2 (by omega), hc3]; push_cast; ring
      have sq : ∀ N : ℕ, ∑ j ∈ range (N + 1), (j : ℝ) * ((-1) ^ (j + 1) * j) = (-1) ^ (N + 1) * (N * (N + 1) / 2) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
      rw [sum_congr rfl fun j hj => by rw [(cl j).1 (by simp at hj; omega)], sq] at E0
      have : ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) + 1) / 2 ≠ 0 := by positivity
      exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) this) E0

end Algebra

/-! ### From the matrix to the levels -/

section Mat
variable (l : V → ℕ) (h : ℕ)

omit [DecidableEq V] in
lemma sum_level (hle : ∀ v, l v ≤ h) (g : ℕ → ℝ) : ∑ v, g (l v) = ∑ j ∈ range (h + 1), num l j * g j := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (h + 1)) (g := l) (fun v _ => by simp; have := hle v; omega)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, nsmul_eq_mul]; rfl

variable {l h}

/-- eigenvectors for nonzero eigenvalues only depend on the level -/
lemma to_level (hle : ∀ v, l v ≤ h) (hsur : ∀ i ≤ h, ∃ v, l v = i) {μ : ℝ} (hμ : μ ≠ 0) {f : V → ℝ} (hf : (lev l).mulVec f = μ • f) :
    ∃ y, (∀ v, f v = y (l v)) ∧ Lev (num l) h μ y := by
  let y : ℕ → ℝ := fun i => (∑ v, |(i : ℝ) - l v| * f v) / μ
  have hy : ∀ v, f v = y (l v) := fun v => by
    have := congrFun hf v
    simp only [Matrix.mulVec, dotProduct, lev, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at this
    change f v = (∑ w, |((l v : ℕ) : ℝ) - l w| * f w) / μ
    rw [this]; field_simp
  refine ⟨y, hy, fun i _ => ?_⟩
  have : μ * y i = ∑ v, |(i : ℝ) - l v| * f v := by change μ * (_ / μ) = _; field_simp
  rw [this, sum_congr rfl fun v _ => by rw [hy v], sum_level l h hle fun j => |(i : ℝ) - j| * y j]
  exact sum_congr rfl fun j _ => by ring

lemma of_level (hle : ∀ v, l v ≤ h) {μ : ℝ} {y : ℕ → ℝ} (hy : Lev (num l) h μ y) : (lev l).mulVec (fun v => y (l v)) = μ • fun v => y (l v) := by
  ext v
  simp only [Matrix.mulVec, dotProduct, lev, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [hy _ (hle v), sum_level l h hle fun j => |(l v : ℝ) - j| * y j]
  exact sum_congr rfl fun j _ => by ring

variable (l) in
/-- the eigenvalues, listed with multiplicity -/
noncomputable def ev : V → ℝ := (lev_herm l).eigenvalues

variable (l) in
/-- an orthonormal basis of eigenvectors -/
noncomputable def ba (i : V) : V → ℝ := ((lev_herm l).eigenvectorBasis i).ofLp

lemma ba_eq (i : V) : (lev l).mulVec (ba l i) = ev l i • ba l i := (lev_herm l).mulVec_eigenvectorBasis i

lemma ba_dot (i j : V) : ∑ v, ba l i v * ba l j v = if i = j then 1 else 0 := by
  have := (orthonormal_iff_ite.mp (lev_herm l).eigenvectorBasis.orthonormal) i j
  rw [← this, PiLp.inner_apply]
  exact sum_congr rfl fun v _ => by simp only [ba, RCLike.inner_apply, conj_trivial]; ring

lemma ba_indep {s : Finset V} {c : V → ℝ} (h : ∀ v, ∑ i ∈ s, c i * ba l i v = 0) : ∀ i ∈ s, c i = 0 := by
  intro i hi
  have : ∑ v, (∑ j ∈ s, c j * ba l j v) * ba l i v = c i := by
    simp only [sum_mul]; rw [sum_comm]
    rw [sum_congr rfl fun j _ => by rw [sum_congr rfl fun v _ => by rw [mul_assoc], ← mul_sum, ba_dot]]
    simp [hi]
  rw [← this]; exact sum_eq_zero fun v _ => by rw [h v, zero_mul]

lemma ba_expand (f : V → ℝ) (v : V) : f v = ∑ i, (∑ w, f w * ba l i w) * ba l i v := by
  have := congrArg (fun z : EuclideanSpace ℝ V => z.ofLp v) ((lev_herm l).eigenvectorBasis.sum_repr (WithLp.toLp 2 f)).symm
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at this
  rw [this]
  refine sum_congr rfl fun i _ => ?_
  rw [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply]; rfl

/-- an eigenvector is a combination of the basis vectors with the same eigenvalue -/
lemma expand_eig {μ : ℝ} {f : V → ℝ} (hf : (lev l).mulVec f = μ • f) (i : V) (hi : ev l i ≠ μ) : ∑ w, f w * ba l i w = 0 := by
  have h1 : ∑ w, (lev l).mulVec f w * ba l i w = ∑ w, f w * (lev l).mulVec (ba l i) w := by
    simp only [Matrix.mulVec, dotProduct, sum_mul, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have : lev l b a = lev l a b := by simp [lev, abs_sub_comm]
    rw [this]; ring
  rw [hf, ba_eq] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have h2 : (μ - ev l i) * ∑ w, f w * ba l i w = 0 := by
    rw [sub_mul, mul_sum, mul_sum, sub_eq_zero]
    rw [sum_congr rfl fun w _ => (mul_assoc μ (f w) (ba l i w)).symm, h1]
    exact sum_congr rfl fun w _ => by ring
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hi.symm)

/-- multiplicity -/
noncomputable def mult (l : V → ℕ) (μ : ℝ) : ℕ := #(univ.filter fun i => ev l i = μ)

/-- Lemma 1: nonzero eigenvalues have multiplicity at most two -/
lemma mult_le (hle : ∀ v, l v ≤ h) (hsur : ∀ i ≤ h, ∃ v, l v = i) {μ : ℝ} (hμ : μ ≠ 0) : mult l μ ≤ 2 := by
  set s := univ.filter fun i => ev l i = μ with hs
  have hy : ∀ i : s, ∃ y, (∀ v, ba l i v = y (l v)) ∧ Lev (num l) h μ y := fun i => to_level hle hsur hμ (by rw [ba_eq, (mem_filter.mp i.2).2])
  choose y hy1 hy2 using hy
  let F : (s → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := { toFun := fun c a => ∑ i, c i * y i a.val, map_add' := fun c d => by ext a; simp [add_mul, sum_add_distrib], map_smul' := fun r c => by ext a; simp [mul_sum, mul_assoc] }
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hL : Lev (num l) h μ fun a => ∑ i, c i * y i a := by
      intro a ha
      simp only [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have := hy2 i a ha
      rw [show μ * (c i * y i a) = c i * (μ * y i a) by ring, this, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have hz := hL.zero hμ (congrFun hc 0) (congrFun hc 1)
    have hz' : ∀ v, ∑ i ∈ s, (if hi : i ∈ s then c ⟨i, hi⟩ else 0) * ba l i v = 0 := fun v => by
      rw [← sum_attach s, ← hz (l v) (hle v)]
      exact sum_congr rfl fun i _ => by rw [dif_pos i.2, hy1]
    ext i
    have := ba_indep hz' i i.2
    rw [dif_pos i.2] at this; exact this
  have := LinearMap.finrank_le_finrank_of_injective hF
  simpa [mult] using this

lemma dbl_of_mult (hle : ∀ v, l v ≤ h) (hsur : ∀ i ≤ h, ∃ v, l v = i) {μ : ℝ} (hμ : μ ≠ 0) (hm : 2 ≤ mult l μ) : Dbl (num l) h μ := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < mult l μ by omega)
  obtain ⟨y, y1, y2⟩ := to_level hle hsur hμ (by rw [ba_eq, (mem_filter.mp hi).2])
  obtain ⟨z, z1, z2⟩ := to_level hle hsur hμ (by rw [ba_eq, (mem_filter.mp hj).2])
  have hd : y 0 * z 1 - y 1 * z 0 ≠ 0 := by
    intro hd
    -- a nontrivial combination vanishes
    have key : ∀ a b : ℝ, a * y 0 + b * z 0 = 0 → a * y 1 + b * z 1 = 0 → a = 0 ∧ b = 0 := by
      intro a b h0 h1
      have := (y2.comb z2 a b).zero hμ h0 h1
      have h' := ba_indep (l := l) (s := {i, j}) (c := fun k => if k = i then a else b) (fun v => by
        rw [sum_pair hij, if_pos rfl, if_neg hij.symm, y1, z1]; exact this _ (hle v))
      have hi' := h' i (by simp); have hj' := h' j (by simp)
      simp only [if_pos] at hi'; rw [if_neg hij.symm] at hj'; exact ⟨hi', hj'⟩
    have h1 := key (z 0) (-y 0) (by ring) (by linear_combination -hd)
    have h2 := key (z 1) (-y 1) (by linear_combination hd) (by ring)
    have := key 1 0 (by linarith [h1.2]) (by linarith [h2.2])
    exact one_ne_zero this.1
  refine ⟨_, _, y2.comb z2 (z 1 / (y 0 * z 1 - y 1 * z 0)) (-y 1 / (y 0 * z 1 - y 1 * z 0)), y2.comb z2 (-z 0 / (y 0 * z 1 - y 1 * z 0)) (y 0 / (y 0 * z 1 - y 1 * z 0)), ?_, ?_, ?_, ?_⟩
  · change z 1 / _ * y 0 + -y 1 / _ * z 0 = 1; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]; ring
  · change z 1 / _ * y 1 + -y 1 / _ * z 1 = 0; ring
  · change -z 0 / _ * y 0 + y 0 / _ * z 0 = 0; ring
  · change -z 0 / _ * y 1 + y 0 / _ * z 1 = 1; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]; ring

lemma mult_of_dbl (h1 : 1 ≤ h) (hle : ∀ v, l v ≤ h) (hsur : ∀ i ≤ h, ∃ v, l v = i) {μ : ℝ} (hd : Dbl (num l) h μ) : 2 ≤ mult l μ := by
  obtain ⟨v, w, hv, hw, v0, v1, w0, w1⟩ := hd
  by_contra hlt; push Not at hlt
  have hc : #(univ.filter fun i => ev l i = μ) ≤ 1 := by unfold mult at hlt; omega
  obtain ⟨a, ha⟩ := hsur 0 (by omega); obtain ⟨b, hb⟩ := hsur 1 h1
  have key : ∀ y, Lev (num l) h μ y → ∀ x, y (l x) = ∑ i ∈ univ.filter (fun i => ev l i = μ), (∑ w, y (l w) * ba l i w) * ba l i x := fun y hy x => by
    rw [ba_expand (l := l) (fun v => y (l v)) x, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · rw [expand_eig (of_level hle hy) i hi, zero_mul]
  haveI : Nonempty V := ⟨a⟩
  rcases card_le_one_iff_subset_singleton.mp hc with ⟨i, hi⟩
  have key' : ∀ y, Lev (num l) h μ y → ∃ t, ∀ x, y (l x) = t * ba l i x := fun y hy => by
    by_cases hi' : i ∈ univ.filter fun i => ev l i = μ
    · have : (univ.filter fun i => ev l i = μ) = {i} := subset_antisymm hi (by simpa using hi')
      exact ⟨∑ w, y (l w) * ba l i w, fun x => by rw [key y hy x, this, sum_singleton]⟩
    · have : (univ.filter fun i => ev l i = μ) = ∅ := by
        ext z; simp only [notMem_empty, iff_false]; intro hz; have := mem_singleton.mp (hi hz); exact hi' (this ▸ hz)
      exact ⟨0, fun x => by rw [key y hy x, this, sum_empty, zero_mul]⟩
  obtain ⟨t, ht⟩ := key' v hv; obtain ⟨u, hu⟩ := key' w hw
  have e1 := ht a; have e2 := ht b; have e3 := hu a; have e4 := hu b
  rw [ha, v0] at e1; rw [hb, v1] at e2; rw [ha, w0] at e3; rw [hb, w1] at e4
  have : (1 : ℝ) = 0 := by linear_combination e1 * (u * ba l i b) + (1 - 0) * e4 - e2 * (u * ba l i a)
  exact one_ne_zero this

/-- conditional negativity -/
lemma cond_neg (hle : ∀ v, l v ≤ h) {f : V → ℝ} (hf : ∑ v, f v = 0) : ∑ u, f u * (lev l).mulVec f u ≤ 0 := by
  have e : ∀ u v, |(l u : ℝ) - l v| = ∑ k ∈ range h, (((if l u ≤ k then 1 else 0) + (if l v ≤ k then 1 else 0) - 2 * ((if l u ≤ k then 1 else 0) * (if l v ≤ k then 1 else 0)) : ℝ)) := by
    have gen : ∀ a b : ℕ, a ≤ b → b ≤ h → ((b : ℝ) - a) = ∑ k ∈ range h, (((if a ≤ k then 1 else 0) + (if b ≤ k then 1 else 0) - 2 * ((if a ≤ k then 1 else 0) * (if b ≤ k then 1 else 0)) : ℝ)) := by
      intro a b hab hb
      have : ∀ k ∈ range h, (((if a ≤ k then 1 else 0) + (if b ≤ k then 1 else 0) - 2 * ((if a ≤ k then 1 else 0) * (if b ≤ k then 1 else 0)) : ℝ)) = if k ∈ Ico a b then 1 else 0 := fun k _ => by
        simp only [mem_Ico]
        by_cases h1 : a ≤ k <;> by_cases h2 : b ≤ k
        · rw [if_pos h1, if_pos h2, if_neg (by omega)]; norm_num
        · rw [if_pos h1, if_neg h2, if_pos (by omega)]; norm_num
        · omega
        · rw [if_neg h1, if_neg h2, if_neg (by omega)]; norm_num
      rw [sum_congr rfl this, ← sum_filter, show (range h).filter (fun k => k ∈ Ico a b) = Ico a b by ext k; simp; omega]
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hab]
    intro u v
    rcases le_total (l u) (l v) with hab | hab
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)), gen _ _ hab (hle v)]
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)), gen _ _ hab (hle u)]
      exact sum_congr rfl fun k _ => by ring
  have : ∑ u, f u * (lev l).mulVec f u = ∑ k ∈ range h, -2 * (∑ v, (if l v ≤ k then 1 else 0) * f v) ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, lev, Matrix.of_apply, e, sum_mul, mul_sum]
    rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have h1 : ∑ u, ∑ v, f u * (((if l u ≤ k then 1 else 0) + (if l v ≤ k then 1 else 0) - 2 * ((if l u ≤ k then 1 else 0) * (if l v ≤ k then 1 else 0))) * f v)
        = (∑ u, (if l u ≤ k then 1 else 0) * f u) * (∑ v, f v) + (∑ u, f u) * (∑ v, (if l v ≤ k then 1 else 0) * f v) - 2 * ((∑ u, (if l u ≤ k then 1 else 0) * f u) * (∑ v, (if l v ≤ k then 1 else 0) * f v)) := by
      rw [sum_mul_sum, sum_mul_sum, sum_mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun v _ => by ring
    rw [h1, hf]; ring
  rw [this]
  exact sum_nonpos fun k _ => by nlinarith [sq_nonneg (∑ v, (if l v ≤ k then 1 else 0) * f v)]

lemma one_pos_le (hle : ∀ v, l v ≤ h) : #(univ.filter fun i => 0 < ev l i) ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hi hj
  by_contra hij
  set a := ∑ v, ba l i v; set b := ∑ v, ba l j v
  obtain ⟨s, t, hst, hne⟩ : ∃ s t : ℝ, s * a + t * b = 0 ∧ (s ≠ 0 ∨ t ≠ 0) := by
    by_cases h : a = 0
    · exact ⟨1, 0, by rw [h]; ring, Or.inl one_ne_zero⟩
    · exact ⟨-b, a, by ring, Or.inr h⟩
  have hc := cond_neg hle (f := s • ba l i + t • ba l j) (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [sum_add_distrib, ← mul_sum, ← mul_sum]; exact hst)
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ba_eq, ba_eq] at hc
  have e : ∑ u, (s • ba l i + t • ba l j) u * (s • ev l i • ba l i + t • ev l j • ba l j) u = s ^ 2 * ev l i + t ^ 2 * ev l j := by
    have h1 := ba_dot (l := l) i i; have h2 := ba_dot (l := l) j j; have h3 := ba_dot (l := l) i j
    rw [if_pos rfl] at h1 h2; rw [if_neg hij] at h3
    have : ∀ u, (s • ba l i + t • ba l j) u * (s • ev l i • ba l i + t • ev l j • ba l j) u = s ^ 2 * ev l i * (ba l i u * ba l i u) + t ^ 2 * ev l j * (ba l j u * ba l j u) + (s * t * (ev l i + ev l j)) * (ba l i u * ba l j u) := fun u => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [sum_congr rfl fun u _ => this u, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h1, h2, h3]; ring
  rw [e] at hc
  rcases hne with h | h
  · have := mul_pos (pow_pos (abs_pos.mpr h) 2) hi; rw [sq_abs] at this; nlinarith [mul_nonneg (sq_nonneg t) hj.le]
  · have := mul_pos (pow_pos (abs_pos.mpr h) 2) hj; rw [sq_abs] at this; nlinarith [mul_nonneg (sq_nonneg s) hi.le]

/-- the rank is `h + 1` -/
lemma count_ne (h1 : 1 ≤ h) (hle : ∀ v, l v ≤ h) (hsur : ∀ i ≤ h, ∃ v, l v = i) : #(univ.filter fun i => ev l i ≠ 0) = h + 1 := by
  have hn : ∀ i ≤ h, num l i ≠ 0 := fun i hi => by
    obtain ⟨v, hv⟩ := hsur i hi; exact (card_pos.mpr ⟨v, by simp [hv]⟩).ne'
  -- functions of the level
  let P : (Fin (h + 1) → ℝ) →ₗ[ℝ] (V → ℝ) := { toFun := fun y v => y ⟨l v, by have := hle v; omega⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hPinj : Function.Injective P := by
    intro y z hyz; ext i; obtain ⟨v, hv⟩ := hsur i.val (by omega)
    have := congrFun hyz v
    change y ⟨l v, _⟩ = z ⟨l v, _⟩ at this
    rwa [show (⟨l v, by have := hle v; omega⟩ : Fin (h + 1)) = i from Fin.ext hv] at this
  have hrP : Module.finrank ℝ (LinearMap.range P) = h + 1 := by rw [LinearMap.finrank_range_of_inj hPinj]; simp
  have e : #(univ.filter fun i => ev l i ≠ 0) = (lev l).rank := by
    rw [(lev_herm l).rank_eq_card_non_zero_eigs, Fintype.card_subtype]; rfl
  rw [e]
  apply le_antisymm
  · rw [Matrix.rank, ← hrP]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨f, rfl⟩
    refine ⟨fun i => ∑ v, |(i.val : ℝ) - l v| * f v, ?_⟩
    ext v; simp [P, lev, Matrix.mulVec, dotProduct]
  · have hinj : Function.Injective ((lev l).mulVecLin.comp P) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      let z : ℕ → ℝ := fun i => if hi : i < h + 1 then y ⟨i, hi⟩ else 0
      have hz : ∀ v, P y v = z (l v) := fun v => by simp only [z]; rw [dif_pos (by have := hle v; omega)]; rfl
      have := lev_inj h1 hn (y := z) (fun i hi => by
        obtain ⟨v, rfl⟩ := hsur i hi
        have h' := congrFun hy v
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, lev, Matrix.of_apply, Pi.zero_apply] at h'
        rw [sum_congr rfl fun w _ => by rw [hz w], sum_level l h hle fun j => |(l v : ℝ) - j| * z j] at h'
        rw [← h']; exact sum_congr rfl fun j _ => by ring)
      ext i; have h' := this i.val (by omega); simp only [z] at h'; rw [dif_pos i.2] at h'; exact h'
    have h2 := LinearMap.finrank_range_of_inj hinj
    have h3 := Submodule.finrank_mono (LinearMap.range_comp_le_range P (lev l).mulVecLin)
    rw [h2] at h3; simpa [Matrix.rank] using h3

lemma count_pos (h1 : 1 ≤ h) (hle : ∀ v, l v ≤ h) (hsur : ∀ i ≤ h, ∃ v, l v = i) : #(univ.filter fun i => 0 < ev l i) = 1 := by
  refine le_antisymm (one_pos_le hle) ?_
  by_contra hc
  have h0 : ∀ i, ev l i ≤ 0 := fun i => by
    by_contra hi; push Not at hi
    exact hc (card_pos.mpr ⟨i, by simpa using hi⟩)
  have ht : ∑ i, ev l i = 0 := by
    have := (lev_herm l).trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag_apply, lev, Matrix.of_apply, sub_self, abs_zero, sum_const_zero] at this
    exact this.symm
  have hz := (sum_eq_zero_iff_of_nonpos fun i _ => h0 i).mp ht
  have := count_ne h1 hle hsur
  rw [filter_eq_empty_iff.mpr (fun i hi => not_not.mpr (hz i hi)), card_empty] at this; omega

/-- distinct negative eigenvalues -/
noncomputable def negs (l : V → ℕ) : Finset ℝ := (univ.image (ev l)).filter (· < 0)

lemma mem_negs {μ : ℝ} : μ ∈ negs l ↔ μ < 0 ∧ 1 ≤ mult l μ := by
  unfold negs mult; rw [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨i, -, hi⟩, h⟩; exact ⟨h, card_pos.mpr ⟨i, by simpa using hi⟩⟩
  · rintro ⟨h, h'⟩; obtain ⟨i, hi⟩ := card_pos.mp h'; exact ⟨⟨i, mem_univ i, by simpa using hi⟩, h⟩

lemma sum_negs (h1 : 1 ≤ h) (hle : ∀ v, l v ≤ h) (hsur : ∀ i ≤ h, ∃ v, l v = i) : ∑ μ ∈ negs l, mult l μ = h := by
  have a : #(univ.filter fun i => ev l i < 0) = h := by
    have h2 := count_ne h1 hle hsur; have h3 := count_pos h1 hle hsur
    have : (univ.filter fun i => ev l i ≠ 0) = (univ.filter fun i => 0 < ev l i) ∪ univ.filter fun i => ev l i < 0 := by
      ext i; simp only [mem_filter, mem_union, mem_univ, true_and]; exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
    rw [this, card_union_of_disjoint (disjoint_filter.mpr fun i _ h h' => lt_asymm h h'), h3] at h2; omega
  rw [← a, card_eq_sum_card_fiberwise (f := ev l) (t := negs l)]
  · refine sum_congr rfl fun μ hμ => ?_
    unfold mult; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ (mem_negs.mp hμ).1, h⟩, fun h => h.2⟩
  · intro i hi
    have hi' : ev l i < 0 := by simpa using hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), hi'⟩

/-- number of distinct eigenvalues -/
noncomputable def distinct (l : V → ℕ) : ℕ := (spectrum ℝ (lev l)).ncard

lemma distinct_eq : distinct l = #(univ.image (ev l)) := by
  unfold distinct
  rw [(lev_herm l).spectrum_real_eq_range_eigenvalues, ← Set.ncard_coe_finset]; congr 1; ext; simp [ev]

lemma card_V (hle : ∀ v, l v ≤ h) : Fintype.card V = ∑ j ∈ range (h + 1), num l j := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := l) (t := range (h + 1))]
  · rfl
  · intro v _; have := hle v; simp; omega

/-- the Corollary to Lemma 1: `δ = 1 + (distinct negative ones) + [not a path]` -/
lemma distinct_formula (h1 : 1 ≤ h) (hle : ∀ v, l v ≤ h) (hsur : ∀ i ≤ h, ∃ v, l v = i) :
    distinct l = 1 + #(negs l) + if ∀ i ≤ h, num l i = 1 then 0 else 1 := by
  have hn : ∀ i ≤ h, 1 ≤ num l i := fun i hi => by obtain ⟨v, hv⟩ := hsur i hi; exact card_pos.mpr ⟨v, by simp [hv]⟩
  obtain ⟨i0, hi0⟩ := card_eq_one.mp (count_pos h1 hle hsur)
  have hi : 0 < ev l i0 := by have : i0 ∈ univ.filter fun i => 0 < ev l i := by rw [hi0]; simp
                              simpa using this
  have hzero : (∃ i, ev l i = 0) ↔ ¬ ∀ i ≤ h, num l i = 1 := by
    have hc := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun i => ev l i ≠ 0)
    rw [count_ne h1 hle hsur, card_univ, card_V hle] at hc
    simp only [not_not] at hc
    constructor
    · rintro ⟨i, hi⟩ hall
      rw [sum_congr rfl fun j hj => hall j (by simp at hj; omega)] at hc
      have : 0 < #(univ.filter fun i => ev l i = 0) := card_pos.mpr ⟨i, by simpa using hi⟩
      simp at hc; have := filter_eq_empty_iff.mp (show (univ.filter fun i => ev l i = 0) = ∅ by simpa using hc) (mem_univ i); exact this hi
    · intro hall; push Not at hall
      obtain ⟨j, hj, hj'⟩ := hall
      have : ∑ j ∈ range (h + 1), 1 < ∑ j ∈ range (h + 1), num l j := sum_lt_sum (fun i hi => hn i (by simp at hi; omega)) ⟨j, by simp; omega, by have := hn j hj; omega⟩
      rw [sum_const, card_range, smul_eq_mul, mul_one] at this
      have : 0 < #(univ.filter fun i => ev l i = 0) := by omega
      obtain ⟨i, hi⟩ := card_pos.mp this; exact ⟨i, by simpa using hi⟩
  have split : univ.image (ev l) = insert (ev l i0) (negs l) ∪ if ∀ i ≤ h, num l i = 1 then ∅ else {0} := by
    ext μ; simp only [mem_union, mem_insert, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rcases lt_trichotomy (ev l i) 0 with hi' | hi' | hi'
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), hi'⟩))
      · right; rw [if_neg (hzero.mp ⟨i, hi'⟩), hi']; simp
      · have : i ∈ univ.filter fun i => 0 < ev l i := by simpa using hi'
        rw [hi0, mem_singleton] at this; exact Or.inl (Or.inl (by rw [this]))
    · rintro ((rfl | hμ) | hμ)
      · exact ⟨i0, rfl⟩
      · obtain ⟨i, -, hi⟩ := mem_image.mp (mem_filter.mp hμ).1; exact ⟨i, hi⟩
      · split_ifs at hμ with hall
        · simp at hμ
        · rw [mem_singleton] at hμ; rw [hμ]; exact hzero.mpr hall
  have hnn : ev l i0 ∉ negs l := fun h => by have := (mem_negs.mp h).1; linarith
  rw [distinct_eq, split, card_union_of_disjoint, card_insert_of_notMem hnn]
  · split_ifs <;> simp <;> omega
  · split_ifs
    · simp
    · rw [disjoint_singleton_right, mem_insert, not_or]
      exact ⟨hi.ne, fun h => by have := (mem_negs.mp h).1; linarith⟩

/-! ### The classification by level profile -/

variable (h1 : 1 ≤ h) (hle : ∀ v, l v ≤ h) (hsur : ∀ i ≤ h, ∃ v, l v = i) (h0 : num l 0 = 1)
include h1 hle hsur

lemma negs_bounds : #(negs l) ≤ h ∧ h ≤ 2 * #(negs l) := by
  have e := sum_negs h1 hle hsur
  constructor
  · rw [← e, card_eq_sum_ones]; exact sum_le_sum fun μ hμ => (mem_negs.mp hμ).2
  · calc h = ∑ μ ∈ negs l, mult l μ := e.symm
      _ ≤ ∑ μ ∈ negs l, 2 := sum_le_sum fun μ hμ => mult_le hle hsur (mem_negs.mp hμ).1.ne
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- without double eigenvalues there are `h` distinct negative ones -/
lemma negs_simple (hd : ∀ μ < 0, ¬ Dbl (num l) h μ) : #(negs l) = h := by
  rw [← sum_negs h1 hle hsur, card_eq_sum_ones]
  refine sum_congr rfl fun μ hμ => ?_
  have h2 := mem_negs.mp hμ
  have : ¬ 2 ≤ mult l μ := fun h => hd μ h2.1 (dbl_of_mult hle hsur h2.1.ne h)
  omega

lemma negs_all (hd : h = 2 * #(negs l)) : ∀ μ ∈ negs l, Dbl (num l) h μ := by
  intro μ hμ
  refine dbl_of_mult hle hsur (mem_negs.mp hμ).1.ne ?_
  by_contra hlt
  have : ∑ μ ∈ negs l, mult l μ < ∑ μ ∈ negs l, 2 := sum_lt_sum (fun μ hμ => mult_le hle hsur (mem_negs.mp hμ).1.ne) ⟨μ, hμ, by omega⟩
  rw [sum_negs h1 hle hsur, sum_const, smul_eq_mul] at this; omega

lemma negs_path (hp : ∀ i ≤ h, num l i = 1) : #(negs l) = h := by
  rcases h1.lt_or_eq with h2 | h2
  · exact negs_simple h1 hle hsur fun μ hμ hd => dbl_path h2 hp hμ hd
  · have := negs_bounds h1 hle hsur; omega

lemma num_ne : ∀ i ≤ h, num l i ≠ 0 := fun i hi => by
  obtain ⟨v, hv⟩ := hsur i hi; exact (card_pos.mpr ⟨v, by simp [hv]⟩).ne'

include h0

theorem three : distinct l = 3 ↔ (h = 1 ∧ 2 ≤ num l 1) ∨ (h = 2 ∧ num l 1 = 1 ∧ num l 2 = 1) ∨ (h = 2 ∧ num l 1 = 4 ∧ num l 2 = 1) := by
  have hf := distinct_formula h1 hle hsur
  have hb := negs_bounds h1 hle hsur
  have hn := num_ne h1 hle hsur
  constructor
  · intro h3
    split_ifs at hf with hp
    · have := negs_path h1 hle hsur hp
      right; left; exact ⟨by omega, hp 1 (by omega), hp 2 (by omega)⟩
    · have hk : #(negs l) = 1 := by omega
      rcases (show h = 1 ∨ h = 2 by omega) with rfl | rfl
      · left; refine ⟨rfl, ?_⟩
        have := hn 1 le_rfl
        by_contra hlt
        exact hp fun i hi => by interval_cases i <;> omega
      · right; right
        obtain ⟨μ, hμ⟩ := card_pos.mp (show 0 < #(negs l) by omega)
        have := dbl2 h0 (mem_negs.mp hμ).1.ne (negs_all h1 hle hsur (by omega) μ hμ)
        exact ⟨rfl, this⟩
  · rintro (⟨rfl, h2⟩ | ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h3⟩)
    · rw [if_neg fun hp => by have := hp 1 le_rfl; omega] at hf; omega
    · have hp : ∀ i ≤ 2, num l i = 1 := fun i hi => by interval_cases i <;> assumption
      have := negs_path h1 hle hsur hp
      rw [if_pos hp] at hf; omega
    · have hm := mult_of_dbl h1 hle hsur (dbl2' h0 h2 h3)
      have hmem : (-2 : ℝ) ∈ negs l := mem_negs.mpr ⟨by norm_num, by omega⟩
      have hs := sum_negs h1 hle hsur
      rw [← add_sum_erase _ _ hmem] at hs
      have h4 : ∑ μ ∈ (negs l).erase (-2), mult l μ = 0 := by omega
      have h5 : #((negs l).erase (-2)) = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro μ hμ
        have := sum_eq_zero_iff.mp h4 μ hμ; have := (mem_negs.mp (mem_of_mem_erase hμ)).2; omega
      rw [card_erase_of_mem hmem] at h5
      rw [if_neg fun hp => by have := hp 1 (by omega); omega] at hf; omega

theorem four : distinct l = 4 ↔ (h = 3 ∧ num l 1 = 1 ∧ num l 2 = 1 ∧ num l 3 = 1) ∨ (h = 2 ∧ ¬ (num l 1 = 1 ∧ num l 2 = 1) ∧ ¬ (num l 1 = 4 ∧ num l 2 = 1)) ∨
    (h = 4 ∧ num l 1 = 1 ∧ num l 2 = 6 ∧ num l 3 = 1 ∧ num l 4 = 1) := by
  have hf := distinct_formula h1 hle hsur
  have hb := negs_bounds h1 hle hsur
  have hn := num_ne h1 hle hsur
  constructor
  · intro h4
    split_ifs at hf with hp
    · have := negs_path h1 hle hsur hp
      left; exact ⟨by omega, hp 1 (by omega), hp 2 (by omega), hp 3 (by omega)⟩
    · have hk : #(negs l) = 2 := by omega
      rcases (show h = 2 ∨ h = 3 ∨ h = 4 by omega) with rfl | rfl | rfl
      · right; left
        refine ⟨rfl, fun h => hp fun i hi => ?_, fun h => ?_⟩
        · interval_cases i
          exacts [h0, h.1, h.2]
        · have := (three h1 hle hsur h0).mpr (Or.inr (Or.inr ⟨rfl, h⟩)); omega
      · exfalso
        have := negs_simple h1 hle hsur fun μ hμ hd => dbl3 h0 hn hμ hd
        omega
      · right; right
        obtain ⟨μ, hμ, ν, hν, hne⟩ := one_lt_card.mp (show 1 < #(negs l) by omega)
        have ha := negs_all h1 hle hsur (by omega)
        exact ⟨rfl, dbl4 h0 hn (mem_negs.mp hμ).1 (mem_negs.mp hν).1 hne (ha μ hμ) (ha ν hν)⟩
  · rintro (⟨rfl, h2, h3, h4⟩ | ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h3, h4, h5⟩)
    · have hp : ∀ i ≤ 3, num l i = 1 := fun i hi => by interval_cases i <;> assumption
      have := negs_path h1 hle hsur hp
      rw [if_pos hp] at hf; omega
    · have := negs_simple h1 hle hsur fun μ hμ hd => h3 (dbl2 h0 hμ.ne hd)
      rw [if_neg fun hp => h2 ⟨hp 1 (by omega), hp 2 (by omega)⟩] at hf; omega
    · have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have s0 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have s3 : Real.sqrt 5 < 3 := by nlinarith
      have m1 := mult_of_dbl h1 hle hsur (dbl4' h0 h2 h3 h4 h5 (s := Real.sqrt 5) s5)
      have m2 := mult_of_dbl h1 hle hsur (dbl4' h0 h2 h3 h4 h5 (s := -Real.sqrt 5) (by rw [neg_sq, s5]))
      have k1 : (-3 + Real.sqrt 5) ∈ negs l := mem_negs.mpr ⟨by linarith, by omega⟩
      have k2 : (-3 + -Real.sqrt 5) ∈ (negs l).erase (-3 + Real.sqrt 5) := mem_erase.mpr ⟨by intro h; linarith, mem_negs.mpr ⟨by linarith, by omega⟩⟩
      have hs := sum_negs h1 hle hsur
      rw [← add_sum_erase _ _ k1, ← add_sum_erase _ _ k2] at hs
      have h6 : ∑ μ ∈ ((negs l).erase (-3 + Real.sqrt 5)).erase (-3 + -Real.sqrt 5), mult l μ = 0 := by omega
      have h7 : #(((negs l).erase (-3 + Real.sqrt 5)).erase (-3 + -Real.sqrt 5)) = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro μ hμ
        have := sum_eq_zero_iff.mp h6 μ hμ; have := (mem_negs.mp (mem_of_mem_erase (mem_of_mem_erase hμ))).2; omega
      rw [card_erase_of_mem k2, card_erase_of_mem k1] at h7
      rw [if_neg fun hp => by have := hp 2 (by omega); omega] at hf; omega

end Mat

/-! ### Rooted trees -/

section Trees
variable (T : SimpleGraph V) (r : V)

/-- the depth of `T` rooted at `r` -/
noncomputable def depth : ℕ := univ.sup fun v => T.dist r v

/-- the level profile: the number of vertices at distance `0, 1, …, depth` from the root -/
noncomputable def profile : List ℕ := (List.range (depth T r + 1)).map fun i => #(univ.filter fun v => T.dist r v = i)

/-- the number of distinct level eigenvalues: eigenvalues of the matrix `|dist r u - dist r v|` -/
noncomputable def levelEigenvalues : ℕ := (spectrum ℝ (Matrix.of fun u v => |(T.dist r u : ℝ) - T.dist r v| : Matrix V V ℝ)).ncard

variable {T r}

omit [DecidableEq V] in
lemma facts (hT : T.IsTree) : (∀ v, T.dist r v ≤ depth T r) ∧ (∀ i ≤ depth T r, ∃ v, T.dist r v = i) ∧ num (T.dist r) 0 = 1 := by
  have hle : ∀ v, T.dist r v ≤ depth T r := fun v => le_sup (f := fun v => T.dist r v) (mem_univ v)
  refine ⟨hle, fun i hi => ?_, ?_⟩
  · obtain ⟨v, -, hv⟩ := exists_mem_eq_sup univ ⟨r, mem_univ r⟩ fun v => T.dist r v
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist r v
    have hd : depth T r = T.dist r v := hv
    refine ⟨p.getVert i, ?_⟩
    have h1 := T.dist_le (p.take i); rw [SimpleGraph.Walk.take_length] at h1
    have h2 := T.dist_le (p.drop i); rw [SimpleGraph.Walk.drop_length] at h2
    have h3 := hT.connected.dist_triangle (u := r) (v := p.getVert i) (w := v)
    omega
  · unfold num; rw [card_eq_one]; refine ⟨r, ?_⟩
    ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => ((hT.connected.dist_eq_zero_iff).mp h).symm, fun h => by rw [h]; exact T.dist_self⟩

omit [DecidableEq V] in
lemma depth_zero (hT : T.IsTree) (h : depth T r = 0) : ∀ v, v = r := fun v => by
  have := (facts (r := r) hT).1 v; rw [h] at this
  exact ((hT.connected.dist_eq_zero_iff).mp (Nat.le_zero.mp this)).symm

lemma one_of_zero (hT : T.IsTree) (h : depth T r = 0) : levelEigenvalues T r ≤ 1 := by
  change distinct (T.dist r) ≤ 1
  rw [distinct_eq]
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_le_one_iff]; exact fun a b => (depth_zero hT h a).trans (depth_zero hT h b).symm

omit [DecidableEq V] in
lemma profile_eq {L : List ℕ} : profile T r = L ↔ L.length = depth T r + 1 ∧ ∀ i (hi : i < L.length), num (T.dist r) i = L[i] := by
  unfold profile
  constructor
  · rintro rfl; refine ⟨by simp, fun i hi => ?_⟩; simp [num]
  · rintro ⟨h1, h2⟩
    refine List.ext_getElem (by simp [h1]) fun i hi hi' => ?_
    rw [← h2 i hi']; simp [num]

/-- **Theorem A.** A rooted tree has exactly three distinct level eigenvalues if and only if its level profile is
`(1, m)` with `m ≥ 2` (a star), `(1, 1, 1)` (the path with three vertices), or `(1, 4, 1)`. -/
theorem theoremA (hT : T.IsTree) : levelEigenvalues T r = 3 ↔ (∃ m ≥ 2, profile T r = [1, m]) ∨ profile T r = [1, 1, 1] ∨ profile T r = [1, 4, 1] := by
  obtain ⟨hle, hsur, h0⟩ := facts (r := r) hT
  rcases Nat.eq_zero_or_pos (depth T r) with hd | hd
  · constructor
    · intro h; have := one_of_zero hT hd; omega
    · rintro (⟨m, -, h⟩ | h | h) <;> have := (profile_eq.mp h).1 <;> simp [hd] at this
  · change distinct (T.dist r) = 3 ↔ _
    rw [three hd hle hsur h0]
    simp only [profile_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · left; refine ⟨_, h2, by simp [h1], fun i hi => ?_⟩
        simp at hi; interval_cases i <;> simp [h0]
      · right; left; refine ⟨by simp [h1], fun i hi => ?_⟩
        simp at hi; interval_cases i <;> simp [h0, h2, h3]
      · right; right; refine ⟨by simp [h1], fun i hi => ?_⟩
        simp at hi; interval_cases i <;> simp [h0, h2, h3]
    · rintro (⟨m, hm, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; have := h2 1 (by simp); simp at h1 this; exact ⟨by omega, by omega⟩
      · right; left; have := h2 1 (by simp); have := h2 2 (by simp); simp at *; exact ⟨by omega, by omega, by omega⟩
      · right; right; have := h2 1 (by simp); have := h2 2 (by simp); simp at *; exact ⟨by omega, by omega, by omega⟩

/-- **Theorem B.** A rooted tree has exactly four distinct level eigenvalues if and only if its level profile is
`(1, 1, 1, 1)`, any profile of depth 2 other than `(1, 1, 1)` and `(1, 4, 1)`, or `(1, 1, 6, 1, 1)`. -/
theorem theoremB (hT : T.IsTree) : levelEigenvalues T r = 4 ↔ profile T r = [1, 1, 1, 1] ∨ (depth T r = 2 ∧ profile T r ≠ [1, 1, 1] ∧ profile T r ≠ [1, 4, 1]) ∨ profile T r = [1, 1, 6, 1, 1] := by
  obtain ⟨hle, hsur, h0⟩ := facts (r := r) hT
  rcases Nat.eq_zero_or_pos (depth T r) with hd | hd
  · constructor
    · intro h; have := one_of_zero hT hd; omega
    · rintro (h | ⟨h, -⟩ | h)
      · have := (profile_eq.mp h).1; simp [hd] at this
      · omega
      · have := (profile_eq.mp h).1; simp [hd] at this
  · change distinct (T.dist r) = 4 ↔ _
    rw [four hd hle hsur h0]
    have p2 : ∀ a b, depth T r = 2 → (profile T r = [1, a, b] ↔ num (T.dist r) 1 = a ∧ num (T.dist r) 2 = b) := fun a b h => by
      rw [profile_eq]; constructor
      · rintro ⟨-, h2⟩; exact ⟨h2 1 (by simp), h2 2 (by simp)⟩
      · rintro ⟨h2, h3⟩; refine ⟨by simp [h], fun i hi => ?_⟩
        simp at hi; interval_cases i <;> simp [h0, h2, h3]
    have m : (depth T r = 2 ∧ ¬ (num (T.dist r) 1 = 1 ∧ num (T.dist r) 2 = 1) ∧ ¬ (num (T.dist r) 1 = 4 ∧ num (T.dist r) 2 = 1)) ↔ (depth T r = 2 ∧ profile T r ≠ [1, 1, 1] ∧ profile T r ≠ [1, 4, 1]) := by
      refine and_congr_right fun h => ?_
      rw [ne_eq, ne_eq, p2 _ _ h, p2 _ _ h]
    rw [m]
    refine or_congr ?_ (or_congr Iff.rfl ?_)
    · rw [profile_eq]; constructor
      · rintro ⟨h1, h2, h3, h4⟩; refine ⟨by simp [h1], fun i hi => ?_⟩
        simp at hi; interval_cases i <;> simp [h0, h2, h3, h4]
      · rintro ⟨h1, h2⟩; exact ⟨by simp at h1; omega, h2 1 (by simp), h2 2 (by simp), h2 3 (by simp)⟩
    · rw [profile_eq]; constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; refine ⟨by simp [h1], fun i hi => ?_⟩
        simp at hi; interval_cases i <;> simp [h0, h2, h3, h4, h5]
      · rintro ⟨h1, h2⟩; exact ⟨by simp at h1; omega, h2 1 (by simp), h2 2 (by simp), h2 3 (by simp), h2 4 (by simp)⟩

/-- **Corollary of Lemma 1**: `1 + ⌈h/2⌉ + [not a path] ≤ δ ≤ h + 2`, and a path with `h + 1 ≥ 2` vertices has `h + 1` distinct eigenvalues. -/
theorem bounds (hT : T.IsTree) (hd : 1 ≤ depth T r) :
    levelEigenvalues T r ≤ depth T r + 2 ∧ 2 + depth T r ≤ 2 * levelEigenvalues T r ∧
      ((∀ i ≤ depth T r, num (T.dist r) i = 1) → levelEigenvalues T r = depth T r + 1) := by
  obtain ⟨hle, hsur, h0⟩ := facts (r := r) hT
  have hf : levelEigenvalues T r = _ := distinct_formula hd hle hsur
  have hb := negs_bounds hd hle hsur
  refine ⟨by split_ifs at hf <;> omega, by split_ifs at hf <;> omega, fun hp => ?_⟩
  have := negs_path hd hle hsur hp
  rw [if_pos hp] at hf; omega

end Trees

end LevelSpec

#print axioms LevelSpec.theoremA
#print axioms LevelSpec.theoremB
#print axioms LevelSpec.bounds
#print axioms LevelSpec.mult_le
