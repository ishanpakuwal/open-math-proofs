import Mathlib

/-! ## Module BG1 -/
section

open Finset

namespace BG

/-- convolution of sequences -/
def conv (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n+1), a (n - k) * b k

/-- `cpow a j` = coefficient sequence of the `j`-th power of `∑ a n t^n` -/
def cpow (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun n => if n = 0 then 1 else 0
  | j+1 => conv a (cpow a j)

lemma cpow_zero (a : ℕ → ℝ) (n : ℕ) : cpow a 0 n = if n = 0 then 1 else 0 := rfl
lemma cpow_succ (a : ℕ → ℝ) (j : ℕ) : cpow a (j+1) = conv a (cpow a j) := rfl

lemma conv_congr {a a' b b' : ℕ → ℝ} {n : ℕ} (ha : ∀ k ≤ n, a k = a' k)
    (hb : ∀ k ≤ n, b k = b' k) : conv a b n = conv a' b' n := by
  unfold conv
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [ha _ (Nat.sub_le _ _), hb _ hk']

lemma cpow_congr {a a' : ℕ → ℝ} {n : ℕ} (ha : ∀ k ≤ n, a k = a' k) (j : ℕ) :
    cpow a j n = cpow a' j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [cpow_succ, cpow_succ]
    exact conv_congr ha fun k hk => ih fun i hi => ha i (hi.trans hk)

lemma conv_nonneg {a b : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (n : ℕ) :
    0 ≤ conv a b n := sum_nonneg fun k _ => mul_nonneg (ha _) (hb _)

lemma cpow_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (j n : ℕ) : 0 ≤ cpow a j n := by
  induction j generalizing n with
  | zero => simp only [cpow_zero]; split_ifs <;> norm_num
  | succ j ih => exact conv_nonneg ha ih n

lemma conv_mono {a a' b b' : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha : ∀ k, a k ≤ a' k) (hb : ∀ k, b k ≤ b' k) (n : ℕ) : conv a b n ≤ conv a' b' n :=
  sum_le_sum fun k _ => mul_le_mul (ha _) (hb _) (hb0 _) ((ha0 _).trans (ha _))

lemma cpow_mono {a a' : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (ha : ∀ k, a k ≤ a' k) (j n : ℕ) :
    cpow a j n ≤ cpow a' j n := by
  induction j generalizing n with
  | zero => exact le_rfl
  | succ j ih => exact conv_mono ha0 (cpow_nonneg ha0 j) ha ih n

/-- one term of a convolution -/
lemma conv_ge {a b : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (u v : ℕ) :
    a u * b v ≤ conv a b (u + v) := by
  unfold conv
  have hv : v ∈ range (u + v + 1) := mem_range.mpr (by omega)
  have := single_le_sum (f := fun k => a (u + v - k) * b k)
    (fun k _ => mul_nonneg (ha _) (hb _)) hv
  simpa using this

lemma cpow_zero_index {a : ℕ → ℝ} (j : ℕ) : cpow a j 0 = a 0 ^ j := by
  induction j with
  | zero => simp [cpow_zero]
  | succ j ih => simp [cpow_succ, conv, ih, pow_succ, mul_comm]

/-- balanced lower bound -/
lemma cpow_balanced_ge {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (x i l : ℕ) :
    a x ^ i * a (x+1) ^ l ≤ cpow a (i + l) (i * x + l * (x+1)) := by
  induction l with
  | zero =>
    simp only [pow_zero, mul_one, add_zero, zero_mul]
    induction i with
    | zero => simp [cpow_zero]
    | succ i ih =>
      rw [cpow_succ, pow_succ', show (i+1) * x = x + i * x by ring]
      exact (mul_le_mul_of_nonneg_left ih (ha _)).trans (conv_ge ha (cpow_nonneg ha i) _ _)
  | succ l ih =>
    rw [show i + (l+1) = (i + l) + 1 by ring, cpow_succ, pow_succ', mul_left_comm,
      show i * x + (l+1) * (x+1) = (x+1) + (i * x + l * (x+1)) by ring]
    exact (mul_le_mul_of_nonneg_left ih (ha _)).trans (conv_ge ha (cpow_nonneg ha _) _ _)

/-- scaling: `a k = C * ρ^k * g k` -/
lemma cpow_twist (C ρ : ℝ) (g : ℕ → ℝ) (j n : ℕ) :
    cpow (fun k => C * ρ ^ k * g k) j n = C ^ j * ρ ^ n * cpow g j n := by
  induction j generalizing n with
  | zero => simp only [cpow_zero]; split_ifs with h <;> simp [h]
  | succ j ih =>
    simp only [cpow_succ, conv, ih, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have : ρ ^ n = ρ ^ (n - k) * ρ ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
    rw [this]; ring

/-- crude upper bound by partial sums -/
lemma cpow_le_partial {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (S : ℝ)
    (hS : ∀ n, ∑ k ∈ range (n+1), g k ≤ S) (j n : ℕ) : cpow g j n ≤ S ^ j := by
  have hS0 : 0 ≤ S := (sum_nonneg fun k _ => hg k).trans (hS 0)
  induction j generalizing n with
  | zero => simp only [cpow_zero]; split_ifs <;> simp [hS0]
  | succ j ih =>
    rw [cpow_succ, conv, pow_succ']
    calc ∑ k ∈ range (n+1), g (n - k) * cpow g j k ≤ ∑ k ∈ range (n+1), g (n - k) * S ^ j :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih k) (hg _)
      _ = (∑ k ∈ range (n+1), g k) * S ^ j := by
          rw [← sum_mul]
          have := sum_range_reflect g (n+1)
          simp only [Nat.add_sub_cancel] at this
          rw [this]
      _ ≤ S * S ^ j := mul_le_mul_of_nonneg_right (hS n) (pow_nonneg hS0 _)

/-- the term with the top coefficient separated -/
lemma cpow_split (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    cpow c j n = j * c 0 ^ (j - 1) * c n + cpow (Function.update c n 0) j n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction j with
  | zero => simp [cpow_zero]
  | succ j ih =>
    set c' := Function.update c (m+1) 0
    have hc' : ∀ i ≤ m, c' i = c i := fun i hi => by
      simp [c', Function.update_of_ne (show i ≠ m + 1 by omega)]
    have hlow : ∀ k ≤ m, cpow c j k = cpow c' j k := fun k hk =>
      cpow_congr (fun i hi => (hc' i (hi.trans hk)).symm) j
    have L : ∀ f : ℕ → ℝ, ∑ k ∈ range (m + 1 + 1), f k
        = f 0 + ∑ k ∈ range m, f (k+1) + f (m+1) := fun f => by
      rw [sum_range_succ, sum_range_succ']; ring
    rw [cpow_succ, cpow_succ, conv, conv, L, L]
    simp only [Nat.sub_self, Nat.sub_zero, ih, cpow_zero_index]
    have h1 : ∑ k ∈ range m, c (m + 1 - (k+1)) * cpow c j (k+1)
        = ∑ k ∈ range m, c' (m + 1 - (k+1)) * cpow c' j (k+1) := by
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      rw [hlow _ (by omega), hc' _ (by omega)]
    rw [h1, hc' 0 (Nat.zero_le _)]
    have hm : c' (m+1) = 0 := by simp [c']
    rw [hm]
    rcases j with _ | j
    · simp; ring
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]; ring

end BG

end

/-! ## Module BG2 -/
section

open Finset

namespace BG

/-- log-concave without internal gaps (totally positive of order 2) -/
def TP (a : ℕ → ℝ) : Prop := (∀ k, 0 ≤ a k) ∧ ∀ i j, i ≤ j → a i * a (j+1) ≤ a (i+1) * a j

/-- extension by zero to the integers -/
noncomputable def E (a : ℕ → ℝ) (k : ℤ) : ℝ := if 0 ≤ k then a k.toNat else 0

lemma E_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (k : ℤ) : 0 ≤ E a k := by
  unfold E; split_ifs <;> simp [ha]

lemma E_nat (a : ℕ → ℝ) (k : ℕ) : E a k = a k := by simp [E]

lemma E_neg (a : ℕ → ℝ) {k : ℤ} (hk : k < 0) : E a k = 0 := by
  simp [E, not_le.mpr hk]

lemma TP.io {a : ℕ → ℝ} (h : TP a) (p r : ℕ) :
    ∀ t, 2 * t ≤ r - p → p ≤ r → a p * a r ≤ a (p + t) * a (r - t) := by
  intro t
  induction t with
  | zero => intros; simp
  | succ t ih =>
    intro ht hpr
    refine (ih (by omega) hpr).trans ?_
    have := h.2 (p + t) (r - (t+1)) (by omega)
    rwa [show r - (t+1) + 1 = r - t by omega, show p + (t+1) = p + t + 1 by ring] at *

lemma TP.ioZ {a : ℕ → ℝ} (h : TP a) {p x y r : ℤ} (hpx : p < x) (hpy : p < y) (hxr : x < r)
    (hyr : y < r) (hs : x + y = p + r) : E a p * E a r ≤ E a x * E a y := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [E_neg a hp, zero_mul]
    exact mul_nonneg (E_nonneg h.1 _) (E_nonneg h.1 _)
  · lift p to ℕ using hp
    lift x to ℕ using (by omega)
    lift y to ℕ using (by omega)
    lift r to ℕ using (by omega)
    simp only [E_nat]
    norm_cast at *
    rcases le_total x y with hxy | hxy
    · have := h.io p r (x - p) (by omega) (by omega)
      rwa [show p + (x - p) = x by omega, show r - (x - p) = y by omega] at this
    · have := h.io p r (y - p) (by omega) (by omega)
      rwa [show p + (y - p) = y by omega, show r - (y - p) = x by omega, mul_comm (a y)] at this

/-- 2x2 Cauchy–Binet positivity -/
lemma cb (α1 α2 β1 β2 : ℕ → ℝ) (N : ℕ)
    (hα : ∀ k l, k < l → 0 ≤ α1 k * α2 l - α1 l * α2 k)
    (hβ : ∀ k l, k < l → 0 ≤ β1 k * β2 l - β1 l * β2 k) :
    (∑ k ∈ range N, α1 k * β2 k) * (∑ k ∈ range N, α2 k * β1 k)
      ≤ (∑ k ∈ range N, α1 k * β1 k) * (∑ k ∈ range N, α2 k * β2 k) := by
  set F : ℕ → ℕ → ℝ := fun k l => α1 k * α2 l * (β1 k * β2 l - β2 k * β1 l)
  have hG : ∀ k l, 0 ≤ F k l + F l k := by
    intro k l
    have e : F k l + F l k = (α1 k * α2 l - α1 l * α2 k) * (β1 k * β2 l - β1 l * β2 k) := by
      simp only [F]; ring
    rw [e]
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · exact mul_nonneg (hα k l hkl) (hβ k l hkl)
    · simp
    · have h1 := hα l k hkl; have h2 := hβ l k hkl
      nlinarith
  have hD : (∑ k ∈ range N, α1 k * β1 k) * (∑ k ∈ range N, α2 k * β2 k)
      - (∑ k ∈ range N, α1 k * β2 k) * (∑ k ∈ range N, α2 k * β1 k)
      = ∑ k ∈ range N, ∑ l ∈ range N, F k l := by
    simp only [sum_mul_sum, ← sum_sub_distrib, F]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have hS : ∑ k ∈ range N, ∑ l ∈ range N, F k l = ∑ k ∈ range N, ∑ l ∈ range N, F l k :=
    sum_comm
  have : 0 ≤ 2 * ∑ k ∈ range N, ∑ l ∈ range N, F k l := by
    rw [two_mul]; nth_rewrite 2 [hS]
    rw [← sum_add_distrib]
    exact sum_nonneg fun k _ => by rw [← sum_add_distrib]; exact sum_nonneg fun l _ => hG k l
  linarith

lemma convZ (a b : ℕ → ℝ) (m s N : ℕ) (h : m + s + 1 ≤ N) :
    conv a b m = ∑ k ∈ range N, E a ((m + s : ℕ) - (k : ℤ)) * E b ((k : ℤ) - s) := by
  obtain ⟨t, rfl⟩ : ∃ t, N = s + ((m + 1) + t) := ⟨N - s - (m+1), by omega⟩
  rw [sum_range_add, sum_range_add, sum_eq_zero, sum_eq_zero (s := range t), zero_add, add_zero]
  · unfold conv
    refine sum_congr rfl fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have e1 : ((m + s : ℕ) : ℤ) - ((s + k : ℕ) : ℤ) = ((m - k : ℕ) : ℤ) := by push_cast; omega
    have e2 : ((s + k : ℕ) : ℤ) - (s : ℤ) = ((k : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, E_nat, E_nat]
  · intro k _
    rw [E_neg a (by push_cast; omega), zero_mul]
  · intro k hk
    have := mem_range.mp hk
    rw [E_neg b (by push_cast; omega), mul_zero]

lemma TP.conv {a b : ℕ → ℝ} (ha : TP a) (hb : TP b) : TP (conv a b) := by
  refine ⟨conv_nonneg ha.1 hb.1, fun i j hij => ?_⟩
  rcases hij.lt_or_eq with hij | rfl
  · have := cb (fun k => E a ((i + 1 : ℕ) - (k : ℤ))) (fun k => E a ((j + 1 : ℕ) - (k : ℤ)))
      (fun k => E b ((k : ℤ) - (0:ℕ))) (fun k => E b ((k : ℤ) - (1:ℕ))) (j + 2)
      (fun k l hkl => by
        have := ha.ioZ (p := ((i+1 : ℕ) : ℤ) - l) (x := ((i + 1 : ℕ) : ℤ) - k)
          (y := ((j + 1 : ℕ) : ℤ) - l) (r := ((j + 1 : ℕ) : ℤ) - k)
          (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
          (by push_cast; omega) (by ring)
        linarith)
      (fun k l hkl => by
        have := hb.ioZ (p := (k : ℤ) - (1 : ℕ)) (x := (k : ℤ) - (0 : ℕ))
          (y := (l : ℤ) - (1 : ℕ)) (r := (l : ℤ) - (0 : ℕ))
          (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
          (by push_cast; omega) (by push_cast; ring)
        linarith)
    rw [← convZ a b i 1 (j+2) (by omega), ← convZ a b (j+1) 0 (j+2) (by omega),
      ← convZ a b (i+1) 0 (j+2) (by omega), ← convZ a b j 1 (j+2) (by omega)] at this
    linarith
  · rw [mul_comm]

lemma TP.delta : TP (fun n => if n = 0 then (1:ℝ) else 0) := by
  refine ⟨fun k => by dsimp only; split_ifs <;> norm_num, fun i j _ => ?_⟩
  simp only [Nat.add_one_ne_zero, if_false, mul_zero]
  split_ifs <;> norm_num

lemma TP.cpow {a : ℕ → ℝ} (ha : TP a) (j : ℕ) : TP (cpow a j) := by
  induction j with
  | zero => exact TP.delta
  | succ j ih => exact ha.conv ih

/-- a sequence positive on `0..L`, zero afterwards, log-concave there, is `TP` -/
lemma TP_of {c : ℕ → ℝ} (L : ℕ) (hpos : ∀ k ≤ L, 0 < c k) (hz : ∀ k, L < k → c k = 0)
    (hlc : ∀ k, k + 2 ≤ L → c k * c (k+2) ≤ c (k+1) ^ 2) : TP c := by
  have hnn : ∀ k, 0 ≤ c k := fun k => by
    rcases le_or_gt k L with h | h
    · exact (hpos k h).le
    · rw [hz k h]
  refine ⟨hnn, fun i j hij => ?_⟩
  rcases le_or_gt (j+1) L with hj | hj
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    induction d with
    | zero => simp [mul_comm]
    | succ d ih =>
      have ih := ih (by omega) (by omega)
      have h1 := hlc (i + d) (by omega)
      have p1 := hpos (i + d) (by omega)
      have p2 := hpos (i + d + 1) (by omega)
      have p0 := hpos i (by omega)
      have p3 := hpos (i + 1) (by omega)
      rw [show i + (d + 1) + 1 = i + d + 2 by ring, show i + (d+1) = i + d + 1 by ring]
      rw [show i + d + 1 = i + d + 1 by rfl] at ih
      -- c i c(i+d+1) ≤ c(i+1) c(i+d) and c(i+d) c(i+d+2) ≤ c(i+d+1)^2
      have key : c i * c (i + d + 2) * (c (i + d) * c (i + d + 1))
          ≤ c (i + 1) * c (i + d + 1) * (c (i + d) * c (i + d + 1)) := by
        have e1 : c i * c (i + d + 2) * (c (i + d) * c (i + d + 1))
            = (c i * c (i + d + 1)) * (c (i + d) * c (i + d + 2)) := by ring
        have e2 : c (i + 1) * c (i + d + 1) * (c (i + d) * c (i + d + 1))
            = (c (i + 1) * c (i + d)) * (c (i + d + 1) ^ 2) := by ring
        rw [e1, e2]
        exact mul_le_mul ih h1 (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (hnn _) (hnn _))
      exact le_of_mul_le_mul_right key (mul_pos p1 p2)
  · rw [hz (j+1) hj, mul_zero]
    exact mul_nonneg (hnn _) (hnn _)

end BG

end

/-! ## Module BG3 -/
section

open Finset

namespace BG

/-- `s_n = r_n / q^{C(n+1,2)}` -/
noncomputable def sOf (q : ℕ) (r : ℕ → ℝ) (n : ℕ) : ℝ := r n / (q : ℝ) ^ ((n+1).choose 2)

/-- the hypotheses: `r_0 = r_1 = 1` and BGMR's identity (21), `F = G^q` -/
structure Hyp (q : ℕ) (r : ℕ → ℝ) : Prop where
  hq : 2 ≤ q
  h0 : r 0 = 1
  h1 : r 1 = 1
  hrec : ∀ n, r n = cpow (sOf q r) q n

lemma choose_id (m : ℕ) : (m+3).choose 2 + (m+1).choose 2 = 2 * (m+2).choose 2 + 1 := by
  have h1 : (m+3).choose 2 = (m+2) + (m+2).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  have h2 : (m+2).choose 2 = (m+1) + (m+1).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

namespace Hyp

variable {q : ℕ} {r : ℕ → ℝ} (H : Hyp q r)
include H

lemma qpos : (0 : ℝ) < q := by have := H.hq; positivity

lemma s0 : sOf q r 0 = 1 := by simp [sOf, H.h0]
lemma s1 : sOf q r 1 = 1 / q := by simp [sOf, H.h1]

lemma cpow_eq (n : ℕ) : cpow (sOf q r) q n = (q : ℝ) ^ ((n+1).choose 2) * sOf q r n := by
  rw [← H.hrec, sOf, mul_div_cancel₀ _ (pow_ne_zero _ H.qpos.ne')]

/-- Theorem B′: positivity and `s_k s_{k+2} ≤ s_{k+1}^2 / q`, by induction -/
lemma lc_aux (m : ℕ) : (∀ k ≤ m + 1, 0 < sOf q r k) ∧
    (∀ k < m, sOf q r k * sOf q r (k+2) ≤ sOf q r (k+1) ^ 2 / q) := by
  have e0 := H.s0
  have e1 := H.s1
  have ce := H.cpow_eq
  set s := sOf q r with hs
  have hq := H.hq
  have qp := H.qpos
  induction m with
  | zero =>
    refine ⟨fun k hk => ?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    interval_cases k
    · rw [e0]; norm_num
    · rw [e1]; positivity
  | succ m ih =>
    obtain ⟨hpos, hlc⟩ := ih
    set xs := s (m+1) ^ 2 / s m with hxs
    have hsm := hpos m (by omega)
    have hsm1 := hpos (m+1) le_rfl
    have hxs_pos : 0 < xs := by positivity
    set c : ℕ → ℝ := fun k => if k ≤ m + 1 then s k else if k = m + 2 then xs else 0 with hc
    have hcs : ∀ k ≤ m + 1, c k = s k := fun k hk => by simp [hc, hk]
    have hcm2 : c (m+2) = xs := by simp [hc]
    have hTP : TP c := by
      refine TP_of (m+2) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
      · rcases (show k ≤ m + 1 ∨ k = m + 2 by omega) with h | rfl
        · rw [hcs k h]; exact hpos k h
        · rw [hcm2]; exact hxs_pos
      · simp [hc, show ¬ k ≤ m + 1 by omega, show k ≠ m + 2 by omega]
      · rcases (show k < m ∨ k = m by omega) with h | rfl
        · rw [hcs k (by omega), hcs (k+2) (by omega), hcs (k+1) (by omega)]
          have := hlc k h
          have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
          have : s (k+1) ^ 2 / q ≤ s (k+1) ^ 2 := div_le_self (sq_nonneg _) hq1
          linarith
        · rw [hcs k (by omega), hcm2, hcs (k+1) (by omega), hxs, mul_div_cancel₀ _ hsm.ne']
    have hP := (hTP.cpow q).2 m (m+1) (by omega)
    have hPk : ∀ k ≤ m + 1, cpow c q k = (q:ℝ) ^ ((k+1).choose 2) * s k := fun k hk => by
      rw [← ce k]
      exact cpow_congr (fun i hi => hcs i (hi.trans hk)) q
    set c' := Function.update c (m+2) 0 with hc'
    have hc'nn : ∀ k, 0 ≤ c' k := fun k => by
      by_cases hk : k = m + 2
      · simp [hc', hk]
      · rw [hc', Function.update_of_ne hk]; exact hTP.1 k
    set S := cpow c' q (m+2) with hS
    have hS' : cpow (Function.update s (m+2) 0) q (m+2) = S := by
      refine cpow_congr (fun i hi => ?_) q
      by_cases h : i = m + 2
      · simp [h, hc']
      · rw [Function.update_of_ne h, hc', Function.update_of_ne h, hcs i (by omega)]
    have hc0 : c 0 = 1 := by rw [hcs 0 (by omega), e0]
    have hs0 : s 0 = 1 := e0
    have hPm2 : cpow c q (m+2) = q * xs + S := by
      rw [cpow_split c (by omega) q, hc0, one_pow, mul_one, hcm2]
    have hrec2 : (q:ℝ) ^ ((m+3).choose 2) * s (m+2) = q * s (m+2) + S := by
      rw [← ce (m+2), cpow_split s (by omega) q, hs0, one_pow, mul_one, hS']
    -- positivity of S
    have hSpos : 0 < S := by
      obtain ⟨j, hj⟩ : ∃ j, q = j + 1 + 1 := ⟨q - 2, by omega⟩
      have h1 : c' (m+1) * cpow c' (j+1) 1 ≤ S := by
        rw [hS, hj, cpow_succ, show m + 2 = (m+1) + 1 by ring]
        exact conv_ge hc'nn (cpow_nonneg hc'nn _) _ _
      have h2 : c' 1 * cpow c' j 0 ≤ cpow c' (j+1) 1 := by
        rw [cpow_succ]; exact conv_ge hc'nn (cpow_nonneg hc'nn _) 1 0
      have e1 : c' (m+1) = s (m+1) := by
        rw [hc', Function.update_of_ne (by omega), hcs _ le_rfl]
      have e2 : c' 1 = s 1 := by
        rw [hc', Function.update_of_ne (by omega), hcs _ (by omega)]
      have e3 : cpow c' j 0 = 1 := by
        rw [cpow_zero_index, hc', Function.update_of_ne (by omega), hc0, one_pow]
      rw [e2, e3, mul_one] at h2
      have hs1 : 0 < s 1 := hpos 1 (by omega)
      have : 0 < c' (m+1) * cpow c' (j+1) 1 := by
        rw [e1]; exact mul_pos hsm1 (lt_of_lt_of_le hs1 h2)
      linarith
    rw [hPk m (by omega), hPk (m+1) le_rfl, show m + 1 + 1 = m + 2 from rfl, hPm2] at hP
    -- the algebra
    set A := (q:ℝ) ^ ((m+3).choose 2)
    set B := (q:ℝ) ^ ((m+2).choose 2)
    set D := (q:ℝ) ^ ((m+1).choose 2)
    have hAD : A * D = q * B ^ 2 := by
      simp only [A, B, D, ← pow_add, ← pow_mul, ← pow_succ']
      rw [choose_id m]; ring
    have hDpos : 0 < D := by positivity
    have hAq : (q:ℝ) ^ 3 ≤ A := by
      apply pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q by omega))
      rw [Nat.choose_two_right]
      have : 3 * 2 ≤ (m+3) * (m+3-1) := by
        have : 2 ≤ m + 3 - 1 := by omega
        nlinarith
      omega
    have hq3 : (q:ℝ) * q < (q:ℝ) ^ 3 := by
      have : (2:ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    have hx : xs * s m = s (m+1) ^ 2 := by rw [hxs, div_mul_cancel₀ _ hsm.ne']
    have h3 : D * s m * (q * xs + S) * q ≤ A * D * s m * xs := by
      have : B * s (m+1) * (B * s (m+1)) * q = A * D * s m * xs := by
        rw [hAD]
        have : (q:ℝ) * B ^ 2 * s m * xs = q * B ^ 2 * (xs * s m) := by ring
        rw [this, hx]; ring
      rw [← this]
      exact mul_le_mul_of_nonneg_right hP qp.le
    have h4 : (q * xs + S) * q ≤ A * xs := by
      have h5 : D * s m * ((q * xs + S) * q) ≤ D * s m * (A * xs) := by
        have : D * s m * ((q * xs + S) * q) = D * s m * (q * xs + S) * q := by ring
        rw [this]; linarith [show A * D * s m * xs = D * s m * (A * xs) by ring]
      exact le_of_mul_le_mul_left h5 (mul_pos hDpos hsm)
    have hAq' : q * q < A := lt_of_lt_of_le hq3 hAq
    have hqq : (q:ℝ) ≤ q * q := by
      have : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      nlinarith
    have hAqpos : 0 < A - q := by linarith
    have h6 : s (m+2) * q * (A - q) ≤ xs * (A - q) := by
      have hS2 : (A - q) * s (m+2) = S := by linarith
      have : S * q ≤ (A - q * q) * xs := by linarith
      have h9 : (A - q * q) * xs ≤ (A - q) * xs :=
        mul_le_mul_of_nonneg_right (by linarith) hxs_pos.le
      calc s (m+2) * q * (A - q) = S * q := by rw [← hS2]; ring
        _ ≤ xs * (A - q) := by linarith
    have h7 : s (m+2) * q ≤ xs := le_of_mul_le_mul_right h6 hAqpos
    have h8 : 0 < s (m+2) := by
      have : (A - q) * s (m+2) = S := by linarith
      by_contra hneg; push Not at hneg
      have : (A - q) * s (m+2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hAqpos.le hneg
      linarith
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rcases (show k ≤ m + 1 ∨ k = m + 2 by omega) with h | rfl
      · exact hpos k h
      · exact h8
    · rcases (show k < m ∨ k = m by omega) with h | rfl
      · exact hlc k h
      · rw [le_div_iff₀ qp, ← hx]
        have := mul_le_mul_of_nonneg_left h7 hsm.le
        linarith [show s k * s (k+2) * q = s k * (s (k+2) * q) by ring, mul_comm xs (s k)]

lemma pos (k : ℕ) : 0 < sOf q r k := (H.lc_aux k).1 k (by omega)

lemma lc (k : ℕ) : sOf q r k * sOf q r (k+2) ≤ sOf q r (k+1) ^ 2 / q :=
  (H.lc_aux (k+1)).2 k (by omega)

end Hyp
end BG

end

/-! ## Module BG4 -/
section

open Finset Real

namespace BG

/-- supporting line of a concave sequence -/
lemma concave_support (f : ℕ → ℝ) (hf : ∀ k, f k + f (k+2) ≤ 2 * f (k+1)) (x d : ℕ) :
    f d ≤ f x + ((d:ℝ) - x) * (f (x+1) - f x) := by
  set Δ : ℕ → ℝ := fun k => f (k+1) - f k
  have hanti : Antitone Δ := antitone_nat_of_succ_le fun k => by
    simp only [Δ]; linarith [hf k]
  rcases le_total x d with h | h
  · obtain ⟨t, rfl⟩ : ∃ t, d = x + t := ⟨d - x, by omega⟩
    induction t with
    | zero => simp
    | succ t ih =>
      have ih := ih (by omega)
      have := hanti (show x ≤ x + t by omega)
      simp only [Δ] at this
      push_cast at ih ⊢
      have e : f (x + (t+1)) = f (x + t) + (f (x + t + 1) - f (x + t)) := by ring_nf
      rw [e]; nlinarith
  · obtain ⟨t, rfl⟩ : ∃ t, x = d + t := ⟨x - d, by omega⟩
    have key : ∀ t, f d + t * Δ (d + t) ≤ f (d + t) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have := hanti (show d + t ≤ d + (t+1) by omega)
        have e : f (d + (t+1)) = f (d + t) + Δ (d + t) := by simp only [Δ]; ring_nf
        rw [e]; push_cast
        have ht : (0:ℝ) ≤ t := by positivity
        nlinarith
    have := key t
    simp only [Δ] at this
    push_cast
    nlinarith

lemma natAbs_sum_le (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) (x N : ℕ) :
    ∑ d ∈ range N, r ^ ((d:ℤ) - x).natAbs ≤ ∑' z : ℤ, r ^ z.natAbs := by
  have hs : Summable (fun z : ℤ => r ^ z.natAbs) := by
    apply Summable.of_nat_of_neg
    · simpa using summable_geometric_of_lt_one hr0 hr
    · simpa using summable_geometric_of_lt_one hr0 hr
  have hinj : Set.InjOn (fun d : ℕ => (d:ℤ) - x) (range N) := fun a _ b _ h => by
    simp only at h; omega
  rw [← sum_image (f := fun z : ℤ => r ^ z.natAbs) (fun a ha b hb h => hinj ha hb h)]
  exact hs.sum_le_tsum _ (fun z _ => pow_nonneg hr0 _)

namespace Hyp
variable {q : ℕ} {r : ℕ → ℝ} (H : Hyp q r)
include H

/-- the balanced product `B_n = s_x^{q-y} s_{x+1}^y` -/
lemma lower (x y : ℕ) (hy : y ≤ q) :
    sOf q r x ^ (q - y) * sOf q r (x+1) ^ y ≤ cpow (sOf q r) q (q * x + y) := by
  have := cpow_balanced_ge (fun k => (H.pos k).le) x (q - y) y
  rwa [Nat.sub_add_cancel hy, show (q - y) * x + y * (x+1) = q * x + y by
    zify [hy]; ring] at this

/-- the constant of (41) -/
noncomputable def Kc (q : ℕ) : ℝ :=
  (Real.exp (Real.log q / 2) * ∑' z : ℤ, Real.exp (-(Real.log q / 2)) ^ z.natAbs) ^ q

lemma upper (x y : ℕ) (hy : y ≤ q) :
    cpow (sOf q r) q (q * x + y) ≤ Kc q * (sOf q r x ^ (q - y) * sOf q r (x+1) ^ y) := by
  have hpos := H.pos
  have hlc0 := H.lc
  set s := sOf q r
  have qp := H.qpos
  have hq1 : (1:ℝ) < q := by exact_mod_cast (show 1 < q by have := H.hq; omega)
  set lam := Real.log q
  have hlam : 0 < lam := Real.log_pos hq1
  -- concavity of f k = log s k + λ k^2 / 2
  set f : ℕ → ℝ := fun k => Real.log (s k) + lam / 2 * (k:ℝ) ^ 2
  have hf : ∀ k, f k + f (k+2) ≤ 2 * f (k+1) := by
    intro k
    have hlc := hlc0 k
    have h1 : Real.log (s k * s (k+2)) ≤ Real.log (s (k+1) ^ 2 / q) :=
      Real.log_le_log (mul_pos (hpos _) (hpos _)) hlc
    rw [Real.log_mul (hpos _).ne' (hpos _).ne', Real.log_div (pow_pos (hpos _) 2).ne' qp.ne',
      Real.log_pow] at h1
    simp only [f]; push_cast at h1 ⊢
    nlinarith
  set σ := Real.log (s (x+1)) - Real.log (s x)
  set ρ := Real.exp σ
  set g : ℕ → ℝ := fun d => Real.exp (lam * (((d:ℝ) - x) - ((d:ℝ) - x) ^ 2) / 2)
  set C := s x / ρ ^ x
  have hρ : ρ = s (x+1) / s x := by
    simp only [ρ, σ]; rw [Real.exp_sub, Real.exp_log (hpos _), Real.exp_log (hpos _)]
  have hpt : ∀ d, s d ≤ C * ρ ^ d * g d := by
    intro d
    have hs := concave_support f hf x d
    simp only [f] at hs
    push_cast at hs
    have hlog : Real.log (s d) ≤ Real.log (s x) + ((d:ℝ) - x) * σ
        + lam * (((d:ℝ) - x) - ((d:ℝ) - x) ^ 2) / 2 := by
      simp only [σ]; nlinarith
    have : s d ≤ Real.exp (Real.log (s x) + ((d:ℝ) - x) * σ
        + lam * (((d:ℝ) - x) - ((d:ℝ) - x) ^ 2) / 2) := by
      rw [← Real.exp_log (hpos d)]; exact Real.exp_le_exp.mpr hlog
    refine this.trans (le_of_eq ?_)
    rw [Real.exp_add, Real.exp_add, Real.exp_log (hpos x)]
    simp only [C, g, ρ]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, sub_mul, Real.exp_sub]
    field_simp
  have hg0 : ∀ d, 0 ≤ g d := fun d => (Real.exp_pos _).le
  set r0 := Real.exp (-(lam / 2))
  have hr0 : 0 ≤ r0 := (Real.exp_pos _).le
  have hr1 : r0 < 1 := by simp only [r0]; rw [Real.exp_lt_one_iff]; linarith
  have hgle : ∀ d, g d ≤ Real.exp (lam / 2) * r0 ^ ((d:ℤ) - x).natAbs := by
    intro d
    simp only [g, r0]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    set e : ℤ := (d:ℤ) - x
    have he : ((d:ℝ) - x) = (e:ℝ) := by simp [e]
    rw [he]
    have key : (e:ℝ) - (e:ℝ) ^ 2 ≤ 1 - (e.natAbs : ℝ) := by
      rcases le_total 0 e with h | h
      · have : (e.natAbs : ℝ) = e := by
          rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast h)]
        rw [this]
        have h' : (0:ℝ) ≤ e := by exact_mod_cast h
        rcases (show e = 0 ∨ 1 ≤ e by omega) with h0 | h1
        · simp [h0]
        · have : (1:ℝ) ≤ e := by exact_mod_cast h1
          nlinarith
      · have : (e.natAbs : ℝ) = -e := by
          rw [Nat.cast_natAbs, abs_of_nonpos (by exact_mod_cast h)]; push_cast; ring
        rw [this]
        nlinarith [sq_nonneg (e:ℝ)]
    nlinarith
  set G := Real.exp (lam / 2) * ∑' z : ℤ, r0 ^ z.natAbs
  have hG : ∀ n, ∑ k ∈ range (n+1), g k ≤ G := by
    intro n
    calc ∑ k ∈ range (n+1), g k ≤ ∑ k ∈ range (n+1), Real.exp (lam / 2) * r0 ^ ((k:ℤ) - x).natAbs :=
          sum_le_sum fun k _ => hgle k
      _ = Real.exp (lam / 2) * ∑ k ∈ range (n+1), r0 ^ ((k:ℤ) - x).natAbs := by rw [mul_sum]
      _ ≤ G := mul_le_mul_of_nonneg_left (natAbs_sum_le r0 hr0 hr1 x (n+1)) (Real.exp_pos _).le
  have h1 : cpow s q (q * x + y) ≤ C ^ q * ρ ^ (q * x + y) * cpow g q (q * x + y) := by
    rw [← cpow_twist]
    exact cpow_mono (fun k => (hpos k).le) hpt q _
  have h2 : cpow g q (q * x + y) ≤ G ^ q := cpow_le_partial hg0 G hG q _
  have hC : C ^ q * ρ ^ (q * x + y) = s x ^ (q - y) * s (x+1) ^ y := by
    have hρ0 : ρ ≠ 0 := (Real.exp_pos _).ne'
    simp only [C]
    rw [div_pow, pow_add, ← pow_mul, mul_comm x q, hρ, div_pow]
    have hsx := (hpos x).ne'
    have : s x ^ q = s x ^ (q - y) * s x ^ y := by rw [← pow_add, Nat.sub_add_cancel hy]
    have hsx1 := (hpos (x+1)).ne'
    rw [this]; field_simp
    rw [← mul_pow, mul_div_cancel₀ _ hsx]
  have hCnn : 0 ≤ C ^ q * ρ ^ (q * x + y) := by
    rw [hC]; exact mul_nonneg (pow_nonneg (hpos _).le _) (pow_nonneg (hpos _).le _)
  calc cpow s q (q * x + y) ≤ C ^ q * ρ ^ (q * x + y) * cpow g q (q * x + y) := h1
    _ ≤ C ^ q * ρ ^ (q * x + y) * G ^ q := mul_le_mul_of_nonneg_left h2 hCnn
    _ = Kc q * (s x ^ (q - y) * s (x+1) ^ y) := by rw [hC, Kc]; ring

lemma Kc_pos : 0 < Kc q := by
  unfold Kc
  apply pow_pos
  apply mul_pos (Real.exp_pos _)
  have hs : Summable (fun z : ℤ => Real.exp (-(Real.log q / 2)) ^ z.natAbs) := by
    have h0 : 0 ≤ Real.exp (-(Real.log q / 2)) := (Real.exp_pos _).le
    have h1 : Real.exp (-(Real.log q / 2)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by have := H.hq; omega))
      linarith
    apply Summable.of_nat_of_neg
    · simpa using summable_geometric_of_lt_one h0 h1
    · simpa using summable_geometric_of_lt_one h0 h1
  exact hs.tsum_pos (fun z => pow_nonneg (Real.exp_pos _).le _) 0 (by simp)

end Hyp
end BG

end

/-! ## Module BG5 -/
section

open Finset Real Filter Topology

namespace BG

/-- the hat function -/
noncomputable def hat (z : ℝ) : ℝ := max 0 (1 - |z|)

lemma hat_cont : Continuous hat := by unfold hat; fun_prop

lemma hat_zero_of {z : ℝ} (h : 1 ≤ |z|) : hat z = 0 := by
  unfold hat; exact max_eq_left (by linarith)

section Interp
variable (Ω : ℕ → ℝ)

/-- piecewise-linear interpolation -/
noncomputable def I (t : ℝ) : ℝ := ∑ k ∈ range (⌊t⌋₊ + 2), Ω k * hat (t - k)

lemma I_eq (t : ℝ) (N : ℕ) (hN : ⌊t⌋₊ + 2 ≤ N) :
    I Ω t = ∑ k ∈ range N, Ω k * hat (t - k) := by
  unfold I
  obtain ⟨e, rfl⟩ : ∃ e, N = (⌊t⌋₊ + 2) + e := ⟨N - (⌊t⌋₊ + 2), by omega⟩
  conv_rhs => rw [sum_range_add]
  rw [sum_eq_zero (s := range e), add_zero]
  intro k _
  rw [hat_zero_of, mul_zero]
  rcases le_or_gt 0 t with ht | ht
  · have := Nat.lt_floor_add_one t
    rw [abs_of_neg (by push_cast; linarith)]; push_cast; linarith
  · rw [Nat.floor_eq_zero.mpr (by linarith)]
    rw [abs_of_neg (by push_cast; linarith)]; push_cast; linarith

lemma I_cont : Continuous (I Ω) := by
  rw [continuous_iff_continuousAt]
  intro t0
  set N := ⌊t0⌋₊ + 3
  have hJ : Continuous (fun t => ∑ k ∈ range N, Ω k * hat (t - k)) := by
    apply continuous_finsetSum; intro k _
    exact continuous_const.mul (hat_cont.comp (continuous_id.sub continuous_const))
  refine hJ.continuousAt.congr ?_
  have hmem : Set.Iio ((⌊t0⌋₊ : ℝ) + 1) ∈ 𝓝 t0 :=
    Iio_mem_nhds (Nat.lt_floor_add_one t0)
  filter_upwards [hmem] with t ht
  rw [I_eq Ω t N]
  have : ⌊t⌋₊ < ⌊t0⌋₊ + 1 := by
    rw [Nat.floor_lt' (by omega)]; push_cast; exact ht
  omega

lemma I_val (n : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    I Ω (n + θ) = (1 - θ) * Ω n + θ * Ω (n+1) := by
  have hfl : ⌊(n:ℝ) + θ⌋₊ < n + 2 := by
    rw [Nat.floor_lt' (by omega)]; push_cast; linarith
  rw [I_eq Ω _ (n+3) (by omega), sum_eq_add_of_mem n (n+1) (by simp) (by simp) (by omega)]
  · have e1 : hat ((n:ℝ) + θ - n) = 1 - θ := by
      unfold hat; rw [show (n:ℝ) + θ - n = θ by ring, abs_of_nonneg h0]
      exact max_eq_right (by linarith)
    have e2 : hat ((n:ℝ) + θ - ((n + 1 : ℕ) : ℝ)) = θ := by
      unfold hat; push_cast
      rw [show (n:ℝ) + θ - (n + 1) = θ - 1 by ring, abs_of_nonpos (by linarith),
        max_eq_right (by linarith)]
      ring
    rw [e1, e2]; ring
  · intro c hc hne
    rw [hat_zero_of, mul_zero]
    have hc' := mem_range.mp hc
    rcases (show c < n ∨ n + 2 ≤ c by omega) with h | h
    · have : (c:ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (n:ℝ) + 2 ≤ c := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith

lemma I_nat (n : ℕ) : I Ω n = Ω n := by
  have := I_val Ω n 0 le_rfl zero_le_one
  simpa using this

end Interp

section Thm81
variable (q : ℕ) (Ω ω : ℕ → ℝ)

/-- `V t = I t / t` and `D t = V t - V (t/q)` -/
noncomputable def V (t : ℝ) : ℝ := I Ω t / t
noncomputable def D (t : ℝ) : ℝ := V Ω t - V Ω (t / q)

variable {q Ω ω}

lemma rel (hq : 2 ≤ q)
    (hrec : ∀ x y, y < q → 2 ≤ q * x + y →
      Ω (q * x + y) = ((q:ℝ) - y) * Ω x + y * Ω (x + 1) + ω (q * x + y))
    {M : ℝ} (hω : ∀ n, 2 ≤ n → |ω n| ≤ M) (t : ℝ) (ht : 2 ≤ t) :
    |I Ω t - q * I Ω (t / q)| ≤ M := by
  set m := ⌊t⌋₊
  set θ := t - m
  have hm : (m:ℝ) ≤ t := Nat.floor_le (by linarith)
  have hm1 : t < m + 1 := Nat.lt_floor_add_one t
  have hm2 : 2 ≤ m := by
    have := Nat.le_floor (show ((2:ℕ):ℝ) ≤ t by exact_mod_cast ht); simpa using this
  have hθ0 : 0 ≤ θ := by simp only [θ]; linarith
  have hθ1 : θ < 1 := by simp only [θ]; linarith
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set x := m / q
  set y := m % q
  have hy : y < q := Nat.mod_lt _ (by omega)
  have hmxy : m = q * x + y := (Nat.div_add_mod m q).symm
  have ht' : t = m + θ := by simp only [θ]; ring
  have htq : t / q = x + (y + θ) / q := by
    rw [ht', hmxy]; push_cast; field_simp; ring
  have hθ'0 : 0 ≤ (y + θ) / q := by positivity
  have hθ'1 : (y + θ) / q ≤ 1 := by
    rw [div_le_one qp]
    have : (y:ℝ) + 1 ≤ q := by exact_mod_cast hy
    linarith
  rw [htq, I_val Ω x _ hθ'0 hθ'1, ht', I_val Ω m _ hθ0 hθ1.le]
  have hΩm := hrec x y hy (by omega)
  have hΩm1 : Ω (m + 1) = ((q:ℝ) - (y + 1)) * Ω x + (y + 1) * Ω (x + 1) + ω (m + 1) := by
    rcases (show y + 1 < q ∨ y + 1 = q by omega) with h | h
    · have := hrec x (y+1) h (by omega)
      rw [show q * x + (y+1) = m + 1 by omega] at this
      rw [this]; push_cast; ring
    · have := hrec (x+1) 0 (by omega) (by nlinarith)
      rw [show q * (x+1) + 0 = m + 1 by rw [hmxy]; nlinarith] at this
      rw [this]
      have hq' : (q:ℝ) = y + 1 := by exact_mod_cast h.symm
      rw [hq']; push_cast; ring
  rw [← hmxy] at hΩm
  rw [hΩm, hΩm1]
  have e : (1 - θ) * (((q:ℝ) - y) * Ω x + y * Ω (x + 1) + ω m)
      + θ * (((q:ℝ) - (y + 1)) * Ω x + (y + 1) * Ω (x + 1) + ω (m + 1))
      - q * ((1 - (y + θ) / q) * Ω x + (y + θ) / q * Ω (x + 1))
      = (1 - θ) * ω m + θ * ω (m + 1) := by
    field_simp; ring
  rw [e]
  have h1 := hω m hm2
  have h2 := hω (m+1) (by omega)
  calc |(1 - θ) * ω m + θ * ω (m + 1)| ≤ |(1 - θ) * ω m| + |θ * ω (m + 1)| := abs_add_le _ _
    _ = (1 - θ) * |ω m| + θ * |ω (m+1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * M + θ * M := by gcongr
    _ = M := by ring

end Thm81
end BG

end

/-! ## Module BG6 -/
section

open Finset Real Filter Topology

namespace BG

section W
variable {q : ℕ} {Ω ω : ℕ → ℝ} {M : ℝ}

/-- the periodic function of Theorem 8.1 -/
noncomputable def Wf (q : ℕ) (Ω : ℕ → ℝ) (u : ℝ) : ℝ :=
  V Ω ((q:ℝ) ^ u) + ∑' j : ℕ, D q Ω ((q:ℝ) ^ (u + j + 1))

lemma D_eq (hq : 2 ≤ q) {t : ℝ} (ht : t ≠ 0) :
    D q Ω t = (I Ω t - q * I Ω (t / q)) / t := by
  have qp : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  unfold D V; field_simp

variable (hq : 2 ≤ q)
    (hrec : ∀ x y, y < q → 2 ≤ q * x + y →
      Ω (q * x + y) = ((q:ℝ) - y) * Ω x + y * Ω (x + 1) + ω (q * x + y))
    (hω : ∀ n, 2 ≤ n → |ω n| ≤ M)
include hq hrec hω

lemma D_bd {t : ℝ} (ht : 2 ≤ t) : |D q Ω t| ≤ M / t := by
  rw [D_eq hq (by linarith), abs_div, abs_of_pos (show (0:ℝ) < t by linarith)]
  exact div_le_div_of_nonneg_right (rel hq hrec hω t ht) (by linarith)

lemma M_nonneg : 0 ≤ M := (abs_nonneg _).trans (hω 2 le_rfl)

lemma Q_facts : (1:ℝ) < q ∧ (2:ℝ) ≤ q := by
  have : (2:ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨by linarith, this⟩

lemma tail_bd {u : ℝ} {J : ℕ} (hu : 0 ≤ u + J) (j : ℕ) :
    |D q Ω ((q:ℝ) ^ (u + ((j + J : ℕ) : ℝ) + 1))| ≤ M * (1 / (q:ℝ)) ^ (j + 1) := by
  obtain ⟨hq1, hq2⟩ := Q_facts hq hrec hω
  have hM := M_nonneg hq hrec hω
  have hpow : (q:ℝ) ^ (j + 1) ≤ (q:ℝ) ^ (u + ((j + J : ℕ) : ℝ) + 1) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq1.le
    push_cast; linarith
  have h2 : 2 ≤ (q:ℝ) ^ (j + 1) := hq2.trans (by
    calc (q:ℝ) = q ^ 1 := (pow_one _).symm
      _ ≤ q ^ (j+1) := pow_le_pow_right₀ hq1.le (by omega))
  refine (D_bd hq hrec hω (h2.trans hpow)).trans ?_
  rw [one_div_pow, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_left hM (by positivity) hpow

lemma summ (u : ℝ) : Summable (fun j : ℕ => D q Ω ((q:ℝ) ^ (u + j + 1))) := by
  obtain ⟨hq1, hq2⟩ := Q_facts hq hrec hω
  set J := ⌈-u⌉₊
  have hJ : 0 ≤ u + J := by have := Nat.le_ceil (-u); linarith
  rw [← summable_nat_add_iff J]
  refine Summable.of_norm_bounded (g := fun j : ℕ => M * (1 / (q:ℝ)) ^ (j + 1)) ?_ ?_
  · apply Summable.mul_left
    simp only [pow_succ]
    apply Summable.mul_right
    exact summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one (by linarith)]; linarith)
  · intro j
    simpa using tail_bd hq hrec hω hJ j

lemma W_periodic : Function.Periodic (Wf q Ω) 1 := by
  intro u
  obtain ⟨hq1, hq2⟩ := Q_facts hq hrec hω
  have hQ0 : (0:ℝ) < q := by linarith
  unfold Wf
  rw [(summ hq hrec hω u).tsum_eq_zero_add]
  have e1 : (q:ℝ) ^ (u + ((0:ℕ):ℝ) + 1) = (q:ℝ) ^ (u + 1) := by simp
  have e2 : ∀ b : ℕ, (q:ℝ) ^ (u + ((b + 1 : ℕ) : ℝ) + 1) = (q:ℝ) ^ (u + 1 + b + 1) := by
    intro b; push_cast; ring_nf
  simp only [e1, e2]
  have e3 : V Ω ((q:ℝ) ^ (u + 1)) = V Ω ((q:ℝ) ^ u) + D q Ω ((q:ℝ) ^ (u + 1)) := by
    unfold D
    rw [Real.rpow_add hQ0, Real.rpow_one, mul_div_cancel_right₀ _ hQ0.ne']
    ring
  rw [e3]; ring

lemma W_err (n : ℕ) (hn : 1 ≤ n) : |Ω n - Wf q Ω (Real.logb q n) * n| ≤ M := by
  obtain ⟨hq1, hq2⟩ := Q_facts hq hrec hω
  have hM := M_nonneg hq hrec hω
  have hQ0 : (0:ℝ) < q := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold Wf
  have hpow : ∀ j : ℕ, (q:ℝ) ^ (Real.logb q n + j + 1) = n * (q:ℝ) ^ (j + 1) := by
    intro j
    rw [show Real.logb q n + j + 1 = Real.logb q n + ((j + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hQ0, Real.rpow_logb hQ0 hq1.ne' hn0, Real.rpow_natCast]
  rw [Real.rpow_logb hQ0 hq1.ne' hn0]
  simp only [hpow]
  have hV : V Ω n = Ω n / n := by unfold V; rw [I_nat]
  rw [hV]
  set r := 1 / (q:ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by simp only [r]; rw [div_lt_one hQ0]; exact hq1
  have hb : ∀ j : ℕ, |D q Ω (n * (q:ℝ) ^ (j + 1))| ≤ M / n * r ^ (j + 1) := by
    intro j
    have h2 : 2 ≤ (n:ℝ) * (q:ℝ) ^ (j + 1) := by
      have : (q:ℝ) ≤ q ^ (j+1) := by
        calc (q:ℝ) = q ^ 1 := (pow_one _).symm
          _ ≤ q ^ (j+1) := pow_le_pow_right₀ hq1.le (by omega)
      nlinarith
    refine (D_bd hq hrec hω h2).trans (le_of_eq ?_)
    simp only [r]; rw [one_div_pow]; field_simp
  have hsg : Summable (fun j : ℕ => M / n * r ^ (j + 1)) := by
    apply Summable.mul_left
    simp only [pow_succ]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_right _
  have hs : Summable (fun j : ℕ => D q Ω (n * (q:ℝ) ^ (j + 1))) :=
    Summable.of_norm_bounded hsg (fun j => by simpa using hb j)
  have htsum : |∑' j : ℕ, D q Ω (n * (q:ℝ) ^ (j + 1))| ≤ M / n := by
    calc |∑' j : ℕ, D q Ω (n * (q:ℝ) ^ (j + 1))|
        ≤ ∑' j : ℕ, |D q Ω (n * (q:ℝ) ^ (j + 1))| := by
          have := norm_tsum_le_tsum_norm (f := fun j : ℕ => D q Ω (n * (q:ℝ) ^ (j + 1)))
            (by simpa only [Real.norm_eq_abs] using hs.abs)
          simpa only [Real.norm_eq_abs] using this
      _ ≤ ∑' j : ℕ, M / n * r ^ (j + 1) := hs.abs.tsum_le_tsum hb hsg
      _ = M / n * (r / (1 - r)) := by
          rw [tsum_mul_left]; congr 1
          simp only [pow_succ]
          rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]; ring
      _ ≤ M / n := by
          have : r / (1 - r) ≤ 1 := by
            rw [div_le_one (by linarith)]
            have : r ≤ 1 / 2 := by
              simp only [r]; rw [div_le_div_iff₀ hQ0 (by norm_num)]; linarith
            linarith
          have : 0 ≤ M / n := by positivity
          nlinarith
  have e : Ω n - (Ω n / n + ∑' j : ℕ, D q Ω (n * (q:ℝ) ^ (j + 1))) * n
      = -(n * ∑' j : ℕ, D q Ω (n * (q:ℝ) ^ (j + 1))) := by
    field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos hn0]
  calc (n:ℝ) * |∑' j : ℕ, D q Ω (n * (q:ℝ) ^ (j + 1))| ≤ n * (M / n) :=
        mul_le_mul_of_nonneg_left htsum hn0.le
    _ = M := by field_simp

lemma D_comp_cont (c : ℝ) : Continuous (fun u : ℝ => D q Ω ((q:ℝ) ^ (u + c))) := by
  obtain ⟨hq1, hq2⟩ := Q_facts hq hrec hω
  have hQ0 : (0:ℝ) < q := by linarith
  have hp : Continuous (fun u : ℝ => (q:ℝ) ^ (u + c)) :=
    continuous_const.rpow (by fun_prop) (fun _ => Or.inl hQ0.ne')
  have hpos : ∀ u : ℝ, (q:ℝ) ^ (u + c) ≠ 0 := fun u => (Real.rpow_pos_of_pos hQ0 _).ne'
  unfold D V
  apply Continuous.sub
  · exact ((I_cont Ω).comp hp).div hp hpos
  · exact ((I_cont Ω).comp (hp.div_const _)).div (hp.div_const _)
      (fun u => div_ne_zero (hpos u) hQ0.ne')

lemma W_cont : Continuous (Wf q Ω) := by
  obtain ⟨hq1, hq2⟩ := Q_facts hq hrec hω
  have hQ0 : (0:ℝ) < q := by linarith
  rw [continuous_iff_continuousAt]
  intro u0
  set a := u0 - 1
  set J := ⌈-a⌉₊
  have hJ : -a ≤ J := Nat.le_ceil _
  set F : ℝ → ℝ := fun u => V Ω ((q:ℝ) ^ u)
      + ∑ j ∈ range J, D q Ω ((q:ℝ) ^ (u + j + 1))
      + ∑' j : ℕ, D q Ω ((q:ℝ) ^ (u + ((j + J : ℕ) : ℝ) + 1))
  have hWF : Wf q Ω = F := by
    funext u
    simp only [F, Wf]
    rw [add_assoc, (summ hq hrec hω u).sum_add_tsum_nat_add]
  rw [hWF]
  have hp : Continuous (fun u : ℝ => (q:ℝ) ^ u) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl hQ0.ne')
  have c1 : Continuous (fun u : ℝ => V Ω ((q:ℝ) ^ u)) := by
    unfold V
    exact ((I_cont Ω).comp hp).div hp (fun u => (Real.rpow_pos_of_pos hQ0 _).ne')
  have c2 : Continuous (fun u : ℝ => ∑ j ∈ range J, D q Ω ((q:ℝ) ^ (u + j + 1))) := by
    apply continuous_finsetSum; intro j _
    have := D_comp_cont hq hrec hω ((j:ℝ) + 1)
    simpa [add_assoc] using this
  have c3 : ContinuousOn (fun u : ℝ => ∑' j : ℕ, D q Ω ((q:ℝ) ^ (u + ((j + J : ℕ) : ℝ) + 1)))
      (Set.Ioi a) := by
    apply continuousOn_tsum (u := fun j : ℕ => M * (1 / (q:ℝ)) ^ (j + 1))
    · intro j
      have := D_comp_cont hq hrec hω (((j + J : ℕ) : ℝ) + 1)
      simpa [add_assoc] using this.continuousOn
    · apply Summable.mul_left
      simp only [pow_succ]
      apply Summable.mul_right
      exact summable_geometric_of_lt_one (by positivity)
        (by rw [div_lt_one hQ0]; exact hq1)
    · intro j u hu
      have hu' : 0 ≤ u + J := by simp only [Set.mem_Ioi] at hu; linarith
      simpa using tail_bd hq hrec hω hu' j
  have hF : ContinuousOn F (Set.Ioi a) := (c1.continuousOn.add c2.continuousOn).add c3
  exact hF.continuousAt (Ioi_mem_nhds (by simp [a]))

/-- BGMR Theorem 8.1 with `κ = 0`, without trees -/
theorem thm81 : ∃ W : ℝ → ℝ, Continuous W ∧ Function.Periodic W 1 ∧
    ∀ n : ℕ, 1 ≤ n → |Ω n - W (Real.logb q n) * n| ≤ M :=
  ⟨Wf q Ω, W_cont hq hrec hω, W_periodic hq hrec hω, W_err hq hrec hω⟩

end W
end BG

end

/-! ## Module BG7 -/
section

open Finset Real

namespace BG

/-- the normalised error `Ω_n = log_q r_n + n²/(2(q-1)) + ½ n log_q n − n/2` -/
noncomputable def Om (q : ℕ) (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.logb q (r n) + (n:ℝ) ^ 2 / (2 * ((q:ℝ) - 1)) + 1 / 2 * n * Real.logb q n - n / 2

noncomputable def om (q : ℕ) (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  Om q r n - (((q:ℝ) - (n % q : ℕ)) * Om q r (n / q) + ((n % q : ℕ) : ℝ) * Om q r (n / q + 1))

lemma om_rec {q : ℕ} (hq : 2 ≤ q) (r : ℕ → ℝ) (x y : ℕ) (hy : y < q) :
    Om q r (q * x + y) = ((q:ℝ) - y) * Om q r x + y * Om q r (x + 1) + om q r (q * x + y) := by
  have h1 : (q * x + y) / q = x := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, add_zero]
  have h2 : (q * x + y) % q = y := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  unfold om; rw [h1, h2]; ring

/-- `φ a = a log a − a log m`, i.e. `a log (a/m)` -/
lemma phi_bounds {a m : ℝ} (ha : 0 ≤ a) (hm : 0 < m) :
    a - m ≤ a * Real.log a - a * Real.log m ∧
      a * Real.log a - a * Real.log m ≤ a * (a - m) / m := by
  rcases ha.lt_or_eq with ha | rfl
  · have e : a * Real.log a - a * Real.log m = a * Real.log (a / m) := by
      rw [Real.log_div ha.ne' hm.ne']; ring
    rw [e]
    have l1 := Real.one_sub_inv_le_log_of_pos (div_pos ha hm)
    have l2 := Real.log_le_sub_one_of_pos (div_pos ha hm)
    constructor
    · have : a * (1 - (a / m)⁻¹) = a - m := by field_simp
      nlinarith
    · have : a * (a / m - 1) = a * (a - m) / m := by field_simp
      nlinarith
  · simp; linarith

namespace Hyp
variable {q : ℕ} {r : ℕ → ℝ} (H : Hyp q r)
include H

lemma rpos (k : ℕ) : 0 < r k := by
  have h := H.pos k
  unfold sOf at h
  have := pow_pos H.qpos ((k+1).choose 2)
  exact (div_pos_iff_of_pos_right this).mp h

lemma log_r (k : ℕ) : Real.log (r k) = ((k+1).choose 2 : ℕ) * Real.log q + Real.log (sOf q r k) := by
  have hq0 := H.qpos
  unfold sOf
  rw [Real.log_div (H.rpos k).ne' (pow_ne_zero _ hq0.ne'), Real.log_pow]; ring

/-- the bound for `ω_n` -/
lemma om_bound (n : ℕ) (hn : 2 ≤ n) :
    |om q r n| ≤ Real.log (Kc q) / Real.log q + (q:ℝ) ^ 2 / 2 + (q:ℝ) ^ 2 / (2 * Real.log q) := by
  have hq := H.hq
  have qp := H.qpos
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have lq : 0 < Real.log q := Real.log_pos (by linarith)
  set x := n / q
  set y := n % q
  have hy : y < q := Nat.mod_lt _ (by omega)
  have hnxy : n = q * x + y := (Nat.div_add_mod n q).symm
  have hyr : (y:ℝ) < q := by exact_mod_cast hy
  have hy0 : (0:ℝ) ≤ y := by positivity
  have hx0 : (0:ℝ) ≤ x := by positivity
  have hnr : (n:ℝ) = q * x + y := by rw [hnxy]; push_cast; ring
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- the bound (41)
  set B := sOf q r x ^ (q - y) * sOf q r (x+1) ^ y
  have hB : 0 < B := mul_pos (pow_pos (H.pos _) _) (pow_pos (H.pos _) _)
  have hrn : r n = cpow (sOf q r) q (q * x + y) := by rw [← hnxy]; exact H.hrec n
  have hlo : B ≤ r n := hrn ▸ H.lower x y hy.le
  have hhi : r n ≤ Kc q * B := hrn ▸ H.upper x y hy.le
  have hK := H.Kc_pos
  set T := (Real.log (r n) - Real.log B) / Real.log q
  have hT0 : 0 ≤ T := div_nonneg (by linarith [Real.log_le_log hB hlo]) lq.le
  have hT1 : T ≤ Real.log (Kc q) / Real.log q := by
    apply div_le_div_of_nonneg_right _ lq.le
    have := Real.log_le_log (H.rpos n) hhi
    rw [Real.log_mul hK.ne' hB.ne'] at this; linarith
  have hlogB : Real.log B = ((q - y : ℕ) : ℝ) * Real.log (sOf q r x) + y * Real.log (sOf q r (x+1)) := by
    rw [Real.log_mul (pow_ne_zero _ (H.pos _).ne') (pow_ne_zero _ (H.pos _).ne'),
      Real.log_pow, Real.log_pow]
  -- the log part
  set m := (n:ℝ) / q
  have hm : 0 < m := by positivity
  have hlogm : Real.log m = Real.log n - Real.log q := Real.log_div hn0.ne' qp.ne'
  set φ : ℝ → ℝ := fun a => a * Real.log a - a * Real.log m
  set S := ((q:ℝ) - y) * φ x + y * φ (x + 1)
  have hS0 : 0 ≤ S := by
    have h1 := (phi_bounds hx0 hm).1
    have h2 := (phi_bounds (show (0:ℝ) ≤ x + 1 by linarith) hm).1
    have : ((q:ℝ) - y) * (x - m) + y * (x + 1 - m) ≤ S :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
        (mul_le_mul_of_nonneg_left h2 hy0)
    have e : ((q:ℝ) - y) * (x - m) + y * (x + 1 - m) = 0 := by
      simp only [m]; rw [hnr]; field_simp; ring
    linarith
  have hS1 : S ≤ (q:ℝ) ^ 2 := by
    have h1 := (phi_bounds hx0 hm).2
    have h2 := (phi_bounds (show (0:ℝ) ≤ x + 1 by linarith) hm).2
    have : S ≤ ((q:ℝ) - y) * (x * (x - m) / m) + y * ((x + 1) * (x + 1 - m) / m) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
        (mul_le_mul_of_nonneg_left h2 hy0)
    have e : ((q:ℝ) - y) * (x * (x - m) / m) + y * ((x + 1) * (x + 1 - m) / m)
        = y * ((q:ℝ) - y) / n := by
      simp only [m]; rw [hnr]; field_simp; ring
    rw [e] at this
    have hn1 : (1:ℝ) ≤ n := by linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]
    have : y * ((q:ℝ) - y) / n ≤ y * ((q:ℝ) - y) := div_le_self (by nlinarith) hn1
    nlinarith
  -- the identity
  have key : om q r n = T - y * ((q:ℝ) - y) / (2 * ((q:ℝ) - 1)) - S / (2 * Real.log q) := by
    have e1 : om q r n = Om q r (q * x + y) - (((q:ℝ) - y) * Om q r x + y * Om q r (x + 1)) := by
      rw [om_rec hq r x y hy, ← hnxy]; ring
    rw [e1, ← hnxy]
    unfold Om
    simp only [Real.logb, T, S, φ]
    rw [BG.Hyp.log_r H n, BG.Hyp.log_r H x, BG.Hyp.log_r H (x+1), hlogB, hlogm]
    rw [Nat.cast_sub hy.le]
    simp only [Nat.cast_choose_two]
    push_cast
    rw [hnr]
    have hq1ne : (q:ℝ) - 1 ≠ 0 := by linarith
    have hlq : Real.log q ≠ 0 := lq.ne'
    field_simp
    ring
  rw [key]
  have hq1 : (1:ℝ) ≤ (q:ℝ) - 1 := by linarith
  have hyy : y * ((q:ℝ) - y) / (2 * ((q:ℝ) - 1)) ≤ (q:ℝ) ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hyy0 : 0 ≤ y * ((q:ℝ) - y) / (2 * ((q:ℝ) - 1)) := by
    apply div_nonneg (by nlinarith) (by linarith)
  have hSq : S / (2 * Real.log q) ≤ (q:ℝ) ^ 2 / (2 * Real.log q) :=
    div_le_div_of_nonneg_right hS1 (by linarith)
  have hSq0 : 0 ≤ S / (2 * Real.log q) := div_nonneg hS0 (by linarith)
  have hKl : 0 ≤ Real.log (Kc q) / Real.log q := hT0.trans hT1
  rw [abs_le]; constructor <;> linarith

end Hyp

/-- **Conjecture 9.4 of Buhler–Goldstein–Moews–Rosenberg**, for every integer `q ≥ 2`. -/
theorem conjecture_9_4 {q : ℕ} {r : ℕ → ℝ} (H : Hyp q r) :
    ∃ W : ℝ → ℝ, Continuous W ∧ Function.Periodic W 1 ∧ ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n →
      |Real.logb q (r n) - (-(n:ℝ) ^ 2 / (2 * ((q:ℝ) - 1)) - 1 / 2 * n * Real.logb q n
        + (1 / 2 + W (Real.logb q n)) * n)| ≤ K := by
  obtain ⟨W, hW, hP, hE⟩ := thm81 H.hq (fun x y hy _ => om_rec H.hq r x y hy) (H.om_bound)
  refine ⟨W, hW, hP, Real.log (Hyp.Kc q) / Real.log q + (q:ℝ) ^ 2 / 2 + (q:ℝ) ^ 2 / (2 * Real.log q),
    fun n hn => ?_⟩
  have := hE n hn
  unfold Om at this
  convert this using 2
  ring

end BG

end

/-! ## Module BG8 -/
section

open Finset

namespace BG

lemma conv_antidiag (a b : ℕ → ℝ) (n : ℕ) :
    conv a b n = ∑ p ∈ antidiagonal n, a p.1 * b p.2 := by
  rw [← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- `cpow a k n` is the sum over compositions of `n` into `k` parts, as in BGMR (21). -/
lemma cpow_tuple (a : ℕ → ℝ) (k n : ℕ) :
    cpow a k n = ∑ b ∈ Nat.antidiagonalTuple k n, ∏ i, a (b i) := by
  induction k generalizing n with
  | zero =>
    rcases n with _ | n
    · simp [cpow_zero, Nat.antidiagonalTuple_zero_zero]
    · simp [cpow_zero, Nat.antidiagonalTuple_zero_succ]
  | succ k ih =>
    rw [cpow_succ, conv_antidiag]
    simp_rw [ih, mul_sum]
    rw [sum_sigma']
    refine sum_bij' (fun x _ => Fin.cons x.1.1 x.2) (fun b _ => ⟨(b 0, n - b 0), Fin.tail b⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨u, v⟩, c⟩ hx
      simp only [mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Nat.mem_antidiagonalTuple] at hx ⊢
      rw [Fin.sum_cons]; omega
    · intro b hb
      simp only [Nat.mem_antidiagonalTuple] at hb
      simp only [mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Nat.mem_antidiagonalTuple]
      rw [Fin.sum_univ_succ] at hb
      refine ⟨by omega, ?_⟩
      simp only [Fin.tail]; omega
    · rintro ⟨⟨u, v⟩, c⟩ hx
      simp only [mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [Fin.cons_zero, Fin.tail_cons]
      congr; omega
    · intro b _
      simp [Fin.cons_self_tail]
    · rintro ⟨⟨u, v⟩, c⟩ _
      simp [Fin.prod_univ_succ]

/-- the hypotheses with BGMR's identity (21) written exactly as a sum over `b ∈ ℕ^q, |b| = n` -/
theorem conjecture_9_4' {q : ℕ} (hq : 2 ≤ q) {r : ℕ → ℝ} (h0 : r 0 = 1) (h1 : r 1 = 1)
    (h21 : ∀ n, r n = ∑ b ∈ Nat.antidiagonalTuple q n,
      ∏ i, r (b i) / (q : ℝ) ^ ((b i + 1).choose 2)) :
    ∃ W : ℝ → ℝ, Continuous W ∧ Function.Periodic W 1 ∧ ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n →
      |Real.logb q (r n) - (-(n:ℝ) ^ 2 / (2 * ((q:ℝ) - 1)) - 1 / 2 * n * Real.logb q n
        + (1 / 2 + W (Real.logb q n)) * n)| ≤ K :=
  conjecture_9_4 ⟨hq, h0, h1, fun n => by rw [cpow_tuple]; exact h21 n⟩

end BG

end

/-! ## Module BG9 -/
section

open Finset

namespace BG

lemma cpow_one_index (c : ℕ → ℝ) (j : ℕ) : cpow c j 1 = j * c 0 ^ (j - 1) * c 1 := by
  induction j with
  | zero => simp [cpow_zero]
  | succ j ih =>
    rw [cpow_succ, conv, sum_range_succ, sum_range_one, ih, cpow_zero_index]
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.sub_self]
      rw [pow_succ]; ring

lemma q_lt_pow {q : ℕ} (hq : 2 ≤ q) (N : ℕ) (hN : 1 ≤ N) :
    (q:ℝ) < (q:ℝ) ^ ((N+2).choose 2) := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hc : 2 ≤ (N+2).choose 2 := by
    rw [Nat.choose_two_right]
    have : 2 * 2 ≤ (N+2) * (N+2-1) := by
      have : 2 ≤ N + 2 - 1 := by omega
      nlinarith
    omega
  calc (q:ℝ) = q ^ 1 := (pow_one _).symm
    _ < q ^ 2 := pow_lt_pow_right₀ (by linarith) (by norm_num)
    _ ≤ q ^ ((N+2).choose 2) := pow_le_pow_right₀ (by linarith) hc

/-- the sequence of BGMR Section 5, built by recursion on prefixes -/
noncomputable def rr (q : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | N+1 => Function.update (rr q N) (N+1)
      (if N = 0 then 1 else
        cpow (fun k => rr q N k / (q:ℝ) ^ ((k+1).choose 2)) q (N+1)
          / (1 - (q:ℝ) / (q:ℝ) ^ ((N+2).choose 2)))

lemma rr_zero_above (q : ℕ) : ∀ N k, N < k → rr q N k = 0 := by
  intro N
  induction N with
  | zero => intro k hk; simp [rr, show k ≠ 0 by omega]
  | succ N ih =>
    intro k hk
    simp only [rr]
    rw [Function.update_of_ne (by omega), ih k (by omega)]

lemma rr_stable (q : ℕ) : ∀ N k, k ≤ N → ∀ M, N ≤ M → rr q M k = rr q N k := by
  intro N k hk M hM
  induction M, hM using Nat.le_induction with
  | base => rfl
  | succ M hNM ih =>
    simp only [rr]
    rw [Function.update_of_ne (by omega), ih]

/-- the sequence `r_n` of BGMR Section 5 -/
noncomputable def rBGMR (q : ℕ) (n : ℕ) : ℝ := rr q n n

lemma rr_eq (q : ℕ) {N k : ℕ} (hk : k ≤ N) : rr q N k = rBGMR q k :=
  rr_stable q k k le_rfl N hk

/-- existence: the sequence defined in BGMR Section 5 satisfies the hypotheses -/
theorem exists_hyp {q : ℕ} (hq : 2 ≤ q) : Hyp q (rBGMR q) := by
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h0 : rBGMR q 0 = 1 := by simp [rBGMR, rr]
  have h1 : rBGMR q 1 = 1 := by simp [rBGMR, rr]
  refine ⟨hq, h0, h1, fun n => ?_⟩
  set s := sOf q (rBGMR q)
  have hs0 : s 0 = 1 := by simp [s, sOf, h0]
  rcases n with _ | _ | N
  · rw [cpow_zero_index, hs0, one_pow, h0]
  · rw [cpow_one_index, hs0, one_pow, mul_one]
    simp only [s, sOf, h1]; simp; rw [mul_inv_cancel₀ qp.ne']
  · -- n = N + 2
    set n := N + 1 + 1
    have hsplit := cpow_split s (show 1 ≤ n by omega) q
    rw [hs0, one_pow, mul_one] at hsplit
    set Sg := cpow (fun k => rr q (N+1) k / (q:ℝ) ^ ((k+1).choose 2)) q n
    have hS : cpow (Function.update s n 0) q n = Sg := by
      refine cpow_congr (fun k hk => ?_) q
      by_cases h : k = n
      · rw [h, Function.update_self, rr_zero_above q (N+1) n (by omega)]; simp
      · rw [Function.update_of_ne h]
        simp only [s, sOf]
        rw [rr_eq q (show k ≤ N + 1 by omega)]
    have hval : rBGMR q n = Sg / (1 - (q:ℝ) / (q:ℝ) ^ ((N+1+2).choose 2)) := by
      simp only [rBGMR, n]
      rw [rr.eq_2, Function.update_self, if_neg (by omega)]
    rw [hsplit, hS]
    have hlt := q_lt_pow hq (N+1) (by omega)
    have hC : (n+1).choose 2 = (N+1+2).choose 2 := rfl
    have hP : (0:ℝ) < (q:ℝ) ^ ((N+1+2).choose 2) := by positivity
    have hne : 1 - (q:ℝ) / (q:ℝ) ^ ((N+1+2).choose 2) ≠ 0 := by
      intro h; have h' : (q:ℝ) / (q:ℝ) ^ ((N+1+2).choose 2) = 1 := by linarith
      rw [div_eq_one_iff_eq (by positivity)] at h'; linarith
    simp only [s, sOf, hC]
    rw [hval]
    field_simp
    ring

/-- uniqueness: the hypotheses determine `r` -/
theorem hyp_unique {q : ℕ} {r r' : ℕ → ℝ} (H : Hyp q r) (H' : Hyp q r') : r = r' := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | N
    · rw [H.h0, H'.h0]
    · rw [H.h1, H'.h1]
    · set n := N + 1 + 1
      have key : ∀ {r : ℕ → ℝ}, Hyp q r → r n * (1 - (q:ℝ) / (q:ℝ) ^ ((N+1+2).choose 2))
          = cpow (Function.update (sOf q r) n 0) q n := by
        intro r H
        have h := H.hrec n
        rw [cpow_split _ (show 1 ≤ n by omega), show sOf q r 0 = 1 from H.s0, one_pow, mul_one] at h
        have hP : (0:ℝ) < (q:ℝ) ^ ((N+1+2).choose 2) := by
          have := H.qpos; positivity
        have hsn : sOf q r n = r n / (q:ℝ) ^ ((N+1+2).choose 2) := rfl
        rw [hsn] at h
        calc r n * (1 - (q:ℝ) / (q:ℝ) ^ ((N+1+2).choose 2))
            = r n - q * (r n / (q:ℝ) ^ ((N+1+2).choose 2)) := by ring
          _ = _ := by linarith
      have hS : cpow (Function.update (sOf q r) n 0) q n = cpow (Function.update (sOf q r') n 0) q n := by
        refine cpow_congr (fun k hk => ?_) q
        by_cases h : k = n
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
          simp only [sOf]; rw [ih k (by omega)]
      have hne : 1 - (q:ℝ) / (q:ℝ) ^ ((N+1+2).choose 2) ≠ 0 := by
        have hlt := q_lt_pow H.hq (N+1) (by omega)
        intro h; have h' : (q:ℝ) / (q:ℝ) ^ ((N+1+2).choose 2) = 1 := by linarith
        rw [div_eq_one_iff_eq (by have := H.qpos; positivity)] at h'; linarith
      have := (key H).trans (hS.trans (key H').symm)
      exact mul_right_cancel₀ hne this

/-- Conjecture 9.4 for the sequence `r_n` of BGMR Section 5 itself -/
theorem conjecture_9_4_BGMR {q : ℕ} (hq : 2 ≤ q) :
    ∃ W : ℝ → ℝ, Continuous W ∧ Function.Periodic W 1 ∧ ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n →
      |Real.logb q (rBGMR q n) - (-(n:ℝ) ^ 2 / (2 * ((q:ℝ) - 1)) - 1 / 2 * n * Real.logb q n
        + (1 / 2 + W (Real.logb q n)) * n)| ≤ K :=
  conjecture_9_4 (exists_hyp hq)

end BG

end

/-! ## Module BQ1 -/
section

open Polynomial Complex

namespace BQ

/-- positive coefficients up to the degree, and no zeros off the real axis -/
def Good (p : ℝ[X]) : Prop :=
  (∀ k ≤ p.natDegree, 0 < p.coeff k) ∧ ∀ z : ℂ, z.im ≠ 0 → aeval z p ≠ 0

lemma aeval_ofReal (p : ℝ[X]) (x : ℝ) : aeval (x : ℂ) p = ((Polynomial.eval x p : ℝ) : ℂ) := by
  rw [aeval_def, eval₂_eq_sum_range, eval_eq_sum_range]; push_cast; rfl

lemma eval_pos_of_nonneg {p : ℝ[X]} (hp : ∀ k ≤ p.natDegree, 0 < p.coeff k) {x : ℝ}
    (hx : 0 ≤ x) : 0 < p.eval x := by
  rw [eval_eq_sum_range, Finset.sum_range_succ']
  have h0 := hp 0 (Nat.zero_le _)
  have : 0 ≤ ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) * x ^ (i + 1) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp _ (by
      have := Finset.mem_range.mp hi; omega)).le (pow_nonneg hx _)
  simpa using add_pos_of_nonneg_of_pos this h0

lemma roots_neg {p : ℝ[X]} (hp : Good p) {r : ℂ} (hr : r ∈ (p.map Complex.ofRealHom).roots) :
    r.im = 0 ∧ r.re < 0 := by
  have hp0 : p ≠ 0 := by
    intro h; have := hp.1 0 (Nat.zero_le _); simp [h] at this
  have hroot : aeval r p = 0 := by
    have := (mem_roots (Polynomial.map_ne_zero hp0)).mp hr
    rw [IsRoot, eval_map] at this; rw [aeval_def]; exact this
  have him : r.im = 0 := by
    by_contra h; exact hp.2 r h hroot
  refine ⟨him, ?_⟩
  by_contra hre; push Not at hre
  have hr' : r = (r.re : ℂ) := by apply Complex.ext <;> simp [him]
  rw [hr', aeval_ofReal] at hroot
  have := eval_pos_of_nonneg hp.1 hre
  have : ((Polynomial.eval r.re p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this.ne'
  exact this hroot

/-- logarithmic derivative of a product of linear factors -/
lemma eval_deriv_prod (s : Multiset ℂ) (z : ℂ) (hz : ∀ r ∈ s, z ≠ r) :
    eval z (derivative (s.map (fun r => X - C r)).prod)
      = eval z (s.map (fun r => X - C r)).prod * (s.map (fun r => 1 / (z - r))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hza : z - a ≠ 0 := sub_ne_zero.mpr (hz a (Multiset.mem_cons_self _ _))
    rw [Multiset.map_cons, Multiset.prod_cons, derivative_mul, Multiset.map_cons,
      Multiset.sum_cons, eval_add, eval_mul, eval_mul, ih (fun r hr => hz r
        (Multiset.mem_cons_of_mem hr))]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, eval_sub, eval_X,
      eval_C, eval_mul]
    field_simp

/-- the imaginary parts of `z/(z - r)` all have the sign of `Im z` -/
lemma im_sum_ne (s : Multiset ℂ) (hs : ∀ r ∈ s, r.im = 0 ∧ r.re < 0) (hs0 : s ≠ 0)
    (z : ℂ) (hz : z.im ≠ 0) : (s.map (fun r => z / (z - r))).sum.im ≠ 0 := by
  have key : ∀ r ∈ s, 0 < z.im * (z / (z - r)).im := by
    intro r hr
    obtain ⟨h1, h2⟩ := hs r hr
    have hne : z - r ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp [h1] at this; exact hz this
    have hn : 0 < Complex.normSq (z - r) := Complex.normSq_pos.mpr hne
    rw [Complex.div_im]
    have e1 : (z - r).re = z.re - r.re := by simp
    have e2 : (z - r).im = z.im := by simp [h1]
    rw [e1, e2]
    have : z.im * (z.im * (z.re - r.re) / Complex.normSq (z - r) - z.re * z.im / Complex.normSq (z - r))
        = z.im ^ 2 * (-r.re) / Complex.normSq (z - r) := by
      field_simp; ring
    rw [this]
    apply div_pos _ hn
    exact mul_pos (by positivity) (by linarith)
  have hsum : 0 < z.im * (s.map (fun r => z / (z - r))).sum.im := by
    have him : ∀ t : Multiset ℂ, t.sum.im = (t.map Complex.im).sum := fun t => by
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih => simp [ih]
    rw [him, Multiset.map_map, ← Multiset.sum_map_mul_left]
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs0
    rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.sum_cons]
    apply add_pos_of_pos_of_nonneg (key a ha)
    apply Multiset.sum_nonneg
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact (key b (Multiset.mem_of_mem_erase hb)).le
  intro h; rw [h, mul_zero] at hsum; exact lt_irrefl _ hsum

end BQ

end

/-! ## Module BQ2 -/
section

open Polynomial Complex

namespace BQ

lemma coeff_mult (p : ℝ[X]) (γ : ℝ) (k : ℕ) :
    (p + C γ * X * derivative p).coeff k = (1 + γ * k) * p.coeff k := by
  rw [coeff_add, mul_assoc, coeff_C_mul]
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma natDegree_mult {p : ℝ[X]} (γ : ℝ) (hγ : 1 + γ * p.natDegree ≠ 0) (hp : p ≠ 0) :
    (p + C γ * X * derivative p).natDegree = p.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_mult, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hk), mul_zero]
  · rw [coeff_mult]
    exact mul_ne_zero hγ (leadingCoeff_ne_zero.mpr hp)

lemma factor (p : ℝ[X]) (hp : p ≠ 0) :
    p.map Complex.ofRealHom = C ((p.map Complex.ofRealHom).leadingCoeff) *
      ((p.map Complex.ofRealHom).roots.map (fun r => X - C r)).prod :=
  (C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree).symm

theorem mult_good {p : ℝ[X]} (hp : Good p) (γ : ℝ) (hγ : ∀ k ≤ p.natDegree, 0 < 1 + γ * k) :
    Good (p + C γ * X * derivative p) := by
  have hp0 : p ≠ 0 := by
    intro h; have := hp.1 0 (Nat.zero_le _); simp [h] at this
  have hdeg := natDegree_mult γ (hγ _ le_rfl).ne' hp0
  refine ⟨fun k hk => ?_, fun z hz => ?_⟩
  · rw [hdeg] at hk
    rw [coeff_mult]; exact mul_pos (hγ k hk) (hp.1 k hk)
  · set P := p.map Complex.ofRealHom
    set s := P.roots
    set E := (s.map (fun r => X - C r)).prod
    have hP : P = C P.leadingCoeff * E := factor p hp0
    have hzs : ∀ r ∈ s, z ≠ r := by
      intro r hr h; have := (roots_neg hp hr).1; rw [← h] at this; exact hz this
    have hev : aeval z p = P.leadingCoeff * eval z E := by
      rw [aeval_def, ← eval_map]
      change eval z P = _
      conv_lhs => rw [hP]
      rw [eval_mul, eval_C]
    have hevd : aeval z (derivative p) = P.leadingCoeff * (eval z E *
        (s.map (fun r => 1 / (z - r))).sum) := by
      rw [aeval_def, ← eval_map]
      change eval z (map Complex.ofRealHom (derivative p)) = _
      rw [← derivative_map]
      change eval z (derivative P) = _
      conv_lhs => rw [hP]
      rw [derivative_C_mul, eval_mul, eval_C, eval_deriv_prod s z hzs]
    have hE : P.leadingCoeff * eval z E ≠ 0 := by rw [← hev]; exact hp.2 z hz
    have hg : aeval z (p + C γ * X * derivative p) = P.leadingCoeff * eval z E *
        (1 + γ * (s.map (fun r => z / (z - r))).sum) := by
      rw [map_add, map_mul, map_mul, aeval_C, aeval_X, hev, hevd]
      have : (s.map (fun r => z / (z - r))).sum = z * (s.map (fun r => 1 / (z - r))).sum := by
        rw [← Multiset.sum_map_mul_left]; congr 1; apply Multiset.map_congr rfl
        intro r _; ring
      rw [this]; simp only [Complex.coe_algebraMap]; ring
    rw [hg]
    refine mul_ne_zero hE ?_
    by_cases hs0 : s = 0
    · simp [hs0]
    · intro h
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_add, Complex.zero_im] at him
      have hne := im_sum_ne s (fun r hr => roots_neg hp hr) hs0 z hz
      have hγ0 : γ = 0 := by
        rcases mul_eq_zero.mp him with h1 | h1
        · exact h1
        · exact absurd h1 hne
      rw [hγ0] at h; simp at h

end BQ

end

/-! ## Module BQ3 -/
section

open Polynomial Complex

namespace BQ

/-- the constant in the lower bound -/
noncomputable def Mz (z : ℂ) : ℝ := 4 * |z.re| * (1 + Real.log (Complex.normSq z / z.im ^ 2))

lemma ns_lb (z : ℂ) (hz : z.im ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(Mz z * t)) ≤ Complex.normSq (1 + Complex.ofReal t * z) := by
  set x := z.re; set y := z.im
  have hns : Complex.normSq z = x ^ 2 + y ^ 2 := by rw [Complex.normSq_apply]; ring
  have hy2 : 0 < y ^ 2 := by positivity
  have hL : 0 ≤ Real.log (Complex.normSq z / y ^ 2) := by
    apply Real.log_nonneg; rw [hns, le_div_iff₀ hy2]; nlinarith [sq_nonneg x]
  set L := Real.log (Complex.normSq z / y ^ 2)
  have hval : Complex.normSq (1 + Complex.ofReal t * z) = (1 + t * x) ^ 2 + (t * y) ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [hval]
  have hax := abs_nonneg x
  rcases le_or_gt (4 * t * |x|) 1 with h | h
  · set u := t * |x|
    have hu0 : 0 ≤ u := mul_nonneg ht hax
    have h1 : 1 - 2 * u ≤ (1 + t * x) ^ 2 + (t * y) ^ 2 := by
      have : -u ≤ t * x := by
        have := neg_abs_le x; have := mul_le_mul_of_nonneg_left this ht; linarith
      nlinarith [sq_nonneg (t*y), sq_nonneg u]
    have h2 : Real.exp (-(4 * u)) ≤ 1 - 2 * u := by
      have e := Real.add_one_le_exp (4 * u)
      rw [Real.exp_neg]
      have hp : 0 < Real.exp (4 * u) := Real.exp_pos _
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith
    have h3 : -(Mz z * t) ≤ -(4 * u) := by
      unfold Mz; simp only [neg_le_neg_iff]
      change 4 * u ≤ 4 * |x| * (1 + L) * t
      nlinarith [mul_nonneg (mul_nonneg hax ht) hL]
    exact (Real.exp_le_exp.mpr h3).trans (h2.trans h1)
  · have hkey : y ^ 2 ≤ ((1 + t * x) ^ 2 + (t * y) ^ 2) * (x ^ 2 + y ^ 2) := by
      have : ((1 + t * x) ^ 2 + (t * y) ^ 2) * (x ^ 2 + y ^ 2) = (x + t * (x^2+y^2)) ^ 2 + y ^ 2 := by
        ring
      rw [this]; nlinarith [sq_nonneg (x + t * (x^2+y^2))]
    have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
    have h1 : Real.exp (-L) = y ^ 2 / (x ^ 2 + y ^ 2) := by
      rw [Real.exp_neg, Real.exp_log (by rw [hns]; positivity), hns, inv_div]
    have h3 : -(Mz z * t) ≤ -L := by
      unfold Mz; simp only [neg_le_neg_iff]
      change L ≤ 4 * |x| * (1 + L) * t
      nlinarith [mul_nonneg hL (by linarith : (0:ℝ) ≤ 4 * t * |x| - 1)]
    refine (Real.exp_le_exp.mpr h3).trans ?_
    rw [h1, div_le_iff₀ hpos]; exact hkey

lemma prod_lb (z : ℂ) (hz : z.im ≠ 0) (T : Multiset ℝ) (hT : ∀ t ∈ T, 0 ≤ t) :
    Real.exp (-(Mz z * T.sum)) ≤ (T.map (fun t => Complex.normSq (1 + Complex.ofReal t * z))).prod := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons, mul_add, neg_add, Real.exp_add]
    exact mul_le_mul (ns_lb z hz a (hT a (Multiset.mem_cons_self _ _)))
      (ih fun t ht => hT t (Multiset.mem_cons_of_mem ht)) (Real.exp_pos _).le
      (Complex.normSq_nonneg _)

/-- product form `p(z) = p₀ ∏ (1 + t z)` with `t > 0`, `∑ t = p₁/p₀` -/
lemma prod_form {p : ℝ[X]} (hp : Good p) : ∃ T : Multiset ℝ, (∀ t ∈ T, 0 < t) ∧
    p.coeff 1 = p.coeff 0 * T.sum ∧
    ∀ z : ℂ, aeval z p = (p.coeff 0 : ℂ) * (T.map (fun t => 1 + Complex.ofReal t * z)).prod := by
  have hp0 : p ≠ 0 := by
    intro h; have := hp.1 0 (Nat.zero_le _); simp [h] at this
  set P := p.map Complex.ofRealHom
  set s := P.roots
  set E := (s.map (fun r => X - C r)).prod
  have hP : P = C P.leadingCoeff * E := factor p hp0
  have hr := fun r (h : r ∈ s) => roots_neg hp h
  have hreal : ∀ r ∈ s, r = ((r.re : ℝ) : ℂ) := fun r h => by
    apply Complex.ext <;> simp [(hr r h).1]
  refine ⟨s.map (fun r => -(r.re)⁻¹), ?_, ?_, ?_⟩
  · intro t ht; rw [Multiset.mem_map] at ht; obtain ⟨r, hrs, rfl⟩ := ht
    have := (hr r hrs).2; simp only [neg_pos, inv_lt_zero]; exact this
  · have hev : ∀ w : ℂ, aeval w p = P.leadingCoeff * eval w E := fun w => by
      rw [aeval_def, ← eval_map]; change eval w P = _; conv_lhs => rw [hP]
      rw [eval_mul, eval_C]
    have h0 : ((p.coeff 0 : ℝ) : ℂ) = P.leadingCoeff * eval 0 E := by
      rw [← hev, coeff_zero_eq_eval_zero, ← aeval_ofReal]; simp
    have hz0 : ∀ r ∈ s, (0:ℂ) ≠ r := by
      intro r h e; have := (hr r h).2; rw [← e] at this; simp at this
    have h1 : ((p.coeff 1 : ℝ) : ℂ) = P.leadingCoeff * (eval 0 E *
        (s.map (fun r => 1 / (0 - r))).sum) := by
      have : p.coeff 1 = (derivative p).coeff 0 := by rw [coeff_derivative]; simp
      rw [this, coeff_zero_eq_eval_zero]
      have := aeval_ofReal (derivative p) 0
      push_cast at this; rw [← this, aeval_def, ← eval_map]
      change eval 0 (map Complex.ofRealHom (derivative p)) = _
      rw [← derivative_map]; change eval 0 (derivative P) = _
      conv_lhs => rw [hP]
      rw [derivative_C_mul, eval_mul, eval_C, eval_deriv_prod s 0 hz0]
    have hsum : (s.map (fun r => 1 / (0 - r))).sum = (((s.map (fun r => -(r.re)⁻¹)).sum : ℝ) : ℂ) := by
      have hc : ∀ T : Multiset ℝ, ((T.sum : ℝ) : ℂ) = (T.map Complex.ofReal).sum := fun T => by
        induction T using Multiset.induction_on with
        | empty => simp
        | cons a T ih => simp [ih]
      rw [hc, Multiset.map_map]
      congr 1; apply Multiset.map_congr rfl; intro r h
      conv_lhs => rw [hreal r h]
      simp
    rw [hsum, ← mul_assoc, ← h0] at h1
    exact_mod_cast h1
  · intro z
    have hev : ∀ w : ℂ, aeval w p = P.leadingCoeff * eval w E := fun w => by
      rw [aeval_def, ← eval_map]; change eval w P = _; conv_lhs => rw [hP]
      rw [eval_mul, eval_C]
    have h0 : ((p.coeff 0 : ℝ) : ℂ) = P.leadingCoeff * eval 0 E := by
      rw [← hev, coeff_zero_eq_eval_zero, ← aeval_ofReal]; simp
    have hE : ∀ w, eval w E = (s.map (fun r => w - r)).prod := fun w => by
      simp only [E, eval_multiset_prod, Multiset.map_map]; congr 1
      apply Multiset.map_congr rfl; intro r _; simp
    have hrn : ∀ r ∈ s, r ≠ 0 := by
      intro r h e; have := (hr r h).2; rw [e] at this; simp at this
    have hfac : (s.map (fun r => z - r)).prod = (s.map (fun r => 0 - r)).prod *
        ((s.map (fun r => -(r.re)⁻¹)).map (fun t => 1 + Complex.ofReal t * z)).prod := by
      rw [Multiset.map_map, ← Multiset.prod_map_mul]; congr 1
      apply Multiset.map_congr rfl; intro r h
      have hne := hrn r h
      obtain ⟨a, rfl⟩ : ∃ a : ℝ, r = a := ⟨r.re, hreal r h⟩
      simp only [Function.comp, Complex.ofReal_re, Complex.ofReal_neg, Complex.ofReal_inv]
      field_simp; ring
    rw [hev, h0, hE, hE, hfac]; ring

/-- uniform lower bound off the real axis -/
theorem lower_bound {p : ℝ[X]} (hp : Good p) (z : ℂ) (hz : z.im ≠ 0) :
    p.coeff 0 ^ 2 * Real.exp (-(Mz z * (p.coeff 1 / p.coeff 0))) ≤ Complex.normSq (aeval z p) := by
  obtain ⟨T, hT, h1, hz'⟩ := prod_form hp
  have hc0 : 0 < p.coeff 0 := hp.1 0 (Nat.zero_le _)
  rw [hz', map_mul, Complex.normSq_ofReal, map_multiset_prod, Multiset.map_map, h1,
    mul_div_cancel_left₀ _ hc0.ne', ← pow_two]
  exact mul_le_mul_of_nonneg_left (prod_lb z hz T fun t ht => (hT t ht).le) (by positivity)

end BQ

end

/-! ## Module BQ4 -/
section

open Polynomial Complex Filter Topology

namespace BQ

/-- coefficientwise multiplier -/
noncomputable def diag (f : ℕ → ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), C (f k * p.coeff k) * X ^ k

lemma coeff_diag (f : ℕ → ℝ) (p : ℝ[X]) (n : ℕ) : (diag f p).coeff n = f n * p.coeff n := by
  rw [diag, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

lemma diag_ext {f : ℕ → ℝ} {p r : ℝ[X]} (h : ∀ n, r.coeff n = f n * p.coeff n) : r = diag f p :=
  Polynomial.ext fun n => by rw [h, coeff_diag]

lemma diag_diag (f g : ℕ → ℝ) (p : ℝ[X]) : diag f (diag g p) = diag (fun k => f k * g k) p :=
  diag_ext fun n => by rw [coeff_diag, coeff_diag]; ring

lemma natDegree_diag {f : ℕ → ℝ} {p : ℝ[X]} (hp : p ≠ 0) (hf : f p.natDegree ≠ 0) :
    (diag f p).natDegree = p.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_diag, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hk), mul_zero]
  · rw [coeff_diag]; exact mul_ne_zero hf (leadingCoeff_ne_zero.mpr hp)

lemma aeval_diag (f : ℕ → ℝ) (p : ℝ[X]) (z : ℂ) :
    aeval z (diag f p) = ∑ k ∈ Finset.range (p.natDegree + 1), ((f k * p.coeff k : ℝ) : ℂ) * z ^ k := by
  simp [diag, map_sum]

lemma Good.ne_zero {p : ℝ[X]} (hp : Good p) : p ≠ 0 := by
  intro h; have := hp.1 0 (Nat.zero_le _); simp [h] at this

lemma Good.diag_of {p : ℝ[X]} (hp : Good p) {f : ℕ → ℝ} (hf : ∀ k ≤ p.natDegree, 0 < f k)
    (hz : ∀ z : ℂ, z.im ≠ 0 → aeval z (diag f p) ≠ 0) : Good (diag f p) := by
  have hd := natDegree_diag hp.ne_zero (hf _ le_rfl).ne'
  refine ⟨fun k hk => ?_, hz⟩
  rw [hd] at hk; rw [coeff_diag]; exact mul_pos (hf k hk) (hp.1 k hk)

lemma mult_eq_diag (p : ℝ[X]) (γ : ℝ) : p + C γ * X * derivative p = diag (fun k => 1 + γ * k) p :=
  diag_ext fun n => coeff_mult p γ n

/-- scaling the variable -/
lemma good_scale {p : ℝ[X]} (hp : Good p) {a : ℝ} (ha : 0 < a) : Good (diag (fun k => a ^ k) p) := by
  refine hp.diag_of (fun k _ => pow_pos ha k) fun z hz => ?_
  have : aeval z (diag (fun k => a ^ k) p) = aeval ((a : ℂ) * z) p := by
    rw [aeval_diag, aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.smul_eq_C_mul, Complex.real_smul]; push_cast; ring
  rw [this]; apply hp.2
  simp [ha.ne', hz]

lemma good_mult2 {p : ℝ[X]} (hp : Good p) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ * p.natDegree < 1) :
    Good (diag (fun k => (1 + γ * k) * (1 - γ * k)) p) ∧
      (diag (fun k => (1 + γ * k) * (1 - γ * k)) p).natDegree = p.natDegree := by
  have hk : ∀ k ≤ p.natDegree, γ * k < 1 := fun k hk =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hγ0) hγ
  have h1 := mult_good hp γ (fun k hk' => by have := hk k hk'; positivity)
  rw [mult_eq_diag] at h1
  have hd1 : (diag (fun k => 1 + γ * k) p).natDegree = p.natDegree :=
    natDegree_diag hp.ne_zero (by positivity)
  have h2 := mult_good h1 (-γ) (fun k hk' => by rw [hd1] at hk'; have := hk k hk'; linarith)
  rw [mult_eq_diag, diag_diag] at h2
  refine ⟨by convert h2 using 2; ext k; ring, ?_⟩
  apply natDegree_diag hp.ne_zero
  have := hk _ le_rfl
  have : 0 < (1 + γ * p.natDegree) * (1 - γ * p.natDegree) := by
    apply mul_pos <;> nlinarith
  exact this.ne'

lemma good_iter {p : ℝ[X]} (hp : Good p) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ * p.natDegree < 1) (m : ℕ) :
    Good (diag (fun k => ((1 + γ * k) * (1 - γ * k)) ^ m) p) ∧
      (diag (fun k => ((1 + γ * k) * (1 - γ * k)) ^ m) p).natDegree = p.natDegree := by
  induction m with
  | zero =>
    have : diag (fun k => ((1 + γ * k) * (1 - γ * k)) ^ 0) p = p :=
      (diag_ext fun n => by simp).symm
    rw [this]; exact ⟨hp, rfl⟩
  | succ m ih =>
    obtain ⟨g, d⟩ := ih
    have := good_mult2 g hγ0 (by rw [d]; exact hγ)
    rw [diag_diag, d] at this
    convert this using 3 <;> (ext k; ring)

/-- the Gaussian multiplier `e^{-c k²}` keeps `Good` -/
theorem good_gauss {p : ℝ[X]} (hp : Good p) {c : ℝ} (hc : 0 < c) :
    Good (diag (fun k => Real.exp (-(c * k ^ 2))) p) := by
  refine hp.diag_of (fun k _ => Real.exp_pos _) fun z hz => ?_
  set N := p.natDegree
  -- the approximants
  let γ : ℕ → ℝ := fun m => Real.sqrt (c / m)
  let F : ℕ → ℕ → ℝ := fun m k => ((1 + γ m * k) * (1 - γ m * k)) ^ m
  have hF : ∀ m k, 1 ≤ m → F m k = (1 + (-(c * k ^ 2)) / m) ^ m := by
    intro m k hm
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hs : γ m ^ 2 = c / m := Real.sq_sqrt (by positivity)
    simp only [F]; congr 1
    have : (1 + γ m * k) * (1 - γ m * k) = 1 - γ m ^ 2 * k ^ 2 := by ring
    rw [this, hs]; field_simp; ring
  have hlim : ∀ k, Tendsto (fun m => F m k) atTop (𝓝 (Real.exp (-(c * k ^ 2)))) := by
    intro k
    have := Real.tendsto_one_add_div_pow_exp (-(c * k ^ 2))
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm using (hF m k hm).symm
  -- eventually the approximants are Good
  have hγlim : Tendsto γ atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => c / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Real.sqrt_zero, Function.comp_def, γ] using this
  have hev : ∀ᶠ m in atTop, γ m * N < 1 := by
    have : Tendsto (fun m => γ m * N) atTop (𝓝 (0 * N)) := hγlim.mul_const _
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds one_pos)
  -- convergence of the values
  have hval : Tendsto (fun m => aeval z (diag (F m) p)) atTop
      (𝓝 (aeval z (diag (fun k => Real.exp (-(c * k ^ 2))) p))) := by
    simp only [aeval_diag]
    apply tendsto_finsetSum
    intro k _
    apply Tendsto.mul_const
    apply (Complex.continuous_ofReal.tendsto _).comp
    exact (hlim k).mul_const _
  have hns := (Complex.continuous_normSq.tendsto _).comp hval
  -- lower bounds
  have hc0 : 0 < p.coeff 0 := hp.1 0 (Nat.zero_le _)
  set M := Mz z
  have hlb : Tendsto (fun m => p.coeff 0 ^ 2 * Real.exp (-(M * (F m 1 * p.coeff 1 / p.coeff 0))))
      atTop (𝓝 (p.coeff 0 ^ 2 * Real.exp (-(M * (Real.exp (-(c * (1:ℕ) ^ 2)) * p.coeff 1 / p.coeff 0))))) := by
    apply Tendsto.const_mul
    apply (Real.continuous_exp.tendsto _).comp
    apply Tendsto.neg; apply Tendsto.const_mul
    exact ((hlim 1).mul_const _).div_const _
  have hle : ∀ᶠ m in atTop, p.coeff 0 ^ 2 * Real.exp (-(M * (F m 1 * p.coeff 1 / p.coeff 0)))
      ≤ Complex.normSq (aeval z (diag (F m) p)) := by
    filter_upwards [hev] with m hm
    have hγ0 : 0 ≤ γ m := Real.sqrt_nonneg _
    obtain ⟨g, _⟩ := good_iter hp hγ0 hm m
    have := lower_bound g z hz
    simp only [coeff_diag] at this
    have e0 : F m 0 = 1 := by simp [F]
    change _ ≤ Complex.normSq (aeval z (diag (fun k => ((1 + γ m * k) * (1 - γ m * k)) ^ m) p))
    convert this using 3
    · simp [e0]
    · simp only [F]; rw [Nat.cast_zero]; simp; left; rfl
  have hfin := le_of_tendsto_of_tendsto hlb hns hle
  intro h0
  rw [h0, Complex.normSq_zero] at hfin
  have : 0 < p.coeff 0 ^ 2 * Real.exp (-(M * (Real.exp (-(c * (1:ℕ) ^ 2)) * p.coeff 1 / p.coeff 0))) := by
    positivity
  linarith

end BQ

end

/-! ## Module BQ5 -/
section

open Polynomial Complex Filter Topology

namespace BQ

lemma Good.coeff_nonneg {p : ℝ[X]} (hp : Good p) (k : ℕ) : 0 ≤ p.coeff k := by
  rcases le_or_gt k p.natDegree with h | h
  · exact (hp.1 k h).le
  · rw [coeff_eq_zero_of_natDegree_lt h]

lemma good_one : Good (1 : ℝ[X]) := by
  refine ⟨fun k hk => ?_, fun z _ => by simp⟩
  simp at hk; subst hk; simp

lemma Good.mul {p r : ℝ[X]} (hp : Good p) (hr : Good r) : Good (p * r) := by
  refine ⟨fun k hk => ?_, fun z hz => ?_⟩
  · rw [natDegree_mul hp.ne_zero hr.ne_zero] at hk
    rw [coeff_mul]
    apply Finset.sum_pos'
    · intro x _; exact mul_nonneg (hp.coeff_nonneg _) (hr.coeff_nonneg _)
    · refine ⟨(min k p.natDegree, k - min k p.natDegree), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp only; omega
      · exact mul_pos (hp.1 _ (min_le_right _ _)) (hr.1 _ (by omega))
  · rw [map_mul]; exact mul_ne_zero (hp.2 z hz) (hr.2 z hz)

lemma Good.pow {p : ℝ[X]} (hp : Good p) (n : ℕ) : Good (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact good_one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- the BGMR multiplier -/
noncomputable def lam (q : ℕ) (n : ℕ) : ℝ := 1 / (q : ℝ) ^ ((n + 1).choose 2)

lemma lam_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : 0 < lam q n := by
  unfold lam; have : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  positivity

lemma lam_split {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    lam q k = Real.exp (-(Real.log q / 2)) ^ k * Real.exp (-(Real.log q / 2 * k ^ 2)) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  unfold lam
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, ← Real.exp_nat_mul, ← Real.exp_add, one_div,
    ← Real.exp_neg]
  congr 1
  rw [Nat.cast_choose_two]; push_cast; ring

theorem good_lam {q : ℕ} (hq : 2 ≤ q) {p : ℝ[X]} (hp : Good p) : Good (diag (lam q) p) := by
  have hq1 : (1:ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hc : 0 < Real.log q / 2 := by have := Real.log_pos hq1; positivity
  have h1 := good_scale (good_gauss hp hc) (Real.exp_pos (-(Real.log q / 2)))
  rw [diag_diag] at h1
  convert h1 using 2
  ext k; rw [lam_split hq]

lemma good_start {q : ℕ} (hq : 2 ≤ q) : Good (1 + C (1 / (q:ℝ)) * X) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hd : (1 + C (1 / (q:ℝ)) * X).natDegree = 1 := by
    rw [add_comm]; apply natDegree_linear; positivity
  refine ⟨fun k hk => ?_, fun z hz => ?_⟩
  · rw [hd] at hk
    interval_cases k <;> simp [coeff_one, coeff_X] <;> positivity
  · intro h
    simp only [map_add, map_one, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at h
    have := congrArg Complex.im h
    simp at this
    rcases this with h1 | h1
    · exact absurd h1 (by positivity)
    · exact hz h1

end BQ

end

/-! ## Module BQ6 -/
section

open Polynomial Complex Filter Topology BG

namespace BQ

/-- BGMR's iterates `G₀ = 1 + t/q`, `G_{k+1} = Λ(G_k^q)` -/
noncomputable def Pk (q : ℕ) : ℕ → ℝ[X]
  | 0 => 1 + C (1 / (q:ℝ)) * X
  | k + 1 => diag (lam q) (Pk q k ^ q)

lemma good_Pk {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : Good (Pk q k) := by
  induction k with
  | zero => exact good_start hq
  | succ k ih => exact good_lam hq (ih.pow q)

lemma coeff_mul_conv (p r : ℝ[X]) (n : ℕ) : (p * r).coeff n = conv p.coeff r.coeff n := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => r.coeff i * p.coeff j),
    conv]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma coeff_pow_cpow (p : ℝ[X]) (j n : ℕ) : (p ^ j).coeff n = cpow p.coeff j n := by
  induction j generalizing n with
  | zero => simp [BG.cpow_zero, coeff_one, eq_comm]
  | succ j ih =>
    rw [pow_succ', coeff_mul_conv, cpow_succ]
    exact conv_congr (fun _ _ => rfl) (fun k _ => ih k)

lemma coeff_Pk_succ (q k n : ℕ) : (Pk q (k+1)).coeff n = lam q n * cpow (Pk q k).coeff q n := by
  rw [Pk, coeff_diag, coeff_pow_cpow]

lemma coeff_Pk_0 {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : (Pk q k).coeff 0 = 1 := by
  induction k with
  | zero => simp [Pk]
  | succ k ih => rw [coeff_Pk_succ, BG.cpow_zero_index, ih]; simp [lam]

lemma coeff_Pk_1 {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : (Pk q k).coeff 1 = 1 / q := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  induction k with
  | zero => simp [Pk, coeff_one]
  | succ k ih =>
    rw [coeff_Pk_succ, cpow_one_index, ih, coeff_Pk_0 hq]; simp [lam]; field_simp

/-- the exponential sequence is a fixed point of convolution powers -/
lemma cpow_exp (l : ℝ) (j n : ℕ) :
    cpow (fun i => l ^ i / i.factorial) j n = (j * l) ^ n / n.factorial := by
  induction j generalizing n with
  | zero => rcases n with _ | n <;> simp [BG.cpow_zero]
  | succ j ih =>
    rw [cpow_succ, conv]
    simp only [ih]
    rw [Nat.cast_succ, add_mul, one_mul, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.cast_choose ℝ hk']
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((n-k).factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- a contraction with a vanishing forcing term tends to zero -/
lemma contr {x δ : ℕ → ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hrec : ∀ k, x (k+1) = ρ * x k + δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε * (1 - ρ) / 2 := div_pos (mul_pos hε (by linarith)) two_pos
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hδ _ hε'
  have hstep : ∀ j, |x (N1 + j)| ≤ ρ ^ j * |x N1| + ε / 2 := by
    intro j
    induction j with
    | zero => simp; linarith
    | succ j ih =>
      have hd := hN1 (N1 + j) (by omega)
      rw [Real.dist_eq, sub_zero] at hd
      rw [← add_assoc, hrec, pow_succ]
      calc |ρ * x (N1 + j) + δ (N1 + j)| ≤ |ρ * x (N1+j)| + |δ (N1+j)| := abs_add_le _ _
        _ ≤ ρ * (ρ ^ j * |x N1| + ε / 2) + ε * (1 - ρ) / 2 := by
          rw [abs_mul, abs_of_nonneg h0]
          exact add_le_add (mul_le_mul_of_nonneg_left ih h0) hd.le
        _ = ρ ^ j * ρ * |x N1| + ε / 2 := by ring
  have hpow : Tendsto (fun j => ρ ^ j * |x N1|) atTop (𝓝 (0 * |x N1|)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const _
  rw [zero_mul] at hpow
  obtain ⟨J, hJ⟩ := (hpow.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨N1 + J, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = N1 + j := ⟨n - N1, by omega⟩
  rw [Real.dist_eq, sub_zero]
  have := hJ j (by omega)
  have := hstep j
  linarith

lemma cpow_tendsto {b : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {n : ℕ}
    (h : ∀ i ≤ n, Tendsto (fun k => b k i) atTop (𝓝 (c i))) (j : ℕ) :
    ∀ m ≤ n, Tendsto (fun k => cpow (b k) j m) atTop (𝓝 (cpow c j m)) := by
  induction j with
  | zero => intro m _; simp only [BG.cpow_zero]; exact tendsto_const_nhds
  | succ j ih =>
    intro m hm
    simp only [cpow_succ, conv]
    apply tendsto_finsetSum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (h (m - i) (by omega)).mul (ih i (by omega))

lemma coeff0_le_eval {p : ℝ[X]} (hp : Good p) {x : ℝ} (hx : 0 ≤ x) : p.coeff 0 ≤ p.eval x := by
  rw [eval_eq_sum_range, Finset.sum_range_succ']
  have : 0 ≤ ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) * x ^ (i + 1) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp.coeff_nonneg _) (pow_nonneg hx _)
  simp; linarith

section
variable {q : ℕ} {r : ℕ → ℝ} (H : Hyp q r)
include H

theorem coeff_tendsto (n : ℕ) :
    Tendsto (fun k => (Pk q k).coeff n) atTop (𝓝 (sOf q r n)) := by
  have hq := H.hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | _ | n
  · simp only [coeff_Pk_0 hq, H.s0]; exact tendsto_const_nhds
  · simp only [coeff_Pk_1 hq, H.s1]; exact tendsto_const_nhds
  set m := n + 2 with hm
  set a := fun k => (Pk q k).coeff
  set s := sOf q r
  have hsplit : ∀ c : ℕ → ℝ, c 0 = 1 → cpow c q m = q * c m + cpow (Function.update c m 0) q m := by
    intro c hc; rw [cpow_split c (by omega) q, hc, one_pow, mul_one]
  set T := fun k => cpow (Function.update (a k) m 0) q m
  set T0 := cpow (Function.update s m 0) q m
  have hT : Tendsto T atTop (𝓝 T0) := by
    apply cpow_tendsto (n := m) _ q m le_rfl
    intro i hi
    rcases eq_or_lt_of_le hi with h | h
    · subst h; simp only [Function.update_self]; exact tendsto_const_nhds
    · simp only [Function.update_of_ne h.ne]; exact ih i h
  have hsm : s m = lam q m * (q * s m + T0) := by
    simp only [s]; rw [← hsplit _ H.s0, H.cpow_eq, lam]; field_simp
  have hρ1 : lam q m * q < 1 := by
    unfold lam
    rw [one_div, inv_mul_lt_iff₀ (by positivity), mul_one]
    calc (q:ℝ) = (q:ℝ) ^ 1 := (pow_one _).symm
      _ < (q:ℝ) ^ ((m + 1).choose 2) := by
        apply pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < q))
        calc 1 < (3:ℕ).choose 2 := by decide
          _ ≤ (m + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  have hx := contr (x := fun k => a k m - s m) (δ := fun k => lam q m * (T k - T0))
    (ρ := lam q m * q) (by have := lam_pos hq m; positivity) hρ1
    (fun k => by
      show a (k+1) m - s m = _
      simp only [a]; rw [coeff_Pk_succ, hsplit _ (coeff_Pk_0 hq k)]
      conv_lhs => rw [hsm]
      ring)
    (by
      have := (hT.sub_const T0).const_mul (lam q m)
      simpa using this)
  have := hx.add_const (s m)
  simpa using this

lemma coeff_nonneg_Pk (k n : ℕ) : 0 ≤ (Pk q k).coeff n := (good_Pk H.hq k).coeff_nonneg n

lemma coeff_le_Pk (k n : ℕ) : (Pk q k).coeff n ≤ (1 / (q:ℝ)) ^ n / n.factorial := by
  have hq := H.hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  induction k generalizing n with
  | zero =>
    rcases n with _ | _ | n
    · simp [Pk]
    · simp [Pk, coeff_one]
    · have : (Pk q 0).coeff (n+2) = 0 := by
        simp [Pk, coeff_one, coeff_X]
      rw [this]; positivity
  | succ k ih =>
    rw [coeff_Pk_succ]
    have h1 := cpow_mono (coeff_nonneg_Pk H k) ih q n
    rw [cpow_exp] at h1
    have h2 : ((q:ℝ) * (1 / q)) = 1 := by field_simp
    rw [h2, one_pow] at h1
    calc lam q n * cpow (Pk q k).coeff q n ≤ lam q n * (1 / n.factorial) :=
          mul_le_mul_of_nonneg_left h1 (lam_pos hq n).le
      _ ≤ (1 / (q:ℝ)) ^ n / n.factorial := by
          rw [lam, mul_one_div, div_le_div_iff_of_pos_right (by positivity), one_div_pow]
          apply one_div_le_one_div_of_le (by positivity)
          apply pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q))
          rw [Nat.choose_two_right]
          rcases n with _ | n
          · simp
          · have : (n+1) * 2 ≤ (n + 1 + 1) * (n + 1) := by nlinarith
            rw [Nat.le_div_iff_mul_le (by norm_num), show n + 1 + 1 - 1 = n + 1 by omega]; linarith

lemma s_le (n : ℕ) : sOf q r n ≤ (1 / (q:ℝ)) ^ n / n.factorial :=
  le_of_tendsto' (coeff_tendsto H n) fun k => coeff_le_Pk H k n

lemma aeval_Pk_tsum (k : ℕ) (z : ℂ) :
    aeval z (Pk q k) = ∑' n, (((Pk q k).coeff n : ℝ) : ℂ) * z ^ n := by
  rw [aeval_eq_sum_range, tsum_eq_sum (s := Finset.range ((Pk q k).natDegree + 1))]
  · exact Finset.sum_congr rfl fun n _ => by rw [Complex.real_smul]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

lemma summable_bound (z : ℂ) : Summable (fun n => (1 / (q:ℝ)) ^ n / n.factorial * ‖z‖ ^ n) := by
  have := Real.summable_pow_div_factorial (‖z‖ / q)
  refine this.congr fun n => ?_
  rw [div_pow]; ring

lemma G_tendsto (z : ℂ) : Tendsto (fun k => aeval z (Pk q k)) atTop
    (𝓝 (∑' n, ((sOf q r n : ℝ) : ℂ) * z ^ n)) := by
  simp only [aeval_Pk_tsum H]
  apply tendsto_tsum_of_dominated_convergence (summable_bound H z)
  · intro n
    exact ((Complex.continuous_ofReal.tendsto _).comp (coeff_tendsto H n)).mul_const _
  · refine Eventually.of_forall fun k n => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg_Pk H k n)]
    exact mul_le_mul_of_nonneg_right (coeff_le_Pk H k n) (by positivity)

lemma G_summable (z : ℂ) : Summable (fun n => ((sOf q r n : ℝ) : ℂ) * z ^ n) := by
  apply Summable.of_norm_bounded (summable_bound H z)
  intro n
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (H.pos n).le]
  exact mul_le_mul_of_nonneg_right (s_le H n) (by positivity)

/-- BGMR open question 2: every zero of `G(t) = ∑ s_n t^n` is real and negative -/
theorem open_question_2 (z : ℂ) (h : ∑' n, ((sOf q r n : ℝ) : ℂ) * z ^ n = 0) :
    z.im = 0 ∧ z.re < 0 := by
  have hq := H.hq
  have hlim := G_tendsto H z
  rw [h] at hlim
  by_cases hz : z.im = 0
  · refine ⟨hz, ?_⟩
    by_contra hre; push Not at hre
    have hzx : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hz]
    have hre' := (Complex.continuous_re.tendsto _).comp hlim
    have hle : ∀ k, (1:ℝ) ≤ (aeval z (Pk q k)).re := by
      intro k
      rw [hzx, aeval_ofReal, Complex.ofReal_re, ← coeff_Pk_0 hq k]
      exact coeff0_le_eval (good_Pk hq k) hre
    have := ge_of_tendsto' hre' hle
    simp at this; linarith
  · exfalso
    have hns := (Complex.continuous_normSq.tendsto _).comp hlim
    have hle : ∀ k, Real.exp (-(Mz z * (1 / (q:ℝ)))) ≤ Complex.normSq (aeval z (Pk q k)) := by
      intro k
      have := lower_bound (good_Pk hq k) z hz
      rwa [coeff_Pk_0 hq, coeff_Pk_1 hq, one_pow, one_mul, div_one] at this
    have := ge_of_tendsto' hns hle
    simp only [Function.comp, map_zero] at this
    have := Real.exp_pos (-(Mz z * (1 / (q:ℝ))))
    linarith

end

/-- the same for BGMR's sequence itself -/
theorem open_question_2_BGMR {q : ℕ} (hq : 2 ≤ q) (z : ℂ) :
    Summable (fun n => ((sOf q (rBGMR q) n : ℝ) : ℂ) * z ^ n) ∧
    (∑' n, ((sOf q (rBGMR q) n : ℝ) : ℂ) * z ^ n = 0 → z.im = 0 ∧ z.re < 0) :=
  ⟨G_summable (exists_hyp hq) z, open_question_2 (exists_hyp hq) z⟩

end BQ

end
