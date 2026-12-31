
import KnuthLeaper.Eight4
import KnuthLeaper.AutoSound

/-! The 8k board: from a tour to an accepted run of the automaton, hence no tour. -/

namespace KL

open Finset Auto

section E8
variable {k : ℕ} {v : Fin (8*k) × Fin (2*k+1)} (p : (leaperGraph k (8*k)).Walk v v)
  (h0 : 0 < k) (hk : 2 ≤ k) (hp : p.IsHamiltonianCycle)

attribute [local instance] Classical.propDecidable
set_option linter.unusedSimpArgs false

/-- The options of class `c`, read off the tour. -/
noncomputable def optc (c : ℕ) : Opt :=
  ⟨decide (ed p h0 (c+2*k) 1 c 0), decide (ed p h0 (c+2*k) (2*k-1) c (2*k)),
   decide (ed p h0 (c+4*k) 1 (c+6*k) 0), decide (ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k))⟩

/-- A-edge bit: from cell (c + 2k t, r·2k) to the next column, other row. -/
noncomputable def bitc (c t r : ℕ) : Bool :=
  decide (c + 2*k*t + 1 < 8*k ∧ ed p h0 (c + 2*k*t) (r*(2*k)) (c + 2*k*t + 1) ((1-r)*(2*k)))

include hk hp in
lemma optc_ok {c : ℕ} (hc : c < 2*k) : (optc p h0 c).ok = true := by
  have h1 := okE p h0 hk hp hc
  have h2 := okO p h0 hk hp hc
  simp only [optc, Opt.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨h1, h2⟩

local notation "iv" P => (if P then 1 else 0 : ℕ)

lemma iv_dec (P : Prop) [Decidable P] : (if P then 1 else 0 : ℕ) = (decide P).toNat := by
  by_cases h : P <;> simp [h]

include hk hp in
/-- Number of A-edges at a row cell. -/
lemma A_sum {c t r : ℕ} (hc : c < 2*k) (ht : t < 4) (hr : r < 2) :
    (iv (1 ≤ c + 2*k*t ∧ ed p h0 (c + 2*k*t) (r*(2*k)) (c + 2*k*t - 1) ((1-r)*(2*k)))) +
    (iv (c + 2*k*t + 1 < 8*k ∧ ed p h0 (c + 2*k*t) (r*(2*k)) (c + 2*k*t + 1) ((1-r)*(2*k)))) =
    dem (optc p h0 c) t r := by
  interval_cases t <;> interval_cases r
  · have h := bot_deg p h0 hp (x := c) (by omega) hk
    simp only [show ¬ 2*k ≤ c by omega, show c + 2*k < 8*k by omega, false_and, true_and, ite_false, add_zero] at h
    rw [ed_comm p h0 (x := c) (y := 0) (x' := c+2*k)] at h
    simp only [mul_one, mul_zero, add_zero, zero_mul, one_mul, Nat.sub_zero, Nat.sub_self]
    by_cases hL : ed p h0 (c+2*k) 1 c 0
    · have hd : dem (optc p h0 c) 0 0 = 1 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
    · have hd : dem (optc p h0 c) 0 0 = 2 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
  · have h := top_deg p h0 hp (x := c) (by omega) hk
    simp only [show ¬ 2*k ≤ c by omega, show c + 2*k < 8*k by omega, false_and, true_and, ite_false, add_zero] at h
    rw [ed_comm p h0 (x := c) (y := 2*k) (x' := c+2*k)] at h
    simp only [mul_one, mul_zero, add_zero, zero_mul, one_mul, Nat.sub_zero, Nat.sub_self]
    by_cases hL : ed p h0 (c+2*k) (2*k-1) c (2*k)
    · have hd : dem (optc p h0 c) 0 1 = 1 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
    · have hd : dem (optc p h0 c) 0 1 = 2 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
  · have h := bot_deg p h0 hp (x := c+2*k) (by omega) hk
    rw [show c + 2*k - 2*k = c by omega, show c + 2*k + 2*k = c + 4*k by omega] at h
    have e1 := end_b1lo p h0 hp hc
    have e2 := X3 p h0 hk hp hc
    rw [ed_comm p h0 (x := c+4*k)] at e2
    simp only [show 2*k ≤ c + 2*k by omega, show c + 4*k < 8*k by omega, true_and, e1, ite_true] at h
    simp only [show c + 2*k*1 = c + 2*k by ring]
    rw [show (ed p h0 (c + 2*k) _ (c + 4*k) _) = ¬ _ from propext e2] at h
    simp only [mul_one, mul_zero, add_zero, zero_mul, one_mul, Nat.sub_zero, Nat.sub_self]
    by_cases hL : ed p h0 (c+4*k) 1 (c+6*k) 0
    · have hd : dem (optc p h0 c) 1 0 = 1 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
    · have hd : dem (optc p h0 c) 1 0 = 0 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
  · have h := top_deg p h0 hp (x := c+2*k) (by omega) hk
    rw [show c + 2*k - 2*k = c by omega, show c + 2*k + 2*k = c + 4*k by omega] at h
    have e1 := end_b1hi p h0 hp hc
    have e2 := X4 p h0 hk hp hc
    rw [ed_comm p h0 (x := c+4*k)] at e2
    simp only [show 2*k ≤ c + 2*k by omega, show c + 4*k < 8*k by omega, true_and, e1, ite_true] at h
    simp only [show c + 2*k*1 = c + 2*k by ring]
    rw [show (ed p h0 (c + 2*k) _ (c + 4*k) _) = ¬ _ from propext e2] at h
    simp only [mul_one, mul_zero, add_zero, zero_mul, one_mul, Nat.sub_zero, Nat.sub_self]
    by_cases hL : ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k)
    · have hd : dem (optc p h0 c) 1 1 = 1 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
    · have hd : dem (optc p h0 c) 1 1 = 0 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
  · have h := bot_deg p h0 hp (x := c+2*k*2) (by omega) hk
    rw [show c + 2*k*2 - 2*k = c + 2*k by omega, show c + 2*k*2 + 2*k = c + 6*k by omega] at h
    have e1 := end_b2lo p h0 hp hc
    have e2 := X1 p h0 hk hp hc
    rw [ed_comm p h0 (x := c+2*k), show c + 4*k = c + 2*k*2 by ring] at e2
    rw [show c + 4*k = c + 2*k*2 by ring] at e1
    simp only [show 2*k ≤ c + 2*k*2 by omega, show c + 6*k < 8*k by omega, true_and, e1, ite_true] at h
    rw [show (ed p h0 (c + 2*k*2) _ (c + 2*k) _) = ¬ _ from propext e2] at h
    simp only [mul_one, mul_zero, add_zero, zero_mul, one_mul, Nat.sub_zero, Nat.sub_self]
    by_cases hL : ed p h0 (c+2*k) 1 c 0
    · have hd : dem (optc p h0 c) 2 0 = 1 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
    · have hd : dem (optc p h0 c) 2 0 = 0 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
  · have h := top_deg p h0 hp (x := c+2*k*2) (by omega) hk
    rw [show c + 2*k*2 - 2*k = c + 2*k by omega, show c + 2*k*2 + 2*k = c + 6*k by omega] at h
    have e1 := end_b2hi p h0 hp hc
    have e2 := X2 p h0 hk hp hc
    rw [ed_comm p h0 (x := c+2*k), show c + 4*k = c + 2*k*2 by ring] at e2
    rw [show c + 4*k = c + 2*k*2 by ring] at e1
    simp only [show 2*k ≤ c + 2*k*2 by omega, show c + 6*k < 8*k by omega, true_and, e1, ite_true] at h
    rw [show (ed p h0 (c + 2*k*2) _ (c + 2*k) _) = ¬ _ from propext e2] at h
    simp only [mul_one, mul_zero, add_zero, zero_mul, one_mul, Nat.sub_zero, Nat.sub_self]
    by_cases hL : ed p h0 (c+2*k) (2*k-1) c (2*k)
    · have hd : dem (optc p h0 c) 2 1 = 1 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
    · have hd : dem (optc p h0 c) 2 1 = 0 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
  · have h := bot_deg p h0 hp (x := c+2*k*3) (by omega) hk
    rw [show c + 2*k*3 - 2*k = c + 4*k by omega] at h
    simp only [show 2*k ≤ c + 2*k*3 by omega, show ¬ c + 2*k*3 + 2*k < 8*k by omega, true_and, false_and, ite_false, add_zero] at h
    rw [ed_comm p h0 (x := c+2*k*3) (y := 0) (x' := c+4*k) (y' := 1), show c + 2*k*3 = c + 6*k by ring] at h
    rw [show c + 2*k*3 = c + 6*k by ring]
    simp only [mul_one, mul_zero, add_zero, zero_mul, one_mul, Nat.sub_zero, Nat.sub_self]
    by_cases hL : ed p h0 (c+4*k) 1 (c+6*k) 0
    · have hd : dem (optc p h0 c) 3 0 = 1 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
    · have hd : dem (optc p h0 c) 3 0 = 2 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
  · have h := top_deg p h0 hp (x := c+2*k*3) (by omega) hk
    rw [show c + 2*k*3 - 2*k = c + 4*k by omega] at h
    simp only [show 2*k ≤ c + 2*k*3 by omega, show ¬ c + 2*k*3 + 2*k < 8*k by omega, true_and, false_and, ite_false, add_zero] at h
    rw [ed_comm p h0 (x := c+2*k*3) (y := 2*k) (x' := c+4*k) (y' := 2*k-1), show c + 2*k*3 = c + 6*k by ring] at h
    rw [show c + 2*k*3 = c + 6*k by ring]
    simp only [mul_one, mul_zero, add_zero, zero_mul, one_mul, Nat.sub_zero, Nat.sub_self]
    by_cases hL : ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k)
    · have hd : dem (optc p h0 c) 3 1 = 1 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega
    · have hd : dem (optc p h0 c) 3 1 = 2 := by simp [dem, optc, hL]
      rw [hd]; simp only [hL, ite_true, ite_false, true_and, and_true, not_true, not_false_eq_true] at h; omega

end E8

end KL
