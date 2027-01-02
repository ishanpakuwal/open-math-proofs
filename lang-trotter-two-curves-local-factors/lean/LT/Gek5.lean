import LT.Gek4

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

variable (hp2 : p ≠ 2)
include hp2

/-- T in the unit case -/
lemma T_unit (k : ℕ) (d : ZMod (p ^ (k + 1))) (hd : pi k d ≠ 0) :
    ∑ b : ZMod (p ^ (k + 1)), ∑ c : ZMod (p ^ (k + 1)),
      (if pi k b = 0 ∧ pi k c = 0 then rt k (d - b * c) else 0) =
    p ^ k * p ^ k * (1 + chi (pi k d)) := by
  have : ∀ b c : ZMod (p ^ (k + 1)), (if pi k b = 0 ∧ pi k c = 0 then rt k (d - b * c) else 0) =
      (if pi k b = 0 then 1 else 0) * ((if pi k c = 0 then 1 else 0) * (1 + chi (pi k d))) := by
    intro b c
    by_cases h : pi k b = 0 ∧ pi k c = 0
    · rw [if_pos h, if_pos h.1, if_pos h.2, rt_val hp2]
      · rw [map_sub, map_mul, h.1, zero_mul, sub_zero]; ring
      · rw [map_sub, map_mul, h.1, zero_mul, sub_zero]; exact hd
    · rw [if_neg h]
      by_cases h1 : pi k b = 0
      · rw [if_pos h1, if_neg (fun h2 => h ⟨h1, h2⟩)]; ring
      · rw [if_neg h1]; ring
  simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [card_nonunits hp2 k]; ring

lemma gek_unit (k : ℕ) (d : ZMod (p ^ (k + 1))) (hd : pi k d ≠ 0) :
    (Qcnt (p ^ (k + 1)) d : ℚ) = (p : ℚ) ^ (2 * (k + 1)) * rho p (k + 1) d.val := by
  rw [Q_decomp hp2, T_unit hp2 k d hd]
  have hv : ((d.val : ℕ) : ZMod p) ≠ 0 := by rw [← pi_eq_val]; exact hd
  rw [rho, eps_unit' (by omega) hv, ← pi_eq_val, E0_eq hp2 hd]
  have h0 : (p : ℚ) ≠ 0 := pQ
  unfold lam; field_simp; ring

lemma gek_one (d : ZMod (p ^ (0 + 1))) (hd : pi 0 d = 0) :
    (Qcnt (p ^ (0 + 1)) d : ℚ) = (p : ℚ) ^ (2 * (0 + 1)) * rho p (0 + 1) d.val := by
  have hd0 : d = 0 := pi_zero_one d hd
  rw [Q_decomp hp2]
  have hT : ∑ b : ZMod (p ^ (0 + 1)), ∑ c : ZMod (p ^ (0 + 1)),
      (if pi 0 b = 0 ∧ pi 0 c = 0 then rt 0 (d - b * c) else 0) = 1 := by
    have : ∀ b c : ZMod (p ^ (0 + 1)), (if pi 0 b = 0 ∧ pi 0 c = 0 then rt 0 (d - b * c) else 0) =
        (if b = 0 then (if c = 0 then 1 else 0) else 0) := by
      intro b c
      by_cases h : pi 0 b = 0 ∧ pi 0 c = 0
      · rw [if_pos h, pi_zero_one b h.1, pi_zero_one c h.2, if_pos rfl, if_pos rfl, hd0]
        simp only [mul_zero, sub_zero, rt]
        have : ∀ a : ZMod (p ^ (0 + 1)), (a ^ 2 = 0) ↔ a = 0 := by
          intro a; constructor
          · intro ha; apply pi_zero_one a
            have := congrArg (pi 0) ha; rw [map_pow, map_zero] at this
            exact pow_eq_zero_iff (two_ne_zero) |>.mp this
          · intro ha; rw [ha]; ring
        simp_rw [this]; simp
      · rw [if_neg h]
        by_cases hb : b = 0
        · have hc : c ≠ 0 := by
            intro hc; apply h; rw [hb, hc]; simp
          rw [if_pos hb, if_neg hc]
        · rw [if_neg hb]
    simp_rw [this]; simp
  rw [hT, hd0, map_zero, chi_zero, ZMod.val_zero]
  simp [rho, eps, lam]
  have h0 : (p : ℚ) ≠ 0 := pQ
  field_simp; ring

end LT
