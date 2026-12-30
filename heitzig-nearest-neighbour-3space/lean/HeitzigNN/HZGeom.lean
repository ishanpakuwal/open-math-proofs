import Mathlib

namespace Heitzig

abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Classical
section
variable {X : Type*} (nn : X → X) (rank : X → ℕ) (P : X → E3)

/-- target edge length: 1 on the root edge, slightly longer further out -/
noncomputable def lam (x : X) : ℝ := if nn (nn x) = x then 1 else 1 + (rank x : ℝ) / 100000

/-- the stretched placement, built outward along `nn` -/
noncomputable def psi (x : X) : E3 :=
  if rank (nn x) < rank x then
    psi (nn x) + (lam nn rank x / ‖P x - P (nn x)‖) • (P x - P (nn x))
  else P x
termination_by rank x
decreasing_by assumption

variable {nn rank P}
variable (hnn : ∀ x, nn x ≠ x) (hrank : ∀ x, nn (nn x) ≠ x → rank (nn x) < rank x)
  (hinj : Function.Injective rank) (h12 : ∀ x, rank x ≤ 12)
  (hE : ∀ x, 9997/10000 ≤ ‖P x - P (nn x)‖ ∧ ‖P x - P (nn x)‖ ≤ 10003/10000)
  (hN : ∀ x z, x ≠ z → z ≠ nn x → x ≠ nn z → 103/100 ≤ ‖P x - P z‖)
include h12 in
theorem lam_bounds (x : X) : 1 ≤ lam nn rank x ∧ lam nn rank x ≤ 1 + 12/100000 := by
  unfold lam
  have h' : (rank x : ℝ) ≤ 12 := by exact_mod_cast h12 x
  have h0 : (0:ℝ) ≤ rank x := by positivity
  split_ifs <;> constructor <;> linarith

theorem psi_step (x : X) (h : rank (nn x) < rank x) :
    psi nn rank P x = psi nn rank P (nn x) + (lam nn rank x / ‖P x - P (nn x)‖) • (P x - P (nn x)) := by
  rw [psi]; simp [h]

theorem psi_base (x : X) (h : ¬ rank (nn x) < rank x) : psi nn rank P x = P x := by
  rw [psi]; simp [h]

include hnn hrank hinj h12 hE in
theorem psi_edge (x : X) : ‖psi nn rank P x - psi nn rank P (nn x)‖ = lam nn rank x := by
  have hpos : ∀ y, 0 < ‖P y - P (nn y)‖ := fun y => by linarith [(hE y).1]
  by_cases h : rank (nn x) < rank x
  · rw [psi_step x h, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (by linarith [(lam_bounds (nn := nn) h12 x).1]) (hpos x)),
      div_mul_cancel₀ _ (hpos x).ne']
  · have hroot : nn (nn x) = x := by by_contra hc; exact h (hrank x hc)
    have hlt : rank (nn (nn x)) < rank (nn x) := by
      rw [hroot]
      rcases lt_trichotomy (rank x) (rank (nn x)) with h1 | h1 | h1
      · exact h1
      · exact absurd (hinj h1).symm (hnn x)
      · exact absurd h1 h
    rw [psi_step (nn x) hlt, hroot]
    have hl1 : lam nn rank (nn x) = 1 := by unfold lam; rw [hroot]; simp [hroot]
    have hl2 : lam nn rank x = 1 := by unfold lam; simp [hroot]
    have hp := hpos (nn x); rw [hroot] at hp
    rw [sub_add_cancel_left, norm_neg, norm_smul, hl1, hl2, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hp), div_mul_cancel₀ _ hp.ne']

include hrank h12 hE in
theorem psi_dev : ∀ x, ‖psi nn rank P x - P x‖ ≤ (rank x : ℝ) * (43/100000) := by
  intro x
  induction h : rank x using Nat.strong_induction_on generalizing x with
  | _ r ih =>
    by_cases hx : rank (nn x) < rank x
    · have ih' := ih (rank (nn x)) (h ▸ hx) (nn x) rfl
      rw [psi_step x hx]
      have hpos : 0 < ‖P x - P (nn x)‖ := by linarith [(hE x).1]
      have e1 : psi nn rank P (nn x) + (lam nn rank x / ‖P x - P (nn x)‖) • (P x - P (nn x)) - P x
          = (psi nn rank P (nn x) - P (nn x)) +
            (lam nn rank x / ‖P x - P (nn x)‖ - 1) • (P x - P (nn x)) := by
        rw [sub_smul, one_smul]; abel
      rw [e1]
      have e2 : ‖(lam nn rank x / ‖P x - P (nn x)‖ - 1) • (P x - P (nn x))‖
          = |lam nn rank x - ‖P x - P (nn x)‖| := by
        rw [norm_smul, Real.norm_eq_abs, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul,
          div_mul_cancel₀ _ hpos.ne', one_mul]
      have hl := lam_bounds (nn := nn) h12 x
      have hb : |lam nn rank x - ‖P x - P (nn x)‖| ≤ 42/100000 := by
        rw [abs_le]; constructor <;> linarith [(hE x).1, (hE x).2]
      have hr : (rank (nn x) : ℝ) + 1 ≤ r := by
        have : rank (nn x) + 1 ≤ r := by omega
        exact_mod_cast this
      calc ‖(psi nn rank P (nn x) - P (nn x)) +
            (lam nn rank x / ‖P x - P (nn x)‖ - 1) • (P x - P (nn x))‖
          ≤ ‖psi nn rank P (nn x) - P (nn x)‖ +
            ‖(lam nn rank x / ‖P x - P (nn x)‖ - 1) • (P x - P (nn x))‖ := norm_add_le _ _
        _ ≤ (rank (nn x) : ℝ) * (43/100000) + 42/100000 := by rw [e2]; linarith
        _ ≤ (r : ℝ) * (43/100000) := by nlinarith
    · rw [psi_base x hx, sub_self, norm_zero]; positivity

include hnn hrank hinj h12 hE hN in
theorem psi_nearest (x z : X) (hzx : z ≠ x) (hzn : z ≠ nn x) :
    ‖psi nn rank P x - psi nn rank P (nn x)‖ < ‖psi nn rank P x - psi nn rank P z‖ := by
  rw [psi_edge hnn hrank hinj h12 hE x]
  by_cases hc : nn z = x
  · -- z is a child of x
    have hz : nn (nn z) ≠ z := by rw [hc]; exact fun h => hzn h.symm
    have hlt := hrank z hz
    rw [hc] at hlt
    rw [norm_sub_rev, ← hc, psi_edge hnn hrank hinj h12 hE z]
    have hlz : lam nn rank z = 1 + (rank z : ℝ)/100000 := by unfold lam; simp [hz]
    rw [hlz, hc]
    have hr : (rank x : ℝ) + 1 ≤ rank z := by exact_mod_cast hlt
    unfold lam
    split_ifs
    · have : (0:ℝ) ≤ rank x := by positivity
      linarith
    · linarith
  · have h1 := hN x z (Ne.symm hzx) hzn (Ne.symm hc)
    have d1 := psi_dev hrank h12 hE x
    have d2 := psi_dev hrank h12 hE z
    have r1 : (rank x : ℝ) ≤ 12 := by exact_mod_cast h12 x
    have r2 : (rank z : ℝ) ≤ 12 := by exact_mod_cast h12 z
    have t1 := norm_sub_le_norm_sub_add_norm_sub (P x) (psi nn rank P x) (P z)
    have t2 := norm_sub_le_norm_sub_add_norm_sub (psi nn rank P x) (psi nn rank P z) (P z)
    rw [norm_sub_rev (P x) (psi nn rank P x)] at t1
    have := (lam_bounds (nn := nn) h12 x).2
    nlinarith

include hnn hrank hinj h12 hE hN in
theorem psi_injective : Function.Injective (psi nn rank P) := by
  intro x z hxz
  by_contra hne
  have hl := (lam_bounds (nn := nn) h12 x).1
  by_cases hz : z = nn x
  · have := psi_edge hnn hrank hinj h12 hE x
    rw [← hz, hxz, sub_self, norm_zero] at this; linarith
  · have := psi_nearest hnn hrank hinj h12 hE hN x z (Ne.symm hne) hz
    rw [hxz, sub_self, norm_zero, ← hxz, psi_edge hnn hrank hinj h12 hE x] at this; linarith

end
end Heitzig
