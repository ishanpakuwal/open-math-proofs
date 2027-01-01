import TM.W

/-! Lemma W, main case: cut at the first long block and append `K m`. -/

namespace TM

section Main
variable {m : ℕ} {w : Wd} {p : ℕ}

def wm (m : ℕ) (w : Wd) (p : ℕ) : Wd := fun t => if t < p then w t else K m (t - p)

lemma wm_agree (hm : 4 ≤ m) (hwp : w p = true)
    (hrun : ∀ t, 1 ≤ t → t ≤ m - 2 → w (p + t) = false) :
    ∀ t, t ≤ p + m - 2 → wm m w p t = w t := by
  intro t ht
  unfold wm
  split_ifs with h
  · rfl
  · rcases Nat.eq_or_lt_of_le (not_lt.mp h) with e | e
    · subst e; simp [K_zero, hwp]
    · rw [K_small (by omega) (by omega)]
      have := hrun (t - p) (by omega) (by omega)
      rw [show p + (t - p) = t by omega] at this
      exact this.symm

lemma wm_good (hm : 4 ≤ m) (hwp : w p = true)
    (hrun : ∀ t, 1 ≤ t → t ≤ m - 2 → w (p + t) = false)
    (hfirst : ∀ q, q < p → ¬ Bad m w q) : Good m (wm m w p) := by
  intro k hk
  by_cases hkp : k < p
  · cases hwk : w k
    · apply notgt_L
      show wm m w p (0 + k) = false
      rw [wm_agree hm hwp hrun _ (by omega)]; simpa using hwk
    · exact notgt_short hm hk hwk (hfirst k hkp)
        (fun t _ h2 => wm_agree hm hwp hrun t (by omega))
  · cases hK : K m (k - p)
    · apply notgt_L
      show wm m w p (0 + k) = false
      simp [wm, hkp, hK]
    · apply notgt_K
      intro n
      have hdvd : (k - p) % (m - 1) = 0 := by simpa [K] using hK
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hdvd
      show wm m w p (n + k) = K m n
      simp only [wm, show ¬ (n + k < p) by omega, ite_false]
      rw [show n + k - p = n + (k - p) by omega, hj, mul_comm, K_period]

lemma wm_pres (hm : 4 ≤ m) (hp : 1 ≤ p) (hwp : w p = true)
    (hrun : ∀ t, 1 ≤ t → t ≤ m - 2 → w (p + t) = false)
    (hE : ¬ ∀ t, t < p → w t = w (t + (m - 1))) :
    ∀ x y, x < m → y < m → TLt (sh w x) (sh w y) → TLt (sh (wm m w p) x) (sh (wm m w p) y) := by
  intro x y hx hy h
  have hne : x ≠ y := by rintro rfl; exact TLt_irrefl _ h
  have ag := wm_agree hm hwp hrun
  by_cases hA : x ≤ p ∨ y ≤ p
  · obtain ⟨d, a, b, c⟩ := h
    have key : x + d ≤ p + m - 2 ∧ y + d ≤ p + m - 2 := by
      rcases Nat.lt_or_gt_of_ne hne with hxy | hxy
      · -- x < y, x ≤ p
        by_cases hs : y - x ≤ m - 2
        · have : d ≤ p - x := by
            by_contra hc
            have := a (p - x) (by omega)
            simp only [sh, show p - x + x = p by omega] at this
            rw [hwp, show p - x + y = p + (y - x) by omega, hrun _ (by omega) hs] at this
            exact Bool.noConfusion this
          omega
        · have hx0 : x = 0 := by omega
          have hy0 : y = m - 1 := by omega
          subst hx0; subst hy0
          by_contra hc
          apply hE
          intro t ht
          have := a t (by omega)
          simpa [sh] using this
      · -- y < x, y ≤ p
        by_cases hs : x - y ≤ m - 2
        · have : d ≤ p - y := by
            by_contra hc
            have := a (p - y) (by omega)
            simp only [sh, show p - y + y = p by omega] at this
            rw [hwp, show p - y + x = p + (x - y) by omega, hrun _ (by omega) hs] at this
            exact Bool.noConfusion this
          omega
        · have hy0 : y = 0 := by omega
          have hx0 : x = m - 1 := by omega
          subst hx0; subst hy0
          by_contra hc
          apply hE
          intro t ht
          have := a t (by omega)
          simpa [sh] using this.symm
    exact TLt_of_agree a b c (fun i hi => ag _ (by omega)) (fun i hi => ag _ (by omega))
  · push Not at hA
    rcases Nat.lt_or_gt_of_ne hne with hxy | hxy
    · apply lt_run (b := p + m - 1 - y)
      · intro i hi
        show wm m w p (i + x) = false
        simp only [wm, show ¬ (i + x < p) by omega, ite_false]
        exact K_small (by omega) (by omega)
      · intro i hi
        show wm m w p (i + y) = false
        simp only [wm, show ¬ (i + y < p) by omega, ite_false]
        exact K_small (by omega) (by omega)
      · show wm m w p (p + m - 1 - y + y) = true
        simp only [wm, show ¬ (p + m - 1 - y + y < p) by omega, ite_false]
        rw [show p + m - 1 - y + y - p = m - 1 by omega]; exact K_top m
    · exfalso
      exact TLt_asymm h (run_lt hp hrun hA.2 hxy hx (Or.inr h))

end Main

end TM
