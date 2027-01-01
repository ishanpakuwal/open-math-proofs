import TM.Main

/-! Lemma W, exceptional case E: the pair of suffixes (0, m-1) agrees up to the long block. -/

namespace TM

section Exc
variable {m : ℕ} {w : Wd} {p : ℕ}

lemma E_p_le (hm : 4 ≤ m) (hrun : ∀ t, 1 ≤ t → t ≤ m - 2 → w (p + t) = false) (hwp : w p = true)
    (hfirst : ∀ q, q < p → ¬ Bad m w q) (hE : ∀ t, t < p → w t = w (t + (m - 1))) : p ≤ m - 1 := by
  by_contra hc
  apply hfirst (p - (m - 1)) (by omega)
  refine ⟨by omega, ?_, fun t h1 h2 => ?_⟩
  · rw [hE _ (by omega), show p - (m - 1) + (m - 1) = p by omega]; exact hwp
  · rw [hE _ (by omega), show p - (m - 1) + t + (m - 1) = p + t by omega]; exact hrun t h1 h2

lemma E2a_L (hm : 4 ≤ m) (hp2 : p ≤ m - 2) (hrun : ∀ t, 1 ≤ t → t ≤ m - 2 → w (p + t) = false)
    (hE : ∀ t, t < p → w t = w (t + (m - 1))) : ∀ t, t < p → w t = false := by
  intro t ht
  rw [hE t ht, show t + (m - 1) = p + (t + (m - 1) - p) by omega]
  exact hrun _ (by omega) (by omega)

/-! ### relations in the original word, case E2a -/

section E2a
variable (hm : 4 ≤ m) (hp : 1 ≤ p) (hp2 : p ≤ m - 2) (hwp : w p = true)
  (hrun : ∀ t, 1 ≤ t → t ≤ m - 2 → w (p + t) = false) (hL : ∀ t, t < p → w t = false)
include hm hp hp2 hwp hrun hL

lemma inr (t : ℕ) (h1 : p < t) (h2 : t ≤ p + m - 2) : w t = false := by
  have := hrun (t - p) (by omega) (by omega)
  rwa [show p + (t - p) = t by omega] at this

lemma aR2 {t t' : ℕ} (h1 : t < p) (h2 : p < t') (h4 : t' - t ≤ m - 2) :
    TLt (sh w t') (sh w t) := by
  apply lt_run (b := p - t)
  · intro i hi; exact inr hm hp hp2 hwp hrun hL _ (by omega) (by omega)
  · intro i hi; exact hL _ (by omega)
  · show w (p - t + t) = true; rw [Nat.sub_add_cancel h1.le]; exact hwp

lemma aR3a {t : ℕ} (h1 : t < p) : TLt (sh w t) (sh w p) :=
  lt_LR (by simpa [sh] using hL t h1) (by simpa [sh] using hwp)

lemma aR3b {t' : ℕ} (h1 : p < t') (h2 : t' < m) : TLt (sh w t') (sh w p) :=
  lt_LR (by simpa [sh] using inr hm hp hp2 hwp hrun hL t' h1 (by omega)) (by simpa [sh] using hwp)

lemma aR4 {t1 t2 : ℕ} (h1 : t1 < t2) (h2 : t2 < p) : TLt (sh w t1) (sh w t2) := by
  apply lt_run (b := p - t2)
  · intro i hi; exact hL _ (by omega)
  · intro i hi; exact hL _ (by omega)
  · show w (p - t2 + t2) = true; rw [Nat.sub_add_cancel h2.le]; exact hwp

end E2a

/-! ### the four replacement words -/

def wr (m p : ℕ) : Wd := fun t => if t + 1 < p then false else if t + 1 = p then true else K m (t - p)
def ws (m p : ℕ) : Wd := fun t => decide (t = p ∨ p + m - 2 ≤ t)
def wA (m : ℕ) : Wd := fun t => if t < m - 1 then decide (t = 0 ∨ t = m - 2) else K m (t - (m - 1))
def wB (m : ℕ) : Wd := fun t => decide (t = 0 ∨ m ≤ t)

lemma ws_f {t : ℕ} (h1 : t ≠ p) (h2 : t < p + m - 2) : ws m p t = false := by
  simp [ws]; omega
lemma ws_t {t : ℕ} (h : t = p ∨ p + m - 2 ≤ t) : ws m p t = true := by
  simp [ws]; omega

lemma wr_lo {t : ℕ} (h : t + 1 < p) : wr m p t = false := by simp [wr, h]
lemma wr_pm1 (hp : 1 ≤ p) : wr m p (p - 1) = true := by
  simp [wr, show p - 1 + 1 = p by omega]
lemma wr_hi {t : ℕ} (h : p ≤ t) : wr m p t = K m (t - p) := by
  simp [wr, show ¬ t + 1 < p by omega, show t + 1 ≠ p by omega]

lemma wA_lo {t : ℕ} (h : t < m - 1) : wA m t = decide (t = 0 ∨ t = m - 2) := by simp [wA, h]
lemma wA_hi {t : ℕ} (h : m - 1 ≤ t) : wA m t = K m (t - (m - 1)) := by
  simp [wA, show ¬ t < m - 1 by omega]

/-- sh of a word that is `K` from `p` on, at a `K`-position -/
lemma good_tail {m : ℕ} {v : Wd} {p k : ℕ} (hk : p ≤ k) (hv : ∀ t, p ≤ t → v t = K m (t - p)) :
    ¬ TLt (K m) (sh v k) := by
  cases hK : K m (k - p)
  · apply notgt_L; show v (0 + k) = false; rw [hv _ (by omega)]; simpa using hK
  · apply notgt_K
    intro n
    have hdvd : (k - p) % (m - 1) = 0 := by simpa [K] using hK
    obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hdvd
    show v (n + k) = K m n
    rw [hv _ (by omega), show n + k - p = n + (k - p) by omega, hj, mul_comm, K_period]

lemma wr_good (hm : 4 ≤ m) (hp : 1 ≤ p) : Good m (wr m p) := by
  intro k hk
  by_cases h1 : k + 1 < p
  · apply notgt_L; show wr m p (0 + k) = false; simpa using wr_lo (m := m) h1
  · by_cases h2 : k + 1 = p
    · apply notgt_blk (a := 0) (by omega) (by omega)
      · show wr m p (0 + k) = true; rw [show 0 + k = p - 1 by omega]; exact wr_pm1 hp
      · intro i a b; omega
      · show wr m p (0 + 1 + k) = true; rw [show 0 + 1 + k = p by omega, wr_hi le_rfl]; simp [K_zero]
    · exact good_tail (p := p) (by omega) (fun t ht => wr_hi ht)

lemma ws_good (hm : 4 ≤ m) : Good m (ws m p) := by
  intro k hk
  by_cases h1 : k = p
  · subst h1
    apply notgt_blk (a := m - 3) (by omega) (by omega)
    · show ws m k (0 + k) = true; exact ws_t (by omega)
    · intro i a b; show ws m k (i + k) = false; exact ws_f (by omega) (by omega)
    · show ws m k (m - 3 + 1 + k) = true; exact ws_t (by omega)
  · by_cases h2 : k < p + m - 2
    · apply notgt_L; show ws m p (0 + k) = false; exact ws_f (by omega) (by omega)
    · apply notgt_blk (a := 0) (by omega) (by omega)
      · show ws m p (0 + k) = true; exact ws_t (by omega)
      · intro i a b; omega
      · show ws m p (0 + 1 + k) = true; exact ws_t (by omega)

lemma wA_good (hm : 4 ≤ m) : Good m (wA m) := by
  intro k hk
  by_cases h1 : k < m - 2
  · apply notgt_L; show wA m (0 + k) = false; rw [wA_lo (by omega)]; simp; omega
  · by_cases h2 : k = m - 2
    · apply notgt_blk (a := 0) (by omega) (by omega)
      · show wA m (0 + k) = true; rw [wA_lo (by omega)]; simp; omega
      · intro i a b; omega
      · show wA m (0 + 1 + k) = true; rw [wA_hi (by omega), show 0 + 1 + k - (m - 1) = 0 by omega]
        exact K_zero m
    · exact good_tail (p := m - 1) (by omega) (fun t ht => wA_hi ht)

lemma wB_good (hm : 4 ≤ m) : Good m (wB m) := by
  intro k hk
  by_cases h1 : k < m
  · apply notgt_L; show wB m (0 + k) = false; simp [wB]; omega
  · apply notgt_blk (a := 0) (by omega) (by omega)
    · show wB m (0 + k) = true; simp [wB]; omega
    · intro i a b; omega
    · show wB m (0 + 1 + k) = true; simp [wB]; omega

end Exc

end TM
