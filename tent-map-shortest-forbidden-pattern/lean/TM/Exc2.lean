import TM.Exc

/-! Relations among the suffixes of the replacement words. -/

namespace TM

section R
variable {m p : ℕ} (hm : 4 ≤ m) (hp : 1 ≤ p) (hp2 : p ≤ m - 2)
include hm hp hp2

-- rotation word wr = L^{p-1} R (R L^{m-2})^∞
lemma wr_run {t : ℕ} (h1 : p < t) (h2 : t < p + m - 1) : wr m p t = false := by
  rw [wr_hi h1.le]; exact K_small (by omega) (by omega)

lemma Q1 {x y : ℕ} (h1 : p < x) (h2 : x < y) (h3 : y < m) : TLt (sh (wr m p) x) (sh (wr m p) y) := by
  apply lt_run (b := p + m - 1 - y)
  · intro i hi; exact wr_run hm hp hp2 (by omega) (by omega)
  · intro i hi; exact wr_run hm hp hp2 (by omega) (by omega)
  · show wr m p (p + m - 1 - y + y) = true
    rw [wr_hi (by omega), show p + m - 1 - y + y - p = m - 1 by omega]; exact K_top m

lemma Q2 {x t : ℕ} (h1 : p < x) (h3 : x < m) (ht : t + 1 < p) : TLt (sh (wr m p) x) (sh (wr m p) t) := by
  apply lt_run (b := p - 1 - t)
  · intro i hi; exact wr_run hm hp hp2 (by omega) (by omega)
  · intro i hi; exact wr_lo (by omega)
  · show wr m p (p - 1 - t + t) = true; rw [show p - 1 - t + t = p - 1 by omega]; exact wr_pm1 hp

lemma Q3 {x y : ℕ} (h1 : p < x) (h3 : x < m) (hy : y = p - 1 ∨ y = p) :
    TLt (sh (wr m p) x) (sh (wr m p) y) := by
  apply lt_LR
  · exact wr_run hm hp hp2 (by omega) (by omega)
  · show wr m p (0 + y) = true
    rcases hy with rfl | rfl
    · simpa using wr_pm1 (m := m) hp
    · simp [wr_hi, K_zero]

lemma Q4 {x y : ℕ} (h1 : x < y) (h2 : y + 1 < p) : TLt (sh (wr m p) x) (sh (wr m p) y) := by
  apply lt_run (b := p - 1 - y)
  · intro i hi; exact wr_lo (by omega)
  · intro i hi; exact wr_lo (by omega)
  · show wr m p (p - 1 - y + y) = true; rw [show p - 1 - y + y = p - 1 by omega]; exact wr_pm1 hp

lemma Q5 {x y : ℕ} (h1 : x + 1 < p) (hy : y = p - 1 ∨ y = p) : TLt (sh (wr m p) x) (sh (wr m p) y) := by
  apply lt_LR
  · exact wr_lo (by omega)
  · show wr m p (0 + y) = true
    rcases hy with rfl | rfl
    · simpa using wr_pm1 (m := m) hp
    · simp [wr_hi, K_zero]

lemma Q6 : TLt (sh (wr m p) (p - 1)) (sh (wr m p) p) := by
  apply lt_R1 (d := 1) one_pos
  · show wr m p (0 + (p - 1)) = true; simpa using wr_pm1 (m := m) hp
  · show wr m p (0 + p) = true; simp [wr_hi, K_zero]
  · intro i a b; omega
  · intro i a b; omega
  · show wr m p (1 + (p - 1)) = true; rw [show 1 + (p - 1) = p by omega]; simp [wr_hi, K_zero]
  · show wr m p (1 + p) = false; rw [wr_hi (by omega), show 1 + p - p = 1 by omega]
    exact K_small (by omega) (by omega)

-- swap word ws = L^p R L^{m-3} R^∞
lemma S1 {x y : ℕ} (h1 : p < x) (h2 : x < y) (h3 : y ≤ m - 2) : TLt (sh (ws m p) x) (sh (ws m p) y) := by
  apply lt_run (b := p + m - 2 - y)
  · intro i hi; exact ws_f (by omega) (by omega)
  · intro i hi; exact ws_f (by omega) (by omega)
  · exact ws_t (by omega)

lemma S2 {x : ℕ} (h1 : p < x) (h2 : x ≤ m - 2) : TLt (sh (ws m p) x) (sh (ws m p) 0) := by
  rcases Nat.lt_or_ge x (m - 2) with h | h
  · apply lt_run (b := p)
    · intro i hi; exact ws_f (by omega) (by omega)
    · intro i hi; exact ws_f (by omega) (by omega)
    · exact ws_t (by omega)
  · apply lt_odd (d := p + 1)
    · intro i hi
      show ws m p (i + x) = ws m p (i + 0)
      rcases Nat.lt_or_ge i p with h' | h'
      · rw [ws_f (by omega) (by omega), ws_f (by omega) (by omega)]
      · rw [ws_t (by omega), ws_t (by omega)]
    · exact ws_t (by omega)
    · exact ws_f (by omega) (by omega)
    · apply par_single (j := p) (by omega) (by show ws m p (p + x) = true; exact ws_t (by omega))
      intro i hi hne; show ws m p (i + x) = false; exact ws_f (by omega) (by omega)

lemma S3 {x y : ℕ} (h1 : p < x) (h2 : x ≤ m - 2 ∨ x = 0) (hy : y = m - 1) :
    TLt (sh (ws m p) x) (sh (ws m p) y) := by
  subst hy
  rcases Nat.lt_or_ge 1 p with h | h
  · apply lt_run (b := p - 1)
    · intro i hi; exact ws_f (by omega) (by omega)
    · intro i hi; exact ws_f (by omega) (by omega)
    · exact ws_t (by omega)
  · apply lt_LR
    · exact ws_f (by omega) (by omega)
    · exact ws_t (by omega)

lemma S3' (hy : 0 < m) : TLt (sh (ws m p) 0) (sh (ws m p) (m - 1)) := by
  rcases Nat.lt_or_ge 1 p with h | h
  · apply lt_run (b := p - 1)
    · intro i hi; exact ws_f (by omega) (by omega)
    · intro i hi; exact ws_f (by omega) (by omega)
    · exact ws_t (by omega)
  · apply lt_LR
    · exact ws_f (by omega) (by omega)
    · exact ws_t (by omega)

lemma S4 {x t : ℕ} (h1 : p < x ∨ x = 0) (h2 : x ≤ m - 2) (ht1 : 1 ≤ t) (ht2 : t < p) :
    TLt (sh (ws m p) x) (sh (ws m p) t) := by
  apply lt_run (b := p - t)
  · intro i hi; exact ws_f (by omega) (by omega)
  · intro i hi; exact ws_f (by omega) (by omega)
  · exact ws_t (by omega)

lemma S5 {x : ℕ} (h1 : x ≠ p) (h2 : x < p + m - 2) : TLt (sh (ws m p) x) (sh (ws m p) p) :=
  lt_LR (ws_f (by omega) (by omega)) (ws_t (by omega))

lemma S8 (h : 2 ≤ p) : TLt (sh (ws m p) (m - 1)) (sh (ws m p) 1) := by
  apply lt_odd (d := p)
  · intro i hi
    show ws m p (i + (m - 1)) = ws m p (i + 1)
    rcases Nat.lt_or_ge (i + 1) p with h' | h'
    · rw [ws_f (by omega) (by omega), ws_f (by omega) (by omega)]
    · rw [ws_t (by omega), ws_t (by omega)]
  · exact ws_t (by omega)
  · exact ws_f (by omega) (by omega)
  · apply par_single (j := p - 1) (by omega)
      (by show ws m p (p - 1 + (m - 1)) = true; exact ws_t (by omega))
    intro i hi hne; show ws m p (i + (m - 1)) = false; exact ws_f (by omega) (by omega)

lemma S9 {t : ℕ} (h1 : 2 ≤ t) (h2 : t < p) : TLt (sh (ws m p) (m - 1)) (sh (ws m p) t) := by
  apply lt_run (b := p - t)
  · intro i hi; exact ws_f (by omega) (by omega)
  · intro i hi; exact ws_f (by omega) (by omega)
  · exact ws_t (by omega)

lemma S10 : TLt (sh (ws m p) (m - 1)) (sh (ws m p) p) := by
  rcases Nat.lt_or_ge 1 p with h | h
  · exact lt_LR (ws_f (by omega) (by omega)) (ws_t (by omega))
  · apply lt_R1 (d := 1) one_pos
      (by show ws m p (0 + (m - 1)) = true; exact ws_t (by omega))
      (by show ws m p (0 + p) = true; exact ws_t (by omega))
    · intro i a b; omega
    · intro i a b; omega
    · show ws m p (1 + (m - 1)) = true; exact ws_t (by omega)
    · show ws m p (1 + p) = false; exact ws_f (by omega) (by omega)

lemma S11 {x y : ℕ} (h1 : x < y) (h2 : y < p) : TLt (sh (ws m p) x) (sh (ws m p) y) := by
  apply lt_run (b := p - y)
  · intro i hi; exact ws_f (by omega) (by omega)
  · intro i hi; exact ws_f (by omega) (by omega)
  · exact ws_t (by omega)

end R

section RAB
variable {m : ℕ} (hm : 4 ≤ m)
include hm

lemma A1 {x y : ℕ} (h0 : 1 ≤ x) (h1 : x < y) (h2 : y ≤ m - 3) : TLt (sh (wA m) x) (sh (wA m) y) := by
  apply lt_run (b := m - 2 - y)
  · intro i hi; show wA m (i + x) = false; rw [wA_lo (by omega)]; simp; omega
  · intro i hi; show wA m (i + y) = false; rw [wA_lo (by omega)]; simp; omega
  · show wA m (m - 2 - y + y) = true; rw [wA_lo (by omega)]; simp; omega

lemma A2 {x y : ℕ} (h0 : 1 ≤ x) (h1 : x ≤ m - 3) (hy : y = m - 2 ∨ y = 0 ∨ y = m - 1) :
    TLt (sh (wA m) x) (sh (wA m) y) := by
  apply lt_LR
  · show wA m (0 + x) = false; rw [wA_lo (by omega)]; simp; omega
  · show wA m (0 + y) = true
    rcases hy with rfl | rfl | rfl
    · rw [wA_lo (by omega)]; simp
    · rw [wA_lo (by omega)]; simp
    · rw [wA_hi (by omega)]; simp [K_zero]

lemma A3 {y : ℕ} (hy : y = 0 ∨ y = m - 1) : TLt (sh (wA m) (m - 2)) (sh (wA m) y) := by
  apply lt_R1 (d := 1) one_pos
  · show wA m (0 + (m - 2)) = true; rw [wA_lo (by omega)]; simp
  · show wA m (0 + y) = true
    rcases hy with rfl | rfl
    · rw [wA_lo (by omega)]; simp
    · rw [wA_hi (by omega)]; simp [K_zero]
  · intro i a b; omega
  · intro i a b; omega
  · show wA m (1 + (m - 2)) = true; rw [wA_hi (by omega), show 1 + (m - 2) - (m - 1) = 0 by omega]
    exact K_zero m
  · show wA m (1 + y) = false
    rcases hy with rfl | rfl
    · rw [wA_lo (by omega)]; simp; omega
    · rw [wA_hi (by omega), show 1 + (m - 1) - (m - 1) = 1 by omega]; exact K_small (by omega) (by omega)

lemma A5 : TLt (sh (wA m) 0) (sh (wA m) (m - 1)) := by
  apply lt_R1 (d := m - 2) (by omega)
  · show wA m (0 + 0) = true; rw [wA_lo (by omega)]; simp
  · show wA m (0 + (m - 1)) = true; rw [wA_hi (by omega)]; simp [K_zero]
  · intro i a b; show wA m (i + 0) = false; rw [wA_lo (by omega)]; simp; omega
  · intro i a b; show wA m (i + (m - 1)) = false; rw [wA_hi (by omega)]
    exact K_small (by omega) (by omega)
  · show wA m (m - 2 + 0) = true; rw [wA_lo (by omega)]; simp
  · show wA m (m - 2 + (m - 1)) = false; rw [wA_hi (by omega)]; exact K_small (by omega) (by omega)

lemma B1 {x y : ℕ} (h0 : 1 ≤ x) (h1 : x < y) (h2 : y ≤ m - 1) : TLt (sh (wB m) x) (sh (wB m) y) := by
  apply lt_run (b := m - y)
  · intro i hi; show wB m (i + x) = false; simp [wB]; omega
  · intro i hi; show wB m (i + y) = false; simp [wB]; omega
  · show wB m (m - y + y) = true; simp [wB]; omega

lemma B2 {x : ℕ} (h0 : 1 ≤ x) (h1 : x ≤ m - 1) : TLt (sh (wB m) x) (sh (wB m) 0) := by
  apply lt_LR
  · show wB m (0 + x) = false; simp [wB]; omega
  · show wB m (0 + 0) = true; simp [wB]

end RAB

end TM
