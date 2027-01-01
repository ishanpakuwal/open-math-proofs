import TM.Exc2

/-! Lemma W assembled. -/

namespace TM

def keyR (m p t : ℕ) : ℕ := if p < t then t - p - 1 else t + (m - 1 - p)
def keyS (m p t : ℕ) : ℕ :=
  if p < t ∧ t ≤ m - 2 then t - p - 1 else if t = 0 then m - 2 - p
  else if t = m - 1 then m - 1 - p else t + (m - 1 - p)
def keyA (m t : ℕ) : ℕ := if t = 0 then m - 2 else if t = m - 1 then m - 1 else t - 1
def keyB (m t : ℕ) : ℕ := if t = 0 then m - 1 else t - 1

section
variable {m p : ℕ}

lemma keyR_s {t : ℕ} (h : p < t) : keyR m p t = t - p - 1 := by simp [keyR, h]
lemma keyR_f {t : ℕ} (h : t ≤ p) : keyR m p t = t + (m - 1 - p) := by
  simp [keyR, show ¬ p < t by omega]

lemma keyS_A {t : ℕ} (h1 : p < t) (h2 : t ≤ m - 2) : keyS m p t = t - p - 1 := by
  simp [keyS, h1, h2]
lemma keyS_Z (hp : 1 ≤ p) : keyS m p 0 = m - 2 - p := by
  simp [keyS, show ¬ p < 0 by omega]
lemma keyS_M (hm : 4 ≤ m) : keyS m p (m - 1) = m - 1 - p := by
  simp [keyS, show ¬ m - 1 ≤ m - 2 by omega, show m - 1 ≠ 0 by omega]
lemma keyS_F {t : ℕ} (hm : 4 ≤ m) (hp2 : p ≤ m - 2) (h1 : 1 ≤ t) (h2 : t ≤ p) :
    keyS m p t = t + (m - 1 - p) := by
  simp [keyS, show ¬ p < t by omega, show t ≠ 0 by omega, show t ≠ m - 1 by omega]

lemma keyA_Z : keyA m 0 = m - 2 := by simp [keyA]
lemma keyA_M (hm : 4 ≤ m) : keyA m (m - 1) = m - 1 := by simp [keyA, show m - 1 ≠ 0 by omega]
lemma keyA_mid {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ m - 2) : keyA m t = t - 1 := by
  simp [keyA, show t ≠ 0 by omega, show t ≠ m - 1 by omega]
lemma keyB_Z : keyB m 0 = m - 1 := by simp [keyB]
lemma keyB_mid {t : ℕ} (h1 : 1 ≤ t) : keyB m t = t - 1 := by simp [keyB, show t ≠ 0 by omega]

lemma keyS_cases {t : ℕ} (hm : 4 ≤ m) (hp : 1 ≤ p) (hp2 : p ≤ m - 2) (ht : t < m) :
    (p < t ∧ t ≤ m - 2 ∧ keyS m p t = t - p - 1) ∨ (t = 0 ∧ keyS m p t = m - 2 - p) ∨
    (t = m - 1 ∧ keyS m p t = m - 1 - p) ∨ (1 ≤ t ∧ t < p ∧ keyS m p t = t + (m - 1 - p)) ∨
    (t = p ∧ keyS m p t = t + (m - 1 - p)) := by
  rcases (show (p < t ∧ t ≤ m - 2) ∨ t = 0 ∨ t = m - 1 ∨ (1 ≤ t ∧ t < p) ∨ t = p by omega)
    with h | h | h | h | h
  · exact Or.inl ⟨h.1, h.2, keyS_A h.1 h.2⟩
  · subst h; exact Or.inr (Or.inl ⟨rfl, keyS_Z hp⟩)
  · subst h; exact Or.inr (Or.inr (Or.inl ⟨rfl, keyS_M hm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2, keyS_F hm hp2 h.1 h.2.le⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, keyS_F hm hp2 (by omega) h.le⟩)))

lemma keyR_cases {t : ℕ} :
    (p < t ∧ keyR m p t = t - p - 1) ∨ (t + 1 < p ∧ keyR m p t = t + (m - 1 - p)) ∨
    (t + 1 = p ∧ keyR m p t = t + (m - 1 - p)) ∨ (t = p ∧ keyR m p t = t + (m - 1 - p)) := by
  rcases (show p < t ∨ t + 1 < p ∨ t + 1 = p ∨ t = p by omega) with h | h | h | h
  · exact Or.inl ⟨h, keyR_s h⟩
  · exact Or.inr (Or.inl ⟨h, keyR_f (by omega)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, keyR_f (by omega)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h, keyR_f (by omega)⟩))

lemma keyA_cases {t : ℕ} (hm : 4 ≤ m) (ht : t < m) :
    (1 ≤ t ∧ t ≤ m - 3 ∧ keyA m t = t - 1) ∨ (t = m - 2 ∧ keyA m t = t - 1) ∨
    (t = 0 ∧ keyA m t = m - 2) ∨ (t = m - 1 ∧ keyA m t = m - 1) := by
  rcases (show (1 ≤ t ∧ t ≤ m - 3) ∨ t = m - 2 ∨ t = 0 ∨ t = m - 1 by omega) with h | h | h | h
  · exact Or.inl ⟨h.1, h.2, keyA_mid h.1 (by omega)⟩
  · exact Or.inr (Or.inl ⟨h, keyA_mid (by omega) (by omega)⟩)
  · subst h; exact Or.inr (Or.inr (Or.inl ⟨rfl, keyA_Z⟩))
  · subst h; exact Or.inr (Or.inr (Or.inr ⟨rfl, keyA_M hm⟩))

lemma keyB_cases {t : ℕ} (hm : 4 ≤ m) (ht : t < m) :
    (1 ≤ t ∧ t ≤ m - 2 ∧ keyB m t = t - 1) ∨ (t = m - 1 ∧ keyB m t = t - 1) ∨
    (t = 0 ∧ keyB m t = m - 1) := by
  rcases (show (1 ≤ t ∧ t ≤ m - 2) ∨ t = m - 1 ∨ t = 0 by omega) with h | h | h
  · exact Or.inl ⟨h.1, h.2, keyB_mid h.1⟩
  · exact Or.inr (Or.inl ⟨h, keyB_mid (by omega)⟩)
  · subst h; exact Or.inr (Or.inr ⟨rfl, keyB_Z⟩)

end

section Wrap
variable {m : ℕ} {w : Wd} {p : ℕ}
lemma aR3a' (hm : 4 ≤ m) (hp : 1 ≤ p) (hp2 : p ≤ m - 2) (hwp : w p = true)
    (hrun : ∀ t, 1 ≤ t → t ≤ m - 2 → w (p + t) = false) (hL : ∀ t, t < p → w t = false)
    {t y : ℕ} (h1 : t < p) (hy : y = p) : TLt (sh w t) (sh w y) := by
  subst hy; exact aR3a hm hp hp2 hwp hrun hL h1
lemma aR3b' (hm : 4 ≤ m) (hp : 1 ≤ p) (hp2 : p ≤ m - 2) (hwp : w p = true)
    (hrun : ∀ t, 1 ≤ t → t ≤ m - 2 → w (p + t) = false) (hL : ∀ t, t < p → w t = false)
    {t y : ℕ} (h1 : p < t) (h2 : t < m) (hy : y = p) : TLt (sh w t) (sh w y) := by
  subst hy; exact aR3b hm hp hp2 hwp hrun hL h1 h2
lemma aR2tie (hm : 4 ≤ m) (hp : 1 ≤ p) (hp2 : p ≤ m - 2) (hwp : w p = true)
    (hrun : ∀ t, 1 ≤ t → t ≤ m - 2 → w (p + t) = false) (hL : ∀ t, t < p → w t = false)
    (htie : TLt (sh w (m - 1)) (sh w 0)) {x y : ℕ} (h1 : p < x) (h2 : x < m) (h3 : y < p) :
    TLt (sh w x) (sh w y) := by
  by_cases h : x - y ≤ m - 2
  · exact aR2 hm hp hp2 hwp hrun hL h3 h1 h
  · obtain rfl : x = m - 1 := by omega
    obtain rfl : y = 0 := by omega
    exact htie
lemma S89 {m p : ℕ} (hm : 4 ≤ m) (hp : 1 ≤ p) (hp2 : p ≤ m - 2) {y : ℕ} (h1 : 1 ≤ y) (h2 : y < p) :
    TLt (sh (ws m p) (m - 1)) (sh (ws m p) y) := by
  by_cases h : y = 1
  · subst h; exact S8 hm hp hp2 (by omega)
  · exact S9 hm hp hp2 (by omega) h2
lemma Q6' {m p : ℕ} (hm : 4 ≤ m) (hp : 1 ≤ p) (hp2 : p ≤ m - 2) {x y : ℕ} (hx : x + 1 = p)
    (hy : y = p) : TLt (sh (wr m p) x) (sh (wr m p) y) := by
  obtain rfl : x = p - 1 := by omega
  subst hy; exact Q6 hm hp hp2
lemma C1 {m : ℕ} {w : Wd} (hwm : w (m - 1) = true) (hwL : ∀ t, 1 ≤ t → t ≤ m - 2 → w t = false)
    {x y : ℕ} (h1 : 1 ≤ x) (h2 : x < y) (h3 : y ≤ m - 2) : TLt (sh w x) (sh w y) := by
  apply lt_run (b := m - 1 - y)
  · intro i hi; exact hwL _ (by omega) (by omega)
  · intro i hi; exact hwL _ (by omega) (by omega)
  · show w (m - 1 - y + y) = true; rw [show m - 1 - y + y = m - 1 by omega]; exact hwm
lemma C2 {m : ℕ} {w : Wd} (hm : 4 ≤ m) (hw0 : w 0 = true) (hwm : w (m - 1) = true)
    (hwL : ∀ t, 1 ≤ t → t ≤ m - 2 → w t = false)
    {x y : ℕ} (h1 : 1 ≤ x) (h3 : x ≤ m - 2) (hy : y = 0 ∨ y = m - 1) : TLt (sh w x) (sh w y) := by
  apply lt_LR
  · show w (0 + x) = false; rw [zero_add]; exact hwL _ h1 h3
  · show w (0 + y) = true; rw [zero_add]; rcases hy with rfl | rfl
    · exact hw0
    · exact hwm
end Wrap

/-- infinitely many `R`s -/
def InfR (u : Wd) : Prop := ∀ N, ∃ k, N ≤ k ∧ u k = true

lemma InfR_tailK {m : ℕ} (hm : 4 ≤ m) {v : Wd} {p : ℕ} (hv : ∀ t, p ≤ t → v t = K m (t - p)) :
    InfR v := by
  intro N
  refine ⟨p + N * (m - 1), by nlinarith [show 1 ≤ m - 1 by omega], ?_⟩
  rw [hv _ (by omega), show p + N * (m - 1) - p = 0 + N * (m - 1) by omega, K_period, K_zero]

lemma InfR_tailR {v : Wd} {p : ℕ} (hv : ∀ t, p ≤ t → v t = true) : InfR v :=
  fun N => ⟨N + p, by omega, hv _ (by omega)⟩

section Assembly
variable {m : ℕ} {w : Wd}

theorem lemmaW_pres (hm : 4 ≤ m) (hinf : InfR w)
    (hdec : ∀ i j, i < m → j < m → i ≠ j → TLt (sh w i) (sh w j) ∨ TLt (sh w j) (sh w i)) :
    ∃ w', Good m w' ∧ InfR w' ∧
      ∀ x y, x < m → y < m → TLt (sh w x) (sh w y) → TLt (sh w' x) (sh w' y) := by
  classical
  by_cases hex : ∃ q, Bad m w q
  swap
  · refine ⟨w, fun k hk => ?_, hinf, fun x y _ _ h => h⟩
    cases hwk : w k
    · exact notgt_L (by simpa [sh] using hwk)
    · exact notgt_short hm hk hwk (fun hb => hex ⟨k, hb⟩) (fun t _ _ => rfl)
  obtain ⟨hp, hwp, hrun⟩ := Nat.find_spec hex
  have hfirst : ∀ q, q < Nat.find hex → ¬ Bad m w q := fun q hq => Nat.find_min hex hq
  set p := Nat.find hex with hpdef
  clear_value p
  clear hpdef
  by_cases hE : ∀ t, t < p → w t = w (t + (m - 1))
  swap
  · refine ⟨wm m w p, wm_good hm hwp hrun hfirst, InfR_tailK hm (p := p) (fun t ht => ?_),
      wm_pres hm hp hwp hrun hE⟩
    simp [wm, show ¬ t < p by omega]
  have hple := E_p_le hm hrun hwp hfirst hE
  rcases Nat.lt_or_ge p (m - 1) with hp2' | hp2'
  · -- case E2a
    have hp2 : p ≤ m - 2 := by omega
    have hL := E2a_L hm hp2 hrun hE
    rcases hdec 0 (m - 1) (by omega) (by omega) (by omega) with htie | htie
    · -- x_0 < x_{m-1}: swap word
      refine ⟨ws m p, ws_good hm, InfR_tailR (p := p + m) (fun t ht => ws_t (by omega)), transfer_key (keyS m p) ?_ ?_ ?_⟩
      · intro x y hx hy hk
        rcases keyS_cases hm hp hp2 hx with ⟨ex1, ex2, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ | ⟨ex1, ex2, e⟩ | ⟨ex1, e⟩ <;>
        rcases keyS_cases hm hp hp2 hy with ⟨ey1, ey2, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ | ⟨ey1, ey2, f⟩ | ⟨ey1, f⟩ <;>
        rw [e, f] at hk <;> omega
      · intro x y hx hy hk
        rcases keyS_cases hm hp hp2 hx with ⟨ex1, ex2, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ | ⟨ex1, ex2, e⟩ | ⟨ex1, e⟩ <;>
        rcases keyS_cases hm hp hp2 hy with ⟨ey1, ey2, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ | ⟨ey1, ey2, f⟩ | ⟨ey1, f⟩ <;>
        rw [e, f] at hk <;> subst_vars <;>
        first
        | omega
        | exact htie
        | (apply run_lt hp hrun <;> first | omega | exact hdec _ _ (by omega) (by omega) (by omega))
        | (apply aR2 hm hp hp2 hwp hrun hL <;> omega)
        | (apply aR4 hm hp hp2 hwp hrun hL <;> omega)
        | (apply aR3a hm hp hp2 hwp hrun hL <;> omega)
        | (apply aR3b hm hp hp2 hwp hrun hL <;> omega)
        | (apply aR3a' hm hp hp2 hwp hrun hL <;> omega)
        | (apply aR3b' hm hp hp2 hwp hrun hL <;> omega)
      · intro x y hx hy hk
        rcases keyS_cases hm hp hp2 hx with ⟨ex1, ex2, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ | ⟨ex1, ex2, e⟩ | ⟨ex1, e⟩ <;>
        rcases keyS_cases hm hp hp2 hy with ⟨ey1, ey2, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ | ⟨ey1, ey2, f⟩ | ⟨ey1, f⟩ <;>
        rw [e, f] at hk <;> subst_vars <;>
        first
        | omega
        | (apply S1 hm hp hp2 <;> omega)
        | (apply S2 hm hp hp2 <;> omega)
        | (apply S3 hm hp hp2 <;> omega)
        | exact S3' hm hp hp2 (by omega)
        | (apply S4 hm hp hp2 <;> omega)
        | (apply S5 hm hp hp2 <;> omega)
        | (apply S89 hm hp hp2 <;> omega)
        | exact S10 hm hp hp2
        | (apply S11 hm hp hp2 <;> omega)
    · -- x_{m-1} < x_0: rotation word
      refine ⟨wr m p, wr_good hm hp, InfR_tailK hm (fun t ht => wr_hi ht), transfer_key (keyR m p) ?_ ?_ ?_⟩
      · intro x y hx hy hk
        rcases (keyR_cases (m := m) (p := p) (t := x)) with ⟨ex1, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ <;>
        rcases (keyR_cases (m := m) (p := p) (t := y)) with ⟨ey1, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ <;>
        rw [e, f] at hk <;> omega
      · intro x y hx hy hk
        rcases (keyR_cases (m := m) (p := p) (t := x)) with ⟨ex1, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ <;>
        rcases (keyR_cases (m := m) (p := p) (t := y)) with ⟨ey1, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ <;>
        rw [e, f] at hk <;>
        first
        | omega
        | (apply run_lt hp hrun <;> first | omega | exact hdec _ _ (by omega) (by omega) (by omega))
        | (apply aR2tie hm hp hp2 hwp hrun hL htie <;> omega)
        | (apply aR4 hm hp hp2 hwp hrun hL <;> omega)
        | (apply aR3a' hm hp hp2 hwp hrun hL <;> omega)
        | (apply aR3b' hm hp hp2 hwp hrun hL <;> omega)
      · intro x y hx hy hk
        rcases (keyR_cases (m := m) (p := p) (t := x)) with ⟨ex1, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ <;>
        rcases (keyR_cases (m := m) (p := p) (t := y)) with ⟨ey1, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ <;>
        rw [e, f] at hk <;>
        first
        | omega
        | (apply Q1 hm hp hp2 <;> omega)
        | (apply Q2 hm hp hp2 <;> omega)
        | (apply Q3 hm hp hp2 <;> omega)
        | (apply Q4 hm hp hp2 <;> omega)
        | (apply Q5 hm hp hp2 <;> omega)
        | (apply Q6' hm hp hp2 <;> omega)
  · -- case E2b: p = m - 1
    have hpm : p = m - 1 := by omega
    subst hpm
    have hw0 : w 0 = true := by rw [hE 0 (by omega)]; simpa using hwp
    have hwL : ∀ t, 1 ≤ t → t ≤ m - 2 → w t = false := fun t h1 h2 => by
      rw [hE t (by omega), add_comm]; exact hrun t h1 h2
    rcases hdec 0 (m - 1) (by omega) (by omega) (by omega) with htie | htie
    · refine ⟨wA m, wA_good hm, InfR_tailK hm (fun t ht => wA_hi ht), transfer_key (keyA m) ?_ ?_ ?_⟩
      · intro x y hx hy hk
        rcases keyA_cases hm hx with ⟨ex1, ex2, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ <;>
        rcases keyA_cases hm hy with ⟨ey1, ey2, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ <;>
        rw [e, f] at hk <;> omega
      · intro x y hx hy hk
        rcases keyA_cases hm hx with ⟨ex1, ex2, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ <;>
        rcases keyA_cases hm hy with ⟨ey1, ey2, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ <;>
        rw [e, f] at hk <;> subst_vars <;>
        first
        | omega
        | exact htie
        | (apply C1 hwp hwL <;> omega)
        | (apply C2 hm hw0 hwp hwL <;> omega)
      · intro x y hx hy hk
        rcases keyA_cases hm hx with ⟨ex1, ex2, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ <;>
        rcases keyA_cases hm hy with ⟨ey1, ey2, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ <;>
        rw [e, f] at hk <;> subst_vars <;>
        first
        | omega
        | exact A5 hm
        | (apply A1 hm <;> omega)
        | (apply A2 hm <;> omega)
        | (apply A3 hm <;> omega)
    · refine ⟨wB m, wB_good hm, InfR_tailR (p := m) (fun t ht => by simp [wB]; omega), transfer_key (keyB m) ?_ ?_ ?_⟩
      · intro x y hx hy hk
        rcases keyB_cases hm hx with ⟨ex1, ex2, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ <;>
        rcases keyB_cases hm hy with ⟨ey1, ey2, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ <;>
        rw [e, f] at hk <;> omega
      · intro x y hx hy hk
        rcases keyB_cases hm hx with ⟨ex1, ex2, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ <;>
        rcases keyB_cases hm hy with ⟨ey1, ey2, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ <;>
        rw [e, f] at hk <;> subst_vars <;>
        first
        | omega
        | exact htie
        | (apply C1 hwp hwL <;> omega)
        | (apply C2 hm hw0 hwp hwL <;> omega)
      · intro x y hx hy hk
        rcases keyB_cases hm hx with ⟨ex1, ex2, e⟩ | ⟨ex1, e⟩ | ⟨ex1, e⟩ <;>
        rcases keyB_cases hm hy with ⟨ey1, ey2, f⟩ | ⟨ey1, f⟩ | ⟨ey1, f⟩ <;>
        rw [e, f] at hk <;> subst_vars <;>
        first
        | omega
        | (apply B1 hm <;> omega)
        | (apply B2 hm <;> omega)

end Assembly

end TM
