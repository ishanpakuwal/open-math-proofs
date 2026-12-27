import Mathlib

open Finset

namespace CumSub

variable (a m : ℕ)

/-- `z_j = max(0, a - j d)`, `d = m - a` -/
def zf (j : ℕ) : ℕ := a - j * (m - a)

/-- value in a row with threshold `z` at offset `r` -/
def P (z r : ℕ) : ℤ :=
  if r < z then 0 else if r ≤ m then (r : ℤ) else if r < m + z then (m : ℤ) else 2 * m - r

/-- closed form of the outcome -/
def F (x : ℕ) : ℤ := P m (zf a m (x / (2 * m))) (x % (2 * m))

lemma F_eq (hm : 0 < m) (j r : ℕ) (hr : r < 2 * m) : F a m (2 * m * j + r) = P m (zf a m j) r := by
  unfold F
  have h1 : (2 * m * j + r) / (2 * m) = j := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  have h2 : (2 * m * j + r) % (2 * m) = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [h1, h2]

/-- outcome of the previous position `x - s`, written through the row data -/
def prev (zj zp r s : ℕ) : ℤ := if s ≤ r then P m zj (r - s) else P m zp (2 * m + r - s)

def gopt (zj zp r : ℕ) : ℕ := if max zj 1 ≤ r ∧ r < zp then r + m - zp else m

set_option maxHeartbeats 4000000 in
lemma core (zj zp r : ℕ) (h1 : 1 ≤ a) (ham : a < m) (hr : r < 2 * m) (hzj : zj ≤ a)
    (hrow : (zj = a ∧ zp = m ∧ a ≤ r) ∨ (zp ≤ a ∧ zj = zp - (m - a))) (s : ℕ)
    (hs1 : a ≤ s) (hs2 : s ≤ m) (hs0 : zp = m → s ≤ r) :
    (s : ℤ) - prev m zj zp r s ≤ P m zj r ∧
    (gopt m zj zp r < s → (s : ℤ) - prev m zj zp r s < P m zj r) := by
  have hmax : max zj 1 = if zj ≤ 1 then 1 else zj := by
    rcases Nat.le_total zj 1 with h | h
    · rw [max_eq_right h, if_pos h]
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'; simp
      · rw [max_eq_left h, if_neg (by omega)]
  unfold prev gopt P
  rw [hmax]
  constructor
  · by_cases hsr : s ≤ r
    · rw [if_pos hsr]; split_ifs <;> omega
    · rw [if_neg hsr]; split_ifs <;> omega
  · intro hg
    by_cases hsr : s ≤ r
    · rw [if_pos hsr]; split_ifs at hg ⊢ <;> omega
    · rw [if_neg hsr]; split_ifs at hg ⊢ <;> omega

set_option maxHeartbeats 4000000 in
lemma core_opt (zj zp r : ℕ) (h1 : 1 ≤ a) (ham : a < m) (hr : r < 2 * m) (hzj : zj ≤ a)
    (hrow : (zj = a ∧ zp = m ∧ a ≤ r) ∨ (zp ≤ a ∧ zj = zp - (m - a))) :
    a ≤ gopt m zj zp r ∧ gopt m zj zp r ≤ m ∧ (zp = m → gopt m zj zp r ≤ r) ∧
    (gopt m zj zp r : ℤ) - prev m zj zp r (gopt m zj zp r) = P m zj r := by
  have hmax : max zj 1 = if zj ≤ 1 then 1 else zj := by
    rcases Nat.le_total zj 1 with h | h
    · rw [max_eq_right h, if_pos h]
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'; simp
      · rw [max_eq_left h, if_neg (by omega)]
  unfold prev gopt P
  rw [hmax]
  split_ifs <;> omega

/-! ## The game, literally (Definitions 1–4 of the paper) for `S = {a, …, m}` -/

/-- Definition 2: `f` is the outcome function of the game with action set `{a,…,m}`. -/
def IsOutcome (f : ℕ → ℤ) : Prop :=
  ∀ x, (x < a → f x = 0) ∧
    (a ≤ x → IsGreatest {v : ℤ | ∃ s ∈ Icc a m, s ≤ x ∧ v = (s : ℤ) - f (x - s)} (f x))

/-- Definition 3: `s` is the optimal (largest maximizing) action at `x`. -/
def IsOpt (f : ℕ → ℤ) (x s : ℕ) : Prop :=
  IsGreatest {t : ℕ | t ∈ Icc a m ∧ t ≤ x ∧ (t : ℤ) - f (x - t) = f x} s

/-- previous row threshold -/
def zpf (j : ℕ) : ℕ := if j = 0 then m else zf a m (j - 1)

/-- closed form of the optimal action -/
def G (x : ℕ) : ℕ := gopt m (zf a m (x / (2 * m))) (zpf a m (x / (2 * m))) (x % (2 * m))

lemma zf_succ (j : ℕ) : zf a m (j + 1) = zf a m j - (m - a) := by
  unfold zf; rw [Nat.succ_mul, Nat.sub_add_eq]

lemma zf_le (j : ℕ) : zf a m j ≤ a := Nat.sub_le _ _

/-- the row data satisfy the hypotheses of `core` -/
lemma row_ok (j r : ℕ) (hx : a ≤ 2 * m * j + r) (hr : r < 2 * m) :
    (zf a m j = a ∧ zpf a m j = m ∧ a ≤ r) ∨
      (zpf a m j ≤ a ∧ zf a m j = zpf a m j - (m - a)) := by
  rcases j with _ | k
  · left; simp only [mul_zero, zero_add] at hx
    exact ⟨by simp [zf], by simp [zpf], hx⟩
  · right
    simp only [zpf, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    exact ⟨zf_le a m k, zf_succ a m k⟩

lemma F_prev (hm : 0 < m) (j r s : ℕ) (hr : r < 2 * m) (hs : s ≤ 2 * m * j + r) (hsm : s ≤ m) :
    F a m (2 * m * j + r - s) = prev m (zf a m j) (zpf a m j) r s := by
  unfold prev
  by_cases hsr : s ≤ r
  · rw [if_pos hsr, show 2 * m * j + r - s = 2 * m * j + (r - s) by omega, F_eq a m hm _ _ (by omega)]
  · rw [if_neg hsr]
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by
      rcases j with _ | j
      · simp at hs; omega
      · simp⟩
    rw [show 2 * m * (k + 1) + r - s = 2 * m * k + (2 * m + r - s) by rw [Nat.mul_succ]; omega,
      F_eq a m hm _ _ (by omega)]
    simp [zpf]

theorem F_isOutcome (h1 : 1 ≤ a) (ham : a < m) : IsOutcome a m (F a m) := by
  have hm : 0 < m := by omega
  intro x
  set j := x / (2 * m)
  set r := x % (2 * m)
  have hx : x = 2 * m * j + r := (Nat.div_add_mod x (2 * m)).symm
  have hr : r < 2 * m := Nat.mod_lt _ (by omega)
  constructor
  · intro hxa
    have hj : j = 0 := Nat.div_eq_of_lt (by omega)
    have : r = x := Nat.mod_eq_of_lt (by omega)
    rw [hx, F_eq a m hm _ _ hr, hj]
    simp only [P, zf, zero_mul, Nat.sub_zero]
    rw [if_pos (by omega)]
  · intro hxa
    have hrow := row_ok a m j r (by omega) hr
    have hF : F a m x = P m (zf a m j) r := by rw [hx, F_eq a m hm _ _ hr]
    constructor
    · obtain ⟨g1, g2, g3, g4⟩ := core_opt a m _ _ r h1 ham hr (zf_le a m j) hrow
      refine ⟨gopt m (zf a m j) (zpf a m j) r, mem_Icc.2 ⟨g1, g2⟩, ?_, ?_⟩
      · rcases j.eq_zero_or_pos with hj | hj
        · have : zpf a m j = m := by simp [zpf, hj]
          have := g3 this; omega
        · have : 2 * m ≤ 2 * m * j := Nat.le_mul_of_pos_right _ hj
          omega
      · rw [hF, ← g4, show x - gopt m (zf a m j) (zpf a m j) r = 2 * m * j + r - gopt m (zf a m j) (zpf a m j) r by rw [← hx]]
        rw [F_prev a m hm j r _ hr (by
          rcases j.eq_zero_or_pos with hj | hj
          · have : zpf a m j = m := by simp [zpf, hj]
            have := g3 this; omega
          · have : 2 * m ≤ 2 * m * j := Nat.le_mul_of_pos_right _ hj
            omega) g2]
    · rintro v ⟨s, hs, hsx, rfl⟩
      rw [mem_Icc] at hs
      have hs0 : zpf a m j = m → s ≤ r := by
        intro hz
        rcases j.eq_zero_or_pos with hj | hj
        · have : x = r := by rw [hx, hj]; simp
          omega
        · simp only [zpf, (Nat.pos_iff_ne_zero.1 hj), if_false] at hz
          have := zf_le a m (j - 1); omega
      rw [hF]
      rw [hx] at hsx ⊢
      rw [F_prev a m hm j r s hr hsx hs.2]
      exact (core a m _ _ r h1 ham hr (zf_le a m j) hrow s hs.1 hs.2 hs0).1

theorem outcome_unique (h1 : 1 ≤ a) {f g : ℕ → ℤ} (hf : IsOutcome a m f) (hg : IsOutcome a m g) :
    f = g := by
  funext x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hxa : x < a
    · rw [(hf x).1 hxa, (hg x).1 hxa]
    · push_neg at hxa
      have hset : {v : ℤ | ∃ s ∈ Icc a m, s ≤ x ∧ v = (s : ℤ) - f (x - s)} =
          {v : ℤ | ∃ s ∈ Icc a m, s ≤ x ∧ v = (s : ℤ) - g (x - s)} := by
        ext v; simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨s, hs, hsx, rfl⟩
          exact ⟨s, hs, hsx, by rw [ih (x - s) (by have := (mem_Icc.1 hs).1; omega)]⟩
        · rintro ⟨s, hs, hsx, rfl⟩
          exact ⟨s, hs, hsx, by rw [ih (x - s) (by have := (mem_Icc.1 hs).1; omega)]⟩
      have h2 := (hg x).2 hxa
      rw [← hset] at h2
      exact ((hf x).2 hxa).unique h2

theorem G_isOpt (h1 : 1 ≤ a) (ham : a < m) (x : ℕ) (hxa : a ≤ x) : IsOpt a m (F a m) x (G a m x) := by
  have hm : 0 < m := by omega
  set j := x / (2 * m)
  set r := x % (2 * m)
  have hx : x = 2 * m * j + r := (Nat.div_add_mod x (2 * m)).symm
  have hr : r < 2 * m := Nat.mod_lt _ (by omega)
  have hrow := row_ok a m j r (by omega) hr
  have hF : F a m x = P m (zf a m j) r := by rw [hx, F_eq a m hm _ _ hr]
  have hG : G a m x = gopt m (zf a m j) (zpf a m j) r := rfl
  have hvalid : ∀ s, s ≤ m → s ≤ x → zpf a m j = m → s ≤ r := by
    intro s _ hsx hz
    rcases j.eq_zero_or_pos with hj | hj
    · have : x = r := by rw [hx, hj]; simp
      omega
    · simp only [zpf, (Nat.pos_iff_ne_zero.1 hj), if_false] at hz
      have := zf_le a m (j - 1); omega
  obtain ⟨g1, g2, g3, g4⟩ := core_opt a m _ _ r h1 ham hr (zf_le a m j) hrow
  have gx : gopt m (zf a m j) (zpf a m j) r ≤ x := by
    rcases j.eq_zero_or_pos with hj | hj
    · have : zpf a m j = m := by simp [zpf, hj]
      have := g3 this; omega
    · have : 2 * m ≤ 2 * m * j := Nat.le_mul_of_pos_right _ hj
      omega
  rw [hG]
  constructor
  · refine ⟨mem_Icc.2 ⟨g1, g2⟩, gx, ?_⟩
    rw [hF, show x - gopt m (zf a m j) (zpf a m j) r = 2 * m * j + r - gopt m (zf a m j) (zpf a m j) r by rw [← hx],
      F_prev a m hm j r _ hr (by omega) g2]
    exact g4
  · rintro t ⟨ht, htx, heq⟩
    rw [mem_Icc] at ht
    by_contra hlt
    push_neg at hlt
    have hc := (core a m _ _ r h1 ham hr (zf_le a m j) hrow t ht.1 ht.2 (hvalid t ht.2 htx)).2 hlt
    rw [hF, show x - t = 2 * m * j + r - t by rw [← hx], F_prev a m hm j r t hr (by omega) ht.2] at heq
    exact absurd heq (ne_of_lt hc)

/-- the row in which the convergence happens -/
def J : ℕ := if 2 ≤ a then (a - 2) / (m - a) + 1 else 0

/-- the convergence point `ξ(S)` -/
def xi : ℕ := 2 * m * J a m + zpf a m (J a m)

lemma zf_small (ham : a < m) (j : ℕ) (hj : J a m ≤ j) : zf a m j ≤ 1 := by
  unfold zf
  unfold J at hj
  split_ifs at hj with h2
  · have hd : 0 < m - a := by omega
    have h3 := Nat.lt_div_mul_add (a := a - 2) hd
    have h4 : ((a - 2) / (m - a) + 1) * (m - a) ≤ j * (m - a) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at h4
    omega
  · omega

lemma zp_big (ham : a < m) (h1 : 1 ≤ a) : 2 ≤ zpf a m (J a m) ∧ zpf a m (J a m) ≤ m := by
  unfold zpf J
  split_ifs with h2 h3
  · omega
  · have hd : 0 < m - a := by omega
    have h4 := Nat.div_mul_le_self (a - 2) (m - a)
    unfold zf
    simp only [Nat.add_sub_cancel]
    omega
  · omega
  · omega

lemma G_eq_m (h1 : 1 ≤ a) (ham : a < m) (y : ℕ) (hy : xi a m ≤ y) : G a m y = m := by
  have hm : 0 < m := by omega
  set j := y / (2 * m)
  set r := y % (2 * m)
  have hx : y = 2 * m * j + r := (Nat.div_add_mod y (2 * m)).symm
  have hr : r < 2 * m := Nat.mod_lt _ (by omega)
  have hzp := zp_big a m ham h1
  unfold G gopt
  rw [if_neg]
  rintro ⟨hc1, hc2⟩
  change max (zf a m j) 1 ≤ r at hc1
  change r < zpf a m j at hc2
  unfold xi at hy
  rcases lt_trichotomy j (J a m) with hj | hj | hj
  · have : 2 * m * (j + 1) ≤ 2 * m * J a m := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_succ] at this
    omega
  · rw [hj] at hc2 hx; omega
  · have hj0 : j ≠ 0 := by omega
    have : zpf a m j = zf a m (j - 1) := by simp [zpf, hj0]
    have := zf_small a m ham (j - 1) (by omega)
    have : 1 ≤ max (zf a m j) 1 := le_max_right _ _
    omega

lemma G_before (h1 : 1 ≤ a) (ham : a < m) : a ≤ xi a m - 1 ∧ G a m (xi a m - 1) = m - 1 := by
  have hm : 0 < m := by omega
  have hzp := zp_big a m ham h1
  have hr : zpf a m (J a m) - 1 < 2 * m := by omega
  have hx : xi a m - 1 = 2 * m * J a m + (zpf a m (J a m) - 1) := by unfold xi; omega
  have hdiv : (xi a m - 1) / (2 * m) = J a m := by
    rw [hx, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  have hmod : (xi a m - 1) % (2 * m) = zpf a m (J a m) - 1 := by
    rw [hx, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hzj : zf a m (J a m) + 1 ≤ zpf a m (J a m) ∨ zf a m (J a m) ≤ 1 :=
    Or.inr (zf_small a m ham _ le_rfl)
  constructor
  · rcases Nat.eq_zero_or_pos (J a m) with h0 | h0
    · have : zpf a m (J a m) = m := by simp [zpf, h0]
      unfold J at h0
      split_ifs at h0 with h2 <;> omega
    · have : 2 * m ≤ 2 * m * J a m := Nat.le_mul_of_pos_right _ h0
      omega
  · unfold G gopt
    rw [hdiv, hmod, if_pos]
    · omega
    · have := zf_small a m ham (J a m) le_rfl
      constructor
      · rcases Nat.le_total (zf a m (J a m)) 1 with h | h
        · rw [max_eq_right h]; omega
        · rw [max_eq_left h]; omega
      · omega

/-- **Convergence** (Definition 4): optimal play is the maximal action `m` from `ξ` on,
but not at `ξ - 1`. -/
theorem converges (h1 : 1 ≤ a) (ham : a < m) :
    (∀ y, xi a m ≤ y → IsOpt a m (F a m) y m) ∧ a ≤ xi a m - 1 ∧
      ¬ IsOpt a m (F a m) (xi a m - 1) m := by
  obtain ⟨hb1, hb2⟩ := G_before a m h1 ham
  refine ⟨fun y hy => ?_, hb1, fun h => ?_⟩
  · have := G_isOpt a m h1 ham y (by have := hb1; omega)
    rwa [G_eq_m a m h1 ham y hy] at this
  · have h2 := G_isOpt a m h1 ham _ hb1
    rw [hb2] at h2
    have := h.unique h2
    omega

/-- **The convergence interval** `tr^m_a`: `ξ` lies strictly inside the `j`-th interval
`{2(j-1)m, …, 2jm}` exactly for `j = ⌈(m-1)/(m-a)⌉`. -/
theorem tr_formula (h1 : 1 ≤ a) (ham : a < m) (j : ℕ) :
    (2 * (j - 1) * m ≤ xi a m ∧ xi a m ≤ 2 * j * m) ↔ j = (m - 1 + (m - a) - 1) / (m - a) := by
  have hzp := zp_big a m ham h1
  have hJ : J a m + 1 = (m - 1 + (m - a) - 1) / (m - a) := by
    unfold J
    have hd : 0 < m - a := by omega
    split_ifs with h2
    · rw [show m - 1 + (m - a) - 1 = (a - 2) + 2 * (m - a) by omega, Nat.add_mul_div_right _ _ hd]
    · have ha : a = 1 := by omega
      subst ha
      exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
  rw [← hJ]
  unfold xi
  have e1 : ∀ k : ℕ, 2 * k * m = 2 * m * k := fun k => by ring
  rw [e1, e1]
  constructor
  · rintro ⟨hl, hu⟩
    rcases lt_trichotomy j (J a m + 1) with h | h | h
    · have : 2 * m * j ≤ 2 * m * J a m := Nat.mul_le_mul_left _ (by omega)
      omega
    · exact h
    · have : 2 * m * (J a m + 1) ≤ 2 * m * (j - 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this
      omega
  · rintro rfl
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_succ]
    omega

end CumSub

open Finset

namespace Quot

variable (N : ℕ)

/-- values `⌊N/d⌋`, `1 ≤ d ≤ N+1` -/
def W : Finset ℕ := (Icc 1 (N + 1)).image (N / ·)

def psi (w : ℕ) : ℕ := N / (w + 1)

variable {N}

lemma memW {w : ℕ} : w ∈ W N ↔ ∃ d, 1 ≤ d ∧ d ≤ N + 1 ∧ N / d = w := by
  simp [W, and_assoc]

lemma le_of_memW {w : ℕ} (h : w ∈ W N) : w ≤ N := by
  obtain ⟨d, h1, -, rfl⟩ := memW.1 h; exact Nat.div_le_self _ _

lemma psi_mem {w : ℕ} (h : w ∈ W N) : psi N w ∈ W N :=
  memW.2 ⟨w + 1, by omega, by have := le_of_memW h; omega, rfl⟩

lemma divfacts (N k : ℕ) (hk : 0 < k) : N / k * k ≤ N ∧ N < N / k * k + k :=
  ⟨Nat.div_mul_le_self N k, Nat.lt_div_mul_add hk⟩

lemma psi_psi {w : ℕ} (h : w ∈ W N) : psi N (psi N w) = w := by
  obtain ⟨d, h1, h2, rfl⟩ := memW.1 h
  unfold psi
  obtain ⟨A1, A2⟩ := divfacts N d (by omega)
  obtain ⟨B1, B2⟩ := divfacts N (N / d + 1) (Nat.succ_pos _)
  generalize N / d = w at *
  generalize N / (w + 1) = u at *
  have hud : u < d := by
    by_contra hc; push_neg at hc
    have : d * (w + 1) ≤ u * (w + 1) := Nat.mul_le_mul_right _ hc
    nlinarith
  apply Nat.div_eq_of_lt_le
  · calc w * (u + 1) ≤ w * d := Nat.mul_le_mul_left _ hud
      _ ≤ N := by linarith [Nat.mul_comm w d]
  · nlinarith

lemma psi_anti {w w' : ℕ} (h : w ≤ w') : psi N w' ≤ psi N w :=
  Nat.div_le_div_left (by omega) (by omega)

lemma psi_strictAnti {w w' : ℕ} (hw : w ∈ W N) (hw' : w' ∈ W N) (h : w < w') :
    psi N w' < psi N w := by
  rcases (psi_anti (N := N) h.le).lt_or_eq with h' | h'
  · exact h'
  · have := congrArg (psi N) h'
    rw [psi_psi hw, psi_psi hw'] at this; omega

/-- the next value above `w` is `N / psi w` -/
lemma succ_le {w v : ℕ} (hw : w ∈ W N) (hv : v ∈ W N) (h : w < v) : N / psi N w ≤ v := by
  obtain ⟨d, h1, h2, rfl⟩ := memW.1 hv
  have hd : d ≤ psi N w := by
    unfold psi
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : (w + 1) * d ≤ N / d * d := Nat.mul_le_mul_right _ h
    have := Nat.div_mul_le_self N d
    linarith [Nat.mul_comm (w + 1) d]
  exact Nat.div_le_div_left hd (by omega)

lemma succ_mem {w : ℕ} (hw : w ∈ W N) (hlt : w < N) : N / psi N w ∈ W N ∧ w < N / psi N w := by
  have hp : 1 ≤ psi N w := by
    unfold psi; rw [Nat.le_div_iff_mul_le (by omega)]; omega
  refine ⟨memW.2 ⟨psi N w, hp, by have := le_of_memW (psi_mem hw); omega, rfl⟩, ?_⟩
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp]
  unfold psi
  have := Nat.div_mul_le_self N (w + 1)
  linarith [Nat.mul_comm (N / (w + 1)) (w + 1)]

/-- multiplicity of a value `u ≥ 1` -/
lemma mult (u : ℕ) (hu : 1 ≤ u) :
    ((Icc 1 (N + 1)).filter (fun d => N / d = u)).card = N / u - N / (u + 1) := by
  have : (Icc 1 (N + 1)).filter (fun d => N / d = u) = Ioc (N / (u + 1)) (N / u) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      constructor
      · rw [Nat.div_lt_iff_lt_mul (by omega)]
        have := Nat.lt_div_mul_add (a := N) (show 0 < d by omega); nlinarith
      · exact Nat.le_div_iff_mul_le (by omega) |>.2 (by
          have := Nat.div_mul_le_self N d; linarith [Nat.mul_comm d (N / d)])
    · rintro ⟨h1, h2⟩
      have hd : 1 ≤ d := Nat.zero_lt_of_lt h1
      refine ⟨⟨hd, ?_⟩, ?_⟩
      · have := Nat.div_le_self N u; have := Nat.div_le_self N (u+1); omega
      · apply le_antisymm
        · rw [Nat.div_lt_iff_lt_mul (by omega)] at h1
          exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hd).2 (by linarith [Nat.mul_comm d (u + 1)]))
        · rw [Nat.le_div_iff_mul_le (by omega)]
          have := (Nat.le_div_iff_mul_le (by omega)).1 h2
          linarith [Nat.mul_comm u d]
  rw [this, Nat.card_Ioc]

lemma small_mem {w : ℕ} (h : w * (w + 1) ≤ N) : w ∈ W N := by
  -- w = psi (psi w)
  have hu : w ≤ N / (w + 1) := (Nat.le_div_iff_mul_le (by omega)).2 h
  refine memW.2 ⟨N / (w + 1) + 1, by omega, by have := Nat.div_le_self N (w + 1); omega, ?_⟩
  obtain ⟨B1, B2⟩ := divfacts N (w + 1) (by omega)
  generalize N / (w + 1) = u at *
  apply Nat.div_eq_of_lt_le
  · nlinarith
  · nlinarith

lemma psi_eq_iff (w : ℕ) : psi N w = w ↔ w * (w + 1) ≤ N ∧ N < (w + 1) * (w + 1) := by
  unfold psi
  constructor
  · intro h
    obtain ⟨B1, B2⟩ := divfacts N (w + 1) (by omega)
    rw [h] at B1 B2
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le (by linarith [Nat.mul_comm w (w+1)]) (by linarith)

lemma sq_iff (w : ℕ) : w * (w + 1) ≤ N ↔ 2 * w + 1 ≤ Nat.sqrt (4 * N + 1) := by
  rw [Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

lemma sq_iff' (w : ℕ) : N < (w + 1) * (w + 1) ↔ Nat.sqrt (4 * N + 1) < 2 * w + 2 := by
  rw [Nat.sqrt_lt]
  constructor <;> intro h <;> nlinarith

theorem card_W : (W N).card = Nat.sqrt (4 * N + 1) := by
  set s := Nat.sqrt (4 * N + 1)
  set A := (W N).filter (fun w => w * (w + 1) ≤ N)
  set B := (W N).filter (fun w => ¬ w * (w + 1) ≤ N)
  have hWAB : (W N).card = A.card + B.card := (card_filter_add_card_filter_not _).symm
  have hA : A = range ((s + 1) / 2) := by
    ext w
    simp only [A, mem_filter, mem_range]
    constructor
    · rintro ⟨-, h⟩; have := (sq_iff w).1 h; omega
    · intro h
      have h' : w * (w + 1) ≤ N := (sq_iff w).2 (by omega)
      exact ⟨small_mem h', h'⟩
  have hB : B.card = (A.filter (fun w => psi N w ≠ w)).card := by
    apply Finset.card_nbij' (psi N) (psi N)
    · intro w hw
      simp only [B, mem_coe, mem_filter] at hw
      have hp := psi_mem hw.1
      have hlt : psi N w < w := by
        unfold psi; rw [Nat.div_lt_iff_lt_mul (by omega)]; push_neg at hw; linarith [hw.2]
      simp only [A, mem_coe, mem_filter]
      have e := psi_psi hw.1
      refine ⟨⟨hp, ?_⟩, by omega⟩
      have : psi N w ≤ psi N (psi N w) := by omega
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).1 this
    · intro w hw
      simp only [A, mem_coe, mem_filter] at hw
      simp only [B, mem_coe, mem_filter]
      refine ⟨psi_mem hw.1.1, fun h => ?_⟩
      have h1 : w ≤ psi N w := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 hw.1.2
      have h2 : psi N w ≤ psi N (psi N w) := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 h
      rw [psi_psi hw.1.1] at h2
      exact hw.2 (le_antisymm h2 h1)
    · intro w hw; simp only [B, mem_coe, mem_filter] at hw; exact psi_psi hw.1
    · intro w hw; simp only [A, mem_coe, mem_filter] at hw; exact psi_psi hw.1.1
  have hF : (A.filter (fun w => psi N w ≠ w)).card + (A.filter (fun w => psi N w = w)).card = A.card := by
    rw [add_comm]; exact card_filter_add_card_filter_not _
  have hfix : A.filter (fun w => psi N w = w) = if s % 2 = 1 then {s / 2} else ∅ := by
    ext w
    simp only [A, mem_filter, psi_eq_iff]
    constructor
    · rintro ⟨⟨-, -⟩, h1, h2⟩
      have := (sq_iff w).1 h1; have := (sq_iff' w).1 h2
      rw [if_pos (by omega), mem_singleton]; omega
    · intro h
      split_ifs at h with hs
      · rw [mem_singleton] at h
        have h1 : w * (w + 1) ≤ N := (sq_iff w).2 (by omega)
        exact ⟨⟨small_mem h1, h1⟩, h1, (sq_iff' w).2 (by omega)⟩
      · simp at h
  rw [hfix] at hF
  rw [hWAB, hB, hA, card_range] at *
  split_ifs at hF with hs
  · rw [card_singleton] at hF; omega
  · rw [card_empty] at hF; omega

section order
variable (N)

/-- `x i`: the `i`-th smallest value -/
noncomputable def x : Fin (W N).card ↪o ℕ := (W N).orderEmbOfFin rfl

variable {N}

lemma x_mem (i : Fin (W N).card) : x N i ∈ W N := orderEmbOfFin_mem _ _ i

lemma x_rev (i : Fin (W N).card) : psi N (x N i) = x N i.rev := by
  have key : (fun j : Fin (W N).card => psi N (x N j.rev)) = x N := by
    apply orderEmbOfFin_unique rfl
    · intro j; exact psi_mem (x_mem _)
    · intro j k hjk
      apply psi_strictAnti (x_mem _) (x_mem _)
      exact (x N).strictMono (Fin.rev_lt_rev.2 hjk)
  have := congrFun key i.rev
  simp only [Fin.rev_rev] at this
  exact this

lemma x_succ (i : Fin (W N).card) (h : i.val + 1 < (W N).card) :
    x N ⟨i.val + 1, h⟩ = N / psi N (x N i) := by
  have hlt : x N i < x N ⟨i.val + 1, h⟩ := (x N).strictMono (Fin.mk_lt_mk.2 (by simp))
  have hN : x N i < N := lt_of_lt_of_le hlt (le_of_memW (x_mem _))
  obtain ⟨hm, hgt⟩ := succ_mem (x_mem i) hN
  apply le_antisymm
  · have : N / psi N (x N i) ∈ Set.range (x N) := by
      unfold x; rw [range_orderEmbOfFin]; exact hm
    obtain ⟨k, hk⟩ := this
    rw [← hk] at hgt ⊢
    have : i < k := (x N).strictMono.lt_iff_lt.1 hgt
    exact (x N).monotone (Fin.mk_le_of_le_val (by omega))
  · exact succ_le (x_mem i) (x_mem _) hlt

/-- duality for the values `⌊N/d⌋` -/
theorem duality (i : Fin (W N).card) (h : i.val + 1 < (W N).card) :
    ((Icc 1 (N + 1)).filter (fun d => N / d = x N i.rev)).card = x N ⟨i.val + 1, h⟩ - x N i := by
  have hlt : x N i < x N ⟨i.val + 1, h⟩ := (x N).strictMono (Fin.mk_lt_mk.2 (by simp))
  have hN : x N i < N := lt_of_lt_of_le hlt (le_of_memW (x_mem _))
  have hp : 1 ≤ psi N (x N i) := by
    unfold psi; rw [Nat.le_div_iff_mul_le (by omega)]; omega
  rw [← x_rev, mult _ hp, x_succ i h]
  congr 1
  exact psi_psi (x_mem i)

end order

end Quot

namespace CumSub

/-- `tr^m_a`, the index of the convergence interval, as computed in `tr_formula` -/
def trv (m a : ℕ) : ℕ := (m - 1 + (m - a) - 1) / (m - a)

lemma trv_eq (m a : ℕ) (ha : 1 ≤ a) (ham : a < m) : trv m a = (m - 2) / (m - a) + 1 := by
  unfold trv
  rw [show m - 1 + (m - a) - 1 = (m - 2) + 1 * (m - a) by omega, Nat.add_mul_div_right _ _ (by omega)]

/-- the set `x^m` of values of `tr^m_a`, `1 ≤ a ≤ m-1` -/
def X (m : ℕ) : Finset ℕ := (Icc 1 (m - 1)).image (trv m)

lemma X_eq (m : ℕ) (hm : 2 ≤ m) : X m = (Quot.W (m - 2)).image (· + 1) := by
  ext v
  simp only [X, mem_image, mem_Icc, Quot.memW]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
    exact ⟨(m - 2) / (m - a), ⟨m - a, by omega, by omega, rfl⟩, (trv_eq m a h1 (by omega)).symm⟩
  · rintro ⟨w, ⟨d, h1, h2, rfl⟩, rfl⟩
    exact ⟨m - d, ⟨by omega, by omega⟩, by rw [trv_eq m _ (by omega) (by omega)]; congr 2; omega⟩

lemma X_card (m : ℕ) (hm : 2 ≤ m) : (X m).card = (Quot.W (m - 2)).card := by
  rw [X_eq m hm, card_image_of_injective _ (add_left_injective 1)]

/-- **Conjecture 16, first part**: `#x^m = ⌊√(4m-7)⌋`. -/
theorem conj16_card (m : ℕ) (hm : 2 ≤ m) : (X m).card = Nat.sqrt (4 * m - 7) := by
  rw [X_card m hm, Quot.card_W]; congr 1; omega

lemma X_emb (m : ℕ) (hm : 2 ≤ m) (i : Fin (X m).card) :
    (X m).orderEmbOfFin rfl i = Quot.x (m - 2) (Fin.cast (X_card m hm) i) + 1 := by
  have key : (fun j : Fin (X m).card => Quot.x (m - 2) (Fin.cast (X_card m hm) j) + 1) =
      (X m).orderEmbOfFin rfl := by
    apply orderEmbOfFin_unique rfl
    · intro j
      have := mem_image_of_mem (· + 1) (Quot.x_mem (Fin.cast (X_card m hm) j))
      rwa [← X_eq m hm] at this
    · intro j k hjk
      have := (Quot.x (m - 2)).strictMono (show Fin.cast (X_card m hm) j < Fin.cast (X_card m hm) k from hjk)
      simp only; omega
  exact (congrFun key i).symm

lemma mult_eq (m : ℕ) (hm : 2 ≤ m) (w : ℕ) :
    ((Icc 1 (m - 1)).filter (fun a => trv m a = w + 1)).card =
      ((Icc 1 (m - 2 + 1)).filter (fun d => (m - 2) / d = w)).card := by
  apply Finset.card_nbij' (fun a => m - a) (fun d => m - d)
  · intro a ha
    simp only [mem_coe, mem_filter, mem_Icc] at ha ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [trv_eq m a (by omega) (by omega)] at ha; omega
  · intro d hd
    simp only [mem_coe, mem_filter, mem_Icc] at hd ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [trv_eq m _ (by omega) (by omega), show m - (m - d) = d by omega]; omega
  · intro a ha; simp only [mem_coe, mem_filter, mem_Icc] at ha; dsimp only; omega
  · intro d hd; simp only [mem_coe, mem_filter, mem_Icc] at hd; dsimp only; omega

/-- **Conjecture 16, second part (duality)**: with `x_1 < x_2 < … < x_K` the elements of `x^m`
and `M_j = #{a : tr^m_a = x_j}`, we have `M_{K+1-i} = x_{i+1} - x_i` for `1 ≤ i < K`
(here 0-indexed: `M (rev i) = x (i+1) - x i`). -/
theorem conj16_duality (m : ℕ) (hm : 2 ≤ m) (i : Fin (X m).card) (h : i.val + 1 < (X m).card) :
    ((Icc 1 (m - 1)).filter (fun a => trv m a = (X m).orderEmbOfFin rfl i.rev)).card =
      (X m).orderEmbOfFin rfl ⟨i.val + 1, h⟩ - (X m).orderEmbOfFin rfl i := by
  rw [X_emb m hm, X_emb m hm, X_emb m hm, mult_eq m hm]
  have h' : (Fin.cast (X_card m hm) i).val + 1 < (Quot.W (m - 2)).card := by
    simp only [Fin.val_cast]; rw [← X_card m hm]; exact h
  have e1 : Fin.cast (X_card m hm) i.rev = (Fin.cast (X_card m hm) i).rev := by
    ext; simp [Fin.val_rev, X_card m hm]
  have e2 : Fin.cast (X_card m hm) ⟨i.val + 1, h⟩ = ⟨(Fin.cast (X_card m hm) i).val + 1, h'⟩ := by
    ext; simp
  rw [e1, e2, Quot.duality _ h']
  omega

end CumSub

#print axioms CumSub.F_isOutcome
#print axioms CumSub.G_isOpt
#print axioms CumSub.converges
#print axioms CumSub.tr_formula
#print axioms CumSub.conj16_card
#print axioms CumSub.conj16_duality
