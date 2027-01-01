import TM.Basic

/-! Lemma W: every pattern of suffixes is realised by a `Good` word. -/

namespace TM

lemma K_top (m : ℕ) : K m (m - 1) = true := by simp [K]

lemma par_single {u : Wd} {d j : ℕ} (hj : j < d) (huj : u j = true)
    (h : ∀ i < d, i ≠ j → u i = false) : par u d = true := by
  unfold par
  have : (Finset.range d).filter (fun i => u i = true) = {j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hu⟩
      by_contra hne
      have := h i hi hne
      simp_all
    · rintro rfl
      exact ⟨hj, huj⟩
  rw [this]
  simp

/-- agreement below `d`, then `u` has `R` and `v` has `L`, with an odd prefix -/
lemma lt_odd {u v : Wd} {d : ℕ} (ha : ∀ i < d, u i = v i) (hu : u d = true) (hv : v d = false)
    (hp : par u d = true) : TLt u v :=
  ⟨d, ha, by rw [hu, hv]; simp, by rw [hu, hp]⟩

def Bad (m : ℕ) (w : Wd) (q : ℕ) : Prop :=
  1 ≤ q ∧ w q = true ∧ ∀ t, 1 ≤ t → t ≤ m - 2 → w (q + t) = false

/-- a short block at `k` in `w`, read in any `w'` agreeing with `w` on `[k, k+m-2]` -/
lemma notgt_short {m : ℕ} (hm : 4 ≤ m) {w w' : Wd} {k : ℕ} (hk : 1 ≤ k) (hwk : w k = true)
    (hnb : ¬ Bad m w k) (hag : ∀ t, k ≤ t → t ≤ k + m - 2 → w' t = w t) :
    ¬ TLt (K m) (sh w' k) := by
  have hex : ∃ t, 1 ≤ t ∧ t ≤ m - 2 ∧ w (k + t) = true := by
    by_contra hne
    push Not at hne
    exact hnb ⟨hk, hwk, fun t h1 h2 => by
      have := hne t h1 h2
      simpa using this⟩
  classical
  let P : ℕ → Prop := fun t => 1 ≤ t ∧ w (k + t) = true
  have hP : ∃ t, P t := by
    obtain ⟨t, h1, -, h3⟩ := hex
    exact ⟨t, h1, h3⟩
  have hmin := Nat.find_min' hP (show P (hex.choose) from ⟨hex.choose_spec.1, hex.choose_spec.2.2⟩)
  have hle : hex.choose ≤ m - 2 := hex.choose_spec.2.1
  obtain ⟨hf1, hf2⟩ := Nat.find_spec hP
  set t0 := Nat.find hP with ht0
  apply notgt_blk (a := t0 - 1) (by omega) (by omega)
  · show w' (0 + k) = true
    rw [hag _ (by omega) (by omega)]; simpa using hwk
  · intro i h1 h2
    show w' (i + k) = false
    rw [hag _ (by omega) (by omega)]
    have : ¬ P i := Nat.find_min hP (by omega)
    simp only [P, not_and] at this
    have := this h1
    rw [add_comm]; simpa using this
  · show w' (t0 - 1 + 1 + k) = true
    rw [hag _ (by omega) (by omega), show t0 - 1 + 1 + k = k + t0 by omega]
    exact hf2

/-- the run argument: two suffixes starting inside the long run -/
lemma run_lt {m : ℕ} {w : Wd} {p lo hi : ℕ} (hp : 1 ≤ p)
    (hrun : ∀ t, 1 ≤ t → t ≤ m - 2 → w (p + t) = false)
    (h1 : p < lo) (h2 : lo < hi) (h3 : hi < m)
    (hd : TLt (sh w lo) (sh w hi) ∨ TLt (sh w hi) (sh w lo)) : TLt (sh w lo) (sh w hi) := by
  classical
  have inrun : ∀ t, p < t → t < hi → w t = false := fun t a b => by
    have := hrun (t - p) (by omega) (by omega)
    rwa [show p + (t - p) = t by omega] at this
  by_cases hall : ∀ r, hi ≤ r → w r = false
  · exfalso
    have heq : ∀ n, sh w lo n = sh w hi n := by
      intro n
      simp only [sh]
      rw [hall (n + hi) (by omega)]
      by_cases hc : hi ≤ n + lo
      · exact hall _ hc
      · exact inrun _ (by omega) (by omega)
    rcases hd with h | h
    · exact TLt_irrefl _ (TLt_agree h (fun _ => rfl) (fun n => heq n))
    · exact TLt_irrefl _ (TLt_agree h (fun _ => rfl) (fun n => (heq n).symm))
  · push Not at hall
    have hP : ∃ r, hi ≤ r ∧ w r = true := by
      obtain ⟨r, a, b⟩ := hall; exact ⟨r, a, by simpa using b⟩
    obtain ⟨hr1, hr2⟩ := Nat.find_spec hP
    have hmin : ∀ r, hi ≤ r → r < Nat.find hP → w r = false := fun r a b => by
      have := Nat.find_min hP b
      simp only [not_and] at this
      simpa using this a
    apply lt_run (b := Nat.find hP - hi)
    · intro i hi'
      show w (i + lo) = false
      by_cases hc : hi ≤ i + lo
      · exact hmin _ hc (by omega)
      · exact inrun _ (by omega) (by omega)
    · intro i hi'
      exact hmin _ (by omega) (by omega)
    · show w (Nat.find hP - hi + hi) = true
      rw [Nat.sub_add_cancel hr1]; exact hr2

/-- transfer of a whole pattern through a ranking function -/
lemma transfer_key {m : ℕ} {w w' : Wd} (key : ℕ → ℕ)
    (hinj : ∀ x y, x < m → y < m → key x = key y → x = y)
    (h1 : ∀ x y, x < m → y < m → key x < key y → TLt (sh w x) (sh w y))
    (h2 : ∀ x y, x < m → y < m → key x < key y → TLt (sh w' x) (sh w' y)) :
    ∀ x y, x < m → y < m → TLt (sh w x) (sh w y) → TLt (sh w' x) (sh w' y) := by
  intro x y hx hy h
  rcases lt_trichotomy (key x) (key y) with c | c | c
  · exact h2 x y hx hy c
  · have := hinj x y hx hy c
    subst this
    exact absurd h (TLt_irrefl _)
  · exact absurd h (TLt_asymm (h1 y x hy hx c))

end TM
