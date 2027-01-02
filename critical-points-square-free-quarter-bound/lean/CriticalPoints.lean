import Mathlib

/-!
Critical points of square-free words (Harju, RAIRO-ITA 2022, Problem 2).
A word of length `n` is modelled as `w : ℕ → α`; only the values `w 0, …, w (n-1)` matter.
-/

namespace Crit

variable {α : Type*} (w : ℕ → α) (n : ℕ)

/-- `k` is a local period of `w` at position `p` (Harju's "length of a repetition word"). -/
def LP (p k : ℕ) : Prop := 0 < k ∧ ∀ i, i < p → p ≤ i + k → i + k < n → w i = w (i + k)

/-- `k` is a period of `w`. -/
def Per (k : ℕ) : Prop := 0 < k ∧ ∀ i, i + k < n → w i = w (i + k)

/-- `w` contains no square `xx` with `x` nonempty. -/
def SquareFree : Prop := ∀ i k, 0 < k → i + 2 * k ≤ n → ¬ ∀ t, t < k → w (i + t) = w (i + k + t)

lemma LP_big (p : ℕ) : LP w n p (n + 1) := ⟨by omega, fun i _ _ h => by omega⟩
lemma Per_big : Per w n (n + 1) := ⟨by omega, fun i h => by omega⟩

open Classical in
/-- minimal local period `∂(w,p)` -/
noncomputable def lp (p : ℕ) : ℕ := Nat.find ⟨n + 1, LP_big w n p⟩

open Classical in
/-- minimal period `∂(w)` -/
noncomputable def per : ℕ := Nat.find ⟨n + 1, Per_big w n⟩

/-- `p` is critical when `∂(w,p) = ∂(w)`. -/
def Critical (p : ℕ) : Prop := lp w n p = per w n

open Classical in
/-- number of critical points among the positions `1, …, n-1` -/
noncomputable def eta : ℕ := ((Finset.Ioo 0 n).filter (fun p => Critical w n p)).card

variable {w n}

lemma lp_spec (p : ℕ) : LP w n p (lp w n p) := by
  classical
  unfold lp; exact Nat.find_spec ⟨n + 1, LP_big w n p⟩

lemma lp_min {p k : ℕ} (h : LP w n p k) : lp w n p ≤ k := by
  classical
  unfold lp; exact Nat.find_min' _ h

lemma per_spec : Per w n (per w n) := by
  classical
  unfold per; exact Nat.find_spec ⟨n + 1, Per_big w n⟩

lemma per_min {k : ℕ} (h : Per w n k) : per w n ≤ k := by
  classical
  unfold per; exact Nat.find_min' _ h

lemma LP_of_Per {k : ℕ} (p : ℕ) (h : Per w n k) : LP w n p k :=
  ⟨h.1, fun i _ _ h3 => h.2 i h3⟩

lemma lp_le_per (p : ℕ) : lp w n p ≤ per w n := lp_min (LP_of_Per p per_spec)

lemma lp_lt_per {p : ℕ} (hp : ¬ Critical w n p) : lp w n p < per w n :=
  lt_of_le_of_ne (lp_le_per p) hp

/-- both overflows: the local period is a global period (Harju, Lemma 4). -/
lemma Per_of_overflows {p k : ℕ} (h : LP w n p k) (h1 : p < k) (h2 : n < p + k) : Per w n k :=
  ⟨h.1, fun i hi => h.2 i (by omega) (by omega) hi⟩

/-- in a square-free word a local period overflows on some side (Harju, Theorem 5). -/
lemma overflow {p k : ℕ} (hsf : SquareFree w n) (h : LP w n p k) : p < k ∨ n < p + k := by
  by_contra hc
  push Not at hc
  apply hsf (p - k) k h.1 (by omega)
  intro t ht
  have := h.2 (p - k + t) (by omega) (by omega) (by omega)
  rw [this]; congr 1; omega

/-- left non-critical point: left overflow only. -/
lemma left_shape {p : ℕ} (hsf : SquareFree w n) (hp : ¬ Critical w n p) (h2 : 2 * p < n) :
    p < lp w n p ∧ p + lp w n p ≤ n := by
  have hs := lp_spec (w := w) (n := n) p
  have hlt := lp_lt_per hp
  rcases overflow hsf hs with h | h
  · refine ⟨h, ?_⟩
    by_contra hc
    have := per_min (Per_of_overflows hs h (by omega))
    omega
  · have : p < lp w n p := by omega
    have := per_min (Per_of_overflows hs this h)
    omega

/-- right non-critical point: right overflow only. -/
lemma right_shape {q : ℕ} (hsf : SquareFree w n) (hq : ¬ Critical w n q) (h2 : n < 2 * q) :
    n < q + lp w n q ∧ lp w n q ≤ q := by
  have hs := lp_spec (w := w) (n := n) q
  have hlt := lp_lt_per hq
  rcases overflow hsf hs with h | h
  · have h' : n < q + lp w n q := by omega
    have := per_min (Per_of_overflows hs h h')
    omega
  · refine ⟨h, ?_⟩
    by_contra hc
    have := per_min (Per_of_overflows hs (by omega) h)
    omega

/-- the middle position of an even-length square-free word is critical. -/
lemma mid_critical {x : ℕ} (hsf : SquareFree w n) (hx : 2 * x = n) : Critical w n x := by
  by_contra hc
  have hs := lp_spec (w := w) (n := n) x
  have hlt := lp_lt_per hc
  rcases overflow hsf hs with h | h
  · have := per_min (Per_of_overflows hs h (by omega)); omega
  · have := per_min (Per_of_overflows hs (by omega) h); omega

/-- The key lemma: the repetitions at a left and a right non-critical point never cross. -/
lemma no_cross {p q : ℕ} (hsf : SquareFree w n)
    (hp : ¬ Critical w n p) (hq : ¬ Critical w n q)
    (hL1 : p < lp w n p) (hL2 : p + lp w n p ≤ n)
    (hR1 : n < q + lp w n q) (hR2 : lp w n q ≤ q) :
    ¬ (q ≤ p + lp w n p ∧ q ≤ p + lp w n q) := by
  rintro ⟨c1, c2⟩
  set L := lp w n p with hLdef
  set R := lp w n q with hRdef
  have hLs : LP w n p L := lp_spec p
  have hRs : LP w n q R := lp_spec q
  have hLP := lp_lt_per hp
  have hRP := lp_lt_per hq
  rw [← hLdef] at hLP
  rw [← hRdef] at hRP
  -- (1) and (2)
  have e1 : ∀ i, i < p → w i = w (i + L) := fun i hi => hLs.2 i hi (by omega) (by omega)
  have e2 : ∀ i, q ≤ i + R → i + R < n → w i = w (i + R) :=
    fun i h1 h2 => hRs.2 i (by omega) h1 h2
  rcases lt_trichotomy L R with hlr | hlr | hlr
  · -- d = R - L, a smaller local period at q or a square
    have key : ∀ j, q ≤ j + (R - L) → j < q → j + (R - L) < n → w j = w (j + (R - L)) := by
      intro j h1 h2 h3
      have a := e1 (j - L) (by omega)
      have b := e2 (j - L) (by omega) (by omega)
      have ea : j - L + L = j := by omega
      have eb : j - L + R = j + (R - L) := by omega
      rw [ea] at a; rw [eb] at b
      rw [← a, b]
    by_cases hs : q + (R - L) ≤ n
    · apply hsf (q - (R - L)) (R - L) (by omega) (by omega)
      intro t ht
      have := key (q - (R - L) + t) (by omega) (by omega) (by omega)
      rw [this]; congr 1; omega
    · have : LP w n q (R - L) := ⟨by omega, fun i h1 h2 h3 => key i h2 h1 h3⟩
      have := lp_min this
      omega
  · -- equal local periods: a global period
    have : Per w n L := by
      refine ⟨hLs.1, fun i hi => ?_⟩
      by_cases h : i < p
      · exact e1 i h
      · rw [hlr] at hi ⊢; exact e2 i (by omega) hi
    have := per_min this
    omega
  · -- d = L - R, a smaller local period at p or a square
    have key : ∀ i, i < p → p ≤ i + (L - R) → w i = w (i + (L - R)) := by
      intro i h1 h2
      have a := e1 i h1
      have b := e2 (i + L - R) (by omega) (by omega)
      have eb : i + L - R + R = i + L := by omega
      have ec : i + L - R = i + (L - R) := by omega
      rw [eb, ec] at b
      rw [a, b]
    by_cases hs : L - R ≤ p
    · apply hsf (p - (L - R)) (L - R) (by omega) (by omega)
      intro t ht
      have := key (p - (L - R) + t) (by omega) (by omega)
      rw [this]; congr 1; omega
    · have : LP w n p (L - R) := ⟨by omega, fun i h1 h2 _ => key i h1 h2⟩
      have := lp_min this
      omega

/-- Distance between non-critical points on opposite sides of the middle. -/
lemma gap {p q : ℕ} (hsf : SquareFree w n) (hp : ¬ Critical w n p) (hq : ¬ Critical w n q)
    (hp2 : 2 * p < n) (hq2 : n < 2 * q) (hp0 : 0 < p) : n + 5 ≤ 4 * (q - p) := by
  obtain ⟨a1, a2⟩ := left_shape hsf hp hp2
  obtain ⟨b1, b2⟩ := right_shape hsf hq hq2
  have := no_cross hsf hp hq a1 a2 b1 b2
  omega

open Classical in
/-- **Main theorem.** Every square-free word of length `n ≥ 2` (over any alphabet)
has more than `n/4` critical points: `4 η(w) ≥ n + 1`. -/
theorem main (hsf : SquareFree w n) (hn : 2 ≤ n) : n + 1 ≤ 4 * eta w n := by
  classical
  -- p0: largest non-critical position left of the middle (0 if none)
  let Pp : ℕ → Prop := fun p => 0 < p ∧ 2 * p < n ∧ ¬ Critical w n p
  let p0 := Nat.findGreatest Pp n
  -- q0: smallest non-critical position right of the middle (n if none)
  have hex : ∃ q, (n < 2 * q ∧ q < n ∧ ¬ Critical w n q) ∨ q = n := ⟨n, Or.inr rfl⟩
  let q0 := Nat.find hex
  have hq0 : (n < 2 * q0 ∧ q0 < n ∧ ¬ Critical w n q0) ∨ q0 = n := Nat.find_spec hex
  have hq0le : q0 ≤ n := Nat.find_min' hex (Or.inr rfl)
  have hp0le : p0 ≤ n := Nat.findGreatest_le n
  -- every position strictly between p0 and q0 is critical
  have sub : Finset.Ioo p0 q0 ⊆ (Finset.Ioo 0 n).filter (fun p => Critical w n p) := by
    intro x hx
    rw [Finset.mem_Ioo] at hx
    rw [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_contra hc
    rcases lt_trichotomy (2 * x) n with h | h | h
    · have : x ≤ p0 := Nat.le_findGreatest (by omega) ⟨by omega, h, hc⟩
      omega
    · exact hc (mid_critical hsf h)
    · have : q0 ≤ x := Nat.find_min' hex (Or.inl ⟨h, by omega, hc⟩)
      omega
  have hcard := Finset.card_le_card sub
  rw [Nat.card_Ioo] at hcard
  have heta : q0 - p0 - 1 ≤ eta w n := by unfold eta; omega
  -- case analysis
  by_cases hP : p0 = 0
  · rcases hq0 with ⟨h1, h2, h3⟩ | h
    · obtain ⟨b1, b2⟩ := right_shape hsf h3 h1
      omega
    · omega
  · have hsp : Pp p0 := Nat.findGreatest_spec (P := Pp) (m := p0) (by omega) (by
      have := Nat.findGreatest_eq_iff.mp (rfl : Nat.findGreatest Pp n = p0)
      by_contra hne
      exact hP (Nat.findGreatest_eq_zero_iff.mpr (fun k hk1 hk2 => by
        exact fun hk => hne (by
          exact Nat.findGreatest_spec (P := Pp) hk2 hk))))
    obtain ⟨hp1, hp2, hp3⟩ := hsp
    rcases hq0 with ⟨h1, h2, h3⟩ | h
    · have := gap hsf hp3 h3 hp2 h1 hp1
      omega
    · obtain ⟨a1, a2⟩ := left_shape hsf hp3 hp2
      omega

/-- **Answer to Harju's Problem 2.** No square-free word `w` has `η(w) = |w|/4`. -/
theorem problem2 (hsf : SquareFree w n) (hn : 2 ≤ n) : 4 * eta w n ≠ n := by
  have := main hsf hn; omega

/-- Harju's Theorem 10 (`η(w) ≥ |w|/4`), as a corollary. -/
theorem harju_thm10 (hsf : SquareFree w n) (hn : 2 ≤ n) : n ≤ 4 * eta w n := by
  have := main hsf hn; omega

end Crit


namespace CritRep
variable {α : Type*} [Inhabited α]

/-- index form, as in Crit.LP, for a list -/
def LP (w : List α) (p k : ℕ) : Prop :=
  0 < k ∧ ∀ i, i < p → p ≤ i + k → i + k < w.length → w.getD i default = w.getD (i + k) default

/-- Harju's repetition word of length `k` at position `p`, for `w = x y`, `|x| = p`:
`u = x'x` or `x = x'u`, and `u = yy'` or `y = uy'`. -/
def Rep (w : List α) (p k : ℕ) : Prop :=
  0 < k ∧ ∃ u : List α, u.length = k ∧
    (∃ x', u = x' ++ w.take p ∨ w.take p = x' ++ u) ∧
    (∃ y', u = w.drop p ++ y' ∨ w.drop p = u ++ y')

lemma suffix_get {x u : List α} (h : ∃ x', u = x' ++ x ∨ x = x' ++ u) (i : ℕ)
    (hi : i < x.length) (hi2 : x.length ≤ i + u.length) :
    x.getD i default = u.getD (i + u.length - x.length) default := by
  obtain ⟨x', h | h⟩ := h
  · subst h
    simp only [List.length_append]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    congr 1; omega
  · subst h
    simp only [List.length_append] at *
    rw [List.getD_append_right _ _ _ _ (by omega)]
    congr 1; omega

lemma prefix_get {y u : List α} (h : ∃ y', u = y ++ y' ∨ y = u ++ y') (j : ℕ)
    (hj : j < y.length) (hj2 : j < u.length) :
    y.getD j default = u.getD j default := by
  obtain ⟨y', h | h⟩ := h
  · subst h; rw [List.getD_append _ _ _ _ hj]
  · subst h; rw [List.getD_append _ _ _ _ hj2]

theorem rep_iff (w : List α) (p k : ℕ) (hp : p ≤ w.length) : Rep w p k ↔ LP w p k := by
  constructor
  · rintro ⟨hk, u, hu, hx, hy⟩
    refine ⟨hk, fun i h1 h2 h3 => ?_⟩
    have ex : (w.take p).length = p := by simp; omega
    have ey : (w.drop p).length = w.length - p := by simp
    have a := suffix_get hx i (by omega) (by omega)
    have b := prefix_get hy (i + k - p) (by omega) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h1, ← List.getD_eq_getElem?_getD] at a
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD] at b
    rw [a, ex, hu]
    have e1 : p + (i + k - p) = i + k := by omega
    rw [e1] at b; rw [b]
  · rintro ⟨hk, hl⟩
    refine ⟨hk, ?_⟩
    let f : ℕ → α := fun j => if k ≤ p + j then w.getD (p + j - k) default else w.getD (p + j) default
    let u := (List.range k).map f
    have hu : u.length = k := by simp [u]
    have ug : ∀ j, j < k → u.getD j default = f j := by
      intro j hj; simp [u, List.getD_eq_getElem?_getD, hj]
    refine ⟨u, hu, ?_, ?_⟩
    · by_cases hpk : p ≤ k
      · refine ⟨u.take (k - p), Or.inl ?_⟩
        apply List.ext_getElem
        · simp [hu]; omega
        · intro j h1 h2
          have := ug j (by omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
          simp only [Option.getD_some] at this
          rw [this]
          by_cases hj : j < k - p
          · rw [List.getElem_append_left (by simp [hu]; omega)]
            simp only [List.getElem_take]
            have := ug j (by omega)
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
            simpa using this.symm
          · rw [List.getElem_append_right (by simp [hu]; omega)]
            simp only [List.length_take, hu, List.getElem_take]
            have hkj : k ≤ p + j := by omega
            simp only [f, if_pos hkj]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hu] at h1; omega)]
            simp only [Option.getD_some]
            congr 1; omega
      · refine ⟨(w.take p).take (p - k), Or.inr ?_⟩
        apply List.ext_getElem
        · simp [hu]; omega
        · intro j h1 h2
          simp only [List.length_take] at h1
          by_cases hj : j < p - k
          · rw [List.getElem_append_left (by simp; omega)]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_take, List.getElem_take]
            have e : j - min (p - k) (min p w.length) < k := by omega
            have := ug _ e
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
            simp only [Option.getD_some] at this
            rw [this]
            have hkj : k ≤ p + (j - min (p - k) (min p w.length)) := by omega
            simp only [f, if_pos hkj]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            simp only [Option.getD_some]
            congr 1; omega
    · by_cases hnk : w.length - p ≤ k
      · refine ⟨u.drop (w.length - p), Or.inl ?_⟩
        apply List.ext_getElem
        · simp [hu]; omega
        · intro j h1 h2
          have := ug j (by omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
          simp only [Option.getD_some] at this
          rw [this]
          by_cases hj : j < w.length - p
          · rw [List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_drop]
            simp only [f]
            split_ifs with hkj
            · have := hl (p + j - k) (by omega) (by omega) (by omega)
              rw [show p + j - k + k = p + j by omega] at this
              rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_drop, List.getElem_drop]
            have := ug (w.length - p + (j - (w.length - p))) (by omega)
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
            simp only [Option.getD_some] at this
            rw [this]; congr 1; omega
      · refine ⟨(w.drop p).drop k, Or.inr ?_⟩
        apply List.ext_getElem
        · simp [hu]; omega
        · intro j h1 h2
          by_cases hj : j < k
          · rw [List.getElem_append_left (by simp [hu]; omega)]
            have := ug j hj
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
            simp only [Option.getD_some] at this
            rw [this]
            simp only [List.getElem_drop, f]
            split_ifs with hkj
            · have := hl (p + j - k) (by omega) (by omega) (by simp at h1; omega)
              rw [show p + j - k + k = p + j by omega] at this
              rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h1; omega)]; rfl
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h1; omega)]; rfl
          · rw [List.getElem_append_right (by simp [hu]; omega)]
            simp only [List.getElem_drop, hu]
            congr 1; omega

end CritRep

namespace CritRep
variable {α : Type*} [Inhabited α]

/-- square-free in the usual list sense -/
def ListSquareFree (l : List α) : Prop := ∀ x : List α, x ≠ [] → ¬ (x ++ x) <:+: l

theorem squareFree_of_list {l : List α} (h : ListSquareFree l) :
    ∀ i k, 0 < k → i + 2 * k ≤ l.length →
      ¬ ∀ t, t < k → l.getD (i + t) default = l.getD (i + k + t) default := by
  intro i k hk hik hall
  have hx : (l.drop i).take k ++ (l.drop i).take k = (l.drop i).take (2 * k) := by
    apply List.ext_getElem
    · simp; omega
    · intro j h1 h2
      simp only [List.length_append, List.length_take, List.length_drop] at h1
      simp only [List.getElem_take, List.getElem_drop]
      by_cases a : j < k
      · rw [List.getElem_append_left (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop]
        have e := hall (j - min k (l.length - i)) (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at e
        simp only [Option.getD_some] at e
        rw [e]; congr 1; omega
  apply h ((l.drop i).take k) (by
    intro he; have := congrArg List.length he; simp at this; omega)
  refine ⟨l.take i, (l.drop i).drop (2 * k), ?_⟩
  rw [hx, List.append_assoc, List.take_append_drop, List.take_append_drop]

end CritRep

namespace CritRep
variable {α : Type*} [Inhabited α]

/-- The index-form local periods used in `Crit` are exactly Harju's repetition-word lengths. -/
theorem crit_LP_iff_rep (l : List α) (p k : ℕ) (hp : p ≤ l.length) :
    Crit.LP (fun i => l.getD i default) l.length p k ↔ Rep l p k :=
  (rep_iff l p k hp).symm

/-- Main theorem for lists: a square-free word `l` of length `n ≥ 2` has `4 η(l) ≥ n + 1`. -/
theorem main_list (l : List α) (hsf : ListSquareFree l) (hn : 2 ≤ l.length) :
    l.length + 1 ≤ 4 * Crit.eta (fun i => l.getD i default) l.length :=
  Crit.main (fun i k hk hik => squareFree_of_list hsf i k hk hik) hn

/-- Harju's Problem 2, list form: no square-free word has exactly `|l|/4` critical points. -/
theorem problem2_list (l : List α) (hsf : ListSquareFree l) (hn : 2 ≤ l.length) :
    4 * Crit.eta (fun i => l.getD i default) l.length ≠ l.length := by
  have := main_list l hsf hn; omega

end CritRep

#print axioms Crit.main
#print axioms Crit.problem2
#print axioms CritRep.main_list
#print axioms CritRep.problem2_list
#print axioms CritRep.crit_LP_iff_rep
