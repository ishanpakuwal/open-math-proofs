import Mathlib

/-!
# Hamiltonian whirlpool permutations (Knuth, *Whirlpool permutations*, problem (a))

A Hamiltonian whirlpool of size `m × n` is a bijection `f : Fin (m*n) ≃ Fin m × Fin n`
(time ↦ cell; Knuth's matrix is `f.symm`, the label of a cell) such that consecutive
times are grid-adjacent cells and every 2×2 block of adjacent cells is a vortex.
-/

namespace Whirl

variable {m n : ℕ}

/-- grid adjacency -/
def Adj (x y : Fin m × Fin n) : Prop :=
  (x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val)) ∨
  (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val))

/-- `a b c d` read around a 2×2 block (top-left, top-right, bottom-right, bottom-left)
increase clockwise or counterclockwise from the smallest. -/
def Vortex (a b c d : ℕ) : Prop :=
  (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨ (c < d ∧ d < a ∧ a < b) ∨
  (d < a ∧ a < b ∧ b < c) ∨
  (a < d ∧ d < c ∧ c < b) ∨ (d < c ∧ c < b ∧ b < a) ∨ (c < b ∧ b < a ∧ a < d) ∨
  (b < a ∧ a < d ∧ d < c)

instance (a b c d : ℕ) : Decidable (Vortex a b c d) := by unfold Vortex; infer_instance

/-- The Hamiltonian whirlpool property of a time-ordering `f`. -/
structure IsHW (f : Fin (m * n) ≃ Fin m × Fin n) : Prop where
  step : ∀ (t : ℕ) (h : t + 1 < m * n), Adj (f ⟨t, by omega⟩) (f ⟨t + 1, h⟩)
  vort : ∀ (i : ℕ) (j : ℕ) (hi : i + 1 < m) (hj : j + 1 < n),
    Vortex (f.symm (⟨i, by omega⟩, ⟨j, by omega⟩)).val
           (f.symm (⟨i, by omega⟩, ⟨j + 1, hj⟩)).val
           (f.symm (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)).val
           (f.symm (⟨i + 1, hi⟩, ⟨j, by omega⟩)).val

/-- Direction of a step, seen from a column: same column, to the left, to the right. -/
inductive Dir | E | Lft | Rgt
  deriving DecidableEq, Repr

instance : Fintype Dir := ⟨{.E, .Lft, .Rgt}, by intro x; cases x <;> simp⟩

/-- direction of cell `y` relative to column `j` -/
def dirOf (j : Fin n) (y : Fin m × Fin n) : Dir :=
  if y.2 = j then .E else if y.2 < j then .Lft else .Rgt

/-- rank of row `r` among the visits of column `j` (number of earlier visits of column `j`) -/
def rk (f : Fin (m * n) ≃ Fin m × Fin n) (j : Fin n) (r : Fin m) : ℕ :=
  (Finset.univ.filter (fun t : Fin (m * n) => t < f.symm (r, j) ∧ (f t).2 = j)).card

/-- direction of the step leaving cell `x` (E if the path ends at `x`) -/
def succT (f : Fin (m * n) ≃ Fin m × Fin n) (x : Fin m × Fin n) : Dir :=
  if h : (f.symm x).val + 1 < m * n then dirOf x.2 (f ⟨(f.symm x).val + 1, h⟩) else .E

/-- where the path starts, seen from column `j` -/
def startT (f : Fin (m * n) ≃ Fin m × Fin n) (j : Fin n) : Dir :=
  if h : 0 < m * n then dirOf j (f ⟨0, h⟩) else .E

/-- the column profile (letter) of column `j` -/
def letter (f : Fin (m * n) ≃ Fin m × Fin n) (j : Fin n) :
    (Fin m → ℕ) × (Fin m → Dir) × Dir :=
  (fun r => rk f j r, fun r => succT f (r, j), startT f j)

/-! ## The profiles determine the path -/

lemma rk_lt_of_lt (f : Fin (m * n) ≃ Fin m × Fin n) (j : Fin n) (r₁ r₂ : Fin m)
    (h : f.symm (r₁, j) < f.symm (r₂, j)) : rk f j r₁ < rk f j r₂ := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨lt_trans ht.1 h, ht.2⟩
  · intro hsub
    have : f.symm (r₁, j) ∈ Finset.univ.filter
        (fun t : Fin (m * n) => t < f.symm (r₂, j) ∧ (f t).2 = j) := by
      simp [h]
    have := hsub this
    simp at this

lemma rk_inj (f : Fin (m * n) ≃ Fin m × Fin n) (j : Fin n) {r₁ r₂ : Fin m}
    (h : rk f j r₁ = rk f j r₂) : r₁ = r₂ := by
  by_contra hne
  have hne' : f.symm (r₁, j) ≠ f.symm (r₂, j) := by
    intro h'
    have := f.symm.injective h'
    exact hne (congrArg Prod.fst this)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · have := rk_lt_of_lt f j r₁ r₂ hlt; omega
  · have := rk_lt_of_lt f j r₂ r₁ hlt; omega

lemma rk_first (f : Fin (m * n) ≃ Fin m × Fin n) (h0 : 0 < m * n) :
    rk f (f ⟨0, h0⟩).2 (f ⟨0, h0⟩).1 = 0 := by
  unfold rk
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ ht
  have : f.symm ((f ⟨0, h0⟩).1, (f ⟨0, h0⟩).2) = ⟨0, h0⟩ := by simp
  rw [this] at ht
  exact absurd ht.1 (by simp [Fin.lt_def])

lemma rk_next (f : Fin (m * n) ≃ Fin m × Fin n) (t : ℕ) (h : t + 1 < m * n)
    (hc : (f ⟨t + 1, h⟩).2 = (f ⟨t, by omega⟩).2) :
    rk f (f ⟨t, by omega⟩).2 (f ⟨t + 1, h⟩).1 = rk f (f ⟨t, by omega⟩).2 (f ⟨t, by omega⟩).1 + 1 := by
  unfold rk
  have e1 : f.symm ((f ⟨t + 1, h⟩).1, (f ⟨t, by omega⟩).2) = ⟨t + 1, h⟩ := by
    rw [← hc]; simp
  have e2 : f.symm ((f ⟨t, by omega⟩).1, (f ⟨t, by omega⟩).2) = ⟨t, by omega⟩ := by simp
  rw [e1, e2]
  have hs : (Finset.univ.filter (fun s : Fin (m * n) => s < ⟨t + 1, h⟩ ∧ (f s).2 = (f ⟨t, by omega⟩).2))
      = insert ⟨t, by omega⟩ (Finset.univ.filter (fun s : Fin (m * n) => s < ⟨t, by omega⟩ ∧
          (f s).2 = (f ⟨t, by omega⟩).2)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hst : s.val = t
      · left; exact hst
      · right; exact ⟨by omega, h2⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · refine ⟨by omega, ?_⟩
        have : s = ⟨t, by omega⟩ := Fin.ext h1
        rw [this]
      · exact ⟨by omega, h2⟩
  rw [hs, Finset.card_insert_of_notMem]
  simp [Fin.lt_def]

/-- adjacency to a cell in a strictly smaller column forces the left neighbour -/
lemma adj_left {x y : Fin m × Fin n} (h : Adj x y) (hl : y.2 < x.2) :
    y.1 = x.1 ∧ y.2.val + 1 = x.2.val := by
  unfold Adj at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2 | h2⟩
  · exact absurd hl (by rw [h1]; exact lt_irrefl _)
  · exact absurd hl (by rw [Fin.lt_def]; omega)
  · exact ⟨h1.symm, h2⟩

lemma adj_right {x y : Fin m × Fin n} (h : Adj x y) (hl : x.2 < y.2) :
    y.1 = x.1 ∧ x.2.val + 1 = y.2.val := by
  unfold Adj at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2 | h2⟩
  · exact absurd hl (by rw [h1]; exact lt_irrefl _)
  · exact ⟨h1.symm, h2⟩
  · exact absurd hl (by rw [Fin.lt_def]; omega)

lemma succT_eq (f : Fin (m * n) ≃ Fin m × Fin n) (t : ℕ) (h : t + 1 < m * n) :
    succT f (f ⟨t, by omega⟩) = dirOf (f ⟨t, by omega⟩).2 (f ⟨t + 1, h⟩) := by
  unfold succT
  simp only [Equiv.symm_apply_apply]
  rw [dif_pos h]

/-- **Injectivity.** A Hamiltonian whirlpool (indeed any Hamiltonian path) is determined
by its column profiles. -/
theorem eq_of_letter_eq (f g : Fin (m * n) ≃ Fin m × Fin n) (hf : IsHW f) (hg : IsHW g)
    (hl : ∀ j, letter f j = letter g j) : f = g := by
  have hrk : ∀ j r, rk f j r = rk g j r := fun j r => by
    have := congrArg (fun p => p.1 r) (hl j); simpa [letter] using this
  have hsu : ∀ x, succT f x = succT g x := fun x => by
    have := congrArg (fun p => p.2.1 x.1) (hl x.2); simpa [letter] using this
  have hst : ∀ j, startT f j = startT g j := fun j => by
    have := congrArg (fun p => p.2.2) (hl j); simpa [letter] using this
  have key : ∀ t (ht : t < m * n), f ⟨t, ht⟩ = g ⟨t, ht⟩ := by
    intro t
    induction t with
    | zero =>
      intro h0
      set x := f ⟨0, h0⟩ with hx
      have h1 : startT g x.2 = .E := by
        rw [← hst]; unfold startT dirOf; simp [h0, hx]
      have hcol : (g ⟨0, h0⟩).2 = x.2 := by
        unfold startT dirOf at h1; rw [dif_pos h0] at h1
        split_ifs at h1 with h2 <;> simp_all
      have r1 : rk g x.2 (g ⟨0, h0⟩).1 = 0 := by
        have := rk_first g h0; rw [hcol] at this; exact this
      have r2 : rk g x.2 x.1 = 0 := by rw [← hrk]; exact rk_first f h0
      have := rk_inj g x.2 (r1.trans r2.symm)
      exact Prod.ext this.symm hcol.symm
    | succ t ih =>
      intro h1
      have ih' := ih (by omega)
      set x := f ⟨t, by omega⟩ with hx
      have hsf := succT_eq f t h1
      have hsg := succT_eq g t h1
      rw [← ih'] at hsg
      have hd : dirOf x.2 (f ⟨t + 1, h1⟩) = dirOf x.2 (g ⟨t + 1, h1⟩) := by
        rw [← hsf, ← hsg, hsu]
      have af := hf.step t h1
      have ag := hg.step t h1
      rw [← ih'] at ag
      unfold dirOf at hd
      by_cases c1 : (f ⟨t + 1, h1⟩).2 = x.2
      · -- same column: use ranks
        have c2 : (g ⟨t + 1, h1⟩).2 = x.2 := by
          rw [if_pos c1] at hd; split_ifs at hd with h3; exact h3
        have r1 := rk_next f t h1 c1
        have r2 := rk_next g t h1 (by rw [c2, ← ih'])
        rw [← ih'] at r2
        rw [← hrk, ← hrk] at r2
        have := rk_inj f x.2 (r1.trans r2.symm)
        exact Prod.ext this (c1.trans c2.symm)
      · by_cases c3 : (f ⟨t + 1, h1⟩).2 < x.2
        · have c4 : (g ⟨t + 1, h1⟩).2 < x.2 := by
            rw [if_neg c1, if_pos c3] at hd
            split_ifs at hd with h5 h6 <;> first | exact h6 | simp_all
          obtain ⟨a1, a2⟩ := adj_left af c3
          obtain ⟨b1, b2⟩ := adj_left ag c4
          rw [hx] at b1 b2
          exact Prod.ext (a1.trans b1.symm) (Fin.ext (by omega))
        · have c5 : x.2 < (f ⟨t + 1, h1⟩).2 := by
            rcases lt_trichotomy (f ⟨t + 1, h1⟩).2 x.2 with h | h | h
            · exact absurd h c3
            · exact absurd h c1
            · exact h
          have c6 : x.2 < (g ⟨t + 1, h1⟩).2 := by
            rw [if_neg c1, if_neg c3] at hd
            split_ifs at hd with h5 h6
            · rcases lt_trichotomy (g ⟨t + 1, h1⟩).2 x.2 with h | h | h
              · exact absurd h h6
              · exact absurd h h5
              · exact h
          obtain ⟨a1, a2⟩ := adj_right af c5
          obtain ⟨b1, b2⟩ := adj_right ag c6
          rw [hx] at b1 b2
          exact Prod.ext (a1.trans b1.symm) (Fin.ext (by omega))
  apply Equiv.ext
  intro t
  exact key t.val t.isLt

end Whirl

namespace Whirl

/-- number of times `s < t` satisfying `Q` -/
def cnt (Q : ℕ → Prop) [DecidablePred Q] (t : ℕ) : ℕ := ((Finset.range t).filter Q).card

variable (Q : ℕ → Prop) [DecidablePred Q]

lemma cnt_zero : cnt Q 0 = 0 := by simp [cnt]

lemma cnt_succ (t : ℕ) : cnt Q (t + 1) = cnt Q t + if Q t then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

lemma cnt_succ_pos {t : ℕ} (h : Q t) : cnt Q (t + 1) = cnt Q t + 1 := by
  rw [cnt_succ]; simp [h]

lemma cnt_succ_neg {t : ℕ} (h : ¬ Q t) : cnt Q (t + 1) = cnt Q t := by
  rw [cnt_succ]; simp [h]

lemma cnt_mono {s t : ℕ} (h : s ≤ t) : cnt Q s ≤ cnt Q t := by
  unfold cnt
  apply Finset.card_le_card
  intro x; simp only [Finset.mem_filter, Finset.mem_range]; exact fun ⟨a, b⟩ => ⟨by omega, b⟩

lemma cnt_lt_of {s t : ℕ} (h : s < t) (hq : Q s) : cnt Q s < cnt Q t := by
  calc cnt Q s < cnt Q (s + 1) := by rw [cnt_succ_pos Q hq]; omega
    _ ≤ cnt Q t := cnt_mono Q h

lemma cnt_le (t : ℕ) : cnt Q t ≤ t := by
  unfold cnt
  calc _ ≤ (Finset.range t).card := Finset.card_filter_le _ _
    _ = t := Finset.card_range t

lemma cnt_attain (t : ℕ) : ∀ p, p < cnt Q t → ∃ s, s < t ∧ Q s ∧ cnt Q s = p := by
  induction t with
  | zero => intro p hp; simp [cnt_zero] at hp
  | succ t ih =>
    intro p hp
    by_cases hq : Q t
    · rw [cnt_succ_pos Q hq] at hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h | h
      · obtain ⟨s, h1, h2, h3⟩ := ih p h; exact ⟨s, by omega, h2, h3⟩
      · exact ⟨t, by omega, hq, h.symm⟩
    · rw [cnt_succ_neg Q hq] at hp
      obtain ⟨s, h1, h2, h3⟩ := ih p hp; exact ⟨s, by omega, h2, h3⟩

lemma cnt_last (t : ℕ) (h : 0 < cnt Q t) :
    ∃ τ, τ < t ∧ Q τ ∧ cnt Q τ + 1 = cnt Q t ∧ ∀ s, τ < s → s < t → ¬ Q s := by
  induction t with
  | zero => simp [cnt_zero] at h
  | succ t ih =>
    by_cases hq : Q t
    · exact ⟨t, by omega, hq, (cnt_succ_pos Q hq).symm, fun s h1 h2 => by omega⟩
    · rw [cnt_succ_neg Q hq] at h ⊢
      obtain ⟨τ, h1, h2, h3, h4⟩ := ih h
      refine ⟨τ, by omega, h2, h3, fun s hs1 hs2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs2 with h5 | h5
      · exact h4 s hs1 h5
      · rw [h5]; exact hq

lemma cnt_congr {Q' : ℕ → Prop} [DecidablePred Q'] (t : ℕ) (h : ∀ s, s < t → (Q s ↔ Q' s)) :
    cnt Q t = cnt Q' t := by
  unfold cnt
  congr 1
  ext s; simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, (h s a).1 b⟩
  · rintro ⟨a, b⟩; exact ⟨a, (h s a).2 b⟩

/-- discrete intermediate value: a sequence moving by at most one cannot jump over `c` -/
lemma ivt (a : ℕ → ℕ) (t₀ t : ℕ) (hstep : ∀ s, t₀ ≤ s → s < t → a (s + 1) ≤ a s + 1 ∧ a s ≤ a (s + 1) + 1)
    (c : ℕ) (h0 : a t₀ ≤ c) (h1 : c ≤ a t) (ht : t₀ ≤ t) : ∃ s, t₀ ≤ s ∧ s ≤ t ∧ a s = c := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨t₀, le_refl _, le_refl _, by omega⟩
  | succ t ht ih =>
    by_cases hc : c ≤ a t
    · obtain ⟨s, h2, h3, h4⟩ := ih (fun s hs1 hs2 => hstep s hs1 (by omega)) hc
      exact ⟨s, h2, by omega, h4⟩
    · have := hstep t ht (by omega)
      exact ⟨t + 1, by omega, le_refl _, by omega⟩

lemma ivt' (a : ℕ → ℕ) (t₀ t : ℕ) (hstep : ∀ s, t₀ ≤ s → s < t → a (s + 1) ≤ a s + 1 ∧ a s ≤ a (s + 1) + 1)
    (c : ℕ) (h0 : c ≤ a t₀) (h1 : a t ≤ c) (ht : t₀ ≤ t) : ∃ s, t₀ ≤ s ∧ s ≤ t ∧ a s = c := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨t₀, le_refl _, le_refl _, by omega⟩
  | succ t ht ih =>
    by_cases hc : a t ≤ c
    · obtain ⟨s, h2, h3, h4⟩ := ih (fun s hs1 hs2 => hstep s hs1 (by omega)) hc
      exact ⟨s, h2, by omega, h4⟩
    · have := hstep t ht (by omega)
      exact ⟨t + 1, by omega, le_refl _, by omega⟩

end Whirl

namespace Whirl

/-! ## Surjectivity: building the path from compatible column profiles

Everything here is in `ℕ` coordinates: a cell is `(row, column)`. -/

structure Data where
  rk : ℕ → ℕ → ℕ          -- column, row ↦ rank of the visit in that column
  row : ℕ → ℕ → ℕ         -- column, rank ↦ row
  gap : ℕ → ℕ → Dir       -- column, row ↦ direction of the step leaving that cell
  pos : ℕ → Bool → ℕ → ℕ  -- pair c (columns c, c+1), side, row ↦ position in the pair order
  side : ℕ → ℕ → Bool     -- pair, position ↦ side
  prow : ℕ → ℕ → ℕ        -- pair, position ↦ row
  c0 : ℕ                  -- start column

def colOf (c : ℕ) (b : Bool) : ℕ := if b then c + 1 else c

structure Good (m n : ℕ) (D : Data) : Prop where
  hm : 0 < m
  hc0 : D.c0 < n
  rk_lt : ∀ c r, c < n → r < m → D.rk c r < m
  row_lt : ∀ c k, c < n → k < m → D.row c k < m
  row_rk : ∀ c r, c < n → r < m → D.row c (D.rk c r) = r
  rk_row : ∀ c k, c < n → k < m → D.rk c (D.row c k) = k
  pos_lt : ∀ c b r, c + 1 < n → r < m → D.pos c b r < 2 * m
  side_pos : ∀ c b r, c + 1 < n → r < m → D.side c (D.pos c b r) = b
  prow_pos : ∀ c b r, c + 1 < n → r < m → D.prow c (D.pos c b r) = r
  prow_lt : ∀ c p, c + 1 < n → p < 2 * m → D.prow c p < m
  pos_side : ∀ c p, c + 1 < n → p < 2 * m → D.pos c (D.side c p) (D.prow c p) = p
  mono : ∀ c b r₁ r₂, c + 1 < n → r₁ < m → r₂ < m →
    D.rk (colOf c b) r₁ < D.rk (colOf c b) r₂ → D.pos c b r₁ < D.pos c b r₂
  c01 : ∀ c p, c + 1 < n → p + 1 < 2 * m → D.side c p = false → D.side c (p + 1) = true →
    D.gap c (D.prow c p) = .Rgt ∧ D.prow c (p + 1) = D.prow c p
  c10 : ∀ c p, c + 1 < n → p + 1 < 2 * m → D.side c p = true → D.side c (p + 1) = false →
    D.gap (c + 1) (D.prow c p) = .Lft ∧ D.prow c (p + 1) = D.prow c p
  c00 : ∀ c p, c + 1 < n → p + 1 < 2 * m → D.side c p = false → D.side c (p + 1) = false →
    D.gap c (D.prow c p) ≠ .Rgt
  c11 : ∀ c p, c + 1 < n → p + 1 < 2 * m → D.side c p = true → D.side c (p + 1) = true →
    D.gap (c + 1) (D.prow c p) ≠ .Lft
  trail0 : ∀ c, c + 1 < n → D.side c (2 * m - 1) = false → D.gap c (D.prow c (2 * m - 1)) ≠ .Rgt
  trail1 : ∀ c, c + 1 < n → D.side c (2 * m - 1) = true →
    D.gap (c + 1) (D.prow c (2 * m - 1)) ≠ .Lft
  lead0 : ∀ c, c + 1 < n → D.c0 ≤ c → D.side c 0 = false
  lead1 : ∀ c, c + 1 < n → c + 1 ≤ D.c0 → D.side c 0 = true
  bd0 : ∀ r, r < m → D.gap 0 r ≠ .Lft
  bdn : ∀ r, r < m → D.gap (n - 1) r ≠ .Rgt

def nxt (D : Data) (x : ℕ × ℕ) : ℕ × ℕ :=
  match D.gap x.2 x.1 with
  | .E => (D.row x.2 (D.rk x.2 x.1 + 1), x.2)
  | .Lft => (x.1, x.2 - 1)
  | .Rgt => (x.1, x.2 + 1)

def Path (D : Data) : ℕ → ℕ × ℕ
  | 0 => (D.row D.c0 0, D.c0)
  | t + 1 => nxt D (Path D t)

def Stop (m : ℕ) (D : Data) (x : ℕ × ℕ) : Prop := D.gap x.2 x.1 = .E ∧ D.rk x.2 x.1 + 1 = m

def sideOf (c : ℕ) (x : ℕ × ℕ) : Bool := decide (x.2 = c + 1)

def cntC (D : Data) (c t : ℕ) : ℕ := cnt (fun s => (Path D s).2 = c) t
def cntP (D : Data) (c t : ℕ) : ℕ := cnt (fun s => (Path D s).2 = c ∨ (Path D s).2 = c + 1) t

structure Inv (m n : ℕ) (D : Data) (t : ℕ) : Prop where
  grid : ∀ s ≤ t, (Path D s).1 < m ∧ (Path D s).2 < n
  b0 : ∀ s ≤ t, D.rk (Path D s).2 (Path D s).1 = cntC D (Path D s).2 s
  bp : ∀ s ≤ t, ∀ c, c + 1 < n → ((Path D s).2 = c ∨ (Path D s).2 = c + 1) →
        D.pos c (sideOf c (Path D s)) (Path D s).1 = cntP D c s
  ns : ∀ s < t, ¬ Stop m D (Path D s)

lemma colOf_lt {n c : ℕ} (b : Bool) (h : c + 1 < n) : colOf c b < n := by
  cases b <;> simp [colOf] <;> omega

lemma sideOf_colOf (c r : ℕ) (b : Bool) : sideOf c (r, colOf c b) = b := by
  cases b <;> simp [sideOf, colOf]

lemma colOf_sideOf {c : ℕ} {x : ℕ × ℕ} (h : x.2 = c ∨ x.2 = c + 1) : colOf c (sideOf c x) = x.2 := by
  unfold colOf sideOf
  rcases h with h | h <;> simp [h]

variable {m n : ℕ} {D : Data}

lemma Good.rk_inj (G : Good m n D) {c r₁ r₂ : ℕ} (hc : c < n) (h1 : r₁ < m) (h2 : r₂ < m)
    (h : D.rk c r₁ = D.rk c r₂) : r₁ = r₂ := by
  rw [← G.row_rk c r₁ hc h1, ← G.row_rk c r₂ hc h2, h]

lemma Good.pos_inj (G : Good m n D) {c r₁ r₂ : ℕ} {b₁ b₂ : Bool} (hc : c + 1 < n) (h1 : r₁ < m)
    (h2 : r₂ < m) (h : D.pos c b₁ r₁ = D.pos c b₂ r₂) : b₁ = b₂ ∧ r₁ = r₂ := by
  refine ⟨?_, ?_⟩
  · rw [← G.side_pos c b₁ r₁ hc h1, ← G.side_pos c b₂ r₂ hc h2, h]
  · rw [← G.prow_pos c b₁ r₁ hc h1, ← G.prow_pos c b₂ r₂ hc h2, h]

/-- position order within one side is rank order -/
lemma Good.rk_le_of_pos_le (G : Good m n D) {c r₁ r₂ : ℕ} {b : Bool} (hc : c + 1 < n) (h1 : r₁ < m)
    (h2 : r₂ < m) (h : D.pos c b r₁ ≤ D.pos c b r₂) : D.rk (colOf c b) r₁ ≤ D.rk (colOf c b) r₂ := by
  by_contra h'
  have := G.mono c b r₂ r₁ hc h2 h1 (by omega)
  omega

/-- the cell at position 0 of its side has rank 0 -/
lemma Good.pos_row0 (G : Good m n D) {c : ℕ} {b : Bool} (hc : c + 1 < n) (hs : D.side c 0 = b) :
    D.pos c b (D.row (colOf c b) 0) = 0 := by
  have hm := G.hm
  have hcol := colOf_lt b hc
  set q := D.prow c 0
  have hq : q < m := G.prow_lt c 0 hc (by omega)
  have hpq : D.pos c b q = 0 := by
    have := G.pos_side c 0 hc (by omega); rw [hs] at this; exact this
  have h0 : D.rk (colOf c b) q = 0 := by
    by_contra h
    have := G.mono c b (D.row (colOf c b) 0) q hc (G.row_lt _ 0 hcol hm) hq
      (by rw [G.rk_row _ 0 hcol hm]; omega)
    omega
  have : q = D.row (colOf c b) 0 := by
    rw [← G.row_rk _ q hcol hq, h0]
  rw [← this, hpq]

/-- vertical step inside a pair -/
lemma Good.vert (G : Good m n D) {c r r' : ℕ} {b : Bool} (hc : c + 1 < n) (hr : r < m) (hr' : r' < m)
    (hk : D.rk (colOf c b) r' = D.rk (colOf c b) r + 1) (hg : D.gap (colOf c b) r = .E) :
    D.pos c b r' = D.pos c b r + 1 := by
  have hcol := colOf_lt b hc
  set p := D.pos c b r
  have hlt : p < D.pos c b r' := G.mono c b r r' hc hr hr' (by omega)
  have hp1 : p + 1 < 2 * m := by have := G.pos_lt c b r' hc hr'; omega
  have hsp : D.side c p = b := G.side_pos c b r hc hr
  have hpr : D.prow c p = r := G.prow_pos c b r hc hr
  have hs1 : D.side c (p + 1) = b := by
    cases b
    · by_contra h
      have h' : D.side c (p + 1) = true := by simpa using h
      have := (G.c01 c p hc hp1 hsp h').1
      rw [hpr] at this; simp [colOf] at hg; rw [hg] at this; cases this
    · by_contra h
      have h' : D.side c (p + 1) = false := by simpa using h
      have := (G.c10 c p hc hp1 hsp h').1
      rw [hpr] at this; simp [colOf] at hg; rw [hg] at this; cases this
  set q := D.prow c (p + 1)
  have hq : q < m := G.prow_lt c (p + 1) hc hp1
  have hpq : D.pos c b q = p + 1 := by
    have := G.pos_side c (p + 1) hc hp1; rw [hs1] at this; exact this
  have e1 : D.rk (colOf c b) r < D.rk (colOf c b) q := by
    have := G.rk_le_of_pos_le hc hr hq (b := b) (show p ≤ D.pos c b q by omega)
    rcases Nat.lt_or_eq_of_le this with h | h
    · exact h
    · have := G.rk_inj hcol hr hq h; rw [← this] at hpq; exact absurd hpq (show p ≠ p + 1 by omega)
  have e2 : D.rk (colOf c b) q ≤ D.rk (colOf c b) r' := by
    by_contra h
    have := G.mono c b r' q hc hr' hq (by omega); omega
  have : q = r' := G.rk_inj hcol hq hr' (by omega)
  rw [← this, hpq]

/-- step to the left from the right column of a pair -/
lemma Good.hleft (G : Good m n D) {c r : ℕ} (hc : c + 1 < n) (hr : r < m)
    (hg : D.gap (c + 1) r = .Lft) : D.pos c false r = D.pos c true r + 1 := by
  set p := D.pos c true r
  have hsp : D.side c p = true := G.side_pos c true r hc hr
  have hpr : D.prow c p = r := G.prow_pos c true r hc hr
  have hplt : p < 2 * m := G.pos_lt c true r hc hr
  have hp1 : p + 1 < 2 * m := by
    by_contra h
    have hp : p = 2 * m - 1 := by omega
    have := G.trail1 c hc (by rw [← hp]; exact hsp)
    rw [← hp, hpr] at this; exact this hg
  have hs1 : D.side c (p + 1) = false := by
    by_contra h
    have h' : D.side c (p + 1) = true := by simpa using h
    have := G.c11 c p hc hp1 hsp h'
    rw [hpr] at this; exact this hg
  have := (G.c10 c p hc hp1 hsp hs1).2
  rw [hpr] at this
  have h2 := G.pos_side c (p + 1) hc hp1
  rw [hs1, this] at h2
  exact h2

lemma Good.hright (G : Good m n D) {c r : ℕ} (hc : c + 1 < n) (hr : r < m)
    (hg : D.gap c r = .Rgt) : D.pos c true r = D.pos c false r + 1 := by
  set p := D.pos c false r
  have hsp : D.side c p = false := G.side_pos c false r hc hr
  have hpr : D.prow c p = r := G.prow_pos c false r hc hr
  have hplt : p < 2 * m := G.pos_lt c false r hc hr
  have hp1 : p + 1 < 2 * m := by
    by_contra h
    have hp : p = 2 * m - 1 := by omega
    have := G.trail0 c hc (by rw [← hp]; exact hsp)
    rw [← hp, hpr] at this; exact this hg
  have hs1 : D.side c (p + 1) = true := by
    by_contra h
    have h' : D.side c (p + 1) = false := by simpa using h
    have := G.c00 c p hc hp1 hsp h'
    rw [hpr] at this; exact this hg
  have := (G.c01 c p hc hp1 hsp hs1).2
  rw [hpr] at this
  have h2 := G.pos_side c (p + 1) hc hp1
  rw [hs1, this] at h2
  exact h2

end Whirl

namespace Whirl

variable {m n : ℕ} {D : Data}

lemma path_succ (D : Data) (t : ℕ) : Path D (t + 1) = nxt D (Path D t) := rfl

lemma nxt_col (G : Good m n D) {x : ℕ × ℕ} (hx : x.1 < m ∧ x.2 < n) :
    (nxt D x).2 ≤ x.2 + 1 ∧ x.2 ≤ (nxt D x).2 + 1 := by
  unfold nxt
  cases D.gap x.2 x.1 <;> simp <;> omega

lemma nxt_grid (G : Good m n D) {x : ℕ × ℕ} (hx : x.1 < m ∧ x.2 < n) (hs : ¬ Stop m D x) :
    (nxt D x).1 < m ∧ (nxt D x).2 < n := by
  unfold nxt
  rcases x with ⟨r, c⟩
  simp only at hx ⊢
  cases hg : D.gap c r
  · simp only
    have := G.rk_lt c r hx.2 hx.1
    have h2 : D.rk c r + 1 < m := by
      by_contra h; exact hs ⟨hg, by simp only; omega⟩
    exact ⟨G.row_lt c _ hx.2 h2, hx.2⟩
  · simp only; exact ⟨hx.1, by omega⟩
  · simp only
    refine ⟨hx.1, ?_⟩
    by_contra h
    have : c = n - 1 := by omega
    rw [this] at hg; exact G.bdn r hx.1 hg

section Vis
variable (G : Good m n D) {t : ℕ} (I : Inv m n D t)
include G I

lemma colstep : ∀ s, 0 ≤ s → s < t →
    (Path D (s + 1)).2 ≤ (Path D s).2 + 1 ∧ (Path D s).2 ≤ (Path D (s + 1)).2 + 1 :=
  fun s _ hs => nxt_col G (I.grid s (by omega))

lemma colstep' (t₀ : ℕ) : ∀ s, t₀ ≤ s → s < t →
    (Path D (s + 1)).2 ≤ (Path D s).2 + 1 ∧ (Path D s).2 ≤ (Path D (s + 1)).2 + 1 :=
  fun s _ hs => nxt_col G (I.grid s (by omega))

lemma V1 {c r : ℕ} (hc : c < n) (hr : r < m) (h : D.rk c r < cntC D c (t + 1)) :
    ∃ s ≤ t, Path D s = (r, c) := by
  obtain ⟨s, hs, hq, hcnt⟩ := cnt_attain _ (t + 1) _ h
  have h1 := I.b0 s (by omega)
  have hg := I.grid s (by omega)
  rw [hq] at h1
  have : (Path D s).1 = r := G.rk_inj hc hg.1 hr (by rw [h1]; exact hcnt)
  exact ⟨s, by omega, Prod.ext this hq⟩

lemma V2 {s c : ℕ} (hs : s ≤ t) (hc : (Path D s).2 = c) :
    D.rk c (Path D s).1 < cntC D c (t + 1) := by
  have h1 := I.b0 s hs
  rw [hc] at h1
  rw [h1]
  exact cnt_lt_of _ (by omega) hc

lemma V3 {c r : ℕ} {b : Bool} (hc : c + 1 < n) (hr : r < m) (h : D.pos c b r < cntP D c (t + 1)) :
    ∃ s ≤ t, Path D s = (r, colOf c b) := by
  obtain ⟨s, hs, hq, hcnt⟩ := cnt_attain _ (t + 1) _ h
  have h1 := I.bp s (by omega) c hc hq
  have hg := I.grid s (by omega)
  unfold cntP at h1
  rw [hcnt] at h1
  obtain ⟨e1, e2⟩ := G.pos_inj hc hg.1 hr h1
  refine ⟨s, by omega, Prod.ext e2 ?_⟩
  rw [← e1, colOf_sideOf hq]

lemma V4 {s c : ℕ} (hs : s ≤ t) (hc : c + 1 < n) (hq : (Path D s).2 = c ∨ (Path D s).2 = c + 1) :
    D.pos c (sideOf c (Path D s)) (Path D s).1 < cntP D c (t + 1) := by
  rw [I.bp s hs c hc hq]
  exact cnt_lt_of _ (by omega) hq

lemma notvis_of_pos {c r : ℕ} {b : Bool} (hc : c + 1 < n)
    (h : cntP D c (t + 1) ≤ D.pos c b r) : ∀ s ≤ t, Path D s ≠ (r, colOf c b) := by
  intro s hs he
  have hq : (Path D s).2 = c ∨ (Path D s).2 = c + 1 := by
    rw [he]; cases b <;> simp [colOf]
  have := V4 G I hs hc hq
  simp only [he, sideOf_colOf] at this
  omega

lemma notvis_of_rk {c r : ℕ} (h : cntC D c (t + 1) ≤ D.rk c r) : ∀ s ≤ t, Path D s ≠ (r, c) := by
  intro s hs he
  have := V2 G I hs (c := c) (by rw [he])
  rw [he] at this
  simp at this; omega

/-- a cell placed right after the visited part of its pair order gets the next rank -/
lemma rank_of_pos {c r : ℕ} {b : Bool} (hc : c + 1 < n) (hr : r < m)
    (h : D.pos c b r = cntP D c (t + 1)) :
    D.rk (colOf c b) r = cntC D (colOf c b) (t + 1) := by
  have hcol := colOf_lt b hc
  have nv := notvis_of_pos G I hc (b := b) (r := r) (by omega)
  have h1 : cntC D (colOf c b) (t + 1) ≤ D.rk (colOf c b) r := by
    by_contra h'
    obtain ⟨s, hs, he⟩ := V1 G I hcol hr (by omega)
    exact nv s hs he
  by_contra h'
  set v := cntC D (colOf c b) (t + 1)
  have hv : v < m := by have := G.rk_lt _ r hcol hr; omega
  set u := D.row (colOf c b) v
  have hu : u < m := G.row_lt _ v hcol hv
  have hru : D.rk (colOf c b) u = v := G.rk_row _ v hcol hv
  have := G.mono c b u r hc hu hr (by omega)
  obtain ⟨s, hs, he⟩ := V3 G I hc hu (b := b) (by omega)
  have := V2 G I hs (c := colOf c b) (by rw [he])
  rw [he] at this; simp only at this
  omega

/-- the next cell of a side, in the pair order, is the cell of the next rank -/
lemma pos_of_rank {c r : ℕ} {b : Bool} (hc : c + 1 < n) (hr : r < m)
    (h : D.rk (colOf c b) r = cntC D (colOf c b) (t + 1))
    (hk : cntP D c (t + 1) < 2 * m) (hs : D.side c (cntP D c (t + 1)) = b) :
    D.pos c b r = cntP D c (t + 1) := by
  have hcol := colOf_lt b hc
  set k := cntP D c (t + 1)
  set q := D.prow c k
  have hq : q < m := G.prow_lt c k hc hk
  have hpq : D.pos c b q = k := by
    have := G.pos_side c k hc hk; rw [hs] at this; exact this
  have e1 : D.rk (colOf c b) r ≤ D.rk (colOf c b) q := by
    by_contra h'
    obtain ⟨s, hs', he⟩ := V1 G I hcol hq (by omega)
    exact notvis_of_pos G I hc (b := b) (r := q) (by omega) s hs' he
  have e2 : D.rk (colOf c b) q ≤ D.rk (colOf c b) r := by
    by_contra h'
    have := G.mono c b r q hc hr hq (by omega)
    obtain ⟨s, hs', he⟩ := V3 G I hc hr (b := b) (by omega)
    exact notvis_of_rk G I (c := colOf c b) (r := r) (by omega) s hs' he
  have : q = r := G.rk_inj hcol hq hr (by omega)
  rw [← this, hpq]

end Vis

end Whirl

namespace Whirl

variable {m n : ℕ} {D : Data}

lemma cntC_succ_pos {c t : ℕ} (h : (Path D t).2 = c) : cntC D c (t + 1) = cntC D c t + 1 :=
  cnt_succ_pos (fun s => (Path D s).2 = c) h

lemma cntP_succ_pos {c t : ℕ} (h : (Path D t).2 = c ∨ (Path D t).2 = c + 1) :
    cntP D c (t + 1) = cntP D c t + 1 :=
  cnt_succ_pos (fun s => (Path D s).2 = c ∨ (Path D s).2 = c + 1) h

section Step
variable (G : Good m n D) {t : ℕ} (I : Inv m n D t)
include G I

lemma same_side {e t₀ : ℕ} (ht : t₀ ≤ t)
    (hno : ∀ s, t₀ ≤ s → s ≤ t → ¬ ((Path D s).2 = e ∨ (Path D s).2 = e + 1)) :
    ((Path D t₀).2 ≤ e → (Path D t).2 ≤ e) ∧ (e + 1 ≤ (Path D t₀).2 → e + 1 ≤ (Path D t).2) := by
  constructor
  · intro h0
    by_contra h1
    obtain ⟨s, h2, h3, h4⟩ := ivt (fun s => (Path D s).2) t₀ t (colstep' G I t₀) e h0 (by omega) ht
    exact hno s h2 h3 (Or.inl h4)
  · intro h0
    by_contra h1
    obtain ⟨s, h2, h3, h4⟩ := ivt' (fun s => (Path D s).2) t₀ t (colstep' G I t₀) (e + 1) h0 (by omega) ht
    exact hno s h2 h3 (Or.inr h4)

lemma nopair_of_zero {e : ℕ} (h : cntP D e (t + 1) = 0) :
    ∀ s, 0 ≤ s → s ≤ t → ¬ ((Path D s).2 = e ∨ (Path D s).2 = e + 1) := by
  intro s _ hs hq
  have := cnt_lt_of (fun s => (Path D s).2 = e ∨ (Path D s).2 = e + 1) (show s < t + 1 by omega) hq
  unfold cntP at h; omega

lemma last_visit {e : ℕ} (he : e + 1 < n) (hx : ¬ ((Path D t).2 = e ∨ (Path D t).2 = e + 1))
    (hk : 0 < cntP D e (t + 1)) :
    ∃ τ, τ < t ∧ ((Path D τ).2 = e ∨ (Path D τ).2 = e + 1) ∧
      D.pos e (sideOf e (Path D τ)) (Path D τ).1 + 1 = cntP D e (t + 1) ∧
      (∀ s, τ + 1 ≤ s → s ≤ t → ¬ ((Path D s).2 = e ∨ (Path D s).2 = e + 1)) ∧
      ¬ Stop m D (Path D τ) := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := cnt_last _ (t + 1) hk
  have hτ : τ ≠ t := by rintro rfl; exact hx h2
  refine ⟨τ, by omega, h2, ?_, fun s hs1 hs2 => h4 s (by omega) (by omega), I.ns τ (by omega)⟩
  rw [I.bp τ (by omega) e he h2]
  exact h3

/-- the new cell satisfies the invariant -/
lemma new_cell (hns : ¬ Stop m D (Path D t)) :
    D.rk (Path D (t + 1)).2 (Path D (t + 1)).1 = cntC D (Path D (t + 1)).2 (t + 1) ∧
    ∀ c, c + 1 < n → ((Path D (t + 1)).2 = c ∨ (Path D (t + 1)).2 = c + 1) →
      D.pos c (sideOf c (Path D (t + 1))) (Path D (t + 1)).1 = cntP D c (t + 1) := by
  have hm := G.hm
  obtain ⟨⟨r, c⟩, hxdef⟩ : ∃ x, Path D t = x := ⟨_, rfl⟩
  have hxg := I.grid t le_rfl
  rw [hxdef] at hxg
  simp only at hxg
  obtain ⟨hr, hc⟩ := hxg
  have hy : Path D (t + 1) = nxt D (r, c) := by rw [path_succ, hxdef]
  have hb0t := I.b0 t le_rfl
  rw [hxdef] at hb0t; simp only at hb0t
  rw [hxdef] at hns
  cases hg : D.gap c r with
  | E =>
    have hy' : Path D (t + 1) = (D.row c (D.rk c r + 1), c) := by rw [hy]; simp [nxt, hg]
    have hk : D.rk c r + 1 < m := by
      have := G.rk_lt c r hc hr
      by_contra h; exact hns ⟨hg, by simp only; omega⟩
    have hr' := G.row_lt c _ hc hk
    have hrk' := G.rk_row c _ hc hk
    rw [hy']
    simp only
    refine ⟨?_, ?_⟩
    · rw [hrk', hb0t]
      rw [cntC_succ_pos (show (Path D t).2 = c by rw [hxdef])]
    · intro c' hc' hq
      have hq' : (Path D t).2 = c' ∨ (Path D t).2 = c' + 1 := by rw [hxdef]; exact hq
      have h1 := I.bp t le_rfl c' hc' hq'
      rw [hxdef] at h1
      have hcs : colOf c' (sideOf c' (r, c)) = c := colOf_sideOf (x := (r, c)) hq
      have hv := G.vert (b := sideOf c' (r, c)) hc' hr hr' (by rw [hcs, hrk']) (by rw [hcs]; exact hg)
      show D.pos c' (sideOf c' (r, c)) _ = _
      rw [hv, h1]
      rw [cntP_succ_pos hq']
  | Lft =>
    have hc0 : c ≠ 0 := by rintro rfl; exact G.bd0 r hr hg
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    have hy' : Path D (t + 1) = (r, d) := by rw [hy]; simp [nxt, hg]
    have hd : d + 1 < n := hc
    have hqx : (Path D t).2 = d ∨ (Path D t).2 = d + 1 := by rw [hxdef]; right; rfl
    have h1 := I.bp t le_rfl d hd hqx
    rw [hxdef] at h1
    have hsx : sideOf d (r, d + 1) = true := by simp [sideOf]
    rw [hsx] at h1
    have hpy : D.pos d false r = cntP D d (t + 1) := by
      rw [G.hleft hd hr hg, h1]; rw [cntP_succ_pos hqx]
    have hb0 : D.rk d r = cntC D d (t + 1) := by
      have := rank_of_pos G I hd hr (b := false) hpy
      simpa [colOf] using this
    rw [hy']
    simp only
    refine ⟨hb0, ?_⟩
    intro c' hc' hq
    rcases hq with hq | hq
    · subst hq
      have : sideOf d (r, d) = false := by simp [sideOf]
      rw [this]; exact hpy
    · -- outside pair e = c', with d = e + 1
      obtain rfl : d = c' + 1 := hq
      set e := c' with he_def
      clear_value e
      have hs : sideOf e (r, e + 1) = true := by simp [sideOf]
      rw [hs]
      have hnv := notvis_of_rk G I (c := e + 1) (r := r) (by omega)
      have hk : cntP D e (t + 1) < 2 * m := by
        have h2 : cntP D e (t + 1) ≤ D.pos e true r := by
          by_contra h'
          obtain ⟨s, hs', he'⟩ := V3 G I hc' hr (b := true) (by omega)
          exact hnv s hs' (by simpa [colOf] using he')
        have := G.pos_lt e true r hc' hr; omega
      have hxn : ¬ ((Path D t).2 = e ∨ (Path D t).2 = e + 1) := by rw [hxdef]; dsimp only; omega
      have hside : D.side e (cntP D e (t + 1)) = true := by
        by_cases k0 : cntP D e (t + 1) = 0
        · rw [k0]
          apply G.lead1 e hc'
          by_contra hle
          have := (same_side G I (e := e) (Nat.zero_le t) (nopair_of_zero G I k0)).1
            (by show D.c0 ≤ e; omega)
          rw [hxdef] at this; simp only at this; omega
        · obtain ⟨τ, hτ, hqτ, hpτ, hno, hnsτ⟩ := last_visit G I hc' hxn (by omega)
          have hgτ := I.grid τ (by omega)
          have hss := same_side G I (e := e) (show τ + 1 ≤ t by omega) hno
          rw [hxdef] at hss; simp only at hss
          have hq1 := hno (τ + 1) le_rfl (by omega)
          rw [path_succ] at hq1 hss
          obtain ⟨⟨z1, z2⟩, hzdef⟩ : ∃ x, Path D τ = x := ⟨_, rfl⟩
          rw [hzdef] at hqτ hpτ hq1 hss hgτ hnsτ
          simp only at hqτ hgτ
          rcases hqτ with hz | hz
          · subst z2
            exfalso
            cases hgz : D.gap e z1 with
            | E => simp [nxt, hgz] at hq1
            | Rgt => simp [nxt, hgz] at hq1
            | Lft =>
              have := hss.1 (by simp [nxt, hgz])
              omega
          · subst hz
            have hgz : D.gap (e + 1) z1 = .Rgt := by
              cases hgz : D.gap (e + 1) z1 with
              | E => simp [nxt, hgz] at hq1
              | Lft => simp [nxt, hgz] at hq1
              | Rgt => rfl
            have hsz : sideOf e (z1, e + 1) = true := by simp [sideOf]
            rw [hsz] at hpτ
            dsimp only at hpτ
            generalize hkdef : cntP D e (t + 1) = k at *
            have hk1 : k - 1 = D.pos e true z1 := by omega
            have e1 : D.side e (k - 1) = true := by
              rw [hk1]; exact G.side_pos e true z1 hc' hgτ.1
            have e2 : D.prow e (k - 1) = z1 := by
              rw [hk1]; exact G.prow_pos e true z1 hc' hgτ.1
            by_contra hsk
            have hsk' : D.side e (k - 1 + 1) = false := by
              rw [show k - 1 + 1 = k by omega]; simpa using hsk
            have := (G.c10 e (k - 1) hc' (by omega) e1 hsk').1
            rw [e2, hgz] at this; cases this
      have := pos_of_rank G I hc' hr (b := true) (by simpa [colOf] using hb0) hk hside
      exact this
  | Rgt =>
    have hc1 : c + 1 < n := by
      by_contra h
      have : c = n - 1 := by omega
      rw [this] at hg; exact G.bdn r hr hg
    have hy' : Path D (t + 1) = (r, c + 1) := by rw [hy]; simp [nxt, hg]
    have hqx : (Path D t).2 = c ∨ (Path D t).2 = c + 1 := by rw [hxdef]; left; rfl
    have h1 := I.bp t le_rfl c hc1 hqx
    rw [hxdef] at h1
    have hsx : sideOf c (r, c) = false := by simp [sideOf]
    rw [hsx] at h1
    have hpy : D.pos c true r = cntP D c (t + 1) := by
      rw [G.hright hc1 hr hg, h1]; rw [cntP_succ_pos hqx]
    have hb0 : D.rk (c + 1) r = cntC D (c + 1) (t + 1) := by
      have := rank_of_pos G I hc1 hr (b := true) hpy
      simpa [colOf] using this
    rw [hy']
    simp only
    refine ⟨hb0, ?_⟩
    intro c' hc' hq
    rcases hq with hq | hq
    · -- outside pair e = c + 1
      obtain rfl : c' = c + 1 := hq.symm
      set e := c + 1 with he_def
      clear_value e
      have hs : sideOf e (r, e) = false := by simp [sideOf]
      rw [hs]
      have hnv := notvis_of_rk G I (c := e) (r := r) (by omega)
      have hk : cntP D e (t + 1) < 2 * m := by
        have h2 : cntP D e (t + 1) ≤ D.pos e false r := by
          by_contra h'
          obtain ⟨s, hs', he'⟩ := V3 G I hc' hr (b := false) (by omega)
          exact hnv s hs' (by simpa [colOf] using he')
        have := G.pos_lt e false r hc' hr; omega
      have hxn : ¬ ((Path D t).2 = e ∨ (Path D t).2 = e + 1) := by rw [hxdef]; dsimp only; omega
      have hside : D.side e (cntP D e (t + 1)) = false := by
        by_cases k0 : cntP D e (t + 1) = 0
        · rw [k0]
          apply G.lead0 e hc'
          by_contra hle
          have := (same_side G I (e := e) (Nat.zero_le t) (nopair_of_zero G I k0)).2
            (by show e + 1 ≤ D.c0; omega)
          rw [hxdef] at this; simp only at this; omega
        · obtain ⟨τ, hτ, hqτ, hpτ, hno, hnsτ⟩ := last_visit G I hc' hxn (by omega)
          have hgτ := I.grid τ (by omega)
          have hss := same_side G I (e := e) (show τ + 1 ≤ t by omega) hno
          rw [hxdef] at hss; simp only at hss
          have hq1 := hno (τ + 1) le_rfl (by omega)
          rw [path_succ] at hq1 hss
          obtain ⟨⟨z1, z2⟩, hzdef⟩ : ∃ x, Path D τ = x := ⟨_, rfl⟩
          rw [hzdef] at hqτ hpτ hq1 hss hgτ hnsτ
          simp only at hqτ hgτ
          rcases hqτ with hz | hz
          · subst z2
            have hgz : D.gap e z1 = .Lft := by
              cases hgz : D.gap e z1 with
              | E => simp [nxt, hgz] at hq1
              | Rgt => simp [nxt, hgz] at hq1
              | Lft => rfl
            have hsz : sideOf e (z1, e) = false := by simp [sideOf]
            rw [hsz] at hpτ
            dsimp only at hpτ
            generalize hkdef : cntP D e (t + 1) = k at *
            have hk1 : k - 1 = D.pos e false z1 := by omega
            have e1 : D.side e (k - 1) = false := by
              rw [hk1]; exact G.side_pos e false z1 hc' hgτ.1
            have e2 : D.prow e (k - 1) = z1 := by
              rw [hk1]; exact G.prow_pos e false z1 hc' hgτ.1
            by_contra hsk
            have hsk' : D.side e (k - 1 + 1) = true := by
              rw [show k - 1 + 1 = k by omega]; simpa using hsk
            have := (G.c01 e (k - 1) hc' (by omega) e1 hsk').1
            rw [e2, hgz] at this; cases this
          · subst hz
            exfalso
            cases hgz : D.gap (e + 1) z1 with
            | E => simp [nxt, hgz] at hq1
            | Lft => simp [nxt, hgz] at hq1
            | Rgt =>
              have := hss.2 (by simp [nxt, hgz])
              omega
      have := pos_of_rank G I hc' hr (b := false) (by simpa [colOf] using hb0) hk hside
      exact this
    · obtain rfl : c = c' := by omega
      have : sideOf c (r, c + 1) = true := by simp [sideOf]
      rw [this]; exact hpy

lemma step (hns : ¬ Stop m D (Path D t)) : Inv m n D (t + 1) := by
  obtain ⟨hb0, hbp⟩ := new_cell G I hns
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases Nat.lt_or_eq_of_le hs with h | h
    · exact I.grid s (by omega)
    · rw [h, path_succ]; exact nxt_grid G (I.grid t le_rfl) hns
  · intro s hs
    rcases Nat.lt_or_eq_of_le hs with h | h
    · exact I.b0 s (by omega)
    · rw [h]; exact hb0
  · intro s hs
    rcases Nat.lt_or_eq_of_le hs with h | h
    · exact I.bp s (by omega)
    · rw [h]; exact hbp
  · intro s hs
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with h | h
    · exact I.ns s h
    · rw [h]; exact hns

end Step

end Whirl

namespace Whirl

variable {m n : ℕ} {D : Data}

lemma inv_zero (G : Good m n D) : Inv m n D 0 := by
  have hm := G.hm
  have hc0 := G.hc0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain rfl : s = 0 := by omega
    exact ⟨G.row_lt _ 0 hc0 hm, hc0⟩
  · intro s hs
    obtain rfl : s = 0 := by omega
    show D.rk D.c0 (D.row D.c0 0) = cntC D D.c0 0
    rw [G.rk_row _ 0 hc0 hm]; simp [cntC, cnt_zero]
  · intro s hs c hc hq
    obtain rfl : s = 0 := by omega
    show D.pos c (sideOf c (D.row D.c0 0, D.c0)) (D.row D.c0 0) = cntP D c 0
    simp only [cntP, cnt_zero]
    change D.c0 = c ∨ D.c0 = c + 1 at hq
    rcases hq with hq | hq
    · have hs : sideOf c (D.row D.c0 0, D.c0) = false := by simp [sideOf, hq]
      rw [hs]
      have := G.pos_row0 hc (b := false) (G.lead0 c hc (by omega))
      simpa [colOf, hq] using this
    · have hs : sideOf c (D.row D.c0 0, D.c0) = true := by simp [sideOf, hq]
      rw [hs]
      have := G.pos_row0 hc (b := true) (G.lead1 c hc (by omega))
      simpa [colOf, hq] using this
  · intro s hs; omega

section Fin
variable (G : Good m n D) {t : ℕ} (I : Inv m n D t)
include G I

lemma inj_of_inv {s s' : ℕ} (hs : s < s') (hs' : s' ≤ t) : Path D s ≠ Path D s' := by
  intro h
  have h1 := I.b0 s (by omega)
  have h2 := I.b0 s' hs'
  rw [← h] at h2
  rw [h1] at h2
  have := cnt_lt_of (fun u => (Path D u).2 = (Path D s).2) hs (show (Path D s).2 = (Path D s).2 from rfl)
  unfold cntC at h2
  have e : cnt (fun u => (Path D u).2 = (Path D s).2) s' = cnt (fun u => (Path D u).2 = (Path D s).2) s := h2.symm
  omega

lemma card_le : t + 1 ≤ m * n := by
  have hsub : (Finset.range (t + 1)).image (Path D) ⊆ (Finset.range m) ×ˢ (Finset.range n) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have := I.grid s (by omega)
    simp [this.1, this.2]
  have hinj : Set.InjOn (Path D) (Finset.range (t + 1) : Set ℕ) := by
    intro s hs s' hs' h
    simp only [Finset.coe_range, Set.mem_Iio] at hs hs'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact inj_of_inv G I h' (by omega) h
    · exact inj_of_inv G I h' (by omega) h.symm
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product] at this
  simpa using this

/-- when the path stops, every cell has been visited -/
lemma all_visited (hst : Stop m D (Path D t)) :
    ∀ r c, r < m → c < n → ∃ s ≤ t, Path D s = (r, c) := by
  have hm := G.hm
  obtain ⟨⟨r0, c⟩, hxdef⟩ : ∃ x, Path D t = x := ⟨_, rfl⟩
  have hxg := I.grid t le_rfl
  rw [hxdef] at hxg hst
  dsimp only at hxg
  obtain ⟨hr0, hc⟩ := hxg
  have hgx : D.gap c r0 = .E := hst.1
  have hrkx : D.rk c r0 + 1 = m := hst.2
  have hb0t := I.b0 t le_rfl
  rw [hxdef] at hb0t; simp only at hb0t
  let Full : ℕ → Prop := fun d => ∀ r, r < m → ∃ s ≤ t, Path D s = (r, d)
  have fc : Full c := by
    intro r hr
    apply V1 G I hc hr
    rw [cntC_succ_pos (show (Path D t).2 = c by rw [hxdef])]
    have := G.rk_lt c r hc hr
    omega
  -- moving right
  have fr : ∀ d, c ≤ d → d + 1 < n → Full d → Full (d + 1) := by
    intro d hcd hd fd
    by_contra hnf
    simp only [Full, not_forall, not_exists, not_and] at hnf
    obtain ⟨r, hr, hnv⟩ := hnf
    obtain ⟨k, hkdef⟩ : ∃ k, cntP D d (t + 1) = k := ⟨_, rfl⟩
    have hk : k < 2 * m := by
      have h2 : k ≤ D.pos d true r := by
        by_contra h'
        obtain ⟨s, hs', he'⟩ := V3 G I hd hr (b := true) (by rw [hkdef]; omega)
        exact hnv s hs' (by simpa [colOf] using he')
      have := G.pos_lt d true r hd hr; omega
    have hk0 : 0 < k := by
      obtain ⟨s, hs, he⟩ := fd 0 hm
      have := V4 G I hs hd (c := d) (by rw [he]; left; rfl)
      omega
    obtain ⟨τ, h1, hqτ, h3, hno⟩ := cnt_last (fun s => (Path D s).2 = d ∨ (Path D s).2 = d + 1) (t + 1) (by unfold cntP at hkdef; omega)
    have hpτ := I.bp τ (by omega) d hd hqτ
    have hgτ := I.grid τ (by omega)
    obtain ⟨⟨z1, z2⟩, hzdef⟩ : ∃ x, Path D τ = x := ⟨_, rfl⟩
    have key : z2 = d ∧ D.gap d z1 ≠ .Rgt := by
      by_cases hτt : τ = t
      · subst hτt
        rw [hxdef] at hzdef
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzdef
        rw [hxdef] at hqτ; simp only at hqτ
        have : r0 = r0 := rfl
        refine ⟨by omega, ?_⟩
        have hcd' : c = d := by omega
        rw [← hcd', hgx]; simp
      · have hτ : τ < t := by omega
        have hnsτ := I.ns τ hτ
        have hnoQ : ∀ s, τ + 1 ≤ s → s ≤ t → ¬ ((Path D s).2 = d ∨ (Path D s).2 = d + 1) :=
          fun s hs1 hs2 => hno s (by omega) (by omega)
        have hss := same_side G I (e := d) (show τ + 1 ≤ t by omega) hnoQ
        have hqt := hnoQ t (by omega) le_rfl
        rw [hxdef] at hss hqt; simp only at hss hqt
        have hq1 := hnoQ (τ + 1) le_rfl (by omega)
        rw [path_succ, hzdef] at hq1 hss
        rw [hzdef] at hqτ hnsτ
        simp only at hqτ
        rcases hqτ with hz | hz
        · subst z2
          refine ⟨rfl, ?_⟩
          intro hgz
          simp [nxt, hgz] at hq1
        · subst z2
          exfalso
          cases hgz : D.gap (d + 1) z1 with
          | E => simp [nxt, hgz] at hq1
          | Lft => simp [nxt, hgz] at hq1
          | Rgt =>
            have := hss.2 (by simp [nxt, hgz])
            omega
    obtain ⟨hz2, hgz⟩ := key
    subst hz2
    rw [hzdef] at hpτ hgτ
    have hsz : sideOf z2 (z1, z2) = false := by simp [sideOf]
    rw [hsz] at hpτ
    dsimp only at hpτ hgτ
    have h3' : cntP D z2 τ + 1 = k := by rw [← hkdef]; exact h3
    have hk1 : k - 1 = D.pos z2 false z1 := by omega
    have e1 : D.side z2 (k - 1) = false := by rw [hk1]; exact G.side_pos _ false z1 hd hgτ.1
    have e2 : D.prow z2 (k - 1) = z1 := by rw [hk1]; exact G.prow_pos _ false z1 hd hgτ.1
    cases hsk : D.side z2 k with
    | true =>
      have hsk' : D.side z2 (k - 1 + 1) = true := by rw [show k - 1 + 1 = k by omega]; exact hsk
      have := (G.c01 z2 (k - 1) hd (by omega) e1 hsk').1
      rw [e2] at this; exact hgz this
    | false =>
      have hq := G.prow_lt z2 k hd hk
      have hpq : D.pos z2 false (D.prow z2 k) = k := by
        have := G.pos_side z2 k hd hk; rw [hsk] at this; exact this
      obtain ⟨s, hs, he⟩ := fd _ hq
      have := V4 G I hs hd (c := z2) (by rw [he]; left; rfl)
      rw [he] at this
      have hs0 : sideOf z2 (D.prow z2 k, z2) = false := by simp [sideOf]
      rw [hs0] at this; dsimp only at this
      omega
  -- moving left
  have fl : ∀ e, e + 1 ≤ c → Full (e + 1) → Full e := by
    intro e hce fd
    have hd : e + 1 < n := by omega
    by_contra hnf
    simp only [Full, not_forall, not_exists, not_and] at hnf
    obtain ⟨r, hr, hnv⟩ := hnf
    obtain ⟨k, hkdef⟩ : ∃ k, cntP D e (t + 1) = k := ⟨_, rfl⟩
    have hk : k < 2 * m := by
      have h2 : k ≤ D.pos e false r := by
        by_contra h'
        obtain ⟨s, hs', he'⟩ := V3 G I hd hr (b := false) (by rw [hkdef]; omega)
        exact hnv s hs' (by simpa [colOf] using he')
      have := G.pos_lt e false r hd hr; omega
    have hk0 : 0 < k := by
      obtain ⟨s, hs, he⟩ := fd 0 hm
      have := V4 G I hs hd (c := e) (by rw [he]; right; rfl)
      omega
    obtain ⟨τ, h1, hqτ, h3, hno⟩ := cnt_last (fun s => (Path D s).2 = e ∨ (Path D s).2 = e + 1) (t + 1) (by unfold cntP at hkdef; omega)
    have hpτ := I.bp τ (by omega) e hd hqτ
    have hgτ := I.grid τ (by omega)
    obtain ⟨⟨z1, z2⟩, hzdef⟩ : ∃ x, Path D τ = x := ⟨_, rfl⟩
    have key : z2 = e + 1 ∧ D.gap (e + 1) z1 ≠ .Lft := by
      by_cases hτt : τ = t
      · subst hτt
        rw [hxdef] at hzdef
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzdef
        rw [hxdef] at hqτ; simp only at hqτ
        have hcd' : c = e + 1 := by omega
        refine ⟨hcd', ?_⟩
        rw [← hcd', hgx]; simp
      · have hτ : τ < t := by omega
        have hnsτ := I.ns τ hτ
        have hnoQ : ∀ s, τ + 1 ≤ s → s ≤ t → ¬ ((Path D s).2 = e ∨ (Path D s).2 = e + 1) :=
          fun s hs1 hs2 => hno s (by omega) (by omega)
        have hss := same_side G I (e := e) (show τ + 1 ≤ t by omega) hnoQ
        have hqt := hnoQ t (by omega) le_rfl
        rw [hxdef] at hss hqt; simp only at hss hqt
        have hq1 := hnoQ (τ + 1) le_rfl (by omega)
        rw [path_succ, hzdef] at hq1 hss
        rw [hzdef] at hqτ hnsτ
        simp only at hqτ
        rcases hqτ with hz | hz
        · subst z2
          exfalso
          cases hgz : D.gap e z1 with
          | E => simp [nxt, hgz] at hq1
          | Rgt => simp [nxt, hgz] at hq1
          | Lft =>
            have := hss.1 (by simp [nxt, hgz])
            omega
        · subst z2
          refine ⟨rfl, ?_⟩
          intro hgz
          simp [nxt, hgz] at hq1
    obtain ⟨hz2, hgz⟩ := key
    subst hz2
    rw [hzdef] at hpτ hgτ
    have hsz : sideOf e (z1, e + 1) = true := by simp [sideOf]
    rw [hsz] at hpτ
    dsimp only at hpτ hgτ
    have h3' : cntP D e τ + 1 = k := by rw [← hkdef]; exact h3
    have hk1 : k - 1 = D.pos e true z1 := by omega
    have e1 : D.side e (k - 1) = true := by rw [hk1]; exact G.side_pos _ true z1 hd hgτ.1
    have e2 : D.prow e (k - 1) = z1 := by rw [hk1]; exact G.prow_pos _ true z1 hd hgτ.1
    cases hsk : D.side e k with
    | false =>
      have hsk' : D.side e (k - 1 + 1) = false := by rw [show k - 1 + 1 = k by omega]; exact hsk
      have := (G.c10 e (k - 1) hd (by omega) e1 hsk').1
      rw [e2] at this; exact hgz this
    | true =>
      have hq := G.prow_lt e k hd hk
      have hpq : D.pos e true (D.prow e k) = k := by
        have := G.pos_side e k hd hk; rw [hsk] at this; exact this
      obtain ⟨s, hs, he⟩ := fd _ hq
      have := V4 G I hs hd (c := e) (by rw [he]; right; rfl)
      rw [he] at this
      have hs0 : sideOf e (D.prow e k, e + 1) = true := by simp [sideOf]
      rw [hs0] at this; dsimp only at this
      omega
  have up : ∀ j, c + j < n → Full (c + j) := by
    intro j
    induction j with
    | zero => intro _; simpa using fc
    | succ j ih =>
      intro hj
      have := fr (c + j) (by omega) (by omega) (ih (by omega))
      simpa [Nat.add_assoc] using this
  have down : ∀ j, j ≤ c → Full (c - j) := by
    intro j
    induction j with
    | zero => intro _; simpa using fc
    | succ j ih =>
      intro hj
      have := fl (c - (j + 1)) (by omega) (by rw [show c - (j + 1) + 1 = c - j by omega]; exact ih (by omega))
      exact this
  intro r d hr hd
  rcases le_or_gt c d with h | h
  · have := up (d - c) (by omega); rw [show c + (d - c) = d by omega] at this; exact this r hr
  · have := down (c - d) (by omega); rw [show c - (c - d) = d by omega] at this; exact this r hr

lemma stop_card (hst : Stop m D (Path D t)) : m * n ≤ t + 1 := by
  have hall := all_visited G I hst
  have hsub : (Finset.range m) ×ˢ (Finset.range n) ⊆ (Finset.range (t + 1)).image (Path D) := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨s, hs, he⟩ := hall x.1 x.2 hx.1 hx.2
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨s, by omega, he⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_product] at this
  simp only [Finset.card_range] at this
  exact this.trans (Finset.card_image_le.trans (by simp))

end Fin

theorem surj_core (G : Good m n D) :
    (∀ t, t < m * n → Inv m n D t) ∧ Stop m D (Path D (m * n - 1)) := by
  have hm := G.hm
  have hn : 0 < n := by have := G.hc0; omega
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hI : ∀ t, t < m * n → Inv m n D t := by
    intro t
    induction t with
    | zero => intro _; exact inv_zero G
    | succ t ih =>
      intro ht
      have I := ih (by omega)
      apply step G I
      intro hst
      have := stop_card G I hst
      omega
  refine ⟨hI, ?_⟩
  by_contra hst
  have I := hI (m * n - 1) (by omega)
  have I' := step G I hst
  have := card_le G I'
  omega

end Whirl

namespace Whirl

/-! ## Words of column profiles and the local test -/

/-- a column profile: rank of each row, direction after each row's visit, start direction -/
abbrev Letter (m : ℕ) := (Fin m → Fin m) × (Fin m → Dir) × Dir

variable {m n : ℕ}

def rkL (L : Letter m) (r : ℕ) : ℕ := if h : r < m then (L.1 ⟨r, h⟩).val else 0
def gapL (L : Letter m) (r : ℕ) : Dir := if h : r < m then L.2.1 ⟨r, h⟩ else .E
noncomputable def rowL (L : Letter m) (k : ℕ) : ℕ :=
  if h : ∃ r : Fin m, (L.1 r).val = k then (Classical.choose h).val else 0

/-- one column on its own: ranks are a permutation, and an `E` step goes to a vertical neighbour -/
def LetterOK (L : Letter m) : Prop :=
  Function.Injective L.1 ∧
  ∀ r : Fin m, L.2.1 r = .E → (L.1 r).val + 1 < m →
    (rowL L ((L.1 r).val + 1) = r.val + 1 ∨ rowL L ((L.1 r).val + 1) + 1 = r.val)

/-- the pair test for neighbouring columns: an interleaving of their `2m` cells -/
structure PairOK (A B : Letter m) (pos : Bool → ℕ → ℕ) (side : ℕ → Bool) (prow : ℕ → ℕ) :
    Prop where
  pos_lt : ∀ b r, r < m → pos b r < 2 * m
  side_pos : ∀ b r, r < m → side (pos b r) = b
  prow_pos : ∀ b r, r < m → prow (pos b r) = r
  prow_lt : ∀ p, p < 2 * m → prow p < m
  pos_side : ∀ p, p < 2 * m → pos (side p) (prow p) = p
  mono : ∀ b r₁ r₂, r₁ < m → r₂ < m →
    rkL (if b then B else A) r₁ < rkL (if b then B else A) r₂ → pos b r₁ < pos b r₂
  c01 : ∀ p, p + 1 < 2 * m → side p = false → side (p + 1) = true →
    gapL A (prow p) = .Rgt ∧ prow (p + 1) = prow p
  c10 : ∀ p, p + 1 < 2 * m → side p = true → side (p + 1) = false →
    gapL B (prow p) = .Lft ∧ prow (p + 1) = prow p
  c00 : ∀ p, p + 1 < 2 * m → side p = false → side (p + 1) = false → gapL A (prow p) ≠ .Rgt
  c11 : ∀ p, p + 1 < 2 * m → side p = true → side (p + 1) = true → gapL B (prow p) ≠ .Lft
  trail0 : side (2 * m - 1) = false → gapL A (prow (2 * m - 1)) ≠ .Rgt
  trail1 : side (2 * m - 1) = true → gapL B (prow (2 * m - 1)) ≠ .Lft
  lead0 : A.2.2 ≠ .Rgt → side 0 = false
  lead1 : B.2.2 ≠ .Lft → side 0 = true
  vort : ∀ i, i + 1 < m → Vortex (pos false i) (pos true i) (pos true (i + 1)) (pos false (i + 1))

def STrans (a b : Dir) : Prop := (a = .Rgt ∧ b ≠ .Lft) ∨ (a ≠ .Rgt ∧ b = .Lft)

/-- compatibility of neighbouring letters (the automaton's transition relation) -/
def Compat (A B : Letter m) : Prop :=
  STrans A.2.2 B.2.2 ∧
    ∃ T : (Bool → ℕ → ℕ) × (ℕ → Bool) × (ℕ → ℕ), PairOK A B T.1 T.2.1 T.2.2

def LeftOK (L : Letter m) : Prop := (∀ r, L.2.1 r ≠ .Lft) ∧ L.2.2 ≠ .Lft
def RightOK (L : Letter m) : Prop := (∀ r, L.2.1 r ≠ .Rgt) ∧ L.2.2 ≠ .Rgt

/-- an accepted word -/
def Valid (w : Fin n → Letter m) : Prop :=
  (∀ j, LetterOK (w j)) ∧
  (∀ h : 0 < n, LeftOK (w ⟨0, h⟩)) ∧
  (∀ h : 0 < n, RightOK (w ⟨n - 1, by omega⟩)) ∧
  ∀ (j : ℕ) (h : j + 1 < n), Compat (w ⟨j, by omega⟩) (w ⟨j + 1, h⟩)

lemma rkL_lt (L : Letter m) (r : ℕ) (hr : r < m) : rkL L r < m := by
  simp [rkL, hr]

lemma rowL_rkL {L : Letter m} (hL : Function.Injective L.1) {r : ℕ} (hr : r < m) :
    rowL L (rkL L r) = r := by
  unfold rowL rkL
  rw [dif_pos hr]
  have h : ∃ r' : Fin m, (L.1 r').val = (L.1 ⟨r, hr⟩).val := ⟨_, rfl⟩
  rw [dif_pos h]
  have := Classical.choose_spec h
  have := hL (Fin.ext this)
  rw [this]

lemma rkL_rowL {L : Letter m} (hL : Function.Injective L.1) {k : ℕ} (hk : k < m) :
    rkL L (rowL L k) = k := by
  have hs : Function.Surjective L.1 := Finite.injective_iff_surjective.mp hL
  obtain ⟨r, hr⟩ := hs ⟨k, hk⟩
  have h : ∃ r : Fin m, (L.1 r).val = k := ⟨r, by rw [hr]⟩
  unfold rowL
  rw [dif_pos h]
  have := Classical.choose_spec h
  unfold rkL
  rw [dif_pos (Classical.choose h).isLt]
  exact this

lemma rowL_lt {L : Letter m} (hL : Function.Injective L.1) {k : ℕ} (hk : k < m) : rowL L k < m := by
  have hs : Function.Surjective L.1 := Finite.injective_iff_surjective.mp hL
  obtain ⟨r, hr⟩ := hs ⟨k, hk⟩
  have h : ∃ r : Fin m, (L.1 r).val = k := ⟨r, by rw [hr]⟩
  unfold rowL; rw [dif_pos h]; exact (Classical.choose h).isLt

/-! ### the start-direction pattern -/

section Pattern
variable (s : ℕ → Dir) (hn : 0 < n) (h0 : s 0 ≠ .Lft) (hl : s (n - 1) ≠ .Rgt)
  (htr : ∀ j, j + 1 < n → STrans (s j) (s (j + 1)))
include hn h0 hl htr

lemma exists_E : ∃ c, c < n ∧ s c = .E := by
  by_contra hne
  push_neg at hne
  have : ∀ j, j < n → s j = .Rgt := by
    intro j
    induction j with
    | zero => intro _; have := hne 0 hn; cases h : s 0 <;> simp_all
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := htr j hj
      have h3 := hne (j + 1) hj
      unfold STrans at h2
      rw [h1] at h2
      cases h : s (j + 1) <;> simp_all
  exact hl (this (n - 1) (by omega))

lemma pattern_lt (c0 : ℕ) (hmin : ∀ c, c < c0 → s c ≠ .E) : ∀ c, c < c0 → c < n → s c = .Rgt := by
  intro c
  induction c with
  | zero => intro h1 _; have := hmin 0 h1; cases h : s 0 <;> simp_all
  | succ j ih =>
    intro h1 h2
    have e1 := ih (by omega) (by omega)
    have e2 := htr j h2
    have e3 := hmin (j + 1) h1
    unfold STrans at e2; rw [e1] at e2
    cases h : s (j + 1) <;> simp_all

lemma pattern_gt (c0 : ℕ) (hE : s c0 = .E) : ∀ c, c0 < c → c < n → s c = .Lft := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ j ih =>
    intro h1 h2
    have e2 := htr j h2
    unfold STrans at e2
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with h | h
    · have := ih h (by omega); rw [this] at e2; simp at e2; exact e2
    · subst h; rw [hE] at e2; simp at e2; exact e2

end Pattern

end Whirl

namespace Whirl

variable {m n : ℕ}

section Build
variable (w : Fin n → Letter m)

def Wn (c : ℕ) : Letter m := if h : c < n then w ⟨c, h⟩ else (id, fun _ => .E, .E)

lemma Wn_fin (j : Fin n) : Wn w j.val = w j := by simp [Wn, j.isLt]

lemma Wn_of_lt {c : ℕ} (h : c < n) : Wn w c = w ⟨c, h⟩ := by simp [Wn, h]

open Classical in
noncomputable def pairT (c : ℕ) : (Bool → ℕ → ℕ) × (ℕ → Bool) × (ℕ → ℕ) :=
  if h : ∃ T : (Bool → ℕ → ℕ) × (ℕ → Bool) × (ℕ → ℕ),
      PairOK (Wn w c) (Wn w (c + 1)) T.1 T.2.1 T.2.2
  then Classical.choose h else (fun _ _ => 0, fun _ => false, fun _ => 0)

open Classical in
noncomputable def startCol : ℕ :=
  if h : ∃ c, c < n ∧ (Wn w c).2.2 = .E then Nat.find h else 0

noncomputable def dataOf : Data where
  rk c r := rkL (Wn w c) r
  row c k := rowL (Wn w c) k
  gap c r := gapL (Wn w c) r
  pos c := (pairT w c).1
  side c := (pairT w c).2.1
  prow c := (pairT w c).2.2
  c0 := startCol w

variable {w} (hm : 0 < m) (hn : 0 < n) (hv : Valid w)
include hm hn hv

lemma pairOK_of {c : ℕ} (hc : c + 1 < n) :
    PairOK (Wn w c) (Wn w (c + 1)) (pairT w c).1 (pairT w c).2.1 (pairT w c).2.2 := by
  have h := (hv.2.2.2 c hc).2
  rw [← Wn_of_lt w (show c < n by omega), ← Wn_of_lt w hc] at h
  unfold pairT
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma strans_of {c : ℕ} (hc : c + 1 < n) : STrans (Wn w c).2.2 (Wn w (c + 1)).2.2 := by
  have h := (hv.2.2.2 c hc).1
  rw [← Wn_of_lt w (show c < n by omega), ← Wn_of_lt w hc] at h
  exact h

lemma start_facts : startCol w < n ∧ (Wn w (startCol w)).2.2 = .E ∧
    (∀ c, c < startCol w → (Wn w c).2.2 = .Rgt) ∧
    (∀ c, startCol w < c → c < n → (Wn w c).2.2 = .Lft) := by
  classical
  set s : ℕ → Dir := fun c => (Wn w c).2.2
  have h0 : s 0 ≠ .Lft := by
    have := (hv.2.1 hn).2; rw [← Wn_of_lt w hn] at this; exact this
  have hl : s (n - 1) ≠ .Rgt := by
    have := (hv.2.2.1 hn).2; rw [← Wn_of_lt w (show n - 1 < n by omega)] at this; exact this
  have htr : ∀ j, j + 1 < n → STrans (s j) (s (j + 1)) := fun j hj => strans_of hm hn hv hj
  have hE := exists_E s hn h0 hl htr
  have hsc : startCol w = Nat.find hE := by unfold startCol; rw [dif_pos hE]
  have spec := Nat.find_spec hE
  have hmin : ∀ c, c < Nat.find hE → s c ≠ .E := by
    intro c hc hcE
    exact Nat.find_min hE hc ⟨by have := spec.1; omega, hcE⟩
  rw [hsc]
  refine ⟨spec.1, spec.2, fun c hc => pattern_lt s hn h0 hl htr _ hmin c hc (by have := spec.1; omega),
    fun c hc hcn => pattern_gt s hn h0 hl htr _ spec.2 c hc hcn⟩

theorem good_of_valid : Good m n (dataOf w) := by
  obtain ⟨hc0, hE, hlt, hgt⟩ := start_facts hm hn hv
  have hL : ∀ c, c < n → Function.Injective (Wn w c).1 := by
    intro c hc; rw [Wn_of_lt w hc]; exact (hv.1 _).1
  have colW : ∀ c (b : Bool), Wn w (colOf c b) = if b then Wn w (c + 1) else Wn w c := by
    intro c b; cases b <;> rfl
  refine
    { hm := hm
      hc0 := hc0
      rk_lt := fun c r _ hr => rkL_lt _ r hr
      row_lt := fun c k hc hk => rowL_lt (hL c hc) hk
      row_rk := fun c r hc hr => rowL_rkL (hL c hc) hr
      rk_row := fun c k hc hk => rkL_rowL (hL c hc) hk
      pos_lt := fun c b r hc hr => (pairOK_of hm hn hv hc).pos_lt b r hr
      side_pos := fun c b r hc hr => (pairOK_of hm hn hv hc).side_pos b r hr
      prow_pos := fun c b r hc hr => (pairOK_of hm hn hv hc).prow_pos b r hr
      prow_lt := fun c p hc hp => (pairOK_of hm hn hv hc).prow_lt p hp
      pos_side := fun c p hc hp => (pairOK_of hm hn hv hc).pos_side p hp
      mono := fun c b r₁ r₂ hc h1 h2 h => by
        have := (pairOK_of hm hn hv hc).mono b r₁ r₂ h1 h2
        simp only [dataOf] at h ⊢
        rw [colW] at h
        exact this h
      c01 := fun c p hc hp h1 h2 => (pairOK_of hm hn hv hc).c01 p hp h1 h2
      c10 := fun c p hc hp h1 h2 => (pairOK_of hm hn hv hc).c10 p hp h1 h2
      c00 := fun c p hc hp h1 h2 => (pairOK_of hm hn hv hc).c00 p hp h1 h2
      c11 := fun c p hc hp h1 h2 => (pairOK_of hm hn hv hc).c11 p hp h1 h2
      trail0 := fun c hc h => (pairOK_of hm hn hv hc).trail0 h
      trail1 := fun c hc h => (pairOK_of hm hn hv hc).trail1 h
      lead0 := fun c hc h => (pairOK_of hm hn hv hc).lead0 (by
        show (Wn w c).2.2 ≠ .Rgt
        rcases Nat.lt_or_eq_of_le h with h' | h'
        · rw [hgt c h' (by omega)]; simp
        · show (Wn w c).2.2 ≠ .Rgt
          have h'' : startCol w = c := h'
          rw [← h'', hE]; simp)
      lead1 := fun c hc h => (pairOK_of hm hn hv hc).lead1 (by
        show (Wn w (c + 1)).2.2 ≠ .Lft
        rcases Nat.lt_or_eq_of_le h with h' | h'
        · rw [hlt (c + 1) h']; simp
        · have h'' : c + 1 = startCol w := h'
          rw [h'', hE]; simp)
      bd0 := fun r hr => by
        show gapL (Wn w 0) r ≠ .Lft
        rw [Wn_of_lt w hn]; simp only [gapL, hr, dif_pos]; exact (hv.2.1 hn).1 _
      bdn := fun r hr => by
        show gapL (Wn w (n - 1)) r ≠ .Rgt
        rw [Wn_of_lt w (show n - 1 < n by omega)]; simp only [gapL, hr, dif_pos]
        exact (hv.2.2.1 hn).1 _ }

end Build

end Whirl

namespace Whirl

variable {m n : ℕ}

lemma card_col (f : Fin (m * n) ≃ Fin m × Fin n) (j : Fin n) :
    (Finset.univ.filter (fun t : Fin (m * n) => (f t).2 = j)).card = m := by
  have h1 : (Finset.univ.filter (fun t : Fin (m * n) => (f t).2 = j)).map f.toEmbedding =
      Finset.univ.filter (fun x : Fin m × Fin n => x.2 = j) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hx; exact ⟨f.symm x, by simpa using hx, by simp⟩
  have h2 : Finset.univ.filter (fun x : Fin m × Fin n => x.2 = j) =
      (Finset.univ : Finset (Fin m)).map ⟨fun i => (i, j), fun a b h => by simpa using h⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hx; exact ⟨x.1, by simp [← hx]⟩
    · rintro ⟨i, rfl⟩; rfl
  rw [← Finset.card_map f.toEmbedding, h1, h2, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma rk_lt_m (f : Fin (m * n) ≃ Fin m × Fin n) (j : Fin n) (r : Fin m) : rk f j r < m := by
  have hc := card_col f j
  unfold rk
  refine lt_of_lt_of_eq (Finset.card_lt_card ?_) hc
  refine ⟨fun t ht => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2
  · have : f.symm (r, j) ∈ Finset.univ.filter (fun t : Fin (m * n) => (f t).2 = j) := by simp
    have := hsub this
    simp at this

/-- the profile word of a time-ordering -/
def Phi (f : Fin (m * n) ≃ Fin m × Fin n) : Fin n → Letter m :=
  fun j => (fun r => ⟨rk f j r, rk_lt_m f j r⟩, fun r => succT f (r, j), startT f j)

lemma letter_eq_of_Phi_eq {f g : Fin (m * n) ≃ Fin m × Fin n} (h : Phi f = Phi g) (j : Fin n) :
    letter f j = letter g j := by
  have hj := congrFun h j
  simp only [Phi, Prod.mk.injEq] at hj
  obtain ⟨h1, h2, h3⟩ := hj
  unfold letter
  refine Prod.ext ?_ (Prod.ext ?_ h3)
  · funext r; have := congrFun h1 r; simpa using this
  · funext r; exact congrFun h2 r

theorem Phi_injective {f g : Fin (m * n) ≃ Fin m × Fin n} (hf : IsHW f) (hg : IsHW g)
    (h : Phi f = Phi g) : f = g :=
  eq_of_letter_eq f g hf hg (letter_eq_of_Phi_eq h)

/-- counting earlier visits over `Fin` equals counting along an `ℕ`-indexed copy of the path -/
lemma rk_eq_cnt (f : Fin (m * n) ≃ Fin m × Fin n) (P : ℕ → ℕ × ℕ)
    (hP : ∀ t : Fin (m * n), P t.val = ((f t).1.val, (f t).2.val)) (j : Fin n) (r : Fin m) :
    rk f j r = cnt (fun s => (P s).2 = j.val) (f.symm (r, j)).val := by
  unfold rk cnt
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext s
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    refine ⟨h1, ?_⟩
    rw [hP t, h2]
  · rintro ⟨h1, h2⟩
    have hs : s < m * n := lt_trans h1 (f.symm (r, j)).isLt
    refine ⟨⟨s, hs⟩, ⟨h1, ?_⟩, rfl⟩
    have := hP ⟨s, hs⟩
    rw [this] at h2
    exact Fin.ext h2

end Whirl

namespace Whirl

variable {m n : ℕ}

/-- `Vortex` depends only on the relative order of the four values -/
lemma vortex_transfer (φ : ℕ → ℕ) (a b c d : ℕ)
    (h : ∀ x y, (x = a ∨ x = b ∨ x = c ∨ x = d) → (y = a ∨ y = b ∨ y = c ∨ y = d) →
      (φ x < φ y ↔ x < y)) :
    Vortex (φ a) (φ b) (φ c) (φ d) → Vortex a b c d := by
  have e1 := h a b (by simp) (by simp)
  have e2 := h b c (by simp) (by simp)
  have e3 := h c d (by simp) (by simp)
  have e4 := h d a (by simp) (by simp)
  have e5 := h a d (by simp) (by simp)
  have e6 := h d c (by simp) (by simp)
  have e7 := h c b (by simp) (by simp)
  have e8 := h b a (by simp) (by simp)
  unfold Vortex
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  exact id

section Construct
variable {w : Fin n → Letter m} (hm : 0 < m) (hn : 0 < n) (hv : Valid w)
include hm hn hv

lemma inv_all : ∀ t, t < m * n → Inv m n (dataOf w) t :=
  (surj_core (good_of_valid hm hn hv)).1

lemma stop_last : Stop m (dataOf w) (Path (dataOf w) (m * n - 1)) :=
  (surj_core (good_of_valid hm hn hv)).2

lemma mn_pos : 0 < m * n := Nat.mul_pos hm hn

lemma invL : Inv m n (dataOf w) (m * n - 1) :=
  inv_all hm hn hv _ (by have := mn_pos hm hn hv; omega)

lemma gridL {t : ℕ} (ht : t < m * n) :
    (Path (dataOf w) t).1 < m ∧ (Path (dataOf w) t).2 < n :=
  (invL hm hn hv).grid t (by omega)

noncomputable def toF (t : Fin (m * n)) : Fin m × Fin n :=
  (⟨(Path (dataOf w) t).1, (gridL hm hn hv t.isLt).1⟩, ⟨(Path (dataOf w) t).2, (gridL hm hn hv t.isLt).2⟩)

lemma toF_inj : Function.Injective (toF hm hn hv) := by
  intro t t' h
  have hp : Path (dataOf w) t = Path (dataOf w) t' := by
    simp only [toF, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext h.1 h.2
  by_contra hne
  have G := good_of_valid hm hn hv
  have I := invL hm hn hv
  rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with h1 | h1
  · exact inj_of_inv G I h1 (by have := t'.isLt; omega) hp
  · exact inj_of_inv G I h1 (by have := t.isLt; omega) hp.symm

noncomputable def fW : Fin (m * n) ≃ Fin m × Fin n :=
  Equiv.ofBijective (toF hm hn hv)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨toF_inj hm hn hv, by simp⟩)

lemma fW_path (t : Fin (m * n)) :
    Path (dataOf w) t.val = (((fW hm hn hv) t).1.val, ((fW hm hn hv) t).2.val) := rfl

lemma fW_symm (x : Fin m × Fin n) :
    Path (dataOf w) ((fW hm hn hv).symm x).val = (x.1.val, x.2.val) := by
  rw [fW_path hm hn hv]; simp

lemma gap_eq {c r : ℕ} (hc : c < n) (hr : r < m) :
    (dataOf w).gap c r = (w ⟨c, hc⟩).2.1 ⟨r, hr⟩ := by
  show gapL (Wn w c) r = _
  rw [Wn_of_lt w hc]; simp [gapL, hr]

lemma rk_eq {c r : ℕ} (hc : c < n) (hr : r < m) :
    (dataOf w).rk c r = ((w ⟨c, hc⟩).1 ⟨r, hr⟩).val := by
  show rkL (Wn w c) r = _
  rw [Wn_of_lt w hc]; simp [rkL, hr]

/-- one step of the built path goes to a grid neighbour -/
lemma adjN {t : ℕ} (h : t + 1 < m * n) :
    let x := Path (dataOf w) t
    let y := Path (dataOf w) (t + 1)
    (x.2 = y.2 ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1)) ∨ (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2)) := by
  have G := good_of_valid hm hn hv
  have I := invL hm hn hv
  have hns := I.ns t (by omega)
  have hg0 := I.grid t (by omega)
  intro x y
  obtain ⟨⟨r, c⟩, hxdef⟩ : ∃ p, Path (dataOf w) t = p := ⟨_, rfl⟩
  have hy : y = nxt (dataOf w) (r, c) := by show Path _ (t + 1) = _; rw [path_succ, hxdef]
  have hx : x = (r, c) := hxdef
  rw [hxdef] at hg0 hns
  dsimp only at hg0
  obtain ⟨hr, hc⟩ := hg0
  rw [hx, hy]
  cases hg : (dataOf w).gap c r with
  | E =>
    left
    dsimp only [nxt]; rw [hg]
    refine ⟨rfl, ?_⟩
    have hok := (hv.1 ⟨c, hc⟩).2 ⟨r, hr⟩ (by rw [← gap_eq hm hn hv hc hr]; exact hg)
    have hk : (dataOf w).rk c r + 1 < m := by
      have := G.rk_lt c r hc hr
      by_contra h'; exact hns ⟨hg, by simp only; omega⟩
    rw [rk_eq hm hn hv hc hr] at hk ⊢
    have hrow : (dataOf w).row c (((w ⟨c, hc⟩).1 ⟨r, hr⟩).val + 1) =
        rowL (w ⟨c, hc⟩) (((w ⟨c, hc⟩).1 ⟨r, hr⟩).val + 1) := by
      show rowL (Wn w c) _ = _; rw [Wn_of_lt w hc]
    rw [hrow]
    rcases hok hk with h1 | h1
    · left; simp only at h1 ⊢; omega
    · right; simp only at h1 ⊢; omega
  | Lft =>
    right
    have hc0 : c ≠ 0 := by rintro rfl; exact G.bd0 r hr hg
    dsimp only [nxt]; rw [hg]; dsimp only
    refine ⟨rfl, Or.inr (by omega)⟩
  | Rgt =>
    right
    dsimp only [nxt]; rw [hg]
    exact ⟨rfl, Or.inl rfl⟩

lemma pair_order {j τ₁ τ₂ : ℕ} (hj : j + 1 < n) (h1 : τ₁ < m * n) (h2 : τ₂ < m * n)
    (q1 : (Path (dataOf w) τ₁).2 = j ∨ (Path (dataOf w) τ₁).2 = j + 1)
    (q2 : (Path (dataOf w) τ₂).2 = j ∨ (Path (dataOf w) τ₂).2 = j + 1) :
    cntP (dataOf w) j τ₁ < cntP (dataOf w) j τ₂ ↔ τ₁ < τ₂ := by
  constructor
  · intro h
    by_contra h'
    have := cnt_mono (fun s => (Path (dataOf w) s).2 = j ∨ (Path (dataOf w) s).2 = j + 1)
      (show τ₂ ≤ τ₁ by omega)
    unfold cntP at h; omega
  · intro h
    exact cnt_lt_of (fun s => (Path (dataOf w) s).2 = j ∨ (Path (dataOf w) s).2 = j + 1) h q1

theorem isHW_fW : IsHW (fW hm hn hv) := by
  have G := good_of_valid hm hn hv
  have I := invL hm hn hv
  refine ⟨?_, ?_⟩
  · intro t h
    have hA := adjN hm hn hv h
    have e1 := fW_path hm hn hv ⟨t, by omega⟩
    have e2 := fW_path hm hn hv ⟨t + 1, h⟩
    simp only at e1 e2
    rw [e1, e2] at hA
    simp only at hA
    unfold Adj
    simp only [Fin.ext_iff]
    exact hA
  · intro i j hi hj
    have hjn : j + 1 < n := hj
    have P := pairOK_of hm hn hv hjn
    have hv4 := P.vort i hi
    -- the four cells and their times
    set fw := fW hm hn hv
    let T : Fin m × Fin n → ℕ := fun x => (fw.symm x).val
    have hT : ∀ x, Path (dataOf w) (T x) = (x.1.val, x.2.val) := fun x => fW_symm hm hn hv x
    have hTlt : ∀ x, T x < m * n := fun x => (fw.symm x).isLt
    have hpos : ∀ (b : Bool) (r : ℕ) (hr : r < m),
        (pairT w j).1 b r = cntP (dataOf w) j (T (⟨r, hr⟩, ⟨colOf j b, colOf_lt b hjn⟩)) := by
      intro b r hr
      have hq : (Path (dataOf w) (T (⟨r, hr⟩, ⟨colOf j b, colOf_lt b hjn⟩))).2 = j ∨
          (Path (dataOf w) (T (⟨r, hr⟩, ⟨colOf j b, colOf_lt b hjn⟩))).2 = j + 1 := by
        rw [hT]; cases b <;> simp [colOf]
      have := I.bp _ (by have := hTlt (⟨r, hr⟩, ⟨colOf j b, colOf_lt b hjn⟩); omega) j hjn hq
      rw [hT] at this
      simp only [sideOf_colOf] at this
      exact this
    rw [hpos false i (by omega), hpos true i (by omega), hpos true (i + 1) hi,
      hpos false (i + 1) hi] at hv4
    simp only [colOf] at hv4
    refine vortex_transfer (cntP (dataOf w) j) _ _ _ _ ?_ hv4
    intro x y hx hy
    have inP : ∀ z, (z = T (⟨i, by omega⟩, ⟨j, by omega⟩) ∨ z = T (⟨i, by omega⟩, ⟨j + 1, hj⟩) ∨
        z = T (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) ∨ z = T (⟨i + 1, hi⟩, ⟨j, by omega⟩)) →
        z < m * n ∧ ((Path (dataOf w) z).2 = j ∨ (Path (dataOf w) z).2 = j + 1) := by
      intro z hz
      rcases hz with rfl | rfl | rfl | rfl <;> refine ⟨hTlt _, ?_⟩ <;> rw [hT] <;> simp
    obtain ⟨hx1, hx2⟩ := inP x hx
    obtain ⟨hy1, hy2⟩ := inP y hy
    exact pair_order hm hn hv hjn hx1 hy1 hx2 hy2

theorem Phi_fW : Phi (fW hm hn hv) = w := by
  have G := good_of_valid hm hn hv
  have I := invL hm hn hv
  obtain ⟨hc0, hE, hlt, hgt⟩ := start_facts hm hn hv
  funext j
  have hT : ∀ x, Path (dataOf w) ((fW hm hn hv).symm x).val = (x.1.val, x.2.val) := fun x => fW_symm hm hn hv x
  simp only [Phi]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext r
    apply Fin.ext
    simp only
    rw [rk_eq_cnt (fW hm hn hv) (Path (dataOf w)) (fun t => fW_path hm hn hv t) j r]
    have := I.b0 ((fW hm hn hv).symm (r, j)).val (by have := ((fW hm hn hv).symm (r, j)).isLt; omega)
    rw [hT] at this
    simp only at this
    rw [← rk_eq hm hn hv j.isLt r.isLt, this]
    rfl
  · funext r
    simp only
    unfold succT
    set τ := ((fW hm hn hv).symm (r, j)).val with hτ
    have hPτ : Path (dataOf w) τ = (r.val, j.val) := hT (r, j)
    have hτlt : τ < m * n := ((fW hm hn hv).symm (r, j)).isLt
    simp only [Equiv.symm_symm]
    split_ifs with h
    · have e2 := fW_path hm hn hv ⟨τ + 1, h⟩
      simp only at e2
      have hy : Path (dataOf w) (τ + 1) = nxt (dataOf w) (r.val, j.val) := by rw [path_succ, hPτ]
      rw [hy] at e2
      have hgj := gap_eq hm hn hv j.isLt r.isLt
      unfold dirOf
      cases hg : (w ⟨j.val, j.isLt⟩).2.1 ⟨r.val, r.isLt⟩ with
      | E =>
        rw [hg] at hgj
        simp only [nxt, hgj] at e2
        have : ((fW hm hn hv) ⟨τ + 1, h⟩).2 = j := Fin.ext (congrArg Prod.snd e2).symm
        simp [this]
      | Lft =>
        rw [hg] at hgj
        simp only [nxt, hgj] at e2
        have hj0 : j.val ≠ 0 := by
          intro h0; have := G.bd0 r.val r.isLt; rw [← h0, hgj] at this; exact this rfl
        have e3 := (congrArg Prod.snd e2).symm
        simp only at e3
        have h1 : ((fW hm hn hv) ⟨τ + 1, h⟩).2 ≠ j := by intro h'; rw [h'] at e3; omega
        have h2 : ((fW hm hn hv) ⟨τ + 1, h⟩).2 < j := by rw [Fin.lt_def]; omega
        simp [h1, h2]
      | Rgt =>
        rw [hg] at hgj
        simp only [nxt, hgj] at e2
        have e3 := (congrArg Prod.snd e2).symm
        simp only at e3
        have h1 : ((fW hm hn hv) ⟨τ + 1, h⟩).2 ≠ j := by intro h'; rw [h'] at e3; omega
        have h2 : ¬ ((fW hm hn hv) ⟨τ + 1, h⟩).2 < j := by rw [Fin.lt_def]; omega
        simp [h1, h2]
    · have hτe : τ = m * n - 1 := by omega
      have hs := (stop_last hm hn hv).1
      rw [← hτe, hPτ] at hs
      simp only at hs
      rw [gap_eq hm hn hv j.isLt r.isLt] at hs
      exact hs.symm
  · simp only
    unfold startT
    have h0 : 0 < m * n := mn_pos hm hn hv
    rw [dif_pos h0]
    have e0 := fW_path hm hn hv ⟨0, h0⟩
    simp only at e0
    have hP0 : Path (dataOf w) 0 = ((dataOf w).row (startCol w) 0, startCol w) := rfl
    rw [hP0] at e0
    have e3 := (congrArg Prod.snd e0).symm
    simp only at e3
    have hWj : (w j).2.2 = (Wn w j.val).2.2 := by rw [Wn_fin]
    rw [hWj]
    unfold dirOf
    rcases lt_trichotomy j.val (startCol w) with h | h | h
    · rw [hlt j.val h]
      have h1 : ((fW hm hn hv) ⟨0, h0⟩).2 ≠ j := by intro h'; rw [h'] at e3; omega
      have h2 : ¬ ((fW hm hn hv) ⟨0, h0⟩).2 < j := by rw [Fin.lt_def]; omega
      simp [h1, h2]
    · rw [h, hE]
      have h1 : ((fW hm hn hv) ⟨0, h0⟩).2 = j := Fin.ext (by omega)
      simp [h1]
    · rw [hgt j.val h j.isLt]
      have h1 : ((fW hm hn hv) ⟨0, h0⟩).2 ≠ j := by intro h'; rw [h'] at e3; omega
      have h2 : ((fW hm hn hv) ⟨0, h0⟩).2 < j := by rw [Fin.lt_def]; omega
      simp [h1, h2]

end Construct

end Whirl

namespace Whirl

variable {m n : ℕ}

lemma vortex_transfer_iff (φ : ℕ → ℕ) (a b c d : ℕ)
    (h : ∀ x y, (x = a ∨ x = b ∨ x = c ∨ x = d) → (y = a ∨ y = b ∨ y = c ∨ y = d) →
      (φ x < φ y ↔ x < y)) :
    Vortex (φ a) (φ b) (φ c) (φ d) ↔ Vortex a b c d := by
  have e1 := h a b (by simp) (by simp)
  have e2 := h b c (by simp) (by simp)
  have e3 := h c d (by simp) (by simp)
  have e4 := h d a (by simp) (by simp)
  have e5 := h a d (by simp) (by simp)
  have e6 := h d c (by simp) (by simp)
  have e7 := h c b (by simp) (by simp)
  have e8 := h b a (by simp) (by simp)
  unfold Vortex
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

lemma cnt_or_disj (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B]
    (hd : ∀ s, ¬ (A s ∧ B s)) (t : ℕ) : cnt (fun s => A s ∨ B s) t = cnt A t + cnt B t := by
  induction t with
  | zero => simp [cnt_zero]
  | succ t ih =>
    rw [cnt_succ, cnt_succ A, cnt_succ B, ih]
    have := hd t
    by_cases ha : A t <;> by_cases hb : B t <;> simp_all <;> omega

section Sound
variable (f : Fin (m * n) ≃ Fin m × Fin n)

def Pf (s : ℕ) : ℕ × ℕ := if h : s < m * n then ((f ⟨s, h⟩).1.val, (f ⟨s, h⟩).2.val) else (0, n)

def Tm (r c : ℕ) : ℕ := if h : r < m ∧ c < n then (f.symm (⟨r, h.1⟩, ⟨c, h.2⟩)).val else 0

lemma Pf_fin (t : Fin (m * n)) : Pf f t.val = ((f t).1.val, (f t).2.val) := by simp [Pf, t.isLt]

lemma Pf_grid {s : ℕ} (h : s < m * n) : (Pf f s).1 < m ∧ (Pf f s).2 < n := by
  simp [Pf, h]

lemma Tm_lt (r c : ℕ) (hr : r < m) (hc : c < n) : Tm f r c < m * n := by
  simp only [Tm, hr, hc, and_self, dif_pos]; exact Fin.isLt _

lemma Pf_Tm {r c : ℕ} (hr : r < m) (hc : c < n) : Pf f (Tm f r c) = (r, c) := by
  have : Tm f r c = (f.symm (⟨r, hr⟩, ⟨c, hc⟩)).val := by simp [Tm, hr, hc]
  rw [this, Pf_fin]; simp

lemma Tm_of_Pf {s r c : ℕ} (hs : s < m * n) (h : Pf f s = (r, c)) : Tm f r c = s := by
  have hg := Pf_grid f hs
  rw [h] at hg
  have h2 := Pf_fin f ⟨s, hs⟩
  simp only at h2
  rw [h] at h2
  have e : f ⟨s, hs⟩ = (⟨r, hg.1⟩, ⟨c, hg.2⟩) := by
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext h4.symm)
  simp only [Tm, hg.1, hg.2, and_self, dif_pos]
  rw [← e]; simp

lemma Pf_inj {s s' : ℕ} (hs : s < m * n) (hs' : s' < m * n) (h : Pf f s = Pf f s') : s = s' := by
  obtain ⟨⟨r, c⟩, hx⟩ : ∃ x, Pf f s = x := ⟨_, rfl⟩
  rw [← Tm_of_Pf f hs hx, ← Tm_of_Pf f hs' (h ▸ hx)]

variable {f}

lemma Pf_adj (hf : IsHW f) {s : ℕ} (h : s + 1 < m * n) :
    let x := Pf f s
    let y := Pf f (s + 1)
    (x.2 = y.2 ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1)) ∨ (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2)) := by
  intro x y
  have hA := hf.step s h
  have e1 : x = _ := Pf_fin f ⟨s, by omega⟩
  have e2 : y = _ := Pf_fin f ⟨s + 1, h⟩
  rw [e1, e2]
  unfold Adj at hA
  simp only [Fin.ext_iff] at hA
  exact hA

lemma Pf_step (hf : IsHW f) (t₀ t : ℕ) (ht : t < m * n) : ∀ s, t₀ ≤ s → s < t →
    (Pf f (s + 1)).2 ≤ (Pf f s).2 + 1 ∧ (Pf f s).2 ≤ (Pf f (s + 1)).2 + 1 := by
  intro s _ hs
  have := Pf_adj hf (s := s) (by omega)
  simp only at this
  omega

lemma cnt_col_total {c : ℕ} (hc : c < n) : cnt (fun s => (Pf f s).2 = c) (m * n) = m := by
  have h := card_col f ⟨c, hc⟩
  refine Eq.trans ?_ h
  unfold cnt
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext s
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨⟨s, h1⟩, ?_, rfl⟩
    rw [Pf_fin f ⟨s, h1⟩] at h2
    exact Fin.ext h2
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t.isLt, ?_⟩
    rw [Pf_fin f t, ht]

lemma cnt_pair_total {c : ℕ} (hc : c + 1 < n) :
    cnt (fun s => (Pf f s).2 = c ∨ (Pf f s).2 = c + 1) (m * n) = 2 * m := by
  rw [cnt_or_disj (fun s => (Pf f s).2 = c) (fun s => (Pf f s).2 = c + 1) (by intro s h; omega),
    cnt_col_total (by omega), cnt_col_total hc]
  ring

end Sound

end Whirl

namespace Whirl

variable {m n : ℕ}

def dirN (c : ℕ) (y : ℕ × ℕ) : Dir := if y.2 = c then .E else if y.2 < c then .Lft else .Rgt

section Sound2
variable {f : Fin (m * n) ≃ Fin m × Fin n}

lemma rkL_Phi {c r : ℕ} (hc : c < n) (hr : r < m) :
    rkL (Phi f ⟨c, hc⟩) r = cnt (fun s => (Pf f s).2 = c) (Tm f r c) := by
  simp only [rkL, hr, dif_pos, Phi]
  rw [rk_eq_cnt f (Pf f) (Pf_fin f)]
  simp [Tm, hr, hc]

lemma dirOf_eq (c : Fin n) (y : Fin m × Fin n) : dirOf c y = dirN c.val (y.1.val, y.2.val) := by
  unfold dirOf dirN
  simp only [Fin.ext_iff, Fin.lt_def]

lemma gapL_Phi {c r : ℕ} (hc : c < n) (hr : r < m) :
    gapL (Phi f ⟨c, hc⟩) r =
      if Tm f r c + 1 < m * n then dirN c (Pf f (Tm f r c + 1)) else .E := by
  simp only [gapL, hr, dif_pos, Phi, succT]
  have hT : Tm f r c = (f.symm (⟨r, hr⟩, ⟨c, hc⟩)).val := by simp [Tm, hr, hc]
  rw [hT]
  by_cases h1 : (f.symm (⟨r, hr⟩, ⟨c, hc⟩)).val + 1 < m * n
  · rw [dif_pos h1, if_pos h1, dirOf_eq, Pf_fin f ⟨_, h1⟩]
  · rw [dif_neg h1, if_neg h1]

lemma start_Phi {c : ℕ} (hc : c < n) (h0 : 0 < m * n) :
    (Phi f ⟨c, hc⟩).2.2 = dirN c (Pf f 0) := by
  simp only [Phi, startT, h0, dif_pos]
  rw [dirOf_eq, Pf_fin f ⟨0, h0⟩]

lemma letterOK_Phi (hf : IsHW f) (j : Fin n) : LetterOK (Phi f j) := by
  have hinj : Function.Injective (Phi f j).1 := by
    intro r₁ r₂ h
    have h' : rk f j r₁ = rk f j r₂ := by simpa [Phi] using congrArg Fin.val h
    exact rk_inj f j h'
  refine ⟨hinj, ?_⟩
  intro r hE hk
  simp only [Phi] at hE hk ⊢
  set T := f.symm (r, j) with hTdef
  have hfT : f T = (r, j) := by simp [hTdef]
  by_cases h : T.val + 1 < m * n
  · have hE' : dirOf j (f ⟨T.val + 1, h⟩) = .E := by
      unfold succT at hE; simp only [Equiv.symm_symm] at hE
      rw [dif_pos h] at hE; exact hE
    have hcol : (f ⟨T.val + 1, h⟩).2 = j := by
      unfold dirOf at hE'; split_ifs at hE' with h1 <;> first | exact h1 | cases hE'
    have hA := hf.step T.val h
    have hT' : f ⟨T.val, by omega⟩ = (r, j) := by rw [← hfT]
    rw [hT'] at hA
    unfold Adj at hA
    simp only at hA
    have hrows : r.val + 1 = (f ⟨T.val + 1, h⟩).1.val ∨ (f ⟨T.val + 1, h⟩).1.val + 1 = r.val := by
      rcases hA with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · rw [hcol] at h2; omega
    have hnext := rk_next f T.val h (by rw [hcol, hT'])
    rw [hT'] at hnext
    simp only at hnext
    have hrk : rkL (Phi f j) (f ⟨T.val + 1, h⟩).1.val = rk f j r + 1 := by
      simp only [rkL, (f ⟨T.val + 1, h⟩).1.isLt, dif_pos, Phi]
      exact hnext
    have := rowL_rkL hinj (f ⟨T.val + 1, h⟩).1.isLt
    rw [hrk] at this
    have e : rowL ((fun r => (⟨rk f j r, rk_lt_m f j r⟩ : Fin m)), fun r => succT f (r, j), startT f j)
        (rk f j r + 1) = rowL (Phi f j) (rk f j r + 1) := rfl
    rw [e, this]
    rcases hrows with h1 | h1
    · left; omega
    · right; omega
  · exfalso
    have hTl : T.val = m * n - 1 := by have := T.isLt; omega
    have hc := card_col f j
    have hins : Finset.univ.filter (fun t : Fin (m * n) => (f t).2 = j) =
        insert T (Finset.univ.filter (fun t : Fin (m * n) => t < f.symm (r, j) ∧ (f t).2 = j)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ht
        by_cases htT : t = T
        · left; exact htT
        · right
          refine ⟨?_, ht⟩
          rw [← hTdef, Fin.lt_def]
          have := t.isLt
          have : t.val ≠ T.val := fun h' => htT (Fin.ext h')
          omega
      · rintro (rfl | ⟨_, h2⟩)
        · rw [hfT]
        · exact h2
    rw [hins, Finset.card_insert_of_notMem (by simp [← hTdef])] at hc
    unfold rk at hk
    omega

end Sound2

end Whirl

namespace Whirl

variable {m n : ℕ}

section Sound3
variable (f : Fin (m * n) ≃ Fin m × Fin n)

def cP (c t : ℕ) : ℕ := cnt (fun s => (Pf f s).2 = c ∨ (Pf f s).2 = c + 1) t

open Classical in
noncomputable def τS (c p : ℕ) : ℕ :=
  if h : ∃ s, s < m * n ∧ ((Pf f s).2 = c ∨ (Pf f s).2 = c + 1) ∧ cP f c s = p
  then Classical.choose h else 0

def posS (c : ℕ) (b : Bool) (r : ℕ) : ℕ := cP f c (Tm f r (colOf c b))
noncomputable def sideS (c p : ℕ) : Bool := sideOf c (Pf f (τS f c p))
noncomputable def prowS (c p : ℕ) : ℕ := (Pf f (τS f c p)).1

variable {f}

lemma cP_lt_of {c s t : ℕ} (h : s < t) (q : (Pf f s).2 = c ∨ (Pf f s).2 = c + 1) :
    cP f c s < cP f c t := cnt_lt_of (fun s => (Pf f s).2 = c ∨ (Pf f s).2 = c + 1) h q

lemma cP_mono {c s t : ℕ} (h : s ≤ t) : cP f c s ≤ cP f c t :=
  cnt_mono (fun s => (Pf f s).2 = c ∨ (Pf f s).2 = c + 1) h

lemma cP_order {c s t : ℕ} (qs : (Pf f s).2 = c ∨ (Pf f s).2 = c + 1) :
    cP f c s < cP f c t ↔ s < t := by
  constructor
  · intro h; by_contra h'; have := cP_mono (c := c) (f := f) (show t ≤ s by omega); omega
  · intro h; exact cP_lt_of h qs

lemma cP_uniq {c s t : ℕ} (qs : (Pf f s).2 = c ∨ (Pf f s).2 = c + 1)
    (qt : (Pf f t).2 = c ∨ (Pf f t).2 = c + 1) (h : cP f c s = cP f c t) : s = t := by
  rcases lt_trichotomy s t with h' | h' | h'
  · have := cP_lt_of h' qs; omega
  · exact h'
  · have := cP_lt_of h' qt; omega

variable {c : ℕ} (hc : c + 1 < n)
include hc

lemma τ_spec {p : ℕ} (hp : p < 2 * m) :
    τS f c p < m * n ∧ ((Pf f (τS f c p)).2 = c ∨ (Pf f (τS f c p)).2 = c + 1) ∧
      cP f c (τS f c p) = p := by
  have htot := cnt_pair_total (f := f) hc
  obtain ⟨s, hs, hq, hcnt⟩ := cnt_attain (fun s => (Pf f s).2 = c ∨ (Pf f s).2 = c + 1) (m * n) p
    (by rw [htot]; exact hp)
  have h : ∃ s, s < m * n ∧ ((Pf f s).2 = c ∨ (Pf f s).2 = c + 1) ∧ cP f c s = p := ⟨s, hs, hq, hcnt⟩
  unfold τS
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma cP_lt_total {s : ℕ} (hs : s < m * n) (q : (Pf f s).2 = c ∨ (Pf f s).2 = c + 1) :
    cP f c s < 2 * m := by
  have := cP_lt_of (f := f) hs q
  unfold cP at this
  rw [cnt_pair_total hc] at this
  exact this

lemma τ_of {s : ℕ} (hs : s < m * n) (q : (Pf f s).2 = c ∨ (Pf f s).2 = c + 1) :
    τS f c (cP f c s) = s := by
  obtain ⟨_, h2, h3⟩ := τ_spec hc (cP_lt_total hc hs q)
  exact cP_uniq h2 q h3

lemma between {p : ℕ} (hp : p + 1 < 2 * m) {s : ℕ} (h1 : τS f c p < s) (h2 : s < τS f c (p + 1)) :
    ¬ ((Pf f s).2 = c ∨ (Pf f s).2 = c + 1) := by
  intro q
  obtain ⟨_, q1, e1⟩ := τ_spec (f := f) hc (show p < 2 * m by omega)
  obtain ⟨_, _, e2⟩ := τ_spec (f := f) hc hp
  have a1 := cP_lt_of h1 q1
  have a2 := cP_lt_of h2 q
  omega

lemma τ_lt {p : ℕ} (hp : p + 1 < 2 * m) : τS f c p < τS f c (p + 1) := by
  obtain ⟨_, q1, e1⟩ := τ_spec (f := f) hc (show p < 2 * m by omega)
  obtain ⟨_, _, e2⟩ := τ_spec (f := f) hc hp
  by_contra h
  have := cP_mono (f := f) (c := c) (show τS f c (p + 1) ≤ τS f c p by omega)
  omega

lemma Tm_pair {r : ℕ} (hr : r < m) (b : Bool) :
    (Pf f (Tm f r (colOf c b))).2 = c ∨ (Pf f (Tm f r (colOf c b))).2 = c + 1 := by
  rw [Pf_Tm f hr (colOf_lt b hc)]; cases b <;> simp [colOf]

lemma Pf_τ {p : ℕ} (hp : p < 2 * m) :
    Pf f (τS f c p) = (prowS f c p, colOf c (sideS f c p)) := by
  obtain ⟨_, q, _⟩ := τ_spec (f := f) hc hp
  unfold prowS sideS
  rw [colOf_sideOf q]

end Sound3

end Whirl

namespace Whirl

variable {m n : ℕ}

section Sound4
variable {f : Fin (m * n) ≃ Fin m × Fin n} (hf : IsHW f)
include hf

lemma gap_Rgt {col τ r : ℕ} (hcol : col < n) (hτ : τ < m * n) (hP : Pf f τ = (r, col))
    (hg : gapL (Phi f ⟨col, hcol⟩) r = .Rgt) :
    τ + 1 < m * n ∧ (Pf f (τ + 1)).2 = col + 1 := by
  have hr : r < m := by have := Pf_grid f hτ; rw [hP] at this; exact this.1
  rw [gapL_Phi hcol hr, Tm_of_Pf f hτ hP] at hg
  by_cases h1 : τ + 1 < m * n
  · rw [if_pos h1] at hg
    refine ⟨h1, ?_⟩
    have hA := Pf_adj hf (s := τ) h1
    simp only at hA; rw [hP] at hA; simp only at hA
    unfold dirN at hg
    split_ifs at hg with h2 h3
    all_goals (first | (cases hg; done) | omega)
  · rw [if_neg h1] at hg; cases hg

lemma gap_Lft {col τ r : ℕ} (hcol : col < n) (hτ : τ < m * n) (hP : Pf f τ = (r, col))
    (hg : gapL (Phi f ⟨col, hcol⟩) r = .Lft) :
    τ + 1 < m * n ∧ (Pf f (τ + 1)).2 + 1 = col := by
  have hr : r < m := by have := Pf_grid f hτ; rw [hP] at this; exact this.1
  rw [gapL_Phi hcol hr, Tm_of_Pf f hτ hP] at hg
  by_cases h1 : τ + 1 < m * n
  · rw [if_pos h1] at hg
    refine ⟨h1, ?_⟩
    have hA := Pf_adj hf (s := τ) h1
    simp only at hA; rw [hP] at hA; simp only at hA
    unfold dirN at hg
    split_ifs at hg with h2 h3
    all_goals (first | (cases hg; done) | omega)
  · rw [if_neg h1] at hg; cases hg

lemma gap_at {col τ r : ℕ} (hcol : col < n) (hτ : τ < m * n) (hP : Pf f τ = (r, col))
    (h1 : τ + 1 < m * n) : gapL (Phi f ⟨col, hcol⟩) r = dirN col (Pf f (τ + 1)) := by
  have hr : r < m := by have := Pf_grid f hτ; rw [hP] at this; exact this.1
  rw [gapL_Phi hcol hr, Tm_of_Pf f hτ hP, if_pos h1]

variable (hm : 0 < m) {c : ℕ} (hc : c + 1 < n)
include hm hc

theorem pairOK_Phi : PairOK (Phi f ⟨c, by omega⟩) (Phi f ⟨c + 1, hc⟩) (posS f c) (sideS f c) (prowS f c) := by
  have hc' : c < n := by omega
  have side_col : ∀ p, p < 2 * m → ∀ b, sideS f c p = b → Pf f (τS f c p) = (prowS f c p, colOf c b) := by
    intro p hp b hb; rw [Pf_τ hc hp, hb]
  -- consecutive positions
  have cons : ∀ p, p + 1 < 2 * m → ∀ b₁ b₂, sideS f c p = b₁ → sideS f c (p + 1) = b₂ →
      τS f c p < m * n ∧ τS f c (p + 1) < m * n ∧ τS f c p < τS f c (p + 1) ∧
      Pf f (τS f c p) = (prowS f c p, colOf c b₁) ∧
      Pf f (τS f c (p + 1)) = (prowS f c (p + 1), colOf c b₂) := by
    intro p hp b₁ b₂ h1 h2
    exact ⟨(τ_spec hc (show p < 2 * m by omega)).1, (τ_spec hc hp).1, τ_lt hc hp,
      side_col p (by omega) b₁ h1, side_col (p + 1) hp b₂ h2⟩
  refine
    { pos_lt := fun b r hr => cP_lt_total hc (Tm_lt f r _ hr (colOf_lt b hc)) (Tm_pair hc hr b)
      side_pos := fun b r hr => by
        unfold sideS posS
        rw [τ_of hc (Tm_lt f r _ hr (colOf_lt b hc)) (Tm_pair hc hr b), Pf_Tm f hr (colOf_lt b hc),
          sideOf_colOf]
      prow_pos := fun b r hr => by
        unfold prowS posS
        rw [τ_of hc (Tm_lt f r _ hr (colOf_lt b hc)) (Tm_pair hc hr b), Pf_Tm f hr (colOf_lt b hc)]
      prow_lt := fun p hp => (Pf_grid f (τ_spec hc hp).1).1
      pos_side := fun p hp => by
        unfold posS
        rw [Tm_of_Pf f (τ_spec hc hp).1 (Pf_τ hc hp)]
        exact (τ_spec hc hp).2.2
      mono := ?_
      c01 := ?_
      c10 := ?_
      c00 := ?_
      c11 := ?_
      trail0 := ?_
      trail1 := ?_
      lead0 := ?_
      lead1 := ?_
      vort := ?_ }
  · -- mono
    intro b r₁ r₂ h1 h2 h
    have key : ∀ col (hcol : col < n), (col = c ∨ col = c + 1) →
        rkL (Phi f ⟨col, hcol⟩) r₁ < rkL (Phi f ⟨col, hcol⟩) r₂ →
        cP f c (Tm f r₁ col) < cP f c (Tm f r₂ col) := by
      intro col hcol hq hlt
      rw [rkL_Phi hcol h1, rkL_Phi hcol h2] at hlt
      have hT : Tm f r₁ col < Tm f r₂ col := by
        by_contra h'
        have := cnt_mono (fun s => (Pf f s).2 = col) (show Tm f r₂ col ≤ Tm f r₁ col by omega)
        omega
      exact cP_lt_of hT (by rw [Pf_Tm f h1 hcol]; exact hq)
    cases b
    · exact key c hc' (Or.inl rfl) h
    · exact key (c + 1) hc (Or.inr rfl) h
  · -- c01
    intro p hp hs1 hs2
    obtain ⟨t1, t2, hlt, P1, P2⟩ := cons p hp false true hs1 hs2
    simp only [colOf, Bool.false_eq_true, ↓reduceIte] at P1 P2
    have hstep : τS f c (p + 1) = τS f c p + 1 := by
      by_contra hne
      have h3 : τS f c p + 1 < τS f c (p + 1) := by omega
      have hnq := between hc hp (s := τS f c p + 1) (by omega) h3
      have hA := Pf_adj hf (s := τS f c p) (by omega)
      simp only at hA; rw [P1] at hA; simp only at hA
      have hcol : (Pf f (τS f c p + 1)).2 + 1 = c := by omega
      obtain ⟨s, hs1', hs2', hs3⟩ := ivt (fun s => (Pf f s).2) (τS f c p + 1) (τS f c (p + 1))
        (Pf_step hf _ _ t2) c (by first | omega | (simp only; omega)) (by rw [P2]; first | omega | simp) (by omega)
      have hne' : s ≠ τS f c (p + 1) := by intro h; rw [h, P2] at hs3; first | omega | simp at hs3
      exact between hc hp (s := s) (by omega) (by omega) (Or.inl hs3)
    have hA := Pf_adj hf (s := τS f c p) (by omega)
    simp only at hA; rw [P1, ← hstep, P2] at hA; simp only at hA
    refine ⟨?_, by omega⟩
    rw [gap_at hf hc' t1 P1 (by omega), ← hstep, P2]
    simp [dirN]
  · -- c10
    intro p hp hs1 hs2
    obtain ⟨t1, t2, hlt, P1, P2⟩ := cons p hp true false hs1 hs2
    simp only [colOf, Bool.false_eq_true, ↓reduceIte] at P1 P2
    have hstep : τS f c (p + 1) = τS f c p + 1 := by
      by_contra hne
      have h3 : τS f c p + 1 < τS f c (p + 1) := by omega
      have hnq := between hc hp (s := τS f c p + 1) (by omega) h3
      have hA := Pf_adj hf (s := τS f c p) (by omega)
      simp only at hA; rw [P1] at hA; simp only at hA
      have hcol : (Pf f (τS f c p + 1)).2 = c + 2 := by omega
      obtain ⟨s, hs1', hs2', hs3⟩ := ivt' (fun s => (Pf f s).2) (τS f c p + 1) (τS f c (p + 1))
        (Pf_step hf _ _ t2) (c + 1) (by first | omega | (simp only; omega)) (by rw [P2]; first | omega | simp) (by omega)
      have hne' : s ≠ τS f c (p + 1) := by intro h; rw [h, P2] at hs3; first | omega | simp at hs3
      exact between hc hp (s := s) (by omega) (by omega) (Or.inr hs3)
    have hA := Pf_adj hf (s := τS f c p) (by omega)
    simp only at hA; rw [P1, ← hstep, P2] at hA; simp only at hA
    refine ⟨?_, by omega⟩
    rw [gap_at hf hc t1 P1 (by omega), ← hstep, P2]
    simp [dirN]
  · -- c00
    intro p hp hs1 hs2 hg
    obtain ⟨t1, t2, hlt, P1, P2⟩ := cons p hp false false hs1 hs2
    simp only [colOf, Bool.false_eq_true, ↓reduceIte] at P1 P2
    obtain ⟨h1, h2⟩ := gap_Rgt hf hc' t1 P1 hg
    rcases Nat.lt_or_eq_of_le (show τS f c p + 1 ≤ τS f c (p + 1) by omega) with h | h
    · exact between hc hp (s := τS f c p + 1) (by omega) h (Or.inr h2)
    · rw [h, P2] at h2; first | omega | simp at h2
  · -- c11
    intro p hp hs1 hs2 hg
    obtain ⟨t1, t2, hlt, P1, P2⟩ := cons p hp true true hs1 hs2
    simp only [colOf, Bool.false_eq_true, ↓reduceIte] at P1 P2
    obtain ⟨h1, h2⟩ := gap_Lft hf hc t1 P1 hg
    rcases Nat.lt_or_eq_of_le (show τS f c p + 1 ≤ τS f c (p + 1) by omega) with h | h
    · exact between hc hp (s := τS f c p + 1) (by omega) h (Or.inl (by omega))
    · rw [h, P2] at h2; first | omega | simp at h2
  · -- trail0
    intro hs hg
    have hp : 2 * m - 1 < 2 * m := by omega
    have P1 := side_col _ hp false hs
    obtain ⟨t1, q1, e1⟩ := τ_spec (f := f) hc hp
    simp only [colOf, Bool.false_eq_true, ↓reduceIte] at P1
    obtain ⟨h1, h2⟩ := gap_Rgt hf hc' t1 P1 hg
    have a1 := cP_lt_total (f := f) hc h1 (Or.inr h2)
    have a2 : cP f c (τS f c (2 * m - 1) + 1) = cP f c (τS f c (2 * m - 1)) + 1 :=
      cnt_succ_pos (fun s => (Pf f s).2 = c ∨ (Pf f s).2 = c + 1) q1
    omega
  · -- trail1
    intro hs hg
    have hp : 2 * m - 1 < 2 * m := by omega
    have P1 := side_col _ hp true hs
    obtain ⟨t1, q1, e1⟩ := τ_spec (f := f) hc hp
    simp only [colOf, Bool.false_eq_true, ↓reduceIte] at P1
    obtain ⟨h1, h2⟩ := gap_Lft hf hc t1 P1 hg
    have a1 := cP_lt_total (f := f) hc h1 (Or.inl (by omega))
    have a2 : cP f c (τS f c (2 * m - 1) + 1) = cP f c (τS f c (2 * m - 1)) + 1 :=
      cnt_succ_pos (fun s => (Pf f s).2 = c ∨ (Pf f s).2 = c + 1) q1
    omega
  · -- lead0
    intro hs
    have h0 : 0 < m * n := Nat.mul_pos hm (by omega)
    rw [start_Phi hc' h0] at hs
    have hP0 : (Pf f 0).2 ≤ c := by unfold dirN at hs; split_ifs at hs with h1 h2 <;> first | omega | exact absurd rfl hs
    have hp : 0 < 2 * m := by omega
    obtain ⟨t0, q0, e0⟩ := τ_spec (f := f) hc hp
    by_contra hsd
    have hsd' : sideS f c 0 = true := by simpa using hsd
    have P0 := side_col 0 hp true hsd'
    simp only [colOf, Bool.false_eq_true, ↓reduceIte] at P0
    have hτ0 : τS f c 0 ≠ 0 := by intro h; rw [h] at P0; rw [P0] at hP0; simp at hP0
    have hnq : ¬ ((Pf f (τS f c 0 - 1)).2 = c ∨ (Pf f (τS f c 0 - 1)).2 = c + 1) := by
      intro q; have := cP_lt_of (show τS f c 0 - 1 < τS f c 0 by omega) q; omega
    have hA := Pf_adj hf (s := τS f c 0 - 1) (by omega)
    simp only at hA; rw [show τS f c 0 - 1 + 1 = τS f c 0 by omega, P0] at hA; simp only at hA
    obtain ⟨s, _, hs2, hs3⟩ := ivt (fun s => (Pf f s).2) 0 (τS f c 0 - 1)
      (Pf_step hf _ _ (by omega)) c (by first | omega | (simp only; omega)) (by first | omega | (simp only; omega)) (by omega)
    have := cP_lt_of (c := c) (f := f) (show s < τS f c 0 by omega) (Or.inl hs3)
    omega
  · -- lead1
    intro hs
    have h0 : 0 < m * n := Nat.mul_pos hm (by omega)
    rw [start_Phi hc h0] at hs
    have hP0 : c + 1 ≤ (Pf f 0).2 := by unfold dirN at hs; split_ifs at hs with h1 h2 <;> first | omega | exact absurd rfl hs
    have hp : 0 < 2 * m := by omega
    obtain ⟨t0, q0, e0⟩ := τ_spec (f := f) hc hp
    by_contra hsd
    have hsd' : sideS f c 0 = false := by simpa using hsd
    have P0 := side_col 0 hp false hsd'
    simp only [colOf, Bool.false_eq_true, ↓reduceIte] at P0
    have hτ0 : τS f c 0 ≠ 0 := by intro h; rw [h] at P0; rw [P0] at hP0; simp at hP0
    have hnq : ¬ ((Pf f (τS f c 0 - 1)).2 = c ∨ (Pf f (τS f c 0 - 1)).2 = c + 1) := by
      intro q; have := cP_lt_of (show τS f c 0 - 1 < τS f c 0 by omega) q; omega
    have hA := Pf_adj hf (s := τS f c 0 - 1) (by omega)
    simp only at hA; rw [show τS f c 0 - 1 + 1 = τS f c 0 by omega, P0] at hA; simp only at hA
    obtain ⟨s, _, hs2, hs3⟩ := ivt' (fun s => (Pf f s).2) 0 (τS f c 0 - 1)
      (Pf_step hf _ _ (by omega)) (c + 1) (by first | omega | (simp only; omega)) (by first | omega | (simp only; omega)) (by omega)
    have := cP_lt_of (c := c) (f := f) (show s < τS f c 0 by omega) (Or.inr hs3)
    omega
  · -- vortex
    intro i hi
    have hV := hf.vort i c hi hc
    have hTeq : ∀ r cc (hr : r < m) (hcc : cc < n), Tm f r cc = (f.symm (⟨r, hr⟩, ⟨cc, hcc⟩)).val := by
      intro r cc hr hcc; simp [Tm, hr, hcc]
    rw [← hTeq i c (by omega) hc', ← hTeq i (c + 1) (by omega) hc, ← hTeq (i + 1) (c + 1) hi hc,
      ← hTeq (i + 1) c hi hc'] at hV
    show Vortex (cP f c (Tm f i (colOf c false))) (cP f c (Tm f i (colOf c true)))
      (cP f c (Tm f (i + 1) (colOf c true))) (cP f c (Tm f (i + 1) (colOf c false)))
    simp only [colOf, Bool.false_eq_true, if_false, if_true]
    refine (vortex_transfer_iff (cP f c) _ _ _ _ ?_).mpr hV
    intro x y hx _
    have qx : (Pf f x).2 = c ∨ (Pf f x).2 = c + 1 := by
      rcases hx with rfl | rfl | rfl | rfl
      · rw [Pf_Tm f (by omega) hc']; simp
      · rw [Pf_Tm f (by omega) hc]; simp
      · rw [Pf_Tm f hi hc]; simp
      · rw [Pf_Tm f hi hc']; simp
    exact cP_order qx

end Sound4

theorem valid_Phi {f : Fin (m * n) ≃ Fin m × Fin n} (hf : IsHW f) (hm : 0 < m) : Valid (Phi f) := by
  refine ⟨fun j => letterOK_Phi hf j, ?_, ?_, ?_⟩
  · intro hn
    refine ⟨fun r => ?_, ?_⟩
    · simp only [Phi, succT]
      split_ifs
      · unfold dirOf; split_ifs with h1 h2 <;> simp_all [Fin.lt_def]
      · simp
    · simp only [Phi, startT]
      split_ifs
      · unfold dirOf; split_ifs with h1 h2 <;> simp_all [Fin.lt_def]
      · simp
  · intro hn
    refine ⟨fun r => ?_, ?_⟩
    · simp only [Phi, succT]
      split_ifs
      · unfold dirOf; split_ifs with h1 h2
        · simp
        · simp
        · exfalso; rw [Fin.lt_def] at h2; simp only [Fin.ext_iff, Fin.val_mk] at h1 h2; omega
      · simp
    · simp only [Phi, startT]
      split_ifs
      · unfold dirOf; split_ifs with h1 h2
        · simp
        · simp
        · exfalso; rw [Fin.lt_def] at h2; simp only [Fin.ext_iff, Fin.val_mk] at h1 h2; omega
      · simp
  · intro j hj
    refine ⟨?_, ⟨(posS f j, sideS f j, prowS f j), pairOK_Phi hf hm hj⟩⟩
    have h0 : 0 < m * n := Nat.mul_pos hm (by omega)
    rw [start_Phi (by omega) h0, start_Phi hj h0]
    unfold STrans dirN
    by_cases h : j < (Pf f 0).2
    · left
      constructor
      · rw [if_neg (by omega), if_neg (by omega)]
      · split_ifs <;> first | omega | simp
    · right
      constructor
      · split_ifs <;> first | omega | simp
      · rw [if_neg (by omega), if_pos (by omega)]

end Whirl

namespace Whirl

/-! ## The bijection and the transfer matrix -/

variable {m n : ℕ}

/-- **Bijection.** For `m, n ≥ 1`, Hamiltonian whirlpools of size `m × n` correspond exactly to
accepted words of length `n` over the finite alphabet `Letter m`. -/
theorem card_HW_eq_card_words (hm : 0 < m) (hn : 0 < n) :
    Nat.card {f : Fin (m * n) ≃ Fin m × Fin n // IsHW f} =
      Nat.card {w : Fin n → Letter m // Valid w} := by
  let Ψ : {f : Fin (m * n) ≃ Fin m × Fin n // IsHW f} → {w : Fin n → Letter m // Valid w} :=
    fun f => ⟨Phi f.1, valid_Phi f.2 hm⟩
  have hinj : Function.Injective Ψ := by
    intro f g h
    have h' : Phi f.1 = Phi g.1 := congrArg Subtype.val h
    exact Subtype.ext (Phi_injective f.2 g.2 h')
  have hsurj : Function.Surjective Ψ := by
    intro w
    refine ⟨⟨fW hm hn w.2, isHW_fW hm hn w.2⟩, ?_⟩
    exact Subtype.ext (Phi_fW hm hn w.2)
  exact Nat.card_congr (Equiv.ofBijective Ψ ⟨hinj, hsurj⟩)

section Transfer
open Classical

variable {α : Type} [Fintype α] [DecidableEq α] (S E : α → Prop) (R : α → α → Prop)

/-- words of length `k+1` starting in `S`, with consecutive letters related by `R` -/
noncomputable def pre (k : ℕ) (b : α) : Finset (Fin (k + 1) → α) :=
  Finset.univ.filter (fun w => S (w 0) ∧ (∀ i : Fin k, R (w i.castSucc) (w i.succ)) ∧ w (Fin.last k) = b)

noncomputable def tm : Matrix α α ℤ := fun a b => if R a b then 1 else 0

lemma mem_pre {k : ℕ} {b : α} {w : Fin (k + 1) → α} :
    w ∈ pre S R k b ↔ S (w 0) ∧ (∀ i : Fin k, R (w i.castSucc) (w i.succ)) ∧ w (Fin.last k) = b := by
  simp [pre]

lemma pre_succ (k : ℕ) (b : α) :
    ((pre S R (k + 1) b).card : ℤ) = ∑ a, (if R a b then ((pre S R k a).card : ℤ) else 0) := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (k + 2) → α => w (Fin.last k).castSucc)
    (s := pre S R (k + 1) b) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with hR
  · congr 1
    apply Finset.card_nbij' (fun w => Fin.init w) (fun w => Fin.snoc w b)
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_filter, mem_pre] at hw
      rw [Finset.mem_coe, mem_pre]
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw
      refine ⟨by simpa [Fin.init] using h1, fun i => ?_, by simpa [Fin.init] using h4⟩
      have := h2 i.castSucc
      simpa [Fin.init] using this
    · intro w hw
      rw [Finset.mem_coe, mem_pre] at hw
      rw [Finset.mem_coe, Finset.mem_filter, mem_pre]
      beta_reduce
      obtain ⟨h1, h2, h3⟩ := hw
      refine ⟨⟨?_, fun i => ?_, by simp⟩, by simpa using h3⟩
      · have : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
        rw [this, Fin.snoc_castSucc]; exact h1
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · have := h2 j
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          simpa using this
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, h3]; exact hR
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_filter, mem_pre] at hw
      rw [← hw.1.2.2]; exact Fin.snoc_init_self w
    · intro w _; simp
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw ha
    rw [mem_pre] at hw
    obtain ⟨_, h2, h3⟩ := hw
    have := h2 (Fin.last k)
    rw [Fin.succ_last, h3, ha] at this
    exact hR this

lemma pre_eq_pow (k : ℕ) (b : α) :
    ((pre S R k b).card : ℤ) = ∑ a, ((pre S R 0 a).card : ℤ) * ((tm R) ^ k) a b := by
  induction k generalizing b with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pre_succ, pow_succ]
    simp only [Matrix.mul_apply, tm, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih c]
    split_ifs <;> simp [Finset.sum_mul, mul_assoc]

/-- number of accepted words of length `k+1` -/
noncomputable def nwords (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin (k + 1) → α =>
    S (w 0) ∧ (∀ i : Fin k, R (w i.castSucc) (w i.succ)) ∧ E (w (Fin.last k)))).card

lemma nwords_eq (k : ℕ) :
    (nwords S E R k : ℤ) = ∑ b, (if E b then ((pre S R k b).card : ℤ) else 0) := by
  unfold nwords
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (k + 1) → α => w (Fin.last k))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  push_cast
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with hE
  · congr 2
    ext w
    rw [mem_pre, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h4⟩; exact ⟨⟨h1, h2, by rw [h4]; exact hE⟩, h4⟩
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hE (hb ▸ hw.2.2)

/-- the count is a fixed linear functional of the `k`-th power of the transfer matrix -/
lemma nwords_eq_pow (k : ℕ) :
    (nwords S E R k : ℤ) = ∑ a, ∑ b, ((pre S R 0 a).card : ℤ) * ((tm R) ^ k) a b *
      (if E b then 1 else 0) := by
  rw [nwords_eq, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [pre_eq_pow]
  split_ifs <;> simp

/-- **Linear recurrence** (Cayley–Hamilton): the word counts satisfy a linear recurrence with
constant integer coefficients, of order the size of the alphabet. -/
theorem nwords_recurrence : ∃ (d : ℕ) (c : ℕ → ℤ), ∀ k,
    (nwords S E R (k + d) : ℤ) = ∑ i ∈ Finset.range d, c i * nwords S E R (k + i) := by
  set A := tm R
  set p := A.charpoly
  set d := Fintype.card α
  have hmon : p.Monic := Matrix.charpoly_monic A
  have hdeg : p.natDegree = d := Matrix.charpoly_natDegree_eq_dim A
  refine ⟨d, fun i => - p.coeff i, fun k => ?_⟩
  -- linear functional
  let Lm : Matrix α α ℤ →ₗ[ℤ] ℤ :=
    { toFun := fun M => ∑ a, ∑ b, ((pre S R 0 a).card : ℤ) * M a b * (if E b then 1 else 0)
      map_add' := by
        intro M N
        simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c M
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        ring }
  have hL : ∀ j, (nwords S E R j : ℤ) = Lm (A ^ j) := fun j => nwords_eq_pow S E R j
  have hCH : Polynomial.aeval A p = 0 := Matrix.aeval_self_charpoly A
  rw [Polynomial.aeval_eq_sum_range, hdeg] at hCH
  have h2 : ∑ i ∈ Finset.range (d + 1), p.coeff i • A ^ (k + i) = 0 := by
    have := congrArg (fun M => A ^ k * M) hCH
    simp only [Finset.mul_sum, mul_zero, Matrix.mul_smul, ← pow_add] at this
    exact this
  have h3 := congrArg Lm h2
  rw [map_sum, map_zero] at h3
  simp only [map_smul, smul_eq_mul] at h3
  rw [Finset.sum_range_succ] at h3
  have hc : p.coeff d = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
  rw [hc, one_mul, ← hL] at h3
  simp only [← hL] at h3
  rw [Finset.sum_congr rfl (fun i _ => by rw [neg_mul])]
  rw [Finset.sum_neg_distrib]
  linarith

end Transfer

end Whirl

namespace Whirl

/-- `H m n`: the number of Hamiltonian whirlpool permutations of size `m × n` -/
noncomputable def H (m n : ℕ) : ℕ := Nat.card {f : Fin (m * n) ≃ Fin m × Fin n // IsHW f}

variable {m : ℕ}

/-- start letters, transitions and final letters of the automaton -/
def SL (a : Letter m) : Prop := LetterOK a ∧ LeftOK a
def RL (a b : Letter m) : Prop := Compat a b ∧ LetterOK b
def EL (b : Letter m) : Prop := RightOK b

lemma valid_iff (k : ℕ) (w : Fin (k + 1) → Letter m) :
    Valid w ↔ SL (w 0) ∧ (∀ i : Fin k, RL (w i.castSucc) (w i.succ)) ∧ EL (w (Fin.last k)) := by
  have e0 : ∀ h : 0 < k + 1, (⟨0, h⟩ : Fin (k + 1)) = 0 := fun h => rfl
  have el : ∀ h : k + 1 - 1 < k + 1, (⟨k + 1 - 1, h⟩ : Fin (k + 1)) = Fin.last k :=
    fun h => Fin.ext (by simp)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1 0, by have := h2 (by omega); rwa [e0] at this⟩, fun i => ⟨?_, h1 _⟩, ?_⟩
    · have := h4 i.val (by omega)
      exact this
    · have := h3 (by omega); rwa [el] at this
  · rintro ⟨⟨s1, s2⟩, h2, h3⟩
    refine ⟨fun j => ?_, fun h => by rw [e0]; exact s2, fun h => by rw [el]; exact h3,
      fun j hj => (h2 ⟨j, by omega⟩).1⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · exact s1
    · exact (h2 i).2

open Classical in
lemma card_words_eq_nwords (k : ℕ) :
    Nat.card {w : Fin (k + 1) → Letter m // Valid w} = nwords (SL (m := m)) EL RL k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold nwords
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact valid_iff k w

/-- **Theorem 1 (Knuth's whirlpool problem (a), Hamiltonian case).** For every number of rows
`m ≥ 1`, the number `H m n` of Hamiltonian whirlpool permutations of size `m × n` satisfies a
linear recurrence in `n` with constant integer coefficients, valid for all `n ≥ 1`. -/
theorem H_linear_recurrence (hm : 0 < m) :
    ∃ (d : ℕ) (c : ℕ → ℤ), ∀ k : ℕ,
      (H m (k + 1 + d) : ℤ) = ∑ i ∈ Finset.range d, c i * (H m (k + 1 + i) : ℤ) := by
  obtain ⟨d, c, hrec⟩ := nwords_recurrence (SL (m := m)) EL RL
  refine ⟨d, c, fun k => ?_⟩
  have hH : ∀ j, (H m (j + 1) : ℤ) = nwords (SL (m := m)) EL RL j := by
    intro j
    unfold H
    rw [card_HW_eq_card_words hm (by omega), card_words_eq_nwords]
  rw [show k + 1 + d = (k + d) + 1 by ring, hH, hrec]
  apply Finset.sum_congr rfl
  intro i _
  rw [show k + 1 + i = (k + i) + 1 by ring, hH]

open Classical in
/-- the same count as a matrix power: `H m (k+1) = u · Aᵏ · v` for the transfer matrix `A` -/
theorem H_eq_matrix_power (hm : 0 < m) (k : ℕ) :
    (H m (k + 1) : ℤ) = ∑ a, ∑ b, ((pre (SL (m := m)) RL 0 a).card : ℤ) * ((tm (RL (m := m))) ^ k) a b *
      (if EL b then 1 else 0) := by
  unfold H
  rw [card_HW_eq_card_words hm (by omega), card_words_eq_nwords]
  exact nwords_eq_pow _ _ _ k

end Whirl
