import Fayers.Partition

/-!
# Hook lengths and beta-sets

The hook length of the node `(i, j)` of `λ` (0-based) is `arm + leg + 1`, where the arm is
`λ_i - j - 1` and the leg is the number of nodes of `λ` below `(i, j)` in column `j`.
A partition is an `(s, s+t, s+2t, …)`-core if no hook length is of the form `s + k t`.
We show that `λ` has a hook of length `h ≥ 1` exactly when some bead `b` of the beta-set has a
gap at `b - h`.
-/

open Finset Fayers

namespace F114

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable (l : Ptn)

/-- the length `λ'_j` of column `j` -/
noncomputable def conj (j : ℕ) : ℕ :=
  ((range (Nat.find l.fin)).filter (fun i => j < l.f i)).card

/-- the leg of the node `(i, j)`: the number of nodes below it in column `j` -/
noncomputable def leg (i j : ℕ) : ℕ :=
  ((range (Nat.find l.fin)).filter (fun i' => i < i' ∧ j < l.f i')).card

/-- the hook length `arm + leg + 1` of the node `(i, j)` -/
noncomputable def hook (i j : ℕ) : ℕ := (l.f i - j - 1) + leg l i j + 1

/-- `λ` is an `(s, s+t, s+2t, …)`-core: no node has hook length `s + k t`, `k ≥ 0`. -/
def IsCoreAP (s t : ℕ) (l : Ptn) : Prop :=
  ∀ i j, j < l.f i → ∀ k : ℕ, hook l i j ≠ s + k * t

variable {l}

lemma lt_N {i j : ℕ} (h : j < l.f i) : i < Nat.find l.fin := by
  by_contra h'; push Not at h'
  rw [l.eq_zero_of_ge (Nat.find_spec l.fin) h'] at h; omega

lemma ex_le (j : ℕ) : ∃ i, l.f i ≤ j := ⟨Nat.find l.fin, by rw [Nat.find_spec l.fin]; omega⟩

lemma lt_f_iff_find (j i : ℕ) : j < l.f i ↔ i < Nat.find (ex_le (l := l) j) := by
  constructor
  · intro h; by_contra h'; push Not at h'
    have := l.anti h'; have := Nat.find_spec (ex_le (l := l) j); omega
  · intro h; have := Nat.find_min (ex_le (l := l) j) h; omega

lemma conj_eq_find (j : ℕ) : conj l j = Nat.find (ex_le (l := l) j) := by
  unfold conj
  rw [show (range (Nat.find l.fin)).filter (fun i => j < l.f i) =
      range (Nat.find (ex_le (l := l) j)) by
    ext i; simp only [mem_filter, mem_range]
    rw [lt_f_iff_find j i]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩
      have : Nat.find (ex_le (l := l) j) ≤ Nat.find l.fin :=
        Nat.find_min' _ (by rw [Nat.find_spec l.fin]; omega)
      omega]
  exact card_range _

lemma lt_f_iff (j i : ℕ) : j < l.f i ↔ i < conj l j := by
  rw [conj_eq_find]; exact lt_f_iff_find j i

lemma conj_eq_of {j m : ℕ} (h : ∀ k, j < l.f k ↔ k < m) : conj l j = m := by
  have h' : ∀ k, k < conj l j ↔ k < m := fun k => (lt_f_iff j k).symm.trans (h k)
  rcases lt_trichotomy (conj l j) m with h1 | h1 | h1
  · exact absurd ((h' _).2 h1) (lt_irrefl _)
  · exact h1
  · exact absurd ((h' _).1 h1) (lt_irrefl _)

lemma leg_eq {i j : ℕ} (h : j < l.f i) : leg l i j = conj l j - i - 1 := by
  unfold leg
  rw [show (range (Nat.find l.fin)).filter (fun i' => i < i' ∧ j < l.f i') = Ioo i (conj l j) by
    ext i'; simp only [mem_filter, mem_range, mem_Ioo]
    rw [lt_f_iff j i']
    constructor
    · exact fun h => h.2
    · intro h2; refine ⟨?_, h2⟩; have := lt_N ((lt_f_iff j i').2 h2.2); exact this]
  rw [Nat.card_Ioo]

/-- the hook length as a difference of a bead and a gap -/
lemma hook_eq {i j : ℕ} (h : j < l.f i) :
    (hook l i j : ℤ) = l.beta i - ((j : ℤ) - conj l j) := by
  have hc := (lt_f_iff j i).1 h
  unfold hook; rw [leg_eq h]; unfold Ptn.beta; push_cast [Nat.sub_sub]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

lemma gap_not_mem (j : ℕ) : (j : ℤ) - conj l j ∉ l.B := by
  rintro ⟨i, hi⟩
  unfold Ptn.beta at hi
  have hc := lt_f_iff (l := l) j i
  by_cases h : i < conj l j
  · have := hc.2 h; omega
  · have : ¬ j < l.f i := fun h' => h (hc.1 h'); omega

lemma ex_below (y : ℤ) : ∃ k, l.beta k < y := by
  obtain ⟨N, hN⟩ := l.fin
  refine ⟨N + (-y).toNat, ?_⟩
  have := Int.self_le_toNat (-y)
  rw [l.beta_of_ge hN (by omega)]; push_cast; omega

lemma exists_node {i : ℕ} {y : ℤ} (hy : y ∉ l.B) (hlt : y < l.beta i) :
    ∃ j, j < l.f i ∧ (j : ℤ) - conj l j = y := by
  set i0 := Nat.find (ex_below (l := l) y) with hi0
  have hspec : l.beta i0 < y := Nat.find_spec (ex_below (l := l) y)
  have habove : ∀ k, k < i0 → y < l.beta k := by
    intro k hk
    have h1 : ¬ l.beta k < y := Nat.find_min (ex_below (l := l) y) hk
    have h2 : l.beta k ≠ y := fun h => hy ⟨k, h⟩
    omega
  have hii : i < i0 := by
    by_contra h; push Not at h
    have := l.beta_strictAnti.antitone h; omega
  have hge := l.beta_ge i0
  set j : ℕ := (y + i0).toNat with hj
  have hjz : (j : ℤ) = y + i0 := Int.toNat_of_nonneg (by omega)
  have hP : ∀ k, j < l.f k ↔ k < i0 := by
    intro k
    constructor
    · intro h; by_contra h'; push Not at h'
      have h1 := l.anti h'
      unfold Ptn.beta at hspec
      have : (l.f k : ℤ) ≤ l.f i0 := by exact_mod_cast h1
      have : (j : ℤ) < l.f k := by exact_mod_cast h
      omega
    · intro h
      have h1 := habove (i0 - 1) (by omega)
      have h2 := l.anti (show k ≤ i0 - 1 by omega)
      unfold Ptn.beta at h1
      have : (l.f (i0 - 1) : ℤ) ≤ l.f k := by exact_mod_cast h2
      have e : ((i0 - 1 : ℕ) : ℤ) = i0 - 1 := by push_cast [show 1 ≤ i0 by omega]; ring
      rw [e] at h1
      have : (j : ℤ) < l.f k := by omega
      exact_mod_cast this
  refine ⟨j, (hP i).2 hii, ?_⟩
  rw [conj_eq_of hP, hjz]; ring

/-- a hook of length `h ≥ 1` exists iff a bead has a gap `h` below it -/
lemma hook_iff {h : ℕ} (hh : 1 ≤ h) :
    (∃ i j, j < l.f i ∧ hook l i j = h) ↔ ∃ b ∈ l.B, b - h ∉ l.B := by
  constructor
  · rintro ⟨i, j, hj, hk⟩
    refine ⟨l.beta i, ⟨i, rfl⟩, ?_⟩
    have := hook_eq hj; rw [hk] at this
    rw [show l.beta i - h = (j : ℤ) - conj l j by omega]
    exact gap_not_mem j
  · rintro ⟨b, ⟨i, rfl⟩, hb⟩
    obtain ⟨j, hj, hy⟩ := exists_node (i := i) hb (by omega)
    refine ⟨i, j, hj, ?_⟩
    have := hook_eq hj
    rw [hy] at this; omega

/-- the core condition in terms of the beta-set -/
theorem isCoreAP_iff {s t : ℕ} (hs : 1 ≤ s) :
    IsCoreAP s t l ↔ ∀ b ∈ l.B, ∀ k : ℕ, b - (s + k * t : ℕ) ∈ l.B := by
  constructor
  · intro hc b hb k
    by_contra hn
    obtain ⟨i, j, hj, hk⟩ := (hook_iff (h := s + k * t) (by omega)).2 ⟨b, hb, hn⟩
    exact hc i j hj k hk
  · intro hc i j hj k hk
    obtain ⟨b, hb, hn⟩ := (hook_iff (h := s + k * t) (by omega)).1 ⟨i, j, hj, hk⟩
    exact hn (hc b hb k)

end F114
