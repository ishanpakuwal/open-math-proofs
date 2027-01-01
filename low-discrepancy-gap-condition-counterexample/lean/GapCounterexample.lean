import Mathlib

namespace GapLD

def A : Fin 3 → ℕ := ![2, 4, 5]

/-- appending colour `c` at position `l.length` is consistent with every earlier position of colour `c` -/
def okNew (l : List (Fin 3)) (c : Fin 3) : Bool :=
  (List.range l.length).all fun x =>
    (l.getD x 0 != c) ||
      (let d := l.length - x
       let k := ((l ++ [c]).drop (x + 1)).count c
       decide (A c * d ≤ 11 * k + A c) && decide (11 * k ≤ A c * d + A c))

def search : ℕ → List (Fin 3) → Bool
  | 0, _ => true
  | n + 1, l => [0, 1, 2].any fun c => okNew l c && search n (l ++ [c])

theorem search_eleven : search 11 [] = false := by decide +kernel

end GapLD

namespace GapLD

/-- the probabilities `(2/11, 4/11, 5/11)` -/
noncomputable def π3 : Fin 3 → ℝ := ![2 / 11, 4 / 11, 5 / 11]

lemma π3_eq (c : Fin 3) : π3 c = (A c : ℝ) / 11 := by
  fin_cases c <;> simp [π3, A]

lemma A_pos (c : Fin 3) : 0 < A c := by fin_cases c <;> simp [A]

def pre (g : ℕ → Fin 3) (j : ℕ) : List (Fin 3) := (List.range j).map g

lemma pre_succ (g : ℕ → Fin 3) (j : ℕ) : pre g (j + 1) = pre g j ++ [g j] := by
  simp [pre, List.range_succ]

lemma pre_length (g : ℕ → Fin 3) (j : ℕ) : (pre g j).length = j := by simp [pre]

lemma pre_getD (g : ℕ → Fin 3) {j x : ℕ} (h : x < j) : (pre g j).getD x 0 = g x := by
  simp [pre, List.getD_eq_getElem?_getD, h]

lemma search_true (g : ℕ → Fin 3) (N : ℕ) (hg : ∀ p < N, okNew (pre g p) (g p) = true) :
    ∀ r j, j + r = N → search r (pre g j) = true := by
  intro r
  induction r with
  | zero => intro j _; simp [search]
  | succ r ih =>
    intro j hj
    simp only [search, List.any_cons, List.any_nil, Bool.or_false]
    have h1 := hg j (by omega)
    have h2 := ih (j + 1) (by omega)
    rw [pre_succ] at h2
    rcases hc : g j with ⟨c, hc3⟩
    rw [hc] at h1 h2
    interval_cases c <;> simp_all

/-- count of colour `c` in positions `(x, p]` -/
lemma count_drop (g : ℕ → Fin 3) (c : Fin 3) (x : ℕ) :
    ∀ p, x < p → ((pre g (p + 1)).drop (x + 1)).count c =
      ((Finset.Ioc x p).filter (fun z => g z = c)).card := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base =>
    rw [pre_succ, List.drop_append_of_le_length (by simp [pre_length])]
    rw [show (Finset.Ioc x (x + 1)) = {x + 1} by
      ext z; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega]
    simp [pre, List.drop_eq_nil_of_le]
    by_cases h : g (x + 1) = c <;> simp [h, Finset.filter_singleton]
  | succ p hp ih =>
    rw [pre_succ, List.drop_append_of_le_length (by simp [pre_length]; omega), List.count_append, ih]
    rw [show Finset.Ioc x (p + 1) = insert (p + 1) (Finset.Ioc x p) by
      ext z; simp; omega]
    rw [Finset.filter_insert]
    by_cases h : g (p + 1) = c
    · simp [h]
    · simp [h]

/-- **Answer to the question of Angel–Holroyd–Martin–Propp** (arXiv 0910.1077, last section,
weak sense): for `π = (2/11, 4/11, 5/11)` there is no partition of the positive integers into
three sets `F_i = {f i 0 < f i 1 < ⋯}` such that the gap between the `m`th and `n`th elements of
`F_i` is within 1 of `(n - m)/π(i)` for all `n ≥ m`. -/
theorem no_gap_partition : ¬ ∃ f : Fin 3 → ℕ → ℕ,
    (∀ i, StrictMono (f i)) ∧
    (∀ x : ℕ, 0 < x → ∃! p : Fin 3 × ℕ, f p.1 p.2 = x) ∧
    (∀ i n, 0 < f i n) ∧
    (∀ i m n, m ≤ n → |((f i n : ℝ) - f i m) - ((n : ℝ) - m) / π3 i| ≤ 1) := by
  rintro ⟨f, hmono, hpart, _, hgap⟩
  classical
  choose P hP huniq using hpart
  let g : ℕ → Fin 3 := fun j => (P (j + 1) (Nat.succ_pos j)).1
  let ix : ℕ → ℕ := fun j => (P (j + 1) (Nat.succ_pos j)).2
  have hgf : ∀ j, f (g j) (ix j) = j + 1 := fun j => hP (j + 1) (Nat.succ_pos j)
  have hmem : ∀ j c, g j = c ↔ ∃ n, f c n = j + 1 := by
    intro j c; constructor
    · rintro rfl; exact ⟨_, hgf j⟩
    · rintro ⟨n, hn⟩
      have := huniq (j + 1) (Nat.succ_pos j) (c, n) hn
      simp only [g]; rw [← this]
  -- consistency of every prefix
  have hok : ∀ p < 11, okNew (pre g p) (g p) = true := by
    intro p _
    simp only [okNew, List.all_eq_true, List.mem_range, pre_length]
    intro x hx
    rw [pre_getD g hx]
    by_cases hxc : g x = g p
    · simp only [hxc, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
      set c := g p
      set m := ix x; set n := ix p
      have fm : f c m = x + 1 := by rw [← hgf x, hxc]
      have fn : f c n = p + 1 := hgf p
      have hmn : m < n := (hmono c).lt_iff_lt.mp (by rw [fm, fn]; omega)
      rw [← pre_succ, count_drop g c x p hx]
      have hcard : ((Finset.Ioc x p).filter (fun z => g z = c)).card = n - m := by
        rw [show (Finset.Ioc x p).filter (fun z => g z = c) =
            (Finset.Ioc m n).image (fun j => f c j - 1) by
          ext z
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, hmem]
          constructor
          · rintro ⟨⟨h1, h2⟩, j, hj⟩
            refine ⟨j, ⟨?_, ?_⟩, by omega⟩
            · exact (hmono c).lt_iff_lt.mp (by rw [fm, hj]; omega)
            · exact (hmono c).le_iff_le.mp (by rw [fn, hj]; omega)
          · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
            have a1 := (hmono c).lt_iff_lt.mpr h1
            have a2 := (hmono c).le_iff_le.mpr h2
            have a3 : 0 < f c j := by omega
            refine ⟨⟨by omega, by omega⟩, j, by omega⟩]
        rw [Finset.card_image_of_injOn, Nat.card_Ioc]
        intro a ha b hb hab
        simp only [Finset.coe_Ioc, Set.mem_Ioc] at ha hb
        have := (hmono c).lt_iff_lt.mpr ha.1
        have := (hmono c).lt_iff_lt.mpr hb.1
        exact (hmono c).injective (by simp only at hab; omega)
      rw [hcard]
      have hg := hgap c m n hmn.le
      rw [fm, fn, π3_eq, abs_le] at hg
      have hA : (0 : ℝ) < A c := by exact_mod_cast A_pos c
      have e : ((n : ℝ) - m) / ((A c : ℝ) / 11) = 11 * ((n : ℝ) - m) / A c := by
        field_simp
      rw [e] at hg
      obtain ⟨h1, h2⟩ := hg
      push_cast at h1 h2
      set t := 11 * ((n : ℝ) - m) / A c with htdef
      have ht : t * A c = 11 * ((n : ℝ) - m) := by rw [htdef]; field_simp
      have k1 : (A c : ℝ) * ((p : ℝ) - x) ≤ 11 * ((n : ℝ) - m) + A c := by
        have := mul_le_mul_of_nonneg_right (show (p : ℝ) - x - 1 ≤ t by linarith) hA.le
        rw [ht] at this; linarith
      have k2 : 11 * ((n : ℝ) - m) ≤ (A c : ℝ) * ((p : ℝ) - x) + A c := by
        have := mul_le_mul_of_nonneg_right (show t ≤ (p : ℝ) - x + 1 by linarith) hA.le
        rw [ht] at this; linarith
      have cp : ((p - x : ℕ) : ℝ) = (p : ℝ) - x := by rw [Nat.cast_sub hx.le]
      have cn : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub hmn.le]
      constructor
      · have : ((A c * (p - x) : ℕ) : ℝ) ≤ ((11 * (n - m) + A c : ℕ) : ℝ) := by
          push_cast [cp, cn]; linarith
        exact_mod_cast this
      · have : ((11 * (n - m) : ℕ) : ℝ) ≤ ((A c * (p - x) + A c : ℕ) : ℝ) := by
          push_cast [cp, cn]; linarith
        exact_mod_cast this
    · simp [hxc]
  have := search_true g 11 hok 11 0 rfl
  simp [pre] at this
  rw [search_eleven] at this
  exact absurd this (by decide)

end GapLD

#print axioms GapLD.no_gap_partition
