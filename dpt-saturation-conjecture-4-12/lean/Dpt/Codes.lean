import Mathlib
import Dpt.Sound
/-! Bit codes of row vectors, relabelling of coordinates, and the contradiction for code sets. -/
namespace Dpt

def encL : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (encL l)

lemma testBit_encL : ∀ (l : List Bool) (i : ℕ), (encL l).testBit i = l.getD i false
  | [], i => by simp [encL]
  | b :: l, 0 => by simp [encL, Nat.testBit_bit_zero]
  | b :: l, i + 1 => by simp [encL, Nat.testBit_bit_succ, testBit_encL l i]

lemma encL_lt : ∀ l : List Bool, encL l < 2 ^ l.length
  | [] => by simp [encL]
  | b :: l => by
    show Nat.bit b (encL l) < 2 ^ (l.length + 1)
    exact Nat.bit_lt_two_pow_succ_iff.mpr (encL_lt l)

lemma testBit_encL_ofFn {m : ℕ} (f : Fin m → Bool) (i : ℕ) :
    (encL (List.ofFn f)).testBit i = if h : i < m then f ⟨i, h⟩ else false := by
  rw [testBit_encL]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

lemma encL_ofFn_lt {m : ℕ} (f : Fin m → Bool) : encL (List.ofFn f) < 2 ^ m := by
  simpa using encL_lt (List.ofFn f)

/-- relabel coordinates: new coordinate `i` is old coordinate `σ i` -/
def permC (m : ℕ) (σ : ℕ → ℕ) (x : ℕ) : ℕ := encL (List.ofFn fun i : Fin m => x.testBit (σ i))

lemma testBit_permC {m : ℕ} (σ : ℕ → ℕ) (x : ℕ) {i : ℕ} (hi : i < m) :
    (permC m σ x).testBit i = x.testBit (σ i) := by
  simp [permC, testBit_encL_ofFn, hi]

lemma permC_inj {m : ℕ} {σ : ℕ → ℕ} (hσ : ∀ j < m, ∃ i < m, σ i = j) {x y : ℕ}
    (hx : x < 2 ^ m) (hy : y < 2 ^ m) (h : permC m σ x = permC m σ y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < m
  · obtain ⟨i, hi, rfl⟩ := hσ j hj
    rw [← testBit_permC σ x hi, ← testBit_permC σ y hi, h]
  · replace hj : m ≤ j := Nat.le_of_not_lt hj
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hj)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hj))]

lemma pat_permC {m : ℕ} (σ : ℕ → ℕ) (a b c : ℕ) {i : ℕ} (hi : i < m) :
    pat (permC m σ a) (permC m σ b) (permC m σ c) i = pat a b c (σ i) := by
  simp [pat, testBit_permC σ _ hi]

theorem valid_permC {m : ℕ} {σ : ℕ → ℕ} (hσ1 : ∀ i < m, σ i < m) (hσ2 : ∀ j < m, ∃ i < m, σ i = j)
    {X : Finset ℕ} (hV : Valid m X) : Valid m (X.image (permC m σ)) := by
  have inj : ∀ x ∈ X, ∀ y ∈ X, permC m σ x = permC m σ y → x = y :=
    fun x hx y hy h => permC_inj hσ2 (hV.lt x hx) (hV.lt y hy) h
  have ne : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → permC m σ x ≠ permC m σ y :=
    fun x hx y hy hne h => hne (inj x hx y hy h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    exact encL_ofFn_lt _
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i0, hi0, j0, hj0, hne⟩ := hV.nc y hy
    obtain ⟨i, hi, rfl⟩ := hσ2 i0 hi0
    obtain ⟨j, hj, rfl⟩ := hσ2 j0 hj0
    exact ⟨i, hi, j, hj, by rw [testBit_permC σ y hi, testBit_permC σ y hj]; exact hne⟩
  · intro a' ha' b' hb' c' hc' h1 h2 h3
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have h1' : a ≠ b := fun h => h1 (h ▸ rfl)
    have h2' : b ≠ c := fun h => h2 (h ▸ rfl)
    have h3' : a ≠ c := fun h => h3 (h ▸ rfl)
    obtain ⟨p, hp, hmiss⟩ := hV.ff a ha b hb c hc h1' h2' h3'
    exact ⟨p, hp, fun i hi => by rw [pat_permC σ a b c hi]; exact hmiss (σ i) (hσ1 i hi)⟩
  · intro v' hv' i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    have hflip : ∀ w ∈ X, flipT (permC m σ v) i (permC m σ w) = flipT v (σ i) w := by
      intro w hw
      by_cases hwv : w = v
      · subst hwv; simp [flipT, testBit_permC σ w hi]
      · have : permC m σ w ≠ permC m σ v := ne w hw v hv hwv
        simp [flipT, hwv, this, testBit_permC σ w hi]
    rcases hV.flip v hv (σ i) (hσ1 i hi) with ⟨k, hk, hcol⟩ | ⟨a, ha, b, hb, c, hc, h1, h2, h3, hH⟩
    · obtain ⟨k', hk', rfl⟩ := hσ2 k hk
      left
      refine ⟨k', hk', fun w' hw' => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
      rw [hflip w hw, hcol w hw, testBit_permC σ w hk']
    · right
      refine ⟨permC m σ a, Finset.mem_image_of_mem _ ha, permC m σ b, Finset.mem_image_of_mem _ hb,
        permC m σ c, Finset.mem_image_of_mem _ hc, ne a ha b hb h1, ne b hb c hc h2, ne a ha c hc h3,
        fun p hp => ?_⟩
      rcases hH p hp with ⟨j, hj, hpj⟩ | h
      · obtain ⟨j', hj', rfl⟩ := hσ2 j hj
        exact Or.inl ⟨j', hj', by rw [pat_permC σ a b c hj', hpj]⟩
      · right; rw [hflip a ha, hflip b hb, hflip c hc]; exact h

/-- a relabelling sending `0,1,2,3` to four given distinct coordinates -/
lemma exists_relabel {m j1 j2 j3 j4 : ℕ} (h1 : j1 < m) (h2 : j2 < m) (h3 : j3 < m) (h4 : j4 < m)
    (hd : [j1, j2, j3, j4].Nodup) :
    ∃ σ : ℕ → ℕ, (∀ i < m, σ i < m) ∧ (∀ j < m, ∃ i < m, σ i = j) ∧
      σ 0 = j1 ∧ σ 1 = j2 ∧ σ 2 = j3 ∧ σ 3 = j4 := by
  set L : List ℕ := [j1, j2, j3, j4] ++ (List.range m).filter (fun i => i ∉ [j1, j2, j3, j4]) with hL
  have hLm : ∀ x ∈ L, x < m := by
    intro x hx
    simp only [hL, List.mem_append, List.mem_filter, List.mem_range] at hx
    rcases hx with hx | ⟨hx, -⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · exact hx
  have hnd : L.Nodup := by
    rw [hL, List.nodup_append]
    refine ⟨hd, (List.nodup_range).filter _, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hy
    exact hy.2 hx
  have hlen : L.length ≤ m := by
    rw [← List.toFinset_card_of_nodup hnd]
    calc L.toFinset.card ≤ (Finset.range m).card := by
          apply Finset.card_le_card
          intro x hx
          simpa using hLm x (List.mem_toFinset.mp hx)
      _ = m := Finset.card_range m
  have m0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) h1
  refine ⟨fun i => L.getD i 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.getD_eq_getElem?_getD]
    by_cases hi' : i < L.length
    · simp only [List.getElem?_eq_getElem hi', Option.getD_some]
      exact hLm _ (List.getElem_mem hi')
    · simp [hi', m0]
  · intro j hj
    have hjL : j ∈ L := by
      simp only [hL, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
      by_cases hj' : j ∈ [j1, j2, j3, j4]
      · exact Or.inl hj'
      · exact Or.inr ⟨hj, hj'⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hjL
    refine ⟨i, lt_of_lt_of_le hi hlen, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  all_goals simp [hL]

end Dpt
