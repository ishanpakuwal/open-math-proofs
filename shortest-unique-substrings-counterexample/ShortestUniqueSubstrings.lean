import Mathlib
set_option linter.deprecated false

namespace SUS

def sub (S : List ℕ) (i L : ℕ) : List ℕ := (S.drop i).take L

def occ (S : List ℕ) (i L : ℕ) : ℕ :=
  ((Finset.range (S.length + 1 - L)).filter (fun k => sub S k L = sub S i L)).card

def G : List ℕ := [0,0,1,0,0,0,0,1]

def mid : ℕ → List ℕ
  | 0 => []
  | t+1 => mid t ++ [1, 3 + t]

def S (t k : ℕ) : List ℕ := G ++ [2] ++ mid t ++ List.replicate k 1

lemma mid_length (t : ℕ) : (mid t).length = 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [mid, ih]; ring

lemma S_length (t k : ℕ) : (S t k).length = 9 + 2 * t + k := by
  simp [S, G, mid_length]; ring

lemma mid_get (t m : ℕ) (hm : m < 2 * t) :
    (mid t)[m]? = some (if m % 2 = 0 then 1 else 3 + m / 2) := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [mid]
    by_cases h : m < 2 * t
    · rw [List.getElem?_append_left (by rw [mid_length]; exact h)]; exact ih h
    · rw [List.getElem?_append_right (by rw [mid_length]; omega), mid_length]
      have : m - 2 * t = 0 ∨ m - 2 * t = 1 := by omega
      rcases this with h1 | h1 <;> rw [h1]
      · simp; omega
      · simp; split_ifs <;> omega

/-- value of `S t k` at position `m` -/
def v (t k m : ℕ) : Option ℕ :=
  if m < 8 then G[m]? else if m = 8 then some 2
  else if m < 9 + 2 * t then some (if (m - 9) % 2 = 0 then 1 else 3 + (m - 9) / 2)
  else if m < 9 + 2 * t + k then some 1 else none

lemma S_get (t k m : ℕ) : (S t k)[m]? = v t k m := by
  unfold S v
  by_cases h1 : m < 8
  · rw [if_pos h1, List.append_assoc, List.append_assoc, List.getElem?_append_left (by simp [G]; omega)]
  rw [if_neg h1]
  by_cases h2 : m = 8
  · subst h2; simp [G]
  rw [if_neg h2]
  have e : G ++ [2] ++ mid t ++ List.replicate k 1 = (G ++ [2]) ++ (mid t ++ List.replicate k 1) := by simp
  rw [e, List.getElem?_append_right (by simp [G]; omega)]
  have hl : (G ++ [2]).length = 9 := by simp [G]
  rw [hl]
  by_cases h3 : m < 9 + 2 * t
  · rw [if_pos h3, List.getElem?_append_left (by rw [mid_length]; omega), mid_get t _ (by omega)]
  rw [if_neg h3, List.getElem?_append_right (by rw [mid_length]; omega), mid_length]
  by_cases h4 : m < 9 + 2 * t + k
  · rw [if_pos h4, List.getElem?_replicate]; split_ifs <;> first | rfl | omega
  · rw [if_neg h4, List.getElem?_replicate]; split_ifs <;> first | rfl | omega


lemma sub_get (S : List ℕ) (i L o : ℕ) : (sub S i L)[o]? = if o < L then S[i + o]? else none := by
  unfold sub; rw [List.getElem?_take]; split_ifs <;> simp [List.getElem?_drop]

lemma sub_eq_of (S : List ℕ) (i k L : ℕ) (h : ∀ o < L, S[k + o]? = S[i + o]?) :
    sub S k L = sub S i L := by
  apply List.ext_getElem?; intro o
  rw [sub_get, sub_get]; split_ifs with ho
  · exact h o ho
  · rfl

lemma get_of_sub_eq (S : List ℕ) (i k L o : ℕ) (h : sub S k L = sub S i L) (ho : o < L) :
    S[k + o]? = S[i + o]? := by
  have := congrArg (fun l => l[o]?) h; simp only [sub_get, if_pos ho] at this; exact this

lemma occ_one (S : List ℕ) (i L : ℕ) (hiL : i + L ≤ S.length)
    (hconf : ∀ k, k + L ≤ S.length → sub S k L = sub S i L → k = i) : occ S i L = 1 := by
  unfold occ; rw [Finset.card_eq_one]; refine ⟨i, ?_⟩
  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, he⟩; exact hconf k (by omega) he
  · rintro rfl; exact ⟨by omega, rfl⟩

lemma occ_one_letter (S : List ℕ) (i L r x : ℕ) (hiL : i + L ≤ S.length) (hr1 : i ≤ r) (hr2 : r < i + L)
    (hx : S[r]? = some x) (hu : ∀ m, S[m]? = some x → m = r) : occ S i L = 1 := by
  apply occ_one S i L hiL; intro k hk he
  have := get_of_sub_eq S i k L (r - i) he (by omega)
  rw [show i + (r - i) = r by omega, hx] at this
  have := hu _ this; omega

lemma two_le_occ (S : List ℕ) (i L a b : ℕ) (hab : a ≠ b) (ha : a + L ≤ S.length) (hb : b + L ≤ S.length)
    (hea : sub S a L = sub S i L) (heb : sub S b L = sub S i L) : 2 ≤ occ S i L := by
  unfold occ
  have : ({a, b} : Finset ℕ) ⊆ (Finset.range (S.length + 1 - L)).filter (fun k => sub S k L = sub S i L) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Finset.mem_filter, *] <;> omega
  have h2 := Finset.card_le_card this
  rwa [Finset.card_pair hab] at h2


lemma G_get (m : ℕ) (h : m < 8) : G[m]? = some 0 ∨ G[m]? = some 1 := by
  interval_cases m <;> simp [G]

lemma v_two (t k m : ℕ) (h : v t k m = some 2) : m = 8 := by
  unfold v at h
  by_cases h1 : m < 8
  · rw [if_pos h1] at h; rcases G_get m h1 with e | e <;> rw [e] at h <;> simp at h
  rw [if_neg h1] at h
  split_ifs at h <;> first | omega | (simp at h; omega) | simp at h

lemma v_sep (t k j m : ℕ) (h : v t k m = some (3 + j)) : m = 10 + 2 * j := by
  unfold v at h
  by_cases h1 : m < 8
  · rw [if_pos h1] at h; rcases G_get m h1 with e | e <;> rw [e] at h <;> simp at h <;> omega
  rw [if_neg h1] at h
  split_ifs at h <;> first | omega | (simp at h; omega) | simp at h

lemma v_sep_at (t k j : ℕ) (hj : j < t) : v t k (10 + 2 * j) = some (3 + j) := by
  unfold v; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rw [if_neg (by omega)]; congr 1; omega

lemma v_zero (t k m : ℕ) (h : v t k m = some 0) : m < 8 := by
  unfold v at h
  by_cases h1 : m < 8
  · exact h1
  rw [if_neg h1] at h
  split_ifs at h <;> first | omega | (simp at h; omega) | simp at h

lemma v_tail (t k m : ℕ) (h1 : 9 + 2 * t ≤ m) (h2 : m < 9 + 2 * t + k) : v t k m = some 1 := by
  unfold v; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]

lemma v_mid_one (t k j : ℕ) (hj : j < t) : v t k (9 + 2 * j) = some 1 := by
  unfold v; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]

/-- no two consecutive 1's before the tail -/
lemma v_no11 (t k m : ℕ) (hm : m + 1 < 9 + 2 * t) (h : v t k m = some 1) : v t k (m + 1) ≠ some 1 := by
  intro h'
  unfold v at h h'
  by_cases a : m < 7
  · rw [if_pos (by omega)] at h h'; interval_cases m <;> simp [G] at h h'
  by_cases b : m = 7
  · subst b; simp at h'
  by_cases c : m = 8
  · subst c; simp at h
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at h h'
  split_ifs at h h' <;> first | omega | (simp at h; omega) | (simp at h'; omega) | simp at h | simp at h'


/-! ## Point SUSs -/

/-- `S[i, i+L)` is a shortest unique substring (SUS) for position `p`: it occurs exactly once,
its occurrence contains `p`, and every shorter substring containing `p` occurs at least twice. -/
def IsSUS (S : List ℕ) (p i L : ℕ) : Prop :=
  0 < L ∧ i + L ≤ S.length ∧ i ≤ p ∧ p < i + L ∧ occ S i L = 1 ∧
  ∀ i' < p + 1, ∀ L' < L, i' + L' ≤ S.length → p < i' + L' → 2 ≤ occ S i' L'

instance (S : List ℕ) (p i L : ℕ) : Decidable (IsSUS S p i L) := by
  unfold IsSUS; infer_instance

/-- the set of all point SUSs of `S`, as intervals `(start, length)` -/
def PS (S : List ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range S.length) ×ˢ (Finset.range (S.length + 1))).filter
    (fun x => ∃ p ∈ Finset.range S.length, IsSUS S p x.1 x.2)

lemma mem_PS {S : List ℕ} {p i L : ℕ} (h : IsSUS S p i L) : (i, L) ∈ PS S := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := id h
  simp only [PS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, p, by omega, h⟩

/-! ## The family -/

def P : List ℕ := G ++ [2]

lemma S_eq (t k : ℕ) : S t k = P ++ (mid t ++ List.replicate k 1) := by simp [S, P]

lemma sub_prefix (t k a L : ℕ) (h : a + L ≤ 9) : sub (S t k) a L = sub P a L := by
  rw [S_eq]; unfold sub
  have hP : P.length = 9 := by simp [P, G]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

lemma Sg (t k m : ℕ) : (S t k)[m]? = v t k m := S_get t k m

/-- the base intervals, confined to `G` -/
lemma base_conf (t k i L o0 : ℕ) (hiL : i + L ≤ 8) (ho0 : o0 < L) (h0 : G[i + o0]? = some 0)
    (hP : ∀ k' ∈ Finset.range 9, k' + L ≤ 8 → sub P k' L = sub P i L → k' = i) : occ (S t k) i L = 1 := by
  apply occ_one _ _ _ (by rw [S_length]; omega)
  intro k' hk' he
  have hk8 : k' + L ≤ 8 := by
    by_contra hc
    by_cases h8 : k' ≤ 8
    · have := get_of_sub_eq _ i k' L (8 - k') he (by omega)
      rw [show k' + (8 - k') = 8 by omega, Sg, Sg] at this
      have e2 : v t k 8 = some 2 := by simp [v]
      rw [e2] at this
      have hv : v t k (i + (8 - k')) = G[i + (8 - k')]? := by unfold v; rw [if_pos (by omega)]
      rw [hv] at this
      rcases G_get (i + (8 - k')) (by omega) with e | e <;> rw [e] at this <;> simp at this
    · have := get_of_sub_eq _ i k' L o0 he ho0
      rw [Sg, Sg] at this
      have hv : v t k (i + o0) = G[i + o0]? := by unfold v; rw [if_pos (by omega)]
      rw [hv, h0] at this
      have := v_zero t k _ this; omega
  rw [sub_prefix t k k' L (by omega), sub_prefix t k i L (by omega)] at he
  exact hP k' (Finset.mem_range.2 (by omega)) hk8 he

lemma base_min (t k p L : ℕ) (hpL : p + L ≤ 9)
    (hP : ∀ i' ∈ Finset.range (p + 1), ∀ L' ∈ Finset.range L, p < i' + L' →
      ∃ a ∈ Finset.range 9, ∃ b ∈ Finset.range 9, a ≠ b ∧ a + L' ≤ 9 ∧ b + L' ≤ 9 ∧
      sub P a L' = sub P i' L' ∧ sub P b L' = sub P i' L') :
    ∀ i' < p + 1, ∀ L' < L, i' + L' ≤ (S t k).length → p < i' + L' → 2 ≤ occ (S t k) i' L' := by
  intro i' hi' L' hL' _ hp
  obtain ⟨a, -, b, -, hab, ha', hb', hea, heb⟩ :=
    hP i' (Finset.mem_range.2 hi') L' (Finset.mem_range.2 hL') hp
  rw [← sub_prefix t k a L' ha', ← sub_prefix t k i' L' (by omega)] at hea
  rw [← sub_prefix t k b L' hb', ← sub_prefix t k i' L' (by omega)] at heb
  exact two_le_occ _ _ _ a b hab (by rw [S_length]; omega) (by rw [S_length]; omega) hea heb

lemma two_unique (t k m : ℕ) (h : (S t k)[m]? = some 2) : m = 8 := v_two t k m (by rw [← Sg]; exact h)

lemma S8 (t k : ℕ) : (S t k)[8]? = some 2 := by rw [Sg]; simp [v]

/-- a base interval confined to `G` -/
lemma base_sus_conf (t k p i L o0 : ℕ) (hL : 0 < L) (hiL : i + L ≤ 8) (hip : i ≤ p) (hpi : p < i + L)
    (hpL : p + L ≤ 9) (ho0 : o0 < L) (h0 : G[i + o0]? = some 0)
    (hP : ∀ k' ∈ Finset.range 9, k' + L ≤ 8 → sub P k' L = sub P i L → k' = i)
    (hM : ∀ i' ∈ Finset.range (p + 1), ∀ L' ∈ Finset.range L, p < i' + L' →
      ∃ a ∈ Finset.range 9, ∃ b ∈ Finset.range 9, a ≠ b ∧ a + L' ≤ 9 ∧ b + L' ≤ 9 ∧
      sub P a L' = sub P i' L' ∧ sub P b L' = sub P i' L') : IsSUS (S t k) p i L :=
  ⟨hL, by rw [S_length]; omega, hip, hpi, base_conf t k i L o0 hiL ho0 h0 hP, base_min t k p L hpL hM⟩

/-- a base interval containing the letter `2` at position 8 -/
lemma base_sus_two (t k p i L : ℕ) (hL : 0 < L) (hiL : i + L = 9) (hip : i = p)
    (hM : ∀ i' ∈ Finset.range (p + 1), ∀ L' ∈ Finset.range L, p < i' + L' →
      ∃ a ∈ Finset.range 9, ∃ b ∈ Finset.range 9, a ≠ b ∧ a + L' ≤ 9 ∧ b + L' ≤ 9 ∧
      sub P a L' = sub P i' L' ∧ sub P b L' = sub P i' L') : IsSUS (S t k) p i L :=
  ⟨hL, by rw [S_length]; omega, by omega, by omega,
    occ_one_letter _ i L 8 2 (by rw [S_length]; omega) (by omega) (by omega) (S8 t k) (two_unique t k),
    base_min t k p L (by omega) hM⟩

lemma base_all (t k : ℕ) :
    IsSUS (S t k) 0 0 4 ∧ IsSUS (S t k) 1 1 3 ∧ IsSUS (S t k) 2 2 2 ∧ IsSUS (S t k) 4 2 3 ∧
    IsSUS (S t k) 5 2 4 ∧ IsSUS (S t k) 5 3 4 ∧ IsSUS (S t k) 5 4 4 ∧ IsSUS (S t k) 5 5 4 ∧
    IsSUS (S t k) 6 6 3 ∧ IsSUS (S t k) 7 7 2 ∧ IsSUS (S t k) 8 8 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact base_sus_conf t k 0 0 4 0 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by decide) (by decide)
  · exact base_sus_conf t k 1 1 3 0 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by decide) (by decide)
  · exact base_sus_conf t k 2 2 2 1 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by decide) (by decide)
  · exact base_sus_conf t k 4 2 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by decide) (by decide)
  · exact base_sus_conf t k 5 2 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by decide) (by decide)
  · exact base_sus_conf t k 5 3 4 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by decide) (by decide)
  · exact base_sus_conf t k 5 4 4 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by decide) (by decide)
  · exact base_sus_two t k 5 5 4 (by norm_num) (by norm_num) rfl (by decide)
  · exact base_sus_two t k 6 6 3 (by norm_num) (by norm_num) rfl (by decide)
  · exact base_sus_two t k 7 7 2 (by norm_num) (by norm_num) rfl (by decide)
  · exact base_sus_two t k 8 8 1 (by norm_num) (by norm_num) rfl (by decide)


/-! ## Separators, middle and tail -/

/-- the letter at position `8 + 2 j` (a separator) -/
def sepv (j : ℕ) : ℕ := if j = 0 then 2 else 2 + j

lemma sep_get (t k j : ℕ) (hj : j ≤ t) : (S t k)[8 + 2 * j]? = some (sepv j) := by
  rw [Sg]; unfold sepv
  by_cases h0 : j = 0
  · subst h0; simp [v]
  · rw [if_neg h0]; have := v_sep_at t k (j - 1) (by omega)
    rw [show 10 + 2 * (j - 1) = 8 + 2 * j by omega, show 3 + (j - 1) = 2 + j by omega] at this
    exact this

lemma sep_unique (t k j m : ℕ) (h : (S t k)[m]? = some (sepv j)) : m = 8 + 2 * j := by
  rw [Sg] at h; unfold sepv at h
  by_cases h0 : j = 0
  · subst h0; simp at h; have := v_two t k m h; omega
  · rw [if_neg h0, show 2 + j = 3 + (j - 1) by omega] at h
    have := v_sep t k (j - 1) m h; omega

lemma one_at_two (t k : ℕ) : (S t k)[2]? = some 1 := by rw [Sg]; simp [v, G]

lemma occ_mid_one (t k j : ℕ) (hj : j < t) : 2 ≤ occ (S t k) (9 + 2 * j) 1 := by
  apply two_le_occ _ _ _ 2 (9 + 2 * j) (by omega) (by rw [S_length]; omega) (by rw [S_length]; omega)
  · apply sub_eq_of; intro o ho
    subst_vars; rw [show o = 0 by omega]; simp only [add_zero]; rw [one_at_two, Sg, v_mid_one t k j hj]
  · rfl

lemma mid_sus1 (t k j : ℕ) (hj : j < t) : IsSUS (S t k) (9 + 2 * j) (8 + 2 * j) 2 := by
  refine ⟨by norm_num, by rw [S_length]; omega, by omega, by omega, ?_, ?_⟩
  · exact occ_one_letter _ _ _ (8 + 2 * j) (sepv j) (by rw [S_length]; omega) le_rfl (by omega)
      (sep_get t k j (by omega)) (sep_unique t k j)
  · intro i' hi' L' hL' _ hp
    have : L' = 1 ∧ i' = 9 + 2 * j := by omega
    rw [this.1, this.2]; exact occ_mid_one t k j hj

lemma mid_sus2 (t k j : ℕ) (hj : j < t) : IsSUS (S t k) (9 + 2 * j) (9 + 2 * j) 2 := by
  refine ⟨by norm_num, by rw [S_length]; omega, le_rfl, by omega, ?_, ?_⟩
  · have h1 := sep_get t k (j + 1) (by omega)
    rw [show 8 + 2 * (j + 1) = 10 + 2 * j by omega] at h1
    exact occ_one_letter _ _ _ (10 + 2 * j) (sepv (j + 1)) (by rw [S_length]; omega) (by omega) (by omega)
      h1 (fun m hm => by have := sep_unique t k (j + 1) m hm; omega)
  · intro i' hi' L' hL' _ hp
    have : L' = 1 ∧ i' = 9 + 2 * j := by omega
    rw [this.1, this.2]; exact occ_mid_one t k j hj

lemma mid_sus3 (t k j : ℕ) (hj : j < t) : IsSUS (S t k) (10 + 2 * j) (10 + 2 * j) 1 := by
  refine ⟨by norm_num, by rw [S_length]; omega, le_rfl, by omega, ?_, ?_⟩
  · have h1 := sep_get t k (j + 1) (by omega)
    rw [show 8 + 2 * (j + 1) = 10 + 2 * j by omega] at h1
    exact occ_one_letter _ _ _ (10 + 2 * j) (sepv (j + 1)) (by rw [S_length]; omega) le_rfl (by omega)
      h1 (fun m hm => by have := sep_unique t k (j + 1) m hm; omega)
  · intro i' hi' L' hL' _ hp; omega

lemma tail_one (t k m : ℕ) (h1 : 9 + 2 * t ≤ m) (h2 : m < 9 + 2 * t + k) : (S t k)[m]? = some 1 := by
  rw [Sg]; exact v_tail t k m h1 h2

/-- two blocks inside the tail are equal -/
lemma tail_sub (t k a b L : ℕ) (ha : 9 + 2 * t ≤ a) (hb : 9 + 2 * t ≤ b) (ha' : a + L ≤ 9 + 2 * t + k)
    (hb' : b + L ≤ 9 + 2 * t + k) : sub (S t k) a L = sub (S t k) b L := by
  apply sub_eq_of; intro o ho
  rw [tail_one t k _ (by omega) (by omega), tail_one t k _ (by omega) (by omega)]

lemma tail_occ (t k i' L' : ℕ) (hi : 9 + 2 * t ≤ i') (hi' : i' + L' ≤ 9 + 2 * t + k) (hL : L' < k) :
    2 ≤ occ (S t k) i' L' :=
  two_le_occ _ _ _ (9 + 2 * t) (10 + 2 * t) (by omega) (by rw [S_length]; omega) (by rw [S_length]; omega)
    (tail_sub t k _ _ _ le_rfl hi (by omega) hi') (tail_sub t k _ _ _ (by omega) hi (by omega) hi')

/-- the SUS `x b^(s+1)` for the tail position at offset `s + 1` -/
lemma tail_sus1 (t k s : ℕ) (hs : s + 2 ≤ k) :
    IsSUS (S t k) (8 + 2 * t + (s + 1)) (8 + 2 * t) (s + 2) := by
  refine ⟨by omega, by rw [S_length]; omega, by omega, by omega, ?_, ?_⟩
  · exact occ_one_letter _ _ _ (8 + 2 * t) (sepv t) (by rw [S_length]; omega) le_rfl (by omega)
      (sep_get t k t le_rfl) (sep_unique t k t)
  · intro i' hi' L' hL' hl hp
    rw [S_length] at hl
    exact tail_occ t k i' L' (by omega) (by omega) (by omega)

/-- the SUS `b^k` for the last position -/
lemma tail_sus2 (t k : ℕ) (hk : 2 ≤ k) : IsSUS (S t k) (8 + 2 * t + k) (9 + 2 * t) k := by
  refine ⟨by omega, by rw [S_length], by omega, by omega, ?_, ?_⟩
  · apply occ_one _ _ _ (by rw [S_length])
    intro k' hk' he
    rw [S_length] at hk'
    have hall : ∀ o < k, (S t k)[k' + o]? = some 1 := by
      intro o ho; rw [get_of_sub_eq _ _ _ _ o he ho]; exact tail_one t k _ (by omega) (by omega)
    by_contra hne
    by_cases hc : k' ≤ 8 + 2 * t
    · by_cases hd : 8 + 2 * t < k' + k
      · have := hall (8 + 2 * t - k') (by omega)
        rw [show k' + (8 + 2 * t - k') = 8 + 2 * t by omega, sep_get t k t le_rfl] at this
        simp [sepv] at this; split_ifs at this <;> omega
      · have h1 := hall 0 (by omega); have h2 := hall 1 (by omega)
        rw [Sg] at h1 h2; simp only [add_zero] at h1
        exact v_no11 t k k' (by omega) h1 h2
    · omega
  · intro i' hi' L' hL' _ hp
    exact tail_occ t k i' L' (by omega) (by rw [S_length] at *; omega) hL'


/-! ## Counting -/

def B : Finset (ℕ × ℕ) := {(0,4),(1,3),(2,2),(2,3),(2,4),(3,4),(4,4),(5,4),(6,3),(7,2),(8,1)}

def gM (j : ℕ) : Finset (ℕ × ℕ) := {(8 + 2 * j, 2), (9 + 2 * j, 2), (10 + 2 * j, 1)}

def M (t : ℕ) : Finset (ℕ × ℕ) := (Finset.range t).biUnion gM

def T (t k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k - 1)).image (fun s => (8 + 2 * t, s + 2)) ∪ {(9 + 2 * t, k)}

lemma gM_card (j : ℕ) : (gM j).card = 3 := by
  unfold gM; rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp

lemma mem_M {t : ℕ} {x : ℕ × ℕ} (h : x ∈ M t) :
    ∃ j < t, x = (8 + 2 * j, 2) ∨ x = (9 + 2 * j, 2) ∨ x = (10 + 2 * j, 1) := by
  simp only [M, Finset.mem_biUnion, Finset.mem_range, gM, Finset.mem_insert, Finset.mem_singleton] at h
  exact h

lemma M_card (t : ℕ) : (M t).card = 3 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : M (t + 1) = gM t ∪ M t := by
      simp [M, Finset.range_add_one, Finset.biUnion_insert]
    rw [e, Finset.card_union_of_disjoint, gM_card, ih]
    · ring
    · rw [Finset.disjoint_left]; intro x hx hx'
      obtain ⟨j, hj, hx'⟩ := mem_M hx'
      simp only [gM, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> rcases hx' with h | h | h <;> simp at h <;> omega

lemma T_card (t k : ℕ) (hk : 2 ≤ k) : (T t k).card = k := by
  unfold T
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_range]
  · simp; omega
  · intro a b h; simp at h; exact h
  · rw [Finset.disjoint_left]; intro x hx hx'
    simp at hx hx'; obtain ⟨s, -, rfl⟩ := hx; simp at hx'

lemma B_card : B.card = 11 := by decide

lemma W_card (t k : ℕ) (hk : 2 ≤ k) : (B ∪ M t ∪ T t k).card = 11 + 3 * t + k := by
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, B_card, M_card, T_card t k hk]
  · rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨j, hj, h⟩ := mem_M hx'
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases h with rfl | rfl | rfl <;> rcases hx with h | h | h | h | h | h | h | h | h | h | h <;>
      simp at h <;> omega
  · rw [Finset.disjoint_left]; intro x hx hx'
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at hx'
    rcases Finset.mem_union.1 hx with hB | hM
    · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hx' with ⟨s, -, rfl⟩ | rfl <;>
        rcases hB with h | h | h | h | h | h | h | h | h | h | h <;> simp at h <;> omega
    · obtain ⟨j, hj, h⟩ := mem_M hM
      rcases hx' with ⟨s, -, rfl⟩ | rfl <;> rcases h with h | h | h <;> simp at h <;> omega

lemma W_sub (t k : ℕ) (hk : 2 ≤ k) : B ∪ M t ∪ T t k ⊆ PS (S t k) := by
  intro x hx
  rcases Finset.mem_union.1 hx with hx | hx
  · rcases Finset.mem_union.1 hx with hB | hM
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := base_all t k
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [mem_PS b1, mem_PS b2, mem_PS b3, mem_PS b4, mem_PS b5, mem_PS b6, mem_PS b7,
        mem_PS b8, mem_PS b9, mem_PS b10, mem_PS b11]
    · obtain ⟨j, hj, h⟩ := mem_M hM
      rcases h with rfl | rfl | rfl
      exacts [mem_PS (mid_sus1 t k j hj), mem_PS (mid_sus2 t k j hj), mem_PS (mid_sus3 t k j hj)]
  · simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at hx
    rcases hx with ⟨s, hs, rfl⟩ | rfl
    · exact mem_PS (tail_sus1 t k s (by omega))
    · exact mem_PS (tail_sus2 t k hk)

theorem family_PS (t k : ℕ) (hk : 2 ≤ k) : 11 + 3 * t + k ≤ (PS (S t k)).card := by
  rw [← W_card t k hk]; exact Finset.card_le_card (W_sub t k hk)

/-! ## Alphabet size -/

lemma S_letters (t k : ℕ) (_hk : 1 ≤ k) : (S t k).toFinset = Finset.range (3 + t) := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_range, List.mem_iff_getElem?, Sg]
  constructor
  · rintro ⟨m, hm⟩
    unfold v at hm
    by_cases h1 : m < 8
    · rw [if_pos h1] at hm; rcases G_get m h1 with e | e <;> rw [e] at hm <;> simp at hm <;> omega
    rw [if_neg h1] at hm
    split_ifs at hm <;> first | (simp at hm; omega) | simp at hm
  · intro hx
    by_cases h0 : x = 0
    · exact ⟨0, by subst h0; simp [v, G]⟩
    by_cases h1 : x = 1
    · exact ⟨2, by subst h1; simp [v, G]⟩
    by_cases h2 : x = 2
    · exact ⟨8, by subst h2; simp [v]⟩
    · refine ⟨10 + 2 * (x - 3), ?_⟩
      rw [v_sep_at t k (x - 3) (by omega)]; congr 1; omega

lemma S_alphabet (t k : ℕ) (hk : 1 ≤ k) : (S t k).toFinset.card = 3 + t := by
  rw [S_letters t k hk, Finset.card_range]

/-! ## Main theorems -/

/-- **The conjecture fails for every alphabet size `σ ≥ 3` and every length `n ≥ 2σ + 5`:**
there is a string of length `n` over exactly `σ` letters with more than `n + σ - 2` point SUSs. -/
theorem conjecture_false (σ n : ℕ) (hσ : 3 ≤ σ) (hn : 2 * σ + 5 ≤ n) :
    ∃ S : List ℕ, S.length = n ∧ S.toFinset.card = σ ∧ n + σ - 2 < (PS S).card := by
  refine ⟨SUS.S (σ - 3) (n - 2 * σ - 3), ?_, ?_, ?_⟩
  · rw [S_length]; omega
  · rw [S_alphabet _ _ (by omega)]; omega
  · have := family_PS (σ - 3) (n - 2 * σ - 3) (by omega); omega

/-- smallest ternary counterexample: `abbbc` has 7 > 5 + 3 - 2 point SUSs -/
theorem abbbc : [0,1,1,1,2].toFinset.card = 3 ∧ (PS [0,1,1,1,2]).card = 7 := by decide

/-- smallest binary counterexample: `aabaaaabb` has 10 > 9 + 2 - 2 point SUSs -/
theorem aabaaaabb : [0,0,1,0,0,0,0,1,1].toFinset.card = 2 ∧ (PS [0,0,1,0,0,0,0,1,1]).card = 10 := by
  decide

end SUS
#print axioms SUS.conjecture_false
#print axioms SUS.abbbc
#print axioms SUS.aabaaaabb
