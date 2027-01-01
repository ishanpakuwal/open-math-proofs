import TB.E

namespace TB

/-! The paper's position-based definitions.

A sign-symmetric permutation `π` of `±[n]` is given by its window `w = [π(1), …, π(n)]`;
`Pw w i = π(i)` for `i ∈ ±[n]`, with `π(-i) = -π(i)`. -/

def Pw (w : List ℤ) (i : ℤ) : ℤ :=
  if 0 < i then w.getD (i.toNat - 1) 0 else -(w.getD ((-i).toNat - 1) 0)

/-- region tag of position `i` for `α = (t, 1, …, 1)`: positions `-t … t` form the joined block -/
def tag (t : ℕ) (i : ℤ) : Tg :=
  if i < -(t:ℤ) then .LO else if i < 0 then .BN else if i ≤ t then .BP else .RO

/-- the positions `-n, …, -1, 1, …, n` in increasing order, cut into the four parts -/
def posL (n t : ℕ) : List ℤ :=
  (List.range' (t+1) (n-t)).reverse.map (fun m : ℕ => -(m:ℤ)) ++
    ((List.range' 1 t).reverse.map (fun m : ℕ => -(m:ℤ)) ++
      ((List.range' 1 t).map (fun m : ℕ => (m:ℤ)) ++ (List.range' (t+1) (n-t)).map (fun m : ℕ => (m:ℤ))))

theorem Pw_pos {w : List ℤ} {m : ℕ} (h : m < w.length) : Pw w ((m:ℤ) + 1) = w[m] := by
  unfold Pw; rw [if_pos (by omega)]
  simp [show ((m:ℤ) + 1).toNat - 1 = m by omega, List.getElem?_eq_getElem h]

theorem Pw_neg {w : List ℤ} {m : ℕ} (h : m < w.length) : Pw w (-((m:ℤ) + 1)) = -w[m] := by
  unfold Pw; rw [if_neg (by omega)]
  simp [show (-(-((m:ℤ) + 1))).toNat - 1 = m by omega, List.getElem?_eq_getElem h]

theorem full_eq {n t : ℕ} {w : List ℤ} (hw : w.length = n) (ht : t ≤ n) :
    full (w.take t) (w.drop t) = (posL n t).map (fun i => (Pw w i, tag t i)) := by
  unfold full posL
  simp only [List.map_append, List.map_reverse, List.map_map]
  have hRO : (w.drop t).map ROf =
      (List.range' (t+1) (n-t)).map ((fun i => (Pw w i, tag t i)) ∘ (fun m : ℕ => (m:ℤ))) := by
    apply List.ext_getElem (by simp [hw])
    intro p h1 h2
    simp only [List.getElem_map, List.getElem_drop, List.getElem_range', Function.comp, ROf]
    simp only [List.length_map, List.length_drop] at h1
    have := Pw_pos (w := w) (m := t + p) (by omega)
    push_cast at this ⊢
    rw [show ((t:ℤ) + 1 + 1 * (p:ℤ)) = ((t:ℤ) + (p:ℤ)) + 1 by ring, this]
    unfold tag; simp only [Prod.mk.injEq, true_and]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hLO : (w.drop t).map LOf =
      (List.range' (t+1) (n-t)).map ((fun i => (Pw w i, tag t i)) ∘ (fun m : ℕ => -(m:ℤ))) := by
    apply List.ext_getElem (by simp [hw])
    intro p h1 h2
    simp only [List.getElem_map, List.getElem_drop, List.getElem_range', Function.comp, LOf]
    simp only [List.length_map, List.length_drop] at h1
    have := Pw_neg (w := w) (m := t + p) (by omega)
    push_cast at this ⊢
    rw [show -((t:ℤ) + 1 + 1 * (p:ℤ)) = -(((t:ℤ) + (p:ℤ)) + 1) by ring, this]
    unfold tag; simp only [Prod.mk.injEq, true_and]
    rw [if_pos (by omega)]
  have hBP : (w.take t).map BPf =
      (List.range' 1 t).map ((fun i => (Pw w i, tag t i)) ∘ (fun m : ℕ => (m:ℤ))) := by
    apply List.ext_getElem (by simp [hw]; omega)
    intro p h1 h2
    simp only [List.getElem_map, List.getElem_take, List.getElem_range', Function.comp, BPf]
    simp only [List.length_map, List.length_take] at h1
    have := Pw_pos (w := w) (m := p) (by omega)
    push_cast at this ⊢
    rw [show ((1:ℤ) + 1 * (p:ℤ)) = (p:ℤ) + 1 by ring, this]
    unfold tag; simp only [Prod.mk.injEq, true_and]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hBN : (w.take t).map BNf =
      (List.range' 1 t).map ((fun i => (Pw w i, tag t i)) ∘ (fun m : ℕ => -(m:ℤ))) := by
    apply List.ext_getElem (by simp [hw]; omega)
    intro p h1 h2
    simp only [List.getElem_map, List.getElem_take, List.getElem_range', Function.comp, BNf]
    simp only [List.length_map, List.length_take] at h1
    have := Pw_neg (w := w) (m := p) (by omega)
    push_cast at this ⊢
    rw [show -((1:ℤ) + 1 * (p:ℤ)) = -((p:ℤ) + 1) by ring, this]
    unfold tag; simp only [Prod.mk.injEq, true_and]
    rw [if_neg (by omega), if_pos (by omega)]
  rw [← hRO, ← hLO, ← hBP, ← hBN]

/-! sublists of an increasing list of positions -/

theorem sub3_map_iff {f : ℤ → En} {L : List ℤ} (hL : L.Pairwise (· < ·)) (x y z : En) :
    [x, y, z].Sublist (L.map f) ↔
      ∃ i j k, i ∈ L ∧ j ∈ L ∧ k ∈ L ∧ i < j ∧ j < k ∧ f i = x ∧ f j = y ∧ f k = z := by
  constructor
  · intro h
    obtain ⟨l', hl', he⟩ := List.sublist_map_iff.mp h
    match l', he with
    | [i, j, k], he =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
      have hp := hL.sublist hl'
      simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp,
        forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
        and_true] at hp
      exact ⟨i, j, k, hl'.subset (by simp), hl'.subset (by simp), hl'.subset (by simp),
        hp.1.1, (by simpa using hp.2), he.1.symm, he.2.1.symm, he.2.2.symm⟩
  · rintro ⟨i, j, k, hi, hj, hk, hij, hjk, rfl, rfl, rfl⟩
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hj
    rw [List.pairwise_append] at hL
    have hiA : i ∈ A := by
      rcases List.mem_append.mp hi with h | h
      · exact h
      · rcases List.mem_cons.mp h with h | h
        · omega
        · have := (List.pairwise_cons.mp hL.2.1).1 i h; omega
    have hkB : k ∈ B := by
      rcases List.mem_append.mp hk with h | h
      · have := hL.2.2 k h j (by simp); omega
      · rcases List.mem_cons.mp h with h | h
        · omega
        · exact h
    have := sub3_of_mem (e := j) hiA hkB
    simpa using this.map f

theorem posL_pairwise (n t : ℕ) : (posL n t).Pairwise (· < ·) := by
  unfold posL
  simp only [List.pairwise_append, List.pairwise_map, List.pairwise_reverse, List.mem_map,
    List.mem_reverse, List.mem_range', List.mem_append]
  refine ⟨?_, ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact (List.pairwise_lt_range' (s := t+1) (n := n-t)).imp (fun h => by omega)
  · exact (List.pairwise_lt_range' (s := 1) (n := t)).imp (fun h => by omega)
  · exact (List.pairwise_lt_range' (s := 1) (n := t)).imp (fun h => by omega)
  · exact (List.pairwise_lt_range' (s := t+1) (n := n-t)).imp (fun h => by omega)
  · rintro a ⟨x, ⟨i, hi, rfl⟩, rfl⟩ b ⟨y, ⟨j, hj, rfl⟩, rfl⟩; omega
  · rintro a ⟨x, ⟨i, hi, rfl⟩, rfl⟩ b hb
    rcases hb with ⟨y, ⟨j, hj, rfl⟩, rfl⟩ | ⟨y, ⟨j, hj, rfl⟩, rfl⟩ <;> omega
  · rintro a ⟨x, ⟨i, hi, rfl⟩, rfl⟩ b hb
    rcases hb with ⟨y, ⟨j, hj, rfl⟩, rfl⟩ | ⟨y, ⟨j, hj, rfl⟩, rfl⟩ | ⟨y, ⟨j, hj, rfl⟩, rfl⟩ <;> omega

theorem mem_posL {n t : ℕ} (ht : t ≤ n) (i : ℤ) : i ∈ posL n t ↔ i ≠ 0 ∧ -(n:ℤ) ≤ i ∧ i ≤ n := by
  unfold posL
  simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_range']
  constructor
  · rintro (⟨x, ⟨j, hj, rfl⟩, rfl⟩ | ⟨x, ⟨j, hj, rfl⟩, rfl⟩ | ⟨x, ⟨j, hj, rfl⟩, rfl⟩ |
      ⟨x, ⟨j, hj, rfl⟩, rfl⟩) <;> omega
  · rintro ⟨h0, h1, h2⟩
    rcases lt_or_gt_of_ne h0 with h | h
    · by_cases hb : -(t:ℤ) ≤ i
      · right; left; exact ⟨(-i).toNat, ⟨(-i).toNat - 1, by omega, by omega⟩, by omega⟩
      · left; exact ⟨(-i).toNat, ⟨(-i).toNat - (t+1), by omega, by omega⟩, by omega⟩
    · by_cases hb : i ≤ t
      · right; right; left; exact ⟨i.toNat, ⟨i.toNat - 1, by omega, by omega⟩, by omega⟩
      · right; right; right; exact ⟨i.toNat, ⟨i.toNat - (t+1), by omega, by omega⟩, by omega⟩

/-! Definition 5.21 (type-B `(α,231)`-join pattern) for `α = (t, 1, …, 1)` -/

/-- the `α`-region of a position: the joined block `-t … t` is one region, every other
position is a region by itself -/
def reg (t : ℕ) (i : ℤ) : ℤ := if i.natAbs ≤ t then 0 else i

/-- `π(k)+`, the successor of a value in `±[n]` (so `(-1)+ = 1`), is `succ` -/
def JoinPat (n t : ℕ) (w : List ℤ) : Prop :=
  ∃ i j k : ℤ, -(n:ℤ) ≤ i ∧ i < j ∧ j < k ∧ k ≤ n ∧ i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧
    reg t i ≠ reg t j ∧ reg t j ≠ reg t k ∧ reg t i ≠ reg t k ∧ 0 < j ∧
    Pw w i = succ (Pw w k) ∧
    ((t < j ∧ Pw w i < Pw w j) ∨ (j ≤ t ∧ Pw w j < Pw w k))

theorem inB_tag {t : ℕ} {i : ℤ} (hi : i ≠ 0) : inB (tag t i) ↔ i.natAbs ≤ t := by
  unfold tag
  split_ifs <;> simp [inB] <;> omega

theorem reg_ne {t : ℕ} {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    reg t i ≠ reg t j ↔ ¬ (inB (tag t i) ∧ inB (tag t j)) := by
  rw [inB_tag hi, inB_tag hj]
  unfold reg
  split_ifs <;> omega

theorem patt_iff {t : ℕ} (w : List ℤ) {i j k : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i < j) (hjk : j < k) :
    patt (Pw w i, tag t i) (Pw w j, tag t j) (Pw w k, tag t k) ↔
      reg t i ≠ reg t j ∧ reg t j ≠ reg t k ∧ reg t i ≠ reg t k ∧ 0 < j ∧
      Pw w i = succ (Pw w k) ∧ ((t < j ∧ Pw w i < Pw w j) ∨ (j ≤ t ∧ Pw w j < Pw w k)) := by
  unfold patt
  rw [reg_ne hi hj (by omega), reg_ne hj hk (by omega), reg_ne hi hk (by omega)]
  have hRO : tag t j = .RO ↔ (t:ℤ) < j := by unfold tag; split_ifs <;> simp <;> omega
  have hBP : tag t j = .BP ↔ 0 < j ∧ j ≤ t := by unfold tag; split_ifs <;> simp <;> omega
  simp only [hRO, hBP]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5 | h5⟩
    · exact ⟨h1, h2, h3, by omega, h4, Or.inl h5⟩
    · exact ⟨h1, h2, h3, h5.1.1, h4, Or.inr ⟨h5.1.2, h5.2⟩⟩
  · rintro ⟨h1, h2, h3, h0, h4, h5 | h5⟩
    · exact ⟨h1, h2, h3, h4, Or.inl h5⟩
    · exact ⟨h1, h2, h3, h4, Or.inr ⟨⟨h0, h5.1⟩, h5.2⟩⟩

/-- Proposition 5.22 side: no join pattern ↔ our sublist form -/
theorem aligned_iff {n t : ℕ} {w : List ℤ} (hw : w.length = n) (ht : t ≤ n) :
    Aligned (full (w.take t) (w.drop t)) ↔ ¬ JoinPat n t w := by
  rw [full_eq hw ht]
  unfold Aligned JoinPat
  constructor
  · rintro h ⟨i, j, k, h1, h2, h3, h4, hi, hj, hk, rest⟩
    apply h _ _ _ ((sub3_map_iff (posL_pairwise n t) _ _ _).mpr
      ⟨i, j, k, (mem_posL ht i).mpr ⟨hi, h1, by omega⟩, (mem_posL ht j).mpr ⟨hj, by omega, by omega⟩,
        (mem_posL ht k).mpr ⟨hk, by omega, h4⟩, h2, h3, rfl, rfl, rfl⟩)
    exact (patt_iff w hi hj hk h2 h3).mpr rest
  · intro h x y z hs hp
    obtain ⟨i, j, k, hi, hj, hk, hij, hjk, rfl, rfl, rfl⟩ :=
      (sub3_map_iff (posL_pairwise n t) _ _ _).mp hs
    rw [mem_posL ht] at hi hj hk
    exact h ⟨i, j, k, hi.2.1, hij, hjk, hk.2.2, hi.1, hj.1, hk.1,
      (patt_iff w hi.1 hj.1 hk.1 hij hjk).mp hp⟩

/-! Lemma 5.2: membership in `H_α` = the long one-line notation increases on the block -/

def BlockInc (t : ℕ) (w : List ℤ) : Prop :=
  ∀ i j : ℤ, -(t:ℤ) ≤ i → i < j → j ≤ t → i ≠ 0 → j ≠ 0 → Pw w i < Pw w j

theorem Pw_pos' {w : List ℤ} {i : ℤ} (h0 : 0 < i) (h1 : i ≤ w.length) :
    Pw w i = w[i.toNat - 1]'(by omega) := by
  have := Pw_pos (w := w) (m := i.toNat - 1) (by omega)
  rw [show ((i.toNat - 1 : ℕ) : ℤ) + 1 = i by omega] at this
  exact this

theorem Pw_neg' {w : List ℤ} {i : ℤ} (h0 : i < 0) (h1 : -(w.length:ℤ) ≤ i) :
    Pw w i = -w[(-i).toNat - 1]'(by omega) := by
  have := Pw_neg (w := w) (m := (-i).toNat - 1) (by omega)
  rw [show -(((-i).toNat - 1 : ℕ) + 1 : ℤ) = i by omega] at this
  exact this

theorem blockInc_iff {n t : ℕ} {w : List ℤ} (hw : w.length = n) (ht : t ≤ n) :
    BlockInc t w ↔ (w.take t).Pairwise (· < ·) ∧ ∀ x ∈ w.take t, 0 < x := by
  constructor
  · intro h
    constructor
    · rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq
      simp only [List.length_take] at hp hq
      simp only [List.getElem_take]
      have := h ((p:ℤ) + 1) ((q:ℤ) + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [Pw_pos (by omega), Pw_pos (by omega)] at this
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_take] at hp
      simp only [List.getElem_take]
      have := h (-((p:ℤ) + 1)) ((p:ℤ) + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [Pw_neg (by omega), Pw_pos (by omega)] at this
      omega
  · rintro ⟨hp, hpos⟩ i j hi hij hj hi0 hj0
    rw [List.pairwise_iff_getElem] at hp
    simp only [List.length_take, List.getElem_take] at hp
    have hpos' : ∀ q (hq : q < t), 0 < w[q]'(by omega) := by
      intro q hq
      exact hpos _ (List.mem_iff_getElem.mpr ⟨q, by simp; omega, by simp⟩)
    rcases lt_or_gt_of_ne hi0 with h1 | h1 <;> rcases lt_or_gt_of_ne hj0 with h2 | h2
    · rw [Pw_neg' h1 (by omega), Pw_neg' h2 (by omega)]
      have := hp ((-j).toNat - 1) ((-i).toNat - 1) (by omega) (by omega) (by omega)
      omega
    · rw [Pw_neg' h1 (by omega), Pw_pos' h2 (by omega)]
      have := hpos' ((-i).toNat - 1) (by omega)
      have := hpos' (j.toNat - 1) (by omega)
      omega
    · omega
    · rw [Pw_pos' h1 (by omega), Pw_pos' h2 (by omega)]
      exact hp (i.toNat - 1) (j.toNat - 1) (by omega) (by omega) (by omega)

/-! Lemma 4.2: the number of cover inversions -/

/-- `|Cov(π)|` as in Lemma 4.2: `[[i]]` with `π(i) = -1`, `((i j))` with `π(i) = π(j) + 1`,
`((-j i))` with `π(-j) = π(i) + 1`, for `0 < i < j ≤ n` -/
def PCov (n : ℕ) (w : List ℤ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun i : ℕ => Pw w i = -1)).card +
  (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
    (fun p : ℕ × ℕ => p.1 < p.2 ∧ Pw w p.1 = Pw w p.2 + 1)).card +
  (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
    (fun p : ℕ × ℕ => p.1 < p.2 ∧ Pw w (-(p.2:ℤ)) = Pw w p.1 + 1)).card

theorem countP_sum (P : ℤ → Bool) (w : List ℤ) :
    w.countP P = ∑ p ∈ Finset.range w.length, if P (w.getD p 0) then 1 else 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.countP_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp

theorem pairs_sum (Q : ℤ → ℤ → Prop) [DecidableRel Q] (w : List ℤ) :
    pairs Q w = ∑ p ∈ Finset.range w.length, ∑ q ∈ Finset.range w.length,
      if p < q ∧ Q (w.getD p 0) (w.getD q 0) then 1 else 0 := by
  induction w with
  | nil => simp [pairs]
  | cons a w ih =>
    rw [pairs, ih, countP_sum, List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    · apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_range_succ']; simp
    · rw [Finset.sum_range_succ']; simp

theorem Icc_sum (n : ℕ) (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 n, f i = ∑ p ∈ Finset.range n, f (p + 1) := by
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by ext; simp <;> omega, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

theorem Pw_getD {w : List ℤ} {p : ℕ} (h : p < w.length) : Pw w ((p + 1 : ℕ) : ℤ) = w.getD p 0 := by
  push_cast; rw [Pw_pos h]; simp [List.getElem?_eq_getElem h]

theorem Pw_getD_neg {w : List ℤ} {p : ℕ} (h : p < w.length) :
    Pw w (-((p + 1 : ℕ) : ℤ)) = -w.getD p 0 := by
  push_cast; rw [Pw_neg h]; simp [List.getElem?_eq_getElem h]

theorem PCov_eq {n : ℕ} {w : List ℤ} (hw : SPw n w) : PCov n w = cov w := by
  have hl : w.length = n := SPw_len hw
  have hnd := hw.nodup
  have hget : ∀ p (hp : p < n), w.getD p 0 = w[p]'(by omega) := fun p hp => by
    simp [List.getElem?_eq_getElem (show p < w.length by omega)]
  have habs : ∀ p q (hp : p < n) (hq : q < n), p ≠ q →
      (w[p]'(by omega)).natAbs ≠ (w[q]'(by omega)).natAbs := by
    intro p q hp hq hpq h
    have := (List.Nodup.getElem_inj_iff hnd (i := p) (j := q) (hi := by simp; omega)
      (hj := by simp; omega)).mp (by simpa using h)
    exact hpq this
  unfold PCov cov
  rw [List.count_eq_countP, countP_sum, pairs_sum, pairs_sum]
  simp only [Finset.card_filter, Finset.sum_product, Icc_sum, hl]
  congr 1; congr 1
  · apply Finset.sum_congr rfl; intro p hp; simp only [Finset.mem_range] at hp
    rw [Pw_getD (by omega)]; simp
  · apply Finset.sum_congr rfl; intro p hp; apply Finset.sum_congr rfl; intro q hq
    simp only [Finset.mem_range] at hp hq
    rw [Pw_getD (by omega), Pw_getD (by omega)]
    simp only [add_lt_add_iff_right, hget p hp, hget q hq]
    by_cases hpq : p < q
    · have := habs p q hp hq (by omega)
      rw [Ne, Int.natAbs_eq_natAbs_iff] at this
      have h0p := hw.abs (List.getElem_mem (show p < w.length by omega))
      have h0q := hw.abs (List.getElem_mem (show q < w.length by omega))
      congr 1; apply propext; simp only [hpq, true_and, succ]
      split_ifs with h <;> omega
    · simp [hpq]
  · apply Finset.sum_congr rfl; intro p hp; apply Finset.sum_congr rfl; intro q hq
    simp only [Finset.mem_range] at hp hq
    rw [Pw_getD (by omega), Pw_getD_neg (by omega)]
    simp only [add_lt_add_iff_right, hget p hp, hget q hq]
    by_cases hpq : p < q
    · have := habs p q hp hq (by omega)
      rw [Ne, Int.natAbs_eq_natAbs_iff] at this
      have h0p := hw.abs (List.getElem_mem (show p < w.length by omega))
      have h0q := hw.abs (List.getElem_mem (show q < w.length by omega))
      congr 1; apply propext; simp only [hpq, true_and, succ]
      split_ifs with h <;> omega
    · simp [hpq]

/-! The paper's set `H_α(231)` and the final statement -/

/-- Lemma 5.2 with the positions ranging over the block `[-t, t]` -/
def BlockIncF (t : ℕ) (w : List ℤ) : Prop :=
  ∀ i ∈ Finset.Icc (-(t:ℤ)) t, ∀ j ∈ Finset.Icc (-(t:ℤ)) t, i < j → i ≠ 0 → j ≠ 0 → Pw w i < Pw w j

/-- Definition 5.21 with the positions ranging over `[-n, n]` -/
def JoinPatF (n t : ℕ) (w : List ℤ) : Prop :=
  ∃ i ∈ Finset.Icc (-(n:ℤ)) n, ∃ j ∈ Finset.Icc (-(n:ℤ)) n, ∃ k ∈ Finset.Icc (-(n:ℤ)) n,
    i < j ∧ j < k ∧ i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧
    reg t i ≠ reg t j ∧ reg t j ≠ reg t k ∧ reg t i ≠ reg t k ∧ 0 < j ∧
    Pw w i = succ (Pw w k) ∧
    ((t < j ∧ Pw w i < Pw w j) ∨ (j ≤ t ∧ Pw w j < Pw w k))

instance (n : ℕ) : DecidablePred (SPw n) := fun w =>
  inferInstanceAs (Decidable ((w.map Int.natAbs).Perm (List.range' 1 n)))

instance (t : ℕ) : DecidablePred (BlockIncF t) := fun w => by unfold BlockIncF; infer_instance

instance (n t : ℕ) : DecidablePred (JoinPatF n t) := fun w => by unfold JoinPatF; infer_instance

/-- `H_α(231)` for `α = (t, 1, …, 1)`: signed permutations (as windows) that increase on the
block (Lemma 5.2) and avoid the join pattern (Definition 5.21, Proposition 5.22) -/
def PaperH (n t : ℕ) : Finset (List ℤ) :=
  (Lists n n).filter (fun w => SPw n w ∧ BlockIncF t w ∧ ¬ JoinPatF n t w)

theorem blockIncF_iff {t : ℕ} {w : List ℤ} : BlockIncF t w ↔ BlockInc t w := by
  unfold BlockIncF BlockInc
  constructor
  · intro h i j h1 h2 h3 h4 h5
    exact h i (Finset.mem_Icc.mpr ⟨h1, by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega, h3⟩) h2 h4 h5
  · intro h i hi j hj h2 h4 h5
    rw [Finset.mem_Icc] at hi hj
    exact h i j hi.1 h2 hj.2 h4 h5

theorem joinPatF_iff {n t : ℕ} {w : List ℤ} : JoinPatF n t w ↔ JoinPat n t w := by
  unfold JoinPatF JoinPat
  simp only [Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, rest⟩
    exact ⟨i, j, k, hi.1, rest.1, rest.2.1, hk.2, rest.2.2⟩
  · rintro ⟨i, j, k, h1, h2, h3, h4, rest⟩
    exact ⟨i, ⟨h1, by omega⟩, j, ⟨by omega, by omega⟩, k, ⟨by omega, h4⟩, h2, h3, rest⟩

theorem PaperH_eq {n t : ℕ} (ht : t ≤ n) : PaperH n t = H n t := by
  ext w
  rw [mem_H, PaperH, Finset.mem_filter, InH, blockOK, blockIncF_iff, joinPatF_iff]
  constructor
  · rintro ⟨_, hS, hB, hJ⟩
    have hl := SPw_len hS
    exact ⟨hS, ⟨by omega, (blockInc_iff hl ht).mp hB⟩, (aligned_iff hl ht).mpr hJ⟩
  · rintro ⟨hS, ⟨_, hB⟩, hA⟩
    have hl := SPw_len hS
    refine ⟨mem_Lists.mpr ⟨hl, fun x hx => (hS.abs hx).2⟩, hS, (blockInc_iff hl ht).mpr hB,
      (aligned_iff hl ht).mp hA⟩

/-- **Conjecture 7.2 of Fang–Mühle–Novelli** (Conjecture 79 of the journal version), in the
paper's own terms: for `α = (t, 1, …, 1)` with `t ≤ n`, the number of `π ∈ H_α(231)` with
exactly `k` cover inversions (Lemma 4.2) is `C(n-t, k) C(n+t, k)`; that is, the cover
enumerator of `Tam_α` is `Σ_k C(n-t,k) C(n+t,k) x^k`. -/
theorem fang_muhle_novelli_conj_7_2 {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n) (k : ℕ) :
    ((PaperH n t).filter (fun w => PCov n w = k)).card = (n - t).choose k * (n + t).choose k := by
  rw [← conj72 hn ht k, PaperH_eq ht]
  congr 1
  apply Finset.filter_congr
  intro w hw
  rw [PCov_eq (mem_H.mp hw).1]

end TB
