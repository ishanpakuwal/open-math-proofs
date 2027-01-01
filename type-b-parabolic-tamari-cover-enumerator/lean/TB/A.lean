import Mathlib

namespace TB

/-- successor in the order −n < … < −1 < 1 < … < n (skipping 0) -/
def succ (v : ℤ) : ℤ := if v = -1 then 1 else v + 1

inductive Tg | LO | BN | BP | RO
  deriving DecidableEq

abbrev En := ℤ × Tg

def inB : Tg → Prop
  | .BN => True
  | .BP => True
  | _ => False

instance (g : Tg) : Decidable (inB g) := by cases g <;> simp [inB] <;> infer_instance

/-- join pattern on three entries of the tagged full word (x before y before z) -/
def patt (x y z : En) : Prop :=
  ¬ (inB x.2 ∧ inB y.2) ∧ ¬ (inB y.2 ∧ inB z.2) ∧ ¬ (inB x.2 ∧ inB z.2) ∧
  x.1 = succ z.1 ∧ ((y.2 = .RO ∧ x.1 < y.1) ∨ (y.2 = .BP ∧ y.1 < z.1))

def Aligned (L : List En) : Prop := ∀ x y z, [x, y, z].Sublist L → ¬ patt x y z

def LOf (v : ℤ) : En := (-v, .LO)
def BNf (v : ℤ) : En := (-v, .BN)
def BPf (v : ℤ) : En := (v, .BP)
def ROf (v : ℤ) : En := (v, .RO)

/-- tagged full word of the window `b ++ r` (block `b`) -/
def full (b r : List ℤ) : List En :=
  r.reverse.map LOf ++ (b.reverse.map BNf ++ (b.map BPf ++ r.map ROf))

/-! generic sublist lemmas -/

theorem sub_split {α} {P S l : List α} {e : α} (h : l.Sublist (P ++ e :: S)) :
    l.Sublist (P ++ S) ∨ ∃ l1 l2, l = l1 ++ e :: l2 ∧ l1.Sublist P ∧ l2.Sublist S := by
  rw [List.sublist_append_iff] at h
  obtain ⟨l1, l2, rfl, h1, h2⟩ := h
  rw [List.sublist_cons_iff] at h2
  rcases h2 with h2 | ⟨r, rfl, hr⟩
  · exact Or.inl (h1.append h2)
  · exact Or.inr ⟨l1, r, rfl, h1, hr⟩

theorem sub3_split {α} {P S : List α} {e x y z : α} (h : [x, y, z].Sublist (P ++ e :: S)) :
    [x, y, z].Sublist (P ++ S) ∨ (x = e ∧ [y, z].Sublist S) ∨ (y = e ∧ x ∈ P ∧ z ∈ S) ∨
      (z = e ∧ [x, y].Sublist P) := by
  rcases sub_split h with h | ⟨l1, l2, hl, h1, h2⟩
  · exact Or.inl h
  · right
    match l1, hl with
    | [], hl => simp at hl; obtain ⟨rfl, rfl⟩ := hl; exact Or.inl ⟨rfl, h2⟩
    | [a], hl =>
      simp at hl; obtain ⟨rfl, rfl, rfl⟩ := hl
      refine Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)
      · simpa using h1
      · simpa using h2
    | [a, c], hl =>
      simp at hl; obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
      exact Or.inr (Or.inr ⟨rfl, h1⟩)
    | a :: c :: d :: l, hl => simp at hl

theorem sub3_of_mem {α} {P S : List α} {e x z : α} (hx : x ∈ P) (hz : z ∈ S) :
    [x, e, z].Sublist (P ++ e :: S) := by
  have h1 : [x].Sublist P := List.singleton_sublist.mpr hx
  have h2 : [z].Sublist S := List.singleton_sublist.mpr hz
  have := h1.append (h2.cons_cons e)
  simpa using this

/-- removing entries by a filter keeps patterns: the deletion lemma -/
theorem aligned_filter {L : List En} (p : En → Bool) (h : Aligned L) : Aligned (L.filter p) := by
  intro x y z hs
  exact h x y z (hs.trans List.filter_sublist)

/-- patterns of `L` avoiding a filtered set live in the filtered word -/
theorem aligned_iff_filter (L : List En) (p : En → Bool) :
    Aligned L ↔ Aligned (L.filter p) ∧
      ∀ x y z, [x, y, z].Sublist L → (p x = false ∨ p y = false ∨ p z = false) → ¬ patt x y z := by
  constructor
  · intro h; exact ⟨aligned_filter p h, fun x y z hs _ => h x y z hs⟩
  · rintro ⟨h1, h2⟩ x y z hs
    by_cases hp : p x = true ∧ p y = true ∧ p z = true
    · have := hs.filter p
      simp [List.filter, hp.1, hp.2.1, hp.2.2] at this
      exact h1 x y z this
    · apply h2 x y z hs
      by_contra hc; push_neg at hc
      apply hp; simp_all

/-! value facts about `succ` -/

theorem succ_ne_negN {m : ℕ} {z : ℤ} (hz : z.natAbs ≤ m) : succ z ≠ -((m:ℤ) + 1) := by
  unfold succ; split_ifs <;> omega

theorem succ_eq_N {m : ℕ} {z : ℤ} (hm : 1 ≤ m) (hz : z.natAbs ≤ m) (h : succ z = (m:ℤ) + 1) :
    z = m := by
  unfold succ at h; split_ifs at h <;> omega

theorem succ_le_N {m : ℕ} {z : ℤ} (hz : z.natAbs ≤ m) : succ z ≤ (m:ℤ) + 1 := by
  unfold succ; split_ifs <;> omega

theorem succ_negN {m : ℕ} (hm : 1 ≤ m) : succ (-((m:ℤ) + 1)) = -(m:ℤ) := by
  unfold succ; split_ifs <;> omega

theorem succ_nat (m : ℕ) : succ (m:ℤ) = (m:ℤ) + 1 := by
  unfold succ; rw [if_neg (by omega)]

theorem succ_N (m : ℕ) : succ ((m:ℤ) + 1) = (m:ℤ) + 2 := by
  unfold succ; split_ifs <;> omega

/-- the filter that deletes the new entries `±(m+1)` -/
def keep (m : ℕ) (e : En) : Bool := decide (e.1.natAbs ≠ m + 1)

theorem keep_map {m : ℕ} {l : List ℤ} (f : ℤ → En) (hf : ∀ v, (f v).1.natAbs = v.natAbs)
    (hl : ∀ x ∈ l, x.natAbs ≤ m) : (l.map f).filter (keep m) = l.map f := by
  rw [List.filter_eq_self]
  intro a ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
  have := hl v hv
  simp [keep, hf]; omega

@[simp] theorem LOf_abs (v : ℤ) : (LOf v).1.natAbs = v.natAbs := by simp [LOf]
@[simp] theorem BNf_abs (v : ℤ) : (BNf v).1.natAbs = v.natAbs := by simp [BNf]
@[simp] theorem BPf_abs (v : ℤ) : (BPf v).1.natAbs = v.natAbs := by simp [BPf]
@[simp] theorem ROf_abs (v : ℤ) : (ROf v).1.natAbs = v.natAbs := by simp [ROf]

theorem full_filter {m : ℕ} {b r : List ℤ} (hb : ∀ x ∈ b, x.natAbs ≤ m) (hr : ∀ x ∈ r, x.natAbs ≤ m) :
    (full b r).filter (keep m) = full b r := by
  have hr' : ∀ x ∈ r.reverse, x.natAbs ≤ m := by simpa using hr
  have hb' : ∀ x ∈ b.reverse, x.natAbs ≤ m := by simpa using hb
  simp only [full, List.filter_append, keep_map LOf (by simp) hr', keep_map BNf (by simp) hb',
    keep_map BPf (by simp) hb, keep_map ROf (by simp) hr]

/-- the "rest" of the full word between the two new entries -/
def midW (b r1 : List ℤ) : List En :=
  r1.reverse.map LOf ++ (b.reverse.map BNf ++ (b.map BPf ++ r1.map ROf))

theorem full_ins (b r1 r2 : List ℤ) (v : ℤ) :
    full b (r1 ++ v :: r2) = r2.reverse.map LOf ++ LOf v :: (midW b r1 ++ ROf v :: r2.map ROf) := by
  simp [full, midW]

theorem full_del (b r1 r2 : List ℤ) :
    full b (r1 ++ r2) = r2.reverse.map LOf ++ (midW b r1 ++ r2.map ROf) := by
  simp [full, midW]

theorem full_ins_filter {m : ℕ} {b r1 r2 : List ℤ} {v : ℤ} (hv : v.natAbs = m + 1)
    (hb : ∀ x ∈ b, x.natAbs ≤ m) (h1 : ∀ x ∈ r1, x.natAbs ≤ m) (h2 : ∀ x ∈ r2, x.natAbs ≤ m) :
    (full b (r1 ++ v :: r2)).filter (keep m) = full b (r1 ++ r2) := by
  have h2' : ∀ x ∈ r2.reverse, x.natAbs ≤ m := by simpa using h2
  have h1' : ∀ x ∈ r1.reverse, x.natAbs ≤ m := by simpa using h1
  have hb' : ∀ x ∈ b.reverse, x.natAbs ≤ m := by simpa using hb
  simp only [full_ins, full_del, midW, List.filter_append, List.filter_cons,
    keep_map LOf (by simp) h2', keep_map LOf (by simp) h1', keep_map BNf (by simp) hb',
    keep_map BPf (by simp) hb, keep_map ROf (by simp) h1, keep_map ROf (by simp) h2]
  simp [keep, LOf, ROf, hv]
  rw [keep_map LOf (by simp) h2, keep_map ROf (by simp) h2]

theorem mem_midW_abs {m : ℕ} {b r1 : List ℤ} (hb : ∀ x ∈ b, x.natAbs ≤ m)
    (h1 : ∀ x ∈ r1, x.natAbs ≤ m) {e : En} (he : e ∈ midW b r1) : e.1.natAbs ≤ m := by
  simp only [midW, List.mem_append, List.mem_map, List.mem_reverse] at he
  rcases he with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · simpa using h1 v hv
  · simpa using hb v hv
  · simpa using hb v hv
  · simpa using h1 v hv

theorem mem_LO_abs {m : ℕ} {l : List ℤ} (hl : ∀ x ∈ l, x.natAbs ≤ m) {e : En}
    (he : e ∈ l.reverse.map LOf) : e.1.natAbs ≤ m ∧ e.2 = .LO := by
  simp only [List.mem_map, List.mem_reverse] at he
  obtain ⟨v, hv, rfl⟩ := he; exact ⟨by simpa using hl v hv, rfl⟩

theorem mem_RO_abs {m : ℕ} {l : List ℤ} (hl : ∀ x ∈ l, x.natAbs ≤ m) {e : En}
    (he : e ∈ l.map ROf) : e.1.natAbs ≤ m ∧ e.2 = .RO := by
  simp only [List.mem_map] at he
  obtain ⟨v, hv, rfl⟩ := he; exact ⟨by simpa using hl v hv, rfl⟩

/-- Alignment after inserting a new top entry `v = ±(m+1)` outside the block. -/
theorem ins_aligned {m : ℕ} {b r1 r2 : List ℤ} {v : ℤ} (hv : v.natAbs = m + 1)
    (hb : ∀ x ∈ b, x.natAbs ≤ m) (h1 : ∀ x ∈ r1, x.natAbs ≤ m) (h2 : ∀ x ∈ r2, x.natAbs ≤ m) :
    Aligned (full b (r1 ++ v :: r2)) ↔ Aligned (full b (r1 ++ r2)) ∧
      ∀ x y z, [x, y, z].Sublist (full b (r1 ++ v :: r2)) →
        (keep m x = false ∨ keep m y = false ∨ keep m z = false) → ¬ patt x y z := by
  rw [aligned_iff_filter _ (keep m), full_ins_filter hv hb h1 h2]

theorem sub_mem {α} {l L : List α} (h : l.Sublist L) {a : α} (ha : a ∈ l) : a ∈ L := h.subset ha

theorem keep_true {m : ℕ} {e : En} (h : e.1.natAbs ≤ m) : keep m e = true := by
  simp [keep]; omega

@[simp] theorem absN (m : ℕ) : ((m:ℤ) + 1).natAbs = m + 1 := by omega
@[simp] theorem absNN (m : ℕ) : (-((m:ℤ) + 1)).natAbs = m + 1 := by omega

/-- new patterns for a plus insertion (`+(m+1)` in the window) -/
theorem plus_new {m : ℕ} (hm : 1 ≤ m) {b r1 r2 : List ℤ}
    (hb : ∀ x ∈ b, x.natAbs ≤ m) (h1 : ∀ x ∈ r1, x.natAbs ≤ m) (h2 : ∀ x ∈ r2, x.natAbs ≤ m) :
    (∀ x y z, [x, y, z].Sublist (full b (r1 ++ ((m:ℤ)+1) :: r2)) →
        (keep m x = false ∨ keep m y = false ∨ keep m z = false) → ¬ patt x y z) ↔
      ∀ z ∈ r2, ∀ x ∈ r2.reverse.map LOf ++ midW b r1, x.1 ≠ succ z := by
  have hP1 := @mem_LO_abs m r2 h2
  have hR := @mem_RO_abs m r2 h2
  have hM := @mem_midW_abs m b r1 hb h1
  rw [full_ins]
  constructor
  · intro H z hz x hx hxz
    have hxa : x.1.natAbs ≤ m := by
      rcases List.mem_append.mp hx with h | h
      · exact (hP1 h).1
      · exact hM h
    have hs : [x, ROf ((m:ℤ)+1), ROf z].Sublist
        (r2.reverse.map LOf ++ LOf ((m:ℤ)+1) :: (midW b r1 ++ ROf ((m:ℤ)+1) :: r2.map ROf)) := by
      have := sub3_of_mem (e := ROf ((m:ℤ)+1))
        (P := r2.reverse.map LOf ++ LOf ((m:ℤ)+1) :: midW b r1) (S := r2.map ROf)
        (x := x) (z := ROf z) (by
          rcases List.mem_append.mp hx with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
          (List.mem_map_of_mem hz)
      simpa using this
    apply H _ _ _ hs (Or.inr (Or.inl (by simp [keep, ROf, absN])))
    have hzl := h2 z hz
    have hle := succ_le_N hzl
    refine ⟨by simp [inB, ROf], by simp [inB, ROf], by simp [inB, ROf], by simpa [ROf] using hxz, ?_⟩
    left; refine ⟨rfl, ?_⟩
    simp only [ROf]; rw [hxz]; rw [hxz] at hxa
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; rw [h] at hxa; omega
  · intro H x y z hs hk hp
    obtain ⟨hb1, hb2, hb3, hsu, hc⟩ := hp
    rcases sub3_split hs with hA | ⟨rfl, hyz⟩ | ⟨rfl, _, _⟩ | ⟨rfl, hxy⟩
    · rw [← List.append_assoc] at hA
      rcases sub3_split hA with hA1 | ⟨rfl, hyz⟩ | ⟨rfl, hx, hz⟩ | ⟨rfl, hxy⟩
      · -- no new entry
        have hall : ∀ e ∈ [x, y, z], e.1.natAbs ≤ m := by
          intro e he
          rcases List.mem_append.mp (sub_mem hA1 he) with h | h
          · rcases List.mem_append.mp h with h | h
            · exact (hP1 h).1
            · exact hM h
          · exact (hR h).1
        simp [keep_true (hall x (by simp)), keep_true (hall y (by simp)),
          keep_true (hall z (by simp))] at hk
      · have hy : y ∈ r2.map ROf := sub_mem hyz (by simp)
        have hz : z ∈ r2.map ROf := sub_mem hyz (by simp)
        rcases hc with ⟨_, hlt⟩ | ⟨hBP, _⟩
        · have := (hR hy).1; simp [ROf] at hlt; omega
        · rw [(hR hy).2] at hBP; cases hBP
      · obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp hz
        exact H z0 hz0 x hx (by simpa [ROf] using hsu)
      · have hx : x ∈ r2.reverse.map LOf ++ midW b r1 := sub_mem hxy (by simp)
        have hxa : x.1.natAbs ≤ m := by
          rcases List.mem_append.mp hx with h | h
          · exact (hP1 h).1
          · exact hM h
        simp only [ROf, succ_N] at hsu; omega
    · -- x = -(m+1) on the left
      have hz : z ∈ midW b r1 ++ ROf ((m:ℤ)+1) :: r2.map ROf := sub_mem hyz (by simp)
      simp only [LOf] at hsu
      rcases List.mem_append.mp hz with h | h
      · exact succ_ne_negN (hM h) hsu.symm
      · rcases List.mem_cons.mp h with h | h
        · subst h; simp only [ROf, succ_N] at hsu; omega
        · exact succ_ne_negN (hR h).1 hsu.symm
    · rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [LOf] at h
    · have hy : y ∈ r2.reverse.map LOf := sub_mem hxy (by simp)
      rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [(hP1 hy).2] at h <;> cases h

/-- new patterns for a minus insertion (`-(m+1)` in the window) -/
theorem minus_new {m : ℕ} (hm : 1 ≤ m) {b r1 r2 : List ℤ}
    (hb : ∀ x ∈ b, x.natAbs ≤ m) (h1 : ∀ x ∈ r1, x.natAbs ≤ m) (h2 : ∀ x ∈ r2, x.natAbs ≤ m) :
    (∀ x y z, [x, y, z].Sublist (full b (r1 ++ (-((m:ℤ)+1)) :: r2)) →
        (keep m x = false ∨ keep m y = false ∨ keep m z = false) → ¬ patt x y z) ↔
      (∀ x y, [x, y].Sublist (r2.reverse.map LOf ++ midW b r1) → x.1 = -(m:ℤ) → y.2 = .RO →
          -(m:ℤ) < y.1 → False) ∧
      (∀ y z, [y, z].Sublist (midW b r1 ++ ROf (-((m:ℤ)+1)) :: r2.map ROf) → y.2 = .BP →
          y.1 < m → z.1 = m → ¬ inB z.2 → False) := by
  have hP1 := @mem_LO_abs m r2 h2
  have hR := @mem_RO_abs m r2 h2
  have hM := @mem_midW_abs m b r1 hb h1
  have hPM : ∀ {e}, e ∈ r2.reverse.map LOf ++ midW b r1 → e.1.natAbs ≤ m := by
    intro e he; rcases List.mem_append.mp he with h | h
    · exact (hP1 h).1
    · exact hM h
  rw [full_ins]
  constructor
  · intro H
    constructor
    · intro x y hxy hx hy hlt
      have hs : [x, y, ROf (-((m:ℤ)+1))].Sublist
          (r2.reverse.map LOf ++ LOf (-((m:ℤ)+1)) ::
            (midW b r1 ++ ROf (-((m:ℤ)+1)) :: r2.map ROf)) := by
        have h0 : [x, y].Sublist (r2.reverse.map LOf ++ LOf (-((m:ℤ)+1)) :: midW b r1) := by
          rw [List.sublist_append_iff] at hxy
          obtain ⟨l1, l2, hl, s1, s2⟩ := hxy
          rw [hl]; exact s1.append (s2.cons _)
        have := h0.append ((List.Sublist.refl [ROf (-((m:ℤ)+1))]).append (List.nil_sublist (r2.map ROf)))
        simpa using this
      apply H _ _ _ hs (Or.inr (Or.inr (by simp [keep, ROf]; omega)))
      refine ⟨by simp [hy, inB], by simp [hy, inB], by simp [inB, ROf], ?_,
        Or.inl ⟨hy, by rw [hx]; exact hlt⟩⟩
      show x.1 = succ (-((m:ℤ)+1))
      rw [hx, succ_negN hm]
    · intro y z hyz hy hlt hz hzB
      have hs : [LOf (-((m:ℤ)+1)), y, z].Sublist
          (r2.reverse.map LOf ++ LOf (-((m:ℤ)+1)) ::
            (midW b r1 ++ ROf (-((m:ℤ)+1)) :: r2.map ROf)) := by
        have := (List.nil_sublist (r2.reverse.map LOf)).append (hyz.cons_cons (LOf (-((m:ℤ)+1))))
        simpa using this
      apply H _ _ _ hs (Or.inl (by simp [keep, LOf]))
      refine ⟨by simp [inB, LOf], fun h => hzB h.2, by simp [inB, LOf], ?_, Or.inr ⟨hy, by rw [hz]; exact hlt⟩⟩
      show (-(-((m:ℤ)+1))) = succ z.1
      rw [hz]; unfold succ; rw [if_neg (by omega)]; ring
  · rintro ⟨H1, H2⟩ x y z hs hk hp
    obtain ⟨hb1, hb2, hb3, hsu, hc⟩ := hp
    rcases sub3_split hs with hA | ⟨rfl, hyz⟩ | ⟨rfl, _, _⟩ | ⟨rfl, hxy⟩
    · rw [← List.append_assoc] at hA
      rcases sub3_split hA with hA1 | ⟨rfl, hyz⟩ | ⟨rfl, hx, hz⟩ | ⟨rfl, hxy⟩
      · have hall : ∀ e ∈ [x, y, z], e.1.natAbs ≤ m := by
          intro e he
          rcases List.mem_append.mp (sub_mem hA1 he) with h | h
          · exact hPM h
          · exact (hR h).1
        simp [keep_true (hall x (by simp)), keep_true (hall y (by simp)),
          keep_true (hall z (by simp))] at hk
      · have hz : z ∈ r2.map ROf := sub_mem hyz (by simp)
        simp only [ROf] at hsu
        exact succ_ne_negN (hR hz).1 hsu.symm
      · rcases hc with ⟨_, hlt⟩ | ⟨hBP, _⟩
        · have := hPM hx; simp [ROf] at hlt; omega
        · simp [ROf] at hBP
      · have hx : x ∈ r2.reverse.map LOf ++ midW b r1 := sub_mem hxy (by simp)
        have hy : y ∈ r2.reverse.map LOf ++ midW b r1 := sub_mem hxy (by simp)
        simp only [ROf, succ_negN hm] at hsu
        rcases hc with ⟨hRO, hlt⟩ | ⟨_, hlt⟩
        · exact H1 x y hxy hsu hRO (by rw [← hsu]; exact hlt)
        · have := hPM hy; simp [ROf] at hlt; omega
    · -- x = +(m+1) on the left
      have hy : y ∈ midW b r1 ++ ROf (-((m:ℤ)+1)) :: r2.map ROf := sub_mem hyz (by simp)
      have hz : z ∈ midW b r1 ++ ROf (-((m:ℤ)+1)) :: r2.map ROf := sub_mem hyz (by simp)
      have hzabs : z.1 = m := by
        simp only [LOf, neg_neg] at hsu
        rcases List.mem_append.mp hz with h | h
        · exact succ_eq_N hm (hM h) hsu.symm
        · rcases List.mem_cons.mp h with h | h
          · subst h; simp only [ROf, succ_negN hm] at hsu; omega
          · exact succ_eq_N hm (hR h).1 hsu.symm
      have hyabs : y.1 ≤ m := by
        rcases List.mem_append.mp hy with h | h
        · have := hM h; omega
        · rcases List.mem_cons.mp h with h | h
          · subst h; simp [ROf]; omega
          · have := (hR h).1; omega
      rcases hc with ⟨_, hlt⟩ | ⟨hBP, hlt⟩
      · simp [LOf] at hlt; omega
      · exact H2 y z hyz hBP (by rw [← hzabs]; exact hlt) hzabs (fun h => hb2 ⟨by simp [hBP, inB], h⟩)
    · rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [LOf] at h
    · have hx : x ∈ r2.reverse.map LOf := sub_mem hxy (by simp)
      simp only [LOf, neg_neg, succ_N] at hsu
      have := (hP1 hx).1; omega

/-! windows: signed permutations -/

/-- `w` is the window of a signed permutation of `[m]` -/
def SPw (m : ℕ) (w : List ℤ) : Prop := (w.map Int.natAbs).Perm (List.range' 1 m)

theorem SPw.abs {m : ℕ} {w : List ℤ} (h : SPw m w) {x : ℤ} (hx : x ∈ w) :
    1 ≤ x.natAbs ∧ x.natAbs ≤ m := by
  have : x.natAbs ∈ List.range' 1 m := h.subset (List.mem_map_of_mem hx)
  simp [List.mem_range'] at this; omega

theorem SPw.exists {m : ℕ} {w : List ℤ} (h : SPw m w) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m) :
    ∃ y ∈ w, y.natAbs = k := by
  have : k ∈ w.map Int.natAbs := h.symm.subset (by rw [List.mem_range'_1]; omega)
  simpa using this

theorem SPw.nodup {m : ℕ} {w : List ℤ} (h : SPw m w) : (w.map Int.natAbs).Nodup :=
  h.nodup_iff.mpr (List.nodup_range' 1)

theorem nodupAbs_disj {l1 l2 : List ℤ} (h : ((l1 ++ l2).map Int.natAbs).Nodup) {a b : ℤ}
    (ha : a ∈ l1) (hb : b ∈ l2) : a.natAbs ≠ b.natAbs := by
  rw [List.map_append, List.nodup_append] at h
  exact h.2.2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)

theorem nodupAbs_neg {l : List ℤ} (h : (l.map Int.natAbs).Nodup) (h0 : ∀ x ∈ l, x ≠ 0) {a : ℤ}
    (ha : a ∈ l) (hb : -a ∈ l) : False := by
  have := List.inj_on_of_nodup_map h ha hb (by simp)
  have := h0 a ha; omega

/-- upward closed (w.r.t. `succ`, below the top value `m`) -/
def UC (m : ℕ) (D : List ℤ) : Prop := ∀ z ∈ D, z ≠ (m:ℤ) → succ z ∈ D

theorem mem_midW {b r1 : List ℤ} {e : En} :
    e ∈ midW b r1 ↔ (∃ v ∈ r1, e = LOf v) ∨ (∃ v ∈ b, e = BNf v) ∨ (∃ v ∈ b, e = BPf v) ∨
      (∃ v ∈ r1, e = ROf v) := by
  simp only [midW, List.mem_append, List.mem_map, List.mem_reverse]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩))
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩))

theorem succ_abs {m : ℕ} (hm : 1 ≤ m) {z : ℤ} (hz : z.natAbs ≤ m) (hzm : z ≠ m) (hz0 : z ≠ 0) :
    1 ≤ (succ z).natAbs ∧ (succ z).natAbs ≤ m := by
  unfold succ; split_ifs <;> omega

/-- the plus-insertion condition is upward closure of the suffix -/
theorem plus_cond_iff {m : ℕ} (hm : 1 ≤ m) {b r1 r2 : List ℤ} (hw : SPw m (b ++ (r1 ++ r2))) :
    (∀ z ∈ r2, ∀ x ∈ r2.reverse.map LOf ++ midW b r1, x.1 ≠ succ z) ↔ UC m r2 := by
  have hnd := hw.nodup
  have h0 : ∀ x ∈ b ++ (r1 ++ r2), x ≠ 0 := fun x hx => by have := hw.abs hx; omega
  have hab : ∀ x ∈ b ++ (r1 ++ r2), x.natAbs ≤ m := fun x hx => (hw.abs hx).2
  constructor
  · intro H z hz hzm
    have hzw : z ∈ b ++ (r1 ++ r2) := by simp [hz]
    obtain ⟨h1, h2⟩ := succ_abs hm (hab z hzw) hzm (h0 z hzw)
    obtain ⟨y, hy, hya⟩ := hw.exists h1 h2
    rcases Int.natAbs_eq_natAbs_iff.mp hya with rfl | rfl
    · simp only [List.mem_append] at hy
      rcases hy with hy | hy | hy
      · exact absurd rfl (H z hz (BPf (succ z)) (List.mem_append_right _
          (mem_midW.mpr (Or.inr (Or.inr (Or.inl ⟨_, hy, rfl⟩))))))
      · exact absurd rfl (H z hz (ROf (succ z)) (List.mem_append_right _
          (mem_midW.mpr (Or.inr (Or.inr (Or.inr ⟨_, hy, rfl⟩))))))
      · exact hy
    · simp only [List.mem_append] at hy
      rcases hy with hy | hy | hy
      · exact absurd (by simp [BNf]) (H z hz (BNf (-succ z)) (List.mem_append_right _
          (mem_midW.mpr (Or.inr (Or.inl ⟨_, hy, rfl⟩)))))
      · exact absurd (by simp [LOf]) (H z hz (LOf (-succ z)) (List.mem_append_right _
          (mem_midW.mpr (Or.inl ⟨_, hy, rfl⟩))))
      · exact absurd (by simp [LOf]) (H z hz (LOf (-succ z)) (List.mem_append_left _
          (List.mem_map_of_mem (List.mem_reverse.mpr hy))))
  · intro H z hz x hx hxz
    have hzw : z ∈ b ++ (r1 ++ r2) := by simp [hz]
    by_cases hzm : z = m
    · have hxa : x.1.natAbs ≤ m := by
        rcases List.mem_append.mp hx with h | h
        · exact (mem_LO_abs (fun x hx => hab x (by simp [hx])) h).1
        · exact mem_midW_abs (fun x hx => hab x (by simp [hx])) (fun x hx => hab x (by simp [hx])) h
      rw [hxz, hzm] at hxa; unfold succ at hxa; split_ifs at hxa <;> omega
    have hs := H z hz hzm
    -- succ z ∈ r2, but x (value succ z) sits elsewhere
    have hnd2 : ((b ++ r1) ++ r2).map Int.natAbs |>.Nodup := by simpa using hnd
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      simp only [List.mem_reverse] at hv
      simp only [LOf] at hxz
      -- v ∈ r2 and -v = succ z ∈ r2
      have hnd3 : (r2.map Int.natAbs).Nodup := by
        rw [List.map_append, List.map_append] at hnd; exact (List.nodup_append.mp
          (List.nodup_append.mp hnd).2.1).2.1
      exact nodupAbs_neg hnd3 (fun x hx => h0 x (by simp [hx])) hv (by rw [hxz]; exact hs)
    · rcases mem_midW.mp h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · simp only [LOf] at hxz
        exact nodupAbs_disj (a := v) hnd2 (by simp [hv]) hs (by rw [← hxz]; simp)
      · simp only [BNf] at hxz
        exact nodupAbs_disj (a := v) hnd2 (by simp [hv]) hs (by rw [← hxz]; simp)
      · simp only [BPf] at hxz
        exact nodupAbs_disj (a := v) hnd2 (by simp [hv]) hs (by rw [← hxz])
      · simp only [ROf] at hxz
        exact nodupAbs_disj (a := v) hnd2 (by simp [hv]) hs (by rw [← hxz])

theorem sub2_of_mem {α} {P S : List α} {x y : α} (hx : x ∈ P) (hy : y ∈ S) :
    [x, y].Sublist (P ++ S) := by
  have := (List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr hy)
  simpa using this

theorem sub2_split {α} {P S : List α} {x y : α} (h : [x, y].Sublist (P ++ S)) :
    [x, y].Sublist P ∨ (x ∈ P ∧ y ∈ S) ∨ [x, y].Sublist S := by
  rw [List.sublist_append_iff] at h
  obtain ⟨l1, l2, hl, h1, h2⟩ := h
  match l1, hl with
  | [], hl => simp at hl; subst hl; exact Or.inr (Or.inr h2)
  | [a], hl =>
    simp at hl; obtain ⟨rfl, rfl⟩ := hl
    exact Or.inr (Or.inl ⟨by simpa using h1, by simpa using h2⟩)
  | [a, c], hl => simp at hl; obtain ⟨rfl, rfl, rfl⟩ := hl; exact Or.inl h1
  | a :: c :: d :: l, hl => simp at hl

/-- the second minus condition (the `+(m+1)` on the left as the first letter) -/
theorem M2_iff {m : ℕ} (hm : 1 ≤ m) {b r1 r2 : List ℤ} (hw : SPw m (b ++ (r1 ++ r2))) :
    (∀ y z, [y, z].Sublist (midW b r1 ++ ROf (-((m:ℤ)+1)) :: r2.map ROf) → y.2 = .BP →
        y.1 < m → z.1 = m → ¬ inB z.2 → False) ↔ (b = [] ∨ ((m:ℤ) ∉ r1 ∧ (m:ℤ) ∉ r2)) := by
  have hnd := hw.nodup
  have hab : ∀ x ∈ b ++ (r1 ++ r2), x.natAbs ≤ m := fun x hx => (hw.abs hx).2
  constructor
  · intro H
    by_contra hc
    push_neg at hc
    obtain ⟨hb, hr⟩ := hc
    obtain ⟨c, bs, rfl⟩ := List.exists_cons_of_ne_nil hb
    have hcm : c < m := by
      have h1 := hab c (by simp)
      have : c ≠ m := by
        intro hcm
        have hmb : (m:ℤ) ∈ c :: bs := by simp [hcm]
        by_cases h : (m:ℤ) ∈ r1
        · exact nodupAbs_disj (a := (m:ℤ)) hnd hmb (by simp [h]) rfl
        · exact nodupAbs_disj (a := (m:ℤ)) hnd hmb (by simp [hr h]) rfl
      omega
    have hzm : ROf (m:ℤ) ∈ r1.map ROf ++ ROf (-((m:ℤ)+1)) :: r2.map ROf := by
      by_cases h : ((m:ℤ)) ∈ r1
      · exact List.mem_append_left _ (List.mem_map_of_mem h)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (hr h)))
    apply H (BPf c) (ROf m) _ rfl hcm rfl (by simp [ROf, inB])
    have e : midW (c :: bs) r1 ++ ROf (-((m:ℤ)+1)) :: r2.map ROf =
        (r1.reverse.map LOf ++ ((c :: bs).reverse.map BNf ++ (c :: bs).map BPf)) ++
          (r1.map ROf ++ ROf (-((m:ℤ)+1)) :: r2.map ROf) := by
      simp [midW]
    rw [e]
    exact sub2_of_mem (by simp [BPf]) hzm
  · rintro hc y z hyz hy hlt hz hzB
    have e : midW b r1 ++ ROf (-((m:ℤ)+1)) :: r2.map ROf =
        r1.reverse.map LOf ++ (b.reverse.map BNf ++ (b.map BPf ++
          (r1.map ROf ++ ROf (-((m:ℤ)+1)) :: r2.map ROf))) := by
      simp [midW]
    rw [e] at hyz
    have noLO : ∀ e ∈ r1.reverse.map LOf, e.2 = .LO := by
      intro e he; obtain ⟨v, _, rfl⟩ := List.mem_map.mp he; rfl
    have noBN : ∀ e ∈ b.reverse.map BNf, e.2 = .BN := by
      intro e he; obtain ⟨v, _, rfl⟩ := List.mem_map.mp he; rfl
    rcases sub2_split hyz with h | ⟨h, _⟩ | h
    · rw [noLO y (h.subset (by simp))] at hy; cases hy
    · rw [noLO y h] at hy; cases hy
    rcases sub2_split h with h | ⟨h, _⟩ | h
    · rw [noBN y (h.subset (by simp))] at hy; cases hy
    · rw [noBN y h] at hy; cases hy
    have hyb : y ∈ b.map BPf ++ (r1.map ROf ++ ROf (-((m:ℤ)+1)) :: r2.map ROf) := h.subset (by simp)
    have hzT : z ∈ b.map BPf ++ (r1.map ROf ++ ROf (-((m:ℤ)+1)) :: r2.map ROf) := h.subset (by simp)
    have hbne : b ≠ [] := by
      intro hb; subst hb
      simp only [List.map_nil, List.nil_append, List.mem_append, List.mem_map, List.mem_cons] at hyb
      rcases hyb with ⟨v, _, rfl⟩ | rfl | ⟨v, _, rfl⟩ <;> simp [ROf] at hy
    rcases hc with hc | ⟨h1, h2⟩
    · exact hbne hc
    simp only [List.mem_append, List.mem_map, List.mem_cons] at hzT
    rcases hzT with ⟨v, _, rfl⟩ | ⟨v, hv, rfl⟩ | rfl | ⟨v, hv, rfl⟩
    · exact hzB (by simp [BPf, inB])
    · simp [ROf] at hz; subst hz; exact h1 hv
    · simp [ROf] at hz; omega
    · simp [ROf] at hz; subst hz; exact h2 hv

theorem gt_negm {m : ℕ} {a : ℤ} (h1 : a.natAbs ≤ m) (h2 : a.natAbs ≠ m) : -(m:ℤ) < a := by omega

/-- the first minus condition (`-(m+1)` in the window as the last letter) -/
theorem M1_iff {m : ℕ} (hm : 1 ≤ m) {b r1 r2 : List ℤ} (hw : SPw m (b ++ (r1 ++ r2)))
    (hbpos : ∀ x ∈ b, 0 < x) :
    (∀ x y, [x, y].Sublist (r2.reverse.map LOf ++ midW b r1) → x.1 = -(m:ℤ) → y.2 = .RO →
        -(m:ℤ) < y.1 → False) ↔
      (((m:ℤ) ∈ r2 ∨ (m:ℤ) ∈ b) → r1 = []) ∧ (m:ℤ) ∉ r1 ∧
        ((-(m:ℤ)) ∈ r1 → ∃ u, r1 = u ++ [-(m:ℤ)]) := by
  have hnd := hw.nodup
  have hab : ∀ x ∈ b ++ (r1 ++ r2), x.natAbs ≤ m := fun x hx => (hw.abs hx).2
  have e : r2.reverse.map LOf ++ midW b r1 =
      (r2.reverse.map LOf ++ (r1.reverse.map LOf ++ (b.reverse.map BNf ++ b.map BPf))) ++
        r1.map ROf := by simp [midW]
  rw [e]
  have hnd12 : ((r1 ++ r2).map Int.natAbs).Nodup :=
    ((List.sublist_append_right b (r1 ++ r2)).map _).nodup hnd
  have hndb : ((b ++ r1).map Int.natAbs).Nodup :=
    ((by simp : (b ++ r1).Sublist (b ++ (r1 ++ r2))).map _).nodup hnd
  have hnd1 : (r1.map Int.natAbs).Nodup :=
    ((List.sublist_append_left r1 r2).map _).nodup hnd12
  constructor
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · intro hm2; by_contra hr1
      obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hr1
      have ha : a.natAbs ≤ m := hab a (by simp)
      rcases hm2 with hm2 | hm2
      · have hne : a.natAbs ≠ m := by
          have := nodupAbs_disj (a := a) (b := (m:ℤ)) hnd12 (by simp) hm2; simpa using this
        exact H (LOf m) (ROf a) (sub2_of_mem (by simp [hm2, LOf]) (by simp [ROf])) (by simp [LOf]) rfl
          (by simp [ROf]; exact gt_negm ha hne)
      · have hne : a.natAbs ≠ m := by
          have := nodupAbs_disj (a := (m:ℤ)) (b := a) hndb hm2 (by simp); simpa [eq_comm] using this
        exact H (BNf m) (ROf a) (sub2_of_mem (by simp [hm2, BNf]) (by simp [ROf])) (by simp [BNf]) rfl
          (by simp [ROf]; exact gt_negm ha hne)
    · intro hm1
      exact H (LOf m) (ROf m) (sub2_of_mem (by simp [hm1, LOf]) (by simp [hm1, ROf])) (by simp [LOf])
        rfl (by simp [ROf]; omega)
    · intro hm1
      obtain ⟨s, t, hst⟩ := List.append_of_mem hm1
      cases t with
      | nil => exact ⟨s, hst⟩
      | cons a t =>
        exfalso
        have hsub : [ROf (-(m:ℤ)), ROf a].Sublist (r1.map ROf) := by
          rw [hst]
          have := (List.nil_sublist (s.map ROf)).append
            (((List.singleton_sublist.mpr (List.mem_cons_self (a := ROf a) (l := t.map ROf))).cons_cons
              (ROf (-(m:ℤ)))))
          simpa using this
        have ha : a.natAbs ≤ m := hab a (by simp [hst])
        have hne : a.natAbs ≠ m := by
          intro hc
          have h1 : (-(m:ℤ)) ∈ r1 := hm1
          have h2 : a ∈ r1 := by simp [hst]
          have := List.inj_on_of_nodup_map hnd1 h1 h2 (by simp [hc])
          rw [hst] at hnd1
          have hnd1' := hnd1
          simp only [List.map_append, List.map_cons] at hnd1'
          have := (List.nodup_append.mp hnd1').2.1
          simp at this
          omega
        exact H (ROf (-(m:ℤ))) (ROf a) (List.Sublist.trans hsub (List.sublist_append_right _ _))
          (by simp [ROf]) rfl (by simp [ROf]; exact gt_negm ha hne)
  · rintro ⟨c1, c2, c3⟩ x y hxy hx hy hlt
    have tagF : ∀ e ∈ r2.reverse.map LOf ++ (r1.reverse.map LOf ++ (b.reverse.map BNf ++ b.map BPf)),
        e.2 ≠ .RO := by
      intro e he
      simp only [List.mem_append, List.mem_map, List.mem_reverse] at he
      rcases he with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ <;> simp [LOf, BNf, BPf]
    rcases sub2_split hxy with h | ⟨h, hyr⟩ | h
    · exact tagF y (h.subset (by simp)) hy
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hyr
      have hr1 : r1 ≠ [] := by rintro rfl; simp at ha
      simp only [List.mem_append, List.mem_map, List.mem_reverse] at h
      rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · simp [LOf] at hx; subst hx; exact hr1 (c1 (Or.inl hv))
      · simp [LOf] at hx; subst hx; exact c2 hv
      · simp [BNf] at hx; subst hx; exact hr1 (c1 (Or.inr hv))
      · simp [BPf] at hx; have := hbpos v hv; omega
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (h.subset (by simp) : x ∈ r1.map ROf)
      simp [ROf] at hx; subst hx
      obtain ⟨u, rfl⟩ := c3 hv
      have hnu : (-(m:ℤ)) ∉ u := by
        intro hu
        have := hnd1; simp only [List.map_append] at this
        have := (List.nodup_append.mp this).2.2 _ (List.mem_map_of_mem hu) _ (by simp : (m:ℕ) ∈ [(-(m:ℤ))].map Int.natAbs)
        exact this (by simp)
      rw [List.map_append] at h
      rcases sub2_split h with h' | ⟨h', _⟩ | h'
      · obtain ⟨w, hw, hw'⟩ := List.mem_map.mp (h'.subset (by simp) : ROf (-(m:ℤ)) ∈ u.map ROf)
        simp [ROf] at hw'; subst hw'; exact hnu hw
      · obtain ⟨w, hw, hw'⟩ := List.mem_map.mp h'
        simp [ROf] at hw'; subst hw'; exact hnu hw
      · have := h'.length_le; simp at this

/-! cover count (Lemma 4.2 of the paper) -/

/-- number of pairs `i < j` with `P l[i] l[j]` -/
def pairs (P : ℤ → ℤ → Prop) [DecidableRel P] : List ℤ → ℕ
  | [] => 0
  | a :: l => l.countP (fun x => decide (P a x)) + pairs P l

theorem pairs_ins (P : ℤ → ℤ → Prop) [DecidableRel P] (A B : List ℤ) (v : ℤ) :
    pairs P (A ++ v :: B) = pairs P (A ++ B) + A.countP (fun x => decide (P x v)) +
      B.countP (fun x => decide (P v x)) := by
  induction A with
  | nil => simp [pairs]; ring
  | cons a A ih =>
    simp only [List.cons_append, pairs, ih, List.countP_append, List.countP_cons]
    split_ifs <;> omega

/-- `|Cov(π)|` by Lemma 4.2: `[[i]]` for `π(i) = -1`, `((i j))` for `π(i) = π(j)+`,
`((-j i))` for `π(-j) = π(i)+` (with `i < j`) -/
def cov (w : List ℤ) : ℕ :=
  w.count (-1) + pairs (fun a b => a = succ b) w + pairs (fun a b => -b = succ a) w

theorem count_zero_of_abs {m : ℕ} {l : List ℤ} (hl : ∀ x ∈ l, x.natAbs ≤ m) {v : ℤ}
    (hv : m < v.natAbs) : l.count v = 0 := by
  rw [List.count_eq_zero]; intro h; have := hl v h; omega

theorem cov_plus {m : ℕ} (hm : 1 ≤ m) {A B : List ℤ} (hA : ∀ x ∈ A, x.natAbs ≤ m)
    (hB : ∀ x ∈ B, x.natAbs ≤ m) :
    cov (A ++ ((m:ℤ)+1) :: B) = cov (A ++ B) + B.count (m:ℤ) := by
  unfold cov
  rw [pairs_ins, pairs_ins]
  have h1 : A.countP (fun x => decide (x = succ ((m:ℤ)+1))) = 0 := by
    rw [List.countP_eq_zero]; intro a ha; have := hA a ha; simp [succ_N]; omega
  have h2 : B.countP (fun x => decide ((m:ℤ)+1 = succ x)) = B.count (m:ℤ) := by
    rw [List.count_eq_countP]; apply List.countP_congr; intro x hx
    have := hB x hx
    simp only [decide_eq_true_eq, beq_iff_eq]; constructor
    · intro h; exact (succ_eq_N hm this h.symm)
    · intro h; rw [h, succ_nat]
  have h3 : A.countP (fun x => decide (-((m:ℤ)+1) = succ x)) = 0 := by
    rw [List.countP_eq_zero]; intro a ha; have := hA a ha
    simpa using (succ_ne_negN this).symm
  have h4 : B.countP (fun x => decide (-x = succ ((m:ℤ)+1))) = 0 := by
    rw [List.countP_eq_zero]; intro a ha; have := hB a ha; simp [succ_N]; omega
  have h5 : (A ++ ((m:ℤ)+1) :: B).count (-1) = (A ++ B).count (-1) := by
    have : ¬ ((m:ℤ)+1) = -1 := by omega
    simp [List.count_cons, this]
  rw [h1, h2, h3, h4, h5]; ring

theorem cov_minus {m : ℕ} (hm : 1 ≤ m) {A B : List ℤ} (hA : ∀ x ∈ A, x.natAbs ≤ m)
    (hB : ∀ x ∈ B, x.natAbs ≤ m) :
    cov (A ++ (-((m:ℤ)+1)) :: B) = cov (A ++ B) + A.count (-(m:ℤ)) + A.count (m:ℤ) +
      B.count (m:ℤ) := by
  unfold cov
  rw [pairs_ins, pairs_ins]
  have h1 : A.countP (fun x => decide (x = succ (-((m:ℤ)+1)))) = A.count (-(m:ℤ)) := by
    rw [List.count_eq_countP, succ_negN hm]; apply List.countP_congr; intro x _; simp
  have h2 : B.countP (fun x => decide (-((m:ℤ)+1) = succ x)) = 0 := by
    rw [List.countP_eq_zero]; intro a ha; have := hB a ha
    simpa using (succ_ne_negN this).symm
  have h3 : A.countP (fun x => decide (-(-((m:ℤ)+1)) = succ x)) = A.count (m:ℤ) := by
    rw [List.count_eq_countP]; apply List.countP_congr; intro x hx
    have := hA x hx
    simp only [neg_neg, decide_eq_true_eq, beq_iff_eq]; constructor
    · intro h; exact (succ_eq_N hm this h.symm)
    · intro h; rw [h, succ_nat]
  have h4 : B.countP (fun x => decide (-x = succ (-((m:ℤ)+1)))) = B.count (m:ℤ) := by
    rw [List.count_eq_countP, succ_negN hm]; apply List.countP_congr; intro x _
    simp only [decide_eq_true_eq, beq_iff_eq]; omega
  have h5 : (A ++ (-((m:ℤ)+1)) :: B).count (-1) = (A ++ B).count (-1) := by
    have : ¬ (-((m:ℤ)+1)) = -1 := by omega
    simp [List.count_cons]; omega
  rw [h1, h2, h3, h4, h5]; ring

/-! signed-permutation windows under insertion / deletion of `±(m+1)` -/

theorem range'_succ_right (m : ℕ) : List.range' 1 (m+1) = List.range' 1 m ++ [m+1] := by
  rw [List.range'_concat]; simp; omega

theorem SPw_ins_iff {m : ℕ} {A B : List ℤ} {v : ℤ} (hv : v.natAbs = m + 1) :
    SPw (m+1) (A ++ v :: B) ↔ SPw m (A ++ B) := by
  unfold SPw
  rw [range'_succ_right]
  have : ((A ++ v :: B).map Int.natAbs).Perm ((A ++ B).map Int.natAbs ++ [m+1]) := by
    simp only [List.map_append, List.map_cons, hv]
    have := (List.perm_middle (a := m+1) (l₁ := A.map Int.natAbs) (l₂ := B.map Int.natAbs))
    refine this.trans ?_
    simpa using (List.perm_append_comm (l₁ := [m+1]) (l₂ := A.map Int.natAbs ++ B.map Int.natAbs))
  constructor
  · intro h; exact (List.perm_append_right_iff _).mp (this.symm.trans h)
  · intro h; exact this.trans (h.append_right _)

theorem SPw_len {m : ℕ} {w : List ℤ} (h : SPw m w) : w.length = m := by
  have := h.length_eq; simpa using this

/-- all lists of length `k` with entries in `[-n, n]` -/
def Lists (n : ℕ) : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | k + 1 => ((Finset.Icc (-(n:ℤ)) n) ×ˢ Lists n k).image (fun p => p.1 :: p.2)

theorem mem_Lists {n k : ℕ} {w : List ℤ} :
    w ∈ Lists n k ↔ w.length = k ∧ ∀ x ∈ w, x.natAbs ≤ n := by
  induction k generalizing w with
  | zero => cases w <;> simp [Lists]
  | succ k ih =>
    cases w with
    | nil => simp [Lists]
    | cons a w =>
      simp only [Lists, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists,
        List.cons.injEq, List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨x, l, ⟨⟨h1, h2⟩, hl⟩, rfl, rfl⟩
        rw [ih] at hl; exact ⟨by omega, by omega, hl.2⟩
      · rintro ⟨hl, ha, hw⟩
        exact ⟨a, w, ⟨⟨by omega, by omega⟩, ih.mpr ⟨by omega, hw⟩⟩, rfl, rfl⟩

/-- block condition: the first `t` entries are positive and increasing -/
def blockOK (t : ℕ) (w : List ℤ) : Prop :=
  t ≤ w.length ∧ (w.take t).Pairwise (· < ·) ∧ ∀ x ∈ w.take t, 0 < x

/-- membership in `H_α(231)` for `α = (t,1,…,1)` (join-pattern description, Prop. 5.22) -/
def InH (n t : ℕ) (w : List ℤ) : Prop :=
  SPw n w ∧ blockOK t w ∧ Aligned (full (w.take t) (w.drop t))

open Classical in
noncomputable def H (n t : ℕ) : Finset (List ℤ) := (Lists n n).filter (InH n t)

theorem mem_H {n t : ℕ} {w : List ℤ} : w ∈ H n t ↔ InH n t w := by
  classical
  unfold H; rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨mem_Lists.mpr ⟨SPw_len h.1, fun x hx => (h.1.abs hx).2⟩, h⟩

theorem take_app {b x : List ℤ} {t : ℕ} (hb : b.length = t) : (b ++ x).take t = b := by
  subst hb; simp
theorem drop_app {b x : List ℤ} {t : ℕ} (hb : b.length = t) : (b ++ x).drop t = x := by
  subst hb; simp

theorem blockOK_app {b x y : List ℤ} {t : ℕ} (hb : b.length = t) :
    blockOK t (b ++ x) ↔ blockOK t (b ++ y) := by
  unfold blockOK; rw [take_app hb, take_app hb]; simp [hb]

theorem InH_plus {m t : ℕ} (hm : 1 ≤ m) {b r1 r2 : List ℤ} (hb : b.length = t) :
    InH (m+1) t (b ++ (r1 ++ ((m:ℤ)+1) :: r2)) ↔ InH m t (b ++ (r1 ++ r2)) ∧ UC m r2 := by
  unfold InH
  rw [take_app hb, drop_app hb, take_app hb, drop_app hb, blockOK_app hb (y := r1 ++ r2)]
  have e : b ++ (r1 ++ ((m:ℤ)+1) :: r2) = (b ++ r1) ++ ((m:ℤ)+1) :: r2 := by simp
  rw [e, SPw_ins_iff (by simp), ← List.append_assoc]
  constructor
  · rintro ⟨hs, hbk, hal⟩
    have hab : ∀ x ∈ b ++ (r1 ++ r2), x.natAbs ≤ m := fun x hx => (hs.abs (by simpa using hx)).2
    have hb' : ∀ x ∈ b, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    have h1 : ∀ x ∈ r1, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    have h2 : ∀ x ∈ r2, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    rw [ins_aligned (by simp) hb' h1 h2, plus_new hm hb' h1 h2] at hal
    refine ⟨⟨hs, hbk, hal.1⟩, (plus_cond_iff hm (by simpa using hs)).mp hal.2⟩
  · rintro ⟨⟨hs, hbk, hal⟩, huc⟩
    have hab : ∀ x ∈ b ++ (r1 ++ r2), x.natAbs ≤ m := fun x hx => (hs.abs (by simpa using hx)).2
    have hb' : ∀ x ∈ b, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    have h1 : ∀ x ∈ r1, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    have h2 : ∀ x ∈ r2, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    refine ⟨hs, hbk, ?_⟩
    rw [ins_aligned (by simp) hb' h1 h2, plus_new hm hb' h1 h2]
    exact ⟨hal, (plus_cond_iff hm (by simpa using hs)).mpr huc⟩

/-- window-level minus condition -/
def MinusOK (m : ℕ) (b r1 r2 : List ℤ) : Prop :=
  (((m:ℤ) ∈ r2 ∨ (m:ℤ) ∈ b) → r1 = []) ∧ (m:ℤ) ∉ r1 ∧
    ((-(m:ℤ)) ∈ r1 → ∃ u, r1 = u ++ [-(m:ℤ)]) ∧ (b = [] ∨ ((m:ℤ) ∉ r1 ∧ (m:ℤ) ∉ r2))

theorem InH_minus {m t : ℕ} (hm : 1 ≤ m) {b r1 r2 : List ℤ} (hb : b.length = t) :
    InH (m+1) t (b ++ (r1 ++ (-((m:ℤ)+1)) :: r2)) ↔ InH m t (b ++ (r1 ++ r2)) ∧ MinusOK m b r1 r2 := by
  unfold InH
  rw [take_app hb, drop_app hb, take_app hb, drop_app hb, blockOK_app hb (y := r1 ++ r2)]
  have e : b ++ (r1 ++ (-((m:ℤ)+1)) :: r2) = (b ++ r1) ++ (-((m:ℤ)+1)) :: r2 := by simp
  rw [e, SPw_ins_iff (by simp; omega), ← List.append_assoc]
  constructor
  · rintro ⟨hs, hbk, hal⟩
    have hs' : SPw m (b ++ (r1 ++ r2)) := by simpa using hs
    have hab : ∀ x ∈ b ++ (r1 ++ r2), x.natAbs ≤ m := fun x hx => (hs'.abs hx).2
    have hb' : ∀ x ∈ b, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    have h1 : ∀ x ∈ r1, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    have h2 : ∀ x ∈ r2, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    have hbpos : ∀ x ∈ b, 0 < x := by
      have := hbk.2.2; rwa [List.append_assoc, take_app hb] at this
    rw [ins_aligned (by simp; omega) hb' h1 h2, minus_new hm hb' h1 h2] at hal
    obtain ⟨hal, hM1, hM2⟩ := hal
    rw [M1_iff hm hs' hbpos] at hM1
    rw [M2_iff hm hs'] at hM2
    exact ⟨⟨hs, hbk, hal⟩, hM1.1, hM1.2.1, hM1.2.2, hM2⟩
  · rintro ⟨⟨hs, hbk, hal⟩, c1, c2, c3, c4⟩
    have hs' : SPw m (b ++ (r1 ++ r2)) := by simpa using hs
    have hab : ∀ x ∈ b ++ (r1 ++ r2), x.natAbs ≤ m := fun x hx => (hs'.abs hx).2
    have hb' : ∀ x ∈ b, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    have h1 : ∀ x ∈ r1, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    have h2 : ∀ x ∈ r2, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    have hbpos : ∀ x ∈ b, 0 < x := by
      have := hbk.2.2; rwa [List.append_assoc, take_app hb] at this
    refine ⟨hs, hbk, ?_⟩
    rw [ins_aligned (by simp; omega) hb' h1 h2, minus_new hm hb' h1 h2, M1_iff hm hs' hbpos, M2_iff hm hs']
    exact ⟨hal, ⟨c1, c2, c3⟩, c4⟩

/-! roots: `m+1` at the end of the block -/

theorem full_root (b r : List ℤ) (v : ℤ) :
    full (b ++ [v]) r = r.reverse.map LOf ++ BNf v ::
      ((b.reverse.map BNf ++ b.map BPf) ++ BPf v :: r.map ROf) := by
  simp [full]

theorem root_aligned {m : ℕ} (hm : 1 ≤ m) {b r : List ℤ} (hb : ∀ x ∈ b, x.natAbs ≤ m)
    (hr : ∀ x ∈ r, x.natAbs ≤ m) :
    Aligned (full (b ++ [((m:ℤ)+1)]) r) ↔ Aligned (full b r) := by
  have hP := @mem_LO_abs m r hr
  have hR := @mem_RO_abs m r hr
  have hQ : ∀ e ∈ b.reverse.map BNf ++ b.map BPf, e.1.natAbs ≤ m := by
    intro e he
    simp only [List.mem_append, List.mem_map, List.mem_reverse] at he
    rcases he with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simpa using hb v hv
  have hfil : (full (b ++ [((m:ℤ)+1)]) r).filter (keep m) = full b r := by
    have hr' : ∀ x ∈ r.reverse, x.natAbs ≤ m := by simpa using hr
    have hb' : ∀ x ∈ b.reverse, x.natAbs ≤ m := by simpa using hb
    rw [full_root]
    simp only [full, List.filter_append, List.filter_cons, keep_map LOf (by simp) hr',
      keep_map BNf (by simp) hb', keep_map BPf (by simp) hb, keep_map ROf (by simp) hr]
    simp [keep, BNf, BPf]
    omega
  rw [aligned_iff_filter _ (keep m), hfil]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    intro x y z hs hk hp
    obtain ⟨hb1, hb2, hb3, hsu, hc⟩ := hp
    rw [full_root] at hs
    rcases sub3_split hs with hA | ⟨rfl, hyz⟩ | ⟨rfl, _, _⟩ | ⟨rfl, hxy⟩
    · rw [← List.append_assoc] at hA
      rcases sub3_split hA with hA1 | ⟨rfl, hyz⟩ | ⟨rfl, hx, hz⟩ | ⟨rfl, hxy⟩
      · have hall : ∀ e ∈ [x, y, z], e.1.natAbs ≤ m := by
          intro e he
          rcases List.mem_append.mp (sub_mem hA1 he) with h | h
          · rcases List.mem_append.mp h with h | h
            · exact (hP h).1
            · exact hQ e h
          · exact (hR h).1
        simp [keep_true (hall x (by simp)), keep_true (hall y (by simp)),
          keep_true (hall z (by simp))] at hk
      · have hy : y ∈ r.map ROf := sub_mem hyz (by simp)
        rcases hc with ⟨_, hlt⟩ | ⟨hBP, _⟩
        · have := (hR hy).1; simp [BPf] at hlt; omega
        · rw [(hR hy).2] at hBP; cases hBP
      · have := (hR hz).1
        rcases hc with ⟨h, _⟩ | ⟨_, hlt⟩
        · simp [BPf] at h
        · simp [BPf] at hlt; omega
      · have hx : x ∈ r.reverse.map LOf ++ (b.reverse.map BNf ++ b.map BPf) := sub_mem hxy (by simp)
        have hxa : x.1.natAbs ≤ m := by
          rcases List.mem_append.mp hx with h | h
          · exact (hP h).1
          · exact hQ x h
        simp only [BPf, succ_N] at hsu; omega
    · have hz : z ∈ (b.reverse.map BNf ++ b.map BPf) ++ BPf ((m:ℤ)+1) :: r.map ROf :=
        sub_mem hyz (by simp)
      simp only [BNf] at hsu
      rcases List.mem_append.mp hz with h | h
      · exact succ_ne_negN (hQ z h) hsu.symm
      · rcases List.mem_cons.mp h with h | h
        · subst h; simp only [BPf, succ_N] at hsu; omega
        · exact succ_ne_negN (hR h).1 hsu.symm
    · rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [BNf] at h
    · have hy : y ∈ r.reverse.map LOf := sub_mem hxy (by simp)
      rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [(hP hy).2] at h <;> cases h

theorem InH_root {m t : ℕ} (hm : 1 ≤ m) {b r : List ℤ} (hb : b.length = t) :
    InH (m+1) (t+1) (b ++ ((m:ℤ)+1) :: r) ↔ InH m t (b ++ r) := by
  unfold InH
  have hb1 : (b ++ [((m:ℤ)+1)]).length = t + 1 := by simp [hb]
  have e : b ++ ((m:ℤ)+1) :: r = (b ++ [((m:ℤ)+1)]) ++ r := by simp
  rw [e, take_app hb1, drop_app hb1, take_app hb, drop_app hb, ← e, SPw_ins_iff (by simp)]
  constructor
  · rintro ⟨hs, hbk, hal⟩
    have hab : ∀ x ∈ b ++ r, x.natAbs ≤ m := fun x hx => (hs.abs hx).2
    have hb' : ∀ x ∈ b, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    have hr : ∀ x ∈ r, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    refine ⟨hs, ?_, (root_aligned hm hb' hr).mp hal⟩
    obtain ⟨h1, h2, h3⟩ := hbk
    rw [e, take_app hb1] at h2 h3
    refine ⟨by simp [hb], ?_, ?_⟩
    · rw [take_app hb]; exact (List.pairwise_append.mp h2).1
    · rw [take_app hb]; intro x hx; exact h3 x (by simp [hx])
  · rintro ⟨hs, hbk, hal⟩
    have hab : ∀ x ∈ b ++ r, x.natAbs ≤ m := fun x hx => (hs.abs hx).2
    have hb' : ∀ x ∈ b, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    have hr : ∀ x ∈ r, x.natAbs ≤ m := fun x hx => hab x (by simp [hx])
    refine ⟨hs, ?_, (root_aligned hm hb' hr).mpr hal⟩
    obtain ⟨h1, h2, h3⟩ := hbk
    rw [take_app hb] at h2 h3
    refine ⟨by simp [hb], ?_, ?_⟩
    · rw [e, take_app hb1]
      refine List.pairwise_append.mpr ⟨h2, by simp, ?_⟩
      intro a ha c hc; simp at hc; subst hc; have := hb' a ha; omega
    · rw [e, take_app hb1]; intro x hx
      simp at hx; rcases hx with hx | hx
      · exact h3 x hx
      · subst hx; omega

end TB
