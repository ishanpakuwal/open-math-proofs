import Mathlib

namespace HarjuP1

def W (x : List (Fin 3)) : List (Fin 3) := [0] ++ x ++ [0, 2] ++ x ++ [1, 0] ++ x ++ [0, 2] ++ x ++ [0]

def SqFree {α : Type*} (l : List α) : Prop := ∀ u : List α, u ≠ [] → ¬ (u ++ u) <:+: l

def endSq (r : List (Fin 3)) : Bool :=
  (List.range (r.length / 2)).any (fun L' => r.take (L' + 1) == (r.drop (L' + 1)).take (L' + 1))

def hasSq (r : List (Fin 3)) : List (Fin 3) → Bool
  | [] => false
  | c :: l => endSq (c :: r) || hasSq (c :: r) l

def search (pre : List (Fin 3)) (r : List (Fin 3)) : ℕ → Bool
  | 0 => hasSq [] (W pre)
  | n + 1 => [0, 1, 2].all (fun c : Fin 3 => endSq (c :: r) || search (pre ++ [c]) (c :: r) n)

lemma search_succ (pre r : List (Fin 3)) (n : ℕ) : search pre r (n + 1) = true ↔
    ((endSq (0 :: r) = true ∨ search (pre ++ [0]) (0 :: r) n = true) ∧
     (endSq (1 :: r) = true ∨ search (pre ++ [1]) (1 :: r) n = true) ∧
     (endSq (2 :: r) = true ∨ search (pre ++ [2]) (2 :: r) n = true)) := by
  simp [search, List.all_cons, Bool.or_eq_true]

lemma endSq_sound {r : List (Fin 3)} (h : endSq r = true) :
    ∃ u : List (Fin 3), u ≠ [] ∧ (u ++ u) <:+ r.reverse := by
  unfold endSq at h
  rw [List.any_eq_true] at h
  obtain ⟨L', hL', he⟩ := h
  rw [List.mem_range] at hL'
  have he' : r.take (L' + 1) = (r.drop (L' + 1)).take (L' + 1) := by simpa using he
  refine ⟨(r.take (L' + 1)).reverse, ?_, ?_⟩
  · intro h0
    rw [List.reverse_eq_nil_iff, List.take_eq_nil_iff] at h0
    rcases h0 with h0 | h0
    · omega
    · subst h0; simp at hL'
  · refine ⟨((r.drop (L' + 1)).drop (L' + 1)).reverse, ?_⟩
    conv_rhs => rw [← List.take_append_drop (L' + 1) r]
    conv_rhs => rw [← List.take_append_drop (L' + 1) (r.drop (L' + 1))]
    rw [← he']
    simp [List.reverse_append]

lemma hasSq_sound {r l : List (Fin 3)} (h : hasSq r l = true) :
    ∃ u : List (Fin 3), u ≠ [] ∧ (u ++ u) <:+: (r.reverse ++ l) := by
  induction l generalizing r with
  | nil => simp [hasSq] at h
  | cons c l ih =>
    simp only [hasSq, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨u, hu, hs⟩ := endSq_sound h
      refine ⟨u, hu, ?_⟩
      have : (c :: r).reverse <+: r.reverse ++ c :: l := ⟨l, by simp⟩
      exact hs.isInfix.trans this.isInfix
    · obtain ⟨u, hu, hs⟩ := ih h
      refine ⟨u, hu, ?_⟩
      simpa using hs

lemma not_sqFree_of {l l' : List (Fin 3)} (h : ∃ u : List (Fin 3), u ≠ [] ∧ (u ++ u) <:+: l)
    (hl : l <:+: l') : ¬ SqFree l' := by
  obtain ⟨u, hu, hs⟩ := h
  exact fun hsf => hsf u hu (hs.trans hl)

lemma search_sound : ∀ (n : ℕ) (pre r : List (Fin 3)), search pre r n = true →
    r.reverse = [1, 0] ++ pre → ∀ x : List (Fin 3), x.length = n → ¬ SqFree (W (pre ++ x)) := by
  intro n
  induction n with
  | zero =>
    intro pre r h _ x hx
    rw [List.length_eq_zero_iff] at hx
    subst hx
    simp only [search] at h
    have := hasSq_sound h
    simp only [List.reverse_nil, List.nil_append, List.append_nil] at this ⊢
    exact not_sqFree_of this (List.infix_refl _)
  | succ n ih =>
    intro pre r h hr x hx
    obtain ⟨c, x', rfl⟩ : ∃ c x', x = c :: x' := by
      cases x with
      | nil => simp at hx
      | cons c x' => exact ⟨c, x', rfl⟩
    simp only [search, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      Bool.or_eq_true] at h
    have hc := h c (by fin_cases c <;> simp)
    rcases hc with hc | hc
    · obtain ⟨u, hu, hs⟩ := endSq_sound hc
      apply not_sqFree_of ⟨u, hu, hs.isInfix⟩
      rw [List.reverse_cons, hr]
      refine ⟨[0] ++ (pre ++ c :: x') ++ [0, 2] ++ (pre ++ c :: x'),
        x' ++ [0, 2] ++ (pre ++ c :: x') ++ [0], ?_⟩
      simp [W]
    · have := ih (pre ++ [c]) (c :: r) hc (by simp [hr]) x' (by simpa using hx)
      simpa using this



lemma endSq_complete {r u : List (Fin 3)} (hu : u ≠ []) (h : (u ++ u) <:+ r.reverse) :
    endSq r = true := by
  obtain ⟨s, hs⟩ := h
  have hr : r = u.reverse ++ u.reverse ++ s.reverse := by
    rw [← List.reverse_reverse r, ← hs]; simp
  have hlen : 0 < u.length := List.length_pos_iff.mpr hu
  unfold endSq
  rw [List.any_eq_true]
  refine ⟨u.length - 1, ?_, ?_⟩
  · rw [List.mem_range, hr]; simp; omega
  · have e : u.length - 1 + 1 = u.length := by omega
    rw [e, hr]
    simp [List.take_append_of_le_length, List.drop_append_of_le_length, List.append_assoc]

lemma hasSq_of_prefix : ∀ (l r p : List (Fin 3)), p <+: l → p ≠ [] → endSq (p.reverse ++ r) = true →
    hasSq r l = true := by
  intro l
  induction l with
  | nil => intro r p hp hne _; exact absurd (List.prefix_nil.mp hp) hne
  | cons c l ih =>
    intro r p hp hne he
    obtain ⟨p', rfl⟩ : ∃ p', p = c :: p' := by
      cases p with
      | nil => exact absurd rfl hne
      | cons d p' =>
        obtain ⟨t, ht⟩ := hp
        simp at ht; exact ⟨p', by rw [ht.1]⟩
    simp only [hasSq, Bool.or_eq_true]
    by_cases hp' : p' = []
    · subst hp'; left; simpa using he
    · right
      apply ih (c :: r) p' _ hp' (by simpa using he)
      obtain ⟨t, ht⟩ := hp
      exact ⟨t, by simpa using ht⟩

lemma sqFree_of_hasSq {l : List (Fin 3)} (h : hasSq [] l = false) : SqFree l := by
  intro u hu hi
  obtain ⟨s, t, hst⟩ := hi
  have := hasSq_of_prefix l [] (s ++ (u ++ u)) ⟨t, hst⟩ (by simp [hu])
    (by simpa using endSq_complete (r := (s ++ (u ++ u)).reverse) hu (by simp))
  rw [h] at this; exact absurd this (by simp)

set_option maxRecDepth 100000 in
theorem s24_120102 : search [1, 2, 0, 1, 0, 2] [2, 0, 1, 0, 2, 1, 0, 1] 18 = true := by decide +kernel

theorem s24_12010 : search [1, 2, 0, 1, 0] [0, 1, 0, 2, 1, 0, 1] 19 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inr s24_120102⟩

theorem s24_1201 : search [1, 2, 0, 1] [1, 0, 2, 1, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_12010, Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem s24_120210 : search [1, 2, 0, 2, 1, 0] [0, 1, 2, 0, 2, 1, 0, 1] 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem s24_120212 : search [1, 2, 0, 2, 1, 2] [2, 1, 2, 0, 2, 1, 0, 1] 18 = true := by decide +kernel

theorem s24_12021 : search [1, 2, 0, 2, 1] [1, 2, 0, 2, 1, 0, 1] 19 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_120210, Or.inl (by decide +kernel), Or.inr s24_120212⟩

theorem s24_1202 : search [1, 2, 0, 2] [2, 0, 2, 1, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s24_12021, Or.inl (by decide +kernel)⟩

theorem s24_120 : search [1, 2, 0] [0, 2, 1, 0, 1] 21 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s24_1201, Or.inr s24_1202⟩

theorem s24_12101 : search [1, 2, 1, 0, 1] [1, 0, 1, 2, 1, 0, 1] 19 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem s24_121020 : search [1, 2, 1, 0, 2, 0] [0, 2, 0, 1, 2, 1, 0, 1] 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem s24_121021 : search [1, 2, 1, 0, 2, 1] [1, 2, 0, 1, 2, 1, 0, 1] 18 = true := by decide +kernel

theorem s24_12102 : search [1, 2, 1, 0, 2] [2, 0, 1, 2, 1, 0, 1] 19 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_121020, Or.inr s24_121021, Or.inl (by decide +kernel)⟩

theorem s24_1210 : search [1, 2, 1, 0] [0, 1, 2, 1, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s24_12101, Or.inr s24_12102⟩

theorem s24_121 : search [1, 2, 1] [1, 2, 1, 0, 1] 21 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_1210, Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩

theorem s24_12 : search [1, 2] [2, 1, 0, 1] 22 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_120, Or.inr s24_121, Or.inl (by decide +kernel)⟩

theorem s24_1 : search [1] [1, 0, 1] 23 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inr s24_12⟩

set_option maxRecDepth 100000 in
theorem s24_201021 : search [2, 0, 1, 0, 2, 1] [1, 2, 0, 1, 0, 2, 0, 1] 18 = true := by decide +kernel

theorem s24_20102 : search [2, 0, 1, 0, 2] [2, 0, 1, 0, 2, 0, 1] 19 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s24_201021, Or.inl (by decide +kernel)⟩

theorem s24_2010 : search [2, 0, 1, 0] [0, 1, 0, 2, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inr s24_20102⟩

set_option maxRecDepth 100000 in
theorem s24_201202 : search [2, 0, 1, 2, 0, 2] [2, 0, 2, 1, 0, 2, 0, 1] 18 = true := by decide +kernel

theorem s24_20120 : search [2, 0, 1, 2, 0] [0, 2, 1, 0, 2, 0, 1] 19 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inr s24_201202⟩

set_option maxRecDepth 100000 in
theorem s24_201210 : search [2, 0, 1, 2, 1, 0] [0, 1, 2, 1, 0, 2, 0, 1] 18 = true := by decide +kernel

theorem s24_20121 : search [2, 0, 1, 2, 1] [1, 2, 1, 0, 2, 0, 1] 19 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_201210, Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩

theorem s24_2012 : search [2, 0, 1, 2] [2, 1, 0, 2, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_20120, Or.inr s24_20121, Or.inl (by decide +kernel)⟩

theorem s24_201 : search [2, 0, 1] [1, 0, 2, 0, 1] 21 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_2010, Or.inl (by decide +kernel), Or.inr s24_2012⟩

theorem s24_20 : search [2, 0] [0, 2, 0, 1] 22 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s24_201, Or.inl (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem s24_210120 : search [2, 1, 0, 1, 2, 0] [0, 2, 1, 0, 1, 2, 0, 1] 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem s24_210121 : search [2, 1, 0, 1, 2, 1] [1, 2, 1, 0, 1, 2, 0, 1] 18 = true := by decide +kernel

theorem s24_21012 : search [2, 1, 0, 1, 2] [2, 1, 0, 1, 2, 0, 1] 19 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_210120, Or.inr s24_210121, Or.inl (by decide +kernel)⟩

theorem s24_2101 : search [2, 1, 0, 1] [1, 0, 1, 2, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inr s24_21012⟩

theorem s24_210 : search [2, 1, 0] [0, 1, 2, 0, 1] 21 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s24_2101, Or.inl (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem s24_212010 : search [2, 1, 2, 0, 1, 0] [0, 1, 0, 2, 1, 2, 0, 1] 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem s24_212012 : search [2, 1, 2, 0, 1, 2] [2, 1, 0, 2, 1, 2, 0, 1] 18 = true := by decide +kernel

theorem s24_21201 : search [2, 1, 2, 0, 1] [1, 0, 2, 1, 2, 0, 1] 19 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_212010, Or.inl (by decide +kernel), Or.inr s24_212012⟩

set_option maxRecDepth 100000 in
theorem s24_212021 : search [2, 1, 2, 0, 2, 1] [1, 2, 0, 2, 1, 2, 0, 1] 18 = true := by decide +kernel

theorem s24_21202 : search [2, 1, 2, 0, 2] [2, 0, 2, 1, 2, 0, 1] 19 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s24_212021, Or.inl (by decide +kernel)⟩

theorem s24_2120 : search [2, 1, 2, 0] [0, 2, 1, 2, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s24_21201, Or.inr s24_21202⟩

theorem s24_212 : search [2, 1, 2] [2, 1, 2, 0, 1] 21 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_2120, Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩

theorem s24_21 : search [2, 1] [1, 2, 0, 1] 22 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_210, Or.inl (by decide +kernel), Or.inr s24_212⟩

theorem s24_2 : search [2] [2, 0, 1] 23 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s24_20, Or.inr s24_21, Or.inl (by decide +kernel)⟩

theorem s24_e : search [] [0, 1] 24 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s24_1, Or.inr s24_2⟩

theorem no_x_24 : ∀ x : List (Fin 3), x.length = 24 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 24 [] [0, 1] s24_e (by decide) x hx


set_option maxRecDepth 100000 in
theorem s25_120102 : search [1, 2, 0, 1, 0, 2] [2, 0, 1, 0, 2, 1, 0, 1] 19 = true := by decide +kernel

theorem s25_12010 : search [1, 2, 0, 1, 0] [0, 1, 0, 2, 1, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inr s25_120102⟩

theorem s25_1201 : search [1, 2, 0, 1] [1, 0, 2, 1, 0, 1] 21 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_12010, Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem s25_120210 : search [1, 2, 0, 2, 1, 0] [0, 1, 2, 0, 2, 1, 0, 1] 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem s25_120212 : search [1, 2, 0, 2, 1, 2] [2, 1, 2, 0, 2, 1, 0, 1] 19 = true := by decide +kernel

theorem s25_12021 : search [1, 2, 0, 2, 1] [1, 2, 0, 2, 1, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_120210, Or.inl (by decide +kernel), Or.inr s25_120212⟩

theorem s25_1202 : search [1, 2, 0, 2] [2, 0, 2, 1, 0, 1] 21 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s25_12021, Or.inl (by decide +kernel)⟩

theorem s25_120 : search [1, 2, 0] [0, 2, 1, 0, 1] 22 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s25_1201, Or.inr s25_1202⟩

theorem s25_12101 : search [1, 2, 1, 0, 1] [1, 0, 1, 2, 1, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem s25_121020 : search [1, 2, 1, 0, 2, 0] [0, 2, 0, 1, 2, 1, 0, 1] 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem s25_121021 : search [1, 2, 1, 0, 2, 1] [1, 2, 0, 1, 2, 1, 0, 1] 19 = true := by decide +kernel

theorem s25_12102 : search [1, 2, 1, 0, 2] [2, 0, 1, 2, 1, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_121020, Or.inr s25_121021, Or.inl (by decide +kernel)⟩

theorem s25_1210 : search [1, 2, 1, 0] [0, 1, 2, 1, 0, 1] 21 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s25_12101, Or.inr s25_12102⟩

theorem s25_121 : search [1, 2, 1] [1, 2, 1, 0, 1] 22 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_1210, Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩

theorem s25_12 : search [1, 2] [2, 1, 0, 1] 23 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_120, Or.inr s25_121, Or.inl (by decide +kernel)⟩

theorem s25_1 : search [1] [1, 0, 1] 24 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inr s25_12⟩

set_option maxRecDepth 100000 in
theorem s25_201021 : search [2, 0, 1, 0, 2, 1] [1, 2, 0, 1, 0, 2, 0, 1] 19 = true := by decide +kernel

theorem s25_20102 : search [2, 0, 1, 0, 2] [2, 0, 1, 0, 2, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s25_201021, Or.inl (by decide +kernel)⟩

theorem s25_2010 : search [2, 0, 1, 0] [0, 1, 0, 2, 0, 1] 21 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inr s25_20102⟩

set_option maxRecDepth 100000 in
theorem s25_201202 : search [2, 0, 1, 2, 0, 2] [2, 0, 2, 1, 0, 2, 0, 1] 19 = true := by decide +kernel

theorem s25_20120 : search [2, 0, 1, 2, 0] [0, 2, 1, 0, 2, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inr s25_201202⟩

set_option maxRecDepth 100000 in
theorem s25_201210 : search [2, 0, 1, 2, 1, 0] [0, 1, 2, 1, 0, 2, 0, 1] 19 = true := by decide +kernel

theorem s25_20121 : search [2, 0, 1, 2, 1] [1, 2, 1, 0, 2, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_201210, Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩

theorem s25_2012 : search [2, 0, 1, 2] [2, 1, 0, 2, 0, 1] 21 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_20120, Or.inr s25_20121, Or.inl (by decide +kernel)⟩

theorem s25_201 : search [2, 0, 1] [1, 0, 2, 0, 1] 22 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_2010, Or.inl (by decide +kernel), Or.inr s25_2012⟩

theorem s25_20 : search [2, 0] [0, 2, 0, 1] 23 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s25_201, Or.inl (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem s25_210120 : search [2, 1, 0, 1, 2, 0] [0, 2, 1, 0, 1, 2, 0, 1] 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem s25_210121 : search [2, 1, 0, 1, 2, 1] [1, 2, 1, 0, 1, 2, 0, 1] 19 = true := by decide +kernel

theorem s25_21012 : search [2, 1, 0, 1, 2] [2, 1, 0, 1, 2, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_210120, Or.inr s25_210121, Or.inl (by decide +kernel)⟩

theorem s25_2101 : search [2, 1, 0, 1] [1, 0, 1, 2, 0, 1] 21 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel), Or.inr s25_21012⟩

theorem s25_210 : search [2, 1, 0] [0, 1, 2, 0, 1] 22 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s25_2101, Or.inl (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem s25_212010 : search [2, 1, 2, 0, 1, 0] [0, 1, 0, 2, 1, 2, 0, 1] 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem s25_212012 : search [2, 1, 2, 0, 1, 2] [2, 1, 0, 2, 1, 2, 0, 1] 19 = true := by decide +kernel

theorem s25_21201 : search [2, 1, 2, 0, 1] [1, 0, 2, 1, 2, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_212010, Or.inl (by decide +kernel), Or.inr s25_212012⟩

set_option maxRecDepth 100000 in
theorem s25_212021 : search [2, 1, 2, 0, 2, 1] [1, 2, 0, 2, 1, 2, 0, 1] 19 = true := by decide +kernel

theorem s25_21202 : search [2, 1, 2, 0, 2] [2, 0, 2, 1, 2, 0, 1] 20 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s25_212021, Or.inl (by decide +kernel)⟩

theorem s25_2120 : search [2, 1, 2, 0] [0, 2, 1, 2, 0, 1] 21 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s25_21201, Or.inr s25_21202⟩

theorem s25_212 : search [2, 1, 2] [2, 1, 2, 0, 1] 22 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_2120, Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩

theorem s25_21 : search [2, 1] [1, 2, 0, 1] 23 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_210, Or.inl (by decide +kernel), Or.inr s25_212⟩

theorem s25_2 : search [2] [2, 0, 1] 24 = true :=
  (search_succ _ _ _).2 ⟨Or.inr s25_20, Or.inr s25_21, Or.inl (by decide +kernel)⟩

theorem s25_e : search [] [0, 1] 25 = true :=
  (search_succ _ _ _).2 ⟨Or.inl (by decide +kernel), Or.inr s25_1, Or.inr s25_2⟩

theorem no_x_25 : ∀ x : List (Fin 3), x.length = 25 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 25 [] [0, 1] s25_e (by decide) x hx


set_option maxRecDepth 100000 in
theorem s0_e : search [] [0, 1] 0 = true := by decide +kernel
theorem no_x_0 : ∀ x : List (Fin 3), x.length = 0 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 0 [] [0, 1] s0_e (by decide) x hx
set_option maxRecDepth 100000 in
theorem s1_e : search [] [0, 1] 1 = true := by decide +kernel

theorem no_x_1 : ∀ x : List (Fin 3), x.length = 1 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 1 [] [0, 1] s1_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s2_e : search [] [0, 1] 2 = true := by decide +kernel

theorem no_x_2 : ∀ x : List (Fin 3), x.length = 2 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 2 [] [0, 1] s2_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s3_e : search [] [0, 1] 3 = true := by decide +kernel

theorem no_x_3 : ∀ x : List (Fin 3), x.length = 3 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 3 [] [0, 1] s3_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s4_e : search [] [0, 1] 4 = true := by decide +kernel

theorem no_x_4 : ∀ x : List (Fin 3), x.length = 4 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 4 [] [0, 1] s4_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s5_e : search [] [0, 1] 5 = true := by decide +kernel

theorem no_x_5 : ∀ x : List (Fin 3), x.length = 5 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 5 [] [0, 1] s5_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s6_e : search [] [0, 1] 6 = true := by decide +kernel

theorem no_x_6 : ∀ x : List (Fin 3), x.length = 6 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 6 [] [0, 1] s6_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s7_e : search [] [0, 1] 7 = true := by decide +kernel

theorem no_x_7 : ∀ x : List (Fin 3), x.length = 7 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 7 [] [0, 1] s7_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s8_e : search [] [0, 1] 8 = true := by decide +kernel

theorem no_x_8 : ∀ x : List (Fin 3), x.length = 8 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 8 [] [0, 1] s8_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s10_e : search [] [0, 1] 10 = true := by decide +kernel

theorem no_x_10 : ∀ x : List (Fin 3), x.length = 10 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 10 [] [0, 1] s10_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s11_e : search [] [0, 1] 11 = true := by decide +kernel

theorem no_x_11 : ∀ x : List (Fin 3), x.length = 11 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 11 [] [0, 1] s11_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s12_e : search [] [0, 1] 12 = true := by decide +kernel

theorem no_x_12 : ∀ x : List (Fin 3), x.length = 12 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 12 [] [0, 1] s12_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s13_e : search [] [0, 1] 13 = true := by decide +kernel

theorem no_x_13 : ∀ x : List (Fin 3), x.length = 13 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 13 [] [0, 1] s13_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s14_e : search [] [0, 1] 14 = true := by decide +kernel

theorem no_x_14 : ∀ x : List (Fin 3), x.length = 14 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 14 [] [0, 1] s14_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s15_e : search [] [0, 1] 15 = true := by decide +kernel

theorem no_x_15 : ∀ x : List (Fin 3), x.length = 15 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 15 [] [0, 1] s15_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s17_e : search [] [0, 1] 17 = true := by decide +kernel

theorem no_x_17 : ∀ x : List (Fin 3), x.length = 17 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 17 [] [0, 1] s17_e (by decide) x hx

set_option maxRecDepth 100000 in
theorem s19_e : search [] [0, 1] 19 = true := by decide +kernel

theorem no_x_19 : ∀ x : List (Fin 3), x.length = 19 → ¬ SqFree (W x) := by
  intro x hx
  simpa using search_sound 19 [] [0, 1] s19_e (by decide) x hx

def x9 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_9 : x9.length = 9 ∧ SqFree (W x9) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x16 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_16 : x16.length = 16 ∧ SqFree (W x16) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x18 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_18 : x18.length = 18 ∧ SqFree (W x18) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x20 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_20 : x20.length = 20 ∧ SqFree (W x20) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x21 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_21 : x21.length = 21 ∧ SqFree (W x21) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x22 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_22 : x22.length = 22 ∧ SqFree (W x22) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x23 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_23 : x23.length = 23 ∧ SqFree (W x23) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x26 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_26 : x26.length = 26 ∧ SqFree (W x26) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x27 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_27 : x27.length = 27 ∧ SqFree (W x27) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x28 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_28 : x28.length = 28 ∧ SqFree (W x28) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x29 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_29 : x29.length = 29 ∧ SqFree (W x29) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x30 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_30 : x30.length = 30 ∧ SqFree (W x30) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x31 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_31 : x31.length = 31 ∧ SqFree (W x31) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x32 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_32 : x32.length = 32 ∧ SqFree (W x32) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x33 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_33 : x33.length = 33 ∧ SqFree (W x33) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x34 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_34 : x34.length = 34 ∧ SqFree (W x34) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x35 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_35 : x35.length = 35 ∧ SqFree (W x35) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x36 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_36 : x36.length = 36 ∧ SqFree (W x36) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x37 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_37 : x37.length = 37 ∧ SqFree (W x37) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x38 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_38 : x38.length = 38 ∧ SqFree (W x38) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x39 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_39 : x39.length = 39 ∧ SqFree (W x39) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x40 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_40 : x40.length = 40 ∧ SqFree (W x40) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x41 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_41 : x41.length = 41 ∧ SqFree (W x41) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x42 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_42 : x42.length = 42 ∧ SqFree (W x42) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x43 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_43 : x43.length = 43 ∧ SqFree (W x43) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x44 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_44 : x44.length = 44 ∧ SqFree (W x44) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x45 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_45 : x45.length = 45 ∧ SqFree (W x45) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x46 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_46 : x46.length = 46 ∧ SqFree (W x46) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x47 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_47 : x47.length = 47 ∧ SqFree (W x47) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x48 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_48 : x48.length = 48 ∧ SqFree (W x48) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x49 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_49 : x49.length = 49 ∧ SqFree (W x49) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x50 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_50 : x50.length = 50 ∧ SqFree (W x50) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x51 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_51 : x51.length = 51 ∧ SqFree (W x51) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x52 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_52 : x52.length = 52 ∧ SqFree (W x52) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x53 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_53 : x53.length = 53 ∧ SqFree (W x53) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x54 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_54 : x54.length = 54 ∧ SqFree (W x54) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x55 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_55 : x55.length = 55 ∧ SqFree (W x55) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x56 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_56 : x56.length = 56 ∧ SqFree (W x56) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x57 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_57 : x57.length = 57 ∧ SqFree (W x57) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x58 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_58 : x58.length = 58 ∧ SqFree (W x58) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x59 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_59 : x59.length = 59 ∧ SqFree (W x59) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩

def x60 : List (Fin 3) := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem ok_60 : x60.length = 60 ∧ SqFree (W x60) :=
  ⟨by decide, sqFree_of_hasSq (by decide +kernel)⟩


/-- **Harju's Problem 1, as stated, has a negative answer**: there is no word `x` of length 24
(nor of length 25) with `w_x = 0x02x10x02x0` square-free. -/
theorem problem1_no : ¬ ∀ n, 20 ≤ n → ∃ x : List (Fin 3), x.length = n ∧ SqFree (W x) := by
  intro h
  obtain ⟨x, hx, hs⟩ := h 24 (by norm_num)
  exact no_x_24 x hx hs

/-- The lengths `n ≤ 25` for which a suitable `x` exists are exactly 9, 16, 18, 20, 21, 22, 23. -/
theorem lengths_upto_25 (n : ℕ) (hn : n ≤ 25) :
    (∃ x : List (Fin 3), x.length = n ∧ SqFree (W x)) ↔ n ∈ ({9, 16, 18, 20, 21, 22, 23} : Finset ℕ) := by
  constructor
  · rintro ⟨x, hx, hs⟩
    interval_cases n <;> first | decide | (exfalso; exact no_x_0 x hx hs) | (exfalso; exact no_x_1 x hx hs) | (exfalso; exact no_x_2 x hx hs) | (exfalso; exact no_x_3 x hx hs) | (exfalso; exact no_x_4 x hx hs) | (exfalso; exact no_x_5 x hx hs) | (exfalso; exact no_x_6 x hx hs) | (exfalso; exact no_x_7 x hx hs) | (exfalso; exact no_x_8 x hx hs) | (exfalso; exact no_x_10 x hx hs) | (exfalso; exact no_x_11 x hx hs) | (exfalso; exact no_x_12 x hx hs) | (exfalso; exact no_x_13 x hx hs) | (exfalso; exact no_x_14 x hx hs) | (exfalso; exact no_x_15 x hx hs) | (exfalso; exact no_x_17 x hx hs) | (exfalso; exact no_x_19 x hx hs) | (exfalso; exact no_x_24 x hx hs) | (exfalso; exact no_x_25 x hx hs)
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨x9, ok_9⟩
    · exact ⟨x16, ok_16⟩
    · exact ⟨x18, ok_18⟩
    · exact ⟨x20, ok_20⟩
    · exact ⟨x21, ok_21⟩
    · exact ⟨x22, ok_22⟩
    · exact ⟨x23, ok_23⟩

/-- Suitable words exist for every length from 26 to 60 (computer search finds them up to 198). -/
theorem exists_26_60 (n : ℕ) (h1 : 26 ≤ n) (h2 : n ≤ 60) :
    ∃ x : List (Fin 3), x.length = n ∧ SqFree (W x) := by
  interval_cases n
  · exact ⟨x26, ok_26⟩
  · exact ⟨x27, ok_27⟩
  · exact ⟨x28, ok_28⟩
  · exact ⟨x29, ok_29⟩
  · exact ⟨x30, ok_30⟩
  · exact ⟨x31, ok_31⟩
  · exact ⟨x32, ok_32⟩
  · exact ⟨x33, ok_33⟩
  · exact ⟨x34, ok_34⟩
  · exact ⟨x35, ok_35⟩
  · exact ⟨x36, ok_36⟩
  · exact ⟨x37, ok_37⟩
  · exact ⟨x38, ok_38⟩
  · exact ⟨x39, ok_39⟩
  · exact ⟨x40, ok_40⟩
  · exact ⟨x41, ok_41⟩
  · exact ⟨x42, ok_42⟩
  · exact ⟨x43, ok_43⟩
  · exact ⟨x44, ok_44⟩
  · exact ⟨x45, ok_45⟩
  · exact ⟨x46, ok_46⟩
  · exact ⟨x47, ok_47⟩
  · exact ⟨x48, ok_48⟩
  · exact ⟨x49, ok_49⟩
  · exact ⟨x50, ok_50⟩
  · exact ⟨x51, ok_51⟩
  · exact ⟨x52, ok_52⟩
  · exact ⟨x53, ok_53⟩
  · exact ⟨x54, ok_54⟩
  · exact ⟨x55, ok_55⟩
  · exact ⟨x56, ok_56⟩
  · exact ⟨x57, ok_57⟩
  · exact ⟨x58, ok_58⟩
  · exact ⟨x59, ok_59⟩
  · exact ⟨x60, ok_60⟩


end HarjuP1

#print axioms HarjuP1.problem1_no
#print axioms HarjuP1.lengths_upto_25
#print axioms HarjuP1.exists_26_60
