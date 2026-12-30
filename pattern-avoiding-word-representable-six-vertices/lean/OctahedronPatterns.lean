import Mathlib

/-!
# The octahedron `K_{2,2,2}` is neither 132- nor 123-representable

A word `w` over the vertex set represents `G` if every vertex occurs in `w` and distinct
`x, y` are adjacent exactly when `x` and `y` alternate in `w`.  A graph is
`τ`-representable (Gao–Kitaev–Zhang, Mandelshtam) if for some labelling of its vertices
by `1, …, n` some word avoiding the pattern `τ` represents it.
-/

open List

namespace PatRep

abbrev V := Fin 6

/-- `x` and `y` alternate in `w`: deleting all other letters leaves no two equal
neighbouring letters. -/
def alt (w : List V) (x y : V) : Prop :=
  (w.filter (fun c => c == x || c == y)).IsChain (· ≠ ·)

instance (w : List V) (x y : V) : Decidable (alt w x y) := by
  unfold alt; infer_instance

/-- `w` contains the length-3 pattern described by `p` (on the values in order of
position). -/
def contains (p : V → V → V → Prop) (w : List V) : Prop :=
  ∃ a b c, [a, b, c] <+ w ∧ p a b c

/-- pattern 132: positions `i<j<k` with `w_i < w_k < w_j`. -/
def p132 (a b c : V) : Prop := a < c ∧ c < b
/-- pattern 123. -/
def p123 (a b c : V) : Prop := a < b ∧ b < c

instance : ∀ a b c, Decidable (p132 a b c) := fun _ _ _ => by unfold p132; infer_instance
instance : ∀ a b c, Decidable (p123 a b c) := fun _ _ _ => by unfold p123; infer_instance

/-- `G` is `p`-representable: some labelling `σ` (letter `x` stands for vertex `σ x`)
and some `p`-avoiding word represent `G`. -/
def Rep (p : V → V → V → Prop) (G : V → V → Prop) : Prop :=
  ∃ σ : Equiv.Perm V, ∃ w : List V, ¬ contains p w ∧ (∀ v, v ∈ w) ∧
    ∀ x y, x ≠ y → (G (σ x) (σ y) ↔ alt w x y)

/-- The octahedron `K_{2,2,2}` with parts `{0,1}, {2,3}, {4,5}`. -/
def oct (x y : V) : Prop := x.val / 2 ≠ y.val / 2

instance : ∀ x y, Decidable (oct x y) := fun _ _ => by unfold oct; infer_instance

/-! ### Every letter of degree ≥ 2 occurs at most twice -/

lemma split_first (x : V) : ∀ w : List V, x ∈ w → ∃ l r, w = l ++ x :: r ∧ x ∉ l
  | [], h => by simp at h
  | c :: t, h => by
    by_cases hc : c = x
    · exact ⟨[], t, by simp [hc], by simp⟩
    · have ht : x ∈ t := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hc
        · exact h
      obtain ⟨l, r, rfl, hl⟩ := split_first x t ht
      exact ⟨c :: l, r, by simp, by simp [hl, Ne.symm hc]⟩

lemma count_split {x : V} {l r : List V} (h : x ∉ l) : (l ++ x :: r).count x = r.count x + 1 := by
  rw [List.count_append, List.count_cons_self, List.count_eq_zero.2 h]; omega

lemma not_chain_xx (x : V) (L : List V) (h : L.IsChain (· ≠ ·)) (h2 : [x, x] <:+: L) : False := by
  have := h.infix h2
  simp at this

/-- If `a` does not occur between two consecutive copies of `x`, then `x` and `a` do not
alternate. -/
lemma mem_between {w l1 l2 l3 : List V} {x a : V} (hw : w = l1 ++ x :: (l2 ++ x :: l3))
    (hx : x ∉ l2) (h : alt w x a) : a ∈ l2 := by
  by_contra ha
  have hf : l2.filter (fun c => c == x || c == a) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    have h1 : c ≠ x := fun e => hx (e ▸ hc)
    have h2 : c ≠ a := fun e => ha (e ▸ hc)
    simp [h1, h2]
  unfold alt at h
  rw [hw] at h
  simp only [List.filter_append, List.filter_cons, beq_self_eq_true, Bool.true_or,
    ite_true, hf, List.nil_append] at h
  exact not_chain_xx x _ h ⟨List.filter (fun c => c == x || c == a) l1,
    List.filter (fun c => c == x || c == a) l3, by simp⟩

lemma cons_sub {u : V} {A R S : List V} (hu : u ∈ A) (h : R <+ S) : u :: R <+ A ++ S := by
  have : [u] ++ R <+ A ++ S := (List.singleton_sublist.2 hu).append h
  simpa using this

/-- Any three distinct letters, any order. -/
lemma all_orders {w : List V} {x a b : V} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (ha : alt w x a) (hb : alt w x b) (h3 : 3 ≤ w.count x) :
    [a, x, b] <+ w ∧ [b, x, a] <+ w ∧ [x, a, b] <+ w ∧ [x, b, a] <+ w ∧
      [a, b, x] <+ w ∧ [b, a, x] <+ w := by
  have m1 : x ∈ w := List.count_pos_iff.1 (by omega)
  obtain ⟨l1, r1, rfl, h1⟩ := split_first x w m1
  have c1 : 2 ≤ r1.count x := by
    rw [count_split h1] at h3; omega
  obtain ⟨l2, r2, rfl, h2⟩ := split_first x r1 (List.count_pos_iff.1 (by omega))
  have c2 : 1 ≤ r2.count x := by
    rw [count_split h2] at c1; omega
  obtain ⟨l3, l4, rfl, h3'⟩ := split_first x r2 (List.count_pos_iff.1 (by omega))
  have e1 : l1 ++ x :: (l2 ++ x :: (l3 ++ x :: l4)) = l1 ++ x :: (l2 ++ x :: (l3 ++ x :: l4)) := rfl
  have e2 : l1 ++ x :: (l2 ++ x :: (l3 ++ x :: l4)) =
      (l1 ++ x :: l2) ++ x :: (l3 ++ x :: l4) := by simp
  have a2 := mem_between e1 h2 ha
  have b2 := mem_between e1 h2 hb
  have a3 := mem_between e2 h3' ha
  have b3 := mem_between e2 h3' hb
  -- building blocks
  have T : ∀ u v : V, u ∈ l2 → v ∈ l3 → [u, x, v] <+ l1 ++ x :: (l2 ++ x :: (l3 ++ x :: l4)) := by
    intro u v hu hv
    apply List.Sublist.trans _ (List.sublist_append_right l1 _)
    apply List.Sublist.cons
    apply cons_sub hu
    apply List.Sublist.cons_cons
    apply cons_sub hv (List.nil_sublist _)
  have X : ∀ u v : V, u ∈ l2 → v ∈ l3 → [x, u, v] <+ l1 ++ x :: (l2 ++ x :: (l3 ++ x :: l4)) := by
    intro u v hu hv
    apply List.Sublist.trans _ (List.sublist_append_right l1 _)
    apply List.Sublist.cons_cons
    apply cons_sub hu
    apply List.Sublist.cons
    apply cons_sub hv (List.nil_sublist _)
  have Y : ∀ u v : V, u ∈ l2 → v ∈ l3 → [u, v, x] <+ l1 ++ x :: (l2 ++ x :: (l3 ++ x :: l4)) := by
    intro u v hu hv
    apply List.Sublist.trans _ (List.sublist_append_right l1 _)
    apply List.Sublist.cons
    apply cons_sub hu
    apply List.Sublist.cons
    apply cons_sub hv
    exact List.Sublist.cons_cons _ (List.nil_sublist _)
  exact ⟨T a b a2 b3, T b a b2 a3, X a b a2 b3, X b a b2 a3, Y a b a2 b3, Y b a b2 a3⟩

/-- A pattern is *total* if every three distinct values, in some order, form it. -/
def Total (p : V → V → V → Prop) : Prop :=
  ∀ x a b : V, a ≠ b → x ≠ a → x ≠ b →
    p a x b ∨ p b x a ∨ p x a b ∨ p x b a ∨ p a b x ∨ p b a x

lemma total132 : Total p132 := by unfold Total p132; decide
lemma total123 : Total p123 := by unfold Total p123; decide

/-- The "degree at least 2 means at most two copies" lemma (Gao–Kitaev–Zhang Thm 3.1,
Mandelshtam Thm 3.1, for length-3 patterns). -/
lemma count_le_two {p : V → V → V → Prop} (hp : Total p) {w : List V} (hw : ¬ contains p w)
    {x a b : V} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (ha : alt w x a) (hb : alt w x b) :
    w.count x ≤ 2 := by
  by_contra h
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := all_orders hab hxa hxb ha hb (by omega)
  rcases hp x a b hab hxa hxb with h | h | h | h | h | h
  · exact hw ⟨_, _, _, s1, h⟩
  · exact hw ⟨_, _, _, s2, h⟩
  · exact hw ⟨_, _, _, s3, h⟩
  · exact hw ⟨_, _, _, s4, h⟩
  · exact hw ⟨_, _, _, s5, h⟩
  · exact hw ⟨_, _, _, s6, h⟩

/-! ### The finite search -/

/-- Prefix-closed conditions satisfied by any candidate word for the octahedron. -/
def ok (p : V → V → V → Prop) (w : List V) : Prop :=
  (∀ x : V, w.count x ≤ 2) ∧ ¬ contains p w ∧
    ∀ x y z : V, y ≠ x → z ≠ x → y ≠ z → ¬ (¬ alt w x y ∧ ¬ alt w x z)

/-- Final condition. -/
def fin (w : List V) : Prop := (∀ v, v ∈ w) ∧ ∀ x : V, ∃ y, y ≠ x ∧ ¬ alt w x y

instance (p) [∀ a b c, Decidable (p a b c)] (w : List V) : Decidable (ok p w) := by
  unfold ok contains; infer_instance
instance (w : List V) : Decidable (fin w) := by unfold fin; infer_instance

lemma alt_prefix {w s : List V} {x y : V} (h : alt (w ++ s) x y) : alt w x y := by
  unfold alt at *
  rw [List.filter_append] at h
  exact h.left_of_append

lemma ok_prefix {p} {w s : List V} (h : ok p (w ++ s)) : ok p w := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x => le_trans (by simp [List.count_append]) (h1 x), ?_, ?_⟩
  · rintro ⟨a, b, c, hs, hp⟩
    exact h2 ⟨a, b, c, hs.trans (List.sublist_append_left _ _), hp⟩
  · intro x y z hy hz hyz ⟨n1, n2⟩
    exact h3 x y z hy hz hyz ⟨fun e => n1 (alt_prefix e), fun e => n2 (alt_prefix e)⟩

lemma ok_length {p} {w : List V} (h : ok p w) : w.length ≤ 12 := by
  have e : ∑ a ∈ (w : Multiset V).toFinset, (w : Multiset V).count a = w.length := by
    simpa using Multiset.toFinset_sum_count_eq (w : Multiset V)
  rw [← e]
  calc ∑ a ∈ (w : Multiset V).toFinset, (w : Multiset V).count a
      ≤ ∑ a : V, (w : Multiset V).count a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ ≤ ∑ _a : V, 2 := Finset.sum_le_sum (fun a _ => by simpa using h.1 a)
    _ = 12 := by simp

/-- Cheap checks used by the search. -/
def altB (w : List V) (x y : V) : Bool := decide (alt w x y)

/-- `true` only if some `[a, b]` occurs in `pre` with `p a b z`. -/
def bad (p : V → V → V → Prop) [∀ a b c, Decidable (p a b c)] : List V → V → Bool
  | [], _ => false
  | a :: t, z => t.any (fun b => decide (p a b z)) || bad p t z

lemma bad_sound (p : V → V → V → Prop) [∀ a b c, Decidable (p a b c)] :
    ∀ (pre : List V) (z : V), bad p pre z = true → ∃ a b, [a, b] <+ pre ∧ p a b z
  | [], _, h => by simp [bad] at h
  | a :: t, z, h => by
    simp only [bad, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨b, hb, hp⟩ | h
    · exact ⟨a, b, List.Sublist.cons_cons _ (List.singleton_sublist.2 hb), hp⟩
    · obtain ⟨a', b', hs, hp⟩ := bad_sound p t z h
      exact ⟨a', b', hs.cons _, hp⟩

/-- at most one non-alternating partner for every letter -/
def degB (w : List V) : Bool :=
  (List.finRange 6).all (fun x =>
    decide (((List.finRange 6).filter (fun y => y != x && !altB w x y)).length ≤ 1))

def stepB (p : V → V → V → Prop) [∀ a b c, Decidable (p a b c)] (pre : List V) (z : V) : Bool :=
  decide (pre.count z ≤ 1) && !bad p pre z && degB (pre ++ [z])

def finB (w : List V) : Bool :=
  (List.finRange 6).all (fun v => w.contains v) &&
    (List.finRange 6).all (fun x => (List.finRange 6).any (fun y => y != x && !altB w x y))

lemma degB_of_ok {p} {w : List V} (h : ok p w) : degB w = true := by
  unfold degB
  rw [List.all_eq_true]
  intro x _
  rw [decide_eq_true_eq]
  by_contra hl
  have hnd := (List.nodup_finRange 6).filter (fun y => y != x && !altB w x y)
  generalize hys : (List.finRange 6).filter (fun y => y != x && !altB w x y) = ys at hl hnd
  have mem : ∀ y, y ∈ ys → y ≠ x ∧ ¬ alt w x y := by
    intro y hy
    rw [← hys, List.mem_filter] at hy
    simpa [altB] using hy.2
  rcases ys with _ | ⟨y1, _ | ⟨y2, r⟩⟩
  · simp at hl
  · simp at hl
  · have d12 : y1 ≠ y2 := fun e => (List.nodup_cons.1 hnd).1 (by simp [e])
    have m1 := mem y1 (by simp)
    have m2 := mem y2 (by simp)
    exact h.2.2 x y1 y2 m1.1 m2.1 d12 ⟨m1.2, m2.2⟩

lemma stepB_of_ok {p} [∀ a b c, Decidable (p a b c)] {pre : List V} {z : V}
    (h : ok p (pre ++ [z])) : stepB p pre z = true := by
  unfold stepB
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, degB_of_ok h⟩
  · have := h.1 z; simp [List.count_append] at this; omega
  · by_contra hb
    obtain ⟨a, b, hs, hp⟩ := bad_sound p pre z (by simpa using hb)
    exact h.2.1 ⟨a, b, z, by simpa using hs.append (List.Sublist.refl [z]), hp⟩

lemma finB_of_fin {w : List V} (h : fin w) : finB w = true := by
  unfold finB
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_iff_mem]
  refine ⟨fun v _ => by simpa using h.1 v, fun x _ => ?_⟩
  obtain ⟨y, hy, hn⟩ := h.2 x
  exact ⟨y, List.mem_finRange y, by simp [hy, altB, hn]⟩

/-- Depth-first search: `true` means no extension of `pre` (within the fuel) is a word
satisfying `ok` and `fin`. -/
def search (p : V → V → V → Prop) [∀ a b c, Decidable (p a b c)] : ℕ → List V → Bool
  | 0, pre => !finB pre
  | n + 1, pre => !finB pre &&
      (List.finRange 6).all (fun z => !stepB p pre z || search p n (pre ++ [z]))

lemma search_sound (p : V → V → V → Prop) [∀ a b c, Decidable (p a b c)] :
    ∀ n (pre s : List V), search p n pre = true → ok p (pre ++ s) → s.length ≤ n →
      ¬ fin (pre ++ s)
  | 0, pre, s, hs, _, hl => by
    have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    intro hf
    simp [search, finB_of_fin (by simpa using hf)] at hs
  | n + 1, pre, [], hs, _, _ => by
    intro hf
    simp [search, finB_of_fin (by simpa using hf)] at hs
  | n + 1, pre, z :: s, hs, hok, hl => by
    simp only [search, Bool.and_eq_true, List.all_eq_true] at hs
    have hz := hs.2 z (List.mem_finRange z)
    have e : pre ++ z :: s = (pre ++ [z]) ++ s := by simp
    rw [e] at hok ⊢
    have h1 : ok p (pre ++ [z]) := ok_prefix hok
    have h2 : search p n (pre ++ [z]) = true := by
      simpa [stepB_of_ok h1] using hz
    exact search_sound p n (pre ++ [z]) s h2 hok (by simp at hl; omega)

/-! ### From a representation to the search conditions -/

lemma oct_two : ∀ v : V, ∃ u u' : V, u ≠ u' ∧ u ≠ v ∧ u' ≠ v ∧ oct v u ∧ oct v u' := by
  unfold oct; decide
lemma oct_one : ∀ v : V, ∃ u : V, u ≠ v ∧ ¬ oct v u := by unfold oct; decide
lemma oct_le_one : ∀ v u u' : V, u ≠ v → u' ≠ v → u ≠ u' → ¬ (¬ oct v u ∧ ¬ oct v u') := by
  unfold oct; decide

theorem not_rep (p : V → V → V → Prop) [∀ a b c, Decidable (p a b c)] (hp : Total p)
    (hs : search p 12 [] = true) : ¬ Rep p oct := by
  rintro ⟨σ, w, hw, hall, hrep⟩
  have hcount : ∀ x : V, w.count x ≤ 2 := by
    intro x
    obtain ⟨u, u', huu, hu, hu', h1, h2⟩ := oct_two (σ x)
    have n1 : σ.symm u ≠ σ.symm u' := fun e => huu (σ.symm.injective e)
    have n2 : x ≠ σ.symm u := fun e => hu (by rw [e]; simp)
    have n3 : x ≠ σ.symm u' := fun e => hu' (by rw [e]; simp)
    exact count_le_two hp hw n1 n2 n3 ((hrep _ _ n2).1 (by simpa using h1))
      ((hrep _ _ n3).1 (by simpa using h2))
  have hok : ok p w := by
    refine ⟨hcount, hw, ?_⟩
    intro x y z hy hz hyz ⟨n1, n2⟩
    have a1 : ¬ oct (σ x) (σ y) := fun e => n1 ((hrep x y (Ne.symm hy)).1 e)
    have a2 : ¬ oct (σ x) (σ z) := fun e => n2 ((hrep x z (Ne.symm hz)).1 e)
    exact oct_le_one (σ x) (σ y) (σ z) (fun e => hy (σ.injective e))
      (fun e => hz (σ.injective e)) (fun e => hyz (σ.injective e)) ⟨a1, a2⟩
  have hfin : fin w := by
    refine ⟨hall, fun x => ?_⟩
    obtain ⟨u, hu, hn⟩ := oct_one (σ x)
    have n2 : σ.symm u ≠ x := fun e => hu (by rw [← e]; simp)
    exact ⟨σ.symm u, n2, fun e => hn (by simpa using (hrep x _ (Ne.symm n2)).2 e)⟩
  exact search_sound p 12 [] w hs (by simpa using hok) (by simpa using ok_length hok)
    (by simpa using hfin)

theorem search132 : search p132 12 [] = true := by decide +kernel
theorem search123 : search p123 12 [] = true := by decide +kernel

/-- The octahedron is not 132-representable. -/
theorem oct_not_132 : ¬ Rep p132 oct := not_rep p132 total132 search132
/-- The octahedron is not 123-representable. -/
theorem oct_not_123 : ¬ Rep p123 oct := not_rep p123 total123 search123

/-- The octahedron is a circle graph: the 2-uniform word `0 1 2 3 4 5 1 0 3 2 5 4`
represents it. -/
theorem oct_circle : let w : List V := [0, 1, 2, 3, 4, 5, 1, 0, 3, 2, 5, 4]
    (∀ v, w.count v = 2) ∧ ∀ x y : V, x ≠ y → (oct x y ↔ alt w x y) := by
  unfold oct; decide

end PatRep

#print axioms PatRep.oct_not_132
#print axioms PatRep.oct_not_123
#print axioms PatRep.oct_circle
