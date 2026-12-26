import Mathlib

namespace TreePat

inductive BT where
  | leaf : BT
  | node : BT → BT → BT
  deriving DecidableEq

open BT

def BT.size : BT → ℕ
  | leaf => 0
  | node l r => l.size + r.size + 1

/-- subtree at an address; `false` = go to the left child, `true` = go to the right child -/
def sub : BT → List Bool → Option BT
  | t, [] => some t
  | leaf, _ :: _ => none
  | node l _, false :: p => sub l p
  | node _ r, true :: p => sub r p

def IsNode (t : BT) (p : List Bool) : Prop := ∃ l r, sub t p = some (node l r)

@[simp] lemma isNode_nil_leaf : ¬ IsNode leaf [] := by simp [IsNode, sub]
@[simp] lemma isNode_nil_node (l r : BT) : IsNode (node l r) [] := ⟨l, r, rfl⟩
@[simp] lemma isNode_leaf (p : List Bool) : ¬ IsNode leaf p := by
  cases p <;> simp [IsNode, sub]
@[simp] lemma isNode_left (l r : BT) (p) : IsNode (node l r) (false :: p) ↔ IsNode l p := by
  simp [IsNode, sub]
@[simp] lemma isNode_right (l r : BT) (p) : IsNode (node l r) (true :: p) ↔ IsNode r p := by
  simp [IsNode, sub]

lemma isNode_prefix : ∀ (t : BT) (p q : List Bool), IsNode t (p ++ q) → IsNode t p
  | leaf, p, q, h => by simp at h
  | node l r, [], q, _ => by simp
  | node l r, false :: p, q, h => by simpa using isNode_prefix l p q (by simpa using h)
  | node l r, true :: p, q, h => by simpa using isNode_prefix r p q (by simpa using h)

/-! ## The two patterns, literally as in the paper (Gregor–Mütze–Namrata, Section 2.2)
Pattern `31245` has root `r`, left child `a`, `a`'s right child `b`, right child `c`
of `r`, and `c`'s right child `d`.
* `(31245, 0-1-)` (pattern A): `a ∈ L(r)`, `b ∈ R(a)`, `c = c_R(r)`, `d ∈ R(c)`.
* `(31245, 1-0-)` (pattern B): `a = c_L(r)`, `b ∈ R(a)`, `c ∈ R(r)`, `d ∈ R(c)`.
(The `-` entries are "don't care"; we use the non-contiguous reading `0`, as in the
catalogue's statement.)  An occurrence is an injective map of the five pattern vertices to
nodes of the host tree; nodes are addressed by their paths from the root, and the five
addresses below are automatically distinct. -/

def ContainsA (t : BT) : Prop :=
  ∃ ρ s₁ s₂ s₃ : List Bool,
    IsNode t ρ ∧ IsNode t (ρ ++ false :: s₁) ∧ IsNode t (ρ ++ false :: s₁ ++ true :: s₂) ∧
    IsNode t (ρ ++ [true]) ∧ IsNode t (ρ ++ [true] ++ true :: s₃)

def ContainsB (t : BT) : Prop :=
  ∃ ρ s₁ s₂ s₃ : List Bool,
    IsNode t ρ ∧ IsNode t (ρ ++ [false]) ∧ IsNode t (ρ ++ [false] ++ true :: s₂) ∧
    IsNode t (ρ ++ true :: s₁) ∧ IsNode t (ρ ++ true :: s₁ ++ true :: s₃)

/-! ## Recursive description -/

/-- some node of `t` has a right child (i.e. `t` is not a left path) -/
def hasRight : BT → Bool
  | leaf => false
  | node l r => (r != leaf) || hasRight l || hasRight r

/-- the root of `t` has a right child -/
def rootRight : BT → Bool
  | node _ (node _ _) => true
  | _ => false

def avA : BT → Bool
  | leaf => true
  | node l r => avA l && avA r && !(hasRight l && rootRight r)

def avB : BT → Bool
  | leaf => true
  | node l r => avB l && avB r && !(rootRight l && hasRight r)

lemma hasRight_iff : ∀ t : BT, hasRight t = true ↔ ∃ s, IsNode t (s ++ [true])
  | leaf => by simp [hasRight]
  | node l r => by
    constructor
    · intro h
      simp only [hasRight, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rcases h with (h | h) | h
      · cases r with
        | leaf => exact absurd rfl h
        | node a b => exact ⟨[], by simp⟩
      · obtain ⟨s, hs⟩ := (hasRight_iff l).1 h
        exact ⟨false :: s, by simpa using hs⟩
      · obtain ⟨s, hs⟩ := (hasRight_iff r).1 h
        exact ⟨true :: s, by simpa using hs⟩
    · rintro ⟨s, hs⟩
      simp only [hasRight, Bool.or_eq_true, bne_iff_ne, ne_eq]
      match s, hs with
      | [], hs =>
        left; left
        intro hr; subst hr; simp at hs
      | false :: s, hs =>
        left; right; exact (hasRight_iff l).2 ⟨s, by simpa using hs⟩
      | true :: s, hs =>
        right; exact (hasRight_iff r).2 ⟨s, by simpa using hs⟩

lemma hasRight_iff' (t : BT) : hasRight t = true ↔ ∃ s₁ s₂, IsNode t (s₁ ++ true :: s₂) := by
  rw [hasRight_iff]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, [], hs⟩
  · rintro ⟨s₁, s₂, h⟩
    exact ⟨s₁, isNode_prefix t (s₁ ++ [true]) s₂ (by simpa using h)⟩

lemma rootRight_iff (t : BT) : rootRight t = true ↔ ∃ s, IsNode t (true :: s) := by
  constructor
  · intro h
    match t, h with
    | node _ (node a b), _ => exact ⟨[], by simp⟩
  · rintro ⟨s, hs⟩
    match t, hs with
    | leaf, hs => simp at hs
    | node _ leaf, hs => simp at hs
    | node _ (node _ _), _ => rfl

lemma containsA_node (l r : BT) :
    ContainsA (node l r) ↔ ContainsA l ∨ ContainsA r ∨ (hasRight l = true ∧ rootRight r = true) := by
  constructor
  · rintro ⟨ρ, s₁, s₂, s₃, h0, h1, h2, h3, h4⟩
    match ρ with
    | [] =>
      right; right
      refine ⟨(hasRight_iff' l).2 ⟨s₁, s₂, by simpa using h2⟩, (rootRight_iff r).2 ⟨s₃, by simpa using h4⟩⟩
    | false :: ρ =>
      left; exact ⟨ρ, s₁, s₂, s₃, by simpa using h0, by simpa using h1, by simpa using h2,
        by simpa using h3, by simpa using h4⟩
    | true :: ρ =>
      right; left; exact ⟨ρ, s₁, s₂, s₃, by simpa using h0, by simpa using h1, by simpa using h2,
        by simpa using h3, by simpa using h4⟩
  · rintro (⟨ρ, s₁, s₂, s₃, h0, h1, h2, h3, h4⟩ | ⟨ρ, s₁, s₂, s₃, h0, h1, h2, h3, h4⟩ | ⟨hl, hr⟩)
    · exact ⟨false :: ρ, s₁, s₂, s₃, by simpa using h0, by simpa using h1, by simpa using h2,
        by simpa using h3, by simpa using h4⟩
    · exact ⟨true :: ρ, s₁, s₂, s₃, by simpa using h0, by simpa using h1, by simpa using h2,
        by simpa using h3, by simpa using h4⟩
    · obtain ⟨s₁, s₂, h2⟩ := (hasRight_iff' l).1 hl
      obtain ⟨s₃, h4⟩ := (rootRight_iff r).1 hr
      refine ⟨[], s₁, s₂, s₃, by simp, ?_, by simpa using h2, ?_, by simpa using h4⟩
      · simpa using isNode_prefix l s₁ (true :: s₂) h2
      · simpa using isNode_prefix r [] (true :: s₃) h4

lemma containsB_node (l r : BT) :
    ContainsB (node l r) ↔ ContainsB l ∨ ContainsB r ∨ (rootRight l = true ∧ hasRight r = true) := by
  constructor
  · rintro ⟨ρ, s₁, s₂, s₃, h0, h1, h2, h3, h4⟩
    match ρ with
    | [] =>
      right; right
      refine ⟨(rootRight_iff l).2 ⟨s₂, by simpa using h2⟩, (hasRight_iff' r).2 ⟨s₁, s₃, by simpa using h4⟩⟩
    | false :: ρ =>
      left; exact ⟨ρ, s₁, s₂, s₃, by simpa using h0, by simpa using h1, by simpa using h2,
        by simpa using h3, by simpa using h4⟩
    | true :: ρ =>
      right; left; exact ⟨ρ, s₁, s₂, s₃, by simpa using h0, by simpa using h1, by simpa using h2,
        by simpa using h3, by simpa using h4⟩
  · rintro (⟨ρ, s₁, s₂, s₃, h0, h1, h2, h3, h4⟩ | ⟨ρ, s₁, s₂, s₃, h0, h1, h2, h3, h4⟩ | ⟨hl, hr⟩)
    · exact ⟨false :: ρ, s₁, s₂, s₃, by simpa using h0, by simpa using h1, by simpa using h2,
        by simpa using h3, by simpa using h4⟩
    · exact ⟨true :: ρ, s₁, s₂, s₃, by simpa using h0, by simpa using h1, by simpa using h2,
        by simpa using h3, by simpa using h4⟩
    · obtain ⟨s₂, h2⟩ := (rootRight_iff l).1 hl
      obtain ⟨s₁, s₃, h4⟩ := (hasRight_iff' r).1 hr
      refine ⟨[], s₁, s₂, s₃, by simp, ?_, by simpa using h2, ?_, by simpa using h4⟩
      · simpa using isNode_prefix l [] (true :: s₂) h2
      · simpa using isNode_prefix r s₁ (true :: s₃) h4

theorem avA_iff : ∀ t : BT, avA t = true ↔ ¬ ContainsA t
  | leaf => by
    simp only [avA, true_iff]
    rintro ⟨ρ, -, -, -, h0, -⟩; simp at h0
  | node l r => by
    rw [containsA_node]
    simp only [avA, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, avA_iff l, avA_iff r]
    constructor
    · rintro ⟨⟨hl, hr⟩, h⟩ (h' | h' | ⟨h1, h2⟩)
      · exact hl h'
      · exact hr h'
      · rcases h with h | h <;> simp_all
    · intro h
      refine ⟨⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr (Or.inl h'))⟩, ?_⟩
      by_contra hc
      push Not at hc
      simp only [ne_eq, Bool.not_eq_false] at hc
      exact h (Or.inr (Or.inr hc))

theorem avB_iff : ∀ t : BT, avB t = true ↔ ¬ ContainsB t
  | leaf => by
    simp only [avB, true_iff]
    rintro ⟨ρ, -, -, -, h0, -⟩; simp at h0
  | node l r => by
    rw [containsB_node]
    simp only [avB, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, avB_iff l, avB_iff r]
    constructor
    · rintro ⟨⟨hl, hr⟩, h⟩ (h' | h' | ⟨h1, h2⟩)
      · exact hl h'
      · exact hr h'
      · rcases h with h | h <;> simp_all
    · intro h
      refine ⟨⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr (Or.inl h'))⟩, ?_⟩
      by_contra hc
      push Not at hc
      simp only [ne_eq, Bool.not_eq_false] at hc
      exact h (Or.inr (Or.inr hc))



open Finset

/-- all binary trees with `n` nodes -/
def trees : ℕ → Finset BT
  | 0 => {leaf}
  | n + 1 => (range (n + 1)).attach.biUnion fun i =>
      ((trees i.1) ×ˢ (trees (n - i.1))).image fun p => node p.1 p.2
decreasing_by all_goals (have := Finset.mem_range.1 i.2; omega)

lemma trees_succ (n : ℕ) : trees (n+1) = (range (n + 1)).biUnion fun i =>
      ((trees i) ×ˢ (trees (n - i))).image fun p => node p.1 p.2 := by
  rw [trees]; ext t; simp

lemma mem_trees : ∀ (n : ℕ) (t : BT), t ∈ trees n ↔ t.size = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t
    cases n with
    | zero => cases t <;> simp [trees, BT.size]
    | succ n =>
      rw [trees_succ]
      cases t with
      | leaf => simp [BT.size]
      | node l r =>
        simp only [mem_biUnion, mem_range, mem_image, mem_product, Prod.exists, node.injEq, BT.size]
        constructor
        · rintro ⟨i, hi, a, b, ⟨ha, hb⟩, rfl, rfl⟩
          rw [ih i (by omega)] at ha; rw [ih (n-i) (by omega)] at hb; omega
        · intro h
          refine ⟨l.size, by omega, l, r, ⟨(ih _ (by omega) l).2 rfl, (ih _ (by omega) r).2 (by omega)⟩, rfl, rfl⟩

def cnt (p : BT → Bool) (n : ℕ) : ℕ := ((trees n).filter fun t => p t = true).card

lemma cnt_eq_sum (p : BT → Bool) (n : ℕ) :
    cnt p n = ∑ t ∈ trees n, if p t = true then 1 else 0 := by
  unfold cnt; rw [Finset.card_filter]

lemma node_inj : Function.Injective (fun p : BT × BT => node p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [node.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

lemma sum_trees_succ (F : BT → ℕ) (n : ℕ) :
    ∑ t ∈ trees (n+1), F t = ∑ i ∈ range (n+1), ∑ l ∈ trees i, ∑ r ∈ trees (n - i), F (node l r) := by
  rw [trees_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image (fun x _ y _ h => node_inj h), Finset.sum_product]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t hi hj
    simp only [mem_image, mem_product, Prod.exists] at hi hj
    obtain ⟨a, b, ⟨ha, -⟩, rfl⟩ := hi
    obtain ⟨c, d, ⟨hc, -⟩, he⟩ := hj
    simp only [node.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [mem_trees] at ha hc
    exact hij (ha.symm.trans hc)

/-- general recursion for "no occurrence of `X` on the left together with `Y` on the right" -/
theorem cnt_succ (av X Y : BT → Bool)
    (hav : ∀ l r, av (node l r) = (av l && av r && !(X l && Y r))) (n : ℕ) :
    cnt av (n+1) = ∑ i ∈ range (n+1),
      (cnt (fun t => av t && !X t) i * cnt av (n - i) +
       cnt (fun t => av t && X t) i * cnt (fun t => av t && !Y t) (n - i)) := by
  rw [cnt_eq_sum, sum_trees_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cnt_eq_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
  rw [hav]
  cases av l <;> cases av r <;> cases X l <;> cases Y r <;> simp

lemma cnt_split (av X : BT → Bool) (n : ℕ) :
    cnt (fun t => av t && X t) n + cnt (fun t => av t && !X t) n = cnt av n := by
  simp only [cnt_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases av t <;> cases X t <;> simp

/-! ### the two classes -/

def leftPath : ℕ → BT
  | 0 => leaf
  | n + 1 => node (leftPath n) leaf

lemma leftPath_size (n : ℕ) : (leftPath n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [leftPath, BT.size, ih]

lemma noRight_eq : ∀ t : BT, hasRight t = false → t = leftPath t.size
  | leaf, _ => rfl
  | node l r, h => by
    simp only [hasRight, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
    obtain ⟨⟨rfl, hl⟩, -⟩ := h
    simp [BT.size, leftPath, ← noRight_eq l hl]

lemma leftPath_good (n : ℕ) : hasRight (leftPath n) = false ∧ avA (leftPath n) = true ∧
    avB (leftPath n) = true := by
  induction n with
  | zero => simp [leftPath, hasRight, avA, avB]
  | succ n ih => simp [leftPath, hasRight, avA, avB, ih, rootRight]

lemma cnt_leftpath (av : BT → Bool) (hav : ∀ n, av (leftPath n) = true) (n : ℕ) :
    cnt (fun t => av t && !hasRight t) n = 1 := by
  rw [cnt, Finset.card_eq_one]
  refine ⟨leftPath n, ?_⟩
  ext t
  simp only [mem_filter, mem_trees, Bool.and_eq_true, Bool.not_eq_true', mem_singleton]
  constructor
  · rintro ⟨hs, -, hr⟩; rw [noRight_eq t hr, hs]
  · rintro rfl; exact ⟨leftPath_size n, hav n, (leftPath_good n).1⟩

def leftChild : BT → BT
  | leaf => leaf
  | node l _ => l

lemma trees_zero : trees 0 = {leaf} := by rw [trees]

lemma eq_node_leftChild : ∀ t : BT, t.size ≠ 0 → rootRight t = false → t = node (leftChild t) leaf
  | leaf, h, _ => absurd rfl h
  | node l leaf, _, _ => rfl
  | node l (node a b), _, h => by simp [rootRight] at h

lemma cnt_rootRight_succ (av : BT → Bool) (hav : ∀ l, av (node l leaf) = av l) (n : ℕ) :
    cnt (fun t => av t && !rootRight t) (n+1) = cnt av n := by
  rw [cnt, cnt]
  refine Finset.card_bij (fun t _ => leftChild t) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_trees, Bool.and_eq_true, Bool.not_eq_true'] at ht ⊢
    obtain ⟨hs, ha, hr⟩ := ht
    match t, hs, ha, hr with
    | node l leaf, hs, ha, _ =>
      simp only [BT.size] at hs; rw [hav] at ha; exact ⟨by simp [leftChild]; omega, ha⟩
  · intro t ht s hs he
    simp only [mem_filter, mem_trees, Bool.and_eq_true, Bool.not_eq_true'] at ht hs
    obtain ⟨ht1, -, ht⟩ := ht
    obtain ⟨hs1, -, hs⟩ := hs
    rw [eq_node_leftChild t (by omega) ht, eq_node_leftChild s (by omega) hs, he]
  · intro l hl
    simp only [mem_filter, mem_trees] at hl
    refine ⟨node l leaf, ?_, rfl⟩
    simp [mem_filter, mem_trees, BT.size, rootRight, hav, hl.1, hl.2]

lemma cnt_rootRight_zero (av : BT → Bool) (h : av leaf = true) :
    cnt (fun t => av t && !rootRight t) 0 = 1 := by
  rw [cnt, trees_zero, Finset.filter_singleton]; simp [h, rootRight]

lemma cnt_zero (av : BT → Bool) (h : av leaf = true) : cnt av 0 = 1 := by
  rw [cnt, trees_zero, Finset.filter_singleton]; simp [h]

/-- `m n` = number of avoiders of size `n` whose root has no right child -/
def mOf (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => f n

theorem main : ∀ n, cnt avA n = cnt avB n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero => rw [cnt_zero _ rfl, cnt_zero _ rfl]
  | succ n =>
  -- facts for A
  have mA : ∀ k ≤ n, cnt (fun t => avA t && !rootRight t) k = mOf (cnt avA) k := by
    intro k _; cases k with
    | zero => exact cnt_rootRight_zero _ rfl
    | succ k => exact cnt_rootRight_succ _ (fun l => by simp [avA, rootRight]) k
  have mB : ∀ k ≤ n, cnt (fun t => avB t && !rootRight t) k = mOf (cnt avB) k := by
    intro k _; cases k with
    | zero => exact cnt_rootRight_zero _ rfl
    | succ k => exact cnt_rootRight_succ _ (fun l => by simp [avB, hasRight]) k
  have gA : ∀ k, cnt (fun t => avA t && !hasRight t) k = 1 :=
    cnt_leftpath _ (fun k => (leftPath_good k).2.1)
  have gB : ∀ k, cnt (fun t => avB t && !hasRight t) k = 1 :=
    cnt_leftpath _ (fun k => (leftPath_good k).2.2)
  have hA := cnt_split avA hasRight
  have rB := cnt_split avB rootRight
  have mAB : ∀ k ≤ n, mOf (cnt avA) k = mOf (cnt avB) k := by
    intro k hk; cases k with
    | zero => rfl
    | succ k => exact ih k (by omega)
  rw [cnt_succ avA hasRight rootRight (fun l r => rfl), cnt_succ avB rootRight hasRight (fun l r => rfl)]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := by have := Finset.mem_range.1 hi; omega
  have e1 : n - (n - i) = i := by omega
  have e0 : n + 1 - 1 - i = n - i := by omega
  rw [e0, e1, gA, gB, mA i hi', mB i hi']
  have Hj := hA (n - i); rw [gA] at Hj
  have Ri := rB i; rw [mB i hi'] at Ri
  have fi := ih i (by omega); have fj := ih (n - i) (by omega)
  have mi := mAB i hi'
  rw [mi]
  zify at Hj Ri fi fj ⊢
  linear_combination fi - Ri + (mOf (cnt avB) i : ℤ) * Hj + (mOf (cnt avB) i : ℤ) * fj

/-! ## Main theorem (Q4758; Gregor–Mütze–Namrata's open Wilf-equivalence)
For every `n`, the binary trees with `n` nodes avoiding `(31245, 0-1-)` and those avoiding
`(31245, 1-0-)` are equinumerous. `trees n` is exactly the set of binary trees with `n` nodes
(`mem_trees`). -/
open Classical in
theorem wilf_equivalent (n : ℕ) :
    ((trees n).filter fun t => ¬ ContainsA t).card = ((trees n).filter fun t => ¬ ContainsB t).card := by
  have h1 : ((trees n).filter fun t => ¬ ContainsA t) = (trees n).filter fun t => avA t = true := by
    ext t; simp [avA_iff]
  have h2 : ((trees n).filter fun t => ¬ ContainsB t) = (trees n).filter fun t => avB t = true := by
    ext t; simp [avB_iff]
  rw [h1, h2]; exact main n

/-- the common count satisfies the recursion defining OEIS A176677 (shifted):
`a(n+2) + 1 = 2 a(n+1) + Σ_{p ≤ n} a(p) a(n-p)`, with `a 0 = a 1 = 1`. -/
theorem a176677_rec (n : ℕ) :
    (cnt avA (n+2) : ℤ) + 1 = 2 * cnt avA (n+1) + ∑ p ∈ range (n+1), (cnt avA p : ℤ) * cnt avA (n - p) := by
  have gA : ∀ k, cnt (fun t => avA t && !hasRight t) k = 1 :=
    cnt_leftpath _ (fun k => (leftPath_good k).2.1)
  have hA : ∀ k, (cnt (fun t => avA t && hasRight t) k : ℤ) = cnt avA k - 1 := by
    intro k; have := cnt_split avA hasRight k; rw [gA] at this; omega
  have mA : ∀ k, cnt (fun t => avA t && !rootRight t) (k+1) = cnt avA k :=
    fun k => cnt_rootRight_succ _ (fun l => by simp [avA, rootRight]) k
  have m0 : cnt (fun t => avA t && !rootRight t) 0 = 1 := cnt_rootRight_zero _ rfl
  rw [cnt_succ avA hasRight rootRight (fun l r => rfl) (n+1)]
  rw [Finset.sum_range_succ]
  simp only [gA, one_mul, Nat.sub_self, m0, mul_one]
  push_cast
  rw [hA (n+1)]
  have e : ∀ i ∈ range (n+1), ((cnt avA (n + 1 - i) : ℤ) +
      (cnt (fun t => avA t && hasRight t) i : ℤ) * (cnt (fun t => avA t && !rootRight t) (n + 1 - i) : ℤ))
      = cnt avA (n + 1 - i) + (cnt avA i - 1) * cnt avA (n - i) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [hA, show n + 1 - i = (n - i) + 1 by omega, mA]
  rw [Finset.sum_congr rfl e]
  have s1 : ∑ i ∈ range (n+1), (cnt avA (n + 1 - i) : ℤ) = ∑ i ∈ range (n+1), (cnt avA (i+1) : ℤ) := by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi; congr 2; omega
  have s2 : ∑ i ∈ range (n+1), (cnt avA (n - i) : ℤ) = ∑ i ∈ range (n+1), (cnt avA i : ℤ) := by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi; congr 2; omega
  have s3 := Finset.sum_range_succ' (fun i => (cnt avA i : ℤ)) (n+1)
  have s4 := Finset.sum_range_succ (fun i => (cnt avA i : ℤ)) (n+1)
  have c0 : cnt avA 0 = 1 := cnt_zero _ rfl
  simp only [sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, s1, s2]
  rw [c0] at s3
  push_cast at s3
  have c0' : (cnt avA 0 : ℤ) = 1 := by exact_mod_cast c0
  linear_combination s4 - s3 + c0'

end TreePat

#print axioms TreePat.wilf_equivalent
#print axioms TreePat.a176677_rec
#print axioms TreePat.mem_trees
