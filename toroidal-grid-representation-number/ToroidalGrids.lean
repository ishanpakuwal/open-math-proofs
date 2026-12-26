import Mathlib

/-!
# Toroidal grids with 3 or 4 rows have representation number 3
Counterexamples to Conjecture 1 of Alshammari, Kitaev and Pyatkin (arXiv 2507.16469).

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed.
-/

/-! ### Words and representation numbers -/

namespace WordRep

section Basics
variable {V : Type*} [DecidableEq V]

/-- `x` and `y` alternate in `w`: the word left after deleting all other letters has no two equal neighbours -/
def Alt (w : List V) (x y : V) : Prop := (w.filter fun z => decide (z = x ∨ z = y)).IsChain (· ≠ ·)

instance (w : List V) (x y : V) : Decidable (Alt w x y) := inferInstanceAs (Decidable (List.IsChain _ _))

/-- `w` is `k`-uniform and represents `G` -/
def Represents (k : ℕ) (w : List V) (G : SimpleGraph V) : Prop :=
  (∀ v, w.count v = k) ∧ ∀ x y, x ≠ y → (G.Adj x y ↔ Alt w x y)

/-- `G` is `k`-representable -/
def Rep (k : ℕ) (G : SimpleGraph V) : Prop := ∃ w : List V, Represents k w G

/-- the representation number of `G` is `k`: the least `k ≥ 1` such that `G` is `k`-representable -/
def RepNumber (G : SimpleGraph V) (k : ℕ) : Prop := IsLeast {k | 1 ≤ k ∧ Rep k G} k

lemma Alt.symm {w : List V} {x y : V} (h : Alt w x y) : Alt w y x := by
  unfold Alt at *; simpa only [or_comm] using h

lemma alt_filter {w : List V} {q : V → Bool} {x y : V} (hx : q x = true) (hy : q y = true) : Alt (w.filter q) x y ↔ Alt w x y := by
  unfold Alt; rw [List.filter_filter]
  have : ∀ z ∈ w, (decide (z = x ∨ z = y) && q z) = decide (z = x ∨ z = y) := by
    intro z _
    by_cases h : z = x ∨ z = y
    · rcases h with rfl | rfl <;> simp [*]
    · simp [h]
  rw [List.filter_congr this]

/-- pass to a word over a subtype-like alphabet -/
lemma pull {U : Type*} [DecidableEq U] (e : U → V) (he : Function.Injective e) (w : List V) (h : ∀ v ∈ w, ∃ u, e u = v) :
    ∃ w' : List U, (∀ u, w'.count u = w.count (e u)) ∧ ∀ x y, Alt w' x y ↔ Alt w (e x) (e y) := by
  obtain ⟨w', rfl⟩ : ∃ w' : List U, w'.map e = w := by
    clear he
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons a w ih =>
      obtain ⟨u, hu⟩ := h a (by simp)
      obtain ⟨w', hw⟩ := ih fun v hv => h v (by simp [hv])
      exact ⟨u :: w', by simp [hu, hw]⟩
  refine ⟨w', fun u => (List.count_map_of_injective _ _ he u).symm, fun x y => ?_⟩
  unfold Alt
  rw [List.filter_map, List.isChain_map]
  have : ((fun z => decide (z = e x ∨ z = e y)) ∘ e) = fun z => decide (z = x ∨ z = y) := by
    funext z; simp [he.eq_iff]
  rw [this]
  simp only [ne_eq, he.eq_iff]

/-- induced subgraphs of `k`-representable graphs are `k`-representable -/
lemma Rep.induced {U : Type*} [DecidableEq U] {G : SimpleGraph V} {H : SimpleGraph U} {k : ℕ} (h : Rep k G) (e : U → V)
    (he : Function.Injective e) (ha : ∀ x y, H.Adj x y ↔ G.Adj (e x) (e y)) : Rep k H := by
  classical
  obtain ⟨w, h1, h2⟩ := h
  let q : V → Bool := fun v => decide (∃ u, e u = v)
  have hq : ∀ u, q (e u) = true := fun u => decide_eq_true ⟨u, rfl⟩
  obtain ⟨w', c, a⟩ := pull e he (w.filter q) (fun v hv => by simpa [q] using (List.mem_filter.mp hv).2)
  refine ⟨w', fun u => ?_, fun x y hxy => ?_⟩
  · rw [c, List.count_filter (hq u), h1]
  · rw [a, alt_filter (hq x) (hq y), ha]; exact h2 _ _ fun h => hxy (he h)

/-! ### Lower bound: exhaustive search over 2-uniform words -/

def ins1 (x : V) : List V → List (List V)
  | [] => [[x]]
  | a :: l => (x :: a :: l) :: (ins1 x l).map (a :: ·)

def ins2 (x : V) : List V → List (List V)
  | [] => [[x, x]]
  | a :: l => (ins1 x (a :: l)).map (x :: ·) ++ (ins2 x l).map (a :: ·)

lemma mem_ins1_self (x : V) (l : List V) : x :: l ∈ ins1 x l := by cases l <;> simp [ins1]

lemma mem_ins1 (x : V) (w : List V) (h : w.count x = 1) : w ∈ ins1 x (w.filter fun z => decide (z ≠ x)) := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases ha : a = x
    · subst ha
      have h0 : w.count a = 0 := by simpa using h
      have : (a :: w).filter (fun z => decide (z ≠ a)) = w := by
        rw [List.filter_cons_of_neg (by simp)]
        exact List.filter_eq_self.mpr fun z hz => by
          simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
          rintro rfl; exact List.count_eq_zero.mp h0 hz
      rw [this]; exact mem_ins1_self _ _
    · rw [List.count_cons_of_ne ha] at h
      rw [List.filter_cons_of_pos (by simpa using ha)]
      simp only [ins1, List.mem_cons, List.mem_map]
      exact Or.inr ⟨w, ih h, rfl⟩

lemma mem_ins2 (x : V) (w : List V) (h : w.count x = 2) : w ∈ ins2 x (w.filter fun z => decide (z ≠ x)) := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases ha : a = x
    · subst ha
      have h0 : w.count a = 1 := by simpa using h
      rw [List.filter_cons_of_neg (by simp)]
      have := mem_ins1 a w h0
      cases hw : w.filter (fun z => decide (z ≠ a)) with
      | nil => rw [hw] at this; simp only [ins1, List.mem_singleton] at this; rw [this]; simp [ins2]
      | cons b l => rw [hw] at this; simp only [ins2, List.mem_append, List.mem_map]; exact Or.inl ⟨w, this, rfl⟩
    · rw [List.count_cons_of_ne ha] at h
      rw [List.filter_cons_of_pos (by simpa using ha)]
      simp only [ins2, List.mem_append, List.mem_map]
      exact Or.inr ⟨w, ih h, rfl⟩

def search (adj : V → V → Bool) : List V → List (List V)
  | [] => [[]]
  | v :: vs => ((search adj vs).flatMap (ins2 v)).filter fun w => vs.all fun u => adj v u == decide (Alt w v u)

lemma mem_search {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ x y, G.Adj x y ↔ adj x y = true) {w : List V} (h : Represents 2 w G) :
    ∀ vs : List V, vs.Nodup → w.filter (fun z => decide (z ∈ vs)) ∈ search adj vs := by
  intro vs
  induction vs with
  | nil => intro _; simp [search]
  | cons v vs ih =>
    intro hn
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    simp only [search, List.mem_filter, List.mem_flatMap, List.all_eq_true]
    refine ⟨⟨_, ih h2, ?_⟩, fun u hu => ?_⟩
    · have := mem_ins2 v (w.filter fun z => decide (z ∈ v :: vs)) (by rw [List.count_filter (by simp)]; exact h.1 v)
      rw [List.filter_filter] at this
      have e : w.filter (fun z => decide (z ≠ v) && decide (z ∈ v :: vs)) = w.filter fun z => decide (z ∈ vs) := by
        refine List.filter_congr fun z _ => ?_
        by_cases hz : z = v
        · subst hz; simp [h1]
        · simp [hz]
      rwa [e] at this
    · rw [beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_iff, alt_filter (by simp) (by simp [hu]), ← hadj]
      exact h.2 _ _ fun e => h1 (e ▸ hu)

lemma not_rep_two {G : SimpleGraph V} (adj : V → V → Bool) (hadj : ∀ x y, G.Adj x y ↔ adj x y = true) (vs : List V) (hn : vs.Nodup)
    (h : search adj vs = []) : ¬ Rep 2 G := by
  rintro ⟨w, hw⟩
  have := mem_search hadj hw vs hn
  rw [h] at this; simp at this

lemma rep_two_of_one {G : SimpleGraph V} (h : Rep 1 G) : Rep 2 G := by
  obtain ⟨w, h1, h2⟩ := h
  refine ⟨w ++ w, fun v => by rw [List.count_append, h1], fun x y hxy => ?_⟩
  rw [h2 x y hxy]
  unfold Alt
  rw [List.filter_append]
  have hc : ∀ z, z = x ∨ z = y → (w.filter fun z => decide (z = x ∨ z = y)).count z = 1 := fun z hz => by
    rw [List.count_filter (by simpa using hz)]; exact h1 z
  have hm : ∀ z ∈ w.filter (fun z => decide (z = x ∨ z = y)), z = x ∨ z = y := fun z hz => by simpa using (List.mem_filter.mp hz).2
  generalize w.filter (fun z => decide (z = x ∨ z = y)) = l at hc hm
  -- `l` is `xy` or `yx`
  match l, hc, hm with
  | [], hc, _ => have := hc x (Or.inl rfl); simp at this
  | [a], hc, hm =>
    have a1 := hc x (Or.inl rfl); have a2 := hc y (Or.inr rfl)
    rcases hm a (by simp) with rfl | rfl
    · simp [hxy] at a2
    · simp [Ne.symm hxy] at a1
  | [a, b], hc, hm =>
    have : a ≠ b := by
      rintro rfl
      have := hc a (hm a (by simp)); simp at this
    simp [this, this.symm]
  | a :: b :: c :: l, hc, hm =>
    exfalso
    have ha := hc a (hm a (by simp)); have hb := hc b (hm b (by simp)); have hcc := hc c (hm c (by simp))
    have e1 : b ≠ a := by rintro rfl; simp at ha
    have e2 : c ≠ a := by rintro rfl; simp [List.count_cons] at ha
    have e3 : c ≠ b := by rintro rfl; simp [List.count_cons, Ne.symm e2] at hb
    rcases hm a (by simp) with h1 | h1 <;> rcases hm b (by simp) with h2 | h2 <;> rcases hm c (by simp) with h3 | h3 <;> simp_all

lemma repNumber_three {G : SimpleGraph V} (h3 : Rep 3 G) (h2 : ¬ Rep 2 G) : RepNumber G 3 := by
  refine ⟨⟨by norm_num, h3⟩, ?_⟩
  rintro k ⟨hk, h⟩
  by_contra hlt
  have : k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl
  · exact h2 (rep_two_of_one h)
  · exact h2 h

end Basics

/-! ### Toroidal grids: inserting one more block -/

/-- the pattern of `u` (true) and `v` (false) in a list -/
def code {V : Type*} [DecidableEq V] (w : List V) (u v : V) : List Bool :=
  w.filterMap fun z => if z = u then some true else if z = v then some false else none

lemma code_alt {V : Type*} [DecidableEq V] {u v : V} (h : u ≠ v) (w : List V) : Alt w u v ↔ (code w u v).IsChain (· ≠ ·) := by
  have e : (code w u v).map (fun b => if b then u else v) = w.filter fun z => decide (z = u ∨ z = v) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      unfold code at *
      by_cases h1 : a = u
      · subst h1; simp [ih]
      · by_cases h2 : a = v
        · subst h2; simp [h1, ih]
        · simp [h1, h2, ih]
  unfold Alt
  rw [← e, List.isChain_map]
  have : ∀ a b : Bool, ((if a then u else v) ≠ (if b then u else v)) ↔ a ≠ b := by
    intro a b; cases a <;> cases b <;> simp [h, h.symm]
  simp only [this]

lemma code_count {V : Type*} [DecidableEq V] (u v : V) (w : List V) : w.count u = (code w u v).count true := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold code at *
    by_cases h1 : a = u
    · subst h1; simp [ih]
    · by_cases h2 : a = v
      · subst h2; simp [h1, ih]
      · simp [h1, h2, ih]

lemma code_append {V : Type*} [DecidableEq V] (u v : V) (w w' : List V) : code (w ++ w') u v = code w u v ++ code w' u v := by
  simp [code]

/-- a family of words: a fixed piece `Y`, then `N` shifted copies of a block; labels are columns before reduction mod `n = hN+e` -/
structure Fam where
  h : ℕ
  s : ℕ
  e : ℕ
  ω : ℕ
  Y : List (ℕ × ℕ)
  X : List (ℕ × ℕ)

def Fam.block (F : Fam) (t : ℕ) : List (ℕ × ℕ) := F.X.map fun p => (p.1, F.h * t + F.s + p.2)
def Fam.lab (F : Fam) (N : ℕ) : List (ℕ × ℕ) := F.Y ++ (List.range N).flatMap F.block
def red (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1, p.2 % n)
def Fam.word (F : Fam) (N : ℕ) : List (ℕ × ℕ) := (F.lab N).map (red (F.h * N + F.e))

/-- neighbours on a cycle of length `n` -/
def cyc (n a b : ℕ) : Bool := decide (a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = n) ∨ (b = 0 ∧ a + 1 = n))

def tadj (m n : ℕ) (u v : ℕ × ℕ) : Bool := (cyc m u.1 v.1 && u.2 == v.2) || (cyc n u.2 v.2 && u.1 == v.1)

/-- `w` is 3-uniform and represents the `m × n` torus -/
def TGood (m n : ℕ) (w : List (ℕ × ℕ)) : Prop :=
  (∀ v ∈ w, v.1 < m ∧ v.2 < n) ∧ ∀ u v, u.1 < m → u.2 < n → v.1 < m → v.2 < n → u ≠ v →
    w.count u = 3 ∧ (tadj m n u v = true ↔ Alt w u v)

/-! A fast check: compute the three positions of every vertex once, then compare positions. -/

def enc (p : ℕ × ℕ) : ℕ := 100 * p.1 + p.2

/-- positions of `u` in a word whose first letter has position `k` -/
def idx : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | a :: w, u, k => if a.beq u then k :: idx w u (k+1) else idx w u (k+1)

/-- the pattern of two letters, from their positions -/
def mrg : List ℕ → List ℕ → List Bool
  | [], l => l.map fun _ => false
  | a :: l, l' => (l'.takeWhile fun p => p.blt a).map (fun _ => false) ++ true :: mrg l (l'.dropWhile fun p => p.blt a)

def pat (l : List Bool) : Bool := l == [true, false, true, false, true, false] || l == [false, true, false, true, false, true]

/-- makes the kernel evaluate a number once -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α := match x with
  | 0 => f 0
  | n+1 => f (n+1)

lemma force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

def forceL {α : Type} : List ℕ → (List ℕ → α) → α
  | [], f => f []
  | a :: l, f => force a fun a => forceL l fun l => f (a :: l)

lemma forceL_eq {α : Type} (l : List ℕ) (f : List ℕ → α) : forceL l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp [forceL, force_eq, ih]

/-- all positions, passed on to `K` -/
def withPos (W : List ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × List ℕ) → (List (ℕ × ℕ × List ℕ) → Bool) → Bool
  | [], acc, K => K acc
  | u :: us, acc, K => force u.1 fun r => force u.2 fun c => forceL (idx W (enc (r, c)) 0) fun l =>
      l.length.beq 3 && withPos W us ((r, c, l) :: acc) K

lemma withPos_spec (W : List ℕ) (K : List (ℕ × ℕ × List ℕ) → Bool) : ∀ us acc, withPos W us acc K = true →
    ∃ T, K T = true ∧ (∀ t ∈ acc, t ∈ T) ∧ ∀ u ∈ us, (idx W (enc u) 0).length = 3 ∧ (u.1, u.2, idx W (enc u) 0) ∈ T := by
  intro us
  induction us with
  | nil => intro acc h; exact ⟨acc, h, fun _ h => h, by simp⟩
  | cons u us ih =>
    intro acc h
    simp only [withPos, force_eq, forceL_eq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨T, h1, h2, h3⟩ := ih _ h.2
    refine ⟨T, h1, fun t ht => h2 t (by simp [ht]), fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨h.1, h2 _ (by simp)⟩
    · exact h3 v hv

def pairs (m n : ℕ) (T : List (ℕ × ℕ × List ℕ)) : Bool :=
  T.all fun x => T.all fun y => (x.1.beq y.1 && x.2.1.beq y.2.1) ||
    (((x.2.1.beq y.2.1 && cyc m x.1 y.1) || (x.1.beq y.1 && cyc n x.2.1 y.2.1)) == pat (mrg x.2.2 y.2.2))

def chk (m n : ℕ) (w : List (ℕ × ℕ)) : Bool :=
  decide (n < 100) && w.all (fun v => decide (v.1 < m) && decide (v.2 < n)) &&
  forceL (w.map enc) fun W => withPos W ((List.range m).flatMap fun r => (List.range n).map fun c => (r, c)) [] (pairs m n)

lemma pat_iff : ∀ l : List Bool, l.count true = 3 → l.count false = 3 → (pat l = true ↔ l.IsChain (· ≠ ·)) := by
  intro l h1 h2
  have hl : l.length = 6 := by rw [← List.count_true_add_count_false (l := l)]; omega
  match l, hl with
  | [a, b, c, d, e, f], _ => revert a b c d e f; decide

lemma idx_ge : ∀ (w : List ℕ) (u k : ℕ), ∀ p ∈ idx w u k, k ≤ p := by
  intro w u
  induction w with
  | nil => simp [idx]
  | cons a w ih =>
    intro k p hp
    unfold idx at hp
    split_ifs at hp
    · rcases List.mem_cons.mp hp with h | h
      · omega
      · have := ih _ _ h; omega
    · have := ih _ _ hp; omega

lemma idx_length {w : List (ℕ × ℕ)} (u : ℕ × ℕ) (hw : ∀ z ∈ w, (enc z = enc u ↔ z = u)) : ∀ k, (idx (w.map enc) (enc u) k).length = w.count u := by
  induction w with
  | nil => intro k; rfl
  | cons a w ih =>
    intro k
    have ih' := ih (fun z hz => hw z (by simp [hz])) (k+1)
    have ha := hw a (by simp)
    simp only [List.map_cons, idx, Nat.beq_eq, ha]
    by_cases h : a = u
    · subst h; simp [ih']
    · simp [h, ih']

lemma idx_mrg {w : List (ℕ × ℕ)} (u v : ℕ × ℕ) (huv : u ≠ v) (hu : ∀ z ∈ w, (enc z = enc u ↔ z = u)) (hv : ∀ z ∈ w, (enc z = enc v ↔ z = v)) :
    ∀ k, mrg (idx (w.map enc) (enc u) k) (idx (w.map enc) (enc v) k) = code w u v := by
  induction w with
  | nil => intro k; rfl
  | cons a w ih =>
    intro k
    have ih' := ih (fun z hz => hu z (by simp [hz])) (fun z hz => hv z (by simp [hz])) (k+1)
    have ha := hu a (by simp); have hb := hv a (by simp)
    have g1 := idx_ge (w.map enc) (enc u) (k+1); have g2 := idx_ge (w.map enc) (enc v) (k+1)
    have cc : code (a :: w) u v = (if a = u then [true] else if a = v then [false] else []) ++ code w u v := by
      by_cases h1 : a = u
      · simp [code, h1]
      · by_cases h2 : a = v
        · subst h2; simp [code, h1]
        · simp [code, h1, h2]
    rw [cc, ← ih']
    simp only [List.map_cons, idx, Nat.beq_eq, ha, hb]
    generalize idx (w.map enc) (enc u) (k+1) = l1 at *
    generalize idx (w.map enc) (enc v) (k+1) = l2 at *
    by_cases h1 : a = u
    · have h2 : ¬ a = v := fun h => huv (h1.symm.trans h)
      simp only [if_pos h1, if_neg h2]
      have : ∀ l2 : List ℕ, (∀ p ∈ l2, k+1 ≤ p) → (l2.takeWhile fun p => p.blt k) = [] ∧ (l2.dropWhile fun p => p.blt k) = l2 := by
        intro l2 h
        cases l2 with
        | nil => simp
        | cons b l => 
          have := h b (by simp)
          have e : b.blt k = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
          simp [List.takeWhile_cons, List.dropWhile_cons, e]
      simp [mrg, this l2 g2]
    · simp only [if_neg h1]
      by_cases h2 : a = v
      · simp only [if_pos h2]
        cases l1 with
        | nil => simp [mrg]
        | cons b l =>
          have := g1 b (by simp)
          have e : k.blt b = true := by rw [Nat.blt_eq]; omega
          simp [mrg, List.takeWhile_cons, List.dropWhile_cons, e]
      · simp [h2]

lemma good_of_chk {m n : ℕ} {w : List (ℕ × ℕ)} (h : chk m n w = true) : TGood m n w := by
  simp only [chk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, forceL_eq] at h
  obtain ⟨⟨hn, a⟩, b⟩ := h
  refine ⟨a, fun u v u1 u2 v1 v2 huv => ?_⟩
  obtain ⟨T, hT, -, h3⟩ := withPos_spec _ _ _ _ b
  have mem : ∀ u : ℕ × ℕ, u.1 < m → u.2 < n → u ∈ (List.range m).flatMap fun r => (List.range n).map fun c => (r, c) := fun u h1 h2 => by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨u.1, h1, u.2, h2, rfl⟩
  have inj : ∀ p : ℕ × ℕ, p.2 < n → ∀ q ∈ w, (enc q = enc p ↔ q = p) := by
    intro p hp q hq; have := (a q hq).2; rw [Prod.ext_iff]; unfold enc; omega
  obtain ⟨c1, m1⟩ := h3 u (mem u u1 u2)
  obtain ⟨c2, m2⟩ := h3 v (mem v v1 v2)
  rw [idx_length u (inj u u2)] at c1
  rw [idx_length v (inj v v2)] at c2
  refine ⟨c1, ?_⟩
  have hp := List.all_eq_true.mp (List.all_eq_true.mp hT _ m1) _ m2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hp
  have h4 := hp.resolve_left fun h => huv (Prod.ext h.1 h.2)
  rw [beq_iff_eq, idx_mrg u v huv (inj u u2) (inj v v2)] at h4
  have h5 : tadj m n u v = pat (code w u v) := by
    rw [← h4]; unfold tadj
    rw [Bool.and_comm, Bool.and_comm (cyc n _ _)]; rfl
  have c3 : (code w u v).count false = 3 := by
    have : ∀ w : List (ℕ × ℕ), (code w u v).count false = w.count v := by
      intro w
      induction w with
      | nil => rfl
      | cons z w ih =>
        unfold code at *
        by_cases h1 : z = u
        · subst h1; simp [ih, huv]
        · by_cases h2 : z = v
          · subst h2; simp [h1, ih]
          · simp [h1, h2, ih]
    rw [this]; exact c2
  rw [code_alt huv, h5]
  exact pat_iff _ (by rw [← code_count]; exact c1) c3

/-- insert a block: vertices whose column is outside the zone touched by the block keep their pattern -/
lemma insert_block {n h a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) {F X G : List (ℕ × ℕ)}
    (hF : ∀ p ∈ F, p.2 < b) (hX : ∀ p ∈ X, a ≤ p.2 ∧ p.2 < b + h) (hG : ∀ p ∈ G, a ≤ p.2 ∧ p.2 < n + b)
    (θ : ℕ → ℕ) (h1 : ∀ c, c < a → θ c = c) (h2 : ∀ c, b + h ≤ c → θ c = c - h)
    (u v : ℕ × ℕ) (hu : u.2 < a ∨ b + h ≤ u.2) (hv : v.2 < a ∨ b + h ≤ v.2) :
    code ((F ++ X ++ G.map fun p => (p.1, p.2 + h)).map (red (n+h))) u v = code ((F ++ G).map (red n)) (u.1, θ u.2) (v.1, θ v.2) := by
  have eF : ∀ w : ℕ × ℕ, (w.2 < a ∨ b + h ≤ w.2) → ∀ p ∈ F, (red (n+h) p = w ↔ red n p = (w.1, θ w.2)) := by
    intro w hw p hp
    have := hF p hp
    unfold red
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Prod.ext_iff, Prod.ext_iff]
    rcases hw with hw | hw
    · rw [h1 _ hw]
    · rw [h2 _ hw]; simp only; constructor <;> rintro ⟨_, _⟩ <;> omega
  have eX : ∀ w : ℕ × ℕ, (w.2 < a ∨ b + h ≤ w.2) → ∀ p ∈ X, ¬ red (n+h) p = w := by
    intro w hw p hp e
    have := hX p hp
    unfold red at e
    rw [Nat.mod_eq_of_lt (by omega), Prod.ext_iff] at e; simp only at e; omega
  have eG : ∀ w : ℕ × ℕ, (w.2 < a ∨ b + h ≤ w.2) → ∀ p ∈ G, (red (n+h) (p.1, p.2+h) = w ↔ red n p = (w.1, θ w.2)) := by
    intro w hw p hp
    have := hG p hp
    unfold red
    rw [Prod.ext_iff, Prod.ext_iff]; simp only
    by_cases hl : p.2 < n
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl]
      rcases hw with hw | hw
      · rw [h1 _ hw]; constructor <;> rintro ⟨_, _⟩ <;> omega
      · rw [h2 _ hw]; constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by assumption, by omega⟩
    · have e1 : (p.2+h) % (n+h) = p.2 - n := by
        rw [show p.2 + h = (p.2 - n) + (n+h) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have e2 : p.2 % n = p.2 - n := by
        rw [show p.2 = (p.2 - n) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [e1, e2]
      rcases hw with hw | hw
      · rw [h1 _ hw]
      · rw [h2 _ hw]; constructor <;> rintro ⟨_, _⟩ <;> omega
  unfold code
  rw [List.filterMap_map, List.filterMap_map, List.filterMap_append, List.filterMap_append, List.filterMap_append, List.filterMap_map]
  have x0 : List.filterMap ((fun z => if z = u then some true else if z = v then some false else none) ∘ red (n+h)) X = [] := by
    rw [List.filterMap_eq_nil_iff]; intro p hp; simp [eX u hu p hp, eX v hv p hp]
  rw [x0, List.append_nil]
  congr 1
  · refine List.filterMap_congr fun p hp => ?_
    simp only [Function.comp, eF u hu p hp, eF v hv p hp]
  · refine List.filterMap_congr fun p hp => ?_
    simp only [Function.comp, eG u hu p hp, eG v hv p hp]

/-- one more block, for a family whose block has offsets `≤ ω` -/
lemma fam_step (F : Fam) (m : ℕ) (h0 : 1 ≤ F.h) (h1 : F.h + 2 ≤ F.ω) (hY : ∀ p ∈ F.Y, p.1 < m ∧ p.2 < F.s + F.ω + 1 - F.h) (hX : ∀ p ∈ F.X, p.1 < m ∧ p.2 ≤ F.ω)
    (N d : ℕ) (hd : F.ω + 1 ≤ F.h * d) (hN : 2 * d ≤ N) (hN' : F.h * (2*d) + F.s + F.ω + 1 ≤ F.h * (N+1) + F.e)
    (hG : TGood m (F.h * N + F.e) (F.word N)) : TGood m (F.h * (N+1) + F.e) (F.word (N+1)) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    refine ⟨?_, Nat.mod_lt _ (by nlinarith)⟩
    rcases List.mem_append.mp hp with h | h
    · exact (hY p h).1
    · obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht; exact (hX q hq).1
  intro u v u1 u2 v1 v2 huv
  -- choose a cut away from both columns
  obtain ⟨j, hj, cu, cv⟩ : ∃ j, j ≤ 2*d ∧ (u.2 < F.h*j+F.s ∨ F.h*j+F.s+F.ω+1 ≤ u.2) ∧ (v.2 < F.h*j+F.s ∨ F.h*j+F.s+F.ω+1 ≤ v.2) := by
    by_contra hh; push Not at hh
    have a0 := hh 0 (by omega); have a1 := hh d (by omega); have a2 := hh (2*d) le_rfl
    have e2 : F.h * (2*d) = F.h*d + F.h*d := by ring
    rw [e2] at a2
    simp only [mul_zero] at a0
    generalize F.h*d = q at *
    omega
  have hjN : F.h * j ≤ F.h * (2*d) := Nat.mul_le_mul_left _ hj
  obtain ⟨q, rfl⟩ : ∃ q, N = j + q := ⟨N-j, by omega⟩
  have eN : F.h * (j+q+1) + F.e = (F.h*(j+q)+F.e) + F.h := by ring
  have w1 : F.lab (j+q+1) = (F.Y ++ (List.range j).flatMap F.block) ++ F.block j ++
      ((List.range q).flatMap fun i => F.block (j+i)).map fun p => (p.1, p.2+F.h) := by
    unfold Fam.lab
    rw [show j+q+1 = j+(1+q) by ring, List.range_add, List.flatMap_append, List.flatMap_map, List.range_add, List.flatMap_append, List.flatMap_map]
    simp only [List.range_one, List.flatMap_singleton, add_zero, List.append_assoc, List.map_flatMap]
    congr 3
    refine congrArg (fun f => List.flatMap f (List.range q)) (funext fun i => ?_)
    simp only [Fam.block, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp, Prod.mk.injEq, true_and]; ring
  have w2 : F.lab (j+q) = (F.Y ++ (List.range j).flatMap F.block) ++ (List.range q).flatMap fun i => F.block (j+i) := by
    unfold Fam.lab
    rw [List.range_add, List.flatMap_append, List.flatMap_map, List.append_assoc]
  let θ : ℕ → ℕ := fun c => if c < F.h*j+F.s then c else c - F.h
  have t1 : ∀ c, c < F.h*j+F.s → θ c = c := fun c hc => if_pos hc
  have t2 : ∀ c, F.h*j+F.s+F.ω+1-F.h + F.h ≤ c → θ c = c - F.h := fun c hc => if_neg (by omega)
  have key := insert_block (n := F.h*(j+q)+F.e) (h := F.h) (a := F.h*j+F.s) (b := F.h*j+F.s+F.ω+1-F.h) (by omega) (by rw [eN] at hN'; omega)
    (F := F.Y ++ (List.range j).flatMap F.block) (X := F.block j) (G := (List.range q).flatMap fun i => F.block (j+i))
    (by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · have := (hY p h).2; omega
      · obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp h
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        have h3 := (hX r hr).2
        have h4 : F.h*(t+1) ≤ F.h*j := Nat.mul_le_mul_left _ (List.mem_range.mp ht)
        rw [mul_add] at h4; simp only; omega)
    (by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      have h3 := (hX r hr).2; simp only; omega)
    (by
      intro p hp
      obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      have h3 := (hX r hr).2
      have h4 : F.h*(t+1) ≤ F.h*q := Nat.mul_le_mul_left _ (List.mem_range.mp ht)
      rw [mul_add] at h4; simp only [mul_add]; omega)
    θ t1 t2 u v (by omega) (by omega)
  rw [← w1, ← w2, ← eN] at key
  change code (F.word (j+q+1)) u v = code (F.word (j+q)) _ _ at key
  rw [eN] at u2 v2
  have hθ : ∀ c, (c < F.h*j+F.s ∨ F.h*j+F.s+F.ω+1 ≤ c) → c < F.h*(j+q)+F.e+F.h → θ c < F.h*(j+q)+F.e := by
    intro c hc hc'
    rw [eN] at hN'
    rcases hc with h | h
    · rw [t1 c h]; omega
    · rw [t2 c (by omega)]; omega
  have ne : ((u.1, θ u.2) : ℕ × ℕ) ≠ (v.1, θ v.2) := by
    intro h
    rw [Prod.ext_iff] at h
    apply huv; rw [Prod.ext_iff]; refine ⟨h.1, ?_⟩
    have h3 : θ u.2 = θ v.2 := h.2
    rcases cu with h | h <;> rcases cv with h' | h'
    · rwa [t1 _ h, t1 _ h'] at h3
    · rw [t1 _ h, t2 _ (by omega)] at h3; omega
    · rw [t2 _ (by omega), t1 _ h'] at h3; omega
    · rw [t2 _ (by omega), t2 _ (by omega)] at h3; omega
  obtain ⟨g1, g2⟩ := hG.2 (u.1, θ u.2) (v.1, θ v.2) u1 (hθ _ cu u2) v1 (hθ _ cv v2) ne
  refine ⟨by rw [code_count u v, key, ← code_count]; exact g1, ?_⟩
  rw [code_alt huv, key, ← code_alt ne, ← g2]
  have cy : cyc (F.h*(j+q+1)+F.e) u.2 v.2 = cyc (F.h*(j+q)+F.e) (θ u.2) (θ v.2) := by
    rw [eN] at hN' ⊢
    unfold cyc
    rw [decide_eq_decide]
    rcases cu with h | h <;> rcases cv with h' | h'
    · rw [t1 _ h, t1 _ h']; omega
    · rw [t1 _ h, t2 _ (by omega)]; omega
    · rw [t2 _ (by omega), t1 _ h']; omega
    · rw [t2 _ (by omega), t2 _ (by omega)]; omega
  have ce : (u.2 == v.2) = (θ u.2 == θ v.2) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    rcases cu with h | h <;> rcases cv with h' | h'
    · rw [t1 _ h, t1 _ h']
    · rw [t1 _ h, t2 _ (by omega)]; omega
    · rw [t2 _ (by omega), t1 _ h']; omega
    · rw [t2 _ (by omega), t2 _ (by omega)]; omega
  unfold tadj; rw [cy, ce]

lemma fam_all (F : Fam) (m d N0 : ℕ) (h0 : 1 ≤ F.h) (h1 : F.h + 2 ≤ F.ω) (hY : ∀ p ∈ F.Y, p.1 < m ∧ p.2 < F.s + F.ω + 1 - F.h)
    (hX : ∀ p ∈ F.X, p.1 < m ∧ p.2 ≤ F.ω) (hd : F.ω + 1 ≤ F.h * d) (hN : 2 * d ≤ N0) (hN' : F.h * (2*d) + F.s + F.ω + 1 ≤ F.h * (N0+1) + F.e)
    (hb : chk m (F.h * N0 + F.e) (F.word N0) = true) : ∀ N, N0 ≤ N → TGood m (F.h * N + F.e) (F.word N) := by
  intro N hN2
  induction N, hN2 using Nat.le_induction with
  | base => exact good_of_chk hb
  | succ N hN2 ih =>
    refine fam_step F m h0 h1 hY hX N d hd (hN.trans hN2) ?_ ih
    have : F.h * (N0+1) ≤ F.h * (N+1) := Nat.mul_le_mul_left _ (by omega)
    omega

/-! ### The families -/

/-- three rows -/
def fam3 : Fam := ⟨1, 0, 0, 4, [], [(0,4), (2,3), (2,1), (2,0), (1,2), (1,1), (1,0), (0,2), (0,1)]⟩

def X4 : List (ℕ × ℕ) := [
    (3,4), (0,2), (0,1), (0,3), (2,2), (3,2), (1,2), (0,2), (2,3), (2,1), (3,1), (2,2), (2,0), (3,5), (0,0), (1,3), (1,1),
    (2,1), (0,1), (1,0), (1,2), (1,1), (3,3), (3,2)]

/-- four rows, even `n` -/
def fam4e : Fam := ⟨2, 0, 0, 5, [], X4⟩

/-- four rows, odd `n = 2N + 5` -/
def fam4o : Fam := ⟨2, 5, 5, 5, [
    (3,4), (2,2), (2,3), (2,1), (0,2), (0,3), (3,2), (2,4), (1,2), (2,0), (2,2), (0,1), (0,2), (0,0), (3,1), (1,1), (2,1),
    (0,1), (1,0), (1,3), (1,2), (3,3), (1,1), (3,2), (2,3), (0,4), (0,3), (3,5), (3,6), (3,7), (3,4), (0,5), (0,6), (2,5),
    (3,5), (1,4), (1,5), (0,4), (3,3), (0,2), (0,5), (1,3), (0,3), (2,2), (2,4), (1,4), (2,6), (1,6), (2,3), (1,2), (1,3),
    (3,4), (0,4), (2,5), (2,4), (1,5), (3,6), (3,5), (1,4), (3,8)], X4⟩

def w33 : List (ℕ × ℕ) := [
    (0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (2,0), (0,0), (1,0), (2,1), (2,2), (2,0), (0,1), (0,2), (0,0), (1,1), (2,1),
    (0,1), (1,2), (1,0), (1,1), (2,2), (2,0), (2,1), (0,2), (1,2), (2,2)]

def w34 : List (ℕ × ℕ) := [
    (2,3), (2,0), (1,3), (0,2), (1,0), (0,3), (2,2), (2,3), (1,2), (1,3), (0,1), (0,2), (2,1), (1,1), (0,0), (0,1), (2,2),
    (1,2), (2,0), (2,1), (0,3), (0,2), (2,3), (1,0), (2,2), (0,0), (1,3), (0,3), (2,0), (1,1), (0,1), (1,0), (0,0), (2,1),
    (1,2), (1,1)]

def w35 : List (ℕ × ℕ) := [
    (2,0), (0,4), (0,0), (1,4), (2,3), (2,4), (2,2), (0,3), (1,0), (0,4), (1,3), (2,3), (0,2), (0,3), (1,4), (1,2), (1,3),
    (2,1), (2,2), (2,0), (2,4), (2,3), (0,1), (0,0), (1,1), (2,1), (0,2), (0,1), (1,2), (2,2), (0,4), (0,3), (0,2), (1,0),
    (1,1), (1,4), (1,3), (1,2), (2,0), (2,1), (0,0), (0,1), (1,0), (2,4), (1,1)]

def w36 : List (ℕ × ℕ) := [
    (2,4), (1,5), (0,0), (0,5), (2,0), (2,5), (1,0), (0,1), (0,0), (1,4), (1,5), (0,4), (2,3), (0,5), (2,4), (1,3), (1,4),
    (0,3), (2,2), (0,4), (2,3), (1,2), (1,3), (2,1), (0,2), (2,2), (1,1), (1,2), (0,3), (0,1), (0,2), (2,0), (2,1), (1,0),
    (0,0), (2,5), (2,0), (1,1), (0,1), (1,5), (1,0), (2,4), (2,3), (1,4), (2,2), (1,3), (0,5), (0,4), (2,1), (1,2), (1,1),
    (0,3), (2,5), (0,2)]

def w46 : List (ℕ × ℕ) := [
    (1,0), (0,0), (1,5), (0,4), (3,2), (3,3), (3,4), (1,2), (0,2), (2,1), (3,1), (2,2), (2,0), (1,1), (2,1), (3,2), (1,3),
    (2,3), (1,2), (2,2), (0,3), (3,3), (1,4), (0,5), (0,1), (1,3), (0,4), (0,2), (0,3), (1,0), (1,1), (2,5), (2,4), (1,2),
    (1,5), (3,0), (3,5), (2,0), (2,5), (0,0), (1,0), (3,1), (2,1), (3,0), (2,0), (0,1), (1,1), (3,2), (3,1), (0,2), (0,5),
    (0,0), (1,4), (0,1), (1,5), (3,4), (3,5), (0,4), (2,3), (0,5), (2,4), (3,0), (2,5), (1,3), (2,2), (3,3), (2,3), (3,4),
    (3,5), (1,4), (2,4), (0,3)]

def w47 : List (ℕ × ℕ) := [
    (0,0), (0,1), (1,0), (0,6), (3,0), (0,0), (0,2), (1,1), (1,6), (3,6), (0,5), (0,6), (2,0), (1,0), (3,1), (3,0), (0,1),
    (0,0), (2,2), (3,2), (2,1), (3,1), (1,3), (1,2), (2,4), (2,3), (2,2), (2,6), (2,0), (3,5), (3,6), (1,5), (3,0), (2,5),
    (0,4), (3,4), (0,3), (0,5), (3,5), (1,4), (0,4), (1,6), (0,6), (1,5), (0,5), (2,6), (1,1), (3,6), (1,0), (1,6), (2,1),
    (2,0), (2,4), (3,3), (2,5), (1,3), (1,4), (0,2), (0,1), (1,2), (3,2), (1,5), (0,3), (0,2), (2,3), (1,3), (3,4), (3,3),
    (0,4), (0,3), (3,5), (2,4), (3,4), (2,2), (3,1), (2,3), (3,2), (3,3), (1,4), (2,6), (2,5), (1,1), (1,2), (2,1)]


/-- the toroidal grid `C_m □ C_n` -/
abbrev Torus (m n : ℕ) : SimpleGraph (Fin m × Fin n) := SimpleGraph.cycleGraph m □ SimpleGraph.cycleGraph n

lemma cyc_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) : (SimpleGraph.cycleGraph n).Adj u v ↔ cyc n u v = true := by
  rw [SimpleGraph.cycleGraph_adj']
  have hu := u.2; have hv := v.2
  have key : ∀ a b : Fin n, (a - b).val = 1 ↔ ((b:ℕ) + 1 = a ∨ ((a:ℕ) = 0 ∧ (b:ℕ) + 1 = n)) := by
    intro a b
    have ha := a.2; have hb := b.2
    rw [Fin.sub_def]; simp only
    by_cases h : (b:ℕ) ≤ a
    · rw [show n - (b:ℕ) + a = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [key, key]; unfold cyc; rw [decide_eq_true_eq]; omega

lemma torus_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (u v : Fin m × Fin n) : (Torus m n).Adj u v ↔ tadj m n (u.1, u.2) (v.1, v.2) = true := by
  rw [SimpleGraph.boxProd_adj, cyc_iff hm, cyc_iff hn]
  simp [tadj, Fin.ext_iff]

lemma rep_of_good {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) {w : List (ℕ × ℕ)} (h : TGood m n w) : Rep 3 (Torus m n) := by
  obtain ⟨g1, g2⟩ := h
  have inj : Function.Injective fun u : Fin m × Fin n => ((u.1:ℕ), (u.2:ℕ)) := fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  obtain ⟨w', c, a⟩ := pull (fun u : Fin m × Fin n => ((u.1:ℕ), (u.2:ℕ))) inj w (fun v hv => by
    obtain ⟨h2, h3⟩ := g1 v hv; exact ⟨(⟨v.1, h2⟩, ⟨v.2, h3⟩), rfl⟩)
  refine ⟨w', fun u => ?_, fun x y hxy => ?_⟩
  · rw [c]
    refine (g2 _ (((u.1:ℕ)+1) % m, (u.2:ℕ)) u.1.2 u.2.2 (Nat.mod_lt _ (by omega)) u.2.2 ?_).1
    intro h; simp only [Prod.mk.injEq, and_true] at h
    have := u.1.2
    rcases Nat.lt_or_ge ((u.1:ℕ)+1) m with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · rw [show (u.1:ℕ)+1 = m by omega, Nat.mod_self] at h; omega
  · rw [a, torus_iff hm hn]
    exact (g2 _ _ x.1.2 x.2.2 y.1.2 y.2.2 fun h => hxy (inj h)).2

theorem torus3_upper (n : ℕ) (hn : 3 ≤ n) : Rep 3 (Torus 3 n) := by
  rcases Nat.lt_or_ge n 14 with h | h
  · refine rep_of_good le_rfl hn (w := if n = 3 then w33 else if n = 4 then w34 else if n = 5 then w35 else if n = 6 then w36 else fam3.word n) ?_
    apply good_of_chk
    interval_cases n <;> decide +kernel
  · have := fam_all fam3 3 5 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) n h
    rw [show fam3.h * n + fam3.e = n by simp [fam3]] at this
    exact rep_of_good le_rfl hn this

lemma base4e : ∀ N ∈ [4, 5, 6, 7], chk 4 (2*N) (fam4e.word N) = true := by decide +kernel
lemma base4o : ∀ N ∈ [2, 3, 4, 5], chk 4 (2*N+5) (fam4o.word N) = true := by decide +kernel
lemma base4o' : ∀ N ∈ [6, 7], chk 4 (2*N+5) (fam4o.word N) = true := by decide +kernel
lemma top4e : chk 4 (fam4e.h*8+fam4e.e) (fam4e.word 8) = true := by decide +kernel
lemma top4o : chk 4 (fam4o.h*8+fam4o.e) (fam4o.word 8) = true := by decide +kernel

theorem torus4_upper (n : ℕ) (hn : 6 ≤ n) : Rep 3 (Torus 4 n) := by
  rcases Nat.even_or_odd' n with ⟨N, rfl | rfl⟩
  · rcases Nat.lt_or_ge N 8 with h | h
    · by_cases h3 : N = 3
      · subst h3; exact rep_of_good (by omega) (by omega) (good_of_chk (w := w46) (by decide +kernel))
      · exact rep_of_good (by omega) (by omega) (good_of_chk (base4e N (by simp; omega)))
    · exact rep_of_good (by omega) (by omega)
        (fam_all fam4e 4 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) top4e N h)
  · by_cases h3 : N = 3
    · subst h3; exact rep_of_good (by omega) (by omega) (good_of_chk (w := w47) (by decide +kernel))
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N-2, by omega⟩
    rw [show 2*(M+2)+1 = 2*M+5 by ring]
    rcases Nat.lt_or_ge M 8 with h | h
    · refine rep_of_good (by omega) (by omega) (good_of_chk (w := fam4o.word M) ?_)
      by_cases h6 : M ≤ 5
      · exact base4o M (by simp; omega)
      · exact base4o' M (by simp; omega)
    · exact rep_of_good (by omega) (by omega)
        (fam_all fam4o 4 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) top4o M h)

/-! ### Lower bound -/

/-- the prism `C_m □ K_2` -/
def prism (m : ℕ) : SimpleGraph (Fin m × Fin 2) := (Torus m 3).comap fun u => (u.1, Fin.castLE (by omega) u.2)

lemma prism3 : ¬ Rep 2 (prism 3) := by
  apply not_rep_two (G := prism 3) (fun u v => tadj 3 3 (u.1, u.2) (v.1, v.2)) (fun x y => torus_iff le_rfl le_rfl _ _)
    [(2,1), (1,1), (0,1), (2,0), (1,0), (0,0)] (by decide)
  decide +kernel

lemma prism4 : ¬ Rep 2 (prism 4) := by
  apply not_rep_two (G := prism 4) (fun u v => tadj 4 3 (u.1, u.2) (v.1, v.2)) (fun x y => torus_iff (by omega) le_rfl _ _)
    [(3,1), (2,1), (1,1), (0,1), (3,0), (2,0), (1,0), (0,0)] (by decide)
  decide +kernel

lemma prism_embed {m n k : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (h : Rep k (Torus m n)) : Rep k (prism m) :=
  h.induced (fun u => (u.1, Fin.castLE (by omega) u.2)) (fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.castLE_injective _ h.2)) (fun x y => by
    show (Torus m 3).Adj _ _ ↔ _
    rw [torus_iff hm le_rfl, torus_iff hm hn]
    have := x.2.2; have := y.2.2
    simp only [tadj, cyc, Fin.val_castLE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega)

/-- **Theorem 1.** `R(C_3 □ C_n) = 3` for every `n ≥ 3`. -/
theorem torus3 (n : ℕ) (hn : 3 ≤ n) : RepNumber (Torus 3 n) 3 :=
  repNumber_three (torus3_upper n hn) fun h => prism3 (prism_embed le_rfl hn h)

/-- **Theorem 2.** `R(C_4 □ C_n) = 3` for every `n ≥ 6`. -/
theorem torus4 (n : ℕ) (hn : 6 ≤ n) : RepNumber (Torus 4 n) 3 :=
  repNumber_three (torus4_upper n hn) fun h => prism4 (prism_embed (by omega) (by omega) h)

/-- Conjecture 1 of Alshammari, Kitaev and Pyatkin (`R(C_m □ C_n) ≥ 4` for `m, n ≥ 3`, `m + n ≥ 8`) is false. -/
theorem conjecture_false : ¬ ∀ m n k : ℕ, 3 ≤ m → 3 ≤ n → 8 ≤ m + n → RepNumber (Torus m n) k → 4 ≤ k := fun h => by
  have := h 3 5 3 le_rfl (by omega) (by omega) (torus3 5 (by omega)); omega

end WordRep

#print axioms WordRep.torus3
#print axioms WordRep.torus4
#print axioms WordRep.conjecture_false
