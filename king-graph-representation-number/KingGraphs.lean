import Mathlib

/-!
# King graphs with 3 to 16 rows have representation number 3
(Kitaev and Pyatkin, arXiv 2609.22311)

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

/-! ### Column insertion -/

/-- tokens of a merge pattern: a marker, or a letter given by its window column `j` and its row `r` -/
inductive Tok
  | m (k : ℕ)
  | l (j r : ℕ)
deriving DecidableEq

/-- replace markers by words and letters by vertices `(row, column)`; the window starts at column `t` -/
def tv (env : ℕ → List (ℕ × ℕ)) (t : ℕ) : Tok → List (ℕ × ℕ)
  | .m k => env k
  | .l j r => [(r, t+j)]
def ev (env : ℕ → List (ℕ × ℕ)) (t : ℕ) (M : List Tok) : List (ℕ × ℕ) := M.flatMap (tv env t)

/-- a pattern with a marker before, between and after its letters -/
def marked : ℕ → List (ℕ × ℕ) → List Tok
  | k, [] => [.m k]
  | k, p :: P => .m k :: .l p.1 p.2 :: marked (k+1) P

/-- a certificate; the state (0 or 1) is the parity of the window -/
structure Cert where
  W : ℕ
  m : ℕ
  P : ℕ → List (ℕ × ℕ)
  T : ℕ → List ℕ
  M : ℕ → List Tok

/-- cut a merge pattern at the letters that stay in the window -/
def split : List Tok → List Tok × List ((ℕ × ℕ) × List Tok)
  | [] => ([], [])
  | .l (j+1) r :: M => ([], ((j, r), (split M).1) :: (split M).2)
  | x :: M => (x :: (split M).1, (split M).2)

def altT (M : List Tok) (a b : Tok) : Bool := decide (List.IsChain (· ≠ ·) (M.filter fun z => decide (z = a ∨ z = b)))

/-- some two consecutive occurrences of `a` have no active marker between them -/
def loc (T : List ℕ) (a : Tok) : Bool → List Tok → Bool
  | _, [] => false
  | f, .m k :: M => if k ∈ T then loc T a f M else loc T a false M
  | f, .l j r :: M => if Tok.l j r = a then f || loc T a true M else loc T a f M

def isNew (W : ℕ) : Tok → Bool
  | .m _ => false
  | .l j _ => decide (j = W)

/-- the conditions on one state; `vs c r` says that row `r` is present in columns of parity `c`, `adj` is adjacency of `(row, column)` pairs -/
def Cert.ok (C : Cert) (vs : ℕ → ℕ → Bool) (adj : ℕ × ℕ → ℕ × ℕ → Bool) (s : ℕ) : Bool :=
  let M := C.M s
  let rows := (List.range C.m).filter (vs ((s + C.W) % 2))
  decide (M.filter (fun x => !isNew C.W x) = marked 0 (C.P s)) &&
  M.all (fun x => match x with | .m _ => true | .l j r => decide (j ≤ C.W) && vs ((s+j)%2) r) &&
  rows.all (fun r => M.count (.l C.W r) == 3 && loc (C.T s) (.l C.W r) false M &&
    (List.range (C.W+1)).all fun j => ((List.range C.m).filter (vs ((s+j)%2))).all fun r' =>
      (decide (j = C.W ∧ r' = r)) || (adj (r, C.W) (r', j) == altT M (.l C.W r) (.l j r'))) &&
  decide ((split M).2.map Prod.fst = C.P ((s+1)%2)) &&
  (C.T ((s+1)%2)).all fun i => (((split M).1 :: (split M).2.map Prod.snd).getD i []).all fun x =>
    match x with | .m k => decide (k ∈ C.T s) | .l _ _ => false

/-- the word `Y` is 3-uniform on the vertices in columns `< N` and has the right alternations -/
def Good (val : ℕ × ℕ → Bool) (adj : ℕ × ℕ → ℕ × ℕ → Bool) (N : ℕ) (Y : List (ℕ × ℕ)) : Prop :=
  (∀ v ∈ Y, v.2 < N ∧ val v = true) ∧ (∀ v, val v = true → v.2 < N → Y.count v = 3) ∧
  ∀ u v, val u = true → u.2 < N → val v = true → v.2 < N → u ≠ v → (adj u v = true ↔ Alt Y u v)

lemma ev_split (env : ℕ → List (ℕ × ℕ)) (t : ℕ) (M : List Tok) :
    ev env t M = ev env t (split M).1 ++ (split M).2.flatMap fun p => (p.1.2, t+1+p.1.1) :: ev env t p.2 := by
  induction M with
  | nil => rfl
  | cons x M ih =>
    have e : ev env t (x :: M) = tv env t x ++ ev env t M := by simp [ev]
    rw [e, ih]
    rcases x with k | ⟨_ | j, r⟩
    · simp [split, ev]
    · simp [split, ev]
    · simp only [split, List.flatMap_cons, tv]
      simp only [ev, List.flatMap_nil, List.nil_append, List.cons_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      omega

lemma ev_marked (env : ℕ → List (ℕ × ℕ)) (t : ℕ) (L : List ((ℕ × ℕ) × List (ℕ × ℕ))) : ∀ (k : ℕ) (g : List (ℕ × ℕ)),
    (∀ i, env (k+i) = (g :: L.map Prod.snd).getD i []) →
    ev env t (marked k (L.map Prod.fst)) = g ++ L.flatMap fun p => (p.1.2, t+p.1.1) :: p.2 := by
  induction L with
  | nil => intro k g h; have := h 0; simp only [add_zero, List.map_nil, List.getD_cons_zero] at this; simp [marked, ev, tv, this]
  | cons p L ih =>
    intro k g h
    have h0 := h 0
    simp only [add_zero, List.getD_cons_zero] at h0
    have := ih (k+1) p.2 (fun i => by have := h (i+1); rw [show k+1+i = k+(i+1) by ring, this]; simp)
    simp only [ev, List.map_cons, marked, List.flatMap_cons, tv] at this ⊢
    rw [this, h0]; simp

lemma split_low (M : List Tok) : (∀ x ∈ (split M).1, ∀ j r, x = Tok.l j r → j = 0) ∧
    ∀ p ∈ (split M).2, ∀ x ∈ p.2, ∀ j r, x = Tok.l j r → j = 0 := by
  induction M with
  | nil => simp [split]
  | cons x M ih =>
    rcases x with k | ⟨_ | j, r⟩
    · refine ⟨fun x hx => ?_, ih.2⟩
      rcases List.mem_cons.mp hx with rfl | h
      · intro j r e; cases e
      · exact ih.1 x h
    · refine ⟨fun x hx => ?_, ih.2⟩
      rcases List.mem_cons.mp hx with rfl | h
      · intro j r e; cases e; rfl
      · exact ih.1 x h
    · refine ⟨by simp [split], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | h
      · exact ih.1
      · exact ih.2 p h

lemma loc_sound {env : ℕ → List (ℕ × ℕ)} {t : ℕ} {T : List ℕ} (hT : ∀ k ∈ T, env k = []) {W r : ℕ} {z : ℕ × ℕ} (hz : z.2 < t) :
    ∀ (M : List Tok) (f : Bool), loc T (.l W r) f M = true →
      ¬ List.IsChain (· ≠ ·) ((if f then [(r, t+W)] else []) ++ (ev env t M).filter fun y => decide (y = (r, t+W) ∨ y = z)) := by
  intro M
  induction M with
  | nil => intro f h; simp [loc] at h
  | cons x M ih =>
    intro f h
    have e : ev env t (x :: M) = tv env t x ++ ev env t M := by simp [ev]
    rw [e, List.filter_append]
    rcases x with k | ⟨j, r'⟩
    · simp only [loc] at h
      split_ifs at h with hk
      · simp only [tv, hT k hk, List.filter_nil, List.nil_append]; exact ih f h
      · intro hc
        have := ih false h
        apply this
        rw [← List.append_assoc] at hc
        simpa using hc.right_of_append
    · simp only [loc] at h
      by_cases ha : Tok.l j r' = Tok.l W r
      · cases ha
        simp only [if_true, Bool.or_eq_true] at h
        simp only [tv]
        rw [List.filter_cons_of_pos (by simp), List.filter_nil]
        rcases h with rfl | h
        · simp
        · have := ih true h
          intro hc; apply this
          simpa using hc.right_of_append
      · rw [if_neg ha] at h
        have hne : ¬ ((r', t+j) = (r, t+W) ∨ (r', t+j) = z) := by
          rintro (h1 | h1)
          · simp only [Prod.mk.injEq, add_right_inj] at h1; exact ha (by rw [h1.1, h1.2])
          · rw [← h1] at hz; simp at hz
        simp only [tv]
        rw [List.filter_cons_of_neg (by simpa using hne), List.filter_nil, List.nil_append]
        exact ih f h

lemma filter_ev {env : ℕ → List (ℕ × ℕ)} {t : ℕ} (hE : ∀ k, ∀ v ∈ env k, v.2 < t) (q : ℕ × ℕ → Bool) (q' : Tok → Bool)
    (h1 : ∀ k, q' (.m k) = false) (h2 : ∀ j r, q' (.l j r) = q (r, t+j)) (h3 : ∀ v, v.2 < t → q v = false) (M : List Tok) :
    (ev env t M).filter q = (M.filter q').map fun x => match x with | .m _ => (0, 0) | .l j r => (r, t+j) := by
  induction M with
  | nil => rfl
  | cons x M ih =>
    have e : ev env t (x :: M) = tv env t x ++ ev env t M := by simp [ev]
    rw [e, List.filter_append, ih]
    rcases x with k | ⟨j, r⟩
    · rw [List.filter_cons_of_neg (by simp [h1])]
      have : (tv env t (.m k)).filter q = [] := List.filter_eq_nil_iff.mpr fun v hv => by simp [h3 v (hE k v hv)]
      rw [this, List.nil_append]
    · simp only [tv]
      by_cases hq : q (r, t+j) = true
      · rw [List.filter_cons_of_pos hq, List.filter_cons_of_pos (by rw [h2]; exact hq)]; simp
      · rw [List.filter_cons_of_neg hq, List.filter_cons_of_neg (by rw [h2]; exact hq)]; simp

lemma filter_old {env : ℕ → List (ℕ × ℕ)} {t W : ℕ} (hE : ∀ k, ∀ v ∈ env k, v.2 < t) (M : List Tok) :
    (ev env t M).filter (fun v => decide (v.2 ≠ t+W)) = ev env t (M.filter fun x => !isNew W x) := by
  induction M with
  | nil => rfl
  | cons x M ih =>
    have e : ev env t (x :: M) = tv env t x ++ ev env t M := by simp [ev]
    rw [e, List.filter_append, ih]
    rcases x with k | ⟨j, r⟩
    · rw [List.filter_cons_of_pos (by simp [isNew])]
      have : (tv env t (.m k)).filter (fun v => decide (v.2 ≠ t+W)) = tv env t (.m k) :=
        List.filter_eq_self.mpr fun v hv => by have := hE k v hv; simp; omega
      rw [this]; simp [ev]
    · by_cases hj : j = W
      · subst hj
        rw [List.filter_cons_of_neg (by simp [isNew])]; simp [tv]
      · rw [List.filter_cons_of_pos (by simp [isNew, hj])]; simp [tv, hj, ev]

section Sound
variable (C : Cert) (vs : ℕ → ℕ → Bool) (adj : ℕ × ℕ → ℕ × ℕ → Bool) (s0 : ℕ)

def val (v : ℕ × ℕ) : Bool := vs ((v.2 + s0) % 2) v.1

/-- the invariant of the construction -/
def Inv (t : ℕ) (Y : List (ℕ × ℕ)) : Prop := ∃ env : ℕ → List (ℕ × ℕ),
  Y = ev env t (marked 0 (C.P ((t+s0)%2))) ∧ (∀ k ∈ C.T ((t+s0)%2), env k = []) ∧ (∀ k, ∀ v ∈ env k, v.2 < t) ∧
  Good (val vs s0) adj (t+C.W) Y

variable {C vs adj s0}

lemma step (hsym : ∀ u v, adj u v = adj v u) (hsh : ∀ t r j r' j', adj (r, t+j) (r', t+j') = adj (r, j) (r', j'))
    (hfar : ∀ u v, v.2 + C.W < u.2 → adj u v = false) (hm : ∀ c r, vs c r = true → r < C.m)
    (h0 : C.ok vs adj 0 = true) (h1 : C.ok vs adj 1 = true) {t : ℕ} {Y : List (ℕ × ℕ)} (hI : Inv C vs adj s0 t Y) :
    ∃ Y', Inv C vs adj s0 (t+1) Y' := by
  obtain ⟨env, hY, hT, hE, g1, g2, g3⟩ := hI
  obtain ⟨s, hs⟩ : ∃ s, s = (t+s0)%2 := ⟨_, rfl⟩
  rw [← hs] at hY hT
  have hs2 : (s+1)%2 = (t+1+s0)%2 := by omega
  have hok : C.ok vs adj s = true := by
    have : s = 0 ∨ s = 1 := by omega
    rcases this with h | h <;> rw [h] <;> assumption
  simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, and_imp] at hok
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hok
  have hv : ∀ r j, val vs s0 (r, t+j) = vs ((s+j)%2) r := fun r j => by
    unfold val; congr 1; simp only; omega
  refine ⟨ev env t (C.M s), fun i => ev env t (((split (C.M s)).1 :: (split (C.M s)).2.map Prod.snd).getD i []), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hs2, ← c4, ev_split]
    have := ev_marked (fun i => ev env t (((split (C.M s)).1 :: (split (C.M s)).2.map Prod.snd).getD i [])) (t+1)
      ((split (C.M s)).2.map fun p => (p.1, ev env t p.2)) 0 (ev env t (split (C.M s)).1) (by
        intro i
        rw [zero_add, List.map_map]
        have : (Prod.snd ∘ fun p : (ℕ × ℕ) × List Tok => (p.1, ev env t p.2)) = (ev env t) ∘ Prod.snd := rfl
        rw [this, ← List.map_map, ← List.map_cons]
        exact (List.getD_map (d := []) _ (ev env t)).symm)
    rw [List.map_map, List.flatMap_map] at this
    exact this.symm
  · intro k hk
    rw [← hs2] at hk
    have := c5 k hk
    show List.flatMap _ _ = []
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    have h := this x hx
    rcases x with k' | ⟨j, r⟩
    · exact hT k' (by simpa using h)
    · simp at h
  · intro k v hv
    obtain ⟨x, hx, hxv⟩ := List.mem_flatMap.mp hv
    have low : ∀ j r, x = Tok.l j r → j = 0 := by
      have hl := split_low (C.M s)
      rw [List.getD_eq_getElem?_getD] at hx
      rcases hq : ((split (C.M s)).1 :: (split (C.M s)).2.map Prod.snd)[k]? with _ | q
      · rw [hq] at hx; simp at hx
      · rw [hq] at hx
        have hq' := List.mem_of_getElem? hq
        rcases List.mem_cons.mp hq' with rfl | h
        · exact hl.1 x hx
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact hl.2 p hp x hx
    rcases x with k' | ⟨j, r⟩
    · have := hE k' v hxv; omega
    · have := low j r rfl; subst this
      simp only [tv, List.mem_singleton] at hxv; rw [hxv]; simp
  · intro v hv'
    obtain ⟨x, hx, hxv⟩ := List.mem_flatMap.mp hv'
    rcases x with k' | ⟨j, r⟩
    · have h1 := hE k' v hxv
      have : v ∈ Y := by
        rw [hY, ← c1, ← filter_old hE]
        exact List.mem_filter.mpr ⟨hv', by simp; omega⟩
      have := g1 v this; exact ⟨by omega, this.2⟩
    · have h1 := c2 _ hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      simp only [tv, List.mem_singleton] at hxv
      rw [hxv]; exact ⟨by simp only; omega, by rw [hv]; exact h1.2⟩
  · intro v h1 h2
    by_cases hn : v.2 = t + C.W
    · obtain ⟨r, c⟩ := v
      simp only at hn; subst hn
      rw [hv] at h1
      have h3 := (c3 r (hm _ _ h1) h1).1.1
      rw [← h3, List.count_eq_length_filter, List.count_eq_length_filter,
        filter_ev hE (fun x => x == (r, t+C.W)) (fun x => x == Tok.l C.W r) (fun k => by simp) (fun j r' => by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; simp [and_comm]) (fun v hv => by
          rw [beq_eq_false_iff_ne]; rintro rfl; simp at hv), List.length_map]
    · have h4 : v.2 < t + C.W := by omega
      rw [← g2 v h1 h4, hY, ← c1, ← filter_old hE, List.count_filter (by simpa using hn)]
  · -- alternation
    have old : ∀ u v, u.2 ≠ t+C.W → v.2 ≠ t+C.W → (Alt (ev env t (C.M s)) u v ↔ Alt Y u v) := by
      intro u v h1 h2
      rw [hY, ← c1, ← filter_old hE, alt_filter (by simpa using h1) (by simpa using h2)]
    have new : ∀ r v, val vs s0 (r, t+C.W) = true → val vs s0 v = true → v.2 < t+1+C.W → (r, t+C.W) ≠ v →
        (adj (r, t+C.W) v = true ↔ Alt (ev env t (C.M s)) (r, t+C.W) v) := by
      intro r v h1 h2 h3 h4
      rw [hv] at h1
      obtain ⟨⟨_, l1⟩, l2⟩ := c3 r (hm _ _ h1) h1
      by_cases hlt : v.2 < t
      · rw [hfar _ _ (by simp only; omega)]
        have := loc_sound hT hlt _ _ l1
        simp only [Bool.false_eq_true, if_false, List.nil_append] at this
        simp only [Bool.false_eq_true, false_iff]
        exact this
      · obtain ⟨r', c⟩ := v
        obtain ⟨j, rfl⟩ : ∃ j, c = t+j := ⟨c-t, by simp only at hlt; omega⟩
        rw [hv] at h2
        have := l2 j (by simp only at h3; omega) r' (hm _ _ h2) h2
        rcases this with ⟨h5, h6⟩ | h5
        · exact absurd (by rw [h5, h6]) h4
        rw [hsh, h5]
        unfold altT Alt
        rw [decide_eq_true_eq, filter_ev hE (fun z => decide (z = (r, t+C.W) ∨ z = (r', t+j)))
          (fun z => decide (z = Tok.l C.W r ∨ z = Tok.l j r')) (fun k => by simp) (fun i q => by
            rw [Bool.eq_iff_iff]; simp [and_comm]) (fun v hv => by
            simp only [decide_eq_false_iff_not]; rintro (rfl | rfl) <;> simp at hv), List.isChain_map]
        have hmem : ∀ x ∈ (C.M s).filter (fun z => decide (z = Tok.l C.W r ∨ z = Tok.l j r')), x = Tok.l C.W r ∨ x = Tok.l j r' :=
          fun x hx => by simpa using (List.mem_filter.mp hx).2
        generalize (C.M s).filter (fun z => decide (z = Tok.l C.W r ∨ z = Tok.l j r')) = L at hmem
        have hne : (r, t+C.W) ≠ (r', t+j) := h4
        have hne' : Tok.l C.W r ≠ Tok.l j r' := fun e => h4 (by cases e; rfl)
        induction L with
        | nil => simp
        | cons a L ih =>
          cases L with
          | nil => simp
          | cons b L =>
            have ih' := ih fun x hx => hmem x (List.mem_cons_of_mem _ hx)
            refine Iff.trans List.isChain_cons_cons (Iff.trans (and_congr ?_ ih') List.isChain_cons_cons.symm)
            rcases hmem a (by simp) with rfl | rfl <;> rcases hmem b (by simp) with rfl | rfl <;>
              simp [hne, hne', hne.symm, hne'.symm]
    intro u v u1 u2 v1 v2 huv
    by_cases hu : u.2 = t+C.W
    · obtain ⟨r, c⟩ := u; simp only at hu; subst hu
      exact new r v u1 v1 v2 huv
    by_cases hw : v.2 = t+C.W
    · obtain ⟨r, c⟩ := v; simp only at hw; subst hw
      rw [hsym, new r u v1 u1 u2 huv.symm]
      exact ⟨Alt.symm, Alt.symm⟩
    rw [old u v hu hw]
    exact g3 u v u1 (by omega) v1 (by omega) huv

lemma all (hsym : ∀ u v, adj u v = adj v u) (hsh : ∀ t r j r' j', adj (r, t+j) (r', t+j') = adj (r, j) (r', j'))
    (hfar : ∀ u v, v.2 + C.W < u.2 → adj u v = false) (hm : ∀ c r, vs c r = true → r < C.m)
    (h0 : C.ok vs adj 0 = true) (h1 : C.ok vs adj 1 = true)
    (hb : Good (val vs s0) adj C.W ((C.P (s0%2)).map fun p => (p.2, p.1))) (t : ℕ) : ∃ Y, Good (val vs s0) adj (t+C.W) Y := by
  suffices ∃ Y, Inv C vs adj s0 t Y by obtain ⟨Y, _, _, _, _, h⟩ := this; exact ⟨Y, h⟩
  induction t with
  | zero =>
    refine ⟨_, fun _ => [], rfl, fun _ _ => rfl, by simp, ?_⟩
    have : ∀ (P : List (ℕ × ℕ)) k, ev (fun _ => []) 0 (marked k P) = P.map fun p => (p.2, p.1) := by
      intro P
      induction P with
      | nil => intro k; rfl
      | cons p P ih => intro k; have := ih (k+1); simp only [ev, marked, List.flatMap_cons, tv] at this ⊢; rw [this]; simp
    rw [this, zero_add, zero_add]; exact hb
  | succ t ih => obtain ⟨Y, hY⟩ := ih; exact step hsym hsh hfar hm h0 h1 hY

end Sound

/-- decidable form of `Good`, for the starting window -/
def goodB (val : ℕ × ℕ → Bool) (adj : ℕ × ℕ → ℕ × ℕ → Bool) (m N : ℕ) (Y : List (ℕ × ℕ)) : Bool :=
  let vv := ((List.range m).flatMap fun r => (List.range N).map fun c => (r, c)).filter val
  Y.all (fun v => decide (v.2 < N) && val v) && vv.all (fun v => Y.count v == 3) &&
  vv.all fun u => vv.all fun v => decide (u = v) || (adj u v == decide (Alt Y u v))

lemma good_of_goodB {val : ℕ × ℕ → Bool} {adj : ℕ × ℕ → ℕ × ℕ → Bool} {m N : ℕ} {Y : List (ℕ × ℕ)} (hm : ∀ v, val v = true → v.1 < m)
    (h : goodB val adj m N Y = true) : Good val adj N Y := by
  simp only [goodB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    beq_iff_eq, Bool.or_eq_true, and_imp, forall_exists_index] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  refine ⟨a, fun v h1 h2 => b v v.1 (hm v h1) v.2 h2 rfl h1, fun u v h1 h2 h3 h4 h5 => ?_⟩
  have := (c u u.1 (hm u h1) u.2 h2 rfl h1 v v.1 (hm v h3) v.2 h4 rfl h3).resolve_left h5
  rw [this, decide_eq_true_eq]

/-! ### King graphs -/

def king3 : Cert where
  W := 1
  m := 3
  P := fun s => if s = 0 then [
    (0,2), (0,1), (0,2), (0,0), (0,1), (0,2), (0,0), (0,1), (0,0)]
    else [
    (0,2), (0,1), (0,0), (0,2), (0,1), (0,2), (0,0), (0,1), (0,0)]
  T := fun s => if s = 0 then [3, 4, 7]
    else [2, 3, 8]
  M := fun s => if s = 0 then [
    .m 0, .l 1 2, .l 0 2, .m 1, .l 0 1, .m 2, .l 1 1, .l 1 0, .l 1 2, .l 0 2, .m 3, .l 0 0, .m 4, .l 0 1, .l 1 1, .l 1 2, .m 5,
    .l 0 2, .m 6, .l 1 0, .l 0 0, .m 7, .l 0 1, .l 1 1, .l 1 0, .m 8, .l 0 0, .m 9]
    else [
    .m 0, .l 0 2, .m 1, .l 1 2, .l 1 1, .l 0 1, .m 2, .l 0 0, .m 3, .l 0 2, .l 1 2, .l 1 0, .l 1 1, .m 4, .l 0 1, .m 5, .l 0 2,
    .m 6, .l 1 2, .l 0 0, .m 7, .l 1 0, .l 1 1, .l 0 1, .m 8, .l 0 0, .l 1 0, .m 9]

def king4 : Cert where
  W := 1
  m := 4
  P := fun s => if s = 0 then [
    (0,3), (0,2), (0,3), (0,0), (0,1), (0,0), (0,2), (0,3), (0,1), (0,0), (0,2), (0,1)]
    else [
    (0,3), (0,2), (0,3), (0,0), (0,1), (0,0), (0,2), (0,3), (0,1), (0,0), (0,2), (0,1)]
  T := fun s => if s = 0 then [2, 4, 6, 7, 8]
    else [1, 8, 9, 10]
  M := fun s => if s = 0 then [
    .m 0, .l 0 3, .m 1, .l 1 3, .l 1 2, .l 0 2, .m 2, .l 0 3, .l 1 3, .l 1 0, .m 3, .l 0 0, .m 4, .l 0 1, .m 5, .l 1 1, .l 1 0,
    .l 0 0, .l 1 2, .m 6, .l 0 2, .m 7, .l 0 3, .m 8, .l 0 1, .l 1 3, .l 1 1, .l 1 0, .l 1 2, .m 9, .l 0 0, .m 10, .l 0 2,
    .m 11, .l 0 1, .l 1 1, .m 12]
    else [
    .m 0, .l 1 3, .l 0 3, .m 1, .l 0 2, .l 1 2, .l 1 3, .m 2, .l 0 3, .m 3, .l 0 0, .m 4, .l 1 0, .l 1 1, .l 0 1, .m 5, .l 0 0,
    .m 6, .l 0 2, .m 7, .l 1 0, .l 1 2, .l 1 3, .l 1 1, .l 0 3, .m 8, .l 0 1, .m 9, .l 0 0, .m 10, .l 1 0, .l 0 2, .l 1 2,
    .l 1 1, .m 11, .l 0 1, .m 12]

def king5 : Cert where
  W := 1
  m := 5
  P := fun s => if s = 0 then [
    (0,0), (0,4), (0,3), (0,2), (0,4), (0,3), (0,1), (0,4), (0,2), (0,3), (0,0), (0,1), (0,2), (0,0), (0,1)]
    else [
    (0,3), (0,4), (0,2), (0,3), (0,4), (0,1), (0,2), (0,0), (0,3), (0,1), (0,2), (0,0), (0,1), (0,0), (0,4)]
  T := fun s => if s = 0 then [2, 4, 5, 9, 10, 11, 14]
    else [1, 2, 6, 9, 10, 11]
  M := fun s => if s = 0 then [
    .m 0, .l 0 0, .m 1, .l 0 4, .m 2, .l 0 3, .m 3, .l 1 3, .l 1 4, .l 1 2, .l 0 2, .m 4, .l 0 4, .m 5, .l 0 3, .l 1 3, .l 1 4,
    .m 6, .l 0 1, .m 7, .l 0 4, .m 8, .l 1 1, .l 1 2, .l 0 2, .l 1 0, .m 9, .l 0 3, .m 10, .l 0 0, .m 11, .l 0 1, .l 1 3,
    .l 1 1, .l 1 2, .l 1 0, .m 12, .l 0 2, .m 13, .l 0 0, .m 14, .l 0 1, .l 1 1, .l 1 0, .l 1 4, .m 15]
    else [
    .m 0, .l 1 0, .l 1 4, .l 1 3, .l 0 3, .m 1, .l 0 4, .m 2, .l 0 2, .l 1 2, .l 1 4, .l 1 3, .m 3, .l 0 3, .l 1 1, .m 4,
    .l 0 4, .m 5, .l 0 1, .m 6, .l 1 4, .l 0 2, .m 7, .l 0 0, .m 8, .l 1 2, .l 1 3, .l 1 0, .l 1 1, .l 0 3, .m 9, .l 0 1,
    .m 10, .l 0 2, .l 1 2, .m 11, .l 0 0, .l 1 0, .l 1 1, .m 12, .l 0 1, .m 13, .l 0 0, .m 14, .l 0 4, .m 15]

def king6 : Cert where
  W := 1
  m := 6
  P := fun s => if s = 0 then [
    (0,1), (0,3), (0,2), (0,0), (0,4), (0,1), (0,3), (0,2), (0,5), (0,4), (0,3), (0,5), (0,4), (0,0), (0,5), (0,1), (0,0), (0,2)]
    else [
    (0,2), (0,1), (0,3), (0,0), (0,4), (0,2), (0,1), (0,3), (0,2), (0,5), (0,4), (0,5), (0,3), (0,4), (0,5), (0,0), (0,1), (0,0)]
  T := fun s => if s = 0 then [1, 2, 3, 4, 7, 11, 12, 14, 16]
    else [4, 5, 6, 7, 9, 11, 12, 14, 16]
  M := fun s => if s = 0 then [
    .m 0, .l 1 2, .l 1 1, .l 0 1, .l 1 3, .m 1, .l 0 3, .m 2, .l 0 2, .m 3, .l 0 0, .m 4, .l 0 4, .l 1 0, .l 1 4, .l 1 2,
    .l 1 1, .l 1 3, .m 5, .l 0 1, .m 6, .l 0 3, .m 7, .l 0 2, .l 1 2, .l 1 5, .m 8, .l 0 5, .m 9, .l 0 4, .m 10, .l 1 4,
    .l 1 5, .l 1 3, .l 0 3, .m 11, .l 0 5, .m 12, .l 0 4, .l 1 4, .l 1 5, .m 13, .l 0 0, .m 14, .l 0 5, .m 15, .l 1 0, .l 1 1,
    .l 0 1, .m 16, .l 0 0, .l 1 0, .m 17, .l 0 2, .m 18]
    else [
    .m 0, .l 0 2, .m 1, .l 0 1, .m 2, .l 0 3, .m 3, .l 1 1, .l 1 3, .l 1 2, .l 1 0, .l 1 4, .l 0 0, .m 4, .l 0 4, .m 5, .l 0 2,
    .m 6, .l 0 1, .m 7, .l 1 1, .l 0 3, .l 1 3, .l 1 2, .m 8, .l 0 2, .m 9, .l 0 5, .m 10, .l 1 5, .l 1 4, .l 0 4, .m 11,
    .l 0 5, .m 12, .l 0 3, .l 1 3, .l 1 5, .l 1 4, .m 13, .l 0 4, .m 14, .l 0 5, .m 15, .l 1 0, .l 1 5, .l 0 0, .m 16, .l 0 1,
    .l 1 1, .l 1 0, .m 17, .l 0 0, .l 1 2, .m 18]

def king7 : Cert where
  W := 1
  m := 7
  P := fun s => if s = 0 then [
    (0,0), (0,1), (0,0), (0,2), (0,1), (0,3), (0,0), (0,2), (0,1), (0,4), (0,3), (0,6), (0,2), (0,5), (0,6), (0,4), (0,3),
    (0,5), (0,6), (0,4), (0,5)]
    else [
    (0,0), (0,1), (0,0), (0,2), (0,5), (0,1), (0,3), (0,2), (0,4), (0,0), (0,1), (0,3), (0,6), (0,2), (0,5), (0,6), (0,4),
    (0,3), (0,5), (0,6), (0,4)]
  T := fun s => if s = 0 then [1, 7, 8, 9, 10, 13, 15, 16, 17]
    else [2, 6, 7, 8, 9, 18, 19, 20]
  M := fun s => if s = 0 then [
    .m 0, .l 1 0, .l 0 0, .m 1, .l 0 1, .l 1 1, .l 1 0, .m 2, .l 0 0, .m 3, .l 1 2, .l 0 2, .m 4, .l 0 1, .l 1 5, .m 5, .l 0 3,
    .m 6, .l 1 1, .l 1 3, .l 1 2, .l 1 4, .l 1 0, .l 0 0, .m 7, .l 0 2, .m 8, .l 0 1, .m 9, .l 0 4, .m 10, .l 1 1, .l 0 3,
    .l 1 3, .l 1 6, .l 1 2, .m 11, .l 0 6, .m 12, .l 0 2, .m 13, .l 0 5, .m 14, .l 1 5, .l 1 6, .l 0 6, .l 1 4, .m 15, .l 0 4,
    .m 16, .l 0 3, .m 17, .l 0 5, .l 1 3, .l 1 5, .l 1 6, .l 1 4, .m 18, .l 0 6, .m 19, .l 0 4, .m 20, .l 0 5, .m 21]
    else [
    .m 0, .l 0 0, .m 1, .l 1 0, .l 1 1, .l 0 1, .m 2, .l 0 0, .l 1 0, .m 3, .l 0 2, .m 4, .l 0 5, .m 5, .l 1 2, .l 1 1, .l 0 1,
    .m 6, .l 1 3, .l 0 3, .m 7, .l 0 2, .m 8, .l 0 4, .m 9, .l 0 0, .l 1 0, .l 1 2, .l 1 1, .l 1 4, .l 1 3, .m 10, .l 0 1,
    .m 11, .l 0 3, .m 12, .l 0 6, .m 13, .l 1 6, .l 0 2, .l 1 2, .l 1 5, .m 14, .l 0 5, .m 15, .l 0 6, .m 16, .l 0 4, .m 17,
    .l 1 6, .l 1 4, .l 1 3, .l 1 5, .l 0 3, .m 18, .l 0 5, .m 19, .l 0 6, .l 1 6, .m 20, .l 0 4, .l 1 4, .l 1 5, .m 21]

def king8 : Cert where
  W := 1
  m := 8
  P := fun s => if s = 0 then [
    (0,0), (0,1), (0,0), (0,2), (0,1), (0,3), (0,0), (0,2), (0,1), (0,4), (0,3), (0,2), (0,5), (0,4), (0,6), (0,3), (0,7),
    (0,5), (0,4), (0,6), (0,5), (0,7), (0,6), (0,7)]
    else [
    (0,0), (0,1), (0,0), (0,2), (0,1), (0,0), (0,3), (0,4), (0,2), (0,1), (0,3), (0,2), (0,5), (0,4), (0,6), (0,7), (0,3),
    (0,5), (0,4), (0,6), (0,5), (0,7), (0,6), (0,7)]
  T := fun s => if s = 0 then [1, 4, 7, 8, 9, 10, 12, 14, 15, 16, 17, 20, 23]
    else [2, 5, 6, 7, 8, 11, 13, 16, 17, 18, 19, 22]
  M := fun s => if s = 0 then [
    .m 0, .l 1 0, .l 0 0, .m 1, .l 0 1, .l 1 1, .l 1 0, .m 2, .l 0 0, .l 1 2, .m 3, .l 0 2, .m 4, .l 0 1, .m 5, .l 0 3, .m 6,
    .l 1 1, .l 1 0, .l 1 3, .l 1 4, .l 1 2, .l 0 0, .m 7, .l 0 2, .m 8, .l 0 1, .m 9, .l 0 4, .m 10, .l 1 1, .l 0 3, .l 1 3,
    .l 1 2, .m 11, .l 0 2, .m 12, .l 0 5, .m 13, .l 1 5, .l 1 4, .l 0 4, .l 1 6, .m 14, .l 0 6, .m 15, .l 0 3, .m 16, .l 0 7,
    .m 17, .l 0 5, .l 1 7, .l 1 3, .l 1 5, .l 1 4, .l 1 6, .m 18, .l 0 4, .m 19, .l 0 6, .m 20, .l 0 5, .m 21, .l 1 5, .l 0 7,
    .m 22, .l 1 7, .l 1 6, .l 0 6, .m 23, .l 0 7, .l 1 7, .m 24]
    else [
    .m 0, .l 0 0, .m 1, .l 1 0, .l 1 1, .l 0 1, .m 2, .l 0 0, .l 1 0, .m 3, .l 0 2, .m 4, .l 1 2, .l 1 1, .l 0 1, .m 5, .l 0 0,
    .m 6, .l 1 3, .l 0 3, .m 7, .l 0 4, .m 8, .l 0 2, .l 1 0, .l 1 2, .l 1 1, .l 1 4, .l 1 3, .m 9, .l 0 1, .m 10, .l 0 3,
    .m 11, .l 0 2, .l 1 2, .l 1 5, .m 12, .l 0 5, .m 13, .l 0 4, .m 14, .l 0 6, .m 15, .l 1 4, .l 1 6, .l 1 3, .l 1 7, .l 1 5,
    .l 0 7, .m 16, .l 0 3, .m 17, .l 0 5, .m 18, .l 0 4, .l 1 4, .m 19, .l 0 6, .l 1 6, .l 1 5, .m 20, .l 0 5, .m 21, .l 1 7,
    .l 0 7, .m 22, .l 0 6, .l 1 6, .l 1 7, .m 23, .l 0 7, .m 24]

def king9 : Cert where
  W := 1
  m := 9
  P := fun s => if s = 0 then [
    (0,0), (0,1), (0,0), (0,2), (0,1), (0,0), (0,3), (0,2), (0,1), (0,4), (0,3), (0,5), (0,2), (0,6), (0,4), (0,3), (0,5),
    (0,4), (0,7), (0,6), (0,8), (0,5), (0,7), (0,6), (0,8), (0,7), (0,8)]
    else [
    (0,0), (0,1), (0,0), (0,2), (0,1), (0,3), (0,0), (0,2), (0,1), (0,4), (0,3), (0,5), (0,2), (0,4), (0,3), (0,6), (0,5),
    (0,4), (0,7), (0,6), (0,5), (0,8), (0,7), (0,6), (0,8), (0,7), (0,8)]
  T := fun s => if s = 0 then [2, 5, 6, 7, 9, 11, 12, 13, 14, 17, 19, 22, 23, 24]
    else [1, 3, 4, 5, 10, 13, 14, 15, 16, 18, 20, 21, 22]
  M := fun s => if s = 0 then [
    .m 0, .l 0 0, .m 1, .l 1 0, .l 1 1, .l 0 1, .m 2, .l 0 0, .m 3, .l 0 2, .m 4, .l 1 0, .l 1 2, .l 1 1, .l 1 3, .l 0 1, .m 5,
    .l 0 0, .m 6, .l 0 3, .m 7, .l 1 0, .l 0 2, .l 1 2, .l 1 1, .m 8, .l 0 1, .m 9, .l 0 4, .m 10, .l 1 4, .l 1 3, .l 0 3,
    .l 1 5, .m 11, .l 0 5, .m 12, .l 0 2, .m 13, .l 0 6, .m 14, .l 0 4, .l 1 2, .l 1 4, .l 1 3, .l 1 6, .l 1 5, .m 15, .l 0 3,
    .m 16, .l 0 5, .m 17, .l 0 4, .l 1 4, .l 1 7, .m 18, .l 0 7, .m 19, .l 0 6, .m 20, .l 0 8, .m 21, .l 1 6, .l 1 5, .l 1 8,
    .l 1 7, .l 0 5, .m 22, .l 0 7, .m 23, .l 0 6, .l 1 6, .m 24, .l 0 8, .l 1 8, .l 1 7, .m 25, .l 0 7, .m 26, .l 0 8, .l 1 8,
    .m 27]
    else [
    .m 0, .l 1 0, .l 0 0, .m 1, .l 0 1, .m 2, .l 1 1, .l 1 0, .l 0 0, .m 3, .l 1 2, .l 0 2, .m 4, .l 0 1, .m 5, .l 0 3, .l 1 1,
    .l 1 0, .l 1 3, .l 1 2, .m 6, .l 0 0, .m 7, .l 0 2, .m 8, .l 0 1, .l 1 1, .l 1 4, .m 9, .l 0 4, .m 10, .l 0 3, .m 11,
    .l 0 5, .m 12, .l 1 3, .l 1 5, .l 1 2, .l 1 6, .l 1 4, .l 0 2, .m 13, .l 0 4, .m 14, .l 0 3, .l 1 3, .m 15, .l 0 6, .m 16,
    .l 0 5, .l 1 5, .l 1 4, .m 17, .l 0 4, .m 18, .l 0 7, .m 19, .l 1 7, .l 1 6, .l 0 6, .m 20, .l 0 5, .l 1 8, .m 21, .l 0 8,
    .m 22, .l 0 7, .l 1 5, .l 1 7, .l 1 6, .l 1 8, .m 23, .l 0 6, .m 24, .l 0 8, .m 25, .l 0 7, .l 1 7, .l 1 8, .m 26, .l 0 8,
    .m 27]

def king10 : Cert where
  W := 1
  m := 10
  P := fun s => if s = 0 then [
    (0,6), (0,5), (0,7), (0,4), (0,6), (0,5), (0,8), (0,7), (0,3), (0,9), (0,6), (0,8), (0,7), (0,9), (0,8), (0,9), (0,4),
    (0,2), (0,3), (0,1), (0,5), (0,4), (0,2), (0,3), (0,0), (0,1), (0,2), (0,0), (0,1), (0,0)]
    else [
    (0,6), (0,5), (0,4), (0,7), (0,6), (0,8), (0,5), (0,7), (0,6), (0,9), (0,8), (0,9), (0,7), (0,8), (0,3), (0,4), (0,2),
    (0,3), (0,1), (0,5), (0,4), (0,2), (0,0), (0,3), (0,1), (0,2), (0,0), (0,9), (0,1), (0,0)]
  T := fun s => if s = 0 then [4, 5, 6, 7, 12, 13, 17, 18, 19, 20, 23, 25, 27, 28]
    else [2, 3, 4, 5, 8, 10, 12, 13, 18, 19, 20, 21, 23, 25, 26, 27, 29]
  M := fun s => if s = 0 then [
    .m 0, .l 1 6, .l 0 6, .m 1, .l 0 5, .m 2, .l 0 7, .m 3, .l 1 5, .l 1 4, .l 1 7, .l 1 6, .l 1 8, .l 0 4, .m 4, .l 0 6, .m 5,
    .l 0 5, .l 1 5, .m 6, .l 0 8, .m 7, .l 0 7, .l 1 7, .l 1 6, .m 8, .l 0 3, .m 9, .l 0 9, .m 10, .l 0 6, .m 11, .l 1 9,
    .l 1 8, .l 0 8, .m 12, .l 0 7, .m 13, .l 0 9, .l 1 9, .l 1 7, .l 1 8, .m 14, .l 0 8, .m 15, .l 0 9, .m 16, .l 1 3, .l 1 4,
    .l 0 4, .m 17, .l 1 2, .l 0 2, .m 18, .l 0 3, .m 19, .l 0 1, .m 20, .l 0 5, .l 1 3, .l 1 1, .l 1 5, .l 1 4, .l 1 2, .m 21,
    .l 0 4, .m 22, .l 0 2, .m 23, .l 0 3, .l 1 0, .l 1 3, .m 24, .l 0 0, .m 25, .l 0 1, .m 26, .l 1 1, .l 1 2, .l 1 0, .l 1 9,
    .l 0 2, .m 27, .l 0 0, .m 28, .l 0 1, .l 1 1, .l 1 0, .m 29, .l 0 0, .m 30]
    else [
    .m 0, .l 0 6, .m 1, .l 1 6, .l 1 5, .l 0 5, .m 2, .l 1 7, .l 0 4, .m 3, .l 0 7, .m 4, .l 0 6, .m 5, .l 0 8, .l 1 4, .l 1 6,
    .l 1 5, .l 1 8, .l 1 7, .m 6, .l 0 5, .l 1 3, .m 7, .l 0 7, .l 1 9, .m 8, .l 0 6, .m 9, .l 0 9, .m 10, .l 1 6, .l 0 8,
    .m 11, .l 1 8, .l 1 7, .l 1 9, .l 0 9, .m 12, .l 0 7, .m 13, .l 0 8, .l 1 8, .l 1 9, .m 14, .l 0 3, .m 15, .l 0 4, .m 16,
    .l 0 2, .m 17, .l 1 4, .l 1 2, .l 1 3, .l 1 1, .l 1 5, .l 0 3, .m 18, .l 0 1, .m 19, .l 0 5, .m 20, .l 0 4, .m 21, .l 1 4,
    .l 0 2, .l 1 2, .l 1 3, .m 22, .l 0 0, .m 23, .l 0 3, .m 24, .l 1 0, .l 1 1, .l 0 1, .m 25, .l 0 2, .m 26, .l 0 0, .l 1 2,
    .m 27, .l 1 0, .l 1 1, .l 0 9, .m 28, .l 0 1, .m 29, .l 0 0, .l 1 0, .m 30]

def king11 : Cert where
  W := 1
  m := 11
  P := fun s => if s = 0 then [
    (0,0), (0,1), (0,0), (0,2), (0,1), (0,0), (0,3), (0,2), (0,4), (0,1), (0,3), (0,2), (0,5), (0,4), (0,3), (0,6), (0,5),
    (0,7), (0,6), (0,8), (0,4), (0,5), (0,7), (0,6), (0,9), (0,8), (0,10), (0,7), (0,9), (0,8), (0,10), (0,9), (0,10)]
    else [
    (0,0), (0,1), (0,0), (0,2), (0,1), (0,3), (0,0), (0,2), (0,1), (0,4), (0,10), (0,5), (0,3), (0,2), (0,4), (0,3), (0,6),
    (0,5), (0,7), (0,4), (0,6), (0,5), (0,8), (0,7), (0,9), (0,6), (0,8), (0,7), (0,10), (0,9), (0,8), (0,10), (0,9)]
  T := fun s => if s = 0 then [2, 3, 5, 10, 11, 12, 13, 15, 17, 18, 19, 20, 23, 25, 28, 29, 30]
    else [3, 4, 8, 9, 10, 11, 12, 15, 20, 21, 22, 23, 27, 28, 29]
  M := fun s => if s = 0 then [
    .m 0, .l 0 0, .m 1, .l 1 0, .l 1 1, .l 0 1, .m 2, .l 0 0, .m 3, .l 0 2, .l 1 0, .l 1 2, .l 1 1, .m 4, .l 0 1, .m 5, .l 1 3,
    .l 0 0, .m 6, .l 0 3, .m 7, .l 1 0, .l 0 2, .m 8, .l 0 4, .m 9, .l 1 2, .l 1 1, .l 1 4, .l 1 10, .l 1 5, .l 1 3, .l 0 1,
    .m 10, .l 0 3, .m 11, .l 0 2, .m 12, .l 0 5, .m 13, .l 1 2, .l 0 4, .l 1 4, .l 1 3, .m 14, .l 0 3, .m 15, .l 0 6, .m 16,
    .l 1 6, .l 1 5, .l 0 5, .l 1 7, .m 17, .l 0 7, .m 18, .l 0 6, .m 19, .l 0 8, .m 20, .l 0 4, .l 1 4, .l 1 6, .l 1 5, .l 1 8,
    .l 1 7, .m 21, .l 0 5, .m 22, .l 0 7, .l 1 9, .m 23, .l 0 6, .l 1 6, .m 24, .l 0 9, .m 25, .l 0 8, .m 26, .l 0 10, .m 27,
    .l 1 8, .l 1 7, .l 1 10, .l 1 9, .l 0 7, .m 28, .l 0 9, .m 29, .l 0 8, .l 1 8, .m 30, .l 0 10, .l 1 10, .l 1 9, .m 31,
    .l 0 9, .m 32, .l 0 10, .m 33]
    else [
    .m 0, .l 1 0, .l 0 0, .m 1, .l 0 1, .m 2, .l 1 1, .l 1 0, .l 1 2, .l 0 0, .m 3, .l 0 2, .m 4, .l 0 1, .l 1 1, .l 1 0, .m 5,
    .l 0 3, .m 6, .l 0 0, .m 7, .l 1 3, .l 1 2, .l 0 2, .m 8, .l 1 4, .l 0 1, .m 9, .l 0 4, .m 10, .l 0 10, .m 11, .l 0 5,
    .m 12, .l 0 3, .l 1 1, .l 1 3, .l 1 2, .l 1 5, .l 1 4, .m 13, .l 0 2, .m 14, .l 0 4, .m 15, .l 0 3, .m 16, .l 1 3, .l 1 6,
    .l 0 6, .m 17, .l 0 5, .m 18, .l 0 7, .m 19, .l 1 5, .l 1 7, .l 1 6, .l 1 8, .l 1 4, .l 0 4, .m 20, .l 0 6, .m 21, .l 0 5,
    .l 1 5, .m 22, .l 0 8, .m 23, .l 0 7, .l 1 7, .l 1 6, .m 24, .l 0 9, .m 25, .l 0 6, .m 26, .l 1 9, .l 1 8, .l 0 8, .m 27,
    .l 1 10, .l 0 7, .m 28, .l 0 10, .m 29, .l 0 9, .l 1 7, .l 1 9, .l 1 8, .l 1 10, .m 30, .l 0 8, .m 31, .l 0 10, .m 32,
    .l 0 9, .l 1 9, .l 1 10, .m 33]

def king12 : Cert where
  W := 1
  m := 12
  P := fun s => if s = 0 then [
    (0,7), (0,9), (0,6), (0,8), (0,10), (0,7), (0,9), (0,8), (0,11), (0,10), (0,11), (0,9), (0,10), (0,5), (0,6), (0,4), (0,7),
    (0,5), (0,6), (0,3), (0,4), (0,2), (0,11), (0,5), (0,3), (0,8), (0,1), (0,4), (0,2), (0,0), (0,3), (0,1), (0,2), (0,0),
    (0,1), (0,0)]
    else [
    (0,8), (0,7), (0,9), (0,10), (0,6), (0,8), (0,7), (0,9), (0,5), (0,11), (0,8), (0,10), (0,9), (0,11), (0,10), (0,11),
    (0,6), (0,4), (0,3), (0,7), (0,5), (0,6), (0,4), (0,5), (0,2), (0,3), (0,1), (0,4), (0,2), (0,3), (0,0), (0,1), (0,2),
    (0,0), (0,1), (0,0)]
  T := fun s => if s = 0 then [1, 2, 3, 4, 7, 11, 12, 17, 18, 19, 20, 25, 26, 27, 28, 29, 35]
    else [4, 5, 6, 7, 10, 12, 13, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 34]
  M := fun s => if s = 0 then [
    .m 0, .l 1 8, .l 1 7, .l 0 7, .m 1, .l 1 9, .l 0 9, .m 2, .l 0 6, .m 3, .l 0 8, .m 4, .l 0 10, .l 1 10, .l 1 6, .l 1 8,
    .l 1 7, .l 1 9, .m 5, .l 0 7, .m 6, .l 1 5, .l 0 9, .m 7, .l 0 8, .l 1 11, .l 1 8, .m 8, .l 0 11, .m 9, .l 0 10, .m 10,
    .l 1 10, .l 1 9, .l 1 11, .l 0 11, .m 11, .l 0 9, .m 12, .l 0 10, .l 1 10, .l 1 11, .m 13, .l 0 5, .m 14, .l 0 6, .m 15,
    .l 0 4, .m 16, .l 1 6, .l 1 4, .l 1 3, .l 1 7, .l 1 5, .l 0 7, .m 17, .l 0 5, .m 18, .l 0 6, .m 19, .l 0 3, .l 1 6, .m 20,
    .l 0 4, .l 1 4, .l 1 5, .m 21, .l 0 2, .m 22, .l 0 11, .m 23, .l 0 5, .m 24, .l 1 2, .l 1 3, .l 0 3, .m 25, .l 0 8, .l 1 1,
    .m 26, .l 0 1, .m 27, .l 0 4, .m 28, .l 0 2, .m 29, .l 0 0, .l 1 4, .l 1 2, .l 1 3, .l 1 0, .l 1 1, .m 30, .l 0 3, .m 31,
    .l 0 1, .m 32, .l 0 2, .l 1 2, .m 33, .l 0 0, .m 34, .l 1 0, .l 1 1, .l 0 1, .m 35, .l 0 0, .l 1 0, .m 36]
    else [
    .m 0, .l 0 8, .m 1, .l 0 7, .m 2, .l 0 9, .m 3, .l 1 7, .l 1 9, .l 1 6, .l 1 8, .l 1 10, .l 0 10, .m 4, .l 0 6, .m 5,
    .l 0 8, .m 6, .l 0 7, .l 1 7, .m 7, .l 0 9, .l 1 9, .l 1 8, .m 8, .l 0 5, .m 9, .l 0 11, .m 10, .l 0 8, .m 11, .l 1 11,
    .l 1 10, .l 0 10, .m 12, .l 0 9, .m 13, .l 0 11, .l 1 11, .l 1 9, .l 1 10, .m 14, .l 0 10, .m 15, .l 0 11, .m 16, .l 1 5,
    .l 1 6, .l 0 6, .l 1 4, .m 17, .l 0 4, .m 18, .l 0 3, .m 19, .l 0 7, .m 20, .l 0 5, .l 1 7, .l 1 5, .l 1 6, .l 1 3, .l 1 4,
    .m 21, .l 0 6, .m 22, .l 0 4, .m 23, .l 0 5, .m 24, .l 1 2, .l 1 11, .l 0 2, .m 25, .l 1 5, .l 0 3, .m 26, .l 0 1, .m 27,
    .l 1 3, .l 1 8, .l 1 1, .l 1 4, .l 1 2, .l 1 0, .l 0 4, .m 28, .l 0 2, .m 29, .l 0 3, .m 30, .l 0 0, .m 31, .l 1 3, .l 0 1,
    .l 1 1, .l 1 2, .m 32, .l 0 2, .m 33, .l 1 0, .l 0 0, .m 34, .l 0 1, .l 1 1, .l 1 0, .m 35, .l 0 0, .m 36]

def king13 : Cert where
  W := 1
  m := 13
  P := fun s => if s = 0 then [
    (0,12), (0,11), (0,12), (0,10), (0,11), (0,12), (0,9), (0,10), (0,8), (0,7), (0,9), (0,11), (0,10), (0,8), (0,9), (0,6),
    (0,7), (0,5), (0,8), (0,6), (0,7), (0,4), (0,5), (0,3), (0,6), (0,4), (0,2), (0,1), (0,5), (0,3), (0,4), (0,2), (0,3),
    (0,0), (0,1), (0,2), (0,0), (0,1), (0,0)]
    else [
    (0,11), (0,12), (0,10), (0,11), (0,12), (0,9), (0,10), (0,8), (0,7), (0,11), (0,9), (0,10), (0,8), (0,6), (0,9), (0,7),
    (0,8), (0,5), (0,4), (0,6), (0,7), (0,5), (0,6), (0,3), (0,4), (0,2), (0,5), (0,3), (0,4), (0,1), (0,2), (0,12), (0,0),
    (0,3), (0,1), (0,2), (0,0), (0,1), (0,0)]
  T := fun s => if s = 0 then [3, 4, 6, 8, 9, 10, 11, 19, 20, 21, 22, 26, 27, 28, 29, 32, 34, 36, 37]
    else [1, 2, 9, 10, 11, 12, 16, 17, 18, 19, 24, 27, 28, 29, 30, 35, 36]
  M := fun s => if s = 0 then [
    .m 0, .l 0 12, .m 1, .l 0 11, .m 2, .l 1 11, .l 1 12, .l 1 10, .l 0 12, .m 3, .l 0 10, .m 4, .l 0 11, .l 1 11, .l 1 12,
    .m 5, .l 0 12, .m 6, .l 0 9, .m 7, .l 1 9, .l 1 10, .l 0 10, .l 1 8, .m 8, .l 0 8, .m 9, .l 0 7, .m 10, .l 0 9, .m 11,
    .l 0 11, .l 1 7, .l 1 11, .l 1 9, .l 1 10, .l 1 8, .m 12, .l 0 10, .m 13, .l 0 8, .l 1 6, .m 14, .l 0 9, .m 15, .l 0 6,
    .m 16, .l 1 9, .l 0 7, .m 17, .l 0 5, .m 18, .l 1 7, .l 1 8, .l 1 5, .l 1 4, .l 1 6, .l 0 8, .m 19, .l 0 6, .m 20, .l 0 7,
    .m 21, .l 0 4, .l 1 7, .m 22, .l 0 5, .l 1 5, .l 1 6, .m 23, .l 0 3, .m 24, .l 0 6, .m 25, .l 1 3, .l 1 4, .l 0 4, .l 1 2,
    .m 26, .l 0 2, .m 27, .l 0 1, .m 28, .l 0 5, .m 29, .l 0 3, .l 1 5, .l 1 3, .l 1 4, .l 1 1, .l 1 2, .l 1 12, .m 30, .l 0 4,
    .m 31, .l 0 2, .l 1 0, .m 32, .l 0 3, .m 33, .l 0 0, .m 34, .l 1 3, .l 0 1, .m 35, .l 1 1, .l 1 2, .l 1 0, .l 0 2, .m 36,
    .l 0 0, .m 37, .l 0 1, .l 1 1, .l 1 0, .m 38, .l 0 0, .m 39]
    else [
    .m 0, .l 1 12, .l 1 11, .l 0 11, .m 1, .l 0 12, .m 2, .l 0 10, .l 1 12, .l 1 10, .l 1 11, .m 3, .l 0 11, .m 4, .l 0 12,
    .m 5, .l 1 12, .l 1 9, .l 0 9, .m 6, .l 0 10, .m 7, .l 0 8, .m 8, .l 1 10, .l 1 8, .l 1 7, .l 1 9, .l 1 11, .l 0 7, .m 9,
    .l 0 11, .m 10, .l 0 9, .m 11, .l 0 10, .l 1 10, .m 12, .l 0 8, .l 1 8, .l 1 9, .m 13, .l 0 6, .m 14, .l 0 9, .m 15,
    .l 1 6, .l 1 7, .l 0 7, .l 1 5, .m 16, .l 0 8, .m 17, .l 0 5, .m 18, .l 0 4, .m 19, .l 0 6, .l 1 8, .l 1 6, .l 1 7, .l 1 4,
    .l 1 5, .m 20, .l 0 7, .m 21, .l 0 5, .m 22, .l 0 6, .m 23, .l 1 3, .l 1 6, .l 0 3, .m 24, .l 0 4, .m 25, .l 0 2, .m 26,
    .l 1 4, .l 1 2, .l 1 1, .l 1 5, .l 1 3, .l 0 5, .m 27, .l 0 3, .m 28, .l 0 4, .m 29, .l 1 4, .l 0 1, .m 30, .l 0 2, .l 1 2,
    .l 1 3, .m 31, .l 0 12, .m 32, .l 0 0, .m 33, .l 0 3, .m 34, .l 1 0, .l 1 1, .l 0 1, .m 35, .l 0 2, .m 36, .l 0 0, .l 1 2,
    .l 1 0, .l 1 1, .m 37, .l 0 1, .m 38, .l 0 0, .l 1 0, .m 39]

def king14 : Cert where
  W := 1
  m := 14
  P := fun s => if s = 0 then [
    (0,13), (0,12), (0,13), (0,11), (0,12), (0,10), (0,11), (0,13), (0,12), (0,9), (0,10), (0,8), (0,11), (0,9), (0,10), (0,7),
    (0,6), (0,8), (0,9), (0,7), (0,8), (0,0), (0,1), (0,0), (0,5), (0,6), (0,4), (0,5), (0,3), (0,7), (0,6), (0,4), (0,2),
    (0,5), (0,3), (0,4), (0,1), (0,0), (0,2), (0,3), (0,1), (0,2)]
    else [
    (0,13), (0,12), (0,13), (0,11), (0,12), (0,10), (0,11), (0,9), (0,13), (0,12), (0,10), (0,11), (0,8), (0,9), (0,7), (0,10),
    (0,8), (0,6), (0,9), (0,7), (0,0), (0,1), (0,5), (0,8), (0,0), (0,6), (0,4), (0,3), (0,5), (0,7), (0,6), (0,4), (0,5),
    (0,2), (0,3), (0,1), (0,4), (0,2), (0,0), (0,3), (0,1), (0,2)]
  T := fun s => if s = 0 then [1, 7, 8, 9, 10, 14, 15, 16, 17, 23, 28, 29, 30, 31, 35, 36, 37, 38]
    else [2, 5, 6, 7, 8, 13, 16, 17, 18, 19, 21, 23, 24, 26, 27, 28, 29, 34, 37, 38, 39, 40]
  M := fun s => if s = 0 then [
    .m 0, .l 1 13, .l 0 13, .m 1, .l 0 12, .l 1 12, .l 1 13, .m 2, .l 0 13, .l 1 11, .m 3, .l 0 11, .m 4, .l 0 12, .m 5,
    .l 0 10, .m 6, .l 1 12, .l 1 10, .l 1 11, .l 1 9, .l 1 13, .l 0 11, .m 7, .l 0 13, .m 8, .l 0 12, .l 1 12, .m 9, .l 0 9,
    .m 10, .l 0 10, .l 1 10, .l 1 11, .m 11, .l 0 8, .m 12, .l 0 11, .m 13, .l 1 8, .l 1 9, .l 0 9, .m 14, .l 1 7, .l 0 10,
    .m 15, .l 0 7, .m 16, .l 0 6, .m 17, .l 0 8, .l 1 10, .l 1 8, .l 1 6, .l 1 9, .l 1 7, .m 18, .l 0 9, .m 19, .l 0 7, .m 20,
    .l 0 8, .m 21, .l 0 0, .m 22, .l 1 0, .l 1 1, .l 0 1, .m 23, .l 0 0, .l 1 5, .l 1 8, .l 1 0, .m 24, .l 0 5, .m 25, .l 0 6,
    .m 26, .l 0 4, .m 27, .l 1 6, .l 1 4, .l 1 3, .l 1 5, .l 1 7, .l 0 5, .m 28, .l 0 3, .m 29, .l 0 7, .m 30, .l 0 6, .l 1 6,
    .m 31, .l 0 4, .l 1 4, .l 1 5, .m 32, .l 0 2, .m 33, .l 0 5, .m 34, .l 1 2, .l 1 3, .l 0 3, .m 35, .l 0 4, .m 36, .l 1 1,
    .l 0 1, .m 37, .l 0 0, .m 38, .l 0 2, .l 1 4, .l 1 2, .l 1 0, .l 1 3, .l 1 1, .m 39, .l 0 3, .m 40, .l 0 1, .m 41, .l 0 2,
    .l 1 2, .m 42]
    else [
    .m 0, .l 0 13, .m 1, .l 1 13, .l 1 12, .l 0 12, .m 2, .l 0 13, .l 1 13, .m 3, .l 0 11, .m 4, .l 1 11, .l 1 12, .l 0 12,
    .m 5, .l 1 10, .l 0 10, .m 6, .l 0 11, .m 7, .l 0 9, .m 8, .l 0 13, .l 1 11, .l 1 13, .l 1 12, .l 1 9, .l 1 10, .m 9,
    .l 0 12, .m 10, .l 0 10, .l 1 8, .m 11, .l 0 11, .m 12, .l 0 8, .m 13, .l 1 11, .l 0 9, .m 14, .l 0 7, .m 15, .l 1 9,
    .l 1 10, .l 1 7, .l 1 6, .l 1 8, .l 0 10, .m 16, .l 0 8, .m 17, .l 0 6, .m 18, .l 0 9, .l 1 9, .m 19, .l 0 7, .l 1 7,
    .l 1 8, .m 20, .l 1 0, .l 0 0, .m 21, .l 0 1, .l 1 1, .l 1 0, .m 22, .l 0 5, .m 23, .l 0 8, .m 24, .l 0 0, .m 25, .l 1 5,
    .l 1 6, .l 0 6, .l 1 4, .m 26, .l 0 4, .m 27, .l 0 3, .m 28, .l 0 5, .m 29, .l 0 7, .l 1 5, .l 1 3, .l 1 7, .l 1 6, .l 1 4,
    .m 30, .l 0 6, .m 31, .l 0 4, .l 1 2, .m 32, .l 0 5, .l 1 5, .m 33, .l 0 2, .m 34, .l 0 3, .m 35, .l 0 1, .m 36, .l 1 3,
    .l 1 4, .l 1 1, .l 1 0, .l 1 2, .l 0 4, .m 37, .l 0 2, .m 38, .l 0 0, .m 39, .l 0 3, .l 1 3, .m 40, .l 0 1, .l 1 1, .l 1 2,
    .m 41, .l 0 2, .m 42]

def king16 : Cert where
  W := 1
  m := 16
  P := fun s => if s = 0 then [
    (0,15), (0,14), (0,15), (0,13), (0,14), (0,12), (0,13), (0,15), (0,11), (0,14), (0,12), (0,13), (0,10), (0,11), (0,9),
    (0,10), (0,12), (0,11), (0,8), (0,9), (0,7), (0,10), (0,8), (0,6), (0,9), (0,5), (0,7), (0,8), (0,6), (0,7), (0,4), (0,5),
    (0,3), (0,6), (0,4), (0,5), (0,2), (0,3), (0,1), (0,4), (0,2), (0,0), (0,3), (0,1), (0,2), (0,0), (0,1), (0,0)]
    else [
    (0,15), (0,14), (0,15), (0,13), (0,14), (0,12), (0,13), (0,15), (0,11), (0,14), (0,12), (0,10), (0,13), (0,11), (0,9),
    (0,12), (0,10), (0,8), (0,11), (0,9), (0,10), (0,7), (0,8), (0,6), (0,9), (0,7), (0,5), (0,8), (0,6), (0,4), (0,7), (0,5),
    (0,6), (0,3), (0,4), (0,2), (0,5), (0,3), (0,4), (0,1), (0,2), (0,0), (0,1), (0,3), (0,2), (0,0), (0,1), (0,0)]
  T := fun s => if s = 0 then [2, 5, 6, 7, 8, 16, 17, 18, 19, 23, 24, 25, 26, 29, 31, 34, 35, 36, 37, 41, 42, 43, 46]
    else [1, 7, 8, 9, 10, 14, 15, 16, 17, 25, 26, 27, 28, 32, 33, 34, 35, 43, 44, 45, 47]
  M := fun s => if s = 0 then [
    .m 0, .l 0 15, .m 1, .l 1 15, .l 1 14, .l 0 14, .m 2, .l 0 15, .l 1 15, .m 3, .l 0 13, .m 4, .l 1 13, .l 1 14, .l 0 14,
    .l 1 12, .m 5, .l 0 12, .m 6, .l 0 13, .m 7, .l 0 15, .m 8, .l 0 11, .l 1 13, .l 1 15, .l 1 11, .l 1 14, .l 1 12, .m 9,
    .l 0 14, .m 10, .l 0 12, .m 11, .l 0 13, .m 12, .l 1 10, .l 0 10, .m 13, .l 1 13, .l 0 11, .m 14, .l 0 9, .m 15, .l 1 11,
    .l 1 9, .l 1 12, .l 1 10, .l 1 8, .l 0 10, .m 16, .l 0 12, .m 17, .l 0 11, .m 18, .l 0 8, .m 19, .l 1 11, .l 0 9, .l 1 9,
    .l 1 10, .m 20, .l 0 7, .m 21, .l 0 10, .m 22, .l 1 7, .l 1 8, .l 0 8, .m 23, .l 1 6, .l 0 6, .m 24, .l 0 9, .m 25, .l 0 5,
    .m 26, .l 0 7, .l 1 9, .l 1 7, .l 1 5, .l 1 8, .l 1 6, .m 27, .l 0 8, .m 28, .l 0 6, .m 29, .l 1 4, .l 0 7, .m 30, .l 0 4,
    .m 31, .l 1 7, .l 0 5, .m 32, .l 0 3, .m 33, .l 1 5, .l 1 6, .l 1 3, .l 1 4, .l 1 2, .l 0 6, .m 34, .l 0 4, .m 35, .l 0 5,
    .m 36, .l 0 2, .m 37, .l 1 5, .l 0 3, .l 1 3, .l 1 4, .m 38, .l 0 1, .m 39, .l 0 4, .m 40, .l 1 1, .l 1 2, .l 0 2, .l 1 0,
    .m 41, .l 0 0, .m 42, .l 0 3, .m 43, .l 0 1, .l 1 1, .l 1 3, .l 1 2, .l 1 0, .m 44, .l 0 2, .m 45, .l 0 0, .m 46, .l 0 1,
    .l 1 1, .l 1 0, .m 47, .l 0 0, .m 48]
    else [
    .m 0, .l 1 15, .l 0 15, .m 1, .l 0 14, .l 1 14, .l 1 15, .m 2, .l 0 15, .l 1 13, .m 3, .l 0 13, .m 4, .l 0 14, .m 5,
    .l 0 12, .m 6, .l 1 14, .l 1 12, .l 1 13, .l 1 15, .l 1 11, .l 0 13, .m 7, .l 0 15, .m 8, .l 0 11, .m 9, .l 0 14, .l 1 14,
    .m 10, .l 0 12, .l 1 12, .l 1 13, .m 11, .l 0 10, .m 12, .l 0 13, .m 13, .l 1 10, .l 1 11, .l 0 11, .l 1 9, .m 14, .l 0 9,
    .m 15, .l 0 12, .m 16, .l 0 10, .m 17, .l 0 8, .l 1 10, .l 1 12, .l 1 11, .l 1 8, .l 1 9, .m 18, .l 0 11, .m 19, .l 0 9,
    .m 20, .l 0 10, .m 21, .l 1 7, .l 1 10, .l 0 7, .m 22, .l 0 8, .m 23, .l 0 6, .m 24, .l 1 8, .l 1 6, .l 1 9, .l 1 5,
    .l 1 7, .l 0 9, .m 25, .l 0 7, .m 26, .l 0 5, .m 27, .l 0 8, .l 1 8, .m 28, .l 0 6, .l 1 6, .l 1 7, .m 29, .l 0 4, .m 30,
    .l 0 7, .m 31, .l 1 4, .l 1 5, .l 0 5, .l 1 3, .m 32, .l 0 6, .m 33, .l 0 3, .m 34, .l 0 4, .m 35, .l 0 2, .l 1 6, .l 1 4,
    .l 1 5, .l 1 2, .l 1 3, .m 36, .l 0 5, .m 37, .l 0 3, .m 38, .l 1 1, .l 0 4, .m 39, .l 0 1, .m 40, .l 1 4, .l 0 2, .m 41,
    .l 0 0, .m 42, .l 1 2, .l 1 0, .l 1 3, .l 1 1, .l 0 1, .m 43, .l 0 3, .m 44, .l 0 2, .l 1 2, .m 45, .l 0 0, .l 1 0, .l 1 1,
    .m 46, .l 0 1, .m 47, .l 0 0, .l 1 0, .m 48]

/-- the king graph on an `m × n` board -/
def King (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj u v := u ≠ v ∧ Nat.dist u.1 v.1 ≤ 1 ∧ Nat.dist u.2 v.2 ≤ 1
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Nat.dist_comm]; exact h.2.1, by rw [Nat.dist_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def kadj (u v : ℕ × ℕ) : Bool := decide (u ≠ v) && (decide (u.1 ≤ v.1+1) && decide (v.1 ≤ u.1+1) && decide (u.2 ≤ v.2+1) && decide (v.2 ≤ u.2+1))

lemma kadj_iff {m n : ℕ} (u v : Fin m × Fin n) : (King m n).Adj u v ↔ kadj (u.1, u.2) (v.1, v.2) = true := by
  simp only [King, kadj, Nat.dist, Bool.and_eq_true, decide_eq_true_eq, ne_eq, Prod.ext_iff, Fin.ext_iff]
  refine and_congr_right fun _ => ?_
  omega

lemma king_of_cert (C : Cert) (hW : C.W = 1) (hn : 1 ≤ C.m)
    (h0 : C.ok (fun _ r => decide (r < C.m)) kadj 0 = true) (h1 : C.ok (fun _ r => decide (r < C.m)) kadj 1 = true)
    (hb : goodB (val (fun _ r => decide (r < C.m)) 0) kadj C.m C.W ((C.P 0).map fun p => (p.2, p.1)) = true) (n : ℕ) (h : 1 ≤ n) :
    Rep 3 (King C.m n) := by
  obtain ⟨Y, g1, g2, g3⟩ := all (C := C) (vs := fun _ r => decide (r < C.m)) (adj := kadj) (s0 := 0)
    (by intro u v; rw [Bool.eq_iff_iff]; simp only [kadj, Bool.and_eq_true, decide_eq_true_eq, ne_eq, eq_comm (a := u)]; tauto)
    (by intro t r j r' j'; rw [Bool.eq_iff_iff]
        simp only [kadj, Bool.and_eq_true, decide_eq_true_eq, ne_eq, Prod.mk.injEq]; omega)
    (by intro u v h; rw [Bool.eq_false_iff]; simp only [kadj, Bool.and_eq_true, decide_eq_true_eq, ne_eq]; omega)
    (by intro c r h; simpa using h) h0 h1 (good_of_goodB (by intro v h; simpa [val] using h) hb) (n-1)
  rw [hW, Nat.sub_add_cancel h] at g1 g2 g3
  have hv : ∀ v : ℕ × ℕ, val (fun _ r => decide (r < C.m)) 0 v = true ↔ v.1 < C.m := by intro v; simp [val]
  obtain ⟨w, c, a⟩ := pull (fun u : Fin C.m × Fin n => ((u.1:ℕ), (u.2:ℕ))) (fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)) Y (fun v hv' => by
    obtain ⟨h2, h3⟩ := g1 v hv'; exact ⟨(⟨v.1, (hv v).mp h3⟩, ⟨v.2, h2⟩), rfl⟩)
  refine ⟨w, fun u => ?_, fun x y hxy => ?_⟩
  · rw [c]; exact g2 _ ((hv _).mpr u.1.2) u.2.2
  · rw [a, kadj_iff]
    exact g3 _ _ ((hv _).mpr x.1.2) x.2.2 ((hv _).mpr y.1.2) y.2.2 fun h => hxy (by
      simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2))

lemma king_embed {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') {k : ℕ} (h : Rep k (King m' n')) : Rep k (King m n) :=
  h.induced (fun u => (Fin.castLE hm u.1, Fin.castLE hn u.2)) (fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.castLE_injective hm h.1) (Fin.castLE_injective hn h.2))
    (fun x y => by rw [kadj_iff, kadj_iff]; rfl)

lemma king_swap {m n k : ℕ} (h : Rep k (King m n)) : Rep k (King n m) :=
  h.induced Prod.swap Prod.swap_injective (fun x y => by
    simp only [King, ne_eq, Prod.swap_inj, Prod.fst_swap, Prod.snd_swap]; tauto)

/-- the lower bound (Kitaev–Pyatkin, Lemma 2): `King 3 3` is not 2-representable -/
lemma king33 : ¬ Rep 2 (King 3 3) := by
  apply not_rep_two (fun u v => kadj (u.1, u.2) (v.1, v.2)) (fun x y => kadj_iff x y)
    [(0,0), (2,2), (0,2), (2,0), (0,1), (1,0), (1,2), (2,1), (1,1)] (by decide)
  decide +kernel

theorem king_upper (m n : ℕ) (h1 : 3 ≤ m) (h2 : m ≤ 16) (hn : 1 ≤ n) : Rep 3 (King m n) := by
  have h16 : Rep 3 (King 16 n) := king_of_cert king16 rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) n hn
  exact king_embed h2 le_rfl h16

/-- **Theorem.** The representation number of the king graph on an `m × n` board is 3 whenever `3 ≤ min(m,n) ≤ 16`. -/
theorem king_repNumber (m n : ℕ) (h1 : 3 ≤ min m n) (h2 : min m n ≤ 16) : RepNumber (King m n) 3 := by
  have hm : 3 ≤ m := h1.trans (min_le_left _ _)
  have hn : 3 ≤ n := h1.trans (min_le_right _ _)
  refine repNumber_three ?_ fun h => king33 (king_embed hm hn h)
  rcases le_total m n with h | h
  · rw [min_eq_left h] at h2; exact king_upper m n hm h2 (by omega)
  · rw [min_eq_right h] at h2; exact king_swap (king_upper n m hn h2 (by omega))

end WordRep

#print axioms WordRep.king_repNumber
