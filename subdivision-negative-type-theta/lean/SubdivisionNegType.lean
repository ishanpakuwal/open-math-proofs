import Mathlib

open SimpleGraph Finset

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
namespace SubdivNT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `f` restricted to `0..L` is a path of length `L` in `H`. -/
def IsPathFn (H : SimpleGraph V) (f : ℕ → V) (L : ℕ) : Prop :=
  (∀ i < L, H.Adj (f i) (f (i+1))) ∧ ∀ i j, i ≤ L → j ≤ L → f i = f j → i = j

/-- The shortest-path metric of `H` has negative type. -/
def NegType (H : SimpleGraph V) : Prop :=
  ∀ ω : V → ℝ, ∑ x, ω x = 0 → ∑ x, ∑ y, ω x * ω y * (H.dist x y : ℝ) ≤ 0

variable {H : SimpleGraph V}

lemma dist_le_fn (hc : H.Connected) {f : ℕ → V} {L : ℕ}
    (hadj : ∀ i < L, H.Adj (f i) (f (i+1))) :
    ∀ a b, a ≤ b → b ≤ L → H.dist (f a) (f b) ≤ b - a := by
  intro a b hab hbL
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 := ih (by omega)
    have h2 : H.dist (f b) (f (b+1)) = 1 := dist_eq_one_iff_adj.mpr (hadj b (by omega))
    have := hc.dist_triangle (u := f a) (v := f b) (w := f (b+1))
    omega

lemma exists_geod (hc : H.Connected) (x y : V) :
    ∃ f : ℕ → V, f 0 = x ∧ f (H.dist x y) = y ∧ IsPathFn H f (H.dist x y) := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  have hadj : ∀ i < H.dist x y, H.Adj (p.getVert i) (p.getVert (i+1)) :=
    fun i hi => p.adj_getVert_succ (by omega)
  have h3 : p.getVert (H.dist x y) = y := by rw [← hp]; exact p.getVert_length
  have key : ∀ i ≤ H.dist x y, H.dist x (p.getVert i) = i := by
    intro i hi
    have h1 := dist_le_fn hc hadj 0 i (by omega) hi
    have h2 := dist_le_fn hc hadj i (H.dist x y) hi le_rfl
    rw [Walk.getVert_zero] at h1
    rw [h3] at h2
    have := hc.dist_triangle (u := x) (v := p.getVert i) (w := y)
    omega
  refine ⟨fun i => p.getVert i, p.getVert_zero, h3, hadj, ?_⟩
  intro i j hi hj h
  have e1 := key i hi
  have e2 := key j hj
  simp only at h
  rw [h] at e1
  omega

lemma IsPathFn.rev {f : ℕ → V} {L : ℕ} (h : IsPathFn H f L) :
    IsPathFn H (fun r => f (L - r)) L := by
  refine ⟨fun i hi => ?_, fun i j hi hj e => ?_⟩
  · have := h.1 (L - (i+1)) (by omega)
    have e : L - (i+1) + 1 = L - i := by omega
    rw [e] at this
    exact this.symm
  · have := h.2 (L - i) (L - j) (by omega) (by omega) e
    omega

lemma IsPathFn.mono {f : ℕ → V} {L L' : ℕ} (h : IsPathFn H f L) (hL : L' ≤ L) :
    IsPathFn H f L' :=
  ⟨fun i hi => h.1 i (by omega), fun i j hi hj e => h.2 i j (by omega) (by omega) e⟩

lemma IsPathFn.shift {f : ℕ → V} {L : ℕ} (h : IsPathFn H f L) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L) :
    IsPathFn H (fun r => f (a + r)) (b - a) := by
  refine ⟨fun i hi => ?_, fun i j hi hj e => ?_⟩
  · have := h.1 (a + i) (by omega)
    rwa [show a + i + 1 = a + (i+1) by omega] at this
  · have := h.2 (a+i) (a+j) (by omega) (by omega) e
    omega

lemma three_le_degree [DecidableRel H.Adj] {x a b c : V} (ha : H.Adj x a) (hb : H.Adj x b)
    (hc : H.Adj x c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ H.degree x := by
  rw [← card_neighborFinset_eq_degree]
  have hs : ({a, b, c} : Finset V) ⊆ H.neighborFinset x := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simpa
  have h3 : ({a, b, c} : Finset V).card = 3 := by
    rw [card_insert_of_notMem, card_pair hbc]
    simp [hab, hac]
  exact h3 ▸ card_le_card hs

lemma nbr_of_deg_lt [DecidableRel H.Adj] {x a b w : V} (hd : H.degree x < 3) (ha : H.Adj x a)
    (hb : H.Adj x b) (hab : a ≠ b) (hw : H.Adj x w) : w = a ∨ w = b := by
  by_contra h
  push_neg at h
  have := three_le_degree ha hb hw hab (Ne.symm h.1) (Ne.symm h.2)
  omega

lemma adj_tri (hc : H.Connected) {p p' q : V} (h : H.Adj p p') :
    H.dist p q ≤ H.dist p' q + 1 := by
  have := hc.dist_triangle (u := p) (v := p') (w := q)
  have h1 : H.dist p p' = 1 := dist_eq_one_iff_adj.mpr h
  omega

lemma deg2_dist [DecidableRel H.Adj] (hc : H.Connected) {p a b q : V} (hd : H.degree p < 3)
    (ha : H.Adj p a) (hb : H.Adj p b) (hab : a ≠ b) (hpq : p ≠ q) :
    ∃ c, (c = a ∨ c = b) ∧ H.dist p q = H.dist c q + 1 := by
  obtain ⟨f, f0, fD, hf⟩ := exists_geod hc p q
  have hpos : 0 < H.dist p q := hc.pos_dist_of_ne hpq
  have h1 : H.Adj p (f 1) := by have := hf.1 0 hpos; rwa [f0] at this
  refine ⟨f 1, nbr_of_deg_lt hd ha hb hab h1, ?_⟩
  have h2 := dist_le_fn hc hf.1 1 (H.dist p q) hpos le_rfl
  rw [fD] at h2
  have h3 := adj_tri hc (q := q) h1
  omega

/-- Marked graph: `O` contains every vertex of degree ≥ 3, and every path between
vertices of `O` has length divisible by `m`. -/
structure Marked (H : SimpleGraph V) [DecidableRel H.Adj] (O : Set V) (m : ℕ) : Prop where
  conn : H.Connected
  m4 : 4 ≤ m
  deg : ∀ x, 3 ≤ H.degree x → x ∈ O
  div : ∀ f L, IsPathFn H f L → f 0 ∈ O → f L ∈ O → m ∣ L

lemma Marked.far [DecidableRel H.Adj] {O : Set V} {m : ℕ} (hM : Marked H O m) {x y : V}
    (hx : x ∈ O) (hy : y ∈ O) (hxy : x ≠ y) : m ≤ H.dist x y := by
  obtain ⟨f, f0, fD, hf⟩ := exists_geod hM.conn x y
  have hd := hM.div f _ hf (by rw [f0]; exact hx) (by rw [fD]; exact hy)
  exact Nat.le_of_dvd (hM.conn.pos_dist_of_ne hxy) hd

end SubdivNT

namespace SubdivNT
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- A theta: two vertices of `O` joined by three paths with pairwise disjoint interiors. -/
structure IsTheta (H : SimpleGraph V) (O : Set V) (u v : V) (ℓ : Fin 3 → ℕ)
    (P : Fin 3 → ℕ → V) : Prop where
  hu : u ∈ O
  hv : v ∈ O
  pos : ∀ j, 1 ≤ ℓ j
  path : ∀ j, IsPathFn H (P j) (ℓ j)
  start : ∀ j, P j 0 = u
  stop : ∀ j, P j (ℓ j) = v
  disj : ∀ j j', j ≠ j' → ∀ a b, 0 < a → a < ℓ j → 0 < b → b < ℓ j' → P j a ≠ P j' b

def OnT (ℓ : Fin 3 → ℕ) (P : Fin 3 → ℕ → V) (x : V) : Prop := ∃ j b, b ≤ ℓ j ∧ P j b = x

def IsMinT (H : SimpleGraph V) (O : Set V) (ℓ : Fin 3 → ℕ) : Prop :=
  ∀ u' v' ℓ' P', IsTheta H O u' v' ℓ' P' → ∑ j, ℓ j ≤ ∑ j, ℓ' j

variable {O : Set V} {m : ℕ} {u v : V} {ℓ : Fin 3 → ℕ} {P : Fin 3 → ℕ → V}

lemma IsTheta.inj (T : IsTheta H O u v ℓ P) {j a b} (ha : a ≤ ℓ j) (hb : b ≤ ℓ j)
    (h : P j a = P j b) : a = b := (T.path j).2 a b ha hb h

lemma IsTheta.u_ne_v (T : IsTheta H O u v ℓ P) : u ≠ v := by
  intro h
  have := T.inj (j := 0) (Nat.zero_le _) le_rfl (by rw [T.start, T.stop, h])
  have := T.pos 0
  omega

lemma IsTheta.eq_cases (T : IsTheta H O u v ℓ P) {j j' a b} (ha : a ≤ ℓ j) (hb : b ≤ ℓ j')
    (h : P j a = P j' b) : (j = j' ∧ a = b) ∨ (a = 0 ∧ b = 0) ∨ (a = ℓ j ∧ b = ℓ j') := by
  by_cases hj : j = j'
  · subst hj; exact Or.inl ⟨rfl, T.inj ha hb h⟩
  right
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    rw [T.start, ← T.start j'] at h
    exact Or.inl ⟨rfl, (T.inj (Nat.zero_le _) hb h).symm⟩
  rcases (show a = ℓ j ∨ a < ℓ j by omega) with h1 | h1
  · subst h1
    rw [T.stop, ← T.stop j'] at h
    exact Or.inr ⟨rfl, (T.inj le_rfl hb h).symm⟩
  exfalso
  rcases Nat.eq_zero_or_pos b with h2 | h2
  · subst h2
    rw [T.start, ← T.start j] at h
    have := T.inj ha (Nat.zero_le _) h; omega
  rcases (show b = ℓ j' ∨ b < ℓ j' by omega) with h3 | h3
  · subst h3
    rw [T.stop, ← T.stop j] at h
    have := T.inj ha le_rfl h; omega
  exact T.disj j j' hj a b h0 h1 h2 h3 h

lemma IsTheta.onT (T : IsTheta H O u v ℓ P) {j b} (hb : b ≤ ℓ j) : OnT ℓ P (P j b) :=
  ⟨j, b, hb, rfl⟩

lemma IsTheta.dvd (hM : Marked H O m) (T : IsTheta H O u v ℓ P) (j) : m ∣ ℓ j :=
  hM.div _ _ (T.path j) (by rw [T.start]; exact T.hu) (by rw [T.stop]; exact T.hv)

lemma IsTheta.len_ge (hM : Marked H O m) (T : IsTheta H O u v ℓ P) (j) : m ≤ ℓ j :=
  Nat.le_of_dvd (T.pos j) (T.dvd hM j)

lemma IsTheta.dist_le (hc : H.Connected) (T : IsTheta H O u v ℓ P) (j) {a b} (hab : a ≤ b)
    (hb : b ≤ ℓ j) : H.dist (P j a) (P j b) ≤ b - a :=
  dist_le_fn hc (T.path j).1 a b hab hb

/-- An interior vertex of a theta path with a third neighbour lies in `O`. -/
lemma IsTheta.orig_of_branch (hM : Marked H O m) (T : IsTheta H O u v ℓ P) {j c}
    (hc0 : 0 < c) (hc : c < ℓ j) {w} (hw : H.Adj (P j c) w) (h1 : w ≠ P j (c-1))
    (h2 : w ≠ P j (c+1)) : P j c ∈ O := by
  apply hM.deg
  have a1 : H.Adj (P j c) (P j (c-1)) := by
    have := (T.path j).1 (c-1) (by omega)
    rw [show c - 1 + 1 = c by omega] at this
    exact this.symm
  have a2 : H.Adj (P j c) (P j (c+1)) := (T.path j).1 c hc
  have hne : P j (c-1) ≠ P j (c+1) := by
    intro e; have := T.inj (by omega) (by omega) e; omega
  exact three_le_degree a1 a2 hw hne (Ne.symm h1) (Ne.symm h2)

lemma IsTheta.replace (T : IsTheta H O u v ℓ P) (j : Fin 3) (Q : ℕ → V) (L : ℕ)
    (hL : 1 ≤ L) (hQ : IsPathFn H Q L) (h0 : Q 0 = u) (hLv : Q L = v)
    (hd : ∀ j', j' ≠ j → ∀ a b, 0 < a → a < L → 0 < b → b < ℓ j' → Q a ≠ P j' b) :
    IsTheta H O u v (Function.update ℓ j L) (Function.update P j Q) := by
  refine ⟨T.hu, T.hv, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; by_cases hi : i = j
    · subst hi; simpa
    · simp [hi, T.pos i]
  · intro i; by_cases hi : i = j
    · subst hi; simpa
    · simpa [hi] using T.path i
  · intro i; by_cases hi : i = j
    · subst hi; simpa
    · simpa [hi] using T.start i
  · intro i; by_cases hi : i = j
    · subst hi; simpa
    · simpa [hi] using T.stop i
  · intro i i' hii' a b ha ha' hb hb'
    by_cases hi : i = j
    · subst hi
      have hi' : i' ≠ i := Ne.symm hii'
      simp only [Function.update_self, Function.update_of_ne hi'] at ha' hb' ⊢
      exact hd i' hi' a b ha ha' hb hb'
    by_cases hi' : i' = j
    · subst hi'
      simp only [Function.update_self, Function.update_of_ne hi] at ha' hb' ⊢
      exact fun e => hd i hi b a hb hb' ha ha' e.symm
    simp only [Function.update_of_ne hi, Function.update_of_ne hi'] at ha' hb' ⊢
    exact T.disj i i' hii' a b ha ha' hb hb'

lemma sum_update3 (ℓ : Fin 3 → ℕ) (j : Fin 3) (L : ℕ) :
    ∑ i, Function.update ℓ j L i + ℓ j = ∑ i, ℓ i + L := by
  fin_cases j <;> simp [Fin.sum_univ_three, Function.update] <;> omega

/-- Lemma 1(a): a shortcut between two points of one path is at least as long. -/
lemma short_same (T : IsTheta H O u v ℓ P) (hmin : IsMinT H O ℓ) {j p q} (hpq : p < q)
    (hq : q ≤ ℓ j) {S : ℕ → V} {L : ℕ} (hL : 1 ≤ L) (hS : IsPathFn H S L)
    (hS0 : S 0 = P j p) (hSL : S L = P j q) (hout : ∀ i, 0 < i → i < L → ¬ OnT ℓ P (S i)) :
    q - p ≤ L := by
  by_contra hlt
  push_neg at hlt
  set Q : ℕ → V := fun t => if t ≤ p then P j t else if t ≤ p + L then S (t - p)
    else P j (t - p - L + q) with hQdef
  set L' := ℓ j - (q - p) + L with hL'
  have hQ1 : ∀ t, t ≤ p → Q t = P j t := fun t ht => by simp [hQdef, ht]
  have hQ2 : ∀ t, p ≤ t → t ≤ p + L → Q t = S (t - p) := by
    intro t h1 h2
    by_cases ht : t ≤ p
    · have : t = p := by omega
      subst this; simp [hQdef, hS0]
    · simp [hQdef, ht, h2]
  have hQ3 : ∀ t, p + L ≤ t → Q t = P j (t - p - L + q) := by
    intro t h1
    by_cases ht : t ≤ p + L
    · have : t = p + L := by omega
      subst this
      rw [hQ2 _ (by omega) le_rfl, show p + L - p = L by omega, hSL]
      congr 1; omega
    · simp [hQdef, show ¬ t ≤ p by omega, ht]
  -- region description
  have reg : ∀ t, t ≤ L' → (∃ c, c ≤ ℓ j ∧ Q t = P j c ∧ (t ≤ p → c = t) ∧
      (p + L ≤ t → c = t - p - L + q) ∧ (t ≤ p ∨ p + L ≤ t)) ∨
      (p < t ∧ t < p + L ∧ Q t = S (t - p)) := by
    intro t ht
    rcases (show t ≤ p ∨ (p < t ∧ t < p + L) ∨ p + L ≤ t by omega) with h | h | h
    · exact Or.inl ⟨t, by omega, hQ1 t h, fun _ => rfl, fun h' => by omega, Or.inl h⟩
    · exact Or.inr ⟨h.1, h.2, hQ2 t (by omega) (by omega)⟩
    · exact Or.inl ⟨t - p - L + q, by omega, hQ3 t h, fun h' => by omega, fun _ => rfl, Or.inr h⟩
  have hpath : IsPathFn H Q L' := by
    refine ⟨fun t ht => ?_, fun a b ha hb e => ?_⟩
    · rcases (show t < p ∨ (p ≤ t ∧ t < p + L) ∨ p + L ≤ t by omega) with h | h | h
      · rw [hQ1 t (by omega), hQ1 (t+1) (by omega)]; exact (T.path j).1 t (by omega)
      · rw [hQ2 t (by omega) (by omega), hQ2 (t+1) (by omega) (by omega),
          show t + 1 - p = t - p + 1 by omega]
        exact hS.1 _ (by omega)
      · rw [hQ3 t h, hQ3 (t+1) (by omega), show t + 1 - p - L + q = t - p - L + q + 1 by omega]
        exact (T.path j).1 _ (by omega)
    · rcases reg a ha with ⟨c, hc, hQa, hca1, hca2, hra⟩ | ⟨ha1, ha2, hQa⟩ <;>
      rcases reg b hb with ⟨d, hd, hQb, hdb1, hdb2, hrb⟩ | ⟨hb1, hb2, hQb⟩
      · rw [hQa, hQb] at e
        have := T.inj hc hd e
        subst this
        rcases hra with h1 | h1 <;> rcases hrb with h2 | h2
        · have := hca1 h1; have := hdb1 h2; omega
        · have := hca1 h1; have := hdb2 h2; omega
        · have := hca2 h1; have := hdb1 h2; omega
        · have := hca2 h1; have := hdb2 h2; omega
      · rw [hQa, hQb] at e
        exact absurd ⟨j, c, hc, e⟩ (hout (b - p) (by omega) (by omega))
      · rw [hQa, hQb] at e
        exact absurd ⟨j, d, hd, e.symm⟩ (hout (a - p) (by omega) (by omega))
      · rw [hQa, hQb] at e
        have := hS.2 _ _ (by omega) (by omega) e
        omega
  have hstart : Q 0 = u := by rw [hQ1 0 (Nat.zero_le _), T.start]
  have hstop : Q L' = v := by
    rw [hQ3 L' (by omega), show L' - p - L + q = ℓ j by omega, T.stop]
  have hdisj : ∀ j', j' ≠ j → ∀ a b, 0 < a → a < L' → 0 < b → b < ℓ j' → Q a ≠ P j' b := by
    intro j' hj' a b ha ha' hb hb' e
    rcases reg a ha'.le with ⟨c, hc, hQa, hca1, hca2, hra⟩ | ⟨ha1, ha2, hQa⟩
    · rw [hQa] at e
      have hc0 : 0 < c := by
        rcases hra with h | h
        · rw [hca1 h]; exact ha
        · have := hca2 h; omega
      have hc1 : c < ℓ j := by
        rcases hra with h | h
        · rw [hca1 h]; omega
        · have := hca2 h; omega
      exact T.disj j j' (Ne.symm hj') c b hc0 hc1 hb hb' e
    · rw [hQa] at e
      exact hout (a - p) (by omega) (by omega) ⟨j', b, hb'.le, e.symm⟩
  have T' := T.replace j Q L' (by omega) hpath hstart hstop hdisj
  have h1 := hmin _ _ _ _ T'
  have h2 := sum_update3 ℓ j L'
  omega


lemma third3 : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by decide

lemma sum3 (ℓ : Fin 3 → ℕ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ x, ℓ x = ℓ i + ℓ j + ℓ k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> omega

lemma IsTheta.interior_eq (T : IsTheta H O u v ℓ P) {j j' a c} (ha0 : 0 < a) (ha : a < ℓ j)
    (hc : c ≤ ℓ j') (h : P j a = P j' c) : j = j' ∧ a = c := by
  rcases T.eq_cases ha.le hc h with h1 | h1 | h1
  · exact h1
  · omega
  · omega

/-- Lemma 1(b): a shortcut between interiors of two different paths. -/
lemma short_cross (hM : Marked H O m) (T : IsTheta H O u v ℓ P) (hmin : IsMinT H O ℓ)
    {i j : Fin 3} (hij : i ≠ j) {a b : ℕ} (ha0 : 0 < a) (ha : a < ℓ i) (hb0 : 0 < b)
    (hb : b < ℓ j) {S : ℕ → V} {L : ℕ} (hL : 1 ≤ L) (hS : IsPathFn H S L)
    (hS0 : S 0 = P i a) (hSL : S L = P j b) (hout : ∀ r, 0 < r → r < L → ¬ OnT ℓ P (S r)) :
    a ≤ L := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨k, hki, hkj⟩ := third3 i j hij
  have hw : P j b ∈ O := by
    have hadj : H.Adj (P j b) (S (L-1)) := by
      have := hS.1 (L-1) (by omega)
      rw [show L - 1 + 1 = L by omega, hSL] at this
      exact this.symm
    have hne : ∀ c, c ≤ ℓ j → S (L-1) ≠ P j c := by
      intro c hc e
      rcases (show L = 1 ∨ 1 < L by omega) with h1 | h1
      · rw [h1, show 1 - 1 = 0 by rfl, hS0] at e
        exact hij (T.interior_eq ha0 ha hc e).1
      · exact hout (L-1) (by omega) (by omega) ⟨j, c, hc, e.symm⟩
    exact T.orig_of_branch hM hb0 hb hadj (hne _ (by omega)) (hne _ (by omega))
  set A : ℕ → V := fun t => P j (b + t) with hAdef
  set B : ℕ → V := fun t => if t ≤ L then S (L - t) else P i (a + t - L) with hBdef
  set C : ℕ → V := fun t => if t ≤ b then P j (b - t) else P k (t - b) with hCdef
  set LA := ℓ j - b with hLA
  set LB := L + (ℓ i - a) with hLB
  set LC := b + ℓ k with hLC
  have hB1 : ∀ t, t ≤ L → B t = S (L - t) := fun t ht => by simp [hBdef, ht]
  have hB2 : ∀ t, L ≤ t → B t = P i (a + t - L) := by
    intro t ht
    by_cases h : t ≤ L
    · have : t = L := by omega
      subst this; simp [hBdef, hS0]
    · simp [hBdef, h]
  have hC1 : ∀ t, t ≤ b → C t = P j (b - t) := fun t ht => by simp [hCdef, ht]
  have hC2 : ∀ t, b ≤ t → C t = P k (t - b) := by
    intro t ht
    by_cases h : t ≤ b
    · have : t = b := by omega
      subst this; simp [hCdef, T.start]
    · simp [hCdef, h]
  have pA : IsPathFn H A LA := (T.path j).shift b (ℓ j) hb.le le_rfl
  have pB : IsPathFn H B LB := by
    refine ⟨fun t ht => ?_, fun t1 t2 h1 h2 e => ?_⟩
    · rcases (show t < L ∨ L ≤ t by omega) with h | h
      · rw [hB1 t h.le, hB1 (t+1) h]; exact hS.rev.1 t h
      · rw [hB2 t h, hB2 (t+1) (by omega), show a + (t+1) - L = a + t - L + 1 by omega]
        exact (T.path i).1 _ (by omega)
    · rcases (show t1 < L ∨ L ≤ t1 by omega) with g1 | g1 <;>
      rcases (show t2 < L ∨ L ≤ t2 by omega) with g2 | g2
      · rw [hB1 t1 g1.le, hB1 t2 g2.le] at e
        have := hS.2 _ _ (by omega) (by omega) e; omega
      · rw [hB1 t1 g1.le, hB2 t2 g2] at e
        rcases Nat.eq_zero_or_pos t1 with z | z
        · subst z; rw [Nat.sub_zero, hSL] at e
          exact absurd (T.interior_eq hb0 hb (by omega) e).1 (Ne.symm hij)
        · exact absurd ⟨i, _, by omega, e.symm⟩ (hout (L - t1) (by omega) (by omega))
      · rw [hB2 t1 g1, hB1 t2 g2.le] at e
        rcases Nat.eq_zero_or_pos t2 with z | z
        · subst z; rw [Nat.sub_zero, hSL] at e
          exact absurd (T.interior_eq hb0 hb (by omega) e.symm).1 (Ne.symm hij)
        · exact absurd ⟨i, _, by omega, e⟩ (hout (L - t2) (by omega) (by omega))
      · rw [hB2 t1 g1, hB2 t2 g2] at e
        have := T.inj (by omega) (by omega) e; omega
  have pC : IsPathFn H C LC := by
    refine ⟨fun t ht => ?_, fun t1 t2 h1 h2 e => ?_⟩
    · rcases (show t < b ∨ b ≤ t by omega) with h | h
      · rw [hC1 t h.le, hC1 (t+1) h]
        have := (T.path j).1 (b - (t+1)) (by omega)
        rw [show b - (t+1) + 1 = b - t by omega] at this
        exact this.symm
      · rw [hC2 t h, hC2 (t+1) (by omega), show t + 1 - b = t - b + 1 by omega]
        exact (T.path k).1 _ (by omega)
    · rcases (show t1 ≤ b ∨ b ≤ t1 by omega) with g1 | g1 <;>
      rcases (show t2 ≤ b ∨ b ≤ t2 by omega) with g2 | g2
      · rw [hC1 t1 g1, hC1 t2 g2] at e
        have := T.inj (by omega) (by omega) e; omega
      · rw [hC1 t1 g1, hC2 t2 g2] at e
        rcases T.eq_cases (by omega) (by omega) e with h | h | h
        · exact absurd h.1 (Ne.symm hkj)
        · omega
        · omega
      · rw [hC2 t1 g1, hC1 t2 g2] at e
        rcases T.eq_cases (by omega) (by omega) e with h | h | h
        · exact absurd h.1 hkj
        · omega
        · omega
      · rw [hC2 t1 g1, hC2 t2 g2] at e
        have := T.inj (by omega) (by omega) e; omega
  have AB : ∀ t1 t2, 0 < t1 → t1 < LA → 0 < t2 → t2 < LB → A t1 ≠ B t2 := by
    intro t1 t2 h1 h1' h2 h2' e
    rcases (show t2 < L ∨ L ≤ t2 by omega) with g | g
    · rw [hB1 t2 g.le] at e
      exact hout (L - t2) (by omega) (by omega) ⟨j, b + t1, by omega, e⟩
    · rw [hB2 t2 g] at e
      exact hij (T.interior_eq (j := j) (by omega) (by omega) (by omega) e).1.symm
  have AC : ∀ t1 t2, 0 < t1 → t1 < LA → 0 < t2 → t2 < LC → A t1 ≠ C t2 := by
    intro t1 t2 h1 h1' h2 h2' e
    rcases (show t2 ≤ b ∨ b ≤ t2 by omega) with g | g
    · rw [hC1 t2 g] at e
      have := T.inj (by omega) (by omega) e; omega
    · rw [hC2 t2 g] at e
      exact hkj (T.interior_eq (j := j) (by omega) (by omega) (by omega) e).1.symm
  have BC : ∀ t1 t2, 0 < t1 → t1 < LB → 0 < t2 → t2 < LC → B t1 ≠ C t2 := by
    intro t1 t2 h1 h1' h2 h2' e
    have hCon : OnT ℓ P (C t2) := by
      rcases (show t2 ≤ b ∨ b ≤ t2 by omega) with g | g
      · rw [hC1 t2 g]; exact ⟨j, _, by omega, rfl⟩
      · rw [hC2 t2 g]; exact ⟨k, _, by omega, rfl⟩
    rcases (show t1 < L ∨ L ≤ t1 by omega) with g | g
    · rw [hB1 t1 g.le] at e
      exact hout (L - t1) (by omega) (by omega) (e ▸ hCon)
    · rw [hB2 t1 g] at e
      rcases (show t2 ≤ b ∨ b ≤ t2 by omega) with g' | g'
      · rw [hC1 t2 g'] at e
        exact hij (T.interior_eq (j := i) (by omega) (by omega) (by omega) e).1
      · rw [hC2 t2 g'] at e
        exact hki (T.interior_eq (j := i) (by omega) (by omega) (by omega) e).1.symm
  have T' : IsTheta H O (P j b) v ![LA, LB, LC] ![A, B, C] := by
    refine ⟨hw, T.hv, ?_, ?_, ?_, ?_, ?_⟩
    · intro jj; fin_cases jj <;> simp <;> omega
    · intro jj; fin_cases jj
      · exact pA
      · exact pB
      · exact pC
    · intro jj; fin_cases jj
      · simp [hAdef]
      · show B 0 = P j b
        rw [hB1 0 (Nat.zero_le _), Nat.sub_zero, hSL]
      · simp [hCdef]
    · intro jj; fin_cases jj
      · simp only [Fin.isValue, Matrix.cons_val_zero]
        show P j (b + (ℓ j - b)) = v
        rw [show b + (ℓ j - b) = ℓ j by omega, T.stop]
      · show B LB = v
        rw [hB2 _ (by omega), show a + LB - L = ℓ i by omega, T.stop]
      · show C LC = v
        rw [hC2 _ (by omega), show LC - b = ℓ k by omega, T.stop]
    · intro j1 j2 h12 x y hx hx' hy hy'
      fin_cases j1 <;> fin_cases j2 <;> simp at h12 hx' hy' ⊢
      · exact AB x y hx hx' hy hy'
      · exact AC x y hx hx' hy hy'
      · exact fun e => AB y x hy hy' hx hx' e.symm
      · exact BC x y hx hx' hy hy'
      · exact fun e => AC y x hy hy' hx hx' e.symm
      · exact fun e => BC y x hy hy' hx hx' e.symm
  have h1 : ∑ x, ℓ x ≤ LA + LB + LC := by
    have := hmin _ _ _ _ T'
    simpa [Fin.sum_univ_three] using this
  have h2 := sum3 ℓ hij (Ne.symm hki) (Ne.symm hkj)
  omega


/-- Theta distances from `P 0 s`. -/
def fT (ℓ : Fin 3 → ℕ) (s : ℕ) (j : Fin 3) (b : ℕ) : ℕ :=
  if j = 0 then (b - s) + (s - b) else min (s + b) (ℓ 0 - s + (ℓ j - b))

lemma fT_zero {s : ℕ} (hs : s ≤ 2) (h4 : 4 ≤ ℓ 0) (j : Fin 3) : fT ℓ s j 0 = s := by
  unfold fT; split_ifs <;> omega

lemma fT_top {s : ℕ} (hs : s ≤ 2) (h4 : 4 ≤ ℓ 0) {j : Fin 3} (hj : ℓ 0 ≤ ℓ j) :
    fT ℓ s j (ℓ j) = ℓ 0 - s := by
  by_cases h : j = 0
  · subst h; simp [fT]; omega
  · simp [fT, h]; omega

lemma fT_lip {s : ℕ} {j : Fin 3} {b b' : ℕ} (hb : b ≤ ℓ j) (hb' : b' ≤ ℓ j) :
    fT ℓ s j b ≤ fT ℓ s j b' + (b - b') + (b' - b) := by
  unfold fT; split_ifs <;> omega

lemma fT_le {s : ℕ} (j : Fin 3) (b : ℕ) : fT ℓ s j b ≤ s + b := by
  unfold fT; split_ifs <;> omega

/-- Lemma 2: distances from the three points of `P 0` next to `u` are theta distances. -/
lemma lemma2 (hM : Marked H O m) (T : IsTheta H O u v ℓ P) (hmin : IsMinT H O ℓ)
    (h01 : ℓ 0 ≤ ℓ 1) (h12 : ℓ 1 ≤ ℓ 2) {s : ℕ} (hs : s ≤ 2) {j : Fin 3} {b : ℕ}
    (hb : b ≤ ℓ j) : fT ℓ s j b ≤ H.dist (P 0 s) (P j b) := by
  have hc := hM.conn
  have h4 : 4 ≤ ℓ 0 := le_trans hM.m4 (T.len_ge hM 0)
  have hl : ∀ jj, ℓ 0 ≤ ℓ jj := by intro jj; fin_cases jj <;> simp <;> omega
  obtain ⟨Q, Q0, QD, hQ⟩ := exists_geod hc (P 0 s) (P j b)
  set D := H.dist (P 0 s) (P j b)
  suffices key : ∀ i, i ≤ D → ∀ jj c, c ≤ ℓ jj → Q i = P jj c → fT ℓ s jj c ≤ i from
    key D le_rfl j b hb QD
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
  intro hiD jj c hc' hQi
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0
    rw [Q0] at hQi
    rcases T.eq_cases (j := jj) (j' := 0) hc' (by omega) hQi.symm with h | h | h
    · obtain ⟨rfl, rfl⟩ := h; simp [fT]
    · rw [h.1, fT_zero hs h4]; omega
    · omega
  classical
  set i' := Nat.findGreatest (fun r => OnT ℓ P (Q r)) (i - 1) with hi'
  have hi'le : i' ≤ i - 1 := Nat.findGreatest_le _
  have hQ0T : OnT ℓ P (Q 0) := by rw [Q0]; exact T.onT (by omega)
  have hspec : OnT ℓ P (Q i') :=
    Nat.findGreatest_spec (P := fun r => OnT ℓ P (Q r)) (m := 0) (Nat.zero_le _) hQ0T
  have hgr : ∀ r, i' < r → r ≤ i - 1 → ¬ OnT ℓ P (Q r) :=
    fun r h1 h2 => Nat.findGreatest_is_greatest h1 h2
  set L := i - i' with hLdef
  set S : ℕ → V := fun r => Q (i' + r) with hSdef
  have hS : IsPathFn H S L := hQ.shift i' i (by omega) hiD
  have hS0 : S 0 = Q i' := by simp [S]
  have hSL : S L = Q i := by simp only [S]; congr 1; omega
  have hout : ∀ r, 0 < r → r < L → ¬ OnT ℓ P (S r) :=
    fun r h1 h2 => hgr (i' + r) (by omega) (by omega)
  have hL : 1 ≤ L := by omega
  have IH' : ∀ jj c, c ≤ ℓ jj → Q i' = P jj c → fT ℓ s jj c ≤ i' :=
    fun jj c hc e => IH i' (by omega) (by omega) jj c hc e
  have same : ∀ jj c1 c2, c1 ≤ ℓ jj → c2 ≤ ℓ jj → Q i' = P jj c1 → Q i = P jj c2 →
      fT ℓ s jj c2 ≤ i := by
    intro jj c1 c2 h1 h2 e1 e2
    have hd : (c2 - c1) + (c1 - c2) ≤ L := by
      rcases lt_trichotomy c1 c2 with h | h | h
      · have := short_same T hmin h h2 hL hS (by rw [hS0, e1]) (by rw [hSL, e2]) hout
        omega
      · subst h; omega
      · have := short_same T hmin h h1 hL hS.rev (by simp only [Nat.sub_zero]; rw [hSL, e2])
          (by simp only [Nat.sub_self]; rw [hS0, e1])
          (fun r h1 h2 => hout (L - r) (by omega) (by omega))
        omega
    have := IH' jj c1 h1 e1
    have := fT_lip (ℓ := ℓ) (s := s) h2 h1
    omega
  obtain ⟨j', b', hb', hQ'⟩ := hspec
  by_cases hjj : jj = j'
  · subst hjj; exact same jj b' c hb' hc' hQ'.symm hQi
  rcases Nat.eq_zero_or_pos b' with z | z
  · subst z; exact same jj 0 c (Nat.zero_le _) hc' (by rw [← hQ', T.start, T.start]) hQi
  rcases (show b' = ℓ j' ∨ b' < ℓ j' by omega) with t | t
  · rw [t] at hQ'
    exact same jj (ℓ jj) c le_rfl hc' (by rw [← hQ', T.stop, T.stop]) hQi
  rcases Nat.eq_zero_or_pos c with z' | z'
  · subst z'
    have := same j' b' 0 hb' (Nat.zero_le _) hQ'.symm (by rw [hQi, T.start, T.start])
    rw [fT_zero hs h4] at this ⊢; exact this
  rcases (show c = ℓ jj ∨ c < ℓ jj by omega) with t' | t'
  · rw [t'] at hQi ⊢
    have := same j' b' (ℓ j') hb' le_rfl hQ'.symm (by rw [hQi, T.stop, T.stop])
    rw [fT_top hs h4 (hl j')] at this; rw [fT_top hs h4 (hl jj)]; exact this
  have hcL : c ≤ L := short_cross hM T hmin hjj z' t' z t (S := fun r => S (L - r)) hL hS.rev
    (by simp only [Nat.sub_zero]; rw [hSL, hQi]) (by simp only [Nat.sub_self]; rw [hS0, hQ'])
    (fun r h1 h2 => hout (L - r) (by omega) (by omega))
  have horig : Q i' ∈ O := by
    rw [← hQ']
    have hadj : H.Adj (P j' b') (Q (i'+1)) := by rw [hQ']; exact hQ.1 i' (by omega)
    have hne : ∀ d, d ≤ ℓ j' → Q (i'+1) ≠ P j' d := by
      intro d hd e
      rcases (show L = 1 ∨ 1 < L by omega) with h1 | h1
      · rw [show i' + 1 = i by omega, hQi] at e
        exact hjj (T.interior_eq z' t' hd e).1
      · exact hout 1 (by omega) h1 ⟨j', d, hd, by simpa [S] using e.symm⟩
    exact T.orig_of_branch hM z t hadj (hne _ (by omega)) (hne _ (by omega))
  have hne_u : u ≠ Q i' := by
    rw [← hQ', ← T.start j']; intro e; have := T.inj (Nat.zero_le _) hb' e; omega
  have h1 := hM.far T.hu horig hne_u
  have h2 : H.dist u (P 0 s) ≤ s := by
    have := T.dist_le hc 0 (Nat.zero_le s) (by omega); rwa [T.start] at this
  have h3 : H.dist (P 0 s) (Q i') ≤ i' := by
    have := dist_le_fn hc hQ.1 0 i' (Nat.zero_le _) (by omega); rwa [Q0] at this
  have h5 := hc.dist_triangle (u := u) (v := P 0 s) (w := Q i')
  have h6 := fT_le (ℓ := ℓ) (s := s) jj c
  have h7 := hM.m4
  omega


lemma form_eq (p : Fin 6 → V) (c : Fin 6 → ℝ) (d : V → V → ℝ) :
    (∑ x, (fun x => ∑ k, if p k = x then c k else 0) x = ∑ k, c k) ∧
    ∑ x, ∑ y, (fun x => ∑ k, if p k = x then c k else (0:ℝ)) x *
      (fun x => ∑ k, if p k = x then c k else (0:ℝ)) y * d x y =
      ∑ k, ∑ l, c k * c l * d (p k) (p l) := by
  set ω : V → ℝ := fun x => ∑ k, if p k = x then c k else 0 with hω
  have key : ∀ g : V → ℝ, ∑ x, ω x * g x = ∑ k, c k * g (p k) := by
    intro g
    simp only [ω, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  constructor
  · have := key (fun _ => 1); simpa using this
  · calc ∑ x, ∑ y, ω x * ω y * d x y = ∑ x, ω x * ∑ y, ω y * d x y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ k, c k * ∑ y, ω y * d (p k) y := key _
      _ = ∑ k, c k * ∑ l, c l * d (p k) (p l) := by simp_rw [key]
      _ = _ := by simp [Finset.mul_sum, mul_assoc]

lemma IsTheta.perm (T : IsTheta H O u v ℓ P) (σ : Equiv.Perm (Fin 3)) :
    IsTheta H O u v (ℓ ∘ σ) (fun j => P (σ j)) :=
  ⟨T.hu, T.hv, fun j => T.pos _, fun j => T.path _, fun j => T.start _, fun j => T.stop _,
    fun j j' h => T.disj _ _ (fun e => h (σ.injective e))⟩

lemma cross_dist (hM : Marked H O m) (T : IsTheta H O u v ℓ P) (hmin : IsMinT H O ℓ)
    (h01 : ℓ 0 ≤ ℓ 1) (h12 : ℓ 1 ≤ ℓ 2) {j : Fin 3} (hj : j ≠ 0) (hl : ℓ 0 ≤ ℓ j) {c : ℕ}
    (hcj : ℓ 0 + ℓ j = 2 * c) {s t : ℕ} (hs : s ≤ 2) (ht : t ≤ 2) :
    H.dist (P 0 s) (P j (c - t)) + (s - t) + (t - s) = c := by
  have hc := hM.conn
  have h4 : 4 ≤ ℓ 0 := le_trans hM.m4 (T.len_ge hM 0)
  have lo := lemma2 hM T hmin h01 h12 hs (j := j) (b := c - t) (by omega)
  simp only [fT, hj, if_false] at lo
  have u1 := T.dist_le hc 0 (Nat.zero_le s) (by omega)
  have u2 := T.dist_le hc j (Nat.zero_le (c - t)) (by omega)
  have u3 := T.dist_le hc 0 (show s ≤ ℓ 0 by omega) le_rfl
  have u4 := T.dist_le hc j (show c - t ≤ ℓ j by omega) le_rfl
  rw [T.start] at u1 u2
  rw [T.stop] at u3 u4
  rw [dist_comm] at u1 u4
  have t1 := hc.dist_triangle (u := P 0 s) (v := u) (w := P j (c - t))
  have t2 := hc.dist_triangle (u := P 0 s) (v := v) (w := P j (c - t))
  omega

lemma mid_info (hM : Marked H O m) (T : IsTheta H O u v ℓ P) {j : Fin 3} {c r : ℕ}
    (hm : m = r + r) (hrc : r ∣ c) (h4 : 4 ≤ c) (hcl : c ≤ ℓ j) :
    H.degree (P j (c-1)) < 3 ∧ H.Adj (P j (c-1)) (P j c) ∧ H.Adj (P j (c-1)) (P j (c-2)) ∧
      P j c ≠ P j (c-2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hd
    push_neg at hd
    have hO := hM.deg _ hd
    have hdv := hM.div (P j) (c-1) ((T.path j).mono (by omega)) (by rw [T.start]; exact T.hu) hO
    have h1 : r ∣ c - 1 := Nat.dvd_trans ⟨2, by omega⟩ hdv
    have h2 : r ∣ c - (c - 1) := Nat.dvd_sub hrc h1
    rw [show c - (c-1) = 1 by omega, Nat.dvd_one] at h2
    have := hM.m4
    omega
  · have := (T.path j).1 (c-1) (by omega)
    rwa [show c - 1 + 1 = c by omega] at this
  · have := (T.path j).1 (c-2) (by omega)
    rw [show c - 2 + 1 = c - 1 by omega] at this
    exact this.symm
  · intro e; have := T.inj (by omega) (by omega) e; omega

theorem not_negType_of_min (hM : Marked H O m) (hev : Even m) (T : IsTheta H O u v ℓ P)
    (hmin : IsMinT H O ℓ) (h01 : ℓ 0 ≤ ℓ 1) (h12 : ℓ 1 ≤ ℓ 2) : ¬ NegType H := by
  intro hNT
  have hc := hM.conn
  obtain ⟨r, hr⟩ := hev
  obtain ⟨a0, ha0⟩ := T.dvd hM 0
  obtain ⟨a1, ha1⟩ := T.dvd hM 1
  obtain ⟨a2, ha2⟩ := T.dvd hM 2
  have hm4 := hM.m4
  have L0 := T.len_ge hM 0
  set c1 := r * (a0 + a1) with hc1
  set c2 := r * (a0 + a2) with hc2
  have e1 : ℓ 0 + ℓ 1 = 2 * c1 := by rw [ha0, ha1, hr, hc1]; ring
  have e2 : ℓ 0 + ℓ 2 = 2 * c2 := by rw [ha0, ha2, hr, hc2]; ring
  have dXY : ∀ s t, s ≤ 2 → t ≤ 2 → H.dist (P 0 s) (P 1 (c1 - t)) + (s - t) + (t - s) = c1 :=
    fun s t hs ht => cross_dist hM T hmin h01 h12 (by decide) h01 e1 hs ht
  have dXZ : ∀ s t, s ≤ 2 → t ≤ 2 → H.dist (P 0 s) (P 2 (c2 - t)) + (s - t) + (t - s) = c2 :=
    fun s t hs ht => cross_dist hM T hmin h01 h12 (by decide) (by omega) e2 hs ht
  obtain ⟨dY, aY0, aY2, nY⟩ := mid_info hM T (j := 1) (c := c1) hr ⟨a0 + a1, hc1⟩ (by omega) (by omega)
  obtain ⟨dZ, aZ0, aZ2, nZ⟩ := mid_info hM T (j := 2) (c := c2) hr ⟨a0 + a2, hc2⟩ (by omega) (by omega)
  -- inequality (2)
  have I2 : ∃ i, i ≤ 1 ∧ H.dist (P 1 (c1 - i)) (P 2 (c2 - i)) +
      H.dist (P 1 (c1 - (i+1))) (P 2 (c2 - (i+1))) ≥
      H.dist (P 1 (c1 - i)) (P 2 (c2 - (i+1))) + H.dist (P 1 (c1 - (i+1))) (P 2 (c2 - i)) := by
    have hYZ : ∀ a b, a ≤ 2 → b ≤ 2 → (a = 1 ∨ b = 1) → P 1 (c1 - a) ≠ P 2 (c2 - b) := by
      intro a b ha hb hab e
      rcases hab with rfl | rfl
      · exact absurd (T.interior_eq (by omega) (by omega) (by omega) e).1 (by decide)
      · exact absurd (T.interior_eq (by omega) (by omega) (by omega) e.symm).1 (by decide)
    obtain ⟨y, hy, ey⟩ := deg2_dist hc dY aY0 aY2 nY (hYZ 1 1 (by omega) (by omega) (Or.inl rfl))
    have hyZ : P 2 (c2 - 1) ≠ y := by
      rcases hy with rfl | rfl
      · exact fun e => hYZ 0 1 (by omega) (by omega) (Or.inr rfl) (by simpa using e.symm)
      · exact fun e => hYZ 2 1 (by omega) (by omega) (Or.inr rfl) e.symm
    obtain ⟨z, hz, ez⟩ := deg2_dist hc dZ aZ0 aZ2 nZ hyZ
    have f1 := adj_tri hc (q := P 2 c2) aY0
    have f2 := adj_tri hc (q := P 2 c2) aY2
    have f3 := adj_tri hc (q := P 1 c1) aZ0
    have f4 := adj_tri hc (q := P 2 (c2 - 2)) aY2
    have f5 := adj_tri hc (q := P 1 (c1 - 2)) aZ2
    have g1 : ∀ a b : V, H.dist a b = H.dist b a := fun a b => dist_comm
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · refine ⟨0, by norm_num, ?_⟩
      show H.dist (P 1 c1) (P 2 c2) + H.dist (P 1 (c1-1)) (P 2 (c2-1)) ≥
        H.dist (P 1 c1) (P 2 (c2-1)) + H.dist (P 1 (c1-1)) (P 2 c2)
      have h1 := g1 (P 1 c1) (P 2 c2); have h2 := g1 (P 1 c1) (P 2 (c2-1)); have h3 := g1 (P 1 c1) (P 2 (c2-2))
      have h4 := g1 (P 1 (c1-1)) (P 2 c2); have h5 := g1 (P 1 (c1-1)) (P 2 (c2-1)); have h6 := g1 (P 1 (c1-1)) (P 2 (c2-2))
      have h7 := g1 (P 1 (c1-2)) (P 2 c2); have h8 := g1 (P 1 (c1-2)) (P 2 (c2-1)); have h9 := g1 (P 1 (c1-2)) (P 2 (c2-2))
      omega
    · refine ⟨0, by norm_num, ?_⟩
      show H.dist (P 1 c1) (P 2 c2) + H.dist (P 1 (c1-1)) (P 2 (c2-1)) ≥
        H.dist (P 1 c1) (P 2 (c2-1)) + H.dist (P 1 (c1-1)) (P 2 c2)
      have h1 := g1 (P 1 c1) (P 2 c2); have h2 := g1 (P 1 c1) (P 2 (c2-1)); have h3 := g1 (P 1 c1) (P 2 (c2-2))
      have h4 := g1 (P 1 (c1-1)) (P 2 c2); have h5 := g1 (P 1 (c1-1)) (P 2 (c2-1)); have h6 := g1 (P 1 (c1-1)) (P 2 (c2-2))
      have h7 := g1 (P 1 (c1-2)) (P 2 c2); have h8 := g1 (P 1 (c1-2)) (P 2 (c2-1)); have h9 := g1 (P 1 (c1-2)) (P 2 (c2-2))
      omega
    · refine ⟨0, by norm_num, ?_⟩
      show H.dist (P 1 c1) (P 2 c2) + H.dist (P 1 (c1-1)) (P 2 (c2-1)) ≥
        H.dist (P 1 c1) (P 2 (c2-1)) + H.dist (P 1 (c1-1)) (P 2 c2)
      have h1 := g1 (P 1 c1) (P 2 c2); have h2 := g1 (P 1 c1) (P 2 (c2-1)); have h3 := g1 (P 1 c1) (P 2 (c2-2))
      have h4 := g1 (P 1 (c1-1)) (P 2 c2); have h5 := g1 (P 1 (c1-1)) (P 2 (c2-1)); have h6 := g1 (P 1 (c1-1)) (P 2 (c2-2))
      have h7 := g1 (P 1 (c1-2)) (P 2 c2); have h8 := g1 (P 1 (c1-2)) (P 2 (c2-1)); have h9 := g1 (P 1 (c1-2)) (P 2 (c2-2))
      omega
    · refine ⟨1, by norm_num, ?_⟩
      show H.dist (P 1 (c1-1)) (P 2 (c2-1)) + H.dist (P 1 (c1-2)) (P 2 (c2-2)) ≥
        H.dist (P 1 (c1-1)) (P 2 (c2-2)) + H.dist (P 1 (c1-2)) (P 2 (c2-1))
      have h1 := g1 (P 1 c1) (P 2 c2); have h2 := g1 (P 1 c1) (P 2 (c2-1)); have h3 := g1 (P 1 c1) (P 2 (c2-2))
      have h4 := g1 (P 1 (c1-1)) (P 2 c2); have h5 := g1 (P 1 (c1-1)) (P 2 (c2-1)); have h6 := g1 (P 1 (c1-1)) (P 2 (c2-2))
      have h7 := g1 (P 1 (c1-2)) (P 2 c2); have h8 := g1 (P 1 (c1-2)) (P 2 (c2-1)); have h9 := g1 (P 1 (c1-2)) (P 2 (c2-2))
      omega
  obtain ⟨i, hi, hI⟩ := I2
  -- the six points
  have hxy00 := dXY i i (by omega) (by omega)
  have hxy11 := dXY (i+1) (i+1) (by omega) (by omega)
  have hxy01 := dXY i (i+1) (by omega) (by omega)
  have hxy10 := dXY (i+1) i (by omega) (by omega)
  have hxz00 := dXZ i i (by omega) (by omega)
  have hxz11 := dXZ (i+1) (i+1) (by omega) (by omega)
  have hxz01 := dXZ i (i+1) (by omega) (by omega)
  have hxz10 := dXZ (i+1) i (by omega) (by omega)
  have hxx : H.dist (P 0 i) (P 0 (i+1)) ≤ 1 := by
    have := T.dist_le hc 0 (Nat.le_succ i) (by omega); simpa using this
  have hyy : H.dist (P 1 (c1 - i)) (P 1 (c1 - (i+1))) ≤ 1 := by
    have := T.dist_le hc 1 (show c1 - (i+1) ≤ c1 - i by omega) (by omega)
    rw [SimpleGraph.dist_comm]; omega
  have hzz : H.dist (P 2 (c2 - i)) (P 2 (c2 - (i+1))) ≤ 1 := by
    have := T.dist_le hc 2 (show c2 - (i+1) ≤ c2 - i by omega) (by omega)
    rw [SimpleGraph.dist_comm]; omega
  have R1 : (H.dist (P 0 i) (P 1 (c1 - i)) : ℝ) = c1 := by exact_mod_cast (by omega : H.dist (P 0 i) (P 1 (c1 - i)) = c1)
  have R2 : (H.dist (P 0 (i+1)) (P 1 (c1 - (i+1))) : ℝ) = c1 := by exact_mod_cast (by omega : H.dist (P 0 (i+1)) (P 1 (c1 - (i+1))) = c1)
  have R3 : (H.dist (P 0 i) (P 1 (c1 - (i+1))) : ℝ) + 1 = c1 := by exact_mod_cast (by omega : H.dist (P 0 i) (P 1 (c1 - (i+1))) + 1 = c1)
  have R4 : (H.dist (P 0 (i+1)) (P 1 (c1 - i)) : ℝ) + 1 = c1 := by exact_mod_cast (by omega : H.dist (P 0 (i+1)) (P 1 (c1 - i)) + 1 = c1)
  have R5 : (H.dist (P 0 i) (P 2 (c2 - i)) : ℝ) = c2 := by exact_mod_cast (by omega : H.dist (P 0 i) (P 2 (c2 - i)) = c2)
  have R6 : (H.dist (P 0 (i+1)) (P 2 (c2 - (i+1))) : ℝ) = c2 := by exact_mod_cast (by omega : H.dist (P 0 (i+1)) (P 2 (c2 - (i+1))) = c2)
  have R7 : (H.dist (P 0 i) (P 2 (c2 - (i+1))) : ℝ) + 1 = c2 := by exact_mod_cast (by omega : H.dist (P 0 i) (P 2 (c2 - (i+1))) + 1 = c2)
  have R8 : (H.dist (P 0 (i+1)) (P 2 (c2 - i)) : ℝ) + 1 = c2 := by exact_mod_cast (by omega : H.dist (P 0 (i+1)) (P 2 (c2 - i)) + 1 = c2)
  have R9 : (H.dist (P 0 i) (P 0 (i+1)) : ℝ) ≤ 1 := by exact_mod_cast hxx
  have R10 : (H.dist (P 1 (c1 - i)) (P 1 (c1 - (i+1))) : ℝ) ≤ 1 := by exact_mod_cast hyy
  have R11 : (H.dist (P 2 (c2 - i)) (P 2 (c2 - (i+1))) : ℝ) ≤ 1 := by exact_mod_cast hzz
  have R12 : (H.dist (P 1 (c1 - i)) (P 2 (c2 - i)) : ℝ) + H.dist (P 1 (c1 - (i+1))) (P 2 (c2 - (i+1))) ≥ H.dist (P 1 (c1 - i)) (P 2 (c2 - (i+1))) + H.dist (P 1 (c1 - (i+1))) (P 2 (c2 - i)) := by exact_mod_cast hI
  have kk1 : (H.dist (P 0 i) (P 1 (c1 - i)) : ℝ) = H.dist (P 1 (c1 - i)) (P 0 i) := by rw [SimpleGraph.dist_comm]
  have kk2 : (H.dist (P 0 i) (P 2 (c2 - i)) : ℝ) = H.dist (P 2 (c2 - i)) (P 0 i) := by rw [SimpleGraph.dist_comm]
  have kk3 : (H.dist (P 0 i) (P 0 (i+1)) : ℝ) = H.dist (P 0 (i+1)) (P 0 i) := by rw [SimpleGraph.dist_comm]
  have kk4 : (H.dist (P 0 i) (P 1 (c1 - (i+1))) : ℝ) = H.dist (P 1 (c1 - (i+1))) (P 0 i) := by rw [SimpleGraph.dist_comm]
  have kk5 : (H.dist (P 0 i) (P 2 (c2 - (i+1))) : ℝ) = H.dist (P 2 (c2 - (i+1))) (P 0 i) := by rw [SimpleGraph.dist_comm]
  have kk6 : (H.dist (P 1 (c1 - i)) (P 2 (c2 - i)) : ℝ) = H.dist (P 2 (c2 - i)) (P 1 (c1 - i)) := by rw [SimpleGraph.dist_comm]
  have kk7 : (H.dist (P 1 (c1 - i)) (P 0 (i+1)) : ℝ) = H.dist (P 0 (i+1)) (P 1 (c1 - i)) := by rw [SimpleGraph.dist_comm]
  have kk8 : (H.dist (P 1 (c1 - i)) (P 1 (c1 - (i+1))) : ℝ) = H.dist (P 1 (c1 - (i+1))) (P 1 (c1 - i)) := by rw [SimpleGraph.dist_comm]
  have kk9 : (H.dist (P 1 (c1 - i)) (P 2 (c2 - (i+1))) : ℝ) = H.dist (P 2 (c2 - (i+1))) (P 1 (c1 - i)) := by rw [SimpleGraph.dist_comm]
  have kk10 : (H.dist (P 2 (c2 - i)) (P 0 (i+1)) : ℝ) = H.dist (P 0 (i+1)) (P 2 (c2 - i)) := by rw [SimpleGraph.dist_comm]
  have kk11 : (H.dist (P 2 (c2 - i)) (P 1 (c1 - (i+1))) : ℝ) = H.dist (P 1 (c1 - (i+1))) (P 2 (c2 - i)) := by rw [SimpleGraph.dist_comm]
  have kk12 : (H.dist (P 2 (c2 - i)) (P 2 (c2 - (i+1))) : ℝ) = H.dist (P 2 (c2 - (i+1))) (P 2 (c2 - i)) := by rw [SimpleGraph.dist_comm]
  have kk13 : (H.dist (P 0 (i+1)) (P 1 (c1 - (i+1))) : ℝ) = H.dist (P 1 (c1 - (i+1))) (P 0 (i+1)) := by rw [SimpleGraph.dist_comm]
  have kk14 : (H.dist (P 0 (i+1)) (P 2 (c2 - (i+1))) : ℝ) = H.dist (P 2 (c2 - (i+1))) (P 0 (i+1)) := by rw [SimpleGraph.dist_comm]
  have kk15 : (H.dist (P 1 (c1 - (i+1))) (P 2 (c2 - (i+1))) : ℝ) = H.dist (P 2 (c2 - (i+1))) (P 1 (c1 - (i+1))) := by rw [SimpleGraph.dist_comm]
  let p : Fin 6 → V := ![(P 0 i), (P 1 (c1 - i)), (P 2 (c2 - i)), (P 0 (i+1)), (P 1 (c1 - (i+1))), (P 2 (c2 - (i+1)))]
  let cc : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]
  obtain ⟨hs, hf⟩ := form_eq p cc (fun a b => (H.dist a b : ℝ))
  have hsum : ∑ k, cc k = 0 := by simp [cc, Fin.sum_univ_succ]
  have hle := hNT _ (hs.trans hsum)
  rw [hf] at hle
  simp [p, cc, Fin.sum_univ_succ] at hle
  linarith [kk1, kk2, kk3, kk4, kk5, kk6, kk7, kk8, kk9, kk10, kk11, kk12, kk13, kk14, kk15]

theorem not_negType (hM : Marked H O m) (hev : Even m)
    (hT : ∃ u v ℓ P, IsTheta H O u v ℓ P) : ¬ NegType H := by
  classical
  have hex : ∃ n, ∃ u v ℓ P, IsTheta H O u v ℓ P ∧ ∑ j, ℓ j = n := by
    obtain ⟨u, v, ℓ, P, T⟩ := hT; exact ⟨_, u, v, ℓ, P, T, rfl⟩
  obtain ⟨u, v, ℓ, P, T, hn⟩ := Nat.find_spec hex
  have hmin : IsMinT H O ℓ := by
    intro u' v' ℓ' P' T'
    rw [hn]; exact Nat.find_min' hex ⟨u', v', ℓ', P', T', rfl⟩
  have hmono := Tuple.monotone_sort ℓ
  have T2 := T.perm (Tuple.sort ℓ)
  have hmin2 : IsMinT H O (ℓ ∘ Tuple.sort ℓ) := by
    intro u' v' ℓ' P' T'
    rw [show ∑ j, (ℓ ∘ Tuple.sort ℓ) j = ∑ j, ℓ j from Equiv.sum_comp (Tuple.sort ℓ) ℓ]
    exact hmin u' v' ℓ' P' T'
  exact not_negType_of_min hM hev T2 hmin2 (hmono (by decide)) (hmono (by decide))

end SubdivNT

namespace SubdivNT

/-- Generic: a path entering a forced chain of degree-2 vertices follows it. -/
lemma run {V : Type*} {H : SimpleGraph V} {Ω : Set V} (d : ℕ → V)
    (hdin : ∀ t, 1 ≤ t → t ≤ 3 → d t ∉ Ω)
    (hnb : ∀ t, 1 ≤ t → t ≤ 3 → ∀ w, H.Adj (d t) w → w = d (t-1) ∨ w = d (t+1))
    {f : ℕ → V} {L : ℕ} (hf : IsPathFn H f L) (h0 : f 0 = d 0) (h1 : f 1 = d 1) (hL1 : 1 ≤ L)
    (hfL : f L ∈ Ω) : ∀ t, t ≤ 4 → ∀ s, s ≤ t → s ≤ L ∧ f s = d s := by
  intro t ht
  induction t with
  | zero => intro s hs; have : s = 0 := by omega
            subst this; exact ⟨Nat.zero_le _, h0⟩
  | succ t ih =>
    intro s hs
    rcases (show s ≤ t ∨ s = t + 1 by omega) with h | h
    · exact ih (by omega) s h
    subst h
    rcases Nat.eq_zero_or_pos t with z | z
    · subst z; exact ⟨hL1, h1⟩
    obtain ⟨htL, hft⟩ := ih (by omega) t le_rfl
    obtain ⟨-, hfp⟩ := ih (by omega) (t-1) (by omega)
    have htL' : t < L := by
      rcases Nat.lt_or_ge t L with h | h
      · exact h
      · exfalso; have : t = L := by omega
        subst this; rw [hft] at hfL; exact hdin t z (by omega) hfL
    refine ⟨htL', ?_⟩
    have hadj := hf.1 t htL'
    rw [hft] at hadj
    rcases hnb t z (by omega) _ hadj with e | e
    · exact absurd (hf.2 (t+1) (t-1) (by omega) (by omega) (e.trans hfp.symm)) (by omega)
    · exact e

end SubdivNT

namespace Sub3
open SubdivNT

variable {W : Type*} [Fintype W] [DecidableEq W] [LinearOrder W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Subdivision vertices: edge `a < b` and position `i` (distance `i+1` from `a`). -/
abbrev E := {e : W × W × Fin 3 // e.1 < e.2.1 ∧ G.Adj e.1 e.2.1}

abbrev SV := W ⊕ E G

def rel : SV G → SV G → Prop
  | .inl x, .inr e => (x = e.1.1 ∧ e.1.2.2 = 0) ∨ (x = e.1.2.1 ∧ e.1.2.2 = 2)
  | .inr e, .inr e' => e.1.1 = e'.1.1 ∧ e.1.2.1 = e'.1.2.1 ∧ e.1.2.2.val + 1 = e'.1.2.2.val
  | _, _ => False

/-- The 3-subdivision of `G`: every edge becomes a path of length 4. -/
def sub3 : SimpleGraph (SV G) := SimpleGraph.fromRel (rel G)

variable {G}

/-- The chain of an edge `a < b`: positions 0..4 from `a` to `b`. -/
def chain (a b : W) (h : a < b ∧ G.Adj a b) : ℕ → SV G
  | 0 => .inl a
  | 1 => .inr ⟨(a, b, 0), h⟩
  | 2 => .inr ⟨(a, b, 1), h⟩
  | 3 => .inr ⟨(a, b, 2), h⟩
  | _ => .inl b

lemma chain_adj (a b : W) (h : a < b ∧ G.Adj a b) (t : ℕ) (ht : t ≤ 3) :
    (sub3 G).Adj (chain a b h t) (chain a b h (t+1)) := by
  have hab : a ≠ b := ne_of_lt h.1
  interval_cases t <;> simp [sub3, chain, rel, hab]

lemma inr_eq_chain (e : E G) : Sum.inr e = chain e.1.1 e.1.2.1 e.2 (e.1.2.2.val + 1) := by
  obtain ⟨⟨a, b, i⟩, h⟩ := e
  fin_cases i <;> rfl

lemma chain_nbr (a b : W) (h : a < b ∧ G.Adj a b) (t : ℕ) (h1 : 1 ≤ t) (h3 : t ≤ 3)
    (w : SV G) (hw : (sub3 G).Adj (chain a b h t) w) :
    w = chain a b h (t-1) ∨ w = chain a b h (t+1) := by
  have hab : a ≠ b := ne_of_lt h.1
  rcases w with x | ⟨⟨a', b', i'⟩, h'⟩
  · interval_cases t <;> simp_all [sub3, chain, rel, eq_comm]
  · interval_cases t <;> fin_cases i' <;> simp_all [sub3, chain, rel] <;> omega

lemma chain_inr (a b : W) (h : a < b ∧ G.Adj a b) (t : ℕ) (h1 : 1 ≤ t) (h3 : t ≤ 3) :
    chain a b h t ∉ Set.range (Sum.inl : W → SV G) := by
  interval_cases t <;> simp [chain]

noncomputable instance : DecidableRel (sub3 G).Adj := Classical.decRel _

lemma deg_inr (e : E G) : (sub3 G).degree (Sum.inr e) < 3 := by
  rw [inr_eq_chain e]
  set t := e.1.2.2.val + 1
  have h1 : 1 ≤ t := by omega
  have h3 : t ≤ 3 := by have := e.1.2.2.isLt; omega
  rw [← card_neighborFinset_eq_degree]
  have hs : (sub3 G).neighborFinset (chain e.1.1 e.1.2.1 e.2 t) ⊆
      {chain e.1.1 e.1.2.1 e.2 (t-1), chain e.1.1 e.1.2.1 e.2 (t+1)} := by
    intro w hw
    rw [mem_neighborFinset] at hw
    rcases chain_nbr _ _ _ t h1 h3 w hw with h | h <;> simp [h]
  have := Finset.card_le_card hs
  have h2 := Finset.card_le_two (a := chain e.1.1 e.1.2.1 e.2 (t-1)) (b := chain e.1.1 e.1.2.1 e.2 (t+1))
  omega

lemma marked (hconn : (sub3 G).Connected) :
    Marked (sub3 G) (Set.range (Sum.inl : W → SV G)) 4 := by
  refine ⟨hconn, le_rfl, ?_, ?_⟩
  · intro x hx
    rcases x with x | e
    · exact ⟨x, rfl⟩
    · have := deg_inr e; omega
  · intro f L
    induction L using Nat.strong_induction_on generalizing f with
    | _ L IH =>
    intro hf h0 hL
    rcases Nat.eq_zero_or_pos L with z | z
    · subst z; exact dvd_zero 4
    obtain ⟨x, hx⟩ := h0
    have hadj := hf.1 0 z
    rw [← hx] at hadj
    -- f 1 is a subdivision vertex next to x
    rcases hf1 : f 1 with y | e
    · rw [hf1] at hadj; simp [sub3, rel] at hadj
    rw [hf1] at hadj
    obtain ⟨⟨a, b, i⟩, he⟩ := e
    have key : ∃ d : ℕ → SV G, (∀ t, 1 ≤ t → t ≤ 3 → d t ∉ Set.range Sum.inl) ∧
        (∀ t, 1 ≤ t → t ≤ 3 → ∀ w, (sub3 G).Adj (d t) w → w = d (t-1) ∨ w = d (t+1)) ∧
        f 0 = d 0 ∧ f 1 = d 1 ∧ d 4 ∈ Set.range Sum.inl := by
      have hab : a ≠ b := ne_of_lt he.1
      simp only [sub3, SimpleGraph.fromRel_adj, rel] at hadj
      rcases hadj with ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hfalse⟩
      · refine ⟨chain x b he, fun t h1 h3 => chain_inr _ _ _ t h1 h3,
          fun t h1 h3 w hw => chain_nbr _ _ _ t h1 h3 w hw, hx.symm, hf1, ⟨b, rfl⟩⟩
      · refine ⟨fun t => chain a x he (4 - t), fun t h1 h3 => chain_inr _ _ _ (4-t) (by omega) (by omega),
          fun t h1 h3 w hw => ?_, by simp [chain, hx], by rw [hf1]; rfl, ⟨a, rfl⟩⟩
        rcases chain_nbr _ _ _ (4-t) (by omega) (by omega) w hw with e | e
        · right; rw [e]; congr 1
        · left; rw [e]; congr 1; omega
      · exact absurd hfalse (by simp)
    obtain ⟨d, hdin, hnb, e0, e1, hd4⟩ := key
    have R := run d hdin hnb hf e0 e1 z hL
    obtain ⟨h4L, hf4⟩ := R 4 le_rfl 4 le_rfl
    have hg : IsPathFn (sub3 G) (fun r => f (4 + r)) (L - 4) := hf.shift 4 L h4L le_rfl
    have := IH (L - 4) (by omega) _ hg (by simpa [hf4] using hd4) (by simpa [show 4 + (L-4) = L by omega] using hL)
    omega


lemma adj_reach {x y : W} (h : G.Adj x y) : (sub3 G).Reachable (.inl x) (.inl y) := by
  rcases lt_or_gt_of_ne h.ne with hl | hl
  · have hh : x < y ∧ G.Adj x y := ⟨hl, h⟩
    have r1 := (chain_adj x y hh 0 (by omega)).reachable
    have r2 := (chain_adj x y hh 1 (by omega)).reachable
    have r3 := (chain_adj x y hh 2 (by omega)).reachable
    have r4 := (chain_adj x y hh 3 (by omega)).reachable
    exact r1.trans (r2.trans (r3.trans r4))
  · have hh : y < x ∧ G.Adj y x := ⟨hl, h.symm⟩
    have r1 := (chain_adj y x hh 0 (by omega)).reachable
    have r2 := (chain_adj y x hh 1 (by omega)).reachable
    have r3 := (chain_adj y x hh 2 (by omega)).reachable
    have r4 := (chain_adj y x hh 3 (by omega)).reachable
    exact (r1.trans (r2.trans (r3.trans r4))).symm

lemma conn (hG : G.Connected) : (sub3 G).Connected := by
  have hR : ∀ x y : W, (sub3 G).Reachable (.inl x) (.inl y) := by
    intro x y
    obtain ⟨p⟩ := hG.preconnected x y
    induction p with
    | nil => rfl
    | cons h _ ih => exact (adj_reach h).trans ih
  have hI : ∀ w : SV G, ∃ x, (sub3 G).Reachable (.inl x) w := by
    intro w
    rcases w with x | e
    · exact ⟨x, Reachable.refl _⟩
    · refine ⟨e.1.1, ?_⟩
      rw [inr_eq_chain e]
      have hh := e.2
      have r1 := (chain_adj _ _ hh 0 (by omega)).reachable
      have r2 := (chain_adj _ _ hh 1 (by omega)).reachable
      have r3 := (chain_adj _ _ hh 2 (by omega)).reachable
      obtain ⟨⟨a, b, i⟩, h⟩ := e
      fin_cases i
      · exact r1
      · exact r1.trans r2
      · exact r1.trans (r2.trans r3)
  obtain ⟨x0⟩ := hG.nonempty
  haveI : Nonempty (SV G) := ⟨.inl x0⟩
  refine ⟨fun w w' => ?_⟩
  obtain ⟨x, hx⟩ := hI w
  obtain ⟨y, hy⟩ := hI w'
  exact hx.symm.trans ((hR x y).trans hy)

/-- Segment of the edge `x y` at step `r` (0 at `x`, 4 at `y`). -/
def seg (x y : W) (r : ℕ) : SV G :=
  if r = 0 then .inl x else
  if h : x < y ∧ G.Adj x y then chain x y h r
  else if h' : y < x ∧ G.Adj y x then chain y x h' (4 - r) else .inl x

lemma seg_lt {x y : W} (hl : x < y) (h : G.Adj x y) (r : ℕ) :
    seg x y r = chain x y ⟨hl, h⟩ r := by
  by_cases h0 : r = 0
  · subst h0; simp [seg, chain]
  · unfold seg; rw [if_neg h0, dif_pos ⟨hl, h⟩]

lemma seg_gt {x y : W} (hl : y < x) (h : G.Adj x y) (r : ℕ) (hr : r ≤ 4) :
    seg x y r = chain y x ⟨hl, h.symm⟩ (4 - r) := by
  by_cases h0 : r = 0
  · subst h0; simp [seg]; rfl
  · unfold seg
    rw [if_neg h0, dif_neg (fun h1 => absurd hl (not_lt.mpr h1.1.le)), dif_pos ⟨hl, h.symm⟩]

lemma seg_zero (x y : W) : seg (G := G) x y 0 = .inl x := by simp [seg]

lemma seg_four {x y : W} (h : G.Adj x y) : seg (G := G) x y 4 = .inl y := by
  rcases lt_or_gt_of_ne h.ne with hl | hl
  · rw [seg_lt hl h]; rfl
  · rw [seg_gt hl h 4 le_rfl]; rfl

lemma seg_adj {x y : W} (h : G.Adj x y) (r : ℕ) (hr : r ≤ 3) :
    (sub3 G).Adj (seg x y r) (seg x y (r+1)) := by
  rcases lt_or_gt_of_ne h.ne with hl | hl
  · rw [seg_lt hl h, seg_lt hl h]; exact chain_adj _ _ _ r hr
  · rw [seg_gt hl h r (by omega), seg_gt hl h (r+1) (by omega)]
    have := chain_adj y x ⟨hl, h.symm⟩ (3 - r) (by omega)
    rw [show 3 - r + 1 = 4 - r by omega, show 3 - r = 4 - (r+1) by omega] at this
    exact this.symm

lemma seg_inr {x y : W} (h : G.Adj x y) (r : ℕ) (h1 : 1 ≤ r) (h3 : r ≤ 3) (z : W) :
    seg (G := G) x y r ≠ .inl z := by
  rcases lt_or_gt_of_ne h.ne with hl | hl
  · rw [seg_lt hl h]; interval_cases r <;> simp [chain]
  · rw [seg_gt hl h r (by omega)]; interval_cases r <;> simp [chain]

lemma seg_eq {x y x' y' : W} (h : G.Adj x y) (h' : G.Adj x' y') {r r' : ℕ} (h1 : 1 ≤ r)
    (h3 : r ≤ 3) (h1' : 1 ≤ r') (h3' : r' ≤ 3) (e : seg (G := G) x y r = seg x' y' r') :
    (x = x' ∧ y = y' ∧ r = r') ∨ (x = y' ∧ y = x' ∧ r + r' = 4) := by
  rcases lt_or_gt_of_ne h.ne with hl | hl <;> rcases lt_or_gt_of_ne h'.ne with hl' | hl'
  · rw [seg_lt hl h, seg_lt hl' h'] at e
    interval_cases r <;> interval_cases r' <;> simp_all [chain]
  · rw [seg_lt hl h, seg_gt hl' h' r' (by omega)] at e
    interval_cases r <;> interval_cases r' <;> simp_all [chain]
  · rw [seg_gt hl h r (by omega), seg_lt hl' h'] at e
    interval_cases r <;> interval_cases r' <;> simp_all [chain]
  · rw [seg_gt hl h r (by omega), seg_gt hl' h' r' (by omega)] at e
    interval_cases r <;> interval_cases r' <;> simp_all [chain]


/-- Lift of a path of `G` to the 3-subdivision. -/
def lift (g : ℕ → W) (t : ℕ) : SV G := seg (g (t/4)) (g (t/4 + 1)) (t % 4)

lemma lift_path {g : ℕ → W} {ℓ : ℕ} (hg : IsPathFn G g ℓ) :
    IsPathFn (sub3 G) (lift (G := G) g) (4 * ℓ) := by
  refine ⟨fun t ht => ?_, fun t1 t2 h1 h2 e => ?_⟩
  · have hq : t / 4 < ℓ := by omega
    have hadj := hg.1 (t/4) hq
    by_cases hr : t % 4 ≤ 2
    · have e1 : (t+1)/4 = t/4 := by omega
      have e2 : (t+1) % 4 = t % 4 + 1 := by omega
      simp only [lift, e1, e2]
      exact seg_adj hadj _ (by omega)
    · have e1 : (t+1)/4 = t/4 + 1 := by omega
      have e2 : (t+1) % 4 = 0 := by omega
      simp only [lift, e1, e2, seg_zero]
      rw [← seg_four hadj]
      have := seg_adj hadj (t % 4) (by omega)
      rwa [show t % 4 + 1 = 4 by omega] at this
  · simp only [lift] at e
    by_cases r1 : t1 % 4 = 0 <;> by_cases r2 : t2 % 4 = 0
    · rw [r1, r2, seg_zero, seg_zero] at e
      have := hg.2 _ _ (by omega) (by omega) (Sum.inl_injective e)
      omega
    · rw [r1, seg_zero] at e
      exact absurd e.symm (seg_inr (hg.1 _ (by omega)) _ (by omega) (by omega) _)
    · rw [r2, seg_zero] at e
      exact absurd e (seg_inr (hg.1 _ (by omega)) _ (by omega) (by omega) _)
    · rcases seg_eq (hg.1 (t1/4) (by omega)) (hg.1 (t2/4) (by omega)) (by omega) (by omega)
        (by omega) (by omega) e with h | h
      · have := hg.2 _ _ (by omega) (by omega) h.1
        omega
      · have a := hg.2 _ _ (by omega) (by omega) h.1
        have b := hg.2 _ _ (by omega) (by omega) h.2.1
        omega

lemma lift_theta {u v : W} {ℓ : Fin 3 → ℕ} {P : Fin 3 → ℕ → W}
    (T : IsTheta G Set.univ u v ℓ P) (h11 : ∀ j j', j ≠ j' → ¬ (ℓ j = 1 ∧ ℓ j' = 1)) :
    IsTheta (sub3 G) (Set.range Sum.inl) (Sum.inl u) (Sum.inl v) (fun j => 4 * ℓ j)
      (fun j => lift (P j)) := by
  refine ⟨⟨u, rfl⟩, ⟨v, rfl⟩, fun j => by have := T.pos j; omega,
    fun j => lift_path (T.path j), fun j => ?_, fun j => ?_, ?_⟩
  · simp [lift, seg_zero, T.start]
  · simp only [lift]
    rw [show 4 * ℓ j / 4 = ℓ j by omega, show 4 * ℓ j % 4 = 0 by omega, seg_zero, T.stop]
  · intro j j' hjj t1 t2 h1 h1' h2 h2' e
    simp only [lift] at e
    by_cases r1 : t1 % 4 = 0 <;> by_cases r2 : t2 % 4 = 0
    · rw [r1, r2, seg_zero, seg_zero] at e
      exact T.disj j j' hjj (t1/4) (t2/4) (by omega) (by omega) (by omega) (by omega)
        (Sum.inl_injective e)
    · rw [r1, seg_zero] at e
      exact seg_inr ((T.path j').1 _ (by omega)) _ (by omega) (by omega) _ e.symm
    · rw [r2, seg_zero] at e
      exact seg_inr ((T.path j).1 _ (by omega)) _ (by omega) (by omega) _ e
    · rcases seg_eq ((T.path j).1 (t1/4) (by omega)) ((T.path j').1 (t2/4) (by omega))
        (by omega) (by omega) (by omega) (by omega) e with h | h
      · rcases T.eq_cases (by omega) (by omega) h.1 with c | c | c
        · exact hjj c.1
        · rcases T.eq_cases (by omega) (by omega) h.2.1 with d | d | d
          · exact hjj d.1
          · omega
          · exact h11 j j' hjj ⟨by omega, by omega⟩
        · omega
      · rcases T.eq_cases (by omega) (by omega) h.1 with c | c | c
        · exact hjj c.1
        · omega
        · omega

/-- Main theorem for the 3-subdivision: a theta in `G` (no two of its paths single edges)
forces the 3-subdivision to fail negative type. -/
theorem not_negType_of_theta (hG : G.Connected) {u v : W} {ℓ : Fin 3 → ℕ} {P : Fin 3 → ℕ → W}
    (T : IsTheta G Set.univ u v ℓ P) (h11 : ∀ j j', j ≠ j' → ¬ (ℓ j = 1 ∧ ℓ j' = 1)) :
    ¬ NegType (sub3 G) :=
  not_negType (marked (conn hG)) ⟨2, rfl⟩ ⟨_, _, _, _, lift_theta T h11⟩

end Sub3

namespace MinorT
open SubdivNT

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}

def WalkIn (G : SimpleGraph W) (S : Set W) (f : ℕ → W) (L : ℕ) : Prop :=
  (∀ i < L, G.Adj (f i) (f (i+1))) ∧ ∀ i ≤ L, f i ∈ S

/-- A shortest walk inside `S` from `a` to a target set is a path meeting the target only at its end. -/
lemma exists_min_walk (S : Set W) (Tg : W → Prop) (a : W)
    (h : ∃ L f, f 0 = a ∧ Tg (f L) ∧ WalkIn G S f L) :
    ∃ L f, f 0 = a ∧ Tg (f L) ∧ WalkIn G S f L ∧ IsPathFn G f L ∧ ∀ i < L, ¬ Tg (f i) := by
  classical
  obtain ⟨f, f0, fT, fW⟩ := Nat.find_spec h
  set n := Nat.find h
  refine ⟨n, f, f0, fT, fW, ⟨fW.1, ?_⟩, ?_⟩
  · intro i j hi hj e
    by_contra hne
    wlog hij : i < j generalizing i j
    · exact this j i hj hi e.symm (Ne.symm hne) (by omega)
    set g : ℕ → W := fun t => if t ≤ i then f t else f (t + (j - i)) with hg
    have hlt : n - (j - i) < n := by omega
    apply Nat.find_min h hlt
    refine ⟨g, by simp [hg, f0], ?_, ?_, ?_⟩
    · by_cases hc : n - (j - i) ≤ i
      · have : j = n := by omega
        simp only [hg, hc, if_true]
        rw [show n - (j - i) = i by omega, e, this]; exact fT
      · simp only [hg, hc, if_false]
        rw [show n - (j - i) + (j - i) = n by omega]; exact fT
    · intro t ht
      by_cases h1 : t + 1 ≤ i
      · simp only [hg, h1, show t ≤ i by omega, if_true]; exact fW.1 t (by omega)
      · by_cases h2 : t ≤ i
        · have : t = i := by omega
          subst this
          simp only [hg, le_refl, if_true, h1, if_false]
          rw [e, show t + 1 + (j - t) = j + 1 by omega]; exact fW.1 j (by omega)
        · simp only [hg, h1, h2, if_false]
          rw [show t + 1 + (j - i) = t + (j - i) + 1 by omega]; exact fW.1 _ (by omega)
    · intro t ht
      by_cases h1 : t ≤ i
      · simp only [hg, h1, if_true]; exact fW.2 t (by omega)
      · simp only [hg, h1, if_false]; exact fW.2 _ (by omega)
  · intro i hi hTi
    apply Nat.find_min h hi
    exact ⟨f, f0, hTi, fun t ht => fW.1 t (by omega), fun t ht => fW.2 t (by omega)⟩

lemma conn_walk {S : Set W} (hS : (G.induce S).Connected) {a b : W} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ L f, f 0 = a ∧ f L = b ∧ WalkIn G S f L := by
  obtain ⟨p⟩ := hS.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨p.length, fun i => (p.getVert i).1, by simp, by simp [Walk.getVert_length], ?_, ?_⟩
  · intro i hi
    have := p.adj_getVert_succ hi
    simpa using this
  · intro i _; exact (p.getVert i).2

/-- Tripod: three vertices of a connected set are joined to a common vertex by paths in the set
that share only that vertex. -/
lemma tripod {S : Set W} (hS : (G.induce S).Connected) (p : Fin 3 → W) (hp : ∀ j, p j ∈ S) :
    ∃ w, ∃ len : Fin 3 → ℕ, ∃ Q : Fin 3 → ℕ → W, (∀ j, IsPathFn G (Q j) (len j)) ∧
      (∀ j, Q j 0 = w) ∧ (∀ j, Q j (len j) = p j) ∧ (∀ j i, i ≤ len j → Q j i ∈ S) ∧
      (∀ j j', j ≠ j' → ∀ a b, a ≤ len j → b ≤ len j' → Q j a = Q j' b → a = 0 ∧ b = 0) := by
  classical
  obtain ⟨n, R, R0, Rn, RW, RP, -⟩ := exists_min_walk (G := G) S (· = p 1) (p 0)
    (conn_walk hS (hp 0) (hp 1))
  obtain ⟨z, Z, Z0, Zt, ZW, ZP, Zav⟩ := exists_min_walk (G := G) S
    (fun x => ∃ c, c ≤ n ∧ R c = x) (p 2)
    (by obtain ⟨L, f, f0, fL, fW⟩ := conn_walk hS (hp 2) (hp 0)
        exact ⟨L, f, f0, ⟨0, Nat.zero_le _, by rw [R0, fL]⟩, fW⟩)
  obtain ⟨c, hc, hRc⟩ := Zt
  refine ⟨R c, ![c, n - c, z], ![fun t => R (c - t), fun t => R (c + t), fun t => Z (z - t)],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j
    · simpa using (RP.mono hc).rev
    · simpa using RP.shift c n hc le_rfl
    · simpa using ZP.rev
  · intro j; fin_cases j <;> simp [hRc]
  · intro j; fin_cases j
    · simp [R0]
    · simp [show c + (n - c) = n by omega, Rn]
    · simp [Z0]
  · intro j i hi; fin_cases j
    · simpa using RW.2 _ (by omega)
    · simp at hi; simpa using RW.2 _ (by omega)
    · simpa using ZW.2 _ (by omega)
  · have k01 : ∀ a b, a ≤ c → b ≤ n - c → R (c - a) = R (c + b) → a = 0 ∧ b = 0 := by
      intro a b ha hb e; have := RP.2 _ _ (by omega) (by omega) e; omega
    have k02 : ∀ a b, a ≤ c → b ≤ z → R (c - a) = Z (z - b) → a = 0 ∧ b = 0 := by
      intro a b ha hb e
      by_cases hb0 : b = 0
      · subst hb0; rw [Nat.sub_zero, ← hRc] at e; have := RP.2 _ _ (by omega) hc e; omega
      · exact absurd ⟨c - a, by omega, e⟩ (Zav (z - b) (by omega))
    have k12 : ∀ a b, a ≤ n - c → b ≤ z → R (c + a) = Z (z - b) → a = 0 ∧ b = 0 := by
      intro a b ha hb e
      by_cases hb0 : b = 0
      · subst hb0; rw [Nat.sub_zero, ← hRc] at e; have := RP.2 _ _ (by omega) hc e; omega
      · exact absurd ⟨c + a, by omega, e⟩ (Zav (z - b) (by omega))
    intro j j' hjj a b ha hb e
    fin_cases j <;> fin_cases j' <;> simp at hjj ha hb e
    · exact k01 a b ha hb e
    · exact k02 a b ha hb e
    · exact (k01 b a hb ha e.symm).symm
    · exact k12 a b ha hb e
    · exact (k02 b a hb ha e.symm).symm
    · exact (k12 b a hb ha e.symm).symm


def join (f : ℕ → W) (a : ℕ) (g : ℕ → W) : ℕ → W := fun t => if t ≤ a then f t else g (t - a - 1)

lemma join_path {f g : ℕ → W} {a b : ℕ} (hf : IsPathFn G f a) (hg : IsPathFn G g b)
    (hadj : G.Adj (f a) (g 0)) (hd : ∀ i ≤ a, ∀ j ≤ b, f i ≠ g j) :
    IsPathFn G (join f a g) (a + 1 + b) := by
  refine ⟨fun t ht => ?_, fun t1 t2 h1 h2 e => ?_⟩
  · rcases (show t < a ∨ t = a ∨ a < t by omega) with h | h | h
    · simp only [join, show t ≤ a by omega, show t + 1 ≤ a by omega, if_true]
      exact hf.1 t h
    · subst h; simp only [join, le_refl, if_true, show ¬ t + 1 ≤ t by omega, if_false]
      rw [show t + 1 - t - 1 = 0 by omega]; exact hadj
    · simp only [join, show ¬ t ≤ a by omega, show ¬ t + 1 ≤ a by omega, if_false]
      rw [show t + 1 - a - 1 = t - a - 1 + 1 by omega]; exact hg.1 _ (by omega)
  · simp only [join] at e
    split_ifs at e with g1 g2 g2
    · exact hf.2 _ _ g1 g2 e
    · exact absurd e (hd _ g1 _ (by omega))
    · exact absurd e.symm (hd _ g2 _ (by omega))
    · have := hg.2 _ _ (by omega) (by omega) e; omega

lemma join_loc {f g : ℕ → W} {a : ℕ} (t : ℕ) :
    (t ≤ a ∧ join f a g t = f t) ∨ (a < t ∧ join f a g t = g (t - a - 1)) := by
  by_cases h : t ≤ a
  · left; exact ⟨h, by simp [join, h]⟩
  · right; exact ⟨by omega, by simp [join, h]⟩

/-- `G` has a `K_{2,3}` minor: disjoint connected branch sets `B 0, B 1` and `C 0, C 1, C 2`
with an edge between every `B i` and every `C j`. -/
def HasK23Minor (G : SimpleGraph W) : Prop :=
  ∃ (B : Fin 2 → Set W) (C : Fin 3 → Set W), (∀ i, (G.induce (B i)).Connected) ∧
    (∀ j, (G.induce (C j)).Connected) ∧ Disjoint (B 0) (B 1) ∧ (∀ i j, Disjoint (B i) (C j)) ∧
    (∀ j j', j ≠ j' → Disjoint (C j) (C j')) ∧ (∀ i j, ∃ x ∈ B i, ∃ y ∈ C j, G.Adj x y)

lemma theta_of_minor (h : HasK23Minor G) :
    ∃ u v ℓ P, IsTheta G Set.univ u v ℓ P ∧ ∀ j, 2 ≤ ℓ j := by
  classical
  obtain ⟨B, C, cB, cC, dBB, dBC, dCC, hE⟩ := h
  choose x hx y hy hxy using hE
  obtain ⟨w0, α, Q1, Q1p, Q1s, Q1e, Q1m, Q1d⟩ := tripod (cB 0) (fun j => x 0 j) (fun j => hx 0 j)
  obtain ⟨w1, β, Q2, Q2p, Q2s, Q2e, Q2m, Q2d⟩ := tripod (cB 1) (fun j => x 1 j) (fun j => hx 1 j)
  have hCp : ∀ j, ∃ L f, f 0 = y 0 j ∧ f L = y 1 j ∧ WalkIn G (C j) f L ∧ IsPathFn G f L := by
    intro j
    obtain ⟨L, f, f0, fL, fW, fP, -⟩ := exists_min_walk (G := G) (C j) (· = y 1 j) (y 0 j)
      (conn_walk (cC j) (hy 0 j) (hy 1 j))
    exact ⟨L, f, f0, fL, fW, fP⟩
  choose lam Cp Cp0 CpL CpW CpP using hCp
  have dis : ∀ {s t : Set W} {z : W}, Disjoint s t → z ∈ s → z ∈ t → False :=
    fun hd h1 h2 => Set.disjoint_left.mp hd h1 h2
  set R : Fin 3 → ℕ → W := fun j t => Q2 j (β j - t)
  have Rp : ∀ j, IsPathFn G (R j) (β j) := fun j => (Q2p j).rev
  set I : Fin 3 → ℕ → W := fun j => join (Cp j) (lam j) (R j)
  have Ip : ∀ j, IsPathFn G (I j) (lam j + 1 + β j) := by
    intro j
    refine join_path (CpP j) (Rp j) ?_ ?_
    · rw [CpL j]; simp only [R, Nat.sub_zero, Q2e]; exact (hxy 1 j).symm
    · intro i hi k hk e
      exact dis (dBC 1 j) (by rw [e]; exact Q2m j _ (by omega)) ((CpW j).2 i hi)
  have Imem : ∀ j t, t ≤ lam j + 1 + β j → I j t ∈ C j ∪ B 1 := by
    intro j t ht
    rcases join_loc (f := Cp j) (g := R j) (a := lam j) t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [show I j t = _ from h2]; exact (CpW j).2 t h1
    · right; rw [show I j t = _ from h2]; exact Q2m j _ (by omega)
  set P : Fin 3 → ℕ → W := fun j => join (Q1 j) (α j) (I j)
  set ℓ : Fin 3 → ℕ := fun j => α j + 1 + (lam j + 1 + β j) with hℓdef
  have hℓ : ∀ j, ℓ j = α j + 1 + (lam j + 1 + β j) := fun j => rfl
  have Pp : ∀ j, IsPathFn G (P j) (ℓ j) := by
    intro j
    refine join_path (Q1p j) (Ip j) ?_ ?_
    · rw [Q1e j]; simp only [I, join, Nat.zero_le, if_true, Cp0]; exact hxy 0 j
    · intro i hi k hk e
      rcases Imem j k hk with hm | hm
      · exact dis (dBC 0 j) (Q1m j i hi) (e ▸ hm)
      · exact dis dBB (Q1m j i hi) (e ▸ hm)
  -- locations along P j
  have loc : ∀ j t, t ≤ ℓ j → (t ≤ α j ∧ P j t = Q1 j t) ∨
      (α j < t ∧ P j t ∈ C j) ∨ (α j + 1 + lam j < t ∧ P j t = Q2 j (ℓ j - t)) := by
    intro j t ht
    rcases join_loc (f := Q1 j) (g := I j) (a := α j) t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · rcases join_loc (f := Cp j) (g := R j) (a := lam j) (t - α j - 1) with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · right; left
        refine ⟨h1, ?_⟩
        rw [show P j t = _ from h2, show I j (t - α j - 1) = _ from g2]
        exact (CpW j).2 _ g1
      · right; right
        refine ⟨by omega, ?_⟩
        rw [show P j t = _ from h2, show I j (t - α j - 1) = _ from g2]
        simp only [R, ℓ]; congr 1; omega
  refine ⟨w0, w1, ℓ, P, ⟨Set.mem_univ _, Set.mem_univ _, fun j => by simp [ℓ]; omega, Pp,
    fun j => ?_, fun j => ?_, ?_⟩, fun j => by simp [ℓ]; omega⟩
  · simp [P, join, Q1s]
  · have := loc j (ℓ j) le_rfl
    rcases this with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [ℓ] at h1; omega
    · -- impossible: the end lies in the last part
      exfalso
      rcases join_loc (f := Q1 j) (g := I j) (a := α j) (ℓ j) with ⟨g1, _⟩ | ⟨g1, g2⟩
      · simp [ℓ] at g1; omega
      · rcases join_loc (f := Cp j) (g := R j) (a := lam j) (ℓ j - α j - 1) with ⟨k1, _⟩ | ⟨k1, k2⟩
        · simp [ℓ] at k1; omega
        · rw [show P j (ℓ j) = _ from g2, show I j _ = _ from k2] at h2
          exact dis (dBC 1 j) (Q2m j _ (by omega)) h2
    · rw [h2, Nat.sub_self, Q2s]
  · intro j j' hjj t t' ht0 ht ht0' ht' e
    have hl1 := hℓ j
    have hl2 := hℓ j'
    rcases loc j t ht.le with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases loc j' t' ht'.le with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [a2, b2] at e; have := Q1d j j' hjj t t' a1 b1 e; omega
    · rw [a2] at e; exact dis (dBC 0 j') (Q1m j t a1) (e ▸ b2)
    · rw [a2, b2] at e; exact dis dBB (Q1m j t a1) (e ▸ Q2m j' _ (by omega))
    · rw [b2] at e; exact dis (dBC 0 j) (Q1m j' t' b1) (e.symm ▸ a2)
    · exact dis (dCC j j' hjj) a2 (e ▸ b2)
    · rw [b2] at e; exact dis (dBC 1 j) (Q2m j' _ (by omega)) (e ▸ a2)
    · rw [a2, b2] at e; exact dis dBB (Q1m j' t' b1) (e ▸ Q2m j _ (by omega))
    · rw [a2] at e; exact dis (dBC 1 j') (Q2m j _ (by omega)) (e ▸ b2)
    · rw [a2, b2] at e
      have := Q2d j j' hjj _ _ (by omega) (by omega) e
      omega

end MinorT

/-- **Conjecture 9** (Campbell–Hendrey–Lund–Tompkins): if a connected graph `G` has a
`K_{2,3}` minor, the shortest-path metric of its 3-subdivision is not of negative type. -/
theorem conjecture9 {W : Type*} [Fintype W] [DecidableEq W] [LinearOrder W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hG : G.Connected) (hK : MinorT.HasK23Minor G) :
    ¬ SubdivNT.NegType (Sub3.sub3 G) := by
  obtain ⟨u, v, ℓ, P, T, h2⟩ := MinorT.theta_of_minor hK
  exact Sub3.not_negType_of_theta hG T (fun j j' _ h => by have := h2 j; omega)
