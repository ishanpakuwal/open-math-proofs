import Mathlib

/-!
# Modified Schelling games without equilibria, for every number of types `k ≥ 2`

Model (Kanellopoulos, Kyropoulou, Voudouris, "Modified Schelling games", SAGT 2020 / TCS 2021,
arXiv 2005.12149): agents of several types sit on distinct vertices of a connected graph. The agent
on vertex `v` has utility `x/(1+d)`, where `d` is the number of occupied neighbours of `v` and `x`
the number of them holding an agent of its own type. An agent may jump to an empty vertex; the
jump is improving if its utility there (its old vertex now empty) is strictly larger. An
equilibrium is a placement with no improving jump.

Graph `G_m`: a hub, `m` "top" vertices and `m` leaves; the hub and the tops form a clique of size
`m + 1`, and leaf `i` hangs from top `i`.

Theorem: if `m ≥ 3`, exactly one vertex is empty, every type has 0, 2 or 3 agents, and fewer
than `m` types have exactly 2 agents, then no placement is an equilibrium. With `k ≥ 2` types,
`m = k + 1`, two types of 3 agents and `k - 2` types of 2 agents, this gives a game without
equilibrium for every `k ≥ 2`.
-/

inductive Node (m : ℕ) where
  | hub : Node m
  | top : Fin m → Node m
  | leaf : Fin m → Node m
  deriving DecidableEq, Fintype

namespace ModSchK

variable {m : ℕ}

def adj : Node m → Node m → Bool
  | .hub, .top _ => true
  | .top _, .hub => true
  | .top i, .top j => decide (i ≠ j)
  | .top i, .leaf j => decide (i = j)
  | .leaf i, .top j => decide (i = j)
  | _, _ => false

theorem adj_symm (a b : Node m) : adj a b = adj b a := by
  cases a <;> cases b <;> simp [adj, eq_comm]

theorem adj_irrefl (a : Node m) : adj a a = false := by
  cases a <;> simp [adj]

/-- `G_m` is connected: every vertex is within distance 2 of the hub (for `m ≥ 1`... leaves via
their top). -/
theorem connected (v : Node m) : v = .hub ∨ adj v .hub = true ∨
    ∃ w, adj v w = true ∧ adj w .hub = true := by
  cases v with
  | hub => exact Or.inl rfl
  | top i => exact Or.inr (Or.inl rfl)
  | leaf i => exact Or.inr (Or.inr ⟨.top i, by simp [adj], rfl⟩)

variable {T : Type*} [DecidableEq T] [Fintype T]

/-- own-type neighbours of `x` (ignoring vertex `gone`) for an agent of type `t` -/
def same (p : Node m → Option T) (x gone : Node m) (t : T) : ℕ :=
  (Finset.univ.filter (fun w => adj x w = true ∧ w ≠ gone ∧ p w = some t)).card

/-- occupied neighbours of `x`, ignoring vertex `gone` -/
def occ (p : Node m → Option T) (x gone : Node m) : ℕ :=
  (Finset.univ.filter (fun w => adj x w = true ∧ w ≠ gone ∧ p w ≠ none)).card

def count (p : Node m → Option T) (t : T) : ℕ := (Finset.univ.filter (fun w => p w = some t)).card

/-- the agent (of type `t`) on `v` gains by jumping to the empty vertex `u` -/
def Improving (p : Node m → Option T) (v u : Node m) : Prop :=
  ∃ t, p v = some t ∧ p u = none ∧
    (same p v v t : ℚ) / (occ p v v + 1) < (same p u v t : ℚ) / (occ p u v + 1)

def Equilibrium (p : Node m → Option T) : Prop := ∀ v u : Node m, ¬ Improving p v u

variable (p : Node m → Option T)

lemma improving_of {v u : Node m} {t : T} (hv : p v = some t) (hu : p u = none)
    (h : same p v v t * (occ p u v + 1) < same p u v t * (occ p v v + 1)) : Improving p v u := by
  refine ⟨t, hv, hu, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

lemma another {t : T} {x : Node m} (hc : 2 ≤ count p t) :
    ∃ y, y ≠ x ∧ p y = some t := by
  unfold count at hc
  have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun w => p w = some t)) (a := x)
  have h2 : 0 < ((Finset.univ.filter (fun w => p w = some t)).erase x).card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h2
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  exact ⟨y, hy.1, hy.2⟩

lemma count_pos {t : T} {x : Node m} (hx : p x = some t) : 0 < count p t :=
  Finset.card_pos.mpr ⟨x, by simp [hx]⟩

lemma same_le {x gone : Node m} {t : T} (hg : p gone = some t) :
    same p x gone t ≤ count p t - 1 := by
  unfold same count
  have hsub : Finset.univ.filter (fun w => adj x w = true ∧ w ≠ gone ∧ p w = some t) ⊆
      (Finset.univ.filter (fun w => p w = some t)).erase gone := by
    intro w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact fun h => ⟨h.2.1, h.2.2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simp [hg])] at this
  exact this

/-! ### Neighbourhood counts -/

def topEmb : Fin m ↪ Node m := ⟨Node.top, fun a b h => by cases h; rfl⟩

@[simp] lemma topEmb_apply (i : Fin m) : topEmb i = Node.top i := rfl

lemma card_tops_ne (i : Fin m) : ((Finset.univ.erase i).map (topEmb (m := m))).card = m - 1 := by
  rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- if only `leaf e` is empty and `i ≠ e`, top `i` sees at least `m + 1` occupied vertices -/
lemma occ_top_ge {i e : Fin m} (hie : i ≠ e)
    (he : ∀ w, p w = none ↔ w = .leaf e) : m + 1 ≤ occ p (.top i) (.top i) := by
  unfold occ
  have hsub : insert (Node.hub) (insert (Node.leaf i) ((Finset.univ.erase i).map (topEmb (m := m))))
      ⊆ Finset.univ.filter (fun w => adj (.top i) w = true ∧ w ≠ .top i ∧ p w ≠ none) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      topEmb_apply] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, he]
    rcases hw with rfl | rfl | ⟨j, hj, rfl⟩
    · simp [adj]
    · simp [adj, hie]
    · simp [adj, Ne.symm hj, hj]
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    card_tops_ne] at this
  have : 1 ≤ m := by have := i.isLt; omega
  omega

/-- if only `leaf e` is empty, the hub sees at least `m` occupied vertices -/
lemma occ_hub_ge {e : Fin m} (he : ∀ w, p w = none ↔ w = .leaf e) :
    m ≤ occ p .hub .hub := by
  unfold occ
  have hsub : (Finset.univ.map (topEmb (m := m)))
      ⊆ Finset.univ.filter (fun w => adj .hub w = true ∧ w ≠ .hub ∧ p w ≠ none) := by
    intro w hw
    simp only [Finset.mem_map, Finset.mem_univ, true_and, topEmb_apply] at hw
    obtain ⟨j, rfl⟩ := hw
    simp [adj, he]
  have := Finset.card_le_card hsub
  rwa [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this


lemma leaf_nbhd {e : Fin m} {gone : Node m} (hg : gone ≠ .top e) {t : T}
    (ht : p (.top e) = some t) : same p (.leaf e) gone t = 1 ∧ occ p (.leaf e) gone = 1 := by
  unfold same occ
  have h1 : Finset.univ.filter (fun w => adj (.leaf e) w = true ∧ w ≠ gone ∧ p w = some t)
      = {Node.top e} := by
    ext w
    cases w with
    | hub => simp [adj]
    | leaf j => simp [adj]
    | top j =>
        rw [Finset.mem_filter, Finset.mem_singleton, Node.top.injEq]
        constructor
        · rintro ⟨-, h, -⟩
          have : adj (Node.leaf e) (Node.top j) = true := h
          simp only [adj, decide_eq_true_eq] at this; exact this.symm
        · rintro rfl; exact ⟨Finset.mem_univ _, by simp [adj], hg.symm, ht⟩
  have h2 : Finset.univ.filter (fun w => adj (.leaf e) w = true ∧ w ≠ gone ∧ p w ≠ none)
      = {Node.top e} := by
    ext w
    cases w with
    | hub => simp [adj]
    | leaf j => simp [adj]
    | top j =>
        rw [Finset.mem_filter, Finset.mem_singleton, Node.top.injEq]
        constructor
        · rintro ⟨-, h, -⟩
          have : adj (Node.leaf e) (Node.top j) = true := h
          simp only [adj, decide_eq_true_eq] at this; exact this.symm
        · rintro rfl; exact ⟨Finset.mem_univ _, by simp [adj], hg.symm, by simp [ht]⟩
  rw [h1, h2]; simp

lemma leaf_same_zero {j : Fin m} {g : Node m} {t : T} (h : p (.top j) ≠ some t) :
    same p (.leaf j) g t = 0 := by
  unfold same
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _
  cases w <;> simp [adj]
  rintro rfl _ h'; exact h h'

lemma hub_same_le {e : Fin m} {t : T} (h : ∀ j, j ≠ e → p (.top j) ≠ some t) :
    same p .hub .hub t ≤ 1 := by
  unfold same
  have : Finset.univ.filter (fun w => adj .hub w = true ∧ w ≠ .hub ∧ p w = some t)
      ⊆ {Node.top e} := by
    intro w; cases w with
    | hub => simp [adj]
    | top j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Node.top.injEq]
        rintro ⟨-, -, hj⟩; by_contra hne; exact h j hne hj
    | leaf j => simp [adj]
  simpa using Finset.card_le_card this

/-- the case where a leaf is empty -/
theorem case_leaf (hm : 3 ≤ m) (hcnt : ∀ t, count p t = 0 ∨ count p t = 2 ∨ count p t = 3)
    (e : Fin m) (he : ∀ w, p w = none ↔ w = .leaf e) : ∃ v u, Improving p v u := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (fun h => by simpa using (he _).mp h :
    p (.top e) ≠ none)
  have hc2 : 2 ≤ count p t := by
    have := count_pos p ht; rcases hcnt t with h | h | h <;> omega
  have hc3 : count p t ≤ 3 := by rcases hcnt t with h | h | h <;> omega
  have hle : p (.leaf e) = none := (he _).mpr rfl
  -- jumping to `leaf e` gives utility 1/2 to every agent of type `t` other than the one on `top e`
  have jump : ∀ y, p y = some t → y ≠ .top e → 2 * same p y y t < occ p y y + 1 →
      Improving p y (.leaf e) := by
    intro y hy hne hlt
    obtain ⟨hs, ho⟩ := leaf_nbhd p hne ht
    exact improving_of p hy hle (by rw [hs, ho]; omega)
  by_cases hT : ∃ j, j ≠ e ∧ p (.top j) = some t
  · obtain ⟨j, hj, hjt⟩ := hT
    refine ⟨_, _, jump _ hjt (by simpa using hj) ?_⟩
    have h1 := same_le p (x := .top j) hjt
    have h2 := occ_top_ge p hj he
    omega
  · push Not at hT
    obtain ⟨y, hy, hyt⟩ := another p hc2 (x := .top e)
    cases y with
    | hub =>
        refine ⟨_, _, jump _ hyt (by simp) ?_⟩
        have h1 := hub_same_le p hT
        have h2 := occ_hub_ge p he
        omega
    | top j => exact absurd hyt (hT j (by rintro rfl; exact hy rfl))
    | leaf j =>
        have hj : j ≠ e := by rintro rfl; rw [hle] at hyt; simp at hyt
        refine ⟨_, _, jump _ hyt (by simp) ?_⟩
        rw [leaf_same_zero p (hT j hj)]; omega

/-- the case where a top vertex is empty -/
theorem case_top (hcnt : ∀ t, count p t = 0 ∨ count p t = 2 ∨ count p t = 3)
    (e : Fin m) (he : ∀ w, p w = none ↔ w = .top e) : ∃ v u, Improving p v u := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (fun h => by simpa using (he _).mp h :
    p (.leaf e) ≠ none)
  have hc2 : 2 ≤ count p t := by
    have := count_pos p ht; rcases hcnt t with h | h | h <;> omega
  have hte : p (.top e) = none := (he _).mpr rfl
  have zero : same p (.leaf e) (.leaf e) t = 0 := leaf_same_zero p (by rw [hte]; simp)
  by_cases hN : ∃ w, adj (.top e) w = true ∧ w ≠ .leaf e ∧ p w = some t
  · obtain ⟨w, hw1, hw2, hw3⟩ := hN
    refine ⟨_, _, improving_of p ht hte ?_⟩
    rw [zero]
    have : 0 < same p (.top e) (.leaf e) t :=
      Finset.card_pos.mpr ⟨w, by simp [hw1, hw2, hw3]⟩
    simp only [zero_mul]; exact Nat.mul_pos this (Nat.succ_pos _)
  · push Not at hN
    obtain ⟨z, hz, hzt⟩ := another p hc2 (x := .leaf e)
    cases z with
    | hub => exact absurd hzt (hN .hub (by simp [adj]) (by simp))
    | top j =>
        have hj : j ≠ e := by rintro rfl; rw [hte] at hzt; simp at hzt
        exact absurd hzt (hN (.top j) (by simp [adj, Ne.symm hj]) (by simp))
    | leaf j =>
        have hj : j ≠ e := by rintro rfl; exact hz rfl
        have htj : p (.top j) ≠ some t := hN (.top j) (by simp [adj, Ne.symm hj]) (by simp)
        refine ⟨_, _, improving_of p hzt hte ?_⟩
        rw [leaf_same_zero p htj]
        have : 0 < same p (.top e) (.leaf j) t :=
          Finset.card_pos.mpr ⟨.leaf e, by simp [adj, Ne.symm hj, ht]⟩
        simp only [zero_mul]; exact Nat.mul_pos this (Nat.succ_pos _)


/-- hub empty, top `i` has an agent of type `t`, its leaf does not, and another top has type `t`:
the agent on top `i` gains by jumping to the hub -/
lemma hub_H1 (hhub : p .hub = none) {i j : Fin m} {t : T} (hij : j ≠ i)
    (hi : p (.top i) = some t) (hl : p (.leaf i) ≠ some t) (hj : p (.top j) = some t)
    (hocc : ∀ w, w ≠ .hub → p w ≠ none) : Improving p (.top i) .hub := by
  have hs : same p (.top i) (.top i) t = same p .hub (.top i) t := by
    unfold same; congr 1; ext w
    rw [Finset.mem_filter, Finset.mem_filter]
    cases w with
    | hub => simp [adj, hhub]
    | top k =>
        by_cases hk : k = i
        · subst hk; simp [adj]
        · simp [adj, hk, Ne.symm hk]
    | leaf k =>
        by_cases hk : k = i
        · subst hk; simp [adj, hl]
        · simp [adj, hk, Ne.symm hk]
  have ho : occ p (.top i) (.top i) = occ p .hub (.top i) + 1 := by
    unfold occ
    have : Finset.univ.filter (fun w => adj (.top i) w = true ∧ w ≠ .top i ∧ p w ≠ none) =
        insert (Node.leaf i)
          (Finset.univ.filter (fun w => adj .hub w = true ∧ w ≠ .top i ∧ p w ≠ none)) := by
      ext w
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
      cases w with
      | hub => simp [adj, hhub]
      | top k =>
          by_cases hk : k = i
          · subst hk; simp [adj]
          · simp [adj, hk, Ne.symm hk]
      | leaf k =>
          by_cases hk : k = i
          · subst hk; simp [adj, hocc (Node.leaf k) (by simp)]
          · simp [adj, hk, Ne.symm hk]
    rw [this, Finset.card_insert_of_notMem (by simp [adj])]
  have hpos : 0 < same p .hub (.top i) t :=
    Finset.card_pos.mpr ⟨.top j, by simp [adj, hij, hj]⟩
  refine improving_of p hi hhub ?_
  rw [hs, ho]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hpos

/-- hub empty, leaf `i` has an agent of type `s` whose top has a different type, and some top has
type `s`: the agent on leaf `i` gains by jumping to the hub -/
lemma hub_H2 (hhub : p .hub = none) {i j : Fin m} {s : T}
    (hi : p (.leaf i) = some s) (ht : p (.top i) ≠ some s) (hj : p (.top j) = some s) :
    Improving p (.leaf i) .hub := by
  refine improving_of p hi hhub ?_
  rw [leaf_same_zero p ht, zero_mul]
  have : 0 < same p .hub (.leaf i) s := Finset.card_pos.mpr ⟨.top j, by simp [adj, hj]⟩
  exact Nat.mul_pos this (Nat.succ_pos _)

/-- the case where the hub is empty -/
theorem case_hub (hcnt : ∀ t, count p t = 0 ∨ count p t = 2 ∨ count p t = 3)
    (hfew : (Finset.univ.filter (fun t => count p t = 2)).card < m)
    (he : ∀ w, p w = none ↔ w = .hub) : ∃ v u, Improving p v u := by
  by_contra hne
  push Not at hne
  have hhub : p .hub = none := (he _).mpr rfl
  have hocc : ∀ w, w ≠ .hub → p w ≠ none := fun w hw h => hw ((he w).mp h)
  have hf : ∀ i : Fin m, ∃ t, p (.top i) = some t :=
    fun i => Option.ne_none_iff_exists'.mp (hocc _ (by simp))
  choose f hf using hf
  have two : ∀ t x, p x = some t → 2 ≤ count p t := fun t x hx => by
    have := count_pos p hx; rcases hcnt t with h | h | h <;> omega
  -- claim A: every top's leaf has the same type
  have hA : ∀ i, p (.leaf i) = some (f i) := by
    intro i; by_contra hl
    have hT : ∀ j, j ≠ i → p (.top j) ≠ some (f i) :=
      fun j hj hjt => hne _ _ (hub_H1 p hhub hj (hf i) hl hjt hocc)
    obtain ⟨y, hy, hyt⟩ := another p (two _ _ (hf i)) (x := .top i)
    cases y with
    | hub => rw [hhub] at hyt; simp at hyt
    | top j => exact hT j (by rintro rfl; exact hy rfl) hyt
    | leaf j =>
        have hj : j ≠ i := by rintro rfl; exact hl hyt
        exact hne _ _ (hub_H2 p hhub hyt (hT j hj) (hf i))
  -- claim B: no other top has the same type
  have hB : ∀ i j, j ≠ i → p (.top j) ≠ some (f i) := by
    intro i j hji hj
    have hfj : f j = f i := by rw [hf j] at hj; exact Option.some_injective _ hj
    have h3 : count p (f i) ≤ 3 := by rcases hcnt (f i) with h | h | h <;> omega
    have hsub : ({Node.top i, Node.leaf i, Node.top j, Node.leaf j} : Finset (Node m)) ⊆
        Finset.univ.filter (fun w => p w = some (f i)) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl | rfl | rfl
      · exact hf i
      · exact hA i
      · exact hj
      · rw [hA j, hfj]
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hji]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hji]),
      Finset.card_insert_of_notMem (by simp)] at this
    simp at this
    unfold count at h3
    omega
  -- claim C: the type of each top has exactly two agents
  have hC : ∀ i, count p (f i) = 2 := by
    intro i
    rcases hcnt (f i) with h | h | h
    · exact absurd h (by have := count_pos p (hf i); omega)
    · exact h
    · exfalso
      have hlt : ({Node.top i, Node.leaf i} : Finset (Node m)).card <
          (Finset.univ.filter (fun w => p w = some (f i))).card := by
        rw [Finset.card_pair (by simp)]; unfold count at h; omega
      obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
      cases z with
      | hub => rw [hhub] at hz; simp at hz
      | top j => exact hB i j (by rintro rfl; exact hz'.1 rfl) hz
      | leaf j =>
          have hj : j ≠ i := by rintro rfl; exact hz'.2 rfl
          exact hne _ _ (hub_H2 p hhub hz (hB i j hj) (hf i))
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne'
    exact hB i j (Ne.symm hne') (by rw [hf j, hij])
  have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun t => count p t = 2) := by
    intro t ht
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ht
    obtain ⟨i, rfl⟩ := ht
    simp [hC i]
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- **Main theorem.** On `G_m` with `m ≥ 3`, if exactly one vertex is empty, every type has
0, 2 or 3 agents, and fewer than `m` types have exactly 2 agents, then some agent has an
improving jump, so no placement is an equilibrium. -/
theorem no_equilibrium (hm : 3 ≤ m) (p : Node m → Option T)
    (hone : ∃ e, ∀ w, p w = none ↔ w = e)
    (hcnt : ∀ t, count p t = 0 ∨ count p t = 2 ∨ count p t = 3)
    (hfew : (Finset.univ.filter (fun t => count p t = 2)).card < m) :
    ¬ Equilibrium p := by
  intro heq
  obtain ⟨e, he⟩ := hone
  obtain ⟨v, u, h⟩ : ∃ v u, Improving p v u := by
    cases e with
    | hub => exact case_hub p hcnt hfew he
    | top i => exact case_top p hcnt i he
    | leaf i => exact case_leaf p hm hcnt i he
  exact heq v u h


/-- **Every number of types.** For every `k ≥ 2`: on `G_(k+1)` (`2k + 3` vertices), with two types
of 3 agents and `k - 2` types of 2 agents (one vertex empty), no placement is an equilibrium. -/
theorem no_equilibrium_k (k : ℕ) (hk : 2 ≤ k) (p : Node (k + 1) → Option (Fin k))
    (hone : ∃ e, ∀ w, p w = none ↔ w = e)
    (hc : ∀ t : Fin k, count p t = if t.val < 2 then 3 else 2) : ¬ Equilibrium p := by
  apply no_equilibrium (by omega) p hone
  · intro t; rw [hc t]; split <;> simp
  · have hsub : Finset.univ.filter (fun t => count p t = 2) ⊆
        Finset.univ.erase (⟨0, by omega⟩ : Fin k) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc] at ht
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl; simp at ht
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega

/-- the placement used for `k` types: top `i` and leaf `i` get type `i` (`i < k`), top `k` gets
type 0, leaf `k` gets type 1, the hub is empty -/
def place (k : ℕ) (hk : 2 ≤ k) : Node (k + 1) → Option (Fin k)
  | .hub => none
  | .top i => if h : i.val < k then some ⟨i.val, h⟩ else some ⟨0, by omega⟩
  | .leaf i => if h : i.val < k then some ⟨i.val, h⟩ else some ⟨1, by omega⟩

theorem place_one (k : ℕ) (hk : 2 ≤ k) : ∀ w, place k hk w = none ↔ w = .hub := by
  intro w; cases w with
  | hub => simp [place]
  | top i => simp only [place]; split <;> simp
  | leaf i => simp only [place]; split <;> simp

theorem place_count (k : ℕ) (hk : 2 ≤ k) (t : Fin k) :
    count (place k hk) t = if t.val < 2 then 3 else 2 := by
  unfold count
  have hlast : (Fin.last k).val = k := rfl
  by_cases h0 : t.val = 0
  · have : Finset.univ.filter (fun w => place k hk w = some t) =
        {Node.top ⟨t.val, by omega⟩, Node.leaf ⟨t.val, by omega⟩, Node.top (Fin.last k)} := by
      ext w; rw [Finset.mem_filter]
      cases w with
      | hub => simp [place]
      | top i =>
          simp only [place, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
            Node.top.injEq, reduceCtorEq, false_or, or_false]
          split
          · rename_i hi; simp only [Option.some.injEq, Fin.ext_iff, Fin.val_last] <;> omega
          · rename_i hi; simp only [Option.some.injEq, Fin.ext_iff, Fin.val_last] <;> omega
      | leaf i =>
          simp only [place, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
            Node.leaf.injEq, reduceCtorEq, false_or, or_false]
          split
          · rename_i hi; simp only [Option.some.injEq, Fin.ext_iff] <;> omega
          · rename_i hi; simp only [Option.some.injEq, Fin.ext_iff] <;> omega
    rw [this, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    simp [h0]
  by_cases h1 : t.val = 1
  · have : Finset.univ.filter (fun w => place k hk w = some t) =
        {Node.top ⟨t.val, by omega⟩, Node.leaf ⟨t.val, by omega⟩, Node.leaf (Fin.last k)} := by
      ext w; rw [Finset.mem_filter]
      cases w with
      | hub => simp [place]
      | top i =>
          simp only [place, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
            Node.top.injEq, reduceCtorEq, or_false]
          split
          · rename_i hi; simp only [Option.some.injEq, Fin.ext_iff] <;> omega
          · rename_i hi; simp only [Option.some.injEq, Fin.ext_iff] <;> omega
      | leaf i =>
          simp only [place, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
            Node.leaf.injEq, reduceCtorEq, false_or]
          split
          · rename_i hi; simp only [Option.some.injEq, Fin.ext_iff, Fin.val_last] <;> omega
          · rename_i hi; simp only [Option.some.injEq, Fin.ext_iff, Fin.val_last] <;> omega
    rw [this, Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega), Finset.card_singleton]
    simp [h1]
  · have : Finset.univ.filter (fun w => place k hk w = some t) =
        {Node.top ⟨t.val, by omega⟩, Node.leaf ⟨t.val, by omega⟩} := by
      ext w; rw [Finset.mem_filter]
      cases w with
      | hub => simp [place]
      | top i =>
          simp only [place, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
            Node.top.injEq, reduceCtorEq, or_false]
          split
          · rename_i hi; simp only [Option.some.injEq, Fin.ext_iff] <;> omega
          · rename_i hi; simp only [Option.some.injEq, Fin.ext_iff] <;> omega
      | leaf i =>
          simp only [place, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
            Node.leaf.injEq, reduceCtorEq, false_or]
          split
          · rename_i hi; simp only [Option.some.injEq, Fin.ext_iff] <;> omega
          · rename_i hi; simp only [Option.some.injEq, Fin.ext_iff] <;> omega
    rw [this, Finset.card_pair (by simp)]
    have : ¬ t.val < 2 := by omega
    simp [this]

/-- such placements exist for every `k ≥ 2` -/
theorem exists_place (k : ℕ) (hk : 2 ≤ k) : ∃ p : Node (k + 1) → Option (Fin k),
    (∃ e, ∀ w, p w = none ↔ w = e) ∧ ∀ t : Fin k, count p t = if t.val < 2 then 3 else 2 :=
  ⟨place k hk, ⟨.hub, place_one k hk⟩, place_count k hk⟩

end ModSchK

#print axioms ModSchK.no_equilibrium
#print axioms ModSchK.no_equilibrium_k
#print axioms ModSchK.exists_place
#print axioms ModSchK.connected
