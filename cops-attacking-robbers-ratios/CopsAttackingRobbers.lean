import Mathlib

/-!
# Cops and Attacking Robbers: every rational number in [1, 2] is a ratio cc(G)/c(G)
(Question 7.3 of Brendle, Lacaze-Masmonteil and Ueckerdt, arXiv 2612.35905, in a stronger form)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed: both games, the graphs and
the general bounds `c ≤ cc ≤ 2c` are formalised here.
-/

open Finset

namespace Cops

section Game
variable {V : Type*} [DecidableEq V]

/-- every cop stays or moves along an edge -/
def Moves (G : SimpleGraph V) (C C' : Multiset V) : Prop := Multiset.Rel (fun a b => a = b ∨ G.Adj a b) C C'

/-- the cops left after the robber has moved to `r`: in the attacking game (`att = true`) the robber removes
one cop from the vertex he moves to, if there is one -/
def left (att : Bool) (C : Multiset V) (r : V) : Multiset V := if att then C.erase r else C

/-- the cops, standing on `C` and about to move, catch the robber on `r` in finitely many moves.
They win at once if after their move a cop stands on `r`; otherwise the robber stays or moves along an edge. -/
inductive Win (G : SimpleGraph V) (att : Bool) : Multiset V → V → Prop
  | caught {C C' : Multiset V} {r : V} : Moves G C C' → r ∈ C' → Win G att C r
  | step {C C' : Multiset V} {r : V} : Moves G C C' → r ∉ C' → (∀ r', r' = r ∨ G.Adj r r' → Win G att (left att C' r') r') → Win G att C r

/-- `m` cops win: they choose their places first, then the robber chooses his -/
def Enough (G : SimpleGraph V) (att : Bool) (m : ℕ) : Prop := ∃ C : Multiset V, C.card = m ∧ ∀ r, Win G att C r

/-- the cop number (`att = false`), and the cop number of the game with an attacking robber (`att = true`) -/
def IsCopNumber (G : SimpleGraph V) (att : Bool) (m : ℕ) : Prop := IsLeast {m | Enough G att m} m

variable {G : SimpleGraph V} {att : Bool}

omit [DecidableEq V] in
lemma Moves.refl (C : Multiset V) : Moves G C C := Multiset.rel_refl_of_refl_on fun _ _ => Or.inl rfl

lemma mem_left {C : Multiset V} {x r : V} (h : x ∈ C) (hx : x ≠ r) : x ∈ left att C r := by
  unfold left; split_ifs
  · exact (Multiset.mem_erase_of_ne hx).mpr h
  · exact h

lemma catch1 {C : Multiset V} {r y : V} (hy : y ∈ C) (h : y = r ∨ G.Adj y r) : Win G att C r := by
  obtain ⟨D, rfl⟩ := Multiset.exists_cons_of_mem hy
  exact Win.caught (C' := r ::ₘ D) (Multiset.Rel.cons h (Moves.refl D)) (Multiset.mem_cons_self _ _)

/-- a set of positions which the robber can keep up for ever -/
lemma robber (P : Multiset V → V → Prop) (h : ∀ C C' r, P C r → Moves G C C' → r ∉ C' ∧ ∃ r', (r' = r ∨ G.Adj r r') ∧ P (left att C' r') r') :
    ∀ C r, Win G att C r → ¬ P C r := by
  intro C r hw
  induction hw with
  | caught h1 h2 => exact fun hp => (h _ _ _ hp h1).1 h2
  | step h1 _ _ ih => intro hp; obtain ⟨-, r', h3, h4⟩ := h _ _ _ hp h1; exact ih r' h3 h4

/-- more cops, and a robber who does not attack: `c ≤ cc` -/
lemma win_mono {C : Multiset V} {r : V} (h : Win G true C r) : ∀ D, C ≤ D → Win G false D r := by
  induction h with
  | @caught C C' r h1 h2 =>
    intro D hD; obtain ⟨E, rfl⟩ := Multiset.le_iff_exists_add.mp hD
    exact Win.caught (C' := C' + E) (Multiset.Rel.add h1 (Moves.refl E)) (Multiset.mem_add.mpr (Or.inl h2))
  | @step C C' r h1 h2 _ ih =>
    intro D hD; obtain ⟨E, rfl⟩ := Multiset.le_iff_exists_add.mp hD
    by_cases h : r ∈ C' + E
    · exact Win.caught (Multiset.Rel.add h1 (Moves.refl E)) h
    · refine Win.step (Multiset.Rel.add h1 (Moves.refl E)) h fun r' hr => ih r' hr _ ?_
      exact (Multiset.erase_le _ _).trans (Multiset.le_add_right _ _)

/-- doubling the cops: `cc ≤ 2c` -/
lemma win_double {C : Multiset V} {r : V} (h : Win G false C r) : Win G true (C + C) r := by
  induction h with
  | @caught C C' r h1 h2 => exact Win.caught (Multiset.Rel.add h1 h1) (Multiset.mem_add.mpr (Or.inl h2))
  | @step C C' r h1 h2 _ ih =>
    refine Win.step (Multiset.Rel.add h1 h1) (by simpa using h2) fun r' hr => ?_
    by_cases h : r' ∈ C'
    · refine catch1 (y := r') ?_ (Or.inl rfl)
      change r' ∈ (C' + C').erase r'
      rw [Multiset.erase_add_left_pos _ h]; exact Multiset.mem_add.mpr (Or.inr h)
    · change Win G true ((C' + C').erase r') r'
      rw [Multiset.erase_of_notMem (by simpa using h)]; exact ih r' hr

theorem le_and_le {c cc : ℕ} (h1 : IsCopNumber G false c) (h2 : IsCopNumber G true cc) : c ≤ cc ∧ cc ≤ 2 * c := by
  constructor
  · obtain ⟨C, h, h'⟩ := h2.1; exact h1.2 ⟨C, h, fun r => win_mono (h' r) C le_rfl⟩
  · obtain ⟨C, h, h'⟩ := h1.1; exact h2.2 ⟨C + C, by rw [Multiset.card_add, h]; ring, fun r => win_double (h' r)⟩

lemma pos_of_enough [Nonempty V] {m : ℕ} (h : Enough G att m) : 0 < m := by
  obtain ⟨C, h1, h2⟩ := h
  rw [Nat.pos_iff_ne_zero]; rintro rfl
  rw [Multiset.card_eq_zero] at h1; subst h1
  obtain ⟨r⟩ := ‹Nonempty V›
  refine robber (G := G) (att := att) (fun C _ => C = 0) ?_ 0 r (h2 r) rfl
  rintro C C' r rfl h
  have : C' = 0 := Multiset.rel_zero_left.mp h
  subst this
  exact ⟨by simp, r, Or.inl rfl, by unfold left; simp⟩

/-- the counting step: fewer cops than neighbours leave a neighbour free -/
lemma free (C : Multiset V) (N : Finset V) (hC : C.card < #N) (D : V → Finset V) (hD : ∀ y ∈ C, #(D y) ≤ C.count y) : ∃ x ∈ N, ∀ y ∈ C, x ∉ D y := by
  by_contra hcon; push Not at hcon
  have h1 : N ⊆ C.toFinset.biUnion D := fun x hx => by
    obtain ⟨y, hy, h⟩ := hcon x hx; exact mem_biUnion.mpr ⟨y, by simpa using hy, h⟩
  have h2 : #N ≤ ∑ y ∈ C.toFinset, C.count y := (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun y hy => hD y (by simpa using hy)))
  rw [Multiset.toFinset_sum_count_eq] at h2; omega

end Game

/-! ### The graphs -/

section Graph
variable (q k j : ℕ) [Fact q.Prime]

/-- vertices of the bipartite graph `H`: points `(a, b)` (`true`) and lines `(m, c)` (`false`) over `ZMod q` -/
abbrev Pt := Bool × ZMod q × ZMod q

/-- the neighbour of `v` along the edge of colour `i` in `H`; the point `(a, b)` lies on the line `(m, c)` if
`b = m a + c`, and this edge has colour `m + a` -/
def nx (i : ZMod q) : Pt q → Pt q
  | (true, a, b) => (false, i - a, b - (i - a) * a)
  | (false, m, c) => (true, i - m, m * (i - m) + c)

/-- vertices of `G`: copies `H_B` of `H` for the blocks `B`, mid-vertices, the vertices `s_i`, guards, and the hub -/
inductive Vtx
  | H (B : ZMod q × ZMod q) (v : Pt q)
  | M (i : Fin j) (x : ZMod q) (e : ZMod q × ZMod q)
  | S (i : Fin j)
  | g (B : ZMod q × ZMod q) (v : Pt q)
  | hub
  deriving DecidableEq

variable {q j}

instance : Fintype (Vtx q j) :=
  Fintype.ofSurjective (α := ((ZMod q × ZMod q) × Pt q) ⊕ (Fin j × ZMod q × (ZMod q × ZMod q)) ⊕ Fin j ⊕ ((ZMod q × ZMod q) × Pt q) ⊕ Unit)
    (fun t => match t with
      | .inl (B, v) => .H B v
      | .inr (.inl (i, x, e)) => .M i x e
      | .inr (.inr (.inl i)) => .S i
      | .inr (.inr (.inr (.inl (B, v)))) => .g B v
      | .inr (.inr (.inr (.inr _))) => .hub)
    (fun v => by
      rcases v with ⟨B, v⟩ | ⟨i, x, e⟩ | i | ⟨B, v⟩ | _
      · exact ⟨.inl (B, v), rfl⟩
      · exact ⟨.inr (.inl (i, x, e)), rfl⟩
      · exact ⟨.inr (.inr (.inl i)), rfl⟩
      · exact ⟨.inr (.inr (.inr (.inl (B, v)))), rfl⟩
      · exact ⟨.inr (.inr (.inr (.inr ()))), rfl⟩)

/-- the point end of the edge of colour `i` at `v` -/
def pe (i : ZMod q) (v : Pt q) : ZMod q × ZMod q := if v.1 then v.2 else (nx q i v).2

/-- the mid-vertex of colour `i` next to `v ∈ H_B`; the block `B = (α, β)` contains the point `α i + β` of group `i` -/
def mu (B : ZMod q × ZMod q) (v : Pt q) (i : Fin j) : Vtx q j := .M i (B.1 * (i.val : ZMod q) + B.2) (pe (i.val : ZMod q) v)

/-- half of the adjacency relation of `G` -/
def rel : Vtx q j → Vtx q j → Prop
  | .H B v, .H B' v' => B = B' ∧ ∃ i < k, v' = nx q (i : ZMod q) v
  | .H B v, .M i x e => mu B v i = .M i x e
  | .H B v, .g B' v' => B = B' ∧ v = v'
  | .M i _ _, .S i' => i = i'
  | .g _ _, .hub => True
  | _, _ => False

/-- the graph `G` -/
def Gr (q k j : ℕ) [Fact q.Prime] : SimpleGraph (Vtx q j) := SimpleGraph.fromRel (rel k)

lemma nx_nx (i : ZMod q) (v : Pt q) : nx q i (nx q i v) = v := by
  rcases v with ⟨_ | _, a, b⟩ <;> simp only [nx, Prod.mk.injEq, true_and] <;> constructor <;> ring

lemma nx_fst (i : ZMod q) (v : Pt q) : (nx q i v).1 = !v.1 := by rcases v with ⟨_ | _, a, b⟩ <;> rfl

lemma nx_ne (i : ZMod q) (v : Pt q) : nx q i v ≠ v := fun h => by
  have := congrArg Prod.fst h; rw [nx_fst] at this; cases h' : v.1 <;> simp [h'] at this

lemma nx_inj {i i' : ZMod q} {v : Pt q} (h : nx q i v = nx q i' v) : i = i' := by
  rcases v with ⟨_ | _, a, b⟩ <;> simp only [nx, Prod.mk.injEq, true_and] at h <;> exact sub_left_injective h.1

lemma nx_comm {i : ZMod q} {v w : Pt q} (h : w = nx q i v) : v = nx q i w := by rw [h, nx_nx]

/-- `H` has no 4-cycle -/
lemma no_C4 {v w x x' : Pt q} {a b c d : ZMod q} (h1 : x = nx q a v) (h2 : x' = nx q b v) (h3 : x = nx q c w) (h4 : x' = nx q d w) (hv : v ≠ w) : x = x' := by
  rcases v with ⟨bv, v1, v2⟩; rcases w with ⟨bw, w1, w2⟩
  have hb : bv = bw := by
    have := congrArg Prod.fst (h1.symm.trans h3); rw [nx_fst, nx_fst] at this; simpa using this
  subst hb
  rw [h1, h2]
  rw [h1] at h3; rw [h2] at h4
  cases bv
  · simp only [nx, Prod.mk.injEq, true_and] at h3 h4 ⊢
    -- two lines `v`, `w` through two points
    obtain ⟨e1, e2⟩ := h3; obtain ⟨e3, e4⟩ := h4
    rw [← e1] at e2; rw [← e3] at e4
    have e : (v1 - w1) * ((a - v1) - (b - v1)) = 0 := by linear_combination e2 - e4
    rcases mul_eq_zero.mp e with h | h
    · exfalso; apply hv
      have h' : v1 = w1 := sub_eq_zero.mp h
      subst h'; simp only [Prod.mk.injEq, true_and]; linear_combination e2
    · have h' : a - v1 = b - v1 := sub_eq_zero.mp h
      rw [h']; exact ⟨rfl, rfl⟩
  · simp only [nx, Prod.mk.injEq, true_and] at h3 h4 ⊢
    obtain ⟨e1, e2⟩ := h3; obtain ⟨e3, e4⟩ := h4
    rw [← e1] at e2; rw [← e3] at e4
    have e : (v1 - w1) * ((a - v1) - (b - v1)) = 0 := by linear_combination e4 - e2
    rcases mul_eq_zero.mp e with h | h
    · exfalso; apply hv
      have h' : v1 = w1 := sub_eq_zero.mp h
      subst h'; simp only [Prod.mk.injEq, true_and]; linear_combination e2
    · have h' : a - v1 = b - v1 := sub_eq_zero.mp h
      rw [h']; exact ⟨rfl, rfl⟩

/-- vertices with the same edge of colour `i` -/
lemma pe_eq {i : ZMod q} {v w : Pt q} (h : pe i v = pe i w) : w = v ∨ w = nx q i v := by
  have key : ∀ v : Pt q, v = (true, pe i v) ∨ v = nx q i (true, pe i v) := by
    intro v; unfold pe
    cases hv : v.1
    · right; simp only [Bool.false_eq_true, if_false]
      have : (true, (nx q i v).2) = nx q i v := Prod.ext (by rw [nx_fst, hv]; rfl) rfl
      rw [this, nx_nx]
    · left; simp only [if_true]; exact Prod.ext hv rfl
  rcases key v with h1 | h1 <;> rcases key w with h2 | h2 <;> rw [← h] at h2
  · left; rw [h2, ← h1]
  · right; rw [h2, ← h1]
  · right; rw [h2]; exact nx_comm h1
  · left; rw [h2, ← h1]

lemma pe_nx (i : ZMod q) (v : Pt q) : pe i (nx q i v) = pe i v := by
  unfold pe; rw [nx_fst, nx_nx]; cases h : v.1 <;> simp

variable {k}

/-! adjacency, vertex type by vertex type -/

lemma adj_HH {B B' : ZMod q × ZMod q} {v v' : Pt q} : (Gr q k j).Adj (.H B v) (.H B' v') ↔ B' = B ∧ ∃ i < k, v' = nx q (i : ZMod q) v := by
  unfold Gr; rw [SimpleGraph.fromRel_adj]
  simp only [rel, ne_eq, Vtx.H.injEq, not_and]
  constructor
  · rintro ⟨-, ⟨h, i, hi, h'⟩ | ⟨h, i, hi, h'⟩⟩
    · exact ⟨h.symm, i, hi, h'⟩
    · exact ⟨h, i, hi, nx_comm h'⟩
  · rintro ⟨h, i, hi, h'⟩
    exact ⟨fun _ h2 => nx_ne _ _ (h'.symm.trans h2.symm), Or.inl ⟨h.symm, i, hi, h'⟩⟩

lemma adj_HM {B : ZMod q × ZMod q} {v : Pt q} {i : Fin j} {x : ZMod q} {e : ZMod q × ZMod q} : (Gr q k j).Adj (.H B v) (.M i x e) ↔ mu B v i = .M i x e := by
  unfold Gr; rw [SimpleGraph.fromRel_adj]; simp [rel]

lemma adj_Hmu (B : ZMod q × ZMod q) (v : Pt q) (i : Fin j) : (Gr q k j).Adj (.H B v) (mu B v i) := adj_HM.mpr rfl

lemma adj_Hg {B B' : ZMod q × ZMod q} {v v' : Pt q} : (Gr q k j).Adj (.H B v) (.g B' v') ↔ B = B' ∧ v = v' := by
  unfold Gr; rw [SimpleGraph.fromRel_adj]; simp [rel]
lemma adj_HS {B : ZMod q × ZMod q} {v : Pt q} {i : Fin j} : ¬ (Gr q k j).Adj (.H B v) (.S i) := by
  unfold Gr; rw [SimpleGraph.fromRel_adj]; simp [rel]
lemma adj_Hhub {B : ZMod q × ZMod q} {v : Pt q} : ¬ (Gr q k j).Adj (.H B v) .hub := by
  unfold Gr; rw [SimpleGraph.fromRel_adj]; simp [rel]
lemma adj_MM {i i' : Fin j} {x x' : ZMod q} {e e' : ZMod q × ZMod q} : ¬ (Gr q k j).Adj (.M i x e) (.M i' x' e') := by
  unfold Gr; rw [SimpleGraph.fromRel_adj]; simp [rel]
lemma adj_MS {i i' : Fin j} {x : ZMod q} {e : ZMod q × ZMod q} : (Gr q k j).Adj (.M i x e) (.S i') ↔ i = i' := by
  unfold Gr; rw [SimpleGraph.fromRel_adj]; simp [rel]
lemma adj_Mg {i : Fin j} {x : ZMod q} {e : ZMod q × ZMod q} {B : ZMod q × ZMod q} {v : Pt q} : ¬ (Gr q k j).Adj (.M i x e) (.g B v) := by
  unfold Gr; rw [SimpleGraph.fromRel_adj]; simp [rel]
lemma adj_Mhub {i : Fin j} {x : ZMod q} {e : ZMod q × ZMod q} : ¬ (Gr q k j).Adj (.M i x e) .hub := by
  unfold Gr; rw [SimpleGraph.fromRel_adj]; simp [rel]
lemma adj_ghub (B : ZMod q × ZMod q) (v : Pt q) : (Gr q k j).Adj (.g B v) .hub := by
  unfold Gr; rw [SimpleGraph.fromRel_adj]; simp [rel]
lemma adj_gg {B B' : ZMod q × ZMod q} {v v' : Pt q} : ¬ (Gr q k j).Adj (.g B v) (.g B' v') := by
  unfold Gr; rw [SimpleGraph.fromRel_adj]; simp [rel]
lemma adj_gS {B : ZMod q × ZMod q} {v : Pt q} {i : Fin j} : ¬ (Gr q k j).Adj (.g B v) (.S i) := by
  unfold Gr; rw [SimpleGraph.fromRel_adj]; simp [rel]

theorem connected : (Gr q k j).Connected := by
  have h : ∀ a, (Gr q k j).Reachable a .hub := by
    have hH : ∀ B v, (Gr q k j).Reachable (.H B v) .hub := fun B v => (adj_Hg.mpr ⟨rfl, rfl⟩ : (Gr q k j).Adj (.H B v) (.g B v)).reachable.trans (adj_ghub _ _).reachable
    have hM : ∀ i x e, (Gr q k j).Reachable (.M i x e) .hub := fun i x e =>
      (adj_HM.mpr (by simp [mu, pe]) : (Gr q k j).Adj (.H (0, x) (true, e)) (.M i x e)).reachable.symm.trans (hH _ _)
    rintro (⟨B, v⟩ | ⟨i, x, e⟩ | i | ⟨B, v⟩ | _)
    · exact hH B v
    · exact hM i x e
    · exact (adj_MS.mpr rfl : (Gr q k j).Adj (.M i 0 (0, 0)) (.S i)).reachable.symm.trans (hM _ _ _)
    · exact (adj_ghub _ _).reachable
    · rfl
  haveI : Nonempty (Vtx q j) := ⟨.hub⟩
  exact ⟨fun a b => (h a).trans (h b).symm⟩

/-! ### The robber's side -/

lemma cast_inj (hk : k ≤ q) {a b : ℕ} (ha : a < k) (hb : b < k) (h : (a : ZMod q) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; exact h

/-- no vertex of a mid-edge pair together with a common neighbour in `H` -/
lemma no_tri {v x : Pt q} {a b i : ZMod q} (h1 : x = nx q a v) (h2 : nx q i x = nx q b v) : False := by
  have := congrArg Prod.fst h2; rw [h1, nx_fst, nx_fst, nx_fst] at this; cases h : v.1 <;> simp [h] at this

/-- the part of `G` in which the robber stays -/
def Good : Vtx q j → Prop
  | .H _ _ => True
  | .M _ _ _ => True
  | _ => False

lemma mu_inj {B B' : ZMod q × ZMod q} {v v' : Pt q} {i : Fin j} {x : ZMod q} {e : ZMod q × ZMod q} (h : mu B v i = .M i x e) (h' : mu B' v' i = .M i x e) :
    B.1 * (i.val : ZMod q) + B.2 = B'.1 * (i.val : ZMod q) + B'.2 ∧ pe (i.val : ZMod q) v = pe (i.val : ZMod q) v' := by
  unfold mu at h h'
  simp only [Vtx.M.injEq, true_and] at h h'
  exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩

/-- two vertices of `H*` have at most one common mid-vertex, and conversely -/
lemma mids (hj : j ≤ q) {B B' : ZMod q × ZMod q} {v v' : Pt q} {i i' : Fin j} {x x' : ZMod q} {e e' : ZMod q × ZMod q}
    (h1 : mu B v i = .M i x e) (h2 : mu B' v' i = .M i x e) (h3 : mu B v i' = .M i' x' e') (h4 : mu B' v' i' = .M i' x' e') :
    (B = B' ∧ v = v') ∨ (i = i' ∧ x = x' ∧ e = e') := by
  obtain ⟨a1, a2⟩ := mu_inj h1 h2; obtain ⟨b1, b2⟩ := mu_inj h3 h4
  by_cases hi : i = i'
  · subst hi; rw [h1] at h3; simp only [Vtx.M.injEq, true_and] at h3; exact Or.inr ⟨rfl, h3⟩
  · left
    have hne : (i.val : ZMod q) - i'.val ≠ 0 := fun h => hi (Fin.ext (cast_inj hj i.2 i'.2 (sub_eq_zero.mp h)))
    have e1 : (B.1 - B'.1) * ((i.val : ZMod q) - i'.val) = 0 := by linear_combination a1 - b1
    have e2 : B.1 = B'.1 := sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hne)
    refine ⟨Prod.ext e2 (by rw [e2] at a1; exact add_left_cancel a1), ?_⟩
    rcases pe_eq a2 with h | h
    · exact h.symm
    · rcases pe_eq b2 with h' | h'
      · exact h'.symm
      · exact absurd (sub_eq_zero.mpr (nx_inj (h.symm.trans h'))) hne

/-- the part of `G` where the robber stays has no 4-cycle, even with a fourth vertex outside -/
lemma noC4 (hj : j ≤ q) {r y x x' : Vtx q j} (hr : Good r) (hx : Good x) (hx' : Good x') (hy : y ≠ r)
    (h1 : (Gr q k j).Adj r x) (h2 : (Gr q k j).Adj r x') (h3 : (Gr q k j).Adj y x) (h4 : (Gr q k j).Adj y x') : x = x' := by
  -- a vertex of `H` next to both ends of a mid-edge
  have tri : ∀ {B B' : ZMod q × ZMod q} {v w w' : Pt q} {i : Fin j} {x : ZMod q} {e : ZMod q × ZMod q}, (Gr q k j).Adj (.H B v) (.H B' w) → (Gr q k j).Adj (.H B v) (.H B' w') →
      mu B' w i = .M i x e → mu B' w' i = .M i x e → w = w' := by
    intro B B' v w w' i x e h1 h2 h3 h4
    obtain ⟨-, a, -, ha⟩ := adj_HH.mp h1; obtain ⟨-, b, -, hb⟩ := adj_HH.mp h2
    rcases pe_eq (mu_inj h3 h4).2 with h | h
    · exact h.symm
    · exact (no_tri ha (h.symm.trans hb)).elim
  rcases r with ⟨B, v⟩ | ⟨i, a, e⟩ | i | ⟨B, v⟩ | _ <;> (try exact hr.elim) <;>
  rcases x with ⟨C, w⟩ | ⟨i1, a1, e1⟩ | i1 | ⟨C, w⟩ | _ <;> (try exact hx.elim) <;>
  rcases x' with ⟨C', w'⟩ | ⟨i2, a2, e2⟩ | i2 | ⟨C', w'⟩ | _ <;> (try exact hx'.elim)
  · -- H; H, H
    obtain ⟨rfl, a, -, ha⟩ := adj_HH.mp h1; obtain ⟨rfl, b, -, hb⟩ := adj_HH.mp h2
    rcases y with ⟨D, u⟩ | ⟨i, x, e⟩ | i | ⟨D, u⟩ | _
    · obtain ⟨rfl, c, -, hc⟩ := adj_HH.mp h3; obtain ⟨-, d, -, hd⟩ := adj_HH.mp h4
      rw [no_C4 ha hb hc hd fun h => hy (by rw [h])]
    · rw [tri h1 h2 (adj_HM.mp h3.symm) (adj_HM.mp h4.symm)]
    · exact (adj_HS h3.symm).elim
    · rw [(adj_Hg.mp h3.symm).2, (adj_Hg.mp h4.symm).2]
    · exact (adj_Hhub h3.symm).elim
  · -- H; H, M
    exfalso
    rcases y with ⟨D, u⟩ | ⟨i, x, e⟩ | i | ⟨D, u⟩ | _
    · obtain ⟨rfl, _⟩ := adj_HH.mp h1; obtain ⟨rfl, _⟩ := adj_HH.mp h3
      exact hy (by rw [tri h1.symm h3.symm (adj_HM.mp h2) (adj_HM.mp h4)])
    · exact adj_MM h4
    · exact adj_HS h3.symm
    · exact adj_Mg h4.symm
    · exact adj_Hhub h3.symm
  · exfalso
    rcases y with ⟨D, u⟩ | ⟨i, x, e⟩ | i | ⟨D, u⟩ | _
    · obtain ⟨rfl, _⟩ := adj_HH.mp h2; obtain ⟨rfl, _⟩ := adj_HH.mp h4
      exact hy (by rw [tri h2.symm h4.symm (adj_HM.mp h1) (adj_HM.mp h3)])
    · exact adj_MM h3
    · exact adj_HS h4.symm
    · exact adj_Mg h3.symm
    · exact adj_Hhub h4.symm
  · -- H; M, M
    rcases y with ⟨D, u⟩ | ⟨i, x, e⟩ | i | ⟨D, u⟩ | _
    · rcases mids hj (adj_HM.mp h1) (adj_HM.mp h3) (adj_HM.mp h2) (adj_HM.mp h4) with ⟨h, h'⟩ | ⟨h, h', h''⟩
      · exact absurd (by rw [h, h']) hy
      · rw [h, h', h'']
    · exact (adj_MM h3).elim
    · have e1 := adj_MS.mp h3.symm; have e2 := adj_MS.mp h4.symm
      subst e1; subst e2
      exact (adj_HM.mp h1).symm.trans (adj_HM.mp h2)
    · exact (adj_Mg h3.symm).elim
    · exact (adj_Mhub h3.symm).elim
  · -- M; H, H
    rcases y with ⟨D, u⟩ | ⟨i', x, e'⟩ | i | ⟨D, u⟩ | _
    · obtain ⟨rfl, _⟩ := adj_HH.mp h3; obtain ⟨rfl, _⟩ := adj_HH.mp h4
      rw [tri h3 h4 (adj_HM.mp h1.symm) (adj_HM.mp h2.symm)]
    · rcases mids hj (adj_HM.mp h1.symm) (adj_HM.mp h2.symm) (adj_HM.mp h3.symm) (adj_HM.mp h4.symm) with ⟨h, h'⟩ | ⟨h, h', h''⟩
      · rw [h, h']
      · exact absurd (by rw [h, h', h'']) hy
    · exact (adj_HS h3.symm).elim
    · rw [(adj_Hg.mp h3.symm).1, (adj_Hg.mp h3.symm).2, (adj_Hg.mp h4.symm).1, (adj_Hg.mp h4.symm).2]
    · exact (adj_Hhub h3.symm).elim
  · exact (adj_MM h2).elim
  · exact (adj_MM h1).elim
  · exact (adj_MM h1).elim

/-- the neighbours of `v` in its copy of `H` -/
def NH (k : ℕ) (B : ZMod q × ZMod q) (v : Pt q) : Finset (Vtx q j) := (range k).image fun i : ℕ => .H B (nx q (i : ZMod q) v)

lemma card_NH (hk : k ≤ q) (B : ZMod q × ZMod q) (v : Pt q) : #(NH (j := j) k B v) = k := by
  unfold NH; rw [card_image_of_injOn, card_range]
  intro a ha b hb h
  simp only [Vtx.H.injEq, true_and] at h
  exact cast_inj hk (by simpa using ha) (by simpa using hb) (nx_inj h)

/-- many good neighbours -/
lemma many (hk : k ≤ q) (hj : j ≤ k) (r : Vtx q j) (hr : Good r) : ∃ N : Finset (Vtx q j), k + j ≤ #N ∧ ∀ x ∈ N, Good x ∧ (Gr q k j).Adj r x := by
  rcases r with ⟨B, v⟩ | ⟨i, x, e⟩ | i | ⟨B, v⟩ | _
  · refine ⟨NH k B v ∪ univ.image (mu B v), ?_, ?_⟩
    · rw [card_union_of_disjoint, card_NH hk, card_image_of_injective, card_univ, Fintype.card_fin]
      · intro a b h; simp only [mu, Vtx.M.injEq] at h; exact h.1
      · rw [disjoint_left]; intro z hz hz'
        obtain ⟨a, -, rfl⟩ := mem_image.mp hz; obtain ⟨b, -, h⟩ := mem_image.mp hz'; simp [mu] at h
    · intro z hz
      rcases mem_union.mp hz with hz | hz <;> obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      · exact ⟨trivial, adj_HH.mpr ⟨rfl, a, by simpa using ha, rfl⟩⟩
      · exact ⟨trivial, adj_Hmu _ _ _⟩
  · let f : Bool × ZMod q → Vtx q j := fun t => .H (t.2, x - t.2 * (i.val : ZMod q)) (if t.1 then (true, e) else nx q (i.val : ZMod q) (true, e))
    refine ⟨univ.image f, ?_, ?_⟩
    · rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_bool, ZMod.card]
      · omega
      · rintro ⟨b, t⟩ ⟨b', t'⟩ h
        simp only [f, Vtx.H.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨h1, -⟩, h2⟩ := h
        cases b <;> cases b' <;> simp_all [nx]
    · intro z hz; obtain ⟨⟨b, t⟩, -, rfl⟩ := mem_image.mp hz
      refine ⟨trivial, (adj_HM.mpr ?_).symm⟩
      simp only [mu, Vtx.M.injEq, true_and]
      refine ⟨by ring, ?_⟩
      cases b
      · simp only [Bool.false_eq_true, if_false]; rw [pe_nx]; simp [pe]
      · simp [pe]
  · exact hr.elim
  · exact hr.elim
  · exact hr.elim

/-- few cops leave some vertex of some `H_B` without a cop on it or next to it -/
lemma start (C : Multiset (Vtx q j)) (hC : C.card + 1 < 2 * q) : ∃ B v, ∀ y ∈ C, y ≠ .H B v ∧ ¬ (Gr q k j).Adj y (.H B v) := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hc : C.toFinset.card < Fintype.card (ZMod q × ZMod q) := by
    rw [Fintype.card_prod, ZMod.card]; have := C.toFinset_card_le; nlinarith
  let b : Vtx q j → ZMod q × ZMod q := fun y => match y with | .H B _ => B | .g B _ => B | _ => 0
  let d : Vtx q j → ZMod q × ZMod q := fun y => match y with | .M _ _ e => e | _ => 0
  have ex : ∀ f : Vtx q j → ZMod q × ZMod q, ∃ B, ∀ y ∈ C, f y ≠ B := fun f => by
    have : ∃ B, B ∉ C.toFinset.image f := by
      by_contra h; push Not at h
      have := card_le_card (fun x _ => h x : (univ : Finset (ZMod q × ZMod q)) ⊆ _); rw [card_univ] at this
      have := this.trans card_image_le; omega
    obtain ⟨B, hB⟩ := this
    exact ⟨B, fun y hy h => hB (mem_image.mpr ⟨y, by simpa using hy, h⟩)⟩
  obtain ⟨B, hB⟩ := ex b; obtain ⟨e, he⟩ := ex d
  refine ⟨B, (true, e), fun y hy => ⟨fun h => hB y hy (by rw [h]), fun h => ?_⟩⟩
  rcases y with ⟨D, u⟩ | ⟨i, x, e'⟩ | i | ⟨D, u⟩ | _
  · exact hB _ hy (adj_HH.mp h).1.symm
  · have := adj_HM.mp h.symm
    simp only [mu, pe, if_true, Vtx.M.injEq, true_and] at this
    exact he _ hy this.2.symm
  · exact adj_HS h.symm
  · exact hB _ hy (adj_Hg.mp h.symm).1.symm
  · exact adj_Hhub h.symm

omit [Fact q.Prime] in
lemma moved [Fact q.Prime] {C C' : Multiset (Vtx q j)} {r : Vtx q j} (h : Moves (Gr q k j) C C') (hr : ∀ y ∈ C, y ≠ r ∧ ¬ (Gr q k j).Adj y r) : r ∉ C' := fun hr' => by
  obtain ⟨y, hy, h'⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr h) hr'
  rcases h' with h' | h'
  · exact (hr y hy).1 h'
  · exact (hr y hy).2 h'

/-- `cc(G) ≥ k + j` -/
theorem lower_att (hk : k ≤ q) (hj : j < k) {m : ℕ} (h : Enough (Gr q k j) true m) : k + j ≤ m := by
  by_contra hm; push Not at hm
  obtain ⟨C, hC, hw⟩ := h
  obtain ⟨B, v, hs⟩ := start (k := k) C (by omega)
  refine robber (G := Gr q k j) (att := true) (fun C r => C.card < k + j ∧ Good r ∧ ∀ y ∈ C, y ≠ r ∧ ¬ (Gr q k j).Adj y r) ?_ C _ (hw (.H B v)) ⟨by omega, trivial, hs⟩
  rintro C C' r ⟨h1, h2, h3⟩ hmv
  have hr := moved hmv h3
  have hc' : C'.card < k + j := by rw [← Multiset.card_eq_card_of_rel hmv]; exact h1
  refine ⟨hr, ?_⟩
  obtain ⟨N, hN, hN'⟩ := many hk hj.le r h2
  classical
  obtain ⟨x, hx, hx'⟩ := free C' N (by omega) (fun y => (N.filter fun x => (Gr q k j).Adj y x) ∪ (if 2 ≤ C'.count y then {y} else ∅)) (fun y hy => by
    have hyr : y ≠ r := fun h => hr (h ▸ hy)
    have a1 : #(N.filter fun x => (Gr q k j).Adj y x) ≤ 1 := card_le_one.mpr fun x hx x' hx' => by
      simp only [mem_filter] at hx hx'
      exact noC4 (by omega) h2 (hN' x hx.1).1 (hN' x' hx'.1).1 hyr (hN' x hx.1).2 (hN' x' hx'.1).2 hx.2 hx'.2
    have a2 := Multiset.one_le_count_iff_mem.mpr hy
    refine (card_union_le _ _).trans ?_
    split_ifs
    · rw [card_singleton]; omega
    · rw [card_empty]; omega)
  refine ⟨x, Or.inr (hN' x hx).2, lt_of_le_of_lt (Multiset.card_le_card (Multiset.erase_le _ _)) hc', (hN' x hx).1, fun y hy => ?_⟩
  change y ∈ C'.erase x at hy
  have hyC := Multiset.mem_of_mem_erase hy
  have := hx' y hyC
  simp only [mem_union, mem_filter, hx, true_and, not_or] at this
  refine ⟨?_, this.1⟩
  rintro rfl
  have h2 : 2 ≤ C'.count y := by
    have := Multiset.one_le_count_iff_mem.mpr hy; rw [Multiset.count_erase_self] at this; omega
  rw [if_pos h2] at this; exact this.2 (mem_singleton_self y)

/-- `c(G) ≥ k` -/
theorem lower_ord (hk : k ≤ q) (hj : j < k) {m : ℕ} (h : Enough (Gr q k j) false m) : k ≤ m := by
  by_contra hm; push Not at hm
  obtain ⟨C, hC, hw⟩ := h
  obtain ⟨B, v, hs⟩ := start (k := k) C (by omega)
  refine robber (G := Gr q k j) (att := false) (fun C r => C.card < k ∧ (∃ B v, r = .H B v) ∧ ∀ y ∈ C, y ≠ r ∧ ¬ (Gr q k j).Adj y r) ?_ C _ (hw (.H B v)) ⟨by omega, ⟨B, v, rfl⟩, hs⟩
  rintro C C' r ⟨h1, ⟨B, v, rfl⟩, h3⟩ hmv
  have hr := moved hmv h3
  have hc' : C'.card < k := by rw [← Multiset.card_eq_card_of_rel hmv]; exact h1
  refine ⟨hr, ?_⟩
  have hN : ∀ x ∈ NH (j := j) k B v, ∃ i < k, x = .H B (nx q (i : ZMod q) v) := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact ⟨i, by simpa using hi, rfl⟩
  have hadj : ∀ x ∈ NH (j := j) k B v, Good x ∧ (Gr q k j).Adj (.H B v) x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := hN x hx; exact ⟨trivial, adj_HH.mpr ⟨rfl, i, hi, rfl⟩⟩
  have ind : ∀ x ∈ NH (j := j) k B v, ∀ x' ∈ NH (j := j) k B v, ¬ (Gr q k j).Adj x x' := fun x hx x' hx' h => by
    obtain ⟨i, _, rfl⟩ := hN x hx; obtain ⟨i', _, rfl⟩ := hN x' hx'
    obtain ⟨-, a, -, ha⟩ := adj_HH.mp h
    exact no_tri rfl ha.symm
  classical
  obtain ⟨x, hx, hx'⟩ := free C' (NH k B v) (by rw [card_NH hk]; omega) (fun y => (NH k B v).filter fun x => y = x ∨ (Gr q k j).Adj y x) (fun y hy => by
    have hyr : y ≠ .H B v := fun h => hr (h ▸ hy)
    refine le_trans (card_le_one.mpr fun x hx x' hx' => ?_) (Multiset.one_le_count_iff_mem.mpr hy)
    simp only [mem_filter] at hx hx'
    obtain ⟨a1, a2⟩ := hx; obtain ⟨b1, b2⟩ := hx'
    rcases a2 with rfl | a2 <;> rcases b2 with rfl | b2
    · rfl
    · exact (ind _ a1 _ b1 b2).elim
    · exact (ind _ b1 _ a1 a2).elim
    · exact noC4 (by omega) (show Good (.H B v) from trivial) (hadj x a1).1 (hadj x' b1).1 hyr (hadj x a1).2 (hadj x' b1).2 a2 b2)
  obtain ⟨i, hi, e⟩ := hN x hx
  refine ⟨x, Or.inr (hadj x hx).2, hc', ⟨B, _, e⟩, fun y hy => ?_⟩
  have := hx' y hy
  simp only [mem_filter, hx, true_and, not_or] at this
  exact this

/-! ### The cops' side -/

/-- the cops: `w` of them for each colour `i < j`, and one for each colour from `j` to `k - 1` -/
abbrev Ix (k j w : ℕ) := (Fin j × Fin w) ⊕ Fin (k - j)

lemma moves_map {ι : Type*} {V : Type*} {G : SimpleGraph V} (s : Multiset ι) (f f' : ι → V) (h : ∀ t, f t = f' t ∨ G.Adj (f t) (f' t)) : Moves G (s.map f) (s.map f') := by
  unfold Moves; rw [Multiset.rel_map]; exact Multiset.rel_refl_of_refl_on fun t _ => h t

/-- two cops on `y`, or one cop and no attack: one is left there after the robber has come -/
lemma two_left {ι V : Type*} [Fintype ι] [DecidableEq V] {att : Bool} (f : ι → V) {y : V} {t t' : ι} (h : f t = y) (h' : f t' = y) (hw : att = true → t ≠ t') :
    y ∈ left att ((univ : Finset ι).val.map f) y := by
  classical
  unfold left; split_ifs with ha
  · rw [← Multiset.one_le_count_iff_mem, Multiset.count_erase_self, Multiset.count_map]
    have : 1 < #(univ.filter fun a => y = f a) := one_lt_card.mpr ⟨t, by simp [h], t', by simp [h'], hw ha⟩
    change 1 ≤ #(univ.filter fun a => y = f a) - 1; omega
  · exact Multiset.mem_map.mpr ⟨t, by simp, h⟩

theorem upper (hj0 : 0 < j) (hj : j < k) {att : Bool} {w : ℕ} (hw0 : 0 < w) (hw : att = true → 2 ≤ w) : Enough (Gr q k j) att (j * w + (k - j)) := by
  set U : Multiset (Ix k j w) := (univ : Finset (Ix k j w)).val with hU
  have mem : ∀ (f : Ix k j w → Vtx q j) t, f t ∈ U.map f := fun f t => Multiset.mem_map.mpr ⟨t, by simp [hU], rfl⟩
  let i0 : Fin j := ⟨0, hj0⟩
  let w0 : Fin w := ⟨0, hw0⟩
  let l0 : Fin (k - j) := ⟨0, by omega⟩
  -- the second index of a pair of cops
  obtain ⟨w1, hw1⟩ : ∃ w1 : Fin w, att = true → w0 ≠ w1 := by
    by_cases h : att = true
    · exact ⟨⟨1, hw h⟩, fun _ h' => by have := congrArg Fin.val h'; simp [w0] at this⟩
    · exact ⟨w0, fun h' => absurd h' h⟩
  let f0 : Ix k j w → Vtx q j := Sum.elim (fun t => .S t.1) (fun _ => .hub)
  refine ⟨U.map f0, by rw [Multiset.card_map, hU]; change Fintype.card (Ix k j w) = _; simp, fun r => ?_⟩
  rcases r with ⟨B, v⟩ | ⟨i, x, e⟩ | i | ⟨B, v⟩ | _
  · let f1 : Ix k j w → Vtx q j := Sum.elim (fun t => mu B v t.1) (fun l => .g B (nx q ((j + l.val : ℕ) : ZMod q) v))
    refine Win.step (C' := U.map f1) (moves_map _ _ _ ?_) ?_ ?_
    · rintro (t | l)
      · exact Or.inr (adj_MS.mpr rfl).symm
      · exact Or.inr (adj_ghub _ _).symm
    · intro h; obtain ⟨t, -, ht⟩ := Multiset.mem_map.mp h
      rcases t with t | l <;> simp [f1, mu] at ht
    · intro r' hr'
      have stay : Win (Gr q k j) att (left att (U.map f1) (.H B v)) (.H B v) :=
        catch1 (mem_left (mem f1 (Sum.inl (i0, w0))) (by simp [f1, mu])) (Or.inr (adj_Hmu _ _ _).symm)
      rcases hr' with rfl | hr'
      · exact stay
      rcases r' with ⟨B', v'⟩ | ⟨i, x, e⟩ | i | ⟨B', v'⟩ | _
      · obtain ⟨rfl, i, hi, rfl⟩ := adj_HH.mp hr'
        by_cases hij : i < j
        · refine catch1 (mem_left (mem f1 (Sum.inl (⟨i, hij⟩, w0))) (by simp [f1, mu])) (Or.inr ?_)
          have := adj_Hmu (k := k) B' (nx q (i : ZMod q) v) (⟨i, hij⟩ : Fin j)
          unfold mu at this; rw [pe_nx] at this; exact this.symm
        · refine catch1 (mem_left (mem f1 (Sum.inr ⟨i - j, by omega⟩)) (by simp [f1])) (Or.inr ?_)
          have : j + (i - j) = i := by omega
          simp only [f1, Sum.elim_inr, this]
          exact (adj_Hg.mpr ⟨rfl, rfl⟩).symm
      · have e1 := adj_HM.mp hr'
        exact catch1 (two_left f1 (t := Sum.inl (i, w0)) (t' := Sum.inl (i, w1)) e1 e1 fun h h' => hw1 h (by simpa using h')) (Or.inl rfl)
      · exact (adj_HS hr').elim
      · obtain ⟨rfl, rfl⟩ := adj_Hg.mp hr'
        have hg : (Vtx.g B v : Vtx q j) ∉ U.map f1 := fun h => by
          obtain ⟨t, -, ht⟩ := Multiset.mem_map.mp h
          rcases t with t | l
          · simp [f1, mu] at ht
          · simp only [f1, Sum.elim_inr, Vtx.g.injEq, true_and] at ht; exact nx_ne _ _ ht
        have hl : left att (U.map f1) (.g B v) = U.map f1 := by
          unfold left; split_ifs
          · exact Multiset.erase_of_notMem hg
          · rfl
        rw [hl]
        let f2 : Ix k j w → Vtx q j := Sum.elim (fun t => if t.1 = i0 then .H B v else mu B v t.1) (fun l => .g B (nx q ((j + l.val : ℕ) : ZMod q) v))
        have f20 : ∀ w', f2 (Sum.inl (i0, w')) = .H B v := fun w' => by simp [f2]
        refine Win.step (C' := U.map f2) (moves_map _ _ _ ?_) ?_ ?_
        · rintro (t | l)
          · by_cases h : t.1 = i0
            · right; simp only [f1, f2, Sum.elim_inl, if_pos h]; exact (adj_Hmu _ _ _).symm
            · left; simp only [f1, f2, Sum.elim_inl, if_neg h]
          · exact Or.inl rfl
        · intro h; obtain ⟨t, -, ht⟩ := Multiset.mem_map.mp h
          rcases t with t | l
          · simp only [f2, Sum.elim_inl] at ht; split_ifs at ht <;> simp [mu] at ht
          · simp only [f2, Sum.elim_inr, Vtx.g.injEq, true_and] at ht; exact nx_ne _ _ ht
        · intro r' hr'
          rcases hr' with rfl | hr'
          · exact catch1 (mem_left (f20 w0 ▸ mem f2 (Sum.inl (i0, w0))) (by simp)) (Or.inr (adj_Hg.mpr ⟨rfl, rfl⟩))
          rcases r' with ⟨B', v'⟩ | ⟨i, x, e⟩ | i | ⟨B', v'⟩ | _
          · obtain ⟨rfl, rfl⟩ := adj_Hg.mp hr'.symm
            exact catch1 (two_left f2 (f20 w0) (f20 w1) fun h h' => hw1 h (by simpa using h')) (Or.inl rfl)
          · exact (adj_Mg hr'.symm).elim
          · exact (adj_gS hr').elim
          · exact (adj_gg hr').elim
          · exact catch1 (mem_left (mem f2 (Sum.inr l0)) (by simp [f2])) (Or.inr (adj_ghub _ _))
      · exact (adj_Hhub hr').elim
  · exact catch1 (mem f0 (Sum.inl (i, w0))) (Or.inr (adj_MS.mpr rfl).symm)
  · exact catch1 (mem f0 (Sum.inl (i, w0))) (Or.inl rfl)
  · exact catch1 (mem f0 (Sum.inr l0)) (Or.inr (adj_ghub _ _).symm)
  · exact catch1 (mem f0 (Sum.inr l0)) (Or.inl rfl)

end Graph

/-- **Main theorem.** For all `1 ≤ j < k` there is a finite connected graph with `c(G) = k` and `cc(G) = k + j`. -/
theorem main {k j : ℕ} (hj0 : 0 < j) (hj : j < k) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
    G.Connected ∧ IsCopNumber G false k ∧ IsCopNumber G true (k + j) := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes k
  haveI : Fact q.Prime := ⟨hp⟩
  refine ⟨Vtx q j, inferInstance, inferInstance, Gr q k j, connected, ⟨?_, fun m hm => lower_ord hq hj hm⟩, ⟨?_, fun m hm => lower_att hq hj hm⟩⟩
  · have := upper (q := q) hj0 hj (att := false) (w := 1) (by norm_num) (by simp)
    rwa [show j * 1 + (k - j) = k by omega] at this
  · have := upper (q := q) hj0 hj (att := true) (w := 2) (by norm_num) (by simp)
    rwa [show j * 2 + (k - j) = k + j by omega] at this

/-! ### The set of ratios -/

/-- all ratios `cc(G)/c(G)` of finite connected graphs -/
def Ratios : Set ℚ := {x | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (c cc : ℕ),
  G.Connected ∧ IsCopNumber G false c ∧ IsCopNumber G true cc ∧ x = cc / c}

/-- ratio 1: a single vertex -/
lemma ratio_one : (1 : ℚ) ∈ Ratios := by
  have h : ∀ att, IsCopNumber (⊥ : SimpleGraph Unit) att 1 := fun att =>
    ⟨⟨{()}, rfl, fun r => catch1 (y := ()) (by simp) (Or.inl rfl)⟩, fun m hm => pos_of_enough hm⟩
  exact ⟨Unit, inferInstance, inferInstance, ⊥, 1, 1, ⟨fun _ _ => SimpleGraph.Reachable.refl _⟩, h _, h _, by norm_num⟩

/-- ratio 2: the path with four vertices -/
lemma ratio_two : (2 : ℚ) ∈ Ratios := by
  have hc : IsCopNumber (SimpleGraph.pathGraph 4) false 1 := by
    refine ⟨⟨{1}, rfl, fun r => ?_⟩, fun m hm => pos_of_enough hm⟩
    have a : ∀ i j : Fin 4, (SimpleGraph.pathGraph 4).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := fun i j => SimpleGraph.pathGraph_adj
    fin_cases r
    · exact catch1 (y := 1) (by simp) (Or.inr (by rw [a]; decide))
    · exact catch1 (y := 1) (by simp) (Or.inl rfl)
    · exact catch1 (y := 1) (by simp) (Or.inr (by rw [a]; decide))
    · refine Win.step (C' := {2}) (Multiset.rel_cons_left.mpr ⟨2, 0, Or.inr (by rw [a]; decide), Multiset.Rel.zero, rfl⟩) (by decide) fun r' hr => ?_
      refine catch1 (y := 2) (by simp [left]) ?_
      rcases hr with rfl | hr
      · right; rw [a]; decide
      · left; rw [a] at hr; ext; change 3 + 1 = _ ∨ _ + 1 = 3 at hr; change 2 = _; omega
  have hcc : IsCopNumber (SimpleGraph.pathGraph 4) true 2 := by
    refine ⟨?_, fun m hm => ?_⟩
    · obtain ⟨C, h, h'⟩ := hc.1; exact ⟨C + C, by rw [Multiset.card_add, h], fun r => win_double (h' r)⟩
    · have h1 := pos_of_enough hm
      by_contra hlt; push Not at hlt
      obtain ⟨C, h2, h3⟩ := hm
      obtain ⟨y, rfl⟩ := Multiset.card_eq_one.mp (show C.card = 1 by omega)
      obtain ⟨r, hr, hr'⟩ : ∃ r : Fin 4, y ≠ r ∧ ¬ (SimpleGraph.pathGraph 4).Adj y r := by
        simp only [SimpleGraph.pathGraph_adj]; clear h2 h3; revert y; decide
      refine robber (G := SimpleGraph.pathGraph 4) (att := true) (fun C r => C = 0 ∨ ∃ y, C = {y} ∧ y ≠ r ∧ ¬ (SimpleGraph.pathGraph 4).Adj y r) ?_ {y} r (h3 r) (Or.inr ⟨y, rfl, hr, hr'⟩)
      rintro C C' r (rfl | ⟨y, rfl, h4, h5⟩) hm
      · have : C' = 0 := Multiset.rel_zero_left.mp hm
        subst this; exact ⟨by simp, r, Or.inl rfl, Or.inl (by simp [left])⟩
      · obtain ⟨z, D, hz, hD, rfl⟩ := Multiset.rel_cons_left.mp hm
        have : D = 0 := Multiset.rel_zero_left.mp hD
        subst this
        have hzr : z ≠ r := by rintro rfl; exact hz.elim h4 h5
        refine ⟨by simpa using hzr.symm, ?_⟩
        by_cases hadj : (SimpleGraph.pathGraph 4).Adj r z
        · exact ⟨z, Or.inr hadj, Or.inl (by simp [left])⟩
        · refine ⟨r, Or.inl rfl, Or.inr ⟨z, ?_, hzr, fun h => hadj h.symm⟩⟩
          simp only [left, if_true]; exact Multiset.erase_of_notMem (by simpa using hzr.symm)
  exact ⟨Fin 4, inferInstance, inferInstance, SimpleGraph.pathGraph 4, 1, 2, SimpleGraph.pathGraph_connected 3, hc, hcc, by norm_num⟩

/-- **The ratios `cc(G)/c(G)` are exactly the rational numbers in `[1, 2]`.** -/
theorem ratios : Ratios = Set.Icc 1 2 := by
  ext x; constructor
  · rintro ⟨V, _, _, G, c, cc, hG, h1, h2, rfl⟩
    obtain ⟨a, b⟩ := le_and_le h1 h2
    haveI := hG.nonempty
    have hc : (0 : ℚ) < c := by exact_mod_cast pos_of_enough h1.1
    rw [Set.mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc]
    exact ⟨by rw [one_mul]; exact_mod_cast a, by exact_mod_cast b⟩
  · rintro ⟨h1, h2⟩
    rcases h1.eq_or_lt with rfl | h1
    · exact ratio_one
    rcases h2.eq_or_lt with rfl | h2
    · exact ratio_two
    have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
    have e : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have h3 : (x.den : ℤ) < x.num := by have : (x.den : ℚ) < x.num := by rw [e]; nlinarith
                                        exact_mod_cast this
    have h4 : x.num < 2 * (x.den : ℤ) := by have : (x.num : ℚ) < 2 * x.den := by rw [e]; nlinarith
                                            exact_mod_cast this
    obtain ⟨V, i1, i2, G, hG, h5, h6⟩ := main (k := x.den) (j := x.num.toNat - x.den) (by omega) (by omega)
    refine ⟨V, i1, i2, G, _, _, hG, h5, h6, ?_⟩
    have : ((x.den + (x.num.toNat - x.den) : ℕ) : ℚ) = x.num := by
      have : ((x.den + (x.num.toNat - x.den) : ℕ) : ℤ) = x.num := by omega
      exact_mod_cast this
    rw [this]; exact (Rat.num_div_den x).symm

/-- the set of ratios is dense in `[1, 2]` (the original question) -/
theorem closure_ratios : closure ((fun x : ℚ => (x : ℝ)) '' Ratios) = Set.Icc 1 2 := by
  rw [ratios]
  apply subset_antisymm
  · refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    have h1' : (1 : ℝ) ≤ x := by exact_mod_cast h1
    have h2' : (x : ℝ) ≤ 2 := by exact_mod_cast h2
    exact ⟨h1', h2'⟩
  · rw [← closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
    refine closure_minimal (fun y hy => ?_) isClosed_closure
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨z, h1, h2⟩ := exists_rat_btwn (show max 1 (y - ε) < y from max_lt hy.1 (by linarith))
    have h3 := (max_lt_iff.mp h1)
    refine ⟨z, ⟨z, ⟨by have := h3.1.le; exact_mod_cast this, by have := (h2.trans hy.2).le; exact_mod_cast this⟩, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [h3.2]

end Cops

#print axioms Cops.main
#print axioms Cops.ratios
#print axioms Cops.closure_ratios
#print axioms Cops.le_and_le
