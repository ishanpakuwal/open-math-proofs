import Mathlib

/-!
Kashiwabara, "Scheduling partial round robin tournaments subject to home away
pattern sets" (EJC 16 (2009) R55, arXiv 0809.3682), Section 5:
"We do not know whether there exists a cubic graph without a Petersen minor
that is not B-factorizable."

We give one: a cubic graph `G` on 10 vertices with no Petersen minor that is
not B-factorizable (Definition 4 of the paper).
-/

namespace BFact

abbrev V := Fin 10

/-- coordinates `K ∪ C`: pairs of teams, and equal partitions.  An equal
partition `{H, A}` is stored as the half that contains team `0`. -/
abbrev Idx := Sym2 V ⊕ Finset V

/-- `c` stores an equal partition `{c, cᶜ}` (normalised by `0 ∈ c`). -/
def IsEqPart (c : Finset V) : Prop := c.card = 5 ∧ (0 : V) ∈ c

/-- the pair `e` has one team in `H = c` and the other in `A = cᶜ`. -/
def cross (c : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun a b => xor (decide (a ∈ c)) (decide (b ∈ c)), fun a b => Bool.xor_comm _ _⟩

/-- `q` is a perfect matching of `K_V` all of whose edges join `H` and `A`. -/
def IsPM (c : Finset V) (q : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ q, cross c e = true) ∧ ∀ u : V, (q.filter (fun e => u ∈ e)).card = 1

def ind {α : Type*} [DecidableEq α] (s : Finset α) (a : α) : ℕ := if a ∈ s then 1 else 0

/-- the vector of `PM(V)` given by a matching `q` and an equal partition `c`. -/
def pmVec (q : Finset (Sym2 V)) (c : Finset V) : Idx → ℕ
  | .inl e => ind q e
  | .inr c' => ind {c} c'

def PM : Set (Idx → ℕ) := {f | ∃ q c, IsEqPart c ∧ IsPM c q ∧ f = pmVec q c}

/-- `N(PM(V))`: nonnegative integral combinations. -/
def N : AddSubmonoid (Idx → ℕ) := AddSubmonoid.closure PM

/-- `N̄(PM(V))`: vectors some positive multiple of which lies in `N(PM(V))`. -/
def Nbar : Set (Idx → ℕ) := {v | ∃ k : ℕ, 1 ≤ k ∧ k • v ∈ N}

open Classical in
/-- Definition 4: a regular graph is B-factorizable if every `v ∈ N̄(PM(V))`
with `v|_K = χ_E` lies in `N(PM(V))`. -/
def BFactorizable (G : SimpleGraph V) : Prop :=
  ∀ v ∈ Nbar, (∀ e : Sym2 V, v (.inl e) = if e ∈ G.edgeSet then 1 else 0) → v ∈ N

/-! ### The graph -/

def Eset : Finset (Sym2 V) :=
  {s(0,4), s(0,6), s(0,7), s(1,5), s(1,7), s(1,8), s(2,5), s(2,8), s(2,9),
   s(3,7), s(3,8), s(3,9), s(4,6), s(4,9), s(5,6)}

def G : SimpleGraph V := SimpleGraph.fromEdgeSet (Eset : Set (Sym2 V))

instance : DecidableRel G.Adj := fun a b => by
  unfold G; simp only [SimpleGraph.fromEdgeSet_adj]; infer_instance

lemma edgeSet_G : G.edgeSet = (Eset : Set (Sym2 V)) := by
  unfold G; rw [SimpleGraph.edgeSet_fromEdgeSet]
  have hd : ∀ e ∈ Eset, ¬ e.IsDiag := by decide
  ext e
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, hd e h⟩

theorem G_cubic : G.IsRegularOfDegree 3 := by
  intro v; revert v; decide

/-! ### The HAP table and the vector `v` -/

def D0 : Finset V := {0,5,7,8,9}
def D1 : Finset V := {0,2,3,6,8}
def D2 : Finset V := {0,1,2,4,8}

def v0 : Idx → ℕ
  | .inl e => ind Eset e
  | .inr c => ind {D0, D1, D2} c

/-! ### `2 v ∈ N(PM(V))`: a double covering -/

def m01 : Finset (Sym2 V) := {s(0,4), s(1,7), s(2,8), s(3,9), s(5,6)}
def m02 : Finset (Sym2 V) := {s(0,6), s(1,5), s(2,8), s(3,7), s(4,9)}
def m11 : Finset (Sym2 V) := {s(0,4), s(1,8), s(2,9), s(3,7), s(5,6)}
def m12 : Finset (Sym2 V) := {s(0,7), s(1,8), s(2,5), s(3,9), s(4,6)}
def m21 : Finset (Sym2 V) := {s(0,6), s(1,7), s(2,5), s(3,8), s(4,9)}
def m22 : Finset (Sym2 V) := {s(0,7), s(1,5), s(2,9), s(3,8), s(4,6)}

lemma pm_mem {q c} (hc : IsEqPart c) (hq : IsPM c q) : pmVec q c ∈ N :=
  AddSubmonoid.subset_closure ⟨q, c, hc, hq, rfl⟩

lemma two_v0 : 2 • v0 = pmVec m01 D0 + pmVec m02 D0 + pmVec m11 D1 + pmVec m12 D1
    + pmVec m21 D2 + pmVec m22 D2 := by
  funext i
  cases i with
  | inl e =>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0, pmVec]
    revert e; decide
  | inr c =>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0, pmVec, ind,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : c = D0
    · subst h0; simp only [D0, D1, D2]; decide
    by_cases h1 : c = D1
    · subst h1; simp only [D0, D1, D2]; decide
    by_cases h2 : c = D2
    · subst h2; simp only [D0, D1, D2]; decide
    simp [h0, h1, h2]

theorem v0_mem_Nbar : v0 ∈ Nbar := by
  refine ⟨2, le_refl _ |>.trans' (by norm_num), ?_⟩
  rw [two_v0]
  have e0 : IsEqPart D0 := by unfold IsEqPart; decide
  have e1 : IsEqPart D1 := by unfold IsEqPart; decide
  have e2 : IsEqPart D2 := by unfold IsEqPart; decide
  refine N.add_mem (N.add_mem (N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_) ?_) ?_ <;>
    apply pm_mem <;> first | assumption | (unfold IsPM; decide)

/-! ### `v ∉ N(PM(V))`: no compatible 3-edge-colouring -/

lemma card_filter_eq_sum {q : Finset (Sym2 V)} (hq : q ⊆ Eset) (u : V) :
    (q.filter (fun e => u ∈ e)).card = ∑ e ∈ Eset, if u ∈ e then ind q e else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_subset hq]
  · apply Finset.sum_congr rfl; intro e he; simp [ind, he]
  · intro e _ he; simp [ind, he]

set_option maxHeartbeats 4000000 in
lemma vtx {c : Finset V} {q : Finset (Sym2 V)} (hq : IsPM c q) (hs : q ⊆ Eset) (u : V)
    (a b d : Sym2 V) (hT : Eset.filter (fun e => u ∈ e) = {a, b, d})
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : ind q a + ind q b + ind q d = 1 := by
  have h1 := hq.2 u
  have : q.filter (fun e => u ∈ e) = ({a, b, d} : Finset (Sym2 V)).filter (· ∈ q) := by
    rw [← hT]; ext e; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h, hu⟩; exact ⟨⟨hs h, hu⟩, h⟩
    · rintro ⟨⟨_, hu⟩, h⟩; exact ⟨h, hu⟩
  rw [this, Finset.card_filter, Finset.sum_insert (by simp [hab, had]),
    Finset.sum_insert (by simp [hbd]), Finset.sum_singleton] at h1
  simp only [ind]; omega

set_option maxHeartbeats 4000000 in
lemma noColour (q0 q1 q2 : Finset (Sym2 V)) (h0 : IsPM D0 q0) (h1 : IsPM D1 q1)
    (h2 : IsPM D2 q2) (hs : ∀ e, ind Eset e = ind q0 e + ind q1 e + ind q2 e) : False := by
  have sub : ∀ q : Finset (Sym2 V), (∀ e, ind q e ≤ ind Eset e) → q ⊆ Eset := by
    intro q h e he
    have := h e; by_contra hn; simp [ind, he, hn] at this
  have s0 := sub q0 (fun e => by have := hs e; omega)
  have s1 := sub q1 (fun e => by have := hs e; omega)
  have s2 := sub q2 (fun e => by have := hs e; omega)
  have nc : ∀ {c q} (_ : IsPM c q) (e : Sym2 V), cross c e = false → ind q e = 0 := by
    intro c q hq e he
    simp only [ind]; split_ifs with h
    · have := hq.1 e h; simp_all
    · rfl
  have b0 := nc h0; have b1 := nc h1; have b2 := nc h2
  have E : ∀ e ∈ Eset, ind q0 e + ind q1 e + ind q2 e = 1 := by
    intro e he; rw [← hs]; simp [ind, he]
  simp only [Eset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at E
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15⟩ := E
  have v0_0 := vtx h0 s0 0 s(0,4) s(0,6) s(0,7) (by decide) (by decide) (by decide) (by decide)
  have v0_1 := vtx h0 s0 1 s(1,5) s(1,7) s(1,8) (by decide) (by decide) (by decide) (by decide)
  have v0_2 := vtx h0 s0 2 s(2,5) s(2,8) s(2,9) (by decide) (by decide) (by decide) (by decide)
  have v0_3 := vtx h0 s0 3 s(3,7) s(3,8) s(3,9) (by decide) (by decide) (by decide) (by decide)
  have v0_4 := vtx h0 s0 4 s(0,4) s(4,6) s(4,9) (by decide) (by decide) (by decide) (by decide)
  have v0_5 := vtx h0 s0 5 s(1,5) s(2,5) s(5,6) (by decide) (by decide) (by decide) (by decide)
  have v0_6 := vtx h0 s0 6 s(0,6) s(4,6) s(5,6) (by decide) (by decide) (by decide) (by decide)
  have v0_7 := vtx h0 s0 7 s(0,7) s(1,7) s(3,7) (by decide) (by decide) (by decide) (by decide)
  have v0_8 := vtx h0 s0 8 s(1,8) s(2,8) s(3,8) (by decide) (by decide) (by decide) (by decide)
  have v0_9 := vtx h0 s0 9 s(2,9) s(3,9) s(4,9) (by decide) (by decide) (by decide) (by decide)
  have v1_0 := vtx h1 s1 0 s(0,4) s(0,6) s(0,7) (by decide) (by decide) (by decide) (by decide)
  have v1_1 := vtx h1 s1 1 s(1,5) s(1,7) s(1,8) (by decide) (by decide) (by decide) (by decide)
  have v1_2 := vtx h1 s1 2 s(2,5) s(2,8) s(2,9) (by decide) (by decide) (by decide) (by decide)
  have v1_3 := vtx h1 s1 3 s(3,7) s(3,8) s(3,9) (by decide) (by decide) (by decide) (by decide)
  have v1_4 := vtx h1 s1 4 s(0,4) s(4,6) s(4,9) (by decide) (by decide) (by decide) (by decide)
  have v1_5 := vtx h1 s1 5 s(1,5) s(2,5) s(5,6) (by decide) (by decide) (by decide) (by decide)
  have v1_6 := vtx h1 s1 6 s(0,6) s(4,6) s(5,6) (by decide) (by decide) (by decide) (by decide)
  have v1_7 := vtx h1 s1 7 s(0,7) s(1,7) s(3,7) (by decide) (by decide) (by decide) (by decide)
  have v1_8 := vtx h1 s1 8 s(1,8) s(2,8) s(3,8) (by decide) (by decide) (by decide) (by decide)
  have v1_9 := vtx h1 s1 9 s(2,9) s(3,9) s(4,9) (by decide) (by decide) (by decide) (by decide)
  have v2_0 := vtx h2 s2 0 s(0,4) s(0,6) s(0,7) (by decide) (by decide) (by decide) (by decide)
  have v2_1 := vtx h2 s2 1 s(1,5) s(1,7) s(1,8) (by decide) (by decide) (by decide) (by decide)
  have v2_2 := vtx h2 s2 2 s(2,5) s(2,8) s(2,9) (by decide) (by decide) (by decide) (by decide)
  have v2_3 := vtx h2 s2 3 s(3,7) s(3,8) s(3,9) (by decide) (by decide) (by decide) (by decide)
  have v2_4 := vtx h2 s2 4 s(0,4) s(4,6) s(4,9) (by decide) (by decide) (by decide) (by decide)
  have v2_5 := vtx h2 s2 5 s(1,5) s(2,5) s(5,6) (by decide) (by decide) (by decide) (by decide)
  have v2_6 := vtx h2 s2 6 s(0,6) s(4,6) s(5,6) (by decide) (by decide) (by decide) (by decide)
  have v2_7 := vtx h2 s2 7 s(0,7) s(1,7) s(3,7) (by decide) (by decide) (by decide) (by decide)
  have v2_8 := vtx h2 s2 8 s(1,8) s(2,8) s(3,8) (by decide) (by decide) (by decide) (by decide)
  have v2_9 := vtx h2 s2 9 s(2,9) s(3,9) s(4,9) (by decide) (by decide) (by decide) (by decide)
  have c07 := b0 s(0,7) (by decide); have c46 := b0 s(4,6) (by decide)
  have d06 := b1 s(0,6) (by decide); have d15 := b1 s(1,5) (by decide)
  have d17 := b1 s(1,7) (by decide); have d28 := b1 s(2,8) (by decide)
  have d38 := b1 s(3,8) (by decide); have d49 := b1 s(4,9) (by decide)
  have f04 := b2 s(0,4) (by decide); have f18 := b2 s(1,8) (by decide)
  have f28 := b2 s(2,8) (by decide); have f37 := b2 s(3,7) (by decide)
  have f39 := b2 s(3,9) (by decide); have f56 := b2 s(5,6) (by decide)
  omega

theorem v0_not_mem_N : v0 ∉ N := by
  intro hv
  obtain ⟨s, hsP, hsum⟩ := AddSubmonoid.exists_multiset_of_mem_closure hv
  -- count partition coordinates
  let L : (Idx → ℕ) →+ ℕ :=
    { toFun := fun g => ∑ c : Finset V, g (.inr c)
      map_zero' := by simp
      map_add' := by intro f g; simp [Finset.sum_add_distrib] }
  have hL : ∀ g ∈ s, L g = 1 := by
    intro g hg
    obtain ⟨q, c, -, -, rfl⟩ := hsP g hg
    simp [L, pmVec, ind]
  have hcard : s.card = 3 := by
    have h1 : L s.sum = (s.map L).sum := map_multiset_sum L s
    rw [Multiset.map_congr rfl hL, Multiset.map_const', Multiset.sum_replicate,
      smul_eq_mul, mul_one, hsum] at h1
    rw [← h1]
    simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, v0, ind]
    rw [Finset.sum_boole]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
    decide
  obtain ⟨g0, g1, g2, rfl⟩ := Multiset.card_eq_three.mp hcard
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  obtain ⟨q0, c0, ec0, p0, rfl⟩ := hsP g0 (by simp)
  obtain ⟨q1, c1, ec1, p1, rfl⟩ := hsP g1 (by simp)
  obtain ⟨q2, c2, ec2, p2, rfl⟩ := hsP g2 (by simp)
  have hC : ∀ c, ind {D0, D1, D2} c = ind {c0} c + ind {c1} c + ind {c2} c := by
    intro c; have := congrFun hsum (.inr c); simp only [Pi.add_apply, pmVec, v0] at this
    omega
  have hE : ∀ e, ind Eset e = ind q0 e + ind q1 e + ind q2 e := by
    intro e; have := congrFun hsum (.inl e); simp only [Pi.add_apply, pmVec, v0] at this
    omega
  have ipos : ∀ {S : Finset (Finset V)} {a}, 1 ≤ ind S a → a ∈ S := by
    intro S a h; by_contra hn; simp [ind, hn] at h
  have ione : ∀ a : Finset V, ind {a} a = 1 := by intro a; simp [ind]
  have m0 : c0 ∈ ({D0, D1, D2} : Finset (Finset V)) := ipos (by rw [hC]; have := ione c0; omega)
  have m1 : c1 ∈ ({D0, D1, D2} : Finset (Finset V)) := ipos (by rw [hC]; have := ione c1; omega)
  have m2 : c2 ∈ ({D0, D1, D2} : Finset (Finset V)) := ipos (by rw [hC]; have := ione c2; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1 m2
  have n01 : D0 ≠ D1 := by decide
  have n02 : D0 ≠ D2 := by decide
  have n12 : D1 ≠ D2 := by decide
  have k0 := hC D0; have k1 := hC D1; have k2 := hC D2
  rcases m0 with rfl | rfl | rfl <;>
  rcases m1 with rfl | rfl | rfl <;>
  rcases m2 with rfl | rfl | rfl <;>
  simp [ind, n01, n02, n12, n01.symm, n02.symm, n12.symm] at k0 k1 k2 <;>
  first
  | exact noColour q0 q1 q2 p0 p1 p2 (fun e => by have := hE e; omega)
  | exact noColour q0 q2 q1 p0 p2 p1 (fun e => by have := hE e; omega)
  | exact noColour q1 q0 q2 p1 p0 p2 (fun e => by have := hE e; omega)
  | exact noColour q1 q2 q0 p1 p2 p0 (fun e => by have := hE e; omega)
  | exact noColour q2 q0 q1 p2 p0 p1 (fun e => by have := hE e; omega)
  | exact noColour q2 q1 q0 p2 p1 p0 (fun e => by have := hE e; omega)

theorem G_not_BFactorizable : ¬ BFactorizable G := by
  intro h
  apply v0_not_mem_N
  refine h v0 v0_mem_Nbar ?_
  intro e
  have hm : e ∈ G.edgeSet ↔ e ∈ Eset := by rw [edgeSet_G]; rfl
  by_cases he : e ∈ Eset
  · simp [v0, ind, he, hm.mpr he]
  · have : e ∉ G.edgeSet := fun h => he (hm.mp h)
    simp [v0, ind, he, this]

/-! ### No Petersen minor -/

/-- The Petersen graph: 2-subsets of a 5-set, adjacent when disjoint. -/
abbrev PV := {s : Finset (Fin 5) // s.card = 2}

def Petersen : SimpleGraph PV := SimpleGraph.fromRel (fun a b => Disjoint a.1 b.1)

instance : DecidableRel Petersen.Adj := fun a b => by
  unfold Petersen; infer_instance

/-- `H` is a minor of `G`: disjoint nonempty connected branch sets, with an
edge of `G` between the branch sets of adjacent vertices of `H`. -/
def IsMinor {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ B : W → Finset V,
    (∀ w, (B w).Nonempty) ∧ (∀ w w', w ≠ w' → Disjoint (B w) (B w')) ∧
    (∀ w, (G.induce (B w : Set V)).Connected) ∧
    (∀ w w', H.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', G.Adj x y)

lemma petersen_triangle_free (a b c : PV) (h1 : Petersen.Adj a b) (h2 : Petersen.Adj b c)
    (h3 : Petersen.Adj a c) : False := by
  revert a b c; decide

lemma petersen_card : Fintype.card PV = 10 := by decide

lemma petersen_degree (a : PV) : (Petersen.neighborFinset a).card = 3 := by
  revert a; decide

lemma G_degree (v : V) : (G.neighborFinset v).card = 3 := G_cubic v

theorem no_petersen_minor : ¬ IsMinor Petersen := by
  rintro ⟨B, hne, hdis, -, hadj⟩
  -- all branch sets are singletons
  have hsum : ∑ w, (B w).card ≤ 10 := by
    rw [← Finset.card_biUnion (fun w _ w' _ h => hdis w w' h)]
    exact (Finset.card_le_univ _).trans (by simp)
  have hone : ∀ w, (B w).card = 1 := by
    intro w
    have h1 : ∀ w, 1 ≤ (B w).card := fun w => (hne w).card_pos
    by_contra hw
    have hw2 : 2 ≤ (B w).card := by have := h1 w; omega
    have hsplit : ∑ w', (B w').card = (B w).card + ∑ w' ∈ Finset.univ.erase w, (B w').card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ w)).symm
    have hrest : ∑ w' ∈ Finset.univ.erase w, 1 ≤ ∑ w' ∈ Finset.univ.erase w, (B w').card :=
      Finset.sum_le_sum (fun w' _ => h1 w')
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_univ, petersen_card] at hrest
    omega
  choose f hf using fun w => Finset.card_eq_one.mp (hone w)
  have finj : Function.Injective f := by
    intro w w' h; by_contra hw
    have := hdis w w' hw; rw [hf w, hf w', h] at this; simp at this
  have fadj : ∀ w w', Petersen.Adj w w' → G.Adj (f w) (f w') := by
    intro w w' h; obtain ⟨x, hx, y, hy, hxy⟩ := hadj w w' h
    rw [hf] at hx hy; simp at hx hy; subst hx; subst hy; exact hxy
  have fsurj : Function.Surjective f := by
    have : Function.Injective f := finj
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨finj, by rw [petersen_card, Fintype.card_fin]⟩ |>.2
  -- neighbourhoods correspond
  have nb : ∀ w y, G.Adj (f w) y → ∃ w', Petersen.Adj w w' ∧ f w' = y := by
    intro w y hy
    have hsub : (Petersen.neighborFinset w).image f ⊆ G.neighborFinset (f w) := by
      intro z hz; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset] at hz ⊢
      obtain ⟨w', hw', rfl⟩ := hz; exact fadj w w' hw'
    have heq : (Petersen.neighborFinset w).image f = G.neighborFinset (f w) :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ finj, petersen_degree, G_degree])
    have : y ∈ (Petersen.neighborFinset w).image f := by
      rw [heq]; simpa using hy
    simpa using this
  obtain ⟨a, ha⟩ := fsurj 0
  obtain ⟨b, hab, hb⟩ := nb a 4 (by rw [ha]; decide)
  obtain ⟨c, hac, hc⟩ := nb a 6 (by rw [ha]; decide)
  obtain ⟨c', hbc', hc'⟩ := nb b 6 (by rw [hb]; decide)
  have : c' = c := finj (hc'.trans hc.symm)
  subst this
  exact petersen_triangle_free a b c' hab hbc' hac

/-- Main theorem: answer to Kashiwabara's question. -/
theorem answer :
    G.IsRegularOfDegree 3 ∧ ¬ IsMinor Petersen ∧ ¬ BFactorizable G :=
  ⟨G_cubic, no_petersen_minor, G_not_BFactorizable⟩

end BFact
