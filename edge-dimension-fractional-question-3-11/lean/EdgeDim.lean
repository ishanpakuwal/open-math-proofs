import Mathlib

/-!
# Question 3.11 of Yi, *On the edge dimension and fractional edge dimension of graphs*

`arXiv:2103.07375` asks (Question 3.11): does `dim(G) < edim(G)` imply `dim_f(G) ≤ edim_f(G)`?

No.  For the 9-vertex graph `G` below, `dim G = 3 < 4 = edim G` but
`dim_f G = 3 > 5/2 = edim_f G`.

Definitions follow the paper (Section 1):
* `R{x,y} = {z : d(x,z) ≠ d(y,z)}`; a resolving set meets every `R{x,y}` with `x ≠ y`;
  `dim G` is the least size of a resolving set.
* `d(z, uv) = min(d(z,u), d(z,v))`; `R{e,f} = {z : d(z,e) ≠ d(z,f)}`; an edge resolving set meets
  every `R{e,f}` with `e ≠ f` edges; `edim G` is the least size of one.
* A resolving function is `g : V → [0,1]` with `g(R{x,y}) ≥ 1` for all `x ≠ y`, and
  `dim_f G` is the infimum of `g(V)` over resolving functions; `edim_f` likewise with edges.
-/

open Finset

namespace EdgeDim

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Distance from a vertex to an edge: `d(z, uv) = min (d(z,u)) (d(z,v))`. -/
noncomputable def eDist (G : SimpleGraph V) (z : V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun a b => min (G.dist z a) (G.dist z b), fun _ _ => min_comm _ _⟩ e

def Resolves (G : SimpleGraph V) (R : Finset V) : Prop :=
  ∀ x y, x ≠ y → ∃ z ∈ R, G.dist x z ≠ G.dist y z

def EResolves (G : SimpleGraph V) (R : Finset V) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → ∃ z ∈ R, eDist G z e ≠ eDist G z f

noncomputable def dim (G : SimpleGraph V) : ℕ := sInf {k | ∃ R : Finset V, R.card = k ∧ Resolves G R}

noncomputable def edim (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ R : Finset V, R.card = k ∧ EResolves G R}

open Classical in
def ResFun (G : SimpleGraph V) (g : V → ℝ) : Prop :=
  (∀ v, 0 ≤ g v ∧ g v ≤ 1) ∧
    ∀ x y, x ≠ y → 1 ≤ ∑ z ∈ univ.filter (fun z => G.dist x z ≠ G.dist y z), g z

open Classical in
def EResFun (G : SimpleGraph V) (g : V → ℝ) : Prop :=
  (∀ v, 0 ≤ g v ∧ g v ≤ 1) ∧
    ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f →
      1 ≤ ∑ z ∈ univ.filter (fun z => eDist G z e ≠ eDist G z f), g z

noncomputable def dimf (G : SimpleGraph V) : ℝ := sInf {s | ∃ g, ResFun G g ∧ ∑ v, g v = s}

noncomputable def edimf (G : SimpleGraph V) : ℝ := sInf {s | ∃ g, EResFun G g ∧ ∑ v, g v = s}

/-! ### Distances from a table -/

omit [Fintype V] in
theorem dist_eq_table (G : SimpleGraph V) (D : V → V → ℕ) (h0 : ∀ u, D u u = 0)
    (hstep : ∀ u v, v ≠ u → ∃ w, G.Adj w v ∧ D u w + 1 = D u v)
    (hlip : ∀ u v w, G.Adj v w → D u w ≤ D u v + 1) (u v : V) : G.dist u v = D u v := by
  -- a walk of length `D u v`
  have hwalk : ∀ n, ∀ v, D u v = n → ∃ p : G.Walk u v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases h : v = u
      · subst h; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, _, hw⟩ := hstep u v h; omega
    | succ n ih =>
      intro v hv
      have hvu : v ≠ u := by rintro rfl; rw [h0] at hv; omega
      obtain ⟨w, hwv, hw⟩ := hstep u v hvu
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hwv, by simp [hp]⟩
  -- every walk is at least `D u v` long
  have hlow : ∀ a b (p : G.Walk a b), D u b ≤ D u a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | cons h p ih =>
      have := hlip u _ _ h
      simp only [SimpleGraph.Walk.length_cons]; omega
  obtain ⟨p, hp⟩ := hwalk _ v rfl
  apply le_antisymm
  · rw [← hp]; exact SimpleGraph.dist_le p
  · obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    have := hlow u v q
    rw [h0] at this; omega

/-! ### The graph -/

def elist : List (Fin 9 × Fin 9) :=
  [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 6), (3, 8), (4, 8), (5, 7), (5, 8)]

/-- The counterexample: edges `05 07 08 16 17 26 28 36 38 48 57 58` (graph6 `H?ABeI{`). -/
def G : SimpleGraph (Fin 9) := SimpleGraph.fromRel (fun a b => (a, b) ∈ elist)

instance : DecidableRel G.Adj := by unfold G; infer_instance

def Dt : Fin 9 → Fin 9 → ℕ := fun u v =>
  (![![0, 2, 2, 2, 2, 1, 3, 1, 1], ![2, 0, 2, 2, 4, 2, 1, 1, 3], ![2, 2, 0, 2, 2, 2, 1, 3, 1],
    ![2, 2, 2, 0, 2, 2, 1, 3, 1], ![2, 4, 2, 2, 0, 2, 3, 3, 1], ![1, 2, 2, 2, 2, 0, 3, 1, 1],
    ![3, 1, 1, 1, 3, 3, 0, 2, 2], ![1, 1, 3, 3, 3, 1, 2, 0, 2], ![1, 3, 1, 1, 1, 1, 2, 2, 0]] :
    Fin 9 → Fin 9 → ℕ) u v

theorem dist_G (u v : Fin 9) : G.dist u v = Dt u v :=
  dist_eq_table G Dt (by decide) (by decide) (by decide) u v

theorem adj_iff (a b : Fin 9) : G.Adj a b ↔ (a, b) ∈ elist ∨ (b, a) ∈ elist := by
  unfold G; rw [SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨?_, h⟩; rintro rfl; revert h; revert a; decide

theorem eDist_mk (z a b : Fin 9) : eDist G z s(a, b) = min (Dt z a) (Dt z b) := by
  simp [eDist, dist_G]

/-- Edge statements reduce to the edge list. -/
theorem forall_edge {P : Sym2 (Fin 9) → Prop} (h : ∀ p ∈ elist, P s(p.1, p.2)) :
    ∀ e ∈ G.edgeSet, P e := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, adj_iff] at he
    rcases he with he | he
    · exact h _ he
    · rw [Sym2.eq_swap]; exact h _ he

theorem mem_edgeSet_of {a b : Fin 9} (h : (a, b) ∈ elist) : s(a, b) ∈ G.edgeSet := by
  rw [SimpleGraph.mem_edgeSet, adj_iff]; exact Or.inl h

/-! ### `dim G = 3` -/

theorem resolves_three : Resolves G {2, 4, 5} := by
  unfold Resolves; simp only [dist_G]; decide

theorem not_resolves_two (a b : Fin 9) : ¬ Resolves G {a, b} := by
  unfold Resolves; simp only [dist_G]; revert a b; decide

theorem sub2 (R : Finset (Fin 9)) (h : R.card ≤ 2) : ∃ a b, R ⊆ {a, b} := by
  have hl : R.toList.length ≤ 2 := by rw [Finset.length_toList]; exact h
  have hm : ∀ z, z ∈ R ↔ z ∈ R.toList := fun z => (Finset.mem_toList).symm
  match hR : R.toList, hl with
  | [], _ => exact ⟨0, 0, fun z hz => by rw [hm, hR] at hz; simp at hz⟩
  | [a], _ => exact ⟨a, a, fun z hz => by rw [hm, hR] at hz; simp_all⟩
  | [a, b], _ => exact ⟨a, b, fun z hz => by rw [hm, hR] at hz; simp_all⟩
  | _ :: _ :: _ :: _, h => simp at h

theorem sub3 (R : Finset (Fin 9)) (h : R.card ≤ 3) : ∃ a b c, R ⊆ {a, b, c} := by
  have hl : R.toList.length ≤ 3 := by rw [Finset.length_toList]; exact h
  have hm : ∀ z, z ∈ R ↔ z ∈ R.toList := fun z => (Finset.mem_toList).symm
  match hR : R.toList, hl with
  | [], _ => exact ⟨0, 0, 0, fun z hz => by rw [hm, hR] at hz; simp at hz⟩
  | [a], _ => exact ⟨a, a, a, fun z hz => by rw [hm, hR] at hz; simp_all⟩
  | [a, b], _ => exact ⟨a, b, b, fun z hz => by rw [hm, hR] at hz; simp_all⟩
  | [a, b, c], _ => exact ⟨a, b, c, fun z hz => by rw [hm, hR] at hz; simp_all⟩
  | _ :: _ :: _ :: _ :: _, h => simp at h; omega

theorem dim_G : dim G = 3 := by
  apply le_antisymm
  · exact Nat.sInf_le (Set.mem_ofPred_eq.mpr
      ⟨{2, 4, 5}, by decide, resolves_three⟩)
  · apply le_csInf (show Set.Nonempty {k | ∃ R : Finset (Fin 9), R.card = k ∧ Resolves G R} from
      ⟨3, {2, 4, 5}, by decide, resolves_three⟩)
    rintro k ⟨R, rfl, hR⟩
    by_contra hk
    obtain ⟨a, b, hab⟩ := sub2 R (by omega)
    exact not_resolves_two a b (fun x y hxy => by
      obtain ⟨z, hz, h⟩ := hR x y hxy; exact ⟨z, hab hz, h⟩)

/-! ### `edim G = 4` -/

theorem elist_inj : ∀ p ∈ elist, ∀ q ∈ elist, s(p.1, p.2) = s(q.1, q.2) → p = q := by decide

set_option maxHeartbeats 0 in
theorem eresolves_four : EResolves G {0, 1, 2, 3} := by
  intro e he
  refine forall_edge (P := fun e => ∀ f ∈ G.edgeSet, e ≠ f → ∃ z ∈ ({0, 1, 2, 3} : Finset (Fin 9)),
    eDist G z e ≠ eDist G z f) ?_ e he
  intro p hp f hf
  refine forall_edge (P := fun f => s(p.1, p.2) ≠ f → ∃ z ∈ ({0, 1, 2, 3} : Finset (Fin 9)),
    eDist G z s(p.1, p.2) ≠ eDist G z f) ?_ f hf
  intro q hq hne
  have hpq : p ≠ q := fun h => hne (by rw [h])
  simp only [eDist_mk]
  revert hpq hq hp q p
  decide +kernel

set_option maxHeartbeats 0 in
theorem not_eresolves_three_aux : ∀ a b c : Fin 9, ∃ p ∈ elist, ∃ q ∈ elist, p ≠ q ∧
    ∀ z ∈ ({a, b, c} : Finset (Fin 9)), min (Dt z p.1) (Dt z p.2) = min (Dt z q.1) (Dt z q.2) := by
  decide +kernel

theorem not_eresolves_three (a b c : Fin 9) : ¬ EResolves G {a, b, c} := by
  intro h
  obtain ⟨p, hp, q, hq, hpq, hz⟩ := not_eresolves_three_aux a b c
  obtain ⟨z, hzR, hne⟩ := h _ (mem_edgeSet_of hp) _ (mem_edgeSet_of hq)
    (fun he => hpq (elist_inj p hp q hq he))
  rw [eDist_mk, eDist_mk] at hne
  exact hne (hz z hzR)

theorem edim_G : edim G = 4 := by
  apply le_antisymm
  · exact Nat.sInf_le (Set.mem_ofPred_eq.mpr
      ⟨{0, 1, 2, 3}, by decide, eresolves_four⟩)
  · apply le_csInf (show Set.Nonempty {k | ∃ R : Finset (Fin 9), R.card = k ∧ EResolves G R} from
      ⟨4, {0, 1, 2, 3}, by decide, eresolves_four⟩)
    rintro k ⟨R, rfl, hR⟩
    by_contra hk
    obtain ⟨a, b, c, habc⟩ := sub3 R (by omega)
    exact not_eresolves_three a b c (fun e he f hf hef => by
      obtain ⟨z, hz, h⟩ := hR e he f hf hef; exact ⟨z, habc hz, h⟩)

/-! ### `dim_f G = 3` -/

theorem sum_univ9 (g : Fin 9 → ℝ) :
    ∑ v, g v = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  simp [Fin.sum_univ_succ]; ring

theorem filt (x y : Fin 9) (S : Finset (Fin 9)) [DecidablePred fun z => G.dist x z ≠ G.dist y z]
    (h : ∀ z, Dt x z ≠ Dt y z ↔ z ∈ S) : univ.filter (fun z => G.dist x z ≠ G.dist y z) = S := by
  ext z; simp only [mem_filter, mem_univ, true_and, dist_G]; exact h z

/-- The indicator of `{2,4,5}` is a resolving function. -/
theorem resfun_ind : ResFun G (fun v => if v ∈ ({2, 4, 5} : Finset (Fin 9)) then 1 else 0) := by
  classical
  refine ⟨fun v => by dsimp only; split_ifs <;> norm_num, fun x y hxy => ?_⟩
  obtain ⟨z, hz, hd⟩ := resolves_three x y hxy
  have hmem : z ∈ univ.filter (fun z => G.dist x z ≠ G.dist y z) := by simpa using hd
  have := Finset.single_le_sum (f := fun v => if v ∈ ({2, 4, 5} : Finset (Fin 9)) then (1 : ℝ) else 0)
    (fun v _ => by split_ifs <;> norm_num) hmem
  simp only [hz, ite_true] at this
  convert this

theorem dimf_G : dimf G = 3 := by
  classical
  have hne : (3 : ℝ) ∈ {s | ∃ g, ResFun G g ∧ ∑ v, g v = s} :=
    ⟨_, resfun_ind, by rw [sum_univ9]; simp; norm_num⟩
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro s ⟨g, hg, rfl⟩; exact Finset.sum_nonneg (fun v _ => (hg.1 v).1)⟩ hne
  · apply le_csInf ⟨3, hne⟩
    rintro s ⟨g, ⟨hg0, hg⟩, rfl⟩
    have h1 := hg 0 5 (by decide)
    have h2 := hg 1 4 (by decide)
    have h3 := hg 2 3 (by decide)
    rw [filt 0 5 {0, 5} (fun z => by revert z; decide)] at h1
    rw [filt 1 4 {1, 4, 6, 7, 8} (fun z => by revert z; decide)] at h2
    rw [filt 2 3 {2, 3} (fun z => by revert z; decide)] at h3
    simp [Finset.sum_insert] at h1 h2 h3
    rw [sum_univ9]; linarith

/-! ### `edim_f G = 5/2` -/

theorem efilt (a b c d : Fin 9) (S : Finset (Fin 9))
    [DecidablePred fun z => eDist G z s(a, b) ≠ eDist G z s(c, d)]
    (h : ∀ z, min (Dt z a) (Dt z b) ≠ min (Dt z c) (Dt z d) ↔ z ∈ S) :
    univ.filter (fun z => eDist G z s(a, b) ≠ eDist G z s(c, d)) = S := by
  ext z; simp only [mem_filter, mem_univ, true_and, eDist_mk]; exact h z

def S5 : Finset (Fin 9) := {0, 1, 2, 3, 5}

theorem two_in_S5 : ∀ p ∈ elist, ∀ q ∈ elist, p ≠ q → ∃ z₁ z₂, z₁ ≠ z₂ ∧ z₁ ∈ S5 ∧ z₂ ∈ S5 ∧
    min (Dt z₁ p.1) (Dt z₁ p.2) ≠ min (Dt z₁ q.1) (Dt z₁ q.2) ∧
    min (Dt z₂ p.1) (Dt z₂ p.2) ≠ min (Dt z₂ q.1) (Dt z₂ q.2) := by
  decide

theorem eresfun_half : EResFun G (fun v => if v ∈ S5 then 1 / 2 else 0) := by
  classical
  refine ⟨fun v => by dsimp only; split_ifs <;> norm_num, ?_⟩
  intro e he
  refine forall_edge (P := fun e => ∀ f ∈ G.edgeSet, e ≠ f →
    1 ≤ ∑ z ∈ univ.filter (fun z => eDist G z e ≠ eDist G z f),
      (fun v => if v ∈ S5 then (1 : ℝ) / 2 else 0) z) ?_ e he
  intro p hp f hf
  refine forall_edge (P := fun f => s(p.1, p.2) ≠ f →
    1 ≤ ∑ z ∈ univ.filter (fun z => eDist G z s(p.1, p.2) ≠ eDist G z f),
      (fun v => if v ∈ S5 then (1 : ℝ) / 2 else 0) z) ?_ f hf
  intro q hq hne
  have hpq : p ≠ q := fun h => hne (by rw [h])
  obtain ⟨z₁, z₂, h12, h1, h2, d1, d2⟩ := two_in_S5 p hp q hq hpq
  have hsub : ({z₁, z₂} : Finset (Fin 9)) ⊆
      univ.filter (fun z => eDist G z s(p.1, p.2) ≠ eDist G z s(q.1, q.2)) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    simp only [mem_filter, mem_univ, true_and, eDist_mk]
    rcases hz with rfl | rfl <;> assumption
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun v => if v ∈ S5 then (1 : ℝ) / 2 else 0)
    (fun v _ _ => by split_ifs <;> norm_num)
  rw [Finset.sum_pair h12] at this
  simp only [h1, h2, ite_true] at this
  linarith

theorem edimf_G : edimf G = 5 / 2 := by
  classical
  have hne : (5 / 2 : ℝ) ∈ {s | ∃ g, EResFun G g ∧ ∑ v, g v = s} :=
    ⟨_, eresfun_half, by rw [sum_univ9]; simp [S5]; norm_num⟩
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro s ⟨g, hg, rfl⟩; exact Finset.sum_nonneg (fun v _ => (hg.1 v).1)⟩ hne
  · apply le_csInf ⟨5 / 2, hne⟩
    rintro s ⟨g, ⟨hg0, hg⟩, rfl⟩
    have e1 := hg _ (mem_edgeSet_of (a := 0) (b := 7) (by decide))
      _ (mem_edgeSet_of (a := 5) (b := 7) (by decide)) (by decide)
    have e2 := hg _ (mem_edgeSet_of (a := 1) (b := 6) (by decide))
      _ (mem_edgeSet_of (a := 2) (b := 6) (by decide)) (by decide)
    have e3 := hg _ (mem_edgeSet_of (a := 1) (b := 6) (by decide))
      _ (mem_edgeSet_of (a := 3) (b := 6) (by decide)) (by decide)
    have e4 := hg _ (mem_edgeSet_of (a := 2) (b := 6) (by decide))
      _ (mem_edgeSet_of (a := 3) (b := 6) (by decide)) (by decide)
    rw [efilt 0 7 5 7 {0, 5} (fun z => by revert z; decide)] at e1
    rw [efilt 1 6 2 6 {1, 2, 4, 7, 8} (fun z => by revert z; decide)] at e2
    rw [efilt 1 6 3 6 {1, 3, 4, 7, 8} (fun z => by revert z; decide)] at e3
    rw [efilt 2 6 3 6 {2, 3} (fun z => by revert z; decide)] at e4
    simp [Finset.sum_insert] at e1 e2 e3 e4
    have := (hg0 6).1
    rw [sum_univ9]; linarith

/-! ### The answer to Question 3.11 -/

theorem connected_G : G.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨0⟩⟩
  by_cases h : u = v
  · subst h; rfl
  · apply SimpleGraph.Reachable.of_dist_ne_zero
    rw [dist_G]; revert h; revert u v; decide

/-- `G` is connected with `dim G = 3 < edim G = 4`, but `dim_f G = 3 > edim_f G = 5/2`. -/
theorem question_3_11 : G.Connected ∧ dim G = 3 ∧ edim G = 4 ∧ dimf G = 3 ∧ edimf G = 5 / 2 :=
  ⟨connected_G, dim_G, edim_G, dimf_G, edimf_G⟩

/-- **Question 3.11 (second part) has a negative answer**: `dim G < edim G` does not imply
`dim_f G ≤ edim_f G`, already for a connected graph on 9 vertices. -/
theorem question_3_11_false :
    ¬ ∀ H : SimpleGraph (Fin 9), H.Connected → dim H < edim H → dimf H ≤ edimf H := by
  intro h
  have := h G connected_G (by rw [dim_G, edim_G]; norm_num)
  rw [dimf_G, edimf_G] at this; norm_num at this

end EdgeDim

#print axioms EdgeDim.question_3_11
#print axioms EdgeDim.question_3_11_false
