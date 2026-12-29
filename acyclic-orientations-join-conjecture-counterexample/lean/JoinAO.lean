import Mathlib

/-!
# Conjecture 3.11 of Cameron–Glass–Rekvényi–Schumacher is false

`a(G)` is the number of acyclic orientations of `G`, and `G + H` is the join of `G` and `H`
(the disjoint union with every edge between them).  Conjecture 3.11 of *Acyclic orientations and
poly-Bernoulli numbers* (arXiv:1412.3685) says: if `a(G₁) ≤ a(G₂)` then `a(G₁ + H) ≤ a(G₂ + H)`.

Counterexample: `G₁ = K₄ ∪ K₁`, `G₂ =` a triangle with two pendant edges at one vertex, `H = K₁`.
Then `a(G₁) = a(G₂) = 24`, `a(G₁ + K₁) = 240`, `a(G₂ + K₁) = 216`.
-/

namespace AO

variable {n : ℕ}

/-- The edges of a simple graph on `Fin n`, listed as ordered pairs `(u, v)` with `u < v`. -/
def edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter (fun p => decide (p.1 < p.2 ∧ G.Adj p.1 p.2))

/-- An orientation of `G` chooses a direction for each edge: bit `σ i = true` means the `i`-th edge
`(u, v)` is directed `u → v`, and `false` means `v → u`.  `arc G σ a b` says `a → b` is an arc. -/
def arc (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin (edges G).length → Bool)
    (a b : Fin n) : Prop :=
  ∃ i : Fin (edges G).length,
    ((edges G).get i = (a, b) ∧ σ i = true) ∨ ((edges G).get i = (b, a) ∧ σ i = false)

/-- A digraph is acyclic when it has no directed cycle. -/
def Acyclic {α : Type*} (R : α → α → Prop) : Prop := ∀ v, ¬ Relation.TransGen R v v

/-- `a(G)`: the number of acyclic orientations of `G`. -/
noncomputable def aoCount (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  Nat.card {σ : Fin (edges G).length → Bool // Acyclic (arc G σ)}

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin (edges G).length → Bool) :
    DecidableRel (arc G σ) := fun a b => by unfold arc; infer_instance

/-- The join `G + H` on `Fin (n + k)`: the first `n` vertices carry `G`, the last `k` carry `H`,
and every vertex of the first part is joined to every vertex of the second part. -/
def join {k : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k)) : SimpleGraph (Fin (n + k)) where
  Adj x y :=
    if hx : x.val < n then
      (if hy : y.val < n then G.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ else True)
    else
      (if hy : y.val < n then True
       else H.Adj ⟨x.val - n, by omega⟩ ⟨y.val - n, by omega⟩)
  symm := ⟨fun x y h => by
    by_cases hx : x.val < n <;> by_cases hy : y.val < n <;>
      simp only [hx, hy, dite_true, dite_false] at h ⊢ <;> exact h.symm⟩
  loopless := ⟨fun x h => by
    by_cases hx : x.val < n <;> simp_all⟩

instance {k : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : DecidableRel (join G H).Adj := by
  intro x y
  unfold join
  dsimp only
  infer_instance

/-! ### A finite test for directed cycles -/

/-- A relation on a finite type has a directed cycle iff some nonempty set has an out-arc inside
from each of its points. -/
theorem acyclic_iff {α : Type*} [Fintype α] [DecidableEq α] (R : α → α → Prop) :
    Acyclic R ↔ ¬ ∃ S : Finset α, S.Nonempty ∧ ∀ v ∈ S, ∃ w ∈ S, R v w := by
  classical
  constructor
  · rintro hac ⟨S, hS, hstep⟩
    -- `TransGen R` is a strict order, hence well founded on a finite type
    have hwf : WellFounded (fun a b => Relation.TransGen R b a) := by
      have : IsTrans α (fun a b => Relation.TransGen R b a) :=
        ⟨fun a b c h1 h2 => Relation.TransGen.trans h2 h1⟩
      have : Std.Irrefl (fun a b => Relation.TransGen R b a) := ⟨fun a h => hac a h⟩
      exact Finite.wellFounded_of_trans_of_irrefl _
    obtain ⟨v, hvS, hmin⟩ := hwf.has_min (S : Set α) hS
    obtain ⟨w, hwS, hvw⟩ := hstep v hvS
    exact hmin w hwS (Relation.TransGen.single hvw)
  · intro h v hv
    apply h
    refine ⟨Finset.univ.filter (fun u => Relation.TransGen R v u ∧ Relation.TransGen R u v),
      ⟨v, by simp [hv]⟩, ?_⟩
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨h1, h2⟩ := hu
    obtain ⟨w, huw, hwv⟩ := Relation.TransGen.head'_iff.mp h2
    refine ⟨w, ?_, huw⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨h1.tail huw, ?_⟩
    rcases Relation.ReflTransGen.cases_head hwv with h | ⟨c, hwc, hcv⟩
    · subst h; exact hv
    · exact Relation.TransGen.head' hwc hcv

/-- Computable form of the count. -/
theorem aoCount_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    aoCount G = ((Finset.univ : Finset (Fin (edges G).length → Bool)).filter
      (fun σ => ¬ ∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S, ∃ w ∈ S, arc G σ v w)).card := by
  classical
  unfold aoCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro σ _
  exact acyclic_iff _

/-! ### A bit-mask version of the test, for computation -/

/-- Boolean form of `arc`. -/
def arcB (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin (edges G).length → Bool)
    (a b : Fin n) : Bool :=
  (List.finRange (edges G).length).any fun i =>
    ((edges G).get i == (a, b) && σ i) || ((edges G).get i == (b, a) && !σ i)

theorem arcB_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin (edges G).length → Bool)
    (a b : Fin n) : arcB G σ a b = true ↔ arc G σ a b := by
  unfold arcB arc
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true']

/-- Boolean test for a nonempty vertex set (a bit mask `k < 2^n`) in which every vertex has an
out-arc inside. -/
def cycB (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin (edges G).length → Bool) : Bool :=
  (List.range (2 ^ n)).any fun k =>
    (k != 0) && (List.finRange n).all fun v =>
      !(k.testBit v) || (List.finRange n).any fun w => k.testBit w && arcB G σ v w

theorem cycB_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin (edges G).length → Bool) :
    cycB G σ = true ↔ ∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S, ∃ w ∈ S, arc G σ v w := by
  unfold cycB
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true', arcB_iff]
  constructor
  · rintro ⟨k, hk, hk0, hall⟩
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hk0
    have hin : i < n := by
      by_contra h
      have : k < 2 ^ i := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_eq_false_of_lt this] at hi
      exact Bool.false_ne_true hi
    refine ⟨Finset.univ.filter (fun v : Fin n => k.testBit v = true), ⟨⟨i, hin⟩, by simp [hi]⟩, ?_⟩
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hall v trivial with h | ⟨w, hw, harc⟩
    · rw [hv] at h; exact absurd h (by decide)
    · exact ⟨w, by simp [hw], harc⟩
  · rintro ⟨S, ⟨v₀, hv₀⟩, hS⟩
    classical
    set L : List ℕ := (S.image (fun v : Fin n => v.val)).sort (· ≤ ·) with hL
    have hsorted : List.SortedLT L := by
      rw [hL]; exact Finset.sortedLT_sort _
    set k := (L.map (fun i => 2 ^ i)).sum with hk
    have hbits : ∀ i, k.testBit i = true ↔ ∃ v ∈ S, v.val = i := by
      intro i
      rw [← Nat.mem_bitIndices, hk, Nat.bitIndices_sum_map_two_pow hsorted, hL,
        Finset.mem_sort, Finset.mem_image]
    have hbitsF : ∀ v : Fin n, k.testBit v = true ↔ v ∈ S := by
      intro v
      rw [hbits]
      constructor
      · rintro ⟨u, hu, huv⟩; rwa [Fin.ext huv] at hu
      · intro hv; exact ⟨v, hv, rfl⟩
    refine ⟨k, ?_, ?_, ?_⟩
    · apply Nat.lt_pow_two_of_testBit
      intro i hi
      by_contra h
      rw [Bool.not_eq_false] at h
      obtain ⟨u, _, hu⟩ := (hbits i).mp h
      have := u.isLt; omega
    · intro h0
      have := (hbitsF v₀).mpr hv₀
      rw [h0, Nat.zero_testBit] at this
      exact Bool.false_ne_true this
    · intro v _
      by_cases hv : v ∈ S
      · right
        obtain ⟨w, hw, harc⟩ := hS v hv
        exact ⟨w, (hbitsF w).mpr hw, harc⟩
      · left
        by_contra h
        rw [Bool.not_eq_false] at h
        exact hv ((hbitsF v).mp h)

/-- Computable form of the count. -/
theorem aoCount_eq' (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    aoCount G = ((Finset.univ : Finset (Fin (edges G).length → Bool)).filter
      (fun σ => cycB G σ = false)).card := by
  rw [aoCount_eq]
  congr 1
  apply Finset.filter_congr
  intro σ _
  rw [← cycB_iff]
  simp

/-! ### The counterexample -/

/-- `G₁ = K₄ ∪ K₁`: a clique on `0,1,2,3` and an isolated vertex `4`. -/
def G₁ : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun a b => a.val < 4 ∧ b.val < 4)

/-- `G₂`: the triangle `0,1,2` with pendant edges `2–3` and `2–4`. -/
def G₂ : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun a b => (a.val < 3 ∧ b.val < 3) ∨ (a.val = 2 ∧ 3 ≤ b.val))

/-- `K₁`, the graph with one vertex. -/
def K₁ : SimpleGraph (Fin 1) := ⊥

instance : DecidableRel G₁.Adj := by unfold G₁; infer_instance
instance : DecidableRel G₂.Adj := by unfold G₂; infer_instance
instance : DecidableRel K₁.Adj := by unfold K₁; infer_instance

set_option maxHeartbeats 0 in
theorem a_G₁ : aoCount G₁ = 24 := by rw [aoCount_eq']; decide +kernel

set_option maxHeartbeats 0 in
theorem a_G₂ : aoCount G₂ = 24 := by rw [aoCount_eq']; decide +kernel

set_option maxHeartbeats 0 in
theorem a_G₁_join : aoCount (join G₁ K₁) = 240 := by rw [aoCount_eq']; decide +kernel

set_option maxHeartbeats 0 in
theorem a_G₂_join : aoCount (join G₂ K₁) = 216 := by rw [aoCount_eq']; decide +kernel

end AO

/-- **Conjecture 3.11 is false**, already for `H = K₁` and two graphs of the same order with the
same number of acyclic orientations. -/
theorem AO.conjecture_3_11_false :
    ¬ ∀ (G H : SimpleGraph (Fin 5)) (K : SimpleGraph (Fin 1)) [DecidableRel G.Adj]
        [DecidableRel H.Adj] [DecidableRel K.Adj],
        AO.aoCount G ≤ AO.aoCount H → AO.aoCount (AO.join G K) ≤ AO.aoCount (AO.join H K) := by
  intro h
  have := h AO.G₁ AO.G₂ AO.K₁ (by rw [AO.a_G₁, AO.a_G₂])
  rw [AO.a_G₁_join, AO.a_G₂_join] at this
  omega

#print axioms AO.conjecture_3_11_false
