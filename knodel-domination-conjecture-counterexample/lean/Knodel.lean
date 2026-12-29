import Mathlib

/-!
# Conjecture 4.1 of Racicot–Rosso (Knödel graph domination) is false

`KG_n` (n even) has vertex set `ℤ/n` and edges `{x, y}` with `x + y ≡ 2^t - 1 (mod n)`,
`t = 1, …, ⌊log₂ n⌋`.  Conjecture 4.1 of *Domination in Knödel graphs* (DMTCS 24(1), 2022,
arXiv:2102.00505): for even `n` and an odd prime `p ≤ ⌈log₂ n⌉` with `2` a primitive root
mod `p`, `γ(KG_n) ≤ ⌈n/p⌉`.  For `n = 24`, `p = 5` it would give a dominating set of size `5`;
there is none.
-/

namespace Knodel

/-- The Knödel graph on `Fin n`. -/
def KG (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ t ∈ Finset.Icc 1 (Nat.log 2 n), (x.val + y.val) % n = (2 ^ t - 1) % n
  symm := ⟨fun x y ⟨h, t, ht, he⟩ => ⟨h.symm, t, ht, by rw [Nat.add_comm]; exact he⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (KG n).Adj := fun x y => by unfold KG; infer_instance

/-- `D` dominates `G`: every vertex is in `D` or adjacent to a vertex of `D`. -/
def Dominating {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- Conjecture 4.1 (with `γ(KG_n) ≤ m` written as: some dominating set has at most `m` vertices). -/
def Conjecture41 : Prop :=
  ∀ n p : ℕ, Even n → 6 ≤ n → p.Prime → Odd p → p ≤ Nat.clog 2 n →
    IsPrimitiveRoot (2 : ZMod p) (p - 1) →
    ∃ D : Finset (Fin n), D.card ≤ (n + p - 1) / p ∧ Dominating (KG n) D

/-- Every edge of `KG 24` joins an even and an odd vertex. -/
theorem parity : ∀ u v : Fin 24, (KG 24).Adj u v → u.val % 2 ≠ v.val % 2 := by decide

/-- `KG 24` is `4`-regular (at most is enough). -/
theorem deg : ∀ u : Fin 24, (Finset.univ.filter ((KG 24).Adj u)).card ≤ 4 := by decide

/-- Counting: the vertices of one parity class (12 of them) are covered by the dominating
vertices of that class and at most 4 per dominating vertex of the other class. -/
theorem cover (D : Finset (Fin 24)) (hD : Dominating (KG 24) D) (c : ℕ) (hc : c < 2) :
    12 ≤ (D.filter (fun v => v.val % 2 = c)).card + 4 * (D.filter (fun v => v.val % 2 ≠ c)).card := by
  classical
  set A := D.filter (fun v => v.val % 2 = c)
  set B := D.filter (fun v => v.val % 2 ≠ c)
  have hsub : (Finset.univ.filter (fun v : Fin 24 => v.val % 2 = c)) ⊆
      A ∪ B.biUnion (fun u => Finset.univ.filter ((KG 24).Adj u)) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hD v with h | ⟨u, hu, huv⟩
    · exact Finset.mem_union_left _ (by simp [A, h, hv])
    · apply Finset.mem_union_right
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨u, ?_, huv⟩
      simp only [B, Finset.mem_filter]
      exact ⟨hu, by have := parity u v huv; omega⟩
  have hcard : (Finset.univ.filter (fun v : Fin 24 => v.val % 2 = c)).card = 12 := by
    interval_cases c <;> decide
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le A (B.biUnion (fun u => Finset.univ.filter ((KG 24).Adj u)))
  have h3 : (B.biUnion (fun u => Finset.univ.filter ((KG 24).Adj u))).card ≤ B.card * 4 := by
    apply Finset.card_biUnion_le_card_mul
    intro u _; exact deg u
  omega

/-- No set of at most `5` vertices dominates `KG 24`. -/
theorem no_small_dominating (D : Finset (Fin 24)) (hcard : D.card ≤ 5) :
    ¬ Dominating (KG 24) D := by
  classical
  intro hD
  have h0 := cover D hD 0 (by norm_num)
  have h1 := cover D hD 1 (by norm_num)
  have hsplit0 := Finset.card_filter_add_card_filter_not (s := D)
    (fun v : Fin 24 => v.val % 2 = 0)
  have e1 : D.filter (fun v : Fin 24 => v.val % 2 = 1) = D.filter (fun v => ¬ v.val % 2 = 0) := by
    apply Finset.filter_congr; intro v _; omega
  have e2 : D.filter (fun v : Fin 24 => v.val % 2 ≠ 1) = D.filter (fun v => v.val % 2 = 0) := by
    apply Finset.filter_congr; intro v _; omega
  rw [e1, e2] at h1
  simp only [ne_eq] at h0 h1
  omega

theorem prim : IsPrimitiveRoot (2 : ZMod 5) (5 - 1) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, ?_⟩
  intro l hl
  have : l % 4 = 0 := by
    have h := hl
    rw [← Nat.mod_add_div l 4, pow_add, pow_mul] at h
    have h16 : (2 : ZMod 5) ^ 4 = 1 := by decide
    rw [h16, one_pow, mul_one] at h
    have hlt : l % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases (l % 4) <;> revert h <;> decide
  exact Nat.dvd_of_mod_eq_zero this

/-- **Conjecture 4.1 is false** (at `n = 24`, `p = 5`). -/
theorem conjecture41_false : ¬ Conjecture41 := by
  intro h
  obtain ⟨D, hcard, hD⟩ := h 24 5 (by decide) (by norm_num) (by norm_num) (by decide)
    (by decide) prim
  exact no_small_dominating D (by simpa using hcard) hD

end Knodel

#print axioms Knodel.conjecture41_false
