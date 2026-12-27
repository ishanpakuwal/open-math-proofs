import Mathlib
open Finset Polynomial

/-!
# Oh–Postnikov–Yoo, Conjecture 24, is false

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.

Vertices `1, …, 6` of the paper are `0, …, 5` here (the order is the same). A graph is given by
its edge list `E` (each edge once, as `(i, j)` with `i < j`). An orientation chooses a direction
for each edge: bit `o i = false` orients edge `E[i] = (u, v)` as `u → v`, `true` as `v → u`.
It is acyclic if there is no directed closed walk (equivalently no directed cycle), and
`des o` counts the edges oriented `i → j` with `i > j`. `R E = Σ_{O acyclic} q^{des O}`.
A perfect elimination ordering `σ` (`v_i = σ i`) requires the earlier neighbours of each vertex
to form a clique; it is nice (Definition 15) if the earlier neighbours of each `v_i` are all
larger or all smaller than `v_i`.
-/

namespace OPY

abbrev V := Fin 6

def adj (E : List (V × V)) (u v : V) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E
instance (E) : DecidableRel (adj E) := fun _ _ => by unfold adj; infer_instance

/-- Perfect elimination ordering `v_1, …, v_n` with `v_i = σ i`. -/
def PEO (E : List (V × V)) (σ : Equiv.Perm V) : Prop :=
  ∀ i j k : V, j < i → k < i → j ≠ k → adj E (σ i) (σ j) → adj E (σ i) (σ k) → adj E (σ j) (σ k)

/-- Definition 15: the earlier neighbours of each `v_i` are all larger or all smaller. -/
def Nice (E : List (V × V)) (σ : Equiv.Perm V) : Prop :=
  ∀ i : V, (∀ j < i, adj E (σ i) (σ j) → σ i < σ j) ∨ (∀ j < i, adj E (σ i) (σ j) → σ j < σ i)

instance (E σ) : Decidable (PEO E σ) := by unfold PEO; infer_instance
instance (E σ) : Decidable (Nice E σ) := by unfold Nice; infer_instance

/-- The arc `u → v` in orientation `o`. -/
def arc (E : List (V × V)) (o : Fin E.length → Bool) (u v : V) : Prop :=
  ∃ i, (o i = false ∧ E.get i = (u, v)) ∨ (o i = true ∧ E.get i = (v, u))
instance (E o) : DecidableRel (arc E o) := fun _ _ => by unfold arc; infer_instance

/-- No directed closed walk of positive length. -/
def Acyclic (E : List (V × V)) (o : Fin E.length → Bool) : Prop :=
  ¬ ∃ k, 0 < k ∧ ∃ w : ℕ → V, w 0 = w k ∧ ∀ i < k, arc E o (w i) (w (i + 1))

/-- Number of descent edges `i → j`, `i > j`. -/
def des (E : List (V × V)) (o : Fin E.length → Bool) : ℕ :=
  (univ.filter fun i => (o i = false ∧ (E.get i).2 < (E.get i).1) ∨
    (o i = true ∧ (E.get i).1 < (E.get i).2)).card

open Classical in
/-- `R_G(q) = Σ_{O acyclic} q^{des O}`. -/
noncomputable def RG (E : List (V × V)) : ℕ[X] :=
  ∑ o : Fin E.length → Bool, if Acyclic E o then X ^ des E o else 0

/-- The `q`-number `[a]_q = 1 + q + ⋯ + q^{a-1}`. -/
noncomputable def qn (a : ℕ) : ℕ[X] := ∑ i ∈ range a, X ^ i

/-! ### Acyclicity is decidable: no directed closed walk iff every nonempty set has a sink -/

def sinkFree (E : List (V × V)) (o : Fin E.length → Bool) : Prop :=
  ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, ∃ u ∈ S, arc E o v u
instance (E o) : Decidable (sinkFree E o) := by unfold sinkFree; infer_instance

lemma acyclic_iff (E : List (V × V)) (o : Fin E.length → Bool) :
    Acyclic E o ↔ ¬ sinkFree E o := by
  unfold Acyclic sinkFree
  apply not_congr
  constructor
  · rintro ⟨k, hk, w, h0, hw⟩
    refine ⟨(range k).image w, ⟨w 0, mem_image.2 ⟨0, mem_range.2 hk, rfl⟩⟩, ?_⟩
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    rw [mem_range] at hi
    refine ⟨w (i + 1), ?_, hw i hi⟩
    by_cases h : i + 1 < k
    · exact mem_image.2 ⟨i + 1, mem_range.2 h, rfl⟩
    · rw [show i + 1 = k by omega, ← h0]; exact mem_image.2 ⟨0, mem_range.2 hk, rfl⟩
  · rintro ⟨S, ⟨v0, hv0⟩, hS⟩
    classical
    let g : V → V := fun v => if h : v ∈ S then Classical.choose (hS v h) else v
    have hg : ∀ v ∈ S, g v ∈ S ∧ arc E o v (g v) := fun v h => by
      simp only [g, dif_pos h]; exact Classical.choose_spec (hS v h)
    let x : ℕ → V := fun n => g^[n] v0
    have hx : ∀ n, x n ∈ S := by
      intro n; induction n with
      | zero => exact hv0
      | succ n ih => simp only [x, Function.iterate_succ_apply'] at ih ⊢; exact (hg _ ih).1
    have hxa : ∀ n, arc E o (x n) (x (n + 1)) := by
      intro n; simp only [x, Function.iterate_succ_apply']; exact (hg _ (hx n)).2
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 7 => x i) (by simp)
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨b - a, by omega, fun n => x (a + n), by simp [he, show (a : ℕ) + (b - a) = b by omega],
        fun i _ => by show arc E o (x (_ + i)) (x (_ + (i + 1))); rw [← add_assoc]; exact hxa _⟩
    · refine ⟨a - b, by omega, fun n => x (b + n), by simp [he, show (b : ℕ) + (a - b) = a by omega],
        fun i _ => by show arc E o (x (_ + i)) (x (_ + (i + 1))); rw [← add_assoc]; exact hxa _⟩

lemma des_le (E : List (V × V)) (o : Fin E.length → Bool) : des E o ≤ E.length := by
  unfold des; exact (card_filter_le _ _).trans (by simp)

open Classical in
lemma RG_eq (E : List (V × V)) :
    RG E = ∑ k ∈ range (E.length + 1),
      C ((univ.filter fun o : Fin E.length → Bool => ¬ sinkFree E o ∧ des E o = k).card) * X ^ k := by
  rw [RG, ← sum_filter (fun o => Acyclic E o) (fun o => (X : ℕ[X]) ^ des E o)]
  rw [← sum_fiberwise_of_maps_to (g := des E) (t := range (E.length + 1))
    (fun o _ => mem_range.2 (Nat.lt_succ_of_le (des_le E o)))]
  refine sum_congr rfl fun k _ => ?_
  rw [filter_filter, sum_congr rfl (fun o ho => by rw [(mem_filter.1 ho).2.2]), sum_const,
    nsmul_eq_mul, ← C_eq_natCast]
  rw [filter_congr (q := fun o => ¬ sinkFree E o ∧ des E o = k)
    (fun o _ => and_congr_left' (acyclic_iff E o))]
  rfl

end OPY

open Finset Polynomial

namespace OPY

def E1 : List (V × V) := [(0,2),(0,4),(0,5),(1,2),(1,3),(1,5),(2,3),(3,4)]
def E2 : List (V × V) := [(0,1),(0,2),(0,3),(0,5),(1,2),(2,3),(2,5),(3,4),(3,5),(4,5)]

def cnt (E : List (V × V)) (k : ℕ) : ℕ :=
  (univ.filter fun o : Fin E.length → Bool => ¬ sinkFree E o ∧ des E o = k).card

set_option maxRecDepth 100000 in
lemma cnt1 : (List.range 9).map (cnt E1) = [1, 6, 17, 30, 36, 30, 17, 6, 1] := by
  unfold cnt; decide +kernel

set_option maxRecDepth 100000 in
lemma cnt2 : (List.range 11).map (cnt E2) = [1, 5, 14, 27, 39, 44, 39, 27, 14, 5, 1] := by
  unfold cnt; decide +kernel

theorem RG_E1 : RG E1 = qn 3 ^ 2 * qn 2 ^ 4 := by
  have h := cnt1
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [RG_eq]
  change ∑ k ∈ range 9, C (cnt E1 k : ℕ) * X ^ k = _
  simp only [sum_range_succ, sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, qn]
  simp only [map_one, map_ofNat]
  ring

theorem RG_E2 : RG E2 = qn 4 * qn 3 ^ 3 * qn 2 := by
  have h := cnt2
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rw [RG_eq]
  change ∑ k ∈ range 11, C (cnt E2 k : ℕ) * X ^ k = _
  simp only [sum_range_succ, sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, qn]
  simp only [map_one, map_ofNat]
  ring

set_option maxRecDepth 100000 in
/-- Counterexample 1 has no perfect elimination ordering at all. -/
theorem noPEO_E1 : ∀ σ : Equiv.Perm V, ¬ PEO E1 σ := by decide +kernel

set_option maxRecDepth 100000 in
theorem noNicePEO_E2 : ∀ σ : Equiv.Perm V, ¬ (PEO E2 σ ∧ Nice E2 σ) := by decide +kernel

/-- Edge list of a simple graph: no repeated edges, each written `(i, j)` with `i < j`. -/
def Simple (E : List (V × V)) : Prop := E.Nodup ∧ ∀ e ∈ E, e.1 < e.2
instance (E) : Decidable (Simple E) := by unfold Simple; infer_instance

/-- Conjecture 24 (Oh–Postnikov–Yoo) restricted to graphs on six vertices, "only if" half:
if `R_G` is a product of `q`-numbers then `G` has a nice perfect elimination ordering. -/
def Conj24_six : Prop :=
  ∀ E : List (V × V), Simple E → (∃ l : List ℕ, RG E = (l.map qn).prod) →
    ∃ σ : Equiv.Perm V, PEO E σ ∧ Nice E σ

theorem conj24_false_E1 : ¬ Conj24_six := by
  intro h
  obtain ⟨σ, hp, -⟩ := h E1 (by decide) ⟨[3, 3, 2, 2, 2, 2], by rw [RG_E1]; simp [qn]; ring⟩
  exact noPEO_E1 σ hp

theorem conj24_false_E2 : ¬ Conj24_six := by
  intro h
  obtain ⟨σ, hσ⟩ := h E2 (by decide) ⟨[4, 3, 3, 3, 2], by rw [RG_E2]; simp [qn]; ring⟩
  exact noNicePEO_E2 σ hσ

end OPY

#print axioms OPY.conj24_false_E1
#print axioms OPY.conj24_false_E2
