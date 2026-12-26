import Mathlib
open Finset

namespace WilfCross

/-- `u ≤ w` in the generalised factor order: some factor of `w` dominates `u` letter by letter -/
def Embeds {n ℓ : ℕ} (u : Fin n → ℕ) (w : Fin ℓ → ℕ) : Prop :=
  ∃ (p : ℕ) (h : p + n ≤ ℓ), ∀ i : Fin n, u i ≤ w ⟨p + i, by omega⟩

/-- words of length `ℓ` over the positive integers with letter sum `m` -/
def Words (ℓ m : ℕ) : Set (Fin ℓ → ℕ) := {w | (∀ i, 1 ≤ w i) ∧ ∑ i, w i = m}

/-- Wilf equivalence: the coefficients of `t^ℓ x^m` in `F(u) = Σ_{w ≥ u} t^|w| x^‖w‖` agree for all `ℓ`, `m` -/
def WilfEquiv {n : ℕ} (u v : Fin n → ℕ) : Prop :=
  ∀ ℓ m, {w ∈ Words ℓ m | Embeds u w}.ncard = {w ∈ Words ℓ m | Embeds v w}.ncard

/-- the multiset of distances in `u` between the letter at position `a` and the larger letters -/
def dist {n : ℕ} (u : Fin n → ℕ) (a : Fin n) : Multiset ℕ :=
  ({b | u a < u b} : Finset (Fin n)).val.map fun b => Nat.dist a b

/-- cross equivalence: every letter has the same multiset of distances to the larger letters -/
def CrossEquiv {n : ℕ} (u v : Fin n → ℕ) : Prop := ∀ a b, u a = v b → dist u a = dist v b

def u : Fin 6 → ℕ := ![2, 1, 4, 3, 5, 6]
def v : Fin 6 → ℕ := ![2, 1, 5, 6, 3, 4]

theorem cross : CrossEquiv u v := by unfold CrossEquiv; decide

/-- words of length 9 dominating `r` with letter sum `m` -/
def Above (r : Fin 9 → ℕ) (m : ℕ) : Finset (Fin 9 → ℕ) := {w ∈ piAntidiag univ m | ∀ i, r i ≤ w i}

lemma card_pi (m : ℕ) : #(piAntidiag (univ : Finset (Fin 9)) m) = (m + 8).choose 8 := by
  have : #(piAntidiag (univ : Finset (Fin 9)) m) = #(finsuppAntidiag (univ : Finset (Fin 9)) m) := by
    symm
    refine card_bij (fun f _ => ⇑f) ?_ ?_ ?_
    · intro f hf
      rw [mem_finsuppAntidiag] at hf
      rw [mem_piAntidiag]; exact ⟨hf.1, fun i _ => mem_univ i⟩
    · intro f _ g _ e; exact DFunLike.coe_injective e
    · intro w hw
      rw [mem_piAntidiag] at hw
      refine ⟨Finsupp.equivFunOnFinite.symm w, ?_, rfl⟩
      rw [mem_finsuppAntidiag]; exact ⟨hw.1, subset_univ _⟩
  rw [this, card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_fin, Nat.multichoose_eq,
    show 9 + m - 1 = m + 8 by omega, ← Nat.choose_symm (show m ≤ m + 8 by omega)]
  congr 1; omega

lemma card_above (r : Fin 9 → ℕ) (m : ℕ) :
    #(Above r m) = if ∑ i, r i ≤ m then (m - ∑ i, r i + 8).choose 8 else 0 := by
  split_ifs with h
  · rw [← card_pi]
    symm
    refine card_bij (fun w _ => fun i => w i + r i) ?_ ?_ ?_
    · intro w hw
      rw [mem_piAntidiag] at hw
      rw [Above, mem_filter, mem_piAntidiag]
      refine ⟨⟨?_, fun i _ => mem_univ i⟩, fun i => Nat.le_add_left _ _⟩
      rw [sum_add_distrib, hw.1]; omega
    · intro w _ w' _ e
      funext i
      have : w i + r i = w' i + r i := congrFun e i
      omega
    · intro w hw
      rw [Above, mem_filter, mem_piAntidiag] at hw
      refine ⟨fun i => w i - r i, ?_, ?_⟩
      · rw [mem_piAntidiag]
        refine ⟨?_, fun i _ => mem_univ i⟩
        rw [sum_tsub_distrib _ fun i _ => hw.2 i, hw.1.1]
      · funext i; exact Nat.sub_add_cancel (hw.2 i)
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    rw [Above, mem_filter, mem_piAntidiag] at hw
    exact h ((sum_le_sum fun i _ => hw.2 i).trans hw.1.1.le)

/-- the least word of length 9 with `a` at the positions in `T` -/
def low (a : Fin 6 → ℕ) (T : Finset (Fin 4)) (i : Fin 9) : ℕ :=
  max 1 (T.sup fun p => if h : p.val ≤ i.val ∧ i.val < p.val + 6 then a ⟨i.val - p.val, by omega⟩ else 0)

lemma inter (a : Fin 6 → ℕ) (T : Finset (Fin 4)) (w : Fin 9 → ℕ) :
    (∀ i, low a T i ≤ w i) ↔ (∀ i, 1 ≤ w i) ∧ ∀ p ∈ T, ∀ i : Fin 6, a i ≤ w ⟨p + i, by omega⟩ := by
  constructor
  · intro h
    refine ⟨fun i => (le_max_left _ _).trans (h i), fun p hp i => ?_⟩
    have h1 := (le_max_right _ _).trans (h ⟨p + i, by omega⟩)
    have h2 := (Finset.sup_le_iff.1 h1) p hp
    rw [dif_pos ⟨by simp, by simp⟩] at h2
    simpa using h2
  · rintro ⟨h1, h2⟩ i
    refine max_le (h1 i) (Finset.sup_le fun p hp => ?_)
    split_ifs with h
    · have := h2 p hp ⟨i.val - p.val, by omega⟩
      convert this using 3
      simp; omega
    · exact Nat.zero_le _

lemma count (a : Fin 6 → ℕ) (m : ℕ) :
    ({w ∈ Words 9 m | Embeds a w}.ncard : ℤ)
      = ∑ T : {T ∈ (univ : Finset (Fin 4)).powerset | T.Nonempty},
          (-1) ^ (#T.1 + 1) * ((if ∑ i, low a T.1 i ≤ m then (m - ∑ i, low a T.1 i + 8).choose 8 else 0 : ℕ) : ℤ) := by
  classical
  have h1 : {w ∈ Words 9 m | Embeds a w} = ((univ : Finset (Fin 4)).biUnion fun p => Above (low a {p}) m : Set _) := by
    ext w
    simp only [Set.mem_setOf_eq, coe_biUnion, coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, mem_coe, Above,
      mem_filter, mem_piAntidiag, inter, Words, Embeds, mem_singleton, forall_eq, mem_univ, implies_true, and_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, p, hp, h3⟩
      exact ⟨⟨p, by omega⟩, h2, h1, h3⟩
    · rintro ⟨p, h2, h1, h3⟩
      exact ⟨⟨h1, h2⟩, p, by omega, h3⟩
  rw [h1, Set.ncard_coe_finset, inclusion_exclusion_card_biUnion]
  refine sum_congr rfl fun T _ => ?_
  have h2 : T.1.inf' (mem_filter.1 T.2).2 (fun p => Above (low a {p}) m) = Above (low a T.1) m := by
    ext w
    simp only [mem_inf', Above, mem_filter, mem_piAntidiag, inter, mem_singleton, forall_eq]
    obtain ⟨p0, hp0⟩ := (mem_filter.1 T.2).2
    constructor
    · intro h
      exact ⟨(h p0 hp0).1, (h p0 hp0).2.1, fun p hp => (h p hp).2.2⟩
    · rintro ⟨h1, h2, h3⟩ p hp
      exact ⟨h1, h2, h3 p hp⟩
  rw [h2, card_above]

set_option maxRecDepth 100000 in
lemma count_u : {w ∈ Words 9 38 | Embeds u w}.ncard = 1257127 := by
  have h := count u 38
  rw [show (∑ T : {T ∈ (univ : Finset (Fin 4)).powerset | T.Nonempty}, (-1 : ℤ) ^ (#T.1 + 1) *
    ((if ∑ i, low u T.1 i ≤ 38 then (38 - ∑ i, low u T.1 i + 8).choose 8 else 0 : ℕ) : ℤ)) = 1257127 by
      decide +kernel] at h
  exact_mod_cast h

set_option maxRecDepth 100000 in
lemma count_v : {w ∈ Words 9 38 | Embeds v w}.ncard = 1257126 := by
  have h := count v 38
  rw [show (∑ T : {T ∈ (univ : Finset (Fin 4)).powerset | T.Nonempty}, (-1 : ℤ) ^ (#T.1 + 1) *
    ((if ∑ i, low v T.1 i ≤ 38 then (38 - ∑ i, low v T.1 i + 8).choose 8 else 0 : ℕ) : ℤ)) = 1257126 by
      decide +kernel] at h
  exact_mod_cast h

lemma words_eq : Words 9 38 = (Above (fun _ => 1) 38 : Set (Fin 9 → ℕ)) := by
  ext w
  simp only [Words, Set.mem_setOf_eq, Above, coe_filter, mem_piAntidiag, mem_univ, implies_true, and_true]
  exact and_comm

lemma avoid (a : Fin 6 → ℕ) :
    {w ∈ Words 9 38 | ¬ Embeds a w}.ncard = 38608020 - {w ∈ Words 9 38 | Embeds a w}.ncard := by
  have h1 : (Words 9 38).ncard = 38608020 := by
    rw [words_eq, Set.ncard_coe_finset, card_above]; decide +kernel
  have hf : (Words 9 38).Finite := by rw [words_eq]; exact Finset.finite_toSet _
  rw [← h1, ← Set.ncard_diff (Set.sep_subset _ _) (hf.subset (Set.sep_subset _ _))]
  congr 1; ext w; simp only [Set.mem_sdiff, Set.mem_sep_iff]; tauto

/-- the numbers of words of length 9 with letter sum 38 that avoid each permutation -/
theorem avoiders : {w ∈ Words 9 38 | ¬ Embeds u w}.ncard = 37350893 ∧
    {w ∈ Words 9 38 | ¬ Embeds v w}.ncard = 37350894 := by
  rw [avoid, avoid, count_u, count_v]; norm_num

/-- **Cross equivalence does not imply Wilf equivalence**: `214356` and `215634`. -/
theorem cross_not_wilf : CrossEquiv u v ∧ ¬ WilfEquiv u v := by
  refine ⟨cross, fun h => ?_⟩
  have := h 9 38
  rw [count_u, count_v] at this
  omega

end WilfCross
#print axioms WilfCross.avoiders
#print axioms WilfCross.cross_not_wilf
