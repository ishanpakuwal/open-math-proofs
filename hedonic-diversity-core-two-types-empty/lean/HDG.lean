import Mathlib

/-!
# A hedonic diversity game with two preference types and an empty core

Bredereck, Elkind and Igarashi (Hedonic Diversity Games, AAMAS 2019, arXiv 1903.00303,
Section 3) conjecture that the core is non-empty when there are only two types of
single-peaked preferences. This file gives a counterexample with 10 agents.

Agents `0 … 9`. Red agents: all except `5` and `6` (so 8 red, 2 blue).
Preference type A: agents `0 … 6` (five red, both blue). Type B: agents `7, 8, 9` (red).
An agent's preference over coalitions depends only on the red ratio of the coalition,
through the rank functions `rankA` and `rankB` (smaller rank = better).
-/

namespace HDG

abbrev Ag := Fin 10

/-- Red agents: everyone except 5 and 6. -/
def isRed (i : Ag) : Bool := i.val != 5 && i.val != 6

/-- Preference type A: agents 0..6; type B: agents 7, 8, 9. -/
def catA (i : Ag) : Bool := decide (i.val ≤ 6)

/-- Type A order on red ratios r/s:
7/8 > 6/7 > 5/6 > 8/9 > 4/5 > 1 > (all other ratios, larger ratio better). -/
def rankA (r s : ℕ) : ℕ :=
  if r * 8 = 7 * s then 0 else if r * 7 = 6 * s then 1 else if r * 6 = 5 * s then 2
  else if r * 9 = 8 * s then 3 else if r * 5 = 4 * s then 4 else if r = s then 5
  else 100000 - 10000 * r / s

/-- Type B order on red ratios r/s:
4/5 > 5/6 > 6/7 > 7/9 > 3/4 > 7/8 > (all ratios below 3/4, larger better) > 8/9 > 1. -/
def rankB (r s : ℕ) : ℕ :=
  if r * 5 = 4 * s then 0 else if r * 6 = 5 * s then 1 else if r * 7 = 6 * s then 2
  else if r * 9 = 7 * s then 3 else if r * 4 = 3 * s then 4 else if r * 8 = 7 * s then 5
  else if r * 9 = 8 * s then 100001 else if r = s then 100002
  else 100000 - 10000 * r / s

def rank (i : Ag) (r s : ℕ) : ℕ := if catA i then rankA r s else rankB r s

/-- Number of red agents in a coalition. -/
def rc (S : Finset Ag) : ℕ := (S.filter (fun j => isRed j = true)).card

/-- Agent `i` strictly prefers coalition `S` to coalition `T`
(compares the red ratios `rc S / |S|` and `rc T / |T|`). -/
def Prefers (i : Ag) (S T : Finset Ag) : Prop :=
  rank i (rc S) S.card < rank i (rc T) T.card

/-- A partition of the agents: `C i` is the coalition of `i`. -/
structure Partition where
  C : Ag → Finset Ag
  self_mem : ∀ i, i ∈ C i
  eq_of_mem : ∀ i j, j ∈ C i → C j = C i

/-- `S` blocks `P` if it is non-empty and every member strictly prefers `S`
to its own coalition. -/
def Blocks (P : Partition) (S : Finset Ag) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, Prefers i S (P.C i)

def CoreStable (P : Partition) : Prop := ∀ S, ¬ Blocks P S

/-! ## The orders are well defined, linear and single-peaked on
Θ = { r/s : 0 ≤ r ≤ 8, 1 ≤ s ≤ 10, r ≤ s } -/

/-- The ranks depend only on the ratio r/s. -/
theorem rank_ratio : ∀ r s r' s' : Fin 11, 1 ≤ s.val → 1 ≤ s'.val → r ≤ s → r' ≤ s' →
    r.val ≤ 8 → r'.val ≤ 8 → r.val * s'.val = r'.val * s.val →
    rankA r s = rankA r' s' ∧ rankB r s = rankB r' s' := by decide +kernel

/-- Distinct ratios get distinct ranks: both orders are linear on Θ. -/
theorem rank_injective : ∀ r s r' s' : Fin 11, 1 ≤ s.val → 1 ≤ s'.val → r ≤ s → r' ≤ s' →
    r.val ≤ 8 → r'.val ≤ 8 →
    r.val * s'.val = r'.val * s.val ∨ (rankA r s ≠ rankA r' s' ∧ rankB r s ≠ rankB r' s') := by
  decide +kernel

/-- Type A is single-peaked with peak 7/8: moving away from the peak on either side
makes a ratio strictly worse. -/
theorem singlePeaked_A : ∀ r s r' s' : Fin 11, 1 ≤ s.val → 1 ≤ s'.val → r ≤ s → r' ≤ s' →
    r.val ≤ 8 → r'.val ≤ 8 →
    ((r.val * s'.val < r'.val * s.val ∧ r'.val * 8 ≤ 7 * s'.val) ∨
     (r'.val * s.val < r.val * s'.val ∧ 7 * s'.val ≤ r'.val * 8)) →
    rankA r' s' < rankA r s := by decide +kernel

/-- Type B is single-peaked with peak 4/5. -/
theorem singlePeaked_B : ∀ r s r' s' : Fin 11, 1 ≤ s.val → 1 ≤ s'.val → r ≤ s → r' ≤ s' →
    r.val ≤ 8 → r'.val ≤ 8 →
    ((r.val * s'.val < r'.val * s.val ∧ r'.val * 5 ≤ 4 * s'.val) ∨
     (r'.val * s.val < r.val * s'.val ∧ 4 * s'.val ≤ r'.val * 5)) →
    rankB r' s' < rankB r s := by decide +kernel

/-! ## The finite check -/

/-- Where an agent sits: 0 = coalition of agent 5, 1 = coalition of agent 6
(if different), 2 = elsewhere. -/
def mkG (a0 a1 a2 a3 a4 a7 a8 a9 : Fin 3) (b : Bool) : Ag → Fin 3 := fun i =>
  match i.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  | 5 => 0 | 6 => if b then 0 else 1
  | 7 => a7 | 8 => a8 | _ => a9

def rG (G : Ag → Fin 3) (k : Fin 3) : ℕ :=
  ((List.finRange 10).filter (fun j => isRed j && decide (G j = k))).length
def sG (G : Ag → Fin 3) (k : Fin 3) : ℕ :=
  ((List.finRange 10).filter (fun j => decide (G j = k))).length

def curRank (G : Ag → Fin 3) (i : Ag) : ℕ :=
  if G i = 2 then rank i 1 1 else rank i (rG G (G i)) (sG G (G i))

def cands : List (Finset Ag) := [
  {0, 1, 2, 3, 4, 5},
  {0, 1, 2, 3, 4, 5, 7},
  {0, 1, 2, 3, 4, 5, 8},
  {0, 1, 2, 3, 4, 5, 9},
  {0},
  {1},
  {2},
  {3},
  {4},
  {0, 5, 7, 8, 9},
  {0, 6, 7, 8, 9},
  {1, 5, 7, 8, 9},
  {1, 6, 7, 8, 9},
  {2, 5, 7, 8, 9},
  {2, 6, 7, 8, 9},
  {5, 7, 8, 9},
  {6, 7, 8, 9},
  {0, 1, 2, 3, 4, 5, 7, 8},
  {0, 1, 2, 3, 4, 5, 7, 9},
  {0, 1, 2, 3, 4, 5, 8, 9},
  {3, 5, 7, 8, 9},
  {3, 6, 7, 8, 9},
  {4, 5, 7, 8, 9},
  {4, 6, 7, 8, 9}]

theorem cands_nonempty : ∀ S ∈ cands, S.Nonempty := by decide +kernel

theorem key00 : ∀ a2 a3 a4 a7 a8 a9 : Fin 3, ∀ b : Bool,
    ∃ S ∈ cands, ∀ i ∈ S, rank i (rc S) S.card < curRank (mkG 0 0 a2 a3 a4 a7 a8 a9 b) i := by
  decide +kernel

theorem key01 : ∀ a2 a3 a4 a7 a8 a9 : Fin 3, ∀ b : Bool,
    ∃ S ∈ cands, ∀ i ∈ S, rank i (rc S) S.card < curRank (mkG 0 1 a2 a3 a4 a7 a8 a9 b) i := by
  decide +kernel

theorem key02 : ∀ a2 a3 a4 a7 a8 a9 : Fin 3, ∀ b : Bool,
    ∃ S ∈ cands, ∀ i ∈ S, rank i (rc S) S.card < curRank (mkG 0 2 a2 a3 a4 a7 a8 a9 b) i := by
  decide +kernel

theorem key10 : ∀ a2 a3 a4 a7 a8 a9 : Fin 3, ∀ b : Bool,
    ∃ S ∈ cands, ∀ i ∈ S, rank i (rc S) S.card < curRank (mkG 1 0 a2 a3 a4 a7 a8 a9 b) i := by
  decide +kernel

theorem key11 : ∀ a2 a3 a4 a7 a8 a9 : Fin 3, ∀ b : Bool,
    ∃ S ∈ cands, ∀ i ∈ S, rank i (rc S) S.card < curRank (mkG 1 1 a2 a3 a4 a7 a8 a9 b) i := by
  decide +kernel

theorem key12 : ∀ a2 a3 a4 a7 a8 a9 : Fin 3, ∀ b : Bool,
    ∃ S ∈ cands, ∀ i ∈ S, rank i (rc S) S.card < curRank (mkG 1 2 a2 a3 a4 a7 a8 a9 b) i := by
  decide +kernel

theorem key20 : ∀ a2 a3 a4 a7 a8 a9 : Fin 3, ∀ b : Bool,
    ∃ S ∈ cands, ∀ i ∈ S, rank i (rc S) S.card < curRank (mkG 2 0 a2 a3 a4 a7 a8 a9 b) i := by
  decide +kernel

theorem key21 : ∀ a2 a3 a4 a7 a8 a9 : Fin 3, ∀ b : Bool,
    ∃ S ∈ cands, ∀ i ∈ S, rank i (rc S) S.card < curRank (mkG 2 1 a2 a3 a4 a7 a8 a9 b) i := by
  decide +kernel

theorem key22 : ∀ a2 a3 a4 a7 a8 a9 : Fin 3, ∀ b : Bool,
    ∃ S ∈ cands, ∀ i ∈ S, rank i (rc S) S.card < curRank (mkG 2 2 a2 a3 a4 a7 a8 a9 b) i := by
  decide +kernel

theorem key : ∀ a0 a1 a2 a3 a4 a7 a8 a9 : Fin 3, ∀ b : Bool,
    ∃ S ∈ cands, ∀ i ∈ S, rank i (rc S) S.card < curRank (mkG a0 a1 a2 a3 a4 a7 a8 a9 b) i := by
  intro a0 a1
  fin_cases a0 <;> fin_cases a1
  exacts [key00, key01, key02, key10, key11, key12, key20, key21, key22]

theorem rank_diag : ∀ k : Fin 11, 1 ≤ k.val → ∀ i : Ag, rank i k k = rank i 1 1 := by
  decide +kernel

/-! ## From a partition to the finite check -/

open Classical in
noncomputable def toG (P : Partition) : Ag → Fin 3 := fun j =>
  if j ∈ P.C 5 then 0 else if j ∈ P.C 6 then 1 else 2

lemma toG_eq (P : Partition) :
    toG P = mkG (toG P 0) (toG P 1) (toG P 2) (toG P 3) (toG P 4) (toG P 7) (toG P 8) (toG P 9)
      (decide (6 ∈ P.C 5)) := by
  funext i
  fin_cases i <;> simp [mkG, toG, P.self_mem]

lemma cardEq (q : Ag → Bool) :
    (Finset.univ.filter (fun j => q j = true)).card = ((List.finRange 10).filter q).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter q)]
  congr 1; ext j; simp

lemma cnt_s (G : Ag → Fin 3) (k : Fin 3) :
    (Finset.univ.filter (fun j => G j = k)).card = sG G k := by
  rw [sG, ← cardEq]; simp

lemma cnt_r (G : Ag → Fin 3) (k : Fin 3) :
    rc (Finset.univ.filter (fun j => G j = k)) = rG G k := by
  rw [rc, rG, Finset.filter_filter, ← cardEq]; simp [and_comm]

lemma toG_0 (P : Partition) (j : Ag) : toG P j = 0 ↔ j ∈ P.C 5 := by
  unfold toG; split_ifs <;> simp_all

lemma toG_1 (P : Partition) (j : Ag) : toG P j = 1 ↔ (j ∉ P.C 5 ∧ j ∈ P.C 6) := by
  unfold toG; split_ifs <;> simp_all

lemma toG_2 (P : Partition) (j : Ag) : toG P j = 2 ↔ (j ∉ P.C 5 ∧ j ∉ P.C 6) := by
  unfold toG; split_ifs <;> simp_all

lemma C5_eq (P : Partition) : P.C 5 = Finset.univ.filter (fun j => toG P j = 0) := by
  ext j; rw [Finset.mem_filter, toG_0]; simp

lemma C6_eq (P : Partition) (h : 6 ∉ P.C 5) :
    P.C 6 = Finset.univ.filter (fun j => toG P j = 1) := by
  ext j
  rw [Finset.mem_filter, toG_1]
  constructor
  · intro hj
    have h5 : j ∉ P.C 5 := by
      intro h5
      have e1 := P.eq_of_mem 5 j h5
      have e2 := P.eq_of_mem 6 j hj
      exact h (by rw [← e1, e2]; exact P.self_mem 6)
    exact ⟨Finset.mem_univ _, h5, hj⟩
  · rintro ⟨_, _, hj⟩; exact hj

lemma cur_eq (P : Partition) (i : Ag) :
    rank i (rc (P.C i)) (P.C i).card = curRank (toG P) i := by
  by_cases h5 : i ∈ P.C 5
  · have hC : P.C i = P.C 5 := P.eq_of_mem 5 i h5
    have hg : toG P i = 0 := (toG_0 P i).2 h5
    simp only [curRank, hg]
    rw [hC, C5_eq P, cnt_r, cnt_s]
    rfl
  · by_cases h6 : i ∈ P.C 6
    · have hC : P.C i = P.C 6 := P.eq_of_mem 6 i h6
      have hg : toG P i = 1 := (toG_1 P i).2 ⟨h5, h6⟩
      have h65 : 6 ∉ P.C 5 := by
        intro h
        have := P.eq_of_mem 5 6 h
        rw [← this] at h5; exact h5 h6
      simp only [curRank, hg]
      rw [hC, C6_eq P h65, cnt_r, cnt_s]
      rfl
    · have hg : toG P i = 2 := (toG_2 P i).2 ⟨h5, h6⟩
      simp only [curRank, hg, ite_true]
      have hred : (P.C i).filter (fun j => isRed j = true) = P.C i := by
        apply Finset.filter_true_of_mem
        intro j hj
        have hj5 : j ≠ 5 := by
          rintro rfl; exact h5 (by rw [P.eq_of_mem i 5 hj]; exact P.self_mem i)
        have hj6 : j ≠ 6 := by
          rintro rfl; exact h6 (by rw [P.eq_of_mem i 6 hj]; exact P.self_mem i)
        have a : j.val ≠ 5 := fun e => hj5 (Fin.ext e)
        have b : j.val ≠ 6 := fun e => hj6 (Fin.ext e)
        simp [isRed, a, b]
      rw [rc, hred]
      have hc1 : 1 ≤ (P.C i).card := Finset.card_pos.mpr ⟨i, P.self_mem i⟩
      have hc2 : (P.C i).card ≤ 10 := by
        simpa using Finset.card_le_univ (P.C i)
      have := rank_diag ⟨(P.C i).card, by omega⟩ hc1 i
      simpa using this

/-- **Main theorem.** Every partition of the 10 agents is blocked: the core is empty. -/
theorem core_empty : ∀ P : Partition, ¬ CoreStable P := by
  intro P hP
  obtain ⟨S, hS, hall⟩ := key (toG P 0) (toG P 1) (toG P 2) (toG P 3) (toG P 4)
    (toG P 7) (toG P 8) (toG P 9) (decide (6 ∈ P.C 5))
  rw [← toG_eq P] at hall
  apply hP S
  refine ⟨cands_nonempty S hS, fun i hi => ?_⟩
  unfold Prefers
  rw [cur_eq P i]
  exact hall i hi

end HDG
