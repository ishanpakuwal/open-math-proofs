import Mathlib

/-!
# Iterated regret minimization can need more than max |Aᵢ| rounds

Halpern and Pass (arXiv 0810.3023, IJCAI 2009, Games and Economic Behavior 2012)
conjecture that iterated regret minimization converges after at most
max(|A₁|, …, |Aₙ|) steps, for pure and for mixed strategies.
We give a 3 × 3 game (pure strategies) that needs 4 steps.
-/

namespace IRM

open Finset

/-- A finite strategic game: players `ι`, player `i` has actions `Fin (k i)`,
utilities are integers. -/
structure Game (ι : Type) [Fintype ι] [DecidableEq ι] where
  k : ι → ℕ
  u : (i : ι) → ((j : ι) → Fin (k j)) → ℤ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A set of strategy profiles of product form `S₁ × ⋯ × Sₙ`. -/
abbrev Sets (G : Game ι) := (i : ι) → Finset (Fin (G.k i))

/-- Maximum regret of action `a` of player `i` relative to `S`:
`max_{a₋ᵢ ∈ S₋ᵢ} (max_{b ∈ Sᵢ} uᵢ(b, a₋ᵢ) − uᵢ(a, a₋ᵢ))`.  The profile `p` ranges over
`S`, and only its components other than `i` matter.  For `a ∈ Sᵢ` the inner maximum is
at least `uᵢ(a, a₋ᵢ)`, so every term is `≥ 0` and `toNat` changes nothing. -/
def regret (G : Game ι) (S : Sets G) (i : ι) (a : Fin (G.k i)) : ℕ :=
  (Fintype.piFinset S).sup fun p =>
    (S i).sup fun b => (G.u i (Function.update p i b) - G.u i (Function.update p i a)).toNat

/-- Every regret term is at most `regret`. -/
lemma le_regret (G : Game ι) (S : Sets G) (i : ι) (a : Fin (G.k i))
    {p : (j : ι) → Fin (G.k j)} (hp : p ∈ Fintype.piFinset S) {b : Fin (G.k i)} (hb : b ∈ S i) :
    G.u i (Function.update p i b) - G.u i (Function.update p i a) ≤ regret G S i a := by
  have h1 : (G.u i (Function.update p i b) - G.u i (Function.update p i a)).toNat ≤
      (S i).sup fun b => (G.u i (Function.update p i b) - G.u i (Function.update p i a)).toNat :=
    Finset.le_sup (f := fun b => (G.u i (Function.update p i b) -
      G.u i (Function.update p i a)).toNat) hb
  have h2 := Finset.le_sup (f := fun p => (S i).sup fun b =>
      (G.u i (Function.update p i b) - G.u i (Function.update p i a)).toNat) hp
  have h3 := Int.self_le_toNat (G.u i (Function.update p i b) - G.u i (Function.update p i a))
  unfold regret
  omega

/-- When `a ∈ Sᵢ` and `S` is nonempty, `regret` is attained, so it is exactly the maximum
regret of Halpern and Pass. -/
lemma regret_attained (G : Game ι) (S : Sets G) (i : ι) (a : Fin (G.k i)) (ha : a ∈ S i)
    (hS : (Fintype.piFinset S).Nonempty) :
    ∃ p ∈ Fintype.piFinset S, ∃ b ∈ S i,
      (regret G S i a : ℤ) = G.u i (Function.update p i b) - G.u i (Function.update p i a) := by
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hS (fun p => (S i).sup fun b =>
      (G.u i (Function.update p i b) - G.u i (Function.update p i a)).toNat)
  obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_sup _ ⟨a, ha⟩ (fun b =>
      (G.u i (Function.update p i b) - G.u i (Function.update p i a)).toNat)
  have hr : regret G S i a =
      (G.u i (Function.update p i b) - G.u i (Function.update p i a)).toNat := by
    unfold regret; rw [hpe, hbe]
  by_cases h0 : 0 ≤ G.u i (Function.update p i b) - G.u i (Function.update p i a)
  · exact ⟨p, hp, b, hb, by rw [hr]; omega⟩
  · refine ⟨p, hp, a, ha, ?_⟩
    rw [hr]; simp only [sub_self]; omega

/-- The deletion operator `RM`: each player keeps the actions of minimal regret. -/
def RM (G : Game ι) (S : Sets G) : Sets G := fun i =>
  (S i).filter fun a => ∀ a' ∈ S i, regret G S i a ≤ regret G S i a'

/-- All actions. -/
def full (G : Game ι) : Sets G := fun _ => Finset.univ

/-- `RMᵏ(A)`. -/
def iter (G : Game ι) (n : ℕ) : Sets G := (RM G)^[n] (full G)

/-- Largest action set size. -/
def maxActions (G : Game ι) : ℕ := Finset.univ.sup G.k

/-- The Halpern–Pass conjecture for pure strategies: the deletion process has converged
after `max |Aᵢ|` steps. -/
def Conjecture : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Game ι),
    iter G (maxActions G + 1) = iter G (maxActions G)

/-- A two-player game in which both players have `n` actions; player `0` picks the row. -/
abbrev sq (n : ℕ) (u1 u2 : Fin n → Fin n → ℤ) : Game (Fin 2) where
  k := fun _ => n
  u := fun i p => if i = 0 then u1 (p 0) (p 1) else u2 (p 0) (p 1)

/-! ### The 3 × 3 counterexample
Payoffs `(u₁, u₂)`, rows are player 0's actions:
```
(1,0) (8,7) (2,2)
(7,1) (8,2) (0,7)
(1,7) (4,6) (6,6)
```
-/
abbrev G3 : Game (Fin 2) :=
  sq 3 ![![1, 8, 2], ![7, 8, 0], ![1, 4, 6]] ![![0, 7, 2], ![1, 2, 7], ![7, 6, 6]]

lemma maxActions_G3 : maxActions G3 = 3 := by decide

lemma G3_iter3_0 : iter G3 3 0 = ({0, 2} : Finset (Fin 3)) := by decide
lemma G3_iter4_0 : iter G3 4 0 = ({0} : Finset (Fin 3)) := by decide

/-- The deletion process on `G3` has not converged after `3 = max |Aᵢ|` steps. -/
theorem G3_not_converged : iter G3 4 ≠ iter G3 3 := by
  intro h
  have h1 := congrFun h 0
  rw [G3_iter3_0, G3_iter4_0] at h1
  exact absurd h1 (by decide)

/-- It converges after 4 steps. -/
theorem G3_converged : iter G3 5 = iter G3 4 := by
  funext i; fin_cases i <;> decide

/-- **The Halpern–Pass conjecture (pure strategies) is false.** -/
theorem not_conjecture : ¬ Conjecture := by
  intro h
  have h1 := h (Fin 2) G3
  rw [maxActions_G3] at h1
  exact G3_not_converged h1

/-! ### A 4 × 4 game that needs 6 = |A₁| + |A₂| − 2 steps, the most possible
```
(7,6) (4,5) (4,1) (2,2)
(5,3) (6,5) (0,1) (5,1)
(6,3) (6,3) (0,0) (4,7)
(5,4) (5,2) (0,2) (6,2)
```
-/
abbrev G4 : Game (Fin 2) :=
  sq 4 ![![7, 4, 4, 2], ![5, 6, 0, 5], ![6, 6, 0, 4], ![5, 5, 0, 6]]
       ![![6, 5, 1, 2], ![3, 5, 1, 1], ![3, 3, 0, 7], ![4, 2, 2, 2]]

lemma G4_iter5_1 : iter G4 5 1 = ({0, 1} : Finset (Fin 4)) := by decide
lemma G4_iter6_1 : iter G4 6 1 = ({1} : Finset (Fin 4)) := by decide

theorem G4_not_converged : iter G4 6 ≠ iter G4 5 := by
  intro h
  have h1 := congrFun h 1
  rw [G4_iter5_1, G4_iter6_1] at h1
  exact absurd h1 (by decide)

theorem G4_converged : iter G4 7 = iter G4 6 := by
  funext i; fin_cases i <;> decide

/-! ### A 5 × 5 game that needs 7 steps
```
(7,6)  (4,5)  (4,1)  (2,2)  (14,5)
(5,3)  (6,5)  (0,1)  (5,1)  (12,0)
(6,3)  (6,3)  (0,0)  (4,7)  (13,-2)
(5,4)  (5,2)  (0,2)  (6,2)  (10,9)
(4,-9) (4,-8) (1,-3) (6,-2) (-1,-4)
```
-/
abbrev G5 : Game (Fin 2) :=
  sq 5 ![![7, 4, 4, 2, 14], ![5, 6, 0, 5, 12], ![6, 6, 0, 4, 13], ![5, 5, 0, 6, 10],
         ![4, 4, 1, 6, -1]]
       ![![6, 5, 1, 2, 5], ![3, 5, 1, 1, 0], ![3, 3, 0, 7, -2], ![4, 2, 2, 2, 9],
         ![-9, -8, -3, -2, -4]]

lemma G5_iter6_1 : iter G5 6 1 = ({0, 1} : Finset (Fin 5)) := by decide
lemma G5_iter7_1 : iter G5 7 1 = ({1} : Finset (Fin 5)) := by decide

theorem G5_not_converged : iter G5 7 ≠ iter G5 6 := by
  intro h
  have h1 := congrFun h 1
  rw [G5_iter6_1, G5_iter7_1] at h1
  exact absurd h1 (by decide)

theorem G5_converged : iter G5 8 = iter G5 7 := by
  funext i; fin_cases i <;> decide


/-! ### Unbounded excess with many players
`n` players, each with actions `{0, 1}`. Player `0` gets `a₀`; player `j ≥ 1` gets `1` if
`aⱼ = aⱼ₋₁` and `0` otherwise. Round `t + 1` deletes action `0` of player `t` and nothing
else, so the process needs `n` steps while `max |Aᵢ| = 2`. -/

def chainU (n : ℕ) (j : Fin n) (a : Fin n → Fin 2) : ℤ :=
  if h : j.val = 0 then ((a j).val : ℤ) else if a j = a ⟨j.val - 1, by omega⟩ then 1 else 0

abbrev chain (n : ℕ) : Game (Fin n) where
  k := fun _ => 2
  u := chainU n

/-- After `t` steps: players `< t` keep `{1}`, the others keep everything. -/
def T (n t : ℕ) : Sets (chain n) := fun j => if j.val < t then {1} else Finset.univ

lemma mem_T_one (n t : ℕ) (j : Fin n) : (1 : Fin 2) ∈ T n t j := by
  unfold T; split_ifs <;> simp

lemma pi_nonempty (n t : ℕ) : (Fintype.piFinset (T n t)).Nonempty :=
  ⟨fun _ => 1, Fintype.mem_piFinset.2 fun j => mem_T_one n t j⟩

lemma regret_le {n : ℕ} (S : Sets (chain n)) (j : Fin n) (a : Fin 2) (c : ℕ)
    (h : ∀ p ∈ Fintype.piFinset S, ∀ b ∈ S j,
      (chainU n j (Function.update p j b) - chainU n j (Function.update p j a)).toNat ≤ c) :
    regret (chain n) S j a ≤ c :=
  Finset.sup_le fun p hp => Finset.sup_le fun b hb => h p hp b hb

lemma le_regret' {n : ℕ} (S : Sets (chain n)) (j : Fin n) (a : Fin 2) {p : Fin n → Fin 2}
    (hp : p ∈ Fintype.piFinset S) {b : Fin 2} (hb : b ∈ S j) :
    (chainU n j (Function.update p j b) - chainU n j (Function.update p j a)).toNat ≤
      regret (chain n) S j a :=
  le_trans (Finset.le_sup (f := fun b => (chainU n j (Function.update p j b) -
      chainU n j (Function.update p j a)).toNat) hb)
    (Finset.le_sup (f := fun p => (S j).sup fun b => (chainU n j (Function.update p j b) -
      chainU n j (Function.update p j a)).toNat) hp)

lemma chainU_update {n : ℕ} (j : Fin n) (p : Fin n → Fin 2) (c : Fin 2) :
    chainU n j (Function.update p j c) =
      if j.val = 0 then (c.val : ℤ) else if c = p ⟨j.val - 1, by omega⟩ then 1 else 0 := by
  unfold chainU
  by_cases h : j.val = 0
  · simp [h]
  · have hne : (⟨j.val - 1, by omega⟩ : Fin n) ≠ j := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    simp [h, Function.update_of_ne hne]

lemma RM_singleton {n : ℕ} (S : Sets (chain n)) (j : Fin n) (x : Fin 2) (h : S j = {x}) :
    RM (chain n) S j = {x} := by
  unfold RM; rw [h]
  ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, fun a' ha' => by rw [ha']⟩

lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

lemma RM_T {n t : ℕ} (ht : t < n) : RM (chain n) (T n t) = T n (t + 1) := by
  funext j
  by_cases hj : j.val < t
  · rw [RM_singleton _ j 1 (by simp [T, hj])]; simp [T, show j.val < t + 1 by omega]
  have hTj : T n t j = Finset.univ := by simp [T, hj]
  by_cases hjt : j.val = t
  · -- the player who now deletes action 0
    have r1 : regret (chain n) (T n t) j 1 = 0 := by
      refine Nat.le_zero.1 (regret_le _ _ _ _ fun p hp b _ => ?_)
      rw [chainU_update, chainU_update]
      by_cases h0 : j.val = 0
      · simp only [h0, ite_true]; rcases fin2_cases b with rfl | rfl <;> simp
      · have hp1 : p ⟨j.val - 1, by omega⟩ = 1 := by
          have := Fintype.mem_piFinset.1 hp ⟨j.val - 1, by omega⟩
          simpa [T, show j.val - 1 < t by omega] using this
        simp only [h0, ite_false, hp1]; rcases fin2_cases b with rfl | rfl <;> simp
    have r0 : 1 ≤ regret (chain n) (T n t) j 0 := by
      have hp : (fun _ => (1 : Fin 2)) ∈ Fintype.piFinset (T n t) :=
        Fintype.mem_piFinset.2 fun i => mem_T_one n t i
      refine le_trans ?_ (le_regret' _ j 0 hp (b := 1) (by rw [hTj]; simp))
      rw [chainU_update, chainU_update]
      by_cases h0 : j.val = 0 <;> simp [h0]
    unfold RM; rw [hTj]
    ext a; rcases fin2_cases a with rfl | rfl
    · simp [T, hjt, r1]; omega
    · simp [T, hjt, r1]
  · -- players after `t`: both actions have regret 1
    have hjt' : t < j.val := by omega
    have hprev : T n t ⟨j.val - 1, by omega⟩ = Finset.univ := by
      simp [T, show ¬ (j.val - 1 < t) by omega]
    have hj0 : j.val ≠ 0 := by omega
    have rle : ∀ a, regret (chain n) (T n t) j a ≤ 1 := fun a =>
      regret_le _ _ _ _ fun p _ b _ => by
        rw [chainU_update, chainU_update]; simp only [hj0, ite_false]; split_ifs <;> simp
    have rge : ∀ a, 1 ≤ regret (chain n) (T n t) j a := by
      intro a
      let o : Fin 2 := if a = 0 then 1 else 0
      have hp : Function.update (fun _ => (1 : Fin 2)) ⟨j.val - 1, by omega⟩ o ∈
          Fintype.piFinset (T n t) := by
        refine Fintype.mem_piFinset.2 fun i => ?_
        by_cases hi : i = ⟨j.val - 1, by omega⟩
        · subst hi; rw [hprev]; simp
        · rw [Function.update_of_ne hi]; exact mem_T_one n t i
      refine le_trans ?_ (le_regret' _ j a hp (b := o) (by rw [hTj]; simp))
      rw [chainU_update, chainU_update]
      simp only [hj0, ite_false, Function.update_self]
      rcases fin2_cases a with rfl | rfl <;> simp [o]
    have req : ∀ a a', regret (chain n) (T n t) j a ≤ regret (chain n) (T n t) j a' :=
      fun a a' => le_trans (rle a) (rge a')
    unfold RM; rw [hTj]
    ext a; simp [req, T, show ¬ (j.val < t + 1) by omega]

lemma iter_chain (n : ℕ) : ∀ t, t ≤ n → iter (chain n) t = T n t
  | 0, _ => by funext j; simp [iter, full, T]
  | t + 1, h => by
      have := iter_chain n t (by omega)
      show (RM (chain n))^[t + 1] (full (chain n)) = T n (t + 1)
      rw [Function.iterate_succ_apply', show (RM (chain n))^[t] (full (chain n)) = T n t from this]
      exact RM_T (by omega)

lemma chain_stable (n : ℕ) : RM (chain n) (T n n) = T n n := by
  funext j; exact RM_singleton _ j 1 (by simp [T, j.isLt]) |>.trans (by simp [T, j.isLt])

/-- The chain game needs exactly `n` steps. -/
theorem chain_steps (n : ℕ) (hn : 1 ≤ n) :
    iter (chain n) n ≠ iter (chain n) (n - 1) ∧ iter (chain n) (n + 1) = iter (chain n) n := by
  constructor
  · rw [iter_chain n n le_rfl, iter_chain n (n - 1) (by omega)]
    intro h
    have := congrFun h ⟨n - 1, by omega⟩
    simp [T] at this
    try omega
  · show (RM (chain n))^[n + 1] (full (chain n)) = iter (chain n) n
    rw [Function.iterate_succ_apply', show (RM (chain n))^[n] (full (chain n)) = T n n from
      iter_chain n n le_rfl, chain_stable, iter_chain n n le_rfl]

lemma maxActions_chain (n : ℕ) (hn : 1 ≤ n) : maxActions (chain n) = 2 := by
  unfold maxActions
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl)
    (Finset.le_sup (f := fun _ : Fin n => 2) (Finset.mem_univ ⟨0, hn⟩))

/-- With `n ≥ 3` players the number of steps exceeds `max |Aᵢ| = 2` by `n − 2`. -/
theorem chain_refutes (n : ℕ) (hn : 3 ≤ n) :
    iter (chain n) (maxActions (chain n) + 1) ≠ iter (chain n) (maxActions (chain n)) := by
  rw [maxActions_chain n (by omega), iter_chain n 3 hn, iter_chain n 2 (by omega)]
  intro h
  have := congrFun h ⟨2, by omega⟩
  simp [T] at this
  try omega


/-! ### Two players: a `(k+1) × (k+1)` game needing `2k` steps
Row `0` and column `0` survive.  Round `2t − 1` deletes column `t`, round `2t` deletes
row `t`.  With `L t = k + 1 − t`:
`u₁(t, t) = L t`, `u₁(t, 0) = −L t` for `t ≥ 1`, all other `u₁` entries `0`;
`u₂(0, t) = −L t` for `t ≥ 1`, `u₂(t − 1, t) = L t` for `t ≥ 2`, all other `u₂` entries `0`. -/

section TwoPlayer

variable (k : ℕ)

def fu1 (i j : Fin (k + 1)) : ℤ :=
  if i.val = 0 then 0 else if j.val = i.val then (k : ℤ) + 1 - i.val
  else if j.val = 0 then -((k : ℤ) + 1 - i.val) else 0

def fu2 (i j : Fin (k + 1)) : ℤ :=
  if j.val = 0 then 0 else if i.val = 0 then -((k : ℤ) + 1 - j.val)
  else if i.val + 1 = j.val then (k : ℤ) + 1 - j.val else 0

abbrev fam : Game (Fin 2) := sq (k + 1) (fu1 k) (fu2 k)

/-- `{0} ∪ {a, …, k}`. -/
def D (a : ℕ) : Finset (Fin (k + 1)) := Finset.univ.filter fun x => x.val = 0 ∨ a ≤ x.val

lemma mem_D {a : ℕ} {x : Fin (k + 1)} : x ∈ D k a ↔ x.val = 0 ∨ a ≤ x.val := by simp [D]

lemma zero_mem_D (a : ℕ) : (0 : Fin (k + 1)) ∈ D k a := by simp [D]

variable {k}

/-- Pair of sets. -/
def P2 (A B : Finset (Fin (k + 1))) : Sets (fam k) := fun i => if i = 0 then A else B

lemma mem_pi_P2 {A B : Finset (Fin (k + 1))} {a b : Fin (k + 1)} (ha : a ∈ A) (hb : b ∈ B) :
    ![a, b] ∈ Fintype.piFinset (P2 A B) := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  fin_cases i <;> simpa [P2]

lemma reg0_le {A B : Finset (Fin (k + 1))} (i : Fin (k + 1)) (v : ℕ)
    (h : ∀ j ∈ B, ∀ b ∈ A, fu1 k b j - fu1 k i j ≤ v) : regret (fam k) (P2 A B) 0 i ≤ v := by
  refine Finset.sup_le fun p hp => Finset.sup_le fun b hb => ?_
  have hp1 : p 1 ∈ B := by simpa [P2] using Fintype.mem_piFinset.1 hp 1
  have hb' : b ∈ A := by simpa [P2] using hb
  have := h (p 1) hp1 b hb'
  simp only [sq, if_true, Function.update_self,
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  omega

lemma le_reg0 {A B : Finset (Fin (k + 1))} (i : Fin (k + 1)) {j b : Fin (k + 1)}
    (hj : j ∈ B) (hb : b ∈ A) :
    fu1 k b j - fu1 k i j ≤ regret (fam k) (P2 A B) 0 i := by
  have := le_regret (fam k) (P2 A B) 0 i (p := ![b, j]) (mem_pi_P2 hb hj) (b := b)
    (by simpa [P2])
  simpa [sq, Function.update] using this

lemma reg1_le {A B : Finset (Fin (k + 1))} (j : Fin (k + 1)) (v : ℕ)
    (h : ∀ i ∈ A, ∀ c ∈ B, fu2 k i c - fu2 k i j ≤ v) : regret (fam k) (P2 A B) 1 j ≤ v := by
  refine Finset.sup_le fun p hp => Finset.sup_le fun c hc => ?_
  have hp0 : p 0 ∈ A := by simpa [P2] using Fintype.mem_piFinset.1 hp 0
  have hc' : c ∈ B := by simpa [P2] using hc
  have := h (p 0) hp0 c hc'
  simp only [sq, show (1 : Fin 2) ≠ 0 by decide, if_false, Function.update_self,
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  omega

lemma le_reg1 {A B : Finset (Fin (k + 1))} (j : Fin (k + 1)) {i c : Fin (k + 1)}
    (hi : i ∈ A) (hc : c ∈ B) :
    fu2 k i c - fu2 k i j ≤ regret (fam k) (P2 A B) 1 j := by
  have := le_regret (fam k) (P2 A B) 1 j (p := ![i, c]) (mem_pi_P2 hi hc) (b := c)
    (by simpa [P2])
  simpa [sq, Function.update] using this

/-- Characterising `RMᵢ(S)` by a regret threshold. -/
lemma RM_eq {ι : Type} [Fintype ι] [DecidableEq ι] {G : Game ι} {S : Sets G} {i : ι}
    (T : Finset (Fin (G.k i))) (v : ℕ) (hne : T.Nonempty) (hTS : T ⊆ S i)
    (hT : ∀ x ∈ T, regret G S i x ≤ v) (hlow : ∀ x ∈ S i, v ≤ regret G S i x)
    (hout : ∀ x ∈ S i, x ∉ T → v < regret G S i x) : RM G S i = T := by
  ext x
  simp only [RM, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hmin⟩
    by_contra hn
    obtain ⟨y, hy⟩ := hne
    have := hmin y (hTS hy); have := hT y hy; have := hout x hx hn
    omega
  · intro hx
    exact ⟨hTS hx, fun x' hx' => (hT x hx).trans (hlow x' hx')⟩

/-- The element `a` of `Fin (k + 1)`. -/
def e (a : ℕ) (h : a ≤ k) : Fin (k + 1) := ⟨a, by omega⟩

@[simp] lemma e_val (a : ℕ) (h : a ≤ k) : (e a h).val = a := rfl

lemma D_nonempty (a : ℕ) : (D k a).Nonempty := ⟨0, zero_mem_D k a⟩

lemma e_mem_D {a b : ℕ} (h : b ≤ k) (hab : a ≤ b) : e b h ∈ D k a := by
  rw [mem_D]; simp; omega

/-- Round `2a − 1`: column `a` goes. -/
lemma RM_cols {a : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k) :
    RM (fam k) (P2 (D k a) (D k a)) = P2 (D k a) (D k (a + 1)) := by
  have hk1 : k - a + a = k := Nat.sub_add_cancel hak
  have hk2 : k + 1 - a + a = k + 1 := Nat.sub_add_cancel (by omega)
  have h0 : RM (fam k) (P2 (D k a) (D k a)) 0 = D k a := by
    refine RM_eq (G := fam k) (D k a) (k + 1 - a) (D_nonempty a) (by simp [P2]) ?_ ?_ ?_
    · intro i hi
      refine reg0_le i _ fun j hj b hb => ?_
      rw [mem_D] at hj hb hi
      simp only [fu1]; split_ifs <;> (try split_ifs) <;> first | contradiction | omega
    · intro i hi
      have hi' : i.val = 0 ∨ a ≤ i.val := by simpa [P2, mem_D] using hi
      by_cases hia : i.val = a
      · have := le_reg0 (A := D k a) (B := D k a) i (zero_mem_D k a) (zero_mem_D k a)
        simp only [fu1, Fin.val_zero] at this; split_ifs at this <;> (try split_ifs at this) <;> (try split_ifs at this) <;> first | contradiction | omega
      · have := le_reg0 (A := D k a) (B := D k a) i (e_mem_D hak le_rfl) (e_mem_D hak le_rfl)
        simp only [fu1, e_val] at this; split_ifs at this <;> (try split_ifs at this) <;> (try split_ifs at this) <;> first | contradiction | omega
    · intro x hx hn; exact absurd (by simpa [P2] using hx) hn
  have h1 : RM (fam k) (P2 (D k a) (D k a)) 1 = D k (a + 1) := by
    refine RM_eq (G := fam k) (D k (a + 1)) (k - a) (D_nonempty _) ?_ ?_ ?_ ?_
    · intro x hx
      have := (mem_D k).1 hx
      show x ∈ D k a
      rw [mem_D]; omega
    · intro j hj
      refine reg1_le j _ fun i hi c hc => ?_
      rw [mem_D] at hj hi hc
      simp only [fu2]; split_ifs <;> (try split_ifs) <;> first | contradiction | omega
    · intro j hj
      have hj' : j.val = 0 ∨ a ≤ j.val := by simpa [P2, mem_D] using hj
      by_cases hka : a = k
      · omega
      by_cases hj1 : j.val = a + 1
      · have := le_reg1 (A := D k a) (B := D k a) j (zero_mem_D k a) (zero_mem_D k a)
        simp only [fu2, Fin.val_zero] at this; split_ifs at this <;> (try split_ifs at this) <;> (try split_ifs at this) <;> first | contradiction | omega
      · have := le_reg1 (A := D k a) (B := D k a) j (e_mem_D hak le_rfl)
          (e_mem_D (b := a + 1) (by omega) (by omega))
        simp only [fu2, e_val] at this; split_ifs at this <;> (try split_ifs at this) <;> (try split_ifs at this) <;> first | contradiction | omega
    · intro j hj hn
      have hj' : j.val = 0 ∨ a ≤ j.val := by simpa [P2, mem_D] using hj
      have hn' : ¬ (j.val = 0 ∨ a + 1 ≤ j.val) := by rwa [mem_D] at hn
      have := le_reg1 (A := D k a) (B := D k a) j (zero_mem_D k a) (zero_mem_D k a)
      simp only [fu2, Fin.val_zero] at this; split_ifs at this <;> (try split_ifs at this) <;> (try split_ifs at this) <;> first | contradiction | omega
  funext p; fin_cases p
  · exact h0
  · exact h1

/-- Round `2a`: row `a` goes. -/
lemma RM_rows {a : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k) :
    RM (fam k) (P2 (D k a) (D k (a + 1))) = P2 (D k (a + 1)) (D k (a + 1)) := by
  have hk1 : k - a + a = k := Nat.sub_add_cancel hak
  have hk2 : k + 1 - a + a = k + 1 := Nat.sub_add_cancel (by omega)
  have h0 : RM (fam k) (P2 (D k a) (D k (a + 1))) 0 = D k (a + 1) := by
    refine RM_eq (G := fam k) (D k (a + 1)) (k - a) (D_nonempty _) ?_ ?_ ?_ ?_
    · intro x hx
      have := (mem_D k).1 hx
      show x ∈ D k a
      rw [mem_D]; omega
    · intro i hi
      refine reg0_le i _ fun j hj b hb => ?_
      rw [mem_D] at hj hb hi
      simp only [fu1]; split_ifs <;> (try split_ifs) <;> first | contradiction | omega
    · intro i hi
      have hi' : i.val = 0 ∨ a ≤ i.val := by simpa [P2, mem_D] using hi
      by_cases hka : a = k
      · omega
      by_cases hi1 : i.val = a + 1
      · have := le_reg0 (A := D k a) (B := D k (a + 1)) i (zero_mem_D k _) (zero_mem_D k a)
        simp only [fu1, Fin.val_zero] at this; split_ifs at this <;> (try split_ifs at this) <;> (try split_ifs at this) <;> first | contradiction | omega
      · have := le_reg0 (A := D k a) (B := D k (a + 1)) i
          (e_mem_D (b := a + 1) (by omega) le_rfl) (e_mem_D (b := a + 1) (by omega) (by omega))
        simp only [fu1, e_val] at this; split_ifs at this <;> (try split_ifs at this) <;> (try split_ifs at this) <;> first | contradiction | omega
    · intro i hi hn
      have hi' : i.val = 0 ∨ a ≤ i.val := by simpa [P2, mem_D] using hi
      have hn' : ¬ (i.val = 0 ∨ a + 1 ≤ i.val) := by rwa [mem_D] at hn
      have := le_reg0 (A := D k a) (B := D k (a + 1)) i (zero_mem_D k _) (zero_mem_D k a)
      simp only [fu1, Fin.val_zero] at this; split_ifs at this <;> (try split_ifs at this) <;> (try split_ifs at this) <;> first | contradiction | omega
  have h1 : RM (fam k) (P2 (D k a) (D k (a + 1))) 1 = D k (a + 1) := by
    refine RM_eq (G := fam k) (D k (a + 1)) (k - a) (D_nonempty _) (by simp [P2]) ?_ ?_ ?_
    · intro j hj
      refine reg1_le j _ fun i hi c hc => ?_
      rw [mem_D] at hj hi hc
      simp only [fu2]; split_ifs <;> (try split_ifs) <;> first | contradiction | omega
    · intro j hj
      have hj' : j.val = 0 ∨ a + 1 ≤ j.val := by simpa [P2, mem_D] using hj
      by_cases hka : a = k
      · omega
      by_cases hj1 : j.val = a + 1
      · have := le_reg1 (A := D k a) (B := D k (a + 1)) j (zero_mem_D k a) (zero_mem_D k _)
        simp only [fu2, Fin.val_zero] at this; split_ifs at this <;> (try split_ifs at this) <;> (try split_ifs at this) <;> first | contradiction | omega
      · have := le_reg1 (A := D k a) (B := D k (a + 1)) j (e_mem_D hak le_rfl)
          (e_mem_D (b := a + 1) (by omega) le_rfl)
        simp only [fu2, e_val] at this; split_ifs at this <;> (try split_ifs at this) <;> (try split_ifs at this) <;> first | contradiction | omega
    · intro x hx hn; exact absurd (by simpa [P2] using hx) hn
  funext p; fin_cases p
  · exact h0
  · exact h1

lemma full_fam : full (fam k) = P2 (D k 1) (D k 1) := by
  funext p
  simp only [P2, ite_self]
  ext x
  simp only [full, Finset.mem_univ, true_iff, mem_D]
  omega

lemma iter_fam : ∀ t, t ≤ k →
    iter (fam k) (2 * t) = P2 (D k (t + 1)) (D k (t + 1)) ∧
    (t < k → iter (fam k) (2 * t + 1) = P2 (D k (t + 1)) (D k (t + 2)))
  | 0, _ => by
      refine ⟨by simp [iter, full_fam], fun h => ?_⟩
      show RM (fam k) (iter (fam k) 0) = _
      rw [show iter (fam k) 0 = P2 (D k 1) (D k 1) by simp [iter, full_fam]]
      exact RM_cols (le_refl 1) (by omega)
  | t + 1, h => by
      have ih := (iter_fam t (by omega)).2 (by omega)
      have e : iter (fam k) (2 * (t + 1)) = P2 (D k (t + 2)) (D k (t + 2)) := by
        show (RM (fam k))^[2 * t + 1 + 1] (full (fam k)) = _
        rw [Function.iterate_succ_apply']
        change RM (fam k) (iter (fam k) (2 * t + 1)) = _
        rw [ih]; exact RM_rows (by omega) (by omega)
      refine ⟨e, fun h2 => ?_⟩
      show (RM (fam k))^[2 * (t + 1) + 1] (full (fam k)) = _
      rw [Function.iterate_succ_apply']
      change RM (fam k) (iter (fam k) (2 * (t + 1))) = _
      rw [e]; exact RM_cols (by omega) (by omega)

/-- The `(k+1) × (k+1)` game needs exactly `2k` steps, the most possible. -/
theorem fam_steps (hk : 1 ≤ k) :
    iter (fam k) (2 * k) ≠ iter (fam k) (2 * k - 1) ∧
    iter (fam k) (2 * k + 1) = iter (fam k) (2 * k) := by
  have h1 := (iter_fam (k := k) k le_rfl).1
  have h2 := (iter_fam (k := k) (k - 1) (by omega)).2 (by omega)
  rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega, show k - 1 + 1 = k by omega,
    show k - 1 + 2 = k + 1 by omega] at h2
  constructor
  · rw [h1, h2]; intro h
    have := congrFun h 0
    simp only [P2, if_true] at this
    have hm : (⟨k, by omega⟩ : Fin (k + 1)) ∈ D k k := by rw [mem_D]; simp
    rw [← this, mem_D] at hm; simp at hm; omega
  · show (RM (fam k))^[2 * k + 1] (full (fam k)) = _
    rw [Function.iterate_succ_apply']
    change RM (fam k) (iter (fam k) (2 * k)) = _
    rw [h1]
    funext p
    have hs : D k (k + 1) = {0} := by
      ext x; simp [D]; omega
    have key : ∀ S : Sets (fam k), S p = {0} → RM (fam k) S p = {0} := by
      intro S h
      unfold RM; rw [h]; ext a
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, fun a' ha' => by rw [ha']⟩
    have hp : P2 (D k (k + 1)) (D k (k + 1)) p = {0} := by
      fin_cases p <;> simp [P2, hs]
    rw [key _ hp, hp]

lemma maxActions_fam : maxActions (fam k) = k + 1 := by
  unfold maxActions
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl)
    (Finset.le_sup (f := fun _ : Fin 2 => k + 1) (Finset.mem_univ 0))

/-- For `k ≥ 2` the excess over `max |Aᵢ| = k + 1` is `k − 1`, unbounded. -/
theorem fam_refutes (hk : 2 ≤ k) :
    iter (fam k) (maxActions (fam k) + 1) ≠ iter (fam k) (maxActions (fam k)) := by
  rw [maxActions_fam]
  intro h
  have hmem : ∀ {a b : ℕ}, 1 ≤ a → a ≤ k → a < b → D k a ≠ D k b := by
    intro a b h1 h2 h3 he
    have : (⟨a, by omega⟩ : Fin (k + 1)) ∈ D k a := by rw [mem_D]; simp
    rw [he, mem_D] at this; simp at this; omega
  rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- `k + 1 = 2t`: step `2t` keeps columns `D (t+1)`, step `2t+1` drops column `t+1`
    have e1 := (iter_fam (k := k) t (by omega)).1
    have e2 := (iter_fam (k := k) t (by omega)).2 (by omega)
    rw [show k + 1 + 1 = 2 * t + 1 by omega, show k + 1 = 2 * t by omega, e1, e2] at h
    have := congrFun h 1
    simp only [P2, show ((1 : Fin 2) = 0) = False by decide, if_false] at this
    exact hmem (a := t + 1) (b := t + 2) (by omega) (by omega) (by omega) this.symm
  · -- `k + 1 = 2t + 1`: step `2t+2` drops row `t+1`
    have e1 := (iter_fam (k := k) t (by omega)).2 (by omega)
    have e2 := (iter_fam (k := k) (t + 1) (by omega)).1
    rw [show k + 1 + 1 = 2 * (t + 1) by omega, show k + 1 = 2 * t + 1 by omega, e1, e2] at h
    have := congrFun h 0
    simp only [P2, if_true] at this
    exact hmem (a := t + 1) (b := t + 2) (by omega) (by omega) (by omega) this.symm

end TwoPlayer
#print axioms fam_steps
#print axioms fam_refutes

end IRM

#print axioms IRM.not_conjecture
#print axioms IRM.G4_not_converged
#print axioms IRM.G5_converged
#print axioms IRM.chain_steps
#print axioms IRM.chain_refutes
