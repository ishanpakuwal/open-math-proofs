import Mathlib

/-!
# Reifegerste's Conjecture 5.2

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.

A. Reifegerste, *On the diagram of Schröder permutations*, Electron. J. Combin. 9(2) (2003), #R8,
Conjecture 5.2: for `m ≥ 3`, `k ≥ 3` and all `n`,
`|S_n(T_m ∪ {12⋯k})| = |S_n(T_m ∪ {213⋯k})|`, where `T_m` is the set of `τ ∈ S_m` with
`τ_{m-1} = m` and `τ_m = m - 1`.

Permutations of `{0, …, n-1}` are `Equiv.Perm (Fin n)`. `contains σ τ` (for `τ : Fin m → ℕ`)
says that some `m` positions `f 0 < ⋯ < f (m-1)` carry values in the same relative order as
`τ`; `inc k` is `12⋯k`, `p213 k` is `213⋯k`, and `containsT m σ` says that `σ` contains some
pattern of `T_m` (indices are 0-based here, so `τ (m-2) = m-1` and `τ (m-1) = m-2`).
The main theorem is `Reif.conjecture_5_2'`.

The proof follows the write-up: the set `C` of cells with an increasing sequence of `k - 2`
points NE of them (`inC`), Lemma 1 (`inC_nonC`, `con_inc`, `con_213`), Lemma 2 (`inC_replace`,
`key_replace`), Lemma 0 (`con_T`), Lemma 3 (`lemma3`) and the invariance of condition (★)
(`star_of_key`, `N_eq`). Instead of building the two extremal placements on the board
explicitly, the permutations are grouped by `key` (the set `C` and the non-`C` points); in each
group the `12⋯k`-avoider is a minimiser of `W σ = Σ i·σ(i)` and the `213⋯k`-avoider a
maximiser (a swap of two `C`-points stays in the group and changes `W`), and each is unique
(`uniq`).
-/

section RF1
open Finset

namespace Reif

variable {n : ℕ}

/-- The cell `(a, b)` has an increasing sequence of `j + 1` points of `σ` strictly NE of it.
(With `k = j + 3`, this is the set `C` of the write-up.) -/
def inC (j : ℕ) (σ : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  ∃ z : Fin (j + 1) → Fin n, StrictMono z ∧ StrictMono (σ ∘ z) ∧ ∀ t, a < z t ∧ b < σ (z t)

variable {j : ℕ}

lemma inC_mono {σ : Equiv.Perm (Fin n)} {a b a' b' : Fin n} (h : inC j σ a b)
    (ha : a' ≤ a) (hb : b' ≤ b) : inC j σ a' b' := by
  obtain ⟨z, h1, h2, h3⟩ := h
  exact ⟨z, h1, h2, fun t => ⟨lt_of_le_of_lt ha (h3 t).1, lt_of_le_of_lt hb (h3 t).2⟩⟩

/-- Lemma 1(a): a cell of `C` has such a sequence made of non-`C` points. -/
lemma inC_nonC {σ : Equiv.Perm (Fin n)} {a b : Fin n} (h : inC j σ a b) :
    ∃ z : Fin (j + 1) → Fin n, StrictMono z ∧ StrictMono (σ ∘ z) ∧
      ∀ t, a < z t ∧ b < σ (z t) ∧ ¬ inC j σ (z t) (σ (z t)) := by
  classical
  let S := univ.filter (fun z : Fin (j + 1) → Fin n =>
    StrictMono z ∧ StrictMono (σ ∘ z) ∧ ∀ t, a < z t ∧ b < σ (z t))
  have hS : S.Nonempty := by obtain ⟨z, hz⟩ := h; exact ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩
  obtain ⟨z, hz, hmax⟩ := S.exists_max_image (fun z => z 0) hS
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hz
  refine ⟨z, h1, h2, fun t => ⟨(h3 t).1, (h3 t).2, ?_⟩⟩
  rintro ⟨w, w1, w2, w3⟩
  have hw : w ∈ S := mem_filter.2 ⟨mem_univ _, w1, w2,
    fun s => ⟨((h3 t).1).trans (w3 s).1, ((h3 t).2).trans (w3 s).2⟩⟩
  have h4 := hmax w hw
  have h0 : z 0 ≤ z t := h1.monotone (Fin.zero_le t)
  exact absurd (lt_of_le_of_lt h0 (w3 0).1) (not_lt.2 h4)

/-- Lemma 2: moving the `C`-points inside `C` does not change `C`. -/
lemma inC_replace {σ σ' : Equiv.Perm (Fin n)}
    (h1 : ∀ i, ¬ inC j σ i (σ i) → σ' i = σ i)
    (h2 : ∀ i, inC j σ i (σ i) → inC j σ i (σ' i)) (a b : Fin n) :
    inC j σ' a b ↔ inC j σ a b := by
  constructor
  · rintro ⟨z, z1, z2, z3⟩
    by_cases hc : ∃ t, inC j σ (z t) (σ (z t))
    · obtain ⟨t, ht⟩ := hc
      exact inC_mono (h2 _ ht) (z3 t).1.le (z3 t).2.le
    · push_neg at hc
      refine ⟨z, z1, ?_, fun t => ?_⟩
      · intro s t hst; have := z2 hst; simp only [Function.comp] at this ⊢
        rwa [h1 _ (hc s), h1 _ (hc t)] at this
      · rw [← h1 _ (hc t)]; exact z3 t
  · intro h
    obtain ⟨z, z1, z2, z3⟩ := inC_nonC h
    refine ⟨z, z1, ?_, fun t => ?_⟩
    · intro s t hst; have := z2 hst; simp only [Function.comp] at this ⊢
      rwa [h1 _ (z3 s).2.2, h1 _ (z3 t).2.2]
    · rw [h1 _ (z3 t).2.2]; exact ⟨(z3 t).1, (z3 t).2.1⟩

open Classical in
/-- The fibre data: the set `C` and the non-`C` points. -/
noncomputable def key (j : ℕ) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) × (Fin n → Option (Fin n)) :=
  (univ.filter (fun c => inC j σ c.1 c.2), fun i => if inC j σ i (σ i) then none else some (σ i))

lemma key_replace {σ σ' : Equiv.Perm (Fin n)}
    (h1 : ∀ i, ¬ inC j σ i (σ i) → σ' i = σ i)
    (h2 : ∀ i, inC j σ i (σ i) → inC j σ i (σ' i)) : key j σ' = key j σ := by
  have hC := inC_replace h1 h2
  unfold key
  refine Prod.ext ?_ ?_
  · ext c; simp [hC]
  · funext i
    by_cases hi : inC j σ i (σ i)
    · simp [hi, (hC _ _).2 (h2 _ hi)]
    · simp [hi, h1 i hi, hC]

lemma key_inC {σ σ' : Equiv.Perm (Fin n)} (h : key j σ' = key j σ) (a b : Fin n) :
    inC j σ' a b ↔ inC j σ a b := by
  classical
  have := congrArg Prod.fst h
  simp only [key, Finset.ext_iff, mem_filter, mem_univ, true_and, Prod.forall] at this
  convert this a b

lemma key_nc {σ σ' : Equiv.Perm (Fin n)} (h : key j σ' = key j σ) (i : Fin n) :
    (inC j σ' i (σ' i) ↔ inC j σ i (σ i)) ∧ (¬ inC j σ i (σ i) → σ' i = σ i) := by
  classical
  have := congrFun (congrArg Prod.snd h) i
  simp only [key] at this
  by_cases h1 : inC j σ' i (σ' i) <;> by_cases h2 : inC j σ i (σ i) <;> simp_all

/-- `W σ = Σ i σ(i)`. -/
def W (σ : Equiv.Perm (Fin n)) : ℤ := ∑ i : Fin n, ((i : ℕ) : ℤ) * ((σ i : ℕ) : ℤ)

lemma W_swap (σ : Equiv.Perm (Fin n)) {p q : Fin n} (hpq : p ≠ q) :
    W (σ * Equiv.swap p q) - W σ = (((q : ℕ) : ℤ) - (p : ℕ)) * (((σ p : ℕ) : ℤ) - (σ q : ℕ)) := by
  unfold W
  rw [← sum_sub_distrib, Fintype.sum_eq_add p q hpq]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  · rintro i ⟨hp, hq⟩
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp hq]

lemma key_swap {σ : Equiv.Perm (Fin n)} {p q : Fin n}
    (hpq' : inC j σ p (σ q)) (hqp : inC j σ q (σ p)) (hpp : inC j σ p (σ p))
    (hqq : inC j σ q (σ q)) : key j (σ * Equiv.swap p q) = key j σ := by
  apply key_replace
  · intro i hi
    have hp : i ≠ p := by rintro rfl; exact hi hpp
    have hq : i ≠ q := by rintro rfl; exact hi hqq
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp hq]
  · intro i hi
    by_cases hp : i = p
    · subst hp; simpa [Equiv.Perm.mul_apply] using hpq'
    by_cases hq : i = q
    · subst hq; simpa [Equiv.Perm.mul_apply] using hqp
    simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp hq] using hi

end Reif

end RF1

section RF2
open Finset

namespace Reif
variable {n j : ℕ}

/-- `σ` contains the pattern whose values are `τ` (only their relative order matters). -/
def contains {m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Fin m → ℕ) : Prop :=
  ∃ f : Fin m → Fin n, StrictMono f ∧ ∀ a b, σ (f a) < σ (f b) ↔ τ a < τ b

/-- The pattern `12⋯k`. -/
def inc (k : ℕ) : Fin k → ℕ := fun a => a
/-- The pattern `213⋯k`. -/
def p213 (k : ℕ) : Fin k → ℕ := fun a => if (a : ℕ) = 0 then 1 else if (a : ℕ) = 1 then 0 else a

lemma contains_iff {m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Fin m → ℕ) (e : Equiv.Perm (Fin m))
    (he : ∀ a, τ a = (e a : ℕ)) :
    contains σ τ ↔ ∃ f : Fin m → Fin n, StrictMono f ∧ StrictMono (σ ∘ f ∘ e.symm) := by
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, fun a b hab => ?_⟩
    simp only [Function.comp]
    rw [h, he, he]; simpa [← Fin.lt_def] using hab
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, fun a b => ?_⟩
    rw [he, he, ← Fin.lt_def]
    have := h.lt_iff_lt (a := e a) (b := e b); simpa [Function.comp] using this

lemma sm3 {α : Type*} [Preorder α] (g : Fin (j + 3) → α) :
    StrictMono g ↔ g ⟨0, by omega⟩ < g ⟨1, by omega⟩ ∧ g ⟨1, by omega⟩ < g ⟨2, by omega⟩ ∧
      StrictMono (fun t : Fin (j + 1) => g ⟨t + 2, by omega⟩) := by
  constructor
  · intro h
    refine ⟨h (Fin.mk_lt_mk.2 (by omega)), h (Fin.mk_lt_mk.2 (by omega)), fun s t hst => h ?_⟩
    rw [Fin.lt_def] at hst ⊢; simp; omega
  · rintro ⟨h0, h1, h2⟩
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rcases i with ⟨i, hi⟩
    rcases Nat.lt_or_ge i 2 with h | h
    · interval_cases i
      · convert h0 using 2 <;> simp [Fin.ext_iff]
      · convert h1 using 2 <;> simp [Fin.ext_iff]
    · obtain ⟨t, rfl⟩ : ∃ t, i = t + 2 := ⟨i - 2, by omega⟩
      have := h2 (show (⟨t, by omega⟩ : Fin (j + 1)) < ⟨t + 1, by omega⟩ from Fin.mk_lt_mk.2 (by omega))
      convert this using 2 <;> simp [Fin.ext_iff] <;> omega

/-- Build the sequence `p, q, z_0, z_1, …`. -/
def mk3 (p q : Fin n) (z : Fin (j + 1) → Fin n) : Fin (j + 3) → Fin n :=
  fun a => if (a : ℕ) = 0 then p else if (a : ℕ) = 1 then q else z ⟨a - 2, by omega⟩

@[simp] lemma mk3_0 (p q : Fin n) (z : Fin (j + 1) → Fin n) : mk3 p q z ⟨0, by omega⟩ = p := rfl
@[simp] lemma mk3_1 (p q : Fin n) (z : Fin (j + 1) → Fin n) : mk3 p q z ⟨1, by omega⟩ = q := rfl
@[simp] lemma mk3_2 (p q : Fin n) (z : Fin (j + 1) → Fin n) (t : ℕ) (ht : t + 2 < j + 3) :
    mk3 p q z ⟨t + 2, ht⟩ = z ⟨t, by omega⟩ := by
  simp [mk3]

lemma mk3_mono {p q : Fin n} {z : Fin (j + 1) → Fin n} (hpq : p < q) (hq : q < z 0)
    (hz : StrictMono z) : StrictMono (mk3 p q z) := by
  rw [sm3]; simp only [mk3_0, mk3_1, mk3_2]
  exact ⟨hpq, hq, fun s t h => hz h⟩

/-- Lemma 1(b): `σ` contains `12⋯k` iff some point lies SW of a `C`-point. -/
lemma con_inc (σ : Equiv.Perm (Fin n)) :
    contains σ (inc (j + 3)) ↔ ∃ p q, p < q ∧ σ p < σ q ∧ inC j σ q (σ q) := by
  rw [contains_iff σ (inc (j + 3)) (Equiv.refl _) (fun a => rfl)]
  simp only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id]
  constructor
  · rintro ⟨f, hf, hs⟩
    rw [sm3] at hf hs
    obtain ⟨f0, f1, f2⟩ := hf
    obtain ⟨s0, s1, s2⟩ := hs
    refine ⟨_, _, f0, s0, fun t => f ⟨t + 2, by omega⟩, f2, s2, fun t => ?_⟩
    have ht : (⟨0, by omega⟩ : Fin (j + 1)) ≤ t := Fin.zero_le t
    exact ⟨f1.trans_le (f2.monotone ht), s1.trans_le (s2.monotone ht)⟩
  · rintro ⟨p, q, hpq, hs, z, z1, z2, z3⟩
    refine ⟨mk3 p q z, mk3_mono hpq (z3 0).1 z1, ?_⟩
    rw [sm3]; simp only [Function.comp, mk3_0, mk3_1, mk3_2]
    exact ⟨hs, (z3 0).2, fun s t h => z2 h⟩

lemma p213_eq (a : Fin (j + 3)) :
    p213 (j + 3) a = (Equiv.swap (⟨0, by omega⟩ : Fin (j + 3)) ⟨1, by omega⟩ a : ℕ) := by
  unfold p213
  by_cases h0 : (a : ℕ) = 0
  · have : a = ⟨0, by omega⟩ := Fin.ext h0
    rw [this]; simp
  by_cases h1 : (a : ℕ) = 1
  · have : a = ⟨1, by omega⟩ := Fin.ext h1
    rw [this]; simp
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => h0 (by simp [h])) (fun h => h1 (by simp [h]))]
  simp [h0, h1]

/-- Lemma 1(c): `σ` contains `213⋯k` iff two points form an inversion whose cell
`(x_Q, y_P)` is in `C`. -/
lemma con_213 (σ : Equiv.Perm (Fin n)) :
    contains σ (p213 (j + 3)) ↔ ∃ p q, p < q ∧ σ q < σ p ∧ inC j σ q (σ p) := by
  rw [contains_iff σ _ _ p213_eq]
  simp only [Equiv.symm_swap]
  constructor
  · rintro ⟨f, hf, hs⟩
    rw [sm3] at hf hs
    obtain ⟨f0, f1, f2⟩ := hf
    simp only [Function.comp] at hs
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hs
    obtain ⟨s0, s1, s2⟩ := hs
    have e2 : ∀ t : Fin (j + 1), Equiv.swap (⟨0, by omega⟩ : Fin (j + 3)) ⟨1, by omega⟩
        ⟨t + 2, by omega⟩ = ⟨t + 2, by omega⟩ := fun t =>
      Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; simp at this)
        (fun h => by have := congrArg Fin.val h; simp at this)
    simp only [e2] at s1 s2
    refine ⟨_, _, f0, s0, fun t => f ⟨t + 2, by omega⟩, f2, s2, fun t => ?_⟩
    have ht : (⟨0, by omega⟩ : Fin (j + 1)) ≤ t := Fin.zero_le t
    exact ⟨f1.trans_le (f2.monotone ht), s1.trans_le (s2.monotone ht)⟩
  · rintro ⟨p, q, hpq, hs, z, z1, z2, z3⟩
    refine ⟨mk3 p q z, mk3_mono hpq (z3 0).1 z1, ?_⟩
    rw [sm3]; simp only [Function.comp]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    have e2 : ∀ t : Fin (j + 1), Equiv.swap (⟨0, by omega⟩ : Fin (j + 3)) ⟨1, by omega⟩
        ⟨t + 2, by omega⟩ = ⟨t + 2, by omega⟩ := fun t =>
      Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; simp at this)
        (fun h => by have := congrArg Fin.val h; simp at this)
    simp only [e2, mk3_0, mk3_1, mk3_2]
    exact ⟨hs, (z3 0).2, fun s t h => z2 h⟩

end Reif

end RF2

section RF3
open Finset

namespace Reif
variable {n : ℕ}

/-- `T_m`: the permutations `τ ∈ S_m` with `τ_{m-1} = m` and `τ_m = m - 1` (0-based here). -/
def Tm (m : ℕ) : Set (Equiv.Perm (Fin m)) :=
  {τ | ∀ a : Fin m, ((a : ℕ) = m - 2 → (τ a : ℕ) = m - 1) ∧ ((a : ℕ) = m - 1 → (τ a : ℕ) = m - 2)}

/-- `σ` contains some pattern of `T_m`. -/
def containsT (m : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ τ ∈ Tm m, contains σ (fun a => (τ a : ℕ))

open Classical in
/-- Number of points strictly SW of the cell `(a, b)`. -/
noncomputable def N (σ : Equiv.Perm (Fin n)) (a b : Fin n) : ℕ :=
  (univ.filter fun i => i < a ∧ σ i < b).card

lemma low_card {l : ℕ} (s : Finset (Fin (l + 3)))
    (h : ∀ t : Fin (l + 1), (⟨t, by omega⟩ : Fin (l + 3)) ∈ s) : l + 1 ≤ s.card := by
  have := card_le_card (show univ.image (fun t : Fin (l + 1) => (⟨t, by omega⟩ : Fin (l + 3))) ⊆ s
    from by intro x hx; obtain ⟨t, -, rfl⟩ := mem_image.1 hx; exact h t)
  rwa [card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
    card_univ, Fintype.card_fin] at this

/-- Lemma 0: `σ` contains a pattern of `T_m` iff some inversion has at least `m - 2` points
strictly SW of its corner. -/
lemma con_T (l : ℕ) (σ : Equiv.Perm (Fin n)) :
    containsT (l + 3) σ ↔ ∃ p q, p < q ∧ σ q < σ p ∧ l + 1 ≤ N σ p (σ q) := by
  classical
  constructor
  · rintro ⟨τ, hτ, f, hf, h⟩
    replace h : ∀ a b, σ (f a) < σ (f b) ↔ (τ a : ℕ) < τ b := h
    have hA := (hτ ⟨l + 1, by omega⟩).1 (by simp)
    have hB := (hτ ⟨l + 2, by omega⟩).2 (by simp)
    simp only [show l + 3 - 1 = l + 2 by omega, show l + 3 - 2 = l + 1 by omega] at hA hB
    refine ⟨f ⟨l + 1, by omega⟩, f ⟨l + 2, by omega⟩, hf (Fin.mk_lt_mk.2 (by omega)),
      (h _ _).2 (by omega), ?_⟩
    have key : ∀ t : Fin (l + 1), f ⟨t, by omega⟩ ∈ univ.filter
        (fun i => i < f ⟨l + 1, by omega⟩ ∧ σ i < σ (f ⟨l + 2, by omega⟩)) := by
      intro t
      have h1 : (τ ⟨t, by omega⟩ : ℕ) ≠ l + 2 := fun e => by
        have := τ.injective (Fin.ext (e.trans hA.symm)); simp [Fin.ext_iff] at this; omega
      have h2 : (τ ⟨t, by omega⟩ : ℕ) ≠ l + 1 := fun e => by
        have := τ.injective (Fin.ext (e.trans hB.symm)); simp [Fin.ext_iff] at this; omega
      have h3 := (τ ⟨t, by omega⟩).isLt
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hf (Fin.mk_lt_mk.2 (by omega)), (h _ _).2 (by rw [hB]; omega)⟩
    unfold N
    calc l + 1 = (univ.image fun t : Fin (l + 1) => f ⟨t, by omega⟩).card := by
          rw [card_image_of_injective, card_univ, Fintype.card_fin]
          intro a b e; have := hf.injective e; simpa [Fin.ext_iff] using this
      _ ≤ _ := card_le_card (fun x hx => by obtain ⟨t, -, rfl⟩ := mem_image.1 hx; exact key t)
  · rintro ⟨p, q, hpq, hqp, hN⟩
    unfold N at hN
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hN
    let e := S.orderEmbOfFin hcard
    have he : ∀ t, e t < p ∧ σ (e t) < σ q := fun t => by
      have := hS (S.orderEmbOfFin_mem hcard t); simpa using this
    let f : Fin (l + 3) → Fin n := fun a =>
      if h : (a : ℕ) < l + 1 then e ⟨a, h⟩ else if (a : ℕ) = l + 1 then p else q
    have fl : ∀ (a : Fin (l + 3)) (h : (a : ℕ) < l + 1), f a = e ⟨a, h⟩ := fun a h => dif_pos h
    have fp : f ⟨l + 1, by omega⟩ = p := by simp [f]
    have fq : f ⟨l + 2, by omega⟩ = q := by simp [f]
    have hf : StrictMono f := by
      intro a b hab
      rw [Fin.lt_def] at hab
      by_cases hb : (b : ℕ) < l + 1
      · rw [fl a (by omega), fl b hb]; exact e.strictMono (Fin.mk_lt_mk.2 hab)
      by_cases ha : (a : ℕ) < l + 1
      · rw [fl a ha]
        rcases (show (b : ℕ) = l + 1 ∨ (b : ℕ) = l + 2 by omega) with h | h
        · have : b = ⟨l + 1, by omega⟩ := Fin.ext h
          rw [this, fp]; exact (he _).1
        · have : b = ⟨l + 2, by omega⟩ := Fin.ext h
          rw [this, fq]; exact (he _).1.trans hpq
      · have := b.isLt
        have h1 : a = ⟨l + 1, by omega⟩ := Fin.ext (by simp; omega)
        have h2 : b = ⟨l + 2, by omega⟩ := Fin.ext (by simp; omega)
        rw [h1, h2, fp, fq]; exact hpq
    let g : Fin (l + 3) → Fin n := fun a => σ (f a)
    have ginj : Function.Injective g := σ.injective.comp hf.injective
    let cnt : Fin (l + 3) → ℕ := fun a => (univ.filter fun b => g b < g a).card
    have cnt_lt : ∀ a a', g a < g a' → cnt a < cnt a' := by
      intro a a' h
      apply card_lt_card
      rw [ssubset_iff_of_subset (fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.trans h)]
      exact ⟨a, by simp [h], by simp⟩
    have cnt_bd : ∀ a, cnt a < l + 3 := by
      intro a
      have : (univ.filter fun b => g b < g a) ⊆ univ.erase a := fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx
        exact mem_erase.2 ⟨fun h => by subst h; exact lt_irrefl _ hx, mem_univ _⟩
      have := card_le_card this
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
      show (univ.filter fun b => g b < g a).card < l + 3; omega
    let τ0 : Fin (l + 3) → Fin (l + 3) := fun a => ⟨cnt a, cnt_bd a⟩
    have inj : Function.Injective τ0 := by
      intro a a' h
      have h' : cnt a = cnt a' := congrArg Fin.val h
      by_contra hne
      rcases lt_trichotomy (g a) (g a') with hl | he' | hl
      · exact absurd h' (cnt_lt _ _ hl).ne
      · exact hne (ginj he')
      · exact absurd h' (cnt_lt _ _ hl).ne'
    let τ := Equiv.ofBijective τ0 (Finite.injective_iff_bijective.1 inj)
    have hτv : ∀ a, (τ a : ℕ) = cnt a := fun a => rfl
    have hpat : ∀ a b, σ (f a) < σ (f b) ↔ (τ a : ℕ) < τ b := by
      intro a b
      rw [hτv, hτv]
      refine ⟨cnt_lt a b, fun hc => ?_⟩
      by_contra hn
      push_neg at hn
      rcases hn.eq_or_lt with he' | hl
      · have := ginj he'; subst this; exact lt_irrefl _ hc
      · exact absurd hc (not_lt.2 (cnt_lt _ _ hl).le)
    have c2lo : l + 1 ≤ cnt ⟨l + 2, by omega⟩ := by
      apply low_card
      intro t
      simp only [mem_filter, mem_univ, true_and, g]
      rw [fq, fl _ t.isLt]; exact (he _).2
    have c12 : cnt ⟨l + 2, by omega⟩ < cnt ⟨l + 1, by omega⟩ :=
      cnt_lt _ _ (by simp only [g]; rw [fp, fq]; exact hqp)
    have c1 := cnt_bd ⟨l + 1, by omega⟩
    refine ⟨τ, fun a => ⟨fun ha => ?_, fun ha => ?_⟩, f, hf, hpat⟩
    · have : a = ⟨l + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [this, hτv]; omega
    · have : a = ⟨l + 2, by omega⟩ := Fin.ext (by simp; omega)
      rw [this, hτv]; omega

end Reif

end RF3

section RF4
open Finset

namespace Reif
variable {n j : ℕ}

lemma N_mono (σ : Equiv.Perm (Fin n)) {a b a' b' : Fin n} (ha : a ≤ a') (hb : b ≤ b') :
    N σ a b ≤ N σ a' b' := by
  classical
  unfold N
  exact card_le_card (fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨hi.1.trans_le ha, hi.2.trans_le hb⟩)

/-- Lemma 3. -/
lemma lemma3 (σ : Equiv.Perm (Fin n))
    (hav : ¬ contains σ (inc (j + 3)) ∨ ¬ contains σ (p213 (j + 3)))
    {p q : Fin n} (hpq : p < q) (hqp : σ q < σ p) (hN : 1 ≤ N σ p (σ q)) :
    ∃ p' q', p' < q' ∧ σ q' < σ p' ∧ ¬ inC j σ p' (σ q') ∧ N σ p (σ q) ≤ N σ p' (σ q') := by
  classical
  let S := univ.filter (fun r : Fin n × Fin n =>
    r.1 < r.2 ∧ σ r.2 < σ r.1 ∧ p ≤ r.1 ∧ σ q ≤ σ r.2)
  have hS : S.Nonempty := ⟨(p, q), by simp [S, hpq, hqp]⟩
  obtain ⟨⟨p', q'⟩, hr, hmax⟩ := S.exists_max_image (fun r => (r.1 : ℕ) + (σ r.2 : ℕ)) hS
  simp only [S, mem_filter, mem_univ, true_and] at hr
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have hNN : N σ p (σ q) ≤ N σ p' (σ q') := N_mono σ h3 h4
  refine ⟨p', q', h1, h2, ?_, hNN⟩
  rintro ⟨z, z1, z2, z3⟩
  have zge : ∀ t, z 0 ≤ z t ∧ σ (z 0) ≤ σ (z t) := fun t =>
    ⟨z1.monotone (Fin.zero_le t), z2.monotone (Fin.zero_le t)⟩
  obtain ⟨w1, w2⟩ := z3 0
  by_cases c1 : σ (z 0) < σ p'
  · have := hmax (p', z 0) (by simp [S, w1, c1, h3, h4.trans w2.le])
    simp only at this
    have : (σ q' : ℕ) < σ (z 0) := w2
    omega
  by_cases c2 : z 0 < q'
  · have := hmax (z 0, q') (by simp [S, c2, w2, h3.trans w1.le, h4])
    simp only at this
    have : (p' : ℕ) < z 0 := w1
    omega
  push_neg at c1 c2
  have c1' : σ p' < σ (z 0) := lt_of_le_of_ne c1 (fun h => by
    have := σ.injective h; rw [this] at w1; exact lt_irrefl _ w1)
  have c2' : q' < z 0 := lt_of_le_of_ne c2 (fun h => by rw [h] at w2; exact lt_irrefl _ w2)
  rcases hav with hav | hav
  · apply hav
    have hpos : 0 < N σ p' (σ q') := by omega
    unfold N at hpos
    obtain ⟨i, hi⟩ := card_pos.1 hpos
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [con_inc]
    exact ⟨i, q', hi.1.trans h1, hi.2, z, z1, z2, fun t =>
      ⟨c2'.trans_le (zge t).1, w2.trans_le (zge t).2⟩⟩
  · apply hav
    rw [con_213]
    exact ⟨p', q', h1, h2, z, z1, z2, fun t =>
      ⟨c2'.trans_le (zge t).1, c1'.trans_le (zge t).2⟩⟩

/-- Condition (★). -/
def star (j l : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ p q, p < q ∧ σ q < σ p ∧ ¬ inC j σ p (σ q) ∧ l + 1 ≤ N σ p (σ q)

lemma T_iff_star (l : ℕ) (σ : Equiv.Perm (Fin n))
    (hav : ¬ contains σ (inc (j + 3)) ∨ ¬ contains σ (p213 (j + 3))) :
    containsT (l + 3) σ ↔ star j l σ := by
  rw [con_T]
  constructor
  · rintro ⟨p, q, hpq, hqp, hN⟩
    obtain ⟨p', q', h1, h2, h3, h4⟩ := lemma3 σ hav hpq hqp (by omega)
    exact ⟨p', q', h1, h2, h3, hN.trans h4⟩
  · rintro ⟨p, q, h1, h2, -, h4⟩
    exact ⟨p, q, h1, h2, h4⟩

/-- Counting identity behind "same counts" for a cell outside `C`. -/
lemma N_split (σ : Equiv.Perm (Fin n)) {a b : Fin n} (hab : ¬ inC j σ a b) [DecidablePred (fun i => inC j σ i (σ i))] :
    N σ a b + (univ.filter fun i => inC j σ i (σ i) ∧ b ≤ σ i).card =
      (univ.filter fun i => ¬ inC j σ i (σ i) ∧ i < a ∧ σ i < b).card +
      (univ.filter fun i => inC j σ i (σ i) ∧ i < a).card := by
  classical
  unfold N
  simp only [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hc : inC j σ i (σ i)
  · have : b ≤ σ i → i < a := fun hb => by
      by_contra ha; push_neg at ha; exact hab (inC_mono hc ha hb)
    by_cases h1 : i < a <;> by_cases h2 : σ i < b <;> simp [hc, h1, h2] <;>
      first | omega | (exact absurd (this (not_lt.1 h2)) h1) | skip
  · by_cases h1 : i < a <;> by_cases h2 : σ i < b <;> simp [hc, h1, h2]

lemma card_ge (σ : Equiv.Perm (Fin n)) (b : Fin n) [DecidablePred (fun i => inC j σ i (σ i))] :
    (univ.filter fun i => inC j σ i (σ i) ∧ b ≤ σ i).card +
      (univ.filter fun i => ¬ inC j σ i (σ i) ∧ b ≤ σ i).card =
      (univ.filter fun y : Fin n => b ≤ y).card := by
  classical
  rw [card_filter, card_filter, ← sum_add_distrib]
  rw [show (univ.filter fun y : Fin n => b ≤ y).card = (univ.filter fun i => b ≤ σ i).card from
    (card_equiv σ (fun i => by simp)).symm, card_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hc : inC j σ i (σ i) <;> by_cases h : b ≤ σ i <;> simp [hc, h]

lemma N_eq {σ σ' : Equiv.Perm (Fin n)} (hk : key j σ' = key j σ) {a b : Fin n}
    (hab : ¬ inC j σ a b) : N σ' a b = N σ a b := by
  classical
  have hab' : ¬ inC j σ' a b := by rwa [key_inC hk]
  have e1 := N_split σ hab
  have e2 := N_split σ' hab'
  have e3 := card_ge (j := j) σ b
  have e4 := card_ge (j := j) σ' b
  have f1 : (univ.filter fun i => ¬ inC j σ' i (σ' i) ∧ i < a ∧ σ' i < b) =
      (univ.filter fun i => ¬ inC j σ i (σ i) ∧ i < a ∧ σ i < b) := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    rw [(key_nc hk i).1]
    constructor
    · rintro ⟨h1, h2⟩; rw [(key_nc hk i).2 h1] at h2; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [(key_nc hk i).2 h1]; exact ⟨h1, h2⟩
  have f2 : (univ.filter fun i => ¬ inC j σ' i (σ' i) ∧ b ≤ σ' i) =
      (univ.filter fun i => ¬ inC j σ i (σ i) ∧ b ≤ σ i) := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    rw [(key_nc hk i).1]
    constructor
    · rintro ⟨h1, h2⟩; rw [(key_nc hk i).2 h1] at h2; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [(key_nc hk i).2 h1]; exact ⟨h1, h2⟩
  have f3 : (univ.filter fun i => inC j σ' i (σ' i) ∧ i < a) =
      (univ.filter fun i => inC j σ i (σ i) ∧ i < a) := by
    ext i; simp only [mem_filter, mem_univ, true_and]; rw [(key_nc hk i).1]
  rw [f1, f3] at e2
  rw [f2] at e4
  omega

lemma star_of_key {l : ℕ} {σ σ' : Equiv.Perm (Fin n)} (hk : key j σ' = key j σ)
    (h : star j l σ) : star j l σ' := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h
  have hp : ¬ inC j σ p (σ p) := fun hc => h3 (inC_mono hc le_rfl h2.le)
  have hq : ¬ inC j σ q (σ q) := fun hc => h3 (inC_mono hc h1.le le_rfl)
  have ep := (key_nc hk p).2 hp
  have eq := (key_nc hk q).2 hq
  refine ⟨p, q, h1, by rwa [ep, eq], by rw [eq, key_inC hk]; exact h3, ?_⟩
  rw [eq, N_eq hk h3]; exact h4

lemma find_pos (τ τ' : Equiv.Perm (Fin n)) {x : Fin n} (hgt : ∀ i, x < i → τ i = τ' i)
    (hx : τ x ≠ τ' x) : ∃ p, p < x ∧ τ p = τ' x := by
  refine ⟨τ.symm (τ' x), ?_, by simp⟩
  rcases lt_trichotomy (τ.symm (τ' x)) x with h | h | h
  · exact h
  · exact absurd (by have := congrArg τ h; simpa using this.symm) hx
  · have := hgt _ h
    simp only [Equiv.apply_symm_apply] at this
    exact absurd (τ'.injective this.symm) (ne_of_gt h)

lemma both_contain {σ σ' : Equiv.Perm (Fin n)} (hk : key j σ' = key j σ) {x : Fin n}
    (hgt : ∀ i, x < i → σ i = σ' i) (hc : inC j σ' x (σ' x)) (hlt : σ x < σ' x) :
    contains σ' (inc (j + 3)) ∧ contains σ (p213 (j + 3)) := by
  constructor
  · obtain ⟨q, hq, e⟩ := find_pos σ' σ (fun i hi => (hgt i hi).symm) hlt.ne'
    rw [con_inc]; exact ⟨q, x, hq, by rw [e]; exact hlt, hc⟩
  · obtain ⟨p, hp, e⟩ := find_pos σ σ' hgt hlt.ne
    rw [con_213]
    refine ⟨p, x, hp, by rw [e]; exact hlt, ?_⟩
    rw [e, ← key_inC hk]; exact hc

lemma uniq {σ σ' : Equiv.Perm (Fin n)} (hk : key j σ' = key j σ)
    (h : (¬ contains σ (inc (j + 3)) ∧ ¬ contains σ' (inc (j + 3))) ∨
      (¬ contains σ (p213 (j + 3)) ∧ ¬ contains σ' (p213 (j + 3)))) : σ' = σ := by
  classical
  by_contra hne
  have hD : (univ.filter fun i => σ i ≠ σ' i).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h0
    exact hne (Equiv.ext fun i => by have := h0 (mem_univ i); push_neg at this; exact this.symm)
  set x := (univ.filter fun i => σ i ≠ σ' i).max' hD
  have hx : σ x ≠ σ' x := by
    have := (univ.filter fun i => σ i ≠ σ' i).max'_mem hD; simpa using this
  have hgt : ∀ i, x < i → σ i = σ' i := by
    intro i hi; by_contra h'
    have := (univ.filter fun i => σ i ≠ σ' i).le_max' i (by simpa using h')
    exact absurd hi (not_lt.2 this)
  have hCσ : inC j σ x (σ x) := by
    by_contra h'; exact hx ((key_nc hk x).2 h').symm
  have hCσ' : inC j σ' x (σ' x) := (key_nc hk x).1.2 hCσ
  rcases lt_or_gt_of_ne hx with hl | hl
  · have := both_contain hk hgt hCσ' hl
    rcases h with h | h
    · exact h.2 this.1
    · exact h.1 this.2
  · have := both_contain hk.symm (fun i hi => (hgt i hi).symm) hCσ hl
    rcases h with h | h
    · exact h.1 this.1
    · exact h.2 this.2

end Reif

end RF4

section RF5
open Finset

namespace Reif
variable {n : ℕ}

lemma exists_inc_avoider (j : ℕ) (π : Equiv.Perm (Fin n)) :
    ∃ α, key j α = key j π ∧ ¬ contains α (inc (j + 3)) := by
  classical
  obtain ⟨α, hα, hmin⟩ := (univ.filter fun σ => key j σ = key j π).exists_min_image W
    ⟨π, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hα
  refine ⟨α, hα, fun hc => ?_⟩
  rw [con_inc] at hc
  obtain ⟨p, q, hpq, hs, hC⟩ := hc
  have hk : key j (α * Equiv.swap p q) = key j α :=
    key_swap (inC_mono hC hpq.le le_rfl) (inC_mono hC le_rfl hs.le)
      (inC_mono hC hpq.le hs.le) hC
  have := hmin (α * Equiv.swap p q) (by simp [hk, hα])
  have hd := W_swap α hpq.ne
  have h1 : ((p : ℕ) : ℤ) < (q : ℕ) := by exact_mod_cast hpq
  have h2 : ((α p : ℕ) : ℤ) < (α q : ℕ) := by exact_mod_cast hs
  nlinarith

lemma exists_213_avoider (j : ℕ) (π : Equiv.Perm (Fin n)) :
    ∃ β, key j β = key j π ∧ ¬ contains β (p213 (j + 3)) := by
  classical
  obtain ⟨β, hβ, hmax⟩ := (univ.filter fun σ => key j σ = key j π).exists_max_image W
    ⟨π, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hβ
  refine ⟨β, hβ, fun hc => ?_⟩
  rw [con_213] at hc
  obtain ⟨p, q, hpq, hs, hC⟩ := hc
  have hk : key j (β * Equiv.swap p q) = key j β :=
    key_swap (inC_mono hC hpq.le hs.le) hC (inC_mono hC hpq.le le_rfl) (inC_mono hC le_rfl hs.le)
  have := hmax (β * Equiv.swap p q) (by simp [hk, hβ])
  have hd := W_swap β hpq.ne
  have h1 : ((p : ℕ) : ℤ) < (q : ℕ) := by exact_mod_cast hpq
  have h2 : ((β q : ℕ) : ℤ) < (β p : ℕ) := by exact_mod_cast hs
  nlinarith

lemma fib_card (j l : ℕ) (Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q]
    [DecidablePred (containsT (n := n) (l + 3))] (κ) (α : Equiv.Perm (Fin n))
    (hα : key j α = κ) (hQ : Q α) (hu : ∀ σ, key j σ = κ → Q σ → σ = α) :
    ((univ.filter fun σ => ¬ containsT (l + 3) σ ∧ Q σ).filter (fun σ => key j σ = κ)).card =
      if containsT (l + 3) α then 0 else 1 := by
  classical
  split_ifs with h
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro σ hσ hk
    simp only [mem_filter, mem_univ, true_and] at hσ
    rw [hu σ hk hσ.2] at hσ; exact hσ.1 h
  · rw [card_eq_one]
    refine ⟨α, eq_singleton_iff_unique_mem.2 ⟨by simp [h, hQ, hα], fun σ hσ => ?_⟩⟩
    simp only [mem_filter, mem_univ, true_and] at hσ
    exact hu σ hσ.2 hσ.1.2

open Classical in
/-- **Reifegerste's Conjecture 5.2**, for `m = l + 3 ≥ 3` and `k = j + 3 ≥ 3`:
`|S_n(T_m ∪ {12⋯k})| = |S_n(T_m ∪ {213⋯k})|`. -/
theorem conjecture_5_2 (n j l : ℕ) :
    (univ.filter fun σ : Equiv.Perm (Fin n) =>
        ¬ containsT (l + 3) σ ∧ ¬ contains σ (inc (j + 3))).card =
      (univ.filter fun σ : Equiv.Perm (Fin n) =>
        ¬ containsT (l + 3) σ ∧ ¬ contains σ (p213 (j + 3))).card := by
  rw [card_eq_sum_card_fiberwise (f := key j) (t := univ.image (key j))
      (fun σ _ => mem_image_of_mem _ (mem_univ _)),
    card_eq_sum_card_fiberwise (f := key j) (t := univ.image (key j))
      (fun σ _ => mem_image_of_mem _ (mem_univ _))]
  refine sum_congr rfl fun κ hκ => ?_
  obtain ⟨π, -, rfl⟩ := mem_image.1 hκ
  obtain ⟨α, hαk, hα⟩ := exists_inc_avoider j π
  obtain ⟨β, hβk, hβ⟩ := exists_213_avoider j π
  rw [fib_card j l (fun σ => ¬ contains σ (inc (j + 3))) _ α hαk hα
      (fun σ hk hσ => uniq (hk.trans hαk.symm) (Or.inl ⟨hα, hσ⟩)),
    fib_card j l (fun σ => ¬ contains σ (p213 (j + 3))) _ β hβk hβ
      (fun σ hk hσ => uniq (hk.trans hβk.symm) (Or.inr ⟨hβ, hσ⟩))]
  have hT : containsT (l + 3) α ↔ containsT (l + 3) β := by
    rw [T_iff_star l α (Or.inl hα), T_iff_star l β (Or.inr hβ)]
    exact ⟨star_of_key (hβk.trans hαk.symm), star_of_key (hαk.trans hβk.symm)⟩
  simp only [hT]

open Classical in
/-- The same statement for all `m ≥ 3`, `k ≥ 3`. -/
theorem conjecture_5_2' (n m k : ℕ) (hm : 3 ≤ m) (hk : 3 ≤ k) :
    (univ.filter fun σ : Equiv.Perm (Fin n) =>
        ¬ containsT m σ ∧ ¬ contains σ (inc k)).card =
      (univ.filter fun σ : Equiv.Perm (Fin n) =>
        ¬ containsT m σ ∧ ¬ contains σ (p213 k)).card := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 3 := ⟨m - 3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  convert conjecture_5_2 n j l

end Reif


end RF5

#print axioms Reif.conjecture_5_2
#print axioms Reif.conjecture_5_2'
