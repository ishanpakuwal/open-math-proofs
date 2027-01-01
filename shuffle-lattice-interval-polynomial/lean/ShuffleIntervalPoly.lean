import Mathlib

open Finset

namespace ShufL

variable {k : ℕ}

/-- `D` is a down-set of `S` (the A-letters of a word that precede the letter `b`). -/
def IsDown (S D : Finset (Fin k)) : Prop :=
  D ⊆ S ∧ ∀ a ∈ D, ∀ a' ∈ S, a' < a → a' ∈ D

instance (S D : Finset (Fin k)) : Decidable (IsDown S D) := by
  unfold IsDown; infer_instance

/-- down-sets of `S` -/
def downs (S : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  S.powerset.filter (fun D => IsDown S D)

lemma mem_downs {S D : Finset (Fin k)} : D ∈ downs S ↔ IsDown S D := by
  unfold downs; simp only [mem_filter, mem_powerset]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.1, h⟩

lemma downs_insert_max (S : Finset (Fin k)) (m : Fin k) (hm : ∀ a ∈ S, a < m) :
    downs (insert m S) = insert (insert m S) (downs S) := by
  have hmS : m ∉ S := fun h => lt_irrefl _ (hm m h)
  ext D
  rw [mem_insert, mem_downs, mem_downs]
  unfold IsDown
  constructor
  · rintro ⟨hsub, hdown⟩
    by_cases hmD : m ∈ D
    · left
      apply Subset.antisymm hsub
      intro a ha
      rcases mem_insert.1 ha with rfl | haS
      · exact hmD
      · exact hdown m hmD a ha (hm a haS)
    · right
      refine ⟨?_, ?_⟩
      · intro a haD
        rcases mem_insert.1 (hsub haD) with rfl | haS
        · exact absurd haD hmD
        · exact haS
      · intro a haD a' ha'S hlt
        exact hdown a haD a' (mem_insert_of_mem ha'S) hlt
  · rintro (rfl | ⟨hsub, hdown⟩)
    · exact ⟨Subset.refl _, fun a _ a' ha' _ => ha'⟩
    · refine ⟨hsub.trans (subset_insert _ _), ?_⟩
      intro a haD a' ha' hlt
      rcases mem_insert.1 ha' with rfl | ha'S
      · exact absurd (lt_trans (hm a (hsub haD)) hlt) (lt_irrefl _)
      · exact hdown a haD a' ha'S hlt

lemma card_downs (S : Finset (Fin k)) : (downs S).card = S.card + 1 := by
  induction S using Finset.induction_on_max with
  | empty =>
    have : downs (∅ : Finset (Fin k)) = {∅} := by
      ext D; simp [mem_downs, IsDown, subset_empty]
    simp [this]
  | insert m S hm ih =>
    rw [downs_insert_max S m hm, card_insert_of_notMem, ih,
      card_insert_of_notMem (fun h => lt_irrefl _ (hm m h))]
    intro h
    have := (mem_downs.1 h).1 (mem_insert_self m S)
    exact lt_irrefl _ (hm m this)


/-! ### Binomial sums -/

lemma sum_choose_mul_pow {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    ∑ s ∈ range (n + 1), (n.choose s : R) * (a ^ (n - s) * b ^ s) = (a + b) ^ n := by
  rw [add_comm a b, add_pow]
  refine sum_congr rfl fun s _ => by ring

lemma sum_choose_mul_deriv {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    ∑ s ∈ range (n + 2), ((n + 1).choose s : R) * ((s : R) * (a ^ (n + 1 - s) * b ^ (s - 1)))
      = (n + 1 : R) * (a + b) ^ n := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [← sum_choose_mul_pow a b n, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h1 : ((n + 1).choose (j + 1) : R) * ((j + 1 : ℕ) : R) = (n + 1 : R) * (n.choose j : R) := by
    have := congrArg (fun m : ℕ => (m : R)) (Nat.add_one_mul_choose_eq n j).symm
    push_cast at this ⊢
    linear_combination this
  have h2 : n + 1 - (j + 1) = n - j := by omega
  rw [h2, Nat.add_sub_cancel]
  calc ((n + 1).choose (j + 1) : R) * (((j + 1 : ℕ) : R) * (a ^ (n - j) * b ^ j))
      = (((n + 1).choose (j + 1) : R) * ((j + 1 : ℕ) : R)) * (a ^ (n - j) * b ^ j) := by ring
    _ = _ := by rw [h1]; ring


/-! ### The shuffle lattice `Shuf(k,1)`

A shuffle word uses a subset `S` of the letters `a_1 < ⋯ < a_k` (always in this order) and possibly
the single letter `b`. It is encoded as `(S, none)` if `b` is absent and as `(S, some D)` if `b` is
present, where `D` (a down-set of `S`) is the set of `a`-letters written before `b`. -/

abbrev Word (k : ℕ) := Finset (Fin k) × Option (Finset (Fin k))

def Valid (u : Word k) : Prop := ∀ D, u.2 = some D → IsDown u.1 D

instance (u : Word k) : Decidable (Valid u) := by
  unfold Valid
  rcases u with ⟨S, _ | D⟩
  · exact isTrue (by intro D h; cases h)
  · exact decidable_of_iff (IsDown S D) (by
      constructor
      · intro h D' hD'; cases hD'; exact h
      · intro h; exact h D rfl)

def opts (k : ℕ) : Finset (Option (Finset (Fin k))) := insert none (univ.image some)

/-- all shuffle words -/
def words (k : ℕ) : Finset (Word k) := (univ ×ˢ opts k).filter Valid

/-- Greene's shuffle order: `v` restricted to the `a`-letters is a subword of `u` restricted to the
`a`-letters, `u` restricted to `b` is a subword of `v` restricted to `b`, and `u`, `v` restricted to
their common letters coincide (if `b` occurs in both, the common `a`-letters before `b` agree). -/
def Le (u v : Word k) : Prop :=
  v.1 ⊆ u.1 ∧ (u.2.isSome → v.2.isSome) ∧ ∀ D D', u.2 = some D → v.2 = some D' → D' = v.1 ∩ D

instance (u v : Word k) : Decidable (Le u v) := by
  unfold Le
  rcases u with ⟨S, _ | D⟩ <;> rcases v with ⟨T, _ | D'⟩
  · exact decidable_of_iff (T ⊆ S) (by simp)
  · exact decidable_of_iff (T ⊆ S) (by simp)
  · exact isFalse (by simp)
  · exact decidable_of_iff (T ⊆ S ∧ D' = T ∩ D) (by simp)

/-- rank: number of deleted `a`-letters plus number of inserted `b`-letters -/
def rk (u : Word k) : ℕ := (k - u.1.card) + (if u.2.isSome then 1 else 0)

/-- Mühle's interval polynomial `G_{k,1}(x,y) = ∑_{u ≤ v} x^{rk u} y^{k+1-rk v}` -/
def G (R : Type*) [CommRing R] (k : ℕ) (x y : R) : R :=
  ∑ u ∈ words k, ∑ v ∈ words k, if Le u v then x ^ rk u * y ^ (k + 1 - rk v) else 0

lemma sum_opts {M : Type*} [AddCommMonoid M] (f : Option (Finset (Fin k)) → M) :
    ∑ o ∈ opts k, f o = f none + ∑ D : Finset (Fin k), f (some D) := by
  unfold opts
  rw [sum_insert (by simp), sum_image (fun a _ b _ h => Option.some_injective _ h)]

lemma card_le_k (T : Finset (Fin k)) : T.card ≤ k := by
  simpa using card_le_univ T

lemma sum_words {M : Type*} [AddCommMonoid M] (f : Word k → M) :
    ∑ u ∈ words k, f u = ∑ S : Finset (Fin k), (f (S, none) +
      ∑ D ∈ downs S, f (S, some D)) := by
  unfold words
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_opts]
  have h1 : (if Valid ((S, none) : Word k) then f (S, none) else 0) = f (S, none) := by
    simp [Valid]
  have h2 : ∑ D : Finset (Fin k), (if Valid ((S, some D) : Word k) then f (S, some D) else 0)
      = ∑ D ∈ downs S, f (S, some D) := by
    rw [downs, sum_filter, ← sum_subset (subset_univ S.powerset)]
    · refine sum_congr rfl fun D _ => ?_
      have : Valid ((S, some D) : Word k) ↔ IsDown S D := by
        constructor
        · intro h; exact h D rfl
        · intro h D' hD'; cases hD'; exact h
      simp only [this]
    · intro D _ hD
      have : ¬ Valid ((S, some D) : Word k) := fun h => hD (mem_powerset.2 (h D rfl).1)
      simp [this]
  rw [h1, h2]


lemma down_inter {S D T : Finset (Fin k)} (hD : IsDown S D) (hT : T ⊆ S) : IsDown T (T ∩ D) := by
  refine ⟨inter_subset_left, fun a ha a' ha' hlt => ?_⟩
  exact mem_inter.2 ⟨ha', hD.2 a (mem_inter.1 ha).2 a' (hT ha') hlt⟩

variable {R : Type*} [CommRing R]

lemma inner_some (S D : Finset (Fin k)) (hD : IsDown S D) (y : R) :
    ∑ v ∈ words k, (if Le ((S, some D) : Word k) v then y ^ (k + 1 - rk v) else 0)
      = (1 + y) ^ S.card := by
  rw [sum_words]
  have step : ∀ T : Finset (Fin k),
      ((if Le ((S, some D) : Word k) (T, none) then y ^ (k + 1 - rk ((T, none) : Word k)) else 0) +
        ∑ D' ∈ downs T, (if Le ((S, some D) : Word k) (T, some D')
          then y ^ (k + 1 - rk ((T, some D') : Word k)) else 0))
      = if T ⊆ S then y ^ T.card else 0 := by
    intro T
    have hn : ¬ Le ((S, some D) : Word k) (T, none) := by simp [Le]
    have hk : k + 1 - rk ((T, some (∅ : Finset (Fin k))) : Word k) = T.card := by
      have := card_le_k T; simp [rk]; omega
    have hs : ∀ D', (Le ((S, some D) : Word k) (T, some D') ↔ T ⊆ S ∧ D' = T ∩ D) := by
      intro D'; simp [Le]
    simp only [hn, ite_false, zero_add, hs]
    have hk' : ∀ D', k + 1 - rk ((T, some D') : Word k) = T.card := by
      intro D'; have := card_le_k T; simp [rk]; omega
    simp only [hk']
    by_cases hTS : T ⊆ S
    · simp only [hTS, true_and, ite_true]
      rw [sum_ite_eq']
      simp [mem_downs.2 (down_inter hD hTS)]
    · simp [hTS]
  rw [sum_congr rfl fun T _ => step T, ← sum_filter]
  have : (univ.filter fun T : Finset (Fin k) => T ⊆ S) = S.powerset := by
    ext T; simp
  rw [this, sum_powerset_apply_card (fun m => y ^ m)]
  rw [← sum_choose_mul_pow (1 : R) y S.card]
  refine sum_congr rfl fun m _ => ?_
  simp [nsmul_eq_mul]

lemma inner_none (S : Finset (Fin k)) (y : R) :
    ∑ v ∈ words k, (if Le ((S, none) : Word k) v then y ^ (k + 1 - rk v) else 0)
      = ∑ T ∈ S.powerset, (y ^ (T.card + 1) + ((T.card : R) + 1) * y ^ T.card) := by
  rw [sum_words]
  have step : ∀ T : Finset (Fin k),
      ((if Le ((S, none) : Word k) (T, none) then y ^ (k + 1 - rk ((T, none) : Word k)) else 0) +
        ∑ D' ∈ downs T, (if Le ((S, none) : Word k) (T, some D')
          then y ^ (k + 1 - rk ((T, some D') : Word k)) else 0))
      = if T ⊆ S then (y ^ (T.card + 1) + ((T.card : R) + 1) * y ^ T.card) else 0 := by
    intro T
    have h1 : Le ((S, none) : Word k) (T, none) ↔ T ⊆ S := by simp [Le]
    have h2 : ∀ D', (Le ((S, none) : Word k) (T, some D') ↔ T ⊆ S) := by intro D'; simp [Le]
    have hk1 : k + 1 - rk ((T, none) : Word k) = T.card + 1 := by
      have := card_le_k T; simp [rk]; omega
    have hk2 : ∀ D', k + 1 - rk ((T, some D') : Word k) = T.card := by
      intro D'; have := card_le_k T; simp [rk]; omega
    simp only [h1, h2, hk1, hk2]
    by_cases hTS : T ⊆ S
    · simp only [hTS, ite_true, sum_const, card_downs, nsmul_eq_mul]
      push_cast; ring
    · simp [hTS]
  rw [sum_congr rfl fun T _ => step T, ← sum_filter]
  have : (univ.filter fun T : Finset (Fin k) => T ⊆ S) = S.powerset := by
    ext T; simp
  rw [this]


/-! ### Assembling the sum -/

lemma D1 (a b : R) (n : ℕ) :
    ∑ s ∈ range (n + 1), (n.choose s : R) * ((s : R) * (a ^ (n - s) * b ^ (s - 1)))
      = (n : R) * (a + b) ^ (n - 1) := by
  rcases n with _ | n
  · simp
  · rw [sum_choose_mul_deriv a b n]; push_cast; simp

lemma shiftb (a b : R) (n : ℕ) :
    ∑ s ∈ range (n + 1), (n.choose s : R) * ((s : R) * (a ^ (n - s) * b ^ s))
      = b * ∑ s ∈ range (n + 1), (n.choose s : R) * ((s : R) * (a ^ (n - s) * b ^ (s - 1))) := by
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rcases s with _ | s
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]; ring

lemma none_val (y : R) (s : ℕ) :
    ∑ m ∈ range (s + 1), (s.choose m) • (y ^ (m + 1) + ((m : R) + 1) * y ^ m)
      = (1 + y) ^ (s + 1) + (s : R) * y * (1 + y) ^ (s - 1) := by
  have e1 : ∑ m ∈ range (s + 1), (s.choose m) • (y ^ (m + 1) + ((m : R) + 1) * y ^ m)
      = y * ∑ m ∈ range (s + 1), (s.choose m : R) * ((1 : R) ^ (s - m) * y ^ m)
        + ∑ m ∈ range (s + 1), (s.choose m : R) * ((1 : R) ^ (s - m) * y ^ m)
        + ∑ m ∈ range (s + 1), (s.choose m : R) * ((m : R) * ((1 : R) ^ (s - m) * y ^ m)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [nsmul_eq_mul, one_pow, one_mul, pow_succ]; ring
  rw [e1, shiftb, D1, sum_choose_mul_pow]
  ring

lemma G_eq_sum (k : ℕ) (x y : R) :
    G R k x y = ∑ s ∈ range (k + 1), (k.choose s : R) *
      (x ^ (k - s) * ((1 + y) ^ (s + 1) + (s : R) * y * (1 + y) ^ (s - 1))
        + ((s : R) + 1) * (x ^ (k - s + 1) * (1 + y) ^ s)) := by
  unfold G
  have hin : ∀ u : Word k, ∀ hu : u ∈ words k,
      ∑ v ∈ words k, (if Le u v then x ^ rk u * y ^ (k + 1 - rk v) else 0)
        = x ^ rk u * ∑ v ∈ words k, (if Le u v then y ^ (k + 1 - rk v) else 0) := by
    intro u _; rw [mul_sum]; refine sum_congr rfl fun v _ => ?_; split_ifs <;> simp
  rw [sum_congr rfl hin, sum_words]
  have hS : ∀ S : Finset (Fin k),
      x ^ rk ((S, none) : Word k) * ∑ v ∈ words k,
          (if Le ((S, none) : Word k) v then y ^ (k + 1 - rk v) else 0)
        + ∑ D ∈ downs S, x ^ rk ((S, some D) : Word k) * ∑ v ∈ words k,
          (if Le ((S, some D) : Word k) v then y ^ (k + 1 - rk v) else 0)
      = x ^ (k - S.card) * ((1 + y) ^ (S.card + 1) + (S.card : R) * y * (1 + y) ^ (S.card - 1))
        + ((S.card : R) + 1) * (x ^ (k - S.card + 1) * (1 + y) ^ S.card) := by
    intro S
    rw [inner_none, sum_powerset_apply_card
      (fun m => y ^ (m + 1) + ((m : R) + 1) * y ^ m), none_val]
    rw [sum_congr rfl fun D hD => by rw [inner_some S D (mem_downs.1 hD)]]
    simp only [rk, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false,
      ite_true, add_zero, sum_const, card_downs, nsmul_eq_mul]
    push_cast; ring
  rw [sum_congr rfl fun S _ => hS S]
  rw [← powerset_univ, sum_powerset_apply_card (fun s => x ^ (k - s) *
      ((1 + y) ^ (s + 1) + (s : R) * y * (1 + y) ^ (s - 1))
        + ((s : R) + 1) * (x ^ (k - s + 1) * (1 + y) ^ s))]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The interval polynomial of `Shuf(k,1)`: `G_{k,1} = w^{k+1} + k e w^{k-1}` with
`w = x + y + 1`, `e = xy + x + y`. -/
theorem G_formula (k : ℕ) (hk : 1 ≤ k) (x y : R) :
    G R k x y = (x + y + 1) ^ (k + 1) + (k : R) * (x * y + x + y) * (x + y + 1) ^ (k - 1) := by
  rw [G_eq_sum]
  have z1 : ∑ s ∈ range (k + 1), (k.choose s : R) * (x ^ (k - s) * (1 + y) ^ (s + 1))
      = (1 + y) * (x + (1 + y)) ^ k := by
    rw [← sum_choose_mul_pow x (1 + y) k, mul_sum]
    refine sum_congr rfl fun s _ => by rw [pow_succ]; ring
  have z2 : ∑ s ∈ range (k + 1), (k.choose s : R) * (x ^ (k - s + 1) * (1 + y) ^ s)
      = x * (x + (1 + y)) ^ k := by
    rw [← sum_choose_mul_pow x (1 + y) k, mul_sum]
    refine sum_congr rfl fun s _ => by rw [pow_succ]; ring
  have z3 : ∑ s ∈ range (k + 1), (k.choose s : R) * ((s : R) * (x ^ (k - s + 1) * (1 + y) ^ s))
      = x * (1 + y) * ((k : R) * (x + (1 + y)) ^ (k - 1)) := by
    rw [← D1 x (1 + y) k, mul_assoc, ← shiftb, mul_sum]
    refine sum_congr rfl fun s _ => by rw [pow_succ]; ring
  have z4 : ∑ s ∈ range (k + 1), (k.choose s : R) * (x ^ (k - s) * ((s : R) * y * (1 + y) ^ (s - 1)))
      = y * ((k : R) * (x + (1 + y)) ^ (k - 1)) := by
    rw [← D1 x (1 + y) k, mul_sum]
    refine sum_congr rfl fun s _ => by ring
  have split : ∑ s ∈ range (k + 1), (k.choose s : R) *
      (x ^ (k - s) * ((1 + y) ^ (s + 1) + (s : R) * y * (1 + y) ^ (s - 1))
        + ((s : R) + 1) * (x ^ (k - s + 1) * (1 + y) ^ s))
      = ∑ s ∈ range (k + 1), (k.choose s : R) * (x ^ (k - s) * (1 + y) ^ (s + 1))
        + ∑ s ∈ range (k + 1), (k.choose s : R) * (x ^ (k - s) * ((s : R) * y * (1 + y) ^ (s - 1)))
        + ∑ s ∈ range (k + 1), (k.choose s : R) * ((s : R) * (x ^ (k - s + 1) * (1 + y) ^ s))
        + ∑ s ∈ range (k + 1), (k.choose s : R) * (x ^ (k - s + 1) * (1 + y) ^ s) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => by ring
  rw [split, z1, z2, z3, z4]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hxz : x + (1 + y) = x + y + 1 := by ring
  rw [hxz]; push_cast; ring

/-- **Mühle's Conjecture 7.1** (Hochschild lattices and shuffle lattices, EJC 2022):
for `n > 1`, `G_{n-1,1}(x,y) = (x+y+1)^{n-2} (x^2 + y^2 + 1 + (n+1)(xy+x+y))`. -/
theorem muhle_conjecture_7_1 (n : ℕ) (hn : 2 ≤ n) (x y : R) :
    G R (n - 1) x y = (x + y + 1) ^ (n - 2) *
      (x ^ 2 + y ^ 2 + 1 + ((n : R) + 1) * (x * y + x + y)) := by
  rw [G_formula (n - 1) (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  simp only [show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega, Nat.add_sub_cancel]
  push_cast; ring

/-- The case `n = 1` of the conjecture (there `(x+y+1)^{-1}` appears): `G_{0,1} = x + y + 1`. -/
theorem muhle_conjecture_7_1_n1 (x y : R) :
    (x + y + 1) * G R 0 x y = x ^ 2 + y ^ 2 + 1 + ((1 : R) + 1) * (x * y + x + y) := by
  have : G R 0 x y = x + y + 1 := by
    rw [G_eq_sum]; simp; ring
  rw [this]; ring

end ShufL
