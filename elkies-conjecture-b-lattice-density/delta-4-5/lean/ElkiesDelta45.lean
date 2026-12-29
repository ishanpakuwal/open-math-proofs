import Mathlib
import Mathlib.Tactic.Sat.FromLRAT

/-!
# Elkies' Conjecture B on lattice densities

AI-assisted proof (Claude)

N. D. Elkies, *The still-Life density problem and its generalizations* (arXiv math/9905194), §5:
`Δ_k(n)` is the maximal upper density of `S ⊆ ℤ^k` in which every point has at most `n`
neighbours (points at Euclidean distance 1) in `S`. Conjecture B: `Δ_k(n) = 1/2` for `0 ≤ n < k`.

Main results: `Elkies.conjectureB_iff` (`Δ_k(n) = 1/2 ↔ n² < k` for `k ≥ 1`),
`Elkies.conjectureB_false`, `Elkies.Delta_ge_family` (`Δ_k(n) ≥ 2(n+1)/(3(k+1))`).

Part 0 is Mathlib's `Archive/Sensitivity.lean` (Huang's theorem), copied verbatim apart from
the module header, with its original licence notice:
-/

/- (Archive/Sensitivity.lean)
Copyright (c) 2019 Reid Barton, Johan Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis,
Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reid Barton, Johan Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis,
  Patrick Massot
-/

/-! ## Part 0: Huang's sensitivity theorem (Mathlib Archive) -/


/-!
# Huang's sensitivity theorem

A formalization of Hao Huang's sensitivity theorem: in the hypercube of
dimension n ≥ 1, if one colors more than half the vertices then at least one
vertex has at least √n colored neighbors.

A fun summer collaboration by
Reid Barton, Johan Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis, and Patrick Massot,
based on Don Knuth's account of the story
(https://www.cs.stanford.edu/~knuth/papers/huang.pdf),
using the Lean theorem prover (https://leanprover.github.io/),
by Leonardo de Moura at Microsoft Research, and his collaborators
(https://leanprover.github.io/people/),
and using Lean's user maintained mathematics library
(https://github.com/leanprover-community/mathlib).

The project was developed at https://github.com/leanprover-community/lean-sensitivity and is now
archived at https://github.com/leanprover-community/mathlib/blob/master/archive/sensitivity.lean
-/

namespace Sensitivity

/-! The next two lines assert we do not want to give a constructive proof,
but rather use classical logic. -/
noncomputable section

local notation "√" => Real.sqrt

open Bool Finset Fintype Function LinearMap Module Module.DualBases

/-!
### The hypercube

Notations:
- `ℕ` denotes natural numbers (including zero).
- `Fin n` = {0, ⋯ , n - 1}.
- `Bool` = {`true`, `false`}.
-/


/-- The hypercube in dimension `n`. -/
abbrev Q (n : ℕ) :=
  Fin n → Bool

/-- The projection from `Q n.succ` to `Q n` forgetting the first value
(i.e. the image of zero). -/
def π {n : ℕ} : Q n.succ → Q n := fun p => p ∘ Fin.succ

namespace Q

@[ext]
theorem ext {n} {f g : Q n} (h : ∀ x, f x = g x) : f = g := funext h

/-! `n` will always denote a natural number. -/

variable (n : ℕ)

/-- `Q 0` has a unique element. -/
instance : Unique (Q 0) :=
  ⟨⟨fun _ => true⟩, by intro; ext x; fin_cases x⟩

/-- `Q n` has 2^n elements. -/
theorem card : card (Q n) = 2 ^ n := by simp

/-! Until the end of this namespace, `n` will be an implicit argument (still
a natural number). -/

variable {n}

theorem succ_n_eq (p q : Q n.succ) : p = q ↔ p 0 = q 0 ∧ π p = π q := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, h⟩
    ext x
    by_cases hx : x = 0
    · rwa [hx]
    · rw [← Fin.succ_pred x hx]
      convert! congr($h (Fin.pred x hx))

/-- The adjacency relation defining the graph structure on `Q n`:
`p.adjacent q` if there is an edge from `p` to `q` in `Q n`. -/
def adjacent {n : ℕ} (p : Q n) : Set (Q n) := { q | ∃! i, p i ≠ q i }

/-- In `Q 0`, no two vertices are adjacent. -/
theorem not_adjacent_zero (p q : Q 0) : q ∉ p.adjacent := by rintro ⟨v, _⟩; apply finZeroElim v

/-- If `p` and `q` in `Q n.succ` have different values at zero then they are adjacent
iff their projections to `Q n` are equal. -/
theorem adj_iff_proj_eq {p q : Q n.succ} (h₀ : p 0 ≠ q 0) : q ∈ p.adjacent ↔ π p = π q := by
  constructor
  · rintro ⟨i, _, h_uni⟩
    ext x; by_contra hx
    apply Fin.succ_ne_zero x
    rw [h_uni _ hx, h_uni _ h₀]
  · intro heq
    use 0, h₀
    intro y hy
    contrapose! hy
    rw [← Fin.succ_pred _ hy]
    apply congr_fun heq

/-- If `p` and `q` in `Q n.succ` have the same value at zero then they are adjacent
iff their projections to `Q n` are adjacent. -/
theorem adj_iff_proj_adj {p q : Q n.succ} (h₀ : p 0 = q 0) :
    q ∈ p.adjacent ↔ π q ∈ (π p).adjacent := by
  constructor
  · rintro ⟨i, h_eq, h_uni⟩
    have h_i : i ≠ 0 := fun h_i => absurd h₀ (by rwa [h_i] at h_eq)
    use i.pred h_i,
      show p (Fin.succ (Fin.pred i _)) ≠ q (Fin.succ (Fin.pred i _)) by rwa [Fin.succ_pred]
    intro y hy
    simp [Eq.symm (h_uni _ hy)]
  · rintro ⟨i, h_eq, h_uni⟩
    use i.succ, h_eq
    intro y hy
    rw [← Fin.pred_inj (ha := (?ha : y ≠ 0)) (hb := (?hb : i.succ ≠ 0)),
      Fin.pred_succ]
    case ha =>
      contrapose hy
      rw [hy, h₀]
    case hb =>
      apply Fin.succ_ne_zero
    apply h_uni
    simp [π, hy]

@[symm]
theorem adjacent.symm {p q : Q n} : q ∈ p.adjacent ↔ p ∈ q.adjacent := by
  simp only [adjacent, ne_comm, Set.mem_ofPred_eq]

end Q

/-! ### The vector space -/


/-- The free vector space on vertices of a hypercube, defined inductively. -/
def V : ℕ → Type
  | 0 => ℝ
  | n + 1 => V n × V n

@[simp]
theorem V_zero : V 0 = ℝ := rfl

@[simp]
theorem V_succ {n : ℕ} : V (n + 1) = (V n × V n) := rfl

namespace V

@[ext]
theorem ext {n : ℕ} {p q : V n.succ} (h₁ : p.1 = q.1) (h₂ : p.2 = q.2) : p = q := Prod.ext h₁ h₂

variable (n : ℕ)

/-! `V n` is a real vector space whose equality relation is computable. -/


instance : DecidableEq (V n) := by induction n <;> · dsimp only [V]; infer_instance

instance : AddCommGroup (V n) := by induction n <;> · dsimp only [V]; infer_instance

set_option backward.isDefEq.respectTransparency false in
instance : Module ℝ (V n) := by induction n <;> · dsimp only [V]; infer_instance

end V

/-- The basis of `V` indexed by the hypercube, defined inductively. -/
noncomputable def e : ∀ {n}, Q n → V n
  | 0 => fun _ => (1 : ℝ)
  | Nat.succ _ => fun x => cond (x 0) (e (π x), 0) (0, e (π x))

@[simp]
theorem e_zero_apply (x : Q 0) : e x = (1 : ℝ) :=
  rfl

/-- The dual basis to `e`, defined inductively. -/
noncomputable def ε : ∀ {n : ℕ}, Q n → V n →ₗ[ℝ] ℝ
  | 0, _ => LinearMap.id
  | Nat.succ _, p =>
    cond (p 0) ((ε <| π p).comp <| LinearMap.fst _ _ _) ((ε <| π p).comp <| LinearMap.snd _ _ _)

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem duality (p q : Q n) : ε p (e q) = if p = q then 1 else 0 := by
  induction n with
  | zero => simp [Subsingleton.elim (α := Q 0) p q, ε, e]
  | succ n IH =>
    dsimp [ε, e]
    cases hp : p 0 <;> cases hq : q 0
    all_goals
      simp only [Bool.cond_true, Bool.cond_false, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.comp_apply, IH]
      congr 1; simp [Q.succ_n_eq, hp, hq]

/-- Any vector in `V n` annihilated by all `ε p`'s is zero. -/
theorem epsilon_total {v : V n} (h : ∀ p : Q n, (ε p) v = 0) : v = 0 := by
  induction n with
  | zero => dsimp [ε] at h; exact h fun _ => true
  | succ n ih =>
    obtain ⟨v₁, v₂⟩ := v
    ext <;> change _ = (0 : V n) <;> simp only <;> apply ih <;> intro p <;>
      [let q : Q n.succ := fun i => if h : i = 0 then true else p (i.pred h);
      let q : Q n.succ := fun i => if h : i = 0 then false else p (i.pred h)]
    all_goals
      specialize h q
      first
      | rw [ε, show q 0 = true from rfl, Bool.cond_true] at h
      | rw [ε, show q 0 = false from rfl, Bool.cond_false] at h
      rwa [show p = π q by ext; simp [q, Fin.succ_ne_zero, π]]

open Module

/-- `e` and `ε` are dual families of vectors. It implies that `e` is indeed a basis
and `ε` computes coefficients of decompositions of vectors on that basis. -/
theorem dualBases_e_ε (n : ℕ) : DualBases (@e n) (@ε n) where
  eval_same := by simp [duality]
  eval_of_ne _ _ h := by simp [duality, h]
  total h := sub_eq_zero.mp <| epsilon_total fun i ↦ by
    simpa only [map_sub, sub_eq_zero] using h i

/-! We will now derive the dimension of `V`, first as a cardinal in `dim_V` and,
since this cardinal is finite, as a natural number in `finrank_V` -/


theorem dim_V : Module.rank ℝ (V n) = 2 ^ n := by
  have : Module.rank ℝ (V n) = (2 ^ n : ℕ) := by
    rw [rank_eq_card_basis (dualBases_e_ε _).basis, Q.card]
  assumption_mod_cast

instance : FiniteDimensional ℝ (V n) :=
  (dualBases_e_ε _).basis.finiteDimensional_of_finite

theorem finrank_V : finrank ℝ (V n) = 2 ^ n := by
  have := @dim_V n
  rw [← finrank_eq_rank] at this; assumption_mod_cast

/-! ### The linear map -/


/-- The linear operator $f_n$ corresponding to Huang's matrix $A_n$,
defined inductively as a ℝ-linear map from `V n` to `V n`. -/
noncomputable def f : ∀ n, V n →ₗ[ℝ] V n
  | 0 => 0
  | n + 1 =>
    LinearMap.prod (LinearMap.coprod (f n) LinearMap.id) (LinearMap.coprod LinearMap.id (-f n))

/-! The preceding definition uses linear map constructions to automatically
get that `f` is linear, but its values are somewhat buried as a side-effect.
The next two lemmas unbury them. -/


@[simp]
theorem f_zero : f 0 = 0 :=
  rfl

theorem f_succ_apply (v : V n.succ) : f n.succ v = (f n v.1 + v.2, v.1 - f n v.2) := by
  cases v
  rw [f]
  simp only [sub_eq_add_neg]
  exact rfl

/-! In the next statement, the explicit conversion `(n : ℝ)` of `n` to a real number
is necessary since otherwise `n • v` refers to the multiplication defined
using only the addition of `V`. -/


set_option backward.isDefEq.respectTransparency false in
theorem f_squared (v : V n) : (f n) (f n v) = (n : ℝ) • v := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_smul, f_zero, LinearMap.zero_apply]
  | succ n IH =>
    cases v; rw [f_succ_apply, f_succ_apply]; simp [IH, add_smul (n : ℝ) 1, add_assoc]; abel

/-! We now compute the matrix of `f` in the `e` basis (`p` is the line index,
`q` the column index). -/

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
theorem f_matrix (p q : Q n) : |ε q (f n (e p))| = if p ∈ q.adjacent then 1 else 0 := by
  induction n with
  | zero =>
    dsimp [f]
    simp [Q.not_adjacent_zero]
    rfl
  | succ n IH =>
    have ite_nonneg : ite (π q = π p) (1 : ℝ) 0 ≥ 0 := by split_ifs <;> norm_num
    dsimp only [e, ε, f, V]; rw [LinearMap.prod_apply]; dsimp; cases hp : p 0 <;> cases hq : q 0
    all_goals
      repeat rw [Bool.cond_true]
      repeat rw [Bool.cond_false]
      simp [hp, hq, IH, duality, abs_of_nonneg ite_nonneg, Q.adj_iff_proj_eq,
        Q.adj_iff_proj_adj]

/-- The linear operator $g_m$ corresponding to Knuth's matrix $B_m$. -/
noncomputable def g (m : ℕ) : V m →ₗ[ℝ] V m.succ :=
  LinearMap.prod (f m + √(m + 1) • LinearMap.id) LinearMap.id

/-! In the following lemmas, `m` will denote a natural number. -/


variable {m : ℕ}

/-! Again we unpack what are the values of `g`. -/


set_option backward.isDefEq.respectTransparency false in
theorem g_apply : ∀ v, g m v = (f m v + √(m + 1) • v, v) := by
  delta g; intro v; simp

set_option backward.isDefEq.respectTransparency false in
theorem g_injective : Injective (g m) := by
  rw [g]
  intro x₁ x₂ h
  simp only [V, LinearMap.prod_apply, LinearMap.id_apply, Prod.mk_inj, Function.prod_apply] at h
  exact h.right

set_option backward.isDefEq.respectTransparency false in
theorem f_image_g (w : V m.succ) (hv : ∃ v, g m v = w) : f m.succ w = √(m + 1) • w := by
  rcases hv with ⟨v, rfl⟩
  have : √(m + 1) * √(m + 1) = m + 1 := Real.mul_self_sqrt (mod_cast zero_le)
  rw [f_succ_apply, g_apply]
  simp [this, f_squared, smul_add, add_smul, smul_smul]
  abel

/-!
### The main proof

In this section, in order to enforce that `n` is positive, we write it as
`m + 1` for some natural number `m`. -/


/-! `dim X` will denote the dimension of a subspace `X` as a cardinal. -/


local notation "dim " X:70 => Module.rank ℝ { x // x ∈ X }

/-! `fdim X` will denote the (finite) dimension of a subspace `X` as a natural number. -/


local notation "fdim" => finrank ℝ

/-! `Span S` will denote the ℝ-subspace spanned by `S`. -/


local notation "Span" => Submodule.span ℝ

/-! `Card X` will denote the cardinal of a subset of a finite type, as a
natural number. -/


local notation "Card " X:70 => #(Set.toFinset X)

/-! In the following, `⊓` and `⊔` will denote intersection and sums of ℝ-subspaces,
equipped with their subspace structures. The notations come from the general
theory of lattices, with inf and sup (also known as meet and join). -/

open scoped Classical in
/-- If a subset `H` of `Q (m+1)` has cardinal at least `2^m + 1` then the
subspace of `V (m+1)` spanned by the corresponding basis vectors non-trivially
intersects the range of `g m`. -/
theorem exists_eigenvalue (H : Set (Q m.succ)) (hH : Card H ≥ 2 ^ m + 1) :
    ∃ y ∈ Span (e '' H) ⊓ range (g m), y ≠ 0 := by
  let W := Span (e '' H)
  let img := range (g m)
  suffices 0 < dim (W ⊓ img) by
    exact mod_cast exists_mem_ne_zero_of_rank_pos this
  have dim_le : dim (W ⊔ img) ≤ 2 ^ (m + 1 : Cardinal) := by
    convert! ← Submodule.rank_le (W ⊔ img)
    rw [← Nat.cast_succ]
    apply dim_V
  have dim_add : dim (W ⊔ img) + dim (W ⊓ img) = dim W + 2 ^ m := by
    convert! ← Submodule.rank_sup_add_rank_inf_eq W img
    rw [rank_range_of_injective (g m) g_injective]
    apply dim_V
  have dimW : dim W = card H := by
    have li : LinearIndependent ℝ (H.domRestrict e) := by
      convert! (dualBases_e_ε m.succ).basis.linearIndependent.comp _ Subtype.val_injective
      rw [(dualBases_e_ε _).coe_basis]
      rfl
    have hdW := rank_span li
    rw [Set.range_domRestrict] at hdW
    convert! hdW
    rw [← (dualBases_e_ε _).coe_basis, Cardinal.mk_image_eq (dualBases_e_ε _).basis.injective,
      Cardinal.mk_fintype]
  rw [← finrank_eq_rank ℝ] at dim_le dim_add dimW ⊢
  rw [← finrank_eq_rank ℝ, ← finrank_eq_rank ℝ] at dim_add
  norm_cast at dim_le dim_add dimW ⊢
  rw [pow_succ'] at dim_le
  rw [Set.toFinset_card] at hH
  linarith

open scoped Classical in
/-- **Huang sensitivity theorem** also known as the **Huang degree theorem** -/
theorem huang_degree_theorem (H : Set (Q m.succ)) (hH : Card H ≥ 2 ^ m + 1) :
    ∃ q, q ∈ H ∧ √(m + 1) ≤ Card H ∩ q.adjacent := by
  rcases exists_eigenvalue H hH with ⟨y, ⟨⟨y_mem_H, y_mem_g⟩, y_ne⟩⟩
  have coeffs_support : ((dualBases_e_ε m.succ).coeffs y).support ⊆ H.toFinset := by
    intro p p_in
    rw [Finsupp.mem_support_iff] at p_in
    rw [Set.mem_toFinset]
    exact (dualBases_e_ε _).mem_of_mem_span y_mem_H p p_in
  obtain ⟨q, H_max⟩ : ∃ q : Q m.succ, ∀ q' : Q m.succ, |(ε q' :) y| ≤ |ε q y| :=
    Finite.exists_max _
  have H_q_pos : 0 < |ε q y| := by
    contrapose! y_ne
    exact epsilon_total fun p => abs_nonpos_iff.mp (le_trans (H_max p) y_ne)
  refine ⟨q, (dualBases_e_ε _).mem_of_mem_span y_mem_H q (abs_pos.mp H_q_pos), ?_⟩
  let s := √(m + 1)
  suffices s * |ε q y| ≤ _ * |ε q y| from (mul_le_mul_iff_left₀ H_q_pos).mp ‹_›
  let coeffs := (dualBases_e_ε m.succ).coeffs
  calc
    s * |ε q y| = |ε q (s • y)| := by
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ = |ε q (f m.succ y)| := by rw [← f_image_g y (by simpa using! y_mem_g)]
    _ = |ε q (f m.succ (lc _ (coeffs y)))| := by rw [(dualBases_e_ε _).lc_coeffs y]
    _ =
        |(coeffs y).sum fun (i : Q m.succ) (a : ℝ) =>
            a • (ε q ∘ f m.succ ∘ fun i : Q m.succ => e i) i| := by
      rw [lc_def, (f m.succ).map_finsupp_linearCombination, (ε q).map_finsupp_linearCombination,
           Finsupp.linearCombination_apply]
    _ ≤ ∑ p ∈ (coeffs y).support, |coeffs y p * (ε q <| f m.succ <| e p)| :=
      (norm_sum_le _ fun p => coeffs y p * _)
    _ = ∑ p ∈ (coeffs y).support, |coeffs y p| * ite (p ∈ q.adjacent) 1 0 := by
      simp only [abs_mul, f_matrix]
    _ = ∑ p ∈ (coeffs y).support with p ∈ q.adjacent, |coeffs y p| := by
      simp [sum_filter]
    _ ≤ ∑ p ∈ (coeffs y).support with p ∈ q.adjacent, |coeffs y q| := sum_le_sum fun p _ ↦ H_max p
    _ = #{p ∈ (coeffs y).support | p ∈ q.adjacent} * |coeffs y q| := by
      rw [sum_const, nsmul_eq_mul]
    _ = #((coeffs y).support ∩ q.adjacent.toFinset) * |coeffs y q| := by
      congr with x; simp
    _ ≤ #(H ∩ q.adjacent).toFinset * |ε q y| := by
      refine (mul_le_mul_iff_left₀ H_q_pos).2 ?_
      norm_cast
      apply card_le_card
      rw [Set.toFinset_inter]
      convert! inter_subset_inter_right coeffs_support

end

end Sensitivity

/-! ## Part 1 -/
open Finset Filter

namespace Elkies

variable {k : ℕ}

/-- Neighbours of `x` in `S`: points of `S` at Euclidean distance `1` from `x`. -/
def nbrs (S : Set (Fin k → ℤ)) (x : Fin k → ℤ) : Set (Fin k → ℤ) :=
  {y | y ∈ S ∧ ∑ i, (x i - y i) ^ 2 = 1}

/-- Every element of `S` has at most `n` neighbours in `S`. -/
def MaxDegLE (S : Set (Fin k → ℤ)) (n : ℕ) : Prop :=
  ∀ x ∈ S, (nbrs S x).encard ≤ n

/-- The box `B_r = {x : |x_i| < r}`. -/
def box (k r : ℕ) : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Ioo (-(r : ℤ)) r

open Classical in
/-- `|B_r ∩ S| / |B_r|`. -/
noncomputable def ratio (S : Set (Fin k → ℤ)) (r : ℕ) : ℝ :=
  (#((box k r).filter (· ∈ S)) : ℝ) / #(box k r)

/-- Upper density: `limsup_{r → ∞} |B_r ∩ S| / |B_r|`. -/
noncomputable def upperDensity (S : Set (Fin k → ℤ)) : ℝ := limsup (ratio S) atTop

/-- Elkies' `Δ_k(n)`: the supremum of the upper densities of sets of maximal degree `≤ n`. -/
noncomputable def Delta (k n : ℕ) : ℝ :=
  sSup {d | ∃ S : Set (Fin k → ℤ), MaxDegLE S n ∧ upperDensity S = d}

lemma mem_box {r : ℕ} {x : Fin k → ℤ} : x ∈ box k r ↔ ∀ i, -(r : ℤ) < x i ∧ x i < r := by
  simp [box, Fintype.mem_piFinset]

lemma card_box (r : ℕ) (hr : 1 ≤ r) : (#(box k r) : ℝ) = (2 * (r : ℝ) - 1) ^ k := by
  rw [box, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Ioo]
  push_cast
  congr 1
  have : ((r : ℤ) - -(r : ℤ) - 1).toNat = 2 * r - 1 := by omega
  rw [this, Nat.cast_sub (by omega)]; push_cast; ring

lemma card_box_pos (r : ℕ) (hr : 1 ≤ r) : (0 : ℝ) < #(box k r) := by
  rw [card_box r hr]; apply pow_pos; have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  linarith

lemma ratio_nonneg (S : Set (Fin k → ℤ)) (r : ℕ) : 0 ≤ ratio S r := by
  unfold ratio; positivity

lemma ratio_le_one (S : Set (Fin k → ℤ)) (r : ℕ) : ratio S r ≤ 1 := by
  classical
  unfold ratio
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast card_filter_le _ _

lemma bdd (S : Set (Fin k → ℤ)) : IsBoundedUnder (· ≤ ·) atTop (ratio S) :=
  isBoundedUnder_of ⟨1, fun r => ratio_le_one S r⟩

lemma cobdd (S : Set (Fin k → ℤ)) : IsCoboundedUnder (· ≤ ·) atTop (ratio S) :=
  isCoboundedUnder_le_of_le atTop (fun r => ratio_nonneg S r)

lemma upperDensity_le_one (S : Set (Fin k → ℤ)) : upperDensity S ≤ 1 :=
  limsup_le_of_le (cobdd S) (Eventually.of_forall fun r => ratio_le_one S r)

lemma upperDensity_le_of (S : Set (Fin k → ℤ)) (c : ℝ)
    (h : ∀ ε > 0, ∀ᶠ r in atTop, ratio S r ≤ c + ε) : upperDensity S ≤ c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact limsup_le_of_le (cobdd S) (h ε hε)

lemma le_upperDensity_of (S : Set (Fin k → ℤ)) (c : ℝ)
    (h : ∀ ε > 0, ∀ᶠ r in atTop, c - ε ≤ ratio S r) : c ≤ upperDensity S := by
  apply le_of_forall_sub_le
  intro ε hε
  exact le_limsup_of_frequently_le (h ε hε).frequently (bdd S)

/-- `|B_{r+M}| / |B_r| → 1`. -/
lemma tendsto_box (M : ℕ) :
    Tendsto (fun r : ℕ => (#(box k (r + M)) : ℝ) / #(box k r)) atTop (nhds 1) := by
  have h1 : Tendsto (fun r : ℕ => 2 * (r : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop) |>.congr (fun r => by ring)
  have h2 : Tendsto (fun r : ℕ => 1 + (2 * (M : ℝ)) / (2 * (r : ℝ) - 1)) atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := 2 * (M : ℝ))).div_atTop h1
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add this
  have h3 := h2.pow k
  rw [one_pow] at h3
  apply h3.congr'
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [card_box r hr, card_box (r + M) (by omega), ← div_pow]
  congr 1
  have h1' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have : (0 : ℝ) < 2 * r - 1 := by linarith
  rw [eq_div_iff this.ne', add_mul, div_mul_cancel₀ _ this.ne']; push_cast; ring

lemma tendsto_box' (M : ℕ) :
    Tendsto (fun r : ℕ => (#(box k r) : ℝ) / #(box k (r + M))) atTop (nhds 1) := by
  have := (tendsto_box (k := k) M).inv₀ one_ne_zero
  rw [inv_one] at this
  exact this.congr (fun r => by rw [inv_div])

/-! ### Double counting over translates -/

open Classical in
lemma sum_swap (S : Set (Fin k → ℤ)) (V B : Finset (Fin k → ℤ)) :
    ∑ x ∈ B, #(V.filter (fun v => x + v ∈ S)) = ∑ v ∈ V, #(B.filter (fun x => x + v ∈ S)) := by
  simp only [card_filter]
  exact sum_comm

open Classical in
lemma count_upper (S : Set (Fin k → ℤ)) (V : Finset (Fin k → ℤ)) (M : ℕ)
    (hV : ∀ v ∈ V, ∀ i, |v i| ≤ M) (r : ℕ) :
    ∑ x ∈ box k r, #(V.filter (fun v => x + v ∈ S)) ≤ #V * #((box k (r + M)).filter (· ∈ S)) := by
  rw [sum_swap, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v hv
  apply card_le_card_of_injOn (fun x => x + v)
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_box] at hx ⊢
    refine ⟨fun i => ?_, hx.2⟩
    have := hx.1 i; have := abs_le.mp (hV v hv i)
    simp only [Pi.add_apply]; push_cast; omega
  · intro a _ b _ h; simpa using h

open Classical in
lemma count_lower (S : Set (Fin k → ℤ)) (V : Finset (Fin k → ℤ)) (M : ℕ)
    (hV : ∀ v ∈ V, ∀ i, |v i| ≤ M) (r : ℕ) :
    #V * #((box k r).filter (· ∈ S)) ≤ ∑ x ∈ box k (r + M), #(V.filter (fun v => x + v ∈ S)) := by
  rw [sum_swap, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v hv
  apply card_le_card_of_injOn (fun y => y - v)
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_box] at hx ⊢
    refine ⟨fun i => ?_, by simpa using hx.2⟩
    have := hx.1 i; have := abs_le.mp (hV v hv i)
    simp only [Pi.sub_apply]; push_cast; omega
  · intro a _ b _ h; simpa using h

open Classical in
/-- If every point sees at least `c·|V|` translates in `S`, the upper density is at least `c`. -/
lemma le_upperDensity_of_count (S : Set (Fin k → ℤ)) (V : Finset (Fin k → ℤ)) (M : ℕ)
    (hV : ∀ v ∈ V, ∀ i, |v i| ≤ M) (hV0 : V.Nonempty) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x, c * #V ≤ #(V.filter (fun v => x + v ∈ S))) : c ≤ upperDensity S := by
  apply le_upperDensity_of
  intro ε hε
  have hVpos : (0 : ℝ) < #V := by exact_mod_cast hV0.card_pos
  -- ratio (r+M) ≥ c * |B_r| / |B_{r+M}|
  have key : ∀ r, 1 ≤ r → c * ((#(box k r) : ℝ) / #(box k (r + M))) ≤ ratio S (r + M) := by
    intro r hr
    have hcnt := count_upper S V M hV r
    have hsum : c * #V * #(box k r) ≤ (∑ x ∈ box k r, #(V.filter (fun v => x + v ∈ S)) : ℝ) := by
      have e : (∑ x ∈ box k r, c * (#V : ℝ)) = c * #V * #(box k r) := by
        rw [sum_const, nsmul_eq_mul]; ring
      rw [← e]; exact sum_le_sum (fun x _ => h x)
    have hcnt' : (∑ x ∈ box k r, #(V.filter (fun v => x + v ∈ S)) : ℝ) ≤
        #V * #((box k (r + M)).filter (· ∈ S)) := by exact_mod_cast hcnt
    have hb := card_box_pos (k := k) (r + M) (by omega)
    unfold ratio
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hb]
    nlinarith
  have ht := (tendsto_box' (k := k) M).const_mul c
  rw [mul_one] at ht
  have hev := ht.eventually (lt_mem_nhds (show c - ε < c by linarith))
  rw [eventually_atTop] at hev ⊢
  obtain ⟨R, hR⟩ := hev
  refine ⟨R + 1 + M, fun r hr => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + M := ⟨r - M, by omega⟩
  exact (hR s (by omega)).le.trans (key s (by omega))

open Classical in
/-- If every point sees at most `c·|V|` translates in `S`, the upper density is at most `c`. -/
lemma upperDensity_le_of_count (S : Set (Fin k → ℤ)) (V : Finset (Fin k → ℤ)) (M : ℕ)
    (hV : ∀ v ∈ V, ∀ i, |v i| ≤ M) (hV0 : V.Nonempty) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x, (#(V.filter (fun v => x + v ∈ S)) : ℝ) ≤ c * #V) : upperDensity S ≤ c := by
  apply upperDensity_le_of
  intro ε hε
  have hVpos : (0 : ℝ) < #V := by exact_mod_cast hV0.card_pos
  have key : ∀ r, 1 ≤ r → ratio S r ≤ c * ((#(box k (r + M)) : ℝ) / #(box k r)) := by
    intro r hr
    have hcnt := count_lower S V M hV r
    have hsum : (∑ x ∈ box k (r + M), #(V.filter (fun v => x + v ∈ S)) : ℝ) ≤
        c * #V * #(box k (r + M)) := by
      have e : (∑ x ∈ box k (r + M), c * (#V : ℝ)) = c * #V * #(box k (r + M)) := by
        rw [sum_const, nsmul_eq_mul]; ring
      rw [← e]; exact sum_le_sum (fun x _ => h x)
    have hcnt' : (#V * #((box k r).filter (· ∈ S)) : ℝ) ≤
        (∑ x ∈ box k (r + M), #(V.filter (fun v => x + v ∈ S)) : ℝ) := by exact_mod_cast hcnt
    have hb := card_box_pos (k := k) r hr
    unfold ratio
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hb]
    nlinarith
  have ht := (tendsto_box (k := k) M).const_mul c
  rw [mul_one] at ht
  have hev := ht.eventually (gt_mem_nhds (show c < c + ε by linarith))
  filter_upwards [hev, eventually_ge_atTop 1] with r h1 h2
  exact (key r h2).trans h1.le

end Elkies

/-! ## Part 2 -/
open Finset Filter

namespace Elkies

/-- Unit neighbours are exactly `x ± e_i`. -/
lemma nbr_char {k : ℕ} {x y : Fin k → ℤ} (h : ∑ i, (x i - y i) ^ 2 = 1) :
    ∃ i, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 := by
  have hex : ∃ i, x i - y i ≠ 0 := by
    by_contra hc; push Not at hc; simp [hc] at h
  obtain ⟨i, hi⟩ := hex
  have hsplit : (x i - y i) ^ 2 + ∑ j ∈ univ.erase i, (x j - y j) ^ 2 = ∑ j, (x j - y j) ^ 2 :=
    Finset.add_sum_erase univ (fun j => (x j - y j) ^ 2) (mem_univ i)
  have hpos : 0 < (x i - y i) ^ 2 := by positivity
  have hrest : 0 ≤ ∑ j ∈ univ.erase i, (x j - y j) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have h1 : (x i - y i) ^ 2 = 1 := by omega
  have h0 : ∑ j ∈ univ.erase i, (x j - y j) ^ 2 = 0 := by omega
  have hz : ∀ j, j ≠ i → x j = y j := by
    intro j hj
    have := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 j (mem_erase.mpr ⟨hj, mem_univ _⟩)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    omega
  have hm : (x i - y i - 1) * (x i - y i + 1) = 0 := by ring_nf; linarith
  refine ⟨i, ?_⟩
  rcases mul_eq_zero.mp hm with h2 | h2
  · right; funext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj, hz j hj]
  · left; funext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj, hz j hj]

lemma sum_add_single {k : ℕ} (x : Fin k → ℤ) (i : Fin k) (a : ℤ) :
    ∑ j, (x + Pi.single i a : Fin k → ℤ) j = ∑ j, x j + a := by
  simp [Finset.sum_add_distrib]

lemma sum_sub_single {k : ℕ} (x : Fin k → ℤ) (i : Fin k) (a : ℤ) :
    ∑ j, (x - Pi.single i a : Fin k → ℤ) j = ∑ j, x j - a := by
  simp [Finset.sum_sub_distrib]

/-! ### The checkerboard -/

def checker (k : ℕ) : Set (Fin k → ℤ) := {x | Even (∑ i, x i)}

lemma checker_deg (k : ℕ) : MaxDegLE (checker k) 0 := by
  intro x hx
  have : nbrs (checker k) x = ∅ := by
    ext y
    simp only [nbrs, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy h
    obtain ⟨i, rfl | rfl⟩ := nbr_char h
    · simp only [checker, Set.mem_ofPred_eq, sum_add_single] at hy hx
      exact (Int.not_even_iff_odd.mpr (hx.add_one)) hy
    · simp only [checker, Set.mem_ofPred_eq, sum_sub_single] at hy hx
      exact (Int.not_even_iff_odd.mpr (hx.sub_odd odd_one)) hy
  simp [this]

open Classical in
lemma checker_density (k : ℕ) (hk : 1 ≤ k) : 1 / 2 ≤ upperDensity (checker k) := by
  let i0 : Fin k := ⟨0, hk⟩
  let V : Finset (Fin k → ℤ) := {0, Pi.single i0 1}
  have hne : (0 : Fin k → ℤ) ≠ Pi.single i0 1 := by
    intro h; have := congrFun h i0; simp at this
  have hV : #V = 2 := card_pair hne
  have hVdef : ∀ v, v ∈ V ↔ v = 0 ∨ v = Pi.single i0 1 := by intro v; simp [V]
  apply le_upperDensity_of_count (checker k) V 1 _ ⟨0, by simp [V]⟩ (1 / 2) (by norm_num)
  · intro x
    rw [hV]
    have : #(V.filter (fun v => x + v ∈ checker k)) = 1 := by
      rw [card_eq_one]
      by_cases hx : Even (∑ i, x i)
      · refine ⟨0, ?_⟩
        ext v; rw [mem_filter, hVdef, mem_singleton]; simp only [checker, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · rw [sum_add_single] at h; exact absurd h (Int.not_even_iff_odd.mpr hx.add_one)
        · rintro rfl; simpa using hx
      · refine ⟨Pi.single i0 1, ?_⟩
        ext v; rw [mem_filter, hVdef, mem_singleton]; simp only [checker, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · simp at h; exact absurd h hx
          · rfl
        · rintro rfl
          refine ⟨Or.inr rfl, ?_⟩
          rw [sum_add_single]; exact (Int.not_even_iff_odd.mp hx).add_one
    rw [this]; norm_num
  · intro v hv i
    simp only [V, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · simp
    · by_cases h : i = i0
      · subst h; simp
      · simp [h]

/-! ### Huang's theorem gives the upper bound -/

def beta {k : ℕ} (c : Fin k → Bool) : Fin k → ℤ := fun i => if c i then 1 else 0

lemma beta_inj {k : ℕ} : Function.Injective (beta (k := k)) := by
  intro c d h; funext i; have := congrFun h i; unfold beta at this
  cases hc : c i <;> cases hd : d i <;> simp_all

lemma adj_nbr {k : ℕ} (x : Fin k → ℤ) (q c : Fin k → Bool) (h : c ∈ Sensitivity.Q.adjacent q) :
    ∑ i, ((x + beta q) i - (x + beta c) i) ^ 2 = 1 := by
  obtain ⟨i, hi, huniq⟩ := h
  have : ∀ j, ((x + beta q) j - (x + beta c) j) ^ 2 = if j = i then 1 else 0 := by
    intro j
    simp only [Pi.add_apply, beta]
    by_cases hj : j = i
    · subst hj; cases hq : q j <;> cases hc : c j <;> simp_all
    · have : q j = c j := by by_contra hne; exact hj (huniq j hne)
      simp [hj, this]
  rw [Finset.sum_congr rfl (fun j _ => this j)]; simp

open Classical in
lemma cube_count {m n : ℕ} (S : Set (Fin (m + 1) → ℤ)) (hS : MaxDegLE S n) (hn : n ^ 2 < m + 1)
    (x : Fin (m + 1) → ℤ) : #((univ.image beta).filter (fun v => x + v ∈ S)) ≤ 2 ^ m := by
  by_contra hlt; push Not at hlt
  let H : Set (Sensitivity.Q (m + 1)) := {c | x + beta c ∈ S}
  have hcard : #((univ.image beta).filter (fun v => x + v ∈ S)) = #(H.toFinset) := by
    rw [filter_image, card_image_of_injective _ beta_inj]; congr 1; ext c; simp [H]
  obtain ⟨q, hq, hdeg⟩ := Sensitivity.huang_degree_theorem H (by rw [← hcard]; omega)
  have hsub : (fun c => x + beta c) '' (H ∩ Sensitivity.Q.adjacent q) ⊆ nbrs S (x + beta q) := by
    rintro _ ⟨c, ⟨hcH, hca⟩, rfl⟩
    exact ⟨hcH, adj_nbr x q c hca⟩
  have he := Set.encard_le_encard hsub
  rw [Set.InjOn.encard_image (fun a _ b _ h => beta_inj (add_left_cancel h)),
    Set.encard_eq_coe_toFinset_card] at he
  have h2 := he.trans (hS _ hq)
  have h3 : #((H ∩ Sensitivity.Q.adjacent q).toFinset) ≤ n := by exact_mod_cast h2
  have h4 : Real.sqrt (m + 1) ≤ n := by
    refine hdeg.trans ?_
    exact_mod_cast h3
  have h5 : ((m : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ m + 1 by positivity)
    nlinarith [Real.sqrt_nonneg ((m : ℝ) + 1)]
  have : m + 1 ≤ n ^ 2 := by exact_mod_cast h5
  omega

open Classical in
lemma upperDensity_le_half {k n : ℕ} (hn : n ^ 2 < k) (S : Set (Fin k → ℤ)) (hS : MaxDegLE S n) :
    upperDensity S ≤ 1 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hVc : #(univ.image (beta (k := m + 1))) = 2 ^ (m + 1) := by
    rw [card_image_of_injective _ beta_inj]; simp
  apply upperDensity_le_of_count S (univ.image beta) 1 _ (by simp) (1 / 2) (by norm_num)
  · intro x
    rw [hVc]
    have := cube_count S hS hn x
    have : (#((univ.image beta).filter (fun v => x + v ∈ S)) : ℝ) ≤ 2 ^ m := by exact_mod_cast this
    rw [pow_succ] at *; push_cast; linarith
  · intro v hv i
    obtain ⟨c, _, rfl⟩ := mem_image.mp hv
    unfold beta; split_ifs <;> simp

end Elkies

/-! ## Part 3 -/
open Finset

namespace Elkies

/-- `G = {0,1,2} ⊂ ℤ/6`. -/
def inG (a : ZMod 6) : Prop := a.val < 3

instance : DecidablePred inG := fun a => by unfold inG; infer_instance

/-- Reduction mod 6. -/
def cst {k : ℕ} (x : Fin k → ℤ) : Fin k → ZMod 6 := fun i => (x i : ZMod 6)

/-- Some block (coordinates with the same value of `j / n`) lies entirely in `G`. -/
def P (n : ℕ) {k : ℕ} (z : Fin k → ZMod 6) : Prop :=
  ∃ i : Fin k, ∀ j : Fin k, j.val / n = i.val / n → inG (z j)

/-- Even coordinate sum. -/
def E {k : ℕ} (z : Fin k → ZMod 6) : Prop := (∑ i, z i).val % 2 = 0

/-- The two complementary sets on the torus `(ℤ/6)^k`. -/
def T (n k : ℕ) (b : Bool) : Set (Fin k → ZMod 6) := {z | P n z ↔ (E z ↔ b = true)}

/-- Their lifts to `ℤ^k`. -/
def Sset (n k : ℕ) (b : Bool) : Set (Fin k → ℤ) := {x | cst x ∈ T n k b}

lemma cst_add {k : ℕ} (x : Fin k → ℤ) (i : Fin k) :
    cst (x + Pi.single i 1) = cst x + Pi.single i 1 := by
  funext j; by_cases h : j = i
  · subst h; simp [cst]
  · simp [cst, h]

lemma cst_sub {k : ℕ} (x : Fin k → ℤ) (i : Fin k) :
    cst (x - Pi.single i 1) = cst x - Pi.single i 1 := by
  funext j; by_cases h : j = i
  · subst h; simp [cst]
  · simp [cst, h]

lemma E_add {k : ℕ} (z : Fin k → ZMod 6) (i : Fin k) : E (z + Pi.single i 1) ↔ ¬ E z := by
  unfold E
  have : ∑ j, (z + Pi.single i 1 : Fin k → ZMod 6) j = ∑ j, z j + 1 := by
    simp [Finset.sum_add_distrib]
  rw [this]; generalize ∑ j, z j = s; revert s; decide

lemma E_sub {k : ℕ} (z : Fin k → ZMod 6) (i : Fin k) : E (z - Pi.single i 1) ↔ ¬ E z := by
  unfold E
  have : ∑ j, (z - Pi.single i 1 : Fin k → ZMod 6) j = ∑ j, z j - 1 := by
    simp [Finset.sum_sub_distrib]
  rw [this]; generalize ∑ j, z j = s; revert s; decide

/-- Neighbours inside `Sset` switch `P`. -/
lemma P_switch {n k : ℕ} {b : Bool} {x y : Fin k → ℤ} (hx : x ∈ Sset n k b) (hy : y ∈ Sset n k b)
    (i : Fin k) (h : y = x + Pi.single i 1 ∨ y = x - Pi.single i 1) :
    P n (cst y) ↔ ¬ P n (cst x) := by
  simp only [Sset, T, Set.mem_ofPred_eq] at hx hy
  have hE : E (cst y) ↔ ¬ E (cst x) := by
    rcases h with rfl | rfl
    · rw [cst_add]; exact E_add _ _
    · rw [cst_sub]; exact E_sub _ _
  rw [hy, hx, hE]; tauto

lemma block_card {k n : ℕ} (hn : 1 ≤ n) (c : ℕ) :
    #(univ.filter (fun j : Fin k => j.val / n = c)) ≤ n := by
  calc #(univ.filter (fun j : Fin k => j.val / n = c))
      ≤ #(range n) := by
        apply card_le_card_of_injOn (fun j => j.val % n)
        · intro j _; simp only [coe_range, Set.mem_Iio]; exact Nat.mod_lt _ (by omega)
        · intro a ha b hb hab
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
          apply Fin.ext
          rw [← Nat.div_add_mod a.val n, ← Nat.div_add_mod b.val n, ha, hb]
          simp only at hab; rw [hab]
    _ = n := card_range n

lemma G_out_up : ∀ a : ZMod 6, inG a → ¬ inG (a + 1) → a = 2 := by decide
lemma G_out_dn : ∀ a : ZMod 6, inG a → ¬ inG (a - 1) → a ≠ 2 := by decide
lemma G_in_up : ∀ a : ZMod 6, ¬ inG a → inG (a + 1) → a = 5 := by decide
lemma G_in_dn : ∀ a : ZMod 6, ¬ inG a → inG (a - 1) → a ≠ 5 := by decide

/-- Every point of `Sset n k b` has at most `n` neighbours in it, when `k ≤ n²`. -/
theorem Sset_deg {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n ^ 2) (b : Bool) : MaxDegLE (Sset n k b) n := by
  intro x hx
  by_cases hP : P n (cst x)
  · obtain ⟨i0, hi0⟩ := hP
    let yf : Fin k → (Fin k → ℤ) := fun i =>
      if (x i : ZMod 6) = 2 then x + Pi.single i 1 else x - Pi.single i 1
    have hsub : nbrs (Sset n k b) x ⊆ yf '' ↑(univ.filter (fun j : Fin k => j.val / n = i0.val / n)) := by
      rintro y ⟨hy, hd⟩
      obtain ⟨i, hyi⟩ := nbr_char hd
      have hnP : ¬ P n (cst y) := by
        rw [P_switch hx hy i hyi]; exact not_not.mpr ⟨i0, hi0⟩
      simp only [P, not_exists, not_forall] at hnP
      obtain ⟨j, hj, hjG⟩ := hnP i0
      have hji : j = i := by
        by_contra hne
        apply hjG
        rcases hyi with rfl | rfl
        · rw [cst_add]; simpa [hne] using hi0 j hj
        · rw [cst_sub]; simpa [hne] using hi0 j hj
      subst hji
      refine ⟨j, by simp [hj], ?_⟩
      have hxG := hi0 j hj
      rcases hyi with rfl | rfl
      · rw [cst_add] at hjG; simp at hjG
        have := G_out_up _ hxG hjG
        simp [yf, cst] at this ⊢; simp [this]
      · rw [cst_sub] at hjG; simp at hjG
        have := G_out_dn _ hxG hjG
        simp [yf, cst] at this ⊢; simp [this]
    calc (nbrs (Sset n k b) x).encard
        ≤ (yf '' ↑(univ.filter (fun j : Fin k => j.val / n = i0.val / n))).encard :=
          Set.encard_le_encard hsub
      _ ≤ (↑(univ.filter (fun j : Fin k => j.val / n = i0.val / n)) : Set (Fin k)).encard :=
          Set.encard_image_le _ _
      _ ≤ n := by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast block_card hn _
  · let I : Finset (Fin k) := univ.filter (fun i => ¬ inG (cst x i) ∧
        ∀ j : Fin k, j.val / n = i.val / n → j ≠ i → inG (cst x j))
    let yf : Fin k → (Fin k → ℤ) := fun i =>
      if (x i : ZMod 6) = 5 then x + Pi.single i 1 else x - Pi.single i 1
    have hsub : nbrs (Sset n k b) x ⊆ yf '' ↑I := by
      rintro y ⟨hy, hd⟩
      obtain ⟨i, hyi⟩ := nbr_char hd
      have hPy : P n (cst y) := by rw [P_switch hx hy i hyi]; exact hP
      obtain ⟨i1, hi1⟩ := hPy
      simp only [P, not_exists, not_forall] at hP
      obtain ⟨j0, hj0, hj0G⟩ := hP i1
      have hcy : ∀ j, j ≠ i → cst y j = cst x j := by
        intro j hne
        rcases hyi with rfl | rfl
        · rw [cst_add]; simp [hne]
        · rw [cst_sub]; simp [hne]
      have hj0i : j0 = i := by
        by_contra hne; exact hj0G (hcy j0 hne ▸ hi1 j0 hj0)
      subst hj0i
      have hI : j0 ∈ I := by
        simp only [I, mem_filter, mem_univ, true_and]
        refine ⟨hj0G, fun j hj hne => ?_⟩
        rw [← hcy j hne]; exact hi1 j (by rw [hj, hj0])
      refine ⟨j0, hI, ?_⟩
      have hyG := hi1 j0 hj0
      rcases hyi with rfl | rfl
      · rw [cst_add] at hyG; simp at hyG
        have := G_in_up _ hj0G hyG
        simp [yf, cst] at this ⊢; simp [this]
      · rw [cst_sub] at hyG; simp at hyG
        have := G_in_dn _ hj0G hyG
        simp [yf, cst] at this ⊢; simp [this]
    have hI : #I ≤ n := by
      calc #I ≤ #(range n) := by
            apply card_le_card_of_injOn (fun j => j.val / n)
            · intro j _
              simp only [coe_range, Set.mem_Iio]
              rw [Nat.div_lt_iff_lt_mul (by omega)]
              have := j.isLt; nlinarith
            · intro a ha c hc hac
              simp only [I, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hc
              by_contra hne
              exact hc.1 (ha.2 c hac.symm (Ne.symm hne))
        _ = n := card_range n
    calc (nbrs (Sset n k b) x).encard ≤ (yf '' ↑I).encard := Set.encard_le_encard hsub
      _ ≤ (↑I : Set (Fin k)).encard := Set.encard_image_le _ _
      _ ≤ n := by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hI

end Elkies

/-! ## Part 4 -/
open Finset

namespace Elkies

attribute [local instance] Classical.propDecidable

/-- The sign `(-1)^a` on `ℤ/6`. -/
def sg (a : ZMod 6) : ℤ := if a.val % 2 = 0 then 1 else -1

def gG (a : ZMod 6) : ℤ := if inG a then 1 else 0

lemma sg_add : ∀ a b : ZMod 6, sg (a + b) = sg a * sg b := by decide
lemma sg_zero : sg 0 = 1 := by decide
lemma sum_sg : ∑ a : ZMod 6, sg a = 0 := by decide
lemma sum_sg_gG : ∑ a : ZMod 6, sg a * gG a = 1 := by decide

lemma sg_sum {k : ℕ} (z : Fin k → ZMod 6) (s : Finset (Fin k)) :
    sg (∑ i ∈ s, z i) = ∏ i ∈ s, sg (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sg_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sg_add, ih]

/-- The signed count of the points where `P` fails is `±1`. -/
lemma signed_notP {n k : ℕ} :
    ∑ z : Fin k → ZMod 6, sg (∑ i, z i) * (if P n z then 0 else 1) =
      (-1) ^ #(univ.image (fun i : Fin k => i.val / n)) := by
  classical
  set B := univ.image (fun i : Fin k => i.val / n) with hB
  -- indicator of not P as a product over blocks
  have hind : ∀ z : Fin k → ZMod 6, (if P n z then (0 : ℤ) else 1) =
      ∏ c ∈ B, (-(∏ i ∈ univ.filter (fun i : Fin k => i.val / n = c), gG (z i)) + 1) := by
    intro z
    have h1 : ∀ c, (-(∏ i ∈ univ.filter (fun i : Fin k => i.val / n = c), gG (z i)) + 1) =
        if ¬ ∀ i ∈ univ.filter (fun i : Fin k => i.val / n = c), inG (z i) then 1 else 0 := by
      intro c
      simp only [gG]; rw [prod_boole]; split_ifs <;> simp_all
    simp only [h1]; rw [prod_boole]
    by_cases hp : P n z
    · obtain ⟨i, hi⟩ := hp
      rw [if_pos ⟨i, hi⟩, if_neg]
      intro hall
      exact hall (i.val / n) (mem_image_of_mem _ (mem_univ i))
        (fun j hj => hi j (mem_filter.mp hj).2)
    · rw [if_neg hp, if_pos]
      intro c hc hall
      obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      exact hp ⟨i, fun j hj => hall j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩
  simp only [hind, prod_add, prod_const_one, mul_one, mul_sum]
  rw [sum_comm]
  -- inner sums
  have hin : ∀ U ∈ B.powerset, ∑ z : Fin k → ZMod 6, sg (∑ i, z i) *
      ∏ c ∈ U, (-(∏ i ∈ univ.filter (fun i : Fin k => i.val / n = c), gG (z i))) =
      if U = B then (-1) ^ #B else 0 := by
    intro U hU
    rw [mem_powerset] at hU
    have e1 : ∀ z : Fin k → ZMod 6, sg (∑ i, z i) *
        ∏ c ∈ U, (-(∏ i ∈ univ.filter (fun i : Fin k => i.val / n = c), gG (z i))) =
        (-1) ^ #U * ∏ i, (sg (z i) * (if i.val / n ∈ U then gG (z i) else 1)) := by
      intro z
      rw [prod_neg, sg_sum, prod_mul_distrib, ← prod_filter]
      have : ∏ c ∈ U, ∏ i ∈ univ.filter (fun i : Fin k => i.val / n = c), gG (z i) =
          ∏ i ∈ univ.filter (fun i : Fin k => i.val / n ∈ U), gG (z i) := by
        rw [← prod_fiberwise_of_maps_to (s := univ.filter (fun i : Fin k => i.val / n ∈ U))
          (t := U) (g := fun i : Fin k => i.val / n) (fun i hi => (mem_filter.mp hi).2)]
        apply prod_congr rfl
        intro c hc
        congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h; exact ⟨h ▸ hc, h⟩
        · intro h; exact h.2
      rw [this]; ring
    simp only [e1, ← mul_sum]
    rw [← Fintype.prod_sum (fun (i : Fin k) (a : ZMod 6) =>
      sg a * if i.val / n ∈ U then gG a else 1)]
    have e2 : ∀ i : Fin k, ∑ a : ZMod 6, sg a * (if i.val / n ∈ U then gG a else 1) =
        if i.val / n ∈ U then 1 else 0 := by
      intro i; split_ifs
      · exact sum_sg_gG
      · simpa using sum_sg
    simp only [e2, Fintype.prod_boole]
    by_cases hUB : U = B
    · subst hUB; simp [hB]
    · have : ¬ ∀ i : Fin k, i.val / n ∈ U := by
        intro h; apply hUB
        apply le_antisymm hU
        intro c hc; simp only [hB, mem_image, mem_univ, true_and] at hc
        obtain ⟨i, rfl⟩ := hc; exact h i
      simp [this, hUB]
  rw [sum_congr rfl hin, sum_ite_eq']
  simp

lemma sum_sg_all {k : ℕ} (hk : 1 ≤ k) : ∑ z : Fin k → ZMod 6, sg (∑ i, z i) = 0 := by
  simp only [sg_sum]
  rw [← Fintype.prod_sum]
  apply prod_eq_zero (mem_univ ⟨0, hk⟩)
  exact sum_sg

lemma E_iff (z : Fin k → ZMod 6) : E z ↔ sg (∑ i, z i) = 1 := by
  unfold E; generalize ∑ i, z i = s; revert s; decide

open Classical in
/-- One of the two sets has exactly `6^k/2 + 1` points. -/
theorem exists_big {n k : ℕ} (hk : 1 ≤ k) :
    ∃ b : Bool, 2 * #(univ.filter (· ∈ T n k b)) = 6 ^ k + 2 := by
  have hsum : (#(univ.filter (· ∈ T n k true)) : ℤ) + #(univ.filter (· ∈ T n k false)) = 6 ^ k := by
    have : univ.filter (· ∈ T n k false) = (univ.filter (· ∈ T n k true))ᶜ := by
      ext z; simp only [mem_filter, mem_univ, true_and, mem_compl, T, Set.mem_ofPred_eq]
      by_cases hp : P n z <;> by_cases he : E z <;> simp [hp, he]
    rw [this, card_compl]; push_cast
    rw [Nat.cast_sub (card_le_univ _)]; simp
  have hdiff : (#(univ.filter (· ∈ T n k true)) : ℤ) - #(univ.filter (· ∈ T n k false)) =
      -2 * (-1) ^ #(univ.image (fun i : Fin k => i.val / n)) := by
    rw [← signed_notP (n := n)]
    simp only [card_filter]; push_cast; rw [← sum_sub_distrib]
    have : ∀ z : Fin k → ZMod 6, ((if z ∈ T n k true then (1 : ℤ) else 0) -
        if z ∈ T n k false then 1 else 0) =
        sg (∑ i, z i) - 2 * (sg (∑ i, z i) * (if P n z then 0 else 1)) := by
      intro z
      simp only [T, Set.mem_ofPred_eq, E_iff]
      have : sg (∑ i, z i) = 1 ∨ sg (∑ i, z i) = -1 := by
        unfold sg; split_ifs <;> simp
      rcases this with h | h <;> rw [h] <;> by_cases hp : P n z <;> simp [hp]
    simp only [this, sum_sub_distrib, sum_sg_all hk, ← mul_sum]
    ring
  rcases neg_one_pow_eq_or ℤ #(univ.image (fun i : Fin k => i.val / n)) with h | h
  · refine ⟨false, ?_⟩; rw [h] at hdiff; zify; push_cast; linarith
  · refine ⟨true, ?_⟩; rw [h] at hdiff; zify; push_cast; linarith

end Elkies

/-! ## Part 5 -/
open Finset

namespace Elkies

attribute [local instance] Classical.propDecidable

/-- The residues `{0,…,5}^k`. -/
def V6 (k : ℕ) : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) 6

lemma card_V6 (k : ℕ) : #(V6 k) = 6 ^ k := by
  simp [V6, Fintype.card_piFinset]

lemma cst_add_val {k : ℕ} (x : Fin k → ℤ) (z : Fin k → ZMod 6) :
    cst (x + fun i => (((z i - (x i : ZMod 6)).val : ℕ) : ℤ)) = z := by
  funext i; simp [cst]

lemma lift_count {n k : ℕ} (b : Bool) (x : Fin k → ℤ) :
    #((V6 k).filter (fun v => x + v ∈ Sset n k b)) = #(univ.filter (· ∈ T n k b)) := by
  apply card_bij' (fun v _ => cst (x + v))
    (fun z _ => fun i => (((z i - (x i : ZMod 6)).val : ℕ) : ℤ))
  · intro v hv; simp only [mem_filter] at hv; simpa [Sset] using hv.2
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    simp only [mem_filter, V6, Fintype.mem_piFinset, mem_Ico]
    refine ⟨fun i => ⟨by positivity, ?_⟩, ?_⟩
    · have := ZMod.val_lt (z i - (x i : ZMod 6)); omega
    · simp only [Sset, Set.mem_ofPred_eq]; rw [cst_add_val]; exact hz
  · intro v hv
    simp only [mem_filter, V6, Fintype.mem_piFinset, mem_Ico] at hv
    funext i
    have h1 : (cst (x + v) i - (x i : ZMod 6)) = ((v i : ℤ) : ZMod 6) := by
      simp [cst]
    rw [h1, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (hv.1 i).1 (hv.1 i).2
  · intro z _; exact cst_add_val x z

lemma Sset_density {n k : ℕ} (b : Bool) :
    (#(univ.filter (· ∈ T n k b)) : ℝ) / 6 ^ k ≤ upperDensity (Sset n k b) := by
  apply le_upperDensity_of_count (Sset n k b) (V6 k) 6 _ ⟨0, by simp [V6]⟩ _ (by positivity)
  · intro x
    rw [lift_count, card_V6]; push_cast
    rw [div_mul_cancel₀ _ (by positivity)]
  · intro v hv i
    simp only [V6, Fintype.mem_piFinset, mem_Ico] at hv
    have := hv i; rw [abs_le]; push_cast; constructor <;> linarith [this.1, this.2]

lemma MaxDegLE.mono {k : ℕ} {S : Set (Fin k → ℤ)} {a b : ℕ} (h : MaxDegLE S a) (hab : a ≤ b) :
    MaxDegLE S b := fun x hx => (h x hx).trans (by exact_mod_cast hab)

lemma bddAbove_densities (k n : ℕ) :
    BddAbove {d | ∃ S : Set (Fin k → ℤ), MaxDegLE S n ∧ upperDensity S = d} :=
  ⟨1, by rintro d ⟨S, _, rfl⟩; exact upperDensity_le_one S⟩

/-- If `n² < k` then `Δ_k(n) = 1/2` (Huang's theorem + checkerboard). -/
theorem Delta_eq_half {k n : ℕ} (hn : n ^ 2 < k) : Delta k n = 1 / 2 := by
  have hk : 1 ≤ k := by nlinarith
  have hmem : upperDensity (checker k) ∈
      {d | ∃ S : Set (Fin k → ℤ), MaxDegLE S n ∧ upperDensity S = d} :=
    ⟨checker k, (checker_deg k).mono (Nat.zero_le n), rfl⟩
  apply le_antisymm
  · exact csSup_le ⟨_, hmem⟩ (by rintro d ⟨S, hS, rfl⟩; exact upperDensity_le_half hn S hS)
  · exact (checker_density k hk).trans (le_csSup (bddAbove_densities k n) hmem)

/-- If `k ≤ n²` (and `k ≥ 1`) then `Δ_k(n) ≥ 1/2 + 6^{-k} > 1/2`. -/
theorem Delta_gt_half {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n ^ 2) :
    1 / 2 + 1 / 6 ^ k ≤ Delta k n := by
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hn; omega
    · exact h
  obtain ⟨b, hb⟩ := exists_big (n := n) hk
  have hd := Sset_density (n := n) (k := k) b
  have hcount : (#(univ.filter (· ∈ T n k b)) : ℝ) / 6 ^ k = 1 / 2 + 1 / 6 ^ k := by
    have : (2 * #(univ.filter (· ∈ T n k b)) : ℝ) = 6 ^ k + 2 := by exact_mod_cast hb
    field_simp; linarith
  rw [hcount] at hd
  exact hd.trans (le_csSup (bddAbove_densities k n) ⟨Sset n k b, Sset_deg hn1 hn b, rfl⟩)

/-- **Elkies' Conjecture B holds exactly when `n² < k`.** For `k ≥ 1`:
`Δ_k(n) = 1/2 ↔ n² < k`. (Elkies conjectured `Δ_k(n) = 1/2` for all `n < k`.) -/
theorem conjectureB_iff (k n : ℕ) (hk : 1 ≤ k) : Delta k n = 1 / 2 ↔ n ^ 2 < k := by
  constructor
  · intro h
    by_contra hn; push Not at hn
    have := Delta_gt_half hk hn
    rw [h] at this
    have : (0 : ℝ) < 1 / 6 ^ k := by positivity
    linarith
  · exact Delta_eq_half

/-- Elkies' Conjecture B (`Δ_k(n) = 1/2` whenever `0 ≤ n < k`) is false; e.g. `Δ_3(2) ≠ 1/2`. -/
theorem conjectureB_false : ¬ ∀ k n : ℕ, n < k → Delta k n = 1 / 2 := by
  intro h
  have := (conjectureB_iff 3 2 (by norm_num)).mp (h 3 2 (by norm_num))
  norm_num at this

end Elkies

/-! ## Part 6 -/
open Finset

namespace Elkies

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

def sig (x : Fin k → ℤ) : ZMod 3 := ∑ i, (x i : ZMod 3)
def psi (x : Fin k → ℤ) : ZMod (k + 1) := ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod (k + 1)) * (x i : ZMod (k + 1))

/-- The denser family: `σ(x) ∈ {0,1}` and `ψ(x) ∉ {0,…,k-n-1}`. -/
def F (k n : ℕ) : Set (Fin k → ℤ) := {x | sig x ≠ 2 ∧ k - n ≤ (psi x).val}

lemma sum_single_cast {R : Type*} [AddCommGroupWithOne R] (i : Fin k) :
    ∑ j, (((Pi.single i (1 : ℤ) : Fin k → ℤ) j : ℤ) : R) = 1 := by
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp

lemma sig_add (x : Fin k → ℤ) (i : Fin k) : sig (x + Pi.single i 1) = sig x + 1 := by
  simp only [sig, Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, sum_single_cast]

lemma sig_sub (x : Fin k → ℤ) (i : Fin k) : sig (x - Pi.single i 1) = sig x - 1 := by
  simp only [sig, Pi.sub_apply, Int.cast_sub, Finset.sum_sub_distrib, sum_single_cast]

lemma psi_add (x : Fin k → ℤ) (i : Fin k) :
    psi (x + Pi.single i 1) = psi x + ((i.val + 1 : ℕ) : ZMod (k + 1)) := by
  simp only [psi, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma psi_sub (x : Fin k → ℤ) (i : Fin k) :
    psi (x - Pi.single i 1) = psi x - ((i.val + 1 : ℕ) : ZMod (k + 1)) := by
  simp only [psi, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma card_top_fin (k n : ℕ) (hn : n < k) :
    #(univ.filter (fun a : Fin (k + 1) => k - n ≤ a.val)) = n + 1 := by
  have e : (univ.filter (fun a : Fin (k + 1) => k - n ≤ a.val)).map Fin.valEmbedding =
      Ico (k - n) (k + 1) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨m, h2⟩, h1, rfl⟩
  rw [← card_map Fin.valEmbedding, e, Nat.card_Ico]; omega

lemma card_top (k n : ℕ) (hn : n < k) :
    #(univ.filter (fun a : ZMod (k + 1) => k - n ≤ a.val)) = n + 1 :=
  card_top_fin k n hn

lemma natCast_succ_ne_zero (i : Fin k) : ((i.val + 1 : ℕ) : ZMod (k + 1)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; have := Nat.le_of_dvd (by omega) h; have := i.isLt; omega

lemma natCast_succ_inj {i j : Fin k}
    (h : ((i.val + 1 : ℕ) : ZMod (k + 1)) = ((j.val + 1 : ℕ) : ZMod (k + 1))) : i = j := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have := i.isLt; have := j.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact Fin.ext (by omega)

/-- Exactly `n` of the shifts `p ± (i+1)` stay in the top block. -/
lemma count_shift (n : ℕ) (hn : n < k) (p s : ZMod (k + 1)) (hp : k - n ≤ p.val) (hs : s * s = 1) :
    #(univ.filter (fun i : Fin k => k - n ≤ (p + s * ((i.val + 1 : ℕ) : ZMod (k + 1))).val)) = n := by
  set g : Fin k → ZMod (k + 1) := fun i => p + s * ((i.val + 1 : ℕ) : ZMod (k + 1)) with hg
  have ginj : Function.Injective g := by
    intro i j h
    simp only [hg, add_right_inj] at h
    apply natCast_succ_inj
    have := congrArg (s * ·) h; simp only [← mul_assoc, hs, one_mul] at this; exact this
  have himg : univ.image g = univ.erase p := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      simp only [hg, ne_eq, add_eq_left]
      intro h0
      apply natCast_succ_ne_zero i
      have := congrArg (s * ·) h0; simpa [← mul_assoc, hs] using this
    · rw [card_image_of_injective _ ginj, card_erase_of_mem (mem_univ _)]
      simp [ZMod.card]
  have : univ.filter (fun i : Fin k => k - n ≤ (g i).val) =
      (univ.filter (fun i : Fin k => k - n ≤ (g i).val)) := rfl
  calc #(univ.filter (fun i : Fin k => k - n ≤ (g i).val))
      = #((univ.image g).filter (fun a => k - n ≤ a.val)) := by
        rw [filter_image, card_image_of_injective _ ginj]
    _ = #((univ.erase p).filter (fun a => k - n ≤ a.val)) := by rw [himg]
    _ = #(univ.filter (fun a : ZMod (k + 1) => k - n ≤ a.val)) - 1 := by
        rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨mem_univ p, hp⟩)]
    _ = n := by rw [card_top k n hn]; rfl

theorem F_deg (n : ℕ) (hn : n < k) : MaxDegLE (F k n) n := by
  intro x hx
  obtain ⟨hs, hp⟩ := hx
  -- the relevant sign
  have key : ∃ s : ZMod (k + 1), s * s = 1 ∧ ∃ f : Fin k → (Fin k → ℤ), nbrs (F k n) x ⊆ f ''
        ↑(univ.filter (fun i : Fin k => k - n ≤ (psi x + s * ((i.val + 1 : ℕ) : ZMod (k + 1))).val)) := by
    have h3 : sig x = 0 ∨ sig x = 1 := by
      generalize sig x = a at hs ⊢; revert a; decide
    rcases h3 with h0 | h1
    · refine ⟨1, one_mul 1, fun i => x + Pi.single i 1, ?_⟩
      rintro y ⟨hy, hd⟩
      obtain ⟨i, rfl | rfl⟩ := nbr_char hd
      · refine ⟨i, ?_, rfl⟩
        have := hy.2; rw [psi_add] at this
        simpa using this
      · exfalso; apply hy.1; rw [sig_sub, h0]; decide
    · by_cases hk1 : (-1 : ZMod (k + 1)) = 1
      · -- k + 1 ≤ 2: then k = 1, n = 0
        have : k + 1 ∣ 2 := by
          have : ((2 : ℕ) : ZMod (k + 1)) = 0 := by
            have := congrArg (· + 1) hk1; simp at this; push_cast; linear_combination -this
          exact (ZMod.natCast_eq_zero_iff _ _).mp this
        have hk' : k = 1 := by have := Nat.le_of_dvd (by norm_num) this; have : k ≠ 0 := by omega
                               omega
        subst hk'
        have hn0 : n = 0 := by omega
        subst hn0
        refine ⟨1, one_mul 1, fun i => x - Pi.single i 1, ?_⟩
        rintro y ⟨hy, hd⟩
        obtain ⟨i, rfl | rfl⟩ := nbr_char hd
        · exfalso; apply hy.1; rw [sig_add, h1]; decide
        · refine ⟨i, ?_, ?_⟩
          · have := hy.2; rw [psi_sub] at this
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
            have hi : ((i.val + 1 : ℕ) : ZMod 2) = 1 := by
              have : (i : ℕ) = 0 := by omega
              simp [this]
            rw [hi] at this ⊢
            have e : psi x - 1 = psi x + 1 * 1 := by
              have : (-1 : ZMod 2) = 1 := by decide
              rw [one_mul, sub_eq_add_neg, this]
            rw [← e]; exact this
          · rfl
      · refine ⟨-1, by simp, fun i => x - Pi.single i 1, ?_⟩
        rintro y ⟨hy, hd⟩
        obtain ⟨i, rfl | rfl⟩ := nbr_char hd
        · exfalso; apply hy.1; rw [sig_add, h1]; decide
        · refine ⟨i, ?_, rfl⟩
          have := hy.2; rw [psi_sub] at this
          simpa [sub_eq_add_neg] using this
  obtain ⟨s, hs2, f, hsub⟩ := key
  calc (nbrs (F k n) x).encard ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_image_le _ _
    _ = n := by rw [Set.encard_coe_eq_coe_finsetCard, count_shift n hn _ s hp hs2]

end Elkies

/-! ## Part 7 -/
open Finset

namespace Elkies

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

/-- Translation vectors `j e₀ + l (e₁ - e₀)`. -/
def wv (k : ℕ) (t : Fin 3 × Fin (k + 1)) : Fin k → ℤ := fun i =>
  if i.val = 0 then ((t.1 : ℕ) : ℤ) - ((t.2 : ℕ) : ℤ) else if i.val = 1 then ((t.2 : ℕ) : ℤ) else 0

lemma wv_inj (hk : 2 ≤ k) : Function.Injective (wv k) := by
  intro t u h
  have h0 := congrFun h ⟨0, by omega⟩
  have h1 := congrFun h ⟨1, by omega⟩
  simp [wv] at h0 h1
  have : (t.2 : ℕ) = u.2 := by exact_mod_cast h1
  have : (t.1 : ℕ) = u.1 := by omega
  exact Prod.ext (Fin.ext (by assumption)) (Fin.ext (by assumption))

lemma sig_wv (hk : 2 ≤ k) (x : Fin k → ℤ) (t : Fin 3 × Fin (k + 1)) :
    sig (x + wv k t) = sig x + (((t.1 : ℕ)) : ZMod 3) := by
  simp only [sig, Pi.add_apply, Int.cast_add, sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_add (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ (by simp)]
  · simp [wv]
  · intro i hi
    have h0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h => hi.2 (Fin.ext h)
    simp [wv, h0, h1]

lemma psi_wv (hk : 2 ≤ k) (x : Fin k → ℤ) (t : Fin 3 × Fin (k + 1)) :
    psi (x + wv k t) = psi x + (((t.1 : ℕ)) : ZMod (k + 1)) + (((t.2 : ℕ)) : ZMod (k + 1)) := by
  simp only [psi, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]
  rw [add_assoc]; congr 1
  rw [Fintype.sum_eq_add (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ (by simp)]
  · simp [wv]; push_cast; ring
  · intro i hi
    have h0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h => hi.2 (Fin.ext h)
    simp [wv, h0, h1]

lemma card_ne_two : #(univ.filter (fun a : ZMod 3 => a ≠ 2)) = 2 := by decide

lemma count_F (hk : 2 ≤ k) (n : ℕ) (hn : n < k) (x : Fin k → ℤ) :
    #((univ.image (wv k)).filter (fun v => x + v ∈ F k n)) = 2 * (n + 1) := by
  rw [filter_image, card_image_of_injective _ (wv_inj hk)]
  let φ : Fin 3 × Fin (k + 1) → ZMod 3 × ZMod (k + 1) := fun t =>
    (sig x + (((t.1 : ℕ)) : ZMod 3), psi x + (((t.1 : ℕ)) : ZMod (k + 1)) + (((t.2 : ℕ)) : ZMod (k + 1)))
  have φinj : Function.Injective φ := by
    intro t u h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : (((t.1 : ℕ)) : ZMod 3) = (((u.1 : ℕ)) : ZMod 3) := add_left_cancel h1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt t.1.isLt, Nat.mod_eq_of_lt u.1.isLt] at e1
    have e1' : t.1 = u.1 := Fin.ext e1
    rw [e1', add_right_inj] at h2
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt t.2.isLt, Nat.mod_eq_of_lt u.2.isLt] at h2
    exact Prod.ext e1' (Fin.ext h2)
  have himg : univ.image φ = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injective _ φinj]
    simp [ZMod.card]
  have hfil : univ.filter (fun t => x + wv k t ∈ F k n) =
      univ.filter (fun t => (φ t).1 ≠ 2 ∧ k - n ≤ (φ t).2.val) := by
    ext t; simp only [mem_filter, mem_univ, true_and, F, Set.mem_ofPred_eq, sig_wv hk, psi_wv hk, φ]
  rw [hfil]
  have : #(univ.filter (fun t => (φ t).1 ≠ 2 ∧ k - n ≤ (φ t).2.val)) =
      #((univ.image φ).filter (fun q : ZMod 3 × ZMod (k + 1) => q.1 ≠ 2 ∧ k - n ≤ q.2.val)) := by
    rw [filter_image, card_image_of_injective _ φinj]
  have hp : univ.filter (fun q : ZMod 3 × ZMod (k + 1) => q.1 ≠ 2 ∧ k - n ≤ q.2.val) =
      (univ.filter (fun a : ZMod 3 => a ≠ 2)) ×ˢ (univ.filter (fun a : ZMod (k + 1) => k - n ≤ a.val)) := by
    ext q; simp
  rw [this, himg, hp, card_product, card_ne_two, card_top k n hn]

/-- **Second theorem.** For `2 ≤ k` and `n < k`, `Δ_k(n) ≥ 2(n+1)/(3(k+1))`. -/
theorem Delta_ge_family (hk : 2 ≤ k) (n : ℕ) (hn : n < k) :
    (2 * (n + 1) : ℝ) / (3 * (k + 1)) ≤ Delta k n := by
  have hVc : #(univ.image (wv k)) = 3 * (k + 1) := by
    rw [card_image_of_injective _ (wv_inj hk)]; simp
  have hd : (2 * (n + 1) : ℝ) / (3 * (k + 1)) ≤ upperDensity (F k n) := by
    apply le_upperDensity_of_count (F k n) (univ.image (wv k)) (k + 1) _ (by simp) _ (by positivity)
    · intro x
      rw [count_F hk n hn x, hVc]; push_cast
      rw [div_mul_cancel₀ _ (by positivity)]
    · intro v hv i
      obtain ⟨t, _, rfl⟩ := mem_image.mp hv
      have := t.1.isLt; have := t.2.isLt
      simp only [wv]; split_ifs <;> rw [abs_le] <;> push_cast <;> constructor <;> omega
  exact hd.trans (le_csSup (bddAbove_densities k n) ⟨F k n, F_deg n hn, rfl⟩)

/-- In particular `Δ_4(3) ≥ 8/15` and `Δ_k(k-1) ≥ 2k/(3k+3)`. -/
example : (8 : ℝ) / 15 ≤ Delta 4 3 := by
  have := Delta_ge_family (k := 4) (by norm_num) 3 (by norm_num); norm_num at this ⊢; linarith

end Elkies

#print axioms Elkies.conjectureB_iff
#print axioms Elkies.conjectureB_false
#print axioms Elkies.Delta_ge_family

/-! # Part 2: `7/10 ≤ Δ₄(5) ≤ 8/11 - 1/2816`

The upper bound uses a SAT certificate in LRAT format (files `delta45_window.cnf`,
`delta45_window.lrat`), checked by the Lean kernel through Mathlib's `Mathlib.Tactic.Sat.FromLRAT`.
The kernel also checks that the certificate's formula is the clause list `allClauses` defined
below. -/

namespace Elkies
open Sat

def combos : ℕ → List (Fin 8) → List (List (Fin 8))
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (combos k xs).map (x :: ·) ++ combos (k + 1) xs

def idx (a : Fin 4 → ℕ) : ℕ := a 0 + 6 * a 1 + 36 * a 2 + 216 * a 3

def nbIdx (a : Fin 4 → ℕ) (j : Fin 8) : ℕ :=
  ![idx a + 1, idx a - 1, idx a + 6, idx a - 6, idx a + 36, idx a - 36, idx a + 216, idx a - 216] j

def clausesAt (a : Fin 4 → ℕ) : List (List Literal) :=
  (List.finRange 8).map (fun j => [Literal.neg (idx a), Literal.neg (nbIdx a j)]) ++
  (combos 4 (List.finRange 8)).map (fun s => Literal.pos (idx a) :: s.map (fun j => Literal.neg (nbIdx a j))) ++
  (combos 6 (List.finRange 8)).map (fun s => Literal.pos (idx a) :: s.map (fun j => Literal.pos (nbIdx a j)))

def centers : List (Fin 4 → ℕ) :=
  [1, 2, 3, 4].flatMap fun a0 => [1, 2, 3, 4].flatMap fun a1 =>
    [1, 2, 3, 4].flatMap fun a2 => [1, 2, 3, 4].map fun a3 => ![a0, a1, a2, a3]

def allClauses : List (List Literal) := centers.flatMap clausesAt

end Elkies



open Lean Elab Command Meta Mathlib.Tactic.Sat in
elab "lrat_core " n:ident c:ident cnf:str lrat:str : command => do
  Command.liftTermElabM do
    let cnf ← IO.FS.readFile cnf.getString
    let lrat ← IO.FS.readFile lrat.getString
    let (_, ctx, _, pf) ← fromLRATAux cnf lrat n.getId
    addDecl <| Declaration.defnDecl
      { name := c.getId, levelParams := [], type := mkConst ``Sat.Fmla,
        value := ctx, hints := .abbrev, safety := .safe }
    let ty ← inferType pf
    addDecl <| Declaration.thmDecl { name := n.getId, levelParams := [], type := ty, value := pf }

lrat_core Elkies.windowRefuted Elkies.windowCtx "delta45_window.cnf" "delta45_window.lrat"

open Lean Elab Command Meta in
elab "kernel_rfl " n:ident a:ident b:ident : command => do
  Command.liftTermElabM do
    let ty ← mkEq (mkConst a.getId) (mkConst b.getId)
    let pf ← mkEqRefl (mkConst b.getId)
    addDecl <| Declaration.thmDecl { name := n.getId, levelParams := [], type := ty, value := pf }

set_option maxRecDepth 1000000 in
kernel_rfl Elkies.windowCtx_eq Elkies.windowCtx Elkies.allClauses
#print axioms Elkies.windowCtx_eq

open Finset

namespace Elkies
open Sat
attribute [local instance] Classical.propDecidable

lemma satisfies_iff (v : Valuation) (c : List Literal) : v.satisfies c ↔ ¬ ∀ l ∈ c, v.neg l := by
  induction c with
  | nil => simp [Valuation.satisfies]
  | cons l c ih => simp only [Valuation.satisfies, ih, List.forall_mem_cons]; tauto

lemma combos_sub : ∀ (k : ℕ) (l s : List (Fin 8)), s ∈ combos k l → s.Sublist l ∧ s.length = k
  | 0, _, s, h => by simp [combos] at h; subst h; simp
  | _ + 1, [], s, h => by simp [combos] at h
  | k + 1, x :: xs, s, h => by
    simp only [combos, List.mem_append, List.mem_map] at h
    rcases h with ⟨t, ht, rfl⟩ | h
    · obtain ⟨h1, h2⟩ := combos_sub k xs t ht
      exact ⟨h1.cons_cons x, by simp [h2]⟩
    · obtain ⟨h1, h2⟩ := combos_sub (k + 1) xs s h
      exact ⟨h1.cons x, h2⟩

/-- The eight unit vectors `±e_i`. -/
def vec (j : Fin 8) : Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, -1, 0],
    ![0, 0, 0, 1], ![0, 0, 0, -1]] j

/-- Number of the eight neighbours of `x` outside `S`. -/
noncomputable def tcount (S : Set (Fin 4 → ℤ)) (x : Fin 4 → ℤ) : ℕ := #(univ.filter fun j => x + vec j ∉ S)

/-- Tight points: points of `S` with exactly 5 neighbours in `S`, points outside `S` with all
eight neighbours in `S`. -/
def Tight (S : Set (Fin 4 → ℤ)) (x : Fin 4 → ℤ) : Prop :=
  (x ∈ S ∧ tcount S x = 3) ∨ (x ∉ S ∧ tcount S x = 0)

def dec (n : ℕ) : Fin 4 → ℤ := ![((n % 6 : ℕ) : ℤ), ((n / 6 % 6 : ℕ) : ℤ), ((n / 36 % 6 : ℕ) : ℤ),
  ((n / 216 % 6 : ℕ) : ℤ)]

lemma dec_idx (a : Fin 4 → ℕ) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ 4) :
    dec (idx a) = fun i => (a i : ℤ) := by
  obtain ⟨h0, h0'⟩ := ha 0; obtain ⟨h1, h1'⟩ := ha 1
  obtain ⟨h2, h2'⟩ := ha 2; obtain ⟨h3, h3'⟩ := ha 3
  funext i; fin_cases i <;> simp [dec, idx] <;> omega

set_option maxRecDepth 100000 in
lemma dec_nb (a : Fin 4 → ℕ) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ 4) (j : Fin 8) :
    dec (nbIdx a j) = (fun i => (a i : ℤ)) + vec j := by
  obtain ⟨h0, h0'⟩ := ha 0; obtain ⟨h1, h1'⟩ := ha 1
  obtain ⟨h2, h2'⟩ := ha 2; obtain ⟨h3, h3'⟩ := ha 3
  funext i
  fin_cases j <;> fin_cases i <;> simp [dec, nbIdx, idx, vec] <;> omega

lemma mem_centers {a : Fin 4 → ℕ} (h : a ∈ centers) : ∀ i, 1 ≤ a i ∧ a i ≤ 4 := by
  simp only [centers, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at h
  obtain ⟨a0, h0, a1, h1, a2, h2, a3, h3, rfl⟩ := h
  intro i; fin_cases i <;> simp <;> omega

/-- The valuation attached to `S` and the window corner `z`: variable `n` is true when the
point `z + dec n` lies outside `S`. -/
def val (S : Set (Fin 4 → ℤ)) (z : Fin 4 → ℤ) : Valuation := fun n => z + dec n ∉ S

lemma clauses_ok (S : Set (Fin 4 → ℤ)) (hdeg : ∀ x ∈ S, 3 ≤ tcount S x) (z : Fin 4 → ℤ)
    (ht : ∀ a : Fin 4 → ℕ, (∀ i, 1 ≤ a i ∧ a i ≤ 4) → Tight S (z + fun i => (a i : ℤ))) :
    ∀ c : List Literal, c ∈ allClauses → (val S z).satisfies c := by
  intro c hc
  simp only [allClauses, List.mem_flatMap] at hc
  obtain ⟨a, ha, hc⟩ := hc
  have hb := mem_centers ha
  set x : Fin 4 → ℤ := z + fun i => (a i : ℤ) with hx
  have hvx : val S z (idx a) ↔ x ∉ S := by simp [val, dec_idx a hb, hx]
  have hvn : ∀ j, val S z (nbIdx a j) ↔ x + vec j ∉ S := by
    intro j; simp [val, dec_nb a hb, hx, add_assoc]
  have htx := ht a hb
  rw [← hx] at htx
  unfold clausesAt at hc
  rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map] at hc
  rcases hc with (⟨j, -, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩ <;> refine (satisfies_iff _ _).2 ?_
  · -- a point outside `S` has no neighbour outside `S`
    intro hall
    have h1 := hall _ List.mem_cons_self
    have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Valuation.neg] at h1 h2
    rw [hvx] at h1; rw [hvn] at h2
    rcases htx with ⟨h, -⟩ | ⟨-, h0⟩
    · exact h1 h
    · have : j ∈ univ.filter fun j => x + vec j ∉ S := by simp [h2]
      unfold tcount at h0
      rw [card_eq_zero] at h0; rw [h0] at this; simp at this
  · -- a point of `S` has at most three neighbours outside `S`
    intro hall
    have h1 := hall _ List.mem_cons_self
    simp only [Valuation.neg] at h1
    rw [hvx, not_not] at h1
    obtain ⟨hsub, hlen⟩ := combos_sub 4 _ s hs
    have hnd : s.Nodup := hsub.nodup (List.nodup_finRange 8)
    have hin : s.toFinset ⊆ univ.filter fun j => x + vec j ∉ S := by
      intro j hj
      rw [List.mem_toFinset] at hj
      have := hall _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hj))
      simp only [Valuation.neg] at this
      simpa [hvn] using this
    have hc4 := card_le_card hin
    rw [List.toFinset_card_of_nodup hnd, hlen] at hc4
    rcases htx with ⟨-, h3⟩ | ⟨h, -⟩
    · unfold tcount at h3; omega
    · exact h h1
  · -- a point of `S` has at most five neighbours in `S`
    intro hall
    have h1 := hall _ List.mem_cons_self
    simp only [Valuation.neg] at h1
    rw [hvx, not_not] at h1
    obtain ⟨hsub, hlen⟩ := combos_sub 6 _ s hs
    have hnd : s.Nodup := hsub.nodup (List.nodup_finRange 8)
    have hin : (univ.filter fun j => x + vec j ∉ S) ⊆ univ \ s.toFinset := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
      intro hjs
      have := hall _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hjs))
      simp only [Valuation.neg] at this
      rw [hvn] at this; exact this hj
    have hc := card_le_card hin
    rw [card_sdiff_of_subset (subset_univ _), List.toFinset_card_of_nodup hnd, hlen,
      card_univ, Fintype.card_fin] at hc
    have := hdeg x h1
    unfold tcount at this; omega

/-- **No 4⁴ block of tight points.** Every translate of `{0,1,2,3}⁴` contains a point that is not
tight (kernel-checked SAT certificate). -/
theorem exists_not_tight (S : Set (Fin 4 → ℤ)) (hdeg : ∀ x ∈ S, 3 ≤ tcount S x)
    (w : Fin 4 → ℤ) : ∃ u : Fin 4 → ℤ, (∀ i, 0 ≤ u i ∧ u i < 4) ∧ ¬ Tight S (w + u) := by
  by_contra hcon
  push Not at hcon
  have ht : ∀ a : Fin 4 → ℕ, (∀ i, 1 ≤ a i ∧ a i ≤ 4) →
      Tight S ((w - 1) + fun i => (a i : ℤ)) := by
    intro a ha
    have := hcon (fun i => (a i : ℤ) - 1) (fun i => by have := ha i; omega)
    have e : (w - 1) + (fun i => (a i : ℤ)) = w + fun i => (a i : ℤ) - 1 := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring
    rw [e]; exact this
  have hsat : (val S (w - 1)).satisfies_fmla windowCtx :=
    ⟨fun c hc => by rw [windowCtx_eq] at hc; exact clauses_ok S hdeg _ ht c hc⟩
  have hpf : windowCtx.proof Clause.nil := windowRefuted
  exact hpf _ hsat

end Elkies

open Finset Filter

namespace Elkies
attribute [local instance] Classical.propDecidable

def flip8 (j : Fin 8) : Fin 8 := ![1, 0, 3, 2, 5, 4, 7, 6] j

set_option maxRecDepth 100000 in
lemma vec_flip (j : Fin 8) : vec (flip8 j) = -vec j := by
  funext i; fin_cases j <;> fin_cases i <;> simp [vec, flip8]

lemma flip_flip (j : Fin 8) : flip8 (flip8 j) = j := by
  fin_cases j <;> rfl

noncomputable def slack (S : Set (Fin 4 → ℤ)) (x : Fin 4 → ℤ) : ℕ :=
  if x ∈ S then tcount S x - 3 else tcount S x

lemma one_le_slack (S : Set (Fin 4 → ℤ)) (hdeg : ∀ x ∈ S, 3 ≤ tcount S x) (x : Fin 4 → ℤ)
    (h : ¬ Tight S x) : 1 ≤ slack S x := by
  unfold slack Tight at *
  by_cases hx : x ∈ S
  · have := hdeg x hx; simp only [hx, ite_true, true_and, not_true, false_and, or_false] at h ⊢
    omega
  · simp only [hx, ite_false, false_and, not_false_eq_true, true_and, false_or] at h ⊢; omega

def cube (L : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Ico (0 : ℤ) L
def inner (L : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Ico (1 : ℤ) (L - 1)

lemma card_cube (L : ℕ) : #(cube L) = L ^ 4 := by
  simp [cube, Fintype.card_piFinset]

lemma card_inner (L : ℕ) : #(inner L) = (L - 2) ^ 4 := by
  simp only [inner, Fintype.card_piFinset, Int.card_Ico, prod_const, card_univ, Fintype.card_fin]
  congr 1; omega

lemma inner_sub (L : ℕ) : inner L ⊆ cube L := by
  intro v hv
  simp only [inner, cube, Fintype.mem_piFinset, mem_Ico] at hv ⊢
  intro i; have := hv i; omega

lemma mem_cube {L : ℕ} {v : Fin 4 → ℤ} : v ∈ cube L ↔ ∀ i, 0 ≤ v i ∧ v i < L := by
  simp [cube]

lemma inner_add {L : ℕ} {v : Fin 4 → ℤ} (hv : v ∈ inner L) (j : Fin 8) : v + vec j ∈ cube L := by
  simp only [inner, Fintype.mem_piFinset, mem_Ico] at hv
  rw [mem_cube]; intro i
  have := hv i
  have hb : -1 ≤ vec j i ∧ vec j i ≤ 1 := by fin_cases j <;> fin_cases i <;> simp [vec]
  simp only [Pi.add_apply]; omega

lemma card_prod_filter (V : Finset (Fin 4 → ℤ)) (P : (Fin 4 → ℤ) → Fin 8 → Prop)
    [∀ v j, Decidable (P v j)] :
    #((V ×ˢ (univ : Finset (Fin 8))).filter fun q => P q.1 q.2) =
      ∑ v ∈ V, #(univ.filter fun j => P v j) := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun v _ => (card_filter _ _).symm

/-- The local count: a cube of side `4m` contains at most about `(8/11 - 1/2816)` of its points
in `S`. -/
lemma local_count (S : Set (Fin 4 → ℤ)) (hdeg : ∀ x ∈ S, 3 ≤ tcount S x) (m : ℕ) :
    11 * #((cube (4 * m)).filter (· ∈ S)) + m ^ 4 + 8 * #(inner (4 * m)) ≤
      16 * #(cube (4 * m)) := by
  set L := 4 * m
  set V := cube L
  set I := inner L
  let a : (Fin 4 → ℤ) → ℕ := fun v => #(univ.filter fun j => v ∈ S ∧ v + vec j ∈ V ∧ v + vec j ∉ S)
  let b : (Fin 4 → ℤ) → ℕ := fun v => #(univ.filter fun j => v ∉ S ∧ v + vec j ∈ V ∧ v + vec j ∈ S)
  -- double counting of the edges between `S` and its complement inside `V`
  have hAB : ∑ v ∈ V, a v = ∑ v ∈ V, b v := by
    have e1 := card_prod_filter V (fun v j => v ∈ S ∧ v + vec j ∈ V ∧ v + vec j ∉ S)
    have e2 := card_prod_filter V (fun v j => v ∉ S ∧ v + vec j ∈ V ∧ v + vec j ∈ S)
    beta_reduce at e1 e2
    have key : #((V ×ˢ (univ : Finset (Fin 8))).filter
          fun q => q.1 ∈ S ∧ q.1 + vec q.2 ∈ V ∧ q.1 + vec q.2 ∉ S) =
        #((V ×ˢ (univ : Finset (Fin 8))).filter
          fun q => q.1 ∉ S ∧ q.1 + vec q.2 ∈ V ∧ q.1 + vec q.2 ∈ S) := by
      apply card_nbij' (fun q => (q.1 + vec q.2, flip8 q.2)) (fun q => (q.1 + vec q.2, flip8 q.2))
      · intro q hq
        simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_univ, and_true] at hq ⊢
        obtain ⟨h1, h2, h3, h4⟩ := hq
        refine ⟨h3, h4, ?_, ?_⟩ <;> rw [vec_flip, add_neg_cancel_right] <;> assumption
      · intro q hq
        simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_univ, and_true] at hq ⊢
        obtain ⟨h1, h2, h3, h4⟩ := hq
        refine ⟨h3, h4, ?_, ?_⟩ <;> rw [vec_flip, add_neg_cancel_right] <;> assumption
      · intro q _; simp [vec_flip, flip_flip]
      · intro q _; simp [vec_flip, flip_flip]
    simp only [a, b]
    exact e1.symm.trans (key.trans e2)
  -- the pointwise inequality
  have hpt : ∀ v ∈ V, (if v ∈ S then 3 else 0) + slack S v + b v ≤
      a v + (if v ∈ S then 0 else 8) + (if v ∈ I then 0 else 8) := by
    intro v hv
    by_cases hs : v ∈ S
    · have hb0 : b v = 0 := by simp [b, hs]
      have h3 := hdeg v hs
      have hsl : slack S v = tcount S v - 3 := by simp [slack, hs]
      have hsplit : tcount S v ≤ a v + #(univ.filter fun j => v + vec j ∉ V) := by
        unfold tcount
        calc #(univ.filter fun j => v + vec j ∉ S)
            ≤ #((univ.filter fun j => v ∈ S ∧ v + vec j ∈ V ∧ v + vec j ∉ S) ∪
                (univ.filter fun j => v + vec j ∉ V)) := by
              apply card_le_card; intro j; simp only [mem_filter, mem_univ, true_and, mem_union]
              intro hj; by_cases hjV : v + vec j ∈ V
              · exact Or.inl ⟨hs, hjV, hj⟩
              · exact Or.inr hjV
          _ ≤ _ := card_union_le _ _
      have hout : #(univ.filter fun j => v + vec j ∉ V) ≤ if v ∈ I then 0 else 8 := by
        split_ifs with hI
        · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]; intro j _; exact not_not.2 (inner_add hI j)
        · exact (card_le_univ _).trans (by simp)
      simp only [hs, ite_true]; omega
    · have ha0 : a v = 0 := by simp [a, hs]
      have hsl : slack S v = tcount S v := by simp [slack, hs]
      have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin 8)))
        (fun j => v + vec j ∈ S)
      have hbS : b v ≤ #(univ.filter fun j => v + vec j ∈ S) := by
        apply card_le_card; intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have : tcount S v = #(univ.filter fun j => ¬ (v + vec j ∈ S)) := rfl
      simp only [card_univ, Fintype.card_fin] at hsum
      simp only [hs, ite_false]; omega
  have hsum := sum_le_sum hpt
  simp only [sum_add_distrib] at hsum
  rw [hAB] at hsum
  -- the slack is at least one on each of the `m⁴` blocks
  have hslack : m ^ 4 ≤ ∑ v ∈ V, slack S v := by
    let Q : (Fin 4 → ℤ) → Finset (Fin 4 → ℤ) := fun b => (cube 4).image fun u => (fun i => 4 * b i) + u
    have hdisj : ((cube m : Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)).PairwiseDisjoint Q := by
      intro b _ b' _ hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro v hv hv'
      simp only [Q, mem_image, mem_cube] at hv hv'
      obtain ⟨u, hu, rfl⟩ := hv
      obtain ⟨u', hu', he⟩ := hv'
      apply hne; funext i
      have := congrFun he i; have := hu i; have := hu' i
      simp only [Pi.add_apply] at *; omega
    have hsub : (cube m).biUnion Q ⊆ V := by
      intro v hv
      simp only [mem_biUnion, Q, mem_image, mem_cube] at hv
      obtain ⟨b, hb, u, hu, rfl⟩ := hv
      rw [mem_cube]; intro i; have := hb i; have := hu i
      simp only [Pi.add_apply]; constructor <;> push_cast [L] <;> omega
    calc m ^ 4 = ∑ b ∈ cube m, 1 := by simp [card_cube]
      _ ≤ ∑ b ∈ cube m, ∑ v ∈ Q b, slack S v := by
          apply sum_le_sum; intro b _
          obtain ⟨u, hu, hnt⟩ := exists_not_tight S hdeg (fun i => 4 * b i)
          have hmem : (fun i => 4 * b i) + u ∈ Q b :=
            mem_image.2 ⟨u, mem_cube.2 hu, rfl⟩
          exact (one_le_slack S hdeg _ hnt).trans (single_le_sum (fun _ _ => Nat.zero_le _) hmem)
      _ = ∑ v ∈ (cube m).biUnion Q, slack S v := (sum_biUnion hdisj).symm
      _ ≤ ∑ v ∈ V, slack S v := sum_le_sum_of_subset hsub
  have hS3 : ∑ v ∈ V, (if v ∈ S then 3 else 0) = 3 * #(V.filter (· ∈ S)) := by
    rw [sum_ite]; simp [mul_comm]
  have hT8 : ∑ v ∈ V, (if v ∈ S then 0 else 8) = 8 * #(V.filter (· ∉ S)) := by
    rw [sum_ite]; simp [mul_comm]
  have hI8 : ∑ v ∈ V, (if v ∈ I then 0 else 8) = 8 * #(V.filter (· ∉ I)) := by
    rw [sum_ite]; simp [mul_comm]
  have hVI := card_filter_add_card_filter_not (s := V) (fun v => v ∈ I)
  have hfI : V.filter (· ∈ I) = I := by
    rw [filter_mem_eq_inter, inter_eq_right.2 (inner_sub L)]
  rw [hfI] at hVI
  have hST := card_filter_add_card_filter_not (s := V) (fun v => v ∈ S)
  have hIV : #I ≤ #V := card_le_card (inner_sub L)
  rw [hS3, hT8, hI8] at hsum
  omega

end Elkies

open Finset Filter

namespace Elkies
attribute [local instance] Classical.propDecidable

set_option maxRecDepth 100000 in
lemma vec_sq (x : Fin 4 → ℤ) (j : Fin 8) : ∑ i, (x i - (x + vec j) i) ^ 2 = 1 := by
  simp only [Pi.add_apply, sub_add_cancel_left, neg_sq]
  fin_cases j <;> simp [vec, Fin.sum_univ_four]

set_option maxRecDepth 100000 in
lemma vec_inj : Function.Injective vec := by
  intro a b h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  fin_cases a <;> fin_cases b <;> simp [vec] at h0 h1 h2 h3 ⊢

lemma card_in_le (S : Set (Fin 4 → ℤ)) (x : Fin 4 → ℤ) :
    ((#(univ.filter fun j => x + vec j ∈ S) : ℕ) : ℕ∞) ≤ (nbrs S x).encard := by
  have hinj : Function.Injective fun j => x + vec j := fun a b h => vec_inj (add_left_cancel h)
  rw [← card_image_of_injective _ hinj, ← Set.encard_coe_eq_coe_finsetCard]
  apply Set.encard_le_encard
  intro y hy
  simp only [coe_image, coe_filter, Set.mem_image, Set.mem_ofPred_eq, mem_univ, true_and] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  exact ⟨hj, vec_sq x j⟩

lemma hdeg_of (S : Set (Fin 4 → ℤ)) (hS : MaxDegLE S 5) : ∀ x ∈ S, 3 ≤ tcount S x := by
  intro x hx
  have h1 := (card_in_le S x).trans (hS x hx)
  have h2 : #(univ.filter fun j => x + vec j ∈ S) ≤ 5 := by exact_mod_cast h1
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 8))) (fun j => x + vec j ∈ S)
  simp only [card_univ, Fintype.card_fin] at h3
  unfold tcount; omega

lemma upperDensity_le_m (S : Set (Fin 4 → ℤ)) (hS : MaxDegLE S 5) (m : ℕ) (hm : 1 ≤ m) :
    upperDensity S ≤ 8 / 11 - 1 / 2816 + 16 / (11 * m) := by
  have hdeg := hdeg_of S hS
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  apply upperDensity_le_of_count S (cube (4 * m)) (4 * m)
  · intro v hv i; rw [mem_cube] at hv; obtain ⟨h1, h2⟩ := hv i
    rw [abs_le]; push_cast at h2 ⊢; constructor <;> omega
  · exact ⟨0, mem_cube.2 fun i => by simp; omega⟩
  · have : (16 : ℝ) / (11 * m) ≤ 16 / 11 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have : 0 ≤ (16 : ℝ) / (11 * m) := by positivity
    linarith
  · intro x
    set S' : Set (Fin 4 → ℤ) := {v | x + v ∈ S}
    have hdeg' : ∀ v ∈ S', 3 ≤ tcount S' v := by
      intro v hv
      have e : tcount S' v = tcount S (x + v) := by
        unfold tcount; congr 1; apply filter_congr; intro j _
        simp [S', add_assoc]
      rw [e]; exact hdeg _ hv
    have hc := local_count S' hdeg' m
    have hf : (cube (4 * m)).filter (· ∈ S') = (cube (4 * m)).filter (fun v => x + v ∈ S) := rfl
    rw [hf, card_cube, card_inner] at hc
    rw [card_cube]
    have hc' : (11 : ℝ) * #((cube (4 * m)).filter (fun v => x + v ∈ S)) + (m : ℝ) ^ 4 +
        8 * ((4 * m - 2 : ℕ) : ℝ) ^ 4 ≤ 16 * ((4 * m : ℕ) : ℝ) ^ 4 := by exact_mod_cast hc
    have e2 : ((4 * m - 2 : ℕ) : ℝ) = 4 * m - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e2] at hc'
    push_cast at hc' ⊢
    have hmpos : (0 : ℝ) < m := by linarith
    have key : (8 / 11 - 1 / 2816 + 16 / (11 * (m : ℝ))) * (4 * m) ^ 4 =
        (8 / 11 - 1 / 2816) * (4 * m) ^ 4 + 16 * 256 * (m : ℝ) ^ 3 / 11 := by
      field_simp; ring
    rw [key]
    nlinarith [sq_nonneg ((m : ℝ) - 1), sq_nonneg (m : ℝ), mul_pos hmpos hmpos]

/-- **Upper bound.** `Δ₄(5) ≤ 8/11 - 1/2816`, confirming Elkies's remark that `Δ₄(5) = 8/11`
seems unlikely. -/
theorem Delta_4_5_le : Delta 4 5 ≤ 8 / 11 - 1 / 2816 := by
  have hub : ∀ S : Set (Fin 4 → ℤ), MaxDegLE S 5 → upperDensity S ≤ 8 / 11 - 1 / 2816 := by
    intro S hS
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (16 / (11 * ε))
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < m := lt_trans (by positivity) hm
      exact_mod_cast this
    have h := upperDensity_le_m S hS m hm1
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
    have : 16 / (11 * (m : ℝ)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hm
      nlinarith
    linarith
  have hne : ({d | ∃ S : Set (Fin 4 → ℤ), MaxDegLE S 5 ∧ upperDensity S = d}).Nonempty :=
    ⟨upperDensity (∅ : Set (Fin 4 → ℤ)), ∅, fun x hx => absurd hx (Set.notMem_empty x), rfl⟩
  unfold Delta
  apply csSup_le hne
  rintro d ⟨S, hS, rfl⟩
  exact hub S hS

end Elkies

open Finset Filter

namespace Elkies
attribute [local instance] Classical.propDecidable

def R7 : Finset ℤ := {2, 3, 4, 6, 7, 8, 10, 11, 13, 14, 15, 17, 18, 19}

def sig45 (x : Fin 4 → ℤ) : ℤ := x 0 + 2 * x 1 + 6 * x 2 + 8 * x 3

/-- The set `x₁ + 2x₂ + 6x₃ + 8x₄ mod 20 ∈ R`. -/
def S7 : Set (Fin 4 → ℤ) := {x | sig45 x % 20 ∈ R7}

def wt (j : Fin 8) : ℤ := ![1, -1, 2, -2, 6, -6, 8, -8] j

set_option maxRecDepth 100000 in
lemma sig45_add (x : Fin 4 → ℤ) (j : Fin 8) : sig45 (x + vec j) = sig45 x + wt j := by
  fin_cases j <;> simp [sig45, vec, wt] <;> ring

set_option maxRecDepth 100000 in
lemma nbr_vec {x y : Fin 4 → ℤ} (h : ∑ i, (x i - y i) ^ 2 = 1) : ∃ j, y = x + vec j := by
  obtain ⟨i, hi | hi⟩ := nbr_char h <;> subst hi
  · fin_cases i
    · exact ⟨0, by funext t; fin_cases t <;> simp [vec, sub_eq_add_neg]⟩
    · exact ⟨2, by funext t; fin_cases t <;> simp [vec, sub_eq_add_neg]⟩
    · exact ⟨4, by funext t; fin_cases t <;> simp [vec, sub_eq_add_neg]⟩
    · exact ⟨6, by funext t; fin_cases t <;> simp [vec, sub_eq_add_neg]⟩
  · fin_cases i
    · exact ⟨1, by funext t; fin_cases t <;> simp [vec, sub_eq_add_neg]⟩
    · exact ⟨3, by funext t; fin_cases t <;> simp [vec, sub_eq_add_neg]⟩
    · exact ⟨5, by funext t; fin_cases t <;> simp [vec, sub_eq_add_neg]⟩
    · exact ⟨7, by funext t; fin_cases t <;> simp [vec, sub_eq_add_neg]⟩

lemma res_deg : ∀ t ∈ R7, #(univ.filter fun j : Fin 8 => (t + wt j) % 20 ∈ R7) ≤ 5 := by
  decide

lemma S7_deg : MaxDegLE S7 5 := by
  intro x hx
  have hsub : nbrs S7 x ⊆ ((univ.filter fun j : Fin 8 => x + vec j ∈ S7).image
      fun j => x + vec j : Finset _) := by
    intro y hy
    obtain ⟨hyS, hy1⟩ := hy
    obtain ⟨j, rfl⟩ := nbr_vec hy1
    simp only [coe_image, coe_filter, Set.mem_image, Set.mem_ofPred_eq, mem_univ, true_and]
    exact ⟨j, hyS, rfl⟩
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  have hx' : sig45 x % 20 ∈ R7 := hx
  have e : (univ.filter fun j : Fin 8 => x + vec j ∈ S7) =
      univ.filter fun j : Fin 8 => (sig45 x % 20 + wt j) % 20 ∈ R7 := by
    apply filter_congr; intro j _
    simp only [S7, Set.mem_ofPred_eq, sig45_add, Int.emod_add_emod]
  have h5 : #(univ.filter fun j : Fin 8 => x + vec j ∈ S7) ≤ 5 := by rw [e]; exact res_deg _ hx'
  exact_mod_cast card_image_le.trans h5

lemma res_count : ∀ t : ℤ, 0 ≤ t → t < 20 →
    #(univ.filter fun n : Fin 20 => (t + n) % 20 ∈ R7) = 14 := by
  intro t h0 h1
  interval_cases t <;> decide

/-- **Lower bound.** `7/10 ≤ Δ₄(5)`. -/
theorem Delta_4_5_ge : 7 / 10 ≤ Delta 4 5 := by
  have hd : 7 / 10 ≤ upperDensity S7 := by
    let V : Finset (Fin 4 → ℤ) := univ.image fun n : Fin 20 => ![(n : ℤ), 0, 0, 0]
    have hinj : Function.Injective fun n : Fin 20 => (![(n : ℤ), 0, 0, 0] : Fin 4 → ℤ) := by
      intro a b h; have := congrFun h 0; simp at this; exact Fin.ext (by exact_mod_cast this)
    have hV : #V = 20 := by rw [card_image_of_injective _ hinj]; simp
    apply le_upperDensity_of_count S7 V 20
    · intro v hv i
      simp only [V, mem_image, mem_univ, true_and] at hv
      obtain ⟨n, rfl⟩ := hv
      have := n.isLt
      fin_cases i <;> simp
    · exact ⟨_, mem_image_of_mem _ (mem_univ (0 : Fin 20))⟩
    · norm_num
    · intro x
      rw [hV]
      have hfilt : V.filter (fun v => x + v ∈ S7) =
          (univ.filter fun n : Fin 20 => (sig45 x % 20 + n) % 20 ∈ R7).image
            fun n : Fin 20 => ![(n : ℤ), 0, 0, 0] := by
        simp only [V, filter_image]
        congr 1; apply filter_congr; intro n _
        simp only [S7, Set.mem_ofPred_eq, sig45, Pi.add_apply]
        simp [Int.emod_add_emod]
        ring_nf
      rw [hfilt, card_image_of_injective _ hinj,
        res_count _ (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))]
      norm_num
  exact hd.trans (le_csSup (bddAbove_densities 4 5) ⟨S7, S7_deg, rfl⟩)

/-- **Δ₄(5).** `7/10 ≤ Δ₄(5) ≤ 8/11 - 1/2816`; in particular `Δ₄(5) < 8/11`. -/
theorem Delta_4_5_bounds : 7 / 10 ≤ Delta 4 5 ∧ Delta 4 5 ≤ 8 / 11 - 1 / 2816 :=
  ⟨Delta_4_5_ge, Delta_4_5_le⟩

theorem Delta_4_5_lt : Delta 4 5 < 8 / 11 := by
  have := Delta_4_5_le; linarith

end Elkies

#print axioms Elkies.windowRefuted
#print axioms Elkies.exists_not_tight
#print axioms Elkies.Delta_4_5_bounds
#print axioms Elkies.Delta_4_5_lt
