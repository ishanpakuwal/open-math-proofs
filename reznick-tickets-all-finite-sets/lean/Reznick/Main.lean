import Reznick.Block
import Reznick.Join

/-!
# Reznick's Conjecture 1: every finite set of positive integers is a ticket

B. Reznick, "Patterns of dependence among powers of polynomials" (arXiv math/0106060,
DIMACS vol. 60, 2003). For a family `f` of pairwise non-proportional forms of the same
degree, its ticket is the set of `m ≥ 1` for which `f_1^m, ..., f_r^m` are linearly dependent.
Conjecture 1: every finite subset of `ℕ` (of positive integers) is a ticket.
-/

open Polynomial Finset

namespace Reznick

/-- `f ∈ F(r, n, d)`: `r ≥ 2` nonzero, pairwise linearly independent (non-proportional)
forms of degree `d ≥ 1` in `n ≥ 2` variables over `ℂ`. -/
def IsFamily {r n : ℕ} (f : Fin r → MvPolynomial (Fin n) ℂ) (d : ℕ) : Prop :=
  2 ≤ r ∧ 2 ≤ n ∧ 0 < d ∧ (∀ j, (f j).IsHomogeneous d) ∧ (∀ j, f j ≠ 0) ∧
    ∀ j j', j ≠ j' → LinearIndependent ℂ ![f j, f j']

/-- The ticket of a family: the `m ≥ 1` for which the `m`-th powers are linearly dependent. -/
def ticket {r n : ℕ} (f : Fin r → MvPolynomial (Fin n) ℂ) : Set ℕ :=
  {m | 0 < m ∧ ¬ LinearIndependent ℂ (fun j => f j ^ m)}

section construction

variable (A : Finset ℕ)

/-- The elements of `A` in increasing order. -/
def α (j : Fin A.card) : ℕ := A.orderEmbOfFin rfl j

/-- The common degree. -/
def D : ℕ := (∑ a ∈ A, a * a) + 1

/-- The parameter of block `i`: `a_j` for block `some j`, and `1` for the extra block `none`. -/
def blockA : Option (Fin A.card) → ℕ
  | none => 1
  | some j => α A j

/-- Member labels of block `i`. -/
def Mb : Option (Fin A.card) → Finset (Option ℕ)
  | none => ({0, D A} : Finset ℕ).image some
  | some j => Ma (α A j)

lemma mk_injective (i : Option (Fin A.card)) :
    Function.Injective (Prod.mk i : Option ℕ → Option (Fin A.card) × Option ℕ) := by
  intro x y h; simpa using h

/-- All member labels. -/
def M : Finset (Option (Fin A.card) × Option ℕ) :=
  univ.biUnion fun i => (Mb A i).map ⟨Prod.mk i, mk_injective A i⟩

/-- The one-variable polynomial of each label (truncated so that degrees stay `≤ D`). -/
noncomputable def qq : Option (Fin A.card) × Option ℕ → ℂ[X]
  | (_, some s) => if s ≤ D A then X ^ s else 0
  | (some j, none) => P (α A j)
  | (none, none) => 0

lemma mem_M {x : Option (Fin A.card) × Option ℕ} : x ∈ M A ↔ x.2 ∈ Mb A x.1 := by
  rcases x with ⟨i, o⟩
  simp [M]

lemma filter_M (i : Option (Fin A.card)) :
    (M A).filter (fun x => x.1 = i) = (Mb A i).map ⟨Prod.mk i, mk_injective A i⟩ := by
  ext ⟨i', o⟩
  simp only [mem_filter, mem_M, mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨o, h, rfl, rfl⟩
  · rintro ⟨o', h, rfl, rfl⟩; exact ⟨h, rfl⟩

lemma α_mem (j : Fin A.card) : α A j ∈ A := Finset.orderEmbOfFin_mem A rfl j

lemma sq_le_D {a : ℕ} (ha : a ∈ A) : a * a ≤ D A := by
  have := Finset.single_le_sum (f := fun a => a * a) (fun _ _ => Nat.zero_le _) ha
  simp only [D]; omega

lemma D_pos : 0 < D A := Nat.succ_pos _

variable {A}

lemma blockA_pos (hA : ∀ a ∈ A, 0 < a) (i : Option (Fin A.card)) : 0 < blockA A i := by
  rcases i with _ | j
  · exact one_pos
  · exact hA _ (α_mem A j)

lemma natDegree_qq (x) : (qq A x).natDegree ≤ D A := by
  rcases x with ⟨_ | j, _ | s⟩
  · simp [qq]
  · simp only [qq]; split_ifs with h <;> simp [h]
  · exact (natDegree_P _).trans (sq_le_D A (α_mem A j))
  · simp only [qq]; split_ifs with h <;> simp [h]

lemma qq_eq (hA : ∀ a ∈ A, 0 < a) {i : Option (Fin A.card)} {o : Option ℕ} (ho : o ∈ Mb A i) :
    qq A (i, o) = Q (blockA A i) o := by
  rcases i with _ | j <;> rcases o with _ | s
  · simp [Mb] at ho
  · simp only [Mb, mem_image, mem_insert, mem_singleton, Option.some.injEq] at ho
    obtain ⟨t, ht, rfl⟩ := ho
    have : t ≤ D A := by rcases ht with rfl | rfl <;> simp [D]
    simp [qq, Q, this]
  · rfl
  · simp only [Mb, Ma, mem_insert, mem_image, Option.some.injEq, reduceCtorEq, false_or] at ho
    obtain ⟨t, ht, rfl⟩ := ho
    have := (le_of_mem_S (hA _ (α_mem A j)) ht).trans (sq_le_D A (α_mem A j))
    simp [qq, Q, this]

lemma Q_ne_zero (a : ℕ) (ha : 0 < a) (o : Option ℕ) : Q a o ≠ 0 := by
  rcases o with _ | s
  · intro h; have := P_coeff_zero a ha; simp [Q] at h; simp [h] at this
  · exact pow_ne_zero _ X_ne_zero

/-- The relation in block `i` reduces to a one-variable relation for `Q (blockA i)`. -/
lemma block_sum (hA : ∀ a ∈ A, 0 < a) (c : Option (Fin A.card) × Option ℕ → ℂ) (m : ℕ)
    (i : Option (Fin A.card)) :
    ∑ x ∈ (M A).filter (fun x => x.1 = i), c x • qq A x ^ m =
      ∑ o ∈ Mb A i, c (i, o) • Q (blockA A i) o ^ m := by
  rw [filter_M, Finset.sum_map]
  refine Finset.sum_congr rfl fun o ho => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [qq_eq hA ho]

/-- Main computation: the `m`-th powers of the joined family are independent iff `m ∉ A`. -/
theorem linearIndepOn_iff_not_mem (hA : ∀ a ∈ A, 0 < a) (m : ℕ) (hm : 0 < m) :
    LinearIndepOn ℂ (fun x => F Prod.fst (qq A) (D A) x ^ m) (M A : Set _) ↔ m ∉ A := by
  rw [linearIndepOn_iff Prod.fst (qq A) (D A) (M A) natDegree_qq (D_pos A) m hm]
  simp_rw [block_sum hA]
  constructor
  · intro h hmA
    obtain ⟨j, hj⟩ : ∃ j, α A j = m := by
      have : m ∈ Set.range (A.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hmA
      exact this
    obtain ⟨g, hg0, hg⟩ := block_dependent (α A j) (hA _ (α_mem A j))
    classical
    let c : Option (Fin A.card) × Option ℕ → ℂ := fun x => if x.1 = some j then g x.2 else 0
    have := h c ?_ (some j, none) (by simp [mem_M, Mb, Ma])
    · exact hg0 (by simpa [c] using this)
    · intro i
      by_cases hi : i = some j
      · subst hi
        simpa [c, blockA, Mb, hj] using hg
      · apply Finset.sum_eq_zero
        intro o _
        simp [c, hi]
  · intro hmA c hc x hx
    rcases x with ⟨i, o⟩
    rw [mem_M] at hx
    rcases i with _ | j
    · have h := hc none
      simp only [Mb, blockA] at h hx
      rw [Finset.sum_image (fun _ _ _ _ e => Option.some_injective _ e)] at h
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact monomials_indep _ m hm (fun s => c (none, some s)) (by simpa [Q] using h) s hs
    · have hne : m ≠ α A j := fun e => hmA (e ▸ α_mem A j)
      exact block_independent (α A j) m (hA _ (α_mem A j)) hm hne (fun o => c (some j, o))
        (hc (some j)) o hx

/-- Members are pairwise linearly independent. -/
theorem pair (hA : ∀ a ∈ A, 0 < a) (x y : Option (Fin A.card) × Option ℕ) (hx : x ∈ M A)
    (hy : y ∈ M A) (hxy : x ≠ y) :
    LinearIndependent ℂ ![F Prod.fst (qq A) (D A) x, F Prod.fst (qq A) (D A) y] := by
  rcases x with ⟨i, o⟩
  rcases y with ⟨i', o'⟩
  rw [mem_M] at hx hy
  apply pair_linearIndependent Prod.fst (qq A) (D A) natDegree_qq (D_pos A) _ _ hxy
  · rw [qq_eq hA hx]; exact Q_ne_zero _ (blockA_pos hA i) o
  · rw [qq_eq hA hy]; exact Q_ne_zero _ (blockA_pos hA i') o'
  · intro hii s t hst
    simp only at hii
    subst hii
    rw [qq_eq hA hx, qq_eq hA hy] at hst
    exact Q_pair _ (blockA_pos hA i) o o' (fun e => hxy (by rw [e])) s t hst

end construction

/-- **Reznick's Conjecture 1.** Every finite set of positive integers is the ticket of some
family of pairwise non-proportional forms of a common degree. -/
theorem reznick_conjecture_1 (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    ∃ (r n d : ℕ) (f : Fin r → MvPolynomial (Fin n) ℂ), IsFamily f d ∧ ticket f = ↑A := by
  classical
  let σ := Option (Fin A.card) × Fin 2
  let eσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let eM : Fin (M A).card ≃ M A := (M A).equivFin.symm
  let G : Option (Fin A.card) × Option ℕ → MvPolynomial σ ℂ := F Prod.fst (qq A) (D A)
  let ρ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial (Fin (Fintype.card σ)) ℂ :=
    (MvPolynomial.rename eσ).toLinearMap
  have hρ : LinearMap.ker ρ = ⊥ :=
    LinearMap.ker_eq_bot.mpr (MvPolynomial.rename_injective _ eσ.injective)
  let f : Fin (M A).card → MvPolynomial (Fin (Fintype.card σ)) ℂ := fun j => ρ (G (eM j))
  refine ⟨(M A).card, Fintype.card σ, D A, f, ⟨?_, ?_, D_pos A, ?_, ?_, ?_⟩, ?_⟩
  · have h0 : ((none : Option (Fin A.card)), some 0) ∈ M A := by simp [mem_M, Mb]
    have h1 : ((none : Option (Fin A.card)), some (D A)) ∈ M A := by simp [mem_M, Mb]
    have hne : ((none : Option (Fin A.card)), some 0) ≠ (none, some (D A)) := by
      simp [(D_pos A).ne]
    exact Finset.one_lt_card.mpr ⟨_, h0, _, h1, hne⟩
  · simp [σ]
  · intro j
    exact (isHomogeneous_homogenize _).rename_isHomogeneous.rename_isHomogeneous
  · intro j
    have hx := (eM j).2
    rw [mem_M] at hx
    have hq : qq A (eM j : _) ≠ 0 := by
      rw [qq_eq hA hx]; exact Q_ne_zero _ (blockA_pos hA _) _
    intro h
    apply hq
    have h1 : G (eM j) = 0 := by
      apply MvPolynomial.rename_injective _ eσ.injective
      simpa [f, ρ] using h
    simp only [G, F] at h1
    have h2 := MvPolynomial.rename_injective _ (emb_injective _) (h1.trans (map_zero _).symm)
    exact (homogenize_eq_zero_iff (natDegree_qq _)).mp h2
  · intro j j' hjj
    have hne : (eM j : Option (Fin A.card) × Option ℕ) ≠ eM j' := fun e =>
      hjj (eM.injective (Subtype.ext e))
    have := (pair hA _ _ (eM j).2 (eM j').2 hne).map' ρ hρ
    convert this using 1
    ext k; fin_cases k <;> rfl
  · ext m
    simp only [ticket, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hm, hdep⟩
      by_contra hmA
      apply hdep
      have hI := (linearIndepOn_iff_not_mem hA m hm).mpr hmA
      have h2 := (LinearMap.linearIndependent_iff ρ hρ).mpr hI
      have h3 := (linearIndependent_equiv eM).mpr h2
      convert h3 using 1
      funext j
      simp [f, ρ, G, Function.comp, map_pow]
    · intro hmA
      refine ⟨hA m hmA, fun hind => ?_⟩
      apply (linearIndepOn_iff_not_mem hA m (hA m hmA)).mp _ hmA
      have h3 : LinearIndependent ℂ ((ρ ∘ fun x : (M A) => G x ^ m) ∘ eM) := by
        convert hind using 1
        funext j
        simp [f, ρ, G, Function.comp, map_pow]
      exact (LinearMap.linearIndependent_iff ρ hρ).mp ((linearIndependent_equiv eM).mp h3)

end Reznick

#print axioms Reznick.reznick_conjecture_1
