import Reznick.Main
import Reznick.Shift

/-! Two variables suffice: every finite set of positive integers is the ticket of a family
of binary forms. Blocks are shifted by well separated powers of `t` instead of being put
in disjoint variables. -/

open Polynomial Finset

namespace Reznick

variable {A : Finset ℕ}

/-- Shift index of block `i`: `0` for the extra block, `j + 1` for block `some j`. -/
def νA : Option (Fin A.card) → ℕ
  | none => 0
  | some j => j + 1

lemma νA_injective : Function.Injective (νA (A := A)) := by
  intro x y h
  rcases x with _ | x <;> rcases y with _ | y <;> simp [νA] at h ⊢
  exact Fin.ext h

lemma νA_le (i : Option (Fin A.card)) : νA i ≤ A.card := by
  rcases i with _ | j
  · exact Nat.zero_le _
  · exact j.2

variable (A) in
/-- Common degree of the binary forms. -/
def D2 : ℕ := (D A + 1) * A.card + D A

lemma natDegree_G (x : Option (Fin A.card) × Option ℕ) :
    (G Prod.fst νA (qq A) (D A) x).natDegree ≤ D2 A := by
  rw [G]
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_X_pow]
  have h1 := natDegree_qq x
  have h2 : (D A + 1) * νA x.1 ≤ (D A + 1) * A.card := Nat.mul_le_mul_left _ (νA_le _)
  simp only [D2]; omega

theorem linearIndepOn_iff_not_mem2 (hA : ∀ a ∈ A, 0 < a) (m : ℕ) (hm : 0 < m) :
    LinearIndepOn ℂ (fun x => H Prod.fst νA (qq A) (D A) (D2 A) x ^ m) (M A : Set _) ↔
      m ∉ A := by
  rw [linearIndepOn_iff2 Prod.fst νA (qq A) (D A) (D2 A) νA_injective (M A) natDegree_qq
    natDegree_G m hm, ← linearIndepOn_iff Prod.fst (qq A) (D A) (M A) natDegree_qq (D_pos A) m hm]
  exact linearIndepOn_iff_not_mem hA m hm

theorem pair2 (hA : ∀ a ∈ A, 0 < a) (x y : Option (Fin A.card) × Option ℕ) (hx : x ∈ M A)
    (hy : y ∈ M A) (hxy : x ≠ y) :
    LinearIndependent ℂ ![H Prod.fst νA (qq A) (D A) (D2 A) x,
      H Prod.fst νA (qq A) (D A) (D2 A) y] := by
  rcases x with ⟨i, o⟩
  rcases y with ⟨i', o'⟩
  rw [mem_M] at hx hy
  apply pair_linearIndependent2 Prod.fst νA (qq A) (D A) (D2 A) νA_injective natDegree_qq
    natDegree_G _ _ hxy
  · rw [qq_eq hA hx]; exact Q_ne_zero _ (blockA_pos hA i) o
  · rw [qq_eq hA hy]; exact Q_ne_zero _ (blockA_pos hA i') o'
  · intro hii s t hst
    simp only at hii
    subst hii
    rw [qq_eq hA hx, qq_eq hA hy] at hst
    exact Q_pair _ (blockA_pos hA i) o o' (fun e => hxy (by rw [e])) s t hst

/-- **Reznick's Conjecture 1, with two variables.** Every finite set of positive integers is
the ticket of a family of pairwise non-proportional binary forms of a common degree. -/
theorem reznick_conjecture_1_binary (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    ∃ (r d : ℕ) (f : Fin r → MvPolynomial (Fin 2) ℂ), IsFamily f d ∧ ticket f = ↑A := by
  classical
  let eM : Fin (M A).card ≃ M A := (M A).equivFin.symm
  let f : Fin (M A).card → MvPolynomial (Fin 2) ℂ :=
    fun j => H Prod.fst νA (qq A) (D A) (D2 A) (eM j)
  refine ⟨(M A).card, D2 A, f, ⟨?_, le_refl 2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h0 : ((none : Option (Fin A.card)), some 0) ∈ M A := by simp [mem_M, Mb]
    have h1 : ((none : Option (Fin A.card)), some (D A)) ∈ M A := by simp [mem_M, Mb]
    have hne : ((none : Option (Fin A.card)), some 0) ≠ (none, some (D A)) := by
      simp [(D_pos A).ne]
    exact Finset.one_lt_card.mpr ⟨_, h0, _, h1, hne⟩
  · have := D_pos A; simp only [D2]; omega
  · intro j; exact isHomogeneous_homogenize _
  · intro j
    have hx := (eM j).2
    rw [mem_M] at hx
    have hq : qq A (eM j : _) ≠ 0 := by
      rw [qq_eq hA hx]; exact Q_ne_zero _ (blockA_pos hA _) _
    intro h
    apply hq
    have h2 := (homogenize_eq_zero_iff (natDegree_G _)).mp h
    rw [G] at h2
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ X_ne_zero)
  · intro j j' hjj
    have hne : (eM j : Option (Fin A.card) × Option ℕ) ≠ eM j' := fun e =>
      hjj (eM.injective (Subtype.ext e))
    exact pair2 hA _ _ (eM j).2 (eM j').2 hne
  · ext m
    simp only [ticket, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hm, hdep⟩
      by_contra hmA
      apply hdep
      have hI := (linearIndepOn_iff_not_mem2 hA m hm).mpr hmA
      have h3 := (linearIndependent_equiv eM).mpr hI
      convert h3 using 1
      funext j
      rfl
    · intro hmA
      refine ⟨hA m hmA, fun hind => ?_⟩
      apply (linearIndepOn_iff_not_mem2 hA m (hA m hmA)).mp _ hmA
      have h3 : LinearIndependent ℂ
          ((fun x : (M A) => H Prod.fst νA (qq A) (D A) (D2 A) x ^ m) ∘ eM) := by
        convert hind using 1
        funext j
        rfl
      exact (linearIndependent_equiv eM).mp h3

end Reznick

#print axioms Reznick.reznick_conjecture_1_binary
