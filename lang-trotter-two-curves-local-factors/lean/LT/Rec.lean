import LT.Sums

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def lam (p : ℕ) : ℚ := 1 + 1 / p

noncomputable def Esum (p k : ℕ) : ℚ := ∑ n ∈ range (p ^ k), eps p k n

noncomputable def Csum (p k δ : ℕ) : ℚ :=
  ∑ n ∈ range (p ^ k), eps p k n * eps p k (sb (p ^ k) n δ)

lemma pQ : (p : ℚ) ≠ 0 := by have := (pos (p := p)); positivity

lemma snz (f : ZMod p → ℚ) :
    ∑ x : ZMod p, (if x ≠ 0 then f x else 0) = ∑ x, f x - f 0 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [ne_eq, not_true_eq_false, if_false, add_zero]
  rw [← Finset.sum_erase_add (Finset.univ) f (Finset.mem_univ (0 : ZMod p))]
  simp only [add_sub_cancel_right]
  apply Finset.sum_congr rfl; intro x hx
  rw [if_pos (Finset.ne_of_mem_erase hx)]

lemma sum_const_ne (c : ℚ) : ∑ x : ZMod p, (if x ≠ 0 then c else 0) = (p - 1) * c := by
  rw [snz]; simp [Finset.card_univ, ZMod.card]; ring

variable (hp2 : p ≠ 2)
include hp2

lemma E0_eq {x : ZMod p} (hx : x ≠ 0) : E0 x = (1 - chi x) / p := by
  have := e0_eq hp2 (r := x.val) (by simpa using hx)
  rw [e0_cast] at this; simpa using this

lemma ZS1 : ∑ x : ZMod p, (if x ≠ 0 then E0 x else 0) = (p - 1) / p := by
  have h : ∀ x : ZMod p, (if x ≠ 0 then E0 x else 0) =
      (if x ≠ 0 then (1 - chi x) / p else 0) := by
    intro x; by_cases hx : x = 0
    · simp [hx]
    · simp [hx, E0_eq hp2 hx]
  simp_rw [h]; rw [snz]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, chi_sum hp2]
  simp [Finset.card_univ, ZMod.card, chi_zero]
  rw [sub_div, div_self pQ, one_div]

lemma ZS2 : ∑ x : ZMod p, (if x ≠ 0 then E0 x * E0 x else 0) = 2 * (p - 1) / p ^ 2 := by
  have h : ∀ x : ZMod p, (if x ≠ 0 then E0 x * E0 x else 0) =
      (if x ≠ 0 then (2 - 2 * chi x) / p ^ 2 else 0) := by
    intro x; by_cases hx : x = 0
    · simp [hx]
    · rw [if_pos hx, if_pos hx, E0_eq hp2 hx]
      have := chi_sq hx
      have e : (1 - chi x) / p * ((1 - chi x) / p) = (1 - 2 * chi x + chi x * chi x) / p ^ 2 := by
        ring
      rw [e, this]; ring
  simp_rw [h]; rw [snz]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, chi_sum hp2]
  simp [Finset.card_univ, ZMod.card, chi_zero]
  field_simp [pQ]

lemma chi_shift (w : ZMod p) : ∑ x : ZMod p, chi (x - w) = 0 := by
  rw [← chi_sum hp2]
  exact Fintype.sum_equiv (Equiv.subRight w) _ _ (fun x => rfl)

lemma ZJ {w : ZMod p} (hw : w ≠ 0) :
    ∑ x : ZMod p, (if x ≠ 0 ∧ x - w ≠ 0 then E0 x * E0 (x - w) else 0) =
      (p - 3 + chi w + chi (-w)) / p ^ 2 := by
  set H : ZMod p → ℚ := fun x => (1 - chi x - chi (x - w) + chi (x * (x - w))) / p ^ 2
  have h : ∀ x : ZMod p, (if x ≠ 0 ∧ x - w ≠ 0 then E0 x * E0 (x - w) else 0) =
      (if x ≠ 0 ∧ x - w ≠ 0 then H x else 0) := by
    intro x
    by_cases hx : x ≠ 0 ∧ x - w ≠ 0
    · rw [if_pos hx, if_pos hx, E0_eq hp2 hx.1, E0_eq hp2 hx.2]
      simp only [H, chi_mul]; field_simp [pQ]; ring
    · rw [if_neg hx, if_neg hx]
  simp_rw [h]
  have hall : ∑ x : ZMod p, H x = (p - 1) / p ^ 2 := by
    simp only [H, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      chi_sum hp2, chi_shift hp2, jacobi hp2 hw]
    simp [Finset.card_univ, ZMod.card]; ring
  have hsplit : ∑ x : ZMod p, H x = ∑ x : ZMod p, (if x ≠ 0 ∧ x - w ≠ 0 then H x else 0) +
      (H 0 + H w) := by
    have h1 : ∑ x : ZMod p, H x = ∑ x : ZMod p, (if x ≠ 0 ∧ x - w ≠ 0 then H x else 0) +
        ∑ x : ZMod p, (if ¬ (x ≠ 0 ∧ x - w ≠ 0) then H x else 0) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _
      by_cases hx : x ≠ 0 ∧ x - w ≠ 0 <;> simp [hx]
    rw [h1]; congr 1
    rw [← Finset.sum_filter]
    have : Finset.univ.filter (fun x : ZMod p => ¬ (x ≠ 0 ∧ x - w ≠ 0)) = {0, w} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, ne_eq, not_and, not_not, sub_eq_zero]
      tauto
    rw [this, Finset.sum_pair (Ne.symm hw)]
  have h0 : H 0 = (1 - chi (-w)) / p ^ 2 := by simp [H, chi_zero]
  have hw' : H w = (1 - chi w) / p ^ 2 := by simp [H, chi_zero]
  rw [h0, hw', hall] at hsplit
  linear_combination -hsplit

end LT
