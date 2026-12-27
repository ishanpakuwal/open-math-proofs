import Fayers.Param

/-!
# Second moments of linear forms over a finite family with symmetric moments
-/

open Finset

namespace Fayers

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section generic

variable {α : Type*} (s : ℕ) (U : Finset α) (w : α → ℕ → ℤ) (A0 A1 A2 : ℤ)

/-- moment hypotheses on positions `r < s`. -/
structure Moments : Prop where
  m1 : ∀ r < s, ∑ u ∈ U, w u r = A1
  m0 : ∀ r < s, ∑ u ∈ U, w u r ^ 2 = A0
  m2 : ∀ r < s, ∀ r' < s, r ≠ r' → ∑ u ∈ U, w u r * w u r' = A2

variable {s U w A0 A1 A2}

lemma lin_sum (h : Moments s U w A0 A1 A2) (c : ℕ → ℤ) :
    ∑ u ∈ U, ∑ r ∈ range s, c r * w u r = A1 * ∑ r ∈ range s, c r := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun r hr => ?_)
  rw [← mul_sum, h.m1 r (mem_range.1 hr)]; ring

lemma quad_sum (h : Moments s U w A0 A1 A2) (c d : ℕ → ℤ) :
    ∑ u ∈ U, (∑ r ∈ range s, c r * w u r) * (∑ r ∈ range s, d r * w u r) =
      A0 * ∑ r ∈ range s, c r * d r +
        A2 * ((∑ r ∈ range s, c r) * (∑ r ∈ range s, d r) - ∑ r ∈ range s, c r * d r) := by
  have e : ∀ u ∈ U, (∑ r ∈ range s, c r * w u r) * (∑ r ∈ range s, d r * w u r) =
      ∑ r ∈ range s, ∑ r' ∈ range s, c r * d r' * (w u r * w u r') := by
    intro u _; rw [sum_mul_sum]; refine sum_congr rfl (fun r _ => sum_congr rfl (fun r' _ => ?_))
    ring
  rw [sum_congr rfl e, sum_comm]
  have e2 : ∀ r ∈ range s, ∑ u ∈ U, ∑ r' ∈ range s, c r * d r' * (w u r * w u r') =
      ∑ r' ∈ range s, c r * d r' * (A2 + if r = r' then A0 - A2 else 0) := by
    intro r hr; rw [sum_comm]; refine sum_congr rfl (fun r' hr' => ?_)
    rw [← mul_sum]
    by_cases hrr : r = r'
    · subst hrr; simp only [if_true]
      rw [show (∑ u ∈ U, w u r * w u r) = ∑ u ∈ U, w u r ^ 2 by
        exact sum_congr rfl (fun _ _ => by ring), h.m0 r (mem_range.1 hr)]; ring
    · simp only [hrr, if_false, add_zero]
      rw [h.m2 r (mem_range.1 hr) r' (mem_range.1 hr') hrr]
  rw [sum_congr rfl e2]
  have e3 : ∀ r ∈ range s, ∑ r' ∈ range s, c r * d r' * (A2 + if r = r' then A0 - A2 else 0)
      = A2 * (c r * ∑ r' ∈ range s, d r') + (A0 - A2) * (c r * d r) := by
    intro r hr
    rw [show (∑ r' ∈ range s, c r * d r' * (A2 + if r = r' then A0 - A2 else 0)) =
      ∑ r' ∈ range s, (A2 * (c r * d r') + if r = r' then (A0 - A2) * (c r * d r') else 0) from
      sum_congr rfl (fun r' _ => by split_ifs <;> ring)]
    rw [sum_add_distrib, sum_ite_eq, if_pos hr, ← mul_sum, ← mul_sum]
  rw [sum_congr rfl e3, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
  ring

variable {β : Type*} {V : Finset β} {z : β → ℕ → ℤ} {B0 B1 B2 : ℤ}

omit s in
lemma double_mul (f : α → ℤ) (g : β → ℤ) :
    ∑ u ∈ U, ∑ v ∈ V, 2 * f u * g v = 2 * ((∑ u ∈ U, f u) * (∑ v ∈ V, g v)) := by
  rw [sum_mul_sum, mul_sum]; refine sum_congr rfl (fun u _ => ?_)
  rw [mul_sum]; refine sum_congr rfl (fun v _ => ?_); ring

/-- the second moment of `κ + Σ α_r w_r + Σ β_r z_r` over `U × V`. -/
lemma form_sq (hU : Moments s U w A0 A1 A2) (hV : Moments s V z B0 B1 B2) (κ : ℤ)
    (a b : ℕ → ℤ) :
    ∑ p ∈ U ×ˢ V, (κ + ∑ r ∈ range s, a r * w p.1 r + ∑ r ∈ range s, b r * z p.2 r) ^ 2 =
      (U.card * V.card : ℤ) * κ ^ 2
      + 2 * κ * (V.card * (A1 * ∑ r ∈ range s, a r) + U.card * (B1 * ∑ r ∈ range s, b r))
      + V.card * (A0 * ∑ r ∈ range s, a r * a r +
          A2 * ((∑ r ∈ range s, a r) * (∑ r ∈ range s, a r) - ∑ r ∈ range s, a r * a r))
      + U.card * (B0 * ∑ r ∈ range s, b r * b r +
          B2 * ((∑ r ∈ range s, b r) * (∑ r ∈ range s, b r) - ∑ r ∈ range s, b r * b r))
      + 2 * (A1 * ∑ r ∈ range s, a r) * (B1 * ∑ r ∈ range s, b r) := by
  rw [sum_product]
  have e : ∀ u ∈ U, ∀ v ∈ V,
      (κ + ∑ r ∈ range s, a r * w u r + ∑ r ∈ range s, b r * z v r) ^ 2 =
      κ ^ 2 + 2 * κ * (∑ r ∈ range s, a r * w u r) + 2 * κ * (∑ r ∈ range s, b r * z v r)
      + (∑ r ∈ range s, a r * w u r) * (∑ r ∈ range s, a r * w u r)
      + (∑ r ∈ range s, b r * z v r) * (∑ r ∈ range s, b r * z v r)
      + 2 * (∑ r ∈ range s, a r * w u r) * (∑ r ∈ range s, b r * z v r) := by
    intros; ring
  rw [sum_congr rfl (fun u hu => sum_congr rfl (fun v hv => e u hu v hv))]
  simp only [sum_add_distrib]
  set La := fun u => ∑ r ∈ range s, a r * w u r
  set Lb := fun v => ∑ r ∈ range s, b r * z v r
  have T1 : ∑ u ∈ U, ∑ v ∈ V, κ ^ 2 = (U.card * V.card : ℤ) * κ ^ 2 := by
    simp only [sum_const, nsmul_eq_mul]; ring
  have T2 : ∑ u ∈ U, ∑ v ∈ V, 2 * κ * La u = 2 * κ * (V.card * (A1 * ∑ r ∈ range s, a r)) := by
    rw [sum_congr rfl (fun u _ => by rw [sum_const, nsmul_eq_mul])]
    rw [← mul_sum, ← mul_sum, lin_sum hU]; ring
  have T3 : ∑ u ∈ U, ∑ v ∈ V, 2 * κ * Lb v = 2 * κ * (U.card * (B1 * ∑ r ∈ range s, b r)) := by
    rw [sum_const, nsmul_eq_mul, ← mul_sum, lin_sum hV]; ring
  have T4 : ∑ u ∈ U, ∑ v ∈ V, La u * La u = V.card * (A0 * ∑ r ∈ range s, a r * a r +
          A2 * ((∑ r ∈ range s, a r) * (∑ r ∈ range s, a r) - ∑ r ∈ range s, a r * a r)) := by
    rw [sum_congr rfl (fun u _ => by rw [sum_const, nsmul_eq_mul])]
    rw [← mul_sum, quad_sum hU]
  have T5 : ∑ u ∈ U, ∑ v ∈ V, Lb v * Lb v = U.card * (B0 * ∑ r ∈ range s, b r * b r +
          B2 * ((∑ r ∈ range s, b r) * (∑ r ∈ range s, b r) - ∑ r ∈ range s, b r * b r)) := by
    rw [sum_const, nsmul_eq_mul, quad_sum hV]
  have T6 : ∑ u ∈ U, ∑ v ∈ V, 2 * La u * Lb v =
      2 * (A1 * ∑ r ∈ range s, a r) * (B1 * ∑ r ∈ range s, b r) := by
    rw [double_mul La Lb]
    simp only [La, Lb]; rw [lin_sum hU, lin_sum hV]; ring
  rw [T1, T2, T3, T4, T5, T6]; ring

end generic

end Fayers
