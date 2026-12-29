import Mathlib

/-!
# A counterexample to Sánchez's Conjecture 6.3.2 (UNSW PhD thesis, 2014)

Conjecture 6.3.2: if (X,d) is a finite metric space with supremal p-negative type
℘ = ℘(X,d) < ∞ and ⟨A_℘⁻¹ 1, 1⟩ = 0, where A_p = (d(xᵢ,xⱼ)^p), then the vector
α = A_℘⁻¹ 1 has no zero entries.

The space: the graph metric of the 7-vertex graph with edges
04 05 14 15 24 25 34 35 45 56 (the complete tripartite graph K_{1,1,4} on 0..5, plus a
pendant vertex 6 attached to 5). Here ℘ = 1, A_1 = D is invertible, D⁻¹1 = (½,½,½,½,-1,-1,0)
sums to 0, and its last entry is 0.
-/

namespace SanchezCE

open Finset

/-- The distance matrix, as natural numbers. -/
def dN : Fin 7 → Fin 7 → ℕ :=
  ![![0, 2, 2, 2, 1, 1, 2],
    ![2, 0, 2, 2, 1, 1, 2],
    ![2, 2, 0, 2, 1, 1, 2],
    ![2, 2, 2, 0, 1, 1, 2],
    ![1, 1, 1, 1, 0, 1, 2],
    ![1, 1, 1, 1, 1, 0, 1],
    ![2, 2, 2, 2, 2, 1, 0]]


/-- `dN` is a metric. -/
theorem dN_metric :
    (∀ i j, dN i j = 0 ↔ i = j) ∧ (∀ i j, dN i j = dN j i) ∧
    (∀ i j k, dN i k ≤ dN i j + dN j k) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `dN` is the shortest-path metric of the graph whose edges are the pairs at distance 1:
distance 2 pairs have a common neighbour (and distances 0,1,2 are the only values). -/
theorem dN_graph :
    (∀ i j, dN i j ≤ 2) ∧
    (∀ i j, dN i j = 2 → ∃ k, dN i k = 1 ∧ dN k j = 1) := by
  refine ⟨?_, ?_⟩ <;> decide

/-- The real distance. -/
def d (i j : Fin 7) : ℝ := (dN i j : ℝ)

/-- `x ^ p` with the convention `0 ^ p = 0` used for negative type (also at `p = 0`). -/
noncomputable def dpow (x p : ℝ) : ℝ := if x = 0 then 0 else x ^ p

/-- p-negative type of the whole space (every finite subset is covered by allowing zeros). -/
def NegType (p : ℝ) : Prop :=
  ∀ ζ : Fin 7 → ℝ, ∑ i, ζ i = 0 → ∑ i, ∑ j, dpow (d i j) p * ζ i * ζ j ≤ 0

/-- Supremal p-negative type. -/
noncomputable def wp : ℝ := sSup {p : ℝ | 0 ≤ p ∧ NegType p}

lemma dpow_one (x : ℝ) : dpow x 1 = x := by
  unfold dpow; split_ifs with h <;> simp [h]

theorem negType_one : NegType 1 := by
  intro ζ hζ
  have h6 : ζ 6 = -(ζ 0 + ζ 1 + ζ 2 + ζ 3 + ζ 4 + ζ 5) := by
    simp [Fin.sum_univ_seven] at hζ; linarith
  simp only [dpow_one, d, dN, Fin.sum_univ_seven]
  simp
  rw [h6]
  nlinarith [sq_nonneg (ζ 0 + ζ 1/2 + ζ 2/2 + ζ 3/2 + 3*ζ 4/4 + ζ 5/2),
    sq_nonneg (ζ 1 + ζ 2/3 + ζ 3/3 + ζ 4/2 + ζ 5/3),
    sq_nonneg (ζ 2 + ζ 3/4 + 3*ζ 4/8 + ζ 5/4),
    sq_nonneg (ζ 3 + 3*ζ 4/10 + ζ 5/5), sq_nonneg (ζ 4 - ζ 5)]

/-- The witness vector, twice `D⁻¹ 1`. -/
def α : Fin 7 → ℝ := ![1, 1, 1, 1, -2, -2, 0]

theorem not_negType_of_gt {p : ℝ} (hp : 1 < p) : ¬ NegType p := by
  intro h
  have hs : ∑ i, α i = 0 := by simp [α, Fin.sum_univ_seven]; norm_num
  have := h α hs
  have h0 : p ≠ 0 := by linarith
  have h2 : (2:ℝ) ^ (1:ℝ) < 2 ^ p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp
  rw [Real.rpow_one] at h2
  simp [dpow, d, dN, α, Fin.sum_univ_seven, Real.one_rpow] at this
  nlinarith

theorem wp_eq_one : wp = 1 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨zero_le_one, negType_one⟩, ?_⟩
  rintro p ⟨-, hp⟩
  by_contra hlt
  exact not_negType_of_gt (not_le.mp hlt) hp

/-- The matrix `A_1 = D`. -/
def D : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of d

/-- The vector `D⁻¹ 1`. -/
noncomputable def v : Fin 7 → ℝ := ![1/2, 1/2, 1/2, 1/2, -1, -1, 0]

theorem D_mulVec_v : D.mulVec v = fun _ => 1 := by
  ext i; fin_cases i <;>
    simp [D, d, dN, v, Matrix.mulVec, dotProduct, Fin.sum_univ_seven] <;> norm_num

/-- An explicit inverse of `D`. -/
noncomputable def Dinv : Matrix (Fin 7) (Fin 7) ℝ :=
  !![-5/8, -1/8, -1/8, -1/8, 3/4, 1/2, 1/4;
     -1/8, -5/8, -1/8, -1/8, 3/4, 1/2, 1/4;
     -1/8, -1/8, -5/8, -1/8, 3/4, 1/2, 1/4;
     -1/8, -1/8, -1/8, -5/8, 3/4, 1/2, 1/4;
     3/4, 3/4, 3/4, 3/4, -5/2, -1, -1/2;
     1/2, 1/2, 1/2, 1/2, -1, -2, 0;
     1/4, 1/4, 1/4, 1/4, -1/2, 0, -1/2]

theorem D_mul_Dinv : D * Dinv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [D, Dinv, d, dN, Matrix.mul_apply, Fin.sum_univ_seven] <;> norm_num

theorem D_inv_eq : D⁻¹ = Dinv := Matrix.inv_eq_right_inv D_mul_Dinv

theorem det_D_ne : D.det ≠ 0 := by
  have h := congrArg Matrix.det D_mul_Dinv
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h

theorem D_inv_one : D⁻¹.mulVec (fun _ => 1) = v := by
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr det_D_ne
  rw [← D_mulVec_v, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-- **Counterexample to Conjecture 6.3.2.** For this 7-point metric space, `℘ = 1 < ∞`,
`A_℘ = D` is invertible, `⟨A_℘⁻¹ 1, 1⟩ = 0`, yet `A_℘⁻¹ 1` has a zero entry. -/
theorem sanchez_6_3_2_false :
    wp = 1 ∧ D.det ≠ 0 ∧ (∀ i j, D i j = dpow (d i j) wp) ∧
    ∑ i, (D⁻¹.mulVec (fun _ => 1)) i = 0 ∧ (D⁻¹.mulVec (fun _ => 1)) 6 = 0 := by
  refine ⟨wp_eq_one, det_D_ne, ?_, ?_, ?_⟩
  · intro i j; rw [wp_eq_one, dpow_one]; rfl
  · rw [D_inv_one]; simp [v, Fin.sum_univ_seven]; norm_num
  · rw [D_inv_one]; simp [v]

end SanchezCE
