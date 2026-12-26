import Mathlib
open Matrix

/-! Level matrices (entry |level(u) - level(v)|) of two rooted trees.
Tree A: root, 4 children, one grandchild (level profile 1,4,1).
Tree B: profile 1,1,6,1,1 (a root, one child, six grandchildren, one of which has a
child, which has a child).  Vertices are listed by level. -/

def lvA : Fin 6 → ℝ := ![0,1,1,1,1,2]
def LA : Matrix (Fin 6) (Fin 6) ℝ := fun i j => |lvA i - lvA j|
def lvB : Fin 10 → ℝ := ![0,1,2,2,2,2,2,2,3,4]
def LB : Matrix (Fin 10) (Fin 10) ℝ := fun i j => |lvB i - lvB j|
def tbl2 : Fin 10 → Fin 10 → ℝ :=
  ![![50,30,12,12,12,12,12,12,18,30], ![30,20,10,10,10,10,10,10,12,18],
     ![12,10,10,10,10,10,10,10,10,12], ![12,10,10,10,10,10,10,10,10,12],
     ![12,10,10,10,10,10,10,10,10,12], ![12,10,10,10,10,10,10,10,10,12],
     ![12,10,10,10,10,10,10,10,10,12], ![12,10,10,10,10,10,10,10,10,12],
     ![18,12,10,10,10,10,10,10,20,30], ![30,18,12,12,12,12,12,12,30,50]]
def L2B : Matrix (Fin 10) (Fin 10) ℝ := fun i j => tbl2 i j

set_option maxHeartbeats 8000000

/-- x(x-4)(x+2) annihilates LA. -/
theorem annA : LA * LA * LA - (2:ℝ) • (LA * LA) - (8:ℝ) • LA = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LA, lvA, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_succ] <;> norm_num

theorem sqB : LB * LB = L2B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LB, lvB, L2B, tbl2, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- x(x-12)(x^2+6x+4) = x^4 - 6x^3 - 68x^2 - 48x annihilates LB. -/
theorem annB : L2B * L2B - (6:ℝ) • (L2B * LB) - (68:ℝ) • L2B - (48:ℝ) • LB = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LB, lvB, L2B, tbl2, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_succ] <;> norm_num

lemma mv_eig {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (μ : ℝ) (h : L *ᵥ v = μ • v) :
    (L * L) *ᵥ v = μ^2 • v := by
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul]; ring_nf

theorem eigA (μ : ℝ) (v : Fin 6 → ℝ) (hv : v ≠ 0) (h : LA *ᵥ v = μ • v) :
    μ = 0 ∨ μ = 4 ∨ μ = -2 := by
  have h2 := mv_eig LA v μ h
  have h3 : (LA * LA * LA) *ᵥ v = μ^3 • v := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h2, smul_smul]; ring_nf
  have key : (LA * LA * LA - (2:ℝ) • (LA * LA) - (8:ℝ) • LA) *ᵥ v = (μ^3 - 2*μ^2 - 8*μ) • v := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, h3, h2, h, sub_smul, smul_smul]
  rw [annA, Matrix.zero_mulVec] at key
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by by_contra hc; push Not at hc; exact hv (funext hc)
  have := congrFun key j; simp at this
  rcases this with h0 | h0
  · have : μ * (μ - 4) * (μ + 2) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h4 | h4
      · left; exact h4
      · right; left; linarith
    · right; right; linarith
  · exact absurd h0 hj

theorem eigB (μ : ℝ) (v : Fin 10 → ℝ) (hv : v ≠ 0) (h : LB *ᵥ v = μ • v) :
    μ * (μ - 12) * (μ^2 + 6*μ + 4) = 0 := by
  have h2 := mv_eig LB v μ h
  rw [sqB] at h2
  have h3 : (L2B * LB) *ᵥ v = μ^3 • v := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h2, smul_smul]; ring_nf
  have h4 : (L2B * L2B) *ᵥ v = μ^4 • v := by
    rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h2, smul_smul]; ring_nf
  have key : (L2B * L2B - (6:ℝ) • (L2B * LB) - (68:ℝ) • L2B - (48:ℝ) • LB) *ᵥ v
      = (μ^4 - 6*μ^3 - 68*μ^2 - 48*μ) • v := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, h4, h3, h2, h, sub_smul, smul_smul]
  rw [annB, Matrix.zero_mulVec] at key
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by by_contra hc; push Not at hc; exact hv (funext hc)
  have := congrFun key j; simp at this
  rcases this with h0 | h0
  · linear_combination h0
  · exact absurd h0 hj

/-- Each listed value really is an eigenvalue (explicit eigenvectors). -/
theorem A_has : (LA *ᵥ ![1,1/2,1/2,1/2,1/2,1] = (4:ℝ) • ![1,1/2,1/2,1/2,1/2,1]) ∧
    (LA *ᵥ ![-1,0,0,0,0,1] = (-2:ℝ) • ![-1,0,0,0,0,1]) ∧
    (LA *ᵥ ![-2,1,1,1,1,0] = (-2:ℝ) • ![-2,1,1,1,1,0]) ∧
    (LA *ᵥ ![0,-1,1,0,0,0] = (0:ℝ) • ![0,-1,1,0,0,0]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [LA, lvA, mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

theorem B_has12 : LB *ᵥ ![9,6,4,4,4,4,4,4,6,9] = (12:ℝ) • ![9,6,4,4,4,4,4,4,6,9] := by
  ext i; fin_cases i <;> simp [LB, lvB, mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

theorem B_has0 : LB *ᵥ ![0,0,-1,1,0,0,0,0,0,0] = (0:ℝ) • ![0,0,-1,1,0,0,0,0,0,0] := by
  ext i; fin_cases i <;> simp [LB, lvB, mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

theorem B_hasq (s : ℝ) (hs : s^2 = 5) :
    let v : Fin 10 → ℝ := ![-8, 6+4*s, 1-s, 1-s, 1-s, 1-s, 1-s, 1-s, 2, 0]
    LB *ᵥ v = (-3 + s) • v := by
  intro v
  ext i; fin_cases i <;> simp [v, LB, lvB, mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num <;>
    (first | linear_combination (0:ℝ) * hs | linear_combination (1:ℝ) * hs | linear_combination (-1:ℝ) * hs | linear_combination (4:ℝ) * hs | linear_combination (-4:ℝ) * hs | linear_combination (2:ℝ) * hs | linear_combination (-2:ℝ) * hs | linear_combination (6:ℝ) * hs | linear_combination (-6:ℝ) * hs | linear_combination (8:ℝ) * hs | linear_combination (-8:ℝ) * hs | linear_combination (3:ℝ) * hs | linear_combination (-3:ℝ) * hs | linear_combination (12:ℝ) * hs | linear_combination (-12:ℝ) * hs)

#print axioms annA
#print axioms annB
#print axioms eigA
#print axioms eigB
#print axioms A_has
#print axioms B_has12
#print axioms B_has0
#print axioms B_hasq
