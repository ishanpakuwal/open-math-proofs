import Terwilliger.Main

open Matrix

namespace Terw

/-- A Leonard system of diameter 2 over `ℚ` (Krawtchouk type), so the definition is not vacuous. -/
def example2 : LeonardSystem ℚ 2 where
  A := !![2, 0, 0; 0, 0, 0; 0, 0, -2]
  As := !![0, 1, 0; 2, 0, 2; 0, 1, 0]
  θ := ![2, 0, -2]
  θs := ![2, 0, -2]
  E := ![!![1, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 1, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 1]]
  Es := ![!![1/4, 1/4, 1/4; 1/2, 1/2, 1/2; 1/4, 1/4, 1/4],
    !![1/2, 0, -1/2; 0, 0, 0; -1/2, 0, 1/2],
    !![1/4, -1/4, 1/4; -1/2, 1/2, -1/2; 1/4, -1/4, 1/4]]
  θ_inj := by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h)
  θs_inj := by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h)
  E_mul := by
    intro i j; fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  Es_mul := by
    intro i j; fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  E_sum := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]
  Es_sum := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three] <;> norm_num
  E_ne := by
    intro i h; fin_cases i
    · have := congrFun (congrFun h 0) 0; simp at this
    · have := congrFun (congrFun h 1) 1; simp at this
    · have := congrFun (congrFun h 2) 2; simp at this
  Es_ne := by
    intro i h; fin_cases i
    · have := congrFun (congrFun h 0) 0; simp at this
    · have := congrFun (congrFun h 0) 0; simp at this
    · have := congrFun (congrFun h 0) 0; simp at this
  A_eq := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]
  As_eq := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three] <;> norm_num
  E_tri := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp at h <;>
      ext a b <;> fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  E_tri_ne := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp at h <;> intro e
    · have := congrFun (congrFun e 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    · have := congrFun (congrFun e 1) 0; simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    · have := congrFun (congrFun e 1) 2; simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    · have := congrFun (congrFun e 2) 1; simp [Matrix.mul_apply, Fin.sum_univ_three] at this
  Es_tri := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp at h <;>
      ext a b <;> fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  Es_tri_ne := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp at h <;> intro e
    · have := congrFun (congrFun e 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_three] at this
      norm_num at this
    · have := congrFun (congrFun e 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    · have := congrFun (congrFun e 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    · have := congrFun (congrFun e 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_three] at this
      norm_num at this

example : Algebra.adjoin ℚ (example2.Es '' Set.Iic 1 ∪ example2.E '' Set.Ici 1) = ⊤ :=
  example2.conjecture_28_9 1

end Terw

#print axioms Terw.LeonardSystem.conjecture_28_9
#print axioms Terw.example2
