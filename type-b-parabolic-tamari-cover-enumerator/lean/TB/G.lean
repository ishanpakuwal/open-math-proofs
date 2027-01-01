import TB.F

namespace TB

/-! Kernel evaluation (`decide`, no `native_decide`) of the paper-level definitions against
the formula `C(n-t,k) C(n+t,k)` for small `n` and `t`. -/

/-- the numbers of elements of `H_α(231)` with `0, 1, …, n` cover inversions -/
def coverTable (n t : ℕ) : List ℕ :=
  (List.range (n + 1)).map (fun k => ((PaperH n t).filter (fun w => PCov n w = k)).card)

def formulaTable (n t : ℕ) : List ℕ :=
  (List.range (n + 1)).map (fun k => (n - t).choose k * (n + t).choose k)

theorem check_1_0 : coverTable 1 0 = formulaTable 1 0 := by decide +kernel
theorem check_1_1 : coverTable 1 1 = formulaTable 1 1 := by decide +kernel
theorem check_2_0 : coverTable 2 0 = formulaTable 2 0 := by decide +kernel
theorem check_2_1 : coverTable 2 1 = formulaTable 2 1 := by decide +kernel
theorem check_2_2 : coverTable 2 2 = formulaTable 2 2 := by decide +kernel
theorem check_3_0 : coverTable 3 0 = formulaTable 3 0 := by decide +kernel
theorem check_3_1 : coverTable 3 1 = formulaTable 3 1 := by decide +kernel
theorem check_3_2 : coverTable 3 2 = formulaTable 3 2 := by decide +kernel
theorem check_3_3 : coverTable 3 3 = formulaTable 3 3 := by decide +kernel

/-- the tables, as numbers -/
example : formulaTable 3 0 = [1, 9, 9, 1] ∧ formulaTable 3 1 = [1, 8, 6, 0] ∧
    formulaTable 3 2 = [1, 5, 0, 0] ∧ formulaTable 3 3 = [1, 0, 0, 0] := by decide

#print axioms check_3_3

end TB
