import Mathlib

namespace CU
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

/-- Forbidden factors of length 3: class S1 (`S = true`): {010, 212} = {aba, cbc};
class S2 (`S = false`): {010, 020} = {aba, aca}. -/
def Forb3 (S : Bool) (x y z : Fin 3) : Bool :=
  if S then (x = 0 ∧ y = 1 ∧ z = 0) ∨ (x = 2 ∧ y = 1 ∧ z = 2)
  else (x = 0 ∧ y = 1 ∧ z = 0) ∨ (x = 0 ∧ y = 2 ∧ z = 0)

/-- Words that occur in every infinite square-free word of the class
(checked by exhaustive search in `CU.Search`). -/
def MustOcc (S : Bool) : List (Fin 3) → Bool
  | [x, y, z] => x ≠ y ∧ y ≠ z ∧ !Forb3 S x y z
  | [x, y, z, u] => !S ∧ ((x = 0 ∧ y = 1 ∧ z = 2 ∧ u = 0) ∨ (x = 0 ∧ y = 2 ∧ z = 1 ∧ u = 0))
  | _ => false

theorem case12 : ∀ (S : Bool) (x0 x1 x2 x3 x4 x5 : Fin 3), x0 ≠ x1 → x3 ≠ x4 → x4 ≠ x5 →
    x0 ≠ x2 → x1 ≠ x2 → x3 ≠ x2 → x4 ≠ x2 → x5 ≠ x2 →
    (x4 = x0 ∧ x1 = x5) ∨ MustOcc S [x2, x1, x2] ∨ MustOcc S [x2, x3, x2] ∨
      MustOcc S [x2, x3, x4, x2] := by decide

theorem case21 : ∀ (S : Bool) (x0 x1 x2 x3 x4 x5 : Fin 3), x0 ≠ x1 → x1 ≠ x2 → x4 ≠ x5 →
    x0 ≠ x3 → x1 ≠ x3 → x2 ≠ x3 → x4 ≠ x3 → x5 ≠ x3 →
    (x4 = x0 ∧ x1 = x5) ∨ MustOcc S [x3, x2, x3] ∨ MustOcc S [x3, x1, x2, x3] ∨
      MustOcc S [x3, x4, x3] := by decide

theorem case22 : ∀ (x0 x1 x2 x3 x4 x5 x6 y : Fin 3), x0 ≠ x1 → x1 ≠ x2 → x4 ≠ x5 → x5 ≠ x6 → x6 ≠ y →
    ¬ (x4 = x6 ∧ x5 = y) → ¬ (x0 = x4 ∧ x1 = x5 ∧ x2 = x6 ∧ x3 = y) →
    x0 ≠ x3 → x1 ≠ x3 → x2 ≠ x3 → x4 ≠ x3 → x5 ≠ x3 → x6 ≠ x3 →
    x5 = x0 ∧ x1 = x6 := by decide

end CU
