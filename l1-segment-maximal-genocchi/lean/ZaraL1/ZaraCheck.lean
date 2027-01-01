import ZaraL1.Zara
open Zara Finset
/-- Zara's Genocchi values for small n, checked by the kernel. -/
theorem check_4 : (univ.filter fun v : Equiv.Perm (Fin 4) =>
    ∀ i, min i (w 4 i) ≤ v i ∧ v i ≤ max i (w 4 i)).card = 8 := by decide +kernel
theorem check_5 : (univ.filter fun v : Equiv.Perm (Fin 5) =>
    ∀ i, min i (w 5 i) ≤ v i ∧ v i ≤ max i (w 5 i)).card = 17 := by decide +kernel
#print axioms check_5
