import Mathlib
import Cs2.Main

open Matrix Filter Topology

namespace CascTame

/-- The linearised system has a solution, defined for all times, from every starting point. -/
theorem lin_exists (y0 : Fin 11 → ℝ) :
    ∃ y : ℝ → Fin 11 → ℝ, y 0 = y0 ∧ ∀ t, HasDerivAt y (J *ᵥ y t) t := by
  refine ⟨fun t => (NormedSpace.exp (t • clm J)) y0, by simp, fun t => ?_⟩
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (clm J) t).clm_apply (hasDerivAt_const t y0)
  simpa [clm_apply] using h

/-- **Linear instability, with existence.** Some solution of the linearised system, starting in the
stoichiometric subspace, exists for all times and does not tend to `0`. -/
theorem motif_j_linear_solution_not_tendsto :
    ∃ (w : Fin 12 → ℝ) (y : ℝ → Fin 11 → ℝ), y 0 = N *ᵥ w ∧
      (∀ t, HasDerivAt y (J *ᵥ y t) t) ∧ ¬ Tendsto y atTop (𝓝 0) := by
  obtain ⟨-, -, -, -, w, hw⟩ := motif_j_unstable
  obtain ⟨y, h0, hy⟩ := lin_exists (N *ᵥ w)
  exact ⟨w, y, h0, hy, hw y h0 hy⟩

end CascTame

#print axioms CascTame.motif_j_linear_solution_not_tendsto
#print axioms CascTame.motif_j_unstable
