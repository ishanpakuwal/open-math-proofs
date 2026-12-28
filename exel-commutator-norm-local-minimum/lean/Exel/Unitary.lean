import Exel.Entries
open Matrix Complex
namespace Exel

set_option maxHeartbeats 4000000 in
lemma U_unitary (r : ℝ) : U r ∈ unitary (Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : (1:ℝ) + r^2 ≠ 0 := by positivity
  have h2 : (1:ℝ) + r^4 ≠ 0 := by positivity
  rw [Unitary.mem_iff]
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [U, Matrix.mul_apply, Fin.sum_univ_four, ω, pp, Complex.ext_iff, pow_two, and_self]
      all_goals (try constructor)
      all_goals
        try simp only [cc, ss, pr, pim]
        field_simp
        ring_nf
        try simp only [s3p2, s3p3, s3p4]
        try ring_nf

set_option maxHeartbeats 4000000 in
lemma V_unitary (r : ℝ) : V r ∈ unitary (Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : (1:ℝ) + r^2 ≠ 0 := by positivity
  rw [Unitary.mem_iff]
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [V, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff, pow_two, and_self]
      all_goals (try constructor)
      all_goals
        try simp only [C2, S2, cc, ss]
        field_simp
        ring_nf
end Exel
