import Exel.Defs
open Matrix Complex
namespace Exel
lemma s3p2 : s3 ^ 2 = 3 := s3_sq
lemma s3p3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, s3_sq]
lemma s3p4 : s3 ^ 4 = 9 := by rw [show s3^4 = (s3^2)^2 by ring, s3_sq]; norm_num
lemma s3p5 : s3 ^ 5 = 9 * s3 := by rw [pow_succ, s3p4]
lemma s3p6 : s3 ^ 6 = 27 := by rw [show s3^6 = (s3^2)^3 by ring, s3_sq]; norm_num

noncomputable def u00 (r : ℝ) : ℂ := (cc r : ℂ) * star (pp r)
noncomputable def u03 (r : ℝ) : ℂ := -(ss r : ℂ)
noncomputable def u11 (r : ℝ) : ℂ := ω * pp r
noncomputable def u22 : ℂ := ω ^ 2
noncomputable def u30 (r : ℝ) : ℂ := (ss r : ℂ) * star (pp r)
noncomputable def u33 (r : ℝ) : ℂ := (cc r : ℂ)
noncomputable def v10 (r : ℝ) : ℂ := (C2 r : ℂ)
noncomputable def v13 (r : ℝ) : ℂ := I * (S2 r : ℂ)

lemma UV_eq (r : ℝ) : U r * V r =
    !![u03 r * v13 r, 0, u00 r, u03 r * v10 r;
       u11 r * v10 r, 0, 0, u11 r * v13 r;
       0, u22, 0, 0;
       u33 r * v13 r, 0, u30 r, u33 r * v10 r] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U, V, Matrix.mul_apply, Fin.sum_univ_four, u00, u03, u11, u22, u30, u33, v10, v13]

lemma VU_eq (r : ℝ) : V r * U r =
    !![0, 0, u22, 0;
       u00 r * v10 r + u30 r * v13 r, 0, 0, u03 r * v10 r + u33 r * v13 r;
       0, u11 r, 0, 0;
       u00 r * v13 r + u30 r * v10 r, 0, 0, u03 r * v13 r + u33 r * v10 r] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U, V, Matrix.mul_apply, Fin.sum_univ_four, u00, u03, u11, u22, u30, u33, v10, v13]
  all_goals ring

lemma s3p7 : s3 ^ 7 = 27 * s3 := by rw [pow_succ, s3p6]
lemma s3p8 : s3 ^ 8 = 81 := by rw [show s3^8 = (s3^2)^4 by ring, s3_sq]; norm_num

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
lemma X_eq (r : ℝ) (i j : Fin 4) : X r i j = dd r i * dd r j * Qm r i j := by
  have h1 : (1:ℝ) + r^2 ≠ 0 := by positivity
  have h2 : (1:ℝ) + r^4 ≠ 0 := by positivity
  have h1' : r^2 + 1 ≠ 0 := by positivity
  have h2' : r^4 + 1 ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
  · simp only [X, UV_eq, VU_eq, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four,
      conjTranspose_apply, Matrix.one_apply]
    simp only [Qm, dd, u00, u03, u11, u22, u30, u33, v10, v13, ω, pp]
    simp [Complex.ext_iff, Complex.mul_re, Complex.mul_im, pow_two]
    all_goals (try constructor)
    all_goals
      simp only [q00, q01re, q01im, q03re, q03im, q11, q13re, q13im, q22, q33,
        cc, ss, C2, S2, pr, pim]
      field_simp
      ring_nf
      try simp only [s3p2, s3p3, s3p4, s3p5, s3p6, s3p7, s3p8]
      try ring_nf
end Exel
