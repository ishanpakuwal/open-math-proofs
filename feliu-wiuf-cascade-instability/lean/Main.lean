import Mathlib
import Cs.Lyap
import Cs.Data

open Matrix Filter Topology

set_option linter.unusedSimpArgs false

namespace CascData

/-- the continuous linear map of a matrix -/
noncomputable def clm {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : (Fin q → ℝ) →L[ℝ] (Fin p → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)

lemma clm_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) : clm A v = A *ᵥ v := rfl

lemma r0 : HasFDerivAt (fun x => rate x 0) ((ContinuousLinearMap.proj (0 : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x 0) = (fun y : Fin 11 → ℝ => ((1:ℝ)/1000000000) * (y 3 * y 0)) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv (((hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 11) c).mul (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 11) c)).const_mul ((1:ℝ)/1000000000)) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma r1 : HasFDerivAt (fun x => rate x 1) ((ContinuousLinearMap.proj (1 : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x 1) = (fun y : Fin 11 → ℝ => ((1:ℝ)/1000000) * y 5) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_apply (𝕜 := ℝ) (5 : Fin 11) c).const_mul ((1:ℝ)/1000000)) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma r2 : HasFDerivAt (fun x => rate x 2) ((ContinuousLinearMap.proj (2 : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x 2) = (fun y : Fin 11 → ℝ => ((1:ℝ)/1000) * y 5) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_apply (𝕜 := ℝ) (5 : Fin 11) c).const_mul ((1:ℝ)/1000)) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma r3 : HasFDerivAt (fun x => rate x 3) ((ContinuousLinearMap.proj (3 : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x 3) = (fun y : Fin 11 → ℝ => (1:ℝ) * (y 4 * y 7)) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv (((hasFDerivAt_apply (𝕜 := ℝ) (4 : Fin 11) c).mul (hasFDerivAt_apply (𝕜 := ℝ) (7 : Fin 11) c)).const_mul (1:ℝ)) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma r4 : HasFDerivAt (fun x => rate x 4) ((ContinuousLinearMap.proj (4 : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x 4) = (fun y : Fin 11 → ℝ => ((1:ℝ)/10) * y 6) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_apply (𝕜 := ℝ) (6 : Fin 11) c).const_mul ((1:ℝ)/10)) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma r5 : HasFDerivAt (fun x => rate x 5) ((ContinuousLinearMap.proj (5 : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x 5) = (fun y : Fin 11 → ℝ => (1:ℝ) * y 6) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_apply (𝕜 := ℝ) (6 : Fin 11) c).const_mul (1:ℝ)) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma r6 : HasFDerivAt (fun x => rate x 6) ((ContinuousLinearMap.proj (6 : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x 6) = (fun y : Fin 11 → ℝ => ((1:ℝ)/1000000) * (y 7 * y 1)) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv (((hasFDerivAt_apply (𝕜 := ℝ) (7 : Fin 11) c).mul (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 11) c)).const_mul ((1:ℝ)/1000000)) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma r7 : HasFDerivAt (fun x => rate x 7) ((ContinuousLinearMap.proj (7 : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x 7) = (fun y : Fin 11 → ℝ => ((1:ℝ)/1000000) * y 9) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_apply (𝕜 := ℝ) (9 : Fin 11) c).const_mul ((1:ℝ)/1000000)) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma r8 : HasFDerivAt (fun x => rate x 8) ((ContinuousLinearMap.proj (8 : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x 8) = (fun y : Fin 11 → ℝ => ((1:ℝ)/1000) * y 9) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_apply (𝕜 := ℝ) (9 : Fin 11) c).const_mul ((1:ℝ)/1000)) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma r9 : HasFDerivAt (fun x => rate x 9) ((ContinuousLinearMap.proj (9 : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x 9) = (fun y : Fin 11 → ℝ => (1:ℝ) * (y 8 * y 2)) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv (((hasFDerivAt_apply (𝕜 := ℝ) (8 : Fin 11) c).mul (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 11) c)).const_mul (1:ℝ)) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma r10 : HasFDerivAt (fun x => rate x 10) ((ContinuousLinearMap.proj (10 : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x 10) = (fun y : Fin 11 → ℝ => ((1:ℝ)/1000000) * y 10) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_apply (𝕜 := ℝ) (10 : Fin 11) c).const_mul ((1:ℝ)/1000000)) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma r11 : HasFDerivAt (fun x => rate x 11) ((ContinuousLinearMap.proj (11 : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x 11) = (fun y : Fin 11 → ℝ => ((1:ℝ)/1000000) * y 10) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_apply (𝕜 := ℝ) (10 : Fin 11) c).const_mul ((1:ℝ)/1000000)) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma rate_deriv : HasFDerivAt rate (clm Dr) c := by
  rw [hasFDerivAt_pi']
  intro k
  fin_cases k
  exacts [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11]

set_option maxHeartbeats 4000000 in
lemma WN : W * N = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [W, N, Matrix.mul_apply, Fin.sum_univ_succ]

lemma cons_law (x : Fin 11 → ℝ) : W *ᵥ f x = 0 := by
  simp [f, mulVec_mulVec, WN]

set_option maxHeartbeats 4000000 in
lemma hJ : N * Dr = J := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [J, N, Dr, Matrix.mul_apply, Fin.sum_univ_succ]

lemma f_deriv : HasFDerivAt f (clm J) c := by
  have h := (clm N).hasFDerivAt.comp c rate_deriv
  refine HasFDerivAt.congr_fderiv h ?_
  ext1 v
  simp [clm_apply, mulVec_mulVec, hJ]

set_option maxHeartbeats 4000000 in
lemma steady : f c = 0 := by
  ext i; fin_cases i <;> norm_num [f, N, rate, c, mulVec, dotProduct, Fin.sum_univ_succ]

lemma c_pos (i : Fin 11) : 0 < c i := by
  fin_cases i <;> norm_num [c]

lemma WJ : W * J = 0 := by rw [← hJ, ← Matrix.mul_assoc, WN, Matrix.zero_mul]

set_option maxHeartbeats 4000000 in
lemma hM : L * J * B = M := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [L, J, B, M, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 8000000 in
lemma hLy : (L * J * B)ᵀ * P + P * (L * J * B) = 1 := by
  rw [hM]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [M, P, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
lemma WB : W * B = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [W, B, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
lemma LB : L * B = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [L, B, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
lemma hBL (y : Fin 11 → ℝ) (hy : W *ᵥ y = 0) : B *ᵥ (L *ᵥ y) = y := by
  have h : ∀ i, (W *ᵥ y) i = 0 := fun i => by rw [hy]; rfl
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp [W, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4
  ext i; fin_cases i <;> simp [B, L, mulVec, dotProduct, Fin.sum_univ_succ] <;> linarith

lemma hpos : 0 < z0 ⬝ᵥ (P *ᵥ z0) := by
  norm_num [z0, P, mulVec, dotProduct, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
lemma hw0 : N *ᵥ w0 = B *ᵥ z0 := by
  ext i; fin_cases i <;> norm_num [N, B, w0, z0, mulVec, dotProduct, Fin.sum_univ_succ]

/-- **Main theorem.** For the explicit rate constants of `rate`, the positive point `c` is a steady
state of the mass-action system `f` of Feliu–Wiuf's Motif (j); `W` gives its five conservation laws;
`J` is the derivative of `f` at `c`; and there is a perturbation `y0 = N w0` in the stoichiometric
subspace such that no solution of the linearised system `y' = J y` starting at `y0` tends to `0`.
So the steady state is linearly unstable on its stoichiometric class. -/
theorem motif_j_unstable :
    (∀ i, 0 < c i) ∧ f c = 0 ∧ (∀ x, W *ᵥ f x = 0) ∧ HasFDerivAt f (clm J) c ∧
    ∃ w : Fin 12 → ℝ, ∀ y : ℝ → Fin 11 → ℝ, y 0 = N *ᵥ w →
      (∀ t, HasDerivAt y (J *ᵥ y t) t) → ¬ Tendsto y atTop (𝓝 0) := by
  refine ⟨c_pos, steady, cons_law, f_deriv, w0, fun y h0 hy => ?_⟩
  have hy0 : W *ᵥ (B *ᵥ z0) = 0 := by rw [mulVec_mulVec, WB, zero_mulVec]
  have hL : L *ᵥ (B *ᵥ z0) = z0 := by rw [mulVec_mulVec, LB, one_mulVec]
  refine CascLyap.not_tendsto J W B L P WJ hBL (by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]) hLy (B *ᵥ z0) hy0 ?_ y
    (by rw [h0, hw0]) hy
  rw [hL]; exact hpos

end CascData

#print axioms CascData.motif_j_unstable
