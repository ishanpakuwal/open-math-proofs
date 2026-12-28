import Exel.Perturb
open Matrix Complex Filter Topology
noncomputable section
namespace Exel

/-- The operator norm (spectral norm) of a `4 × 4` complex matrix. -/
def l2norm (A : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  @Norm.norm _ (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := Fin 4) (n := Fin 4)).toNorm A

lemma nsq_eq_norm (y : Fin 4 → ℂ) : nsq y = ∑ i, ‖y i‖ ^ 2 := by
  simp [nsq, Complex.normSq_eq_norm_sq]

section
open scoped Matrix.Norms.L2Operator

lemma l2norm_eq (A : Matrix (Fin 4) (Fin 4) ℂ) : l2norm A = ‖A‖ := rfl

lemma l2norm_nonneg (A : Matrix (Fin 4) (Fin 4) ℂ) : 0 ≤ l2norm A := norm_nonneg A

lemma clm_apply (A : Matrix (Fin 4) (Fin 4) ℂ) (y : EuclideanSpace ℂ (Fin 4)) :
    ((toEuclideanLin (𝕜 := ℂ) (m := Fin 4) (n := Fin 4)).trans
      LinearMap.toContinuousLinearMap A) y = WithLp.toLp 2 (A *ᵥ WithLp.ofLp y) := rfl

lemma opnorm_le (A : Matrix (Fin 4) (Fin 4) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ y, nsq (A *ᵥ y) ≤ K ^ 2 * nsq y) : l2norm A ≤ K := by
  rw [l2norm_eq, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  rw [clm_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hK,
    ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  have := h (WithLp.ofLp x)
  simpa [nsq_eq_norm] using this

lemma nsq_le (A : Matrix (Fin 4) (Fin 4) ℂ) (y : Fin 4 → ℂ) :
    nsq (A *ᵥ y) ≤ l2norm A ^ 2 * nsq y := by
  have h := ((toEuclideanLin (𝕜 := ℂ) (m := Fin 4) (n := Fin 4)).trans
      LinearMap.toContinuousLinearMap A).le_opNorm (WithLp.toLp 2 y)
  rw [clm_apply, ← Matrix.l2_opNorm_def] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  rw [l2norm_eq, nsq_eq_norm, nsq_eq_norm]
  simpa using h2

end

lemma nsq_eq_dot (v : Fin 4 → ℂ) : nsq v = (star v ⬝ᵥ v).re := by
  simp [nsq, dotProduct, Complex.normSq_apply, Complex.mul_re]

lemma nsq_mulVec (A : Matrix (Fin 4) (Fin 4) ℂ) (y : Fin 4 → ℂ) :
    nsq (A *ᵥ y) = (star y ⬝ᵥ ((star A * A) *ᵥ y)).re := by
  rw [nsq_eq_dot, Matrix.star_mulVec, ← Matrix.mulVec_mulVec, Matrix.star_eq_conjTranspose]
  simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

lemma qf_eq_dot (A : Matrix (Fin 4) (Fin 4) ℂ) (z : Fin 4 → ℂ) :
    qf A z = (star z ⬝ᵥ (A *ᵥ z)).re := by
  simp only [qf, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, mul_assoc]

/-- The key matrix identity: `M*M + W* X W = 3` for `M = UV - VU`, `W = VU`. -/
lemma key_identity (r : ℝ) :
    star (U r * V r - V r * U r) * (U r * V r - V r * U r)
      + star (V r * U r) * X r * (V r * U r) = 3 := by
  have hU := U_unitary r; have hV := V_unitary r
  rw [Unitary.mem_iff] at hU hV
  obtain ⟨hU1, hU2⟩ := hU; obtain ⟨hV1, hV2⟩ := hV
  have hY : star (U r * V r) * (U r * V r) = 1 := by
    rw [star_mul, mul_assoc, ← mul_assoc (star (U r)), hU1, one_mul, hV1]
  have hW1 : star (V r * U r) * (V r * U r) = 1 := by
    rw [star_mul, mul_assoc, ← mul_assoc (star (V r)), hV1, one_mul, hU1]
  have hW2 : (V r * U r) * star (V r * U r) = 1 := by
    rw [star_mul, mul_assoc, ← mul_assoc (U r), hU2, one_mul, hV2]
  have hX : X r = (U r * V r) * star (V r * U r) + (V r * U r) * star (U r * V r) + 1 := by
    simp [X, Matrix.star_eq_conjTranspose]
  rw [hX, star_sub]
  set a := U r * V r; set b := V r * U r
  have e : (star a - star b) * (a - b) + star b * (a * star b + b * star a + 1) * b
      = star a * a - star a * b - star b * a + star b * b + star b * a * (star b * b)
        + (star b * b) * (star a * b) + star b * b := by noncomm_ring
  rw [e, hY, hW1]; noncomm_ring; simp

lemma nsq_comm_bound (r : ℝ) (c : ℝ) (hX : ∀ w, c * nsq w ≤ qf (X r) w) (y : Fin 4 → ℂ) :
    nsq ((U r * V r - V r * U r) *ᵥ y) ≤ (3 - c) * nsq y := by
  set M := U r * V r - V r * U r
  set W := V r * U r
  have hMM : star M * M = 3 - star W * X r * W := by rw [← key_identity r]; abel
  have h1 : nsq (M *ᵥ y) = 3 * nsq y - qf (X r) (W *ᵥ y) := by
    rw [nsq_mulVec, hMM, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, qf_eq_dot,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      nsq_eq_dot, Matrix.star_eq_conjTranspose]
    · have : (3 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ y = (3 : ℂ) • y := by
        ext i
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.ofNat_apply, Matrix.diagonal]
      rw [this, dotProduct_smul]
      simp [Matrix.mul_assoc]
  have h2 : nsq (W *ᵥ y) = nsq y := by
    rw [nsq_mulVec]
    have hW1 : star W * W = 1 := by
      have hU := U_unitary r; have hV := V_unitary r
      rw [Unitary.mem_iff] at hU hV
      simp only [W]; rw [star_mul, mul_assoc, ← mul_assoc (star (V r)), hV.1, one_mul, hU.1]
    rw [hW1, Matrix.one_mulVec, nsq_eq_dot]
  have := hX (W *ᵥ y)
  rw [h1, h2] at *
  linarith

end Exel
end
