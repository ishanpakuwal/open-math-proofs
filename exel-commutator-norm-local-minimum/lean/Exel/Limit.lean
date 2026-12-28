import Exel.Unitary
open Matrix Complex
noncomputable section
namespace Exel

/-- Real part of the Hermitian form `z* A z`. -/
def qf (A : Matrix (Fin 4) (Fin 4) ℂ) (z : Fin 4 → ℂ) : ℝ :=
  (∑ i, ∑ j, star (z i) * A i j * z j).re

def nsq (z : Fin 4 → ℂ) : ℝ := ∑ i, Complex.normSq (z i)

lemma s3_gt : (1.732 : ℝ) < s3 := by nlinarith [s3_sq, s3_pos]
lemma s3_lt : s3 < 1.7321 := by nlinarith [s3_sq, s3_pos]

def αP : ℝ := 19/10 + 2 * s3 - 120/29
def βP : ℂ := ⟨4 - 60/29, -(60/29) * s3⟩
def A11 : ℝ := 19/10 + 12 * s3 - 120/29
def DP : ℝ := αP * A11 - Complex.normSq βP

set_option maxHeartbeats 4000000 in
lemma P_key (z : Fin 4 → ℂ) :
    (29/10 * αP) * (qf (Qm 0) z - (1/10) * nsq z) =
      αP * Complex.normSq ((29/10 : ℂ) * z 3 + ⟨-3, s3⟩ * z 0 + ⟨-3, -s3⟩ * z 1)
      + 29/10 * Complex.normSq ((αP : ℂ) * z 0 + βP * z 1)
      + 29/10 * DP * Complex.normSq (z 1)
      + 29/10 * αP * (2 * s3 - 1/10) * Complex.normSq (z 2) := by
  simp only [qf, nsq, Qm, Fin.sum_univ_four, DP, βP]
  simp [q00, q01re, q01im, q03re, q03im, q11, q13re, q13im, q22, q33, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, αP, A11]
  ring_nf
  try simp only [s3p2, s3p3, s3p4]
  ring_nf

lemma P_bound (z : Fin 4 → ℂ) : (1/10) * nsq z ≤ qf (Qm 0) z := by
  have hα : 0 < αP := by unfold αP; nlinarith [s3_gt]
  have hD : 0 < DP := by
    unfold DP αP A11 βP
    simp [Complex.normSq_apply]
    nlinarith [s3_gt, s3_lt, s3_sq]
  have h2 : 0 < 2 * s3 - 1/10 := by nlinarith [s3_gt]
  have hR : 0 ≤ αP * Complex.normSq ((29/10 : ℂ) * z 3 + ⟨-3, s3⟩ * z 0 + ⟨-3, -s3⟩ * z 1)
      + 29/10 * Complex.normSq ((αP : ℂ) * z 0 + βP * z 1)
      + 29/10 * DP * Complex.normSq (z 1)
      + 29/10 * αP * (2 * s3 - 1/10) * Complex.normSq (z 2) := by
    have := Complex.normSq_nonneg (z 1); have := Complex.normSq_nonneg (z 2)
    have := Complex.normSq_nonneg ((29/10 : ℂ) * z 3 + ⟨-3, s3⟩ * z 0 + ⟨-3, -s3⟩ * z 1)
    have := Complex.normSq_nonneg ((αP : ℂ) * z 0 + βP * z 1)
    positivity
  rw [← P_key] at hR
  have : 0 ≤ qf (Qm 0) z - (1/10) * nsq z := by
    by_contra h; nlinarith
  linarith
end Exel
end
