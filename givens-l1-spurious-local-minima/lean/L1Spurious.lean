import Mathlib

open Matrix Finset

namespace L1O

/-- the circulant weighing matrix `W(7,4)`, first row `(1,-1,-1,0,-1,0,0)` -/
def W : Matrix (Fin 7) (Fin 7) ℝ := !![1, -1, -1, 0, -1, 0, 0; 0, 1, -1, -1, 0, -1, 0; 0, 0, 1, -1, -1, 0, -1; -1, 0, 0, 1, -1, -1, 0; 0, -1, 0, 0, 1, -1, -1; -1, 0, -1, 0, 0, 1, -1; -1, -1, 0, -1, 0, 0, 1]

lemma W_mul_W : W * Wᵀ = 4 • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_seven] <;> norm_num

lemma W_entries (i j : Fin 7) : W i j = 0 ∨ W i j = 1 ∨ W i j = -1 := by
  fin_cases i <;> fin_cases j <;> simp [W]

set_option maxHeartbeats 8000000 in
/-- the zero entries of `b W` control every entry of a skew `7 × 7` matrix `b` -/
lemma block_bound (b : Matrix (Fin 7) (Fin 7) ℝ) (hs : ∀ i j, b j i = -b i j) (M : ℝ)
    (hM : ∀ a c, W a c = 0 → |∑ k, b a k * W k c| ≤ M) : ∀ i j, |b i j| ≤ 11 / 4 * M := by
  have hd : ∀ i, b i i = 0 := fun i => by have := hs i i; linarith
  set Y : Fin 7 → Fin 7 → ℝ := fun a c => ∑ k, b a k * W k c with hY
  obtain ⟨y03a, y03b⟩ := abs_le.1 (show |Y 0 3| ≤ M from hM 0 3 (by simp [W]))
  obtain ⟨y05a, y05b⟩ := abs_le.1 (show |Y 0 5| ≤ M from hM 0 5 (by simp [W]))
  obtain ⟨y06a, y06b⟩ := abs_le.1 (show |Y 0 6| ≤ M from hM 0 6 (by simp [W]))
  obtain ⟨y10a, y10b⟩ := abs_le.1 (show |Y 1 0| ≤ M from hM 1 0 (by simp [W]))
  obtain ⟨y14a, y14b⟩ := abs_le.1 (show |Y 1 4| ≤ M from hM 1 4 (by simp [W]))
  obtain ⟨y16a, y16b⟩ := abs_le.1 (show |Y 1 6| ≤ M from hM 1 6 (by simp [W]))
  obtain ⟨y20a, y20b⟩ := abs_le.1 (show |Y 2 0| ≤ M from hM 2 0 (by simp [W]))
  obtain ⟨y21a, y21b⟩ := abs_le.1 (show |Y 2 1| ≤ M from hM 2 1 (by simp [W]))
  obtain ⟨y25a, y25b⟩ := abs_le.1 (show |Y 2 5| ≤ M from hM 2 5 (by simp [W]))
  obtain ⟨y31a, y31b⟩ := abs_le.1 (show |Y 3 1| ≤ M from hM 3 1 (by simp [W]))
  obtain ⟨y32a, y32b⟩ := abs_le.1 (show |Y 3 2| ≤ M from hM 3 2 (by simp [W]))
  obtain ⟨y36a, y36b⟩ := abs_le.1 (show |Y 3 6| ≤ M from hM 3 6 (by simp [W]))
  obtain ⟨y40a, y40b⟩ := abs_le.1 (show |Y 4 0| ≤ M from hM 4 0 (by simp [W]))
  obtain ⟨y42a, y42b⟩ := abs_le.1 (show |Y 4 2| ≤ M from hM 4 2 (by simp [W]))
  obtain ⟨y43a, y43b⟩ := abs_le.1 (show |Y 4 3| ≤ M from hM 4 3 (by simp [W]))
  obtain ⟨y51a, y51b⟩ := abs_le.1 (show |Y 5 1| ≤ M from hM 5 1 (by simp [W]))
  obtain ⟨y53a, y53b⟩ := abs_le.1 (show |Y 5 3| ≤ M from hM 5 3 (by simp [W]))
  obtain ⟨y54a, y54b⟩ := abs_le.1 (show |Y 5 4| ≤ M from hM 5 4 (by simp [W]))
  obtain ⟨y62a, y62b⟩ := abs_le.1 (show |Y 6 2| ≤ M from hM 6 2 (by simp [W]))
  obtain ⟨y64a, y64b⟩ := abs_le.1 (show |Y 6 4| ≤ M from hM 6 4 (by simp [W]))
  obtain ⟨y65a, y65b⟩ := abs_le.1 (show |Y 6 5| ≤ M from hM 6 5 (by simp [W]))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 3 (by simp [W]))
  have key : ∀ i j : Fin 7, i < j → |b i j| ≤ 11 / 4 * M := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · show |b 0 1| ≤ 11 / 4 * M
      have e : b 0 1 = (-1/4:ℝ) * Y 0 3 + (-1/4:ℝ) * Y 0 5 + (-1/4:ℝ) * Y 1 0 + (1/4:ℝ) * Y 1 4 + (1/8:ℝ) * Y 2 0 + (-1/8:ℝ) * Y 2 1 + (1/8:ℝ) * Y 2 5 + (1/4:ℝ) * Y 3 6 + (1/8:ℝ) * Y 4 0 + (-1/8:ℝ) * Y 4 2 + (-1/8:ℝ) * Y 4 3 + (1/8:ℝ) * Y 5 1 + (-1/8:ℝ) * Y 5 3 + (1/8:ℝ) * Y 5 4 + (-1/8:ℝ) * Y 6 2 + (-1/8:ℝ) * Y 6 4 + (-1/8:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 0 2| ≤ 11 / 4 * M
      have e : b 0 2 = (-1/4:ℝ) * Y 0 3 + (-1/4:ℝ) * Y 0 6 + (1/8:ℝ) * Y 1 0 + (-1/8:ℝ) * Y 1 4 + (-1/8:ℝ) * Y 1 6 + (-1/4:ℝ) * Y 2 0 + (1/4:ℝ) * Y 2 1 + (1/8:ℝ) * Y 3 1 + (1/8:ℝ) * Y 3 2 + (-1/8:ℝ) * Y 3 6 + (1/8:ℝ) * Y 4 0 + (-1/8:ℝ) * Y 4 2 + (1/8:ℝ) * Y 4 3 + (-1/8:ℝ) * Y 5 1 + (-1/8:ℝ) * Y 5 3 + (-1/8:ℝ) * Y 5 4 + (1/4:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 0 3| ≤ 11 / 4 * M
      have e : b 0 3 = (1/4:ℝ) * Y 0 3 + (-1/4:ℝ) * Y 0 5 + (-1/4:ℝ) * Y 1 6 + (-1/8:ℝ) * Y 2 0 + (1/8:ℝ) * Y 2 1 + (-1/8:ℝ) * Y 2 5 + (1/4:ℝ) * Y 3 1 + (1/4:ℝ) * Y 3 2 + (1/8:ℝ) * Y 4 0 + (-1/8:ℝ) * Y 4 2 + (-1/8:ℝ) * Y 4 3 + (1/8:ℝ) * Y 5 1 + (-1/8:ℝ) * Y 5 3 + (1/8:ℝ) * Y 5 4 + (1/8:ℝ) * Y 6 2 + (1/8:ℝ) * Y 6 4 + (1/8:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 0 4| ≤ 11 / 4 * M
      have e : b 0 4 = (-1/4:ℝ) * Y 0 5 + (-1/4:ℝ) * Y 0 6 + (1/8:ℝ) * Y 1 0 + (-1/8:ℝ) * Y 1 4 + (1/8:ℝ) * Y 1 6 + (1/8:ℝ) * Y 2 0 + (-1/8:ℝ) * Y 2 1 + (-1/8:ℝ) * Y 2 5 + (-1/8:ℝ) * Y 3 1 + (-1/8:ℝ) * Y 3 2 + (-1/8:ℝ) * Y 3 6 + (-1/4:ℝ) * Y 4 0 + (1/4:ℝ) * Y 4 2 + (1/4:ℝ) * Y 5 3 + (1/8:ℝ) * Y 6 2 + (1/8:ℝ) * Y 6 4 + (-1/8:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 0 5| ≤ 11 / 4 * M
      have e : b 0 5 = (1/4:ℝ) * Y 0 5 + (-1/4:ℝ) * Y 0 6 + (-1/8:ℝ) * Y 1 0 + (1/8:ℝ) * Y 1 4 + (-1/8:ℝ) * Y 1 6 + (1/8:ℝ) * Y 2 0 + (-1/8:ℝ) * Y 2 1 + (-1/8:ℝ) * Y 2 5 + (1/8:ℝ) * Y 3 1 + (1/8:ℝ) * Y 3 2 + (1/8:ℝ) * Y 3 6 + (-1/4:ℝ) * Y 4 3 + (1/4:ℝ) * Y 5 1 + (1/4:ℝ) * Y 5 4 + (1/8:ℝ) * Y 6 2 + (1/8:ℝ) * Y 6 4 + (-1/8:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 0 6| ≤ 11 / 4 * M
      have e : b 0 6 = (-1/4:ℝ) * Y 0 3 + (1/4:ℝ) * Y 0 6 + (1/8:ℝ) * Y 1 0 + (-1/8:ℝ) * Y 1 4 + (-1/8:ℝ) * Y 1 6 + (-1/4:ℝ) * Y 2 5 + (1/8:ℝ) * Y 3 1 + (1/8:ℝ) * Y 3 2 + (-1/8:ℝ) * Y 3 6 + (-1/8:ℝ) * Y 4 0 + (1/8:ℝ) * Y 4 2 + (-1/8:ℝ) * Y 4 3 + (1/8:ℝ) * Y 5 1 + (1/8:ℝ) * Y 5 3 + (1/8:ℝ) * Y 5 4 + (1/4:ℝ) * Y 6 2 + (1/4:ℝ) * Y 6 4 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 1 2| ≤ 11 / 4 * M
      have e : b 1 2 = (-1/8:ℝ) * Y 0 3 + (-1/8:ℝ) * Y 0 5 + (-1/8:ℝ) * Y 0 6 + (-1/4:ℝ) * Y 1 4 + (-1/4:ℝ) * Y 1 6 + (-1/4:ℝ) * Y 2 1 + (1/4:ℝ) * Y 2 5 + (1/8:ℝ) * Y 3 1 + (-1/8:ℝ) * Y 3 2 + (1/8:ℝ) * Y 3 6 + (1/4:ℝ) * Y 4 0 + (1/8:ℝ) * Y 5 1 + (-1/8:ℝ) * Y 5 3 + (-1/8:ℝ) * Y 5 4 + (1/8:ℝ) * Y 6 2 + (-1/8:ℝ) * Y 6 4 + (1/8:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 1 3| ≤ 11 / 4 * M
      have e : b 1 3 = (1/4:ℝ) * Y 0 6 + (-1/4:ℝ) * Y 1 0 + (-1/4:ℝ) * Y 1 4 + (-1/8:ℝ) * Y 2 0 + (1/8:ℝ) * Y 2 1 + (-1/8:ℝ) * Y 2 5 + (-1/4:ℝ) * Y 3 1 + (1/4:ℝ) * Y 3 2 + (-1/8:ℝ) * Y 4 0 + (1/8:ℝ) * Y 4 2 + (1/8:ℝ) * Y 4 3 + (1/8:ℝ) * Y 5 1 + (-1/8:ℝ) * Y 5 3 + (1/8:ℝ) * Y 5 4 + (-1/8:ℝ) * Y 6 2 + (-1/8:ℝ) * Y 6 4 + (-1/8:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 1 4| ≤ 11 / 4 * M
      have e : b 1 4 = (1/8:ℝ) * Y 0 3 + (1/8:ℝ) * Y 0 5 + (1/8:ℝ) * Y 0 6 + (1/4:ℝ) * Y 1 4 + (-1/4:ℝ) * Y 1 6 + (-1/4:ℝ) * Y 2 0 + (-1/8:ℝ) * Y 3 1 + (1/8:ℝ) * Y 3 2 + (-1/8:ℝ) * Y 3 6 + (1/4:ℝ) * Y 4 2 + (1/4:ℝ) * Y 4 3 + (1/8:ℝ) * Y 5 1 + (-1/8:ℝ) * Y 5 3 + (-1/8:ℝ) * Y 5 4 + (1/8:ℝ) * Y 6 2 + (-1/8:ℝ) * Y 6 4 + (1/8:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 1 5| ≤ 11 / 4 * M
      have e : b 1 5 = (1/8:ℝ) * Y 0 3 + (1/8:ℝ) * Y 0 5 + (-1/8:ℝ) * Y 0 6 + (-1/4:ℝ) * Y 1 0 + (-1/4:ℝ) * Y 1 6 + (1/8:ℝ) * Y 2 0 + (1/8:ℝ) * Y 2 1 + (-1/8:ℝ) * Y 2 5 + (1/8:ℝ) * Y 3 1 + (-1/8:ℝ) * Y 3 2 + (-1/8:ℝ) * Y 3 6 + (-1/8:ℝ) * Y 4 0 + (-1/8:ℝ) * Y 4 2 + (-1/8:ℝ) * Y 4 3 + (-1/4:ℝ) * Y 5 1 + (1/4:ℝ) * Y 5 3 + (1/4:ℝ) * Y 6 4 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 1 6| ≤ 11 / 4 * M
      have e : b 1 6 = (1/8:ℝ) * Y 0 3 + (1/8:ℝ) * Y 0 5 + (-1/8:ℝ) * Y 0 6 + (-1/4:ℝ) * Y 1 0 + (1/4:ℝ) * Y 1 6 + (-1/8:ℝ) * Y 2 0 + (-1/8:ℝ) * Y 2 1 + (1/8:ℝ) * Y 2 5 + (1/8:ℝ) * Y 3 1 + (-1/8:ℝ) * Y 3 2 + (-1/8:ℝ) * Y 3 6 + (1/8:ℝ) * Y 4 0 + (1/8:ℝ) * Y 4 2 + (1/8:ℝ) * Y 4 3 + (-1/4:ℝ) * Y 5 4 + (1/4:ℝ) * Y 6 2 + (1/4:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 2 3| ≤ 11 / 4 * M
      have e : b 2 3 = (1/8:ℝ) * Y 0 3 + (-1/8:ℝ) * Y 0 5 + (1/8:ℝ) * Y 0 6 + (-1/8:ℝ) * Y 1 0 + (-1/8:ℝ) * Y 1 4 + (-1/8:ℝ) * Y 1 6 + (-1/4:ℝ) * Y 2 0 + (-1/4:ℝ) * Y 2 5 + (-1/4:ℝ) * Y 3 2 + (1/4:ℝ) * Y 3 6 + (1/8:ℝ) * Y 4 0 + (1/8:ℝ) * Y 4 2 + (-1/8:ℝ) * Y 4 3 + (1/4:ℝ) * Y 5 1 + (1/8:ℝ) * Y 6 2 + (-1/8:ℝ) * Y 6 4 + (-1/8:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 2 4| ≤ 11 / 4 * M
      have e : b 2 4 = (-1/8:ℝ) * Y 0 3 + (-1/8:ℝ) * Y 0 5 + (-1/8:ℝ) * Y 0 6 + (1/4:ℝ) * Y 1 0 + (-1/4:ℝ) * Y 2 1 + (-1/4:ℝ) * Y 2 5 + (-1/8:ℝ) * Y 3 1 + (1/8:ℝ) * Y 3 2 + (-1/8:ℝ) * Y 3 6 + (-1/4:ℝ) * Y 4 2 + (1/4:ℝ) * Y 4 3 + (-1/8:ℝ) * Y 5 1 + (1/8:ℝ) * Y 5 3 + (1/8:ℝ) * Y 5 4 + (1/8:ℝ) * Y 6 2 + (-1/8:ℝ) * Y 6 4 + (1/8:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 2 5| ≤ 11 / 4 * M
      have e : b 2 5 = (1/8:ℝ) * Y 0 3 + (-1/8:ℝ) * Y 0 5 + (1/8:ℝ) * Y 0 6 + (1/8:ℝ) * Y 1 0 + (1/8:ℝ) * Y 1 4 + (1/8:ℝ) * Y 1 6 + (-1/4:ℝ) * Y 2 0 + (1/4:ℝ) * Y 2 5 + (-1/4:ℝ) * Y 3 1 + (-1/8:ℝ) * Y 4 0 + (-1/8:ℝ) * Y 4 2 + (1/8:ℝ) * Y 4 3 + (1/4:ℝ) * Y 5 3 + (1/4:ℝ) * Y 5 4 + (1/8:ℝ) * Y 6 2 + (-1/8:ℝ) * Y 6 4 + (-1/8:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 2 6| ≤ 11 / 4 * M
      have e : b 2 6 = (1/4:ℝ) * Y 0 5 + (-1/8:ℝ) * Y 1 0 + (1/8:ℝ) * Y 1 4 + (1/8:ℝ) * Y 1 6 + (-1/4:ℝ) * Y 2 0 + (-1/4:ℝ) * Y 2 1 + (1/8:ℝ) * Y 3 1 + (1/8:ℝ) * Y 3 2 + (-1/8:ℝ) * Y 3 6 + (-1/8:ℝ) * Y 4 0 + (1/8:ℝ) * Y 4 2 + (-1/8:ℝ) * Y 4 3 + (-1/8:ℝ) * Y 5 1 + (-1/8:ℝ) * Y 5 3 + (-1/8:ℝ) * Y 5 4 + (-1/4:ℝ) * Y 6 2 + (1/4:ℝ) * Y 6 4 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 3 4| ≤ 11 / 4 * M
      have e : b 3 4 = (1/8:ℝ) * Y 0 3 + (-1/8:ℝ) * Y 0 5 + (-1/8:ℝ) * Y 0 6 + (1/8:ℝ) * Y 1 0 + (1/8:ℝ) * Y 1 4 + (-1/8:ℝ) * Y 1 6 + (-1/8:ℝ) * Y 2 0 + (-1/8:ℝ) * Y 2 1 + (-1/8:ℝ) * Y 2 5 + (-1/4:ℝ) * Y 3 1 + (-1/4:ℝ) * Y 3 6 + (1/4:ℝ) * Y 4 0 + (-1/4:ℝ) * Y 4 3 + (1/8:ℝ) * Y 5 1 + (1/8:ℝ) * Y 5 3 + (-1/8:ℝ) * Y 5 4 + (1/4:ℝ) * Y 6 2 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 3 5| ≤ 11 / 4 * M
      have e : b 3 5 = (1/8:ℝ) * Y 0 3 + (-1/8:ℝ) * Y 0 5 + (1/8:ℝ) * Y 0 6 + (-1/8:ℝ) * Y 1 0 + (-1/8:ℝ) * Y 1 4 + (-1/8:ℝ) * Y 1 6 + (1/4:ℝ) * Y 2 1 + (-1/4:ℝ) * Y 3 2 + (-1/4:ℝ) * Y 3 6 + (-1/8:ℝ) * Y 4 0 + (-1/8:ℝ) * Y 4 2 + (1/8:ℝ) * Y 4 3 + (-1/4:ℝ) * Y 5 3 + (1/4:ℝ) * Y 5 4 + (-1/8:ℝ) * Y 6 2 + (1/8:ℝ) * Y 6 4 + (1/8:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 3 6| ≤ 11 / 4 * M
      have e : b 3 6 = (1/8:ℝ) * Y 0 3 + (-1/8:ℝ) * Y 0 5 + (-1/8:ℝ) * Y 0 6 + (1/8:ℝ) * Y 1 0 + (1/8:ℝ) * Y 1 4 + (-1/8:ℝ) * Y 1 6 + (1/8:ℝ) * Y 2 0 + (1/8:ℝ) * Y 2 1 + (1/8:ℝ) * Y 2 5 + (-1/4:ℝ) * Y 3 1 + (1/4:ℝ) * Y 3 6 + (-1/4:ℝ) * Y 4 2 + (-1/8:ℝ) * Y 5 1 + (-1/8:ℝ) * Y 5 3 + (1/8:ℝ) * Y 5 4 + (1/4:ℝ) * Y 6 4 + (1/4:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 4 5| ≤ 11 / 4 * M
      have e : b 4 5 = (1/4:ℝ) * Y 0 3 + (-1/8:ℝ) * Y 1 0 + (1/8:ℝ) * Y 1 4 + (-1/8:ℝ) * Y 1 6 + (-1/8:ℝ) * Y 2 0 + (1/8:ℝ) * Y 2 1 + (1/8:ℝ) * Y 2 5 + (-1/8:ℝ) * Y 3 1 + (-1/8:ℝ) * Y 3 2 + (-1/8:ℝ) * Y 3 6 + (-1/4:ℝ) * Y 4 0 + (-1/4:ℝ) * Y 4 2 + (1/4:ℝ) * Y 5 1 + (-1/4:ℝ) * Y 5 4 + (1/8:ℝ) * Y 6 2 + (1/8:ℝ) * Y 6 4 + (-1/8:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 4 6| ≤ 11 / 4 * M
      have e : b 4 6 = (-1/8:ℝ) * Y 0 3 + (1/8:ℝ) * Y 0 5 + (1/8:ℝ) * Y 0 6 + (1/8:ℝ) * Y 1 0 + (1/8:ℝ) * Y 1 4 + (-1/8:ℝ) * Y 1 6 + (-1/8:ℝ) * Y 2 0 + (-1/8:ℝ) * Y 2 1 + (-1/8:ℝ) * Y 2 5 + (1/4:ℝ) * Y 3 2 + (-1/4:ℝ) * Y 4 0 + (-1/4:ℝ) * Y 4 3 + (-1/8:ℝ) * Y 5 1 + (-1/8:ℝ) * Y 5 3 + (1/8:ℝ) * Y 5 4 + (-1/4:ℝ) * Y 6 4 + (1/4:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
    · show |b 5 6| ≤ 11 / 4 * M
      have e : b 5 6 = (1/8:ℝ) * Y 0 3 + (1/8:ℝ) * Y 0 5 + (-1/8:ℝ) * Y 0 6 + (1/4:ℝ) * Y 1 4 + (-1/8:ℝ) * Y 2 0 + (-1/8:ℝ) * Y 2 1 + (1/8:ℝ) * Y 2 5 + (-1/8:ℝ) * Y 3 1 + (1/8:ℝ) * Y 3 2 + (1/8:ℝ) * Y 3 6 + (-1/8:ℝ) * Y 4 0 + (-1/8:ℝ) * Y 4 2 + (-1/8:ℝ) * Y 4 3 + (-1/4:ℝ) * Y 5 1 + (-1/4:ℝ) * Y 5 3 + (1/4:ℝ) * Y 6 2 + (-1/4:ℝ) * Y 6 5 := by
        simp only [hY, Fin.sum_univ_seven, W]; simp; linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 3 4, hs 3 5, hs 3 6, hs 4 5, hs 4 6, hs 5 6, hd 0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6]
      rw [abs_le]; constructor <;> linarith
  intro i j
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h
  · subst h; rw [hd]; simp; linarith
  · rw [hs j i, abs_neg]; exact key j i h

/-! ## The matrices on `Fin 7 ⊕ Fin m` -/

variable {m : ℕ}

/-- sign pattern `S = W ⊕ I` -/
def S (m : ℕ) : Matrix (Fin 7 ⊕ Fin m) (Fin 7 ⊕ Fin m) ℝ := fromBlocks W 0 0 1
/-- the spurious local minimum `U = W/2 ⊕ I` -/
noncomputable def U (m : ℕ) : Matrix (Fin 7 ⊕ Fin m) (Fin 7 ⊕ Fin m) ℝ :=
  fromBlocks ((1 / 2 : ℝ) • W) 0 0 1

/-- entrywise ℓ1 norm -/
def l1 {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, |M i j|

lemma U_orth : U m * (U m)ᵀ = 1 := by
  rw [U, fromBlocks_transpose, fromBlocks_multiply]
  have : (1 / 2 : ℝ) • W * ((1 / 2 : ℝ) • W)ᵀ = 1 := by
    rw [transpose_smul, smul_mul_smul_comm, W_mul_W]
    ext i j; simp only [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> norm_num
  rw [this]; simp

lemma U_orth' : (U m)ᵀ * U m = 1 := mul_eq_one_comm.1 U_orth

noncomputable def dd (m : ℕ) : Fin 7 ⊕ Fin m → ℝ := Sum.elim (fun _ => 2) (fun _ => 1)

lemma U_mul_S : U m * (S m)ᵀ = diagonal (dd m) := by
  rw [U, S, fromBlocks_transpose, fromBlocks_multiply]
  have : (1 / 2 : ℝ) • W * Wᵀ = (2 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
    rw [smul_mul_assoc, W_mul_W]
    ext i j; simp only [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> norm_num
  rw [this]
  ext (i | i) (j | j)
  · simp only [fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply, diagonal_apply, dd,
      Sum.elim_inl]
    by_cases h : i = j <;> simp [h]
  · simp [diagonal_apply]
  · simp [diagonal_apply]
  · simp only [fromBlocks_apply₂₂, one_apply, diagonal_apply, dd, Sum.elim_inr]
    by_cases h : i = j <;> simp [h]

lemma entry_ineq (a b : Fin 7 ⊕ Fin m) (y : ℝ) :
    |U m a b| + S m a b * y + (if S m a b = 0 then |y| else 0) ≤ |U m a b + y| := by
  have key : ∀ u s : ℝ, (s = 0 ∧ u = 0) ∨ (s = 1 ∧ 0 < u) ∨ (s = -1 ∧ u < 0) →
      |u| + s * y + (if s = 0 then |y| else 0) ≤ |u + y| := by
    intro u s h
    rcases h with ⟨hs, hu⟩ | ⟨hs, hu⟩ | ⟨hs, hu⟩ <;> subst hs
    · simp [hu]
    · simp; rw [abs_of_pos hu]; exact le_abs_self _
    · simp; rw [abs_of_neg hu]; have := neg_le_abs (u + y); linarith
  apply key
  rcases a with a | a <;> rcases b with b | b
  · simp only [U, S, fromBlocks_apply₁₁]
    rcases W_entries a b with h | h | h <;> simp [Matrix.smul_apply, h] <;> norm_num
  · simp [U, S]
  · simp [U, S]
  · simp only [U, S, fromBlocks_apply₂₂, Matrix.one_apply]
    by_cases h : a = b <;> simp [h]

lemma U_abs_le (a b : Fin 7 ⊕ Fin m) : |U m a b| ≤ 1 := by
  rcases a with a | a <;> rcases b with b | b
  · simp only [U, fromBlocks_apply₁₁]
    rcases W_entries a b with h | h | h <;> simp [Matrix.smul_apply, h] <;> norm_num [abs_of_pos]
  · simp [U]
  · simp [U]
  · simp only [U, fromBlocks_apply₂₂, Matrix.one_apply]; by_cases h : a = b <;> simp [h]

lemma l1_U : l1 (U m) = 14 + m := by
  simp only [l1, Fintype.sum_sum_type, U, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero, Finset.sum_const_zero,
    add_zero, zero_add, Matrix.one_apply]
  have h1 : ∑ x : Fin 7, ∑ y : Fin 7, |((1 / 2 : ℝ) • W) x y| = 14 := by
    simp [Fin.sum_univ_seven, W, Matrix.smul_apply]; norm_num
  have h2 : ∑ x : Fin m, ∑ y : Fin m, |(if x = y then (1:ℝ) else 0)| = m := by
    simp [apply_ite]
  rw [h1, h2]

/-- the global minimum of the ℓ1 norm over the orthogonal group is the dimension -/
lemma l1_ge_card {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) (hV : V * Vᵀ = 1) :
    (Fintype.card ι : ℝ) ≤ l1 V := by
  have row : ∀ i, 1 ≤ ∑ j, |V i j| := by
    intro i
    have h1 : ∑ j, V i j ^ 2 = 1 := by
      have := congrFun (congrFun hV i) i
      simp only [Matrix.mul_apply, Matrix.one_apply, if_pos rfl, transpose_apply] at this
      simpa [sq] using this
    have hle : ∀ j, |V i j| ≤ 1 := by
      intro j
      have : V i j ^ 2 ≤ 1 := h1 ▸ Finset.single_le_sum (fun k _ => sq_nonneg (V i k)) (Finset.mem_univ j)
      rw [← sq_le_one_iff_abs_le_one] at *; exact this
    calc (1 : ℝ) = ∑ j, V i j ^ 2 := h1.symm
      _ ≤ ∑ j, |V i j| := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]; have := abs_nonneg (V i j); nlinarith [hle j]
  calc (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
    _ ≤ l1 V := Finset.sum_le_sum fun i _ => row i

lemma l1_one {ι : Type*} [Fintype ι] [DecidableEq ι] : l1 (1 : Matrix ι ι ℝ) = Fintype.card ι := by
  simp [l1, Matrix.one_apply, apply_ite]

/-! ## Zero entries control skew directions -/

/-- total size of `A U` on the zero entries of `U` -/
noncomputable def Zs (A : Matrix (Fin 7 ⊕ Fin m) (Fin 7 ⊕ Fin m) ℝ) : ℝ :=
  ∑ a, ∑ b, if S m a b = 0 then |(A * U m) a b| else 0

lemma term_le (A : Matrix (Fin 7 ⊕ Fin m) (Fin 7 ⊕ Fin m) ℝ) (a b) (h : S m a b = 0) :
    |(A * U m) a b| ≤ Zs A := by
  have hnn : ∀ a b, 0 ≤ (if S m a b = 0 then |(A * U m) a b| else 0) := fun a b => by
    split_ifs <;> simp
  calc |(A * U m) a b| = (if S m a b = 0 then |(A * U m) a b| else 0) := by simp [h]
    _ ≤ ∑ b, (if S m a b = 0 then |(A * U m) a b| else 0) :=
        Finset.single_le_sum (fun b _ => hnn a b) (Finset.mem_univ b)
    _ ≤ Zs A := Finset.single_le_sum (f := fun a => ∑ b, (if S m a b = 0 then |(A * U m) a b| else 0))
        (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ a)

lemma AU_ll (A : Matrix (Fin 7 ⊕ Fin m) (Fin 7 ⊕ Fin m) ℝ) (a c : Fin 7) :
    (A * U m) (Sum.inl a) (Sum.inl c) = (1 / 2) * ∑ k, A (Sum.inl a) (Sum.inl k) * W k c := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, U, Matrix.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma AU_lr (A : Matrix (Fin 7 ⊕ Fin m) (Fin 7 ⊕ Fin m) ℝ) (a : Fin 7) (c : Fin m) :
    (A * U m) (Sum.inl a) (Sum.inr c) = A (Sum.inl a) (Sum.inr c) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, U, Matrix.one_apply]

lemma AU_rr (A : Matrix (Fin 7 ⊕ Fin m) (Fin 7 ⊕ Fin m) ℝ) (a c : Fin m) :
    (A * U m) (Sum.inr a) (Sum.inr c) = A (Sum.inr a) (Sum.inr c) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, U, Matrix.one_apply]

lemma skew_bound (A : Matrix (Fin 7 ⊕ Fin m) (Fin 7 ⊕ Fin m) ℝ) (hs : ∀ i j, A j i = -A i j) :
    ∀ i j, |A i j| ≤ 11 / 2 * Zs A := by
  have hZ0 : 0 ≤ Zs A := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    split_ifs <;> simp
  have lr : ∀ (a : Fin 7) (c : Fin m), |A (Sum.inl a) (Sum.inr c)| ≤ Zs A := fun a c => by
    rw [← AU_lr A a c]; exact term_le A _ _ (by simp [S])
  rintro (i | i) (j | j)
  · have hb := block_bound (fun i j => A (Sum.inl i) (Sum.inl j)) (fun i j => hs _ _) (2 * Zs A)
      (fun a c hac => by
        have h := term_le A (Sum.inl a) (Sum.inl c) (by simp [S, hac])
        rw [AU_ll, abs_mul] at h
        rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at h
        linarith) i j
    linarith
  · linarith [lr i j]
  · rw [hs, abs_neg]; linarith [lr j i]
  · by_cases h : i = j
    · subst h; have := hs (Sum.inr i) (Sum.inr i)
      have h0 : A (Sum.inr i) (Sum.inr i) = 0 := by linarith
      rw [h0]; simp; linarith
    · rw [← AU_rr A i j]
      have := term_le A (Sum.inr i) (Sum.inr j) (by simp [S, Matrix.one_apply, h])
      linarith

/-! ## The strict local minimum -/

lemma mul_entry_bound {ι : Type*} [Fintype ι] (P Q : Matrix ι ι ℝ) (p q : ℝ)
    (hP : ∀ i k, |P i k| ≤ p) (hQ : ∀ k j, |Q k j| ≤ q) (i j : ι) :
    |(P * Q) i j| ≤ Fintype.card ι * (p * q) := by
  rw [Matrix.mul_apply]
  calc |∑ k, P i k * Q k j| ≤ ∑ k, |P i k * Q k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ι, p * q := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hP i k) (hQ k j) (abs_nonneg _) ((abs_nonneg _).trans (hP i k))
    _ = Fintype.card ι * (p * q) := by simp

lemma card_eq : (Fintype.card (Fin 7 ⊕ Fin m) : ℝ) = 7 + m := by simp

/-- the radius of the neighbourhood -/
noncomputable def ε (m : ℕ) : ℝ := 1 / (11 * ((7 : ℝ) + m) ^ 5)

theorem strict_local_min (V : Matrix (Fin 7 ⊕ Fin m) (Fin 7 ⊕ Fin m) ℝ) (hV : V * Vᵀ = 1)
    (hclose : ∀ i j, |V i j - U m i j| < ε m) (hne : V ≠ U m) : l1 (U m) < l1 V := by
  set N : ℝ := 7 + m with hN
  have hN7 : 7 ≤ N := by simp [hN]
  set X := V * (U m)ᵀ - 1 with hXdef
  have hD : V - U m = X * U m := by
    rw [hXdef, Matrix.sub_mul, Matrix.mul_assoc, U_orth', Matrix.mul_one, Matrix.one_mul]
  have hXD : X = (V - U m) * (U m)ᵀ := by
    rw [hXdef, Matrix.sub_mul, U_orth]
  have hsym : X + Xᵀ = -(X * Xᵀ) := by
    have h1 : (X + 1) * (X + 1)ᵀ = 1 := by
      rw [hXdef, sub_add_cancel, transpose_mul, transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (U m)ᵀ, U_orth', Matrix.one_mul, hV]
    rw [transpose_add, transpose_one] at h1
    rw [eq_neg_iff_add_eq_zero]
    calc X + Xᵀ + X * Xᵀ = (X + 1) * (Xᵀ + 1) - 1 := by noncomm_ring
      _ = 0 := by rw [h1, sub_self]
  have hsym_e : ∀ i j, X i j + X j i = -(X * Xᵀ) i j := fun i j => by
    have := congrFun (congrFun hsym i) j
    simpa using this
  have hXXsym : ∀ i j, (X * Xᵀ) j i = (X * Xᵀ) i j := fun i j => by
    simp [Matrix.mul_apply, mul_comm]
  -- the size of X
  obtain ⟨p0, -, hp0⟩ := Finset.exists_max_image (Finset.univ : Finset ((Fin 7 ⊕ Fin m) × (Fin 7 ⊕ Fin m)))
    (fun p => |X p.1 p.2|) Finset.univ_nonempty
  set μ := |X p0.1 p0.2| with hμdef
  have hμ : ∀ i j, |X i j| ≤ μ := fun i j => hp0 (i, j) (Finset.mem_univ _)
  have hμpos : 0 < μ := by
    rcases (abs_nonneg (X p0.1 p0.2)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hne
      have hX0 : X = 0 := by
        ext i j; have := hμ i j; rw [hμdef, ← h] at this; simpa using abs_nonpos_iff.1 this
      have : V - U m = 0 := by rw [hD, hX0, Matrix.zero_mul]
      exact sub_eq_zero.1 this
  have hμsmall : μ ≤ N * ε m := by
    have := mul_entry_bound (V - U m) (U m)ᵀ (ε m) 1 (fun i k => (hclose i k).le)
      (fun k j => by simpa using U_abs_le (m := m) j k) p0.1 p0.2
    rw [← hXD, card_eq] at this; simpa using this
  have hεN : N * ε m * N ^ 4 = 1 / 11 := by
    simp only [ε, ← hN]; field_simp
  have hμN4 : μ * N ^ 4 ≤ 1 / 11 := by
    rw [← hεN]; exact mul_le_mul_of_nonneg_right hμsmall (by positivity)
  have hXX : ∀ i j, |(X * Xᵀ) i j| ≤ N * μ ^ 2 := fun i j => by
    have := mul_entry_bound X Xᵀ μ μ hμ (fun k j => by simpa using hμ j k) i j
    rw [card_eq] at this; simpa [sq] using this
  -- splitting X into skew and symmetric parts
  set Sy : Matrix (Fin 7 ⊕ Fin m) (Fin 7 ⊕ Fin m) ℝ := -(1 / 2 : ℝ) • (X * Xᵀ) with hSydef
  have hSy : ∀ i j, |Sy i j| ≤ N * μ ^ 2 / 2 := fun i j => by
    simp only [hSydef, Matrix.smul_apply, smul_eq_mul, abs_mul]
    have := hXX i j; norm_num; linarith
  set A := X - Sy with hAdef
  have hAskew : ∀ i j, A j i = -A i j := fun i j => by
    simp only [hAdef, hSydef, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have := hsym_e i j; rw [hXXsym]; linarith
  have hSyU : ∀ i j, |(Sy * U m) i j| ≤ N * (N * μ ^ 2 / 2) := fun i j => by
    have := mul_entry_bound Sy (U m) (N * μ ^ 2 / 2) 1 hSy (fun k j => U_abs_le k j) i j
    rw [card_eq] at this; simpa using this
  -- the entrywise expansion
  have hexp : l1 (U m) + (∑ a, ∑ b, S m a b * (V - U m) a b)
      + (∑ a, ∑ b, if S m a b = 0 then |(V - U m) a b| else 0) ≤ l1 V := by
    simp only [l1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have := entry_ineq a b ((V - U m) a b)
    simp only [Matrix.sub_apply, add_sub_cancel] at this ⊢
    linarith
  -- first-order term
  have hT1 : -(N * (N * μ ^ 2)) ≤ ∑ a, ∑ b, S m a b * (V - U m) a b := by
    have h1 : ∑ a, ∑ b, S m a b * (V - U m) a b = ∑ a, X a a * dd m a := by
      have : ∀ a, ∑ b, S m a b * (V - U m) a b = ((V - U m) * (S m)ᵀ) a a := fun a => by
        simp [Matrix.mul_apply, mul_comm]
      simp only [this]
      rw [hD, Matrix.mul_assoc, U_mul_S]
      simp [Matrix.mul_diagonal]
    rw [h1]
    calc -(N * (N * μ ^ 2)) = ∑ _a : Fin 7 ⊕ Fin m, -(N * μ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_eq]; ring
      _ ≤ ∑ a, X a a * dd m a := Finset.sum_le_sum fun a _ => by
          have hx : X a a = -(X * Xᵀ) a a / 2 := by have := hsym_e a a; linarith
          have hb := hXX a a
          have hd : 0 ≤ dd m a ∧ dd m a ≤ 2 := by rcases a with a | a <;> simp [dd]
          rw [hx]
          have := abs_le.1 hb
          nlinarith [hd.1, hd.2]
  -- zero-entry term
  have hZ : Zs A - N * N * (N * (N * μ ^ 2 / 2)) ≤
      ∑ a, ∑ b, if S m a b = 0 then |(V - U m) a b| else 0 := by
    have hc : N * N * (N * (N * μ ^ 2 / 2)) =
        ∑ _a : Fin 7 ⊕ Fin m, ∑ _b : Fin 7 ⊕ Fin m, N * (N * μ ^ 2 / 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_eq]; ring
    rw [hc, Zs, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have hpos : 0 ≤ N * (N * μ ^ 2 / 2) := by positivity
    split_ifs with h
    · have hX : X = A + Sy := by rw [hAdef, sub_add_cancel]
      rw [hD, hX, Matrix.add_mul, Matrix.add_apply]
      have := abs_sub_abs_le_abs_sub ((A * U m) a b + (Sy * U m) a b) (-(Sy * U m) a b)
      have h2 := hSyU a b
      rw [abs_neg] at this
      simp only [sub_neg_eq_add, add_neg_cancel_right] at this
      have h3 : |(A * U m) a b| ≤ |(A * U m) a b + (Sy * U m) a b| + |(Sy * U m) a b| := by
        have := abs_add_le ((A * U m) a b + (Sy * U m) a b) (-(Sy * U m) a b)
        simpa using this
      linarith
    · linarith
  -- skew part is large
  have hA0 : μ - N * μ ^ 2 / 2 ≤ 11 / 2 * Zs A := by
    have h1 := skew_bound A hAskew p0.1 p0.2
    have h2 : |X p0.1 p0.2| ≤ |A p0.1 p0.2| + |Sy p0.1 p0.2| := by
      have : X p0.1 p0.2 = A p0.1 p0.2 + Sy p0.1 p0.2 := by simp [hAdef]
      rw [this]; exact abs_add_le _ _
    have h3 := hSy p0.1 p0.2
    rw [← hμdef] at h2
    linarith
  -- conclusion
  have hN1 : 1 ≤ N := by linarith
  have hN2 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN1' : N ≤ N ^ 4 := by simpa using pow_le_pow_right₀ hN1 (show 1 ≤ 4 by norm_num)
  have k1 : μ * N ^ 2 ≤ 1 / 11 := le_trans (mul_le_mul_of_nonneg_left hN2 hμpos.le) hμN4
  have k2 : μ * N ≤ 1 / 11 := le_trans (mul_le_mul_of_nonneg_left hN1' hμpos.le) hμN4
  have key : μ * (N ^ 2 + N / 11 + N ^ 4 / 2) < 2 / 11 := by nlinarith
  have : 0 < -(N * (N * μ ^ 2)) + (2 / 11 * (μ - N * μ ^ 2 / 2)) - N * N * (N * (N * μ ^ 2 / 2)) := by
    nlinarith
  linarith

/-- the global minimum of the entrywise ℓ1 norm over orthogonal matrices is the dimension -/
theorem global_min {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ V : Matrix ι ι ℝ, V * Vᵀ = 1 → (Fintype.card ι : ℝ) ≤ l1 V) ∧
      (1 : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ)ᵀ = 1 ∧ l1 (1 : Matrix ι ι ℝ) = Fintype.card ι :=
  ⟨fun V hV => l1_ge_card V hV, by simp, l1_one⟩

/-! ## The headline in dimension d -/

lemma l1_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    l1 (reindex e e M) = l1 M := by
  simp only [l1, reindex_apply, submatrix_apply]
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]; simp

lemma orth_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℝ) (h : M * Mᵀ = 1) : reindex e e M * (reindex e e M)ᵀ = 1 := by
  rw [transpose_reindex, ← reindexLinearEquiv_apply (R := ℝ) (A := ℝ) e e,
    ← reindexLinearEquiv_apply (R := ℝ) (A := ℝ) e e, reindexLinearEquiv_mul, h,
    reindexLinearEquiv_one]

/-- **Headline.** For every `d ≥ 7` there is an orthogonal `d × d` matrix `Q` with entrywise
ℓ1 norm `d + 7` that is a strict local minimum of the entrywise ℓ1 norm on `O(d)`, with a
neighbourhood taken in `O(d)` itself (entrywise distance less than `δ`), while the minimum of the
entrywise ℓ1 norm over `O(d)` is `d`, attained at the identity. -/
theorem main (d : ℕ) (hd : 7 ≤ d) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q * Qᵀ = 1 ∧ l1 Q = d + 7 ∧
      (∃ δ > 0, ∀ V : Matrix (Fin d) (Fin d) ℝ, V * Vᵀ = 1 →
        (∀ i j, |V i j - Q i j| < δ) → V ≠ Q → l1 Q < l1 V) ∧
      (∀ V : Matrix (Fin d) (Fin d) ℝ, V * Vᵀ = 1 → (d : ℝ) ≤ l1 V) ∧
      l1 (1 : Matrix (Fin d) (Fin d) ℝ) = d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = 7 + m := ⟨d - 7, by omega⟩
  let e : Fin 7 ⊕ Fin m ≃ Fin (7 + m) := finSumFinEquiv
  refine ⟨reindex e e (U m), orth_reindex e _ (U_orth (m := m)), ?_, ⟨ε m, by unfold ε; positivity, ?_⟩,
    fun V hV => by simpa using l1_ge_card V hV, by simpa using l1_one (ι := Fin (7 + m))⟩
  · rw [l1_reindex, l1_U]; push_cast; ring
  · intro V hV hclose hne
    have hV' : reindex e.symm e.symm V * (reindex e.symm e.symm V)ᵀ = 1 := orth_reindex _ _ hV
    have hback : reindex e e (reindex e.symm e.symm V) = V := by ext i j; simp
    rw [l1_reindex, ← hback, l1_reindex]
    refine strict_local_min _ hV' (fun i j => ?_) (fun h => hne ?_)
    · have := hclose (e i) (e j); simpa using this
    · rw [← hback, h]

end L1O

#print axioms L1O.main
#print axioms L1O.strict_local_min
