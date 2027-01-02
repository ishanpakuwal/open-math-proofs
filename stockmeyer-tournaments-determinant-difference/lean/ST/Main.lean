import ST.Tour

open Matrix

namespace ST

def E10 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; -1, 0]

lemma A_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    A n i j = if (i : ℕ) ≠ j ∧ oddPart ((j : ℤ) - (i : ℤ)) % 4 = 1 then 1 else 0 := rfl

/-- Step 1: the bordered determinants. -/
lemma detB_sub_detC (n : ℕ) :
    det (B n) - det (C n) = det (A n + W n * E10 * (W n)ᵀ) - det (A n + W n * E01 ℤ * (W n)ᵀ) := by
  have h1 : A n - oddCol n * evenRow n = A n + W n * E10 * (W n)ᵀ := by
    ext i j
    simp [oddCol, evenRow, W, E10, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
    split_ifs <;> omega
  have h2 : A n - evenCol n * oddRow n = A n + W n * E01 ℤ * (W n)ᵀ := by
    ext i j
    simp [evenCol, oddRow, W, E01, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
    split_ifs <;> omega
  rw [B, C, det_border, det_border, h1, h2]; ring

lemma pow_even {n : ℕ} (hn : 1 ≤ n) : 2 ^ n % 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ]; omega

lemma A_rev (n : ℕ) (i j : Fin (2 ^ n)) : A n (Fin.rev i) (Fin.rev j) = A n j i := by
  have hi := i.isLt; have hj := j.isLt
  have e : ((Fin.rev j : ℕ) : ℤ) - ((Fin.rev i : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) := by
    simp only [Fin.val_rev]; omega
  rw [A_apply, A_apply, e]
  have : ((Fin.rev i : ℕ) ≠ Fin.rev j) ↔ ((j : ℕ) ≠ i) := by simp only [Fin.val_rev]; omega
  simp only [this]

/-- Step 2: reversal swaps the two perturbations. -/
lemma rev_step (n : ℕ) (hn : 1 ≤ n) :
    det (A n + W n * E10 * (W n)ᵀ) = det ((A n)ᵀ + W n * E01 ℤ * (W n)ᵀ) := by
  have hp := pow_even hn
  rw [← det_submatrix_equiv_self (Fin.revPerm)]
  congr 1
  ext i j
  have hi := i.isLt; have hj := j.isLt
  simp only [submatrix_apply, Fin.revPerm_apply, add_apply, transpose_apply, A_rev]
  simp [W, E10, E01, Matrix.mul_apply, Fin.sum_univ_two, Fin.val_rev]
  rw [A_rev]
  split_ifs <;> omega

lemma Sd_zero (n : ℕ) (hn : 1 ≤ n) : Sd (W n) (A n) = 0 := by
  have hp := pow_even hn
  unfold Sd
  rw [← det_transpose (A n + W n * E11 ℤ * (W n)ᵀ), ← det_submatrix_equiv_self (Fin.revPerm)]
  rw [sub_eq_zero]
  congr 1
  ext i j
  have hi := i.isLt; have hj := j.isLt
  simp only [submatrix_apply, Fin.revPerm_apply, add_apply, transpose_apply, A_rev]
  simp [W, E00, E11, Matrix.mul_apply, Fin.sum_univ_two, Fin.val_rev]
  rw [A_rev]
  split_ifs <;> omega

lemma Dl_eq (n : ℕ) (hn : 1 ≤ n) : det (B n) - det (C n) = Dl (W n) (A n) := by
  rw [detB_sub_detC, rev_step n hn]; rfl

end ST
