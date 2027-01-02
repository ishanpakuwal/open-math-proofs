import ST.Main

open Matrix

namespace ST

/-- odd vertices (even indices) to `inl`, even vertices to `inr`. -/
def sig (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) where
  toFun := Sum.elim (fun a => ⟨2 * a, by have := a.isLt; rw [pow_succ]; omega⟩)
    (fun a => ⟨2 * a + 1, by have := a.isLt; rw [pow_succ]; omega⟩)
  invFun := fun k => if (k : ℕ) % 2 = 0 then
      Sum.inl ⟨k / 2, by have := k.isLt; have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := (by ring); omega⟩
    else Sum.inr ⟨k / 2, by have := k.isLt; have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := (by ring); omega⟩
  left_inv := by
    intro x; rcases x with a | a <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      split_ifs with h <;> simp_all [Fin.ext_iff] <;> omega
  right_inv := by
    intro k
    simp only
    split_ifs with h <;> simp [Fin.ext_iff] <;> omega

lemma cast2 (a b : ℕ) : ((2 * b : ℕ) : ℤ) - ((2 * a : ℕ) : ℤ) = 2 * ((b : ℤ) - a) := by
  push_cast; ring

lemma A_ee (n : ℕ) (a b : Fin (2 ^ n)) (h1 h2) :
    A (n + 1) ⟨2 * a, h1⟩ ⟨2 * b, h2⟩ = A n a b := by
  rw [A_apply, A_apply]
  simp only
  by_cases hab : (a : ℕ) = b
  · simp [hab]
  · rw [cast2, oddPart_two_mul _ (by omega)]
    have : (2 * (a : ℕ) ≠ 2 * b) ↔ ((a : ℕ) ≠ b) := by omega
    simp only [this]

lemma A_oo (n : ℕ) (a b : Fin (2 ^ n)) (h1 h2) :
    A (n + 1) ⟨2 * a + 1, h1⟩ ⟨2 * b + 1, h2⟩ = A n a b := by
  rw [A_apply, A_apply]
  simp only
  have e : ((2 * b + 1 : ℕ) : ℤ) - ((2 * a + 1 : ℕ) : ℤ) = 2 * ((b : ℤ) - a) := by push_cast; ring
  by_cases hab : (a : ℕ) = b
  · simp [hab]
  · rw [e, oddPart_two_mul _ (by omega)]
    have : (2 * (a : ℕ) + 1 ≠ 2 * b + 1) ↔ ((a : ℕ) ≠ b) := by omega
    simp only [this]

lemma A_eo (n : ℕ) (a b : Fin (2 ^ n)) (h1 h2) :
    A (n + 1) ⟨2 * a, h1⟩ ⟨2 * b + 1, h2⟩ = if (a : ℕ) % 2 = (b : ℕ) % 2 then 1 else 0 := by
  rw [A_apply]; simp only
  rw [oddPart_odd _ (by push_cast; omega)]
  have h : (2 * (a : ℕ) ≠ 2 * b + 1) := by omega
  by_cases hp : (a : ℕ) % 2 = (b : ℕ) % 2
  · rw [if_pos ⟨h, by push_cast; omega⟩, if_pos hp]
  · rw [if_neg (by push_cast; omega), if_neg hp]

lemma A_oe (n : ℕ) (a b : Fin (2 ^ n)) (h1 h2) :
    A (n + 1) ⟨2 * a + 1, h1⟩ ⟨2 * b, h2⟩ = if (a : ℕ) % 2 = (b : ℕ) % 2 then 0 else 1 := by
  rw [A_apply]; simp only
  rw [oddPart_odd _ (by push_cast; omega)]
  have h : (2 * (a : ℕ) + 1 ≠ 2 * b) := by omega
  by_cases hp : (a : ℕ) % 2 = (b : ℕ) % 2
  · rw [if_neg (by push_cast; omega), if_pos hp]
  · rw [if_pos ⟨h, by push_cast; omega⟩, if_neg hp]

lemma blockT (n : ℕ) :
    ((A (n + 1))ᵀ + W (n + 1) * E01 ℤ * (W (n + 1))ᵀ).submatrix (sig n) (sig n) =
      fromBlocks (A n)ᵀ (W n * C1 ℤ * (W n)ᵀ) (W n * C0J ℤ * (W n)ᵀ) (A n)ᵀ := by
  ext x y
  rcases x with a | a <;> rcases y with b | b <;>
    simp [sig, W, E01, C1, C0J, Matrix.mul_apply, Fin.sum_univ_two, A_ee, A_oo, A_eo, A_oe] <;>
    split_ifs <;> omega

lemma blockN (n : ℕ) :
    (A (n + 1) + W (n + 1) * E01 ℤ * (W (n + 1))ᵀ).submatrix (sig n) (sig n) =
      fromBlocks (A n) (W n * C0 ℤ * (W n)ᵀ) (W n * C1J ℤ * (W n)ᵀ) (A n) := by
  ext x y
  rcases x with a | a <;> rcases y with b | b <;>
    simp [sig, W, E01, C0, C1J, Matrix.mul_apply, Fin.sum_univ_two, A_ee, A_oo, A_eo, A_oe] <;>
    split_ifs <;> omega

lemma Dl_succ (n : ℕ) : Dl (W (n + 1)) (A (n + 1)) = Dn (W n) (A n) := by
  unfold Dl Dn
  rw [← det_submatrix_equiv_self (sig n) ((A (n + 1))ᵀ + _), blockT,
    ← det_submatrix_equiv_self (sig n) (A (n + 1) + _), blockN]

lemma Dl_one : Dl (W 1) (A 1) = -1 := by
  unfold Dl
  rw [det_fin_two, det_fin_two]
  simp [A_apply, W, E01, Matrix.mul_apply, Fin.sum_univ_two, oddPart_odd]

lemma Dl_two_le (n : ℕ) (hn : 2 ≤ n) : Dl (W n) (A n) = 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Dl_succ, core, Dl_one, Sd_zero 1 le_rfl]; norm_num
  | succ k hk ih =>
    rw [Dl_succ, core, ih, Sd_zero k (by omega)]; norm_num

/-- **Dumont's observation, for all `n`.** For Stockmeyer's tournaments `B_n` and `C_n`,
`det B_n - det C_n = 1` for every `n ≥ 2`. -/
theorem stockmeyer_det_diff (n : ℕ) (hn : 2 ≤ n) : det (B n) - det (C n) = 1 := by
  rw [Dl_eq n (by omega), Dl_two_le n hn]

theorem stockmeyer_det_diff_one : det (B 1) - det (C 1) = -1 := by
  rw [Dl_eq 1 le_rfl, Dl_one]

end ST
