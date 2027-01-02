import ST.Generic

open Matrix

namespace ST

/-- `oddPart d = d / 2^k` where `2^k` is the exact power of two dividing `d` (and `oddPart 0 = 0`);
this is Stockmeyer's `odd(d)`, with sign. -/
def oddPart (d : ℤ) : ℤ := if d ≠ 0 ∧ 2 ∣ d then oddPart (d / 2) else d
termination_by d.natAbs
decreasing_by
  obtain ⟨hd, k, rfl⟩ := ‹d ≠ 0 ∧ 2 ∣ d›
  rw [Int.mul_ediv_cancel_left _ (by norm_num)]
  omega

lemma oddPart_two_mul (x : ℤ) (hx : x ≠ 0) : oddPart (2 * x) = oddPart x := by
  rw [oddPart]; rw [if_pos ⟨by omega, dvd_mul_right 2 x⟩, Int.mul_ediv_cancel_left _ (by norm_num)]

lemma oddPart_odd (d : ℤ) (hd : ¬ 2 ∣ d) : oddPart d = d := by
  rw [oddPart]; rw [if_neg (by tauto)]

/-- Stockmeyer's tournament `A_n` on the vertices `1, …, 2^n`; vertex `i + 1` is the index `i`.
There is an arc `i → j` iff `odd(j - i) ≡ 1 (mod 4)`. -/
def A (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ :=
  Matrix.of fun i j => if (i : ℕ) ≠ j ∧ oddPart ((j : ℤ) - (i : ℤ)) % 4 = 1 then 1 else 0

/-- Indicator of even vertices (as a row, index `i` is vertex `i+1`). -/
def evenRow (n : ℕ) : Matrix (Fin 1) (Fin (2 ^ n)) ℤ :=
  Matrix.of fun _ j => if (j : ℕ) % 2 = 1 then 1 else 0
def oddRow (n : ℕ) : Matrix (Fin 1) (Fin (2 ^ n)) ℤ :=
  Matrix.of fun _ j => if (j : ℕ) % 2 = 0 then 1 else 0
def evenCol (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin 1) ℤ :=
  Matrix.of fun i _ => if (i : ℕ) % 2 = 1 then 1 else 0
def oddCol (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin 1) ℤ :=
  Matrix.of fun i _ => if (i : ℕ) % 2 = 0 then 1 else 0

/-- `B_n`: vertex `0` (the index `inl 0`) dominates the even vertices and is dominated by the
odd ones. -/
def B (n : ℕ) : Matrix (Fin 1 ⊕ Fin (2 ^ n)) (Fin 1 ⊕ Fin (2 ^ n)) ℤ :=
  fromBlocks 0 (evenRow n) (oddCol n) (A n)

/-- `C_n`: vertex `0` dominates the odd vertices and is dominated by the even ones. -/
def C (n : ℕ) : Matrix (Fin 1 ⊕ Fin (2 ^ n)) (Fin 1 ⊕ Fin (2 ^ n)) ℤ :=
  fromBlocks 0 (oddRow n) (evenCol n) (A n)

/-- columns: `ε` (even vertices) and `ω` (odd vertices). -/
def W (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin 2) ℤ :=
  Matrix.of fun a k => if k = 0 then (if (a : ℕ) % 2 = 1 then 1 else 0)
    else (if (a : ℕ) % 2 = 0 then 1 else 0)

/-! Bordered determinants. -/

lemma det_border {m : Type*} [Fintype m] [DecidableEq m] (r : Matrix (Fin 1) m ℤ)
    (c : Matrix m (Fin 1) ℤ) (X : Matrix m m ℤ) :
    det (fromBlocks 0 r c X) = det (X - c * r) - det X := by
  have h := det_updateRow_add (fromBlocks 0 r c X) (Sum.inl 0)
    (fromBlocks 0 r c X (Sum.inl 0)) (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 c X (Sum.inl 0))
  have e1 : updateRow (fromBlocks 0 r c X) (Sum.inl 0)
      (fromBlocks 0 r c X (Sum.inl 0) + fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 c X (Sum.inl 0))
      = fromBlocks 1 r c X := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · obtain rfl := Fin.fin_one_eq_zero i; obtain rfl := Fin.fin_one_eq_zero j; simp [updateRow_apply]
    · obtain rfl := Fin.fin_one_eq_zero i; simp [updateRow_apply]
    · obtain rfl := Fin.fin_one_eq_zero j; simp [updateRow_apply]
    · simp [updateRow_apply]
  have e2 : updateRow (fromBlocks 0 r c X) (Sum.inl 0) (fromBlocks 0 r c X (Sum.inl 0))
      = fromBlocks 0 r c X := updateRow_eq_self _ _
  have e3 : updateRow (fromBlocks 0 r c X) (Sum.inl 0)
      (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 c X (Sum.inl 0))
      = fromBlocks 1 0 c X := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · obtain rfl := Fin.fin_one_eq_zero i; obtain rfl := Fin.fin_one_eq_zero j; simp [updateRow_apply]
    · obtain rfl := Fin.fin_one_eq_zero i; simp [updateRow_apply]
    · obtain rfl := Fin.fin_one_eq_zero j; simp [updateRow_apply]
    · simp [updateRow_apply]
  rw [e1, e2, e3, det_fromBlocks_one₁₁, det_fromBlocks_zero₁₂, det_one, one_mul] at h
  linarith

end ST
