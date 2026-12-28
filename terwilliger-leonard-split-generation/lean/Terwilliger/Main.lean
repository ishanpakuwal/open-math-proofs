import Terwilliger.OneSided

open Matrix Polynomial Finset

namespace Terw

variable {K : Type*} [Field K] {d : ℕ}

namespace LeonardSystem

/-- The transpose of a Leonard system is a Leonard system. -/
def transpose (Φ : LeonardSystem K d) : LeonardSystem K d where
  A := Φ.Aᵀ
  As := Φ.Asᵀ
  θ := Φ.θ
  θs := Φ.θs
  E i := (Φ.E i)ᵀ
  Es i := (Φ.Es i)ᵀ
  θ_inj := Φ.θ_inj
  θs_inj := Φ.θs_inj
  E_mul i j := by
    rw [← transpose_mul, Φ.E_mul]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  Es_mul i j := by
    rw [← transpose_mul, Φ.Es_mul]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  E_sum := by rw [← transpose_sum, Φ.E_sum, transpose_one]
  Es_sum := by rw [← transpose_sum, Φ.Es_sum, transpose_one]
  E_ne i h := Φ.E_ne i (by simpa using congrArg Matrix.transpose h)
  Es_ne i h := Φ.Es_ne i (by simpa using congrArg Matrix.transpose h)
  A_eq := by rw [Φ.A_eq, transpose_sum]; simp [transpose_smul]
  As_eq := by rw [Φ.As_eq, transpose_sum]; simp [transpose_smul]
  E_tri i j h := by
    rw [← transpose_mul, ← transpose_mul, ← mul_assoc, Φ.E_tri j i h.symm, transpose_zero]
  E_tri_ne i j h e := Φ.E_tri_ne j i h.symm (by
    rw [← transpose_mul, ← transpose_mul, ← mul_assoc] at e
    simpa using congrArg Matrix.transpose e)
  Es_tri i j h := by
    rw [← transpose_mul, ← transpose_mul, ← mul_assoc, Φ.Es_tri j i h.symm, transpose_zero]
  Es_tri_ne i j h e := Φ.Es_tri_ne j i h.symm (by
    rw [← transpose_mul, ← transpose_mul, ← mul_assoc] at e
    simpa using congrArg Matrix.transpose e)

/-- **Terwilliger's Conjecture 28.9** (math/0304077): for `0 ≤ r ≤ d`, the elements
`E*_0, ..., E*_r, E_r, ..., E_d` generate the ambient algebra. -/
theorem conjecture_28_9 (Φ : LeonardSystem K d) (r : Fin (d+1)) :
    Algebra.adjoin K (Φ.Es '' Set.Iic r ∪ Φ.E '' Set.Ici r) = ⊤ := by
  set B := Algebra.adjoin K (Φ.Es '' Set.Iic r ∪ Φ.E '' Set.Ici r) with hBdef
  have hB1 : ∀ k, k ≤ r → Φ.Es k ∈ B := fun k hk =>
    Algebra.subset_adjoin (Or.inl ⟨k, hk, rfl⟩)
  have hB2 : ∀ j, r ≤ j → Φ.E j ∈ B := fun j hj =>
    Algebra.subset_adjoin (Or.inr ⟨j, hj, rfl⟩)
  -- a vector v spanning E*_0 V
  obtain ⟨y0, hy0⟩ : ∃ y, Φ.Es 0 *ᵥ y ≠ 0 := by
    by_contra hc; push_neg at hc
    exact Φ.Es_ne 0 (ext_iff_mulVec.2 fun x => by simp [hc x])
  set v := Φ.Es 0 *ᵥ y0 with hv_def
  have hv : Φ.Es 0 *ᵥ v = v := by rw [hv_def, mulVec_mulVec, Φ.Es_mul, if_pos rfl]
  -- a vector f spanning the row space of E*_0
  obtain ⟨z0, hz0⟩ : ∃ z, (Φ.Es 0)ᵀ *ᵥ z ≠ 0 := by
    by_contra hc; push_neg at hc
    have h0 : (Φ.Es 0)ᵀ = 0 := ext_iff_mulVec.2 fun x => by simp [hc x]
    exact Φ.Es_ne 0 (by simpa using congrArg Matrix.transpose h0)
  set f := (Φ.Es 0)ᵀ *ᵥ z0 with hf_def
  have hf : (Φ.Es 0)ᵀ *ᵥ f = f := by
    rw [hf_def, mulVec_mulVec, ← transpose_mul, Φ.Es_mul, if_pos rfl]
  -- E*_0 = c • (v ⊗ f)
  have hdot : ∀ x, f ⬝ᵥ (Φ.Es 0 *ᵥ x) = f ⬝ᵥ x := by
    intro x
    have e : f ᵥ* Φ.Es 0 = (Φ.Es 0)ᵀ *ᵥ f := by rw [← vecMul_transpose, transpose_transpose]
    rw [dotProduct_mulVec, e, hf]
  have hfv : f ⬝ᵥ v ≠ 0 := by
    intro h0
    apply hz0
    funext i
    obtain ⟨a, ha⟩ := Φ.Es_sys.rank_one 0 (by rw [hv]; simpa using hy0) (Pi.single i 1)
    have := hdot (Pi.single i 1)
    rw [ha, hv, dotProduct_smul, h0, smul_zero, dotProduct_single, mul_one] at this
    exact this.symm
  have hE0 : Φ.Es 0 = (f ⬝ᵥ v)⁻¹ • vecMulVec v f := by
    apply ext_iff_mulVec.2
    intro x
    obtain ⟨a, ha⟩ := Φ.Es_sys.rank_one 0 (by rw [hv]; simpa using hy0) x
    rw [hv] at ha
    have h1 := hdot x
    rw [ha, dotProduct_smul, smul_eq_mul] at h1
    have e : vecMulVec v f *ᵥ x = (f ⬝ᵥ x) • v := by
      ext i
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [ha, smul_mulVec, e, ← h1, smul_smul]
    congr 1
    field_simp
  -- B v = V and f B = V*
  have L := Φ.left r B hB1 hB2 hv (by simpa using hy0)
  let Bt : Subalgebra K (Matrix (Fin (d+1)) (Fin (d+1)) K) :=
    { carrier := {Z | Zᵀ ∈ B}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, transpose_mul] at *; exact B.mul_mem hb ha
      one_mem' := by simp only [Set.mem_setOf_eq, transpose_one]; exact B.one_mem
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, transpose_add] at *; exact B.add_mem ha hb
      zero_mem' := by simp only [Set.mem_setOf_eq, transpose_zero]; exact B.zero_mem
      algebraMap_mem' := fun c => by
        simp only [Set.mem_setOf_eq, Algebra.algebraMap_eq_smul_one, transpose_smul,
          transpose_one]
        exact B.smul_mem B.one_mem c }
  have R := Φ.transpose.left r Bt
    (fun k hk => by show (Φ.Es k)ᵀᵀ ∈ B; rw [transpose_transpose]; exact hB1 k hk)
    (fun j hj => by show (Φ.E j)ᵀᵀ ∈ B; rw [transpose_transpose]; exact hB2 j hj)
    (v := f) hf (by simpa using hz0)
  -- every rank-one matrix lies in B
  have rk1 : ∀ p q : Fin (d+1) → K, vecMulVec p q ∈ B := by
    intro p q
    obtain ⟨X, hX, rfl⟩ := L p
    obtain ⟨Z, hZ, rfl⟩ := R q
    have hY : Zᵀ ∈ B := hZ
    have e : X * Φ.Es 0 * Zᵀ = (f ⬝ᵥ v)⁻¹ • vecMulVec (X *ᵥ v) (Z *ᵥ f) := by
      rw [hE0, mul_smul_comm, smul_mul_assoc, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
    have hm : X * Φ.Es 0 * Zᵀ ∈ B := B.mul_mem (B.mul_mem hX (hB1 0 (Fin.zero_le _))) hY
    rw [e] at hm
    have := B.smul_mem hm (f ⬝ᵥ v)
    rwa [smul_smul, mul_inv_cancel₀ hfv, one_smul] at this
  rw [eq_top_iff]
  intro M _
  rw [matrix_eq_sum_single M]
  refine B.sum_mem fun i _ => B.sum_mem fun j _ => ?_
  have : single i j (M i j) = M i j • single i j (1 : K) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [this, single_eq_single_vecMulVec_single]
  exact B.smul_mem (rk1 _ _) _

end LeonardSystem

end Terw
