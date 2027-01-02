import LT.TZ8

/-! # Level-one counts for GSp₄ (part 7: the singular trace-zero set `S`)

`S = {M : Mᵀ Ω M = μ Ω, M² = μ·1, tr M = 0 for some μ ≠ 0}`; in odd characteristic
`|S| = (q-1) q⁴`. -/

open Finset BigOperators Matrix

namespace TZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => Fintype.card F

/-- parametrisation of the singular trace-zero matrices -/
def psi (t : F × F × F × F × F) : Matrix (Fin 4) (Fin 4) F :=
  let x := t.1; let y := t.2.1; let z := t.2.2.1; let u := t.2.2.2.1; let v := t.2.2.2.2
  !![x, v, 0, -z; u, -x, z, 0; 0, y, x, u; -y, 0, v, -x]

def Qf (t : F × F × F × F × F) : F := t.1 * t.1 + t.2.1 * t.2.2.1 + t.2.2.2.1 * t.2.2.2.2

lemma psi_inj : Function.Injective (psi : F × F × F × F × F → _) := by
  rintro ⟨x, y, z, u, v⟩ ⟨x', y', z', u', v'⟩ h
  have h00 := congrFun (congrFun h 0) 0; have h21 := congrFun (congrFun h 2) 1
  have h12 := congrFun (congrFun h 1) 2; have h10 := congrFun (congrFun h 1) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [psi] at h00 h21 h12 h10 h01
  simp [h00, h21, h12, h10, h01]

lemma psi_sq (t : F × F × F × F × F) : psi t * psi t = Qf t • (1 : Matrix (Fin 4) (Fin 4) F) := by
  obtain ⟨x, y, z, u, v⟩ := t
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [psi, Qf, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma psi_gram (t : F × F × F × F × F) : (psi t)ᵀ * Om * psi t = Qf t • (Om : Matrix (Fin 4) (Fin 4) F) := by
  obtain ⟨x, y, z, u, v⟩ := t
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [psi, Qf, Om, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma psi_trace (t : F × F × F × F × F) : (psi t).trace = 0 := by
  obtain ⟨x, y, z, u, v⟩ := t
  simp [psi, Matrix.trace, Fin.sum_univ_four]

open scoped Classical in
noncomputable def Smu (μ : F) : Finset (Matrix (Fin 4) (Fin 4) F) :=
  univ.filter (fun M => Mᵀ * Om * M = μ • Om ∧ M * M = μ • 1 ∧ M.trace = 0)

lemma Smu_eq (h2 : (2 : F) ≠ 0) {μ : F} (hμ : μ ≠ 0) :
    Smu μ = ((univ : Finset (F × F × F × F × F)).filter (fun t => Qf t = μ)).image psi := by
  classical
  ext M
  simp only [Smu, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hg, hs, ht⟩
    -- `Mᵀ Ω = Ω M`
    have key : Mᵀ * Om = Om * M := by
      have e1 : (Mᵀ * Om * M) * M = (μ • Om) * M := by rw [hg]
      rw [Matrix.mul_assoc, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at e1
      exact smul_right_injective _ hμ e1
    have e : ∀ i j, (Mᵀ * Om : Matrix (Fin 4) (Fin 4) F) i j = (Om * M : Matrix (Fin 4) (Fin 4) F) i j :=
      fun i j => by rw [key]
    have e00 := e 0 0; have e11 := e 1 1; have e22 := e 2 2; have e33 := e 3 3
    have e01 := e 0 1; have e02 := e 0 2; have e03 := e 0 3; have e12 := e 1 2
    have e13 := e 1 3; have e23 := e 2 3
    simp [Om, Matrix.mul_apply, Fin.sum_univ_four] at e00 e11 e22 e33 e01 e02 e03 e12 e13 e23
    simp [Matrix.trace, Fin.sum_univ_four] at ht
    have h11 : M 1 1 = - M 0 0 := by
      have : (2 : F) * (M 0 0 + M 1 1) = 0 := by linear_combination ht + e02 + e13
      have := (mul_eq_zero.mp this).resolve_left h2
      linear_combination this
    have z2 : ∀ a : F, -a = a → a = 0 := fun a ha => by
      have : (2 : F) * a = 0 := by linear_combination -ha
      exact (mul_eq_zero.mp this).resolve_left h2
    have h20 := z2 _ e00
    have h31 := z2 _ e11
    have h02 := z2 _ e22.symm
    have h13 := z2 _ e33.symm
    have h22 : M 2 2 = M 0 0 := e02.symm
    have h33 : M 3 3 = - M 0 0 := by rw [← e13, h11]
    have h23 : M 2 3 = M 1 0 := e03.symm
    have h32 : M 3 2 = M 0 1 := e12.symm
    have h30 : M 3 0 = - M 2 1 := by linear_combination -e01
    have h03 : M 0 3 = - M 1 2 := by linear_combination e23
    refine ⟨(M 0 0, M 2 1, M 1 2, M 1 0, M 0 1), ?_, ?_⟩
    · have := congrFun (congrFun hg 0) 2
      simp [Om, Matrix.mul_apply, Fin.sum_univ_four, h20, h22, h30, h32, h02] at this
      simp only [Qf]
      linear_combination this
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [psi, h11, h20, h31, h02, h13, h22, h33, h23, h32, h30, h03]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by rw [psi_gram, ht], by rw [psi_sq, ht], psi_trace t⟩

lemma card_Qf_zero :
    (((univ : Finset (F × F × F × F × F)).filter (fun t => Qf t = 0)).card : ℚ) = q ^ 4 := by
  have hq : (univ : Finset (F × F × F × F × F)).filter (fun t => Qf t = 0) =
      univ.filter (fun t : F × F × F × F × F =>
        t.1 * t.1 + t.2.1 * t.2.2.1 + t.2.2.2.1 * t.2.2.2.2 = 0) :=
    Finset.filter_congr (fun t _ => Iff.rfl)
  rw [hq, card_filter]; push_cast
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ x y z : F, (∑ u : F, ∑ v : F,
      if x * x + y * z + u * v = 0 then (1:ℚ) else 0) =
      (((univ : Finset (F × F)).filter (fun r => r.1 * r.2 = -(x * x + y * z))).card : ℚ) := by
    intro x y z; rw [← M_eq]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    congr 1; apply propext; constructor <;> intro h <;> linear_combination h
  simp_rw [h1, card_mul_q, neg_eq_zero]
  -- now `∑ x y z, if x*x + y*z = 0 then 2q-1 else q-1`
  have h2 : ∀ x : F, (∑ y : F, ∑ z : F, if x * x + y * z = 0 then 2 * (q:ℚ) - 1 else q - 1) =
      (q - 1) * q ^ 2 + q * (((univ : Finset (F × F)).filter (fun r => r.1 * r.2 = -(x * x))).card : ℚ) := by
    intro x
    have : ∀ y z : F, (if x * x + y * z = 0 then 2 * (q:ℚ) - 1 else q - 1) =
        (q - 1) + q * (if y * z = -(x * x) then 1 else 0) := by
      intro y z
      by_cases h : y * z = -(x * x)
      · rw [if_pos (by linear_combination h), if_pos h]; ring
      · rw [if_neg (fun h' => h (by linear_combination h')), if_neg h]; ring
    simp_rw [this, sum_add_distrib, ← mul_sum, M_eq]
    simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  simp_rw [h2, sum_add_distrib, ← mul_sum]
  rw [sum_M (fun x => -(x * x)) (by intro x; simp)]
  simp only [sum_const, card_univ, nsmul_eq_mul]; ring

lemma card_Smu (h2 : (2 : F) ≠ 0) {μ : F} (hμ : μ ≠ 0) :
    (Smu μ).card = ((univ : Finset (F × F × F × F × F)).filter (fun t => Qf t = μ)).card := by
  rw [Smu_eq h2 hμ, card_image_of_injective _ psi_inj]

open scoped Classical in
/-- singular trace-zero elements of `GSp₄(F)`: `M² = μ·1` where `μ` is the multiplier -/
noncomputable def Sset : Finset (Matrix (Fin 4) (Fin 4) F) :=
  univ.filter (fun M => ∃ μ : F, μ ≠ 0 ∧ Mᵀ * Om * M = μ • Om ∧ M * M = μ • 1 ∧ M.trace = 0)

lemma Sset_eq : (Sset : Finset (Matrix (Fin 4) (Fin 4) F)) =
    ((univ : Finset F).filter (fun μ => μ ≠ 0)).biUnion Smu := by
  classical
  ext M; simp [Sset, Smu]

lemma Smu_disj : ((univ : Finset F).filter (fun μ => μ ≠ 0) : Set F).PairwiseDisjoint Smu := by
  intro μ _ ν _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro M hM hN
  simp only [Smu, mem_filter, mem_univ, true_and] at hM hN
  have := congrFun (congrFun (hM.1.symm.trans hN.1) 0) 2
  simp [Om] at this
  exact hne this

/-- `|S| = (q-1) q⁴` in odd characteristic -/
theorem card_Sset (h2 : (2 : F) ≠ 0) :
    ((Sset : Finset (Matrix (Fin 4) (Fin 4) F)).card : ℚ) = (q - 1) * q ^ 4 := by
  classical
  rw [Sset_eq, card_biUnion Smu_disj]; push_cast
  rw [sum_congr rfl (fun μ hμ => by rw [card_Smu h2 (mem_filter.mp hμ).2])]
  -- ∑_{μ ≠ 0} #{Q = μ} = q⁵ - #{Q = 0}
  have hall : ∑ μ : F, (((univ : Finset (F × F × F × F × F)).filter (fun t => Qf t = μ)).card : ℚ) = q ^ 5 := by
    have := card_eq_sum_card_fiberwise (f := Qf) (s := (univ : Finset (F × F × F × F × F)))
      (t := univ) (fun _ _ => mem_univ _)
    rw [card_univ] at this
    simp only [Fintype.card_prod] at this
    have h : ((q * (q * (q * (q * q))) : ℕ) : ℚ) = q ^ 5 := by push_cast; ring
    rw [← h, this]; push_cast
    apply sum_congr rfl; intro μ _; congr 2
  rw [Fintype.sum_eq_add_sum_compl 0, card_Qf_zero] at hall
  have hc : ((univ : Finset F).filter (fun μ => μ ≠ 0)) = {0}ᶜ := by ext; simp
  rw [hc]; linear_combination hall

end TZ
