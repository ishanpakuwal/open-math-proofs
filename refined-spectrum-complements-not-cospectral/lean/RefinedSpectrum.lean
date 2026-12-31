import Mathlib

/-!
# Hayat–Javaid–Koolen, Question 3.4: same refined spectra, non-cospectral complements
-/

open Matrix

namespace RefSpec

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The vectors orthogonal to the all-ones vector `j`. -/
def jPerp (n : Type*) [Fintype n] : Submodule ℝ (n → ℝ) :=
  LinearMap.ker (∑ i : n, LinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) i)

lemma mem_jPerp (v : n → ℝ) : v ∈ jPerp n ↔ (fun _ => (1 : ℝ)) ⬝ᵥ v = 0 := by
  simp [jPerp, dotProduct, LinearMap.sum_apply]

/-- The eigenspace `ξ_T(θ)`. -/
noncomputable def eig (T : Matrix n n ℝ) (θ : ℝ) : Submodule ℝ (n → ℝ) :=
  Module.End.eigenspace (Matrix.toLin' T) θ

lemma mem_eig (T : Matrix n n ℝ) (θ : ℝ) (v : n → ℝ) : v ∈ eig T θ ↔ T *ᵥ v = θ • v := by
  simp [eig, Module.End.mem_eigenspace_iff]

/-- Multiplicity `m` of `θ`. -/
noncomputable def mult (T : Matrix n n ℝ) (θ : ℝ) : ℕ := Module.finrank ℝ (eig T θ)

/-- Plain multiplicity `p = dim(ξ_T(θ) ∩ j^⊥)`. -/
noncomputable def plainMult (T : Matrix n n ℝ) (θ : ℝ) : ℕ :=
  Module.finrank ℝ (eig T θ ⊓ jPerp n : Submodule ℝ (n → ℝ))

/-- `θ` is main iff `m ≠ p`. -/
def IsMain (T : Matrix n n ℝ) (θ : ℝ) : Prop := mult T θ ≠ plainMult T θ

/-- Two matrices have the same refined spectrum: the same main eigenvalues and the same
plain eigenvalues with the same plain multiplicities. -/
def SameRefined (A B : Matrix n n ℝ) : Prop :=
  ∀ θ : ℝ, (IsMain A θ ↔ IsMain B θ) ∧ plainMult A θ = plainMult B θ

/-- Transfer: an invertible `P` with `A P = P B` and `jᵀ P = c jᵀ`, `c ≠ 0`. -/
theorem sameRefined_of_conj (A B P : Matrix n n ℝ) (c : ℝ) (hc : c ≠ 0)
    (hP : IsUnit P.det) (hAB : A * P = P * B)
    (hj : (fun _ => (1 : ℝ)) ᵥ* P = c • (fun _ => (1 : ℝ))) : SameRefined A B := by
  let _ : Invertible P := Matrix.invertibleOfIsUnitDet P hP
  set Q := P⁻¹
  have hPQ : P * Q = 1 := Matrix.mul_inv_of_invertible P
  have hQP : Q * P = 1 := Matrix.inv_mul_of_invertible P
  have hB : B = Q * A * P := by
    rw [mul_assoc, hAB, ← mul_assoc, hQP, one_mul]
  have hjQ : (fun _ => (1 : ℝ)) ᵥ* Q = c⁻¹ • (fun _ => (1 : ℝ)) := by
    have h1 : (fun _ => (1 : ℝ)) ᵥ* Q = c⁻¹ • ((c • (fun _ => (1 : ℝ))) ᵥ* Q) := by
      rw [Matrix.smul_vecMul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [h1, ← hj, Matrix.vecMul_vecMul, hPQ, Matrix.vecMul_one]
  let e : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { Matrix.toLin' P with
      invFun := fun w => Q *ᵥ w
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, hQP]
      right_inv := fun w => by simp [Matrix.mulVec_mulVec, hPQ] }
  have he : ∀ v, e v = P *ᵥ v := fun v => rfl
  have hes : ∀ w, e.symm w = Q *ᵥ w := fun w => rfl
  -- eigenspaces correspond
  have heig : ∀ θ, (eig B θ).map (e : (n → ℝ) →ₗ[ℝ] (n → ℝ)) = eig A θ := by
    intro θ
    rw [Submodule.map_equiv_eq_comap_symm]
    ext w
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, hes, mem_eig, hB]
    have hPQv : ∀ x : n → ℝ, P *ᵥ (Q *ᵥ x) = x := fun x => by
      rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPQv]
    constructor
    · intro h
      have h2 : P *ᵥ (Q *ᵥ (A *ᵥ w)) = P *ᵥ (θ • (Q *ᵥ w)) := by rw [h]
      rwa [hPQv, Matrix.mulVec_smul, hPQv] at h2
    · intro h
      rw [h, Matrix.mulVec_smul]
  have hperp : (jPerp n).map (e : (n → ℝ) →ₗ[ℝ] (n → ℝ)) = jPerp n := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext w
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, hes, mem_jPerp]
    rw [Matrix.dotProduct_mulVec, hjQ, smul_dotProduct, smul_eq_mul]
    constructor
    · intro h; exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hc)
    · intro h; rw [h, mul_zero]
  have hmult : ∀ θ, mult A θ = mult B θ := by
    intro θ
    unfold mult
    rw [← heig θ, LinearEquiv.finrank_map_eq]
  have hplain : ∀ θ, plainMult A θ = plainMult B θ := by
    intro θ
    unfold plainMult
    have : (eig B θ ⊓ jPerp n).map (e : (n → ℝ) →ₗ[ℝ] (n → ℝ)) = eig A θ ⊓ jPerp n := by
      rw [Submodule.map_equiv_eq_comap_symm, Submodule.comap_inf,
        ← Submodule.map_equiv_eq_comap_symm, ← Submodule.map_equiv_eq_comap_symm, heig, hperp]
    rw [← this, LinearEquiv.finrank_map_eq]
  intro θ
  refine ⟨?_, hplain θ⟩
  unfold IsMain
  rw [hmult θ, hplain θ]

/-! ### The two graphs -/

def e1 : Fin 6 → Fin 6 → Bool := fun a b =>
  decide ((a.val, b.val) ∈ [(0,1),(1,4),(1,5),(2,3),(2,4),(2,5),(4,5)] ∨
          (b.val, a.val) ∈ [(0,1),(1,4),(1,5),(2,3),(2,4),(2,5),(4,5)])
def e2 : Fin 6 → Fin 6 → Bool := fun a b =>
  decide ((a.val, b.val) ∈ [(0,1),(0,2),(0,3),(0,4),(0,5),(2,3),(4,5)] ∨
          (b.val, a.val) ∈ [(0,1),(0,2),(0,3),(0,4),(0,5),(2,3),(4,5)])

/-- `Γ₁`: edges 01, 14, 15, 23, 24, 25, 45. -/
def G1 : SimpleGraph (Fin 6) where
  Adj a b := e1 a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- `Γ₂`: the cone over `K₁ ∪ 2K₂`: edges 01, 02, 03, 04, 05, 23, 45. -/
def G2 : SimpleGraph (Fin 6) where
  Adj a b := e2 a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G1.Adj := fun a b => inferInstanceAs (Decidable (e1 a b = true))
instance : DecidableRel G2.Adj := fun a b => inferInstanceAs (Decidable (e2 a b = true))


def P2 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 1, -3, 3, -3, 5; 3, -1, 2, -4, 4, -4; 3, -1, -3, 3, -5, 3;
     -1, 1, 4, -2, 4, -4; -1, 1, 0, 2, -4, 6; -1, 1, 2, 0, 6, -4]

set_option maxRecDepth 100000

theorem conj_int : G1.adjMatrix ℤ * P2 = P2 * G2.adjMatrix ℤ := by decide +kernel

theorem jP_int : (fun _ => (1 : ℤ)) ᵥ* P2 = (2 : ℤ) • (fun _ => (1 : ℤ)) := by decide +kernel

theorem det_int : P2.det = -704 := by decide +kernel

theorem det_comp1 : (1 - G1ᶜ.adjMatrix ℤ).det = -3 := by decide +kernel
theorem det_comp2 : (1 - G2ᶜ.adjMatrix ℤ).det = -15 := by decide +kernel


theorem tri_comp1 : ((G1ᶜ.adjMatrix ℤ) ^ 3).trace = 12 := by decide +kernel
theorem tri_comp2 : ((G2ᶜ.adjMatrix ℤ) ^ 3).trace = 24 := by decide +kernel

/-! ### Over the reals -/

local notation "ι" => (Int.castRingHom ℝ)

lemma adj_cast (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    (G.adjMatrix ℤ).map ι = G.adjMatrix ℝ := by
  ext i j
  simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

lemma det_cast (M : Matrix (Fin 6) (Fin 6) ℤ) : (M.map ι).det = ((M.det : ℤ) : ℝ) := by
  have := (Int.castRingHom ℝ).map_det M
  simpa using this.symm

/-- **Same refined spectra.** -/
theorem same_refined : SameRefined (G1.adjMatrix ℝ) (G2.adjMatrix ℝ) := by
  refine sameRefined_of_conj _ _ (P2.map ι) 2 two_ne_zero ?_ ?_ ?_
  · rw [det_cast, det_int]; norm_num
  · rw [← adj_cast, ← adj_cast, ← Matrix.map_mul, ← Matrix.map_mul, conj_int]
  · funext i
    have := congrFun jP_int i
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply,
      one_mul, mul_one, eq_intCast] at this ⊢
    exact_mod_cast this

/-- **Complements not cospectral.** -/
theorem compl_not_cospectral : (G1ᶜ.adjMatrix ℝ).charpoly ≠ (G2ᶜ.adjMatrix ℝ).charpoly := by
  intro h
  have h1 := congrArg (Polynomial.eval 1) h
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly] at h1
  have hs : Matrix.scalar (Fin 6) (1 : ℝ) = (1 : Matrix (Fin 6) (Fin 6) ℤ).map ι := by
    ext i j; simp [Matrix.one_apply]
  rw [hs, ← adj_cast G1ᶜ, ← adj_cast G2ᶜ, ← Matrix.map_sub (⇑ι) (map_sub ι), ← Matrix.map_sub (⇑ι) (map_sub ι), det_cast,
    det_cast, det_comp1, det_comp2] at h1
  norm_num at h1

/-- **Question 3.4 of Hayat–Javaid–Koolen has a negative answer.** -/
theorem question_3_4_negative :
    ∃ Γ₁ Γ₂ : SimpleGraph (Fin 6), ∃ (_ : DecidableRel Γ₁.Adj) (_ : DecidableRel Γ₂.Adj),
      SameRefined (Γ₁.adjMatrix ℝ) (Γ₂.adjMatrix ℝ) ∧
      (Γ₁ᶜ.adjMatrix ℝ).charpoly ≠ (Γ₂ᶜ.adjMatrix ℝ).charpoly :=
  ⟨G1, G2, inferInstance, inferInstance, same_refined, compl_not_cospectral⟩

end RefSpec

#print axioms RefSpec.question_3_4_negative
