import Mathlib

/-!
# The limit of the permutation-mixture permanent
(Liang–Han, arXiv:2509.12584, Remark 2.7)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.

The local limit theorem used in the write-up is not assumed: the point probability is written as a
torus integral and its limit is computed directly (dominated convergence and a Gaussian integral).
-/

open Finset MeasureTheory Real Filter Topology Matrix

namespace PermLimit


/-! ### Part 1: the permanent as a sum over balanced maps -/

section
variable {n m : ℕ}

/-- maps `Fin n × Fin m → Fin n` hitting every value exactly `m` times -/
def Bal (n m : ℕ) : Finset (Fin n × Fin m → Fin n) := univ.filter fun f => ∀ j, #{p | f p = j} = m

/-- `A ⊗ J_m/m` -/
noncomputable def blow (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.kroneckerMap (· * ·) A (Matrix.of fun _ _ => (1/m : ℝ))

lemma card_fiber (f : Fin n × Fin m → Fin n) (hf : f ∈ Bal n m) :
    #{σ : Equiv.Perm (Fin n × Fin m) | Prod.fst ∘ σ = f} = (m.factorial)^n := by
  simp only [Bal, mem_filter, mem_univ, true_and] at hf
  have hfst : ∀ j : Fin n, #{p : Fin n × Fin m | p.1 = j} = m := by
    intro j
    have : (univ.filter fun p : Fin n × Fin m => p.1 = j) = {j} ×ˢ univ := by ext ⟨a, b⟩; simp [eq_comm]
    rw [this, card_product]; simp
  -- one permutation
  obtain ⟨σ₀, h0⟩ : ∃ σ₀ : Equiv.Perm (Fin n × Fin m), Prod.fst ∘ σ₀ = f := by
    have e : ∀ j, Nonempty ({p // f p = j} ≃ {p : Fin n × Fin m // p.1 = j}) := by
      intro j; apply Fintype.card_eq.mp
      rw [Fintype.card_subtype, Fintype.card_subtype, hf j, hfst j]
    let g : Equiv.Perm (Fin n × Fin m) :=
      (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight fun j => (e j).some).trans (Equiv.sigmaFiberEquiv Prod.fst))
    refine ⟨g, funext fun p => ?_⟩
    exact ((e (f p)).some ⟨p, rfl⟩).2
  have h1 := DomMulAct.stabilizer_card (α := Fin n × Fin m) (ι := Fin n) (f := f)
  rw [Fintype.card_subtype] at h1
  have h2 : ∀ i, Fintype.card {a // f a = i} = m := fun i => by rw [Fintype.card_subtype, hf i]
  simp_rw [h2] at h1
  rw [prod_const, card_univ, Fintype.card_fin] at h1
  rw [← h1]
  apply card_bij' (fun σ _ => σ₀⁻¹ * σ) (fun τ _ => σ₀ * τ)
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    funext p; rw [← h0]
    have e1 : σ₀ ((σ₀⁻¹ * σ) p) = σ p := by rw [← Equiv.Perm.mul_apply, mul_inv_cancel_left]
    simp only [Function.comp]
    rw [e1, show (σ p).1 = f p from congrFun hσ p, ← h0]; rfl
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    funext p
    have := congrFun hτ p
    rw [← h0] at this ⊢; simpa using this
  · intro σ _; simp
  · intro τ _; simp

lemma perm_blow (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    (blow A m).permanent = (1/m : ℝ)^(n*m) * (m.factorial)^n * ∑ f ∈ Bal n m, ∏ p, A p.1 (f p) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  have e : ∀ σ : Equiv.Perm (Fin n × Fin m), ∏ p, (blow A m)ᵀ (σ p) p = (1/m : ℝ)^(n*m) * ∏ p, A p.1 ((Prod.fst ∘ σ) p) := by
    intro σ
    simp only [blow, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, prod_mul_distrib, prod_const, Function.comp]
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  rw [sum_congr rfl fun σ _ => e σ, ← mul_sum, mul_assoc]
  congr 1
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := Bal n m) (g := fun σ : Equiv.Perm (Fin n × Fin m) => Prod.fst ∘ σ), mul_sum]
  · apply sum_congr rfl; intro f hf
    rw [sum_congr rfl (g := fun _ => ∏ p, A p.1 (f p))]
    · rw [sum_const, card_fiber f hf, nsmul_eq_mul]; push_cast; rfl
    · intro σ hσ; rw [(mem_filter.mp hσ).2]
  · intro σ _
    simp only [Bal, mem_filter, mem_univ, true_and]
    intro j
    have : (univ.filter fun p : Fin n × Fin m => (Prod.fst ∘ σ) p = j) = ({j} ×ˢ (univ : Finset (Fin m))).map σ.symm.toEmbedding := by
      ext p; simp [mem_map_equiv, Prod.ext_iff, eq_comm]
    rw [this, card_map, card_product]; simp

end

/-! ### Part 2: Gaussian integral -/

lemma gauss {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x : ι → ℝ, exp (-(x ⬝ᵥ S *ᵥ x)/2) = √(2*π)^(Fintype.card ι) / √S.det := by
  have hH := hS.isHermitian
  set U : Matrix ι ι ℝ := hH.eigenvectorUnitary.1 with hU
  set l := hH.eigenvalues with hl
  have hpos : ∀ i, 0 < l i := hS.eigenvalues_pos
  have hUU : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hsp : S = U * Matrix.diagonal l * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  have hdU : (Uᵀ).det * (Uᵀ).det = 1 := by
    have := congrArg Matrix.det hUU
    rw [Matrix.det_mul, Matrix.det_one, ← Matrix.det_transpose U] at this; exact this
  have hdne : (Uᵀ).det ≠ 0 := fun h => by rw [h] at hdU; norm_num at hdU
  have habs : |((Uᵀ).det)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.mp hdU with h | h <;> rw [h] <;> norm_num
  have hq : ∀ x : ι → ℝ, x ⬝ᵥ S *ᵥ x = ∑ i, l i * (Matrix.toLin' Uᵀ x) i^2 := by
    intro x
    rw [hsp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    apply sum_congr rfl; intro i _; ring
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdne
  rw [habs, ENNReal.ofReal_one, one_smul] at hmap
  let g : (ι → ℝ) → ℝ := fun y => ∏ i, exp (-(l i/2) * y i^2)
  have hg : Continuous g := by fun_prop
  have h1 : ∀ x, exp (-(x ⬝ᵥ S *ᵥ x)/2) = g (Matrix.toLin' Uᵀ x) := by
    intro x; rw [hq]; simp only [g]; rw [← exp_sum]; congr 1
    rw [← sum_neg_distrib, sum_div]; apply sum_congr rfl; intro i _; ring
  simp_rw [h1]
  have hcont : Continuous (Matrix.toLin' Uᵀ) := LinearMap.continuous_of_finiteDimensional _
  rw [← integral_map (μ := volume) (f := g) hcont.aemeasurable (hg.aestronglyMeasurable), hmap]
  simp only [g]
  rw [integral_fintype_prod_volume_eq_prod (fun i (y : ℝ) => exp (-(l i/2) * y^2))]
  simp_rw [integral_gaussian]
  have hdet : S.det = ∏ i, l i := by
    have := hH.det_eq_prod_eigenvalues; simpa using this
  rw [hdet, Real.sqrt_prod _ fun i _ => (hpos i).le, ← card_univ, ← prod_const, ← prod_div_distrib]
  apply prod_congr rfl; intro i _
  rw [← Real.sqrt_div (by positivity)]; congr 1; have := (hpos i).ne'; field_simp


/-! ### Part 3: the determinant -/

lemma det_bordered {N : ℕ} (L : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hr : ∀ i, ∑ j, L i j = 0) (hc : ∀ j, ∑ i, L i j = 0) :
    (L + Matrix.of fun _ _ => (1:ℝ)).det = (N+1:ℝ)^2 * (L.submatrix Fin.castSucc Fin.castSucc).det := by
  let e : Fin N ⊕ Fin 1 ≃ Fin (N+1) := finSumFinEquiv
  have el : ∀ i, e (Sum.inl i) = Fin.castSucc i := fun i => rfl
  have er : ∀ i, e (Sum.inr i) = Fin.last N := fun i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this; rfl
  set M := (L + Matrix.of fun _ _ => (1:ℝ)).submatrix e e with hM
  let T : Matrix (Fin N ⊕ Fin 1) (Fin N ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 0 (Matrix.of fun _ _ => 1) 1
  have hT : T.det = 1 := by simp [T, Matrix.det_fromBlocks_zero₁₂]
  have hlr : ∀ i, L i (Fin.last N) = - ∑ j : Fin N, L i j.castSucc := fun i => by
    have := hr i; rw [Fin.sum_univ_castSucc] at this; linarith
  have hlc : ∀ j, L (Fin.last N) j = - ∑ i : Fin N, L i.castSucc j := fun j => by
    have := hc j; rw [Fin.sum_univ_castSucc] at this; linarith
  have key : T * M * Tᵀ = Matrix.fromBlocks (L.submatrix Fin.castSucc Fin.castSucc + Matrix.of fun _ _ => 1)
      (Matrix.of fun _ _ => (N+1:ℝ)) (Matrix.of fun _ _ => (N+1:ℝ)) (Matrix.of fun _ _ => (N+1:ℝ)^2) := by
    have h1 : T * M = Matrix.fromBlocks (L.submatrix Fin.castSucc Fin.castSucc + Matrix.of fun _ _ => 1)
      (Matrix.of fun i _ => L i.castSucc (Fin.last N) + 1) (Matrix.of fun _ _ => (N+1:ℝ)) (Matrix.of fun _ _ => (N+1:ℝ)) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [T, hM, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, el, er, hlc, sum_add_distrib]
      · rw [if_pos (Subsingleton.elim i 0)]; ring
      · rw [if_pos (Subsingleton.elim i 0)]; ring
    rw [h1]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [T, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hlr, sum_add_distrib]
    · rw [if_pos (Subsingleton.elim j 0)]; ring
    · rw [if_pos (Subsingleton.elim j 0)]; ring
  have hd := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hT, one_mul, mul_one, hM, Matrix.det_submatrix_equiv_self] at hd
  rw [hd]
  have hN : (N+1:ℝ) ≠ 0 := by positivity
  have hm : (Matrix.of fun (_ _ : Fin 1) => (N+1:ℝ)^2) * (Matrix.of fun _ _ => ((N+1:ℝ)^2)⁻¹) = 1 := by
    ext i j; have : i = j := Subsingleton.elim _ _
    subst this; simp [Matrix.mul_apply]; field_simp
  let I : Invertible (Matrix.of fun (_ _ : Fin 1) => (N+1:ℝ)^2) :=
    ⟨Matrix.of fun _ _ => ((N+1:ℝ)^2)⁻¹, mul_eq_one_comm.mp hm, hm⟩
  rw [Matrix.det_fromBlocks₂₂]
  have hinv : ⅟(Matrix.of fun (_ _ : Fin 1) => (N+1:ℝ)^2) = Matrix.of fun _ _ => ((N+1:ℝ)^2)⁻¹ := rfl
  rw [hinv]
  congr 1
  · simp
  · congr 1; ext i j
    simp [Matrix.mul_apply]; field_simp; ring

/-- eigenvalues of a symmetric matrix fixing the all-ones vector only -/
lemma eigen_part {N : ℕ} {S : Matrix (Fin (N+1)) (Fin (N+1)) ℝ} (hS : S.IsHermitian)
    (h1 : S *ᵥ (fun _ => 1) = fun _ => 1) (hker : ∀ v, S *ᵥ v = v → ∃ c : ℝ, v = fun _ => c) :
    ∃ k₀, hS.eigenvalues k₀ = 1 ∧ (∀ k ≠ k₀, hS.eigenvalues k ≠ 1) ∧
      (1 - S + Matrix.of fun _ _ => (1:ℝ)).det = (N+1:ℝ) * ∏ k ∈ univ.erase k₀, (1 - hS.eigenvalues k) := by
  let v : Fin (N+1) → Fin (N+1) → ℝ := fun k => ⇑(hS.eigenvectorBasis k)
  have hv : ∀ k, S *ᵥ v k = hS.eigenvalues k • v k := fun k => hS.mulVec_eigenvectorBasis k
  let U : Matrix (Fin (N+1)) (Fin (N+1)) ℝ := Matrix.of fun i k => v k i
  have hUe : U = hS.eigenvectorUnitary.1 := by ext i k; rfl
  have hUU : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.2
    rw [hUe]; simpa [Matrix.star_eq_conjTranspose] using this
  have hUU' : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  have horth : ∀ j k, v j ⬝ᵥ v k = if j = k then 1 else 0 := by
    intro j k; have := congrFun (congrFun hUU' j) k
    rw [Matrix.one_apply] at this; rw [← this]; rfl
  have hsum : ∀ k, hS.eigenvalues k ≠ 1 → ∑ i, v k i = 0 := by
    intro k hk
    have e1 : (fun _ => (1:ℝ)) ⬝ᵥ (S *ᵥ v k) = (fun _ => (1:ℝ)) ⬝ᵥ v k := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have : Sᵀ = S := by have := hS.eq; simpa using this
      rw [this, h1]
    rw [hv, dotProduct_smul, smul_eq_mul] at e1
    have e2 : (fun _ => (1:ℝ)) ⬝ᵥ v k = ∑ i, v k i := by simp [dotProduct]
    rw [e2] at e1
    have : (hS.eigenvalues k - 1) * ∑ i, v k i = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hk)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, hS.eigenvalues k₀ = 1 := by
    by_contra hcon; push Not at hcon
    have h0 : Uᵀ *ᵥ (fun _ => (1:ℝ)) = 0 := by
      funext k; rw [Matrix.mulVec]; simp only [dotProduct, mul_one, Pi.zero_apply]; exact hsum k (hcon k)
    have h2 : (fun _ => (1:ℝ)) = (0 : Fin (N+1) → ℝ) := by
      rw [← Matrix.one_mulVec (fun _ => (1:ℝ)), ← hUU, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have := congrFun h2 0; simp at this
  obtain ⟨c, hc⟩ := hker (v k₀) (by rw [hv, hk₀, one_smul])
  have huniq : ∀ k ≠ k₀, hS.eigenvalues k ≠ 1 := by
    intro k hk hcon
    obtain ⟨c', hc'⟩ := hker (v k) (by rw [hv, hcon, one_smul])
    have a1 := horth k k₀; have a2 := horth k k; have a3 := horth k₀ k₀
    rw [if_neg hk, hc, hc'] at a1; rw [if_pos rfl, hc'] at a2; rw [if_pos rfl, hc] at a3
    simp [dotProduct] at a1 a2 a3
    have : ((N:ℝ)+1) ≠ 0 := by positivity
    rcases a1 with h | h
    · exact this h
    · rcases h with h | h <;> simp [h] at a2 a3
  refine ⟨k₀, hk₀, huniq, ?_⟩
  let μ : Fin (N+1) → ℝ := fun k => if k = k₀ then (N+1:ℝ) else 1 - hS.eigenvalues k
  have hmu : (1 - S + Matrix.of fun _ _ => (1:ℝ)) * U = U * Matrix.diagonal μ := by
    ext i k
    rw [Matrix.mul_diagonal]
    change ((1 - S + Matrix.of fun _ _ => (1:ℝ)) *ᵥ v k) i = v k i * μ k
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hv]
    have e : ((Matrix.of fun (_ _ : Fin (N+1)) => (1:ℝ)) *ᵥ v k) i = ∑ i, v k i := by simp [Matrix.mulVec, dotProduct]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e, μ]
    by_cases h : k = k₀
    · subst h; rw [if_pos rfl, hk₀, hc]; simp; ring
    · rw [if_neg h, hsum k (huniq k h)]; ring
  have hd := congrArg Matrix.det hmu
  have hUd : U.det ≠ 0 := by
    intro h; have := congrArg Matrix.det hUU; rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this; norm_num at this
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at hd
  rw [mul_left_cancel₀ hUd hd, Matrix.det_diagonal, ← mul_prod_erase univ μ (mem_univ k₀)]
  congr 1
  · simp [μ]
  · apply prod_congr rfl; intro k hk; simp only [μ]; rw [if_neg (ne_of_mem_erase hk)]

/-! ### Part 4: the sum as a torus integral -/

/-- the angles `(t_1, …, t_N, 0)` -/
noncomputable def ang {N : ℕ} (t : Fin N → ℝ) : Fin (N+1) → ℝ := Fin.snoc (α := fun _ => ℝ) t 0

@[simp] lemma ang_castSucc {N : ℕ} (t : Fin N → ℝ) (j : Fin N) : ang t j.castSucc = t j := by simp [ang]
@[simp] lemma ang_last {N : ℕ} (t : Fin N → ℝ) : ang t (Fin.last N) = 0 := by simp [ang]

lemma ang_smul {N : ℕ} (s : ℝ) (t : Fin N → ℝ) : ang (s • t) = s • ang t := by
  funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

lemma ang_cont {N : ℕ} (j : Fin (N+1)) : Continuous fun t : Fin N → ℝ => ang t j := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [ang_last]; exact continuous_const
  · simp only [ang_castSucc]; exact continuous_apply j

noncomputable def mu {N : ℕ} (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (i : Fin (N+1)) (t : Fin N → ℝ) : ℝ := ∑ j, A i j * ang t j

/-- centred characteristic function of row `i` -/
noncomputable def psi {N : ℕ} (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (i : Fin (N+1)) (t : Fin N → ℝ) : ℂ :=
  ∑ j, (A i j : ℂ) * Complex.exp (((ang t j - mu A i t : ℝ) : ℂ) * Complex.I)

lemma mu_cont {N : ℕ} (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (i) : Continuous (mu A i) := by
  unfold mu; exact continuous_finsetSum _ fun j _ => continuous_const.mul (ang_cont j)

lemma psi_cont {N : ℕ} (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (i) : Continuous (psi A i) := by
  unfold psi
  refine continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact (Complex.continuous_ofReal.comp ((ang_cont j).sub (mu_cont A i))).mul continuous_const

noncomputable def box (N : ℕ) : Set (Fin N → ℝ) := Set.pi Set.univ fun _ => Set.Ioc (-π) π

lemma fourier1 (k : ℤ) : ∫ t in Set.Ioc (-π) π, Complex.exp ((k:ℂ) * t * Complex.I) = if k = 0 then (2*π : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  split_ifs with h
  · subst h; simp; ring
  · have hk : (k:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e : ∀ t : ℝ, (k:ℂ) * t * Complex.I = (k * Complex.I) * t := fun t => by ring
    simp_rw [e]
    rw [integral_exp_mul_complex hk]
    have : Complex.exp (k * Complex.I * (π:ℝ)) = Complex.exp (k * Complex.I * ((-π:ℝ):ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    rw [this, sub_self, zero_div]

lemma torus {N : ℕ} (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hc : ∀ j, ∑ i, A i j = 1) (m : ℕ) :
    ∫ t in box N, ∏ i, psi A i t ^ m = ((2*π)^N * ∑ f ∈ Bal (N+1) m, ∏ p, A p.1 (f p) : ℝ) := by
  let cnt : (Fin (N+1) × Fin m → Fin (N+1)) → Fin (N+1) → ℕ := fun f j => #{p | f p = j}
  have hexp : ∀ t, ∏ i, psi A i t ^ m = ∑ f : Fin (N+1) × Fin m → Fin (N+1),
      ((∏ p, A p.1 (f p) : ℝ) : ℂ) * ∏ j : Fin N, Complex.exp ((((cnt f j.castSucc : ℤ) - m : ℤ) : ℂ) * t j * Complex.I) := by
    intro t
    have e1 : ∏ i, psi A i t ^ m = ∏ p : Fin (N+1) × Fin m, psi A p.1 t := by
      rw [Fintype.prod_prod_type]; simp
    rw [e1]; unfold psi
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    apply sum_congr rfl; intro f _
    rw [prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum, ← Complex.exp_sum]
    congr 2
    rw [← sum_mul, ← sum_mul, ← Complex.ofReal_sum]
    congr 1
    have e2 : ∑ p : Fin (N+1) × Fin m, (ang t (f p) - mu A p.1 t) = ∑ j : Fin N, ((cnt f j.castSucc : ℝ) - m) * t j := by
      rw [sum_sub_distrib]
      have a1 : ∑ p, ang t (f p) = ∑ j, (cnt f j : ℝ) * ang t j := by
        rw [← sum_fiberwise (s := univ) (g := f)]
        apply sum_congr rfl; intro j _
        rw [sum_congr rfl (g := fun _ => ang t j) (fun p hp => by rw [(mem_filter.mp hp).2]), sum_const, nsmul_eq_mul]
      have a2 : ∑ p : Fin (N+1) × Fin m, mu A p.1 t = m * ∑ j, ang t j := by
        rw [Fintype.sum_prod_type]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_sum]; congr 1
        unfold mu; rw [sum_comm]; apply sum_congr rfl; intro j _
        rw [← sum_mul, hc, one_mul]
      rw [a1, a2, mul_sum, ← sum_sub_distrib, Fin.sum_univ_castSucc]
      simp only [ang_castSucc, ang_last, mul_zero, sub_zero, add_zero]
      apply sum_congr rfl; intro j _; ring
    rw [e2]; push_cast; rfl
  simp_rw [hexp]
  have hbox : (volume.restrict (box N) : Measure (Fin N → ℝ)) = Measure.pi fun _ => volume.restrict (Set.Ioc (-π) π) := by
    rw [box, volume_pi, Measure.restrict_pi_pi]
  have hI : ∀ f : Fin (N+1) × Fin m → Fin (N+1), ∫ t in box N, ∏ j : Fin N, Complex.exp ((((cnt f j.castSucc : ℤ) - m : ℤ) : ℂ) * t j * Complex.I)
      = if f ∈ Bal (N+1) m then (2*π:ℂ)^N else 0 := by
    intro f
    rw [hbox, integral_fintype_prod_eq_prod (fun (j : Fin N) (s : ℝ) => Complex.exp ((((cnt f j.castSucc : ℤ) - m : ℤ) : ℂ) * s * Complex.I))]
    simp_rw [fourier1]
    split_ifs with h
    · have : ∀ j, cnt f j = m := by simpa [Bal] using h
      simp [this]
    · by_contra hne
      apply h
      have h2 : ∀ j : Fin N, cnt f j.castSucc = m := by
        intro j; by_contra hj
        apply hne; apply prod_eq_zero (mem_univ j); rw [if_neg]; omega
      have h3 : ∑ j, cnt f j = (N+1) * m := by
        have := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))
        rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this; exact this.symm
      rw [Fin.sum_univ_castSucc, sum_congr rfl fun j _ => h2 j] at h3
      simp at h3
      have h4 : cnt f (Fin.last N) = m := by linarith
      simp only [Bal, mem_filter, mem_univ, true_and]
      intro j; exact Fin.lastCases h4 h2 j
  have hfin : IsFiniteMeasure (volume.restrict (box N)) := by
    rw [hbox]; infer_instance
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, hI, mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter, ← sum_mul]; push_cast; ring
  · intro f _
    apply Integrable.const_mul
    apply Integrable.of_bound (C := 1)
    · apply Continuous.aestronglyMeasurable; fun_prop
    · refine ae_of_all _ fun t => ?_
      rw [norm_prod]; apply le_of_eq; apply prod_eq_one; intro j _
      have : (((cnt f j.castSucc : ℤ) - m : ℤ) : ℂ) * t j * Complex.I = ((((cnt f j.castSucc : ℤ) - m : ℤ) * t j : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]

/-! ### Part 5: the limit of the integral -/

noncomputable def var {N : ℕ} (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (i : Fin (N+1)) (t : Fin N → ℝ) : ℝ :=
  ∑ j, A i j * (ang t j - mu A i t)^2

lemma mu_smul {N : ℕ} (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (i) (s : ℝ) (t : Fin N → ℝ) : mu A i (s • t) = s * mu A i t := by
  unfold mu; rw [ang_smul, mul_sum]; apply sum_congr rfl; intro j _; simp; ring

/-- second-order expansion of `psi` at 0 -/
lemma psi_expand {N : ℕ} (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hr : ∀ i, ∑ j, A i j = 1) (i) (x : Fin N → ℝ) :
    Tendsto (fun m : ℕ => (m:ℂ) * (psi A i ((√m)⁻¹ • x) - 1)) atTop (𝓝 (-(var A i x)/2 : ℝ)) := by
  let d : Fin (N+1) → ℝ := fun j => ang x j - mu A i x
  have hd0 : ∑ j, A i j * d j = 0 := by
    simp only [d, mul_sub, sum_sub_distrib, ← sum_mul, hr]; simp [mu]
  -- termwise
  have hterm : ∀ j, Tendsto (fun m : ℕ => (m:ℂ) * (Complex.exp ((((√m)⁻¹ * d j : ℝ):ℂ) * Complex.I) - 1 - (((√m)⁻¹ * d j : ℝ):ℂ) * Complex.I)) atTop (𝓝 (-(d j)^2/2 : ℝ)) := by
    intro j
    have hs : Tendsto (fun m : ℕ => (√(m:ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hbd : Tendsto (fun m : ℕ => (√(m:ℝ))⁻¹ * (|d j|^3 * exp ((√(m:ℝ))⁻¹ * |d j|))) atTop (𝓝 0) := by
      have : Tendsto (fun m : ℕ => (√(m:ℝ))⁻¹ * (|d j|^3 * exp ((√(m:ℝ))⁻¹ * |d j|))) atTop (𝓝 (0 * (|d j|^3 * exp (0 * |d j|)))) :=
        hs.mul (tendsto_const_nhds.mul ((continuous_exp.tendsto _).comp (hs.mul_const _)))
      simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hbd
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have hsq : √(m:ℝ) * √m = m := Real.mul_self_sqrt hm0.le
    have hsp : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hm0
    set s := (√(m:ℝ))⁻¹ with hsdef
    have hs0 : 0 < s := inv_pos.mpr hsp
    have hms : (m:ℝ) * s^2 = 1 := by rw [hsdef, inv_pow, sq, hsq]; field_simp
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (((s * d j : ℝ):ℂ) * Complex.I) 3
    have hn : ‖((s * d j : ℝ):ℂ) * Complex.I‖ = s * |d j| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
    rw [hn] at h
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, Nat.factorial] at h
    have e : (m:ℂ) * (Complex.exp (((s * d j : ℝ):ℂ) * Complex.I) - 1 - ((s * d j : ℝ):ℂ) * Complex.I) - ((-(d j)^2/2 : ℝ):ℂ)
        = m * (Complex.exp (((s * d j : ℝ):ℂ) * Complex.I) - (0 + 1/((1:ℕ):ℂ) + ((s * d j : ℝ):ℂ) * Complex.I/(((0+1)*1:ℕ):ℂ) + (((s * d j : ℝ):ℂ) * Complex.I)^2/(((1+1)*((0+1)*1):ℕ):ℂ))) := by
      have hmsC : (m:ℂ) * (s:ℂ)^2 = 1 := by exact_mod_cast hms
      rw [mul_pow, Complex.I_sq]; push_cast
      linear_combination (-(d j:ℂ)^2/2) * hmsC
    rw [e, norm_mul, Complex.norm_natCast]
    calc (m:ℝ) * _ ≤ m * ((s * |d j|)^3 * exp (s * |d j|)) := mul_le_mul_of_nonneg_left h hm0.le
      _ = (m * s^2) * (s * (|d j|^3 * exp (s * |d j|))) := by ring
      _ = _ := by rw [hms, one_mul]
  have hsum := tendsto_finsetSum univ fun j _ => (hterm j).const_mul (A i j : ℂ)
  have elim : ∑ j, (A i j : ℂ) * ((-(d j)^2/2 : ℝ):ℂ) = ((-(var A i x)/2 : ℝ):ℂ) := by
    rw [← Complex.ofReal_inj.mpr (show ∑ j, A i j * (-(d j)^2/2) = -(var A i x)/2 by
      unfold var; rw [← sum_neg_distrib, sum_div]; apply sum_congr rfl; intro j _; simp only [d]; ring)]
    push_cast; rfl
  rw [elim] at hsum
  refine hsum.congr fun m => ?_
  have hr' : ∑ j, (A i j : ℂ) = 1 := by exact_mod_cast hr i
  have hd0' : ∑ j, (A i j : ℂ) * (d j : ℂ) = 0 := by exact_mod_cast hd0
  have e1 : ∀ j, ang ((√(m:ℝ))⁻¹ • x) j - mu A i ((√(m:ℝ))⁻¹ • x) = (√(m:ℝ))⁻¹ * d j := by
    intro j; rw [mu_smul, ang_smul]; simp [d]; ring
  unfold psi
  simp_rw [e1]
  have e2 : ∑ j, (A i j : ℂ) * (((√(m:ℝ))⁻¹ * d j : ℝ):ℂ) * Complex.I = 0 := by
    have : ∀ j, (A i j : ℂ) * (((√(m:ℝ))⁻¹ * d j : ℝ):ℂ) * Complex.I = (((√(m:ℝ))⁻¹ : ℝ):ℂ) * Complex.I * ((A i j : ℂ) * (d j : ℂ)) := by
      intro j; push_cast; ring
    simp_rw [this]; rw [← mul_sum, hd0', mul_zero]
  have e3 : ∀ j, (A i j : ℂ) * ((m:ℂ) * (Complex.exp ((((√(m:ℝ))⁻¹ * d j : ℝ):ℂ) * Complex.I) - 1 - (((√(m:ℝ))⁻¹ * d j : ℝ):ℂ) * Complex.I))
      = (m:ℂ) * ((A i j : ℂ) * Complex.exp ((((√(m:ℝ))⁻¹ * d j : ℝ):ℂ) * Complex.I) - (A i j : ℂ) - (A i j : ℂ) * (((√(m:ℝ))⁻¹ * d j : ℝ):ℂ) * Complex.I) := fun j => by ring
  simp_rw [e3]
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, e2, hr', sub_zero]

/-- Gaussian domination on the box -/
lemma psi_bound {N : ℕ} (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hr : ∀ i, ∑ j, A i j = 1) {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ i j, δ ≤ A i j) (i) (k : Fin N) {t : Fin N → ℝ} (ht : |t k| ≤ π) : ‖psi A i t‖ ≤ exp (-(δ/π^2) * t k^2) := by
  have h1 : ‖psi A i t‖ = ‖∑ j, (A i j : ℂ) * Complex.exp ((ang t j : ℂ) * Complex.I)‖ := by
    have : psi A i t = Complex.exp (((-mu A i t : ℝ):ℂ) * Complex.I) * ∑ j, (A i j : ℂ) * Complex.exp ((ang t j : ℂ) * Complex.I) := by
      unfold psi; rw [mul_sum]; apply sum_congr rfl; intro j _
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [h1]
  have hne : k.castSucc ≠ Fin.last N := (Fin.castSucc_lt_last k).ne
  -- subtract δ from the entries k and last
  let B : Fin (N+1) → ℝ := fun j => A i j - (if j = k.castSucc then δ else 0) - (if j = Fin.last N then δ else 0)
  have hB : ∀ j, 0 ≤ B j := by
    intro j; simp only [B]
    split_ifs with h h' h'
    · exact absurd (h.symm.trans h') hne
    · linarith [hA i j]
    · linarith [hA i j]
    · linarith [hA i j]
  have hBs : ∑ j, B j = 1 - 2*δ := by
    simp only [B, sum_sub_distrib, hr, sum_ite_eq', mem_univ, if_true]; ring
  have hsplit : ∑ j, (A i j : ℂ) * Complex.exp ((ang t j : ℂ) * Complex.I) =
      ∑ j, (B j : ℂ) * Complex.exp ((ang t j : ℂ) * Complex.I) + (δ:ℂ) * (Complex.exp ((t k : ℂ) * Complex.I) + 1) := by
    have : ∀ j, (A i j : ℂ) * Complex.exp ((ang t j : ℂ) * Complex.I) = (B j : ℂ) * Complex.exp ((ang t j : ℂ) * Complex.I)
        + (if j = k.castSucc then (δ:ℂ) * Complex.exp ((ang t j : ℂ) * Complex.I) else 0) + (if j = Fin.last N then (δ:ℂ) * Complex.exp ((ang t j : ℂ) * Complex.I) else 0) := by
      intro j; simp only [B]; split_ifs <;> push_cast <;> ring
    simp_rw [this]
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _), ang_castSucc, ang_last]
    simp; ring
  have hcos : ‖Complex.exp ((t k : ℂ) * Complex.I) + 1‖ = 2 * cos (t k / 2) := by
    have : Complex.exp ((t k : ℂ) * Complex.I) + 1 = Complex.exp (((t k/2 : ℝ):ℂ) * Complex.I) * ((2 * cos (t k/2) : ℝ):ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
      have e1 : Complex.exp ((t k : ℂ) * Complex.I) = Complex.exp (((t k/2 : ℝ):ℂ) * Complex.I) * Complex.exp (((t k/2 : ℝ):ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : Complex.exp (((t k/2 : ℝ):ℂ) * Complex.I) * Complex.exp (-((t k/2 : ℝ):ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      rw [e1]; push_cast at e2 ⊢; linear_combination -e2
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have := abs_le.mp ht
    exact mul_nonneg (by norm_num) (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have hc2 : cos (t k/2) ≤ 1 - 2/π^2 * (t k/2)^2 := by
    apply Real.cos_le_one_sub_mul_cos_sq
    rw [abs_div, abs_two]; linarith [abs_nonneg (t k)]
  rw [hsplit]
  have hbig : ‖∑ j, (B j : ℂ) * Complex.exp ((ang t j : ℂ) * Complex.I)‖ ≤ 1 - 2*δ := by
    rw [← hBs]; refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hB j)]
  calc _ ≤ (1 - 2*δ) + δ * (2 * cos (t k/2)) := by
        refine (norm_add_le _ _).trans (add_le_add hbig ?_)
        rw [norm_mul, hcos, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    _ ≤ -(δ/π^2) * t k^2 + 1 := by
        have := mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ 2*δ)
        have e : 2*δ*(1 - 2/π^2 * (t k/2)^2) = 2*δ - (δ/π^2) * t k^2 := by ring
        rw [e] at this; linarith
    _ ≤ _ := add_one_le_exp _

lemma psi_le_one {N : ℕ} (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hr : ∀ i, ∑ j, A i j = 1) (hA : ∀ i j, 0 < A i j) (i) (t : Fin N → ℝ) :
    ‖psi A i t‖ ≤ 1 := by
  rw [← hr i]; unfold psi
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hA i j)]

/-- rescaled integrals converge to the Gaussian integral -/
lemma integral_limit {N : ℕ} (hN : 1 ≤ N) (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hr : ∀ i, ∑ j, A i j = 1) (hA : ∀ i j, 0 < A i j) :
    Tendsto (fun m : ℕ => ((√m)^N : ℝ) * ∫ t in box N, ∏ i, psi A i t ^ m) atTop
      (𝓝 (∫ x : Fin N → ℝ, ((exp (-(∑ i, var A i x)/2) : ℝ) : ℂ))) := by
  classical
  obtain ⟨δ, hδ, hδA⟩ : ∃ δ > 0, ∀ i j, δ ≤ A i j := by
    obtain ⟨p, _, hp⟩ := exists_min_image (univ : Finset (Fin (N+1) × Fin (N+1))) (fun p => A p.1 p.2) ⟨(0,0), mem_univ _⟩
    exact ⟨A p.1 p.2, hA _ _, fun i j => hp (i,j) (mem_univ _)⟩
  have hbm : MeasurableSet (box N) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  let F : ℕ → (Fin N → ℝ) → ℂ := fun m x => (box N).indicator (fun t => ∏ i, psi A i t ^ m) ((√(m:ℝ))⁻¹ • x)
  set c := δ/π^2/N with hc
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hc0 : 0 < c := by positivity
  have hF : ∀ᶠ m : ℕ in atTop, ∫ x, F m x = ((√m)^N : ℝ) * ∫ t in box N, ∏ i, psi A i t ^ m := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    simp only [F]
    rw [Measure.integral_comp_smul volume (fun t => (box N).indicator (fun t => ∏ i, psi A i t ^ m) t), integral_indicator hbm, Complex.real_smul]
    congr 2
    rw [Module.finrank_fin_fun, inv_pow, inv_inv, abs_of_pos (by positivity)]
  refine Tendsto.congr' hF ?_
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ∏ k, exp (-c * x k^2))
  · refine Eventually.of_forall fun m => ?_
    have h1 : Measurable ((box N).indicator (fun t => ∏ i, psi A i t ^ m)) :=
      (continuous_finsetProd _ fun i _ => (psi_cont A i).pow m).measurable.indicator hbm
    exact (h1.comp (measurable_const_smul _)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with m hm
    refine ae_of_all _ fun x => ?_
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    simp only [F]
    by_cases hx : (√(m:ℝ))⁻¹ • x ∈ box N
    · rw [Set.indicator_of_mem hx]
      obtain ⟨k, _, hk⟩ : ∃ k ∈ (univ : Finset (Fin N)), (∑ k, x k^2)/N ≤ x k^2 := by
        apply exists_le_of_sum_le ⟨⟨0, hN⟩, mem_univ _⟩
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; exact le_rfl
      have hb := hx k (Set.mem_univ k)
      have hb2 := psi_bound A hr hδ hδA 0 k (t := (√(m:ℝ))⁻¹ • x) (abs_le.mpr ⟨hb.1.le, hb.2⟩)
      rw [norm_prod, Fin.prod_univ_succ]
      calc _ ≤ ‖psi A 0 ((√(m:ℝ))⁻¹ • x) ^ m‖ * 1 := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _); intro i _
            rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (psi_le_one A hr hA _ _)
        _ ≤ (exp (-(δ/π^2) * ((√(m:ℝ))⁻¹ • x) k^2))^m := by
            rw [mul_one, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb2 m
        _ = exp (-(δ/π^2) * x k^2) := by
            rw [← exp_nat_mul]; congr 1
            rw [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hm0.le]; field_simp
        _ ≤ _ := by
            rw [← exp_sum, exp_le_exp, ← mul_sum, hc]
            have := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ δ/π^2)
            have e : -(δ/π^2/N) * ∑ k, x k^2 = -(δ/π^2 * ((∑ k, x k^2)/N)) := by ring
            rw [e]; linarith
    · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
  · exact Integrable.fintype_prod (f := fun (_ : Fin N) (y : ℝ) => exp (-c * y^2)) fun _ => integrable_exp_neg_mul_sq hc0
  · refine ae_of_all _ fun x => ?_
    have hin : ∀ᶠ m : ℕ in atTop, (√(m:ℝ))⁻¹ • x ∈ box N := by
      have hs : Tendsto (fun m : ℕ => (√(m:ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have : ∀ k, ∀ᶠ m : ℕ in atTop, ((√(m:ℝ))⁻¹ • x) k ∈ Set.Ioc (-π) π := by
        intro k
        have h1 : Tendsto (fun m : ℕ => ((√(m:ℝ))⁻¹ • x) k) atTop (𝓝 0) := by simpa using hs.mul_const (x k)
        exact h1.eventually (Ioc_mem_nhds (by linarith [pi_pos]) pi_pos)
      filter_upwards [eventually_all.mpr this] with m hm k _ using hm k
    have hlim : Tendsto (fun m : ℕ => ∏ i, psi A i ((√(m:ℝ))⁻¹ • x) ^ m) atTop (𝓝 (∏ i, Complex.exp ((-(var A i x)/2 : ℝ):ℂ))) := by
      apply tendsto_finsetProd; intro i _
      have := Complex.tendsto_one_add_pow_exp_of_tendsto (psi_expand A hr i x)
      simpa using this
    have e : ((exp (-(∑ i, var A i x)/2) : ℝ) : ℂ) = ∏ i, Complex.exp ((-(var A i x)/2 : ℝ):ℂ) := by
      rw [← Complex.exp_sum, Complex.ofReal_exp]; congr 1; rw [← Complex.ofReal_sum]; congr 1
      rw [← sum_neg_distrib, sum_div]
    rw [e]
    refine hlim.congr' ?_
    filter_upwards [hin] with m hm
    simp only [F]; rw [Set.indicator_of_mem hm]

/-! ### Part 6: assembly -/

section
variable {N : ℕ} {A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ}

lemma quad (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) (v : Fin (N+1) → ℝ) :
    ∑ i, ∑ j, A i j * (v j - (A *ᵥ v) i)^2 = v ⬝ᵥ (1 - Aᵀ * A) *ᵥ v := by
  have h1 : ∀ i, ∑ j, A i j * (v j - (A *ᵥ v) i)^2 = ∑ j, A i j * v j^2 - (A *ᵥ v) i^2 := by
    intro i
    have e : ∀ j, A i j * (v j - (A *ᵥ v) i)^2 = A i j * v j^2 - 2 * (A *ᵥ v) i * (A i j * v j) + (A *ᵥ v) i^2 * A i j := fun j => by ring
    simp_rw [e]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hr]
    have : ∑ j, A i j * v j = (A *ᵥ v) i := rfl
    rw [this]; ring
  simp_rw [h1]
  rw [sum_sub_distrib, sum_comm, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec v Aᵀ, Matrix.vecMul_transpose]
  congr 1
  · simp only [dotProduct]; apply sum_congr rfl; intro j _; rw [← sum_mul, hc]; ring
  · simp only [dotProduct]; apply sum_congr rfl; intro j _; ring

lemma quad_zero (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) (hA : ∀ i j, 0 < A i j) {v : Fin (N+1) → ℝ}
    (h : v ⬝ᵥ (1 - Aᵀ * A) *ᵥ v ≤ 0) : ∃ c : ℝ, v = fun _ => c := by
  rw [← quad hr hc] at h
  have h0 : ∀ i j, 0 ≤ A i j * (v j - (A *ᵥ v) i)^2 := fun i j => mul_nonneg (hA i j).le (sq_nonneg _)
  have h1 := le_antisymm h (sum_nonneg fun i _ => sum_nonneg fun j _ => h0 i j)
  have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => h0 i j).mp h1 0 (mem_univ _)
  refine ⟨(A *ᵥ v) 0, funext fun j => ?_⟩
  have h3 := (sum_eq_zero_iff_of_nonneg fun j _ => h0 0 j).mp h2 j (mem_univ _)
  have h4 := (mul_eq_zero.mp h3).resolve_left (hA 0 j).ne'
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)

lemma quad_nonneg (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) (hA : ∀ i j, 0 < A i j) (v : Fin (N+1) → ℝ) :
    0 ≤ v ⬝ᵥ (1 - Aᵀ * A) *ᵥ v := by
  rw [← quad hr hc]; exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hA i j).le (sq_nonneg _)

lemma herm (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) : (Aᵀ * A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **Theorem.** `A` doubly stochastic of size `n = N+1 ≥ 2` with positive entries. The eigenvalues of
`AᵀA` (the squared singular values `σ_k²`) are 1, once, and otherwise lie in `[0,1)`, and
`(mn)^{mn}/(mn)! · Perm(A ⊗ J_m/m) → ∏_{k ≥ 2} (1 - σ_k²)^{-1/2}`. -/
theorem permanent_limit (hN : 1 ≤ N) (hA : ∀ i j, 0 < A i j) (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) :
    ∃ k₀, (herm A).eigenvalues k₀ = 1 ∧ (∀ k ≠ k₀, 0 ≤ (herm A).eigenvalues k ∧ (herm A).eigenvalues k < 1) ∧
      Tendsto (fun m : ℕ => ((m*(N+1):ℕ):ℝ)^(m*(N+1)) / (m*(N+1)).factorial * (blow A m).permanent) atTop
        (𝓝 (∏ k ∈ univ.erase k₀, (√(1 - (herm A).eigenvalues k))⁻¹)) := by
  set S := Aᵀ * A with hSdef
  have hA1 : A *ᵥ (fun _ => 1) = fun _ => 1 := by funext i; simp [Matrix.mulVec, dotProduct, hr]
  have hAt1 : Aᵀ *ᵥ (fun _ => 1) = fun _ => 1 := by funext i; simp [Matrix.mulVec, dotProduct, hc]
  have hS1 : S *ᵥ (fun _ => 1) = fun _ => 1 := by rw [hSdef, ← Matrix.mulVec_mulVec, hA1, hAt1]
  have hker : ∀ v, S *ᵥ v = v → ∃ c : ℝ, v = fun _ => c := by
    intro v hv
    apply quad_zero hr hc hA
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hSdef, hv, sub_self, dotProduct_zero]
  obtain ⟨k₀, h1, h2, h3⟩ := eigen_part (herm A) hS1 hker
  have hle : ∀ k, (herm A).eigenvalues k ≤ 1 := by
    intro k
    have h := quad_nonneg hr hc hA (⇑((herm A).eigenvectorBasis k))
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, (herm A).mulVec_eigenvectorBasis k] at h
    have e : ∀ (l : ℝ) (v : Fin (N+1) → ℝ), v ⬝ᵥ (v - l • v) = (1 - l) * (v ⬝ᵥ v) := by
      intro l v; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    rw [e] at h
    have hn : (⇑((herm A).eigenvectorBasis k) : Fin (N+1) → ℝ) ⬝ᵥ ⇑((herm A).eigenvectorBasis k) = 1 := by
      have := (herm A).eigenvectorBasis.orthonormal.1 k
      have h5 := EuclideanSpace.norm_sq_eq ((herm A).eigenvectorBasis k)
      rw [this] at h5; simp only [Real.norm_eq_abs, sq_abs] at h5
      rw [dotProduct]; rw [one_pow] at h5; rw [h5]; apply sum_congr rfl; intro i _; ring
    rw [hn] at h; linarith
  have hge : ∀ k, 0 ≤ (herm A).eigenvalues k := by
    have : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact fun k => this.eigenvalues_nonneg k
  refine ⟨k₀, h1, fun k hk => ⟨hge k, lt_of_le_of_ne (hle k) (h2 k hk)⟩, ?_⟩
  -- the reduced matrix
  set L := 1 - S with hL
  set B := L.submatrix Fin.castSucc Fin.castSucc with hB
  have hLt : Lᵀ = L := by
    have := (herm A).eq; rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [hL, Matrix.transpose_sub, Matrix.transpose_one, hSdef, this]
  have hLr : ∀ i, ∑ j, L i j = 0 := by
    intro i
    have : (L *ᵥ fun _ => 1) i = 0 := by rw [hL, Matrix.sub_mulVec, Matrix.one_mulVec, hS1]; simp
    simpa [Matrix.mulVec, dotProduct] using this
  have hLc : ∀ j, ∑ i, L i j = 0 := by
    intro j; rw [← hLr j]; apply sum_congr rfl; intro i _
    exact congrFun (congrFun hLt j) i
  have hdet := det_bordered L hLr hLc
  rw [h3] at hdet
  have hvar : ∀ x : Fin N → ℝ, ∑ i, var A i x = x ⬝ᵥ B *ᵥ x := by
    intro x
    have : ∑ i, var A i x = ang x ⬝ᵥ L *ᵥ ang x := by rw [hL, hSdef, ← quad hr hc]; rfl
    rw [this]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, ang_castSucc, ang_last, mul_zero, zero_mul, add_zero]; rfl
  have hBpos : B.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hB, Matrix.transpose_submatrix, hLt]
    · intro x hx
      rw [star_trivial, ← hvar]
      have e : ∑ i, var A i x = ang x ⬝ᵥ L *ᵥ ang x := by rw [hL, hSdef, ← quad hr hc]; rfl
      rw [e]
      refine lt_of_le_of_ne (quad_nonneg hr hc hA _) fun h0 => hx ?_
      obtain ⟨c, hcc⟩ := quad_zero hr hc hA (v := ang x) h0.symm.le
      have hc0 : c = 0 := by have := congrFun hcc (Fin.last N); rw [ang_last] at this; exact this.symm
      funext j; have := congrFun hcc j.castSucc; rw [ang_castSucc, hc0] at this; exact this
  have hBd : 0 < B.det := hBpos.det_pos
  have hn0 : (0:ℝ) < N+1 := by positivity
  have hprod : ∏ k ∈ univ.erase k₀, (1 - (herm A).eigenvalues k) = (N+1) * B.det := by
    apply mul_left_cancel₀ hn0.ne'; rw [hdet]; ring
  -- the integral
  have hlim := integral_limit hN A hr hA
  simp_rw [hvar] at hlim
  rw [integral_complex_ofReal, gauss hBpos, Fintype.card_fin] at hlim
  simp_rw [torus A hc] at hlim
  have hlimR : Tendsto (fun m : ℕ => √(m:ℝ)^N * ((2*π)^N * ∑ f ∈ Bal (N+1) m, ∏ p, A p.1 (f p))) atTop (𝓝 (√(2*π)^N / √B.det)) := by
    have := (Complex.continuous_re.tendsto _).comp hlim
    refine (this.congr fun m => ?_).trans (le_of_eq ?_)
    · simp only [Function.comp]; rw [← Complex.ofReal_mul, Complex.ofReal_re]
    · rw [Complex.ofReal_re]
  -- Stirling
  have hst1 : Tendsto (fun m : ℕ => Stirling.stirlingSeq m ^ (N+1)) atTop (𝓝 (√π^(N+1))) := Stirling.tendsto_stirlingSeq_sqrt_pi.pow _
  have hst2 : Tendsto (fun m : ℕ => Stirling.stirlingSeq (m*(N+1))) atTop (𝓝 √π) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_id.atTop_mul_const' (Nat.succ_pos N))
  have hsp : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have hall := ((hst1.div hst2 hsp.ne').mul hlimR).mul_const (√2^N / √(N+1) / (2*π)^N)
  have hval : √π^(N+1) / √π * (√(2*π)^N / √B.det) * (√2^N / √(N+1) / (2*π)^N) = ∏ k ∈ univ.erase k₀, (√(1 - (herm A).eigenvalues k))⁻¹ := by
    rw [prod_inv_distrib, ← Real.sqrt_prod _ fun k _ => by linarith [hle k], hprod, Real.sqrt_mul hn0.le]
    have a1 : √(2*π)^N = √2^N * √π^N := by rw [Real.sqrt_mul (by norm_num), mul_pow]
    have a2 : (2*π)^N = (√2^N * √π^N)^2 := by
      rw [← a1, ← pow_mul, mul_comm N 2, pow_mul, Real.sq_sqrt (by positivity)]
    have a3 : 0 < √2 := by positivity
    have a4 : 0 < √B.det := Real.sqrt_pos.mpr hBd
    have a5 : 0 < √((N:ℝ)+1) := Real.sqrt_pos.mpr hn0
    rw [a1, a2, pow_succ]; field_simp
  rw [hval] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  rw [perm_blow]
  simp only [Pi.div_apply, Stirling.stirlingSeq]
  generalize ∑ f ∈ Bal (N+1) m, ∏ p, A p.1 (f p) = Z
  have b1 : √(2*(m:ℝ)) = √2 * √m := Real.sqrt_mul (by norm_num) _
  have b2 : √(2*((m*(N+1):ℕ):ℝ)) = √2 * √m * √(N+1) := by
    push_cast; rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  have b3 : (((m*(N+1):ℕ):ℝ)/exp 1)^(m*(N+1)) = ((m*(N+1):ℕ):ℝ)^(m*(N+1)) / (exp 1^m)^(N+1) := by
    rw [div_pow, ← pow_mul]
  have b4 : ((m:ℝ)/exp 1)^m = m^m / exp 1^m := div_pow _ _ _
  have b5 : (1/(m:ℝ))^((N+1)*m) = 1/(m^m)^(N+1) := by rw [div_pow, one_pow, ← pow_mul]; congr 2; ring
  rw [b1, b2, b3, b4, b5]
  have c1 : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hm0
  have c2 : 0 < √(2:ℝ) := by positivity
  have c3 : 0 < √((N:ℝ)+1) := Real.sqrt_pos.mpr hn0
  have c4 : (0:ℝ) < (m*(N+1)).factorial := by exact_mod_cast Nat.factorial_pos _
  have c5 : (0:ℝ) < m^m := by positivity
  have c6 : 0 < exp 1^m := by positivity
  have c7 : (0:ℝ) < (((m*(N+1):ℕ):ℝ))^(m*(N+1)) := by positivity
  have c8 : (0:ℝ) < (2*π)^N := by positivity
  generalize ((m*(N+1):ℕ):ℝ)^(m*(N+1)) = q1 at *
  generalize ((m*(N+1)).factorial:ℝ) = q2 at *
  generalize (m:ℝ)^m = q3 at *
  generalize exp 1^m = q4 at *
  generalize √(m:ℝ) = q5 at *
  generalize √((N:ℝ)+1) = q6 at *
  generalize √(2:ℝ) = q7 at *
  generalize (2*π)^N = q8 at *
  generalize (m.factorial:ℝ) = q9 at *
  rw [div_pow, mul_pow, mul_pow, div_pow, pow_succ q7, pow_succ q5]
  field_simp

/-- **The conjecture (Remark 2.7)**, for symmetric `A`, in terms of the eigenvalues `λ_k` of `A` itself. -/
theorem conjecture_2_7 (hN : 1 ≤ N) (hH : A.IsHermitian) (hA : ∀ i j, 0 < A i j) (hr : ∀ i, ∑ j, A i j = 1) :
    ∃ k₁, hH.eigenvalues k₁ = 1 ∧ (∀ k ≠ k₁, hH.eigenvalues k ^ 2 < 1) ∧
      Tendsto (fun m : ℕ => ((m*(N+1):ℕ):ℝ)^(m*(N+1)) / (m*(N+1)).factorial * (blow A m).permanent) atTop
        (𝓝 (∏ k ∈ univ.erase k₁, (√(1 - hH.eigenvalues k ^ 2))⁻¹)) := by
  have hT : Aᵀ = A := by have := hH.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hc : ∀ j, ∑ i, A i j = 1 := by
    intro j; rw [← hr j]; apply sum_congr rfl; intro i _; exact congrFun (congrFun hT j) i
  obtain ⟨k₀, h0, hlt, hlim⟩ := permanent_limit hN hA hr hc
  have hA1 : A *ᵥ (fun _ => 1) = fun _ => 1 := by funext i; simp [Matrix.mulVec, dotProduct, hr]
  obtain ⟨k₁, h1, -, -⟩ := eigen_part hH hA1 (by
    intro v hv
    apply quad_zero hr hc hA
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hT, hv, hv, sub_self, dotProduct_zero])
  -- the eigenvalues of AᵀA are the squares of those of A
  have hchar : (Aᵀ * A).charpoly = ∏ k, (Polynomial.X - Polynomial.C (hH.eigenvalues k ^ 2)) := by
    set U : Matrix (Fin (N+1)) (Fin (N+1)) ℝ := hH.eigenvectorUnitary.1 with hU
    have hUU : U * Uᵀ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
      simpa [Matrix.star_eq_conjTranspose] using this
    have hUU' : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
    have hsp : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      have := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      simpa [Matrix.star_eq_conjTranspose] using this
    have h2 : Aᵀ * A = U * (Matrix.diagonal (fun k => hH.eigenvalues k ^ 2) * Uᵀ) := by
      rw [hT]; nth_rewrite 1 [hsp]; nth_rewrite 2 [hsp]
      calc _ = U * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) * Matrix.diagonal hH.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU', Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]; simp only [sq]
    rw [h2, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUU', Matrix.mul_one, Matrix.charpoly_diagonal]
  have hmul : (univ.val.map (herm A).eigenvalues) = univ.val.map fun k => hH.eigenvalues k ^ 2 := by
    have e1 := (herm A).charpoly_eq
    rw [hchar] at e1
    have e2 := congrArg Polynomial.roots e1
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod] at e2
    have e3 : ∀ f : Fin (N+1) → ℝ, (univ.val.map fun k => (Polynomial.X - Polynomial.C (f k))).prod.roots = univ.val.map f := by
      intro f; have := Polynomial.roots_multiset_prod_X_sub_C (univ.val.map f); rw [Multiset.map_map] at this; exact this
    rw [e3] at e2
    rw [e2]; exact (e3 _).symm
  have herase : ((univ.erase k₀).val.map (herm A).eigenvalues) = (univ.erase k₁).val.map fun k => hH.eigenvalues k ^ 2 := by
    have a1 : (univ : Finset (Fin (N+1))).val = k₀ ::ₘ (univ.erase k₀).val := by rw [erase_val, Multiset.cons_erase (mem_univ k₀)]
    have a2 : (univ : Finset (Fin (N+1))).val = k₁ ::ₘ (univ.erase k₁).val := by rw [erase_val, Multiset.cons_erase (mem_univ k₁)]
    rw [a1] at hmul; nth_rewrite 2 [← a1] at hmul; rw [a2, Multiset.map_cons, Multiset.map_cons, h0, h1, one_pow] at hmul
    exact (Multiset.cons_inj_right _).mp hmul
  refine ⟨k₁, h1, fun k hk => ?_, ?_⟩
  · have : hH.eigenvalues k ^ 2 ∈ (univ.erase k₁).val.map fun k => hH.eigenvalues k ^ 2 :=
      Multiset.mem_map_of_mem _ (mem_erase.mpr ⟨hk, mem_univ k⟩)
    rw [← herase] at this
    obtain ⟨j, hj, e⟩ := Multiset.mem_map.mp this
    rw [← e]; exact (hlt j (ne_of_mem_erase (mem_def.mpr hj))).2
  · have e : ∏ k ∈ univ.erase k₁, (√(1 - hH.eigenvalues k ^ 2))⁻¹ = ∏ k ∈ univ.erase k₀, (√(1 - (herm A).eigenvalues k))⁻¹ := by
      have := congrArg (fun s => (Multiset.map (fun a : ℝ => (√(1 - a))⁻¹) s).prod) herase
      simp only [Multiset.map_map] at this
      exact this.symm
    rw [e]; exact hlim

end

end PermLimit

#print axioms PermLimit.permanent_limit
#print axioms PermLimit.conjecture_2_7
