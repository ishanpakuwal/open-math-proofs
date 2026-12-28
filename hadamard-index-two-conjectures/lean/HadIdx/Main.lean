import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace HadIdx
section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The rank one matrix `x x*`. -/
def rk (x : n → ℂ) : Matrix n n ℂ := vecMulVec x (star x)

/-- The minimal index `I(A) = max {l ≥ 0 : A ∘ B ≥ l B for all B ≥ 0}`. -/
noncomputable def minIndex (A : Matrix n n ℂ) : ℝ :=
  sSup {l : ℝ | 0 ≤ l ∧ ∀ B : Matrix n n ℂ, B.PosSemidef → (A ⊙ B - (l : ℂ) • B).PosSemidef}

/-- The `N`-index `I(N, A) = max {l ≥ 0 : N (A ∘ B) ≥ l N(B) for all B ≥ 0}`. -/
noncomputable def normIndex (N : Matrix n n ℂ → ℝ) (A : Matrix n n ℂ) : ℝ :=
  sSup {l : ℝ | 0 ≤ l ∧ ∀ B : Matrix n n ℂ, B.PosSemidef → l * N B ≤ N (A ⊙ B)}

/-- The spectral norm index `I(sp, A)`. -/
noncomputable def spIndex (A : Matrix n n ℂ) : ℝ := normIndex (fun B => ‖B‖) A

omit [Fintype n] [DecidableEq n] in
lemma rk_apply (x : n → ℂ) (i j : n) : rk x i j = x i * star (x j) := rfl

omit [Fintype n] [DecidableEq n] in
lemma rk_psd (x : n → ℂ) : (rk x).PosSemidef := posSemidef_vecMulVec_self_star x

lemma norm_le_iff_psd {M : Matrix n n ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ‖M‖ ≤ c ↔ ((c : ℂ) • (1 : Matrix n n ℂ) - M).PosSemidef := by
  rw [CStarAlgebra.norm_le_iff_le_algebraMap M hc hM.nonneg, Matrix.le_iff]
  have : (algebraMap ℝ (Matrix n n ℂ)) c = (c : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; simp [algebraMap_matrix_apply, Matrix.one_apply]
  rw [this]

lemma norm_mono {M K : Matrix n n ℂ} (hM : M.PosSemidef) (h : (K - M).PosSemidef) : ‖M‖ ≤ ‖K‖ := by
  have hK : K.PosSemidef := by simpa using hM.add h
  rw [norm_le_iff_psd hM (norm_nonneg K)]
  have := ((norm_le_iff_psd hK (norm_nonneg K)).mp le_rfl).add h
  simpa using this

/-- Spectral decomposition into rank one pieces. -/
lemma spectral {B : Matrix n n ℂ} (hB : B.PosSemidef) :
    ∃ v : n → n → ℂ, (∀ k, ∑ i, ‖v k i‖ ^ 2 = 1) ∧
      B = ∑ k, ((hB.1.eigenvalues k : ℝ) : ℂ) • rk (v k) ∧ (1 : Matrix n n ℂ) = ∑ k, rk (v k) := by
  refine ⟨fun k => (hB.1.eigenvectorBasis k).ofLp, fun k => ?_, ?_, ?_⟩
  · have := hB.1.eigenvectorBasis.orthonormal.1 k
    rw [← EuclideanSpace.norm_sq_eq, this]; norm_num
  · have h := hB.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    conv_lhs => rw [h]
    ext i j
    simp [Matrix.mul_apply, diagonal_apply, Matrix.sum_apply, rk_apply, IsHermitian.eigenvectorUnitary_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  · have h : (hB.1.eigenvectorUnitary : Matrix n n ℂ) * star (hB.1.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.coe_mul_star_self _
    rw [← h]
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, rk_apply, IsHermitian.eigenvectorUnitary_apply]

omit [DecidableEq n] in
/-- The entries as a quadratic form. -/
lemma quad (A : Matrix n n ℂ) (z : n → ℂ) :
    star z ⬝ᵥ (A *ᵥ z) = ∑ i, ∑ j, star (z i) * A i j * z j := by
  simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

omit [DecidableEq n] in
lemma sum_sq (x : n → ℂ) : ∑ i, star (x i) * x i = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Complex.conj_mul' (x i)
  simpa using this

lemma norm_rk {x : n → ℂ} (hx : ∑ i, ‖x i‖ ^ 2 = 1) : ‖rk x‖ = 1 := by
  have h2 : (rk x)ᴴ * rk x = rk x := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, rk_apply, star_mul', star_star]
    have : ∀ k, star (x k) * x i * (x k * star (x j)) = (star (x k) * x k) * (x i * star (x j)) := by
      intro k; ring
    simp_rw [this]
    rw [← Finset.sum_mul, sum_sq, hx]; simp
  have h := l2_opNorm_conjTranspose_mul_self (rk x)
  rw [h2] at h
  have h0 : rk x ≠ 0 := by
    intro h0
    have : ∑ i, star (x i) * x i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun (congrFun h0 i) i
      rw [rk_apply] at this; rw [mul_comm]; simpa using this
    rw [sum_sq, hx] at this; norm_num at this
  have : ‖rk x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  exact (mul_left_cancel₀ this (by linarith)).symm

omit [Fintype n] [DecidableEq n] in
lemma had_sub (A B C : Matrix n n ℂ) : A ⊙ B - A ⊙ C = A ⊙ (B - C) := by
  ext i j; simp [hadamard_apply, mul_sub]

/-- A lower bound on rank one projections is a lower bound for the whole spectral index. -/
lemma sp_of_rk {A : Matrix n n ℂ} (hA : A.PosSemidef) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ x : n → ℂ, ∑ i, ‖x i‖ ^ 2 = 1 → m ≤ ‖A ⊙ rk x‖) {B : Matrix n n ℂ} (hB : B.PosSemidef) :
    m * ‖B‖ ≤ ‖A ⊙ B‖ := by
  rcases hm.eq_or_lt with rfl | hm
  · simp
  obtain ⟨v, hv, hBv, h1⟩ := spectral hB
  have hb := hB.eigenvalues_nonneg
  set b := hB.1.eigenvalues
  have key : ∀ k, b k ≤ ‖A ⊙ B‖ / m := by
    intro k
    have h3 : (B - ((b k : ℝ) : ℂ) • rk (v k)).PosSemidef := by
      have : B - ((b k : ℝ) : ℂ) • rk (v k) = ∑ l ∈ Finset.univ.erase k, ((b l : ℝ) : ℂ) • rk (v l) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hBv
        conv_lhs => rw [hBv]
        simp
      rw [this]
      exact posSemidef_sum _ fun l _ => (rk_psd _).smul (by exact_mod_cast hb l)
    have h4 : ((b k : ℝ) : ℂ) • (A ⊙ rk (v k)) = A ⊙ (((b k : ℝ) : ℂ) • rk (v k)) := by
      ext i j; simp [hadamard_apply]; ring
    have h5 := norm_mono (M := ((b k : ℝ) : ℂ) • (A ⊙ rk (v k))) (K := A ⊙ B)
      ((hA.hadamard (rk_psd _)).smul (by exact_mod_cast hb k)) (by
        rw [h4, had_sub]; exact hA.hadamard h3)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hb k)] at h5
    rw [le_div_iff₀ hm]
    exact (mul_le_mul_of_nonneg_left (h _ (hv k)) (hb k)).trans h5
  have h6 : ‖B‖ ≤ ‖A ⊙ B‖ / m := by
    have hc : 0 ≤ ‖A ⊙ B‖ / m := div_nonneg (norm_nonneg _) hm.le
    clear_value b
    generalize ‖A ⊙ B‖ / m = c at key hc
    refine (norm_le_iff_psd hB hc).mpr ?_
    have : (c : ℂ) • (1 : Matrix n n ℂ) - B = ∑ k, ((c - b k : ℝ) : ℂ) • rk (v k) := by
      conv_lhs => rw [h1, hBv]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_smul]; push_cast; rfl
    rw [this]
    refine posSemidef_sum _ fun l _ => (rk_psd _).smul ?_
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (key l))
  rw [le_div_iff₀ hm] at h6; linarith

/-- The minimum over unit vectors is attained. -/
lemma exists_min [Nonempty n] (A : Matrix n n ℂ) : ∃ x : n → ℂ, ∑ i, ‖x i‖ ^ 2 = 1 ∧
    ∀ y : n → ℂ, ∑ i, ‖y i‖ ^ 2 = 1 → ‖A ⊙ rk x‖ ≤ ‖A ⊙ rk y‖ := by
  have hc : Continuous fun x : EuclideanSpace ℂ n => ‖A ⊙ rk x.ofLp‖ := by
    apply Continuous.norm
    apply continuous_matrix
    intro i j
    simp only [hadamard_apply, rk_apply]
    fun_prop
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  refine ⟨x.ofLp, ?_, fun y hy => ?_⟩
  · rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp hx]; norm_num
  · have : WithLp.toLp 2 y ∈ Metric.sphere (0 : EuclideanSpace ℂ n) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, hy]; simp
    exact hmin this
end
end HadIdx

namespace HadIdx
section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix with entries `sqrt (u i) * A i j * sqrt (u j)`. -/
noncomputable def scaled (A : Matrix n n ℂ) (u : n → ℝ) : Matrix n n ℂ :=
  of fun i j => (Real.sqrt (u i) : ℂ) * A i j * (Real.sqrt (u j) : ℂ)

/-- `A u = (1,...,1)`, `u ≥ 0`, and `D^{1/2} A D^{1/2} ≤ 1` for `D = diag u`. -/
def Criterion (A : Matrix n n ℂ) (u : n → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (A *ᵥ (fun i => (u i : ℂ)) = fun _ => 1) ∧ (1 - scaled A u).PosSemidef

lemma min_mem_sp {A : Matrix n n ℂ} {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ B : Matrix n n ℂ, B.PosSemidef → (A ⊙ B - (l : ℂ) • B).PosSemidef) :
    ∀ B : Matrix n n ℂ, B.PosSemidef → l * ‖B‖ ≤ ‖A ⊙ B‖ := by
  intro B hB
  have := norm_mono (hB.smul (a := (l : ℂ)) (by exact_mod_cast hl)) (h B hB)
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hl] at this

/-- If the criterion holds, both indices equal `1 / ∑ u`. -/
theorem index_of_criterion [Nonempty n] {A : Matrix n n ℂ} (hA : A.PosSemidef) {u : n → ℝ}
    (h : Criterion A u) : 0 < ∑ i, u i ∧ minIndex A = (∑ i, u i)⁻¹ ∧ spIndex A = (∑ i, u i)⁻¹ := by
  obtain ⟨hu, hAu, h1⟩ := h
  have hs : 0 < ∑ i, u i := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hu i) fun h0 => ?_
    have hz : ∀ i, u i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hu i)).mp h0.symm i (Finset.mem_univ i)
    obtain ⟨i⟩ := ‹Nonempty n›
    have := congrFun hAu i
    simp [mulVec, dotProduct, hz] at this
  set s := ∑ i, u i with hsdef
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hrow : ∀ i, ∑ j, A i j * (u j : ℂ) = 1 := fun i => congrFun hAu i
  have hcol : ∀ j, ∑ i, (u i : ℂ) * A i j = 1 := by
    intro j
    have := congrArg star (hrow j)
    rw [star_sum] at this
    simp only [star_mul', star_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA.1.apply i j]; simp [mul_comm]
  -- the constant matrix
  let J : Matrix n n ℂ := of fun _ _ => 1
  have hJ : (A - ((s⁻¹ : ℝ) : ℂ) • J).PosSemidef := by
    let U : Matrix n n ℂ := vecMulVec (fun i => (u i : ℂ)) (fun _ => 1)
    set t : ℂ := ((s⁻¹ : ℝ) : ℂ) with ht
    have hts : t * s = 1 := by rw [ht]; push_cast; field_simp
    have htt : star t = t := Complex.conj_ofReal _
    have hAU : A * U = J := by
      ext i j
      simp only [U, J, Matrix.mul_apply, vecMulVec_apply, mul_one, hrow, of_apply]
    have hUA : Uᴴ * A = J := by
      have := congrArg conjTranspose hAU
      rw [conjTranspose_mul, hA.1.eq] at this
      rw [this]; ext i j; simp [J]
    have hUJ : Uᴴ * J = (s : ℂ) • J := by
      ext i j
      simp [U, J, Matrix.mul_apply, vecMulVec_apply, hsdef]
    have h2 := hA.conjTranspose_mul_mul_same (1 - t • U)
    convert h2 using 1
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, htt, mul_assoc, mul_sub, mul_one,
      mul_smul_comm, hAU, sub_mul, one_mul, smul_mul_assoc, mul_sub, mul_smul_comm, hUA, hUJ,
      smul_smul t (s : ℂ) J, hts, one_smul, sub_self, smul_zero, sub_zero]
  have hmin : ∀ B : Matrix n n ℂ, B.PosSemidef → (A ⊙ B - ((s⁻¹ : ℝ) : ℂ) • B).PosSemidef := by
    intro B hB
    convert hJ.hadamard hB using 1
    ext i j; simp [J, hadamard_apply, sub_mul]
  have hsi : 0 ≤ s⁻¹ := (inv_pos.mpr hs).le
  -- the extremal unit vector
  let x : n → ℂ := fun i => (Real.sqrt (u i * s⁻¹) : ℂ)
  have hx : ∑ i, ‖x i‖ ^ 2 = 1 := by
    simp only [x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← mul_inv_cancel₀ hs.ne', hsdef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.sq_sqrt (mul_nonneg (hu i) hsi)]
  have hxA : ‖A ⊙ rk x‖ ≤ s⁻¹ := by
    refine (norm_le_iff_psd (hA.hadamard (rk_psd x)) hsi).mpr ?_
    convert h1.smul (a := ((s⁻¹ : ℝ) : ℂ)) (Complex.zero_le_real.mpr hsi) using 1
    rw [smul_sub]
    congr 1
    ext i j
    simp only [hadamard_apply, rk_apply, x, scaled, Matrix.smul_apply, of_apply, smul_eq_mul]
    rw [Real.sqrt_mul (hu i), Real.sqrt_mul (hu j)]
    have h4 : ((Real.sqrt s⁻¹ : ℝ) : ℂ) * (Real.sqrt s⁻¹ : ℝ) = ((s⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsi]
    rw [← h4]; simp; ring
  have hub : ∀ l, (∀ B : Matrix n n ℂ, B.PosSemidef → l * ‖B‖ ≤ ‖A ⊙ B‖) → l ≤ s⁻¹ := by
    intro l hl
    have := hl _ (rk_psd x)
    rw [norm_rk hx, mul_one] at this
    exact this.trans hxA
  refine ⟨hs, ?_, ?_⟩
  · refine IsGreatest.csSup_eq ⟨⟨hsi, hmin⟩, ?_⟩
    rintro l ⟨hl0, hl⟩
    exact hub l (min_mem_sp hl0 hl)
  · refine IsGreatest.csSup_eq ⟨⟨hsi, min_mem_sp hsi hmin⟩, ?_⟩
    rintro l ⟨hl0, hl⟩
    exact hub l hl

lemma bdd_sp [Nonempty n] (A : Matrix n n ℂ) :
    BddAbove {l : ℝ | 0 ≤ l ∧ ∀ B : Matrix n n ℂ, B.PosSemidef → l * ‖B‖ ≤ ‖A ⊙ B‖} := by
  refine ⟨‖A ⊙ (1 : Matrix n n ℂ)‖, fun l hl => ?_⟩
  have := hl.2 1 PosSemidef.one
  rwa [norm_one, mul_one] at this

/-- `I(sp, A)` is attained at a rank one projection. -/
theorem sp_attained [Nonempty n] {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ x : n → ℂ, ∑ i, ‖x i‖ ^ 2 = 1 ∧ ‖A ⊙ rk x‖ = spIndex A := by
  obtain ⟨x, hx, hm⟩ := exists_min A
  have hG : IsGreatest {l : ℝ | 0 ≤ l ∧ ∀ B : Matrix n n ℂ, B.PosSemidef → l * ‖B‖ ≤ ‖A ⊙ B‖}
      ‖A ⊙ rk x‖ := by
    refine ⟨⟨norm_nonneg _, fun B hB => ?_⟩, ?_⟩
    rotate_left
    · rintro l ⟨_, hl⟩
      have := hl _ (rk_psd x)
      simpa [norm_rk hx] using this
    · exact sp_of_rk hA (norm_nonneg _) hm hB
  exact ⟨x, hx, hG.csSup_eq.symm⟩

/-- `A - I(A) J` is positive semidefinite, `J` the all-ones matrix. -/
lemma min_quad [Nonempty n] {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (A - (minIndex A : ℂ) • (of fun _ _ => 1 : Matrix n n ℂ)).PosSemidef := by
  have hJ : (of fun _ _ => 1 : Matrix n n ℂ) = rk (fun _ => 1) := by ext i j; simp [rk_apply]
  have hAJ : A ⊙ (of fun _ _ => 1 : Matrix n n ℂ) = A := by ext i j; simp [hadamard_apply]
  have hcl : IsClosed {l : ℝ | 0 ≤ l ∧ ∀ B : Matrix n n ℂ, B.PosSemidef →
      (A ⊙ B - (l : ℂ) • B).PosSemidef} := by
    have hP : IsClosed {M : Matrix n n ℂ | M.PosSemidef} := by
      have : {M : Matrix n n ℂ | M.PosSemidef} = Set.Ici 0 := by
        ext M; simp [Matrix.le_iff]
      rw [this]; exact isClosed_Ici
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine isClosed_Ici.inter (isClosed_iInter fun B => isClosed_iInter fun _ => ?_)
    exact hP.preimage (by fun_prop : Continuous fun l : ℝ => A ⊙ B - (l : ℂ) • B)
  have hb : BddAbove {l : ℝ | 0 ≤ l ∧ ∀ B : Matrix n n ℂ, B.PosSemidef →
      (A ⊙ B - (l : ℂ) • B).PosSemidef} :=
    (bdd_sp A).mono (by rintro l ⟨h1, h2⟩; exact ⟨h1, min_mem_sp h1 h2⟩)
  have := (hcl.csSup_mem ⟨0, le_rfl, fun B hB => by simpa using hA.hadamard hB⟩ hb).2 _
    (hJ ▸ rk_psd (fun _ => 1))
  rw [hAJ] at this
  exact this

/-- Converse: equality of the two nonzero indices gives the criterion. -/
theorem criterion_of_eq {A : Matrix n n ℂ} (hA : A.PosSemidef) (h0 : minIndex A ≠ 0)
    (he : minIndex A = spIndex A) : ∃ u, Criterion A u := by
  have hne : Nonempty n := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    apply h0
    unfold minIndex
    have : {l : ℝ | 0 ≤ l ∧ ∀ B : Matrix n n ℂ, B.PosSemidef →
      (A ⊙ B - (l : ℂ) • B).PosSemidef} = Set.Ici 0 := by
      ext l
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
      intro _ B hB
      rw [Subsingleton.elim (A ⊙ B - (l : ℂ) • B) B]; exact hB
    rw [this]; exact Real.sSup_of_not_bddAbove (not_bddAbove_Ici 0)
  obtain ⟨x, hx, hxe⟩ := sp_attained hA
  have hq := min_quad hA
  set m := minIndex A with hm
  have hm0 : 0 < m := lt_of_le_of_ne (Real.sSup_nonneg fun l hl => hl.1) (Ne.symm h0)
  have hM : ((m : ℂ) • (1 : Matrix n n ℂ) - A ⊙ rk x).PosSemidef :=
    (norm_le_iff_psd (hA.hadamard (rk_psd x)) hm0.le).mp (by rw [hxe, he])
  let y : n → ℂ := fun i => ((‖x i‖ ^ 2 : ℝ) : ℂ)
  have hy : ∑ i, y i = 1 := by simp only [y]; rw [← Complex.ofReal_sum, hx]; simp
  have hxx : ∀ i, star (x i) * x i = y i := by
    intro i
    have := Complex.conj_mul' (x i)
    simp only [y]; push_cast; simpa using this
  have hsy : ∀ i, star (y i) = y i := fun i => Complex.conj_ofReal _
  -- quadratic form values
  have q1 : star x ⬝ᵥ (((m : ℂ) • (1 : Matrix n n ℂ) - A ⊙ rk x) *ᵥ x)
      = m - star y ⬝ᵥ (A *ᵥ y) := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul]
    congr 1
    · have : star x ⬝ᵥ x = ∑ i, y i := Finset.sum_congr rfl fun i _ => hxx i
      rw [this, hy]; simp
    · rw [quad, quad]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsy, ← hxx i, ← hxx j, hadamard_apply, rk_apply]; ring
  have q2 : star y ⬝ᵥ ((A - (m : ℂ) • (of fun _ _ => 1 : Matrix n n ℂ)) *ᵥ y)
      = star y ⬝ᵥ (A *ᵥ y) - m := by
    rw [sub_mulVec, dotProduct_sub]
    congr 1
    rw [quad]
    have : ∀ i j, star (y i) * ((m : ℂ) • (of fun _ _ => 1 : Matrix n n ℂ)) i j * y j = m * (y i * y j) := by
      intro i j; rw [hsy]; simp; ring
    simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, hy]; simp
  have hz : star y ⬝ᵥ ((A - (m : ℂ) • (of fun _ _ => 1 : Matrix n n ℂ)) *ᵥ y) = 0 := by
    refine le_antisymm ?_ (hq.dotProduct_mulVec_nonneg y)
    have := hM.dotProduct_mulVec_nonneg x
    rw [q1] at this
    rw [q2]
    exact sub_nonpos.mpr (sub_nonneg.mp this)
  rw [hq.dotProduct_mulVec_zero_iff] at hz
  have hAy : A *ᵥ y = fun _ => (m : ℂ) := by
    rw [sub_mulVec, sub_eq_zero] at hz
    rw [hz]
    ext i
    simp only [mulVec, dotProduct, Matrix.smul_apply, of_apply, smul_eq_mul, mul_one]
    rw [← Finset.mul_sum, hy, mul_one]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  refine ⟨fun i => ‖x i‖ ^ 2 * m⁻¹, fun i => by positivity, ?_, ?_⟩
  · have : (fun i => ((‖x i‖ ^ 2 * m⁻¹ : ℝ) : ℂ)) = (m : ℂ)⁻¹ • y := by
      ext i; simp [y, mul_comm]
    rw [this, mulVec_smul, hAy]; ext i; simp [hmC]
  · -- phases
    let c : n → ℂ := fun i => if x i = 0 then 1 else x i / ‖x i‖
    have hc1 : ∀ i, star (c i) * c i = 1 := by
      intro i
      by_cases h : x i = 0
      · simp [c, h]
      · have h' : ((‖x i‖ : ℝ) : ℂ) ≠ 0 := by simpa using h
        have := hxx i
        simp only [y] at this
        simp only [c, h, ite_false, star_div₀]
        rw [div_mul_div_comm, this]
        simp only [Complex.star_def, Complex.conj_ofReal]
        push_cast; field_simp
    have hc2 : ∀ i, star (c i) * x i = (‖x i‖ : ℂ) := by
      intro i
      by_cases h : x i = 0
      · simp [h]
      · have h' : ((‖x i‖ : ℝ) : ℂ) ≠ 0 := by simpa using h
        have := hxx i
        simp only [y] at this
        simp only [c, h, ite_false, star_div₀]
        rw [div_mul_eq_mul_div, this]
        simp only [Complex.star_def, Complex.conj_ofReal]
        push_cast; field_simp
    have hc3 : ∀ i, star (x i) * c i = (‖x i‖ : ℂ) := by
      intro i
      have := congrArg star (hc2 i)
      simpa [mul_comm] using this
    have h5 := (hM.conjTranspose_mul_mul_same (diagonal c)).smul (a := ((m⁻¹ : ℝ) : ℂ))
      (Complex.zero_le_real.mpr (inv_pos.mpr hm0).le)
    convert h5 using 1
    ext i j
    rw [Matrix.smul_apply, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    have hsq : ((Real.sqrt m⁻¹ : ℝ) : ℂ) * (Real.sqrt m⁻¹ : ℝ) = ((m⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_pos.mpr hm0).le]
    have hs' : ∀ i, Real.sqrt (‖x i‖ ^ 2 * m⁻¹) = ‖x i‖ * Real.sqrt m⁻¹ := by
      intro i; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    have e1 : scaled A (fun i => ‖x i‖ ^ 2 * m⁻¹) i j
        = ((m⁻¹ : ℝ) : ℂ) * ((star (c i) * x i) * A i j * (star (x j) * c j)) := by
      rw [hc2, hc3, ← hsq]
      simp only [scaled, of_apply, hs']; push_cast; ring
    rw [Matrix.sub_apply, e1, Matrix.sub_apply, hadamard_apply, rk_apply, Pi.star_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hmm : ((m⁻¹ : ℝ) : ℂ) * m = 1 := by push_cast; field_simp
      rw [Matrix.one_apply_eq]
      linear_combination (-(1 : ℂ)) * hmm - ((m⁻¹ : ℝ) : ℂ) * m * hc1 i
    · rw [Matrix.one_apply_ne hij]; ring

/-- **Main theorem 1.**  Characterisation of `0 ≠ I(A) = I(sp, A)`. -/
theorem index_eq_iff [Nonempty n] {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (minIndex A ≠ 0 ∧ minIndex A = spIndex A) ↔ ∃ u, Criterion A u := by
  constructor
  · rintro ⟨h0, he⟩; exact criterion_of_eq hA h0 he
  · rintro ⟨u, hu⟩
    obtain ⟨h1, h2, h3⟩ := index_of_criterion hA hu
    exact ⟨by rw [h2]; positivity, by rw [h2, h3]⟩

/-- The counterexample. -/
def A₀ : Matrix (Fin 3) (Fin 3) ℂ := !![11, -1, 2; -1, 11, 2; 2, 2, 8]

/-- **Conjecture 1 is false**: `A₀` is positive definite, both indices are 4, and it has a
negative entry. -/
theorem conjecture_one_false : A₀.PosDef ∧ minIndex A₀ = 4 ∧ spIndex A₀ = 4 ∧ A₀ 0 1 = -1 := by
  have hdec : A₀ = (6 : ℂ) • 1 + ((2 : ℂ) • rk ![1, 1, 1] + (3 : ℂ) • rk ![1, -1, 0]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₀, rk_apply] <;> norm_num
  have hpd : A₀.PosDef := by
    rw [hdec]
    refine (PosDef.one.smul ?_).add_posSemidef (((rk_psd _).smul ?_).add ((rk_psd _).smul ?_))
    · exact_mod_cast (by norm_num : (0 : ℝ) < 6)
    · exact_mod_cast (by norm_num : (0 : ℝ) ≤ 2)
    · exact_mod_cast (by norm_num : (0 : ℝ) ≤ 3)
  have hs : ((Real.sqrt (1/12) : ℝ) : ℂ) * (Real.sqrt (1/12) : ℝ) = 1/12 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hcr : Criterion A₀ (fun _ => 1/12) := by
    refine ⟨fun _ => by norm_num, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [A₀, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · have : 1 - scaled A₀ (fun _ => 1/12) = (1/12 : ℂ) • rk ![1, 1, -2] := by
        have e : scaled A₀ (fun _ => 1/12) = (1/12 : ℂ) • A₀ := by
          ext i j
          simp only [scaled, of_apply, Matrix.smul_apply, smul_eq_mul]
          rw [← hs]; ring
        rw [e]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A₀, rk_apply] <;> norm_num
      rw [this]
      refine (rk_psd _).smul ?_
      have : (0 : ℝ) ≤ 1/12 := by norm_num
      have := Complex.zero_le_real.mpr this
      push_cast at this; exact this
  obtain ⟨_, h2, h3⟩ := index_of_criterion hpd.posSemidef hcr
  have h12 : (∑ _i : Fin 3, (1/12 : ℝ))⁻¹ = 4 := by norm_num
  exact ⟨hpd, h2.trans h12, h3.trans h12, by simp [A₀]⟩
end
end HadIdx

namespace HadIdx
section

/-- Unitarily invariant norms on `n × n` complex matrices. -/
structure IsUnitarilyInvariantNorm {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℂ → ℝ) : Prop where
  add_le : ∀ M K, N (M + K) ≤ N M + N K
  smul : ∀ (c : ℂ) M, N (c • M) = ‖c‖ * N M
  eq_zero : ∀ M, N M = 0 → M = 0
  invariant : ∀ U ∈ unitaryGroup n ℂ, ∀ V ∈ unitaryGroup n ℂ, ∀ M, N (U * M * V) = N M

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

/-- Contractions of rank at most two (for `3 × 3` matrices: determinant zero). -/
def Test (W : M3) : Prop := ‖W‖ ≤ 1 ∧ W.det = 0

/-- The Ky Fan 2-norm on `3 × 3` matrices, the sum of the two largest singular values, written as
`max |tr (M W)|` over contractions `W` of rank at most two. -/
noncomputable def kyFan (M : M3) : ℝ := sSup {r | ∃ W, Test W ∧ r = ‖(M * W).trace‖}

lemma entry_le (W : M3) (i j : Fin 3) : ‖W i j‖ ≤ ‖W‖ := by
  have h := l2_opNorm_mulVec W (WithLp.toLp 2 (Pi.single j (1 : ℂ)))
  have h1 : ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    fin_cases j <;> simp [Fin.sum_univ_three]
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le (WithLp.toLp 2 (W *ᵥ (Pi.single j (1 : ℂ)))) i
  simpa using this

lemma kf_bdd (M : M3) : BddAbove {r | ∃ W, Test W ∧ r = ‖(M * W).trace‖} := by
  refine ⟨∑ i, ∑ j, ‖M i j‖, ?_⟩
  rintro r ⟨W, hW, rfl⟩
  simp only [trace, diag, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((entry_le W j i).trans hW.1)

lemma le_kf (M : M3) {W : M3} (hW : Test W) : ‖(M * W).trace‖ ≤ kyFan M :=
  le_csSup (kf_bdd M) ⟨W, hW, rfl⟩

lemma kf_le {M : M3} {c : ℝ} (h : ∀ W, Test W → ‖(M * W).trace‖ ≤ c) : kyFan M ≤ c := by
  refine csSup_le ⟨_, 0, ⟨by simp, by simp⟩, rfl⟩ ?_
  rintro r ⟨W, hW, rfl⟩; exact h W hW

lemma kf_nonneg (M : M3) : 0 ≤ kyFan M := (norm_nonneg _).trans (le_kf M (W := 0) ⟨by simp, by simp⟩)

lemma unitary_norm {U : M3} (hU : U ∈ unitaryGroup (Fin 3) ℂ) : ‖U‖ ≤ 1 := by
  exact (CStarRing.norm_of_mem_unitary hU).le

lemma kf_inv_le {U V : M3} (hU : U ∈ unitaryGroup (Fin 3) ℂ) (hV : V ∈ unitaryGroup (Fin 3) ℂ)
    (M : M3) : kyFan (U * M * V) ≤ kyFan M := by
  refine kf_le fun W hW => ?_
  have : (U * M * V * W).trace = (M * (V * W * U)).trace := by
    rw [show U * M * V * W = U * (M * (V * W)) by simp only [mul_assoc], trace_mul_comm]
    simp only [mul_assoc]
  rw [this]
  refine le_kf M ⟨?_, by simp [det_mul, hW.2]⟩
  calc ‖V * W * U‖ ≤ ‖V‖ * ‖W‖ * ‖U‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * 1 * 1 := by
        gcongr
        · exact unitary_norm hV
        · exact hW.1
        · exact unitary_norm hU
    _ = 1 := by norm_num

theorem kyFan_isNorm : IsUnitarilyInvariantNorm kyFan where
  add_le M K := kf_le fun W hW => by
    rw [add_mul, trace_add]
    exact (norm_add_le _ _).trans (add_le_add (le_kf M hW) (le_kf K hW))
  smul c M := by
    have h1 : ∀ (c : ℂ) M, kyFan (c • M) ≤ ‖c‖ * kyFan M := fun c M => kf_le fun W hW => by
      rw [smul_mul_assoc, trace_smul, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (le_kf M hW) (norm_nonneg _)
    refine le_antisymm (h1 c M) ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using kf_nonneg _
    · have := h1 c⁻¹ (c • M)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at this
      have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
      calc ‖c‖ * kyFan M ≤ ‖c‖ * (‖c‖⁻¹ * kyFan (c • M)) := mul_le_mul_of_nonneg_left this hc'.le
        _ = _ := by field_simp
  eq_zero M h := by
    ext i j
    have hW : Test (single j i 1) := by
      refine ⟨?_, ?_⟩
      · have h2 : (single j i (1 : ℂ))ᴴ * single j i 1 = diagonal (Pi.single i 1) := by
          rw [conjTranspose_single, single_mul_single_same]; simp [diagonal_single]
        have h3 := l2_opNorm_conjTranspose_mul_self (single j i (1 : ℂ) : M3)
        rw [h2, l2_opNorm_diagonal, Pi.norm_single, norm_one] at h3
        nlinarith [norm_nonneg (single j i (1 : ℂ) : M3)]
      · fin_cases i <;> fin_cases j <;> simp [det_fin_three]
    have := le_kf M hW
    rw [h, trace_mul_comm] at this
    have h4 : (single j i 1 * M).trace = M i j := by
      simp [trace_single_mul]
    rw [h4] at this
    simpa using norm_le_zero_iff.mp this
  invariant U hU V hV M := by
    refine le_antisymm (kf_inv_le hU hV M) ?_
    have := kf_inv_le (Unitary.star_mem hU) (Unitary.star_mem hV) (U * M * V)
    rwa [show star U * (U * M * V) * star V = (star U * U) * M * (V * star V) by
      simp only [mul_assoc], Unitary.star_mul_self_of_mem hU, Unitary.mul_star_self_of_mem hV,
      one_mul, mul_one] at this

/-- The projection onto the complement of a unit vector. -/
lemma test_proj {w : Fin 3 → ℂ} (hw : ∑ i, ‖w i‖ ^ 2 = 1) : Test (1 - rk w) := by
  have h1 : ((1 : M3) - rk w).PosSemidef := by
    have := (norm_le_iff_psd (rk_psd w) zero_le_one).mp (norm_rk hw).le
    simpa using this
  refine ⟨(norm_le_iff_psd h1 zero_le_one).mpr (by simpa using rk_psd w), ?_⟩
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨w, ?_, ?_⟩
  · rintro rfl; simp at hw
  · rw [sub_mulVec, one_mulVec]
    ext i
    have : (rk w *ᵥ w) i = w i * ∑ j, star (w j) * w j := by
      simp [mulVec, dotProduct, rk_apply, Finset.mul_sum, mul_assoc]
    rw [Pi.sub_apply, this, sum_sq, hw]; simp

lemma trace_rk (M : M3) (w : Fin 3 → ℂ) : (M * rk w).trace = star w ⬝ᵥ (M *ᵥ w) := by
  simp [trace, Matrix.mul_apply, rk_apply, dotProduct, mulVec, Fin.sum_univ_three]; ring

/-- If `M w = 0` for a unit vector then `|tr M| ≤ kyFan M`. -/
lemma trace_le_kf {M : M3} (hM : M.det = 0) : ‖M.trace‖ ≤ kyFan M := by
  obtain ⟨z, hz0, hz⟩ := exists_mulVec_eq_zero_iff.mpr hM
  have hpos : 0 < ∑ i, ‖z i‖ ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => by positivity) fun h => hz0 ?_
    ext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h.symm i (Finset.mem_univ i)
    simpa using this
  set s := ∑ i, ‖z i‖ ^ 2 with hs
  let w : Fin 3 → ℂ := ((Real.sqrt s)⁻¹ : ℂ) • z
  have hw : ∑ i, ‖w i‖ ^ 2 = 1 := by
    have : ∀ i, ‖w i‖ ^ 2 = s⁻¹ * ‖z i‖ ^ 2 := by
      intro i
      simp only [w, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, Real.sq_sqrt hpos.le]
    simp_rw [this, ← Finset.mul_sum, ← hs]
    exact inv_mul_cancel₀ hpos.ne'
  have := le_kf M (test_proj hw)
  rwa [mul_sub, mul_one, trace_sub, trace_rk, show M *ᵥ w = 0 by simp [w, mulVec_smul, hz],
    dotProduct_zero, sub_zero] at this

lemma quad_bound {W : M3} (hW : ‖W‖ ≤ 1) (w : Fin 3 → ℂ) :
    ‖star w ⬝ᵥ (W *ᵥ w)‖ ≤ ∑ i, ‖w i‖ ^ 2 := by
  have h1 := l2_opNorm_mulVec W (WithLp.toLp 2 w)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 w) (WithLp.toLp 2 (W *ᵥ w))
  have h3 : inner ℂ (WithLp.toLp 2 w) (WithLp.toLp 2 (W *ᵥ w)) = star w ⬝ᵥ (W *ᵥ w) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h3] at h2
  have h4 : ∑ i, ‖w i‖ ^ 2 = ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 w‖ := by
    rw [← sq, EuclideanSpace.norm_sq_eq]
  rw [h4]
  refine h2.trans (mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg _))
  exact mul_le_of_le_one_left (norm_nonneg _) hW

/-- A `3 × 3` contraction of rank at most two has `|tr W| ≤ 2`. -/
lemma trace_test {W : M3} (hW : Test W) : ‖W.trace‖ ≤ 2 := by
  obtain ⟨z, hz0, hz⟩ := exists_mulVec_eq_zero_iff.mpr hW.2
  have hpos : 0 < ∑ i, ‖z i‖ ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => by positivity) fun h => hz0 ?_
    ext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h.symm i (Finset.mem_univ i)
    simpa using this
  set s := ∑ i, ‖z i‖ ^ 2 with hs
  let w : Fin 3 → ℂ := ((Real.sqrt s)⁻¹ : ℂ) • z
  have hw : ∑ i, ‖w i‖ ^ 2 = 1 := by
    have : ∀ i, ‖w i‖ ^ 2 = s⁻¹ * ‖z i‖ ^ 2 := by
      intro i
      simp only [w, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, Real.sq_sqrt hpos.le]
    simp_rw [this, ← Finset.mul_sum, ← hs]
    exact inv_mul_cancel₀ hpos.ne'
  have hWw : W *ᵥ w = 0 := by simp [w, mulVec_smul, hz]
  -- a unimodular phase
  obtain ⟨c, hc, hct⟩ : ∃ c : ℂ, star c * c = 1 ∧ star c * W.trace = ‖W.trace‖ := by
    by_cases h : W.trace = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · have h' : ((‖W.trace‖ : ℝ) : ℂ) ≠ 0 := by simpa using h
      have h5 := Complex.conj_mul' W.trace
      refine ⟨W.trace / ‖W.trace‖, ?_, ?_⟩
      · rw [star_div₀, div_mul_div_comm]
        simp only [Complex.star_def, Complex.conj_ofReal]
        rw [h5]; field_simp
      · rw [star_div₀, div_mul_eq_mul_div]
        simp only [Complex.star_def, Complex.conj_ofReal]
        rw [h5]; field_simp
  let P : M3 := 1 - rk w
  have hPt : P.trace = 2 := by
    have : (rk w).trace = 1 := by
      have := sum_sq w
      rw [hw] at this
      simp only [trace, diag, rk_apply]
      simp_rw [mul_comm (w _)]
      rw [this]; simp
    simp only [P, trace_sub, this, trace_one]; simp; norm_num
  have hWr : W * rk w = 0 := by
    ext i j
    have := congrFun hWw i
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    simp only [Matrix.mul_apply, rk_apply, ← mul_assoc, ← Finset.sum_mul, this]; simp
  have hWP : W * P = W := by simp [P, mul_sub, hWr]
  have hPH : Pᴴ = P := by simp [P, (rk_psd w).1.eq]
  have hPP : P * P = P := by
    have : rk w * rk w = rk w := by
      ext i j
      have h6 := sum_sq w
      rw [hw] at h6
      have : ∀ k, w i * star (w k) * (w k * star (w j)) = (star (w k) * w k) * (w i * star (w j)) := by
        intro k; ring
      simp only [Matrix.mul_apply, rk_apply]
      simp_rw [this]; rw [← Finset.sum_mul, h6]; simp
    simp only [P, sub_mul, mul_sub, one_mul, mul_one, this, sub_self, sub_zero]
  clear_value P
  -- `W* W ≤ 1`
  have hC : ((1 : M3) - Wᴴ * W).PosSemidef := by
    have h7 : ‖Wᴴ * W‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose_mul_self]; nlinarith [hW.1, norm_nonneg W]
    simpa using (norm_le_iff_psd (posSemidef_conjTranspose_mul_self W) zero_le_one).mp h7
  have h8 : 0 ≤ (2 : ℂ) - (Wᴴ * W).trace := by
    have := (hC.conjTranspose_mul_mul_same P).trace_nonneg
    have e0 : Pᴴ * (1 - Wᴴ * W) * P = P * P - P * (Wᴴ * W) * P := by
      rw [hPH]; noncomm_ring
    rw [e0, hPP, trace_sub, hPt] at this
    rwa [show P * (Wᴴ * W) * P = Wᴴ * W by
      rw [mul_assoc, mul_assoc, hWP, ← mul_assoc]
      congr 1
      have := congrArg conjTranspose hWP
      rwa [conjTranspose_mul, hPH] at this] at this
  have h9 := (posSemidef_conjTranspose_mul_self (W - c • P)).trace_nonneg
  have h10 : ((W - c • P)ᴴ * (W - c • P)).trace = (Wᴴ * W).trace + 2 - 2 * ‖W.trace‖ := by
    have e1 : (P * W).trace = W.trace := by rw [trace_mul_comm, hWP]
    have e2 : (Wᴴ * P).trace = star W.trace := by
      rw [← e1, ← trace_conjTranspose, conjTranspose_mul, hPH]
    have e3 : c * star W.trace = ‖W.trace‖ := by
      have := congrArg star hct
      rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal] at this
      exact this
    rw [conjTranspose_sub, conjTranspose_smul, hPH, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub,
      trace_sub, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, hPP, smul_smul]
    simp only [trace_smul, smul_eq_mul, e1, e2, hPt]
    linear_combination (-1 : ℂ) * e3 - hct + 2 * hc
  rw [h10] at h9
  have h11 := (Complex.le_def.mp h8).1
  have h12 := (Complex.le_def.mp h9).1
  simp at h11 h12
  linarith

/-- The Gram matrix of three unit vectors in the plane at 120 degrees. -/
noncomputable def A₁ : M3 := !![1, -1/2, -1/2; -1/2, 1, -1/2; -1/2, -1/2, 1]

lemma A₁_psd : A₁.PosSemidef := by
  have : A₁ = (3/4 : ℂ) • rk ![1, -1, 0] + (1/4 : ℂ) • rk ![1, 1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, rk_apply] <;> norm_num
  rw [this]
  refine ((rk_psd _).smul ?_).add ((rk_psd _).smul ?_)
  · have := Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 3/4); push_cast at this; exact this
  · have := Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1/4); push_cast at this; exact this

lemma A₁_det : A₁.det = 0 := by simp [A₁, det_fin_three]; norm_num

lemma kf_AA : kyFan (A₁ ⊙ A₁) ≤ 9/4 := by
  refine kf_le fun W hW => ?_
  have e : A₁ ⊙ A₁ = (3/4 : ℂ) • (1 : M3) + (1/4 : ℂ) • rk (fun _ => 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, rk_apply, hadamard_apply] <;> norm_num
  have h1 := trace_test hW
  have h2 := quad_bound hW.1 (fun _ => 1)
  rw [← trace_rk, trace_mul_comm] at h2
  rw [e, add_mul, trace_add, smul_mul_assoc, smul_mul_assoc, one_mul, trace_smul, trace_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have n1 : ‖(3/4 : ℂ)‖ = 3/4 := by norm_num
  have n2 : ‖(1/4 : ℂ)‖ = 1/4 := by norm_num
  rw [n1, n2]
  norm_num at h2
  linarith

/-- **Main theorem 2: Conjecture 2 is false.**  For the unitarily invariant norm `kyFan` and the
positive semidefinite `A₁`, the index is at most `3/4`, while every rank one projection `x x*`
has `N (x x*) = 1` and `N (A₁ ∘ x x*) ≥ 1`. -/
theorem conjecture_two_false : IsUnitarilyInvariantNorm kyFan ∧ A₁.PosSemidef ∧
    normIndex kyFan A₁ ≤ 3/4 ∧
    ∀ x : Fin 3 → ℂ, ∑ i, ‖x i‖ ^ 2 = 1 → kyFan (rk x) = 1 ∧ 1 ≤ kyFan (A₁ ⊙ rk x) := by
  refine ⟨kyFan_isNorm, A₁_psd, ?_, fun x hx => ⟨le_antisymm ?_ ?_, ?_⟩⟩
  · refine csSup_le ⟨0, le_rfl, fun B _ => by simpa using kf_nonneg _⟩ ?_
    rintro l ⟨hl, h⟩
    have h1 := h A₁ A₁_psd
    have h2 : 3 ≤ kyFan A₁ := by
      have := trace_le_kf A₁_det
      have e : A₁.trace = 3 := by simp [A₁, trace_fin_three]; norm_num
      rw [e] at this; simpa using this
    have := h1.trans kf_AA
    nlinarith
  · refine kf_le fun W hW => ?_
    rw [trace_mul_comm, trace_rk, ← hx]; exact quad_bound hW.1 x
  · have hd : (rk x).det = 0 := by simp [rk, det_fin_three, vecMulVec_apply]; ring
    have := trace_le_kf hd
    have e : (rk x).trace = 1 := by
      have h6 := sum_sq x
      rw [hx] at h6
      simp only [trace, diag, rk_apply]; simp_rw [mul_comm (x _)]; rw [h6]; simp
    rwa [e, norm_one] at this
  · have hd : (A₁ ⊙ rk x).det = 0 := by
      have : A₁ ⊙ rk x = diagonal x * A₁ * diagonal (star x) := by
        ext i j; rw [mul_diagonal, diagonal_mul, hadamard_apply, rk_apply]; simp; ring
      rw [this, det_mul, det_mul, A₁_det]; simp
    have := trace_le_kf hd
    have e : (A₁ ⊙ rk x).trace = 1 := by
      have h6 := sum_sq x
      rw [hx] at h6
      have : ∀ i, A₁ i i = 1 := by intro i; fin_cases i <;> simp [A₁]
      simp only [trace, diag, hadamard_apply, rk_apply, this, one_mul]
      simp_rw [mul_comm (x _)]; rw [h6]; simp
    rwa [e, norm_one] at this
end
end HadIdx

namespace HadIdx
section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `∑ s_k ^ p` over the singular values `s_k = sqrt (λ_k (M* M))`. -/
noncomputable def powSum (p : ℝ) (M : Matrix n n ℂ) : ℝ :=
  ∑ k, (Real.sqrt ((isHermitian_conjTranspose_mul_self M).eigenvalues k)) ^ p

/-- The Schatten `p`-norm. -/
noncomputable def schatten (p : ℝ) (M : Matrix n n ℂ) : ℝ := powSum p M ^ (1 / p)

lemma powSum_nonneg (p : ℝ) (M : Matrix n n ℂ) : 0 ≤ powSum p M :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _

/-- For positive semidefinite matrices singular values are eigenvalues. -/
lemma powSum_psd (p : ℝ) {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    powSum p M = ∑ k, (hM.1.eigenvalues k) ^ p := by
  set H := isHermitian_conjTranspose_mul_self M
  have h1 : (Mᴴ * M).charpoly = ∏ i, (Polynomial.X - Polynomial.C (((hM.1.eigenvalues i ^ 2 : ℝ)) : ℂ)) := by
    have h := hM.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    set U := (hM.1.eigenvectorUnitary : Matrix n n ℂ)
    have hU : star U * U = 1 := Unitary.coe_star_mul_self _
    have h2 : Mᴴ * M = U * (diagonal (fun i => (((hM.1.eigenvalues i ^ 2 : ℝ)) : ℂ)) * star U) := by
      rw [hM.1.eq]
      conv_lhs => rw [h]
      set D := diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hM.1.eigenvalues)
      have : D * D = diagonal (fun i => (((hM.1.eigenvalues i ^ 2 : ℝ)) : ℂ)) := by
        simp only [D, diagonal_mul_diagonal]; congr 1; ext i; simp [sq]
      rw [← this]
      calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
            simp only [mul_assoc]
        _ = _ := by rw [hU, mul_one]; simp only [mul_assoc]
    rw [h2, charpoly_mul_comm, mul_assoc, hU, mul_one, charpoly_diagonal]
  have h3 := H.roots_charpoly_eq_eigenvalues
  rw [h1, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)] at h3
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h3
  have h4 := congrArg (Multiset.map (fun z : ℂ => (Real.sqrt z.re) ^ p)) h3
  rw [Multiset.map_map, Multiset.map_map] at h4
  have h5 := congrArg Multiset.sum h4
  unfold powSum
  have e1 : ∑ k, (hM.1.eigenvalues k) ^ p = (Multiset.map ((fun z : ℂ => (Real.sqrt z.re) ^ p) ∘ fun i => (((hM.1.eigenvalues i ^ 2 : ℝ)) : ℂ)) Finset.univ.val).sum := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp, Complex.ofReal_re]
    rw [Real.sqrt_sq (hM.eigenvalues_nonneg k)]
  rw [e1, h5]
  rfl

/-- Spectral decomposition with orthonormality. -/
lemma spectral' {B : Matrix n n ℂ} (hB : B.PosSemidef) :
    ∃ v : n → n → ℂ, (∀ k l, star (v k) ⬝ᵥ v l = if k = l then 1 else 0) ∧
      B = ∑ k, ((hB.1.eigenvalues k : ℝ) : ℂ) • rk (v k) ∧ (1 : Matrix n n ℂ) = ∑ k, rk (v k) := by
  refine ⟨fun k => (hB.1.eigenvectorBasis k).ofLp, fun k l => ?_, ?_, ?_⟩
  · have := orthonormal_iff_ite.mp hB.1.eigenvectorBasis.orthonormal k l
    rw [← this, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  · have h := hB.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    conv_lhs => rw [h]
    ext i j
    simp [Matrix.mul_apply, diagonal_apply, Matrix.sum_apply, rk_apply, IsHermitian.eigenvectorUnitary_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  · have h : (hB.1.eigenvectorUnitary : Matrix n n ℂ) * star (hB.1.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.coe_mul_star_self _
    rw [← h]
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, rk_apply, IsHermitian.eigenvectorUnitary_apply]

/-- `|<a, b>|^2`. -/
noncomputable def ov (a b : n → ℂ) : ℝ := ‖star a ⬝ᵥ b‖ ^ 2

omit [DecidableEq n] in
lemma ov_comm (a b : n → ℂ) : ov a b = ov b a := by
  unfold ov
  rw [show star a ⬝ᵥ b = star (star b ⬝ᵥ a) by simp [dotProduct, mul_comm], norm_star]

omit [DecidableEq n] in
lemma quad_rk (a z : n → ℂ) : star z ⬝ᵥ (rk a *ᵥ z) = ((ov a z : ℝ) : ℂ) := by
  have h1 : rk a *ᵥ z = (star a ⬝ᵥ z) • a := by
    ext i; simp [mulVec, dotProduct, rk_apply, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [h1, dotProduct_smul, smul_eq_mul]
  have h2 : star z ⬝ᵥ a = star (star a ⬝ᵥ z) := by
    simp [dotProduct, mul_comm]
  rw [h2]
  have := Complex.mul_conj' (star a ⬝ᵥ z)
  unfold ov; push_cast; exact this

omit [DecidableEq n] in
lemma quad_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → n → ℂ) (z : n → ℂ) :
    star z ⬝ᵥ ((∑ k ∈ s, ((c k : ℝ) : ℂ) • rk (v k)) *ᵥ z) = ((∑ k ∈ s, c k * ov (v k) z : ℝ) : ℂ) := by
  rw [sum_mulVec, dotProduct_sum]; push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mulVec, dotProduct_smul, quad_rk, smul_eq_mul]

/-- Jensen's inequality for weights of total mass at most one. -/
lemma jensen {ι : Type*} [Fintype ι] (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i)
    (h1 : ∑ i, w i ≤ 1) {p : ℝ} (hp : 1 ≤ p) : (∑ i, w i * s i) ^ p ≤ ∑ i, w i * s i ^ p := by
  have := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Option ι))
    (fun o => o.elim (1 - ∑ i, w i) w) (fun o => o.elim 0 s)
    (by rintro (_ | i) _ <;> simp [hw, h1]) (by simp [Fintype.sum_option])
    (by rintro (_ | i) _ <;> simp [hs]) hp
  simpa [Fintype.sum_option, Real.zero_rpow (by linarith : p ≠ 0)] using this

/-- One half of McCarthy's inequality. -/
lemma mccarthy_aux {X S : Matrix n n ℂ} (hX : X.PosSemidef) (hS : S.PosSemidef)
    (hXS : (S - X).PosSemidef) {u : n → n → ℂ}
    (hu : ∀ k l, star (u k) ⬝ᵥ u l = if k = l then 1 else 0)
    (hSu : S = ∑ k, ((hS.1.eigenvalues k : ℝ) : ℂ) • rk (u k)) (h1 : (1 : Matrix n n ℂ) = ∑ k, rk (u k))
    {p : ℝ} (hp : 1 ≤ p) :
    ∑ i, (hX.1.eigenvalues i) ^ p ≤
      ∑ j, (star (u j) ⬝ᵥ (X *ᵥ u j)).re / hS.1.eigenvalues j * (hS.1.eigenvalues j) ^ p := by
  obtain ⟨e, he, hXe, h1e⟩ := spectral' hX
  have hx := hX.eigenvalues_nonneg
  have hs := hS.eigenvalues_nonneg
  set x := hX.1.eigenvalues
  set s := hS.1.eigenvalues
  clear_value x s
  have hqX : ∀ z, star z ⬝ᵥ (X *ᵥ z) = ((∑ i, x i * ov (e i) z : ℝ) : ℂ) := by
    intro z; conv_lhs => rw [hXe]
    exact quad_sum _ _ _ _
  have hqS : ∀ z, star z ⬝ᵥ (S *ᵥ z) = ((∑ j, s j * ov (u j) z : ℝ) : ℂ) := by
    intro z; conv_lhs => rw [hSu]
    exact quad_sum _ _ _ _
  have hle : ∀ z, ∑ i, x i * ov (e i) z ≤ ∑ j, s j * ov (u j) z := by
    intro z
    have := hXS.dotProduct_mulVec_nonneg z
    rw [sub_mulVec, dotProduct_sub, hqX, hqS, ← Complex.ofReal_sub] at this
    exact sub_nonneg.mp (Complex.zero_le_real.mp this)
  have hov : ∀ a b : n → ℂ, 0 ≤ ov a b := fun a b => by unfold ov; positivity
  have huu : ∀ i j, ov (u i) (u j) = if i = j then 1 else 0 := by
    intro i j; unfold ov; rw [hu]; split_ifs <;> simp
  have hee : ∀ i, ∑ j, ov (u j) (e i) = 1 := by
    intro i
    have h2 : star (e i) ⬝ᵥ ((1 : Matrix n n ℂ) *ᵥ e i) = 1 := by rw [one_mulVec, he]; simp
    have h3 := quad_sum Finset.univ (fun _ => (1 : ℝ)) u (e i)
    simp only [Complex.ofReal_one, one_smul, one_mul] at h3
    rw [← h1, h2] at h3
    exact_mod_cast h3.symm
  -- where `s j = 0` the overlap is invisible
  have hz : ∀ i j, s j = 0 → x i * ov (e i) (u j) = 0 := by
    intro i j hj
    have h2 := hle (u j)
    simp only [huu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hj] at h2
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hx i) (hov _ _))).mp
      (le_antisymm h2 (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hov _ _)))
    exact h3 i (Finset.mem_univ i)
  -- total mass of the weights
  have hmass : ∀ i, ∑ j, x i * ov (e i) (u j) / s j ≤ 1 := by
    intro i
    set t := ∑ j, ov (e i) (u j) / s j with ht
    have ht0 : 0 ≤ t := Finset.sum_nonneg fun j _ => div_nonneg (hov _ _) (hs j)
    let g : n → ℂ := ∑ j, (((s j)⁻¹ : ℝ) : ℂ) • (star (u j) ⬝ᵥ e i) • u j
    have hg1 : ∀ j, star (u j) ⬝ᵥ g = (((s j)⁻¹ : ℝ) : ℂ) * (star (u j) ⬝ᵥ e i) := by
      intro j
      simp only [g, dotProduct_sum, dotProduct_smul, hu, smul_eq_mul]
      simp
    have hg2 : star (e i) ⬝ᵥ g = (t : ℂ) := by
      simp only [g, dotProduct_sum, dotProduct_smul, smul_eq_mul, ht]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : star (e i) ⬝ᵥ u j = star (star (u j) ⬝ᵥ e i) := by simp [dotProduct, mul_comm]
      have h3 := Complex.mul_conj' (star (u j) ⬝ᵥ e i)
      rw [ov_comm]; unfold ov
      rw [h2, Complex.star_def, h3]; push_cast; field_simp
    have h4 := hle g
    have h5 : ∑ j, s j * ov (u j) g = t := by
      rw [ht]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ov (u j) g = (s j)⁻¹ ^ 2 * ov (e i) (u j) := by
        rw [ov_comm (e i)]; unfold ov
        rw [hg1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [this]
      by_cases h0 : s j = 0
      · simp [h0]
      · field_simp
    have h6 : x i * t ^ 2 ≤ ∑ i, x i * ov (e i) g := by
      have : ov (e i) g = t ^ 2 := by
        unfold ov; rw [hg2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [← this]
      exact Finset.single_le_sum (f := fun i => x i * ov (e i) g)
        (fun i _ => mul_nonneg (hx i) (hov _ _)) (Finset.mem_univ i)
    have h7 : ∑ j, x i * ov (e i) (u j) / s j = x i * t := by
      rw [ht, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h7]
    rcases ht0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have : x i * t * t ≤ 1 * t := by nlinarith
      exact le_of_mul_le_mul_right this h0
  have hval : ∀ i, x i = ∑ j, x i * ov (e i) (u j) / s j * s j := by
    intro i
    conv_lhs => rw [← mul_one (x i), ← hee i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : s j = 0
    · rw [ov_comm, hz i j h0]; simp
    · rw [ov_comm]; field_simp
  calc ∑ i, x i ^ p ≤ ∑ i, ∑ j, x i * ov (e i) (u j) / s j * s j ^ p := by
        refine Finset.sum_le_sum fun i _ => ?_
        conv_lhs => rw [hval i]
        exact jensen _ _ (fun j => div_nonneg (mul_nonneg (hx i) (hov _ _)) (hs j)) hs (hmass i) hp
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hqX, Complex.ofReal_re, ← Finset.sum_mul, Finset.sum_div]

/-- McCarthy's inequality: `tr (X+Y)^p ≥ tr X^p + tr Y^p`. -/
theorem mccarthy {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) {p : ℝ} (hp : 1 ≤ p) :
    powSum p X + powSum p Y ≤ powSum p (X + Y) := by
  have hS := hX.add hY
  obtain ⟨u, hu, hSu, h1⟩ := spectral' hS
  rw [powSum_psd p hX, powSum_psd p hY, powSum_psd p hS]
  refine (add_le_add (mccarthy_aux hX hS (by simpa using hY) hu hSu h1 hp)
    (mccarthy_aux hY hS (by simpa using hX) hu hSu h1 hp)).trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : (star (u j) ⬝ᵥ (X *ᵥ u j)).re + (star (u j) ⬝ᵥ (Y *ᵥ u j)).re = hS.1.eigenvalues j := by
    rw [← Complex.add_re, ← dotProduct_add, ← add_mulVec]
    conv_lhs => rw [hSu]
    rw [quad_sum, Complex.ofReal_re]
    simp [ov, hu, ite_pow, apply_ite]
  rw [← add_mul, ← add_div, h2]
  by_cases h0 : hS.1.eigenvalues j = 0
  · simp [h0, Real.zero_rpow (by linarith : p ≠ 0)]
  · field_simp

lemma mccarthy_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix n n ℂ) (hX : ∀ i, (X i).PosSemidef)
    {p : ℝ} (hp : 1 ≤ p) : ∑ i ∈ s, powSum p (X i) ≤ powSum p (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powSum_nonneg p _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (mccarthy (hX a) (posSemidef_sum s fun i _ => hX i) hp)

lemma powSum_smul {p b : ℝ} (hb : 0 ≤ b) {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    powSum p ((b : ℂ) • M) = b ^ p * powSum p M := by
  have hbM : ((b : ℂ) • M).PosSemidef := hM.smul (Complex.zero_le_real.mpr hb)
  have h1 : ((b : ℂ) • M)ᴴ * ((b : ℂ) • M) = ((b ^ 2 : ℝ) : ℂ) • (Mᴴ * M) := by
    rw [conjTranspose_smul, smul_mul_smul_comm]; congr 1; simp [sq]
  -- eigenvalues of `b M` through the spectral theorem
  have h2 : ((b : ℂ) • M).charpoly = ∏ i, (Polynomial.X - Polynomial.C (((b * hM.1.eigenvalues i : ℝ)) : ℂ)) := by
    have h := hM.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    set U := (hM.1.eigenvectorUnitary : Matrix n n ℂ)
    have hU : star U * U = 1 := Unitary.coe_star_mul_self _
    have h3 : (b : ℂ) • M = U * (diagonal (fun i => (((b * hM.1.eigenvalues i : ℝ)) : ℂ)) * star U) := by
      conv_lhs => rw [h]
      have : diagonal (fun i => (((b * hM.1.eigenvalues i : ℝ)) : ℂ))
          = (b : ℂ) • diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hM.1.eigenvalues) := by
        rw [← diagonal_smul]; congr 1; ext i; simp
      rw [this, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [h3, charpoly_mul_comm, mul_assoc, hU, mul_one, charpoly_diagonal]
  have h3 := hbM.1.roots_charpoly_eq_eigenvalues
  rw [h2, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)] at h3
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h3
  have h4 := congrArg (Multiset.map (fun z : ℂ => z.re ^ p)) h3
  rw [Multiset.map_map, Multiset.map_map] at h4
  have h5 := congrArg Multiset.sum h4
  rw [powSum_psd p hM, powSum_psd p hbM, Finset.mul_sum]
  refine Eq.trans ?_ (h5.symm.trans ?_)
  · rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp, Complex.ofReal_re]
    rw [Real.mul_rpow hb (hM.eigenvalues_nonneg k)]

lemma powSum_rk {x : n → ℂ} (hx : ∑ i, ‖x i‖ ^ 2 = 1) {p : ℝ} (hp : 1 ≤ p) : powSum p (rk x) = 1 := by
  have hP := rk_psd x
  rw [powSum_psd p hP]
  have hle : ∀ k, hP.1.eigenvalues k ≤ 1 := by
    intro k
    have h1 := (norm_le_iff_psd hP zero_le_one).mp (norm_rk hx).le
    have h2 := h1.dotProduct_mulVec_nonneg (hP.1.eigenvectorBasis k).ofLp
    have h3 := hP.1.mulVec_eigenvectorBasis k
    have h4 : star (hP.1.eigenvectorBasis k).ofLp ⬝ᵥ (hP.1.eigenvectorBasis k).ofLp = 1 := by
      have := orthonormal_iff_ite.mp hP.1.eigenvectorBasis.orthonormal k k
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
      simpa using this
    rw [sub_mulVec, dotProduct_sub, h3] at h2
    simp only [Complex.ofReal_one, one_smul, one_mulVec, h4, dotProduct_smul] at h2
    have h5 := (Complex.le_def.mp h2).1
    simp at h5
    exact h5
  -- `tr (P^2) = tr P = 1`
  have ht : ∑ k, hP.1.eigenvalues k = 1 := by
    have h1 := hP.1.trace_eq_sum_eigenvalues
    have h2 : (rk x).trace = 1 := by
      have h6 := sum_sq x
      rw [hx] at h6
      simp only [trace, diag, rk_apply]; simp_rw [mul_comm (x _)]; rw [h6]; simp
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    simpa using h3.symm
  have ht2 : ∑ k, (hP.1.eigenvalues k) ^ (2 : ℝ) = 1 := by
    rw [← powSum_psd 2 hP]
    unfold powSum
    have hsq : (rk x)ᴴ * rk x = rk x := by
      ext i j
      have h6 := sum_sq x
      rw [hx] at h6
      simp only [Matrix.mul_apply, conjTranspose_apply, rk_apply, star_mul', star_star]
      have : ∀ k, star (x k) * x i * (x k * star (x j)) = (star (x k) * x k) * (x i * star (x j)) := by
        intro k; ring
      simp_rw [this]; rw [← Finset.sum_mul, h6]; simp
    have h1 := (isHermitian_conjTranspose_mul_self (rk x)).trace_eq_sum_eigenvalues
    have h2 : ((rk x)ᴴ * rk x).trace = 1 := by
      rw [hsq, hP.1.trace_eq_sum_eigenvalues, ← Complex.ofReal_one, ← ht]; simp
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    simp only [Complex.one_re, Complex.re_sum] at h3
    rw [h3]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.rpow_two, Real.sq_sqrt ((posSemidef_conjTranspose_mul_self (rk x)).eigenvalues_nonneg k)]
    rfl
  -- so every eigenvalue is 0 or 1
  have h01 : ∀ k, hP.1.eigenvalues k = 0 ∨ hP.1.eigenvalues k = 1 := by
    intro k
    have h1 : ∑ k, (hP.1.eigenvalues k - (hP.1.eigenvalues k) ^ (2 : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, ht, ht2, sub_self]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
      have a := hP.eigenvalues_nonneg k
      have b := hle k
      rw [Real.rpow_two]; nlinarith)).mp h1 k (Finset.mem_univ k)
    rw [Real.rpow_two] at h2
    have : hP.1.eigenvalues k * (1 - hP.1.eigenvalues k) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · right; linarith
  rw [← ht]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases h01 k with h | h
  · rw [h, Real.zero_rpow (by linarith)]
  · rw [h, Real.one_rpow]

/-- `powSum p` is continuous on positive semidefinite matrices. -/
lemma powSum_cfc {p : ℝ} {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    powSum p M = (cfc (fun t : ℝ => t ^ p) M).trace.re := by
  rw [powSum_psd p hM, hM.1.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_comm,
    ← mul_assoc, Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  simp

lemma exists_min_schatten [Nonempty n] {A : Matrix n n ℂ} (hA : A.PosSemidef) {p : ℝ} (hp : 1 ≤ p) :
    ∃ x : n → ℂ, ∑ i, ‖x i‖ ^ 2 = 1 ∧
      ∀ y : n → ℂ, ∑ i, ‖y i‖ ^ 2 = 1 → powSum p (A ⊙ rk x) ≤ powSum p (A ⊙ rk y) := by
  have hc : Continuous fun x : EuclideanSpace ℂ n => powSum p (A ⊙ rk x.ofLp) := by
    have h1 : Continuous fun x : EuclideanSpace ℂ n => A ⊙ rk x.ofLp := by
      apply continuous_matrix
      intro i j
      simp only [hadamard_apply, rk_apply]
      fun_prop
    have h2 : Continuous fun x : EuclideanSpace ℂ n => cfc (fun t : ℝ => t ^ p) (A ⊙ rk x.ofLp) :=
      Continuous.cfc_of_mem_nhdsSet (s := Set.univ) _ Filter.univ_mem h1
        (fun x => (hA.hadamard (rk_psd _)).1)
        (Real.continuous_rpow_const (by linarith)).continuousOn
    have h3 : (fun x : EuclideanSpace ℂ n => powSum p (A ⊙ rk x.ofLp))
        = fun x : EuclideanSpace ℂ n => (cfc (fun t : ℝ => t ^ p) (A ⊙ rk x.ofLp)).trace.re :=
      funext fun x => powSum_cfc (hA.hadamard (rk_psd _))
    rw [h3]
    exact Complex.continuous_re.comp h2.matrix_trace
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  refine ⟨x.ofLp, ?_, fun y hy => ?_⟩
  · rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp hx]; norm_num
  · have : WithLp.toLp 2 y ∈ Metric.sphere (0 : EuclideanSpace ℂ n) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, hy]; simp
    exact hmin this

/-- **Main theorem 3.**  For every Schatten norm, `1 ≤ p < ∞`, the index is attained at a rank one
projection. -/
theorem schatten_attained [Nonempty n] {A : Matrix n n ℂ} (hA : A.PosSemidef) {p : ℝ} (hp : 1 ≤ p) :
    ∃ x : n → ℂ, ∑ i, ‖x i‖ ^ 2 = 1 ∧ schatten p (rk x) = 1 ∧
      normIndex (schatten p) A = schatten p (A ⊙ rk x) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, hx, hmin⟩ := exists_min_schatten hA hp
  have h1 : ∀ y : n → ℂ, ∑ i, ‖y i‖ ^ 2 = 1 → schatten p (rk y) = 1 := fun y hy => by
    unfold schatten; rw [powSum_rk hy hp, Real.one_rpow]
  refine ⟨x, hx, h1 x hx, ?_⟩
  have hnn : 0 ≤ schatten p (A ⊙ rk x) := Real.rpow_nonneg (powSum_nonneg _ _) _
  have hG : IsGreatest {l : ℝ | 0 ≤ l ∧ ∀ B : Matrix n n ℂ, B.PosSemidef →
      l * schatten p B ≤ schatten p (A ⊙ B)} (schatten p (A ⊙ rk x)) := by
    refine ⟨⟨hnn, fun B hB => ?_⟩, ?_⟩
    · obtain ⟨v, hv, hBv, _⟩ := spectral hB
      have hb := hB.eigenvalues_nonneg
      have key : powSum p (A ⊙ rk x) * powSum p B ≤ powSum p (A ⊙ B) := by
        calc powSum p (A ⊙ rk x) * powSum p B
            = ∑ k, powSum p (A ⊙ rk x) * (hB.1.eigenvalues k) ^ p := by
              rw [powSum_psd p hB, Finset.mul_sum]
          _ ≤ ∑ k, powSum p (((hB.1.eigenvalues k : ℝ) : ℂ) • (A ⊙ rk (v k))) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [powSum_smul (hb k) (hA.hadamard (rk_psd _)), mul_comm]
              exact mul_le_mul_of_nonneg_left (hmin _ (hv k)) (Real.rpow_nonneg (hb k) _)
          _ ≤ powSum p (∑ k, ((hB.1.eigenvalues k : ℝ) : ℂ) • (A ⊙ rk (v k))) :=
              mccarthy_sum _ _ (fun k => (hA.hadamard (rk_psd _)).smul
                (Complex.zero_le_real.mpr (hb k))) hp
          _ = powSum p (A ⊙ B) := by
              congr 1
              conv_rhs => rw [hBv]
              ext i j
              simp only [Matrix.sum_apply, Matrix.smul_apply, hadamard_apply, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
      unfold schatten
      rw [← Real.mul_rpow (powSum_nonneg _ _) (powSum_nonneg _ _)]
      exact Real.rpow_le_rpow (mul_nonneg (powSum_nonneg _ _) (powSum_nonneg _ _)) key (by positivity)
    · rintro l ⟨_, hl⟩
      have := hl _ (rk_psd x)
      rwa [h1 x hx, mul_one] at this
  exact hG.csSup_eq

end
end HadIdx

namespace HadIdx

/-- Corach and Stojanoff's first conjecture fails. -/
theorem not_conjecture_one : ¬ ∀ A : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef → minIndex A ≠ 0 →
    minIndex A = spIndex A → ∀ i j, 0 ≤ A i j := by
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := conjecture_one_false
  have := h A₀ h1.posSemidef (by rw [h2]; norm_num) (by rw [h2, h3]) 0 1
  rw [h4] at this
  have := (Complex.le_def.mp this).1
  norm_num at this

/-- Corach and Stojanoff's second conjecture fails. -/
theorem not_conjecture_two : ¬ ∀ N : Matrix (Fin 3) (Fin 3) ℂ → ℝ, IsUnitarilyInvariantNorm N →
    ∀ A : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef →
      ∃ x : Fin 3 → ℂ, ∑ i, ‖x i‖ ^ 2 = 1 ∧ N (A ⊙ rk x) = normIndex N A * N (rk x) := by
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := conjecture_two_false
  obtain ⟨x, hx, he⟩ := h _ h1 _ h2
  obtain ⟨h5, h6⟩ := h4 x hx
  rw [h5, mul_one] at he
  linarith

end HadIdx

#print axioms HadIdx.index_eq_iff
#print axioms HadIdx.not_conjecture_one
#print axioms HadIdx.not_conjecture_two
#print axioms HadIdx.schatten_attained
