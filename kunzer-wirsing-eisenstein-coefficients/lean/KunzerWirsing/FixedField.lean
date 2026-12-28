import KunzerWirsing.Restated
open Polynomial IntermediateField Module

set_option linter.unusedSectionVars false

namespace KW

variable (K : Type) [Field K] (p ρ : ℕ) [hp : Fact p.Prime] [CharP K p]

local notation "F" => RatFunc K
local notation "ι" => algebraMap (R K) (RatFunc K)

/-- `Θ_m(X) = -(h_{m-1}(-X^{q-1}) - Y)`: monic, and `θ_m` is a root. -/
noncomputable def Θ (m : ℕ) : A K := -((μ0 K p ρ (m - 1)).comp (T K p ρ))

lemma T_natDegree (hρ : 1 ≤ ρ) : (T K p ρ).natDegree = p ^ ρ - 1 := by
  unfold T; rw [natDegree_neg, natDegree_X_pow]

lemma q_odd (hp2 : p ≠ 2) : Odd (p ^ ρ) := (hp.out.odd_of_ne_two hp2).pow

lemma Θ_monic (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) (m : ℕ) :
    (Θ K p ρ m).Monic ∧ (Θ K p ρ m).natDegree = (p ^ ρ) ^ (m - 1) * (p ^ ρ - 1) := by
  have hq := q_ge p ρ hρ
  obtain ⟨hm, hd⟩ := μ0_monic K p ρ hρ (m - 1)
  have hTd := T_natDegree K p ρ hρ
  have hTd0 : (T K p ρ).natDegree ≠ 0 := by rw [hTd]; omega
  refine ⟨?_, ?_⟩
  · unfold Monic Θ
    rw [leadingCoeff_neg, leadingCoeff_comp hTd0, hm.leadingCoeff, one_mul, hd]
    have : (T K p ρ).leadingCoeff = -1 := by
      unfold T; rw [leadingCoeff_neg, leadingCoeff_X_pow]
    rw [this, Odd.neg_one_pow ((q_odd p ρ hp2).pow), neg_neg]
  · unfold Θ; rw [natDegree_neg, natDegree_comp, hd, hTd]

lemma Θ_map_constantCoeff (hρ : 1 ≤ ρ) (m : ℕ) :
    (Θ K p ρ m).map (constantCoeff : R K →+* K) =
      -(-X ^ (p ^ ρ - 1)) ^ ((p ^ ρ) ^ (m - 1)) := by
  unfold Θ μ0 T Yc
  rw [Polynomial.map_neg, Polynomial.map_comp, Polynomial.map_sub, h_map_constantCoeff K p ρ hρ,
    map_C, Polynomial.map_neg, Polynomial.map_pow, map_X]
  simp

lemma Θ_eisenstein (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) (m : ℕ) : Irreducible (Θ K p ρ m) := by
  obtain ⟨hm, hd⟩ := Θ_monic K p ρ hp2 hρ m
  have hq := q_ge p ρ hρ
  have hpos : 0 < (p ^ ρ) ^ (m - 1) * (p ^ ρ - 1) :=
    Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hP : (Ideal.span {(X : R K)}).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff]; exact (Ideal.ne_top_iff_one _).mp hP.ne_top
  · intro n hn
    rw [degree_eq_natDegree hm.ne_zero, hd, Nat.cast_lt] at hn
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    have := congrArg (fun f => f.coeff n) (Θ_map_constantCoeff K p ρ hρ m)
    simp only [coeff_map, constantCoeff_apply] at this
    rw [this]
    generalize (p ^ ρ) ^ (m - 1) = N at hn ⊢
    rw [neg_pow, ← pow_mul, coeff_neg, neg_eq_zero,
      show ((-1 : K[X]) ^ N) = C ((-1 : K) ^ N) by simp,
      coeff_C_mul, coeff_X_pow, if_neg (by rw [mul_comm]; omega), mul_zero]
  · rw [degree_eq_natDegree hm.ne_zero, hd]; exact_mod_cast hpos
  · have h0 : (Θ K p ρ m).coeff 0 = X := by
      unfold Θ μ0 Yc
      have hT0 : (T K p ρ).coeff 0 = 0 := by
        unfold T; rw [coeff_neg, coeff_X_pow, if_neg (by omega), neg_zero]
      rw [coeff_neg, coeff_zero_eq_eval_zero, eval_comp, eval_sub, eval_C, ← coeff_zero_eq_eval_zero,
        hT0, ← coeff_zero_eq_eval_zero, h_coeff_zero, zero_sub, neg_neg]
    rw [h0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro hdvd
    have := natDegree_le_of_dvd hdvd X_ne_zero
    simp at this

variable {L : Type} [Field L] [Algebra (RatFunc K) L]

/-- Hypotheses of Section 6.4: Carlitz torsion points `θ_n` for `f = Y`. -/
structure IsCarlitz (θ : ℕ → L) : Prop where
  ne : θ 1 ≠ 0
  one : θ 1 ^ (p ^ ρ) + algebraMap F L (ι X) * θ 1 = 0
  succ : ∀ n, 1 ≤ n → θ (n + 1) ^ (p ^ ρ) + algebraMap F L (ι X) * θ (n + 1) = θ n

lemma aeval_T (x : L) : aeval x ((T K p ρ).map ι) = -x ^ (p ^ ρ - 1) := by
  simp [T]

lemma aeval_Θ (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) {θ : ℕ → L} (hC : IsCarlitz K p ρ θ) (m : ℕ)
    (hm : 1 ≤ m) : aeval (θ m) ((Θ K p ρ m).map ι) = 0 := by
  have hT := carlitz_isTower K p ρ hp2 hρ θ hC.ne hC.one hC.succ
  have := aeval_μ0 K p ρ hT (m - 1)
  rw [show 1 + (m - 1) = m by omega] at this
  unfold Θ
  rw [Polynomial.map_neg, Polynomial.map_comp, aeval_neg, aeval_comp, aeval_T, this, neg_zero]

lemma minpoly_θ (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) {θ : ℕ → L} (hC : IsCarlitz K p ρ θ) (m : ℕ)
    (hm : 1 ≤ m) : minpoly F (θ m) = (Θ K p ρ m).map ι := by
  obtain ⟨hmo, _⟩ := Θ_monic K p ρ hp2 hρ m
  exact (minpoly.eq_of_irreducible_of_monic
    ((hmo.irreducible_iff_irreducible_map_fraction_map).mp (Θ_eisenstein K p ρ hp2 hρ m))
    (aeval_Θ K p ρ hp2 hρ hC m hm) (hmo.map _)).symm

lemma isIntegral_θ (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) {θ : ℕ → L} (hC : IsCarlitz K p ρ θ) (m : ℕ)
    (hm : 1 ≤ m) : IsIntegral F (θ m) :=
  ⟨_, (Θ_monic K p ρ hp2 hρ m).1.map _, by rw [← aeval_def]; exact aeval_Θ K p ρ hp2 hρ hC m hm⟩

/-- `[F_q(Y)(θ_m) : F_q(Y)] = (q-1) q^{m-1}`. -/
theorem finrank_θ (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) {θ : ℕ → L} (hC : IsCarlitz K p ρ θ) (m : ℕ)
    (hm : 1 ≤ m) : finrank F F⟮θ m⟯ = (p ^ ρ) ^ (m - 1) * (p ^ ρ - 1) := by
  rw [adjoin.finrank (isIntegral_θ K p ρ hp2 hρ hC m hm), minpoly_θ K p ρ hp2 hρ hC m hm,
    (Θ_monic K p ρ hp2 hρ m).1.natDegree_map, (Θ_monic K p ρ hp2 hρ m).2]

/-- The constant `c ∈ F_q` inside `F_q(Y)`. -/
noncomputable abbrev cF (c : K) : F := ι (C c)

lemma cF_pow (c : K) (n : ℕ) : cF K c ^ n = cF K (c ^ n) := by simp [cF]

lemma cF_injective : Function.Injective (cF K) :=
  (IsFractionRing.injective (R K) F).comp C_injective

/-- For `c ∈ F_q^*` (so `c^{q-1} = 1`) there is an automorphism of `F_q(Y)(θ_m)` with
`θ_m ↦ c θ_m`: the paper's action of `c ∈ C_{q-1}`. -/
theorem exists_σ (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) {θ : ℕ → L} (hC : IsCarlitz K p ρ θ) (m : ℕ)
    (hm : 1 ≤ m) (c : K) (hc : c ^ (p ^ ρ - 1) = 1) :
    ∃ σ : F⟮θ m⟯ ≃ₐ[F] F⟮θ m⟯,
      σ (AdjoinSimple.gen F (θ m)) = algebraMap F _ (cF K c) * AdjoinSimple.gen F (θ m) := by
  have hint := isIntegral_θ K p ρ hp2 hρ hC m hm
  have : FiniteDimensional F F⟮θ m⟯ := adjoin.finiteDimensional hint
  set g := AdjoinSimple.gen F (θ m)
  set x : F⟮θ m⟯ := algebraMap F _ (cF K c) * g
  have hx : x ∈ (minpoly F (θ m)).aroots F⟮θ m⟯ := by
    rw [mem_aroots]
    refine ⟨(minpoly.ne_zero hint), ?_⟩
    apply Subtype.val_injective
    rw [← (F⟮θ m⟯).val_apply, ← aeval_algHom_apply, minpoly_θ K p ρ hp2 hρ hC m hm]
    have hxL : (F⟮θ m⟯).val x = algebraMap F L (cF K c) * θ m := by
      simp [x, g]
    erw [hxL]
    have hTT : aeval (algebraMap F L (cF K c) * θ m) ((T K p ρ).map ι) =
        aeval (θ m) ((T K p ρ).map ι) := by
      rw [aeval_T, aeval_T, mul_pow, ← map_pow (algebraMap F L), cF_pow, hc]
      simp [cF]
    have := aeval_Θ K p ρ hp2 hρ hC m hm
    unfold Θ at this ⊢
    rw [Polynomial.map_neg, Polynomial.map_comp, aeval_neg, aeval_comp] at this ⊢
    rw [hTT, this]; simp
  let σ0 : F⟮θ m⟯ →ₐ[F] F⟮θ m⟯ := (algHomAdjoinIntegralEquiv F hint).symm ⟨x, hx⟩
  refine ⟨AlgEquiv.ofBijective σ0 (Algebra.IsAlgebraic.algHom_bijective σ0), ?_⟩
  show σ0 g = x
  exact algHomAdjoinIntegralEquiv_symm_apply_gen F hint ⟨x, hx⟩

lemma IsCarlitz.ne_zero {θ : ℕ → L} (hC : IsCarlitz K p ρ θ) (hρ : 1 ≤ ρ) :
    ∀ n, 1 ≤ n → θ n ≠ 0 := by
  have hq := q_ge p ρ hρ
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hC.ne
  | succ n hn ih =>
    intro h0
    have := hC.succ n hn
    rw [h0, zero_pow (by omega), mul_zero, add_zero] at this
    exact ih this.symm

section Fixed

variable (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) {θ : ℕ → L} (hC : IsCarlitz K p ρ θ) (m : ℕ) (hm : 1 ≤ m)

/-- `ϖ_m = -θ_m^{q-1}` as an element of `F_m = F_q(Y)(θ_m)`. -/
noncomputable abbrev ϖF (θ : ℕ → L) (m : ℕ) : F⟮θ m⟯ := -(AdjoinSimple.gen F (θ m)) ^ (p ^ ρ - 1)

lemma fixes_ϖ (θ : ℕ → L) (m : ℕ) (σ : F⟮θ m⟯ ≃ₐ[F] F⟮θ m⟯) (c : K) (hc : c ^ (p ^ ρ - 1) = 1)
    (hσ : σ (AdjoinSimple.gen F (θ m)) = algebraMap F _ (cF K c) * AdjoinSimple.gen F (θ m)) :
    σ (ϖF K p ρ θ m) = ϖF K p ρ θ m := by
  rw [map_neg, map_pow, hσ, mul_pow, ← map_pow, cF_pow, hc]
  simp [cF]

lemma fixes_E (θ : ℕ → L) (m : ℕ) (σ : F⟮θ m⟯ ≃ₐ[F] F⟮θ m⟯) (hσ : σ (ϖF K p ρ θ m) = ϖF K p ρ θ m)
    (x : F⟮θ m⟯) (hx : (x : L) ∈ F⟮-θ m ^ (p ^ ρ - 1)⟯) : σ x = x := by
  set M := fixedField (Subgroup.zpowers σ)
  have hst : Subgroup.zpowers σ ≤ MulAction.stabilizer _ (ϖF K p ρ θ m) :=
    Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hσ)
  have hϖM : ϖF K p ρ θ m ∈ M := by
    rw [mem_fixedField_iff]
    intro f hf
    exact MulAction.mem_stabilizer_iff.mp (hst hf)
  have hle : F⟮-θ m ^ (p ^ ρ - 1)⟯ ≤ lift M := by
    rw [adjoin_simple_le_iff]
    have := (mem_lift (ϖF K p ρ θ m)).mpr hϖM
    simpa using this
  have hxM : x ∈ M := (mem_lift x).mp (hle hx)
  exact (mem_fixedField_iff _ _).mp hxM σ (Subgroup.mem_zpowers σ)

lemma σ_pow_gen (θ : ℕ → L) (m : ℕ) (σ : F⟮θ m⟯ ≃ₐ[F] F⟮θ m⟯) (c : K)
    (hσ : σ (AdjoinSimple.gen F (θ m)) = algebraMap F _ (cF K c) * AdjoinSimple.gen F (θ m))
    (n : ℕ) : (σ ^ n) (AdjoinSimple.gen F (θ m)) =
      algebraMap F _ (cF K (c ^ n)) * AdjoinSimple.gen F (θ m) := by
  induction n with
  | zero => simp [cF]
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, hσ, ← mul_assoc,
      ← map_mul, ← cF_pow, ← cF_pow, ← pow_succ]

lemma algEquiv_ext_gen (θ : ℕ → L) (m : ℕ) (σ τ : F⟮θ m⟯ ≃ₐ[F] F⟮θ m⟯)
    (h : σ (AdjoinSimple.gen F (θ m)) = τ (AdjoinSimple.gen F (θ m))) : σ = τ := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply adjoin_algHom_ext
  intro x hx
  rw [Set.mem_singleton_iff] at hx; subst hx
  exact h

include hp2 hρ hC hm in
/-- **`E_m` is the paper's fixed field.** Let `F_q = K` (`|K| = q`). An element `x` of
`F_m = F_q(Y)(θ_m)` is fixed by every automorphism `θ_m ↦ c θ_m` (`c ∈ F_q^*`, the group
`C_{q-1}` of the paper) iff `x ∈ F_q(Y)(ϖ_m)`. -/
theorem fixedField_eq [Fintype K] (hK : Fintype.card K = p ^ ρ) (x : F⟮θ m⟯) :
    (∀ σ : F⟮θ m⟯ ≃ₐ[F] F⟮θ m⟯, (∃ c : K, c ≠ 0 ∧
        σ (AdjoinSimple.gen F (θ m)) = algebraMap F _ (cF K c) * AdjoinSimple.gen F (θ m)) →
        σ x = x) ↔ (x : L) ∈ F⟮-θ m ^ (p ^ ρ - 1)⟯ := by
  classical
  have hq := q_ge p ρ hρ
  have hcq : ∀ c : K, c ≠ 0 → c ^ (p ^ ρ - 1) = 1 := fun c hc => by
    rw [← hK]; exact FiniteField.pow_card_sub_one_eq_one c hc
  constructor
  swap
  · rintro hx σ ⟨c, hc, hσ⟩
    exact fixes_E K p ρ θ m σ (fixes_ϖ K p ρ θ m σ c (hcq c hc) hσ) x hx
  intro hfix
  have hint := isIntegral_θ K p ρ hp2 hρ hC m hm
  have : FiniteDimensional F F⟮θ m⟯ := adjoin.finiteDimensional hint
  have hT := carlitz_isTower K p ρ hp2 hρ θ hC.ne hC.one hC.succ
  -- a generator of `F_q^*`
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hγo : orderOf γ = p ^ ρ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, Fintype.card_units, hK]
  obtain ⟨σ, hσ⟩ := exists_σ K p ρ hp2 hρ hC m hm (γ : K) (hcq _ γ.ne_zero)
  set g := AdjoinSimple.gen F (θ m)
  have hg0 : g ≠ 0 := by
    intro h0
    exact IsCarlitz.ne_zero K p ρ hC hρ m hm (congrArg Subtype.val h0)
  have hσo : orderOf σ = p ^ ρ - 1 := by
    rw [← hγo, orderOf_eq_orderOf_iff]
    intro n
    rw [← Units.val_eq_one, Units.val_pow_eq_pow_val]
    constructor
    · intro h1
      have := σ_pow_gen K θ m σ (γ : K) hσ n
      rw [h1, AlgEquiv.one_apply] at this
      have h2 : algebraMap F F⟮θ m⟯ (cF K ((γ : K) ^ n)) = 1 := by
        have := mul_right_cancel₀ hg0 (this.symm.trans (one_mul g).symm)
        exact this
      have h3 : cF K ((γ : K) ^ n) = cF K 1 := by
        rw [show cF K 1 = 1 by simp [cF]]
        exact (algebraMap F F⟮θ m⟯).injective (by rw [h2, map_one])
      exact cF_injective K h3
    · intro h1
      apply algEquiv_ext_gen K θ m
      rw [σ_pow_gen K θ m σ (γ : K) hσ n, h1, AlgEquiv.one_apply]
      simp [cF]
  set M := fixedField (Subgroup.zpowers σ)
  have hM : finrank M F⟮θ m⟯ = p ^ ρ - 1 := by
    rw [finrank_fixedField_eq_card, Nat.card_zpowers, hσo]
  have hFm := finrank_θ K p ρ hp2 hρ hC m hm
  have : Module.Free F M := Module.Free.of_divisionRing F M
  have : Module.Free M F⟮θ m⟯ := Module.Free.of_divisionRing M F⟮θ m⟯
  have htow := Module.finrank_mul_finrank F M F⟮θ m⟯
  rw [hM, hFm] at htow
  have hMF : finrank F M = (p ^ ρ) ^ (m - 1) :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < p ^ ρ - 1) htow
  set E := F⟮-θ m ^ (p ^ ρ - 1)⟯
  have hEle : E ≤ F⟮θ m⟯ :=
    adjoin_simple_le_iff.mpr (neg_mem (pow_mem (mem_adjoin_simple_self F _) _))
  have hEF : finrank F E = (p ^ ρ) ^ (m - 1) := by
    have := finrank_base K p ρ hρ hT (m - 1)
    beta_reduce at this
    rw [show 1 + (m - 1) = m by omega] at this
    exact this
  have hE'F : finrank F (restrict hEle) = (p ^ ρ) ^ (m - 1) := by
    rw [← hEF]; exact (restrictAlgEquiv hEle).toLinearEquiv.finrank_eq.symm
  have hσϖ := fixes_ϖ K p ρ θ m σ (γ : K) (hcq _ γ.ne_zero) hσ
  have hst : Subgroup.zpowers σ ≤ MulAction.stabilizer _ (ϖF K p ρ θ m) :=
    Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hσϖ)
  have hle : restrict hEle ≤ M := by
    intro y hy
    rw [mem_fixedField_iff]
    intro f hf
    exact fixes_E K p ρ θ m f (MulAction.mem_stabilizer_iff.mp (hst hf)) y
      ((mem_restrict hEle y).mp hy)
  have heq : restrict hEle = M := eq_of_le_of_finrank_eq hle (by rw [hE'F, hMF])
  have hxM : x ∈ M := by
    have hsx : Subgroup.zpowers σ ≤ MulAction.stabilizer _ x :=
      Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr
        (hfix σ ⟨γ, γ.ne_zero, hσ⟩))
    rw [mem_fixedField_iff]
    intro f hf
    exact MulAction.mem_stabilizer_iff.mp (hsx hf)
  rw [← heq] at hxM
  exact (mem_restrict hEle x).mp hxM

include hp2 hρ hC hm in
/-- Every `c ∈ F_q^*` acts: the group of the paper has all `q - 1` elements. -/
theorem exists_σ_of_ne_zero [Fintype K] (hK : Fintype.card K = p ^ ρ) (c : K) (hc : c ≠ 0) :
    ∃ σ : F⟮θ m⟯ ≃ₐ[F] F⟮θ m⟯,
      σ (AdjoinSimple.gen F (θ m)) = algebraMap F _ (cF K c) * AdjoinSimple.gen F (θ m) :=
  exists_σ K p ρ hp2 hρ hC m hm c (by rw [← hK]; exact FiniteField.pow_card_sub_one_eq_one c hc)

end Fixed

end KW
