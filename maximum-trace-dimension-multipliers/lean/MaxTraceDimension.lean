import Mathlib

open Module Submodule

set_option linter.unusedSectionVars false

namespace TraceDim

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]

theorem exists_split (W : Submodule K U) (h : 2 ≤ finrank K W) :
    ∃ A B : Submodule K U, A ≤ W ∧ B ≤ W ∧ A ⊔ B = W ∧ finrank K A < finrank K W ∧
      finrank K B < finrank K W := by
  have hne : W ≠ ⊥ := by
    intro e; rw [e, finrank_bot] at h; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let v' : W := ⟨v, hv⟩
  have hv'0 : v' ≠ 0 := fun e => hv0 (congrArg Subtype.val e)
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (K ∙ v')
  have h1 : finrank K (K ∙ v') = 1 := finrank_span_singleton hv'0
  have h2 := Submodule.finrank_add_eq_of_isCompl hC'
  have e1 := (Submodule.equivMapOfInjective W.subtype W.injective_subtype (K ∙ v')).finrank_eq
  have e2 := (Submodule.equivMapOfInjective W.subtype W.injective_subtype C').finrank_eq
  refine ⟨(K ∙ v').map W.subtype, C'.map W.subtype, ?_, ?_, ?_, ?_, ?_⟩
  · exact LinearMap.map_le_range.trans (by simp)
  · exact LinearMap.map_le_range.trans (by simp)
  · rw [← Submodule.map_sup, hC'.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  · rw [← e1]; omega
  · rw [← e2]; omega

/-- **Rado's theorem for subspaces** (spanning form). If every subfamily `S` of subspaces spans
dimension at least `|S| - (|ι| - dim U)`, one can pick a vector in each subspace so that the picked
vectors span `U`. -/
theorem rado {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (N : ℕ) (W : ι → Submodule K U), ∑ j, finrank K (W j) = N →
      (∀ S : Finset ι, (S.card : ℤ) - ((Fintype.card ι : ℤ) - finrank K U) ≤
        finrank K ↥(S.sup W)) →
      ∃ w : ι → U, (∀ j, w j ∈ W j) ∧ span K (Set.range w) = ⊤ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro W hN h
  set d : ℤ := (Fintype.card ι : ℤ) - finrank K U
  by_cases hsmall : ∀ j, finrank K (W j) ≤ 1
  · have : ∀ j, ∃ v, W j = K ∙ v := by
      intro j
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hsmall j) with h0 | h1
      · exact ⟨0, by rw [Submodule.finrank_eq_zero] at h0; simp [h0]⟩
      · obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h1
        refine ⟨v, le_antisymm ?_ ((span_singleton_le_iff_mem _ _).2 v.2)⟩
        intro x hx
        obtain ⟨c, hc⟩ := hv ⟨x, hx⟩
        rw [mem_span_singleton]
        exact ⟨c, by simpa using congrArg Subtype.val hc⟩
    choose w hw using this
    refine ⟨fun j => (w j : U), fun j => by rw [hw j]; exact mem_span_singleton_self _, ?_⟩
    have hsup : (Finset.univ : Finset ι).sup W = span K (Set.range w) := by
      rw [Finset.sup_eq_iSup]
      simp only [Finset.mem_univ, iSup_pos, hw]
      rw [← Submodule.span_iUnion]; congr 1; ext x; simp [eq_comm]
    have h1 := h Finset.univ
    rw [hsup, Finset.card_univ] at h1
    apply Submodule.eq_top_of_finrank_eq
    have h2 := Submodule.finrank_le (span K (Set.range w))
    have : (finrank K ↥(span K (Set.range w)) : ℤ) = finrank K U := by
      simp only [d] at h1; omega
    exact_mod_cast this
  · push Not at hsmall
    obtain ⟨j0, hj0⟩ := hsmall
    obtain ⟨A, B, hA, hB, hAB, hAr, hBr⟩ := exists_split (W j0) hj0
    have upd_sum : ∀ X : Submodule K U, finrank K X < finrank K (W j0) →
        ∑ j, finrank K (Function.update W j0 X j) < N := by
      intro X hX
      rw [← hN]
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = j0
        · subst hj; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hj]
      · exact ⟨j0, Finset.mem_univ _, by rw [Function.update_self]; exact hX⟩
    have upd_sup : ∀ (X : Submodule K U) (S : Finset ι), j0 ∈ S →
        S.sup (Function.update W j0 X) = X ⊔ (S.erase j0).sup W := by
      intro X S hS
      conv_lhs => rw [← Finset.insert_erase hS]
      rw [Finset.sup_insert, Function.update_self]
      congr 1
      apply Finset.sup_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have upd_sup' : ∀ (X : Submodule K U) (S : Finset ι), j0 ∉ S →
        S.sup (Function.update W j0 X) = S.sup W := by
      intro X S hS
      apply Finset.sup_congr rfl
      intro j hj
      rw [Function.update_of_ne (fun (e : j = j0) => hS (e ▸ hj))]
    have try_ : ∀ X : Submodule K U, X ≤ W j0 → finrank K X < finrank K (W j0) →
        (∃ w : ι → U, (∀ j, w j ∈ W j) ∧ span K (Set.range w) = ⊤) ∨
        ∃ T : Finset ι, j0 ∉ T ∧ (finrank K ↥(X ⊔ T.sup W) : ℤ) < T.card + 1 - d := by
      intro X hX hXr
      by_cases hok : ∀ S : Finset ι, (S.card : ℤ) - d ≤ finrank K ↥(S.sup (Function.update W j0 X))
      · left
        obtain ⟨w, hw, hspan⟩ := ih _ (upd_sum X hXr) (Function.update W j0 X) rfl hok
        refine ⟨w, fun j => ?_, hspan⟩
        by_cases hj : j = j0
        · subst hj; have := hw j; rw [Function.update_self] at this; exact hX this
        · have := hw j; rwa [Function.update_of_ne hj] at this
      · right
        push Not at hok
        obtain ⟨S, hS⟩ := hok
        by_cases hj : j0 ∈ S
        · refine ⟨S.erase j0, Finset.notMem_erase _ _, ?_⟩
          rw [upd_sup X S hj] at hS
          have := Finset.card_erase_add_one hj
          omega
        · rw [upd_sup' X S hj] at hS
          exact absurd (h S) (not_le.2 hS)
    rcases try_ A hA hAr with hw | ⟨T1, hT1, h1⟩
    · exact hw
    rcases try_ B hB hBr with hw | ⟨T2, hT2, h2⟩
    · exact hw
    exfalso
    have key := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ T1.sup W) (B ⊔ T2.sup W)
    have hsup : (A ⊔ T1.sup W) ⊔ (B ⊔ T2.sup W) = (insert j0 (T1 ∪ T2)).sup W := by
      rw [Finset.sup_insert, Finset.sup_union, ← hAB]
      ac_rfl
    have hinf : (T1 ∩ T2).sup W ≤ (A ⊔ T1.sup W) ⊓ (B ⊔ T2.sup W) :=
      le_inf ((Finset.sup_mono Finset.inter_subset_left).trans le_sup_right)
        ((Finset.sup_mono Finset.inter_subset_right).trans le_sup_right)
    have hi := Submodule.finrank_mono hinf
    have hU := h (insert j0 (T1 ∪ T2))
    have hI := h (T1 ∩ T2)
    rw [← hsup] at hU
    rw [Finset.card_insert_of_notMem (by simp [hT1, hT2])] at hU
    have hc := Finset.card_union_add_card_inter T1 T2
    push_cast at hU
    omega


section codes

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {n : ℕ}

open Classical in
/-- The support of a code: the coordinates where some codeword is nonzero. -/
noncomputable def supp (D : Submodule L (Fin n → L)) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∃ x ∈ D, x j ≠ 0

/-- The coordinatewise trace `F_{q^m}^n → F_q^n`. -/
noncomputable def trMap : (Fin n → L) →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun j => (Algebra.trace K L).comp (LinearMap.proj j)

@[simp] theorem trMap_apply (x : Fin n → L) (j : Fin n) :
    trMap K x j = Algebra.trace K L (x j) := rfl

/-- Multiplying coordinatewise by a multiplier vector `a`. -/
def scale (a : Fin n → L) : (Fin n → L) →ₗ[L] (Fin n → L) where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' c x := by ext j; simp [mul_left_comm]

/-- The code `C` has maximum trace dimension: `dim_K Tr(C) = m · dim_L C`. -/
def MaxTraceDim (C : Submodule L (Fin n → L)) : Prop :=
  finrank K ↥((C.restrictScalars K).map (trMap K)) = finrank K L * finrank L C

variable {K}

theorem finrank_restrict (C : Submodule L (Fin n → L)) :
    finrank K ↥(C.restrictScalars K) = finrank K L * finrank L C := by
  rw [Module.finrank_mul_finrank K L ↥C]; rfl

/-- Maximum trace dimension means the trace map is injective on the code. -/
theorem maxTraceDim_iff (C : Submodule L (Fin n → L)) :
    MaxTraceDim K C ↔ ∀ x ∈ C, trMap K x = 0 → x = 0 := by
  let f := trMap K ∘ₗ (C.restrictScalars K).subtype
  have hr : LinearMap.range f = (C.restrictScalars K).map (trMap K) := by
    simp [f, LinearMap.range_comp]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, finrank_restrict] at hrn
  unfold MaxTraceDim
  constructor
  · intro h x hx hx0
    have hk : finrank K ↥(LinearMap.ker f) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at hk
    have : (⟨x, hx⟩ : ↥(C.restrictScalars K)) ∈ LinearMap.ker f := hx0
    rw [hk] at this
    simpa using congrArg Subtype.val ((Submodule.mem_bot K).1 this)
  · intro h
    have hk : LinearMap.ker f = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [Submodule.mem_bot]
      exact Subtype.ext (h y.1 y.2 hy)
    rw [hk, finrank_bot] at hrn
    omega

theorem finrank_map_scale {a : Fin n → L} (ha : ∀ j, a j ≠ 0) (C : Submodule L (Fin n → L)) :
    finrank L ↥(C.map (scale a)) = finrank L C := by
  have hinj : Function.Injective (scale a) := by
    intro x y h
    ext j
    have := congrFun h j
    simp only [scale, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply] at this
    exact mul_left_cancel₀ (ha j) this
  exact (Submodule.equivMapOfInjective _ hinj C).finrank_eq.symm

/-- **Lemma 2 (Lemma 6 in the journal version).** -/
theorem support_bound_of_maxTraceDim {a : Fin n → L} (ha : ∀ j, a j ≠ 0)
    {C : Submodule L (Fin n → L)} (hC : MaxTraceDim K (C.map (scale a)))
    (D : Submodule L (Fin n → L)) (hD : D ≤ C) :
    finrank K L * finrank L D ≤ (supp D).card := by
  rw [maxTraceDim_iff] at hC
  let g : ↥(D.restrictScalars K) →ₗ[K] (↥(supp D) → K) :=
    LinearMap.pi fun j => (Algebra.trace K L).comp
      ((LinearMap.proj (j : Fin n)).comp ((scale a).restrictScalars K ∘ₗ (D.restrictScalars K).subtype))
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have h0 : scale a x.1 = 0 := by
      apply hC _ ⟨x.1, hD x.2, rfl⟩
      ext j
      by_cases hj : j ∈ supp D
      · have := congrFun hx ⟨j, hj⟩
        simpa [g] using this
      · have : x.1 j = 0 := by
          by_contra hne
          apply hj
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x.1, x.2, hne⟩
        simp [scale, this]
    apply Subtype.ext
    ext j
    have := congrFun h0 j
    simp only [scale, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Pi.zero_apply] at this
    simpa using (mul_eq_zero.1 this).resolve_left (ha j)
  have := LinearMap.finrank_le_finrank_of_injective hg
  rw [finrank_restrict, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  exact this

variable [Algebra.IsSeparable K L]

theorem eq_zero_of_trace (y : L) (h : ∀ a : L, Algebra.trace K L (a * y) = 0) : y = 0 := by
  apply (traceForm_nondegenerate K L).1 y
  intro a
  simpa [Algebra.traceForm_apply, mul_comm] using h a

/-- The functional `x ↦ Tr(a x_j)` on the code, as a function of `a`. -/
noncomputable def coordFun (C : Submodule L (Fin n → L)) (j : Fin n) :
    L →ₗ[K] Module.Dual K ↥(C.restrictScalars K) where
  toFun a := (Algebra.trace K L).comp ((LinearMap.mulLeft K a).comp
    ((LinearMap.proj j).comp (C.restrictScalars K).subtype))
  map_add' a b := by ext x; simp [add_mul]
  map_smul' c a := by ext x; simp

@[simp] theorem coordFun_apply (C : Submodule L (Fin n → L)) (j : Fin n) (a : L)
    (x : ↥(C.restrictScalars K)) : coordFun C j a x = Algebra.trace K L (a * x.1 j) := rfl

/-- **The converse of Lemma 2, conjectured by Erdélyi, Hegedüs, Kiss and Nagy.** If every
nonzero subcode `D` of `C` has support of size at least `m · dim D` (that is, `d_i(C) ≥ i m` for
all `i`), then some multiplier vector gives a code of maximum trace dimension. -/
theorem exists_multiplier (C : Submodule L (Fin n → L))
    (hC : ∀ D : Submodule L (Fin n → L), D ≤ C → D ≠ ⊥ → finrank K L * finrank L D ≤ (supp D).card) :
    ∃ a : Fin n → L, (∀ j, a j ≠ 0) ∧ MaxTraceDim K (C.map (scale a)) := by
  classical
  set V := C.restrictScalars K
  let W : Fin n → Submodule K (Module.Dual K ↥V) := fun j => LinearMap.range (coordFun C j)
  -- the subcode vanishing on `S`
  let DS : Finset (Fin n) → Submodule L (Fin n → L) := fun S =>
    C ⊓ ⨅ j ∈ S, LinearMap.ker (LinearMap.proj j)
  have mem_DS : ∀ S x, x ∈ DS S ↔ x ∈ C ∧ ∀ j ∈ S, x j = 0 := by
    intro S x; simp [DS, Submodule.mem_iInf]
  have coann : ∀ S : Finset (Fin n), ∀ x : ↥V,
      x ∈ (S.sup W).dualCoannihilator ↔ ∀ j ∈ S, x.1 j = 0 := by
    intro S x
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · intro h j hj
      apply eq_zero_of_trace (K := K)
      intro a
      have := h (coordFun C j a) (Finset.le_sup (f := W) hj ⟨a, rfl⟩)
      rwa [coordFun_apply] at this
    · intro h φ hφ
      have : S.sup W ≤ LinearMap.ker (Module.Dual.eval K ↥V x) := by
        apply Finset.sup_le
        rintro j hj _ ⟨a, rfl⟩
        rw [LinearMap.mem_ker, Module.Dual.eval_apply, coordFun_apply, h j hj, mul_zero, map_zero]
      exact this hφ
  have hrado : ∀ S : Finset (Fin n), (S.card : ℤ) - ((Fintype.card (Fin n) : ℤ) -
      finrank K (Module.Dual K ↥V)) ≤ finrank K ↥(S.sup W) := by
    intro S
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq (S.sup W)
    have h2 : finrank K ↥(S.sup W).dualCoannihilator = finrank K L * finrank L ↥(DS S) := by
      rw [← finrank_restrict]
      let e : ↥(S.sup W).dualCoannihilator ≃ₗ[K] ↥((DS S).restrictScalars K) :=
        { toFun := fun x => ⟨x.1.1, (mem_DS S _).2 ⟨x.1.2, (coann S x.1).1 x.2⟩⟩
          invFun := fun y => ⟨⟨y.1, ((mem_DS S _).1 y.2).1⟩,
            (coann S _).2 ((mem_DS S _).1 y.2).2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have h3 : finrank K L * finrank L ↥(DS S) ≤ n - S.card := by
      by_cases hb : DS S = ⊥
      · rw [hb, finrank_bot]; omega
      · have := hC (DS S) inf_le_left hb
        refine this.trans ?_
        have hsub : supp (DS S) ⊆ Finset.univ \ S := by
          intro j hj
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨x, hx, hxj⟩ := hj
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact fun hjS => hxj (((mem_DS S x).1 hx).2 j hjS)
        have := Finset.card_le_card hsub
        rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin] at this
    have h4 : finrank K (Module.Dual K ↥V) = finrank K L * finrank L C := by
      rw [Subspace.dual_finrank_eq, finrank_restrict]
    have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
    rw [Fintype.card_fin, h4]
    rw [h2] at h1
    have : finrank K ↥V = finrank K L * finrank L C := finrank_restrict C
    omega
  obtain ⟨w, hw, hspan⟩ := TraceDim.rado _ W rfl hrado
  choose b hb using hw
  let a : Fin n → L := fun j => if b j = 0 then 1 else b j
  refine ⟨a, fun j => by by_cases h : b j = 0 <;> simp [a, h], ?_⟩
  rw [maxTraceDim_iff]
  rintro _ ⟨y, hy, rfl⟩ h0
  have hall : ∀ j, w j ⟨y, hy⟩ = 0 := by
    intro j
    rw [← hb j]
    by_cases h : b j = 0
    · rw [h, map_zero, LinearMap.zero_apply]
    · have := congrFun h0 j
      rw [coordFun_apply]
      simpa [scale, a, h] using this
  have hz : (⟨y, hy⟩ : ↥V) = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have : span K (Set.range w) ≤ LinearMap.ker (Module.Dual.eval K ↥V ⟨y, hy⟩) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp [hall j]
    exact this (hspan ▸ Submodule.mem_top)
  have hy0 : y = 0 := congrArg Subtype.val hz
  simp [hy0, scale]

/-- **Main theorem.** A code has a multiplier vector giving maximum trace dimension if and only if
`d_i(C) ≥ i m` for every `i`. -/
theorem exists_multiplier_iff (C : Submodule L (Fin n → L)) :
    (∃ a : Fin n → L, (∀ j, a j ≠ 0) ∧ MaxTraceDim K (C.map (scale a))) ↔
      ∀ D : Submodule L (Fin n → L), D ≤ C → D ≠ ⊥ →
        finrank K L * finrank L D ≤ (supp D).card :=
  ⟨fun ⟨_, ha, h⟩ D hD _ => support_bound_of_maxTraceDim ha h D hD, exists_multiplier C⟩

end codes

/-- The paper's setting: `K = F_q` and `L = F_{q^m}` finite fields. -/
theorem exists_multiplier_iff_finite {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] {n : ℕ} (C : Submodule L (Fin n → L)) :
    (∃ a : Fin n → L, (∀ j, a j ≠ 0) ∧ MaxTraceDim K (C.map (scale a))) ↔
      ∀ D : Submodule L (Fin n → L), D ≤ C → D ≠ ⊥ →
        finrank K L * finrank L D ≤ (supp D).card := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  exact exists_multiplier_iff C

end TraceDim

#print axioms TraceDim.exists_multiplier_iff
#print axioms TraceDim.exists_multiplier_iff_finite
