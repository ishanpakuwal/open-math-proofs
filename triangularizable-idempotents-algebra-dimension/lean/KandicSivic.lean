import Mathlib
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Matrix Polynomial

namespace KS
variable {m : ℕ}

/-- rows with index `≥ k` vanish -/
def RZ (k : ℕ) (X : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) : Prop := ∀ i j, k ≤ i.val → X i j = 0

lemma RZ_step (T X : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (hT : T.BlockTriangular id)
    (k : Fin (m+1)) (hX : RZ (k.val+1) X) : RZ k.val ((T - T k k • (1 : Matrix _ _ ℂ)) * X) := by
  intro i j hi
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  apply Finset.sum_eq_zero; intro l _
  rcases lt_trichotomy l i with h | h | h
  · have h0 : T i l = 0 := hT h
    have : i ≠ l := (ne_of_lt h).symm
    simp [h0, this]
  · subst h
    by_cases hik : l = k
    · subst hik; simp
    · have hv : l.val ≠ k.val := fun e => hik (Fin.ext e)
      have : X l j = 0 := hX l j (by omega)
      simp [this]
  · have : X l j = 0 := hX l j (by have : i.val < l.val := h; omega)
    simp [this]

noncomputable def G (u : Fin (m+1) → ℂ) (d : ℕ) : ℂ[X] :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin (m+1) => m + 1 - d ≤ i.val), (X - C (u i))

lemma aeval_X_sub_C' (T : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (a : ℂ) :
    aeval T (X - C a) = T - a • (1 : Matrix _ _ ℂ) := by
  simp [Algebra.algebraMap_eq_smul_one]

lemma G_RZ (T : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (hT : T.BlockTriangular id) :
    ∀ d, d ≤ m + 1 → RZ (m + 1 - d) (aeval T (G (fun i => T i i) d)) := by
  intro d
  induction d with
  | zero =>
    intro _ i j hi; exact absurd hi (by have := i.isLt; omega)
  | succ d ih =>
    intro hd
    have hk : m - d < m + 1 := by omega
    set k : Fin (m+1) := ⟨m - d, hk⟩
    have hset : Finset.univ.filter (fun i : Fin (m+1) => m + 1 - (d+1) ≤ i.val) =
        insert k (Finset.univ.filter (fun i : Fin (m+1) => m + 1 - d ≤ i.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k]
      constructor
      · intro h; by_cases e : i.val = m - d
        · left; exact Fin.ext e
        · right; omega
      · rintro (h | h)
        · subst h; simp
        · omega
    have hnot : k ∉ Finset.univ.filter (fun i : Fin (m+1) => m + 1 - d ≤ i.val) := by
      simp [k]; omega
    unfold G
    rw [hset, Finset.prod_insert hnot, map_mul, aeval_X_sub_C']
    have := RZ_step T _ hT k (by
      have h2 := ih (by omega)
      have e : k.val + 1 = m + 1 - d := by simp [k]; omega
      rw [e]; exact h2)
    have e : m + 1 - (d + 1) = k.val := by simp [k]
    rw [e]; exact this


section Alg
variable (E F : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)

def P : Matrix (Fin (m+1)) (Fin (m+1)) ℂ := (2:ℂ) • E - 1
def U : Matrix (Fin (m+1)) (Fin (m+1)) ℂ := P E * P F

variable {E F}

lemma P_sq (hE : IsIdempotentElem E) : P E * P E = 1 := by
  unfold P
  have h : E * E = E := hE
  calc ((2:ℂ) • E - 1) * ((2:ℂ) • E - 1) = (4:ℂ) • (E * E) - (4:ℂ) • E + 1 := by
        simp only [sub_mul, mul_sub, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one]; module
    _ = 1 := by rw [h]; abel

lemma U_mul_QP (hE : IsIdempotentElem E) (hF : IsIdempotentElem F) :
    U E F * (P F * P E) = 1 := by
  unfold U
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P F), P_sq hF, Matrix.one_mul, P_sq hE]

lemma QP_mul_U (hE : IsIdempotentElem E) (hF : IsIdempotentElem F) :
    (P F * P E) * U E F = 1 := by
  unfold U
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P E), P_sq hE, Matrix.one_mul, P_sq hF]

/-- `U⁻¹ = QP` is a polynomial in `U`. -/
lemma inv_poly (hE : IsIdempotentElem E) (hF : IsIdempotentElem F) :
    ∃ r : ℂ[X], aeval (U E F) r = P F * P E := by
  set χ := (U E F).charpoly
  have hCH : aeval (U E F) χ = 0 := aeval_self_charpoly _
  have hdet : (U E F).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det (U_mul_QP hE hF)
    rw [det_mul, h0, zero_mul, det_one] at this; exact zero_ne_one this
  have hc : χ.coeff 0 ≠ 0 := by
    intro h0; apply hdet
    rw [det_eq_sign_charpoly_coeff, h0, mul_zero]
  refine ⟨-(χ.coeff 0)⁻¹ • χ.divX, ?_⟩
  have hsplit := X_mul_divX_add χ
  have h1 : U E F * aeval (U E F) χ.divX + (χ.coeff 0) • (1 : Matrix _ _ ℂ) = 0 := by
    have := congrArg (aeval (U E F)) hsplit
    rw [hCH, map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at this
    exact this
  have h2 : U E F * (-(χ.coeff 0)⁻¹ • aeval (U E F) χ.divX) = 1 := by
    rw [Matrix.mul_smul]
    have : U E F * aeval (U E F) χ.divX = -((χ.coeff 0) • (1 : Matrix _ _ ℂ)) := eq_neg_of_add_eq_zero_left h1
    rw [this, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hc]; simp
  rw [map_smul]
  calc -(χ.coeff 0)⁻¹ • aeval (U E F) χ.divX
      = (P F * P E) * U E F * (-(χ.coeff 0)⁻¹ • aeval (U E F) χ.divX) := by
        rw [QP_mul_U hE hF, Matrix.one_mul]
    _ = P F * P E := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

lemma conj_pow (hE : IsIdempotentElem E) (T : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (k : ℕ) :
    P E * T ^ k * P E = (P E * T * P E) ^ k := by
  induction k with
  | zero => simp [P_sq hE]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc P E * (T ^ k * T) * P E = P E * T ^ k * (P E * P E) * T * P E := by
          rw [P_sq hE]; simp [Matrix.mul_assoc]
      _ = P E * T ^ k * P E * (P E * T * P E) := by simp [Matrix.mul_assoc]

lemma conj_aeval (hE : IsIdempotentElem E) (T : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (f : ℂ[X]) :
    P E * aeval T f * P E = aeval (P E * T * P E) f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hf, hg]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, ← conj_pow hE]
    simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

lemma PUP (hE : IsIdempotentElem E) : P E * U E F * P E = P F * P E := by
  unfold U; rw [← Matrix.mul_assoc, P_sq hE, Matrix.one_mul]

lemma aeval_mul_P (hE : IsIdempotentElem E) (r : ℂ[X]) (hr : aeval (U E F) r = P F * P E) (f : ℂ[X]) :
    aeval (U E F) f * P E = P E * aeval (U E F) (f.comp r) := by
  have h := conj_aeval hE (U E F) f
  rw [PUP hE, ← hr, ← aeval_comp] at h
  rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, P_sq hE, Matrix.one_mul]

/-- The algebra generated by `E` and `F` is contained in `ℂ[U] + P ℂ[U]`. -/
def Wsub (hE : IsIdempotentElem E) (hF : IsIdempotentElem F) :
    Subalgebra ℂ (Matrix (Fin (m+1)) (Fin (m+1)) ℂ) where
  carrier := {Y | ∃ f g : ℂ[X], Y = aeval (U E F) f + P E * aeval (U E F) g}
  mul_mem' := by
    rintro _ _ ⟨f, g, rfl⟩ ⟨h, k, rfl⟩
    obtain ⟨r, hr⟩ := inv_poly hE hF
    refine ⟨f * h + g.comp r * k, g * h + f.comp r * k, ?_⟩
    have e1 := aeval_mul_P (F := F) hE r hr f
    have e2 := aeval_mul_P (F := F) hE r hr g
    have e3 : P E * aeval (U E F) g * (P E * aeval (U E F) k) = aeval (U E F) (g.comp r) * aeval (U E F) k := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (P E) (aeval (U E F) g), e2, ← Matrix.mul_assoc, P_sq hE,
        Matrix.one_mul]
    have e4 : aeval (U E F) f * (P E * aeval (U E F) k) = P E * (aeval (U E F) (f.comp r) * aeval (U E F) k) := by
      rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc]
    have e5 : aeval (U E F) g * aeval (U E F) h = aeval (U E F) h * aeval (U E F) g := by
      rw [← map_mul, ← map_mul, mul_comm]
    simp only [map_add, map_mul, Matrix.add_mul, Matrix.mul_add]
    rw [e3, e4, Matrix.mul_assoc (P E) (aeval (U E F) g) (aeval (U E F) h)]
    abel
  add_mem' := by
    rintro _ _ ⟨f, g, rfl⟩ ⟨h, k, rfl⟩
    exact ⟨f + h, g + k, by simp only [map_add, Matrix.mul_add]; abel⟩
  algebraMap_mem' := fun c => ⟨C c, 0, by simp⟩

lemma E_mem (hE : IsIdempotentElem E) (hF : IsIdempotentElem F) : E ∈ Wsub hE hF := by
  refine ⟨C (1/2), C (1/2), ?_⟩
  simp only [aeval_C, Algebra.algebraMap_eq_smul_one, P, Matrix.mul_smul, Matrix.mul_one]
  ext i j; simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply]; ring

lemma F_mem (hE : IsIdempotentElem E) (hF : IsIdempotentElem F) : F ∈ Wsub hE hF := by
  refine ⟨C (1/2), C (1/2) * X, ?_⟩
  have hQ : P E * U E F = P F := by unfold U; rw [← Matrix.mul_assoc, P_sq hE, Matrix.one_mul]
  simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul]
  rw [hQ]; unfold P
  ext i j; simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply]; ring

lemma adjoin_le (hE : IsIdempotentElem E) (hF : IsIdempotentElem F) :
    Algebra.adjoin ℂ ({E, F} : Set _) ≤ Wsub hE hF := by
  rw [Algebra.adjoin_le_iff]
  intro x hx
  rcases hx with rfl | rfl
  · exact E_mem hE hF
  · exact F_mem hE hF

end Alg

section Dim
variable {E F : Matrix (Fin (m+1)) (Fin (m+1)) ℂ}

lemma aeval_eq_sum (T : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (f : ℂ[X]) :
    ∃ c : ℕ → ℂ, aeval T f = ∑ k ∈ Finset.range (m+1), c k • T ^ k := by
  set χ := T.charpoly
  have hmon : χ.Monic := charpoly_monic T
  have hdeg : χ.natDegree = m + 1 := by rw [charpoly_natDegree_eq_dim]; simp
  have h1 : aeval T f = aeval T (f %ₘ χ) := by
    conv_lhs => rw [← modByMonic_add_div f χ]
    rw [map_add, map_mul, aeval_self_charpoly, zero_mul, add_zero]
  have h2 : (f %ₘ χ).natDegree < m + 1 := by
    by_cases h0 : f %ₘ χ = 0
    · rw [h0]; simp
    · have := degree_modByMonic_lt f hmon
      rw [← hdeg]; exact natDegree_lt_natDegree h0 this
  exact ⟨fun k => (f %ₘ χ).coeff k, by rw [h1, aeval_eq_sum_range' h2]⟩

noncomputable def Sset (E F : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) : Finset (Matrix (Fin (m+1)) (Fin (m+1)) ℂ) :=
  (Finset.range m).image (fun k => U E F ^ k) ∪ (Finset.range (m+1)).image (fun k => P E * U E F ^ k)

lemma Sset_card : (Sset E F).card ≤ 2 * m + 1 := by
  unfold Sset
  calc _ ≤ ((Finset.range m).image (fun k => U E F ^ k)).card +
        ((Finset.range (m+1)).image (fun k => P E * U E F ^ k)).card := Finset.card_union_le _ _
    _ ≤ (Finset.range m).card + (Finset.range (m+1)).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * m + 1 := by simp; ring

lemma PU_mem (k : ℕ) (hk : k < m + 1) : P E * U E F ^ k ∈ Submodule.span ℂ (Sset E F : Set _) :=
  Submodule.subset_span (by simp [Sset]; right; exact ⟨k, Nat.lt_succ_iff.1 hk, rfl⟩)

lemma Upow_mem (k : ℕ) (hk : k < m) : U E F ^ k ∈ Submodule.span ℂ (Sset E F : Set _) :=
  Submodule.subset_span (by simp [Sset]; left; exact ⟨k, hk, rfl⟩)

lemma P_tri (hEt : E.BlockTriangular id) : (P E).BlockTriangular id := by
  intro i j h
  have hij : i ≠ j := (ne_of_lt h).symm
  simp [P, Matrix.sub_apply, Matrix.smul_apply, hEt h, Matrix.one_apply, hij]

lemma P00_sq (hE : IsIdempotentElem E) (hEt : E.BlockTriangular id) : P E 0 0 * P E 0 0 = 1 := by
  have h := congrFun (congrFun (P_sq hE) 0) 0
  rw [Matrix.mul_apply, Finset.sum_eq_single 0] at h
  · simpa using h
  · intro l _ hl
    have : P E l 0 = 0 := P_tri hEt (show (0 : Fin (m+1)) < l from Fin.pos_iff_ne_zero.2 hl)
    simp [this]
  · simp

lemma P_mul_RZ (hEt : E.BlockTriangular id) (X : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (hX : RZ 1 X) :
    P E * X = P E 0 0 • X := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_eq_single 0]
  · by_cases hi : i = 0
    · subst hi; rfl
    · have h1 : X i j = 0 := hX i j (by have := Fin.pos_iff_ne_zero.2 hi; exact this)
      have h2 : P E i 0 = 0 := P_tri hEt (Fin.pos_iff_ne_zero.2 hi)
      simp [h1, h2]
  · intro l _ hl
    have : X l j = 0 := hX l j (Fin.pos_iff_ne_zero.2 hl)
    simp [this]
  · simp

lemma filter_one : Finset.univ.filter (fun i : Fin (m+1) => m + 1 - m ≤ i.val) = Finset.univ.erase 0 := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
  rw [Fin.ext_iff, Fin.val_zero]; omega

lemma G_monic (u : Fin (m+1) → ℂ) : (G u m).Monic := by
  unfold G; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _

lemma G_natDegree (u : Fin (m+1) → ℂ) : (G u m).natDegree = m := by
  unfold G
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  rw [filter_one, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp

lemma key_mem (hE : IsIdempotentElem E) (_hF : IsIdempotentElem F)
    (hEt : E.BlockTriangular id) (hFt : F.BlockTriangular id) :
    U E F ^ m ∈ Submodule.span ℂ (Sset E F : Set _) := by
  have hUt : (U E F).BlockTriangular id := (P_tri hEt).mul (P_tri hFt)
  set g := G (fun i => U E F i i) m
  have hRZ : RZ 1 (aeval (U E F) g) := by
    have := G_RZ (U E F) hUt m (by omega); simpa using this
  have hPg := P_mul_RZ hEt _ hRZ
  have hp := P00_sq hE hEt
  have hp0 : P E 0 0 ≠ 0 := by intro h; rw [h] at hp; simp at hp
  have hmon := G_monic (fun i => U E F i i)
  have hdeg := G_natDegree (fun i => U E F i i)
  have hsum := aeval_eq_sum_range' (p := g) (x := U E F) (n := m + 1) (by rw [hdeg]; omega)
  rw [Finset.sum_range_succ] at hsum
  have hlead : g.coeff m = 1 := by
    have := hmon.leadingCoeff; rwa [leadingCoeff, hdeg] at this
  rw [hlead, one_smul] at hsum
  have hU : U E F ^ m = aeval (U E F) g - ∑ k ∈ Finset.range m, g.coeff k • U E F ^ k := by
    rw [hsum]; abel
  have hg : aeval (U E F) g = (P E 0 0)⁻¹ • (P E * aeval (U E F) g) := by
    rw [hPg, smul_smul, inv_mul_cancel₀ hp0, one_smul]
  rw [hU]
  refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
    (Upow_mem k (Finset.mem_range.1 hk)))
  rw [hg]
  refine Submodule.smul_mem _ _ ?_
  have hsum' := aeval_eq_sum_range' (p := g) (x := U E F) (n := m + 1) (by rw [hdeg]; omega)
  rw [hsum', Finset.mul_sum]
  exact Submodule.sum_mem _ fun k hk => by
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ _ (PU_mem k (Finset.mem_range.1 hk))

lemma Upow_mem' (hE : IsIdempotentElem E) (hF : IsIdempotentElem F)
    (hEt : E.BlockTriangular id) (hFt : F.BlockTriangular id) (k : ℕ) (hk : k < m + 1) :
    U E F ^ k ∈ Submodule.span ℂ (Sset E F : Set _) := by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
  · exact Upow_mem k h
  · subst h; exact key_mem hE hF hEt hFt

/-- **Main theorem.** Two idempotent `n × n` complex matrices that are simultaneously upper
triangular generate a unital algebra of dimension at most `2n − 1` (here `n = m + 1`). -/
theorem finrank_adjoin_le (hE : IsIdempotentElem E) (hF : IsIdempotentElem F)
    (hEt : E.BlockTriangular id) (hFt : F.BlockTriangular id) :
    Module.finrank ℂ (Algebra.adjoin ℂ ({E, F} : Set (Matrix (Fin (m+1)) (Fin (m+1)) ℂ))) ≤ 2 * m + 1 := by
  have hle : Subalgebra.toSubmodule (Algebra.adjoin ℂ ({E, F} : Set _)) ≤
      Submodule.span ℂ (Sset E F : Set _) := by
    intro Y hY
    obtain ⟨f, g, rfl⟩ := adjoin_le hE hF hY
    obtain ⟨c, hc⟩ := aeval_eq_sum (U E F) f
    obtain ⟨d, hd⟩ := aeval_eq_sum (U E F) g
    rw [hc, hd, Finset.mul_sum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
      (Upow_mem' hE hF hEt hFt k (Finset.mem_range.1 hk))) (Submodule.sum_mem _ fun k hk => ?_)
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ _ (PU_mem k (Finset.mem_range.1 hk))
  calc Module.finrank ℂ (Algebra.adjoin ℂ ({E, F} : Set _))
      = Module.finrank ℂ (Subalgebra.toSubmodule (Algebra.adjoin ℂ ({E, F} : Set _))) := rfl
    _ ≤ Module.finrank ℂ (Submodule.span ℂ (Sset E F : Set _)) := Submodule.finrank_mono hle
    _ ≤ (Sset E F).card := finrank_span_finset_le_card _
    _ ≤ 2 * m + 1 := Sset_card

/-- conjugation by an invertible matrix, as an algebra automorphism -/
noncomputable def conjAlg (S : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (hS : IsUnit S.det) :
    Matrix (Fin (m+1)) (Fin (m+1)) ℂ ≃ₐ[ℂ] Matrix (Fin (m+1)) (Fin (m+1)) ℂ where
  toFun X := S⁻¹ * X * S
  invFun X := S * X * S⁻¹
  left_inv X := by
    simp only [← Matrix.mul_assoc, mul_nonsing_inv S hS, Matrix.one_mul]
    rw [Matrix.mul_assoc, mul_nonsing_inv S hS, Matrix.mul_one]
  right_inv X := by
    simp only [← Matrix.mul_assoc, nonsing_inv_mul S hS, Matrix.one_mul]
    rw [Matrix.mul_assoc, nonsing_inv_mul S hS, Matrix.mul_one]
  map_mul' X Y := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S (S⁻¹), mul_nonsing_inv S hS, Matrix.one_mul]
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, nonsing_inv_mul S hS]

/-- **Main theorem, similarity form.** If some invertible `S` makes `S⁻¹ E S` and `S⁻¹ F S`
upper triangular (i.e. `E`, `F` are simultaneously triangularizable), the unital algebra
generated by the idempotents `E`, `F` has dimension at most `2n − 1`, `n = m + 1`. -/
theorem finrank_adjoin_le_of_triangularizable (S : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (hS : IsUnit S.det)
    (hE : IsIdempotentElem E) (hF : IsIdempotentElem F)
    (hEt : (S⁻¹ * E * S).BlockTriangular id) (hFt : (S⁻¹ * F * S).BlockTriangular id) :
    Module.finrank ℂ (Algebra.adjoin ℂ ({E, F} : Set (Matrix (Fin (m+1)) (Fin (m+1)) ℂ))) ≤ 2 * m + 1 := by
  set φ := conjAlg S hS
  have hE' : IsIdempotentElem (φ E) := hE.map φ
  have hF' : IsIdempotentElem (φ F) := hF.map φ
  have h := finrank_adjoin_le hE' hF' hEt hFt
  have hmap : Algebra.adjoin ℂ ({φ E, φ F} : Set _) = (Algebra.adjoin ℂ ({E, F} : Set _)).map φ.toAlgHom := by
    rw [AlgHom.map_adjoin, Set.image_pair]; rfl
  rw [hmap] at h
  have e : Module.finrank ℂ ((Algebra.adjoin ℂ ({E, F} : Set _)).map φ.toAlgHom) =
      Module.finrank ℂ (Algebra.adjoin ℂ ({E, F} : Set (Matrix (Fin (m+1)) (Fin (m+1)) ℂ))) := by
    have := LinearEquiv.finrank_map_eq φ.toLinearEquiv (Subalgebra.toSubmodule (Algebra.adjoin ℂ ({E, F} : Set _)))
    calc Module.finrank ℂ ((Algebra.adjoin ℂ ({E, F} : Set _)).map φ.toAlgHom)
        = Module.finrank ℂ (Subalgebra.toSubmodule ((Algebra.adjoin ℂ ({E, F} : Set _)).map φ.toAlgHom)) := rfl
      _ = Module.finrank ℂ ((Subalgebra.toSubmodule (Algebra.adjoin ℂ ({E, F} : Set _))).map
            φ.toAlgHom.toLinearMap) := by rw [Subalgebra.map_toSubmodule]
      _ = _ := by
        have hlm : φ.toAlgHom.toLinearMap =
            (φ.toLinearEquiv : Matrix (Fin (m+1)) (Fin (m+1)) ℂ →ₗ[ℂ] Matrix (Fin (m+1)) (Fin (m+1)) ℂ) :=
          LinearMap.ext fun _ => rfl
        rw [hlm]; exact this
  rw [e] at h; exact h

end Dim

end KS
