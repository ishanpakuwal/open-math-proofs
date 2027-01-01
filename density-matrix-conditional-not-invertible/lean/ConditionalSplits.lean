import Mathlib
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder
open Matrix

noncomputable section
namespace WKG

variable {A L R B1 B2 : Type*} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
  [Fintype R] [DecidableEq R] [Fintype B1] [DecidableEq B1] [Fintype B2] [DecidableEq B2]

/-! ## Kronecker products and the matrix logarithm -/

/-- `M ↦ M ⊗ 1` as an algebra map. -/
def kL (P Q : Type*) [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] :
    Matrix P P ℂ →ₐ[ℂ] Matrix (P × Q) (P × Q) ℂ where
  toFun M := M ⊗ₖ (1 : Matrix Q Q ℂ)
  map_one' := one_kronecker_one
  map_mul' M N := by rw [← mul_kronecker_mul, one_mul]
  map_zero' := zero_kronecker _
  map_add' M N := add_kronecker _ _ _
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one]

/-- `N ↦ 1 ⊗ N` as an algebra map. -/
def kR (P Q : Type*) [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] :
    Matrix Q Q ℂ →ₐ[ℂ] Matrix (P × Q) (P × Q) ℂ where
  toFun N := (1 : Matrix P P ℂ) ⊗ₖ N
  map_one' := one_kronecker_one
  map_mul' M N := by rw [← mul_kronecker_mul, one_mul]
  map_zero' := kronecker_zero _
  map_add' M N := kronecker_add _ _ _
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one]

lemma exp_kL {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (M : Matrix P P ℂ) :
    NormedSpace.exp (M ⊗ₖ (1 : Matrix Q Q ℂ)) = NormedSpace.exp M ⊗ₖ (1 : Matrix Q Q ℂ) :=
  letI : NormedAlgebra ℚ (Matrix P P ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  (NormedSpace.map_exp (kL P Q) ((kL P Q).toLinearMap.continuous_of_finiteDimensional) M).symm

lemma exp_kR {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (N : Matrix Q Q ℂ) :
    NormedSpace.exp ((1 : Matrix P P ℂ) ⊗ₖ N) = (1 : Matrix P P ℂ) ⊗ₖ NormedSpace.exp N :=
  letI : NormedAlgebra ℚ (Matrix Q Q ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  (NormedSpace.map_exp (kR P Q) ((kR P Q).toLinearMap.continuous_of_finiteDimensional) N).symm

/-- `log (M ⊗ N) = log M ⊗ 1 + 1 ⊗ log N` for positive definite `M`, `N`. -/
theorem log_kronecker {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (M : Matrix P P ℂ) (N : Matrix Q Q ℂ) (hM : IsStrictlyPositive M)
    (hN : IsStrictlyPositive N) :
    CFC.log (M ⊗ₖ N) = CFC.log M ⊗ₖ (1 : Matrix Q Q ℂ) + (1 : Matrix P P ℂ) ⊗ₖ CFC.log N := by
  set a := CFC.log M ⊗ₖ (1 : Matrix Q Q ℂ)
  set b := (1 : Matrix P P ℂ) ⊗ₖ CFC.log N
  have hsM : IsSelfAdjoint (CFC.log M) := IsSelfAdjoint.log
  have hsN : IsSelfAdjoint (CFC.log N) := IsSelfAdjoint.log
  have hc : Commute a b := by
    simp only [Commute, SemiconjBy, a, b, ← mul_kronecker_mul, one_mul, mul_one]
  have hs : IsSelfAdjoint (a + b) := by
    refine IsSelfAdjoint.add ?_ ?_
    · show star (CFC.log M ⊗ₖ (1 : Matrix Q Q ℂ)) = _
      rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
        ← star_eq_conjTranspose, hsM.star_eq]
    · show star ((1 : Matrix P P ℂ) ⊗ₖ CFC.log N) = _
      rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
        ← star_eq_conjTranspose, hsN.star_eq]
  letI : NormedAlgebra ℚ (Matrix (P × Q) (P × Q) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have : M ⊗ₖ N = NormedSpace.exp (a + b) := by
    rw [NormedSpace.exp_add_of_commute hc, exp_kL, exp_kR, ← mul_kronecker_mul, mul_one, one_mul,
      CFC.exp_log M hM, CFC.exp_log N hN]
  rw [this, CFC.log_exp _ hs]

/-! ## Partial trace over `A`, and `I_A ⊗ ·` -/

def trA {B : Type*} (M : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ a, M (a, b) (a, b')

def kronI {B : Type*} [DecidableEq B] (N : Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  (1 : Matrix A A ℂ) ⊗ₖ N

/-- The Cerf–Adami / Warmuth–Kuzmin conditional `exp (log ρ - I ⊗ log ρ_B)`. -/
def Cond {B : Type*} [Fintype B] [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  NormedSpace.exp (CFC.log ρ - kronI (A := A) (CFC.log (trA ρ)))

/-! ## Half 1: a product factor. On `A × L × R`, with `ρ = X ⊗ τ` (`X` on `A × L`, `τ` on `R`),
the conditional is `Cond X ⊗ 1`, whatever `τ` is. -/

/-- Partial trace over `A` on `(A × L) × R`. -/
def trA' (M : Matrix ((A × L) × R) ((A × L) × R) ℂ) : Matrix (L × R) (L × R) ℂ :=
  fun x y => ∑ a, M ((a, x.1), x.2) ((a, y.1), y.2)

/-- `I_A ⊗ ·` on `(A × L) × R`. -/
def kronI' (N : Matrix (L × R) (L × R) ℂ) : Matrix ((A × L) × R) ((A × L) × R) ℂ :=
  fun x y => if x.1.1 = y.1.1 then N (x.1.2, x.2) (y.1.2, y.2) else 0

def Cond' (ρ : Matrix ((A × L) × R) ((A × L) × R) ℂ) : Matrix ((A × L) × R) ((A × L) × R) ℂ :=
  NormedSpace.exp (CFC.log ρ - kronI' (A := A) (CFC.log (trA' ρ)))

lemma trA'_kron (X : Matrix (A × L) (A × L) ℂ) (τ : Matrix R R ℂ) :
    trA' (X ⊗ₖ τ) = trA X ⊗ₖ τ := by
  ext ⟨l, r⟩ ⟨l', r'⟩
  simp [trA', trA, kroneckerMap_apply, Finset.sum_mul]

lemma kronI'_kron (P : Matrix L L ℂ) (Q : Matrix R R ℂ) :
    kronI' (A := A) (P ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix L L ℂ) ⊗ₖ Q) =
      kronI P ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix (A × L) (A × L) ℂ) ⊗ₖ Q := by
  ext ⟨⟨a, l⟩, r⟩ ⟨⟨a', l'⟩, r'⟩
  by_cases ha : a = a' <;> by_cases hl : l = l' <;>
    simp [kronI', kronI, kroneckerMap_apply, one_apply, ha, hl]

/-- **Easy half, product factor.** -/
theorem cond_product (X : Matrix (A × L) (A × L) ℂ) (τ : Matrix R R ℂ)
    (hX : IsStrictlyPositive X) (hXB : IsStrictlyPositive (trA X)) (hτ : IsStrictlyPositive τ) :
    Cond' (X ⊗ₖ τ) = Cond X ⊗ₖ (1 : Matrix R R ℂ) := by
  unfold Cond' Cond
  rw [trA'_kron, log_kronecker _ _ hX hτ, log_kronecker _ _ hXB hτ, kronI'_kron, ← exp_kL]
  congr 1
  rw [show (CFC.log X - kronI (A := A) (CFC.log (trA X))) ⊗ₖ (1 : Matrix R R ℂ) =
      CFC.log X ⊗ₖ (1 : Matrix R R ℂ) - kronI (A := A) (CFC.log (trA X)) ⊗ₖ (1 : Matrix R R ℂ)
      from map_sub (kL (A × L) R) _ _]
  abel

/-- Hence two different product states with the same `X` have the same conditional. -/
theorem cond_product_indep (X : Matrix (A × L) (A × L) ℂ) (τ τ' : Matrix R R ℂ)
    (hX : IsStrictlyPositive X) (hXB : IsStrictlyPositive (trA X)) (hτ : IsStrictlyPositive τ)
    (hτ' : IsStrictlyPositive τ') :
    Cond' (X ⊗ₖ τ) = Cond' (X ⊗ₖ τ') := by
  rw [cond_product X τ hX hXB hτ, cond_product X τ' hX hXB hτ']

/-! ## Half 2: a direct-sum split `B = B1 ⊕ B2`. With `ρ = q ρ1 ⊕ (1-q) ρ2`, the conditional
does not depend on `q`. -/

variable (A B1 B2) in
abbrev eD := Equiv.prodSumDistrib A B1 B2

/-- Block-diagonal embedding `(ρ1, ρ2) ↦ ρ1 ⊕ ρ2` on `A × (B1 ⊕ B2)`. -/
def Phi : (Matrix (A × B1) (A × B1) ℂ × Matrix (A × B2) (A × B2) ℂ) →⋆ₐ[ℂ]
    Matrix (A × (B1 ⊕ B2)) (A × (B1 ⊕ B2)) ℂ where
  toFun p := (fromBlocks p.1 0 0 p.2).submatrix (eD A B1 B2) (eD A B1 B2)
  map_one' := by simp [fromBlocks_one]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul]
    rw [submatrix_mul_equiv, fromBlocks_multiply]; simp
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    ext ⟨a, b | b⟩ ⟨a', b' | b'⟩ <;> simp [fromBlocks]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_one, Prod.snd_one]
    ext ⟨a, b | b⟩ ⟨a', b' | b'⟩ <;> simp [fromBlocks, Matrix.one_apply, Prod.ext_iff]
  map_star' p := by
    simp only [Prod.fst_star, Prod.snd_star, star_eq_conjTranspose]
    rw [conjTranspose_submatrix, fromBlocks_conjTranspose]; simp

/-- Block-diagonal embedding on `B1 ⊕ B2`. -/
def Psi : (Matrix B1 B1 ℂ × Matrix B2 B2 ℂ) →⋆ₐ[ℂ] Matrix (B1 ⊕ B2) (B1 ⊕ B2) ℂ where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := by simp [fromBlocks_one]
  map_mul' p q := by simp [fromBlocks_multiply]
  map_zero' := by simp
  map_add' p q := by simp [fromBlocks_add]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one,
      Prod.snd_one]
    rw [← fromBlocks_one, fromBlocks_smul]; simp
  map_star' p := by simp [star_eq_conjTranspose, fromBlocks_conjTranspose]

lemma trA_Phi (X : Matrix (A × B1) (A × B1) ℂ) (Y : Matrix (A × B2) (A × B2) ℂ) :
    trA (Phi (X, Y)) = Psi (trA X, trA Y) := by
  ext (b | b) (b' | b') <;> simp [trA, Phi, Psi, fromBlocks]

lemma kronI_Psi (x : Matrix B1 B1 ℂ) (y : Matrix B2 B2 ℂ) :
    kronI (A := A) (Psi (x, y)) = Phi (kronI x, kronI y) := by
  ext ⟨a, b | b⟩ ⟨a', b' | b'⟩ <;> simp [kronI, Phi, Psi, fromBlocks, kroneckerMap_apply]

lemma kronI_alg {B : Type*} [Fintype B] [DecidableEq B] (r : ℝ) (Lm : Matrix B B ℂ) :
    kronI (A := A) (algebraMap ℝ (Matrix B B ℂ) r + Lm) =
      algebraMap ℝ (Matrix (A × B) (A × B) ℂ) r + kronI Lm := by
  simp [kronI, kronecker_add, Algebra.algebraMap_eq_smul_one, kronecker_smul]

lemma trA_smul {B : Type*} (r : ℝ) (M : Matrix (A × B) (A × B) ℂ) :
    trA (r • M) = r • trA M := by
  ext b b'; simp [trA, Finset.smul_sum]

lemma contLog {X : Type*} [NormedRing X] [StarRing X] [NormedAlgebra ℝ X]
    [ContinuousFunctionalCalculus ℝ X IsSelfAdjoint] {a : X} (hu : IsUnit a) :
    ContinuousOn Real.log (spectrum ℝ a) :=
  Real.continuousOn_log.mono fun x hx h0 => by
    simp at h0; subst h0; exact (spectrum.zero_notMem_iff ℝ).2 hu hx

lemma specNe {X : Type*} [NormedRing X] [StarRing X] [NormedAlgebra ℝ X] {a : X}
    (hu : IsUnit a) : ∀ x ∈ spectrum ℝ a, x ≠ 0 := fun x hx h0 => by
  subst h0; exact (spectrum.zero_notMem_iff ℝ).2 hu hx

lemma log_prod {X Y : Type*} [CStarAlgebra X] [CStarAlgebra Y]
    [ContinuousFunctionalCalculus ℝ (X × Y) IsSelfAdjoint] (a : X) (b : Y)
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hua : IsUnit a) (hub : IsUnit b) :
    CFC.log (a, b) = (CFC.log a, CFC.log b) := by
  unfold CFC.log
  exact cfc_map_prod (S := ℂ) Real.log a b
    (Real.continuousOn_log.mono fun x hx h0 => by
      simp at h0; subst h0
      rcases hx with hx | hx
      · exact (spectrum.zero_notMem_iff ℝ).2 hua hx
      · exact (spectrum.zero_notMem_iff ℝ).2 hub hx)
    (by simp only [IsSelfAdjoint, Prod.star_def, ha.star_eq, hb.star_eq]) ha hb

lemma isUnit_rsmul {X : Type*} [Ring X] [Algebra ℝ X] {a : X} (ha : IsUnit a) {r : ℝ}
    (hr : r ≠ 0) : IsUnit (r • a) := by
  rw [Algebra.smul_def]; exact (hr.isUnit.map (algebraMap ℝ X)).mul ha

/-- Generic: a star-algebra map between matrix algebras commutes with `log` on invertible
self-adjoint elements. -/
lemma log_map {X Y : Type*} [CStarAlgebra X] [CStarAlgebra Y]
    [ContinuousFunctionalCalculus ℝ X IsSelfAdjoint] [ContinuousFunctionalCalculus ℝ Y IsSelfAdjoint]
    [FiniteDimensional ℂ X] (f : X →⋆ₐ[ℂ] Y) (p : X) (hs : IsSelfAdjoint p) (hu : IsUnit p) :
    CFC.log (f p) = f (CFC.log p) :=
  (f.map_cfc Real.log p (contLog hu)
    ((f : X →ₐ[ℂ] Y).toLinearMap.continuous_of_finiteDimensional) hs (hs.map f)).symm

lemma sa_pair {X Y : Type*} [Star X] [Star Y] {a : X} {b : Y} (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) : IsSelfAdjoint (a, b) := by
  simp only [IsSelfAdjoint, Prod.star_def, ha.star_eq, hb.star_eq]

noncomputable instance instPr {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] :
    ContinuousFunctionalCalculus ℝ (Matrix X X ℂ × Matrix Y Y ℂ) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

/-- **Easy half, direct-sum split.** For invertible self-adjoint `ρ1`, `ρ2` with invertible
marginals, the log-argument of the conditional of `q ρ1 ⊕ (1-q) ρ2` is `q`-free. -/
theorem log_arg_split (ρ1 : Matrix (A × B1) (A × B1) ℂ) (ρ2 : Matrix (A × B2) (A × B2) ℂ)
    (h1s : IsSelfAdjoint ρ1) (h2s : IsSelfAdjoint ρ2) (h1u : IsUnit ρ1) (h2u : IsUnit ρ2)
    (hb1s : IsSelfAdjoint (trA ρ1)) (hb2s : IsSelfAdjoint (trA ρ2))
    (hb1u : IsUnit (trA ρ1)) (hb2u : IsUnit (trA ρ2)) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    CFC.log (Phi (q • ρ1, (1 - q) • ρ2)) - kronI (A := A) (CFC.log (trA (Phi (q • ρ1, (1 - q) • ρ2))))
      = Phi (CFC.log ρ1 - kronI (A := A) (CFC.log (trA ρ1)),
             CFC.log ρ2 - kronI (A := A) (CFC.log (trA ρ2))) := by
  have h0 : q ≠ 0 := hq0.ne'
  have h1 : (1 - q) ≠ 0 := by linarith
  have s1 := (IsSelfAdjoint.all q).smul h1s
  have s2 := (IsSelfAdjoint.all (1 - q)).smul h2s
  have u1 := isUnit_rsmul h1u h0
  have u2 := isUnit_rsmul h2u h1
  have t1 := (IsSelfAdjoint.all q).smul hb1s
  have t2 := (IsSelfAdjoint.all (1 - q)).smul hb2s
  have v1 := isUnit_rsmul hb1u h0
  have v2 := isUnit_rsmul hb2u h1
  rw [trA_Phi, trA_smul, trA_smul,
    log_map Phi _ (sa_pair s1 s2) (Prod.isUnit_iff.2 ⟨u1, u2⟩)]
  erw [log_prod _ _ s1 s2 u1 u2]
  rw [log_map Psi _ (sa_pair t1 t2) (Prod.isUnit_iff.2 ⟨v1, v2⟩)]
  erw [log_prod _ _ t1 t2 v1 v2]
  rw [
    CFC.log_smul _ (specNe h1u) h0, CFC.log_smul _ (specNe h2u) h1,
    CFC.log_smul _ (specNe hb1u) h0, CFC.log_smul _ (specNe hb2u) h1,
    kronI_Psi, kronI_alg, kronI_alg, ← map_sub]
  congr 1
  ext1 <;> simp

/-- Hence the whole family `q ρ1 ⊕ (1-q) ρ2`, `0 < q < 1`, has one conditional. -/
theorem cond_split_indep (ρ1 : Matrix (A × B1) (A × B1) ℂ) (ρ2 : Matrix (A × B2) (A × B2) ℂ)
    (h1s : IsSelfAdjoint ρ1) (h2s : IsSelfAdjoint ρ2) (h1u : IsUnit ρ1) (h2u : IsUnit ρ2)
    (hb1s : IsSelfAdjoint (trA ρ1)) (hb2s : IsSelfAdjoint (trA ρ2))
    (hb1u : IsUnit (trA ρ1)) (hb2u : IsUnit (trA ρ2)) (q r : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    Cond (Phi (q • ρ1, (1 - q) • ρ2)) = Cond (Phi (r • ρ1, (1 - r) • ρ2)) := by
  unfold Cond
  rw [log_arg_split ρ1 ρ2 h1s h2s h1u h2u hb1s hb2s hb1u hb2u q hq0 hq1,
    log_arg_split ρ1 ρ2 h1s h2s h1u h2u hb1s hb2s hb1u hb2u r hr0 hr1]

end WKG

#print axioms WKG.cond_product_indep
#print axioms WKG.cond_split_indep
