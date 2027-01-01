import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section
namespace WK

abbrev J := Fin 2 × Fin 3

def e : Fin 2 × Fin 3 ≃ Fin 2 ⊕ (Fin 2 × Fin 2) where
  toFun x := if x.2 = 0 then Sum.inl x.1 else Sum.inr (x.1, if x.2 = 1 then 0 else 1)
  invFun y := match y with
    | Sum.inl a => (a, 0)
    | Sum.inr (a, c) => (a, if c = 0 then 1 else 2)
  left_inv := by intro x; rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv := by intro y; rcases y with a | ⟨a, c⟩ <;> fin_cases a <;> (try fin_cases c) <;> rfl

abbrev MA := Matrix (Fin 2) (Fin 2) ℂ
abbrev MK := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev MJ := Matrix J J ℂ

def Phi : (MA × MK) →⋆ₐ[ℂ] MJ where
  toFun p := reindex e.symm e.symm (fromBlocks p.1 0 0 p.2)
  map_one' := by simp [fromBlocks_one]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, reindex_apply]
    rw [submatrix_mul_equiv, fromBlocks_multiply]; simp
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, reindex_apply]
    ext ⟨a, b⟩ ⟨a', b'⟩
    fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp [e, fromBlocks]
  commutes' c := by
    simp only [reindex_apply, Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_one, Prod.snd_one]
    ext ⟨a, b⟩ ⟨a', b'⟩
    fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp [e, fromBlocks, one_apply]
  map_star' p := by
    simp only [Prod.fst_star, Prod.snd_star, reindex_apply, star_eq_conjTranspose]
    rw [conjTranspose_submatrix, fromBlocks_conjTranspose]; simp


def e3 : Fin 3 ≃ Fin 1 ⊕ Fin 2 where
  toFun b := if b = 0 then Sum.inl 0 else Sum.inr (if b = 1 then 0 else 1)
  invFun y := match y with
    | Sum.inl _ => 0
    | Sum.inr c => if c = 0 then 1 else 2
  left_inv := by intro b; fin_cases b <;> rfl
  right_inv := by
    intro y; rcases y with a | c
    · fin_cases a; rfl
    · fin_cases c <;> rfl

abbrev M1 := Matrix (Fin 1) (Fin 1) ℂ
abbrev MB := Matrix (Fin 3) (Fin 3) ℂ

def Psi : (M1 × MA) →⋆ₐ[ℂ] MB where
  toFun p := reindex e3.symm e3.symm (fromBlocks p.1 0 0 p.2)
  map_one' := by simp [fromBlocks_one]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, reindex_apply]
    rw [submatrix_mul_equiv, fromBlocks_multiply]; simp
  map_zero' := by simp
  map_add' p q := by
    ext b b'
    fin_cases b <;> fin_cases b' <;> simp [e3, fromBlocks]
  commutes' c := by
    simp only [reindex_apply, Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_one, Prod.snd_one]
    ext b b'
    fin_cases b <;> fin_cases b' <;> simp [e3, fromBlocks]
  map_star' p := by
    simp only [Prod.fst_star, Prod.snd_star, reindex_apply, star_eq_conjTranspose]
    rw [conjTranspose_submatrix, fromBlocks_conjTranspose]; simp

/-- partial trace over A -/
def trA (M : MJ) : MB := fun b b' => ∑ a : Fin 2, M (a, b) (a, b')
def trA2 (K : MK) : MA := fun c c' => ∑ a : Fin 2, K (a, c) (a, c')
/-- I_A ⊗ N -/
def kronI (N : MB) : MJ := fun x y => if x.1 = y.1 then N x.2 y.2 else 0
def kronI2 (N : MA) : MK := fun x y => if x.1 = y.1 then N x.2 y.2 else 0

lemma trA_Phi (X : MA) (Y : MK) :
    trA (Phi (X, Y)) = Psi ((fun _ _ => X.trace : M1), trA2 Y) := by
  ext b b'
  fin_cases b <;> fin_cases b' <;>
    simp [trA, trA2, Phi, Psi, e, e3, fromBlocks, Fin.sum_univ_two, trace]

lemma kronI_Psi (x : M1) (V : MA) :
    kronI (Psi (x, V)) = Phi (x 0 0 • 1, kronI2 V) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [kronI, kronI2, Phi, Psi, e, e3, fromBlocks]


lemma contLog {X : Type*} [NormedRing X] [StarRing X] [NormedAlgebra ℝ X]
    [ContinuousFunctionalCalculus ℝ X IsSelfAdjoint] {a : X} (hu : IsUnit a) :
    ContinuousOn Real.log (spectrum ℝ a) :=
  Real.continuousOn_log.mono fun x hx h0 => by
    simp at h0; subst h0; exact (spectrum.zero_notMem_iff ℝ).2 hu hx

lemma specNe {X : Type*} [NormedRing X] [StarRing X] [NormedAlgebra ℝ X] {a : X}
    (hu : IsUnit a) : ∀ x ∈ spectrum ℝ a, x ≠ 0 := fun x hx h0 => by
  subst h0; exact (spectrum.zero_notMem_iff ℝ).2 hu hx

noncomputable instance instP : ContinuousFunctionalCalculus ℝ (MA × MK) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus
noncomputable instance instQ : ContinuousFunctionalCalculus ℝ (M1 × MA) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

lemma Phi_cont : Continuous Phi :=
  ((Phi : (MA × MK) →ₐ[ℂ] MJ).toLinearMap).continuous_of_finiteDimensional

lemma Psi_cont : Continuous Psi :=
  ((Psi : (M1 × MA) →ₐ[ℂ] MB).toLinearMap).continuous_of_finiteDimensional

lemma log_Phi (p : MA × MK) (hs : IsSelfAdjoint p) (hu : IsUnit p) :
    CFC.log (Phi p) = Phi (CFC.log p) :=
  (Phi.map_cfc Real.log p (contLog hu) Phi_cont hs (hs.map Phi)).symm

lemma log_Psi (p : M1 × MA) (hs : IsSelfAdjoint p) (hu : IsUnit p) :
    CFC.log (Psi p) = Psi (CFC.log p) :=
  (Psi.map_cfc Real.log p (contLog hu) Psi_cont hs (hs.map Psi)).symm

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


lemma trA2_smul (r : ℝ) (K : MK) : trA2 (r • K) = r • trA2 K := by
  ext c c'; simp [trA2, Finset.smul_sum]

lemma kronI2_add_alg (r : ℝ) (L : MA) :
    kronI2 (algebraMap ℝ MA r + L) = algebraMap ℝ MK r + kronI2 L := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;>
    simp [kronI2, Algebra.algebraMap_eq_smul_one, one_apply]

lemma M1_const (t : ℝ) : (fun _ _ => (t : ℂ) : M1) = t • (1 : M1) := by
  ext i j; fin_cases i; fin_cases j; simp

/-- The Cerf–Adami / Warmuth–Kuzmin conditional `exp (log ρ - I ⊗ log ρ_B)`. -/
def Cond (ρ : MJ) : MJ := NormedSpace.exp (CFC.log ρ - kronI (CFC.log (trA ρ)))

/-- The family of joints. -/
def rho (J1 : MA) (K : MK) (t : ℝ) : MJ := Phi (t • J1, (1 - t) • K)

lemma isUnit_rsmul {X : Type*} [Ring X] [Algebra ℝ X] {a : X} (ha : IsUnit a) {r : ℝ}
    (hr : r ≠ 0) : IsUnit (r • a) := by
  rw [Algebra.smul_def]; exact (hr.isUnit.map (algebraMap ℝ X)).mul ha

theorem log_arg (J1 : MA) (K : MK) (hJs : IsSelfAdjoint J1) (hKs : IsSelfAdjoint K)
    (hJu : IsUnit J1) (hKu : IsUnit K) (hbs : IsSelfAdjoint (trA2 K)) (hbu : IsUnit (trA2 K))
    (htr : J1.trace = 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    CFC.log (rho J1 K t) - kronI (CFC.log (trA (rho J1 K t))) =
      Phi (CFC.log J1, CFC.log K - kronI2 (CFC.log (trA2 K))) := by
  have h0 : t ≠ 0 := ht0.ne'
  have h1 : (1 - t) ≠ 0 := by linarith
  have sJ : IsSelfAdjoint (t • J1) := (IsSelfAdjoint.all t).smul hJs
  have sK : IsSelfAdjoint ((1 - t) • K) := (IsSelfAdjoint.all (1 - t)).smul hKs
  have uJ : IsUnit (t • J1) := isUnit_rsmul hJu h0
  have uK : IsUnit ((1 - t) • K) := isUnit_rsmul hKu h1
  -- log of the joint
  have hL : CFC.log (rho J1 K t) =
      Phi (algebraMap ℝ MA (Real.log t) + CFC.log J1,
           algebraMap ℝ MK (Real.log (1 - t)) + CFC.log K) := by
    rw [rho, log_Phi _ (by simp only [IsSelfAdjoint, Prod.star_def, sJ.star_eq, sK.star_eq])
      (Prod.isUnit_iff.2 ⟨uJ, uK⟩), log_prod _ _ sJ sK uJ uK,
      CFC.log_smul _ (specNe hJu) h0, CFC.log_smul _ (specNe hKu) h1]
  -- marginal
  have hB : trA (rho J1 K t) = Psi (t • (1 : M1), (1 - t) • trA2 K) := by
    rw [rho, trA_Phi, trace_smul, htr, trA2_smul, ← M1_const]; simp
  have s1 : IsSelfAdjoint (t • (1 : M1)) := (IsSelfAdjoint.all t).smul (IsSelfAdjoint.one _)
  have u1 : IsUnit (t • (1 : M1)) := isUnit_rsmul isUnit_one h0
  have sb : IsSelfAdjoint ((1 - t) • trA2 K) := (IsSelfAdjoint.all (1 - t)).smul hbs
  have ub : IsUnit ((1 - t) • trA2 K) := isUnit_rsmul hbu h1
  have hLB : CFC.log (trA (rho J1 K t)) =
      Psi (algebraMap ℝ M1 (Real.log t),
           algebraMap ℝ MA (Real.log (1 - t)) + CFC.log (trA2 K)) := by
    rw [hB, log_Psi _ (by simp only [IsSelfAdjoint, Prod.star_def, s1.star_eq, sb.star_eq])
      (Prod.isUnit_iff.2 ⟨u1, ub⟩), log_prod _ _ s1 sb u1 ub,
      CFC.log_smul _ (specNe isUnit_one) h0, CFC.log_smul _ (specNe hbu) h1, CFC.log_one,
      add_zero]
  rw [hL, hLB, kronI_Psi, kronI2_add_alg, ← map_sub]
  congr 1
  ext1
  · simp [Algebra.algebraMap_eq_smul_one]
  · simp

theorem cond_indep (J1 : MA) (K : MK) (hJs : IsSelfAdjoint J1) (hKs : IsSelfAdjoint K)
    (hJu : IsUnit J1) (hKu : IsUnit K) (hbs : IsSelfAdjoint (trA2 K)) (hbu : IsUnit (trA2 K))
    (htr : J1.trace = 1) (t s : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    Cond (rho J1 K t) = Cond (rho J1 K s) := by
  unfold Cond
  rw [log_arg J1 K hJs hKs hJu hKu hbs hbu htr t ht0 ht1,
    log_arg J1 K hJs hKs hJu hKu hbs hbu htr s hs0 hs1]


/-! ## Concrete instance -/

def J1c : MA := (1/2 : ℂ) • 1

def kval : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  ![![![![3/10, 0], ![0, 1/5]], ![![0, 1/10], ![0, 0]]],
    ![![![0, 0], ![3/10, 0]], ![![1/5, 0], ![0, 3/10]]]]
def kinv : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  ![![![![6, 0], ![0, -4]], ![![0, 10], ![0, 0]]],
    ![![![0, 0], ![10/3, 0]], ![![-4, 0], ![0, 6]]]]

def Kc : MK := fun x y => kval x.1 x.2 y.1 y.2
def Kci : MK := fun x y => kinv x.1 x.2 y.1 y.2

lemma Kc_mul : Kc * Kci = 1 := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;>
    (rw [Matrix.mul_apply, Matrix.one_apply]; simp [Kc, Kci, kval, kinv, Fintype.sum_prod_type, Fin.sum_univ_two]) <;> norm_num
lemma Kci_mul : Kci * Kc = 1 := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;>
    (rw [Matrix.mul_apply, Matrix.one_apply]; simp [Kc, Kci, kval, kinv, Fintype.sum_prod_type, Fin.sum_univ_two]) <;> norm_num

lemma Kc_sa : IsSelfAdjoint Kc := by
  rw [IsSelfAdjoint, star_eq_conjTranspose]
  ext ⟨a, c⟩ ⟨a', c'⟩
  fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;> simp [Kc, kval]

lemma Kc_unit : IsUnit Kc := ⟨⟨Kc, Kci, Kc_mul, Kci_mul⟩, rfl⟩

lemma trA2_Kc : trA2 Kc = Matrix.diagonal ![3/5, 2/5] := by
  ext c c'
  fin_cases c <;> fin_cases c' <;> simp [trA2, Kc, kval, Fin.sum_univ_two] <;> norm_num

lemma Kb_sa : IsSelfAdjoint (trA2 Kc) := by
  rw [trA2_Kc, IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1; ext i; fin_cases i <;> simp [Complex.conj_ofReal] <;> norm_num [Complex.ext_iff]

lemma Kb_unit : IsUnit (trA2 Kc) := by
  rw [trA2_Kc]
  refine ⟨⟨diagonal ![3/5, 2/5], diagonal ![5/3, 5/2], ?_, ?_⟩, rfl⟩ <;>
  · rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

lemma J1c_sa : IsSelfAdjoint J1c := by
  unfold J1c
  exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint, Complex.ext_iff]) (IsSelfAdjoint.one _)

lemma J1c_unit : IsUnit J1c :=
  ⟨⟨J1c, (2 : ℂ) • 1, by simp [J1c, smul_smul], by simp [J1c, smul_smul]⟩, rfl⟩

/-! ## The concrete family: density matrices, distinct, entangled, non-commuting -/

open ComplexOrder Kronecker

abbrev rhoC (t : ℝ) : MJ := rho J1c Kc t

/-- Explicit form of `rhoC t`: a diagonal part plus a rank-one part. -/
def dg (t : ℝ) : J → ℂ := fun x =>
  if x.2 = 0 then (t / 2 : ℝ) else
  if x = (1, 1) then (3 * (1 - t) / 10 : ℝ) else ((1 - t) / 10 : ℝ)
def wv : J → ℂ := fun x => if x = (0, 1) ∨ x = (1, 2) then 1 else 0

lemma rhoC_eq (t : ℝ) :
    rhoC t = diagonal (dg t) + (((1 - t) / 5 : ℝ) : ℂ) • vecMulVec wv (star wv) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [rho, Phi, e, fromBlocks, J1c, Kc, kval, dg, wv, vecMulVec, diagonal] <;>
    push_cast <;> ring

lemma rhoC_psd (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (rhoC t).PosSemidef := by
  rw [rhoC_eq]
  refine (PosSemidef.diagonal ?_).add ((posSemidef_vecMulVec_self_star wv).smul ?_)
  · intro x
    simp only [dg, Pi.zero_apply]
    split_ifs <;> exact Complex.zero_le_real.2 (by linarith)
  · exact Complex.zero_le_real.2 (by linarith)

lemma rhoC_trace (t : ℝ) : (rhoC t).trace = 1 := by
  simp [rho, Phi, e, fromBlocks, J1c, Kc, kval, trace, Fintype.sum_prod_type, Fin.sum_univ_succ]
  push_cast; ring

lemma rhoC_unit (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : IsUnit (rhoC t) :=
  isUnit_rsmul J1c_unit ht0.ne' |> fun h1 =>
  (isUnit_rsmul Kc_unit (by linarith : (1 - t) ≠ 0)) |> fun h2 => by
    obtain ⟨u, hu⟩ := h1; obtain ⟨v, hv⟩ := h2
    refine ⟨⟨Phi (u, v), Phi (↑u⁻¹, ↑v⁻¹), ?_, ?_⟩, ?_⟩
    · rw [← map_mul, Prod.mk_mul_mk, Units.mul_inv, Units.mul_inv, ← Prod.one_eq_mk, map_one]
    · rw [← map_mul, Prod.mk_mul_mk, Units.inv_mul, Units.inv_mul, ← Prod.one_eq_mk, map_one]
    · simp [rho, hu, hv]

lemma rhoC_sa (t : ℝ) : IsSelfAdjoint (rhoC t) := by
  unfold rhoC rho
  exact (IsSelfAdjoint.map (f := Phi)) (by
    simp only [IsSelfAdjoint, Prod.star_def, ((IsSelfAdjoint.all t).smul J1c_sa).star_eq,
      ((IsSelfAdjoint.all (1 - t)).smul Kc_sa).star_eq])

lemma rhoC_inj (t s : ℝ) (h : rhoC t = rhoC s) : t = s := by
  have := congrFun (congrFun h (0, 0)) (0, 0)
  simp [rho, Phi, e, fromBlocks, J1c] at this
  first | exact this | (have := congrArg Complex.re this; simp at this; linarith)

/-- The joint does not commute with `I ⊗ ρ_B`. -/
lemma rhoC_not_comm (t : ℝ) (ht1 : t < 1) :
    rhoC t * kronI (trA (rhoC t)) ≠ kronI (trA (rhoC t)) * rhoC t := by
  intro h
  have := congrFun (congrFun h (0, 1)) (1, 2)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, rho, Phi, e, fromBlocks,
    J1c, Kc, kval, kronI, trA] at this
  have := congrArg Complex.re this
  simp at this
  nlinarith

/-- Partial transpose on the first factor. -/
def PT (M : MJ) : MJ := fun x y => M (y.1, x.2) (x.1, y.2)

/-- A state is separable if it is a finite sum of products of positive semidefinite matrices. -/
def Separable (M : MJ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → MA) (y : Fin n → MB),
    (∀ i, (x i).PosSemidef ∧ (y i).PosSemidef) ∧ M = ∑ i, x i ⊗ₖ y i

/-- Peres criterion: the partial transpose of a separable state is positive semidefinite. -/
theorem peres {M : MJ} (h : Separable M) : (PT M).PosSemidef := by
  obtain ⟨n, x, y, hp, rfl⟩ := h
  have : PT (∑ i, x i ⊗ₖ y i) = ∑ i, (x i)ᵀ ⊗ₖ y i := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [PT, Matrix.sum_apply, kroneckerMap_apply]
  rw [this]
  exact posSemidef_sum _ fun i _ => ((hp i).1.transpose).kronecker (hp i).2

def wit : J → ℂ := fun x => if x = (0, 2) then 3 else if x = (1, 1) then -2 else 0

lemma witness (t : ℝ) :
    star wit ⬝ᵥ (PT (rhoC t) *ᵥ wit) = ((-(3 / 10) * (1 - t) : ℝ) : ℂ) := by
  simp [dotProduct, mulVec, wit, PT, Fintype.sum_prod_type, Fin.sum_univ_succ, rho, Phi, e,
    fromBlocks, J1c, Kc, kval, map_ofNat]
  push_cast; ring

theorem rhoC_entangled (t : ℝ) (ht1 : t < 1) : ¬ Separable (rhoC t) := by
  intro h
  have := (peres h).dotProduct_mulVec_nonneg wit
  rw [witness] at this
  have := Complex.zero_le_real.1 this
  nlinarith

/-- **Main theorem.** Two different entangled, full-rank density matrices on `ℂ² ⊗ ℂ³`, neither
commuting with `I ⊗ ρ_B`, with the same conditional density matrix
`exp (log ρ - I ⊗ log ρ_B)`. -/
theorem main :
    ∃ ρ σ : MJ, ρ ≠ σ ∧ Cond ρ = Cond σ ∧
      (ρ.PosSemidef ∧ ρ.trace = 1 ∧ IsUnit ρ ∧ ¬ Separable ρ ∧
        ρ * kronI (trA ρ) ≠ kronI (trA ρ) * ρ) ∧
      (σ.PosSemidef ∧ σ.trace = 1 ∧ IsUnit σ ∧ ¬ Separable σ ∧
        σ * kronI (trA σ) ≠ kronI (trA σ) * σ) := by
  have htr : J1c.trace = 1 := by norm_num [J1c, trace]
  refine ⟨rhoC (1/2), rhoC (1/4), fun h => by have := rhoC_inj _ _ h; norm_num at this,
    cond_indep J1c Kc J1c_sa Kc_sa J1c_unit Kc_unit Kb_sa Kb_unit htr _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ⟨rhoC_psd _ (by norm_num) (by norm_num), rhoC_trace _, rhoC_unit _ (by norm_num) (by norm_num),
      rhoC_entangled _ (by norm_num), rhoC_not_comm _ (by norm_num)⟩,
    ⟨rhoC_psd _ (by norm_num) (by norm_num), rhoC_trace _, rhoC_unit _ (by norm_num) (by norm_num),
      rhoC_entangled _ (by norm_num), rhoC_not_comm _ (by norm_num)⟩⟩

end WK

#print axioms WK.main
