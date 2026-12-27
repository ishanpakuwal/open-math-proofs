/-
Metrological usefulness of states with positive partial transpose.

Pál, Tóth, Bene, Vértesi, "Bound entangled singlet-like states for quantum metrology",
arXiv:2002.12409, Phys. Rev. Research 3, 023101 (2021), Conjecture 1.

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.

Main statements: `qfi_symmetric`, `qfi_general`, `attained`, `exists_sld`.
-/
import Mathlib

open Matrix Complex
open scoped ComplexOrder BigOperators
noncomputable section Part1
namespace PPTMetrology

/-- squared Hilbert–Schmidt norm -/
def nsq {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : ℝ := ∑ i, ∑ k, ‖X i k‖ ^ 2

lemma nsq_nonneg {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : 0 ≤ nsq X := by
  unfold nsq; positivity

lemma trace_self {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    (Xᴴ * X).trace = (nsq X : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, nsq]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- `L` is a symmetric logarithmic derivative of the family `exp(-i θ H) ρ exp(i θ H)` at `θ = 0`. -/
def IsSLD {S : Type*} [Fintype S] (ρ H L : Matrix S S ℂ) : Prop :=
  L.IsHermitian ∧ L * ρ + ρ * L = (2 * I) • (ρ * H - H * ρ)

/-- Quantum Fisher information computed from a symmetric logarithmic derivative. -/
def qfi {S : Type*} [Fintype S] (ρ L : Matrix S S ℂ) : ℝ := (ρ * L * L).trace.re

lemma tr_sand {S E : Type*} [Fintype S] [Fintype E] (M : Matrix S S ℂ) (Ψ : Matrix S E ℂ) :
    (Ψᴴ * M * Ψ).trace = (M * (Ψ * Ψᴴ)).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

lemma qfi_aux {S E : Type*} [Fintype S] [Fintype E] {ρ H L : Matrix S S ℂ} (hH : H.IsHermitian)
    (hLh : L.IsHermitian) (hs : L * ρ + ρ * L = (2 * I) • (ρ * H - H * ρ))
    (Ψ X : Matrix S E ℂ) (hρ : Ψ * Ψᴴ = ρ) (K : Matrix E E ℂ) (hK : K.IsHermitian)
    (hX : X = H * Ψ - Ψ * K) :
    ((L * Ψ + (2 * I) • X)ᴴ * (L * Ψ + (2 * I) • X)).trace
      = -(ρ * L * L).trace + 4 * (Xᴴ * X).trace := by
  have eF : ((L * Ψ)ᴴ * (L * Ψ)).trace = (ρ * L * L).trace := by
    have : (L * Ψ)ᴴ * (L * Ψ) = Ψᴴ * (L * L) * Ψ := by
      rw [Matrix.conjTranspose_mul, hLh.eq]; simp only [Matrix.mul_assoc]
    rw [this, tr_sand, hρ, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have e2 := congrArg (fun M => (L * M).trace) hs
  simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub,
    Matrix.trace_sub, smul_eq_mul] at e2
  have t1 : (L * (L * ρ)).trace = (ρ * L * L).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have t2 : (L * (ρ * L)).trace = (ρ * L * L).trace := Matrix.trace_mul_comm _ _
  rw [t1, t2] at e2
  have c1 : ((L * Ψ)ᴴ * X).trace = (L * (H * ρ)).trace - (Ψᴴ * L * Ψ * K).trace := by
    have : (L * Ψ)ᴴ * X = Ψᴴ * (L * H) * Ψ - Ψᴴ * L * Ψ * K := by
      rw [Matrix.conjTranspose_mul, hLh.eq, hX, Matrix.mul_sub]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_sub, tr_sand, hρ, Matrix.mul_assoc]
  have c2 : (Xᴴ * (L * Ψ)).trace = (L * (ρ * H)).trace - (Ψᴴ * L * Ψ * K).trace := by
    have : Xᴴ * (L * Ψ) = Ψᴴ * (H * L) * Ψ - K * (Ψᴴ * L * Ψ) := by
      rw [hX, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq,
        hK.eq, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_sub, tr_sand, hρ, Matrix.trace_mul_comm K, Matrix.mul_assoc H,
      Matrix.trace_mul_comm H, Matrix.mul_assoc L]
  have hst : star (2 * I) = -(2 * I) := by simp
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hst]
  simp only [Matrix.add_mul, Matrix.mul_add,
      Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [c1, c2, eF]
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination e2 - 4 * (Xᴴ * X).trace * hI

lemma qfi_le {S E : Type*} [Fintype S] [Fintype E] {ρ H L : Matrix S S ℂ} (hH : H.IsHermitian)
    (hL : IsSLD ρ H L) (Ψ : Matrix S E ℂ) (hρ : Ψ * Ψᴴ = ρ) (K : Matrix E E ℂ) (hK : K.IsHermitian) :
    qfi ρ L ≤ 4 * nsq (H * Ψ - Ψ * K) := by
  have key := qfi_aux hH hL.1 hL.2 Ψ _ hρ K hK rfl
  rw [trace_self, trace_self] at key
  have h0 := nsq_nonneg (L * Ψ + (2 * I) • (H * Ψ - Ψ * K))
  have := congrArg Complex.re key
  simp only [Complex.ofReal_re, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at this
  unfold qfi
  linarith

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Alice holds a qubit and `α`, Bob holds a qubit and `β`. -/
abbrev Sys (α β : Type*) := (Bool × α) × (Bool × β)

/-- partial transpose on Bob -/
def pt (M : Matrix (Sys α β) (Sys α β) ℂ) : Matrix (Sys α β) (Sys α β) ℂ :=
  fun i j => M (i.1, j.2) (j.1, i.2)

/-- eigenvalues of `σ_z` -/
def sz (b : Bool) : ℂ := if b then -1 else 1

/-- `H = σ_z ⊗ 1 + 1 ⊗ σ_z` acting on the two qubits -/
def Ham (α β : Type*) [DecidableEq α] [DecidableEq β] : Matrix (Sys α β) (Sys α β) ℂ :=
  Matrix.diagonal fun s => sz s.1.1 + sz s.2.1

def Contr {m n : Type*} [Fintype m] [Fintype n] (V : Matrix m n ℂ) : Prop :=
  ∀ x : n → ℂ, ∑ i, ‖(V *ᵥ x) i‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2

/-- weight on the odd sector -/
def odd (ρ : Matrix (Sys α β) (Sys α β) ℂ) : ℝ :=
  ∑ i, ∑ j, ((ρ ((false, i), (true, j)) ((false, i), (true, j))).re +
    (ρ ((true, i), (false, j)) ((true, i), (false, j))).re)

/-- weight on the even sector -/
def even (ρ : Matrix (Sys α β) (Sys α β) ℂ) : ℝ :=
  ∑ i, ∑ j, ((ρ ((false, i), (false, j)) ((false, i), (false, j))).re +
    (ρ ((true, i), (true, j)) ((true, i), (true, j))).re)

omit [DecidableEq α] in
lemma vec_bound (V : Matrix (α × β) (α × β) ℂ) (hV : Contr V) (x : α × β → ℂ) :
    (∑ a, ∑ b, ∑ j, ∑ j', (∑ i, V (a, j) (i, b) * x (i, j')) *
      star (∑ i, V (a, j') (i, b) * x (i, j))).re ≤ Fintype.card β * ∑ s, ‖x s‖ ^ 2 := by
  set u : α → β → β → β → ℂ := fun a b j j' => ∑ i, V (a, j) (i, b) * x (i, j') with hu
  have h1 : (∑ a, ∑ b, ∑ j, ∑ j', u a b j j' * star (u a b j' j)).re
      ≤ ∑ a, ∑ b, ∑ j, ∑ j', ‖u a b j j'‖ ^ 2 := by
    simp only [Complex.re_sum]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have : ∑ j, ∑ j', (u a b j j' * star (u a b j' j)).re
        ≤ ∑ j, ∑ j', (‖u a b j j'‖ ^ 2 / 2 + ‖u a b j' j‖ ^ 2 / 2) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
      have h := Complex.re_le_norm (u a b j j' * star (u a b j' j))
      rw [norm_mul, norm_star] at h
      nlinarith [sq_nonneg (‖u a b j j'‖ - ‖u a b j' j‖)]
    refine this.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j j' => ‖u a b j' j‖ ^ 2 / 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j' _ => by ring
  refine h1.trans ?_
  have h2 : ∀ b j', ∑ a, ∑ j, ‖u a b j j'‖ ^ 2 ≤ ∑ i, ‖x (i, j')‖ ^ 2 := by
    intro b j'
    have := hV (fun s => if s.2 = b then x (s.1, j') else 0)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at this
    convert this using 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      simp [hu]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b] <;> simp +contextual
  calc ∑ a, ∑ b, ∑ j, ∑ j', ‖u a b j j'‖ ^ 2
      = ∑ b, ∑ j', ∑ a, ∑ j, ‖u a b j j'‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ)
          (s' := fun _ => Finset.univ) (by simp)]
        rw [Finset.sum_comm]
        rw [Finset.sum_comm (f := fun j' a => ∑ j, ‖u a b j j'‖ ^ 2)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ b : β, ∑ j', ∑ i, ‖x (i, j')‖ ^ 2 :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j' _ => h2 b j'
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.sum_prod_type, Finset.sum_comm]

end PPTMetrology
end Part1

open Matrix Complex
open scoped ComplexOrder BigOperators MatrixOrder
noncomputable section Part2
namespace PPTMetrology

lemma exists_sqrt {E : Type*} [Fintype E] [DecidableEq E] {A : Matrix E E ℂ} (hA : A.PosDef) :
    ∃ R : Matrix E E ℂ, R.PosDef ∧ R * R = A := by
  have hs : (CFC.sqrt A) * (CFC.sqrt A) = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hp : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  refine ⟨CFC.sqrt A, hp.posDef_iff_isUnit.2 ?_, hs⟩
  have := hA.isUnit
  rw [← hs] at this
  exact isUnit_of_mul_isUnit_left this

lemma exists_fac {E : Type*} [Fintype E] [DecidableEq E] {A : Matrix E E ℂ} (hA : A.PosSemidef) :
    ∃ R : Matrix E E ℂ, A = R * Rᴴ := by
  have hs : (CFC.sqrt A) * (CFC.sqrt A) = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hp : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  exact ⟨CFC.sqrt A, by rw [hp.isHermitian.eq, hs]⟩

/-- Geometric-mean diagonalisation: two positive definite forms are carried into each other by a
positive diagonal matrix in a suitable orthonormal basis. -/
lemma geom {E : Type*} [Fintype E] [DecidableEq E] {A B : Matrix E E ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ W ∈ Matrix.unitaryGroup E ℂ, ∃ l : E → ℝ, (∀ k, 0 < l k) ∧
      Wᴴ * B * W = Matrix.diagonal (fun k => (l k : ℂ)) * (Wᴴ * A * W) * Matrix.diagonal (fun k => (l k : ℂ)) := by
  obtain ⟨R, hR, hRR⟩ : ∃ R : Matrix E E ℂ, R.PosDef ∧ R * R = A := exists_sqrt hA
  have hM : (R * B * R).PosDef := by
    have := hB.conjTranspose_mul_mul_same (B := R) (Matrix.mulVec_injective_of_isUnit hR.isUnit)
    rwa [hR.isHermitian.eq] at this
  obtain ⟨T, hT, hTT⟩ : ∃ T : Matrix E E ℂ, T.PosDef ∧ T * T = R * B * R := exists_sqrt hM
  have hRd : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).1 hR.isUnit
  have hG : (R⁻¹ * T * R⁻¹).PosDef := by
    have := hT.conjTranspose_mul_mul_same (B := R⁻¹) (Matrix.mulVec_injective_of_isUnit hR.inv.isUnit)
    rwa [hR.inv.isHermitian.eq] at this
  set G := R⁻¹ * T * R⁻¹ with hGdef
  have hGA : G * A * G = B := by
    rw [← hRR, hGdef]
    calc R⁻¹ * T * R⁻¹ * (R * R) * (R⁻¹ * T * R⁻¹)
        = R⁻¹ * T * (R⁻¹ * R) * (R * R⁻¹) * T * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (T * T) * R⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hRd, Matrix.mul_nonsing_inv _ hRd]; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
      _ = (R⁻¹ * R) * B * (R * R⁻¹) := by rw [hTT]; simp only [Matrix.mul_assoc]
      _ = B := by rw [Matrix.nonsing_inv_mul _ hRd, Matrix.mul_nonsing_inv _ hRd]; simp
  have hH := hG.isHermitian
  refine ⟨(hH.eigenvectorUnitary : Matrix E E ℂ), hH.eigenvectorUnitary.2, hH.eigenvalues, hG.eigenvalues_pos, ?_⟩
  set W : Matrix E E ℂ := (hH.eigenvectorUnitary : Matrix E E ℂ) with hW
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
  have hWW' : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  have hD : Wᴴ * G * W = Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have h' : G = W * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Wᴴ := h
    calc Wᴴ * G * W = (Wᴴ * W) * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * (Wᴴ * W) := by
          conv_lhs => rw [h']
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW']; simp
  rw [← hD]
  calc Wᴴ * B * W = Wᴴ * (G * A * G) * W := by rw [hGA]
    _ = Wᴴ * G * (W * Wᴴ) * A * (W * Wᴴ) * G * W := by rw [hWW]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- weight of column `k` -/
def col {M E : Type*} [Fintype M] (a : Matrix M E ℂ) (k : E) : ℝ := ∑ m, ‖a m k‖ ^ 2

lemma col_eq {M E : Type*} [Fintype M] (a : Matrix M E ℂ) (k : E) :
    ((aᴴ * a) k k) = (col a k : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, col]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']

lemma nsq_eq_col {M E : Type*} [Fintype M] [Fintype E] (a : Matrix M E ℂ) : nsq a = ∑ k, col a k := by
  unfold nsq col; exact Finset.sum_comm

lemma nsq_mulVec {M : Type*} [Fintype M] (x : M → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']

lemma contr_of {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N] (V : Matrix M N ℂ)
    (h : (1 - Vᴴ * V).PosSemidef) : Contr V := by
  intro x
  have h1 := h.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec _ Vᴴ, ← Matrix.star_mulVec, nsq_mulVec, nsq_mulVec, ← Complex.ofReal_sub] at h1
  have := Complex.zero_le_real.1 h1
  linarith

lemma trace_col {M E : Type*} [Fintype M] [Fintype E] (a : Matrix M E ℂ) : (aᴴ * a).trace = (nsq a : ℂ) :=
  trace_self a

lemma nsq_unit {M E : Type*} [Fintype M] [Fintype E] [DecidableEq E] (a : Matrix M E ℂ) {W : Matrix E E ℂ}
    (hW : W * Wᴴ = 1) : nsq (a * W) = nsq a := by
  have := trace_self (a * W)
  rw [Matrix.conjTranspose_mul, Matrix.trace_mul_comm, show a * W * (Wᴴ * aᴴ) = a * (W * Wᴴ) * aᴴ by
    simp only [Matrix.mul_assoc], hW, Matrix.mul_one, Matrix.trace_mul_comm, trace_self] at this
  exact_mod_cast this.symm

/-- the finite-`ε` version, in the diagonalising basis -/
lemma fc_core {M E : Type*} [Fintype M] [Fintype E] [DecidableEq M] [DecidableEq E]
    (a b : Matrix M E ℂ) (ε : ℝ) (hε : 0 < ε) (l : E → ℝ) (hl : ∀ k, 0 < l k)
    (hB : bᴴ * b + (ε : ℂ) • 1 = Matrix.diagonal (fun k => (l k : ℂ)) * (aᴴ * a + (ε : ℂ) • 1) *
      Matrix.diagonal (fun k => (l k : ℂ))) :
    ∃ V : Matrix M M ℂ, Contr V ∧
      ∑ k, Real.sqrt (col a k * col b k) ≤ (V * (a * bᴴ)).trace.re + ∑ k, (ε * l k + ε * (l k)⁻¹) := by
  set A := aᴴ * a + (ε : ℂ) • (1 : Matrix E E ℂ) with hA
  set B := bᴴ * b + (ε : ℂ) • (1 : Matrix E E ℂ) with hBd
  set D := Matrix.diagonal (fun k => (l k : ℂ)) with hD
  set D' := Matrix.diagonal (fun k => ((l k)⁻¹ : ℂ)) with hD'
  have hDD : D * D' = 1 := by
    rw [hD, hD', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k; exact mul_inv_cancel₀ (by exact_mod_cast (hl k).ne')
  have hDD' : D' * D = 1 := by
    rw [hD, hD', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k; exact inv_mul_cancel₀ (by exact_mod_cast (hl k).ne')
  have hεC : (0 : ℂ) < (ε : ℂ) := by exact_mod_cast hε
  have hApd : A.PosDef := Matrix.PosDef.posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self a)
    (Matrix.PosDef.one.smul hεC)
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 hApd.isUnit
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAd
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hAd
  have hAh : (A⁻¹)ᴴ = A⁻¹ := hApd.inv.isHermitian.eq
  have hDh : D'ᴴ = D' := by
    rw [hD', Matrix.diagonal_conjTranspose]; congr 1; ext k; simp
  set Z := D' * A⁻¹ with hZ
  have hZh : Zᴴ = A⁻¹ * D' := by rw [hZ, Matrix.conjTranspose_mul, hAh, hDh]
  have ha : aᴴ * a = A - (ε : ℂ) • 1 := by rw [hA]; simp
  have hb : bᴴ * b = B - (ε : ℂ) • 1 := by rw [hBd]; simp
  have hBZ : B * Z = D := by
    rw [hB, hZ]
    calc D * A * D * (D' * A⁻¹) = D * A * (D * D') * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = D * (A * A⁻¹) := by rw [hDD]; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = D := by rw [hAA, Matrix.mul_one]
  have hZA : Z * A = D' := by rw [hZ, Matrix.mul_assoc, hAA', Matrix.mul_one]
  refine ⟨b * Z * aᴴ, contr_of _ ?_, ?_⟩
  · set P := a * A⁻¹ * aᴴ with hP
    have hPh : Pᴴ = P := by
      rw [hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAh, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have e1 : (b * Z * aᴴ)ᴴ * (b * Z * aᴴ) = P - (ε : ℂ) • ((Z * aᴴ)ᴴ * (Z * aᴴ)) := by
      calc (b * Z * aᴴ)ᴴ * (b * Z * aᴴ) = a * Zᴴ * (bᴴ * b) * Z * aᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = a * Zᴴ * (B * Z) * aᴴ - (ε : ℂ) • ((Z * aᴴ)ᴴ * (Z * aᴴ)) := by
            rw [hb]
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
              Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by
            rw [hBZ, hZh, hP]
            congr 1
            calc a * (A⁻¹ * D') * D * aᴴ = a * A⁻¹ * (D' * D) * aᴴ := by simp only [Matrix.mul_assoc]
              _ = _ := by rw [hDD', Matrix.mul_one]
    have e2 : P * P = P - (ε : ℂ) • ((A⁻¹ * aᴴ)ᴴ * (A⁻¹ * aᴴ)) := by
      calc P * P = a * A⁻¹ * (aᴴ * a) * A⁻¹ * aᴴ := by rw [hP]; simp only [Matrix.mul_assoc]
        _ = a * (A⁻¹ * A) * A⁻¹ * aᴴ - (ε : ℂ) • ((A⁻¹ * aᴴ)ᴴ * (A⁻¹ * aᴴ)) := by
            rw [ha]
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, hAh,
              Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by rw [hAA', Matrix.mul_one]
    have e3 : 1 - (b * Z * aᴴ)ᴴ * (b * Z * aᴴ) = (1 - P)ᴴ * (1 - P)
        + (ε : ℂ) • ((A⁻¹ * aᴴ)ᴴ * (A⁻¹ * aᴴ)) + (ε : ℂ) • ((Z * aᴴ)ᴴ * (Z * aᴴ)) := by
      rw [e1, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, e2]
      abel
    rw [e3]
    exact ((Matrix.posSemidef_conjTranspose_mul_self _).add
      ((Matrix.posSemidef_conjTranspose_mul_self _).smul hεC.le)).add
      ((Matrix.posSemidef_conjTranspose_mul_self _).smul hεC.le)
  · have hBZA : (b * Z * aᴴ * (a * bᴴ)).trace = (D * A).trace - (ε : ℂ) * D.trace - (ε : ℂ) * D'.trace
        + (ε : ℂ) * (ε : ℂ) * Z.trace := by
      calc (b * Z * aᴴ * (a * bᴴ)).trace = ((bᴴ * b) * Z * (aᴴ * a)).trace := by
            rw [show b * Z * aᴴ * (a * bᴴ) = b * (Z * (aᴴ * a) * bᴴ) by simp only [Matrix.mul_assoc],
              Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = (B * Z * A - (ε : ℂ) • (B * Z) - (ε : ℂ) • (Z * A) + ((ε : ℂ) * (ε : ℂ)) • Z).trace := by
            rw [ha, hb]
            congr 1
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              Matrix.one_mul, smul_sub, smul_smul]
            abel
        _ = _ := by
            rw [hBZ, hZA]; simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have hAk : ∀ k, A k k = ((col a k + ε : ℝ) : ℂ) := by
      intro k; rw [hA, Matrix.add_apply, col_eq]; simp
    have hBk : ∀ k, col b k + ε = l k * (col a k + ε) * l k := by
      intro k
      have h1 : B k k = ((col b k + ε : ℝ) : ℂ) := by rw [hBd, Matrix.add_apply, col_eq]; simp
      rw [hB, hD, Matrix.mul_diagonal, Matrix.diagonal_mul, hAk] at h1
      exact_mod_cast h1.symm
    have hZt : 0 ≤ Z.trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      rw [Matrix.diag, hZ, hD', Matrix.diagonal_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.2 (hl k).le) (Complex.le_def.1 (hApd.inv.diag_pos (i := k)).le).1
    have hDA : (D * A).trace.re = ∑ k, l k * (col a k + ε) := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.diag, hD, Matrix.diagonal_mul, hAk, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hDt : D.trace.re = ∑ k, l k := by
      rw [hD, Matrix.trace_diagonal, Complex.re_sum]; simp
    have hDt' : D'.trace.re = ∑ k, (l k)⁻¹ := by
      rw [hD', Matrix.trace_diagonal, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hBZA]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, ← Complex.ofReal_mul]
    rw [hDA, hDt, hDt', Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have : ∑ k, Real.sqrt (col a k * col b k) ≤ ∑ k, l k * (col a k + ε) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h0 : 0 ≤ col a k := by unfold col; positivity
      have h0' : 0 ≤ col b k := by unfold col; positivity
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg (hl k).le (by linarith), ?_⟩
      have := hBk k
      calc col a k * col b k ≤ (col a k + ε) * (col b k + ε) := by nlinarith
        _ = _ := by rw [this]; ring
    have := mul_nonneg (mul_nonneg hε.le hε.le) hZt
    linarith

/-- Fuchs–Caves basis: in a suitable orthonormal basis the classical fidelity of the two
environment operators is, up to `δ`, given by a single contraction. -/
lemma fc {M E : Type*} [Fintype M] [Fintype E] [DecidableEq M] [DecidableEq E]
    (a b : Matrix M E ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ W ∈ Matrix.unitaryGroup E ℂ, ∃ V : Matrix M M ℂ, Contr V ∧
      ∑ k, Real.sqrt (col (a * W) k * col (b * W) k) ≤ (V * (a * bᴴ)).trace.re + δ := by
  set c := nsq a + nsq b + 1 with hc
  have hna := nsq_nonneg a
  have hnb := nsq_nonneg b
  have hc1 : 1 ≤ c := by linarith
  set N : ℝ := 2 * Fintype.card E + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; have : (0:ℝ) ≤ Fintype.card E := by positivity
                         linarith
  obtain ⟨ε, hε, hε1, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * c ≤ (δ / N) ^ 2 := by
    refine ⟨min 1 ((δ / N) ^ 2 / c), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ (δ / N) ^ 2 / c * c := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hεC : (0 : ℂ) < (ε : ℂ) := by exact_mod_cast hε
  have pd : ∀ x : Matrix M E ℂ, (xᴴ * x + (ε : ℂ) • (1 : Matrix E E ℂ)).PosDef := fun x =>
    Matrix.PosDef.posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self x) (Matrix.PosDef.one.smul hεC)
  obtain ⟨W, hW, l, hl, hWl⟩ := geom (pd a) (pd b)
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hW
  have hWW' : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.1 hW
  have rot : ∀ x : Matrix M E ℂ, Wᴴ * (xᴴ * x + (ε : ℂ) • (1 : Matrix E E ℂ)) * W
      = (x * W)ᴴ * (x * W) + (ε : ℂ) • 1 := by
    intro x
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hWW',
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [rot, rot] at hWl
  obtain ⟨V, hV, hle⟩ := fc_core (a * W) (b * W) ε hε l hl hWl
  refine ⟨W, hW, V, hV, ?_⟩
  have hab : a * W * (b * W)ᴴ = a * bᴴ := by
    rw [Matrix.conjTranspose_mul, show a * W * (Wᴴ * bᴴ) = a * (W * Wᴴ) * bᴴ by
      simp only [Matrix.mul_assoc], hWW, Matrix.mul_one]
  rw [hab] at hle
  have hcol : ∀ (x : Matrix M E ℂ) k, 0 ≤ col x k ∧ col (x * W) k ≤ nsq x := by
    intro x k
    refine ⟨by unfold col; positivity, ?_⟩
    rw [← nsq_unit x hWW, nsq_eq_col]
    exact Finset.single_le_sum (f := fun k => col (x * W) k) (fun i _ => by unfold col; positivity)
      (Finset.mem_univ k)
  have hBk : ∀ k, col (b * W) k + ε = l k * (col (a * W) k + ε) * l k := by
    intro k
    have h1 := congrFun (congrFun hWl k) k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.add_apply, col_eq, col_eq] at h1
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1
  have hsmall : ∀ k, ε * l k + ε * (l k)⁻¹ ≤ 2 * (δ / N) := by
    intro k
    have h1 := hBk k
    have ha := hcol (a * W) k
    have ha' := (hcol a k).2
    have hb' := (hcol b k).2
    have ha0 := (hcol (a * W) k).1
    have hb0 := (hcol (b * W) k).1
    have hd : 0 ≤ δ / N := by positivity
    have p1 : ε * l k ≤ δ / N := by
      refine abs_le_of_sq_le_sq' ?_ hd |>.2
      calc (ε * l k) ^ 2 = ε * (l k * ε * l k) := by ring
        _ ≤ ε * (l k * (col (a * W) k + ε) * l k) := by
            have := mul_nonneg (mul_nonneg (hl k).le ha0) (hl k).le
            exact mul_le_mul_of_nonneg_left (by nlinarith) hε.le
        _ = ε * (col (b * W) k + ε) := by rw [h1]
        _ ≤ ε * c := by gcongr; linarith
        _ ≤ _ := hεb
    have p2 : ε * (l k)⁻¹ ≤ δ / N := by
      refine abs_le_of_sq_le_sq' ?_ hd |>.2
      have hlk := hl k
      calc (ε * (l k)⁻¹) ^ 2 = ε * (ε * ((l k)⁻¹) ^ 2) := by ring
        _ ≤ ε * ((col (b * W) k + ε) * ((l k)⁻¹) ^ 2) := by gcongr; linarith
        _ = ε * (col (a * W) k + ε) := by rw [h1]; field_simp
        _ ≤ ε * c := by gcongr; linarith
        _ ≤ _ := hεb
    linarith
  have : ∑ k, (ε * l k + ε * (l k)⁻¹) ≤ δ := by
    calc _ ≤ ∑ _k : E, 2 * (δ / N) := Finset.sum_le_sum fun k _ => hsmall k
      _ = (2 * Fintype.card E) * (δ / N) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ N * (δ / N) := by gcongr; rw [hN]; linarith
      _ = δ := by field_simp
  linarith

end PPTMetrology
end Part2

open Matrix Complex
open scoped ComplexOrder BigOperators
noncomputable section Part3
namespace PPTMetrology
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- the coherence block `⟨00|ρ|11⟩` on the shields -/
def coh (ρ : Matrix (Sys α β) (Sys α β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun u v => ρ ((false, u.1), (false, u.2)) ((true, v.1), (true, v.2))

/-- density matrix with positive partial transpose -/
structure IsPPT (ρ : Matrix (Sys α β) (Sys α β) ℂ) : Prop where
  pos : ρ.PosSemidef
  ppt : (pt ρ).PosSemidef

/-- embedding of the shield in the four qubit sectors -/
def emb (s t : Bool) (u : α × β) : Sys α β := ((s, u.1), (t, u.2))

/-- rows of `Φ` in one qubit sector -/
def blk {E : Type*} (Φ : Matrix (Sys α β) E ℂ) (s t : Bool) : Matrix (α × β) E ℂ := fun u e => Φ (emb s t u) e

/-- off-diagonal block bound for a positive matrix: `2 Re tr(X G Y†) ≤ …` -/
lemma block_bound {S M : Type*} [Fintype S] [Fintype M] [DecidableEq S] {ρ : Matrix S S ℂ}
    (hρ : ρ.PosSemidef) (P Q : Matrix M S ℂ) (c : ℝ) :
    2 * c * (P * ρ * Qᴴ).trace.re ≤ c ^ 2 * (P * ρ * Pᴴ).trace.re + (Q * ρ * Qᴴ).trace.re := by
  have h := (hρ.mul_mul_conjTranspose_same ((c : ℂ) • P - Q)).trace_nonneg
  have h1 : (Q * ρ * Pᴴ).trace = star (P * ρ * Qᴴ).trace := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ.isHermitian.eq, Matrix.mul_assoc]
  have h2 : (((c : ℂ) • P - Q) * ρ * ((c : ℂ) • P - Q)ᴴ).trace = (c : ℂ) * ((c : ℂ) * (P * ρ * Pᴴ).trace)
      - (c : ℂ) * (P * ρ * Qᴴ).trace - (c : ℂ) * star (P * ρ * Qᴴ).trace + (Q * ρ * Qᴴ).trace := by
    rw [← h1]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
    ring
  rw [h2] at h
  have := (Complex.le_def.1 h).1
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.star_def,
    Complex.conj_re] at this
  nlinarith

/-- trace against a rectangular selection of rows -/
lemma tr_sel {S M N : Type*} [Fintype S] [Fintype M] [Fintype N] [DecidableEq S] (ρ : Matrix S S ℂ)
    (X : Matrix M N ℂ) (Y : Matrix M N ℂ) (e f : N → S) :
    ((X * (Matrix.of fun n s => if e n = s then (1 : ℂ) else 0)) * ρ *
      (Y * (Matrix.of fun n s => if f n = s then (1 : ℂ) else 0))ᴴ).trace
      = ∑ m, ∑ n, ∑ n', X m n * ρ (e n) (f n') * star (Y m n') := by
  have : (Matrix.of fun (n : N) s => if e n = s then (1 : ℂ) else 0) * ρ *
      (Matrix.of fun (n : N) s => if f n = s then (1 : ℂ) else 0)ᴴ = Matrix.of fun n n' => ρ (e n) (f n') := by
    ext n n'
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Matrix.conjTranspose_mul]
  rw [show ∀ (U V : Matrix N S ℂ), X * U * ρ * (Vᴴ * Yᴴ) = X * (U * ρ * Vᴴ) * Yᴴ from
    fun U V => by simp only [Matrix.mul_assoc], this]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_comm

/-- realigned (partially transposed) operator on the shields -/
def ptV (V : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ := fun u v => V (u.1, v.2) (v.1, u.2)

lemma sum7 {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] (f : A → B → A → B → A → B → E → ℂ) :
    ∑ a, ∑ b, ∑ i, ∑ j, ∑ i', ∑ j', ∑ e, f a b i j i' j' e
      = ∑ e, ∑ a, ∑ b, ∑ j, ∑ j', ∑ i', ∑ i, f a b i j i' j' e := by
  have h1 : ∑ a, ∑ b, ∑ i, ∑ j, ∑ i', ∑ j', ∑ e, f a b i j i' j' e
      = ∑ x : A × B × A × B × A × B × E,
        f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ a, ∑ b, ∑ j, ∑ j', ∑ i', ∑ i, f a b i j i' j' e
      = ∑ y : E × A × B × B × B × A × A,
        f y.2.1 y.2.2.1 y.2.2.2.2.2.2 y.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.1 y.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2.2.2.2.2, x.1, x.2.1, x.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.1)
      invFun := fun y => (y.2.1, y.2.2.1, y.2.2.2.2.2.2, y.2.2.2.1, y.2.2.2.2.2.1, y.2.2.2.2.1, y.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

omit [DecidableEq α] in
/-- `tr ((V^Γ)† V^Γ σ^Γ) ≤ d_B tr σ` for positive `σ = Φ Φ†` and a contraction `V`. -/
lemma pt_contr {E : Type*} [Fintype E] (V : Matrix (α × β) (α × β) ℂ) (hV : Contr V)
    (Φ : Matrix (α × β) E ℂ) :
    (∑ u : α × β, ∑ v : α × β, ∑ w : α × β, ptV V u v * (Φ * Φᴴ) (v.1, w.2) (w.1, v.2) * star (ptV V u w)).re
      ≤ Fintype.card β * nsq Φ := by
  have key : (∑ u : α × β, ∑ v : α × β, ∑ w : α × β, ptV V u v * (Φ * Φᴴ) (v.1, w.2) (w.1, v.2) *
      star (ptV V u w)) = ∑ e, ∑ a, ∑ b, ∑ j, ∑ j', (∑ i, V (a, j) (i, b) * Φ (i, j') e) *
      star (∑ i, V (a, j') (i, b) * Φ (i, j) e) := by
    simp only [Fintype.sum_prod_type, ptV, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [sum7]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [key, Complex.re_sum, nsq_eq_col, Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => vec_bound V hV fun s => Φ s e

lemma nsq_diag {M E : Type*} [Fintype M] [Fintype E] (Φ : Matrix M E ℂ) :
    ∑ m, ((Φ * Φᴴ) m m).re = nsq Φ := by
  have := trace_self Φ
  rw [Matrix.trace_mul_comm] at this
  have h := congrArg Complex.re this
  rwa [Matrix.trace, Complex.re_sum, Complex.ofReal_re] at h

/-- Main consequence of positive partial transpose: for every contraction `V` on the shields,
`2 Re tr(V ρ₀₀,₁₁) ≤ √d_B · (odd weight)`. -/
lemma coh_bound {ρ : Matrix (Sys α β) (Sys α β) ℂ} (h : IsPPT ρ) (V : Matrix (α × β) (α × β) ℂ)
    (hV : Contr V) : 2 * (V * coh ρ).trace.re ≤ Real.sqrt (Fintype.card β) * odd ρ := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp [Matrix.trace, odd]
  set d : ℝ := ((Fintype.card β : ℕ) : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast Fintype.card_pos
  obtain ⟨Ψ, hΨ⟩ := exists_fac h.pos
  have b := block_bound h.ppt
    (ptV V * (Matrix.of fun (n : α × β) (s : Sys α β) => if emb false true n = s then (1 : ℂ) else 0))
    ((1 : Matrix (α × β) (α × β) ℂ) * (Matrix.of fun (n : α × β) (s : Sys α β) => if emb true false n = s then (1 : ℂ) else 0))
    (Real.sqrt d)⁻¹
  rw [tr_sel, tr_sel, tr_sel] at b
  have b1 := pt_contr V hV (blk Ψ false true)
  have q1 : ∀ v w : α × β, pt ρ (emb false true v) (emb false true w)
      = (blk Ψ false true * (blk Ψ false true)ᴴ) (v.1, w.2) (w.1, v.2) := by
    intro v w
    rw [hΨ]; rfl
  simp only [q1] at b
  have q2 : (∑ m : α × β, ∑ n : α × β, ∑ n' : α × β, (1 : Matrix (α × β) (α × β) ℂ) m n *
      pt ρ (emb true false n) (emb true false n') * star ((1 : Matrix (α × β) (α × β) ℂ) m n')).re
      = ∑ i, ∑ j, (ρ ((true, i), (false, j)) ((true, i), (false, j))).re := by
    rw [Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (i, j), Finset.sum_eq_single (i, j)]
    · simp [pt, emb]
    · intro x _ hx; simp [Matrix.one_apply_ne hx.symm]
    · simp
    · intro x _ hx; simp [Matrix.one_apply_ne hx.symm]
    · simp
  have q3 : (∑ m : α × β, ∑ n : α × β, ∑ n' : α × β, ptV V m n *
      pt ρ (emb false true n) (emb true false n') * star ((1 : Matrix (α × β) (α × β) ℂ) m n'))
      = (V * coh ρ).trace := by
    have : ∀ m n : α × β, ∑ n' : α × β, ptV V m n *
      pt ρ (emb false true n) (emb true false n') * star ((1 : Matrix (α × β) (α × β) ℂ) m n')
        = ptV V m n * pt ρ (emb false true n) (emb true false m) := by
      intro m n
      rw [Finset.sum_eq_single m]
      · simp
      · intro x _ hx; simp [Matrix.one_apply_ne hx.symm]
      · simp
    simp only [this, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset β))]
    rw [Finset.sum_comm (s := (Finset.univ : Finset β)) (t := (Finset.univ : Finset α))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rfl
  rw [q2, q3] at b
  have q4 : nsq (blk Ψ false true)
      = ∑ i, ∑ j, (ρ ((false, i), (true, j)) ((false, i), (true, j))).re := by
    rw [← nsq_diag, Fintype.sum_prod_type, hΨ]; rfl
  rw [q4] at b1
  have hodd : odd ρ = ∑ i, ∑ j, (ρ ((false, i), (true, j)) ((false, i), (true, j))).re +
      ∑ i, ∑ j, (ρ ((true, i), (false, j)) ((true, i), (false, j))).re := by
    unfold odd; simp only [Finset.sum_add_distrib]
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hsq : (Real.sqrt d)⁻¹ ^ 2 * d = 1 := by
    rw [inv_pow, Real.sq_sqrt hd0.le, inv_mul_cancel₀ hd0.ne']
  have b2 := mul_le_mul_of_nonneg_left b1 (sq_nonneg (Real.sqrt d)⁻¹)
  rw [← mul_assoc, hsq, one_mul] at b2
  have b3 : 2 * (Real.sqrt d)⁻¹ * (V * coh ρ).trace.re ≤ odd ρ := by rw [hodd]; linarith
  calc 2 * (V * coh ρ).trace.re = Real.sqrt d * (2 * (Real.sqrt d)⁻¹ * (V * coh ρ).trace.re) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left b3 hs.le

end PPTMetrology
end Part3

open Matrix Complex
open scoped ComplexOrder BigOperators
noncomputable section Part4
namespace PPTMetrology
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
lemma sum_sys (f : Sys α β → ℝ) : ∑ s, f s = ∑ u : α × β, f (emb false false u) + ∑ u : α × β, f (emb true true u)
    + (∑ u : α × β, f (emb false true u) + ∑ u : α × β, f (emb true false u)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, emb, Finset.sum_add_distrib]
  ring

omit [Fintype α] [Fintype β] in
lemma ham_herm : (Ham α β).IsHermitian := by
  unfold Ham
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  ext s
  simp only [Pi.star_apply, star_add, sz]
  split_ifs <;> simp

/-- Fisher information bound from a decomposition of the state into vectors. -/
lemma qfi_decomp {E : Type*} [Fintype E] [DecidableEq E] {ρ L : Matrix (Sys α β) (Sys α β) ℂ}
    (hL : IsSLD ρ (Ham α β) L) (Φ : Matrix (Sys α β) E ℂ) (hρ : Φ * Φᴴ = ρ) (κ : E → ℝ) :
    qfi ρ L ≤ 16 * ∑ k, ((1 - κ k) ^ 2 * col (blk Φ false false) k + (1 + κ k) ^ 2 * col (blk Φ true true) k
      + κ k ^ 2 * (col (blk Φ false true) k + col (blk Φ true false) k)) := by
  have hK : (Matrix.diagonal (fun k => ((2 * κ k : ℝ) : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext k; simp)
  refine (qfi_le ham_herm hL Φ hρ _ hK).trans (le_of_eq ?_)
  rw [nsq_eq_col, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ s, ‖(Ham α β * Φ - Φ * Matrix.diagonal (fun k => ((2 * κ k : ℝ) : ℂ))) s k‖ ^ 2
      = (((if s.1.1 then -1 else 1 : ℝ) + (if s.2.1 then -1 else 1 : ℝ)) - 2 * κ k) ^ 2 * ‖Φ s k‖ ^ 2 := by
    intro s
    rw [Matrix.sub_apply, Ham, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (Φ s k), ← sub_mul, norm_mul,
      mul_pow]
    congr 1
    rw [show sz s.1.1 + sz s.2.1 - ((2 * κ k : ℝ) : ℂ)
      = (((if s.1.1 then -1 else 1 : ℝ) + (if s.2.1 then -1 else 1 : ℝ) - 2 * κ k : ℝ) : ℂ) by
        unfold sz; split_ifs <;> push_cast <;> ring, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold col
  simp only [e]
  rw [sum_sys]
  simp only [emb, blk, Bool.false_eq_true, ite_false, ite_true, ← Finset.mul_sum]
  ring

lemma col_nonneg {M E : Type*} [Fintype M] (a : Matrix M E ℂ) (k : E) : 0 ≤ col a k := by
  unfold col; positivity

lemma odd_eq {E : Type*} [Fintype E] (Φ : Matrix (Sys α β) E ℂ) :
    odd (Φ * Φᴴ) = ∑ k, (col (blk Φ false true) k + col (blk Φ true false) k) := by
  rw [Finset.sum_add_distrib, ← nsq_eq_col, ← nsq_eq_col, ← nsq_diag, ← nsq_diag]
  unfold odd
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type]; rfl

lemma even_eq {E : Type*} [Fintype E] (Φ : Matrix (Sys α β) E ℂ) :
    even (Φ * Φᴴ) = ∑ k, (col (blk Φ false false) k + col (blk Φ true true) k) := by
  rw [Finset.sum_add_distrib, ← nsq_eq_col, ← nsq_eq_col, ← nsq_diag, ← nsq_diag]
  unfold even
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type]; rfl

lemma even_add_odd (ρ : Matrix (Sys α β) (Sys α β) ℂ) (h : ρ.trace = 1) : even ρ + odd ρ = 1 := by
  have := congrArg Complex.re h
  rw [Matrix.trace, Complex.re_sum, sum_sys] at this
  simp only [Matrix.diag, Complex.one_re, Fintype.sum_prod_type, emb] at this
  unfold even odd
  simp only [Finset.sum_add_distrib]
  linarith

lemma real_norm (x s m μ t : ℝ) (h0 : 0 ≤ s) (hs : s ≤ x) (hx : x ≤ 1) (h1 : 1 - μ ≤ t)
    (h2 : (1 + m) ^ 2 / 4 ≤ t) (h3 : m ≤ t) : x - (x ^ 2 - s ^ 2) + m * (1 - x) - μ * s ≤ t := by
  have hss : s ^ 2 ≤ s * x := by nlinarith
  rcases le_total x μ with h | h
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h), sq_nonneg (2 * x - (1 - m))]
  · have : s * (x - μ) ≤ x * (x - μ) := mul_le_mul_of_nonneg_right hs (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 (h0.trans hs), mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hx)]

lemma real_gen (A D O m μ t : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hO : 0 ≤ O) (h1 : 1 - μ ≤ t)
    (h2 : (1 + m) ^ 2 / 4 ≤ t) (h3 : m ≤ t) :
    ∃ κ : ℝ, (1 - κ) ^ 2 * A + (1 + κ) ^ 2 * D + κ ^ 2 * O
      ≤ t * (A + D + O) - m * O + 2 * μ * Real.sqrt (A * D) := by
  have hr0 := Real.sqrt_nonneg (A * D)
  have hr2 := Real.sq_sqrt (mul_nonneg hA hD)
  set r := Real.sqrt (A * D) with hr
  have hrle : 2 * r ≤ A + D := by nlinarith [sq_nonneg (A - D), sq_nonneg (A + D - 2 * r)]
  rcases (show 0 ≤ A + D + O by positivity).eq_or_lt with hn | hn
  · have a0 : A = 0 := by linarith
    have d0 : D = 0 := by linarith
    have o0 : O = 0 := by linarith
    exact ⟨0, by subst a0 d0 o0; simp [hr]⟩
  · set n := A + D + O with hnd
    refine ⟨(A - D) / n, ?_⟩
    have h := real_norm ((A + D) / n) (2 * r / n) m μ t (by positivity) (by gcongr)
      ((div_le_one hn).2 (by linarith)) h1 h2 h3
    have e : (1 - (A - D) / n) ^ 2 * A + (1 + (A - D) / n) ^ 2 * D + ((A - D) / n) ^ 2 * O
        = n * ((A + D) / n - (((A + D) / n) ^ 2 - (2 * r / n) ^ 2)) := by
      have : O = n - A - D := by rw [hnd]; ring
      rw [this]
      field_simp
      linear_combination (-4) * n * hr2
    have := mul_le_mul_of_nonneg_left h hn.le
    have e2 : n * ((A + D) / n - (((A + D) / n) ^ 2 - (2 * r / n) ^ 2) + m * (1 - (A + D) / n) - μ * (2 * r / n))
        = n * ((A + D) / n - (((A + D) / n) ^ 2 - (2 * r / n) ^ 2)) + m * O - 2 * μ * r := by
      have : O = n - A - D := by rw [hnd]; ring
      rw [this]; field_simp; ring
    rw [e]; linarith

lemma real_sym (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ κ : ℝ, (1 - κ) ^ 2 * A + (1 + κ) ^ 2 * D ≤ A + D ∧
      (1 - κ) ^ 2 * A + (1 + κ) ^ 2 * D ≤ 2 * Real.sqrt (A * D) := by
  have hr0 := Real.sqrt_nonneg (A * D)
  have hr2 := Real.sq_sqrt (mul_nonneg hA hD)
  set r := Real.sqrt (A * D) with hr
  have hrle : 2 * r ≤ A + D := by nlinarith [sq_nonneg (A - D), sq_nonneg (A + D - 2 * r)]
  rcases (show 0 ≤ A + D by positivity).eq_or_lt with hn | hn
  · have a0 : A = 0 := by linarith
    have d0 : D = 0 := by linarith
    exact ⟨0, by subst a0 d0; simp [hr]⟩
  · refine ⟨(A - D) / (A + D), ?_⟩
    have e : (1 - (A - D) / (A + D)) ^ 2 * A + (1 + (A - D) / (A + D)) ^ 2 * D = (2 * r) ^ 2 / (A + D) := by
      field_simp; linear_combination (-4) * (A + D) * hr2
    rw [e]
    constructor
    · rw [div_le_iff₀ hn]; nlinarith
    · rw [div_le_iff₀ hn]; nlinarith

/-- **General bound**, parametric form. -/
theorem qfi_general_aux {ρ L : Matrix (Sys α β) (Sys α β) ℂ} (h : IsPPT ρ) (htr : ρ.trace = 1)
    (hL : IsSLD ρ (Ham α β) L) (m μ t : ℝ) (hμ : 0 ≤ μ) (hm : m = μ * Real.sqrt (Fintype.card β))
    (h1 : 1 - μ ≤ t) (h2 : (1 + m) ^ 2 / 4 ≤ t) (h3 : m ≤ t) : qfi ρ L ≤ 16 * t := by
  obtain ⟨Ψ, hΨ⟩ := exists_fac h.pos
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hδ : 0 < η / (32 * (μ + 1)) := by positivity
  obtain ⟨W, hW, V, hV, hle⟩ := fc (blk Ψ false false) (blk Ψ true true) _ hδ
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hW
  have hΦ : (Ψ * W) * (Ψ * W)ᴴ = ρ := by
    rw [Matrix.conjTranspose_mul, show Ψ * W * (Wᴴ * Ψᴴ) = Ψ * (W * Wᴴ) * Ψᴴ by simp only [Matrix.mul_assoc],
      hWW, Matrix.mul_one, hΨ]
  have hb : ∀ s t', blk Ψ s t' * W = blk (Ψ * W) s t' := fun _ _ => rfl
  rw [hb, hb, show blk Ψ false false * (blk Ψ true true)ᴴ = coh ρ by rw [hΨ]; rfl] at hle
  choose κ hκ using fun k => real_gen (col (blk (Ψ * W) false false) k) (col (blk (Ψ * W) true true) k)
    (col (blk (Ψ * W) false true) k + col (blk (Ψ * W) true false) k) m μ t (col_nonneg _ _) (col_nonneg _ _)
    (add_nonneg (col_nonneg _ _) (col_nonneg _ _)) h1 h2 h3
  have hq := qfi_decomp hL (Ψ * W) hΦ κ
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hκ k
  have hrhs : ∑ k, (t * (col (blk (Ψ * W) false false) k + col (blk (Ψ * W) true true) k +
        (col (blk (Ψ * W) false true) k + col (blk (Ψ * W) true false) k)) -
      m * (col (blk (Ψ * W) false true) k + col (blk (Ψ * W) true false) k) +
      2 * μ * √(col (blk (Ψ * W) false false) k * col (blk (Ψ * W) true true) k))
      = t - m * odd ρ + 2 * μ * ∑ k, √(col (blk (Ψ * W) false false) k * col (blk (Ψ * W) true true) k) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← odd_eq, ← even_eq, hΦ, even_add_odd ρ htr, mul_one]
  rw [hrhs] at hs
  have hc := coh_bound h V hV
  have e1 := mul_le_mul_of_nonneg_left hle hμ
  have e2 := mul_le_mul_of_nonneg_left hc hμ
  have e3 : 32 * (μ * (η / (32 * (μ + 1)))) ≤ η := by
    rw [show 32 * (μ * (η / (32 * (μ + 1)))) = η * (μ / (μ + 1)) by field_simp]
    exact mul_le_of_le_one_right hη.le ((div_le_one (by linarith)).2 (by linarith))
  rw [hm] at hs
  nlinarith

/-- **Theorem 1.** For every state with positive partial transpose, the quantum Fisher information
for `H = σ_z ⊗ 1 + 1 ⊗ σ_z` is at most `16 (1 - m/√d)`, `d = d_B`,
`m = √((1 + 2/√d)² + 3) - (1 + 2/√d)`. -/
theorem qfi_general [Nonempty β] {ρ L : Matrix (Sys α β) (Sys α β) ℂ} (h : IsPPT ρ) (htr : ρ.trace = 1)
    (hL : IsSLD ρ (Ham α β) L) :
    qfi ρ L ≤ 16 * (1 - (Real.sqrt ((1 + 2 / Real.sqrt (Fintype.card β)) ^ 2 + 3)
      - (1 + 2 / Real.sqrt (Fintype.card β))) / Real.sqrt (Fintype.card β)) := by
  have hs : 0 < Real.sqrt (Fintype.card β) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  set s := Real.sqrt (Fintype.card β) with hsd
  set y := 1 + 2 / s with hy
  have hy0 : 0 < y := by positivity
  have hq := Real.sq_sqrt (show 0 ≤ y ^ 2 + 3 by positivity)
  have hgt : y ≤ Real.sqrt (y ^ 2 + 3) := Real.le_sqrt_of_sq_le (by linarith)
  set m := Real.sqrt (y ^ 2 + 3) - y with hm
  have hm0 : 0 ≤ m := sub_nonneg.2 hgt
  have hmq : (1 + m) ^ 2 / 4 = 1 - m / s := by
    have : m ^ 2 + 2 * y * m = 3 := by rw [hm]; linear_combination hq
    rw [hy] at this
    field_simp at this ⊢
    linear_combination this
  refine qfi_general_aux h htr hL m (m / s) _ (by positivity) (by rw [← hsd]; field_simp) le_rfl hmq.le ?_
  rw [← hmq]; nlinarith [sq_nonneg (1 - m)]

/-- no coherence between the even (`00`, `11`) and odd (`01`, `10`) sectors, i.e. `ρ` commutes with
`σ_z ⊗ σ_z` -/
def ParitySymmetric (ρ : Matrix (Sys α β) (Sys α β) ℂ) : Prop :=
  ∀ s t : Sys α β, (s.1.1 = s.2.1 ↔ ¬ t.1.1 = t.2.1) → ρ s t = 0

theorem qfi_symmetric_aux {ρ L : Matrix (Sys α β) (Sys α β) ℂ} (h : IsPPT ρ)
    (hsym : ParitySymmetric ρ) (hL : IsSLD ρ (Ham α β) L) :
    qfi ρ L ≤ 16 * even ρ ∧ qfi ρ L ≤ 16 * (Real.sqrt (Fintype.card β) * odd ρ) := by
  obtain ⟨Ψ, hΨ⟩ := exists_fac h.pos
  have main : ∀ δ : ℝ, 0 < δ → qfi ρ L ≤ 16 * even ρ ∧
      qfi ρ L ≤ 16 * (Real.sqrt (Fintype.card β) * odd ρ) + 32 * δ := by
    intro δ hδ
    obtain ⟨W, hW, V, hV, hle⟩ := fc (blk Ψ false false) (blk Ψ true true) _ hδ
    have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hW
    have hΦ : (Ψ * W) * (Ψ * W)ᴴ = ρ := by
      rw [Matrix.conjTranspose_mul, show Ψ * W * (Wᴴ * Ψᴴ) = Ψ * (W * Wᴴ) * Ψᴴ by simp only [Matrix.mul_assoc],
        hWW, Matrix.mul_one, hΨ]
    set Φ := Ψ * W with hΦd
    have hb : ∀ s t', blk Ψ s t' * W = blk Φ s t' := fun _ _ => rfl
    rw [hb, hb, show blk Ψ false false * (blk Ψ true true)ᴴ = coh ρ by rw [hΨ]; rfl] at hle
    let X : Matrix (Sys α β) (Sys α β ⊕ Sys α β) ℂ := Matrix.of fun s e =>
      Sum.elim (fun k => if s.1.1 = s.2.1 then Φ s k else 0) (fun k => if s.1.1 = s.2.1 then 0 else Φ s k) e
    have hX : X * Xᴴ = ρ := by
      ext s t
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [X, Matrix.conjTranspose_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
      by_cases hs : s.1.1 = s.2.1 <;> by_cases ht : t.1.1 = t.2.1
      · simp only [hs, ht, ite_true, star_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        rw [← hΦ]; rfl
      · rw [hsym s t (by simp [hs, ht])]; simp [hs, ht]
      · rw [hsym s t (by simp [hs, ht])]; simp [hs, ht]
      · simp only [hs, ht, ite_false, zero_mul, Finset.sum_const_zero, zero_add]
        rw [← hΦ]; rfl
    choose κ hκ1 hκ2 using fun k => real_sym (col (blk Φ false false) k) (col (blk Φ true true) k)
      (col_nonneg _ _) (col_nonneg _ _)
    have hq := qfi_decomp hL X hX (Sum.elim κ 0)
    have c1 : ∀ k, col (blk X false false) (Sum.inl k) = col (blk Φ false false) k := fun k => by simp [col, blk, X, emb]
    have c2 : ∀ k, col (blk X true true) (Sum.inl k) = col (blk Φ true true) k := fun k => by simp [col, blk, X, emb]
    have c3 : ∀ k, col (blk X false true) (Sum.inl k) = 0 := fun k => by simp [col, blk, X, emb]
    have c4 : ∀ k, col (blk X true false) (Sum.inl k) = 0 := fun k => by simp [col, blk, X, emb]
    have c5 : ∀ k, col (blk X false false) (Sum.inr k) = 0 := fun k => by simp [col, blk, X, emb]
    have c6 : ∀ k, col (blk X true true) (Sum.inr k) = 0 := fun k => by simp [col, blk, X, emb]
    rw [Fintype.sum_sum_type] at hq
    simp only [c1, c2, c3, c4, c5, c6, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Finset.sum_const_zero] at hq
    have s1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hκ1 k
    have s2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hκ2 k
    rw [← even_eq, hΦ] at s1
    rw [← Finset.mul_sum] at s2
    have hc := coh_bound h V hV
    constructor <;> linarith
  refine ⟨(main 1 one_pos).1, le_of_forall_pos_le_add fun η hη => ?_⟩
  have := (main (η / 32) (by positivity)).2
  linarith

/-- **Theorem 2.** The Pál–Tóth–Bene–Vértesi bound `16 √d / (1 + √d)` holds for every state with
positive partial transpose that commutes with `σ_z ⊗ σ_z`. -/
theorem qfi_symmetric {ρ L : Matrix (Sys α β) (Sys α β) ℂ} (h : IsPPT ρ) (htr : ρ.trace = 1)
    (hsym : ParitySymmetric ρ) (hL : IsSLD ρ (Ham α β) L) :
    qfi ρ L ≤ 16 * Real.sqrt (Fintype.card β) / (1 + Real.sqrt (Fintype.card β)) := by
  obtain ⟨h1, h2⟩ := qfi_symmetric_aux h hsym hL
  have h3 := even_add_odd ρ htr
  have hs := Real.sqrt_nonneg (Fintype.card β)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hs]

end PPTMetrology
end Part4

open Matrix Complex
open scoped ComplexOrder BigOperators
noncomputable section Part5
namespace PPTMetrology
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Every state has a symmetric logarithmic derivative. -/
theorem exists_sld {S : Type*} [Fintype S] [DecidableEq S] {ρ H : Matrix S S ℂ} (hρ : ρ.PosSemidef)
    (hH : H.IsHermitian) : ∃ L, IsSLD ρ H L := by
  have hh := hρ.isHermitian
  set p := hh.eigenvalues with hp
  have hp0 : ∀ i, 0 ≤ p i := hρ.eigenvalues_nonneg
  set W : Matrix S S ℂ := (hh.eigenvectorUnitary : Matrix S S ℂ) with hW
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hh.eigenvectorUnitary.2
  have hWW' : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.1 hh.eigenvectorUnitary.2
  set P := Matrix.diagonal (fun k => (p k : ℂ)) with hP
  have hs : ρ = W * P * Wᴴ := by
    have h := hh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  set K := Wᴴ * H * W with hK
  have hKh : ∀ i j, star (K j i) = K i j := by
    have : K.IsHermitian := by
      rw [hK]; exact Matrix.isHermitian_conjTranspose_mul_mul _ hH
    exact fun i j => this.apply i j
  set M : Matrix S S ℂ := Matrix.of fun i j => 2 * I * (((p i - p j) / (p i + p j) : ℝ) : ℂ) * K i j with hM
  have hMh : Mᴴ = M := by
    ext i j
    rw [Matrix.conjTranspose_apply, hM, Matrix.of_apply, Matrix.of_apply, star_mul', star_mul', hKh,
      show (p i - p j) / (p i + p j) = -((p j - p i) / (p j + p i)) by rw [add_comm (p j)]; ring]
    simp
  have hME : M * P + P * M = (2 * I) • (P * K - K * P) := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, hP, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul, hM, Matrix.of_apply, smul_eq_mul]
    rcases (add_nonneg (hp0 i) (hp0 j)).eq_or_lt with h | h
    · have h1 : p i = 0 := by linarith [hp0 i, hp0 j]
      have h2 : p j = 0 := by linarith [hp0 i, hp0 j]
      simp [h1, h2]
    · have : ((p i : ℂ) + p j) ≠ 0 := by exact_mod_cast h.ne'
      push_cast
      field_simp
      ring
  refine ⟨W * M * Wᴴ, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hMh, Matrix.mul_assoc]
  · have hHK : H = W * K * Wᴴ := by
      rw [hK, show W * (Wᴴ * H * W) * Wᴴ = (W * Wᴴ) * H * (W * Wᴴ) by simp only [Matrix.mul_assoc], hWW]; simp
    have mm : ∀ A B : Matrix S S ℂ, W * A * Wᴴ * (W * B * Wᴴ) = W * (A * B) * Wᴴ := by
      intro A B
      rw [show W * A * Wᴴ * (W * B * Wᴴ) = W * A * (Wᴴ * W) * B * Wᴴ by simp only [Matrix.mul_assoc], hWW']
      simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
    rw [hs, hHK, mm, mm, mm, mm, ← Matrix.add_mul, ← Matrix.mul_add, hME, ← Matrix.sub_mul, ← Matrix.mul_sub,
      Matrix.mul_smul, Matrix.smul_mul]

section attain
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

lemma sum_sys' {α β : Type*} [Fintype α] [Fintype β] (f : Sys α β → ℂ) :
    ∑ s, f s = ∑ u : α × β, f (emb false false u) + ∑ u : α × β, f (emb true true u)
    + (∑ u : α × β, f (emb false true u) + ∑ u : α × β, f (emb true false u)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, emb, Finset.sum_add_distrib]
  ring

/-- `(a, b) ↦ (b, a + b)` -/
def sg : G × G ≃ G × G where
  toFun u := (u.2, u.1 + u.2)
  invFun v := (v.2 - v.1, v.1)
  left_inv u := by simp
  right_inv v := by simp

/-- block matrix with prescribed qubit blocks, zero between the even and odd sectors -/
def blkM (A B C D X Y : Matrix (G × G) (G × G) ℂ) : Matrix (Sys G G) (Sys G G) ℂ := fun s t =>
  match s.1.1, s.2.1, t.1.1, t.2.1 with
  | false, false, false, false => A (s.1.2, s.2.2) (t.1.2, t.2.2)
  | false, false, true, true => B (s.1.2, s.2.2) (t.1.2, t.2.2)
  | true, true, false, false => C (s.1.2, s.2.2) (t.1.2, t.2.2)
  | true, true, true, true => D (s.1.2, s.2.2) (t.1.2, t.2.2)
  | false, true, false, true => X (s.1.2, s.2.2) (t.1.2, t.2.2)
  | true, false, true, false => Y (s.1.2, s.2.2) (t.1.2, t.2.2)
  | _, _, _, _ => 0

lemma blkM_mul (A B C D X Y A' B' C' D' X' Y' : Matrix (G × G) (G × G) ℂ) :
    blkM A B C D X Y * blkM A' B' C' D' X' Y' =
      blkM (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') (X * X') (Y * Y') := by
  ext ⟨⟨s1, a⟩, ⟨s2, b⟩⟩ ⟨⟨t1, a'⟩, ⟨t2, b'⟩⟩
  rw [Matrix.mul_apply, sum_sys']
  cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;>
    simp [blkM, emb, Matrix.mul_apply, Matrix.add_apply]

lemma blkM_add (A B C D X Y A' B' C' D' X' Y' : Matrix (G × G) (G × G) ℂ) :
    blkM A B C D X Y + blkM A' B' C' D' X' Y' =
      blkM (A + A') (B + B') (C + C') (D + D') (X + X') (Y + Y') := by
  ext ⟨⟨s1, a⟩, ⟨s2, b⟩⟩ ⟨⟨t1, a'⟩, ⟨t2, b'⟩⟩
  cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;> simp [blkM]

lemma blkM_trace (A B C D X Y : Matrix (G × G) (G × G) ℂ) :
    (blkM A B C D X Y).trace = A.trace + D.trace + (X.trace + Y.trace) := by
  rw [Matrix.trace, sum_sys']; simp [blkM, emb, Matrix.trace]

/-- permutation matrix of `sg` -/
def Q : Matrix (G × G) (G × G) ℂ := Matrix.of fun u v => if sg u = v then 1 else 0

lemma QQ : (Q : Matrix (G × G) (G × G) ℂ) * Qᴴ = 1 := by
  ext u v
  simp [Q, Matrix.mul_apply, Matrix.one_apply, eq_comm]

lemma QQ' : (Q : Matrix (G × G) (G × G) ℂ)ᴴ * Q = 1 := mul_eq_one_comm.1 QQ

/-- columns `|i, m - i⟩` -/
def sumM : Matrix (G × G) G ℂ := Matrix.of fun u m => if u.1 + u.2 = m then 1 else 0
/-- columns `|m, m⟩` -/
def diaM : Matrix (G × G) G ℂ := Matrix.of fun u m => if u = (m, m) then 1 else 0
/-- columns `|i, i + m⟩` -/
def difM : Matrix (G × G) G ℂ := Matrix.of fun u m => if u.1 + m = u.2 then 1 else 0

/-- Gram matrix `X X†` -/
def gram {m n : Type*} [Fintype n] (X : Matrix m n ℂ) : Matrix m m ℂ := Matrix.of fun i j => ∑ k, X i k * star (X j k)

/-- The state, with weights `c` (even part), `e` and `f` (odd part). -/
def st (c e f : ℝ) : Matrix (Sys G G) (Sys G G) ℂ :=
  blkM ((c : ℂ) • 1) ((c : ℂ) • Q) ((c : ℂ) • Qᴴ) ((c : ℂ) • 1) ((e : ℂ) • gram sumM) ((f : ℂ) • gram diaM)

/-- matrix with prescribed rows in the four qubit sectors -/
def stk {K : Type*} (A D X Y : Matrix (G × G) K ℂ) : Matrix (Sys G G) K ℂ := fun s k =>
  match s.1.1, s.2.1 with
  | false, false => A (s.1.2, s.2.2) k
  | true, true => D (s.1.2, s.2.2) k
  | false, true => X (s.1.2, s.2.2) k
  | true, false => Y (s.1.2, s.2.2) k

lemma pos_self {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : (gram A).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose A

lemma st_pos (c e f : ℝ) (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f) :
    (st c e f : Matrix (Sys G G) (Sys G G) ℂ).PosSemidef := by
  have h : (st c e f : Matrix (Sys G G) (Sys G G) ℂ) =
      (c : ℂ) • gram (stk 1 Qᴴ 0 0) + (e : ℂ) • gram (stk 0 0 sumM 0)
        + (f : ℂ) • gram (stk 0 0 0 diaM) := by
    have q1 := fun u v : G × G => congrFun (congrFun (QQ' (G := G)) u) v
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] at q1
    ext ⟨⟨s1, a⟩, ⟨s2, b⟩⟩ ⟨⟨t1, a'⟩, ⟨t2, b'⟩⟩
    cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, gram, Matrix.of_apply] <;>
      simp [st, blkM, stk, gram, Matrix.mul_apply, Matrix.one_apply, q1, ← Finset.mul_sum]
  rw [h]
  have hc' : (0 : ℂ) ≤ c := by exact_mod_cast hc
  have he' : (0 : ℂ) ≤ e := by exact_mod_cast he
  have hf' : (0 : ℂ) ≤ f := by exact_mod_cast hf
  exact (((pos_self _).smul hc').add ((pos_self _).smul he')).add ((pos_self _).smul hf')

lemma st_ppt (c e f : ℝ) (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f) (h : e * f = c ^ 2) :
    (pt (st c e f : Matrix (Sys G G) (Sys G G) ℂ)).PosSemidef := by
  have hs : ((Real.sqrt e : ℝ) : ℂ) * ((Real.sqrt f : ℝ) : ℂ) = c := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul he, h, Real.sqrt_sq hc]
  have hs' : ((Real.sqrt f : ℝ) : ℂ) * ((Real.sqrt e : ℝ) : ℂ) = c := by rw [mul_comm, hs]
  have hee : ((Real.sqrt e : ℝ) : ℂ) * ((Real.sqrt e : ℝ) : ℂ) = e := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt he]
  have hff : ((Real.sqrt f : ℝ) : ℂ) * ((Real.sqrt f : ℝ) : ℂ) = f := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hf]
  have h : pt (st c e f : Matrix (Sys G G) (Sys G G) ℂ) =
      (c : ℂ) • gram (stk (K := G × G) 1 0 0 0) + (c : ℂ) • gram (stk (K := G × G) 0 1 0 0)
        + gram (stk 0 0 (((Real.sqrt e : ℝ) : ℂ) • difM) (((Real.sqrt f : ℝ) : ℂ) • diaM)) := by
    ext ⟨⟨s1, a⟩, ⟨s2, b⟩⟩ ⟨⟨t1, a'⟩, ⟨t2, b'⟩⟩
    cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, gram, Matrix.of_apply] <;>
      simp [pt, st, blkM, stk, gram, Matrix.mul_apply, Matrix.one_apply, difM, diaM, sumM, Q, sg]
    · simp only [eq_comm]
    · have k : ∀ x, a + x = b ↔ x = b - a := fun x => by rw [eq_sub_iff_add_eq, add_comm]
      simp only [k, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have k2 : a' + (b - a) = b' ↔ a + b' = a' + b := by
        constructor <;> intro h
        · rw [← h]; abel
        · rw [← add_sub_assoc, ← h]; abel
      by_cases h2 : a + b' = a' + b <;> simp [k2, h2, hee]
    · have k : ∀ x, a + x = b ↔ x = b - a := fun x => by rw [eq_sub_iff_add_eq, add_comm]
      simp only [k, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have k2 : (a' = b - a ∧ b' = b - a) ↔ (b' = a' ∧ b' = b - a) := by
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2.trans h1.symm, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1.symm.trans h2, h2⟩
      simp only [k2]
      by_cases h2 : (b' = a' ∧ b' = b - a)
      · simp only [ite_eq_left h2, Complex.conj_ofReal, hs]
      · simp only [ite_eq_right h2, map_zero, mul_zero]
    · by_cases h1 : b = a
      · subst h1
        by_cases h2 : a' + b = b' <;> simp [h2, hs']
      · have : ∀ x, ¬ (a = x ∧ b = x) := fun x h => h1 (h.2.trans h.1.symm)
        simp [this, h1]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : a = x <;> by_cases h2 : b = x <;> by_cases h3 : a' = x <;> by_cases h4 : b' = x <;>
        simp [h1, h2, h3, h4, hff]
    · simp only [eq_comm]
  rw [h]
  have hc' : (0 : ℂ) ≤ c := by exact_mod_cast hc
  exact (((pos_self _).smul hc').add ((pos_self _).smul hc')).add (pos_self _)

/-- its symmetric logarithmic derivative -/
def Lst : Matrix (Sys G G) (Sys G G) ℂ := blkM 0 ((-4 * I) • Q) ((4 * I) • Qᴴ) 0 0 0

lemma st_sld (c e f : ℝ) : IsSLD (st c e f : Matrix (Sys G G) (Sys G G) ℂ) (Ham G G) Lst := by
  constructor
  · ext ⟨⟨s1, a⟩, ⟨s2, b⟩⟩ ⟨⟨t1, a'⟩, ⟨t2, b'⟩⟩
    cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;> simp [Lst, blkM]
  · have hH : (Ham G G) = blkM ((2 : ℂ) • 1) 0 0 ((-2 : ℂ) • 1) 0 0 := by
      ext ⟨⟨s1, a⟩, ⟨s2, b⟩⟩ ⟨⟨t1, a'⟩, ⟨t2, b'⟩⟩
      cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;>
        simp [Ham, blkM, sz, Matrix.diagonal_apply, Matrix.one_apply] <;> norm_num
    rw [hH, st, Lst, blkM_mul, blkM_mul, blkM_mul, blkM_mul, blkM_add]
    ext ⟨⟨s1, a⟩, ⟨s2, b⟩⟩ ⟨⟨t1, a'⟩, ⟨t2, b'⟩⟩
    cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;>
      simp [blkM, QQ, QQ'] <;> ring

lemma st_trace (c e f : ℝ) : (st c e f : Matrix (Sys G G) (Sys G G) ℂ).trace
    = ((2 * c * Fintype.card G ^ 2 + e * Fintype.card G ^ 2 + f * Fintype.card G : ℝ) : ℂ) := by
  have h1 : (gram sumM : Matrix (G × G) (G × G) ℂ).trace = (Fintype.card G : ℂ) ^ 2 := by
    simp [Matrix.trace, gram, sumM, pow_two]
  have h2 : (gram diaM : Matrix (G × G) (G × G) ℂ).trace = (Fintype.card G : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, gram, Matrix.of_apply, diaM]
    rw [Finset.sum_comm]; simp
  rw [st, blkM_trace]
  simp only [Matrix.trace_smul, h1, h2, Matrix.trace_one, Fintype.card_prod, smul_eq_mul]
  push_cast; ring

lemma st_qfi (c e f : ℝ) : qfi (st c e f : Matrix (Sys G G) (Sys G G) ℂ) Lst = 32 * c * Fintype.card G ^ 2 := by
  have : ((st c e f : Matrix (Sys G G) (Sys G G) ℂ) * Lst * Lst).trace = ((32 * c * Fintype.card G ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc, st, Lst, blkM_mul, blkM_mul, blkM_trace]
    simp [QQ, QQ', smul_smul]
    ring_nf
    simp
  rw [qfi, this, Complex.ofReal_re]

/-- **Theorem 3.** For every `d = |G| ≥ 1` there is a parity-symmetric state with positive partial
transpose that reaches `16 √d / (1 + √d)`. -/
theorem attained [Nonempty G] : ∃ ρ L : Matrix (Sys G G) (Sys G G) ℂ, IsPPT ρ ∧ ρ.trace = 1 ∧ ParitySymmetric ρ ∧
    IsSLD ρ (Ham G G) L ∧ qfi ρ L = 16 * Real.sqrt (Fintype.card G) / (1 + Real.sqrt (Fintype.card G)) := by
  have hd : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set s := Real.sqrt (Fintype.card G) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hd
  have hd2 : (Fintype.card G : ℝ) = s ^ 2 := (Real.sq_sqrt hd.le).symm
  set q := 1 / (1 + s) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨st (s * q / (2 * s ^ 4)) (q / (2 * s ^ 4)) (q / (2 * s ^ 2)), Lst, ⟨st_pos _ _ _ (by positivity)
    (by positivity) (by positivity), st_ppt _ _ _ (by positivity) (by positivity) (by positivity)
    (by field_simp)⟩, ?_, ?_, st_sld _ _ _, ?_⟩
  · rw [st_trace, hd2, ← Complex.ofReal_one]
    congr 1
    rw [hq]; field_simp; ring
  · rintro ⟨⟨s1, a⟩, ⟨s2, b⟩⟩ ⟨⟨t1, a'⟩, ⟨t2, b'⟩⟩ h
    cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;> first | rfl | (exfalso; simp at h)
  · rw [st_qfi, hd2, hq]; field_simp; ring

end attain
end PPTMetrology
end Part5

#print axioms PPTMetrology.qfi_symmetric
#print axioms PPTMetrology.qfi_general
#print axioms PPTMetrology.attained
#print axioms PPTMetrology.exists_sld
