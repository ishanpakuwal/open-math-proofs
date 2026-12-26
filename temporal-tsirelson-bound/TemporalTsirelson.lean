import Mathlib
set_option linter.all false

/-!
# The temporal Tsirelson bound for divisible quantum dynamics

T. Le, F. A. Pollock, T. Paterek, M. Paternostro, K. Modi, "Divisible quantum dynamics satisfies
temporal Tsirelson's bound", arXiv:1510.04425. Two conjectures of that paper:

* for all channels `Λ_A, Λ_E, Λ_B` the temporal Bell function is at most `2√2`: **true**, in every
  finite dimension (`temporal_tsirelson`);
* if the input is maximally mixed and `Λ_E` is entanglement-breaking, it is at most `2`: **false**
  (`classical_bound_false`).
-/

open Matrix Real
open scoped ComplexOrder

namespace TemporalTsirelson

section Defs
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A density matrix. -/
def IsState (ρ : Matrix n n ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- An observable of a projective measurement with outcomes `±1`. -/
def IsObs (A : Matrix n n ℂ) : Prop := A.IsHermitian ∧ A * A = 1

/-- The map with Kraus operators `K`. -/
def ch {ι : Type} [Fintype ι] (K : ι → Matrix m n ℂ) (X : Matrix n n ℂ) : Matrix m m ℂ :=
  ∑ i, K i * X * (K i)ᴴ

/-- `K` are the Kraus operators of a quantum channel (a completely positive trace-preserving map). -/
def IsChannel {ι : Type} [Fintype ι] (K : ι → Matrix m n ℂ) : Prop := ∑ i, (K i)ᴴ * K i = 1

/-- Entanglement-breaking channels are those with Kraus operators of rank at most one. -/
def IsEB {ι : Type} (K : ι → Matrix m n ℂ) : Prop :=
  ∀ i, ∃ u : m → ℂ, ∃ v : n → ℂ, K i = vecMulVec u v

/-- Projector onto the outcome `x = ±1` of the observable `A`. -/
noncomputable def proj (A : Matrix n n ℂ) (x : ℝ) : Matrix n n ℂ := (1/2 : ℝ) • (1 + x • A)

/-- Correlation function: measure `A` on `σ`, let the collapsed state evolve by `Λ`, measure `B`. -/
noncomputable def corr (σ A : Matrix n n ℂ) (Λ : Matrix n n ℂ → Matrix m m ℂ) (B : Matrix m m ℂ) : ℝ :=
  ∑ x ∈ ({1, -1} : Finset ℝ), ∑ y ∈ ({1, -1} : Finset ℝ),
    x * y * (proj B y * Λ (proj A x * σ * proj A x)).trace.re

end Defs

section Bell
variable {d₁ d₂ d₃ d₄ a e b : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
  [Fintype d₃] [DecidableEq d₃] [Fintype d₄] [DecidableEq d₄] [Fintype a] [Fintype e] [Fintype b]

/-- The temporal Bell function (1), `E₁₃ + E₁₄ + E₂₃ - E₂₄`. -/
noncomputable def bell (ρ : Matrix d₁ d₁ ℂ) (KA : a → Matrix d₂ d₁ ℂ) (KE : e → Matrix d₃ d₂ ℂ)
    (KB : b → Matrix d₄ d₃ ℂ) (A₁ : Matrix d₁ d₁ ℂ) (A₂ : Matrix d₂ d₂ ℂ) (B₁ : Matrix d₃ d₃ ℂ)
    (B₂ : Matrix d₄ d₄ ℂ) : ℝ :=
  corr ρ A₁ (fun X => ch KE (ch KA X)) B₁ + corr ρ A₁ (fun X => ch KB (ch KE (ch KA X))) B₂
    + corr (ch KA ρ) A₂ (ch KE) B₁ - corr (ch KA ρ) A₂ (fun X => ch KB (ch KE X)) B₂

end Bell

section Tools
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {ι : Type} [Fintype ι]

/-- The dual map (Heisenberg picture). -/
def du (K : ι → Matrix m n ℂ) (Y : Matrix m m ℂ) : Matrix n n ℂ := ∑ i, (K i)ᴴ * Y * K i

/-- Expectation value. -/
noncomputable def ex (ρ M : Matrix n n ℂ) : ℝ := (M * ρ).trace.re

lemma ex_add (ρ M N : Matrix n n ℂ) : ex ρ (M + N) = ex ρ M + ex ρ N := by
  simp [ex, Matrix.add_mul, trace_add]
lemma ex_sub (ρ M N : Matrix n n ℂ) : ex ρ (M - N) = ex ρ M - ex ρ N := by
  simp [ex, Matrix.sub_mul, trace_sub]
lemma ex_smul (ρ M : Matrix n n ℂ) (r : ℝ) : ex ρ (r • M) = r * ex ρ M := by
  simp [ex, Matrix.smul_mul, trace_smul]
lemma ex_neg (ρ M : Matrix n n ℂ) : ex ρ (-M) = -ex ρ M := by simp [ex, trace_neg]
lemma ex_one {ρ : Matrix n n ℂ} (h : IsState ρ) : ex ρ 1 = 1 := by simp [ex, h.2]

open scoped MatrixOrder in
lemma psd_fac {B : Matrix n n ℂ} (hB : B.PosSemidef) : ∃ C : Matrix n n ℂ, B = Cᴴ * C := by
  obtain ⟨C, h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.2 hB)
  exact ⟨C, h⟩

lemma ex_sq_nonneg {ρ : Matrix n n ℂ} (h : IsState ρ) (M : Matrix m n ℂ) : 0 ≤ ex ρ (Mᴴ * M) := by
  obtain ⟨C, hC⟩ := psd_fac h.1
  have : 0 ≤ ((M * Cᴴ) * (M * Cᴴ)ᴴ).trace := (posSemidef_self_mul_conjTranspose (M * Cᴴ)).trace_nonneg
  have e : (Mᴴ * M * ρ).trace = ((M * Cᴴ) * (M * Cᴴ)ᴴ).trace := by
    rw [hC, conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = (Mᴴ * (M * Cᴴ * C)).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [ex, e]
  exact (Complex.le_def.1 this).1

lemma du_add (K : ι → Matrix m n ℂ) (Y W : Matrix m m ℂ) : du K (Y + W) = du K Y + du K W := by
  simp [du, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
lemma du_herm (K : ι → Matrix m n ℂ) {Y : Matrix m m ℂ} (h : Y.IsHermitian) :
    (du K Y).IsHermitian := by
  unfold Matrix.IsHermitian du
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.eq, Matrix.mul_assoc]

/-- Duality of the two pictures. -/
lemma du_trace (K : ι → Matrix m n ℂ) (Y : Matrix m m ℂ) (X : Matrix n n ℂ) :
    (Y * ch K X).trace = (du K Y * X).trace := by
  unfold ch du
  rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc _ = ((Y * K i * X) * (K i)ᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

lemma ex_ch (K : ι → Matrix m n ℂ) (ρ : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    ex (ch K ρ) Y = ex ρ (du K Y) := by unfold ex; rw [du_trace]

lemma ch_state {K : ι → Matrix m n ℂ} (hK : IsChannel K) {ρ : Matrix n n ℂ} (h : IsState ρ) :
    IsState (ch K ρ) := by
  constructor
  · exact posSemidef_sum _ fun i _ => h.1.mul_mul_conjTranspose_same (K i)
  · have := du_trace K 1 ρ
    rw [Matrix.one_mul] at this
    rw [this, ← h.2]
    have e : du K (1 : Matrix m m ℂ) = 1 := by unfold du; unfold IsChannel at hK; simpa using hK
    rw [e, Matrix.one_mul]

/-- Kadison–Schwarz inequality in the state `ρ`: `Λ†(Y)² ≤ Λ†(Y²)`. -/
lemma kadison {K : ι → Matrix m n ℂ} (hK : IsChannel K) {ρ : Matrix n n ℂ} (h : IsState ρ)
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) :
    ex ρ (du K Y * du K Y) ≤ ex ρ (du K (Y * Y)) := by
  set Z := du K Y with hZ
  have hZh : Z.IsHermitian := du_herm K hY
  have e : du K (Y * Y) - Z * Z = ∑ i, (Y * K i - K i * Z)ᴴ * (Y * K i - K i * Z) := by
    have t : ∀ i, (Y * K i - K i * Z)ᴴ * (Y * K i - K i * Z)
        = (K i)ᴴ * (Y * Y) * K i - ((K i)ᴴ * Y * K i) * Z - Z * ((K i)ᴴ * Y * K i)
          + Z * ((K i)ᴴ * K i) * Z := by
      intro i
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hY.eq, hZh.eq]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    simp_rw [t]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Matrix.sum_mul,
      ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
    have hK' : ∑ i, (K i)ᴴ * K i = 1 := hK
    have hZ' : ∑ i, (K i)ᴴ * Y * K i = Z := rfl
    rw [hK', hZ']
    unfold du
    simp
  have : 0 ≤ ex ρ (du K (Y * Y) - Z * Z) := by
    rw [e]
    have s : ex ρ (∑ i, (Y * K i - K i * Z)ᴴ * (Y * K i - K i * Z))
        = ∑ i, ex ρ ((Y * K i - K i * Z)ᴴ * (Y * K i - K i * Z)) := by
      unfold ex; rw [Matrix.sum_mul, trace_sum, Complex.re_sum]
    rw [s]
    exact Finset.sum_nonneg fun i _ => ex_sq_nonneg h _
  rw [ex_sub] at this
  linarith

/-- The correlation function in the Heisenberg picture. -/
lemma corr_eq (σ A : Matrix n n ℂ) (Λ : Matrix n n ℂ → Matrix m m ℂ) (B : Matrix m m ℂ)
    (Z O : Matrix n n ℂ) (hZ : ∀ X, (B * Λ X).trace = (Z * X).trace)
    (hO : ∀ X, (Λ X).trace = (O * X).trace) :
    corr σ A Λ B = 1/2 * ex σ (A * Z + Z * A) := by
  have hne : (1:ℝ) ≠ -1 := by norm_num
  have t : ∀ y : ℝ, ∀ X, (proj B y * Λ X).trace = (1/2 : ℝ) • ((O * X).trace + y • (Z * X).trace) := by
    intro y X
    rw [proj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, trace_smul, trace_add,
      trace_smul, hZ, hO]
  have key : (Z * (proj A 1 * σ * proj A 1)).trace - (Z * (proj A (-1) * σ * proj A (-1))).trace
      = (1/2 : ℝ) • ((A * Z + Z * A) * σ).trace := by
    have c : (Z * (σ * A)).trace = (A * Z * σ).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    have e : Z * (proj A 1 * σ * proj A 1) - Z * (proj A (-1) * σ * proj A (-1))
        = (1/2 : ℝ) • (Z * (σ * A) + Z * A * σ) := by
      unfold proj
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, smul_add, smul_smul, Matrix.mul_assoc]
      module
    rw [← trace_sub, e, trace_smul, trace_add, c, ← trace_add, Matrix.add_mul]
  have key' := congrArg Complex.re key
  unfold corr
  rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne, t, t, t, t]
  simp only [ex, Complex.sub_re, Complex.smul_re, Complex.add_re, smul_eq_mul] at key' ⊢
  linarith

/-- Cauchy–Schwarz in the form that is needed. -/
lemma cs {ρ : Matrix n n ℂ} (h : IsState ρ) {A Z : Matrix n n ℂ} (hA : IsObs A) (hZ : Z.IsHermitian) :
    √2 * ex ρ (A * Z + Z * A) ≤ 2 + ex ρ (Z * Z) := by
  have s : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have h1 := ex_sq_nonneg h (√2 • A - Z)
  have e : (√2 • A - Z)ᴴ * (√2 • A - Z) = (√2 * √2) • (1 : Matrix n n ℂ) - √2 • (A * Z + Z * A) + Z * Z := by
    rw [conjTranspose_sub, conjTranspose_smul, hA.1.eq, hZ.eq]
    simp only [star_trivial, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hA.2, smul_add]
    module
  rw [e, s, ex_add, ex_sub, ex_smul, ex_smul, ex_one h] at h1
  linarith

lemma obs_neg {A : Matrix n n ℂ} (h : IsObs A) : IsObs (-A) := ⟨h.1.neg, by simpa using h.2⟩

end Tools

section Main
variable {d₁ d₂ d₃ d₄ a e b : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
  [Fintype d₃] [DecidableEq d₃] [Fintype d₄] [DecidableEq d₄] [Fintype a] [Fintype e] [Fintype b]

lemma bell_eq (ρ : Matrix d₁ d₁ ℂ) (KA : a → Matrix d₂ d₁ ℂ) (KE : e → Matrix d₃ d₂ ℂ)
    (KB : b → Matrix d₄ d₃ ℂ) (A₁ : Matrix d₁ d₁ ℂ) (A₂ : Matrix d₂ d₂ ℂ) (B₁ : Matrix d₃ d₃ ℂ)
    (B₂ : Matrix d₄ d₄ ℂ) :
    bell ρ KA KE KB A₁ A₂ B₁ B₂
      = 1/2 * ex ρ (A₁ * du KA (du KE B₁ + du KE (du KB B₂)) + du KA (du KE B₁ + du KE (du KB B₂)) * A₁)
        + 1/2 * ex (ch KA ρ) (A₂ * (du KE B₁ - du KE (du KB B₂)) + (du KE B₁ - du KE (du KB B₂)) * A₂) := by
  have o : ∀ {p q κ : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype κ]
      (K : κ → Matrix p q ℂ) (X : Matrix q q ℂ), (ch K X).trace = (du K 1 * X).trace := by
    intro p q κ _ _ _ _ _ K X
    rw [← du_trace, Matrix.one_mul]
  unfold bell
  rw [corr_eq ρ A₁ _ B₁ (du KA (du KE B₁)) (du KA (du KE 1)) (fun X => by rw [du_trace, du_trace])
      (fun X => by rw [o, du_trace]),
    corr_eq ρ A₁ _ B₂ (du KA (du KE (du KB B₂))) (du KA (du KE (du KB 1)))
      (fun X => by rw [du_trace, du_trace, du_trace]) (fun X => by rw [o, du_trace, du_trace]),
    corr_eq (ch KA ρ) A₂ _ B₁ (du KE B₁) (du KE 1) (fun X => by rw [du_trace]) (fun X => by rw [o]),
    corr_eq (ch KA ρ) A₂ _ B₂ (du KE (du KB B₂)) (du KE (du KB 1))
      (fun X => by rw [du_trace, du_trace]) (fun X => by rw [o, du_trace])]
  rw [du_add]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, ex_add, ex_sub]
  ring

lemma upper {ρ : Matrix d₁ d₁ ℂ} {KA : a → Matrix d₂ d₁ ℂ} {KE : e → Matrix d₃ d₂ ℂ}
    {KB : b → Matrix d₄ d₃ ℂ} {A₁ : Matrix d₁ d₁ ℂ} {A₂ : Matrix d₂ d₂ ℂ} {B₁ : Matrix d₃ d₃ ℂ}
    {B₂ : Matrix d₄ d₄ ℂ} (hρ : IsState ρ) (hA : IsChannel KA) (hE : IsChannel KE)
    (hB : IsChannel KB) (h1 : IsObs A₁) (h2 : IsObs A₂) (h3 : IsObs B₁) (h4 : IsObs B₂) :
    bell ρ KA KE KB A₁ A₂ B₁ B₂ ≤ 2 * √2 := by
  rw [bell_eq]
  set Y₁ := du KE B₁ with hY1
  set Y₂ := du KE (du KB B₂) with hY2
  have H1 : Y₁.IsHermitian := du_herm _ h3.1
  have H2 : Y₂.IsHermitian := du_herm _ (du_herm _ h4.1)
  have hρ' := ch_state hA hρ
  have hρE := ch_state hE hρ'
  have hρB := ch_state hB hρE
  have c1 := cs hρ h1 (du_herm KA (H1.add H2))
  have c2 := cs hρ' h2 (H1.sub H2)
  have k1 := kadison hA hρ (H1.add H2)
  rw [← ex_ch] at k1
  have y1 : ex (ch KA ρ) (Y₁ * Y₁) ≤ 1 := by
    have := kadison hE hρ' h3.1
    rwa [← ex_ch, h3.2, ex_one hρE] at this
  have y2 : ex (ch KA ρ) (Y₂ * Y₂) ≤ 1 := by
    have q1 := kadison hE hρ' (du_herm KB h4.1)
    rw [← ex_ch] at q1
    have q2 := kadison hB hρE h4.1
    rw [← ex_ch, h4.2, ex_one hρB] at q2
    linarith
  have par : ex (ch KA ρ) ((Y₁ + Y₂) * (Y₁ + Y₂)) + ex (ch KA ρ) ((Y₁ - Y₂) * (Y₁ - Y₂))
      = 2 * ex (ch KA ρ) (Y₁ * Y₁) + 2 * ex (ch KA ρ) (Y₂ * Y₂) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, ex_add, ex_sub]
    ring
  have s : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have s0 : 0 < √2 := by positivity
  refine le_of_mul_le_mul_left ?_ s0
  nlinarith

/-- **The temporal Tsirelson bound** for all channels in all finite dimensions. -/
theorem temporal_tsirelson {ρ : Matrix d₁ d₁ ℂ} {KA : a → Matrix d₂ d₁ ℂ} {KE : e → Matrix d₃ d₂ ℂ}
    {KB : b → Matrix d₄ d₃ ℂ} {A₁ : Matrix d₁ d₁ ℂ} {A₂ : Matrix d₂ d₂ ℂ} {B₁ : Matrix d₃ d₃ ℂ}
    {B₂ : Matrix d₄ d₄ ℂ} (hρ : IsState ρ) (hA : IsChannel KA) (hE : IsChannel KE)
    (hB : IsChannel KB) (h1 : IsObs A₁) (h2 : IsObs A₂) (h3 : IsObs B₁) (h4 : IsObs B₂) :
    |bell ρ KA KE KB A₁ A₂ B₁ B₂| ≤ 2 * √2 := by
  rw [abs_le]
  refine ⟨?_, upper hρ hA hE hB h1 h2 h3 h4⟩
  have h := upper hρ hA hE hB (obs_neg h1) (obs_neg h2) h3 h4
  have e : bell ρ KA KE KB (-A₁) (-A₂) B₁ B₂ = -bell ρ KA KE KB A₁ A₂ B₁ B₂ := by
    rw [bell_eq, bell_eq]
    simp only [Matrix.neg_mul, Matrix.mul_neg, ← neg_add, ex_neg]
    ring
  rw [e] at h; linarith

end Main

/-! ### The classical bound fails for entanglement-breaking dynamics -/

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Measure in the computational basis; prepare `|0⟩` after `0` and `|+⟩` after `1`. -/
noncomputable def KA : Fin 2 → M2 := ![!![1, 0; 0, 0], ((√2 / 2 : ℝ) : ℂ) • !![0, 1; 0, 1]]
/-- Complete dephasing. -/
def KE : Fin 2 → M2 := ![!![1, 0; 0, 0], !![0, 0; 0, 1]]
/-- Reset to `|1⟩`. -/
def KB : Fin 2 → M2 := ![!![0, 0; 1, 0], !![0, 0; 0, 1]]
def σz : M2 := !![1, 0; 0, -1]
/-- `(3 σ_z + σ_x) / √10` -/
noncomputable def A₂ : M2 := ((√10 / 10 : ℝ) : ℂ) • !![3, 1; 1, -3]

lemma h2c : ((√2 / 2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1/2 := by
  rw [← Complex.ofReal_mul]
  have : √2 / 2 * (√2 / 2) = 1/2 := by nlinarith [mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [this]; norm_num

lemma h10c : ((√10 / 10 : ℝ) : ℂ) * ((√10 / 10 : ℝ) : ℂ) = 1/10 := by
  rw [← Complex.ofReal_mul]
  have : √10 / 10 * (√10 / 10) = 1/10 := by nlinarith [mul_self_sqrt (show (0:ℝ) ≤ 10 by norm_num)]
  rw [this]; norm_num

lemma KA_channel : IsChannel KA := by
  unfold IsChannel KA
  rw [Fin.sum_univ_two]
  simp only [cons_val_zero, cons_val_one, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    smul_mul_smul_comm, h2c]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
lemma KE_channel : IsChannel KE := by
  unfold IsChannel KE
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma KB_channel : IsChannel KB := by
  unfold IsChannel KB
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma KE_EB : IsEB KE := by
  intro i; fin_cases i
  · exact ⟨![1, 0], ![1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp [KE, vecMulVec_apply]⟩
  · exact ⟨![0, 1], ![0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [KE, vecMulVec_apply]⟩
lemma σz_obs : IsObs σz := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [σz, Matrix.mul_apply, Fin.sum_univ_two]
lemma A₂_obs : IsObs A₂ := by
  constructor
  · unfold Matrix.IsHermitian A₂
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  · unfold A₂
    rw [smul_mul_smul_comm, h10c]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
lemma mixed_state : IsState ((1/2 : ℂ) • (1 : M2)) := by
  refine ⟨PosSemidef.one.smul (by positivity), ?_⟩
  rw [trace_smul, trace_one]; simp

lemma bell_value : bell ((1/2 : ℂ) • (1 : M2)) KA KE KB σz A₂ σz σz = (1 + √10) / 2 := by
  have y1 : du KE σz = !![1, 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [du, KE, σz, Matrix.mul_apply, Fin.sum_univ_two]
  have y2 : du KE (du KB σz) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [du, KE, KB, σz, Matrix.mul_apply, Fin.sum_univ_two]
  have s : du KE σz + du KE (du KB σz) = !![0, 0; 0, -2] := by
    rw [y1, y2]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have t : du KE σz - du KE (du KB σz) = !![2, 0; 0, 0] := by
    rw [y1, y2]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have a1 : du KA !![0, 0; 0, -2] = !![0, 0; 0, -1] := by
    unfold du KA
    rw [Fin.sum_univ_two]
    simp only [cons_val_zero, cons_val_one, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2c]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have a2 : ch KA ((1/2 : ℂ) • (1 : M2)) = !![3/4, 1/4; 1/4, 1/4] := by
    unfold ch KA
    rw [Fin.sum_univ_two]
    simp only [cons_val_zero, cons_val_one, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2c, Matrix.mul_one]
    have q := h2c
    push_cast at q
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two] <;> grind
  rw [bell_eq, s, t, a1, a2]
  have e1 : ex ((1/2 : ℂ) • (1 : M2)) (σz * !![0, 0; 0, -1] + !![0, 0; 0, -1] * σz) = 1 := by
    unfold ex; simp [σz, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have e2 : ex (!![3/4, 1/4; 1/4, 1/4] : M2) (A₂ * !![2, 0; 0, 0] + !![2, 0; 0, 0] * A₂) = √10 := by
    have : A₂ * !![2, 0; 0, 0] + !![2, 0; 0, 0] * A₂
        = (√10 / 10 : ℝ) • (!![12, 2; 2, 0] : M2) := by
      unfold A₂
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [this, ex_smul]
    unfold ex; simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [e1, e2]; ring

/-- **The conjectured classical bound is false**: with maximally mixed input and an
entanglement-breaking `Λ_E`, the Bell function can exceed `2`. -/
theorem classical_bound_false :
    ¬ ∀ (KA KE KB : Fin 2 → M2) (A₁ A₂ B₁ B₂ : M2), IsChannel KA → IsChannel KE → IsEB KE →
      IsChannel KB → IsObs A₁ → IsObs A₂ → IsObs B₁ → IsObs B₂ →
      bell ((1/2 : ℂ) • (1 : M2)) KA KE KB A₁ A₂ B₁ B₂ ≤ 2 := by
  intro h
  have := h KA KE KB σz A₂ σz σz KA_channel KE_channel KE_EB KB_channel σz_obs A₂_obs σz_obs σz_obs
  rw [bell_value] at this
  have h3 : 3 < √10 := by
    rw [show (3:ℝ) = √9 by rw [show (9:ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end TemporalTsirelson

#print axioms TemporalTsirelson.temporal_tsirelson
#print axioms TemporalTsirelson.bell_value
#print axioms TemporalTsirelson.classical_bound_false
