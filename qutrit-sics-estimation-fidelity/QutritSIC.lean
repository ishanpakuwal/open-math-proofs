import Mathlib
set_option linter.all false

/-!
# Three-copy estimation fidelity distinguishes all inequivalent SICs in dimension 3

H. Zhu, "Quantum Measurements in the Light of Quantum State Estimation", arXiv:2111.02841,
Conjecture 1: two SICs in dimension 3 can achieve the same three-copy estimation fidelity iff they
are unitarily equivalent.
-/

open Matrix Real
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace QutritSIC

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

/-! ### Definitions -/

/-- `Q(A ⊗ B ⊗ C)`, equation (44) of the paper. -/
noncomputable def Q (A B C : M3) : M3 :=
  (A.trace * B.trace * C.trace + (A * B).trace * C.trace + (B * C).trace * A.trace
    + (C * A).trace * B.trace + (A * B * C).trace + (A * C * B).trace) • (1 : M3)
  + (B.trace * C.trace) • A + (C.trace * A.trace) • B + (A.trace * B.trace) • C
  + (B * C).trace • A + (C * A).trace • B + (A * B).trace • C
  + C.trace • (A * B + B * A) + B.trace • (A * C + C * A) + A.trace • (B * C + C * B)
  + (A * B * C + A * C * B + B * C * A + B * A * C + C * A * B + C * B * A)

/-- Three-copy estimation fidelity of `A ⊗ A ⊗ A`, equation (37) with `d = N = 3`;
the norm is the operator norm. -/
noncomputable def fidelity {ι : Type} [Fintype ι] (A : ι → M3) : ℝ :=
  ∑ i, ∑ j, ∑ k, ‖Q (A i) (A j) (A k)‖ / (3 * 4 * 5 * 6)

/-- A SIC in dimension 3: nine subnormalised rank-one projectors with equal overlaps. -/
def IsSIC (A : Fin 3 × Fin 3 → M3) : Prop :=
  (∀ i, (A i).PosSemidef ∧ (A i).trace = 1/3 ∧ (A i * A i).trace = 1/9) ∧
  ∀ i j, i ≠ j → (A i * A j).trace = 1/36

/-- Unitary equivalence, up to relabelling the outcomes. -/
def Equivalent (A B : Fin 3 × Fin 3 → M3) : Prop :=
  ∃ U ∈ unitaryGroup (Fin 3) ℂ, ∃ σ : Equiv.Perm (Fin 3 × Fin 3), ∀ i, B i = U * A (σ i) * Uᴴ

/-- `exp (2πi/3)` -/
noncomputable def w : ℂ := Complex.exp ((2 * π / 3 : ℝ) * Complex.I)

/-- Shift operator (98). -/
def X : M3 := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
/-- Phase operator (98). -/
noncomputable def Z : M3 := !![1, 0, 0; 0, w, 0; 0, 0, w ^ 2]

/-- The vector (99). -/
noncomputable def fid (φ : ℝ) : Fin 3 → ℂ :=
  ((1 / √2 : ℝ) : ℂ) • ![0, 1, -Complex.exp ((φ : ℝ) * Complex.I)]

/-- The SIC (100). -/
noncomputable def sic (φ : ℝ) (i : Fin 3 × Fin 3) : M3 :=
  (1/3 : ℂ) • ((X ^ (i.1 : ℕ) * Z ^ (i.2 : ℕ)) * vecMulVec (fid φ) (star (fid φ)) *
    (X ^ (i.1 : ℕ) * Z ^ (i.2 : ℕ))ᴴ)

/-! ### Elementary facts -/

lemma exp_conj (t : ℝ) : star (Complex.exp ((t:ℂ) * Complex.I)) = Complex.exp (-((t:ℂ) * Complex.I)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp

lemma exp_mul_star (t : ℝ) :
    Complex.exp ((t:ℂ) * Complex.I) * star (Complex.exp ((t:ℂ) * Complex.I)) = 1 := by
  rw [exp_conj, ← Complex.exp_add]; simp

lemma w3 : w ^ 3 = 1 := by
  rw [w, ← Complex.exp_nat_mul]
  have : ((3:ℕ):ℂ) * (((2 * π / 3 : ℝ):ℂ) * Complex.I) = 2 * π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma w_re : w = (-1/2 : ℝ) + (√3 / 2 : ℝ) * Complex.I := by
  have e : 2 * π / 3 = π - π / 3 := by ring
  rw [w, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, e, cos_pi_sub, sin_pi_sub,
    cos_pi_div_three, sin_pi_div_three]
  push_cast; ring

lemma w1 : w ^ 2 + w + 1 = 0 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← Complex.ofReal_pow, sq_sqrt (by norm_num)]; norm_num
  rw [w_re]; push_cast
  linear_combination (Complex.I ^ 2 / 4) * h3 + (3/4 : ℂ) * Complex.I_sq

lemma ws : star w = w ^ 2 := by
  have h : w * star w = 1 := exp_mul_star _
  linear_combination w ^ 2 * h - star w * w3

lemma ws' : (starRingEnd ℂ) w = w ^ 2 := ws

/-! ### Symmetries of `Q` -/

lemma Q_swap12 (A B C : M3) : Q A B C = Q B A C := by
  unfold Q
  rw [trace_mul_comm B A, trace_mul_comm C B, trace_mul_comm A C, trace_mul_cycle A C B,
    trace_mul_cycle A B C, trace_mul_cycle C A B]
  module

lemma Q_swap23 (A B C : M3) : Q A B C = Q A C B := by
  unfold Q
  rw [trace_mul_comm B A, trace_mul_comm C B, trace_mul_comm A C]
  module

lemma Q_smul (a : ℂ) (A B C : M3) : Q (a • A) (a • B) (a • C) = a ^ 3 • Q A B C := by
  unfold Q
  simp only [trace_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, smul_eq_mul,
    add_smul]
  module

lemma Q_conj {U : M3} (hU : U ∈ unitaryGroup (Fin 3) ℂ) (A B C : M3) :
    Q (U * A * Uᴴ) (U * B * Uᴴ) (U * C * Uᴴ) = U * Q A B C * Uᴴ := by
  have h1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have h2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  have m : ∀ S T : M3, (U * S * Uᴴ) * (U * T * Uᴴ) = U * (S * T) * Uᴴ := fun S T => by
    calc _ = U * S * (Uᴴ * U) * T * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  have t : ∀ S : M3, (U * S * Uᴴ).trace = S.trace := fun S => by
    rw [trace_mul_cycle, h1, Matrix.one_mul]
  unfold Q
  simp only [m, t, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h2]

lemma norm_conj {U : M3} (hU : U ∈ unitaryGroup (Fin 3) ℂ) (A : M3) : ‖U * A * Uᴴ‖ = ‖A‖ := by
  have := CStarRing.norm_mul_coe_unitary (U * A) (star (⟨U, hU⟩ : unitary M3))
  have h2 := CStarRing.norm_coe_unitary_mul (⟨U, hU⟩ : unitary M3) A
  simp only [Unitary.coe_star] at this
  rw [← star_eq_conjTranspose, this, h2]

/-! ### The projectors with the phases made explicit -/

/-- Projector onto the vector with entry `1` in place `j+1` and `r` in place `j+2`. -/
noncomputable def p (j : Fin 3) (r : ℂ) : M3 :=
  match j with
  | 0 => (1/2 : ℂ) • !![0, 0, 0; 0, 1, star r; 0, r, 1]
  | 1 => (1/2 : ℂ) • !![1, 0, r; 0, 0, 0; star r, 0, 1]
  | 2 => (1/2 : ℂ) • !![1, star r, 0; r, 1, 0; 0, 0, 0]

/-- The phase of the element `(j, k)`. -/
noncomputable def ph (φ : ℝ) (k : Fin 3) : ℂ := -(Complex.exp ((φ:ℂ) * Complex.I) * w ^ (k : ℕ))

lemma ph_unit (φ : ℝ) (k : Fin 3) : ph φ k * star (ph φ k) = 1 := by
  have h := exp_mul_star φ
  have h' : w * star w = 1 := exp_mul_star _
  have : (w * star w) ^ (k:ℕ) = 1 := by rw [h']; simp
  rw [mul_pow] at this
  simp only [ph, star_neg, star_mul', star_pow]
  linear_combination (w ^ (k:ℕ) * star w ^ (k:ℕ)) * h + this

lemma X_p (j : Fin 3) (r : ℂ) : X * p j r * Xᴴ = p (j + 1) r := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [X, p, Matrix.mul_apply, Fin.sum_univ_three]

lemma Z_p (r : ℂ) : Z * p 0 r * Zᴴ = p 0 (r * w) := by
  have h1 := w1
  have h3 := w3
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Z, p, Matrix.mul_apply, Fin.sum_univ_three, ws'] <;> grind

lemma X_pow_p (j : ℕ) (hj : j < 3) (r : ℂ) : X ^ j * p 0 r * (X ^ j)ᴴ = p ⟨j, hj⟩ r := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', conjTranspose_mul]
    calc _ = X * (X ^ n * p 0 r * (X ^ n)ᴴ) * Xᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [ih (by omega), X_p]; congr 1
        ext; simp [Fin.val_add]; omega

lemma Z_pow_p (k : ℕ) (r : ℂ) : Z ^ k * p 0 r * (Z ^ k)ᴴ = p 0 (r * w ^ k) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', conjTranspose_mul]
    calc _ = Z * (Z ^ n * p 0 r * (Z ^ n)ᴴ) * Zᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ih, Z_p]; congr 1; ring

lemma sic_eq (φ : ℝ) (i : Fin 3 × Fin 3) : sic φ i = (1/3 : ℂ) • p i.1 (ph φ i.2) := by
  obtain ⟨j, k⟩ := i
  have h := exp_mul_star φ
  have h2 : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1/2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, mul_self_sqrt (by norm_num)]; norm_num
  unfold sic ph fid
  congr 1
  generalize Complex.exp ((φ:ℂ) * Complex.I) = e at h ⊢
  have key : vecMulVec (((1 / √2 : ℝ) : ℂ) • ![0, 1, -e]) (star (((1 / √2 : ℝ) : ℂ) • ![0, 1, -e]))
      = p 0 (-e) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [vecMulVec_apply, p] <;> simp at h h2 <;> grind
  rw [key, conjTranspose_mul]
  calc _ = X ^ (j:ℕ) * (Z ^ (k:ℕ) * p 0 (-e) * (Z ^ (k:ℕ))ᴴ) * (X ^ (j:ℕ))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [Z_pow_p, X_pow_p _ j.2]; congr 1; ring

/-- Changing the phases by a diagonal unitary. -/
lemma p_diag {d : Fin 3 → ℂ} (hd : ∀ i, d i * star (d i) = 1) (j : Fin 3) {r s : ℂ}
    (h : r = d (j + 2) * star (d (j + 1)) * s) :
    p j r = diagonal d * p j s * (diagonal d)ᴴ := by
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  subst h
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [p, diagonal_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply] <;>
    simp at h0 h1 h2 <;> grind

lemma diag_mem {d : Fin 3 → ℂ} (hd : ∀ i, d i * star (d i) = 1) :
    diagonal d ∈ unitaryGroup (Fin 3) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1; ext i; exact hd i

/-- Triples that use at most two of the three blocks do not see `φ`. -/
lemma norm_two_blocks (φ : ℝ) {m j₁ j₂ j₃ : Fin 3} (h1 : j₁ ≠ m) (h2 : j₂ ≠ m) (h3 : j₃ ≠ m)
    (k₁ k₂ k₃ : Fin 3) :
    ‖Q (p j₁ (ph φ k₁)) (p j₂ (ph φ k₂)) (p j₃ (ph φ k₃))‖
      = ‖Q (p j₁ (ph 0 k₁)) (p j₂ (ph 0 k₂)) (p j₃ (ph 0 k₃))‖ := by
  set e := Complex.exp ((φ:ℂ) * Complex.I) with he
  have hee : e * star e = 1 := exp_mul_star φ
  have key : ∃ d : Fin 3 → ℂ, (∀ i, d i * star (d i) = 1) ∧
      ∀ j, j ≠ m → e = d (j + 2) * star (d (j + 1)) := by
    fin_cases m
    · refine ⟨![e, e ^ 2, 1], ?_, ?_⟩
      · intro i; fin_cases i <;> simp at hee ⊢ <;> grind
      · intro j hj; fin_cases j <;> simp at hj hee ⊢ <;> grind
    · refine ⟨![1, e, e ^ 2], ?_, ?_⟩
      · intro i; fin_cases i <;> simp at hee ⊢ <;> grind
      · intro j hj; fin_cases j <;> simp at hj hee ⊢ <;> grind
    · refine ⟨![e ^ 2, 1, e], ?_, ?_⟩
      · intro i; fin_cases i <;> simp at hee ⊢ <;> grind
      · intro j hj; fin_cases j <;> simp at hj hee ⊢ <;> grind
  obtain ⟨d, hd, hj⟩ := key
  have hp : ∀ j k, j ≠ m → p j (ph φ k) = diagonal d * p j (ph 0 k) * (diagonal d)ᴴ := by
    intro j k hjm
    refine p_diag hd j ?_
    rw [← hj j hjm]; simp [ph, ← he]
  rw [hp _ _ h1, hp _ _ h2, hp _ _ h3, Q_conj (diag_mem hd), norm_conj (diag_mem hd)]

/-! ### The norm for one element from each block -/

/-- Eigenvalue as a function of the cosine. -/
noncomputable def ev (h : ℝ) : ℝ := 5/2 + h + 2 * h ^ 2 + 2 * h ^ 3

lemma ev_mono {x y : ℝ} (h : x ≤ y) : ev x ≤ ev y := by
  have e : ev y - ev x = (y - x) * (1 + 2 * (x + y) + 2 * (x ^ 2 + x * y + y ^ 2)) := by
    unfold ev; ring
  have h2 : 0 ≤ (y - x) * (1 + 2 * (x + y) + 2 * (x ^ 2 + x * y + y ^ 2)) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith [sq_nonneg (x + y + 1), sq_nonneg (x - y), sq_nonneg (x + y + 2/3)]
  linarith

lemma ev_pos {x : ℝ} (h : -1 ≤ x) : 0 < ev x := by
  have := ev_mono h
  have e : ev (-1) = 3/2 := by unfold ev; norm_num
  linarith

lemma F0_star : (!![1, 1, 1; 1, w, w ^ 2; 1, w ^ 2, w] : M3)ᴴ = !![1, 1, 1; 1, w ^ 2, w; 1, w, w ^ 2] := by
  have h3 := w3
  ext a b
  fin_cases a <;> fin_cases b <;> simp [ws'] <;> grind

/-- The Fourier matrix. -/
noncomputable def F : M3 := ((1 / √3 : ℝ) : ℂ) • !![1, 1, 1; 1, w, w ^ 2; 1, w ^ 2, w]

lemma F_mem : F ∈ unitaryGroup (Fin 3) ℂ := by
  have h2 : ((1 / √3 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) = 1/3 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, mul_self_sqrt (by norm_num)]; norm_num
  have h1 := w1
  have h3 := w3
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, F, conjTranspose_smul, smul_mul_smul_comm, F0_star]
  have : ((1 / √3 : ℝ) : ℂ) * star ((1 / √3 : ℝ) : ℂ) = 1/3 := by
    rw [Complex.star_def, Complex.conj_ofReal, h2]
  rw [this]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, ws'] <;> grind

set_option maxHeartbeats 1000000 in
lemma Q_common (t : ℝ) :
    Q (p 0 (Complex.exp ((t:ℂ) * Complex.I))) (p 1 (Complex.exp ((t:ℂ) * Complex.I)))
      (p 2 (Complex.exp ((t:ℂ) * Complex.I)))
    = F * diagonal (fun k => ((![ev (cos t), ev (cos (t - 2 * π / 3)), ev (cos (t + 2 * π / 3))] k : ℝ) : ℂ))
      * Fᴴ := by
  have h2 : ((1 / √3 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) = 1/3 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, mul_self_sqrt (by norm_num)]; norm_num
  have h1 := w1
  have h3 := w3
  have hr := exp_mul_star t
  have c : ∀ x : ℝ, ((cos x : ℝ) : ℂ) = (Complex.exp ((x:ℂ) * Complex.I)
      + star (Complex.exp ((x:ℂ) * Complex.I))) / 2 := by
    intro x; rw [exp_conj, Complex.ofReal_cos, Complex.cos]; ring_nf
  have c0 := c t
  have cp : ((cos (t + 2 * π / 3) : ℝ) : ℂ) = (Complex.exp ((t:ℂ) * Complex.I) * w
      + star (Complex.exp ((t:ℂ) * Complex.I)) * w ^ 2) / 2 := by
    have e : Complex.exp (((t + 2 * π / 3 : ℝ):ℂ) * Complex.I) = Complex.exp ((t:ℂ) * Complex.I) * w := by
      rw [w, ← Complex.exp_add]; push_cast; ring_nf
    rw [c, e, star_mul', ws]
  have cm : ((cos (t - 2 * π / 3) : ℝ) : ℂ) = (Complex.exp ((t:ℂ) * Complex.I) * w ^ 2
      + star (Complex.exp ((t:ℂ) * Complex.I)) * w) / 2 := by
    have e : Complex.exp (((t - 2 * π / 3 : ℝ):ℂ) * Complex.I) = Complex.exp ((t:ℂ) * Complex.I) * w ^ 2 := by
      rw [← ws, w, exp_conj, ← Complex.exp_add]; push_cast; ring_nf
    have ws2 : star (w ^ 2) = w := by rw [star_pow, ws]; linear_combination w * h3
    rw [c, e, star_mul', ws2]
  have hF : ∀ D : M3, F * D * Fᴴ = (1/3 : ℂ) • (!![1, 1, 1; 1, w, w ^ 2; 1, w ^ 2, w] * D *
      (!![1, 1, 1; 1, w, w ^ 2; 1, w ^ 2, w] : M3)ᴴ) := by
    intro D
    rw [F, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2]
  rw [hF, F0_star]
  have v0 : ((ev (cos t) : ℝ) : ℂ) = 5/2 + ((cos t : ℝ) : ℂ) + 2 * ((cos t : ℝ) : ℂ) ^ 2
      + 2 * ((cos t : ℝ) : ℂ) ^ 3 := by unfold ev; push_cast; ring
  have v1 : ((ev (cos (t - 2 * π / 3)) : ℝ) : ℂ) = 5/2 + ((cos (t - 2 * π / 3) : ℝ) : ℂ)
      + 2 * ((cos (t - 2 * π / 3) : ℝ) : ℂ) ^ 2 + 2 * ((cos (t - 2 * π / 3) : ℝ) : ℂ) ^ 3 := by
    unfold ev; push_cast; ring
  have v2 : ((ev (cos (t + 2 * π / 3)) : ℝ) : ℂ) = 5/2 + ((cos (t + 2 * π / 3) : ℝ) : ℂ)
      + 2 * ((cos (t + 2 * π / 3) : ℝ) : ℂ) ^ 2 + 2 * ((cos (t + 2 * π / 3) : ℝ) : ℂ) ^ 3 := by
    unfold ev; push_cast; ring
  rw [c0] at v0; rw [cm] at v1; rw [cp] at v2
  generalize ev (cos t) = l0 at v0 ⊢
  generalize ev (cos (t - 2 * π / 3)) = l1 at v1 ⊢
  generalize ev (cos (t + 2 * π / 3)) = l2 at v2 ⊢
  generalize Complex.exp ((t:ℂ) * Complex.I) = r at hr v0 v1 v2 ⊢
  simp only [Complex.star_def] at hr v0 v1 v2
  clear c c0 cp cm hF h2
  have hd : diagonal (fun k => ((![l0, l1, l2] k : ℝ) : ℂ)) = !![(l0:ℂ), 0, 0; 0, l1, 0; 0, 0, l2] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [hd]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Q, p, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, ws', diagonal_apply, v0, v1, v2] <;> grind

lemma norm_common {t : ℝ} (ht : |t| ≤ π / 3) :
    ‖Q (p 0 (Complex.exp ((t:ℂ) * Complex.I))) (p 1 (Complex.exp ((t:ℂ) * Complex.I)))
      (p 2 (Complex.exp ((t:ℂ) * Complex.I)))‖ = ev (cos t) := by
  have hc : 1/2 ≤ cos t := by
    rw [← cos_pi_div_three, ← cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ht
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs : |√3 / 2 * sin t| ≤ 3 / 4 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    have := sin_sq_add_cos_sq t
    nlinarith
  have e1 : cos (t + 2 * π / 3) = -1/2 * cos t - √3 / 2 * sin t := by
    have : t + 2 * π / 3 = t + (π - π / 3) := by ring
    rw [this, cos_add, cos_pi_sub, sin_pi_sub, cos_pi_div_three, sin_pi_div_three]; ring
  have e2 : cos (t - 2 * π / 3) = -1/2 * cos t + √3 / 2 * sin t := by
    have : t - 2 * π / 3 = t - (π - π / 3) := by ring
    rw [this, cos_sub, cos_pi_sub, sin_pi_sub, cos_pi_div_three, sin_pi_div_three]; ring
  have hs' := abs_le.1 hs
  have c1 : cos (t + 2 * π / 3) ≤ cos t := by rw [e1]; linarith
  have c2 : cos (t - 2 * π / 3) ≤ cos t := by rw [e2]; linarith
  rw [Q_common, norm_conj F_mem, l2_opNorm_diagonal]
  have p0 := ev_pos (neg_one_le_cos t)
  have p1 := ev_pos (neg_one_le_cos (t + 2 * π / 3))
  have p2 := ev_pos (neg_one_le_cos (t - 2 * π / 3))
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg p0.le]
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs]
    fin_cases i
    · simpa using (abs_of_pos p0).le
    · simpa using (abs_of_pos p2).le.trans (ev_mono c2)
    · simpa using (abs_of_pos p1).le.trans (ev_mono c1)
  · have := norm_le_pi_norm (fun k => ((![ev (cos t), ev (cos (t - 2 * π / 3)),
      ev (cos (t + 2 * π / 3))] k : ℝ) : ℂ)) 0
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    simpa [abs_of_pos p0] using this

/-- One element from each block: only the product of the three phases matters. -/
lemma norm_three_blocks {t : ℝ} (ht : |t| ≤ π / 3) {a b c : ℂ} (hb : b * star b = 1)
    (hc : c * star c = 1) (h : a * b * c = Complex.exp ((t:ℂ) * Complex.I) ^ 3) :
    ‖Q (p 0 a) (p 1 b) (p 2 c)‖ = ev (cos t) := by
  rw [← norm_common ht]
  have hr := exp_mul_star t
  set r := Complex.exp ((t:ℂ) * Complex.I)
  have hd : ∀ i, (![1, c * star r, r * star b] : Fin 3 → ℂ) i
      * star ((![1, c * star r, r * star b] : Fin 3 → ℂ) i) = 1 := by
    intro i; fin_cases i <;> simp at hb hc hr ⊢ <;> grind
  have ha : a = r ^ 3 * star b * star c := by
    linear_combination (star b * star c) * h - a * (b * star b) * hc - a * hb
  rw [p_diag hd 0 (r := a) (s := r) (by rw [ha]; simp at hb hc hr ⊢; grind),
    p_diag hd 1 (r := b) (s := r) (by simp at hb hc hr ⊢; grind),
    p_diag hd 2 (r := c) (s := r) (by simp at hb hc hr ⊢; grind),
    Q_conj (diag_mem hd), norm_conj (diag_mem hd)]

/-- The three angles that occur. -/
noncomputable def ang (φ : ℝ) : Fin 3 → ℝ := ![φ - π / 3, φ - π / 9, φ + π / 9]

lemma ang_cube (φ : ℝ) (k₁ k₂ k₃ : Fin 3) :
    ph φ k₁ * ph φ k₂ * ph φ k₃ = Complex.exp ((ang φ (k₁ + k₂ + k₃) : ℂ) * Complex.I) ^ 3 := by
  have h3 := w3
  have hpi := Complex.exp_pi_mul_I
  have h0 : Complex.exp (((φ - π / 3 : ℝ):ℂ) * Complex.I) ^ 3 = -Complex.exp ((φ:ℂ) * Complex.I) ^ 3 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have : ((3:ℕ):ℂ) * (((φ - π / 3 : ℝ):ℂ) * Complex.I) = ((3:ℕ):ℂ) * ((φ:ℂ) * Complex.I) - π * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_sub, hpi]; ring
  have h1 : Complex.exp (((φ - π / 9 : ℝ):ℂ) * Complex.I) ^ 3
      = -Complex.exp ((φ:ℂ) * Complex.I) ^ 3 * w := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, w]
    have : ((3:ℕ):ℂ) * (((φ - π / 9 : ℝ):ℂ) * Complex.I) = ((3:ℕ):ℂ) * ((φ:ℂ) * Complex.I)
        + ((2 * π / 3 : ℝ):ℂ) * Complex.I - π * Complex.I := by push_cast; ring
    rw [this, Complex.exp_sub, Complex.exp_add, hpi]; ring
  have h2 : Complex.exp (((φ + π / 9 : ℝ):ℂ) * Complex.I) ^ 3
      = -Complex.exp ((φ:ℂ) * Complex.I) ^ 3 * w ^ 2 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, w, ← Complex.exp_nat_mul]
    have : ((3:ℕ):ℂ) * (((φ + π / 9 : ℝ):ℂ) * Complex.I) = ((3:ℕ):ℂ) * ((φ:ℂ) * Complex.I)
        + ((2:ℕ):ℂ) * (((2 * π / 3 : ℝ):ℂ) * Complex.I) - π * Complex.I := by push_cast; ring
    rw [this, Complex.exp_sub, Complex.exp_add, hpi]; ring
  have a0 : ang φ 0 = φ - π / 3 := rfl
  have a1 : ang φ 1 = φ - π / 9 := rfl
  have a2 : ang φ 2 = φ + π / 9 := rfl
  have key : ∀ m : Fin 3, Complex.exp ((ang φ m : ℂ) * Complex.I) ^ 3
      = -Complex.exp ((φ:ℂ) * Complex.I) ^ 3 * w ^ (m:ℕ) := by
    intro m; fin_cases m
    · simpa [a0] using h0
    · simpa [a1] using h1
    · simpa [a2] using h2
  rw [key]
  have hw : w ^ ((k₁ + k₂ + k₃ : Fin 3) : ℕ) = w ^ (k₁:ℕ) * w ^ (k₂:ℕ) * w ^ (k₃:ℕ) := by
    rw [← pow_add, ← pow_add]
    simp only [Fin.val_add]
    conv_rhs => rw [← Nat.mod_add_div ((k₁:ℕ) + k₂ + k₃) 3, pow_add, pow_mul, h3, one_pow, mul_one]
    congr 1; omega
  rw [hw]; unfold ph; ring

lemma ang_abs {φ : ℝ} (h : φ ∈ Set.Icc 0 (π / 9)) (m : Fin 3) : |ang φ m| ≤ π / 3 := by
  have := pi_pos
  obtain ⟨h1, h2⟩ := h
  rw [abs_le]
  fin_cases m <;> simp [ang] <;> constructor <;> linarith

/-- All six orders of the blocks. -/
lemma norm_distinct {φ : ℝ} (h : φ ∈ Set.Icc 0 (π / 9)) {j₁ j₂ j₃ : Fin 3} (h12 : j₁ ≠ j₂)
    (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) (k₁ k₂ k₃ : Fin 3) :
    ‖Q (p j₁ (ph φ k₁)) (p j₂ (ph φ k₂)) (p j₃ (ph φ k₃))‖ = ev (cos (ang φ (k₁ + k₂ + k₃))) := by
  have key : ∀ a b c : Fin 3, ‖Q (p 0 (ph φ a)) (p 1 (ph φ b)) (p 2 (ph φ c))‖
      = ev (cos (ang φ (a + b + c))) := fun a b c =>
    norm_three_blocks (ang_abs h _) (ph_unit _ _) (ph_unit _ _) (ang_cube _ _ _ _)
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> simp at h12 h13 h23 ⊢
  · exact key _ _ _
  · rw [Q_swap23, key]; congr 3; abel
  · rw [Q_swap12, key]; congr 3; abel
  · rw [Q_swap23, Q_swap12, key]; congr 3; abel
  · rw [Q_swap12, Q_swap23, key]; congr 3; abel
  · rw [Q_swap12, Q_swap23, Q_swap12, key]; congr 3; abel

/-! ### The sum over all outcomes -/

abbrev I := Fin 3 × Fin 3

abbrev Dist (x : I × I × I) : Prop := x.1.1 ≠ x.2.1.1 ∧ x.1.1 ≠ x.2.2.1 ∧ x.2.1.1 ≠ x.2.2.1

lemma count (m : Fin 3) : (Finset.univ.filter fun x : I × I × I =>
    Dist x ∧ x.1.2 + x.2.1.2 + x.2.2.2 = m).card = 54 := by
  revert m; decide +kernel

lemma sum_dist (T : Fin 3 → ℝ) : (∑ x : I × I × I,
    if Dist x then T (x.1.2 + x.2.1.2 + x.2.2.2) else 0) = 54 * ∑ m, T m := by
  have : ∀ x : I × I × I, (if Dist x then T (x.1.2 + x.2.1.2 + x.2.2.2) else 0)
      = ∑ m, if Dist x ∧ x.1.2 + x.2.1.2 + x.2.2.2 = m then T m else 0 := by
    intro x
    by_cases h : Dist x
    · rw [if_pos h, Finset.sum_eq_single (x.1.2 + x.2.1.2 + x.2.2.2)]
      · rw [if_pos ⟨h, rfl⟩]
      · intro m _ hm; rw [if_neg fun q => hm q.2.symm]
      · intro q; exact absurd (Finset.mem_univ _) q
    · rw [if_neg h]; symm
      exact Finset.sum_eq_zero fun m _ => if_neg fun q => h q.1
  simp_rw [this]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, count]; simp

/-- The part of the fidelity that depends on `φ`. -/
noncomputable def G (φ : ℝ) : ℝ := ∑ m, ev (cos (ang φ m))

/-- The contribution of one triple of outcomes, without the factor `1/27`. -/
noncomputable def nm (φ : ℝ) (x : I × I × I) : ℝ :=
  ‖Q (p x.1.1 (ph φ x.1.2)) (p x.2.1.1 (ph φ x.2.1.2)) (p x.2.2.1 (ph φ x.2.2.2))‖

/-- The part that does not depend on `φ`. -/
noncomputable def C₀ : ℝ := ∑ x : I × I × I, if Dist x then 0 else nm 0 x

/-- Closed form of the fidelity. -/
theorem fidelity_sic {φ : ℝ} (h : φ ∈ Set.Icc 0 (π / 9)) :
    fidelity (sic φ) = (C₀ + 54 * G φ) / 9720 := by
  have e1 : fidelity (sic φ) = (∑ x : I × I × I, nm φ x) / 9720 := by
    unfold fidelity
    rw [Fintype.sum_prod_type (f := nm φ), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type (f := fun y => nm φ (a, y)), Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sic_eq, sic_eq, sic_eq, Q_smul, norm_smul]
    have : ‖(1/3 : ℂ) ^ 3‖ = 1/27 := by norm_num
    rw [this]; unfold nm; ring
  have e2 : ∀ x : I × I × I, nm φ x = (if Dist x then 0 else nm 0 x)
      + (if Dist x then ev (cos (ang φ (x.1.2 + x.2.1.2 + x.2.2.2))) else 0) := by
    intro x
    by_cases hx : Dist x
    · rw [if_pos hx, if_pos hx, zero_add]
      exact norm_distinct h hx.1 hx.2.1 hx.2.2 _ _ _
    · rw [if_neg hx, if_neg hx, add_zero]
      have : ∃ m, x.1.1 ≠ m ∧ x.2.1.1 ≠ m ∧ x.2.2.1 ≠ m := by
        have : ∀ a b c : Fin 3, ¬(a ≠ b ∧ a ≠ c ∧ b ≠ c) → ∃ m, a ≠ m ∧ b ≠ m ∧ c ≠ m := by decide
        exact this _ _ _ hx
      obtain ⟨m, a, b, c⟩ := this
      exact norm_two_blocks φ a b c _ _ _
  have e3 : ∑ x : I × I × I, nm φ x = C₀ + 54 * G φ :=
    (Finset.sum_congr rfl fun x _ => e2 x).trans (Finset.sum_add_distrib.trans
      (congrArg (C₀ + ·) (sum_dist fun m => ev (cos (ang φ m)))))
  rw [e1, e3]

/-! ### Monotonicity -/

lemma ev_cos (t : ℝ) : ev (cos t) = 7/2 + 5/2 * cos t + cos (2 * t) + 1/2 * cos (3 * t) := by
  rw [cos_two_mul, cos_three_mul]; unfold ev; ring

lemma G_eq (φ : ℝ) : G φ = 21/2 + 5/2 * (cos (φ - π/3) + 2 * cos (π/9) * cos φ)
    + (cos (2 * φ - 2 * π/3) + 2 * cos (2 * π/9) * cos (2 * φ)) := by
  have e : G φ = ev (cos (φ - π/3)) + ev (cos (φ - π/9)) + ev (cos (φ + π/9)) := by
    unfold G ang; rw [Fin.sum_univ_three]; rfl
  rw [e, ev_cos, ev_cos, ev_cos]
  have a1 : cos (φ - π/9) + cos (φ + π/9) = 2 * cos (π/9) * cos φ := by rw [cos_sub, cos_add]; ring
  have a2 : cos (2 * (φ - π/9)) + cos (2 * (φ + π/9)) = 2 * cos (2 * π/9) * cos (2 * φ) := by
    have x1 : 2 * (φ - π/9) = 2 * φ - 2 * π/9 := by ring
    have x2 : 2 * (φ + π/9) = 2 * φ + 2 * π/9 := by ring
    rw [x1, x2, cos_sub, cos_add]; ring
  have a3 : cos (3 * (φ - π/9)) + cos (3 * (φ + π/9)) = cos (3 * φ) := by
    have x1 : 3 * (φ - π/9) = 3 * φ - π/3 := by ring
    have x2 : 3 * (φ + π/9) = 3 * φ + π/3 := by ring
    rw [x1, x2, cos_sub, cos_add, cos_pi_div_three]; ring
  have a4 : cos (3 * (φ - π/3)) = -cos (3 * φ) := by
    have x1 : 3 * (φ - π/3) = 3 * φ - π := by ring
    rw [x1, cos_sub_pi]
  have a5 : 2 * (φ - π/3) = 2 * φ - 2 * π/3 := by ring
  rw [a4, a5]
  linear_combination 5/2 * a1 + a2 + 1/2 * a3

/-- `cos (x - 3a) + 2 cos a cos x` is increasing in `x` up to `x = a`. -/
lemma aux {a x y : ℝ} (ha : 0 < a) (ha2 : a ≤ 2 * π / 9) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ a) :
    cos (x - 3 * a) + 2 * cos a * cos x < cos (y - 3 * a) + 2 * cos a * cos y := by
  have hpi := pi_pos
  -- with `m = (x+y)/2`, `h = (y-x)/2` the difference is `2 sin h (sin (3a - m) - 2 cos a sin m)`
  have e : (cos (y - 3 * a) + 2 * cos a * cos y) - (cos (x - 3 * a) + 2 * cos a * cos x)
      = 2 * sin ((y - x) / 2) * (sin (3 * a - (x + y) / 2) - 2 * cos a * sin ((x + y) / 2)) := by
    have h1 := cos_sub_cos (y - 3 * a) (x - 3 * a)
    have h2 := cos_sub_cos y x
    have u1 : (y - 3 * a + (x - 3 * a)) / 2 = -(3 * a - (x + y) / 2) := by ring
    have u2 : (y - 3 * a - (x - 3 * a)) / 2 = (y - x) / 2 := by ring
    have u3 : (y + x) / 2 = (x + y) / 2 := by ring
    rw [u1, u2, sin_neg] at h1; rw [u3] at h2
    linear_combination h1 + 2 * cos a * h2
  set m := (x + y) / 2 with hm
  have m0 : 0 < m := by rw [hm]; linarith
  have m1 : m < a := by rw [hm]; linarith
  -- `sin (3a - m) - 2 cos a sin m = sin (3a - m) - sin (a + m) + sin (a - m)`
  have k : sin (3 * a - m) - 2 * cos a * sin m
      = 2 * sin (a - m) * cos (2 * a) + sin (a - m) := by
    have h1 := sin_sub_sin (3 * a - m) (a + m)
    have u1 : (3 * a - m - (a + m)) / 2 = a - m := by ring
    have u2 : (3 * a - m + (a + m)) / 2 = 2 * a := by ring
    rw [u1, u2, sin_add] at h1
    rw [sin_sub a m] at h1 ⊢
    linear_combination h1
  have p1 : 0 < sin ((y - x) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p2 : 0 < sin (a - m) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p3 : -1/2 < cos (2 * a) := by
    have : cos (π - π/3) = -1/2 := by rw [cos_pi_sub, cos_pi_div_three]; ring
    rw [← this]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have : 0 < 2 * sin ((y - x) / 2) * (sin (3 * a - m) - 2 * cos a * sin m) := by
    rw [k]
    have : 0 < 2 * sin (a - m) * cos (2 * a) + sin (a - m) := by nlinarith
    positivity
  linarith

/-- The fidelity is strictly increasing on the interval that parametrises all SICs. -/
theorem fidelity_strictMono : StrictMonoOn (fun φ => fidelity (sic φ)) (Set.Icc 0 (π / 9)) := by
  intro x hx y hy hxy
  have hpi := pi_pos
  simp only
  rw [fidelity_sic hx, fidelity_sic hy, G_eq, G_eq]
  have h1 := aux (a := π / 9) (by linarith) (by linarith) hx.1 hxy hy.2
  have h2 := aux (a := 2 * π / 9) (x := 2 * x) (y := 2 * y) (by linarith) le_rfl
    (by linarith [hx.1]) (by linarith) (by linarith [hy.2])
  have u1 : 3 * (π / 9) = π / 3 := by ring
  have u2 : 3 * (2 * π / 9) = 2 * π / 3 := by ring
  rw [u1] at h1; rw [u2] at h2
  generalize C₀ = K
  linarith

/-! ### The conjecture -/

lemma fidelity_equiv {A B : I → M3} (h : Equivalent A B) : fidelity A = fidelity B := by
  obtain ⟨U, hU, σ, hB⟩ := h
  unfold fidelity
  simp_rw [hB, Q_conj hU, norm_conj hU]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp σ]

lemma Equivalent.symm {A B : I → M3} (h : Equivalent A B) : Equivalent B A := by
  obtain ⟨U, hU, σ, hB⟩ := h
  have h1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  refine ⟨Uᴴ, ?_, σ.symm, fun i => ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]; exact h1
  · rw [hB, conjTranspose_conjTranspose, Equiv.apply_symm_apply]
    calc _ = (Uᴴ * U) * A i * (Uᴴ * U) := by rw [h1]; simp
      _ = _ := by simp only [Matrix.mul_assoc]

lemma Equivalent.trans {A B C : I → M3} (h : Equivalent A B) (h' : Equivalent B C) :
    Equivalent A C := by
  obtain ⟨U, hU, σ, hB⟩ := h
  obtain ⟨V, hV, τ, hC⟩ := h'
  refine ⟨V * U, mul_mem hV hU, τ.trans σ, fun i => ?_⟩
  rw [hC, hB, conjTranspose_mul]; simp only [Matrix.mul_assoc, Equiv.trans_apply]

/-- Different parameters give inequivalent SICs. -/
theorem sic_inequivalent {x y : ℝ} (hx : x ∈ Set.Icc 0 (π / 9)) (hy : y ∈ Set.Icc 0 (π / 9)) :
    Equivalent (sic x) (sic y) ↔ x = y := by
  constructor
  · intro h; exact fidelity_strictMono.injOn hx hy (fidelity_equiv h)
  · rintro rfl; exact ⟨1, one_mem _, 1, fun i => by simp⟩

lemma Equivalent.refl (A : I → M3) : Equivalent A A := ⟨1, one_mem _, 1, fun i => by simp⟩

/-- Shifting the parameter by `2π/9` gives an equivalent SIC. -/
lemma sic_shift (φ : ℝ) : Equivalent (sic φ) (sic (φ + 2 * π / 9)) := by
  have hz := exp_mul_star (2 * π / 9)
  have hzw : Complex.exp (((2 * π / 9 : ℝ):ℂ) * Complex.I) ^ 3 = w := by
    rw [w, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hph : ∀ k, ph (φ + 2 * π / 9) k = Complex.exp (((2 * π / 9 : ℝ):ℂ) * Complex.I) * ph φ k := by
    intro k
    have : Complex.exp (((φ + 2 * π / 9 : ℝ):ℂ) * Complex.I)
        = Complex.exp (((2 * π / 9 : ℝ):ℂ) * Complex.I) * Complex.exp ((φ:ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    unfold ph; rw [this]; ring
  generalize Complex.exp (((2 * π / 9 : ℝ):ℂ) * Complex.I) = z at hz hzw hph
  have hd : ∀ i, (![z, z ^ 2, 1] : Fin 3 → ℂ) i * star ((![z, z ^ 2, 1] : Fin 3 → ℂ) i) = 1 := by
    intro i; fin_cases i <;> simp at hz ⊢ <;> grind
  have hs : ∀ k : Fin 3, ph φ (k + 1) = w * ph φ k := by
    have h3 := w3
    intro k; fin_cases k <;> simp [ph] <;> grind
  let σ : Equiv.Perm I := ⟨fun x => (x.1, if x.1 = 0 then x.2 + 1 else x.2),
    fun x => (x.1, if x.1 = 0 then x.2 + 2 else x.2), by decide, by decide⟩
  refine ⟨diagonal ![z, z ^ 2, 1], diag_mem hd, σ, fun i => ?_⟩
  obtain ⟨j, k⟩ := i
  rw [sic_eq, sic_eq, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  refine p_diag hd j ?_
  rw [hph]
  fin_cases j
  · simp [σ, hs]; simp at hz; grind
  · simp [σ]
  · simp [σ]; simp at hz; grind

/-- Changing the sign of the parameter gives an equivalent SIC. -/
lemma sic_neg (φ : ℝ) : Equivalent (sic φ) (sic (-φ)) := by
  have hph : ∀ k : Fin 3, ph (-φ) k = star (ph φ (-k)) := by
    have h3 := w3
    intro k
    unfold ph
    rw [star_neg, star_mul', exp_conj, star_pow, ws]
    have : Complex.exp (((-φ : ℝ):ℂ) * Complex.I) = Complex.exp (-((φ:ℂ) * Complex.I)) := by
      congr 1; push_cast; ring
    rw [this]
    have n1 : (-1 : Fin 3) = 2 := rfl
    have n2 : (-2 : Fin 3) = 1 := rfl
    fin_cases k <;> simp [n1, n2] <;> grind
  let S : M3 := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  have hS : S ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext a b; fin_cases a <;> fin_cases b <;> simp [S, Matrix.mul_apply, Fin.sum_univ_three]
  let σ : Equiv.Perm I := ⟨fun x => (-x.1, -x.2), fun x => (-x.1, -x.2), by decide, by decide⟩
  refine ⟨S, hS, σ, fun i => ?_⟩
  obtain ⟨j, k⟩ := i
  rw [sic_eq, sic_eq, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [hph, σ, Equiv.coe_fn_mk]
  generalize ph φ (-k) = r
  have n1 : (-1 : Fin 3) = 2 := rfl
  have n2 : (-2 : Fin 3) = 1 := rfl
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [n1, n2, S, p, Matrix.mul_apply, Fin.sum_univ_three]

lemma sic_shift_int (φ : ℝ) (n : ℤ) : Equivalent (sic φ) (sic (φ + n * (2 * π / 9))) := by
  induction n using Int.induction_on with
  | zero => simpa using Equivalent.refl _
  | succ n ih =>
    refine ih.trans ?_
    have := sic_shift (φ + (n:ℤ) * (2 * π / 9))
    convert this using 2; push_cast; ring
  | pred n ih =>
    refine ih.trans (Equivalent.symm ?_)
    have := sic_shift (φ + ((-(n:ℤ) - 1 : ℤ):ℝ) * (2 * π / 9))
    convert this using 2; push_cast; ring

/-- Every member of the family is equivalent to one with parameter in `[0, π/9]`. -/
lemma sic_reduce (φ : ℝ) : ∃ x ∈ Set.Icc 0 (π / 9), Equivalent (sic φ) (sic x) := by
  have hpi := pi_pos
  set n := round (φ / (2 * π / 9)) with hn
  have h := abs_sub_round (φ / (2 * π / 9))
  rw [← hn] at h
  set y := φ + ((-n : ℤ):ℝ) * (2 * π / 9) with hy
  have e : y = (φ / (2 * π / 9) - n) * (2 * π / 9) := by rw [hy]; push_cast; field_simp; ring
  have hy2 : |y| ≤ π / 9 := by
    rw [e, abs_mul, abs_of_pos (show 0 < 2 * π / 9 by positivity)]
    nlinarith
  have h1 : Equivalent (sic φ) (sic y) := sic_shift_int φ (-n)
  refine ⟨|y|, ⟨abs_nonneg _, hy2⟩, ?_⟩
  rcases abs_choice y with h2 | h2 <;> rw [h2]
  · exact h1
  · exact h1.trans (sic_neg y)

/-- **The conjecture.** The hypothesis `hcls` is the known classification of the SICs in dimension 3
(F. Szöllősi, arXiv:1402.6429): each is unitarily equivalent to a member of the family (100). -/
theorem conjecture (hcls : ∀ A : I → M3, IsSIC A → ∃ φ : ℝ, Equivalent A (sic φ))
    {A B : I → M3} (hA : IsSIC A) (hB : IsSIC B) :
    fidelity A = fidelity B ↔ Equivalent A B := by
  refine ⟨fun h => ?_, fidelity_equiv⟩
  obtain ⟨x', ex'⟩ := hcls A hA
  obtain ⟨y', ey'⟩ := hcls B hB
  obtain ⟨x, hx, ex⟩ := sic_reduce x'
  obtain ⟨y, hy, ey⟩ := sic_reduce y'
  replace ex := ex'.trans ex
  replace ey := ey'.trans ey
  have : x = y := fidelity_strictMono.injOn hx hy
    (by simpa using (fidelity_equiv ex).symm.trans (h.trans (fidelity_equiv ey)))
  subst this
  exact ex.trans ey.symm

/-- The conjecture for the explicit family, with nothing assumed. -/
theorem conjecture_family (x y : ℝ) :
    fidelity (sic x) = fidelity (sic y) ↔ Equivalent (sic x) (sic y) := by
  refine ⟨fun h => ?_, fidelity_equiv⟩
  obtain ⟨x', hx, ex⟩ := sic_reduce x
  obtain ⟨y', hy, ey⟩ := sic_reduce y
  have : x' = y' := fidelity_strictMono.injOn hx hy
    (by simpa using (fidelity_equiv ex).symm.trans (h.trans (fidelity_equiv ey)))
  subst this
  exact ex.trans ey.symm

/-- The measurements `sic φ` are SICs, so the statement above is not empty. -/
theorem sic_isSIC (φ : ℝ) : IsSIC (sic φ) := by
  have hu : ∀ k, ph φ k * star (ph φ k) = 1 := ph_unit φ
  have tr1 : ∀ j k, (p j (ph φ k)).trace = 1 := by
    intro j k; fin_cases j <;> simp [p, trace_fin_three] <;> norm_num
  have tr2 : ∀ j k, (p j (ph φ k) * p j (ph φ k)).trace = 1 := by
    intro j k; have := hu k
    fin_cases j <;> simp [p, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three] at this ⊢ <;> grind
  constructor
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · unfold sic
      exact ((posSemidef_vecMulVec_self_star _).mul_mul_conjTranspose_same _).smul (by positivity)
    · rw [sic_eq, trace_smul, tr1]; simp
    · rw [sic_eq, smul_mul_smul_comm, trace_smul, tr2]; norm_num
  · intro i j hij
    rw [sic_eq, sic_eq, smul_mul_smul_comm, trace_smul]
    obtain ⟨a, k⟩ := i
    obtain ⟨b, l⟩ := j
    have q : (p a (ph φ k) * p b (ph φ l)).trace = 1/4 := by
      have h1 := w1
      have h3 := w3
      have he := exp_mul_star φ
      by_cases hab : a = b
      · subst hab
        have hkl : k ≠ l := fun h => hij (by rw [h])
        have : (p a (ph φ k) * p a (ph φ l)).trace
            = 1/4 * (2 + ph φ k * star (ph φ l) + ph φ l * star (ph φ k)) := by
          fin_cases a <;> simp [p, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
        rw [this]
        unfold ph
        generalize Complex.exp ((φ:ℂ) * Complex.I) = e at he
        fin_cases k <;> fin_cases l <;> simp [ws'] at hkl he ⊢ <;> grind
      · have hk := hu k
        have hl := hu l
        fin_cases a <;> fin_cases b <;>
          simp [p, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three] at hab hk hl ⊢ <;> grind
    rw [q]; norm_num

end QutritSIC

#print axioms QutritSIC.fidelity_strictMono
#print axioms QutritSIC.conjecture
#print axioms QutritSIC.sic_isSIC
#print axioms QutritSIC.conjecture_family
#print axioms QutritSIC.sic_inequivalent
