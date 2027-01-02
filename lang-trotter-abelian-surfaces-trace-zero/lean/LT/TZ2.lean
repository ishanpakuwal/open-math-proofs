import LT.TZ1

/-!
# Trace-zero factors for GSp: the singular set, and the limit of the local factor

* `sq_of_anti`, `anti_of_sq`: for `M` a symplectic similitude (`Mᵀ J M = μ J`, `μ` a unit),
  `M J` is antisymmetric iff `M² = μ·1` (any size, any commutative ring).
* `trace_sym_iff`: (2 invertible) `tr(A S) = 0` for all symmetric `S` iff `Aᵀ = -A`;
  with `sp = {J S : S symmetric}` (`sp_iff`) this is the statement that the differential of
  the trace vanishes on `sp` exactly when `M J` is antisymmetric.
* `Etz_sub_lim`, `Etz_tendsto`: `E(m) → E∞ = (ℓ⁵+ℓ³−ℓ²−1)/(ℓ(ℓ⁴−1))`.
* `Fgsp4_lim`: the closed form of the limit local factor for GSp₄.
-/

open Finset BigOperators Classical Matrix Filter Topology

namespace LT

section Alg
variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

theorem sq_of_anti (M J : Matrix n n R) (μ : R) (hJt : Jᵀ = -J) (hJJ : J * J = -1)
    (hG : Mᵀ * J * M = μ • J) (hA : (M * J)ᵀ = -(M * J)) : M * M = μ • (1 : Matrix n n R) := by
  have h1 : J * Mᵀ = M * J := by
    rw [transpose_mul, hJt] at hA; simpa [Matrix.neg_mul] using hA
  have h2 : Mᵀ = -(J * (M * J)) := by
    have : Mᵀ = -(J * J) * Mᵀ := by rw [hJJ]; simp
    rw [this, Matrix.neg_mul, Matrix.mul_assoc, h1]
  rw [h2] at hG
  have h3 : J * (M * M) = μ • J := by
    have : -(J * (M * J)) * J * M = J * (M * M) := by
      simp only [Matrix.neg_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc J J M, hJJ]; simp
    rw [← this, hG]
  calc M * M = -(J * J) * (M * M) := by rw [hJJ]; simp
    _ = -(J * (J * (M * M))) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
    _ = μ • (1 : Matrix n n R) := by rw [h3, Matrix.mul_smul, hJJ]; simp

theorem anti_of_sq (M J : Matrix n n R) (μ : R) (hμ : IsUnit μ) (hJt : Jᵀ = -J)
    (hJJ : J * J = -1) (hG : Mᵀ * J * M = μ • J) (hsq : M * M = μ • (1 : Matrix n n R)) :
    (M * J)ᵀ = -(M * J) := by
  have h1 : μ • (Mᵀ * J) = μ • (J * M) := by
    have := congrArg (fun Z => Z * M) hG
    simp only [Matrix.mul_assoc, hsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one] at this
    simpa [Matrix.mul_assoc] using this
  have h2 : Mᵀ * J = J * M := by
    obtain ⟨u, rfl⟩ := hμ
    have := congrArg (fun Z => ((u⁻¹ : Rˣ) : R) • Z) h1
    simpa [smul_smul] using this
  have h3 : J * Mᵀ = M * J := by
    have := congrArg (fun Z => J * Z * J) h2
    simp only [Matrix.mul_assoc] at this
    rw [hJJ, ← Matrix.mul_assoc J J, hJJ] at this
    simpa using this
  rw [transpose_mul, hJt, Matrix.neg_mul, h3]

theorem sp_iff (X J : Matrix n n R) (hJt : Jᵀ = -J) (hJJ : J * J = -1) :
    Xᵀ * J + J * X = 0 ↔ ∃ S : Matrix n n R, Sᵀ = S ∧ X = J * S := by
  constructor
  · intro h
    refine ⟨-(J * X), ?_, ?_⟩
    · have hx : Xᵀ * J = -(J * X) := eq_neg_of_add_eq_zero_left h
      rw [transpose_neg, transpose_mul, hJt, Matrix.mul_neg, neg_neg, hx]
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, hJJ]; simp
  · rintro ⟨S, hS, rfl⟩
    rw [transpose_mul, hS, hJt, Matrix.mul_assoc, Matrix.neg_mul, hJJ, ← Matrix.mul_assoc J J S, hJJ]
    simp

theorem trace_sym_iff (A : Matrix n n R) (h2 : IsUnit (2 : R)) :
    (∀ S : Matrix n n R, Sᵀ = S → trace (A * S) = 0) ↔ Aᵀ = -A := by
  constructor
  · intro h
    ext i j
    have := h (Matrix.single i j 1 + Matrix.single j i 1) (by
      rw [transpose_add, transpose_single, transpose_single, add_comm])
    rw [Matrix.mul_add, trace_add, trace_mul_single, trace_mul_single] at this
    simp only [MulOpposite.op_one, one_smul] at this
    show A j i = -A i j
    linear_combination this
  · intro hA S hS
    have e : trace (A * S) = - trace (A * S) := by
      calc trace (A * S) = trace ((A * S)ᵀ) := (trace_transpose _).symm
        _ = trace (S * Aᵀ) := by rw [transpose_mul, hS]
        _ = - trace (A * S) := by rw [hA, Matrix.mul_neg, trace_neg, trace_mul_comm]
    have : (2 : R) * trace (A * S) = 0 := by linear_combination e
    obtain ⟨u, hu⟩ := h2
    have := congrArg (fun z => ((u⁻¹ : Rˣ) : R) * z) this
    simp only [mul_zero, ← mul_assoc] at this
    rw [← hu, Units.inv_mul, one_mul] at this
    exact this

end Alg

section Lim
variable {p : ℕ} [hp : Fact p.Prime]

/-- `E∞` -/
noncomputable def Einf (p : ℕ) : ℚ := ((p : ℚ) ^ 5 + p ^ 3 - p ^ 2 - 1) / (p * ((p : ℚ) ^ 4 - 1))

lemma p4ne (hp2 : p ≠ 2) : ((p : ℚ) ^ 4 - 1) ≠ 0 := by
  have h3 : (3 : ℚ) ≤ p := by
    have := hp.out.two_le
    have : 3 ≤ p := by omega
    exact_mod_cast this
  nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 3) h3 4]

lemma Etz_step (hp2 : p ≠ 2) (k : ℕ) : Etz p (k + 2) - Einf p = (Etz p k - Einf p) / (p : ℚ) ^ 4 := by
  have h0 : (p : ℚ) ≠ 0 := pQ
  have h4 := p4ne hp2 (p := p)
  simp only [Etz, Einf]; field_simp; ring

lemma Etz_sub_lim (hp2 : p ≠ 2) (m : ℕ) :
    Etz p m - Einf p = (Etz p (m % 2) - Einf p) * (1 / (p : ℚ) ^ 4) ^ (m / 2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with _ | _ | k
  · simp
  · simp
  · rw [show k + 1 + 1 = k + 2 by ring, Etz_step hp2, ih k (by omega)]
    rw [show (k + 2) % 2 = k % 2 by omega, show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ]
    ring

theorem Etz_tendsto (hp2 : p ≠ 2) : Tendsto (fun m => Etz p m) atTop (𝓝 (Einf p)) := by
  have h0 : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
  have hr : (1 / (p : ℚ) ^ 4) < 1 := by
    have : (1 : ℚ) < (p : ℚ) ^ 4 := by
      have : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
      exact one_lt_pow₀ this (by norm_num)
    rw [div_lt_one (by positivity)]; exact this
  have hr0 : (0 : ℚ) ≤ 1 / (p : ℚ) ^ 4 := by positivity
  set C : ℚ := |Etz p 0 - Einf p| + |Etz p 1 - Einf p|
  have hb : ∀ m, |Etz p m - Einf p| ≤ C * (1 / (p : ℚ) ^ 4) ^ (m / 2) := by
    intro m
    rw [Etz_sub_lim hp2 m, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 _)
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> simp [C, abs_nonneg]
  have ht : Tendsto (fun m : ℕ => C * (1 / (p : ℚ) ^ 4) ^ (m / 2)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).comp
      (Nat.tendsto_div_const_atTop (by norm_num : (2:ℕ) ≠ 0) |>.mono_left le_rfl)
    simpa using this.const_mul C
  have hsub : Tendsto (fun m => Etz p m - Einf p) atTop (𝓝 0) := by
    have hn : Tendsto (fun m : ℕ => -(C * (1 / (p : ℚ) ^ 4) ^ (m / 2))) atTop (𝓝 0) := by
      simpa using ht.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn ht (fun m => (abs_le.mp (hb m)).1)
      (fun m => (abs_le.mp (hb m)).2)
  have := hsub.add_const (Einf p)
  simpa using this

/-- local factor `F(ℓ^n)` (n ≥ 2) as a function of `E(n−2)`, from the level-one counts
`N₀ = |G|/ℓ + (ℓ−1)ℓ³(ℓ⁴−ℓ³−1)`, `|S| = (ℓ−1)ℓ⁴`, `|G| = ℓ⁴(ℓ−1)(ℓ²−1)(ℓ⁴−1)`. -/
noncomputable def Fform (p : ℕ) (e : ℚ) : ℚ :=
  let l : ℚ := p
  let G := l ^ 4 * (l - 1) * (l ^ 2 - 1) * (l ^ 4 - 1)
  let N0 := G / l + (l - 1) * l ^ 3 * (l ^ 4 - l ^ 3 - 1)
  let S := (l - 1) * l ^ 4
  l * (N0 - S) / G + l ^ 2 * S * e / G

lemma Fform_Einf (hp2 : p ≠ 2) : Fform p (Einf p) = (p : ℚ) ^ 2 * (p ^ 5 + p ^ 4 - p ^ 2 - p - 1) /
        (((p : ℚ) - 1) ^ 2 * (p + 1) ^ 3 * (p ^ 2 + 1)) := by
  have h0 : (p : ℚ) ≠ 0 := pQ
  have h4 := p4ne hp2 (p := p)
  have h1 : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  have h2 : (p : ℚ) + 1 ≠ 0 := by positivity
  have h3 : (p : ℚ) ^ 2 + 1 ≠ 0 := by positivity
  have h22 : (p : ℚ) ^ 2 - 1 ≠ 0 := by
    have : (p:ℚ)^2 - 1 = (p - 1) * (p + 1) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  have h4' : (p : ℚ) ^ 4 - 1 = (p - 1) * (p + 1) * (p ^ 2 + 1) := by ring
  have h22' : (p : ℚ) ^ 2 - 1 = (p - 1) * (p + 1) := by ring
  simp only [Fform, Einf]
  rw [h4', h22']
  field_simp
  ring

theorem Fgsp4_lim (hp2 : p ≠ 2) :
    Tendsto (fun n => Fform p (Etz p n)) atTop
      (𝓝 ((p : ℚ) ^ 2 * (p ^ 5 + p ^ 4 - p ^ 2 - p - 1) /
        (((p : ℚ) - 1) ^ 2 * (p + 1) ^ 3 * (p ^ 2 + 1)))) := by
  have hc : Continuous (fun e => Fform p e) := by
    unfold Fform; fun_prop
  rw [← Fform_Einf hp2]
  exact (hc.tendsto _).comp (Etz_tendsto hp2)

end Lim

end LT
