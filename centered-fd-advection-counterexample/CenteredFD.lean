import Mathlib
open Matrix Finset
namespace CenteredFD
noncomputable section

/-- The circulant matrix of the periodic centered finite difference
`u_i ↦ ∑_{r=1}^R c_r (u_{i+r} - u_{i-r}) / 2` on `m` points (mesh width absorbed in the CFL
number). -/
def L (m R : ℕ) (c : ℕ → ℝ) : Matrix (ZMod m) (ZMod m) ℝ := fun i j =>
  ∑ r ∈ Icc 1 R, c r / 2 * ((if j = i + (r : ZMod m) then 1 else 0) - (if j = i - (r : ZMod m) then 1 else 0))

/-- The full discretization matrix of the `θ`-method with CFL number `ν`. -/
def M (m : ℕ) [NeZero m] (R : ℕ) (c : ℕ → ℝ) (θ ν : ℝ) : Matrix (ZMod m) (ZMod m) ℝ :=
  (1 - (θ * ν) • L m R c)⁻¹ * (1 + ((1 - θ) * ν) • L m R c)

/-- The top right entry `M_{1,m}` of the matrix (rows and columns are numbered from 0 here, so the
last column is `-1`). -/
@[irreducible] def corner (m : ℕ) [NeZero m] (R : ℕ) (c : ℕ → ℝ) (θ ν : ℝ) : ℝ := M m R c θ ν 0 (-1)

/-- The symbol `ψ(x) = ∑ c_r sin (r x)`. -/
def symb (R : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑ r ∈ Icc 1 R, c r * Real.sin (r * x)

/-- Consistency of the scheme. -/
def Consistent (R : ℕ) (c : ℕ → ℝ) : Prop := ∑ r ∈ Icc 1 R, (r : ℝ) * c r = 1

/-- Remark 16 of Hadjimichael, Ketcheson and Lóczi: for every centered scheme, every even `m`,
all `ν > 0` and `θ ∈ (0,1]`, the top right entry of `M` is negative.
(`R < m / 2`: the stencil fits on the grid.) -/
def Conjecture : Prop :=
  ∀ (R : ℕ) (c : ℕ → ℝ), Consistent R c → ∀ (m : ℕ) [NeZero m], Even m → 2 * R < m →
    ∀ θ ν : ℝ, 0 < θ → θ ≤ 1 → 0 < ν → corner m R c θ ν < 0

variable {m : ℕ} [NeZero m] {R : ℕ} {c : ℕ → ℝ}

lemma L_transpose : (L m R c)ᵀ = - L m R c := by
  ext i j
  rw [transpose_apply, Matrix.neg_apply, L, L, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  have h1 : (i = j + (r : ZMod m)) ↔ (j = i - (r : ZMod m)) := by
    constructor <;> intro h <;> rw [h] <;> ring
  have h2 : (i = j - (r : ZMod m)) ↔ (j = i + (r : ZMod m)) := by
    constructor <;> intro h <;> rw [h] <;> ring
  simp only [h1, h2]; ring

lemma isUnit_A (a : ℝ) : IsUnit (1 - a • L m R c) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  obtain ⟨x, hx, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hx
  have h1 : x = a • (L m R c *ᵥ x) := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at h0
    exact h0
  have h2 : x ⬝ᵥ (L m R c *ᵥ x) = 0 := by
    have : x ⬝ᵥ (L m R c *ᵥ x) = - (x ⬝ᵥ (L m R c *ᵥ x)) := by
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, L_transpose, neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    linarith
  rw [← dotProduct_self_eq_zero]
  conv_lhs => rw [h1]
  rw [← h1, h1, dotProduct_smul, ← h1, h2, smul_zero]

/-- A row vector `r` with `r (1 - a L) = e_0` gives the first row of `M`. -/
lemma M_of_row {θ ν : ℝ} (hθ : θ ≠ 0) (r : ZMod m → ℝ)
    (hr : r ᵥ* (1 - (θ * ν) • L m R c) = Pi.single 0 1) (j : ZMod m) :
    M m R c θ ν 0 j = r j / θ - (1 - θ) / θ * (if j = 0 then 1 else 0) := by
  set A := 1 - (θ * ν) • L m R c with hA
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_A _)
  have hinv : A⁻¹ 0 j = r j := by
    have h := congrArg (fun v => v ᵥ* A⁻¹) hr
    simp only [vecMul_vecMul, mul_nonsing_inv A hu, vecMul_one] at h
    rw [h]; simp
  have hB : 1 + ((1 - θ) * ν) • L m R c = θ⁻¹ • (1 : Matrix (ZMod m) (ZMod m) ℝ) - ((1 - θ) / θ) • A := by
    have e : (1 - θ) / θ * (θ * ν) = (1 - θ) * ν := by field_simp
    rw [hA, smul_sub, smul_smul, e]
    match_scalars <;> field_simp <;> ring
  rw [M, ← hA, hB, mul_sub, Matrix.mul_smul, Matrix.mul_smul, nonsing_inv_mul A hu, mul_one]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hinv, Matrix.one_apply]
  by_cases h : j = 0
  · subst h; simp; ring
  · simp [h, Ne.symm h]; ring

/-- The node `ξ_l = 2 π l / m`. -/
def ξ (m l : ℕ) : ℝ := 2 * Real.pi * l / m

lemma angle_congr {p q : ℤ} (h : (p : ZMod m) = q) (l : ℕ) :
    ∃ t : ℤ, (p : ℝ) * ξ m l = q * ξ m l + t * (2 * Real.pi) := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub q p m).mp h.symm
  refine ⟨t * l, ?_⟩
  have hp : (p : ℝ) = q + m * t := by
    have := congrArg (fun z : ℤ => (z : ℝ)) ht
    push_cast at this; linarith
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [hp, ξ]; push_cast; field_simp; 

lemma cos_congr {p q : ℤ} (h : (p : ZMod m) = q) (l : ℕ) :
    Real.cos (p * ξ m l) = Real.cos (q * ξ m l) := by
  obtain ⟨t, ht⟩ := angle_congr h l
  rw [ht, Real.cos_add_int_mul_two_pi]

lemma sin_congr {p q : ℤ} (h : (p : ZMod m) = q) (l : ℕ) :
    Real.sin (p * ξ m l) = Real.sin (q * ξ m l) := by
  obtain ⟨t, ht⟩ := angle_congr h l
  rw [ht, Real.sin_add_int_mul_two_pi]

lemma sum_cos (k : ZMod m) :
    ∑ l ∈ range m, Real.cos ((k.val : ℤ) * ξ m l) = if k = 0 then (m : ℝ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k.val / m)) with hz
    have h1 : z ^ m = 1 := by
      rw [hz, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨k.val, by push_cast; field_simp⟩
    have h2 : z ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      have h3 : (k.val : ℂ) = n * m := by
        field_simp at hn
        rw [hn]; ring
      have h4 : (k.val : ℤ) = n * m := by exact_mod_cast h3
      apply hk
      rw [← ZMod.val_eq_zero]
      exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp ⟨n, by rw [h4]; ring⟩) (ZMod.val_lt k)
    have h3 : ∑ l ∈ range m, z ^ l = 0 := by
      rw [geom_sum_eq h2, h1]; simp
    have h4 := congrArg Complex.re h3
    rw [Complex.re_sum] at h4
    rw [Complex.zero_re] at h4
    rw [← h4]
    refine sum_congr rfl fun l _ => ?_
    have : z ^ l = Complex.exp (((k.val : ℤ) * ξ m l : ℝ) * Complex.I) := by
      rw [hz, ← Complex.exp_nat_mul]; congr 1; rw [ξ]; push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]

/-- The first row of `(1 - a L)⁻¹` in Fourier form. -/
def row (m R : ℕ) (c : ℕ → ℝ) (a : ℝ) (j : ZMod m) : ℝ :=
  (∑ l ∈ range m, (Real.cos ((j.val : ℤ) * ξ m l) + a * symb R c (ξ m l) * Real.sin ((j.val : ℤ) * ξ m l))
    / (1 + a ^ 2 * symb R c (ξ m l) ^ 2)) / m

lemma row_vecMul (a : ℝ) : row m R c a ᵥ* (1 - a • L m R c) = Pi.single 0 1 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  funext k
  rw [vecMul_sub, vecMul_one, vecMul_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (row m R c a ᵥ* L m R c) k
      = ∑ r ∈ Icc 1 R, c r / 2 * (row m R c a (k - r) - row m R c a (k + r)) := by
    simp only [vecMul, dotProduct, L, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    have e1 : ∀ j : ZMod m, (k = j + (r : ZMod m)) ↔ (j = k - r) := fun j => by
      constructor <;> intro h <;> rw [h] <;> ring
    have e2 : ∀ j : ZMod m, (k = j - (r : ZMod m)) ↔ (j = k + r) := fun j => by
      constructor <;> intro h <;> rw [h] <;> ring
    simp only [e1, e2, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    ring
  have h2 : ∀ r : ℕ, row m R c a (k - r) - row m R c a (k + r)
      = (∑ l ∈ range m, 2 * Real.sin (r * ξ m l) *
        (Real.sin ((k.val : ℤ) * ξ m l) - a * symb R c (ξ m l) * Real.cos ((k.val : ℤ) * ξ m l))
        / (1 + a ^ 2 * symb R c (ξ m l) ^ 2)) / m := by
    intro r
    rw [row, row, ← sub_div, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    have c1 : (((k - r : ZMod m).val : ℤ) : ZMod m) = ((k.val - r : ℤ) : ZMod m) := by
      push_cast; simp
    have c2 : (((k + r : ZMod m).val : ℤ) : ZMod m) = ((k.val + r : ℤ) : ZMod m) := by
      push_cast; simp
    rw [cos_congr c1, cos_congr c2, sin_congr c1, sin_congr c2]
    push_cast
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
    ring
  rw [h1]
  simp only [h2]
  have h3 : ∑ r ∈ Icc 1 R, c r / 2 * ((∑ l ∈ range m, 2 * Real.sin (r * ξ m l) *
        (Real.sin ((k.val : ℤ) * ξ m l) - a * symb R c (ξ m l) * Real.cos ((k.val : ℤ) * ξ m l))
        / (1 + a ^ 2 * symb R c (ξ m l) ^ 2)) / m)
      = (∑ l ∈ range m, symb R c (ξ m l) *
        (Real.sin ((k.val : ℤ) * ξ m l) - a * symb R c (ξ m l) * Real.cos ((k.val : ℤ) * ξ m l))
        / (1 + a ^ 2 * symb R c (ξ m l) ^ 2)) / m := by
    simp only [← mul_div_assoc, mul_sum]
    rw [← sum_div, sum_comm]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_div]
    congr 1
    conv_rhs => rw [symb, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [← symb]; ring
  rw [h3, row, ← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
  have h4 : ∀ l ∈ range m, (Real.cos ((k.val : ℤ) * ξ m l) + a * symb R c (ξ m l) * Real.sin ((k.val : ℤ) * ξ m l))
      / (1 + a ^ 2 * symb R c (ξ m l) ^ 2) - a * (symb R c (ξ m l) *
        (Real.sin ((k.val : ℤ) * ξ m l) - a * symb R c (ξ m l) * Real.cos ((k.val : ℤ) * ξ m l))
        / (1 + a ^ 2 * symb R c (ξ m l) ^ 2)) = Real.cos ((k.val : ℤ) * ξ m l) := by
    intro l _
    have : 1 + a ^ 2 * symb R c (ξ m l) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [sum_congr rfl h4, sum_cos]
  by_cases hk : k = 0
  · subst hk; simp [hm]
  · simp [hk]

/-- Formula (54) of the paper (columns numbered from 0 here): the first row of `M`. -/
theorem formula54 {θ ν : ℝ} (hθ : θ ≠ 0) (j : ZMod m) :
    M m R c θ ν 0 j = (∑ l ∈ range m,
      ((1 - θ * (1 - θ) * ν ^ 2 * symb R c (ξ m l) ^ 2) * Real.cos (j.val * ξ m l)
        + ν * symb R c (ξ m l) * Real.sin (j.val * ξ m l))
      / (1 + θ ^ 2 * ν ^ 2 * symb R c (ξ m l) ^ 2)) / m := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [M_of_row hθ _ (row_vecMul (θ * ν)) j, row]
  have h := sum_cos j
  have e : (if j = 0 then (1 : ℝ) else 0) = (∑ l ∈ range m, Real.cos ((j.val : ℤ) * ξ m l)) / m := by
    rw [h]; by_cases hj : j = 0 <;> simp [hj, hm]
  rw [e, div_div, mul_comm (m : ℝ) θ, ← div_div, sum_div, ← mul_div_assoc, mul_sum, ← sub_div,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  have h1 : 1 + (θ * ν) ^ 2 * symb R c (ξ m l) ^ 2 ≠ 0 := by positivity
  have h2 : 1 + θ ^ 2 * ν ^ 2 * symb R c (ξ m l) ^ 2 ≠ 0 := by positivity
  push_cast
  field_simp; ring

/-! ### Example 1: the averaged scheme on 8 points -/

/-- Coefficients of `(u_{i+1} - u_{i-1} + u_{i+2} - u_{i-2}) / 6`. -/
def c₁ : ℕ → ℝ := fun _ => 1 / 3

lemma c₁_consistent : Consistent 2 c₁ := by
  norm_num [Consistent, c₁, Finset.sum_Icc_succ_top]

def row₁ (a : ℝ) : ZMod 8 → ℝ := ![a^6/4 + 117*a^4/2 + 972*a^2 + 2916,
  -3*a^5/4 - 18*a^4 + 189*a^3/2 - 162*a^2 + 486*a,
  a^6/4 + 3*a^5 + 27*a^4 + 81*a^3 + 81*a^2 + 486*a,
  -9*a^5/4 + 18*a^4 - 135*a^3/2 + 162*a^2,
  a^6/4 + 9*a^4/2 + 162*a^2,
  9*a^5/4 + 18*a^4 + 135*a^3/2 + 162*a^2,
  a^6/4 - 3*a^5 + 27*a^4 - 81*a^3 + 81*a^2 - 486*a,
  3*a^5/4 - 18*a^4 - 189*a^3/2 - 162*a^2 - 486*a]

def D₁ (a : ℝ) : ℝ := (a ^ 2 + 9) * (a ^ 4 + 108 * a ^ 2 + 324)

lemma D₁_pos (a : ℝ) : 0 < D₁ a := by unfold D₁; positivity

def T₁ : Fin 8 → Fin 8 → ℤ := ![![0,1,1,0,0,0,-1,-1], ![-1,0,1,1,0,0,0,-1], ![-1,-1,0,1,1,0,0,0],
    ![0,-1,-1,0,1,1,0,0], ![0,0,-1,-1,0,1,1,0], ![0,0,0,-1,-1,0,1,1], ![1,0,0,0,-1,-1,0,1], ![1,1,0,0,0,-1,-1,0]]

lemma T₁_eq : ∀ i j : Fin 8, (((if j = i + 1 then 1 else 0) - (if j = i - 1 then 1 else 0))
      + ((if j = i + 2 then 1 else 0) - (if j = i - 2 then 1 else 0)) : ℤ) = T₁ i j := by decide

lemma L₁ (i j : ZMod 8) : L 8 2 c₁ i j = (1/6 : ℝ) * (T₁ i j : ℝ) := by
  have h : L 8 2 c₁ i j = (1/6 : ℝ) * (((((if j = i + 1 then 1 else 0) - (if j = i - 1 then 1 else 0))
      + ((if j = i + 2 then 1 else 0) - (if j = i - 2 then 1 else 0)) : ℤ)) : ℝ) := by
    simp only [L, c₁, Finset.sum_Icc_succ_top (show 1 ≤ 1 + 1 by norm_num), Icc_self, sum_singleton]
    push_cast; ring
  rw [h]
  exact congrArg (fun z : ℤ => (1/6 : ℝ) * (z : ℝ)) (T₁_eq i j)

lemma row₁_sum (a : ℝ) : ∀ k : Fin 8, ∑ j : Fin 8, row₁ a j * ((if j = k then 1 else 0) - a * (1 / 6 * (T₁ j k : ℝ)))
    = if k = 0 then D₁ a else 0 := by
  intro k
  rw [Fin.sum_univ_eight]
  fin_cases k <;> simp [row₁, T₁, D₁] <;> ring

lemma row₁_sum' (a : ℝ) (k : ZMod 8) : ∑ j : ZMod 8, row₁ a j * ((if j = k then 1 else 0) - a * (1 / 6 * (T₁ j k : ℝ)))
    = if k = 0 then D₁ a else 0 := row₁_sum a k

lemma row₁_vecMul (a : ℝ) : (fun j => row₁ a j / D₁ a) ᵥ* (1 - a • L 8 2 c₁) = Pi.single 0 1 := by
  have hD := (D₁_pos a).ne'
  funext k
  have h := congrArg (· / D₁ a) (row₁_sum' a k)
  simp only [vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, L₁]
  beta_reduce at h
  rw [sum_div] at h
  trans
  swap
  · refine h.trans ?_
    by_cases hk : k = 0
    · subst hk; simp [hD]
    · rw [if_neg hk, zero_div, Pi.single_eq_of_ne hk]
  · exact sum_congr rfl fun j _ => by ring

/-- The closed form of the write-up. -/
theorem example1_value {θ ν : ℝ} (hθ : θ ≠ 0) :
    corner 8 2 c₁ θ ν = 3 * (θ * ν) * ((θ * ν) ^ 4 - 24 * (θ * ν) ^ 3 - 126 * (θ * ν) ^ 2 - 216 * (θ * ν) - 648)
      / (4 * θ * (((θ * ν) ^ 2 + 9) * ((θ * ν) ^ 4 + 108 * (θ * ν) ^ 2 + 324))) := by
  rw [corner, M_of_row hθ _ (row₁_vecMul (θ * ν)) (-1), if_neg (by decide)]
  have h : row₁ (θ * ν) (-1) = 3*(θ * ν)^5/4 - 18*(θ * ν)^4 - 189*(θ * ν)^3/2 - 162*(θ * ν)^2 - 486*(θ * ν) := rfl
  have hD := (D₁_pos (θ * ν)).ne'
  rw [h, ← D₁]
  field_simp; ring

/-- The entry is positive as soon as `θ ν ≥ 29`. -/
theorem example1_pos {θ ν : ℝ} (hθ : 0 < θ) (h : 29 ≤ θ * ν) : 0 < corner 8 2 c₁ θ ν := by
  rw [example1_value hθ.ne']
  set a := θ * ν
  have ha : 0 < a := by linarith
  have : 0 < a ^ 4 - 24 * a ^ 3 - 126 * a ^ 2 - 216 * a - 648 := by
    obtain ⟨t, ht⟩ : ∃ t, a = 29 + t := ⟨a - 29, by ring⟩
    have ht0 : 0 ≤ t := by linarith
    rw [ht]; ring_nf; positivity
  positivity

/-- The sign changes exactly once: there is `a₀ ∈ (28, 29)` such that the entry is negative for
`0 < θ ν < a₀` and positive for `θ ν > a₀`. -/
theorem example1_sign : ∃ a₀ : ℝ, 28 < a₀ ∧ a₀ < 29 ∧ ∀ θ ν : ℝ, 0 < θ → 0 < ν →
    ((θ * ν < a₀ → corner 8 2 c₁ θ ν < 0) ∧ (a₀ < θ * ν → 0 < corner 8 2 c₁ θ ν)) := by
  let q : ℝ → ℝ := fun a => a ^ 4 - 24 * a ^ 3 - 126 * a ^ 2 - 216 * a - 648
  have hq : Continuous q := by fun_prop
  obtain ⟨a₀, ⟨h1, h2⟩, h0⟩ := intermediate_value_Ioo (show (28 : ℝ) ≤ 29 by norm_num) hq.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (q 28) (q 29) by constructor <;> norm_num [q])
  have hp : 0 < a₀ := by linarith
  -- `q a * a₀^4 - q a₀ * a^4` has the sign of `a - a₀`
  have key : ∀ a, 0 < a → q a * a₀ ^ 4 = (a - a₀) * (24 * a ^ 3 * a₀ ^ 3 + 126 * a ^ 2 * a₀ ^ 2 * (a + a₀)
      + 216 * a * a₀ * (a ^ 2 + a * a₀ + a₀ ^ 2) + 648 * (a + a₀) * (a ^ 2 + a₀ ^ 2)) := by
    intro a _
    have : q a * a₀ ^ 4 = q a * a₀ ^ 4 - q a₀ * a ^ 4 := by rw [h0]; ring
    rw [this]; simp only [q]; ring
  refine ⟨a₀, h1, h2, fun θ ν hθ hν => ?_⟩
  have ha : 0 < θ * ν := mul_pos hθ hν
  have hk := key _ ha
  set a := θ * ν with hadef
  have hpos : 0 < 24 * a ^ 3 * a₀ ^ 3 + 126 * a ^ 2 * a₀ ^ 2 * (a + a₀)
      + 216 * a * a₀ * (a ^ 2 + a * a₀ + a₀ ^ 2) + 648 * (a + a₀) * (a ^ 2 + a₀ ^ 2) := by positivity
  have h4 : 0 < a₀ ^ 4 := by positivity
  rw [example1_value hθ.ne', ← hadef]
  constructor
  · intro h
    have hn : q a < 0 := by
      by_contra hc
      have := mul_nonneg (not_lt.mp hc) h4.le
      rw [hk] at this
      nlinarith [mul_pos (sub_pos.mpr h) hpos]
    apply div_neg_of_neg_of_pos _ (by positivity)
    exact mul_neg_of_pos_of_neg (by positivity) hn
  · intro h
    have hn : 0 < q a := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) h4.le
      rw [hk] at this
      nlinarith [mul_pos (sub_pos.mpr h) hpos]
    exact div_pos (mul_pos (by positivity) hn) (by positivity)

/-- `θ = 1`, `ν = 57`. -/
theorem example1_57 : corner 8 2 c₁ 1 57 = 1334465 / 194983336 := by
  rw [example1_value one_ne_zero]; norm_num

/-- Remark 16 is false. -/
theorem conjecture_false : ¬ Conjecture := by
  intro h
  have h1 := h 2 c₁ c₁_consistent 8 ⟨4, rfl⟩ (by norm_num) 1 57 one_pos le_rfl (by norm_num)
  exact absurd h1 (not_lt.mpr (example1_pos one_pos (by norm_num)).le)

/-! ### Example 2: a scheme with positive symbol and small CFL number, 16 points -/

def c₂ : ℕ → ℝ := fun r => if r = 1 then 25 else -12

lemma c₂_consistent : Consistent 2 c₂ := by
  norm_num [Consistent, c₂, Finset.sum_Icc_succ_top]

lemma symb₂_pos {x : ℝ} (h0 : 0 < x) (h1 : x < Real.pi) : 0 < symb 2 c₂ x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have : symb 2 c₂ x = Real.sin x * (25 - 24 * Real.cos x) := by
    simp only [symb, c₂, Finset.sum_Icc_succ_top (show 1 ≤ 1 + 1 by norm_num), Icc_self, sum_singleton]
    norm_num [Real.sin_two_mul]; ring
  rw [this]
  exact mul_pos hs (by linarith [Real.cos_le_one x])

def row₂ : ZMod 16 → ℚ := ![90852912582158852432906177943549401120625178584980530880081, 72007497720057299930632435576651806067830905905612899255900, 95725658048660360340547370846604447051502853303224636380081, 37354795203140205011420439750223988210490621255082743494100, 51650428205916958841064041217552808931447081187258530880081, -6942036742392264810529781082223698559011705476359930994100, 21241262920170278581302456415051697675229595823105930700081, -28390118256582343575837818181035632723768547652644854755900, 14287459556513613254151776312925553503157339275025130880081, -31213424800665936398089637505710110967319307656465145244100, 20283367792491857931881284818438909048572921936950525020081, -26655957625956980783314644273495612285142310564530069005900, 30772590816372827006287190879776791986178041424769430880081, -18547517868834023911368842817506399197026835661932743494100, 47781337584393257606956953649853158119373889406956819340081, 2386762371234044537087848533095659453947179851237100744100]

def L₂q : Matrix (ZMod 16) (ZMod 16) ℚ := fun i j =>
  25 / 2 * ((if j = i + 1 then 1 else 0) - (if j = i - 1 then 1 else 0))
  + (-12) / 2 * ((if j = i + 2 then 1 else 0) - (if j = i - 2 then 1 else 0))

set_option maxRecDepth 100000 in
lemma row₂_vecMul_q : ∀ k, ∑ j, row₂ j * ((if j = k then 1 else 0) - 4836 / 10000 * L₂q j k)
    = if k = 0 then 372595017506678005995097252083752767436086900942271534960648 else 0 := by
  decide +kernel

lemma row₂_vecMul : (fun j => (row₂ j : ℝ) / 372595017506678005995097252083752767436086900942271534960648) ᵥ* (1 - (4836 / 10000 : ℝ) • L 16 2 c₂) = Pi.single 0 1 := by
  have hL : ∀ i j, L 16 2 c₂ i j = (L₂q i j : ℝ) := by
    intro i j
    simp only [L, c₂, L₂q, Finset.sum_Icc_succ_top (show 1 ≤ 1 + 1 by norm_num), Icc_self, sum_singleton]
    push_cast
    simp only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero]
  funext k
  have h := congrArg (fun q : ℚ => (q : ℝ) / 372595017506678005995097252083752767436086900942271534960648) (row₂_vecMul_q k)
  simp only [vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hL]
  push_cast [apply_ite (Rat.cast : ℚ → ℝ)] at h
  rw [sum_div] at h
  trans
  swap
  · refine h.trans ?_
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  · exact sum_congr rfl fun j _ => by ring

/-- For every `θ ∈ (0, 1]`, already the small CFL number `ν = 0.4836 / θ` gives a positive entry. -/
theorem example2_pos {θ : ℝ} (hθ : 0 < θ) : 0 < corner 16 2 c₂ θ (4836 / 10000 / θ) := by
  have h : θ * (4836 / 10000 / θ) = 4836 / 10000 := by field_simp
  rw [corner, M_of_row hθ.ne' (fun j => (row₂ j : ℝ) / 372595017506678005995097252083752767436086900942271534960648) (by rw [h]; exact row₂_vecMul), if_neg (by decide)]
  have h2 : (0 : ℚ) < row₂ (-1) := by decide +kernel
  have h3 : (0 : ℝ) < row₂ (-1) := by exact_mod_cast h2
  simp only [mul_zero, sub_zero]
  positivity

end
end CenteredFD
#print axioms CenteredFD.formula54
#print axioms CenteredFD.example1_sign
#print axioms CenteredFD.conjecture_false
#print axioms CenteredFD.example2_pos
