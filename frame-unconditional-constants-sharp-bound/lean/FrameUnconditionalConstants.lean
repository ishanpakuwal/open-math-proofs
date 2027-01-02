import Mathlib
set_option linter.unusedSectionVars false
open scoped RealInnerProductSpace
open Finset

namespace UC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- partial frame operator `S_σ x = ∑_{i∈σ} ⟪x, φ i⟫ φ i` -/
noncomputable def Sσ (φ : ι → E) (σ : Finset ι) (x : E) : E := ∑ i ∈ σ, ⟪x, φ i⟫ • φ i
/-- frame operator -/
noncomputable def S (φ : ι → E) (x : E) : E := Sσ φ univ x

lemma inner_Sσ (φ : ι → E) (σ : Finset ι) (x y : E) :
    ⟪Sσ φ σ x, y⟫ = ∑ i ∈ σ, ⟪x, φ i⟫ * ⟪y, φ i⟫ := by
  simp only [Sσ, sum_inner, real_inner_smul_left]
  exact sum_congr rfl (fun i _ => by rw [real_inner_comm (φ i) x, real_inner_comm (φ i) y])

lemma inner_S (φ : ι → E) (x y : E) : ⟪S φ x, y⟫ = ∑ i, ⟪x, φ i⟫ * ⟪y, φ i⟫ := inner_Sσ φ univ x y

lemma S_add (φ : ι → E) (x y : E) : S φ (x + y) = S φ x + S φ y := by
  simp [S, Sσ, inner_add_left, add_smul, sum_add_distrib]

lemma S_smul (φ : ι → E) (c : ℝ) (x : E) : S φ (c • x) = c • S φ x := by
  simp [S, Sσ, real_inner_smul_left, smul_sum, mul_smul]

/-- the frame operator as a linear map -/
noncomputable def SL (φ : ι → E) : E →ₗ[ℝ] E where
  toFun := S φ
  map_add' := S_add φ
  map_smul' := S_smul φ

/-- frame bounds -/
def IsFrame (φ : ι → E) (A B : ℝ) : Prop :=
  0 < A ∧ ∀ x : E, A * ‖x‖ ^ 2 ≤ ∑ i, ⟪x, φ i⟫ ^ 2 ∧ ∑ i, ⟪x, φ i⟫ ^ 2 ≤ B * ‖x‖ ^ 2

lemma S_surj [FiniteDimensional ℝ E] {φ : ι → E} {A B : ℝ} (h : IsFrame φ A B) :
    Function.Surjective (S φ) := by
  have hinj : Function.Injective (SL φ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h1 := (h.2 z).1
    have h2 : ⟪S φ z, z⟫ = 0 := by
      have : S φ z = 0 := hz
      simp [this]
    rw [inner_S] at h2
    simp only [← sq] at h2
    have : ‖z‖ ^ 2 ≤ 0 := by nlinarith [h.1]
    have : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
    simpa using this
  exact (LinearMap.injective_iff_surjective.mp hinj)

lemma quad_key {c p d nz : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hq : ∀ t : ℝ, 0 ≤ c - 2 * t * p + t ^ 2 * (d * p)) (hcz : c ≤ d * nz) (hnz : 0 ≤ nz) :
    p ≤ d * c := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have : c = 0 := le_antisymm (by nlinarith) hc
    subst this
    have h1 := hq 1
    have h2 := hq ((p + 1))
    nlinarith
  · subst hd
    have := hq ((c + 1) / (2 * p + 1) * 1)
    by_contra hcon; push Not at hcon
    have hp' : 0 < p := by linarith
    have := hq ((c + 1) / p)
    field_simp at this
    nlinarith
  · have := hq (1 / d)
    field_simp at this
    nlinarith

/-- Step 2: `‖S z‖² ≤ (A+B)⟪S z, z⟫ - A B ‖z‖²`. -/
lemma step2 {φ : ι → E} {A B : ℝ} (h : IsFrame φ A B) (z : E) :
    ‖S φ z‖ ^ 2 ≤ (A + B) * ⟪S φ z, z⟫ - A * B * ‖z‖ ^ 2 := by
  have q : ∀ v, ⟪S φ v, v⟫ = ∑ i, ⟪v, φ i⟫ ^ 2 := by
    intro v; rw [inner_S]; simp [sq]
  set u := S φ z - A • z with hu
  have hSz : S φ z = u + A • z := by rw [hu]; abel
  -- bracket [v,w] = ⟪S v, w⟫ - A ⟪v, w⟫
  have lo : ∀ v, 0 ≤ ⟪S φ v, v⟫ - A * ‖v‖ ^ 2 := fun v => by rw [q]; linarith [(h.2 v).1]
  have hi : ∀ v, ⟪S φ v, v⟫ - A * ‖v‖ ^ 2 ≤ (B - A) * ‖v‖ ^ 2 := fun v => by
    rw [q]; nlinarith [(h.2 v).2]
  have symm : ⟪S φ u, z⟫ = ⟪S φ z, u⟫ := by
    rw [inner_S, inner_S]; exact sum_congr rfl (fun i _ => mul_comm _ _)
  have hzu : ⟪S φ z, u⟫ - A * ⟪z, u⟫ = ‖u‖ ^ 2 := by
    rw [hSz, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have expand : ∀ t : ℝ, ⟪S φ (z - t • u), z - t • u⟫ - A * ‖z - t • u‖ ^ 2 =
      (⟪S φ z, z⟫ - A * ‖z‖ ^ 2) - 2 * t * (⟪S φ z, u⟫ - A * ⟪z, u⟫) + t ^ 2 * (⟪S φ u, u⟫ - A * ‖u‖ ^ 2) := by
    intro t
    have hsub : S φ (z - t • u) = S φ z - t • S φ u := by
      rw [sub_eq_add_neg, S_add, ← neg_smul, S_smul, neg_smul, ← sub_eq_add_neg]
    rw [hsub]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      @norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, symm]
    rw [real_inner_comm u z]
    ring
  have hzz : ⟪S φ z, z⟫ - A * ‖z‖ ^ 2 = ⟪u, z⟫ := by
    rw [hSz, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have key : ‖u‖ ^ 2 ≤ (B - A) * ⟪u, z⟫ := by
    rw [← hzz]
    refine quad_key (sq_nonneg _) (lo z) (fun t => ?_) (hi z) (sq_nonneg _)
    have := lo (z - t • u); rw [expand, hzu] at this
    have := hi u
    nlinarith [sq_nonneg t]
  have hn : ‖S φ z‖ ^ 2 = ‖u‖ ^ 2 + 2 * A * ⟪u, z⟫ + A ^ 2 * ‖z‖ ^ 2 := by
    rw [hSz, norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hi2 : ⟪S φ z, z⟫ = ⟪u, z⟫ + A * ‖z‖ ^ 2 := by linarith
  rw [hn, hi2]; nlinarith

/-- **Main theorem.** For a finite frame with bounds `A ≤ B` (`A > 0`), every partial
frame operator satisfies `‖S_σ x‖ ≤ (A+B)/(2√(AB)) ‖S x‖`. -/
theorem partial_frame_bound [FiniteDimensional ℝ E] {φ : ι → E} {A B : ℝ} (h : IsFrame φ A B)
    (hAB : A ≤ B) (σ : Finset ι) (x : E) :
    ‖Sσ φ σ x‖ ≤ (A + B) / (2 * Real.sqrt (A * B)) * ‖S φ x‖ := by
  have hA := h.1
  have hB : 0 < B := by linarith
  set a := Sσ φ σ x with ha
  obtain ⟨z, hz⟩ := S_surj h a
  -- step 1
  have e1 : ⟪a, z⟫ = ∑ i ∈ σ, ⟪x, φ i⟫ * ⟪z, φ i⟫ := inner_Sσ φ σ x z
  have e2 : ⟪a, x⟫ = ∑ i ∈ σ, ⟪x, φ i⟫ * ⟪x, φ i⟫ := inner_Sσ φ σ x x
  have e3 : ⟪a, z⟫ = ∑ i, ⟪z, φ i⟫ * ⟪z, φ i⟫ := by rw [← hz, inner_S]
  have e4 : ∑ i ∈ σ, ⟪z, φ i⟫ * ⟪z, φ i⟫ ≤ ∑ i, ⟪z, φ i⟫ * ⟪z, φ i⟫ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ σ) (fun i _ _ => mul_self_nonneg _)
  have e5 : 0 ≤ ∑ i ∈ σ, (⟪x, φ i⟫ - ⟪z, φ i⟫) ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
  have e5' : ∑ i ∈ σ, (⟪x, φ i⟫ - ⟪z, φ i⟫) ^ 2 = ∑ i ∈ σ, ⟪x, φ i⟫ * ⟪x, φ i⟫
      - 2 * ∑ i ∈ σ, ⟪x, φ i⟫ * ⟪z, φ i⟫ + ∑ i ∈ σ, ⟪z, φ i⟫ * ⟪z, φ i⟫ := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl (fun i _ => by ring)
  have s1 : ⟪a, z⟫ ≤ ⟪a, x⟫ := by linarith
  have e6 : ⟪a, x⟫ = ⟪S φ x, z⟫ := by
    rw [← hz, inner_S, inner_S]; exact sum_congr rfl (fun i _ => mul_comm _ _)
  have s2 : ⟪a, z⟫ ≤ ‖S φ x‖ * ‖z‖ := by
    have := real_inner_le_norm (S φ x) z; linarith
  -- step 2
  have st := step2 h z
  rw [hz] at st
  have hsq : ‖a‖ ^ 2 ≤ ((A + B) ^ 2 / (4 * (A * B))) * ‖S φ x‖ ^ 2 := by
    have hAB0 : 0 < A * B := mul_pos hA hB
    have : ‖a‖ ^ 2 ≤ (A + B) * (‖S φ x‖ * ‖z‖) - A * B * ‖z‖ ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((A + B) * ‖S φ x‖ - 2 * (A * B) * ‖z‖)]
  have hc : ((A + B) / (2 * Real.sqrt (A * B))) ^ 2 = (A + B) ^ 2 / (4 * (A * B)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [← hc, ← mul_pow] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-! ## Sharpness: a two-vector frame in `ℝ²` -/

noncomputable def φ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 2], !₂[1, -2]]

lemma inner_φ₀ (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, φ₀ 0⟫ = x 0 + 2 * x 1 ∧ ⟪x, φ₀ 1⟫ = x 0 - 2 * x 1 := by
  simp [φ₀, PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma norm_sq_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two]

theorem φ₀_frame : IsFrame φ₀ 2 8 := by
  refine ⟨by norm_num, fun x => ?_⟩
  obtain ⟨h0, h1⟩ := inner_φ₀ x
  simp only [Fin.sum_univ_two, h0, h1, norm_sq_two]
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- the bounds 2 and 8 are optimal -/
theorem φ₀_bounds_optimal :
    (∑ i, ⟪!₂[(1:ℝ), 0], φ₀ i⟫ ^ 2 = 2 * ‖!₂[(1:ℝ), 0]‖ ^ 2) ∧
    (∑ i, ⟪!₂[(0:ℝ), 1], φ₀ i⟫ ^ 2 = 8 * ‖!₂[(0:ℝ), 1]‖ ^ 2) := by
  constructor <;>
  · simp only [Fin.sum_univ_two, (inner_φ₀ _).1, (inner_φ₀ _).2, norm_sq_two]; simp; norm_num

/-- equality in the main theorem: `(A+B)/(2√(AB)) = 5/4` for `A = 2`, `B = 8`. -/
theorem φ₀_sharp :
    ‖Sσ φ₀ {0} !₂[1/4, 1/32]‖ = (2 + 8) / (2 * Real.sqrt (2 * 8)) * ‖S φ₀ !₂[1/4, 1/32]‖ := by
  have hc : (2 + 8 : ℝ) / (2 * Real.sqrt (2 * 8)) = 5 / 4 := by
    rw [show (2 * 8 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [hc]
  have h1 : Sσ φ₀ {0} !₂[1/4, 1/32] = !₂[5/16, 5/8] := by
    ext i; fin_cases i <;> simp [Sσ, φ₀, PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num
  have h2 : S φ₀ !₂[1/4, 1/32] = !₂[1/2, 1/4] := by
    ext i; fin_cases i <;> simp [S, Sσ, φ₀, PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num
  rw [h1, h2, ← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    norm_sq_two, norm_sq_two]
  simp; norm_num

/-- signs: `‖∑ εᵢ ⟪x,φᵢ⟫ φᵢ‖ = √(B/A) ‖S x‖` is attained (ε = (1,-1), x = e₁). -/
theorem φ₀_sign_equality :
    ‖(⟪!₂[(1:ℝ), 0], φ₀ 0⟫ • φ₀ 0 - ⟪!₂[(1:ℝ), 0], φ₀ 1⟫ • φ₀ 1)‖ =
      Real.sqrt (8 / 2) * ‖S φ₀ !₂[1, 0]‖ := by
  have hc : Real.sqrt (8 / 2 : ℝ) = 2 := by
    rw [show (8 / 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hc]
  have h1 : (⟪!₂[(1:ℝ), 0], φ₀ 0⟫ • φ₀ 0 - ⟪!₂[(1:ℝ), 0], φ₀ 1⟫ • φ₀ 1) = !₂[0, 4] := by
    ext i; fin_cases i <;> simp [φ₀, PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num
  have h2 : S φ₀ !₂[1, 0] = !₂[2, 0] := by
    ext i; fin_cases i <;> simp [S, Sσ, φ₀, PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num
  rw [h1, h2, ← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    norm_sq_two, norm_sq_two]
  simp; norm_num
end UC
