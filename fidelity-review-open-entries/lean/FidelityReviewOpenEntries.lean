import Mathlib


/-!
# Liang et al. (2019) fidelity tables: Hilbert–Schmidt pairing, F_N, pinching
-/

open Matrix Complex
open scoped ComplexOrder

namespace FR

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- real Hilbert–Schmidt pairing `Re tr(XY)` -/
noncomputable def hs (X Y : Matrix n n ℂ) : ℝ := (X * Y).trace.re

lemma hs_comm (X Y : Matrix n n ℂ) : hs X Y = hs Y X := by
  unfold hs; rw [Matrix.trace_mul_comm]

lemma hs_add_left (X Y Z : Matrix n n ℂ) : hs (X + Y) Z = hs X Z + hs Y Z := by
  simp [hs, add_mul, Matrix.trace_add]

lemma hs_add_right (X Y Z : Matrix n n ℂ) : hs Z (X + Y) = hs Z X + hs Z Y := by
  simp [hs, mul_add, Matrix.trace_add]

lemma hs_sub_left (X Y Z : Matrix n n ℂ) : hs (X - Y) Z = hs X Z - hs Y Z := by
  simp [hs, sub_mul, Matrix.trace_sub]

lemma hs_sub_right (X Y Z : Matrix n n ℂ) : hs Z (X - Y) = hs Z X - hs Z Y := by
  simp [hs, mul_sub, Matrix.trace_sub]

lemma hs_smul_left (c : ℝ) (X Z : Matrix n n ℂ) : hs (c • X) Z = c * hs X Z := by
  simp [hs, Matrix.trace_smul]

lemma hs_smul_right (c : ℝ) (X Z : Matrix n n ℂ) : hs Z (c • X) = c * hs Z X := by
  simp [hs, Matrix.trace_smul]

lemma hs_self_nonneg {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) : 0 ≤ hs Z Z := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
  rw [hZ.eq, Complex.nonneg_iff] at h
  exact h.1

/-- Cauchy–Schwarz for the Hilbert–Schmidt pairing of Hermitian matrices -/
lemma hs_le {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    hs X Y ≤ Real.sqrt (hs X X) * Real.sqrt (hs Y Y) := by
  have key : ∀ t : ℝ, 0 ≤ hs Y Y * (t * t) + (-2 * hs X Y) * t + hs X X := by
    intro t
    have hW : (X - t • Y).IsHermitian := by
      refine hX.sub ?_
      simp [Matrix.IsHermitian, conjTranspose_smul, hY.eq]
    have h := hs_self_nonneg hW
    simp only [hs_sub_left, hs_sub_right, hs_smul_left, hs_smul_right, hs_comm Y X] at h
    nlinarith [h]
  have hd := discrim_le_zero key
  unfold discrim at hd
  rw [← Real.sqrt_mul (hs_self_nonneg hX)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [hd]

/-- `F_N` (Mendonça et al.; Eq. (2.9) of the review) -/
noncomputable def FN (ρ σ : Matrix n n ℂ) : ℝ :=
  hs ρ σ + Real.sqrt (1 - hs ρ ρ) * Real.sqrt (1 - hs σ σ)

/-- real lemma: `√(u+A)√(v+B) ≥ c + √u√v` when `c ≤ √A√B` -/
lemma real_key {u v A B c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : c ≤ Real.sqrt A * Real.sqrt B) :
    c + Real.sqrt u * Real.sqrt v ≤ Real.sqrt (u + A) * Real.sqrt (v + B) := by
  set su := Real.sqrt u; set sv := Real.sqrt v; set sA := Real.sqrt A; set sB := Real.sqrt B
  have e1 : u + A = su ^ 2 + sA ^ 2 := by rw [Real.sq_sqrt hu, Real.sq_sqrt hA]
  have e2 : v + B = sv ^ 2 + sB ^ 2 := by rw [Real.sq_sqrt hv, Real.sq_sqrt hB]
  rw [e1, e2, show Real.sqrt (su^2+sA^2) * Real.sqrt (sv^2+sB^2) = Real.sqrt ((su^2+sA^2)*(sv^2+sB^2)) from (Real.sqrt_mul (by positivity) _).symm]
  have h0 : 0 ≤ su := Real.sqrt_nonneg _
  have h1 : 0 ≤ sv := Real.sqrt_nonneg _
  have h2 : 0 ≤ sA := Real.sqrt_nonneg _
  have h3 : 0 ≤ sB := Real.sqrt_nonneg _
  have : sA * sB + su * sv ≤ Real.sqrt ((su ^ 2 + sA ^ 2) * (sv ^ 2 + sB ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (su * sB - sA * sv)]
  linarith

/-! ## Pinching (projective measurement without reading the outcome) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- a complete family of orthogonal projections -/
structure Proj (ι n : Type*) [Fintype n] [DecidableEq n] [DecidableEq ι] where
  P : ι → Matrix n n ℂ
  herm : ∀ i, (P i).IsHermitian
  orth : ∀ i j, P i * P j = if i = j then P i else 0

/-- the measurement map `ρ ↦ Σ Πᵢ ρ Πᵢ` -/
noncomputable def pinch (Pm : Proj ι n) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i, Pm.P i * ρ * Pm.P i

lemma pinch_herm (Pm : Proj ι n) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    (pinch Pm ρ).IsHermitian := by
  unfold pinch Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [conjTranspose_mul, conjTranspose_mul, (Pm.herm i).eq, hρ.eq, Matrix.mul_assoc]

end FR


/-! Pinching identities, F_N monotone under measurement, F_N jointly concave. -/

open Matrix Complex
open scoped ComplexOrder

set_option linter.unusedSectionVars false

namespace FR

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma tr_PXPY (Pm : Proj ι n) (i : ι) (X Y : Matrix n n ℂ) :
    (Pm.P i * X * Pm.P i * Y * Pm.P i).trace = (Pm.P i * X * Pm.P i * Y).trace := by
  have hii : Pm.P i * Pm.P i = Pm.P i := by simpa using Pm.orth i i
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hii]

lemma hs_pinch_pinch (Pm : Proj ι n) (X Y : Matrix n n ℂ) :
    hs (pinch Pm X) (pinch Pm Y) = hs (pinch Pm X) Y := by
  unfold hs pinch
  rw [Finset.sum_mul, Finset.sum_mul]
  congr 1
  rw [Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Matrix.trace_sum]
  rw [Finset.sum_eq_single i]
  · rw [show Pm.P i * X * Pm.P i * (Pm.P i * Y * Pm.P i)
        = Pm.P i * X * (Pm.P i * Pm.P i) * Y * Pm.P i by simp only [Matrix.mul_assoc]]
    have hii : Pm.P i * Pm.P i = Pm.P i := by simpa using Pm.orth i i
    rw [hii, tr_PXPY]
  · intro j _ hji
    have : Pm.P i * Pm.P j = 0 := by simpa [Ne.symm hji] using Pm.orth i j
    rw [show Pm.P i * X * Pm.P i * (Pm.P j * Y * Pm.P j)
        = Pm.P i * X * (Pm.P i * Pm.P j) * Y * Pm.P j by simp only [Matrix.mul_assoc], this]
    simp
  · intro h; exact absurd (Finset.mem_univ i) h

lemma hs_pinch_left (Pm : Proj ι n) (X Y : Matrix n n ℂ) :
    hs (pinch Pm X) Y = hs X (pinch Pm Y) := by
  unfold hs pinch
  rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show Pm.P i * X * Pm.P i * Y = Pm.P i * (X * Pm.P i * Y) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **Table 5, F_N, "Projection" column.** `F_N` does not decrease under any
projective measurement (pinching). -/
theorem FN_pinch (Pm : Proj ι n) {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hρ1 : hs ρ ρ ≤ 1) (hσ1 : hs σ σ ≤ 1) :
    FN ρ σ ≤ FN (pinch Pm ρ) (pinch Pm σ) := by
  set a := pinch Pm ρ; set b := pinch Pm σ
  have ha : a.IsHermitian := pinch_herm Pm hρ
  have hb : b.IsHermitian := pinch_herm Pm hσ
  have haa : hs a ρ = hs a a := (hs_pinch_pinch Pm ρ ρ).symm
  have hbb : hs b σ = hs b b := (hs_pinch_pinch Pm σ σ).symm
  have hab : hs a σ = hs a b := (hs_pinch_pinch Pm ρ σ).symm
  have hρb : hs ρ b = hs a b := by rw [← hs_pinch_left]; exact hab
  -- the orthogonal parts
  have hA : hs (ρ - a) (ρ - a) = hs ρ ρ - hs a a := by
    simp only [hs_sub_left, hs_sub_right, hs_comm ρ a, haa]; ring
  have hB : hs (σ - b) (σ - b) = hs σ σ - hs b b := by
    simp only [hs_sub_left, hs_sub_right, hs_comm σ b, hbb]; ring
  have hC : hs (ρ - a) (σ - b) = hs ρ σ - hs a b := by
    simp only [hs_sub_left, hs_sub_right, hab, hρb]; ring
  have hA0 := hs_self_nonneg (hρ.sub ha)
  have hB0 := hs_self_nonneg (hσ.sub hb)
  have hcs := hs_le (hρ.sub ha) (hσ.sub hb)
  have key := real_key (u := 1 - hs ρ ρ) (v := 1 - hs σ σ) (by linarith) (by linarith) hA0 hB0 hcs
  unfold FN
  have e1 : 1 - hs a a = (1 - hs ρ ρ) + hs (ρ - a) (ρ - a) := by rw [hA]; ring
  have e2 : 1 - hs b b = (1 - hs σ σ) + hs (σ - b) (σ - b) := by rw [hB]; ring
  rw [e1, e2]
  linarith [hC]

/-! ## Joint concavity of F_N -/

/-- the quadratic identity `N(pu+qv) = pN(u) + qN(v) - pq N(u - v)` -/
lemma hs_mix (p : ℝ) (u v : Matrix n n ℂ) :
    hs (p • u + (1 - p) • v) (p • u + (1 - p) • v)
      = p * hs u u + (1 - p) * hs v v - p * (1 - p) * hs (u - v) (u - v) := by
  simp only [hs_add_left, hs_add_right, hs_sub_left, hs_sub_right, hs_smul_left, hs_smul_right,
    hs_comm v u]
  ring

/-- the AM-GM bracket -/
noncomputable def Br (l : ℝ) (x y : Matrix n n ℂ) : ℝ :=
  hs x y + l / 2 * (1 - hs x x) + 1 / (2 * l) * (1 - hs y y)

lemma Br_eq (l : ℝ) (hl : 0 < l) (x y : Matrix n n ℂ) :
    Br l x y = l / 2 + 1 / (2 * l) - 1 / (2 * l) * hs (l • x - y) (l • x - y) := by
  unfold Br
  simp only [hs_sub_left, hs_sub_right, hs_smul_left, hs_smul_right, hs_comm y x]
  field_simp
  ring

lemma FN_le_Br {l : ℝ} (hl : 0 < l) {x y : Matrix n n ℂ} (hx : hs x x ≤ 1) (hy : hs y y ≤ 1) :
    FN x y ≤ Br l x y := by
  unfold FN Br
  set s := Real.sqrt (1 - hs x x); set t := Real.sqrt (1 - hs y y)
  have hs2 : s ^ 2 = 1 - hs x x := Real.sq_sqrt (by linarith)
  have ht2 : t ^ 2 = 1 - hs y y := Real.sq_sqrt (by linarith)
  rw [← hs2, ← ht2]
  have : s * t ≤ l / 2 * s ^ 2 + 1 / (2 * l) * t ^ 2 := by
    have h := sq_nonneg (l * s - t)
    have : l / 2 * s ^ 2 + 1 / (2 * l) * t ^ 2 - s * t = (l * s - t) ^ 2 / (2 * l) := by
      field_simp; ring
    have : 0 ≤ (l * s - t) ^ 2 / (2 * l) := by positivity
    linarith
  linarith

lemma Br_concave {l : ℝ} (hl : 0 < l) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x1 x2 y1 y2 : Matrix n n ℂ} (hx1 : x1.IsHermitian) (hx2 : x2.IsHermitian)
    (hy1 : y1.IsHermitian) (hy2 : y2.IsHermitian) :
    p * Br l x1 y1 + (1 - p) * Br l x2 y2
      ≤ Br l (p • x1 + (1 - p) • x2) (p • y1 + (1 - p) • y2) := by
  rw [Br_eq l hl, Br_eq l hl, Br_eq l hl]
  have e : l • (p • x1 + (1 - p) • x2) - (p • y1 + (1 - p) • y2)
      = p • (l • x1 - y1) + (1 - p) • (l • x2 - y2) := by module
  rw [e, hs_mix]
  have hW : ((l • x1 - y1) - (l • x2 - y2)).IsHermitian := by
    have h1 : (l • x1).IsHermitian := by simp [Matrix.IsHermitian, conjTranspose_smul, hx1.eq]
    have h2 : (l • x2).IsHermitian := by simp [Matrix.IsHermitian, conjTranspose_smul, hx2.eq]
    exact (h1.sub hy1).sub (h2.sub hy2)
  have h0 := hs_self_nonneg hW
  have : 0 ≤ 1 / (2 * l) * (p * (1 - p) * hs ((l • x1 - y1) - (l • x2 - y2))
      ((l • x1 - y1) - (l • x2 - y2))) := by
    apply mul_nonneg (by positivity)
    exact mul_nonneg (mul_nonneg hp0 (by linarith)) h0
  nlinarith [this]

/-- for every ε there is a bracket within ε of `F_N` -/
lemma Br_close {x y : Matrix n n ℂ} (hx : hs x x ≤ 1) (hy : hs y y ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ l > 0, Br l x y ≤ FN x y + ε := by
  set s := Real.sqrt (1 - hs x x) with hsdef
  set t := Real.sqrt (1 - hs y y) with htdef
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs2 : 1 - hs x x = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have ht2 : 1 - hs y y = t ^ 2 := (Real.sq_sqrt (by linarith)).symm
  set δ := 2 * ε / (s + t + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨(t + δ) / (s + δ), by positivity, ?_⟩
  unfold Br FN
  rw [← hsdef, ← htdef, hs2, ht2]
  have k1 : (t + δ) / (s + δ) / 2 * s ^ 2 ≤ (t + δ) * s / 2 := by
    rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : s ^ 2 ≤ s * (s + δ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ (t + δ) * 2 by positivity)]
  have k2 : 1 / (2 * ((t + δ) / (s + δ))) * t ^ 2 ≤ t * (s + δ) / 2 := by
    rw [show 1 / (2 * ((t + δ) / (s + δ))) * t ^ 2 = (s + δ) * t ^ 2 / (2 * (t + δ)) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : t ^ 2 ≤ t * (t + δ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ (s + δ) * 2 by positivity)]
  have k3 : δ * (s + t) / 2 ≤ ε := by
    rw [hδ]
    rw [div_le_iff₀ (by norm_num)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [k1, k2, k3]

lemma hs_mix_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {x1 x2 : Matrix n n ℂ}
    (h1 : x1.IsHermitian) (h2 : x2.IsHermitian) (hx1 : hs x1 x1 ≤ 1) (hx2 : hs x2 x2 ≤ 1) :
    hs (p • x1 + (1 - p) • x2) (p • x1 + (1 - p) • x2) ≤ 1 := by
  rw [hs_mix]
  have := hs_self_nonneg (h1.sub h2)
  nlinarith [mul_nonneg (mul_nonneg hp0 (by linarith : (0:ℝ) ≤ 1 - p)) this]

lemma herm_mix (p : ℝ) {x1 x2 : Matrix n n ℂ} (h1 : x1.IsHermitian) (h2 : x2.IsHermitian) :
    (p • x1 + (1 - p) • x2).IsHermitian := by
  refine IsHermitian.add ?_ ?_ <;> simp [Matrix.IsHermitian, conjTranspose_smul, h1.eq, h2.eq]

/-- `F_N` is jointly concave (the review's Table 3, ref. [20]); proved here from scratch. -/
theorem FN_jointly_concave {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x1 x2 y1 y2 : Matrix n n ℂ} (hx1 : x1.IsHermitian) (hx2 : x2.IsHermitian)
    (hy1 : y1.IsHermitian) (hy2 : y2.IsHermitian)
    (nx1 : hs x1 x1 ≤ 1) (nx2 : hs x2 x2 ≤ 1) (ny1 : hs y1 y1 ≤ 1) (ny2 : hs y2 y2 ≤ 1) :
    p * FN x1 y1 + (1 - p) * FN x2 y2
      ≤ FN (p • x1 + (1 - p) • x2) (p • y1 + (1 - p) • y2) := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨l, hl, hB⟩ := Br_close (hs_mix_le_one hp0 hp1 hx1 hx2 nx1 nx2)
    (hs_mix_le_one hp0 hp1 hy1 hy2 ny1 ny2) (half_pos hε)
  have c := Br_concave hl hp0 hp1 hx1 hx2 hy1 hy2
  have f1 := FN_le_Br hl nx1 ny1
  have f2 := FN_le_Br hl nx2 ny2
  nlinarith [mul_le_mul_of_nonneg_left f1 hp0, mul_le_mul_of_nonneg_left f2 (by linarith : (0:ℝ) ≤ 1 - p)]

end FR


/-! Density matrices, `F_C`, its concavity and measurement monotonicity, and the half-angle
identity `F_C = cos²(φ/2)` with both metric statements. -/

open Matrix Complex InnerProductGeometry
open scoped ComplexOrder

set_option linter.unusedSectionVars false

namespace FR

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- density matrices -/
def IsDensity (ρ : Matrix n n ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

lemma trace_conj_unitary (U X : Matrix n n ℂ) (hU : star U * U = 1) :
    (U * X * star U).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma purity_le_one {ρ : Matrix n n ℂ} (h : IsDensity ρ) : hs ρ ρ ≤ 1 := by
  have hH := h.1.isHermitian
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues) with hD
  have hρ : ρ = U * D * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have htr : (ρ * ρ).trace = (D * D).trace := by
    rw [hρ]
    rw [show U * D * star U * (U * D * star U) = U * (D * (star U * U) * D) * star U by
      simp only [Matrix.mul_assoc]]
    rw [trace_conj_unitary _ _ hUU, hUU, Matrix.mul_one]
  have hsum : ∑ i, hH.eigenvalues i = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [h.2] at this
    have := congrArg Complex.re this
    simpa using this.symm
  have hnn := h.1.eigenvalues_nonneg
  have hle : ∀ i, hH.eigenvalues i ≤ 1 := by
    intro i
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  unfold hs
  rw [htr, hD, diagonal_mul_diagonal, trace_diagonal]
  simp only [Function.comp_apply, Complex.re_sum]
  calc ∑ i, ((hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ)).re
      = ∑ i, hH.eigenvalues i * hH.eigenvalues i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [← Complex.ofReal_mul]
    _ ≤ ∑ i, hH.eigenvalues i := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        nlinarith [hnn i, hle i]
    _ = 1 := hsum

lemma IsDensity.herm {ρ : Matrix n n ℂ} (h : IsDensity ρ) : ρ.IsHermitian := h.1.isHermitian

lemma IsDensity.mix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ1 ρ2 : Matrix n n ℂ}
    (h1 : IsDensity ρ1) (h2 : IsDensity ρ2) : IsDensity (p • ρ1 + (1 - p) • ρ2) := by
  refine ⟨(h1.1.smul hp0).add (h2.1.smul (by linarith)), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h1.2, h2.2]
  simp

/-- the dimension as a real number -/
noncomputable def dim (n : Type*) [Fintype n] : ℝ := (Fintype.card n : ℝ)

/-- `α = (1 - r)/2` with `r = 1/(d-1)` -/
noncomputable def alpha (n : Type*) [Fintype n] : ℝ := (1 - 1 / (dim n - 1)) / 2

/-- `F_C` (Chen et al.; Eq. (2.8) of the review) -/
noncomputable def FC (ρ σ : Matrix n n ℂ) : ℝ :=
  (1 - 1 / (dim n - 1)) / 2 + (1 + 1 / (dim n - 1)) / 2 * FN ρ σ

variable (hd : 2 ≤ Fintype.card n)

lemma dim_ge (hd : 2 ≤ Fintype.card n) : 2 ≤ dim n := by
  unfold dim; exact_mod_cast hd

/-- **Table 3, F_C, both columns.** `F_C` is jointly (hence separately) concave on density
matrices. -/
theorem FC_jointly_concave (hd : 2 ≤ Fintype.card n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x1 x2 y1 y2 : Matrix n n ℂ} (hx1 : IsDensity x1) (hx2 : IsDensity x2)
    (hy1 : IsDensity y1) (hy2 : IsDensity y2) :
    p * FC x1 y1 + (1 - p) * FC x2 y2
      ≤ FC (p • x1 + (1 - p) • x2) (p • y1 + (1 - p) • y2) := by
  have h := FN_jointly_concave hp0 hp1 hx1.herm hx2.herm hy1.herm hy2.herm
    (purity_le_one hx1) (purity_le_one hx2) (purity_le_one hy1) (purity_le_one hy2)
  have hd2 := dim_ge hd
  have hc : 0 ≤ (1 + 1 / (dim n - 1)) / 2 := by
    have : 0 < 1 / (dim n - 1) := by apply div_pos one_pos; linarith
    linarith
  unfold FC
  nlinarith [mul_le_mul_of_nonneg_left h hc]

/-- separate concavity (first argument; the second follows by symmetry) -/
theorem FC_concave_left (hd : 2 ≤ Fintype.card n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x1 x2 y : Matrix n n ℂ} (hx1 : IsDensity x1) (hx2 : IsDensity x2) (hy : IsDensity y) :
    p * FC x1 y + (1 - p) * FC x2 y ≤ FC (p • x1 + (1 - p) • x2) y := by
  have := FC_jointly_concave hd hp0 hp1 hx1 hx2 hy hy
  rwa [show p • y + (1 - p) • y = y by module] at this

/-- **Table 5, F_C, "Projection" column.** -/
theorem FC_pinch (hd : 2 ≤ Fintype.card n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Pm : Proj ι n) {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    FC ρ σ ≤ FC (pinch Pm ρ) (pinch Pm σ) := by
  have h := FN_pinch Pm hρ.herm hσ.herm (purity_le_one hρ) (purity_le_one hσ)
  have hd2 := dim_ge hd
  have hc : 0 ≤ (1 + 1 / (dim n - 1)) / 2 := by
    have : 0 < 1 / (dim n - 1) := by apply div_pos one_pos; linarith
    linarith
  unfold FC
  nlinarith [mul_le_mul_of_nonneg_left h hc]

/-! ## The half-angle identity -/

/-- real and imaginary parts of the entries -/
noncomputable def vecf (X : Matrix n n ℂ) : n × n × Bool → ℝ :=
  fun k => if k.2.2 then (X k.1 k.2.1).re else (X k.1 k.2.1).im

lemma sum_vecf (X Y : Matrix n n ℂ) (hY : Y.IsHermitian) :
    ∑ k, vecf X k * vecf Y k = hs X Y := by
  unfold hs vecf
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.mul_apply, Matrix.diag, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hji : Y j i = star (Y i j) := (hY.apply j i).symm
  rw [hji, Fintype.sum_bool]
  simp [Complex.mul_re]

/-- the unit vector `u(ρ) = (ρ - I/d, √(1 - tr ρ²)) / √(1 - 1/d)` -/
noncomputable def uvec (ρ : Matrix n n ℂ) : EuclideanSpace ℝ (Option (n × n × Bool)) :=
  WithLp.toLp 2 (fun k => (Real.sqrt (1 - 1 / dim n))⁻¹ *
    (Option.elim k (Real.sqrt (1 - hs ρ ρ)) (vecf (ρ - (1 / dim n : ℝ) • (1 : Matrix n n ℂ)))))

lemma hs_one_left (σ : Matrix n n ℂ) (hσ : IsDensity σ) : hs 1 σ = 1 := by
  simp [hs, hσ.2]

lemma hs_one_one : hs (1 : Matrix n n ℂ) 1 = dim n := by
  simp [hs, dim]

lemma inner_uvec (hd : 2 ≤ Fintype.card n) {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) :
    inner ℝ (uvec ρ) (uvec σ) = (FN ρ σ - 1 / dim n) / (1 - 1 / dim n) := by
  have hd2 := dim_ge hd
  have hm : 0 < 1 - 1 / dim n := by
    have : 1 / dim n ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2
    linarith
  have hI : (1 : Matrix n n ℂ).IsHermitian := isHermitian_one
  have hσI : (σ - (1 / dim n : ℝ) • (1 : Matrix n n ℂ)).IsHermitian := by
    refine hσ.herm.sub ?_
    simp [Matrix.IsHermitian, conjTranspose_smul]
  simp only [uvec, PiLp.inner_apply, Fintype.sum_option, Option.elim, RCLike.inner_apply,
    conj_trivial]
  have hsum := sum_vecf (ρ - (1 / dim n : ℝ) • (1 : Matrix n n ℂ))
    (σ - (1 / dim n : ℝ) • (1 : Matrix n n ℂ)) hσI
  have hhs : hs (ρ - (1 / dim n : ℝ) • (1 : Matrix n n ℂ))
      (σ - (1 / dim n : ℝ) • (1 : Matrix n n ℂ)) = hs ρ σ - 1 / dim n := by
    simp only [hs_sub_left, hs_sub_right, hs_smul_left, hs_smul_right, hs_one_one,
      hs_one_left σ hσ, hs_comm ρ 1, hs_one_left ρ hρ]
    field_simp
    ring
  set c := (Real.sqrt (1 - 1 / dim n))⁻¹
  have hc2 : c * c = 1 / (1 - 1 / dim n) := by
    rw [← mul_inv, Real.mul_self_sqrt hm.le]; simp only [one_div]
  have e : ∑ x, c * vecf (σ - (1 / dim n : ℝ) • (1 : Matrix n n ℂ)) x *
      (c * vecf (ρ - (1 / dim n : ℝ) • (1 : Matrix n n ℂ)) x)
      = c * c * ∑ x, vecf (ρ - (1 / dim n : ℝ) • (1 : Matrix n n ℂ)) x *
        vecf (σ - (1 / dim n : ℝ) • (1 : Matrix n n ℂ)) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_); ring
  rw [e, hsum, hhs]
  unfold FN
  have : c * Real.sqrt (1 - hs σ σ) * (c * Real.sqrt (1 - hs ρ ρ))
      = c * c * (Real.sqrt (1 - hs ρ ρ) * Real.sqrt (1 - hs σ σ)) := by ring
  rw [this, hc2]
  field_simp
  ring

end FR


/-! `F_C = cos²(φ/2)` and the two metrics of Table 6 (row F_C). -/

open Matrix Complex InnerProductGeometry Real
open scoped ComplexOrder

set_option linter.unusedSectionVars false

namespace FR

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma FN_self {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) : FN ρ ρ = 1 := by
  unfold FN
  rw [Real.mul_self_sqrt (by linarith [purity_le_one hρ])]; ring

lemma hm_pos (hd : 2 ≤ Fintype.card n) : 0 < 1 - 1 / dim n := by
  have hd2 := dim_ge hd
  have : 1 / dim n ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2
  linarith

lemma norm_uvec (hd : 2 ≤ Fintype.card n) {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) :
    ‖uvec ρ‖ = 1 := by
  have h := inner_uvec hd hρ hρ
  rw [FN_self hρ, div_self (hm_pos hd).ne', real_inner_self_eq_norm_sq] at h
  have h0 := norm_nonneg (uvec ρ)
  nlinarith [h]

/-- the angle between the two unit vectors -/
noncomputable def phi (ρ σ : Matrix n n ℂ) : ℝ := angle (uvec ρ) (uvec σ)

lemma cos_phi (hd : 2 ≤ Fintype.card n) {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) : Real.cos (phi ρ σ) = inner ℝ (uvec ρ) (uvec σ) := by
  unfold phi
  rw [cos_angle, norm_uvec hd hρ, norm_uvec hd hσ]; simp

lemma phi_nonneg (ρ σ : Matrix n n ℂ) : 0 ≤ phi ρ σ := angle_nonneg _ _
lemma phi_le_pi (ρ σ : Matrix n n ℂ) : phi ρ σ ≤ π := angle_le_pi _ _

/-- **The half-angle identity.** `F_C(ρ,σ) = (1 + cos φ)/2`. -/
theorem FC_eq (hd : 2 ≤ Fintype.card n) {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) : FC ρ σ = (1 + Real.cos (phi ρ σ)) / 2 := by
  rw [cos_phi hd hρ hσ, inner_uvec hd hρ hσ]
  have hd2 := dim_ge hd
  unfold FC
  have h1 : dim n - 1 ≠ 0 := by linarith
  have h2 : dim n ≠ 0 := by linarith
  have h3 : 1 - 1 / dim n ≠ 0 := (hm_pos hd).ne'
  field_simp
  ring

/-- `√F_C = cos(φ/2)` -/
theorem sqrt_FC (hd : 2 ≤ Fintype.card n) {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) : Real.sqrt (FC ρ σ) = Real.cos (phi ρ σ / 2) := by
  rw [FC_eq hd hρ hσ, Real.cos_half (by linarith [phi_nonneg ρ σ, Real.pi_pos]) (phi_le_pi ρ σ)]

/-- the modified Bures angle of `F_C` -/
noncomputable def DC (ρ σ : Matrix n n ℂ) : ℝ := Real.arccos (Real.sqrt (FC ρ σ))

theorem DC_eq (hd : 2 ≤ Fintype.card n) {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) : DC ρ σ = phi ρ σ / 2 := by
  unfold DC
  rw [sqrt_FC hd hρ hσ, Real.arccos_cos (by linarith [phi_nonneg ρ σ])
    (by linarith [phi_le_pi ρ σ, Real.pi_pos])]

lemma uvec_ne_zero (hd : 2 ≤ Fintype.card n) {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) :
    uvec ρ ≠ 0 := by
  intro h; have := norm_uvec hd hρ; rw [h, norm_zero] at this; norm_num at this

lemma eq_of_uvec_eq {ρ σ : Matrix n n ℂ} (h : uvec ρ = uvec σ) (hd : 2 ≤ Fintype.card n) :
    ρ = σ := by
  have hc : (Real.sqrt (1 - 1 / dim n))⁻¹ ≠ 0 := by
    have := Real.sqrt_pos.2 (hm_pos hd); positivity
  ext i j
  have hre := congrArg (fun x => x.ofLp (some (i, j, true))) h
  have him := congrArg (fun x => x.ofLp (some (i, j, false))) h
  simp only [uvec, Option.elim, vecf, ite_true] at hre him
  simp only [Bool.false_eq_true, ite_false] at him
  have hre' := mul_left_cancel₀ hc hre
  have him' := mul_left_cancel₀ hc him
  apply Complex.ext
  · simpa using hre'
  · simpa using him'

lemma phi_eq_zero_iff (hd : 2 ≤ Fintype.card n) {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) : phi ρ σ = 0 ↔ ρ = σ := by
  constructor
  · intro h
    obtain ⟨_, r, hr, he⟩ := (angle_eq_zero_iff).1 h
    have hn := congrArg norm he
    rw [norm_uvec hd hσ, norm_smul, norm_uvec hd hρ, Real.norm_eq_abs, abs_of_pos hr] at hn
    have : r = 1 := by linarith
    rw [this, one_smul] at he
    exact eq_of_uvec_eq he.symm hd
  · rintro rfl; exact angle_self (uvec_ne_zero hd hρ)

/-- **Table 6, F_C, column arccos[√F]: a metric on density matrices.** -/
theorem DC_metric (hd : 2 ≤ Fintype.card n) {ρ σ τ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) (hτ : IsDensity τ) :
    0 ≤ DC ρ σ ∧ DC ρ σ = DC σ ρ ∧ (DC ρ σ = 0 ↔ ρ = σ) ∧ DC ρ σ ≤ DC ρ τ + DC τ σ := by
  rw [DC_eq hd hρ hσ, DC_eq hd hσ hρ, DC_eq hd hρ hτ, DC_eq hd hτ hσ]
  refine ⟨by linarith [phi_nonneg ρ σ], by unfold phi; rw [angle_comm], ?_, ?_⟩
  · rw [← phi_eq_zero_iff hd hρ hσ]; constructor <;> intro h <;> linarith
  · have := angle_le_angle_add_angle (uvec ρ) (uvec τ) (uvec σ)
    unfold phi; linarith

/-- the modified Bures distance of `F_C` -/
noncomputable def DC2 (ρ σ : Matrix n n ℂ) : ℝ := Real.sqrt (1 - Real.sqrt (FC ρ σ))

lemma one_sub_cos_half (x : ℝ) : 1 - Real.cos (x / 2) = 2 * Real.sin (x / 4) ^ 2 := by
  have h := Real.cos_sq (x / 4)
  have h2 := Real.sin_sq_add_cos_sq (x / 4)
  rw [show 2 * (x / 4) = x / 2 by ring] at h
  linarith

theorem DC2_eq (hd : 2 ≤ Fintype.card n) {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) : DC2 ρ σ = Real.sqrt 2 * Real.sin (phi ρ σ / 4) := by
  unfold DC2
  rw [sqrt_FC hd hρ hσ, one_sub_cos_half, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [phi_nonneg ρ σ])
      (by linarith [phi_le_pi ρ σ, Real.pi_pos]))]

lemma sin_quarter_sub {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbp : b ≤ π)
    (hcp : c ≤ π) (habc : a ≤ b + c) : Real.sin (a / 4) ≤ Real.sin (b / 4) + Real.sin (c / 4) := by
  have h1 : Real.sin (a / 4) ≤ Real.sin ((b + c) / 4) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have h2 : Real.sin ((b + c) / 4) = Real.sin (b / 4) * Real.cos (c / 4)
      + Real.cos (b / 4) * Real.sin (c / 4) := by
    rw [show (b + c) / 4 = b / 4 + c / 4 by ring, Real.sin_add]
  have sb : 0 ≤ Real.sin (b / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have sc : 0 ≤ Real.sin (c / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have cb := Real.cos_le_one (b / 4)
  have cc := Real.cos_le_one (c / 4)
  nlinarith [mul_le_mul_of_nonneg_left cc sb, mul_le_mul_of_nonneg_right cb sc]

/-- **Table 6, F_C, column √(1-√F): a metric on density matrices.** -/
theorem DC2_metric (hd : 2 ≤ Fintype.card n) {ρ σ τ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) (hτ : IsDensity τ) :
    0 ≤ DC2 ρ σ ∧ DC2 ρ σ = DC2 σ ρ ∧ (DC2 ρ σ = 0 ↔ ρ = σ) ∧ DC2 ρ σ ≤ DC2 ρ τ + DC2 τ σ := by
  refine ⟨Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · rw [DC2_eq hd hρ hσ, DC2_eq hd hσ hρ]; unfold phi; rw [angle_comm]
  · rw [DC2_eq hd hρ hσ, ← phi_eq_zero_iff hd hρ hσ]
    have hp0 := phi_nonneg ρ σ; have hpp := phi_le_pi ρ σ
    have hs2 : (0:ℝ) < Real.sqrt 2 := by positivity
    constructor
    · intro h
      have hs : Real.sin (phi ρ σ / 4) = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · linarith
        · exact h
      by_contra hne
      have hpos : 0 < phi ρ σ := lt_of_le_of_ne hp0 (Ne.symm hne)
      have := Real.sin_pos_of_pos_of_lt_pi (show 0 < phi ρ σ / 4 by linarith)
        (by linarith [Real.pi_pos])
      linarith
    · intro h; rw [h]; simp
  · rw [DC2_eq hd hρ hσ, DC2_eq hd hρ hτ, DC2_eq hd hτ hσ]
    have := angle_le_angle_add_angle (uvec ρ) (uvec τ) (uvec σ)
    have k := sin_quarter_sub (phi_nonneg ρ σ) (phi_nonneg ρ τ) (phi_nonneg τ σ)
      (phi_le_pi ρ τ) (phi_le_pi τ σ) (by unfold phi; linarith)
    have hs2 : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left k hs2]

end FR


/-! `F_A = [tr(√ρ√σ)]²`: separate concavity (Table 3) and the arccos metric (Table 6). -/

open Matrix Complex InnerProductGeometry
open scoped MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false

namespace FR

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_mul_psd_nonneg {X D : Matrix n n ℂ} (hX : X.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ (X * D).trace.re := by
  set s := CFC.sqrt X
  have hs : s * s = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hsh : sᴴ = s := (CFC.sqrt_nonneg X).posSemidef.isHermitian.eq
  have ht : (X * D).trace = (sᴴ * D * s).trace := by
    rw [← hs, hsh, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h0 := (hD.conjTranspose_mul_mul_same s).trace_nonneg
  rw [Complex.nonneg_iff] at h0
  rw [ht]; exact h0.1

lemma sqrt_mono {a b : Matrix n n ℂ} (hab : a ≤ b) : CFC.sqrt a ≤ CFC.sqrt b := by
  open scoped Matrix.Norms.L2Operator in
  exact CFC.sqrt_le_sqrt a b hab

lemma sqrt_rsmul {a : Matrix n n ℂ} (ha : a.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c • a) = Real.sqrt c • CFC.sqrt a := by
  apply CFC.sqrt_unique
  · rw [smul_mul_smul, CFC.sqrt_mul_sqrt_self a ha.nonneg, Real.mul_self_sqrt hc]
  · exact ((CFC.sqrt_nonneg a).posSemidef.smul (Real.sqrt_nonneg c)).nonneg

lemma sqrt_psd (a : Matrix n n ℂ) : (CFC.sqrt a).PosSemidef := (CFC.sqrt_nonneg a).posSemidef

/-- `a√X + b√Y ≤ √(X+Y)` whenever `a, b ≥ 0` and `a² + b² = 1` -/
lemma sqrt_comb {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * a + b * b = 1) :
    a • CFC.sqrt X + b • CFC.sqrt Y ≤ CFC.sqrt (X + Y) := by
  set P := CFC.sqrt X; set Q := CFC.sqrt Y
  have hP : P * P = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hQ : Q * Q = Y := CFC.sqrt_mul_sqrt_self Y hY.nonneg
  have hPh : Pᴴ = P := (sqrt_psd X).isHermitian.eq
  have hQh : Qᴴ = Q := (sqrt_psd Y).isHermitian.eq
  set T := a • P + b • Q
  have hT : T.PosSemidef := ((sqrt_psd X).smul ha).add ((sqrt_psd Y).smul hb)
  set W := b • P - a • Q
  have hWh : Wᴴ = W := by simp [W, conjTranspose_smul, hPh, hQh]
  have hdiff : X + Y - T * T = W * W := by
    simp only [T, W, add_mul, mul_add, sub_mul, mul_sub, smul_mul_smul, hP, hQ]
    have e : X + Y = (a * a + b * b) • (X + Y) := by rw [hab, one_smul]
    rw [e]
    module
  have hTT : T * T ≤ X + Y := by
    rw [Matrix.le_iff, hdiff]
    have := posSemidef_conjTranspose_mul_self W
    rwa [hWh] at this
  have hsq : CFC.sqrt (T * T) = T := CFC.sqrt_unique rfl hT.nonneg
  calc T = CFC.sqrt (T * T) := hsq.symm
    _ ≤ CFC.sqrt (X + Y) := sqrt_mono hTT

/-- `g(X) = Re tr(√X √σ)` -/
noncomputable def gA (σ X : Matrix n n ℂ) : ℝ := (CFC.sqrt X * CFC.sqrt σ).trace.re

lemma gA_nonneg (σ X : Matrix n n ℂ) : 0 ≤ gA σ X :=
  trace_mul_psd_nonneg (sqrt_psd X) (sqrt_psd σ)

lemma gA_comb (σ : Matrix n n ℂ) {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * a + b * b = 1) :
    a * gA σ X + b * gA σ Y ≤ gA σ (X + Y) := by
  have h := sqrt_comb hX hY ha hb hab
  rw [Matrix.le_iff] at h
  have := trace_mul_psd_nonneg h (sqrt_psd σ)
  unfold gA
  simp only [sub_mul, add_mul, Matrix.trace_sub, Matrix.trace_add, smul_mul_assoc,
    Matrix.trace_smul, Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    at this
  linarith

/-- superadditivity of `g²` -/
lemma gA_sq_superadd (σ : Matrix n n ℂ) {X Y : Matrix n n ℂ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : gA σ X ^ 2 + gA σ Y ^ 2 ≤ gA σ (X + Y) ^ 2 := by
  set u := gA σ X; set v := gA σ Y
  have hu := gA_nonneg σ X; have hv := gA_nonneg σ Y
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with h0 | hpos
  · rw [← h0]; positivity
  set S := Real.sqrt (u ^ 2 + v ^ 2)
  have hS : 0 < S := Real.sqrt_pos.2 hpos
  have hS2 : S ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hpos.le
  have h := gA_comb σ hX hY (a := u / S) (b := v / S) (by positivity) (by positivity)
    (by field_simp; linarith [hS2])
  have : S ≤ gA σ (X + Y) := by
    have e : u / S * u + v / S * v = S := by
      field_simp; nlinarith [hS2]
    linarith
  nlinarith [this]

lemma gA_smul (σ : Matrix n n ℂ) {X : Matrix n n ℂ} (hX : X.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    gA σ (c • X) = Real.sqrt c * gA σ X := by
  unfold gA
  rw [sqrt_rsmul hX hc, smul_mul_assoc, Matrix.trace_smul]
  simp [Complex.real_smul]

/-- `F_A(ρ,σ) = [Re tr(√ρ √σ)]²` (the trace is real and nonnegative) -/
noncomputable def FA (ρ σ : Matrix n n ℂ) : ℝ := ((CFC.sqrt ρ * CFC.sqrt σ).trace.re) ^ 2

lemma FA_comm (ρ σ : Matrix n n ℂ) : FA ρ σ = FA σ ρ := by
  unfold FA; rw [Matrix.trace_mul_comm]

/-- **Table 3, F_A, "Separate" column.** `F_A` is concave in its first argument (and, by
symmetry, in its second), on all positive semidefinite matrices. -/
theorem FA_concave_left {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ1 ρ2 σ : Matrix n n ℂ}
    (h1 : ρ1.PosSemidef) (h2 : ρ2.PosSemidef) :
    p * FA ρ1 σ + (1 - p) * FA ρ2 σ ≤ FA (p • ρ1 + (1 - p) • ρ2) σ := by
  have hq : 0 ≤ 1 - p := by linarith
  have key := gA_sq_superadd σ (h1.smul hp0) (h2.smul hq)
  rw [gA_smul σ h1 hp0, gA_smul σ h2 hq, mul_pow, mul_pow, Real.sq_sqrt hp0,
    Real.sq_sqrt hq] at key
  unfold FA; unfold gA at key; exact key

theorem FA_concave_right {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ σ1 σ2 : Matrix n n ℂ}
    (h1 : σ1.PosSemidef) (h2 : σ2.PosSemidef) :
    p * FA ρ σ1 + (1 - p) * FA ρ σ2 ≤ FA ρ (p • σ1 + (1 - p) • σ2) := by
  rw [FA_comm ρ σ1, FA_comm ρ σ2, FA_comm ρ]; exact FA_concave_left hp0 hp1 h1 h2

/-! ## The arccos metric for `F_A` -/

/-- entries of a matrix as a real Euclidean vector -/
noncomputable def wvec (X : Matrix n n ℂ) : EuclideanSpace ℝ (n × n × Bool) :=
  WithLp.toLp 2 (vecf X)

lemma inner_wvec (X : Matrix n n ℂ) {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    inner ℝ (wvec X) (wvec Y) = hs X Y := by
  rw [← sum_vecf X Y hY]
  simp only [wvec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

lemma norm_wvec_sqrt {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) : ‖wvec (CFC.sqrt ρ)‖ = 1 := by
  have h := inner_wvec (CFC.sqrt ρ) (sqrt_psd ρ).isHermitian
  rw [real_inner_self_eq_norm_sq] at h
  unfold hs at h
  rw [CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg, hρ.2] at h
  simp at h
  have := norm_nonneg (wvec (CFC.sqrt ρ))
  rcases h with h | h
  · exact h
  · linarith

/-- the modified Bures angle of `F_A` -/
noncomputable def DA (ρ σ : Matrix n n ℂ) : ℝ := Real.arccos (Real.sqrt (FA ρ σ))

theorem DA_eq {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    DA ρ σ = angle (wvec (CFC.sqrt ρ)) (wvec (CFC.sqrt σ)) := by
  unfold DA FA angle
  rw [Real.sqrt_sq (trace_mul_psd_nonneg (sqrt_psd ρ) (sqrt_psd σ)),
    inner_wvec _ (sqrt_psd σ).isHermitian, norm_wvec_sqrt hρ, norm_wvec_sqrt hσ]
  simp [hs]

lemma eq_of_wvec_eq {X Y : Matrix n n ℂ} (h : wvec X = wvec Y) : X = Y := by
  ext i j
  have hre := congrArg (fun x => x.ofLp (i, j, true)) h
  have him := congrArg (fun x => x.ofLp (i, j, false)) h
  simp only [wvec, vecf, ite_true, Bool.false_eq_true, ite_false] at hre him
  exact Complex.ext hre him

/-- **Table 6, F_A, column arccos[√F]: a metric on density matrices.** -/
theorem DA_metric {ρ σ τ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hτ : IsDensity τ) :
    0 ≤ DA ρ σ ∧ DA ρ σ = DA σ ρ ∧ (DA ρ σ = 0 ↔ ρ = σ) ∧ DA ρ σ ≤ DA ρ τ + DA τ σ := by
  rw [DA_eq hρ hσ, DA_eq hσ hρ, DA_eq hρ hτ, DA_eq hτ hσ]
  refine ⟨angle_nonneg _ _, angle_comm _ _, ?_, angle_le_angle_add_angle _ _ _⟩
  constructor
  · intro h
    obtain ⟨_, r, hr, he⟩ := (angle_eq_zero_iff).1 h
    have hn := congrArg norm he
    rw [norm_wvec_sqrt hσ, norm_smul, norm_wvec_sqrt hρ, Real.norm_eq_abs, abs_of_pos hr] at hn
    have : r = 1 := by linarith
    rw [this, one_smul] at he
    have hs := eq_of_wvec_eq he
    rw [← CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg, ← CFC.sqrt_mul_sqrt_self σ hσ.1.nonneg, hs]
  · rintro rfl
    have hne : wvec (CFC.sqrt ρ) ≠ 0 := by
      intro h0; have := norm_wvec_sqrt hρ; rw [h0, norm_zero] at this; norm_num at this
    exact angle_self hne

end FR

#print axioms FR.FN_pinch
#print axioms FR.FC_pinch
#print axioms FR.FN_jointly_concave
#print axioms FR.FC_jointly_concave
#print axioms FR.FC_concave_left
#print axioms FR.FC_eq
#print axioms FR.DC_metric
#print axioms FR.DC2_metric
#print axioms FR.FA_concave_left
#print axioms FR.FA_concave_right
#print axioms FR.DA_metric
