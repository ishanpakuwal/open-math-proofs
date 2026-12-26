import Mathlib

/-!
# The optimal quantum trade-off in noisy minimum-error state discrimination

Schmid and Spekkens, "Contextual advantage for state discrimination", Phys. Rev. X 8, 011015 (2018),
arXiv:1706.04588, conjecture that equation (36) gives the largest success rate `s` that a qubit
allows for given confusability `c` and noise `ε`. We prove this in every finite dimension.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Real
open scoped ComplexOrder

namespace NoisyDiscrimination

abbrev Op (d : Type) := Matrix d d ℂ

section Defs
variable {d : Type} [Fintype d] [DecidableEq d]

/-- A density matrix. -/
def IsState (ρ : Op d) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The operator of the first outcome of a two-outcome measurement. -/
def IsEffect (E : Op d) : Prop := E.PosSemidef ∧ (1 - E).PosSemidef

/-- Born rule. -/
noncomputable def prob (E ρ : Op d) : ℝ := (E * ρ).trace.re

variable (d) in
/-- `(s, c, ε)` has a quantum realisation on the Hilbert space with basis `d`: there are states
`P_φ, P_ψ, P_φ̄, P_ψ̄` (here `ρ₁ ρ₂ σ₁ σ₂`) and measurements `M_φ, M_ψ, M_d` (here `E₁ E₂ E`)
satisfying the operational equivalence (29) and reproducing Table II of the paper. -/
def Realizable (s c ε : ℝ) : Prop :=
  ∃ ρ₁ ρ₂ σ₁ σ₂ E₁ E₂ E : Op d,
    IsState ρ₁ ∧ IsState ρ₂ ∧ IsState σ₁ ∧ IsState σ₂ ∧
    IsEffect E₁ ∧ IsEffect E₂ ∧ IsEffect E ∧
    (1/2 : ℂ) • ρ₁ + (1/2 : ℂ) • σ₁ = (1/2 : ℂ) • ρ₂ + (1/2 : ℂ) • σ₂ ∧
    prob E₁ ρ₁ = 1 - ε ∧ prob E₁ ρ₂ = c ∧ prob E₁ σ₁ = ε ∧ prob E₁ σ₂ = 1 - c ∧
    prob E₂ ρ₁ = c ∧ prob E₂ ρ₂ = 1 - ε ∧ prob E₂ σ₁ = 1 - c ∧ prob E₂ σ₂ = ε ∧
    prob E ρ₁ = s ∧ prob E ρ₂ = 1 - s ∧ prob E σ₁ = 1 - s ∧ prob E σ₂ = s

end Defs

/-- The right-hand side of (36), with the sign of `c (c - 1)` under the inner root corrected. -/
noncomputable def best (c ε : ℝ) : ℝ :=
  1/2 * (1 + √(1 - ε + 2 * √(ε * (1 - ε) * c * (1 - c)) + c * (2 * ε - 1)))

/-! ### Upper bound -/

section Upper
variable {d : Type} [Fintype d] [DecidableEq d]

lemma prob_add (A B ρ : Op d) : prob (A + B) ρ = prob A ρ + prob B ρ := by
  simp [prob, Matrix.add_mul, trace_add]

lemma prob_smul (a : ℝ) (A ρ : Op d) : prob (a • A) ρ = a * prob A ρ := by
  simp [prob, Matrix.smul_mul, trace_smul]

lemma prob_sub (A B ρ : Op d) : prob (A - B) ρ = prob A ρ - prob B ρ := by
  simp [prob, Matrix.sub_mul, trace_sub]

lemma prob_one {ρ : Op d} (h : IsState ρ) : prob 1 ρ = 1 := by simp [prob, h.2]

open scoped MatrixOrder in
lemma psd_fac {B : Op d} (hB : B.PosSemidef) : ∃ C : Op d, B = Cᴴ * C := by
  obtain ⟨C, h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.2 hB)
  exact ⟨C, h⟩

lemma prob_nonneg {A ρ : Op d} (hA : A.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ prob A ρ := by
  obtain ⟨C, rfl⟩ := psd_fac hρ
  have : 0 ≤ (A * (Cᴴ * C)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    exact (hA.mul_mul_conjTranspose_same C).trace_nonneg
  exact (Complex.le_def.1 this).1

/-- `(1 - B²)` is positive for `B = 2E - 1`. -/
lemma one_sub_sq {E : Op d} (hE : IsEffect E) :
    (1 - ((2:ℝ) • E - 1) * ((2:ℝ) • E - 1)).PosSemidef := by
  have h1 := hE.2.mul_mul_conjTranspose_same E
  have h2 := hE.1.mul_mul_conjTranspose_same (1 - E)
  rw [hE.1.isHermitian.eq] at h1
  rw [hE.2.isHermitian.eq] at h2
  have h3 := ((h1.add h2).add (h1.add h2)).add ((h1.add h2).add (h1.add h2))
  convert h3 using 1
  have e : E * (1 - E) * E + (1 - E) * E * (1 - E) = E - E * E := by noncomm_ring
  rw [e, two_smul]; noncomm_ring

lemma sq_nonneg' {K ρ : Op d} (hK : K.IsHermitian) (hρ : ρ.PosSemidef) : 0 ≤ prob (K * K) ρ := by
  refine prob_nonneg ?_ hρ
  have := posSemidef_conjTranspose_mul_self K
  rwa [hK.eq] at this

lemma herm_smul {G : Op d} (hG : G.IsHermitian) (a : ℝ) : (a • G).IsHermitian := by
  unfold Matrix.IsHermitian; rw [conjTranspose_smul, hG.eq]; simp

/-- Expansion of `tr ρ (1 + x B + y D)² ≥ 0`. -/
lemma expand {B D ρ : Op d} (hB : B.IsHermitian) (hD : D.IsHermitian) (hρ : IsState ρ) (x y : ℝ) :
    0 ≤ 1 + 2 * x * prob B ρ + 2 * y * prob D ρ + x ^ 2 * prob (B * B) ρ + y ^ 2 * prob (D * D) ρ
      + x * y * prob (B * D + D * B) ρ := by
  have h := sq_nonneg' (K := 1 + x • B + y • D)
    ((isHermitian_one.add (herm_smul hB x)).add (herm_smul hD y)) hρ.1
  have e : (1 + x • B + y • D) * (1 + x • B + y • D)
      = 1 + (2 * x) • B + (2 * y) • D + (x ^ 2) • (B * B) + (y ^ 2) • (D * D)
        + (x * y) • (B * D + D * B) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_add, smul_smul]
    rw [mul_comm y x]
    module
  rw [e] at h
  simp only [prob_add, prob_smul, prob_one hρ] at h
  rw [prob_add]
  linarith

/-- The trigonometric identity that closes the argument. -/
lemma trig_key {a δ : ℝ} (hc : cos δ ≠ 0) :
    sin (a + δ) / cos δ * (2 - 4 * (cos a / cos δ) * cos (a - δ) + 2 * (cos a / cos δ) ^ 2
        + 2 * (sin (a - δ) / cos δ) ^ 2)
      + sin (a - δ) / cos δ * (2 - 4 * (cos a / cos δ) * cos (a + δ) + 2 * (cos a / cos δ) ^ 2
        + 2 * (sin (a + δ) / cos δ) ^ 2)
      = 8 * (sin (a - δ) / cos δ) * (sin (a + δ) / cos δ) * sin a := by
  rw [cos_sub, cos_add, sin_sub, sin_add]
  have t1 := sin_sq_add_cos_sq a
  have t2 := sin_sq_add_cos_sq δ
  set sa := sin a
  set ca := cos a
  set sd := sin δ
  set cd := cos δ
  field_simp
  linear_combination (-4*cd^3*sa) * t1 + (-4*ca^2*cd*sa) * t2

/-- The bound in angular form, away from the noiseless case. `cos (a - δ) = 1 - 2ε`,
`cos (a + δ) = 2c - 1`, `S = 2s - 1`. -/
lemma core {ρ₁ ρ₂ σ₁ σ₂ B D : Op d} (h1 : IsState ρ₁) (h2 : IsState ρ₂) (h3 : IsState σ₁)
    (h4 : IsState σ₂) (hB : B.IsHermitian) (hD : D.IsHermitian) (hB2 : (1 - B * B).PosSemidef)
    (hD2 : (1 - D * D).PosSemidef) (heq : ρ₁ + σ₁ = ρ₂ + σ₂) {a δ S : ℝ}
    (hs1 : 0 < sin (a - δ)) (hs2 : 0 < sin (a + δ)) (hc : 0 < cos δ)
    (b1 : prob B ρ₁ = cos (a - δ)) (b2 : prob B ρ₂ = cos (a + δ)) (b3 : prob B σ₁ = -cos (a - δ))
    (b4 : prob B σ₂ = -cos (a + δ)) (d1 : prob D ρ₁ = S) (d2 : prob D ρ₂ = -S)
    (d3 : prob D σ₁ = -S) (d4 : prob D σ₂ = S) : S ≤ sin a := by
  have hsum : ∀ A : Op d, prob A ρ₁ + prob A σ₁ = prob A ρ₂ + prob A σ₂ := by
    intro A
    have := congrArg (fun X => (A * X).trace.re) heq
    simpa [prob, Matrix.mul_add, trace_add] using this
  have hBω : prob (B * B) ρ₁ + prob (B * B) σ₁ ≤ 2 := by
    have x1 := prob_nonneg hB2 h1.1
    have x2 := prob_nonneg hB2 h3.1
    rw [prob_sub, prob_one h1] at x1
    rw [prob_sub, prob_one h3] at x2
    linarith
  have hDω : prob (D * D) ρ₁ + prob (D * D) σ₁ ≤ 2 := by
    have x1 := prob_nonneg hD2 h1.1
    have x2 := prob_nonneg hD2 h3.1
    rw [prob_sub, prob_one h1] at x1
    rw [prob_sub, prob_one h3] at x2
    linarith
  have sB := hsum (B * B)
  have sD := hsum (D * D)
  have sX := hsum (B * D + D * B)
  set p := cos a / cos δ with hp
  set q₁ := sin (a - δ) / cos δ with hq1
  set q₂ := sin (a + δ) / cos δ with hq2
  have q1p : 0 < q₁ := div_pos hs1 hc
  have q2p : 0 < q₂ := div_pos hs2 hc
  have e1 := expand hB hD h1 (-p) (-q₁)
  have e2 := expand hB hD h3 p q₁
  have e3 := expand hB hD h2 (-p) q₂
  have e4 := expand hB hD h4 p (-q₂)
  rw [b1, d1] at e1; rw [b3, d3] at e2; rw [b2, d2] at e3; rw [b4, d4] at e4
  set bω := prob (B * B) ρ₁ + prob (B * B) σ₁ with hbω
  set dω := prob (D * D) ρ₁ + prob (D * D) σ₁ with hdω
  set xω := prob (B * D + D * B) ρ₁ + prob (B * D + D * B) σ₁ with hxω
  have f1 : 0 ≤ 2 - 4 * p * cos (a - δ) - 4 * q₁ * S + p ^ 2 * bω + q₁ ^ 2 * dω + p * q₁ * xω := by
    rw [hbω, hdω, hxω]; linarith
  have f2 : 0 ≤ 2 - 4 * p * cos (a + δ) - 4 * q₂ * S + p ^ 2 * bω + q₂ ^ 2 * dω - p * q₂ * xω := by
    rw [sB, sD, sX]; linarith
  have f3 : 0 ≤ 2 - 4 * p * cos (a - δ) - 4 * q₁ * S + 2 * p ^ 2 + 2 * q₁ ^ 2 + p * q₁ * xω := by
    have := mul_le_mul_of_nonneg_left hBω (sq_nonneg p)
    have := mul_le_mul_of_nonneg_left hDω (sq_nonneg q₁)
    linarith
  have f4 : 0 ≤ 2 - 4 * p * cos (a + δ) - 4 * q₂ * S + 2 * p ^ 2 + 2 * q₂ ^ 2 - p * q₂ * xω := by
    have := mul_le_mul_of_nonneg_left hBω (sq_nonneg p)
    have := mul_le_mul_of_nonneg_left hDω (sq_nonneg q₂)
    linarith
  have key : q₂ * (2 - 4 * p * cos (a - δ) + 2 * p ^ 2 + 2 * q₁ ^ 2)
      + q₁ * (2 - 4 * p * cos (a + δ) + 2 * p ^ 2 + 2 * q₂ ^ 2) = 8 * q₁ * q₂ * sin a :=
    trig_key hc.ne'
  have m1 := mul_nonneg q2p.le f3
  have m2 := mul_nonneg q1p.le f4
  have m3 : 0 ≤ 8 * q₁ * q₂ * (sin a - S) := by
    have : 8 * q₁ * q₂ * (sin a - S)
        = q₂ * (2 - 4 * p * cos (a - δ) - 4 * q₁ * S + 2 * p ^ 2 + 2 * q₁ ^ 2 + p * q₁ * xω)
        + q₁ * (2 - 4 * p * cos (a + δ) - 4 * q₂ * S + 2 * p ^ 2 + 2 * q₂ ^ 2 - p * q₂ * xω) := by
      linear_combination -key
    rw [this]; exact add_nonneg m1 m2
  have := nonneg_of_mul_nonneg_right m3 (by positivity)
  linarith

/-- The value of (36) in angular form. -/
lemma best_eq {c ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    best c ε = (1 + sin ((arccos (1 - 2 * ε) + arccos (2 * c - 1)) / 2)) / 2 := by
  set α := arccos (1 - 2 * ε)
  set β := arccos (2 * c - 1)
  have ca : cos α = 1 - 2 * ε := cos_arccos (by linarith) (by linarith)
  have cb : cos β = 2 * c - 1 := cos_arccos (by linarith) (by linarith)
  have a0 : 0 ≤ α := arccos_nonneg _
  have b0 : 0 ≤ β := arccos_nonneg _
  have a1 : α ≤ π := arccos_le_pi _
  have b1 : β ≤ π := arccos_le_pi _
  have hs : 0 ≤ sin ((α + β) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hss : sin α * sin β = 4 * √(ε * (1 - ε) * c * (1 - c)) := by
    have h0 : 0 ≤ sin α * sin β :=
      mul_nonneg (sin_nonneg_of_nonneg_of_le_pi a0 a1) (sin_nonneg_of_nonneg_of_le_pi b0 b1)
    have h1 : (sin α * sin β) ^ 2 = 4 ^ 2 * (ε * (1 - ε) * c * (1 - c)) := by
      rw [mul_pow, sin_sq, sin_sq, ca, cb]; ring
    rw [← sqrt_sq h0, h1, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have hsq : 1 - ε + 2 * √(ε * (1 - ε) * c * (1 - c)) + c * (2 * ε - 1) = sin ((α + β) / 2) ^ 2 := by
    have h2 : cos (α + β) = 1 - 2 * sin ((α + β) / 2) ^ 2 := by
      have h3 := cos_two_mul' ((α + β) / 2)
      rw [mul_div_cancel₀ _ (two_ne_zero)] at h3
      rw [h3, cos_sq']; ring
    rw [cos_add, ca, cb, hss] at h2
    linarith
  rw [best, hsq, sqrt_sq hs]; ring

/-- **Upper bound, any dimension.** -/
theorem upper {s c ε : ℝ} (h : Realizable d s c ε) :
    (0 ≤ ε ∧ ε ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1) ∧ s ≤ best c ε := by
  obtain ⟨ρ₁, ρ₂, σ₁, σ₂, E₁, E₂, E, h1, h2, h3, h4, hE1, hE2, hE, heq, p11, p12, p13, p14, -, -, -, -,
    p31, p32, p33, p34⟩ := h
  have heq' : ρ₁ + σ₁ = ρ₂ + σ₂ := by
    have := congrArg (fun X => (2:ℂ) • X) heq
    simpa [smul_add, smul_smul] using this
  have rng : ∀ {F τ : Op d}, IsEffect F → IsState τ → 0 ≤ prob F τ ∧ prob F τ ≤ 1 := by
    intro F τ hF hτ
    refine ⟨prob_nonneg hF.1 hτ.1, ?_⟩
    have := prob_nonneg hF.2 hτ.1
    rw [prob_sub, prob_one hτ] at this; linarith
  have r1 := rng hE1 h3
  have r2 := rng hE1 h2
  rw [p13] at r1; rw [p12] at r2
  refine ⟨r1, r2, ?_⟩
  rw [best_eq r1.1 r1.2 r2.1 r2.2]
  set B : Op d := (2:ℝ) • E₁ - 1 with hB
  set D : Op d := (2:ℝ) • E - 1 with hD
  have hBh : B.IsHermitian := (herm_smul hE1.1.isHermitian 2).sub isHermitian_one
  have hDh : D.IsHermitian := (herm_smul hE.1.isHermitian 2).sub isHermitian_one
  have pB : ∀ {τ : Op d}, IsState τ → prob B τ = 2 * prob E₁ τ - 1 := fun hτ => by
    rw [hB, prob_sub, prob_smul, prob_one hτ]
  have pD : ∀ {τ : Op d}, IsState τ → prob D τ = 2 * prob E τ - 1 := fun hτ => by
    rw [hD, prob_sub, prob_smul, prob_one hτ]
  have main : ∀ t : ℝ, 0 < t → t < 1 →
      2 * s - 1 ≤ sin ((arccos ((1 - t) * (1 - 2 * ε)) + arccos ((1 - t) * (2 * c - 1))) / 2) := by
    intro t ht ht1
    have bd : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → -1 < (1 - t) * x ∧ (1 - t) * x < 1 := by
      intro x hx hx1; constructor <;> nlinarith
    have x1 := bd (1 - 2 * ε) (by linarith) (by linarith)
    have x2 := bd (2 * c - 1) (by linarith) (by linarith)
    set α := arccos ((1 - t) * (1 - 2 * ε)) with hα
    set β := arccos ((1 - t) * (2 * c - 1)) with hβ
    have ca : cos α = (1 - t) * (1 - 2 * ε) := cos_arccos x1.1.le x1.2.le
    have cb : cos β = (1 - t) * (2 * c - 1) := cos_arccos x2.1.le x2.2.le
    have a0 : 0 < α := arccos_pos.2 x1.2
    have b0 : 0 < β := arccos_pos.2 x2.2
    have a1 : α < π := by
      rw [hα]; exact lt_of_le_of_ne (arccos_le_pi _) fun h => by
        have := arccos_eq_pi.1 h; linarith [x1.1]
    have b1 : β < π := by
      rw [hβ]; exact lt_of_le_of_ne (arccos_le_pi _) fun h => by
        have := arccos_eq_pi.1 h; linarith [x2.1]
    have u1 : (α + β) / 2 - (β - α) / 2 = α := by ring
    have u2 : (α + β) / 2 + (β - α) / 2 = β := by ring
    have hBt2 : (1 - ((1 - t) • B) * ((1 - t) • B)).PosSemidef := by
      have h5 : ((1 - (1 - t) ^ 2) • (1 : Op d) + ((1 - t) ^ 2) • (1 - B * B)).PosSemidef := by
        have n1 : 0 ≤ 1 - (1 - t) ^ 2 := by nlinarith
        exact (PosSemidef.one.smul n1).add ((one_sub_sq hE1).smul (sq_nonneg _))
      convert h5 using 1
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      module
    refine core (B := (1 - t) • B) (D := D) (a := (α + β) / 2) (δ := (β - α) / 2) h1 h2 h3 h4
      (herm_smul hBh _) hDh hBt2 (one_sub_sq hE) heq' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [u1]; exact sin_pos_of_pos_of_lt_pi a0 a1
    · rw [u2]; exact sin_pos_of_pos_of_lt_pi b0 b1
    · exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    · rw [u1, ca, prob_smul, pB h1, p11]; ring
    · rw [u2, cb, prob_smul, pB h2, p12]
    · rw [u1, ca, prob_smul, pB h3, p13]; ring
    · rw [u2, cb, prob_smul, pB h4, p14]; ring
    · rw [pD h1, p31]
    · rw [pD h2, p32]; ring
    · rw [pD h3, p33]; ring
    · rw [pD h4, p34]
  have hcont : Continuous fun t : ℝ =>
      sin ((arccos ((1 - t) * (1 - 2 * ε)) + arccos ((1 - t) * (2 * c - 1))) / 2) := by
    fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    exact main t ht.1 ht.2)
  simp only [sub_zero, one_mul] at this
  linarith

/-- Exchanging the outcomes of `M_d` exchanges `s` and `1 - s`. -/
lemma Realizable.flip {s c ε : ℝ} (h : Realizable d s c ε) : Realizable d (1 - s) c ε := by
  obtain ⟨ρ₁, ρ₂, σ₁, σ₂, E₁, E₂, E, h1, h2, h3, h4, hE1, hE2, hE, heq, a1, a2, a3, a4, a5, a6, a7, a8,
    p31, p32, p33, p34⟩ := h
  refine ⟨ρ₁, ρ₂, σ₁, σ₂, E₁, E₂, 1 - E, h1, h2, h3, h4, hE1, hE2, ⟨hE.2, by simpa using hE.1⟩, heq,
    a1, a2, a3, a4, a5, a6, a7, a8, ?_, ?_, ?_, ?_⟩
  · rw [prob_sub, prob_one h1, p31]
  · rw [prob_sub, prob_one h2, p32]
  · rw [prob_sub, prob_one h3, p33]
  · rw [prob_sub, prob_one h4, p34]

end Upper

/-! ### The bound is reached by qubits -/

section Qubit

/-- `(1 + r (cos t σ_z + sin t σ_x)) / 2` -/
noncomputable def R (t r : ℝ) : Op (Fin 2) :=
  !![((1 + r * cos t) / 2 : ℝ), (r * sin t / 2 : ℝ); (r * sin t / 2 : ℝ), ((1 - r * cos t) / 2 : ℝ)]

lemma R_pos {t r : ℝ} (h : |r| ≤ 1) : (R t r).PosSemidef := by
  have ⟨h1, h2⟩ := abs_le.1 h
  have key : ∀ x y : ℝ,
      (!![(x:ℂ) * x, (x:ℂ) * y; (y:ℂ) * x, (y:ℂ) * y] : Op (Fin 2)).PosSemidef := by
    intro x y
    have h := posSemidef_vecMulVec_self_star ![(x:ℂ), (y:ℂ)]
    convert h using 1
    ext i j
    rw [vecMulVec_apply, Pi.star_apply]
    fin_cases i <;> fin_cases j <;> simp
  have h3 := ((key (cos (t / 2)) (sin (t / 2))).smul (show 0 ≤ (1 + r) / 2 by linarith)).add
    ((key (-sin (t / 2)) (cos (t / 2))).smul (show 0 ≤ (1 - r) / 2 by linarith))
  convert h3 using 1
  have e1 : cos t = cos (t / 2) ^ 2 - sin (t / 2) ^ 2 := by
    rw [← cos_two_mul']; ring_nf
  have e2 : sin t = 2 * sin (t / 2) * cos (t / 2) := by rw [← sin_two_mul]; ring_nf
  have e3 := sin_sq_add_cos_sq (t / 2)
  rw [R, e1, e2]
  generalize sin (t / 2) = x at *
  generalize cos (t / 2) = y at *
  have e4 : (x:ℂ) ^ 2 + (y:ℂ) ^ 2 = 1 := by exact_mod_cast e3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;>
    first | ring1 | linear_combination (-1/2 : ℂ) * e4

lemma R_trace (t r : ℝ) : (R t r).trace = 1 := by
  simp [R, Matrix.trace, Fin.sum_univ_two]; ring

lemma R_state (t : ℝ) : IsState (R t 1) := ⟨R_pos (by simp), R_trace _ _⟩

lemma R_effect {t r : ℝ} (h : |r| ≤ 1) : IsEffect (R t r) := by
  refine ⟨R_pos h, ?_⟩
  have : 1 - R t r = R t (-r) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R] <;> ring
  rw [this]; exact R_pos (by simpa using h)

lemma prob_R (t u r : ℝ) : prob (R t r) (R u 1) = (1 + r * cos (t - u)) / 2 := by
  have : (R t r * R u 1).trace = (((1 + r * cos (t - u)) / 2 : ℝ) : ℂ) := by
    rw [cos_sub]
    simp only [R, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, diag_apply]
    simp
    ring
  rw [prob, this, Complex.ofReal_re]

theorem reached {s c ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : 1 - best c ε ≤ s) (h2 : s ≤ best c ε) : Realizable (Fin 2) s c ε := by
  rw [best_eq hε hε1 hc hc1] at h1 h2
  set α := arccos (1 - 2 * ε) with hα
  set β := arccos (2 * c - 1) with hβ
  have ca : cos α = 1 - 2 * ε := cos_arccos (by linarith) (by linarith)
  have cb : cos β = 2 * c - 1 := cos_arccos (by linarith) (by linarith)
  set a := (α + β) / 2 with ha
  obtain ⟨r, hr, hrs⟩ : ∃ r : ℝ, |r| ≤ 1 ∧ r * sin a = 2 * s - 1 := by
    have hs : |2 * s - 1| ≤ sin a := abs_le.2 ⟨by linarith, by linarith⟩
    rcases (abs_nonneg _).trans hs |>.eq_or_lt with h0 | h0
    · refine ⟨0, by simp, ?_⟩
      rw [← h0] at hs
      have := abs_nonpos_iff.1 hs
      linarith
    · refine ⟨(2 * s - 1) / sin a, ?_, div_mul_cancel₀ _ h0.ne'⟩
      rw [abs_div, abs_of_pos h0]; exact (div_le_one h0).2 hs
  have k1 : ∀ x, cos (x - π) = -cos x := cos_sub_pi
  have e1 : cos (α - (α + β)) = cos β := by rw [← cos_neg]; ring_nf
  have e2 : cos (β - (α + β)) = cos α := by rw [← cos_neg]; ring_nf
  have e3 : cos (a - π / 2) = sin a := cos_sub_pi_div_two a
  have e4 : cos (a - π / 2 - (α + β)) = -sin a := by
    rw [← cos_neg, show -(a - π / 2 - (α + β)) = a + π / 2 by rw [ha]; ring, cos_add_pi_div_two]
  have sh : ∀ x y, cos (x - (y + π)) = -cos (x - y) := fun x y => by
    rw [← cos_sub_pi]; ring_nf
  refine ⟨R 0 1, R (α + β) 1, R (0 + π) 1, R (α + β + π) 1, R α 1, R β 1, R (a - π / 2) r,
    R_state _, R_state _, R_state _, R_state _, R_effect (by simp), R_effect (by simp), R_effect hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R, cos_add_pi, sin_add_pi] <;> ring
  · rw [prob_R, sub_zero, ca]; ring
  · rw [prob_R, e1, cb]; ring
  · rw [prob_R, sh, sub_zero, ca]; ring
  · rw [prob_R, sh, e1, cb]; ring
  · rw [prob_R, sub_zero, cb]; ring
  · rw [prob_R, e2, ca]; ring
  · rw [prob_R, sh, sub_zero, cb]; ring
  · rw [prob_R, sh, e2, ca]; ring
  · rw [prob_R, sub_zero, e3, hrs]; ring
  · rw [prob_R, e4]; linear_combination -hrs / 2
  · rw [prob_R, sh, sub_zero, e3]; linear_combination -hrs / 2
  · rw [prob_R, sh, e4]; linear_combination hrs / 2

end Qubit

/-- The exact set of values allowed by quantum theory, already with qubits. -/
theorem realizable_iff {s c ε : ℝ} :
    Realizable (Fin 2) s c ε ↔
      (0 ≤ ε ∧ ε ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1) ∧ 1 - best c ε ≤ s ∧ s ≤ best c ε := by
  constructor
  · intro h
    have h1 := upper h
    have h2 := upper h.flip
    exact ⟨h1.1, h1.2.1, by linarith [h2.2.2], h1.2.2⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩
    exact reached a b c d e f

/-- Higher dimensions add nothing. -/
theorem realizable_qubit {d : Type} [Fintype d] [DecidableEq d] {s c ε : ℝ}
    (h : Realizable d s c ε) : Realizable (Fin 2) s c ε := by
  have h1 := upper h
  have h2 := upper h.flip
  exact realizable_iff.2 ⟨h1.1, h1.2.1, by linarith [h2.2.2], h1.2.2⟩

/-- **The conjecture**: `best c ε` is the largest success rate that a qubit allows. -/
theorem conjecture {c ε : ℝ} (hε : 0 ≤ ε) (hc : ε ≤ c) (hc1 : c ≤ 1 - ε) :
    IsGreatest {s | Realizable (Fin 2) s c ε} (best c ε) := by
  constructor
  · refine reached hε (by linarith) (by linarith) (by linarith) ?_ le_rfl
    have : 0 ≤ √(1 - ε + 2 * √(ε * (1 - ε) * c * (1 - c)) + c * (2 * ε - 1)) := sqrt_nonneg _
    unfold best; linarith
  · exact fun s hs => (upper hs).2.2

end NoisyDiscrimination

#print axioms NoisyDiscrimination.upper
#print axioms NoisyDiscrimination.realizable_iff
#print axioms NoisyDiscrimination.realizable_qubit
#print axioms NoisyDiscrimination.conjecture
