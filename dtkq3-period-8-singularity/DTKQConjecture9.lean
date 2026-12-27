/-
Conjecture 9 of K. Hamad and P. H. van der Kamp, "From integrable equations to Laurent recurrences",
arXiv:1412.5712, J. Difference Equ. Appl. 22 (2016).
AI-assisted proof (Claude)

The third order DTKQ equation  u_{n+3} = α / (u_{n+1} u_{n+2}) - u_n - u_{n+1} - u_{n+2},
homogenised as in the paper's Eqs. (82), (83) with a_i = u_i, b_i = 1 for the first three indices.
Conjecture 9: the multiplicity of z₂ = u₂ in a_n minus its multiplicity in b_n is ζ_{n mod 8},
ζ = [0, 1, 0, -1, -1, 2, -1, -1].

Here indices start at 0 (`X 0, X 1, X 2` are u₁, u₂, u₃), K is any field of characteristic zero, α ≠ 0.

Main results:
  cycle            one period of the singularity pattern along u₂ = 0, over any local domain
  ord_u            u_n = u₂^{ζ_n} · (a rational function with no zero or pole along u₂ = 0)
  ab_eq            a_n / b_n = u_n, and a_n, b_n ≠ 0
  conjecture_nine  the conjecture
-/
import Mathlib

section part1
open IsLocalRing

namespace DTKQ
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
variable {F : Type*} [Field F] [Algebra O F] [IsFractionRing O F]
local notation "ι" => algebraMap O F

noncomputable def inv' {a : O} (h : IsUnit a) : O := ↑(h.unit⁻¹)

lemma inv'_mul {a : O} (h : IsUnit a) : inv' h * a = 1 := by simp [inv']

lemma unit_of_res {a : O} (h : residue O a ≠ 0) : IsUnit a := by
  by_contra hu; exact h ((residue_eq_zero_iff a).mpr hu)

lemma res_ne_of_unit {a : O} (h : IsUnit a) : residue O a ≠ 0 := by
  rw [Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]; exact h

lemma ι_ne {a : O} (h : a ≠ 0) : algebraMap O F a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr h

/-- One period of the cyclic singularity pattern. -/
theorem cycle {α t x y z : O} (hα : IsUnit α) (ht : t ≠ 0) (htr : residue O t = 0)
    (hy : IsUnit y) (hz : IsUnit z) (h6 : residue O x + 2 * residue O z ≠ 0)
    (u : ℕ → F)
    (hrec : ∀ n, u (n + 3) = algebraMap O _ α / (u (n + 1) * u (n + 2)) - u n - u (n + 1) - u (n + 2))
    (m : ℕ) (h0 : u m = algebraMap O _ x) (h1 : u (m + 1) = algebraMap O _ t * algebraMap O _ y)
    (h2 : u (m + 2) = algebraMap O _ z) :
    ∃ v3 v4 v5 v6 v7 x' y' z' : O, IsUnit v3 ∧ IsUnit v4 ∧ IsUnit v5 ∧ IsUnit v6 ∧ IsUnit v7 ∧
      IsUnit y' ∧ u (m + 3) = algebraMap O _ v3 / algebraMap O _ t ∧
      u (m + 4) = algebraMap O _ v4 / algebraMap O _ t ∧
      u (m + 5) = algebraMap O _ t ^ 2 * algebraMap O _ v5 ∧
      u (m + 6) = algebraMap O _ v6 / algebraMap O _ t ∧
      u (m + 7) = algebraMap O _ v7 / algebraMap O _ t ∧
      u (m + 8) = algebraMap O _ x' ∧ u (m + 9) = algebraMap O _ t * algebraMap O _ y' ∧
      u (m + 10) = algebraMap O _ z' ∧
      residue O x' = -(residue O x + 2 * residue O z) ∧ residue O y' = residue O y ∧
      residue O z' = 2 * residue O x + 3 * residue O z := by
  -- residues
  have h6' : residue O x + residue O z * 2 ≠ 0 := by rw [mul_comm]; exact h6
  have h6n : -(2 * residue O z) + -residue O x ≠ 0 := by intro h; apply h6; linear_combination -h
  have hra : (residue O α) ≠ 0 := res_ne_of_unit hα
  have hry : (residue O y) ≠ 0 := res_ne_of_unit hy
  have hrz : (residue O z) ≠ 0 := res_ne_of_unit hz
  -- atoms in O
  have mk : ∀ {d : O} (hd : IsUnit d) (N : O), N * inv' hd * d = N := by
    intro d hd N; rw [mul_assoc, inv'_mul, mul_one]
  have u4d : IsUnit (y * z) := hy.mul hz
  obtain ⟨w4, r4⟩ : ∃ w : O, w * (y * z) = α - t * y * z * (x + t * y + z) := ⟨_, mk u4d _⟩
  have rw4 : residue O w4 * ((residue O y) * (residue O z)) = (residue O α) := by
    have := congrArg (residue O) r4; simp only [map_mul, map_sub, map_add, htr] at this; rw [this]; ring
  have hw4 : IsUnit w4 := unit_of_res (fun h => by rw [h, zero_mul] at rw4; exact hra rw4.symm)
  have u5d : IsUnit (z * w4) := hz.mul hw4
  obtain ⟨w5, r5⟩ : ∃ w : O, w * (z * w4) = α * t ^ 2 - (t ^ 2 * y + t * z + w4) * z * w4 := ⟨_, mk u5d _⟩
  obtain ⟨hh, rh⟩ : ∃ w : O, w * (z * w4) = α * t - (t * y + z) * z * w4 := ⟨_, mk u5d _⟩
  have e45 : w4 + w5 = t * hh := by
    apply mul_right_cancel₀ (u5d.ne_zero)
    linear_combination r5 - t * rh
  have rw5 : residue O w5 = - residue O w4 := by
    have := congrArg (residue O) r5; simp only [map_mul, map_sub, map_add, map_pow, htr] at this
    have hz4 : residue O z * residue O w4 ≠ 0 := mul_ne_zero hrz (res_ne_of_unit hw4)
    apply mul_right_cancel₀ hz4; linear_combination this
  have q4 : residue O w4 = (residue O α) / ((residue O y) * (residue O z)) := by rw [eq_div_iff (mul_ne_zero hry hrz)]; exact rw4
  have q5 : residue O w5 = -((residue O α) / ((residue O y) * (residue O z))) := by rw [rw5, q4]
  have qh : residue O hh = -(residue O z) := by
    have h := congrArg (residue O) rh; simp only [map_mul, map_sub, map_add, htr, q4] at h
    have : (residue O z) * ((residue O α) / ((residue O y) * (residue O z))) ≠ 0 := by simp [hra, hry, hrz]
    apply mul_right_cancel₀ this; linear_combination h
  have hw5 : IsUnit w5 := unit_of_res (by rw [q5]; simp [hra, hry, hrz, h6, h6', h6n])
  have u6d : IsUnit (w4 * w5) := hw4.mul hw5
  obtain ⟨w6, r6⟩ : ∃ w : O, w * (w4 * w5) = α - y * (x + t * y + z) * w5 := ⟨_, mk u6d _⟩
  have q6 : residue O w6 = -((residue O y) ^ 2 * (residue O z) * ((residue O x) + 2 * (residue O z)) / (residue O α)) := by
    have h := congrArg (residue O) r6; simp only [map_mul, map_sub, map_add, htr, q4, q5] at h
    rw [eq_div_of_mul_eq (by simp [hra, hry, hrz, h6, h6', h6n]) h]; field_simp [h6, h6']; ring
  have hw6 : IsUnit w6 := unit_of_res (by rw [q6]; simp [hra, hry, hrz, h6, h6', h6n])
  have u7d : IsUnit (w5 * w6) := hw5.mul hw6
  obtain ⟨w7, r7⟩ : ∃ w : O, w * (w5 * w6) = α - ((w4 + w5) + t ^ 3 * w6) * w5 * w6 := ⟨_, mk u7d _⟩
  have q7 : residue O w7 = (residue O α) / ((residue O y) * ((residue O x) + 2 * (residue O z))) := by
    have h := congrArg (residue O) r7; simp only [map_mul, map_sub, map_add, map_pow, htr, q5, q6, e45] at h
    rw [eq_div_of_mul_eq (by simp [hra, hry, hrz, h6, h6', h6n]) h]; field_simp [h6, h6']; ring
  have hw7 : IsUnit w7 := unit_of_res (by rw [q7]; simp [hra, hry, hrz, h6, h6', h6n])
  have u8d : IsUnit (w6 * w7) := hw6.mul hw7
  obtain ⟨w8, r8⟩ : ∃ w : O, w * (w6 * w7) = α - (w5 + w7 + t ^ 3 * w6) * w6 * w7 := ⟨_, mk u8d _⟩
  have q8 : residue O w8 = -((residue O α) / ((residue O y) * ((residue O x) + 2 * (residue O z)))) := by
    have h := congrArg (residue O) r8; simp only [map_mul, map_sub, map_add, map_pow, htr, q5, q6, q7] at h
    rw [eq_div_of_mul_eq (by simp [hra, hry, hrz, h6, h6', h6n]) h]; field_simp [h6, h6']; ring
  have hw8 : IsUnit w8 := unit_of_res (by rw [q8]; simp [hra, hry, hrz, h6, h6', h6n])
  obtain ⟨gg, rg⟩ : ∃ w : O, w * w7 = w5 * hh + t ^ 2 * (w5 * w6 - w6 * w7) := ⟨_, mk hw7 _⟩
  have qg : residue O gg = (residue O x) + 2 * (residue O z) := by
    have h := congrArg (residue O) rg; simp only [map_mul, map_sub, map_add, map_pow, htr, q5, q7, qh] at h
    rw [eq_div_of_mul_eq (by simp [hra, hry, hrz, h6, h6', h6n]) h]; field_simp [h6, h6']; ring
  have e78 : w7 + w8 = t * gg := by
    apply mul_right_cancel₀ (u8d.ne_zero)
    linear_combination r8 - r7 + w5 * w6 * e45 - t * w6 * rg
  have u9d : IsUnit (w7 * w8) := hw7.mul hw8
  obtain ⟨x', rx'⟩ : ∃ w : O, w * (w7 * w8) = α * t ^ 2 - (t ^ 2 * w6 + gg) * w7 * w8 := ⟨_, mk u9d _⟩
  have qx : residue O x' = -((residue O x) + 2 * (residue O z)) := by
    have h := congrArg (residue O) rx'; simp only [map_mul, map_sub, map_add, map_pow, htr, qg] at h
    have : residue O w7 * residue O w8 ≠ 0 := mul_ne_zero (res_ne_of_unit hw7) (res_ne_of_unit hw8)
    apply mul_right_cancel₀ this; linear_combination h
  have hx' : IsUnit x' := unit_of_res (by rw [qx]; exact neg_ne_zero.mpr h6)
  have u10d : IsUnit (w8 * x' * w7) := (hw8.mul hx').mul hw7
  obtain ⟨y', ry'⟩ : ∃ w : O, w * (w8 * x' * w7) = α * w7 - α * t * x' + t * w6 * w7 * w8 * x' := ⟨_, mk u10d _⟩
  have qy : residue O y' = (residue O y) := by
    have h := congrArg (residue O) ry'; simp only [map_mul, map_sub, map_add, map_pow, htr, q7, q8, qx] at h
    rw [eq_div_of_mul_eq (by simp [hra, hry, hrz, h6, h6', h6n, q7, q8, qx]) h]; field_simp [h6, h6']; ring
  have hy' : IsUnit y' := unit_of_res (by rw [qy]; exact hry)
  have u11d : IsUnit (y' * w7) := hy'.mul hw7
  obtain ⟨z', rz'⟩ : ∃ w : O, w * (y' * w7) = α - w6 * w8 * w7 - (x' + t * y') * y' * w7 := ⟨_, mk u11d _⟩
  have qz : residue O z' = 2 * (residue O x) + 3 * (residue O z) := by
    have h := congrArg (residue O) rz'; simp only [map_mul, map_sub, map_add, map_pow, htr, q6, q7, q8, qx, qy] at h
    rw [eq_div_of_mul_eq (by simp [hra, hry, hrz, h6, h6', h6n, q7, q8, qx]) h]; field_simp [h6, h6']; ring
  have k1 : w4 * (z + hh) = t ^ 2 * y * (x + t * y + z) := by
    apply mul_right_cancel₀ hz.ne_zero
    linear_combination rh - t * r4
  have k9 : t * (y' * w8 * x' - α - t * w6 * w8 * x') + x' * (x' * w8 + (t ^ 2 * w6 + gg) * w8) = 0 := by
    apply mul_right_cancel₀ hw7.ne_zero
    linear_combination t * ry' + x' * rx'
  have k10 : t * x' * (z' * y' + w6 * w8 + (x' + t * y') * y') + (y' * w8 * x' - α - t * w6 * w8 * x') = 0 := by
    apply mul_right_cancel₀ hw7.ne_zero
    linear_combination t * x' * rz' + ry'
  -- the field
  have hT : ι t ≠ 0 := ι_ne ht
  have hY : ι y ≠ 0 := ι_ne hy.ne_zero
  have hZ : ι z ≠ 0 := ι_ne hz.ne_zero
  have hW4 : ι w4 ≠ 0 := ι_ne hw4.ne_zero
  have hW5 : ι w5 ≠ 0 := ι_ne hw5.ne_zero
  have hW6 : ι w6 ≠ 0 := ι_ne hw6.ne_zero
  have hW7 : ι w7 ≠ 0 := ι_ne hw7.ne_zero
  have hW8 : ι w8 ≠ 0 := ι_ne hw8.ne_zero
  have hX' : ι x' ≠ 0 := ι_ne hx'.ne_zero
  have hY' : ι y' ≠ 0 := ι_ne hy'.ne_zero
  have R4 := congrArg ι r4; have R5 := congrArg ι r5; have Rh := congrArg ι rh
  have R6 := congrArg ι r6; have R7 := congrArg ι r7; have R8 := congrArg ι r8
  have Rg := congrArg ι rg; have Rx := congrArg ι rx'; have Ry := congrArg ι ry'; have Rz := congrArg ι rz'
  have E45 := congrArg ι e45; have E78 := congrArg ι e78; have K1 := congrArg ι k1; have K9 := congrArg ι k9; have K10 := congrArg ι k10
  simp only [map_mul, map_sub, map_add, map_pow, map_zero] at R4 R5 Rh R6 R7 R8 Rg Rx Ry Rz E45 E78 K1 K9 K10
  have s3 : u (m + 3) = ι w4 / ι t := by
    rw [hrec m, h0, h1, h2]; field_simp; linear_combination -R4
  have s4 : u (m + 4) = ι w5 / ι t := by
    have := hrec (m + 1)
    rw [show m + 1 + 3 = m + 4 by ring, show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring, h1, h2, s3] at this
    rw [this]; field_simp; linear_combination -R5
  have s5 : u (m + 5) = ι t ^ 2 * ι w6 := by
    have := hrec (m + 2)
    rw [show m + 2 + 3 = m + 5 by ring, show m + 2 + 1 = m + 3 by ring, show m + 2 + 2 = m + 4 by ring, h2, s3, s4] at this
    rw [this]; field_simp; linear_combination -(ι t) ^ 3 * R6 - ι w4 * ι w5 * E45 - ι t * ι w5 * K1
  have s6 : u (m + 6) = ι w7 / ι t := by
    have := hrec (m + 3)
    rw [show m + 3 + 3 = m + 6 by ring, show m + 3 + 1 = m + 4 by ring, show m + 3 + 2 = m + 5 by ring, s3, s4, s5] at this
    rw [this]; field_simp; linear_combination -R7
  have s7 : u (m + 7) = ι w8 / ι t := by
    have := hrec (m + 4)
    rw [show m + 4 + 3 = m + 7 by ring, show m + 4 + 1 = m + 5 by ring, show m + 4 + 2 = m + 6 by ring, s4, s5, s6] at this
    rw [this]; field_simp; linear_combination -R8
  have s8 : u (m + 8) = ι x' := by
    have := hrec (m + 5)
    rw [show m + 5 + 3 = m + 8 by ring, show m + 5 + 1 = m + 6 by ring, show m + 5 + 2 = m + 7 by ring, s5, s6, s7] at this
    rw [this]; field_simp; linear_combination -(ι t) * Rx - ι w7 * ι w8 * E78
  have s9 : u (m + 9) = ι t * ι y' := by
    have := hrec (m + 6)
    rw [show m + 6 + 3 = m + 9 by ring, show m + 6 + 1 = m + 7 by ring, show m + 6 + 2 = m + 8 by ring, s6, s7, s8] at this
    rw [this]; field_simp; linear_combination -(ι t) * K9 - ι w8 * ι x' * E78
  have s10 : u (m + 10) = ι z' := by
    have := hrec (m + 7)
    rw [show m + 7 + 3 = m + 10 by ring, show m + 7 + 1 = m + 8 by ring, show m + 7 + 2 = m + 9 by ring, s7, s8, s9] at this
    rw [this]; field_simp; linear_combination -K10
  exact ⟨w4, w5, w6, w7, w8, x', y', z', hw4, hw5, hw6, hw7, hw8, hy', s3, s4, s5, s6, s7, s8, s9, s10, qx, qy, qz⟩
end DTKQ
end part1

section part2
open MvPolynomial IsLocalRing

namespace DTKQ
variable {K : Type*} [Field K]

/-- the ideal of polynomials divisible by `u₂` (here the variable `X 1`, indices start at 0) -/
noncomputable def PP (K : Type*) [Field K] : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 1}

instance PP_prime : (PP K).IsPrime := (Ideal.span_singleton_prime (X_ne_zero 1)).mpr (prime_X)

abbrev OO (K : Type*) [Field K] := Localization.AtPrime (PP K)

example : IsDomain (OO K) := inferInstance
example : IsLocalRing (OO K) := inferInstance
example : IsFractionRing (OO K) (FractionRing (MvPolynomial (Fin 3) K)) := inferInstance

lemma res_zero_iff (f : MvPolynomial (Fin 3) K) :
    residue (OO K) (algebraMap _ (OO K) f) = 0 ↔ X 1 ∣ f := by
  rw [residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff (OO K) (PP K), PP, Ideal.mem_span_singleton]

lemma eval_of_dvd {f : MvPolynomial (Fin 3) K} (h : X 1 ∣ f) (v : Fin 3 → K) (hv : v 1 = 0) : eval v f = 0 := by
  obtain ⟨g, rfl⟩ := h; simp [hv]

local notation "ι" => algebraMap (OO K) (FractionRing (MvPolynomial (Fin 3) K))

/-- the map from polynomials to the field of fractions -/
noncomputable abbrev jj (K : Type*) [Field K] : MvPolynomial (Fin 3) K →+* FractionRing (MvPolynomial (Fin 3) K) :=
  (algebraMap (OO K) (FractionRing (MvPolynomial (Fin 3) K))).comp (algebraMap _ (OO K))

/-- the orbit `u_n` of the third order DTKQ equation, indices from 0: `u 0, u 1, u 2` are the three variables -/
noncomputable def u (α : K) : ℕ → FractionRing (MvPolynomial (Fin 3) K)
  | 0 => jj K (X 0)
  | 1 => jj K (X 1)
  | 2 => jj K (X 2)
  | n + 3 => jj K (C α) / (u α (n + 1) * u α (n + 2)) - u α n - u α (n + 1) - u α (n + 2)

/-- Hamad and van der Kamp's polynomials `(a_n, b_n)`, Eqs. (82) and (83), indices from 0. -/
noncomputable def ab (α : K) : ℕ → MvPolynomial (Fin 3) K × MvPolynomial (Fin 3) K
  | 0 => (X 0, 1)
  | 1 => (X 1, 1)
  | 2 => (X 2, 1)
  | n + 3 =>
    let p := ab α n; let q := ab α (n + 1); let r := ab α (n + 2)
    (C α * q.2 ^ 2 * r.2 ^ 2 * p.2 - q.1 * r.1 * p.1 * q.2 * r.2 - q.1 ^ 2 * r.1 * r.2 * p.2 - q.1 * r.1 ^ 2 * q.2 * p.2,
      q.2 * r.2 * p.2 * q.1 * r.1)

/-- the period-8 list of the conjecture -/
def ζ : ℕ → ℤ := fun j => (![0, 1, 0, -1, -1, 2, -1, -1] : Fin 8 → ℤ) ⟨j % 8, Nat.mod_lt _ (by norm_num)⟩

noncomputable abbrev tt (K : Type*) [Field K] : OO K := algebraMap (MvPolynomial (Fin 3) K) (OO K) (X 1)

lemma tt_ne : tt K ≠ 0 := by
  intro h; unfold tt at h; apply X_ne_zero (R := K) (1 : Fin 3)
  apply IsLocalization.injective (OO K) (PP K).primeCompl_le_nonZeroDivisors
  rw [map_zero]; exact h

lemma tt_res : residue (OO K) (tt K) = 0 := by unfold tt; exact (res_zero_iff (K := K) _).mpr dvd_rfl

/-- `f = t^e · (unit)` determines `e` -/
lemma ord_unique {e e' : ℤ} {v v' : OO K} (hv : IsUnit v) (hv' : IsUnit v')
    (h : ι (tt K) ^ e * ι v = ι (tt K) ^ e' * ι v') : e = e' := by
  have hT : ι (tt K) ≠ 0 := ι_ne tt_ne
  wlog hle : e ≤ e' generalizing e e' v v'
  · exact (this hv' hv h.symm (by omega)).symm
  by_contra hne
  obtain ⟨n, hn⟩ : ∃ n : ℕ, e' - e = n + 1 := ⟨(e' - e - 1).toNat, by omega⟩
  have h2 : ι v = ι (tt K ^ (n + 1) * v') := by
    rw [map_mul, map_pow, ← zpow_natCast]
    have : ι (tt K) ^ e ≠ 0 := zpow_ne_zero _ hT
    apply mul_left_cancel₀ this
    rw [h, ← mul_assoc, ← zpow_add₀ hT]; push_cast; rw [← hn]; ring_nf
  have h3 := IsFractionRing.injective (OO K) (FractionRing (MvPolynomial (Fin 3) K)) h2
  have := res_ne_of_unit hv
  rw [h3, map_mul, map_pow, tt_res, zero_pow (by omega), zero_mul] at this
  exact this rfl

end DTKQ
end part2

section part3
open MvPolynomial IsLocalRing

namespace DTKQ
variable {K : Type*} [Field K]
local notation "ι" => algebraMap (OO K) (FractionRing (MvPolynomial (Fin 3) K))

noncomputable abbrev a0 (K : Type*) [Field K] : OO K := algebraMap (MvPolynomial (Fin 3) K) (OO K) (X 0)
noncomputable abbrev a2 (K : Type*) [Field K] : OO K := algebraMap (MvPolynomial (Fin 3) K) (OO K) (X 2)

lemma lin_ne [CharZero K] (c0 c2 : ℤ) (h : c0 ≠ 0 ∨ c2 ≠ 0) :
    (c0 : ResidueField (OO K)) * residue (OO K) (a0 K) + c2 * residue (OO K) (a2 K) ≠ 0 := by
  have e : (c0 : ResidueField (OO K)) * residue (OO K) (a0 K) + c2 * residue (OO K) (a2 K) =
      residue (OO K) (algebraMap _ (OO K) ((c0 : MvPolynomial (Fin 3) K) * X 0 + (c2 : MvPolynomial (Fin 3) K) * X 2)) := by
    simp [map_add, map_mul, map_intCast]
  rw [e, Ne, res_zero_iff]
  intro hd
  rcases h with h | h
  · have := eval_of_dvd hd ![1, 0, 0] rfl
    simp at this; exact h this
  · have := eval_of_dvd hd ![0, 0, 1] rfl
    simp at this; exact h this

lemma alpha_unit {α : K} (hα : α ≠ 0) : IsUnit (algebraMap (MvPolynomial (Fin 3) K) (OO K) (C α)) := by
  apply unit_of_res; rw [Ne, res_zero_iff]; intro hd
  have := eval_of_dvd hd ![0, 0, 0] rfl; simp at this; exact hα this

/-- the state at the start of the `k`-th period -/
lemma state [CharZero K] {α : K} (hα : α ≠ 0) (k : ℕ) :
    ∃ x y z : OO K, IsUnit y ∧ u α (8 * k) = ι x ∧ u α (8 * k + 1) = ι (tt K) * ι y ∧ u α (8 * k + 2) = ι z ∧
      residue (OO K) x = ((1 - 2 * k : ℤ) : ResidueField (OO K)) * residue (OO K) (a0 K) + ((- 2 * k : ℤ) : ResidueField (OO K)) * residue (OO K) (a2 K) ∧
      residue (OO K) y = 1 ∧
      residue (OO K) z = ((2 * k : ℤ) : ResidueField (OO K)) * residue (OO K) (a0 K) + ((1 + 2 * k : ℤ) : ResidueField (OO K)) * residue (OO K) (a2 K) := by
  induction k with
  | zero =>
    refine ⟨a0 K, 1, a2 K, isUnit_one, rfl, ?_, rfl, ?_, map_one _, ?_⟩
    · simp [u, jj, tt]
    · simp
    · simp
  | succ k ih =>
    obtain ⟨x, y, z, hy, h0, h1, h2, rx, ry, rz⟩ := ih
    have hy' : IsUnit y := hy
    have hz : IsUnit z := unit_of_res (by rw [rz]; exact lin_ne _ _ (Or.inr (by omega)))
    have h6 : residue (OO K) x + 2 * residue (OO K) z ≠ 0 := by
      rw [rx, rz]
      have := lin_ne (K := K) (1 + 2 * k) (2 + 2 * k) (Or.inl (by omega))
      convert this using 1; push_cast; ring
    obtain ⟨v3, v4, v5, v6, v7, x', y', z', -, -, -, -, -, hy'', -, -, -, -, -, s8, s9, s10, qx, qy, qz⟩ :=
      cycle (alpha_unit hα) tt_ne tt_res hy hz h6 (u α) (fun n => rfl) (8 * k) h0 h1 h2
    refine ⟨x', y', z', hy'', by rw [show 8 * (k + 1) = 8 * k + 8 by ring]; exact s8,
      by rw [show 8 * (k + 1) + 1 = 8 * k + 9 by ring]; exact s9,
      by rw [show 8 * (k + 1) + 2 = 8 * k + 10 by ring]; exact s10, ?_, by rw [qy, ry], ?_⟩
    · rw [qx, rx, rz]; push_cast; ring
    · rw [qz, rx, rz]; push_cast; ring

lemma zeta_val (k j : ℕ) (hj : j < 8) : ζ (8 * k + j) = (![0, 1, 0, -1, -1, 2, -1, -1] : Fin 8 → ℤ) ⟨j, hj⟩ := by
  unfold ζ; congr 1; ext; simp; omega

/-- **Orders.** `u_n = t^{ζ_n} · (unit)`, where `t = u₂` (the variable `X 1`). -/
theorem ord_u [CharZero K] {α : K} (hα : α ≠ 0) (n : ℕ) :
    ∃ v : OO K, IsUnit v ∧ u α n = ι (tt K) ^ ζ n * ι v := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 8 ∧ n = 8 * k + j := ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 8).symm⟩
  obtain ⟨x, y, z, hy, h0, h1, h2, rx, ry, rz⟩ := state hα k
  have hz : IsUnit z := unit_of_res (by rw [rz]; exact lin_ne _ _ (Or.inr (by omega)))
  have hx : IsUnit x := unit_of_res (by rw [rx]; exact lin_ne _ _ (Or.inl (by omega)))
  have h6 : residue (OO K) x + 2 * residue (OO K) z ≠ 0 := by
    rw [rx, rz]
    have := lin_ne (K := K) (1 + 2 * k) (2 + 2 * k) (Or.inl (by omega))
    convert this using 1; push_cast; ring
  obtain ⟨v3, v4, v5, v6, v7, x', y', z', u3, u4, u5, u6, u7, -, s3, s4, s5, s6, s7, -⟩ :=
    cycle (alpha_unit hα) tt_ne tt_res hy hz h6 (u α) (fun n => rfl) (8 * k) h0 h1 h2
  have hT : ι (tt K) ≠ 0 := ι_ne tt_ne
  rw [zeta_val k j hj]
  interval_cases j
  · exact ⟨x, hx, by simp [h0]⟩
  · exact ⟨y, hy, by simp [h1]⟩
  · exact ⟨z, hz, by simp [h2]⟩
  · exact ⟨v3, u3, by rw [s3]; simp [div_eq_inv_mul]⟩
  · exact ⟨v4, u4, by rw [s4]; simp [div_eq_inv_mul]⟩
  · exact ⟨v5, u5, by rw [s5]; simp⟩
  · exact ⟨v6, u6, by rw [s6]; simp [div_eq_inv_mul]⟩
  · exact ⟨v7, u7, by rw [s7]; simp [div_eq_inv_mul]⟩
end DTKQ
end part3

section part4
open MvPolynomial IsLocalRing

namespace DTKQ
variable {K : Type*} [Field K]
local notation "ι" => algebraMap (OO K) (FractionRing (MvPolynomial (Fin 3) K))

lemma jj_inj : Function.Injective (jj K) :=
  (IsFractionRing.injective (OO K) _).comp (IsLocalization.injective (OO K) (PP K).primeCompl_le_nonZeroDivisors)

lemma u_ne [CharZero K] {α : K} (hα : α ≠ 0) (n : ℕ) : u α n ≠ 0 := by
  obtain ⟨v, hv, h⟩ := ord_u hα n
  rw [h]; exact mul_ne_zero (zpow_ne_zero _ (ι_ne tt_ne)) (ι_ne hv.ne_zero)

lemma ab_rec (α : K) (n : ℕ) : ab α (n + 3) =
    (C α * (ab α (n + 1)).2 ^ 2 * (ab α (n + 2)).2 ^ 2 * (ab α n).2 - (ab α (n + 1)).1 * (ab α (n + 2)).1 * (ab α n).1 * (ab α (n + 1)).2 * (ab α (n + 2)).2
      - (ab α (n + 1)).1 ^ 2 * (ab α (n + 2)).1 * (ab α (n + 2)).2 * (ab α n).2 - (ab α (n + 1)).1 * (ab α (n + 2)).1 ^ 2 * (ab α (n + 1)).2 * (ab α n).2,
     (ab α (n + 1)).2 * (ab α (n + 2)).2 * (ab α n).2 * (ab α (n + 1)).1 * (ab α (n + 2)).1) := by
  rw [ab]

/-- `a_n / b_n = u_n`, and both are nonzero. -/
theorem ab_eq [CharZero K] {α : K} (hα : α ≠ 0) (n : ℕ) :
    (ab α n).1 ≠ 0 ∧ (ab α n).2 ≠ 0 ∧ jj K (ab α n).1 / jj K (ab α n).2 = u α n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have fin : ∀ m, (ab α m).2 ≠ 0 → jj K (ab α m).1 / jj K (ab α m).2 = u α m → (ab α m).1 ≠ 0 := by
      intro m _ h h0; apply u_ne hα m; rw [← h, h0, map_zero, zero_div]
    match n, ih with
    | 0, _ => exact ⟨X_ne_zero 0, one_ne_zero, by simp [ab, u]⟩
    | 1, _ => exact ⟨X_ne_zero 1, one_ne_zero, by simp [ab, u]⟩
    | 2, _ => exact ⟨X_ne_zero 2, one_ne_zero, by simp [ab, u]⟩
    | m + 3, ih =>
      obtain ⟨p1, p2, p3⟩ := ih m (by omega)
      obtain ⟨q1, q2, q3⟩ := ih (m + 1) (by omega)
      obtain ⟨r1, r2, r3⟩ := ih (m + 2) (by omega)
      have b3 : (ab α (m + 3)).2 ≠ 0 := by
        rw [ab_rec]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero q2 r2) p2) q1) r1
      have e3 : jj K (ab α (m + 3)).1 / jj K (ab α (m + 3)).2 = u α (m + 3) := by
        have j1 : jj K (ab α (m + 1)).1 ≠ 0 := (map_ne_zero_iff _ jj_inj).mpr q1
        have j2 : jj K (ab α (m + 2)).1 ≠ 0 := (map_ne_zero_iff _ jj_inj).mpr r1
        have k0 : jj K (ab α m).2 ≠ 0 := (map_ne_zero_iff _ jj_inj).mpr p2
        have k1 : jj K (ab α (m + 1)).2 ≠ 0 := (map_ne_zero_iff _ jj_inj).mpr q2
        have k2 : jj K (ab α (m + 2)).2 ≠ 0 := (map_ne_zero_iff _ jj_inj).mpr r2
        rw [u, ← p3, ← q3, ← r3, ab_rec]
        simp only [map_mul, map_sub, map_pow]
        field_simp
      exact ⟨fin _ b3 e3, b3, e3⟩

/-- multiplicities of `u₂` give the order -/
lemma mult_eq {f g : MvPolynomial (Fin 3) K} (hf : f ≠ 0) (hg : g ≠ 0) {e : ℤ} {v : OO K} (hv : IsUnit v)
    (h : jj K f / jj K g = ι (tt K) ^ e * ι v) :
    (multiplicity (X 1 : MvPolynomial (Fin 3) K) f : ℤ) - multiplicity (X 1 : MvPolynomial (Fin 3) K) g = e := by
  have hp : Prime (X 1 : MvPolynomial (Fin 3) K) := prime_X
  obtain ⟨f', ef, nf⟩ := (FiniteMultiplicity.of_prime_left hp hf).exists_eq_pow_mul_and_not_dvd
  obtain ⟨g', eg, ng⟩ := (FiniteMultiplicity.of_prime_left hp hg).exists_eq_pow_mul_and_not_dvd
  set mf := multiplicity (X 1 : MvPolynomial (Fin 3) K) f
  set mg := multiplicity (X 1 : MvPolynomial (Fin 3) K) g
  have uf : IsUnit (algebraMap _ (OO K) f') := unit_of_res (by rw [Ne, res_zero_iff]; exact nf)
  have ug : IsUnit (algebraMap _ (OO K) g') := unit_of_res (by rw [Ne, res_zero_iff]; exact ng)
  have hT : ι (tt K) ≠ 0 := ι_ne tt_ne
  have hG : ι (algebraMap _ (OO K) g') ≠ 0 := ι_ne ug.ne_zero
  have key : jj K f / jj K g = ι (tt K) ^ ((mf : ℤ) - mg) * ι (algebraMap _ (OO K) f' * inv' ug) := by
    have hi : ι (inv' ug) = (ι (algebraMap _ (OO K) g'))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left; rw [← map_mul, inv'_mul, map_one]
    rw [ef, eg, map_mul, map_mul, map_mul, hi, zpow_sub₀ hT, zpow_natCast, zpow_natCast]
    simp only [jj, RingHom.comp_apply, map_pow, map_mul]
    field_simp
  have := ord_unique (uf.mul ⟨ug.unit⁻¹, rfl⟩) hv (key.symm.trans h)
  exact this

/-- **Conjecture 9 of Hamad and van der Kamp (arXiv:1412.5712).** For the third order DTKQ equation, the
multiplicity of `z₂ = u₂` in `a_n` minus its multiplicity in `b_n` is `ζ_{n mod 8}`, with
`ζ = [0, 1, 0, -1, -1, 2, -1, -1]` (indices from 0 here: `n = 0, 1, 2` are `u₁, u₂, u₃`). -/
theorem conjecture_nine [CharZero K] {α : K} (hα : α ≠ 0) (n : ℕ) :
    (ab α n).1 ≠ 0 ∧ (ab α n).2 ≠ 0 ∧
    (multiplicity (X 1 : MvPolynomial (Fin 3) K) (ab α n).1 : ℤ) - multiplicity (X 1 : MvPolynomial (Fin 3) K) (ab α n).2 = ζ n := by
  obtain ⟨h1, h2, h3⟩ := ab_eq hα n
  obtain ⟨v, hv, h⟩ := ord_u hα n
  exact ⟨h1, h2, mult_eq h1 h2 hv (h3.trans h)⟩
end DTKQ
end part4

#print axioms DTKQ.cycle
#print axioms DTKQ.ord_u
#print axioms DTKQ.ab_eq
#print axioms DTKQ.conjecture_nine
