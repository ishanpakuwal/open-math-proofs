import KunzerWirsing.Tower
open Polynomial IntermediateField Module

set_option linter.unusedSectionVars false

namespace KW

variable (K : Type) [Field K] (p ρ : ℕ) [hp : Fact p.Prime] [CharP K p]

local notation "F" => RatFunc K
local notation "ι" => algebraMap (R K) (RatFunc K)

variable {L : Type} [Field L] [Algebra (RatFunc K) L]

/-- `F_q[Y] → L`. -/
noncomputable abbrev emb : R K →+* L := (algebraMap F L).comp ι

lemma emb_injective : Function.Injective (emb K (L := L)) :=
  (algebraMap F L).injective.comp (IsFractionRing.injective (R K) F)

/-- In `L`, the coefficient `a_{i,j}` (`j ≥ 1`) of `μ_{ϖ_{m+i}, E_m}` is `[X^j] h_i`. -/
lemma coeff_minpoly_L (hρ : 1 ≤ ρ) {ϖ : ℕ → L} (hT : IsTower K p ρ ϖ) (m : ℕ) (hm : 1 ≤ m)
    (i j : ℕ) (hj : 1 ≤ j) :
    (((minpoly F⟮ϖ m⟯ (ϖ (m + i))).coeff j : F⟮ϖ m⟯) : L) = emb K ((h K p ρ i).coeff j) := by
  rw [minpoly_rel K p ρ hρ hT m hm i, coeff_sub, coeff_C_of_ne_zero (by omega), sub_zero,
    coeff_map, coeff_map]
  rfl

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

/-- A valuation of `L` that is trivial on `K` and positive (`< 1`) at `Y`. -/
structure IsYadic (v : Valuation L Γ) : Prop where
  const : ∀ c : K, c ≠ 0 → v (emb K (C c)) = 1
  lt_one : v (emb K X) < 1

lemma IsYadic.le_one {v : Valuation L Γ} (hv : IsYadic K v) (a : R K) : v (emb K a) ≤ 1 := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact v.map_add_le ha hb
  | monomial n c =>
    by_cases hc : c = 0
    · simp [hc]
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, v.map_mul, v.map_pow, hv.const c hc, one_mul]
    exact pow_le_one₀ zero_le' hv.lt_one.le

lemma IsYadic.Y_ne_zero {v : Valuation L Γ} (hv : IsYadic K v) : v (emb K X) ≠ 0 := by
  rw [Valuation.ne_zero_iff]; intro h
  exact X_ne_zero ((map_eq_zero_iff _ (emb_injective K)).mp h)

lemma IsYadic.val_unit {v : Valuation L Γ} (hv : IsYadic K v) (u : R K) (hu : u.coeff 0 ≠ 0) :
    v (emb K u) = 1 := by
  rw [← X_mul_divX_add u, map_add, add_comm, v.map_add_eq_of_lt_left, hv.const _ hu]
  rw [hv.const _ hu, map_mul, v.map_mul]
  calc v (emb K X) * v (emb K u.divX) ≤ v (emb K X) * 1 := by
        gcongr; exact IsYadic.le_one K hv _
    _ < 1 := by rw [mul_one]; exact hv.lt_one

/-- `v(a) = v(Y)^{v_Y(a)}` on `F_q[Y]`. -/
lemma IsYadic.val_poly {v : Valuation L Γ} (hv : IsYadic K v) :
    ∀ (n : ℕ) (a : R K), a ≠ 0 → a.natTrailingDegree = n → v (emb K a) = v (emb K X) ^ n := by
  intro n
  induction n with
  | zero =>
    intro a ha h0
    rw [pow_zero]; apply IsYadic.val_unit K hv
    rw [← h0]; exact mt trailingCoeff_eq_zero.mp ha
  | succ n ih =>
    intro a ha hn
    have h0 : a.coeff 0 = 0 := coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    have hx := X_mul_divX_add a
    rw [h0, C_0, add_zero] at hx
    have hd : a.divX ≠ 0 := by rintro hd; rw [hd, mul_zero] at hx; exact ha hx.symm
    have htd : a.divX.natTrailingDegree = n := by
      have := natTrailingDegree_mul (p := (X : R K)) (q := a.divX) X_ne_zero hd
      rw [hx, natTrailingDegree_X] at this; omega
    rw [← hx, map_mul, v.map_mul, ih _ hd htd, pow_succ']

/-- **Total ramification**: `v(Y) = v(ϖ_n)^{q^{n-1}}` for every `n ≥ 1`. -/
theorem IsYadic.val_ϖ (hρ : 1 ≤ ρ) {v : Valuation L Γ} (hv : IsYadic K v) {ϖ : ℕ → L}
    (hT : IsTower K p ρ ϖ) : ∀ n, 1 ≤ n → v (emb K X) = v (ϖ n) ^ ((p ^ ρ) ^ (n - 1)) := by
  have hq := q_ge p ρ hρ
  set y := (emb K X : L) with hy
  have hy0 := IsYadic.Y_ne_zero K hv
  have hy1 := hv.lt_one
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [hT.1, y]
  | succ n hn ih =>
    set a := ϖ (n + 1)
    have hb : ϖ n = a * (a - y) ^ (p ^ ρ - 1) := by
      rw [← hT.2 n hn]; unfold g Yc
      simp [map_sub, aeval_X, aeval_C, y, a]
    -- v(ϖ_n) < 1 and v(y) ≤ v(ϖ_n)
    have hbpos : v (ϖ n) ≠ 0 := by
      intro h0; rw [h0, zero_pow (by positivity)] at ih; exact hy0 ih
    have hb1 : v (ϖ n) < 1 := by
      by_contra hc; push_neg at hc
      have : 1 ≤ v (ϖ n) ^ ((p ^ ρ) ^ (n - 1)) := one_le_pow₀ hc
      rw [← ih] at this; exact absurd hy1 (not_lt.mpr this)
    have hyleb : v y ≤ v (ϖ n) := by
      rw [ih]; exact pow_le_of_le_one zero_le' hb1.le (by positivity)
    by_cases hlt : v y < v a
    · have hs : v (a - y) = v a := v.map_sub_eq_of_lt_left hlt
      have : v (ϖ n) = v a ^ (p ^ ρ) := by
        rw [hb, v.map_mul, v.map_pow, hs, ← pow_succ', show p ^ ρ - 1 + 1 = p ^ ρ by omega]
      rw [ih, this, ← pow_mul, show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ, mul_comm]
    · exfalso; push_neg at hlt
      have hs : v (a - y) ≤ v y := by
        calc v (a - y) ≤ max (v a) (v y) := v.map_sub _ _
          _ = v y := max_eq_right hlt
      have : v (ϖ n) ≤ v y ^ (p ^ ρ) := by
        rw [hb, v.map_mul, v.map_pow]
        refine (mul_le_mul' hlt (pow_le_pow_left₀ zero_le' hs _)).trans_eq ?_
        rw [← pow_succ', show p ^ ρ - 1 + 1 = p ^ ρ by omega]
      have h2 : v y ^ (p ^ ρ) < v y := by
        calc v y ^ (p ^ ρ) ≤ v y ^ 2 := pow_le_pow_of_le_one zero_le' hy1.le hq
          _ < v y := by
            rw [sq]; exact mul_lt_of_lt_one_right (lt_of_le_of_ne zero_le' (Ne.symm hy0)) hy1
      exact absurd (hyleb.trans this) (not_le.mpr h2)

/-- **Non-vacuity**: every extension `L` of `F_q(Y)` carries a valuation trivial on `K` with
`v(Y) < 1` (Chevalley's extension theorem applied to `F_q[Y]_(Y)`). -/
theorem exists_isYadic : ∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ)
    (v : Valuation L Γ), IsYadic K v := by
  set P : Ideal (R K) := Ideal.span {X}
  have hP : P.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  set Rl := Localization.AtPrime P
  have hu : ∀ y : P.primeCompl, IsUnit (emb K (L := L) y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr ?_
    rw [Ne, map_eq_zero_iff _ (emb_injective K)]
    intro h0; exact y.2 (h0 ▸ P.zero_mem)
  let f : Rl →+* L := IsLocalization.lift (M := P.primeCompl) hu
  have hf : ∀ a : R K, f (algebraMap (R K) Rl a) = emb K a := fun a => IsLocalization.lift_eq hu a
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨_, inferInstance, A.valuation, ⟨fun c hc => ?_, ?_⟩⟩
  · have hU : IsUnit (algebraMap (R K) Rl (C c)) := by
      rw [IsLocalization.AtPrime.isUnit_to_map_iff Rl P]
      intro hm
      have hm' : C c ∈ Ideal.span {(X : R K)} := hm
      rw [Ideal.mem_span_singleton, X_dvd_iff, coeff_C_zero] at hm'; exact hc hm'
    have := (A.valuation_eq_one_iff _).mp (hU.map (f.codRestrict A.toSubring hA))
    rw [← hf]; exact this
  · have hN : ¬ IsUnit (algebraMap (R K) Rl X) := by
      rw [IsLocalization.AtPrime.isUnit_to_map_iff Rl P]
      exact fun h => h (Ideal.subset_span rfl)
    have hN' : ¬ IsUnit (f.codRestrict A.toSubring hA (algebraMap (R K) Rl X)) :=
      fun h => hN (hloc.map_nonunit _ h)
    have := (A.valuation_lt_one_iff _).mp
      ((IsLocalRing.mem_maximalIdeal _).mpr hN')
    rw [← hf]; exact this

end KW
