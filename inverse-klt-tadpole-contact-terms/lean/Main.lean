import Mathlib

open PowerSeries Finset

namespace KLTTad

/-! ## The contact terms, defined by the paper's recursion (contRec) with the tree seed -/

/-- the index pairs `(l, k)` of (contRec), minus the two terms that contain `κ_{L,n}` itself
times `κ_{0,1}` (which is `0`, see `kap_zero_one`) -/
def pairs (L n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (L + 1)) ×ˢ (Icc 1 n)).filter (fun p => ¬(p.1 = 0 ∧ p.2 = 1) ∧ ¬(p.1 = L ∧ p.2 = n))

/-- `κ_{L,n}`: (contRec) `κ_{L,n} = ∑_{l=0}^{L} ∑_{k=1}^{n} κ_{l,k} κ_{L-l,n-k+1} + κ_{L-1,n+1}`,
with `κ_{-1,·} = 0`, `κ_{L,0} = 0`, and the tree seed: the cubic vertex `+1` at `(L,n) = (0,3)`. -/
def kap (L n : ℕ) : ℚ :=
  if n = 0 then 0 else
    (∑ p ∈ (pairs L n).attach, kap p.1.1 p.1.2 * kap (L - p.1.1) (n + 1 - p.1.2))
    + (if L = 0 then (if n = 3 then 1 else 0) else kap (L - 1) (n + 1))
termination_by 2 * L + n
decreasing_by
  all_goals (try have h := p.2; simp only [pairs, mem_filter, mem_product, mem_range, mem_Icc] at h)
  all_goals omega

lemma kap_eq (L n : ℕ) (hn : 1 ≤ n) : kap L n =
    (∑ p ∈ pairs L n, kap p.1 p.2 * kap (L - p.1) (n + 1 - p.2))
    + (if L = 0 then (if n = 3 then 1 else 0) else kap (L - 1) (n + 1)) := by
  rw [kap, if_neg (by omega)]
  congr 1
  exact sum_attach (pairs L n) (fun p => kap p.1 p.2 * kap (L - p.1) (n + 1 - p.2))

lemma kap_n_zero (L : ℕ) : kap L 0 = 0 := by rw [kap, if_pos rfl]

lemma kap_zero_one : kap 0 1 = 0 := by
  rw [kap_eq 0 1 le_rfl]
  have : pairs 0 1 = ∅ := by decide
  simp [this]

/-- **(contRec)** exactly as printed, for `L ≥ 1`, `n ≥ 1` -/
theorem contRec (L n : ℕ) (hL : 1 ≤ L) (hn : 1 ≤ n) :
    kap L n = (∑ l ∈ range (L + 1), ∑ k ∈ Icc 1 n, kap l k * kap (L - l) (n - k + 1))
      + kap (L - 1) (n + 1) := by
  rw [kap_eq L n hn, if_neg (by omega), ← sum_product']
  congr 1
  unfold pairs
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  simp only [mem_product, mem_range, mem_Icc] at hp
  rw [show n - p.2 + 1 = n + 1 - p.2 by omega]
  split_ifs with h
  · rfl
  · rcases not_and_or.1 h with h | h
    · push_neg at h; obtain ⟨h1, h2⟩ := h
      rw [h1, h2, kap_zero_one, zero_mul]
    · push_neg at h; obtain ⟨h1, h2⟩ := h
      rw [h1, h2, Nat.sub_self, show n + 1 - n = 1 by omega, kap_zero_one, mul_zero]

/-- the tree level of (contRec): the seed `κ_{0,3} = 1` -/
theorem contRec_tree (n : ℕ) (hn : 1 ≤ n) :
    kap 0 n = (∑ k ∈ Icc 1 n, kap 0 k * kap 0 (n - k + 1)) + (if n = 3 then 1 else 0) := by
  rw [kap_eq 0 n hn, if_pos rfl]
  congr 1
  unfold pairs
  rw [sum_filter, show range (0 + 1) = {0} by rfl, singleton_product, sum_map]
  apply sum_congr rfl
  intro k hk
  simp only [mem_Icc] at hk
  simp only [Function.Embedding.sectR_apply, Nat.sub_zero, show n - k + 1 = n + 1 - k by omega]
  split_ifs with h
  · rfl
  · push_neg at h
    by_cases hk1 : k = 1
    · rw [hk1, kap_zero_one, zero_mul]
    · have := h (fun _ => hk1); rw [this.2, show n + 1 - n = 1 by omega, kap_zero_one, mul_zero]

/-- vanishing pattern (mLContPatt): `κ_{L,n} = 0` when `L + n` is even -/
theorem kap_even (L n : ℕ) (h : Even (L + n)) : kap L n = 0 := by
  induction' hm : 2 * L + n using Nat.strong_induction_on with m ih generalizing L n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact kap_n_zero L
  rw [kap_eq L n hn]
  have hs : ∑ p ∈ pairs L n, kap p.1 p.2 * kap (L - p.1) (n + 1 - p.2) = 0 := by
    apply sum_eq_zero; intro p hp
    simp only [pairs, mem_filter, mem_product, mem_range, mem_Icc] at hp
    rcases Nat.even_or_odd (p.1 + p.2) with he | ho
    · rw [ih (2 * p.1 + p.2) (by omega) p.1 p.2 he rfl, zero_mul]
    · have : Even (L - p.1 + (n + 1 - p.2)) := by
        rcases ho with ⟨r, hr⟩; rcases h with ⟨s, hs⟩; exact ⟨s - r, by omega⟩
      rw [ih _ (by omega) _ _ this rfl, mul_zero]
  rw [hs, zero_add]
  split_ifs with h0 h3
  · exfalso; rcases h with ⟨s, hs⟩; omega
  · rfl
  · exact ih _ (by omega) _ _ (by rcases h with ⟨s, hs⟩; exact ⟨s, by omega⟩) rfl

/-! ## Generating function -/

abbrev R := PowerSeries ℚ

/-- `ħ` -/
noncomputable abbrev hb : R := PowerSeries.X

/-- `G(ħ, φ) = ∑_{L,n} κ_{L,n} ħ^L φ^{n-1}`, as a power series in `φ` over `ℚ⟦ħ⟧` -/
noncomputable def G : PowerSeries R := PowerSeries.mk fun m => PowerSeries.mk fun L => kap L (m + 1)

/-- `G₀ = K₁(ħ) = ∑_L κ_{L,1} ħ^L` -/
noncomputable def G0 : R := PowerSeries.mk fun L => kap L 1

lemma coeff_G (m L : ℕ) : coeff L (coeff m G) = kap L (m + 1) := by simp [G]

lemma coeff_zero_G : coeff 0 G = G0 := by ext L; simp [G, G0]

lemma constG : constantCoeff G = G0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_zero_G

lemma sum_Icc_shift (n : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Icc 1 (n + 1), f k = ∑ a ∈ range (n + 1), f (a + 1) := by
  rw [range_eq_Ico, Finset.sum_Ico_add' f 0 (n + 1) 1, zero_add]
  congr 1

/-- the row identity behind the functional equation -/
lemma row (j L : ℕ) : kap L (j + 1) =
    (∑ a ∈ range (j + 1), ∑ l ∈ range (L + 1), kap l (a + 1) * kap (L - l) (j - a + 1))
    + (if L = 0 then (if j = 2 then 1 else 0) else kap (L - 1) (j + 2)) := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    rw [contRec_tree (j + 1) (by omega), sum_Icc_shift]
    simp only [zero_add, range_one, sum_singleton, Nat.sub_zero, if_true]
    congr 1
    · apply sum_congr rfl; intro a ha; rw [mem_range] at ha
      rw [show j + 1 - (a + 1) + 1 = j - a + 1 by omega]
    · simp
  · rw [contRec L (j + 1) hL (by omega), if_neg (by omega), sum_comm]
    congr 1
    rw [sum_Icc_shift]
    apply sum_congr rfl; intro a ha; rw [mem_range] at ha
    apply sum_congr rfl; intro l _
    rw [show j + 1 - (a + 1) + 1 = j - a + 1 by omega]

/-- **functional equation**: `φ G = φ G² + φ³ + ħ (G − G₀)` -/
theorem funeq : X * G = X * G ^ 2 + X ^ 3 + C hb * (G - C G0) := by
  ext m L
  rcases m with _ | j
  · simp [constG]
  · simp only [map_add]
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_X_pow, coeff_C_mul, map_sub, coeff_C,
      if_neg (Nat.succ_ne_zero j), sub_zero, coeff_G, row j L, pow_two, coeff_mul, map_sum,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, add_assoc]
    congr 1
    · apply sum_congr rfl; intro a ha; rw [mem_range] at ha
      rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply sum_congr rfl; intro l _
      simp only [coeff_G]
    · rcases L with _ | L
      · simp [coeff_C, show (j + 1 = 3 ↔ j = 2) by omega]
      · rw [if_neg (Nat.succ_ne_zero L), show (hb : R) = X from rfl, coeff_succ_X_mul, coeff_G,
          Nat.add_sub_cancel]
        have : coeff (L + 1) (if j + 1 = 3 then (1 : R) else 0) = 0 := by split_ifs <;> simp
        rw [this, zero_add]

/-! ## The discriminant equation for `G₀` -/

/-- `D(ħ, y) = 64ħ⁴ + ħ²(432y⁴ − 864y³ + 504y² − 72y − 1) + y − y²` -/
def Dpol {T : Type*} [CommRing T] (h y : T) : T :=
  64 * h ^ 4 + h ^ 2 * (432 * y ^ 4 - 864 * y ^ 3 + 504 * y ^ 2 - 72 * y - 1) + y - y ^ 2

open PowerSeries in
lemma W_sq : (2 * X * G - X + C hb) ^ 2 =
    -4 * X ^ 4 + X ^ 2 + (4 * C hb * C G0 - 2 * C hb) * X + C hb ^ 2 := by
  linear_combination (-4 * X) * funeq

lemma deriv_P : (derivative (R := R)) (-4 * X ^ 4 + X ^ 2 + (4 * C hb * C G0 - 2 * C hb) * X + C hb ^ 2 : PowerSeries R)
    = -16 * X ^ 3 + 2 * X + (4 * C hb * C G0 - 2 * C hb) := by
  have hC : ∀ a : R, (derivative (R := R)) (C a) = 0 := fun a => derivative_C
  have h4 : (derivative (R := R)) ((4 : PowerSeries R)) = 0 := by
    have := hC 4; rwa [map_ofNat] at this
  have h2 : (derivative (R := R)) ((2 : PowerSeries R)) = 0 := by
    have := hC 2; rwa [map_ofNat] at this
  simp only [map_add, map_neg, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hC, h4, h2,
    derivative_X, smul_eq_mul]
  ring

/-- Bezout: `A·P + B·P' = Res(P,P') = 1024 ħ² D(G₀)` -/
lemma bezout (p h y : PowerSeries R) :
    (65536*h^4 - 196608*h^3*p*y + 98304*h^3*p + 589824*h^2*p^2*y^2 - 589824*h^2*p^2*y + 114688*h^2*p^2 - 98304*h^2*y^2 + 98304*h^2*y - 16384*h^2 + 4096*h*p*y - 2048*h*p - 2048*p^2 + 256) * (-4 * p ^ 4 + p ^ 2 + (4 * h * y - 2 * h) * p + h ^ 2)
    + (-16384*h^4*p + 49152*h^3*p^2*y - 24576*h^3*p^2 + 110592*h^3*y^3 - 165888*h^3*y^2 + 70656*h^3*y - 7680*h^3 - 147456*h^2*p^3*y^2 + 147456*h^2*p^3*y - 28672*h^2*p^3 + 43008*h^2*p*y^2 - 43008*h^2*p*y + 7680*h^2*p - 1024*h*p^2*y + 512*h*p^2 - 256*h*y + 128*h + 512*p^3 - 128*p) * (-16 * p ^ 3 + 2 * p + (4 * h * y - 2 * h)) = 1024 * h ^ 2 * Dpol h y := by
  unfold Dpol; ring

/-- `W = 2φG − φ + ħ` divides no nonzero constant -/
lemma W_dvd_const : ∀ n (V : PowerSeries R) (c : R),
    (2 * X * G - X + C hb) * V = C c → coeff n c = 0 := by
  intro n
  induction n with
  | zero =>
    intro V c h
    have := congrArg (fun f => constantCoeff (coeff 0 f)) h
    simpa [coeff_C] using this.symm
  | succ n ih =>
    intro V c h
    -- reduce modulo ħ
    have hmap := congrArg (PowerSeries.map (constantCoeff (R := ℚ))) h
    simp only [map_mul, map_sub, map_add, map_ofNat, PowerSeries.map_X, PowerSeries.map_C] at hmap
    have hcG : constantCoeff (PowerSeries.map (constantCoeff (R := ℚ)) G) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_G,
        ← coeff_zero_eq_constantCoeff_apply]; simp [G0, kap_zero_one]
    have hc0 : constantCoeff c = 0 := by
      have := congrArg constantCoeff hmap
      simpa [hcG] using this.symm
    have hVm : PowerSeries.map (constantCoeff (R := ℚ)) V = 0 := by
      have hu : IsUnit (2 * PowerSeries.map (constantCoeff (R := ℚ)) G - 1) := by
        rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hcG]
      have h1 : (constantCoeff hb) = 0 := by simp [hb]
      rw [h1, map_zero, add_zero, hc0, map_zero,
        show (2 * X * PowerSeries.map (constantCoeff (R := ℚ)) G - X) =
          X * (2 * PowerSeries.map (constantCoeff (R := ℚ)) G - 1) by ring, mul_assoc] at hmap
      have := (mul_eq_zero.1 hmap).resolve_left X_ne_zero
      exact (mul_eq_zero.1 this).resolve_left hu.ne_zero
    -- divide by ħ
    set V' : PowerSeries R := PowerSeries.mk fun i => PowerSeries.mk fun L => coeff (L + 1) (coeff i V)
    set c' : R := PowerSeries.mk fun L => coeff (L + 1) c
    have hV : V = C hb * V' := by
      ext i L
      rw [coeff_C_mul]
      rcases L with _ | L
      · have := congrArg (coeff i) hVm
        simpa [coeff_map] using this
      · simp [V', hb, coeff_succ_X_mul]
    have hc : c = hb * c' := by
      ext L; rcases L with _ | L
      · simpa using hc0
      · simp [c', hb, coeff_succ_X_mul]
    have h' : C hb * ((2 * X * G - X + C hb) * V' - C c') = 0 := by
      rw [hV, hc, map_mul] at h; linear_combination h
    have h'' : (2 * X * G - X + C hb) * V' = C c' := by
      have hne : (C hb : PowerSeries R) ≠ 0 := by
        intro h0; have := congrArg (coeff 0) h0; simp [hb] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hne)
    have := ih V' c' h''
    rw [hc, show hb = (X : R) from rfl, coeff_succ_X_mul]
    simpa [c'] using this

/-- **`D(ħ, G₀) = 0`** -/
theorem D_G0 : Dpol hb G0 = 0 := by
  set W : PowerSeries R := 2 * X * G - X + C hb
  have hP := W_sq
  have hd : (derivative (R := R)) (W ^ 2) = 2 * W * (derivative (R := R)) W := by
    rw [derivative_pow]; push_cast; ring
  rw [hP, deriv_P] at hd
  have hb' := bezout X (C hb) (C G0)
  rw [← hP, hd] at hb'
  have key : W * ((65536*C hb^4 - 196608*C hb^3*X*C G0 + 98304*C hb^3*X + 589824*C hb^2*X^2*C G0^2 - 589824*C hb^2*X^2*C G0 + 114688*C hb^2*X^2 - 98304*C hb^2*C G0^2 + 98304*C hb^2*C G0 - 16384*C hb^2 + 4096*C hb*X*C G0 - 2048*C hb*X - 2048*X^2 + 256) * W + (-16384*C hb^4*X + 49152*C hb^3*X^2*C G0 - 24576*C hb^3*X^2 + 110592*C hb^3*C G0^3 - 165888*C hb^3*C G0^2 + 70656*C hb^3*C G0 - 7680*C hb^3 - 147456*C hb^2*X^3*C G0^2 + 147456*C hb^2*X^3*C G0 - 28672*C hb^2*X^3 + 43008*C hb^2*X*C G0^2 - 43008*C hb^2*X*C G0 + 7680*C hb^2*X - 1024*C hb*X^2*C G0 + 512*C hb*X^2 - 256*C hb*C G0 + 128*C hb + 512*X^3 - 128*X) * 2 * (derivative (R := R)) W) = C (1024 * hb ^ 2 * Dpol hb G0) := by
    rw [show C (1024 * hb ^ 2 * Dpol hb G0) = 1024 * C hb ^ 2 * Dpol (C hb) (C G0) by
      simp [Dpol, map_ofNat]]
    rw [← hb']; ring
  have h0 : 1024 * hb ^ 2 * Dpol hb G0 = 0 := by
    ext n; rw [map_zero]; exact W_dvd_const n _ _ key
  have hh : (1024 * hb ^ 2 : R) ≠ 0 := by
    intro h; have := congrArg (coeff 2) h
    rw [show (1024 : R) = C 1024 from (map_ofNat C 1024).symm, coeff_C_mul, hb, coeff_X_pow] at this
    norm_num at this
  exact (mul_eq_zero.1 h0).resolve_left hh

/-! ## Uniqueness of the root of `D` -/

theorem D_unique (y₁ y₂ : R) (h₁ : constantCoeff y₁ = 0) (h₂ : constantCoeff y₂ = 0)
    (e₁ : Dpol hb y₁ = 0) (e₂ : Dpol hb y₂ = 0) : y₁ = y₂ := by
  set E : R := 1 - y₁ - y₂ + hb ^ 2 * (432 * (y₁ ^ 3 + y₁ ^ 2 * y₂ + y₁ * y₂ ^ 2 + y₂ ^ 3)
    - 864 * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) + 504 * (y₁ + y₂) - 72)
  have hE : (y₁ - y₂) * E = 0 := by
    have : Dpol hb y₁ - Dpol hb y₂ = (y₁ - y₂) * E := by unfold Dpol; ring
    rw [← this, e₁, e₂, sub_zero]
  have hE0 : E ≠ 0 := by
    intro h0; have := congrArg constantCoeff h0
    simp [E, h₁, h₂, hb] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_right hE0)

/-! ## The closed form -/

/-- `D` written through `s = ħ²` -/
def Dpol2 {T : Type*} [CommRing T] (s y : T) : T :=
  64 * s ^ 2 + s * (432 * y ^ 4 - 864 * y ^ 3 + 504 * y ^ 2 - 72 * y - 1) + y - y ^ 2

lemma Dpol_eq (h y : R) : Dpol h y = Dpol2 (h ^ 2) y := by unfold Dpol Dpol2; ring

/-- `f k = binom(3/2, k)` -/
noncomputable def f (k : ℕ) : ℚ := Ring.choose (3 / 2 : ℚ) k

lemma sm (a : ℚ) (n : ℕ) : (descPochhammer ℤ n).smeval a = (descPochhammer ℚ n).eval a := by
  rw [← descPochhammer_map (Int.castRingHom ℚ), Polynomial.eval_map,
    ← Polynomial.eval₂_smulOneHom_eq_smeval]
  congr 1; exact Subsingleton.elim _ _

lemma choose_ratio (a : ℚ) (k : ℕ) :
    Ring.choose a (k + 1) * (k + 1) = Ring.choose a k * (a - k) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul, sm, sm,
    descPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

lemma f_zero : f 0 = 1 := by simp [f]

lemma f_succ (k : ℕ) : f (k + 1) = f k * (3 / 2 - k) / (k + 1) := by
  rw [eq_div_iff (by positivity), f, f, choose_ratio]

lemma catalan_ratio (n : ℕ) : ((catalan (n + 1) : ℕ) : ℚ) * (n + 2) = catalan n * (2 * (2 * n + 1)) := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 := Nat.succ_mul_centralBinom_succ n
  have h1' : ((n + 1 + 1 : ℕ) : ℚ) * catalan (n + 1) = (n + 1).centralBinom := by exact_mod_cast h1
  have h2' : ((n + 1 : ℕ) : ℚ) * catalan n = n.centralBinom := by exact_mod_cast h2
  have h3' : ((n + 1 : ℕ) : ℚ) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
    exact_mod_cast h3
  have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at h1' h2' h3' hn
  apply mul_left_cancel₀ hn
  rw [← h2'] at h3'; rw [← h1'] at h3'
  linear_combination h3'

/-- the paper's conjectured value `κ_{2l,1} = ½ · 3^l/(4l−1) · C_{2l}` -/
noncomputable def cc (l : ℕ) : ℚ := if l = 0 then 0 else 1 / 2 * (3 ^ l / (4 * l - 1)) * catalan (2 * l)

lemma cc_eq (l : ℕ) (hl : 1 ≤ l) : 3 * cc l = -(48 ^ l) * f (2 * l + 1) := by
  induction l, hl using Nat.le_induction with
  | base =>
    simp only [cc, if_neg one_ne_zero]
    rw [show 2 * 1 + 1 = 0 + 1 + 1 + 1 by rfl, f_succ, f_succ, f_succ, f_zero, show 2 * 1 = 2 by rfl,
      catalan_two]
    push_cast; norm_num
  | succ l hl ih =>
    simp only [cc, if_neg (by omega : l ≠ 0), if_neg (by omega : l + 1 ≠ 0)] at ih ⊢
    have r1 := catalan_ratio (2 * l + 1)
    have r0 := catalan_ratio (2 * l)
    have hl' : (1 : ℚ) ≤ l := by exact_mod_cast hl
    have d1 : (4 * (l : ℚ) - 1) ≠ 0 := by linarith
    have d2 : (4 * ((l : ℚ) + 1) - 1) ≠ 0 := by linarith
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring] at ⊢
    rw [show 2 * l + 1 + 1 + 1 = (2 * l + 1) + 1 + 1 by ring, f_succ, f_succ]
    push_cast at r1 r0 ih ⊢
    have hC2 : ((catalan (2 * l + 1 + 1) : ℕ) : ℚ) =
        4 * (4 * l + 1) * (4 * l + 3) * catalan (2 * l) / ((2 * l + 2) * (2 * l + 3)) := by
      rw [eq_div_iff (by positivity)]
      linear_combination (2 * (l : ℚ) + 2) * r1 + 2 * (4 * (l : ℚ) + 3) * r0
    have hC0 : ((catalan (2 * l) : ℕ) : ℚ) = -(48 ^ l) * f (2 * l + 1) * (2 * (4 * l - 1)) / (3 * 3 ^ l) := by
      rw [eq_div_iff (by positivity), ← ih]; field_simp
    rw [hC2, hC0]
    field_simp
    ring

/-- `a = (1+x)^{1/2}` -/
noncomputable def sa : R := PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
/-- `b = (1−x)^{1/2}` -/
noncomputable def sb : R := rescale (-1 : ℚ) sa

lemma sa_sq : sa ^ 2 = 1 + X := by
  rw [sq, sa, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) by norm_num,
    binomialSeries_nat, pow_one]

lemma sb_sq : sb ^ 2 = 1 - X := by
  rw [sb, ← map_pow, sa_sq, map_add, map_one, rescale_X]; simp; ring

lemma sa_cube : sa ^ 3 = PowerSeries.binomialSeries ℚ (3 / 2 : ℚ) := by
  rw [pow_three, sa, ← binomialSeries_add, ← binomialSeries_add]; norm_num

lemma coeff_sa3 (k : ℕ) : coeff k (sa ^ 3) = f k := by
  rw [sa_cube, binomialSeries_coeff, smul_eq_mul, mul_one, f]

lemma coeff_sb3 (k : ℕ) : coeff k (sb ^ 3) = (-1) ^ k * f k := by
  rw [sb, ← map_pow, coeff_rescale, coeff_sa3]

/-- `γ(z) = ∑_{l≥1} cc l · z^l` (so `G₀ = γ(ħ²)`) -/
noncomputable def gam : R := PowerSeries.mk cc

/-- `x ↦ γ(x²/48)`, i.e. `G₀` at `ħ = x/(4√3)` -/
noncomputable def gx : R := expand 2 two_ne_zero (rescale (1 / 48 : ℚ) gam)

lemma coeff_gx (m : ℕ) : coeff m gx = if 2 ∣ m then (1 / 48 : ℚ) ^ (m / 2) * cc (m / 2) else 0 := by
  rw [gx, coeff_expand]; split_ifs <;> simp [coeff_rescale, gam]

/-- **closed form**: `6x·K₁ = 3x + (1−x)^{3/2} − (1+x)^{3/2}`, i.e.
`K₁ = ½ + ((1−x)^{3/2} − (1+x)^{3/2})/(6x)` with `x = 4√3 ħ` -/
theorem closed_form_x : 6 * X * gx = 3 * X + (sb ^ 3 - sa ^ 3) := by
  ext n
  rcases n with _ | m
  · have h1 := coeff_sa3 0; have h2 := coeff_sb3 0
    rw [coeff_zero_eq_constantCoeff_apply] at h1 h2
    simp [h1, h2]
  · rw [show (6 * X * gx : R) = C 6 * (X * gx) by rw [map_ofNat]; ring, coeff_C_mul, coeff_succ_X_mul,
      map_add, map_sub, coeff_sa3, coeff_sb3, show (3 * X : R) = C 3 * X ^ 1 by rw [map_ofNat, pow_one],
      coeff_C_mul_X_pow, coeff_gx]
    rcases Nat.even_or_odd m with ⟨l, hl⟩ | ⟨l, hl⟩
    · subst hl
      rw [if_pos ⟨l, by ring⟩, show (l + l) / 2 = l by omega, show l + l + 1 = 2 * l + 1 by ring]
      rcases Nat.eq_zero_or_pos l with h0 | hpos
      · subst h0; simp [cc, f_succ, f_zero]; norm_num
      · rw [if_neg (by omega), pow_succ, pow_mul]
        have := cc_eq l hpos
        simp only [neg_one_sq, one_pow, one_mul]
        have h48 : (48 : ℚ) ^ l ≠ 0 := by positivity
        field_simp
        rw [div_pow, one_pow]
        field_simp
        linear_combination 2 * this
    · subst hl
      rw [if_neg (by omega), if_neg (by omega), show 2 * l + 1 + 1 = 2 * (l + 1) by ring, pow_mul]
      simp

/-- `D(x²/48, γ̃) = 0` -/
lemma D_gx : Dpol2 (C (1 / 48 : ℚ) * X ^ 2) gx = 0 := by
  set u : R := X * gx
  set c : R := C (1 / 48 : ℚ)
  have hT : 6 * u - 3 * X - sb ^ 3 + sa ^ 3 = 0 := by
    have := closed_form_x; simp only [u]; linear_combination this
  have hc : 48 * c - 1 = 0 := by
    simp only [c]; rw [← map_ofNat C 48, ← map_mul, ← map_one C, ← map_sub]; norm_num
  have ha : sa ^ 2 - 1 - X = 0 := by rw [sa_sq]; ring
  have hb2 : sb ^ 2 - 1 + X = 0 := by rw [sb_sq]; ring
  have key : 144 * X ^ 4 * Dpol2 (c * X ^ 2) gx =
      144 * (64 * c ^ 2 * X ^ 8 + c * X ^ 2 * (432 * u ^ 4 - 864 * X * u ^ 3 + 504 * X ^ 2 * u ^ 2
        - 72 * X ^ 3 * u - X ^ 4) + X ^ 3 * u - X ^ 2 * u ^ 2) := by
    simp only [u]; unfold Dpol2; ring
  have key2 : 144 * (64 * c ^ 2 * X ^ 8 + c * X ^ 2 * (432 * u ^ 4 - 864 * X * u ^ 3 + 504 * X ^ 2 * u ^ 2
        - 72 * X ^ 3 * u - X ^ 4) + X ^ 3 * u - X ^ 2 * u ^ 2) = 0 := by
    linear_combination (432*X^5*c + 144*X^4*sa^3*c - 144*X^4*sb^3*c + 4320*X^4*c*u - 144*X^3*sa^6*c + 288*X^3*sa^3*sb^3*c + 1728*X^3*sa^3*c*u - 144*X^3*sb^6*c - 1728*X^3*sb^3*c*u - 15552*X^3*c*u^2 + 12*X^3 - 48*X^2*sa^9*c + 144*X^2*sa^6*sb^3*c + 288*X^2*sa^6*c*u - 144*X^2*sa^3*sb^6*c - 576*X^2*sa^3*sb^3*c*u - 1728*X^2*sa^3*c*u^2 + 4*X^2*sa^3 + 48*X^2*sb^9*c + 288*X^2*sb^6*c*u + 1728*X^2*sb^3*c*u^2 - 4*X^2*sb^3 + 10368*X^2*c*u^3 - 24*X^2*u) * hT + (192*X^8*c + 4*X^8 + 24*X^6 - 12*X^4*sa^6 + 24*X^4*sa^3*sb^3 - 12*X^4*sb^6 + X^2*sa^12 - 4*X^2*sa^9*sb^3 + 6*X^2*sa^6*sb^6 - 4*X^2*sa^3*sb^9 + X^2*sb^12) * hc + (X^7 + X^6*sa^2 - 7*X^6 + X^5*sa^4 - 8*X^5*sa^2 - 4*X^5*sa*sb^3 - 14*X^5 + X^4*sa^6 - 9*X^4*sa^4 - 4*X^4*sa^3*sb^3 - 6*X^4*sa^2 + 12*X^4*sa*sb^3 + 6*X^4*sb^6 - 6*X^4 + X^3*sa^8 + 2*X^3*sa^6 - 4*X^3*sa^5*sb^3 + 3*X^3*sa^4 - 8*X^3*sa^3*sb^3 + 6*X^3*sa^2*sb^6 - 12*X^3*sa*sb^3 + 12*X^3*sb^6 - 3*X^3 + X^2*sa^10 + X^2*sa^8 - 4*X^2*sa^7*sb^3 + X^2*sa^6 - 4*X^2*sa^5*sb^3 + 6*X^2*sa^4*sb^6 - 3*X^2*sa^4 - 4*X^2*sa^3*sb^3 + 6*X^2*sa^2*sb^6 - 3*X^2*sa^2 - 4*X^2*sa*sb^9 + 4*X^2*sa*sb^3 + 6*X^2*sb^6 - 3*X^2) * ha + (5*X^7 - 5*X^6*sb^2 - X^6 - 4*X^5*sa*sb^3 + 5*X^5*sb^4 - 4*X^5*sb^2 + 2*X^5 + 4*X^4*sa*sb^5 + 4*X^4*sa*sb^3 + X^4*sb^6 + 9*X^4*sb^4 - 6*X^4*sb^2 - 18*X^4 - 4*X^3*sa*sb^7 + 4*X^3*sa*sb^3 - X^3*sb^8 - 2*X^3*sb^6 + 15*X^3*sb^4 + 12*X^3*sb^2 + 9*X^3 - 4*X^2*sa*sb^7 - 4*X^2*sa*sb^5 - 4*X^2*sa*sb^3 + X^2*sb^10 + X^2*sb^8 + X^2*sb^6 + 3*X^2*sb^4 + 3*X^2*sb^2 + 3*X^2) * hb2
  rw [key2] at key
  have hne : (144 * X ^ 4 : R) ≠ 0 := by
    intro h; have := congrArg (coeff 4) h
    rw [← map_ofNat C 144, coeff_C_mul, coeff_X_pow] at this; norm_num at this
  exact (mul_eq_zero.1 key).resolve_left hne

lemma expand_inj : Function.Injective (expand 2 two_ne_zero : R →ₐ[ℚ] R) := by
  rw [injective_iff_map_eq_zero]
  intro p hp; ext n
  have := congrArg (coeff (2 * n)) hp
  rw [coeff_expand_mul] at this
  simpa using this

lemma rescale_inj : Function.Injective (rescale (1 / 48 : ℚ)) := by
  intro p q h
  have := congrArg (rescale (48 : ℚ)) h
  rwa [rescale_rescale, rescale_rescale, show (1 / 48 : ℚ) * 48 = 1 by norm_num,
    rescale_one, RingHom.id_apply, RingHom.id_apply] at this

lemma D_gam : Dpol2 X gam = 0 := by
  apply rescale_inj; apply expand_inj
  have : expand 2 two_ne_zero (rescale (1 / 48 : ℚ) (Dpol2 X gam)) = Dpol2 (C (1 / 48 : ℚ) * X ^ 2) gx := by
    simp only [Dpol2, map_add, map_sub, map_mul, map_pow, map_ofNat, rescale_X, map_one, gx]
    rw [show ((expand 2 two_ne_zero) (C (1 / 48 : ℚ))) = C (1/48 : ℚ) from expand_C _ _ _,
      expand_X]
  rw [this, D_gx, map_zero, map_zero]

/-- **`G₀ = γ(ħ²)`** -/
theorem G0_eq : G0 = expand 2 two_ne_zero gam := by
  apply D_unique
  · rw [← coeff_zero_eq_constantCoeff_apply]; simp [G0, kap_zero_one]
  · rw [constantCoeff_expand]; simp [gam, cc, ← coeff_zero_eq_constantCoeff_apply]
  · exact D_G0
  · rw [Dpol_eq, show hb ^ 2 = expand 2 two_ne_zero X from (expand_X _ _).symm]
    have : Dpol2 (expand 2 two_ne_zero X) (expand 2 two_ne_zero gam) = expand 2 two_ne_zero (Dpol2 X gam) := by
      simp only [Dpol2, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
    rw [expand_X] at this ⊢; rw [this, D_gam, map_zero]

/-- **Conjecture (K1conj), coefficient form**: `κ_{2l,1} = ½ · 3^l/(4l−1) · C_{2l}` for `l ≥ 1` -/
theorem K1conj (l : ℕ) (hl : 1 ≤ l) : kap (2 * l) 1 = 1 / 2 * (3 ^ l / (4 * l - 1)) * catalan (2 * l) := by
  have := congrArg (coeff (2 * l)) G0_eq
  rw [coeff_expand_mul] at this
  simp only [G0, coeff_mk, gam, cc, if_neg (by omega : l ≠ 0)] at this
  exact this

/-- odd loop orders: `κ_{2l+1,1} = 0` -/
theorem K1_odd (l : ℕ) : kap (2 * l + 1) 1 = 0 := kap_even _ _ ⟨l + 1, by ring⟩

/-! ## The seed reproduces the paper's tree data `κ_{0,2k+1} = C_{k-1}` -/

lemma tree_funeq : (PowerSeries.map (constantCoeff (R := ℚ)) G) =
    (PowerSeries.map (constantCoeff (R := ℚ)) G) ^ 2 + X ^ 2 := by
  have h := congrArg (PowerSeries.map (constantCoeff (R := ℚ))) funeq
  have h1 : constantCoeff hb = 0 := by simp [hb]
  simp only [map_mul, map_add, map_sub, map_pow, PowerSeries.map_X, PowerSeries.map_C, h1,
    map_zero, zero_mul, add_zero] at h
  have h2 : X * ((PowerSeries.map (constantCoeff (R := ℚ)) G) -
      ((PowerSeries.map (constantCoeff (R := ℚ)) G) ^ 2 + X ^ 2)) = 0 := by
    linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left X_ne_zero)

theorem tree_catalan (k : ℕ) : kap 0 (2 * k + 3) = catalan k := by
  set Tm := PowerSeries.map (constantCoeff (R := ℚ)) G
  set Cq : R := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries
  have hC : Cq ^ 2 * X + 1 = Cq := by
    have := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
    simpa [Cq] using this
  set T2 : R := expand 2 two_ne_zero (X * Cq)
  have hT2 : T2 = T2 ^ 2 + X ^ 2 := by
    have : X * Cq = (X * Cq) ^ 2 + X := by linear_combination (-X) * hC
    have := congrArg (expand 2 two_ne_zero) this
    simpa [T2, map_add, map_pow, expand_X] using this
  have hT : Tm = T2 := by
    have h0 : constantCoeff Tm = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [Tm, coeff_map, coeff_zero_G, G0,
        ← coeff_zero_eq_constantCoeff_apply, kap_zero_one]
    have h0' : constantCoeff T2 = 0 := by simp [T2, constantCoeff_expand]
    have e : (Tm - T2) * (1 - Tm - T2) = 0 := by linear_combination tree_funeq - hT2
    have hu : (1 - Tm - T2) ≠ 0 := by
      intro h; have := congrArg constantCoeff h; simp [h0, h0'] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hu)
  have := congrArg (coeff (2 * (k + 1))) hT
  rw [coeff_expand_mul, coeff_succ_X_mul] at this
  simp only [Tm, coeff_map, Cq, catalanSeries_coeff] at this
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_G, show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at this
  simpa using this

end KLTTad
