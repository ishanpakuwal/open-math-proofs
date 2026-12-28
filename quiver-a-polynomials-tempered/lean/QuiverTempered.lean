/-
AI-assisted proof (Claude).

Conjecture 4.1 of H. Noshchenko, "Combinatorics of Nahm sums, quiver resultants and the K-theoretic condition"
(arXiv 2007.15398, JHEP 03 (2021) 236): quiver A-polynomials are tempered, for every symmetric matrix `C`.

Definitions to compare with the paper: `Nahm`, `IsQuiverResultant`, `quiverA`, `coeffAt`, `IsEdge`, `facePoly`, `IsTempered`.
Main theorem: `quiverA_tempered`. Also: `quiverA_unit_circle`, `face_roots`, `exists_isQuiverResultant`,
`isQuiverResultant_unique`. Lean 4.36.0, Mathlib v4.36.0.
-/
import Mathlib

namespace Tempered
open Finset

/-! ### Extending homomorphisms to `ℚ` -/

/-- A homomorphism `W → ℚ` extends along `f : W → G/H` as soon as this makes sense, since `ℚ` is divisible. -/
lemma extend {G W : Type} [CommGroup G] [CommGroup W] (H : Subgroup G) (f : W →* G) (g : W →* Multiplicative ℚ)
    (h : ∀ w, f w ∈ H → g w = 1) :
    ∃ k : G →* Multiplicative ℚ, (∀ x ∈ H, k x = 1) ∧ ∀ w, k (f w) = g w := by
  let F : W →* G ⧸ H := (QuotientGroup.mk' H).comp f
  have hF : F.ker ≤ g.ker := by
    intro w hw
    rw [MonoidHom.mem_ker] at hw ⊢
    exact h w ((QuotientGroup.eq_one_iff _).1 hw)
  let i : (W ⧸ F.ker) →* G ⧸ H := QuotientGroup.kerLift F
  have hi : Function.Injective i := QuotientGroup.kerLift_injective F
  let g' : (W ⧸ F.ker) →* Multiplicative ℚ := QuotientGroup.lift F.ker g hF
  obtain ⟨k, hk⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom
    (MonoidHom.toAdditive i) hi (MonoidHom.toAdditiveLeft g')
  refine ⟨(AddMonoidHom.toMultiplicativeRight k).comp (QuotientGroup.mk' H), ?_, ?_⟩
  · intro x hx
    have : QuotientGroup.mk' H x = 1 := (QuotientGroup.eq_one_iff _).2 hx
    rw [MonoidHom.comp_apply, this, map_one]
  · intro w
    exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun hk (Additive.ofMul (QuotientGroup.mk w)))

/-- an element without a power in `H` is detected by a homomorphism to `ℚ` that kills `H` -/
lemma detect {G : Type} [CommGroup G] (H : Subgroup G) (r : G) (hr : ∀ n : ℕ, 0 < n → r ^ n ∉ H) :
    ∃ k : G →* Multiplicative ℚ, (∀ x ∈ H, k x = 1) ∧ k r ≠ 1 := by
  have h0 : ∀ n : ℤ, r ^ n ∈ H → n = 0 := by
    intro n hn
    by_contra h
    apply hr n.natAbs (Int.natAbs_pos.2 h)
    rcases Int.natAbs_eq n with h1 | h1
    · rw [h1, zpow_natCast] at hn; exact hn
    · rw [h1, zpow_neg, zpow_natCast] at hn; exact (H.inv_mem_iff).1 hn
  obtain ⟨k, h1, h2⟩ := extend H (zpowersHom G r)
    (AddMonoidHom.toMultiplicative (Int.castAddHom ℚ)) (by
      intro w hw
      have : w.toAdd = 0 := h0 _ (by simpa [zpowersHom_apply] using hw)
      have hw1 : w = 1 := this
      rw [hw1, map_one])
  refine ⟨k, h1, ?_⟩
  have := h2 (Multiplicative.ofAdd 1)
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one] at this
  rw [this]
  intro h
  have h3 : ((1 : ℤ) : ℚ) = 0 := congrArg Multiplicative.toAdd h
  norm_num at h3

/-! ### Valuation rings centred at a point -/

/-- If evaluation `ev : R → F` factors through the image of `Φ : R → K`, then some valuation ring of `K` is
centred at the point: `Φ r` is a unit when `ev r ≠ 0` and a non-unit when `ev r = 0`. -/
lemma centre {R K F : Type} [CommRing R] [Field K] [Field F] (Φ : R →+* K) (ev : R →+* F)
    (h : RingHom.ker Φ ≤ RingHom.ker ev) :
    ∃ B : ValuationSubring K, (∀ r, ev r = 0 → B.valuation (Φ r) < 1) ∧ ∀ r, ev r ≠ 0 → B.valuation (Φ r) = 1 := by
  let S := Φ.range
  let ψ : R →+* S := Φ.rangeRestrict
  have hψ : Function.Surjective ψ := Φ.rangeRestrict_surjective
  have hker : RingHom.ker ψ ≤ RingHom.ker ev := by rw [Φ.ker_rangeRestrict]; exact h
  let e : S →+* F := ψ.liftOfSurjective hψ ⟨ev, hker⟩
  have he : ∀ r, e (ψ r) = ev r := fun r => ψ.liftOfRightInverse_comp_apply _ _ ⟨ev, hker⟩ r
  let P : Ideal S := RingHom.ker e
  have : P.IsPrime := RingHom.ker_isPrime e
  obtain ⟨B, hB, hloc⟩ := (LocalSubring.ofPrime S P).exists_le_valuationSubring
  have hSB : ∀ r, Φ r ∈ (LocalSubring.ofPrime S P).toSubring := fun r => LocalSubring.le_ofPrime S P (ψ r).2
  have hmem : ∀ r, Φ r ∈ B := fun r => hB (hSB r)
  have hunit : ∀ r, IsUnit (algebraMap S (LocalSubring.ofPrime S P).toSubring (ψ r)) ↔ ev r ≠ 0 := by
    intro r
    rw [IsLocalization.AtPrime.isUnit_to_map_iff (LocalSubring.ofPrime S P).toSubring P]
    show ψ r ∉ P ↔ _
    rw [RingHom.mem_ker, he]
  have hunit' : ∀ r, IsUnit (⟨Φ r, hmem r⟩ : B) ↔ ev r ≠ 0 := by
    intro r
    rw [← hunit r]
    exact ⟨fun h => hloc.1 (algebraMap S (LocalSubring.ofPrime S P).toSubring (ψ r)) h,
      fun h => h.map (Subring.inclusion hB)⟩
  refine ⟨B, fun r hr => ?_, fun r hr => ?_⟩
  · refine lt_of_le_of_ne ((B.valuation_le_one_iff _).2 (hmem r)) fun h1 => ?_
    exact (hunit' r).1 ((B.valuation_eq_one_iff ⟨Φ r, hmem r⟩).2 h1) hr
  · exact (B.valuation_eq_one_iff ⟨Φ r, hmem r⟩).1 ((hunit' r).2 hr)

/-- the value in `ℚ` of a homomorphism -/
def q {G : Type} [CommGroup G] (k : G →* Multiplicative ℚ) (u : G) : ℚ := (k u).toAdd
section
variable {G : Type} [CommGroup G] (k : G →* Multiplicative ℚ)
lemma q_mul (u v : G) : q k (u * v) = q k u + q k v := by simp [q]
lemma q_inv (u : G) : q k u⁻¹ = - q k u := by simp [q]
lemma q_zpow (u : G) (n : ℤ) : q k (u ^ n) = n * q k u := by simp [q]
lemma q_prod {ι : Type} (s : Finset ι) (f : ι → G) : q k (∏ i ∈ s, f i) = ∑ i ∈ s, q k (f i) := by
  simp [q, map_prod, toAdd_prod]
lemma q_one {u : G} (h : k u = 1) : q k u = 0 := by rw [q, h]; rfl
lemma q_sign (s : G) (h : s * s = 1) : q k s = 0 := by
  have h1 := q_mul k s s
  rw [h, q_one k (map_one k)] at h1; linarith
end

variable {K : Type} [Field K]

/-- the Steinberg relation for the pairing `χ ∧ ψ`, where `χ` kills the principal units and `ψ` all units -/
lemma steinberg (B : ValuationSubring K) (χ ψ : Kˣ →* Multiplicative ℚ) (hχ : ∀ u ∈ B.principalUnitGroup, χ u = 1)
    (hψ : ∀ u ∈ B.unitGroup, ψ u = 1) (z z' : Kˣ) (h : (z : K) + z' = 1) : q χ z * q ψ z' = q ψ z * q χ z' := by
  have h1 : (z' : K) = 1 - z := by linear_combination h
  have h2 : (z : K) = 1 - z' := by linear_combination h
  have pu : ∀ u : Kˣ, B.valuation ((u : K) - 1) < 1 → q χ u = 0 ∧ q ψ u = 0 := fun u hu =>
    have hu := (B.mem_principalUnitGroup_iff u).2 hu
    ⟨q_one χ (hχ u hu), q_one ψ (hψ u (B.principal_units_le_units hu))⟩
  rcases lt_trichotomy (B.valuation (z : K)) 1 with hz | hz | hz
  · obtain ⟨a, b⟩ := pu z' (by rw [h1, show (1 : K) - z - 1 = -z by ring, Valuation.map_neg]; exact hz)
    rw [a, b]; ring
  · by_cases hz' : B.valuation (z' : K) < 1
    · obtain ⟨a, b⟩ := pu z (by rw [h2, show (1 : K) - z' - 1 = -z' by ring, Valuation.map_neg]; exact hz')
      rw [a, b]; ring
    · have h3 : B.valuation (z' : K) ≤ 1 := by
        rw [h1]; exact (B.valuation.map_sub_le (by rw [map_one]) hz.le)
      rw [q_one ψ (hψ z ((B.mem_unitGroup_iff z).2 hz)),
        q_one ψ (hψ z' ((B.mem_unitGroup_iff z').2 (le_antisymm h3 (not_lt.1 hz'))))]; ring
  · -- `z' = (-z)(1 - 1/z)`
    set u : Kˣ := z' * ((-1) * z)⁻¹ with hu
    have hu1 : (u : K) - 1 = -(z : K)⁻¹ := by
      rw [hu]; push_cast; rw [h1]; field_simp; ring
    obtain ⟨a, b⟩ := pu u (by
      rw [hu1, Valuation.map_neg, map_inv₀]; exact inv_lt_one_of_one_lt₀ hz)
    have s1 := q_sign χ (-1 : Kˣ) (by norm_num)
    have s2 := q_sign ψ (-1 : Kˣ) (by norm_num)
    rw [hu, q_mul, q_inv, q_mul, s1] at a
    rw [hu, q_mul, q_inv, q_mul, s2] at b
    have a' : q χ z' = q χ z := by linarith
    have b' : q ψ z' = q ψ z := by linarith
    rw [a', b']; ring

/-- **The key relation.** For a symmetric matrix `C`, the Nahm equations force `∑ z_i ∧ x_i = 0`. -/
lemma nahm_wedge {m : ℕ} (C : Fin m → Fin m → ℤ) (hC : ∀ i j, C i j = C j i) (B : ValuationSubring K)
    (χ ψ : Kˣ →* Multiplicative ℚ) (hχ : ∀ u ∈ B.principalUnitGroup, χ u = 1)
    (hψ : ∀ u ∈ B.unitGroup, ψ u = 1) (z x : Fin m → Kˣ) (s : Fin m → Kˣ) (hs : ∀ i, s i * s i = 1)
    (h : ∀ i, (z i : K) + ((s i * x i * ∏ j, z j ^ C i j : Kˣ) : K) = 1) :
    ∑ i, (q χ (z i) * q ψ (x i) - q ψ (z i) * q χ (x i)) = 0 := by
  have h1 : ∀ i, q χ (z i) * q ψ (x i) - q ψ (z i) * q χ (x i)
      = ∑ j, (C i j : ℚ) * (q ψ (z i) * q χ (z j)) - ∑ j, (C i j : ℚ) * (q χ (z i) * q ψ (z j)) := by
    intro i
    have := steinberg B χ ψ hχ hψ _ _ (h i)
    simp only [q_mul, q_prod, q_zpow, q_sign _ _ (hs i)] at this
    have e1 : ∑ j, (C i j : ℚ) * (q ψ (z i) * q χ (z j)) = q ψ (z i) * ∑ j, (C i j : ℚ) * q χ (z j) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, (C i j : ℚ) * (q χ (z i) * q ψ (z j)) = q χ (z i) * ∑ j, (C i j : ℚ) * q ψ (z j) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e1, e2]; linear_combination this
  rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib, sub_eq_zero, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hC j i]; ring

/-- extending `χ` from the residue field to `K` -/
lemma extend_residue {R F : Type} [CommRing R] [Field F] (Φ : R →+* K) (ev : R →+* F) (B : ValuationSubring K)
    (h1 : ∀ r, ev r ≠ 0 → B.valuation (Φ r) = 1)
    (χ : Fˣ →* Multiplicative ℚ) :
    ∃ χ' : Kˣ →* Multiplicative ℚ, (∀ u ∈ B.principalUnitGroup, χ' u = 1) ∧
      ∀ (r : R) (u : Kˣ) (v : Fˣ), Φ r = u → ev r = v → χ' u = χ v := by
  let W : Subgroup (Kˣ × Fˣ) :=
    { carrier := {p | ∃ r s, ev r ≠ 0 ∧ ev s ≠ 0 ∧ (p.1 : K) * Φ s = Φ r ∧ (p.2 : F) * ev s = ev r}
      one_mem' := ⟨1, 1, by simp, by simp, by simp, by simp⟩
      mul_mem' := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨r, s, h1, h2, h3, h4⟩ ⟨r', s', h1', h2', h3', h4'⟩
        refine ⟨r * r', s * s', by simp [h1, h1'], by simp [h2, h2'], ?_, ?_⟩
        · simp only [Prod.mk_mul_mk, Units.val_mul, map_mul] at *; rw [← h3, ← h3']; ring
        · simp only [Prod.mk_mul_mk, Units.val_mul, map_mul] at *; rw [← h4, ← h4']; ring
      inv_mem' := by
        rintro ⟨a, b⟩ ⟨r, s, h1, h2, h3, h4⟩
        refine ⟨s, r, h2, h1, ?_, ?_⟩
        · simp only [Prod.inv_mk] at *; rw [← h3]; simp
        · simp only [Prod.inv_mk] at *; rw [← h4]; simp }
  obtain ⟨k, k1, k2⟩ := extend B.principalUnitGroup ((MonoidHom.fst Kˣ Fˣ).comp W.subtype)
    (χ.comp ((MonoidHom.snd Kˣ Fˣ).comp W.subtype)) (by
      rintro ⟨⟨a, b⟩, r, s, h2, h3, h4, h5⟩ hw
      have hw : B.valuation ((a : K) - 1) < 1 := (B.mem_principalUnitGroup_iff a).1 hw
      have h6 : ev (r - s) = 0 := by
        by_contra h7
        have h8 := h1 _ h7
        have h9 : Φ (r - s) = ((a : K) - 1) * Φ s := by rw [map_sub, ← h4]; ring
        rw [h9, map_mul, h1 s h3, mul_one] at h8
        exact absurd h8 hw.ne
      have h7 : b = 1 := by
        apply Units.ext
        have h8 : ev r = ev s := by rw [map_sub] at h6; exact sub_eq_zero.1 h6
        simp only at h5
        rw [h8] at h5
        exact mul_right_cancel₀ h3 (by rw [h5]; simp)
      show χ b = 1
      rw [h7, map_one])
  refine ⟨k, k1, fun r u v hu hv => ?_⟩
  exact k2 ⟨(u, v), r, 1, by rw [hv]; exact v.ne_zero, by simp, by simp [hu], by simp [hv]⟩

end Tempered

namespace Tempered
open Finset MvPolynomial

/-! ### Initial forms -/

section laurent
variable {σ : Type}

/-- weight of a monomial -/
def wt (w : σ → ℤ) (d : σ →₀ ℕ) : ℤ := d.sum fun s n => n * w s

/-- the part of weight `n` of a polynomial, where the variable `s` has weight `w s` -/
noncomputable def part {R : Type} [CommSemiring R] (w : σ → ℤ) (n : ℤ) (f : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ d ∈ f.support with wt w d = n, monomial d (f.coeff d)

open Classical in
lemma coeff_part {R : Type} [CommSemiring R] (w : σ → ℤ) (n : ℤ) (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (part w n f).coeff d = if wt w d = n then f.coeff d else 0 := by
  rw [part, coeff_sum]
  simp only [coeff_monomial]
  rw [sum_ite_eq']
  simp only [mem_filter, mem_support_iff]
  by_cases h : wt w d = n <;> by_cases h' : f.coeff d = 0 <;> simp [h, h']

/-- `X_s ↦ X_s T^{w s}`, as a map to Laurent series over the polynomial ring -/
noncomputable def shift (w : σ → ℤ) : MvPolynomial σ ℤ →+* HahnSeries ℤ (MvPolynomial σ ℤ) :=
  eval₂Hom (algebraMap ℤ _) fun s => HahnSeries.single (w s) (X s)

lemma shift_monomial (w : σ → ℤ) (d : σ →₀ ℕ) (c : ℤ) :
    shift w (monomial d c) = HahnSeries.single (wt w d) (monomial d c) := by
  classical
  have h1 : ∀ d : σ →₀ ℕ, (d.prod fun s n => (HahnSeries.single (w s) (X s : MvPolynomial σ ℤ)) ^ n)
      = HahnSeries.single (wt w d) (monomial d 1) := by
    intro d
    rw [monomial_eq, wt, Finsupp.prod, Finsupp.prod, Finsupp.sum, map_one, one_mul]
    induction d.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha, sum_insert ha, ih, HahnSeries.single_pow, HahnSeries.single_mul_single]
      simp
  rw [shift, coe_eval₂Hom, eval₂_monomial, h1, eq_intCast, ← zsmul_eq_mul]
  ext n
  by_cases h : n = wt w d
  · subst h; rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_same, HahnSeries.coeff_single_same, ← map_zsmul]; simp
  · rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_of_ne h, HahnSeries.coeff_single_of_ne h, smul_zero]

lemma coeff_shift (w : σ → ℤ) (f : MvPolynomial σ ℤ) (n : ℤ) : (shift w f).coeff n = part w n f := by
  conv_lhs => rw [f.as_sum, map_sum]
  rw [HahnSeries.coeff_sum, part, sum_filter]
  apply sum_congr rfl; intro d _
  rw [shift_monomial]
  by_cases h : wt w d = n
  · rw [ite_eq_left h, ← h, HahnSeries.coeff_single_same]
  · rw [ite_eq_right h, HahnSeries.coeff_single_of_ne (Ne.symm h)]

lemma wt_neg (w : σ → ℤ) (d : σ →₀ ℕ) : wt (fun s => - w s) d = - wt w d := by
  simp [wt, Finsupp.sum, sum_neg_distrib]

/-- `t ↦ T`, `X_s ↦ X_s T^{-w s}` -/
noncomputable def psi (w : σ → ℤ) : Polynomial (MvPolynomial σ ℤ) →+* HahnSeries ℤ (MvPolynomial σ ℤ) :=
  Polynomial.eval₂RingHom (shift fun s => - w s) (HahnSeries.single 1 1)

open Classical in
lemma coeff_psi (w : σ → ℤ) (f : Polynomial (MvPolynomial σ ℤ)) (n : ℤ) (d : σ →₀ ℕ) :
    ((psi w f).coeff n).coeff d = if 0 ≤ wt w d + n then (f.coeff (wt w d + n).toNat).coeff d else 0 := by
  induction f using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add, HahnSeries.coeff_add, MvPolynomial.coeff_add, hp, hr]
    split_ifs <;> simp
  | monomial l p =>
    have h1 : psi w (Polynomial.monomial l p) = shift (fun s => - w s) p * HahnSeries.single (l : ℤ) 1 := by
      rw [psi, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, HahnSeries.single_pow]; simp
    have h2 : (shift (fun s => - w s) p * HahnSeries.single (l : ℤ) 1).coeff n
        = (shift (fun s => - w s) p).coeff (n - l) := by
      have := HahnSeries.coeff_mul_single_add (r := (1 : MvPolynomial σ ℤ)) (x := shift (fun s => - w s) p) (a := n - l) (b := (l : ℤ))
      rwa [sub_add_cancel, mul_one] at this
    rw [h1, h2, coeff_shift, coeff_part, wt_neg, Polynomial.coeff_monomial]
    by_cases h : wt w d + n = l
    · have h3 : -wt w d = n - l := by linarith
      rw [ite_eq_left h3, h, ite_eq_left (Int.natCast_nonneg l), Int.toNat_natCast, Finsupp.single_eq_same]
    · have h3 : ¬ -wt w d = n - l := fun h' => h (by linarith)
      rw [ite_eq_right h3]
      by_cases h4 : 0 ≤ wt w d + n
      · rw [ite_eq_left h4, Finsupp.single_eq_of_ne (by omega)]; simp
      · rw [ite_eq_right h4]

/-- apply a ring homomorphism to all coefficients -/
noncomputable def mapH {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) : HahnSeries ℤ R →+* HahnSeries ℤ S where
  toFun x := x.map g
  map_one' := HahnSeries.map_one (g : R →*₀ S)
  map_mul' _ _ := HahnSeries.map_mul (g : R →ₙ+* S)
  map_zero' := HahnSeries.map_zero (g : ZeroHom R S)
  map_add' _ _ := HahnSeries.map_add (g : R →+ S)

lemma mapH_single {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (n : ℤ) (r : R) :
    mapH g (HahnSeries.single n r) = HahnSeries.single n (g r) := HahnSeries.map_single (g : ZeroHom R S)

/-- **The limit point.** Let `A` generate the relations between the numbers `x_s`, and let `pt` be a zero of the
initial form of `A`. Then every relation between `T` and `x_s T^{-w s}` holds at `T = 0`, `x_s T^{-w s} = pt s`. -/
lemma limit (w : σ → ℤ) (A : MvPolynomial σ ℤ) (x pt : σ → ℂ) (hker : ∀ g : MvPolynomial σ ℤ, aeval x g = 0 → A ∣ g)
    (N : ℤ) (h1 : part w N A ≠ 0) (h2 : ∀ n < N, part w n A = 0) (h3 : aeval pt (part w N A) = 0) :
    RingHom.ker ((mapH (aeval x : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom).comp (psi w))
      ≤ RingHom.ker (((aeval pt : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom).comp (Polynomial.evalRingHom 0)) := by
  classical
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  have hdiv : ∀ n, A ∣ (psi w f).coeff n := fun n => hker _ (congrArg (fun y => HahnSeries.coeff y n) hf)
  have hA : (shift w A).order = N := by
    have hne : (shift w A).coeff N ≠ 0 := by rw [coeff_shift]; exact h1
    have h0 : shift w A ≠ 0 := fun h => hne (by rw [h]; rfl)
    apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hne)
    by_contra h
    exact (mt HahnSeries.coeff_order_eq_zero.1 h0) (by rw [coeff_shift]; exact h2 _ (not_le.1 h))
  have hpart : ∀ v, aeval pt (part w v (f.coeff 0)) = 0 := by
    intro v
    obtain ⟨r, hr⟩ := hdiv (-v)
    have e1 : part w v ((psi w f).coeff (-v)) = part w v (f.coeff 0) := by
      ext d; rw [coeff_part, coeff_part, coeff_psi]
      by_cases h : wt w d = v
      · rw [h]; simp
      · simp [h]
    have e2 : ∀ u < v, part w u ((psi w f).coeff (-v)) = 0 := by
      intro u hu; ext d; rw [coeff_part, coeff_psi]
      by_cases h : wt w d = u
      · rw [ite_eq_left h, ite_eq_right (by omega)]; simp
      · rw [ite_eq_right h]; simp
    rw [← e1, hr]
    rw [hr] at e2
    simp only [← coeff_shift] at e2 ⊢
    by_cases h0 : shift w (A * r) = 0
    · rw [h0]; simp
    have h4 : v ≤ (shift w (A * r)).order := by
      by_contra h; exact (mt HahnSeries.coeff_order_eq_zero.1 h0) (e2 _ (not_le.1 h))
    rcases h4.lt_or_eq with h5 | h5
    · rw [HahnSeries.coeff_eq_zero_of_lt_order h5, map_zero]
    · rw [h5, ← HahnSeries.leadingCoeff_eq, map_mul, HahnSeries.leadingCoeff_mul, map_mul,
        HahnSeries.leadingCoeff_eq, hA, coeff_shift, h3, zero_mul]
  have hsum : f.coeff 0 = ∑ v ∈ (f.coeff 0).support.image (wt w), part w v (f.coeff 0) := by
    ext d
    rw [coeff_sum]
    simp only [coeff_part]
    rw [sum_ite_eq]
    by_cases h : d ∈ (f.coeff 0).support
    · rw [ite_eq_left (mem_image_of_mem _ h)]
    · rw [notMem_support_iff.1 h]; simp
  show aeval pt (Polynomial.eval 0 f) = 0
  rw [← Polynomial.coeff_zero_eq_eval_zero, hsum, map_sum]
  exact sum_eq_zero fun v _ => hpart v

end laurent
end Tempered

namespace Tempered
open Finset MvPolynomial

/-! ### The generic point -/

section generic
variable {m : ℕ}

/-- the value of `x_i` that solves the Nahm equations for given `z` -/
def solX {S : Type} [CommRing S] (C : Fin m → Fin m → ℤ) (z : Fin m → Sˣ) (i : Fin m) : S :=
  (((-1) ^ C i i * (∏ j, z j ^ C i j)⁻¹ : Sˣ) : S) * (1 - z i)

lemma map_solX {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (C : Fin m → Fin m → ℤ) (z : Fin m → Sˣ)
    (i : Fin m) : f (solX C z i) = solX C (fun j => Units.map (f : S →* S') (z j)) i := by
  have h1 : Units.map (f : S →* S') (-1) = -1 := by ext; simp
  have h2 : f (((-1) ^ C i i * (∏ j, z j ^ C i j)⁻¹ : Sˣ) : S)
      = (((-1) ^ C i i * (∏ j, (Units.map (f : S →* S') (z j)) ^ C i j)⁻¹ : S'ˣ) : S') := by
    have : Units.map (f : S →* S') ((-1) ^ C i i * (∏ j, z j ^ C i j)⁻¹)
        = (-1) ^ C i i * (∏ j, (Units.map (f : S →* S') (z j)) ^ C i j)⁻¹ := by
      rw [map_mul, map_inv, map_prod, map_zpow, h1]; simp only [map_zpow]
    rw [← this]; rfl
  rw [solX, map_mul, h2, map_sub, map_one]; rfl

/-- evaluation of an integer polynomial in a commutative ring -/
noncomputable def ev {σ S : Type} [CommRing S] (f : σ → S) : MvPolynomial σ ℤ →+* S := eval₂Hom (Int.castRingHom S) f

lemma map_ev {σ S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : σ → S) (p : MvPolynomial σ ℤ) :
    φ (ev f p) = ev (fun i => φ (f i)) p := by
  have : φ.comp (ev f) = ev (fun i => φ (f i)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ev]
    · intro s; simp [ev]
  exact RingHom.congr_fun this p

lemma ev_eq_aeval {σ S : Type} [CommRing S] [Algebra ℤ S] (f : σ → S) (p : MvPolynomial σ ℤ) : aeval f p = ev f p := by
  rw [aeval_def, show algebraMap ℤ S = Int.castRingHom S from RingHom.ext_int _ _]; rfl

lemma ev_X {σ S : Type} [CommRing S] (f : σ → S) (i : σ) : ev f (X i) = f i := by simp [ev]

/-- if the lower homogeneous parts of `g` vanish, then the `T^d` coefficient of `g(T y)` is `g_d(y(0))` -/
lemma coeff_low {D : Type} [CommRing D] (g : MvPolynomial (Fin m) ℤ) (d : ℕ) (hg : ∀ e < d, homogeneousComponent e g = 0)
    (y : Fin m → PowerSeries D) :
    PowerSeries.coeff d (ev (fun i => PowerSeries.X * y i) g)
      = ev (fun i => PowerSeries.constantCoeff (y i)) (homogeneousComponent d g) := by
  have h1 : ∀ e, ev (fun i => PowerSeries.X * y i) (homogeneousComponent e g)
      = PowerSeries.X ^ e * ev y (homogeneousComponent e g) := by
    intro e
    rw [(homogeneousComponent e g).as_sum, map_sum, map_sum, mul_sum]
    apply sum_congr rfl; intro u hu
    have hu : u.degree = e := by
      by_contra h
      exact (mem_support_iff.1 hu) (by rw [coeff_homogeneousComponent]; simp [h])
    rw [ev, ev, coe_eval₂Hom, coe_eval₂Hom, eval₂_monomial, eval₂_monomial, Finsupp.prod, Finsupp.prod]
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [show ∑ i ∈ u.support, u i = e from hu]; ring
  conv_lhs => rw [← sum_homogeneousComponent g, map_sum, map_sum]
  simp only [h1, PowerSeries.coeff_X_pow_mul']
  have h2 : PowerSeries.coeff 0 (ev y (homogeneousComponent d g))
      = ev (fun i => PowerSeries.constantCoeff (y i)) (homogeneousComponent d g) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_ev]
  by_cases hd : d ∈ range (g.totalDegree + 1)
  · rw [sum_eq_single_of_mem d hd]
    · simp [h2]
    · intro e _ he
      by_cases h : e < d
      · rw [hg e h]; simp
      · rw [ite_eq_right (by omega)]
  · have h3 : homogeneousComponent d g = 0 := homogeneousComponent_eq_zero _ _ (by simpa using hd)
    rw [h3, map_zero]
    apply sum_eq_zero; intro e he
    have := mem_range.1 he
    have h4 : ¬ d < g.totalDegree + 1 := fun h => hd (mem_range.2 h)
    rw [hg e (by omega)]; simp

/-- near `z = 1` the Nahm equations read `x_i = ± (1 - z_i) + …`, so the `x_i` satisfy no polynomial relation -/
lemma no_relation (C : Fin m → Fin m → ℤ) (g : MvPolynomial (Fin m) ℤ)
    (h : ∀ (S : Type) [CommRing S] (z : Fin m → Sˣ), ev (solX C z) g = 0) : g = 0 := by
  by_contra hg
  obtain ⟨d, hd, hd'⟩ : ∃ d, homogeneousComponent d g ≠ 0 ∧ ∀ e < d, homogeneousComponent e g = 0 := by
    have : ∃ d, homogeneousComponent d g ≠ 0 := by
      by_contra h'; push Not at h'
      exact hg (by rw [← sum_homogeneousComponent g]; exact sum_eq_zero fun i _ => h' i)
    classical
    exact ⟨Nat.find this, Nat.find_spec this, fun e he => not_not.1 (Nat.find_min this he)⟩
  let D := MvPolynomial (Fin m) ℤ
  have hu : ∀ i, IsUnit (1 + PowerSeries.X * PowerSeries.C (X i) : PowerSeries D) := fun i => by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  let z : Fin m → (PowerSeries D)ˣ := fun i => (hu i).unit
  have hz : ∀ i, PowerSeries.constantCoeff ((z i : (PowerSeries D)ˣ) : PowerSeries D) = 1 := fun i => by
    show PowerSeries.constantCoeff (1 + PowerSeries.X * PowerSeries.C (X i) : PowerSeries D) = 1
    simp
  let v : Fin m → (PowerSeries D)ˣ := fun i => (-1) ^ C i i * (∏ j, z j ^ C i j)⁻¹
  have hv : ∀ i, Units.map (PowerSeries.constantCoeff (R := D) : PowerSeries D →* D) (v i) = (-1) ^ C i i := by
    intro i
    have e1 : ∀ j, Units.map (PowerSeries.constantCoeff (R := D) : PowerSeries D →* D) (z j) = 1 := fun j => Units.ext (hz j)
    have e2 : Units.map (PowerSeries.constantCoeff (R := D) : PowerSeries D →* D) (-1) = -1 := by ext; simp
    simp only [v, map_mul, map_inv, map_prod, map_zpow, e1, e2]; simp
  have hx : solX C z = fun i => PowerSeries.X * (((v i : (PowerSeries D)ˣ) : PowerSeries D) * (- PowerSeries.C (X i))) := by
    funext i
    show ((v i : (PowerSeries D)ˣ) : PowerSeries D) * (1 - (1 + PowerSeries.X * PowerSeries.C (X i))) = _
    ring
  have h1 := h (PowerSeries D) z
  rw [hx] at h1
  have h2 := coeff_low g d hd' (fun i => ((v i : (PowerSeries D)ˣ) : PowerSeries D) * (- PowerSeries.C (X i)))
  rw [h1, map_zero] at h2
  have h3 : ∀ i, PowerSeries.constantCoeff (((v i : (PowerSeries D)ˣ) : PowerSeries D) * (- PowerSeries.C (X i)))
      = (((-1) ^ C i i : Dˣ) : D) * (- X i) := by
    intro i; rw [map_mul, ← hv i]; simp
  simp only [h3] at h2
  -- undo the signs
  have h4 := congrArg (ev (fun i => (((-1) ^ C i i : Dˣ) : D) * (- X i))) h2
  have h5 : ∀ i, (((-1) ^ C i i : Dˣ) : D) = 1 ∨ (((-1) ^ C i i : Dˣ) : D) = -1 := by
    intro i; rcases Int.even_or_odd (C i i) with h | h
    · left; rw [h.neg_one_zpow]; rfl
    · right; rw [h.neg_one_zpow]; rfl
  rw [map_zero, map_ev] at h4
  apply hd
  rw [show (fun i => ev (fun i => (((-1) ^ C i i : Dˣ) : D) * (- X i)) ((((-1) ^ C i i : Dˣ) : D) * (- X i))) = X from ?_] at h4
  · rw [← ev_eq_aeval, aeval_X_left] at h4; exact h4.symm
  · funext i
    rcases h5 i with h | h <;> simp [h, ev_X]

/-- there are nonzero complex numbers `z_i` for which the `x_i` are algebraically independent -/
lemma exists_generic (C : Fin m → Fin m → ℤ) : ∃ z : Fin m → ℂˣ, AlgebraicIndependent ℤ (solX C z) := by
  -- algebraically independent complex numbers
  obtain ⟨z0, hz0⟩ : ∃ z0 : Fin m → ℂ, AlgebraicIndependent ℤ z0 := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ ℂ
    have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ hs (by simp) (by
      rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    have h2 : Cardinal.aleph0 < Cardinal.mk s := by
      simp only [Cardinal.lift_id] at h1
      rw [← h1, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
    have : Infinite s := Cardinal.infinite_iff.2 h2.le
    let e : Fin m ↪ s := (Fin.valEmbedding).trans (Infinite.natEmbedding s)
    exact ⟨_, hs.1.comp e e.injective⟩
  have hne : ∀ i, z0 i ≠ 0 := fun i => hz0.ne_zero i
  refine ⟨fun i => Units.mk0 (z0 i) (hne i), ?_⟩
  rw [algebraicIndependent_iff]
  intro g hg
  apply no_relation C g
  intro S _ z
  -- both sides come from `ℤ[z, z⁻¹]`
  let D := MvPolynomial (Fin m) ℤ
  let P : D := ∏ i, X i
  let L := Localization.Away P
  have hP : IsUnit (algebraMap D L P) := IsLocalization.Away.algebraMap_isUnit P
  have hXu : ∀ i, IsUnit (algebraMap D L (X i)) := fun i =>
    isUnit_of_dvd_unit (map_dvd _ (dvd_prod_of_mem _ (mem_univ i))) hP
  let zL : Fin m → Lˣ := fun i => (hXu i).unit
  let f1 : L →+* ℂ := IsLocalization.Away.lift P (g := (aeval z0 : D →ₐ[ℤ] ℂ).toRingHom) (by
    show IsUnit (aeval z0 (∏ i, X i)); rw [map_prod]; simp only [aeval_X]
    exact (prod_ne_zero_iff.2 fun i _ => hne i).isUnit)
  let f2 : L →+* S := IsLocalization.Away.lift P (g := (aeval (fun i => (z i : S)) : D →ₐ[ℤ] S).toRingHom) (by
    show IsUnit (aeval (fun i => (z i : S)) (∏ i, X i)); rw [map_prod]; simp only [aeval_X]
    rw [← Units.coe_prod]; exact Units.isUnit _)
  have hf1 : Function.Injective f1 := by
    refine (IsLocalization.lift_injective_iff _).2 fun a b => ?_
    constructor
    · intro h
      have hinj : Function.Injective (algebraMap D L) := IsLocalization.injective L
        (M := Submonoid.powers P) (powers_le_nonZeroDivisors_of_noZeroDivisors (prod_ne_zero_iff.2 fun i _ => X_ne_zero i))
      rw [hinj h]
    · intro h; rw [hz0 h]
  have e1 : ∀ i, Units.map (f1 : L →* ℂ) (zL i) = Units.mk0 (z0 i) (hne i) := fun i => Units.ext (by
    show f1 (algebraMap D L (X i)) = z0 i
    rw [IsLocalization.Away.lift_eq]; exact aeval_X _ _)
  have e2 : ∀ i, Units.map (f2 : L →* S) (zL i) = z i := fun i => Units.ext (by
    show f2 (algebraMap D L (X i)) = z i
    rw [IsLocalization.Away.lift_eq]; exact aeval_X _ _)
  rw [ev_eq_aeval] at hg
  have h1 : f1 (ev (solX C zL) g) = 0 := by
    rw [map_ev]; simp only [map_solX, e1]; exact hg
  have h2 : ev (solX C zL) g = 0 := hf1 (by rw [h1, map_zero])
  have h3 := map_ev f2 (solX C zL) g
  simp only [map_solX, e2, h2, map_zero] at h3
  exact h3.symm

/-- Gauss's lemma, in the form needed: an irreducible polynomial over a factorial ring divides every polynomial that has a
common root with it, if that root is transcendental in the sense that no nonzero constant vanishes -/
lemma aux_poly {D : Type} [CommRing D] [IsDomain D] [NormalizedGCDMonoid D] (j : D →+* ℂ) (y : ℂ) (P Q : Polynomial D)
    (hP : Irreducible P) (hprim : P.IsPrimitive) (F : Type) [Field F] [Algebra D F] [IsFractionRing D F]
    (J : F →+* ℂ) (hJ : J.comp (algebraMap D F) = j)
    (hP0 : Polynomial.eval₂ j y P = 0) (hQ0 : Polynomial.eval₂ j y Q = 0) : P ∣ Q := by
  have hirr : Irreducible (P.map (algebraMap D F)) := (hprim.irreducible_iff_irreducible_map_fraction_map).1 hP
  have hdvd : P.map (algebraMap D F) ∣ Q.map (algebraMap D F) := by
    by_contra h
    obtain ⟨u, v, huv⟩ := (hirr.coprime_iff_not_dvd).2 h
    have h2 := congrArg (Polynomial.eval₂ J y) huv
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_map, Polynomial.eval₂_map, hJ,
      hP0, hQ0, Polynomial.eval₂_one, mul_zero, mul_zero, add_zero] at h2
    exact zero_ne_one h2
  exact hprim.dvd_of_fraction_map_dvd_fraction_map hdvd

lemma exists_lift {D F : Type} [CommRing D] [IsDomain D] [Field F] [Algebra D F] [IsFractionRing D F] (j : D →+* ℂ)
    (hj : Function.Injective j) : ∃ J : F →+* ℂ, J.comp (algebraMap D F) = j := by
  have hu : ∀ u : nonZeroDivisors D, IsUnit (j u) := fun u =>
    ((map_ne_zero_iff j hj).2 (nonZeroDivisors.ne_zero u.2)).isUnit
  exact ⟨IsLocalization.lift hu, IsLocalization.lift_comp hu⟩

lemma natDegree_ne_zero {D : Type} [CommRing D] (j : D →+* ℂ)
    (hj : Function.Injective j) (y : ℂ) (P : Polynomial D) (hP : P ≠ 0)
    (hP0 : Polynomial.eval₂ j y P = 0) : P.natDegree ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.1 h
  rw [← ha, Polynomial.eval₂_C] at hP0
  have : a = 0 := hj (by rw [hP0, map_zero])
  exact hP (by rw [← ha, this, Polynomial.C_0])

lemma generates_poly {D : Type} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] (j : D →+* ℂ)
    (hj : Function.Injective j) (y : ℂ) (P Q : Polynomial D) (hP : Irreducible P)
    (hP0 : Polynomial.eval₂ j y P = 0) (hQ0 : Polynomial.eval₂ j y Q = 0) : P ∣ Q := by
  obtain ⟨hG⟩ : Nonempty (NormalizedGCDMonoid D) := inferInstance
  obtain ⟨J, hJ⟩ := exists_lift (F := FractionRing D) j hj
  have hprim : P.IsPrimitive := hP.isPrimitive (natDegree_ne_zero j hj y P hP.ne_zero hP0)
  exact aux_poly j y P Q hP hprim (FractionRing D) J hJ hP0 hQ0

lemma eval_optionEquivLeft (x : Fin m → ℂ) (y : ℂ) (f : MvPolynomial (Option (Fin m)) ℤ) :
    Polynomial.eval₂ (aeval x : MvPolynomial (Fin m) ℤ →ₐ[ℤ] ℂ).toRingHom y (optionEquivLeft ℤ (Fin m) f)
      = aeval (fun s : Option (Fin m) => s.elim y x) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp only [optionEquivLeft_C, Polynomial.eval₂_C, aeval_C]; exact aeval_C _ _
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p s hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul, aeval_X]
    cases s with
    | none => rw [optionEquivLeft_X_none, Polynomial.eval₂_X]; rfl
    | some i =>
      rw [optionEquivLeft_X_some, Polynomial.eval₂_C]
      congr 1; exact aeval_X _ _

/-- an irreducible relation between `y` and algebraically independent `x_i` generates all relations -/
lemma generates (x : Fin m → ℂ) (y : ℂ) (hx : AlgebraicIndependent ℤ x) (A : MvPolynomial (Option (Fin m)) ℤ)
    (hA : Irreducible A) (h0 : aeval (fun s : Option (Fin m) => s.elim y x) A = 0)
    (g : MvPolynomial (Option (Fin m)) ℤ) (hg : aeval (fun s : Option (Fin m) => s.elim y x) g = 0) : A ∣ g := by
  have h1 := (MulEquiv.irreducible_iff (optionEquivLeft ℤ (Fin m))).2 hA
  have h2 := generates_poly (aeval x : MvPolynomial (Fin m) ℤ →ₐ[ℤ] ℂ).toRingHom hx y _ (optionEquivLeft ℤ (Fin m) g) h1
    (by rw [eval_optionEquivLeft, h0]) (by rw [eval_optionEquivLeft, hg])
  exact (map_dvd_iff (optionEquivLeft ℤ (Fin m))).1 h2
end generic
end Tempered

namespace Tempered
open Finset MvPolynomial

/-! ### Quiver A-polynomials -/

section main
variable {m : ℕ}

/-- The Nahm equations (1.4) and (1.5): `z_i - 1 + (-1)^{C_ii} x_i ∏_j z_j^{C_ij} = 0` and `y = z_1 ⋯ z_m`, with `z_i ≠ 0`. -/
def Nahm (C : Fin m → Fin m → ℤ) (x z : Fin m → ℂ) (y : ℂ) : Prop :=
  (∀ i, z i ≠ 0) ∧ (∀ i, z i - 1 + (-1) ^ C i i * x i * ∏ j, z j ^ C i j = 0) ∧ y - ∏ j, z j = 0

/-- The quiver resultant `A(x_1,…,x_m,y)`: an irreducible integer polynomial that vanishes whenever the Nahm equations
have a common root. The variable `y` is `X none` and `x_i` is `X (some i)`. -/
structure IsQuiverResultant (C : Fin m → Fin m → ℤ) (A : MvPolynomial (Option (Fin m)) ℤ) : Prop where
  irreducible : Irreducible A
  vanish : ∀ x z y, Nahm C x z y → aeval (fun s : Option (Fin m) => s.elim y x) A = 0

/-- The quiver A-polynomial `A(x,y) = A(λ_1 x, …, λ_m x, y)`; the variable `x` is `X 0` and `y` is `X 1`. -/
noncomputable def quiverA (lam : Fin m → ℂ) (A : MvPolynomial (Option (Fin m)) ℤ) : MvPolynomial (Fin 2) ℂ :=
  aeval (fun s : Option (Fin m) => s.elim (X 1) (fun i => C (lam i) * X 0)) A

/-- a point `(x,y)` where the initial form of `A(x_1,…,x_m,y)` for the weights `(a,…,a,b)` vanishes -/
theorem key (C : Fin m → Fin m → ℤ) (hC : ∀ i j, C i j = C j i) (A : MvPolynomial (Option (Fin m)) ℤ)
    (hA : IsQuiverResultant C A) (H : Subgroup ℂˣ) (l : Fin m → ℂˣ) (hl : ∀ i, l i ∈ H) (a b N : ℤ) (c d : ℂˣ)
    (h1 : part (fun s : Option (Fin m) => s.elim b fun _ => a) N A ≠ 0)
    (h2 : ∀ n < N, part (fun s : Option (Fin m) => s.elim b fun _ => a) n A = 0)
    (h3 : aeval (fun s : Option (Fin m) => s.elim (d : ℂ) fun i => (l i : ℂ) * c)
      (part (fun s : Option (Fin m) => s.elim b fun _ => a) N A) = 0) :
    ∃ n : ℕ, 0 < n ∧ (c ^ b * (d ^ a)⁻¹) ^ n ∈ H := by
  by_contra hcon
  push Not at hcon
  obtain ⟨χ0, hχH, hχr⟩ := detect H (c ^ b * (d ^ a)⁻¹) hcon
  -- the generic point
  obtain ⟨z, hz⟩ := exists_generic C
  have hx0 : ∀ i, solX C z i ≠ 0 := fun i => hz.ne_zero i
  let x : Fin m → ℂˣ := fun i => Units.mk0 _ (hx0 i)
  let y : ℂˣ := ∏ i, z i
  have hN : ∀ i, (z i : ℂ) + (((-1) ^ C i i * x i * ∏ j, z j ^ C i j : ℂˣ) : ℂ) = 1 := by
    intro i
    have e : (x i : ℂ) = (((-1) ^ C i i * (∏ j, z j ^ C i j)⁻¹ : ℂˣ) : ℂ) * (1 - z i) := rfl
    have e2 : (((-1) ^ C i i : ℂˣ) : ℂ) * (((-1) ^ C i i : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, ← mul_zpow]; simp
    have e3 : ((∏ j, z j ^ C i j : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    rw [Units.val_mul, Units.val_mul, e, Units.val_mul, Units.val_inv_eq_inv_val]
    calc (z i : ℂ) + (((-1) ^ C i i : ℂˣ) : ℂ) * ((((-1) ^ C i i : ℂˣ) : ℂ) * ((∏ j, z j ^ C i j : ℂˣ) : ℂ)⁻¹ * (1 - z i))
          * ((∏ j, z j ^ C i j : ℂˣ) : ℂ)
        = z i + ((((-1) ^ C i i : ℂˣ) : ℂ) * (((-1) ^ C i i : ℂˣ) : ℂ)) * (1 - z i)
          * (((∏ j, z j ^ C i j : ℂˣ) : ℂ)⁻¹ * ((∏ j, z j ^ C i j : ℂˣ) : ℂ)) := by ring
      _ = 1 := by rw [e2, inv_mul_cancel₀ e3]; ring
  have hv : aeval (fun s : Option (Fin m) => s.elim (y : ℂ) fun i => (x i : ℂ)) A = 0 := by
    apply hA.vanish (fun i => (x i : ℂ)) (fun i => (z i : ℂ)) y
    refine ⟨fun i => (z i).ne_zero, fun i => ?_, by simp [y]⟩
    have := hN i
    push_cast at this
    linear_combination this
  have hker := generates (fun i => (x i : ℂ)) y hz A hA.irreducible hv
  -- the valuation ring
  set w : Option (Fin m) → ℤ := fun s => s.elim b fun _ => a with hw
  set Φ := (mapH (aeval (fun s : Option (Fin m) => s.elim (y : ℂ) fun i => (x i : ℂ)) :
    MvPolynomial (Option (Fin m)) ℤ →ₐ[ℤ] ℂ).toRingHom).comp (psi w) with hΦ
  set e := ((aeval (fun s : Option (Fin m) => s.elim (d : ℂ) fun i => (l i : ℂ) * c) :
    MvPolynomial (Option (Fin m)) ℤ →ₐ[ℤ] ℂ).toRingHom).comp (Polynomial.evalRingHom 0) with he
  obtain ⟨B, hB0, hB1⟩ := centre Φ e (limit w A _ _ hker N h1 h2 h3)
  -- the images of the variables
  let ι : ℂˣ →* (HahnSeries ℤ ℂ)ˣ := Units.map (HahnSeries.C : ℂ →+* HahnSeries ℤ ℂ)
  have hTne : (HahnSeries.single (1 : ℤ) (1 : ℂ)) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let T : (HahnSeries ℤ ℂ)ˣ := Units.mk0 _ hTne
  have hTz : ∀ n : ℤ, ((T ^ n : (HahnSeries ℤ ℂ)ˣ) : HahnSeries ℤ ℂ) = HahnSeries.single n 1 := by
    intro n
    have hnat : ∀ k : ℕ, ((T ^ k : (HahnSeries ℤ ℂ)ˣ) : HahnSeries ℤ ℂ) = HahnSeries.single (k : ℤ) 1 := by
      intro k; rw [Units.val_pow_eq_pow_val]
      show (HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ k = _
      rw [HahnSeries.single_pow]; simp
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, hnat]
    · rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, hnat]
      apply inv_eq_of_mul_eq_one_left
      rw [HahnSeries.single_mul_single]; simp
  have hΦT : Φ Polynomial.X = T := by
    rw [hΦ, RingHom.comp_apply, psi, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, mapH_single, map_one]; rfl
  have hΦX : ∀ s, Φ (Polynomial.C (X s)) = HahnSeries.single (- w s) (s.elim (y : ℂ) fun i => (x i : ℂ)) := by
    intro s
    rw [hΦ, RingHom.comp_apply, psi, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, shift, coe_eval₂Hom, eval₂_X, mapH_single]
    congr 1; exact aeval_X _ _
  have heX : ∀ s, e (Polynomial.C (X s)) = s.elim (d : ℂ) fun i => (l i : ℂ) * c := by
    intro s
    rw [he, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]; exact aeval_X _ _
  have heT : e Polynomial.X = 0 := by
    rw [he, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero]
  have hιT : ∀ (u : ℂˣ) (n : ℤ), ((ι u * T ^ (-n) : (HahnSeries ℤ ℂ)ˣ) : HahnSeries ℤ ℂ) = HahnSeries.single (-n) (u : ℂ) := by
    intro u n
    rw [Units.val_mul, hTz]
    show HahnSeries.single 0 (u : ℂ) * _ = _
    rw [HahnSeries.single_mul_single]; simp
  -- the two homomorphisms
  have hTval := hB0 _ heT
  rw [hΦT] at hTval
  obtain ⟨ψ, hψ, hψT⟩ := detect B.unitGroup T (by
    intro n hn hmem
    have := (B.mem_unitGroup_iff _).1 hmem
    rw [Units.val_pow_eq_pow_val, map_pow] at this
    exact absurd this (pow_lt_one₀ zero_le hTval hn.ne').ne)
  obtain ⟨χ, hχ, hχe⟩ := extend_residue Φ e B hB1 χ0
  have hψT' : q ψ T ≠ 0 := fun h => hψT h
  -- values on `x_i` and `y`
  have hval : ∀ (s : Option (Fin m)) (u v : ℂˣ), (s.elim (y : ℂ) fun i => (x i : ℂ)) = u →
      (s.elim (d : ℂ) fun i => (l i : ℂ) * c) = v → q χ (ι u) = q χ0 v + w s * q χ T ∧ q ψ (ι u) = w s * q ψ T := by
    intro s u v hu hv
    have k1 : Φ (Polynomial.C (X s)) = (ι u * T ^ (- w s) : (HahnSeries ℤ ℂ)ˣ) := by rw [hΦX, hιT, hu]
    have k2 : e (Polynomial.C (X s)) = v := by rw [heX, hv]
    have k3 : q χ (ι u * T ^ (- w s)) = q χ0 v := congrArg Multiplicative.toAdd (hχe _ _ _ k1 k2)
    have k4 : q ψ (ι u * T ^ (- w s)) = 0 := q_one ψ (hψ _ ((B.mem_unitGroup_iff _).2 (by
      rw [← k1]; exact hB1 _ (by rw [k2]; exact v.ne_zero))))
    rw [q_mul, q_zpow] at k3 k4
    push_cast at k3 k4
    exact ⟨by linarith, by linarith⟩
  have hvx : ∀ i, q χ (ι (x i)) = q χ0 c + a * q χ T ∧ q ψ (ι (x i)) = a * q ψ T := by
    intro i
    have := hval (some i) (x i) (l i * c) rfl (by simp)
    rw [q_mul, q_one χ0 (hχH _ (hl i)), zero_add] at this
    exact this
  have hvy : q χ (ι y) = q χ0 d + b * q χ T ∧ q ψ (ι y) = b * q ψ T := hval none y d rfl rfl
  -- the key relation
  have hrel := nahm_wedge C hC B χ ψ hχ hψ (fun i => ι (z i)) (fun i => ι (x i)) (fun i => (-1) ^ C i i)
    (fun i => by rw [← mul_zpow]; simp) (by
      intro i
      have h5 := congrArg (HahnSeries.C : ℂ →+* HahnSeries ℤ ℂ) (hN i)
      rw [map_add, map_one] at h5
      have h6 : ι ((-1) ^ C i i * x i * ∏ j, z j ^ C i j) = (-1) ^ C i i * ι (x i) * ∏ j, ι (z j) ^ C i j := by
        have h7 : ι (-1) = -1 := by ext1; simp [ι]
        rw [map_mul, map_mul, map_zpow, h7, map_prod]; simp only [map_zpow]
      rw [← h6]; exact h5)
  simp only [fun i => (hvx i).1, fun i => (hvx i).2] at hrel
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, ← q_prod, ← q_prod, ← map_prod] at hrel
  rw [show ∏ i, z i = y from rfl, hvy.1, hvy.2] at hrel
  have h8 : q ψ T * (b * q χ0 c - a * q χ0 d) = 0 := by linear_combination -hrel
  have h9 := (mul_eq_zero.1 h8).resolve_left hψT'
  apply hχr
  have h10 : q χ0 (c ^ b * (d ^ a)⁻¹) = 0 := by
    rw [q_mul, q_inv, q_zpow, q_zpow]; linarith
  exact h10

end main
end Tempered

namespace Tempered
open Finset MvPolynomial

/-! ### The A-polynomial exists and is unique up to sign -/

section exist
variable {m : ℕ}

/-- the values of `(y, x_1, …, x_m)` for given `z` -/
def pt {S : Type} [CommRing S] (C : Fin m → Fin m → ℤ) (z : Fin m → Sˣ) (s : Option (Fin m)) : S :=
  s.elim ((∏ i, z i : Sˣ) : S) (solX C z)

lemma nahm_pt (C : Fin m → Fin m → ℤ) (x z : Fin m → ℂ) (y : ℂ) (h : Nahm C x z y) :
    (fun s : Option (Fin m) => s.elim y x) = pt C fun i => Units.mk0 (z i) (h.1 i) := by
  funext s
  cases s with
  | none => 
    show y = ((∏ i, Units.mk0 (z i) (h.1 i) : ℂˣ) : ℂ)
    rw [Units.coe_prod]; exact sub_eq_zero.1 h.2.2
  | some i =>
    show x i = (((-1) ^ C i i * (∏ j, Units.mk0 (z j) (h.1 j) ^ C i j)⁻¹ : ℂˣ) : ℂ) * (1 - z i)
    have h1 := h.2.1 i
    have e2 : ((-1 : ℂ)) ^ C i i * (-1) ^ C i i = 1 := by rw [← mul_zpow]; simp
    have e3 : ∏ j, z j ^ C i j ≠ 0 := prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (h.1 j)
    have e4 : (((-1) ^ C i i * (∏ j, Units.mk0 (z j) (h.1 j) ^ C i j)⁻¹ : ℂˣ) : ℂ) = (-1) ^ C i i * (∏ j, z j ^ C i j)⁻¹ := by
      push_cast; simp
    rw [e4, show 1 - z i = (-1) ^ C i i * x i * ∏ j, z j ^ C i j by linear_combination -h1]
    calc x i = ((-1 : ℂ) ^ C i i * (-1) ^ C i i) * x i * ((∏ j, z j ^ C i j)⁻¹ * ∏ j, z j ^ C i j) := by
          rw [e2, inv_mul_cancel₀ e3]; ring
      _ = _ := by ring

lemma map_pt {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (C : Fin m → Fin m → ℤ) (z : Fin m → Sˣ)
    (s : Option (Fin m)) : f (pt C z s) = pt C (fun j => Units.map (f : S →* S') (z j)) s := by
  cases s with
  | none =>
    show f ((∏ i, z i : Sˣ) : S) = ((∏ i, Units.map (f : S →* S') (z i) : S'ˣ) : S')
    rw [← map_prod]; rfl
  | some i => exact map_solX f C z i

lemma no_unit_vanish {σ S : Type} [CommRing S] [Nontrivial S] (f : σ → S) (p : MvPolynomial σ ℤ) (hp : IsUnit p) :
    ev f p ≠ 0 := (hp.map (ev f)).ne_zero

lemma exists_relation (C : Fin m → Fin m → ℤ) : ∃ A : MvPolynomial (Option (Fin m)) ℤ, Irreducible A ∧
    ∀ (S : Type) [CommRing S] (z : Fin m → Sˣ), ev (pt C z) A = 0 := by
  let D := MvPolynomial (Fin m) ℤ
  let P : D := ∏ i, X i
  let L := Localization.Away P
  have hP0 : P ≠ 0 := prod_ne_zero_iff.2 fun i _ => X_ne_zero i
  have hle : Submonoid.powers P ≤ nonZeroDivisors D := powers_le_nonZeroDivisors_of_noZeroDivisors hP0
  have hdom : IsDomain L := IsLocalization.isDomain_localization hle
  have hinj : Function.Injective (algebraMap D L) := IsLocalization.injective L hle
  have hP : IsUnit (algebraMap D L P) := IsLocalization.Away.algebraMap_isUnit P
  have hXu : ∀ i, IsUnit (algebraMap D L (X i)) := fun i =>
    isUnit_of_dvd_unit (map_dvd _ (dvd_prod_of_mem _ (mem_univ i))) hP
  let zL : Fin m → Lˣ := fun i => (hXu i).unit
  -- `m + 1` elements of a ring of transcendence degree `m`
  have hdep : ¬ AlgebraicIndependent ℤ (pt C zL) := by
    intro h
    have h1 := h.cardinalMk_le_trdeg
    have hfaith : FaithfulSMul D L := (faithfulSMul_iff_algebraMap_injective D L).2 hinj
    have h2 : Algebra.trdeg ℤ D + Algebra.trdeg D L = Algebra.trdeg ℤ L := trdeg_add_eq ℤ D
    have h3 : Algebra.IsAlgebraic D L := IsLocalization.isAlgebraic L (Submonoid.powers P)
    rw [trdeg_eq_zero (R := D) (A := L), add_zero, MvPolynomial.trdeg_of_isDomain] at h2
    rw [← h2] at h1
    simp at h1
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hg, hg0⟩ := hdep
  rw [ev_eq_aeval] at hg
  obtain ⟨A, hA, hA0⟩ : ∃ A, Irreducible A ∧ ev (pt C zL) A = 0 := by
    obtain ⟨F, hF, u, hu⟩ := WfDvdMonoid.exists_factors g hg0
    have h1 := congrArg (ev (pt C zL)) hu
    rw [hg, map_mul] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right (no_unit_vanish _ _ u.isUnit)
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h2
    obtain ⟨A, hA, hA0⟩ := h2
    exact ⟨A, hF A hA, hA0⟩
  refine ⟨A, hA, fun S _ z => ?_⟩
  let f2 : L →+* S := IsLocalization.Away.lift P (g := (aeval (fun i => (z i : S)) : D →ₐ[ℤ] S).toRingHom) (by
    show IsUnit (aeval (fun i => (z i : S)) (∏ i, X i)); rw [map_prod]; simp only [aeval_X]
    rw [← Units.coe_prod]; exact Units.isUnit _)
  have e2 : ∀ i, Units.map (f2 : L →* S) (zL i) = z i := fun i => Units.ext (by
    show f2 (algebraMap D L (X i)) = z i
    rw [IsLocalization.Away.lift_eq]; exact aeval_X _ _)
  have h3 := map_ev f2 (pt C zL) A
  simp only [map_pt, e2, hA0, map_zero] at h3
  exact h3.symm

/-- the quiver resultant exists -/
theorem exists_isQuiverResultant (C : Fin m → Fin m → ℤ) : ∃ A, IsQuiverResultant C A := by
  obtain ⟨A, hA, h⟩ := exists_relation C
  refine ⟨A, hA, fun x z y hz => ?_⟩
  rw [ev_eq_aeval, nahm_pt C x z y hz]; exact h ℂ _

/-- the quiver resultant is unique up to sign -/
theorem isQuiverResultant_unique (C : Fin m → Fin m → ℤ) (A B : MvPolynomial (Option (Fin m)) ℤ)
    (hA : IsQuiverResultant C A) (hB : IsQuiverResultant C B) : B = A ∨ B = -A := by
  obtain ⟨z, hz⟩ := exists_generic C
  have hN : Nahm C (solX C z) (fun i => z i) (∏ i, z i) := by
    refine ⟨fun i => (z i).ne_zero, fun i => ?_, by simp⟩
    have e2 : ((-1 : ℂ)) ^ C i i * (-1) ^ C i i = 1 := by rw [← mul_zpow]; simp
    have e3 : ∏ j, (z j : ℂ) ^ C i j ≠ 0 := prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (z j).ne_zero
    have e4 : solX C z i = (-1) ^ C i i * (∏ j, (z j : ℂ) ^ C i j)⁻¹ * (1 - z i) := by rw [solX]; push_cast; rfl
    rw [e4]
    calc (z i : ℂ) - 1 + (-1) ^ C i i * ((-1) ^ C i i * (∏ j, (z j : ℂ) ^ C i j)⁻¹ * (1 - z i)) * ∏ j, (z j : ℂ) ^ C i j
        = z i - 1 + ((-1 : ℂ) ^ C i i * (-1) ^ C i i) * ((∏ j, (z j : ℂ) ^ C i j)⁻¹ * ∏ j, (z j : ℂ) ^ C i j) * (1 - z i) := by ring
      _ = 0 := by rw [e2, inv_mul_cancel₀ e3]; ring
  have h1 := generates _ _ hz A hA.irreducible (hA.vanish _ _ _ hN) B (hB.vanish _ _ _ hN)
  have h2 : Associated A B := (hA.irreducible.associated_of_dvd hB.irreducible h1)
  obtain ⟨u, hu⟩ := h2
  obtain ⟨r, hr, hr'⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 u.isUnit
  rcases Int.isUnit_iff.1 hr with h | h
  · left; rw [← hu, hr', h]; simp
  · right; rw [← hu, hr', h]; simp

end exist

/-! ### Newton polygon, face polynomials, tempered polynomials -/

/-- the coefficient of `x^i y^j`, zero for negative `i` or `j` -/
noncomputable def coeffAt (P : MvPolynomial (Fin 2) ℂ) (i j : ℤ) : ℂ :=
  if 0 ≤ i ∧ 0 ≤ j then P.coeff (Finsupp.single 0 i.toNat + Finsupp.single 1 j.toNat) else 0

/-- `(u,v)` is the primitive direction vector of an edge of the Newton polygon of `P` and `(p,q)` is the vertex where the edge
starts: every monomial `x^i y^j` of `P` lies strictly to the left of the line, or is a point `(p,q) + k (u,v)` with `k ≥ 0`. -/
def IsEdge (P : MvPolynomial (Fin 2) ℂ) (p q : ℕ) (u v : ℤ) : Prop :=
  IsCoprime u v ∧ coeffAt P p q ≠ 0 ∧
    ∀ i j : ℕ, coeffAt P i j ≠ 0 → 0 < u * (j - q) - v * (i - p) ∨ ∃ k : ℕ, (i : ℤ) = p + k * u ∧ (j : ℤ) = q + k * v

/-- The face polynomial of an edge: `∑_k c_{(p,q)+k(u,v)} T^k`. (Lattice points of the edge have `k ≤ deg P`.) -/
noncomputable def facePoly (P : MvPolynomial (Fin 2) ℂ) (p q : ℕ) (u v : ℤ) : Polynomial ℂ :=
  ∑ k ∈ range (P.totalDegree + 1), Polynomial.monomial k (coeffAt P (p + k * u) (q + k * v))

/-- `P` is tempered: it is not zero, and all roots of its face polynomials are roots of unity. -/
def IsTempered (P : MvPolynomial (Fin 2) ℂ) : Prop :=
  P ≠ 0 ∧ ∀ p q u v, IsEdge P p q u v → ∀ τ : ℂ, (facePoly P p q u v).IsRoot τ → ∃ n : ℕ, 0 < n ∧ τ ^ n = 1

lemma wt2 (a b : ℤ) (d : Fin 2 →₀ ℕ) : wt ![a, b] d = d 0 * a + d 1 * b := by
  rw [wt, Finsupp.sum_fintype _ _ (by simp)]; simp [Fin.sum_univ_two]

lemma fin2_eq (d : Fin 2 →₀ ℕ) : Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by
  ext i; fin_cases i <;> simp

lemma coeffAt_nat (P : MvPolynomial (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) : coeffAt P (d 0) (d 1) = P.coeff d := by
  rw [coeffAt, ite_eq_left ⟨by positivity, by positivity⟩, Int.toNat_natCast, Int.toNat_natCast, fin2_eq]

lemma le_deg (P : MvPolynomial (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) (h : P.coeff d ≠ 0) : d 0 + d 1 ≤ P.totalDegree := by
  have := le_totalDegree (mem_support_iff.2 h)
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

/-- the initial form at `(c,d)` in terms of the face polynomial at `c^u d^v` -/
lemma face_eval (P : MvPolynomial (Fin 2) ℂ) (p q : ℕ) (u v : ℤ) (h : IsEdge P p q u v) (c d : ℂˣ) :
    aeval ![(c : ℂ), (d : ℂ)] (part ![-v, u] (-v * p + u * q) P)
      = (c : ℂ) ^ p * (d : ℂ) ^ q * (facePoly P p q u v).eval ((c ^ u * d ^ v : ℂˣ) : ℂ) := by
  classical
  obtain ⟨hc, hpq, hs⟩ := h
  have hpd : p + q ≤ P.totalDegree := by
    have h1 := le_deg P (Finsupp.single 0 p + Finsupp.single 1 q) (by
      rw [← coeffAt_nat]; simpa using hpq)
    simpa using h1
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h'; push Not at h'; rw [h'.1, h'.2] at hc; exact not_isCoprime_zero_zero hc
  rw [part, map_sum, facePoly, Polynomial.eval_finsetSum, mul_sum]
  -- match lattice points
  symm
  apply sum_bij_ne_zero (i := fun (k : ℕ) _ _ => Finsupp.single 0 ((p : ℤ) + k * u).toNat + Finsupp.single 1 ((q : ℤ) + k * v).toNat)
  · intro k _ hk
    have h0 : coeffAt P (p + k * u) (q + k * v) ≠ 0 := by
      intro h0; apply hk; rw [h0]; simp
    have h1 : 0 ≤ (p : ℤ) + k * u ∧ 0 ≤ (q : ℤ) + k * v := by
      by_contra h1; exact h0 (by rw [coeffAt, ite_eq_right h1])
    rw [coeffAt, ite_eq_left h1] at h0
    refine mem_filter.2 ⟨mem_support_iff.2 h0, ?_⟩
    rw [wt2]; simp [h1.1, h1.2]; ring
  · intro k _ hk k' _ hk' e
    have h1 : ∀ k : ℕ, (c : ℂ) ^ p * (d : ℂ) ^ q * Polynomial.eval ((c ^ u * d ^ v : ℂˣ) : ℂ)
        (Polynomial.monomial k (coeffAt P (p + k * u) (q + k * v))) ≠ 0 → 0 ≤ (p : ℤ) + k * u ∧ 0 ≤ (q : ℤ) + k * v := by
      intro k hk
      by_contra h1; exact hk (by rw [coeffAt, ite_eq_right h1]; simp)
    have h2 := h1 k hk
    have h3 := h1 k' hk'
    have e0 := DFunLike.congr_fun e 0
    have e1 := DFunLike.congr_fun e 1
    simp at e0 e1
    have e0' : (k : ℤ) * u = k' * u := by omega
    have e1' : (k : ℤ) * v = k' * v := by omega
    rcases huv with hu | hv
    · exact_mod_cast mul_right_cancel₀ hu e0'
    · exact_mod_cast mul_right_cancel₀ hv e1'
  · intro e he _
    obtain ⟨he1, he2⟩ := mem_filter.1 he
    have he1 := mem_support_iff.1 he1
    rw [wt2] at he2
    rcases hs (e 0) (e 1) (by rwa [coeffAt_nat]) with h | ⟨k, hk0, hk1⟩
    · exfalso; linarith
    · have hd := le_deg P e he1
      have hk : k ≤ P.totalDegree := by
        by_contra hlt
        push Not at hlt
        have hlt' : (P.totalDegree : ℤ) < k := by exact_mod_cast hlt
        have hpd' : (p : ℤ) + q ≤ P.totalDegree := by exact_mod_cast hpd
        have hd' : (e 0 : ℤ) + e 1 ≤ P.totalDegree := by exact_mod_cast hd
        have key : ∀ (w : ℤ) (a b : ℕ), w ≠ 0 → (b : ℤ) = a + k * w → a ≤ P.totalDegree → b ≤ P.totalDegree → False := by
          intro w a b hw hb ha hb'
          have ha' : (a : ℤ) ≤ P.totalDegree := by exact_mod_cast ha
          have hb'' : (b : ℤ) ≤ P.totalDegree := by exact_mod_cast hb'
          rcases lt_or_gt_of_ne hw with h | h
          · nlinarith
          · nlinarith
        rcases huv with hu | hv
        · exact key u p (e 0) hu hk0 (by omega) (by omega)
        · exact key v q (e 1) hv hk1 (by omega) (by omega)
      refine ⟨k, mem_range.2 (by omega), ?_, ?_⟩
      · rw [← hk0, ← hk1, coeffAt_nat, Polynomial.eval_monomial]
        have hc0 : ((c ^ u * d ^ v : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ c.ne_zero) (pow_ne_zero _ d.ne_zero)) (mul_ne_zero he1 (pow_ne_zero _ hc0))
      · rw [← hk0, ← hk1]; simp [fin2_eq]
  · intro k _ hk
    have h1 : 0 ≤ (p : ℤ) + k * u ∧ 0 ≤ (q : ℤ) + k * v := by
      by_contra h1; exact hk (by rw [coeffAt, ite_eq_right h1]; simp)
    rw [coeffAt, ite_eq_left h1, Polynomial.eval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two]
    have hx : (c : ℂ) ^ ((p : ℤ) + k * u).toNat = c ^ p * ((c : ℂ) ^ u) ^ k := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h1.1, zpow_add₀ c.ne_zero, zpow_natCast, mul_comm (k : ℤ), zpow_mul, zpow_natCast]
    have hy : (d : ℂ) ^ ((q : ℤ) + k * v).toNat = d ^ q * ((d : ℂ) ^ v) ^ k := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h1.2, zpow_add₀ d.ne_zero, zpow_natCast, mul_comm (k : ℤ), zpow_mul, zpow_natCast]
    simp [hx, hy]; ring
end Tempered

namespace Tempered
open Finset MvPolynomial

section final
variable {m : ℕ}

lemma part_monomial {σ R : Type} [CommSemiring R] (w : σ → ℤ) (n : ℤ) (d : σ →₀ ℕ) (c : R) :
    part w n (monomial d c) = if wt w d = n then monomial d c else 0 := by
  classical
  ext e
  rw [coeff_part]
  by_cases h : d = e
  · subst h; split_ifs <;> simp
  · split_ifs <;> simp [coeff_monomial, h]

lemma part_add {σ R : Type} [CommSemiring R] (w : σ → ℤ) (n : ℤ) (f g : MvPolynomial σ R) :
    part w n (f + g) = part w n f + part w n g := by
  classical
  ext e
  rw [MvPolynomial.coeff_add, coeff_part, coeff_part, coeff_part, MvPolynomial.coeff_add]
  split_ifs <;> simp

lemma part_zero {σ R : Type} [CommSemiring R] (w : σ → ℤ) (n : ℤ) : part w n (0 : MvPolynomial σ R) = 0 := by
  simp [part]

lemma quiverA_monomial (l : Fin m → ℂ) (u : Option (Fin m) →₀ ℕ) (r : ℤ) :
    quiverA l (monomial u r) = monomial (Finsupp.single 0 (∑ i, u (some i)) + Finsupp.single 1 (u none))
      ((r : ℂ) * ∏ i, l i ^ u (some i)) := by
  have h1 : algebraMap ℤ (MvPolynomial (Fin 2) ℂ) r = MvPolynomial.C (r : ℂ) := by simp
  rw [quiverA, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_option, h1]
  simp only [Option.elim, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← map_pow, ← map_prod]
  have h2 : ∀ (k n : ℕ) (c : ℂ), monomial (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 n) c
      = MvPolynomial.C c * X 0 ^ k * X 1 ^ n := by
    intro k n c
    rw [C_mul_X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [h2, map_mul]; ring

/-- substitution commutes with taking the part of a given weight -/
lemma part_quiverA (l : Fin m → ℂ) (a b n : ℤ) (A : MvPolynomial (Option (Fin m)) ℤ) :
    part ![a, b] n (quiverA l A) = quiverA l (part (fun s : Option (Fin m) => s.elim b fun _ => a) n A) := by
  induction A using MvPolynomial.induction_on' with
  | monomial u r =>
    have h : wt ![a, b] (Finsupp.single 0 (∑ i, u (some i)) + Finsupp.single 1 (u none))
        = wt (fun s : Option (Fin m) => s.elim b fun _ => a) u := by
      rw [wt2, wt, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
      simp [sum_mul, add_comm]
    rw [quiverA_monomial, part_monomial, part_monomial, h]
    split_ifs
    · rw [quiverA_monomial]
    · simp [quiverA]
  | add p q hp hq =>
    have h : ∀ p q, quiverA l (p + q) = quiverA l p + quiverA l q := fun p q => map_add _ p q
    rw [h, part_add, part_add, h, hp, hq]

lemma eval_quiverA (l : Fin m → ℂ) (c d : ℂ) (A : MvPolynomial (Option (Fin m)) ℤ) :
    aeval ![c, d] (quiverA l A) = aeval (fun s : Option (Fin m) => s.elim d fun i => l i * c) A := by
  rw [ev_eq_aeval, quiverA, ev_eq_aeval]
  have := map_ev (aeval ![c, d] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ).toRingHom
    (fun s : Option (Fin m) => s.elim (X 1) (fun i => MvPolynomial.C (l i) * X 0)) A
  refine this.trans ?_
  congr 2
  funext s
  cases s with
  | none => show aeval ![c, d] (X 1) = d; simp
  | some i => show aeval ![c, d] (MvPolynomial.C (l i) * X 0) = l i * c; simp

/-- The general theorem: if the `λ_i` lie in a subgroup `H` of `ℂˣ` (and `ℂˣ/H` is not torsion), then the A-polynomial
is not zero and every root of every face polynomial has a power in `H`. -/
theorem face_roots (C : Fin m → Fin m → ℤ) (hC : ∀ i j, C i j = C j i) (A : MvPolynomial (Option (Fin m)) ℤ)
    (hA : IsQuiverResultant C A) (H : Subgroup ℂˣ) (hH : ∃ r : ℂˣ, ∀ n : ℕ, 0 < n → r ^ n ∉ H)
    (l : Fin m → ℂˣ) (hl : ∀ i, l i ∈ H) :
    quiverA (fun i => (l i : ℂ)) A ≠ 0 ∧ ∀ p q u v, IsEdge (quiverA (fun i => (l i : ℂ)) A) p q u v →
      ∀ τ : ℂ, (facePoly (quiverA (fun i => (l i : ℂ)) A) p q u v).IsRoot τ →
        ∃ t : ℂˣ, (t : ℂ) = τ ∧ ∃ n : ℕ, 0 < n ∧ t ^ n ∈ H := by
  -- the lowest part does not cancel under the substitution
  have hlow : ∀ a b : ℤ, IsCoprime a b → ∃ N : ℤ, 
      part (fun s : Option (Fin m) => s.elim b fun _ => a) N A ≠ 0 ∧
      (∀ n < N, part (fun s : Option (Fin m) => s.elim b fun _ => a) n A = 0) ∧
      part ![a, b] N (quiverA (fun i => (l i : ℂ)) A) ≠ 0 := by
    classical
    intro a b hab
    obtain ⟨e, he, hmin⟩ := exists_min_image A.support (wt fun s : Option (Fin m) => s.elim b fun _ => a)
      (support_nonempty.2 hA.irreducible.ne_zero)
    have h1 : part (fun s : Option (Fin m) => s.elim b fun _ => a) (wt (fun s : Option (Fin m) => s.elim b fun _ => a) e) A ≠ 0 := by
      intro h
      have := congrArg (fun f => f.coeff e) h
      simp only [coeff_part, ite_true] at this
      exact (mem_support_iff.1 he) (by simpa using this)
    have h2 : ∀ n < wt (fun s : Option (Fin m) => s.elim b fun _ => a) e,
        part (fun s : Option (Fin m) => s.elim b fun _ => a) n A = 0 := by
      intro n hn
      ext d
      rw [coeff_part]
      split_ifs with h
      · by_contra hd
        have := hmin d (mem_support_iff.2 (by simpa using hd))
        omega
      · simp
    refine ⟨_, h1, h2, fun h0 => ?_⟩
    obtain ⟨r, hr⟩ := hH
    obtain ⟨x, y, hxy⟩ := hab
    obtain ⟨n, hn, hmem⟩ := key C hC A hA H l hl a b _ (r ^ y) (r ^ (-x)) h1 h2 (by
      rw [← eval_quiverA, ← part_quiverA, h0, map_zero])
    apply hr n hn
    have : (r ^ y) ^ b * ((r ^ (-x)) ^ a)⁻¹ = r := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_neg, ← zpow_add]
      rw [show y * b + -(-x * a) = 1 by linarith, zpow_one]
    rwa [this] at hmem
  refine ⟨fun h0 => ?_, fun p q u v hE τ hτ => ?_⟩
  · obtain ⟨N, -, -, h⟩ := hlow 1 0 isCoprime_one_left
    exact h (by rw [h0, part_zero])
  · classical
    have hE' := hE
    obtain ⟨huv, hpq, hs⟩ := hE
    obtain ⟨N, h1, h2, h3⟩ := hlow (-v) u (huv.symm.neg_left)
    set P := quiverA (fun i => (l i : ℂ)) A with hP
    -- `N` is the weight of the edge
    have hwt : ∀ d : Fin 2 →₀ ℕ, P.coeff d ≠ 0 → -v * p + u * q ≤ wt ![-v, u] d := by
      intro d hd
      rw [wt2]
      rcases hs (d 0) (d 1) (by rwa [coeffAt_nat]) with h | ⟨k, h, h'⟩
      · linarith
      · rw [h, h']; linarith
    have hN1 : N ≤ -v * p + u * q := by
      by_contra hlt
      push Not at hlt
      have h4 := h2 _ hlt
      have h5 := part_quiverA (fun i => (l i : ℂ)) (-v) u (-v * p + u * q) A
      rw [h4, ← hP] at h5
      have h6 := congrArg (fun f => f.coeff (Finsupp.single 0 p + Finsupp.single 1 q)) h5
      simp only [coeff_part, wt2] at h6
      have h7 : P.coeff (Finsupp.single 0 p + Finsupp.single 1 q) ≠ 0 := by rw [← coeffAt_nat]; simpa using hpq
      apply h7
      rw [ite_eq_left (by simp; ring)] at h6
      rw [h6]; simp [quiverA]
    have hN2 : -v * p + u * q ≤ N := by
      by_contra hlt
      push Not at hlt
      apply h3
      ext d
      rw [coeff_part]
      split_ifs with h
      · by_contra hd
        have := hwt d (by simpa using hd)
        omega
      · simp
    have hN : N = -v * p + u * q := le_antisymm hN1 hN2
    subst hN
    -- the root is not zero
    have hτ0 : τ ≠ 0 := by
      rintro rfl
      apply hpq
      have h4 : (facePoly P p q u v).eval 0 = 0 := hτ
      rw [facePoly, Polynomial.eval_finsetSum, sum_eq_single_of_mem 0 (by simp)
        (fun k _ hk => by simp [Polynomial.eval_monomial, hk])] at h4
      simpa using h4
    obtain ⟨x, y, hxy⟩ := huv
    let t : ℂˣ := Units.mk0 τ hτ0
    have ht : (t ^ x) ^ u * (t ^ y) ^ v = t := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, hxy, zpow_one]
    obtain ⟨n, hn, hmem⟩ := key C hC A hA H l hl (-v) u _ (t ^ x) (t ^ y) h1 h2 (by
      rw [← eval_quiverA, ← part_quiverA, ← hP, face_eval P p q u v hE', ht]
      have h4 : (facePoly P p q u v).eval τ = 0 := hτ
      rw [show ((t : ℂˣ) : ℂ) = τ from rfl, h4, mul_zero])
    refine ⟨t, rfl, n, hn, ?_⟩
    rwa [zpow_neg, inv_inv, ht] at hmem

lemma two_pow_ne (n : ℕ) (hn : 0 < n) : (2 : ℂ) ^ n ≠ 1 := by
  intro h
  have h1 := congrArg norm h
  rw [norm_pow, Complex.norm_ofNat, norm_one] at h1
  exact absurd h1 (one_lt_pow₀ one_lt_two hn.ne').ne'

/-- **Conjecture 4.1 of Noshchenko.** For every symmetric integer matrix `C`, the quiver A-polynomial
`A(x,y) = A(λ_1 x, …, λ_m x, y)` is tempered, for all roots of unity `λ_i`. -/
theorem quiverA_tempered (C : Fin m → Fin m → ℤ) (hC : ∀ i j, C i j = C j i) (A : MvPolynomial (Option (Fin m)) ℤ)
    (hA : IsQuiverResultant C A) (l : Fin m → ℂ) (hl : ∀ i, ∃ n : ℕ, 0 < n ∧ l i ^ n = 1) : IsTempered (quiverA l A) := by
  have hl0 : ∀ i, l i ≠ 0 := by
    intro i h0
    obtain ⟨n, hn, h⟩ := hl i
    rw [h0, zero_pow hn.ne'] at h; exact zero_ne_one h
  obtain ⟨h1, h2⟩ := face_roots C hC A hA (CommGroup.torsion ℂˣ) ⟨Units.mk0 2 two_ne_zero, fun n hn hmem => by
      obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hmem
      have := congrArg (Units.val) h
      rw [← pow_mul] at this
      exact two_pow_ne (n * k) (by positivity) (by simpa using this)⟩
    (fun i => Units.mk0 (l i) (hl0 i)) (fun i => by
      obtain ⟨n, hn, h⟩ := hl i
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Units.ext (by simpa using h)⟩)
  refine ⟨h1, fun p q u v hE τ hτ => ?_⟩
  obtain ⟨t, rfl, n, hn, hmem⟩ := h2 p q u v hE τ hτ
  obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hmem
  refine ⟨n * k, by positivity, ?_⟩
  have := congrArg (Units.val) h
  rw [← pow_mul] at this
  simpa using this

/-- the principal specialization `A(x,y) = A(x, …, x, y)` -/
theorem quiverA_tempered_principal (C : Fin m → Fin m → ℤ) (hC : ∀ i j, C i j = C j i)
    (A : MvPolynomial (Option (Fin m)) ℤ) (hA : IsQuiverResultant C A) : IsTempered (quiverA (fun _ => 1) A) :=
  quiverA_tempered C hC A hA _ fun _ => ⟨1, one_pos, by simp⟩

/-- if all `|λ_i| = 1`, then all roots of all face polynomials lie on the unit circle -/
theorem quiverA_unit_circle (C : Fin m → Fin m → ℤ) (hC : ∀ i j, C i j = C j i) (A : MvPolynomial (Option (Fin m)) ℤ)
    (hA : IsQuiverResultant C A) (l : Fin m → ℂ) (hl : ∀ i, ‖l i‖ = 1) :
    quiverA l A ≠ 0 ∧ ∀ p q u v, IsEdge (quiverA l A) p q u v →
      ∀ τ : ℂ, (facePoly (quiverA l A) p q u v).IsRoot τ → ‖τ‖ = 1 := by
  have hl0 : ∀ i, l i ≠ 0 := fun i h0 => by have := hl i; rw [h0] at this; simp at this
  let H : Subgroup ℂˣ := (((normHom : ℂ →*₀ ℝ) : ℂ →* ℝ).comp (Units.coeHom ℂ)).ker
  have hH : ∀ t : ℂˣ, t ∈ H ↔ ‖(t : ℂ)‖ = 1 := fun t => Iff.rfl
  obtain ⟨h1, h2⟩ := face_roots C hC A hA H ⟨Units.mk0 2 two_ne_zero, fun n hn hmem => by
      have h := (hH _).1 hmem
      rw [Units.val_pow_eq_pow_val, norm_pow] at h
      have h' : ‖(2 : ℂ)‖ ^ n = 1 := h
      rw [Complex.norm_ofNat] at h'
      exact absurd h' (one_lt_pow₀ one_lt_two hn.ne').ne'⟩
    (fun i => Units.mk0 (l i) (hl0 i)) (fun i => (hH _).2 (hl i))
  refine ⟨h1, fun p q u v hE τ hτ => ?_⟩
  obtain ⟨t, rfl, n, hn, hmem⟩ := h2 p q u v hE τ hτ
  have h := (hH _).1 hmem
  rw [Units.val_pow_eq_pow_val, norm_pow] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h

end final
end Tempered

#print axioms Tempered.quiverA_tempered
#print axioms Tempered.quiverA_unit_circle
#print axioms Tempered.face_roots
#print axioms Tempered.exists_isQuiverResultant
#print axioms Tempered.isQuiverResultant_unique
