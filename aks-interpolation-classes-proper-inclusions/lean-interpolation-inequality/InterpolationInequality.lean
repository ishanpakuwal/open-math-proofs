import Mathlib

/-! Ameur–Kaijser–Silvestrov (J. Operator Theory 57 (2007)), Conjecture 3.4, with the class
`C_m` defined by the paper's interpolation inequality (1.1): `AKS.conjecture_3_4'`.
Parts 1-13 are copied from MatrixMonotoneClasses.lean (where `C_m` has the form of the paper's
Corollary 2.4); part 18 defines `C'` by (1.1), proves `C_imp_C'` and the non-membership
lemma `not_C'_of` through an explicit contraction. AI-assisted proof (Claude). -/

section part1

/-! Polynomial lemmas: partial fractions, double roots, compactness. -/

open Polynomial Finset

namespace SP

/-- The polynomial `Σ_j z_j ∏_{l ≠ j} (X + μ_l)`. -/
noncomputable def qpoly {N : ℕ} (μ z : Fin N → ℝ) : ℝ[X] :=
  ∑ j, C (z j) * ∏ l ∈ univ.erase j, (X + C (μ l))

lemma monic_prodErase {N : ℕ} (μ : Fin N → ℝ) (j : Fin N) :
    (∏ l ∈ univ.erase j, (X + C (μ l))).Monic :=
  monic_prod_of_monic _ _ (fun l _ => monic_X_add_C _)

lemma natDegree_prodErase {N : ℕ} (μ : Fin N → ℝ) (j : Fin N) :
    (∏ l ∈ univ.erase j, (X + C (μ l))).natDegree = N - 1 := by
  rw [natDegree_prod_of_monic _ _ (fun l _ => monic_X_add_C _)]
  simp [natDegree_X_add_C, Finset.card_erase_of_mem]

lemma natDegree_qpoly_le {N : ℕ} (μ z : Fin N → ℝ) : (qpoly μ z).natDegree ≤ N - 1 := by
  unfold qpoly
  refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_prodErase]

lemma coeff_qpoly {N : ℕ} (μ z : Fin N → ℝ) : (qpoly μ z).coeff (N - 1) = ∑ j, z j := by
  unfold qpoly
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [coeff_C_mul]
  have h := (monic_prodErase μ j).coeff_natDegree
  rw [natDegree_prodErase] at h
  rw [h, mul_one]

lemma eval_qpoly {N : ℕ} (μ z : Fin N → ℝ) (u : ℝ) (hu : ∀ l, u + μ l ≠ 0) :
    (qpoly μ z).eval u = (∑ j, z j / (u + μ j)) * ∏ l, (u + μ l) := by
  unfold qpoly
  rw [eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  rw [← Finset.mul_prod_erase univ (fun l => u + μ l) (mem_univ j)]
  field_simp [hu j]

/-! Partial fractions (Lagrange). -/

lemma pf {m : ℕ} (x : Fin m → ℝ) (hx : Function.Injective x) (P : ℝ[X])
    (hP : P.degree < m) (t : ℝ) (ht : ∀ j, t ≠ x j) :
    P.eval t = (∏ j, (t - x j)) *
      ∑ j, P.eval (x j) * Lagrange.nodalWeight univ x j / (t - x j) := by
  have hinj : Set.InjOn x (univ : Finset (Fin m)) := fun a _ b _ h => hx h
  have h1 := Lagrange.eq_interpolate (s := univ) (v := x) (f := P) hinj (by simpa using hP)
  conv_lhs => rw [h1]
  rw [Lagrange.interpolate_apply, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [eval_mul, eval_C, Lagrange.eval_basis_not_at_node (mem_univ j) (ht j),
    Lagrange.eval_nodal]
  ring

/-- The partial-fraction coefficients sum to zero when the degree is at most `m - 2`. -/
lemma pf_sum_zero {m : ℕ} (x : Fin m → ℝ) (hx : Function.Injective x) (P : ℝ[X])
    (hP : P.natDegree + 1 < m) :
    ∑ j, P.eval (x j) * Lagrange.nodalWeight univ x j = 0 := by
  -- choose t larger than every node
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ j, x j < t := by
    refine ⟨∑ j, |x j| + 1, fun j => ?_⟩
    have := Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (mem_univ j)
    have := le_abs_self (x j); linarith
  have htne : ∀ j, t ≠ x j := fun j => (ht j).ne'
  have hP1 : P.degree < (m : WithBot ℕ) :=
    (degree_le_natDegree).trans_lt (by exact_mod_cast (by omega : P.natDegree < m))
  have hXP : (X * P).degree < (m : WithBot ℕ) := by
    refine (degree_le_natDegree).trans_lt ?_
    have : (X * P).natDegree ≤ P.natDegree + 1 := by
      refine (natDegree_mul_le).trans ?_
      have := natDegree_X_le (R := ℝ); omega
    exact_mod_cast (by omega : (X * P).natDegree < m)
  have e1 := pf x hx P hP1 t htne
  have e2 := pf x hx (X * P) hXP t htne
  simp only [eval_mul, eval_X] at e2
  rw [e1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum] at e2
  have hN : (∏ j, (t - x j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (htne j))
  have : ∑ j, (∏ j, (t - x j)) * (P.eval (x j) * Lagrange.nodalWeight univ x j) = 0 := by
    have key : ∀ j ∈ (univ : Finset (Fin m)),
        t * ((∏ j, (t - x j)) * (P.eval (x j) * Lagrange.nodalWeight univ x j / (t - x j))) -
        (∏ j, (t - x j)) * (x j * P.eval (x j) * Lagrange.nodalWeight univ x j / (t - x j)) =
        (∏ j, (t - x j)) * (P.eval (x j) * Lagrange.nodalWeight univ x j) := by
      intro j _
      have := sub_ne_zero.mpr (htne j)
      field_simp
    rw [← Finset.sum_congr rfl key, Finset.sum_sub_distrib, e2, sub_self]
  rw [← Finset.mul_sum] at this
  exact (mul_eq_zero.mp this).resolve_left hN

/-! Double roots of nonnegative polynomials. -/

lemma sq_dvd_of_min {P : ℝ[X]} (hP0 : P ≠ 0) {t : ℝ} (ht : 0 < t)
    (hpos : ∀ x, 0 < x → 0 ≤ P.eval x) (hz : P.eval t = 0) : (X - C t) ^ 2 ∣ P := by
  have hmin : IsLocalMin (fun x => P.eval x) t := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    rw [hz]; exact hpos y hy
  have hd : P.derivative.eval t = 0 := by
    rw [← Polynomial.deriv]; exact hmin.deriv_eq_zero
  have h1 : 1 < P.rootMultiplicity t :=
    (one_lt_rootMultiplicity_iff_isRoot hP0).mpr ⟨hz, hd⟩
  exact (le_rootMultiplicity_iff hP0).mp h1

/-- A nonzero polynomial `≥ 0` on `(0,∞)` vanishing at `k` distinct positive points
(and possibly at `0`) has degree at least `2k` (resp. `2k+1`). -/
lemma eq_zero_of_roots {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t)
    (htp : ∀ i, 0 < t i) (z : Bool) (P : ℝ[X])
    (hdeg : P.natDegree < 2 * k + (if z then 1 else 0))
    (hpos : ∀ x, 0 < x → 0 ≤ P.eval x) (hz : ∀ i, P.eval (t i) = 0)
    (h0 : z = true → P.eval 0 = 0) : P = 0 := by
  by_contra hP0
  have hdvd : (∏ i, (X - C (t i)) ^ 2) ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ (fun i _ => sq_dvd_of_min hP0 (htp i) hpos (hz i))
    intro i _ j _ hij
    exact ((pairwise_coprime_X_sub_C ht) hij).pow
  have hdegprod : (∏ i, (X - C (t i)) ^ 2 : ℝ[X]).natDegree = 2 * k := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow 2)]
    simp [natDegree_pow, natDegree_X_sub_C, mul_comm]
  cases z with
  | false =>
    have := natDegree_le_of_dvd hdvd hP0
    simp at hdeg; omega
  | true =>
    have hX : X ∣ P := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact h0 rfl
    have hcop : IsCoprime (X : ℝ[X]) (∏ i, (X - C (t i)) ^ 2) := by
      refine IsCoprime.prod_right (fun i _ => IsCoprime.pow_right ?_)
      have := isCoprime_X_sub_C_of_isUnit_sub (R := ℝ) (a := 0) (b := t i)
        (sub_ne_zero.mpr (htp i).ne).isUnit
      simpa using this
    have hd2 := natDegree_le_of_dvd (hcop.mul_dvd hX hdvd) hP0
    have hpne : (∏ i, (X - C (t i)) ^ 2 : ℝ[X]) ≠ 0 :=
      (monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (t i)).pow 2)).ne_zero
    rw [natDegree_mul X_ne_zero hpne, natDegree_X, hdegprod] at hd2
    simp at hdeg; omega

end SP

end part1

section part2

/-! Compactness: on the cone of polynomials `≥ 0` on `(0,∞)` of bounded degree, the value at
`s` is bounded by a multiple of the sum of the values at points where no nonzero member of the
cone can vanish simultaneously. -/

open Polynomial Finset

namespace SP

lemma nonneg_at_zero (P : ℝ[X]) (h : ∀ x, 0 < x → 0 ≤ P.eval x) : 0 ≤ P.eval 0 := by
  have hc : ContinuousWithinAt (fun x => P.eval x) (Set.Ioi 0) 0 :=
    (P.continuous.continuousAt).continuousWithinAt
  refine ge_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using h x hx

lemma nonneg_at (P : ℝ[X]) (h : ∀ x, 0 < x → 0 ≤ P.eval x) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ P.eval r := by
  rcases hr.lt_or_eq with hr | hr
  · exact h r hr
  · rw [← hr]; exact nonneg_at_zero P h

/-- polynomial with coefficient vector `c` -/
noncomputable def toP {d : ℕ} (c : Fin (d + 1) → ℝ) : ℝ[X] := ∑ m, C (c m) * X ^ (m : ℕ)

lemma eval_toP {d : ℕ} (c : Fin (d + 1) → ℝ) (x : ℝ) :
    (toP c).eval x = ∑ m, c m * x ^ (m : ℕ) := by
  simp [toP, eval_finsetSum]

lemma natDegree_toP {d : ℕ} (c : Fin (d + 1) → ℝ) : (toP c).natDegree ≤ d := by
  unfold toP
  refine natDegree_sum_le_of_forall_le _ _ (fun m _ => ?_)
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := m.isLt; omega

lemma coeff_toP {d : ℕ} (c : Fin (d + 1) → ℝ) (m : Fin (d + 1)) : (toP c).coeff m = c m := by
  unfold toP
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    have : (m : ℕ) ≠ b := fun h => hb (Fin.ext h.symm)
    simp [this]
  · simp

lemma eval_eq_fin {d : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ d) (x : ℝ) :
    P.eval x = ∑ m : Fin (d + 1), P.coeff m * x ^ (m : ℕ) := by
  rw [eval_eq_sum_range' (n := d + 1) (by omega)]
  exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * x ^ i) (d + 1)).symm

theorem compact_bound (d k : ℕ) (r : Fin k → ℝ) (hr : ∀ i, 0 ≤ r i) (s : ℝ)
    (H : ∀ P : ℝ[X], P.natDegree ≤ d → (∀ x, 0 < x → 0 ≤ P.eval x) →
      (∀ i, P.eval (r i) = 0) → P = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : ℝ[X], P.natDegree ≤ d → (∀ x, 0 < x → 0 ≤ P.eval x) →
      P.eval s ≤ K * ∑ i, P.eval (r i) := by
  set ev : (Fin (d + 1) → ℝ) → ℝ → ℝ := fun c x => ∑ m, c m * x ^ (m : ℕ) with hev
  have hevc : ∀ x, Continuous (fun c => ev c x) := fun x => by
    simp only [hev]; fun_prop
  set Kset : Set (Fin (d + 1) → ℝ) :=
    Metric.sphere 0 1 ∩ ⋂ x ∈ Set.Ioi (0 : ℝ), {c | 0 ≤ ev c x} with hK
  have hKc : IsCompact Kset := by
    refine (isCompact_sphere 0 1).inter_right ?_
    refine isClosed_biInter (fun x _ => ?_)
    exact isClosed_le continuous_const (hevc x)
  have memK : ∀ c, c ∈ Kset ↔ ‖c‖ = 1 ∧ ∀ x, 0 < x → 0 ≤ ev c x := by
    intro c; simp [hK, Set.mem_iInter]
  set F : (Fin (d + 1) → ℝ) → ℝ := fun c => ∑ i, ev c (r i) with hF
  set G : (Fin (d + 1) → ℝ) → ℝ := fun c => ev c s with hG
  have hFc : Continuous F := by simp only [hF]; exact continuous_finsetSum _ (fun i _ => hevc (r i))
  have hGc : Continuous G := hevc s
  -- relation to polynomials
  have evP : ∀ (P : ℝ[X]), P.natDegree ≤ d → ∀ x,
      P.eval x = ev (fun m => P.coeff m) x := fun P hP x => eval_eq_fin P hP x
  rcases Kset.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun P hP hpos => ?_⟩
    by_cases hP0 : P = 0
    · simp [hP0]
    exfalso
    set c : Fin (d + 1) → ℝ := fun m => P.coeff m
    have hc0 : c ≠ 0 := by
      intro h; apply hP0
      refine Polynomial.ext_iff.mpr (fun m => ?_)
      by_cases hm : m ≤ d
      · have := congrFun h ⟨m, by omega⟩; simpa [c] using this
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have : ‖c‖⁻¹ • c ∈ Kset := by
      rw [memK]; refine ⟨?_, fun x hx => ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      · have h1 : ev (‖c‖⁻¹ • c) x = ‖c‖⁻¹ * ev c x := by
          simp only [hev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h1, ← evP P hP]; exact mul_nonneg (inv_nonneg.mpr hn.le) (hpos x hx)
    rw [he] at this; exact this
  obtain ⟨c0, hc0K, hc0min⟩ := hKc.exists_isMinOn hne hFc.continuousOn
  obtain ⟨c1, hc1K, hc1max⟩ := hKc.exists_isMaxOn hne hGc.continuousOn
  rw [memK] at hc0K
  have hf0 : 0 < F c0 := by
    have hnn : ∀ i, 0 ≤ ev c0 (r i) := fun i => by
      have := nonneg_at (toP c0) (fun x hx => by rw [eval_toP]; exact hc0K.2 x hx) (hr i)
      rwa [eval_toP] at this
    rcases (Finset.sum_nonneg (fun i _ => hnn i)).lt_or_eq with h | h
    · exact h
    exfalso
    have hz : ∀ i, ev c0 (r i) = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp h.symm i (mem_univ _)
    have := H (toP c0) (natDegree_toP c0) (fun x hx => by rw [eval_toP]; exact hc0K.2 x hx)
      (fun i => by rw [eval_toP]; exact hz i)
    have hc : c0 = 0 := by
      funext m; rw [← coeff_toP c0 m, this]; simp
    rw [hc, norm_zero] at hc0K; exact zero_ne_one hc0K.1
  refine ⟨(|G c1| + 1) / F c0, div_pos (by positivity) hf0, fun P hP hpos => ?_⟩
  by_cases hP0 : P = 0
  · simp [hP0]
  set c : Fin (d + 1) → ℝ := fun m => P.coeff m
  have hc0 : c ≠ 0 := by
    intro h; apply hP0
    refine Polynomial.ext_iff.mpr (fun m => ?_)
    by_cases hm : m ≤ d
    · have := congrFun h ⟨m, by omega⟩; simpa [c] using this
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hsc : ∀ x, ev (‖c‖⁻¹ • c) x = ‖c‖⁻¹ * ev c x := fun x => by
    simp only [hev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hmem : ‖c‖⁻¹ • c ∈ Kset := by
    rw [memK]; refine ⟨?_, fun x hx => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rw [hsc, ← evP P hP]; exact mul_nonneg (inv_nonneg.mpr hn.le) (hpos x hx)
  have h1 : F c0 ≤ F (‖c‖⁻¹ • c) := hc0min hmem
  have h2 : G (‖c‖⁻¹ • c) ≤ G c1 := hc1max hmem
  simp only [hF, hG, hsc] at h1 h2
  rw [← Finset.mul_sum] at h1
  rw [evP P hP s]
  rw [Finset.sum_congr rfl (fun i _ => evP P hP (r i))]
  have hFc' : ‖c‖ * F c0 ≤ ∑ i, ev c (r i) := by
    have := mul_le_mul_of_nonneg_left h1 hn.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this
  have hGc' : ev c s ≤ ‖c‖ * (|G c1| + 1) := by
    have := mul_le_mul_of_nonneg_left h2 hn.le
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this
    have : G c1 ≤ |G c1| + 1 := by have := le_abs_self (G c1); linarith
    nlinarith
  calc ev c s ≤ ‖c‖ * (|G c1| + 1) := hGc'
    _ = (|G c1| + 1) / F c0 * (‖c‖ * F c0) := by field_simp
    _ ≤ (|G c1| + 1) / F c0 * ∑ i, ev c (r i) :=
        mul_le_mul_of_nonneg_left hFc' (div_pos (by positivity) hf0).le

end SP

end part2

section part3

/-! Matrices: spectral form of the functional calculus and of resolvents. -/

open Matrix Finset
open scoped ComplexOrder

namespace SP

variable {N : ℕ}

/-- Rational functions in resolvent form: `α + β x + Σ_k γ_k/(τ_k + x)`. -/
noncomputable def rf {ι : Type*} [Fintype ι] (α β : ℝ) (τ γ : ι → ℝ) (x : ℝ) : ℝ :=
  α + β * x + ∑ k, γ k / (τ k + x)

lemma U_mul_star (U : unitary (Matrix (Fin N) (Fin N) ℂ)) :
    (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
  Unitary.coe_mul_star_self U

lemma star_mul_U (U : unitary (Matrix (Fin N) (Fin N) ℂ)) :
    star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
  Unitary.coe_star_mul_self U

lemma spec {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      diagonal (fun j => ((hX.eigenvalues j : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) := by
  conv_lhs => rw [hX.spectral_theorem]
  rfl

lemma cfc_spec {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    cfc f X = (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      diagonal (fun j => ((f (hX.eigenvalues j) : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) := by
  rw [hX.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma conj_diag_mul (U : unitary (Matrix (Fin N) (Fin N) ℂ)) (d e : Fin N → ℂ) :
    ((U : Matrix (Fin N) (Fin N) ℂ) * diagonal d * star (U : Matrix (Fin N) (Fin N) ℂ)) *
    ((U : Matrix (Fin N) (Fin N) ℂ) * diagonal e * star (U : Matrix (Fin N) (Fin N) ℂ)) =
    (U : Matrix (Fin N) (Fin N) ℂ) * diagonal (d * e) * star (U : Matrix (Fin N) (Fin N) ℂ) := by
  have h := star_mul_U U
  calc _ = (U : Matrix (Fin N) (Fin N) ℂ) * diagonal d * (star (U : Matrix (Fin N) (Fin N) ℂ) *
        (U : Matrix (Fin N) (Fin N) ℂ)) * diagonal e * star (U : Matrix (Fin N) (Fin N) ℂ) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc (U : Matrix (Fin N) (Fin N) ℂ),
          diagonal_mul_diagonal]; rfl

lemma conj_one (U : unitary (Matrix (Fin N) (Fin N) ℂ)) :
    (U : Matrix (Fin N) (Fin N) ℂ) * diagonal (fun _ => (1 : ℂ)) *
      star (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  rw [diagonal_one, Matrix.mul_one, U_mul_star]

local notation "MM" N => Matrix (Fin N) (Fin N) ℂ

/-- conjugation of a diagonal matrix -/
noncomputable def cj (U : unitary (Matrix (Fin N) (Fin N) ℂ)) (d : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (U : Matrix (Fin N) (Fin N) ℂ) * diagonal d * star (U : Matrix (Fin N) (Fin N) ℂ)

lemma cj_add (U : unitary (Matrix (Fin N) (Fin N) ℂ)) (d e : Fin N → ℂ) :
    cj U d + cj U e = cj U (d + e) := by
  simp only [cj]; rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]; rfl

lemma cj_smul (U : unitary (Matrix (Fin N) (Fin N) ℂ)) (c : ℂ) (d : Fin N → ℂ) :
    c • cj U d = cj U (c • d) := by
  simp only [cj]; rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma cj_sum {ι : Type*} [Fintype ι] (U : unitary (Matrix (Fin N) (Fin N) ℂ))
    (d : ι → Fin N → ℂ) : ∑ k, cj U (d k) = cj U (∑ k, d k) := by
  classical
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp [cj]
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, ih, cj_add]

lemma cj_one (U : unitary (Matrix (Fin N) (Fin N) ℂ)) : cj U 1 = 1 := by
  simp only [cj]; rw [show (diagonal (1 : Fin N → ℂ)) = 1 from diagonal_one, Matrix.mul_one,
    U_mul_star]

lemma cj_mul (U : unitary (Matrix (Fin N) (Fin N) ℂ)) (d e : Fin N → ℂ) :
    cj U d * cj U e = cj U (d * e) := conj_diag_mul U d e

lemma resolvent_gen (U : unitary (Matrix (Fin N) (Fin N) ℂ)) (μ : Fin N → ℝ) (τ : ℝ)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : X = cj U (fun j => (μ j : ℂ)))
    (hpos : ∀ j, τ + μ j ≠ 0) :
    ((τ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + X)⁻¹ = cj U (fun j => (((τ + μ j)⁻¹ : ℝ) : ℂ)) := by
  apply Matrix.inv_eq_right_inv
  rw [hX, ← cj_one U, cj_smul, cj_add, cj_mul]
  congr 1; ext j
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_add, ← Complex.ofReal_mul, mul_inv_cancel₀ (hpos j), Complex.ofReal_one]

/-- The resolvent in the eigenbasis. -/
lemma resolvent {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosDef) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((τ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + X)⁻¹ =
      cj hX.1.eigenvectorUnitary (fun j => (((τ + hX.1.eigenvalues j)⁻¹ : ℝ) : ℂ)) :=
  resolvent_gen _ _ τ X (spec hX.1) (fun j => by have := hX.eigenvalues_pos j; linarith)

lemma cfc_rf_gen {ι : Type*} [Fintype ι] (U : unitary (Matrix (Fin N) (Fin N) ℂ))
    (μ : Fin N → ℝ) (X : Matrix (Fin N) (Fin N) ℂ) (hX : X = cj U (fun j => (μ j : ℂ)))
    (α β : ℝ) (τ γ : ι → ℝ) (hpos : ∀ k j, τ k + μ j ≠ 0) :
    cj U (fun j => ((rf α β τ γ (μ j) : ℝ) : ℂ)) = (α : ℂ) • 1 + (β : ℂ) • X +
      ∑ k, (γ k : ℂ) • ((τ k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + X)⁻¹ := by
  simp_rw [resolvent_gen U μ _ X hX (hpos _)]
  rw [hX, ← cj_one U]
  simp_rw [cj_smul, cj_sum, cj_add]
  congr 1; ext j
  simp [rf, div_eq_mul_inv, Finset.sum_apply]

/-- The functional calculus of a rational function in resolvent form. -/
lemma cfc_rf {ι : Type*} [Fintype ι] {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosDef)
    (α β : ℝ) (τ γ : ι → ℝ) (hτ : ∀ k, 0 ≤ τ k) :
    cfc (rf α β τ γ) X = (α : ℂ) • 1 + (β : ℂ) • X +
      ∑ k, (γ k : ℂ) • ((τ k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + X)⁻¹ := by
  rw [cfc_spec hX.1]
  exact cfc_rf_gen _ _ X (spec hX.1) α β τ γ
    (fun k j => by have := hX.eigenvalues_pos j; have := hτ k; linarith)

/-- Quadratic form of `Wᴴ E W` with `E` real diagonal. -/
lemma qf_conj {M : ℕ} (W : Matrix (Fin M) (Fin N) ℂ) (E : Fin M → ℝ) (v : Fin N → ℂ) :
    star v ⬝ᵥ ((Wᴴ * diagonal (fun r => (E r : ℂ)) * W) *ᵥ v) =
      ∑ r, (E r : ℂ) * (star ((W *ᵥ v) r) * (W *ᵥ v) r) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← star_mulVec]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  ring

end SP

end part3

section part4

/-! Derivative of a resolvent quadratic form along a segment. -/

open Matrix Finset Filter Topology
open scoped ComplexOrder

namespace SP

variable {N : ℕ}

lemma inv_sub_inv (P Q : Matrix (Fin N) (Fin N) ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    P⁻¹ - Q⁻¹ = P⁻¹ * (Q - P) * Q⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hP, Matrix.one_mul,
    Matrix.mul_assoc, mul_nonsing_inv _ hQ, Matrix.mul_one]

lemma contAt_inv (T : ℝ → Matrix (Fin N) (Fin N) ℂ) (hT : Continuous T) (s : ℝ)
    (hs : IsUnit (T s).det) : ContinuousAt (fun s => (T s)⁻¹) s := by
  refine (continuousAt_matrix_inv (T s) ?_).comp hT.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hs.ne_zero

/-- derivative of `s ↦ re (v* (T0 + s H)⁻¹ v)` -/
lemma hasDerivAt_qf_inv (T0 H : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) (s : ℝ)
    (hU : ∀ᶠ s' : ℝ in 𝓝 s, IsUnit (T0 + (s' : ℂ) • H).det) :
    HasDerivAt (fun s : ℝ => (star v ⬝ᵥ ((T0 + (s : ℂ) • H)⁻¹ *ᵥ v)).re)
      (-(star v ⬝ᵥ (((T0 + (s : ℂ) • H)⁻¹ * H * (T0 + (s : ℂ) • H)⁻¹) *ᵥ v)).re) s := by
  set T : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => T0 + (s : ℂ) • H with hTdef
  have hTc : Continuous T := by
    simp only [hTdef]; fun_prop
  have hs : IsUnit (T s).det := hU.self_of_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  set G : ℝ → ℝ := fun s' => -(star v ⬝ᵥ (((T s')⁻¹ * H * (T s)⁻¹) *ᵥ v)).re with hG
  have hGc : ContinuousAt G s := by
    have h1 := contAt_inv T hTc s hs
    simp only [hG]
    have : ContinuousAt (fun s' => ((T s')⁻¹ * H * (T s)⁻¹)) s :=
      (h1.mul continuousAt_const).mul continuousAt_const
    have h2 : ContinuousAt (fun s' => star v ⬝ᵥ (((T s')⁻¹ * H * (T s)⁻¹) *ᵥ v)) s := by
      have hc : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => star v ⬝ᵥ (M *ᵥ v)) := by
        simp only [dotProduct, mulVec]; fun_prop
      exact hc.continuousAt.comp this
    exact (Complex.continuous_re.continuousAt.comp h2).neg
  have hlim : Tendsto G (𝓝[≠] s) (𝓝 (G s)) := hGc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hU' : ∀ᶠ s' in 𝓝[≠] s, IsUnit (T s').det := nhdsWithin_le_nhds hU
  filter_upwards [hU', self_mem_nhdsWithin] with s' hs' hne
  have hne' : s' - s ≠ 0 := sub_ne_zero.mpr hne
  simp only [slope, vsub_eq_sub, smul_eq_mul, hG]
  have key : (T s')⁻¹ - (T s)⁻¹ = -(((s' - s : ℝ) : ℂ) • ((T s')⁻¹ * H * (T s)⁻¹)) := by
    rw [inv_sub_inv _ _ hs' hs]
    have : T s - T s' = -(((s' - s : ℝ) : ℂ) • H) := by
      simp only [hTdef]; push_cast; rw [sub_smul]; abel
    rw [this, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  have e : (star v ⬝ᵥ ((T s')⁻¹ *ᵥ v)).re - (star v ⬝ᵥ ((T s)⁻¹ *ᵥ v)).re =
      -((s' - s) * (star v ⬝ᵥ (((T s')⁻¹ * H * (T s)⁻¹) *ᵥ v)).re) := by
    rw [← Complex.sub_re, ← dotProduct_sub, ← Matrix.sub_mulVec, key, Matrix.neg_mulVec,
      dotProduct_neg, Matrix.smul_mulVec, dotProduct_smul, Complex.neg_re, smul_eq_mul,
      Complex.re_ofReal_mul]
  change _ = (s' - s)⁻¹ * ((star v ⬝ᵥ ((T s')⁻¹ *ᵥ v)).re - (star v ⬝ᵥ ((T s)⁻¹ *ᵥ v)).re)
  rw [e]; field_simp

end SP

end part4

section part5

/-! Monotonicity of rational functions in resolvent form, from a scalar positivity condition. -/

open Matrix Finset Filter Topology
open scoped ComplexOrder

namespace SP

variable {N : ℕ}

/-- The scalar condition: the derivative quadratic form is nonnegative in an eigenbasis. -/
def PForm {ι : Type*} [Fintype ι] (N : ℕ) (β : ℝ) (τ γ : ι → ℝ) : Prop :=
  ∀ μ : Fin N → ℝ, (∀ j, 0 < μ j) → ∀ z : Fin N → ℂ,
    0 ≤ β * Complex.normSq (∑ j, z j) -
      ∑ k, γ k * Complex.normSq (∑ j, z j * (((τ k + μ j)⁻¹ : ℝ) : ℂ))

lemma cj_conjTranspose (U : unitary (Matrix (Fin N) (Fin N) ℂ)) (d : Fin N → ℝ) :
    (cj U (fun j => (d j : ℂ)))ᴴ = cj U (fun j => (d j : ℂ)) := by
  simp only [cj, conjTranspose_mul, diagonal_conjTranspose]
  rw [← star_eq_conjTranspose (U : Matrix (Fin N) (Fin N) ℂ), ← star_eq_conjTranspose (star _),
    star_star, Matrix.mul_assoc]
  congr 3

lemma re_sum_normSq {M : ℕ} (E : Fin M → ℝ) (a : Fin M → ℂ) :
    (∑ r, (E r : ℂ) * (star (a r) * a r)).re = ∑ r, E r * Complex.normSq (a r) := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [show star (a r) * a r = (Complex.normSq (a r) : ℂ) by
    rw [Complex.normSq_eq_conj_mul_self]; rfl]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- The derivative is nonnegative. -/
lemma deriv_nonneg {ι : Type*} [Fintype ι] (β : ℝ) (τ γ : ι → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    (hP : PForm N β τ γ) {X H : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosDef) (hH : H.PosSemidef)
    (v : Fin N → ℂ) :
    0 ≤ β * (star v ⬝ᵥ (H *ᵥ v)).re - ∑ k, γ k *
      (star v ⬝ᵥ ((((τ k : ℂ) • 1 + X)⁻¹ * H * ((τ k : ℂ) • 1 + X)⁻¹) *ᵥ v)).re := by
  set U := hX.1.eigenvectorUnitary
  set μ := hX.1.eigenvalues
  set V := hH.1.eigenvectorUnitary
  set η := hH.1.eigenvalues
  have hη : ∀ r, 0 ≤ η r := hH.eigenvalues_nonneg
  have hμ : ∀ j, 0 < μ j := hX.eigenvalues_pos
  have hHeq : H = (star (V : Matrix (Fin N) (Fin N) ℂ))ᴴ * diagonal (fun r => (η r : ℂ)) *
      star (V : Matrix (Fin N) (Fin N) ℂ) := by
    conv_lhs => rw [spec hH.1]
    rw [← star_eq_conjTranspose, star_star]
  set Z : Matrix (Fin N) (Fin N) ℂ := star (V : Matrix (Fin N) (Fin N) ℂ) * U
  set w : Fin N → ℂ := star (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v
  set z : Fin N → Fin N → ℂ := fun r j => Z r j * w j
  have hv : v = (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ w := by
    simp only [w, Matrix.mulVec_mulVec, U_mul_star, Matrix.one_mulVec]
  -- the `H` term
  have h1 : (star v ⬝ᵥ (H *ᵥ v)).re = ∑ r, η r * Complex.normSq (∑ j, z r j) := by
    rw [hHeq, qf_conj, re_sum_normSq]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    congr 2
    conv_lhs => rw [hv, Matrix.mulVec_mulVec]
    simp only [mulVec, dotProduct, z, Z]
  -- the resolvent terms
  have h2 : ∀ k, (star v ⬝ᵥ ((((τ k : ℂ) • 1 + X)⁻¹ * H * ((τ k : ℂ) • 1 + X)⁻¹) *ᵥ v)).re =
      ∑ r, η r * Complex.normSq (∑ j, z r j * (((τ k + μ j)⁻¹ : ℝ) : ℂ)) := by
    intro k
    rw [resolvent hX (hτ k)]
    set D := cj U (fun j => (((τ k + μ j)⁻¹ : ℝ) : ℂ))
    have hD : Dᴴ = D := cj_conjTranspose U (fun j => (τ k + μ j)⁻¹)
    have e : D * H * D = (star (V : Matrix (Fin N) (Fin N) ℂ) * D)ᴴ *
        diagonal (fun r => (η r : ℂ)) * (star (V : Matrix (Fin N) (Fin N) ℂ) * D) := by
      rw [conjTranspose_mul, hD, hHeq]
      simp only [Matrix.mul_assoc]
    rw [e, qf_conj, re_sum_normSq]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    congr 2
    simp only [D, cj]
    rw [hv]
    simp only [Matrix.mulVec_mulVec]
    rw [show star (V : Matrix (Fin N) (Fin N) ℂ) * ((U : Matrix (Fin N) (Fin N) ℂ) *
        diagonal (fun j => (((τ k + μ j)⁻¹ : ℝ) : ℂ)) * star (U : Matrix (Fin N) (Fin N) ℂ)) *
        (U : Matrix (Fin N) (Fin N) ℂ) = Z * diagonal (fun j => (((τ k + μ j)⁻¹ : ℝ) : ℂ)) by
      simp only [Z, Matrix.mul_assoc, star_mul_U, Matrix.mul_one]]
    simp only [mulVec, dotProduct, z, Matrix.mul_diagonal]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [h1]; simp_rw [h2, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg (fun r _ => ?_)
  have := hP μ hμ (z r)
  have e : β * (η r * Complex.normSq (∑ j, z r j)) -
      ∑ k, γ k * (η r * Complex.normSq (∑ j, z r j * (((τ k + μ j)⁻¹ : ℝ) : ℂ))) =
      η r * (β * Complex.normSq (∑ j, z r j) -
      ∑ k, γ k * Complex.normSq (∑ j, z r j * (((τ k + μ j)⁻¹ : ℝ) : ℂ))) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [e]
  exact mul_nonneg (hη r) this

end SP

end part5

section part6

/-! The monotonicity theorem: `PForm` implies matrix monotonicity of order `N`. -/

open Matrix Finset Filter Topology Set
open scoped ComplexOrder

namespace SP

variable {N : ℕ}

lemma sum_mulVec' {ι : Type*} [Fintype ι] (M : ι → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    (∑ k, M k) *ᵥ v = ∑ k, (M k *ᵥ v) := by
  ext i
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  rw [Finset.sum_comm]

lemma qf_rf {ι : Type*} [Fintype ι] (α β : ℝ) (τ γ : ι → ℝ) (X : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin N → ℂ) :
    (star v ⬝ᵥ (((α : ℂ) • 1 + (β : ℂ) • X +
      ∑ k, (γ k : ℂ) • ((τ k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + X)⁻¹) *ᵥ v)).re =
    α * (star v ⬝ᵥ v).re + (β * (star v ⬝ᵥ (X *ᵥ v)).re +
      ∑ k, γ k * (star v ⬝ᵥ (((τ k : ℂ) • 1 + X)⁻¹ *ᵥ v)).re) := by
  rw [Matrix.add_mulVec, Matrix.add_mulVec, sum_mulVec', dotProduct_add, dotProduct_add,
    dotProduct_sum]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]
  ring

theorem mono {ι : Type*} [Fintype ι] (α β : ℝ) (τ γ : ι → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    (hP : PForm N β τ γ) {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef)
    (hAB : (B - A).PosSemidef) :
    (cfc (rf α β τ γ) B - cfc (rf α β τ γ) A).PosSemidef := by
  set H := B - A with hHdef
  set X : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => A + (s : ℂ) • H with hXdef
  have hXpd : ∀ s ∈ Icc (0 : ℝ) 1, (X s).PosDef := fun s hs =>
    hA.add_posSemidef (hAB.smul (by exact_mod_cast hs.1))
  have hTpd : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ((τ k : ℂ) • 1 + X s).PosDef := fun k s hs => by
    rw [add_comm]
    exact (hXpd s hs).add_posSemidef (PosSemidef.one.smul (by exact_mod_cast hτ k))
  have hTu : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit ((τ k : ℂ) • 1 + X s).det := fun k s hs =>
    (isUnit_iff_isUnit_det _).mp (hTpd k s hs).isUnit
  have hX1 : X 1 = B := by simp [hXdef, hHdef]
  have hX0 : X 0 = A := by simp [hXdef]
  have hT : ∀ k s, (τ k : ℂ) • 1 + X s = ((τ k : ℂ) • 1 + A) + (s : ℂ) • H := fun k s => by
    simp only [hXdef, add_assoc]
  have herm : (cfc (rf α β τ γ) B - cfc (rf α β τ γ) A).IsHermitian := by
    rw [isHermitian_iff_isSelfAdjoint]
    have h1 : IsSelfAdjoint (cfc (rf α β τ γ) B) := cfc_predicate (rf α β τ γ) B
    have h2 : IsSelfAdjoint (cfc (rf α β τ γ) A) := cfc_predicate (rf α β τ γ) A
    exact h1.sub h2
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨herm, fun v => ?_⟩
  set ψ : ℝ → ℝ := fun s => β * (star v ⬝ᵥ (X s *ᵥ v)).re +
    ∑ k, γ k * (star v ⬝ᵥ (((τ k : ℂ) • 1 + X s)⁻¹ *ᵥ v)).re with hψ
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, (star v ⬝ᵥ (cfc (rf α β τ γ) (X s) *ᵥ v)).re =
      α * (star v ⬝ᵥ v).re + ψ s := fun s hs => by
    rw [cfc_rf (hXpd s hs) α β τ γ hτ, qf_rf]
  -- derivative
  set ψ' : ℝ → ℝ := fun s => β * (star v ⬝ᵥ (H *ᵥ v)).re - ∑ k, γ k *
      (star v ⬝ᵥ ((((τ k : ℂ) • 1 + X s)⁻¹ * H * ((τ k : ℂ) • 1 + X s)⁻¹) *ᵥ v)).re with hψ'
  have hlin : ∀ s, (star v ⬝ᵥ (X s *ᵥ v)).re =
      (star v ⬝ᵥ (A *ᵥ v)).re + s * (star v ⬝ᵥ (H *ᵥ v)).re := fun s => by
    simp only [hXdef, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  have hder : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s := by
    intro s hs
    have hev : ∀ k, ∀ᶠ s' : ℝ in 𝓝 s, IsUnit (((τ k : ℂ) • 1 + A) + (s' : ℂ) • H).det :=
      fun k => by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
        rw [← hT]; exact hTu k s' (Ioo_subset_Icc_self hs')
    have h1 : HasDerivAt (fun s : ℝ => β * (star v ⬝ᵥ (X s *ᵥ v)).re)
        (β * (star v ⬝ᵥ (H *ᵥ v)).re) s := by
      simp_rw [hlin]
      have := ((hasDerivAt_id s).mul_const ((star v ⬝ᵥ (H *ᵥ v)).re)).const_add
        ((star v ⬝ᵥ (A *ᵥ v)).re)
      simpa using this.const_mul β
    have h2 : ∀ k ∈ (univ : Finset ι), HasDerivAt
        (fun s : ℝ => γ k * (star v ⬝ᵥ (((τ k : ℂ) • 1 + X s)⁻¹ *ᵥ v)).re)
        (γ k * -(star v ⬝ᵥ ((((τ k : ℂ) • 1 + X s)⁻¹ * H * ((τ k : ℂ) • 1 + X s)⁻¹) *ᵥ v)).re)
        s := by
      intro k _
      simp_rw [hT k]
      exact (hasDerivAt_qf_inv _ H v s (hev k)).const_mul (γ k)
    have h3 := h1.add (HasDerivAt.sum h2)
    convert h3 using 1
    · funext s'; simp [hψ]
    · simp only [hψ', mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hcont : ContinuousOn ψ (Icc 0 1) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : Continuous (fun s : ℝ => β * (star v ⬝ᵥ (X s *ᵥ v)).re) := by
      simp_rw [hlin]; fun_prop
    have hc : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => (star v ⬝ᵥ (M *ᵥ v)).re) := by
      simp only [dotProduct, mulVec]; fun_prop
    refine h1.continuousAt.add (tendsto_finsetSum _ (fun k _ => ?_))
    refine continuousAt_const.mul (hc.continuousAt.comp ?_)
    simp_rw [hT k]
    exact contAt_inv (fun s : ℝ => ((τ k : ℂ) • 1 + A) + (s : ℂ) • H) (by fun_prop) s
      (by rw [← hT]; exact hTu k s hs)
  have hmono : MonotoneOn ψ (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont ?_ ?_
    · rw [interior_Icc]; exact fun s hs => (hder s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hder s hs).deriv]
      exact deriv_nonneg β τ γ hτ hP (hXpd s (Ioo_subset_Icc_self hs)) hAB v
  have h01 : ψ 0 ≤ ψ 1 := hmono (by simp) (by simp) zero_le_one
  have hre : 0 ≤ (star v ⬝ᵥ ((cfc (rf α β τ γ) B - cfc (rf α β τ γ) A) *ᵥ v)).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, ← hX1, ← hX0,
      hf 1 (by simp), hf 0 (by simp)]
    linarith
  rw [Complex.nonneg_iff]
  refine ⟨hre, ?_⟩
  have := herm.im_star_dotProduct_mulVec_self v
  simpa using this.symm

end SP

end part6

section part7

/-! A rank-one perturbation of a diagonal matrix: exact quadratic form. -/

open Matrix Finset
open scoped ComplexOrder

namespace SP

variable {N : ℕ}

/-- all-ones matrix -/
def J (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun _ _ => 1

lemma J_qf (v : Fin N → ℂ) : star v ⬝ᵥ (J N *ᵥ v) = star (∑ j, v j) * ∑ j, v j := by
  simp only [J, dotProduct, mulVec, of_apply, one_mul, Pi.star_apply, star_sum]
  rw [Finset.sum_mul]

lemma J_psd : (J N).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
  · ext i j; simp [J]
  · rw [J_qf]
    exact star_mul_self_nonneg _

lemma diag_posDef (μ : Fin N → ℝ) (hμ : ∀ j, 0 < μ j) :
    (diagonal (fun j => (μ j : ℂ))).PosDef := by
  rw [posDef_diagonal_iff]; intro j; exact_mod_cast hμ j

lemma resolvent_diag_qf (μ : Fin N → ℝ) (τ : ℝ) (hpos : ∀ j, 0 < τ + μ j) (v : Fin N → ℝ) :
    star (fun j => (v j : ℂ)) ⬝ᵥ
      (((τ : ℂ) • 1 + diagonal (fun j => (μ j : ℂ)))⁻¹ *ᵥ (fun j => (v j : ℂ))) =
      ((∑ j, v j ^ 2 / (τ + μ j) : ℝ) : ℂ) := by
  have hinv : ((τ : ℂ) • 1 + diagonal (fun j => (μ j : ℂ)))⁻¹ =
      diagonal (fun j => (((τ + μ j)⁻¹ : ℝ) : ℂ)) := by
    apply inv_eq_right_inv
    rw [← diagonal_one, ← diagonal_smul, diagonal_add, diagonal_mul_diagonal]
    congr 1; ext j
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    push_cast
    have : (τ : ℂ) + μ j ≠ 0 := by exact_mod_cast (hpos j).ne'
    field_simp
  rw [hinv]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma resolvent_pert_qf (μ : Fin N → ℝ) (τ : ℝ) (hpos : ∀ j, 0 < τ + μ j) (v : Fin N → ℝ) :
    star (fun j => (v j : ℂ)) ⬝ᵥ
      (((τ : ℂ) • 1 + (diagonal (fun j => (μ j : ℂ)) + J N))⁻¹ *ᵥ (fun j => (v j : ℂ))) =
      ((∑ j, v j ^ 2 / (τ + μ j) - (∑ j, v j / (τ + μ j)) ^ 2 / (1 + ∑ j, 1 / (τ + μ j)) : ℝ)
        : ℂ) := by
  set π := ∑ j, v j / (τ + μ j)
  set σ := ∑ j, 1 / (τ + μ j)
  have hσ : 0 ≤ σ := Finset.sum_nonneg (fun j _ => by have := hpos j; positivity)
  set S := π / (1 + σ)
  set q : Fin N → ℂ := fun j => (((v j - S) / (τ + μ j) : ℝ) : ℂ)
  set T := (τ : ℂ) • 1 + (diagonal (fun j => (μ j : ℂ)) + J N)
  have hTeq : T = diagonal (fun j => ((τ + μ j : ℝ) : ℂ)) + J N := by
    simp only [T, ← add_assoc]
    congr 1
    rw [← diagonal_one, ← diagonal_smul, diagonal_add]
    congr 1; ext j; simp
  have hTpd : T.PosDef := by
    rw [hTeq]; exact (diag_posDef (fun j => τ + μ j) hpos).add_posSemidef J_psd
  have h1σ : (1 + σ) ≠ 0 := by linarith
  have hTq : T *ᵥ q = fun j => (v j : ℂ) := by
    rw [hTeq, Matrix.add_mulVec]
    ext i
    simp only [Pi.add_apply, mulVec_diagonal]
    simp only [J, mulVec, dotProduct, of_apply, one_mul, q]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have hi := (hpos i).ne'
    have e1 : ∑ j, (v j - S) / (τ + μ j) = π - S * σ := by
      simp only [π, σ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have := (hpos j).ne'
      field_simp
    rw [e1]
    have : S * (1 + σ) = π := by simp only [S]; field_simp
    field_simp
    linarith
  have hTv : T⁻¹ *ᵥ (fun j => (v j : ℂ)) = q := by
    rw [← hTq, Matrix.mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hTpd.isUnit), Matrix.one_mulVec]
  rw [hTv]
  simp only [dotProduct, q, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  push_cast
  have e2 : ∑ j, (v j : ℂ) * (((v j : ℂ) - S) / ((τ : ℂ) + μ j)) =
      ∑ j, (v j : ℂ) ^ 2 / ((τ : ℂ) + μ j) - S * π := by
    simp only [π]; push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : (τ : ℂ) + μ j ≠ 0 := by exact_mod_cast (hpos j).ne'
    field_simp
  rw [e2]
  simp only [S]
  push_cast
  have : (1 : ℂ) + σ ≠ 0 := by exact_mod_cast h1σ
  field_simp

theorem not_mono {ι : Type*} [Fintype ι] (α β : ℝ) (τ γ : ι → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    (μ : Fin N → ℝ) (hμ : ∀ j, 0 < μ j) (v : Fin N → ℝ)
    (hneg : β * (∑ j, v j) ^ 2 - ∑ k, γ k * ((∑ j, v j / (τ k + μ j)) ^ 2 /
      (1 + ∑ j, 1 / (τ k + μ j))) < 0) :
    (diagonal (fun j => (μ j : ℂ))).PosDef ∧
    ((diagonal (fun j => (μ j : ℂ)) + J N) - diagonal (fun j => (μ j : ℂ))).PosSemidef ∧
    ¬ (cfc (rf α β τ γ) (diagonal (fun j => (μ j : ℂ)) + J N) -
      cfc (rf α β τ γ) (diagonal (fun j => (μ j : ℂ)))).PosSemidef := by
  set A := diagonal (fun j => (μ j : ℂ)) with hAd
  have hA : A.PosDef := diag_posDef μ hμ
  have hB : (A + J N).PosDef := hA.add_posSemidef J_psd
  refine ⟨hA, by rw [add_sub_cancel_left]; exact J_psd, fun hPSD => ?_⟩
  have h := (posSemidef_iff_dotProduct_mulVec.mp hPSD).2 (fun j => (v j : ℂ))
  have hre := (Complex.nonneg_iff.mp h).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, cfc_rf hB α β τ γ hτ,
    cfc_rf hA α β τ γ hτ, qf_rf, qf_rf] at hre
  have hpos : ∀ k j, 0 < τ k + μ j := fun k j => by have := hτ k; have := hμ j; linarith
  simp only [hAd] at hre
  simp_rw [resolvent_pert_qf μ _ (hpos _) v, resolvent_diag_qf μ _ (hpos _) v,
    Complex.ofReal_re] at hre
  have hJ : (star (fun j => (v j : ℂ)) ⬝ᵥ ((A + J N) *ᵥ fun j => (v j : ℂ))).re -
      (star (fun j => (v j : ℂ)) ⬝ᵥ (A *ᵥ fun j => (v j : ℂ))).re = (∑ j, v j) ^ 2 := by
    rw [← Complex.sub_re, ← dotProduct_sub, ← Matrix.sub_mulVec, add_sub_cancel_left, J_qf]
    simp only [← Complex.ofReal_sum, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have : β * (∑ j, v j) ^ 2 - ∑ k, γ k * ((∑ j, v j / (τ k + μ j)) ^ 2 /
      (1 + ∑ j, 1 / (τ k + μ j))) = (α * (star (fun j => (v j : ℂ)) ⬝ᵥ fun j => (v j : ℂ)).re +
      (β * (star (fun j => (v j : ℂ)) ⬝ᵥ ((A + J N) *ᵥ fun j => (v j : ℂ))).re +
      ∑ k, γ k * (∑ j, v j ^ 2 / (τ k + μ j) - (∑ j, v j / (τ k + μ j)) ^ 2 /
        (1 + ∑ j, 1 / (τ k + μ j))))) -
      (α * (star (fun j => (v j : ℂ)) ⬝ᵥ fun j => (v j : ℂ)).re +
      (β * (star (fun j => (v j : ℂ)) ⬝ᵥ (A *ᵥ fun j => (v j : ℂ))).re +
      ∑ k, γ k * ∑ j, v j ^ 2 / (τ k + μ j))) := by
    rw [← hJ, mul_sub]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  linarith

end SP

end part7

section part8

/-! Convex hulls of compact sets in `ℝ^m` are compact (via Carathéodory), and an
interpolation (Farkas-type) lemma for the cone generated by a compact curve. -/

open Finset Set

namespace SP

lemma isCompact_convexHull_pi {m : ℕ} {s : Set (Fin m → ℝ)} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
  · simp
  set d := m + 1
  set T : Set ((Fin d → ℝ) × (Fin d → (Fin m → ℝ))) := stdSimplex ℝ (Fin d) ×ˢ Set.pi univ (fun _ => s)
  have hT : IsCompact T := (isCompact_stdSimplex ℝ (Fin d)).prod (isCompact_univ_pi (fun _ => hs))
  set Φ : ((Fin d → ℝ) × (Fin d → (Fin m → ℝ))) → (Fin m → ℝ) := fun p => ∑ i, p.1 i • p.2 i
  have hΦ : Continuous Φ := continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd))
  have heq : convexHull ℝ s = Φ '' T := by
    ext x; constructor
    · intro hx
      obtain ⟨ι, _, z, w, hzs, hai, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ d := by
        have := hai.card_le_finrank_succ
        have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
        simp only [Module.finrank_fin_fun] at h2
        omega
      let e : ι ↪ Fin d := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
      classical
      let w' : Fin d → ℝ := fun i => ∑ a, if e a = i then w a else 0
      let z' : Fin d → (Fin m → ℝ) := fun i => if h : ∃ a, e a = i then z h.choose else z0
      have hz'e : ∀ a, z' (e a) = z a := fun a => by
        have h : ∃ a', e a' = e a := ⟨a, rfl⟩
        simp only [z', dif_pos h]
        rw [e.injective h.choose_spec]
      refine ⟨(w', z'), ⟨⟨fun i => Finset.sum_nonneg (fun a _ => by split_ifs <;> [exact (hw a).le;
        exact le_rfl]), ?_⟩, fun i _ => ?_⟩, ?_⟩
      · simp only [w']; rw [Finset.sum_comm]; simp [hw1]
      · simp only [z']; split_ifs with h
        · exact hzs ⟨_, rfl⟩
        · exact hz0
      · simp only [Φ, w', Finset.sum_smul]
        rw [Finset.sum_comm, ← hx]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_eq_single (e a)]
        · simp [hz'e]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
    · rintro ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w z hw0 hw1 (fun i => hz i (mem_univ _)) rfl
  rw [heq]; exact hT.image hΦ

/-- A cone generated by a compact family of vectors with positive coordinate sums:
dual criterion for membership. -/
theorem cone_mem {m : ℕ} (v : ℝ → (Fin m → ℝ)) (hv : ContinuousOn v (Icc 0 1))
    (hvpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ∑ j, v s j) (y : Fin m → ℝ) (hy : 0 < ∑ j, y j)
    (H : ∀ a : Fin m → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ∑ j, a j * v s j) → 0 ≤ ∑ j, a j * y j) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (s : ι → ℝ), (∀ i, 0 ≤ c i) ∧
      (∀ i, s i ∈ Icc (0 : ℝ) 1) ∧ ∀ j, y j = ∑ i, c i * v (s i) j := by
  set ℓ : (Fin m → ℝ) → ℝ := fun x => ∑ j, x j
  set g : ℝ → (Fin m → ℝ) := fun s => (ℓ (v s))⁻¹ • v s
  set V := g '' Icc 0 1
  have hgc : ContinuousOn g (Icc 0 1) := by
    refine ContinuousOn.smul (M := ℝ) ?_ hv
    refine ContinuousOn.inv₀ ?_ (fun s hs => (hvpos s hs).ne')
    have := continuousOn_finsetSum (univ : Finset (Fin m))
      (fun j _ => (continuous_apply j).comp_continuousOn hv)
    exact this
  have hV : IsCompact V := isCompact_Icc.image_of_continuousOn hgc
  have hC := isCompact_convexHull_pi hV
  set x := (ℓ y)⁻¹ • y
  by_cases hx : x ∈ convexHull ℝ V
  · obtain ⟨ι, _, w, z, hw0, hw1, hz, hxz⟩ := mem_convexHull_iff_exists_fintype.mp hx
    choose s hs hsz using hz
    refine ⟨ι, inferInstance, fun i => ℓ y * w i * (ℓ (v (s i)))⁻¹, s,
      fun i => mul_nonneg (mul_nonneg hy.le (hw0 i)) (inv_nonneg.mpr (hvpos _ (hs i)).le),
      hs, fun j => ?_⟩
    have := congrFun hxz j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x, ← hsz, g] at this
    have hy0 : ℓ y ≠ 0 := hy.ne'
    calc y j = ℓ y * ((ℓ y)⁻¹ * y j) := by field_simp
      _ = _ := by rw [← this, Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  · exfalso
    obtain ⟨f, u, hfx, hfV⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ V)
      hC.isClosed hx
    set a : Fin m → ℝ := fun j => f (Pi.single j 1) with ha
    have hf : ∀ z, f z = ∑ j, a j * z j := fun z => by
      have := LinearMap.pi_apply_eq_sum_univ (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) z
      simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
      rw [this]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [a]; rw [mul_comm]; congr 1
      congr 1; ext i; simp [Pi.single_apply, eq_comm]
    set a' : Fin m → ℝ := fun j => a j - u
    have h1 : ∀ z, ∑ j, a' j * z j = f z - u * ℓ z := fun z => by
      simp only [a', hf, ℓ, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have hadm : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ∑ j, a' j * v s j := by
      intro s hs
      have hgV : g s ∈ convexHull ℝ V := subset_convexHull ℝ V ⟨s, hs, rfl⟩
      have := hfV _ hgV
      have hl : ℓ (g s) = 1 := by
        simp only [g, ℓ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ (hvpos s hs).ne'
      have e : v s = ℓ (v s) • g s := by
        simp only [g]; rw [smul_smul, mul_inv_cancel₀ (show ℓ (v s) ≠ 0 from (hvpos s hs).ne'),
          one_smul]
      rw [e]
      have : ∑ j, a' j * (ℓ (v s) • g s) j = ℓ (v s) * ∑ j, a' j * g s j := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [this, h1, hl]
      exact mul_nonneg (hvpos s hs).le (by linarith)
    have hpair := H a' hadm
    have hlx : ℓ x = 1 := by
      simp only [x, ℓ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hy.ne'
    have e : y = ℓ y • x := by
      simp only [x]; rw [smul_smul, mul_inv_cancel₀ (show ℓ y ≠ 0 from hy.ne'), one_smul]
    have key : ∑ j, a' j * y j = ℓ y * (f x - u) := by
      conv_lhs => rw [e]
      have : ∑ j, a' j * (ℓ y • x) j = ℓ y * ∑ j, a' j * x j := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [this, h1, hlx, mul_one]
    rw [key] at hpair
    have : ℓ y * (f x - u) < 0 := mul_neg_of_pos_of_neg hy (by linarith)
    linarith

end SP

end part8

section part9

/-! Ameur–Kaijser–Silvestrov classes: definitions and general lemmas. -/

open Polynomial Finset Set MeasureTheory
open scoped ComplexOrder

namespace AKS
open SP

/-- The kernel of the representation (1.2) of positive Pick functions,
`(1+t)λ/(1+tλ)`, after the change of variable `t = s/(1-s)`, `s ∈ [0,1]`. -/
noncomputable def K (s x : ℝ) : ℝ := x / ((1 - s) + s * x)

/-- Positive Pick functions on `(0,∞)` (the class `P⁰`): positive functions of the form
`∫_{[0,1]} K(s,·) dμ(s)` for a finite positive measure `μ`. -/
def P0 (h : ℝ → ℝ) : Prop :=
  (∀ x, 0 < x → 0 < h x) ∧ ∃ μ : Measure unitInterval, IsFiniteMeasure μ ∧
    ∀ x, 0 < x → h x = ∫ s, K s x ∂μ

/-- The interpolation class `C_m` (in the form of Corollary 2.4 of the 2007 paper):
positive `f` such that on every `m`-point subset of `(0,∞)` some `P⁰` function equals `f`. -/
def C (m : ℕ) (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 < x → 0 < f x) ∧ ∀ S : Finset ℝ, S.card = m → (∀ x ∈ S, 0 < x) →
    ∃ h, P0 h ∧ ∀ x ∈ S, h x = f x

/-- The class `P⁰_n`: positive functions that are monotone on `n × n` matrices with positive
spectrum (`A` positive definite and `A ≤ B` in the Löwner order). -/
def P0n (n : ℕ) (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 < x → 0 < f x) ∧ ∀ A B : Matrix (Fin n) (Fin n) ℂ, A.PosDef → (B - A).PosSemidef →
    (cfc f B - cfc f A).PosSemidef

lemma den_pos {s x : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hx : 0 < x) : 0 < (1 - s) + s * x := by
  rcases hs with ⟨h0, h1⟩
  have hsx : 0 ≤ s * x := mul_nonneg h0 hx.le
  rcases h1.lt_or_eq with h1 | h1
  · linarith
  · rw [h1]; linarith

lemma K_pos {s x : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hx : 0 < x) : 0 < K s x :=
  div_pos hx (den_pos hs hx)

lemma K_cont (x : ℝ) (hx : 0 < x) : ContinuousOn (fun s => K s x) (Icc 0 1) := by
  refine ContinuousOn.div continuousOn_const
    ((continuousOn_const.sub continuousOn_id).add (continuousOn_id.mul continuousOn_const))
    (fun s hs => (den_pos hs hx).ne')

lemma K_cont_unit (x : ℝ) (hx : 0 < x) : Continuous (fun s : unitInterval => K s x) := by
  have := (K_cont x hx).comp_continuous continuous_subtype_val (fun s => s.2)
  exact this

lemma K_integrable (μ : Measure unitInterval) [IsFiniteMeasure μ] (x : ℝ) (hx : 0 < x) :
    Integrable (fun s : unitInterval => K s x) μ :=
  (K_cont_unit x hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Easy direction: a certificate excludes membership in `C_m`. -/
theorem not_C {m : ℕ} (f : ℝ → ℝ) (lam : Fin m → ℝ) (hinj : Function.Injective lam)
    (hpos : ∀ j, 0 < lam j) (a : Fin m → ℝ)
    (hadm : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ∑ j, a j * K s (lam j))
    (hneg : ∑ j, a j * f (lam j) < 0) : ¬ C m f := by
  rintro ⟨-, hC⟩
  obtain ⟨h, ⟨-, μ, hμ, hrep⟩, hh⟩ := hC (univ.image lam)
    (by rw [card_image_of_injective _ hinj]; simp)
    (by intro x hx; obtain ⟨j, -, rfl⟩ := mem_image.mp hx; exact hpos j)
  have e : ∑ j, a j * f (lam j) = ∫ s, ∑ j, a j * K s (lam j) ∂μ := by
    rw [integral_finsetSum _ (fun j _ => (K_integrable μ _ (hpos j)).const_mul (a j))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, ← hrep _ (hpos j), hh _ (mem_image_of_mem _ (mem_univ j))]
  rw [e] at hneg
  have : 0 ≤ ∫ s, ∑ j, a j * K s (lam j) ∂μ :=
    integral_nonneg (fun s => hadm s ⟨s.2.1, s.2.2⟩)
  linarith

/-- A finite positive combination of kernels is a `P⁰` function. -/
lemma P0_finite {ι : Type} [Fintype ι] (c : ι → ℝ) (s : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (hne : ∃ i, 0 < c i) :
    P0 (fun x => ∑ i, c i * K (s i) x) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨i0, hi0⟩ := hne
    calc 0 < c i0 * K (s i0) x := mul_pos hi0 (K_pos (hs i0) hx)
      _ ≤ ∑ i, c i * K (s i) x := Finset.single_le_sum
          (f := fun i => c i * K (s i) x) (fun i _ => mul_nonneg (hc i) (K_pos (hs i) hx).le)
          (mem_univ i0)
  · set μ : Measure unitInterval :=
      ∑ i, ENNReal.ofReal (c i) • Measure.dirac (⟨s i, hs i⟩ : unitInterval) with hμ
    have hfin' : ∀ i, IsFiniteMeasure (ENNReal.ofReal (c i) • Measure.dirac
        (⟨s i, hs i⟩ : unitInterval)) := fun i => ⟨by
      simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.ofReal_lt_top⟩
    have hfin : IsFiniteMeasure μ := by rw [hμ]; infer_instance
    refine ⟨μ, hfin, fun x hx => ?_⟩
    rw [integral_finsetSum_measure]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc i), smul_eq_mul]
    · intro i _
      haveI := hfin' i
      exact (K_integrable _ x hx)

/-- Hard direction: the dual criterion gives membership in `C_m`. -/
theorem C_of {m : ℕ} (f : ℝ → ℝ) (hf : ∀ x, 0 < x → 0 < f x) (hm : 0 < m)
    (H : ∀ lam : Fin m → ℝ, Function.Injective lam → (∀ j, 0 < lam j) →
      ∀ a : Fin m → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ∑ j, a j * K s (lam j)) →
      0 ≤ ∑ j, a j * f (lam j)) : C m f := by
  refine ⟨hf, fun S hS hSpos => ?_⟩
  set e := S.orderIsoOfFin hS
  set lam : Fin m → ℝ := fun j => (e j : ℝ)
  have hinj : Function.Injective lam := fun i j h => e.injective (Subtype.ext h)
  have hlpos : ∀ j, 0 < lam j := fun j => hSpos _ (e j).2
  obtain ⟨ι, _, c, s, hc, hs, hrep⟩ := cone_mem (fun s j => K s (lam j))
    (continuousOn_pi.mpr (fun j => K_cont _ (hlpos j)))
    (fun s hs => Finset.sum_pos (fun j _ => K_pos hs (hlpos j)) ⟨⟨0, hm⟩, mem_univ _⟩)
    (fun j => f (lam j))
    (Finset.sum_pos (fun j _ => hf _ (hlpos j)) ⟨⟨0, hm⟩, mem_univ _⟩)
    (H lam hinj hlpos)
  have hne : ∃ i, 0 < c i := by
    by_contra hcon
    push Not at hcon
    have := hrep ⟨0, hm⟩
    have h0 : ∑ i, c i * K (s i) (lam ⟨0, hm⟩) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [le_antisymm (hcon i) (hc i), zero_mul])
    have := hf _ (hlpos ⟨0, hm⟩)
    linarith
  refine ⟨_, P0_finite c s hc hs hne, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
  have hx' : x = lam j := by simp [lam, hj]
  rw [hx']; exact (hrep j).symm

/-- `G(u) = Σ_j a_j λ_j/(u+λ_j)`. -/
noncomputable def G {m : ℕ} (lam a : Fin m → ℝ) (u : ℝ) : ℝ := ∑ j, a j * lam j / (u + lam j)

lemma K_eq {s x : ℝ} (hs : 0 < s) (hx : 0 < x) (hs1 : s ≤ 1) :
    K s x = s⁻¹ * (x / ((1 - s) / s + x)) := by
  unfold K
  have : 0 ≤ (1 - s) / s := div_nonneg (by linarith) hs.le
  have h2 : 0 < (1 - s) / s + x := by linarith
  field_simp

lemma adm_of_G {m : ℕ} (lam a : Fin m → ℝ) (hpos : ∀ j, 0 < lam j)
    (hG : ∀ u, 0 ≤ u → 0 ≤ G lam a u) : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ∑ j, a j * K s (lam j) := by
  have hpos' : ∀ s, 0 < s → s ≤ 1 → 0 ≤ ∑ j, a j * K s (lam j) := by
    intro s hs hs1
    have e : ∑ j, a j * K s (lam j) = s⁻¹ * G lam a ((1 - s) / s) := by
      simp only [G, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [K_eq hs (hpos j) hs1]; ring
    rw [e]
    exact mul_nonneg (inv_nonneg.mpr hs.le) (hG _ (div_nonneg (by linarith) hs.le))
  intro s hs
  rcases hs.1.lt_or_eq with h | h
  · exact hpos' s h hs.2
  · subst h
    have hc : ContinuousAt (fun s => ∑ j, a j * K s (lam j)) 0 := by
      refine tendsto_finsetSum _ (fun j _ => ?_)
      refine continuousAt_const.mul ?_
      show ContinuousAt (fun s => lam j / ((1 - s) + s * lam j)) 0
      refine ContinuousAt.div continuousAt_const
        ((continuousAt_const.sub continuousAt_id).add (continuousAt_id.mul continuousAt_const)) ?_
      show (1 - (0 : ℝ)) + 0 * lam j ≠ 0
      norm_num
    refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs'
    exact hpos' s hs'.1 hs'.2.le

lemma K_inv {u x : ℝ} (hu : 0 ≤ u) (hx : 0 < x) : K (1 + u)⁻¹ x = (1 + u) * (x / (u + x)) := by
  unfold K
  have h1 : (0 : ℝ) < 1 + u := by linarith
  have h2 : 0 < u + x := by linarith
  rw [show (1 - (1 + u)⁻¹) + (1 + u)⁻¹ * x = (u + x) / (1 + u) by field_simp; ring]
  field_simp

lemma G_of_adm {m : ℕ} (lam a : Fin m → ℝ) (hpos : ∀ j, 0 < lam j)
    (hadm : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ∑ j, a j * K s (lam j)) : ∀ u, 0 ≤ u → 0 ≤ G lam a u := by
  intro u hu
  have hs : (1 + u)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have := hadm _ hs
  have e : ∑ j, a j * K (1 + u)⁻¹ (lam j) = (1 + u) * G lam a u := by
    simp only [G, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [K_inv hu (hpos j)]; ring
  rw [e] at this
  exact (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 1 + u)).mp this

/-- Pairing with a rational function in resolvent form with all `τ_k > 0`. -/
lemma pair_rf {m : ℕ} {ι : Type*} [Fintype ι] (lam a : Fin m → ℝ) (hpos : ∀ j, 0 < lam j)
    (α β : ℝ) (τ γ : ι → ℝ) (hτ : ∀ k, 0 < τ k) :
    ∑ j, a j * rf α β τ γ (lam j) = (α + ∑ k, γ k / τ k) * G lam a 0 +
      β * ∑ j, a j * lam j - ∑ k, γ k / τ k * G lam a (τ k) := by
  have hj : ∀ j, a j * rf α β τ γ (lam j) = α * (a j * lam j / (0 + lam j)) +
      β * (a j * lam j) + ∑ k, (γ k / τ k * (a j * lam j / (0 + lam j)) -
        γ k / τ k * (a j * lam j / (τ k + lam j))) := by
    intro j
    simp only [rf, mul_add, Finset.mul_sum]
    have hl := (hpos j).ne'
    congr 1
    · rw [zero_add, mul_div_assoc, div_self hl, mul_one]; ring
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      have := hpos j; have := hτ k
      have h2 : τ k + lam j ≠ 0 := by linarith
      rw [zero_add]
      field_simp
      ring
  simp only [hj, Finset.sum_add_distrib, Finset.sum_sub_distrib, G]
  have e1 : ∑ j, ∑ k, γ k / τ k * (a j * lam j / (0 + lam j)) =
      (∑ k, γ k / τ k) * ∑ j, a j * lam j / (0 + lam j) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  have e2 : ∑ j, ∑ k, γ k / τ k * (a j * lam j / (τ k + lam j)) =
      ∑ k, γ k / τ k * ∑ j, a j * lam j / (τ k + lam j) := by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  rw [e1, e2, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end AKS

end part9

section part10

/-! Ameur–Kaijser–Silvestrov: shared tools for the three explicit gaps. -/

open Polynomial Finset Set
open scoped ComplexOrder

namespace AKS
open SP

/-- The product `D(u) = ∏ (u + λ_j)`. -/
noncomputable def D {m : ℕ} (lam : Fin m → ℝ) (u : ℝ) : ℝ := ∏ j, (u + lam j)

lemma D_pos {m : ℕ} (lam : Fin m → ℝ) (hpos : ∀ j, 0 < lam j) {u : ℝ} (hu : 0 ≤ u) :
    0 < D lam u := Finset.prod_pos (fun j _ => by have := hpos j; linarith)

/-- Partial fractions at the negative nodes `-λ_j`. -/
lemma res {m : ℕ} (lam : Fin m → ℝ) (hinj : Function.Injective lam) (hpos : ∀ j, 0 < lam j)
    (P : ℝ[X]) (hP : P.degree < m) {c : ℝ} (hc : 0 ≤ c) :
    ∑ j, P.eval (-lam j) * Lagrange.nodalWeight univ (fun j => -lam j) j / (c + lam j) =
      P.eval c / D lam c := by
  have hx : Function.Injective (fun j => -lam j) := fun i j h => hinj (neg_inj.mp h)
  have h := pf (fun j => -lam j) hx P hP c (fun j => by have := hpos j; intro h; linarith)
  have hD := D_pos lam hpos hc
  simp only [sub_neg_eq_add] at h
  have hD' : (∏ j, (c + lam j)) ≠ 0 := by simpa [D] using hD.ne'
  rw [h, D]
  exact (mul_div_cancel_left₀ _ hD').symm

/-- The certificate built from a polynomial `P`. -/
noncomputable def cert {m : ℕ} (lam : Fin m → ℝ) (P : ℝ[X]) (j : Fin m) : ℝ :=
  P.eval (-lam j) * Lagrange.nodalWeight univ (fun j => -lam j) j / lam j

lemma G_cert {m : ℕ} (lam : Fin m → ℝ) (hinj : Function.Injective lam) (hpos : ∀ j, 0 < lam j)
    (P : ℝ[X]) (hP : P.degree < m) {c : ℝ} (hc : 0 ≤ c) :
    G lam (cert lam P) c = P.eval c / D lam c := by
  rw [← res lam hinj hpos P hP hc, G]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [cert, div_mul_cancel₀ _ (hpos j).ne']

lemma lin_cert {m : ℕ} (lam : Fin m → ℝ) (hinj : Function.Injective lam) (hpos : ∀ j, 0 < lam j)
    (P : ℝ[X]) (hP : P.natDegree + 1 < m) : ∑ j, cert lam P j * lam j = 0 := by
  have hx : Function.Injective (fun j => -lam j) := fun i j h => hinj (neg_inj.mp h)
  rw [← pf_sum_zero (fun j => -lam j) hx P hP]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [cert, div_mul_cancel₀ _ (hpos j).ne']

/-- The polynomial attached to an admissible vector. -/
lemma G_mul_D {m : ℕ} (lam a : Fin m → ℝ) (hpos : ∀ j, 0 < lam j) {u : ℝ} (hu : 0 ≤ u) :
    (qpoly lam (fun j => a j * lam j)).eval u = G lam a u * D lam u := by
  rw [eval_qpoly _ _ u (fun l => by have := hpos l; linarith), G, D]

lemma D_ratio {m : ℕ} (lam : Fin m → ℝ) (hpos : ∀ j, 0 < lam j) {r s R : ℝ} (hr : 0 ≤ r)
    (hrR : r ≤ R) (hs : 0 < s) (hsR : s ≤ R) : D lam r ≤ (R / s) ^ m * D lam s := by
  have e : (R / s) ^ m * D lam s = ∏ j, (R / s * (s + lam j)) := by
    rw [D, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, D]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro j _; have := hpos j; linarith
  intro j _
  have := hpos j
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  nlinarith

/-- The compactness bound, transported to `G`. -/
lemma key_bound {m k : ℕ} (r : Fin k → ℝ) (hr0 : ∀ i, 0 ≤ r i) {R s : ℝ} (hrR : ∀ i, r i ≤ R)
    (hs : 0 < s) (hsR : s ≤ R) (Kc : ℝ) (hK0 : 0 < Kc)
    (hK : ∀ P : ℝ[X], P.natDegree ≤ m - 1 → (∀ x, 0 < x → 0 ≤ P.eval x) →
      P.eval s ≤ Kc * ∑ i, P.eval (r i))
    (lam a : Fin m → ℝ) (hpos : ∀ j, 0 < lam j) (hG : ∀ u, 0 ≤ u → 0 ≤ G lam a u) :
    G lam a s ≤ Kc * (R / s) ^ m * ∑ i, G lam a (r i) := by
  set Q := qpoly lam (fun j => a j * lam j)
  have hQ := hK Q (natDegree_qpoly_le _ _) (fun x hx => by
    rw [G_mul_D lam a hpos hx.le]
    exact mul_nonneg (hG x hx.le) (D_pos lam hpos hx.le).le)
  rw [G_mul_D lam a hpos hs.le] at hQ
  have er : ∑ i, Q.eval (r i) = ∑ i, G lam a (r i) * D lam (r i) :=
    Finset.sum_congr rfl (fun i _ => G_mul_D lam a hpos (hr0 i))
  rw [er] at hQ
  have hDs := D_pos lam hpos hs.le
  have h2 : ∑ i, G lam a (r i) * D lam (r i) ≤ ∑ i, G lam a (r i) * ((R / s) ^ m * D lam s) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (D_ratio lam hpos (hr0 i) (hrR i) hs hsR) (hG _ (hr0 i)))
  rw [← Finset.sum_mul] at h2
  have h3 : G lam a s * D lam s ≤ (Kc * (R / s) ^ m * ∑ i, G lam a (r i)) * D lam s := by
    calc G lam a s * D lam s ≤ Kc * ∑ i, G lam a (r i) * D lam (r i) := hQ
      _ ≤ Kc * ((∑ i, G lam a (r i)) * ((R / s) ^ m * D lam s)) :=
          mul_le_mul_of_nonneg_left h2 hK0.le
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 hDs

/-- `rf` in the form `c₀ + βx + Σ c_k x/(τ_k + x)`. -/
lemma rf_eform {ι : Type*} [Fintype ι] (α β : ℝ) (τ γ : ι → ℝ) (hτ : ∀ k, 0 < τ k) {x : ℝ}
    (hx : 0 < x) : rf α β τ γ x = (α + ∑ k, γ k / τ k) + β * x -
      ∑ k, γ k / τ k * (x / (τ k + x)) := by
  have hk : ∀ k, γ k / (τ k + x) = γ k / τ k - γ k / τ k * (x / (τ k + x)) := by
    intro k
    have := hτ k
    have : τ k + x ≠ 0 := by linarith
    field_simp
    ring
  rw [rf, Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_sub_distrib]
  ring

end AKS

end part10

section part11

/-! Ameur–Kaijser–Silvestrov Conjecture 3.4: the gaps `C_{2n} ⊋ C_{2n+1}` and
`C_{2n+1} ⊋ P⁰_{n+1}`. -/

open Polynomial Finset Set
open scoped ComplexOrder

namespace AKS
open SP

/-- Poles `1/2` (the `none` index) and `1, …, n`. -/
noncomputable def τb (n : ℕ) : Option (Fin n) → ℝ := fun o => o.elim (1 / 2) (fun i => (i : ℝ) + 1)
noncomputable def γb (n : ℕ) (ε : ℝ) : Option (Fin n) → ℝ :=
  fun o => o.elim (ε / 2) (fun i => -((i : ℝ) + 1))

lemma τb_pos (n : ℕ) : ∀ k, 0 < τb n k := by
  intro k; cases k with
  | none => norm_num [τb]
  | some i => simp only [τb, Option.elim]; positivity

lemma sum_b (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) :
    ∑ k, γb n ε k / τb n k * h (τb n k) = ε * h (1 / 2) - ∑ i : Fin n, h ((i : ℝ) + 1) := by
  rw [Fintype.sum_option]
  simp only [γb, τb, Option.elim]
  have : ∀ i : Fin n, -((i : ℝ) + 1) / ((i : ℝ) + 1) * h ((i : ℝ) + 1) = - h ((i : ℝ) + 1) := by
    intro i
    rw [neg_div, div_self (by positivity)]; ring
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_neg_distrib]
  ring

lemma sum_b0 (n : ℕ) (ε : ℝ) : ∑ k, γb n ε k / τb n k = ε - n := by
  have := sum_b n ε (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [this]

lemma pair_b {m : ℕ} (n : ℕ) (ε c : ℝ) (lam a : Fin m → ℝ) (hpos : ∀ j, 0 < lam j) :
    ∑ j, a j * rf (c + n - ε) 0 (τb n) (γb n ε) (lam j) =
      c * G lam a 0 + ∑ i : Fin n, G lam a ((i : ℝ) + 1) - ε * G lam a (1 / 2) := by
  rw [pair_rf lam a hpos _ _ _ _ (τb_pos n), sum_b, sum_b0]; ring

lemma eval_b (n : ℕ) (ε c : ℝ) {x : ℝ} (hx : 0 < x) :
    rf (c + n - ε) 0 (τb n) (γb n ε) x =
      c + ∑ i : Fin n, x / ((i : ℝ) + 1 + x) - ε * (x / (1 / 2 + x)) := by
  rw [rf_eform _ _ _ _ (τb_pos n) hx, sum_b n ε (fun t => x / (t + x)), sum_b0]; ring

lemma half_le (x : ℝ) (hx : 0 < x) : x / (1 / 2 + x) ≤ 2 * (x / (1 + x)) := by
  rw [div_le_iff₀ (by linarith), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

lemma lt_one (x : ℝ) (hx : 0 < x) : x / (1 / 2 + x) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

/-- The square of the nodal polynomial. -/
noncomputable def Psq {k : ℕ} (t : Fin k → ℝ) : ℝ[X] := ∏ i, (X - Polynomial.C (t i)) ^ 2

lemma natDegree_Psq {k : ℕ} (t : Fin k → ℝ) : (Psq t).natDegree ≤ 2 * k := by
  unfold Psq
  have h : ∀ i : Fin k, ((X - Polynomial.C (t i)) ^ 2).natDegree ≤ 2 := fun i => by
    rw [natDegree_pow, natDegree_X_sub_C]
  calc (∏ i, (X - Polynomial.C (t i)) ^ 2).natDegree
      ≤ ∑ i, ((X - Polynomial.C (t i)) ^ 2).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum
        (f := fun i => ((X - Polynomial.C (t i)) ^ 2).natDegree) (fun i _ => h i)
    _ = 2 * k := by simp [mul_comm]

lemma eval_Psq {k : ℕ} (t : Fin k → ℝ) (x : ℝ) : (Psq t).eval x = ∏ i, (x - t i) ^ 2 := by
  simp [Psq, eval_prod]

lemma Psq_nonneg {k : ℕ} (t : Fin k → ℝ) (x : ℝ) : 0 ≤ (Psq t).eval x := by
  rw [eval_Psq]; exact Finset.prod_nonneg (fun i _ => sq_nonneg _)

lemma Psq_root {k : ℕ} (t : Fin k → ℝ) (i : Fin k) : (Psq t).eval (t i) = 0 := by
  rw [eval_Psq]; exact Finset.prod_eq_zero (mem_univ i) (by ring)

lemma Psq_pos {k : ℕ} (t : Fin k → ℝ) (x : ℝ) (hx : ∀ i, x ≠ t i) : 0 < (Psq t).eval x := by
  rw [eval_Psq]; exact Finset.prod_pos (fun i _ => by have := hx i; positivity)

lemma degree_lt {P : ℝ[X]} {d m : ℕ} (h : P.natDegree ≤ d) (hd : d < m) : P.degree < m :=
  lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h.trans_lt hd)

/-- Nodes `j + 1`. -/
noncomputable def nodes (m : ℕ) : Fin m → ℝ := fun j => (j : ℝ) + 1

lemma nodes_inj (m : ℕ) : Function.Injective (nodes m) := by
  intro i j h; simp only [nodes, add_left_inj, Nat.cast_inj] at h; exact Fin.ext h

lemma nodes_pos (m : ℕ) : ∀ j, 0 < nodes m j := fun j => by simp only [nodes]; positivity

/-- Non-membership in `C_{2n+1}` of the `(b)` function. -/
lemma not_C_b (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ¬ C (2 * n + 1) (rf (0 + n - ε) 0 (τb n) (γb n ε)) := by
  set lam := nodes (2 * n + 1)
  set t : Fin n → ℝ := nodes n
  have hdeg : (Psq t).degree < ((2 * n + 1 : ℕ) : WithBot ℕ) :=
    degree_lt (natDegree_Psq t) (Nat.lt_succ_self _)
  have hG : ∀ c, 0 ≤ c → G lam (cert lam (Psq t)) c = (Psq t).eval c / D lam c :=
    fun c hc => G_cert lam (nodes_inj _) (nodes_pos _) _ hdeg hc
  refine not_C _ lam (nodes_inj _) (nodes_pos _) (cert lam (Psq t)) ?_ ?_
  · refine adm_of_G _ _ (nodes_pos _) (fun u hu => ?_)
    rw [hG u hu]; exact div_nonneg (Psq_nonneg _ _) (D_pos _ (nodes_pos _) hu).le
  · rw [pair_b n ε 0 _ _ (nodes_pos _)]
    have h1 : ∀ i : Fin n, G lam (cert lam (Psq t)) ((i : ℝ) + 1) = 0 := by
      intro i
      rw [hG _ (by positivity)]
      have : (Psq t).eval ((i : ℝ) + 1) = 0 := Psq_root t i
      rw [this, zero_div]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_const_zero, zero_mul, zero_add,
      zero_sub, hG _ (by norm_num), neg_lt_zero]
    refine mul_pos hε (div_pos (Psq_pos _ _ (fun i => ?_)) (D_pos _ (nodes_pos _) (by norm_num)))
    simp only [t, nodes]
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    intro h; linarith

lemma sum_ge_first (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    x / (1 + x) ≤ ∑ i : Fin n, x / ((i : ℝ) + 1 + x) := by
  have := Finset.single_le_sum (f := fun i : Fin n => x / ((i : ℝ) + 1 + x))
    (fun i _ => by positivity) (mem_univ ⟨0, hn⟩)
  simpa using this

lemma H_roots (n : ℕ) (z : Bool) (d : ℕ) (hd : d < 2 * n + (if z then 1 else 0)) (P : ℝ[X])
    (hP : P.natDegree ≤ d) (hpos : ∀ x, 0 < x → 0 ≤ P.eval x)
    (hz : ∀ i, P.eval (nodes n i) = 0) (h0 : z = true → P.eval 0 = 0) : P = 0 :=
  eq_zero_of_roots (nodes n) (nodes_inj n) (nodes_pos n) z P (hP.trans_lt hd) hpos hz h0

lemma M_pos {Kc : ℝ} (hK : 0 < Kc) (n m : ℕ) (hn : 1 ≤ n) :
    0 < Kc * ((n : ℝ) / (1 / 2)) ^ m := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  positivity

lemma nodes_le (n : ℕ) (i : Fin n) : nodes n i ≤ n := by
  simp only [nodes]
  have : (i : ℕ) + 1 ≤ n := i.2
  exact_mod_cast this

/-- Conjecture 3.4, middle gap: `C_{2n+1} ⊊ C_{2n}`. -/
theorem gap_C_even_odd (n : ℕ) (hn : 1 ≤ n) : ∃ f, C (2 * n) f ∧ ¬ C (2 * n + 1) f := by
  obtain ⟨Kc, hK0, hK⟩ := compact_bound (2 * n - 1) n (nodes n) (fun i => (nodes_pos n i).le)
    (1 / 2) (fun P hP hpos hz => H_roots n false (2 * n - 1) (by simp; omega) P hP hpos hz
      (by simp))
  set M := Kc * ((n : ℝ) / (1 / 2)) ^ (2 * n)
  have hM := M_pos hK0 n (2 * n) hn
  set ε := min (1 / M) (1 / 4) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  have hεM : ε * M ≤ 1 := by
    have := min_le_left (1 / M) (1 / 4)
    calc ε * M ≤ 1 / M * M := mul_le_mul_of_nonneg_right this hM.le
      _ = 1 := one_div_mul_cancel hM.ne'
  refine ⟨_, ?_, not_C_b n hε⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine C_of _ (fun x hx => ?_) (by omega) (fun lam hinj hpos a hadm => ?_)
  · rw [eval_b n ε 0 hx]
    have h1 := sum_ge_first n hn hx
    have h2 := half_le x hx
    have h3 : 0 < x / (1 + x) := by positivity
    have h4 : 0 ≤ x / (1 / 2 + x) := by positivity
    nlinarith
  · have hG := G_of_adm lam a hpos hadm
    have hb := key_bound (m := 2 * n) (nodes n) (fun i => (nodes_pos n i).le) (R := n)
      (s := 1 / 2) (nodes_le n) (by norm_num) (by linarith) Kc hK0 hK lam a hpos hG
    rw [pair_b n ε 0 lam a hpos]
    have hS : 0 ≤ ∑ i : Fin n, G lam a ((i : ℝ) + 1) :=
      Finset.sum_nonneg (fun i _ => hG _ (by positivity))
    have e : ∑ i, G lam a (nodes n i) = ∑ i : Fin n, G lam a ((i : ℝ) + 1) := rfl
    rw [e] at hb
    have : ε * G lam a (1 / 2) ≤ ∑ i : Fin n, G lam a ((i : ℝ) + 1) := by
      calc ε * G lam a (1 / 2) ≤ ε * (M * ∑ i : Fin n, G lam a ((i : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hb hε.le
        _ = (ε * M) * ∑ i : Fin n, G lam a ((i : ℝ) + 1) := by ring
        _ ≤ 1 * ∑ i : Fin n, G lam a ((i : ℝ) + 1) := mul_le_mul_of_nonneg_right hεM hS
        _ = _ := one_mul _
    linarith

/-- The nodal polynomial. -/
noncomputable def Pl {k : ℕ} (t : Fin k → ℝ) : ℝ[X] := ∏ i, (X - Polynomial.C (t i))

lemma natDegree_Pl {k : ℕ} (t : Fin k → ℝ) : (Pl t).natDegree ≤ k := by
  unfold Pl
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

lemma eval_Pl {k : ℕ} (t : Fin k → ℝ) (x : ℝ) : (Pl t).eval x = ∏ i, (x - t i) := by
  simp [Pl, eval_prod]

lemma sum_fin_succ (n : ℕ) (g : ℝ → ℝ) :
    ∑ j : Fin (n + 1), g (j : ℝ) = g 0 + ∑ i : Fin n, g ((i : ℝ) + 1) := by
  rw [Fin.sum_univ_succ]; simp

/-- Conjecture 3.4, first gap: `P⁰_{n+1} ⊊ C_{2n+1}`. -/
theorem gap_P_C_odd (n : ℕ) (hn : 1 ≤ n) : ∃ f, C (2 * n + 1) f ∧ ¬ P0n (n + 1) f := by
  set r : Fin (n + 1) → ℝ := fun j => (j : ℝ)
  have hr0 : ∀ j, 0 ≤ r j := fun j => Nat.cast_nonneg _
  have hrR : ∀ j, r j ≤ n := fun j => by
    simp only [r]; have : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
    exact_mod_cast this
  obtain ⟨Kc, hK0, hK⟩ := compact_bound (2 * n) (n + 1) r hr0 (1 / 2)
    (fun P hP hpos hz => H_roots n true (2 * n) (by simp) P hP hpos
      (fun i => by
        have := hz i.succ
        simpa [r, nodes] using this)
      (fun _ => by simpa [r] using hz 0))
  set M := Kc * ((n : ℝ) / (1 / 2)) ^ (2 * n + 1)
  have hM := M_pos hK0 n (2 * n + 1) hn
  set ε := min (1 / M) (1 / 4) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  have hεM : ε * M ≤ 1 := by
    have := min_le_left (1 / M) (1 / 4)
    calc ε * M ≤ 1 / M * M := mul_le_mul_of_nonneg_right this hM.le
      _ = 1 := one_div_mul_cancel hM.ne'
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨rf (1 + n - ε) 0 (τb n) (γb n ε), ?_, ?_⟩
  · refine C_of _ (fun x hx => ?_) (by omega) (fun lam hinj hpos a hadm => ?_)
    · rw [eval_b n ε 1 hx]
      have h1 : 0 ≤ ∑ i : Fin n, x / ((i : ℝ) + 1 + x) :=
        Finset.sum_nonneg (fun i _ => by positivity)
      have h2 := lt_one x hx
      nlinarith
    · have hG := G_of_adm lam a hpos hadm
      have hb := key_bound (m := 2 * n + 1) r hr0 (R := n) (s := 1 / 2) hrR (by norm_num)
        (by linarith) Kc hK0 hK lam a hpos hG
      rw [pair_b n ε 1 lam a hpos]
      have e : ∑ j, G lam a (r j) = G lam a 0 + ∑ i : Fin n, G lam a ((i : ℝ) + 1) :=
        sum_fin_succ n (G lam a)
      rw [e] at hb
      have hS : 0 ≤ G lam a 0 + ∑ i : Fin n, G lam a ((i : ℝ) + 1) :=
        add_nonneg (hG 0 le_rfl) (Finset.sum_nonneg (fun i _ => hG _ (by positivity)))
      have : ε * G lam a (1 / 2) ≤ G lam a 0 + ∑ i : Fin n, G lam a ((i : ℝ) + 1) := by
        calc ε * G lam a (1 / 2) ≤ ε * (M * (G lam a 0 + ∑ i : Fin n, G lam a ((i : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hb hε.le
          _ = (ε * M) * (G lam a 0 + ∑ i : Fin n, G lam a ((i : ℝ) + 1)) := by ring
          _ ≤ 1 * (G lam a 0 + ∑ i : Fin n, G lam a ((i : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hεM hS
          _ = _ := one_mul _
      linarith
  · rintro ⟨-, hP⟩
    set μ := nodes (n + 1)
    set Q := Pl (nodes n)
    have hdeg : Q.degree < ((n + 1 : ℕ) : WithBot ℕ) :=
      degree_lt (natDegree_Pl _) (Nat.lt_succ_self _)
    set v : Fin (n + 1) → ℝ := fun j =>
      Q.eval (-μ j) * Lagrange.nodalWeight univ (fun j => -μ j) j
    have hres : ∀ k, ∑ j, v j / (τb n k + μ j) = Q.eval (τb n k) / D μ (τb n k) :=
      fun k => res μ (nodes_inj _) (nodes_pos _) Q hdeg (τb_pos n k).le
    obtain ⟨hA, hAB, hnot⟩ := not_mono (N := n + 1) (1 + n - ε) 0 (τb n) (γb n ε)
      (fun k => (τb_pos n k).le) μ (nodes_pos _) v (by
        simp only [hres, zero_mul, zero_sub, neg_lt_zero]
        rw [Fintype.sum_option]
        have hz : ∀ i : Fin n, Q.eval (τb n (some i)) = 0 := by
          intro i
          rw [eval_Pl]
          exact Finset.prod_eq_zero (mem_univ i) (by simp [τb, nodes])
        simp only [hz, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, Finset.sum_const_zero, add_zero]
        have hQ : Q.eval (τb n none) ≠ 0 := by
          rw [eval_Pl]
          refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
          simp only [τb, Option.elim, nodes]
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
          intro h; linarith
        have hD := D_pos μ (nodes_pos _) (τb_pos n none).le
        have hσ : 0 < 1 + ∑ j, 1 / (τb n none + μ j) := by
          have : 0 ≤ ∑ j, 1 / (τb n none + μ j) := Finset.sum_nonneg (fun j _ => by
            have := τb_pos n none; have := nodes_pos (n + 1) j; positivity)
          linarith
        have : γb n ε none = ε / 2 := rfl
        rw [this]
        have : 0 < (Q.eval (τb n none) / D μ (τb n none)) ^ 2 := by
          have : Q.eval (τb n none) / D μ (τb n none) ≠ 0 := div_ne_zero hQ hD.ne'
          positivity
        positivity)
    exact hnot (hP _ _ hA hAB)

end AKS

end part11

section part12

/-! Ameur–Kaijser–Silvestrov Conjecture 3.4: the gap `P⁰_n ⊋ C_{2n}`. -/

open Polynomial Finset Set
open scoped ComplexOrder

namespace AKS
open SP

/-- Nodes `2, …, n+1`. -/
noncomputable def bn (n : ℕ) : Fin n → ℝ := fun i => (i : ℝ) + 2

lemma bn_inj (n : ℕ) : Function.Injective (bn n) := by
  intro i j h; simp only [bn, add_left_inj, Nat.cast_inj] at h; exact Fin.ext h

lemma bn_ge (n : ℕ) (i : Fin n) : 2 ≤ bn n i := by
  simp only [bn]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg _; linarith

noncomputable def Pi0 (n : ℕ) : ℝ := ∏ i, (1 - bn n i)
noncomputable def ell (n : ℕ) (i : Fin n) : ℝ :=
  Pi0 n * Lagrange.nodalWeight univ (bn n) i / (1 - bn n i)
noncomputable def Sc (n : ℕ) : ℝ := Pi0 n ^ 2 + ∑ i, ell n i ^ 2 * bn n i ^ (2 * n + 1) + 2

lemma Sc_ge (n : ℕ) : 2 ≤ Sc n := by
  unfold Sc
  have : 0 ≤ ∑ i, ell n i ^ 2 * bn n i ^ (2 * n + 1) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg (by
      have := bn_ge n i; linarith) _))
  nlinarith [sq_nonneg (Pi0 n)]

lemma monic_Pl {k : ℕ} (t : Fin k → ℝ) : (Pl t).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)

lemma natDegree_Pl_eq {k : ℕ} (t : Fin k → ℝ) : (Pl t).natDegree = k := by
  unfold Pl
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

/-- Lagrange interpolation with a node at infinity, evaluated at `1`. -/
lemma interp (n : ℕ) (μ : Fin (n + 1) → ℝ) (hμ : ∀ j, 0 < μ j) (y : Fin (n + 1) → ℝ) :
    (∑ j, y j / (1 + μ j)) * D μ 1 = (∑ j, y j) * Pi0 n +
      ∑ i, ell n i * ((∑ j, y j / (bn n i + μ j)) * D μ (bn n i)) := by
  set q := qpoly μ y
  set Z := ∑ j, y j
  have hq : ∀ c : ℝ, 0 ≤ c → q.eval c = (∑ j, y j / (c + μ j)) * D μ c := fun c hc =>
    eval_qpoly μ y c (fun l => by have := hμ l; linarith)
  set R := q - Polynomial.C Z * Pl (bn n)
  have hqn : q.natDegree ≤ n := by simpa using natDegree_qpoly_le μ y
  have hqc : q.coeff n = Z := by simpa using coeff_qpoly μ y
  have hR : R.degree < n := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_C_mul]
    rcases (Nat.le_iff_lt_or_eq.mp hm) with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (hqn.trans_lt h),
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_Pl_eq]; exact h)]; ring
    · subst h
      have := (monic_Pl (bn n)).coeff_natDegree
      rw [natDegree_Pl_eq] at this
      rw [hqc, this]; ring
  have hpf := pf (bn n) (bn_inj n) R hR 1 (fun i => by have := bn_ge n i; intro h; linarith)
  have hRe : ∀ x, R.eval x = q.eval x - Z * (Pl (bn n)).eval x := fun x => by
    simp [R]
  have hPb : ∀ i, (Pl (bn n)).eval (bn n i) = 0 := fun i => by
    rw [eval_Pl]; exact Finset.prod_eq_zero (mem_univ i) (sub_self _)
  have hP1 : (Pl (bn n)).eval 1 = Pi0 n := by rw [eval_Pl, Pi0]
  simp only [hRe, hPb, mul_zero, sub_zero, hP1] at hpf
  rw [← hq 1 zero_le_one]
  have e2 : ∀ i, (∑ j, y j / (bn n i + μ j)) * D μ (bn n i) = q.eval (bn n i) :=
    fun i => (hq _ (by have := bn_ge n i; linarith)).symm
  simp only [e2]
  have e3 : (∏ j, (1 - bn n j)) = Pi0 n := rfl
  rw [e3, Finset.mul_sum] at hpf
  have e4 : ∀ i, Pi0 n * (q.eval (bn n i) * Lagrange.nodalWeight univ (bn n) i / (1 - bn n i)) =
      ell n i * q.eval (bn n i) := fun i => by rw [ell]; ring
  simp only [e4] at hpf
  linarith

lemma D_one_ge {N : ℕ} (μ : Fin N → ℝ) (hμ : ∀ j, 0 < μ j) : 1 ≤ D μ 1 := by
  have : ∏ _j : Fin N, (1 : ℝ) ≤ D μ 1 :=
    Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => by have := hμ j; linarith)
  simpa using this

/-- The real form of the positivity needed for matrix monotonicity. -/
lemma real_form (n : ℕ) (μ : Fin (n + 1) → ℝ) (hμ : ∀ j, 0 < μ j) (y : Fin (n + 1) → ℝ) :
    1 / Sc n * (∑ j, y j / (1 + μ j)) ^ 2 ≤
      (∑ j, y j) ^ 2 + ∑ i, bn n i * (∑ j, y j / (bn n i + μ j)) ^ 2 := by
  set X := ∑ j, y j / (1 + μ j)
  set Z := ∑ j, y j
  set Y : Fin n → ℝ := fun i => ∑ j, y j / (bn n i + μ j)
  set D1 := D μ 1
  have hD1 : 1 ≤ D1 := D_one_ge μ hμ
  have hD1p : 0 < D1 := by linarith
  set ρ : Fin n → ℝ := fun i => D μ (bn n i) / D1
  have hb0 : ∀ i, 0 < bn n i := fun i => by have := bn_ge n i; linarith
  have hρ0 : ∀ i, 0 ≤ ρ i := fun i =>
    div_nonneg (D_pos μ hμ (hb0 i).le).le hD1p.le
  have hρ : ∀ i, ρ i ≤ bn n i ^ (n + 1) := fun i => by
    have h := D_ratio μ hμ (r := bn n i) (s := 1) (R := bn n i) (hb0 i).le le_rfl one_pos
      (by have := bn_ge n i; linarith)
    rw [div_one] at h
    exact (div_le_iff₀ hD1p).mpr h
  have hX : X = Z * (Pi0 n / D1) + ∑ i, (ell n i * ρ i) * Y i := by
    have h := interp n μ hμ y
    have e : X = ((∑ j, y j / (1 + μ j)) * D μ 1) / D1 := by
      rw [mul_div_assoc, div_self hD1p.ne', mul_one]
    rw [e, h, add_div, Finset.sum_div]
    congr 1
    · ring
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [ρ, Y]; ring
  set F : Option (Fin n) → ℝ := fun o => o.elim (Pi0 n / D1)
    (fun i => ell n i * ρ i / Real.sqrt (bn n i))
  set Gg : Option (Fin n) → ℝ := fun o => o.elim Z (fun i => Real.sqrt (bn n i) * Y i)
  have hsq : ∀ i, Real.sqrt (bn n i) ≠ 0 := fun i => (Real.sqrt_pos.mpr (hb0 i)).ne'
  have hFG : X = ∑ o, F o * Gg o := by
    rw [Fintype.sum_option, hX]
    simp only [F, Gg, Option.elim]
    congr 1
    · ring
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      have h := hsq i
      calc ell n i * ρ i * Y i = ell n i * ρ i * Y i * (√(bn n i) / √(bn n i)) := by
            rw [div_self h, mul_one]
        _ = _ := by ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq univ F Gg
  rw [← hFG] at hCS
  have hG2 : ∑ o, Gg o ^ 2 = Z ^ 2 + ∑ i, bn n i * Y i ^ 2 := by
    rw [Fintype.sum_option]
    simp only [Gg, Option.elim]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_pow, Real.sq_sqrt (hb0 i).le]
  have hF2 : ∑ o, F o ^ 2 ≤ Sc n := by
    rw [Fintype.sum_option]
    simp only [F, Option.elim]
    have h1 : (Pi0 n / D1) ^ 2 ≤ Pi0 n ^ 2 := by
      rw [div_pow]
      exact div_le_self (sq_nonneg _) (one_le_pow₀ hD1)
    have h2 : ∀ i, (ell n i * ρ i / Real.sqrt (bn n i)) ^ 2 ≤ ell n i ^ 2 * bn n i ^ (2 * n + 1) :=
      fun i => by
        rw [div_pow, Real.sq_sqrt (hb0 i).le, mul_pow, div_le_iff₀ (hb0 i)]
        have h3 : ρ i ^ 2 ≤ (bn n i ^ (n + 1)) ^ 2 := pow_le_pow_left₀ (hρ0 i) (hρ i) 2
        have h4 : (bn n i ^ (n + 1)) ^ 2 = bn n i ^ (2 * n + 1) * bn n i := by
          rw [← pow_mul, ← pow_succ]; ring_nf
        rw [h4] at h3
        calc ell n i ^ 2 * ρ i ^ 2 ≤ ell n i ^ 2 * (bn n i ^ (2 * n + 1) * bn n i) :=
              mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
          _ = _ := by ring
    have h5 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h2 i)
    unfold Sc
    linarith
  have hS := Sc_ge n
  have hGnn : 0 ≤ ∑ o, Gg o ^ 2 := Finset.sum_nonneg (fun o _ => sq_nonneg _)
  rw [hG2] at hCS hGnn
  have : X ^ 2 ≤ Sc n * (Z ^ 2 + ∑ i, bn n i * Y i ^ 2) :=
    hCS.trans (mul_le_mul_of_nonneg_right hF2 hGnn)
  rw [one_div, inv_mul_le_iff₀ (by linarith)]
  exact this

lemma ns {N : ℕ} (z : Fin N → ℂ) (r : Fin N → ℝ) :
    Complex.normSq (∑ j, z j * ((r j : ℝ) : ℂ)) =
      (∑ j, (z j).re * r j) ^ 2 + (∑ j, (z j).im * r j) ^ 2 := by
  rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp [Complex.mul_re, Complex.mul_im]; ring

lemma ns1 {N : ℕ} (z : Fin N → ℂ) :
    Complex.normSq (∑ j, z j) = (∑ j, (z j).re) ^ 2 + (∑ j, (z j).im) ^ 2 := by
  rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]; ring

/-- Poles `1` (the `none` index) and `2, …, n+1`. -/
noncomputable def τa (n : ℕ) : Option (Fin n) → ℝ := fun o => o.elim 1 (bn n)
noncomputable def γa (n : ℕ) (β : ℝ) : Option (Fin n) → ℝ := fun o => o.elim β (fun i => -bn n i)

lemma τa_pos (n : ℕ) : ∀ k, 0 < τa n k := by
  intro k; cases k with
  | none => norm_num [τa]
  | some i => simp only [τa, Option.elim]; have := bn_ge n i; linarith

lemma sum_a (n : ℕ) (β : ℝ) (h : ℝ → ℝ) :
    ∑ k, γa n β k / τa n k * h (τa n k) = β * h 1 - ∑ i, h (bn n i) := by
  rw [Fintype.sum_option]
  simp only [γa, τa, Option.elim]
  have : ∀ i, -bn n i / bn n i * h (bn n i) = - h (bn n i) := by
    intro i
    have := bn_ge n i
    rw [neg_div, div_self (by linarith)]; ring
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_neg_distrib]
  ring

lemma sum_a0 (n : ℕ) (β : ℝ) : ∑ k, γa n β k / τa n k = β - n := by
  have := sum_a n β (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [this]

lemma pform (n : ℕ) : PForm (n + 1) 1 (τa n) (γa n (1 / Sc n)) := by
  intro μ hμ z
  rw [Fintype.sum_option]
  simp only [τa, γa, Option.elim, ns1, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add, one_mul]
  have h1 := real_form n μ hμ (fun j => (z j).re)
  have h2 := real_form n μ hμ (fun j => (z j).im)
  simp only [div_eq_mul_inv] at h1 h2
  have e : ∀ A B : Fin n → ℝ, ∑ i, -bn n i * (A i + B i) =
      -(∑ i, bn n i * A i) - ∑ i, bn n i * B i := by
    intro A B
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [e, mul_add]
  simp only [one_mul, one_div] at h1 h2 ⊢
  linarith

/-- Conjecture 3.4, last gap: `C_{2n} ⊊ P⁰_n` (stated for `n + 1`, `n ≥ 0`). -/
theorem gap_C_P (n : ℕ) : ∃ f, P0n (n + 1) f ∧ ¬ C (2 * (n + 1)) f := by
  set β := 1 / Sc n
  have hS := Sc_ge n
  have hβ : 0 < β := by positivity
  have hβ1 : β < 1 := by rw [div_lt_one (by linarith)]; linarith
  set f := rf (n - β) 1 (τa n) (γa n β)
  have hpair : ∀ {m : ℕ} (lam a : Fin m → ℝ), (∀ j, 0 < lam j) →
      ∑ j, a j * f (lam j) = ∑ j, a j * lam j - β * G lam a 1 + ∑ i, G lam a (bn n i) := by
    intro m lam a hpos
    rw [pair_rf lam a hpos _ _ _ _ (τa_pos n), sum_a, sum_a0]; ring
  refine ⟨f, ⟨fun x hx => ?_, fun A B hA hAB => ?_⟩, ?_⟩
  · show 0 < rf (n - β) 1 (τa n) (γa n β) x
    rw [rf_eform _ _ _ _ (τa_pos n) hx, sum_a n β (fun t => x / (t + x)), sum_a0]
    have h1 : 0 ≤ ∑ i, x / (bn n i + x) := Finset.sum_nonneg (fun i _ => by
      have := bn_ge n i; positivity)
    have h2 : x / (1 + x) ≤ x := div_le_self hx.le (by linarith)
    have h3 : 0 ≤ x / (1 + x) := by positivity
    nlinarith
  · exact mono (n - β) 1 (τa n) (γa n β) (fun k => (τa_pos n k).le) (pform n) hA hAB
  · set lam := nodes (2 * (n + 1))
    set P := Psq (bn n)
    have hdeg : P.degree < ((2 * (n + 1) : ℕ) : WithBot ℕ) :=
      degree_lt (natDegree_Psq (bn n)) (by omega)
    have hG : ∀ c, 0 ≤ c → G lam (cert lam P) c = P.eval c / D lam c :=
      fun c hc => G_cert lam (nodes_inj _) (nodes_pos _) _ hdeg hc
    refine not_C _ lam (nodes_inj _) (nodes_pos _) (cert lam P) ?_ ?_
    · refine adm_of_G _ _ (nodes_pos _) (fun u hu => ?_)
      rw [hG u hu]; exact div_nonneg (Psq_nonneg _ _) (D_pos _ (nodes_pos _) hu).le
    · rw [hpair lam _ (nodes_pos _),
        lin_cert lam (nodes_inj _) (nodes_pos _) P (by have : P.natDegree ≤ 2 * n := natDegree_Psq (bn n); omega)]
      have h1 : ∀ i, G lam (cert lam P) (bn n i) = 0 := by
        intro i
        rw [hG _ (by have := bn_ge n i; linarith), Psq_root, zero_div]
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_const_zero, add_zero, zero_sub,
        hG _ zero_le_one, neg_lt_zero]
      refine mul_pos hβ (div_pos (Psq_pos _ _ (fun i => ?_)) (D_pos _ (nodes_pos _) zero_le_one))
      have := bn_ge n i; intro h; linarith

end AKS

end part12

section part13

/-! Ameur–Kaijser–Silvestrov (J. Operator Theory 57 (2007)), Conjecture 3.4:
`P⁰_{n+1} ⊊ C_{2n+1} ⊊ C_{2n} ⊊ P⁰_n` for every `n ≥ 1`.
The inclusions are Theorem 3.1 of the paper; here we prove that each is proper, and the easy
inclusion `C_{m+1} ⊆ C_m`. -/

open Finset

namespace AKS

/-- `C_{m+1} ⊆ C_m`. -/
theorem C_succ_le (m : ℕ) (f : ℝ → ℝ) (hf : C (m + 1) f) : C m f := by
  refine ⟨hf.1, fun S hS hSpos => ?_⟩
  obtain ⟨x, hxS, hx⟩ : ∃ x : ℝ, x ∉ S ∧ 0 < x := by
    set M : ℝ := ∑ y ∈ S, |y| + 1 with hM
    have hM0 : 0 < M := by
      have : 0 ≤ ∑ y ∈ S, |y| := Finset.sum_nonneg (fun y _ => abs_nonneg y)
      linarith
    refine ⟨M, fun h => ?_, hM0⟩
    have h1 : |M| ≤ ∑ y ∈ S, |y| := Finset.single_le_sum (f := fun y => |y|)
      (fun y _ => abs_nonneg y) h
    rw [abs_of_pos hM0] at h1
    linarith
  obtain ⟨h, hP, hh⟩ := hf.2 (insert x S) (by rw [card_insert_of_notMem hxS, hS])
    (by intro y hy; rcases mem_insert.mp hy with rfl | hy; exact hx; exact hSpos y hy)
  exact ⟨h, hP, fun y hy => hh y (mem_insert_of_mem hy)⟩

/-- **Conjecture 3.4** (all three inclusions are proper). -/
theorem conjecture_3_4 (n : ℕ) (hn : 1 ≤ n) :
    (∃ f, C (2 * n + 1) f ∧ ¬ P0n (n + 1) f) ∧
    (∃ f, C (2 * n) f ∧ ¬ C (2 * n + 1) f) ∧
    (∃ f, P0n n f ∧ ¬ C (2 * n) f) := by
  refine ⟨gap_P_C_odd n hn, gap_C_even_odd n hn, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact gap_C_P k

end AKS

end part13

section part18

/-! Ameur–Kaijser–Silvestrov: the class `C_m` defined by the interpolation inequality (1.1). -/

open Matrix Finset Polynomial
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AKS
open SP

variable {N : ℕ}

/-- `‖v‖²` as a quadratic form. -/
lemma nsq_eq (v : Fin N → ℂ) : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma opNorm_le_iff' (M : Matrix (Fin N) (Fin N) ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ‖M‖ ≤ c ↔ ∀ v : Fin N → ℂ, (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)).re ≤ c ^ 2 * (star v ⬝ᵥ v).re := by
  rw [← l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff hc]
  constructor
  · intro h v
    have := h (WithLp.toLp 2 v)
    rw [toEuclideanCLM_toLp] at this
    rw [nsq_eq, nsq_eq]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
    simpa using h2
  · intro h x
    have := h (WithLp.ofLp x)
    rw [nsq_eq, nsq_eq] at this
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have e : toEuclideanCLM (n := Fin N) (𝕜 := ℂ) M x = WithLp.toLp 2 (M *ᵥ WithLp.ofLp x) := by
      rw [← toEuclideanCLM_toLp]
    rw [e]; simpa using this

/-- The quadratic form `Re ⟨v, X v⟩`. -/
noncomputable def qf (X : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) : ℝ := (star v ⬝ᵥ (X *ᵥ v)).re

lemma qf_cj (U : unitary (Matrix (Fin N) (Fin N) ℂ)) (d : Fin N → ℝ) (z : Fin N → ℂ) :
    qf (cj U (fun j => (d j : ℂ))) z =
      ∑ j, d j * Complex.normSq ((star (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ z) j) := by
  have e : cj U (fun j => (d j : ℂ)) = (star (U : Matrix (Fin N) (Fin N) ℂ))ᴴ *
      diagonal (fun j => (d j : ℂ)) * star (U : Matrix (Fin N) (Fin N) ℂ) := by
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose]; rfl
  rw [qf, e, qf_conj, re_sum_normSq]

lemma nsq_mulVec (R : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :
    (star (R *ᵥ u) ⬝ᵥ (R *ᵥ u)).re = qf (Rᴴ * R) u := by
  rw [qf, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- The positive square root in the eigenbasis. -/
lemma sqrt_cj {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosDef) :
    cfc Real.sqrt X = cj hX.1.eigenvectorUnitary
      (fun j => ((Real.sqrt (hX.1.eigenvalues j) : ℝ) : ℂ)) := cfc_spec hX.1 _

lemma sqrt_inv_cj {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosDef) :
    (cfc Real.sqrt X)⁻¹ = cj hX.1.eigenvectorUnitary
      (fun j => (((Real.sqrt (hX.1.eigenvalues j))⁻¹ : ℝ) : ℂ)) := by
  apply Matrix.inv_eq_right_inv
  rw [sqrt_cj hX, cj_mul, ← cj_one hX.1.eigenvectorUnitary]
  congr 1; ext j
  have h := Real.sqrt_pos.mpr (hX.eigenvalues_pos j)
  simp only [Pi.mul_apply, Pi.one_apply]
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ h.ne', Complex.ofReal_one]

lemma sqrt_inv_mul {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosDef) :
    (cfc Real.sqrt X)⁻¹ * cfc Real.sqrt X = 1 := by
  rw [sqrt_inv_cj hX, sqrt_cj hX, cj_mul, ← cj_one hX.1.eigenvectorUnitary]
  congr 1; ext j
  have h := Real.sqrt_pos.mpr (hX.eigenvalues_pos j)
  simp only [Pi.mul_apply, Pi.one_apply]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ h.ne', Complex.ofReal_one]

lemma mul_sqrt_inv {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosDef) :
    cfc Real.sqrt X * (cfc Real.sqrt X)⁻¹ = 1 := by
  rw [sqrt_inv_cj hX, sqrt_cj hX, cj_mul, ← cj_one hX.1.eigenvectorUnitary]
  congr 1; ext j
  have h := Real.sqrt_pos.mpr (hX.eigenvalues_pos j)
  simp only [Pi.mul_apply, Pi.one_apply]
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ h.ne', Complex.ofReal_one]

lemma sqrt_sq_qf {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosDef) :
    (cfc Real.sqrt X)ᴴ * cfc Real.sqrt X = X := by
  rw [sqrt_cj hX, cj_conjTranspose, cj_mul]
  conv_rhs => rw [spec hX.1]
  show _ = cj hX.1.eigenvectorUnitary _
  congr 1; ext j
  simp only [Pi.mul_apply]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hX.eigenvalues_pos j).le]

/-- The weighted operator norm `‖X^{1/2} T X^{-1/2}‖ ≤ c` as a quadratic-form inequality. -/
lemma wnorm_le_iff {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosDef) (T : Matrix (Fin N) (Fin N) ℂ)
    {c : ℝ} (hc : 0 ≤ c) :
    ‖cfc Real.sqrt X * T * (cfc Real.sqrt X)⁻¹‖ ≤ c ↔
      ∀ w, qf X (T *ᵥ w) ≤ c ^ 2 * qf X w := by
  set R := cfc Real.sqrt X
  have hRR : Rᴴ * R = X := sqrt_sq_qf hX
  have key : ∀ w, (R * T * R⁻¹) *ᵥ (R *ᵥ w) = R *ᵥ (T *ᵥ w) := by
    intro w
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, sqrt_inv_mul hX,
      Matrix.mul_one]
  rw [opNorm_le_iff' _ hc]
  constructor
  · intro h w
    have := h (R *ᵥ w)
    rwa [key, nsq_mulVec, nsq_mulVec, hRR] at this
  · intro h v
    have hv : v = R *ᵥ (R⁻¹ *ᵥ v) := by rw [mulVec_mulVec, mul_sqrt_inv hX, one_mulVec]
    rw [hv, key, nsq_mulVec, nsq_mulVec, hRR]
    exact h _

/-- **The class `C_m` of the 2007 paper, defined by the interpolation inequality (1.1)**:
`‖h(A)^{1/2} T h(A)^{-1/2}‖ ≤ max (‖T‖, ‖A^{1/2} T A^{-1/2}‖)` for every positive definite
`m × m` matrix `A` and every `m × m` matrix `T` (operator norms on `ℓ²_m`), for a positive
function `h` on `(0,∞)`. Here `X^{1/2} = cfc Real.sqrt X` and `X^{-1/2}` is its inverse. -/
def C' (m : ℕ) (h : ℝ → ℝ) : Prop :=
  (∀ x, 0 < x → 0 < h x) ∧ ∀ A T : Matrix (Fin m) (Fin m) ℂ, A.PosDef →
    ‖cfc Real.sqrt (cfc h A) * T * (cfc Real.sqrt (cfc h A))⁻¹‖ ≤
      max ‖T‖ ‖cfc Real.sqrt A * T * (cfc Real.sqrt A)⁻¹‖

lemma cj_posDef (U : unitary (Matrix (Fin N) (Fin N) ℂ)) (d : Fin N → ℝ) (hd : ∀ j, 0 < d j) :
    (cj U (fun j => (d j : ℂ))).PosDef := by
  have h1 : (diagonal (fun j => (d j : ℂ))).PosDef := diag_posDef d hd
  have hinj : Function.Injective (star (U : Matrix (Fin N) (Fin N) ℂ)).mulVec := by
    intro v w hvw
    have := congrArg (fun z => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ z) hvw
    simpa only [mulVec_mulVec, U_mul_star, one_mulVec] using this
  have := h1.conjTranspose_mul_mul_same hinj
  rw [star_eq_conjTranspose, conjTranspose_conjTranspose] at this
  exact this

lemma cfc_posDef {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) {h : ℝ → ℝ}
    (hh : ∀ x, 0 < x → 0 < h x) : (cfc h A).PosDef := by
  rw [cfc_spec hA.1]
  exact cj_posDef _ _ (fun j => hh _ (hA.eigenvalues_pos j))

lemma qf_one_cj (U : unitary (Matrix (Fin N) (Fin N) ℂ)) (z : Fin N → ℂ) :
    (star z ⬝ᵥ z).re = ∑ j, Complex.normSq ((star (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ z) j) := by
  have e : (1 : Matrix (Fin N) (Fin N) ℂ) = cj U (fun _ => ((1 : ℝ) : ℂ)) := by
    rw [← cj_one U]; congr 1
  have := qf_cj U (fun _ => (1 : ℝ)) z
  rw [← e, qf, one_mulVec] at this
  simpa using this

lemma par_ineq {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) (p q : ℂ) :
    ρ * (x / (ρ + x)) * Complex.normSq p ≤ x * Complex.normSq q + ρ * Complex.normSq (p - q) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  rw [← sub_nonneg]
  have hd : 0 < ρ + x := by linarith
  have e : x * (q.re * q.re + q.im * q.im) + ρ * ((p.re - q.re) * (p.re - q.re) +
      (p.im - q.im) * (p.im - q.im)) - ρ * (x / (ρ + x)) * (p.re * p.re + p.im * p.im) =
      (((ρ + x) * q.re - ρ * p.re) ^ 2 + ((ρ + x) * q.im - ρ * p.im) ^ 2) / (ρ + x) := by
    field_simp; ring
  rw [e]; positivity

/-- The resolvent (parallel sum) step: contractivity of `T` for `x` and for `1` gives
contractivity for `x/(ρ+x)`. -/
lemma par_step (T : Matrix (Fin N) (Fin N) ℂ) (μ : Fin N → ℝ) (hμ : ∀ j, 0 < μ j) {c ρ : ℝ}
    (hρ : 0 < ρ)
    (h1 : ∀ p, ∑ j, Complex.normSq ((T *ᵥ p) j) ≤ c ^ 2 * ∑ j, Complex.normSq (p j))
    (hA : ∀ p, ∑ j, μ j * Complex.normSq ((T *ᵥ p) j) ≤ c ^ 2 * ∑ j, μ j * Complex.normSq (p j))
    (p : Fin N → ℂ) :
    ∑ j, μ j / (ρ + μ j) * Complex.normSq ((T *ᵥ p) j) ≤
      c ^ 2 * ∑ j, μ j / (ρ + μ j) * Complex.normSq (p j) := by
  set q : Fin N → ℂ := fun j => ((ρ / (ρ + μ j) : ℝ) : ℂ) * p j
  have hstep : ρ * ∑ j, μ j / (ρ + μ j) * Complex.normSq ((T *ᵥ p) j) ≤
      ∑ j, μ j * Complex.normSq ((T *ᵥ q) j) + ρ * ∑ j, Complex.normSq ((T *ᵥ (p - q)) j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [mulVec_sub, Pi.sub_apply, ← mul_assoc]
    exact par_ineq (hμ j) hρ _ _
  have hq : ∀ j, Complex.normSq (q j) = (ρ / (ρ + μ j)) ^ 2 * Complex.normSq (p j) := by
    intro j; simp only [q, Complex.normSq_mul, Complex.normSq_ofReal]; ring
  have hpq : ∀ j, Complex.normSq ((p - q) j) = (μ j / (ρ + μ j)) ^ 2 * Complex.normSq (p j) := by
    intro j
    have hd : ρ + μ j ≠ 0 := by have := hμ j; linarith
    have : (p - q) j = ((μ j / (ρ + μ j) : ℝ) : ℂ) * p j := by
      simp only [Pi.sub_apply, q]
      have e : (1 : ℂ) - ((ρ / (ρ + μ j) : ℝ) : ℂ) = ((μ j / (ρ + μ j) : ℝ) : ℂ) := by
        have hd' : (ρ : ℂ) + (μ j : ℂ) ≠ 0 := by exact_mod_cast hd
        push_cast; field_simp; ring
      rw [← e]; ring
    rw [this, Complex.normSq_mul, Complex.normSq_ofReal]; ring
  have hfin : ∑ j, μ j * Complex.normSq (q j) + ρ * ∑ j, Complex.normSq ((p - q) j) =
      ρ * ∑ j, μ j / (ρ + μ j) * Complex.normSq (p j) := by
    simp_rw [hq, hpq]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hd : ρ + μ j ≠ 0 := by have := hμ j; linarith
    field_simp
  have h2 := hA q
  have h3 := h1 (p - q)
  have : ρ * ∑ j, μ j / (ρ + μ j) * Complex.normSq ((T *ᵥ p) j) ≤
      ρ * (c ^ 2 * ∑ j, μ j / (ρ + μ j) * Complex.normSq (p j)) := by
    calc _ ≤ _ := hstep
      _ ≤ c ^ 2 * ∑ j, μ j * Complex.normSq (q j) +
          ρ * (c ^ 2 * ∑ j, Complex.normSq ((p - q) j)) := by
          gcongr
      _ = c ^ 2 * (∑ j, μ j * Complex.normSq (q j) + ρ * ∑ j, Complex.normSq ((p - q) j)) := by
          ring
      _ = _ := by rw [hfin]; ring
  exact le_of_mul_le_mul_left this hρ

lemma K_zero (x : ℝ) : K 0 x = x := by simp [K]

lemma K_one {x : ℝ} (hx : 0 < x) : K 1 x = 1 := by simp [K, hx.ne']

lemma K_mid {s x : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hx : 0 < x) :
    K s x = 1 / s * (x / ((1 - s) / s + x)) := by
  have h1 : 0 < (1 - s) / s + x := by have := div_pos (by linarith : 0 < 1 - s) hs0; linarith
  rw [K]; field_simp

/-- Contractivity for `1` and for `x` gives contractivity for every kernel `K(s,·)`. -/
lemma kernel_step (T : Matrix (Fin N) (Fin N) ℂ) (μ : Fin N → ℝ) (hμ : ∀ j, 0 < μ j) {c : ℝ}
    (h1 : ∀ p, ∑ j, Complex.normSq ((T *ᵥ p) j) ≤ c ^ 2 * ∑ j, Complex.normSq (p j))
    (hA : ∀ p, ∑ j, μ j * Complex.normSq ((T *ᵥ p) j) ≤ c ^ 2 * ∑ j, μ j * Complex.normSq (p j))
    (p : Fin N → ℂ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, K s (μ j) * Complex.normSq ((T *ᵥ p) j) ≤ c ^ 2 * ∑ j, K s (μ j) * Complex.normSq (p j) := by
  rcases hs with ⟨hs0, hs1⟩
  rcases hs0.lt_or_eq with hs0 | rfl
  · rcases hs1.lt_or_eq with hs1 | rfl
    · have hρ : 0 < (1 - s) / s := div_pos (by linarith) hs0
      have := par_step T μ hμ hρ h1 hA p
      simp_rw [K_mid hs0 hs1 (hμ _), mul_assoc, ← Finset.mul_sum]
      rw [← mul_assoc, mul_comm (c ^ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    · simp_rw [K_one (hμ _), one_mul]; exact h1 p
  · simp_rw [K_zero]; exact hA p

/-- A `P⁰` function pairs nonnegatively with an admissible vector (points need not be
distinct). -/
lemma P0_sum_nonneg {m : ℕ} {h : ℝ → ℝ} (hP : P0 h) (lam : Fin m → ℝ) (hpos : ∀ j, 0 < lam j)
    (a : Fin m → ℝ) (hadm : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ j, a j * K s (lam j)) :
    0 ≤ ∑ j, a j * h (lam j) := by
  obtain ⟨-, μ, hμ, hrep⟩ := hP
  have e : ∑ j, a j * h (lam j) = ∫ s, ∑ j, a j * K s (lam j) ∂μ := by
    rw [MeasureTheory.integral_finsetSum _
      (fun j _ => (K_integrable μ _ (hpos j)).const_mul (a j))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [MeasureTheory.integral_const_mul, ← hrep _ (hpos j)]
  rw [e]
  exact MeasureTheory.integral_nonneg (fun s => hadm s ⟨s.2.1, s.2.2⟩)

lemma extend_pos (m : ℕ) : ∀ k (S : Finset ℝ), (∀ x ∈ S, 0 < x) → S.card + k = m →
    ∃ S' : Finset ℝ, S ⊆ S' ∧ S'.card = m ∧ ∀ x ∈ S', 0 < x := by
  intro k
  induction k with
  | zero => intro S hS hc; exact ⟨S, subset_refl _, by simpa using hc, hS⟩
  | succ k ih =>
    intro S hS hc
    obtain ⟨x, hxS, hx⟩ : ∃ x : ℝ, x ∉ S ∧ 0 < x := by
      set M : ℝ := ∑ y ∈ S, |y| + 1 with hM
      have hM0 : 0 < M := by
        have : 0 ≤ ∑ y ∈ S, |y| := Finset.sum_nonneg (fun y _ => abs_nonneg y)
        linarith
      refine ⟨M, fun h => ?_, hM0⟩
      have h1 : |M| ≤ ∑ y ∈ S, |y| := Finset.single_le_sum (f := fun y => |y|)
        (fun y _ => abs_nonneg y) h
      rw [abs_of_pos hM0] at h1
      linarith
    obtain ⟨S', h1, h2, h3⟩ := ih (insert x S)
      (by intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy; exact hx; exact hS y hy)
      (by rw [Finset.card_insert_of_notMem hxS]; omega)
    exact ⟨S', (Finset.subset_insert _ _).trans h1, h2, h3⟩

lemma qf_cfc {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) (g : ℝ → ℝ) (z : Fin N → ℂ) :
    qf (cfc g A) z = ∑ j, g (hA.1.eigenvalues j) *
      Complex.normSq ((star (hA.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *ᵥ z) j) := by
  rw [cfc_spec hA.1]; exact qf_cj _ _ z

lemma qf_self {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) (z : Fin N → ℂ) :
    qf A z = ∑ j, hA.1.eigenvalues j *
      Complex.normSq ((star (hA.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *ᵥ z) j) := by
  conv_lhs => rw [spec hA.1]
  exact qf_cj _ _ z

/-- **The interpolation form (Corollary 2.4 form) implies the definition by (1.1).** -/
theorem C_imp_C' (m : ℕ) (f : ℝ → ℝ) (hf : C m f) : C' m f := by
  refine ⟨hf.1, fun A T hA => ?_⟩
  set c := max ‖T‖ ‖cfc Real.sqrt A * T * (cfc Real.sqrt A)⁻¹‖
  have hc : 0 ≤ c := le_max_of_le_left (norm_nonneg _)
  rw [wnorm_le_iff (cfc_posDef hA hf.1) T hc]
  have hT1 := (opNorm_le_iff' T hc).1 (le_max_left _ _)
  have hTA := (wnorm_le_iff hA T hc).1 (le_max_right _ _)
  set U := hA.1.eigenvectorUnitary
  set μ := hA.1.eigenvalues
  have hμ : ∀ j, 0 < μ j := hA.eigenvalues_pos
  set Us : Matrix (Fin m) (Fin m) ℂ := star (U : Matrix (Fin m) (Fin m) ℂ)
  set T' := Us * T * (U : Matrix (Fin m) (Fin m) ℂ)
  have hcoord : ∀ w, Us *ᵥ (T *ᵥ w) = T' *ᵥ (Us *ᵥ w) := by
    intro w
    rw [mulVec_mulVec, mulVec_mulVec]
    congr 1
    simp only [T', Us, Matrix.mul_assoc, U_mul_star, Matrix.mul_one]
  have hback : ∀ p, Us *ᵥ ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ p) = p := by
    intro p; rw [mulVec_mulVec, star_mul_U, one_mulVec]
  have h1 : ∀ p, ∑ j, Complex.normSq ((T' *ᵥ p) j) ≤ c ^ 2 * ∑ j, Complex.normSq (p j) := by
    intro p
    have := hT1 ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ p)
    rwa [qf_one_cj U, qf_one_cj U, hcoord, hback] at this
  have h2 : ∀ p, ∑ j, μ j * Complex.normSq ((T' *ᵥ p) j) ≤
      c ^ 2 * ∑ j, μ j * Complex.normSq (p j) := by
    intro p
    have := hTA ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ p)
    rwa [qf_self hA, qf_self hA, hcoord, hback] at this
  obtain ⟨S, hS0, hSc, hSp⟩ := extend_pos m (m - (univ.image μ).card) (univ.image μ)
    (by intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact hμ j)
    (by have := Finset.card_image_le (s := (univ : Finset (Fin m))) (f := μ)
        simp only [Finset.card_univ, Fintype.card_fin] at this; omega)
  obtain ⟨h, hP, hh⟩ := hf.2 S hSc hSp
  have hfh : ∀ j, f (μ j) = h (μ j) := fun j =>
    (hh _ (hS0 (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).symm
  intro w
  rw [qf_cfc hA, qf_cfc hA, hcoord]
  set p := Us *ᵥ w
  rw [Finset.sum_congr rfl (fun j _ => by rw [hfh j]),
    Finset.sum_congr rfl (fun j _ => by rw [hfh j] : ∀ j ∈ univ,
      f (μ j) * Complex.normSq (p j) = h (μ j) * Complex.normSq (p j))]
  have := P0_sum_nonneg hP μ hμ
    (fun j => c ^ 2 * Complex.normSq (p j) - Complex.normSq ((T' *ᵥ p) j)) (fun s hs => by
      have := kernel_step T' μ hμ h1 h2 p hs
      have e : ∑ j, (c ^ 2 * Complex.normSq (p j) - Complex.normSq ((T' *ᵥ p) j)) * K s (μ j) =
          c ^ 2 * ∑ j, K s (μ j) * Complex.normSq (p j) -
            ∑ j, K s (μ j) * Complex.normSq ((T' *ᵥ p) j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      linarith)
  have e : ∑ j, (c ^ 2 * Complex.normSq (p j) - Complex.normSq ((T' *ᵥ p) j)) * h (μ j) =
      c ^ 2 * ∑ j, h (μ j) * Complex.normSq (p j) - ∑ j, h (μ j) * Complex.normSq ((T' *ᵥ p) j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  linarith

/-! ### The explicit contraction for a square certificate -/

lemma card_even_range : ∀ m : ℕ, ((range m).filter Even).card = (m + 1) / 2
  | 0 => rfl
  | m + 1 => by
    rw [Finset.range_add_one, Finset.filter_insert]
    have ih := card_even_range m
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      obtain ⟨k, rfl⟩ := h; omega
    · rw [ih]; rcases Nat.even_or_odd m with h' | ⟨k, rfl⟩
      · exact absurd h' h
      · omega

lemma card_even (m : ℕ) : (univ.filter (fun j : Fin m => Even j.val)).card = (m + 1) / 2 := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if Even i then 1 else 0),
    ← Finset.card_filter, card_even_range]

lemma prod_sign {m : ℕ} {lam : Fin m → ℝ} (hmono : StrictMono lam) (j : Fin m) :
    0 < (-1) ^ j.val * ∏ l ∈ univ.erase j, (lam l - lam j) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (univ.erase j) (· < j)]
  have hf : (univ.erase j).filter (· < j) = Finset.Iio j := by
    ext l; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, Finset.mem_Iio]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨⟨ne_of_lt h, trivial⟩, h⟩
  have e1 : ∏ l ∈ (univ.erase j).filter (· < j), (lam l - lam j) =
      (-1) ^ j.val * ∏ l ∈ (univ.erase j).filter (· < j), (lam j - lam l) := by
    rw [← Fin.card_Iio j, ← hf, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun l _ => by ring)
  have p1 : 0 < ∏ l ∈ (univ.erase j).filter (· < j), (lam j - lam l) :=
    Finset.prod_pos (fun l hl => by
      have := hmono (Finset.mem_filter.mp hl).2; linarith)
  have p2 : 0 < ∏ l ∈ (univ.erase j).filter (fun l => ¬ l < j), (lam l - lam j) :=
    Finset.prod_pos (fun l hl => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hl
      have hne := (Finset.mem_erase.mp h1).1
      have : j < l := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hne)
      have := hmono this; linarith)
  have hsq : ((-1 : ℝ) ^ j.val) * (-1) ^ j.val = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [e1]
  have e2 : ∀ a b c : ℝ, a * ((a * b) * c) = (a * a) * (b * c) := fun a b c => by ring
  rw [e2, hsq, one_mul]
  exact mul_pos p1 p2

lemma nw_eq {m : ℕ} (lam : Fin m → ℝ) (j : Fin m) :
    Lagrange.nodalWeight univ (fun j => -lam j) j = (∏ l ∈ univ.erase j, (lam l - lam j))⁻¹ := by
  rw [Lagrange.nodalWeight, Finset.prod_inv_distrib]
  congr 1; exact Finset.prod_congr rfl (fun l _ => by ring)

lemma nw_even {m : ℕ} {lam : Fin m → ℝ} (hmono : StrictMono lam) {j : Fin m} (hj : Even j.val) :
    0 < Lagrange.nodalWeight univ (fun j => -lam j) j := by
  have := prod_sign hmono j
  rw [hj.neg_one_pow, one_mul] at this
  rw [nw_eq]; exact inv_pos.mpr this

lemma nw_odd {m : ℕ} {lam : Fin m → ℝ} (hmono : StrictMono lam) {j : Fin m} (hj : ¬ Even j.val) :
    Lagrange.nodalWeight univ (fun j => -lam j) j < 0 := by
  have := prod_sign hmono j
  rw [(Nat.not_even_iff_odd.mp hj).neg_one_pow, neg_one_mul, neg_pos] at this
  rw [nw_eq]; exact inv_lt_zero.mpr this

section contraction
variable {m : ℕ}

/-- The even positions. -/
def Ev (m : ℕ) : Finset (Fin m) := univ.filter (fun j => Even j.val)

noncomputable def nwt (lam : Fin m → ℝ) (j : Fin m) : ℝ :=
  Lagrange.nodalWeight univ (fun j => -lam j) j

noncomputable def sg (lam : Fin m → ℝ) (j : Fin m) : ℝ := Real.sqrt (lam j / |nwt lam j|)

/-- The polynomial `S_v` of degree `< #(even positions)` with `S_v(-λ_j) = σ_j v_j`. -/
noncomputable def Sp (lam : Fin m → ℝ) (v : Fin m → ℝ) : ℝ[X] :=
  Lagrange.interpolate (Ev m) (fun j => -lam j) (fun j => sg lam j * v j)

/-- The contraction: `(T v)_o = S_v(-λ_o)/σ_o` at odd positions, `0` at even positions. -/
noncomputable def Tm (lam : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun o j => if Even o.val then 0 else
    if Even j.val then sg lam j * (Lagrange.basis (Ev m) (fun j => -lam j) j).eval (-lam o) /
      sg lam o else 0

variable {lam : Fin m → ℝ}

lemma nwt_ne (hmono : StrictMono lam) (j : Fin m) : nwt lam j ≠ 0 := by
  by_cases hj : Even j.val
  · exact (nw_even hmono hj).ne'
  · exact (nw_odd hmono hj).ne

lemma sg_pos (hmono : StrictMono lam) (hpos : ∀ j, 0 < lam j) (j : Fin m) : 0 < sg lam j :=
  Real.sqrt_pos.mpr (div_pos (hpos j) (abs_pos.mpr (nwt_ne hmono j)))

lemma sg_sq (hmono : StrictMono lam) (hpos : ∀ j, 0 < lam j) (j : Fin m) :
    sg lam j ^ 2 = lam j / |nwt lam j| :=
  Real.sq_sqrt (div_nonneg (hpos j).le (abs_nonneg _))

lemma inj_nd (hmono : StrictMono lam) : Set.InjOn (fun j => -lam j) (Ev m : Set (Fin m)) :=
  fun i _ j _ h => hmono.injective (neg_inj.mp h)

lemma Tm_mulVec (v : Fin m → ℝ) (o : Fin m) :
    (Tm lam *ᵥ v) o = if Even o.val then 0 else (Sp lam v).eval (-lam o) / sg lam o := by
  simp only [mulVec, dotProduct, Tm, of_apply]
  split_ifs with ho
  · simp
  · rw [Sp, Lagrange.interpolate_apply, eval_finsetSum, Finset.sum_div, Ev, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with hj
    · simp only [eval_mul, eval_C]; ring
    · simp

lemma Sp_node (hmono : StrictMono lam) (v : Fin m → ℝ) {j : Fin m} (hj : Even j.val) :
    (Sp lam v).eval (-lam j) = sg lam j * v j := by
  have := Lagrange.eval_interpolate_at_node (r := fun j => sg lam j * v j) (inj_nd hmono)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  simpa [Sp] using this

lemma cert_Sp (hmono : StrictMono lam) (hpos : ∀ j, 0 < lam j) (v : Fin m → ℝ) (j : Fin m) :
    cert lam ((Sp lam v) ^ 2) j = if Even j.val then v j ^ 2 else -((Tm lam *ᵥ v) j) ^ 2 := by
  have hs := sg_sq hmono hpos j
  have hsp := sg_pos hmono hpos j
  have hl := hpos j
  rw [cert, eval_pow, Tm_mulVec]
  split_ifs with hj
  · rw [Sp_node hmono v hj]
    have hw := nw_even hmono hj
    have habs : |nwt lam j| = Lagrange.nodalWeight univ (fun j => -lam j) j := abs_of_pos hw
    rw [nwt] at hs habs
    rw [mul_pow, hs, habs]
    field_simp
  · have hw := nw_odd hmono hj
    have habs : |nwt lam j| = -Lagrange.nodalWeight univ (fun j => -lam j) j := abs_of_neg hw
    rw [nwt] at hs habs
    rw [div_pow, hs, habs]
    field_simp

lemma Sp_sq_deg (hmono : StrictMono lam) (hm : 1 ≤ m) (v : Fin m → ℝ) :
    ((Sp lam v) ^ 2).degree < m := by
  have h1 : (Sp lam v).natDegree ≤ (Ev m).card - 1 :=
    natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ (inj_nd hmono))
  have hc : (Ev m).card = (m + 1) / 2 := card_even m
  refine degree_lt (d := 2 * ((Ev m).card - 1)) ?_ (by omega)
  calc ((Sp lam v) ^ 2).natDegree ≤ 2 * (Sp lam v).natDegree := natDegree_pow_le
    _ ≤ _ := by omega

lemma sum_cert_nonneg (hmono : StrictMono lam) (hpos : ∀ j, 0 < lam j) (P : ℝ[X])
    (hP : P.degree < m) (hnn : ∀ x, 0 ≤ x → 0 ≤ P.eval x) : 0 ≤ ∑ j, cert lam P j := by
  have h := G_cert lam hmono.injective hpos P hP (le_refl 0)
  have e : G lam (cert lam P) 0 = ∑ j, cert lam P j := by
    rw [G]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [zero_add, mul_div_assoc, div_self (hpos j).ne', mul_one]
  rw [← e, h]
  exact div_nonneg (hnn 0 le_rfl) (D_pos lam hpos le_rfl).le

lemma sum_cert_lam_nonneg (hmono : StrictMono lam) (hpos : ∀ j, 0 < lam j) (P : ℝ[X])
    (hP : P.degree < m) (hnn : ∀ x, 0 ≤ x → 0 ≤ P.eval x) :
    0 ≤ ∑ j, cert lam P j * lam j := by
  set a := cert lam P
  set Mb : ℝ := ∑ j, |a j| * lam j ^ 2
  have hMb : 0 ≤ Mb := Finset.sum_nonneg (fun j _ => by positivity)
  have hbound : ∀ c, 0 < c → -Mb / c ≤ ∑ j, a j * lam j := by
    intro c hc
    have hG := G_cert lam hmono.injective hpos P hP hc.le
    have h1 : 0 ≤ c * G lam a c := by
      rw [hG]; exact mul_nonneg hc.le (div_nonneg (hnn c hc.le) (D_pos lam hpos hc.le).le)
    have e : ∑ j, a j * lam j = c * G lam a c + ∑ j, a j * lam j ^ 2 / (c + lam j) := by
      rw [G, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have : c + lam j ≠ 0 := by have := hpos j; linarith
      field_simp
    have h2 : -Mb / c ≤ ∑ j, a j * lam j ^ 2 / (c + lam j) := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hl := hpos j
      have hcl : c ≤ c + lam j := by linarith
      have h3 : |a j| * lam j ^ 2 / (c + lam j) ≤ |a j| * lam j ^ 2 / c :=
        div_le_div_of_nonneg_left (by positivity) hc hcl
      have h4 : -(|a j| * lam j ^ 2 / (c + lam j)) ≤ a j * lam j ^ 2 / (c + lam j) := by
        rw [← neg_div, div_le_div_iff_of_pos_right (by linarith)]
        nlinarith [neg_abs_le (a j), sq_nonneg (lam j)]
      linarith
    linarith
  by_contra hneg
  push Not at hneg
  set δ := -∑ j, a j * lam j
  have hδ : 0 < δ := by simp only [δ]; linarith
  have := hbound ((Mb + 1) / δ) (by positivity)
  rw [div_div_eq_mul_div] at this
  have h5 : -Mb * δ / (Mb + 1) > -δ := by
    rw [gt_iff_lt, lt_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- Contractivity of `T` in `ℓ²` and in `ℓ²(λ)`, for real vectors. -/
lemma Tm_contr (hmono : StrictMono lam) (hpos : ∀ j, 0 < lam j) (hm : 1 ≤ m) (v : Fin m → ℝ) :
    ∑ j, ((Tm lam *ᵥ v) j) ^ 2 ≤ ∑ j, v j ^ 2 ∧
    ∑ j, lam j * ((Tm lam *ᵥ v) j) ^ 2 ≤ ∑ j, lam j * v j ^ 2 := by
  have hdeg := Sp_sq_deg hmono hm v
  have hnn : ∀ x, 0 ≤ x → 0 ≤ ((Sp lam v) ^ 2).eval x := fun x _ => by
    rw [eval_pow]; exact sq_nonneg _
  have h0 := sum_cert_nonneg hmono hpos _ hdeg hnn
  have h1 := sum_cert_lam_nonneg hmono hpos _ hdeg hnn
  have hpt : ∀ j, cert lam ((Sp lam v) ^ 2) j ≤ v j ^ 2 - ((Tm lam *ᵥ v) j) ^ 2 := by
    intro j
    rw [cert_Sp hmono hpos v j]
    split_ifs with hj
    · rw [Tm_mulVec, if_pos hj]; simp
    · nlinarith [sq_nonneg (v j)]
  constructor
  · have := Finset.sum_le_sum (fun j (_ : j ∈ univ) => hpt j)
    rw [Finset.sum_sub_distrib] at this; linarith
  · have := Finset.sum_le_sum (fun j (_ : j ∈ univ) =>
      mul_le_mul_of_nonneg_right (hpt j) (hpos j).le)
    simp only [sub_mul] at this
    rw [Finset.sum_sub_distrib] at this
    have e1 : ∑ j, v j ^ 2 * lam j = ∑ j, lam j * v j ^ 2 :=
      Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    have e2 : ∑ j, ((Tm lam *ᵥ v) j) ^ 2 * lam j = ∑ j, lam j * ((Tm lam *ᵥ v) j) ^ 2 :=
      Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    linarith

/-- The certificate vector. -/
noncomputable def xv (lam : Fin m → ℝ) (r : ℝ[X]) (j : Fin m) : ℝ :=
  if Even j.val then r.eval (-lam j) / sg lam j else 0

lemma cert_r (hmono : StrictMono lam) (hpos : ∀ j, 0 < lam j) (r : ℝ[X])
    (hr : 2 * r.natDegree + 1 ≤ m) (j : Fin m) :
    cert lam (r ^ 2) j = xv lam r j ^ 2 - ((Tm lam *ᵥ xv lam r) j) ^ 2 := by
  have hS : r = Sp lam (xv lam r) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ (inj_nd hmono) ?_ (fun i hi => ?_)
    · rw [show (Ev m).card = (m + 1) / 2 from card_even m]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega : r.natDegree < (m + 1) / 2))
    · have hi' : Even i.val := (Finset.mem_filter.mp hi).2
      simp only [xv, if_pos hi']
      rw [mul_div_cancel₀ _ (sg_pos hmono hpos i).ne']
  conv_lhs => rw [hS]
  rw [cert_Sp hmono hpos _ j]
  split_ifs with hj
  · rw [Tm_mulVec, if_pos hj]; ring
  · simp [xv, hj]

end contraction

lemma qf_rf_diag {ι : Type*} [Fintype ι] (α β : ℝ) (τ γ : ι → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    (lam : Fin N → ℝ) (hl : ∀ j, 0 < lam j) (v : Fin N → ℝ) :
    qf (cfc (rf α β τ γ) (diagonal (fun j => (lam j : ℂ)))) (fun j => (v j : ℂ)) =
      ∑ j, rf α β τ γ (lam j) * v j ^ 2 := by
  have hpos : ∀ k j, 0 < τ k + lam j := fun k j => by have := hτ k; have := hl j; linarith
  rw [qf, cfc_rf (diag_posDef lam hl) α β τ γ hτ, qf_rf]
  simp_rw [resolvent_diag_qf lam _ (hpos _) v, Complex.ofReal_re]
  have e1 : (star (fun j => (v j : ℂ)) ⬝ᵥ fun j => (v j : ℂ)).re = ∑ j, v j ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Complex.re_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have e2 : (star (fun j => (v j : ℂ)) ⬝ᵥ (diagonal (fun j => (lam j : ℂ)) *ᵥ
      fun j => (v j : ℂ))).re = ∑ j, lam j * v j ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [e1, e2]
  simp only [rf, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_comm (s := univ) (t := univ)
    (f := fun x y => γ y / (τ y + lam x) * v x ^ 2), add_assoc]
  congr 1
  congr 1
  · exact Finset.sum_congr rfl (fun j _ => by ring)
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)

lemma nsq_sum (z : Fin N → ℂ) : (star z ⬝ᵥ z).re = ∑ j, Complex.normSq (z j) := by
  rw [nsq_eq]; simp [Complex.sq_norm]

lemma qf_diag (lam : Fin N → ℝ) (z : Fin N → ℂ) :
    qf (diagonal (fun j => (lam j : ℂ))) z = ∑ j, lam j * Complex.normSq (z j) := by
  have e : diagonal (fun j => (lam j : ℂ)) = cj 1 (fun j => (lam j : ℂ)) := by simp [cj]
  rw [e, qf_cj]; simp

/-- **A square certificate excludes membership in `C_m` defined by (1.1).** For a function in
resolvent form, increasing positive points `λ` and a polynomial `r` with `2 deg r + 1 ≤ m`: if
`Σ_j cert(r²)_j f(λ_j) < 0` then `f ∉ C_m`. The witness is `A = diag(λ)` and the explicit
contraction `T = Tm λ`. -/
theorem not_C'_of {ι : Type*} [Fintype ι] {m : ℕ} (α β : ℝ) (τ γ : ι → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    (lam : Fin m → ℝ) (hmono : StrictMono lam) (hpos : ∀ j, 0 < lam j) (r : ℝ[X])
    (hr : 2 * r.natDegree + 1 ≤ m)
    (hneg : ∑ j, cert lam (r ^ 2) j * rf α β τ γ (lam j) < 0) : ¬ C' m (rf α β τ γ) := by
  rintro ⟨hfp, h11⟩
  have hm : 1 ≤ m := by omega
  set A := diagonal (fun j => (lam j : ℂ))
  have hA : A.PosDef := diag_posDef lam hpos
  set Tc : Matrix (Fin m) (Fin m) ℂ := (Tm lam).map (fun x => (x : ℂ))
  have hre : ∀ w : Fin m → ℂ, ∀ i, ((Tc *ᵥ w) i).re = (Tm lam *ᵥ (fun j => (w j).re)) i := by
    intro w i
    simp only [Tc, mulVec, dotProduct, map_apply, Complex.re_sum, Complex.re_ofReal_mul]
  have him : ∀ w : Fin m → ℂ, ∀ i, ((Tc *ᵥ w) i).im = (Tm lam *ᵥ (fun j => (w j).im)) i := by
    intro w i
    simp only [Tc, mulVec, dotProduct, map_apply, Complex.im_sum, Complex.im_ofReal_mul]
  have hns : ∀ w : Fin m → ℂ, ∀ (d : Fin m → ℝ), ∑ j, d j * Complex.normSq ((Tc *ᵥ w) j) =
      ∑ j, d j * ((Tm lam *ᵥ (fun j => (w j).re)) j) ^ 2 +
        ∑ j, d j * ((Tm lam *ᵥ (fun j => (w j).im)) j) ^ 2 := by
    intro w d
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.normSq_apply, hre, him]; ring
  have hns' : ∀ w : Fin m → ℂ, ∀ (d : Fin m → ℝ), ∑ j, d j * Complex.normSq (w j) =
      ∑ j, d j * (w j).re ^ 2 + ∑ j, d j * (w j).im ^ 2 := by
    intro w d
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.normSq_apply]; ring
  have h1 : ‖Tc‖ ≤ 1 := by
    refine (opNorm_le_iff' Tc zero_le_one).2 (fun w => ?_)
    rw [nsq_sum, nsq_sum, one_pow, one_mul]
    have a1 := hns w (fun _ => 1)
    have a2 := hns' w (fun _ => 1)
    simp only [one_mul] at a1 a2
    rw [a1, a2]
    have := (Tm_contr hmono hpos hm (fun j => (w j).re)).1
    have := (Tm_contr hmono hpos hm (fun j => (w j).im)).1
    linarith
  have h2 : ‖cfc Real.sqrt A * Tc * (cfc Real.sqrt A)⁻¹‖ ≤ 1 := by
    refine (wnorm_le_iff hA Tc zero_le_one).2 (fun w => ?_)
    rw [qf_diag, qf_diag, one_pow, one_mul, hns w lam, hns' w lam]
    have := (Tm_contr hmono hpos hm (fun j => (w j).re)).2
    have := (Tm_contr hmono hpos hm (fun j => (w j).im)).2
    linarith
  have h4 := (h11 A Tc hA).trans (max_le h1 h2)
  have h5 := (wnorm_le_iff (cfc_posDef hA hfp) Tc zero_le_one).1 h4 (fun j => (xv lam r j : ℂ))
  have hmv : Tc *ᵥ (fun j => (xv lam r j : ℂ)) = fun i => ((Tm lam *ᵥ xv lam r) i : ℂ) := by
    funext i
    simp only [Tc, mulVec, dotProduct, map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hmv, qf_rf_diag α β τ γ hτ lam hpos, qf_rf_diag α β τ γ hτ lam hpos, one_pow, one_mul] at h5
  have e : ∑ j, cert lam (r ^ 2) j * rf α β τ γ (lam j) =
      ∑ j, rf α β τ γ (lam j) * xv lam r j ^ 2 -
        ∑ j, rf α β τ γ (lam j) * ((Tm lam *ᵥ xv lam r) j) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [cert_r hmono hpos r hr j]; ring
  linarith

/-! ### Conjecture 3.4 with `C_m` defined by (1.1) -/

lemma nodes_mono (m : ℕ) : StrictMono (nodes m) := by
  intro i j h; simp only [nodes]; exact_mod_cast Nat.add_lt_add_right h 1

lemma Pl_sq {k : ℕ} (t : Fin k → ℝ) : Pl t ^ 2 = Psq t := by
  simp only [Pl, Psq, Finset.prod_pow]

lemma not_C'_b (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ¬ C' (2 * n + 1) (rf (0 + n - ε) 0 (τb n) (γb n ε)) := by
  set lam := nodes (2 * n + 1)
  set t : Fin n → ℝ := nodes n
  have hdeg : (Psq t).degree < ((2 * n + 1 : ℕ) : WithBot ℕ) :=
    degree_lt (natDegree_Psq t) (Nat.lt_succ_self _)
  have hG : ∀ c, 0 ≤ c → G lam (cert lam (Psq t)) c = (Psq t).eval c / D lam c :=
    fun c hc => G_cert lam (nodes_inj _) (nodes_pos _) _ hdeg hc
  refine not_C'_of _ _ _ _ (fun k => (τb_pos n k).le) lam (nodes_mono _) (nodes_pos _) (Pl t)
    (by rw [natDegree_Pl_eq]) ?_
  rw [Pl_sq]
  rw [pair_b n ε 0 _ _ (nodes_pos _)]
  have h1 : ∀ i : Fin n, G lam (cert lam (Psq t)) ((i : ℝ) + 1) = 0 := by
    intro i
    rw [hG _ (by positivity)]
    have : (Psq t).eval ((i : ℝ) + 1) = 0 := Psq_root t i
    rw [this, zero_div]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_const_zero, zero_mul, zero_add,
    zero_sub, hG _ (by norm_num), neg_lt_zero]
  refine mul_pos hε (div_pos (Psq_pos _ _ (fun i => ?_)) (D_pos _ (nodes_pos _) (by norm_num)))
  simp only [t, nodes]
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  intro h; linarith

theorem gap_C'_even_odd (n : ℕ) (hn : 1 ≤ n) : ∃ f, C' (2 * n) f ∧ ¬ C' (2 * n + 1) f := by
  obtain ⟨Kc, hK0, hK⟩ := compact_bound (2 * n - 1) n (nodes n) (fun i => (nodes_pos n i).le)
    (1 / 2) (fun P hP hpos hz => H_roots n false (2 * n - 1) (by simp; omega) P hP hpos hz
      (by simp))
  set M := Kc * ((n : ℝ) / (1 / 2)) ^ (2 * n)
  have hM := M_pos hK0 n (2 * n) hn
  set ε := min (1 / M) (1 / 4) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  have hεM : ε * M ≤ 1 := by
    have := min_le_left (1 / M) (1 / 4)
    calc ε * M ≤ 1 / M * M := mul_le_mul_of_nonneg_right this hM.le
      _ = 1 := one_div_mul_cancel hM.ne'
  refine ⟨_, C_imp_C' _ _ ?_, not_C'_b n hε⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine C_of _ (fun x hx => ?_) (by omega) (fun lam hinj hpos a hadm => ?_)
  · rw [eval_b n ε 0 hx]
    have h1 := sum_ge_first n hn hx
    have h2 := half_le x hx
    have h3 : 0 < x / (1 + x) := by positivity
    have h4 : 0 ≤ x / (1 / 2 + x) := by positivity
    nlinarith
  · have hG := G_of_adm lam a hpos hadm
    have hb := key_bound (m := 2 * n) (nodes n) (fun i => (nodes_pos n i).le) (R := n)
      (s := 1 / 2) (nodes_le n) (by norm_num) (by linarith) Kc hK0 hK lam a hpos hG
    rw [pair_b n ε 0 lam a hpos]
    have hS : 0 ≤ ∑ i : Fin n, G lam a ((i : ℝ) + 1) :=
      Finset.sum_nonneg (fun i _ => hG _ (by positivity))
    have e : ∑ i, G lam a (nodes n i) = ∑ i : Fin n, G lam a ((i : ℝ) + 1) := rfl
    rw [e] at hb
    have : ε * G lam a (1 / 2) ≤ ∑ i : Fin n, G lam a ((i : ℝ) + 1) := by
      calc ε * G lam a (1 / 2) ≤ ε * (M * ∑ i : Fin n, G lam a ((i : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hb hε.le
        _ = (ε * M) * ∑ i : Fin n, G lam a ((i : ℝ) + 1) := by ring
        _ ≤ 1 * ∑ i : Fin n, G lam a ((i : ℝ) + 1) := mul_le_mul_of_nonneg_right hεM hS
        _ = _ := one_mul _
    linarith

theorem gap_P_C'_odd (n : ℕ) (hn : 1 ≤ n) : ∃ f, C' (2 * n + 1) f ∧ ¬ P0n (n + 1) f := by
  obtain ⟨f, h1, h2⟩ := gap_P_C_odd n hn
  exact ⟨f, C_imp_C' _ _ h1, h2⟩

theorem gap_C'_P (n : ℕ) : ∃ f, P0n (n + 1) f ∧ ¬ C' (2 * (n + 1)) f := by
  set β := 1 / Sc n
  have hS := Sc_ge n
  have hβ : 0 < β := by positivity
  have hβ1 : β < 1 := by rw [div_lt_one (by linarith)]; linarith
  set f := rf (n - β) 1 (τa n) (γa n β)
  have hpair : ∀ {m : ℕ} (lam a : Fin m → ℝ), (∀ j, 0 < lam j) →
      ∑ j, a j * f (lam j) = ∑ j, a j * lam j - β * G lam a 1 + ∑ i, G lam a (bn n i) := by
    intro m lam a hpos
    rw [pair_rf lam a hpos _ _ _ _ (τa_pos n), sum_a, sum_a0]; ring
  refine ⟨f, ⟨fun x hx => ?_, fun A B hA hAB => ?_⟩, ?_⟩
  · show 0 < rf (n - β) 1 (τa n) (γa n β) x
    rw [rf_eform _ _ _ _ (τa_pos n) hx, sum_a n β (fun t => x / (t + x)), sum_a0]
    have h1 : 0 ≤ ∑ i, x / (bn n i + x) := Finset.sum_nonneg (fun i _ => by
      have := bn_ge n i; positivity)
    have h2 : x / (1 + x) ≤ x := div_le_self hx.le (by linarith)
    have h3 : 0 ≤ x / (1 + x) := by positivity
    nlinarith
  · exact mono (n - β) 1 (τa n) (γa n β) (fun k => (τa_pos n k).le) (pform n) hA hAB
  · set lam := nodes (2 * (n + 1))
    set P := Psq (bn n)
    have hdeg : P.degree < ((2 * (n + 1) : ℕ) : WithBot ℕ) :=
      degree_lt (natDegree_Psq (bn n)) (by omega)
    have hG : ∀ c, 0 ≤ c → G lam (cert lam P) c = P.eval c / D lam c :=
      fun c hc => G_cert lam (nodes_inj _) (nodes_pos _) _ hdeg hc
    refine not_C'_of _ _ _ _ (fun k => (τa_pos n k).le) lam (nodes_mono _) (nodes_pos _)
      (Pl (bn n)) (by rw [natDegree_Pl_eq]; omega) ?_
    rw [Pl_sq]
    show ∑ j, cert lam P j * f (lam j) < 0
    rw [hpair lam _ (nodes_pos _),
      lin_cert lam (nodes_inj _) (nodes_pos _) P (by have : P.natDegree ≤ 2 * n := natDegree_Psq (bn n); omega)]
    have h1 : ∀ i, G lam (cert lam P) (bn n i) = 0 := by
      intro i
      rw [hG _ (by have := bn_ge n i; linarith), Psq_root, zero_div]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_const_zero, add_zero, zero_sub,
      hG _ zero_le_one, neg_lt_zero]
    refine mul_pos hβ (div_pos (Psq_pos _ _ (fun i => ?_)) (D_pos _ (nodes_pos _) zero_le_one))
    have := bn_ge n i; intro h; linarith

/-- **Conjecture 3.4 of Ameur–Kaijser–Silvestrov, with `C_m` defined by the interpolation
inequality (1.1)**: `P⁰_{n+1} ⊊ C_{2n+1} ⊊ C_{2n} ⊊ P⁰_n` are all proper, for every `n ≥ 1`. -/
theorem conjecture_3_4' (n : ℕ) (hn : 1 ≤ n) :
    (∃ f, C' (2 * n + 1) f ∧ ¬ P0n (n + 1) f) ∧
    (∃ f, C' (2 * n) f ∧ ¬ C' (2 * n + 1) f) ∧
    (∃ f, P0n n f ∧ ¬ C' (2 * n) f) := by
  refine ⟨gap_P_C'_odd n hn, gap_C'_even_odd n hn, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact gap_C'_P k

end AKS

end part18

#print axioms AKS.conjecture_3_4'
#print axioms AKS.C_imp_C'