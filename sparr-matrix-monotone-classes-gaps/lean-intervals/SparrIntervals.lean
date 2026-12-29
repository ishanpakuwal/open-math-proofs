import Mathlib

/-! Sparr's classes on bounded intervals `[0,a)` and `(0,a)` (Osaka–Silvestrov–Tomiyama,
Math. Scand. 100 (2007), Definition 5.1): both gaps, `Sparr.interval_gaps`.
Parts 1-16 are copied from SparrClasses.lean. AI-assisted proof (Claude). -/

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

section part14

/-! Sparr's classes `M_n` (Math. Scand. 47 (1980)): the gap `M_n \ P_{n+1} ≠ ∅`. -/

open Polynomial Finset Set
open scoped ComplexOrder

namespace Sparr
open SP AKS

/-- The extreme Pick functions `k_t(λ) = (tλ - 1)/(t + λ)`; `t = 0` gives `-1/λ`. -/
noncomputable def k (t x : ℝ) : ℝ := (t * x - 1) / (t + x)

/-- Sparr's class `M_n`: for `2n` positive points and real `a` with `Σ a_j = 0`,
if `Σ a_j k_t(λ_j) ≥ 0` for all `t > 0`, then `Σ a_j h(λ_j) ≥ 0`. -/
def M (n : ℕ) (h : ℝ → ℝ) : Prop :=
  ∀ lam : Fin (2 * n) → ℝ, (∀ j, 0 < lam j) → ∀ a : Fin (2 * n) → ℝ, ∑ j, a j = 0 →
    (∀ t, 0 < t → 0 ≤ ∑ j, a j * k t (lam j)) → 0 ≤ ∑ j, a j * h (lam j)

/-- Matrix monotone functions of order `n` on `(0,∞)`: `A` positive definite and `A ≤ B`
imply `h(A) ≤ h(B)`. -/
def P (n : ℕ) (h : ℝ → ℝ) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) ℂ, A.PosDef → (B - A).PosSemidef →
    (cfc h B - cfc h A).PosSemidef

/-- `H(t) = -Σ a_j/(t + λ_j)`. -/
noncomputable def H {m : ℕ} (lam a : Fin m → ℝ) (t : ℝ) : ℝ := -∑ j, a j / (t + lam j)

lemma pair_k {m : ℕ} (lam a : Fin m → ℝ) (hpos : ∀ j, 0 < lam j) (ha : ∑ j, a j = 0)
    {t : ℝ} (ht : 0 ≤ t) : ∑ j, a j * k t (lam j) = (1 + t ^ 2) * H lam a t := by
  have e : ∀ j, a j * k t (lam j) = t * a j - (1 + t ^ 2) * (a j / (t + lam j)) := by
    intro j
    have := hpos j
    have : t + lam j ≠ 0 := by linarith
    unfold k; field_simp; ring
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ha, H]
  ring

lemma pair_h {m : ℕ} {ι : Type*} [Fintype ι] (lam a : Fin m → ℝ) (τ γ : ι → ℝ) :
    ∑ j, a j * rf 0 0 τ γ (lam j) = -∑ k, γ k * H lam a (τ k) := by
  simp only [rf, zero_mul, zero_add, H, Finset.mul_sum, mul_neg, neg_neg]
  rw [Finset.sum_comm (s := (univ : Finset (Fin m))) (t := (univ : Finset ι))]
  rw [Finset.sum_neg_distrib, neg_neg]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma H_mul_D {m : ℕ} (lam a : Fin m → ℝ) (hpos : ∀ j, 0 < lam j) {u : ℝ} (hu : 0 ≤ u) :
    (qpoly lam (fun j => -a j)).eval u = H lam a u * D lam u := by
  rw [eval_qpoly _ _ u (fun l => by have := hpos l; linarith), H, D, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma natDegree_qpoly_sum0 {N : ℕ} (hN : 1 ≤ N) (μ z : Fin N → ℝ) (hz : ∑ j, z j = 0) :
    (qpoly μ z).natDegree ≤ N - 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have h1 := natDegree_qpoly_le μ z
  rcases Nat.lt_or_ge (N - 1) m with h | h
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 h)
  · have : m = N - 1 := by
      have : N - 2 < m := hm
      omega
    rw [this, coeff_qpoly, hz]

/-- The compactness bound, for a general positive function represented by a polynomial. -/
lemma key_bound' {m k : ℕ} (r : Fin k → ℝ) (hr0 : ∀ i, 0 ≤ r i) {R s : ℝ} (hrR : ∀ i, r i ≤ R)
    (hs : 0 < s) (hsR : s ≤ R) (d : ℕ) (Kc : ℝ) (hK0 : 0 < Kc)
    (hK : ∀ P : ℝ[X], P.natDegree ≤ d → (∀ x, 0 < x → 0 ≤ P.eval x) →
      P.eval s ≤ Kc * ∑ i, P.eval (r i))
    (lam : Fin m → ℝ) (hpos : ∀ j, 0 < lam j) (Φ : ℝ → ℝ) (Q : ℝ[X]) (hQd : Q.natDegree ≤ d)
    (hQ : ∀ u, 0 ≤ u → Q.eval u = Φ u * D lam u) (hΦ : ∀ u, 0 < u → 0 ≤ Φ u)
    (hΦr : ∀ i, 0 ≤ Φ (r i)) :
    Φ s ≤ Kc * (R / s) ^ m * ∑ i, Φ (r i) := by
  have hQ' := hK Q hQd (fun x hx => by
    rw [hQ x hx.le]
    exact mul_nonneg (hΦ x hx) (D_pos lam hpos hx.le).le)
  rw [hQ s hs.le] at hQ'
  have er : ∑ i, Q.eval (r i) = ∑ i, Φ (r i) * D lam (r i) :=
    Finset.sum_congr rfl (fun i _ => hQ _ (hr0 i))
  rw [er] at hQ'
  have hDs := D_pos lam hpos hs.le
  have h2 : ∑ i, Φ (r i) * D lam (r i) ≤ ∑ i, Φ (r i) * ((R / s) ^ m * D lam s) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (D_ratio lam hpos (hr0 i) (hrR i) hs hsR) (hΦr i))
  rw [← Finset.sum_mul] at h2
  have h3 : Φ s * D lam s ≤ (Kc * (R / s) ^ m * ∑ i, Φ (r i)) * D lam s := by
    calc Φ s * D lam s ≤ Kc * ∑ i, Φ (r i) * D lam (r i) := hQ'
      _ ≤ Kc * ((∑ i, Φ (r i)) * ((R / s) ^ m * D lam s)) :=
          mul_le_mul_of_nonneg_left h2 hK0.le
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 hDs

lemma sum_bγ (n : ℕ) (ε : ℝ) (Φ : ℝ → ℝ) :
    ∑ k, γb n ε k * Φ (τb n k) = ε / 2 * Φ (1 / 2) - ∑ i : Fin n, ((i : ℝ) + 1) * Φ ((i : ℝ) + 1) := by
  have := sum_b n ε (fun t => t * Φ t)
  have e : ∀ k, γb n ε k / τb n k * (τb n k * Φ (τb n k)) = γb n ε k * Φ (τb n k) := by
    intro k; have := (τb_pos n k).ne'; field_simp
  simp only [e] at this
  rw [this]; ring

/-- Non-monotonicity of order `n + 1` for the `τb`/`γb` functions. -/
lemma not_P_b (n : ℕ) (α : ℝ) {ε : ℝ} (hε : 0 < ε) : ¬ P (n + 1) (rf α 0 (τb n) (γb n ε)) := by
  intro hP
  set μ := nodes (n + 1)
  set Q := Pl (nodes n)
  have hdeg : Q.degree < ((n + 1 : ℕ) : WithBot ℕ) :=
    degree_lt (natDegree_Pl _) (Nat.lt_succ_self _)
  set v : Fin (n + 1) → ℝ := fun j =>
    Q.eval (-μ j) * Lagrange.nodalWeight univ (fun j => -μ j) j
  have hres : ∀ k, ∑ j, v j / (τb n k + μ j) = Q.eval (τb n k) / D μ (τb n k) :=
    fun k => res μ (nodes_inj _) (nodes_pos _) Q hdeg (τb_pos n k).le
  obtain ⟨hA, hAB, hnot⟩ := not_mono (N := n + 1) α 0 (τb n) (γb n ε)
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

/-- **Theorem A**: `M_n \ P_{n+1} ≠ ∅` for every `n ≥ 1`. -/
theorem M_not_P (n : ℕ) (hn : 1 ≤ n) : ∃ h, M n h ∧ ¬ P (n + 1) h := by
  obtain ⟨Kc, hK0, hK⟩ := compact_bound (2 * n - 2) n (nodes n) (fun i => (nodes_pos n i).le)
    (1 / 2) (fun P hP hpos hz => H_roots n false (2 * n - 2) (by simp; omega) P hP hpos hz
      (by simp))
  set Mc := Kc * ((n : ℝ) / (1 / 2)) ^ (2 * n)
  have hM := M_pos hK0 n (2 * n) hn
  set ε := min (1 / Mc) (1 / 4) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεM : ε * Mc ≤ 1 := by
    have := min_le_left (1 / Mc) (1 / 4)
    calc ε * Mc ≤ 1 / Mc * Mc := mul_le_mul_of_nonneg_right this hM.le
      _ = 1 := one_div_mul_cancel hM.ne'
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨rf 0 0 (τb n) (γb n ε), fun lam hpos a ha hadm => ?_, not_P_b n 0 hε⟩
  have hH : ∀ t, 0 < t → 0 ≤ H lam a t := fun t ht => by
    have := hadm t ht
    rw [pair_k lam a hpos ha ht.le] at this
    exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 1 + t ^ 2)).mp this
  have ha' : ∑ j, (fun j => -a j) j = 0 := by simp [Finset.sum_neg_distrib, ha]
  have hb := key_bound' (m := 2 * n) (nodes n) (fun i => (nodes_pos n i).le) (R := n)
    (s := 1 / 2) (nodes_le n) (by norm_num) (by linarith) (2 * n - 2) Kc hK0 hK lam hpos
    (H lam a) _ (natDegree_qpoly_sum0 (by omega) lam _ ha') (fun u hu => H_mul_D lam a hpos hu)
    hH (fun i => hH _ (nodes_pos n i))
  have e : ∑ i, H lam a (nodes n i) = ∑ i : Fin n, H lam a ((i : ℝ) + 1) := rfl
  rw [e] at hb
  rw [pair_h, sum_bγ]
  have hS : 0 ≤ ∑ i : Fin n, H lam a ((i : ℝ) + 1) :=
    Finset.sum_nonneg (fun i _ => hH _ (by positivity))
  have hS2 : ∑ i : Fin n, H lam a ((i : ℝ) + 1) ≤ ∑ i : Fin n, ((i : ℝ) + 1) * H lam a ((i : ℝ) + 1) :=
    Finset.sum_le_sum (fun i _ => by
      have h1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg _; linarith
      have h2 := hH ((i : ℝ) + 1) (by positivity)
      nlinarith)
  have h3 : ε * H lam a (1 / 2) ≤ ∑ i : Fin n, H lam a ((i : ℝ) + 1) := by
    calc ε * H lam a (1 / 2) ≤ ε * (Mc * ∑ i : Fin n, H lam a ((i : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hb hε.le
      _ = (ε * Mc) * ∑ i : Fin n, H lam a ((i : ℝ) + 1) := by ring
      _ ≤ 1 * ∑ i : Fin n, H lam a ((i : ℝ) + 1) := mul_le_mul_of_nonneg_right hεM hS
      _ = _ := one_mul _
  have h4 := hH (1 / 2) (by norm_num)
  nlinarith

end Sparr

end part14

section part15

/-! Sparr's classes: the gap `P_n \ M_n ≠ ∅` for `n ≥ 2` (stated for `n + 2`). -/

open Polynomial Finset Set
open scoped ComplexOrder

namespace Sparr
open SP AKS

/-- Nodes `0, 4, 8, …`. -/
noncomputable def yk (N : ℕ) : Fin N → ℝ := fun k => 4 * (k : ℝ)

lemma yk_inj (N : ℕ) : Function.Injective (yk N) := by
  intro i j h; simp only [yk, mul_eq_mul_left_iff, Nat.cast_inj] at h
  rcases h with h | h; exact Fin.ext h; norm_num at h

lemma yk_nonneg (N : ℕ) (k : Fin N) : 0 ≤ yk N k := by simp only [yk]; positivity

lemma yk_ne_one (N : ℕ) (k : Fin N) : yk N k ≠ 1 := by
  simp only [yk]; intro h
  rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
  · rw [h0] at h; norm_num at h
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
    linarith

noncomputable def Py (N : ℕ) : ℝ := ∏ j, (1 - yk N j)
noncomputable def Lk (N : ℕ) (k : Fin N) : ℝ :=
  Py N * Lagrange.nodalWeight univ (yk N) k / (1 - yk N k)

lemma Lk_ne (N : ℕ) (k : Fin N) : Lk N k ≠ 0 := by
  unfold Lk Py
  have h1 : ∀ j, 1 - yk N j ≠ 0 := fun j => sub_ne_zero.mpr (yk_ne_one N j).symm
  refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => h1 j))
    (Lagrange.nodalWeight_ne_zero (fun a _ b _ h => yk_inj N h) (mem_univ k))) (h1 k)

lemma interpB (N : ℕ) (μ : Fin N → ℝ) (hμ : ∀ j, 0 < μ j) (y : Fin N → ℝ) :
    (∑ j, y j / (1 + μ j)) * D μ 1 =
      ∑ k, Lk N k * ((∑ j, y j / (yk N k + μ j)) * D μ (yk N k)) := by
  set q := qpoly μ y
  have hq : ∀ c : ℝ, 0 ≤ c → q.eval c = (∑ j, y j / (c + μ j)) * D μ c := fun c hc =>
    eval_qpoly μ y c (fun l => by have := hμ l; linarith)
  have hdeg : q.degree < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      have : q = 0 := by simp [q, qpoly]
      rw [this, degree_zero]; exact WithBot.bot_lt_coe _
    · exact degree_lt (natDegree_qpoly_le μ y) (by omega)
  have hpf := pf (yk N) (yk_inj N) q hdeg 1 (fun k => (yk_ne_one N k).symm)
  rw [← hq 1 zero_le_one, hpf]
  have e2 : ∀ k, (∑ j, y j / (yk N k + μ j)) * D μ (yk N k) = q.eval (yk N k) :=
    fun k => (hq _ (yk_nonneg N k)).symm
  simp only [e2, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Lk, Py]; ring

lemma D_ratio2 {N : ℕ} (μ : Fin N → ℝ) (hμ : ∀ j, 0 < μ j) {y : ℝ} (hy : 0 ≤ y) :
    D μ y ≤ (y + 1) ^ N * D μ 1 := by
  have e : (y + 1) ^ N * D μ 1 = ∏ j, ((y + 1) * (1 + μ j)) := by
    rw [D, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, D]
  refine Finset.prod_le_prod₀ (fun j _ => by have := hμ j; linarith) (fun j _ => ?_)
  have := hμ j; nlinarith

noncomputable def βB (N : ℕ) [NeZero N] : ℝ := 1 / (2 * Lk N 1 ^ 2 * 4 ^ (2 * N))
noncomputable def TB (N : ℕ) : ℝ := ∑ k, Lk N k ^ 2 * (yk N k + 1) ^ (2 * N)
noncomputable def WB (N : ℕ) [NeZero N] : ℝ := 2 * βB N * TB N + 1
noncomputable def eB (N : ℕ) [NeZero N] (k : Fin N) : ℝ := if k = 1 then 1 else WB N

lemma βB_pos (N : ℕ) [NeZero N] : 0 < βB N := by
  unfold βB
  have h : 0 < Lk N 1 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (Lk_ne N 1)))
  positivity

lemma TB_nonneg (N : ℕ) : 0 ≤ TB N :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg (by
    have := yk_nonneg N k; linarith) _))

lemma WB_pos (N : ℕ) [NeZero N] : 0 < WB N := by
  unfold WB; have := βB_pos N; have := TB_nonneg N; positivity

lemma eB_pos (N : ℕ) [NeZero N] (k : Fin N) : 0 < eB N k := by
  unfold eB; split_ifs; exact one_pos; exact WB_pos N

lemma yk_one (n : ℕ) : yk (n + 2) 1 = 4 := by simp [yk]

/-- The scalar inequality behind `h ∈ P_N`. -/
lemma real_formB (n : ℕ) (μ : Fin (n + 2) → ℝ) (hμ : ∀ j, 0 < μ j) (y : Fin (n + 2) → ℝ) :
    βB (n + 2) * (∑ j, y j / (1 + μ j)) ^ 2 ≤
      ∑ k, eB (n + 2) k * (∑ j, y j / (yk (n + 2) k + μ j)) ^ 2 := by
  set X := ∑ j, y j / (1 + μ j)
  set Y : Fin (n + 2) → ℝ := fun k => ∑ j, y j / (yk (n + 2) k + μ j)
  set D1 := D μ 1
  have hD1 : 1 ≤ D1 := D_one_ge μ hμ
  have hD1p : 0 < D1 := by linarith
  set ρ : Fin (n + 2) → ℝ := fun k => D μ (yk (n + 2) k) / D1
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k => div_nonneg (D_pos μ hμ (yk_nonneg (n + 2) k)).le hD1p.le
  have hρ : ∀ k, ρ k ≤ (yk (n + 2) k + 1) ^ (n + 2) := fun k =>
    (div_le_iff₀ hD1p).mpr (D_ratio2 μ hμ (yk_nonneg (n + 2) k))
  have hρ1 : ρ 1 ≤ 4 ^ (n + 2) := by
    have h := D_ratio μ hμ (r := yk (n + 2) 1) (s := 1) (R := 4) (yk_nonneg (n + 2) 1)
      (by rw [yk_one]) one_pos (by norm_num)
    rw [div_one] at h
    exact (div_le_iff₀ hD1p).mpr h
  have hX : X = ∑ k, (Lk (n + 2) k * ρ k) * Y k := by
    have h := interpB (n + 2) μ hμ y
    have e : X = ((∑ j, y j / (1 + μ j)) * D μ 1) / D1 := by
      rw [mul_div_assoc, div_self hD1p.ne', mul_one]
    rw [e, h, Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [ρ, Y]; ring
  have he := eB_pos (n + 2)
  set F : Fin (n + 2) → ℝ := fun k => Lk (n + 2) k * ρ k / Real.sqrt (eB (n + 2) k)
  set Gg : Fin (n + 2) → ℝ := fun k => Real.sqrt (eB (n + 2) k) * Y k
  have hsq : ∀ k, Real.sqrt (eB (n + 2) k) ≠ 0 := fun k => (Real.sqrt_pos.mpr (he k)).ne'
  have hFG : X = ∑ k, F k * Gg k := by
    rw [hX]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have h := hsq k
    simp only [F, Gg]
    calc Lk (n + 2) k * ρ k * Y k = Lk (n + 2) k * ρ k * Y k * (√(eB (n + 2) k) / √(eB (n + 2) k)) := by
          rw [div_self h, mul_one]
      _ = _ := by ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq univ F Gg
  rw [← hFG] at hCS
  have hG2 : ∑ k, Gg k ^ 2 = ∑ k, eB (n + 2) k * Y k ^ 2 :=
    Finset.sum_congr rfl (fun k _ => by simp only [Gg]; rw [mul_pow, Real.sq_sqrt (he k).le])
  have hF2 : βB (n + 2) * ∑ k, F k ^ 2 ≤ 1 := by
    have hFk : ∀ k, F k ^ 2 = Lk (n + 2) k ^ 2 * ρ k ^ 2 / eB (n + 2) k := fun k => by
      simp only [F]; rw [div_pow, Real.sq_sqrt (he k).le, mul_pow]
    rw [← Finset.add_sum_erase _ _ (mem_univ (1 : Fin (n + 2)))]
    have h1 : F 1 ^ 2 ≤ Lk (n + 2) 1 ^ 2 * 4 ^ (2 * (n + 2)) := by
      rw [hFk, eB, ite_eq_left_iff.mpr (fun h => absurd rfl h), div_one, pow_mul']
      have : ρ 1 ^ 2 ≤ (4 ^ (n + 2)) ^ 2 := pow_le_pow_left₀ (hρ0 1) hρ1 2
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    have h2 : ∑ k ∈ univ.erase 1, F k ^ 2 ≤ TB (n + 2) / WB (n + 2) := by
      rw [TB, Finset.sum_div]
      calc ∑ k ∈ univ.erase 1, F k ^ 2
          ≤ ∑ k ∈ univ.erase 1, Lk (n + 2) k ^ 2 * (yk (n + 2) k + 1) ^ (2 * (n + 2)) / WB (n + 2) :=
            Finset.sum_le_sum (fun k hk => by
              rw [hFk, eB, if_neg (Finset.ne_of_mem_erase hk)]
              refine div_le_div_of_nonneg_right ?_ (WB_pos (n + 2)).le
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              rw [pow_mul']
              exact pow_le_pow_left₀ (hρ0 k) (hρ k) 2)
        _ ≤ ∑ k, Lk (n + 2) k ^ 2 * (yk (n + 2) k + 1) ^ (2 * (n + 2)) / WB (n + 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun k _ _ => div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by
                have := yk_nonneg (n + 2) k; linarith) _)) (WB_pos (n + 2)).le)
    have hb := βB_pos (n + 2)
    have h3 : βB (n + 2) * (Lk (n + 2) 1 ^ 2 * 4 ^ (2 * (n + 2))) = 1 / 2 := by
      unfold βB; have := Lk_ne (n + 2) 1; field_simp
    have h4 : βB (n + 2) * (TB (n + 2) / WB (n + 2)) ≤ 1 / 2 := by
      have hW := WB_pos (n + 2)
      rw [mul_div_assoc', div_le_iff₀ hW]
      unfold WB; nlinarith [TB_nonneg (n + 2)]
    calc βB (n + 2) * (F 1 ^ 2 + ∑ k ∈ univ.erase 1, F k ^ 2)
        ≤ βB (n + 2) * (Lk (n + 2) 1 ^ 2 * 4 ^ (2 * (n + 2)) + TB (n + 2) / WB (n + 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hb.le
      _ = βB (n + 2) * (Lk (n + 2) 1 ^ 2 * 4 ^ (2 * (n + 2))) + βB (n + 2) * (TB (n + 2) / WB (n + 2)) := by ring
      _ ≤ 1 := by linarith
  have hGnn : 0 ≤ ∑ k, Gg k ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  rw [hG2] at hCS hGnn
  have hb := βB_pos (n + 2)
  calc βB (n + 2) * X ^ 2 ≤ βB (n + 2) * ((∑ k, F k ^ 2) * ∑ k, eB (n + 2) k * Y k ^ 2) :=
        mul_le_mul_of_nonneg_left hCS hb.le
    _ = (βB (n + 2) * ∑ k, F k ^ 2) * ∑ k, eB (n + 2) k * Y k ^ 2 := by ring
    _ ≤ 1 * ∑ k, eB (n + 2) k * Y k ^ 2 := mul_le_mul_of_nonneg_right hF2 hGnn
    _ = _ := one_mul _

end Sparr

end part15

section part16

/-! Sparr's classes, Theorem B: `P_n \ M_n ≠ ∅` for `n ≥ 2`. -/

open Polynomial Finset Set
open scoped ComplexOrder

namespace Sparr
open SP AKS

noncomputable def τB (N : ℕ) : Option (Fin N) → ℝ := fun o => o.elim 1 (yk N)
noncomputable def γB (N : ℕ) [NeZero N] : Option (Fin N) → ℝ :=
  fun o => o.elim (βB N) (fun k => -eB N k)

lemma τB_nonneg (N : ℕ) : ∀ k, 0 ≤ τB N k := by
  intro k; cases k with
  | none => norm_num [τB]
  | some i => exact yk_nonneg N i

lemma pformB (n : ℕ) : PForm (n + 2) 0 (τB (n + 2)) (γB (n + 2)) := by
  intro μ hμ z
  rw [Fintype.sum_option]
  simp only [τB, γB, Option.elim, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add, zero_mul, zero_sub, Complex.normSq_apply,
    Complex.re_sum, Complex.im_sum]
  have h1 := real_formB n μ hμ (fun j => (z j).re)
  have h2 := real_formB n μ hμ (fun j => (z j).im)
  simp only [div_eq_mul_inv] at h1 h2
  have e : ∀ A B : Fin (n + 2) → ℝ, ∑ k, -eB (n + 2) k * (A k * A k + B k * B k) =
      -(∑ k, eB (n + 2) k * A k ^ 2) - ∑ k, eB (n + 2) k * B k ^ 2 := by
    intro A B
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [e]
  nlinarith [h1, h2]

/-- `h` is matrix monotone of order `n + 2`. -/
lemma P_B (n : ℕ) : P (n + 2) (rf 0 0 (τB (n + 2)) (γB (n + 2))) := fun A B hA hAB =>
  mono 0 0 (τB (n + 2)) (γB (n + 2)) (τB_nonneg _) (pformB n) hA hAB

noncomputable def lamB (N : ℕ) : Fin (2 * N) → ℝ := fun j => ((j : ℝ) + 1) / (8 * N ^ 2)

lemma lamB_pos (N : ℕ) [NeZero N] : ∀ j, 0 < lamB N j := fun j => by
  have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [lamB]; positivity

lemma lamB_inj (N : ℕ) [NeZero N] : Function.Injective (lamB N) := by
  have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  intro i j h
  simp only [lamB] at h
  rw [div_left_inj' (by positivity)] at h
  simp only [add_left_inj, Nat.cast_inj] at h
  exact Fin.ext h

lemma D1_lt (N : ℕ) [NeZero N] : D (lamB N) 1 < 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hle : ∀ j : Fin (2 * N), lamB N j ≤ 1 / (4 * N) := fun j => by
    simp only [lamB]
    have : ((j : ℕ) : ℝ) + 1 ≤ 2 * N := by
      have : (j : ℕ) + 1 ≤ 2 * N := j.2
      exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum : ∑ j, lamB N j ≤ 1 / 2 := by
    calc ∑ j, lamB N j ≤ ∑ _j : Fin (2 * N), 1 / (4 * (N : ℝ)) := Finset.sum_le_sum (fun j _ => hle j)
      _ = 1 / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp; ring
  have h1 : D (lamB N) 1 ≤ Real.exp (∑ j, lamB N j) := by
    rw [Real.exp_sum, D]
    refine Finset.prod_le_prod₀ (fun j _ => by have := lamB_pos N j; linarith) (fun j _ => ?_)
    have := Real.add_one_le_exp (lamB N j); linarith
  have h2 : Real.exp (∑ j, lamB N j) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hsum
  have h3 : Real.exp (1 / 2) < 2 := by
    have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have := Real.exp_one_lt_d9
    have := Real.exp_pos (1 / 2)
    nlinarith
  linarith

lemma D4_ge (N : ℕ) [NeZero N] : (4 : ℝ) ^ (2 * N) ≤ D (lamB N) 4 := by
  have : ∏ _j : Fin (2 * N), (4 : ℝ) ≤ D (lamB N) 4 :=
    Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun j _ => by have := lamB_pos N j; linarith)
  simpa using this

/-- `h` is not in `M_{n+2}`. -/
lemma not_M_B (n : ℕ) : ¬ M (n + 2) (rf 0 0 (τB (n + 2)) (γB (n + 2))) := by
  set N := n + 2 with hNdef
  have hinjOn : Set.InjOn (yk N) (univ : Finset (Fin N)) := fun a _ b _ h => yk_inj N h
  set ℓ := Lagrange.basis univ (yk N) 1
  have hℓ1 : ℓ.eval (yk N 1) = 1 := Lagrange.eval_basis_self hinjOn (mem_univ _)
  have hℓk : ∀ k, k ≠ 1 → ℓ.eval (yk N k) = 0 := fun k hk =>
    Lagrange.eval_basis_of_ne (Ne.symm hk) (mem_univ _)
  have hℓdeg : ℓ.natDegree = N - 1 := by
    rw [Lagrange.natDegree_basis hinjOn (mem_univ _)]; simp
  have hℓone : ℓ.eval 1 = Lk N 1 := by
    have hpf := pf (yk N) (yk_inj N) ℓ (degree_lt hℓdeg.le (by omega)) 1
      (fun k => (yk_ne_one N k).symm)
    rw [hpf, Finset.sum_eq_single (1 : Fin N)]
    · rw [hℓ1, Lk, Py]; ring
    · intro k _ hk; rw [hℓk k hk]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  have h0 : yk N 0 = 0 := by simp [yk]
  have hdvd : X ∣ ℓ := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    have := hℓk 0 (by simp)
    rwa [h0] at this
  obtain ⟨r, hr⟩ := hdvd
  have hℓu : ∀ u, ℓ.eval u = u * r.eval u := fun u => by rw [hr, eval_mul, eval_X]
  have hr0 : r ≠ 0 := by
    intro h; have := hℓ1; rw [hr, h, mul_zero, eval_zero] at this; norm_num at this
  have hrdeg : r.natDegree = N - 2 := by
    have := hℓdeg; rw [hr, natDegree_X_mul hr0] at this; omega
  set Pc := ℓ * r
  have hPc : ∀ u, Pc.eval u = u * r.eval u ^ 2 := fun u => by
    simp only [Pc, eval_mul, hℓu]; ring
  have hPcdeg : Pc.natDegree ≤ 2 * N - 3 :=
    (natDegree_mul_le).trans (by rw [hℓdeg, hrdeg]; omega)
  have hP1 : Pc.eval 1 = Lk N 1 ^ 2 := by
    rw [hPc, ← hℓone, hℓu]; ring
  have hP4 : Pc.eval 4 = 1 / 4 := by
    have h4 : (4 : ℝ) * r.eval 4 = 1 := by rw [← hℓu, ← yk_one n, hℓ1]
    rw [hPc]; nlinarith
  have hPk : ∀ k, k ≠ 1 → Pc.eval (yk N k) = 0 := fun k hk => by
    simp only [Pc, eval_mul, hℓk k hk, zero_mul]
  -- the certificate
  set lam := lamB N
  have hpos := lamB_pos N
  have hinj := lamB_inj N
  set w := Lagrange.nodalWeight univ (fun j => -lam j)
  set a : Fin (2 * N) → ℝ := fun j => -(Pc.eval (-lam j) * w j)
  have hPcd : Pc.degree < ((2 * N : ℕ) : WithBot ℕ) := degree_lt hPcdeg (by omega)
  have hH : ∀ t, 0 ≤ t → H lam a t = Pc.eval t / D lam t := fun t ht => by
    rw [← res lam hinj hpos Pc hPcd ht, H, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [a]; ring
  have ha : ∑ j, a j = 0 := by
    have hx : Function.Injective (fun j => -lam j) := fun i j h => hinj (neg_inj.mp h)
    simp only [a, Finset.sum_neg_distrib]
    rw [pf_sum_zero (fun j => -lam j) hx Pc (by omega), neg_zero]
  intro hM
  have := hM lam hpos a ha (fun t ht => by
    rw [pair_k lam a hpos ha ht.le, hH t ht.le, hPc]
    have := D_pos lam hpos ht.le
    positivity)
  rw [pair_h, Fintype.sum_option] at this
  simp only [τB, γB, Option.elim] at this
  rw [hH 1 zero_le_one, hP1] at this
  have hs : ∑ k, -eB N k * H lam a (yk N k) = -(1 / 4 / D lam 4) := by
    rw [Finset.sum_eq_single (1 : Fin N)]
    · rw [hH _ (yk_nonneg N 1), yk_one, hP4, eB, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      ring
    · intro k _ hk; rw [hH _ (yk_nonneg N k), hPk k hk]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs] at this
  have hD1 := D1_lt N
  have hD1p := D_pos lam hpos zero_le_one
  have hD4 := D4_ge N
  have hβ : βB N * Lk N 1 ^ 2 = 1 / (2 * 4 ^ (2 * N)) := by
    unfold βB; have := Lk_ne N 1; field_simp
  have hpow : (0 : ℝ) < 4 ^ (2 * N) := by positivity
  have key : 1 / 4 / D lam 4 < βB N * Lk N 1 ^ 2 / D lam 1 := by
    rw [hβ, div_lt_div_iff₀ (by linarith) hD1p]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have e : βB N * (Lk N 1 ^ 2 / D lam 1) = βB N * Lk N 1 ^ 2 / D lam 1 := by ring
  rw [e] at this
  linarith

/-- **Theorem B**: `P_n \ M_n ≠ ∅` for every `n ≥ 2`. -/
theorem P_not_M (n : ℕ) (hn : 2 ≤ n) : ∃ h, P n h ∧ ¬ M n h := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact ⟨_, P_B k, not_M_B k⟩

end Sparr

end part16

section part17

/-! Sparr's classes on bounded intervals `[0,a)` and `(0,a)`: both gaps. -/

open Polynomial Finset Set
open scoped ComplexOrder MatrixOrder

namespace Sparr
open SP AKS

lemma D4_ge' {m : ℕ} (lam : Fin m → ℝ) (hpos : ∀ j, 0 < lam j) : (4 : ℝ) ^ m ≤ D lam 4 := by
  have : ∏ _j : Fin m, (4 : ℝ) ≤ D lam 4 :=
    Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun j _ => by have := hpos j; linarith)
  simpa using this

/-- The certificate for `h ∉ M_{n+2}` at any `2(n+2)` distinct positive points with
`∏ (1 + λ_j) < 2`. -/
lemma cert_B (n : ℕ) (lam : Fin (2 * (n + 2)) → ℝ) (hpos : ∀ j, 0 < lam j)
    (hinj : Function.Injective lam) (hD1 : D lam 1 < 2) :
    ∃ a : Fin (2 * (n + 2)) → ℝ, ∑ j, a j = 0 ∧ (∀ t, 0 < t → 0 ≤ ∑ j, a j * k t (lam j)) ∧
      ∑ j, a j * rf 0 0 (τB (n + 2)) (γB (n + 2)) (lam j) < 0 := by
  have hinjOn : Set.InjOn (yk (n + 2)) (univ : Finset (Fin (n + 2))) := fun a _ b _ h => yk_inj (n + 2) h
  set ℓ := Lagrange.basis univ (yk (n + 2)) 1
  have hℓ1 : ℓ.eval (yk (n + 2) 1) = 1 := Lagrange.eval_basis_self hinjOn (mem_univ _)
  have hℓk : ∀ k, k ≠ 1 → ℓ.eval (yk (n + 2) k) = 0 := fun k hk =>
    Lagrange.eval_basis_of_ne (Ne.symm hk) (mem_univ _)
  have hℓdeg : ℓ.natDegree = (n + 2) - 1 := by
    rw [Lagrange.natDegree_basis hinjOn (mem_univ _)]; simp
  have hℓone : ℓ.eval 1 = Lk (n + 2) 1 := by
    have hpf := pf (yk (n + 2)) (yk_inj (n + 2)) ℓ (degree_lt hℓdeg.le (by omega)) 1
      (fun k => (yk_ne_one (n + 2) k).symm)
    rw [hpf, Finset.sum_eq_single (1 : Fin (n + 2))]
    · rw [hℓ1, Lk, Py]; ring
    · intro k _ hk; rw [hℓk k hk]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  have h0 : yk (n + 2) 0 = 0 := by simp [yk]
  have hdvd : X ∣ ℓ := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    have := hℓk 0 (by simp)
    rwa [h0] at this
  obtain ⟨r, hr⟩ := hdvd
  have hℓu : ∀ u, ℓ.eval u = u * r.eval u := fun u => by rw [hr, eval_mul, eval_X]
  have hr0 : r ≠ 0 := by
    intro h; have := hℓ1; rw [hr, h, mul_zero, eval_zero] at this; norm_num at this
  have hrdeg : r.natDegree = (n + 2) - 2 := by
    have := hℓdeg; rw [hr, natDegree_X_mul hr0] at this; omega
  set Pc := ℓ * r
  have hPc : ∀ u, Pc.eval u = u * r.eval u ^ 2 := fun u => by
    simp only [Pc, eval_mul, hℓu]; ring
  have hPcdeg : Pc.natDegree ≤ 2 * (n + 2) - 3 :=
    (natDegree_mul_le).trans (by rw [hℓdeg, hrdeg]; omega)
  have hP1 : Pc.eval 1 = Lk (n + 2) 1 ^ 2 := by
    rw [hPc, ← hℓone, hℓu]; ring
  have hP4 : Pc.eval 4 = 1 / 4 := by
    have h4 : (4 : ℝ) * r.eval 4 = 1 := by rw [← hℓu, ← yk_one n, hℓ1]
    rw [hPc]; nlinarith
  have hPk : ∀ k, k ≠ 1 → Pc.eval (yk (n + 2) k) = 0 := fun k hk => by
    simp only [Pc, eval_mul, hℓk k hk, zero_mul]
  -- the certificate
  set w := Lagrange.nodalWeight univ (fun j => -lam j)
  set a : Fin (2 * (n + 2)) → ℝ := fun j => -(Pc.eval (-lam j) * w j)
  have hPcd : Pc.degree < ((2 * (n + 2) : ℕ) : WithBot ℕ) := degree_lt hPcdeg (by omega)
  have hH : ∀ t, 0 ≤ t → H lam a t = Pc.eval t / D lam t := fun t ht => by
    rw [← res lam hinj hpos Pc hPcd ht, H, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [a]; ring
  have ha : ∑ j, a j = 0 := by
    have hx : Function.Injective (fun j => -lam j) := fun i j h => hinj (neg_inj.mp h)
    simp only [a, Finset.sum_neg_distrib]
    rw [pf_sum_zero (fun j => -lam j) hx Pc (by omega), neg_zero]
  refine ⟨a, ha, fun t ht => by
    rw [pair_k lam a hpos ha ht.le, hH t ht.le, hPc]
    have := D_pos lam hpos ht.le
    positivity, ?_⟩
  by_contra hcon
  have := not_lt.mp hcon
  rw [pair_h, Fintype.sum_option] at this
  simp only [τB, γB, Option.elim] at this
  rw [hH 1 zero_le_one, hP1] at this
  have hs : ∑ k, -eB (n + 2) k * H lam a (yk (n + 2) k) = -(1 / 4 / D lam 4) := by
    rw [Finset.sum_eq_single (1 : Fin (n + 2))]
    · rw [hH _ (yk_nonneg (n + 2) 1), yk_one, hP4, eB, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      ring
    · intro k _ hk; rw [hH _ (yk_nonneg (n + 2) k), hPk k hk]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs] at this
  have hD1p := D_pos lam hpos zero_le_one
  have hD4 := D4_ge' lam hpos
  have hβ : βB (n + 2) * Lk (n + 2) 1 ^ 2 = 1 / (2 * 4 ^ (2 * (n + 2))) := by
    unfold βB; have := Lk_ne (n + 2) 1; field_simp
  have hpow : (0 : ℝ) < 4 ^ (2 * (n + 2)) := by positivity
  have key : 1 / 4 / D lam 4 < βB (n + 2) * Lk (n + 2) 1 ^ 2 / D lam 1 := by
    rw [hβ, div_lt_div_iff₀ (by linarith) hD1p]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have e : βB (n + 2) * (Lk (n + 2) 1 ^ 2 / D lam 1) = βB (n + 2) * Lk (n + 2) 1 ^ 2 / D lam 1 := by ring
  rw [e] at this
  linarith


/-- `M_n(I)`: Sparr's condition with the `2n` points in `I ∩ (0,∞)` (Definition 5.1 of the
2007 paper for `I = [0,a)`). -/
def MI (n : ℕ) (I : Set ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ lam : Fin (2 * n) → ℝ, (∀ j, 0 < lam j ∧ lam j ∈ I) → ∀ a : Fin (2 * n) → ℝ,
    ∑ j, a j = 0 → (∀ t, 0 < t → 0 ≤ ∑ j, a j * k t (lam j)) → 0 ≤ ∑ j, a j * h (lam j)

/-- `P_n(I)`: continuous on `I`, and `A ≤ B` Hermitian with spectra in `I` imply
`h(A) ≤ h(B)`. -/
def PI (n : ℕ) (I : Set ℝ) (h : ℝ → ℝ) : Prop :=
  ContinuousOn h I ∧ ∀ A B : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian → B.IsHermitian →
    spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → A ≤ B → cfc h A ≤ cfc h B

lemma rf_contOn {ι : Type*} [Fintype ι] (α β : ℝ) (τ γ : ι → ℝ) (hτ : ∀ k, 0 ≤ τ k) :
    ContinuousOn (rf α β τ γ) (Ioi 0) := by
  unfold rf
  refine (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add ?_
  refine continuousOn_finsetSum _ (fun k _ => ?_)
  refine continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun x hx => ?_)
  have := hτ k; have : (0 : ℝ) < x := hx
  exact (by linarith : (0 : ℝ) < τ k + x).ne'

/-- Shifted functions are matrix monotone on any `I ⊆ [0,∞)`. -/
lemma PI_shift (N : ℕ) (I : Set ℝ) (hI : I ⊆ Ici 0) (h : ℝ → ℝ) (hc : ContinuousOn h (Ioi 0))
    (hP : P N h) {η : ℝ} (hη : 0 < η) : PI N I (fun x => h (x + η)) := by
  refine ⟨hc.comp (continuousOn_id.add continuousOn_const) (fun x hx => by
    have := hI hx; simp only [Set.mem_Ici] at this; simp only [Set.mem_Ioi, id]; linarith),
    fun A B hA hB hAI hBI hAB => ?_⟩
  have hsh : ∀ X : Matrix (Fin N) (Fin N) ℂ, X.IsHermitian → spectrum ℝ X ⊆ I →
      cfc (fun x => h (x + η)) X = cfc h (X + algebraMap ℝ _ η) := by
    intro X hX hXI
    have hXs : IsSelfAdjoint X := hX
    rw [cfc_comp' h (fun x => x + η) X (hc.mono (by
      rintro _ ⟨x, hx, rfl⟩; have := hI (hXI hx); simp only [Set.mem_Ici] at this
      simp only [Set.mem_Ioi]; linarith)) (by fun_prop) hXs]
    have := cfc_add_const η id X (by fun_prop) hXs
    simp only [id] at this
    rw [this, cfc_id' ℝ X]
  have hdiag : algebraMap ℝ (Matrix (Fin N) (Fin N) ℂ) η = Matrix.diagonal (fun _ : Fin N => ((η : ℝ) : ℂ)) := by
    ext i j
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hpsd : ∀ X : Matrix (Fin N) (Fin N) ℂ, X.IsHermitian → spectrum ℝ X ⊆ I →
      (X + algebraMap ℝ _ η).PosDef := by
    intro X hX hXI
    have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ≤ X := by
      have := (algebraMap_le_iff_le_spectrum (r := (0 : ℝ)) (a := X) (hX : IsSelfAdjoint X)).mpr
        (fun x hx => hI (hXI hx))
      simpa using this
    rw [hdiag, add_comm]
    exact (diag_posDef (fun _ => η) (fun _ => hη)).add_posSemidef
      (Matrix.nonneg_iff_posSemidef.mp h0)
  rw [hsh A hA hAI, hsh B hB hBI, Matrix.le_iff]
  refine hP _ _ (hpsd A hA hAI) ?_
  rw [add_sub_add_right_eq_sub]
  exact Matrix.le_iff.mp hAB

/-- **Theorem B on bounded intervals**: for `n ≥ 2` and any `I` with `(0,a) ⊆ I ⊆ [0,∞)`
(so `I = [0,a)` or `(0,a)`), `P_n(I) \ M_n(I) ≠ ∅`. -/
theorem interval_P_not_M (n : ℕ) (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) (I : Set ℝ)
    (h1 : Ioo 0 a ⊆ I) (h2 : I ⊆ Ici 0) : ∃ h, PI n I h ∧ ¬ MI n I h := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set N := m + 2
  set θ := min 1 (a / 2)
  have hθ : 0 < θ := lt_min one_pos (by linarith)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθa : θ ≤ a / 2 := min_le_right _ _
  set lam : Fin (2 * N) → ℝ := fun j => θ * lamB N j
  have hpos : ∀ j, 0 < lam j := fun j => mul_pos hθ (lamB_pos N j)
  have hinj : Function.Injective lam := fun i j h =>
    lamB_inj N (mul_left_cancel₀ hθ.ne' h)
  have hlt1 : ∀ j, lamB N j < 1 := fun j => by
    simp only [lamB]
    have hN : (1 : ℝ) ≤ N := by simp only [N]; push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have : ((j : ℕ) : ℝ) + 1 ≤ 2 * N := by
      have : (j : ℕ) + 1 ≤ 2 * N := j.2
      exact_mod_cast this
    rw [div_lt_one (by positivity)]; nlinarith
  have hlta : ∀ j, lam j < a := fun j => by
    have := hlt1 j; have := lamB_pos N j
    calc lam j < θ * 1 := mul_lt_mul_of_pos_left (hlt1 j) hθ
      _ ≤ a / 2 := by linarith
      _ < a := by linarith
  have hD1 : D lam 1 < 2 := by
    refine lt_of_le_of_lt ?_ (D1_lt N)
    refine Finset.prod_le_prod₀ (fun j _ => by have := hpos j; linarith) (fun j _ => ?_)
    have := lamB_pos N j
    have : θ * lamB N j ≤ lamB N j := by nlinarith
    simp only [lam]; linarith
  obtain ⟨c, hc0, hadm, hneg⟩ := cert_B m lam hpos hinj hD1
  set h := rf 0 0 (τB N) (γB N)
  have hcont := rf_contOn 0 0 (τB N) (γB N) (τB_nonneg N)
  set F : ℝ → ℝ := fun η => ∑ j, c j * h (lam j + η)
  have hF : ContinuousAt F 0 := by
    refine tendsto_finsetSum _ (fun j _ => ?_)
    refine continuousAt_const.mul ?_
    have hj : ContinuousAt h (lam j + 0) := by
      rw [add_zero]; exact hcont.continuousAt (Ioi_mem_nhds (hpos j))
    exact hj.comp (continuousAt_const.add continuousAt_id)
  have hF0 : F 0 < 0 := by simpa [F] using hneg
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hF.eventually (gt_mem_nhds hF0))
  have hη : 0 < ε / 2 := by linarith
  have hFη : F (ε / 2) < 0 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hη]; linarith)
  refine ⟨fun x => h (x + ε / 2), PI_shift N I h2 h hcont (P_B m) hη, fun hM => ?_⟩
  have := hM lam (fun j => ⟨hpos j, h1 ⟨hpos j, hlta j⟩⟩) c hc0 hadm
  exact absurd hFη (not_lt.mpr this)

lemma M_b (n : ℕ) (hn : 1 ≤ n) : ∃ ε > 0, M n (rf 0 0 (τb n) (γb n ε)) := by
  obtain ⟨Kc, hK0, hK⟩ := compact_bound (2 * n - 2) n (nodes n) (fun i => (nodes_pos n i).le)
    (1 / 2) (fun P hP hpos hz => H_roots n false (2 * n - 2) (by simp; omega) P hP hpos hz
      (by simp))
  set Mc := Kc * ((n : ℝ) / (1 / 2)) ^ (2 * n)
  have hM := M_pos hK0 n (2 * n) hn
  set ε := min (1 / Mc) (1 / 4) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεM : ε * Mc ≤ 1 := by
    have := min_le_left (1 / Mc) (1 / 4)
    calc ε * Mc ≤ 1 / Mc * Mc := mul_le_mul_of_nonneg_right this hM.le
      _ = 1 := one_div_mul_cancel hM.ne'
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨ε, hε, fun lam hpos a ha hadm => ?_⟩
  have hH : ∀ t, 0 < t → 0 ≤ H lam a t := fun t ht => by
    have := hadm t ht
    rw [pair_k lam a hpos ha ht.le] at this
    exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 1 + t ^ 2)).mp this
  have ha' : ∑ j, (fun j => -a j) j = 0 := by simp [Finset.sum_neg_distrib, ha]
  have hb := key_bound' (m := 2 * n) (nodes n) (fun i => (nodes_pos n i).le) (R := n)
    (s := 1 / 2) (nodes_le n) (by norm_num) (by linarith) (2 * n - 2) Kc hK0 hK lam hpos
    (H lam a) _ (natDegree_qpoly_sum0 (by omega) lam _ ha') (fun u hu => H_mul_D lam a hpos hu)
    hH (fun i => hH _ (nodes_pos n i))
  have e : ∑ i, H lam a (nodes n i) = ∑ i : Fin n, H lam a ((i : ℝ) + 1) := rfl
  rw [e] at hb
  rw [pair_h, sum_bγ]
  have hS : 0 ≤ ∑ i : Fin n, H lam a ((i : ℝ) + 1) :=
    Finset.sum_nonneg (fun i _ => hH _ (by positivity))
  have hS2 : ∑ i : Fin n, H lam a ((i : ℝ) + 1) ≤ ∑ i : Fin n, ((i : ℝ) + 1) * H lam a ((i : ℝ) + 1) :=
    Finset.sum_le_sum (fun i _ => by
      have h1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg _; linarith
      have h2 := hH ((i : ℝ) + 1) (by positivity)
      nlinarith)
  have h3 : ε * H lam a (1 / 2) ≤ ∑ i : Fin n, H lam a ((i : ℝ) + 1) := by
    calc ε * H lam a (1 / 2) ≤ ε * (Mc * ∑ i : Fin n, H lam a ((i : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hb hε.le
      _ = (ε * Mc) * ∑ i : Fin n, H lam a ((i : ℝ) + 1) := by ring
      _ ≤ 1 * ∑ i : Fin n, H lam a ((i : ℝ) + 1) := mul_le_mul_of_nonneg_right hεM hS
      _ = _ := one_mul _
  have h4 := hH (1 / 2) (by norm_num)
  nlinarith

lemma rf_contOn' {ι : Type*} [Fintype ι] (α β : ℝ) (τ γ : ι → ℝ) (hτ : ∀ k, 0 < τ k) :
    ContinuousOn (rf α β τ γ) (Ici 0) := by
  unfold rf
  refine (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add ?_
  refine continuousOn_finsetSum _ (fun k _ => ?_)
  refine continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun x hx => ?_)
  have := hτ k; have : (0 : ℝ) ≤ x := hx
  exact (by linarith : (0 : ℝ) < τ k + x).ne'

/-- Rank-one non-monotonicity for poles indexed by `Option (Fin n)`. -/
lemma not_mono_opt (n : ℕ) (τ γ : Option (Fin n) → ℝ) (hτ : ∀ k, 0 < τ k)
    (hne : ∀ i, τ none ≠ τ (some i)) (hγ : 0 < γ none) :
    ¬ (cfc (rf 0 0 τ γ) (Matrix.diagonal (fun j => ((nodes (n + 1) j : ℝ) : ℂ)) + J (n + 1)) -
      cfc (rf 0 0 τ γ) (Matrix.diagonal (fun j => ((nodes (n + 1) j : ℝ) : ℂ)))).PosSemidef := by
  set μ := nodes (n + 1)
  set Q := Pl (fun i => τ (some i))
  have hdeg : Q.degree < ((n + 1 : ℕ) : WithBot ℕ) :=
    degree_lt (natDegree_Pl _) (Nat.lt_succ_self _)
  set v : Fin (n + 1) → ℝ := fun j =>
    Q.eval (-μ j) * Lagrange.nodalWeight univ (fun j => -μ j) j
  have hres : ∀ k, ∑ j, v j / (τ k + μ j) = Q.eval (τ k) / D μ (τ k) :=
    fun k => res μ (nodes_inj _) (nodes_pos _) Q hdeg (hτ k).le
  obtain ⟨-, -, hnot⟩ := not_mono (N := n + 1) 0 0 τ γ (fun k => (hτ k).le) μ (nodes_pos _) v (by
    simp only [hres, zero_mul, zero_sub, neg_lt_zero]
    rw [Fintype.sum_option]
    have hz : ∀ i : Fin n, Q.eval (τ (some i)) = 0 := by
      intro i
      rw [eval_Pl]
      exact Finset.prod_eq_zero (mem_univ i) (sub_self _)
    simp only [hz, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Finset.sum_const_zero, add_zero]
    have hQ : Q.eval (τ none) ≠ 0 := by
      rw [eval_Pl]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hne i))
    have hD := D_pos μ (nodes_pos _) (hτ none).le
    have hσ : 0 < 1 + ∑ j, 1 / (τ none + μ j) := by
      have : 0 ≤ ∑ j, 1 / (τ none + μ j) := Finset.sum_nonneg (fun j _ => by
        have := hτ none; have := nodes_pos (n + 1) j; positivity)
      linarith
    have : 0 < (Q.eval (τ none) / D μ (τ none)) ^ 2 := by
      have : Q.eval (τ none) / D μ (τ none) ≠ 0 := div_ne_zero hQ hD.ne'
      positivity
    positivity)
  exact hnot

lemma rf_scale {ι : Type*} [Fintype ι] (τ γ : ι → ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    (fun x => rf 0 0 τ γ (δ * x)) = rf 0 0 (fun k => τ k / δ) (fun k => γ k / δ) := by
  funext x
  simp only [rf, zero_mul, zero_add]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [div_add' _ _ _ hδ, div_div_div_cancel_right₀ hδ, mul_comm x δ]

lemma spec_bound {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosDef) {a : ℝ}
    (ht : X.trace.re < a) : spectrum ℝ X ⊆ Ioo 0 a := by
  intro x hx
  rw [hX.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  refine ⟨hX.eigenvalues_pos i, ?_⟩
  have htr : X.trace.re = ∑ j, hX.1.eigenvalues j := by
    rw [hX.1.trace_eq_sum_eigenvalues]; simp
  have := Finset.single_le_sum (f := hX.1.eigenvalues) (fun j _ => (hX.eigenvalues_pos j).le)
    (mem_univ i)
  linarith

/-- **Theorem A on bounded intervals**: for `n ≥ 1` and any `I` with `(0,a) ⊆ I ⊆ [0,∞)`,
`M_n(I) \ P_{n+1}(I) ≠ ∅`. -/
theorem interval_M_not_P (n : ℕ) (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (I : Set ℝ)
    (h1 : Ioo 0 a ⊆ I) (h2 : I ⊆ Ici 0) : ∃ h, MI n I h ∧ ¬ PI (n + 1) I h := by
  obtain ⟨ε, hε, hM⟩ := M_b n hn
  set h := rf 0 0 (τb n) (γb n ε)
  refine ⟨h, fun lam hl c hc hadm => hM lam (fun j => (hl j).1) c hc hadm, ?_⟩
  rintro ⟨-, hP⟩
  set μ := nodes (n + 1)
  set A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal (fun j => ((μ j : ℝ) : ℂ))
  set B' := A' + J (n + 1)
  set S : ℝ := ∑ j, μ j + (n + 1)
  have hS : 0 < S := by
    have : 0 ≤ ∑ j, μ j := Finset.sum_nonneg (fun j _ => (nodes_pos _ j).le)
    simp only [S]; positivity
  set δ : ℝ := a / (2 * S)
  have hδ : 0 < δ := by positivity
  have hA' : A'.PosDef := diag_posDef μ (nodes_pos _)
  have hB' : B'.PosDef := hA'.add_posSemidef J_psd
  have hA : (δ • A').PosDef := hA'.smul hδ
  have hB : (δ • B').PosDef := hB'.smul hδ
  have htrA' : A'.trace.re = ∑ j, μ j := by simp [A', Matrix.trace_diagonal]
  have htrJ : (J (n + 1)).trace.re = n + 1 := by simp [J, Matrix.trace]
  have htrB : (δ • B').trace.re = a / 2 := by
    rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, Matrix.trace_add,
      Complex.add_re, htrA', htrJ]
    simp only [δ]; field_simp; rfl
  have htrA : (δ • A').trace.re ≤ a / 2 := by
    rw [← htrB, Matrix.trace_smul, Matrix.trace_smul, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Matrix.trace_add, Complex.add_re, htrJ]
    have : (0 : ℝ) ≤ n + 1 := by positivity
    nlinarith
  have hsA := spec_bound hA (a := a) (by linarith)
  have hsB := spec_bound hB (a := a) (by linarith)
  have hAB : δ • A' ≤ δ • B' := by
    rw [Matrix.le_iff, ← smul_sub, add_sub_cancel_left]
    exact J_psd.smul hδ.le
  have hmono := hP _ _ hA.1 hB.1 (hsA.trans h1) (hsB.trans h1) hAB
  have hcont := rf_contOn' 0 0 (τb n) (γb n ε) (τb_pos n)
  have hsc : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, X.PosDef →
      cfc h (δ • X) = cfc (rf 0 0 (fun k => τb n k / δ) (fun k => γb n ε k / δ)) X := by
    intro X hX
    rw [← rf_scale _ _ hδ.ne']
    refine (cfc_comp_const_mul δ h X (hcont.mono ?_) hX.1).symm
    rintro _ ⟨x, hx, rfl⟩
    have : 0 < x := by
      rw [hX.1.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx; exact hX.eigenvalues_pos i
    simp only [Set.mem_Ici]; positivity
  rw [hsc A' hA', hsc B' hB', Matrix.le_iff] at hmono
  refine not_mono_opt n (fun k => τb n k / δ) (fun k => γb n ε k / δ)
    (fun k => div_pos (τb_pos n k) hδ) (fun i => ?_) ?_ hmono
  · simp only [τb, Option.elim]
    rw [Ne, div_left_inj' hδ.ne']
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    intro h; linarith
  · simp only [γb, Option.elim]; positivity

/-- Both gaps on `[0,a)` and on `(0,a)`. -/
theorem interval_gaps {a : ℝ} (ha : 0 < a) :
    (∀ n, 1 ≤ n → (∃ h, MI n (Ico 0 a) h ∧ ¬ PI (n + 1) (Ico 0 a) h) ∧
      (∃ h, MI n (Ioo 0 a) h ∧ ¬ PI (n + 1) (Ioo 0 a) h)) ∧
    (∀ n, 2 ≤ n → (∃ h, PI n (Ico 0 a) h ∧ ¬ MI n (Ico 0 a) h) ∧
      (∃ h, PI n (Ioo 0 a) h ∧ ¬ MI n (Ioo 0 a) h)) := by
  have hco : Ioo 0 a ⊆ Ico 0 a := Ioo_subset_Ico_self
  have hc0 : Ico 0 a ⊆ Ici 0 := fun x hx => hx.1
  have ho0 : Ioo 0 a ⊆ Ici 0 := fun x hx => le_of_lt hx.1
  exact ⟨fun n hn => ⟨interval_M_not_P n hn ha _ hco hc0, interval_M_not_P n hn ha _ le_rfl ho0⟩,
    fun n hn => ⟨interval_P_not_M n hn ha _ hco hc0, interval_P_not_M n hn ha _ le_rfl ho0⟩⟩

end Sparr

end part17

#print axioms Sparr.interval_gaps