import Mathlib
open MeasureTheory Set
open scoped ENNReal

namespace PartitionModel

/-- barycentric coordinates on the simplex -/
def pt (v : ℝ × ℝ) : Fin 3 → ℝ := ![v.1, v.2, 1 - v.1 - v.2]

/-- the density of the symmetric Dirichlet prior, up to normalisation -/
noncomputable def dens (a : ℝ) (v : ℝ × ℝ) : ℝ≥0∞ :=
  open Classical in if ∀ i, 0 < pt v i then ENNReal.ofReal ((∏ i, pt v i) ^ (a - 1)) else 0

noncomputable def mu (a : ℝ) : Measure (ℝ × ℝ) := volume.withDensity (dens a)

/-- the Dirichlet prior `Dir(a, a, a)` -/
noncomputable def Dir (a : ℝ) : Measure (ℝ × ℝ) := (mu a univ)⁻¹ • mu a

/-- Kullback–Leibler divergence `D(p‖q)` -/
noncomputable def D (p q : Fin 3 → ℝ) : ℝ≥0∞ :=
  open Classical in if ∀ i, q i = 0 → p i = 0 then ENNReal.ofReal (∑ i, p i * Real.log (p i / q i)) else ⊤

/-- expected divergence from a model `S` -/
noncomputable def expected (a : ℝ) (S : Set (Fin 3 → ℝ)) : ℝ≥0∞ := ∫⁻ v, ⨅ q ∈ S, D (pt v) q ∂(Dir a)

/-- the one-parameter exponential family with reference measure `ν` and sufficient statistic `T` -/
def expFamily (ν T : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {q | ∃ θ : ℝ, ∀ i, q i = ν i * Real.exp (θ * T i) / ∑ j, ν j * Real.exp (θ * T j)}

/-- the partition model of the partition into the fibres of `c` -/
def partitionModel {k : ℕ} (c : Fin 3 → Fin k) : Set (Fin 3 → ℝ) :=
  {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ i j, c i = c j → q i = q j}

/-! ### measurability and symmetry -/

lemma measurable_pt (i : Fin 3) : Measurable fun v => pt v i := by
  fin_cases i <;> simp only [pt] <;> simp <;> fun_prop

lemma measurable_dens (a : ℝ) : Measurable (dens a) := by
  unfold dens
  refine Measurable.ite ?_ ?_ measurable_const
  · rw [setOf_forall]; exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pt i)
  · exact ((Finset.measurable_prod _ fun i _ => measurable_pt i).pow_const _).ennreal_ofReal

lemma mu_symm {φ : ℝ × ℝ → ℝ × ℝ} (hφ : MeasurePreserving φ volume volume) (e : Equiv.Perm (Fin 3))
    (he : ∀ v i, pt (φ v) i = pt v (e i)) (a : ℝ) {U : Set (ℝ × ℝ)} (hU : MeasurableSet U) :
    mu a (φ ⁻¹' U) = mu a U := by
  have h : ∀ v, dens a (φ v) = dens a v := by
    intro v
    unfold dens
    have h1 : (∀ i, 0 < pt (φ v) i) ↔ ∀ i, 0 < pt v i := by
      simp only [he]; exact e.forall_congr_left.trans (by simp)
    have h2 : ∏ i, pt (φ v) i = ∏ i, pt v i := by simp only [he]; exact Equiv.prod_comp e fun i => pt v i
    simp only [h1, h2]
  unfold mu
  rw [withDensity_apply _ (hφ.measurable hU), withDensity_apply _ hU, ← lintegral_indicator (hφ.measurable hU),
    ← lintegral_indicator hU, ← hφ.lintegral_comp ((measurable_dens a).indicator hU)]
  refine lintegral_congr fun v => ?_
  by_cases hv : φ v ∈ U
  · rw [indicator_of_mem (show v ∈ φ ⁻¹' U from hv), indicator_of_mem hv, h]
  · rw [indicator_of_notMem (show v ∉ φ ⁻¹' U from hv), indicator_of_notMem hv]

lemma pres_swap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
  Measure.measurePreserving_swap

lemma pt_swap (v : ℝ × ℝ) (i : Fin 3) : pt (Prod.swap v) i = pt v (Equiv.swap 0 1 i) := by
  fin_cases i
  · rfl
  · rfl
  · change 1 - v.2 - v.1 = 1 - v.1 - v.2; ring

/-- the affine map exchanging the first and the last coordinate -/
def refl (v : ℝ × ℝ) : ℝ × ℝ := (1 - v.1 - v.2, v.2)

lemma pres_refl : MeasurePreserving refl volume volume := by
  have h : MeasurePreserving (fun v : ℝ × ℝ => (v.1, 1 - v.1 - v.2)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun x y => 1 - x - y) (by fun_prop)
      (Filter.Eventually.of_forall fun x => (Measure.measurePreserving_sub_left volume (1 - x)).map_eq)
  have := pres_swap.comp (h.comp pres_swap)
  convert this using 1
  funext v
  simp only [refl, Function.comp, Prod.swap]
  ext <;> simp; ring

lemma pt_refl (v : ℝ × ℝ) (i : Fin 3) : pt (refl v) i = pt v (Equiv.swap 0 2 i) := by
  fin_cases i
  · rfl
  · rfl
  · change 1 - (1 - v.1 - v.2) - v.2 = v.1; ring

/-- near the vertex `j` -/
def N (δ : ℝ) (j : Fin 3) : Set (ℝ × ℝ) := {v | (∀ i, 0 < pt v i) ∧ ∀ i, i ≠ j → pt v i < δ}
/-- two coordinates (all except `j`) are not small -/
def B (δ : ℝ) (j : Fin 3) : Set (ℝ × ℝ) := {v | (∀ i, 0 < pt v i) ∧ ∀ i, i ≠ j → δ ≤ pt v i}

lemma meas_N (δ : ℝ) (j : Fin 3) : MeasurableSet (N δ j) := by
  unfold N
  rw [setOf_and]
  refine MeasurableSet.inter ?_ ?_
  · change MeasurableSet {v | ∀ i, 0 < pt v i}
    rw [setOf_forall]; exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pt i)
  · change MeasurableSet {v | ∀ i, i ≠ j → pt v i < δ}
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pt i) measurable_const

lemma meas_B (δ : ℝ) (j : Fin 3) : MeasurableSet (B δ j) := by
  unfold B
  rw [setOf_and]
  refine MeasurableSet.inter ?_ ?_
  · change MeasurableSet {v | ∀ i, 0 < pt v i}
    rw [setOf_forall]; exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pt i)
  · change MeasurableSet {v | ∀ i, i ≠ j → δ ≤ pt v i}
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_pt i)

lemma pre_N {φ : ℝ × ℝ → ℝ × ℝ} (e : Equiv.Perm (Fin 3)) (he : ∀ v i, pt (φ v) i = pt v (e i)) (δ : ℝ) (j : Fin 3) :
    φ ⁻¹' N δ j = N δ (e j) := by
  ext v
  simp only [N, mem_preimage, mem_setOf_eq, he]
  refine and_congr ⟨fun h i => by simpa using h (e.symm i), fun h i => h _⟩
    ⟨fun h i hi => by simpa using h (e.symm i) (fun h' => hi (by rw [← h']; simp)), fun h i hi => h _ (by simpa using hi)⟩

lemma pre_B {φ : ℝ × ℝ → ℝ × ℝ} (e : Equiv.Perm (Fin 3)) (he : ∀ v i, pt (φ v) i = pt v (e i)) (δ : ℝ) (j : Fin 3) :
    φ ⁻¹' B δ j = B δ (e j) := by
  ext v
  simp only [B, mem_preimage, mem_setOf_eq, he]
  refine and_congr ⟨fun h i => by simpa using h (e.symm i), fun h i => h _⟩
    ⟨fun h i hi => by simpa using h (e.symm i) (fun h' => hi (by rw [← h']; simp)), fun h i hi => h _ (by simpa using hi)⟩

lemma mu_N (a δ : ℝ) (j : Fin 3) : mu a (N δ j) = mu a (N δ 2) := by
  have h0 : mu a (N δ 0) = mu a (N δ 2) := by
    rw [← mu_symm pres_refl _ pt_refl a (meas_N δ 2), pre_N _ pt_refl]; rfl
  have h1 : mu a (N δ 1) = mu a (N δ 0) := by
    rw [← mu_symm pres_swap _ pt_swap a (meas_N δ 0), pre_N _ pt_swap]; rfl
  fin_cases j
  · exact h0
  · exact h1.trans h0
  · rfl

lemma mu_B (a δ : ℝ) (j : Fin 3) : mu a (B δ j) = mu a (B δ 0) := by
  have h0 : mu a (B δ 2) = mu a (B δ 0) := by
    rw [← mu_symm pres_refl _ pt_refl a (meas_B δ 0), pre_B _ pt_refl]; rfl
  have h1 : mu a (B δ 1) = mu a (B δ 0) := by
    rw [← mu_symm pres_swap _ pt_swap a (meas_B δ 0), pre_B _ pt_swap]; rfl
  fin_cases j
  · rfl
  · exact h1
  · exact h0

/-! ### mass estimates -/

lemma lint_rpow {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∫⁻ x in Ioo 0 δ, ENNReal.ofReal (x ^ (a - 1)) = ENNReal.ofReal (δ ^ a / a) := by
  have hi : IntegrableOn (fun x : ℝ => x ^ (a - 1)) (Ioo 0 δ) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => Real.rpow_nonneg hx.1.le _)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le, integral_rpow (Or.inl (by linarith))]
  simp [Real.zero_rpow ha.ne']

lemma mu_box {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∫⁻ v in Ioo 0 δ ×ˢ Ioo 0 δ, ENNReal.ofReal (v.1 ^ (a - 1)) * ENNReal.ofReal (v.2 ^ (a - 1))
      = ENNReal.ofReal ((δ ^ a / a) ^ 2) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (x ^ (a - 1))) (g := fun x : ℝ => ENNReal.ofReal (x ^ (a - 1)))
      (by fun_prop) (by fun_prop), lint_rpow ha hδ, ← ENNReal.ofReal_mul (by positivity), sq]

lemma prod_pt (v : ℝ × ℝ) : ∏ i, pt v i = v.1 * v.2 * (1 - v.1 - v.2) := by
  rw [Fin.prod_univ_three]; rfl

lemma N2_eq {δ : ℝ} (hδ' : δ ≤ 1 / 4) : N δ 2 = Ioo 0 δ ×ˢ Ioo 0 δ := by
  ext v
  simp only [N, mem_setOf_eq, Fin.forall_fin_succ, mem_prod, mem_Ioo]
  simp [pt]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩; exact ⟨⟨h1, h4⟩, h2, h5⟩
  · rintro ⟨⟨h1, h4⟩, h2, h5⟩; exact ⟨⟨h1, h2, by linarith⟩, h4, h5⟩

lemma N2_bounds {a δ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ENNReal.ofReal ((δ ^ a / a) ^ 2) ≤ mu a (N δ 2) ∧ mu a (N δ 2) ≤ 2 * ENNReal.ofReal ((δ ^ a / a) ^ 2) := by
  have hm : MeasurableSet (Ioo 0 δ ×ˢ Ioo 0 δ) := measurableSet_Ioo.prod measurableSet_Ioo
  have key : ∀ v ∈ Ioo 0 δ ×ˢ Ioo 0 δ, dens a v = ENNReal.ofReal (v.1 ^ (a - 1)) * ENNReal.ofReal (v.2 ^ (a - 1))
      * ENNReal.ofReal ((1 - v.1 - v.2) ^ (a - 1)) ∧ 1 / 2 ≤ 1 - v.1 - v.2 ∧ 1 - v.1 - v.2 ≤ 1 := by
    intro v hv
    have hv' := hv
    rw [← N2_eq hδ'] at hv'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
    unfold dens
    rw [if_pos hv'.1, prod_pt, Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow h1.le h3.le,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    exact ⟨rfl, by linarith, by linarith⟩
  unfold mu
  rw [N2_eq hδ', withDensity_apply _ hm, ← mu_box ha hδ]
  constructor
  · refine setLIntegral_mono' hm fun v hv => ?_
    obtain ⟨h1, h2, h3⟩ := key v hv
    rw [h1]
    refine le_mul_of_one_le_right' ?_
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) h3 (by linarith)
  · rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' hm fun v hv => ?_
    obtain ⟨h1, h2, h3⟩ := key v hv
    rw [h1, mul_comm]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_ofNat]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 - v.1 - v.2) ^ (a - 1) ≤ (1 / 2 : ℝ) ^ (a - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
      _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = 2 := by rw [Real.rpow_neg_one]; norm_num

lemma B0_bound {a δ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    mu a (B δ 0) ≤ ENNReal.ofReal (1 / (a * δ ^ 2)) := by
  have hsub : B δ 0 ⊆ Ioo 0 1 ×ˢ Ioo 0 1 := by
    intro v hv
    have h0 : 0 < v.1 := hv.1 0
    have h1 : 0 < v.2 := hv.1 1
    have h2 : 0 < 1 - v.1 - v.2 := hv.1 2
    exact ⟨⟨h0, by linarith⟩, h1, by linarith⟩
  unfold mu
  rw [withDensity_apply _ (meas_B δ 0)]
  calc ∫⁻ v in B δ 0, dens a v ≤ ∫⁻ v in B δ 0, ENNReal.ofReal (v.1 ^ (a - 1)) * ENNReal.ofReal (1 / δ ^ 2) := by
        refine setLIntegral_mono' (meas_B δ 0) fun v hv => ?_
        have h0 : 0 < v.1 := hv.1 0
        have h1 : δ ≤ v.2 := hv.2 1 (by decide)
        have h2 : δ ≤ 1 - v.1 - v.2 := hv.2 2 (by decide)
        unfold dens
        rw [if_pos hv.1, prod_pt, mul_assoc, Real.mul_rpow h0.le (mul_nonneg (by linarith) (by linarith)),
          ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        have h3 : δ ^ 2 ≤ v.2 * (1 - v.1 - v.2) := by nlinarith
        calc (v.2 * (1 - v.1 - v.2)) ^ (a - 1) ≤ (δ ^ 2) ^ (a - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
          _ ≤ (δ ^ 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by positivity) (by nlinarith) (by linarith)
          _ = 1 / δ ^ 2 := by rw [Real.rpow_neg_one]; simp
    _ ≤ ∫⁻ v in Ioo 0 1 ×ˢ Ioo 0 1, ENNReal.ofReal (v.1 ^ (a - 1)) * ENNReal.ofReal (1 / δ ^ 2) :=
        lintegral_mono_set hsub
    _ = ENNReal.ofReal (1 / (a * δ ^ 2)) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (x ^ (a - 1))) (g := fun _ : ℝ => ENNReal.ofReal (1 / δ ^ 2)) (by fun_prop) (by fun_prop),
          lint_rpow ha one_pos, Real.one_rpow, lintegral_const]
        rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

/-! ### divergence estimates -/

lemma ae_pos (a : ℝ) : ∀ᵐ v ∂(mu a), ∀ i, 0 < pt v i := by
  unfold mu
  rw [ae_withDensity_iff (measurable_dens a)]
  refine Filter.Eventually.of_forall fun v hv => ?_
  by_contra h
  exact hv (by unfold dens; rw [if_neg h])

lemma sum_pt (v : ℝ × ℝ) : ∑ i, pt v i = 1 := by
  rw [Fin.sum_univ_three]; change v.1 + v.2 + (1 - v.1 - v.2) = 1; ring

lemma cover {δ : ℝ} (hδ : δ ≤ 1 / 4) {v : ℝ × ℝ} (h : ∀ i, 0 < pt v i) : ∃ j, v ∈ N δ j ∨ v ∈ B δ j := by
  have hs := sum_pt v
  rw [Fin.sum_univ_three] at hs
  simp only [N, B, mem_setOf_eq, h, implies_true, true_and]
  by_cases h0 : pt v 0 < δ <;> by_cases h1 : pt v 1 < δ <;> by_cases h2 : pt v 2 < δ <;> try simp only [not_lt] at h0 h1 h2
  · linarith
  · exact ⟨2, .inl (by intro i hi; fin_cases i <;> first | assumption | exact absurd rfl hi)⟩
  · exact ⟨1, .inl (by intro i hi; fin_cases i <;> first | assumption | exact absurd rfl hi)⟩
  · exact ⟨0, .inr (by intro i hi; fin_cases i <;> first | assumption | exact absurd rfl hi)⟩
  · exact ⟨0, .inl (by intro i hi; fin_cases i <;> first | assumption | exact absurd rfl hi)⟩
  · exact ⟨1, .inr (by intro i hi; fin_cases i <;> first | assumption | exact absurd rfl hi)⟩
  · exact ⟨2, .inr (by intro i hi; fin_cases i <;> first | assumption | exact absurd rfl hi)⟩
  · exact ⟨0, .inr (by intro i hi; fin_cases i <;> first | assumption | exact absurd rfl hi)⟩

/-- an upper bound for the divergence, from bounds on `-log q` -/
lemma D_le {p q : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hq : ∀ i, 0 < q i) {K : ℝ}
    (hK : ∑ i, p i * (-Real.log (q i)) ≤ K) : D p q ≤ ENNReal.ofReal K := by
  unfold D
  rw [if_pos fun i hi => absurd hi (hq i).ne']
  refine ENNReal.ofReal_le_ofReal (le_trans (Finset.sum_le_sum fun i _ => ?_) hK)
  refine mul_le_mul_of_nonneg_left ?_ (hp i).le
  rw [Real.log_div (hp i).ne' (hq i).ne']
  have h1 : p i ≤ 1 := by rw [← hs]; exact Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i)
  have := Real.log_nonpos (hp i).le h1
  linarith

/-- the three members used near the three vertices: `(1, 100 t, t²)` up to scale -/
noncomputable def q (t : ℝ) : Fin 3 → ℝ := ![1 / (1 + 100 * t + t ^ 2), 100 * t / (1 + 100 * t + t ^ 2), t ^ 2 / (1 + 100 * t + t ^ 2)]

/-- the exponential family of the counterexample -/
def E : Set (Fin 3 → ℝ) := expFamily ![1, 100, 1] ![0, 1, 2]

lemma q_mem {t : ℝ} (ht : 0 < t) : q t ∈ E := by
  refine ⟨Real.log t, fun i => ?_⟩
  have h2 : Real.exp (Real.log t * 2) = t ^ 2 := by
    rw [show Real.log t * 2 = Real.log t + Real.log t by ring, Real.exp_add, Real.exp_log ht, sq]
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [q, h2, Real.exp_log ht]

/-- `t = 10⁻⁴, 1, 10⁴` near the vertices `0, 1, 2` -/
noncomputable def tt : Fin 3 → ℝ := ![1 / 10000, 1, 10000]

lemma log_le {x : ℝ} (n : ℕ) (hx : 0 < x) (h : 1 / (2 : ℝ) ^ n ≤ x) : -Real.log x ≤ n := by
  have h1 := Real.log_le_log (by positivity) h
  rw [one_div, Real.log_inv, Real.log_pow] at h1
  have := Real.log_two_lt_d9
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

lemma q_far (j i : Fin 3) : 0 < q (tt j) i ∧ -Real.log (q (tt j) i) ≤ 27 := by
  have h : 0 < q (tt j) i ∧ 1 / (2 : ℝ) ^ 27 ≤ q (tt j) i := by
    fin_cases j <;> fin_cases i <;> simp [q, tt] <;> norm_num
  exact ⟨h.1, by simpa using log_le 27 h.1 h.2⟩

lemma q_near (j : Fin 3) : -Real.log (q (tt j) j) ≤ 1 / 50 := by
  have h : (50 / 51 : ℝ) ≤ q (tt j) j := by
    fin_cases j <;> simp [q, tt] <;> norm_num
  have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < q (tt j) j by linarith)
  have h2 : (q (tt j) j)⁻¹ ≤ 51 / 50 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  linarith

lemma E_far {v : ℝ × ℝ} (h : ∀ i, 0 < pt v i) : ⨅ q ∈ E, D (pt v) q ≤ ENNReal.ofReal 27 := by
  refine (iInf₂_le (q (tt 0)) (q_mem (by simp [tt]))).trans (D_le h (sum_pt v) (fun i => (q_far 0 i).1) ?_)
  calc ∑ i, pt v i * (-Real.log (q (tt 0) i)) ≤ ∑ i, pt v i * 27 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (q_far 0 i).2 (h i).le
    _ = 27 := by rw [← Finset.sum_mul, sum_pt, one_mul]

lemma E_near {v : ℝ × ℝ} {j : Fin 3} (h : v ∈ N (1 / 1000) j) : ⨅ q ∈ E, D (pt v) q ≤ ENNReal.ofReal (1 / 12) := by
  have ht : 0 < tt j := by fin_cases j <;> simp [tt]
  refine (iInf₂_le (q (tt j)) (q_mem ht)).trans (D_le h.1 (sum_pt v) (fun i => (q_far j i).1) ?_)
  have hj : pt v j ≤ 1 := by
    rw [← sum_pt v]; exact Finset.single_le_sum (fun i _ => (h.1 i).le) (Finset.mem_univ j)
  have h1 : ∀ i, pt v i * (-Real.log (q (tt j) i)) ≤ if i = j then 1 / 50 else 27 / 1000 := by
    intro i
    split_ifs with hi
    · subst hi
      nlinarith [q_near i, h.1 i, mul_le_mul_of_nonneg_left (q_near i) (h.1 i).le]
    · have := h.2 i hi
      nlinarith [q_far j i, h.1 i, mul_le_mul_of_nonneg_left (q_far j i).2 (h.1 i).le]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num

lemma xlogx {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 1000) : -(7 / 100) ≤ x * Real.log x := by
  have h1 := Real.one_sub_inv_le_log_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h1
  have h2 := Real.sq_sqrt hx.le
  have h3 := Real.sqrt_pos.2 hx
  have h4 : Real.sqrt x < 33 / 1000 := by
    rw [show (33 / 1000 : ℝ) = Real.sqrt ((33 / 1000) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt hx.le (by linarith)
  have h5 : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  nlinarith [mul_le_mul_of_nonneg_left h1 hx.le]

lemma M_near {k : ℕ} {c : Fin 3 → Fin k} {j l : Fin 3} (hjl : l ≠ j) (hc : c l = c j) {v : ℝ × ℝ}
    (h : v ∈ N (1 / 1000) j) : ENNReal.ofReal (1 / 2) ≤ ⨅ q ∈ partitionModel c, D (pt v) q := by
  refine le_iInf₂ fun q hq => ?_
  obtain ⟨h0, h1, h2⟩ := hq
  unfold D
  split_ifs with hz
  swap
  · exact le_top
  have hq0 : ∀ i, 0 < q i := fun i => lt_of_le_of_ne (h0 i) fun he => (h.1 i).ne' (hz i he.symm)
  have hq1 : ∀ i, q i ≤ 1 := fun i => by
    rw [← h1]; exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)
  have hhalf : q j ≤ 1 / 2 := by
    have h3 : q l + q j ≤ 1 := by
      rw [← h1, ← Finset.sum_pair hjl]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h0 i
    rw [h2 l j hc] at h3; linarith
  refine ENNReal.ofReal_le_ofReal ?_
  have hpj : 998 / 1000 ≤ pt v j := by
    have hs := sum_pt v
    rw [Fin.sum_univ_three] at hs
    have a := h.2 0; have b := h.2 1; have c := h.2 2
    fin_cases j
    · have := b (by decide); have := c (by decide); change _ ≤ pt v 0; linarith
    · have := a (by decide); have := c (by decide); change _ ≤ pt v 1; linarith
    · have := a (by decide); have := b (by decide); change _ ≤ pt v 2; linarith
  have h4 : ∀ i, (if i = j then 64 / 100 else -(7 / 100) : ℝ) ≤ pt v i * Real.log (pt v i / q i) := by
    intro i
    rw [Real.log_div (h.1 i).ne' (hq0 i).ne']
    split_ifs with hi
    · subst hi
      have a1 : Real.log (q i) ≤ -Real.log 2 := by
        rw [← Real.log_inv]; exact Real.log_le_log (hq0 i) (by linarith)
      have a2 := Real.one_sub_inv_le_log_of_pos (h.1 i)
      have a3 : (pt v i)⁻¹ ≤ 1000 / 998 := by
        rw [inv_le_comm₀ (h.1 i) (by norm_num)]; norm_num; linarith
      have a4 := Real.log_two_gt_d9
      have a5 : 65 / 100 ≤ Real.log (pt v i) - Real.log (q i) := by linarith
      nlinarith
    · have a1 := xlogx (h.1 i) (h.2 i hi)
      have a2 := Real.log_nonpos (h0 i) (hq1 i)
      nlinarith [mul_nonneg (h.1 i).le (neg_nonneg.2 a2)]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => h4 i)
  fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num

/-! ### the comparison -/

/-- mass away from the vertices is negligible -/
lemma mass {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10 ^ 16) :
    ENNReal.ofReal 81 * mu a (B (1 / 1000) 0) < ENNReal.ofReal (1 / 4) * mu a (N (1 / 1000) 2) := by
  have h1 := B0_bound ha (by linarith) (show (0 : ℝ) < 1 / 1000 by norm_num) (by norm_num)
  have h2 := (N2_bounds ha (by linarith) (show (0 : ℝ) < 1 / 1000 by norm_num) (by norm_num)).1
  refine (mul_le_mul_right h1 _).trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_right h2 _))
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have h3 : (1 / 1000 : ℝ) ≤ (1 / 1000 : ℝ) ^ a := by
    calc (1 / 1000 : ℝ) = (1 / 1000 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have h4 : ((1 / 1000 : ℝ) / a) ^ 2 ≤ ((1 / 1000 : ℝ) ^ a / a) ^ 2 := by gcongr
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h4 (by norm_num))
  rw [show 81 * (1 / (a * (1 / 1000 : ℝ) ^ 2)) = 81000000 / a by field_simp; norm_num,
    show 1 / 4 * ((1 / 1000 : ℝ) / a) ^ 2 = (1 / 4000000 / a) / a by field_simp; norm_num,
    div_lt_div_iff_of_pos_right ha, lt_div_iff₀ ha]
  linarith

lemma mu_finite {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) : mu a (N δ 2) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) (N2_bounds ha ha' h0 h1).2

lemma upper {a : ℝ} : ∫⁻ v, ⨅ q ∈ E, D (pt v) q ∂(mu a) ≤
    ENNReal.ofReal (1 / 4) * mu a (N (1 / 1000) 2) + ENNReal.ofReal 81 * mu a (B (1 / 1000) 0) := by
  calc ∫⁻ v, ⨅ q ∈ E, D (pt v) q ∂(mu a)
      ≤ ∫⁻ v, ∑ j : Fin 3, ((N (1 / 1000) j).indicator (fun _ => ENNReal.ofReal (1 / 12)) v
          + (B (1 / 1000) j).indicator (fun _ => ENNReal.ofReal 27) v) ∂(mu a) := by
        refine lintegral_mono_ae ((ae_pos a).mono fun v hv => ?_)
        obtain ⟨j, hj | hj⟩ := cover (δ := 1 / 1000) (by norm_num) hv
        · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j))
          rw [indicator_of_mem hj]; exact le_add_right (E_near hj)
        · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j))
          rw [indicator_of_mem hj]; exact le_add_left (E_far hv)
    _ = _ := by
        rw [lintegral_finsetSum (f := fun (j : Fin 3) v => (N (1 / 1000) j).indicator (fun _ => ENNReal.ofReal (1 / 12)) v
          + (B (1 / 1000) j).indicator (fun _ => ENNReal.ofReal 27) v) _ fun j _ =>
          (measurable_const.indicator (meas_N _ j)).add (measurable_const.indicator (meas_B _ j))]
        have : ∀ j : Fin 3, ∫⁻ v, ((N (1 / 1000) j).indicator (fun _ => ENNReal.ofReal (1 / 12)) v
          + (B (1 / 1000) j).indicator (fun _ => ENNReal.ofReal 27) v) ∂(mu a)
            = ENNReal.ofReal (1 / 12) * mu a (N (1 / 1000) 2) + ENNReal.ofReal 27 * mu a (B (1 / 1000) 0) := by
          intro j
          rw [lintegral_add_left (measurable_const.indicator (meas_N _ j)), lintegral_indicator_const (meas_N _ j),
            lintegral_indicator_const (meas_B _ j), mu_N, mu_B]
        simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- **Theorem.** For every sufficiently small `a > 0`, the exponential family `E` (dimension 1 on
three points) has strictly smaller expected divergence than every partition model with two blocks. -/
theorem partition_models_not_optimal {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10 ^ 16) (c : Fin 3 → Fin 2) :
    expected a E < expected a (partitionModel c) := by
  obtain ⟨l, j, hjl, hc⟩ : ∃ l j, l ≠ j ∧ c l = c j := by
    obtain ⟨l, j, h1, h2⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    exact ⟨l, j, h1, h2⟩
  have hfin := mu_finite ha (by linarith) (1 / 1000) (by norm_num) (by norm_num)
  have hm := mass ha ha'
  have hmain : ∫⁻ v, ⨅ q ∈ E, D (pt v) q ∂(mu a) < ∫⁻ v, ⨅ q ∈ partitionModel c, D (pt v) q ∂(mu a) := by
    refine upper.trans_lt (lt_of_lt_of_le (ENNReal.add_lt_add_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hm) ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    calc ENNReal.ofReal (1 / 4 + 1 / 4) * mu a (N (1 / 1000) 2)
        = ∫⁻ v in N (1 / 1000) j, ENNReal.ofReal (1 / 2) ∂(mu a) := by
          rw [setLIntegral_const, mu_N a _ j]; norm_num
      _ ≤ ∫⁻ v in N (1 / 1000) j, ⨅ q ∈ partitionModel c, D (pt v) q ∂(mu a) :=
          setLIntegral_mono' (meas_N _ j) fun v hv => M_near hjl hc hv
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h0 : mu a univ ≠ 0 := by
    intro h
    have : mu a (N (1 / 1000) 2) = 0 := measure_mono_null (subset_univ _) h
    rw [this] at hm; simp at hm
  have ht : mu a univ ≠ ⊤ := by
    have h1 : mu a univ ≤ ∑ j : Fin 3, (mu a (N (1 / 1000) j) + mu a (B (1 / 1000) j)) := by
      calc mu a univ ≤ mu a (⋃ j : Fin 3, (N (1 / 1000) j ∪ B (1 / 1000) j)) := by
            refine measure_mono_ae ((ae_pos a).mono fun v hv _ => ?_)
            obtain ⟨j, hj⟩ := cover (δ := 1 / 1000) (by norm_num) hv
            exact mem_iUnion.2 ⟨j, hj⟩
        _ ≤ ∑ j : Fin 3, mu a (N (1 / 1000) j ∪ B (1 / 1000) j) := measure_iUnion_fintype_le _ _
        _ ≤ _ := Finset.sum_le_sum fun j _ => measure_union_le _ _
    refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun j _ => ENNReal.add_ne_top.2 ⟨?_, ?_⟩) h1
    · rw [mu_N]; exact hfin
    · rw [mu_B]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (B0_bound ha (by linarith) (show (0 : ℝ) < 1 / 1000 by norm_num) (by norm_num))
  unfold expected Dir
  rw [lintegral_smul_measure, lintegral_smul_measure]
  exact ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.2 ht) (ENNReal.inv_ne_top.2 h0) hmain

/-- **The Montúfar–Rauh conjecture is false** already for three points and dimension 1. -/
theorem conjecture_false : ¬ ∀ (a : ℝ) (_ : 0 < a) (ν T : Fin 3 → ℝ) (_ : ∀ i, 0 < ν i) (_ : ∃ i j, T i ≠ T j),
    ∃ c : Fin 3 → Fin 2, Function.Surjective c ∧ expected a (partitionModel c) ≤ expected a (expFamily ν T) := by
  intro h
  obtain ⟨c, _, hc⟩ := h (1 / 10 ^ 16) (by norm_num) ![1, 100, 1] ![0, 1, 2]
    (by intro i; fin_cases i <;> simp) ⟨0, 1, by simp⟩
  exact absurd hc (not_le.2 (partition_models_not_optimal (by norm_num) le_rfl c))

end PartitionModel
#print axioms PartitionModel.partition_models_not_optimal
#print axioms PartitionModel.conjecture_false
