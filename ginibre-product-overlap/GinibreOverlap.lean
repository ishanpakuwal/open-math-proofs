/-
# Eigenvector overlap of a product of Ginibre matrices

AI-assisted proof (Claude)

Z. Burda, B. J. Spisak and P. Vivo, "Eigenvector statistics of the product of Ginibre matrices",
Phys. Rev. E 95, 022134 (2017), arXiv:1610.09184, Eq. (59), conjecture: for the product of `m` independent complex
Ginibre matrices of size `N`, the mean diagonal overlap of left and right eigenvectors is `1 + (m/2) (N - 1)`.

`Gin.overlap` proves this for all `m ≥ 1` and `N = n + 1 ≥ 1`, with the average written in the generalized Schur form that
the paper uses as its starting point (its Eqs. (17) to (27)): `m` upper triangular matrices with independent standard complex Gaussian entries,
weighted by `∏_{a<b} |Λ_b - Λ_a|²`. The reduction of the Ginibre average to this form (a known change of variables) is not in this file.

* `γ`: standard complex Gaussian; `πκ`: product measure for all matrix entries; `tri`, `prodTri`, `Λ`, `weight`.
* `Gin.weight_integral`: the normalisation constant.
* `Gin.overlap`: the main theorem. Nothing is assumed.
-/
import Mathlib

section GB
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace Gin

/-- Standard complex Gaussian measure on `ℂ`: density `π⁻¹ exp (-|z|²)`. -/
noncomputable def γ : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))

lemma γ_int (f : ℂ → ℂ) : ∫ z, f z ∂γ = ∫ z, ((Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) * f z := by
  unfold γ
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

lemma γ_intR (f : ℂ → ℝ) : ∫ z, f z ∂γ = ∫ z, (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) * f z := by
  unfold γ
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma normMoment (n : ℕ) : ∫ z, ‖z‖ ^ n ∂γ = Real.Gamma ((n + 2) / 2) := by
  rw [γ_intR]
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := n) (by norm_num) (lt_of_lt_of_le (by norm_num) n.cast_nonneg)
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  simp_rw [mul_comm (Real.exp _)]
  rw [h]
  field_simp

instance : IsProbabilityMeasure γ := by
  have h := normMoment 0
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, Nat.cast_zero, zero_add] at h
  rw [show (2:ℝ)/2 = 1 by norm_num, Real.Gamma_one] at h
  constructor
  rw [Measure.real, ENNReal.toReal_eq_one_iff] at h
  exact h

lemma normMoment_int (n : ℕ) : Integrable (fun z : ℂ => ‖z‖ ^ n) γ := by
  by_contra h
  have := integral_undef h
  rw [normMoment] at this
  exact (Real.Gamma_pos_of_pos (by positivity)).ne' this

lemma moment_diag (a : ℕ) : ∫ z, z ^ a * conj z ^ a ∂γ = (a.factorial : ℂ) := by
  have : ∀ z : ℂ, z ^ a * conj z ^ a = ((‖z‖ ^ (2 * a) : ℝ) : ℂ) := by
    intro z
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]; push_cast; rfl
  simp_rw [this]
  rw [integral_complex_ofReal, normMoment]
  rw [show ((2 * a : ℕ) + 2 : ℝ) / 2 = a + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  simp

lemma moment_off {a b : ℕ} (hab : a ≠ b) : ∫ z, z ^ a * conj z ^ b ∂γ = 0 := by
  rw [γ_int]
  set I := ∫ z : ℂ, ((Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) * (z ^ a * conj z ^ b) with hI
  have key : ∀ w : Circle, I = (w : ℂ) ^ a * conj (w : ℂ) ^ b * I := by
    intro w
    conv_lhs => rw [hI, ← (rotation w).measurePreserving.integral_comp' (f := (rotation w).toMeasurableEquiv)]
    rw [hI, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [rotation_apply]
    ring
  have h := key (Circle.exp (Real.pi / ((a:ℝ) - b)))
  have hne : ((a:ℝ) - b) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  have h2 : ((Circle.exp (Real.pi / ((a:ℝ) - b)) : Circle) : ℂ) ^ a * conj ((Circle.exp (Real.pi / ((a:ℝ) - b)) : Circle) : ℂ) ^ b = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
    congr 1
    have : ((a:ℂ) - b) ≠ 0 := by exact_mod_cast hne
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp
    ring
  rw [h2] at h
  have : (2:ℂ) * I = 0 := by linear_combination h
  simpa using this

lemma moment (a b : ℕ) : ∫ z, z ^ a * conj z ^ b ∂γ = if a = b then (a.factorial : ℂ) else 0 := by
  split_ifs with h
  · subst h; exact moment_diag a
  · exact moment_off h

/-- All moments finite. -/
def Nice {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℂ) : Prop := ∀ p : ℕ, MemLp f p μ

section
variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {ν : Measure F}

lemma Nice.integrable {f : E → ℂ} (h : Nice μ f) : Integrable f μ := by
  have := h 1
  rw [Nat.cast_one] at this
  exact memLp_one_iff_integrable.1 this

lemma Nice.const [IsFiniteMeasure μ] (c : ℂ) : Nice μ (fun _ => c) := fun _ => memLp_const c

lemma Nice.add {f g : E → ℂ} (hf : Nice μ f) (hg : Nice μ g) : Nice μ (fun x => f x + g x) := fun p => (hf p).add (hg p)

lemma Nice.sub {f g : E → ℂ} (hf : Nice μ f) (hg : Nice μ g) : Nice μ (fun x => f x - g x) := fun p => (hf p).sub (hg p)

lemma Nice.mul {f g : E → ℂ} (hf : Nice μ f) (hg : Nice μ g) : Nice μ (fun x => f x * g x) := by
  intro p
  have : ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
    constructor
    push_cast
    rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  exact MemLp.mul (p := ((2 * p : ℕ) : ℝ≥0∞)) (q := ((2 * p : ℕ) : ℝ≥0∞)) (hf (2 * p)) (hg (2 * p))

lemma Nice.conj {f : E → ℂ} (hf : Nice μ f) : Nice μ (fun x => conj (f x)) := fun p => (hf p).star

lemma Nice.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} (hf : ∀ i ∈ s, Nice μ (f i)) : Nice μ (fun x => ∑ i ∈ s, f i x) :=
  fun p => memLp_finsetSum s fun i hi => hf i hi p

lemma Nice.prod [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} (hf : ∀ i ∈ s, Nice μ (f i)) :
    Nice μ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Nice.const 1
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))

lemma Nice.pow [IsFiniteMeasure μ] {f : E → ℂ} (hf : Nice μ f) (n : ℕ) : Nice μ (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using Nice.const 1
  | succ n ih => simp_rw [pow_succ]; exact ih.mul hf

lemma Nice.comp {f : F → ℂ} (hf : Nice ν f) {g : E → F} (hg : MeasurePreserving g μ ν) : Nice μ (fun x => f (g x)) :=
  fun p => (hf p).comp_measurePreserving hg

lemma nice_id : Nice γ (fun z => z) := by
  intro p
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.cast_zero, memLp_zero_iff_aestronglyMeasurable]; exact (aestronglyMeasurable_id (μ := γ) (α := ℂ))
  · rw [← integrable_norm_rpow_iff (by fun_prop) (by simpa using hp.ne') (by simp)]
    simpa using normMoment_int p
end

section column
variable {m N : ℕ}

/-- The Gaussian measure on one column of each of the `m` matrices. -/
noncomputable def κ (m N : ℕ) : Measure (Fin m → Fin N → ℂ) := Measure.pi fun _ => Measure.pi fun _ => γ

instance : IsProbabilityMeasure (κ m N) := by unfold κ; infer_instance

lemma nice_entry (j : Fin m) (r : Fin N) : Nice (κ m N) (fun w => w j r) := by
  have h1 : MeasurePreserving (fun w : Fin m → Fin N → ℂ => w j) (κ m N) (Measure.pi fun _ => γ) :=
    measurePreserving_eval _ j
  have h2 : MeasurePreserving (fun w : Fin N → ℂ => w r) (Measure.pi fun _ => γ) γ :=
    measurePreserving_eval (μ := fun _ : Fin N => γ) r
  exact nice_id.comp (h2.comp h1)

lemma mono (α β : Fin m → Fin N → ℕ) :
    ∫ w, ∏ j, ∏ r, (w j r ^ α j r * conj (w j r) ^ β j r) ∂(κ m N)
      = ∏ j, ∏ r, if α j r = β j r then ((α j r).factorial : ℂ) else 0 := by
  unfold κ
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun j (v : Fin N → ℂ) => ∏ r, (v r ^ α j r * conj (v r) ^ β j r))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun r (z : ℂ) => z ^ α j r * conj z ^ β j r)]
  exact Finset.prod_congr rfl fun r _ => moment _ _

/-- `∫ Λ^a conj Λ^b`. -/
lemma col_diag (c : Fin N) (hm : 0 < m) (a b : ℕ) :
    ∫ w, (∏ j, w j c) ^ a * conj (∏ j, w j c) ^ b ∂(κ m N) = if a = b then ((a.factorial : ℂ)) ^ m else 0 := by
  have h := mono (m := m) (N := N) (fun _ r => if r = c then a else 0) (fun _ r => if r = c then b else 0)
  have e1 : ∀ w : Fin m → Fin N → ℂ, ∏ j, ∏ r, (w j r ^ (if r = c then a else 0) * conj (w j r) ^ (if r = c then b else 0))
      = (∏ j, w j c) ^ a * conj (∏ j, w j c) ^ b := by
    intro w
    have : ∀ j, ∏ r, (w j r ^ (if r = c then a else 0) * conj (w j r) ^ (if r = c then b else 0)) = w j c ^ a * conj (w j c) ^ b := by
      intro j
      rw [Finset.prod_eq_single c]
      · simp
      · intro r _ hr; simp [hr]
      · simp
    simp_rw [this]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, map_prod]
  simp_rw [e1] at h
  rw [h]
  have : ∀ j : Fin m, (∏ r : Fin N, if (if r = c then a else 0) = (if r = c then b else 0) then (((if r = c then a else 0 : ℕ)).factorial : ℂ) else 0)
      = if a = b then (a.factorial : ℂ) else 0 := by
    intro j
    rw [Finset.prod_eq_single c]
    · simp
    · intro r _ hr; simp [hr]
    · simp
  rw [Finset.prod_congr rfl fun j _ => this j]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs
  · rfl
  · exact zero_pow hm.ne'

/-- exponents of one term of the off-diagonal Gaussian sum -/
def ex (c : Fin N) (a : ℕ) (d : Fin m) (r : Fin N) (j : Fin m) (q : Fin N) : ℕ :=
  if q = c then a + (if d < j then 1 else 0) else if q = r ∧ j = d then 1 else 0

lemma ex_prod (c : Fin N) (a : ℕ) (d : Fin m) (r : Fin N) (hr : r ≠ c) (w : Fin m → Fin N → ℂ) :
    ∏ j, ∏ q, w j q ^ ex c a d r j q = (∏ j, w j c) ^ a * (w d r * ∏ j ∈ Finset.Ioi d, w j c) := by
  have : ∀ j, ∏ q, w j q ^ ex c a d r j q = w j c ^ a * ((if j = d then w d r else 1) * (if d < j then w j c else 1)) := by
    intro j
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
    rw [Finset.prod_eq_single_of_mem r (by simp [hr])]
    · by_cases h : j = d
      · subst h; simp [ex, hr]
      · by_cases h2 : d < j <;> simp [ex, hr, h, h2, pow_succ]
    · intro q hq hqr
      have : q ≠ c := by simpa using hq
      simp [ex, this, hqr]
  simp_rw [this]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_ite_eq' Finset.univ d (fun _ => w d r)]
  congr 2
  · simp
  · rw [← Finset.prod_filter]; congr 1; ext j; simp

lemma ex_int (c : Fin N) (a b : ℕ) (d d' : Fin m) (r r' : Fin N) (hr : r ≠ c) (hr' : r' ≠ c) :
    ∫ w, (∏ j, w j c) ^ a * (w d r * ∏ j ∈ Finset.Ioi d, w j c) *
        conj ((∏ j, w j c) ^ b * (w d' r' * ∏ j ∈ Finset.Ioi d', w j c)) ∂(κ m N)
      = if a = b ∧ d = d' ∧ r = r' then (a.factorial : ℂ) ^ m * (a + 1) ^ (m - 1 - (d : ℕ)) else 0 := by
  have h := mono (m := m) (N := N) (ex c a d r) (ex c b d' r')
  simp_rw [Finset.prod_mul_distrib, ex_prod c a d r hr] at h
  have e2 : ∀ w : Fin m → Fin N → ℂ, ∏ j, ∏ q, conj (w j q) ^ ex c b d' r' j q
      = conj ((∏ j, w j c) ^ b * (w d' r' * ∏ j ∈ Finset.Ioi d', w j c)) := by
    intro w
    rw [← ex_prod c b d' r' hr']
    simp [map_prod]
  simp_rw [e2] at h
  rw [h]
  by_cases hdr : d = d' ∧ r = r'
  · obtain ⟨rfl, rfl⟩ := hdr
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, and_self]
      have : ∀ j, ∏ q, ((ex c a d r j q).factorial : ℂ) = a.factorial * (if d < j then ((a:ℂ) + 1) else 1) := by
        intro j
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), Finset.prod_eq_one]
        · by_cases h2 : d < j <;> simp [ex, h2, Nat.factorial_succ]
          ring
        · intro q hq
          have : q ≠ c := by simpa using hq
          simp only [ex, this, ite_false]
          split_ifs <;> simp
      simp_rw [this]
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const, Finset.prod_const]
      congr 2
      · simp
      · rw [show (Finset.univ.filter fun j => d < j) = Finset.Ioi d by ext; simp, Fin.card_Ioi]
    · simp only [hab, false_and, ite_false]
      apply Finset.prod_eq_zero (Finset.mem_univ d)
      apply Finset.prod_eq_zero (Finset.mem_univ c)
      simp [ex, hab]
  · rw [ite_eq_right (by tauto)]
    apply Finset.prod_eq_zero (Finset.mem_univ d)
    apply Finset.prod_eq_zero (Finset.mem_univ r)
    rw [ite_eq_right]
    have : ¬ (r = r' ∧ d = d') := by tauto
    simp [ex, hr, this]

/-- Second moment of the new component of the left eigenvector. -/
lemma col_quad (c : Fin N) (a b : ℕ) (A : Fin m → ℂ) (l : Fin m → Fin N → ℂ) (hl : ∀ d, l d c = 0) :
    ∫ w, (∏ j, w j c) ^ a * conj (∏ j, w j c) ^ b *
        ((∑ d, A d * (∑ r, l d r * w d r) * ∏ j ∈ Finset.Ioi d, w j c) *
          conj (∑ d, A d * (∑ r, l d r * w d r) * ∏ j ∈ Finset.Ioi d, w j c)) ∂(κ m N)
      = if a = b then (a.factorial : ℂ) ^ m * ∑ d : Fin m, (a + 1) ^ (m - 1 - (d : ℕ)) * (A d * conj (A d)) * ∑ r, l d r * conj (l d r) else 0 := by
  have e : ∀ w : Fin m → Fin N → ℂ, (∏ j, w j c) ^ a * conj (∏ j, w j c) ^ b *
        ((∑ d, A d * (∑ r, l d r * w d r) * ∏ j ∈ Finset.Ioi d, w j c) *
          conj (∑ d, A d * (∑ r, l d r * w d r) * ∏ j ∈ Finset.Ioi d, w j c))
      = ∑ d, ∑ r, ∑ d', ∑ r', (A d * l d r * conj (A d' * l d' r')) *
        ((∏ j, w j c) ^ a * (w d r * ∏ j ∈ Finset.Ioi d, w j c) *
        conj ((∏ j, w j c) ^ b * (w d' r' * ∏ j ∈ Finset.Ioi d', w j c))) := by
    intro w
    have s1 : ∀ (k : ℕ), (∏ j, w j c) ^ k * (∑ d, A d * (∑ r, l d r * w d r) * ∏ j ∈ Finset.Ioi d, w j c)
        = ∑ d, ∑ r, A d * l d r * ((∏ j, w j c) ^ k * (w d r * ∏ j ∈ Finset.Ioi d, w j c)) := by
      intro k
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    have : ∀ X Y Z : ℂ, X ^ a * conj X ^ b * (Z * conj Z) = (X ^ a * Z) * conj (X ^ b * Z) := by
      intro X Y Z; simp; ring
    rw [this _ 0, s1 a, s1 b, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [map_mul (starRingEnd ℂ) (A d' * l d' r')]
    ring
  simp_rw [e]
  have nt : ∀ k (d : Fin m) (r : Fin N), Nice (κ m N) (fun w => (∏ j, w j c) ^ k * (w d r * ∏ j ∈ Finset.Ioi d, w j c)) := fun k d r =>
    ((Nice.prod _ fun j _ => nice_entry j c).pow k).mul ((nice_entry d r).mul (Nice.prod _ fun j _ => nice_entry j c))
  have nn : ∀ (d : Fin m) (r : Fin N) (d' : Fin m) (r' : Fin N), Nice (κ m N) (fun w => (A d * l d r * conj (A d' * l d' r')) *
        ((∏ j, w j c) ^ a * (w d r * ∏ j ∈ Finset.Ioi d, w j c) *
        conj ((∏ j, w j c) ^ b * (w d' r' * ∏ j ∈ Finset.Ioi d', w j c)))) := fun d r d' r' =>
    (Nice.const _).mul ((nt a d r).mul (nt b d' r').conj)
  rw [integral_finsetSum _ fun d _ => (Nice.sum _ fun r _ => Nice.sum _ fun d' _ => Nice.sum _ fun r' _ => nn d r d' r').integrable]
  have step : ∀ d : Fin m, ∫ w, ∑ r, ∑ d', ∑ r', (A d * l d r * conj (A d' * l d' r')) *
        ((∏ j, w j c) ^ a * (w d r * ∏ j ∈ Finset.Ioi d, w j c) *
        conj ((∏ j, w j c) ^ b * (w d' r' * ∏ j ∈ Finset.Ioi d', w j c))) ∂(κ m N)
      = ∑ r, if a = b then (A d * l d r * conj (A d * l d r)) * ((a.factorial : ℂ) ^ m * (a + 1) ^ (m - 1 - (d : ℕ))) else 0 := by
    intro d
    rw [integral_finsetSum _ fun r _ => (Nice.sum _ fun d' _ => Nice.sum _ fun r' _ => nn d r d' r').integrable]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun d' _ => (Nice.sum _ fun r' _ => nn d r d' r').integrable]
    simp_rw [integral_finsetSum _ fun r' _ => (nn d r _ r').integrable, integral_const_mul]
    by_cases hr : r = c
    · subst hr; simp [hl]
    have : ∀ d' r', (A d * l d r * conj (A d' * l d' r')) * ∫ w, ((∏ j, w j c) ^ a * (w d r * ∏ j ∈ Finset.Ioi d, w j c) *
        conj ((∏ j, w j c) ^ b * (w d' r' * ∏ j ∈ Finset.Ioi d', w j c))) ∂(κ m N)
        = if d = d' then if r = r' then if a = b then (A d * l d r * conj (A d * l d r)) * ((a.factorial : ℂ) ^ m * (a + 1) ^ (m - 1 - (d : ℕ))) else 0 else 0 else 0 := by
      intro d' r'
      by_cases hr' : r' = c
      · subst hr'; simp [hl, hr]
      rw [ex_int c a b d d' r r' hr hr']
      by_cases h1 : d = d'
      · subst h1
        by_cases h2 : r = r'
        · subst h2; by_cases h3 : a = b <;> simp [h3]
        · simp [h2]
      · simp [h1]
    simp_rw [this]
    simp
  simp_rw [step]
  split_ifs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_mul]; ring
  · simp
end column
end Gin
end GB

section GP
open Polynomial
/-! polynomial identities -/
namespace Gin
section poly
variable {A : Type*} [CommRing A]

/-- `H_n = ∑_{d<m} n^{m-1-d} X^d` -/
noncomputable def H (m n : ℕ) : ℂ[X] := ∑ d ∈ Finset.range m, (n : ℂ[X]) ^ (m - 1 - d) * X ^ d

lemma H_mul (m n : ℕ) : H m n * ((n : ℂ[X]) - X) = (n : ℂ[X]) ^ m - X ^ m := by
  have := geom_sum₂_mul (X : ℂ[X]) (n : ℂ[X]) m
  have e : H m n = ∑ i ∈ Finset.range m, (X : ℂ[X]) ^ i * (n : ℂ[X]) ^ (m - 1 - i) := by
    unfold H; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]; linear_combination -this

/-- `K_n` -/
noncomputable def K (m : ℕ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => ((n + 1 : ℕ) : ℂ[X]) ^ m * K m n + X * X ^ (m * n) * H m (n + 1)

/-- closed form of the determinants -/
noncomputable def Dc (m n : ℕ) : ℂ[X] := (((n + 1 : ℕ) : ℂ[X]) - X) * K m n + X * X ^ (m * n)

lemma Dc_succ (m n : ℕ) : Dc m (n + 1) = ((n + 1 : ℕ) : ℂ[X]) ^ m * Dc m n + K m (n + 1) := by
  have h := H_mul m (n + 1)
  simp only [Dc, K]
  push_cast at h ⊢
  rw [show m * (n + 1) = m * n + m by ring, pow_add]
  linear_combination (X * X ^ (m * n)) * h

lemma K_succ (m n : ℕ) : K m (n + 1) = H m (n + 1) * Dc m n + X ^ m * K m n := by
  have h := H_mul m (n + 1)
  simp only [Dc, K]
  push_cast at h ⊢
  linear_combination (-K m n) * h

lemma Dc_zero (m : ℕ) : Dc m 0 = 1 := by simp [Dc, K]

lemma Dc_one (m : ℕ) : Dc m 1 = X ^ m + 1 + H m 1 := by
  rw [Dc_succ, K_succ, Dc_zero]; simp [K]; ring

lemma Dc_rec (m n : ℕ) : Dc m (n + 2) = (X ^ m + ((n + 2 : ℕ) : ℂ[X]) ^ m + H m (n + 2)) * Dc m (n + 1)
    - X ^ m * ((n + 1 : ℕ) : ℂ[X]) ^ m * Dc m n := by
  rw [Dc_succ m (n + 1), K_succ m (n + 1)]
  linear_combination (-X ^ m) * Dc_succ m n

/-- `w d = ∏_{e<d} (⌊e/m⌋ + 1)`: the Gaussian average of the product of `d` cyclically consecutive `|x_j|²`. -/
def wt (m d : ℕ) : ℕ := ∏ e ∈ Finset.range d, (e / m + 1)

/-- the linear functional `X^d ↦ wt d` -/
noncomputable def Φ (m : ℕ) : ℂ[X] →ₗ[ℂ] ℂ := Polynomial.lsum fun d => (wt m d : ℂ) • LinearMap.id

lemma Φ_mono (m d : ℕ) (c : ℂ) : Φ m (monomial d c) = c * wt m d := by
  simp [Φ, Polynomial.lsum_apply, Polynomial.sum_monomial_index, mul_comm]

lemma wt_add (m n j : ℕ) (hj : j ≤ m) (hm : 0 < m) : wt m (m * n + j) = wt m (m * n) * (n + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, wt, Finset.prod_range_succ, ← wt, ih (by omega), pow_succ, mul_assoc]
    congr 3
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]

lemma wt_mul (m n : ℕ) (hm : 0 < m) : wt m (m * n) = n.factorial ^ m := by
  induction n with
  | zero => simp [wt]
  | succ n ih => rw [mul_add, mul_one, wt_add m n m le_rfl hm, ih, Nat.factorial_succ, mul_pow, mul_comm]

lemma Φ_nat (m n k : ℕ) (p : ℂ[X]) : Φ m ((n : ℂ[X]) ^ k * p) = (n : ℂ) ^ k * Φ m p := by
  have : (n : ℂ[X]) ^ k * p = ((n : ℂ) ^ k) • p := by
    rw [Polynomial.smul_eq_C_mul]; simp
  rw [this, map_smul, smul_eq_mul]

lemma Φ_K (m n : ℕ) (hm : 0 < m) : Φ m (K m n) = (n.factorial : ℂ) ^ m * (1 + m * n) := by
  induction n with
  | zero => have := Φ_mono m 0 1; simp [wt] at this; simp [K, this]
  | succ n ih =>
    rw [K, map_add, Φ_nat, ih]
    have : Φ m (X * X ^ (m * n) * H m (n + 1)) = ((n + 1 : ℕ) : ℂ) ^ m * (n.factorial : ℂ) ^ m * m := by
      rw [H, Finset.mul_sum, map_sum]
      have : ∀ d ∈ Finset.range m, Φ m (X * X ^ (m * n) * (((n + 1 : ℕ) : ℂ[X]) ^ (m - 1 - d) * X ^ d)) = ((n + 1 : ℕ) : ℂ) ^ m * (n.factorial : ℂ) ^ m := by
        intro d hd
        have hd := Finset.mem_range.1 hd
        rw [show X * X ^ (m * n) * (((n + 1 : ℕ) : ℂ[X]) ^ (m - 1 - d) * X ^ d) = ((n + 1 : ℕ) : ℂ[X]) ^ (m - 1 - d) * monomial (m * n + (d + 1)) 1 by
          rw [← X_pow_eq_monomial]; ring, Φ_nat, Φ_mono, wt_add m n (d + 1) hd hm, wt_mul m n hm]
        have : ((n + 1 : ℕ) : ℂ) ^ m = ((n + 1 : ℕ) : ℂ) ^ (m - 1 - d) * ((n + 1 : ℕ) : ℂ) ^ (d + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [this]; push_cast; ring
      rw [Finset.sum_congr rfl this]; simp; ring
    rw [this, Nat.factorial_succ]; push_cast; simp only [mul_pow]; ring

/-- the final sum -/
lemma Φ_Dc (m n : ℕ) (hm : 0 < m) : Φ m (Dc m n) = (n.factorial : ℂ) ^ m * ((n + 1) * (1 + m * n / 2)) := by
  induction n with
  | zero => have := Φ_mono m 0 1; simp [wt] at this; simp [Dc_zero, this]
  | succ n ih =>
    rw [Dc_succ, map_add, Φ_nat, ih, Φ_K m _ hm, Nat.factorial_succ]; push_cast; simp only [mul_pow]; ring

/-- the matrix of averaged one-column weights, as polynomials -/
noncomputable def G (m : ℕ) (L L' : ℂ) (a b : ℕ) : ℂ[X] :=
  if a = b then (a.factorial : ℂ[X]) ^ m * (C (L * L') + ((a + 1 : ℕ) : ℂ[X]) ^ m + H m (a + 1))
  else if a + 1 = b then -(C L' * (b.factorial : ℂ[X]) ^ m)
  else if a = b + 1 then -(C L * (a.factorial : ℂ[X]) ^ m) else 0

noncomputable def Gm (m : ℕ) (L L' : ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ[X] := .of fun i j => G m L L' i j

lemma Gm_succ_minor (m : ℕ) (L L' : ℂ) (n : ℕ) :
    (Gm m L L' (n + 1)).submatrix (Fin.last n).succAbove (Fin.last n).succAbove = Gm m L L' n := by
  ext i j; simp [Gm]

lemma det_rec (m : ℕ) (L L' : ℂ) (n : ℕ) : (Gm m L L' (n + 2)).det
    = G m L L' (n + 1) (n + 1) * (Gm m L L' (n + 1)).det - G m L L' (n + 1) n * G m L L' n (n + 1) * (Gm m L L' n).det := by
  rw [Matrix.det_succ_row _ (Fin.last (n + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero]
  · rw [Gm_succ_minor]
    have e : ((Gm m L L' (n + 2)).submatrix (Fin.last (n + 1)).succAbove (Fin.last n).castSucc.succAbove).det
        = G m L L' n (n + 1) * (Gm m L L' n).det := by
      rw [Matrix.det_succ_column _ (Fin.last n), Fin.sum_univ_castSucc, Finset.sum_eq_zero]
      · have : (((Gm m L L' (n + 2)).submatrix (Fin.last (n + 1)).succAbove (Fin.last n).castSucc.succAbove).submatrix
            (Fin.last n).succAbove (Fin.last n).succAbove) = Gm m L L' n := by
          ext i j
          have : (Fin.last n).castSucc.succAbove j.castSucc = j.castSucc.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
          simp [Gm, this]
        rw [this]
        have h2 : (Fin.last n).castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
          rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; simp
        simp [Gm, h2, ← two_mul]
      · intro i _
        have h2 : (Fin.last n).castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
          rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; simp
        have : G m L L' i (n + 1) = 0 := by
          have := i.2
          simp [G, show ¬ ((i:ℕ) = n + 1) by omega, show ¬ ((i:ℕ) = n) by omega, show ¬ ((i:ℕ) = n + 1 + 1) by omega]
        simp [Gm, h2, this]
    rw [e]
    have s1 : (-1 : ℂ[X]) ^ ((n + 1) + n) = -1 := by rw [show n + 1 + n = 2 * n + 1 by ring]; simp [pow_succ]
    have s2 : (-1 : ℂ[X]) ^ ((n + 1) + (n + 1)) = 1 := by rw [← two_mul]; simp
    simp [Gm, s1, s2]; ring
  · intro i _
    have : G m L L' (n + 1) i = 0 := by
      have := i.2
      simp [G, show ¬ (n + 1 = (i:ℕ)) by omega, show ¬ (n = (i:ℕ)) by omega, show ¬ (n + 1 + 1 = (i:ℕ)) by omega]
    simp [Gm, this]

/-- After replacing `L L'` by `X^m`, the determinant is the closed form. -/
lemma det_eval {B : Type*} [Ring B] [Algebra ℂ B] (m : ℕ) (L L' : ℂ) (S : B) (hS : S ^ m = algebraMap ℂ B (L * L')) (n : ℕ) :
    aeval S (Gm m L L' n).det = aeval S (((∏ a ∈ Finset.range n, a.factorial : ℕ) : ℂ[X]) ^ m * Dc m n) := by
  have hX : aeval S (X ^ m : ℂ[X]) = aeval S (C (L * L')) := by simp [hS]
  induction n using Nat.twoStepInduction with
  | zero => simp [Dc_zero]
  | one =>
    simp only [Matrix.det_unique, Gm, G, Dc_one]
    simp [hS]
  | more n ih1 ih2 =>
    rw [det_rec, map_sub, map_mul, map_mul _ _ (Gm m L L' n).det, ih1, ih2, Dc_rec]
    have e1 : G m L L' (n + 1) (n + 1) = ((n + 1).factorial : ℂ[X]) ^ m * (C (L * L') + ((n + 2 : ℕ) : ℂ[X]) ^ m + H m (n + 2)) := by
      simp only [G, ite_true]
    have e2 : G m L L' (n + 1) n * G m L L' n (n + 1) = C (L * L') * (((n + 1).factorial : ℂ[X]) ^ m) ^ 2 := by
      simp only [G, ite_true, show ¬ (n + 1 = n) by omega, show ¬ (n + 1 + 1 = n) by omega, show ¬ (n = n + 1) by omega, ite_false, C_mul]; ring
    have e3 : ((∏ a ∈ Finset.range (n + 2), a.factorial : ℕ) : ℂ[X]) ^ m * ((X ^ m + ((n + 2 : ℕ) : ℂ[X]) ^ m + H m (n + 2)) * Dc m (n + 1)
        - X ^ m * ((n + 1 : ℕ) : ℂ[X]) ^ m * Dc m n)
      = ((n + 1).factorial : ℂ[X]) ^ m * (X ^ m + ((n + 2 : ℕ) : ℂ[X]) ^ m + H m (n + 2)) * (((∏ a ∈ Finset.range (n + 1), a.factorial : ℕ) : ℂ[X]) ^ m * Dc m (n + 1))
        - X ^ m * (((n + 1).factorial : ℂ[X]) ^ m) ^ 2 * (((∏ a ∈ Finset.range n, a.factorial : ℕ) : ℂ[X]) ^ m * Dc m n) := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.factorial_succ]; push_cast; simp only [mul_pow]; ring
    rw [e1, e2, e3]
    simp only [map_mul, map_sub, map_add, hX]
end poly
end Gin
end GP

section GC
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace Gin

section cyc
variable {m N : ℕ} [NeZero m]

/-- product of `d` cyclically consecutive entries starting at `i` -/
def cp (x : Fin m → ℂ) (i : Fin m) (d : ℕ) : ℂ := ∏ e ∈ Finset.range d, x (i + Fin.ofNat m e)

/-- new component of the (scaled) cyclic left eigenvectors, for column `c` -/
def R (x : Fin m → ℂ) (c : Fin N) (l : Fin m → Fin N → ℂ) (w : Fin m → Fin N → ℂ) (i : Fin m) : ℂ :=
  ∑ d : Fin m, cp x i d * (∑ r, l (i + d) r * w (i + d) r) * ∏ j ∈ Finset.Ioi d, w (i + j) c

/-- adding column `c` -/
def step (x : Fin m → ℂ) (c : Fin N) (l : Fin m → Fin N → ℂ) (w : Fin m → Fin N → ℂ) (i : Fin m) (r : Fin N) : ℂ :=
  if r = c then R x c l w i else (∏ j, x j - ∏ j, w j c) * l i r

/-- squared norms -/
def V (l : Fin m → Fin N → ℂ) (i : Fin m) : ℂ := ∑ r, l i r * conj (l i r)

lemma V_step (x : Fin m → ℂ) (c : Fin N) (l : Fin m → Fin N → ℂ) (hl : ∀ i, l i c = 0) (w : Fin m → Fin N → ℂ) (i : Fin m) :
    V (step x c l w) i = (∏ j, x j - ∏ j, w j c) * conj (∏ j, x j - ∏ j, w j c) * V l i + R x c l w i * conj (R x c l w i) := by
  unfold V
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c)]
  congr 1
  · rw [Finset.mul_sum, ← Finset.sum_erase_add _ (fun r => _ * (l i r * _)) (Finset.mem_univ c)]
    simp only [hl, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have : r ≠ c := by simpa using hr
    simp only [step, this, ite_false, map_mul]; ring
  · simp [step]

lemma rot (i : Fin m) (F : (Fin m → Fin N → ℂ) → ℂ) : ∫ w, F (fun j => w (i + j)) ∂(κ m N) = ∫ w, F w ∂(κ m N) := by
  have := measurePreserving_piCongrLeft (fun _ : Fin m => (Measure.pi fun _ : Fin N => γ)) (Equiv.addLeft i).symm
  have h := this.integral_comp' (g := F)
  unfold κ
  rw [← h]
  refine integral_congr_ae (.of_forall fun w => ?_)
  show F _ = F _
  congr 1
  funext j
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin m => (Fin N → ℂ)) (Equiv.addLeft i).symm w (i + j)
  simp only [MeasurableEquiv.coe_piCongrLeft]
  rw [← this]; simp

/-- the averaged effect of one column, as an operator on `Fin m → ℂ` -/
noncomputable def T (x : Fin m → ℂ) (a b : ℕ) (f : Fin m → ℂ) (i : Fin m) : ℂ :=
  if a = b then (a.factorial : ℂ) ^ m * ((∏ j, x j) * conj (∏ j, x j) * f i + (a + 1) ^ m * f i
      + ∑ d : Fin m, (a + 1) ^ (m - 1 - (d : ℕ)) * cp (fun j => x j * conj (x j)) i d * f (i + d))
  else if a + 1 = b then -(conj (∏ j, x j) * (b.factorial : ℂ) ^ m * f i)
  else if a = b + 1 then -((∏ j, x j) * (a.factorial : ℂ) ^ m * f i) else 0

lemma nice_R (x : Fin m → ℂ) (c : Fin N) (l : Fin m → Fin N → ℂ) (i : Fin m) : Nice (κ m N) (fun w => R x c l w i) :=
  Nice.sum _ fun _ _ => ((Nice.const _).mul (Nice.sum _ fun _ _ => (Nice.const _).mul (nice_entry _ _))).mul
    (Nice.prod _ fun _ _ => nice_entry _ _)

omit [NeZero m] in
lemma nice_L (c : Fin N) : Nice (κ m N) (fun w => ∏ j, w j c) := Nice.prod _ fun _ _ => nice_entry _ _

lemma col_step (x : Fin m → ℂ) (c : Fin N) (l : Fin m → Fin N → ℂ) (hl : ∀ i, l i c = 0) (a b : ℕ) (i : Fin m) :
    ∫ w, (∏ j, w j c) ^ a * conj (∏ j, w j c) ^ b * V (step x c l w) i ∂(κ m N) = T x a b (V l) i := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have q : ∫ w, (∏ j, w j c) ^ a * conj (∏ j, w j c) ^ b * (R x c l w i * conj (R x c l w i)) ∂(κ m N)
      = if a = b then (a.factorial : ℂ) ^ m * ∑ d : Fin m, (a + 1) ^ (m - 1 - (d : ℕ)) * (cp x i d * conj (cp x i d)) * V l (i + d) else 0 := by
    refine Eq.trans ?_ (col_quad c a b (fun d => cp x i d) (fun d => l (i + d)) (fun d => hl _))
    refine Eq.trans ?_ (rot i _)
    refine integral_congr_ae (.of_forall fun w => ?_)
    have : ∏ j, w (i + j) c = ∏ j, w j c := Equiv.prod_comp (Equiv.addLeft i) (fun j => w j c)
    simp only [this, R]
  have e : ∀ w : Fin m → Fin N → ℂ, (∏ j, w j c) ^ a * conj (∏ j, w j c) ^ b * V (step x c l w) i
     = ((((∏ j, x j) * conj (∏ j, x j) * V l i) * ((∏ j, w j c) ^ a * conj (∏ j, w j c) ^ b)
       + V l i * ((∏ j, w j c) ^ (a + 1) * conj (∏ j, w j c) ^ (b + 1)))
       + ((-(∏ j, x j) * V l i) * ((∏ j, w j c) ^ a * conj (∏ j, w j c) ^ (b + 1))
       + (-conj (∏ j, x j) * V l i) * ((∏ j, w j c) ^ (a + 1) * conj (∏ j, w j c) ^ b)))
       + (∏ j, w j c) ^ a * conj (∏ j, w j c) ^ b * (R x c l w i * conj (R x c l w i)) := by
    intro w
    rw [V_step x c l hl, map_sub]; ring
  have nm : ∀ (C : ℂ) (a b : ℕ), Nice (κ m N) (fun w => C * ((∏ j, w j c) ^ a * conj (∏ j, w j c) ^ b)) := fun C a b =>
    (Nice.const _).mul (((nice_L c).pow a).mul ((nice_L c).conj.pow b))
  simp_rw [e]
  rw [integral_add (((nm _ _ _).add (nm _ _ _)).add ((nm _ _ _).add (nm _ _ _))).integrable
    ((((nice_L c).pow a).mul ((nice_L c).conj.pow b)).mul ((nice_R x c l i).mul (nice_R x c l i).conj)).integrable, q,
    integral_add ((nm _ _ _).add (nm _ _ _)).integrable ((nm _ _ _).add (nm _ _ _)).integrable,
    integral_add (nm _ _ _).integrable (nm _ _ _).integrable, integral_add (nm _ _ _).integrable (nm _ _ _).integrable]
  simp_rw [integral_const_mul, col_diag c hm]
  have cpm : ∀ d : ℕ, cp x i d * conj (cp x i d) = cp (fun j => x j * conj (x j)) i d := by
    intro d; simp only [cp, map_prod, Finset.prod_mul_distrib]
  simp_rw [cpm]
  unfold T
  by_cases h1 : a = b
  · subst h1
    simp [Nat.factorial_succ, mul_pow]; ring
  · by_cases h2 : a + 1 = b
    · subst h2
      rw [ite_eq_right (by omega : ¬ a = a + 1), ite_eq_right (by omega : ¬ a + 1 = a + 1 + 1), ite_eq_right (by omega : ¬ a = a + 1 + 1),
        ite_eq_left rfl, ite_eq_right (by omega : ¬ a = a + 1), ite_eq_right (by omega : ¬ a = a + 1), ite_eq_left rfl]; ring
    · by_cases h3 : a = b + 1
      · subst h3; simp [show ¬ (b + 1 + 1 = b) by omega]; ring
      · simp [h1, h2, h3]
end cyc
end Gin
end GC

section GD
open MeasureTheory Complex Polynomial
open scoped ENNReal ComplexConjugate
namespace Gin
section
variable {m N : ℕ} [NeZero m]

/-- weighted cyclic shift -/
def Sh (Y : Fin m → ℂ) : Module.End ℂ (Fin m → ℂ) where
  toFun f i := Y i * f (i + 1)
  map_add' f g := by ext i; simp [mul_add]
  map_smul' c f := by ext i; simp; ring

lemma ofNat_succ (d : ℕ) : Fin.ofNat m (d + 1) = 1 + Fin.ofNat m d := by
  ext
  simp [Fin.val_add, Nat.add_comm]

lemma cp_succ (Y : Fin m → ℂ) (i : Fin m) (d : ℕ) : cp Y i (d + 1) = Y i * cp Y (i + 1) d := by
  unfold cp
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · congr 1; ext; simp [Fin.ofNat]
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [ofNat_succ, add_assoc]

lemma Sh_pow (Y : Fin m → ℂ) (d : ℕ) (f : Fin m → ℂ) (i : Fin m) : (Sh Y ^ d) f i = cp Y i d * f (i + Fin.ofNat m d) := by
  induction d generalizing i with
  | zero =>
    have : i + Fin.ofNat m 0 = i := by ext; simp [Fin.ofNat]
    simp [cp, this]
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change Y i * (Sh Y ^ d) f (i + 1) = _
    rw [ih, cp_succ, ofNat_succ, add_assoc]; ring

lemma ofNat_val (d : Fin m) : Fin.ofNat m (d : ℕ) = d := by ext; simp [Nat.mod_eq_of_lt d.2]

lemma cp_full (Y : Fin m → ℂ) (i : Fin m) : cp Y i m = ∏ j, Y j := by
  unfold cp
  rw [← Fin.prod_univ_eq_prod_range (fun e => Y (i + Fin.ofNat m e)) m]
  simp_rw [ofNat_val]
  exact Equiv.prod_comp (Equiv.addLeft i) Y

lemma Sh_full (Y : Fin m → ℂ) : Sh Y ^ m = algebraMap ℂ (Module.End ℂ (Fin m → ℂ)) (∏ j, Y j) := by
  ext f i
  simp only [LinearMap.comp_apply]
  rw [Sh_pow, cp_full]
  have : i + Fin.ofNat m m = i := by ext; simp
  rw [this]; simp [Module.algebraMap_end_apply]

lemma T_eq (x : Fin m → ℂ) (a b : ℕ) (f : Fin m → ℂ) :
    T x a b f = aeval (Sh fun j => x j * conj (x j)) (G m (∏ j, x j) (conj (∏ j, x j)) a b) f := by
  funext i
  have hn : ∀ (k n : ℕ) (g : Fin m → ℂ), (((k : Module.End ℂ (Fin m → ℂ)) ^ n) g) i = (k : ℂ) ^ n * g i := by
    intro k n g
    rw [← Nat.cast_pow, natCast_apply_eq_smul]; simp
  unfold T G
  split_ifs with h1 h2 h3
  · rw [map_mul, map_pow, map_natCast, mul_apply_eq_comp, hn, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Pi.add_apply, Pi.add_apply, map_pow, map_natCast, hn, aeval_C, Module.algebraMap_end_apply]
    congr 2
    · push_cast; rfl
    · rw [H, map_sum, LinearMap.sum_apply, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range
        (fun d => (aeval (Sh fun j => x j * conj (x j)) (((a + 1 : ℕ) : ℂ[X]) ^ (m - 1 - d) * X ^ d)) f i) m]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul, map_pow, map_natCast, map_pow, aeval_X, mul_apply_eq_comp, hn, Sh_pow, ofNat_val]
      push_cast; ring
  · rw [map_neg, map_mul, map_pow, map_natCast, aeval_C, LinearMap.neg_apply, mul_apply_eq_comp, Module.algebraMap_end_apply,
      Pi.neg_apply, Pi.smul_apply, hn, smul_eq_mul]; ring
  · rw [map_neg, map_mul, map_pow, map_natCast, aeval_C, LinearMap.neg_apply, mul_apply_eq_comp, Module.algebraMap_end_apply,
      Pi.neg_apply, Pi.smul_apply, hn, smul_eq_mul]; ring
  · simp

/-- the scaled left eigenvectors after `k` columns -/
def lv (x : Fin m → ℂ) (z : Fin N) : (k : ℕ) → (Fin k → Fin N) → (Fin k → Fin m → Fin N → ℂ) → Fin m → Fin N → ℂ
  | 0, _, _ => fun _ r => if r = z then 1 else 0
  | k + 1, c, W => step x (c (Fin.last k)) (lv x z k (fun j => c j.castSucc) fun j => W j.castSucc) (W (Fin.last k))

lemma lv_zero (x : Fin m → ℂ) (z : Fin N) (k : ℕ) (c : Fin k → Fin N) (W) (r : Fin N) (hz : r ≠ z) (hr : ∀ j, c j ≠ r) (i : Fin m) :
    lv x z k c W i r = 0 := by
  induction k with
  | zero => simp [lv, hz]
  | succ k ih => rw [lv, step, ite_eq_right (hr _).symm, ih _ _ fun j => hr _, mul_zero]

/-- product measure over `k` columns -/
noncomputable def πκ (m N k : ℕ) : Measure (Fin k → Fin m → Fin N → ℂ) := Measure.pi fun _ => κ m N

instance (k : ℕ) : IsProbabilityMeasure (πκ m N k) := by unfold πκ; infer_instance

lemma nice_col {k : ℕ} (j : Fin k) {f : (Fin m → Fin N → ℂ) → ℂ} (hf : Nice (κ m N) f) : Nice (πκ m N k) (fun W => f (W j)) :=
  hf.comp (measurePreserving_eval (μ := fun _ : Fin k => κ m N) j)

lemma init_eq {E : Type*} {k : ℕ} (W : Fin (k + 1) → E) : (fun j : Fin k => W j.castSucc) = Fin.init W := rfl

lemma mp_init (k : ℕ) : MeasurePreserving (fun W : Fin (k + 1) → Fin m → Fin N → ℂ => (W (Fin.last k), fun j : Fin k => W j.castSucc))
    (πκ m N (k + 1)) ((κ m N).prod (πκ m N k)) := by
  have := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => κ m N) (Fin.last k)
  unfold πκ
  convert this using 1
  funext W
  simp only [init_eq]
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

lemma mp_init' (k : ℕ) : MeasurePreserving (fun (W : Fin (k + 1) → Fin m → Fin N → ℂ) (j : Fin k) => W j.castSucc)
    (πκ m N (k + 1)) (πκ m N k) := measurePreserving_snd.comp (mp_init k)

lemma nice_c {k : ℕ} (q : Fin k) (j : Fin m) (r : Fin N) : Nice (πκ m N k) (fun W => W q j r) := nice_col q (nice_entry j r)

lemma nice_lv_gen {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] (z : Fin N) (k : ℕ) (c : Fin k → Fin N)
    (x : E → Fin m → ℂ) (hx : ∀ j, Nice μ fun e => x e j) (W : E → Fin k → Fin m → Fin N → ℂ) (hW : ∀ q j r, Nice μ fun e => W e q j r)
    (i : Fin m) (r : Fin N) : Nice μ (fun e => lv (x e) z k c (W e) i r) := by
  induction k generalizing i r with
  | zero => exact Nice.const _
  | succ k ih =>
    have h := ih (fun j => c j.castSucc) (fun e j => W e j.castSucc) (fun q j r => hW _ _ _)
    unfold lv step
    by_cases hr : r = c (Fin.last k)
    · simp only [hr, ite_true]
      unfold R cp
      exact Nice.sum _ fun d _ => ((Nice.prod _ fun _ _ => hx _).mul (Nice.sum _ fun r _ => (h _ _).mul (hW _ _ _))).mul
        (Nice.prod _ fun j _ => hW _ _ _)
    · simp only [hr, ite_false]
      exact ((Nice.prod _ fun _ _ => hx _).sub (Nice.prod _ fun _ _ => hW _ _ _)).mul (h _ _)

lemma nice_lv (x : Fin m → ℂ) (z : Fin N) (k : ℕ) (c : Fin k → Fin N) (i : Fin m) (r : Fin N) :
    Nice (πκ m N k) (fun W => lv x z k c W i r) :=
  nice_lv_gen z k c (fun _ => x) (fun _ => Nice.const _) (fun W => W) (fun q j r => nice_c q j r) i r

lemma nice_Vlv (x : Fin m → ℂ) (z : Fin N) (k : ℕ) (c : Fin k → Fin N) (i : Fin m) : Nice (πκ m N k) (fun W => V (lv x z k c W) i) :=
  Nice.sum _ fun r _ => (nice_lv x z k c i r).mul (nice_lv x z k c i r).conj

lemma nice_mon {k : ℕ} (c : Fin k → Fin N) (a b : Fin k → ℕ) :
    Nice (πκ m N k) (fun W => ∏ q, ((∏ j, W q j (c q)) ^ a q * conj (∏ j, W q j (c q)) ^ b q)) :=
  Nice.prod _ fun q _ => nice_col q (f := fun w => (∏ j, w j (c q)) ^ a q * conj (∏ j, w j (c q)) ^ b q) (((nice_L (c q)).pow _).mul ((nice_L (c q)).conj.pow _))

/-- all columns integrated, for one monomial in the `Λ`s -/
lemma all_cols (x : Fin m → ℂ) (z : Fin N) (k : ℕ) (c : Fin k → Fin N) (hc : Function.Injective c) (hz : ∀ j, c j ≠ z) (a b : Fin k → ℕ) (i : Fin m) :
    ∫ W, (∏ q, ((∏ j, W q j (c q)) ^ a q * conj (∏ j, W q j (c q)) ^ b q)) * V (lv x z k c W) i ∂(πκ m N k)
      = aeval (Sh fun j => x j * conj (x j)) (∏ q, G m (∏ j, x j) (conj (∏ j, x j)) (a q) (b q)) (fun _ => 1) i := by
  induction k generalizing i with
  | zero => simp [lv, V]
  | succ k ih =>
    have ih := ih (fun j => c j.castSucc) (fun p q h => by simpa using hc h) (fun j => hz _) (fun q => a q.castSucc) (fun q => b q.castSucc)
    set c' := fun j : Fin k => c j.castSucc
    set Ω := ∏ q : Fin k, G m (∏ j, x j) (conj (∏ j, x j)) (a q.castSucc) (b q.castSucc)
    set M : (Fin k → Fin m → Fin N → ℂ) → ℂ := fun W => ∏ q, ((∏ j, W q j (c' q)) ^ a q.castSucc * conj (∏ j, W q j (c' q)) ^ b q.castSucc)
    set cl := c (Fin.last k)
    let F : ((Fin m → Fin N → ℂ) × (Fin k → Fin m → Fin N → ℂ)) → ℂ := fun p =>
      M p.2 * ((∏ j, p.1 j cl) ^ a (Fin.last k) * conj (∏ j, p.1 j cl) ^ b (Fin.last k) * V (step x cl (lv x z k c' p.2) p.1) i)
    have e : ∀ W : Fin (k + 1) → Fin m → Fin N → ℂ, (∏ q, ((∏ j, W q j (c q)) ^ a q * conj (∏ j, W q j (c q)) ^ b q)) * V (lv x z (k + 1) c W) i
        = F (W (Fin.last k), fun j : Fin k => W j.castSucc) := by
      intro W
      rw [Fin.prod_univ_castSucc]; simp only [F, M, lv, c', cl]; ring
    have hN : Nice (πκ m N (k + 1)) (fun W => F (W (Fin.last k), fun j : Fin k => W j.castSucc)) := by
      simp_rw [← e]; exact (nice_mon c a b).mul (nice_Vlv x z (k + 1) c i)
    have hF : Integrable F ((κ m N).prod (πκ m N k)) := by
      have he : MeasurableEmbedding (fun W : Fin (k + 1) → Fin m → Fin N → ℂ => (W (Fin.last k), fun j : Fin k => W j.castSucc)) := by
        convert (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin m → Fin N → ℂ) (Fin.last k)).measurableEmbedding using 1
        funext W
        simp only [init_eq]
        simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      exact ((mp_init k).integrable_comp_emb he).1 hN.integrable
    simp_rw [e]
    have he : MeasurableEmbedding (fun W : Fin (k + 1) → Fin m → Fin N → ℂ => (W (Fin.last k), fun j : Fin k => W j.castSucc)) := by
      convert (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin m → Fin N → ℂ) (Fin.last k)).measurableEmbedding using 1
      funext W
      simp only [init_eq]
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    rw [(mp_init k).integral_comp he F, integral_prod_symm F hF]
    have inner : ∀ W, ∫ w, F (w, W) ∂(κ m N) = M W * T x (a (Fin.last k)) (b (Fin.last k)) (V (lv x z k c' W)) i := by
      intro W
      simp only [F]
      rw [integral_const_mul, col_step x cl]
      intro i
      exact lv_zero x z k c' W cl (hz _) (fun j h => by have := hc h; exact absurd this (Fin.castSucc_lt_last j).ne) i
    simp_rw [inner, T_eq]
    set O := aeval (Sh fun j => x j * conj (x j)) (G m (∏ j, x j) (conj (∏ j, x j)) (a (Fin.last k)) (b (Fin.last k)))
    have lin : ∀ f : Fin m → ℂ, O f i = ∑ j, f j * O (fun q => if j = q then 1 else 0) i := by
      intro f; rw [LinearMap.pi_apply_eq_sum_univ O f]; simp
    simp_rw [fun W => lin (V (lv x z k c' W)), Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => (((nice_mon c' _ _).mul ((nice_Vlv x z k c' j).mul (Nice.const _)))).integrable]
    simp_rw [← mul_assoc, integral_mul_const]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg (· * O (fun q => if j = q then 1 else 0) i) (ih j)) ?_
    rw [← lin, Fin.prod_univ_castSucc, mul_comm, map_mul, mul_apply_eq_comp]
end
end Gin
end GD

section GE
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace Gin
/-! ## Eigenvectors of the triangular product -/
section eig
variable {m N : ℕ} [NeZero m]

lemma ofNat_succ' (d : ℕ) : Fin.ofNat m (d + 1) = 1 + Fin.ofNat m d := by
  ext
  simp [Fin.val_add, Nat.add_comm]

lemma ofNat_zero' (i : Fin m) : i + Fin.ofNat m 0 = i := by ext; simp [Fin.ofNat]
lemma ofNat_full' (i : Fin m) : i + Fin.ofNat m m = i := by ext; simp
lemma ofNat_val' (d : Fin m) : Fin.ofNat m (d : ℕ) = d := by ext; simp

lemma cp_succ_left (Y : Fin m → ℂ) (i : Fin m) (d : ℕ) : cp Y i (d + 1) = Y i * cp Y (i + 1) d := by
  unfold cp
  rw [Finset.prod_range_succ', mul_comm, ofNat_zero']
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [ofNat_succ', add_assoc]

lemma cp_full' (Y : Fin m → ℂ) (i : Fin m) : cp Y i m = ∏ j, Y j := by
  unfold cp
  rw [← Fin.prod_univ_eq_prod_range (fun e => Y (i + Fin.ofNat m e)) m]
  simp_rw [ofNat_val']
  exact Equiv.prod_comp (Equiv.addLeft i) Y

lemma ofNat_add (a b : ℕ) : Fin.ofNat m (a + b) = Fin.ofNat m a + Fin.ofNat m b := by
  ext; simp [Fin.val_add]

lemma Ioi_cp (Y : Fin m → ℂ) (i d : Fin m) : ∏ j ∈ Finset.Ioi d, Y (i + j) = cp Y (i + Fin.ofNat m (d + 1)) (m - 1 - d) := by
  unfold cp
  have h : ∏ j ∈ Finset.Ioi d, Y (i + j) = ∏ e ∈ Finset.Ico ((d:ℕ) + 1) m, Y (i + Fin.ofNat m e) := by
    refine Finset.prod_nbij' (fun j => (j : ℕ)) (fun e => Fin.ofNat m e) ?_ ?_ ?_ ?_ ?_
    · intro j hj; have := Finset.mem_Ioi.1 hj; have h2 := j.2
      rw [Fin.lt_def] at this
      exact Finset.mem_Ico.2 ⟨this, h2⟩
    · intro e he; have := Finset.mem_Ico.1 he
      rw [Finset.mem_Ioi, Fin.lt_def]; simp [Nat.mod_eq_of_lt this.2]; omega
    · intro j _; simp
    · intro e he; have := Finset.mem_Ico.1 he; simp [Nat.mod_eq_of_lt this.2]
    · intro j _; simp
  rw [h, Finset.prod_Ico_eq_prod_range]
  refine Finset.prod_congr (by congr 1; omega) fun e _ => ?_
  rw [ofNat_add ((d:ℕ) + 1) e, add_assoc]

/-- `R` as a sum over a range -/
lemma R_eq (x : Fin m → ℂ) {N : ℕ} (c : Fin N) (l w : Fin m → Fin N → ℂ) (i : Fin m) :
    R x c l w i = ∑ d ∈ Finset.range m, cp x i d * (∑ r, l (i + Fin.ofNat m d) r * w (i + Fin.ofNat m d) r)
      * cp (fun j => w j c) (i + Fin.ofNat m (d + 1)) (m - 1 - d) := by
  rw [← Fin.sum_univ_eq_sum_range (fun d => cp x i d * (∑ r, l (i + Fin.ofNat m d) r * w (i + Fin.ofNat m d) r)
      * cp (fun j => w j c) (i + Fin.ofNat m (d + 1)) (m - 1 - d)) m]
  unfold R
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Ioi_cp (fun j => w j c), ofNat_val']

lemma R_tele (x : Fin m → ℂ) (c : Fin N) (l w : Fin m → Fin N → ℂ) (i : Fin m) :
    x i * R x c l w (i + 1) - w i c * R x c l w i = (∏ j, x j - ∏ j, w j c) * ∑ r, l i r * w i r := by
  set s : Fin m → ℂ := fun j => ∑ r, l j r * w j r with hs
  set t : Fin m → ℂ := fun j => w j c with ht
  let Q : ℕ → ℂ := fun d => cp x i d * s (i + Fin.ofNat m d) * cp t (i + Fin.ofNat m (d + 1)) (m - d)
  have h1 : x i * R x c l w (i + 1) = ∑ d ∈ Finset.range m, Q (d + 1) := by
    rw [R_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Q]
    rw [cp_succ_left, ofNat_succ' (d + 1), ofNat_succ' d, show m - (d + 1) = m - 1 - d by omega]
    simp only [hs, ht, add_assoc]; ring
  have h2 : w i c * R x c l w i = ∑ d ∈ Finset.range m, Q d := by
    rw [R_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd := Finset.mem_range.1 hd
    simp only [Q]
    have : cp t (i + Fin.ofNat m (d + 1)) (m - d) = cp t (i + Fin.ofNat m (d + 1)) (m - 1 - d) * t i := by
      rw [show m - d = (m - 1 - d) + 1 by omega, cp, Finset.prod_range_succ, ← cp]
      congr 2
      rw [add_assoc, ← ofNat_add, show d + 1 + (m - 1 - d) = m by omega, ofNat_full']
    rw [this]; simp only [hs, ht]; ring
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_range_sub]
  simp only [Q]
  rw [cp_full', ofNat_full', ofNat_zero', Nat.sub_self, Nat.sub_zero, cp_full']
  simp [cp]; ring
end eig
end Gin
end GE

section GF
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace Gin
section eig2
variable {m N : ℕ} [NeZero m]

lemma lv_z (x : Fin m → ℂ) (z : Fin N) (k : ℕ) (c : Fin k → Fin N) (hz : ∀ j, c j ≠ z) (W : Fin k → Fin m → Fin N → ℂ) (i : Fin m) :
    lv x z k c W i z = ∏ q, (∏ j, x j - ∏ j, W q j (c q)) := by
  induction k with
  | zero => simp [lv]
  | succ k ih => rw [lv, step, ite_eq_right (hz _).symm, ih _ (fun j => hz _), Fin.prod_univ_castSucc, mul_comm]

lemma lv_cyc (x : Fin m → ℂ) (z : Fin N) (k : ℕ) (c : Fin k → Fin N) (hc : StrictMono c) (hz : ∀ j, z < c j)
    (W : Fin k → Fin m → Fin N → ℂ) (i : Fin m) (q : Fin k) :
    ∑ r, lv x z k c W i r * (if r ≤ c q then W q i r else 0) = x i * lv x z k c W (i + 1) (c q) := by
  induction k with
  | zero => exact q.elim0
  | succ k ih =>
    have hc' : StrictMono fun j : Fin k => c j.castSucc := fun a b h => hc (by simpa using h)
    set l := lv x z k (fun j => c j.castSucc) (fun j => W j.castSucc) with hl
    have l0 : ∀ i, l i (c (Fin.last k)) = 0 := fun i =>
      lv_zero x z k _ _ _ (hz _).ne' (fun j => (hc (Fin.castSucc_lt_last j)).ne) i
    have lsup : ∀ i r, l i r ≠ 0 → r ≤ c (Fin.last k) := by
      intro i r h
      by_contra hr
      refine h (lv_zero x z k _ _ _ ?_ (fun j => ?_) i)
      · rintro rfl; exact hr (hz _).le
      · rintro rfl; exact hr (hc (Fin.castSucc_lt_last j)).le
    have hstep : lv x z (k + 1) c W = step x (c (Fin.last k)) l (W (Fin.last k)) := rfl
    rw [hstep]
    induction q using Fin.lastCases with
    | last =>
      have h := R_tele x (c (Fin.last k)) l (W (Fin.last k)) i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c (Fin.last k)))]
      have e1 : ∑ r ∈ Finset.univ.erase (c (Fin.last k)), step x (c (Fin.last k)) l (W (Fin.last k)) i r * (if r ≤ c (Fin.last k) then W (Fin.last k) i r else 0)
          = (∏ j, x j - ∏ j, W (Fin.last k) j (c (Fin.last k))) * ∑ r, l i r * W (Fin.last k) i r := by
        rw [← Finset.add_sum_erase Finset.univ (fun r => l i r * _) (Finset.mem_univ (c (Fin.last k))), l0, zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have : r ≠ c (Fin.last k) := by simpa using hr
        simp only [step, this, ite_false]
        by_cases h0 : l i r = 0
        · simp [h0]
        · rw [ite_eq_left (lsup i r h0)]; ring
      rw [e1]
      simp only [step, ite_true, le_refl]
      linear_combination -h
    | cast q =>
      have hlt : c q.castSucc < c (Fin.last k) := hc (Fin.castSucc_lt_last q)
      have h := ih (fun j => c j.castSucc) hc' (fun j => hz _) (fun j => W j.castSucc) q
      have e1 : ∀ r, step x (c (Fin.last k)) l (W (Fin.last k)) i r * (if r ≤ c q.castSucc then W q.castSucc i r else 0)
          = (∏ j, x j - ∏ j, W (Fin.last k) j (c (Fin.last k))) * (l i r * (if r ≤ c q.castSucc then W q.castSucc i r else 0)) := by
        intro r
        by_cases hr : r = c (Fin.last k)
        · subst hr; simp [not_le.2 hlt]
        · simp only [step, hr, ite_false]; ring
      simp_rw [e1]
      rw [← Finset.mul_sum, h]
      simp only [step, hlt.ne, ite_false]; ring
end eig2

section schur
variable {m n : ℕ}

/-- The `i`-th upper triangular matrix: entry `(r, c)` is `W c i r` for `r ≤ c`, and `0` below the diagonal. -/
def tri (W : Fin (n + 1) → Fin m → Fin (n + 1) → ℂ) (i : Fin m) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  .of fun r c => if r ≤ c then W c i r else 0

/-- The product of the `m` triangular matrices. -/
def prodTri (W : Fin (n + 1) → Fin m → Fin (n + 1) → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (List.ofFn (tri W)).prod

/-- Its diagonal entries, that is, its eigenvalues. -/
def Λ (W : Fin (n + 1) → Fin m → Fin (n + 1) → ℂ) (c : Fin (n + 1)) : ℂ := ∏ i, W c i c

/-- left eigenvectors of the triangular product, scaled by `∏ (Λ₀ - Λ_q)` -/
def ell [NeZero m] (W : Fin (n + 1) → Fin m → Fin (n + 1) → ℂ) : Fin m → Fin (n + 1) → ℂ :=
  lv (fun j => W 0 j 0) 0 n Fin.succ fun q => W q.succ

lemma ell_tri [NeZero m] (W : Fin (n + 1) → Fin m → Fin (n + 1) → ℂ) (i : Fin m) :
    Matrix.vecMul (ell W i) (tri W i) = W 0 i 0 • ell W (i + 1) := by
  funext c
  simp only [Matrix.vecMul, dotProduct, tri, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  induction c using Fin.cases with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp only [ell, le_refl, ite_true]
      rw [lv_z _ _ _ _ (fun j => Fin.succ_ne_zero j), lv_z _ _ _ _ (fun j => Fin.succ_ne_zero j), mul_comm]
    · intro r _ hr; simp [hr]
    · simp
  | succ q => exact lv_cyc (fun j => W 0 j 0) 0 n Fin.succ (Fin.strictMono_succ) (fun j => Fin.succ_pos j) (fun q => W q.succ) i q

lemma ell_prod [NeZero m] (W : Fin (n + 1) → Fin m → Fin (n + 1) → ℂ) :
    Matrix.vecMul (ell W 0) (prodTri W) = Λ W 0 • ell W 0 := by
  have key : ∀ d : ℕ, Matrix.vecMul (ell W 0) ((List.range d).map fun e => tri W (Fin.ofNat m e)).prod
      = cp (fun j => W 0 j 0) 0 d • ell W (Fin.ofNat m d) := by
    intro d
    induction d with
    | zero => 
      have : Fin.ofNat m 0 = 0 := by ext; simp
      simp [cp, this]
    | succ d ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ← Matrix.vecMul_vecMul, ih, List.map_singleton, List.prod_singleton,
        Matrix.smul_vecMul, ell_tri, smul_smul]
      congr 1
      · simp [cp, Finset.prod_range_succ]
      · rw [ofNat_succ', add_comm (1 : Fin m)]
  have e : prodTri W = ((List.range m).map fun e => tri W (Fin.ofNat m e)).prod := by
    unfold prodTri
    congr 1
    rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
    refine List.map_congr_left fun i _ => ?_
    simp
  rw [e, key m, cp_full']
  have : Fin.ofNat m m = 0 := by ext; simp
  rw [this]; rfl

lemma right_prod (W : Fin (n + 1) → Fin m → Fin (n + 1) → ℂ) :
    Matrix.mulVec (prodTri W) (Pi.single 0 1) = Λ W 0 • (Pi.single 0 1 : Fin (n + 1) → ℂ) := by
  have h1 : ∀ i, Matrix.mulVec (tri W i) (Pi.single 0 1) = W 0 i 0 • (Pi.single 0 1 : Fin (n + 1) → ℂ) := by
    intro i; funext r
    rw [Matrix.mulVec_single_one]
    by_cases hr : r = 0
    · subst hr; simp [tri]
    · simp [tri, hr]
  have key : ∀ (k : ℕ) (A : Fin k → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a : Fin k → ℂ),
      (∀ i, Matrix.mulVec (A i) (Pi.single 0 1) = a i • (Pi.single 0 1 : Fin (n + 1) → ℂ)) →
      Matrix.mulVec (List.ofFn A).prod (Pi.single 0 1) = (∏ i, a i) • (Pi.single 0 1 : Fin (n + 1) → ℂ) := by
    intro k
    induction k with
    | zero => intro A a _; simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mulVec, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    | succ k ih =>
      intro A a h
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec, ih _ (fun i => a i.succ) fun i => h _, Matrix.mulVec_smul, h, smul_smul,
        Fin.prod_univ_succ, mul_comm]
  exact key m _ _ h1

/-- the overlap in terms of the scaled vector -/
lemma overlap_eq [NeZero m] (W : Fin (n + 1) → Fin m → Fin (n + 1) → ℂ) (hW : ∀ q : Fin n, Λ W 0 ≠ Λ W q.succ) (O : ℝ)
    (hO : ∀ l r : Fin (n + 1) → ℂ, Matrix.vecMul l (prodTri W) = Λ W 0 • l → Matrix.mulVec (prodTri W) r = Λ W 0 • r → l ⬝ᵥ r = 1 →
      O = (∑ i, ‖l i‖ ^ 2) * ∑ i, ‖r i‖ ^ 2) :
    (∏ q : Fin n, ‖Λ W q.succ - Λ W 0‖ ^ 2) * O = ∑ r, ‖ell W 0 r‖ ^ 2 := by
  set D := ∏ q : Fin n, (Λ W 0 - Λ W q.succ) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => sub_ne_zero.2 (hW q)
  have h0 : ell W 0 0 = D := lv_z _ _ _ _ (fun j => Fin.succ_ne_zero j) _ _
  have h := hO (D⁻¹ • ell W 0) (Pi.single 0 1) (by rw [Matrix.smul_vecMul, ell_prod, smul_comm]) (right_prod W)
    (by simp [h0, hD0])
  have s1 : ∑ i : Fin (n + 1), ‖(Pi.single 0 1 : Fin (n + 1) → ℂ) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single 0] <;> simp +contextual
  have s2 : ∑ i, ‖(D⁻¹ • ell W 0) i‖ ^ 2 = (‖D‖ ^ 2)⁻¹ * ∑ r, ‖ell W 0 r‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    simp [mul_pow]
  have s3 : (∏ q : Fin n, ‖Λ W q.succ - Λ W 0‖ ^ 2) = ‖D‖ ^ 2 := by
    rw [hD, norm_prod, Finset.prod_pow]; congr 1; exact Finset.prod_congr rfl fun q _ => norm_sub_rev _ _
  rw [h, s1, s2, s3, mul_one, mul_inv_cancel_left₀ (by positivity)]
end schur
end Gin
end GF

section GH
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace Gin

lemma det_sum {A : Type*} [CommRing A] (n : ℕ) (g : Matrix (Fin n) (Fin n) A) :
    ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : A) * ((τ.sign : ℤ) : A) * ∏ q, g (σ q) (τ q) = n.factorial * g.det := by
  have : ∀ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : A) * ((τ.sign : ℤ) : A) * ∏ q, g (σ q) (τ q) = g.det := by
    intro σ
    have h := Matrix.det_apply' (g.submatrix σ id).transpose
    rw [Matrix.det_transpose, Matrix.det_permute] at h
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id] at h
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← h, ← mul_assoc, ← Int.cast_mul]
    simp
  simp_rw [this]
  simp [Fintype.card_perm]

/-- product of two Vandermonde determinants, expanded -/
lemma vdm_sq (n : ℕ) (v : Fin n → ℂ) :
    ((∏ a, ∏ b ∈ Finset.Ioi a, ‖v b - v a‖ ^ 2 : ℝ) : ℂ)
      = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ) * ∏ q, (v q ^ (σ q : ℕ) * conj (v q) ^ (τ q : ℕ)) := by
  have h : ((∏ a, ∏ b ∈ Finset.Ioi a, ‖v b - v a‖ ^ 2 : ℝ) : ℂ) = (Matrix.vandermonde v).det * conj (Matrix.vandermonde v).det := by
    rw [Matrix.det_vandermonde]
    simp only [map_prod, ← Finset.prod_mul_distrib, ofReal_prod]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, ← Matrix.det_transpose, Matrix.det_apply', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, map_mul, map_prod, map_pow, Finset.prod_mul_distrib, map_intCast]
  ring

section
variable {m : ℕ} [NeZero m]

/-- average over all columns but the first -/
lemma inner (n : ℕ) (x : Fin m → ℂ) :
    ∫ W, ((∏ a, ∏ b ∈ Finset.Ioi a, ‖(∏ j, W b j b.succ) - (∏ j, W a j a.succ)‖ ^ 2 : ℝ) : ℂ) * V (lv x 0 n Fin.succ W) 0 ∂(πκ m (n + 1) n)
      = n.factorial * ((∏ a ∈ Finset.range n, a.factorial : ℕ) : ℂ) ^ m
        * Polynomial.aeval (Sh fun j => x j * conj (x j)) (Dc m n) (fun _ => 1) 0 := by
  simp_rw [vdm_sq n (fun q => ∏ j, _), Finset.sum_mul]
  have nn : ∀ σ τ : Equiv.Perm (Fin n), Nice (πκ m (n + 1) n) (fun W => ((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ)
      * (∏ q, ((∏ j, W q j q.succ) ^ (σ q : ℕ) * conj (∏ j, W q j q.succ) ^ (τ q : ℕ))) * V (lv x 0 n Fin.succ W) 0) := fun σ τ =>
    ((Nice.const _).mul (nice_mon Fin.succ (fun q => (σ q : ℕ)) (fun q => (τ q : ℕ)))).mul (nice_Vlv x 0 n Fin.succ 0)
  rw [integral_finsetSum _ fun σ _ => (Nice.sum _ fun τ _ => nn σ τ).integrable]
  simp_rw [integral_finsetSum _ fun τ _ => (nn _ τ).integrable, mul_assoc, integral_const_mul]
  have key : ∀ σ τ : Equiv.Perm (Fin n), _ := fun σ τ =>
    all_cols x 0 n Fin.succ (Fin.succ_injective n) (fun j => Fin.succ_ne_zero j) (fun q => (σ q : ℕ)) (fun q => (τ q : ℕ)) 0
  simp_rw [key]
  set ρ : Polynomial ℂ →ₐ[ℂ] Module.End ℂ (Fin m → ℂ) := Polynomial.aeval (Sh fun j => x j * conj (x j)) with hρ
  have h := congrArg (fun p => ρ p (fun _ => 1) 0) (det_sum n (Gm m (∏ j, x j) (conj (∏ j, x j)) n))
  simp only [map_sum, map_mul, map_intCast, map_natCast, LinearMap.sum_apply, Finset.sum_apply] at h
  have ci : ∀ (k : ℤ) (g : Fin m → ℂ), ((k : Module.End ℂ (Fin m → ℂ)) g) 0 = (k : ℂ) * g 0 := by
    intro k g; rw [Module.End.intCast_apply]; simp
  have cn : ∀ (k : ℕ) (g : Fin m → ℂ), ((k : Module.End ℂ (Fin m → ℂ)) g) 0 = (k : ℂ) * g 0 := by
    intro k g; rw [natCast_apply_eq_smul]; simp
  simp only [mul_assoc, mul_apply_eq_comp, ci, cn] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [Gm, Matrix.of_apply]
  · rw [hρ, det_eval m _ _ (Sh fun j => x j * conj (x j)) (by rw [Sh_full, Finset.prod_mul_distrib, map_prod]) n, map_mul, map_pow, map_natCast,
      mul_apply_eq_comp, ← Nat.cast_pow, cn]
    push_cast; ring

/-- number of `e < d` with `e ≡ j` -/
def cnt (d : ℕ) (j : Fin m) : ℕ := ((Finset.range d).filter fun e => Fin.ofNat m e = j).card

lemma cnt_succ (d : ℕ) (j : Fin m) : cnt (d + 1) j = cnt d j + if Fin.ofNat m d = j then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp

lemma cnt_eq (d : ℕ) (j : Fin m) : cnt d j = d / m + if (j : ℕ) < d % m then 1 else 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  induction d with
  | zero => simp [cnt]
  | succ d ih =>
    rw [cnt_succ, ih]
    have hj := j.2
    have e : (Fin.ofNat m d = j) ↔ d % m = j := by rw [Fin.ext_iff]; simp
    simp only [e]; rw [Nat.succ_div]
    have h1 := Nat.mod_lt d hm
    by_cases h : m ∣ d + 1
    · have h2 : (d + 1) % m = 0 := Nat.mod_eq_zero_of_dvd h
      have h3 : d % m = m - 1 := by
        have := Nat.add_mod d 1 m
        by_contra hh
        have h4 : d % m + 1 < m := by omega
        have : (d + 1) % m = d % m + 1 := by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h4]
        omega
      rw [h2, h3]; simp only [h, ite_true]; split_ifs <;> omega
    · have h4 : d % m + 1 < m := by
        by_contra hh
        apply h
        have : d % m + 1 = m := by omega
        exact Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_add_mod, this, Nat.mod_self])
      have : (d + 1) % m = d % m + 1 := by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h4]
      rw [this]; simp only [h, ite_false]; split_ifs <;> omega

lemma prod_cnt (d : ℕ) : ∏ j : Fin m, (cnt d j).factorial = wt m d := by
  induction d with
  | zero => simp [cnt, wt]
  | succ d ih =>
    rw [wt, Finset.prod_range_succ, ← wt, ← ih]
    have : ∀ j : Fin m, (cnt (d + 1) j).factorial = (cnt d j).factorial * if Fin.ofNat m d = j then d / m + 1 else 1 := by
      intro j
      rw [cnt_succ]
      split_ifs with h
      · rw [Nat.factorial_succ, cnt_eq, mul_comm]
        subst h
        simp
      · simp
    simp_rw [this]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq]; simp

lemma cp_cnt (Y : Fin m → ℂ) (d : ℕ) : cp Y 0 d = ∏ j, Y j ^ cnt d j := by
  induction d with
  | zero => simp [cp, cnt]
  | succ d ih =>
    rw [cp, Finset.prod_range_succ, ← cp, ih]
    simp_rw [cnt_succ, pow_add]
    rw [Finset.prod_mul_distrib]; simp [Finset.prod_ite_eq, pow_ite]

lemma cp_int {N : ℕ} (z : Fin N) (d : ℕ) : ∫ w, cp (fun j => w j z * conj (w j z)) 0 d ∂(κ m N) = wt m d := by
  have h := mono (m := m) (N := N) (fun j r => if r = z then cnt d j else 0) (fun j r => if r = z then cnt d j else 0)
  have e1 : ∀ w : Fin m → Fin N → ℂ, ∏ j, ∏ r, (w j r ^ (if r = z then cnt d j else 0) * conj (w j r) ^ (if r = z then cnt d j else 0))
      = cp (fun j => w j z * conj (w j z)) 0 d := by
    intro w
    rw [cp_cnt]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_eq_single z]
    · simp [mul_pow]
    · intro r _ hr; simp [hr]
    · simp
  simp_rw [e1] at h
  rw [h, ← prod_cnt]
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_eq_single z]
  · simp
  · intro r _ hr; simp [hr]
  · simp

/-- average over the first column -/
lemma outer {N : ℕ} (z : Fin N) (p : Polynomial ℂ) :
    ∫ w, Polynomial.aeval (Sh fun j => w j z * conj (w j z)) p (fun _ => 1) 0 ∂(κ m N) = Φ m p := by
  have e : ∀ w : Fin m → Fin N → ℂ, Polynomial.aeval (Sh fun j => w j z * conj (w j z)) p (fun _ => 1) 0
      = ∑ d ∈ Finset.range (p.natDegree + 1), p.coeff d * cp (fun j => w j z * conj (w j z)) 0 d := by
    intro w
    rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [LinearMap.smul_apply, Pi.smul_apply, Sh_pow, mul_one, smul_eq_mul]
  simp_rw [e]
  have nc : ∀ d, Nice (κ m N) (fun w => cp (fun j => w j z * conj (w j z)) 0 d) := fun d => by
    unfold cp; exact Nice.prod _ fun j _ => (nice_entry _ _).mul (nice_entry _ _).conj
  rw [integral_finsetSum _ fun d _ => ((Nice.const _).mul (nc d)).integrable]
  simp_rw [integral_const_mul, cp_int]
  conv_rhs => rw [p.as_sum_range, map_sum]
  simp_rw [Φ_mono]
end
end Gin
end GH

section GI
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace Gin

instance : NullSingletonClass γ := ⟨fun x => withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

lemma prod_null (m : ℕ) (C : ℂ) : (Measure.pi fun _ : Fin (m + 1) => γ) {v | ∏ j, v j = C} = 0 := by
  induction m generalizing C with
  | zero =>
    have h := (measurePreserving_eval (μ := fun _ : Fin (0 + 1) => γ) 0).measure_preimage (s := {C}) (by measurability)
    rw [measure_singleton] at h
    convert h using 2
    ext v; simp
  | succ m ih =>
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1 + 1) => γ) 0
    have hs : MeasurableSet {p : ℂ × (Fin (m + 1) → ℂ) | p.1 * ∏ j, p.2 j = C} := by
      apply measurableSet_eq_fun <;> fun_prop
    have h := mp.measure_preimage hs.nullMeasurableSet
    have h0 : (γ.prod (Measure.pi fun _ : Fin (m + 1) => γ)) {p : ℂ × (Fin (m + 1) → ℂ) | p.1 * ∏ j, p.2 j = C} = 0 := by
      rw [Measure.measure_prod_null hs]
      have : ∀ᵐ z ∂γ, z ≠ 0 := by simp [ae_iff]
      filter_upwards [this] with z hz
      simp only [Pi.zero_apply]
      convert ih (C / z) using 2
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [eq_div_iff hz, mul_comm]
    refine Eq.trans ?_ (h.trans h0)
    congr 1
    ext v
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.prod_univ_succ, Fin.tail]

section
variable {m n : ℕ} [NeZero m]

lemma col_null {N : ℕ} (c : Fin N) (C : ℂ) : (κ m N) {w | ∏ j, w j c = C} = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  have mp : MeasurePreserving (fun (w : Fin (m' + 1) → Fin N → ℂ) j => w j c) (κ (m' + 1) N) (Measure.pi fun _ => γ) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_eval (μ := fun _ : Fin N => γ) c
  have hs : MeasurableSet {v : Fin (m' + 1) → ℂ | ∏ j, v j = C} := by
    apply measurableSet_eq_fun <;> fun_prop
  exact (mp.measure_preimage hs.nullMeasurableSet).trans (prod_null m' C)

lemma ae_ne : ∀ᵐ W ∂(πκ m (n + 1) (n + 1)), ∀ q : Fin n, Λ W 0 ≠ Λ W q.succ := by
  rw [ae_all_iff]
  intro q
  have mp : MeasurePreserving (fun W : Fin (n + 1) → Fin m → Fin (n + 1) → ℂ => (W 0, fun q : Fin n => W q.succ))
      (πκ m (n + 1) (n + 1)) ((κ m (n + 1)).prod (πκ m (n + 1) n)) := by
    have : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin m → Fin (n + 1) → ℂ) 0)
        (πκ m (n + 1) (n + 1)) ((κ m (n + 1)).prod (πκ m (n + 1) n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => κ m (n + 1)) 0
    have hf : (fun W : Fin (n + 1) → Fin m → Fin (n + 1) → ℂ => (W 0, fun q : Fin n => W q.succ))
        = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin m → Fin (n + 1) → ℂ) 0) := by funext W; rfl
    rw [hf]; exact this
  have hs : MeasurableSet {p : (Fin m → Fin (n + 1) → ℂ) × (Fin n → Fin m → Fin (n + 1) → ℂ) | ∏ j, p.2 q j q.succ = ∏ j, p.1 j 0} := by
    apply measurableSet_eq_fun <;> fun_prop
  have h0 : ((κ m (n + 1)).prod (πκ m (n + 1) n)) {p | ∏ j, p.2 q j q.succ = ∏ j, p.1 j 0} = 0 := by
    rw [Measure.measure_prod_null hs]
    refine .of_forall fun w => ?_
    have hs' : MeasurableSet {v : Fin m → Fin (n + 1) → ℂ | ∏ j, v j q.succ = ∏ j, w j 0} := by
      apply measurableSet_eq_fun <;> fun_prop
    exact ((measurePreserving_eval (μ := fun _ : Fin n => κ m (n + 1)) q).measure_preimage hs'.nullMeasurableSet).trans (col_null _ _)
  have h := (mp.measure_preimage hs.nullMeasurableSet).trans h0
  rw [ae_iff]
  convert h using 2
  ext W; simp [Λ, eq_comm]

/-- The weight `∏_{a<b} |Λ_b - Λ_a|²` from the generalized Schur decomposition. -/
noncomputable def weight (W : Fin (n + 1) → Fin m → Fin (n + 1) → ℂ) : ℝ := ∏ a, ∏ b ∈ Finset.Ioi a, ‖Λ W b - Λ W a‖ ^ 2

omit [NeZero m] in
lemma weight_succ (W : Fin (n + 1) → Fin m → Fin (n + 1) → ℂ) :
    weight W = (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, ‖Λ W b.succ - Λ W a.succ‖ ^ 2) * ∏ q : Fin n, ‖Λ W q.succ - Λ W 0‖ ^ 2 := by
  unfold weight
  rw [Fin.prod_univ_succ, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fin.prod_Ioi_succ]
  · rw [Fin.prod_Ioi_zero]

/-- total weight -/
theorem weight_integral : ∫ W, weight W ∂(πκ m (n + 1) (n + 1)) = (n + 1).factorial * (∏ a ∈ Finset.range (n + 1), a.factorial : ℕ) ^ m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h : ∫ W, ((weight W : ℝ) : ℂ) ∂(πκ m (n + 1) (n + 1)) = (n + 1).factorial * ((∏ a ∈ Finset.range (n + 1), a.factorial : ℕ) : ℂ) ^ m := by
    unfold weight
    simp_rw [vdm_sq (n + 1) (Λ _)]
    unfold Λ
    have nn : ∀ σ τ : Equiv.Perm (Fin (n + 1)), Nice (πκ m (n + 1) (n + 1)) (fun W => ((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ)
        * (∏ q, ((∏ j, W q j q) ^ (σ q : ℕ) * conj (∏ j, W q j q) ^ (τ q : ℕ)))) := fun σ τ =>
      (Nice.const _).mul (nice_mon id (fun q => (σ q : ℕ)) (fun q => (τ q : ℕ)))
    rw [integral_finsetSum _ fun σ _ => (Nice.sum _ fun τ _ => nn σ τ).integrable]
    simp_rw [integral_finsetSum _ fun τ _ => (nn _ τ).integrable, integral_const_mul]
    have key : ∀ σ τ : Equiv.Perm (Fin (n + 1)), ∫ W, (∏ q, ((∏ j, W q j q) ^ (σ q : ℕ) * conj (∏ j, W q j q) ^ (τ q : ℕ))) ∂(πκ m (n + 1) (n + 1))
        = ∏ q, (Matrix.diagonal fun a : Fin (n + 1) => (((a : ℕ).factorial : ℂ)) ^ m) (σ q) (τ q) := by
      intro σ τ
      unfold πκ
      rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun q (w : Fin m → Fin (n + 1) → ℂ) => (∏ j, w j q) ^ (σ q : ℕ) * conj (∏ j, w j q) ^ (τ q : ℕ))]
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [col_diag q hm, Matrix.diagonal_apply]
      simp only [Fin.ext_iff]
    simp_rw [key]
    rw [det_sum, Matrix.det_diagonal, Finset.prod_pow, Fin.prod_univ_eq_prod_range (fun a => (a.factorial : ℂ))]
    push_cast; rfl
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- weighted squared norm -/
lemma main_int : ∫ W, (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, ‖Λ W b.succ - Λ W a.succ‖ ^ 2) * ∑ r, ‖ell W 0 r‖ ^ 2 ∂(πκ m (n + 1) (n + 1))
    = (1 + m * n / 2) * ((n + 1).factorial * (∏ a ∈ Finset.range (n + 1), a.factorial : ℕ) ^ m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let F : (Fin m → Fin (n + 1) → ℂ) × (Fin n → Fin m → Fin (n + 1) → ℂ) → ℂ := fun p =>
    ((∏ a, ∏ b ∈ Finset.Ioi a, ‖(∏ j, p.2 b j b.succ) - (∏ j, p.2 a j a.succ)‖ ^ 2 : ℝ) : ℂ) * V (lv (fun j => p.1 j 0) 0 n Fin.succ p.2) 0
  have mp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin m → Fin (n + 1) → ℂ) 0)
      (πκ m (n + 1) (n + 1)) ((κ m (n + 1)).prod (πκ m (n + 1) n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => κ m (n + 1)) 0
  have e : ∀ W, (((∏ a : Fin n, ∏ b ∈ Finset.Ioi a, ‖Λ W b.succ - Λ W a.succ‖ ^ 2) * ∑ r, ‖ell W 0 r‖ ^ 2 : ℝ) : ℂ)
      = F (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin m → Fin (n + 1) → ℂ) 0 W) := by
    intro W
    rw [ofReal_mul]
    have : ((∑ r, ‖ell W 0 r‖ ^ 2 : ℝ) : ℂ) = V (ell W) 0 := by
      unfold V; push_cast
      exact Finset.sum_congr rfl fun r _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [this]; rfl
  have hF : Integrable F ((κ m (n + 1)).prod (πκ m (n + 1) n)) := by
    apply Nice.integrable
    have n2 : ∀ q j r, Nice ((κ m (n + 1)).prod (πκ m (n + 1) n)) (fun p => p.2 q j r) := fun q j r =>
      (nice_c q j r).comp measurePreserving_snd
    have n1 : ∀ j r, Nice ((κ m (n + 1)).prod (πκ m (n + 1) n)) (fun p => p.1 j r) := fun j r =>
      (nice_entry j r).comp measurePreserving_fst
    have nl := fun r => nice_lv_gen (μ := (κ m (n + 1)).prod (πκ m (n + 1) n)) 0 n Fin.succ (fun p j => p.1 j 0) (fun j => n1 j 0) (fun p => p.2) n2 0 r
    refine Nice.mul ?_ (Nice.sum _ fun r _ => (nl r).mul (nl r).conj)
    simp_rw [vdm_sq n (fun q => ∏ j, _)]
    exact Nice.sum _ fun σ _ => Nice.sum _ fun τ _ => (Nice.const _).mul (Nice.prod _ fun q _ =>
      ((Nice.prod _ fun j _ => n2 _ _ _).pow _).mul ((Nice.prod _ fun j _ => n2 _ _ _).conj.pow _))
  have h : ∫ W, (((∏ a : Fin n, ∏ b ∈ Finset.Ioi a, ‖Λ W b.succ - Λ W a.succ‖ ^ 2) * ∑ r, ‖ell W 0 r‖ ^ 2 : ℝ) : ℂ) ∂(πκ m (n + 1) (n + 1))
      = (1 + m * n / 2) * ((n + 1).factorial * ((∏ a ∈ Finset.range (n + 1), a.factorial : ℕ) : ℂ) ^ m) := by
    simp_rw [e]
    rw [mp.integral_comp', integral_prod F hF]
    simp only [F]
    simp_rw [inner, integral_const_mul]
    rw [outer (0 : Fin (n + 1)) (Dc m n), Φ_Dc m n hm, Finset.prod_range_succ, Nat.factorial_succ]
    push_cast; rw [mul_pow]; ring
  rw [integral_complex_ofReal] at h
  apply ofReal_injective
  rw [h]; push_cast; ring

/-- **Conjecture of Burda, Spisak and Vivo**, Eq. (59), in the generalized Schur form.
`O W` is the overlap `‖l‖² ‖r‖²` of the left and right eigenvectors (normalised by `l r = 1`) of the product of the `m`
triangular matrices, for the eigenvalue `Λ₀`. With `N = n + 1`, its average with respect to the density proportional to
`∏_{a<b} |Λ_b - Λ_a|²` times the standard Gaussian measure is `1 + (m/2) (N - 1)`. -/
theorem overlap (O : (Fin (n + 1) → Fin m → Fin (n + 1) → ℂ) → ℝ)
    (hO : ∀ W, Function.Injective (Λ W) → ∀ l r : Fin (n + 1) → ℂ, Matrix.vecMul l (prodTri W) = Λ W 0 • l →
      Matrix.mulVec (prodTri W) r = Λ W 0 • r → l ⬝ᵥ r = 1 → O W = (∑ i, ‖l i‖ ^ 2) * ∑ i, ‖r i‖ ^ 2) :
    (∫ W, weight W * O W ∂(πκ m (n + 1) (n + 1))) / ∫ W, weight W ∂(πκ m (n + 1) (n + 1)) = 1 + (m / 2) * n := by
  have h : ∫ W, weight W * O W ∂(πκ m (n + 1) (n + 1))
      = ∫ W, (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, ‖Λ W b.succ - Λ W a.succ‖ ^ 2) * ∑ r, ‖ell W 0 r‖ ^ 2 ∂(πκ m (n + 1) (n + 1)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne (m := m) (n := n)] with W hW
    rw [weight_succ, mul_assoc]
    by_cases hi : Function.Injective fun q : Fin n => Λ W q.succ
    · congr 1
      refine overlap_eq W hW (O W) (hO W ?_)
      intro a b hab
      induction a using Fin.cases with
      | zero => induction b using Fin.cases with
        | zero => rfl
        | succ b => exact absurd hab (hW b)
      | succ a => induction b using Fin.cases with
        | zero => exact absurd hab.symm (hW a)
        | succ b => exact congrArg _ (hi hab)
    · have : (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, ‖Λ W b.succ - Λ W a.succ‖ ^ 2) = 0 := by
        simp only [Function.Injective, not_forall] at hi
        obtain ⟨a, b, hab, hne⟩ := hi
        rcases lt_or_gt_of_ne hne with h | h
        · exact Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_Ioi.2 h) (by simp [hab]))
        · exact Finset.prod_eq_zero (Finset.mem_univ b) (Finset.prod_eq_zero (Finset.mem_Ioi.2 h) (by simp [hab]))
      rw [this, zero_mul, zero_mul]
  rw [h, main_int, weight_integral, mul_div_assoc, div_self, mul_one]
  · ring
  · have : (∏ a ∈ Finset.range (n + 1), a.factorial) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => a.factorial_ne_zero
    positivity
end
end Gin
end GI

#print axioms Gin.overlap
#print axioms Gin.weight_integral
