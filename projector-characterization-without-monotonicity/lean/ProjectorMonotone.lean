import Mathlib

set_option linter.unusedSectionVars false

open Filter Topology Metric

namespace PBW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] in
/-- Ekeland's variational principle (weak form) for a continuous nonnegative function. -/
theorem ekeland (φ : E → ℝ) (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) (ε : ℝ) (hε : 0 < ε)
    (x0 : E) : ∃ z, φ z + ε * ‖z - x0‖ ≤ φ x0 ∧ ∀ w, φ z ≤ φ w + ε * ‖w - z‖ := by
  classical
  let S : E → Set E := fun y => {w | φ w + ε * ‖w - y‖ ≤ φ y}
  have self_mem : ∀ y, y ∈ S y := fun y => by simp [S]
  have trans : ∀ y v w, v ∈ S y → w ∈ S v → w ∈ S y := by
    intro y v w hv hw
    simp only [S, Set.mem_ofPred_eq] at *
    have := norm_sub_le_norm_sub_add_norm_sub w v y
    nlinarith
  have closed : ∀ y, IsClosed (S y) := fun y =>
    isClosed_le (by fun_prop) continuous_const
  have pick : ∀ (n : ℕ) (y : E), ∃ w ∈ S y, φ w < sInf (φ '' S y) + (1/2 : ℝ) ^ n := by
    intro n y
    have hne : (φ '' S y).Nonempty := ⟨φ y, Set.mem_image_of_mem φ (self_mem y)⟩
    obtain ⟨a, ha1, ha⟩ := Real.lt_sInf_add_pos hne (by positivity : (0:ℝ) < (1/2) ^ n)
    obtain ⟨w, hw, rfl⟩ := ha1
    exact ⟨w, hw, ha⟩
  choose P hPS hPlt using pick
  let seq : ℕ → E := fun n => Nat.rec x0 (fun k y => P k y) n
  have seq_succ : ∀ n, seq (n+1) = P n (seq n) := fun n => rfl
  have seq_zero : seq 0 = x0 := rfl
  have bdd : ∀ y, BddBelow (φ '' S y) := fun y => ⟨0, by rintro _ ⟨w, -, rfl⟩; exact h0 w⟩
  -- (B) small sets
  have small : ∀ n w, w ∈ S (seq (n+1)) → ε * ‖w - seq (n+1)‖ ≤ (1/2 : ℝ) ^ n := by
    intro n w hw
    have hw' : w ∈ S (seq n) := trans _ _ _ (by rw [seq_succ]; exact hPS _ _) hw
    have hinf : sInf (φ '' S (seq n)) ≤ φ w := csInf_le (bdd _) ⟨w, hw', rfl⟩
    have hlt := hPlt n (seq n)
    rw [← seq_succ] at hlt
    simp only [S, Set.mem_ofPred_eq] at hw
    linarith
  -- (C) later terms lie in earlier sets
  have later : ∀ n m, n ≤ m → seq m ∈ S (seq n) := by
    intro n m hnm
    induction hnm with
    | refl => exact self_mem _
    | step h ih =>
      rename_i k
      exact trans _ _ _ ih (by rw [seq_succ]; exact hPS _ _)
  have geo : ∀ n m, n + 1 ≤ m → ‖seq m - seq (n+1)‖ ≤ (1/2 : ℝ) ^ n / ε := by
    intro n m h
    rw [le_div_iff₀ hε, mul_comm]
    exact small n _ (later _ _ h)
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (1/2 : ℝ) ^ n / ε < δ := by
      have : Tendsto (fun n : ℕ => (1/2 : ℝ) ^ n / ε) atTop (𝓝 (0 / ε)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).div_const ε
      rw [zero_div] at this
      exact (this.eventually (gt_mem_nhds hδ)).exists
    refine ⟨n+1, fun m hm => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (geo n m hm) hn
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have zmem : ∀ n, z ∈ S (seq n) := fun n =>
    (closed _).mem_of_tendsto hz (eventually_atTop.2 ⟨n, fun m hm => later n m hm⟩)
  refine ⟨z, by simpa [S, seq_zero] using zmem 0, fun w => ?_⟩
  by_cases hw : w ∈ S z
  · -- then w = z
    have hwn : ∀ n, ‖w - seq (n+1)‖ ≤ (1/2 : ℝ) ^ n / ε := by
      intro n
      rw [le_div_iff₀ hε, mul_comm]
      exact small n w (trans _ _ _ (zmem (n+1)) hw)
    have hlim : Tendsto seq atTop (𝓝 w) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2 : Tendsto (fun n : ℕ => (1/2 : ℝ) ^ (n - 1) / ε) atTop (𝓝 0) := by
        have : Tendsto (fun n : ℕ => (1/2 : ℝ) ^ n / ε) atTop (𝓝 (0 / ε)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).div_const ε
        rw [zero_div] at this
        exact this.comp (tendsto_sub_atTop_nat 1)
      refine squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩) h2
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [norm_norm, norm_sub_rev]
      simpa using hwn k
    have : w = z := tendsto_nhds_unique hlim hz
    subst this
    simp
  · simp only [S, Set.mem_ofPred_eq, not_le] at hw
    linarith

open scoped RealInnerProductSpace

/-- `f = ½‖x - T x‖²` is Gâteaux differentiable with gradient `x - T x`. -/
def Gateaux (T : E → E) : Prop := ∀ x v : E,
  HasDerivAt (fun t : ℝ => ‖(x + t • v) - T (x + t • v)‖ ^ 2 / 2) (⟪x - T x, v⟫) 0

variable {T : E → E}

omit [CompleteSpace E] in
theorem kderiv (hT : Gateaux T) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ‖(x + s • v) - T (x + s • v)‖ ^ 2 / 2)
      (⟪(x + t • v) - T (x + t • v), v⟫) t := by
  have h := hT (x + t • v) v
  have h1 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have h0 : HasDerivAt (fun s : ℝ => ‖((x + t • v) + s • v) - T ((x + t • v) + s • v)‖ ^ 2 / 2)
      (⟪(x + t • v) - T (x + t • v), v⟫) ((fun s : ℝ => s - t) t) := by simpa using h
  have h2 := HasDerivAt.comp t (h := fun s : ℝ => s - t) h0 h1
  have e : ∀ s : ℝ, (x + t • v) + (s - t) • v = x + s • v := by
    intro s; rw [sub_smul]; abel
  convert h2 using 1
  · funext s; simp only [Function.comp, e]
  · ring

theorem line_lip (hT : Gateaux T) (x v : E) (a b : ℝ) :
    |‖(x + b • v) - T (x + b • v)‖ - ‖(x + a • v) - T (x + a • v)‖| ≤ ‖v‖ * |b - a| := by
  set w : ℝ → E := fun t => (x + t • v) - T (x + t • v) with hw
  have hk : ∀ t, HasDerivAt (fun s => ‖w s‖ ^ 2 / 2) (⟪w t, v⟫) t := fun t => kderiv hT x v t
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε2 : ∀ t, 0 < ‖w t‖ ^ 2 + (ε/2) ^ 2 := fun t => by positivity
  let F : ℝ → ℝ := fun t => Real.sqrt (‖w t‖ ^ 2 + (ε/2) ^ 2)
  have hF : ∀ t, HasDerivAt F (2 * (⟪w t, v⟫) / (2 * Real.sqrt (‖w t‖ ^ 2 + (ε/2) ^ 2))) t := by
    intro t
    have hk2 : HasDerivAt (fun s => ‖w s‖ ^ 2 + (ε/2) ^ 2) (2 * (⟪w t, v⟫)) t := by
      have := ((hk t).const_mul 2).add_const ((ε/2) ^ 2)
      convert this using 1
      funext s; ring
    exact hk2.sqrt (hε2 t).ne'
  have hwle : ∀ t, ‖w t‖ ≤ F t := fun t => by
    have := Real.abs_le_sqrt (le_of_lt (lt_add_of_pos_right (‖w t‖ ^ 2) (by positivity : (0:ℝ) < (ε/2)^2)))
    simpa [abs_of_nonneg (norm_nonneg _)] using this
  have hFle : ∀ t, F t ≤ ‖w t‖ + ε/2 := fun t => by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (w t)]
  have bound : ∀ t ∈ (Set.univ : Set ℝ),
      ‖2 * (⟪w t, v⟫) / (2 * Real.sqrt (‖w t‖ ^ 2 + (ε/2) ^ 2))‖ ≤ ‖v‖ := by
    intro t _
    have hQ : 0 < Real.sqrt (‖w t‖ ^ 2 + (ε/2) ^ 2) := Real.sqrt_pos.2 (hε2 t)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by positivity : 0 < 2 * Real.sqrt (‖w t‖ ^ 2 + (ε/2) ^ 2)),
      div_le_iff₀ (by positivity)]
    have h1 := abs_real_inner_le_norm (w t) v
    have h2 := hwle t
    nlinarith [norm_nonneg v]
  have mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hF t).hasDerivWithinAt) bound convex_univ (Set.mem_univ a) (Set.mem_univ b)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at mvt
  have := hwle a; have := hwle b; have := hFle a; have := hFle b
  rw [abs_le] at mvt ⊢
  constructor <;> linarith [mvt.1, mvt.2]

theorem glip (hT : Gateaux T) (x y : E) : |‖y - T y‖ - ‖x - T x‖| ≤ ‖y - x‖ := by
  have := line_lip hT x (y - x) 0 1
  simpa using this

theorem gcont (hT : Gateaux T) : Continuous (fun x => ‖x - T x‖) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact glip hT y x

theorem ek_point (hT : Gateaux T) (z : E) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hz : ∀ w, ‖z - T z‖ ≤ ‖w - T w‖ + ε * ‖w - z‖) : ‖z - T z‖ = 0 := by
  by_contra hne
  set G := ‖z - T z‖ with hG
  have Gpos : 0 < G := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  set u : E := G⁻¹ • (z - T z) with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Gpos, ← hG, inv_mul_cancel₀ Gpos.ne']
  have hd := hT z (-u)
  have hval : (⟪z - T z, -u⟫) = -G := by
    rw [inner_neg_right, hu, inner_smul_right, real_inner_self_eq_norm_sq, ← hG]
    field_simp
  rw [hval] at hd
  have hlim := hd.tendsto_slope_zero_right
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), -(ε * G) ≤ s⁻¹ • (‖(z + (0 + s) • -u) - T (z + (0 + s) • -u)‖ ^ 2 / 2
      - ‖(z + (0:ℝ) • -u) - T (z + (0:ℝ) • -u)‖ ^ 2 / 2) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0:ℝ) < G / ε)] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    set H := ‖(z + s • -u) - T (z + s • -u)‖
    have h1 := hz (z + s • -u)
    have hn : ‖z + s • -u - z‖ = s := by
      rw [add_sub_cancel_left, norm_smul, norm_neg, hun, Real.norm_eq_abs, abs_of_pos hs0, mul_one]
    rw [hn] at h1
    have hes : ε * s < G := by rwa [lt_div_iff₀ hε, mul_comm] at hs1
    have hH : G - ε * s ≤ H := by linarith
    have hsq : (G - ε * s) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by linarith) hH 2
    rw [← hG]
    rw [show s⁻¹ * (H ^ 2 / 2 - G ^ 2 / 2) = (H ^ 2 - G ^ 2) / (2 * s) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    have hexp : (G - ε * s) ^ 2 = G ^ 2 - 2 * (ε * G) * s + (ε * s) ^ 2 := by ring
    nlinarith [sq_nonneg (ε * s)]
  have := ge_of_tendsto hlim hev
  nlinarith

/-- Every point has points of `Fix T` almost as close as `‖x - T x‖`. -/
theorem nearC (hT : Gateaux T) (x : E) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c, T c = c ∧ ‖x - c‖ ^ 2 ≤ ‖x - T x‖ ^ 2 + δ := by
  set G := ‖x - T x‖ with hG
  rcases (norm_nonneg (x - T x)).eq_or_lt with h0 | hpos
  · refine ⟨x, ?_, by simp; positivity⟩
    have : x - T x = 0 := norm_eq_zero.1 h0.symm
    exact (sub_eq_zero.1 this).symm
  set r := G ^ 2 / (G ^ 2 + δ) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; linarith
  set ε := Real.sqrt r with hε
  have hεpos : 0 < ε := Real.sqrt_pos.2 hr0
  have hε1 : ε < 1 := by rw [hε, Real.sqrt_lt' one_pos]; simpa using hr1
  have hεsq : ε ^ 2 = r := Real.sq_sqrt hr0.le
  obtain ⟨z, hz1, hz2⟩ := ekeland (fun y => ‖y - T y‖) (gcont hT) (fun _ => norm_nonneg _) ε hεpos x
  have hz0 := ek_point hT z ε hεpos hε1 hz2
  refine ⟨z, (sub_eq_zero.1 (norm_eq_zero.1 hz0)).symm, ?_⟩
  rw [hz0, zero_add, ← hG] at hz1
  have h2 : (ε * ‖z - x‖) ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by positivity) hz1 2
  rw [mul_pow, hεsq, hr, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
  rw [norm_sub_rev]
  have hG2 : 0 < G ^ 2 := by positivity
  nlinarith

/-- `‖x - T x‖` is at most the distance to any fixed point. -/
theorem le_fix (hT : Gateaux T) (x c : E) (hc : T c = c) : ‖x - T x‖ ≤ ‖x - c‖ := by
  have := glip hT c x
  rw [hc, sub_self, norm_zero, sub_zero] at this
  exact (le_abs_self _).trans this

/-- The gradient inequality for `ψ = ½‖·‖² - ½‖· - T ·‖²`. -/
theorem grad_ineq (hT : Gateaux T) (x y : E) :
    ⟪T x, y - x⟫ ≤ (‖y‖ ^ 2 / 2 - ‖y - T y‖ ^ 2 / 2) - (‖x‖ ^ 2 / 2 - ‖x - T x‖ ^ 2 / 2) := by
  set w := y - x with hw
  let ψ : E → ℝ := fun p => ‖p‖ ^ 2 / 2 - ‖p - T p‖ ^ 2 / 2
  let φ : ℝ → ℝ := fun t => ψ (x + t • w)
  -- derivative of φ at 0
  have hq : HasDerivAt (fun t : ℝ => ‖x + t • w‖ ^ 2 / 2) ⟪x, w⟫ 0 := by
    have e : (fun t : ℝ => ‖x + t • w‖ ^ 2 / 2) =
        fun t => ‖x‖ ^ 2 / 2 + t * ⟪x, w⟫ + t ^ 2 * (‖w‖ ^ 2 / 2) := by
      funext t
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [e]
    have := (((hasDerivAt_id (0:ℝ)).mul_const ⟪x, w⟫).const_add (‖x‖ ^ 2 / 2)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (‖w‖ ^ 2 / 2))
    convert this using 1
    · funext t; simp
    · simp
  have hφ : HasDerivAt φ ⟪T x, w⟫ 0 := by
    have := hq.sub (hT x w)
    convert this using 1
    rw [inner_sub_left]; ring
  -- lower bounds by affine functions
  have lower : ∀ p c, T c = c → ⟪p, c⟫ - ‖c‖ ^ 2 / 2 ≤ ψ p := by
    intro p c hc
    have h := le_fix hT p c hc
    have h2 : ‖p - T p‖ ^ 2 ≤ ‖p - c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_sub_sq_real p c] at h2
    simp only [ψ]; linarith
  -- chord inequality
  have chord : ∀ t, 0 < t → t < 1 → φ t ≤ (1 - t) * φ 0 + t * φ 1 := by
    intro t ht0 ht1
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨c, hc, hcl⟩ := nearC hT (x + t • w) (2 * η) (by positivity)
    have hup : φ t ≤ ⟪x + t • w, c⟫ - ‖c‖ ^ 2 / 2 + η := by
      simp only [φ, ψ]
      rw [norm_sub_sq_real (x + t • w) c] at hcl
      linarith
    have l0 := lower (x + (0:ℝ) • w) c hc
    have l1 := lower (x + (1:ℝ) • w) c hc
    have aff : ⟪x + t • w, c⟫ = (1 - t) * ⟪x + (0:ℝ) • w, c⟫ + t * ⟪x + (1:ℝ) • w, c⟫ := by
      simp only [zero_smul, add_zero, one_smul, inner_add_left, inner_smul_left]
      simp; ring
    simp only [φ] at *
    nlinarith
  -- slope argument
  have hlim := hφ.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ • (φ (0 + t) - φ 0) ≤ φ 1 - φ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ ht0]
    have := chord t ht0 ht1
    linarith
  have key := le_of_tendsto hlim hev
  have e0 : φ 0 = ψ x := by simp [φ]
  have e1 : φ 1 = ψ y := by simp [φ, hw]
  rw [e0, e1] at key
  exact key

/-- **Answer to Open Problem 3.4 of Bauschke–Bùi–Wang.** If `f = ½‖· - T ·‖²` is Gâteaux
differentiable on a Hilbert space with `∇f = Id - T`, then `T` is monotone; moreover `T` is
idempotent and `T x` is a nearest point of `Fix T` to `x`. By Theorem 3.2 of the paper,
`T` is therefore the projector onto a nonempty closed convex set. -/
theorem main (hT : Gateaux T) :
    (∀ x y, 0 ≤ ⟪T x - T y, x - y⟫) ∧ (∀ x, T (T x) = T x) ∧
    (∀ x c, T c = c → ‖x - T x‖ ≤ ‖x - c‖) := by
  refine ⟨fun x y => ?_, fun x => ?_, fun x c hc => le_fix hT x c hc⟩
  · have h1 := grad_ineq hT x y
    have h2 := grad_ineq hT y x
    have e : ⟪T x - T y, x - y⟫ = -(⟪T x, y - x⟫ + ⟪T y, x - y⟫) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    rw [e]; linarith
  · have h := grad_ineq hT x (T x)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real x (T x),
      real_inner_comm] at h
    have h0 : ‖T x - T (T x)‖ ^ 2 ≤ 0 := by linarith
    have : ‖T x - T (T x)‖ = 0 := by
      have := sq_nonneg ‖T x - T (T x)‖
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h0 this)
    exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm


/-- Affine lower bounds for `h = ½‖·‖² - f`. -/
theorem lower_h (hT : Gateaux T) (p c : E) (hc : T c = c) :
    ⟪p, c⟫ - ‖c‖ ^ 2 / 2 ≤ ‖p‖ ^ 2 / 2 - ‖p - T p‖ ^ 2 / 2 := by
  have h := le_fix hT p c hc
  have h2 : ‖p - T p‖ ^ 2 ≤ ‖p - c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real p c] at h2
  linarith

/-- Directional derivative of `h` along a line. -/
theorem h_deriv (hT : Gateaux T) (x w : E) :
    HasDerivAt (fun t : ℝ => ‖x + t • w‖ ^ 2 / 2 - ‖(x + t • w) - T (x + t • w)‖ ^ 2 / 2)
      ⟪T x, w⟫ 0 := by
  have hq : HasDerivAt (fun t : ℝ => ‖x + t • w‖ ^ 2 / 2) ⟪x, w⟫ 0 := by
    have e : (fun t : ℝ => ‖x + t • w‖ ^ 2 / 2) =
        fun t => ‖x‖ ^ 2 / 2 + t * ⟪x, w⟫ + t ^ 2 * (‖w‖ ^ 2 / 2) := by
      funext t
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [e]
    have := (((hasDerivAt_id (0:ℝ)).mul_const ⟪x, w⟫).const_add (‖x‖ ^ 2 / 2)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (‖w‖ ^ 2 / 2))
    convert this using 1
    · funext t; simp
    · simp
  have := hq.sub (hT x w)
  convert this using 1
  rw [inner_sub_left]; ring

/-- `Fix T` is closed. -/
theorem fix_closed (hT : Gateaux T) : IsClosed {x : E | T x = x} := by
  have : {x : E | T x = x} = (fun x => ‖x - T x‖) ⁻¹' {0} := by
    ext x; simp [sub_eq_zero, eq_comm]
  rw [this]
  exact (isClosed_singleton).preimage (gcont hT)

/-- `Fix T` is convex (Ekeland applied to `⟪·, p⟫ - h`). -/
theorem fix_convex (hT : Gateaux T) : Convex ℝ {x : E | T x = x} := by
  intro c1 hc1 c2 hc2 a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hc1 hc2
  set p := a • c1 + b • c2 with hp
  set K := a * (‖c1‖ ^ 2 / 2) + b * (‖c2‖ ^ 2 / 2)
  let ψ : E → ℝ := fun w => K - ⟪w, p⟫ + (‖w‖ ^ 2 / 2 - ‖w - T w‖ ^ 2 / 2)
  have ψnn : ∀ w, 0 ≤ ψ w := by
    intro w
    have l1 := lower_h hT w c1 hc1
    have l2 := lower_h hT w c2 hc2
    have e : ⟪w, p⟫ = a * ⟪w, c1⟫ + b * ⟪w, c2⟫ := by
      rw [hp, inner_add_right, inner_smul_right, inner_smul_right]
    simp only [ψ, K]
    rw [e]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith
  have ψc : Continuous ψ := by
    have := gcont hT
    simp only [ψ]; fun_prop
  -- for each ε, a fixed point within ε of p
  have close : ∀ ε, 0 < ε → ∃ q, T q = q ∧ ‖p - q‖ ≤ ε := by
    intro ε hε
    obtain ⟨z, -, hz⟩ := ekeland ψ ψc ψnn ε hε 0
    refine ⟨T z, ?_, ?_⟩
    · exact (main hT).2.1 z
    set v := p - T z with hv
    have hd : HasDerivAt (fun s : ℝ => ψ (z + s • v)) (⟪T z, v⟫ - ⟪p, v⟫) 0 := by
      have h1 := h_deriv hT z v
      have h2 : HasDerivAt (fun s : ℝ => K - ⟪z + s • v, p⟫) (-⟪p, v⟫) 0 := by
        have e : (fun s : ℝ => K - ⟪z + s • v, p⟫) = fun s => (K - ⟪z, p⟫) - s * ⟪v, p⟫ := by
          funext s; rw [inner_add_left, inner_smul_left]; simp; ring
        rw [e]
        have := ((hasDerivAt_id (0:ℝ)).mul_const ⟪v, p⟫).const_sub (K - ⟪z, p⟫)
        convert this using 1
        · simp
        · simp [real_inner_comm]
      have := h2.add h1
      convert this using 1; ring
    have hval : ⟪T z, v⟫ - ⟪p, v⟫ = -‖v‖ ^ 2 := by
      rw [← inner_sub_left, show T z - p = -v by rw [hv]; abel, inner_neg_left,
        real_inner_self_eq_norm_sq]
    rw [hval] at hd
    have hlim := hd.tendsto_slope_zero_right
    have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), -(ε * ‖v‖) ≤
        s⁻¹ • (ψ (z + (0 + s) • v) - ψ (z + (0:ℝ) • v)) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have h1 := hz (z + s • v)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h1
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
      rw [le_inv_mul_iff₀ hs]
      linarith
    have key := ge_of_tendsto hlim hev
    have hn := norm_nonneg v
    by_contra hcon
    push Not at hcon
    nlinarith
  rw [← (fix_closed hT).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq, hpq⟩ := close (ε / 2) (by positivity)
  exact ⟨q, hq, by rw [dist_eq_norm]; linarith⟩

/-- **Full answer to Open Problem 3.4 (no monotonicity assumed).** If `f = ½‖· - T ·‖²` is
Gâteaux differentiable on a real Hilbert space with `∇f = Id - T`, then `C = Fix T` is a
nonempty (if `E` is), closed, convex set, and `T x` is a nearest point of `C` to `x`;
i.e. `T = P_C`. Monotonicity of `T` is also proved. -/
theorem projector (hT : Gateaux T) :
    IsClosed {x : E | T x = x} ∧ Convex ℝ {x : E | T x = x} ∧
    (∀ x, T x ∈ {x : E | T x = x}) ∧
    (∀ x, ∀ c ∈ {x : E | T x = x}, ‖x - T x‖ ≤ ‖x - c‖) ∧
    (∀ x y, 0 ≤ ⟪T x - T y, x - y⟫) :=
  ⟨fix_closed hT, fix_convex hT, fun x => (main hT).2.1 x,
    fun x c hc => le_fix hT x c hc, (main hT).1⟩

/-- Uniqueness: `T x` is the only nearest point, so `T` is the metric projection. -/
theorem nearest_unique (hT : Gateaux T) (x c : E) (hc : T c = c)
    (hmin : ∀ d, T d = d → ‖x - c‖ ≤ ‖x - d‖) : c = T x := by
  have hK := fix_convex hT
  have hTx : T (T x) = T x := (main hT).2.1 x
  set m : E := (1/2 : ℝ) • c + (1/2 : ℝ) • T x with hm
  have hmF : T m = m := hK hc hTx (by norm_num) (by norm_num) (by norm_num)
  have h3 := le_fix hT x m hmF
  have h4 : ‖x - c‖ ≤ ‖x - T x‖ := hmin _ hTx
  have par := parallelogram_law_with_norm ℝ (x - c) (x - T x)
  have e1 : (x - c) + (x - T x) = (2 : ℝ) • (x - m) := by rw [hm]; module
  have e2 : (x - c) - (x - T x) = T x - c := by abel
  rw [e1, e2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)] at par
  have h5 : ‖T x - c‖ ^ 2 ≤ 0 := by
    have := norm_nonneg (x - m); have := norm_nonneg (x - c); have := norm_nonneg (x - T x)
    nlinarith
  have : ‖T x - c‖ = 0 := by nlinarith [norm_nonneg (T x - c)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

end PBW
