import Mathlib

open MeasureTheory Filter Topology Set Real
open scoped InnerProductSpace RealInnerProductSpace

namespace ILVDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Model A step direction is close to the normalised gradient. -/
lemma dir_close (F : E → ℝ) (g xs x z : E) (r δ ε : ℝ) (hg : g ≠ 0) (hr : 0 < r)
    (hx : ‖x - xs‖ + r < δ)
    (hF : ∀ a ∈ Metric.ball xs δ, ∀ b ∈ Metric.ball xs δ, |F b - F a - ⟪g, b - a⟫| ≤ ε * ‖b - a‖)
    (hz : ‖z‖ ≤ 1) (hopt : F (x + r • ((‖g‖⁻¹) • g)) ≤ F (x + r • z)) :
    ‖z - (‖g‖⁻¹) • g‖ ^ 2 ≤ 4 * ε / ‖g‖ := by
  set u := (‖g‖⁻¹) • g with hu
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hun : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgn.ne']
  have hx0 : x ∈ Metric.ball xs δ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [norm_nonneg (x - xs)]
  have hmem : ∀ y : E, ‖y‖ ≤ 1 → x + r • y ∈ Metric.ball xs δ := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖x + r • y - xs‖ = ‖(x - xs) + r • y‖ := by congr 1; abel
      _ ≤ ‖x - xs‖ + ‖r • y‖ := norm_add_le _ _
      _ = ‖x - xs‖ + r * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ < δ := by nlinarith
  have hε0 : 0 ≤ ε := by
    have h := hF x hx0 (x + r • u) (hmem u hun.le)
    have : 0 < ‖x + r • u - x‖ := by
      rw [add_sub_cancel_left, norm_smul, hun, Real.norm_of_nonneg hr.le]; linarith
    by_contra hneg; push_neg at hneg
    have := abs_nonneg (F (x + r • u) - F x - ⟪g, x + r • u - x⟫)
    nlinarith
  have h1 := hF x hx0 (x + r • z) (hmem z hz)
  have h2 := hF x hx0 (x + r • u) (hmem u hun.le)
  simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, inner_smul_right] at h1 h2
  rw [hun] at h2
  have hgu : ⟪g, u⟫ = ‖g‖ := by
    rw [hu, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  rw [hgu] at h2
  have a1 := (abs_le.mp h1).2
  have a2 := (abs_le.mp h2).1
  -- r ⟪g,z⟫ ≥ r ‖g‖ - 2 ε r
  have key : ‖g‖ - 2 * ε ≤ ⟪g, z⟫ := by
    have : r * (‖g‖ - 2 * ε) ≤ r * ⟪g, z⟫ := by nlinarith [mul_le_mul_of_nonneg_left hz (mul_nonneg hε0 hr.le)]
    exact le_of_mul_le_mul_left this hr
  have hzu : 1 - 2 * ε / ‖g‖ ≤ ⟪z, u⟫ := by
    rw [hu, inner_smul_right, real_inner_comm]
    have : (1 - 2 * ε / ‖g‖) = ‖g‖⁻¹ * (‖g‖ - 2 * ε) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left key (by positivity)
  have hexp : ‖z - u‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, u⟫ + ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real]
  rw [hexp, hun]
  have : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have e4 : 4 * ε / ‖g‖ = 2 * (2 * ε / ‖g‖) := by ring
  rw [e4]; nlinarith


section sets
variable {Θ : Type*} [MeasurableSpace Θ]

/-- Voters whose utility is `ε`-close to linear on the ball of radius `δ` around `xs`. -/
def Aset (f : Θ → E → ℝ) (g : Θ → E) (xs : E) (ε δ : ℝ) : Set Θ :=
  {θ | ∀ a ∈ Metric.ball xs δ, ∀ b ∈ Metric.ball xs δ,
    |f θ b - f θ a - ⟪g θ, b - a⟫| ≤ ε * ‖b - a‖}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma measurableSet_Aset (f : Θ → E → ℝ) (g : Θ → E) (xs : E) (ε δ : ℝ)
    (hfc : ∀ θ, Continuous (f θ)) (hfm : ∀ x, Measurable fun θ => f θ x) (hg : Measurable g) :
    MeasurableSet (Aset f g xs ε δ) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  set D' := Metric.ball xs δ ∩ D
  have hD'c : D'.Countable := hDc.mono inter_subset_right
  have heq : Aset f g xs ε δ = ⋂ a ∈ D', ⋂ b ∈ D',
      {θ | |f θ b - f θ a - ⟪g θ, b - a⟫| ≤ ε * ‖b - a‖} := by
    ext θ
    simp only [Aset, mem_setOf_eq, mem_iInter]
    constructor
    · intro h a ha b hb; exact h a ha.1 b hb.1
    · intro h a ha b hb
      set S : Set (E × E) := {p | |f θ p.2 - f θ p.1 - ⟪g θ, p.2 - p.1⟫| ≤ ε * ‖p.2 - p.1‖}
      have hS : IsClosed S := by
        apply isClosed_le
        · exact (((hfc θ).comp continuous_snd).sub ((hfc θ).comp continuous_fst) |>.sub
            (continuous_const.inner (continuous_snd.sub continuous_fst))).abs
        · exact continuous_const.mul (continuous_snd.sub continuous_fst).norm
      have hsub : D' ×ˢ D' ⊆ S := fun p hp => h p.1 hp.1 p.2 hp.2
      have hcl : (a, b) ∈ closure (D' ×ˢ D') := by
        rw [closure_prod_eq]
        exact ⟨hDd.open_subset_closure_inter Metric.isOpen_ball ha,
          hDd.open_subset_closure_inter Metric.isOpen_ball hb⟩
      exact closure_minimal hsub hS hcl
  rw [heq]
  refine MeasurableSet.biInter hD'c fun a _ => MeasurableSet.biInter hD'c fun b _ => ?_
  apply measurableSet_le
  · exact (((hfm b).sub (hfm a)).sub (hg.inner measurable_const)).abs
  · exact measurable_const

lemma Aset_anti (f : Θ → E → ℝ) (g : Θ → E) (xs : E) (ε : ℝ) {δ δ' : ℝ} (h : δ ≤ δ') :
    Aset f g xs ε δ' ⊆ Aset f g xs ε δ := fun θ hθ a ha b hb =>
  hθ a (Metric.ball_subset_ball h ha) b (Metric.ball_subset_ball h hb)

lemma mem_Aset_of_strict (F : E → ℝ) (g xs : E) (hF : HasStrictFDerivAt F (innerSL ℝ g) xs)
    (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ a ∈ Metric.ball xs δ, ∀ b ∈ Metric.ball xs δ,
      |F b - F a - ⟪g, b - a⟫| ≤ ε * ‖b - a‖ := by
  have h := (hF.isLittleO).def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ, hδ, fun a ha b hb => ?_⟩
  have hd : dist (b, a) (xs, xs) < δ := by
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨hb, ha⟩
  have := hball hd
  simpa [innerSL_apply_apply, Real.norm_eq_abs] using this

variable (ν : Measure Θ) [IsProbabilityMeasure ν]

lemma exists_delta (f : Θ → E → ℝ) (g : Θ → E) (xs : E)
    (hfc : ∀ θ, Continuous (f θ)) (hfm : ∀ x, Measurable fun θ => f θ x) (hg : Measurable g)
    (hstrict : ∀ᵐ θ ∂ν, HasStrictFDerivAt (f θ) (innerSL ℝ (g θ)) xs)
    (ε : ℝ) (hε : 0 < ε) (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ > 0, ν.real (Aset f g xs ε δ)ᶜ ≤ τ := by
  set s : ℕ → Set Θ := fun k => (Aset f g xs ε (1 / ((k:ℝ) + 1)))ᶜ
  have hs : ∀ k, MeasurableSet (s k) := fun k => (measurableSet_Aset f g xs ε _ hfc hfm hg).compl
  have hanti : Antitone s := by
    intro i j hij
    apply compl_subset_compl.mpr
    apply Aset_anti
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  have hnull : ν (⋂ k, s k) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hstrict)
    intro θ hθ hst
    simp only [mem_iInter, s, mem_compl_iff] at hθ
    obtain ⟨δ, hδ, hb⟩ := mem_Aset_of_strict (f θ) (g θ) xs hst ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact hθ k (Aset_anti f g xs ε hk.le (fun a ha b hb' => hb a ha b hb'))
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun k => (hs k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  have ht' : Tendsto (fun k => ν.real (s k)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    exact this
  obtain ⟨k, hk⟩ := (ht'.eventually (gt_mem_nhds hτ)).exists
  exact ⟨1 / ((k:ℝ) + 1), by positivity, hk.le⟩

lemma exists_gamma (g : Θ → E) (hg : Measurable g) (hg0 : ∀ᵐ θ ∂ν, g θ ≠ 0) (τ : ℝ) (hτ : 0 < τ) :
    ∃ γ > 0, ν.real {θ | ‖g θ‖ < γ} ≤ τ := by
  set s : ℕ → Set Θ := fun k => {θ | ‖g θ‖ < 1 / ((k:ℝ) + 1)}
  have hs : ∀ k, MeasurableSet (s k) := fun k => measurableSet_lt hg.norm measurable_const
  have hanti : Antitone s := by
    intro i j hij θ hθ
    simp only [s, mem_setOf_eq] at hθ ⊢
    refine lt_of_lt_of_le hθ ?_
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  have hnull : ν (⋂ k, s k) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hg0)
    intro θ hθ hne
    simp only [mem_iInter, s, mem_setOf_eq] at hθ
    have hpos := norm_pos_iff.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    linarith [hθ k]
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun k => (hs k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  have ht' : Tendsto (fun k => ν.real (s k)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    exact this
  obtain ⟨k, hk⟩ := (ht'.eventually (gt_mem_nhds hτ)).exists
  exact ⟨1 / ((k:ℝ) + 1), by positivity, hk.le⟩

end sets

end ILVDE

namespace ILVDE

open MeasureTheory Filter Topology Set Real ProbabilityTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Abstract drift lemma. `Y` is an adapted real process with bounded increments,
`G n` is (a version of) the conditional mean increment `E[Y(n+1) - Y n | ℱ n]`.
On any event where `Y` converges while eventually `G n ≤ -c * r n` with `∑ r = ∞`,
the event has probability zero. -/
theorem drift_event_null_bdd (ℱ : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) (hY : StronglyAdapted ℱ Y)
    (hYint : ∀ n, Integrable (Y n) P) (R : NNReal) (hR : ∀ n ω, |Y (n+1) ω - Y n ω| ≤ R)
    (G : ℕ → Ω → ℝ) (hG : ∀ n, P[Y (n+1) - Y n | ℱ n] =ᵐ[P] G n)
    (r : ℕ → ℝ) (hr : ¬ Summable r) (hr0 : ∀ n, 0 ≤ r n) (c : ℝ) (hc : 0 < c)
    (A : Set Ω)
    (hA : ∀ ω ∈ A, (∃ L, ∀ᶠ n in atTop, L ≤ Y n ω) ∧
        ∀ᶠ n in atTop, G n ω ≤ -c * r n) :
    P A = 0 := by
  set Z := martingalePart Y ℱ P
  have hmart : Martingale Z ℱ P := martingale_martingalePart hY hYint
  have hbdd : ∀ᵐ ω ∂P, ∀ i, |Z (i+1) ω - Z i ω| ≤ ((2 * R : NNReal) : ℝ) := by
    have := martingalePart_bdd_difference (μ := P) (f := Y) ℱ (R := (R:ℝ))
      (Eventually.of_forall fun ω i => by rw [Real.norm_eq_abs]; exact hR i ω)
    filter_upwards [this] with ω hω i
    have := hω i
    rw [Real.norm_eq_abs] at this
    simpa using this
  have hnot := hmart.ae_not_tendsto_atTop_atTop hbdd
  have hpp : ∀ᵐ ω ∂P, ∀ n, predictablePart Y ℱ P n ω = ∑ i ∈ Finset.range n, G i ω := by
    rw [ae_all_iff]
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun ω => by simp
    | succ n ih =>
      filter_upwards [ih, hG n] with ω h1 h2
      rw [predictablePart_add_one, Pi.add_apply, h1, h2, Finset.sum_range_succ]
  -- show A is contained in the complement of a full-measure set
  apply measure_mono_null (t := {ω | ¬ ((¬ Tendsto (fun n => Z n ω) atTop atTop) ∧
      ∀ n, predictablePart Y ℱ P n ω = ∑ i ∈ Finset.range n, G i ω)})
  · intro ω hω
    simp only [Set.mem_setOf_eq, not_and, not_not]
    intro hZ hsum
    obtain ⟨⟨L, hLb⟩, hev⟩ := hA ω hω
    apply hZ
    -- Z n = Y n - ∑ G, and -∑ G → +∞
    have hZeq : ∀ n, Z n ω = Y n ω - ∑ i ∈ Finset.range n, G i ω := by
      intro n
      have := congrFun (congrFun (martingalePart_add_predictablePart ℱ P Y) n) ω
      simp only [Pi.add_apply] at this
      rw [← hsum n]; linarith
    simp_rw [hZeq]
    -- -∑ G i ≥ c ∑ r i - const → ∞
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hrdiv : Tendsto (fun n => ∑ i ∈ Finset.range n, r i) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg hr0).mp hr
    have hlow : ∀ n, N ≤ n → c * (∑ i ∈ Finset.range n, r i) - c * (∑ i ∈ Finset.range N, r i)
        + (-(∑ i ∈ Finset.range N, G i ω)) ≤ -(∑ i ∈ Finset.range n, G i ω) := by
      intro n hn
      have hsplit : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range n, f i =
          ∑ i ∈ Finset.range N, f i + ∑ i ∈ Finset.Ico N n, f i := by
        intro f; rw [Finset.sum_range_add_sum_Ico _ hn]
      rw [hsplit r, hsplit (fun i => G i ω)]
      have : ∑ i ∈ Finset.Ico N n, G i ω ≤ ∑ i ∈ Finset.Ico N n, -c * r i :=
        Finset.sum_le_sum fun i hi => hN i (Finset.mem_Ico.mp hi).1
      rw [← Finset.mul_sum] at this
      linarith
    have hnegG : Tendsto (fun n => -(∑ i ∈ Finset.range n, G i ω)) atTop atTop := by
      apply tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨N, hlow⟩)
      apply tendsto_atTop_add_const_right
      apply tendsto_atTop_add_const_right
      exact Tendsto.const_mul_atTop hc hrdiv
    have := tendsto_atTop_add_left_of_le' atTop L hLb hnegG
    simpa [sub_eq_add_neg] using this
  · rw [← ae_iff]
    filter_upwards [hnot, hpp] with ω h1 h2
    exact ⟨h1, h2⟩

end ILVDE

namespace ILVDE

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {Θ : Type*} [mΘ : MeasurableSpace Θ]
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The natural filtration of the voter sequence. -/
def natF (V : ℕ → Ω → Θ) (hV : ∀ n, Measurable (V n)) : Filtration ℕ m0 where
  seq n := ⨆ i ≤ n, MeasurableSpace.comap (V i) mΘ
  mono' := fun i j hij => biSup_mono fun k hk => le_trans hk hij
  le' := fun n => iSup₂_le fun i _ => (hV i).comap_le

lemma indep_next (V : ℕ → Ω → Θ) (hV : ∀ n, Measurable (V n)) (hind : iIndepFun V P) (n : ℕ) :
    Indep (MeasurableSpace.comap (V (n+1)) mΘ) (natF V hV n) P := by
  have := indep_iSup_of_disjoint (fun k => (hV k).comap_le) hind
    (S := ({n+1} : Set ℕ)) (T := {k | k ≤ n}) (by
      rw [Set.disjoint_singleton_left]; simp)
  simpa [natF, iSup_singleton] using this

lemma measurable_next (V : ℕ → Ω → Θ) (hV : ∀ n, Measurable (V n)) (n : ℕ) :
    Measurable[natF V hV (n+1)] (V (n+1)) := by
  intro s hs
  apply le_iSup₂ (f := fun i (_ : i ≤ n+1) => MeasurableSpace.comap (V i) mΘ) (n+1) le_rfl
  exact ⟨s, hs, rfl⟩

end ILVDE

namespace ILVDE

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {Θ : Type*} [mΘ : MeasurableSpace Θ]
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma not_summable_step (r0 : ℝ) (hr0 : 0 < r0) : ¬ Summable (fun n : ℕ => r0 / (n + 1)) := by
  intro h
  have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
    have := (summable_mul_left_iff (a := r0⁻¹) (inv_ne_zero hr0.ne')).mpr h
    refine this.congr fun n => ?_
    push_cast; field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h2)

/-- normalised gradient -/
noncomputable def nrm (v : E) : E := (‖v‖⁻¹) • v

lemma norm_nrm_le (v : E) : ‖nrm v‖ ≤ 1 := by
  unfold nrm
  rcases eq_or_ne v 0 with h | h
  · simp [h]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma measurable_nrm : Measurable (nrm : E → E) := by
  unfold nrm; exact (measurable_norm.inv).smul measurable_id

/-- **Model A limits are directional equilibria** (fixed-limit form). If almost every voter's
utility is strictly differentiable at `xs` with non-zero gradient, and the mean normalised
gradient `G(xs) = E[∇f_v(xs)/‖∇f_v(xs)‖]` is non-zero, then the Model A process with Euclidean
balls of radius `r0/t` converges to `xs` with probability zero. Near `xs` the step is the exact
favourite point in the ball (any tie-breaking); elsewhere only `‖x_{t+1} - x_t‖ ≤ r_t` is used
(true after Euclidean projection onto a convex set containing the iterates). -/
theorem modelA_DE_local (ν : Measure Θ) [IsProbabilityMeasure ν]
    (f : Θ → E → ℝ) (g : Θ → E) (xs : E)
    (hfc : ∀ θ, Continuous (f θ)) (hfm : ∀ x, Measurable fun θ => f θ x) (hg : Measurable g)
    (hstrict : ∀ᵐ θ ∂ν, HasStrictFDerivAt (f θ) (innerSL ℝ (g θ)) xs)
    (hg0 : ∀ᵐ θ ∂ν, g θ ≠ 0)
    (hG : ∫ θ, nrm (g θ) ∂ν ≠ 0)
    (V : ℕ → Ω → Θ) (hVm : ∀ n, Measurable (V n)) (hind : iIndepFun V P)
    (hlaw : ∀ n, P.map (V n) = ν)
    (x : ℕ → Ω → E) (x0 : E) (r0 : ℝ) (hr0 : 0 < r0) (hx0 : ∀ ω, x 0 ω = x0)
    (ρ0 : ℝ) (hρ0 : 0 < ρ0)
    (hinc : ∀ (n : ℕ) ω, ‖x (n+1) ω - x n ω‖ ≤ r0 / ((n:ℝ) + 1))
    (M : ℕ) (hA : ∀ (n : ℕ) ω, M ≤ n → ‖x n ω - xs‖ < ρ0 → ∃ z : E, ‖z‖ ≤ 1 ∧
      x (n+1) ω = x n ω + (r0 / ((n:ℝ) + 1)) • z ∧
      ∀ y : E, ‖y‖ ≤ 1 → f (V (n+1) ω) (x n ω + (r0 / ((n:ℝ) + 1)) • y) ≤
        f (V (n+1) ω) (x n ω + (r0 / ((n:ℝ) + 1)) • z))
    (hadapt : ∀ n, Measurable[natF V hVm n] (x n)) :
    ∃ η > 0, P {ω | ∀ᶠ n in atTop, x n ω ∈ Metric.ball xs η} = 0 := by
  classical
  set ℱ := natF V hVm with hℱ
  set Gs := ∫ θ, nrm (g θ) ∂ν with hGs
  set c0 := ‖Gs‖ with hc0
  have hc0p : 0 < c0 := norm_pos_iff.mpr hG
  set e : E := (‖Gs‖⁻¹) • Gs with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0p.ne']
  have heG : ⟪e, Gs⟫ = c0 := by
    rw [he, inner_smul_left, real_inner_self_eq_norm_sq]; simp only [conj_trivial]; rw [hc0]; field_simp
  set τ := c0 / 16 with hτ
  obtain ⟨γ, hγ, hγν⟩ := exists_gamma ν g hg hg0 τ (by positivity)
  set s := c0 / 8 with hs
  set ε := γ * s ^ 2 / 4 with hε
  have hεp : 0 < ε := by positivity
  obtain ⟨δ, hδ, hδν⟩ := exists_delta ν f g xs hfc hfm hg hstrict ε hεp τ (by positivity)
  set good : Set Θ := Aset f g xs ε δ ∩ {θ | γ ≤ ‖g θ‖} with hgood
  have hgoodm : MeasurableSet good :=
    (measurableSet_Aset f g xs ε δ hfc hfm hg).inter (measurableSet_le measurable_const hg.norm)
  set φ : Θ → ℝ := fun θ => if θ ∈ good then s else 2 with hφ
  have hφm : Measurable φ := Measurable.ite hgoodm measurable_const measurable_const
  have hc01 : c0 ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun θ => nrm (g θ)) (C := 1)
      (Eventually.of_forall fun θ => norm_nrm_le _)
    simpa using this
  have hs2 : s ≤ 2 := by rw [hs]; linarith
  have hφb : ∀ θ, |φ θ| ≤ 2 := by
    intro θ; simp only [hφ]; split_ifs
    · rw [abs_of_pos (by positivity)]; exact hs2
    · norm_num
  have hφi : Integrable φ ν := Integrable.of_bound hφm.aestronglyMeasurable 2
    (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hφb θ)
  -- mean of φ
  have hφint : ∫ θ, φ θ ∂ν ≤ 3 * c0 / 8 := by
    have e1 : φ = fun θ => s + goodᶜ.indicator (fun _ => 2 - s) θ := by
      funext θ; simp only [hφ, indicator, mem_compl_iff]; split_ifs <;> ring
    rw [e1, integral_add (integrable_const _) ((integrable_const _).indicator hgoodm.compl),
      integral_const, integral_indicator_const _ hgoodm.compl]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have hbad : ν.real goodᶜ ≤ 2 * τ := by
      have hsub : goodᶜ ⊆ (Aset f g xs ε δ)ᶜ ∪ {θ | ‖g θ‖ < γ} := by
        intro θ hθ
        simp only [hgood, mem_compl_iff, mem_inter_iff, mem_setOf_eq, not_and_or, not_le] at hθ
        rcases hθ with h | h
        · left; exact h
        · right; exact h
      calc ν.real goodᶜ ≤ ν.real ((Aset f g xs ε δ)ᶜ ∪ {θ | ‖g θ‖ < γ}) :=
            measureReal_mono hsub
        _ ≤ ν.real (Aset f g xs ε δ)ᶜ + ν.real {θ | ‖g θ‖ < γ} := measureReal_union_le _ _
        _ ≤ 2 * τ := by linarith
    have : (2 - s) * ν.real goodᶜ ≤ 2 * (2 * τ) := by
      have h0 : 0 ≤ ν.real goodᶜ := measureReal_nonneg
      nlinarith
    rw [hs, hτ] at *; nlinarith
  -- radii
  set η := min (δ / 2) ρ0 with hη
  have hηp : 0 < η := lt_min (by positivity) hρ0
  obtain ⟨N0, hN⟩ := exists_nat_gt (2 * r0 / δ)
  set N := max N0 M with hNdef
  set r : ℕ → ℝ := fun n => r0 / ((n:ℝ) + 1) with hr
  have hr_pos : ∀ n, 0 < r n := fun n => by simp only [hr]; positivity
  have hr_le : ∀ n, r n ≤ r0 := fun n => by
    simp only [hr]; rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hr_small : ∀ n, N ≤ n → r n < δ / 2 := fun n hn => by
    simp only [hr]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hN
    have : (N0:ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
    nlinarith
  have hxm : ∀ n, Measurable (x n) := fun n => (hadapt n).mono (ℱ.le n) le_rfl
  -- the normalised step
  set ζ : ℕ → Ω → E := fun n ω => (r n)⁻¹ • (x (n+1) ω - x n ω) with hζ
  have hζm : ∀ n, Measurable (ζ n) := fun n => ((hxm (n+1)).sub (hxm n)).const_smul _
  have hζb : ∀ n ω, ‖ζ n ω‖ ≤ 1 := by
    intro n ω
    simp only [hζ, norm_smul, norm_inv, Real.norm_of_nonneg (hr_pos n).le]
    rw [inv_mul_le_iff₀ (hr_pos n), mul_one]; exact hinc n ω
  have hxstep : ∀ n ω, x (n+1) ω = x n ω + r n • ζ n ω := by
    intro n ω; simp only [hζ, smul_smul]
    rw [mul_inv_cancel₀ (hr_pos n).ne', one_smul]; abel
  -- the process Y
  set Y : ℕ → Ω → ℝ := fun n ω => -⟪e, x n ω⟫ with hY
  have hYad : StronglyAdapted ℱ Y := fun n =>
    ((continuous_const.inner continuous_id).measurable.comp (hadapt n)).neg.stronglyMeasurable
  have hxb : ∀ n ω, ‖x n ω‖ ≤ ‖x0‖ + r0 * n := by
    intro n ω
    induction n with
    | zero => simp [hx0 ω]
    | succ k ih =>
      have h1 : ‖x (k+1) ω‖ ≤ ‖x k ω‖ + ‖x (k+1) ω - x k ω‖ := by
        have := norm_add_le (x k ω) (x (k+1) ω - x k ω)
        rwa [add_sub_cancel] at this
      have h2 := hinc k ω
      have h3 := hr_le k
      push_cast
      simp only [hr] at h3
      linarith
  have hYint : ∀ n, Integrable (Y n) P := fun n => by
    refine Integrable.of_bound ((hYad n).mono (ℱ.le n)).aestronglyMeasurable
      (‖x0‖ + r0 * n) (Eventually.of_forall fun ω => ?_)
    simp only [hY, Real.norm_eq_abs, abs_neg]
    calc |⟪e, x n ω⟫| ≤ ‖e‖ * ‖x n ω‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x0‖ + r0 * n := by rw [hen, one_mul]; exact hxb n ω
  have hinc' : ∀ n ω, Y (n+1) ω - Y n ω = -r n * ⟪e, ζ n ω⟫ := by
    intro n ω; simp only [hY]; rw [hxstep n ω, inner_add_right, inner_smul_right]; ring
  have hR : ∀ n ω, |Y (n+1) ω - Y n ω| ≤ (Real.toNNReal r0 : ℝ) := by
    intro n ω
    rw [hinc', Real.coe_toNNReal _ hr0.le, abs_mul, abs_neg, abs_of_pos (hr_pos n)]
    have : |⟪e, ζ n ω⟫| ≤ 1 := by
      calc |⟪e, ζ n ω⟫| ≤ ‖e‖ * ‖ζ n ω‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 := by rw [hen, one_mul]; exact hζb n ω
    nlinarith [hr_le n, hr_pos n, abs_nonneg ⟪e, ζ n ω⟫]
  -- decomposition
  set U : ℕ → Ω → ℝ := fun n ω => ⟪e, nrm (g (V (n+1) ω))⟫ with hU
  set W : ℕ → Ω → ℝ := fun n ω => ⟪e, ζ n ω - nrm (g (V (n+1) ω))⟫ with hW
  have hUm : ∀ n, Measurable (U n) := fun n =>
    (continuous_const.inner continuous_id).measurable.comp
      (measurable_nrm.comp (hg.comp (hVm (n+1))))
  have hWm : ∀ n, Measurable (W n) := fun n =>
    (continuous_const.inner continuous_id).measurable.comp
      ((hζm n).sub (measurable_nrm.comp (hg.comp (hVm (n+1)))))
  have hUb : ∀ n ω, |U n ω| ≤ 1 := fun n ω => by
    calc |U n ω| ≤ ‖e‖ * ‖nrm (g (V (n+1) ω))‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 := by rw [hen, one_mul]; exact norm_nrm_le _
  have hWb : ∀ n ω, |W n ω| ≤ ‖ζ n ω - nrm (g (V (n+1) ω))‖ := fun n ω => by
    calc |W n ω| ≤ ‖e‖ * ‖ζ n ω - nrm (g (V (n+1) ω))‖ := abs_real_inner_le_norm _ _
      _ = _ := by rw [hen, one_mul]
  have hUi : ∀ n, Integrable (U n) P := fun n => Integrable.of_bound (hUm n).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hUb n ω)
  have hWi : ∀ n, Integrable (W n) P := fun n => Integrable.of_bound (hWm n).aestronglyMeasurable 2
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      refine le_trans (hWb n ω) (le_trans (norm_sub_le _ _) ?_)
      linarith [hζb n ω, norm_nrm_le (g (V (n+1) ω))])
  have hdec : ∀ n, Y (n+1) - Y n = (-r n) • U n + (-r n) • W n := by
    intro n; funext ω
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hinc', hU, hW,
      inner_sub_right]
    ring
  -- conditional mean of U
  have hUc : ∀ n, P[U n | ℱ n] =ᵐ[P] fun _ => c0 := by
    intro n
    have hsm : StronglyMeasurable[MeasurableSpace.comap (V (n+1)) mΘ] (U n) := by
      apply Measurable.stronglyMeasurable
      exact ((continuous_const.inner continuous_id).measurable.comp
        (measurable_nrm.comp hg)).comp (comap_measurable (V (n+1)))
    refine (condExp_indep_eq (hVm (n+1)).comap_le (ℱ.le n) hsm (indep_next V hVm hind n)).trans ?_
    refine Eventually.of_forall fun _ => ?_
    simp only
    have hmap : ∫ ω, U n ω ∂P = ∫ θ, ⟪e, nrm (g θ)⟫ ∂ν := by
      rw [← hlaw (n+1), integral_map (hVm (n+1)).aemeasurable]
      exact ((continuous_const.inner continuous_id).measurable.comp
        (measurable_nrm.comp hg)).aestronglyMeasurable
    rw [hmap]
    have := integral_inner (𝕜 := ℝ) (μ := ν) (f := fun θ => nrm (g θ))
      (Integrable.of_bound (measurable_nrm.comp hg).aestronglyMeasurable 1
      (Eventually.of_forall fun θ => norm_nrm_le _)) e
    rw [this, ← hGs, heG]
  -- pointwise error bound near xs
  set B : ℕ → Set Ω := fun n => {ω | ‖x n ω - xs‖ < η} with hB
  have hBm : ∀ n, MeasurableSet[ℱ n] (B n) := fun n => by
    have hm : Measurable[ℱ n] (fun ω => ‖x n ω - xs‖) :=
      (continuous_norm.comp (continuous_sub_right xs)).measurable.comp (hadapt n)
    exact hm measurableSet_Iio
  have hpt : ∀ n, N ≤ n → ∀ ω ∈ B n, ‖ζ n ω - nrm (g (V (n+1) ω))‖ ≤ φ (V (n+1) ω) := by
    intro n hn ω hω
    have hω' : ‖x n ω - xs‖ < ρ0 := lt_of_lt_of_le hω (min_le_right _ _)
    obtain ⟨z, hz1, hz2, hz3⟩ := hA n ω (le_trans (le_max_right _ _) hn) hω'
    have hζz : ζ n ω = z := by
      simp only [hζ]; rw [hz2, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ (hr_pos n).ne', one_smul]
    rw [hζz]
    simp only [hφ]
    split_ifs with hgd
    · obtain ⟨hAs, hγθ⟩ := hgd
      have hgθ : γ ≤ ‖g (V (n+1) ω)‖ := hγθ
      have hgne : g (V (n+1) ω) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hγ hgθ)
      have hxr : ‖x n ω - xs‖ + r0 / ((n:ℝ) + 1) < δ := by
        have h1 : ‖x n ω - xs‖ < δ / 2 := lt_of_lt_of_le hω (min_le_left _ _)
        have h2 := hr_small n hn
        simp only [hr] at h2
        linarith
      have key := dir_close (f (V (n+1) ω)) (g (V (n+1) ω)) xs (x n ω) z (r0 / ((n:ℝ) + 1)) δ ε
        hgne (hr_pos n) hxr hAs hz1 (hz3 _ (norm_nrm_le _))
      have hgpos : 0 < ‖g (V (n+1) ω)‖ := lt_of_lt_of_le hγ hgθ
      have h4 : 4 * ε / ‖g (V (n+1) ω)‖ ≤ s ^ 2 := by
        rw [div_le_iff₀ hgpos, hε]
        have : 0 ≤ s ^ 2 := sq_nonneg _
        nlinarith
      have h5 : ‖z - nrm (g (V (n+1) ω))‖ ^ 2 ≤ s ^ 2 := le_trans key h4
      have hs0 : 0 ≤ s := by positivity
      nlinarith [norm_nonneg (z - nrm (g (V (n+1) ω)))]
    · calc ‖z - nrm (g (V (n+1) ω))‖ ≤ ‖z‖ + ‖nrm (g (V (n+1) ω))‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith [norm_nrm_le (g (V (n+1) ω))]
  -- conditional mean of the error term
  have hWc : ∀ n, N ≤ n → ∀ᵐ ω ∂P, ω ∈ B n → -(3 * c0 / 8) ≤ P[W n | ℱ n] ω := by
    intro n hn
    set Φ : Ω → ℝ := (B n).indicator (fun ω => φ (V (n+1) ω)) +
      (B n)ᶜ.indicator (fun _ => (2:ℝ)) with hΦ
    have hφV : Integrable (fun ω => φ (V (n+1) ω)) P :=
      Integrable.of_bound (hφm.comp (hVm (n+1))).aestronglyMeasurable 2
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hφb _)
    have hBm0 : MeasurableSet (B n) := ℱ.le n _ (hBm n)
    have hi1 : Integrable ((B n).indicator (fun ω => φ (V (n+1) ω))) P := hφV.indicator hBm0
    have hi2 : Integrable ((B n)ᶜ.indicator (fun _ => (2:ℝ))) P :=
      (integrable_const _).indicator hBm0.compl
    have hΦi : Integrable Φ P := hi1.add hi2
    have hle : (fun ω => -Φ ω) ≤ᵐ[P] W n := Eventually.of_forall fun ω => by
      have hw := hWb n ω
      simp only [hΦ, Pi.add_apply]
      by_cases hω : ω ∈ B n
      · rw [indicator_of_mem hω, indicator_of_notMem (by simpa using hω)]
        have := hpt n hn ω hω
        have := neg_abs_le (W n ω)
        linarith
      · rw [indicator_of_notMem hω, indicator_of_mem (by simpa using hω)]
        have h2 : ‖ζ n ω - nrm (g (V (n+1) ω))‖ ≤ 2 := le_trans (norm_sub_le _ _)
          (by linarith [hζb n ω, norm_nrm_le (g (V (n+1) ω))])
        have := neg_abs_le (W n ω)
        linarith
    have h1 := condExp_mono (m := ℱ n) hΦi.neg (hWi n) hle
    have h2 : P[(fun ω => -Φ ω) | ℱ n] =ᵐ[P] -P[Φ | ℱ n] := condExp_neg (m := ℱ n) Φ
    have h3 : P[Φ | ℱ n] =ᵐ[P] P[(B n).indicator (fun ω => φ (V (n+1) ω)) | ℱ n] +
        P[(B n)ᶜ.indicator (fun _ => (2:ℝ)) | ℱ n] := condExp_add hi1 hi2 _
    have h4 : P[(B n).indicator (fun ω => φ (V (n+1) ω)) | ℱ n] =ᵐ[P]
        (B n).indicator (P[(fun ω => φ (V (n+1) ω)) | ℱ n]) := condExp_indicator hφV (hBm n)
    have h5 : P[(fun ω => φ (V (n+1) ω)) | ℱ n] =ᵐ[P] fun _ => ∫ θ, φ θ ∂ν := by
      have hsm : StronglyMeasurable[MeasurableSpace.comap (V (n+1)) mΘ]
          (fun ω => φ (V (n+1) ω)) :=
        (hφm.comp (comap_measurable (V (n+1)))).stronglyMeasurable
      refine (condExp_indep_eq (hVm (n+1)).comap_le (ℱ.le n) hsm
        (indep_next V hVm hind n)).trans (Eventually.of_forall fun _ => ?_)
      simp only
      rw [← hlaw (n+1), integral_map (hVm (n+1)).aemeasurable hφm.aestronglyMeasurable]
    have h6 : P[(B n)ᶜ.indicator (fun _ => (2:ℝ)) | ℱ n] = (B n)ᶜ.indicator (fun _ => (2:ℝ)) := by
      apply condExp_of_stronglyMeasurable (ℱ.le n) _ hi2
      exact (stronglyMeasurable_const.indicator (hBm n).compl)
    filter_upwards [h1, h2, h3, h4, h5] with ω e1 e2 e3 e4 e5 hω
    have : P[Φ | ℱ n] ω ≤ 3 * c0 / 8 := by
      rw [e3, Pi.add_apply, e4, h6, indicator_of_mem hω,
        indicator_of_notMem (by simpa using hω), e5]
      linarith
    have e2' : P[(fun ω => -Φ ω) | ℱ n] ω = -P[Φ | ℱ n] ω := by rw [e2]; rfl
    have e1' : P[(fun ω => -Φ ω) | ℱ n] ω ≤ P[W n | ℱ n] ω := e1
    linarith
  -- the drift of Y
  set Gd : ℕ → Ω → ℝ := fun n => P[Y (n+1) - Y n | ℱ n] with hGd
  have hdrift : ∀ n, N ≤ n → ∀ᵐ ω ∂P, ω ∈ B n → Gd n ω ≤ -(5 * c0 / 8) * r n := by
    intro n hn
    have hsplit : P[Y (n+1) - Y n | ℱ n] =ᵐ[P]
        (-r n) • P[U n | ℱ n] + (-r n) • P[W n | ℱ n] := by
      rw [hdec n]
      refine (condExp_add ((hUi n).smul _) ((hWi n).smul _) _).trans ?_
      exact (condExp_smul _ _ _).add (condExp_smul _ _ _)
    filter_upwards [hsplit, hUc n, hWc n hn] with ω e1 e2 e3 hω
    simp only [hGd]
    rw [e1, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, e2]
    have := e3 hω
    have hrp := hr_pos n
    nlinarith
  have hdriftall : ∀ᵐ ω ∂P, ∀ n, N ≤ n → ω ∈ B n → Gd n ω ≤ -(5 * c0 / 8) * r n := by
    rw [ae_all_iff]; intro n
    by_cases hn : N ≤ n
    · filter_upwards [hdrift n hn] with ω h _ ; exact h
    · exact Eventually.of_forall fun ω h => absurd h hn
  refine ⟨η, hηp, ?_⟩
  set A : Set Ω := {ω | ∀ᶠ n in atTop, x n ω ∈ Metric.ball xs η} ∩
    {ω | ∀ n, N ≤ n → ω ∈ B n → Gd n ω ≤ -(5 * c0 / 8) * r n} with hAdef
  have hAnull : P A = 0 := by
    apply drift_event_null_bdd ℱ Y hYad hYint (Real.toNNReal r0) hR Gd (fun n => EventuallyEq.rfl)
      r (not_summable_step r0 hr0) (fun n => (hr_pos n).le) (5 * c0 / 8) (by positivity) A
    intro ω ⟨hT, hD⟩
    refine ⟨⟨-(‖xs‖ + η), ?_⟩, ?_⟩
    · filter_upwards [hT] with n hn
      rw [Metric.mem_ball, dist_eq_norm] at hn
      simp only [hY]
      have h1 : ⟪e, x n ω⟫ ≤ ‖x n ω‖ := by
        have := real_inner_le_norm e (x n ω); rw [hen, one_mul] at this; exact this
      have h2 : ‖x n ω‖ ≤ ‖xs‖ + ‖x n ω - xs‖ := by
        have := norm_add_le xs (x n ω - xs); rwa [add_sub_cancel] at this
      linarith
    · filter_upwards [hT, eventually_ge_atTop N] with n h1 h2
      exact hD n h2 (by simpa [hB, Metric.mem_ball, dist_eq_norm] using h1)
  have hbad : P {ω | ∀ n, N ≤ n → ω ∈ B n → Gd n ω ≤ -(5 * c0 / 8) * r n}ᶜ = 0 :=
    ae_iff.mp hdriftall
  refine measure_mono_null (t := A ∪ {ω | ∀ n, N ≤ n → ω ∈ B n →
      Gd n ω ≤ -(5 * c0 / 8) * r n}ᶜ) ?_ (measure_union_null hAnull hbad)
  intro ω hω
  by_cases h : ω ∈ {ω | ∀ n, N ≤ n → ω ∈ B n → Gd n ω ≤ -(5 * c0 / 8) * r n}
  · left; exact ⟨hω, h⟩
  · right; exact h

/-- Local form for the projected Model A process: near a non-equilibrium point `xs` with a ball
around it inside `X`, there is a ball that the process stays in from some time on with
probability zero. -/
theorem modelA_DE_proj_local (ν : Measure Θ) [IsProbabilityMeasure ν]
    (f : Θ → E → ℝ) (g : Θ → E) (xs : E)
    (hfc : ∀ θ, Continuous (f θ)) (hfm : ∀ x, Measurable fun θ => f θ x) (hg : Measurable g)
    (hstrict : ∀ᵐ θ ∂ν, HasStrictFDerivAt (f θ) (innerSL ℝ (g θ)) xs)
    (hg0 : ∀ᵐ θ ∂ν, g θ ≠ 0)
    (hG : ∫ θ, nrm (g θ) ∂ν ≠ 0)
    (X : Set E) (projX : E → E) (hfix : ∀ y ∈ X, projX y = y)
    (hlip : ∀ a b, ‖projX a - projX b‖ ≤ ‖a - b‖)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball xs ρ ⊆ X)
    (V : ℕ → Ω → Θ) (hVm : ∀ n, Measurable (V n)) (hind : iIndepFun V P)
    (hlaw : ∀ n, P.map (V n) = ν)
    (x : ℕ → Ω → E) (z : ℕ → Ω → E) (x0 : E) (r0 : ℝ) (hr0 : 0 < r0) (hx0 : ∀ ω, x 0 ω = x0)
    (hxX : ∀ n ω, x n ω ∈ X)
    (hstep : ∀ (n : ℕ) ω, x (n+1) ω = projX (x n ω + (r0 / ((n:ℝ) + 1)) • z n ω))
    (hz : ∀ n ω, ‖z n ω‖ ≤ 1)
    (hfav : ∀ (n : ℕ) ω (y : E), ‖y‖ ≤ 1 → f (V (n+1) ω) (x n ω + (r0 / ((n:ℝ) + 1)) • y) ≤
        f (V (n+1) ω) (x n ω + (r0 / ((n:ℝ) + 1)) • z n ω))
    (hadapt : ∀ n, Measurable[natF V hVm n] (x n)) :
    ∃ η > 0, P {ω | ∀ᶠ n in atTop, x n ω ∈ Metric.ball xs η} = 0 := by
  have hrp : ∀ n : ℕ, 0 < r0 / ((n:ℝ) + 1) := fun n => by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * r0 / ρ)
  refine modelA_DE_local ν f g xs hfc hfm hg hstrict hg0 hG V hVm hind hlaw x x0 r0 hr0 hx0
    (ρ / 2) (by positivity) ?_ M ?_ hadapt
  · intro n ω
    rw [hstep, ← hfix (x n ω) (hxX n ω)]
    refine le_trans (hlip _ _) ?_
    rw [hfix (x n ω) (hxX n ω), add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hrp n).le]
    exact mul_le_of_le_one_right (hrp n).le (hz n ω)
  · intro n ω hn hx
    refine ⟨z n ω, hz n ω, ?_, hfav n ω⟩
    rw [hstep]
    apply hfix
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖x n ω + (r0 / ((n:ℝ) + 1)) • z n ω - xs‖ ≤
        ‖x n ω - xs‖ + r0 / ((n:ℝ) + 1) := by
      rw [show x n ω + (r0 / ((n:ℝ) + 1)) • z n ω - xs = (x n ω - xs) + (r0 / ((n:ℝ) + 1)) • z n ω
        by abel]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_smul, Real.norm_of_nonneg (hrp n).le]
      have := mul_le_of_le_one_right (hrp n).le (hz n ω)
      linarith
    have h2 : r0 / ((n:ℝ) + 1) < ρ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hρ] at hM
      have : (M:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    linarith

/-- **Fixed-limit form** (as in the paper's Theorem 3): the projected Model A process converges
to a given interior non-equilibrium point with probability zero. -/
theorem modelA_DE_proj (ν : Measure Θ) [IsProbabilityMeasure ν]
    (f : Θ → E → ℝ) (g : Θ → E) (xs : E)
    (hfc : ∀ θ, Continuous (f θ)) (hfm : ∀ x, Measurable fun θ => f θ x) (hg : Measurable g)
    (hstrict : ∀ᵐ θ ∂ν, HasStrictFDerivAt (f θ) (innerSL ℝ (g θ)) xs)
    (hg0 : ∀ᵐ θ ∂ν, g θ ≠ 0)
    (hG : ∫ θ, nrm (g θ) ∂ν ≠ 0)
    (X : Set E) (projX : E → E) (hfix : ∀ y ∈ X, projX y = y)
    (hlip : ∀ a b, ‖projX a - projX b‖ ≤ ‖a - b‖)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball xs ρ ⊆ X)
    (V : ℕ → Ω → Θ) (hVm : ∀ n, Measurable (V n)) (hind : iIndepFun V P)
    (hlaw : ∀ n, P.map (V n) = ν)
    (x : ℕ → Ω → E) (z : ℕ → Ω → E) (x0 : E) (r0 : ℝ) (hr0 : 0 < r0) (hx0 : ∀ ω, x 0 ω = x0)
    (hxX : ∀ n ω, x n ω ∈ X)
    (hstep : ∀ (n : ℕ) ω, x (n+1) ω = projX (x n ω + (r0 / ((n:ℝ) + 1)) • z n ω))
    (hz : ∀ n ω, ‖z n ω‖ ≤ 1)
    (hfav : ∀ (n : ℕ) ω (y : E), ‖y‖ ≤ 1 → f (V (n+1) ω) (x n ω + (r0 / ((n:ℝ) + 1)) • y) ≤
        f (V (n+1) ω) (x n ω + (r0 / ((n:ℝ) + 1)) • z n ω))
    (hadapt : ∀ n, Measurable[natF V hVm n] (x n)) :
    P {ω | Tendsto (fun n => x n ω) atTop (𝓝 xs)} = 0 := by
  obtain ⟨η, hη, h0⟩ := modelA_DE_proj_local ν f g xs hfc hfm hg hstrict hg0 hG X projX hfix hlip
    ρ hρ hball V hVm hind hlaw x z x0 r0 hr0 hx0 hxX hstep hz hfav hadapt
  exact measure_mono_null (fun ω hω => (show Tendsto (fun n => x n ω) atTop (𝓝 xs) from hω)
    (Metric.ball_mem_nhds xs hη)) h0

/-- **Model A limits are directional equilibria (random limit).** Let `U` be any set of points
`y` such that: `y` has a ball around it inside `X`; almost every voter's utility is strictly
differentiable at `y` with non-zero gradient `grad y θ`; and the mean normalised gradient
`G(y) = ∫ grad y θ / ‖grad y θ‖ dν` is non-zero (so `y` is not a directional equilibrium).
Then, almost surely, the projected Model A process does not converge to any point of `U`. -/
theorem modelA_DE_random (ν : Measure Θ) [IsProbabilityMeasure ν]
    (f : Θ → E → ℝ) (grad : E → Θ → E) (U : Set E)
    (hfc : ∀ θ, Continuous (f θ)) (hfm : ∀ x, Measurable fun θ => f θ x)
    (hg : ∀ y ∈ U, Measurable (grad y))
    (hstrict : ∀ y ∈ U, ∀ᵐ θ ∂ν, HasStrictFDerivAt (f θ) (innerSL ℝ (grad y θ)) y)
    (hg0 : ∀ y ∈ U, ∀ᵐ θ ∂ν, grad y θ ≠ 0)
    (hG : ∀ y ∈ U, ∫ θ, nrm (grad y θ) ∂ν ≠ 0)
    (X : Set E) (projX : E → E) (hfix : ∀ y ∈ X, projX y = y)
    (hlip : ∀ a b, ‖projX a - projX b‖ ≤ ‖a - b‖)
    (hint : ∀ y ∈ U, ∃ ρ > 0, Metric.ball y ρ ⊆ X)
    (V : ℕ → Ω → Θ) (hVm : ∀ n, Measurable (V n)) (hind : iIndepFun V P)
    (hlaw : ∀ n, P.map (V n) = ν)
    (x : ℕ → Ω → E) (z : ℕ → Ω → E) (x0 : E) (r0 : ℝ) (hr0 : 0 < r0) (hx0 : ∀ ω, x 0 ω = x0)
    (hxX : ∀ n ω, x n ω ∈ X)
    (hstep : ∀ (n : ℕ) ω, x (n+1) ω = projX (x n ω + (r0 / ((n:ℝ) + 1)) • z n ω))
    (hz : ∀ n ω, ‖z n ω‖ ≤ 1)
    (hfav : ∀ (n : ℕ) ω (y : E), ‖y‖ ≤ 1 → f (V (n+1) ω) (x n ω + (r0 / ((n:ℝ) + 1)) • y) ≤
        f (V (n+1) ω) (x n ω + (r0 / ((n:ℝ) + 1)) • z n ω))
    (hadapt : ∀ n, Measurable[natF V hVm n] (x n)) :
    P {ω | ∃ y ∈ U, Tendsto (fun n => x n ω) atTop (𝓝 y)} = 0 := by
  classical
  have hloc : ∀ y : U, ∃ η > 0, P {ω | ∀ᶠ n in atTop, x n ω ∈ Metric.ball (y : E) η} = 0 := by
    intro ⟨y, hy⟩
    obtain ⟨ρ, hρ, hb⟩ := hint y hy
    exact modelA_DE_proj_local ν f (grad y) y hfc hfm (hg y hy) (hstrict y hy) (hg0 y hy)
      (hG y hy) X projX hfix hlip ρ hρ hb V hVm hind hlaw x z x0 r0 hr0 hx0 hxX hstep hz hfav
      hadapt
  choose η hη hnull using hloc
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : U => Metric.ball (y : E) (η y)) (fun _ => Metric.isOpen_ball)
  have hsub : {ω | ∃ y ∈ U, Tendsto (fun n => x n ω) atTop (𝓝 y)} ⊆
      ⋃ i ∈ T, {ω | ∀ᶠ n in atTop, x n ω ∈ Metric.ball (i : E) (η i)} := by
    intro ω ⟨y, hy, hT⟩
    have hmem : y ∈ ⋃ i ∈ T, Metric.ball (i : E) (η i) := by
      rw [hTU]; exact mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hη _)⟩
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hmem
    exact mem_iUnion₂.mpr ⟨i, hi, hT (Metric.isOpen_ball.mem_nhds hyi)⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff hTc).mpr fun i _ => hnull i)

end ILVDE
#print axioms ILVDE.modelA_DE_local
#print axioms ILVDE.modelA_DE_proj_local
#print axioms ILVDE.modelA_DE_proj
#print axioms ILVDE.modelA_DE_random
