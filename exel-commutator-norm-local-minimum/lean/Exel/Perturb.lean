import Exel.Limit
open Matrix Complex Filter Topology
noncomputable section
namespace Exel

lemma qf_sub_le (A B : Matrix (Fin 4) (Fin 4) ℂ) (η : ℝ) (h : ∀ i j, ‖A i j - B i j‖ ≤ η)
    (z : Fin 4 → ℂ) : |qf A z - qf B z| ≤ 4 * η * nsq z := by
  have e : qf A z - qf B z = (∑ i, ∑ j, star (z i) * (A i j - B i j) * z j).re := by
    simp only [qf, ← Complex.sub_re, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e]
  calc |(∑ i, ∑ j, star (z i) * (A i j - B i j) * z j).re|
      ≤ ‖∑ i, ∑ j, star (z i) * (A i j - B i j) * z j‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖star (z i) * (A i j - B i j) * z j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ‖z i‖ * η * ‖z j‖ := by
        gcongr with i _ j _
        rw [norm_mul, norm_mul, norm_star]
        gcongr
        exact h i j
    _ = η * (∑ i, ‖z i‖) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ η * (4 * ∑ i, ‖z i‖ ^ 2) := by
        have hη : 0 ≤ η := le_trans (norm_nonneg _) (h 0 0)
        gcongr
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖z i‖)
        simpa using this
    _ = 4 * η * nsq z := by
        simp only [nsq, Complex.normSq_eq_norm_sq]; ring

lemma cont_mk {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun r => (⟨f r, g r⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

lemma cont_den1 : ∀ x : ℝ, (x^2 + 1) * (x^4 + 1) ≠ 0 := fun x => by positivity

lemma q_cont : Continuous q00 ∧ Continuous q01re ∧ Continuous q01im ∧ Continuous q03re ∧
    Continuous q03im ∧ Continuous q11 ∧ Continuous q13re ∧ Continuous q13im ∧ Continuous q22 ∧
    Continuous q33 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · first
    | (unfold q00; fun_prop (disch := (intro x; positivity)))
    | (unfold q01re; fun_prop (disch := (intro x; positivity)))
    | (unfold q01im; fun_prop (disch := (intro x; positivity)))
    | (unfold q03re; fun_prop (disch := (intro x; positivity)))
    | (unfold q03im; fun_prop (disch := (intro x; positivity)))
    | (unfold q11; fun_prop (disch := (intro x; positivity)))
    | (unfold q13re; fun_prop (disch := (intro x; positivity)))
    | (unfold q13im; fun_prop (disch := (intro x; positivity)))
    | (unfold q22; fun_prop (disch := (intro x; positivity)))
    | (unfold q33; fun_prop (disch := (intro x; positivity)))

attribute [local irreducible] q00 q01re q01im q03re q03im q11 q13re q13im q22 q33 in
lemma Qm_cont (i j : Fin 4) : Continuous (fun r => Qm r i j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := q_cont
  fin_cases i <;> fin_cases j <;> simp [Qm] <;>
    first
    | exact cont_mk h1 continuous_const
    | exact cont_mk h2 h3
    | exact cont_mk h2 h3.neg
    | exact cont_mk h4 h5
    | exact cont_mk h4 h5.neg
    | exact cont_mk h6 continuous_const
    | exact cont_mk h7 h8
    | exact cont_mk h7 h8.neg
    | exact cont_mk h9 continuous_const
    | exact cont_mk h10 continuous_const
    | exact continuous_const

lemma Q_lower : ∀ᶠ r in 𝓝 (0:ℝ), ∀ z, (1/20) * nsq z ≤ qf (Qm r) z := by
  have h : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i j, ‖Qm r i j - Qm 0 i j‖ < 1/80 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    have := (Qm_cont i j).tendsto 0
    have h' := this.eventually (Metric.ball_mem_nhds (Qm 0 i j) (by norm_num : (0:ℝ) < 1/80))
    filter_upwards [h'] with r hr
    simpa [dist_eq_norm] using hr
  filter_upwards [h] with r hr z
  have := qf_sub_le (Qm r) (Qm 0) (1/80) (fun i j => (hr i j).le) z
  have hP := P_bound z
  have := (abs_le.mp this).1
  linarith

lemma dd_star (r : ℝ) (i : Fin 4) : star (dd r i) = dd r i := by
  unfold dd; split_ifs <;> simp

lemma qf_X (r : ℝ) (w : Fin 4 → ℂ) : qf (X r) w = qf (Qm r) (fun i => dd r i * w i) := by
  have h : ∀ i j, star (w i) * X r i j * w j = star (dd r i * w i) * Qm r i j * (dd r j * w j) := by
    intro i j; rw [X_eq, star_mul, dd_star]; ring
  simp only [qf, h]

lemma nsq_dd (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (w : Fin 4 → ℂ) :
    r ^ 2 * nsq w ≤ nsq (fun i => dd r i * w i) := by
  unfold nsq; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.normSq_mul]
  have hw := Complex.normSq_nonneg (w i)
  unfold dd; split_ifs
  · have h1 : r ^ 2 ≤ 1 := by nlinarith
    simp; nlinarith [mul_le_mul_of_nonneg_right h1 hw]
  · simp [Complex.normSq_ofReal]; nlinarith

lemma X_lower : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w, r ^ 2 / 20 * nsq w ≤ qf (X r) w := by
  have h1 := nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) Q_lower
  have h2 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [h1, h2, self_mem_nhdsWithin] with r hQ hr1 hr0 w
  rw [qf_X]
  have := nsq_dd r (le_of_lt hr0) hr1.le w
  have := hQ (fun i => dd r i * w i)
  nlinarith
end Exel
end
