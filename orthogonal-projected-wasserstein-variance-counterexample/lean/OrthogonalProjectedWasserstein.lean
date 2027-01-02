import Mathlib

/-!
# Orthogonal directions can double the variance of projected Wasserstein estimation

Rowland, Hron, Tang, Choromanski, Sarlos, Weller (AISTATS 2019) conjecture that
orthogonal projection directions always reduce the variance of the Monte Carlo
estimator of the projected Wasserstein distance, as they prove for `M = 2`.
Here `M = 4`, `d = 2`, `p = 2`: the orthogonal estimator has exactly twice the variance
of the i.i.d. one, and that variance is positive.
-/

open MeasureTheory ProbabilityTheory Real Finset

noncomputable section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OPW

/-- The two point clouds (uniform weights `1/4`). -/
def X : Fin 4 → ℝ × ℝ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]
def Y : Fin 4 → ℝ × ℝ := ![(2, 1), (-1, 2), (-2, -1), (1, -2)]

def dot (v w : ℝ × ℝ) : ℝ := v.1 * w.1 + v.2 * w.2

/-- Squared Euclidean distance. -/
def d2 (a b : ℝ × ℝ) : ℝ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- Transport cost `(1/M) Σ ‖x_i - y_{σ i}‖²` of a matching. -/
def cost (σ : Equiv.Perm (Fin 4)) : ℝ := (1 / 4) * ∑ i, d2 (X i) (Y (σ i))

/-- The paper's induced couplings `Σ_v` (Definition 2). -/
def Induced (v : ℝ × ℝ) (σ : Equiv.Perm (Fin 4)) : Prop :=
  ∀ i j, (dot v (X i) < dot v (X j) ↔ dot v (Y (σ i)) < dot v (Y (σ j)))

open Classical in
/-- The inner-loop quantity `f(v)` of the projected Wasserstein estimator: the cost of the
induced coupling, chosen uniformly among the induced couplings in degenerate cases. -/
def f (v : ℝ × ℝ) : ℝ :=
  (∑ σ ∈ univ.filter (Induced v), cost σ) / (univ.filter (Induced v)).card

/-! ### Symmetries -/

def rot (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

/-- cyclic shift `i ↦ i - 1` -/
def s : Equiv.Perm (Fin 4) := ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩

lemma dot_rot_X (v : ℝ × ℝ) (i : Fin 4) : dot (rot v) (X i) = dot v (X (s i)) := by
  fin_cases i <;> simp [dot, rot, X, s]

lemma dot_rot_Y (v : ℝ × ℝ) (i : Fin 4) : dot (rot v) (Y i) = dot v (Y (s i)) := by
  fin_cases i <;> simp [dot, rot, Y, s] <;> ring

lemma d2_s (i j : Fin 4) : d2 (X (s i)) (Y (s j)) = d2 (X i) (Y j) := by
  fin_cases i <;> fin_cases j <;> simp [d2, X, Y, s] <;> norm_num

lemma induced_rot (v : ℝ × ℝ) (σ : Equiv.Perm (Fin 4)) :
    Induced (rot v) σ ↔ Induced v (s * σ * s⁻¹) := by
  simp only [Induced, dot_rot_X, dot_rot_Y]
  constructor
  · intro h i j
    have := h (s⁻¹ i) (s⁻¹ j)
    simpa [Equiv.Perm.mul_apply] using this
  · intro h i j
    have := h (s i) (s j)
    simpa [Equiv.Perm.mul_apply] using this

lemma cost_conj (σ : Equiv.Perm (Fin 4)) : cost (s * σ * s⁻¹) = cost σ := by
  unfold cost
  congr 1
  rw [← Equiv.sum_comp s]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : s⁻¹ (s i) = i := by simp
  simp only [Equiv.Perm.mul_apply, h]
  exact d2_s i (σ i)

theorem f_rot (v : ℝ × ℝ) : f (rot v) = f v := by
  classical
  unfold f
  let e : Equiv.Perm (Fin 4) ≃ Equiv.Perm (Fin 4) := (MulAut.conj s).toEquiv
  have he : ∀ σ, e σ = s * σ * s⁻¹ := fun σ => rfl
  have hmem : ∀ σ, σ ∈ univ.filter (Induced (rot v)) ↔ e σ ∈ univ.filter (Induced v) := by
    intro σ; simp [he, induced_rot]
  congr 1
  · exact Finset.sum_equiv e hmem (fun σ _ => by rw [he, cost_conj])
  · congr 1
    exact Finset.card_equiv e hmem

lemma induced_neg (v : ℝ × ℝ) (σ : Equiv.Perm (Fin 4)) :
    Induced (-v) σ ↔ Induced v σ := by
  have hd : ∀ w, dot (-v) w = - dot v w := fun w => by simp [dot]; ring
  simp only [Induced, hd, neg_lt_neg_iff]
  exact ⟨fun h i j => h j i, fun h i j => h j i⟩

theorem f_neg (v : ℝ × ℝ) : f (-v) = f v := by
  classical
  unfold f
  have : univ.filter (Induced (-v)) = univ.filter (Induced v) := by
    ext σ; simp [induced_neg]
  rw [this]

/-! ### Two witness regions -/

/-- `f = 6` when `a > 2b > 0`, i.e. near the direction `(10,1)`. -/
theorem f_eq_six (a b : ℝ) (hb : 0 < b) (hab : 2 * b < a) : f (a, b) = 6 := by
  classical
  let rX : Fin 4 → ℕ := ![3, 2, 0, 1]
  let rY : Fin 4 → ℕ := ![3, 1, 0, 2]
  have hX : ∀ i j, dot (a, b) (X i) < dot (a, b) (X j) ↔ rX i < rX j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dot, X, rX] <;>
      first | (constructor <;> intro h <;> linarith) | linarith | skip
  have hY : ∀ i j, dot (a, b) (Y i) < dot (a, b) (Y j) ↔ rY i < rY j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dot, Y, rY] <;>
      first | (constructor <;> intro h <;> linarith) | linarith | skip
  have hcomb : ∀ σ : Equiv.Perm (Fin 4),
      (∀ i j, (rX i < rX j ↔ rY (σ i) < rY (σ j))) ↔ σ = Equiv.swap 1 3 := by
    decide
  have hfil : univ.filter (Induced (a, b)) = {Equiv.swap 1 3} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Induced, hX, hY]
    exact hcomb σ
  unfold f
  rw [hfil]
  simp [cost, d2, X, Y, Fin.sum_univ_four, Equiv.swap_apply_def]
  norm_num

/-- `f = 2` when `b > 3a > 0`, i.e. near the direction `(1,10)`. -/
theorem f_eq_two (a b : ℝ) (ha : 0 < a) (hab : 3 * a < b) : f (a, b) = 2 := by
  classical
  let rX : Fin 4 → ℕ := ![2, 3, 1, 0]
  let rY : Fin 4 → ℕ := ![2, 3, 1, 0]
  have hX : ∀ i j, dot (a, b) (X i) < dot (a, b) (X j) ↔ rX i < rX j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dot, X, rX] <;>
      first | (constructor <;> intro h <;> linarith) | linarith | skip
  have hY : ∀ i j, dot (a, b) (Y i) < dot (a, b) (Y j) ↔ rY i < rY j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dot, Y, rY] <;>
      first | (constructor <;> intro h <;> linarith) | linarith | skip
  have hcomb : ∀ σ : Equiv.Perm (Fin 4),
      (∀ i j, (rX i < rX j ↔ rY (σ i) < rY (σ j))) ↔ σ = 1 := by
    decide
  have hfil : univ.filter (Induced (a, b)) = {1} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Induced, hX, hY]
    exact hcomb σ
  unfold f
  rw [hfil]
  simp [cost, d2, X, Y, Fin.sum_univ_four]
  norm_num


/-! ### Measurability and boundedness of `f` -/

def pat (v : ℝ × ℝ) : (Fin 4 → Fin 4 → Bool) × (Fin 4 → Fin 4 → Bool) :=
  (fun i j => decide (dot v (X i) < dot v (X j)), fun i j => decide (dot v (Y i) < dot v (Y j)))

open Classical in
def G (q : (Fin 4 → Fin 4 → Bool) × (Fin 4 → Fin 4 → Bool)) : ℝ :=
  (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin 4) => ∀ i j, q.1 i j = q.2 (σ i) (σ j)), cost σ) /
    (univ.filter (fun σ : Equiv.Perm (Fin 4) => ∀ i j, q.1 i j = q.2 (σ i) (σ j))).card

lemma f_eq_G (v : ℝ × ℝ) : f v = G (pat v) := by
  classical
  unfold f G
  have : univ.filter (Induced v) = univ.filter
      (fun σ : Equiv.Perm (Fin 4) => ∀ i j, (pat v).1 i j = (pat v).2 (σ i) (σ j)) := by
    ext σ; simp [Induced, pat]
  rw [this]

lemma measurable_dot (w : ℝ × ℝ) : Measurable fun v : ℝ × ℝ => dot v w := by
  unfold dot; fun_prop

lemma measurable_lt_bool (P Q : ℝ × ℝ) :
    Measurable fun v : ℝ × ℝ => decide (dot v P < dot v Q) := by
  apply measurable_to_bool
  have : (fun v : ℝ × ℝ => decide (dot v P < dot v Q)) ⁻¹' {true} = {v | dot v P < dot v Q} := by
    ext v; simp
  rw [this]
  exact measurableSet_lt (measurable_dot P) (measurable_dot Q)

lemma measurable_pat : Measurable pat := by
  unfold pat
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    exact measurable_lt_bool _ _
  · refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    exact measurable_lt_bool _ _

theorem measurable_f : Measurable f := by
  rw [show f = G ∘ pat from funext f_eq_G]
  exact (measurable_of_countable G).comp measurable_pat

lemma d2_le (i j : Fin 4) : d2 (X i) (Y j) ≤ 18 := by
  fin_cases i <;> fin_cases j <;> simp [d2, X, Y] <;> norm_num

lemma cost_nonneg (σ : Equiv.Perm (Fin 4)) : 0 ≤ cost σ := by
  unfold cost d2; positivity

lemma cost_le (σ : Equiv.Perm (Fin 4)) : cost σ ≤ 18 := by
  unfold cost
  have : ∑ i, d2 (X i) (Y (σ i)) ≤ ∑ _i : Fin 4, (18 : ℝ) :=
    Finset.sum_le_sum fun i _ => d2_le i (σ i)
  simp at this
  linarith

theorem f_bound (v : ℝ × ℝ) : |f v| ≤ 18 := by
  classical
  unfold f
  set S := univ.filter (Induced v)
  have h0 : 0 ≤ ∑ σ ∈ S, cost σ := Finset.sum_nonneg fun σ _ => cost_nonneg σ
  have h1 : ∑ σ ∈ S, cost σ ≤ S.card * 18 := by
    have := Finset.sum_le_card_nsmul S cost 18 (fun σ _ => cost_le σ)
    simpa [nsmul_eq_mul] using this
  rcases Nat.eq_zero_or_pos S.card with hc | hc
  · simp [hc]
  · have hc' : (0 : ℝ) < S.card := by exact_mod_cast hc
    rw [abs_of_nonneg (div_nonneg h0 hc'.le), div_le_iff₀ hc']
    linarith

/-! ### The two estimators -/

/-- `f` along the direction of angle `θ`. -/
def F (θ : ℝ) : ℝ := f (cos θ, sin θ)

theorem F_add_pi_div_two (θ : ℝ) : F (θ + π / 2) = F θ := by
  unfold F
  rw [cos_add_pi_div_two, sin_add_pi_div_two]
  exact f_rot (cos θ, sin θ)

theorem measurable_F : Measurable F := by
  unfold F
  exact measurable_f.comp (by fun_prop)

/-- The uniform law of the angle: `Unif(S¹)` is the image of this law under `θ ↦ (cos θ, sin θ)`. -/
def μ : Measure ℝ := volume[|Set.Ico (0 : ℝ) (2 * π)]

lemma vol_Ico_ne_zero : volume (Set.Ico (0 : ℝ) (2 * π)) ≠ 0 := by
  rw [Real.volume_Ico]; simp [pi_pos]

instance : IsProbabilityMeasure μ :=
  cond_isProbabilityMeasure_of_finite vol_Ico_ne_zero measure_Ico_lt_top.ne

/-- A fair sign. -/
def ν : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure ν := ⟨by
  simp only [ν, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- i.i.d. estimator with `N = 2` directions. -/
def iidEst (ω : ℝ × ℝ) : ℝ := (F ω.1 + F ω.2) / 2

/-- Second row of the random orthogonal matrix with first row `(cos θ, sin θ)`;
`(θ, ε) ∼ μ ⊗ ν` gives the Haar law on `O(2)`. -/
def row2 (θ : ℝ) (ε : Bool) : ℝ × ℝ := if ε then (-sin θ, cos θ) else (sin θ, -cos θ)

/-- Orthogonal estimator with `N = d = 2` directions. -/
def orthEst (ω : ℝ × Bool) : ℝ := (f (cos ω.1, sin ω.1) + f (row2 ω.1 ω.2)) / 2

lemma orthEst_eq (ω : ℝ × Bool) : orthEst ω = F ω.1 := by
  unfold orthEst F row2
  have h1 : f (-sin ω.1, cos ω.1) = f (cos ω.1, sin ω.1) := f_rot (cos ω.1, sin ω.1)
  have h2 : f (sin ω.1, -cos ω.1) = f (cos ω.1, sin ω.1) := by
    rw [← h1, ← f_neg (-sin ω.1, cos ω.1)]; simp
  cases ω.2 <;> simp [h1, h2]

lemma memLp_F : MemLp F 2 μ :=
  MemLp.of_bound measurable_F.aestronglyMeasurable 18
    (ae_of_all _ fun θ => by
      have := f_bound (cos θ, sin θ); simpa [Real.norm_eq_abs, F] using this)

theorem var_orth : Var[orthEst; μ.prod ν] = Var[F; μ] := by
  rw [show orthEst = fun ω => F ω.1 from funext orthEst_eq]
  exact measurePreserving_fst.variance_fun_comp measurable_F.aemeasurable

theorem var_iid : Var[iidEst; μ.prod μ] = Var[F; μ] / 2 := by
  have : iidEst = (1 / 2 : ℝ) • fun p : ℝ × ℝ => F p.1 + F p.2 := by
    funext ω; simp [iidEst]; ring
  rw [this, variance_smul, variance_add_prod memLp_F memLp_F]
  ring

/-! ### The variance is positive -/

lemma F_six {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 / 5) : F θ = 6 := by
  unfold F
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_gt_three])
  have hs' : sin θ < θ := sin_lt h0
  have hc : 1 - θ ^ 2 / 2 ≤ cos θ := one_sub_sq_div_two_le_cos
  exact f_eq_six _ _ hs (by nlinarith)

lemma F_two {θ : ℝ} (h0 : π / 2 - 3 / 10 < θ) (h1 : θ < π / 2) : F θ = 2 := by
  unfold F
  obtain ⟨φ, rfl⟩ : ∃ φ, θ = π / 2 - φ := ⟨π / 2 - θ, by ring⟩
  have hp0 : 0 < φ := by linarith
  have hp1 : φ < 3 / 10 := by linarith
  rw [cos_pi_div_two_sub, sin_pi_div_two_sub]
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hp0 (by linarith [pi_gt_three])
  have hs' : sin φ < φ := sin_lt hp0
  have hc : 1 - φ ^ 2 / 2 ≤ cos φ := one_sub_sq_div_two_le_cos
  exact f_eq_two _ _ hs (by nlinarith)

lemma μ_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) : 0 < μ (Set.Ioo a b) := by
  unfold μ
  rw [cond_apply measurableSet_Ico, Set.inter_eq_right.2
    (Set.Ioo_subset_Ico_self.trans (Set.Ico_subset_Ico ha hb))]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 measure_Ico_lt_top.ne) ?_
  rw [Real.volume_Ioo]; simpa using hab

theorem var_pos : 0 < Var[F; μ] := by
  rcases (variance_nonneg F μ).lt_or_eq with h | h
  · exact h
  exfalso
  have hae := ae_eq_integral_of_variance_eq_zero memLp_F h.symm
  set c := μ[F]
  have hnull : μ {θ | ¬ F θ = c} = 0 := ae_iff.1 hae
  have hA := μ_pos (a := 0) (b := 2 / 5) le_rfl (by norm_num) (by linarith [pi_gt_three])
  have hB := μ_pos (a := π / 2 - 3 / 10) (b := π / 2) (by linarith [pi_gt_three])
    (by norm_num) (by linarith [pi_gt_three])
  by_cases hc : c = 6
  · apply hB.ne'
    refine measure_mono_null (fun θ hθ => ?_) hnull
    show ¬ F θ = c
    rw [F_two hθ.1 hθ.2, hc]; norm_num
  · apply hA.ne'
    refine measure_mono_null (fun θ hθ => ?_) hnull
    show ¬ F θ = c
    rw [F_six hθ.1 hθ.2]; exact fun h => hc h.symm

/-- **Main theorem.** With the uniform angle law and Haar-random orthogonal frames, the
orthogonal estimator of the projected Wasserstein distance has exactly twice the variance
of the i.i.d. estimator, and that variance is positive. -/
theorem main : Var[orthEst; μ.prod ν] = 2 * Var[iidEst; μ.prod μ] ∧
    0 < Var[iidEst; μ.prod μ] ∧ Var[iidEst; μ.prod μ] < Var[orthEst; μ.prod ν] := by
  rw [var_orth, var_iid]
  have := var_pos
  refine ⟨by ring, by positivity, by linarith⟩

end OPW
