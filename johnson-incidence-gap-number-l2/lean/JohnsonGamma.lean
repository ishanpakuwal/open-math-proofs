import Mathlib
namespace Kern
open MeasureTheory Set Real

noncomputable def kern (p c s : ℝ) : ℝ := (1 - Real.cos (s * c)) * s ^ (-1 - p)

theorem one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]

theorem kern_nonneg (p c : ℝ) {s : ℝ} (hs : 0 < s) : 0 ≤ kern p c s :=
  mul_nonneg (one_sub_cos_nonneg _) (rpow_nonneg hs.le _)

theorem kern_cont (p c : ℝ) : ContinuousOn (kern p c) (Ioi 0) := by
  unfold kern
  apply ContinuousOn.mul
  · exact (continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const))).continuousOn
  · exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))

theorem integrable_kern {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (c : ℝ) :
    IntegrableOn (kern p c) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  apply IntegrableOn.union
  · -- near zero: kern ≤ c^2/2 * s^(1-p)
    have hg : IntegrableOn (fun s : ℝ => c ^ 2 / 2 * s ^ (1 - p)) (Ioc 0 1) := by
      apply Integrable.const_mul
      have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := 1 - p) one_pos).2 (by linarith)
      exact (integrableOn_Ioc_iff_integrableOn_Ioo (f := fun x : ℝ => x ^ (1 - p)) (μ := volume)
        (a := 0) (b := 1) eNorm_ne_top).2 h
    refine hg.mono' ((kern_cont p c).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have hs0 : 0 < s := hs.1
    rw [Real.norm_eq_abs, abs_of_nonneg (kern_nonneg p c hs0)]
    unfold kern
    have h1 : 1 - Real.cos (s * c) ≤ (s * c) ^ 2 / 2 := by linarith [@Real.one_sub_sq_div_two_le_cos (s * c)]
    have h2 : s ^ (2 : ℝ) * s ^ (-1 - p) = s ^ (1 - p) := by
      rw [← rpow_add hs0]; ring_nf
    have h3 : (s * c) ^ 2 / 2 * s ^ (-1 - p) = c ^ 2 / 2 * s ^ (1 - p) := by
      rw [← h2, show (s : ℝ) ^ (2 : ℝ) = s ^ (2 : ℕ) by norm_cast]; ring
    calc (1 - Real.cos (s * c)) * s ^ (-1 - p) ≤ (s * c) ^ 2 / 2 * s ^ (-1 - p) :=
          mul_le_mul_of_nonneg_right h1 (rpow_nonneg hs0.le _)
      _ = c ^ 2 / 2 * s ^ (1 - p) := h3
  · have hg : IntegrableOn (fun s : ℝ => 2 * s ^ (-1 - p)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 2
    refine hg.mono' ((kern_cont p c).mono (Ioi_subset_Ioi zero_le_one) |>.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have hs0 : 0 < s := lt_trans one_pos hs
    rw [Real.norm_eq_abs, abs_of_nonneg (kern_nonneg p c hs0)]
    unfold kern
    exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (s * c)]) (rpow_nonneg hs0.le _)

noncomputable def K (p c : ℝ) : ℝ := ∫ s in Ioi 0, kern p c s

theorem K_scale {p : ℝ} (hp0 : 0 < p) (c : ℝ) : K p c = |c| ^ p * K p 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [K, kern, zero_rpow hp0.ne']
  set b := |c| with hbdef
  have hb : 0 < b := abs_pos.2 hc
  have hpt : ∀ s ∈ Ioi (0 : ℝ), kern p c s = b ^ (1 + p) * kern p 1 (b * s) := by
    intro s hs
    have hs0 : 0 < s := hs
    unfold kern
    have hcos : Real.cos (s * c) = Real.cos (b * s * 1) := by
      rw [mul_one, mul_comm b s, hbdef]
      rcases le_or_gt 0 c with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.cos_neg]
    rw [hcos, mul_rpow hb.le hs0.le]
    have : b ^ (1 + p) * b ^ (-1 - p) = 1 := by
      rw [← rpow_add hb]; ring_nf; exact rpow_zero b
    calc (1 - Real.cos (b * s * 1)) * s ^ (-1 - p)
        = (b ^ (1 + p) * b ^ (-1 - p)) * ((1 - Real.cos (b * s * 1)) * s ^ (-1 - p)) := by
          rw [this, one_mul]
      _ = _ := by ring
  unfold K
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_comp_mul_left_Ioi (fun u => kern p 1 u) 0 hb, mul_zero, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [show b ^ p = b ^ (1 + p) * b ^ (-1 : ℝ) by rw [← rpow_add hb]; ring_nf, rpow_neg_one]

theorem K1_pos {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) : 0 < K p 1 := by
  unfold K
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => kern_nonneg p 1 hs))
    (integrable_kern hp0 hp2 1)]
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (kern p 1) ∩ Ioi 0 := by
    intro s hs
    refine ⟨?_, hs.1⟩
    rw [Function.mem_support]
    unfold kern
    have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hcos : Real.cos (s * 1) < 1 := by
      rw [mul_one, ← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith [hs.2]) hs.1
    exact ne_of_gt (mul_pos (by linarith) (rpow_pos_of_pos hs.1 _))
  calc (0 : ENNReal) < volume (Ioo (0 : ℝ) 1) := by simp
    _ ≤ _ := measure_mono hsub

theorem K_eq_int {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) {P : Type*} [Fintype P] (w : P → ℝ)
    (x : P → ℝ) :
    K p 1 * ∑ i, w i * |x i| ^ p = ∫ s in Ioi 0, ∑ i, w i * kern p (x i) s := by
  rw [integral_finsetSum _ (fun i _ => (integrable_kern hp0 hp2 (x i)).const_mul (w i)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, show (∫ s in Ioi 0, kern p (x i) s) = K p (x i) from rfl, K_scale hp0 (x i)]
  ring

theorem transfer {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) {P E : Type*} [Fintype P] [Fintype E]
    (wP : P → ℝ) (wE : E → ℝ) (x : P → ℝ) (y : E → ℝ) (C : ℝ)
    (h : ∀ s, 0 < s → ∑ i, wP i * (1 - Real.cos (s * x i))
      ≤ C * ∑ j, wE j * (1 - Real.cos (s * y j))) :
    ∑ i, wP i * |x i| ^ p ≤ C * ∑ j, wE j * |y j| ^ p := by
  have hK := K1_pos hp0 hp2
  have h1 := K_eq_int hp0 hp2 wP x
  have h2 := K_eq_int hp0 hp2 wE y
  have hmono : ∫ s in Ioi 0, ∑ i, wP i * kern p (x i) s
      ≤ ∫ s in Ioi 0, C * ∑ j, wE j * kern p (y j) s := by
    apply setIntegral_mono_on
    · exact integrable_finsetSum _ (fun i _ => (integrable_kern hp0 hp2 (x i)).const_mul (wP i))
    · exact (integrable_finsetSum _ (fun j _ => (integrable_kern hp0 hp2 (y j)).const_mul (wE j))).const_mul C
    · exact measurableSet_Ioi
    · intro s hs
      have hs0 : 0 < s := hs
      have e1 : ∑ i, wP i * kern p (x i) s = (∑ i, wP i * (1 - Real.cos (s * x i))) * s ^ (-1 - p) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by unfold kern; ring
      have e2 : C * ∑ j, wE j * kern p (y j) s
          = (C * ∑ j, wE j * (1 - Real.cos (s * y j))) * s ^ (-1 - p) := by
        rw [mul_assoc, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun j _ => by unfold kern; ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (h s hs0) (rpow_nonneg hs0.le _)
  rw [integral_const_mul, ← h1, ← h2] at hmono
  have : K p 1 * ∑ i, wP i * |x i| ^ p ≤ K p 1 * (C * ∑ j, wE j * |y j| ^ p) := by linarith
  exact le_of_mul_le_mul_left this hK

end Kern
open Finset

namespace Walk

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

theorem expand_pt (x c y : F) :
    ‖x + c + y‖ ^ 2 = ‖x‖ ^ 2 + ‖c‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, c⟫ + 2 * ⟪c, y⟫ + 2 * ⟪x, y⟫ := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right]
  simp only [real_inner_comm]; ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem expand (w : ι → ℝ) (v : κ → ℝ) (x : ι → F) (c : F) (y : κ → F) :
    ∑ i, ∑ j, w i * v j * ‖x i + c + y j‖ ^ 2
      = (∑ j, v j) * ∑ i, w i * ‖x i‖ ^ 2 + (∑ i, w i) * (∑ j, v j) * ‖c‖ ^ 2
        + (∑ i, w i) * ∑ j, v j * ‖y j‖ ^ 2
        + 2 * (∑ j, v j) * ⟪∑ i, w i • x i, c⟫ + 2 * (∑ i, w i) * ⟪c, ∑ j, v j • y j⟫
        + 2 * ⟪∑ i, w i • x i, ∑ j, v j • y j⟫ := by
  have h1 : (∑ j, v j) * ∑ i, w i * ‖x i‖ ^ 2 = ∑ i, ∑ j, w i * v j * ‖x i‖ ^ 2 := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ i, w i) * (∑ j, v j) * ‖c‖ ^ 2 = ∑ i, ∑ j, w i * v j * ‖c‖ ^ 2 := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  have h3 : (∑ i, w i) * ∑ j, v j * ‖y j‖ ^ 2 = ∑ i, ∑ j, w i * v j * ‖y j‖ ^ 2 := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h4 : 2 * (∑ j, v j) * ⟪∑ i, w i • x i, c⟫ = ∑ i, ∑ j, w i * v j * (2 * ⟪x i, c⟫) := by
    simp only [sum_inner, real_inner_smul_left, Finset.mul_sum, Finset.sum_mul]
    first
      | exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have h5 : 2 * (∑ i, w i) * ⟪c, ∑ j, v j • y j⟫ = ∑ i, ∑ j, w i * v j * (2 * ⟪c, y j⟫) := by
    simp only [inner_sum, real_inner_smul_right, Finset.mul_sum, Finset.sum_mul]
    first
      | exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have h6 : 2 * ⟪∑ i, w i • x i, ∑ j, v j • y j⟫ = ∑ i, ∑ j, w i * v j * (2 * ⟪x i, y j⟫) := by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    first
      | exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  rw [h1, h2, h3, h4, h5, h6]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [expand_pt]; ring

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The three-step walk inequality (a Markov-type inequality) for a biregular weighted
bipartite incidence `r`. -/
theorem walk (r : α → β → ℝ) (hr : ∀ T S, 0 ≤ r T S) (a b : ℝ) (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : ∀ S, ∑ T, r T S = a) (hb : ∀ T, ∑ S, r T S = b) (f : α → F) (g : β → F) :
    ∑ S, ∑ T', r T' S * ∑ T, ∑ S', r T S * r T' S' * ‖f T - g S'‖ ^ 2
      ≤ 3 * a * b * ∑ T, ∑ S, r T S * ‖f T - g S‖ ^ 2 := by
  set E1 := ∑ T, ∑ S, r T S * ‖f T - g S‖ ^ 2 with hE1
  set G : β → F := fun S => ∑ T, r T S • (f T - g S) with hG
  set H : α → F := fun T' => ∑ S', r T' S' • (f T' - g S') with hH
  have inner_eq : ∀ S T', ∑ T, ∑ S', r T S * r T' S' * ‖f T - g S'‖ ^ 2
      = b * ∑ T, r T S * ‖f T - g S‖ ^ 2 + a * b * ‖g S - f T'‖ ^ 2
        + a * ∑ S', r T' S' * ‖f T' - g S'‖ ^ 2
        + 2 * b * ⟪G S, g S - f T'⟫ + 2 * a * ⟪g S - f T', H T'⟫ + 2 * ⟪G S, H T'⟫ := by
    intro S T'
    have := expand (fun T => r T S) (fun S' => r T' S') (fun T => f T - g S) (g S - f T')
      (fun S' => f T' - g S')
    simp only [ha, hb] at this
    rw [← this]
    exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S' _ => by
      congr 2; abel_nf
  simp only [inner_eq, mul_add, Finset.sum_add_distrib]
  have t1 : ∑ S, ∑ T', r T' S * (b * ∑ T, r T S * ‖f T - g S‖ ^ 2) = a * b * E1 := by
    calc ∑ S, ∑ T', r T' S * (b * ∑ T, r T S * ‖f T - g S‖ ^ 2)
        = ∑ S, a * b * ∑ T, r T S * ‖f T - g S‖ ^ 2 :=
          Finset.sum_congr rfl fun S _ => by rw [← Finset.sum_mul, ha]; ring
      _ = a * b * E1 := by rw [← Finset.mul_sum, hE1, Finset.sum_comm]
  have t2 : ∑ S, ∑ T', r T' S * (a * b * ‖g S - f T'‖ ^ 2) = a * b * E1 := by
    rw [hE1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [norm_sub_rev]; ring
  have t3 : ∑ S, ∑ T', r T' S * (a * ∑ S', r T' S' * ‖f T' - g S'‖ ^ 2) = a * b * E1 := by
    rw [hE1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_mul, hb]; ring
  have t4 : ∑ S, ∑ T', r T' S * (2 * b * ⟪G S, g S - f T'⟫) = -(2 * b) * ∑ S, ‖G S‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have : ∑ T', r T' S • (g S - f T') = -G S := by
      rw [hG]; simp only [← Finset.sum_neg_distrib, ← smul_neg, neg_sub]
    have h2 : ∑ T', r T' S * (2 * b * ⟪G S, g S - f T'⟫) = 2 * b * ⟪G S, ∑ T', r T' S • (g S - f T')⟫ := by
      rw [inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun T' _ => by rw [real_inner_smul_right]; ring
    rw [h2, this, inner_neg_right, real_inner_self_eq_norm_sq]; ring
  have t5 : ∑ S, ∑ T', r T' S * (2 * a * ⟪g S - f T', H T'⟫) = -(2 * a) * ∑ T', ‖H T'‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T' _ => ?_
    have : ∑ S, r T' S • (g S - f T') = -H T' := by
      rw [hH]; simp only [← Finset.sum_neg_distrib, ← smul_neg, neg_sub]
    have h2 : ∑ S, r T' S * (2 * a * ⟪g S - f T', H T'⟫) = 2 * a * ⟪∑ S, r T' S • (g S - f T'), H T'⟫ := by
      rw [sum_inner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by rw [real_inner_smul_left]; ring
    rw [h2, this, inner_neg_left, real_inner_self_eq_norm_sq]; ring
  set X := ∑ S, ∑ T', r T' S * (2 * ⟪G S, H T'⟫) with hX
  have key : a * b * X ≤ a * b * (b * ∑ S, ‖G S‖ ^ 2 + a * ∑ T', ‖H T'‖ ^ 2) := by
    have h0 : 0 ≤ ∑ S, ∑ T', r T' S * ‖b • G S - a • H T'‖ ^ 2 :=
      Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun T' _ => mul_nonneg (hr _ _) (sq_nonneg _)
    have hexp : ∑ S, ∑ T', r T' S * ‖b • G S - a • H T'‖ ^ 2
        = a * b ^ 2 * ∑ S, ‖G S‖ ^ 2 + a ^ 2 * b * ∑ T', ‖H T'‖ ^ 2 - a * b * X := by
      have e : ∀ S T', r T' S * ‖b • G S - a • H T'‖ ^ 2
          = b ^ 2 * (r T' S * ‖G S‖ ^ 2) + a ^ 2 * (r T' S * ‖H T'‖ ^ 2)
            - a * b * (r T' S * (2 * ⟪G S, H T'⟫)) := by
        intro S T'
        rw [@norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha0, abs_of_pos hb0]; ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hX, Finset.sum_comm (f := fun S T' => r T' S * ‖H T'‖ ^ 2)]
      simp only [← Finset.sum_mul, ha, hb]
      simp only [Finset.mul_sum]
      ring_nf
    linarith
  have hab : 0 < a * b := mul_pos ha0 hb0
  have key' : X ≤ b * ∑ S, ‖G S‖ ^ 2 + a * ∑ T', ‖H T'‖ ^ 2 := le_of_mul_le_mul_left key hab
  have hG0 : 0 ≤ ∑ S, ‖G S‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH0 : 0 ≤ ∑ T', ‖H T'‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [t1, t2, t3, t4, t5]
  nlinarith [mul_nonneg hb0.le hG0, mul_nonneg ha0.le hH0]

end Walk
open Finset

namespace JG

/-- number of `t`-supersets of a `(t-1)`-set -/
theorem card_supersets (q t : ℕ) (ht : 1 ≤ t) (htq : t ≤ q) (S : Finset (Fin q))
    (hS : S.card = t - 1) :
    (univ.filter (fun T : Finset (Fin q) => T.card = t ∧ S ⊆ T)).card = q - t + 1 := by
  have : univ.filter (fun T : Finset (Fin q) => T.card = t ∧ S ⊆ T) = Sᶜ.image (fun x => insert x S) := by
    ext T; simp only [mem_filter, mem_univ, true_and, mem_image, mem_compl]
    constructor
    · rintro ⟨hT, hST⟩
      have : (T \ S).card = 1 := by rw [card_sdiff_of_subset hST]; omega
      obtain ⟨x, hx⟩ := card_eq_one.1 this
      refine ⟨x, ?_, ?_⟩
      · have : x ∈ T \ S := by rw [hx]; exact mem_singleton_self x
        exact (mem_sdiff.1 this).2
      · rw [insert_eq, ← hx, sdiff_union_of_subset hST]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by rw [card_insert_of_notMem hx]; omega, subset_insert x S⟩
  rw [this, card_image_of_injOn, card_compl, Fintype.card_fin, hS]
  · omega
  · intro x hx y hy hxy
    simp only [coe_compl, Set.mem_compl_iff, mem_coe] at hx hy
    have : x ∈ insert y S := by simp only at hxy; rw [← hxy]; exact mem_insert_self x S
    rcases mem_insert.1 this with h | h
    · exact h
    · exact absurd h hx

theorem card_subsets (q t : ℕ) (ht : 1 ≤ t) (T : Finset (Fin q)) (hT : T.card = t) :
    (univ.filter (fun S : Finset (Fin q) => S.card = t - 1 ∧ S ⊆ T)).card = t := by
  have : univ.filter (fun S : Finset (Fin q) => S.card = t - 1 ∧ S ⊆ T) = T.powersetCard (t - 1) := by
    ext S; simp [mem_powersetCard, and_comm]
  rw [this, card_powersetCard, hT]
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  simp

end JG

namespace JG
open Finset

/-- A gap realization of `J(q,t)` (Definition 3.3 of Cohen-Addad–Karthik–Lee), as in
`JohnsonGap.lean`. -/
def IsGapRealization {F : Type*} [NormedAddCommGroup F] (q t : ℕ)
    (τA τB : Finset (Fin q) → F) (lam β : ℝ) : Prop :=
  0 < β ∧ ∀ T S : Finset (Fin q), T.card = t → S.card = t - 1 →
    (S ⊆ T → ‖τA T - τB S‖ = β) ∧ (¬ S ⊆ T → lam * β ≤ ‖τA T - τB S‖)

abbrev TS (q t : ℕ) := {T : Finset (Fin q) // T.card = t}
abbrev SS (q t : ℕ) := {S : Finset (Fin q) // S.card = t - 1}

noncomputable def r {q t : ℕ} (T : TS q t) (S : SS q t) : ℝ := if S.1 ⊆ T.1 then 1 else 0

theorem r_nonneg {q t : ℕ} (T : TS q t) (S : SS q t) : 0 ≤ r T S := by
  unfold r; split_ifs <;> norm_num

theorem deg_S {q t : ℕ} (ht : 1 ≤ t) (htq : t ≤ q) (S : SS q t) :
    ∑ T : TS q t, r T S = (q : ℝ) - t + 1 := by
  have h := Finset.sum_subtype (univ.filter (fun T : Finset (Fin q) => T.card = t))
    (p := fun T : Finset (Fin q) => T.card = t) (F := inferInstance) (by simp)
    (fun T => if S.1 ⊆ T then (1 : ℝ) else 0)
  simp only [r]
  rw [← h, Finset.sum_boole, filter_filter, card_supersets q t ht htq S.1 S.2]
  push_cast [Nat.cast_sub htq]; ring

theorem deg_T {q t : ℕ} (ht : 1 ≤ t) (T : TS q t) : ∑ S : SS q t, r T S = (t : ℝ) := by
  have h := Finset.sum_subtype (univ.filter (fun S : Finset (Fin q) => S.card = t - 1))
    (p := fun S : Finset (Fin q) => S.card = t - 1) (F := inferInstance) (by simp)
    (fun S => if S ⊆ T.1 then (1 : ℝ) else 0)
  simp only [r]
  rw [← h, Finset.sum_boole, filter_filter, card_subsets q t ht T.1 T.2]

theorem unique_common {q t : ℕ} (T T' : TS q t) (hne : T ≠ T') (S S' : SS q t)
    (h1 : S.1 ⊆ T.1) (h2 : S.1 ⊆ T'.1) (h3 : S'.1 ⊆ T.1) (h4 : S'.1 ⊆ T'.1) : S' = S := by
  have hc : (T.1 ∩ T'.1).card ≤ t - 1 := by
    by_contra hcon
    push Not at hcon
    have hTT : T.1 ∩ T'.1 = T.1 :=
      eq_of_subset_of_card_le inter_subset_left (by rw [T.2]; omega)
    have hsub : T.1 ⊆ T'.1 := by rw [← hTT]; exact inter_subset_right
    exact hne (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [T.2, T'.2])))
  have hS : S.1 = T.1 ∩ T'.1 :=
    eq_of_subset_of_card_le (subset_inter h1 h2) (by rw [S.2]; exact hc)
  apply Subtype.ext
  exact eq_of_subset_of_card_le (by rw [hS]; exact subset_inter h3 h4) (by rw [S.2, S'.2])

noncomputable def ind {q t : ℕ} (S' : SS q t) (T : TS q t) : ℝ := if S'.1 ⊆ T.1 then 1 else 0

theorem bad_edge {q t : ℕ} (ht : 1 ≤ t) (htq : t ≤ q) (S : SS q t) (T : TS q t)
    (hST : S.1 ⊆ T.1) :
    ∑ T', r T' S * ∑ S', r T' S' * ind S' T ≤ ((q : ℝ) - t + 1) + ((t : ℝ) - 1) := by
  have hpt : ∀ T', r T' S * ∑ S', r T' S' * ind S' T ≤ r T' S + (if T' = T then (t : ℝ) - 1 else 0) := by
    intro T'
    by_cases hTT : T' = T
    · subst hTT
      have h1 : ∑ S', r T' S' * ind S' T' = ∑ S', r T' S' :=
        Finset.sum_congr rfl fun S' _ => by
          unfold r ind; split_ifs <;> simp
      rw [h1, deg_T ht, if_pos rfl]
      unfold r; rw [if_pos hST]; linarith
    · rw [if_neg hTT, add_zero]
      by_cases hST' : S.1 ⊆ T'.1
      · have hr1 : r T' S = 1 := by unfold r; rw [if_pos hST']
        rw [hr1, one_mul]
        calc ∑ S', r T' S' * ind S' T ≤ ∑ S' : SS q t, (if S' = S then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun S' _ => ?_
              unfold r ind
              split_ifs with h1 h2 h3 <;> try norm_num
              exact absurd (unique_common T T' (Ne.symm hTT) S S' hST hST' h2 h1) h3
          _ = 1 := by rw [Finset.sum_ite_eq']; simp
      · have hr0 : r T' S = 0 := by unfold r; rw [if_neg hST']
        rw [hr0, zero_mul]
  calc ∑ T', r T' S * ∑ S', r T' S' * ind S' T
      ≤ ∑ T', (r T' S + (if T' = T then (t : ℝ) - 1 else 0)) := Finset.sum_le_sum fun T' _ => hpt T'
    _ = ((q : ℝ) - t + 1) + ((t : ℝ) - 1) := by
        rw [Finset.sum_add_distrib, deg_S ht htq, Finset.sum_ite_eq']; simp

theorem aux {α β : Type*} [Fintype α] [Fintype β] (c w : ℝ) (x y : α → β → ℝ) :
    w * ∑ i, ∑ j, (c * x i j - c * y i j) = c * (w * ∑ i, ∑ j, x i j) - c * (w * ∑ i, ∑ j, y i j) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem aux2 {α β : Type*} [Fintype α] [Fintype β] (c : ℝ) (x y : α → β → ℝ) :
    ∑ i, ∑ j, (c * x i j - c * y i j) = c * ∑ i, ∑ j, x i j - c * ∑ i, ∑ j, y i j := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- The counting step, for any "squared distance" `D` that satisfies the walk inequality. -/
theorem bound_gen (q t : ℕ) (ht : 2 ≤ t) (htq : t + 1 ≤ q) (D : TS q t → SS q t → ℝ)
    (B L : ℝ) (hB : 0 < B) (hL : 0 ≤ L)
    (hedge : ∀ T S, S.1 ⊆ T.1 → D T S = B) (hnon : ∀ T S, ¬ S.1 ⊆ T.1 → L ≤ D T S)
    (hD0 : ∀ T S, 0 ≤ D T S)
    (hW : ∑ S, ∑ T', r T' S * ∑ T, ∑ S', r T S * r T' S' * D T S'
      ≤ 3 * ((q : ℝ) - t + 1) * t * ∑ T, ∑ S, r T S * D T S) :
    L * (((q : ℝ) - t) * ((t : ℝ) - 1)) ≤ 3 * ((q : ℝ) - t + 1) * t * B := by
  have ht1 : 1 ≤ t := by omega
  have htq' : t ≤ q := by omega
  set a : ℝ := (q : ℝ) - t + 1 with ha
  set b : ℝ := (t : ℝ) with hb
  have hqt : (t : ℝ) + 1 ≤ q := by exact_mod_cast htq
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  have W := hW
  set M := ∑ T : TS q t, ∑ S : SS q t, r T S with hM
  have hM' : M = ∑ S : SS q t, a := by
    rw [hM, Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ => deg_S ht1 htq' S
  have hE : ∑ T, ∑ S, r T S * D T S = B * M := by
    rw [hM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold r; split_ifs with hs
    · rw [hedge T S hs]; ring
    · ring
  have hpt : ∀ (S : SS q t) (T' T : TS q t) (S' : SS q t),
      L * (r T S * r T' S' * (1 - ind S' T))
        ≤ r T S * r T' S' * D T S' := by
    intro S T' T S'
    have hrr : 0 ≤ r T S * r T' S' := mul_nonneg (r_nonneg _ _) (r_nonneg _ _)
    unfold ind; split_ifs with hs
    · simp only [sub_self, mul_zero]; exact mul_nonneg hrr (hD0 _ _)
    · have h3 := hnon T S' hs
      simp only [sub_zero, mul_one]
      nlinarith
  have hall : ∀ (S : SS q t) (T' : TS q t),
      ∑ T : TS q t, ∑ S' : SS q t, r T S * r T' S' = a * b := by
    intro S T'
    rw [← Finset.sum_mul_sum, deg_S ht1 htq', deg_T ht1]
  set Bad := ∑ S : SS q t, ∑ T' : TS q t,
      r T' S * ∑ T : TS q t, ∑ S' : SS q t, r T S * r T' S' * ind S' T with hBad
  have hP1 : ∑ S : SS q t, ∑ T' : TS q t, r T' S * ∑ T : TS q t, ∑ S' : SS q t,
      (L * (r T S * r T' S') - L * (r T S * r T' S' * ind S' T))
      ≤ ∑ S, ∑ T', r T' S * ∑ T, ∑ S', r T S * r T' S' * D T S' := by
    gcongr with S _ T' _ T _ S' _
    · exact r_nonneg _ _
    · have := hpt S T' T S'
      linarith [show L * (r T S * r T' S' * (1 - ind S' T))
        = L * (r T S * r T' S') - L * (r T S * r T' S' * ind S' T) by ring]
  have hP2 : ∑ S : SS q t, ∑ T' : TS q t, r T' S * ∑ T : TS q t, ∑ S' : SS q t,
      (L * (r T S * r T' S') - L * (r T S * r T' S' * ind S' T))
      = L * (a * b * M) - L * Bad := by
    have e1 : a * b * M = ∑ S : SS q t, ∑ T' : TS q t,
        r T' S * ∑ T : TS q t, ∑ S' : SS q t, r T S * r T' S' := by
      simp only [hall]
      rw [hM']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_mul, deg_S ht1 htq']; ring
    rw [e1, hBad, ← aux2]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T' _ => aux _ _ _ _
  have hBad' : Bad = ∑ S : SS q t, ∑ T : TS q t, r T S *
        (∑ T' : TS q t, r T' S * ∑ S' : SS q t, r T' S' * ind S' T) := by
    rw [hBad]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun T' _ =>
      Finset.sum_congr rfl fun S' _ => by ring
  have hbad : Bad ≤ (a + (b - 1)) * M := by
    have hMS : (a + (b - 1)) * M = ∑ S : SS q t, ∑ T : TS q t, r T S * (a + (b - 1)) := by
      rw [hM]
      conv_lhs => rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [hBad', hMS]
    refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => ?_
    unfold r
    split_ifs with hs
    · rw [one_mul, one_mul]; exact bad_edge ht1 htq' S T hs
    · simp
  have hMpos : 0 < M := by
    obtain ⟨S0, hS0⟩ : (univ.powersetCard (t - 1) : Finset (Finset (Fin q))).Nonempty :=
      Finset.powersetCard_nonempty.2 (by simp; omega)
    have hS0c : S0.card = t - 1 := (mem_powersetCard.1 hS0).2
    have : Nonempty (SS q t) := ⟨⟨S0, hS0c⟩⟩
    rw [hM', Finset.sum_const, nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast Fintype.card_pos) ha0
  rw [hE] at W
  have hβ2 : 0 < B * M := mul_pos hB hMpos
  have hl2 : 0 ≤ L := hL
  have h4 : L * (a * b * M - (a + (b - 1)) * M) ≤ 3 * a * b * (B * M) := by
    have := mul_le_mul_of_nonneg_left hbad hl2
    nlinarith
  have h5 : M * (L * ((a - 1) * (b - 1))) ≤ M * (3 * a * b * B) := by
    nlinarith
  have h6 := le_of_mul_le_mul_left h5 hMpos
  have e : (a - 1) * (b - 1) = ((q : ℝ) - t) * ((t : ℝ) - 1) := by rw [ha, hb]; ring
  rw [e] at h6
  linarith

theorem bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (q t : ℕ) (ht : 2 ≤ t)
    (htq : t + 1 ≤ q) (τA τB : Finset (Fin q) → F) (lam β : ℝ)
    (h : IsGapRealization q t τA τB lam β) (hl : 0 ≤ lam) :
    lam ^ 2 * (((q : ℝ) - t) * ((t : ℝ) - 1)) ≤ 3 * ((q : ℝ) - t + 1) * t := by
  have ht1 : 1 ≤ t := by omega
  have htq' : t ≤ q := by omega
  obtain ⟨hβ, hgap⟩ := h
  have hqt : (t : ℝ) + 1 ≤ q := by exact_mod_cast htq
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have W := Walk.walk (r (q := q) (t := t)) r_nonneg ((q : ℝ) - t + 1) t (by linarith) (by linarith)
    (deg_S ht1 htq') (deg_T ht1) (fun T => τA T.1) (fun S => τB S.1)
  have := bound_gen q t ht htq (fun T S => ‖τA T.1 - τB S.1‖ ^ 2) (β ^ 2) (lam ^ 2 * β ^ 2)
    (pow_pos hβ 2) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun T S hs => by rw [(hgap T.1 S.1 T.2 S.2).1 hs])
    (fun T S hs => by
      have h2 := (hgap T.1 S.1 T.2 S.2).2 hs
      have h3 : (lam * β) ^ 2 ≤ ‖τA T.1 - τB S.1‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hl hβ.le) h2 2
      nlinarith)
    (fun T S => sq_nonneg _) W
  have hβ2 : 0 < β ^ 2 := pow_pos hβ 2
  have e : lam ^ 2 * β ^ 2 * (((q : ℝ) - t) * ((t : ℝ) - 1))
      = β ^ 2 * (lam ^ 2 * (((q : ℝ) - t) * ((t : ℝ) - 1))) := by ring
  have e2 : 3 * ((q : ℝ) - t + 1) * t * β ^ 2 = β ^ 2 * (3 * ((q : ℝ) - t + 1) * t) := by ring
  rw [e, e2] at this
  exact le_of_mul_le_mul_left this hβ2

end JG

namespace JG
open Finset

/-- The gaps achievable in some finite-dimensional Euclidean space. -/
def gapSet (q t : ℕ) : Set ℝ :=
  {lam | ∃ n : ℕ, ∃ τA τB : Finset (Fin q) → EuclideanSpace ℝ (Fin n), ∃ β : ℝ,
    IsGapRealization q t τA τB lam β}

/-- The gap number `g₂(J(q,t))` (Definition 3.4), valued in `EReal`. -/
noncomputable def g2 (q t : ℕ) : EReal := sSup ((fun x : ℝ => (x : EReal)) '' gapSet q t)

/-- `γ₂ = inf_{q ≥ t} g₂(J(q,t))` (Definition 3.10). -/
noncomputable def gamma2 : EReal := ⨅ (q : ℕ) (t : ℕ) (_ : t ≤ q), g2 q t

theorem sum_ind (q : ℕ) (A : Finset (Fin q)) : ∑ i, (if i ∈ A then (1:ℝ) else 0) = A.card := by
  simp

noncomputable def emb (q : ℕ) (T : Finset (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun i => if i ∈ T then (1:ℝ) else 0)

theorem norm_emb (q : ℕ) (T S : Finset (Fin q)) :
    ‖emb q T - emb q S‖ = Real.sqrt ((T \ S).card + (S \ T).card) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  have : ∀ i, ‖(emb q T - emb q S).ofLp i‖ ^ 2
      = (if i ∈ T \ S then 1 else 0) + (if i ∈ S \ T then 1 else 0) := by
    intro i
    simp only [emb, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, mem_sdiff]
    split_ifs <;> simp_all
  simp only [this, Finset.sum_add_distrib]
  rw [sum_ind, sum_ind]

/-- The 0/1 embedding: every `J(q,t)` has gap number at least `√3`. -/
theorem sqrt3_mem (q t : ℕ) : Real.sqrt 3 ∈ gapSet q t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨1, fun _ => 0, fun _ => EuclideanSpace.single 0 1, 1, one_pos, ?_⟩
    intro T S hT hS
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (by simpa using hS)
    refine ⟨fun _ => by simp, fun h => absurd (by rw [hS0]; exact empty_subset T) h⟩
  · refine ⟨q, emb q, emb q, 1, one_pos, ?_⟩
    intro T S hT hS
    constructor
    · intro hST
      rw [norm_emb, sdiff_eq_empty_iff_subset.2 hST, card_empty, card_sdiff_of_subset hST, hT, hS]
      have : t - (t - 1) = 1 := by omega
      rw [this]; simp
    · intro hST
      rw [norm_emb, mul_one]
      apply Real.sqrt_le_sqrt
      have h1 : (S \ T).card + (S ∩ T).card = S.card := card_sdiff_add_card_inter S T
      have h2 : (T \ S).card + (T ∩ S).card = T.card := card_sdiff_add_card_inter T S
      have h3 : 1 ≤ (S \ T).card := by
        rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, sdiff_eq_empty_iff_subset]; exact hST
      have h4 : (T ∩ S).card = (S ∩ T).card := by rw [inter_comm]
      have : 3 ≤ (T \ S).card + (S \ T).card := by omega
      exact_mod_cast this

theorem g2_ge (q t : ℕ) : ((Real.sqrt 3 : ℝ) : EReal) ≤ g2 q t :=
  le_sSup ⟨_, sqrt3_mem q t, rfl⟩

theorem g2_le (t : ℕ) (ht : 2 ≤ t) :
    g2 (2 * t) t ≤ ((Real.sqrt (3 * ((t : ℝ) + 1) / ((t : ℝ) - 1)) : ℝ) : EReal) := by
  apply sSup_le
  rintro _ ⟨lam, ⟨n, τA, τB, β, h⟩, rfl⟩
  rw [EReal.coe_le_coe_iff]
  rcases lt_or_ge lam 0 with hl | hl
  · exact le_trans hl.le (Real.sqrt_nonneg _)
  · have hb := bound (2 * t) t ht (by omega) τA τB lam β h hl
    have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
    push_cast at hb
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by linarith)]
    have e : ((2 : ℝ) * t - t) = t := by ring
    rw [e] at hb
    have htpos : (0 : ℝ) < t := by linarith
    have h5 : (t : ℝ) * (lam ^ 2 * ((t : ℝ) - 1)) ≤ (t : ℝ) * (3 * ((t : ℝ) + 1)) := by nlinarith
    exact le_of_mul_le_mul_left h5 htpos

theorem gamma2_eq : gamma2 = ((Real.sqrt 3 : ℝ) : EReal) := by
  apply le_antisymm
  · rw [← EReal.le_of_forall_lt_iff_le]
    intro z hz
    rw [EReal.coe_lt_coe_iff] at hz
    set ε := z - Real.sqrt 3 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε ^ 2)
    set t := N + 2 with htdef
    have ht : 2 ≤ t := by omega
    have htR : (t : ℝ) = N + 2 := by rw [htdef]; push_cast; ring
    calc gamma2 ≤ g2 (2 * t) t := by
          unfold gamma2
          exact le_trans (iInf_le _ (2 * t)) (le_trans (iInf_le _ t) (iInf_le _ (by omega)))
      _ ≤ ((Real.sqrt (3 * ((t : ℝ) + 1) / ((t : ℝ) - 1)) : ℝ) : EReal) := g2_le t ht
      _ ≤ (z : EReal) := by
          rw [EReal.coe_le_coe_iff]
          apply Real.sqrt_le_iff.2
          have hz0 : 0 ≤ z := by linarith [Real.sqrt_nonneg 3]
          refine ⟨hz0, ?_⟩
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          rw [div_le_iff₀ (by rw [htR]; linarith), htR]
          have hz' : z = Real.sqrt 3 + ε := by rw [hε]; ring
          have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hNε : 6 < N * ε ^ 2 := by
            have := (div_lt_iff₀ (pow_pos hε0 2)).1 hN; linarith
          have hz2 : 3 + ε ^ 2 ≤ z ^ 2 := by
            rw [hz']; nlinarith [Real.sqrt_nonneg 3, mul_nonneg (Real.sqrt_nonneg 3) hε0.le]
          have hN1 : (0 : ℝ) ≤ (N : ℝ) + 2 - 1 := by linarith
          have := mul_le_mul_of_nonneg_right hz2 hN1
          nlinarith
  · unfold gamma2
    exact le_iInf fun q => le_iInf fun t => le_iInf fun _ => g2_ge q t

end JG

namespace JG
open Finset

theorem norm_exp_sub (a b : ℝ) :
    ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ^ 2 = 2 * (1 - Real.cos (a - b)) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

/-- the path sum, nested -/
noncomputable def pathSum {q t : ℕ} (H : TS q t → SS q t → ℝ) : ℝ :=
  ∑ S : SS q t, ∑ T' : TS q t, r T' S * ∑ T : TS q t, ∑ S' : SS q t, r T S * r T' S' * H T S'

noncomputable def edgeSum {q t : ℕ} (H : TS q t → SS q t → ℝ) : ℝ :=
  ∑ T : TS q t, ∑ S : SS q t, r T S * H T S

theorem pathSum_flat {q t : ℕ} (H : TS q t → SS q t → ℝ) :
    pathSum H = ∑ z : SS q t × TS q t × TS q t × SS q t,
      (r z.2.1 z.1 * (r z.2.2.1 z.1 * r z.2.1 z.2.2.2)) * H z.2.2.1 z.2.2.2 := by
  simp only [pathSum, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T' _ =>
    Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S' _ => by ring

theorem edgeSum_flat {q t : ℕ} (H : TS q t → SS q t → ℝ) :
    edgeSum H = ∑ e : TS q t × SS q t, r e.1 e.2 * H e.1 e.2 := by
  simp only [edgeSum, Fintype.sum_prod_type]

theorem pathSum_sum {q t n : ℕ} (H : Fin n → TS q t → SS q t → ℝ) :
    pathSum (fun T S => ∑ i, H i T S) = ∑ i, pathSum (H i) := by
  simp only [pathSum_flat, Finset.mul_sum]
  exact Finset.sum_comm

theorem edgeSum_sum {q t n : ℕ} (H : Fin n → TS q t → SS q t → ℝ) :
    edgeSum (fun T S => ∑ i, H i T S) = ∑ i, edgeSum (H i) := by
  simp only [edgeSum_flat, Finset.mul_sum]
  exact Finset.sum_comm

/-- The walk inequality for one real coordinate and the kernel `|x - y|^p`, `0 < p ≤ 2`. -/
theorem coord_ineq {q t : ℕ} (ht : 1 ≤ t) (htq : t ≤ q) {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (φ : TS q t → ℝ) (ψ : SS q t → ℝ) :
    pathSum (fun T S => |φ T - ψ S| ^ p)
      ≤ 3 * ((q : ℝ) - t + 1) * t * edgeSum (fun T S => |φ T - ψ S| ^ p) := by
  have hqt : (t : ℝ) ≤ q := by exact_mod_cast htq
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ha0 : (0 : ℝ) < (q : ℝ) - t + 1 := by linarith
  have hb0 : (0 : ℝ) < t := by linarith
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · have W := Walk.walk (r (q := q) (t := t)) r_nonneg ((q : ℝ) - t + 1) t ha0 hb0
      (deg_S ht htq) (deg_T ht) φ ψ
    have e : ∀ x : ℝ, |x| ^ (2 : ℝ) = ‖x‖ ^ 2 := fun x => by
      rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [pathSum, edgeSum, e]
    exact W
  · -- 0 < p < 2: transfer from the cosine kernels
    have key := Kern.transfer hp0 hp2'
      (fun z : SS q t × TS q t × TS q t × SS q t => r z.2.1 z.1 * (r z.2.2.1 z.1 * r z.2.1 z.2.2.2))
      (fun e : TS q t × SS q t => r e.1 e.2)
      (fun z => φ z.2.2.1 - ψ z.2.2.2) (fun e => φ e.1 - ψ e.2)
      (3 * ((q : ℝ) - t + 1) * t) (by
        intro s hs
        have W := Walk.walk (r (q := q) (t := t)) r_nonneg ((q : ℝ) - t + 1) t ha0 hb0
          (deg_S ht htq) (deg_T ht) (fun T => Complex.exp ((s * φ T : ℝ) * Complex.I))
          (fun S => Complex.exp ((s * ψ S : ℝ) * Complex.I))
        simp only [norm_exp_sub] at W
        have h1 := pathSum_flat (fun T S => 2 * (1 - Real.cos (s * φ T - s * ψ S)))
        have h2 := edgeSum_flat (fun T S => 2 * (1 - Real.cos (s * φ T - s * ψ S)))
        simp only [pathSum, edgeSum] at h1 h2
        rw [h1, h2] at W
        have e1 : ∀ z : SS q t × TS q t × TS q t × SS q t,
            r z.2.1 z.1 * (r z.2.2.1 z.1 * r z.2.1 z.2.2.2) *
              (2 * (1 - Real.cos (s * φ z.2.2.1 - s * ψ z.2.2.2)))
            = 2 * (r z.2.1 z.1 * (r z.2.2.1 z.1 * r z.2.1 z.2.2.2) *
              (1 - Real.cos (s * (φ z.2.2.1 - ψ z.2.2.2)))) := fun z => by rw [mul_sub s]; ring
        have e2 : ∀ e : TS q t × SS q t, r e.1 e.2 * (2 * (1 - Real.cos (s * φ e.1 - s * ψ e.2)))
            = 2 * (r e.1 e.2 * (1 - Real.cos (s * (φ e.1 - ψ e.2)))) := fun e => by rw [mul_sub s]; ring
        simp only [e1, e2, ← Finset.mul_sum] at W
        linarith)
    rw [pathSum_flat, edgeSum_flat]
    exact key

/-- `ℓ_p^n` as in the paper: `PiLp p` over `Fin n`. -/
abbrev Lp (p : ℝ) (n : ℕ) := PiLp (ENNReal.ofReal p) (fun _ : Fin n => ℝ)

theorem normp_pow {p : ℝ} (hp : 0 < p) {n : ℕ} (v : Lp p n) :
    ‖v‖ ^ p = ∑ i, |v.ofLp i| ^ p := by
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [PiLp.norm_eq_sum (by rw [hpr]; exact hp), hpr]
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]
  simp [Real.norm_eq_abs]

theorem bound_p (q t : ℕ) (ht : 2 ≤ t) (htq : t + 1 ≤ q) {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp0 : 0 < p) (hp2 : p ≤ 2)
    {n : ℕ} (τA τB : Finset (Fin q) → Lp p n) (lam β : ℝ)
    (h : IsGapRealization q t τA τB lam β) (hl : 0 ≤ lam) :
    lam ^ p * (((q : ℝ) - t) * ((t : ℝ) - 1)) ≤ 3 * ((q : ℝ) - t + 1) * t := by
  have ht1 : 1 ≤ t := by omega
  have htq' : t ≤ q := by omega
  obtain ⟨hβ, hgap⟩ := h
  set D : TS q t → SS q t → ℝ := fun T S => ‖τA T.1 - τB S.1‖ ^ p with hD
  have hDsum : D = fun T S => ∑ i, |(τA T.1).ofLp i - (τB S.1).ofLp i| ^ p := by
    funext T S; rw [hD]; simp only; rw [normp_pow hp0]; simp [WithLp.ofLp_sub]
  have hW : pathSum D ≤ 3 * ((q : ℝ) - t + 1) * t * edgeSum D := by
    rw [hDsum, pathSum_sum, edgeSum_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => coord_ineq ht1 htq' hp0 hp2
      (fun T => (τA T.1).ofLp i) (fun S => (τB S.1).ofLp i)
  have := bound_gen q t ht htq D (β ^ p) ((lam * β) ^ p)
    (Real.rpow_pos_of_pos hβ p) (Real.rpow_nonneg (mul_nonneg hl hβ.le) p)
    (fun T S hs => by rw [hD]; simp only; rw [(hgap T.1 S.1 T.2 S.2).1 hs])
    (fun T S hs => by
      rw [hD]
      exact Real.rpow_le_rpow (mul_nonneg hl hβ.le) ((hgap T.1 S.1 T.2 S.2).2 hs) hp0.le)
    (fun T S => Real.rpow_nonneg (norm_nonneg _) p) hW
  rw [Real.mul_rpow hl hβ.le] at this
  have hβp : 0 < β ^ p := Real.rpow_pos_of_pos hβ p
  have e : lam ^ p * β ^ p * (((q : ℝ) - t) * ((t : ℝ) - 1))
      = β ^ p * (lam ^ p * (((q : ℝ) - t) * ((t : ℝ) - 1))) := by ring
  have e2 : 3 * ((q : ℝ) - t + 1) * t * β ^ p = β ^ p * (3 * ((q : ℝ) - t + 1) * t) := by ring
  rw [e, e2] at this
  exact le_of_mul_le_mul_left this hβp

end JG

namespace JG
open Finset

section
variable (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
set_option linter.unusedSectionVars false

/-- Realizations in `ℓ_p` (Definition 3.3 with the `ℓ_p` norm). -/
def gapSetP (q t : ℕ) : Set ℝ :=
  {lam | ∃ n : ℕ, ∃ τA τB : Finset (Fin q) → Lp p n, ∃ β : ℝ,
    IsGapRealization q t τA τB lam β}

/-- `g_p(J(q,t))`, valued in `EReal`. -/
noncomputable def gP (q t : ℕ) : EReal := sSup ((fun x : ℝ => (x : EReal)) '' gapSetP p q t)

/-- `γ_p = inf_{q ≥ t} g_p(J(q,t))`. -/
noncomputable def gammaP : EReal := ⨅ (q : ℕ) (t : ℕ) (_ : t ≤ q), gP p q t

theorem one_le_p : 1 ≤ p := by
  have h := (Fact.out : 1 ≤ ENNReal.ofReal p)
  by_contra hc
  push Not at hc
  have : ENNReal.ofReal p < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hc
  exact absurd h (not_le.2 this)

noncomputable def embP (q : ℕ) (T : Finset (Fin q)) : Lp p q :=
  WithLp.toLp _ (fun i => if i ∈ T then (1:ℝ) else 0)

theorem normp_embP (q : ℕ) (T S : Finset (Fin q)) :
    ‖embP p q T - embP p q S‖ ^ p = (T \ S).card + (S \ T).card := by
  have hp0 : 0 < p := by linarith [one_le_p p]
  rw [normp_pow hp0]
  have : ∀ i, |(embP p q T - embP p q S).ofLp i| ^ p
      = (if i ∈ T \ S then 1 else 0) + (if i ∈ S \ T then 1 else 0) := by
    intro i
    simp only [embP, WithLp.ofLp_sub, Pi.sub_apply, mem_sdiff]
    split_ifs <;> simp_all [Real.zero_rpow hp0.ne']
  simp only [this, Finset.sum_add_distrib]
  rw [sum_ind, sum_ind]

theorem eq_rpow_inv {x c : ℝ} (hp0 : 0 < p) (hx : 0 ≤ x) (h : x ^ p = c) : x = c ^ (1 / p) := by
  rw [← h, ← Real.rpow_mul hx, mul_one_div_cancel hp0.ne', Real.rpow_one]

theorem three_rpow_mem (q t : ℕ) : (3 : ℝ) ^ (1 / p) ∈ gapSetP p q t := by
  have hp0 : 0 < p := by linarith [one_le_p p]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · set v : Lp p 1 := WithLp.toLp _ (fun _ => (1 : ℝ)) with hv
    have hv1 : ‖v‖ = 1 := by
      have h : ‖v‖ ^ p = 1 := by rw [normp_pow hp0]; simp [hv]
      rw [eq_rpow_inv p hp0 (norm_nonneg _) h, Real.one_rpow]
    refine ⟨1, fun _ => 0, fun _ => v, 1, one_pos, ?_⟩
    intro T S hT hS
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (by simpa using hS)
    refine ⟨fun _ => by rw [zero_sub, norm_neg, hv1], fun h => absurd (by rw [hS0]; exact empty_subset T) h⟩
  · refine ⟨q, embP p q, embP p q, 1, one_pos, ?_⟩
    intro T S hT hS
    constructor
    · intro hST
      have h := normp_embP p q T S
      rw [sdiff_eq_empty_iff_subset.2 hST, Finset.card_empty, card_sdiff_of_subset hST, hT, hS] at h
      have : t - (t - 1) = 1 := by omega
      rw [this] at h
      have h' := eq_rpow_inv p hp0 (norm_nonneg _) h
      rw [h']; simp
    · intro hST
      rw [mul_one]
      have h1 : (S \ T).card + (S ∩ T).card = S.card := card_sdiff_add_card_inter S T
      have h2 : (T \ S).card + (T ∩ S).card = T.card := card_sdiff_add_card_inter T S
      have h3 : 1 ≤ (S \ T).card := by
        rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, sdiff_eq_empty_iff_subset]; exact hST
      have h4 : (T ∩ S).card = (S ∩ T).card := by rw [Finset.inter_comm]
      have h5 : 3 ≤ (T \ S).card + (S \ T).card := by omega
      have h := normp_embP p q T S
      have h' := eq_rpow_inv p hp0 (norm_nonneg _) h
      rw [h']
      apply Real.rpow_le_rpow (by norm_num) _ (by positivity)
      exact_mod_cast h5

theorem gP_ge (q t : ℕ) : (((3 : ℝ) ^ (1 / p) : ℝ) : EReal) ≤ gP p q t :=
  le_sSup ⟨_, three_rpow_mem p q t, rfl⟩

theorem gP_le (t : ℕ) (ht : 2 ≤ t) (hp2 : p ≤ 2) :
    gP p (2 * t) t ≤ (((3 * ((t : ℝ) + 1) / ((t : ℝ) - 1)) ^ (1 / p) : ℝ) : EReal) := by
  have hp0 : 0 < p := by linarith [one_le_p p]
  apply sSup_le
  rintro _ ⟨lam, ⟨n, τA, τB, β, h⟩, rfl⟩
  rw [EReal.coe_le_coe_iff]
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hc0 : 0 ≤ 3 * ((t : ℝ) + 1) / ((t : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  rcases lt_or_ge lam 0 with hl | hl
  · exact le_trans hl.le (Real.rpow_nonneg hc0 _)
  · have hb := bound_p (2 * t) t ht (by omega) hp0 hp2 τA τB lam β h hl
    push_cast at hb
    have e : ((2 : ℝ) * t - t) = t := by ring
    rw [e] at hb
    have htpos : (0 : ℝ) < t := by linarith
    have h5 : (t : ℝ) * (lam ^ p * ((t : ℝ) - 1)) ≤ (t : ℝ) * (3 * ((t : ℝ) + 1)) := by nlinarith
    have h6 := le_of_mul_le_mul_left h5 htpos
    have h7 : lam ^ p ≤ 3 * ((t : ℝ) + 1) / ((t : ℝ) - 1) := by
      rw [le_div_iff₀ (by linarith)]; exact h6
    rw [eq_rpow_inv p hp0 hl rfl]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hl _) h7 (by positivity)

/-- **Open Problem 5.4 on `[1,2]`:** `γ_p = 3^{1/p}` for `1 ≤ p ≤ 2`. -/
theorem gammaP_eq (hp2 : p ≤ 2) : gammaP p = (((3 : ℝ) ^ (1 / p) : ℝ) : EReal) := by
  have hp0 : 0 < p := by linarith [one_le_p p]
  apply le_antisymm
  · rw [← EReal.le_of_forall_lt_iff_le]
    intro z hz
    rw [EReal.coe_lt_coe_iff] at hz
    have hz0 : 0 ≤ z := le_trans (Real.rpow_nonneg (by norm_num) _) hz.le
    have hzp : 3 < z ^ p := by
      have := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hz hp0
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp0.ne', Real.rpow_one] at this
    set ε := z ^ p - 3 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε)
    set t := N + 2 with htdef
    have ht : 2 ≤ t := by omega
    have htR : (t : ℝ) = N + 2 := by rw [htdef]; push_cast; ring
    calc gammaP p ≤ gP p (2 * t) t := by
          unfold gammaP
          exact le_trans (iInf_le _ (2 * t)) (le_trans (iInf_le _ t) (iInf_le _ (by omega)))
      _ ≤ (((3 * ((t : ℝ) + 1) / ((t : ℝ) - 1)) ^ (1 / p) : ℝ) : EReal) := gP_le p t ht hp2
      _ ≤ (z : EReal) := by
          rw [EReal.coe_le_coe_iff]
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          have hNε : 6 < N * ε := by have := (div_lt_iff₀ hε0).1 hN; linarith
          have hc : 3 * ((t : ℝ) + 1) / ((t : ℝ) - 1) ≤ z ^ p := by
            rw [div_le_iff₀ (by rw [htR]; linarith), htR]
            have : z ^ p = 3 + ε := by rw [hε]; ring
            rw [this]; nlinarith
          have hc0 : 0 ≤ 3 * ((t : ℝ) + 1) / ((t : ℝ) - 1) :=
            div_nonneg (by rw [htR]; linarith) (by rw [htR]; linarith)
          calc (3 * ((t : ℝ) + 1) / ((t : ℝ) - 1)) ^ (1 / p) ≤ (z ^ p) ^ (1 / p) :=
                Real.rpow_le_rpow hc0 hc (by positivity)
            _ = z := by rw [← Real.rpow_mul hz0, mul_one_div_cancel hp0.ne', Real.rpow_one]
  · unfold gammaP
    exact le_iInf fun q => le_iInf fun t => le_iInf fun _ => gP_ge p q t

end

end JG

#print axioms JG.gammaP_eq
#print axioms JG.gamma2_eq
