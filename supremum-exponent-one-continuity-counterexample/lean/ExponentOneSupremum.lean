import Mathlib

open MeasureTheory Set Finset Real

namespace LPW

noncomputable def psi (y : ℝ) : ℝ := max 0 (1 - |y|)

noncomputable def phi (n : ℕ) (t u : ℝ) : ℝ := psi ((2:ℝ) ^ n * (t - u))

lemma psi_nonneg (y : ℝ) : 0 ≤ psi y := le_max_left _ _

lemma psi_le_one (y : ℝ) : psi y ≤ 1 := by
  unfold psi; exact max_le (by norm_num) (by linarith [abs_nonneg y])

lemma psi_lip (a b : ℝ) : |psi a - psi b| ≤ |a - b| := by
  unfold psi
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have : (1 - |a|) - (1 - |b|) = |b| - |a| := by ring
  rw [this]
  exact (abs_abs_sub_abs_le_abs_sub b a).trans (by rw [abs_sub_comm])

lemma psi_zero {y : ℝ} (h : 1 ≤ |y|) : psi y = 0 := by
  unfold psi; exact max_eq_left (by linarith)

lemma psi_at_zero : psi 0 = 1 := by simp [psi]

@[fun_prop] lemma continuous_psi : Continuous psi := by
  unfold psi; fun_prop

lemma delta_le (n : ℕ) (s t u : ℝ) :
    |phi n t u - phi n s u| ≤ min 1 ((2:ℝ) ^ n * |t - s|) := by
  refine le_min ?_ ?_
  · exact abs_sub_le_of_nonneg_of_le (psi_nonneg _) (psi_le_one _) (psi_nonneg _) (psi_le_one _)
  · refine (psi_lip _ _).trans (le_of_eq ?_)
    rw [show (2:ℝ) ^ n * (t - u) - (2:ℝ) ^ n * (s - u) = (2:ℝ) ^ n * (t - s) by ring,
      abs_mul, abs_of_pos (by positivity)]

lemma delta_zero (n : ℕ) (s t u : ℝ)
    (hu : u ∉ Metric.ball s ((2:ℝ) ^ n)⁻¹ ∪ Metric.ball t ((2:ℝ) ^ n)⁻¹) :
    phi n t u - phi n s u = 0 := by
  simp only [mem_union, Metric.mem_ball, not_or, not_lt, Real.dist_eq] at hu
  have h2 : (0:ℝ) < 2 ^ n := by positivity
  have key : ∀ v, ((2:ℝ) ^ n)⁻¹ ≤ |u - v| → psi ((2:ℝ) ^ n * (v - u)) = 0 := by
    intro v hv
    apply psi_zero
    rw [abs_mul, abs_of_pos h2, abs_sub_comm]
    calc (1:ℝ) = 2 ^ n * (2 ^ n)⁻¹ := by field_simp
      _ ≤ 2 ^ n * |u - v| := by gcongr
  unfold phi; rw [key t hu.2, key s hu.1]; ring

/-- One tent increment: `∫_{1/2}^1 |Δ_n|^β ≤ min(1, 2^n h)^β · 4 · 2^{-n}`. -/
lemma integral_delta (n : ℕ) (s t : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∫ u in Icc (1/2:ℝ) 1, |phi n t u - phi n s u| ^ β
      ≤ (min 1 ((2:ℝ) ^ n * |t - s|)) ^ β * (4 * ((2:ℝ) ^ n)⁻¹) := by
  set c := min 1 ((2:ℝ) ^ n * |t - s|)
  set r := ((2:ℝ) ^ n)⁻¹
  set B := Metric.ball s r ∪ Metric.ball t r
  have hc : 0 ≤ c := le_min (by norm_num) (by positivity)
  have hr : 0 < r := by positivity
  have hB : MeasurableSet B := measurableSet_ball.union measurableSet_ball
  have hpt : ∀ u, |phi n t u - phi n s u| ^ β ≤ B.indicator (fun _ => c ^ β) u := by
    intro u
    by_cases hu : u ∈ B
    · rw [indicator_of_mem hu]
      exact rpow_le_rpow (abs_nonneg _) (delta_le n s t u) hβ.le
    · rw [indicator_of_notMem hu, delta_zero n s t u hu, abs_zero, zero_rpow hβ.ne']
  have hcont : Continuous fun u => |phi n t u - phi n s u| ^ β := by
    unfold phi
    exact (Continuous.abs (by fun_prop)).rpow_const (fun _ => Or.inr hβ.le)
  calc ∫ u in Icc (1/2:ℝ) 1, |phi n t u - phi n s u| ^ β
      ≤ ∫ u in Icc (1/2:ℝ) 1, B.indicator (fun _ => c ^ β) u := by
        refine setIntegral_mono (hcont.integrableOn_Icc) ?_ hpt
        exact (integrableOn_const (measure_Icc_lt_top.ne)).indicator hB
    _ = volume.real (Icc (1/2:ℝ) 1 ∩ B) * c ^ β := by
        rw [setIntegral_indicator hB, setIntegral_const, smul_eq_mul]
    _ ≤ (4 * r) * c ^ β := by
        gcongr
        calc volume.real (Icc (1/2:ℝ) 1 ∩ B) ≤ volume.real B :=
              measureReal_mono inter_subset_right
                (measure_union_lt_top measure_ball_lt_top measure_ball_lt_top).ne
          _ ≤ volume.real (Metric.ball s r) + volume.real (Metric.ball t r) :=
              measureReal_union_le _ _
          _ = 4 * r := by
              simp only [Measure.real, Real.volume_ball, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * r)]
              ring
    _ = c ^ β * (4 * r) := by ring


/-- Pointwise weighted Hölder: `(Σ a)^p ≤ (Σ w)^(p-1) Σ w^(1-p) a^p`. -/
lemma holder_pt (S : Finset ℕ) {p : ℝ} (hp : 1 ≤ p) (w a : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 ≤ a i) :
    (∑ i ∈ S, a i) ^ p ≤ (∑ i ∈ S, w i) ^ (p - 1) * ∑ i ∈ S, w i ^ (1 - p) * a i ^ p := by
  have hp0 : 0 < p := by linarith
  have H := inner_le_weight_mul_Lp_of_nonneg S hp w (fun i => a i / w i) (fun i => (hw i).le)
    (fun i => div_nonneg (ha i) (hw i).le)
  have e1 : ∀ i ∈ S, w i * (a i / w i) = a i := fun i _ => by
    field_simp [(hw i).ne']
  have e2 : ∀ i ∈ S, w i * (a i / w i) ^ p = w i ^ (1 - p) * a i ^ p := fun i _ => by
    rw [div_rpow (ha i) (hw i).le, rpow_sub (hw i), rpow_one]
    field_simp [(rpow_pos_of_pos (hw i) p).ne']
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at H
  have hW : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg fun i _ => (hw i).le
  have hT : 0 ≤ ∑ i ∈ S, w i ^ (1 - p) * a i ^ p := Finset.sum_nonneg fun i _ =>
    mul_nonneg (rpow_nonneg (hw i).le _) (rpow_nonneg (ha i) _)
  have := rpow_le_rpow (Finset.sum_nonneg fun i _ => ha i) H hp0.le
  rw [mul_rpow (rpow_nonneg hW _) (rpow_nonneg hT _), ← rpow_mul hW, ← rpow_mul hT,
    inv_mul_cancel₀ hp0.ne', rpow_one] at this
  convert this using 3
  field_simp

/-- Two-sided geometric sum. -/
lemma geom_dist (S : Finset ℕ) (m : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∑ n ∈ S, ρ ^ (Nat.dist n m) ≤ 2 / (1 - ρ) := by
  obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range S
  have hg : ∀ K, ∑ j ∈ range K, ρ ^ j ≤ 1 / (1 - ρ) := fun K => by
    rw [geom_sum_eq h1.ne, show (ρ ^ K - 1) / (ρ - 1) = (1 - ρ ^ K) / (1 - ρ) by
      rw [← neg_div_neg_eq]; ring_nf]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 K]) (by linarith)
  calc ∑ n ∈ S, ρ ^ (Nat.dist n m) ≤ ∑ n ∈ range M, ρ ^ (Nat.dist n m) :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun _ _ _ => pow_nonneg h0 _)
    _ = ∑ n ∈ (range M).filter (· ≤ m), ρ ^ (Nat.dist n m)
          + ∑ n ∈ (range M).filter (fun n => ¬ n ≤ m), ρ ^ (Nat.dist n m) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ 1 / (1 - ρ) + 1 / (1 - ρ) := by
        gcongr
        · calc ∑ n ∈ (range M).filter (· ≤ m), ρ ^ (Nat.dist n m)
              ≤ ∑ n ∈ range (m + 1), ρ ^ (m - n) := by
                calc ∑ n ∈ (range M).filter (· ≤ m), ρ ^ (Nat.dist n m)
                    = ∑ n ∈ (range M).filter (· ≤ m), ρ ^ (m - n) := by
                      refine Finset.sum_congr rfl fun n hn => ?_
                      simp only [mem_filter] at hn
                      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le_right hn.2]
                  _ ≤ ∑ n ∈ range (m + 1), ρ ^ (m - n) := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
                        (fun _ _ _ => pow_nonneg h0 _)
                      simp only [mem_filter, Finset.mem_range] at hn ⊢; omega
            _ = ∑ j ∈ range (m + 1), ρ ^ j := Finset.sum_range_reflect (fun j => ρ ^ j) (m + 1)
            _ ≤ 1 / (1 - ρ) := hg _
        · calc ∑ n ∈ (range M).filter (fun n => ¬ n ≤ m), ρ ^ (Nat.dist n m)
              ≤ ∑ j ∈ range M, ρ ^ j := by
                calc ∑ n ∈ (range M).filter (fun n => ¬ n ≤ m), ρ ^ (Nat.dist n m)
                    ≤ ∑ n ∈ (range M).map (addLeftEmbedding m), ρ ^ (Nat.dist n m) := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
                        (fun _ _ _ => pow_nonneg h0 _)
                      simp only [mem_filter, Finset.mem_range] at hn
                      simp only [mem_map, Finset.mem_range, addLeftEmbedding_apply]
                      exact ⟨n - m, by omega, by omega⟩
                  _ = ∑ j ∈ range M, ρ ^ j := by
                      rw [Finset.sum_map]
                      refine Finset.sum_congr rfl fun j _ => ?_
                      simp [Nat.dist, addLeftEmbedding_apply]
            _ ≤ 1 / (1 - ρ) := hg _
    _ = 2 / (1 - ρ) := by ring


lemma two_rpow_mono {a b : ℝ} (h : a ≤ b) : (2:ℝ) ^ a ≤ (2:ℝ) ^ b :=
  rpow_le_rpow_of_exponent_le (by norm_num) h

lemma two_pow_eq (n : ℕ) : (2:ℝ) ^ n = (2:ℝ) ^ (n:ℝ) := (rpow_natCast 2 n).symm

/-- The per-scale bound after weighting. -/
lemma term_bound {β h : ℝ} (hβ : 1 < β) (hh : 0 < h) (m n : ℕ)
    (hm1 : h ≤ (2:ℝ) ^ (-(m:ℝ))) (hm2 : (2:ℝ) ^ (-(m:ℝ)) ≤ 2 * h) :
    ((2:ℝ) ^ (-(1 / (2 * β) * (Nat.dist n m : ℝ)))) ^ (1 - β)
        * ((min 1 ((2:ℝ) ^ n * h)) ^ β * (4 * ((2:ℝ) ^ n)⁻¹))
      ≤ 8 * h * (2:ℝ) ^ (-(min (β - 1) 1 / 2 * (Nat.dist n m : ℝ))) := by
  set θ := 1 / (2 * β) with hθ
  set δ := min (β - 1) 1 / 2 with hδ
  set k : ℝ := (Nat.dist n m : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hβ0 : 0 < β := by linarith
  have two : (0:ℝ) < 2 := by norm_num
  have hw : ((2:ℝ) ^ (-(θ * k))) ^ (1 - β) = (2:ℝ) ^ (θ * (β - 1) * k) := by
    rw [← rpow_mul two.le]; ring_nf
  rw [hw, two_pow_eq n, ← rpow_neg two.le]
  have hδ1 : δ ≤ (β - 1) / 2 := by
    rw [hδ]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδ]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hθβ : θ * β = 1 / 2 := by rw [hθ]; field_simp
  rcases le_or_gt n m with hnm | hnm
  · -- small scales
    have hkk : k = (m:ℝ) - n := by
      rw [hk, Nat.dist_comm, Nat.dist_eq_sub_of_le_right hnm, Nat.cast_sub hnm]
    set x := (2:ℝ) ^ (n:ℝ) * h with hx
    have hx0 : 0 < x := by positivity
    have hxk : x ≤ (2:ℝ) ^ (-k) := by
      calc x ≤ (2:ℝ) ^ (n:ℝ) * (2:ℝ) ^ (-(m:ℝ)) := by rw [hx]; gcongr
        _ = (2:ℝ) ^ (-k) := by rw [← rpow_add two, hkk]; ring_nf
    have hc : (min 1 x) ^ β ≤ x * x ^ (β - 1) := by
      rw [← rpow_one_add' hx0.le (by linarith)]
      rw [show 1 + (β - 1) = β by ring]
      exact rpow_le_rpow (le_min (by norm_num) hx0.le) (min_le_right _ _) hβ0.le
    have hx1 : x ^ (β - 1) ≤ (2:ℝ) ^ (-k * (β - 1)) := by
      rw [rpow_mul two.le]; exact rpow_le_rpow hx0.le hxk (by linarith)
    have hxn : x * (2:ℝ) ^ (-(n:ℝ)) = h := by
      rw [hx, mul_comm ((2:ℝ) ^ (n:ℝ)), mul_assoc, ← rpow_add two]; simp
    have hexp : θ * (β - 1) * k + -k * (β - 1) ≤ -(δ * k) := by
      have : θ * (β - 1) * k + -k * (β - 1) = -((β - 1) * k) + (θ * β) * k - θ * k := by ring
      rw [this, hθβ]
      have h0 : 0 ≤ (θ - 1 + β / 2) * β := by nlinarith [hθβ, sq_nonneg (β - 1)]
      have h1 : 0 ≤ θ - 1 + β / 2 := (mul_nonneg_iff_of_pos_right hβ0).mp h0
      have h2 : δ ≤ β - 3 / 2 + θ := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 hk0]
    calc (2:ℝ) ^ (θ * (β - 1) * k) * ((min 1 x) ^ β * (4 * (2:ℝ) ^ (-(n:ℝ))))
        ≤ (2:ℝ) ^ (θ * (β - 1) * k) * ((x * (2:ℝ) ^ (-k * (β - 1))) * (4 * (2:ℝ) ^ (-(n:ℝ)))) := by
          gcongr
          exact hc.trans (mul_le_mul_of_nonneg_left hx1 hx0.le)
      _ = 4 * (x * (2:ℝ) ^ (-(n:ℝ))) * ((2:ℝ) ^ (θ * (β - 1) * k) * (2:ℝ) ^ (-k * (β - 1))) := by ring
      _ = 4 * h * (2:ℝ) ^ (θ * (β - 1) * k + -k * (β - 1)) := by rw [hxn, ← rpow_add two]
      _ ≤ 4 * h * (2:ℝ) ^ (-(δ * k)) := mul_le_mul_of_nonneg_left (two_rpow_mono hexp) (by positivity)
      _ ≤ 8 * h * (2:ℝ) ^ (-(δ * k)) := by gcongr; norm_num
  · -- large scales
    have hkk : k = (n:ℝ) - m := by
      rw [hk, Nat.dist_eq_sub_of_le_right hnm.le, Nat.cast_sub hnm.le]
    have hc : (min 1 ((2:ℝ) ^ (n:ℝ) * h)) ^ β ≤ 1 :=
      rpow_le_one (le_min (by norm_num) (by positivity)) (min_le_left _ _) hβ0.le
    have hn : (2:ℝ) ^ (-(n:ℝ)) ≤ 2 * h * (2:ℝ) ^ (-k) := by
      calc (2:ℝ) ^ (-(n:ℝ)) = (2:ℝ) ^ (-(m:ℝ)) * (2:ℝ) ^ (-k) := by
            rw [← rpow_add two, hkk]; ring_nf
        _ ≤ 2 * h * (2:ℝ) ^ (-k) := by gcongr
    have hexp : θ * (β - 1) * k + -k ≤ -(δ * k) := by
      have : θ * (β - 1) * k + -k = (θ * β) * k - θ * k - k := by ring
      rw [this, hθβ]
      have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
      nlinarith [mul_nonneg hθ0 hk0, mul_le_mul_of_nonneg_right hδ2 hk0]
    calc (2:ℝ) ^ (θ * (β - 1) * k) * ((min 1 ((2:ℝ) ^ (n:ℝ) * h)) ^ β * (4 * (2:ℝ) ^ (-(n:ℝ))))
        ≤ (2:ℝ) ^ (θ * (β - 1) * k) * (1 * (4 * (2 * h * (2:ℝ) ^ (-k)))) := by
          gcongr
      _ = 8 * h * ((2:ℝ) ^ (θ * (β - 1) * k) * (2:ℝ) ^ (-k)) := by ring
      _ = 8 * h * (2:ℝ) ^ (θ * (β - 1) * k + -k) := by rw [← rpow_add two]
      _ ≤ 8 * h * (2:ℝ) ^ (-(δ * k)) := mul_le_mul_of_nonneg_left (two_rpow_mono hexp) (by positivity)


lemma cont_delta (n : ℕ) (s t : ℝ) {β : ℝ} (hβ : 0 < β) :
    Continuous fun u => |phi n t u - phi n s u| ^ β := by
  unfold phi
  exact (Continuous.abs (by fun_prop)).rpow_const (fun _ => Or.inr hβ.le)

/-- The constant `C_β`. -/
noncomputable def C (β : ℝ) : ℝ :=
  (2 / (1 - (2:ℝ) ^ (-(1 / (2 * β))))) ^ (β - 1) *
    (8 * (2 / (1 - (2:ℝ) ^ (-(min (β - 1) 1 / 2)))))

lemma rpow_dist_eq (c : ℝ) (d : ℕ) : (2:ℝ) ^ (-(c * (d:ℝ))) = ((2:ℝ) ^ (-c)) ^ d := by
  rw [← rpow_natCast, ← rpow_mul (by norm_num)]; ring_nf

lemma ratio_lt {c : ℝ} (hc : 0 < c) : (2:ℝ) ^ (-c) < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-- **Increment bound**: for any finite set of scales,
`∫_{1/2}^1 |Σ_n (φ_n(t,u) - φ_n(s,u))|^β du ≤ C_β |t - s|`, uniformly in the set of scales. -/
theorem increment (S : Finset ℕ) {β : ℝ} (hβ : 1 < β) {s t : ℝ} (hst : |t - s| ≤ 1) :
    ∫ u in Icc (1/2:ℝ) 1, |∑ n ∈ S, (phi n t u - phi n s u)| ^ β ≤ C β * |t - s| := by
  have hβ0 : 0 < β := by linarith
  set θ := 1 / (2 * β) with hθ
  set δ := min (β - 1) 1 / 2 with hδ
  have hθ0 : 0 < θ := by positivity
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos (lt_min (by linarith) one_pos) two_pos
  set ρθ := (2:ℝ) ^ (-θ)
  set ρδ := (2:ℝ) ^ (-δ)
  have hρθ : ρθ < 1 := ratio_lt hθ0
  have hρδ : ρδ < 1 := ratio_lt hδ0
  have hρθ0 : 0 ≤ ρθ := by positivity
  have hρδ0 : 0 ≤ ρδ := by positivity
  set W0 := 2 / (1 - ρθ)
  have hW0 : 0 ≤ W0 := div_nonneg (by norm_num) (by linarith)
  rcases eq_or_lt_of_le (abs_nonneg (t - s)) with h0 | hpos
  · -- s = t
    have : t = s := by have := h0.symm; rwa [abs_eq_zero, sub_eq_zero] at this
    subst this
    simp [zero_rpow hβ0.ne']
  set h := |t - s| with hh
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (one_le_one_div hpos hst) (by norm_num : (1:ℝ) < 2)
  have two : (0:ℝ) < 2 := by norm_num
  have hm1' : h ≤ (2:ℝ) ^ (-(m:ℝ)) := by
    rw [rpow_neg two.le, rpow_natCast, ← one_div]
    rw [le_one_div hpos (by positivity)]; exact hm1
  have hm2' : (2:ℝ) ^ (-(m:ℝ)) ≤ 2 * h := by
    rw [rpow_neg two.le, rpow_natCast, pow_succ] at *
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    rw [one_div_lt hpos (by positivity)] at hm2
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 2 ^ m * 2)).mp hm2
    nlinarith
  set w : ℕ → ℝ := fun n => (2:ℝ) ^ (-(θ * (Nat.dist n m : ℝ)))
  have hw : ∀ n, 0 < w n := fun n => by positivity
  have hW : ∑ n ∈ S, w n ≤ W0 := by
    simp only [w, rpow_dist_eq]; exact geom_dist S m hρθ0 hρθ
  have hpt : ∀ u, |∑ n ∈ S, (phi n t u - phi n s u)| ^ β ≤
      W0 ^ (β - 1) * ∑ n ∈ S, w n ^ (1 - β) * |phi n t u - phi n s u| ^ β := by
    intro u
    calc |∑ n ∈ S, (phi n t u - phi n s u)| ^ β
        ≤ (∑ n ∈ S, |phi n t u - phi n s u|) ^ β :=
          rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hβ0.le
      _ ≤ (∑ n ∈ S, w n) ^ (β - 1) * ∑ n ∈ S, w n ^ (1 - β) * |phi n t u - phi n s u| ^ β :=
          holder_pt S hβ.le w _ hw (fun _ => abs_nonneg _)
      _ ≤ W0 ^ (β - 1) * ∑ n ∈ S, w n ^ (1 - β) * |phi n t u - phi n s u| ^ β := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun n _ =>
              mul_nonneg (rpow_nonneg (hw n).le _) (rpow_nonneg (abs_nonneg _) _))
          exact rpow_le_rpow (Finset.sum_nonneg fun n _ => (hw n).le) hW (by linarith)
  have hint : ∀ n ∈ S, IntegrableOn (fun u => w n ^ (1 - β) * |phi n t u - phi n s u| ^ β)
      (Icc (1/2:ℝ) 1) := fun n _ =>
    ((continuous_const.mul (cont_delta n s t hβ0))).integrableOn_Icc
  calc ∫ u in Icc (1/2:ℝ) 1, |∑ n ∈ S, (phi n t u - phi n s u)| ^ β
      ≤ ∫ u in Icc (1/2:ℝ) 1, W0 ^ (β - 1) *
          ∑ n ∈ S, w n ^ (1 - β) * |phi n t u - phi n s u| ^ β := by
        refine setIntegral_mono ?_ ?_ hpt
        · exact (Continuous.rpow_const (continuous_abs.comp (continuous_finsetSum _
            fun n _ => by unfold phi; fun_prop)) (fun _ => Or.inr hβ0.le)).integrableOn_Icc
        · exact (continuous_const.mul (continuous_finsetSum _ fun n _ =>
            continuous_const.mul (cont_delta n s t hβ0))).integrableOn_Icc
    _ = W0 ^ (β - 1) * ∑ n ∈ S, w n ^ (1 - β) *
          ∫ u in Icc (1/2:ℝ) 1, |phi n t u - phi n s u| ^ β := by
        rw [integral_const_mul, integral_finsetSum _ hint]
        congr 1; refine Finset.sum_congr rfl fun n _ => ?_
        rw [integral_const_mul]
    _ ≤ W0 ^ (β - 1) * ∑ n ∈ S, 8 * h * ρδ ^ (Nat.dist n m) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) (rpow_nonneg hW0 _)
        calc w n ^ (1 - β) * ∫ u in Icc (1/2:ℝ) 1, |phi n t u - phi n s u| ^ β
            ≤ w n ^ (1 - β) * ((min 1 ((2:ℝ) ^ n * h)) ^ β * (4 * ((2:ℝ) ^ n)⁻¹)) :=
              mul_le_mul_of_nonneg_left (integral_delta n s t hβ0) (rpow_nonneg (hw n).le _)
          _ ≤ 8 * h * (2:ℝ) ^ (-(δ * (Nat.dist n m : ℝ))) :=
              term_bound hβ hpos m n hm1' hm2'
          _ = 8 * h * ρδ ^ (Nat.dist n m) := by rw [rpow_dist_eq]
    _ = W0 ^ (β - 1) * (8 * h) * ∑ n ∈ S, ρδ ^ (Nat.dist n m) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ W0 ^ (β - 1) * (8 * h) * (2 / (1 - ρδ)) := by
        gcongr; exact geom_dist S m hρδ0 hρδ
    _ = C β * h := by simp only [C, W0, ρθ, ρδ, θ, δ]; ring


/-! ### The process on the explicit probability space `Ω = [1/2,1] × {±1}` (uniform).

An outcome is `(u, ξ)`: `U = u` is the random centre, uniform on `[1/2,1]`, and `ξ` is the
sign. For this uniform probability measure, `E f = ∫_{1/2}^1 (f(+1,u) + f(-1,u)) du`. -/

/-- Expectation on `Ω = [1/2,1] × {±1}` with the uniform probability measure. -/
noncomputable def E (f : Bool → ℝ → ℝ) : ℝ :=
  ∫ u in Icc (1/2:ℝ) 1, (f true u + f false u)

noncomputable def sgn (ξ : Bool) : ℝ := if ξ then 1 else -1

/-- `X^ε_t(u, ξ) = ξ · ε · Σ_{n=1}^{N} φ_n(t)`, tents of half-width `2^{-n}` centred at `u`. -/
noncomputable def X (ε : ℝ) (N : ℕ) (t : ℝ) (ξ : Bool) (u : ℝ) : ℝ :=
  sgn ξ * ε * ∑ n ∈ Icc 1 N, phi n t u

lemma E_one : E (fun _ _ => 1) = 1 := by
  simp only [E, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
  rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num

/-- The process is centred. -/
lemma centred (ε : ℝ) (N : ℕ) (t : ℝ) : E (X ε N t) = 0 := by
  simp [E, X, sgn]

/-- At the fixed point `t₀ = 0` the process vanishes identically. -/
lemma fixed_zero (ε : ℝ) (N : ℕ) (ξ : Bool) {u : ℝ} (hu : u ∈ Icc (1/2:ℝ) 1) :
    X ε N 0 ξ u = 0 := by
  have : ∀ n ∈ Finset.Icc 1 N, phi n 0 u = 0 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    apply psi_zero
    rw [abs_mul, abs_of_pos (by positivity), zero_sub, abs_neg, abs_of_pos (by linarith [hu.1])]
    have : (2:ℝ) ≤ 2 ^ n := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn.1
    nlinarith [hu.1]
  simp [X, Finset.sum_eq_zero this]

lemma second_moment_zero (ε : ℝ) (N : ℕ) : E (fun ξ u => X ε N 0 ξ u ^ 2) = 0 := by
  unfold E
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ)) (fun u hu => by
    simp [fixed_zero ε N _ hu])]
  simp

/-- The supremum over `[0,1]` is at least `εN` (attained at `t = U`). -/
lemma sup_large {ε : ℝ} (hε : 0 < ε) (ξ : Bool) {u : ℝ} (hu : u ∈ Icc (1/2:ℝ) 1) :
    ∃ t ∈ Icc (0:ℝ) 1, 1 ≤ |X ε ⌈1 / ε⌉₊ t ξ u| := by
  refine ⟨u, ⟨by linarith [hu.1], hu.2⟩, ?_⟩
  have h1 : ∀ n ∈ Finset.Icc 1 ⌈1 / ε⌉₊, phi n u u = 1 := fun n _ => by simp [phi, psi_at_zero]
  rw [X, Finset.sum_congr rfl h1]
  simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
  have hs : |sgn ξ| = 1 := by cases ξ <;> simp [sgn]
  rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hε, abs_of_nonneg (Nat.cast_nonneg _)]
  calc (1:ℝ) = ε * (1 / ε) := by field_simp
    _ ≤ ε * ⌈1 / ε⌉₊ := by gcongr; exact Nat.le_ceil _

/-- Increment bound for the process: `E|X_t - X_s|^β ≤ 2 C_β ε^β |t - s|`. -/
lemma process_increment {β ε : ℝ} (hβ : 1 < β) (hε : 0 < ε) (N : ℕ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    E (fun ξ u => |X ε N t ξ u - X ε N s ξ u| ^ β) ≤ 2 * C β * ε ^ β * |t - s| := by
  have hβ0 : 0 < β := by linarith
  have key : ∀ ξ u, |X ε N t ξ u - X ε N s ξ u| ^ β =
      ε ^ β * |∑ n ∈ Icc 1 N, (phi n t u - phi n s u)| ^ β := by
    intro ξ u
    have hsg : |sgn ξ| = 1 := by cases ξ <;> simp [sgn]
    rw [X, X, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_mul, hsg, one_mul,
      abs_of_pos hε, mul_rpow hε.le (abs_nonneg _)]
  have hst : |t - s| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  unfold E
  simp only [key]
  rw [show (fun u => ε ^ β * |∑ n ∈ Icc 1 N, (phi n t u - phi n s u)| ^ β +
      ε ^ β * |∑ n ∈ Icc 1 N, (phi n t u - phi n s u)| ^ β) =
      fun u => (2 * ε ^ β) * |∑ n ∈ Icc 1 N, (phi n t u - phi n s u)| ^ β by
    funext u; ring]
  rw [integral_const_mul]
  calc 2 * ε ^ β * ∫ u in Icc (1/2:ℝ) 1, |∑ n ∈ Icc 1 N, (phi n t u - phi n s u)| ^ β
      ≤ 2 * ε ^ β * (C β * |t - s|) := by
        gcongr; exact increment _ hβ hst
    _ = 2 * C β * ε ^ β * |t - s| := by ring

/-- **Main theorem** (Li–Pillai–Wolpert conjecture, intended reading, for every `β > 1`).
On `T = [0,1]`, for each `ε > 0` the process `X^ε` on the explicit probability space
`Ω = [1/2,1] × {±1}` is centred, vanishes at `t₀ = 0` (so `E (X^ε_{t₀})² = 0`), satisfies
`E|X^ε_t - X^ε_s|^β ≤ B_ε |t - s|` with `B_ε = K ε^β → 0`, and yet
`sup_{t ∈ [0,1]} |X^ε_t| ≥ 1` at every outcome. -/
theorem main {β : ℝ} (hβ : 1 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε →
      (∀ t, E (X ε ⌈1 / ε⌉₊ t) = 0) ∧
      E (fun ξ u => X ε ⌈1 / ε⌉₊ 0 ξ u ^ 2) = 0 ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        E (fun ξ u => |X ε ⌈1 / ε⌉₊ t ξ u - X ε ⌈1 / ε⌉₊ s ξ u| ^ β) ≤ K * ε ^ β * |t - s|) ∧
      (∀ ξ, ∀ u ∈ Icc (1/2:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, 1 ≤ |X ε ⌈1 / ε⌉₊ t ξ u|) := by
  have hβ0 : 0 < β := by linarith
  have hC : 0 < C β := by
    have h1 : (2:ℝ) ^ (-(1 / (2 * β))) < 1 := ratio_lt (by positivity)
    have h2 : (2:ℝ) ^ (-(min (β - 1) 1 / 2)) < 1 :=
      ratio_lt (div_pos (lt_min (by linarith) one_pos) two_pos)
    unfold C
    apply mul_pos
    · exact rpow_pos_of_pos (div_pos two_pos (by linarith)) _
    · exact mul_pos (by norm_num) (div_pos two_pos (by linarith))
  refine ⟨2 * C β, by positivity, fun ε hε => ⟨fun t => centred _ _ t,
    second_moment_zero _ _, fun s hs t ht => process_increment hβ hε _ hs ht,
    fun ξ u hu => sup_large hε ξ hu⟩⟩

/-- With `B_ε = K ε^β`, the constant tends to zero. -/
lemma B_tendsto {β K : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun ε : ℝ => K * ε ^ β) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have : Filter.Tendsto (fun ε : ℝ => ε ^ β) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := (continuousAt_id.rpow_const (Or.inr hβ.le) : ContinuousAt (fun ε : ℝ => ε ^ β) 0)
    simpa [zero_rpow hβ.ne'] using h.tendsto.mono_left nhdsWithin_le_nhds
  simpa using this.const_mul K


/-! ### The case `β ≤ 1`: the conclusion holds (dyadic version). -/

/-- Subadditivity chain: `|f j - f 0|^β ≤ Σ_{l<j} |f(l+1) - f l|^β` for `0 < β ≤ 1`. -/
lemma chain_le (f : ℕ → ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (j : ℕ) :
    |f j - f 0| ^ β ≤ ∑ l ∈ range j, |f (l + 1) - f l| ^ β := by
  induction j with
  | zero => simp [zero_rpow hβ0.ne']
  | succ j ih =>
    rw [Finset.sum_range_succ]
    calc |f (j + 1) - f 0| ^ β ≤ (|f (j + 1) - f j| + |f j - f 0|) ^ β := by
          refine rpow_le_rpow (abs_nonneg _) ?_ hβ0.le
          calc |f (j + 1) - f 0| = |(f (j + 1) - f j) + (f j - f 0)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
      _ ≤ |f (j + 1) - f j| ^ β + |f j - f 0| ^ β :=
          rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hβ0.le hβ1
      _ ≤ _ := by linarith

/-- **β ≤ 1.** Let `X` be any process on `[0,1]` over a probability space with
`E|X_t - X_s|^β ≤ B |t - s|`, `0 < β ≤ 1`. Then at every dyadic level `K` a single random
variable `S` dominates `|X_t - X_0|^β` at all points `t = l/2^K` and has `E S ≤ B`; hence
`P(max_{l ≤ 2^K} |X_{l/2^K} - X_0| ≥ δ) ≤ B / δ^β`, uniformly in `K`. -/
theorem small_beta {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) {β B : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hint : ∀ s t, Integrable (fun ω => |X t ω - X s ω| ^ β) μ)
    (hinc : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ∫ ω, |X t ω - X s ω| ^ β ∂μ ≤ B * |t - s|)
    (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | ∃ l : ℕ, l ≤ 2 ^ K ∧ δ ≤ |X ((l:ℝ) / 2 ^ K) ω - X 0 ω|} ≤ B / δ ^ β := by
  set a : ℕ → ℝ := fun l => (l:ℝ) / 2 ^ K
  set S : Ω → ℝ := fun ω => ∑ l ∈ range (2 ^ K), |X (a (l + 1)) ω - X (a l) ω| ^ β
  have hpos : (0:ℝ) < 2 ^ K := by positivity
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Finset.sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _
  have hSint : Integrable S μ := integrable_finsetSum _ fun l _ => hint _ _
  have hES : ∫ ω, S ω ∂μ ≤ B := by
    rw [integral_finsetSum _ fun l _ => hint _ _]
    calc ∑ l ∈ range (2 ^ K), ∫ ω, |X (a (l + 1)) ω - X (a l) ω| ^ β ∂μ
        ≤ ∑ l ∈ range (2 ^ K), B * |a (l + 1) - a l| := by
          refine Finset.sum_le_sum fun l hl => hinc _ ?_ _ ?_
          all_goals
            simp only [Finset.mem_range] at hl
            refine ⟨by positivity, ?_⟩
            rw [div_le_one hpos]
            exact_mod_cast (by omega : _ ≤ 2 ^ K)
      _ = ∑ l ∈ range (2 ^ K), B * (1 / 2 ^ K) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1
          simp only [a]; push_cast
          rw [show ((l:ℝ) + 1) / 2 ^ K - l / 2 ^ K = 1 / 2 ^ K by field_simp; ring]
          exact abs_of_pos (by positivity)
      _ = B := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
  have hsub : {ω | ∃ l : ℕ, l ≤ 2 ^ K ∧ δ ≤ |X ((l:ℝ) / 2 ^ K) ω - X 0 ω|} ⊆ {ω | δ ^ β ≤ S ω} := by
    rintro ω ⟨l, hl, hδl⟩
    have h0 : a 0 = 0 := by simp [a]
    have hc := chain_le (fun l => X (a l) ω) hβ0 hβ1 l
    simp only [h0] at hc
    have hmono : ∑ i ∈ range l, |X (a (i + 1)) ω - X (a i) ω| ^ β ≤ S ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hl)
        (fun _ _ _ => rpow_nonneg (abs_nonneg _) _)
    exact (rpow_le_rpow hδ.le hδl hβ0.le).trans (hc.trans hmono)
  have hδβ : 0 < δ ^ β := rpow_pos_of_pos hδ _
  have hM := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hS0) hSint (δ ^ β)
  calc μ.real {ω | ∃ l : ℕ, l ≤ 2 ^ K ∧ δ ≤ |X ((l:ℝ) / 2 ^ K) ω - X 0 ω|}
      ≤ μ.real {ω | δ ^ β ≤ S ω} := measureReal_mono hsub
    _ ≤ B / δ ^ β := by
        rw [le_div_iff₀ hδβ, mul_comm]; exact hM.trans hES

end LPW
