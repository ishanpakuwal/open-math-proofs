import Mathlib

/-!
# A strictly convex set in Hilbert space whose projections to `ℝⁿ` are not open

Akemann, Shell and Weaver, "Locally nonconical convexity" (J. Convex Anal. 8 (2001)), ask:
for a closed, bounded, strictly convex subset `Q` of a Hilbert space `X` and a bounded linear
map `T : X → ℝⁿ`, is `T|Q : Q → T(Q)` necessarily open?  The answer is no for every `n ≥ 2`.
-/

open Set Filter Topology
open scoped lp ENNReal

noncomputable section
namespace LNC

/-- Real square-summable sequences indexed by `ℕ`. -/
abbrev H := ℓ²(ℕ, ℝ)

/-- `s n = 2⁻ⁿ`. -/
def s (n : ℕ) : ℝ := (1 / 2) ^ n
lemma s_pos (n) : 0 < s n := by unfold s; positivity
lemma s_le (n) : s n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- The affine function whose positive part is penalised. -/
def h (n : ℕ) (x : H) : ℝ := 2 * s n * x 0 - s n ^ 2 + s n ^ 2 / 4 * (1 - x n) - x 1

/-- The `n`-th term of the defining series (zero for `n < 2`). -/
def term (n : ℕ) (x : H) : ℝ :=
  if 2 ≤ n then s n ^ 6 * x n ^ 2 + s n * (max (h n x) 0) ^ 2 else 0

def G (x : H) : ℝ := x 0 ^ 2 - x 1 + ∑' n, term n x

/-- The set. -/
def Q : Set H := {x | ‖x‖ ≤ 2 ∧ G x ≤ 0}

lemma coord_le (x : H) (n) : |x n| ≤ ‖x‖ := by
  simpa using lp.norm_apply_le_norm (p := 2) (by norm_num) x n

lemma cont_coord (n) : Continuous fun x : H => x n :=
  (lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ => ℝ) (p := 2) n).continuous

lemma cont_h (n) : Continuous (h n) := by
  have := cont_coord 0; have := cont_coord 1; have := cont_coord n
  unfold h
  exact (((continuous_const.mul ‹Continuous fun x : H => x 0›).sub continuous_const).add
    (continuous_const.mul (continuous_const.sub ‹Continuous fun x : H => x n›))).sub
    ‹Continuous fun x : H => x 1›

lemma cont_term (n) : Continuous (term n) := by
  have := cont_coord n; have := cont_h n
  unfold term
  split_ifs
  · exact (continuous_const.mul (‹Continuous fun x : H => x n›.pow 2)).add
      (continuous_const.mul ((this.max continuous_const).pow 2))
  · exact continuous_const

lemma term_nonneg (n x) : 0 ≤ term n x := by
  unfold term; have := s_pos n; split_ifs <;> positivity

lemma term_le (n) (x : H) (hx : ‖x‖ ≤ 3) : term n x ≤ 200 * s n := by
  have h0 := abs_le.1 ((coord_le x 0).trans hx)
  have h1 := abs_le.1 ((coord_le x 1).trans hx)
  have hn := abs_le.1 ((coord_le x n).trans hx)
  have sp := s_pos n; have sl := s_le n
  unfold term
  split_ifs
  · have a : x n ^ 2 ≤ 9 := by nlinarith
    have b : s n ^ 6 ≤ s n := by simpa using pow_le_pow_of_le_one sp.le sl (show 1 ≤ 6 by norm_num)
    have c : h n x ≤ 10 := by
      have e1 : s n * x 0 ≤ 3 := by nlinarith
      have e2 : s n ^ 2 ≤ 1 := by nlinarith
      have e3 : s n ^ 2 / 4 * (1 - x n) ≤ 1 := by nlinarith [sq_nonneg (s n)]
      unfold h; nlinarith [sq_nonneg (s n)]
    have d : (max (h n x) 0) ^ 2 ≤ 100 := by
      have : max (h n x) 0 ≤ 10 := max_le c (by norm_num)
      nlinarith [le_max_right (h n x) 0]
    have : s n ^ 6 * x n ^ 2 ≤ s n * 9 := mul_le_mul b a (sq_nonneg _) sp.le
    have : s n * (max (h n x) 0) ^ 2 ≤ s n * 100 := mul_le_mul_of_nonneg_left d sp.le
    linarith
  · positivity

lemma summable_bound : Summable fun n => 200 * s n :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma summable_term (x : H) (hx : ‖x‖ ≤ 3) : Summable fun n => term n x :=
  Summable.of_nonneg_of_le (fun n => term_nonneg n x) (fun n => term_le n x hx) summable_bound

lemma contOn_G : ContinuousOn G (Metric.closedBall 0 3) := by
  unfold G
  refine ContinuousOn.add ((((cont_coord 0).pow 2).sub (cont_coord 1)).continuousOn) ?_
  refine continuousOn_tsum (fun n => (cont_term n).continuousOn) summable_bound ?_
  intro n x hx
  rw [Real.norm_of_nonneg (term_nonneg n x)]
  exact term_le n x (by simpa using hx)

lemma isClosed_Q : IsClosed Q := by
  have : Q = Metric.closedBall 0 2 ∩ (Metric.closedBall 0 3 ∩ G ⁻¹' Iic 0) := by
    ext x; simp only [Q, mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
      mem_preimage, mem_Iic]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by linarith, b⟩
    · rintro ⟨a, -, b⟩; exact ⟨a, b⟩
  rw [this]
  exact Metric.isClosed_closedBall.inter
    (contOn_G.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic)

lemma isBounded_Q : Bornology.IsBounded Q :=
  (Metric.isBounded_closedBall (x := (0 : H)) (r := 2)).subset
    fun x hx => by simpa using (show ‖x‖ ≤ 2 from hx.1)

/-! ### Strict convexity -/

section conv
variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (x y : H)

lemma comb_apply (n) : (a • x + b • y : H) n = a * x n + b * y n := by
  rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul]; rfl

include ha hb hab

lemma h_comb (n) : h n (a • x + b • y) = a * h n x + b * h n y := by
  have : b = 1 - a := by linarith
  subst this
  unfold h; simp only [comb_apply]; ring

lemma sq_comb (u v : ℝ) : (a * u + b * v) ^ 2 = a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := by
  have : b = 1 - a := by linarith
  subst this; ring

lemma pos_comb (u v : ℝ) :
    (max (a * u + b * v) 0) ^ 2 ≤ a * (max u 0) ^ 2 + b * (max v 0) ^ 2 := by
  have h1 : max (a * u + b * v) 0 ≤ a * max u 0 + b * max v 0 := by
    apply max_le
    · nlinarith [le_max_left u 0, le_max_left v 0]
    · have := le_max_right u 0; have := le_max_right v 0; positivity
  have h2 := sq_comb ha hb hab (max u 0) (max v 0)
  have h3 : (max (a * u + b * v) 0) ^ 2 ≤ (a * max u 0 + b * max v 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) h1 2
  nlinarith [mul_pos ha hb, sq_nonneg (max u 0 - max v 0)]

lemma term_comb (n) : term n (a • x + b • y) ≤ a * term n x + b * term n y := by
  unfold term
  split_ifs
  · rw [h_comb ha hb hab, comb_apply, sq_comb ha hb hab]
    have := pos_comb ha hb hab (h n x) (h n y)
    have sp := s_pos n
    have e := mul_le_mul_of_nonneg_left this sp.le
    have : 0 ≤ s n ^ 6 * (a * b * (x n - y n) ^ 2) := by positivity
    nlinarith
  · simp

lemma term_comb_lt (n) (hn : 2 ≤ n) (hne : x n ≠ y n) :
    term n (a • x + b • y) < a * term n x + b * term n y := by
  unfold term
  rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn, h_comb ha hb hab, comb_apply, sq_comb ha hb hab]
  have := pos_comb ha hb hab (h n x) (h n y)
  have sp := s_pos n
  have e := mul_le_mul_of_nonneg_left this sp.le
  have hd : 0 < (x n - y n) ^ 2 := by have := sub_ne_zero.2 hne; positivity
  have : 0 < s n ^ 6 * (a * b * (x n - y n) ^ 2) := by positivity
  nlinarith

lemma G_comb_lt (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) (gx : G x ≤ 0) (gy : G y ≤ 0) (hne : x ≠ y) :
    G (a • x + b • y) < 0 := by
  have hz : ‖a • x + b • y‖ ≤ 3 := by
    calc _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
      _ ≤ 3 := by nlinarith
  have sx := summable_term x (by linarith)
  have sy := summable_term y (by linarith)
  have sz := summable_term _ hz
  have sxy := (sx.mul_left a).add (sy.mul_left b)
  have key : ∑' n, (a * term n x + b * term n y) = a * ∑' n, term n x + b * ∑' n, term n y := by
    rw [(sx.mul_left a).tsum_add (sy.mul_left b), tsum_mul_left, tsum_mul_left]
  have le := sz.tsum_le_tsum (fun n => term_comb ha hb hab x y n) sxy
  rw [key] at le
  have comb : a * G x + b * G y ≤ 0 := by nlinarith
  have q0 := sq_comb ha hb hab (x 0) (y 0)
  by_cases h0 : x 0 = y 0
  · by_cases hn : ∃ n, 2 ≤ n ∧ x n ≠ y n
    · obtain ⟨n, hn, hd⟩ := hn
      have lt := Summable.tsum_lt_tsum (fun n => term_comb ha hb hab x y n)
        (term_comb_lt ha hb hab x y n hn hd) sz sxy
      rw [key] at lt
      have : 0 ≤ a * b * (x 0 - y 0) ^ 2 := by positivity
      unfold G at comb ⊢
      rw [comb_apply, comb_apply, q0]; nlinarith
    · push Not at hn
      -- only coordinate `1` differs
      have h1 : x 1 ≠ y 1 := by
        intro h1; apply hne; ext n
        match n with
        | 0 => exact h0
        | 1 => exact h1
        | n + 2 => exact hn _ (by omega)
      -- compare with the endpoint with the smaller coordinate `1`
      have cmp : ∀ w : H, ‖w‖ ≤ 2 → G w ≤ 0 → w 0 = (a • x + b • y : H) 0 →
          (∀ n, 2 ≤ n → w n = (a • x + b • y : H) n) → w 1 < (a • x + b • y : H) 1 →
          G (a • x + b • y) < 0 := by
        intro w hw gw e0 en e1
        have : ∑' n, term n (a • x + b • y) ≤ ∑' n, term n w := by
          refine sz.tsum_le_tsum (fun n => ?_) (summable_term w (by linarith))
          unfold term
          split_ifs with h2
          · rw [← en n h2]
            have hh : h n (a • x + b • y) ≤ h n w := by
              unfold h; rw [← en n h2, ← e0]; linarith
            have : max (h n (a • x + b • y)) 0 ≤ max (h n w) 0 := max_le_max_right 0 hh
            have := pow_le_pow_left₀ (le_max_right _ _) this 2
            have := mul_le_mul_of_nonneg_left this (s_pos n).le
            linarith
          · exact le_rfl
        unfold G at gw ⊢
        rw [← e0]; linarith
      have hb' : b = 1 - a := by linarith
      rcases lt_or_gt_of_ne h1 with lt | lt
      · refine cmp x hx gx ?_ ?_ ?_
        · rw [comb_apply, ← h0, hb']; ring
        · intro n h2; rw [comb_apply, ← hn n h2, hb']; ring
        · rw [comb_apply, hb']; nlinarith
      · refine cmp y hy gy ?_ ?_ ?_
        · rw [comb_apply, h0, hb']; ring
        · intro n h2; rw [comb_apply, hn n h2, hb']; ring
        · rw [comb_apply, hb']; nlinarith
  · have : 0 < a * b * (x 0 - y 0) ^ 2 := by
      have := sub_ne_zero.2 h0; positivity
    unfold G at comb ⊢
    rw [comb_apply, comb_apply, q0]; nlinarith

end conv

lemma strictConvex_Q : StrictConvex ℝ Q := by
  intro x hx y hy hne a b ha hb hab
  have g := G_comb_lt ha hb hab x y hx.1 hy.1 hx.2 hy.2 hne
  have bl : a • x + b • y ∈ Metric.ball (0 : H) 2 := by
    have := strictConvex_closedBall ℝ (0 : H) 2 (by simpa using hx.1) (by simpa using hy.1)
      hne ha hb hab
    rwa [interior_closedBall _ (by norm_num)] at this
  have bl' : a • x + b • y ∈ Metric.ball (0 : H) 3 := Metric.ball_subset_ball (by norm_num) bl
  have ca : ContinuousAt G (a • x + b • y) :=
    contOn_G.continuousAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds bl')
      Metric.ball_subset_closedBall)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [Metric.isOpen_ball.mem_nhds bl, ca.eventually (gt_mem_nhds g)] with z z1 z2
  exact ⟨by simpa using (Metric.mem_ball.1 z1).le, z2.le⟩

/-! ### The bad points -/

/-- `p n = (2⁻ⁿ, 4⁻ⁿ + 2⁻⁶ⁿ, 0, …, 0, 1, 0, …)` with the `1` in place `n`. -/
def p (n : ℕ) : H :=
  lp.single 2 0 (s n) + lp.single 2 1 (s n ^ 2 + s n ^ 6) + lp.single 2 n (1 : ℝ)

lemma p_apply (n j) : p n j = (if j = 0 then s n else 0) +
    (if j = 1 then s n ^ 2 + s n ^ 6 else 0) + (if j = n then 1 else 0) := by
  simp only [p, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]

lemma s_gap {m n : ℕ} (hne : m ≠ n) : s m ^ 2 / 4 ≤ (s m - s n) ^ 2 := by
  have pm := s_pos m; have pn := s_pos n
  rcases lt_or_gt_of_ne hne with hl | hl
  · have : s n ≤ s m / 2 := by
      have : s n ≤ s (m + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
      rw [s, s] at this; rw [s, s]; rw [pow_succ] at this; linarith
    nlinarith
  · have : s m ≤ s n / 2 := by
      have : s m ≤ s (n + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
      rw [s, s] at this; rw [s, s]; rw [pow_succ] at this; linarith
    nlinarith

lemma G_p (n) (hn : 2 ≤ n) : G (p n) = 0 := by
  have h0 : p n 0 = s n := by rw [p_apply]; simp; omega
  have h1 : p n 1 = s n ^ 2 + s n ^ 6 := by rw [p_apply]; simp; omega
  have : ∑' m, term m (p n) = s n ^ 6 := by
    rw [tsum_eq_single n]
    · have hnn : p n n = 1 := by
        rw [p_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; ring
      have : h n (p n) ≤ 0 := by
        unfold h; rw [h0, h1, hnn]; have := pow_pos (s_pos n) 6; nlinarith
      rw [term, ite_eq_left hn, max_eq_right this, hnn]; ring
    · intro m hm
      rw [term]; split_ifs with h2
      · have hmn : p n m = 0 := by
          rw [p_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hm]; ring
        have : h m (p n) ≤ 0 := by
          unfold h; rw [h0, h1, hmn]; have := pow_pos (s_pos n) 6; nlinarith [s_gap hm]
        rw [max_eq_right this, hmn]; ring
      · rfl
  rw [G, this, h0, h1]; ring

lemma p_mem (n) (hn : 3 ≤ n) : p n ∈ Q := by
  refine ⟨?_, (G_p n (by omega)).le⟩
  have s8 : s n ≤ 1 / 8 := by
    have : s n ≤ s 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    rw [s, s] at this; rw [s]; norm_num at this ⊢; exact this
  have sp := s_pos n
  have e6 : s n ^ 6 ≤ s n := by
    simpa using pow_le_pow_of_le_one sp.le (s_le n) (show 1 ≤ 6 by norm_num)
  have n1 : ‖lp.single (E := fun _ : ℕ => ℝ) 2 0 (s n)‖ = s n := by
    rw [lp.norm_single (by norm_num), Real.norm_of_nonneg sp.le]
  have n2 : ‖lp.single (E := fun _ : ℕ => ℝ) 2 1 (s n ^ 2 + s n ^ 6)‖ = s n ^ 2 + s n ^ 6 := by
    rw [lp.norm_single (by norm_num), Real.norm_of_nonneg (by positivity)]
  have n3 : ‖lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ)‖ = 1 := by
    rw [lp.norm_single (by norm_num)]; simp
  calc ‖p n‖ ≤ _ := norm_add₃_le
    _ ≤ 2 := by rw [n1, n2, n3]; nlinarith

lemma zero_mem : (0 : H) ∈ Q := by
  refine ⟨by simp, ?_⟩
  have : ∀ n, term n (0 : H) = 0 := by
    intro n; rw [term]; split_ifs
    · have : h n 0 ≤ 0 := by
        unfold h; simp; nlinarith [sq_nonneg (s n)]
      rw [max_eq_right this]; simp
    · rfl
  simp [G, this]

/-- Every point of `Q` over the first two coordinates of `p n` is far from `0`. -/
lemma far (n) (hn : 7 ≤ n) (x : H) (hx : x ∈ Q) (h0 : x 0 = s n) (h1 : x 1 = s n ^ 2 + s n ^ 6) :
    1 / 2 < x n := by
  by_contra hle
  push Not at hle
  have sm := summable_term x (by linarith [hx.1])
  have le : term n x ≤ ∑' m, term m x := sm.le_tsum n (fun m _ => term_nonneg m x)
  have g := hx.2
  rw [G, h0, h1] at g
  have t : s n * (max (h n x) 0) ^ 2 ≤ term n x := by
    rw [term, ite_eq_left (by omega)]; have := s_pos n; have : 0 ≤ s n ^ 6 * x n ^ 2 := by positivity
    linarith
  have s8 : s n ≤ 1 / 128 := by
    have : s n ≤ s 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    rw [s, s] at this; rw [s]; norm_num at this ⊢; exact this
  have sp := s_pos n
  have s4 : s n ^ 4 ≤ 1 / 4096 := by
    calc _ ≤ (1 / 8 : ℝ) ^ 4 := pow_le_pow_left₀ sp.le (by linarith) 4
      _ = _ := by norm_num
  have hh : s n ^ 2 / 10 ≤ h n x := by
    have e : s n ^ 6 = s n ^ 2 * s n ^ 4 := by ring
    have : s n ^ 2 * s n ^ 4 ≤ s n ^ 2 * (1 / 4096) :=
      mul_le_mul_of_nonneg_left s4 (sq_nonneg _)
    have : s n ^ 2 / 4 * (1 / 2) ≤ s n ^ 2 / 4 * (1 - x n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    unfold h; rw [h0, h1, e]; nlinarith [sq_nonneg (s n)]
  have : (s n ^ 2 / 10) ^ 2 ≤ (max (h n x) 0) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hh.trans (le_max_left _ _)) 2
  have : s n * (s n ^ 2 / 10) ^ 2 ≤ s n ^ 6 := by nlinarith
  have e : s n * (s n ^ 2 / 10) ^ 2 = s n ^ 5 * (1 / 100) := by ring
  have e' : s n ^ 6 = s n ^ 5 * s n := by ring
  rw [e, e'] at this
  have := le_of_mul_le_mul_left this (pow_pos sp 5)
  linarith

/-! ### The maps -/

/-- The first `m` coordinates. -/
def T (m : ℕ) : H →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : Fin m => lp.evalCLM (𝕜 := ℝ) (E := fun _ : ℕ => ℝ) (p := 2) i

lemma T_apply (m) (x : H) (i : Fin m) : T m x i = x i := rfl

lemma T_surj (m) : Function.Surjective (T m) := by
  intro y
  refine ⟨∑ i : Fin m, lp.single 2 (i : ℕ) (y i), ?_⟩
  ext j
  rw [T_apply, lp.coeFn_sum, Finset.sum_apply]
  simp [lp.single_apply, Pi.single_apply, Fin.val_inj]

lemma s_tendsto : Tendsto s atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma T_p_tendsto (m) : Tendsto (fun n => T m (p n)) atTop (𝓝 0) := by
  have : Tendsto (fun n => (EuclideanSpace.equiv (Fin m) ℝ) (T m (p n))) atTop
      (𝓝 ((EuclideanSpace.equiv (Fin m) ℝ) 0)) := by
    rw [map_zero, tendsto_pi_nhds]
    intro i
    have ev : ∀ᶠ n in atTop, (if (i : ℕ) = 0 then s n else 0) +
        (if (i : ℕ) = 1 then s n ^ 2 + s n ^ 6 else 0) = p n i := by
      filter_upwards [eventually_gt_atTop (i : ℕ)] with n hn
      rw [p_apply, ite_eq_right (c := (i : ℕ) = n) (Nat.ne_of_lt hn), add_zero]
    refine Tendsto.congr' ev ?_
    have t2 : Tendsto (fun n => s n ^ 2 + s n ^ 6) atTop (𝓝 0) := by
      simpa using (s_tendsto.pow 2).add (s_tendsto.pow 6)
    split_ifs
    · omega
    · simpa using s_tendsto
    · simpa using t2
    · simp
  exact (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.isInducing.tendsto_nhds_iff.2 this

/-- Main obstruction: no neighbourhood of `0` in `Q` maps onto a neighbourhood of `0`. -/
lemma not_open (m) (hm : 2 ≤ m) : ¬ IsOpenMap (imageFactorization (T m) Q) := by
  intro ho
  let U : Set Q := {x | ‖(x : H)‖ < 1 / 2}
  have hU : IsOpen U := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have h0 : imageFactorization (T m) Q ⟨0, zero_mem⟩ ∈ imageFactorization (T m) Q '' U :=
    mem_image_of_mem _ (by simp [U])
  let q : ℕ → T m '' Q := fun n => ⟨T m (p (n + 7)), mem_image_of_mem _ (p_mem _ (by omega))⟩
  have ht : Tendsto q atTop (𝓝 (imageFactorization (T m) Q ⟨0, zero_mem⟩)) := by
    rw [tendsto_subtype_rng]
    have := (T_p_tendsto m).comp (tendsto_add_atTop_nat 7)
    simpa [imageFactorization, q, Function.comp_def] using this
  obtain ⟨n, x, hx, e⟩ := (ht.eventually ((ho U hU).mem_nhds h0)).exists
  have e' : T m x = T m (p (n + 7)) := congrArg Subtype.val e
  have c0 : (x : H) 0 = p (n + 7) 0 := congrArg (fun y => y ⟨0, by omega⟩) e'
  have c1 : (x : H) 1 = p (n + 7) 1 := congrArg (fun y => y ⟨1, by omega⟩) e'
  have := far (n + 7) (by omega) x x.2 (by rw [c0, p_apply]; simp) (by rw [c1, p_apply]; simp)
  have := (le_abs_self _).trans (coord_le (x : H) (n + 7))
  have : ‖(x : H)‖ < 1 / 2 := hx
  linarith

/-- The fibre over `0` is a single point. -/
lemma fibre_zero (x : H) (hx : x ∈ Q) (h0 : x 0 = 0) (h1 : x 1 = 0) : x = 0 := by
  have sm := summable_term x (by linarith [hx.1])
  have g := hx.2
  rw [G, h0, h1] at g
  ext n
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | n + 2 =>
    have le : term (n + 2) x ≤ ∑' m, term m x :=
      sm.le_tsum (n + 2) (fun m _ => term_nonneg m x)
    rw [term, ite_eq_left (by omega)] at le
    have sp := s_pos (n + 2)
    have : 0 ≤ s (n + 2) * (max (h (n + 2) x) 0) ^ 2 := by positivity
    have z : s (n + 2) ^ 6 * x (n + 2) ^ 2 ≤ 0 := by linarith
    have : x (n + 2) ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos (pow_pos sp 6) hc
      linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))

/-- `T|Q` does not even have a continuous section. -/
lemma no_section (m) (hm : 2 ≤ m) :
    ¬ ∃ g : T m '' Q → Q, Continuous g ∧ Function.RightInverse g (imageFactorization (T m) Q) := by
  rintro ⟨g, hg, hr⟩
  let z : T m '' Q := ⟨T m 0, mem_image_of_mem _ zero_mem⟩
  let q : ℕ → T m '' Q := fun n => ⟨T m (p (n + 7)), mem_image_of_mem _ (p_mem _ (by omega))⟩
  have ht : Tendsto q atTop (𝓝 z) := by
    rw [tendsto_subtype_rng]
    have := (T_p_tendsto m).comp (tendsto_add_atTop_nat 7)
    simpa [z, q, Function.comp_def] using this
  have gz : (g z : H) = 0 := by
    have e : T m (g z) = T m 0 := congrArg Subtype.val (hr z)
    refine fibre_zero _ (g z).2 ?_ ?_
    · exact congrArg (fun y => y ⟨0, by omega⟩) e
    · exact congrArg (fun y => y ⟨1, by omega⟩) e
  have lim : Tendsto (fun n => ‖(g (q n) : H)‖) atTop (𝓝 0) := by
    have := ((continuous_norm.comp (continuous_subtype_val.comp hg)).tendsto z).comp ht
    simpa [gz, Function.comp_def] using this
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have e' : T m (g (q n)) = T m (p (n + 7)) := congrArg Subtype.val (hr (q n))
  have c0 : (g (q n) : H) 0 = p (n + 7) 0 := congrArg (fun y => y ⟨0, by omega⟩) e'
  have c1 : (g (q n) : H) 1 = p (n + 7) 1 := congrArg (fun y => y ⟨1, by omega⟩) e'
  have := far (n + 7) (by omega) _ (g (q n)).2 (by rw [c0, p_apply]; simp)
    (by rw [c1, p_apply]; simp)
  have := (le_abs_self _).trans (coord_le (g (q n) : H) (n + 7))
  linarith

/-- **Negative answer to the open problem of Akemann, Shell and Weaver.**  One closed, bounded,
strictly convex set `Q` in `ℓ²`, with nonempty interior, such that for every `m ≥ 2` there is a
bounded linear map of `ℓ²` onto `ℝᵐ` whose restriction `Q → T(Q)` is not open and has no
continuous section. -/
theorem akemann_shell_weaver :
    ∃ Q : Set ℓ²(ℕ, ℝ), IsClosed Q ∧ Bornology.IsBounded Q ∧ StrictConvex ℝ Q ∧
      (interior Q).Nonempty ∧
      ∀ m : ℕ, 2 ≤ m → ∃ T : ℓ²(ℕ, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m),
        Function.Surjective T ∧ ¬ IsOpenMap (imageFactorization T Q) ∧
        ¬ ∃ g : T '' Q → Q, Continuous g ∧ Function.RightInverse g (imageFactorization T Q) := by
  refine ⟨Q, isClosed_Q, isBounded_Q, strictConvex_Q, ?_, fun m hm =>
    ⟨T m, T_surj m, not_open m hm, no_section m hm⟩⟩
  have hne : (0 : H) ≠ p 3 := by
    intro e
    have : (0 : H) 3 = p 3 3 := by rw [← e]
    rw [p_apply] at this
    simp at this
  exact ⟨_, strictConvex_Q zero_mem (p_mem 3 le_rfl) hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)⟩

/-- For maps to the line the answer is yes, for every convex set in every real normed space. -/
theorem open_of_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Q : Set X}
    (hQ : Convex ℝ Q) (T : X →L[ℝ] ℝ) : IsOpenMap (imageFactorization T Q) := by
  rw [isOpenMap_iff_nhds_le]
  rintro ⟨x, hx⟩ V hV
  rw [Filter.mem_map] at hV
  -- it suffices to handle each side
  have side : ∀ z ∈ Q, T z ≠ T x → ∃ ε > 0, ∀ t : ℝ, 0 ≤ t → t < ε → ∀ w : T '' Q,
      (w : ℝ) = T x + t * (T z - T x) → w ∈ V := by
    intro z hz hne
    let f : ℝ → X := fun t => x + t • (z - x)
    have hf : Continuous f := by fun_prop
    rw [mem_nhds_subtype] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    have : f ⁻¹' W ∈ 𝓝 (0 : ℝ) := hf.continuousAt.preimage_mem_nhds (by simpa [f] using hW)
    obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.1 this
    refine ⟨min ε 1, by positivity, fun t t0 t1 w hw => ?_⟩
    have ft : f t ∈ Q := hQ.add_smul_sub_mem hx hz ⟨t0, (t1.trans_le (min_le_right _ _)).le⟩
    have : f t ∈ W := hb (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg t0]
      exact t1.trans_le (min_le_left _ _))
    have := hWV (show (⟨f t, ft⟩ : Q) ∈ Subtype.val ⁻¹' W from this)
    have e : imageFactorization T Q ⟨f t, ft⟩ = w := by
      apply Subtype.ext; rw [hw]; simp [imageFactorization, f]
    rw [← e]; exact this
  have xV : imageFactorization T Q ⟨x, hx⟩ ∈ V :=
    show (⟨x, hx⟩ : Q) ∈ imageFactorization T Q ⁻¹' V from mem_of_mem_nhds hV
  have one : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ δ > 0, ∀ w : T '' Q, 0 < σ * ((w : ℝ) - T x) →
      σ * ((w : ℝ) - T x) < δ → w ∈ V := by
    intro σ hσ
    by_cases hz : ∃ z ∈ Q, 0 < σ * (T z - T x)
    · obtain ⟨z, hz, hpos⟩ := hz
      have hne : T z - T x ≠ 0 := by rintro e; rw [e] at hpos; simp at hpos
      obtain ⟨ε, he, hh⟩ := side z hz (sub_ne_zero.1 hne)
      refine ⟨ε * (σ * (T z - T x)), by positivity, fun w w0 w1 => ?_⟩
      have hσ' : σ ≠ 0 := by rintro rfl; simp at hpos
      have eq : ((w : ℝ) - T x) / (T z - T x) = σ * ((w : ℝ) - T x) / (σ * (T z - T x)) := by
        field_simp
      refine hh (((w : ℝ) - T x) / (T z - T x)) ?_ ?_ w ?_
      · rw [eq]; positivity
      · rw [eq, div_lt_iff₀ hpos]; exact w1
      · field_simp; ring
    · push Not at hz
      refine ⟨1, one_pos, fun w w0 _ => ?_⟩
      obtain ⟨z, hz', e⟩ := w.2
      have := hz z hz'
      rw [e] at this; linarith
  obtain ⟨δ₁, d1, H1⟩ := one 1 (Or.inl rfl)
  obtain ⟨δ₂, d2, H2⟩ := one (-1) (Or.inr rfl)
  rw [Metric.mem_nhds_iff]
  refine ⟨min δ₁ δ₂, by positivity, fun w hw => ?_⟩
  have hd : |(w : ℝ) - T x| < min δ₁ δ₂ := hw
  rcases lt_trichotomy (w : ℝ) (T x) with hl | hl | hl
  · refine H2 w (by linarith) ?_
    have := (neg_le_abs _).trans_lt (hd.trans_le (min_le_right _ _)); linarith
  · have : w = imageFactorization T Q ⟨x, hx⟩ := Subtype.ext hl
    rw [this]; exact xV
  · refine H1 w (by linarith) ?_
    have := (le_abs_self _).trans_lt (hd.trans_le (min_le_left _ _)); linarith

end LNC
#print axioms LNC.akemann_shell_weaver
#print axioms LNC.open_of_real
