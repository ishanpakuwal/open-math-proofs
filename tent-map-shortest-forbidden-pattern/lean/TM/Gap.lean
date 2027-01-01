import TM.Mu

namespace TM

open Finset

lemma P_le {u v : Wd} (h : TLt u v) : P u ≤ P v := by
  obtain ⟨d, ha, hb, hc⟩ := h
  have agree : ∀ k < d, bb u k = bb v k := by
    intro k hk
    rw [← par_bb, ← par_bb]
    exact par_congr (fun i hi => ha i (by omega))
  have hud : bb u d = false := by
    rw [← par_bb, par_succ]; rw [← hc]; simp
  have hvd : bb v d = true := by
    rw [← par_bb, par_succ, ← par_congr ha]
    cases h1 : u d <;> cases h2 : v d <;> simp_all
  unfold P
  rw [← (cf_summable (bb u)).sum_add_tsum_nat_add (d + 1),
    ← (cf_summable (bb v)).sum_add_tsum_nat_add (d + 1)]
  have hsum : ∑ i ∈ range (d + 1), cf (bb u) i + (1 / 2 : ℝ) ^ (d + 1) =
      ∑ i ∈ range (d + 1), cf (bb v) i := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hh : ∀ i ∈ range d, cf (bb u) i = cf (bb v) i := fun i hi => by
      unfold cf; rw [agree i (by simpa using hi)]
    rw [Finset.sum_congr rfl hh]
    have e1 : cf (bb u) d = 0 := by simp [cf, hud]
    have e2 : cf (bb v) d = (1 / 2) ^ (d + 1) := by simp [cf, hvd]
    rw [e1, e2]; ring
  have htail : ∑' i, cf (bb u) (i + (d + 1)) ≤ (1 / 2 : ℝ) ^ (d + 1) := by
    have hgeo : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (d + 1) + 1) = (1 / 2) ^ (d + 1) := by
      rw [show (fun i : ℕ => (1 / 2 : ℝ) ^ (i + (d + 1) + 1)) =
          fun i => (1 / 2) ^ (d + 1) * (1 / 2) ^ (i + 1) by funext i; ring, tsum_mul_left, geo_sum,
        mul_one]
    rw [← hgeo]
    apply Summable.tsum_le_tsum (fun i => cf_le _ _)
    · exact (cf_summable _).comp_injective (add_left_injective _)
    · exact (geo_summable.comp_injective (add_left_injective (d + 1)))
  have hvt : 0 ≤ ∑' i, cf (bb v) (i + (d + 1)) := tsum_nonneg (fun _ => cf_nonneg _ _)
  linarith

/-- words agreeing on `[0,n)` have `P` values within `2^{-n}` -/
lemma P_close {u v : Wd} {n : ℕ} (h : ∀ k < n, u k = v k) : |P u - P v| ≤ (1 / 2 : ℝ) ^ n := by
  have agree : ∀ k < n, bb u k = bb v k := by
    intro k hk
    rw [← par_bb, ← par_bb]
    exact par_congr (fun i hi => h i (by omega))
  unfold P
  rw [← (cf_summable (bb u)).sum_add_tsum_nat_add n,
    ← (cf_summable (bb v)).sum_add_tsum_nat_add n]
  have hh : ∑ i ∈ range n, cf (bb u) i = ∑ i ∈ range n, cf (bb v) i :=
    Finset.sum_congr rfl (fun i hi => by unfold cf; rw [agree i (by simpa using hi)])
  have hgeo : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + n + 1) = (1 / 2) ^ n := by
    rw [show (fun i : ℕ => (1 / 2 : ℝ) ^ (i + n + 1)) =
        fun i => (1 / 2) ^ n * (1 / 2) ^ (i + 1) by funext i; ring, tsum_mul_left, geo_sum, mul_one]
  have t1 : ∀ c : ℕ → Bool, 0 ≤ ∑' i, cf c (i + n) ∧ ∑' i, cf c (i + n) ≤ (1 / 2 : ℝ) ^ n := by
    intro c
    refine ⟨tsum_nonneg (fun _ => cf_nonneg _ _), ?_⟩
    rw [← hgeo]
    apply Summable.tsum_le_tsum (fun i => cf_le _ _)
    · exact (cf_summable _).comp_injective (add_left_injective _)
    · exact (geo_summable.comp_injective (add_left_injective n))
  rw [hh, abs_le]
  have a := t1 (bb u); have b := t1 (bb v)
  constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma Tmu_one : Tmu 1 = T := by funext x; simp [Tmu, T]

section
variable {mu : ℝ}

noncomputable def gmap (mu x : ℝ) : ℝ := P (itinM mu x)

lemma gmap_mono (hmu : 0 < mu) {x x' : ℝ} (h : x ≤ x') : gmap mu x ≤ gmap mu x' := by
  rcases h.lt_or_eq with h | h
  · by_cases he : itinM mu x = itinM mu x'
    · unfold gmap; rw [he]
    · rcases TLt_total he with c | c
      · exact P_le c
      · exact absurd c (itinM_order hmu h)
  · rw [h]

lemma gmap_comm (x : ℝ) : gmap mu (Tmu mu x) = T (gmap mu x) := by
  unfold gmap; rw [P_shift, itinM_sh]; rfl

lemma gmap_iter (x : ℝ) (k : ℕ) : gmap mu ((Tmu mu)^[k] x) = T^[k] (gmap mu x) := by
  unfold gmap; rw [P_iter, itinM_sh]

lemma gmap_mem (x : ℝ) : 0 ≤ gmap mu x ∧ gmap mu x ≤ 1 := ⟨P_nonneg _, P_le_one _⟩

lemma gmap_side_hi {x : ℝ} (h : 1 / 2 < x) : 1 / 2 ≤ gmap mu x :=
  P_side_true (by simp [itinM]; norm_num; linarith)
lemma gmap_side_lo {x : ℝ} (h : x ≤ 1 / 2) : gmap mu x ≤ 1 / 2 :=
  P_side_false (by simp [itinM]; norm_num; linarith)

lemma Tmu_iter_zero (k : ℕ) : (Tmu mu)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [Tmu]

lemma gmap_zero : gmap mu 0 = 0 := by
  have hb : ∀ k, bb (itinM mu 0) k = false := by
    intro k
    induction k with
    | zero => simp [bb, itinM, Tmu_iter_zero]
    | succ k ih => simp [bb, ih, itinM, Tmu_iter_zero]
  unfold gmap P
  simp [cf, hb]

lemma gmap_one : gmap mu 1 = 1 := by
  have h1 : ∀ k, (Tmu mu)^[k + 1] 1 = 0 := by
    intro k
    rw [Function.iterate_succ_apply, show Tmu mu 1 = 0 by simp [Tmu], Tmu_iter_zero]
  have hb : ∀ k, bb (itinM mu 1) k = true := by
    intro k
    induction k with
    | zero => simp [bb, itinM]; norm_num
    | succ k ih => simp [bb, ih, itinM, h1]
  unfold gmap P
  simp only [cf, hb, ite_true]
  exact geo_sum

lemma Tmu_cont : Continuous (Tmu mu) := by
  unfold Tmu; exact continuous_const.mul (continuous_id.min (continuous_const.sub continuous_id))

lemma itin_near (t : ℝ) (n : ℕ) (h : ∀ k < n, (Tmu mu)^[k] t ≠ 1 / 2) :
    ∃ δ > 0, ∀ x, |x - t| < δ → ∀ k < n, itinM mu x k = itinM mu t k := by
  have hev : ∀ k ∈ Finset.range n, ∀ᶠ x in nhds t, itinM mu x k = itinM mu t k := by
    intro k hk
    have hk' : k < n := by simpa using hk
    have hc : Continuous ((Tmu mu)^[k]) := Tmu_cont.iterate k
    rcases lt_or_gt_of_ne (h k hk') with hl | hg
    · have := hc.continuousAt.eventually_lt continuousAt_const hl
      filter_upwards [this] with x hx
      simp only [itinM, decide_eq_decide]; constructor <;> intro <;> linarith
    · have := continuousAt_const.eventually_lt hc.continuousAt hg
      filter_upwards [this] with x hx
      simp only [itinM, decide_eq_decide]; constructor <;> intro <;> linarith
  have := (Filter.eventually_all_finset (Finset.range n)).mpr hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp this
  exact ⟨δ, hδ, fun x hx k hk => hball (by rwa [Real.dist_eq]) k (by simpa using hk)⟩

end

/-! Weak cylinders of the full tent map `T`. -/

def Wc (q : Wd) (n : ℕ) (s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ 1 ∧ ∀ j < n, (q j = true → 1 / 2 ≤ T^[j] s) ∧ (q j = false → T^[j] s ≤ 1 / 2)

lemma Wc_mono {q : Wd} {n : ℕ} {s : ℝ} (h : Wc q (n + 1) s) : Wc q n s :=
  ⟨h.1, h.2.1, fun j hj => h.2.2 j (by omega)⟩

lemma Wc_aff (q : Wd) (n : ℕ) : ∃ a c : ℝ, ∀ s, Wc q n s → T^[n] s = a * s + c := by
  induction n with
  | zero => exact ⟨1, 0, fun s _ => by simp⟩
  | succ n ih =>
    obtain ⟨a, c, hac⟩ := ih
    cases hq : q n
    · refine ⟨2 * a, 2 * c, fun s hs => ?_⟩
      have hside := (hs.2.2 n (by omega)).2 hq
      rw [Function.iterate_succ_apply', T_left hside, hac s (Wc_mono hs)]; ring
    · refine ⟨-2 * a, 2 - 2 * c, fun s hs => ?_⟩
      have hside := (hs.2.2 n (by omega)).1 hq
      rw [Function.iterate_succ_apply', T_right hside, hac s (Wc_mono hs)]; ring

lemma Wc_between {q : Wd} {n : ℕ} {a b s : ℝ} (ha : Wc q n a) (hb : Wc q n b) (hs : Wc q n s)
    (h1 : a ≤ s) (h2 : s ≤ b) :
    (T^[n] a ≤ T^[n] s ∧ T^[n] s ≤ T^[n] b) ∨ (T^[n] b ≤ T^[n] s ∧ T^[n] s ≤ T^[n] a) := by
  obtain ⟨α, c, hac⟩ := Wc_aff q n
  rw [hac a ha, hac b hb, hac s hs]
  rcases le_total 0 α with hα | hα
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith

lemma Wc_conv {q : Wd} (n : ℕ) {a b s : ℝ} (ha : Wc q n a) (hb : Wc q n b)
    (h1 : a ≤ s) (h2 : s ≤ b) : Wc q n s := by
  induction n with
  | zero => exact ⟨by linarith [ha.1], by linarith [hb.2.1], fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    have hs := ih (Wc_mono ha) (Wc_mono hb)
    refine ⟨hs.1, hs.2.1, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hs.2.2 j hj
    · have hbt := Wc_between (Wc_mono ha) (Wc_mono hb) hs h1 h2
      have sa := ha.2.2 j (by omega)
      have sb := hb.2.2 j (by omega)
      constructor
      · intro hq; have := sa.1 hq; have := sb.1 hq; rcases hbt with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · intro hq; have := sa.2 hq; have := sb.2 hq; rcases hbt with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

lemma gmap_Wc {mu x t : ℝ} {n : ℕ} (hag : ∀ k < n, itinM mu x k = itinM mu t k) :
    Wc (itinM mu t) n (gmap mu x) := by
  refine ⟨(gmap_mem x).1, (gmap_mem x).2, fun j hj => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · rw [← gmap_iter]
    apply gmap_side_hi
    have := (hag j hj).trans hq
    simpa [itinM] using this
  · rw [← gmap_iter]
    apply gmap_side_lo
    have := (hag j hj).trans hq
    simpa [itinM] using this

lemma T_concave {a b v : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h1 : a ≤ v) (h2 : v ≤ b) :
    min (T a) (T b) ≤ T v := by
  unfold T
  rcases le_total v (1 / 2) with hv | hv
  · rw [min_eq_left (by linarith : v ≤ 1 - v)]
    apply min_le_of_left_le
    rcases le_total a (1 - a) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · rw [min_eq_right (by linarith : 1 - v ≤ v)]
    apply min_le_of_right_le
    rcases le_total b (1 - b) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

lemma Tmu_iter_one {mu : ℝ} (k : ℕ) : (Tmu mu)^[k + 1] 1 = 0 := by
  rw [Function.iterate_succ_apply, show Tmu mu 1 = 0 by simp [Tmu], Tmu_iter_zero]

/-- The range lemma: a point of `[0,1]` whose `T`-orbit stays below `gmap x0` (for some
`x0 < mu`) is in the range of the comparison map. -/
theorem gap_range {mu : ℝ} (hmu0 : 0 < mu) {x0 : ℝ} (hx0 : x0 < mu) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hT : ∀ k, 1 ≤ k → T^[k] y < gmap mu x0) :
    ∃ z, 0 ≤ z ∧ z ≤ 1 ∧ gmap mu z = y := by
  by_contra hno
  push Not at hno
  have y0 : 0 < y := lt_of_le_of_ne hy0 (fun h => hno 0 le_rfl zero_le_one (by rw [gmap_zero, h]))
  have y1 : y < 1 := lt_of_le_of_ne hy1 (fun h => hno 1 zero_le_one le_rfl (by rw [gmap_one, h]))
  set S := {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ gmap mu x < y} with hSdef
  have hS0 : (0:ℝ) ∈ S := ⟨le_rfl, zero_le_one, by rw [gmap_zero]; exact y0⟩
  have hbdd : BddAbove S := ⟨1, fun x hx => hx.2.1⟩
  set t := sSup S with htdef
  have ht0 : 0 ≤ t := le_csSup hbdd hS0
  have ht1 : t ≤ 1 := csSup_le ⟨0, hS0⟩ (fun x hx => hx.2.1)
  have hA : ∀ x, x < t → gmap mu x < y := by
    intro x hxt
    obtain ⟨s, hs, hxs⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hxt
    exact lt_of_le_of_lt (gmap_mono hmu0 hxs.le) hs.2.2
  have hB : ∀ x, t < x → x ≤ 1 → y ≤ gmap mu x := by
    intro x htx hx1
    by_contra hc
    push Not at hc
    have : x ≤ t := le_csSup hbdd ⟨by linarith, hx1, hc⟩
    linarith
  have hgt : gmap mu t ≠ y := hno t ht0 ht1
  by_cases hhit : ∃ j, (Tmu mu)^[j] t = 1 / 2
  · classical
    obtain ⟨n, hn, hlt⟩ : ∃ n, (Tmu mu)^[n] t = 1 / 2 ∧ ∀ k < n, (Tmu mu)^[k] t ≠ 1 / 2 :=
      ⟨Nat.find hhit, Nat.find_spec hhit, fun k hk => Nat.find_min hhit hk⟩
    have htpos : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h, Tmu_iter_zero] at hn; norm_num at hn
    have htl1 : t < 1 := by
      rcases ht1.lt_or_eq with h | h
      · exact h
      · exfalso; rw [h] at hn
        rcases n with _ | n
        · norm_num at hn
        · rw [Tmu_iter_one] at hn; norm_num at hn
    obtain ⟨δ, hδ, hnear⟩ := itin_near t n hlt
    have hp : 0 < (2 * mu) ^ n := by positivity
    set η := min (δ / 2) (min (t / 2) (min ((1 - t) / 2) ((mu - x0) / (4 * mu * (2 * mu) ^ n))))
      with hηdef
    have hq : 0 < (mu - x0) / (4 * mu * (2 * mu) ^ n) := by
      apply div_pos (by linarith); positivity
    have hηpos : 0 < η := by
      simp only [hηdef, lt_min_iff]; refine ⟨by linarith, by linarith, by linarith, hq⟩
    have hη1 : η ≤ δ / 2 := min_le_left _ _
    have hη2 : η ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη3 : η ≤ (1 - t) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hη4 : η ≤ (mu - x0) / (4 * mu * (2 * mu) ^ n) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    set r := (2 * mu) ^ n * η with hr
    have hrpos : 0 < r := by positivity
    have hr4 : 2 * mu * r ≤ mu - x0 := by
      have := mul_le_mul_of_nonneg_left hη4 (show 0 ≤ 4 * mu * (2 * mu) ^ n by positivity)
      rw [mul_div_cancel₀ _ (show 4 * mu * (2 * mu) ^ n ≠ 0 by positivity)] at this
      rw [hr]; nlinarith
    have ha := hnear (t - η) (by rw [abs_lt]; constructor <;> linarith)
    have ha' := hnear (t + η) (by rw [abs_lt]; constructor <;> linarith)
    have d1 := Tmu_diff (mu := mu) (x := t) (x' := t - η) (d := n) (fun i hi => (ha i hi).symm) n le_rfl
    have d2 := Tmu_diff (mu := mu) (x := t) (x' := t + η) (d := n) (fun i hi => (ha' i hi).symm) n le_rfl
    rw [hn] at d1 d2
    have hgx : gmap mu (t - η) < y := hA _ (by linarith)
    have hgx' : y ≤ gmap mu (t + η) := hB _ (by linarith) (by linarith)
    have hW := gmap_Wc ha
    have hW' := gmap_Wc ha'
    have hWy := Wc_conv n hW hW' hgx.le hgx'
    have hbt := Wc_between hW hW' hWy hgx.le hgx'
    rw [← gmap_iter, ← gmap_iter] at hbt
    -- the two images are 1/2 - r and 1/2 + r
    have hlo : gmap mu (1 / 2 - r) ≤ 1 / 2 := gmap_side_lo (by linarith)
    have hhi : 1 / 2 ≤ gmap mu (1 / 2 + r) := gmap_side_hi (by linarith)
    have key : gmap mu (1 / 2 - r) ≤ T^[n] y ∧ T^[n] y ≤ gmap mu (1 / 2 + r) := by
      cases hpar : par (itinM mu t) n
      · simp only [hpar, Bool.false_eq_true, if_false, mul_one] at d1 d2
        have e1 : (Tmu mu)^[n] (t - η) = 1 / 2 - r := by rw [hr]; linarith
        have e2 : (Tmu mu)^[n] (t + η) = 1 / 2 + r := by rw [hr]; linarith
        rw [e1, e2] at hbt
        rcases hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      · simp only [hpar, ite_true] at d1 d2
        have e1 : (Tmu mu)^[n] (t - η) = 1 / 2 + r := by rw [hr]; linarith
        have e2 : (Tmu mu)^[n] (t + η) = 1 / 2 - r := by rw [hr]; linarith
        rw [e1, e2] at hbt
        rcases hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have hconc := T_concave (gmap_mem _).1 (gmap_mem _).2 key.1 key.2
    rw [← gmap_comm, ← gmap_comm] at hconc
    have v1 : Tmu mu (1 / 2 - r) = mu - 2 * mu * r := by
      rw [Tmu_left (by linarith)]; ring
    have v2 : Tmu mu (1 / 2 + r) = mu - 2 * mu * r := by
      rw [Tmu_right (by linarith)]; ring
    rw [v1, v2, min_self] at hconc
    have hmono := gmap_mono hmu0 (show x0 ≤ mu - 2 * mu * r by linarith)
    have := hT (n + 1) (by omega)
    rw [Function.iterate_succ_apply'] at this
    linarith
  · push Not at hhit
    rcases lt_or_gt_of_ne hgt with hl | hg
    · have htl1 : t < 1 := by
        rcases ht1.lt_or_eq with h | h
        · exact h
        · rw [h, gmap_one] at hl; linarith
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hl) (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨δ, hδ, hnear⟩ := itin_near t n (fun k _ => hhit k)
      set x := min (t + δ / 2) 1 with hx
      have hxt : t < x := lt_min (by linarith) htl1
      have hx1 : x ≤ 1 := min_le_right _ _
      have hxd : |x - t| < δ := by
        rw [abs_lt]; constructor <;> [linarith; linarith [min_le_left (t + δ / 2) 1]]
      have h1 := hB x hxt hx1
      have h2 := P_close (hnear x hxd)
      rw [abs_le] at h2
      unfold gmap at h1 hl hn
      linarith [h2.2]
    · have htpos : 0 < t := by
        rcases ht0.lt_or_eq with h | h
        · exact h
        · rw [← h, gmap_zero] at hg; linarith
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hg) (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨δ, hδ, hnear⟩ := itin_near t n (fun k _ => hhit k)
      set x := max (t - δ / 2) 0 with hx
      have hxt : x < t := max_lt (by linarith) htpos
      have hxd : |x - t| < δ := by
        rw [abs_lt]; constructor <;> [linarith [le_max_left (t - δ / 2) 0]; linarith]
      have h1 := hA x hxt
      have h2 := P_close (hnear x hxd)
      rw [abs_le] at h2
      unfold gmap at h1 hg hn
      linarith [h2.1]

end TM
