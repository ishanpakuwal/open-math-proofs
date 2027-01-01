import TM.Code

/-! Coding identity and the level `c_m`; the full-tent-map form of Lemma W. -/

namespace TM

lemma P_congr {u v : Wd} (h : ∀ n, u n = v n) : P u = P v := by
  rw [show u = v from funext h]

lemma P_side_false {u : Wd} (h0 : u 0 = false) : P u ≤ 1 / 2 := by
  have h := P_shift u
  unfold P at h ⊢
  rw [(cf_summable (bb u)).tsum_eq_zero_add] at h ⊢
  have e : ∀ k, cf (bb u) (k + 1) = (1 / 2) * cf (bb (sh u 1)) k := by
    intro k; unfold cf; rw [bb_sh, h0]; simp only [Bool.false_xor]; split_ifs <;> ring
  have hz : cf (bb u) 0 = 0 := by simp [cf, bb, h0]
  simp only [e, hz, zero_add, tsum_mul_left]
  have := P_le_one (sh u 1)
  unfold P at this
  linarith

lemma P_side_true {u : Wd} (h0 : u 0 = true) : 1 / 2 ≤ P u := by
  unfold P
  rw [(cf_summable (bb u)).tsum_eq_zero_add]
  have hz : cf (bb u) 0 = 1 / 2 := by simp [cf, bb, h0]
  have : (0:ℝ) ≤ ∑' k : ℕ, cf (bb u) (k + 1) := tsum_nonneg (fun k => cf_nonneg (bb u) (k + 1))
  rw [hz]; linarith

lemma T_dist {a b : ℝ} (h : (a ≤ 1 / 2 ∧ b ≤ 1 / 2) ∨ (1 / 2 ≤ a ∧ 1 / 2 ≤ b)) :
    |T a - T b| = 2 * |a - b| := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [T_left h1, T_left h2, ← mul_sub, abs_mul]; norm_num
  · rw [T_right h1, T_right h2, show 2 - 2 * a - (2 - 2 * b) = (-2) * (a - b) by ring, abs_mul]
    norm_num

noncomputable def itin (y : ℝ) : Wd := fun k => decide (1 / 2 < T^[k] y)

lemma itin_sh (y : ℝ) (j : ℕ) : sh (itin y) j = itin (T^[j] y) := by
  funext n; simp only [sh, itin, Function.iterate_add_apply]

lemma coding_eq {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : P (itin y) = y := by
  set b := P (itin y)
  have side : ∀ j, (T^[j] y ≤ 1 / 2 ∧ T^[j] b ≤ 1 / 2) ∨ (1 / 2 ≤ T^[j] y ∧ 1 / 2 ≤ T^[j] b) := by
    intro j
    rw [P_iter, itin_sh]
    by_cases hj : 1 / 2 < T^[j] y
    · right; refine ⟨hj.le, P_side_true ?_⟩; exact decide_eq_true hj
    · left; push Not at hj; refine ⟨hj, P_side_false ?_⟩; exact decide_eq_false (not_lt.mpr hj)
  have hb0 := P_nonneg (itin y)
  have hb1 := P_le_one (itin y)
  have grow : ∀ k, |T^[k] y - T^[k] b| = 2 ^ k * |y - b| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', T_dist (side k), ih, pow_succ]
      ring
  by_contra hne
  have hpos : 0 < |y - b| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (Ne.symm hne)) |> fun h => by
    intro e; exact hne (by linarith [sub_eq_zero.mp e]))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / |y - b|) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hpos] at hk
  have := grow k
  have ha := Tit_mem h0 h1 k
  have hbb := Tit_mem hb0 hb1 k
  have : |T^[k] y - T^[k] b| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  linarith

lemma TLt_total {u v : Wd} (h : u ≠ v) : TLt u v ∨ TLt v u := by
  classical
  have hex : ∃ d, u d ≠ v d := by
    by_contra hc; push Not at hc; exact h (funext hc)
  set d := Nat.find hex
  have hd : u d ≠ v d := Nat.find_spec hex
  have ha : ∀ i < d, u i = v i := fun i hi => by
    have := Nat.find_min hex hi; push Not at this; exact this
  by_cases hp : u d = par u d
  · exact Or.inl ⟨d, ha, hd, hp⟩
  · right
    refine ⟨d, fun i hi => (ha i hi).symm, fun e => hd e.symm, ?_⟩
    rw [← par_congr ha]
    cases h1 : u d <;> cases h2 : v d <;> cases h3 : par u d <;> simp_all

lemma InfR_of_orbit {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (horb : ∀ k, T^[k] y ≠ 0) :
    InfR (itin y) := by
  intro N
  by_contra hc
  push Not at hc
  have hL : ∀ k, N ≤ k → T^[k] y ≤ 1 / 2 := fun k hk => by
    have := hc k hk; simp only [itin, ne_eq, decide_eq_true_eq] at this; push Not at this; exact this
  have hdbl : ∀ j, T^[N + j] y = 2 ^ j * T^[N] y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show N + (j + 1) = (N + j) + 1 by omega, Function.iterate_succ_apply',
        T_left (hL _ (by omega)), ih, pow_succ]; ring
  have hpos : 0 < T^[N] y := lt_of_le_of_ne (Tit_mem h0 h1 N).1 (Ne.symm (horb N))
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / T^[N] y) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hpos] at hj
  have := hL (N + j) (by omega)
  rw [hdbl] at this
  linarith

/-- `c_m` and its orbit: itinerary `K m` -/
lemma itin_c {m : ℕ} (hm : 4 ≤ m) :
    itin ((2:ℝ) ^ (m - 1) / ((2:ℝ) ^ (m - 1) + 1)) = K m := by
  set N : ℝ := (2:ℝ) ^ (m - 1) with hN
  set c := N / (N + 1) with hc
  have hN8 : (8:ℝ) ≤ N := by
    rw [hN]
    calc (8:ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hc1 : 1 / 2 < c := by rw [hc, lt_div_iff₀ (by positivity)]; linarith
  have orb : ∀ k, 1 ≤ k → k ≤ m - 1 → T^[k] c = 2 ^ k / (N + 1) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h
        show T c = 2 ^ (0 + 1) / (N + 1)
        rw [T_right hc1.le, hc]; field_simp; ring
      · rw [Function.iterate_succ_apply', ih h (by omega)]
        have : (2:ℝ) ^ k / (N + 1) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have : (2:ℝ) ^ k * 2 ≤ N := by
            rw [hN, show (2:ℝ) ^ k * 2 = 2 ^ (k + 1) by ring]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        rw [T_left this, pow_succ]; ring
  have per : T^[m - 1] c = c := by
    rw [orb (m - 1) (by omega) le_rfl, hc, hN]
  have perj : ∀ j, T^[(m - 1) * j] c = c := by
    intro j
    induction j with
    | zero => rw [Nat.mul_zero]; rfl
    | succ j ih => rw [Nat.mul_succ, Function.iterate_add_apply, per, ih]
  have perk : ∀ k, T^[k] c = T^[k % (m - 1)] c := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k (m - 1)]
    rw [Function.iterate_add_apply, perj]
  funext k
  simp only [itin, K]
  rw [perk k]
  have hlt : k % (m - 1) < m - 1 := Nat.mod_lt _ (by omega)
  by_cases h0 : k % (m - 1) = 0
  · rw [h0]; simp; linarith
  · rw [orb _ (by omega) (by omega)]
    simp only [h0, decide_false, decide_eq_false_iff_not, not_lt]
    rw [div_le_iff₀ (by positivity)]
    have : (2:ℝ) ^ (k % (m - 1)) * 2 ≤ N := by
      rw [hN, show (2:ℝ) ^ (k % (m - 1)) * 2 = 2 ^ (k % (m - 1) + 1) by ring]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

lemma P_K {m : ℕ} (hm : 4 ≤ m) : P (K m) = (2:ℝ) ^ (m - 1) / ((2:ℝ) ^ (m - 1) + 1) := by
  rw [← itin_c hm, coding_eq (by positivity)]
  rw [div_le_iff₀ (by positivity)]; linarith

/-- **Full tent map form of Lemma W.** Every pattern of length `m ≥ 4` realised by `T` at a point
whose orbit avoids `0` is realised at a point `y'` with `T^k y' ≤ c_m` for all `k ≥ 1`. -/
theorem T_lemmaW {m : ℕ} (hm : 4 ≤ m) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1)
    (horb : ∀ k, T^[k] y ≠ 0) (hdist : ∀ i j, i < m → j < m → i ≠ j → T^[i] y ≠ T^[j] y) :
    ∃ y', 0 ≤ y' ∧ y' ≤ 1 ∧
      (∀ k, 1 ≤ k → T^[k] y' ≤ (2:ℝ) ^ (m - 1) / ((2:ℝ) ^ (m - 1) + 1)) ∧
      ∀ i j, i < m → j < m → (T^[i] y < T^[j] y ↔ T^[i] y' < T^[j] y') := by
  set w := itin y
  have hxw : ∀ i, T^[i] y = P (sh w i) := fun i => by
    rw [itin_sh, coding_eq (Tit_mem h0 h1 i).1 (Tit_mem h0 h1 i).2]
  have hinf : InfR w := InfR_of_orbit h0 h1 horb
  have hne : ∀ i j, i < m → j < m → i ≠ j → sh w i ≠ sh w j := by
    intro i j hi hj hij e
    apply hdist i j hi hj hij
    rw [hxw, hxw, e]
  have hdec : ∀ i j, i < m → j < m → i ≠ j → TLt (sh w i) (sh w j) ∨ TLt (sh w j) (sh w i) :=
    fun i j hi hj hij => TLt_total (hne i j hi hj hij)
  have ord : ∀ i j, i < m → j < m → (T^[i] y < T^[j] y ↔ TLt (sh w i) (sh w j)) := by
    intro i j hi hj
    constructor
    · intro hlt
      have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
      rcases hdec i j hi hj hij with h | h
      · exact h
      · exfalso
        have := P_lt h (InfR_sh hinf j)
        rw [← hxw, ← hxw] at this
        linarith
    · intro h
      have := P_lt h (InfR_sh hinf i)
      rwa [← hxw, ← hxw] at this
  obtain ⟨w', hgood, hinf', hpres⟩ := lemmaW_pres hm hinf hdec
  refine ⟨P w', P_nonneg _, P_le_one _, fun k hk => ?_, fun i j hi hj => ?_⟩
  · rw [P_iter, ← P_K hm]
    by_cases he : sh w' k = K m
    · rw [he]
    · rcases TLt_total he with h | h
      · exact (P_lt h (InfR_sh hinf' k)).le
      · exact absurd h (hgood k hk)
  · rw [P_iter, P_iter, ord i j hi hj]
    constructor
    · intro h; exact P_lt (hpres i j hi hj h) (InfR_sh hinf' i)
    · intro hlt
      have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
      rcases hdec i j hi hj hij with h | h
      · exact h
      · exfalso
        have := P_lt (hpres j i hj hi h) (InfR_sh hinf' j)
        linarith

end TM
