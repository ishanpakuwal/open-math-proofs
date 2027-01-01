import NB.Main

/-! Removing (IS) and (M): every word of Y is a (−β)-expansion, directly, via the value
series V(w) = Σ_j (w_j + 1)(−1)^j / β^{j+1}, assuming only (U) at that β and that the
orbit of 1 is not periodic. -/

namespace NB
open Classical MeasureTheory Polynomial

noncomputable def dv (b : Bool) : ℝ := if b then 2 else 1

lemma dv_nonneg (b : Bool) : 0 ≤ dv b := by cases b <;> simp [dv]
lemma dv_le (b : Bool) : dv b ≤ 2 := by cases b <;> simp [dv]

noncomputable def term (β : ℝ) (w : Sq) (j : ℕ) : ℝ := dv (w j) * (-β⁻¹)^j / β

noncomputable def V (β : ℝ) (w : Sq) : ℝ := ∑' j, term β w j

section V
variable {β : ℝ} (hβ : 1 < β)
include hβ

lemma term_norm (w : Sq) (j : ℕ) : ‖term β w j‖ ≤ 2 * (β⁻¹)^j / β := by
  have hb : 0 < β := by linarith
  simp only [term, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_inv,
    abs_of_pos hb, abs_of_nonneg (dv_nonneg _)]
  gcongr
  exact dv_le _

lemma summ_geo : Summable (fun j : ℕ => 2 * (β⁻¹)^j / β) := by
  have h1 : (β⁻¹) < 1 := inv_lt_one_of_one_lt₀ hβ
  have h0 : 0 ≤ β⁻¹ := by positivity
  have := (summable_geometric_of_lt_one h0 h1).mul_left 2
  exact this.div_const β

lemma term_summable (w : Sq) : Summable (term β w) :=
  Summable.of_norm_bounded (summ_geo hβ) (term_norm hβ w)

lemma V_cons (b : Bool) (s : Sq) : V β (cons b s) = (dv b - V β s) / β := by
  have hb : 0 < β := by linarith
  unfold V
  rw [(term_summable hβ _).tsum_eq_zero_add]
  have : ∀ j, term β (cons b s) (j+1) = (-β⁻¹) * term β s j := by
    intro j; simp only [term, cons_succ, pow_succ]; ring
  simp only [this, tsum_mul_left]
  simp only [term, cons_zero, pow_zero, mul_one]
  field_simp
  ring

lemma V_sh (w : Sq) (k : ℕ) : V β (sh k w) = (dv (w k) - V β (sh (k+1) w)) / β := by
  have e : sh k w = cons (w k) (sh (k+1) w) := by
    rw [eta (sh k w)]; simp only [sh_apply, zero_add, sh_sh]; rw [Nat.add_comm]
  conv_lhs => rw [e]
  exact V_cons hβ _ _

lemma V_bound (w : Sq) : |V β w| ≤ 2 / (β - 1) := by
  have hb : 0 < β := by linarith
  have h1 : (β⁻¹) < 1 := inv_lt_one_of_one_lt₀ hβ
  have h0 : 0 ≤ β⁻¹ := by positivity
  have hs : Summable (fun j => ‖term β w j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_norm hβ w) (summ_geo hβ)
  calc |V β w| = ‖∑' j, term β w j‖ := rfl
    _ ≤ ∑' j, ‖term β w j‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' j, 2 * (β⁻¹)^j / β := hs.tsum_mono (summ_geo hβ) (term_norm hβ w)
    _ = 2 / (β - 1) := by
        rw [tsum_div_const, tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
        have : β - 1 ≠ 0 := by linarith
        field_simp

end V

lemma pow_big {β : ℝ} (hβ : 1 < β) {C e : ℝ} (he : 0 < e) : ∃ k : ℕ, C < e * β^k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / e) hβ
  exact ⟨k, by rw [div_lt_iff₀ he] at hk; linarith⟩

lemma dv_digit {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    x = (dv (decide (⌊β * x⌋ = 1)) - T β x) / β := by
  have hb : 0 < β := by linarith
  rcases lt_or_ge (β * x) 1 with h | h
  · have : ⌊β * x⌋ ≠ 1 := fun e => by rw [digit_iff hβ1 hβ2 h0 h1] at e; linarith
    rw [T_lo hβ1 hβ2 h0 h]; simp [dv, this]; field_simp
  · have : ⌊β * x⌋ = 1 := (digit_iff hβ1 hβ2 h0 h1).2 h
    rw [T_hi hβ1 hβ2 h h1]; simp [dv, this]; field_simp

/-- the value of an expansion is the point -/
lemma V_itin {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    V β (itin β x) = x := by
  have hb : 0 < β := by linarith
  set w := itin β x
  have m := orbit_mem hβ1 hβ2 h0 h1
  let e : ℕ → ℝ := fun k => (T β)^[k] x - V β (sh k w)
  have he : ∀ k, e k = - e (k+1) / β := by
    intro k
    simp only [e]
    rw [V_sh hβ1 w k]
    have := dv_digit hβ1 hβ2 (m k).1 (m k).2
    rw [Function.iterate_succ_apply']
    have hw : w k = decide (⌊β * (T β)^[k] x⌋ = 1) := rfl
    rw [hw]
    linear_combination this
  have hek : ∀ k, |e 0| * β^k = |e k| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, he k, abs_div, abs_neg, abs_of_pos hb]
      field_simp
  have hbd : ∀ k, |e k| ≤ 1 + 2 / (β - 1) := by
    intro k
    have := V_bound hβ1 (sh k w)
    have hk := m k
    simp only [e]
    calc |(T β)^[k] x - V β (sh k w)| ≤ |(T β)^[k] x| + |V β (sh k w)| := abs_sub _ _
      _ ≤ 1 + 2 / (β - 1) := by rw [abs_of_pos hk.1]; linarith
  by_contra hne
  have hpos : 0 < |e 0| := by
    apply abs_pos.2
    simp only [e, Function.iterate_zero, id, sh_zero]
    intro h; exact hne (by linarith)
  obtain ⟨k, hk⟩ := pow_big hβ1 (C := 1 + 2/(β-1)) hpos
  have := hbd k; rw [← hek k] at this; linarith

/-- comparison of values along the alternating order -/
lemma V_cmp {β : ℝ} (hβ : 1 < β) : ∀ (k : ℕ) (s t : Sq) (lo1 hi1 lo2 hi2 : ℝ), ALtAt k s t →
    (∀ j, lo1 ≤ V β (sh j s) ∧ V β (sh j s) ≤ hi1) →
    (∀ j, lo2 ≤ V β (sh j t) ∧ V β (sh j t) ≤ hi2) →
    min (1 - (hi2 - lo1)) (1 - (hi1 - lo2)) / β^(k+1) ≤ V β t - V β s := by
  have hb : 0 < β := by linarith
  intro k
  induction k with
  | zero =>
    intro s t lo1 hi1 lo2 hi2 h hs ht
    obtain ⟨-, h2, h3⟩ := h
    have hs0 : s 0 = false := by simpa using h3
    have ht0 : t 0 = true := by cases h' : t 0 <;> simp_all
    have e1 := V_sh hβ s 0; have e2 := V_sh hβ t 0
    simp only [sh_zero, zero_add, hs0, ht0, dv] at e1 e2
    rw [e1, e2]
    have a := (hs 1).1; have b := (ht 1).2
    rw [pow_one, div_le_iff₀ hb]
    have : min (1 - (hi2 - lo1)) (1 - (hi1 - lo2)) ≤ 1 - (hi2 - lo1) := min_le_left _ _
    field_simp
    simp only [Bool.false_eq_true, if_false, if_true] at *
    nlinarith
  | succ k ih =>
    intro s t lo1 hi1 lo2 hi2 h hs ht
    have h0 : s 0 = t 0 := h.1 0 (by omega)
    have h' : ALtAt k (sh 1 t) (sh 1 s) := by
      rw [eta s, eta t, h0] at h; exact altAt_cons.1 h
    have IH := ih (sh 1 t) (sh 1 s) lo2 hi2 lo1 hi1 h'
      (fun j => by rw [sh_sh]; exact ht (j+1)) (fun j => by rw [sh_sh]; exact hs (j+1))
    have e1 := V_sh hβ s 0; have e2 := V_sh hβ t 0
    simp only [sh_zero, zero_add] at e1 e2
    rw [e1, e2, h0, min_comm]
    rw [pow_succ]
    have : (dv (t 0) - V β (sh 1 t)) / β - (dv (t 0) - V β (sh 1 s)) / β
        = (V β (sh 1 s) - V β (sh 1 t)) / β := by ring
    rw [this, ← div_div]
    exact div_le_div_of_nonneg_right IH hb.le

section realise
variable {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) (hU : ALt u (itin β 1))
include hβ1 hβ2 hU

lemma V_orbit1 (j : ℕ) : 0 < V β (sh j (itin β 1)) ∧ V β (sh j (itin β 1)) ≤ 1 := by
  have m := orbit_mem hβ1 hβ2 (x := 1) one_pos le_rfl j
  rw [← itin_iter, V_itin hβ1 hβ2 m.1 m.2]; exact m

lemma V_unit : ∀ s, InY s → 0 ≤ V β s ∧ V β s ≤ 1 := by
  have hb : 0 < β := by linarith
  set a := itin β 1
  let Good : ℝ → Prop := fun M => ∀ s, InY s → -M ≤ V β s ∧ V β s ≤ 1 + M
  have ha : ∀ j, (0:ℝ) ≤ V β (sh j a) ∧ V β (sh j a) ≤ 1 :=
    fun j => ⟨(V_orbit1 hβ1 hβ2 hU j).1.le, (V_orbit1 hβ1 hβ2 hU j).2⟩
  have ha0 : ∀ j, (0:ℝ) ≤ V β (sh j (cons false a)) ∧ V β (sh j (cons false a)) ≤ 1 := by
    intro j
    cases j with
    | zero =>
      simp only [sh_zero]; rw [V_cons hβ1]
      have : V β a = 1 := V_itin hβ1 hβ2 one_pos le_rfl
      simp [dv, this]
    | succ j =>
      have : sh (j+1) (cons false a) = sh j a := by
        funext i; simp only [sh_apply]; rw [show i + (j+1) = (i+j)+1 by ring]; rfl
      rw [this]; exact ha j
  have step : ∀ M, 0 ≤ M → Good M → Good (M / β) := by
    intro M hM hG s hs
    have hsj : ∀ j, -M ≤ V β (sh j s) ∧ V β (sh j s) ≤ 1 + M := fun j => hG _ (InY_sh hs j)
    have hβk : ∀ k : ℕ, β ≤ β^(k+1) := fun k => by
      calc β = β^1 := (pow_one β).symm
        _ ≤ β^(k+1) := pow_le_pow_right₀ hβ1.le (by omega)
    refine ⟨?_, ?_⟩
    · -- lower bound: 0a < s
      have hlt : ALt (cons false a) s :=
        alt_of_alt_ale (alt_cons.2 hU) (by simpa using (hs 0).1)
      obtain ⟨k, hk⟩ := hlt
      have hc1 := V_cmp hβ1 k _ _ 0 1 (-M) (1+M) hk ha0 hsj
      have e0 : V β (cons false a) = 0 := by
        rw [V_cons hβ1, V_itin hβ1 hβ2 one_pos le_rfl]; simp [dv]
      rw [e0] at hc1
      have hm : min (1 - (1 + M - 0)) (1 - (1 - -M)) = -M := by
        rw [min_eq_left (by linarith)]; ring
      rw [hm] at hc1
      have hmb : -(M / β) ≤ -M / β^(k+1) := by
        rw [neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left hM hb (hβk k)
      linarith
    · -- upper bound: s < a
      have hlt : ALt s a := alt_of_ale_alt (by simpa using (hs 0).2) hU
      obtain ⟨k, hk⟩ := hlt
      have hc2 := V_cmp hβ1 k _ _ (-M) (1+M) 0 1 hk hsj ha
      have e1 : V β a = 1 := V_itin hβ1 hβ2 one_pos le_rfl
      rw [e1] at hc2
      have hm : min (1 - (1 - -M)) (1 - (1 + M - 0)) = -M := by
        rw [min_eq_left (by linarith)]; ring
      rw [hm] at hc2
      have hmb : -(M / β) ≤ -M / β^(k+1) := by
        rw [neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left hM hb (hβk k)
      linarith
  set M0 := 2 / (β - 1) with hM0
  have hM0p : 0 ≤ M0 := by rw [hM0]; apply div_nonneg <;> linarith
  have hG0 : Good M0 := by
    intro s _
    have := V_bound hβ1 s
    rw [abs_le] at this; constructor <;> linarith
  have hGk : ∀ k : ℕ, Good (M0 / β^k) := by
    intro k
    induction k with
    | zero => simpa using hG0
    | succ k ih =>
      have := step _ (by positivity) ih
      rwa [div_div, ← pow_succ] at this
  intro s hs
  constructor
  · by_contra hc; push Not at hc
    obtain ⟨k, hk⟩ := pow_big hβ1 (C := M0) (show 0 < -V β s by linarith)
    have := (hGk k s hs).1
    rw [neg_le, le_div_iff₀ (by positivity)] at this
    linarith
  · by_contra hc; push Not at hc
    obtain ⟨k, hk⟩ := pow_big hβ1 (C := M0) (show 0 < V β s - 1 by linarith)
    have := (hGk k s hs).2
    have h2 : V β s - 1 ≤ M0 / β^k := by linarith
    rw [le_div_iff₀ (by positivity)] at h2
    linarith

lemma V_pos (hper : ∀ p, 1 ≤ p → (T β)^[p] 1 ≠ 1) : ∀ s, InY s → 0 < V β s := by
  have hb : 0 < β := by linarith
  set a := itin β 1
  intro s hs
  have hu := V_unit hβ1 hβ2 hU
  by_contra hc; push Not at hc
  have hz : V β s = 0 := le_antisymm hc (hu s hs).1
  have e := V_sh hβ1 s 0
  simp only [sh_zero, zero_add] at e
  have hs1 := hu _ (InY_sh hs 1)
  cases hs0 : s 0
  · -- V(sh 1 s) = 1, then sh 1 s = a
    rw [hs0, hz] at e
    simp only [dv, Bool.false_eq_true, if_false] at e
    have hv1 : V β (sh 1 s) = 1 := by field_simp at e; linarith
    set s' := sh 1 s
    have hs' : InY s' := InY_sh hs 1
    have hu' : ∀ j, 0 ≤ V β (sh j s') ∧ V β (sh j s') ≤ 1 := fun j => hu _ (InY_sh hs' j)
    have claim : ∀ j, V β (sh j s') = (T β)^[j] 1 := by
      intro j
      induction j with
      | zero => simpa using hv1
      | succ j ih =>
        have m := orbit_mem hβ1 hβ2 (x := 1) one_pos le_rfl j
        have ej := V_sh hβ1 s' j
        rw [ih] at ej
        rw [Function.iterate_succ_apply']
        set t := (T β)^[j] 1
        have hn := hu' (j+1)
        cases hj : s' j
        · rw [hj] at ej; simp only [dv, Bool.false_eq_true, if_false] at ej
          rcases lt_or_eq_of_le hn.1 with hpos | hzero
          · have hbt : β * t < 1 := by field_simp at ej; nlinarith
            rw [T_lo hβ1 hβ2 m.1 hbt]; field_simp at ej; linarith
          · exfalso
            have hbt : β * t = 1 := by rw [← hzero] at ej; field_simp at ej; linarith
            apply hper (j+1) (by omega)
            rw [Function.iterate_succ_apply', T_hi hβ1 hβ2 hbt.ge m.2, hbt]; norm_num
        · rw [hj] at ej; simp only [dv, if_true] at ej
          have hbt : 1 ≤ β * t := by field_simp at ej; nlinarith
          rw [T_hi hβ1 hβ2 hbt m.2]; field_simp at ej; linarith
    have heq : s' = a := by
      funext j
      have m := orbit_mem hβ1 hβ2 (x := 1) one_pos le_rfl j
      have ej := V_sh hβ1 s' j
      rw [claim j, claim (j+1)] at ej
      have m1 := orbit_mem hβ1 hβ2 (x := 1) one_pos le_rfl (j+1)
      have ia := itin_iff hβ1 hβ2 (x := 1) one_pos le_rfl j
      cases hj : s' j
      · rw [hj] at ej; simp only [dv, Bool.false_eq_true, if_false] at ej
        symm
        by_contra hc'
        have : a j = true := by simpa using hc'
        have := ia.1 this
        field_simp at ej; nlinarith [m1.1]
      · rw [hj] at ej; simp only [dv, if_true] at ej
        symm; apply ia.2
        field_simp at ej; nlinarith [m1.2]
    have := (hs' 0).2
    rw [sh_zero, heq] at this
    exact not_alt_of_ale this hU
  · rw [hs0, hz] at e
    simp only [dv, if_true] at e
    field_simp at e; linarith [hs1.2]

lemma realise_direct (hper : ∀ p, 1 ≤ p → (T β)^[p] 1 ≠ 1) {w : Sq} (hw : InY w) :
    ∃ x, 0 < x ∧ x ≤ 1 ∧ itin β x = w := by
  have hb : 0 < β := by linarith
  have hu := V_unit hβ1 hβ2 hU
  have hp := V_pos hβ1 hβ2 hU hper
  have hT : ∀ s, InY s → T β (V β s) = V β (sh 1 s) ∧ (⌊β * V β s⌋ = 1 ↔ s 0 = true) := by
    intro s hs
    have e := V_sh hβ1 s 0
    simp only [sh_zero, zero_add] at e
    have h1 := hp _ (InY_sh hs 1); have h2 := (hu _ (InY_sh hs 1)).2
    have v0 := hp s hs; have v1 := (hu s hs).2
    cases hs0 : s 0
    · rw [hs0] at e; simp only [dv, Bool.false_eq_true, if_false] at e
      have hbt : β * V β s < 1 := by rw [e]; field_simp; linarith
      refine ⟨by rw [T_lo hβ1 hβ2 v0 hbt, e]; field_simp; ring, ?_⟩
      rw [digit_iff hβ1 hβ2 v0 v1]; simp; linarith
    · rw [hs0] at e; simp only [dv, if_true] at e
      have hbt : 1 ≤ β * V β s := by rw [e]; field_simp; linarith
      refine ⟨by rw [T_hi hβ1 hβ2 hbt v1, e]; field_simp; ring, ?_⟩
      rw [digit_iff hβ1 hβ2 v0 v1]; simpa using hbt
  have horb : ∀ k, (T β)^[k] (V β w) = V β (sh k w) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, (hT _ (InY_sh hw k)).1, sh_sh, Nat.add_comm]
  refine ⟨V β w, hp w hw, (hu w hw).2, ?_⟩
  funext k
  simp only [itin, horb]
  have := (hT _ (InY_sh hw k)).2
  simp only [sh_apply, zero_add] at this
  cases hk : w k <;> simp_all

end realise

end NB
