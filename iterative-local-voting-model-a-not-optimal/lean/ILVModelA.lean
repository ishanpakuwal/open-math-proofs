import Mathlib

open Real Finset

namespace ILV

variable {ι : Type*} [Fintype ι]

/-- First-order Model A direction: the point of the unit `L_q` ball minimising
`∑ g i * z i` (q the conjugate exponent of p). -/
noncomputable def holderDir (p : ℝ) (g : ι → ℝ) : ι → ℝ :=
  fun i => -(Real.sign (g i)) * |g i| ^ (p - 1) / ((∑ j, |g j| ^ p) ^ (1/p)) ^ (p - 1)

lemma sign_mul_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h, abs_of_pos h]

lemma abs_sign_mul (x y : ℝ) (hy : 0 ≤ y) (hx : x ≠ 0) : |Real.sign x * y| = y := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [Real.sign_of_neg h, abs_of_nonneg hy]
  · simp [Real.sign_of_pos h, abs_of_nonneg hy]

theorem holderDir_spec (p : ℝ) (hp : 1 < p) (g : ι → ℝ) (hg : ∃ i, g i ≠ 0) :
    (∑ i, |holderDir p g i| ^ p.conjExponent = 1) ∧
    (∑ i, g i * holderDir p g i = -((∑ j, |g j| ^ p) ^ (1/p))) ∧
    (∀ z : ι → ℝ, ∑ i, |z i| ^ p.conjExponent ≤ 1 →
        -((∑ j, |g j| ^ p) ^ (1/p)) ≤ ∑ i, g i * z i) := by
  set S := ∑ j, |g j| ^ p with hS
  set q := p.conjExponent with hqdef
  have hp0 : 0 < p := by linarith
  have hq1 : 1 < q := (Real.HolderConjugate.conjExponent hp).symm.lt
  have hq0 : 0 < q := by linarith
  have hpq : (p - 1) * q = p := by
    rw [hqdef, Real.conjExponent]; field_simp
  obtain ⟨i0, hi0⟩ := hg
  have hSpos : 0 < S := by
    have : 0 < |g i0| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hi0) p
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => |g j| ^ p)
      (fun j _ => by positivity) (Finset.mem_univ i0))
  set P := S ^ (1/p) with hP
  have hPpos : 0 < P := by positivity
  have hPp : P ^ p = S := by
    rw [hP, ← Real.rpow_mul hSpos.le]; field_simp; simp
  have hPpm1 : 0 < P ^ (p - 1) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- ∑ |d|^q = ∑ |g|^p / P^p = 1
    have : ∀ i, |holderDir p g i| ^ q = |g i| ^ p / S := by
      intro i
      unfold holderDir
      rw [abs_div, abs_of_pos hPpm1]
      by_cases hgi : g i = 0
      · simp [hgi, Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow hq0.ne',
          Real.zero_rpow hp0.ne']
      · rw [show -Real.sign (g i) * |g i| ^ (p - 1) = Real.sign (g i) * (-(|g i| ^ (p-1))) by ring]
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ |g i| ^ (p-1))]
        have hs : |Real.sign (g i)| = 1 := by
          rcases lt_or_gt_of_ne hgi with h | h
          · simp [Real.sign_of_neg h]
          · simp [Real.sign_of_pos h]
        rw [hs, one_mul, Real.div_rpow (by positivity) hPpm1.le, ← Real.rpow_mul (abs_nonneg _),
          ← Real.rpow_mul hPpos.le, hpq, hPp]
    simp_rw [this, ← Finset.sum_div, ← hS]
    exact div_self hSpos.ne'
  · have : ∀ i, g i * holderDir p g i = -(|g i| ^ p) / P ^ (p - 1) := by
      intro i
      unfold holderDir
      by_cases hgi : g i = 0
      · simp [hgi, Real.zero_rpow hp0.ne']
      · have hpos : 0 < |g i| := abs_pos.mpr hgi
        have e1 : |g i| ^ p = |g i| * |g i| ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add hpos, Real.rpow_one]
        have e2 : g i * (-Real.sign (g i) * |g i| ^ (p - 1)) = -((Real.sign (g i) * g i) * |g i| ^ (p - 1)) := by ring
        rw [mul_div_assoc', e2, sign_mul_abs, e1]
    simp_rw [this, ← Finset.sum_div, Finset.sum_neg_distrib, ← hS, ← hPp]
    rw [neg_div, show P ^ p / P ^ (p-1) = P by
      rw [← Real.rpow_sub hPpos]; simp]
  · intro z hz
    have h := Real.inner_le_Lp_mul_Lq Finset.univ (fun i => -g i) z (Real.HolderConjugate.conjExponent hp)
    simp only [abs_neg] at h
    have hz' : (∑ i, |z i| ^ q) ^ (1/q) ≤ 1 := by
      apply Real.rpow_le_one (by positivity) hz (by positivity)
    have : (∑ i, -g i * z i) ≤ P := by
      calc (∑ i, -g i * z i) ≤ P * (∑ i, |z i| ^ q) ^ (1/q) := h
        _ ≤ P * 1 := by gcongr
        _ = P := mul_one P
    have e : ∑ i, -g i * z i = -(∑ i, g i * z i) := by
      rw [← Finset.sum_neg_distrib]; congr 1; funext i; ring
    linarith


/-- `|x|^q` is strictly midpoint-convex on ℝ for q > 1. -/
lemma abs_rpow_mid_lt (q : ℝ) (hq : 1 < q) (a b : ℝ) (hab : a ≠ b) :
    |(a + b)/2| ^ q < (|a| ^ q + |b| ^ q) / 2 := by
  have hsc := strictConvexOn_rpow hq
  by_cases h : |a| = |b|
  · -- then a = -b, midpoint 0
    have hb : a = -b := by
      rcases abs_eq_abs.mp h with h' | h'
      · exact absurd h' hab
      · exact h'
    subst hb
    have hb0 : b ≠ 0 := by intro h0; apply hab; simp [h0]
    simp only [neg_add_cancel, zero_div, abs_zero, abs_neg]
    rw [Real.zero_rpow (by linarith)]
    have : 0 < |b| ^ q := Real.rpow_pos_of_pos (abs_pos.mpr hb0) q
    linarith
  · have h1 : |(a + b)/2| ≤ (|a| + |b|)/2 := by
      rw [abs_div, abs_two]; gcongr; exact abs_add_le a b
    have h2 : ((|a| + |b|)/2) ^ q < (|a| ^ q + |b| ^ q) / 2 := by
      have := hsc.2 (Set.mem_Ici.mpr (abs_nonneg a)) (Set.mem_Ici.mpr (abs_nonneg b)) h
        (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
      simp only [smul_eq_mul] at this
      convert this using 2 <;> ring
    calc |(a + b)/2| ^ q ≤ ((|a| + |b|)/2) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
      _ < _ := h2

/-- Uniqueness: `holderDir p g` is the only minimiser of `∑ g i z i` over the unit
`L_q` ball. -/
theorem holderDir_unique (p : ℝ) (hp : 1 < p) (g : ι → ℝ) (hg : ∃ i, g i ≠ 0)
    (z : ι → ℝ) (hz : ∑ i, |z i| ^ p.conjExponent ≤ 1)
    (hmin : ∑ i, g i * z i ≤ ∑ i, g i * holderDir p g i) : z = holderDir p g := by
  obtain ⟨hd1, hd2, hd3⟩ := holderDir_spec p hp g hg
  set d := holderDir p g
  set q := p.conjExponent with hqdef
  set P := (∑ j, |g j| ^ p) ^ (1/p)
  have hq1 : 1 < q := (Real.HolderConjugate.conjExponent hp).symm.lt
  have hPpos : 0 < P := by
    obtain ⟨i0, hi0⟩ := hg
    have : 0 < ∑ j, |g j| ^ p := lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi0) p)
      (Finset.single_le_sum (f := fun j => |g j| ^ p) (fun j _ => by positivity) (Finset.mem_univ i0))
    positivity
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ d j := by
    by_contra h; push_neg at h; exact hne (funext h)
  set m : ι → ℝ := fun i => (z i + d i) / 2
  have hgm : ∑ i, g i * m i = -P := by
    have : ∑ i, g i * m i = ((∑ i, g i * z i) + ∑ i, g i * d i) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]; congr 1; funext i; simp [m]; ring
    have hzl := hd3 z hz
    rw [this]; linarith
  have hlt : ∑ i, |m i| ^ q < 1 := by
    have hle : ∀ i, |m i| ^ q ≤ (|z i| ^ q + |d i| ^ q) / 2 := by
      intro i
      by_cases h : z i = d i
      · simp [m, h]
      · exact (abs_rpow_mid_lt q hq1 _ _ h).le
    have hlt1 : |m j| ^ q < (|z j| ^ q + |d j| ^ q) / 2 := abs_rpow_mid_lt q hq1 _ _ hj
    calc ∑ i, |m i| ^ q < ∑ i, (|z i| ^ q + |d i| ^ q) / 2 :=
          Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt1⟩
      _ = ((∑ i, |z i| ^ q) + ∑ i, |d i| ^ q) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ 1 := by rw [hd1]; linarith
  -- m ≠ 0 since its value is -P < 0
  set L := (∑ i, |m i| ^ q) ^ (1/q)
  have hSm : 0 < ∑ i, |m i| ^ q := by
    by_contra h0; push_neg at h0
    have hz0 : ∀ i, m i = 0 := by
      intro i
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ |m k| ^ q := fun k _ => by positivity
      have h00 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm h0 (Finset.sum_nonneg hnn)) i (Finset.mem_univ i)
      have := (Real.rpow_eq_zero (abs_nonneg _) (by linarith)).mp h00
      exact abs_eq_zero.mp this
    have : ∑ i, g i * m i = 0 := by simp [hz0]
    linarith
  have hL0 : 0 < L := by positivity
  have hL1 : L < 1 := Real.rpow_lt_one (by positivity) hlt (by positivity)
  -- scaled point m / L is in the ball and does better than the minimum
  have hball : ∑ i, |m i / L| ^ q ≤ 1 := by
    have : ∀ i, |m i / L| ^ q = |m i| ^ q / L ^ q := by
      intro i; rw [abs_div, abs_of_pos hL0, Real.div_rpow (abs_nonneg _) hL0.le]
    simp_rw [this, ← Finset.sum_div]
    have hLq : L ^ q = ∑ i, |m i| ^ q := by
      rw [← Real.rpow_mul hSm.le]; field_simp; simp
    rw [hLq, div_self hSm.ne']
  have := hd3 _ hball
  have e : ∑ i, g i * (m i / L) = (∑ i, g i * m i) / L := by
    rw [Finset.sum_div]; congr 1; funext i; ring
  rw [e, hgm] at this
  rw [le_div_iff₀ hL0] at this
  nlinarith

end ILV

open Real



/-- log of h as a function of a = 2^s. -/
noncomputable def L (q a : ℝ) : ℝ := Real.log (a + 1) - (1/q) * Real.log (a ^ q + 1)

lemma L_strictAnti (q : ℝ) (hq : 1 < q) : StrictAntiOn (L q) (Set.Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 1)
  · intro a ha
    have ha1 : (1:ℝ) ≤ a := ha
    apply ContinuousAt.continuousWithinAt
    unfold L
    apply ContinuousAt.sub
    · exact ContinuousAt.log (f := fun x : ℝ => x + 1) (by fun_prop) (by linarith)
    · apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log
      · exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).add continuousAt_const
      · positivity
  · intro a ha
    rw [interior_Ici] at ha
    have ha1 : (1:ℝ) < a := ha
    have ha0 : 0 < a := by linarith
    have d1 : HasDerivAt (fun a : ℝ => Real.log (a+1)) (1/(a+1)) a := by
      have := ((hasDerivAt_id a).add_const 1).log (by simp; linarith)
      simpa using this
    have d2 : HasDerivAt (fun a : ℝ => Real.log (a^q+1)) ((q * a^(q-1)) / (a^q+1)) a :=
      ((Real.hasDerivAt_rpow_const (x := a) (p := q) (Or.inl ha0.ne')).add_const 1).log
        (by positivity)
    have hd : HasDerivAt (L q) (1/(a+1) - (1/q) * ((q * a^(q-1)) / (a^q+1))) a :=
      d1.sub (d2.const_mul (1/q))
    rw [hd.deriv]
    have hq0 : 0 < q := by linarith
    have hapos : 0 < a ^ q := by positivity
    have key : a ^ q = a * a ^ (q - 1) := by
      rw [← Real.rpow_one_add' ha0.le (by linarith)]; ring_nf
    have hgt : 1 < a ^ (q - 1) := Real.one_lt_rpow ha1 (by linarith)
    have e : 1/(a+1) - (1/q) * ((q * a^(q-1)) / (a^q+1))
        = (1 - a^(q-1)) / ((a+1) * (a^q+1)) := by
      field_simp
      rw [key]; ring
    rw [e]
    apply div_neg_of_neg_of_pos (by linarith)
    positivity

/-- h as a function of s: h(s) = (2^s + 1) / ((2^s)^q + 1)^(1/q). -/
noncomputable def h (q s : ℝ) : ℝ := ((2:ℝ)^s + 1) / (((2:ℝ)^s)^q + 1) ^ (1/q)

lemma h_eq_exp (q s : ℝ) (hq : 0 < q) : h q s = Real.exp (L q ((2:ℝ)^s)) := by
  unfold h L
  have h2 : 0 < (2:ℝ)^s := by positivity
  rw [Real.exp_sub, Real.exp_log (by linarith), Real.rpow_def_of_pos (by positivity), mul_comm]
  congr 1; rw [Real.rpow_def_of_pos (by positivity), mul_comm]

lemma h_strictAnti (q : ℝ) (hq : 1 < q) : StrictAntiOn (h q) (Set.Ioi 0) := by
  intro s hs t ht hst
  rw [h_eq_exp q s (by linarith), h_eq_exp q t (by linarith)]
  apply Real.exp_lt_exp.mpr
  apply L_strictAnti q hq
  · exact Real.one_le_rpow (by norm_num) (le_of_lt hs)
  · exact Real.one_le_rpow (by norm_num) (le_of_lt ht)
  · exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hst

/-- The key inequality: for 1 < p, p ≠ 2, with q the dual exponent,
h((p-1)^2) ≠ h(p-1). -/
theorem h_ne (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    h (p/(p-1)) ((p-1)^2) ≠ h (p/(p-1)) (p-1) := by
  have hq : 1 < p/(p-1) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hs : (p-1)^2 ≠ p-1 := by
    intro h; have : (p-1)*(p-2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact hp2 (by linarith)
  intro heq
  exact hs ((h_strictAnti _ hq).injOn (by simp; positivity) (by simp; linarith) heq)


/-! ## Direction fields at the origin for the three atoms -/

/-- q-norm of a plane vector. -/
noncomputable def nrm (q : ℝ) (x : Fin 2 → ℝ) : ℝ := (|x 0| ^ q + |x 1| ^ q) ^ (1/q)

/-- Unnormalised move towards the voter, with exponent e, for u = x - x_v:
coordinate i is -sign(u_i) |u_i|^e. Model B uses e = p-1 (the gradient), Model A
uses e = (p-1)^2 (the best point of the q-ball to first order). -/
noncomputable def pw (e : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => -(Real.sign (u i)) * |u i| ^ e

/-- Normalised to q-norm 1. -/
noncomputable def dir (q e : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => pw e u i / nrm q (pw e u)

/-- Mean direction at the origin for atoms (2,1), (1,2) of weight w and (-1,-1) of
weight 1-2w (so u = -x_v). -/
noncomputable def drift (q e w : ℝ) : Fin 2 → ℝ := fun i =>
  w * dir q e ![-2, -1] i + w * dir q e ![-1, -2] i + (1 - 2*w) * dir q e ![1, 1] i

lemma dir_a (q e : ℝ) (hq : 0 < q) :
    dir q e ![-2, -1] = ![(2:ℝ)^e / (((2:ℝ)^e)^q + 1) ^ (1/q), 1 / (((2:ℝ)^e)^q + 1) ^ (1/q)] := by
  have h2 : (0:ℝ) < 2^e := by positivity
  funext i; fin_cases i <;>
    simp [dir, pw, nrm, Real.sign_of_neg, abs_of_pos h2, Real.one_rpow, abs_of_pos]

lemma dir_b (q e : ℝ) (hq : 0 < q) :
    dir q e ![-1, -2] = ![1 / (((2:ℝ)^e)^q + 1) ^ (1/q), (2:ℝ)^e / (((2:ℝ)^e)^q + 1) ^ (1/q)] := by
  have h2 : (0:ℝ) < 2^e := by positivity
  funext i; fin_cases i <;>
    simp [dir, pw, nrm, Real.sign_of_neg, abs_of_pos h2, Real.one_rpow, add_comm]

lemma dir_c (q e : ℝ) (hq : 0 < q) :
    dir q e ![1, 1] = ![-1 / ((2:ℝ) ^ (1/q)), -1 / ((2:ℝ) ^ (1/q))] := by
  funext i; fin_cases i <;> simp [dir, pw, nrm, Real.sign_of_pos, Real.one_rpow] <;> norm_num

lemma drift_eq (q e w : ℝ) (hq : 0 < q) (i : Fin 2) :
    drift q e w i = w * h q e - (1 - 2*w) / (2:ℝ) ^ (1/q) := by
  fin_cases i <;> simp [drift, dir_a q e hq, dir_b q e hq, dir_c q e hq, h] <;> ring

/-- Main algebraic theorem: for every 1 < p, p ≠ 2 (q = p/(p-1)) there is a weight
w ∈ (0, 1/2) for which the Model B field (minus the gradient of the expected cost)
vanishes at the origin, while the Model A drift does not. -/
theorem modelA_drift_ne (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ w : ℝ, 0 < w ∧ w < 1/2 ∧
      (∀ i, drift (p/(p-1)) (p-1) w i = 0) ∧ (∀ i, drift (p/(p-1)) ((p-1)^2) w i ≠ 0) := by
  set q := p/(p-1) with hqdef
  have hq : 1 < q := by rw [hqdef, lt_div_iff₀ (by linarith)]; linarith
  set c := 1 / (2:ℝ) ^ (1/q) with hc
  have hc0 : 0 < c := by positivity
  have hh : 0 < h q (p-1) := by unfold h; positivity
  refine ⟨c / (h q (p-1) + 2*c), by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · intro i
    rw [drift_eq q _ _ (by linarith)]
    have : (1 - 2 * (c / (h q (p-1) + 2*c))) / (2:ℝ)^(1/q) = (1 - 2 * (c / (h q (p-1) + 2*c))) * c := by
      rw [hc]; ring
    rw [this]; field_simp; ring
  · intro i
    rw [drift_eq q _ _ (by linarith)]
    intro h0
    have hne := h_ne p hp hp2
    rw [← hqdef] at hne
    have : (1 - 2 * (c / (h q (p-1) + 2*c))) / (2:ℝ)^(1/q) = (1 - 2 * (c / (h q (p-1) + 2*c))) * c := by
      rw [hc]; ring
    rw [this] at h0
    field_simp at h0
    apply hne
    have hc' : c ≠ 0 := hc0.ne'
    nlinarith [h0]


namespace ILV

open Real Finset Filter Topology

/-- The `L_p` norm on the plane. -/
noncomputable def pn (p : ℝ) (u : Fin 2 → ℝ) : ℝ := (∑ i, |u i| ^ p) ^ (1/p)

/-- Gradient of `pn p` at `u` (for `u ≠ 0`). -/
noncomputable def gr (p : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => -holderDir p u i

/-- Model A first-order direction for relative position `u = x - x_v`: the
point of the unit `L_q` ball minimising `gr p u · z`. -/
noncomputable def dA (p : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ := holderDir p (gr p u)

/-- Unit `L_q` ball (q the conjugate exponent of p). -/
def Bq (p : ℝ) : Set (Fin 2 → ℝ) := {z | ∑ i, |z i| ^ p.conjExponent ≤ 1}

lemma pn_nonneg (p : ℝ) (u : Fin 2 → ℝ) : 0 ≤ pn p u := by unfold pn; positivity

/-- Tangent (subgradient) inequality, from Hölder. -/
theorem tangent' (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (hu : ∃ i, u i ≠ 0) (y : Fin 2 → ℝ) :
    pn p u + ∑ i, gr p u i * y i ≤ pn p (u + y) := by
  obtain ⟨h1, h2, _⟩ := holderDir_spec p hp u hu
  have hH := Real.inner_le_Lp_mul_Lq Finset.univ (gr p u) (u + y)
    (Real.HolderConjugate.conjExponent hp).symm
  have hg1 : ∑ i, |gr p u i| ^ p.conjExponent = 1 := by simpa [gr, abs_neg] using h1
  rw [hg1, Real.one_rpow, one_mul] at hH
  have hgu : ∑ i, gr p u i * u i = pn p u := by
    have : ∑ i, gr p u i * u i = -(∑ i, u i * holderDir p u i) := by
      rw [← Finset.sum_neg_distrib]; congr 1; funext i; simp [gr]; ring
    rw [this, h2, neg_neg]; rfl
  have e : ∑ i, gr p u i * (u + y) i = ∑ i, gr p u i * u i + ∑ i, gr p u i * y i := by
    rw [← Finset.sum_add_distrib]; congr 1; funext i; simp [Pi.add_apply]; ring
  rw [e, hgu] at hH
  simpa [pn] using hH

lemma Bq_isCompact (p : ℝ) (hp : 1 < p) : IsCompact (Bq p) := by
  have hq : 0 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.pos
  apply Metric.isCompact_of_isClosed_isBounded
  · apply isClosed_le _ continuous_const
    exact continuous_finsetSum _ fun i _ =>
      (continuous_apply i).abs.rpow_const fun _ => Or.inr hq.le
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun z hz => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    have : |z i| ^ p.conjExponent ≤ 1 := le_trans
      (Finset.single_le_sum (f := fun j => |z j| ^ p.conjExponent) (fun j _ => by positivity)
        (Finset.mem_univ i)) hz
    by_contra h; push_neg at h
    have := Real.one_lt_rpow h hq
    linarith

lemma dA_mem (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (hu : ∃ i, gr p u i ≠ 0) : dA p u ∈ Bq p :=
  (holderDir_spec p hp (gr p u) hu).1.le


theorem tangent (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (y : Fin 2 → ℝ) :
    pn p u + ∑ i, gr p u i * y i ≤ pn p (u + y) := by
  by_cases hu : ∃ i, u i ≠ 0
  · exact tangent' p hp u hu y
  · push_neg at hu
    have hu0 : u = 0 := funext hu
    subst hu0
    have : ∀ i, gr p 0 i = 0 := by intro i; simp [gr, holderDir]
    have h0 : pn p 0 = 0 := by
      have hp0 : 0 < p := by linarith
      simp [pn, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.mpr hp0).ne']
    simp only [this, zero_mul, Finset.sum_const_zero, add_zero, h0, zero_add]
    exact pn_nonneg p y

lemma continuousAt_sign_of_ne {t : ℝ} (ht : t ≠ 0) : ContinuousAt Real.sign t := by
  rcases lt_or_gt_of_ne ht with h | h
  · apply (continuousAt_const (y := (-1:ℝ))).congr
    filter_upwards [eventually_lt_nhds h] with s hs
    rw [Real.sign_of_neg hs]
  · apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [eventually_gt_nhds h] with s hs
    rw [Real.sign_of_pos hs]

lemma continuousAt_holderDir (p : ℝ) (hp : 1 < p) (g : Fin 2 → ℝ) (hg : ∀ i, g i ≠ 0) :
    ContinuousAt (holderDir p) g := by
  have hp0 : 0 < p := by linarith
  have hS : 0 < ∑ j, |g j| ^ p := by
    have : 0 < |g 0| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr (hg 0)) p
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => |g j| ^ p)
      (fun j _ => by positivity) (Finset.mem_univ 0))
  rw [continuousAt_pi]
  intro i
  unfold holderDir
  apply ContinuousAt.div
  · apply ContinuousAt.mul
    · exact (ContinuousAt.comp (g := Real.sign) (f := fun x : Fin 2 → ℝ => x i)
        (continuousAt_sign_of_ne (hg i)) (continuous_apply i).continuousAt).neg
    · exact ((continuous_apply i).abs.rpow_const fun _ => Or.inr (by linarith)).continuousAt
  · apply ContinuousAt.rpow_const (f := fun x : Fin 2 → ℝ => (∑ j, |x j| ^ p) ^ (1/p)) _ (Or.inl ?_)
    · apply ContinuousAt.rpow_const (f := fun x : Fin 2 → ℝ => ∑ j, |x j| ^ p) _ (Or.inl hS.ne')
      exact (continuous_finsetSum _ fun j _ =>
        (continuous_apply j).abs.rpow_const fun _ => Or.inr hp0.le).continuousAt
    · positivity
  · have : 0 < ((∑ j, |g j| ^ p) ^ (1/p)) ^ (p - 1) := by positivity
    exact this.ne'

lemma gr_ne (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (hu : ∀ i, u i ≠ 0) (i : Fin 2) : gr p u i ≠ 0 := by
  have hp0 : 0 < p := by linarith
  have hS : 0 < ∑ j, |u j| ^ p := by
    have : 0 < |u 0| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr (hu 0)) p
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => |u j| ^ p)
      (fun j _ => by positivity) (Finset.mem_univ 0))
  simp only [gr, holderDir, neg_div, neg_neg, neg_mul]
  apply div_ne_zero
  · apply mul_ne_zero
    · rcases lt_or_gt_of_ne (hu i) with h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    · exact (Real.rpow_pos_of_pos (abs_pos.mpr (hu i)) _).ne'
  · positivity

lemma continuousAt_gr (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (hu : ∀ i, u i ≠ 0) :
    ContinuousAt (gr p) u := by
  have := continuousAt_holderDir p hp u hu
  rw [continuousAt_pi] at this ⊢
  intro i; exact (this i).neg

lemma continuousAt_dA (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (hu : ∀ i, u i ≠ 0) :
    ContinuousAt (dA p) u :=
  (continuousAt_holderDir p hp (gr p u) (gr_ne p hp u hu)).comp (continuousAt_gr p hp u hu)

/-- The key comparison: if `z` does at least as well as `dA p u` at radius `r`, then
`gr p u · z ≤ gr p (u + r dA) · dA`. -/
lemma compare (p : ℝ) (hp : 1 < p) (u z : Fin 2 → ℝ) (r : ℝ) (hr : 0 < r)
    (hopt : pn p (u + r • z) ≤ pn p (u + r • dA p u)) :
    ∑ i, gr p u i * z i ≤ ∑ i, gr p (u + r • dA p u) i * dA p u i := by
  have t1 := tangent p hp u (r • z)
  have t2 := tangent p hp (u + r • dA p u) (-(r • dA p u))
  simp only [add_neg_cancel_right] at t2
  have e1 : ∑ i, gr p u i * (r • z) i = r * ∑ i, gr p u i * z i := by
    rw [Finset.mul_sum]; congr 1; funext i; simp; ring
  have e2 : ∑ i, gr p (u + r • dA p u) i * (-(r • dA p u)) i
      = -(r * ∑ i, gr p (u + r • dA p u) i * dA p u i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; congr 1; funext i; simp; ring
  rw [e1] at t1; rw [e2] at t2
  have : r * ∑ i, gr p u i * z i ≤ r * ∑ i, gr p (u + r • dA p u) i * dA p u i := by linarith
  exact le_of_mul_le_mul_left this hr

/-- Uniform closeness of the exact local step to the first-order direction. -/
theorem step_close (p : ℝ) (hp : 1 < p) (U : Set (Fin 2 → ℝ)) (hU : IsCompact U)
    (hU0 : ∀ u ∈ U, ∀ i, u i ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ → ∀ u ∈ U, ∀ z ∈ Bq p,
      pn p (u + r • z) ≤ pn p (u + r • dA p u) → dist z (dA p u) < δ := by
  by_contra hcon
  push_neg at hcon
  have hseq : ∀ n : ℕ, ∃ r, 0 < r ∧ r < 1/((n:ℝ)+1) ∧ ∃ u ∈ U, ∃ z ∈ Bq p,
      pn p (u + r • z) ≤ pn p (u + r • dA p u) ∧ δ ≤ dist z (dA p u) :=
    fun n => hcon (1/((n:ℝ)+1)) (by positivity)
  choose r hr0 hr1 u hu z hz hopt hfar using hseq
  have hK : IsCompact (U ×ˢ Bq p) := hU.prod (Bq_isCompact p hp)
  obtain ⟨⟨ub, zb⟩, hmem, φ, hφ, hlim⟩ :=
    hK.tendsto_subseq (x := fun n => (u n, z n)) (fun n => ⟨hu n, hz n⟩)
  obtain ⟨hub, hzb⟩ := hmem
  have hu_lim : Tendsto (fun n => u (φ n)) atTop (𝓝 ub) := (continuous_fst.tendsto _).comp hlim
  have hz_lim : Tendsto (fun n => z (φ n)) atTop (𝓝 zb) := (continuous_snd.tendsto _).comp hlim
  have hr_lim : Tendsto (fun n => r (φ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := h1.comp hφ.tendsto_atTop
    apply squeeze_zero (fun n => (hr0 (φ n)).le) (fun n => (hr1 (φ n)).le) h2
  have hub0 := hU0 ub hub
  have hd_lim : Tendsto (fun n => dA p (u (φ n))) atTop (𝓝 (dA p ub)) :=
    (continuousAt_dA p hp ub hub0).tendsto.comp hu_lim
  have hw_lim : Tendsto (fun n => u (φ n) + r (φ n) • dA p (u (φ n))) atTop (𝓝 ub) := by
    have := hu_lim.add (hr_lim.smul hd_lim)
    simpa using this
  have hg1 : Tendsto (fun n => gr p (u (φ n))) atTop (𝓝 (gr p ub)) :=
    (continuousAt_gr p hp ub hub0).tendsto.comp hu_lim
  have hg2 : Tendsto (fun n => gr p (u (φ n) + r (φ n) • dA p (u (φ n)))) atTop (𝓝 (gr p ub)) :=
    (continuousAt_gr p hp ub hub0).tendsto.comp hw_lim
  have hdot : ∀ (a b : ℕ → Fin 2 → ℝ) (A B : Fin 2 → ℝ), Tendsto a atTop (𝓝 A) →
      Tendsto b atTop (𝓝 B) → Tendsto (fun n => ∑ i, a n i * b n i) atTop (𝓝 (∑ i, A i * B i)) := by
    intro a b A B ha hb
    apply tendsto_finsetSum
    intro i _
    exact ((continuous_apply i).tendsto A |>.comp ha).mul ((continuous_apply i).tendsto B |>.comp hb)
  have hL := hdot _ _ _ _ hg1 hz_lim
  have hR := hdot _ _ _ _ hg2 hd_lim
  have hineq : ∑ i, gr p ub i * zb i ≤ ∑ i, gr p ub i * dA p ub i :=
    le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n =>
      compare p hp (u (φ n)) (z (φ n)) (r (φ n)) (hr0 (φ n)) (hopt (φ n)))
  have hgne : ∃ i, gr p ub i ≠ 0 := ⟨0, gr_ne p hp ub hub0 0⟩
  have heq : zb = dA p ub := holderDir_unique p hp (gr p ub) hgne zb hzb hineq
  have hdist : Tendsto (fun n => dist (z (φ n)) (dA p (u (φ n)))) atTop (𝓝 (dist zb (dA p ub))) :=
    hz_lim.dist hd_lim
  rw [heq, dist_self] at hdist
  have := (hdist.eventually (gt_mem_nhds hδ))
  obtain ⟨n, hn⟩ := this.exists
  exact absurd (hfar (φ n)) (not_le.mpr hn)

end ILV

namespace ILV

open Real

lemma holderDir_smul (p : ℝ) (hp : 1 < p) (c : ℝ) (hc : 0 < c) (g : Fin 2 → ℝ) :
    holderDir p (c • g) = holderDir p g := by
  have hp0 : 0 < p := by linarith
  funext i
  unfold holderDir
  simp only [Pi.smul_apply, smul_eq_mul]
  have hs : ∀ t : ℝ, Real.sign (c * t) = Real.sign t := by
    intro t
    rcases lt_trichotomy t 0 with h | h | h
    · rw [Real.sign_of_neg (by nlinarith), Real.sign_of_neg h]
    · simp [h]
    · rw [Real.sign_of_pos (by positivity), Real.sign_of_pos h]
  have ha : ∀ t : ℝ, |c * t| = c * |t| := fun t => by rw [abs_mul, abs_of_pos hc]
  simp_rw [hs, ha, Real.mul_rpow hc.le (abs_nonneg _)]
  rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow hc.le (by positivity)]
  have hcp : 0 < c ^ (p - 1) := by positivity
  field_simp

/-- `gr p u` is a positive multiple of `sign(u)|u|^(p-1)`. -/
lemma gr_eq_smul (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (hu : ∃ i, u i ≠ 0) :
    gr p u = (1 / ((∑ j, |u j| ^ p) ^ (1/p)) ^ (p - 1)) • (fun i => Real.sign (u i) * |u i| ^ (p-1)) := by
  funext i; simp [gr, holderDir]; ring

lemma dA_eq (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (hu : ∃ i, u i ≠ 0) :
    dA p u = holderDir p (fun i => Real.sign (u i) * |u i| ^ (p-1)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨i0, hi0⟩ := hu
  have hS : 0 < ∑ j, |u j| ^ p := lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi0) p)
    (Finset.single_le_sum (f := fun j => |u j| ^ p) (fun j _ => by positivity) (Finset.mem_univ i0))
  rw [dA, gr_eq_smul p hp u ⟨i0, hi0⟩, holderDir_smul p hp _ (by positivity)]

end ILV

namespace ILV

open Real

/-- Sum of coordinates. -/
def S2 (z : Fin 2 → ℝ) : ℝ := z 0 + z 1

lemma holderDir_two (p : ℝ) (hp : 1 < p) (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    holderDir p ![a, b] = ![-(Real.sign a) * |a| ^ (p-1) / ((|a| ^ p + |b| ^ p) ^ (1/p)) ^ (p-1),
      -(Real.sign b) * |b| ^ (p-1) / ((|a| ^ p + |b| ^ p) ^ (1/p)) ^ (p-1)] := by
  funext i; fin_cases i <;> simp [holderDir, Fin.sum_univ_two]

lemma sgn_m2 : Real.sign (-2:ℝ) = -1 := Real.sign_of_neg (by norm_num)
lemma sgn_m1 : Real.sign (-1:ℝ) = -1 := Real.sign_of_neg (by norm_num)
lemma sgn_1 : Real.sign (1:ℝ) = 1 := Real.sign_of_pos (by norm_num)

/-- Values at the centre of the first cluster: relative position u = (-2,-1). -/
lemma S2_gr_a1 (p : ℝ) (hp : 1 < p) :
    S2 (gr p ![-2, -1]) = -h p.conjExponent (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hq : p.conjExponent = p / (p - 1) := rfl
  have hq1 : 1 / p.conjExponent = (p - 1) / p := by rw [hq]; field_simp
  have h2 : (0:ℝ) < 2 := by norm_num
  have e1 : ((2:ℝ) ^ (p - 1)) ^ p.conjExponent = 2 ^ p := by
    rw [← Real.rpow_mul h2.le, hq]; congr 1; field_simp
  have e2 : (((2:ℝ) ^ p + 1) ^ (1/p)) ^ (p - 1) = ((2:ℝ) ^ p + 1) ^ (1 / p.conjExponent) := by
    rw [← Real.rpow_mul (by positivity), hq1]; congr 1; ring
  simp only [S2, gr, holderDir, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, sgn_m2, sgn_m1, abs_neg, abs_two, abs_one, Real.one_rpow]
  rw [e2]; unfold h; rw [e1]; ring

lemma S2_dA_a1 (p : ℝ) (hp : 1 < p) :
    S2 (dA p ![-2, -1]) = h p.conjExponent ((p - 1)^2) := by
  have hp0 : 0 < p := by linarith
  have hq : p.conjExponent = p / (p - 1) := rfl
  have hq1 : 1 / p.conjExponent = (p - 1) / p := by rw [hq]; field_simp
  have h2 : (0:ℝ) < 2 := by norm_num
  rw [dA_eq p hp _ ⟨0, by simp⟩]
  have hpos : (0:ℝ) < 2 ^ (p-1) := by positivity
  have ev : (fun i => Real.sign (![(-2:ℝ), -1] i) * |![(-2:ℝ), -1] i| ^ (p-1))
      = ![-(2 ^ (p-1)), -1] := by
    funext i; fin_cases i <;> simp [sgn_m2, sgn_m1]
  rw [ev]
  have sn : Real.sign (-(2:ℝ) ^ (p-1)) = -1 := Real.sign_of_neg (by linarith)
  have e0 : ((2:ℝ) ^ (p - 1)) ^ (p - 1) = 2 ^ ((p-1)^2) := by
    rw [← Real.rpow_mul h2.le]; ring_nf
  have e1 : ((2:ℝ) ^ (p - 1)) ^ p = 2 ^ ((p-1) * p) := by rw [← Real.rpow_mul h2.le]
  have e3 : ((2:ℝ) ^ ((p - 1)^2)) ^ p.conjExponent = 2 ^ ((p-1) * p) := by
    rw [← Real.rpow_mul h2.le, hq]; congr 1; field_simp
  have e2 : (((2:ℝ) ^ ((p-1) * p) + 1) ^ (1/p)) ^ (p - 1) = ((2:ℝ) ^ ((p-1) * p) + 1) ^ (1 / p.conjExponent) := by
    rw [← Real.rpow_mul (by positivity), hq1]; congr 1; ring
  simp only [S2, holderDir, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, sn, sgn_m1, abs_neg, abs_of_pos hpos, abs_one, Real.one_rpow, e0, e1]
  rw [e2]; unfold h; rw [e3]; ring

lemma gr_a3 (p : ℝ) (hp : 1 < p) (i : Fin 2) :
    gr p ![1, 1] i = 1 / (2:ℝ) ^ (1 / p.conjExponent) := by
  have hp0 : 0 < p := by linarith
  have hq : p.conjExponent = p / (p - 1) := rfl
  have hq1 : 1 / p.conjExponent = (p - 1) / p := by rw [hq]; field_simp
  have e2 : (((1:ℝ) + 1) ^ (1/p)) ^ (p - 1) = (2:ℝ) ^ (1 / p.conjExponent) := by
    rw [← Real.rpow_mul (by positivity), hq1]; norm_num; congr 1; ring
  fin_cases i <;>
  · simp only [gr, holderDir, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, sgn_1, abs_one, Real.one_rpow, Fin.zero_eta, Fin.mk_one]
    rw [e2]; ring

lemma S2_dA_a3 (p : ℝ) (hp : 1 < p) :
    S2 (dA p ![1, 1]) = -2 / (2:ℝ) ^ (1 / p.conjExponent) := by
  have hp0 : 0 < p := by linarith
  have hq : p.conjExponent = p / (p - 1) := rfl
  have hq1 : 1 / p.conjExponent = (p - 1) / p := by rw [hq]; field_simp
  rw [dA_eq p hp _ ⟨0, by simp⟩]
  have ev : (fun i => Real.sign (![(1:ℝ), 1] i) * |![(1:ℝ), 1] i| ^ (p-1)) = ![1, 1] := by
    funext i; fin_cases i <;> simp [sgn_1]
  rw [ev]
  have e2 : (((1:ℝ) + 1) ^ (1/p)) ^ (p - 1) = (2:ℝ) ^ (1 / p.conjExponent) := by
    rw [← Real.rpow_mul (by positivity), hq1]; norm_num; congr 1; ring
  simp only [S2, holderDir, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, sgn_1, abs_one, Real.one_rpow]
  rw [e2]; ring

end ILV

namespace ILV

open MeasureTheory Filter Topology Set

/-- Uniform probability on `[c - ε, c + ε]`. -/
noncomputable def unifI (c ε : ℝ) : Measure ℝ := (ENNReal.ofReal (1/(2*ε))) • volume.restrict (Icc (c - ε) (c + ε))

lemma unifI_prob (c ε : ℝ) (hε : 0 < ε) : IsProbabilityMeasure (unifI c ε) := by
  constructor
  simp only [unifI, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have : 1 / (2*ε) * (c + ε - (c - ε)) = 1 := by field_simp; ring
  rw [this, ENNReal.ofReal_one]

/-- Uniform probability on the square around `(a, b)` with half-side `ε`. -/
noncomputable def unifQ (a b ε : ℝ) : Measure (ℝ × ℝ) := (unifI a ε).prod (unifI b ε)

lemma unifQ_prob (a b ε : ℝ) (hε : 0 < ε) : IsProbabilityMeasure (unifQ a b ε) := by
  haveI := unifI_prob a ε hε; haveI := unifI_prob b ε hε
  unfold unifQ; infer_instance

/-- Swap symmetry: integrating over the mirrored square. -/
lemma integral_unifQ_swap (a b ε : ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ v, f v ∂(unifQ b a ε) = ∫ v, f v.swap ∂(unifQ a b ε) := by
  unfold unifQ
  haveI : SFinite (unifI a ε) := by unfold unifI; infer_instance
  haveI : SFinite (unifI b ε) := by unfold unifI; infer_instance
  rw [integral_prod_swap]

/-- The voter distribution: weight `w` on the squares around (2,1) and (1,2),
weight `1 - 2w` on the square around (-1,-1). -/
noncomputable def voters (w ε : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal w • unifQ 2 1 ε + ENNReal.ofReal w • unifQ 1 2 ε +
    ENNReal.ofReal (1 - 2*w) • unifQ (-1) (-1) ε

lemma voters_prob (w ε : ℝ) (hε : 0 < ε) (hw0 : 0 ≤ w) (hw1 : w ≤ 1/2) :
    IsProbabilityMeasure (voters w ε) := by
  haveI := unifQ_prob 2 1 ε hε; haveI := unifQ_prob 1 2 ε hε; haveI := unifQ_prob (-1) (-1) ε hε
  constructor
  simp only [voters, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hw0 hw0, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  have : w + w + (1 - 2*w) = 1 := by ring
  rw [this, ENNReal.ofReal_one]

lemma integral_voters (w ε : ℝ) (hε : 0 < ε) (hw0 : 0 ≤ w) (hw1 : w ≤ 1/2) (f : ℝ × ℝ → ℝ)
    (h1 : Integrable f (unifQ 2 1 ε)) (h2 : Integrable f (unifQ 1 2 ε))
    (h3 : Integrable f (unifQ (-1) (-1) ε)) :
    ∫ v, f v ∂(voters w ε) = w * ∫ v, f v ∂(unifQ 2 1 ε) + w * ∫ v, f v ∂(unifQ 1 2 ε)
      + (1 - 2*w) * ∫ v, f v ∂(unifQ (-1) (-1) ε) := by
  have i1 := h1.smul_measure (c := ENNReal.ofReal w) ENNReal.ofReal_ne_top
  have i2 := h2.smul_measure (c := ENNReal.ofReal w) ENNReal.ofReal_ne_top
  have i3 := h3.smul_measure (c := ENNReal.ofReal (1 - 2*w)) ENNReal.ofReal_ne_top
  unfold voters
  rw [integral_add_measure (i1.add_measure i2) i3, integral_add_measure i1 i2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 - 2*w)]
  simp only [smul_eq_mul]

end ILV

namespace ILV

open MeasureTheory Filter Topology Set Real

lemma measurable_sign' : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma measurable_holderDir (p : ℝ) : Measurable (holderDir (ι := Fin 2) p) := by
  rw [measurable_pi_iff]; intro i
  unfold holderDir
  have h1 : Measurable fun x : Fin 2 → ℝ => -Real.sign (x i) * |x i| ^ (p-1) :=
    ((measurable_sign'.comp (measurable_pi_apply i)).neg).mul
      ((measurable_pi_apply i).abs.pow_const _)
  have h2 : Measurable fun x : Fin 2 → ℝ => ((∑ j, |x j| ^ p) ^ (1/p)) ^ (p-1) :=
    ((Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).abs.pow_const _).pow_const _).pow_const _
  exact h1.div h2

lemma measurable_gr (p : ℝ) : Measurable (gr p) := by
  rw [measurable_pi_iff]; intro i
  exact ((measurable_pi_iff.mp (measurable_holderDir p)) i).neg

lemma measurable_dA (p : ℝ) : Measurable (dA p) := (measurable_holderDir p).comp (measurable_gr p)

lemma abs_le_one_of_sum (p : ℝ) (hp : 1 < p) (z : Fin 2 → ℝ) (hz : ∑ i, |z i| ^ p.conjExponent ≤ 1)
    (i : Fin 2) : |z i| ≤ 1 := by
  have hq : 0 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.pos
  have : |z i| ^ p.conjExponent ≤ 1 := le_trans
    (Finset.single_le_sum (f := fun j => |z j| ^ p.conjExponent) (fun j _ => by positivity)
      (Finset.mem_univ i)) hz
  by_contra h; push_neg at h
  have := Real.one_lt_rpow h hq
  linarith

lemma holderDir_bound (p : ℝ) (hp : 1 < p) (g : Fin 2 → ℝ) (i : Fin 2) : |holderDir p g i| ≤ 1 := by
  by_cases hg : ∃ j, g j ≠ 0
  · exact abs_le_one_of_sum p hp _ (holderDir_spec p hp g hg).1.le i
  · push_neg at hg
    have : g = 0 := funext hg
    subst this; simp [holderDir]

lemma gr_bound (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (i : Fin 2) : |gr p u i| ≤ 1 := by
  simpa [gr, abs_neg] using holderDir_bound p hp u i

lemma dA_bound (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (i : Fin 2) : |dA p u i| ≤ 1 :=
  holderDir_bound p hp _ i

/-- Plane point as a `Fin 2` vector. -/
def toF (v : ℝ × ℝ) : Fin 2 → ℝ := ![v.1, v.2]

lemma continuous_toF : Continuous toF := by
  unfold toF
  exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

lemma measurable_toF : Measurable toF := continuous_toF.measurable

/-- The mean of a bounded measurable function over a shrinking square tends to its
value at the centre, when it is continuous there. -/
theorem tendsto_unifQ (a b : ℝ) (f : ℝ × ℝ → ℝ) (hf : Measurable f) (B : ℝ)
    (hB : ∀ v, |f v| ≤ B) (hc : ContinuousAt f (a, b)) :
    Tendsto (fun ε => ∫ v, f v ∂(unifQ a b ε)) (𝓝[>] 0) (𝓝 (f (a, b))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨η, hη, hηf⟩ := Metric.continuousAt_iff.mp hc (δ/2) (by linarith)
  refine ⟨η, hη, fun ε hε hεd => ?_⟩
  have hε0 : 0 < ε := hε
  have hεη : ε < η := by simpa [Real.dist_eq, abs_of_pos hε0] using hεd
  haveI := unifQ_prob a b ε hε0
  haveI : SFinite (unifI a ε) := by unfold unifI; infer_instance
  haveI : SFinite (unifI b ε) := by unfold unifI; infer_instance
  have hI : ∀ c, ∀ᵐ x ∂(unifI c ε), x ∈ Icc (c - ε) (c + ε) := by
    intro c
    unfold unifI
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have h1 : ∀ᵐ v ∂(unifQ a b ε), v.1 ∈ Icc (a - ε) (a + ε) :=
    Measure.quasiMeasurePreserving_fst.ae (hI a)
  have h2 : ∀ᵐ v ∂(unifQ a b ε), v.2 ∈ Icc (b - ε) (b + ε) :=
    Measure.quasiMeasurePreserving_snd.ae (hI b)
  have hint : Integrable f (unifQ a b ε) :=
    Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs]; exact hB v)
  have hbound : ∀ᵐ v ∂(unifQ a b ε), ‖f v - f (a, b)‖ ≤ δ/2 := by
    filter_upwards [h1, h2] with v hv1 hv2
    have hd : dist v (a, b) < η := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      constructor
      · rw [abs_lt]; constructor <;> linarith [hv1.1, hv1.2]
      · rw [abs_lt]; constructor <;> linarith [hv2.1, hv2.2]
    have := hηf hd
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs]; linarith
  have hnorm := norm_integral_le_of_norm_le_const hbound
  rw [integral_sub hint (integrable_const _), integral_const] at hnorm
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_one] at hnorm
  rw [Real.dist_eq]
  rw [Real.norm_eq_abs] at hnorm
  linarith

end ILV

namespace ILV

open MeasureTheory Filter Topology Set Real

/-- Coordinate swap. -/
def sw (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![u 1, u 0]

lemma holderDir_sw (p : ℝ) (g : Fin 2 → ℝ) : holderDir p (sw g) = sw (holderDir p g) := by
  funext i; unfold holderDir; fin_cases i <;> simp [sw, Fin.sum_univ_two, add_comm]

lemma gr_sw (p : ℝ) (u : Fin 2 → ℝ) : gr p (sw u) = sw (gr p u) := by
  funext i; unfold gr; rw [holderDir_sw]; fin_cases i <;> simp [sw]

lemma dA_sw (p : ℝ) (u : Fin 2 → ℝ) : dA p (sw u) = sw (dA p u) := by
  unfold dA; rw [gr_sw, holderDir_sw]

lemma S2_sw (z : Fin 2 → ℝ) : S2 (sw z) = S2 z := by simp [S2, sw, add_comm]

lemma toF_swap (v : ℝ × ℝ) : -toF v.swap = sw (-toF v) := by
  funext i; fin_cases i <;> simp [toF, sw]

lemma neg_toF (a b : ℝ) : -toF (a, b) = ![-a, -b] := by
  funext i; fin_cases i <;> simp [toF]

/-- Mean gradient coordinate over a square. -/
noncomputable def Igr (p a b ε : ℝ) (i : Fin 2) : ℝ := ∫ v, gr p (-toF v) i ∂(unifQ a b ε)
/-- Mean of the Model A coordinate sum over a square. -/
noncomputable def IdA (p a b ε : ℝ) : ℝ := ∫ v, S2 (dA p (-toF v)) ∂(unifQ a b ε)

lemma Igr_swap (p a b ε : ℝ) (i : Fin 2) : Igr p b a ε i = Igr p a b ε (if i = 0 then 1 else 0) := by
  unfold Igr
  rw [integral_unifQ_swap]
  congr 1; funext v
  rw [toF_swap, gr_sw]
  fin_cases i <;> simp [sw]

lemma IdA_swap (p a b ε : ℝ) : IdA p b a ε = IdA p a b ε := by
  unfold IdA
  rw [integral_unifQ_swap]
  congr 1; funext v
  rw [toF_swap, dA_sw, S2_sw]

lemma measurable_negToF : Measurable fun v : ℝ × ℝ => -toF v := measurable_toF.neg

lemma tendsto_Igr (p : ℝ) (hp : 1 < p) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (i : Fin 2) :
    Tendsto (fun ε => Igr p a b ε i) (𝓝[>] 0) (𝓝 (gr p ![-a, -b] i)) := by
  have := tendsto_unifQ a b (fun v => gr p (-toF v) i)
    ((measurable_pi_iff.mp (measurable_gr p) i).comp measurable_negToF) 1
    (fun v => gr_bound p hp _ i) ?_
  · unfold Igr; simpa [neg_toF] using this
  · have hc : ContinuousAt (fun v : ℝ × ℝ => -toF v) (a, b) := (continuous_toF.neg).continuousAt
    have hg : ContinuousAt (gr p) (-toF (a, b)) := by
      apply continuousAt_gr p hp
      intro j; fin_cases j <;> simp [toF, ha, hb]
    exact ContinuousAt.comp (g := fun u => gr p u i) ((continuous_apply i).continuousAt.comp hg) hc

lemma S2_bound (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) : |S2 (dA p u)| ≤ 2 := by
  unfold S2
  calc |dA p u 0 + dA p u 1| ≤ |dA p u 0| + |dA p u 1| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add (dA_bound p hp u 0) (dA_bound p hp u 1)
    _ = 2 := by norm_num

lemma continuous_S2 : Continuous S2 := by
  unfold S2; exact (continuous_apply 0).add (continuous_apply 1)

lemma measurable_S2 : Measurable S2 := by
  unfold S2; exact (measurable_pi_apply 0).add (measurable_pi_apply 1)

lemma tendsto_IdA (p : ℝ) (hp : 1 < p) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Tendsto (fun ε => IdA p a b ε) (𝓝[>] 0) (𝓝 (S2 (dA p ![-a, -b]))) := by
  have := tendsto_unifQ a b (fun v => S2 (dA p (-toF v)))
    (measurable_S2.comp ((measurable_dA p).comp measurable_negToF)) 2
    (fun v => S2_bound p hp _) ?_
  · unfold IdA; simpa [neg_toF] using this
  · have hc : ContinuousAt (fun v : ℝ × ℝ => -toF v) (a, b) := (continuous_toF.neg).continuousAt
    have hg : ContinuousAt (dA p) (-toF (a, b)) := by
      apply continuousAt_dA p hp
      intro j; fin_cases j <;> simp [toF, ha, hb]
    exact ContinuousAt.comp (g := fun u => S2 (dA p u)) (continuous_S2.continuousAt.comp hg) hc
    
end ILV

namespace ILV

open MeasureTheory Filter Topology Set Real

noncomputable def wf (p ε : ℝ) : ℝ :=
  Igr p (-1) (-1) ε 0 / (2 * Igr p (-1) (-1) ε 0 - Igr p 2 1 ε 0 - Igr p 2 1 ε 1)

noncomputable def κf (p ε : ℝ) : ℝ :=
  wf p ε * 2 * IdA p 2 1 ε + (1 - 2 * wf p ε) * IdA p (-1) (-1) ε

lemma h_pos (q s : ℝ) : 0 < h q s := by unfold h; positivity

theorem choice (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ ε, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < wf p ε ∧ wf p ε < 1/2 ∧
      wf p ε * (Igr p 2 1 ε 0 + Igr p 2 1 ε 1) + (1 - 2 * wf p ε) * Igr p (-1) (-1) ε 0 = 0 ∧
      κf p ε ≠ 0 := by
  set q := p.conjExponent with hqdef
  set c : ℝ := 1 / (2:ℝ) ^ (1 / q) with hc
  set h1 := h q (p - 1)
  set h2 := h q ((p - 1)^2)
  have hc0 : 0 < c := by rw [hc]; positivity
  have h10 : 0 < h1 := h_pos _ _
  have hne : h2 ≠ h1 := h_ne p hp hp2
  have tα := tendsto_Igr p hp 2 1 (by norm_num) (by norm_num) 0
  have tβ := tendsto_Igr p hp 2 1 (by norm_num) (by norm_num) 1
  have tγ := tendsto_Igr p hp (-1) (-1) (by norm_num) (by norm_num) 0
  have t1 := tendsto_IdA p hp 2 1 (by norm_num) (by norm_num)
  have t3 := tendsto_IdA p hp (-1) (-1) (by norm_num) (by norm_num)
  have e12 : gr p ![-2, -1] 0 + gr p ![-2, -1] 1 = -h1 := by
    have := S2_gr_a1 p hp; simpa [S2] using this
  have eγ : gr p ![-(-1), -(-1)] 0 = c := by norm_num; exact gr_a3 p hp 0
  have e1 : S2 (dA p ![-2, -1]) = h2 := S2_dA_a1 p hp
  have e3 : S2 (dA p ![-(-1), -(-1)]) = -2 * c := by
    norm_num; rw [S2_dA_a3 p hp, hc]; ring
  rw [eγ] at tγ; rw [e1] at t1; rw [e3] at t3
  have tD : Tendsto (fun ε => 2 * Igr p (-1) (-1) ε 0 - Igr p 2 1 ε 0 - Igr p 2 1 ε 1)
      (𝓝[>] 0) (𝓝 (2 * c + h1)) := by
    have := ((tγ.const_mul 2).sub tα).sub tβ
    convert this using 2; linarith
  have hL : 0 < 2 * c + h1 := by linarith
  have tw : Tendsto (wf p) (𝓝[>] 0) (𝓝 (c / (2 * c + h1))) := tγ.div tD hL.ne'
  have tκ : Tendsto (κf p) (𝓝[>] 0)
      (𝓝 (c / (2 * c + h1) * 2 * h2 + (1 - 2 * (c / (2 * c + h1))) * (-2 * c))) :=
    ((tw.mul_const 2).mul t1).add ((tendsto_const_nhds.sub (tw.const_mul 2)).mul t3)
  have lim_ne : c / (2 * c + h1) * 2 * h2 + (1 - 2 * (c / (2 * c + h1))) * (-2 * c) ≠ 0 := by
    have : c / (2 * c + h1) * 2 * h2 + (1 - 2 * (c / (2 * c + h1))) * (-2 * c)
        = 2 * c * (h2 - h1) / (2 * c + h1) := by field_simp; ring
    rw [this]
    exact div_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr hne)) hL.ne'
  have w0 : 0 < c / (2 * c + h1) := by positivity
  have w1 : c / (2 * c + h1) < 1/2 := by rw [div_lt_iff₀ hL]; linarith
  have ev := ((((tw.eventually (lt_mem_nhds w0)).and (tw.eventually (gt_mem_nhds w1))).and
    (tκ.eventually_ne lim_ne)).and (tD.eventually_ne hL.ne')).and
    ((Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)))
  obtain ⟨ε, ⟨⟨⟨⟨hw0, hw1⟩, hκ⟩, hD⟩, hε⟩⟩ := ev.exists
  refine ⟨ε, hε.1, hε.2.le, hw0, hw1, ?_, hκ⟩
  unfold wf
  set α := Igr p 2 1 ε 0
  set β := Igr p 2 1 ε 1
  set γ := Igr p (-1) (-1) ε 0
  have hD' : 2 * γ - α - β ≠ 0 := hD
  have h1 : (1:ℝ) = (2 * γ - α - β) / (2 * γ - α - β) := (div_self hD').symm
  rw [h1]; ring

end ILV

namespace ILV

open MeasureTheory Filter Topology Set Real

def inC (t : ℝ) : Prop := (3/4 ≤ t ∧ t ≤ 9/4) ∨ (-5/4 ≤ t ∧ t ≤ -3/4)

/-- Where the voters live (for square size at most 1/4). -/
def Supp : Set (ℝ × ℝ) := {v | inC v.1 ∧ inC v.2}

lemma inC_ne {t : ℝ} (h : inC t) : t ≠ 0 := by
  rcases h with h | h <;> intro e <;> rw [e] at h <;> norm_num at h

lemma unifI_ae (c ε : ℝ) : ∀ᵐ x ∂(unifI c ε), x ∈ Icc (c - ε) (c + ε) := by
  unfold unifI
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

lemma unifQ_ae (a b ε : ℝ) :
    ∀ᵐ v ∂(unifQ a b ε), v.1 ∈ Icc (a - ε) (a + ε) ∧ v.2 ∈ Icc (b - ε) (b + ε) := by
  haveI : SFinite (unifI a ε) := by unfold unifI; infer_instance
  haveI : SFinite (unifI b ε) := by unfold unifI; infer_instance
  have h1 : ∀ᵐ v ∂(unifQ a b ε), v.1 ∈ Icc (a - ε) (a + ε) :=
    Measure.quasiMeasurePreserving_fst.ae (unifI_ae a ε)
  have h2 : ∀ᵐ v ∂(unifQ a b ε), v.2 ∈ Icc (b - ε) (b + ε) :=
    Measure.quasiMeasurePreserving_snd.ae (unifI_ae b ε)
  filter_upwards [h1, h2] with v a1 a2 using ⟨a1, a2⟩

lemma voters_ae (w ε : ℝ) (hε4 : ε ≤ 1/4) : ∀ᵐ v ∂(voters w ε), v ∈ Supp := by
  unfold voters
  rw [MeasureTheory.ae_add_measure_iff, MeasureTheory.ae_add_measure_iff]
  refine ⟨⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩,
    Measure.ae_smul_measure ?_ _⟩
  all_goals
    filter_upwards [unifQ_ae _ _ ε] with v hv
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hv
    constructor
  · left; constructor <;> linarith
  · left; constructor <;> linarith
  · left; constructor <;> linarith
  · left; constructor <;> linarith
  · right; constructor <;> linarith
  · right; constructor <;> linarith

lemma Supp_sub : Supp ⊆ Icc (-5/4:ℝ) (9/4) ×ˢ Icc (-5/4:ℝ) (9/4) := by
  rintro v ⟨h1, h2⟩
  refine ⟨?_, ?_⟩ <;> [rcases h1 with h | h; rcases h2 with h | h] <;>
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma continuous_pn (p : ℝ) (hp : 1 < p) : Continuous (pn p) := by
  unfold pn
  apply Continuous.rpow_const
  · exact continuous_finsetSum _ fun i _ =>
      (continuous_apply i).abs.rpow_const fun _ => Or.inr (by linarith)
  · intro _; right; have : 0 < p := by linarith
    positivity

/-- A continuous function is integrable against a probability measure living on `Supp`. -/
lemma integrable_of_supp (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ v ∂μ, v ∈ Supp) (f : ℝ × ℝ → ℝ) (hf : Continuous f) : Integrable f μ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := f) hf.continuousOn
  refine Integrable.of_bound hf.measurable.aestronglyMeasurable M ?_
  filter_upwards [hS] with v hv using hM v (Supp_sub hv)

lemma integrable_bdd (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (f : ℝ × ℝ → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ v, |f v| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs]; exact hB v)

/-- The point 0 minimises the total p-distance when the mean gradient vanishes there. -/
theorem social_opt (p : ℝ) (hp : 1 < p) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ v ∂μ, v ∈ Supp) (hG : ∀ i, ∫ v, gr p (-toF v) i ∂μ = 0) (x : Fin 2 → ℝ) :
    ∫ v, pn p (-toF v) ∂μ ≤ ∫ v, pn p (x - toF v) ∂μ := by
  have gi : ∀ i, Integrable (fun v => gr p (-toF v) i * x i) μ := fun i =>
    (integrable_bdd μ _ ((measurable_pi_iff.mp (measurable_gr p) i).comp measurable_negToF) 1
      (fun v => gr_bound p hp _ i)).mul_const _
  have i0 : Integrable (fun v => pn p (-toF v)) μ :=
    integrable_of_supp μ hS _ ((continuous_pn p hp).comp continuous_toF.neg)
  have ix : Integrable (fun v => pn p (x - toF v)) μ :=
    integrable_of_supp μ hS _ ((continuous_pn p hp).comp (continuous_const.sub continuous_toF))
  have key : ∫ v, (pn p (-toF v) + (gr p (-toF v) 0 * x 0 + gr p (-toF v) 1 * x 1)) ∂μ
      ≤ ∫ v, pn p (x - toF v) ∂μ := by
    apply integral_mono (i0.add ((gi 0).add (gi 1))) ix
    intro v
    have := tangent p hp (-toF v) x
    rw [Fin.sum_univ_two] at this
    have e : -toF v + x = x - toF v := by abel
    rw [e] at this; exact this
  have a1 := integral_add i0 ((gi 0).add (gi 1))
  have a2 := integral_add (gi 0) (gi 1)
  simp only [Pi.add_apply] at a1 a2
  rw [a1, a2, integral_mul_const, integral_mul_const, hG 0, hG 1] at key
  simpa using key

lemma neg_toF_ne (v : ℝ × ℝ) (hv : v ∈ Supp) (x : Fin 2 → ℝ) (hx : ∀ i, |x i| ≤ 1/2) (i : Fin 2) :
    1/4 ≤ |(x - toF v) i| ∧ |(x - toF v) i| ≤ 4 := by
  have hvi : inC (toF v i) := by fin_cases i <;> simp [toF] <;> [exact hv.1; exact hv.2]
  have := abs_le.mp (hx i)
  simp only [Pi.sub_apply]
  rcases hvi with h | h
  · rw [abs_of_neg (by linarith)]; constructor <;> linarith
  · rw [abs_of_pos (by linarith)]; constructor <;> linarith

/-- The compact set of relative positions used near the optimum. -/
def Ubox : Set (Fin 2 → ℝ) := Set.pi univ fun _ => {t : ℝ | 1/4 ≤ |t| ∧ |t| ≤ 4}

lemma Ubox_compact : IsCompact Ubox := by
  apply isCompact_univ_pi
  intro _
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (-4:ℝ)) (b := 4))
  · exact (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)
  · intro t ht; exact abs_le.mp ht.2

lemma Ubox_ne : ∀ u ∈ Ubox, ∀ i, u i ≠ 0 := by
  intro u hu i e
  have := (hu i (mem_univ _)).1
  rw [e, abs_zero] at this; norm_num at this

lemma mem_Ubox (v : ℝ × ℝ) (hv : v ∈ Supp) (x : Fin 2 → ℝ) (hx : ∀ i, |x i| ≤ 1/2) :
    x - toF v ∈ Ubox := fun i _ => neg_toF_ne v hv x hx i

/-- Continuity at 0 of the mean Model A coordinate sum. -/
theorem D_cont (p : ℝ) (hp : 1 < p) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ v ∂μ, v ∈ Supp) :
    ContinuousAt (fun x : Fin 2 → ℝ => ∫ v, S2 (dA p (x - toF v)) ∂μ) 0 := by
  apply continuousAt_of_dominated (bound := fun _ => (2:ℝ))
  · exact Eventually.of_forall fun x =>
      (measurable_S2.comp ((measurable_dA p).comp (measurable_const.sub measurable_toF))).aestronglyMeasurable
  · exact Eventually.of_forall fun x => Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs]; exact S2_bound p hp _
  · exact integrable_const _
  · filter_upwards [hS] with v hv
    have hu : ∀ i, ((0:Fin 2 → ℝ) - toF v) i ≠ 0 := Ubox_ne _
      (mem_Ubox v hv 0 (fun i => by simp))
    have hc : ContinuousAt (fun x : Fin 2 → ℝ => x - toF v) 0 :=
      (continuous_id.sub continuous_const).continuousAt
    exact ContinuousAt.comp (g := fun u => S2 (dA p u))
      (continuous_S2.continuousAt.comp (continuousAt_dA p hp _ hu)) hc

end ILV

namespace ILV

open MeasureTheory Filter Topology Set Real

lemma voters_G (p : ℝ) (hp : 1 < p) (w ε : ℝ) (hε : 0 < ε) (hw0 : 0 ≤ w) (hw1 : w ≤ 1/2)
    (hz : w * (Igr p 2 1 ε 0 + Igr p 2 1 ε 1) + (1 - 2 * w) * Igr p (-1) (-1) ε 0 = 0)
    (i : Fin 2) : ∫ v, gr p (-toF v) i ∂(voters w ε) = 0 := by
  haveI := unifQ_prob 2 1 ε hε; haveI := unifQ_prob 1 2 ε hε
  haveI := unifQ_prob (-1) (-1) ε hε
  have hm : Measurable fun v : ℝ × ℝ => gr p (-toF v) i :=
    (measurable_pi_iff.mp (measurable_gr p) i).comp measurable_negToF
  have hb : ∀ v : ℝ × ℝ, |gr p (-toF v) i| ≤ 1 := fun v => gr_bound p hp _ i
  rw [integral_voters w ε hε hw0 hw1 _ (integrable_bdd _ _ hm 1 hb) (integrable_bdd _ _ hm 1 hb)
    (integrable_bdd _ _ hm 1 hb)]
  change w * Igr p 2 1 ε i + w * Igr p 1 2 ε i + (1 - 2 * w) * Igr p (-1) (-1) ε i = 0
  rw [Igr_swap p 2 1 ε i]
  fin_cases i
  · simp only [Fin.zero_eta, if_true]; linarith
  · have e := Igr_swap p (-1) (-1) ε 1
    simp only [Fin.mk_one, one_ne_zero, if_false] at e ⊢
    rw [e]; linarith

lemma voters_D0 (p : ℝ) (hp : 1 < p) (w ε : ℝ) (hε : 0 < ε) (hw0 : 0 ≤ w) (hw1 : w ≤ 1/2) :
    ∫ v, S2 (dA p ((0 : Fin 2 → ℝ) - toF v)) ∂(voters w ε)
      = w * 2 * IdA p 2 1 ε + (1 - 2 * w) * IdA p (-1) (-1) ε := by
  haveI := unifQ_prob 2 1 ε hε; haveI := unifQ_prob 1 2 ε hε
  haveI := unifQ_prob (-1) (-1) ε hε
  simp only [zero_sub]
  have hm : Measurable fun v : ℝ × ℝ => S2 (dA p (-toF v)) :=
    measurable_S2.comp ((measurable_dA p).comp measurable_negToF)
  have hb : ∀ v : ℝ × ℝ, |S2 (dA p (-toF v))| ≤ 2 := fun v => S2_bound p hp _
  rw [integral_voters w ε hε hw0 hw1 _ (integrable_bdd _ _ hm 2 hb) (integrable_bdd _ _ hm 2 hb)
    (integrable_bdd _ _ hm 2 hb)]
  change w * IdA p 2 1 ε + w * IdA p 1 2 ε + (1 - 2 * w) * IdA p (-1) (-1) ε = _
  rw [IdA_swap p 2 1 ε]; ring

end ILV

open MeasureTheory Filter Topology

namespace ILV

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Abstract drift lemma. `Y` is an adapted real process with bounded increments,
`G n` is (a version of) the conditional mean increment `E[Y(n+1) - Y n | ℱ n]`.
On any event where `Y` converges while eventually `G n ≤ -c * r n` with `∑ r = ∞`,
the event has probability zero. -/
theorem drift_event_null (ℱ : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) (hY : StronglyAdapted ℱ Y)
    (hYint : ∀ n, Integrable (Y n) P) (R : NNReal) (hR : ∀ n ω, |Y (n+1) ω - Y n ω| ≤ R)
    (G : ℕ → Ω → ℝ) (hG : ∀ n, P[Y (n+1) - Y n | ℱ n] =ᵐ[P] G n)
    (r : ℕ → ℝ) (hr : ¬ Summable r) (hr0 : ∀ n, 0 ≤ r n) (c : ℝ) (hc : 0 < c)
    (A : Set Ω)
    (hA : ∀ ω ∈ A, (∃ L, Tendsto (fun n => Y n ω) atTop (𝓝 L)) ∧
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
    obtain ⟨⟨L, hL⟩, hev⟩ := hA ω hω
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
    have := hL.add_atTop hnegG
    simpa [sub_eq_add_neg] using this
  · rw [← ae_iff]
    filter_upwards [hnot, hpp] with ω h1 h2
    exact ⟨h1, h2⟩

end ILV

open MeasureTheory ProbabilityTheory

namespace ILV

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- Freezing lemma: if `X` is `m`-measurable and `V` is independent of `m`, the
conditional expectation of a bounded measurable `g (X, V)` given `m` is
`∫ g (X ω, v) d(law of V)`. -/
theorem condExp_freeze (hm : m ≤ m0) (X : Ω → E) (hX : Measurable[m] X)
    (V : Ω → F) (hV : Measurable V) (hind : Indep m (MeasurableSpace.comap V inferInstance) P)
    (g : E × F → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ z, |g z| ≤ B) :
    P[fun ω => g (X ω, V ω) | m] =ᵐ[P] fun ω => ∫ v, g (X ω, v) ∂(P.map V) := by
  have : SigmaFinite (P.trim hm) := inferInstance
  have hX0 : Measurable X := hX.mono hm le_rfl
  set μV := P.map V
  have : IsProbabilityMeasure μV := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have hgb : ∀ x v, ‖g (x, v)‖ ≤ B := fun x v => by rw [Real.norm_eq_abs]; exact hB _
  have hint : Integrable (fun ω => g (X ω, V ω)) P :=
    Integrable.of_bound (hg.comp (hX0.prodMk hV)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => hgb _ _)
  set Gh : E → ℝ := fun x => ∫ v, g (x, v) ∂μV
  have hGh : Measurable Gh := by
    exact (hg.stronglyMeasurable.integral_prod_right' (ν := μV)).measurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hint ?_ ?_ ?_
  · intro s _ _
    exact Integrable.integrableOn (Integrable.of_bound (hGh.comp hX0).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        calc |Gh (X ω)| ≤ ∫ v, |g (X ω, v)| ∂μV := abs_integral_le_integral_abs
          _ ≤ ∫ v, B ∂μV := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const B) (Filter.Eventually.of_forall fun v => hB _)
          _ = B := by simp))
  · intro s hs _
    -- W = (X, indicator of s) is m-measurable, hence independent of V
    set W : Ω → E × ℝ := fun ω => (X ω, s.indicator (fun _ => (1:ℝ)) ω)
    have hW : Measurable[m] W := hX.prodMk ((measurable_const.indicator hs))
    have hW0 : Measurable W := hW.mono hm le_rfl
    have hindWV : IndepFun W V P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left hind (MeasurableSpace.comap_le_iff_le_map.mpr hW)
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hW0.aemeasurable hV.aemeasurable).mp hindWV
    set cl : ℝ → ℝ := fun b => max 0 (min b 1)
    have hcl : Measurable cl := by fun_prop
    have hcl1 : ∀ b, |cl b| ≤ 1 := fun b => by
      simp only [cl]; rw [abs_le]; constructor <;> [exact le_trans (by norm_num) (le_max_left _ _); exact max_le (by norm_num) (min_le_right _ _)]
    set h : (E × ℝ) × F → ℝ := fun z => cl z.1.2 * g (z.1.1, z.2)
    have hh : Measurable h := (hcl.comp measurable_fst.snd).mul (hg.comp ((measurable_fst.fst).prodMk measurable_snd))
    have lhs : ∫ ω in s, g (X ω, V ω) ∂P = ∫ ω, h (W ω, V ω) ∂P := by
      rw [← integral_indicator (hm s hs)]
      congr 1; funext ω
      by_cases hω : ω ∈ s <;> simp [h, W, hω, cl]
    have rhs : ∫ ω in s, Gh (X ω) ∂P = ∫ w, cl w.2 * Gh w.1 ∂(P.map W) := by
      rw [integral_map (f := fun w : E × ℝ => cl w.2 * Gh w.1) hW0.aemeasurable
        (((hcl.comp measurable_snd).mul (hGh.comp measurable_fst)).aestronglyMeasurable),
        ← integral_indicator (hm s hs)]
      congr 1; funext ω
      by_cases hω : ω ∈ s <;> simp [W, hω, cl]
    rw [lhs, rhs]
    rw [← integral_map (f := h) (hW0.prodMk hV).aemeasurable hh.aestronglyMeasurable, hmap]
    have : IsProbabilityMeasure (P.map W) := (Measure.isProbabilityMeasure_map_iff hW0.aemeasurable).mpr inferInstance
    have hint2 : Integrable h ((P.map W).prod μV) := by
      refine Integrable.of_bound hh.aestronglyMeasurable B (Filter.Eventually.of_forall fun z => ?_)
      simp only [h, norm_mul, Real.norm_eq_abs]
      calc |cl z.1.2| * |g (z.1.1, z.2)| ≤ 1 * B := by
            gcongr
            · exact hcl1 _
            · exact hB _
        _ = B := one_mul B
    rw [integral_prod h hint2]
    congr 1; funext w
    simp only [h, Gh]
    rw [integral_const_mul]
  · exact (hGh.comp hX).aestronglyMeasurable

end ILV

namespace ILV

open MeasureTheory Filter Topology Set Real ProbabilityTheory

/-- Mean Model A coordinate sum at the current point `x`. -/
noncomputable def Dm (p : ℝ) (μ : Measure (ℝ × ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  ∫ v, S2 (dA p (x - toF v)) ∂μ

lemma S2_le_of_Bq (p : ℝ) (hp : 1 < p) (z : Fin 2 → ℝ) (hz : z ∈ Bq p) : |S2 z| ≤ 2 := by
  unfold S2
  calc |z 0 + z 1| ≤ |z 0| + |z 1| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add (abs_le_one_of_sum p hp z hz 0) (abs_le_one_of_sum p hp z hz 1)
    _ = 2 := by norm_num

lemma abs_S2_sub_le (z z' : Fin 2 → ℝ) (δ : ℝ) (h : dist z z' < δ) : |S2 z - S2 z'| ≤ 2 * δ := by
  have h0 : |z 0 - z' 0| ≤ δ := by
    have := dist_le_pi_dist z z' 0; rw [Real.dist_eq] at this; linarith
  have h1 : |z 1 - z' 1| ≤ δ := by
    have := dist_le_pi_dist z z' 1; rw [Real.dist_eq] at this; linarith
  unfold S2
  calc |z 0 + z 1 - (z' 0 + z' 1)| = |(z 0 - z' 0) + (z 1 - z' 1)| := by ring_nf
    _ ≤ |z 0 - z' 0| + |z 1 - z' 1| := abs_add_le _ _
    _ ≤ 2 * δ := by linarith

lemma S2_add_smul (a b : Fin 2 → ℝ) (c : ℝ) : S2 (a + c • b) = S2 a + c * S2 b := by
  simp [S2]; ring

lemma not_summable_step (r0 : ℝ) (hr0 : 0 < r0) : ¬ Summable (fun n : ℕ => r0 / (n + 1)) := by
  intro h
  have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
    have := (summable_mul_left_iff (a := r0⁻¹) (inv_ne_zero hr0.ne')).mpr h
    refine this.congr fun n => ?_
    push_cast; field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h2)

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Main probabilistic theorem: if the mean Model A drift at 0 is nonzero, the
iterative local voting process (exact favourite points in shrinking q-balls)
converges to 0 with probability zero. -/
theorem process_not_converge (p : ℝ) (hp : 1 < p) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ v ∂μ, v ∈ Supp) (hκ : Dm p μ 0 ≠ 0)
    (V : ℕ → Ω → ℝ × ℝ) (hVm : ∀ n, Measurable (V n)) (hind : iIndepFun V P)
    (hlaw : ∀ n, P.map (V n) = μ)
    (x z : ℕ → Ω → (Fin 2 → ℝ)) (x0 : Fin 2 → ℝ) (r0 : ℝ) (hr0 : 0 < r0)
    (hx0 : ∀ ω, x 0 ω = x0)
    (hstep : ∀ n ω, x (n+1) ω = x n ω + (r0 / (n+1)) • z n ω)
    (hzB : ∀ n ω, z n ω ∈ Bq p)
    (hopt : ∀ n ω, ∀ y ∈ Bq p,
      pn p (x n ω - toF (V (n+1) ω) + (r0 / (n+1)) • z n ω) ≤
        pn p (x n ω - toF (V (n+1) ω) + (r0 / (n+1)) • y))
    (hadapt : ∀ n, Measurable[Filtration.natural V (fun n => (hVm n).stronglyMeasurable) n] (x n)) :
    P {ω | Tendsto (fun n => x n ω) atTop (𝓝 0)} = 0 := by
  classical
  set ℱ := Filtration.natural V (fun n => (hVm n).stronglyMeasurable) with hℱ
  set κ := Dm p μ 0 with hκdef
  set s : ℝ := if 0 < κ then 1 else -1 with hs
  have hsκ : s * κ = |κ| := by
    rw [hs]; split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hκ)]; ring
  have hs1 : |s| = 1 := by rw [hs]; split_ifs <;> simp
  have hκ0 : 0 < |κ| := abs_pos.mpr hκ
  set δ := |κ| / 8 with hδ
  obtain ⟨ρ, hρ, hρc⟩ := step_close p hp Ubox Ubox_compact Ubox_ne δ (by positivity)
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp (D_cont p hp μ hS) (|κ| / 2) (by positivity)
  set Nb : Set (Fin 2 → ℝ) := Metric.ball 0 (min η (1/2)) with hNb
  obtain ⟨N0, hN0⟩ := exists_nat_gt (r0 / ρ)
  set r : ℕ → ℝ := fun n => r0 / (n + 1) with hr
  have hr_pos : ∀ n, 0 < r n := fun n => by simp only [hr]; positivity
  have hr_le : ∀ n, r n ≤ r0 := fun n => by
    simp only [hr]; rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hr_small : ∀ n, N0 ≤ n → r n < ρ := fun n hn => by
    simp only [hr]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hρ] at hN0
    have : (N0:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  -- measurability
  have hxm : ∀ n, Measurable (x n) := fun n => (hadapt n).mono (ℱ.le n) le_rfl
  have hzm : ∀ n, Measurable (z n) := fun n => by
    have : z n = fun ω => (r n)⁻¹ • (x (n+1) ω - x n ω) := by
      funext ω; rw [hstep n ω]; simp only [hr, add_sub_cancel_left, smul_smul]
      rw [inv_mul_cancel₀ (hr_pos n).ne', one_smul]
    rw [this]; exact ((hxm (n+1)).sub (hxm n)).const_smul ((r n)⁻¹ : ℝ)
  -- the process Y
  set Y : ℕ → Ω → ℝ := fun n ω => -s * S2 (x n ω) with hY
  have hYad : StronglyAdapted ℱ Y := fun n =>
    ((measurable_S2.comp (hadapt n)).const_mul (-s)).stronglyMeasurable
  have hbdd : ∀ n ω, |S2 (x n ω)| ≤ |S2 x0| + 2 * r0 * n := by
    intro n ω
    induction n with
    | zero => simp [hx0 ω]
    | succ k ih =>
      rw [hstep k ω, S2_add_smul]
      have hz2 := S2_le_of_Bq p hp _ (hzB k ω)
      have hrk : r0 / (k + 1) ≤ r0 := hr_le k
      have hrk0 : 0 < r0 / (k + 1) := hr_pos k
      calc |S2 (x k ω) + r0 / (↑k + 1) * S2 (z k ω)|
          ≤ |S2 (x k ω)| + |r0 / (↑k + 1) * S2 (z k ω)| := abs_add_le _ _
        _ ≤ |S2 x0| + 2 * r0 * k + r0 * 2 := by
          rw [abs_mul, abs_of_pos hrk0]
          have : r0 / (↑k + 1) * |S2 (z k ω)| ≤ r0 * 2 :=
            mul_le_mul hrk hz2 (abs_nonneg _) hr0.le
          linarith
        _ = |S2 x0| + 2 * r0 * ↑(k + 1) := by push_cast; ring
  have hYint : ∀ n, Integrable (Y n) P := fun n => by
    refine Integrable.of_bound ((hYad n).mono (ℱ.le n)).aestronglyMeasurable
      (|S2 x0| + 2 * r0 * n) (Eventually.of_forall fun ω => ?_)
    simp only [hY, Real.norm_eq_abs, abs_mul, abs_neg, hs1, one_mul]
    exact hbdd n ω
  have hinc : ∀ n ω, Y (n+1) ω - Y n ω = -s * r n * S2 (z n ω) := by
    intro n ω; simp only [hY, hr]; rw [hstep n ω, S2_add_smul]; ring
  have hR : ∀ n ω, |Y (n+1) ω - Y n ω| ≤ (Real.toNNReal (2 * r0) : ℝ) := by
    intro n ω
    rw [hinc, Real.coe_toNNReal _ (by positivity), abs_mul, abs_mul, abs_neg, hs1, one_mul,
      abs_of_pos (hr_pos n)]
    nlinarith [hr_le n, S2_le_of_Bq p hp _ (hzB n ω), abs_nonneg (S2 (z n ω)), hr_pos n]
  -- conditional expectation of the frozen part
  set g : (Fin 2 → ℝ) × (ℝ × ℝ) → ℝ := fun q => S2 (dA p (q.1 - toF q.2)) with hg
  have hgm : Measurable g := measurable_S2.comp ((measurable_dA p).comp
    (measurable_fst.sub (measurable_toF.comp measurable_snd)))
  have hgb : ∀ q, |g q| ≤ 2 := fun q => S2_bound p hp _
  have hfreeze : ∀ n, P[fun ω => g (x n ω, V (n+1) ω) | ℱ n] =ᵐ[P] fun ω => Dm p μ (x n ω) := by
    intro n
    have hI : Indep (ℱ n) (MeasurableSpace.comap (V (n+1)) inferInstance) P :=
      (hind.indep_comap_natural_of_lt (fun n => (hVm n).stronglyMeasurable)
        (Nat.lt_succ_self n)).symm
    have := condExp_freeze (ℱ.le n) (x n) (hadapt n) (V (n+1)) (hVm (n+1)) hI g hgm 2 hgb
    rw [hlaw (n+1)] at this
    exact this
  set gX : ℕ → Ω → ℝ := fun n ω => g (x n ω, V (n+1) ω) with hgX
  set F' : ℕ → Ω → ℝ := fun n ω => s * (S2 (z n ω) - gX n ω) with hF'
  have hgXm : ∀ n, Measurable (gX n) := fun n => hgm.comp ((hxm n).prodMk (hVm (n+1)))
  have hF'm : ∀ n, Measurable (F' n) := fun n =>
    ((measurable_S2.comp (hzm n)).sub (hgXm n)).const_mul s
  have hF'b : ∀ n ω, |F' n ω| ≤ 4 := by
    intro n ω
    simp only [hF', abs_mul, hs1, one_mul]
    have h1 := S2_le_of_Bq p hp _ (hzB n ω)
    have h2 := hgb (x n ω, V (n+1) ω)
    calc |S2 (z n ω) - gX n ω| ≤ |S2 (z n ω)| + |gX n ω| := abs_sub _ _
      _ ≤ 4 := by simp only [hgX]; linarith
  have hgXi : ∀ n, Integrable (gX n) P := fun n =>
    Integrable.of_bound (hgXm n).aestronglyMeasurable 2
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgb _)
  have hF'i : ∀ n, Integrable (F' n) P := fun n =>
    Integrable.of_bound (hF'm n).aestronglyMeasurable 4
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hF'b n ω)
  set G : ℕ → Ω → ℝ := fun n => P[Y (n+1) - Y n | ℱ n] with hG
  have hdecomp : ∀ n, Y (n+1) - Y n = (-s * r n) • gX n + (-r n) • F' n := by
    intro n; funext ω
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hinc, hF']
    ring
  have hGeq : ∀ n, G n =ᵐ[P] fun ω => (-s * r n) * Dm p μ (x n ω) + (-r n) * P[F' n | ℱ n] ω := by
    intro n
    simp only [hG]
    rw [hdecomp n]
    refine (condExp_add ((hgXi n).smul _) ((hF'i n).smul _) _).trans ?_
    refine ((condExp_smul _ _ _).add (condExp_smul _ _ _)).trans ?_
    filter_upwards [hfreeze n] with ω hω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show P[gX n | ℱ n] ω = Dm p μ (x n ω) from hω]
  -- lower bound for the correction term
  set φ : ℕ → Ω → ℝ := fun n ω => if N0 ≤ n ∧ x n ω ∈ Nb then -(2 * δ) else -4 with hφ
  have hφm : ∀ n, StronglyMeasurable[ℱ n] (φ n) := by
    intro n
    apply Measurable.stronglyMeasurable
    by_cases hn : N0 ≤ n
    · have : φ n = fun ω => if x n ω ∈ Nb then -(2 * δ) else -4 := by
        funext ω; simp [hφ, hn]
      rw [this]
      exact Measurable.ite ((hadapt n) Metric.isOpen_ball.measurableSet) measurable_const
        measurable_const
    · have : φ n = fun _ => -4 := by funext ω; simp [hφ, hn]
      rw [this]; exact measurable_const
  have hφi : ∀ n, Integrable (φ n) P := fun n =>
    Integrable.of_bound ((hφm n).mono (ℱ.le n)).aestronglyMeasurable (2 * δ + 4)
      (Eventually.of_forall fun ω => by
        have hδ0 : 0 < δ := by positivity
        simp only [hφ, Real.norm_eq_abs]; split_ifs
        · rw [abs_neg, abs_of_pos (by positivity)]; linarith
        · norm_num; linarith)
  have hVS : ∀ n, ∀ᵐ ω ∂P, V (n+1) ω ∈ Supp := fun n =>
    ae_of_ae_map (hVm (n+1)).aemeasurable (by rw [hlaw (n+1)]; exact hS)
  have hφle : ∀ n, φ n ≤ᵐ[P] F' n := by
    intro n
    filter_upwards [hVS n] with ω hω
    simp only [hφ]
    split_ifs with hc
    · obtain ⟨hn, hxN⟩ := hc
      have hxi : ∀ i, |x n ω i| ≤ 1/2 := by
        intro i
        have h1 : ‖x n ω‖ < min η (1/2) := by simpa [hNb] using hxN
        have h2 : ‖x n ω i‖ ≤ ‖x n ω‖ := norm_le_pi_norm _ i
        rw [Real.norm_eq_abs] at h2
        linarith [min_le_right η (1/2)]
      set u := x n ω - toF (V (n+1) ω) with hu
      have huU : u ∈ Ubox := mem_Ubox _ hω _ hxi
      have hdA : dA p u ∈ Bq p := dA_mem p hp u ⟨0, gr_ne p hp u (Ubox_ne u huU) 0⟩
      have hcl := hρc (r n) (hr_pos n) (hr_small n hn) u huU (z n ω) (hzB n ω)
        (hopt n ω (dA p u) hdA)
      have hab := abs_S2_sub_le _ _ _ hcl
      simp only [hF', hgX, hg]
      have : |s * (S2 (z n ω) - S2 (dA p u))| ≤ 2 * δ := by
        rw [abs_mul, hs1, one_mul]; exact hab
      linarith [neg_abs_le (s * (S2 (z n ω) - S2 (dA p u)))]
    · have := hF'b n ω
      linarith [neg_abs_le (F' n ω)]
  have hFc : ∀ n, φ n ≤ᵐ[P] P[F' n | ℱ n] := by
    intro n
    have := condExp_mono (m := ℱ n) (hφi n) (hF'i n) (hφle n)
    rwa [condExp_of_stronglyMeasurable (ℱ.le n) (hφm n) (hφi n)] at this
  -- the good event
  set Good : Set Ω := {ω | ∀ n, G n ω = (-s * r n) * Dm p μ (x n ω) + (-r n) * P[F' n | ℱ n] ω
      ∧ φ n ω ≤ P[F' n | ℱ n] ω} with hGood
  have hGood_ae : ∀ᵐ ω ∂P, ω ∈ Good := by
    rw [hGood]; simp only [Set.mem_setOf_eq]
    rw [ae_all_iff]; intro n
    filter_upwards [hGeq n, hFc n] with ω h1 h2 using ⟨h1, h2⟩
  set A := {ω | Tendsto (fun n => x n ω) atTop (𝓝 0)} with hA
  have hAG : P (A ∩ Good) = 0 := by
    apply drift_event_null ℱ Y hYad hYint (Real.toNNReal (2 * r0)) hR G (fun n => EventuallyEq.rfl)
      r (not_summable_step r0 hr0) (fun n => (hr_pos n).le) (|κ| / 4) (by positivity)
    rintro ω ⟨hωA, hωG⟩
    have hT : Tendsto (fun n => x n ω) atTop (𝓝 0) := hωA
    constructor
    · refine ⟨-s * S2 0, ?_⟩
      exact ((continuous_S2.tendsto 0).comp hT).const_mul (-s)
    · have e1 : ∀ᶠ n in atTop, x n ω ∈ Nb :=
        hT.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min hη one_half_pos)))
      filter_upwards [e1, eventually_ge_atTop N0] with n hn1 hn2
      obtain ⟨hGn, hφn⟩ := hωG n
      have hφv : φ n ω = -(2 * δ) := by simp [hφ, hn1, hn2]
      rw [hφv] at hφn
      have hd : dist (x n ω) 0 < η := by
        have : dist (x n ω) 0 < min η (1/2) := by simpa [hNb] using hn1
        linarith [min_le_left η (1/2)]
      have hD := hηc hd
      change dist (Dm p μ (x n ω)) κ < |κ| / 2 at hD
      rw [Real.dist_eq] at hD
      have hsD : |κ| / 2 ≤ s * Dm p μ (x n ω) := by
        have e : s * Dm p μ (x n ω) = s * κ + s * (Dm p μ (x n ω) - κ) := by ring
        have : |s * (Dm p μ (x n ω) - κ)| < |κ| / 2 := by rw [abs_mul, hs1, one_mul]; exact hD
        rw [e, hsκ]; linarith [neg_abs_le (s * (Dm p μ (x n ω) - κ))]
      rw [hGn]
      have hrn := hr_pos n
      have : (-s * r n) * Dm p μ (x n ω) + (-r n) * P[F' n | ℱ n] ω
          = -(r n) * (s * Dm p μ (x n ω) + P[F' n | ℱ n] ω) := by ring
      rw [this]
      have h3 : |κ| / 4 ≤ s * Dm p μ (x n ω) + P[F' n | ℱ n] ω := by
        simp only [hδ] at hφn; linarith
      nlinarith
  have hGc : P Goodᶜ = 0 := by
    rw [ae_iff] at hGood_ae; exact hGood_ae
  apply measure_mono_null (t := (A ∩ Good) ∪ Goodᶜ)
  · intro ω hω
    by_cases h : ω ∈ Good
    · left; exact ⟨hω, h⟩
    · right; exact h
  · exact measure_union_null hAG hGc

end ILV

namespace ILV

open MeasureTheory Filter Topology Set Real

lemma holderDir_neg (p : ℝ) (g : Fin 2 → ℝ) : holderDir p (-g) = -holderDir p g := by
  funext i; simp [holderDir, Real.sign_neg, abs_neg]; ring

lemma pn_neg (p : ℝ) (u : Fin 2 → ℝ) : pn p (-u) = pn p u := by simp [pn, abs_neg]

lemma euler (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (hu : ∃ i, u i ≠ 0) :
    ∑ i, gr p u i * u i = pn p u := by
  have h := (holderDir_spec p hp u hu).2.1
  unfold gr pn
  have : ∑ i, -holderDir p u i * u i = -∑ i, u i * holderDir p u i := by
    rw [← Finset.sum_neg_distrib]; congr 1; funext i; ring
  rw [this, h, neg_neg]

lemma gr_mem (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (hu : ∃ i, u i ≠ 0) : gr p u ∈ Bq p := by
  have h := (holderDir_spec p hp u hu).1
  show ∑ i, |gr p u i| ^ p.conjExponent ≤ 1
  simp only [gr, abs_neg]; rw [h]

lemma eq_case (p : ℝ) (hp : 1 < p) (u w : Fin 2 → ℝ) (hu : ∃ i, u i ≠ 0) (hw : ∃ i, w i ≠ 0)
    (h : pn p w ≤ ∑ i, gr p u i * w i) : gr p u = gr p w := by
  have hg : ∃ i, (-w) i ≠ 0 := by obtain ⟨i, hi⟩ := hw; exact ⟨i, by simpa using hi⟩
  have hspec := (holderDir_spec p hp (-w) hg).2.1
  have key := holderDir_unique p hp (-w) hg (gr p u) (gr_mem p hp u hu) (by
    rw [hspec]
    have e : ∑ i, (-w) i * gr p u i = -∑ i, gr p u i * w i := by
      rw [← Finset.sum_neg_distrib]; congr 1; funext i; simp; ring
    rw [e]
    have : (∑ j, |(-w) j| ^ p) ^ (1/p) = pn p w := by simp [pn, abs_neg]
    rw [this]; linarith)
  rw [key, holderDir_neg]; funext i; simp [gr]

lemma pn_pos (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (hu : ∃ i, u i ≠ 0) : 0 < pn p u := by
  obtain ⟨i, hi⟩ := hu
  unfold pn
  apply Real.rpow_pos_of_pos
  have hp0 : 0 < p := by linarith
  have : 0 < |u i| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hi) p
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => |u j| ^ p)
    (fun j _ => by positivity) (Finset.mem_univ i))

lemma gr_formula (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (i : Fin 2) :
    gr p u i = Real.sign (u i) * (|u i| / pn p u) ^ (p - 1) := by
  have hP : 0 ≤ pn p u := pn_nonneg p u
  simp only [gr, holderDir, neg_mul, neg_div, neg_neg]
  rw [Real.div_rpow (abs_nonneg _) hP, mul_div_assoc]
  rfl

lemma sign_mul_abs' (t : ℝ) : Real.sign t * |t| = t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [h]; simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

lemma abs_sign_of_ne {t : ℝ} (h : t ≠ 0) : |Real.sign t| = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [Real.sign_of_neg h]; simp
  · rw [Real.sign_of_pos h]; simp

lemma gr_inj (p : ℝ) (hp : 1 < p) (u w : Fin 2 → ℝ) (hu : ∀ i, u i ≠ 0) (hw : ∃ i, w i ≠ 0)
    (h : gr p u = gr p w) : w = (pn p w / pn p u) • u := by
  have hPu := pn_pos p hp u ⟨0, hu 0⟩
  have hPw := pn_pos p hp w hw
  have hp1 : p - 1 ≠ 0 := by linarith
  funext i
  have hi := congrFun h i
  rw [gr_formula p hp, gr_formula p hp] at hi
  have ha : 0 < |u i| / pn p u := div_pos (abs_pos.mpr (hu i)) hPu
  have hapow : 0 < (|u i| / pn p u) ^ (p - 1) := Real.rpow_pos_of_pos ha _
  have hwi : w i ≠ 0 := by
    intro e
    rw [e] at hi; simp at hi
    rcases hi with h1 | h1
    · exact hu i h1
    · linarith
  have habs := congrArg abs hi
  rw [abs_mul, abs_mul, abs_sign_of_ne (hu i), abs_sign_of_ne hwi, one_mul, one_mul,
    abs_of_pos hapow, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at habs
  have hab : |u i| / pn p u = |w i| / pn p w :=
    Real.rpow_left_injOn hp1 (le_of_lt ha) (div_nonneg (abs_nonneg _) hPw.le) habs
  have hsgn : Real.sign (u i) = Real.sign (w i) := by
    rw [habs] at hi
    exact mul_right_cancel₀ (Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hwi) hPw) _).ne' hi
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← sign_mul_abs' (w i), ← sign_mul_abs' (u i), ← hsgn]
  have : |w i| = |u i| / pn p u * pn p w := by rw [hab]; field_simp
  rw [this]; field_simp

theorem tangent_strict (p : ℝ) (hp : 1 < p) (u y : Fin 2 → ℝ) (hu : ∀ i, u i ≠ 0)
    (hne : ∀ t : ℝ, u + y ≠ t • u) : pn p u + ∑ i, gr p u i * y i < pn p (u + y) := by
  by_contra hcon
  push_neg at hcon
  have hw : ∃ i, (u + y) i ≠ 0 := by
    by_contra h0; push_neg at h0
    exact hne 0 (by funext i; simp [h0 i])
  have e : pn p u + ∑ i, gr p u i * y i = ∑ i, gr p u i * (u + y) i := by
    rw [← euler p hp u ⟨0, hu 0⟩, ← Finset.sum_add_distrib]
    congr 1; funext i; simp; ring
  rw [e] at hcon
  have hg := eq_case p hp u (u + y) ⟨0, hu 0⟩ hw hcon
  exact hne _ (gr_inj p hp u (u + y) hu hw hg)

end ILV

namespace ILV

open MeasureTheory Filter Topology Set Real

noncomputable def Sq1 : Set (ℝ × ℝ) := Icc (7/4:ℝ) (9/4) ×ˢ Icc (3/4:ℝ) (5/4)
noncomputable def Sq2 : Set (ℝ × ℝ) := Icc (3/4:ℝ) (5/4) ×ˢ Icc (7/4:ℝ) (9/4)

/-- `x` is parallel to the point `v`. -/
def par (x : Fin 2 → ℝ) (v : ℝ × ℝ) : Prop := x 0 * v.2 = x 1 * v.1

lemma no_both (x : Fin 2 → ℝ) (v1 v2 : ℝ × ℝ) (h1 : v1 ∈ Sq1) (h2 : v2 ∈ Sq2)
    (p1 : par x v1) (p2 : par x v2) : x = 0 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := h1
  obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := h2
  unfold par at p1 p2
  have hD : 0 < v1.1 * v2.2 - v1.2 * v2.1 := by nlinarith
  have e0 : x 0 * (v1.1 * v2.2 - v1.2 * v2.1) = 0 := by linear_combination v1.1 * p2 - v2.1 * p1
  have hx0 : x 0 = 0 := by
    rcases mul_eq_zero.mp e0 with h | h
    · exact h
    · linarith
  have hx1 : x 1 = 0 := by
    rw [hx0, zero_mul] at p1
    rcases mul_eq_zero.mp p1.symm with h | h
    · exact h
    · linarith
  funext i; fin_cases i <;> simp [hx0, hx1]

lemma strict_on (p : ℝ) (hp : 1 < p) (x : Fin 2 → ℝ) (v : ℝ × ℝ) (hv : inC v.1 ∧ inC v.2)
    (hpar : ¬ par x v) :
    pn p (-toF v) + ∑ i, gr p (-toF v) i * x i < pn p (x - toF v) := by
  have hu : ∀ i, (-toF v) i ≠ 0 := by
    intro i; fin_cases i <;> simp [toF] <;> [exact inC_ne hv.1; exact inC_ne hv.2]
  have := tangent_strict p hp (-toF v) x hu (by
    intro t ht
    apply hpar
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp [toF] at h0 h1
    unfold par
    have e0 : x 0 = (1 - t) * v.1 := by linarith
    have e1 : x 1 = (1 - t) * v.2 := by linarith
    rw [e0, e1]; ring)
  have e : -toF v + x = x - toF v := by abel
  rwa [e] at this

lemma Sq1_sub {v : ℝ × ℝ} (h : v ∈ Sq1) : inC v.1 ∧ inC v.2 :=
  ⟨Or.inl ⟨by linarith [h.1.1], by linarith [h.1.2]⟩, Or.inl ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
lemma Sq2_sub {v : ℝ × ℝ} (h : v ∈ Sq2) : inC v.1 ∧ inC v.2 :=
  ⟨Or.inl ⟨by linarith [h.1.1], by linarith [h.1.2]⟩, Or.inl ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

lemma unifQ_full (a b ε : ℝ) (hε : 0 < ε) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hsub : Icc (a - ε) (a + ε) ×ˢ Icc (b - ε) (b + ε) ⊆ S) : unifQ a b ε S = 1 := by
  haveI := unifQ_prob a b ε hε
  apply (prob_compl_eq_zero_iff hS).mp
  have : ∀ᵐ v ∂(unifQ a b ε), v ∈ S := by
    filter_upwards [unifQ_ae a b ε] with v hv using hsub hv
  exact ae_iff.mp this

lemma voters_ge1 (w ε : ℝ) (S : Set (ℝ × ℝ)) :
    ENNReal.ofReal w * unifQ 2 1 ε S ≤ voters w ε S := by
  simp only [voters, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [add_assoc]; exact le_self_add
lemma voters_ge2 (w ε : ℝ) (S : Set (ℝ × ℝ)) :
    ENNReal.ofReal w * unifQ 1 2 ε S ≤ voters w ε S := by
  simp only [voters, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  calc ENNReal.ofReal w * unifQ 1 2 ε S
      ≤ ENNReal.ofReal w * unifQ 2 1 ε S + ENNReal.ofReal w * unifQ 1 2 ε S := le_add_self
    _ ≤ _ := le_self_add

/-- The point 0 is the unique minimiser of the total p-distance. -/
theorem social_opt_strict (p : ℝ) (hp : 1 < p) (w ε : ℝ) (hε : 0 < ε) (hε4 : ε ≤ 1/4)
    (hw0 : 0 < w) (hw1 : w ≤ 1/2) (hG : ∀ i, ∫ v, gr p (-toF v) i ∂(voters w ε) = 0)
    (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    ∫ v, pn p (-toF v) ∂(voters w ε) < ∫ v, pn p (x - toF v) ∂(voters w ε) := by
  haveI := voters_prob w ε hε hw0.le hw1
  have hS := voters_ae w ε hε4
  set μ := voters w ε
  set f : ℝ × ℝ → ℝ := fun v => pn p (x - toF v) - (pn p (-toF v) + (gr p (-toF v) 0 * x 0 + gr p (-toF v) 1 * x 1))
  have gi : ∀ i, Integrable (fun v => gr p (-toF v) i * x i) μ := fun i =>
    (integrable_bdd μ _ ((measurable_pi_iff.mp (measurable_gr p) i).comp measurable_negToF) 1
      (fun v => gr_bound p hp _ i)).mul_const _
  have i0 : Integrable (fun v => pn p (-toF v)) μ :=
    integrable_of_supp μ hS _ ((continuous_pn p hp).comp continuous_toF.neg)
  have ix : Integrable (fun v => pn p (x - toF v)) μ :=
    integrable_of_supp μ hS _ ((continuous_pn p hp).comp (continuous_const.sub continuous_toF))
  have hfi : Integrable f μ := ix.sub (i0.add ((gi 0).add (gi 1)))
  have hf0 : 0 ≤ f := by
    intro v
    have := tangent p hp (-toF v) x
    rw [Fin.sum_univ_two] at this
    have e : -toF v + x = x - toF v := by abel
    rw [e] at this
    simp only [Pi.zero_apply, f]; linarith
  have hfpos : ∀ v, inC v.1 ∧ inC v.2 → ¬ par x v → 0 < f v := by
    intro v hv hpar
    have := strict_on p hp x v hv hpar
    rw [Fin.sum_univ_two] at this
    simp only [f]; linarith
  have hsupp : 0 < μ (Function.support f) := by
    have hw' : (0:ENNReal) < ENNReal.ofReal w := ENNReal.ofReal_pos.mpr hw0
    have m1 : MeasurableSet Sq1 := measurableSet_Icc.prod measurableSet_Icc
    have m2 : MeasurableSet Sq2 := measurableSet_Icc.prod measurableSet_Icc
    by_cases hc : ∃ v1 ∈ Sq1, par x v1
    · obtain ⟨v1, hv1, hp1⟩ := hc
      have hsub : Sq2 ⊆ Function.support f := fun v hv =>
        (hfpos v (Sq2_sub hv) (fun hp2 => hx (no_both x v1 v hv1 hv hp1 hp2))).ne'
      have hfull : unifQ 1 2 ε Sq2 = 1 := unifQ_full 1 2 ε hε Sq2 m2 (by
        rintro v ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      calc (0:ENNReal) < ENNReal.ofReal w * unifQ 1 2 ε Sq2 := by rw [hfull, mul_one]; exact hw'
        _ ≤ μ Sq2 := voters_ge2 w ε Sq2
        _ ≤ μ (Function.support f) := measure_mono hsub
    · push_neg at hc
      have hsub : Sq1 ⊆ Function.support f := fun v hv =>
        (hfpos v (Sq1_sub hv) (hc v hv)).ne'
      have hfull : unifQ 2 1 ε Sq1 = 1 := unifQ_full 2 1 ε hε Sq1 m1 (by
        rintro v ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      calc (0:ENNReal) < ENNReal.ofReal w * unifQ 2 1 ε Sq1 := by rw [hfull, mul_one]; exact hw'
        _ ≤ μ Sq1 := voters_ge1 w ε Sq1
        _ ≤ μ (Function.support f) := measure_mono hsub
  have hint := (integral_pos_iff_support_of_nonneg hf0 hfi).mpr hsupp
  have a0 := integral_sub ix (i0.add ((gi 0).add (gi 1)))
  simp only [Pi.add_apply] at a0
  have a1 := integral_add i0 ((gi 0).add (gi 1))
  have a2 := integral_add (gi 0) (gi 1)
  simp only [Pi.add_apply] at a1 a2
  simp only [f] at hint
  rw [a0, a1, a2, integral_mul_const, integral_mul_const, hG 0, hG 1] at hint
  linarith

end ILV

namespace ILV

open MeasureTheory Filter Topology Set Real

lemma gr_inj' (p : ℝ) (hp : 1 < p) (u w : Fin 2 → ℝ) (hu : ∃ i, u i ≠ 0) (hw : ∃ i, w i ≠ 0)
    (h : gr p u = gr p w) : w = (pn p w / pn p u) • u := by
  have hPu := pn_pos p hp u hu
  have hPw := pn_pos p hp w hw
  have hp1 : p - 1 ≠ 0 := by linarith
  funext i
  have hi := congrFun h i
  rw [gr_formula p hp, gr_formula p hp] at hi
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hui : u i = 0
  · rw [hui] at hi ⊢
    by_contra hwi
    rw [mul_zero] at hwi
    simp at hi
    have : 0 < (|w i| / pn p w) ^ (p - 1) :=
      Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hwi) hPw) _
    rcases hi.symm with h1 | h1
    · linarith
    · exact hwi h1
  have ha : 0 < |u i| / pn p u := div_pos (abs_pos.mpr hui) hPu
  have hapow : 0 < (|u i| / pn p u) ^ (p - 1) := Real.rpow_pos_of_pos ha _
  have hwi : w i ≠ 0 := by
    intro e
    rw [e] at hi; simp at hi
    rcases hi with h1 | h1
    · exact hui h1
    · linarith
  have habs := congrArg abs hi
  rw [abs_mul, abs_mul, abs_sign_of_ne hui, abs_sign_of_ne hwi, one_mul, one_mul,
    abs_of_pos hapow, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hPw.le) _)] at habs
  have hab : |u i| / pn p u = |w i| / pn p w :=
    Real.rpow_left_injOn hp1 (le_of_lt ha) (div_nonneg (abs_nonneg _) hPw.le) habs
  have hsgn : Real.sign (u i) = Real.sign (w i) := by
    rw [habs] at hi
    exact mul_right_cancel₀ (Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hwi) hPw) _).ne' hi
  rw [← sign_mul_abs' (w i), ← sign_mul_abs' (u i), ← hsgn]
  have : |w i| = |u i| / pn p u * pn p w := by rw [hab]; field_simp
  rw [this]; field_simp

lemma pn_eq_zero (p : ℝ) (hp : 1 < p) (u : Fin 2 → ℝ) (h : pn p u = 0) : u = 0 := by
  by_contra hne
  have : ∃ i, u i ≠ 0 := by
    by_contra h0; push_neg at h0; exact hne (funext h0)
  linarith [pn_pos p hp u this]

lemma pn_zero (p : ℝ) (hp : 1 < p) : pn p 0 = 0 := by
  have : 0 < p := by linarith
  simp [pn, Real.zero_rpow this.ne']
  exact Real.zero_rpow (by positivity)

lemma pn_mid (p : ℝ) (hp : 1 < p) (a b : Fin 2 → ℝ) :
    2 * pn p ((1/2 : ℝ) • (a + b)) ≤ pn p a + pn p b := by
  set c := (1/2 : ℝ) • (a + b)
  have h1 := tangent p hp c (a - c)
  have h2 := tangent p hp c (b - c)
  have ea : c + (a - c) = a := by abel
  have eb : c + (b - c) = b := by abel
  rw [ea] at h1; rw [eb] at h2
  have hs : ∑ i, gr p c i * (a - c) i + ∑ i, gr p c i * (b - c) i = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro i _
    simp only [c, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  linarith

lemma pn_mid_strict (p : ℝ) (hp : 1 < p) (a b : Fin 2 → ℝ) (hab : a ≠ b)
    (he : pn p a = pn p b) : pn p ((1/2 : ℝ) • (a + b)) < pn p a := by
  by_contra hcon; push_neg at hcon
  set c := (1/2 : ℝ) • (a + b)
  have hm : 0 < pn p a := by
    rcases (pn_nonneg p a).lt_or_eq with h | h
    · exact h
    · exfalso; apply hab
      rw [pn_eq_zero p hp a h.symm, pn_eq_zero p hp b (he ▸ h.symm)]
  have h1 := tangent p hp c (a - c)
  have h2 := tangent p hp c (b - c)
  have ea : c + (a - c) = a := by abel
  have eb : c + (b - c) = b := by abel
  rw [ea] at h1; rw [eb] at h2
  have hs : ∑ i, gr p c i * (b - c) i = -∑ i, gr p c i * (a - c) i := by
    rw [← Finset.sum_neg_distrib]; congr 1; funext i
    simp only [c, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [hs] at h2
  have hc0 : ∃ i, c i ≠ 0 := by
    by_contra h0; push_neg at h0
    have : c = 0 := funext h0
    rw [this, pn_zero p hp] at hcon; linarith
  have hnz : ∀ x : Fin 2 → ℝ, 0 < pn p x → ∃ i, x i ≠ 0 := by
    intro x hx; by_contra h0; push_neg at h0
    have : x = 0 := funext h0
    rw [this, pn_zero p hp] at hx; linarith
  set A := ∑ i, gr p c i * (a - c) i
  have hA : A = 0 := by linarith
  have hpc : pn p c = pn p a := by linarith
  have eu := euler p hp c hc0
  have ka : pn p a ≤ ∑ i, gr p c i * a i := by
    have : ∑ i, gr p c i * a i = pn p c + A := by
      rw [← eu, ← Finset.sum_add_distrib]; congr 1; funext i; simp; ring
    linarith
  have kb : pn p b ≤ ∑ i, gr p c i * b i := by
    have : ∑ i, gr p c i * b i = pn p c - A := by
      rw [← eu, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      congr 1; funext i; simp only [c, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    linarith
  have hb0 : 0 < pn p b := he ▸ hm
  have ga := eq_case p hp c a hc0 (hnz a hm) ka
  have gb := eq_case p hp c b hc0 (hnz b hb0) kb
  have := gr_inj' p hp a b (hnz a hm) (hnz b hb0) (ga.symm.trans gb)
  rw [← he, div_self hm.ne', one_smul] at this
  exact hab this.symm

end ILV

namespace ILV

open MeasureTheory Filter Topology Set Real

/-- `z` is a favourite direction: `u + r z` is a closest point to the voter. -/
def fav (p r : ℝ) (u z : Fin 2 → ℝ) : Prop :=
  z ∈ Bq p ∧ ∀ y ∈ Bq p, pn p (u + r • z) ≤ pn p (u + r • y)

lemma rpow_mid (q : ℝ) (hq : 1 ≤ q) (a b : ℝ) :
    |(1/2:ℝ) * (a + b)| ^ q ≤ (1/2) * |a| ^ q + (1/2) * |b| ^ q := by
  have h1 : |(1/2:ℝ) * (a + b)| ≤ (1/2) * |a| + (1/2) * |b| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have := abs_add_le a b; linarith
  calc |(1/2:ℝ) * (a + b)| ^ q ≤ ((1/2) * |a| + (1/2) * |b|) ^ q :=
        Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
    _ ≤ (1/2) * |a| ^ q + (1/2) * |b| ^ q := by
        have := (convexOn_rpow hq).2 (mem_Ici.mpr (abs_nonneg a)) (mem_Ici.mpr (abs_nonneg b))
          (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
        simpa [smul_eq_mul] using this

lemma Bq_mid (p : ℝ) (hp : 1 < p) (z1 z2 : Fin 2 → ℝ) (h1 : z1 ∈ Bq p) (h2 : z2 ∈ Bq p) :
    (1/2 : ℝ) • (z1 + z2) ∈ Bq p := by
  have hq : 1 ≤ p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.lt.le
  unfold Bq at *
  simp only [mem_setOf_eq, Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at *
  have a := rpow_mid _ hq (z1 0) (z2 0)
  have b := rpow_mid _ hq (z1 1) (z2 1)
  linarith

lemma fav_unique (p : ℝ) (hp : 1 < p) (r : ℝ) (hr : 0 < r) (u z1 z2 : Fin 2 → ℝ)
    (h1 : fav p r u z1) (h2 : fav p r u z2) : z1 = z2 := by
  by_contra hne
  set a := u + r • z1
  set b := u + r • z2
  have he : pn p a = pn p b := le_antisymm (h1.2 z2 h2.1) (h2.2 z1 h1.1)
  have hab : a ≠ b := by
    intro e; apply hne
    have : r • z1 = r • z2 := by simpa [a, b] using e
    exact smul_right_injective _ hr.ne' this
  have hm := Bq_mid p hp z1 z2 h1.1 h2.1
  have e : u + r • ((1/2 : ℝ) • (z1 + z2)) = (1/2 : ℝ) • (a + b) := by
    simp only [a, b]; module
  have := h1.2 _ hm
  rw [e] at this
  linarith [pn_mid_strict p hp a b hab he]

lemma zero_mem_Bq (p : ℝ) (hp : 1 < p) : (0 : Fin 2 → ℝ) ∈ Bq p := by
  have hq : 0 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.pos
  simp [Bq, Real.zero_rpow hq.ne']

lemma fav_exists (p : ℝ) (hp : 1 < p) (r : ℝ) (u : Fin 2 → ℝ) : ∃ z, fav p r u z := by
  obtain ⟨z, hz, hmin⟩ := (Bq_isCompact p hp).exists_isMinOn ⟨0, zero_mem_Bq p hp⟩
    ((continuous_pn p hp).comp (continuous_const.add (continuous_const_smul r))).continuousOn
  exact ⟨z, hz, fun y hy => hmin hy⟩

open Classical in
/-- The favourite direction (unique when `r > 0`). -/
noncomputable def resp (p r : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if h : ∃ z, fav p r u z then Classical.choose h else 0

lemma resp_fav (p : ℝ) (hp : 1 < p) (r : ℝ) (u : Fin 2 → ℝ) : fav p r u (resp p r u) := by
  have h := fav_exists p hp r u
  unfold resp; rw [dif_pos h]; exact Classical.choose_spec h

lemma continuous_resp (p : ℝ) (hp : 1 < p) (r : ℝ) (hr : 0 < r) : Continuous (resp p r) := by
  rw [continuous_iff_seqContinuous]
  intro us u hus
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨L, hL, φ, hφ, hlim⟩ := (Bq_isCompact p hp).tendsto_subseq
    (x := fun k => resp p r (us (ns k))) (fun k => (resp_fav p hp r _).1)
  refine ⟨φ, ?_⟩
  have hu' : Tendsto (fun k => us (ns (φ k))) atTop (𝓝 u) :=
    hus.comp (hns.comp hφ.tendsto_atTop)
  have hfav : fav p r u L := by
    refine ⟨hL, fun y hy => ?_⟩
    have t1 : Tendsto (fun k => pn p (us (ns (φ k)) + r • resp p r (us (ns (φ k))))) atTop
        (𝓝 (pn p (u + r • L))) :=
      ((continuous_pn p hp).tendsto _).comp (hu'.add (hlim.const_smul r))
    have t2 : Tendsto (fun k => pn p (us (ns (φ k)) + r • y)) atTop (𝓝 (pn p (u + r • y))) :=
      ((continuous_pn p hp).tendsto _).comp (hu'.add tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto' t1 t2 fun k => (resp_fav p hp r _).2 y hy
  have := fav_unique p hp r hr u L (resp p r u) hfav (resp_fav p hp r u)
  rw [this] at hlim
  exact hlim

lemma measurable_resp (p : ℝ) (hp : 1 < p) (r : ℝ) (hr : 0 < r) : Measurable (resp p r) :=
  (continuous_resp p hp r hr).measurable

/-- Projection of `t` onto the interval between `0` and `s`. -/
noncomputable def prj (s t : ℝ) : ℝ := max (min s 0) (min (max s 0) t)

lemma prj_facts (s t : ℝ) : |prj s t| ≤ |t| ∧ |prj s t - s| ≤ |t - s| ∧
    min s 0 ≤ prj s t ∧ prj s t ≤ max s 0 := by
  unfold prj
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma between_real (u r q : ℝ) (hr : 0 < r) (h1 : min (-u/r) 0 ≤ q) (h2 : q ≤ max (-u/r) 0) :
    min u 0 ≤ u + r * q ∧ u + r * q ≤ max u 0 := by
  have e : r * (-u/r) = -u := by field_simp
  rcases le_total 0 u with hu | hu
  · have hs : -u/r ≤ 0 := by rw [div_nonpos_iff]; right; constructor <;> linarith
    rw [min_eq_left hs] at h1; rw [max_eq_right hs] at h2
    rw [min_eq_right hu, max_eq_left hu]
    constructor <;> nlinarith
  · have hs : 0 ≤ -u/r := div_nonneg (by linarith) hr.le
    rw [min_eq_right hs] at h1; rw [max_eq_left hs] at h2
    rw [min_eq_left hu, max_eq_right hu]
    constructor <;> nlinarith

lemma pn_mono (p : ℝ) (hp : 1 < p) (a b : Fin 2 → ℝ) (h : ∀ i, |a i| ≤ |b i|) : pn p a ≤ pn p b := by
  unfold pn
  have hp0 : 0 < p := by linarith
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply Finset.sum_le_sum; intro i _
  exact Real.rpow_le_rpow (abs_nonneg _) (h i) hp0.le

/-- The favourite point lies coordinatewise between the current point and the voter. -/
theorem fav_between (p : ℝ) (hp : 1 < p) (r : ℝ) (hr : 0 < r) (u z : Fin 2 → ℝ)
    (hz : fav p r u z) (i : Fin 2) : min (u i) 0 ≤ u i + r * z i ∧ u i + r * z i ≤ max (u i) 0 := by
  set z' : Fin 2 → ℝ := fun j => prj (-u j / r) (z j)
  have hz'B : z' ∈ Bq p := by
    have hq : 0 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.pos
    have := hz.1
    unfold Bq at *
    simp only [mem_setOf_eq] at *
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) this
    exact Real.rpow_le_rpow (abs_nonneg _) (prj_facts _ _).1 hq.le
  have hle : pn p (u + r • z') ≤ pn p (u + r • z) := by
    apply pn_mono p hp; intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z']
    have e : ∀ t, u j + r * t = r * (t - (-u j / r)) := fun t => by field_simp; ring
    rw [e, e, abs_mul, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (prj_facts _ _).2.1 hr.le
  have hfav' : fav p r u z' := ⟨hz'B, fun y hy => le_trans hle (hz.2 y hy)⟩
  have heq := fav_unique p hp r hr u z' z hfav' hz
  have hf := prj_facts (-u i / r) (z i)
  have : z i = prj (-u i / r) (z i) := (congrFun heq i).symm
  rw [this]
  exact between_real (u i) r _ hr hf.2.2.1 hf.2.2.2

end ILV

namespace ILV

open MeasureTheory Filter Topology Set Real ProbabilityTheory

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Main probabilistic theorem: if the mean Model A drift at 0 is nonzero, the
iterative local voting process (exact favourite points in shrinking q-balls)
converges to 0 with probability zero. -/
theorem process_not_converge' (p : ℝ) (hp : 1 < p) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ v ∂μ, v ∈ Supp) (hκ : Dm p μ 0 ≠ 0)
    (V : ℕ → Ω → ℝ × ℝ) (hVm : ∀ n, Measurable (V n)) (hind : iIndepFun V P)
    (hlaw : ∀ n, P.map (V n) = μ)
    (x : ℕ → Ω → (Fin 2 → ℝ)) (x0 : Fin 2 → ℝ) (r0 : ℝ) (hr0 : 0 < r0)
    (hx0 : ∀ ω, x 0 ω = x0)
    (hincb : ∀ (n : ℕ) ω i, |x (n+1) ω i - x n ω i| ≤ r0 / ((n:ℝ)+1))
    (hfav : ∀ n : ℕ, ∀ᵐ ω ∂P, fav p (r0 / ((n:ℝ)+1)) (x n ω - toF (V (n+1) ω))
      ((r0 / ((n:ℝ)+1))⁻¹ • (x (n+1) ω - x n ω)))
    (hadapt : ∀ n, Measurable[Filtration.natural V (fun n => (hVm n).stronglyMeasurable) n] (x n)) :
    P {ω | Tendsto (fun n => x n ω) atTop (𝓝 0)} = 0 := by
  classical
  set z : ℕ → Ω → (Fin 2 → ℝ) := fun (n : ℕ) ω => (r0 / ((n:ℝ)+1))⁻¹ • (x (n+1) ω - x n ω) with hzdef
  have hstep : ∀ n ω, x (n+1) ω = x n ω + (r0 / (n+1)) • z n ω := by
    intro n ω; simp only [hzdef, smul_smul]
    rw [mul_inv_cancel₀ (by positivity), one_smul]; abel
  have hzS : ∀ n ω, |S2 (z n ω)| ≤ 2 := by
    intro n ω
    have hrp : 0 < r0 / (n+1) := by positivity
    have hzi : ∀ i, |z n ω i| ≤ 1 := by
      intro i
      simp only [hzdef, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_inv,
        abs_of_pos hrp]
      rw [inv_mul_le_iff₀ hrp, mul_one]; exact hincb n ω i
    unfold S2
    calc |z n ω 0 + z n ω 1| ≤ |z n ω 0| + |z n ω 1| := abs_add_le _ _
      _ ≤ 2 := by linarith [hzi 0, hzi 1]
  set ℱ := Filtration.natural V (fun n => (hVm n).stronglyMeasurable) with hℱ
  set κ := Dm p μ 0 with hκdef
  set s : ℝ := if 0 < κ then 1 else -1 with hs
  have hsκ : s * κ = |κ| := by
    rw [hs]; split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hκ)]; ring
  have hs1 : |s| = 1 := by rw [hs]; split_ifs <;> simp
  have hκ0 : 0 < |κ| := abs_pos.mpr hκ
  set δ := |κ| / 8 with hδ
  obtain ⟨ρ, hρ, hρc⟩ := step_close p hp Ubox Ubox_compact Ubox_ne δ (by positivity)
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp (D_cont p hp μ hS) (|κ| / 2) (by positivity)
  set Nb : Set (Fin 2 → ℝ) := Metric.ball 0 (min η (1/2)) with hNb
  obtain ⟨N0, hN0⟩ := exists_nat_gt (r0 / ρ)
  set r : ℕ → ℝ := fun n => r0 / (n + 1) with hr
  have hr_pos : ∀ n, 0 < r n := fun n => by simp only [hr]; positivity
  have hr_le : ∀ n, r n ≤ r0 := fun n => by
    simp only [hr]; rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hr_small : ∀ n, N0 ≤ n → r n < ρ := fun n hn => by
    simp only [hr]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hρ] at hN0
    have : (N0:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  -- measurability
  have hxm : ∀ n, Measurable (x n) := fun n => (hadapt n).mono (ℱ.le n) le_rfl
  have hzm : ∀ n, Measurable (z n) := fun n => by
    simp only [hzdef]; exact ((hxm (n+1)).sub (hxm n)).const_smul ((r0 / ((n:ℝ)+1))⁻¹)
  -- the process Y
  set Y : ℕ → Ω → ℝ := fun n ω => -s * S2 (x n ω) with hY
  have hYad : StronglyAdapted ℱ Y := fun n =>
    ((measurable_S2.comp (hadapt n)).const_mul (-s)).stronglyMeasurable
  have hbdd : ∀ n ω, |S2 (x n ω)| ≤ |S2 x0| + 2 * r0 * n := by
    intro n ω
    induction n with
    | zero => simp [hx0 ω]
    | succ k ih =>
      rw [hstep k ω, S2_add_smul]
      have hz2 := hzS k ω
      have hrk : r0 / (k + 1) ≤ r0 := hr_le k
      have hrk0 : 0 < r0 / (k + 1) := hr_pos k
      calc |S2 (x k ω) + r0 / (↑k + 1) * S2 (z k ω)|
          ≤ |S2 (x k ω)| + |r0 / (↑k + 1) * S2 (z k ω)| := abs_add_le _ _
        _ ≤ |S2 x0| + 2 * r0 * k + r0 * 2 := by
          rw [abs_mul, abs_of_pos hrk0]
          have : r0 / (↑k + 1) * |S2 (z k ω)| ≤ r0 * 2 :=
            mul_le_mul hrk hz2 (abs_nonneg _) hr0.le
          linarith
        _ = |S2 x0| + 2 * r0 * ↑(k + 1) := by push_cast; ring
  have hYint : ∀ n, Integrable (Y n) P := fun n => by
    refine Integrable.of_bound ((hYad n).mono (ℱ.le n)).aestronglyMeasurable
      (|S2 x0| + 2 * r0 * n) (Eventually.of_forall fun ω => ?_)
    simp only [hY, Real.norm_eq_abs, abs_mul, abs_neg, hs1, one_mul]
    exact hbdd n ω
  have hinc : ∀ n ω, Y (n+1) ω - Y n ω = -s * r n * S2 (z n ω) := by
    intro n ω; simp only [hY, hr]; rw [hstep n ω, S2_add_smul]; ring
  have hR : ∀ n ω, |Y (n+1) ω - Y n ω| ≤ (Real.toNNReal (2 * r0) : ℝ) := by
    intro n ω
    rw [hinc, Real.coe_toNNReal _ (by positivity), abs_mul, abs_mul, abs_neg, hs1, one_mul,
      abs_of_pos (hr_pos n)]
    nlinarith [hr_le n, hzS n ω, abs_nonneg (S2 (z n ω)), hr_pos n]
  -- conditional expectation of the frozen part
  set g : (Fin 2 → ℝ) × (ℝ × ℝ) → ℝ := fun q => S2 (dA p (q.1 - toF q.2)) with hg
  have hgm : Measurable g := measurable_S2.comp ((measurable_dA p).comp
    (measurable_fst.sub (measurable_toF.comp measurable_snd)))
  have hgb : ∀ q, |g q| ≤ 2 := fun q => S2_bound p hp _
  have hfreeze : ∀ n, P[fun ω => g (x n ω, V (n+1) ω) | ℱ n] =ᵐ[P] fun ω => Dm p μ (x n ω) := by
    intro n
    have hI : Indep (ℱ n) (MeasurableSpace.comap (V (n+1)) inferInstance) P :=
      (hind.indep_comap_natural_of_lt (fun n => (hVm n).stronglyMeasurable)
        (Nat.lt_succ_self n)).symm
    have := condExp_freeze (ℱ.le n) (x n) (hadapt n) (V (n+1)) (hVm (n+1)) hI g hgm 2 hgb
    rw [hlaw (n+1)] at this
    exact this
  set gX : ℕ → Ω → ℝ := fun n ω => g (x n ω, V (n+1) ω) with hgX
  set F' : ℕ → Ω → ℝ := fun n ω => s * (S2 (z n ω) - gX n ω) with hF'
  have hgXm : ∀ n, Measurable (gX n) := fun n => hgm.comp ((hxm n).prodMk (hVm (n+1)))
  have hF'm : ∀ n, Measurable (F' n) := fun n =>
    ((measurable_S2.comp (hzm n)).sub (hgXm n)).const_mul s
  have hF'b : ∀ n ω, |F' n ω| ≤ 4 := by
    intro n ω
    simp only [hF', abs_mul, hs1, one_mul]
    have h1 := hzS n ω
    have h2 := hgb (x n ω, V (n+1) ω)
    calc |S2 (z n ω) - gX n ω| ≤ |S2 (z n ω)| + |gX n ω| := abs_sub _ _
      _ ≤ 4 := by simp only [hgX]; linarith
  have hgXi : ∀ n, Integrable (gX n) P := fun n =>
    Integrable.of_bound (hgXm n).aestronglyMeasurable 2
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgb _)
  have hF'i : ∀ n, Integrable (F' n) P := fun n =>
    Integrable.of_bound (hF'm n).aestronglyMeasurable 4
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hF'b n ω)
  set G : ℕ → Ω → ℝ := fun n => P[Y (n+1) - Y n | ℱ n] with hG
  have hdecomp : ∀ n, Y (n+1) - Y n = (-s * r n) • gX n + (-r n) • F' n := by
    intro n; funext ω
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hinc, hF']
    ring
  have hGeq : ∀ n, G n =ᵐ[P] fun ω => (-s * r n) * Dm p μ (x n ω) + (-r n) * P[F' n | ℱ n] ω := by
    intro n
    simp only [hG]
    rw [hdecomp n]
    refine (condExp_add ((hgXi n).smul _) ((hF'i n).smul _) _).trans ?_
    refine ((condExp_smul _ _ _).add (condExp_smul _ _ _)).trans ?_
    filter_upwards [hfreeze n] with ω hω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show P[gX n | ℱ n] ω = Dm p μ (x n ω) from hω]
  -- lower bound for the correction term
  set φ : ℕ → Ω → ℝ := fun n ω => if N0 ≤ n ∧ x n ω ∈ Nb then -(2 * δ) else -4 with hφ
  have hφm : ∀ n, StronglyMeasurable[ℱ n] (φ n) := by
    intro n
    apply Measurable.stronglyMeasurable
    by_cases hn : N0 ≤ n
    · have : φ n = fun ω => if x n ω ∈ Nb then -(2 * δ) else -4 := by
        funext ω; simp [hφ, hn]
      rw [this]
      exact Measurable.ite ((hadapt n) Metric.isOpen_ball.measurableSet) measurable_const
        measurable_const
    · have : φ n = fun _ => -4 := by funext ω; simp [hφ, hn]
      rw [this]; exact measurable_const
  have hφi : ∀ n, Integrable (φ n) P := fun n =>
    Integrable.of_bound ((hφm n).mono (ℱ.le n)).aestronglyMeasurable (2 * δ + 4)
      (Eventually.of_forall fun ω => by
        have hδ0 : 0 < δ := by positivity
        simp only [hφ, Real.norm_eq_abs]; split_ifs
        · rw [abs_neg, abs_of_pos (by positivity)]; linarith
        · norm_num; linarith)
  have hVS : ∀ n, ∀ᵐ ω ∂P, V (n+1) ω ∈ Supp := fun n =>
    ae_of_ae_map (hVm (n+1)).aemeasurable (by rw [hlaw (n+1)]; exact hS)
  have hφle : ∀ n, φ n ≤ᵐ[P] F' n := by
    intro n
    filter_upwards [hVS n, hfav n] with ω hω hfv
    simp only [hφ]
    split_ifs with hc
    · obtain ⟨hn, hxN⟩ := hc
      have hxi : ∀ i, |x n ω i| ≤ 1/2 := by
        intro i
        have h1 : ‖x n ω‖ < min η (1/2) := by simpa [hNb] using hxN
        have h2 : ‖x n ω i‖ ≤ ‖x n ω‖ := norm_le_pi_norm _ i
        rw [Real.norm_eq_abs] at h2
        linarith [min_le_right η (1/2)]
      set u := x n ω - toF (V (n+1) ω) with hu
      have huU : u ∈ Ubox := mem_Ubox _ hω _ hxi
      have hdA : dA p u ∈ Bq p := dA_mem p hp u ⟨0, gr_ne p hp u (Ubox_ne u huU) 0⟩
      have hcl := hρc (r n) (hr_pos n) (hr_small n hn) u huU (z n ω) hfv.1
        (hfv.2 (dA p u) hdA)
      have hab := abs_S2_sub_le _ _ _ hcl
      simp only [hF', hgX, hg]
      have : |s * (S2 (z n ω) - S2 (dA p u))| ≤ 2 * δ := by
        rw [abs_mul, hs1, one_mul]; exact hab
      linarith [neg_abs_le (s * (S2 (z n ω) - S2 (dA p u)))]
    · have := hF'b n ω
      linarith [neg_abs_le (F' n ω)]
  have hFc : ∀ n, φ n ≤ᵐ[P] P[F' n | ℱ n] := by
    intro n
    have := condExp_mono (m := ℱ n) (hφi n) (hF'i n) (hφle n)
    rwa [condExp_of_stronglyMeasurable (ℱ.le n) (hφm n) (hφi n)] at this
  -- the good event
  set Good : Set Ω := {ω | ∀ n, G n ω = (-s * r n) * Dm p μ (x n ω) + (-r n) * P[F' n | ℱ n] ω
      ∧ φ n ω ≤ P[F' n | ℱ n] ω} with hGood
  have hGood_ae : ∀ᵐ ω ∂P, ω ∈ Good := by
    rw [hGood]; simp only [Set.mem_setOf_eq]
    rw [ae_all_iff]; intro n
    filter_upwards [hGeq n, hFc n] with ω h1 h2 using ⟨h1, h2⟩
  set A := {ω | Tendsto (fun n => x n ω) atTop (𝓝 0)} with hA
  have hAG : P (A ∩ Good) = 0 := by
    apply drift_event_null ℱ Y hYad hYint (Real.toNNReal (2 * r0)) hR G (fun n => EventuallyEq.rfl)
      r (not_summable_step r0 hr0) (fun n => (hr_pos n).le) (|κ| / 4) (by positivity)
    rintro ω ⟨hωA, hωG⟩
    have hT : Tendsto (fun n => x n ω) atTop (𝓝 0) := hωA
    constructor
    · refine ⟨-s * S2 0, ?_⟩
      exact ((continuous_S2.tendsto 0).comp hT).const_mul (-s)
    · have e1 : ∀ᶠ n in atTop, x n ω ∈ Nb :=
        hT.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min hη one_half_pos)))
      filter_upwards [e1, eventually_ge_atTop N0] with n hn1 hn2
      obtain ⟨hGn, hφn⟩ := hωG n
      have hφv : φ n ω = -(2 * δ) := by simp [hφ, hn1, hn2]
      rw [hφv] at hφn
      have hd : dist (x n ω) 0 < η := by
        have : dist (x n ω) 0 < min η (1/2) := by simpa [hNb] using hn1
        linarith [min_le_left η (1/2)]
      have hD := hηc hd
      change dist (Dm p μ (x n ω)) κ < |κ| / 2 at hD
      rw [Real.dist_eq] at hD
      have hsD : |κ| / 2 ≤ s * Dm p μ (x n ω) := by
        have e : s * Dm p μ (x n ω) = s * κ + s * (Dm p μ (x n ω) - κ) := by ring
        have : |s * (Dm p μ (x n ω) - κ)| < |κ| / 2 := by rw [abs_mul, hs1, one_mul]; exact hD
        rw [e, hsκ]; linarith [neg_abs_le (s * (Dm p μ (x n ω) - κ))]
      rw [hGn]
      have hrn := hr_pos n
      have : (-s * r n) * Dm p μ (x n ω) + (-r n) * P[F' n | ℱ n] ω
          = -(r n) * (s * Dm p μ (x n ω) + P[F' n | ℱ n] ω) := by ring
      rw [this]
      have h3 : |κ| / 4 ≤ s * Dm p μ (x n ω) + P[F' n | ℱ n] ω := by
        simp only [hδ] at hφn; linarith
      nlinarith
  have hGc : P Goodᶜ = 0 := by
    rw [ae_iff] at hGood_ae; exact hGood_ae
  apply measure_mono_null (t := (A ∩ Good) ∪ Goodᶜ)
  · intro ω hω
    by_cases h : ω ∈ Good
    · left; exact ⟨hω, h⟩
    · right; exact h
  · exact measure_union_null hAG hGc

end ILV

namespace ILV

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open scoped ENNReal

lemma unifQ_le (a b ε : ℝ) (s : Set (ℝ × ℝ)) :
    unifQ a b ε s ≤ ENNReal.ofReal (1/(2*ε)) * ENNReal.ofReal (1/(2*ε)) * volume s := by
  unfold unifQ unifI
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
    ← Measure.volume_eq_prod]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [← mul_assoc]
  gcongr; exact Measure.restrict_le_self

lemma voters_le (w ε : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1/2) (s : Set (ℝ × ℝ)) :
    voters w ε s ≤ ENNReal.ofReal (1/(2*ε)) * ENNReal.ofReal (1/(2*ε)) * volume s := by
  set K := ENNReal.ofReal (1/(2*ε)) * ENNReal.ofReal (1/(2*ε)) * volume s
  simp only [voters, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  calc ENNReal.ofReal w * unifQ 2 1 ε s + ENNReal.ofReal w * unifQ 1 2 ε s
        + ENNReal.ofReal (1 - 2*w) * unifQ (-1) (-1) ε s
      ≤ ENNReal.ofReal w * K + ENNReal.ofReal w * K + ENNReal.ofReal (1 - 2*w) * K := by
        gcongr <;> exact unifQ_le _ _ _ _
    _ = (ENNReal.ofReal w + ENNReal.ofReal w + ENNReal.ofReal (1 - 2*w)) * K := by ring
    _ = K := by
        rw [← ENNReal.ofReal_add hw0 hw0, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        have : w + w + (1 - 2*w) = 1 := by ring
        rw [this, ENNReal.ofReal_one, one_mul]

/-- The paper's feasible set in our instance: the box `[-2,3]²` (condition C1). -/
def Xbox : Set (Fin 2 → ℝ) := {y | ∀ i, -2 ≤ y i ∧ y i ≤ 3}

/-- Euclidean projection onto the box (coordinatewise clamp). -/
noncomputable def projX (y : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => max (-2) (min 3 (y i))

lemma projX_mem (y : Fin 2 → ℝ) : projX y ∈ Xbox := fun i =>
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma projX_of_mem (y : Fin 2 → ℝ) (hy : y ∈ Xbox) : projX y = y := by
  funext i; simp only [projX]
  rw [min_eq_right (hy i).2, max_eq_right (hy i).1]

lemma projX_near (x y : Fin 2 → ℝ) (hx : x ∈ Xbox) (i : Fin 2) :
    |projX y i - x i| ≤ |y i - x i| := by
  have := hx i
  simp only [projX, abs_eq_max_neg, max_def, min_def]
  split_ifs <;> linarith

lemma continuous_projX : Continuous projX :=
  continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

lemma toF_mem_Xbox (v : ℝ × ℝ) (hv : v ∈ Supp) : toF v ∈ Xbox := by
  intro i
  have h : inC (toF v i) := by fin_cases i <;> simp [toF] <;> [exact hv.1; exact hv.2]
  rcases h with h | h <;> constructor <;> linarith [h.1, h.2]

/-- A Model A step from a point of the box towards a voter in the box stays in the box. -/
lemma step_mem (p : ℝ) (hp : 1 < p) (r : ℝ) (hr : 0 < r) (x : Fin 2 → ℝ) (hx : x ∈ Xbox)
    (v : ℝ × ℝ) (hv : toF v ∈ Xbox) (z : Fin 2 → ℝ) (hz : fav p r (x - toF v) z) :
    x + r • z ∈ Xbox := by
  intro i
  have hb := fav_between p hp r hr _ z hz i
  simp only [Pi.sub_apply] at hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := hx i; have h2 := hv i
  obtain ⟨hb1, hb2⟩ := hb
  constructor
  · rcases le_total (x i - toF v i) 0 with h | h
    · rw [min_eq_left h] at hb1; linarith
    · rw [min_eq_right h] at hb1; linarith
  · rcases le_total (x i - toF v i) 0 with h | h
    · rw [max_eq_right h] at hb2; linarith
    · rw [max_eq_left h] at hb2; linarith

/-- **Main theorem** (answers the "?" in Table 1 of Garg–Kamble–Goel–Marn–Munagala,
*Iterative Local Voting for Collective Decision-making in Continuous Spaces*, JAIR 64 (2019),
arXiv:1702.07984, for Model A with general dual norms). For every `1 < p < ∞`, `p ≠ 2`,
with `q = p/(p-1)` the dual exponent:

* C1: the solution space is the box `X = Xbox = [-2,3]²`, non-empty, bounded, closed, convex,
  with the social optimum `0` in its interior;
* C2/C3: voter ideal points are i.i.d. (`iIndepFun V P`, each with law `μ`), and `μ` has a
  bounded density (`μ s ≤ C · Lebesgue s`) supported in `X`;
* Definition 1: voter utilities are `L_p` normed, `f_v(x) = -‖x - v‖_p` (`pn p`);
* the social optimum `argmax_X E_v f_v` is exactly `{0}`: `0` is the unique minimiser of
  `x ↦ E ‖x - v‖_p`;
* Algorithm 1 with Model A and `L_q` neighbourhoods: `r_t = r0 / t`; the voter `V t` returns a
  favourite point `x_{t-1} + r_t z` with `‖z‖_q ≤ 1` (`fav`, any tie-breaking), and the
  reported point is projected onto `X` (`projX`, the Euclidean projection onto the box);
  here `t = n + 1`;
* the process is adapted to the voters' natural filtration.

Conclusion: the process converges to the social optimum with probability zero. -/
theorem modelA_not_optimal (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
      (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s, μ s ≤ C * volume s) ∧
      μ {v | toF v ∉ Xbox} = 0 ∧
      (0 : Fin 2 → ℝ) ∈ interior Xbox ∧
      (∀ x : Fin 2 → ℝ, x ≠ 0 → ∫ v, pn p (0 - toF v) ∂μ < ∫ v, pn p (x - toF v) ∂μ) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (V : ℕ → Ω → ℝ × ℝ) (hVm : ∀ n, Measurable (V n)), iIndepFun V P →
        (∀ n, P.map (V n) = μ) →
        ∀ (x z : ℕ → Ω → (Fin 2 → ℝ)) (x0 : Fin 2 → ℝ) (r0 : ℝ), 0 < r0 → x0 ∈ Xbox →
        (∀ ω, x 0 ω = x0) →
        (∀ (n : ℕ) ω, x (n+1) ω = projX (x n ω + (r0 / ((n:ℝ)+1)) • z n ω)) →
        (∀ (n : ℕ) ω, fav p (r0 / ((n:ℝ)+1)) (x n ω - toF (V (n+1) ω)) (z n ω)) →
        (∀ n, Measurable[Filtration.natural V (fun n => (hVm n).stronglyMeasurable) n] (x n)) →
        P {ω | Tendsto (fun n => x n ω) atTop (𝓝 0)} = 0 := by
  obtain ⟨ε, hε, hε4, hw0, hw1, hz, hκ⟩ := choice p hp hp2
  set w := wf p ε
  have hμ := voters_prob w ε hε hw0.le hw1.le
  have hS := voters_ae w ε hε4
  refine ⟨voters w ε, hμ, ⟨_, ?_, voters_le w ε hw0.le hw1.le⟩, ?_, ?_, ?_, ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · exact measure_mono_null (show {v | toF v ∉ Xbox} ⊆ {v | ¬ v ∈ Supp} from
      fun v hv hv' => hv (toF_mem_Xbox v hv')) (ae_iff.mp hS)
  · rw [mem_interior]
    refine ⟨{y | ∀ i, -1 < y i ∧ y i < 1}, fun y hy i => ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩, ?_,
      fun i => by simp⟩
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i => by
      rw [Set.setOf_and]
      exact (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
  · intro x hx
    simp only [zero_sub]
    exact social_opt_strict p hp w ε hε hε4 hw0 hw1.le (voters_G p hp w ε hε hw0.le hw1.le hz) x hx
  · intro Ω _ P _ V hVm hind hlaw x z x0 r0 hr0 hx0X hx0 hstep hfv hadapt
    have hD : Dm p (voters w ε) 0 ≠ 0 := by
      unfold Dm; rw [voters_D0 p hp w ε hε hw0.le hw1.le]; exact hκ
    have hxX : ∀ n ω, x n ω ∈ Xbox := by
      intro n ω; cases n with
      | zero => rw [hx0 ω]; exact hx0X
      | succ k => rw [hstep k ω]; exact projX_mem _
    have hrp : ∀ n : ℕ, 0 < r0 / ((n:ℝ)+1) := fun n => by positivity
    apply process_not_converge' p hp (voters w ε) hS hD V hVm hind hlaw x x0 r0 hr0 hx0 _ _ hadapt
    · intro n ω i
      rw [hstep n ω]
      refine le_trans (projX_near _ _ (hxX n ω) i) ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
        abs_of_pos (hrp n)]
      have := abs_le_one_of_sum p hp _ (hfv n ω).1 i
      nlinarith [hrp n]
    · intro n
      have hVS : ∀ᵐ ω ∂P, V (n+1) ω ∈ Supp :=
        ae_of_ae_map (hVm (n+1)).aemeasurable (by rw [hlaw (n+1)]; exact hS)
      filter_upwards [hVS] with ω hω
      have hin := step_mem p hp _ (hrp n) _ (hxX n ω) _ (toF_mem_Xbox _ hω) _ (hfv n ω)
      have e : (r0 / ((n:ℝ)+1))⁻¹ • (x (n+1) ω - x n ω) = z n ω := by
        rw [hstep n ω, projX_of_mem _ hin, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ (hrp n).ne', one_smul]
      rw [e]; exact hfv n ω

/-- The hypotheses of `modelA_not_optimal` can be met: on any probability space with
measurable voters, the ILV process with Model A responses exists (the favourite point is
unique and depends continuously on the voter, so the rule is measurable). -/
theorem modelA_process_exists (p : ℝ) (hp : 1 < p) {Ω : Type} [MeasurableSpace Ω]
    (V : ℕ → Ω → ℝ × ℝ) (hVm : ∀ n, Measurable (V n)) (x0 : Fin 2 → ℝ) (r0 : ℝ) (hr0 : 0 < r0) :
    ∃ x z : ℕ → Ω → (Fin 2 → ℝ), (∀ ω, x 0 ω = x0) ∧
      (∀ (n : ℕ) ω, x (n+1) ω = projX (x n ω + (r0 / ((n:ℝ)+1)) • z n ω)) ∧
      (∀ (n : ℕ) ω, fav p (r0 / ((n:ℝ)+1)) (x n ω - toF (V (n+1) ω)) (z n ω)) ∧
      (∀ n, Measurable[Filtration.natural V (fun n => (hVm n).stronglyMeasurable) n] (x n)) := by
  set ℱ := Filtration.natural V (fun n => (hVm n).stronglyMeasurable)
  let rr : ℕ → ℝ := fun n => r0 / ((n:ℝ)+1)
  have hrp : ∀ n, 0 < rr n := fun n => by positivity
  let x : ℕ → Ω → (Fin 2 → ℝ) := fun n => Nat.rec (fun _ => x0)
    (fun k xk ω => projX (xk ω + rr k • resp p (rr k) (xk ω - toF (V (k+1) ω)))) n
  let z : ℕ → Ω → (Fin 2 → ℝ) := fun n ω => resp p (rr n) (x n ω - toF (V (n+1) ω))
  refine ⟨x, z, fun ω => rfl, fun n ω => rfl, fun n ω => resp_fav p hp _ _, ?_⟩
  have hVad : ∀ n, Measurable[ℱ n] (V n) := fun n =>
    (Filtration.stronglyAdapted_natural (fun n => (hVm n).stronglyMeasurable) n).measurable
  intro n
  induction n with
  | zero => exact measurable_const
  | succ k ih =>
    have ih' : Measurable[ℱ (k+1)] (x k) := ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl
    have hz : Measurable[ℱ (k+1)] fun ω => resp p (rr k) (x k ω - toF (V (k+1) ω)) :=
      (measurable_resp p hp _ (hrp k)).comp (ih'.sub (measurable_toF.comp (hVad (k+1))))
    exact continuous_projX.measurable.comp (ih'.add (hz.const_smul (rr k)))

end ILV

#print axioms ILV.modelA_not_optimal
#print axioms ILV.modelA_process_exists
