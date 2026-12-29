import Mathlib
open Finset Filter Topology

namespace SINRT
variable {d : ℕ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def inv (x : E d) : E d := (‖x‖^2)⁻¹ • x

lemma norm_inv (x : E d) : ‖inv x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [inv]
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [inv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
  field_simp

lemma inv_inv' (x : E d) : inv (inv x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [inv]
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [inv, norm_inv, inv, smul_smul]
  have : ((‖x‖⁻¹)^2)⁻¹ * (‖x‖^2)⁻¹ = 1 := by field_simp
  rw [this, one_smul]

lemma inv_dist (y a : E d) (hy : y ≠ 0) (ha : a ≠ 0) :
    ‖inv y - inv a‖^2 = ‖y - a‖^2 / (‖y‖^2 * ‖a‖^2) := by
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  unfold inv
  rw [@norm_sub_sq_real, @norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right]
  simp only [Real.norm_eq_abs, abs_inv, abs_pow, abs_norm]
  field_simp
  ring

lemma inv_ne_zero' {x : E d} (hx : x ≠ 0) : inv x ≠ 0 := by
  intro h; have := norm_inv x; rw [h, norm_zero] at this
  exact (inv_ne_zero (norm_ne_zero_iff.mpr hx)) this.symm

/-- A network in the sense of Kantor-Lotker-Parter-Peleg: station positions, powers, noise,
path-loss exponent (the threshold beta plays no role in the SINR function). -/
structure Network (d : ℕ) (ι : Type*) where
  s : ι → E d
  ψ : ι → ℝ
  N : ℝ
  α : ℝ

noncomputable def sinr {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Network d ι) (i : ι)
    (p : E d) : ℝ :=
  A.ψ i * dist (A.s i) p ^ (-A.α) / (∑ j ∈ univ.erase i, A.ψ j * dist (A.s j) p ^ (-A.α) + A.N)

/-- core inequality -/
lemma core (d : ℕ) (hd : 5 ≤ d) (t : Fin d → ℝ) (ht : ∀ i, 0 ≤ t i) (s : ℝ)
    (hs : ∑ i, t i = s) (hs0 : 0 < s) (hs1 : s < 1/10) :
    ∑ i, 2 * (1 + s) / ((1 + s)^2 - 4 * t i) < 2 * (d:ℝ) := by
  set u := 1 + s with hu
  have hti : ∀ i, t i ≤ s := fun i => by
    rw [← hs]; exact Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)
  have hpos : 0 < u^2 - 4*s := by nlinarith
  have hb : ∀ i, 2 * u / (u^2 - 4 * t i) ≤ 2 / u + 8 * t i / (u * (u^2 - 4*s)) := by
    intro i
    have h1 : 0 < u^2 - 4 * t i := by nlinarith [hti i]
    have hu0 : 0 < u := by linarith
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ h1 (by positivity)]
    nlinarith [ht i, hti i, mul_nonneg (ht i) (sub_nonneg.mpr (hti i)), mul_pos hu0 hpos,
      mul_nonneg (mul_nonneg (ht i) (sub_nonneg.mpr (hti i))) hu0.le]
  calc ∑ i, 2 * u / (u^2 - 4 * t i) ≤ ∑ i, (2 / u + 8 * t i / (u * (u^2 - 4*s))) :=
        Finset.sum_le_sum (fun i _ => hb i)
    _ = d * (2 / u) + 8 * s / (u * (u^2 - 4*s)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]
        simp only [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, hs]; simp; ring
    _ < 2 * d := by
        have hu0 : 0 < u := by linarith
        have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
        have e : u^2 - 4*s = (1-s)^2 := by rw [hu]; ring
        rw [e] at hpos ⊢
        have h1 : 8 * s / (u * (1-s)^2) < 2 * d * s / u := by
          rw [div_lt_div_iff₀ (by positivity) hu0]
          have : 4 < d * (1-s)^2 := by nlinarith
          nlinarith [mul_pos hs0 hu0, mul_pos (mul_pos hs0 hu0) hu0]
        have h2 : (d:ℝ) * (2/u) + 2 * d * s / u = 2 * d := by
          field_simp; rw [hu]
        linarith

/-! The counterexample network in dimension `d ≥ 5`. -/
section Ex
variable (d)

noncomputable def e (i : Fin d) : E d := EuclideanSpace.single i 1
noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1
noncomputable def c (hd : 5 ≤ d) : E d := EuclideanSpace.single ⟨0, by omega⟩ 3
noncomputable def a (hd : 5 ≤ d) (k : Fin d × Bool) : E d := c d hd + sg k.2 • e d k.1

noncomputable def net (hd : 5 ≤ d) : Network d (Option (Fin d × Bool)) where
  s := fun j => match j with | none => 0 | some k => inv (a d hd k)
  ψ := fun j => match j with | none => 1 | some k => (‖a d hd k‖^2)⁻¹
  N := 0
  α := 2


lemma inner_e (z : E d) (i : Fin d) : inner ℝ z (e d i) = z i := by
  simp [e, EuclideanSpace.inner_single_right]

lemma norm_e (i : Fin d) : ‖e d i‖ = 1 := by simp [e]

lemma sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> simp [sg]

lemma norm_sq_eq_sum (z : E d) : ‖z‖^2 = ∑ i, z i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]

lemma norm_sub_sg (z : E d) (k : Fin d × Bool) :
    ‖z - sg k.2 • e d k.1‖^2 = ‖z‖^2 - 2 * sg k.2 * z k.1 + 1 := by
  rw [@norm_sub_sq_real, norm_smul, real_inner_smul_right, inner_e, norm_e, Real.norm_eq_abs,
    mul_one, sq_abs, sg_sq]; ring

/-- the inverted interference sum is strictly below `2d` near `c`, away from `c` -/
lemma F_lt (hd : 5 ≤ d) (y : E d) (h0 : y ≠ c d hd) (h1 : ‖y - c d hd‖^2 < 1/10) :
    ∑ k : Fin d × Bool, (‖y - a d hd k‖^2)⁻¹ < 2 * d := by
  set z := y - c d hd with hz
  set s := ‖z‖^2 with hsdef
  have hs0 : 0 < s := by
    have : z ≠ 0 := sub_ne_zero.mpr h0
    positivity
  have hya : ∀ k, y - a d hd k = z - sg k.2 • e d k.1 := by
    intro k; simp [a, hz]; abel
  have hzi : ∀ i, z i ^ 2 ≤ s := by
    intro i; rw [hsdef, norm_sq_eq_sum]
    exact Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  have hpair : ∀ i, (‖y - a d hd (i, true)‖^2)⁻¹ + (‖y - a d hd (i, false)‖^2)⁻¹
      = 2 * (1 + s) / ((1 + s)^2 - 4 * z i ^ 2) := by
    intro i
    rw [hya, hya, norm_sub_sg, norm_sub_sg]
    simp only [sg, ite_true, Bool.false_eq_true, ite_false]
    have hz2 : |z i| ≤ Real.sqrt s := Real.abs_le_sqrt (hzi i)
    have hsq : Real.sqrt s < 1/2 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hA : 0 < s - 2 * 1 * z i + 1 := by
      nlinarith [abs_le.mp hz2, Real.sqrt_nonneg s]
    have hB : 0 < s - 2 * -1 * z i + 1 := by
      nlinarith [abs_le.mp hz2, Real.sqrt_nonneg s]
    rw [← hsdef, inv_add_inv (ne_of_gt hA) (ne_of_gt hB)]
    have hm : (s - 2 * 1 * z i + 1) * (s - 2 * -1 * z i + 1) = (1 + s)^2 - 4 * z i ^ 2 := by ring
    rw [hm]; congr 1; ring
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp_rw [hpair]
  exact core d hd (fun i => z i ^ 2) (fun i => sq_nonneg _) s (norm_sq_eq_sum d z).symm hs0 h1


lemma norm_c (hd : 5 ≤ d) : ‖c d hd‖ = 3 := by simp [c]

lemma a_sub_c (hd : 5 ≤ d) (k : Fin d × Bool) : ‖a d hd k - c d hd‖ = 1 := by
  simp only [a, add_sub_cancel_left, norm_smul, norm_e, mul_one, Real.norm_eq_abs]
  cases k.2 <;> simp [sg]

lemma norm_a_le (hd : 5 ≤ d) (k : Fin d × Bool) : ‖a d hd k‖ ≤ 4 := by
  have := norm_add_le (c d hd) (sg k.2 • e d k.1)
  have h2 : ‖sg k.2 • e d k.1‖ = 1 := by
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]; cases k.2 <;> simp [sg]
  simp only [a]; rw [norm_c] at this; linarith

lemma a_ne_zero (hd : 5 ≤ d) (k : Fin d × Bool) : a d hd k ≠ 0 := by
  intro h
  have := a_sub_c d hd k
  rw [h, zero_sub, norm_neg, norm_c] at this; norm_num at this

lemma rp (t : ℝ) (ht : 0 ≤ t) : t ^ (-(2:ℝ)) = (t^2)⁻¹ := by
  rw [Real.rpow_neg ht, Real.rpow_two]

lemma sum_erase_none {M : Type*} [AddCommGroup M] (f : Option (Fin d × Bool) → M) :
    ∑ j ∈ univ.erase none, f j = ∑ k, f (some k) := by
  have h := Finset.add_sum_erase univ f (mem_univ none)
  rw [Fintype.sum_option] at h
  exact add_left_cancel h

/-- SINR of the station at the origin, written in inverted coordinates -/
lemma sinr_eq (hd : 5 ≤ d) (x : E d) (hx : x ≠ 0) (hxa : ∀ k, inv x ≠ a d hd k) :
    sinr (net d hd) none x = (∑ k, (‖inv x - a d hd k‖^2)⁻¹)⁻¹ := by
  have hix : inv x ≠ 0 := inv_ne_zero' hx
  have hm : 0 < ‖inv x‖^2 := by have := norm_pos_iff.mpr hix; positivity
  have hterm : ∀ k, (‖a d hd k‖^2)⁻¹ * dist (inv (a d hd k)) x ^ (-(2:ℝ))
      = ‖inv x‖^2 * (‖inv x - a d hd k‖^2)⁻¹ := by
    intro k
    have ha := a_ne_zero d hd k
    have hD : 0 < ‖inv x - a d hd k‖^2 := by
      have := norm_pos_iff.mpr (sub_ne_zero.mpr (hxa k)); positivity
    have hA : 0 < ‖a d hd k‖^2 := by have := norm_pos_iff.mpr ha; positivity
    rw [rp _ dist_nonneg, dist_comm, dist_eq_norm, ← inv_inv' x, inv_dist _ _ hix ha, inv_inv']
    field_simp
  unfold sinr
  simp only [net]
  rw [sum_erase_none]
  simp only
  simp_rw [hterm]
  rw [rp _ dist_nonneg, dist_comm, dist_eq_norm, sub_zero, ← Finset.mul_sum, add_zero,
    show ‖x‖ = ‖inv (inv x)‖ by rw [inv_inv'], norm_inv]
  have hS : 0 < ∑ k : Fin d × Bool, (‖inv x - a d hd k‖^2)⁻¹ := by
    apply Finset.sum_pos
    · intro k _
      have := norm_pos_iff.mpr (sub_ne_zero.mpr (hxa k)); positivity
    · exact ⟨(⟨0, by omega⟩, true), mem_univ _⟩
  have hn : ‖inv x‖ ≠ 0 := norm_ne_zero_iff.mpr hix
  field_simp

/-- **Main theorem.** In every dimension `d ≥ 5` there is a network with path-loss exponent
`α = 2` and noise `0` whose SINR function (for the station at the origin) has a strict local
minimum at a point `p`, inside a closed ball of radius `1/1000` that contains no station. -/
theorem strict_local_min (hd : 5 ≤ d) :
    (∀ j, (1/1000 : ℝ) < dist ((net d hd).s j) (inv (c d hd))) ∧
    (∀ x, dist x (inv (c d hd)) ≤ 1/1000 → x ≠ inv (c d hd) →
      sinr (net d hd) none (inv (c d hd)) < sinr (net d hd) none x) := by
  have hc0 : c d hd ≠ 0 := by intro h; have := norm_c d hd; rw [h, norm_zero] at this; norm_num at this
  have hp : ‖inv (c d hd)‖ = 1/3 := by rw [norm_inv, norm_c]; norm_num
  set p := inv (c d hd) with hpdef
  have hp0 : p ≠ 0 := inv_ne_zero' hc0
  constructor
  · intro j
    cases j with
    | none => simp only [net]; rw [dist_eq_norm, zero_sub, norm_neg, hp]; norm_num
    | some k =>
      simp only [net]
      have ha := a_ne_zero d hd k
      have h := inv_dist (a d hd k) (c d hd) ha hc0
      rw [a_sub_c, norm_c] at h
      have h4 := norm_a_le d hd k
      have hA : 0 < ‖a d hd k‖ := norm_pos_iff.mpr ha
      rw [dist_eq_norm]; rw [← hpdef] at h
      have hsq : (1/1000:ℝ)^2 < ‖inv (a d hd k) - p‖^2 := by
        rw [h, lt_div_iff₀ (by positivity)]; nlinarith
      nlinarith [norm_nonneg (inv (a d hd k) - p)]
  · intro x hxr hxp
    have hxn : 1/3 - 1/1000 ≤ ‖x‖ := by
      have := norm_sub_norm_le p x
      rw [dist_eq_norm] at hxr; rw [norm_sub_rev] at hxr; rw [hpdef, hp] at *; linarith
    have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hxn; norm_num at hxn
    have hcp : inv p = c d hd := by rw [hpdef, inv_inv']
    have hdist : ‖inv x - c d hd‖^2 < 1/10 := by
      rw [← hcp, inv_dist _ _ hx0 hp0, hpdef, hp, ← hpdef, ← dist_eq_norm]
      have h1 : dist x p ^ 2 ≤ (1/1000)^2 := by
        have := dist_nonneg (x := x) (y := p); nlinarith
      rw [div_lt_iff₀ (by have := norm_pos_iff.mpr hx0; positivity)]
      nlinarith
    have hne : inv x ≠ c d hd := by
      intro h; apply hxp; rw [← inv_inv' x, h, hpdef]
    have hxa : ∀ k, inv x ≠ a d hd k := by
      intro k h
      have := a_sub_c d hd k
      rw [← h] at this; rw [this] at hdist; norm_num at hdist
    have hpa : ∀ k, inv p ≠ a d hd k := by
      intro k h
      have := a_sub_c d hd k
      rw [← h, hcp, sub_self, norm_zero] at this; norm_num at this
    rw [sinr_eq d hd x hx0 hxa, sinr_eq d hd p hp0 hpa, hcp]
    have hval : ∑ k : Fin d × Bool, (‖c d hd - a d hd k‖^2)⁻¹ = 2 * d := by
      simp_rw [norm_sub_rev (c d hd), a_sub_c]; simp; ring
    rw [hval]
    have hlt := F_lt d hd (inv x) hne hdist
    have hS : 0 < ∑ k : Fin d × Bool, (‖inv x - a d hd k‖^2)⁻¹ := by
      apply Finset.sum_pos
      · intro k _
        have := norm_pos_iff.mpr (sub_ne_zero.mpr (hxa k)); positivity
      · exact ⟨(⟨0, by omega⟩, true), mem_univ _⟩
    exact inv_strictAnti₀ hS hlt



lemma local_max_1d (g g' : ℝ → ℝ) (c : ℝ) (hc : c < 0) (h0 : g' 0 = 0)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t) (h2 : HasDerivAt g' c 0) :
    ∀ᶠ t in 𝓝 0, g t ≤ g 0 := by
  have hsl := hasDerivAt_iff_tendsto_slope.mp h2
  have h1 : ∀ᶠ t in 𝓝[≠] (0:ℝ), slope g' 0 t < 0 := hsl.eventually (gt_mem_nhds hc)
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and hd)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hsign : ∀ u, dist u 0 < δ → u ≠ 0 → g' u * u < 0 := by
    intro u hu hu0
    have := (hball hu).1 hu0
    rw [slope_def_field, h0, sub_zero, sub_zero] at this
    have hu2 : 0 < u * u := mul_self_pos.mpr hu0
    have : g' u / u * (u * u) < 0 := mul_neg_of_neg_of_pos this hu2
    rwa [show g' u / u * (u * u) = g' u * u by field_simp] at this
  have hder : ∀ u, dist u 0 < δ → HasDerivAt g (g' u) u := fun u hu => (hball hu).2
  have ht' := abs_lt.mp (by simpa [Real.dist_eq] using ht)
  have hin : ∀ u, min t 0 ≤ u → u ≤ max t 0 → dist u 0 < δ := by
    intro u h1 h2
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor
    · have := min_le_iff.mp (le_refl (min t 0)); cases this <;> [skip; skip] <;>
        cases le_total t 0 <;> simp_all [min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;> linarith
    · cases le_total t 0 <;> simp_all [min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;> linarith
  rcases lt_trichotomy t 0 with htn | ht0 | htp
  · have hI : ∀ u, t ≤ u → u ≤ 0 → dist u 0 < δ := fun u h1 h2 =>
      hin u (by rw [min_eq_left htn.le]; exact h1) (by rw [max_eq_right htn.le]; exact h2)
    have hcont : ContinuousOn g (Set.Icc t 0) := fun u hu =>
      (hder u (hI u hu.1 hu.2)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope g g' htn hcont
      (fun u hu => hder u (hI u hu.1.le hu.2.le))
    have hs := hsign ξ (hI ξ hξ.1.le hξ.2.le) (ne_of_lt hξ.2)
    rw [hξd] at hs
    have hpos : 0 < 0 - t := by linarith
    have : (g 0 - g t) / (0 - t) > 0 := by
      by_contra hcon; push_neg at hcon
      have : (g 0 - g t) / (0 - t) * ξ ≥ 0 := mul_nonneg_of_nonpos_of_nonpos hcon hξ.2.le
      linarith
    have := (div_pos_iff_of_pos_right hpos).mp this
    linarith
  · rw [ht0]
  · have hI : ∀ u, 0 ≤ u → u ≤ t → dist u 0 < δ := fun u h1 h2 =>
      hin u (by rw [min_eq_right htp.le]; exact h1) (by rw [max_eq_left htp.le]; exact h2)
    have hcont : ContinuousOn g (Set.Icc 0 t) := fun u hu =>
      (hder u (hI u hu.1 hu.2)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope g g' htp hcont
      (fun u hu => hder u (hI u hu.1.le hu.2.le))
    have hs := hsign ξ (hI ξ hξ.1.le hξ.2.le) (ne_of_gt hξ.1)
    rw [hξd] at hs
    have : (g t - g 0) / (t - 0) < 0 := by
      by_contra hcon; push_neg at hcon
      have : (g t - g 0) / (t - 0) * ξ ≥ 0 := mul_nonneg hcon hξ.1.le
      linarith
    have := (div_neg_iff.mp this)
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · linarith

/-- derivative of `t ↦ (a + b t)^p` -/
lemma hd_lin (a b p t : ℝ) (ht : 0 < a + b * t) :
    HasDerivAt (fun t => (a + b * t) ^ p) (p * (a + b * t) ^ (p - 1) * b) t := by
  have hq : HasDerivAt (fun t => a + b * t) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  exact (hq.rpow_const (p := p) (Or.inl ht.ne')).congr_deriv (by ring)

lemma hd2_lin (a b p : ℝ) (ha : 0 < a) :
    HasDerivAt (fun t => p * (a + b * t) ^ (p - 1) * b) (p * ((p - 1) * a ^ (p - 2) * b) * b) 0 := by
  have := ((hd_lin a b (p - 1) 0 (by simpa using ha)).const_mul p).mul_const b
  refine this.congr_deriv ?_
  simp only [mul_zero, add_zero]; rw [show p - 1 - 1 = p - 2 by ring]

lemma ev_pos (b : ℝ) : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1 + b * v :=
  ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt (x := 0)).eventually
    (lt_mem_nhds (show (0:ℝ) < 1 + b * 0 by norm_num))

/-- `(1-v)^(-β) + (1+v)^(-β) ≤ 2 + K v²` near `0` when `K > β(β+1)` -/
lemma pair_bound (β K : ℝ) (hK : β * (β + 1) < K) :
    ∀ᶠ v in 𝓝 (0:ℝ), (1 + (-1) * v) ^ (-β) + (1 + 1 * v) ^ (-β) ≤ 2 + K * v^2 := by
  set g : ℝ → ℝ := fun v => (1 + (-1) * v) ^ (-β) + (1 + 1 * v) ^ (-β) - K * v^2 with hg
  set g' : ℝ → ℝ := fun v => -β * (1 + (-1) * v) ^ (-β - 1) * (-1) + -β * (1 + 1 * v) ^ (-β - 1) * 1
    - K * (2 * v) with hg'
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t := by
    filter_upwards [ev_pos (-1), ev_pos 1] with t h1 h2
    have := ((hd_lin 1 (-1) (-β) t h1).add (hd_lin 1 1 (-β) t h2)).sub
      ((hasDerivAt_pow 2 t).const_mul K)
    exact this.congr_deriv (by simp only [hg']; push_cast; ring)
  have h2 : HasDerivAt g' (-β * ((-β - 1) * 1 ^ (-β - 2) * (-1)) * (-1)
      + -β * ((-β - 1) * 1 ^ (-β - 2) * 1) * 1 - K * 2) 0 := by
    have := ((hd2_lin 1 (-1) (-β) one_pos).add (hd2_lin 1 1 (-β) one_pos)).sub
      (((hasDerivAt_id (0:ℝ)).const_mul 2).const_mul K)
    exact this.congr_deriv (by simp)
  have h0 : g' 0 = 0 := by simp [hg']
  have := local_max_1d g g' _ (by simp; nlinarith) h0 hd h2
  filter_upwards [this] with v hv
  simp only [hg] at hv; norm_num at hv ⊢; linarith

/-- `(1+s)^(-β) ≤ 1 - β s + β(β+1) s²` near `0` -/
lemma one_add_bound (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ s in 𝓝 (0:ℝ), (1 + 1 * s) ^ (-β) ≤ 1 - β * s + β * (β + 1) * s^2 := by
  set L := β * (β + 1) with hL
  set g : ℝ → ℝ := fun s => (1 + 1 * s) ^ (-β) + β * s - L * s^2 with hg
  set g' : ℝ → ℝ := fun s => -β * (1 + 1 * s) ^ (-β - 1) * 1 + β - L * (2 * s) with hg'
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t := by
    filter_upwards [ev_pos 1] with t ht
    have := ((hd_lin 1 1 (-β) t ht).add ((hasDerivAt_id t).const_mul β)).sub
      ((hasDerivAt_pow 2 t).const_mul L)
    exact this.congr_deriv (by simp only [hg']; push_cast; ring)
  have h2 : HasDerivAt g' (-β * ((-β - 1) * 1 ^ (-β - 2) * 1) * 1 - L * 2) 0 := by
    have := ((hd2_lin 1 1 (-β) one_pos).add_const β).sub
      (((hasDerivAt_id (0:ℝ)).const_mul 2).const_mul L)
    exact this.congr_deriv (by simp)
  have h0 : g' 0 = 0 := by simp [hg']
  have := local_max_1d g g' _ (by simp [hL]; nlinarith) h0 hd h2
  filter_upwards [this] with v hv
  simp only [hg] at hv; norm_num at hv ⊢; linarith



lemma final_ineq (d β L η K M s : ℝ) (hη : η = d * β / 2 - L) (hK : K = L + η / 2)
    (hM : M = 2 * d * L + 4 * K * L + 1) (hβ0 : 0 < β) (hL0 : 0 < L) (hK0 : 0 < K)
    (hs0 : 0 < s) (hs1 : s < 1) (hsM : s * M < 2 * η) :
    (1 - β * s + L * s^2) * (2 * d + 4 * K * s) < 2 * d := by
  have key : (1 - β * s + L * s^2) * (2 * d + 4 * K * s) - 2 * d
      = s * (-(2 * η) + s * (2 * d * L - 4 * K * β) + 4 * K * L * s^2) := by
    rw [hK, hη]; ring
  have hsMe : s * M = s * (2 * d * L) + s * (4 * K * L) + s := by rw [hM]; ring
  have a1 : 0 ≤ s * (4 * K * β) := by positivity
  have a2 : 4 * K * L * s^2 ≤ 4 * K * L * s := by
    have : s^2 ≤ s := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hbr : -(2 * η) + s * (2 * d * L - 4 * K * β) + 4 * K * L * s^2 < 0 := by
    nlinarith
  have := mul_neg_of_pos_of_neg hs0 hbr
  linarith [key]

/-- general exponent: the cross-polytope sum is below `2d` near its centre when `α < d - 2` -/
lemma F_lt_general (α : ℝ) (hα0 : 0 < α) (hαd : α < d - 2) :
    ∃ ρ > 0, ∀ z : E d, z ≠ 0 → ‖z‖^2 < ρ →
      ∑ k : Fin d × Bool, (‖z - sg k.2 • e d k.1‖^2) ^ (-(α/2)) < 2 * d := by
  set β := α/2 with hβ
  have hβ0 : 0 < β := by positivity
  set L := β * (β + 1) with hL
  set η := d * β / 2 - L with hη
  have hη0 : 0 < η := by simp only [hη, hL, hβ]; nlinarith
  set K := L + η / 2 with hK
  obtain ⟨δ1, hδ1, h1⟩ := Metric.eventually_nhds_iff.mp (pair_bound β K (by linarith))
  obtain ⟨δ2, hδ2, h2⟩ := Metric.eventually_nhds_iff.mp (one_add_bound β hβ0)
  have hd0 : (0:ℝ) < d := by linarith
  have hL0 : 0 < L := by positivity
  have hK0 : 0 < K := by positivity
  set M := 2 * d * L + 4 * K * L + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨min (min (1/16) (δ1^2/4)) (min δ2 (2 * η / M)), by positivity, ?_⟩
  intro z hz hzs
  set s := ‖z‖^2 with hsdef
  have hs0 : 0 < s := by have := norm_pos_iff.mpr hz; positivity
  have hs1 : s < 1/16 := lt_of_lt_of_le hzs (le_trans (min_le_left _ _) (min_le_left _ _))
  have hsδ1 : s < δ1^2/4 := lt_of_lt_of_le hzs (le_trans (min_le_left _ _) (min_le_right _ _))
  have hsδ2 : s < δ2 := lt_of_lt_of_le hzs (le_trans (min_le_right _ _) (min_le_left _ _))
  have hsM : s < 2 * η / M := lt_of_lt_of_le hzs (le_trans (min_le_right _ _) (min_le_right _ _))
  have hzi : ∀ i, z i ^ 2 ≤ s := by
    intro i; rw [hsdef, norm_sq_eq_sum]
    exact Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  have hu : 0 < 1 + s := by linarith
  -- each pair
  have hpair : ∀ i, (‖z - sg true • e d i‖^2) ^ (-β) + (‖z - sg false • e d i‖^2) ^ (-β)
      ≤ (1 + s) ^ (-β) * (2 + K * (4 * z i ^ 2)) := by
    intro i
    set v := 2 * z i / (1 + s) with hv
    have hzi1 : z i ^ 2 < 1/16 := by linarith [hzi i]
    have hv2 : v^2 ≤ 4 * z i ^ 2 := by
      have h1s : 1 ≤ (1 + s)^2 := by nlinarith
      rw [hv, div_pow, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h1s (sq_nonneg (2 * z i))]
    have hvabs : |v| < 1/2 := by
      exact abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num)
    have hvδ : dist v 0 < δ1 := by
      rw [Real.dist_eq, sub_zero]
      exact abs_lt_of_sq_lt_sq (by nlinarith [hzi i]) hδ1.le
    have e1 : ‖z - sg true • e d i‖^2 = (1 + s) * (1 + (-1) * v) := by
      rw [show (true : Bool) = (i, true).2 from rfl, show i = (i, true).1 from rfl, norm_sub_sg]
      simp only [sg, ite_true, hv]; field_simp; ring
    have e2 : ‖z - sg false • e d i‖^2 = (1 + s) * (1 + 1 * v) := by
      rw [show (false : Bool) = (i, false).2 from rfl, show i = (i, false).1 from rfl, norm_sub_sg]
      simp only [sg, Bool.false_eq_true, ite_false, hv]; field_simp; ring
    have hA : 0 < 1 + (-1) * v := by linarith [(abs_lt.mp hvabs).2]
    have hB : 0 < 1 + 1 * v := by linarith [(abs_lt.mp hvabs).1]
    rw [e1, e2, Real.mul_rpow hu.le hA.le, Real.mul_rpow hu.le hB.le, ← mul_add, one_mul]
    have := h1 hvδ
    simp only [one_mul] at this ⊢
    have hp : 0 < (1 + s) ^ (-β) := Real.rpow_pos_of_pos hu _
    apply mul_le_mul_of_nonneg_left _ hp.le
    nlinarith
  have hsum : ∑ k : Fin d × Bool, (‖z - sg k.2 • e d k.1‖^2) ^ (-(α/2))
      ≤ (1 + s) ^ (-β) * (2 * d + 4 * K * s) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    calc _ ≤ ∑ i : Fin d, (1 + s) ^ (-β) * (2 + K * (4 * z i ^ 2)) :=
          Finset.sum_le_sum (fun i _ => hpair i)
      _ = (1 + s) ^ (-β) * (2 * d + 4 * K * s) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← norm_sq_eq_sum d z, ← hsdef]
          congr 1; simp; ring
  have hb := h2 (show dist s 0 < δ2 by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsδ2)
  have hpos2 : 0 < 2 * d + 4 * K * s := by positivity
  simp only [one_mul] at hb
  have hprod : (1 + s) ^ (-β) * (2 * d + 4 * K * s)
      ≤ (1 - β * s + L * s^2) * (2 * d + 4 * K * s) := mul_le_mul_of_nonneg_right hb hpos2.le
  have hfin : (1 - β * s + L * s^2) * (2 * d + 4 * K * s) < 2 * d :=
    final_ineq d β L η K M s hη hK hM hβ0 hL0 hK0 hs0 (by linarith)
      (by rwa [lt_div_iff₀ hM0] at hsM)
  linarith

end Ex

/-- The weak minimum principle of Kantor-Lotker-Parter-Peleg for station `i`: on every
bounded open connected domain whose closure contains no station, every value of the SINR
function inside is at least some value on the boundary. -/
def WeakMinPrinciple {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Network d ι) (i : ι) : Prop :=
  ∀ D : Set (E d), IsOpen D → IsConnected D → Bornology.IsBounded D →
    (∀ j, A.s j ∉ closure D) → ∀ x ∈ D, ∃ y ∈ frontier D, sinr A i y ≤ sinr A i x

/-- The strong minimum principle: strict inequality. It implies the weak one. -/
def StrongMinPrinciple {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Network d ι) (i : ι) : Prop :=
  ∀ D : Set (E d), IsOpen D → IsConnected D → Bornology.IsBounded D →
    (∀ j, A.s j ∉ closure D) → ∀ x ∈ D, ∃ y ∈ frontier D, sinr A i y < sinr A i x

/-- **Theorem 3.1 of Kantor-Lotker-Parter-Peleg fails in every dimension `d ≥ 5`:** the network
`net d hd` has `α = 2` and noise `0`, and its SINR function for the station at the origin
satisfies neither the weak nor the strong minimum principle. -/
theorem not_weak (hd : 5 ≤ d) : ¬ WeakMinPrinciple (net d hd) none := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  intro H
  obtain ⟨hst, hmin⟩ := strict_local_min d hd
  set p := inv (c d hd)
  have hr : (0:ℝ) < 1/1000 := by norm_num
  obtain ⟨y, hy, hle⟩ := H (Metric.ball p (1/1000)) Metric.isOpen_ball
    ((convex_ball p _).isConnected (Metric.nonempty_ball.mpr hr)) Metric.isBounded_ball
    (by
      intro j hj
      rw [closure_ball p hr.ne'] at hj
      have := hst j; rw [Metric.mem_closedBall] at hj; linarith)
    p (Metric.mem_ball_self hr)
  rw [frontier_ball p hr.ne', Metric.mem_sphere] at hy
  have hyp : y ≠ p := by intro h; rw [h, dist_self] at hy; norm_num at hy
  have := hmin y hy.le hyp
  linarith

theorem not_strong (hd : 5 ≤ d) : ¬ StrongMinPrinciple (net d hd) none := by
  intro H; apply not_weak hd
  intro D h1 h2 h3 h4 x hx
  obtain ⟨y, hy, hlt⟩ := H D h1 h2 h3 h4 x hx
  exact ⟨y, hy, hlt.le⟩

theorem net_alpha (hd : 5 ≤ d) : (net d hd).α = 2 ∧ (net d hd).N = 0 ∧ ∀ j, 0 < (net d hd).ψ j := by
  refine ⟨rfl, rfl, ?_⟩
  intro j; cases j with
  | none => simp [net]
  | some k => simp only [net]; have := norm_pos_iff.mpr (a_ne_zero d hd k); positivity




/-- second-derivative test: a function with positive second derivative at `0` has no
local maximum there -/
lemma no_max_1d (g g' : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t) (h2 : HasDerivAt g' c 0)
    (hm : IsLocalMax g 0) : False := by
  have h0 : g' 0 = 0 := hm.hasDerivAt_eq_zero (hd.self_of_nhds)
  have hsl := (hasDerivAt_iff_tendsto_slope.mp h2)
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g' t := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0:ℝ), 0 < slope g' 0 t := hsl.eventually (lt_mem_nhds hc)
    have h1' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < slope g' 0 t :=
      h1.filter_mono (nhdsWithin_mono _ (fun t ht => ne_of_gt ht))
    filter_upwards [h1', self_mem_nhdsWithin] with t ht htp
    rw [slope_def_field, h0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right htp).mp ht
  have hd' : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt g (g' t) t := nhdsWithin_le_nhds hd
  have hm' : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≤ g 0 := nhdsWithin_le_nhds hm
  obtain ⟨u, hu0, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hpos.and (hd'.and hm'))
  set t0 := u / 2
  have hu0' : (0:ℝ) < u := hu0
  have ht0 : t0 ∈ Set.Ioo 0 u := ⟨by simp only [t0]; linarith, by simp only [t0]; linarith⟩
  have hall : ∀ t ∈ Set.Ioc 0 t0, 0 < g' t ∧ HasDerivAt g (g' t) t :=
    fun t ht => let h := hu ⟨ht.1, lt_of_le_of_lt ht.2 ht0.2⟩; ⟨h.1, h.2.1⟩
  have hcont : ContinuousOn g (Set.Icc 0 t0) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact hd.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hall t ⟨h, ht.2⟩).2.continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope g g' ht0.1 hcont
    (fun t ht => (hall t ⟨ht.1, ht.2.le⟩).2)
  have h1 := (hall ξ ⟨hξ.1, hξ.2.le⟩).1
  have h2 := (hu ht0).2.2
  rw [hξd, sub_zero] at h1
  have : g t0 - g 0 ≤ 0 := by linarith
  have := div_nonpos_of_nonpos_of_nonneg this ht0.1.le
  linarith

/-- derivative of `t ↦ (A + B t + t²)^p` -/
lemma hd_quad (A B p t : ℝ) (ht : 0 < A + B * t + t^2) :
    HasDerivAt (fun t => (A + B * t + t^2) ^ p) (p * (A + B * t + t^2) ^ (p - 1) * (B + 2 * t)) t := by
  have hq : HasDerivAt (fun t => A + B * t + t^2) (B + 2 * t) t := by
    have := (((hasDerivAt_id t).const_mul B).const_add A).add (hasDerivAt_pow 2 t)
    convert this using 1
    · funext x; simp
    · norm_num
  have := hq.rpow_const (p := p) (Or.inl ht.ne')
  convert this using 1; ring

lemma hd2_quad (A B p : ℝ) (hA : 0 < A) :
    HasDerivAt (fun t => p * (A + B * t + t^2) ^ (p - 1) * (B + 2 * t))
      (p * ((p - 1) * A ^ (p - 2) * B * B + A ^ (p - 1) * 2)) 0 := by
  have hq : HasDerivAt (fun t => A + B * t + t^2) (B + 2 * 0) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul B).const_add A).add (hasDerivAt_pow 2 (0:ℝ))
    convert this using 1
    · funext x; simp
    · norm_num
  have h1 := hq.rpow_const (p := p - 1) (Or.inl (by simpa using hA.ne'))
  have hl : HasDerivAt (fun t : ℝ => B + 2 * t) 2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul 2).const_add B
  have := (h1.mul hl).const_mul p
  convert this using 1
  · ext t; simp only [Pi.mul_apply]; ring
  · simp only [mul_zero, add_zero, zero_pow two_ne_zero]
    rw [show p - 1 - 1 = p - 2 by ring]; ring



lemma line_quad {d : ℕ} (w : E d) (k : Fin d) (t : ℝ) :
    ‖w + t • e d k‖^2 = ‖w‖^2 + (2 * w k) * t + t^2 := by
  rw [@norm_add_sq_real, norm_smul, real_inner_smul_right]
  simp [e, EuclideanSpace.inner_single_right]; ring

lemma sum_sq_coord {d : ℕ} (w : E d) : ∑ k, (2 * w k) ^ 2 = 4 * ‖w‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]; simp [mul_pow, sq_abs]; norm_num

/-- **No interior maximum.** A positive combination of `‖y - P o‖^(2p)` with
`p < 0` and `2p - 2 + d < 0` (that is, `‖y-P‖^(-α)` with `α > d - 2`) has no local maximum
away from its poles. -/
theorem no_local_max {d : ℕ} {T : Type*} [Fintype T] (P : T → E d) (κ : T → ℝ)
    (hκ : ∀ o, 0 ≤ κ o) (hκ' : ∃ o, 0 < κ o) (y0 : E d) (hy : ∀ o, y0 ≠ P o) (p : ℝ)
    (hp : p < 0) (hpd : 2 * p - 2 + d < 0) :
    ¬ IsLocalMax (fun y => ∑ o, κ o * (‖y - P o‖^2) ^ p) y0 := by
  intro hmax
  set A : T → ℝ := fun o => ‖y0 - P o‖^2 with hAdef
  have hA : ∀ o, 0 < A o := fun o => by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr (hy o)); simp only [hAdef]; positivity
  set B : T → Fin d → ℝ := fun o k => 2 * (y0 - P o) k with hBdef
  -- second derivatives along the axes
  set c : Fin d → ℝ := fun k => ∑ o, κ o * (p * ((p - 1) * A o ^ (p - 2) * B o k * B o k
      + A o ^ (p - 1) * 2)) with hcdef
  have hsum : ∑ k, c k = ∑ o, κ o * (A o ^ (p - 1) * (2 * p * (2 * p - 2 + d))) := by
    simp only [hcdef]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro o _
    rw [← Finset.mul_sum]
    congr 1
    have hBs : ∑ k, B o k * B o k = 4 * A o := by
      simp only [hBdef, hAdef, ← sq]; exact sum_sq_coord _
    have hpow : A o ^ (p - 2) * A o = A o ^ (p - 1) := by
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one (hA o).ne']
    calc ∑ k, p * ((p - 1) * A o ^ (p - 2) * B o k * B o k + A o ^ (p - 1) * 2)
        = p * (p - 1) * A o ^ (p - 2) * (∑ k, B o k * B o k) + ∑ k : Fin d, p * A o ^ (p - 1) * 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _; ring
      _ = A o ^ (p - 1) * (2 * p * (2 * p - 2 + d)) := by
          rw [hBs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [show p * (p - 1) * A o ^ (p - 2) * (4 * A o) = 4 * p * (p - 1) * (A o ^ (p - 2) * A o) by ring,
            hpow]; ring
  have hpos : 0 < ∑ k, c k := by
    rw [hsum]
    obtain ⟨o0, ho0⟩ := hκ'
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun o => κ o * (A o ^ (p - 1) * (2 * p * (2 * p - 2 + d))))
      (fun o _ => ?_) (mem_univ o0))
    · have := Real.rpow_pos_of_pos (hA o0) (p - 1)
      have : 0 < 2 * p * (2 * p - 2 + d) := by nlinarith
      positivity
    · have := Real.rpow_pos_of_pos (hA o) (p - 1)
      have : 0 < 2 * p * (2 * p - 2 + d) := by nlinarith
      have := hκ o
      positivity
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ => (0:ℝ)) (g := c)
    (by simpa using hpos)
  -- restrict to the line through y0 in direction e k
  set g : ℝ → ℝ := fun t => ∑ o, κ o * (A o + B o k * t + t^2) ^ p with hg
  set g' : ℝ → ℝ := fun t => ∑ o, κ o * (p * (A o + B o k * t + t^2) ^ (p - 1) * (B o k + 2 * t))
  have hgeq : g = (fun y => ∑ o, κ o * (‖y - P o‖^2) ^ p) ∘ (fun t : ℝ => y0 + t • e d k) := by
    funext t
    simp only [Function.comp, hg, hAdef, hBdef]
    apply Finset.sum_congr rfl; intro o _
    rw [show y0 + t • e d k - P o = (y0 - P o) + t • e d k by abel, line_quad]
  have hgmax : IsLocalMax g 0 := by
    rw [hgeq]
    apply IsLocalMax.comp_continuous
    · simpa using hmax
    · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ o, 0 < A o + B o k * t + t^2 := by
    rw [Filter.eventually_all]
    intro o
    have hc : Continuous (fun t : ℝ => A o + B o k * t + t^2) := by continuity
    have := hc.continuousAt (x := 0) |>.eventually (lt_mem_nhds (by simpa using hA o))
    exact this
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (g' t) t := by
    filter_upwards [hev] with t ht
    apply HasDerivAt.fun_sum
    intro o _
    exact (hd_quad (A o) (B o k) p t (ht o)).const_mul (κ o)
  have h2 : HasDerivAt g' (c k) 0 := by
    apply HasDerivAt.fun_sum
    intro o _
    exact (hd2_quad (A o) (B o k) p (hA o)).const_mul (κ o)
  exact no_max_1d g g' (c k) hk hd h2 hgmax


lemma hq_quad (A B t : ℝ) : HasDerivAt (fun t => A + B * t + t^2) (B + 2 * t) t := by
  have := (((hasDerivAt_id t).const_mul B).const_add A).add (hasDerivAt_pow 2 t)
  convert this using 1
  · funext x; simp
  · norm_num

theorem no_local_max_eps {d : ℕ} {T : Type*} [Fintype T] (P : T → E d) (κ : T → ℝ)
    (hκ : ∀ o, 0 ≤ κ o) (ε : ℝ) (hε : 0 < ε) (hd0 : 0 < d) (y0 : E d) (hy : ∀ o, y0 ≠ P o) (p : ℝ)
    (hp : p < 0) (hpd : 2 * p - 2 + d ≤ 0) :
    ¬ IsLocalMax (fun y => ∑ o, κ o * (‖y - P o‖^2) ^ p + ε * ‖y‖^2) y0 := by
  intro hmax
  set A : T → ℝ := fun o => ‖y0 - P o‖^2 with hAdef
  have hA : ∀ o, 0 < A o := fun o => by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr (hy o)); simp only [hAdef]; positivity
  set B : T → Fin d → ℝ := fun o k => 2 * (y0 - P o) k with hBdef
  -- second derivatives along the axes
  set c : Fin d → ℝ := fun k => ∑ o, κ o * (p * ((p - 1) * A o ^ (p - 2) * B o k * B o k
      + A o ^ (p - 1) * 2)) + ε * 2 with hcdef
  have hsum : ∑ k, c k = ∑ o, κ o * (A o ^ (p - 1) * (2 * p * (2 * p - 2 + d))) + d * (ε * 2) := by
    simp only [hcdef]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro o _
    rw [← Finset.mul_sum]
    congr 1
    have hBs : ∑ k, B o k * B o k = 4 * A o := by
      simp only [hBdef, hAdef, ← sq]; exact sum_sq_coord _
    have hpow : A o ^ (p - 2) * A o = A o ^ (p - 1) := by
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one (hA o).ne']
    calc ∑ k, p * ((p - 1) * A o ^ (p - 2) * B o k * B o k + A o ^ (p - 1) * 2)
        = p * (p - 1) * A o ^ (p - 2) * (∑ k, B o k * B o k) + ∑ k : Fin d, p * A o ^ (p - 1) * 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _; ring
      _ = A o ^ (p - 1) * (2 * p * (2 * p - 2 + d)) := by
          rw [hBs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [show p * (p - 1) * A o ^ (p - 2) * (4 * A o) = 4 * p * (p - 1) * (A o ^ (p - 2) * A o) by ring,
            hpow]; ring
  have hpos : 0 < ∑ k, c k := by
    rw [hsum]
    have h1 : 0 ≤ ∑ o, κ o * (A o ^ (p - 1) * (2 * p * (2 * p - 2 + d))) := by
      apply Finset.sum_nonneg; intro o _
      have := Real.rpow_pos_of_pos (hA o) (p - 1)
      have : 0 ≤ 2 * p * (2 * p - 2 + d) := by nlinarith
      have := hκ o
      positivity
    have h2 : 0 < (d:ℝ) * (ε * 2) := by have : (0:ℝ) < d := by exact_mod_cast hd0
                                        positivity
    linarith
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ => (0:ℝ)) (g := c)
    (by simpa using hpos)
  -- restrict to the line through y0 in direction e k
  set g : ℝ → ℝ := fun t => ∑ o, κ o * (A o + B o k * t + t^2) ^ p
    + ε * (‖y0‖^2 + (2 * y0 k) * t + t^2) with hg
  set g' : ℝ → ℝ := fun t => ∑ o, κ o * (p * (A o + B o k * t + t^2) ^ (p - 1) * (B o k + 2 * t))
    + ε * ((2 * y0 k) + 2 * t)
  have hgeq : g = (fun y => ∑ o, κ o * (‖y - P o‖^2) ^ p + ε * ‖y‖^2) ∘ (fun t : ℝ => y0 + t • e d k) := by
    funext t
    simp only [Function.comp, hg, hAdef, hBdef]
    rw [line_quad]
    congr 1
    apply Finset.sum_congr rfl; intro o _
    rw [show y0 + t • e d k - P o = (y0 - P o) + t • e d k by abel, line_quad]
  have hgmax : IsLocalMax g 0 := by
    rw [hgeq]
    apply IsLocalMax.comp_continuous
    · simpa using hmax
    · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ o, 0 < A o + B o k * t + t^2 := by
    rw [Filter.eventually_all]
    intro o
    have hc : Continuous (fun t : ℝ => A o + B o k * t + t^2) := by continuity
    have := hc.continuousAt (x := 0) |>.eventually (lt_mem_nhds (by simpa using hA o))
    exact this
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (g' t) t := by
    filter_upwards [hev] with t ht
    refine HasDerivAt.add (HasDerivAt.fun_sum (fun o _ => (hd_quad (A o) (B o k) p t (ht o)).const_mul (κ o))) ?_
    exact (hq_quad _ _ t).const_mul ε
  have h2 : HasDerivAt g' (c k) 0 := by
    refine HasDerivAt.add (HasDerivAt.fun_sum (fun o _ => (hd2_quad (A o) (B o k) p (hA o)).const_mul (κ o))) ?_
    have := (((hasDerivAt_id (0:ℝ)).const_mul 2).const_add (2 * y0 k)).const_mul ε
    exact this.congr_deriv (by simp)
  exact no_max_1d g g' (c k) hk hd h2 hgmax



/-! ## The positive direction: `α > d - 2` -/

lemma rpow_neg_sq (t α : ℝ) (ht : 0 ≤ t) : t ^ (-α) = (t^2) ^ (-(α/2)) := by
  rw [show t^2 = t^((2:ℕ):ℝ) by rw [Real.rpow_natCast], ← Real.rpow_mul ht]; congr 1; push_cast; ring

/-- `1/SINR` -/
noncomputable def invSinr {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Network d ι) (i : ι)
    (x : E d) : ℝ :=
  (∑ j ∈ univ.erase i, A.ψ j * dist (A.s j) x ^ (-A.α) + A.N) / (A.ψ i * dist (A.s i) x ^ (-A.α))

section Pos
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Network d ι) (i : ι)

/-- poles and weights of `1/SINR` after inversion about station `i` -/
noncomputable def pole : Option ι → E d
  | none => 0
  | some j => inv (A.s j - A.s i)

noncomputable def wt : Option ι → ℝ
  | none => A.N / A.ψ i
  | some j => if j = i then 0 else A.ψ j / A.ψ i * (‖inv (A.s j - A.s i)‖^2) ^ (A.α/2)

noncomputable def G (y : E d) : ℝ := ∑ o, wt A i o * (‖y - pole A i o‖^2) ^ (-(A.α/2))

lemma invSinr_eq (hψ : 0 < A.ψ i) (hs : ∀ j, j ≠ i → A.s j ≠ A.s i) (y : E d) (hy : y ≠ 0) :
    invSinr A i (A.s i + inv y) = G A i y := by
  have hy2 : 0 < ‖y‖^2 := by have := norm_pos_iff.mpr hy; positivity
  have hp1 : 0 < (‖y‖^2) ^ (-(A.α/2)) := Real.rpow_pos_of_pos hy2 _
  have hden : dist (A.s i) (A.s i + inv y) ^ (-A.α) = ((‖y‖^2) ^ (-(A.α/2)))⁻¹ := by
    rw [rpow_neg_sq _ _ dist_nonneg, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_inv,
      inv_pow, Real.inv_rpow hy2.le]
  have hterm : ∀ j ∈ univ.erase i, A.ψ j * dist (A.s j) (A.s i + inv y) ^ (-A.α)
      = (A.ψ i * ((‖y‖^2) ^ (-(A.α/2)))⁻¹) * (wt A i (some j) * (‖y - pole A i (some j)‖^2) ^ (-(A.α/2))) := by
    intro j hj
    have hji : j ≠ i := ne_of_mem_erase hj
    simp only [wt, pole, hji, ite_false]
    set a := inv (A.s j - A.s i) with hadef
    have hsa : A.s j - A.s i = inv a := by rw [hadef, inv_inv']
    have ha : a ≠ 0 := by
      intro ha; apply hs j hji; rw [← sub_eq_zero, hsa, ha]; simp [inv]
    have ha2 : 0 < ‖a‖^2 := by have := norm_pos_iff.mpr ha; positivity
    have hp2 : 0 < (‖a‖^2) ^ (-(A.α/2)) := Real.rpow_pos_of_pos ha2 _
    rw [rpow_neg_sq _ _ dist_nonneg, dist_eq_norm,
      show A.s j - (A.s i + inv y) = -(inv y - inv a) by rw [← hsa]; abel, norm_neg,
      inv_dist y a hy ha, Real.div_rpow (sq_nonneg _) (by positivity),
      Real.mul_rpow hy2.le ha2.le]
    simp only [Real.rpow_neg, norm_nonneg, pow_nonneg]
    field_simp
  have hnone : A.N = (A.ψ i * ((‖y‖^2) ^ (-(A.α/2)))⁻¹) * (wt A i none * (‖y - pole A i none‖^2) ^ (-(A.α/2))) := by
    simp only [wt, pole, sub_zero]
    simp only [Real.rpow_neg, sq_nonneg]
    field_simp
  unfold invSinr G
  rw [Finset.sum_congr rfl hterm, hnone, ← Finset.mul_sum, ← mul_add, hden, Fintype.sum_option]
  have hsome : ∑ j, wt A i (some j) * (‖y - pole A i (some j)‖^2) ^ (-(A.α/2))
      = ∑ j ∈ univ.erase i, wt A i (some j) * (‖y - pole A i (some j)‖^2) ^ (-(A.α/2)) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    simp [wt]
  rw [hsome]
  field_simp
  ring


variable {A i}

lemma inv_injective' {x y : E d} (h : inv x = inv y) : x = y := by
  rw [← inv_inv' x, h, inv_inv']

lemma continuousAt_shift_inv (o y : E d) (hy : y ≠ 0) :
    ContinuousAt (fun y : E d => o + inv y) y := by
  apply continuousAt_const.add
  unfold inv
  refine ContinuousAt.smul (f := fun x : E d => (‖x‖^2)⁻¹) (g := id) ?_ continuousAt_id
  apply ContinuousAt.inv₀ ((continuous_norm.pow 2).continuousAt)
  simpa using norm_ne_zero_iff.mpr hy

/-- `1/SINR` has no local maximum away from the stations when `α > d - 2`. -/
lemma invSinr_no_local_max (hψ : ∀ j, 0 < A.ψ j) (hN : 0 ≤ A.N)
    (hn : 0 < A.N ∨ ∃ j, j ≠ i) (hs : ∀ j, j ≠ i → A.s j ≠ A.s i)
    (hα : (d:ℝ) - 2 < A.α) (hα0 : 0 < A.α) (z : E d) (hz : ∀ j, z ≠ A.s j) :
    ¬ IsLocalMax (invSinr A i) z := by
  intro hmax
  set y0 := inv (z - A.s i) with hy0
  have hzo : z - A.s i ≠ 0 := sub_ne_zero.mpr (hz i)
  have hy00 : y0 ≠ 0 := inv_ne_zero' hzo
  have hback : A.s i + inv y0 = z := by rw [hy0, inv_inv']; abel
  -- transfer the local maximum to `G`
  have h1 : IsLocalMax (invSinr A i ∘ fun y => A.s i + inv y) y0 := by
    apply IsLocalMax.comp_continuous
    · rw [hback]; exact hmax
    · exact continuousAt_shift_inv _ _ hy00
  have h2 : IsLocalMax (G A i) y0 := by
    apply h1.congr
    have : ∀ᶠ y in 𝓝 y0, y ≠ 0 := isOpen_ne.mem_nhds hy00
    filter_upwards [this] with y hy
    exact invSinr_eq A i (hψ i) hs y hy
  refine no_local_max (pole A i) (wt A i) ?_ ?_ y0 ?_ (-(A.α/2)) (by linarith) (by linarith) h2
  · intro o; cases o with
    | none => exact div_nonneg hN (hψ i).le
    | some j =>
      simp only [wt]; split_ifs
      · exact le_rfl
      · have := hψ j; have := hψ i
        have := Real.rpow_nonneg (sq_nonneg ‖inv (A.s j - A.s i)‖) (A.α/2)
        positivity
  · rcases hn with hN' | ⟨j, hj⟩
    · exact ⟨none, div_pos hN' (hψ i)⟩
    · refine ⟨some j, ?_⟩
      simp only [wt, hj, ite_false]
      have hne : inv (A.s j - A.s i) ≠ 0 := inv_ne_zero' (sub_ne_zero.mpr (hs j hj))
      have := hψ j; have := hψ i
      have := Real.rpow_pos_of_pos (by have := norm_pos_iff.mpr hne; positivity :
        (0:ℝ) < ‖inv (A.s j - A.s i)‖^2) (A.α/2)
      positivity
  · intro o; cases o with
    | none => exact hy00
    | some j =>
      simp only [pole]
      intro h
      exact hz j (by have := inv_injective' h; rw [sub_left_inj] at this; exact this)

lemma continuousAt_invSinr (hψ : ∀ j, 0 < A.ψ j) (x : E d) (hx : ∀ j, x ≠ A.s j) : ContinuousAt (invSinr A i) x := by
  unfold invSinr
  have hc : ∀ j, ContinuousAt (fun x => dist (A.s j) x ^ (-A.α)) x := fun j =>
    (continuous_const.dist continuous_id).continuousAt.rpow_const
      (Or.inl (dist_ne_zero.mpr (hx j).symm))
  apply ContinuousAt.div
  · exact (tendsto_finsetSum _ (fun j _ => continuousAt_const.mul (hc j))).add continuousAt_const
  · exact continuousAt_const.mul (hc i)
  · have := hψ i
    have := Real.rpow_pos_of_pos (dist_pos.mpr (hx i).symm) (-A.α)
    exact mul_ne_zero (hψ i).ne' this.ne'


lemma sinr_eq_inv (x : E d) : sinr A i x = (invSinr A i x)⁻¹ := by
  unfold sinr invSinr; rw [inv_div]

lemma invSinr_pos (hψ : ∀ j, 0 < A.ψ j) (hN : 0 ≤ A.N) (hn : 0 < A.N ∨ ∃ j, j ≠ i)
    (x : E d) (hx : ∀ j, x ≠ A.s j) : 0 < invSinr A i x := by
  unfold invSinr
  have hr : ∀ j, 0 < dist (A.s j) x ^ (-A.α) := fun j =>
    Real.rpow_pos_of_pos (dist_pos.mpr (hx j).symm) _
  have hden : 0 < A.ψ i * dist (A.s i) x ^ (-A.α) := mul_pos (hψ i) (hr i)
  apply div_pos _ hden
  have hnn : 0 ≤ ∑ j ∈ univ.erase i, A.ψ j * dist (A.s j) x ^ (-A.α) :=
    Finset.sum_nonneg (fun j _ => (mul_pos (hψ j) (hr j)).le)
  rcases hn with hN' | ⟨j, hj⟩
  · linarith
  · have : 0 < ∑ j ∈ univ.erase i, A.ψ j * dist (A.s j) x ^ (-A.α) :=
      Finset.sum_pos' (fun j _ => (mul_pos (hψ j) (hr j)).le)
        ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, mul_pos (hψ j) (hr j)⟩
    linarith

/-- **The strong minimum principle holds whenever `α > d - 2`.** For every network with
positive powers, noise `N ≥ 0`, distinct stations and at least one source of interference
(noise or a second station), and every station `i`: on every bounded open set whose
closure contains no station, each interior value of `SINR_i` is strictly larger than some
boundary value. In the plane (`d = 2`) this covers every `α > 0`, and in `d ≤ 4` it covers
the free-space case `α = 2` when `d ≤ 3`. -/
theorem strong_min_principle (hψ : ∀ j, 0 < A.ψ j) (hN : 0 ≤ A.N)
    (hn : 0 < A.N ∨ ∃ j, j ≠ i) (hs : ∀ j, j ≠ i → A.s j ≠ A.s i)
    (hα : (d:ℝ) - 2 < A.α) (hα0 : 0 < A.α) : StrongMinPrinciple A i := by
  intro D hDo _ hDb hst x hx
  set K := closure D
  have hK : IsCompact K := hDb.isCompact_closure
  have hKs : ∀ z ∈ K, ∀ j, z ≠ A.s j := fun z hz j h => hst j (h ▸ hz)
  obtain ⟨z, hzK, hzmax⟩ := hK.exists_isMaxOn ⟨x, subset_closure hx⟩
    (fun z hz => (continuousAt_invSinr hψ z (hKs z hz)).continuousWithinAt)
  have hnot : ∀ w ∈ D, ¬ IsMaxOn (invSinr A i) K w := by
    intro w hw hwmax
    exact invSinr_no_local_max hψ hN hn hs hα hα0 w (hKs w (subset_closure hw))
      (hwmax.isLocalMax (mem_of_superset (hDo.mem_nhds hw) subset_closure))
  have hzD : z ∉ D := fun h => hnot z h hzmax
  have hzF : z ∈ frontier D := by rw [hDo.frontier_eq]; exact ⟨hzK, hzD⟩
  refine ⟨z, hzF, ?_⟩
  have hle : invSinr A i x ≤ invSinr A i z := hzmax (subset_closure hx)
  have hlt : invSinr A i x < invSinr A i z := by
    refine lt_of_le_of_ne hle (fun heq => hnot x hx ?_)
    intro w hw; rw [heq]; exact hzmax hw
  rw [sinr_eq_inv, sinr_eq_inv]
  exact inv_strictAnti₀ (invSinr_pos hψ hN hn x (hKs x (subset_closure hx))) hlt

/-- the regularised `1/SINR`: `1/SINR + ε |inv (x - s_i)|²` -/
noncomputable def invSinrEps (A : Network d ι) (i : ι) (ε : ℝ) (x : E d) : ℝ :=
  invSinr A i x + ε * ‖inv (x - A.s i)‖^2

lemma invSinrEps_no_local_max (hψ : ∀ j, 0 < A.ψ j) (hN : 0 ≤ A.N)
    (hs : ∀ j, j ≠ i → A.s j ≠ A.s i) (hd : 0 < d)
    (hα : (d:ℝ) - 2 ≤ A.α) (hα0 : 0 < A.α) (ε : ℝ) (hε : 0 < ε) (z : E d) (hz : ∀ j, z ≠ A.s j) :
    ¬ IsLocalMax (invSinrEps A i ε) z := by
  intro hmax
  set y0 := inv (z - A.s i) with hy0
  have hzo : z - A.s i ≠ 0 := sub_ne_zero.mpr (hz i)
  have hy00 : y0 ≠ 0 := inv_ne_zero' hzo
  have hback : A.s i + inv y0 = z := by rw [hy0, inv_inv']; abel
  have h1 : IsLocalMax (invSinrEps A i ε ∘ fun y => A.s i + inv y) y0 := by
    apply IsLocalMax.comp_continuous
    · rw [hback]; exact hmax
    · exact continuousAt_shift_inv _ _ hy00
  have h2 : IsLocalMax (fun y => ∑ o, wt A i o * (‖y - pole A i o‖^2) ^ (-(A.α/2)) + ε * ‖y‖^2) y0 := by
    apply h1.congr
    have : ∀ᶠ y in 𝓝 y0, y ≠ 0 := isOpen_ne.mem_nhds hy00
    filter_upwards [this] with y hy
    simp only [Function.comp, invSinrEps]
    rw [invSinr_eq A i (hψ i) hs y hy, add_sub_cancel_left, inv_inv']
    rfl
  refine no_local_max_eps (pole A i) (wt A i) ?_ ε hε hd y0 ?_ (-(A.α/2)) (by linarith) (by linarith) h2
  · intro o; cases o with
    | none => exact div_nonneg hN (hψ i).le
    | some j =>
      simp only [wt]; split_ifs
      · exact le_rfl
      · have := hψ j; have := hψ i
        have := Real.rpow_nonneg (sq_nonneg ‖inv (A.s j - A.s i)‖) (A.α/2)
        positivity
  · intro o; cases o with
    | none => exact hy00
    | some j =>
      simp only [pole]
      intro h
      exact hz j (by have := inv_injective' h; rw [sub_left_inj] at this; exact this)

lemma continuousAt_inv' (y : E d) (hy : y ≠ 0) : ContinuousAt (fun y : E d => inv y) y := by
  have := continuousAt_shift_inv 0 y hy
  simpa using this

lemma continuousAt_hinv (o x : E d) (hx : x ≠ o) :
    ContinuousAt (fun x : E d => ‖inv (x - o)‖^2) x := by
  have h1 : ContinuousAt (fun x : E d => x - o) x := continuousAt_id.sub continuousAt_const
  have h2 : ContinuousAt (fun x : E d => inv (x - o)) x :=
    ContinuousAt.comp (g := fun y : E d => inv y) (continuousAt_inv' _ (sub_ne_zero.mpr hx)) h1
  exact (h2.norm).pow 2

lemma continuousAt_invSinrEps (hψ : ∀ j, 0 < A.ψ j) (ε : ℝ) (x : E d) (hx : ∀ j, x ≠ A.s j) :
    ContinuousAt (invSinrEps A i ε) x :=
  (continuousAt_invSinr hψ x hx).add (continuousAt_const.mul (continuousAt_hinv _ _ (hx i)))

/-- **The weak minimum principle holds whenever `α ≥ d - 2`**, including the borderline
(harmonic) case `α = d - 2`. -/
theorem weak_min_principle (hψ : ∀ j, 0 < A.ψ j) (hN : 0 ≤ A.N)
    (hn : 0 < A.N ∨ ∃ j, j ≠ i) (hs : ∀ j, j ≠ i → A.s j ≠ A.s i) (hd : 0 < d)
    (hα : (d:ℝ) - 2 ≤ A.α) (hα0 : 0 < A.α) : WeakMinPrinciple A i := by
  intro D hDo _ hDb hst x hx
  set K := closure D
  have hK : IsCompact K := hDb.isCompact_closure
  have hKs : ∀ z ∈ K, ∀ j, z ≠ A.s j := fun z hz j h => hst j (h ▸ hz)
  -- for each ε > 0 the regularised function peaks on the frontier
  have hpeak : ∀ ε > 0, ∃ z ∈ frontier D, invSinrEps A i ε x ≤ invSinrEps A i ε z := by
    intro ε hε
    obtain ⟨z, hzK, hzmax⟩ := hK.exists_isMaxOn ⟨x, subset_closure hx⟩
      (fun z hz => (continuousAt_invSinrEps hψ ε z (hKs z hz)).continuousWithinAt)
    have hzD : z ∉ D := fun h =>
      invSinrEps_no_local_max hψ hN hs hd hα hα0 ε hε z (hKs z hzK)
        (hzmax.isLocalMax (mem_of_superset (hDo.mem_nhds h) subset_closure))
    exact ⟨z, by rw [hDo.frontier_eq]; exact ⟨hzK, hzD⟩, hzmax (subset_closure hx)⟩
  have hFc : IsCompact (frontier D) := hK.of_isClosed_subset isClosed_frontier
    (by rw [hDo.frontier_eq]; exact Set.diff_subset)
  have hFK : frontier D ⊆ K := by rw [hDo.frontier_eq]; exact Set.diff_subset
  obtain ⟨z1, hz1, -⟩ := hpeak 1 one_pos
  obtain ⟨y, hyF, hymax⟩ := hFc.exists_isMaxOn ⟨z1, hz1⟩
    (fun z hz => (continuousAt_invSinr hψ z (hKs z (hFK hz))).continuousWithinAt)
  obtain ⟨w, hwF, hwmax⟩ := hFc.exists_isMaxOn ⟨z1, hz1⟩
    (fun z hz => (continuousAt_hinv (A.s i) z (hKs z (hFK hz) i)).continuousWithinAt)
  set H := ‖inv (w - A.s i)‖^2
  have hle : invSinr A i x ≤ invSinr A i y := by
    apply le_of_forall_pos_lt_add
    intro δ hδ
    set ε := δ / (H + 1)
    have hH : 0 ≤ H := sq_nonneg _
    have hε : 0 < ε := by positivity
    obtain ⟨z, hzF, hz⟩ := hpeak ε hε
    have h1 : invSinr A i z ≤ invSinr A i y := hymax hzF
    have h2 : ‖inv (z - A.s i)‖^2 ≤ H := hwmax hzF
    unfold invSinrEps at hz
    have h3 : 0 ≤ ε * ‖inv (x - A.s i)‖^2 := by positivity
    have h4 : ε * ‖inv (z - A.s i)‖^2 ≤ ε * H := mul_le_mul_of_nonneg_left h2 hε.le
    have h5 : ε * H < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  refine ⟨y, hyF, ?_⟩
  rw [sinr_eq_inv, sinr_eq_inv]
  exact inv_anti₀ (invSinr_pos hψ hN hn x (hKs x (subset_closure hx))) hle

/-- In the plane, every path-loss exponent `α > 0` gives the strong minimum principle. -/
theorem strong_min_principle_plane {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Network 2 ι) (i : ι) (hψ : ∀ j, 0 < A.ψ j) (hN : 0 ≤ A.N)
    (hn : 0 < A.N ∨ ∃ j, j ≠ i) (hs : ∀ j, j ≠ i → A.s j ≠ A.s i) (hα0 : 0 < A.α) :
    StrongMinPrinciple A i :=
  strong_min_principle hψ hN hn hs (by norm_num; exact hα0) hα0

end Pos

/-! ## Counterexamples for every `0 < α < d - 2` -/
section ExG
variable (d)

noncomputable def c' (hd : 0 < d) : E d := EuclideanSpace.single ⟨0, hd⟩ 3
noncomputable def a' (hd : 0 < d) (k : Fin d × Bool) : E d := c' d hd + sg k.2 • e d k.1

lemma norm_c' (hd : 0 < d) : ‖c' d hd‖ = 3 := by simp [c']

lemma a_sub_c' (hd : 0 < d) (k : Fin d × Bool) : ‖a' d hd k - c' d hd‖ = 1 := by
  simp only [a', add_sub_cancel_left, norm_smul, norm_e, mul_one, Real.norm_eq_abs]
  cases k.2 <;> simp [sg]

lemma norm_a_le' (hd : 0 < d) (k : Fin d × Bool) : ‖a' d hd k‖ ≤ 4 := by
  have := norm_add_le (c' d hd) (sg k.2 • e d k.1)
  have h2 : ‖sg k.2 • e d k.1‖ = 1 := by
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]; cases k.2 <;> simp [sg]
  simp only [a']; rw [norm_c'] at this; linarith

lemma a_ne_zero' (hd : 0 < d) (k : Fin d × Bool) : a' d hd k ≠ 0 := by
  intro h
  have := a_sub_c' d hd k
  rw [h, zero_sub, norm_neg, norm_c'] at this; norm_num at this

/-- the counterexample network for exponent `α` -/
noncomputable def netG (hd : 0 < d) (α : ℝ) : Network d (Option (Fin d × Bool)) where
  s := fun j => match j with | none => 0 | some k => inv (a' d hd k)
  ψ := fun j => match j with | none => 1 | some k => (‖a' d hd k‖^2) ^ (-(α/2))
  N := 0
  α := α

lemma netG_psi (hd : 0 < d) (α : ℝ) (j) : 0 < (netG d hd α).ψ j := by
  cases j with
  | none => simp [netG]
  | some k =>
    simp only [netG]
    exact Real.rpow_pos_of_pos (by have := norm_pos_iff.mpr (a_ne_zero' d hd k); positivity) _

lemma netG_s (hd : 0 < d) (α : ℝ) : ∀ j, j ≠ none → (netG d hd α).s j ≠ (netG d hd α).s none := by
  intro j hj
  cases j with
  | none => exact absurd rfl hj
  | some k => simp only [netG]; exact inv_ne_zero' (a_ne_zero' d hd k)

lemma G_netG (hd : 0 < d) (α : ℝ) (y : E d) :
    G (netG d hd α) none y = ∑ k, (‖y - a' d hd k‖^2) ^ (-(α/2)) := by
  unfold G
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [wt, pole, netG, zero_div, zero_mul, zero_add, sub_zero, inv_inv', reduceCtorEq,
    ite_false, ite_true, div_one]
  apply Finset.sum_congr rfl; intro k _
  have hA : 0 < ‖a' d hd k‖^2 := by have := norm_pos_iff.mpr (a_ne_zero' d hd k); positivity
  rw [← Real.rpow_add hA]; simp

/-- **Counterexample for every `0 < α < d - 2`:** the SINR function of the station at the
origin has a strict local minimum inside a station-free closed ball. -/
theorem strict_local_min_general (α : ℝ) (hα0 : 0 < α) (hαd : α < d - 2) :
    ∃ (hd : 0 < d) (r : ℝ), 0 < r ∧
    (∀ j, r < dist ((netG d hd α).s j) (inv (c' d hd))) ∧
    (∀ x, dist x (inv (c' d hd)) ≤ r → x ≠ inv (c' d hd) →
      sinr (netG d hd α) none (inv (c' d hd)) < sinr (netG d hd α) none x) := by
  have hd : 0 < d := by
    by_contra h; push_neg at h; interval_cases d; simp at hαd; linarith
  obtain ⟨ρ, hρ, hF⟩ := F_lt_general d α hα0 hαd
  set r := min (1/1000 : ℝ) (ρ / 10) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1/1000 := min_le_left _ _
  have hr2 : r ≤ ρ / 10 := min_le_right _ _
  refine ⟨hd, r, hr0, ?_, ?_⟩
  · have hc0 : c' d hd ≠ 0 := by
      intro h; have := norm_c' d hd; rw [h, norm_zero] at this; norm_num at this
    have hp : ‖inv (c' d hd)‖ = 1/3 := by rw [norm_inv, norm_c']; norm_num
    intro j
    cases j with
    | none => simp only [netG]; rw [dist_eq_norm, zero_sub, norm_neg, hp]; linarith
    | some k =>
      simp only [netG]
      have ha := a_ne_zero' d hd k
      have h := inv_dist (a' d hd k) (c' d hd) ha hc0
      rw [a_sub_c', norm_c'] at h
      have h4 := norm_a_le' d hd k
      have hA : 0 < ‖a' d hd k‖ := norm_pos_iff.mpr ha
      rw [dist_eq_norm]
      have hsq : (1/1000:ℝ)^2 < ‖inv (a' d hd k) - inv (c' d hd)‖^2 := by
        rw [h, lt_div_iff₀ (by positivity)]; nlinarith
      nlinarith [norm_nonneg (inv (a' d hd k) - inv (c' d hd))]
  · intro x hxr hxp
    have hc0 : c' d hd ≠ 0 := by
      intro h; have := norm_c' d hd; rw [h, norm_zero] at this; norm_num at this
    have hp : ‖inv (c' d hd)‖ = 1/3 := by rw [norm_inv, norm_c']; norm_num
    set p := inv (c' d hd) with hpdef
    have hp0 : p ≠ 0 := inv_ne_zero' hc0
    have hxn : 1/3 - 1/1000 ≤ ‖x‖ := by
      have := norm_sub_norm_le p x
      rw [dist_eq_norm, norm_sub_rev] at hxr; rw [hp] at this; linarith
    have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hxn; norm_num at hxn
    have hcp : inv p = c' d hd := by rw [hpdef, inv_inv']
    have hq : ‖inv x - c' d hd‖^2 * (‖x‖^2 * (1/3)^2) = dist x p ^ 2 := by
      rw [← hcp, inv_dist _ _ hx0 hp0, hp, ← dist_eq_norm]
      field_simp
    have hx2 : (33/100:ℝ)^2 ≤ ‖x‖^2 := by nlinarith
    have h1 : dist x p ^ 2 ≤ r^2 := by
      have := dist_nonneg (x := x) (y := p); nlinarith
    have hQ0 : 0 ≤ ‖inv x - c' d hd‖^2 := sq_nonneg _
    have hdist : ‖inv x - c' d hd‖^2 < ρ := by
      have h2 : r^2 ≤ ρ / 10000 := by nlinarith
      nlinarith
    have hdist1 : ‖inv x - c' d hd‖^2 < 1 := by
      have h2 : r^2 ≤ 1 / 1000000 := by nlinarith
      nlinarith
    have hne : inv x - c' d hd ≠ 0 := by
      intro h; apply hxp; rw [← inv_inv' x, sub_eq_zero.mp h, hpdef]
    have hx' : (netG d hd α).s none + inv (inv x) = x := by simp [netG, inv_inv']
    have hp' : (netG d hd α).s none + inv (inv p) = p := by simp [netG, inv_inv']
    rw [sinr_eq_inv, sinr_eq_inv, ← hx', ← hp',
      invSinr_eq _ _ (netG_psi d hd α none) (netG_s d hd α) _ (inv_ne_zero' hx0),
      invSinr_eq _ _ (netG_psi d hd α none) (netG_s d hd α) _ (inv_ne_zero' hp0),
      G_netG, G_netG, hcp]
    have hval : ∑ k : Fin d × Bool, (‖c' d hd - a' d hd k‖^2) ^ (-(α/2)) = 2 * d := by
      simp_rw [norm_sub_rev (c' d hd), a_sub_c']; simp; ring
    have hya : ∀ k, inv x - a' d hd k = (inv x - c' d hd) - sg k.2 • e d k.1 := by
      intro k; simp [a']; abel
    simp_rw [hya]
    rw [hval]
    have hlt := hF (inv x - c' d hd) hne hdist
    have hS : 0 < ∑ k : Fin d × Bool, (‖(inv x - c' d hd) - sg k.2 • e d k.1‖^2) ^ (-(α/2)) := by
      apply Finset.sum_pos
      · intro k _; exact Real.rpow_pos_of_pos (by
          have : (inv x - c' d hd) - sg k.2 • e d k.1 ≠ 0 := by
            rw [← hya]; intro h
            have h' := a_sub_c' d hd k
            rw [← sub_eq_zero.mp h] at h'
            rw [h'] at hdist1; norm_num at hdist1
          have := norm_pos_iff.mpr this; positivity) _
      · exact ⟨(⟨0, hd⟩, true), mem_univ _⟩
    exact inv_strictAnti₀ hS hlt

/-- For every `0 < α < d - 2` the weak (hence the strong) minimum principle fails. -/
theorem not_weak_general (α : ℝ) (hα0 : 0 < α) (hαd : α < d - 2) :
    ∃ hd : 0 < d, ¬ WeakMinPrinciple (netG d hd α) none ∧ ¬ StrongMinPrinciple (netG d hd α) none := by
  obtain ⟨hd, r, hr, hst, hmin⟩ := strict_local_min_general d α hα0 hαd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hW : ¬ WeakMinPrinciple (netG d hd α) none := by
    intro H
    set p := inv (c' d hd)
    obtain ⟨y, hy, hle⟩ := H (Metric.ball p r) Metric.isOpen_ball
      ((convex_ball p _).isConnected (Metric.nonempty_ball.mpr hr)) Metric.isBounded_ball
      (by
        intro j hj
        rw [closure_ball p hr.ne'] at hj
        have := hst j; rw [Metric.mem_closedBall] at hj; linarith)
      p (Metric.mem_ball_self hr)
    rw [frontier_ball p hr.ne', Metric.mem_sphere] at hy
    have hyp : y ≠ p := by intro h; rw [h, dist_self] at hy; exact hr.ne' hy.symm
    have := hmin y hy.le hyp
    linarith
  refine ⟨hd, hW, fun H => hW ?_⟩
  intro D h1 h2 h3 h4 x hx
  obtain ⟨y, hy, hlt⟩ := H D h1 h2 h3 h4 x hx
  exact ⟨y, hy, hlt.le⟩

theorem netG_hyps (hd : 0 < d) (α : ℝ) : (netG d hd α).α = α ∧ (netG d hd α).N = 0 ∧
    (∀ j, 0 < (netG d hd α).ψ j) ∧ (∀ j, j ≠ none → (netG d hd α).s j ≠ (netG d hd α).s none) :=
  ⟨rfl, rfl, netG_psi d hd α, netG_s d hd α⟩

end ExG

section Main
variable (d)

/-- **Main theorem (weak form, fully in Lean).** For `d ≥ 1` and `α > 0`, the weak minimum
principle holds for every network in `ℝ^d` with exponent `α` (positive powers, `N ≥ 0`,
distinct stations, some interference) if and only if `α ≥ d - 2`. -/
theorem weak_iff (hd : 0 < d) (α : ℝ) (hα0 : 0 < α) :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Network d ι) (i : ι), A.α = α →
      (∀ j, 0 < A.ψ j) → 0 ≤ A.N → (0 < A.N ∨ ∃ j, j ≠ i) →
      (∀ j, j ≠ i → A.s j ≠ A.s i) → WeakMinPrinciple A i) ↔ (d:ℝ) - 2 ≤ α := by
  constructor
  · intro H
    by_contra hlt; push_neg at hlt
    obtain ⟨hd', hW, -⟩ := not_weak_general d α hα0 hlt
    exact hW (H _ (netG d hd' α) none rfl (netG_psi d hd' α) le_rfl
      (Or.inr ⟨some (⟨0, hd'⟩, true), by simp⟩) (netG_s d hd' α))
  · intro hα ι _ _ A i hA hψ hN hn hs
    exact weak_min_principle hψ hN hn hs hd (hA ▸ hα) (hA ▸ hα0)

/-- **Main theorem (strong form).** The strong minimum principle holds for every such network
when `α > d - 2` and fails for some network when `α < d - 2`. (The borderline `α = d - 2` is
proved only in weak form here.) -/
theorem strong_dichotomy (α : ℝ) (hα0 : 0 < α) :
    ((d:ℝ) - 2 < α → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Network d ι) (i : ι), A.α = α →
      (∀ j, 0 < A.ψ j) → 0 ≤ A.N → (0 < A.N ∨ ∃ j, j ≠ i) →
      (∀ j, j ≠ i → A.s j ≠ A.s i) → StrongMinPrinciple A i) ∧
    (α < (d:ℝ) - 2 → ∃ hd : 0 < d, ¬ StrongMinPrinciple (netG d hd α) none) := by
  constructor
  · intro hα ι _ _ A i hA hψ hN hn hs
    exact strong_min_principle hψ hN hn hs (hA ▸ hα) (hA ▸ hα0)
  · intro hlt
    obtain ⟨hd', -, hS⟩ := not_weak_general d α hα0 hlt
    exact ⟨hd', hS⟩

end Main

/-! ## The no-free-hole property (Kantor-Lotker-Parter-Peleg, "The topology of wireless
communication", conjecture for every dimension) -/
section NFH
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- No free hole: a compact station-free set whose boundary consists of reception points of
station `i` (threshold `β`) consists only of reception points. -/
def NoFreeHole (A : Network d ι) (i : ι) (β : ℝ) : Prop :=
  ∀ C : Set (E d), IsCompact C → (∀ j, A.s j ∉ C) →
    (∀ p ∈ frontier C, β ≤ sinr A i p) → ∀ p ∈ C, β ≤ sinr A i p

lemma frontier_component_subset {U : Set (E d)} (hU : IsOpen U) (p : E d) :
    frontier (connectedComponentIn U p) ⊆ frontier U := by
  have hV : IsOpen (connectedComponentIn U p) := hU.connectedComponentIn
  intro y hy
  rw [hV.frontier_eq] at hy
  rw [hU.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset U p) hy.1, fun hyU => hy.2 ?_⟩
  have hW : IsOpen (connectedComponentIn U y) := hU.connectedComponentIn
  obtain ⟨z, hzW, hzV⟩ := mem_closure_iff.mp hy.1 _ hW (mem_connectedComponentIn hyU)
  have e1 := connectedComponentIn_eq hzV
  have e2 := connectedComponentIn_eq hzW
  rw [e1, ← e2]
  exact mem_connectedComponentIn hyU

/-- the weak minimum principle gives the no-free-hole property for every threshold -/
theorem noFreeHole_of_weak {A : Network d ι} {i : ι} (H : WeakMinPrinciple A i) (β : ℝ) :
    NoFreeHole A i β := by
  intro C hC hst hb p hp
  by_cases hpi : p ∈ interior C
  · set V := connectedComponentIn (interior C) p
    have hVs : V ⊆ C := (connectedComponentIn_subset _ _).trans interior_subset
    have hD : Bornology.IsBounded V := hC.isBounded.subset hVs
    have hcl : closure V ⊆ C := closure_minimal hVs hC.isClosed
    obtain ⟨y, hy, hle⟩ := H V isOpen_interior.connectedComponentIn
      (isConnected_connectedComponentIn_iff.mpr hpi) hD (fun j hj => hst j (hcl hj)) p
      (mem_connectedComponentIn hpi)
    exact le_trans (hb y (frontier_interior_subset (frontier_component_subset isOpen_interior p hy))) hle
  · exact hb p ⟨subset_closure hp, hpi⟩

/-- multiply the power of station `i` by `λ` -/
noncomputable def scaleNet (A : Network d ι) (i : ι) (l : ℝ) : Network d ι :=
  { A with ψ := Function.update A.ψ i (l * A.ψ i) }

lemma sinr_scale (A : Network d ι) (i : ι) (l : ℝ) (x : E d) :
    sinr (scaleNet A i l) i x = l * sinr A i x := by
  unfold sinr scaleNet
  simp only [Function.update_self]
  have : ∑ j ∈ univ.erase i, Function.update A.ψ i (l * A.ψ i) j * dist (A.s j) x ^ (-A.α)
      = ∑ j ∈ univ.erase i, A.ψ j * dist (A.s j) x ^ (-A.α) := by
    apply Finset.sum_congr rfl; intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]; ring

lemma continuousAt_sinr {A : Network d ι} {i : ι} (hψ : ∀ j, 0 < A.ψ j) (hN : 0 ≤ A.N)
    (hn : 0 < A.N ∨ ∃ j, j ≠ i) (x : E d) (hx : ∀ j, x ≠ A.s j) :
    ContinuousAt (sinr A i) x := by
  have h : sinr A i = fun x => (invSinr A i x)⁻¹ := funext (fun x => sinr_eq_inv x)
  rw [h]
  exact (continuousAt_invSinr hψ x hx).inv₀ (invSinr_pos hψ hN hn x hx).ne'

/-- **The no-free-hole conjecture fails for every `0 < α < d - 2`** (in particular for the
free-space exponent `α = 2` in every dimension `d ≥ 5`), for every threshold `β > 0`
(so also for the paper's range `β ≥ 1`): some network with noise `0`, positive powers and
distinct stations has a station-free closed ball whose boundary points all receive station
`none` while its centre does not. -/
theorem not_noFreeHole (α : ℝ) (hα0 : 0 < α) (hαd : α < d - 2) (β : ℝ) (hβ : 0 < β) :
    ∃ (hd : 0 < d) (l : ℝ), 0 < l ∧ ¬ NoFreeHole (scaleNet (netG d hd α) none l) none β := by
  obtain ⟨hd, r, hr, hst, hmin⟩ := strict_local_min_general d α hα0 hαd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set A := netG d hd α
  set p := inv (c' d hd)
  have hψ := netG_psi d hd α
  have hn : (0 < A.N ∨ ∃ j, j ≠ (none : Option (Fin d × Bool))) :=
    Or.inr ⟨some (⟨0, hd⟩, true), by simp⟩
  have hN : 0 ≤ A.N := le_rfl
  have hoff : ∀ x, dist x p ≤ r → ∀ j, x ≠ A.s j := by
    intro x hx j h; have := hst j; rw [← h] at this; linarith
  obtain ⟨q, hqS, hqmin⟩ := (isCompact_sphere p r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    (fun z hz => (continuousAt_sinr hψ hN hn z (hoff z (le_of_eq hz))).continuousWithinAt)
  have hqp : q ≠ p := by
    intro h; rw [Metric.mem_sphere, h, dist_self] at hqS; exact hr.ne' hqS.symm
  have hvm : sinr A none p < sinr A none q := hmin q (le_of_eq hqS) hqp
  have hv : 0 < sinr A none p := by
    rw [sinr_eq_inv]; exact inv_pos.mpr (invSinr_pos hψ hN hn p (hoff p (by simp [hr.le])))
  have hq : 0 < sinr A none q := lt_trans hv hvm
  have hpq : 0 < sinr A none p + sinr A none q := by linarith
  set l := 2 * β / (sinr A none p + sinr A none q)
  have hl : 0 < l := div_pos (by linarith) hpq
  refine ⟨hd, l, hl, fun H => ?_⟩
  have := H (Metric.closedBall p r) (isCompact_closedBall p r)
    (fun j hj => by
      simp only [scaleNet] at hj
      have := hst j; rw [Metric.mem_closedBall] at hj; linarith)
    (by
      intro y hy
      rw [frontier_closedBall p hr.ne'] at hy
      simp only [sinr_scale]
      have h1 : sinr A none q ≤ sinr A none y := hqmin hy
      have h2 : β < l * sinr A none q := by
        simp only [l]; rw [div_mul_eq_mul_div, lt_div_iff₀ hpq]; nlinarith
      nlinarith)
    p (Metric.mem_closedBall_self hr.le)
  rw [sinr_scale] at this
  have h3 : l * sinr A none p < β := by
    simp only [l]; rw [div_mul_eq_mul_div, div_lt_iff₀ hpq]; nlinarith
  linarith

/-- **No free holes whenever `α ≥ d - 2`**, for every threshold. -/
theorem noFreeHole_of_ge {A : Network d ι} {i : ι} (hψ : ∀ j, 0 < A.ψ j) (hN : 0 ≤ A.N)
    (hn : 0 < A.N ∨ ∃ j, j ≠ i) (hs : ∀ j, j ≠ i → A.s j ≠ A.s i) (hd : 0 < d)
    (hα : (d:ℝ) - 2 ≤ A.α) (hα0 : 0 < A.α) (β : ℝ) : NoFreeHole A i β :=
  noFreeHole_of_weak (weak_min_principle hψ hN hn hs hd hα hα0) β

end NFH

end SINRT


#print axioms SINRT.not_noFreeHole
#print axioms SINRT.noFreeHole_of_ge
