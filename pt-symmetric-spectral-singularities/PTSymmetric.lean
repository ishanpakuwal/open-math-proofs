import Mathlib
open Filter Topology Complex

namespace PTSS

/-! ### The Schrödinger equation with delta potentials -/

/-- `ψ` solves `-ψ'' + V ψ = E ψ` with `V(x) = ∑ j, v j * δ(x - p j)`: `ψ` is continuous, the
equation holds away from the points `p j` (`φ` is the derivative of `ψ` there), and at `p j` the
derivative jumps by `v j * ψ (p j)`. -/
structure Solves {n : ℕ} (p : Fin n → ℝ) (v : Fin n → ℂ) (E : ℂ) (ψ φ : ℝ → ℂ) : Prop where
  cont : Continuous ψ
  d1 : ∀ x, (∀ j, x ≠ p j) → HasDerivAt ψ (φ x) x
  d2 : ∀ x, (∀ j, x ≠ p j) → HasDerivAt φ (-E * ψ x) x
  jump : ∀ j, ∃ l r : ℂ, Tendsto φ (𝓝[<] p j) (𝓝 l) ∧ Tendsto φ (𝓝[>] p j) (𝓝 r) ∧
    r - l = v j * ψ (p j)

variable {n : ℕ} {p : Fin n → ℝ} {v : Fin n → ℂ}

/-! ### The outgoing kernel `exp (-s|x|)` -/

noncomputable def h (s : ℂ) (x : ℝ) : ℂ := exp (-(s * (|x| : ℝ)))
noncomputable def h' (s : ℂ) (x : ℝ) : ℂ := if 0 < x then -s * h s x else s * h s x

lemma d_exp (s : ℂ) (x : ℝ) : HasDerivAt (fun x : ℝ => exp (s * x)) (s * exp (s * x)) x := by
  have h : HasDerivAt (fun x : ℝ => s * (x : ℂ)) (s * 1) x :=
    (ofRealCLM.hasDerivAt (x := x)).const_mul s
  convert h.cexp using 1; ring

lemma h_cont (s : ℂ) : Continuous (h s) := by unfold h; fun_prop

lemma h_pos (s : ℂ) {x : ℝ} (hx : 0 ≤ x) : h s x = exp (-s * x) := by
  rw [h, abs_of_nonneg hx, neg_mul]

lemma h_neg (s : ℂ) {x : ℝ} (hx : x ≤ 0) : h s x = exp (s * x) := by
  rw [h, abs_of_nonpos hx]; push_cast; ring_nf

lemma h_d1 (s : ℂ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (h s) (h' s x) x := by
  rcases lt_or_gt_of_ne hx with hh | hh
  · rw [h', ite_eq_right (not_lt.2 hh.le), h_neg s hh.le]
    refine (d_exp s x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hh] with y hy using h_neg s (le_of_lt (Set.mem_Iio.1 hy))
  · rw [h', ite_eq_left hh, h_pos s hh.le]
    refine (d_exp (-s) x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hh] with y hy using h_pos s (le_of_lt (Set.mem_Ioi.1 hy))

lemma h_d2 (s : ℂ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (h' s) (s ^ 2 * h s x) x := by
  rcases lt_or_gt_of_ne hx with hh | hh
  · have := (h_d1 s hx).const_mul s
    rw [h', ite_eq_right (not_lt.2 hh.le)] at this
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hh] with y hy
    rw [h', ite_eq_right (not_lt.2 (le_of_lt (Set.mem_Iio.1 hy)))]
  · have := (h_d1 s hx).const_mul (-s)
    rw [h', ite_eq_left hh] at this
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hh] with y hy
    rw [h', ite_eq_left (Set.mem_Ioi.1 hy)]

lemma h_zero (s : ℂ) : h s 0 = 1 := by simp [h]

lemma h'_left (s : ℂ) : Tendsto (h' s) (𝓝[<] 0) (𝓝 s) := by
  have := (((h_cont s).tendsto 0).const_mul s).mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
  rw [h_zero, mul_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [h', ite_eq_right (not_lt.2 (le_of_lt (Set.mem_Iio.1 hy)))]

lemma h'_right (s : ℂ) : Tendsto (h' s) (𝓝[>] 0) (𝓝 (-s)) := by
  have := (((h_cont s).tendsto 0).const_mul (-s)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [h_zero, mul_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [h', ite_eq_left (Set.mem_Ioi.1 hy)]

/-- One-sided limits of the shifted derivative of the kernel. -/
lemma h'_shift (s : ℂ) (b q : ℝ) : ∃ l r : ℂ, Tendsto (fun x => h' s (x - b)) (𝓝[<] q) (𝓝 l) ∧
    Tendsto (fun x => h' s (x - b)) (𝓝[>] q) (𝓝 r) ∧ r - l = if q = b then -(2 * s) else 0 := by
  by_cases hb : q = b
  · subst hb
    have hc : Tendsto (fun x : ℝ => x - q) (𝓝 q) (𝓝 0) := by
      have : Continuous fun x : ℝ => x - q := by fun_prop
      simpa using this.tendsto q
    refine ⟨s, -s, (h'_left s).comp (tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩),
      (h'_right s).comp (tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩), ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_Iio] at hx ⊢; linarith
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_Ioi] at hx ⊢; linarith
    · simp; ring
  · have : ContinuousAt (fun x => h' s (x - b)) q :=
      ContinuousAt.comp (f := fun x : ℝ => x - b) (h_d2 s (sub_ne_zero.2 hb)).continuousAt
        (by fun_prop)
    exact ⟨_, _, this.tendsto.mono_left nhdsWithin_le_nhds,
      this.tendsto.mono_left nhdsWithin_le_nhds, by simp [hb]⟩

/-- A superposition of outgoing waves emitted by the points `p j`. -/
noncomputable def wave (p : Fin n → ℝ) (s : ℂ) (m : Fin n → ℂ) (x : ℝ) : ℂ :=
  ∑ j, m j * h s (x - p j)
noncomputable def wave' (p : Fin n → ℝ) (s : ℂ) (m : Fin n → ℂ) (x : ℝ) : ℂ :=
  ∑ j, m j * h' s (x - p j)

lemma wave_cont (s : ℂ) (m : Fin n → ℂ) : Continuous (wave p s m) := by
  have := h_cont s
  unfold wave; fun_prop

lemma wave_d1 (s : ℂ) (m : Fin n → ℂ) {x : ℝ} (hx : ∀ j, x ≠ p j) :
    HasDerivAt (wave p s m) (wave' p s m x) x := by
  unfold wave wave'
  exact HasDerivAt.fun_sum fun j _ =>
    ((h_d1 s (sub_ne_zero.2 (hx j))).comp_sub_const x (p j)).const_mul (m j)

lemma wave_d2 (s : ℂ) (m : Fin n → ℂ) {x : ℝ} (hx : ∀ j, x ≠ p j) :
    HasDerivAt (wave' p s m) (s ^ 2 * wave p s m x) x := by
  unfold wave wave'
  refine (HasDerivAt.fun_sum fun j _ =>
    ((h_d2 s (sub_ne_zero.2 (hx j))).comp_sub_const x (p j)).const_mul (m j)).congr_deriv ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma wave_jump (hp : Function.Injective p) (s : ℂ) (m : Fin n → ℂ) (i : Fin n) :
    ∃ l r : ℂ, Tendsto (wave' p s m) (𝓝[<] p i) (𝓝 l) ∧
      Tendsto (wave' p s m) (𝓝[>] p i) (𝓝 r) ∧ r - l = -(2 * s) * m i := by
  choose l r hl hr hd using fun j => h'_shift s (p j) (p i)
  refine ⟨∑ j, m j * l j, ∑ j, m j * r j, ?_, ?_, ?_⟩
  · exact tendsto_finsetSum _ fun j _ => (hl j).const_mul (m j)
  · exact tendsto_finsetSum _ fun j _ => (hr j).const_mul (m j)
  · rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hd, hp.eq_iff]
    simp [mul_comm]

/-- If the amplitudes are self-consistent, the outgoing wave solves the equation. -/
lemma wave_solves (hp : Function.Injective p) {s : ℂ} {m : Fin n → ℂ}
    (hm : ∀ i, -(2 * s) * m i = v i * wave p s m (p i)) :
    Solves p v (-s ^ 2) (wave p s m) (wave' p s m) where
  cont := wave_cont s m
  d1 _ hx := wave_d1 s m hx
  d2 _ hx := (wave_d2 s m hx).congr_deriv (by ring)
  jump i := by
    obtain ⟨l, r, hl, hr, hd⟩ := wave_jump hp s m i
    exact ⟨l, r, hl, hr, by rw [hd, hm]⟩

/-! ### Regularity: a solution without jumps is a solution of the free equation -/

lemma deriv_of_punctured {f g : ℝ → ℂ} {q : ℝ} {e : ℂ} (hf : ContinuousAt f q)
    (hd : ∀ᶠ y in 𝓝[≠] q, HasDerivAt f (g y) y) (hl : Tendsto g (𝓝[<] q) (𝓝 e))
    (hr : Tendsto g (𝓝[>] q) (𝓝 e)) : HasDerivAt f e q := by
  have hd1 : ∀ᶠ y in 𝓝[<] q, HasDerivAt f (g y) y :=
    hd.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
  have hd2 : ∀ᶠ y in 𝓝[>] q, HasDerivAt f (g y) y :=
    hd.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  have A : HasDerivWithinAt f e (Set.Iic q) q :=
    hasDerivWithinAt_Iic_of_tendsto_deriv (s := {y | HasDerivAt f (g y) y})
      (fun y hy => (show HasDerivAt f (g y) y from hy).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt hd1 (hl.congr' (hd1.mono fun y hy => hy.deriv.symm))
  have B : HasDerivWithinAt f e (Set.Ici q) q :=
    hasDerivWithinAt_Ici_of_tendsto_deriv (s := {y | HasDerivAt f (g y) y})
      (fun y hy => (show HasDerivAt f (g y) y from hy).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt hd2 (hr.congr' (hd2.mono fun y hy => hy.deriv.symm))
  have := A.union B
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this

lemma ev_ne (p : Fin n → ℝ) (q : ℝ) : ∀ᶠ y in 𝓝[≠] q, ∀ j, y ≠ p j := by
  rw [eventually_all]
  intro j
  by_cases hj : q = p j
  · rw [← hj]; exact self_mem_nhdsWithin
  · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ne.mem_nhds hj)

/-- A solution with zero jumps satisfies the free equation everywhere. -/
lemma free_of_no_jump {E : ℂ} {ψ φ : ℝ → ℂ} (H : Solves p 0 E ψ φ) :
    ∃ Φ : ℝ → ℂ, (∀ x, HasDerivAt ψ (Φ x) x) ∧ ∀ x, HasDerivAt Φ (-E * ψ x) x := by
  classical
  have lim : ∀ x, ∃ l : ℂ, Tendsto φ (𝓝[<] x) (𝓝 l) ∧ Tendsto φ (𝓝[>] x) (𝓝 l) ∧
      ((∀ j, x ≠ p j) → l = φ x) := by
    intro x
    by_cases hx : ∀ j, x ≠ p j
    · have := (H.d2 x hx).continuousAt.tendsto
      exact ⟨φ x, this.mono_left nhdsWithin_le_nhds, this.mono_left nhdsWithin_le_nhds, fun _ => rfl⟩
    · have hx' := hx
      push Not at hx
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨l, r, hl, hr, hd⟩ := H.jump j
      have : r = l := by simpa [sub_eq_zero] using hd
      exact ⟨l, hl, this ▸ hr, fun h => absurd h hx'⟩
  choose Φ hl hr he using lim
  have D1 : ∀ x, HasDerivAt ψ (Φ x) x := fun x =>
    deriv_of_punctured H.cont.continuousAt ((ev_ne p x).mono fun y hy => H.d1 y hy) (hl x) (hr x)
  have ev : ∀ x, ∀ᶠ y in 𝓝[≠] x, φ y = Φ y := fun x => (ev_ne p x).mono fun y hy => (he y hy).symm
  have evl : ∀ x, ∀ᶠ y in 𝓝[<] x, φ y = Φ y := fun x =>
    (ev x).filter_mono (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
  have evr : ∀ x, ∀ᶠ y in 𝓝[>] x, φ y = Φ y := fun x =>
    (ev x).filter_mono (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  refine ⟨Φ, D1, fun x => ?_⟩
  have c : ContinuousAt Φ x := by
    rw [continuousAt_iff_continuous_left'_right']
    exact ⟨(hl x).congr' (evl x), (hr x).congr' (evr x)⟩
  have cg : Tendsto (fun y => -E * ψ y) (𝓝 x) (𝓝 (-E * ψ x)) :=
    (H.cont.tendsto x).const_mul (-E)
  refine deriv_of_punctured (g := fun y => -E * ψ y) c ?_ (cg.mono_left nhdsWithin_le_nhds)
    (cg.mono_left nhdsWithin_le_nhds)
  have hopen : IsOpen {y : ℝ | ∀ j, y ≠ p j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_ne
  filter_upwards [ev_ne p x] with y hy
  refine (H.d2 y hy).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hy] with z hz using he z hz

/-- On an interval, solutions of the free equation are combinations of two exponentials. -/
lemma free_form {s : ℂ} {ψ φ : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) (hU' : IsPreconnected U)
    (h1 : ∀ x ∈ U, HasDerivAt ψ (φ x) x) (h2 : ∀ x ∈ U, HasDerivAt φ (s ^ 2 * ψ x) x) :
    ∃ C W : ℂ, ∀ x ∈ U, φ x + s * ψ x = C * exp (s * x) ∧ φ x - s * ψ x = W * exp (-s * x) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · exact ⟨0, 0, by simp⟩
  have k1 : ∀ x ∈ U, (φ x + s * ψ x) * exp (-s * x) = (φ b + s * ψ b) * exp (-s * b) := by
    intro x hx
    have D : ∀ x ∈ U, HasDerivAt (fun x : ℝ => (φ x + s * ψ x) * exp (-s * x)) 0 x := fun x hx =>
      (((h2 x hx).add ((h1 x hx).const_mul s)).mul (d_exp (-s) x)).congr_deriv
        (by simp only [Pi.add_apply]; ring)
    exact hU.is_const_of_deriv_eq_zero hU'
      (fun x hx => (D x hx).differentiableAt.differentiableWithinAt) (fun x hx => (D x hx).deriv) hx hb
  have k2 : ∀ x ∈ U, (φ x - s * ψ x) * exp (s * x) = (φ b - s * ψ b) * exp (s * b) := by
    intro x hx
    have D : ∀ x ∈ U, HasDerivAt (fun x : ℝ => (φ x - s * ψ x) * exp (s * x)) 0 x := fun x hx =>
      (((h2 x hx).sub ((h1 x hx).const_mul s)).mul (d_exp s x)).congr_deriv
        (by simp only [Pi.sub_apply]; ring)
    exact hU.is_const_of_deriv_eq_zero hU'
      (fun x hx => (D x hx).differentiableAt.differentiableWithinAt) (fun x hx => (D x hx).deriv) hx hb
  refine ⟨(φ b + s * ψ b) * exp (-s * b), (φ b - s * ψ b) * exp (s * b), fun x hx => ?_⟩
  rw [← k1 x hx, ← k2 x hx]
  have e : exp (-s * x) * exp (s * x) = 1 := by rw [← Complex.exp_add]; simp
  constructor
  · linear_combination (-(φ x + s * ψ x)) * e
  · linear_combination (-(φ x - s * ψ x)) * e

/-! ### Decay at infinity -/

lemma exp_decay_top {s : ℂ} (hs : 0 < s.re) : Tendsto (fun x : ℝ => exp (-s * x)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Complex.norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))

lemma exp_decay_bot {s : ℂ} (hs : 0 < s.re) : Tendsto (fun x : ℝ => exp (s * x)) atBot (𝓝 0) := by
  have := (exp_decay_top hs).comp tendsto_neg_atBot_atTop
  refine this.congr fun x => ?_
  simp

lemma h_top {s : ℂ} (hs : 0 < s.re) (b : ℝ) : Tendsto (fun x => h s (x - b)) atTop (𝓝 0) := by
  refine ((exp_decay_top hs).comp (tendsto_atTop_add_const_right _ (-b) tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop b] with x hx
  rw [h_pos s (by linarith)]; simp [sub_eq_add_neg]

lemma h_bot {s : ℂ} (hs : 0 < s.re) (b : ℝ) : Tendsto (fun x => h s (x - b)) atBot (𝓝 0) := by
  refine ((exp_decay_bot hs).comp (tendsto_atBot_add_const_right _ (-b) tendsto_id)).congr' ?_
  filter_upwards [eventually_le_atBot b] with x hx
  rw [h_neg s (by linarith)]; simp [sub_eq_add_neg]

lemma wave_top {s : ℂ} (hs : 0 < s.re) (m : Fin n → ℂ) : Tendsto (wave p s m) atTop (𝓝 0) := by
  have := tendsto_finsetSum Finset.univ fun j _ => (h_top hs (p j)).const_mul (m j)
  simp only [mul_zero, Finset.sum_const_zero] at this
  exact this

lemma wave_bot {s : ℂ} (hs : 0 < s.re) (m : Fin n → ℂ) : Tendsto (wave p s m) atBot (𝓝 0) := by
  have := tendsto_finsetSum Finset.univ fun j _ => (h_bot hs (p j)).const_mul (m j)
  simp only [mul_zero, Finset.sum_const_zero] at this
  exact this

/-- The free equation has no solution vanishing at both ends when `Re s > 0`. -/
lemma free_zero {s : ℂ} (hs : 0 < s.re) {ψ Φ : ℝ → ℂ} (h1 : ∀ x, HasDerivAt ψ (Φ x) x)
    (h2 : ∀ x, HasDerivAt Φ (s ^ 2 * ψ x) x) (ht : Tendsto ψ atTop (𝓝 0))
    (hb : Tendsto ψ atBot (𝓝 0)) (x : ℝ) : ψ x = 0 := by
  obtain ⟨C, W, H⟩ := free_form isOpen_univ isPreconnected_univ (fun x _ => h1 x) (fun x _ => h2 x)
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have e : ∀ x : ℝ, exp (-s * x) * exp (s * x) = 1 := fun x => by rw [← Complex.exp_add]; simp
  have F : ∀ x : ℝ, 2 * s * ψ x = C * exp (s * x) - W * exp (-s * x) := fun x => by
    linear_combination (H x trivial).1 - (H x trivial).2
  have hC : C = 0 := by
    have E := exp_decay_top hs
    have l := ((ht.const_mul (2 * s)).mul E).add ((E.mul E).const_mul W)
    simp only [mul_zero, add_zero] at l
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun x => ?_) l
    linear_combination (-exp (-s * x)) * F x - C * e x
  have hW : W = 0 := by
    have E := exp_decay_bot hs
    have l := ((E.mul E).const_mul C).sub ((hb.const_mul (2 * s)).mul E)
    simp only [mul_zero, sub_zero] at l
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun x => ?_) l
    linear_combination (exp (s * x)) * F x - W * e x
  have := F x
  rw [hC, hW] at this
  simpa [s0] using this

/-- On the continuous spectrum (`s` purely imaginary), decay on a half line forces zero. -/
lemma tail_zero {s : ℂ} (hs : s.re = 0) {ψ φ : ℝ → ℂ} {b : ℝ}
    (h1 : ∀ x ∈ Set.Ioi b, HasDerivAt ψ (φ x) x)
    (h2 : ∀ x ∈ Set.Ioi b, HasDerivAt φ (s ^ 2 * ψ x) x) (ht : Tendsto ψ atTop (𝓝 0)) :
    ∀ x ∈ Set.Ioi b, ψ x = 0 ∧ φ x = 0 := by
  obtain ⟨C, W, H⟩ := free_form isOpen_Ioi isPreconnected_Ioi h1 h2
  by_cases s0 : s = 0
  · subst s0
    have hφ : ∀ x ∈ Set.Ioi b, φ x = C := fun x hx => by simpa using (H x hx).1
    have D : ∀ x ∈ Set.Ioi b, HasDerivAt (fun x : ℝ => ψ x - C * x) 0 x := fun x hx =>
      ((h1 x hx).sub ((ofRealCLM.hasDerivAt (x := x)).const_mul C)).congr_deriv
        (by rw [hφ x hx]; simp)
    have hc : ∀ x ∈ Set.Ioi b, ψ x - C * x = ψ (b + 1) - C * (b + 1 : ℝ) := fun x hx =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun x hx => (D x hx).differentiableAt.differentiableWithinAt) (fun x hx => (D x hx).deriv)
        hx (by simp)
    have hC : C = 0 := by
      have l := (ht.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub ht
      rw [sub_zero] at l
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) l
      filter_upwards [eventually_gt_atTop b] with x hx
      have a1 := hc x hx
      have a2 := hc (x + 1) (by simp only [Set.mem_Ioi]; linarith)
      push_cast at a1 a2
      simp only [Function.comp, id]
      linear_combination a1 - a2
    have hD : ψ (b + 1) - C * (b + 1 : ℝ) = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
      filter_upwards [eventually_gt_atTop b] with x hx
      rw [← hc x hx, hC]; simp
    intro x hx
    refine ⟨?_, by rw [hφ x hx, hC]⟩
    have := hc x hx
    rw [hD, hC] at this
    simpa using this
  · set q := s.im with hq
    have sq : s = I * q := by apply Complex.ext <;> simp [hs, hq]
    have q0 : (q : ℂ) ≠ 0 := by rintro h; apply s0; rw [sq, h, mul_zero]
    have e : ∀ x : ℝ, exp (-s * x) * exp (s * x) = 1 := fun x => by rw [← Complex.exp_add]; simp
    have n1 : ∀ x : ℝ, ‖exp (-s * x)‖ = 1 := fun x => by simp [Complex.norm_exp, hs]
    have K : Tendsto (fun x : ℝ => C - W * (exp (-s * x) * exp (-s * x))) atTop (𝓝 0) := by
      have l := ht.const_mul (2 * s)
      rw [mul_zero, tendsto_zero_iff_norm_tendsto_zero] at l
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine l.congr' ?_
      filter_upwards [eventually_gt_atTop b] with x hx
      have : C - W * (exp (-s * x) * exp (-s * x)) = 2 * s * ψ x * exp (-s * x) := by
        linear_combination (-exp (-s * x)) * ((H x hx).1 - (H x hx).2) - C * e x
      rw [this, norm_mul _ (exp _), n1, mul_one]
    have K2 := K.comp (tendsto_atTop_add_const_right _ (Real.pi / (2 * q)) tendsto_id)
    have ph : ∀ x : ℝ, exp (-s * ((x + Real.pi / (2 * q) : ℝ) : ℂ)) *
        exp (-s * ((x + Real.pi / (2 * q) : ℝ) : ℂ)) = -(exp (-s * x) * exp (-s * x)) := by
      intro x
      have : exp (-(Real.pi * I)) = -1 := by rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      rw [← Complex.exp_add, ← Complex.exp_add, ← neg_one_mul (exp _), ← this, ← Complex.exp_add]
      congr 1
      rw [sq]; push_cast; field_simp; ring
    have hC : C = 0 := by
      have l := (K.add K2).const_mul (1 / 2 : ℂ)
      simp only [add_zero, mul_zero] at l
      refine tendsto_nhds_unique (tendsto_const_nhds.congr fun x => ?_) l
      simp only [Function.comp, id]
      rw [ph]; ring
    have hW : W = 0 := by
      have l := K.norm
      simp only [hC, zero_sub, norm_neg, norm_mul, n1, mul_one, norm_zero] at l
      exact norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds l)
    intro x hx
    obtain ⟨a1, a2⟩ := H x hx
    rw [hC, zero_mul] at a1
    rw [hW, zero_mul] at a2
    refine ⟨?_, by linear_combination (a1 + a2) / 2⟩
    have : s * ψ x = 0 := by linear_combination (a1 - a2) / 2
    simpa [s0] using this

/-- Zero data at the right end of an interval propagate through the interval. -/
lemma prop_zero {s : ℂ} {ψ φ : ℝ → ℂ} {r : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hU' : IsPreconnected U) (hr : U ∈ 𝓝[<] r)
    (h1 : ∀ x ∈ U, HasDerivAt ψ (φ x) x) (h2 : ∀ x ∈ U, HasDerivAt φ (s ^ 2 * ψ x) x)
    (l1 : Tendsto ψ (𝓝[<] r) (𝓝 0)) (l2 : Tendsto φ (𝓝[<] r) (𝓝 0)) :
    ∀ x ∈ U, ψ x = 0 ∧ φ x = 0 := by
  obtain ⟨C, W, H⟩ := free_form hU hU' h1 h2
  have e : ∀ x : ℝ, exp (-s * x) * exp (s * x) = 1 := fun x => by rw [← Complex.exp_add]; simp
  have cE : ∀ t : ℂ, Tendsto (fun x : ℝ => exp (t * x)) (𝓝[<] r) (𝓝 (exp (t * r))) := fun t =>
    ((show Continuous fun x : ℝ => exp (t * x) by fun_prop).tendsto r).mono_left nhdsWithin_le_nhds
  have hC : C = 0 := by
    have l := (l2.add (l1.const_mul s)).mul (cE (-s))
    simp only [mul_zero, add_zero, zero_mul] at l
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) l
    filter_upwards [hr] with x hx
    linear_combination (-exp (-s * x)) * (H x hx).1 - C * e x
  have hW : W = 0 := by
    have l := (l2.sub (l1.const_mul s)).mul (cE s)
    simp only [mul_zero, sub_zero, zero_mul] at l
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) l
    filter_upwards [hr] with x hx
    linear_combination (-exp (s * x)) * (H x hx).2 - W * e x
  have hφ : ∀ x ∈ U, φ x = 0 := fun x hx => by
    have a1 := (H x hx).1
    have a2 := (H x hx).2
    rw [hC, zero_mul] at a1
    rw [hW, zero_mul] at a2
    linear_combination (a1 + a2) / 2
  intro x hx
  refine ⟨?_, hφ x hx⟩
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) l1
  filter_upwards [hr] with y hy
  exact hU.is_const_of_deriv_eq_zero hU'
    (fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h1 x hx).deriv.trans (hφ x hx)) hx hy

/-! ### Eigenvalues -/

/-- `E` is a discrete eigenvalue: there is a nonzero solution that vanishes at `±∞`. -/
def IsEigenvalue (p : Fin n → ℝ) (v : Fin n → ℂ) (E : ℂ) : Prop :=
  ∃ ψ φ, Solves p v E ψ φ ∧ (∃ x, ψ x ≠ 0) ∧ Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ atBot (𝓝 0)

/-- The self-consistency (Lippmann-Schwinger) equations for the values at the points `p j`. -/
def Consistent (p : Fin n → ℝ) (v : Fin n → ℂ) (s : ℂ) (u : Fin n → ℂ) : Prop :=
  ∀ i, 2 * s * u i + ∑ j, v j * h s (p i - p j) * u j = 0

lemma wave_of_consistent (hp : Function.Injective p) {s : ℂ} (s0 : s ≠ 0) {u : Fin n → ℂ}
    (hu : Consistent p v s u) :
    Solves p v (-s ^ 2) (wave p s fun j => -(v j * u j) / (2 * s))
      (wave' p s fun j => -(v j * u j) / (2 * s)) ∧
    ∀ i, wave p s (fun j => -(v j * u j) / (2 * s)) (p i) = u i := by
  have k : ∀ i, wave p s (fun j => -(v j * u j) / (2 * s)) (p i) = u i := by
    intro i
    have : wave p s (fun j => -(v j * u j) / (2 * s)) (p i) =
        -(∑ j, v j * h s (p i - p j) * u j) / (2 * s) := by
      rw [wave, ← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, div_eq_iff (by simpa using s0)]
    linear_combination -(hu i)
  refine ⟨wave_solves hp fun i => ?_, k⟩
  rw [k]; field_simp

lemma eigenvalue_of_consistent (hp : Function.Injective p) {s : ℂ} (hs : 0 < s.re) {u : Fin n → ℂ}
    (hu : Consistent p v s u) (hn : u ≠ 0) : IsEigenvalue p v (-s ^ 2) := by
  obtain ⟨A, B⟩ := wave_of_consistent hp (by rintro rfl; simp at hs) hu
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  exact ⟨_, _, A, ⟨p i, by rw [B]; exact hi⟩, wave_top hs _, wave_bot hs _⟩

lemma consistent_of_eigenvalue (hp : Function.Injective p) {s : ℂ} (hs : 0 < s.re)
    (H : IsEigenvalue p v (-s ^ 2)) : ∃ u : Fin n → ℂ, Consistent p v s u ∧ u ≠ 0 := by
  obtain ⟨ψ, φ, S, ⟨x0, hx0⟩, ht, hb⟩ := H
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  set m : Fin n → ℂ := fun j => -(v j * ψ (p j)) / (2 * s) with hm
  have T : Solves p 0 (-s ^ 2) (fun x => ψ x - wave p s m x) (fun x => φ x - wave' p s m x) := by
    refine ⟨S.cont.sub (wave_cont s m), fun x hx => (S.d1 x hx).sub (wave_d1 s m hx),
      fun x hx => ((S.d2 x hx).sub (wave_d2 s m hx)).congr_deriv (by ring), fun i => ?_⟩
    obtain ⟨l, r, hl, hr, hd⟩ := S.jump i
    obtain ⟨l', r', hl', hr', hd'⟩ := wave_jump hp s m i
    refine ⟨l - l', r - r', hl.sub hl', hr.sub hr', ?_⟩
    have : -(2 * s) * m i = v i * ψ (p i) := by simp only [hm]; field_simp
    simp only [Pi.zero_apply, zero_mul]
    linear_combination hd - hd' - this
  obtain ⟨Φ, h1, h2⟩ := free_of_no_jump T
  have Z := free_zero hs h1 (fun x => (h2 x).congr_deriv (by ring))
    (by simpa using ht.sub (wave_top hs m)) (by simpa using hb.sub (wave_bot hs m))
  have Z' : ∀ x, ψ x = wave p s m x := fun x => sub_eq_zero.1 (Z x)
  refine ⟨fun j => ψ (p j), fun i => ?_, fun h0 => hx0 ?_⟩
  · have := Z' (p i)
    have e : wave p s m (p i) = -(∑ j, v j * h s (p i - p j) * ψ (p j)) / (2 * s) := by
      rw [wave, ← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by simp only [hm]; ring
    rw [e, eq_div_iff (by simpa using s0)] at this
    linear_combination this
  · rw [Z', wave]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ψ (p j) = 0 := congrFun h0 j
    simp [hm, this]

/-! ### Three point interactions `iβ δ(x+a) + c δ(x) - iβ δ(x-a)` -/

/-- Positions `-a, 0, a`. -/
def pts (a : ℝ) : Fin 3 → ℝ := ![-a, 0, a]

/-- Strengths `iβ, c, -iβ`: gain and loss of equal size, and a real well or barrier in between. -/
def str (β c : ℝ) : Fin 3 → ℂ := ![I * β, c, -(I * β)]

/-- The potential is PT-symmetric: reflecting `x` and conjugating leaves it unchanged. -/
theorem pt_symmetric (a β c : ℝ) (j : Fin 3) :
    pts a j.rev = -pts a j ∧ str β c j.rev = (starRingEnd ℂ) (str β c j) := by
  fin_cases j <;> simp [pts, str, Fin.rev]

lemma pts_inj {a : ℝ} (ha : 0 < a) : Function.Injective (pts a) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [pts] at hij ⊢ <;> linarith

/-- The secular function. -/
noncomputable def D (a β c : ℝ) (s : ℂ) : ℂ :=
  ((2 * s) ^ 2 + β ^ 2) * (2 * s + c) - 2 * c * β ^ 2 * exp (-(2 * s * a)) +
    β ^ 2 * (c - 2 * s) * exp (-(2 * s * a)) ^ 2

lemma consistent_iff {a : ℝ} (ha : 0 < a) (β c : ℝ) (s : ℂ) :
    (∃ u : Fin 3 → ℂ, Consistent (pts a) (str β c) s u ∧ u ≠ 0) ↔ D a β c s = 0 := by
  set T := exp (-(s * a)) with hT
  have e1 : h s a = T := by rw [h, abs_of_pos ha]
  have e2 : h s (-a) = T := by rw [h, abs_neg, abs_of_pos ha]
  have e3 : h s (a + a) = T ^ 2 := by
    rw [h, abs_of_pos (by linarith), hT, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e4 : h s (-a - a) = T ^ 2 := by
    rw [← e3, h, h, ← abs_neg]; congr 4; ring
  have e5 : exp (-(2 * s * a)) = T ^ 2 := by
    rw [hT, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  let M : Matrix (Fin 3) (Fin 3) ℂ := !![2 * s + I * β, c * T, -(I * β) * T ^ 2;
    I * β * T, 2 * s + c, -(I * β) * T; I * β * T ^ 2, c * T, 2 * s - I * β]
  have hM : ∀ u, Consistent (pts a) (str β c) s u ↔ M.mulVec u = 0 := by
    intro u
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    fin_cases i <;>
    · simp [M, pts, str, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e1, e2, e3, e4, h_zero]
      constructor <;> intro hh <;> linear_combination hh
  have hd : M.det = D a β c s := by
    rw [Matrix.det_fin_three, D, e5]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination (β^2*(T - 1)*(T + 1)*(-T^2*c + T^2*(2 * s) + c + (2 * s))) * I_sq
  rw [← hd, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨u, h1, h2⟩; exact ⟨u, h2, (hM u).1 h1⟩
  · rintro ⟨u, h1, h2⟩; exact ⟨u, (hM u).2 h2, h1⟩

lemma cross {n : ℕ} {p : Fin n → ℝ} {v : Fin n → ℂ} {E : ℂ} {ψ φ : ℝ → ℂ} (S : Solves p v E ψ φ)
    (j : Fin n) (hz : ∀ᶠ x in 𝓝[>] p j, ψ x = 0 ∧ φ x = 0) :
    ψ (p j) = 0 ∧ Tendsto ψ (𝓝[<] p j) (𝓝 0) ∧ Tendsto φ (𝓝[<] p j) (𝓝 0) := by
  have h0 : ψ (p j) = 0 := tendsto_nhds_unique
    ((S.cont.tendsto (p j)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (p j))))
    (tendsto_const_nhds.congr' (hz.mono fun x hx => hx.1.symm))
  obtain ⟨l, r, hl, hr, hd⟩ := S.jump j
  have hr0 : r = 0 := tendsto_nhds_unique hr
    (tendsto_const_nhds.congr' (hz.mono fun x hx => hx.2.symm))
  have hl0 : l = 0 := by rw [h0, hr0] at hd; simpa using hd
  exact ⟨h0, h0 ▸ (S.cont.tendsto (p j)).mono_left nhdsWithin_le_nhds, hl0 ▸ hl⟩

/-- No eigenvalue lies in the continuous spectrum `[0, ∞)`. -/
lemma not_embedded {a : ℝ} (ha : 0 < a) (v : Fin 3 → ℂ) {s : ℂ} (hs : s.re = 0) :
    ¬ IsEigenvalue (pts a) v (-s ^ 2) := by
  rintro ⟨ψ, φ, S, ⟨x0, hx0⟩, ht, -⟩
  have off : ∀ x : ℝ, x ≠ -a → x ≠ 0 → x ≠ a → ∀ j, x ≠ pts a j := by
    intro x h1 h2 h3 j
    fin_cases j <;> simpa [pts]
  have S1 : ∀ x : ℝ, x ≠ -a → x ≠ 0 → x ≠ a → HasDerivAt ψ (φ x) x := fun x h1 h2 h3 =>
    S.d1 x (off x h1 h2 h3)
  have S2 : ∀ x : ℝ, x ≠ -a → x ≠ 0 → x ≠ a → HasDerivAt φ (s ^ 2 * ψ x) x := fun x h1 h2 h3 =>
    (S.d2 x (off x h1 h2 h3)).congr_deriv (by ring)
  have Z1 := tail_zero (b := a) hs
    (fun x (hx : a < x) => S1 x (by linarith) (by linarith) (by linarith))
    (fun x (hx : a < x) => S2 x (by linarith) (by linarith) (by linarith)) ht
  obtain ⟨p1, q1, r1⟩ := cross S 2 (show ∀ᶠ x in 𝓝[>] a, _ from
    eventually_mem_nhdsWithin.mono Z1)
  have Z2 := prop_zero (U := Set.Ioo 0 a) isOpen_Ioo isPreconnected_Ioo (Ioo_mem_nhdsLT ha)
    (fun x hx => S1 x (by linarith [hx.1]) (by linarith [hx.1]) (by linarith [hx.2]))
    (fun x hx => S2 x (by linarith [hx.1]) (by linarith [hx.1]) (by linarith [hx.2])) q1 r1
  obtain ⟨p2, q2, r2⟩ := cross S 1 (show ∀ᶠ x in 𝓝[>] (0:ℝ), _ from
    Filter.mem_of_superset (Ioo_mem_nhdsGT ha) Z2)
  have Z3 := prop_zero (U := Set.Ioo (-a) 0) isOpen_Ioo isPreconnected_Ioo
    (Ioo_mem_nhdsLT (by linarith))
    (fun x hx => S1 x (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.2]))
    (fun x hx => S2 x (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.2])) q2 r2
  obtain ⟨p3, q3, r3⟩ := cross S 0 (show ∀ᶠ x in 𝓝[>] (-a), _ from
    Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith)) Z3)
  have Z4 := prop_zero (U := Set.Iio (-a)) isOpen_Iio isPreconnected_Iio self_mem_nhdsWithin
    (fun x (hx : x < -a) => S1 x (by linarith) (by linarith) (by linarith))
    (fun x (hx : x < -a) => S2 x (by linarith) (by linarith) (by linarith)) q3 r3
  apply hx0
  rcases lt_trichotomy x0 (-a) with h | h | h
  · exact (Z4 x0 h).1
  · rw [h]; exact p3
  rcases lt_trichotomy x0 0 with h' | h' | h'
  · exact (Z3 x0 ⟨h, h'⟩).1
  · rw [h']; exact p2
  rcases lt_trichotomy x0 a with h'' | h'' | h''
  · exact (Z2 x0 ⟨h', h''⟩).1
  · rw [h'']; exact p1
  · exact (Z1 x0 h'').1

/-- The eigenvalues are `-s²` for the zeros `s` of the secular function with `Re s > 0`. -/
theorem eigenvalue_iff {a : ℝ} (ha : 0 < a) (β c : ℝ) (E : ℂ) :
    IsEigenvalue (pts a) (str β c) E ↔ ∃ s : ℂ, 0 < s.re ∧ D a β c s = 0 ∧ E = -s ^ 2 := by
  constructor
  · intro H
    obtain ⟨s, hs, hE⟩ : ∃ s : ℂ, 0 ≤ s.re ∧ E = -s ^ 2 := by
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-E) (n := 2) (by norm_num)
      rcases le_total 0 t.re with h | h
      · exact ⟨t, h, by rw [ht]; ring⟩
      · exact ⟨-t, by simpa using h, by rw [neg_sq, ht]; ring⟩
    subst hE
    rcases hs.eq_or_lt with h | h
    · exact absurd H (not_embedded ha _ h.symm)
    · exact ⟨s, h, (consistent_iff ha β c s).1 (consistent_of_eigenvalue (pts_inj ha) h H), rfl⟩
  · rintro ⟨s, hs, hD, rfl⟩
    obtain ⟨u, h1, h2⟩ := (consistent_iff ha β c s).2 hD
    exact eigenvalue_of_consistent (pts_inj ha) hs h1 h2

/-! ### Spectral singularities -/

/-- `E = k²`, `k > 0`, is a spectral singularity (lasing threshold): there is a nonzero solution
with only outgoing waves far away on both sides. -/
def IsSpectralSingularity {n : ℕ} (p : Fin n → ℝ) (v : Fin n → ℂ) (k : ℝ) : Prop :=
  0 < k ∧ ∃ ψ φ, Solves p v ((k : ℂ) ^ 2) ψ φ ∧ (∃ x, ψ x ≠ 0) ∧ ∃ (R : ℝ) (A B : ℂ),
    (∀ x : ℝ, x < -R → ψ x = A * exp (-(I * k) * x)) ∧ (∀ x : ℝ, R < x → ψ x = B * exp (I * k * x))

/-- Coherent perfect absorption at `E = k²`: the same with only incoming waves. -/
def IsPerfectAbsorption {n : ℕ} (p : Fin n → ℝ) (v : Fin n → ℂ) (k : ℝ) : Prop :=
  0 < k ∧ ∃ ψ φ, Solves p v ((k : ℂ) ^ 2) ψ φ ∧ (∃ x, ψ x ≠ 0) ∧ ∃ (R : ℝ) (A B : ℂ),
    (∀ x : ℝ, x < -R → ψ x = A * exp (I * k * x)) ∧ (∀ x : ℝ, R < x → ψ x = B * exp (-(I * k) * x))

/-- A self-dual spectral singularity: both at the same energy. -/
def IsSelfDual {n : ℕ} (p : Fin n → ℝ) (v : Fin n → ℂ) (k : ℝ) : Prop :=
  IsSpectralSingularity p v k ∧ IsPerfectAbsorption p v k

lemma wave_far {a : ℝ} (ha : 0 < a) (s : ℂ) (m : Fin 3 → ℂ) : ∃ A B : ℂ,
    (∀ x : ℝ, x < -a → wave (pts a) s m x = A * exp (s * x)) ∧
    (∀ x : ℝ, a < x → wave (pts a) s m x = B * exp (-s * x)) := by
  have b : ∀ j, -a ≤ pts a j ∧ pts a j ≤ a := by
    intro j; fin_cases j <;> simp [pts] <;> linarith
  refine ⟨∑ j, m j * exp (-s * pts a j), ∑ j, m j * exp (s * pts a j), fun x hx => ?_,
    fun x hx => ?_⟩ <;> rw [wave, Finset.sum_mul] <;> refine Finset.sum_congr rfl fun j _ => ?_
  · rw [h_neg s (by linarith [(b j).1]), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · rw [h_pos s (by linarith [(b j).2]), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

lemma outgoing {a : ℝ} (ha : 0 < a) {β c : ℝ} {s : ℂ} (s0 : s ≠ 0) (hD : D a β c s = 0) :
    ∃ ψ φ, Solves (pts a) (str β c) (-s ^ 2) ψ φ ∧ (∃ x, ψ x ≠ 0) ∧ ∃ (R : ℝ) (A B : ℂ),
      (∀ x : ℝ, x < -R → ψ x = A * exp (s * x)) ∧ (∀ x : ℝ, R < x → ψ x = B * exp (-s * x)) := by
  obtain ⟨u, h1, h2⟩ := (consistent_iff ha β c s).2 hD
  obtain ⟨S, K⟩ := wave_of_consistent (pts_inj ha) s0 h1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h2
  exact ⟨_, _, S, ⟨pts a i, by rw [K]; exact hi⟩, a, wave_far ha s _⟩

lemma D_zero {a β c k : ℝ} (hk : k ≠ 0) (h1 : β ^ 2 * Real.sin (k * a) ^ 2 = k ^ 2)
    (h2 : c * Real.sin (k * a) * Real.cos (k * a) =
      -k * (Real.cos (k * a) ^ 2 - Real.sin (k * a) ^ 2)) : D a β c (-(I * k)) = 0 := by
  set S := Real.sin (k * a) with hS
  set C := Real.cos (k * a) with hC
  have hS0 : S ≠ 0 := by rintro h; rw [h] at h1; apply hk; simpa using h1.symm
  have e : exp (-(2 * (-(I * k)) * a)) = ((C : ℂ) + S * I) ^ 2 := by
    rw [hC, hS, ofReal_cos, ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have t : (S : ℂ) ^ 2 + (C : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq (k * a)
  have h1' : (β : ℂ) ^ 2 * S ^ 2 = k ^ 2 := by exact_mod_cast h1
  have h2' : (c : ℂ) * S * C = -k * (C ^ 2 - S ^ 2) := by exact_mod_cast h2
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS0
  set q : ℂ := k / S with hq
  have hk' : (k : ℂ) = q * S := by rw [hq]; field_simp
  have hb : (β : ℂ) ^ 2 = q ^ 2 := by rw [hq, div_pow, eq_div_iff (pow_ne_zero 2 hS')]; exact h1'
  have hc : (c : ℂ) * C + q * (C ^ 2 - S ^ 2) = 0 := by
    apply mul_right_cancel₀ hS'
    rw [hk'] at h2'
    linear_combination h2'
  rw [D, e, hb, hk']
  linear_combination (q*(8*C^3*q + 14*C^2*S*Complex.I*q - C^2*c - 8*C*S^2*q - 8*C*q - 2*S^3*Complex.I*q - S^2*c - 14*S*Complex.I*q + c)/2) * hc + (-q*(8*C^3*q^2 + 10*C^2*S*Complex.I*q^2 + 5*C^2*c*q - 8*C*S^2*q^2 + 6*C*S*c*Complex.I*q - C*c^2 - 2*S^3*Complex.I*q^2 - S^2*c*q - 4*S*Complex.I*q^2 + 2*c*q)/2) * t +
    (S^2*q^2*(8*C^3*q + 12*C^2*S*Complex.I*q + 6*C^2*c + 8*C*S^2*Complex.I^2*q - 8*C*S^2*q + 4*C*S*c*Complex.I + 2*S^3*Complex.I^3*q - 2*S^3*Complex.I*q + S^2*c*Complex.I^2 - S^2*c - 8*S*Complex.I*q + 2*c)) * I_sq

lemma self_dual {a β c k : ℝ} (ha : 0 < a) (hk : 0 < k)
    (h1 : β ^ 2 * Real.sin (k * a) ^ 2 = k ^ 2)
    (h2 : c * Real.sin (k * a) * Real.cos (k * a) =
      -k * (Real.cos (k * a) ^ 2 - Real.sin (k * a) ^ 2)) :
    IsSelfDual (pts a) (str β c) k := by
  have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have d1 := D_zero hk.ne' h1 h2
  have d2 : D a β c (-(I * ((-k : ℝ) : ℂ))) = 0 := by
    apply D_zero (by linarith) <;> simp only [neg_mul k a, Real.sin_neg, Real.cos_neg]
    · linear_combination h1
    · linear_combination -h2
  have E1 : -(-(I * (k : ℂ))) ^ 2 = (k : ℂ) ^ 2 := by rw [neg_sq, mul_pow, I_sq]; ring
  have E2 : -(-(I * ((-k : ℝ) : ℂ))) ^ 2 = (k : ℂ) ^ 2 := by
    rw [neg_sq, mul_pow, I_sq]; push_cast; ring
  refine ⟨⟨hk, ?_⟩, hk, ?_⟩
  · have := outgoing ha (by simp [k0]) d1
    rw [E1] at this
    simpa using this
  · have := outgoing ha (by simp [k0]) d2
    rw [E2] at this
    simpa using this

/-! ### First counterexample: a real bound state together with a spectral singularity -/

/-- Real and imaginary parts of `exp (-(2 s a))`. -/
lemma exp_parts (s : ℂ) (a : ℝ) :
    (exp (-(2 * s * a))).re = Real.exp (-(a * (2 * s.re))) * Real.cos (a * (2 * s.im)) ∧
    (exp (-(2 * s * a))).im = -(Real.exp (-(a * (2 * s.re))) * Real.sin (a * (2 * s.im))) := by
  have r : (-(2 * s * (a : ℂ))).re = -(a * (2 * s.re)) := by simp; ring
  have i : (-(2 * s * (a : ℂ))).im = -(a * (2 * s.im)) := by simp; ring
  rw [Complex.exp_re, Complex.exp_im, r, i, Real.cos_neg, Real.sin_neg]
  exact ⟨rfl, by ring⟩

/-- First factor: `exp (-a z) = 1 - z` has only real solutions with `Re z > 0`. -/
lemma factor_one {a x y : ℝ} (ha : 0 < a) (hx : 0 < x)
    (h1 : Real.exp (-(a * x)) * Real.cos (a * y) = 1 - x)
    (h2 : Real.exp (-(a * x)) * Real.sin (a * y) = y) : y = 0 := by
  by_contra hy
  have hX : 0 < a * x := mul_pos ha hx
  have hφ : a * y ≠ 0 := mul_ne_zero ha.ne' hy
  set X := a * x with hXd
  set φ := a * y with hφd
  have ee : Real.exp X * Real.exp (-X) = 1 := by rw [← Real.exp_add]; simp
  have k : φ * (Real.exp X - Real.cos φ) = X * Real.sin φ := by
    have h1' : Real.cos φ = Real.exp X * (1 - x) := by
      rw [← h1]; linear_combination (-Real.cos φ) * ee
    have h2' : Real.sin φ = Real.exp X * y := by
      rw [← h2]; linear_combination (-Real.sin φ) * ee
    rw [h1', h2', hXd, hφd]; ring
  have h3 : X < Real.exp X - Real.cos φ := by
    linarith [Real.add_one_lt_exp hX.ne', Real.cos_le_one φ]
  have h4 : |φ| * (Real.exp X - Real.cos φ) = X * |Real.sin φ| := by
    have := congrArg abs k
    rwa [abs_mul φ, abs_mul X, abs_of_pos (by linarith : 0 < Real.exp X - Real.cos φ),
      abs_of_pos hX] at this
  have h5 : |Real.sin φ| ≤ |φ| := Real.abs_sin_le_abs
  have h6 : 0 < |φ| := abs_pos.2 hφ
  nlinarith [mul_lt_mul_of_pos_left h3 h6, mul_le_mul_of_nonneg_left h5 hX.le]

/-- `exp (-a x) = 1 - x` has exactly one solution `x > 0` when `a > 1`. -/
lemma real_root {a : ℝ} (ha : 1 < a) :
    ∃ x, 0 < x ∧ Real.exp (-(a * x)) = 1 - x ∧
      ∀ y, 0 < y → Real.exp (-(a * y)) = 1 - y → y = x := by
  have uniq : ∀ x y : ℝ, 0 < x → x < y → Real.exp (-(a * x)) = 1 - x →
      Real.exp (-(a * y)) = 1 - y → False := by
    intro x y hx hxy h1 h2
    have hy : 0 < y := hx.trans hxy
    have := strictConvexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-(a * y)))
      (by nlinarith : (0:ℝ) ≠ -(a * y))
      (show 0 < 1 - x / y by rw [sub_pos, div_lt_one hy]; exact hxy)
      (show 0 < x / y by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    rw [show x / y * -(a * y) = -(a * x) by field_simp, h1, h2] at this
    have e : 1 - x / y + x / y * (1 - y) = 1 - x := by field_simp; ring
    linarith
  -- existence: the difference is negative at `x = (a - 1) / a ^ 2` and positive at `1`
  have ex : ∃ x, 0 < x ∧ Real.exp (-(a * x)) = 1 - x := by
    set t := (a - 1) / a with ht
    have t0 : 0 < t := by rw [ht]; exact div_pos (by linarith) (by linarith)
    have t1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
    have hlow : Real.exp (-(a * (t / a))) - (1 - t / a) ≤ 0 := by
      have e1 : a * (t / a) = t := by field_simp
      have e2 : Real.exp (-t) ≤ 1 / (1 + t) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp t])
      have e3 : 1 / (1 + t) ≤ 1 - t / a := by
        have : t = 1 - 1 / a := by rw [ht]; field_simp
        have h1a : 1 / a = 1 - t := by linarith
        rw [div_eq_mul_one_div t a, h1a, div_le_iff₀ (by linarith)]
        nlinarith [mul_pos t0 t0, mul_pos (mul_pos t0 t0) t0]
      rw [e1]; linarith
    have hhigh : 0 ≤ Real.exp (-(a * 1)) - (1 - 1) := by simp [Real.exp_nonneg]
    have ta : t / a ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc ta
      (f := fun x => Real.exp (-(a * x)) - (1 - x)) (by fun_prop) ⟨hlow, hhigh⟩
    exact ⟨x, lt_of_lt_of_le (by positivity) hx.1, by simpa [sub_eq_zero] using hx'⟩
  obtain ⟨x, hx, hx'⟩ := ex
  refine ⟨x, hx, hx', fun y hy hy' => ?_⟩
  rcases lt_trichotomy x y with h | h | h
  · exact (uniq x y hx h hx' hy').elim
  · exact h.symm
  · exact (uniq y x hy h hy' hx').elim

/-- The distance used: `a = 4π / (3√3)`, about `2.418`. -/
noncomputable def a₀ : ℝ := 4 * Real.pi / (3 * Real.sqrt 3)

lemma sqrt3 : 0 < Real.sqrt 3 ∧ Real.sqrt 3 ^ 2 = 3 ∧ Real.sqrt 3 < 2 := by
  refine ⟨by positivity, Real.sq_sqrt (by norm_num), ?_⟩
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma a₀_gt : 1 < a₀ := by
  obtain ⟨h1, h2, h3⟩ := sqrt3
  rw [a₀, lt_div_iff₀ (by positivity)]
  linarith [Real.pi_gt_three]

lemma shift_id (e : ℝ) : Real.sqrt 3 * Real.cos (Real.pi / 3 - e) - Real.sin (Real.pi / 3 - e) =
    2 * Real.sin e := by
  rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  linear_combination (Real.sin e / 2) * sqrt3.2.1

/-- The phase inequality: `sin φ ≥ y cos φ` for `φ = a₀ y`, `0 < y ≤ √3`. -/
lemma phase {y : ℝ} (hy : 0 < y) (hy' : y ≤ Real.sqrt 3) :
    y * Real.cos (a₀ * y) ≤ Real.sin (a₀ * y) := by
  obtain ⟨h1, h2, h3⟩ := sqrt3
  have hpi := Real.pi_pos
  have ha := a₀_gt
  have hφ : 0 < a₀ * y := by positivity
  have hya : y < a₀ * y := by nlinarith
  rcases lt_or_ge (a₀ * y) (Real.pi / 2) with h | h
  · have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have := Real.lt_tan hφ h
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
    nlinarith
  rcases le_or_gt (a₀ * y) Real.pi with h' | h'
  · have hc := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hφ.le h'
    nlinarith
  · -- write `a₀ y = 4π/3 - e` with `0 ≤ e < π/3`
    set e := 4 * Real.pi / 3 - a₀ * y with he
    have ha3 : a₀ * Real.sqrt 3 = 4 * Real.pi / 3 := by rw [a₀]; field_simp
    have he0 : 0 ≤ e := by rw [he, ← ha3]; nlinarith
    have he1 : e < Real.pi / 3 := by rw [he]; linarith
    have hea : e = a₀ * (Real.sqrt 3 - y) := by rw [he, ← ha3]; ring
    have hφe : a₀ * y = Real.pi + (Real.pi / 3 - e) := by rw [he]; ring
    set t := Real.pi / 3 - e with ht
    have ct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [hφe, add_comm, Real.cos_add_pi, Real.sin_add_pi]
    have key : Real.sqrt 3 * Real.cos t - Real.sin t = 2 * Real.sin e := by
      rw [ht]; exact shift_id e
    have js : 2 / Real.pi * e ≤ Real.sin e := Real.mul_le_sin he0 (by linarith)
    have hd : (Real.sqrt 3 - y) * Real.cos t ≤ Real.sqrt 3 - y :=
      mul_le_of_le_one_right (by linarith) (Real.cos_le_one t)
    have hd2 : Real.sqrt 3 - y ≤ 4 / Real.pi * e := by
      have : 1 ≤ 4 / Real.pi * a₀ := by
        have : 4 / Real.pi * a₀ = 16 / (3 * Real.sqrt 3) := by rw [a₀]; field_simp; norm_num
        rw [this, le_div_iff₀ (by positivity)]; linarith
      rw [hea]; nlinarith
    have : 4 / Real.pi * e = 2 * (2 / Real.pi * e) := by ring
    nlinarith

/-- Second factor: `(1 + z) exp (-a₀ z) = 1 + z²` has no solution with `Re z > 0`
(`z = x + i y`, equation multiplied by the conjugate of `1 + z`, and `y ≥ 0`). -/
lemma factor_two_aux {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h1 : Real.exp (-(a₀ * x)) * ((1 + x) ^ 2 + y ^ 2) * Real.cos (a₀ * y) =
      (1 + x) * (1 + x ^ 2) + y ^ 2 * (x - 1))
    (h2 : Real.exp (-(a₀ * x)) * ((1 + x) ^ 2 + y ^ 2) * Real.sin (a₀ * y) =
      -(y * (y ^ 2 - 1 + 2 * x + x ^ 2))) : False := by
  obtain ⟨s1, s2, s3⟩ := sqrt3
  set R := Real.exp (-(a₀ * x)) * ((1 + x) ^ 2 + y ^ 2) with hR
  have R0 : 0 < R := by positivity
  have small : ¬ (0 < y ∧ y ≤ Real.sqrt 3) := by
    rintro ⟨h, h'⟩
    have := phase h h'
    have k : R * (Real.sin (a₀ * y) - y * Real.cos (a₀ * y)) =
        -(x * y * (3 + 2 * x + x ^ 2 + y ^ 2)) := by linear_combination h2 - y * h1
    have : 0 ≤ R * (Real.sin (a₀ * y) - y * Real.cos (a₀ * y)) :=
      mul_nonneg R0.le (by linarith)
    have : 0 < x * y * (3 + 2 * x + x ^ 2 + y ^ 2) := by positivity
    linarith
  have big : (y ^ 2) ^ 2 - 3 * y ^ 2 ≥ 0 := by
    rcases hy.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have : Real.sqrt 3 < y := by by_contra hh; exact small ⟨h, not_lt.1 hh⟩
      have : 3 ≤ y ^ 2 := by nlinarith
      nlinarith
  -- moduli
  set r := Real.exp (-(a₀ * x)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r * (1 + x) ≤ 1 := by
    have h3 : 1 + x ≤ Real.exp (a₀ * x) := by
      have := Real.add_one_le_exp (a₀ * x)
      nlinarith [a₀_gt]
    have : r * Real.exp (a₀ * x) = 1 := by rw [hr, ← Real.exp_add]; simp
    nlinarith
  have hr2 : r ≤ 1 := by nlinarith
  have hm : R ^ 2 = ((1 + x) ^ 2 + y ^ 2) * ((x ^ 2 + y ^ 2) ^ 2 + 1 + 2 * x ^ 2 - 2 * y ^ 2) := by
    have := Real.sin_sq_add_cos_sq (a₀ * y)
    calc R ^ 2 = (R * Real.cos (a₀ * y)) ^ 2 + (R * Real.sin (a₀ * y)) ^ 2 := by
          linear_combination (-R ^ 2) * this
      _ = _ := by rw [h1, h2]; ring
  have hN : 0 < (1 + x) ^ 2 + y ^ 2 := by positivity
  have hm2 : r ^ 2 * ((1 + x) ^ 2 + y ^ 2) = (x ^ 2 + y ^ 2) ^ 2 + 1 + 2 * x ^ 2 - 2 * y ^ 2 := by
    apply mul_left_cancel₀ hN.ne'
    rw [← hm, hR]; ring
  have a1 : (r * (1 + x)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hr1
  have a2 : r ^ 2 * y ^ 2 ≤ y ^ 2 := mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr0.le hr2)
  have : 0 < x ^ 2 * (x ^ 2 + 2 * y ^ 2 + 2) := by positivity
  nlinarith

lemma factor_two {z X : ℂ} (hx : 0 < z.re)
    (hXr : X.re = Real.exp (-(a₀ * z.re)) * Real.cos (a₀ * z.im))
    (hXi : X.im = -(Real.exp (-(a₀ * z.re)) * Real.sin (a₀ * z.im)))
    (H : (1 + z) * X = 1 + z ^ 2) : False := by
  have hr := congrArg Complex.re H
  have hi := congrArg Complex.im H
  simp only [mul_re, mul_im, add_re, add_im, one_re, one_im, pow_two, hXr, hXi] at hr hi
  set x := z.re
  set y := z.im
  set r := Real.exp (-(a₀ * x))
  have h1 : r * ((1 + x) ^ 2 + y ^ 2) * Real.cos (a₀ * y) =
      (1 + x) * (1 + x ^ 2) + y ^ 2 * (x - 1) := by linear_combination (1 + x) * hr + y * hi
  have h2 : r * ((1 + x) ^ 2 + y ^ 2) * Real.sin (a₀ * y) =
      -(y * (y ^ 2 - 1 + 2 * x + x ^ 2)) := by linear_combination y * hr - (1 + x) * hi
  rcases le_total 0 y with h | h
  · exact factor_two_aux hx h h1 h2
  · refine factor_two_aux (y := -y) hx (by linarith) ?_ ?_
    · rw [mul_neg, Real.cos_neg]; linear_combination h1
    · rw [mul_neg, Real.sin_neg]; linear_combination -h2

/-- **First counterexample.** For `V(x) = i δ(x + a₀) - δ(x) - i δ(x - a₀)` with
`a₀ = 4π/(3√3)`, the discrete spectrum is a single real negative energy (no complex eigenvalue,
PT symmetry unbroken), and `E = 3/4` is a self-dual spectral singularity. -/
theorem bound_state_with_spectral_singularity :
    (∃ E₀ : ℝ, E₀ < 0 ∧ ∀ E : ℂ, IsEigenvalue (pts a₀) (str 1 (-1)) E ↔ E = E₀) ∧
    IsSelfDual (pts a₀) (str 1 (-1)) (Real.sqrt 3 / 2) := by
  have ha : 0 < a₀ := by linarith [a₀_gt]
  obtain ⟨s1, s2, s3⟩ := sqrt3
  constructor
  · obtain ⟨x, hx, hx1, hx2⟩ := real_root a₀_gt
    refine ⟨-(x / 2) ^ 2, by nlinarith, fun E => ?_⟩
    rw [eigenvalue_iff ha]
    have fac : ∀ s : ℂ, D a₀ 1 (-1) s = 0 ↔ exp (-(2 * s * a₀)) = 1 - 2 * s ∨
        (1 + 2 * s) * exp (-(2 * s * a₀)) = 1 + (2 * s) ^ 2 := by
      intro s
      rw [← sub_eq_zero (b := 1 - 2 * s), ← sub_eq_zero (b := 1 + (2 * s) ^ 2), ← mul_eq_zero, D]
      push_cast
      constructor <;> intro hh <;> linear_combination -hh
    constructor
    · rintro ⟨s, hs, hD, rfl⟩
      obtain ⟨er, ei⟩ := exp_parts s a₀
      rcases (fac s).1 hD with h | h
      · have hr := congrArg Complex.re h
        have hi := congrArg Complex.im h
        rw [er] at hr
        rw [ei] at hi
        simp at hr hi
        have y0 := factor_one ha (by linarith : 0 < 2 * s.re) hr (by linarith)
        have im0 : s.im = 0 := by linarith
        rw [im0] at hr
        have := hx2 (2 * s.re) (by linarith) (by simpa using hr)
        have es : s = ((x / 2 : ℝ) : ℂ) := by
          apply Complex.ext
          · simp only [ofReal_re]; linarith
          · simp [im0]
        rw [es]; push_cast; ring
      · exfalso
        refine factor_two (z := 2 * s) (by simpa using hs) ?_ ?_ h
        · rw [er]; simp
        · rw [ei]; simp
    · rintro rfl
      refine ⟨((x / 2 : ℝ) : ℂ), by simpa using hx, (fac _).2 (Or.inl ?_), by push_cast; ring⟩
      have : (-(2 * ((x / 2 : ℝ) : ℂ) * a₀)) = ((-(a₀ * x) : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← ofReal_exp, hx1]; push_cast; ring
  · have e : Real.sqrt 3 / 2 * a₀ = Real.pi - Real.pi / 3 := by rw [a₀]; field_simp; ring
    apply self_dual ha (by positivity) <;>
      rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
    · ring
    · rw [Real.cos_pi_sub, Real.cos_pi_div_three]
      linear_combination (-Real.sqrt 3 / 8) * s2

/-! ### Second counterexample: two spectral singularities -/

/-- **Second counterexample.** There are real strengths `β ≠ 0`, `c` for which
`V(x) = iβ δ(x + 1) + c δ(x) - iβ δ(x - 1)` has two self-dual spectral singularities, at
different energies. -/
theorem two_spectral_singularities :
    ∃ β c k₁ k₂ : ℝ, 0 < β ∧ 0 < k₁ ∧ k₁ < k₂ ∧
      IsSelfDual (pts 1) (str β c) k₁ ∧ IsSelfDual (pts 1) (str β c) k₂ := by
  have hpi := Real.pi_pos
  set V : ℝ → ℝ := fun u => Real.arccos (1 / (2 * Real.cos u)) with hV
  have hV' : ∀ u, V u = Real.arccos (1 / (2 * Real.cos u)) := fun _ => rfl
  clear_value V
  have cpos : ∀ u ∈ Set.Icc 0 (Real.pi / 3), 1 / 2 ≤ Real.cos u := by
    intro u hu
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (by linarith) hu.2
  have cont : ContinuousOn (fun u => (Real.pi + V u) * Real.sin u - (Real.pi - u) * Real.sin (V u))
      (Set.Icc 0 (Real.pi / 3)) := by
    have : ContinuousOn V (Set.Icc 0 (Real.pi / 3)) := by
      rw [hV]
      have k : ContinuousOn (fun u : ℝ => 1 / (2 * Real.cos u)) (Set.Icc 0 (Real.pi / 3)) := by
        have k2 : Continuous fun u : ℝ => 2 * Real.cos u := by fun_prop
        exact ContinuousOn.div continuousOn_const k2.continuousOn fun u hu => by
          have := cpos u hu
          exact (show (0:ℝ) < 2 * Real.cos u by linarith).ne'
      exact Real.continuous_arccos.comp_continuousOn k
    exact ((continuousOn_const.add this).mul Real.continuous_sin.continuousOn).sub
      ((continuousOn_const.sub continuousOn_id).mul (Real.continuous_sin.comp_continuousOn this))
  have v0 : V 0 = Real.pi / 3 := by
    simp only [hV', Real.cos_zero, mul_one]
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith) (by linarith)]
  have v1 : V (Real.pi / 3) = 0 := by simp [hV']
  have sp : 0 < Real.sin (Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨u, hu, hz⟩ := intermediate_value_Icc (by linarith : (0:ℝ) ≤ Real.pi / 3) cont
    (show (0:ℝ) ∈ _ by
      simp only [v0, v1, Real.sin_zero]
      constructor <;> nlinarith)
  simp only at hz
  have u0 : 0 < u := by
    refine hu.1.lt_of_ne fun h => ?_
    rw [← h, v0, Real.sin_zero] at hz; nlinarith
  have u1 : u < Real.pi / 3 := by
    refine hu.2.lt_of_ne fun h => ?_
    rw [h, v1, Real.sin_zero] at hz; nlinarith
  have cu : 1 / 2 < Real.cos u := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi u0.le (by linarith) u1
  have cv : Real.cos (V u) = 1 / (2 * Real.cos u) := by
    rw [hV']
    apply Real.cos_arccos
    · have : 0 < 1 / (2 * Real.cos u) := by positivity
      linarith
    · rw [div_le_one (by linarith)]; linarith
  have vpos : 0 < V u := by
    rw [hV']
    apply Real.arccos_pos.2
    rw [div_lt_one (by linarith)]; linarith
  have vlt : V u < Real.pi := by
    rw [hV']
    refine (Real.arccos_le_pi_div_two.2 (by positivity)).trans_lt (by linarith)
  generalize V u = w at *
  have su : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi u0 (by linarith)
  have sw : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi vpos vlt
  have cc : 2 * Real.cos u * Real.cos w = 1 := by rw [cv]; field_simp
  have cw : 0 < Real.cos w := by rw [cv]; positivity
  set β := (Real.pi - u) / Real.sin u with hβ
  have b1 : β * Real.sin u = Real.pi - u := by rw [hβ]; field_simp
  have b2 : β * Real.sin w = Real.pi + w := by rw [hβ]; field_simp; linarith
  have β0 : 0 < β := div_pos (by linarith) su
  have tu := Real.sin_sq_add_cos_sq u
  have tw := Real.sin_sq_add_cos_sq w
  refine ⟨β, β * (2 * Real.cos u - 2 * Real.cos w), Real.pi - u, Real.pi + w, β0, by linarith,
    by linarith, ?_, ?_⟩
  · apply self_dual one_pos (by linarith) <;>
      rw [mul_one, Real.sin_pi_sub]
    · rw [← b1]; ring
    · rw [Real.cos_pi_sub, ← b1]
      linear_combination (β * Real.sin u) * (cc - tu)
  · apply self_dual one_pos (by linarith) <;>
      rw [mul_one, add_comm Real.pi w, Real.sin_add_pi]
    · rw [add_comm w, ← b2]; ring
    · rw [Real.cos_add_pi, add_comm w, ← b2]
      linear_combination (β * Real.sin w) * (cc - tw)

end PTSS

#print axioms PTSS.bound_state_with_spectral_singularity
#print axioms PTSS.two_spectral_singularities
#print axioms PTSS.eigenvalue_iff
#print axioms PTSS.pt_symmetric
