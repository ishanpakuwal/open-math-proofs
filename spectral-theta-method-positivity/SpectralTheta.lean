import Mathlib

/-!
# The Fourier spectral θ-method for advection never preserves positivity on an even grid
(conjecture of Hadjimichael, Ketcheson, Lóczi, arXiv:2105.07403, Section 4.2)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.
-/

open Real Finset Filter Topology

namespace SpectralTheta

/-! ### The partial sums of the sawtooth series -/

/-- `T N y = Σ_{k=1}^N sin(ky)/k` -/
noncomputable def T (N : ℕ) (y : ℝ) : ℝ := ∑ k ∈ range N, sin ((k+1:ℝ) * y) / (k+1)

noncomputable def D (N : ℕ) (y : ℝ) : ℝ := ∑ k ∈ range N, cos ((k+1:ℝ) * y)

lemma hasDerivAt_T (N : ℕ) (y : ℝ) : HasDerivAt (T N) (D N y) y := by
  unfold T D
  apply HasDerivAt.fun_sum
  intro k _
  have h1 : HasDerivAt (fun y : ℝ => (k+1:ℝ) * y) (k+1) y := by simpa using (hasDerivAt_id y).const_mul (k+1:ℝ)
  have h := (h1.sin).div_const (k+1:ℝ)
  convert h using 1
  field_simp

lemma hasDerivAt_D (N : ℕ) (y : ℝ) : HasDerivAt (D N) (-∑ k ∈ range N, (k+1:ℝ) * sin ((k+1:ℝ) * y)) y := by
  unfold D
  rw [← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro k _
  have h1 : HasDerivAt (fun y : ℝ => (k+1:ℝ) * y) (k+1) y := by simpa using (hasDerivAt_id y).const_mul (k+1:ℝ)
  convert h1.cos using 1; ring

lemma T_continuous (N : ℕ) : Continuous (T N) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_T N y).continuousAt

/-- closed form of the derivative -/
lemma D_closed (N : ℕ) (u : ℝ) : sin (u/2) * D N u = sin (N*u/2) * cos ((N+1:ℝ)*u/2) := by
  induction N with
  | zero => simp [D]
  | succ N ih =>
    rw [D, sum_range_succ, ← D, mul_add, ih]
    push_cast
    have e1 : N*u/2 = (N+1:ℝ)*u/2 - u/2 := by ring
    have e2 : ((N+1:ℝ)+1)*u/2 = (N+1:ℝ)*u/2 + u/2 := by ring
    have e3 : (N+1:ℝ)*u = 2*((N+1:ℝ)*u/2) := by ring
    have hc : cos ((N+1:ℝ)*u) = 2 * cos ((N+1:ℝ)*u/2)^2 - 1 := by rw [← cos_two_mul]; congr 1
    rw [e1, e2, hc, sin_sub, cos_add]
    linear_combination sin (u/2) * sin_sq_add_cos_sq ((N+1:ℝ)*u/2)

/-- closed form of `Σ k sin(kx)` -/
lemma ksin_closed (N : ℕ) (x : ℝ) :
    (∑ k ∈ range N, (k+1:ℝ) * sin ((k+1:ℝ) * x)) * (4 * sin (x/2)^2) = (N+1:ℝ) * sin (N*x) - N * sin ((N+1:ℝ)*x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, add_mul, ih]
    push_cast
    have e1 : (N:ℝ)*x = (N+1:ℝ)*x - x := by ring
    have e2 : ((N+1:ℝ)+1)*x = (N+1:ℝ)*x + x := by ring
    have h : cos x = 1 - 2 * sin (x/2)^2 := by
      have := cos_two_mul (x/2); rw [mul_div_cancel₀ _ two_ne_zero] at this
      rw [this]; linarith [sin_sq_add_cos_sq (x/2)]
    rw [e1, e2, sin_sub, sin_add, h]; ring

lemma T_zero (N : ℕ) : T N 0 = 0 := by simp [T]
lemma T_pi (N : ℕ) : T N π = 0 := by
  unfold T; apply sum_eq_zero; intro k _
  have := sin_nat_mul_pi (k+1); push_cast at this; rw [this, zero_div]

lemma sin_half_pos {z : ℝ} (h0 : 0 < z) (h1 : z < 2*π) : 0 < sin (z/2) :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- Fejér–Jackson inequality -/
lemma fejer_jackson (N : ℕ) : ∀ y ∈ Set.Icc 0 π, 0 ≤ T N y := by
  induction N with
  | zero => intro y _; simp [T]
  | succ N ih =>
    obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr pi_pos.le)
      (T_continuous (N+1)).continuousOn
    suffices h : 0 ≤ T (N+1) z from fun y hy => h.trans (hmin hy)
    rcases hz.1.eq_or_lt with h0 | h0
    · rw [← h0, T_zero]
    rcases hz.2.eq_or_lt with h1 | h1
    · rw [h1, T_pi]
    have hl : IsLocalMin (T (N+1)) z := hmin.isLocalMin (Icc_mem_nhds h0 h1)
    have hd : D (N+1) z = 0 := hl.hasDerivAt_eq_zero (hasDerivAt_T _ _)
    have hc := D_closed (N+1) z
    rw [hd, mul_zero] at hc
    push_cast at hc
    have hs : 0 ≤ sin ((N+1:ℝ)*z) := by
      rcases mul_eq_zero.mp hc.symm with h | h
      · have : (N+1:ℝ)*z = 2*((N+1:ℝ)*z/2) := by ring
        rw [this, sin_two_mul, h]; simp
      · have : (N+1:ℝ)*z = 2*((N+1+1:ℝ)*z/2) - z := by ring
        rw [this, sin_sub, sin_two_mul, cos_two_mul, h]
        have := sin_pos_of_pos_of_lt_pi h0 h1
        simp; exact this.le
    rw [T, sum_range_succ, ← T]
    have := ih z hz
    positivity

lemma first_pos {N : ℕ} (hN : 1 ≤ N) : 0 < T N (π/(N+1)) := by
  unfold T
  apply sum_pos
  · intro k hk
    have hk' : (k+1:ℝ) < N+1 := by have := mem_range.mp hk; exact_mod_cast Nat.succ_lt_succ this
    apply div_pos _ (by positivity)
    apply sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm π]
      exact mul_lt_mul_of_pos_right hk' pi_pos
  · exact ⟨0, mem_range.mpr hN⟩

/-- the derivative in the form used for comparing consecutive maxima -/
lemma D_cot (N : ℕ) {u : ℝ} (hu : sin (u/2) ≠ 0) :
    D N u = sin ((N+1:ℝ)*u) * (cos (u/2) / sin (u/2)) / 2 - cos ((N+1:ℝ)*u/2)^2 := by
  have h := D_closed N u
  have e1 : N*u/2 = (N+1:ℝ)*u/2 - u/2 := by ring
  have e2 : (N+1:ℝ)*u = 2*((N+1:ℝ)*u/2) := by ring
  rw [e1, sin_sub] at h
  rw [e2, sin_two_mul, ← e2]
  field_simp
  linarith

lemma maxima_step (N k : ℕ) (hk : (2*(k+1:ℕ)+1:ℝ)*π/(N+1) < π) :
    T N ((2*(k+1:ℕ)+1:ℝ)*π/(N+1)) ≤ T N ((2*k+1:ℝ)*π/(N+1)) := by
  have hK : (0:ℝ) < N+1 := by positivity
  set h : ℝ := π/(N+1) with hh
  have hpos : 0 < h := by positivity
  set y : ℝ := (2*k+1:ℝ)*π/(N+1) with hy
  have hy' : (2*(k+1:ℕ)+1:ℝ)*π/(N+1) = y + h + h := by rw [hy, hh]; push_cast; ring
  rw [hy'] at hk ⊢
  have hy0 : 0 < y := by positivity
  have hanti : AntitoneOn (fun u => T N u + T N (u+h)) (Set.Icc y (y+h)) := by
    have hder : ∀ u, HasDerivAt (fun u => T N u + T N (u+h)) (D N u + D N (u+h)) u := by
      intro u
      have h2 : HasDerivAt (fun u : ℝ => u + h) 1 u := (hasDerivAt_id u).add_const h
      have h3 := (hasDerivAt_T N (u+h)).comp u h2
      rw [mul_one] at h3
      exact (hasDerivAt_T N u).add h3
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun u _ => (hder u).continuousAt.continuousWithinAt
    · exact fun u _ => (hder u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hder u).deriv]
      have s1 : 0 < sin (u/2) := sin_half_pos (by linarith [hu.1]) (by linarith [hu.2, pi_pos])
      have s2 : 0 < sin ((u+h)/2) := sin_half_pos (by linarith [hu.1]) (by linarith [hu.2, pi_pos])
      have s3 : 0 < sin (h/2) := sin_half_pos hpos (by linarith [hu.2, hu.1, pi_pos])
      rw [D_cot N s1.ne', D_cot N s2.ne']
      have eh : (N+1:ℝ)*h = π := by rw [hh]; field_simp
      have e1 : (N+1:ℝ)*(u+h) = (N+1:ℝ)*u + π := by rw [mul_add, eh]
      have e2 : (N+1:ℝ)*(u+h)/2 = (N+1:ℝ)*u/2 + π/2 := by rw [e1]; ring
      rw [e2, e1, sin_add_pi, cos_add_pi_div_two]
      have hsneg : sin ((N+1:ℝ)*u) ≤ 0 := by
        have ey : (N+1:ℝ)*y = (2*k+1:ℝ)*π := by rw [hy]; field_simp
        have l1 : (2*k+1:ℝ)*π < (N+1:ℝ)*u := by rw [← ey]; exact mul_lt_mul_of_pos_left hu.1 hK
        have l2 : (N+1:ℝ)*u < (2*k+1:ℝ)*π + π := by
          have : (N+1:ℝ)*y + π = (N+1:ℝ)*(y+h) := by rw [mul_add, eh]
          rw [← ey, this]; exact mul_lt_mul_of_pos_left hu.2 hK
        have : sin ((N+1:ℝ)*u) = - sin ((N+1:ℝ)*u - (2*k+1:ℝ)*π) := by
          have : (N+1:ℝ)*u - (2*k+1:ℝ)*π = (N+1:ℝ)*u - π - (k:ℕ)*(2*π) := by push_cast; ring
          rw [this, sin_sub_nat_mul_two_pi, sin_sub_pi, neg_neg]
        rw [this, neg_nonpos]
        exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hcot : cos ((u+h)/2)/sin ((u+h)/2) ≤ cos (u/2) / sin (u/2) := by
        rw [div_le_div_iff₀ s2 s1]
        have : sin (h/2) = sin ((u+h)/2) * cos (u/2) - cos ((u+h)/2) * sin (u/2) := by
          rw [← sin_sub]; congr 1; ring
        linarith
      have := sin_sq_add_cos_sq ((N+1:ℝ)*u/2)
      nlinarith [mul_nonneg (neg_nonneg.mpr hsneg) (sub_nonneg.mpr hcot)]
  have := hanti (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  simp only at this
  linarith

/-- **The Gibbs maximum.** The first local maximum is the global one. -/
theorem gibbs_max {N : ℕ} (hN : 1 ≤ N) (y : ℝ) : T N y ≤ T N (π/(N+1)) := by
  have hper : Function.Periodic (T N) (2*π) := by
    intro y; unfold T; apply sum_congr rfl; intro k _
    have : (k+1:ℝ)*(y + 2*π) = (k+1:ℝ)*y + (k+1:ℕ)*(2*π) := by push_cast; ring
    rw [this, sin_add_nat_mul_two_pi]
  have hodd : ∀ y, T N (2*π - y) = - T N y := by
    intro y; unfold T; rw [← sum_neg_distrib]; apply sum_congr rfl; intro k _
    have : (k+1:ℝ)*(2*π - y) = (k+1:ℕ)*(2*π) - (k+1:ℝ)*y := by push_cast; ring
    rw [this, sin_nat_mul_two_pi_sub, neg_div]
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by positivity : (0:ℝ) ≤ 2*π))
      (T_continuous N).continuousOn
  have hy : T N y ≤ T N z := by
    obtain ⟨w, hw, e⟩ := hper.exists_mem_Ico₀ (by positivity) y
    rw [e]; exact hmax ⟨hw.1, hw.2.le⟩
  refine hy.trans ?_
  by_contra hcon
  rw [not_le] at hcon
  have hTz := (first_pos hN).trans hcon
  have h0 : 0 < z := hz.1.lt_of_ne fun h => by rw [← h, T_zero] at hTz; exact lt_irrefl _ hTz
  have h1 : z < π := by
    by_contra h; rw [not_lt] at h
    have := fejer_jackson N (2*π - z) ⟨by linarith [hz.2], by linarith⟩
    rw [hodd] at this; linarith
  have hl : IsLocalMax (T N) z := hmax.isLocalMax (Icc_mem_nhds h0 (by linarith [pi_pos]))
  have hd : D N z = 0 := hl.hasDerivAt_eq_zero (hasDerivAt_T _ _)
  have hc := D_closed N z
  rw [hd, mul_zero] at hc
  have hK : (0:ℝ) < N+1 := by positivity
  rcases mul_eq_zero.mp hc.symm with h | h
  · -- a zero of sin(Nz/2) is a strict local minimum
    have hs : 0 < sin (z/2) := sin_half_pos h0 (by linarith [pi_pos])
    have h2 := ksin_closed N z
    have e1 : (N:ℝ)*z = 2*(N*z/2) := by ring
    have e2 : (N+1:ℝ)*z = 2*(N*z/2) + z := by ring
    have f1 : sin (N*z) = 0 := by rw [e1, sin_two_mul, h]; ring
    have f2 : cos (N*z) = 1 := by rw [e1, cos_two_mul, cos_sq', h]; ring
    rw [show (N+1:ℝ)*z = N*z + z by ring, sin_add, f1, f2] at h2
    have hsz := sin_pos_of_pos_of_lt_pi h0 h1
    have hNp : (0:ℝ) < N := by exact_mod_cast hN
    have h3 : 0 < -∑ k ∈ range N, (k+1:ℝ) * sin ((k+1:ℝ) * z) := by
      have : 0 < (-∑ k ∈ range N, (k+1:ℝ) * sin ((k+1:ℝ) * z)) * (4 * sin (z/2)^2) := by
        rw [neg_mul, h2]; have := mul_pos hNp hsz; linarith
      exact pos_of_mul_pos_left this (by positivity)
    have hderiv : deriv (T N) = D N := funext fun y => (hasDerivAt_T N y).deriv
    have hmin : IsLocalMin (T N) z := by
      apply isLocalMin_of_deriv_deriv_pos
      · rw [hderiv, (hasDerivAt_D N z).deriv]; exact h3
      · rw [hderiv, hd]
      · exact (T_continuous N).continuousAt
    have hconst : T N =ᶠ[𝓝 z] fun _ => T N z := by
      filter_upwards [hmin, hl] with w a b using le_antisymm b a
    have h4 := hconst.deriv.deriv.eq_of_nhds
    rw [hderiv, (hasDerivAt_D N z).deriv] at h4
    simp at h4 h3
    linarith
  · -- the zeros of cos((N+1)z/2) are the local maxima, which decrease
    obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp h
    have hzk : z = (2*k+1:ℝ)*π/(N+1) := by field_simp; linarith
    have hk0 : 0 ≤ k := by
      by_contra hneg
      have : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : z < 0 := by
        rw [hzk]; apply div_neg_of_neg_of_pos _ hK; nlinarith [pi_pos]
      linarith
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have key : ∀ k : ℕ, (2*k+1:ℝ)*π/(N+1) < π → T N ((2*k+1:ℝ)*π/(N+1)) ≤ T N (π/(N+1)) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        refine (maxima_step N k hk).trans (ih (lt_trans ?_ hk))
        apply div_lt_div_of_pos_right _ hK
        push_cast; nlinarith [pi_pos]
    push_cast at hzk
    have := key k (by rw [← hzk]; exact h1)
    rw [← hzk] at this; linarith

/-! ### Positivity of the sum `S n t` -/

/-- the nodes `x_j = πj/n`, `j = 1, …, n-1` (indexed from 0) -/
noncomputable def x (n j : ℕ) : ℝ := π * (j+1) / n

noncomputable def S (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range (n-1), x n j * (sin (x n j) + t * x n j * cos (x n j)) / (1 + t^2 * x n j^2)

lemma x_pos {n j : ℕ} (hn : 0 < n) : 0 < x n j := by
  have : (0:ℝ) < n := by exact_mod_cast hn
  unfold x; positivity

lemma x_lt {n j : ℕ} (hj : j ∈ range (n-1)) : x n j < π := by
  have hj := mem_range.mp hj
  have : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : (j+1:ℝ) < n := by exact_mod_cast (by omega : j+1 < n)
  unfold x; rw [div_lt_iff₀ this]; exact mul_lt_mul_of_pos_left h2 pi_pos

lemma sum_cos_x (n : ℕ) : ∑ j ∈ range (n-1), cos (x n j) = 0 := by
  have h := sum_range_reflect (fun j => cos (x n j)) (n-1)
  have : ∀ j ∈ range (n-1), cos (x n (n-1-1-j)) = - cos (x n j) := by
    intro j hj
    have hj := mem_range.mp hj
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [← cos_pi_sub]; congr 1; unfold x
    have : ((n-1-1-j : ℕ):ℝ) = n - 1 - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; field_simp; ring
  rw [sum_congr rfl this, sum_neg_distrib] at h
  linarith

theorem S_pos {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) : 0 < S n t := by
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  rcases ht.eq_or_lt with rfl | ht
  · unfold S; apply sum_pos
    · intro j hj
      have h1 := x_pos (j := j) hn0
      have := sin_pos_of_pos_of_lt_pi h1 (x_lt hj)
      simp; positivity
    · exact ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N+1 := ⟨n-1, by omega⟩
  have hN : 1 ≤ N := by omega
  simp only [S, Nat.add_sub_cancel]
  have hxT : ∀ a, ∑ j ∈ range N, (sin (x (N+1) j * a) - sin (x (N+1) j)) / x (N+1) j
      = ((N+1:ℝ)/π) * (T N (π*a/(N+1)) - T N (π/(N+1))) := by
    intro a
    unfold T; rw [← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro j _
    have e1 : x (N+1) j * a = (j+1:ℝ) * (π*a/(N+1)) := by unfold x; push_cast; ring
    have e2 : x (N+1) j = (j+1:ℝ) * (π/(N+1)) := by unfold x; push_cast; ring
    rw [e1, e2]; have := pi_pos; field_simp
  -- H(a) = e^{-(a-1)/t} (Σ (cos xa − t x sin xa)/(1+t²x²) + E(a)/t)
  let B : ℝ → ℝ := fun a => ∑ j ∈ range N, ((cos (x (N+1) j * a) - t * x (N+1) j * sin (x (N+1) j * a))/(1 + t^2 * x (N+1) j^2)
      + (sin (x (N+1) j * a) - sin (x (N+1) j)) / x (N+1) j / t)
  let H : ℝ → ℝ := fun a => exp (-(a-1)/t) * B a
  let E : ℝ → ℝ := fun a => ∑ j ∈ range N, (sin (x (N+1) j * a) - sin (x (N+1) j)) / x (N+1) j
  have hE : ∀ a, E a ≤ 0 := by
    intro a; simp only [E]; rw [hxT]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    linarith [gibbs_max hN (π*a/(N+1))]
  have hE2 : E (N+1) < 0 := by
    simp only [E]; rw [hxT, mul_div_assoc, div_self (by positivity), mul_one, T_pi]
    apply mul_neg_of_pos_of_neg (by positivity)
    linarith [first_pos hN]
  have hder : ∀ a, HasDerivAt H (-(1/t^2) * exp (-(a-1)/t) * E a) a := by
    intro a
    have h1 : HasDerivAt (fun a : ℝ => exp (-(a-1)/t)) (exp (-(a-1)/t) * (-1/t)) a := by
      apply HasDerivAt.exp
      exact (((hasDerivAt_id a).sub_const 1).neg).div_const t
    have h2 : HasDerivAt B (∑ j ∈ range N, ((-(sin (x (N+1) j * a) * x (N+1) j) - t * x (N+1) j * (cos (x (N+1) j * a) * x (N+1) j))/(1 + t^2 * x (N+1) j^2)
      + (cos (x (N+1) j * a) * x (N+1) j) / x (N+1) j / t)) a := by
      apply HasDerivAt.fun_sum
      intro j _
      have g : HasDerivAt (fun a : ℝ => x (N+1) j * a) (x (N+1) j) a := by simpa using (hasDerivAt_id a).const_mul (x (N+1) j)
      apply HasDerivAt.add
      · apply HasDerivAt.div_const
        exact (g.cos.fun_sub (g.sin.const_mul (t * x (N+1) j))).congr_deriv (by ring)
      · exact ((g.sin.sub_const _).div_const _).div_const _
    convert h1.mul h2 using 1
    simp only [B, E]
    rw [mul_assoc, mul_assoc, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro j _
    have hx : x (N+1) j ≠ 0 := (x_pos hn0).ne'
    have hq : 1 + t^2 * x (N+1) j^2 ≠ 0 := by positivity
    field_simp; ring
  have hmono : Monotone H := monotone_of_deriv_nonneg (fun a => (hder a).differentiableAt) fun a => by
    rw [(hder a).deriv]
    have := hE a
    have h3 : 0 < 1/t^2 * exp (-(a-1)/t) := by positivity
    nlinarith
  have hlim : Tendsto H atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => exp (-(a-1)/t)) atTop (𝓝 0) := by
      apply tendsto_exp_atBot.comp
      have : Tendsto (fun a : ℝ => (a-1)/t) atTop atTop :=
        (tendsto_atTop_add_const_right _ (-1) tendsto_id).atTop_div_const ht
      have := tendsto_neg_atTop_atBot.comp this
      refine this.congr fun a => ?_
      simp only [Function.comp]; ring
    apply h1.zero_mul_isBoundedUnder_le
    refine ⟨∑ j ∈ range N, ((1 + t * x (N+1) j)/(1 + t^2 * x (N+1) j^2) + 2 / x (N+1) j / t), ?_⟩
    rw [eventually_map]
    refine Eventually.of_forall fun a => ?_
    simp only [Function.comp, Real.norm_eq_abs, B]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have hx : 0 < x (N+1) j := x_pos hn0
    have hq : 0 < 1 + t^2 * x (N+1) j^2 := by positivity
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hq]
      apply div_le_div_of_nonneg_right _ hq.le
      refine (abs_sub _ _).trans (add_le_add (abs_cos_le_one _) ?_)
      rw [abs_mul, abs_of_pos (by positivity : 0 < t * x (N+1) j)]
      exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
    · rw [abs_div, abs_div, abs_of_pos hx, abs_of_pos ht]
      apply div_le_div_of_nonneg_right _ ht.le
      apply div_le_div_of_nonneg_right _ hx.le
      refine (abs_sub _ _).trans ?_
      linarith [abs_sin_le_one (x (N+1) j * a), abs_sin_le_one (x (N+1) j)]
  have hle : ∀ a, H a ≤ 0 := fun a => hmono.ge_of_tendsto hlim a
  have hneg : H 1 < 0 := by
    refine (hle 1).lt_of_ne fun h0 => ?_
    have hz : ∀ a, 1 ≤ a → H a = 0 := fun a ha => le_antisymm (hle a) (h0 ▸ hmono ha)
    have hN1 : (1:ℝ) < N+1 := by have : (0:ℝ) < N := by exact_mod_cast hN
                                 linarith
    have hev : H =ᶠ[𝓝 (N+1:ℝ)] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hN1] with a ha using hz a ha.le
    have h5 := hev.deriv_eq
    rw [(hder _).deriv, deriv_const] at h5
    have : 0 < 1/t^2 * exp (-((N+1:ℝ)-1)/t) := by positivity
    nlinarith
  have hS : ∑ j ∈ range N, x (N+1) j * (sin (x (N+1) j) + t * x (N+1) j * cos (x (N+1) j)) / (1 + t^2 * x (N+1) j^2)
      = -(1/t) * H 1 := by
    have hc := sum_cos_x (N+1)
    rw [Nat.add_sub_cancel] at hc
    have : -(1/t) * H 1 = -(1/t) * H 1 + (1/t) * ∑ j ∈ range N, cos (x (N+1) j) := by rw [hc]; ring
    rw [this]
    simp only [H, B, sub_self, neg_zero, zero_div, exp_zero, one_mul, mul_one, add_zero]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro j _
    have hq : 1 + t^2 * x (N+1) j^2 ≠ 0 := by positivity
    field_simp; ring
  rw [hS]
  have : 0 < 1/t := by positivity
  nlinarith

/-! ### The matrices -/

/-- the spectral collocation differentiation matrix on `m = 2n` points -/
noncomputable def L (n : ℕ) : Matrix (Fin (2*n)) (Fin (2*n)) ℝ := fun i j =>
  if i = j then 0 else π/(2*n) * (-1)^(i.val + j.val) * cot (((i.val:ℝ) - j.val) * π / (2*n))

lemma grid_sin_ne {n : ℕ} (hn : 1 ≤ n) {i j : Fin (2*n)} (hij : i ≠ j) :
    sin (π * ((i.val:ℝ) - j.val) / n / 2) ≠ 0 := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  intro h
  obtain ⟨q, hq⟩ := sin_eq_zero_iff.mp h
  have h1 : (i.val:ℝ) - j.val = 2*n*q := by
    field_simp at hq; linarith
  have h2 : (i.val:ℤ) - j.val = 2*n*q := by exact_mod_cast h1
  have h3 := i.isLt; have h4 := j.isLt
  have h5 : q = 0 := by
    by_contra hq0
    rcases lt_or_gt_of_ne hq0 with h | h
    · have : (2*n:ℤ)*q ≤ 2*n*(-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    · have : (2*n:ℤ)*1 ≤ 2*n*q := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
  rw [h5] at h2
  exact hij (Fin.ext (by omega))

/-- `L` as a finite sine sum -/
lemma L_eq {n : ℕ} (hn : 1 ≤ n) (i j : Fin (2*n)) :
    L n i j = -(1/n) * ∑ k ∈ range (n-1), x n k * sin ((k+1:ℝ) * (π * ((i.val:ℝ) - j.val) / n)) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  by_cases hij : i = j
  · subst hij; simp [L]
  rw [L, if_neg hij]
  set y : ℝ := π * ((i.val:ℝ) - j.val) / n with hy
  have hs : sin (y/2) ≠ 0 := grid_sin_ne hn hij
  have hk := ksin_closed (n-1) y
  have hc : ((n-1 : ℕ):ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  have hny : (n:ℝ) * y = ((i.val:ℤ) - j.val : ℤ) * π := by rw [hy]; push_cast; field_simp
  have hsn : sin (n*y) = 0 := by rw [hny]; exact sin_int_mul_pi _
  have hcn : cos (n*y) = (-1)^(i.val+j.val) := by
    rw [hny, cos_int_mul_pi, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, pow_add, div_eq_mul_inv, ← inv_pow]
    norm_num
  rw [hc, show ((n:ℝ) - 1)*y = n*y - y by ring, show ((n:ℝ) - 1 + 1)*y = n*y by ring, sin_sub, hsn, hcn] at hk
  have e1 : ((i.val:ℝ) - j.val) * π / (2*n) = y/2 := by rw [hy]; ring
  have e2 : sin y = 2 * sin (y/2) * cos (y/2) := by rw [← sin_two_mul]; congr 1; ring
  rw [e1, cot_eq_cos_div_sin]
  have e3 : ∑ k ∈ range (n-1), x n k * sin ((k+1:ℝ) * y) = π/n * ∑ k ∈ range (n-1), (k+1:ℝ) * sin ((k+1:ℝ) * y) := by
    rw [mul_sum]; apply sum_congr rfl; intro k _; unfold x; ring
  rw [e3]
  generalize ∑ k ∈ range (n-1), (k+1:ℝ) * sin ((k+1:ℝ) * y) = Z at *
  have hZ : Z = -(n * (-1)^(i.val+j.val) * cos (y/2)) / (2 * sin (y/2)) := by
    rw [eq_div_iff (by positivity)]
    apply mul_right_cancel₀ hs
    rw [e2] at hk; linarith
  rw [hZ]; field_simp

/-- sums of a cosine over the full grid vanish -/
lemma sum_cos_grid {n : ℕ} (hn : 1 ≤ n) {q : ℤ} (hq : ¬ (2*n:ℤ) ∣ q) (φ : ℝ) :
    ∑ j : Fin (2*n), cos (q * (π * j.val / n) + φ) = 0 := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Fin.sum_univ_eq_sum_range (fun j => cos (q * (π * (j:ℝ) / n) + φ)) (2*n)]
  set y : ℝ := q * π / n with hy
  have hs : sin (y/2) ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := sin_eq_zero_iff.mp h
    have h1 : (q:ℝ) = 2*n*r := by
      rw [hy] at hr; field_simp at hr; linarith
    exact hq ⟨r, by exact_mod_cast h1⟩
  have key : ∀ N : ℕ, 2 * sin (y/2) * ∑ j ∈ range N, cos (q * (π * (j:ℝ) / n) + φ)
      = sin (N*y + φ - y/2) - sin (φ - y/2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add, ih]
      have e1 : (q * (π * (N:ℝ) / n) + φ) = N*y + φ := by rw [hy]; ring
      have e2 : ((N+1:ℕ):ℝ)*y + φ - y/2 = (N*y + φ) + y/2 := by push_cast; ring
      rw [e1, e2, sin_add, sin_sub]; ring
  have h := key (2*n)
  have e : ((2*n:ℕ):ℝ)*y + φ - y/2 = φ - y/2 + q*(2*π) := by rw [hy]; push_cast; field_simp; ring
  rw [e, sin_add_int_mul_two_pi, sub_self] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (by positivity)
  · exact h

lemma sum_cos_zero {n : ℕ} (φ : ℝ) : ∑ j : Fin (2*n), cos ((0:ℤ) * (π * j.val / n) + φ) = 2*n * cos φ := by
  simp

/-- `L` differentiates the grid function `cos(k π j/n + φ)`, `0 ≤ k ≤ n`, where for `k = n` the result is 0. -/
lemma L_cos {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) (φ : ℝ) (i : Fin (2*n)) :
    ∑ j, L n i j * cos (k * (π * j.val / n) + φ) =
      if k < n then -(π * k / n) * sin (k * (π * i.val / n) + φ) else 0 := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp_rw [L_eq hn, mul_assoc, sum_mul]
  rw [← mul_sum, sum_comm]
  have hterm : ∀ l ∈ range (n-1), ∑ j : Fin (2*n), x n l * sin ((l+1:ℝ) * (π * ((i.val:ℝ) - j.val) / n)) * cos (k * (π * j.val / n) + φ)
      = if l + 1 = k then x n l * (n * sin (k * (π * i.val / n) + φ)) else 0 := by
    intro l hl
    have hl := mem_range.mp hl
    have e : ∀ j : Fin (2*n), x n l * sin ((l+1:ℝ) * (π * ((i.val:ℝ) - j.val) / n)) * cos (k * (π * j.val / n) + φ)
        = x n l / 2 * (cos (((k:ℤ) - (l+1:ℕ) : ℤ) * (π * j.val / n) + ((l+1:ℝ) * (π * i.val / n) + φ - π/2))
          + cos (((k:ℤ) + (l+1:ℕ) : ℤ) * (π * j.val / n) + (φ - (l+1:ℝ) * (π * i.val / n) + π/2))) := by
      intro j
      have a1 : (((k:ℤ) - (l+1:ℕ) : ℤ):ℝ) * (π * j.val / n) + ((l+1:ℝ) * (π * i.val / n) + φ - π/2)
          = ((k * (π * j.val / n) + φ) + (l+1:ℝ) * (π * ((i.val:ℝ) - j.val) / n)) - π/2 := by push_cast; ring
      have a2 : (((k:ℤ) + (l+1:ℕ) : ℤ):ℝ) * (π * j.val / n) + (φ - (l+1:ℝ) * (π * i.val / n) + π/2)
          = ((k * (π * j.val / n) + φ) - (l+1:ℝ) * (π * ((i.val:ℝ) - j.val) / n)) + π/2 := by push_cast; ring
      rw [a1, a2, cos_sub_pi_div_two, cos_add_pi_div_two, sin_add, sin_sub]; ring
    rw [sum_congr rfl fun j _ => e j, ← mul_sum, sum_add_distrib]
    have hne : ¬ (2*n:ℤ) ∣ ((k:ℤ) + (l+1:ℕ)) := by
      rintro ⟨r, hr⟩
      have h1 : 0 < r := by by_contra h; have : (2*n:ℤ)*r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega); omega
      have : (2*n:ℤ)*1 ≤ 2*n*r := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    rw [sum_cos_grid hn hne, add_zero]
    split_ifs with h
    · have : ((k:ℤ) - (l+1:ℕ)) = 0 := by omega
      rw [this, sum_cos_zero, cos_sub_pi_div_two, ← h]; push_cast; ring
    · have hne : ¬ (2*n:ℤ) ∣ ((k:ℤ) - (l+1:ℕ)) := by
        rintro ⟨r, hr⟩
        rcases lt_trichotomy r 0 with h1 | h1 | h1
        · have : (2*n:ℤ)*r ≤ 2*n*(-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
          omega
        · rw [h1] at hr; omega
        · have : (2*n:ℤ)*1 ≤ 2*n*r := mul_le_mul_of_nonneg_left (by omega) (by positivity)
          omega
      rw [sum_cos_grid hn hne, mul_zero]
  simp_rw [mul_assoc] at hterm ⊢
  rw [sum_congr rfl hterm]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp
  · obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    simp only [Nat.add_right_cancel_iff, sum_ite_eq', mem_range]
    by_cases h : k + 1 < n
    · rw [if_pos (by omega), if_pos h]; unfold x; push_cast; field_simp
    · rw [if_neg (by omega), if_neg h, mul_zero]

lemma L_skew {n : ℕ} (hn : 1 ≤ n) (i j : Fin (2*n)) : L n j i = - L n i j := by
  rw [L_eq hn, L_eq hn, ← mul_neg, ← sum_neg_distrib]; congr 1; apply sum_congr rfl; intro k _
  rw [← mul_neg, ← sin_neg]; congr 2; ring

/-- `1 - cL` is injective because `L` is skew-symmetric. -/
lemma inj {n : ℕ} (hn : 1 ≤ n) (c : ℝ) : Function.Injective (1 - c • L n).mulVec := by
  rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  intro v hv
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  have h0 : v ⬝ᵥ (L n).mulVec v = 0 := by
    have h1 : v ⬝ᵥ (L n).mulVec v = - (v ⬝ᵥ (L n).mulVec v) := by
      nth_rewrite 1 [Matrix.dotProduct_mulVec, dotProduct_comm]
      rw [← Matrix.mulVec_transpose]
      have : (L n).transpose = - L n := by ext i j; simp [L_skew hn i j]
      rw [this, Matrix.neg_mulVec, dotProduct_neg]
    linarith
  have h2 : v ⬝ᵥ v = 0 := by
    nth_rewrite 2 [hv]; rw [Matrix.smul_mulVec, dotProduct_smul, h0, smul_zero]
  exact dotProduct_self_eq_zero.mp h2

lemma isUnit_det {n : ℕ} (hn : 1 ≤ n) (c : ℝ) : IsUnit (1 - c • L n).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp (inj hn c))

/-- one step of the θ-method for `u' = νLu`: `M = (I - θνL)⁻¹(I + (1-θ)νL)` -/
noncomputable def M (n : ℕ) (θ ν : ℝ) : Matrix (Fin (2*n)) (Fin (2*n)) ℝ :=
  (1 - (θ*ν) • L n)⁻¹ * (1 + ((1-θ)*ν) • L n)

/-- the entry in the first row and last column -/
theorem M_entry {n : ℕ} (hn : 1 ≤ n) (θ ν : ℝ) :
    M n θ ν ⟨0, by omega⟩ ⟨2*n-1, by omega⟩ = -(ν/n) * S n (θ*ν) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set l : Fin (2*n) := ⟨2*n-1, by omega⟩ with hl
  set t := θ*ν with ht
  -- δ i = π (i - l)/n
  let δ : Fin (2*n) → ℝ := fun i => π * ((i.val:ℝ) - l.val)/n
  let q : ℕ → ℝ := fun k => 1 + t^2 * x n k^2
  have hq : ∀ k, q k ≠ 0 := fun k => by simp only [q]; positivity
  -- explicit solution
  let y : Fin (2*n) → ℝ := fun i => (1/(2*n)) * (1 + cos (n * δ i) +
    ∑ k ∈ range (n-1), 2 * ((1 - t*((1-θ)*ν)*x n k^2)/q k * cos ((k+1:ℕ) * δ i) - ν * x n k / q k * sin ((k+1:ℕ) * δ i)))
  -- the unit vector as a cosine sum
  have hunit : ∀ i, (if i = l then (1:ℝ) else 0) = (1/(2*n)) * (1 + cos (n * δ i) + ∑ k ∈ range (n-1), 2 * cos ((k+1:ℕ) * δ i)) := by
    intro i
    have hD : ∑ k ∈ range (n-1), 2 * cos ((k+1:ℕ) * δ i) = 2 * D (n-1) (δ i) := by
      unfold D; rw [mul_sum]; push_cast; rfl
    rw [hD]
    have hcast : ((n-1:ℕ):ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
    split_ifs with h
    · have : δ i = 0 := by simp [δ, h]
      rw [this]; simp only [D, mul_zero, cos_zero, sum_const, card_range, nsmul_eq_mul, hcast]; field_simp; ring
    · have hs := grid_sin_ne hn h
      change sin (δ i / 2) ≠ 0 at hs
      have hDc := D_closed (n-1) (δ i)
      have hsn : sin (n * δ i) = 0 := by
        have : (n:ℝ) * δ i = ((i.val:ℤ) - l.val : ℤ) * π := by simp only [δ]; push_cast; field_simp
        rw [this]; exact sin_int_mul_pi _
      rw [hcast, show ((n:ℝ) - 1)*δ i/2 = n * δ i / 2 - δ i / 2 by ring, show ((n:ℝ) - 1 + 1)*δ i/2 = n * δ i / 2 by ring, sin_sub] at hDc
      have e1 : (n:ℝ) * δ i = 2 * (n * δ i / 2) := by ring
      rw [e1, sin_two_mul] at hsn
      have : 1 + cos (n * δ i) + 2 * D (n-1) (δ i) = 0 := by
        apply mul_left_cancel₀ hs
        rw [e1, cos_two_mul]
        linear_combination 2 * hDc + cos (δ i / 2) * hsn
      rw [this, mul_zero]
  have hLc : ∀ k ≤ n, ∀ φ i, ∑ j, L n i j * cos (k * δ j + φ) = if k < n then -(π * k / n) * sin (k * δ i + φ) else 0 := by
    intro k hk φ i
    have e : ∀ j : Fin (2*n), k * δ j + φ = k * (π * j.val / n) + (φ - k * (π * l.val / n)) := fun j => by simp only [δ]; ring
    simp_rw [e]; exact L_cos hn hk _ i
  have hc : ∀ k ∈ range (n-1), ∀ i, ∑ j, L n i j * cos ((k+1:ℕ) * δ j) = -x n k * sin ((k+1:ℕ) * δ i) := by
    intro k hk i
    have hk := mem_range.mp hk
    have := hLc (k+1) (by omega) 0 i
    rw [if_pos (by omega)] at this
    simp only [add_zero] at this
    rw [this]; unfold x; push_cast; ring
  have hs : ∀ k ∈ range (n-1), ∀ i, ∑ j, L n i j * sin ((k+1:ℕ) * δ j) = x n k * cos ((k+1:ℕ) * δ i) := by
    intro k hk i
    have hk := mem_range.mp hk
    have := hLc (k+1) (by omega) (-(π/2)) i
    rw [if_pos (by omega)] at this
    simp only [← sub_eq_add_neg, cos_sub_pi_div_two, sin_sub_pi_div_two] at this
    rw [this]; unfold x; push_cast; ring
  have h0 : ∀ i, ∑ j, L n i j * 1 = 0 := by
    intro i; have := hLc 0 (by omega) 0 i; simpa using this
  have hnn : ∀ i, ∑ j, L n i j * cos (n * δ j) = 0 := by
    intro i; have := hLc n le_rfl 0 i; simpa using this
  have hLy : ∀ (f g : ℕ → ℝ) (i), ∑ j, L n i j * ((1/(2*n)) * (1 + cos (n * δ j) + ∑ k ∈ range (n-1), 2 * (f k * cos ((k+1:ℕ) * δ j) - g k * sin ((k+1:ℕ) * δ j))))
      = (1/(2*n)) * ∑ k ∈ range (n-1), 2 * (- f k * x n k * sin ((k+1:ℕ) * δ i) - g k * x n k * cos ((k+1:ℕ) * δ i)) := by
    intro f g i
    have e : ∀ j, L n i j * ((1/(2*n)) * (1 + cos (n * δ j) + ∑ k ∈ range (n-1), 2 * (f k * cos ((k+1:ℕ) * δ j) - g k * sin ((k+1:ℕ) * δ j))))
        = (1/(2*n)) * (L n i j * 1 + L n i j * cos (n * δ j) + ∑ k ∈ range (n-1), (2 * f k * (L n i j * cos ((k+1:ℕ) * δ j)) - 2 * g k * (L n i j * sin ((k+1:ℕ) * δ j)))) := by
      intro j
      have : ∑ k ∈ range (n-1), (2 * f k * (L n i j * cos ((k+1:ℕ) * δ j)) - 2 * g k * (L n i j * sin ((k+1:ℕ) * δ j)))
          = L n i j * ∑ k ∈ range (n-1), 2 * (f k * cos ((k+1:ℕ) * δ j) - g k * sin ((k+1:ℕ) * δ j)) := by
        rw [mul_sum]; apply sum_congr rfl; intro k _; ring
      rw [this]; ring
    rw [sum_congr rfl fun j _ => e j, ← mul_sum, sum_add_distrib, sum_add_distrib, h0, hnn, sum_comm]
    congr 1; rw [zero_add, zero_add]
    apply sum_congr rfl; intro k hk
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hc k hk, hs k hk]; ring
  have hy : (1 - t • L n).mulVec y = (1 + ((1-θ)*ν) • L n).mulVec (Pi.single l 1) := by
    have hsing : (Pi.single l (1:ℝ) : Fin (2*n) → ℝ) = fun i => (1/(2*n)) * (1 + cos (n * δ i) + ∑ k ∈ range (n-1), 2 * (1 * cos ((k+1:ℕ) * δ i) - 0 * sin ((k+1:ℕ) * δ i))) := by
      funext i; rw [Pi.single_apply, hunit i]; simp
    rw [hsing, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [hLy (fun _ => 1) (fun _ => 0) i]
    simp only [y]
    rw [hLy (fun k => (1 - t*((1-θ)*ν)*x n k^2)/q k) (fun k => ν * x n k / q k) i]
    suffices key : ∑ k ∈ range (n-1), 2 * ((1 - t*((1-θ)*ν)*x n k^2)/q k * cos ((k+1:ℕ) * δ i) - ν * x n k / q k * sin ((k+1:ℕ) * δ i))
        - t * ∑ k ∈ range (n-1), 2 * (- ((1 - t*((1-θ)*ν)*x n k^2)/q k) * x n k * sin ((k+1:ℕ) * δ i) - ν * x n k / q k * x n k * cos ((k+1:ℕ) * δ i))
        = ∑ k ∈ range (n-1), 2 * (1 * cos ((k+1:ℕ) * δ i) - 0 * sin ((k+1:ℕ) * δ i))
        + ((1-θ)*ν) * ∑ k ∈ range (n-1), 2 * (-1 * x n k * sin ((k+1:ℕ) * δ i) - 0 * x n k * cos ((k+1:ℕ) * δ i)) by
      linear_combination (1/(2*(n:ℝ))) * key
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro k _
    have := hq k
    have e : q k = 1 + t^2 * x n k^2 := rfl
    have e2 : ν = t + (1-θ)*ν := by rw [ht]; ring
    generalize (1-θ)*ν = r at *
    rw [e2]
    field_simp
    rw [e]; ring
  have hM : (M n θ ν).mulVec (Pi.single l 1) = y := by
    rw [M, ← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det hn _), Matrix.one_mulVec]
  have h1 := congrFun hM ⟨0, by omega⟩
  rw [Matrix.mulVec_single_one] at h1
  have h2 : M n θ ν ⟨0, by omega⟩ l = y ⟨0, by omega⟩ := h1
  have h3 := hunit ⟨0, by omega⟩
  rw [ite_eq_right (by rw [hl, Fin.mk.injEq]; omega)] at h3
  rw [h2]
  have : y ⟨0, by omega⟩ = y ⟨0, by omega⟩ - (1/(2*n)) * (1 + cos (n * δ ⟨0, by omega⟩) + ∑ k ∈ range (n-1), 2 * cos ((k+1:ℕ) * δ ⟨0, by omega⟩)) := by
    rw [← h3, sub_zero]
  rw [this]
  simp only [y]
  rw [← mul_sub, add_sub_add_left_eq_sub, ← sum_sub_distrib, S, mul_sum, mul_sum]
  apply sum_congr rfl; intro k hk
  -- δ 0 = π/n - 2π
  have hd : ((k+1:ℕ):ℝ) * δ ⟨0, by omega⟩ = x n k - (k+1:ℕ) * (2*π) := by
    simp only [δ, hl]; unfold x
    have : ((2*n-1:ℕ):ℝ) = 2*n - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; push_cast; field_simp; ring
  rw [hd, cos_sub_nat_mul_two_pi, sin_sub_nat_mul_two_pi]
  have := hq k
  have e : q k = 1 + t^2 * x n k^2 := rfl
  rw [← e]; field_simp; rw [e, ht]; ring

/-- **The conjecture.** For every even `m = 2n ≥ 4`, every `θ` and `ν` with `ν > 0`, `θ ≥ 0`
(in particular `θ ∈ [0,1]`), the entry of `M` in the first row and last column is negative. -/
theorem entry_neg {n : ℕ} (hn : 2 ≤ n) {θ ν : ℝ} (hθ : 0 ≤ θ) (hν : 0 < ν) :
    M n θ ν ⟨0, by omega⟩ ⟨2*n-1, by omega⟩ < 0 := by
  rw [M_entry (by omega)]
  have h1 := S_pos hn (mul_nonneg hθ hν.le)
  have : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : 0 < ν/n := by positivity
  nlinarith

/-- so the scheme does not preserve positivity: some nonnegative vector is mapped to a vector with a negative entry -/
theorem not_positivity_preserving {n : ℕ} (hn : 2 ≤ n) {θ ν : ℝ} (hθ : 0 ≤ θ) (hν : 0 < ν) :
    ∃ u : Fin (2*n) → ℝ, (∀ i, 0 ≤ u i) ∧ ∃ i, (M n θ ν).mulVec u i < 0 := by
  refine ⟨Pi.single ⟨2*n-1, by omega⟩ 1, fun i => ?_, ⟨0, by omega⟩, ?_⟩
  · rw [Pi.single_apply]; split_ifs <;> norm_num
  · rw [Matrix.mulVec_single_one]; exact entry_neg hn hθ hν

end SpectralTheta

#print axioms SpectralTheta.isUnit_det
#print axioms SpectralTheta.entry_neg
#print axioms SpectralTheta.not_positivity_preserving
