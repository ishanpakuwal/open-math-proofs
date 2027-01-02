import Mathlib

/-
Goldberger–Neumann conjecture (Czech Math. J. 54 (2004) 773–780, Conjecture 1.7, i.e.
inequality (1.12) of Conjecture 1.10).
AI-assisted proof (Claude).

Main theorems (namespace GN):
* `goldberger_neumann_conjecture`: A a nonnegative real k×k matrix; the nonzero roots of its
  complex characteristic polynomial, with multiplicity, are 1, x_1, …, x_n (n ≥ 1) with
  |x_i| ≤ 1. Then ∏ |1 - x_i| ≤ Σ (1 - Re x_i).
* `goldberger_neumann_matrix_rho`: the same with spectral radius ρ > 0 in place of 1:
  ∏ |ρ - x_i| ≤ ρ^(n-1) Σ (ρ - Re x_i)   (this is (1.12), with k_paper = n + 1).
* `goldberger_neumann_real`: both sides are real numbers and ∏ (ρ - x_i) ≤ ρ^(n-1) Σ (ρ - x_i).
* `goldberger_neumann_list`: the list form: n ≥ 2 complex numbers with |x_i| ≤ 1 and
  Re(1 + Σ_i x_i^m) ≥ 0 for m = 1, …, n-1 satisfy ∏ |1 - x_i| ≤ Σ (1 - Re x_i).
* `goldberger_neumann_strong`: ∏ |1 - x_i| ≤ (n+1) exp(-(1 - 2/(n+1)) (1 + Σ Re x_i)).
* `trace_pow_eq_sum_roots`: tr(A^m) = Σ λ^m over the roots of the characteristic polynomial.
Proof: a Hermite cosine majorant of ½ log(2 - 2 cos θ) at the (n+1)-th roots of unity,
explicit weights (DFT), weight positivity by an Abel-limit series argument and convexity
of r^k/k, Hermite sign by iterated Rolle, circle to disc by maximum modulus, then
convexity / AM–GM.
-/

namespace GN

section PartA
open Finset Real



/-- `|1-x|^2 ≤ 2(1 - Re x)` on the closed unit disc. -/
lemma normSq_one_sub_le {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖1 - x‖ ^ 2 ≤ 2 * (1 - x.re) := by
  have h1 : ‖1 - x‖ ^ 2 = (1 - x.re) ^ 2 + x.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : x.re ^ 2 + x.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm x ▸ (pow_le_one₀ (norm_nonneg x) hx : ‖x‖ ^ 2 ≤ 1)
    rw [Complex.normSq_apply] at this; nlinarith
  nlinarith

lemma re_le_one {x : ℂ} (hx : ‖x‖ ≤ 1) : x.re ≤ 1 := (Complex.re_le_norm x).trans hx

/-- AM–GM in the form we need. -/
lemma amgm {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∏ i, u i ≤ ((∑ i, u i) / n) ^ n := by
  have hw : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
    simp; field_simp
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ) (fun _ => 1 / (n:ℝ)) u
    (fun _ _ => by positivity) hw (fun i _ => hu i)
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have h3 : ∏ i, u i ^ (1 / (n:ℝ)) = (∏ i, u i) ^ (1 / (n:ℝ)) :=
    (Real.finsetProd_rpow _ _ (fun i _ => hu i) _)
  rw [h3] at h
  have hP : 0 ≤ ∏ i, u i := Finset.prod_nonneg (fun i _ => hu i)
  have hS : (∑ i, 1 / (n:ℝ) * u i) = (∑ i, u i) / n := by
    rw [← Finset.mul_sum]; field_simp
  rw [hS] at h
  calc ∏ i, u i = ((∏ i, u i) ^ (1 / (n:ℝ))) ^ (n:ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP]; field_simp; simp
    _ ≤ ((∑ i, u i) / n) ^ n := by
        apply pow_le_pow_left₀ (by positivity) h

/-- Small-`y` case: `∏‖1-x_i‖ ≤ y` when `2y/n ≤ 1`, `n ≥ 2`. -/
lemma small_case {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hy : 2 * (∑ i, (1 - (x i).re)) ≤ n) :
    ∏ i, ‖1 - x i‖ ≤ ∑ i, (1 - (x i).re) := by
  set y := ∑ i, (1 - (x i).re) with hydef
  have hy0 : 0 ≤ y := Finset.sum_nonneg (fun i _ => by linarith [re_le_one (hx i)])
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set t := 2 * y / n with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hnpos]; exact hy
  have hsq : (∏ i, ‖1 - x i‖) ^ 2 ≤ t ^ n := by
    rw [← Finset.prod_pow]
    calc ∏ i, ‖1 - x i‖ ^ 2 ≤ ∏ i, (2 * (1 - (x i).re)) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => normSq_one_sub_le (hx i))
      _ ≤ ((∑ i, (2 * (1 - (x i).re))) / n) ^ n :=
          amgm (by omega) _ (fun i => by linarith [re_le_one (hx i)])
      _ = t ^ n := by rw [ht, ← Finset.mul_sum]
  have htn : t ^ n ≤ t ^ 2 := pow_le_pow_of_le_one ht0 ht1 hn
  have hP0 : 0 ≤ ∏ i, ‖1 - x i‖ := Finset.prod_nonneg (fun i _ => norm_nonneg _)
  have hPt : ∏ i, ‖1 - x i‖ ≤ t := by
    have := hsq.trans htn
    exact (pow_le_pow_iff_left₀ hP0 ht0 (by norm_num)).mp this
  have : t ≤ y := by
    rw [ht, div_le_iff₀ hnpos]; have : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  linarith


/-- The majorant data for `N = n + 1`: weights `w m` for `1 ≤ m ≤ n - 1`. -/
structure Majorant (n : ℕ) where
  a : ℝ
  w : ℕ → ℝ
  w_nonneg : ∀ m, 0 ≤ w m
  w_one : w 1 = 1 - 2 / ((n:ℝ) + 1)
  const : (n:ℝ) * a + ∑ m ∈ Icc 1 (n - 1), w m = Real.log ((n:ℝ) + 1)
  bound : ∀ x : ℂ, ‖x‖ ≤ 1 →
    ‖1 - x‖ ≤ Real.exp (a - ∑ m ∈ Icc 1 (n - 1), w m * (x ^ m).re)

/-- The stronger bound: `∏‖1-x_i‖ ≤ N exp(-(1-2/N) δ)`, `δ = 1 + Σ Re x_i`. -/
theorem strong_bound {n : ℕ} (hn : 2 ≤ n) (M : Majorant n) (x : Fin n → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1)
    (hs : ∀ m ∈ Icc 1 (n - 1), 0 ≤ 1 + ∑ i, (x i ^ m).re) :
    ∏ i, ‖1 - x i‖ ≤ ((n:ℝ) + 1) *
      Real.exp (-(1 - 2 / ((n:ℝ) + 1)) * (1 + ∑ i, (x i).re)) := by
  have h1 : ∏ i, ‖1 - x i‖ ≤ ∏ i, Real.exp (M.a - ∑ m ∈ Icc 1 (n - 1), M.w m * (x i ^ m).re) :=
    Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => M.bound _ (hx i))
  rw [← Real.exp_sum] at h1
  have hsum : ∑ i, (M.a - ∑ m ∈ Icc 1 (n - 1), M.w m * (x i ^ m).re)
      = n * M.a - ∑ m ∈ Icc 1 (n - 1), M.w m * ∑ i, (x i ^ m).re := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp [Finset.mul_sum]
  rw [hsum] at h1
  have h1mem : 1 ∈ Icc 1 (n - 1) := by simp; omega
  -- bound the weighted sum
  have key : -∑ m ∈ Icc 1 (n - 1), M.w m * ∑ i, (x i ^ m).re
      ≤ ∑ m ∈ Icc 1 (n - 1), M.w m - M.w 1 * (1 + ∑ i, (x i).re) := by
    have hle : ∀ m ∈ Icc 1 (n - 1), -(M.w m * ∑ i, (x i ^ m).re)
        ≤ M.w m - (if m = 1 then M.w 1 * (1 + ∑ i, (x i).re) else 0) := by
      intro m hm
      split_ifs with h
      · subst h; simp; ring_nf; linarith
      · have := hs m hm; nlinarith [M.w_nonneg m]
    have := Finset.sum_le_sum hle
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Icc 1 (n-1)) 1, if_pos h1mem,
      Finset.sum_neg_distrib] at this
    linarith
  have hexp : n * M.a - ∑ m ∈ Icc 1 (n - 1), M.w m * ∑ i, (x i ^ m).re
      ≤ Real.log ((n:ℝ) + 1) - (1 - 2 / ((n:ℝ) + 1)) * (1 + ∑ i, (x i).re) := by
    have := M.const; rw [M.w_one] at key; linarith
  calc ∏ i, ‖1 - x i‖ ≤ _ := h1
    _ ≤ Real.exp (Real.log ((n:ℝ) + 1) - (1 - 2 / ((n:ℝ) + 1)) * (1 + ∑ i, (x i).re)) :=
        Real.exp_le_exp.mpr hexp
    _ = _ := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]; ring_nf

/-- `log(n+1) ≤ n(n-1)/(n+1)` for `n ≥ 3`. -/
lemma log_le {n : ℕ} (hn : 3 ≤ n) :
    Real.log ((n:ℝ) + 1) ≤ (1 - 2 / ((n:ℝ) + 1)) * n := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.log_le_iff_le_exp (by positivity)]
  rcases Nat.lt_or_ge n 4 with h | h
  · have : n = 3 := by omega
    subst this
    norm_num
    -- exp (3/2) ≥ 4
    have e1 := Real.exp_one_gt_d9
    have e2 : (1:ℝ) + 1/2 ≤ Real.exp (1/2) := by
      have := Real.add_one_le_exp (1/2:ℝ); linarith
    have : Real.exp (3/2) = Real.exp 1 * Real.exp (1/2) := by
      rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  · have h4 : (4:ℝ) ≤ n := by exact_mod_cast h
    have hge : (n:ℝ) - 2 ≤ (1 - 2 / ((n:ℝ) + 1)) * n := by
      rw [sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le]
      rw [show (2:ℝ) * n / (n + 1) = 2 - 2 / (n+1) by field_simp; ring]
      have : 0 < 2 / ((n:ℝ) + 1) := by positivity
      linarith
    have q := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ n - 2 by linarith)
    have : (n:ℝ) + 1 ≤ 1 + (n - 2) + (n - 2) ^ 2 / 2 := by nlinarith
    linarith [Real.exp_le_exp.mpr hge]

/-- The case of two numbers. -/
lemma two_case (x : Fin 2 → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∏ i, ‖1 - x i‖ ≤ ∑ i, (1 - (x i).re) := by
  simp only [Fin.prod_univ_two, Fin.sum_univ_two]
  have a0 := normSq_one_sub_le (hx 0)
  have a1 := normSq_one_sub_le (hx 1)
  nlinarith [sq_nonneg (‖1 - x 0‖ - ‖1 - x 1‖)]

/-- **Goldberger–Neumann, Conjecture 1.7** for lists (norm form): if `|x_i| ≤ 1` and
`1 + Σ Re x_i^m ≥ 0` for `1 ≤ m ≤ n - 1`, then `∏‖1-x_i‖ ≤ Σ (1 - Re x_i)`. -/
theorem gn_list {n : ℕ} (hn : 2 ≤ n) (M : Majorant n) (x : Fin n → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1)
    (hs : ∀ m ∈ Icc 1 (n - 1), 0 ≤ 1 + ∑ i, (x i ^ m).re) :
    ∏ i, ‖1 - x i‖ ≤ ∑ i, (1 - (x i).re) := by
  rcases Nat.lt_or_ge n 3 with hn2 | hn3
  · have : n = 2 := by omega
    subst this
    exact two_case x hx
  set y := ∑ i, (1 - (x i).re) with hy
  by_cases hsmall : 2 * y ≤ n
  · exact small_case hn x hx hsmall
  push_neg at hsmall
  have hδ0 : 0 ≤ 1 + ∑ i, (x i).re := by
    have := hs 1 (by simp; omega); simpa using this
  have hyδ : y = ((n:ℝ) + 1) - (1 + ∑ i, (x i).re) := by
    rw [hy, Finset.sum_sub_distrib]; simp; ring
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn3
  set δ := 1 + ∑ i, (x i).re with hδ
  have hδn : δ ≤ n := by
    have : (1:ℝ) ≤ y := by linarith
    linarith
  set c := 1 - 2 / ((n:ℝ) + 1) with hc
  have hsb := strong_bound hn M x hx hs
  rw [← hδ] at hsb
  -- convexity: exp(-c δ) ≤ (1 - δ/n) + (δ/n) exp(-c n)
  have hnpos : (0:ℝ) < n := by linarith
  set l := δ / n with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hnpos]; exact hδn
  have hconv : Real.exp (-c * δ) ≤ (1 - l) * Real.exp 0 + l * Real.exp (-c * n) := by
    have := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-c * n))
      (by linarith : 0 ≤ 1 - l) hl0 (by ring)
    simp only [smul_eq_mul] at this
    convert this using 2
    rw [hl]; field_simp; ring
  have hlog := log_le hn3
  have hen : Real.exp (-c * n) ≤ 1 / ((n:ℝ) + 1) := by
    rw [show -c * n = -(c * n) by ring, Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    rw [← Real.exp_log (show (0:ℝ) < n + 1 by positivity)]
    exact Real.exp_le_exp.mpr (by rw [hc]; linarith)
  have : ((n:ℝ) + 1) * Real.exp (-c * δ) ≤ y := by
    rw [Real.exp_zero] at hconv
    have h2 : ((n:ℝ) + 1) * Real.exp (-c * δ) ≤ ((n:ℝ) + 1) * ((1 - l) + l * (1 / ((n:ℝ) + 1))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have h3 : ((n:ℝ) + 1) * ((1 - l) + l * (1 / ((n:ℝ) + 1))) ≤ y := by
      rw [hyδ, hl]; field_simp
      nlinarith
    linarith
  have : -(1 - 2 / ((n:ℝ) + 1)) * δ = -c * δ := by rw [hc]
  rw [this] at hsb
  linarith


/-- Maximum modulus: a bound on the unit circle extends to the closed disc. -/
theorem disc_of_circle (N : ℕ) (a : ℝ) (w : ℕ → ℝ)
    (hc : ∀ x : ℂ, ‖x‖ = 1 → ‖1 - x‖ ≤ Real.exp (a - ∑ m ∈ Icc 1 N, w m * (x ^ m).re)) :
    ∀ x : ℂ, ‖x‖ ≤ 1 → ‖1 - x‖ ≤ Real.exp (a - ∑ m ∈ Icc 1 N, w m * (x ^ m).re) := by
  set g : ℂ → ℂ := fun z => (1 - z) * Complex.exp (∑ m ∈ Icc 1 N, (w m : ℂ) * z ^ m - a) with hg
  have hre : ∀ z : ℂ, (∑ m ∈ Icc 1 N, (w m : ℂ) * z ^ m - a).re
      = ∑ m ∈ Icc 1 N, w m * (z ^ m).re - a := by
    intro z; simp [Complex.re_sum, Complex.re_ofReal_mul]
  have hnorm : ∀ z, ‖g z‖ = ‖1 - z‖ * Real.exp (∑ m ∈ Icc 1 N, w m * (z ^ m).re - a) := by
    intro z; rw [hg]; simp only; rw [norm_mul, Complex.norm_exp, hre]
  have hd : Differentiable ℂ g := by
    rw [hg]; fun_prop
  have hfr : ∀ z ∈ frontier (Metric.ball (0:ℂ) 1), ‖g z‖ ≤ 1 := by
    intro z hz
    rw [frontier_ball (0:ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hz
    rw [hnorm]
    have := hc z hz
    have hpos := Real.exp_pos (∑ m ∈ Icc 1 N, w m * (z ^ m).re - a)
    calc ‖1 - z‖ * Real.exp (∑ m ∈ Icc 1 N, w m * (z ^ m).re - a)
        ≤ Real.exp (a - ∑ m ∈ Icc 1 N, w m * (z ^ m).re) *
            Real.exp (∑ m ∈ Icc 1 N, w m * (z ^ m).re - a) :=
          mul_le_mul_of_nonneg_right this hpos.le
      _ = 1 := by rw [← Real.exp_add]; simp
  intro x hx
  have hxc : x ∈ closure (Metric.ball (0:ℂ) 1) := by
    rw [closure_ball (0:ℂ) one_ne_zero]; simpa using hx
  have := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hd.diffContOnCl hfr hxc
  rw [hnorm] at this
  have hpos := Real.exp_pos (∑ m ∈ Icc 1 N, w m * (x ^ m).re - a)
  have h2 : Real.exp (a - ∑ m ∈ Icc 1 N, w m * (x ^ m).re) *
      Real.exp (∑ m ∈ Icc 1 N, w m * (x ^ m).re - a) = 1 := by rw [← Real.exp_add]; simp
  nlinarith


end PartA

section PartH
open Finset Real Set



/-- Rolle counting: `s` zeros of `g` give `card s - 1` zeros of `g'`, each strictly between
two elements of `s` (so not in `s`). -/
lemma rolle_count (g g' : ℝ → ℝ) (U : Set ℝ) (hU : ∀ x ∈ U, HasDerivAt g (g' x) x)
    (hUc : ∀ a ∈ U, ∀ b ∈ U, Icc a b ⊆ U) :
    ∀ s : Finset ℝ, (∀ x ∈ s, x ∈ U) → (∀ x ∈ s, g x = 0) →
      ∃ t : Finset ℝ, t.card + 1 ≥ s.card ∧ (∀ y ∈ t, g' y = 0) ∧
        (∀ y ∈ t, ∃ x ∈ s, ∃ z ∈ s, x < y ∧ y < z) ∧ Disjoint t s := by
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro _ _; exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | insert a s hlt ih =>
    intro hU' hz
    obtain ⟨t, htc, htz, htb, htd⟩ := ih (fun x hx => hU' x (mem_insert_of_mem hx))
      (fun x hx => hz x (mem_insert_of_mem hx))
    have haU : a ∈ U := hU' a (mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      exact ⟨∅, by simp, by simp, by simp, by simp⟩
    obtain ⟨b, hbs, hbmax⟩ : ∃ b ∈ s, ∀ x ∈ s, x ≤ b := ⟨s.max' hs, s.max'_mem hs,
      fun x hx => s.le_max' x hx⟩
    have hba : b < a := hlt b hbs
    have hbU : b ∈ U := hU' b (mem_insert_of_mem hbs)
    have hsub : Icc b a ⊆ U := hUc b hbU a haU
    obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero hba
      (fun x hx => (hU x (hsub hx)).continuousAt.continuousWithinAt)
      (by rw [hz b (mem_insert_of_mem hbs), hz a (mem_insert_self a s)])
      (fun x hx => hU x (hsub (Ioo_subset_Icc_self hx)))
    have hξt : ξ ∉ t := by
      intro h
      obtain ⟨x, hx, z, hzs, _, hz'⟩ := htb ξ h
      have := hbmax z hzs; linarith [hξ.1]
    refine ⟨insert ξ t, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hξt, card_insert_of_notMem (fun h => by
        have := hlt a h; linarith)]; omega
    · intro y hy; rcases mem_insert.mp hy with h | h
      · rw [h]; exact hξ0
      · exact htz y h
    · intro y hy
      rcases mem_insert.mp hy with h | h
      · exact ⟨b, mem_insert_of_mem hbs, a, mem_insert_self a s, h ▸ hξ.1, h ▸ hξ.2⟩
      · obtain ⟨x, hx, z, hzs, h1, h2⟩ := htb y h
        exact ⟨x, mem_insert_of_mem hx, z, mem_insert_of_mem hzs, h1, h2⟩
    · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      refine ⟨?_, ?_, htd⟩
      · intro h
        rcases mem_insert.mp h with h | h
        · linarith [hξ.2]
        · have := hbmax ξ h; linarith [hξ.1]
      · intro ha
        obtain ⟨x, hx, z, hzs, _, hz'⟩ := htb a ha
        have := hbmax z hzs; linarith

/-- Iterated Rolle: if `g 0` has `j + 1` zeros in an interval-closed set `U` on which
each `g k` has derivative `g (k+1)`, then `g j` has a zero in `U`. -/
lemma rolle_iter (g : ℕ → ℝ → ℝ) (U : Set ℝ)
    (hU : ∀ k, ∀ x ∈ U, HasDerivAt (g k) (g (k + 1) x) x)
    (hUc : ∀ a ∈ U, ∀ b ∈ U, Icc a b ⊆ U) :
    ∀ j k, ∀ s : Finset ℝ, j + 1 ≤ s.card → (∀ x ∈ s, x ∈ U) → (∀ x ∈ s, g k x = 0) →
      ∃ ξ ∈ U, g (k + j) ξ = 0 := by
  intro j
  induction j with
  | zero =>
    intro k s hs hsU hsz
    have hpos : 0 < s.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, hsU x hx, by simpa using hsz x hx⟩
  | succ j ih =>
    intro k s hs hsU hsz
    obtain ⟨t, htc, htz, htb, -⟩ := rolle_count (g k) (g (k+1)) U (hU k) hUc s hsU hsz
    have htU : ∀ y ∈ t, y ∈ U := by
      intro y hy
      obtain ⟨x, hx, z, hz, h1, h2⟩ := htb y hy
      exact hUc x (hsU x hx) z (hsU z hz) ⟨h1.le, h2.le⟩
    obtain ⟨ξ, hξU, hξ⟩ := ih (k + 1) t (by omega) htU htz
    exact ⟨ξ, hξU, by rw [show k + (j + 1) = k + 1 + j by omega]; exact hξ⟩

/-- `f 0 c = ½ log(2-2c)` and its derivatives `f (k+1) c = -k!/(2(1-c)^(k+1))`. -/
noncomputable def fs : ℕ → ℝ → ℝ
  | 0 => fun c => (1/2) * Real.log (2 - 2 * c)
  | k + 1 => fun c => -(k.factorial : ℝ) / (2 * (1 - c) ^ (k + 1))

lemma fs_hasDerivAt (k : ℕ) {c : ℝ} (hc : c < 1) : HasDerivAt (fs k) (fs (k+1) c) c := by
  have h1 : (0:ℝ) < 1 - c := by linarith
  cases k with
  | zero =>
    have h2 : (2:ℝ) - 2 * c ≠ 0 := by linarith
    have hlin : HasDerivAt (fun y : ℝ => 2 - 2 * y) (-2) c := by
      simpa using ((hasDerivAt_id c).const_mul (2:ℝ)).const_sub (2:ℝ)
    have := (hlin.log h2).const_mul (1/2 : ℝ)
    convert this using 1
    · funext y; simp [fs]
    · have e : fs 1 c = -1 / (2 * (1 - c)) := by simp [fs]
      rw [e]; field_simp
  | succ k =>
    have h3 : (1 - c) ^ (k+1) ≠ 0 := pow_ne_zero _ h1.ne'
    have hu : HasDerivAt (fun x : ℝ => (1 - x) ^ (k+1)) (((k+1 : ℕ) : ℝ) * (1 - c) ^ k * (-1)) c := by
      have := (hasDerivAt_pow (k+1) (1 - c)).comp c ((hasDerivAt_const c (1:ℝ)).sub (hasDerivAt_id c))
      convert this using 1
      · funext x; simp [Function.comp]
      · simp
    have := (hu.inv h3).const_mul (-(k.factorial : ℝ) / 2)
    convert this using 1
    · funext x; simp only [fs, Pi.inv_apply]; field_simp
    · simp only [fs]; rw [Nat.factorial_succ]; push_cast; field_simp; ring

open Polynomial in
/-- **Hermite sign argument.** A polynomial of degree `< n` that agrees with
`½ log(2-2c)` at the nodes `D ∪ S`, and also in derivative at the double nodes `D`,
with `2|D| + |S| = n` and `S ⊆ {-1}`, lies above `½ log(2-2c)` on `[-1, 1)`. -/
theorem hermite_sign (n : ℕ) (hn : 1 ≤ n) (P : ℝ[X]) (hP : P.natDegree < n)
    (D S : Finset ℝ) (hDS : Disjoint D S) (hcard : 2 * D.card + S.card = n)
    (hD : ∀ x ∈ D, x < 1) (hS : ∀ x ∈ S, x = -1)
    (hval : ∀ x ∈ D ∪ S, P.eval x = fs 0 x)
    (hder : ∀ x ∈ D, P.derivative.eval x = fs 1 x) :
    ∀ c, -1 ≤ c → c < 1 → fs 0 c ≤ P.eval c := by
  intro c hc1 hc2
  by_contra hneg
  push_neg at hneg
  set W : ℝ[X] := (∏ x ∈ D, (X - C x) ^ 2) * ∏ x ∈ S, (X - C x) with hW
  have hcn : c ∉ D ∪ S := fun h => by have := hval c h; linarith
  have hcD : c ∉ D := fun h => hcn (mem_union_left _ h)
  have hcS : c ∉ S := fun h => hcn (mem_union_right _ h)
  have hWmonic : W.Monic :=
    (monic_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow 2)).mul
      (monic_prod_of_monic _ _ (fun x _ => monic_X_sub_C x))
  have hWdeg : W.natDegree = n := by
    rw [hW, (monic_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow 2)).natDegree_mul
      (monic_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)),
      natDegree_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow 2),
      natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)]
    simp [natDegree_pow]; rw [← hcard]; ring
  have hWpos : 0 < W.eval c := by
    rw [hW, eval_mul, eval_prod, eval_prod]
    apply mul_pos
    · apply Finset.prod_pos; intro x hx
      simp only [eval_pow, eval_sub, eval_X, eval_C]
      have : c - x ≠ 0 := sub_ne_zero.mpr (fun h => hcD (h ▸ hx))
      positivity
    · apply Finset.prod_pos; intro x hx
      simp only [eval_sub, eval_X, eval_C]
      have hx1 := hS x hx
      have : c ≠ x := fun h => hcS (h ▸ hx)
      rw [hx1] at this ⊢
      have : -1 < c := lt_of_le_of_ne hc1 (Ne.symm this)
      linarith
  have hWz : ∀ x ∈ D ∪ S, W.eval x = 0 := by
    intro x hx
    rw [hW, eval_mul, eval_prod, eval_prod]
    rcases mem_union.mp hx with h | h
    · rw [Finset.prod_eq_zero h (by simp)]; ring
    · rw [Finset.prod_eq_zero h (by simp) (f := fun y => eval x (X - C y))]; ring
  have hW'z : ∀ x ∈ D, W.derivative.eval x = 0 := by
    intro x hx
    rw [hW, ← Finset.mul_prod_erase D _ hx]
    simp [derivative_mul, derivative_pow]
  have hWn : derivative^[n] W = C (n.factorial : ℝ) := by
    have h0 : (derivative^[n] W).natDegree = 0 := by
      have := natDegree_iterate_derivative W n
      omega
    rw [eq_C_of_natDegree_eq_zero h0, coeff_iterate_derivative]
    simp only [zero_add, Nat.descFactorial_self]
    rw [← hWdeg, hWmonic.coeff_natDegree]; simp
  have hPn : derivative^[n] P = 0 := iterate_derivative_eq_zero hP
  set lam := (P.eval c - fs 0 c) / W.eval c with hlam_def
  have hlam : lam < 0 := div_neg_of_neg_of_pos (by linarith) hWpos
  set g : ℕ → ℝ → ℝ := fun k y =>
    (derivative^[k] P).eval y - fs k y - lam * (derivative^[k] W).eval y with hg_def
  have hg : ∀ k, ∀ y ∈ Set.Iio (1:ℝ), HasDerivAt (g k) (g (k+1) y) y := by
    intro k y hy
    have h1 := Polynomial.hasDerivAt (derivative^[k] P) y
    have h2 := Polynomial.hasDerivAt (derivative^[k] W) y
    have h3 := fs_hasDerivAt k (Set.mem_Iio.mp hy)
    have := (h1.sub h3).sub (h2.const_mul lam)
    convert this using 1
    simp only [hg_def, Function.iterate_succ_apply']
  have hUc : ∀ a ∈ Set.Iio (1:ℝ), ∀ b ∈ Set.Iio (1:ℝ), Set.Icc a b ⊆ Set.Iio 1 :=
    fun a _ b hb x hx => lt_of_le_of_lt hx.2 hb
  have hnodesU : ∀ x ∈ D ∪ S, x < 1 := by
    intro x hx; rcases mem_union.mp hx with h | h
    · exact hD x h
    · rw [hS x h]; norm_num
  set s0 := insert c (D ∪ S) with hs0
  have hs0U : ∀ x ∈ s0, x ∈ Set.Iio (1:ℝ) := by
    intro x hx; rcases mem_insert.mp hx with h | h
    · rw [h]; exact hc2
    · exact hnodesU x h
  have hs0z : ∀ x ∈ s0, g 0 x = 0 := by
    intro x hx
    simp only [hg_def, Function.iterate_zero, id]
    rcases mem_insert.mp hx with h | h
    · rw [h, hlam_def]; field_simp; ring
    · rw [hval x h, hWz x h]; ring
  obtain ⟨t, htc, htz, htb, htd⟩ := rolle_count (g 0) (g 1) (Set.Iio 1) (hg 0) hUc s0 hs0U hs0z
  have htD : Disjoint t D :=
    htd.mono_right (fun x hx => mem_insert_of_mem (mem_union_left _ hx))
  have hs0c : s0.card = D.card + S.card + 1 := by
    rw [hs0, card_insert_of_notMem hcn, card_union_of_disjoint hDS]
  set s1 := t ∪ D with hs1
  have hs1c : n ≤ s1.card := by
    rw [hs1, card_union_of_disjoint htD]; omega
  have hs1U : ∀ x ∈ s1, x ∈ Set.Iio (1:ℝ) := by
    intro x hx; rcases mem_union.mp hx with h | h
    · obtain ⟨a, ha, b, hb, h1, h2⟩ := htb x h
      exact lt_trans h2 (hs0U b hb)
    · exact hD x h
  have hs1z : ∀ x ∈ s1, g 1 x = 0 := by
    intro x hx; rcases mem_union.mp hx with h | h
    · exact htz x h
    · simp only [hg_def, Function.iterate_one]
      rw [hder x h, hW'z x h]; ring
  obtain ⟨ξ, hξU, hξ⟩ := rolle_iter g (Set.Iio 1) hg hUc (n - 1) 1 s1 (by omega) hs1U hs1z
  rw [show 1 + (n - 1) = n by omega] at hξ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [hg_def, hPn, hWn, eval_zero, eval_C, fs] at hξ
  have hξ1 : 0 < 1 - ξ := by have := Set.mem_Iio.mp hξU; linarith
  have : 0 < (m.factorial : ℝ) / (2 * (1 - ξ) ^ (m + 1)) := by positivity
  have : 0 < -lam * ((m+1).factorial : ℝ) := by
    have : (0:ℝ) < (m+1).factorial := by exact_mod_cast Nat.factorial_pos _
    nlinarith
  have e : (0:ℝ) - -(m.factorial : ℝ) / (2 * (1 - ξ) ^ (m + 1)) - lam * ((m+1).factorial : ℝ)
      = (m.factorial : ℝ) / (2 * (1 - ξ) ^ (m + 1)) + -lam * ((m+1).factorial : ℝ) := by ring
  linarith


end PartH

section PartT
open Finset Real



/-- `ζ = exp(2πi p / N)`. -/
noncomputable def zeta (N : ℕ) (p : ℤ) : ℂ := Complex.exp (2 * π * Complex.I * p / N)

lemma zeta_pow_N {N : ℕ} (hN : 0 < N) (p : ℤ) : zeta N p ^ N = 1 := by
  rw [zeta, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨p, ?_⟩
  have : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

lemma zeta_eq_one_iff {N : ℕ} (hN : 0 < N) (p : ℤ) : zeta N p = 1 ↔ (N:ℤ) ∣ p := by
  have hp := Complex.isPrimitiveRoot_exp N hN.ne'
  have : zeta N p = Complex.exp (2 * π * Complex.I / N) ^ p := by
    rw [zeta, ← Complex.exp_int_mul]; congr 1; ring
  rw [this, hp.zpow_eq_one_iff_dvd]

lemma zeta_pow (N : ℕ) (p : ℤ) (k : ℕ) :
    zeta N p ^ k = Complex.exp (((2 * π * k * p / N : ℝ)) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma geom_zeta {N : ℕ} (hN : 0 < N) (p : ℤ) :
    ∑ k ∈ range N, zeta N p ^ k = if (N:ℤ) ∣ p then (N:ℂ) else 0 := by
  split_ifs with h
  · rw [(zeta_eq_one_iff hN p).mpr h]; simp
  · have hne : zeta N p ≠ 1 := fun e => h ((zeta_eq_one_iff hN p).mp e)
    rw [geom_sum_eq hne, zeta_pow_N hN]; simp

lemma cos_sum {N : ℕ} (hN : 0 < N) (p : ℤ) :
    ∑ k ∈ range N, Real.cos (2 * π * k * p / N) = if (N:ℤ) ∣ p then (N:ℝ) else 0 := by
  have h := congrArg Complex.re (geom_zeta hN p)
  simp only [zeta_pow, Complex.re_sum, Complex.exp_ofReal_mul_I_re] at h
  rw [h]; split_ifs <;> simp

lemma sin_sum {N : ℕ} (hN : 0 < N) (p : ℤ) :
    ∑ k ∈ range N, Real.sin (2 * π * k * p / N) = 0 := by
  have h := congrArg Complex.im (geom_zeta hN p)
  simp only [zeta_pow, Complex.im_sum, Complex.exp_ofReal_mul_I_im] at h
  rw [h]; split_ifs <;> simp

/-- product to sum, orthogonality -/
lemma cc_sum {N : ℕ} (hN : 0 < N) (k m : ℤ) :
    ∑ j ∈ range N, Real.cos (2 * π * j * k / N) * Real.cos (2 * π * j * m / N)
      = (N / 2) * ((if (N:ℤ) ∣ k + m then 1 else 0) + (if (N:ℤ) ∣ k - m then 1 else 0)) := by
  have h : ∀ j : ℕ, Real.cos (2 * π * j * k / N) * Real.cos (2 * π * j * m / N)
      = (Real.cos (2 * π * j * ((k + m : ℤ) : ℝ) / N) + Real.cos (2 * π * j * ((k - m : ℤ) : ℝ) / N)) / 2 := by
    intro j
    push_cast
    rw [show 2 * π * j * (k + m) / N = 2 * π * j * k / N + 2 * π * j * m / N by ring,
      show 2 * π * j * (k - m) / N = 2 * π * j * k / N - 2 * π * j * m / N by ring,
      Real.cos_add, Real.cos_sub]; ring
  simp_rw [h, ← Finset.sum_div, Finset.sum_add_distrib, cos_sum hN]
  split_ifs <;> ring

lemma dvd_add_iff' {N j m : ℕ} (hj : j < N) (hm1 : 1 ≤ m) (hm2 : m < N) :
    (N:ℤ) ∣ (j:ℤ) + m ↔ j = N - m := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 : 0 < c := by
      by_contra h; push_neg at h
      have : (N:ℤ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      omega
    have h2 : c < 2 := by
      by_contra h; push_neg at h
      have : (N:ℤ) * 2 ≤ N * c := mul_le_mul_of_nonneg_left h (by positivity)
      omega
    have : c = 1 := by omega
    subst this; omega
  · intro h; exact ⟨1, by subst h; push_cast [Nat.cast_sub hm2.le]; ring⟩

lemma dvd_sub_iff' {N j m : ℕ} (hj : j < N) (hm2 : m < N) :
    (N:ℤ) ∣ (j:ℤ) - m ↔ j = m := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 : -1 < c := by
      by_contra h; push_neg at h
      have : (N:ℤ) * c ≤ N * (-1) := mul_le_mul_of_nonneg_left h (by positivity)
      omega
    have h2 : c < 1 := by
      by_contra h; push_neg at h
      have : (N:ℤ) * 1 ≤ N * c := mul_le_mul_of_nonneg_left h (by positivity)
      omega
    have : c = 0 := by omega
    subst this; omega
  · intro h; exact ⟨0, by subst h; ring⟩

section Weights
variable (N : ℕ)

noncomputable def fv (j : ℕ) : ℝ := (1/2) * Real.log (2 - 2 * Real.cos (2 * π * j / N))
noncomputable def F (m : ℕ) : ℝ := ∑ j ∈ range N, fv N j * Real.cos (2 * π * j * m / N)
noncomputable def CC : ℝ := 1 - 2 / N + 2 * F N 1 / N
noncomputable def S (m : ℕ) : ℝ := CC N - (2 / N) * F N m
noncomputable def w (m : ℕ) : ℝ := ((N - m) * S N m + 1 - 2 * m / N) / N
noncomputable def aa : ℝ := Real.log N / N - CC N / 2

variable {N}

lemma fv_zero : fv N 0 = 0 := by simp [fv]

lemma cos_refl (hN : 0 < N) (j m : ℕ) (hm : m ≤ N) :
    Real.cos (2 * π * j * ((N - m : ℕ) : ℝ) / N) = Real.cos (2 * π * j * m / N) := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Nat.cast_sub hm, show 2 * π * j * ((N:ℝ) - m) / N = (j:ℕ) * (2 * π) - 2 * π * j * m / N by
    field_simp, Real.cos_sub]
  simp [Real.cos_nat_mul_two_pi, show Real.sin ((j:ℝ) * (2 * π)) = 0 by
    rw [show (j:ℝ) * (2 * π) = ((2 * j : ℕ) : ℝ) * π by push_cast; ring]; exact Real.sin_nat_mul_pi _]

lemma sin_refl (hN : 0 < N) (j m : ℕ) (hm : m ≤ N) :
    Real.sin (2 * π * j * ((N - m : ℕ) : ℝ) / N) = - Real.sin (2 * π * j * m / N) := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Nat.cast_sub hm, show 2 * π * j * ((N:ℝ) - m) / N = (j:ℕ) * (2 * π) - 2 * π * j * m / N by
    field_simp, Real.sin_sub]
  simp [Real.cos_nat_mul_two_pi, show Real.sin ((j:ℝ) * (2 * π)) = 0 by
    rw [show (j:ℝ) * (2 * π) = ((2 * j : ℕ) : ℝ) * π by push_cast; ring]; exact Real.sin_nat_mul_pi _]

lemma fv_refl (hN : 0 < N) (k : ℕ) (hk : k ≤ N) : fv N (N - k) = fv N k := by
  unfold fv
  have := cos_refl hN 1 k hk
  simp only [Nat.cast_one, mul_one] at this
  rw [this]

lemma F_refl (hN : 0 < N) (m : ℕ) (hm : m ≤ N) : F N (N - m) = F N m := by
  unfold F; refine Finset.sum_congr rfl fun j _ => ?_
  rw [cos_refl hN j m hm]

lemma S_refl (hN : 0 < N) (m : ℕ) (hm : m ≤ N) : S N (N - m) = S N m := by
  unfold S; rw [F_refl hN m hm]

lemma pair_sum (g : ℕ → ℝ) : ∑ m ∈ Ico 1 N, g m = ∑ m ∈ Ico 1 N, g (N - m) := by
  refine Finset.sum_nbij' (fun m => N - m) (fun m => N - m) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [mem_coe, mem_Ico] at ha ⊢; omega
  · intro a ha; simp only [mem_coe, mem_Ico] at ha ⊢; omega
  · intro a ha; simp only [mem_coe, mem_Ico] at ha; omega
  · intro a ha; simp only [mem_coe, mem_Ico] at ha; omega
  · intro a ha; simp only [mem_Ico] at ha; congr 1; omega

lemma w_add (hN : 0 < N) (m : ℕ) (hm : m ≤ N) : w N m + w N (N - m) = S N m := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold w; rw [S_refl hN m hm, Nat.cast_sub hm]; field_simp; ring

lemma S_one (hN : 0 < N) : S N 1 = 1 - 2 / N := by unfold S CC; ring

lemma w_one (hN : 0 < N) : w N 1 = 1 - 2 / N := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold w; rw [S_one hN]; push_cast; field_simp; ring

lemma w_last (hN : 1 < N) : w N (N - 1) = 0 := by
  have hN' : (N:ℝ) ≠ 0 := by positivity
  unfold w; rw [S_refl (by omega) 1 (by omega), S_one (by omega), Nat.cast_sub (by omega)]
  push_cast; field_simp; ring

lemma sum_fv (hN : 0 < N) : ∑ j ∈ range N, fv N j = Real.log N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hp := Complex.isPrimitiveRoot_exp (n+1) (by omega)
  have hprod := hp.prod_one_sub_pow_eq_order
  rw [Finset.sum_range_succ', fv_zero, add_zero]
  have key : ∀ k : ℕ, fv (n+1) (k+1) = Real.log ‖1 - Complex.exp (2 * π * Complex.I / (n+1:ℕ)) ^ (k+1)‖ := by
    intro k
    have e : Complex.exp (2 * π * Complex.I / (n+1:ℕ)) ^ (k+1)
        = Complex.exp (((2 * π * (k+1:ℕ) / (n+1:ℕ) : ℝ)) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [e, fv]
    set t : ℝ := 2 * π * (k+1:ℕ) / (n+1:ℕ)
    have hn : ‖1 - Complex.exp (t * Complex.I)‖ ^ 2 = 2 - 2 * Real.cos t := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [← hn, Real.log_pow]; push_cast; ring
  simp_rw [key]
  rw [← Real.log_prod]
  · congr 1
    rw [← Complex.norm_prod, hprod]; push_cast
    rw [show ((n:ℂ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, Complex.norm_real]
    simp; positivity
  · intro k hk
    rw [norm_ne_zero_iff, sub_ne_zero]
    intro h
    have := hp.pow_eq_one_iff_dvd (k+1)
    rw [← h] at this
    have := this.mp rfl
    simp at hk
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)

lemma sum_cos_k (hN : 0 < N) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < N) :
    ∑ m ∈ range N, Real.cos (2 * π * k * m / N) = 0 := by
  have := cos_sum hN (k:ℤ)
  have hnd : ¬ (N:ℤ) ∣ (k:ℤ) := by
    rw [show (k:ℤ) = (k:ℤ) - ((0:ℕ):ℤ) by simp, dvd_sub_iff' hk2 (by omega)]; omega
  rw [if_neg hnd] at this
  rw [← this]; refine Finset.sum_congr rfl fun m _ => ?_; push_cast; ring_nf

lemma sumF_cos (hN : 0 < N) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < N) :
    ∑ m ∈ range N, F N m * Real.cos (2 * π * k * m / N) = N * fv N k := by
  unfold F
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ j ∈ range N, ∑ m ∈ range N, fv N j * Real.cos (2 * π * j * m / N) * Real.cos (2 * π * k * m / N)
      = fv N j * ((N / 2) * ((if (N:ℤ) ∣ (j:ℤ) + (k:ℤ) then 1 else 0) + (if (N:ℤ) ∣ (j:ℤ) - (k:ℤ) then 1 else 0))) := by
    intro j _
    rw [← cc_sum hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Int.cast_natCast, Int.cast_natCast,
      show 2 * π * (m:ℝ) * j / N = 2 * π * j * m / N by ring,
      show 2 * π * (m:ℝ) * k / N = 2 * π * k * m / N by ring]; ring
  rw [Finset.sum_congr rfl this]
  have e1 : ∀ j ∈ range N, ((if (N:ℤ) ∣ (j:ℤ) + (k:ℤ) then (1:ℝ) else 0) + (if (N:ℤ) ∣ (j:ℤ) - (k:ℤ) then 1 else 0))
      = (if j = N - k then 1 else 0) + (if j = k then 1 else 0) := by
    intro j hj; rw [mem_range] at hj
    simp only [dvd_add_iff' hj hk1 hk2, dvd_sub_iff' hj hk2]
  rw [Finset.sum_congr rfl (fun j hj => by rw [e1 j hj])]
  simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    mem_range]
  rw [if_pos (by omega), if_pos hk2, fv_refl hN k hk2.le]; ring

lemma sumF (hN : 0 < N) : ∑ m ∈ range N, F N m = 0 := by
  unfold F
  rw [Finset.sum_comm]
  have : ∀ j ∈ range N, ∑ m ∈ range N, fv N j * Real.cos (2 * π * j * m / N)
      = fv N j * (if (N:ℤ) ∣ (j:ℤ) then (N:ℝ) else 0) := by
    intro j _
    rw [← cos_sum hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Int.cast_natCast, show 2 * π * (m:ℝ) * j / N = 2 * π * j * m / N by ring]
  rw [Finset.sum_congr rfl this]
  apply Finset.sum_eq_zero
  intro j hj; rw [mem_range] at hj
  split_ifs with h
  · rw [show (j:ℤ) = (j:ℤ) - ((0:ℕ):ℤ) by simp, dvd_sub_iff' hj hN] at h
    subst h; simp [fv_zero]
  · simp

lemma F_zero (hN : 0 < N) : F N 0 = Real.log N := by
  unfold F; simp [sum_fv hN]

lemma range_split (g : ℕ → ℝ) (hN : 0 < N) : ∑ m ∈ range N, g m = g 0 + ∑ m ∈ Ico 1 N, g m := by
  rw [range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]

/-- Value interpolation at every nontrivial node. -/
lemma value_eq (hN : 0 < N) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < N) :
    aa N - ∑ m ∈ Ico 1 N, w N m * Real.cos (2 * π * k * m / N) = fv N k := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpair : ∑ m ∈ Ico 1 N, w N m * Real.cos (2 * π * k * m / N)
      = (1/2) * ∑ m ∈ Ico 1 N, S N m * Real.cos (2 * π * k * m / N) := by
    have h1 := pair_sum (N := N) (fun m => w N m * Real.cos (2 * π * k * m / N))
    have h2 : ∑ m ∈ Ico 1 N, S N m * Real.cos (2 * π * k * m / N)
        = ∑ m ∈ Ico 1 N, w N m * Real.cos (2 * π * k * m / N)
          + ∑ m ∈ Ico 1 N, w N (N - m) * Real.cos (2 * π * k * ((N - m : ℕ) : ℝ) / N) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [mem_Ico] at hm
      rw [cos_refl hN k m hm.2.le, ← add_mul, w_add hN m hm.2.le]
    rw [h2, ← h1]; ring
  have hS : ∑ m ∈ range N, S N m * Real.cos (2 * π * k * m / N) = - 2 * fv N k := by
    unfold S
    have e : ∀ m ∈ range N, (CC N - 2 / N * F N m) * Real.cos (2 * π * k * m / N)
        = CC N * Real.cos (2 * π * k * m / N) - (2 / N) * (F N m * Real.cos (2 * π * k * m / N)) :=
      fun m _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_cos_k hN k hk1 hk2, sumF_cos hN k hk1 hk2]
    field_simp; ring
  rw [range_split _ hN] at hS
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one] at hS
  rw [hpair]
  have : ∑ m ∈ Ico 1 N, S N m * Real.cos (2 * π * k * m / N) = -2 * fv N k - S N 0 := by linarith
  rw [this]; unfold S aa; rw [F_zero hN]; field_simp; ring

/-- Constant condition. -/
lemma const_eq (hN : 0 < N) :
    ((N:ℝ) - 1) * aa N + ∑ m ∈ Ico 1 N, w N m = Real.log N := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpair : ∑ m ∈ Ico 1 N, w N m = (1/2) * ∑ m ∈ Ico 1 N, S N m := by
    have h1 := pair_sum (N := N) (fun m => w N m)
    have h2 : ∑ m ∈ Ico 1 N, S N m = ∑ m ∈ Ico 1 N, w N m + ∑ m ∈ Ico 1 N, w N (N - m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [mem_Ico] at hm; rw [w_add hN m hm.2.le]
    rw [h2, ← h1]; ring
  have hS : ∑ m ∈ range N, S N m = N * CC N := by
    unfold S
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sumF hN]; simp
  rw [range_split _ hN] at hS
  rw [hpair]
  have : ∑ m ∈ Ico 1 N, S N m = N * CC N - S N 0 := by linarith
  rw [this]; unfold S aa; rw [F_zero hN]; field_simp; ring

lemma msum (z : ℂ) (K : ℕ) :
    (z - 1) * ∑ m ∈ range K, (m:ℂ) * z ^ m = K * z ^ K - ∑ m ∈ range (K+1), z ^ m + 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ (n := K+1)]
    push_cast; ring

lemma lin_sin (hN : 0 < N) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < N) :
    ∑ m ∈ range N, ((1:ℝ)/2 - m / N) * Real.sin (2 * π * k * m / N)
      = Real.sin (2 * π * k / N) / (2 - 2 * Real.cos (2 * π * k / N)) := by
  have hN' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set z := zeta N k with hz
  have hnd : ¬ (N:ℤ) ∣ (k:ℤ) := by
    rw [show (k:ℤ) = (k:ℤ) - ((0:ℕ):ℤ) by simp, dvd_sub_iff' hk2 (by omega)]; omega
  have hz1 : z ≠ 1 := fun h => hnd ((zeta_eq_one_iff hN k).mp h)
  have hzN : z ^ N = 1 := zeta_pow_N hN k
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hg : ∑ m ∈ range N, z ^ m = 0 := by rw [geom_sum_eq hz1, hzN]; simp
  have hm : ∑ m ∈ range N, (m:ℂ) * z ^ m = N / (z - 1) := by
    have := msum z N
    rw [hzN, Finset.sum_range_succ, hg, hzN] at this
    field_simp; linear_combination this
  have hc : ∑ m ∈ range N, (((1:ℝ)/2 - m / N : ℝ) : ℂ) * z ^ m = 1 / (1 - z) := by
    have e : ∀ m ∈ range N, (((1:ℝ)/2 - m / N : ℝ) : ℂ) * z ^ m = (1/2) * z ^ m - (1 / N) * ((m:ℂ) * z ^ m) :=
      fun m _ => by push_cast; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hg, hm]
    have : (1:ℂ) - z ≠ 0 := by intro h; apply hz1; linear_combination -h
    field_simp; ring
  have him := congrArg Complex.im hc
  rw [Complex.im_sum] at him
  have e2 : ∀ m ∈ range N, ((((1:ℝ)/2 - m / N : ℝ) : ℂ) * z ^ m).im
      = ((1:ℝ)/2 - m / N) * Real.sin (2 * π * k * m / N) := by
    intro m _
    rw [Complex.im_ofReal_mul, hz, zeta_pow, Complex.exp_ofReal_mul_I_im]
    congr 2; push_cast; ring
  rw [Finset.sum_congr rfl e2] at him
  rw [him]
  set t := 2 * π * k / N with ht
  have hz' : z = Complex.exp (t * Complex.I) := by
    rw [hz, zeta]; congr 1; rw [ht]; push_cast; ring
  rw [hz', one_div, Complex.inv_im, Complex.normSq_apply]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have : (1 - Real.cos t) * (1 - Real.cos t) + Real.sin t * Real.sin t = 2 - 2 * Real.cos t := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [this]

/-- Derivative interpolation at every nontrivial node. -/
lemma deriv_eq (hN : 0 < N) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < N) :
    ∑ m ∈ Ico 1 N, (m:ℝ) * w N m * Real.sin (2 * π * k * m / N)
      = Real.sin (2 * π * k / N) / (2 - 2 * Real.cos (2 * π * k / N)) := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set g : ℕ → ℝ := fun m => m * (N - m) * S N m / N - 2 * ((1:ℝ)/2 - m / N) ^ 2 with hg
  have hdec : ∀ m : ℕ, (m:ℝ) * w N m = ((1:ℝ)/2 - m / N) + g m := by
    intro m; simp only [hg, w]; field_simp; ring
  have hgr : ∀ m, m ≤ N → g (N - m) = g m := by
    intro m hm; simp only [hg]; rw [S_refl hN m hm, Nat.cast_sub hm]; field_simp; ring
  have hgs : ∑ m ∈ Ico 1 N, g m * Real.sin (2 * π * k * m / N) = 0 := by
    have h1 := pair_sum (N := N) (fun m => g m * Real.sin (2 * π * k * m / N))
    have h2 : ∑ m ∈ Ico 1 N, g (N - m) * Real.sin (2 * π * k * ((N - m : ℕ) : ℝ) / N)
        = - ∑ m ∈ Ico 1 N, g m * Real.sin (2 * π * k * m / N) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [mem_Ico] at hm
      rw [hgr m hm.2.le, sin_refl hN k m hm.2.le]; ring
    linarith
  have hl := lin_sin hN k hk1 hk2
  rw [range_split _ hN] at hl
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, mul_zero, zero_add] at hl
  rw [← hl, ← sub_eq_zero, ← hgs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hdec]; ring

/-! ### Positivity of the weights -/

noncomputable def phi (r : ℝ) (k : ℕ) : ℝ := r ^ k / k

lemma phi_convex {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    phi r (k+1) - phi r k ≤ phi r (k+2) - phi r (k+1) := by
  unfold phi
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hq : 0 ≤ (k:ℝ) * (k+1) * r ^ 2 - 2 * k * (k+2) * r + (k+1) * (k+2) := by
    have e : ((k:ℝ) * (k+1)) * ((k:ℝ) * (k+1) * r ^ 2 - 2 * k * (k+2) * r + (k+1) * (k+2))
        = ((k:ℝ) * (k+1) * r - k * (k+2)) ^ 2 + k * (k+2) := by ring
    have hpos : (0:ℝ) < k * (k+1) := by positivity
    by_contra h; push_neg at h
    have := mul_neg_of_pos_of_neg hpos h
    nlinarith [sq_nonneg ((k:ℝ) * (k+1) * r - k * (k+2))]
  have hrk : 0 ≤ r ^ k := pow_nonneg hr k
  have : r ^ (k+1) / ((k+1:ℕ):ℝ) - r ^ k / k - (r ^ (k+2) / ((k+2:ℕ):ℝ) - r ^ (k+1) / ((k+1:ℕ):ℝ))
      = - ((r ^ k * ((k:ℝ) * (k+1) * r ^ 2 - 2 * k * (k+2) * r + (k+1) * (k+2))) / (k * (k+1) * (k+2))) := by
    push_cast; field_simp; ring
  have h2 : 0 ≤ (r ^ k * ((k:ℝ) * (k+1) * r ^ 2 - 2 * k * (k+2) * r + (k+1) * (k+2))) / (k * (k+1) * (k+2)) := by
    apply div_nonneg (mul_nonneg hrk hq); positivity
  linarith

lemma phi_delta_mono {r : ℝ} (hr : 0 ≤ r) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    phi r (a+1) - phi r a ≤ phi r (b+1) - phi r b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact ih.trans (phi_convex hr b (by omega))

lemma phi_pair {r : ℝ} (hr : 0 ≤ r) (c t : ℕ) (ht : 1 ≤ t) (htc : t + 2 ≤ c) :
    phi r (c - t) + phi r (c + t) ≤ phi r (c - (t+1)) + phi r (c + (t+1)) := by
  have := phi_delta_mono hr (c - (t+1)) (c + t) (by omega) (by omega)
  rw [show c - (t+1) + 1 = c - t by omega, show c + t + 1 = c + (t+1) by omega] at this
  linarith

lemma phi_pair' {r : ℝ} (hr : 0 ≤ r) (c t : ℕ) (ht : 1 ≤ t) (htc : t + 1 ≤ c) :
    phi r (c - 1) + phi r (c + 1) ≤ phi r (c - t) + phi r (c + t) := by
  induction t, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih => exact (ih (by omega)).trans (phi_pair hr c t ht (by omega))

lemma phi_anti {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) (hk : 1 ≤ k) : phi r (k+1) ≤ phi r k := by
  unfold phi
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  have : r ^ k * r ≤ r ^ k := mul_le_of_le_one_right (pow_nonneg hr k) hr1
  have h0 : 0 ≤ r ^ k := pow_nonneg hr k
  push_cast; nlinarith

lemma phi_anti' {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    phi r b ≤ phi r a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (phi_anti hr hr1 b (by omega)).trans ih

noncomputable def ee (N : ℕ) (m : ℕ) (k : ℕ) : ℝ :=
  (if (N:ℤ) ∣ (k:ℤ) + m then 1 else 0) + (if (N:ℤ) ∣ (k:ℤ) - m then 1 else 0)

lemma ee_block (hN : 0 < N) (m q s : ℕ) (hm1 : 1 ≤ m) (hm2 : m < N) (hs : s < N) :
    ee N m (q * N + s) = (if s = N - m then 1 else 0) + (if s = m then 1 else 0) := by
  unfold ee
  have h1 : (N:ℤ) ∣ ((q * N + s : ℕ) : ℤ) + m ↔ (N:ℤ) ∣ (s:ℤ) + m := by
    rw [show ((q * N + s : ℕ) : ℤ) + m = N * q + (s + m) by push_cast; ring]
    exact (Int.dvd_add_right (dvd_mul_right _ _))
  have h2 : (N:ℤ) ∣ ((q * N + s : ℕ) : ℤ) - m ↔ (N:ℤ) ∣ (s:ℤ) - m := by
    rw [show ((q * N + s : ℕ) : ℤ) - m = N * q + (s - m) by push_cast; ring]
    exact (Int.dvd_add_right (dvd_mul_right _ _))
  simp only [h1, h2, dvd_add_iff' hs hm1 hm2, dvd_sub_iff' hs hm2]

lemma block_sum (hN : 0 < N) (r : ℝ) (m q : ℕ) (hm1 : 1 ≤ m) (hm2 : m < N) :
    ∑ s ∈ range N, phi r (q * N + s) * ee N m (q * N + s) = phi r (q * N + (N - m)) + phi r (q * N + m) := by
  rw [Finset.sum_congr rfl (fun s hs => by rw [ee_block hN m q s hm1 hm2 (mem_range.mp hs)])]
  simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_range]
  rw [if_pos (by omega), if_pos hm2]

lemma partial_bound (hN : 2 ≤ N) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m < N) (Q : ℕ) :
    ∑ k ∈ range (Q * N), phi r k * (ee N 1 k - ee N m k) ≤ phi r 1 - phi r m := by
  have hsplit : ∀ Q, ∑ k ∈ range (Q * N), phi r k * (ee N 1 k - ee N m k)
      = ∑ q ∈ range Q, ((phi r (q * N + (N - 1)) + phi r (q * N + 1)) - (phi r (q * N + (N - m)) + phi r (q * N + m))) := by
    intro Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Finset.sum_range_succ, ← ih, show (Q + 1) * N = Q * N + N by ring, Finset.sum_range_add]
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [block_sum (by omega) r 1 Q le_rfl (by omega), block_sum (by omega) r m Q hm1 hm2]
  rw [hsplit]
  -- invariant
  have inv : ∀ Q, ∑ q ∈ range Q, ((phi r (q * N + (N - 1)) + phi r (q * N + 1)) - (phi r (q * N + (N - m)) + phi r (q * N + m)))
      ≤ phi r 1 - phi r m - phi r (Q * N + 1) + phi r (Q * N + m) := by
    intro Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Finset.sum_range_succ]
      have hc := phi_pair' hr ((Q+1) * N) m hm1 (by nlinarith)
      rw [show (Q+1) * N - 1 = Q * N + (N - 1) by
            rw [add_mul, one_mul]; omega,
          show (Q+1) * N - m = Q * N + (N - m) by rw [add_mul, one_mul]; omega] at hc
      linarith
  refine (inv Q).trans ?_
  have := phi_anti' hr hr1 (Q * N + 1) (Q * N + m) (by omega) (by omega)
  linarith

lemma norm_sq_one_sub_exp (t : ℝ) : ‖1 - Complex.exp (t * Complex.I)‖ ^ 2 = 2 - 2 * Real.cos t := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma zeta_eq_exp (N : ℕ) (j : ℕ) : zeta N j = Complex.exp (((2 * π * j / N : ℝ)) * Complex.I) := by
  rw [zeta]; congr 1; push_cast; ring

noncomputable def fr (N : ℕ) (r : ℝ) (j : ℕ) : ℝ := Real.log ‖1 - (r:ℂ) * zeta N j‖

lemma fr_one (j : ℕ) : fr N 1 j = fv N j := by
  rw [fr, fv, Complex.ofReal_one, one_mul, zeta_eq_exp, ← norm_sq_one_sub_exp, Real.log_pow]
  push_cast; ring

noncomputable def Dr (N : ℕ) (r : ℝ) (m : ℕ) : ℝ :=
  (2 / N) * ∑ j ∈ range N, fr N r j * (Real.cos (2 * π * j * m / N) - Real.cos (2 * π * j / N))

lemma Dr_one (m : ℕ) : Dr N 1 m = (2 / N) * (F N m - F N 1) := by
  rw [Dr, F, F, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  rw [fr_one]; push_cast; ring

lemma series_fr {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    HasSum (fun k : ℕ => -(phi r k * Real.cos (2 * π * j * k / N))) (fr N r j) := by
  set z : ℂ := (r:ℂ) * zeta N j
  have hz : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, zeta_eq_exp,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have h := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz)).neg
  rw [Complex.neg_re, neg_neg, Complex.log_re] at h
  have hfr : fr N r j = Real.log ‖1 - z‖ := rfl
  rw [hfr]
  convert h using 2 with k
  have e : z ^ k / (k:ℂ) = ((r ^ k / k : ℝ) : ℂ) * Complex.exp (((2 * π * j * k / N : ℝ)) * Complex.I) := by
    simp only [z, mul_pow, zeta_eq_exp, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, phi]

lemma series_D (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    HasSum (fun k : ℕ => phi r k * (ee N 1 k - ee N m k)) (Dr N r m) := by
  have h := (hasSum_sum (s := range N) (fun j _ => (series_fr (N := N) hr hr1 j).mul_right
    (Real.cos (2 * π * j * m / N) - Real.cos (2 * π * j / N)))).mul_left (2 / (N:ℝ))
  rw [Dr]
  convert h using 2 with k
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : ∀ j ∈ range N, -(phi r k * Real.cos (2 * π * j * k / N)) * (Real.cos (2 * π * j * m / N) - Real.cos (2 * π * j / N))
      = -phi r k * (Real.cos (2 * π * j * ((k:ℤ):ℝ) / N) * Real.cos (2 * π * j * ((m:ℤ):ℝ) / N)
          - Real.cos (2 * π * j * ((k:ℤ):ℝ) / N) * Real.cos (2 * π * j * (((1:ℕ):ℤ):ℝ) / N)) := by
    intro j _; push_cast; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_sub_distrib, cc_sum hN, cc_sum hN, ee, ee]
  push_cast; field_simp; ring

lemma Dr_le (hN : 2 ≤ N) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m < N) :
    Dr N r m ≤ 1 - 1 / m := by
  have hN0 : 0 < N := by omega
  have hs := series_D hN0 hr hr1 m
  have hQN : Filter.Tendsto (fun Q : ℕ => Q * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun Q => Nat.le_mul_of_pos_right Q hN0) Filter.tendsto_id
  have ht : Filter.Tendsto (fun Q : ℕ => ∑ k ∈ range (Q * N), phi r k * (ee N 1 k - ee N m k))
      Filter.atTop (nhds (Dr N r m)) :=
    hs.tendsto_sum_nat.comp hQN
  have h1 : Dr N r m ≤ phi r 1 - phi r m :=
    le_of_tendsto' ht (fun Q => partial_bound hN hr hr1.le m hm1 hm2 Q)
  refine h1.trans ?_
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hb := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ r - 1) m
  rw [show 1 + (r - 1) = r by ring] at hb
  unfold phi
  rw [pow_one, Nat.cast_one, div_one]
  rw [show (1:ℝ) - 1 / m = 1 - 1/m by rfl]
  have : (1:ℝ) / m + (r - 1) ≤ r ^ m / m := by
    rw [le_div_iff₀ (by positivity)]
    have e : (1/(m:ℝ) + (r - 1)) * m = 1 + m * (r - 1) := by field_simp
    linarith
  linarith

lemma Dr_cont (hN : 0 < N) (m : ℕ) : ContinuousAt (fun r => Dr N r m) 1 := by
  unfold Dr
  apply ContinuousAt.mul continuousAt_const
  refine tendsto_finsetSum (range N) (fun j hj => ?_)
  rw [mem_range] at hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_self, mul_zero]
    exact continuousAt_const
  refine ContinuousAt.mul ?_ continuousAt_const
  show ContinuousAt (fun r : ℝ => Real.log ‖1 - (r:ℂ) * zeta N j‖) 1
  apply ContinuousAt.log
  · exact (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).norm.continuousAt
  · rw [Complex.ofReal_one, one_mul, norm_ne_zero_iff, sub_ne_zero]
    intro h
    have := (zeta_eq_one_iff hN j).mp h.symm
    rw [show (j:ℤ) = (j:ℤ) - ((0:ℕ):ℤ) by simp, dvd_sub_iff' hj hN] at this
    omega

lemma D_le (hN : 2 ≤ N) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m < N) :
    (2 / N) * (F N m - F N 1) ≤ 1 - 1 / m := by
  rw [← Dr_one]
  have ht := (Dr_cont (N := N) (by omega) m).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioo 0 1))
  have : (nhdsWithin (1:ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]; simp
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun r hr => Dr_le hN hr.1.le hr.2 m hm1 hm2)

theorem w_nonneg (hN : 2 ≤ N) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m < N) : 0 ≤ w N m := by
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h := D_le hN (N - m) (by omega) (by omega)
  rw [F_refl (by omega) m hm2.le, Nat.cast_sub hm2.le] at h
  have hx : (0:ℝ) < N - m := by
    have : (m:ℝ) < N := by exact_mod_cast hm2
    linarith
  set D := (2 / (N:ℝ)) * (F N m - F N 1) with hD
  have h2 : ((N:ℝ) - m) * D ≤ (N - m) - 1 := by
    have := mul_le_mul_of_nonneg_left h hx.le
    rwa [mul_sub, mul_one, mul_one_div_cancel hx.ne'] at this
  have hS : S N m = 1 - 2 / N - D := by unfold S CC; rw [hD]; ring
  unfold w; rw [hS]
  apply div_nonneg _ hN'.le
  have : ((N:ℝ) - m) * (1 - 2 / N - D) + 1 - 2 * m / N = ((N:ℝ) - m - 1) - (N - m) * D := by
    field_simp; ring
  rw [this]; linarith

end Weights


end PartT

section PartM
open Polynomial



lemma charpoly_pow_eval {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) {m : ℕ} (hm : 0 < m) (s : ℂ) :
    (A ^ m).charpoly.eval s = (A.charpoly.roots.map (fun l => s - l ^ m)).prod := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq s hm
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  obtain ⟨ε, hε⟩ : ∃ ε : ℂ, ε = (-1) ^ m := ⟨_, rfl⟩
  set L := A.charpoly.roots
  have hsplit := IsAlgClosed.splits A.charpoly
  have hmon := A.charpoly_monic
  have hcard : Multiset.card L = k := by
    rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hq : ∏ i ∈ Finset.range m, (C (ζ ^ i * t) - X) = C ε * (X ^ m - C s) := by
    rw [X_pow_sub_C_eq_prod hζ hm ht]
    rw [show (∏ i ∈ Finset.range m, (C (ζ ^ i * t) - X)) = ∏ i ∈ Finset.range m, -(X - C (ζ ^ i * t)) by
      simp, Finset.prod_neg]
    simp [hε]
  -- matrix side
  have hM : ∏ i ∈ Finset.range m, A.charpoly.eval (ζ ^ i * t)
      = ε ^ k * ((-1) ^ k * (A ^ m).charpoly.eval s) := by
    let f : ℂ[X] →* ℂ := Matrix.detMonoidHom.comp (aeval A : ℂ[X] →ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ).toMonoidHom
    have hf : ∀ p, f p = (aeval A p).det := fun p => rfl
    have h := congrArg f hq
    rw [map_prod] at h
    simp only [hf, map_mul, map_sub, map_pow, aeval_C, aeval_X] at h
    have hsc : ∀ c, algebraMap ℂ (Matrix (Fin k) (Fin k) ℂ) c = Matrix.scalar (Fin k) c := fun c => rfl
    simp only [hsc, ← map_pow, ← map_mul] at h
    simp only [Matrix.eval_charpoly]
    rw [h, Matrix.det_mul]
    have e1 : (Matrix.scalar (Fin k) ε).det = ε ^ k := by
      rw [← hsc, Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    have e2 : (A ^ m - Matrix.scalar (Fin k) s).det
        = (-1) ^ k * (Matrix.scalar (Fin k) s - A ^ m).det := by
      have := Matrix.det_neg (Matrix.scalar (Fin k) s - A ^ m)
      rw [Fintype.card_fin, neg_sub] at this; exact this
    rw [e1, e2]
  -- scalar side
  have hS : ∀ l, ∏ i ∈ Finset.range m, (ζ ^ i * t - l) = ε * (l ^ m - s) := by
    intro l
    have := congrArg (eval l) hq
    simpa [eval_prod] using this
  have hE : ∀ x, A.charpoly.eval x = (L.map (fun l => x - l)).prod := by
    intro x; rw [hsplit.eval_eq_prod_roots, hmon.leadingCoeff, one_mul]
  have hR : ∏ i ∈ Finset.range m, A.charpoly.eval (ζ ^ i * t)
      = ε ^ k * ((-1) ^ k * (L.map (fun l => s - l ^ m)).prod) := by
    simp_rw [hE]
    rw [Finset.prod_eq_multiset_prod, Multiset.prod_map_prod_map]
    have : ∀ l ∈ L, ((Finset.range m).val.map fun i => ζ ^ i * t - l).prod = ε * (-1) * (s - l ^ m) := by
      intro l _; rw [← Finset.prod_eq_multiset_prod, hS]; ring
    rw [Multiset.map_congr rfl this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      hcard]
    ring
  have hne : ε ^ k * (-1) ^ k ≠ 0 := by simp [hε]
  rw [hM] at hR
  have := hR
  rw [← mul_assoc, ← mul_assoc] at this
  exact mul_left_cancel₀ hne this

lemma trace_pow_eq_sum_roots {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) {m : ℕ} (hm : 0 < m) :
    (A ^ m).trace = (A.charpoly.roots.map (fun l => l ^ m)).sum := by
  have hpoly : (A ^ m).charpoly = ((A.charpoly.roots.map (fun l => l ^ m)).map (fun a => X - C a)).prod := by
    apply Polynomial.funext; intro s
    rw [charpoly_pow_eval A hm, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro l _; simp
  rw [Matrix.trace_eq_sum_roots_charpoly, hpoly, roots_multiset_prod_X_sub_C]

end PartM

section Main
open Finset Real Polynomial

variable {n : ℕ}

/-- The candidate majorant polynomial in `c = cos θ`. -/
noncomputable def Pm (n : ℕ) : ℝ[X] :=
  C (aa (n+1)) - ∑ m ∈ Icc 1 (n - 1), C (w (n+1) m) * Chebyshev.T ℝ (m:ℤ)

lemma Pm_eval_cos (n : ℕ) (θ : ℝ) :
    (Pm n).eval (Real.cos θ) = aa (n+1) - ∑ m ∈ Icc 1 (n - 1), w (n+1) m * Real.cos (m * θ) := by
  simp only [Pm, eval_sub, eval_C, eval_finsetSum, eval_mul, Chebyshev.T_real_cos]
  push_cast; rfl

lemma Pm_natDegree (hn : 1 ≤ n) : (Pm n).natDegree < n := by
  have h : (Pm n).natDegree ≤ n - 1 := by
    unfold Pm
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [Chebyshev.natDegree_T]; simp at hm; simp; omega
  omega

lemma Icc_Ico (hn : 1 ≤ n) (f : ℕ → ℝ) :
    ∑ m ∈ Ico 1 (n+1), f m = ∑ m ∈ Icc 1 (n - 1), f m + f n := by
  rw [Finset.sum_Ico_succ_top hn]
  congr 1

lemma Pm_node (hn : 2 ≤ n) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    (Pm n).eval (Real.cos (2 * π * j / (n+1:ℕ))) = fs 0 (Real.cos (2 * π * j / (n+1:ℕ))) := by
  rw [Pm_eval_cos]
  have hv := value_eq (N := n+1) (by omega) j hj1 (by omega)
  have hl : w (n+1) n = 0 := by simpa using w_last (N := n+1) (by omega)
  rw [Icc_Ico (by omega), hl, zero_mul, add_zero] at hv
  have e : ∀ m ∈ Icc 1 (n-1), w (n+1) m * Real.cos (m * (2 * π * j / (n+1:ℕ)))
      = w (n+1) m * Real.cos (2 * π * j * m / (n+1:ℕ)) := fun m _ => by ring_nf
  rw [Finset.sum_congr rfl e, hv]
  simp [fs, fv]

lemma Pm_deriv_node (hn : 2 ≤ n) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ n)
    (hs : Real.sin (2 * π * j / (n+1:ℕ)) ≠ 0) :
    (Pm n).derivative.eval (Real.cos (2 * π * j / (n+1:ℕ))) = fs 1 (Real.cos (2 * π * j / (n+1:ℕ))) := by
  set θ := 2 * π * j / (n+1:ℕ) with hθ
  have h1 : HasDerivAt (fun t => (Pm n).eval (Real.cos t))
      ((Pm n).derivative.eval (Real.cos θ) * (-Real.sin θ)) θ :=
    ((Pm n).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have h2 : HasDerivAt (fun t => aa (n+1) - ∑ m ∈ Icc 1 (n - 1), w (n+1) m * Real.cos (m * t))
      (0 - ∑ m ∈ Icc 1 (n - 1), w (n+1) m * (-Real.sin (m * θ) * m)) θ := by
    apply (hasDerivAt_const θ _).sub
    exact HasDerivAt.fun_sum (u := Icc 1 (n-1)) (A := fun m t => w (n+1) m * Real.cos (m * t))
      (A' := fun m => w (n+1) m * (-Real.sin (m * θ) * m)) (x := θ)
      (fun m _ => (((hasDerivAt_id θ).const_mul (m:ℝ)).cos.const_mul _).congr_deriv (by simp))
  have hfun : (fun t => (Pm n).eval (Real.cos t))
      = (fun t => aa (n+1) - ∑ m ∈ Icc 1 (n - 1), w (n+1) m * Real.cos (m * t)) :=
    funext fun t => Pm_eval_cos n t
  rw [hfun] at h1
  have hu := h1.unique h2
  have hd := deriv_eq (N := n+1) (by omega) j hj1 (by omega)
  have hl : w (n+1) n = 0 := by simpa using w_last (N := n+1) (by omega)
  rw [Icc_Ico (by omega), hl, mul_zero, zero_mul, add_zero] at hd
  have e : ∑ m ∈ Icc 1 (n - 1), w (n+1) m * (-Real.sin (m * θ) * m)
      = - ∑ m ∈ Icc 1 (n - 1), (m:ℝ) * w (n+1) m * Real.sin (2 * π * j * m / (n+1:ℕ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hθ]; ring_nf
  rw [e, hd, ← hθ] at hu
  have hc : Real.cos θ < 1 := by
    rcases (Real.cos_le_one θ).lt_or_eq with h | h
    · exact h
    · exfalso; apply hs
      have := Real.sin_sq_add_cos_sq θ
      rw [h] at this; nlinarith [sq_nonneg (Real.sin θ)]
  have h2c : (2:ℝ) - 2 * Real.cos θ ≠ 0 := by linarith
  simp only [fs, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
  have : (Pm n).derivative.eval (Real.cos θ) * (-Real.sin θ) * (2 - 2 * Real.cos θ)
      = -(-Real.sin θ) := by
    rw [hu]; field_simp; ring
  field_simp
  apply mul_left_cancel₀ hs
  linear_combination -this

lemma angle_facts (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ n) :
    0 < 2 * π * j / (n+1:ℕ) ∧ 2 * π * j / (n+1:ℕ) < π := by
  have hj : (1:ℝ) ≤ j := by exact_mod_cast hj1
  have hjn : (2:ℝ) * j < (n+1:ℕ) := by exact_mod_cast (by omega : 2 * j < n + 1)
  have hpos : (0:ℝ) < (n+1:ℕ) := by positivity
  constructor
  · positivity
  · rw [div_lt_iff₀ hpos]; nlinarith [Real.pi_pos]

theorem circle_bound (hn : 2 ≤ n) : ∀ c, -1 ≤ c → c < 1 → fs 0 c ≤ (Pm n).eval c := by
  set D : Finset ℝ := (Icc 1 (n/2)).image (fun j : ℕ => Real.cos (2 * π * j / (n+1:ℕ))) with hD
  set S : Finset ℝ := if n % 2 = 1 then {-1} else ∅ with hS
  have hmem : ∀ x ∈ D, ∃ j, 1 ≤ j ∧ 2 * j ≤ n ∧ x = Real.cos (2 * π * j / (n+1:ℕ)) := by
    intro x hx
    rw [hD, mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [mem_Icc] at hj
    exact ⟨j, hj.1, by omega, rfl⟩
  have hinj : Set.InjOn (fun j : ℕ => Real.cos (2 * π * j / (n+1:ℕ))) (Icc 1 (n/2) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_Icc, Set.mem_Icc] at ha hb
    obtain ⟨ha0, ha1⟩ := angle_facts n a ha.1 (by omega)
    obtain ⟨hb0, hb1⟩ := angle_facts n b hb.1 (by omega)
    have := Real.injOn_cos ⟨ha0.le, ha1.le⟩ ⟨hb0.le, hb1.le⟩ hab
    have hpos : (0:ℝ) < (n+1:ℕ) := by positivity
    field_simp at this
    have : (a:ℝ) = b := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hDcard : D.card = n / 2 := by
    rw [hD, card_image_of_injOn hinj]; simp
  have hlt1 : ∀ x ∈ D, x < 1 := by
    intro x hx
    obtain ⟨j, hj1, hj2, rfl⟩ := hmem x hx
    obtain ⟨h0, h1⟩ := angle_facts n j hj1 hj2
    rcases (Real.cos_le_one (2 * π * j / (n+1:ℕ))).lt_or_eq with h | h
    · exact h
    · exfalso
      have := Real.injOn_cos ⟨h0.le, h1.le⟩ ⟨le_rfl, Real.pi_pos.le⟩ (h.trans Real.cos_zero.symm)
      linarith
  have hne : ∀ x ∈ D, x ≠ -1 := by
    intro x hx h
    obtain ⟨j, hj1, hj2, rfl⟩ := hmem x hx
    obtain ⟨h0, h1⟩ := angle_facts n j hj1 hj2
    have := Real.injOn_cos ⟨h0.le, h1.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ (h.trans Real.cos_pi.symm)
    linarith
  have hDS : Disjoint D S := by
    rw [hS]; split_ifs
    · rw [Finset.disjoint_singleton_right]; exact fun h => hne _ h rfl
    · exact Finset.disjoint_empty_right _
  have hcard : 2 * D.card + S.card = n := by
    rw [hDcard, hS]; split_ifs with h
    · simp; omega
    · simp; omega
  apply hermite_sign n (by omega) (Pm n) (Pm_natDegree (by omega)) D S hDS hcard hlt1
  · intro x hx; rw [hS] at hx; split_ifs at hx
    · exact mem_singleton.mp hx
    · simp at hx
  · intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨j, hj1, hj2, rfl⟩ := hmem x h
      exact Pm_node hn j hj1 (by omega)
    · rw [hS] at h; split_ifs at h with hodd
      · rw [mem_singleton.mp h]
        have e : Real.cos (2 * π * (((n+1)/2 : ℕ) : ℝ) / (n+1:ℕ)) = -1 := by
          have h2 : (((n+1)/2 : ℕ) : ℝ) * 2 = (n+1:ℕ) := by
            exact_mod_cast Nat.div_mul_cancel (by omega : 2 ∣ n + 1)
          have hpos : (0:ℝ) < (n+1:ℕ) := by positivity
          rw [show 2 * π * (((n+1)/2 : ℕ) : ℝ) / (n+1:ℕ) = π by
            rw [div_eq_iff hpos.ne', ← h2]; ring]
          exact Real.cos_pi
        rw [← e]; exact Pm_node hn ((n+1)/2) (by omega) (by omega)
      · simp at h
  · intro x hx
    obtain ⟨j, hj1, hj2, rfl⟩ := hmem x hx
    obtain ⟨h0, h1⟩ := angle_facts n j hj1 hj2
    exact Pm_deriv_node hn j hj1 (by omega) (Real.sin_pos_of_pos_of_lt_pi h0 h1).ne'

/-- The majorant exists for every `n ≥ 2`. -/
noncomputable def majorant (hn : 2 ≤ n) : Majorant n where
  a := aa (n+1)
  w := fun m => if m ∈ Icc 1 (n - 1) then w (n+1) m else 0
  w_nonneg := by
    intro m; split_ifs with h
    · rw [mem_Icc] at h; exact w_nonneg (N := n+1) (by omega) m h.1 (by omega)
    · exact le_rfl
  w_one := by
    rw [if_pos (by rw [mem_Icc]; omega), w_one (N := n+1) (by omega)]; push_cast; ring
  const := by
    have hc := const_eq (N := n+1) (by omega)
    have hl : w (n+1) n = 0 := by simpa using w_last (N := n+1) (by omega)
    rw [Icc_Ico (by omega), hl, add_zero] at hc
    rw [Finset.sum_congr rfl (fun m hm => if_pos hm)]
    push_cast at hc ⊢
    linarith
  bound := by
    apply disc_of_circle
    intro x hx
    rw [Finset.sum_congr rfl (fun m hm => by rw [if_pos hm])]
    set θ := Complex.arg x
    have hxe : x = Complex.exp (θ * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I x
      rw [hx, Complex.ofReal_one, one_mul] at this; exact this.symm
    have hre : ∀ m : ℕ, (x ^ m).re = Real.cos (m * θ) := by
      intro m
      rw [hxe, ← Complex.exp_nat_mul, show (m:ℂ) * (θ * Complex.I) = ((m * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
    simp_rw [hre]
    rw [← Pm_eval_cos]
    have hn2 := norm_sq_one_sub_exp θ
    rw [← hxe] at hn2
    rcases (Real.cos_le_one θ).lt_or_eq with h | h
    · have hpos : 0 < ‖1 - x‖ := by
        have : 0 < ‖1 - x‖ ^ 2 := by rw [hn2]; linarith
        rcases (norm_nonneg (1 - x)).lt_or_eq with h' | h'
        · exact h'
        · rw [← h'] at this; norm_num at this
      have hfs : fs 0 (Real.cos θ) = Real.log ‖1 - x‖ := by
        simp only [fs]; rw [← hn2, Real.log_pow]; push_cast; ring
      have := circle_bound hn (Real.cos θ) (Real.neg_one_le_cos θ) h
      rw [hfs] at this
      calc ‖1 - x‖ = Real.exp (Real.log ‖1 - x‖) := (Real.exp_log hpos).symm
        _ ≤ _ := Real.exp_le_exp.mpr this
    · have : ‖1 - x‖ ^ 2 = 0 := by rw [hn2, h]; ring
      rw [pow_eq_zero_iff (by norm_num)] at this
      rw [this]; exact (Real.exp_pos _).le

/-- **Goldberger–Neumann, list form.** For `n ≥ 2` complex numbers in the closed unit disc
with `1 + Σ xᵢ^m ≥ 0` for `m = 1, …, n-1`, `∏ |1 - xᵢ| ≤ Σ (1 - Re xᵢ)`. -/
theorem goldberger_neumann_list (hn : 2 ≤ n) (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hs : ∀ m ∈ Icc 1 (n - 1), 0 ≤ 1 + ∑ i, (x i ^ m).re) :
    ∏ i, ‖1 - x i‖ ≤ ∑ i, (1 - (x i).re) :=
  gn_list hn (majorant hn) x hx hs

/-- The stronger exponential bound. -/
theorem goldberger_neumann_strong (hn : 2 ≤ n) (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hs : ∀ m ∈ Icc 1 (n - 1), 0 ≤ 1 + ∑ i, (x i ^ m).re) :
    ∏ i, ‖1 - x i‖ ≤ ((n:ℝ) + 1) * Real.exp (-(1 - 2 / ((n:ℝ) + 1)) * (1 + ∑ i, (x i).re)) :=
  strong_bound hn (majorant hn) x hx hs

lemma pow_nonneg_entries {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) :
    ∀ i j, 0 ≤ (A ^ m) i j := by
  induction m with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

/-- **Matrix form.** `A` is a nonnegative matrix whose eigenvalues, with multiplicity, are
`1`, the `xᵢ` and zeros; this is encoded by the trace identities
`tr (A^m) = 1 + Σ xᵢ^m` (the power sums of the eigenvalues), together with `|xᵢ| ≤ 1`
(spectral radius `1`). Then `∏ (1 - xᵢ) ≤ Σ (1 - xᵢ)` in absolute value. -/
theorem goldberger_neumann_matrix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hn : 2 ≤ n) (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1)
    (htr : ∀ m, 1 ≤ m → (((A ^ m).trace : ℝ) : ℂ) = 1 + ∑ i, x i ^ m) :
    ∏ i, ‖1 - x i‖ ≤ ∑ i, (1 - (x i).re) := by
  apply goldberger_neumann_list hn x hx
  intro m hm
  rw [mem_Icc] at hm
  have h := congrArg Complex.re (htr m hm.1)
  rw [Complex.ofReal_re, Complex.add_re, Complex.one_re, Complex.re_sum] at h
  rw [← h]
  exact Finset.sum_nonneg fun i _ => pow_nonneg_entries A hA m i i

/-- Trace identities for a real matrix from the nonzero roots of its complex characteristic
polynomial. -/
lemma trace_pow_real {k n : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (ρ : ℂ) (x : Fin n → ℂ)
    (hroots : (A.map (algebraMap ℝ ℂ)).charpoly.roots.filter (· ≠ 0) = ρ ::ₘ Finset.univ.val.map x)
    (m : ℕ) (hm : 0 < m) :
    (((A ^ m).trace : ℝ) : ℂ) = ρ ^ m + ∑ i, x i ^ m := by
  have h1 : (((A ^ m).trace : ℝ) : ℂ) = ((A.map (algebraMap ℝ ℂ)) ^ m).trace := by
    rw [← Matrix.map_pow]; simp [Matrix.trace]
  rw [h1, trace_pow_eq_sum_roots _ hm]
  set L := (A.map (algebraMap ℝ ℂ)).charpoly.roots
  rw [← Multiset.filter_add_not (· ≠ 0) L, Multiset.map_add, Multiset.sum_add, hroots]
  have h0 : ((L.filter (fun a => ¬ a ≠ 0)).map (fun l => l ^ m)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro a ha
    rw [Multiset.mem_map] at ha
    obtain ⟨l, hl, rfl⟩ := ha
    rw [Multiset.mem_filter, not_not] at hl
    rw [hl.2, zero_pow hm.ne']
  rw [h0, add_zero, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map]
  rfl

/-- **Goldberger–Neumann, Conjecture 1.7 / inequality (1.12), as stated.** `A` is a nonnegative
real `k × k` matrix; the nonzero roots of its complex characteristic polynomial, with
multiplicity, are `ρ` together with `x₁, …, xₙ`, and `|xᵢ| ≤ ρ` (so `ρ > 0` is the spectral
radius and `λ₁ = ρ`). Then `∏ |ρ - xᵢ| ≤ ρ^(n-1) Σ (ρ - Re xᵢ)` (here `n - 1 = (n+1) - 2`). -/
theorem goldberger_neumann_matrix_rho {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (ρ : ℝ) (hρ : 0 < ρ) (hn : 1 ≤ n) (x : Fin n → ℂ)
    (hroots : (A.map (algebraMap ℝ ℂ)).charpoly.roots.filter (· ≠ 0) = (ρ:ℂ) ::ₘ Finset.univ.val.map x)
    (hx : ∀ i, ‖x i‖ ≤ ρ) :
    ∏ i, ‖(ρ:ℂ) - x i‖ ≤ ρ ^ (n - 1) * ∑ i, (ρ - (x i).re) := by
  have htr := trace_pow_real A (ρ:ℂ) x hroots
  have hρc : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  set y : Fin n → ℂ := fun i => x i / ρ with hy
  have hxy : ∀ i, x i = ρ * y i := fun i => by simp [hy]; field_simp
  have hyn : ∀ i, ‖y i‖ ≤ 1 := by
    intro i; simp only [hy, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    rw [div_le_one hρ]; exact hx i
  have hnorm : ∀ i, ‖(ρ:ℂ) - x i‖ = ρ * ‖1 - y i‖ := by
    intro i
    rw [hxy, show (ρ:ℂ) - ρ * y i = ρ * (1 - y i) by ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
  have hre : ∀ i, (x i).re = ρ * (y i).re := by
    intro i; rw [hxy, Complex.re_ofReal_mul]
  simp_rw [hnorm, hre]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- one eigenvalue besides ρ: it is real
    obtain rfl : n = 1 := by omega
    have h := congrArg Complex.im (htr 1 one_pos)
    simp only [pow_one, Complex.ofReal_im, Complex.add_im, Fin.sum_univ_one] at h
    have hyr : (y 0).im = 0 := by
      rw [hxy, Complex.im_ofReal_mul] at h
      have h' : ρ * (y 0).im = 0 := by linarith
      rcases mul_eq_zero.mp h' with h | h
      · exact absurd h hρ.ne'
      · exact h
    have hyre : ‖1 - y 0‖ = 1 - (y 0).re := by
      have : 1 - y 0 = ((1 - (y 0).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hyr]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      linarith [Complex.re_le_norm (y 0), hyn 0]
    simp only [Fin.prod_univ_one, Fin.sum_univ_one, pow_one, pow_zero, one_mul, hyre]
    ring_nf; rfl
  · have hs : ∀ m ∈ Finset.Icc 1 (n - 1), 0 ≤ 1 + ∑ i, (y i ^ m).re := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have h := congrArg Complex.re (htr m hm.1)
      simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at h
      have hpos : 0 ≤ (A ^ m).trace :=
        Finset.sum_nonneg fun i _ => pow_nonneg_entries A hA m i i
      have e : ∀ i, (x i ^ m).re = ρ ^ m * (y i ^ m).re := by
        intro i; rw [hxy, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      simp_rw [e, ← Complex.ofReal_pow, Complex.ofReal_re, ← Finset.mul_sum] at h
      have hρm : 0 < ρ ^ m := pow_pos hρ m
      have : 0 ≤ ρ ^ m * (1 + ∑ i, (y i ^ m).re) := by nlinarith
      exact (mul_nonneg_iff_of_pos_left hρm).mp this
    have hg := goldberger_neumann_list h2 y hyn hs
    have e2 : ∑ i, (ρ - ρ * (y i).re) = ρ * ∑ i, (1 - (y i).re) := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [e2, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
    exact mul_le_mul_of_nonneg_left hg (pow_nonneg hρ.le n)

/-- **Goldberger–Neumann, Conjecture 1.7 with `ρ = 1`.** -/
theorem goldberger_neumann_conjecture {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hn : 1 ≤ n) (x : Fin n → ℂ)
    (hroots : (A.map (algebraMap ℝ ℂ)).charpoly.roots.filter (· ≠ 0) = 1 ::ₘ Finset.univ.val.map x)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∏ i, ‖1 - x i‖ ≤ ∑ i, (1 - (x i).re) := by
  have := goldberger_neumann_matrix_rho A hA 1 one_pos hn x (by simpa using hroots) (by simpa using hx)
  simpa using this

/-- The product `∏ (ρ - xᵢ)` over the nonzero eigenvalues other than `ρ` is a real number. -/
lemma prod_real {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (ρ : ℝ) (x : Fin n → ℂ)
    (hroots : (A.map (algebraMap ℝ ℂ)).charpoly.roots.filter (· ≠ 0) = (ρ:ℂ) ::ₘ Finset.univ.val.map x) :
    ∃ r : ℝ, ∏ i, ((ρ:ℂ) - x i) = r := by
  set χ := (A.map (algebraMap ℝ ℂ)).charpoly
  set L := χ.roots
  have hsplit := IsAlgClosed.splits χ
  have hχ : χ = (L.map (fun a => X - C a)).prod := hsplit.eq_prod_roots_of_monic (Matrix.charpoly_monic _)
  set z := Multiset.card (L.filter (fun a => ¬ a ≠ 0))
  have hz : L.filter (fun a => ¬ a ≠ 0) = Multiset.replicate z 0 := by
    rw [Multiset.eq_replicate]; refine ⟨rfl, fun b hb => ?_⟩
    rw [Multiset.mem_filter, not_not] at hb; exact hb.2
  set g : ℂ[X] := ∏ i, (X - C (x i))
  set hR : ℝ[X] := (X - C ρ) * X ^ z
  have hRm : hR.Monic := (monic_X_sub_C ρ).mul (monic_X.pow z)
  have hfac : χ = hR.map (algebraMap ℝ ℂ) * g := by
    rw [hχ, ← Multiset.filter_add_not (· ≠ 0) L, hroots, hz, Multiset.map_add, Multiset.prod_add,
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_replicate, Multiset.prod_replicate]
    simp only [hR, g, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def, map_zero, sub_zero]
    rw [show (algebraMap ℝ ℂ) ρ = (ρ:ℂ) from rfl]; ring
  have hg : g = (A.charpoly /ₘ hR).map (algebraMap ℝ ℂ) := by
    rw [map_divByMonic _ hRm, ← Matrix.charpoly_map]
    change g = χ /ₘ _
    rw [hfac,
      mul_divByMonic_cancel_left _ (hRm.map _)]
  refine ⟨(A.charpoly /ₘ hR).eval ρ, ?_⟩
  have := congrArg (eval (ρ:ℂ)) hg
  rw [eval_map_algebraMap] at this
  simp only [g, eval_prod, eval_sub, eval_X, eval_C] at this
  rw [this]
  rw [show (ρ:ℂ) = algebraMap ℝ ℂ ρ from rfl, aeval_algebraMap_apply, coe_aeval_eq_eval]; rfl

/-- **Goldberger–Neumann, Conjecture 1.7 (1.12), real form.** Both sides are real numbers:
`∏ (ρ - xᵢ) = r ∈ ℝ`, `Σ (ρ - xᵢ) ∈ ℝ`, and `r ≤ ρ^(n-1) Σ (ρ - xᵢ)`. -/
theorem goldberger_neumann_real {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (ρ : ℝ) (hρ : 0 < ρ) (hn : 1 ≤ n) (x : Fin n → ℂ)
    (hroots : (A.map (algebraMap ℝ ℂ)).charpoly.roots.filter (· ≠ 0) = (ρ:ℂ) ::ₘ Finset.univ.val.map x)
    (hx : ∀ i, ‖x i‖ ≤ ρ) :
    ∃ r : ℝ, ∏ i, ((ρ:ℂ) - x i) = r ∧ (∑ i, ((ρ:ℂ) - x i)).im = 0 ∧
      r ≤ ρ ^ (n - 1) * (∑ i, ((ρ:ℂ) - x i)).re := by
  obtain ⟨r, hr⟩ := prod_real A ρ x hroots
  refine ⟨r, hr, ?_, ?_⟩
  · have h := congrArg Complex.im (trace_pow_real A (ρ:ℂ) x hroots 1 one_pos)
    simp only [pow_one, Complex.ofReal_im, Complex.add_im, Complex.im_sum] at h
    simp only [Complex.im_sum, Complex.sub_im, Complex.ofReal_im, zero_sub, Finset.sum_neg_distrib]
    linarith
  · have hm := goldberger_neumann_matrix_rho A hA ρ hρ hn x hroots hx
    rw [← norm_prod] at hm
    rw [hr, Complex.norm_real, Real.norm_eq_abs] at hm
    simp only [Complex.re_sum, Complex.sub_re, Complex.ofReal_re]
    exact (le_abs_self r).trans hm

end Main

end GN
