import Mathlib

/-!
# The largest divergence from a `k`-dimensional exponential family is at least `log ⌈N/(k+1)⌉`
(Rauh, Kybernetika 49(2) (2013), arXiv 1111.0483, Conjecture 29, numerical part)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed: Tverberg's theorem is proved here too.
The Lean proof replaces the rI-projection by comparing the divergences of the Tverberg distributions directly.
-/

open Finset Real

namespace Rauh

/-! ### Tverberg's theorem (Sarkaria's argument) -/

section Tverberg
variable {X : Type*} [Fintype X] [DecidableEq X]

lemma min_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {z w : E}
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → ‖z‖ ≤ ‖z + s • (w - z)‖) : 0 ≤ inner ℝ z (w - z) := by
  by_contra hn; push Not at hn
  obtain ⟨a, ha⟩ : ∃ a, a = inner ℝ z (w - z) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖w - z‖^2 := ⟨_, rfl⟩
  rw [← ha] at hn
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ 2*s*a + s^2*b := by
    intro s h0 h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h s h0 h1) 2
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← ha, ← hb] at h2
    linarith
  have h3 : 0 < -a/(b - a) := div_pos (by linarith) (by linarith)
  have h4 : -a/(b-a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h5 := key _ h3 h4
  have h6 : -a/(b-a) * (b-a) = -a := div_mul_cancel₀ _ (by linarith : (0:ℝ) < b - a).ne'
  nlinarith

/-- colourful Carathéodory, in the form needed: vectors `p i j` with `∑ j, p i j = 0` and more points `i` than dimensions -/
lemma colourful {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c : ℕ} (hc : 0 < c)
    (p : X → Fin c → E) (h0 : ∀ i, ∑ j, p i j = 0) (hN : Module.finrank ℝ E < Fintype.card X) :
    ∃ (f : X → Fin c) (l : X → ℝ), l ∈ stdSimplex ℝ X ∧ ∑ i, l i • p i (f i) = 0 := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  have hne : (stdSimplex ℝ X).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary X)⟩
  have h1 : ∀ f : X → Fin c, ∃ l ∈ stdSimplex ℝ X, ∀ l' ∈ stdSimplex ℝ X, ‖∑ i, l i • p i (f i)‖ ≤ ‖∑ i, l' i • p i (f i)‖ := by
    intro f
    have hcont : Continuous fun l : X → ℝ => ‖∑ i, l i • p i (f i)‖ := by fun_prop
    obtain ⟨l, hl, h⟩ := (isCompact_stdSimplex ℝ X).exists_isMinOn hne hcont.continuousOn
    exact ⟨l, hl, fun l' hl' => h hl'⟩
  choose L hL1 hL2 using h1
  obtain ⟨f, hf⟩ := Finite.exists_min fun f => ‖∑ i, L f i • p i (f i)‖
  have best : ∀ (g : X → Fin c) (l' : X → ℝ), l' ∈ stdSimplex ℝ X → ‖∑ i, L f i • p i (f i)‖ ≤ ‖∑ i, l' i • p i (g i)‖ :=
    fun g l' hl' => (hf g).trans (hL2 g l' hl')
  refine ⟨f, L f, hL1 f, ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ i, L f i • p i (f i) := ⟨_, rfl⟩
  rw [← hz] at best ⊢
  by_contra hz0
  have hzpos : 0 < ‖z‖^2 := by have := norm_pos_iff.mpr hz0; positivity
  -- weights representing `z` with a zero coordinate
  obtain ⟨m, hm, hmz, i0, hi0⟩ : ∃ m ∈ stdSimplex ℝ X, ∑ i, m i • p i (f i) = z ∧ ∃ i0, m i0 = 0 := by
    by_cases hex : ∃ i0, L f i0 = 0
    · exact ⟨L f, hL1 f, hz.symm, hex⟩
    push Not at hex
    have hpos : ∀ i, 0 < L f i := fun i => lt_of_le_of_ne ((hL1 f).1 i) (hex i).symm
    have hge : ∀ i, ‖z‖^2 ≤ inner ℝ z (p i (f i)) := by
      intro i
      have := min_inner (z := z) (w := p i (f i)) (by
        intro s s0 s1
        have e : z + s • (p i (f i) - z) = ∑ j, ((1-s) • L f + s • Pi.single i (1:ℝ) : X → ℝ) j • p j (f j) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, sum_add_distrib, mul_smul, ← smul_sum]
          rw [← hz]
          have : ∑ j, (Pi.single i (1:ℝ) : X → ℝ) j • p j (f j) = p i (f i) := by
            rw [sum_eq_single i]
            · simp
            · intro b _ hb; simp [hb]
            · simp
          rw [this]; module
        rw [e]
        exact best f _ (convex_stdSimplex ℝ X (hL1 f) (single_mem_stdSimplex ℝ i) (by linarith) s0.le (by ring)))
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at this; linarith
    have heq : ∀ i, inner ℝ z (p i (f i)) = ‖z‖^2 := by
      have hsum : ∑ i, L f i * (inner ℝ z (p i (f i)) - ‖z‖^2) = 0 := by
        have : inner ℝ z z = ∑ i, L f i * inner ℝ z (p i (f i)) := by
          nth_rewrite 2 [hz]; rw [inner_sum]; simp only [real_inner_smul_right]
        simp only [mul_sub, sum_sub_distrib, ← this, ← sum_mul, (hL1 f).2, real_inner_self_eq_norm_sq]; ring
      intro i
      have := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hpos i).le (sub_nonneg.mpr (hge i))).mp hsum i (mem_univ i)
      have := (mul_eq_zero.mp this).resolve_left (hpos i).ne'; linarith
    have hdep : ¬ LinearIndependent ℝ fun i => p i (f i) := fun h => by
      have := h.fintype_card_le_finrank; omega
    obtain ⟨μ, hμ, i1, hi1⟩ := Fintype.not_linearIndependent_iff.mp hdep
    have hμ0 : ∑ i, μ i = 0 := by
      have : inner ℝ z (∑ i, μ i • p i (f i)) = 0 := by rw [hμ, inner_zero_right]
      rw [inner_sum] at this
      simp only [real_inner_smul_right, heq, ← sum_mul] at this
      exact (mul_eq_zero.mp this).resolve_right hzpos.ne'
    obtain ⟨i2, hi2⟩ : ∃ i, 0 < μ i := by
      by_contra hh; push Not at hh
      exact hi1 ((sum_eq_zero_iff_of_nonpos fun i _ => hh i).mp hμ0 i1 (mem_univ _))
    obtain ⟨i3, hi3⟩ := Finite.exists_max fun i => μ i / L f i
    have ht : 0 < μ i3 / L f i3 := lt_of_lt_of_le (div_pos hi2 (hpos i2)) (hi3 i2)
    obtain ⟨t, ht'⟩ : ∃ t, t = (μ i3 / L f i3)⁻¹ := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht']; positivity
    refine ⟨fun i => L f i - t * μ i, ⟨fun i => ?_, ?_⟩, ?_, i3, ?_⟩
    · have h1 : μ i ≤ (μ i3 / L f i3) * L f i := by
        have := hi3 i; rwa [div_le_iff₀ (hpos i)] at this
      have h2 := mul_le_mul_of_nonneg_left h1 ht0.le
      rw [← mul_assoc, ht', inv_mul_cancel₀ ht.ne', one_mul] at h2
      rw [ht']; linarith
    · rw [sum_sub_distrib, ← mul_sum, hμ0, mul_zero, sub_zero]; exact (hL1 f).2
    · simp only [sub_smul, sum_sub_distrib, mul_smul, ← smul_sum, hμ, smul_zero, sub_zero]; exact hz.symm
    · have h3 : 0 < μ i3 := by
        have := mul_pos ht (hpos i3); rwa [div_mul_cancel₀ _ (hpos i3).ne'] at this
      show L f i3 - t * μ i3 = 0
      rw [ht', inv_div, div_mul_cancel₀ _ h3.ne', sub_self]
  -- change the colour of `i0`
  obtain ⟨j, hj⟩ : ∃ j, inner ℝ z (p i0 j) ≤ 0 := by
    by_contra hh; push Not at hh
    have h1 : 0 < ∑ j, inner ℝ z (p i0 j) := sum_pos (fun j _ => hh j) univ_nonempty
    rw [← inner_sum, h0, inner_zero_right] at h1; exact lt_irrefl _ h1
  have := min_inner (z := z) (w := p i0 j) (by
    intro s s0 s1
    have e : z + s • (p i0 j - z) = ∑ i, ((1-s) • m + s • Pi.single i0 (1:ℝ) : X → ℝ) i • p i (Function.update f i0 j i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, sum_add_distrib, mul_smul, ← smul_sum]
      have h1 : ∑ i, m i • p i (Function.update f i0 j i) = z := by
        rw [← hmz]; refine sum_congr rfl fun i _ => ?_
        by_cases h : i = i0
        · subst h; rw [hi0, zero_smul, zero_smul]
        · rw [Function.update_of_ne h]
      have h2 : ∑ i, (Pi.single i0 (1:ℝ) : X → ℝ) i • p i (Function.update f i0 j i) = p i0 j := by
        rw [sum_eq_single i0]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [h1, h2]; module
    rw [e]
    exact best _ _ (convex_stdSimplex ℝ X hm (single_mem_stdSimplex ℝ i0) (by linarith) s0.le (by ring)))
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at this; linarith

/-- **Tverberg's theorem**: `(c-1)(k+1)+1` points in `ℝ^k` split into `c` parts whose convex hulls share a point -/
theorem tverberg {k c : ℕ} (hc : 0 < c) (A : X → Fin k → ℝ) (hN : (c-1)*(k+1) + 1 ≤ Fintype.card X) :
    ∃ (f : X → Fin c) (t : Fin k → ℝ) (P : Fin c → X → ℝ), ∀ j, P j ∈ stdSimplex ℝ X ∧ (∀ x, P j x ≠ 0 → f x = j) ∧
      ∀ i, ∑ x, P j x * A x i = t i := by
  obtain ⟨r, rfl⟩ : ∃ r, c = r+1 := ⟨c-1, by omega⟩
  let hat : X → Option (Fin k) → ℝ := fun x o => o.elim 1 (A x)
  let v : Fin (r+1) → Fin r → ℝ := fun j => Fin.lastCases (motive := fun _ => Fin r → ℝ) (fun _ => -1) (fun j' => Pi.single j' 1) j
  have v1 : v (Fin.last r) = fun _ => -1 := by simp [v]
  have v2 : ∀ j : Fin r, v j.castSucc = Pi.single j 1 := fun j => by simp [v]
  let p : X → Fin (r+1) → EuclideanSpace ℝ (Fin r × Option (Fin k)) := fun x j => WithLp.toLp 2 fun q => v j q.1 * hat x q.2
  obtain ⟨f, l, hl, h⟩ := colourful (X := X) (by omega) p (by
    intro x; ext q
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply, p]
    rw [← sum_mul, Fin.sum_univ_castSucc, v1]
    simp only [v2, Pi.single_apply]; simp) (by
    rw [finrank_euclideanSpace]; simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    rw [Nat.add_sub_cancel] at hN; exact hN)
  -- the sums over the parts agree
  let S : Fin (r+1) → Option (Fin k) → ℝ := fun j o => ∑ x, if f x = j then l x * hat x o else 0
  have hS : ∀ j o, S j o = S (Fin.last r) o := by
    intro j o
    refine Fin.lastCases rfl (fun j => ?_) j
    have := congrArg (fun e : EuclideanSpace ℝ (Fin r × Option (Fin k)) => e (j, o)) h
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, p] at this
    have e : ∀ x, l x * (v (f x) j * hat x o) = (if f x = j.castSucc then l x * hat x o else 0) - (if f x = Fin.last r then l x * hat x o else 0) := by
      intro x
      refine Fin.lastCases (motive := fun i => l x * (v i j * hat x o) = (if i = j.castSucc then l x * hat x o else 0) - (if i = Fin.last r then l x * hat x o else 0)) ?_ (fun i => ?_) (f x)
      · rw [v1]; simp [(Fin.castSucc_lt_last j).ne']
      · rw [v2]; by_cases h : j = i
        · subst h; simp [(Fin.castSucc_lt_last j).ne]
        · simp [Pi.single_apply, h, (Fin.castSucc_lt_last i).ne, Ne.symm h]
    simp only [e, sum_sub_distrib] at this
    exact sub_eq_zero.mp this
  obtain ⟨w, hw⟩ : ∃ w, w = S (Fin.last r) none := ⟨_, rfl⟩
  have hw1 : ∀ j, ∑ x, (if f x = j then l x else 0) = w := by
    intro j; rw [hw, ← hS j]; simp [S, hat]
  have hw0 : 0 < w := by
    have h1 : ∑ j, ∑ x, (if f x = j then l x else 0) = 1 := by rw [sum_comm]; simpa using hl.2
    simp only [hw1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    by_contra hn
    have : ((r+1:ℕ):ℝ) * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hn)
    linarith
  refine ⟨f, fun i => S (Fin.last r) (some i) / w, fun j x => (if f x = j then l x else 0) / w, fun j => ⟨⟨fun x => ?_, ?_⟩, fun x hx => ?_, fun i => ?_⟩⟩
  · exact div_nonneg (by split_ifs; exacts [hl.1 x, le_rfl]) hw0.le
  · rw [← sum_div, hw1, div_self hw0.ne']
  · by_contra hn; exact hx (by simp [hn])
  · show ∑ x, (if f x = j then l x else 0) / w * A x i = S (Fin.last r) (some i) / w
    rw [← hS j, sum_div]; refine sum_congr rfl fun x _ => ?_
    simp only [hat, Option.elim]; split_ifs <;> ring

end Tverberg

/-! ### Exponential families -/

section Family
variable {X : Type*} [Fintype X]

/-- normalising constant -/
noncomputable def Z {k : ℕ} (ν : X → ℝ) (A : X → Fin k → ℝ) (θ : Fin k → ℝ) : ℝ := ∑ x, ν x * exp (∑ i, θ i * A x i)

/-- the member `Q_θ` of the exponential family with reference measure `ν` and sufficient statistic `A` -/
noncomputable def Q {k : ℕ} (ν : X → ℝ) (A : X → Fin k → ℝ) (θ : Fin k → ℝ) (x : X) : ℝ := ν x * exp (∑ i, θ i * A x i) / Z ν A θ

/-- Kullback–Leibler divergence `D(P‖R)`, for positive `R` -/
noncomputable def KL (P R : X → ℝ) : ℝ := ∑ x, P x * log (P x / R x)

/-- `D_E(P) = inf_{Q ∈ E} D(P‖Q)` -/
noncomputable def DE {k : ℕ} (ν : X → ℝ) (A : X → Fin k → ℝ) (P : X → ℝ) : ℝ := ⨅ θ, KL P (Q ν A θ)

/-- the largest divergence from the family, over all probability distributions -/
noncomputable def maxDiv {k : ℕ} (ν : X → ℝ) (A : X → Fin k → ℝ) : ℝ := ⨆ P : stdSimplex ℝ X, DE ν A P

variable [Nonempty X] {k : ℕ} {ν : X → ℝ} (hν : ∀ x, 0 < ν x) (A : X → Fin k → ℝ)
include hν

lemma Z_pos (θ) : 0 < Z ν A θ := sum_pos (fun x _ => mul_pos (hν x) (exp_pos _)) univ_nonempty
lemma Q_pos (θ x) : 0 < Q ν A θ x := div_pos (mul_pos (hν x) (exp_pos _)) (Z_pos hν A θ)
lemma Q_sum (θ) : ∑ x, Q ν A θ x = 1 := by unfold Q; rw [← sum_div]; exact div_self (Z_pos hν A θ).ne'
omit [Nonempty X] hν in
lemma P_le_one {P : X → ℝ} (hP : P ∈ stdSimplex ℝ X) (x : X) : P x ≤ 1 := by
  rw [← hP.2]; exact single_le_sum (fun y _ => hP.1 y) (mem_univ x)

omit [Nonempty X] hν in
/-- log-sum inequality on a set carrying `P` -/
lemma logsum {P R : X → ℝ} (hP : P ∈ stdSimplex ℝ X) (hR : ∀ x, 0 < R x) (T : Finset X) (hT : ∀ x, P x ≠ 0 → x ∈ T) :
    - log (∑ x ∈ T, R x) ≤ KL P R := by
  classical
  have hTn : T.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    have : ∑ x, P x = 0 := sum_eq_zero fun x _ => by by_contra hx; have := hT x hx; rw [h] at this; simp at this
    rw [hP.2] at this; exact one_ne_zero this
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ x ∈ T, R x := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact sum_pos (fun x _ => hR x) hTn
  rw [← hs]
  have key : ∀ x, P x * (-log s) + (P x - (if x ∈ T then R x else 0) / s) ≤ P x * log (P x / R x) := by
    intro x
    by_cases hx : P x = 0
    · rw [hx]; simp only [zero_mul, zero_sub, zero_add, Left.neg_nonpos_iff]
      split_ifs
      · exact div_nonneg (hR x).le hs0.le
      · simp
    · have hp : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm hx)
      rw [if_pos (hT x hx)]
      have h1 := log_le_sub_one_of_pos (show 0 < R x / (s * P x) by have := hR x; positivity)
      rw [log_div (hR x).ne' (by positivity), log_mul hs0.ne' hp.ne'] at h1
      rw [log_div hp.ne' (hR x).ne']
      have h2 := mul_le_mul_of_nonneg_left h1 hp.le
      have h3 : P x * (R x / (s * P x) - 1) = R x / s - P x := by field_simp
      rw [h3] at h2; nlinarith
  have := sum_le_sum fun x (_ : x ∈ univ) => key x
  rw [sum_add_distrib, ← sum_mul, hP.2, sum_sub_distrib, hP.2, ← sum_div, sum_ite_mem, univ_inter, ← hs, div_self hs0.ne'] at this
  unfold KL; linarith

lemma KL_nonneg {P : X → ℝ} (hP : P ∈ stdSimplex ℝ X) (θ) : 0 ≤ KL P (Q ν A θ) := by
  have := logsum hP (Q_pos hν A θ) univ (fun x _ => mem_univ x)
  rwa [Q_sum hν, log_one, neg_zero] at this

lemma DE_le {P : X → ℝ} (hP : P ∈ stdSimplex ℝ X) (θ) : DE ν A P ≤ KL P (Q ν A θ) :=
  ciInf_le ⟨0, by rintro _ ⟨θ, rfl⟩; exact KL_nonneg hν A hP θ⟩ θ

lemma DE_bdd : BddAbove (Set.range fun P : stdSimplex ℝ X => DE ν A P) := by
  refine ⟨∑ x, |log (Q ν A 0 x)|, ?_⟩
  rintro _ ⟨P, rfl⟩
  refine (DE_le hν A P.2 0).trans (sum_le_sum fun x _ => ?_)
  have h1 := P.2.1 x; have h2 := P_le_one P.2 x
  by_cases hx : P.1 x = 0
  · rw [hx]; simp
  · have hp : 0 < P.1 x := lt_of_le_of_ne h1 (Ne.symm hx)
    rw [log_div hx (Q_pos hν A 0 x).ne']
    have h3 := log_nonpos h1 h2
    have h4 := neg_abs_le (log (Q ν A 0 x)); have h5 := abs_nonneg (log (Q ν A 0 x))
    calc _ ≤ P.1 x * |log (Q ν A 0 x)| := mul_le_mul_of_nonneg_left (by linarith) h1
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h2 h5
      _ = _ := one_mul _

/-- distributions with the same mean differ in divergence by an amount independent of `θ` -/
lemma KL_same {P : X → ℝ} (hP : P ∈ stdSimplex ℝ X) {t : Fin k → ℝ} (ht : ∀ i, ∑ x, P x * A x i = t i) (θ) :
    KL P (Q ν A θ) = ∑ x, P x * log (P x / ν x) - ∑ i, θ i * t i + log (Z ν A θ) := by
  have h1 : ∀ x, P x * log (P x / Q ν A θ x) = P x * log (P x / ν x) - P x * (∑ i, θ i * A x i) + P x * log (Z ν A θ) := by
    intro x
    by_cases hx : P x = 0
    · simp [hx]
    · unfold Q
      rw [log_div hx (div_pos (mul_pos (hν x) (exp_pos _)) (Z_pos hν A θ)).ne', log_div (mul_pos (hν x) (exp_pos _)).ne' (Z_pos hν A θ).ne',
        log_mul (hν x).ne' (exp_pos _).ne', log_exp, log_div hx (hν x).ne']; ring
  unfold KL
  rw [sum_congr rfl fun x _ => h1 x, sum_add_distrib, sum_sub_distrib, ← sum_mul, hP.2, one_mul]
  congr 2
  simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← ht, mul_sum]; exact sum_congr rfl fun x _ => by ring

/-- **Lower bound**: some distribution has divergence at least `log c` from every member of the family -/
theorem lower {c : ℕ} (hc : 0 < c) (hN : (c-1)*(k+1) + 1 ≤ Fintype.card X) :
    ∃ P ∈ stdSimplex ℝ X, ∀ θ, log c ≤ KL P (Q ν A θ) := by
  classical
  haveI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  obtain ⟨f, t, P, h⟩ := tverberg hc A hN
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ∑ x, P j x * log (P j x / ν x)
  refine ⟨P j, (h j).1, fun θ => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, ∑ x ∈ univ.filter (fun x => f x = i), Q ν A θ x ≤ 1/c := by
    by_contra hh; push Not at hh
    have h1 : ∑ i : Fin c, (1/c : ℝ) < ∑ i, ∑ x ∈ univ.filter (fun x => f x = i), Q ν A θ x := sum_lt_sum_of_nonempty univ_nonempty fun i _ => hh i
    rw [sum_fiberwise, Q_sum hν] at h1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [mul_one_div_cancel (by exact_mod_cast hc.ne')] at h1; exact lt_irrefl _ h1
  have h2 := logsum (h i).1 (Q_pos hν A θ) (univ.filter fun x => f x = i) (fun x hx => by simpa using (h i).2.1 x hx)
  have hne : ∃ x, P i x ≠ 0 := by
    by_contra hh; push Not at hh
    have := (h i).1.2; simp [hh] at this
  have h3 : 0 < ∑ x ∈ univ.filter (fun x => f x = i), Q ν A θ x := by
    obtain ⟨x, hx⟩ := hne
    exact sum_pos (fun x _ => Q_pos hν A θ x) ⟨x, by simpa using (h i).2.1 x hx⟩
  have h4 := log_le_log h3 hi
  rw [one_div, log_inv] at h4
  have h5 := KL_same hν A (h i).1 (h i).2.2 θ
  have h6 := KL_same hν A (h j).1 (h j).2.2 θ
  have h7 := hj i
  linarith

theorem lower' {c : ℕ} (hc : 0 < c) (hN : (c-1)*(k+1) + 1 ≤ Fintype.card X) : log c ≤ maxDiv ν A := by
  obtain ⟨P, hP, h⟩ := lower hν A hc hN
  exact (le_ciInf h).trans (le_ciSup (DE_bdd hν A) ⟨P, hP⟩)

end Family

/-! ### Partition models attain the bound -/

/-- statistic of the partition of `Fin N` into residue classes mod `k+1` -/
def partA (N k : ℕ) : Fin N → Fin k → ℝ := fun x i => if x.val % (k+1) = i.val + 1 then 1 else 0

lemma part_dim {N k : ℕ} (h : k < N) : Module.finrank ℝ (vectorSpan ℝ (Set.range (partA N k))) = k := by
  have : vectorSpan ℝ (Set.range (partA N k)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin k)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 := vsub_mem_vectorSpan ℝ (Set.mem_range_self (f := partA N k) ⟨i.val+1, by omega⟩) (Set.mem_range_self (f := partA N k) ⟨0, by omega⟩)
    refine Set.mem_of_eq_of_mem ?_ h1
    funext j
    have hi := i.2
    simp only [partA, Pi.basisFun_apply, Pi.single_apply, vsub_eq_sub, Pi.sub_apply, Nat.zero_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    by_cases h : j = i
    · subst h; simp
    · have : ¬ i.val + 1 = j.val + 1 := fun e => h (Fin.ext (by omega))
      have h2 : ¬ i.val = j.val := fun e => h (Fin.ext e.symm)
      simp [h, h2]
  rw [this, finrank_top, Module.finrank_fin_fun]

theorem upper {N k c : ℕ} (hk : k < N) (hc : N ≤ c*(k+1)) (P : Fin N → ℝ) (hP : P ∈ stdSimplex ℝ (Fin N)) :
    DE (fun _ => 1) (partA N k) P ≤ log c := by
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hc0 : 0 < c := by by_contra h; have : c = 0 := by omega
                         subst this; omega
  apply le_of_forall_pos_le_add
  intro ε hε
  let b : Fin N → ℕ := fun x => x.val % (k+1)
  have hb : ∀ x, b x < k+1 := fun x => Nat.mod_lt _ (by omega)
  let B : ℕ → Finset (Fin N) := fun j => univ.filter fun x => b x = j
  have hB0 : ∀ j < k+1, 0 < #(B j) := fun j hj => card_pos.mpr ⟨⟨j, by omega⟩, by simp [B, b, Nat.mod_eq_of_lt hj]⟩
  have hBc : ∀ j, #(B j) ≤ c := by
    intro j
    have : #(B j) ≤ #(range c) := card_le_card_of_injOn (fun x => x.val / (k+1)) (by
      intro x _; simp only [coe_range, Set.mem_Iio]
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact x.2.trans_le hc) (by
      intro x hx y hy e
      simp only [B, b, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      have h1 := Nat.div_add_mod x.val (k+1); have h2 := Nat.div_add_mod y.val (k+1)
      simp only at e
      rw [hx, e] at h1; rw [hy] at h2; exact Fin.ext (by omega))
    simpa using this
  let w : ℕ → ℝ := fun j => ∑ x ∈ B j, P x
  let a : ℝ := exp (-ε)
  have ha0 : 0 < a := exp_pos _
  have ha1 : a < 1 := by simp only [a]; rw [exp_lt_one_iff]; linarith
  let w' : ℕ → ℝ := fun j => a * w j + (1-a)/(k+1)
  have hw : ∀ j, 0 ≤ w j := fun j => sum_nonneg fun x _ => hP.1 x
  have hw' : ∀ j, 0 < w' j := fun j => add_pos_of_nonneg_of_pos (mul_nonneg ha0.le (hw j)) (div_pos (by linarith) (by positivity))
  let g : ℕ → ℝ := fun j => w' j / #(B j)
  have hg : ∀ j < k+1, 0 < g j := fun j hj => div_pos (hw' j) (by exact_mod_cast hB0 j hj)
  let θ : Fin k → ℝ := fun i => log (g (i.val+1)) - log (g 0)
  have hexp : ∀ x : Fin N, exp (∑ i, θ i * partA N k x i) = g (b x) / g 0 := by
    intro x
    have h0 := hg 0 (by omega); have h1 := hg (b x) (hb x)
    rw [← exp_log (div_pos h1 h0), log_div h1.ne' h0.ne']
    congr 1
    by_cases hx : b x = 0
    · rw [hx, sub_self]
      refine sum_eq_zero fun i _ => ?_
      have : ¬ x.val % (k+1) = i.val + 1 := by have : x.val % (k+1) = 0 := hx
                                               omega
      simp [partA, this]
    · rw [sum_eq_single ⟨b x - 1, by have := hb x; omega⟩]
      · have h2 : b x - 1 + 1 = b x := by omega
        have h3 : x.val % (k+1) = b x - 1 + 1 := h2.symm
        simp only [θ, partA]; rw [if_pos h3, h2, mul_one]
      · intro i _ hi
        have : ¬ x.val % (k+1) = i.val + 1 := fun e => hi (Fin.ext (by simp only; show _ = x.val % (k+1) - 1; omega))
        simp [partA, this]
      · simp
  have hsum : ∑ x, g (b x) = 1 := by
    have h1 : ∑ x : Fin N, g (b x) = ∑ j ∈ range (k+1), ∑ x ∈ B j, g (b x) :=
      (sum_fiberwise_of_maps_to (fun x _ => mem_range.mpr (hb x)) _).symm
    have h2 : ∀ j ∈ range (k+1), ∑ x ∈ B j, g (b x) = w' j := by
      intro j hj
      rw [sum_congr rfl fun x hx => by rw [show b x = j by simpa [B] using hx], sum_const, nsmul_eq_mul]
      have : (0:ℝ) < #(B j) := by exact_mod_cast hB0 j (mem_range.mp hj)
      simp only [g]; field_simp
    have h3 : ∑ j ∈ range (k+1), w j = 1 := by
      rw [← hP.2]; exact sum_fiberwise_of_maps_to (fun x _ => mem_range.mpr (hb x)) _
    rw [h1, sum_congr rfl h2, sum_add_distrib, ← mul_sum, h3, sum_const, card_range, nsmul_eq_mul]
    push_cast; field_simp; ring
  have hQ : ∀ x, Q (fun _ => 1) (partA N k) θ x = g (b x) := by
    intro x
    have h0 := hg 0 (by omega)
    unfold Q Z
    simp only [hexp, one_mul]
    rw [← sum_div, hsum]; field_simp
  refine (DE_le (fun _ => one_pos) _ hP θ).trans ?_
  have : ∀ x, P x * log (P x / Q (fun _ => 1) (partA N k) θ x) ≤ P x * (log c + ε) := by
    intro x
    by_cases hx : P x = 0
    · simp [hx]
    have hp : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm hx)
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [hQ]
    have hBx : (0:ℝ) < #(B (b x)) := by exact_mod_cast hB0 _ (hb x)
    have h1 : P x ≤ w (b x) := single_le_sum (fun y _ => hP.1 y) (by simp [B])
    have h2 : a * P x ≤ w' (b x) := by
      have := mul_le_mul_of_nonneg_left h1 ha0.le
      have h3 : 0 ≤ (1-a)/(k+1) := div_nonneg (by linarith) (by positivity)
      simp only [w']; linarith
    have h4 : P x / g (b x) ≤ c * exp ε := by
      simp only [g]
      rw [div_div_eq_mul_div, div_le_iff₀ (hw' _)]
      have h5 : exp ε * a = 1 := by simp only [a]; rw [← exp_add]; simp
      have h6 : ((#(B (b x)) : ℕ):ℝ) ≤ c := by exact_mod_cast hBc _
      calc P x * #(B (b x)) ≤ P x * c := mul_le_mul_of_nonneg_left h6 hp.le
        _ = c * exp ε * (a * P x) := by linear_combination (-(P x * c)) * h5
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc _ ≤ log (c * exp ε) := log_le_log (div_pos hp (hg _ (hb x))) h4
      _ = _ := by rw [log_mul (by exact_mod_cast hc0.ne') (exp_pos _).ne', log_exp]
  refine (sum_le_sum fun x _ => this x).trans (le_of_eq ?_)
  rw [← sum_mul, hP.2, one_mul]

/-- **Theorem** (numerical part of Rauh's conjecture). For `0 ≤ k < N`, the least value of the largest divergence, over all
`k`-dimensional exponential families on `N` states with positive reference measure, is `log ⌈N/(k+1)⌉`, and it is attained. -/
theorem main (N k : ℕ) (hk : k < N) :
    IsLeast {d : ℝ | ∃ (ν : Fin N → ℝ) (A : Fin N → Fin k → ℝ), (∀ x, 0 < ν x) ∧
      Module.finrank ℝ (vectorSpan ℝ (Set.range A)) = k ∧ d = maxDiv ν A} (log ⌈(N:ℝ)/(k+1)⌉₊) := by
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ⌈(N:ℝ)/(k+1)⌉₊ := ⟨_, rfl⟩
  rw [← hc]
  have hk1 : (0:ℝ) < k+1 := by positivity
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hc0 : 0 < c := by rw [hc]; exact Nat.ceil_pos.mpr (div_pos hN0 hk1)
  have h1 : N ≤ c*(k+1) := by
    have := Nat.le_ceil ((N:ℝ)/(k+1)); rw [← hc, div_le_iff₀ hk1] at this; exact_mod_cast this
  have h2 : (c-1)*(k+1) + 1 ≤ N := by
    have h3 : ((c-1:ℕ):ℝ) < (N:ℝ)/(k+1) := Nat.lt_ceil.mp (by rw [← hc]; omega)
    rw [lt_div_iff₀ hk1] at h3
    have : (c-1)*(k+1) < N := by exact_mod_cast h3
    omega
  constructor
  · refine ⟨fun _ => 1, partA N k, fun _ => one_pos, part_dim hk, le_antisymm ?_ ?_⟩
    · exact lower' (fun _ => one_pos) _ hc0 (by rwa [Fintype.card_fin])
    · have : Nonempty (stdSimplex ℝ (Fin N)) := ⟨⟨_, single_mem_stdSimplex ℝ ⟨0, by omega⟩⟩⟩
      exact ciSup_le fun P => upper hk h1 P.1 P.2
  · rintro d ⟨ν, A, hν, _, rfl⟩
    exact lower' hν A hc0 (by rwa [Fintype.card_fin])

end Rauh

#print axioms Rauh.main
