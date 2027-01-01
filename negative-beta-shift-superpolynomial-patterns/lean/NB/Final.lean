import NB.Direct

namespace NB
open Classical MeasureTheory Polynomial

lemma T_eq_dv {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    T β x = dv (decide (⌊β * x⌋ = 1)) - β * x := by
  have hb : 0 < β := by linarith
  have := dv_digit hβ1 hβ2 h0 h1
  rw [eq_div_iff hb.ne'] at this; linarith

lemma iter_formula {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    ∀ k, (T β)^[k] x = (-β)^k * x +
      ∑ j ∈ Finset.range k, dv (itin β x j) * (-β)^(k - 1 - j) := by
  have m := orbit_mem hβ1 hβ2 h0 h1
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', T_eq_dv hβ1 hβ2 (m k).1 (m k).2, ih,
      Finset.sum_range_succ]
    have hs : ∑ j ∈ Finset.range k, dv (itin β x j) * (-β)^(k + 1 - 1 - j)
        = (-β) * ∑ j ∈ Finset.range k, dv (itin β x j) * (-β)^(k - 1 - j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, pow_succ]; ring
    rw [hs, show k + 1 - 1 - k = 0 by omega]
    have : itin β x k = decide (⌊β * (T β)^[k] x⌋ = 1) := rfl
    rw [this, ih]; ring

noncomputable def Qp (p : ℕ) (w : ℕ → Bool) : ℝ[X] :=
  (-X)^p + ∑ j ∈ Finset.range p, C (dv (w j)) * (-X)^(p - 1 - j) - 1

lemma negX_pow (m : ℕ) : ((-X : ℝ[X]))^m = C ((-1)^m) * X^m := by
  rw [neg_pow, C_pow, C_neg, C_1]

lemma Qp_coeff (p : ℕ) (hp : 1 ≤ p) (w : ℕ → Bool) : (Qp p w).coeff p = (-1)^p := by
  simp only [Qp, coeff_sub, coeff_add, finsetSum_coeff, negX_pow, coeff_C_mul, coeff_X_pow,
    coeff_one]
  rw [Finset.sum_eq_zero (fun j hj => by
    rw [Finset.mem_range] at hj; rw [if_neg (by omega)]; ring)]
  have : (if p = 0 then (1:ℝ) else 0) = 0 := if_neg (by omega)
  simp [this]

lemma Qp_ne (p : ℕ) (hp : 1 ≤ p) (w : ℕ → Bool) : Qp p w ≠ 0 := by
  intro h
  have := Qp_coeff p hp w
  rw [h, coeff_zero] at this
  have h2 : ((-1:ℝ))^p ≠ 0 := pow_ne_zero _ (by norm_num)
  exact h2 this.symm

lemma Qp_eval (p : ℕ) (w : ℕ → Bool) (β : ℝ) :
    (Qp p w).eval β = (-β)^p + ∑ j ∈ Finset.range p, dv (w j) * (-β)^(p - 1 - j) - 1 := by
  simp [Qp, eval_finsetSum]

lemma bad_countable : {β : ℝ | 1 < β ∧ β < 2 ∧ ∃ p, 1 ≤ p ∧ (T β)^[p] 1 = 1}.Countable := by
  have hsub : {β : ℝ | 1 < β ∧ β < 2 ∧ ∃ p, 1 ≤ p ∧ (T β)^[p] 1 = 1} ⊆
      ⋃ p : ℕ, ⋃ w : Fin (p+1) → Bool,
        {β | IsRoot (Qp (p+1) (fun j => if h : j < p + 1 then w ⟨j, h⟩ else false)) β} := by
    rintro β ⟨hβ1, hβ2, p, hp, hT⟩
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    refine Set.mem_iUnion.2 ⟨q, Set.mem_iUnion.2 ⟨fun j => itin β 1 j, ?_⟩⟩
    simp only [Set.mem_setOf_eq, IsRoot, Qp_eval]
    have hf := iter_formula hβ1 hβ2 (x := 1) one_pos le_rfl (q+1)
    rw [hT, mul_one] at hf
    have : ∑ j ∈ Finset.range (q+1),
        dv (if h : j < q + 1 then (fun j : Fin (q+1) => itin β 1 j) ⟨j, h⟩ else false) *
          (-β)^(q + 1 - 1 - j)
        = ∑ j ∈ Finset.range (q+1), dv (itin β 1 j) * (-β)^(q + 1 - 1 - j) := by
      apply Finset.sum_congr rfl
      intro j hj; rw [Finset.mem_range] at hj; simp [hj]
    rw [this]; linarith
  refine Set.Countable.mono hsub (Set.countable_iUnion (fun p => Set.countable_iUnion (fun w => ?_)))
  exact (finite_setOfPred_isRoot (Qp_ne _ (by omega) _)).countable

lemma good_beta2 {b : ℝ} (hb : 1 < b) :
    ∃ β, 1 < β ∧ β < b ∧ β * β < β + 1 ∧ β < 2 ∧ ∀ p, 1 ≤ p → (T β)^[p] 1 ≠ 1 := by
  set S := {β : ℝ | 1 < β ∧ β < 2 ∧ ∃ p, 1 ≤ p ∧ (T β)^[p] 1 = 1}
  have hS : S.Countable := bad_countable
  set c := min b (3/2)
  have hc : 1 < c := lt_min hb (by norm_num)
  have h0 : volume S = 0 := hS.measure_zero volume
  by_contra hno
  push Not at hno
  have hsub : Set.Ioo 1 c ⊆ S := by
    intro β hβ
    have h1 : β < b := lt_of_lt_of_le hβ.2 (min_le_left _ _)
    have h2 : β < 3/2 := lt_of_lt_of_le hβ.2 (min_le_right _ _)
    have hb2 : β < 2 := by linarith
    have hb1 : 1 < β := hβ.1
    obtain ⟨p, hp, hT⟩ := hno β hb1 h1 (by nlinarith) hb2
    exact ⟨hb1, hb2, p, hp, hT⟩
  have := measure_mono (μ := volume) hsub
  rw [h0, Real.volume_Ioo] at this
  have : ENNReal.ofReal (c - 1) = 0 := le_antisymm this bot_le
  rw [ENNReal.ofReal_eq_zero] at this
  linarith

lemma oracle_of_U (hU : HypU) : Oracle := by
  intro b hb
  obtain ⟨β, hβ1, hβb, hβφ, hβ2, hper⟩ := good_beta2 hb
  exact ⟨β, hβ1, hβb, hβφ, fun w hw => realise_direct hβ1 hβ2 (hU β hβ1 hβ2) hper hw⟩

/-- **Main theorem.** Assuming only (U) — d_{−β}(1) > u for 1 < β < 2 (Liao–Steiner;
Steiner arXiv 1112.1183 eq. (1.5)) — the number c_n of permutations π ∈ S_n with
B⁻(π) = 1 grows faster than every polynomial. -/
theorem charlier_steiner_not_polynomial (hU : HypU) :
    ∀ C d : ℕ, ∃ N, ∀ n ≥ N, C * n^d < cn n :=
  cn_superpoly_of_oracle (oracle_of_U hU)

end NB
