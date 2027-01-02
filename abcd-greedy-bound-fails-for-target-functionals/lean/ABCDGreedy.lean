import Mathlib
set_option linter.unusedSectionVars false

/-!
# ABCD-Strategy (Agrawal et al., AISTATS 2019): the finite part of the counterexample

Sample space: orientations (o_AB, o_CD, o_EF) ∈ Bool³ of three disjoint edges.
Prior: o_AB, o_CD uniform iid; P(o_EF = f) = 1/2 + ε where f = (o_AB == o_CD).
-/

open Real Finset

namespace ABCD

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- Law of a finite random variable. -/
noncomputable def law (p : Ω → ℝ) (X : Ω → α) (x : α) : ℝ :=
  ∑ ω, if X ω = x then p ω else 0

/-- Mutual information (in nats) of two finite random variables. -/
noncomputable def mi (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  ∑ x, ∑ y, law p (fun ω => (X ω, Y ω)) (x, y) *
    log (law p (fun ω => (X ω, Y ω)) (x, y) / (law p X x * law p Y y))

lemma law_marg_left (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (y : β) :
    ∑ x, law p (fun ω => (X ω, Y ω)) (x, y) = law p Y y := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  by_cases h : Y ω = y
  · simp [h]
  · simp [h]

/-- If `Z` is independent of `(X, Y)`, then `I(X; (Y, Z)) = I(X; Y)`. -/
theorem mi_indep (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hind : ∀ x y z, law p (fun ω => (X ω, (Y ω, Z ω))) (x, (y, z)) =
      law p (fun ω => (X ω, Y ω)) (x, y) * law p Z z)
    (hZ : ∑ z, law p Z z = 1) :
    mi p X (fun ω => (Y ω, Z ω)) = mi p X Y := by
  have hYZ : ∀ y z, law p (fun ω => (Y ω, Z ω)) (y, z) = law p Y y * law p Z z := by
    intro y z
    have h1 := law_marg_left p X (fun ω => (Y ω, Z ω)) (y, z)
    rw [← h1]
    simp_rw [hind]
    rw [← Finset.sum_mul, law_marg_left]
  unfold mi
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [hind, hYZ]
  have : ∀ z, law p (fun ω => (X ω, Y ω)) (x, y) * law p Z z *
      log (law p (fun ω => (X ω, Y ω)) (x, y) * law p Z z /
        (law p X x * (law p Y y * law p Z z))) =
      law p Z z * (law p (fun ω => (X ω, Y ω)) (x, y) *
        log (law p (fun ω => (X ω, Y ω)) (x, y) / (law p X x * law p Y y))) := by
    intro z
    by_cases hz : law p Z z = 0
    · simp [hz]
    · rw [show law p X x * (law p Y y * law p Z z) = (law p X x * law p Y y) * law p Z z by ring,
        mul_div_mul_right _ _ hz]
      ring
  simp_rw [this]
  rw [← Finset.sum_mul, hZ, one_mul]

/-! ## The instance -/

abbrev S := Bool × Bool × Bool

def oAB (s : S) : Bool := s.1
def oCD (s : S) : Bool := s.2.1
def oEF (s : S) : Bool := s.2.2
/-- The target functional: A–B and C–D point the same way. -/
def tgt (s : S) : Bool := s.1 == s.2.1

noncomputable def prior (ε : ℝ) (s : S) : ℝ :=
  (1 / 4) * (if oEF s = tgt s then 1 / 2 + ε else 1 / 2 - ε)

lemma prior_sum (ε : ℝ) : ∑ s, prior ε s = 1 := by
  simp [prior, Fintype.sum_prod_type, oEF, tgt]; ring

/-- `o_AB` is independent of the pair `(f, o_EF)`. -/
theorem indep_AB (ε : ℝ) (v e a : Bool) :
    law (prior ε) (fun s => (tgt s, (oEF s, oAB s))) (v, (e, a)) =
      law (prior ε) (fun s => (tgt s, oEF s)) (v, e) * law (prior ε) oAB a := by
  cases v <;> cases e <;> cases a <;>
    simp [law, prior, Fintype.sum_prod_type, oAB, oEF, tgt] <;> ring

theorem law_AB (ε : ℝ) (a : Bool) : law (prior ε) oAB a = 1 / 2 := by
  cases a <;> simp [law, prior, Fintype.sum_prod_type, oAB, oEF, tgt] <;> ring

/-- Greedy's information after `do(E)` and `do(A)` equals that of `do(E)` alone
(at the level of the orientations). -/
theorem greedy_pair (ε : ℝ) :
    mi (prior ε) tgt (fun s => (oEF s, oAB s)) = mi (prior ε) tgt oEF := by
  apply mi_indep
  · intro x y z; exact indep_AB ε x y z
  · simp [law_AB]

/-- `o_AB` alone carries no information about the target. -/
theorem first_step_AB (ε : ℝ) : mi (prior ε) tgt oAB = 0 := by
  unfold mi
  have h : ∀ v a, law (prior ε) (fun s => (tgt s, oAB s)) (v, a) =
      law (prior ε) tgt v * law (prior ε) oAB a := by
    intro v a
    cases v <;> cases a <;> simp [law, prior, Fintype.sum_prod_type, oAB, oEF, tgt] <;> ring
  refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => ?_
  rw [h]
  by_cases h0 : law (prior ε) tgt v * law (prior ε) oAB a = 0
  · simp [h0]
  · rw [div_self h0, log_one, mul_zero]

theorem first_step_CD (ε : ℝ) : mi (prior ε) tgt oCD = 0 := by
  unfold mi
  have h : ∀ v a, law (prior ε) (fun s => (tgt s, oCD s)) (v, a) =
      law (prior ε) tgt v * law (prior ε) oCD a := by
    intro v a
    cases v <;> cases a <;> simp [law, prior, Fintype.sum_prod_type, oCD, oEF, tgt] <;> ring
  refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => ?_
  rw [h]
  by_cases h0 : law (prior ε) tgt v * law (prior ε) oCD a = 0
  · simp [h0]
  · rw [div_self h0, log_one, mul_zero]

/-- The information of `o_EF` about the target: `log 2 - h(1/2 + ε)`. -/
theorem mi_EF (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    mi (prior ε) tgt oEF = log 2 - binEntropy (1 / 2 + ε) := by
  have hp : (0 : ℝ) < 1 / 2 + ε := by linarith
  have hq : (0 : ℝ) < 1 / 2 - ε := by linarith
  have e1 : (1 / 4 * (1 / 2 + ε) + 1 / 4 * (1 / 2 + ε)) / ((1 / 2) * (1 / 2)) = 2 * (1 / 2 + ε) := by ring
  have e2 : (1 / 4 * (1 / 2 - ε) + 1 / 4 * (1 / 2 - ε)) / ((1 / 2) * (1 / 2)) = 2 * (1 / 2 - ε) := by ring
  have lf : ∀ v, law (prior ε) tgt v = 1 / 2 := by
    intro v; cases v <;> simp [law, prior, Fintype.sum_prod_type, oEF, tgt] <;> ring
  have le : ∀ v, law (prior ε) oEF v = 1 / 2 := by
    intro v; cases v <;> simp [law, prior, Fintype.sum_prod_type, oEF, tgt] <;> ring
  have j : ∀ v e, law (prior ε) (fun s => (tgt s, oEF s)) (v, e) =
      if e = v then 1 / 4 * (1 / 2 + ε) + 1 / 4 * (1 / 2 + ε)
      else 1 / 4 * (1 / 2 - ε) + 1 / 4 * (1 / 2 - ε) := by
    intro v e
    cases v <;> cases e <;> simp [law, prior, Fintype.sum_prod_type, oEF, tgt] <;> ring
  unfold mi
  simp only [lf, le, j, Fintype.sum_bool, ite_true, ite_false, Bool.true_eq_false,
    Bool.false_eq_true, e1, e2]
  rw [log_mul (by norm_num) hp.ne', log_mul (by norm_num) hq.ne']
  unfold binEntropy
  rw [show (1 : ℝ) - (1 / 2 + ε) = 1 / 2 - ε by ring, log_inv, log_inv]
  ring

theorem mi_EF_pos (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    0 < mi (prior ε) tgt oEF := by
  rw [mi_EF ε h0 h1, sub_pos, binEntropy_lt_log_two]
  intro h; linarith

/-- For every `c > 0` and every fixed positive optimum value `K`, some `ε` makes the
greedy value (at most `log 2 - h(1/2+ε)`) smaller than `c K`, while the first greedy
step still strictly prefers `do(E)`. -/
theorem small_ratio (c K : ℝ) (hc : 0 < c) (hK : 0 < K) :
    ∃ ε, 0 < ε ∧ ε < 1 / 2 ∧ 0 < mi (prior ε) tgt oEF ∧
      mi (prior ε) tgt oEF < c * K := by
  have hcont : Filter.Tendsto (fun ε : ℝ => log 2 - binEntropy (1 / 2 + ε))
      (nhdsWithin 0 (Set.Ioo 0 (1 / 2))) (nhds 0) := by
    have : Continuous (fun ε : ℝ => log 2 - binEntropy (1 / 2 + ε)) := by fun_prop
    have h := this.tendsto 0
    simp only [add_zero] at h
    rw [show binEntropy (1 / 2) = log 2 by
      rw [binEntropy_eq_log_two]; norm_num, sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioo 0 (1 / 2)),
      log 2 - binEntropy (1 / 2 + ε) < c * K ∧ ε ∈ Set.Ioo 0 (1 / 2) :=
    (hcont.eventually (gt_mem_nhds (mul_pos hc hK))).and self_mem_nhdsWithin
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 (1 / 2))).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo (by norm_num)]; norm_num
  obtain ⟨ε, hlt, hmem⟩ := hev.exists
  exact ⟨ε, hmem.1, hmem.2, mi_EF_pos ε hmem.1 hmem.2, by rw [mi_EF ε hmem.1 hmem.2]; exact hlt⟩

/-- The pair `(o_AB, o_CD)` has the same law for every `ε`, so the optimum batch
`{do(A), do(C)}` has an information value independent of `ε`. -/
theorem law_ABCD_indep_eps (ε ε' : ℝ) (a c : Bool) :
    law (prior ε) (fun s => (oAB s, oCD s)) (a, c) =
      law (prior ε') (fun s => (oAB s, oCD s)) (a, c) := by
  cases a <;> cases c <;> simp [law, prior, Fintype.sum_prod_type, oAB, oCD, oEF, tgt] <;> ring

/-- Positivity witness for the optimum: with per-edge event probabilities `p1` (edge
points away from the intervened node) and `p0` (otherwise), the probability that both
observed samples land in the event differs between `f = true` and `f = false` by
`(p1 - p0)² / 2`. -/
theorem event_gap (p1 p0 : ℝ) (h : p1 ≠ p0) :
    0 < ((1 / 2) * (p1 * p1) + (1 / 2) * (p0 * p0)) - ((1 / 2) * (p1 * p0) + (1 / 2) * (p0 * p1)) := by
  have : ((1 / 2) * (p1 * p1) + (1 / 2) * (p0 * p0)) - ((1 / 2) * (p1 * p0) + (1 / 2) * (p0 * p1))
      = (p1 - p0) ^ 2 / 2 := by ring
  rw [this]
  have : 0 < (p1 - p0) ^ 2 := by positivity
  linarith [sub_ne_zero.mpr h]

end ABCD
