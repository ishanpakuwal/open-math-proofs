import Mathlib

/-!
# Weighted-median opinion dynamics with different prejudices need not converge

Model of Zhang, Liu, Chen, Mei (arXiv 2408.01899, system (3)):
`x_i(t+1) = λ_i u_i + (1 - λ_i) m_i(t)`, where `m_i(t)` is a weighted median
(Definition 2.1) of `x(t)` with weights `W i`. We allow ANY choice of weighted
median at every step (so the result holds for every tie-breaking rule).
-/

namespace WMed

open Finset

/-- Definition 2.1: `m` is a weighted median of `x` for weights `w`. -/
def IsWMed (w x : Fin 4 → ℝ) (m : ℝ) : Prop :=
  (∃ j, x j = m) ∧
  (∑ j, if x j < m then w j else 0) ≤ 1/2 ∧
  (∑ j, if m < x j then w j else 0) ≤ 1/2

/-- Influence matrix: agents 0, 1 listen only to themselves; agents 2, 3
give weight 1/10 to their own opinion. Row-stochastic, positive diagonal. -/
noncomputable def W : Fin 4 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![3/10, 3/10, 1/10, 3/10], ![3/10, 3/10, 3/10, 1/10]]

lemma W_nonneg (i j : Fin 4) : 0 ≤ W i j := by
  fin_cases i <;> fin_cases j <;> norm_num [W]

lemma W_diag_pos (i : Fin 4) : 0 < W i i := by
  fin_cases i <;> norm_num [W]

lemma W_rowsum (i : Fin 4) : ∑ j, W i j = 1 := by
  fin_cases i <;> simp [W, Fin.sum_univ_four] <;> norm_num

/-- Prejudices: agent 0 holds 0, agent 1 holds 1 (different prejudices). -/
def u : Fin 4 → ℝ := ![0, 1, 0, 0]

/-- The two prejudiced agents 0, 1 (any susceptibilities in (0,1]); agents 2, 3
are unprejudiced (λ = 0). -/
def lam (l0 l1 : ℝ) : Fin 4 → ℝ := ![l0, l1, 0, 0]

/-- No cohesive set (Definition 4.1) consists of unprejudiced agents only. -/
theorem no_unprejudiced_cohesive (M : Finset (Fin 4)) (hne : M.Nonempty)
    (hM : M ⊆ {2, 3}) : ∃ i ∈ M, (∑ j ∈ M, W i j) < 1/2 := by
  have : M = {2} ∨ M = {3} ∨ M = {2, 3} := by
    have hs : M ∈ (({2,3} : Finset (Fin 4)).powerset.erase ∅) := by
      simp [Finset.mem_powerset, hM, hne.ne_empty]
    revert hs; decide +revert
  rcases this with rfl | rfl | rfl
  · exact ⟨2, by simp, by norm_num [W]⟩
  · exact ⟨3, by simp, by norm_num [W]⟩
  · exact ⟨2, by simp, by norm_num [W]⟩

def s0 : Fin 4 → ℝ := ![0, 1, 0, 1]
def s1 : Fin 4 → ℝ := ![0, 1, 1, 0]

lemma med_s0 (i : Fin 4) (m : ℝ) (h : IsWMed (W i) s0 m) : m = s1 i := by
  obtain ⟨⟨j, rfl⟩, h1, h2⟩ := h
  fin_cases i <;> fin_cases j <;>
    (simp [W, s0, s1, Fin.sum_univ_four] at h1 h2 ⊢) <;> (first | (norm_num at h1; done) | (norm_num at h2; done) | norm_num at h1 h2 ⊢)

lemma med_s1 (i : Fin 4) (m : ℝ) (h : IsWMed (W i) s1 m) : m = s0 i := by
  obtain ⟨⟨j, rfl⟩, h1, h2⟩ := h
  fin_cases i <;> fin_cases j <;>
    (simp [W, s0, s1, Fin.sum_univ_four] at h1 h2 ⊢) <;> (first | (norm_num at h1; done) | (norm_num at h2; done) | norm_num at h1 h2 ⊢)

/-- A trajectory of system (3) with arbitrary weighted-median choices. -/
def IsTraj (l0 l1 : ℝ) (x : ℕ → Fin 4 → ℝ) : Prop :=
  ∀ t i, ∃ m, IsWMed (W i) (x t) m ∧
    x (t+1) i = lam l0 l1 i * u i + (1 - lam l0 l1 i) * m

lemma upd_fix (l0 l1 : ℝ) (i : Fin 4) (a b : Fin 4 → ℝ)
    (_ha : a 0 = 0 ∧ a 1 = 1) (hb : b 0 = 0 ∧ b 1 = 1) (m : ℝ) (hm : m = b i) :
    lam l0 l1 i * u i + (1 - lam l0 l1 i) * m = b i := by
  subst hm
  fin_cases i <;> simp [lam, u, hb.1, hb.2]

/-- Whatever weighted medians are chosen, and for ANY susceptibilities, the
trajectory from `s0` alternates `s0, s1, s0, s1, ...` forever. -/
theorem alternates (l0 l1 : ℝ) (x : ℕ → Fin 4 → ℝ) (hx : IsTraj l0 l1 x)
    (h0 : x 0 = s0) : ∀ t, x t = if t % 2 = 0 then s0 else s1 := by
  intro t
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    funext i
    obtain ⟨m, hm, hup⟩ := hx t i
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [if_pos h] at ih
      have : (t+1) % 2 ≠ 0 := by omega
      rw [if_neg this, hup]
      rw [ih] at hm
      exact upd_fix l0 l1 i s0 s1 (by simp [s0]) (by simp [s1]) m (med_s0 i m hm)
    · rw [if_neg (by omega)] at ih
      have : (t+1) % 2 = 0 := by omega
      rw [if_pos this, hup]
      rw [ih] at hm
      exact upd_fix l0 l1 i s1 s0 (by simp [s1]) (by simp [s0]) m (med_s1 i m hm)

lemma wmed_s0 (i : Fin 4) : IsWMed (W i) s0 (s1 i) := by
  fin_cases i
  · exact ⟨⟨0, rfl⟩, by norm_num [W, s0, s1, Fin.sum_univ_four], by norm_num [W, s0, s1, Fin.sum_univ_four]⟩
  · exact ⟨⟨1, rfl⟩, by norm_num [W, s0, s1, Fin.sum_univ_four], by norm_num [W, s0, s1, Fin.sum_univ_four]⟩
  · exact ⟨⟨1, rfl⟩, by norm_num [W, s0, s1, Fin.sum_univ_four], by norm_num [W, s0, s1, Fin.sum_univ_four]⟩
  · exact ⟨⟨0, rfl⟩, by norm_num [W, s0, s1, Fin.sum_univ_four], by norm_num [W, s0, s1, Fin.sum_univ_four]⟩

lemma wmed_s1 (i : Fin 4) : IsWMed (W i) s1 (s0 i) := by
  fin_cases i
  · exact ⟨⟨0, rfl⟩, by norm_num [W, s0, s1, Fin.sum_univ_four], by norm_num [W, s0, s1, Fin.sum_univ_four]⟩
  · exact ⟨⟨1, rfl⟩, by norm_num [W, s0, s1, Fin.sum_univ_four], by norm_num [W, s0, s1, Fin.sum_univ_four]⟩
  · exact ⟨⟨0, rfl⟩, by norm_num [W, s0, s1, Fin.sum_univ_four], by norm_num [W, s0, s1, Fin.sum_univ_four]⟩
  · exact ⟨⟨1, rfl⟩, by norm_num [W, s0, s1, Fin.sum_univ_four], by norm_num [W, s0, s1, Fin.sum_univ_four]⟩

/-- Such trajectories exist (the weighted medians here are unique, so this is
the trajectory under every tie rule, including the paper's). -/
theorem traj_exists (l0 l1 : ℝ) :
    ∃ x, IsTraj l0 l1 x ∧ x 0 = s0 := by
  refine ⟨fun t => if t % 2 = 0 then s0 else s1, ?_, by simp⟩
  intro t i
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · refine ⟨s1 i, by simpa [h] using wmed_s0 i, ?_⟩
    have : (t+1) % 2 ≠ 0 := by omega
    simp only [this, if_false]
    exact (upd_fix l0 l1 i s0 s1 (by simp [s0]) (by simp [s1]) _ rfl).symm
  · refine ⟨s0 i, by simpa [show t % 2 ≠ 0 by omega] using wmed_s1 i, ?_⟩
    have : (t+1) % 2 = 0 := by omega
    simp only [this, if_true]
    exact (upd_fix l0 l1 i s1 s0 (by simp [s1]) (by simp [s0]) _ rfl).symm

/-- Main theorem: with prejudices 0 and 1 and no unprejudiced cohesive set, for
every susceptibility and every choice of weighted medians, agent 2's opinion
does not converge. -/
theorem not_convergent (l0 l1 : ℝ) (x : ℕ → Fin 4 → ℝ) (hx : IsTraj l0 l1 x)
    (h0 : x 0 = s0) : ¬ ∃ c, Filter.Tendsto (fun t => x t 2) Filter.atTop (nhds c) := by
  rintro ⟨c, hc⟩
  have hal := alternates l0 l1 x hx h0
  have e : (fun t => x (2*t) 2) = fun _ => (0:ℝ) := by
    funext t; rw [hal]; simp [s0]
  have o : (fun t => x (2*t+1) 2) = fun _ => (1:ℝ) := by
    funext t; rw [hal]; simp [s1, Nat.add_mod]
  have h1 : Filter.Tendsto (fun t => x (2*t) 2) Filter.atTop (nhds c) :=
    hc.comp (Filter.tendsto_atTop_mono (fun t => by simp only [id]; omega) Filter.tendsto_id)
  have h2 : Filter.Tendsto (fun t => x (2*t+1) 2) Filter.atTop (nhds c) :=
    hc.comp (Filter.tendsto_atTop_mono (fun t => by simp only [id]; omega) Filter.tendsto_id)
  rw [e] at h1; rw [o] at h2
  have := tendsto_nhds_unique (tendsto_const_nhds) h1
  have := tendsto_nhds_unique (tendsto_const_nhds) h2
  linarith


/-! ## A symmetric, doubly stochastic example with all weights positive

Complete influence network: every agent gives weight 1/5 to itself and 4/15 to
each other agent. Agents 0, 1 are prejudiced (λ = 1/4, u = 6 and λ = 1/2,
u = 2), agents 2, 3 unprejudiced. -/

noncomputable def W2 : Fin 4 → Fin 4 → ℝ := fun i j => if i = j then 1/5 else 4/15

lemma W2_symm (i j : Fin 4) : W2 i j = W2 j i := by
  unfold W2; by_cases h : i = j <;> simp [h, eq_comm]

lemma W2_pos (i j : Fin 4) : 0 < W2 i j := by
  unfold W2; split_ifs <;> norm_num

lemma W2_rowsum (i : Fin 4) : ∑ j, W2 i j = 1 := by
  fin_cases i <;> simp [W2, Fin.sum_univ_four] <;> norm_num

theorem W2_no_unprejudiced_cohesive (M : Finset (Fin 4)) (hne : M.Nonempty)
    (hM : M ⊆ {2, 3}) : ∃ i ∈ M, (∑ j ∈ M, W2 i j) < 1/2 := by
  have : M = {2} ∨ M = {3} ∨ M = {2, 3} := by
    have hs : M ∈ (({2,3} : Finset (Fin 4)).powerset.erase ∅) := by
      simp [Finset.mem_powerset, hM, hne.ne_empty]
    revert hs; decide +revert
  rcases this with rfl | rfl | rfl
  · exact ⟨2, by simp, by norm_num [W2]⟩
  · exact ⟨3, by simp, by norm_num [W2]⟩
  · exact ⟨2, by simp, by norm_num [W2]⟩

noncomputable def lam2 : Fin 4 → ℝ := ![1/4, 1/2, 0, 0]
def u2 : Fin 4 → ℝ := ![6, 2, 0, 0]

noncomputable def p0 : Fin 4 → ℝ := ![15/4, 11/4, 3, 7/2]
noncomputable def p1 : Fin 4 → ℝ := ![15/4, 11/4, 7/2, 3]

/-- The weighted medians seen in `p0` (unique). -/
noncomputable def m0 : Fin 4 → ℝ := ![3, 7/2, 7/2, 3]
/-- The weighted medians seen in `p1` (unique). -/
noncomputable def m1 : Fin 4 → ℝ := ![3, 7/2, 3, 7/2]

lemma med_p0 (i : Fin 4) (m : ℝ) (h : IsWMed (W2 i) p0 m) : m = m0 i := by
  obtain ⟨⟨j, rfl⟩, h1, h2⟩ := h
  fin_cases i <;> fin_cases j <;>
    (simp [W2, p0, m0, Fin.sum_univ_four] at h1 h2 ⊢) <;>
    (first | (norm_num at h1; done) | (norm_num at h2; done) | norm_num at h1 h2 ⊢)

lemma med_p1 (i : Fin 4) (m : ℝ) (h : IsWMed (W2 i) p1 m) : m = m1 i := by
  obtain ⟨⟨j, rfl⟩, h1, h2⟩ := h
  fin_cases i <;> fin_cases j <;>
    (simp [W2, p1, m1, Fin.sum_univ_four] at h1 h2 ⊢) <;>
    (first | (norm_num at h1; done) | (norm_num at h2; done) | norm_num at h1 h2 ⊢)

lemma step_p0 (i : Fin 4) : lam2 i * u2 i + (1 - lam2 i) * m0 i = p1 i := by
  fin_cases i <;> norm_num [lam2, u2, m0, p1]

lemma step_p1 (i : Fin 4) : lam2 i * u2 i + (1 - lam2 i) * m1 i = p0 i := by
  fin_cases i <;> norm_num [lam2, u2, m1, p0]

def IsTraj2 (x : ℕ → Fin 4 → ℝ) : Prop :=
  ∀ t i, ∃ m, IsWMed (W2 i) (x t) m ∧ x (t+1) i = lam2 i * u2 i + (1 - lam2 i) * m

theorem alternates2 (x : ℕ → Fin 4 → ℝ) (hx : IsTraj2 x) (h0 : x 0 = p0) :
    ∀ t, x t = if t % 2 = 0 then p0 else p1 := by
  intro t
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    funext i
    obtain ⟨m, hm, hup⟩ := hx t i
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [if_pos h] at ih
      rw [if_neg (by omega), hup]
      rw [ih] at hm
      rw [med_p0 i m hm]; exact step_p0 i
    · rw [if_neg (by omega)] at ih
      rw [if_pos (by omega), hup]
      rw [ih] at hm
      rw [med_p1 i m hm]; exact step_p1 i

lemma wmed_p0 (i : Fin 4) : IsWMed (W2 i) p0 (m0 i) := by
  fin_cases i
  · exact ⟨⟨2, rfl⟩, by norm_num [W2, p0, m0, Fin.sum_univ_four], by norm_num [W2, p0, m0, Fin.sum_univ_four]⟩
  · exact ⟨⟨3, rfl⟩, by norm_num [W2, p0, m0, Fin.sum_univ_four], by norm_num [W2, p0, m0, Fin.sum_univ_four]⟩
  · exact ⟨⟨3, rfl⟩, by norm_num [W2, p0, m0, Fin.sum_univ_four], by norm_num [W2, p0, m0, Fin.sum_univ_four]⟩
  · exact ⟨⟨2, rfl⟩, by norm_num [W2, p0, m0, Fin.sum_univ_four], by norm_num [W2, p0, m0, Fin.sum_univ_four]⟩

lemma wmed_p1 (i : Fin 4) : IsWMed (W2 i) p1 (m1 i) := by
  fin_cases i
  · exact ⟨⟨3, rfl⟩, by norm_num [W2, p1, m1, Fin.sum_univ_four], by norm_num [W2, p1, m1, Fin.sum_univ_four]⟩
  · exact ⟨⟨2, rfl⟩, by norm_num [W2, p1, m1, Fin.sum_univ_four], by norm_num [W2, p1, m1, Fin.sum_univ_four]⟩
  · exact ⟨⟨3, rfl⟩, by norm_num [W2, p1, m1, Fin.sum_univ_four], by norm_num [W2, p1, m1, Fin.sum_univ_four]⟩
  · exact ⟨⟨2, rfl⟩, by norm_num [W2, p1, m1, Fin.sum_univ_four], by norm_num [W2, p1, m1, Fin.sum_univ_four]⟩

theorem traj2_exists : ∃ x, IsTraj2 x ∧ x 0 = p0 := by
  refine ⟨fun t => if t % 2 = 0 then p0 else p1, ?_, by simp⟩
  intro t i
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · refine ⟨m0 i, by simpa [h] using wmed_p0 i, ?_⟩
    simp only [show (t+1) % 2 ≠ 0 by omega, if_false]
    exact (step_p0 i).symm
  · refine ⟨m1 i, by simpa [show t % 2 ≠ 0 by omega] using wmed_p1 i, ?_⟩
    simp only [show (t+1) % 2 = 0 by omega, if_true]
    exact (step_p1 i).symm

theorem not_convergent2 (x : ℕ → Fin 4 → ℝ) (hx : IsTraj2 x) (h0 : x 0 = p0) :
    ¬ ∃ c, Filter.Tendsto (fun t => x t 2) Filter.atTop (nhds c) := by
  rintro ⟨c, hc⟩
  have hal := alternates2 x hx h0
  have e : (fun t => x (2*t) 2) = fun _ => (3:ℝ) := by
    funext t; rw [hal]; simp [p0]
  have o : (fun t => x (2*t+1) 2) = fun _ => (7/2:ℝ) := by
    funext t; rw [hal]; simp [p1, Nat.add_mod]
  have h1 : Filter.Tendsto (fun t => x (2*t) 2) Filter.atTop (nhds c) :=
    hc.comp (Filter.tendsto_atTop_mono (fun t => by simp only [id]; omega) Filter.tendsto_id)
  have h2 : Filter.Tendsto (fun t => x (2*t+1) 2) Filter.atTop (nhds c) :=
    hc.comp (Filter.tendsto_atTop_mono (fun t => by simp only [id]; omega) Filter.tendsto_id)
  rw [e] at h1; rw [o] at h2
  have := tendsto_nhds_unique (tendsto_const_nhds) h1
  have := tendsto_nhds_unique (tendsto_const_nhds) h2
  linarith

end WMed
