import Mathlib

open scoped RealInnerProductSpace
open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace GS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} [NeZero m]

/-- Weighted average of the other coordinates. -/
def avg (c : Fin m → Fin m → ℝ) (k : Fin m) (x : Fin m → E) : E :=
  ∑ j ∈ univ.erase k, c k j • x j

/-- One Gauss–Seidel step: replace coordinate `k` by `F k` of the average of the others. -/
def step (F : Fin m → E → E) (c : Fin m → Fin m → ℝ) (k : Fin m) (x : Fin m → E) :
    Fin m → E :=
  Function.update x k (F k (avg c k x))

/-- The cyclic schedule. -/
def sched (m : ℕ) [NeZero m] (t : ℕ) : Fin m := ⟨t % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- The step sequence. -/
def run (F : Fin m → E → E) (c : Fin m → Fin m → ℝ) (x : Fin m → E) : ℕ → (Fin m → E)
  | 0 => x
  | t + 1 => step F c (sched m t) (run F c x t)

/-- One sweep `T = J_m R_m ∘ ⋯ ∘ J_1 R_1`. -/
def sweep (F : Fin m → E → E) (c : Fin m → Fin m → ℝ) (x : Fin m → E) : Fin m → E :=
  run F c x m

/-- The set `S = ⋂ Fix (J_k R_k)`. -/
def S (F : Fin m → E → E) (c : Fin m → Fin m → ℝ) : Set (Fin m → E) :=
  {x | ∀ k, x k = F k (avg c k x)}

variable {F : Fin m → E → E} {c : Fin m → Fin m → ℝ}

theorem avg_sub (k : Fin m) (x z : Fin m → E) :
    avg c k x - avg c k z = avg c k (x - z) := by
  unfold avg; rw [← sum_sub_distrib]; simp [smul_sub]

theorem avg_congr (k : Fin m) {x y : Fin m → E} (h : ∀ j, j ≠ k → x j = y j) :
    avg c k x = avg c k y := by
  unfold avg
  refine sum_congr rfl (fun j hj => ?_)
  rw [h j (ne_of_mem_erase hj)]

theorem norm_avg_le (hc : ∀ k j, j ≠ k → 0 < c k j) (hs : ∀ k, ∑ j ∈ univ.erase k, c k j = 1)
    (k : Fin m) (v : Fin m → E) (R : ℝ) (hv : ∀ j, j ≠ k → ‖v j‖ ≤ R) :
    ‖avg c k v‖ ≤ R := by
  unfold avg
  calc ‖∑ j ∈ univ.erase k, c k j • v j‖ ≤ ∑ j ∈ univ.erase k, ‖c k j • v j‖ := norm_sum_le _ _
    _ = ∑ j ∈ univ.erase k, c k j * ‖v j‖ := by
        refine sum_congr rfl (fun j hj => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc k j (ne_of_mem_erase hj))]
    _ ≤ ∑ j ∈ univ.erase k, c k j * R := by
        refine sum_le_sum (fun j hj => ?_)
        exact mul_le_mul_of_nonneg_left (hv j (ne_of_mem_erase hj)) (hc k j (ne_of_mem_erase hj)).le
    _ = R := by rw [← sum_mul, hs k, one_mul]

theorem norm_avg_lt (hc : ∀ k j, j ≠ k → 0 < c k j) (hs : ∀ k, ∑ j ∈ univ.erase k, c k j = 1)
    (k : Fin m) (v : Fin m → E) (R : ℝ) (hv : ∀ j, j ≠ k → ‖v j‖ ≤ R)
    (j0 : Fin m) (hj0 : j0 ≠ k) (hlt : ‖v j0‖ < R) :
    ‖avg c k v‖ < R := by
  unfold avg
  calc ‖∑ j ∈ univ.erase k, c k j • v j‖ ≤ ∑ j ∈ univ.erase k, ‖c k j • v j‖ := norm_sum_le _ _
    _ = ∑ j ∈ univ.erase k, c k j * ‖v j‖ := by
        refine sum_congr rfl (fun j hj => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc k j (ne_of_mem_erase hj))]
    _ < ∑ j ∈ univ.erase k, c k j * R := by
        refine sum_lt_sum (fun j hj => ?_) ⟨j0, mem_erase.2 ⟨hj0, mem_univ _⟩, ?_⟩
        · exact mul_le_mul_of_nonneg_left (hv j (ne_of_mem_erase hj)) (hc k j (ne_of_mem_erase hj)).le
        · exact mul_lt_mul_of_pos_left hlt (hc k j0 hj0)
    _ = R := by rw [← sum_mul, hs k, one_mul]

/-- Equality in the averaged bound forces all the other coordinates to equal the average. -/
theorem eq_avg_of_norm (hc : ∀ k j, j ≠ k → 0 < c k j) (hs : ∀ k, ∑ j ∈ univ.erase k, c k j = 1)
    (k : Fin m) (v : Fin m → E) (R : ℝ) (hv : ∀ j, j ≠ k → ‖v j‖ ≤ R)
    (heq : ‖avg c k v‖ = R) : ∀ j, j ≠ k → v j = avg c k v := by
  set a := avg c k v with ha
  have hR : 0 ≤ R := heq ▸ norm_nonneg _
  -- variance identity
  have hvar : ∑ j ∈ univ.erase k, c k j * ‖v j - a‖ ^ 2 =
      ∑ j ∈ univ.erase k, c k j * ‖v j‖ ^ 2 - ‖a‖ ^ 2 := by
    have e : ∀ j, c k j * ‖v j - a‖ ^ 2 =
        c k j * ‖v j‖ ^ 2 - 2 * ⟪c k j • v j, a⟫ + c k j * ‖a‖ ^ 2 := by
      intro j; rw [norm_sub_sq_real, inner_smul_left]; simp; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, hs k, ← mul_sum, ← sum_inner]
    have hsum : ∑ j ∈ univ.erase k, c k j • v j = a := rfl
    rw [hsum, real_inner_self_eq_norm_sq]; ring
  have hle : ∑ j ∈ univ.erase k, c k j * ‖v j‖ ^ 2 ≤ R ^ 2 := by
    calc ∑ j ∈ univ.erase k, c k j * ‖v j‖ ^ 2 ≤ ∑ j ∈ univ.erase k, c k j * R ^ 2 := by
          refine sum_le_sum (fun j hj => ?_)
          have := hv j (ne_of_mem_erase hj)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) this 2)
            (hc k j (ne_of_mem_erase hj)).le
      _ = R ^ 2 := by rw [← sum_mul, hs k, one_mul]
  have hzero : ∑ j ∈ univ.erase k, c k j * ‖v j - a‖ ^ 2 = 0 := by
    apply le_antisymm
    · rw [hvar, heq]; linarith
    · exact sum_nonneg (fun j hj => mul_nonneg (hc k j (ne_of_mem_erase hj)).le (sq_nonneg _))
  intro j hj
  have := (sum_eq_zero_iff_of_nonneg (fun i hi =>
    mul_nonneg (hc k i (ne_of_mem_erase hi)).le (sq_nonneg _))).1 hzero j
    (mem_erase.2 ⟨hj, mem_univ _⟩)
  have h2 : ‖v j - a‖ ^ 2 = 0 := by
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hc k j hj).ne'
    · exact h
  have : v j - a = 0 := by simpa using h2
  exact sub_eq_zero.1 this

section firm
variable (hF : ∀ k p q, ‖F k p - F k q‖ ^ 2 ≤ ⟪p - q, F k p - F k q⟫)
include hF

theorem F_lip (k : Fin m) (p q : E) : ‖F k p - F k q‖ ≤ ‖p - q‖ := by
  have h := hF k p q
  have h2 := real_inner_le_norm (p - q) (F k p - F k q)
  by_cases h0 : ‖F k p - F k q‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0 < ‖F k p - F k q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem F_cont (k : Fin m) : Continuous (F k) :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun p q => by
    simpa [dist_eq_norm] using F_lip hF k p q)

/-- The written value, relative to a point of `S`. -/
theorem write_le {z : Fin m → E} (hz : z ∈ S F c) (k : Fin m) (x : Fin m → E) :
    ‖F k (avg c k x) - z k‖ ^ 2 ≤ ⟪avg c k (x - z), F k (avg c k x) - z k⟫ := by
  have := hF k (avg c k x) (avg c k z)
  rw [← hz k, avg_sub] at this
  exact this

theorem write_norm_le {z : Fin m → E} (hz : z ∈ S F c) (k : Fin m) (x : Fin m → E) :
    ‖F k (avg c k x) - z k‖ ≤ ‖avg c k (x - z)‖ := by
  have h := write_le hF hz k x
  have h2 := real_inner_le_norm (avg c k (x - z)) (F k (avg c k x) - z k)
  by_cases h0 : ‖F k (avg c k x) - z k‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0 < ‖F k (avg c k x) - z k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem write_eq {z : Fin m → E} (hz : z ∈ S F c) (k : Fin m) (x : Fin m → E)
    (heq : ‖F k (avg c k x) - z k‖ = ‖avg c k (x - z)‖) :
    F k (avg c k x) - z k = avg c k (x - z) := by
  have h := write_le hF hz k x
  set w := F k (avg c k x) - z k
  set a := avg c k (x - z)
  have : ‖w - a‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_comm, ← heq]; linarith
  have : ‖w - a‖ = 0 := by nlinarith [norm_nonneg (w - a)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

variable (hc : ∀ k j, j ≠ k → 0 < c k j) (hs : ∀ k, ∑ j ∈ univ.erase k, c k j = 1)
include hc hs

theorem step_nonexp {z : Fin m → E} (hz : z ∈ S F c) (k : Fin m) (x : Fin m → E) :
    ‖step F c k x - z‖ ≤ ‖x - z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  by_cases hj : j = k
  · subst hj
    simp only [step, Pi.sub_apply, Function.update_self]
    refine (write_norm_le hF hz j x).trans (norm_avg_le hc hs j _ _ (fun i _ => ?_))
    exact norm_le_pi_norm (x - z) i
  · simp only [step, Pi.sub_apply, Function.update_of_ne hj]
    exact norm_le_pi_norm (x - z) j

theorem step_fix {z : Fin m → E} (hz : z ∈ S F c) (k : Fin m) : step F c k z = z := by
  unfold step; rw [← hz k]; simp

end firm

theorem sched_add_m (t : ℕ) : sched m (m + t) = sched m t := by
  unfold sched; ext; simp

theorem run_add_m (x : Fin m → E) (t : ℕ) : run F c x (m + t) = run F c (sweep F c x) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, run, ih, sched_add_m]; rfl

theorem run_sweep_iter (x : Fin m → E) (n : ℕ) : run F c x (n * m) = (sweep F c)^[n] x := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih, Nat.succ_mul, Nat.add_comm, run_add_m]

theorem run_cont (hF : ∀ k p q, ‖F k p - F k q‖ ^ 2 ≤ ⟪p - q, F k p - F k q⟫) (t : ℕ) :
    Continuous (fun x => run F c x t) := by
  induction t with
  | zero => exact continuous_id
  | succ t ih =>
    show Continuous (fun x => step F c (sched m t) (run F c x t))
    unfold step
    refine continuous_pi (fun j => ?_)
    by_cases hj : j = sched m t
    · subst hj; simp only [Function.update_self]
      refine (F_cont hF _).comp ?_
      unfold avg
      exact continuous_finsetSum _ (fun i _ => (continuous_apply i |>.comp ih).const_smul _)
    · simp only [Function.update_of_ne hj]; exact (continuous_apply j).comp ih

/-! ### Part (a): `Fix T = S` -/

theorem run_coord_stable (x : Fin m → E) (t : ℕ) (ht : t < m) (s : ℕ) (hs1 : t + 1 ≤ s)
    (hs2 : s ≤ m) : run F c x s (sched m t) = run F c x (t + 1) (sched m t) := by
  induction s, hs1 using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    have hne : sched m t ≠ sched m s := by
      intro h; have := congrArg Fin.val h; simp [sched] at this
      rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega)] at this; omega
    show step F c (sched m s) (run F c x s) (sched m t) = _
    rw [step, Function.update_of_ne hne, ih (by omega)]

theorem fix_iff (hF : ∀ k p q, ‖F k p - F k q‖ ^ 2 ≤ ⟪p - q, F k p - F k q⟫)
    (hc : ∀ k j, j ≠ k → 0 < c k j) (hs : ∀ k, ∑ j ∈ univ.erase k, c k j = 1)
    (x : Fin m → E) : sweep F c x = x ↔ x ∈ S F c := by
  constructor
  · intro hx
    have hall : ∀ t, t ≤ m → run F c x t = x := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have ih := ih (by omega)
        have key : F (sched m t) (avg c (sched m t) x) = x (sched m t) := by
          have h1 := run_coord_stable (F := F) (c := c) x t (by omega) m (by omega) le_rfl
          have h2 : run F c x (t+1) (sched m t) = F (sched m t) (avg c (sched m t) x) := by
            show step F c (sched m t) (run F c x t) (sched m t) = _
            rw [ih, step, Function.update_self]
          rw [← h2, ← h1]; exact congrFun hx _
        show step F c (sched m t) (run F c x t) = x
        rw [ih, step, key, Function.update_eq_self]
    intro k
    have hk : sched m k.val = k := by ext; simp [sched, Nat.mod_eq_of_lt k.isLt]
    have h1 := run_coord_stable (F := F) (c := c) x k.val k.isLt m (by omega) le_rfl
    have h2 : run F c x (k.val+1) (sched m k.val) = F (sched m k.val) (avg c (sched m k.val) x) := by
      show step F c (sched m k.val) (run F c x k.val) (sched m k.val) = _
      rw [hall k.val k.isLt.le, step, Function.update_self]
    rw [hk] at h1 h2
    rw [← h2, ← h1]; exact (congrFun hx k).symm
  · intro hx
    have : ∀ t, run F c x t = x := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => show step F c _ (run F c x t) = x; rw [ih]; exact step_fix hF hc hs hx _
    exact this m

/-! ### Nonexpansiveness of the run -/

theorem run_nonexp (hF : ∀ k p q, ‖F k p - F k q‖ ^ 2 ≤ ⟪p - q, F k p - F k q⟫)
    (hc : ∀ k j, j ≠ k → 0 < c k j) (hs : ∀ k, ∑ j ∈ univ.erase k, c k j = 1)
    {z : Fin m → E} (hz : z ∈ S F c) (x : Fin m → E) {s t : ℕ} (hst : s ≤ t) :
    ‖run F c x t - z‖ ≤ ‖run F c x s - z‖ := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact (step_nonexp hF hc hs hz _ _).trans ih

/-! ### The deficiency lemma -/

theorem sched_ne (t0 : ℕ) {i i' : ℕ} (hii : i' < i) (hi : i < m) :
    sched m (t0 + i') ≠ sched m (t0 + i) := by
  intro h
  have h1 : (t0 + i') % m = (t0 + i) % m := congrArg Fin.val h
  have h2 : i' % m = i % m := Nat.ModEq.add_left_cancel' t0 h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hi] at h2
  omega

theorem sched_surj (t0 : ℕ) (j : Fin m) : ∃ i < m, sched m (t0 + i) = j := by
  let f : Fin m → Fin m := fun i => sched m (t0 + i.val)
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact sched_ne t0 h b.isLt hab
    · exact sched_ne t0 h a.isLt hab.symm
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hinj) j
  exact ⟨i.val, i.isLt, hi⟩

theorem deficiency (hF : ∀ k p q, ‖F k p - F k q‖ ^ 2 ≤ ⟪p - q, F k p - F k q⟫)
    (hc : ∀ k j, j ≠ k → 0 < c k j) (hs : ∀ k, ∑ j ∈ univ.erase k, c k j = 1)
    (hm : 2 ≤ m) {z : Fin m → E} (hz : z ∈ S F c) (x : Fin m → E) (t0 : ℕ) (R : ℝ)
    (h0 : ‖run F c x t0 - z‖ ≤ R)
    (hk0 : ‖(run F c x t0 - z) (sched m (t0 + (m - 1)))‖ < R) :
    ∀ j, ‖(run F c x (t0 + m) - z) j‖ < R := by
  set k0 := sched m (t0 + (m - 1))
  have inv : ∀ i, i ≤ m →
      ‖run F c x (t0 + i) - z‖ ≤ R ∧
      (i < m → ‖(run F c x (t0 + i) - z) k0‖ < R) ∧
      (∀ i' < i, ‖(run F c x (t0 + i) - z) (sched m (t0 + i'))‖ < R) := by
    intro i hi
    induction i with
    | zero => exact ⟨by simpa using h0, fun _ => by simpa using hk0, fun i' h => absurd h (by omega)⟩
    | succ i ih =>
      obtain ⟨hA, hB, hC⟩ := ih (by omega)
      set kw := sched m (t0 + i)
      set y := run F c x (t0 + i)
      have hy : run F c x (t0 + (i+1)) = step F c kw y := rfl
      have hle : ∀ j, ‖(y - z) j‖ ≤ R := fun j => (norm_le_pi_norm (y - z) j).trans hA
      -- unchanged coordinates
      have hunch : ∀ j, j ≠ kw → (run F c x (t0 + (i+1)) - z) j = (y - z) j := by
        intro j hj; rw [hy]; simp [step, Function.update_of_ne hj]
      -- the written coordinate is deficient
      have hw : ‖(run F c x (t0 + (i+1)) - z) kw‖ < R := by
        rw [hy]; simp only [step, Pi.sub_apply, Function.update_self]
        refine lt_of_le_of_lt (write_norm_le hF hz kw y) ?_
        by_cases hlast : i + 1 < m
        · have hne : k0 ≠ kw := (sched_ne t0 (by omega : i < m - 1) (by omega)).symm
          exact norm_avg_lt hc hs kw (y - z) R (fun j _ => hle j) k0 hne (hB (by omega))
        · have hi0 : 0 < i := by omega
          have hne : sched m (t0 + 0) ≠ kw := sched_ne t0 hi0 (by omega)
          exact norm_avg_lt hc hs kw (y - z) R (fun j _ => hle j) _ hne (hC 0 hi0)
      refine ⟨(step_nonexp hF hc hs hz kw y).trans hA, fun hlt => ?_, fun i' hi' => ?_⟩
      · have hne : k0 ≠ kw := (sched_ne t0 (by omega : i < m - 1) (by omega)).symm
        rw [hunch k0 hne]; exact hB (by omega)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
        · have hne : sched m (t0 + i') ≠ kw := sched_ne t0 h (by omega)
          rw [hunch _ hne]; exact hC i' h
        · subst h; exact hw
  intro j
  obtain ⟨i, hi, rfl⟩ := sched_surj (m := m) t0 j
  exact (inv m le_rfl).2.2 i hi

/-! ### Equal distance after two sweeps forces the first sweep into `S` -/

theorem avg_const (hs : ∀ k, ∑ j ∈ univ.erase k, c k j = 1) (k : Fin m) (a : E) :
    avg c k (fun _ => a) = a := by
  simp [avg, ← sum_smul, hs k]

theorem sweep_mem_S (hF : ∀ k p q, ‖F k p - F k q‖ ^ 2 ≤ ⟪p - q, F k p - F k q⟫)
    (hc : ∀ k j, j ≠ k → 0 < c k j) (hs : ∀ k, ∑ j ∈ univ.erase k, c k j = 1)
    (hm : 2 ≤ m) {z : Fin m → E} (hz : z ∈ S F c) (x : Fin m → E)
    (h : ‖run F c x (2 * m) - z‖ = ‖x - z‖) : sweep F c x ∈ S F c := by
  set R := ‖x - z‖ with hR
  have hbd : ∀ t, ‖run F c x t - z‖ ≤ R := fun t =>
    run_nonexp hF hc hs hz x (Nat.zero_le t)
  -- every write in the first sweep has norm `R`
  have stepA : ∀ p, p < m → ‖(run F c x (p+1) - z) (sched m p)‖ = R := by
    intro p hp
    refine le_antisymm ((norm_le_pi_norm _ _).trans (hbd _)) ?_
    by_contra hlt
    push Not at hlt
    have hk : sched m (p + 1 + (m - 1)) = sched m p := by
      rw [show p + 1 + (m - 1) = m + p by omega, sched_add_m]
    have hd := deficiency hF hc hs hm hz x (p+1) R (hbd _) (by rw [hk]; exact hlt)
    have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg _) (hd ⟨0, by omega⟩)
    have h1 : ‖run F c x (p + 1 + m) - z‖ < R := (pi_norm_lt_iff hRpos).2 hd
    have h2 := run_nonexp hF hc hs hz x (show p + 1 + m ≤ 2 * m by omega)
    linarith
  -- consensus after the first step
  have h0 : sched m 0 = ⟨0, by omega⟩ := by ext; simp [sched]
  set k0 := sched m 0
  set a := avg c k0 (x - z)
  have hw0 : ‖F k0 (avg c k0 x) - z k0‖ = R := by
    have := stepA 0 (by omega)
    simpa [run, step] using this
  have hxle : ∀ j, ‖(x - z) j‖ ≤ R := fun j => norm_le_pi_norm _ _
  have haR : ‖a‖ = R := le_antisymm (norm_avg_le hc hs k0 _ R (fun j _ => hxle j))
    (hw0 ▸ write_norm_le hF hz k0 x)
  have hxa : ∀ j, j ≠ k0 → x j = z j + a := by
    intro j hj
    have := eq_avg_of_norm hc hs k0 (x - z) R (fun j _ => hxle j) haR j hj
    rw [Pi.sub_apply] at this
    have e : a = avg c k0 (x - z) := rfl
    rw [e, ← this]; abel
  have hw0a : F k0 (avg c k0 x) = z k0 + a := by
    have := write_eq hF hz k0 x (by rw [hw0, ← haR])
    have e : a = avg c k0 (x - z) := rfl
    rw [e, ← this]; abel
  -- the state stays `z + a`
  have hP : ∀ p, 1 ≤ p → p ≤ m → run F c x p = fun j => z j + a := by
    intro p hp1 hp2
    induction p, hp1 using Nat.le_induction with
    | base =>
      funext j
      show step F c k0 x j = _
      by_cases hj : j = k0
      · subst hj; simp [step, hw0a]
      · simp [step, Function.update_of_ne hj, hxa j hj]
    | succ p hp ih =>
      have ih := ih (by omega)
      set k := sched m p
      have hu : run F c x p - z = fun _ => a := by rw [ih]; funext j; simp
      have havg : avg c k (run F c x p - z) = a := by rw [hu]; exact avg_const hs k a
      have hwR : ‖F k (avg c k (run F c x p)) - z k‖ = R := by
        have := stepA p (by omega)
        simpa [run, step] using this
      have hweq := write_eq hF hz k (run F c x p) (by rw [hwR, havg, haR])
      rw [havg] at hweq
      funext j
      show step F c k (run F c x p) j = _
      by_cases hj : j = k
      · subst hj; simp only [step, Function.update_self]; rw [← hweq]; abel
      · simp only [step, Function.update_of_ne hj]; rw [ih]
  have hsw : sweep F c x = fun j => z j + a := hP m (by omega) le_rfl
  rw [hsw]
  intro k
  -- the write of coordinate `k` at time `k`
  have hk : sched m k.val = k := by ext; simp [sched, Nat.mod_eq_of_lt k.isLt]
  have hwrite : run F c x (k.val + 1) k = F k (avg c k (run F c x k.val)) := by
    show step F c (sched m k.val) (run F c x k.val) k = _
    rw [hk, step, Function.update_self]
  have hoff : avg c k (run F c x k.val) = avg c k (fun j => z j + a) := by
    apply avg_congr
    intro j hj
    by_cases hk0 : k.val = 0
    · have : run F c x k.val = x := by rw [hk0]; rfl
      rw [this]
      have : k = k0 := by rw [h0]; ext; exact hk0
      exact hxa j (this ▸ hj)
    · rw [hP k.val (by omega) k.isLt.le]
  rw [← hoff, ← hwrite, hP (k.val + 1) (by omega) (by omega)]

/-! ### Convergence in finite dimensions -/

theorem converges [FiniteDimensional ℝ E]
    (hF : ∀ k p q, ‖F k p - F k q‖ ^ 2 ≤ ⟪p - q, F k p - F k q⟫)
    (hc : ∀ k j, j ≠ k → 0 < c k j) (hs : ∀ k, ∑ j ∈ univ.erase k, c k j = 1)
    (hm : 2 ≤ m) (hS : (S F c).Nonempty) (x : Fin m → E) :
    ∃ y ∈ S F c, Tendsto (fun n => (sweep F c)^[n] x) atTop (𝓝 y) := by
  obtain ⟨z, hz⟩ := hS
  set t : ℕ → (Fin m → E) := fun n => (sweep F c)^[n] x with ht
  have tsucc : ∀ n, t (n+1) = sweep F c (t n) := fun n => Function.iterate_succ_apply' _ _ _
  have sw_nonexp : ∀ {w : Fin m → E}, w ∈ S F c → ∀ y, ‖sweep F c y - w‖ ≤ ‖y - w‖ :=
    fun hw y => run_nonexp hF hc hs hw y (Nat.zero_le m)
  have anti : ∀ {w : Fin m → E}, w ∈ S F c → Antitone (fun n => ‖t n - w‖) := by
    intro w hw
    refine antitone_nat_of_succ_le (fun n => ?_)
    rw [tsucc]; exact sw_nonexp hw _
  have hball : ∀ n, t n ∈ Metric.closedBall z ‖x - z‖ := by
    intro n; rw [Metric.mem_closedBall, dist_eq_norm]
    have := anti hz (Nat.zero_le n); simpa [t] using this
  obtain ⟨xs, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hball
  -- limit of the distances
  have hD : Tendsto (fun n => ‖t n - z‖) atTop (𝓝 (⨅ n, ‖t n - z‖)) :=
    tendsto_atTop_ciInf (anti hz) ⟨0, fun _ ⟨n, hn⟩ => hn ▸ norm_nonneg _⟩
  set Rs := ⨅ n, ‖t n - z‖
  have hcontT : Continuous (sweep F c) := run_cont hF m
  have lim_shift : ∀ p, Tendsto (fun i => t (φ i + p)) atTop (𝓝 ((sweep F c)^[p] xs)) := by
    intro p
    have : (fun i => t (φ i + p)) = (sweep F c)^[p] ∘ (t ∘ φ) := by
      funext i; simp only [Function.comp, t]; rw [← Function.iterate_add_apply, Nat.add_comm]
    rw [this]
    exact ((hcontT.iterate p).tendsto xs).comp hlim
  have dist_eq : ∀ p, ‖(sweep F c)^[p] xs - z‖ = Rs := by
    intro p
    have h1 : Tendsto (fun i => ‖t (φ i + p) - z‖) atTop (𝓝 ‖(sweep F c)^[p] xs - z‖) :=
      ((lim_shift p).sub_const z).norm
    have h2 : Tendsto (fun i => ‖t (φ i + p) - z‖) atTop (𝓝 Rs) :=
      hD.comp (tendsto_atTop_mono (fun i => Nat.le_add_right (φ i) p) hφ.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  have h2m : run F c xs (2 * m) = (sweep F c)^[2] xs := by
    rw [two_mul, run_add_m]; rfl
  have hyS : sweep F c xs ∈ S F c := by
    refine sweep_mem_S hF hc hs hm hz xs ?_
    rw [h2m, dist_eq 2]
    have := dist_eq 0; simpa using this.symm
  refine ⟨sweep F c xs, hyS, ?_⟩
  set y := sweep F c xs
  have hsub : Tendsto (fun i => ‖t (φ i + 1) - y‖) atTop (𝓝 0) := by
    have := ((lim_shift 1).sub_const y).norm
    simpa [y] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨i, hi⟩ := (Metric.tendsto_atTop.1 hsub) ε hε
  refine ⟨φ i + 1, fun n hn => ?_⟩
  have h1 := hi i le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1 ⊢
  exact lt_of_le_of_lt (anti hyS hn) h1

/-- The paper's weights `λ_j / μ_k`, `μ_k = 1 - λ_k`, satisfy the hypotheses. -/
theorem paper_weights (hm : 2 ≤ m) (lam : Fin m → ℝ) (hpos : ∀ k, 0 < lam k)
    (hsum : ∑ k, lam k = 1) :
    (∀ k j, j ≠ k → 0 < lam j / (1 - lam k)) ∧
    (∀ k, ∑ j ∈ univ.erase k, lam j / (1 - lam k) = 1) := by
  have hrest : ∀ k, ∑ j ∈ univ.erase k, lam j = 1 - lam k := by
    intro k; rw [← hsum, ← add_sum_erase _ _ (mem_univ k)]; ring
  have hmu : ∀ k, 0 < 1 - lam k := by
    intro k
    obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ k := by
      by_cases h : k = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun e => h e.symm⟩
    rw [← hrest k]
    exact sum_pos' (fun i _ => (hpos i).le) ⟨j, mem_erase.2 ⟨hj, mem_univ _⟩, hpos j⟩
  refine ⟨fun k j _ => div_pos (hpos j) (hmu k), fun k => ?_⟩
  rw [← sum_div, hrest k, div_self (hmu k).ne']

/-- **Main theorem (finite dimensions), with the paper's weights.** For firmly nonexpansive
`F k` (e.g. `F k = J_{μ_k⁻¹ A_k}` for maximally monotone `A_k`), the Gauss–Seidel iteration
converges to a point of `S` whenever `S ≠ ∅`; and `Fix T = S`. -/
theorem main [FiniteDimensional ℝ E] (hm : 2 ≤ m)
    (hF : ∀ k p q, ‖F k p - F k q‖ ^ 2 ≤ ⟪p - q, F k p - F k q⟫)
    (lam : Fin m → ℝ) (hpos : ∀ k, 0 < lam k) (hsum : ∑ k, lam k = 1)
    (hcdef : ∀ k j, c k j = lam j / (1 - lam k)) :
    (∀ x, sweep F c x = x ↔ x ∈ S F c) ∧
    ((S F c).Nonempty → ∀ x, ∃ y ∈ S F c, Tendsto (fun n => (sweep F c)^[n] x) atTop (𝓝 y)) := by
  obtain ⟨hc', hs'⟩ := paper_weights hm lam hpos hsum
  have hc : ∀ k j, j ≠ k → 0 < c k j := fun k j h => by rw [hcdef]; exact hc' k j h
  have hs : ∀ k, ∑ j ∈ univ.erase k, c k j = 1 := fun k => by simp only [hcdef]; exact hs' k
  exact ⟨fix_iff hF hc hs, fun hS x => converges hF hc hs hm hS x⟩

/-- A resolvent of `μ⁻¹ A` for a monotone relation `A` (`μ > 0`) is firmly nonexpansive. -/
theorem firm_of_resolvent (A : Set (E × E))
    (hA : ∀ x u y v, (x, u) ∈ A → (y, v) ∈ A → 0 ≤ ⟪x - y, u - v⟫)
    (μ : ℝ) (hμ : 0 < μ) (J : E → E) (hJ : ∀ p, (J p, μ • (p - J p)) ∈ A) (p q : E) :
    ‖J p - J q‖ ^ 2 ≤ ⟪p - q, J p - J q⟫ := by
  have h := hA _ _ _ _ (hJ p) (hJ q)
  rw [← smul_sub, inner_smul_right] at h
  have h2 : 0 ≤ ⟪J p - J q, (p - J p) - (q - J q)⟫ := nonneg_of_mul_nonneg_right
    (by linarith [mul_comm μ ⟪J p - J q, (p - J p) - (q - J q)⟫]) hμ
  have e : (p - J p) - (q - J q) = (p - q) - (J p - J q) := by abel
  rw [e, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at h2
  linarith

/-- **Main theorem in the paper's setting.** `A_k` monotone relations, `λ_k > 0`, `Σ λ_k = 1`,
`μ_k = 1 - λ_k`, and `F k` a resolvent of `μ_k⁻¹ A_k`, i.e. `(F k p, μ_k (p - F k p)) ∈ A_k`;
the Gauss–Seidel step replaces `x_k` by `F k (Σ_{j ≠ k} (λ_j/μ_k) x_j)`. Then `Fix T = S`, and in
finite dimensions the iteration converges to a point of `S` whenever `S ≠ ∅`. -/
theorem main_resolvent [FiniteDimensional ℝ E] (hm : 2 ≤ m)
    (A : Fin m → Set (E × E))
    (hA : ∀ k x u y v, (x, u) ∈ A k → (y, v) ∈ A k → 0 ≤ ⟪x - y, u - v⟫)
    (lam : Fin m → ℝ) (hpos : ∀ k, 0 < lam k) (hsum : ∑ k, lam k = 1)
    (hF : ∀ k p, (F k p, (1 - lam k) • (p - F k p)) ∈ A k)
    (hcdef : ∀ k j, c k j = lam j / (1 - lam k)) :
    (∀ x, sweep F c x = x ↔ x ∈ S F c) ∧
    ((S F c).Nonempty → ∀ x, ∃ y ∈ S F c, Tendsto (fun n => (sweep F c)^[n] x) atTop (𝓝 y)) := by
  obtain ⟨hc', hs'⟩ := paper_weights hm lam hpos hsum
  have hmu : ∀ k, 0 < 1 - lam k := by
    intro k
    obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ k := by
      by_cases h : k = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun e => h e.symm⟩
    have := hc' k j hj
    exact (div_pos_iff.1 this).elim (fun h => h.2) (fun h => absurd h.1 (not_lt.2 (hpos j).le))
  have hfirm : ∀ k p q, ‖F k p - F k q‖ ^ 2 ≤ ⟪p - q, F k p - F k q⟫ := fun k p q =>
    firm_of_resolvent (A k) (hA k) (1 - lam k) (hmu k) (F k) (hF k) p q
  exact main hm hfirm lam hpos hsum hcdef

end GS
#print axioms GS.main
#print axioms GS.main_resolvent
#print axioms GS.converges
#print axioms GS.fix_iff
