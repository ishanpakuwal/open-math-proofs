/-
  AI-assisted proof (Claude).
  Constant-parameter Nesterov (step 1/L, momentum (√κ-1)/(√κ+1)) on the time-varying
  quadratics f_t(x) = (h_t/2) x², all μ-strongly convex and L-smooth with the common
  minimiser 0, with μ = 1 and L = κ.  Schedule: three steps with h = 1, then one with h = κ.
  For every real κ ≥ 18 the iterates are unbounded.
  (Scaling x and the costs reduces general μ > 0 to μ = 1.)
-/
import Mathlib

open Real

namespace NesterovSwitch

/-- Nesterov step on f(x) = (h/2)x² (gradient h*y), state p = (x_t, x_{t-1}):
    y_t = x_t + β (x_t - x_{t-1}),  x_{t+1} = y_t - α * (h * y_t). -/
noncomputable def step (α β h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y := p.1 + β * (p.1 - p.2)
  (y - α * (h * y), p.1)

/-- curvature schedule: h_t = 1 for t mod 4 ∈ {0,1,2}, h_t = κ for t mod 4 = 3 -/
noncomputable def sched (κ : ℝ) (t : ℕ) : ℝ := if t % 4 = 3 then κ else 1

/-- Nesterov iterates from x_0 = 0, x_{-1} = 1, with α = 1/κ, β = (√κ-1)/(√κ+1). -/
noncomputable def traj (κ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | t + 1 => step (1 / κ) ((√κ - 1) / (√κ + 1)) (sched κ t) (traj κ t)

/-- one period, algebraically: (0, v) ↦ (0, c v) with a = βq, b = (1+β)q, c = -a(b²-a). -/
lemma period (α β κ v : ℝ) (hk : α * κ = 1) :
    step α β κ (step α β 1 (step α β 1 (step α β 1 (0, v)))) =
      (0, -(β * (1 - α)) * (((1 + β) * (1 - α)) ^ 2 - β * (1 - α)) * v) := by
  simp only [step, Prod.mk.injEq]
  constructor
  · have key : ∀ y : ℝ, y - α * (κ * y) = 0 := fun y => by linear_combination (-y) * hk
    exact key _
  · ring

lemma traj_period (κ : ℝ) (hκ : 1 < κ) (k : ℕ) :
    traj κ (4 * k) =
      (0, (-(((√κ - 1) / (√κ + 1)) * (1 - 1 / κ)) *
        (((1 + (√κ - 1) / (√κ + 1)) * (1 - 1 / κ)) ^ 2 - ((√κ - 1) / (√κ + 1)) * (1 - 1 / κ))) ^ k) := by
  induction k with
  | zero => simp [traj]
  | succ k ih =>
    have e : 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 := by ring
    rw [e]
    simp only [traj]
    have s0 : sched κ (4 * k) = 1 := by unfold sched; split_ifs <;> first | rfl | omega
    have s1 : sched κ (4 * k + 1) = 1 := by unfold sched; split_ifs <;> first | rfl | omega
    have s2 : sched κ (4 * k + 1 + 1) = 1 := by unfold sched; split_ifs <;> first | rfl | omega
    have s3 : sched κ (4 * k + 1 + 1 + 1) = κ := by unfold sched; split_ifs <;> first | rfl | omega
    rw [s0, s1, s2, s3, ih]
    have hk : 1 / κ * κ = 1 := by field_simp
    rw [period _ _ _ _ hk, pow_succ]
    simp only [Prod.mk.injEq, true_and]
    ring

/-- the period multiplier equals -3 r⁴ with r = 1 - 1/√κ, and exceeds 1 in absolute value. -/
lemma multiplier (κ : ℝ) (hκ : 18 ≤ κ) :
    1 < |(-(((√κ - 1) / (√κ + 1)) * (1 - 1 / κ)) *
        (((1 + (√κ - 1) / (√κ + 1)) * (1 - 1 / κ)) ^ 2 - ((√κ - 1) / (√κ + 1)) * (1 - 1 / κ)))| := by
  set s := √κ with hs
  have hs2 : s ^ 2 = κ := by rw [hs]; exact sq_sqrt (by linarith)
  have hs0 : 0 < s := by rw [hs]; exact sqrt_pos.mpr (by linarith)
  have hsl : (424 : ℝ) / 100 ≤ s := by nlinarith
  have h1 : s + 1 ≠ 0 := by linarith
  have hκ0 : κ ≠ 0 := by linarith
  have hr : (-(((s - 1) / (s + 1)) * (1 - 1 / κ)) *
        (((1 + (s - 1) / (s + 1)) * (1 - 1 / κ)) ^ 2 - ((s - 1) / (s + 1)) * (1 - 1 / κ)))
        = -3 * (1 - 1 / s) ^ 4 := by
    rw [← hs2]; field_simp; ring
  rw [hr]
  have hr0 : (191 : ℝ) / 250 ≤ 1 - 1 / s := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hs0]; nlinarith
  have : ((191 : ℝ) / 250) ^ 4 ≤ (1 - 1 / s) ^ 4 := pow_le_pow_left₀ (by norm_num) hr0 4
  rw [abs_of_neg (by nlinarith [pow_pos (show (0:ℝ) < 191/250 by norm_num) 4])]
  nlinarith

/-- Main theorem: for every κ ≥ 18 the Nesterov iterates x_t are unbounded
    (traj κ t = (x_t, x_{t-1})). -/
theorem unbounded (κ : ℝ) (hκ : 18 ≤ κ) : ∀ M : ℝ, ∃ t : ℕ, M < |(traj κ t).2| := by
  intro M
  set c := (-(((√κ - 1) / (√κ + 1)) * (1 - 1 / κ)) *
        (((1 + (√κ - 1) / (√κ + 1)) * (1 - 1 / κ)) ^ 2 - ((√κ - 1) / (√κ + 1)) * (1 - 1 / κ)))
  have hc : 1 < |c| := multiplier κ hκ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M hc
  refine ⟨4 * k, ?_⟩
  rw [traj_period κ (by linarith) k, abs_pow]
  exact hk

end NesterovSwitch

#print axioms NesterovSwitch.unbounded
