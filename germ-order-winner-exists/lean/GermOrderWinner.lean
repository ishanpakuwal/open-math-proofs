import Mathlib

open Finset Filter Topology

section PS

lemma ps_zero (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : ∀ q ∈ Set.Ioo (1 - ε) 1, ∑' n, a n * q ^ n = 0) : ∀ n, a n = 0 := by
  set p := FormalMultilinearSeries.ofScalars ℝ a with hp
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt (fun r hr => ?_)
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    refine p.le_radius_of_bound 1 (fun n => ?_)
    rw [hp, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    calc |a n| * (r : ℝ) ^ n ≤ 1 * 1 := by
          gcongr
          · exact ha n
          · exact pow_le_one₀ r.2 hr1.le
      _ = 1 := by ring
  have hball := p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos hrad)
  have hsum : ∀ x : ℝ, p.sum x = ∑' n, a n * x ^ n := by
    intro x
    simp only [FormalMultilinearSeries.sum, hp, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  have han : AnalyticOnNhd ℝ p.sum (Metric.ball (0 : ℝ) 1) := by
    refine hball.analyticOnNhd.mono (fun x hx => ?_)
    rw [Metric.mem_ball] at hx
    rw [Metric.mem_eball]
    calc edist x 0 < 1 := by rw [edist_dist]; simpa using (ENNReal.ofReal_lt_one.mpr hx)
      _ ≤ p.radius := hrad
  set z0 : ℝ := 1 - ε / 2
  have hz0 : z0 ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> simp only [z0] <;> linarith
  have hev : p.sum =ᶠ[𝓝 z0] 0 := by
    have : Set.Ioo (1 - ε) 1 ∈ 𝓝 z0 := Ioo_mem_nhds (by simp only [z0]; linarith)
      (by simp only [z0]; linarith)
    filter_upwards [this] with q hq
    rw [hsum, Pi.zero_apply]; exact h q hq
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
    hz0 hev
  have hev0 : p.sum =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with q hq using heq hq
  have hp0 : p = 0 := hball.hasFPowerSeriesAt.eq_zero_of_eventually hev0
  rw [hp, FormalMultilinearSeries.ofScalars_series_eq_zero] at hp0
  intro n; exact congrFun hp0 n
end PS

namespace Germ

/-- `S` is `D`-avoiding: no two elements differ by an element of `D`. -/
def Avoiding (D : Finset ℕ) (S : Set ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ D, a + d ≠ b

/-- The generating function `S_q = ∑_{n ∈ S} q^n`. -/
noncomputable def gen (S : Set ℕ) (q : ℝ) : ℝ := ∑' n, S.indicator (fun n => q ^ n) n

variable (D : Finset ℕ)

/-- window length -/
def M : ℕ := D.sup id

abbrev State := Finset (Fin (M D))

def allowed (w : State D) (b : Bool) : Prop :=
  b = true → ∀ k : Fin (M D), k.1 + 1 ∈ D → k ∉ w

instance (w : State D) (b : Bool) : Decidable (allowed D w b) := by
  unfold allowed; infer_instance

/-- shift the window and add the new bit at offset 0 -/
def next (w : State D) (b : Bool) : State D :=
  univ.filter (fun k : Fin (M D) => (k.1 = 0 ∧ b = true) ∨ (∃ h : k.1 ≠ 0, (⟨k.1 - 1, by omega⟩ : Fin (M D)) ∈ w))

/-- window of a set at time t: offsets k with t-(k+1) ∈ S -/
noncomputable def win (S : Set ℕ) (t : ℕ) : State D := by
  classical exact univ.filter (fun k : Fin (M D) => k.1 + 1 ≤ t ∧ t - (k.1 + 1) ∈ S)

lemma next_win (S : Set ℕ) (t : ℕ) [Decidable (t ∈ S)] :
    next D (win D S t) (decide (t ∈ S)) = win D S (t + 1) := by
  classical
  ext k
  simp only [next, win, mem_filter, mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro (⟨h0, hb⟩ | ⟨h, h1, h2⟩)
    · refine ⟨by omega, ?_⟩; have : t + 1 - (k.1 + 1) = t := by omega
      rw [this]; exact hb
    · refine ⟨by omega, ?_⟩
      have : t + 1 - (k.1 + 1) = t - (k.1 - 1 + 1) := by omega
      rw [this]; exact h2
  · rintro ⟨h1, h2⟩
    by_cases h0 : k.1 = 0
    · left; refine ⟨h0, ?_⟩; have : t + 1 - (k.1 + 1) = t := by omega
      rw [this] at h2; exact h2
    · right; refine ⟨h0, by omega, ?_⟩
      have : t + 1 - (k.1 + 1) = t - (k.1 - 1 + 1) := by omega
      rw [← this]; exact h2

lemma win_zero (S : Set ℕ) : win D S 0 = ∅ := by
  classical
  ext k; simp [win]

lemma allowed_win (S : Set ℕ) (hS : Avoiding D S) (t : ℕ)
    [Decidable (t ∈ S)] : allowed D (win D S t) (decide (t ∈ S)) := by
  classical
  intro hb k hk hkw
  simp only [decide_eq_true_eq] at hb
  simp only [win, mem_filter, mem_univ, true_and] at hkw
  exact hS _ hkw.2 _ hb _ hk (by omega)

/-- stationary rules -/
def Pol := {σ : State D → Bool // ∀ w, allowed D w (σ w)}

instance : Finite (Pol D) := by unfold Pol; infer_instance

def traj (σ : State D → Bool) (w : State D) : ℕ → State D
  | 0 => w
  | t + 1 => next D (traj σ w t) (σ (traj σ w t))

lemma traj_succ' (σ : State D → Bool) (w : State D) (t : ℕ) :
    traj D σ w (t + 1) = traj D σ (next D w (σ w)) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [traj] at ih ⊢; rw [ih]

def bit (b : Bool) : ℝ := if b then 1 else 0

lemma bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]
lemma bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

/-- value of following a rule from a state -/
noncomputable def V (σ : State D → Bool) (q : ℝ) (w : State D) : ℝ :=
  ∑' t, q ^ t * bit (σ (traj D σ w t))

lemma summable_bits {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (c : ℕ → Bool) :
    Summable (fun t => q ^ t * bit (c t)) := by
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hq0 t) (bit_nonneg _))
    (fun t => ?_) (summable_geometric_of_lt_one hq0 hq1)
  have := bit_le_one (c t)
  calc q ^ t * bit (c t) ≤ q ^ t * 1 := by gcongr
    _ = q ^ t := mul_one _

lemma V_bellman (σ : State D → Bool) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (w : State D) :
    V D σ q w = bit (σ w) + q * V D σ q (next D w (σ w)) := by
  unfold V
  rw [(summable_bits hq0 hq1 _).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, traj]
  congr 1
  rw [← tsum_mul_left]
  congr 1; ext t
  rw [show next D (traj D σ w t) (σ (traj D σ w t)) = traj D σ w (t+1) from rfl, traj_succ']; ring

end Germ

namespace Germ
variable (D : Finset ℕ)

lemma g_bound (g : State D → ℝ) (w : State D) : |g w| ≤ ∑ x, |g x| :=
  Finset.single_le_sum (f := fun x => |g x|) (fun x _ => abs_nonneg _) (Finset.mem_univ w)

lemma tele_upper {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (g : State D → ℝ) (u : ℕ → State D)
    (c : ℕ → Bool) (h : ∀ t, bit (c t) + q * g (u (t + 1)) ≤ g (u t)) :
    ∑' t, q ^ t * bit (c t) ≤ g (u 0) := by
  have part : ∀ N, (∑ t ∈ range N, q ^ t * bit (c t)) + q ^ N * g (u N) ≤ g (u 0) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have := h N
      have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
      have : q ^ N * (bit (c N) + q * g (u (N + 1))) ≤ q ^ N * g (u N) := by gcongr
      have e : q^(N+1) * g (u (N+1)) = q^N * (q * g (u (N+1))) := by ring
      have e2 := mul_add (q^N) (bit (c N)) (q * g (u (N+1)))
      linarith
  set B := ∑ x, |g x|
  have hb : ∀ N, (∑ t ∈ range N, q ^ t * bit (c t)) ≤ g (u 0) + B * q ^ N := by
    intro N
    have h1 := part N
    have h2 : -(B) ≤ g (u N) := by have := g_bound D g (u N); rw [abs_le] at this; linarith
    have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
    nlinarith
  have t1 := (summable_bits hq0 hq1 c).hasSum.tendsto_sum_nat
  have t2 : Filter.Tendsto (fun N => g (u 0) + B * q ^ N) Filter.atTop (nhds (g (u 0) + B * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1))
  simp only [mul_zero, add_zero] at t2
  exact le_of_tendsto_of_tendsto' t1 t2 hb

lemma tele_lower {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (g : State D → ℝ) (u : ℕ → State D)
    (c : ℕ → Bool) (h : ∀ t, g (u t) ≤ bit (c t) + q * g (u (t + 1))) :
    g (u 0) ≤ ∑' t, q ^ t * bit (c t) := by
  have part : ∀ N, g (u 0) ≤ (∑ t ∈ range N, q ^ t * bit (c t)) + q ^ N * g (u N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have := h N
      have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
      have : q ^ N * g (u N) ≤ q ^ N * (bit (c N) + q * g (u (N + 1))) := by gcongr
      have e : q^(N+1) * g (u (N+1)) = q^N * (q * g (u (N+1))) := by ring
      have e2 := mul_add (q^N) (bit (c N)) (q * g (u (N+1)))
      linarith
  set B := ∑ x, |g x|
  have hb : ∀ N, g (u 0) - B * q ^ N ≤ (∑ t ∈ range N, q ^ t * bit (c t)) := by
    intro N
    have h1 := part N
    have h2 : g (u N) ≤ B := by have := g_bound D g (u N); rw [abs_le] at this; linarith
    have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
    nlinarith
  have t1 := (summable_bits hq0 hq1 c).hasSum.tendsto_sum_nat
  have t2 : Filter.Tendsto (fun N => g (u 0) - B * q ^ N) Filter.atTop (nhds (g (u 0) - B * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1))
  simp only [mul_zero, sub_zero] at t2
  exact le_of_tendsto_of_tendsto' t2 t1 hb

/-- no profitable one-step deviation -/
def Opt (q : ℝ) (σ : Pol D) : Prop :=
  ∀ w b, allowed D w b → bit b + q * V D σ.1 q (next D w b) ≤ V D σ.1 q w

lemma exists_opt {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : ∃ σ : Pol D, Opt D q σ := by
  classical
  have : Nonempty (Pol D) := ⟨⟨fun _ => false, fun w h => by simp at h⟩⟩
  obtain ⟨σ, hσ⟩ := Finite.exists_max (fun σ : Pol D => ∑ w, V D σ.1 q w)
  refine ⟨σ, ?_⟩
  by_contra hno
  simp only [Opt, not_forall, not_le] at hno
  obtain ⟨w0, b0, hal, hlt⟩ := hno
  let f : State D → Bool := Function.update σ.1 w0 b0
  have hf : ∀ w, allowed D w (f w) := by
    intro w
    by_cases hw : w = w0
    · subst hw; simp [f, hal]
    · simp [f, hw, σ.2 w]
  let σ' : Pol D := ⟨f, hf⟩
  have step : ∀ x, V D σ.1 q x ≤ bit (f x) + q * V D σ.1 q (next D x (f x)) := by
    intro x
    by_cases hx : x = w0
    · subst hx; simp only [f, Function.update_self]; exact hlt.le
    · simp only [f, Function.update_of_ne hx]; exact (V_bellman D σ.1 hq0 hq1 x).le
  have mono : ∀ x, V D σ.1 q x ≤ V D f q x := by
    intro x
    have := tele_lower D hq0 hq1 (V D σ.1 q) (traj D f x) (fun t => f (traj D f x t))
      (fun t => step _)
    simpa [V, traj] using this
  have strict : V D σ.1 q w0 < V D f q w0 := by
    rw [V_bellman D f hq0 hq1 w0]
    simp only [f, Function.update_self]
    have := mono (next D w0 b0)
    have h2 : q * V D σ.1 q (next D w0 b0) ≤ q * V D (Function.update σ.1 w0 b0) q (next D w0 b0) :=
      mul_le_mul_of_nonneg_left this hq0
    linarith
  have hsum : ∑ w, V D σ.1 q w < ∑ w, V D σ'.1 q w :=
    Finset.sum_lt_sum (fun x _ => mono x) ⟨w0, Finset.mem_univ _, strict⟩
  exact absurd (hσ σ') (not_le.mpr hsum)

lemma gen_eq (S : Set ℕ) (q : ℝ) [DecidablePred (· ∈ S)] :
    gen S q = ∑' t, q ^ t * bit (decide (t ∈ S)) := by
  unfold gen; congr 1; ext t
  by_cases h : t ∈ S <;> simp [h, bit]

lemma opt_ge {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (σ : Pol D) (hσ : Opt D q σ)
    (S : Set ℕ) (hS : Avoiding D S) : gen S q ≤ V D σ.1 q ∅ := by
  classical
  rw [gen_eq]
  have := tele_upper D hq0 hq1 (V D σ.1 q) (win D S) (fun t => decide (t ∈ S)) (fun t => by
    rw [← next_win]; exact hσ _ _ (allowed_win D S hS t))
  rwa [win_zero] at this

/-- the set produced by a rule from the empty window -/
def setOf (σ : State D → Bool) : Set ℕ := {t | σ (traj D σ ∅ t) = true}

lemma traj_eq_win (σ : State D → Bool) : ∀ t, traj D σ ∅ t = win D (setOf D σ) t := by
  classical
  intro t
  induction t with
  | zero => rw [win_zero]; rfl
  | succ t ih =>
    rw [← next_win]
    show next D (traj D σ ∅ t) (σ (traj D σ ∅ t)) = _
    rw [← ih]
    congr 1
    simp only [setOf, Set.mem_ofPred_eq]
    by_cases h : σ (traj D σ ∅ t) = true <;> simp [h]

lemma setOf_avoiding (hD : ∀ d ∈ D, 0 < d) (σ : Pol D) : Avoiding D (setOf D σ.1) := by
  classical
  intro a ha b hb d hd hab
  have hd0 := hD d hd
  have hdM : d ≤ M D := Finset.le_sup (f := id) hd
  let k : Fin (M D) := ⟨d - 1, by omega⟩
  have hk : k ∈ win D (setOf D σ.1) b := by
    simp only [win, mem_filter, mem_univ, true_and, k]
    refine ⟨by omega, ?_⟩
    have : b - (d - 1 + 1) = a := by omega
    rw [this]; exact ha
  have hbit : σ.1 (traj D σ.1 ∅ b) = true := hb
  rw [traj_eq_win] at hbit
  exact σ.2 _ hbit k (by simp only [k]; rw [show d - 1 + 1 = d by omega]; exact hd) hk

lemma V_eq_gen (σ : State D → Bool) {q : ℝ} : V D σ q ∅ = gen (setOf D σ) q := by
  classical
  rw [gen_eq]; unfold V; congr 1; ext t
  simp only [setOf, Set.mem_ofPred_eq]
  by_cases h : σ (traj D σ ∅ t) = true <;> simp [h]

end Germ

namespace Germ
variable (D : Finset ℕ)

lemma traj_periodic (σ : State D → Bool) (w : State D) :
    ∃ N L, 0 < L ∧ ∀ t, N ≤ t → traj D σ w (t + L) = traj D σ w t := by
  classical
  have hc : Fintype.card (State D) < Fintype.card (Fin (Fintype.card (State D) + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card (State D) + 1) => traj D σ w i.1) hc
  have key : ∀ a b : ℕ, a < b → traj D σ w a = traj D σ w b →
      ∃ N L, 0 < L ∧ ∀ t, N ≤ t → traj D σ w (t + L) = traj D σ w t := by
    intro a b hab he
    refine ⟨a, b - a, by omega, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => rw [show a + (b - a) = b by omega]; exact he.symm
    | succ t _ ih =>
      rw [show t + 1 + (b - a) = (t + (b - a)) + 1 by omega]
      simp only [traj]; rw [ih]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key _ _ h heq
  · exact key _ _ h heq.symm

lemma periodic_mul {α : Type*} (f : ℕ → α) (N L : ℕ) (h : ∀ t, N ≤ t → f (t + L) = f t) :
    ∀ k t, N ≤ t → f (t + k * L) = f t := by
  intro k
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    rw [show t + (k + 1) * L = (t + k * L) + L by ring, h _ (by omega), ih t ht]

/-- eventually periodic bounded sequences: the power series has eventually constant sign near 1 -/
lemma sign_settles (c : ℕ → ℝ) (hc : ∀ t, |c t| ≤ 1) (N L : ℕ) (hL : 0 < L)
    (hper : ∀ t, N ≤ t → c (t + L) = c t) :
    ∃ ε > 0, ε ≤ 1 ∧ ((∀ q ∈ Set.Ioo (1 - ε) 1, 0 ≤ ∑' t, q ^ t * c t) ∨
      (∀ q ∈ Set.Ioo (1 - ε) 1, ∑' t, q ^ t * c t < 0)) := by
  classical
  set f : ℝ → ℝ := fun q => ∑' t, q ^ t * c t with hf
  have summ : ∀ q : ℝ, 0 ≤ q → q < 1 → Summable (fun t => q ^ t * c t) := by
    intro q h0 h1
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one h0 h1) (fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 t)]
    calc q ^ t * |c t| ≤ q ^ t * 1 := by gcongr; exact hc t
      _ = q ^ t := mul_one _
  let P : Polynomial ℝ := (∑ t ∈ range (N + L), Polynomial.C (c t) * Polynomial.X ^ t) -
    ∑ t ∈ range N, Polynomial.C (c t) * Polynomial.X ^ (t + L)
  have ident : ∀ q : ℝ, 0 ≤ q → q < 1 → (1 - q ^ L) * f q = P.eval q := by
    intro q h0 h1
    have s := summ q h0 h1
    have e1 := (s.sum_add_tsum_nat_add (N + L)).symm
    have e2 := (s.sum_add_tsum_nat_add N).symm
    have tail : (∑' t, q ^ (t + (N + L)) * c (t + (N + L))) =
        q ^ L * ∑' t, q ^ (t + N) * c (t + N) := by
      rw [← tsum_mul_left]; congr 1; ext t
      rw [show t + (N + L) = (t + N) + L by ring, hper _ (by omega), pow_add]; ring
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hF : f q = ∑' t, q ^ t * c t := rfl
    rw [hF]
    have hA : ∑ t ∈ range N, c t * q ^ (t + L) = q ^ L * ∑ i ∈ range N, q ^ i * c i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; rw [pow_add]; ring
    have hB : ∑ t ∈ range (N + L), c t * q ^ t = ∑ i ∈ range (N + L), q ^ i * c i := by
      apply Finset.sum_congr rfl; intro t _; ring
    rw [hA, hB]
    rw [tail] at e1
    linear_combination e1 - q ^ L * e2
  have pos_den : ∀ q : ℝ, 0 ≤ q → q < 1 → 0 < 1 - q ^ L := by
    intro q h0 h1; have := pow_lt_one₀ h0 h1 (by omega : L ≠ 0); linarith
  by_cases hP : P = 0
  · refine ⟨1, one_pos, le_rfl, Or.inl fun q hq => ?_⟩
    have h0 : 0 ≤ q := by have := hq.1; linarith
    have := ident q h0 hq.2
    rw [hP, Polynomial.eval_zero] at this
    have hd := pos_den q h0 hq.2
    have : f q = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    exact this.ge
  · set R : Finset ℝ := P.roots.toFinset.filter (· < 1)
    set E : Finset ℝ := insert 1 (R.image (fun r => 1 - r))
    have hE : E.Nonempty := Finset.insert_nonempty _ _
    set ε := E.min' hE
    have εpos : 0 < ε := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]; exact one_pos
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
        have := (Finset.mem_filter.mp hr).2; linarith
    have εle : ε ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have noroot : ∀ q ∈ Set.Ioo (1 - ε) 1, P.eval q ≠ 0 := by
      intro q hq hroot
      have hr : q ∈ R := by
        rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP]
        exact ⟨hroot, hq.2⟩
      have : ε ≤ 1 - q := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr))
      linarith [hq.1]
    have same : ∀ q ∈ Set.Ioo (1 - ε) 1, ∀ q' ∈ Set.Ioo (1 - ε) 1,
        0 < P.eval q → 0 < P.eval q' := by
      intro q hq q' hq' hpos
      by_contra hneg
      have hlt : P.eval q' < 0 := lt_of_le_of_ne (not_lt.mp hneg) (noroot q' hq')
      have hcont : ContinuousOn (fun x => P.eval x) (Set.uIcc q q') :=
        P.continuous.continuousOn
      have hmem : (0 : ℝ) ∈ Set.uIcc (P.eval q) (P.eval q') :=
        Set.mem_uIcc.mpr (Or.inr ⟨hlt.le, hpos.le⟩)
      obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc hcont hmem
      have hxI : x ∈ Set.Ioo (1 - ε) 1 := (Set.ordConnected_Ioo.uIcc_subset hq hq') hx
      exact noroot x hxI hx0
    have q0I : 1 - ε / 2 ∈ Set.Ioo (1 - ε) 1 := ⟨by linarith, by linarith⟩
    refine ⟨ε, εpos, εle, ?_⟩
    have fsign : ∀ q ∈ Set.Ioo (1 - ε) 1, f q = P.eval q / (1 - q ^ L) := by
      intro q hq
      have h0 : 0 ≤ q := by have := hq.1; linarith
      have hd := pos_den q h0 hq.2
      rw [← ident q h0 hq.2]; field_simp
    by_cases h0 : 0 < P.eval (1 - ε / 2)
    · left; intro q hq
      have h0q : 0 ≤ q := by have := hq.1; linarith
      show 0 ≤ f q
      rw [fsign q hq]
      exact div_nonneg (same _ q0I q hq h0).le (pos_den q h0q hq.2).le
    · right; intro q hq
      have h0q : 0 ≤ q := by have := hq.1; linarith
      show f q < 0
      rw [fsign q hq]
      have hneg : P.eval q < 0 := by
        rcases lt_or_gt_of_ne (noroot q hq) with h | h
        · exact h
        · exact absurd (same q hq _ q0I h) h0
      exact div_neg_of_neg_of_pos hneg (pos_den q h0q hq.2)

end Germ

namespace Germ
variable (D : Finset ℕ)

lemma pair_sign (σ τ : State D → Bool) :
    ∃ ε > 0, ε ≤ 1 ∧ ((∀ q ∈ Set.Ioo (1 - ε) 1, 0 ≤ V D σ q ∅ - V D τ q ∅) ∨
      (∀ q ∈ Set.Ioo (1 - ε) 1, V D σ q ∅ - V D τ q ∅ < 0)) := by
  obtain ⟨N1, L1, hL1, h1⟩ := traj_periodic D σ ∅
  obtain ⟨N2, L2, hL2, h2⟩ := traj_periodic D τ ∅
  set c : ℕ → ℝ := fun t => bit (σ (traj D σ ∅ t)) - bit (τ (traj D τ ∅ t)) with hc
  have hcb : ∀ t, |c t| ≤ 1 := by
    intro t; rw [abs_le]
    have := bit_nonneg (σ (traj D σ ∅ t)); have := bit_le_one (σ (traj D σ ∅ t))
    have := bit_nonneg (τ (traj D τ ∅ t)); have := bit_le_one (τ (traj D τ ∅ t))
    constructor <;> simp only [hc] <;> linarith
  have hper : ∀ t, max N1 N2 ≤ t → c (t + L1 * L2) = c t := by
    intro t ht
    have a := periodic_mul (traj D σ ∅) N1 L1 h1 L2 t (by omega)
    have b := periodic_mul (traj D τ ∅) N2 L2 h2 L1 t (by omega)
    simp only [hc]
    rw [show L1 * L2 = L2 * L1 by ring, a, show L2 * L1 = L1 * L2 by ring, b]
  obtain ⟨ε, hε, hε1, hs⟩ := sign_settles c hcb (max N1 N2) (L1 * L2) (Nat.mul_pos hL1 hL2) hper
  have eq : ∀ q ∈ Set.Ioo (1 - ε) 1, V D σ q ∅ - V D τ q ∅ = ∑' t, q ^ t * c t := by
    intro q hq
    have h0 : 0 ≤ q := by have := hq.1; linarith
    unfold V
    rw [← (summable_bits h0 hq.2 _).tsum_sub (summable_bits h0 hq.2 _)]
    congr 1; ext t; simp only [hc]; ring
  refine ⟨ε, hε, hε1, ?_⟩
  rcases hs with h | h
  · left; intro q hq; rw [eq q hq]; exact h q hq
  · right; intro q hq; rw [eq q hq]; exact h q hq

lemma pol_nonempty : Nonempty (Pol D) := ⟨⟨fun _ => false, fun w h => by simp at h⟩⟩

/-- **Main theorem** (conjecture `conj:avoid-uniq` of Abrams–Landau–Landau–Pommersheim–Propp–
Russell, *Germ order for one-dimensional packings*): for every finite set `D` of positive
integers (the empty set included) there is a `D`-avoiding set `S ⊆ ℕ` such that every
`D`-avoiding `S'` satisfies `S'_q ≤ S_q` for all `q` in an interval `(1 - ε, 1)`.
Here `ε` can even be chosen independently of `S'`. The proof is an application of
Blackwell's argument (1962) on optimal stationary policies for discount factors near 1. -/
theorem winner_exists (hD : ∀ d ∈ D, 0 < d) :
    ∃ S : Set ℕ, Avoiding D S ∧ ∃ ε > 0, ∀ S' : Set ℕ, Avoiding D S' →
      ∀ q ∈ Set.Ioo (1 - ε) 1, gen S' q ≤ gen S q := by
  classical
  have := pol_nonempty D
  let _ : Fintype (Pol D × Pol D) := Fintype.ofFinite _
  have h := fun p : Pol D × Pol D => pair_sign D p.1.1 p.2.1
  choose e he he1 hs using h
  have hne : (Finset.univ : Finset (Pol D × Pol D)).Nonempty := Finset.univ_nonempty
  set ε := Finset.univ.inf' hne e with hεdef
  have εpos : 0 < ε := by
    rw [Finset.lt_inf'_iff]; intro p _; exact he p
  have εle : ∀ p, ε ≤ e p := fun p => Finset.inf'_le _ (Finset.mem_univ p)
  obtain ⟨σ0⟩ := ‹Nonempty (Pol D)›
  have ε1 : ε ≤ 1 := (εle (σ0, σ0)).trans (he1 _)
  set q1 := 1 - ε / 2
  have q1I : q1 ∈ Set.Ioo (1 - ε) 1 := ⟨by simp only [q1]; linarith, by simp only [q1]; linarith⟩
  have q10 : 0 ≤ q1 := by simp only [q1]; linarith
  obtain ⟨σs, hσs⟩ := exists_opt D q10 q1I.2
  refine ⟨setOf D σs.1, setOf_avoiding D hD σs, ε, εpos, fun S' hS' q hq => ?_⟩
  have hq0 : 0 ≤ q := by have := hq.1; linarith
  obtain ⟨σq, hσq⟩ := exists_opt D hq0 hq.2
  have step1 := opt_ge D hq0 hq.2 σq hσq S' hS'
  have sub : ∀ p, Set.Ioo (1 - ε) 1 ⊆ Set.Ioo (1 - e p) 1 := fun p x hx =>
    ⟨by have := εle p; linarith [hx.1], hx.2⟩
  have step2 : V D σq.1 q ∅ ≤ V D σs.1 q ∅ := by
    rcases hs (σs, σq) with hA | hB
    · have := hA q (sub _ hq); simp only at this; linarith
    · exfalso
      have hlt := hB q1 (sub _ q1I); simp only at hlt
      have hge := opt_ge D q10 q1I.2 σs hσs (setOf D σq.1) (setOf_avoiding D hD σq)
      rw [← V_eq_gen] at hge
      linarith
  rw [← V_eq_gen]
  linarith

/-- The winner produced above is eventually periodic. -/
theorem winner_exists_periodic (hD : ∀ d ∈ D, 0 < d) :
    ∃ S : Set ℕ, Avoiding D S ∧ (∃ N L, 0 < L ∧ ∀ t, N ≤ t → (t ∈ S ↔ t + L ∈ S)) ∧
      ∃ ε > 0, ∀ S' : Set ℕ, Avoiding D S' →
      ∀ q ∈ Set.Ioo (1 - ε) 1, gen S' q ≤ gen S q := by
  classical
  have := pol_nonempty D
  let _ : Fintype (Pol D × Pol D) := Fintype.ofFinite _
  have h := fun p : Pol D × Pol D => pair_sign D p.1.1 p.2.1
  choose e he he1 hs using h
  have hne : (Finset.univ : Finset (Pol D × Pol D)).Nonempty := Finset.univ_nonempty
  set ε := Finset.univ.inf' hne e with hεdef
  have εpos : 0 < ε := by
    rw [Finset.lt_inf'_iff]; intro p _; exact he p
  have εle : ∀ p, ε ≤ e p := fun p => Finset.inf'_le _ (Finset.mem_univ p)
  obtain ⟨σ0⟩ := ‹Nonempty (Pol D)›
  set q1 := 1 - ε / 2
  have q1I : q1 ∈ Set.Ioo (1 - ε) 1 := ⟨by simp only [q1]; linarith, by simp only [q1]; linarith⟩
  have ε1 : ε ≤ 1 := (εle (σ0, σ0)).trans (he1 _)
  have q10 : 0 ≤ q1 := by simp only [q1]; linarith
  obtain ⟨σs, hσs⟩ := exists_opt D q10 q1I.2
  obtain ⟨N, L, hL, hper⟩ := traj_periodic D σs.1 ∅
  refine ⟨setOf D σs.1, setOf_avoiding D hD σs, ⟨N, L, hL, fun t ht => ?_⟩, ε, εpos,
    fun S' hS' q hq => ?_⟩
  · simp only [setOf, Set.mem_ofPred_eq]; rw [hper t ht]
  have hq0 : 0 ≤ q := by have := hq.1; linarith
  obtain ⟨σq, hσq⟩ := exists_opt D hq0 hq.2
  have step1 := opt_ge D hq0 hq.2 σq hσq S' hS'
  have sub : ∀ p, Set.Ioo (1 - ε) 1 ⊆ Set.Ioo (1 - e p) 1 := fun p x hx =>
    ⟨by have := εle p; linarith [hx.1], hx.2⟩
  have step2 : V D σq.1 q ∅ ≤ V D σs.1 q ∅ := by
    rcases hs (σs, σq) with hA | hB
    · have := hA q (sub _ hq); simp only at this; linarith
    · exfalso
      have hlt := hB q1 (sub _ q1I); simp only at hlt
      have hge := opt_ge D q10 q1I.2 σs hσs (setOf D σq.1) (setOf_avoiding D hD σq)
      rw [← V_eq_gen] at hge
      linarith
  rw [← V_eq_gen]
  linarith

/-- The paper's exact form: for each competitor `S'` there is an `ε`. -/
theorem germ_order_winner (hD : ∀ d ∈ D, 0 < d) :
    ∃ S : Set ℕ, Avoiding D S ∧ ∀ S' : Set ℕ, Avoiding D S' →
      ∃ ε > 0, ∀ q ∈ Set.Ioo (1 - ε) 1, gen S' q ≤ gen S q := by
  obtain ⟨S, hS, ε, hε, h⟩ := winner_exists D hD
  exact ⟨S, hS, fun S' hS' => ⟨ε, hε, h S' hS'⟩⟩

end Germ


namespace Germ

/-- germ order: `S ⪯ T` iff `S_q ≤ T_q` on some interval `(1 - ε, 1)` -/
def GermLe (S T : Set ℕ) : Prop := ∃ ε > 0, ∀ q ∈ Set.Ioo (1 - ε) 1, gen S q ≤ gen T q

/-- germ-maximal `D`-avoiding set (no `D`-avoiding set is strictly larger) -/
def GermMaximal (D : Finset ℕ) (S : Set ℕ) : Prop :=
  Avoiding D S ∧ ∀ T, Avoiding D T → GermLe S T → GermLe T S

lemma gen_summable (S : Set ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable (fun n => S.indicator (fun n => q ^ n) n) :=
  Summable.of_nonneg_of_le (fun n => Set.indicator_nonneg (fun n _ => pow_nonneg h0 n) n)
    (fun n => Set.indicator_le_self' (fun n _ => pow_nonneg h0 n) n)
    (summable_geometric_of_lt_one h0 h1)

/-- equal germs force equal sets (identity theorem for power series) -/
lemma eq_of_germ (S T : Set ℕ) (h1 : GermLe S T) (h2 : GermLe T S) : S = T := by
  classical
  obtain ⟨ε1, hε1, k1⟩ := h1
  obtain ⟨ε2, hε2, k2⟩ := h2
  set ε := min (min ε1 ε2) 1
  have hε : 0 < ε := lt_min (lt_min hε1 hε2) one_pos
  set a : ℕ → ℝ := fun n => S.indicator 1 n - T.indicator 1 n with ha
  have hab : ∀ n, |a n| ≤ 1 := by
    intro n; simp only [ha]
    by_cases hs : n ∈ S <;> by_cases ht : n ∈ T <;> simp [hs, ht]
  have hz := ps_zero a hab ε hε (min_le_right _ _) (fun q hq => by
    have h0 : 0 ≤ q := by have := hq.1; have : ε ≤ 1 := min_le_right _ _; linarith
    have q1 : q ∈ Set.Ioo (1 - ε1) 1 :=
      ⟨by have : ε ≤ ε1 := (min_le_left _ _).trans (min_le_left _ _); linarith [hq.1], hq.2⟩
    have q2 : q ∈ Set.Ioo (1 - ε2) 1 :=
      ⟨by have : ε ≤ ε2 := (min_le_left _ _).trans (min_le_right _ _); linarith [hq.1], hq.2⟩
    have e1 := k1 q q1; have e2 := k2 q q2
    have : ∑' n, a n * q ^ n = gen S q - gen T q := by
      unfold gen
      rw [← (gen_summable S h0 hq.2).tsum_sub (gen_summable T h0 hq.2)]
      congr 1; ext n; simp only [ha]
      by_cases hs : n ∈ S <;> by_cases ht : n ∈ T <;> simp [hs, ht]
    rw [this]; linarith)
  ext n
  have := hz n; simp only [ha] at this
  by_cases hs : n ∈ S <;> by_cases ht : n ∈ T <;> simp_all

/-- **Propp's Conjecture 3** (arXiv 1704.08785; also `conj:avoid-uniq` of
Abrams–Landau–Landau–Pommersheim–Propp–Russell): for every finite set `D` of positive
integers there is a unique germ-maximal `D`-avoiding set; it is ultimately periodic and
beats every `D`-avoiding set in germ order. Proof: an application of Blackwell's argument. -/
theorem propp_conjecture (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) :
    ∃ S : Set ℕ, GermMaximal D S ∧ (∀ T, GermMaximal D T → T = S) ∧
      (∀ T, Avoiding D T → GermLe T S) ∧
      (∃ N L, 0 < L ∧ ∀ t, N ≤ t → (t ∈ S ↔ t + L ∈ S)) := by
  obtain ⟨S, hS, hper, ε, hε, h⟩ := winner_exists_periodic D hD
  have win : ∀ T, Avoiding D T → GermLe T S := fun T hT => ⟨ε, hε, h T hT⟩
  refine ⟨S, ⟨hS, fun T hT _ => win T hT⟩, fun T hT => ?_, win, hper⟩
  exact eq_of_germ T S (win T hT.1) (hT.2 S hS (win T hT.1))

end Germ

#print axioms Germ.propp_conjecture
#print axioms Germ.germ_order_winner
