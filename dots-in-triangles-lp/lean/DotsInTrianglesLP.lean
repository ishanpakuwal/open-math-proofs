import Mathlib

open Finset

namespace Dots

/-- The cells of the triangle of side `n`, labelled as in the paper: `x i j` with `1 ≤ j ≤ i ≤ n`. -/
def cells (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.2 ≤ p.1)

section Generic

variable (n k : ℕ) (g : ℕ → ℝ)

/-- additive weight in barycentric coordinates -/
noncomputable def X (a b c : ℕ) : ℝ := if a ≤ k ∧ b ≤ k ∧ c ≤ k then g a + g b + g c else 0

theorem X_swap12 (a b c : ℕ) : X k g a b c = X k g b a c := by
  unfold X
  by_cases h : a ≤ k ∧ b ≤ k ∧ c ≤ k
  · rw [if_pos h, if_pos ⟨h.2.1, h.1, h.2.2⟩]; ring
  · rw [if_neg h, if_neg]; tauto

theorem X_swap13 (a b c : ℕ) : X k g a b c = X k g c b a := by
  unfold X
  by_cases h : a ≤ k ∧ b ≤ k ∧ c ≤ k
  · rw [if_pos h, if_pos ⟨h.2.2, h.2.1, h.1⟩]; ring
  · rw [if_neg h, if_neg]; tauto

/-- the candidate fractional solution -/
noncomputable def sol (p : ℕ × ℕ) : ℝ := X k g (p.1 - p.2) (p.2 - 1) (n - p.1)

/-- sum along a line, in barycentric coordinates -/
noncomputable def line (v : ℕ) : ℝ := ∑ w ∈ range (n - 1 - v + 1), X k g v w (n - 1 - v - w)

theorem row_fibre (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ∑ p ∈ (cells n).filter (fun p => p.1 = i), sol n k g p = line n k g (n - i) := by
  unfold line sol
  have hM : n - 1 - (n - i) + 1 = i := by omega
  rw [hM]
  symm
  refine Finset.sum_nbij' (fun w => (i, w + 1)) (fun p => p.2 - 1) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [mem_coe, mem_range] at hw
    simp only [cells, mem_coe, mem_filter, mem_product, mem_Icc, and_true, true_and]

    omega
  · intro p hp
    simp only [cells, mem_coe, mem_filter, mem_product, mem_Icc] at hp
    simp only [mem_coe, mem_range]
    omega
  · intro w hw; simp
  · intro p hp
    simp only [cells, mem_coe, mem_filter, mem_product, mem_Icc] at hp
    ext <;> simp <;> omega
  · intro w hw
    simp only [mem_range] at hw
    simp only
    rw [X_swap13]
    have e1 : n - 1 - (n - i) - w = i - (w + 1) := by omega
    have e2 : w + 1 - 1 = w := by omega
    rw [e1, e2]

theorem col_fibre (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ∑ p ∈ (cells n).filter (fun p => p.2 = j), sol n k g p = line n k g (j - 1) := by
  unfold line sol
  have hM : n - 1 - (j - 1) + 1 = n - j + 1 := by omega
  rw [hM]
  symm
  refine Finset.sum_nbij' (fun a => (j + a, j)) (fun p => p.1 - j) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [mem_coe, mem_range] at hw
    simp only [cells, mem_coe, mem_filter, mem_product, mem_Icc, and_true, true_and]
    omega
  · intro p hp
    simp only [cells, mem_coe, mem_filter, mem_product, mem_Icc] at hp
    simp only [mem_coe, mem_range]
    omega
  · intro w hw; simp
  · intro p hp
    simp only [cells, mem_coe, mem_filter, mem_product, mem_Icc] at hp
    ext <;> simp <;> omega
  · intro w hw
    simp only [mem_range] at hw
    simp only
    rw [X_swap12]
    have e1 : j + w - j = w := by omega
    have e2 : n - 1 - (j - 1) - w = n - (j + w) := by omega
    rw [e1, e2]

theorem diag_fibre (d : ℕ) (hd : d < n) :
    ∑ p ∈ (cells n).filter (fun p => p.1 - p.2 = d), sol n k g p = line n k g d := by
  unfold line sol
  have hM : n - 1 - d + 1 = n - d := by omega
  rw [hM]
  symm
  refine Finset.sum_nbij' (fun b => (d + b + 1, b + 1)) (fun p => p.2 - 1) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [mem_coe, mem_range] at hw
    simp only [cells, mem_coe, mem_filter, mem_product, mem_Icc, and_true, true_and]
    omega
  · intro p hp
    simp only [cells, mem_coe, mem_filter, mem_product, mem_Icc] at hp
    simp only [mem_coe, mem_range]
    omega
  · intro w hw; simp
  · intro p hp
    simp only [cells, mem_coe, mem_filter, mem_product, mem_Icc] at hp
    ext <;> simp <;> omega
  · intro w hw
    simp only [mem_range] at hw
    simp only
    have e1 : d + w + 1 - (w + 1) = d := by omega
    have e2 : w + 1 - 1 = w := by omega
    have e3 : n - 1 - d - w = n - (d + w + 1) := by omega
    rw [e1, e2, e3]

theorem X_nonneg (hg : ∀ w, 0 ≤ g w) (a b c : ℕ) : 0 ≤ X k g a b c := by
  unfold X; split_ifs
  · have := hg a; have := hg b; have := hg c; linarith
  · exact le_refl 0

/-- generic evaluation of a line sum -/
theorem line_eval (M v : ℕ) (hM : M ≤ 2 * k) (hv : v ≤ k) :
    ∑ w ∈ range (M + 1), X k g v w (M - w) =
      ((min k M + 1 - (M - k) : ℕ) : ℝ) * g v + 2 * ∑ w ∈ Icc (M - k) (min k M), g w := by
  have h1 : ∑ w ∈ range (M + 1), X k g v w (M - w) =
      ∑ w ∈ Icc (M - k) (min k M), (g v + g w + g (M - w)) := by
    unfold X
    rw [← Finset.sum_filter_add_sum_filter_not (range (M + 1)) (fun w => w ≤ k ∧ M - w ≤ k)]
    have hz : ∑ w ∈ (range (M + 1)).filter (fun w => ¬ (w ≤ k ∧ M - w ≤ k)),
        (if v ≤ k ∧ w ≤ k ∧ M - w ≤ k then g v + g w + g (M - w) else 0) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [mem_filter] at hw
      rw [if_neg]; tauto
    rw [hz, add_zero]
    have hs : (range (M + 1)).filter (fun w => w ≤ k ∧ M - w ≤ k) = Icc (M - k) (min k M) := by
      ext w; simp only [mem_filter, mem_range, mem_Icc]; omega
    rw [hs]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [mem_Icc] at hw
    rw [if_pos ⟨hv, by omega, by omega⟩]
  have h2 : ∑ w ∈ Icc (M - k) (min k M), g (M - w) = ∑ w ∈ Icc (M - k) (min k M), g w := by
    refine Finset.sum_nbij' (fun w => M - w) (fun w => M - w) ?_ ?_ ?_ ?_ ?_
    · intro w hw; simp only [mem_coe, mem_Icc] at hw ⊢; omega
    · intro w hw; simp only [mem_coe, mem_Icc] at hw ⊢; omega
    · intro w hw; simp only [mem_coe, mem_Icc] at hw; omega
    · intro w hw; simp only [mem_coe, mem_Icc] at hw; omega
    · intro w hw; rfl
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, h2, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul]
  ring

theorem line_zero_of_gt (v : ℕ) (hv : k < v) : line n k g v = 0 := by
  unfold line X
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [if_neg]; omega

end Generic

/-! ### The linear program -/

/-- Feasibility for the paper's linear program: nonnegative weights on the cells with every row,
column and standard diagonal summing to at most `1`. -/
def Feasible (n : ℕ) (x : ℕ × ℕ → ℝ) : Prop :=
  (∀ p ∈ cells n, 0 ≤ x p) ∧
  (∀ i, ∑ p ∈ (cells n).filter (fun p => p.1 = i), x p ≤ 1) ∧
  (∀ j, ∑ p ∈ (cells n).filter (fun p => p.2 = j), x p ≤ 1) ∧
  (∀ d, ∑ p ∈ (cells n).filter (fun p => p.1 - p.2 = d), x p ≤ 1)

/-- objective: total weight -/
def objective (n : ℕ) (x : ℕ × ℕ → ℝ) : ℝ := ∑ p ∈ cells n, x p

/-- `LP n`, the optimum of the linear program. -/
noncomputable def LP (n : ℕ) : ℝ := sSup {s | ∃ x, Feasible n x ∧ objective n x = s}

theorem sum_range_reflect' (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 n, f (n - i) = ∑ v ∈ range n, f v := by
  refine Finset.sum_nbij' (fun i => n - i) (fun v => n - v) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_coe, mem_Icc, mem_range] at hi ⊢; omega
  · intro i hi; simp only [mem_coe, mem_Icc, mem_range] at hi ⊢; omega
  · intro i hi; simp only [mem_coe, mem_Icc] at hi; omega
  · intro i hi; simp only [mem_coe, mem_range] at hi; omega
  · intro i hi; rfl

theorem sum_Icc_pred (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 n, f (j - 1) = ∑ v ∈ range n, f v := by
  refine Finset.sum_nbij' (fun j => j - 1) (fun v => v + 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_coe, mem_Icc, mem_range] at hi ⊢; omega
  · intro i hi; simp only [mem_coe, mem_Icc, mem_range] at hi ⊢; omega
  · intro i hi; simp only [mem_coe, mem_Icc] at hi; omega
  · intro i hi; simp only [mem_coe, mem_range] at hi; omega
  · intro i hi; rfl

/-- Weak duality with a symmetric dual: line weights `y`. -/
theorem objective_le (n : ℕ) (y : ℕ → ℝ) (hy : ∀ v, 0 ≤ y v)
    (hcov : ∀ p ∈ cells n, 1 ≤ y (n - p.1) + y (p.2 - 1) + y (p.1 - p.2))
    (x : ℕ × ℕ → ℝ) (hx : Feasible n x) :
    objective n x ≤ 3 * ∑ v ∈ range n, y v := by
  obtain ⟨h0, hr, hc, hd⟩ := hx
  have step1 : objective n x ≤ ∑ p ∈ cells n, (x p * y (n - p.1) + x p * y (p.2 - 1) +
      x p * y (p.1 - p.2)) := by
    unfold objective
    refine Finset.sum_le_sum fun p hp => ?_
    have := h0 p hp
    have := hcov p hp
    nlinarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at step1
  have e1 : ∑ p ∈ cells n, x p * y (n - p.1) ≤ ∑ v ∈ range n, y v := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := cells n) (t := Icc 1 n) (g := fun p => p.1)
      (fun p hp => by simp only [cells, mem_filter, mem_product, mem_Icc] at hp ⊢; omega)]
    rw [← sum_range_reflect']
    refine Finset.sum_le_sum fun i _ => ?_
    have : ∑ p ∈ (cells n).filter (fun p => p.1 = i), x p * y (n - p.1) =
        (∑ p ∈ (cells n).filter (fun p => p.1 = i), x p) * y (n - i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [mem_filter] at hp; rw [hp.2]
    rw [this]
    have := hr i; have := hy (n - i); nlinarith
  have e2 : ∑ p ∈ cells n, x p * y (p.2 - 1) ≤ ∑ v ∈ range n, y v := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := cells n) (t := Icc 1 n) (g := fun p => p.2)
      (fun p hp => by simp only [cells, mem_filter, mem_product, mem_Icc] at hp ⊢; omega)]
    rw [← sum_Icc_pred]
    refine Finset.sum_le_sum fun i _ => ?_
    have : ∑ p ∈ (cells n).filter (fun p => p.2 = i), x p * y (p.2 - 1) =
        (∑ p ∈ (cells n).filter (fun p => p.2 = i), x p) * y (i - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [mem_filter] at hp; rw [hp.2]
    rw [this]
    have := hc i; have := hy (i - 1); nlinarith
  have e3 : ∑ p ∈ cells n, x p * y (p.1 - p.2) ≤ ∑ v ∈ range n, y v := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := cells n) (t := range n) (g := fun p => p.1 - p.2)
      (fun p hp => by simp only [cells, mem_filter, mem_product, mem_Icc, mem_range] at hp ⊢; omega)]
    refine Finset.sum_le_sum fun i _ => ?_
    have : ∑ p ∈ (cells n).filter (fun p => p.1 - p.2 = i), x p * y (p.1 - p.2) =
        (∑ p ∈ (cells n).filter (fun p => p.1 - p.2 = i), x p) * y i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [mem_filter] at hp; rw [hp.2]
    rw [this]
    have := hd i; have := hy i; nlinarith
  linarith

/-- The primal side: the additive candidate is feasible if every line sum is at most one, and its
objective is the sum of the line sums. -/
theorem sol_feasible (n k : ℕ) (g : ℕ → ℝ) (hg : ∀ w, 0 ≤ g w)
    (hl : ∀ v < n, line n k g v ≤ 1) : Feasible n (sol n k g) := by
  refine ⟨fun p _ => X_nonneg k g hg _ _ _, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : 1 ≤ i ∧ i ≤ n
    · rw [row_fibre n k g i hi.1 hi.2]; exact hl _ (by omega)
    · rw [Finset.sum_eq_zero]; · norm_num
      intro p hp
      simp only [cells, mem_filter, mem_product, mem_Icc] at hp; omega
  · intro j
    by_cases hj : 1 ≤ j ∧ j ≤ n
    · rw [col_fibre n k g j hj.1 hj.2]; exact hl _ (by omega)
    · rw [Finset.sum_eq_zero]; · norm_num
      intro p hp
      simp only [cells, mem_filter, mem_product, mem_Icc] at hp; omega
  · intro d
    by_cases hd : d < n
    · rw [diag_fibre n k g d hd]; exact hl _ hd
    · rw [Finset.sum_eq_zero]; · norm_num
      intro p hp
      simp only [cells, mem_filter, mem_product, mem_Icc] at hp; omega

theorem sol_objective (n k : ℕ) (g : ℕ → ℝ) :
    objective n (sol n k g) = ∑ v ∈ range n, line n k g v := by
  unfold objective
  rw [← Finset.sum_fiberwise_of_maps_to (s := cells n) (t := Icc 1 n) (g := fun p => p.1)
      (fun p hp => by simp only [cells, mem_filter, mem_product, mem_Icc] at hp ⊢; omega)]
  rw [← sum_range_reflect']
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_Icc] at hi
  exact row_fibre n k g i hi.1 hi.2

/-- Turning matching primal and dual values into the value of `LP`. -/
theorem LP_eq (n : ℕ) (V : ℝ) (x : ℕ × ℕ → ℝ) (hx : Feasible n x) (hxV : objective n x = V)
    (hub : ∀ z, Feasible n z → objective n z ≤ V) : LP n = V := by
  have hG : IsGreatest {s | ∃ x, Feasible n x ∧ objective n x = s} V :=
    ⟨⟨x, hx, hxV⟩, fun s ⟨z, hz, hzs⟩ => hzs ▸ hub z hz⟩
  exact hG.csSup_eq

theorem sum_range_sub (k : ℕ) : ∑ v ∈ range k, ((k : ℝ) - v) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : ∑ v ∈ range k, (((k + 1 : ℕ) : ℝ) - v) = ∑ v ∈ range k, (((k : ℝ) - v) + 1) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      push_cast; ring
    rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul, ih] at this
    rw [this]; push_cast; ring

/-- the dual line weights -/
noncomputable def dualY (k D : ℝ) (v : ℕ) : ℝ := max 0 ((k - v) / D)

theorem dualY_cover (k : ℕ) (D : ℝ) (hD : 0 < D) (a b c m : ℕ) (habc : a + b + c = m)
    (hDm : D = 3 * k - m) : 1 ≤ dualY k D a + dualY k D b + dualY k D c := by
  unfold dualY
  have ha : (k - a : ℝ) / D ≤ max 0 ((k - a) / D) := le_max_right _ _
  have hb : (k - b : ℝ) / D ≤ max 0 ((k - b) / D) := le_max_right _ _
  have hc1 : (k - c : ℝ) / D ≤ max 0 ((k - c) / D) := le_max_right _ _
  have hc0 : (0 : ℝ) ≤ max 0 ((k - c) / D) := le_max_left _ _
  have hm : (a : ℝ) + b + c = m := by exact_mod_cast habc
  have key : 1 ≤ (k - a : ℝ) / D + (k - b) / D + max 0 ((k - c) / D) := by
    rcases le_total (c : ℝ) k with h | h
    · have : (k - a : ℝ) / D + (k - b) / D + (k - c) / D = 1 := by
        field_simp; rw [hDm]; linarith
      linarith
    · have : 1 ≤ (k - a : ℝ) / D + (k - b) / D := by
        rw [← add_div, le_div_iff₀ hD]; rw [hDm]; linarith
      linarith
  linarith

theorem dualY_nonneg (k D : ℝ) (v : ℕ) : 0 ≤ dualY k D v := le_max_left _ _

theorem dualY_sum (k n : ℕ) (D : ℝ) (hD : 0 < D) (hk : k ≤ n) :
    ∑ v ∈ range n, dualY k D v = k * (k + 1) / (2 * D) := by
  unfold dualY
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have h2 : ∑ v ∈ Ico k n, max 0 (((k : ℝ) - v) / D) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [mem_Ico] at hv
    have : ((k : ℝ) - v) / D ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hD.le
      have : (k : ℝ) ≤ v := by exact_mod_cast hv.1
      linarith
    exact max_eq_left this
  have h1 : ∑ v ∈ range k, max 0 (((k : ℝ) - v) / D) = ∑ v ∈ range k, ((k : ℝ) - v) / D := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [mem_range] at hv
    apply max_eq_right
    apply div_nonneg _ hD.le
    have : (v : ℝ) < k := by exact_mod_cast hv
    linarith
  rw [h2, add_zero, h1, ← Finset.sum_div, sum_range_sub]
  field_simp

/-- `n = 3t`: weights -/
noncomputable def g0 (t : ℕ) (w : ℕ) : ℝ :=
  if t ≤ w ∧ w < 2 * t then (3 * ((w : ℝ) - t) + 1) / (t * (3 * t + 1))
  else if w = 2 * t then 1 / (3 * t + 1) else 0

theorem g0_nonneg (t w : ℕ) : 0 ≤ g0 t w := by
  unfold g0
  split_ifs with h1 h2
  · apply div_nonneg
    · have : (t : ℝ) ≤ w := by exact_mod_cast h1.1
      linarith
    · positivity
  · positivity
  · exact le_refl 0

theorem g0_sum_low (t : ℕ) : ∑ w ∈ range t, g0 t w = 0 := by
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [mem_range] at hw
  unfold g0; rw [if_neg (by omega), if_neg (by omega)]

theorem g0_sum_mid (t : ℕ) (ht : 1 ≤ t) (s : ℕ) (hs : s ≤ t) :
    ∑ w ∈ range (t + s), g0 t w = s * (3 * s - 1) / (2 * t * (3 * t + 1)) := by
  induction s with
  | zero => simp [g0_sum_low]
  | succ s ih =>
    rw [← add_assoc, Finset.sum_range_succ, ih (by omega)]
    unfold g0
    rw [if_pos (by omega)]
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    push_cast
    field_simp
    ring

theorem g0_sum_top (t : ℕ) (ht : 1 ≤ t) : ∑ w ∈ range (2 * t + 1), g0 t w = 1 / 2 := by
  rw [Finset.sum_range_succ, show 2 * t = t + t by ring, g0_sum_mid t ht t le_rfl]
  unfold g0
  rw [if_neg (by omega), if_pos (by ring)]
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  push_cast
  field_simp
  ring

theorem sum_Icc_eq_sub (f : ℕ → ℝ) (a b : ℕ) (h : a ≤ b + 1) :
    ∑ w ∈ Icc a b, f w = ∑ w ∈ range (b + 1), f w - ∑ w ∈ range a, f w := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ h]


theorem line0_val (t : ℕ) (ht : 1 ≤ t) (v : ℕ) (hv : v < 3 * t) :
    line (3 * t) (2 * t) (g0 t) v =
      if v < 2 * t then 1 else if v = 2 * t then (t : ℝ) / (3 * t + 1) else 0 := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  by_cases hgt : 2 * t < v
  · rw [line_zero_of_gt _ _ _ _ hgt, if_neg (by omega), if_neg (by omega)]
  unfold line
  rw [line_eval (2 * t) (g0 t) (3 * t - 1 - v) v (by omega) (by omega)]
  rcases lt_or_ge v t with h1 | h1
  · -- v < t
    rw [if_pos (by omega)]
    have e1 : min (2 * t) (3 * t - 1 - v) = 2 * t := by omega
    rw [e1, sum_Icc_eq_sub _ _ _ (by omega), g0_sum_top t ht]
    have e2 : ∑ w ∈ range (3 * t - 1 - v - 2 * t), g0 t w = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [mem_range] at hw
      unfold g0; rw [if_neg (by omega), if_neg (by omega)]
    rw [e2]
    have e3 : g0 t v = 0 := by unfold g0; rw [if_neg (by omega), if_neg (by omega)]
    rw [e3]; ring
  rcases lt_or_ge v (2 * t) with h2 | h2
  · -- t ≤ v < 2t
    rw [if_pos h2]
    obtain ⟨s, hs⟩ : ∃ s, v = 2 * t - s ∧ 1 ≤ s ∧ s ≤ t := ⟨2 * t - v, by omega, by omega, by omega⟩
    have e1 : min (2 * t) (3 * t - 1 - v) = 3 * t - 1 - v := by omega
    have e0 : 3 * t - 1 - v - 2 * t = 0 := by omega
    rw [e1, e0, sum_Icc_eq_sub _ _ _ (by omega), Finset.sum_range_zero, sub_zero]
    have e4 : 3 * t - 1 - v + 1 = t + s := by omega
    rw [e4, g0_sum_mid t ht s hs.2.2]
    rw [Nat.sub_zero]
    unfold g0
    rw [if_pos (by omega)]
    have hv' : (v : ℝ) = 2 * t - s := by
      have : v + s = 2 * t := by omega
      have : (v : ℝ) + s = 2 * t := by exact_mod_cast this
      linarith
    rw [hv']
    push_cast
    field_simp
    ring
  · -- v = 2t
    have hv2 : v = 2 * t := by omega
    subst hv2
    rw [if_neg (by omega), if_pos rfl]
    have e1 : min (2 * t) (3 * t - 1 - 2 * t) = t - 1 := by omega
    have e0 : 3 * t - 1 - 2 * t - 2 * t = 0 := by omega
    rw [e1, e0, sum_Icc_eq_sub _ _ _ (by omega), Finset.sum_range_zero, sub_zero]
    have e4 : t - 1 + 1 = t := by omega
    rw [e4, g0_sum_low]
    rw [Nat.sub_zero]
    unfold g0
    rw [if_neg (by omega), if_pos rfl]
    field_simp
    ring


/-! ### `n = 3t + 2` -/

noncomputable def g2 (t : ℕ) (w : ℕ) : ℝ :=
  if t < w ∧ w ≤ 2 * t then (3 * ((w : ℝ) - t) - 1) / ((t + 1) * (3 * t + 2))
  else if w = 2 * t + 1 then (2 * t + 1) / ((t + 1) * (3 * t + 2)) else 0

theorem g2_nonneg (t w : ℕ) : 0 ≤ g2 t w := by
  unfold g2
  split_ifs with h1 h2
  · apply div_nonneg
    · have : (t : ℝ) + 1 ≤ w := by exact_mod_cast h1.1
      linarith
    · positivity
  · positivity
  · exact le_refl 0

theorem g2_sum_low (t p : ℕ) (hp : p ≤ t + 1) : ∑ w ∈ range p, g2 t w = 0 := by
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [mem_range] at hw
  unfold g2; rw [if_neg (by omega), if_neg (by omega)]

theorem g2_sum_mid (t : ℕ) (s : ℕ) (hs : s ≤ t) :
    ∑ w ∈ range (t + 1 + s), g2 t w = s * (3 * s + 1) / (2 * (t + 1) * (3 * t + 2)) := by
  induction s with
  | zero => simp [g2_sum_low t (t + 1) le_rfl]
  | succ s ih =>
    rw [← add_assoc, Finset.sum_range_succ, ih (by omega)]
    unfold g2
    rw [if_pos (by omega)]
    push_cast
    field_simp
    ring

theorem g2_sum_top (t : ℕ) : ∑ w ∈ range (2 * t + 2), g2 t w = 1 / 2 := by
  rw [Finset.sum_range_succ, show 2 * t + 1 = t + 1 + t by ring, g2_sum_mid t t le_rfl]
  unfold g2
  rw [if_neg (by omega), if_pos (by ring)]
  push_cast
  field_simp
  ring

theorem line2_val (t : ℕ) (v : ℕ) (hv : v < 3 * t + 2) :
    line (3 * t + 2) (2 * t + 1) (g2 t) v =
      if v < 2 * t + 1 then 1 else if v = 2 * t + 1 then (2 * t + 1 : ℝ) / (3 * t + 2) else 0 := by
  by_cases hgt : 2 * t + 1 < v
  · rw [line_zero_of_gt _ _ _ _ hgt, if_neg (by omega), if_neg (by omega)]
  unfold line
  rw [line_eval (2 * t + 1) (g2 t) (3 * t + 2 - 1 - v) v (by omega) (by omega)]
  rcases le_or_gt v t with h1 | h1
  · rw [if_pos (by omega)]
    have e1 : min (2 * t + 1) (3 * t + 2 - 1 - v) = 2 * t + 1 := by omega
    rw [e1, sum_Icc_eq_sub _ _ _ (by omega), g2_sum_top t, g2_sum_low t _ (by omega)]
    have e3 : g2 t v = 0 := by unfold g2; rw [if_neg (by omega), if_neg (by omega)]
    rw [e3]; ring
  rcases lt_or_ge v (2 * t + 1) with h2 | h2
  · rw [if_pos h2]
    obtain ⟨s, hs⟩ : ∃ s, v + s = 2 * t + 1 ∧ 1 ≤ s ∧ s ≤ t := ⟨2 * t + 1 - v, by omega, by omega, by omega⟩
    have e1 : min (2 * t + 1) (3 * t + 2 - 1 - v) = 3 * t + 2 - 1 - v := by omega
    have e0 : 3 * t + 2 - 1 - v - (2 * t + 1) = 0 := by omega
    rw [e1, e0, sum_Icc_eq_sub _ _ _ (by omega), Finset.sum_range_zero, sub_zero, Nat.sub_zero]
    have e4 : 3 * t + 2 - 1 - v + 1 = t + 1 + s := by omega
    rw [e4, g2_sum_mid t s hs.2.2]
    unfold g2
    rw [if_pos (by omega)]
    have hv' : (v : ℝ) = 2 * t + 1 - s := by
      have : (v : ℝ) + s = 2 * t + 1 := by exact_mod_cast hs.1
      linarith
    rw [hv']
    push_cast
    field_simp
    ring
  · have hv2 : v = 2 * t + 1 := by omega
    subst hv2
    rw [if_neg (by omega), if_pos rfl]
    have e1 : min (2 * t + 1) (3 * t + 2 - 1 - (2 * t + 1)) = t := by omega
    have e0 : 3 * t + 2 - 1 - (2 * t + 1) - (2 * t + 1) = 0 := by omega
    rw [e1, e0, sum_Icc_eq_sub _ _ _ (by omega), Finset.sum_range_zero, sub_zero, Nat.sub_zero,
      g2_sum_low t _ le_rfl]
    unfold g2
    rw [if_neg (by omega), if_pos rfl]
    push_cast
    field_simp
    ring

/-! ### `n = 3t + 1` -/

noncomputable def g1 (t : ℕ) (w : ℕ) : ℝ :=
  if t ≤ w ∧ w ≤ 2 * t then ((w : ℝ) - t) / (t * (t + 1)) else 0

theorem g1_nonneg (t w : ℕ) : 0 ≤ g1 t w := by
  unfold g1
  split_ifs with h1
  · apply div_nonneg
    · have : (t : ℝ) ≤ w := by exact_mod_cast h1.1
      linarith
    · positivity
  · exact le_refl 0

theorem g1_sum_low (t p : ℕ) (hp : p ≤ t) : ∑ w ∈ range p, g1 t w = 0 := by
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [mem_range] at hw
  unfold g1; rw [if_neg (by omega)]

theorem g1_sum_mid (t : ℕ) (ht : 1 ≤ t) (s : ℕ) (hs : s ≤ t + 1) :
    ∑ w ∈ range (t + s), g1 t w = s * (s - 1) / (2 * t * (t + 1)) := by
  induction s with
  | zero => simp [g1_sum_low t t le_rfl]
  | succ s ih =>
    rw [← add_assoc, Finset.sum_range_succ, ih (by omega)]
    unfold g1
    rw [if_pos (by omega)]
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    push_cast
    field_simp
    ring

theorem line1_val (t : ℕ) (ht : 1 ≤ t) (v : ℕ) (hv : v < 3 * t + 1) :
    line (3 * t + 1) (2 * t) (g1 t) v = if v ≤ 2 * t then 1 else 0 := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  by_cases hgt : 2 * t < v
  · rw [line_zero_of_gt _ _ _ _ hgt, if_neg (by omega)]
  rw [if_pos (by omega)]
  unfold line
  rw [line_eval (2 * t) (g1 t) (3 * t + 1 - 1 - v) v (by omega) (by omega)]
  rcases lt_or_ge v t with h1 | h1
  · have e1 : min (2 * t) (3 * t + 1 - 1 - v) = 2 * t := by omega
    rw [e1, sum_Icc_eq_sub _ _ _ (by omega), g1_sum_low t (3 * t + 1 - 1 - v - 2 * t) (by omega),
      show 2 * t + 1 = t + (t + 1) by ring, g1_sum_mid t ht (t + 1) le_rfl]
    have e3 : g1 t v = 0 := by unfold g1; rw [if_neg (by omega)]
    rw [e3]
    push_cast
    field_simp
    ring
  · obtain ⟨s, hs⟩ : ∃ s, v + s = 2 * t ∧ s ≤ t := ⟨2 * t - v, by omega, by omega⟩
    have e1 : min (2 * t) (3 * t + 1 - 1 - v) = 3 * t + 1 - 1 - v := by omega
    have e0 : 3 * t + 1 - 1 - v - 2 * t = 0 := by omega
    rw [e1, e0, sum_Icc_eq_sub _ _ _ (by omega), Finset.sum_range_zero, sub_zero, Nat.sub_zero]
    have e4 : 3 * t + 1 - 1 - v + 1 = t + (s + 1) := by omega
    rw [e4, g1_sum_mid t ht (s + 1) (by omega)]
    unfold g1
    rw [if_pos (by omega)]
    have hv' : (v : ℝ) = 2 * t - s := by
      have : (v : ℝ) + s = 2 * t := by exact_mod_cast hs.1
      linarith
    rw [hv']
    push_cast
    field_simp
    ring

/-! ### The values of `LP n` -/

theorem objective_sum_lines {n K : ℕ} (hK : K < n) (f : ℕ → ℝ) (r : ℝ)
    (hf : ∀ v < n, f v = if v < K then 1 else if v = K then r else 0) :
    ∑ v ∈ range n, f v = K + r := by
  rw [← Finset.sum_range_add_sum_Ico _ (show K + 1 ≤ n by omega), Finset.sum_range_succ]
  have h1 : ∑ v ∈ range K, f v = K := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun v hv => by
      rw [mem_range] at hv; rw [hf v (by omega), if_pos hv])]
    simp
  have h2 : ∑ v ∈ Ico (K + 1) n, f v = 0 :=
    Finset.sum_eq_zero fun v hv => by
      rw [mem_Ico] at hv; rw [hf v hv.2, if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, hf K hK, if_neg (lt_irrefl K), if_pos rfl]; ring

/-- **The LP conjecture of Blackburn, Paterson and Stinson, case `n = 3t`.** -/
theorem LP_three_mul (t : ℕ) (ht : 1 ≤ t) :
    LP (3 * t) = 2 * t + (t : ℝ) / (3 * t + 1) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hD : (0 : ℝ) < 3 * t + 1 := by positivity
  refine LP_eq (3 * t) _ (sol (3 * t) (2 * t) (g0 t)) ?_ ?_ ?_
  · refine sol_feasible _ _ _ (g0_nonneg t) fun v hv => ?_
    rw [line0_val t ht v hv]
    split_ifs
    · exact le_rfl
    · rw [div_le_one hD]; linarith
    · norm_num
  · rw [sol_objective]
    have := objective_sum_lines (n := 3 * t) (K := 2 * t) (by omega) _ ((t : ℝ) / (3 * t + 1))
      (fun v hv => line0_val t ht v hv)
    rw [this]; push_cast; ring
  · intro z hz
    have h := objective_le (3 * t) (dualY (2 * t : ℕ) (3 * t + 1)) (dualY_nonneg _ _)
      (fun p hp => by
        simp only [cells, mem_filter, mem_product, mem_Icc] at hp
        exact dualY_cover (2 * t) (3 * t + 1) hD _ _ _ (3 * t - 1) (by omega)
          (by push_cast [show 1 ≤ 3 * t by omega]; ring)) z hz
    rw [dualY_sum (2 * t) (3 * t) _ hD (by omega)] at h
    have e : 3 * (((2 * t : ℕ) : ℝ) * ((2 * t : ℕ) + 1) / (2 * (3 * t + 1))) =
        2 * t + (t : ℝ) / (3 * t + 1) := by
      push_cast; field_simp; ring
    linarith

/-- **The LP conjecture of Blackburn, Paterson and Stinson, case `n = 3t + 2`.** -/
theorem LP_three_mul_add_two (t : ℕ) :
    LP (3 * t + 2) = 2 * t + 1 + (2 * t + 1 : ℝ) / (3 * t + 2) := by
  have hD : (0 : ℝ) < 3 * t + 2 := by positivity
  refine LP_eq (3 * t + 2) _ (sol (3 * t + 2) (2 * t + 1) (g2 t)) ?_ ?_ ?_
  · refine sol_feasible _ _ _ (g2_nonneg t) fun v hv => ?_
    rw [line2_val t v hv]
    split_ifs
    · exact le_rfl
    · rw [div_le_one hD]; linarith
    · norm_num
  · rw [sol_objective]
    have := objective_sum_lines (n := 3 * t + 2) (K := 2 * t + 1) (by omega) _
      ((2 * t + 1 : ℝ) / (3 * t + 2)) (fun v hv => line2_val t v hv)
    rw [this]; push_cast; ring
  · intro z hz
    have h := objective_le (3 * t + 2) (dualY (2 * t + 1 : ℕ) (3 * t + 2)) (dualY_nonneg _ _)
      (fun p hp => by
        simp only [cells, mem_filter, mem_product, mem_Icc] at hp
        exact dualY_cover (2 * t + 1) (3 * t + 2) hD _ _ _ (3 * t + 1) (by omega)
          (by push_cast; ring)) z hz
    rw [dualY_sum (2 * t + 1) (3 * t + 2) _ hD (by omega)] at h
    have e : 3 * (((2 * t + 1 : ℕ) : ℝ) * ((2 * t + 1 : ℕ) + 1) / (2 * (3 * t + 2))) =
        2 * t + 1 + (2 * t + 1 : ℝ) / (3 * t + 2) := by
      push_cast; field_simp; ring
    linarith

/-- The remaining case `n = 3t + 1` (already proved in the paper): `LP (3t+1) = 2t + 1`. -/
theorem LP_three_mul_add_one (t : ℕ) (ht : 1 ≤ t) : LP (3 * t + 1) = 2 * t + 1 := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hD : (0 : ℝ) < 3 * t := by positivity
  refine LP_eq (3 * t + 1) _ (sol (3 * t + 1) (2 * t) (g1 t)) ?_ ?_ ?_
  · refine sol_feasible _ _ _ (g1_nonneg t) fun v hv => ?_
    rw [line1_val t ht v hv]
    split_ifs
    · exact le_rfl
    · norm_num
  · rw [sol_objective]
    have := objective_sum_lines (n := 3 * t + 1) (K := 2 * t) (by omega) (line (3 * t + 1) (2 * t) (g1 t)) 1
      (fun v hv => by
        rw [line1_val t ht v hv]
        by_cases h : v < 2 * t
        · rw [if_pos (by omega), if_pos h]
        · by_cases h' : v = 2 * t
          · rw [if_pos (by omega), if_neg h, if_pos h']
          · rw [if_neg (by omega), if_neg h, if_neg h'])
    rw [this]; push_cast; ring
  · intro z hz
    have h := objective_le (3 * t + 1) (dualY (2 * t : ℕ) (3 * t)) (dualY_nonneg _ _)
      (fun p hp => by
        simp only [cells, mem_filter, mem_product, mem_Icc] at hp
        exact dualY_cover (2 * t) (3 * t) hD _ _ _ (3 * t) (by omega)
          (by push_cast; ring)) z hz
    rw [dualY_sum (2 * t) (3 * t + 1) _ hD (by omega)] at h
    have e : 3 * (((2 * t : ℕ) : ℝ) * ((2 * t : ℕ) + 1) / (2 * (3 * t))) = 2 * t + 1 := by
      push_cast; field_simp
    linarith

end Dots

namespace Dots

/-- The trivial case `n = 1`. -/
theorem LP_one : LP 1 = 1 := by
  have hline : line 1 0 (fun _ => (1 : ℝ) / 3) 0 = 1 := by
    simp [line, X]; norm_num
  refine LP_eq 1 1 (sol 1 0 (fun _ => 1 / 3)) ?_ ?_ ?_
  · refine sol_feasible _ _ _ (fun _ => by norm_num) fun v hv => ?_
    have : v = 0 := by omega
    subst this; rw [hline]
  · rw [sol_objective, Finset.sum_range_one, hline]
  · intro z hz
    have h := objective_le 1 (fun _ => (1 : ℝ) / 3) (fun _ => by norm_num)
      (fun p _ => by norm_num) z hz
    simpa using h

end Dots

/-- The LP Conjecture (Blackburn, Paterson, Stinson, Conjecture 3.1), all three cases. -/
theorem lp_conjecture (t : ℕ) :
    (1 ≤ t → Dots.LP (3 * t) = 2 * t + (t : ℝ) / (3 * t + 1)) ∧
    Dots.LP (3 * t + 1) = 2 * t + 1 ∧
    Dots.LP (3 * t + 2) = 2 * t + 1 + (2 * t + 1 : ℝ) / (3 * t + 2) := by
  refine ⟨Dots.LP_three_mul t, ?_, Dots.LP_three_mul_add_two t⟩
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; simpa using Dots.LP_one
  · exact Dots.LP_three_mul_add_one t h

#print axioms lp_conjecture
