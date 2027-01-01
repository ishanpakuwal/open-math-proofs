import Mathlib

/-!
# One-versus-one jump Schelling game on Δ-regular graphs: no improving cycle for τ ≤ 1/(Δ−1)

Agents of types `T` sit on vertices of a Δ-regular graph `G` (placement `p : V → Option T`,
`none` = empty). An agent of type `t` at `v` with `a` own-type neighbours and at most `m`
neighbours of any single other type has cost `τ` if `a + m = 0`, else `max 0 (τ − a/(a+m))`.
A jump moves an agent to an empty vertex; it is improving if the mover's cost strictly drops.
-/

open Finset

namespace JSGGap

variable {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- number of neighbours of `v` whose occupant is `o` -/
def cnt (p : V → Option T) (v : V) (o : Option T) : ℕ :=
  (univ.filter (fun z => G.Adj v z ∧ p z = o)).card

/-- largest number of neighbours of one type other than `t` -/
def maxOther (p : V → Option T) (v : V) (t : T) : ℕ :=
  (univ.filter (· ≠ t)).sup (fun s => cnt G p v (some s))

noncomputable def cost (τ : ℝ) (p : V → Option T) (v : V) (t : T) : ℝ :=
  if ((cnt G p v (some t) : ℝ) + maxOther G p v t) = 0 then τ
  else max 0 (τ - (cnt G p v (some t) : ℝ) / ((cnt G p v (some t) : ℝ) + maxOther G p v t))

def jump (p : V → Option T) (u w : V) : V → Option T :=
  Function.update (Function.update p w (p u)) u none

/-- the agent at `u` (of type `t`) jumps to the empty vertex `w` and strictly lowers its cost -/
def Improving (τ : ℝ) (p : V → Option T) (u w : V) : Prop :=
  ∃ t, p u = some t ∧ p w = none ∧ u ≠ w ∧
    cost G τ (jump p u w) w t < cost G τ p u t

/-! ## counting -/

lemma sum_cnt (p : V → Option T) (v : V) :
    ∑ o : Option T, cnt G p v o = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_eq_sum_card_fiberwise (f := p) (t := univ) (fun _ _ => mem_univ _)]
  simp [cnt, filter_filter]

lemma three_le (p : V → Option T) (v : V) (t s : T) (hst : s ≠ t) :
    cnt G p v (some t) + cnt G p v (some s) + cnt G p v none ≤ G.degree v := by
  rw [← sum_cnt G p v]
  have hsub : ({some t, some s, none} : Finset (Option T)) ⊆ univ := subset_univ _
  have := sum_le_sum_of_subset (f := fun o => cnt G p v o) hsub
  rw [sum_insert (by simp [Ne.symm hst]), sum_insert (by simp), sum_singleton] at this
  omega

lemma two_le (p : V → Option T) (v : V) (t : T) (o : Option T) (ho : o ≠ some t) :
    cnt G p v (some t) + cnt G p v o ≤ G.degree v := by
  rw [← sum_cnt G p v]
  have hsub : ({some t, o} : Finset (Option T)) ⊆ univ := subset_univ _
  have := sum_le_sum_of_subset (f := fun o => cnt G p v o) hsub
  rw [sum_insert (by simp [Ne.symm ho]), sum_singleton] at this
  omega

lemma cnt_le_maxOther (p : V → Option T) (v : V) (t s : T) (hst : s ≠ t) :
    cnt G p v (some s) ≤ maxOther G p v t :=
  le_sup (f := fun s => cnt G p v (some s)) (by simp [hst])

lemma maxOther_le (p : V → Option T) (v : V) (t : T) :
    maxOther G p v t ≤ G.degree v - cnt G p v (some t) := by
  apply Finset.sup_le
  intro s hs
  have hst : s ≠ t := (mem_filter.1 hs).2
  have := two_le G p v t (some s) (by simpa using hst)
  omega

lemma exists_of_maxOther (p : V → Option T) (v : V) (t : T) (h : 0 < maxOther G p v t) :
    ∃ s, s ≠ t ∧ cnt G p v (some s) = maxOther G p v t := by
  have hne : (univ.filter (· ≠ t)).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    simp [maxOther, hc] at h
  obtain ⟨s, hs, hs'⟩ := exists_mem_eq_sup _ hne (fun s => cnt G p v (some s))
  exact ⟨s, (mem_filter.1 hs).2, hs'.symm⟩

lemma cost_le (τ : ℝ) (hτ : 0 < τ) (p : V → Option T) (v : V) (t : T) :
    cost G τ p v t ≤ τ := by
  unfold cost
  split_ifs with h
  · exact le_rfl
  · apply max_le hτ.le
    have : 0 ≤ (cnt G p v (some t) : ℝ) / ((cnt G p v (some t) : ℝ) + maxOther G p v t) := by
      positivity
    linarith

lemma cost_nonneg (τ : ℝ) (hτ : 0 < τ) (p : V → Option T) (v : V) (t : T) :
    0 ≤ cost G τ p v t := by
  unfold cost
  split_ifs
  · exact hτ.le
  · exact le_max_left _ _

lemma cost_of_own_zero (τ : ℝ) (hτ : 0 < τ) (p : V → Option T) (v : V) (t : T)
    (h : cnt G p v (some t) = 0) : cost G τ p v t = τ := by
  unfold cost
  rw [h]
  split_ifs with h1
  · rfl
  · simp [hτ.le]

lemma cost_of_ratio (τ : ℝ) (p : V → Option T) (v : V) (t : T)
    (h1 : 0 < cnt G p v (some t))
    (h2 : τ ≤ (cnt G p v (some t) : ℝ) / ((cnt G p v (some t) : ℝ) + maxOther G p v t)) :
    cost G τ p v t = 0 := by
  unfold cost
  have : ((cnt G p v (some t) : ℝ) + maxOther G p v t) ≠ 0 := by
    have : (0 : ℝ) < cnt G p v (some t) := by exact_mod_cast h1
    positivity
  rw [if_neg this]
  exact max_eq_left (by linarith)

lemma cost_of_one (τ : ℝ) (p : V → Option T) (v : V) (t : T) (h1 : cnt G p v (some t) = 1) :
    cost G τ p v t = max 0 (τ - 1 / (1 + (maxOther G p v t : ℝ))) := by
  unfold cost
  rw [h1]
  have : ((1 : ℕ) : ℝ) + maxOther G p v t ≠ 0 := by positivity
  rw [if_neg this]
  simp

/-! ## what an improving jump looks like when τ ≤ 1/(Δ−1) -/

structure StepData (p q : V → Option T) (u w : V) (t : T) : Prop where
  own_le : cnt G p u (some t) ≤ 1
  own'_ge : 1 ≤ cnt G q w (some t)
  mono : cnt G p u (some t) = 1 → ∃ s, s ≠ t ∧ cnt G p u (some s) + 1 = G.degree u
  full : cnt G p u (some t) = 1 → cnt G p u none = 0
  target : cnt G p u (some t) = 1 → cnt G q w (some t) = 1 →
    maxOther G q w t + 2 ≤ G.degree w

theorem step_data (Δ : ℕ) (hΔ : 3 ≤ Δ) (hreg : G.IsRegularOfDegree Δ)
    (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1 / ((Δ : ℝ) - 1))
    (p q : V → Option T) (u w : V) (t : T) (hu : p u = some t)
    (himp : cost G τ q w t < cost G τ p u t) : StepData G p q u w t := by
  have hΔr : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hdu : G.degree u = Δ := hreg u
  have hdw : G.degree w = Δ := hreg w
  set a := cnt G p u (some t) with ha
  set m := maxOther G p u t with hm
  have hmle : m ≤ Δ - a := hdu ▸ maxOther_le G p u t
  have ha_le : a ≤ Δ := by
    have := two_le G p u t none (by simp); omega
  -- the target has an own neighbour
  have h1 : 1 ≤ cnt G q w (some t) := by
    by_contra hc
    have h0 : cnt G q w (some t) = 0 := by omega
    have := cost_of_own_zero G τ hτ q w t h0
    have := cost_le G τ hτ p u t
    linarith
  -- the mover has at most one own neighbour
  have h2 : a ≤ 1 := by
    by_contra hc
    have hc : 2 ≤ a := by omega
    have hz : cost G τ p u t = 0 := by
      apply cost_of_ratio G τ p u t (by omega)
      have hmr : (m : ℝ) ≤ Δ - a := by
        have : m + a ≤ Δ := by omega
        have : (m : ℝ) + a ≤ Δ := by exact_mod_cast this
        linarith
      have har : (2 : ℝ) ≤ a := by exact_mod_cast hc
      have hpos : (0 : ℝ) < a + m := by positivity
      calc τ ≤ 1 / ((Δ : ℝ) - 1) := hτ'
        _ ≤ (a : ℝ) / (a + m) := by
          rw [div_le_div_iff₀ (by linarith) hpos]
          nlinarith
    have := cost_nonneg G τ hτ q w t
    linarith
  -- when the mover has exactly one own neighbour, all others are of one type
  have h3 : a = 1 → m + 1 = Δ := by
    intro h
    by_contra hc
    have hm2 : m + 2 ≤ Δ := by omega
    have hz : cost G τ p u t = 0 := by
      apply cost_of_ratio G τ p u t (by omega)
      rw [← ha, ← hm, h]
      have : (m : ℝ) + 2 ≤ Δ := by exact_mod_cast hm2
      calc τ ≤ 1 / ((Δ : ℝ) - 1) := hτ'
        _ ≤ ((1 : ℕ) : ℝ) / ((1 : ℕ) + m) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          push_cast; linarith
    have := cost_nonneg G τ hτ q w t
    linarith
  refine ⟨h2, h1, ?_, ?_, ?_⟩
  · intro h
    have hm' := h3 h
    obtain ⟨s, hs, hs'⟩ := exists_of_maxOther G p u t (by omega)
    exact ⟨s, hs, by omega⟩
  · intro h
    have hm' := h3 h
    obtain ⟨s, hs, hs'⟩ := exists_of_maxOther G p u t (by omega)
    have := three_le G p u t s hs
    omega
  · intro h h'
    have hm' := h3 h
    have c1 := cost_of_one G τ p u t h
    have c2 := cost_of_one G τ q w t h'
    rw [c1, c2] at himp
    have hmr : (1 : ℝ) + m = Δ := by exact_mod_cast (show 1 + m = Δ by omega)
    rw [← hm, hmr] at himp
    have hlt : τ - 1 / (1 + (maxOther G q w t : ℝ)) < τ - 1 / (Δ : ℝ) := by
      by_contra hc
      push_neg at hc
      have := max_le_max (le_refl (0 : ℝ)) hc
      linarith
    have hlt2 : 1 / (Δ : ℝ) < 1 / (1 + (maxOther G q w t : ℝ)) := by linarith
    rw [div_lt_div_iff₀ (by linarith) (by positivity)] at hlt2
    have : maxOther G q w t + 1 < Δ := by exact_mod_cast (by linarith : (maxOther G q w t : ℝ) + 1 < Δ)
    show maxOther G q w t + 2 ≤ G.degree w
    omega

/-! ## the potential: twice the number of same-type edges -/

def same (a b : Option T) : ℕ := if a = b ∧ a ≠ none then 1 else 0

lemma same_symm (a b : Option T) : same a b = same b a := by
  unfold same
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg (by tauto), if_neg (by intro h'; exact h h'.1.symm)]

def S (p : V → Option T) : ℕ := ∑ v, ∑ z, if G.Adj v z then same (p v) (p z) else 0

lemma row (p : V → Option T) (x : V) (t : T) (hx : p x = some t) :
    (∑ z, if G.Adj x z then same (p x) (p z) else 0) = cnt G p x (some t) := by
  unfold cnt
  rw [card_eq_sum_ones, sum_filter]
  refine sum_congr rfl (fun z _ => ?_)
  rw [hx]
  by_cases h : G.Adj x z <;> by_cases h' : p z = some t <;> simp [same, h, h', eq_comm]

lemma S_remove (q : V → Option T) (x : V) :
    S G q = S G (Function.update q x none) +
      2 * ∑ z, if G.Adj x z then same (q x) (q z) else 0 := by
  set q' := Function.update q x none
  have key : ∀ v z, (if G.Adj v z then same (q v) (q z) else 0) =
      (if G.Adj v z then same (q' v) (q' z) else 0) +
      (if v = x then (if G.Adj x z then same (q x) (q z) else 0) else 0) +
      (if z = x then (if G.Adj v x then same (q v) (q x) else 0) else 0) := by
    intro v z
    by_cases hadj : G.Adj v z
    · have hvz : v ≠ z := G.ne_of_adj hadj
      by_cases hv : v = x
      · subst hv
        have hz : z ≠ v := fun h => hvz h.symm
        simp [hadj, q', hz, same]
      · by_cases hz : z = x
        · subst hz
          simp [hadj, q', hv, same]
        · simp [hadj, q', hv, hz]
    · have h2 : v = x → ¬ G.Adj x z := fun h => h ▸ hadj
      have h3 : z = x → ¬ G.Adj v x := fun h => h ▸ hadj
      by_cases hv : v = x <;> by_cases hz : z = x <;> simp_all
  have hS : S G q = ∑ v, ∑ z, ((if G.Adj v z then same (q' v) (q' z) else 0) +
      (if v = x then (if G.Adj x z then same (q x) (q z) else 0) else 0) +
      (if z = x then (if G.Adj v x then same (q v) (q x) else 0) else 0)) := by
    unfold S; exact sum_congr rfl (fun v _ => sum_congr rfl (fun z _ => key v z))
  have t2 : (∑ v, ∑ z, (if v = x then (if G.Adj x z then same (q x) (q z) else 0) else 0)) =
      ∑ z, if G.Adj x z then same (q x) (q z) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl (fun z _ => by rw [sum_ite_eq' univ x, if_pos (mem_univ _)])
  have t3 : (∑ v, ∑ z, (if z = x then (if G.Adj v x then same (q v) (q x) else 0) else 0)) =
      ∑ z, if G.Adj x z then same (q x) (q z) else 0 := by
    have : ∀ v, (∑ z, (if z = x then (if G.Adj v x then same (q v) (q x) else 0) else 0)) =
        if G.Adj x v then same (q x) (q v) else 0 := by
      intro v
      rw [sum_ite_eq' univ x, if_pos (mem_univ _), same_symm]
      by_cases h : G.Adj v x
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    simp_rw [this]
  rw [hS]
  simp only [sum_add_distrib]
  rw [t2, t3]
  unfold S
  ring

lemma S_jump (p : V → Option T) (u w : V) (t : T) (hu : p u = some t) (hw : p w = none)
    (huw : u ≠ w) :
    S G (jump p u w) + 2 * cnt G p u (some t) = S G p + 2 * cnt G (jump p u w) w (some t) := by
  have hqw : jump p u w w = some t := by
    simp [jump, Function.update_of_ne (Ne.symm huw), hu]
  have e1 := S_remove G p u
  rw [row G p u t hu] at e1
  have e2 := S_remove G (jump p u w) w
  rw [row G (jump p u w) w t hqw] at e2
  have : Function.update (jump p u w) w none = Function.update p u none := by
    funext z
    by_cases hz : z = w
    · subst hz; simp [Function.update_of_ne (Ne.symm huw), hw]
    · by_cases hz' : z = u
      · subst hz'; simp [jump, Function.update_of_ne hz]
      · simp [jump, Function.update_of_ne hz, Function.update_of_ne hz']
  rw [this] at e2
  omega

/-! ## no improving cycle -/

lemma cnt_congr (p p' : V → Option T) (v : V) (h : ∀ z, G.Adj v z → p z = p' z) (o : Option T) :
    cnt G p v o = cnt G p' v o := by
  unfold cnt
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (h z h1) ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (h z h1).symm ▸ h2⟩

lemma maxOther_congr (p p' : V → Option T) (v : V) (h : ∀ z, G.Adj v z → p z = p' z) (t : T) :
    maxOther G p v t = maxOther G p' v t := by
  unfold maxOther
  simp_rw [cnt_congr G p p' v h]

lemma occupied_of_full (p : V → Option T) (v : V) (h : cnt G p v none = 0) (z : V)
    (hz : G.Adj v z) : p z ≠ none := by
  intro hc
  have : z ∈ univ.filter (fun z => G.Adj v z ∧ p z = none) := by simp [hz, hc]
  unfold cnt at h
  rw [card_eq_zero] at h
  simp [h] at this

/-- **Main theorem.** On a Δ-regular graph (Δ ≥ 3), for 0 < τ ≤ 1/(Δ−1), improving jumps
never return to the placement they started from. -/
theorem no_improving_cycle (Δ : ℕ) (hΔ : 3 ≤ Δ) (hreg : G.IsRegularOfDegree Δ)
    (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1 / ((Δ : ℝ) - 1))
    (L : ℕ) (hL : 1 ≤ L) (seq : ℕ → V → Option T)
    (hstep : ∀ j < L, ∃ u w, Improving G τ (seq j) u w ∧ seq (j + 1) = jump (seq j) u w) :
    seq L ≠ seq 0 := by
  intro hcyc
  -- each step raises S or keeps it, keeping it only for 1 → 1 jumps
  have stepS : ∀ j < L, S G (seq j) ≤ S G (seq (j + 1)) := by
    intro j hj
    obtain ⟨u, w, ⟨t, hu, hw, huw, himp⟩, hnext⟩ := hstep j hj
    have D := step_data G Δ hΔ hreg τ hτ hτ' _ _ u w t hu himp
    have := S_jump G _ u w t hu hw huw
    rw [hnext]; have := D.own_le; have := D.own'_ge; omega
  have mono : ∀ i j, i ≤ j → j ≤ L → S G (seq i) ≤ S G (seq j) := by
    intro i j hij hjL
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hik ih => exact (ih (by omega)).trans (stepS k (by omega))
  have eq11 : ∀ j < L, ∀ u w t, seq j u = some t → seq j w = none → u ≠ w →
      seq (j + 1) = jump (seq j) u w →
      cost G τ (jump (seq j) u w) w t < cost G τ (seq j) u t →
      cnt G (seq j) u (some t) = 1 ∧ cnt G (jump (seq j) u w) w (some t) = 1 := by
    intro j hj u w t hu hw huw hnext himp
    have D := step_data G Δ hΔ hreg τ hτ hτ' _ _ u w t hu himp
    have hS := S_jump G _ u w t hu hw huw
    have h1 := mono 0 j (by omega) (by omega)
    have h2 := mono (j + 1) L (by omega) le_rfl
    rw [hcyc, hnext] at h2
    have := D.own_le; have := D.own'_ge
    omega
  -- the first jump
  obtain ⟨u0, w0, ⟨t0, hu0, hw0, huw0, himp0⟩, hnext0⟩ := hstep 0 (by omega)
  have D0 := step_data G Δ hΔ hreg τ hτ hτ' _ _ u0 w0 t0 hu0 himp0
  obtain ⟨e0a, _⟩ := eq11 0 (by omega) u0 w0 t0 hu0 hw0 huw0 hnext0 himp0
  obtain ⟨s, hs, hscnt⟩ := D0.mono e0a
  have hfull0 := D0.full e0a
  have hdu0 : G.degree u0 = Δ := hreg u0
  -- neighbours of u0 are occupied and unchanged by the first jump
  have hN1 : ∀ z, G.Adj u0 z → seq 1 z = seq 0 z := by
    intro z hz
    have hz1 : z ≠ u0 := (G.ne_of_adj hz).symm
    have hz2 : z ≠ w0 := by
      intro h; subst h; exact occupied_of_full G _ u0 hfull0 z hz hw0
    rw [hnext0]; simp [jump, Function.update_of_ne hz1, Function.update_of_ne hz2]
  -- invariant: u0 stays empty and its neighbourhood stays as after the first jump
  have inv : ∀ j, 1 ≤ j → j ≤ L → seq j u0 = none ∧ ∀ z, G.Adj u0 z → seq j z = seq 1 z := by
    intro j h1 hjL
    induction j, h1 using Nat.le_induction with
    | base =>
      refine ⟨?_, fun _ _ => rfl⟩
      rw [hnext0]; simp [jump]
    | succ j hj ih =>
      obtain ⟨hu0j, hNj⟩ := ih (by omega)
      obtain ⟨u, w, ⟨t, hu, hw, huw, himp⟩, hnext⟩ := hstep j (by omega)
      have D := step_data G Δ hΔ hreg τ hτ hτ' _ _ u w t hu himp
      obtain ⟨ea, eb⟩ := eq11 j (by omega) u w t hu hw huw hnext himp
      have hfull := D.full ea
      have hnu : ¬ G.Adj u0 u := by
        intro h; exact occupied_of_full G _ u hfull u0 h.symm hu0j
      have huu : u ≠ u0 := by intro h; rw [h, hu0j] at hu; cases hu
      have hnw : ¬ G.Adj u0 w := by
        intro h
        rw [hNj w h, hN1 w h] at hw
        exact occupied_of_full G _ u0 hfull0 w h hw
      have hwu : w ≠ u0 := by
        intro h
        subst h
        -- the neighbourhood of u0 after the jump is that of seq 0
        have hagree : ∀ z, G.Adj w z → jump (seq j) u w z = seq 0 z := by
          intro z hz
          have hz1 : z ≠ w := (G.ne_of_adj hz).symm
          have hz2 : z ≠ u := by intro h'; subst h'; exact hnu hz
          simp [jump, Function.update_of_ne hz1, Function.update_of_ne hz2, hNj z hz, hN1 z hz]
        have c1 := cnt_congr G _ _ w hagree (some t)
        have c2 := maxOther_congr G _ _ w hagree t
        have ht := D.target ea eb
        have hdw : G.degree w = Δ := hreg w
        by_cases hts : s = t
        · subst hts; rw [c1] at eb; omega
        · have := cnt_le_maxOther G (seq 0) w t s hts
          rw [← c2] at this
          omega
      rw [hnext]
      refine ⟨?_, fun z hz => ?_⟩
      · simp [jump, Function.update_of_ne (Ne.symm huu), Function.update_of_ne (Ne.symm hwu), hu0j]
      · have hz1 : z ≠ u := by intro h; subst h; exact hnu hz
        have hz2 : z ≠ w := by intro h; subst h; exact hnw hz
        simp [jump, Function.update_of_ne hz1, Function.update_of_ne hz2, hNj z hz]
  have := (inv L hL le_rfl).1
  rw [hcyc, hu0] at this
  cases this

/-- Consequently improving-response dynamics always stop (finite improvement property). -/
theorem fip (Δ : ℕ) (hΔ : 3 ≤ Δ) (hreg : G.IsRegularOfDegree Δ)
    (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1 / ((Δ : ℝ) - 1)) :
    ¬ ∃ seq : ℕ → V → Option T,
      ∀ j, ∃ u w, Improving G τ (seq j) u w ∧ seq (j + 1) = jump (seq j) u w := by
  rintro ⟨seq, hseq⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  rcases lt_or_gt_of_ne hij with h | h
  · exact no_improving_cycle G Δ hΔ hreg τ hτ hτ' (j - i) (by omega) (fun k => seq (i + k))
      (fun k _ => by simpa [Nat.add_assoc] using hseq (i + k))
      (by simp [Nat.add_sub_cancel' h.le, heq])
  · exact no_improving_cycle G Δ hΔ hreg τ hτ hτ' (i - j) (by omega) (fun k => seq (j + k))
      (fun k _ => by simpa [Nat.add_assoc] using hseq (j + k))
      (by simp [Nat.add_sub_cancel' h.le, heq])


/-! ## The swap game -/

def swap (p : V → Option T) (x y : V) : V → Option T :=
  Function.update (Function.update p x (p y)) y (p x)

/-- agents at `x` (type `t`) and `y` (type `r ≠ t`) swap, and both strictly lower their cost -/
def ImprovingSwap (τ : ℝ) (p : V → Option T) (x y : V) : Prop :=
  ∃ t r, p x = some t ∧ p y = some r ∧ t ≠ r ∧
    cost G τ (swap p x y) y t < cost G τ p x t ∧
    cost G τ (swap p x y) x r < cost G τ p y r

lemma cnt_eq_sum (p : V → Option T) (v : V) (o : Option T) :
    cnt G p v o = ∑ w, if G.Adj v w ∧ p w = o then 1 else 0 := by
  unfold cnt; rw [card_filter]

lemma cnt_update (p : V → Option T) (v z : V) (o o' : Option T) :
    cnt G (Function.update p z o) v o' + (if G.Adj v z ∧ p z = o' then 1 else 0) =
      cnt G p v o' + (if G.Adj v z ∧ o = o' then 1 else 0) := by
  rw [cnt_eq_sum, cnt_eq_sum, ← add_sum_erase _ _ (mem_univ z), ← add_sum_erase _ _ (mem_univ z)]
  have : ∑ w ∈ univ.erase z, (if G.Adj v w ∧ Function.update p z o w = o' then 1 else 0) =
      ∑ w ∈ univ.erase z, (if G.Adj v w ∧ p w = o' then 1 else 0) := by
    refine sum_congr rfl (fun w hw => ?_)
    rw [Function.update_of_ne (ne_of_mem_erase hw)]
  rw [this]
  simp only [Function.update_self]
  ring

lemma cnt_update_of_ne (p : V → Option T) (v z : V) (o o' : Option T)
    (h1 : p z ≠ o') (h2 : o ≠ o') :
    cnt G (Function.update p z o) v o' = cnt G p v o' := by
  have := cnt_update G p v z o o'
  rw [if_neg (by tauto), if_neg (by tauto)] at this
  omega

lemma S_swap (p : V → Option T) (x y : V) (t r : T) (hx : p x = some t) (hy : p y = some r)
    (htr : t ≠ r) :
    S G (swap p x y) + 2 * cnt G p x (some t) + 2 * cnt G p y (some r) =
      S G p + 2 * cnt G (swap p x y) y (some t) + 2 * cnt G (swap p x y) x (some r) := by
  have hxy : x ≠ y := by intro h; subst h; rw [hx] at hy; exact htr (Option.some.inj hy)
  set q := swap p x y
  have hqy : q y = some t := by simp [q, swap, hx]
  have hqx : q x = some r := by simp [q, swap, Function.update_of_ne hxy, hy]
  -- decompose p
  have e1 := S_remove G p x
  rw [row G p x t hx] at e1
  set p1 := Function.update p x none
  have hp1y : p1 y = some r := by simp [p1, Function.update_of_ne (Ne.symm hxy), hy]
  have e2 := S_remove G p1 y
  rw [row G p1 y r hp1y] at e2
  have c1 : cnt G p1 y (some r) = cnt G p y (some r) :=
    cnt_update_of_ne G p y x none (some r) (by rw [hx]; simpa using htr) (by simp)
  -- decompose q
  have f1 := S_remove G q y
  rw [row G q y t hqy] at f1
  set q1 := Function.update q y none
  have hq1x : q1 x = some r := by simp [q1, Function.update_of_ne hxy, hqx]
  have f2 := S_remove G q1 x
  rw [row G q1 x r hq1x] at f2
  have c2 : cnt G q1 x (some r) = cnt G q x (some r) :=
    cnt_update_of_ne G q x y none (some r) (by rw [hqy]; simpa using htr) (by simp)
  have hsame : Function.update q1 x none = Function.update p1 y none := by
    funext z
    by_cases hz : z = x
    · subst hz; simp [q1, p1, Function.update_of_ne hxy]
    · by_cases hz' : z = y
      · subst hz'; simp [q1, p1, Function.update_of_ne hz]
      · simp [q1, p1, q, swap, Function.update_of_ne hz, Function.update_of_ne hz']
  rw [hsame, c2] at f2
  rw [c1] at e2
  omega

lemma three_le' (p : V → Option T) (v : V) (o1 o2 o3 : Option T)
    (h12 : o1 ≠ o2) (h13 : o1 ≠ o3) (h23 : o2 ≠ o3) :
    cnt G p v o1 + cnt G p v o2 + cnt G p v o3 ≤ G.degree v := by
  rw [← sum_cnt G p v]
  have hsub : ({o1, o2, o3} : Finset (Option T)) ⊆ univ := subset_univ _
  have := sum_le_sum_of_subset (f := fun o => cnt G p v o) hsub
  rw [sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton] at this
  omega

lemma swap_comm (p : V → Option T) (x y : V) (hxy : x ≠ y) : swap p x y = swap p y x := by
  funext z
  by_cases hx : z = x
  · subst hx; simp [swap, Function.update_of_ne hxy]
  · by_cases hy : z = y
    · subst hy; simp [swap, Function.update_of_ne hx]
    · simp [swap, Function.update_of_ne hx, Function.update_of_ne hy]

/-- what an improving move of one agent looks like when τ ≤ 2/Δ -/
structure SwapData (p q : V → Option T) (u w : V) (t : T) : Prop where
  own_le : cnt G p u (some t) ≤ 1
  own'_ge : 1 ≤ cnt G q w (some t)
  one_one : cnt G p u (some t) = 1 → cnt G q w (some t) = 1 →
    maxOther G q w t < maxOther G p u t

theorem swap_data (Δ : ℕ) (hreg : G.IsRegularOfDegree Δ)
    (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 2 / (Δ : ℝ))
    (p q : V → Option T) (u w : V) (t : T)
    (himp : cost G τ q w t < cost G τ p u t) : SwapData G p q u w t := by
  have hdu : G.degree u = Δ := hreg u
  set a := cnt G p u (some t) with ha
  set m := maxOther G p u t with hm
  have hmle : m ≤ Δ - a := hdu ▸ maxOther_le G p u t
  have ha_le : a ≤ Δ := by
    have := two_le G p u t none (by simp); omega
  have h1 : 1 ≤ cnt G q w (some t) := by
    by_contra hc
    have h0 : cnt G q w (some t) = 0 := by omega
    have := cost_of_own_zero G τ hτ q w t h0
    have := cost_le G τ hτ p u t
    linarith
  have h2 : a ≤ 1 := by
    by_contra hc
    have hc : 2 ≤ a := by omega
    have hz : cost G τ p u t = 0 := by
      apply cost_of_ratio G τ p u t (by omega)
      have hmr : (m : ℝ) + a ≤ Δ := by exact_mod_cast (show m + a ≤ Δ by omega)
      have har : (2 : ℝ) ≤ a := by exact_mod_cast hc
      have hpos : (0 : ℝ) < a + m := by positivity
      have hΔpos : (0 : ℝ) < Δ := by linarith
      calc τ ≤ 2 / (Δ : ℝ) := hτ'
        _ ≤ (a : ℝ) / (a + m) := by
          rw [div_le_div_iff₀ hΔpos hpos]
          nlinarith
    have := cost_nonneg G τ hτ q w t
    linarith
  refine ⟨h2, h1, ?_⟩
  intro h h'
  have c1 := cost_of_one G τ p u t h
  have c2 := cost_of_one G τ q w t h'
  rw [c1, c2] at himp
  have hlt : τ - 1 / (1 + (maxOther G q w t : ℝ)) < τ - 1 / (1 + (m : ℝ)) := by
    by_contra hc
    push_neg at hc
    have := max_le_max (le_refl (0 : ℝ)) hc
    linarith
  have hlt2 : 1 / (1 + (m : ℝ)) < 1 / (1 + (maxOther G q w t : ℝ)) := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt2
  exact_mod_cast (by linarith : (maxOther G q w t : ℝ) < m)

/-- after a swap, the agent that arrived at `x` sees at least as large a single other group
as the agent that left `x` did, when both have exactly one own-type neighbour -/
lemma side (p : V → Option T) (x y : V) (t r : T) (hx : p x = some t) (hy : p y = some r)
    (htr : t ≠ r) (ha : cnt G p x (some t) = 1) (hb' : cnt G (swap p x y) x (some r) = 1) :
    maxOther G p x t ≤ maxOther G (swap p x y) x r := by
  have hxy : x ≠ y := by intro h; subst h; rw [hx] at hy; exact htr (Option.some.inj hy)
  set q := swap p x y
  have hq : ∀ o, cnt G q x o = cnt G (Function.update p y (some t)) x o := by
    intro o
    apply cnt_congr
    intro z hz
    have : z ≠ x := (G.ne_of_adj hz).symm
    by_cases hzy : z = y
    · subst hzy; simp [q, swap, hx]
    · simp [q, swap, Function.update_of_ne this, Function.update_of_ne hzy]
  have htr' : (some t : Option T) ≠ some r := by simpa using htr
  apply Finset.sup_le
  intro s hs
  have hst : s ≠ t := (mem_filter.1 hs).2
  by_cases hsr : s = r
  · subst hsr
    -- cnt p x r = cnt q x t (both are 1, plus one if x ~ y)
    have u1 := cnt_update G p x y (some t) (some s)
    have u2 := cnt_update G p x y (some t) (some t)
    rw [← hq] at u1 u2
    rw [hy] at u1 u2
    have : cnt G q x (some t) ≤ maxOther G q x s := cnt_le_maxOther G q x s t htr
    by_cases hadj : G.Adj x y
    · simp only [hadj, true_and, if_true, htr', if_false, Option.some.injEq, htr,
        Ne.symm htr] at u1 u2
      omega
    · simp only [hadj, false_and, if_false] at u1 u2
      omega
  · have u := cnt_update G p x y (some t) (some s)
    rw [← hq, hy] at u
    have e1 : ¬ (G.Adj x y ∧ some r = some s) := by simp [Ne.symm hsr]
    have e2 : ¬ (G.Adj x y ∧ some t = some s) := by simp [Ne.symm hst]
    rw [if_neg e1, if_neg e2] at u
    have := cnt_le_maxOther G q x r s hsr
    omega

/-- **Swap game.** On a Δ-regular graph, for 0 < τ ≤ 2/Δ, every improving swap strictly raises
the number of same-type edges. -/
theorem swap_S_lt (Δ : ℕ) (hreg : G.IsRegularOfDegree Δ)
    (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 2 / (Δ : ℝ))
    (p : V → Option T) (x y : V) (h : ImprovingSwap G τ p x y) :
    S G p < S G (swap p x y) := by
  obtain ⟨t, r, hx, hy, htr, h1, h2⟩ := h
  have hxy : x ≠ y := by intro h; subst h; rw [hx] at hy; exact htr (Option.some.inj hy)
  have A := swap_data G Δ hreg τ hτ hτ' p (swap p x y) x y t h1
  have B := swap_data G Δ hreg τ hτ hτ' p (swap p x y) y x r h2
  have E := S_swap G p x y t r hx hy htr
  have := A.own_le; have := A.own'_ge; have := B.own_le; have := B.own'_ge
  by_contra hle
  have ha : cnt G p x (some t) = 1 := by omega
  have ha' : cnt G (swap p x y) y (some t) = 1 := by omega
  have hb : cnt G p y (some r) = 1 := by omega
  have hb' : cnt G (swap p x y) x (some r) = 1 := by omega
  have s1 := side G p x y t r hx hy htr ha hb'
  have hb'' : cnt G (swap p y x) y (some t) = 1 := by rwa [← swap_comm p x y hxy]
  have s2 := side G p y x r t hy hx (Ne.symm htr) hb hb''
  rw [← swap_comm p x y hxy] at s2
  have l1 := A.one_one ha ha'
  have l2 := B.one_one hb hb'
  omega

theorem swap_no_improving_cycle (Δ : ℕ) (hreg : G.IsRegularOfDegree Δ)
    (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 2 / (Δ : ℝ))
    (L : ℕ) (hL : 1 ≤ L) (seq : ℕ → V → Option T)
    (hstep : ∀ j < L, ∃ x y, ImprovingSwap G τ (seq j) x y ∧ seq (j + 1) = swap (seq j) x y) :
    seq L ≠ seq 0 := by
  have key : ∀ j, 1 ≤ j → j ≤ L → S G (seq 0) < S G (seq j) := by
    intro j hj hjL
    induction j, hj using Nat.le_induction with
    | base =>
      obtain ⟨x, y, h, hn⟩ := hstep 0 (by omega)
      rw [hn]; exact swap_S_lt G Δ hreg τ hτ hτ' _ x y h
    | succ k hk ih =>
      obtain ⟨x, y, h, hn⟩ := hstep k (by omega)
      rw [hn]; exact (ih (by omega)).trans (swap_S_lt G Δ hreg τ hτ hτ' _ x y h)
  intro hc
  have := key L hL le_rfl
  rw [hc] at this
  exact lt_irrefl _ this

theorem swap_fip (Δ : ℕ) (hreg : G.IsRegularOfDegree Δ)
    (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 2 / (Δ : ℝ)) :
    ¬ ∃ seq : ℕ → V → Option T,
      ∀ j, ∃ x y, ImprovingSwap G τ (seq j) x y ∧ seq (j + 1) = swap (seq j) x y := by
  rintro ⟨seq, hseq⟩
  have : StrictMono (fun j => S G (seq j)) := by
    apply strictMono_nat_of_lt_succ
    intro j
    obtain ⟨x, y, h, hn⟩ := hseq j
    show S G (seq j) < S G (seq (j + 1)); rw [hn]; exact swap_S_lt G Δ hreg τ hτ hτ' _ x y h
  -- S is bounded by the number of ordered vertex pairs
  have hb : ∀ j, S G (seq j) ≤ Fintype.card V * Fintype.card V := by
    intro j
    unfold S
    calc (∑ v, ∑ z, if G.Adj v z then same (seq j v) (seq j z) else 0)
        ≤ ∑ _v : V, ∑ _z : V, 1 := by
          apply sum_le_sum; intro v _; apply sum_le_sum; intro z _
          split_ifs <;> simp [same] <;> split_ifs <;> simp
      _ = Fintype.card V * Fintype.card V := by simp
  have h1 : Fintype.card V * Fintype.card V + 1 ≤ S G (seq (Fintype.card V * Fintype.card V + 1)) :=
    this.id_le _
  have h2 := hb (Fintype.card V * Fintype.card V + 1)
  omega

end JSGGap

#print axioms JSGGap.no_improving_cycle
#print axioms JSGGap.fip
#print axioms JSGGap.swap_no_improving_cycle
#print axioms JSGGap.swap_fip
