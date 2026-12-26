import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open Finset SimpleGraph
open scoped Classical

namespace AlgConn

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- `w` has a vertex at distance at least three. -/
def Far (w : V) : Prop := ∃ y, y ≠ w ∧ ¬ G.Adj w y ∧ ∀ c, ¬ (G.Adj w c ∧ G.Adj c y)

noncomputable def lap (x : V → ℝ) (w : V) : ℝ := ∑ z, if G.Adj w z then x w - x z else 0

/-- Contribution of `w` to the sum of the eigenvalue equations over the neighbours of `u`. -/
noncomputable def F (x : V → ℝ) (u w : V) : ℝ :=
  if G.Adj u w then 0 else ∑ c, if G.Adj u c ∧ G.Adj w c then x c - x w else 0

noncomputable def deg (u : V) : ℝ := ∑ c, if G.Adj u c then (1 : ℝ) else 0

variable {G}

lemma sum_alpha {x : V → ℝ} {l : ℝ} (h : ∀ w, l * x w = lap G x w) (u : V) :
    ∑ c, (if G.Adj u c then x c else 0) = deg G u * x u - l * x u := by
  rw [h u, lap, deg, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

lemma sum_F {x : V → ℝ} {l : ℝ} (h : ∀ w, l * x w = lap G x w) (u : V) :
    ∑ w, F G x u w = l * (deg G u * x u - l * x u) := by
  have e1 : ∑ w, ∑ c, (if G.Adj u w ∧ G.Adj u c ∧ G.Adj w c then x c - x w else 0) = 0 := by
    have : ∑ w, ∑ c, (if G.Adj u w ∧ G.Adj u c ∧ G.Adj w c then x c - x w else 0)
        = - ∑ w, ∑ c, (if G.Adj u w ∧ G.Adj u c ∧ G.Adj w c then x c - x w else 0) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun b _ => ?_
      by_cases h1 : G.Adj u a <;> by_cases h2 : G.Adj u b <;> by_cases h3 : G.Adj a b <;>
        simp [h1, h2, h3, G.adj_comm b a]
    linarith
  have e2 : ∑ w, F G x u w = ∑ w, ∑ c, (if G.Adj u c ∧ G.Adj w c then x c - x w else 0) := by
    refine (add_zero _).symm.trans ((congrArg (_ + ·) e1.symm).trans ?_)
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    unfold F
    by_cases h1 : G.Adj u w <;> simp [h1]
  rw [e2, sum_comm, ← sum_alpha h u, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  by_cases h1 : G.Adj u c
  · simp only [h1, true_and, ite_true]
    rw [h c, lap]
    exact sum_congr rfl fun w _ => by simp [G.adj_comm w c]
  · simp [h1]

lemma sum_alpha' {x : V → ℝ} {l : ℝ} (h : ∀ w, l * x w = lap G x w) (u : V) :
    ∑ c, (if G.Adj u c then x u - x c else 0) = l * x u := by rw [h u, lap]

lemma alpha_le {x : V → ℝ} {l : ℝ} (h : ∀ w, l * x w = lap G x w) {u : V}
    (ha : ∀ c, G.Adj u c → x c ≤ x u) {c : V} (hc : G.Adj u c) : x u - x c ≤ l * x u := by
  rw [← sum_alpha' h u]
  have := single_le_sum (f := fun c => if G.Adj u c then x u - x c else 0) (s := univ)
    (fun i _ => by split_ifs with hi; · linarith [ha i hi]
                   · exact le_rfl) (mem_univ c)
  simpa [hc] using this

lemma F_ge {x : V → ℝ} {l : ℝ} (h : ∀ w, l * x w = lap G x w) {u : V}
    (ha : ∀ c, G.Adj u c → x c ≤ x u) {w : V} (hw : ¬ G.Adj u w) (hx : x w ≤ x u)
    {c₀ : V} (h1 : G.Adj u c₀) (h2 : G.Adj w c₀) : x u - x w - l * x u ≤ F G x u w := by
  rw [← sum_alpha' h u, F, if_neg hw]
  have h3 : x u - x w ≤ ∑ c, (if G.Adj u c ∧ G.Adj w c then x u - x w else 0) := by
    have := single_le_sum (f := fun c => if G.Adj u c ∧ G.Adj w c then x u - x w else 0) (s := univ)
      (fun i _ => by split_ifs
                     · linarith
                     · exact le_rfl) (mem_univ c₀)
    simpa [h1, h2] using this
  have h4 : ∑ c, (if G.Adj u c ∧ G.Adj w c then x u - x w else 0)
      - ∑ c, (if G.Adj u c then x u - x c else 0)
      ≤ ∑ c, (if G.Adj u c ∧ G.Adj w c then x c - x w else 0) := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun c _ => ?_
    by_cases p : G.Adj u c <;> by_cases q : G.Adj w c <;> simp [p, q]
    exact ha c p
  linarith

lemma F_zero {x : V → ℝ} {u w : V} (hw : ¬ ∃ c, G.Adj u c ∧ G.Adj w c) : F G x u w = 0 := by
  unfold F
  split_ifs
  · rfl
  · exact sum_eq_zero fun c _ => if_neg fun hc => hw ⟨c, hc⟩

lemma F_nonneg {x : V → ℝ} {u w : V} (hw : ∀ c, G.Adj u c → x w ≤ x c) : 0 ≤ F G x u w := by
  unfold F
  split_ifs
  · exact le_rfl
  · exact sum_nonneg fun c _ => by
      split_ifs with hc
      · linarith [hw c hc.1]
      · exact le_rfl

lemma lap_neg (x : V → ℝ) (w : V) : lap G (fun z => - x z) w = - lap G x w := by
  unfold lap
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun c _ => by split_ifs <;> ring

set_option maxHeartbeats 1000000 in
/-- The main estimate, for a normalised extremal pair `u`, `v` with `x u ≥ - x v`. -/
theorem main_aux {x : V → ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (h : ∀ w, l * x w = lap G x w) (hs : ∑ w, x w = 0) {u v : V} (huv : u ≠ v)
    (hna : ¬ G.Adj u v) (hM : x u - x v = 1)
    (hmax : ∀ a b, a ≠ b → ¬ G.Adj a b → x a - x b ≤ 1) (hD : 0 ≤ x u + x v) :
    ((univ.filter fun w => ¬ Far G w).card - l) * (1 - l)
      ≤ ((univ.filter fun w => Far G w).card : ℝ) / 2 * l := by
  have hle : ∀ w, ¬ G.Adj v w → x w ≤ x u := by
    intro w hw
    by_cases e : w = v
    · subst e; linarith
    · linarith [hmax w v e fun q => hw q.symm]
  have hge : ∀ w, ¬ G.Adj u w → x v ≤ x w := by
    intro w hw
    by_cases e : u = w
    · subst e; linarith
    · linarith [hmax u w e hw]
  -- no common neighbours
  have hcom : ∀ c, ¬ (G.Adj u c ∧ G.Adj v c) := by
    rintro c ⟨h1, h2⟩
    have e : l = ∑ z, ((if G.Adj u z then x u - x z else 0) + if G.Adj v z then x z - x v else 0) := by
      have a := sum_alpha' h u
      have b := sum_alpha' h v
      have b' : ∑ z, (if G.Adj v z then x z - x v else 0) = - (l * x v) := by
        rw [← b, ← sum_neg_distrib]
        exact sum_congr rfl fun c _ => by split_ifs <;> ring
      rw [sum_add_distrib, a, b']; linear_combination (-l) * hM
    have := single_le_sum (f := fun z => (if G.Adj u z then x u - x z else 0) +
        if G.Adj v z then x z - x v else 0) (s := univ) (fun z _ => by
          by_cases p : G.Adj u z <;> by_cases q : G.Adj v z <;> simp only [p, q, ite_true, ite_false]
          · linarith
          · linarith [hle z q]
          · linarith [hge z p]
          · simp) (mem_univ c)
    simp only [h1, h2, ite_true] at this
    rw [← e] at this
    linarith
  have haS : ∀ c, G.Adj u c → x c ≤ x u := fun c hc => hle c fun q => hcom c ⟨hc, q⟩
  have hbT : ∀ c, G.Adj v c → x v ≤ x c := fun c hc => hge c fun q => hcom c ⟨q, hc⟩
  set y : V → ℝ := fun z => - x z with hy
  have h' : ∀ w, l * y w = lap G y w := fun w => by rw [hy, lap_neg, ← h w]; ring
  have hbT' : ∀ c, G.Adj v c → y c ≤ y v := fun c hc => neg_le_neg (hbT c hc)
  obtain ⟨X, hX⟩ : ∃ X, X = x u := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = - x v := ⟨_, rfl⟩
  have hXY : X + Y = 1 := by rw [hX, hY]; linarith
  have hX0 : 0 ≤ X := by linarith
  have hY0 : 0 ≤ Y := by
    have : 0 ≤ l * y v := by
      rw [← sum_alpha' h' v]
      exact sum_nonneg fun c _ => by
        split_ifs with q
        · linarith [hbT' c q]
        · exact le_rfl
    rw [hY]; exact nonneg_of_mul_nonneg_right this hl0
  have hX1 : X ≤ 1 := by linarith
  have hY1 : Y ≤ 1 / 2 := by linarith
  have aS : ∀ c, G.Adj u c → X - x c ≤ l * X := fun c hc => by
    rw [hX]; exact alpha_le h haS hc
  have aT : ∀ c, G.Adj v c → x c + Y ≤ l * Y := fun c hc => by
    have := alpha_le h' hbT' hc
    simp only [hy] at this; rw [hY]; linarith
  -- the weight
  obtain ⟨s, hsdef⟩ : ∃ s, s * (2 - l) = l * (X - Y) :=
    ⟨l * (X - Y) / (2 - l), div_mul_cancel₀ _ (by linarith)⟩
  have hD' : 0 ≤ X - Y := by linarith
  have hs0 : 0 ≤ s := nonneg_of_mul_nonneg_left (by rw [hsdef]; positivity) (by linarith : 0 < 2 - l)
  have hs1 : s ≤ l * (X - Y) := by nlinarith
  have hs2 : s ≤ 1 := by nlinarith
  have hp : X * (l * (1 + s) - 2 * s) ≤ l / 2 := by
    have : X * (l * (1 + s) - 2 * s) = l / 2 - l * (X - Y) ^ 2 / 2 := by
      have hY' : Y = 1 - X := by linarith
      subst hY'
      linear_combination (-X) * hsdef
    rw [this]; nlinarith [mul_nonneg hl0.le (sq_nonneg (X - Y))]
  have hq : Y * (l * (1 - s) + 2 * s) ≤ l / 2 := by
    have : Y * (l * (1 - s) + 2 * s) = l / 2 - l * (X - Y) ^ 2 / 2 := by
      have hY' : X = 1 - Y := by linarith
      subst hY'
      linear_combination Y * hsdef
    rw [this]; nlinarith [mul_nonneg hl0.le (sq_nonneg (X - Y))]
  have hN : 2 * s * Y ≤ l / 2 := by
    have h1 : s * Y ≤ l * (X - Y) * Y := mul_le_mul_of_nonneg_right hs1 hY0
    have h2 : (X - Y) * Y ≤ 1 / 8 := by nlinarith [sq_nonneg (Y - 1 / 4)]
    nlinarith
  obtain ⟨B, hB⟩ : ∃ B, B = (1 - l) * ((1 + s) * X + (1 - s) * Y) := ⟨_, rfl⟩
  have hBe : B = (1 - l) * (1 + s * (X - Y)) := by rw [hB]; linear_combination (1 - l) * hXY
  have hsd : 0 ≤ s * (X - Y) := mul_nonneg hs0 hD'
  have hB0 : 0 ≤ B := by rw [hBe]; exact mul_nonneg (by linarith) (by linarith)
  -- pointwise estimate
  have key : ∀ w, (if Far G w then - (l / 2) else B)
      + (1 + s) * (if G.Adj u w then l * X - (X - x w) else 0)
      + (1 - s) * (if G.Adj v w then l * Y - (x w + Y) else 0)
      ≤ (1 + s) * F G x u w + (1 - s) * F G y v w + 2 * s * x w := by
    intro w
    have f1 : ∀ c, ¬ G.Adj u w → x w ≤ X → G.Adj u c → G.Adj w c →
        X - x w - l * X ≤ F G x u w := fun c a b p q => by
      rw [hX] at b ⊢; exact F_ge h haS a b p q
    have f2 : ∀ c, ¬ G.Adj v w → -Y ≤ x w → G.Adj v c → G.Adj w c →
        x w + Y - l * Y ≤ F G y v w := fun c a b p q => by
      have := F_ge h' hbT' a (by simp only [hy]; linarith) p q
      simp only [hy] at this ⊢; rw [hY]; linarith
    by_cases wS : G.Adj u w
    · have wT : ¬ G.Adj v w := fun q => hcom w ⟨wS, q⟩
      have F0 : F G x u w = 0 := by simp [F, wS]
      have a1 := aS w wS
      have a2 : x w ≤ X := hX ▸ haS w wS
      have a3 : 0 ≤ x w := by nlinarith
      simp only [wS, wT, ite_true, ite_false, F0]
      by_cases wD : Far G w
      · have g0 : 0 ≤ F G y v w := F_nonneg fun c hc => by
          have := aT c hc
          simp only [hy]; nlinarith
        have g1 := mul_nonneg (by linarith : 0 ≤ 1 - s) g0
        have g2 : 0 ≤ (1 - s) * (X - x w) := mul_nonneg (by linarith) (by linarith)
        simp only [wD, ite_true]
        linarith
      · have : ∃ c, G.Adj v c ∧ G.Adj w c := by
          by_contra hc
          push Not at hc
          exact wD ⟨v, fun e => hna (e ▸ wS), fun q => wT q.symm, fun c q => hc c q.2.symm q.1⟩
        obtain ⟨c, c1, c2⟩ := this
        have g := mul_le_mul_of_nonneg_left (f2 c wT (by linarith) c1 c2) (by linarith : 0 ≤ 1 - s)
        simp only [wD, ite_false, hB]
        linarith
    · by_cases wT : G.Adj v w
      · have F0 : F G y v w = 0 := by simp [F, wT]
        have a1 := aT w wT
        have a2 : -Y ≤ x w := by rw [hY]; linarith [hbT w wT]
        have a3 : x w ≤ 0 := by nlinarith
        simp only [wS, wT, ite_true, ite_false, F0]
        by_cases wD : Far G w
        · have g0 : 0 ≤ F G x u w := F_nonneg fun c hc => by
            have := aS c hc
            nlinarith
          have g1 := mul_nonneg (by linarith : 0 ≤ 1 + s) g0
          have g2 : 0 ≤ (1 + s) * (x w + Y) := mul_nonneg (by linarith) (by linarith)
          simp only [wD, ite_true]
          linarith
        · have : ∃ c, G.Adj u c ∧ G.Adj w c := by
            by_contra hc
            push Not at hc
            exact wD ⟨u, fun e => hna (e ▸ wT.symm), fun q => wS q.symm,
              fun c q => hc c q.2.symm q.1⟩
          obtain ⟨c, c1, c2⟩ := this
          have g := mul_le_mul_of_nonneg_left (f1 c wS (by linarith) c1 c2) (by linarith : 0 ≤ 1 + s)
          simp only [wD, ite_false, hB]
          linarith
      · have a1 : x w ≤ X := hX ▸ hle w wT
        have a2 : -Y ≤ x w := by rw [hY]; linarith [hge w wS]
        simp only [wS, wT, ite_false, mul_zero, add_zero]
        by_cases j : ∃ c, G.Adj u c ∧ G.Adj w c
        · obtain ⟨c, c1, c2⟩ := j
          have g := mul_le_mul_of_nonneg_left (f1 c wS a1 c1 c2) (by linarith : 0 ≤ 1 + s)
          by_cases k : ∃ c, G.Adj v c ∧ G.Adj w c
          · obtain ⟨c', c1', c2'⟩ := k
            have g' := mul_le_mul_of_nonneg_left (f2 c' wT a2 c1' c2') (by linarith : 0 ≤ 1 - s)
            have : (if Far G w then - (l / 2) else B) ≤ B := by
              split_ifs <;> linarith
            refine this.trans ?_
            rw [hB]; linarith
          · have wD : Far G w := by
              push Not at k
              exact ⟨v, fun e => k c (e ▸ c2) c2, fun q => wT q.symm, fun c q => k c q.2.symm q.1⟩
            have g2 : 0 ≤ (1 - s) * (X - x w) := mul_nonneg (by linarith) (by linarith)
            simp only [wD, ite_true, F_zero k]
            linarith
        · have wD : Far G w ∨ w = u := by
            by_cases e : w = u
            · exact Or.inr e
            · push Not at j
              exact Or.inl ⟨u, fun q => e q.symm, fun q => wS q.symm, fun c q => j c q.2.symm q.1⟩
          have wD : Far G w := by
            rcases wD with q | q
            · exact q
            · subst q
              exact ⟨v, fun e => huv e.symm, hna, fun c q => hcom c ⟨q.1, q.2.symm⟩⟩
          simp only [wD, ite_true, F_zero j]
          by_cases k : ∃ c, G.Adj v c ∧ G.Adj w c
          · obtain ⟨c', c1', c2'⟩ := k
            have g' := mul_le_mul_of_nonneg_left (f2 c' wT a2 c1' c2') (by linarith : 0 ≤ 1 - s)
            have g2 : 0 ≤ (1 + s) * (x w + Y) := mul_nonneg (by linarith) (by linarith)
            linarith
          · rw [F_zero k]
            have g2 : 0 ≤ s * (x w + Y) := mul_nonneg hs0 (by linarith)
            linarith
  have tot := sum_le_sum fun w (_ : w ∈ univ) => key w
  simp only [sum_add_distrib, ← mul_sum] at tot
  rw [sum_F h u, sum_F h' v, hs] at tot
  have e1 : ∑ w, (if G.Adj u w then l * X - (X - x w) else 0) = deg G u * (l * X) - l * X := by
    have : ∑ w, (if G.Adj u w then l * X - (X - x w) else 0)
        = deg G u * (l * X) - ∑ w, (if G.Adj u w then x u - x w else 0) := by
      rw [deg, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun c _ => by split_ifs <;> simp [hX]
    rw [this, sum_alpha' h u, hX]
  have e2 : ∑ w, (if G.Adj v w then l * Y - (x w + Y) else 0) = deg G v * (l * Y) - l * Y := by
    have : ∑ w, (if G.Adj v w then l * Y - (x w + Y) else 0)
        = deg G v * (l * Y) - ∑ w, (if G.Adj v w then y v - y w else 0) := by
      rw [deg, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun c _ => by split_ifs <;> simp [hY, hy]; ring
    rw [this, sum_alpha' h' v, hY]
  have e3 : ∑ w, (if Far G w then - (l / 2) else B)
      = (univ.filter fun w => Far G w).card * (-(l / 2))
        + (univ.filter fun w => ¬ Far G w).card * B := by
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have yv : y v = Y := hY.symm
  rw [e1, e2, e3, yv, ← hX] at tot
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (univ.filter fun w => ¬ Far G w).card := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (univ.filter fun w => Far G w).card := ⟨_, rfl⟩
  rw [← hm, ← hd] at tot ⊢
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have t2 : (m - l) * B ≤ d / 2 * l := by rw [hB] at tot ⊢; linarith
  rw [hBe] at t2
  by_contra hcon
  push Not at hcon
  have p1 : 0 ≤ d / 2 * l := by positivity
  have p2 := mul_nonneg (p1.trans hcon.le) hsd
  nlinarith

/-! ### Rayleigh quotients -/

noncomputable def Q (G : SimpleGraph V) (x : V → ℝ) : ℝ :=
  (1 / 2) * ∑ u, ∑ v, if G.Adj u v then (x u - x v) ^ 2 else 0

lemma sum_lap_mul (x y : V → ℝ) : ∑ w, lap G x w * y w
    = (1 / 2) * ∑ u, ∑ v, if G.Adj u v then (x u - x v) * (y u - y v) else 0 := by
  have a1 : ∑ w, lap G x w * y w = ∑ u, ∑ v, if G.Adj u v then (x u - x v) * y u else 0 := by
    refine sum_congr rfl fun w _ => ?_
    rw [lap, sum_mul]
    exact sum_congr rfl fun z _ => by split_ifs <;> ring
  have a2 : ∑ w, lap G x w * y w = ∑ u, ∑ v, if G.Adj u v then -((x u - x v) * y v) else 0 := by
    rw [a1, sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
    rw [G.adj_comm]; split_ifs <;> ring
  have a3 : ∑ u, ∑ v, (if G.Adj u v then (x u - x v) * (y u - y v) else 0)
      = ∑ w, lap G x w * y w + ∑ w, lap G x w * y w := by
    nth_rewrite 1 [a1]
    rw [a2, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => by split_ifs <;> ring
  rw [a3]; ring

lemma Q_add (x y : V → ℝ) (t : ℝ) : Q G (fun w => x w + t * y w)
    = Q G x + 2 * t * ∑ w, lap G x w * y w + t ^ 2 * Q G y := by
  rw [sum_lap_mul]; unfold Q
  have : ∀ u v, (if G.Adj u v then (x u + t * y u - (x v + t * y v)) ^ 2 else 0)
      = (if G.Adj u v then (x u - x v) ^ 2 else 0)
        + (2 * t) * (if G.Adj u v then (x u - x v) * (y u - y v) else 0)
        + t ^ 2 * (if G.Adj u v then (y u - y v) ^ 2 else 0) := by
    intro u v; split_ifs <;> ring
  simp only [this, sum_add_distrib, ← mul_sum]
  ring

lemma Q_nonneg (x : V → ℝ) : 0 ≤ Q G x := by
  unfold Q
  exact mul_nonneg (by norm_num) (sum_nonneg fun u _ => sum_nonneg fun v _ => by
    split_ifs <;> positivity)

lemma Q_smul (x : V → ℝ) (t : ℝ) : Q G (fun w => t * x w) = t ^ 2 * Q G x := by
  have := Q_add (G := G) (fun _ => 0) x t
  have z : Q G (fun _ => (0 : ℝ)) = 0 := by simp [Q]
  have z' : ∀ w, lap G (fun _ => (0 : ℝ)) w = 0 := by simp [lap]
  simpa [z, z'] using this

/-- The estimate for any eigenvector. -/
theorem main {x : V → ℝ} {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1)
    (h : ∀ w, l * x w = lap G x w) (hs : ∑ w, x w = 0) (hx : x ≠ 0) :
    ((univ.filter fun w => ¬ Far G w).card - l) * (1 - l)
      ≤ ((univ.filter fun w => Far G w).card : ℝ) / 2 * l := by
  have hne : ∃ w, x w ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨w₀, hw₀⟩ := hne
  have hcV : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨w₀⟩
  have nconst : ¬ ∀ z, x z = x w₀ := by
    intro hc
    have : ∑ w, x w = Fintype.card V * x w₀ := by
      rw [sum_congr rfl fun w _ => hc w]; simp
    rw [hs] at this
    rcases mul_eq_zero.mp this.symm with q | q
    · exact hcV.ne' q
    · exact hw₀ q
  rcases hl0.eq_or_lt with e | hl
  · -- eigenvalue zero: every vertex is far
    subst e
    have hadj : ∀ a b, G.Adj a b → x a = x b := by
      -- a harmonic function is constant along edges
      have q : ∑ w, ∑ z, (if G.Adj w z then (x w - x z) * (x w - x z) else 0) = 0 := by
        have a := sum_lap_mul (G := G) x x
        have b : ∑ w, lap G x w * x w = 0 := sum_eq_zero fun w _ => by rw [← h w]; ring
        rw [b] at a
        linarith
      intro a b hab
      have nn : ∀ w z, 0 ≤ (if G.Adj w z then (x w - x z) * (x w - x z) else 0) := fun w z => by
        split_ifs
        · exact mul_self_nonneg _
        · exact le_rfl
      have q1 := (sum_eq_zero_iff_of_nonneg fun w _ => sum_nonneg fun z _ => nn w z).mp q a
        (mem_univ a)
      have q2 := (sum_eq_zero_iff_of_nonneg fun z _ => nn a z).mp q1 b (mem_univ b)
      simp only [hab, ite_true] at q2
      exact sub_eq_zero.mp (mul_self_eq_zero.mp q2)
    have : (univ.filter fun w => ¬ Far G w) = ∅ := by
      refine filter_eq_empty_iff.mpr fun w _ => not_not.mpr ?_
      by_contra hw
      have hc : ∀ z, x z = x w := by
        intro z
        by_contra hz
        refine hw ⟨z, fun e => hz (e ▸ rfl), fun q => hz (hadj w z q).symm, fun c q => hz ?_⟩
        rw [hadj w c q.1, hadj c z q.2]
      exact nconst fun z => (hc z).trans (hc w₀).symm
    rw [this]; simp
  -- choose an extremal nonadjacent pair
  let P := (univ : Finset (V × V)).filter fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
  have hP : ∃ a b, a ≠ b ∧ ¬ G.Adj a b ∧ 0 < x a - x b := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ a b, ¬ G.Adj a b → x a - x b = 0 := by
      intro a b hab
      by_cases e : a = b
      · rw [e, sub_self]
      · have := hcon a b e hab
        have := hcon b a (Ne.symm e) fun q => hab q.symm
        linarith
    have : ∀ w, l * x w = Fintype.card V * x w := by
      intro w
      rw [h w, lap]
      have : ∑ z, (if G.Adj w z then x w - x z else 0) = ∑ z, (x w - x z) :=
        sum_congr rfl fun z _ => by
          split_ifs with q
          · rfl
          · exact (hz w z q).symm
      rw [this, sum_sub_distrib, hs]; simp
    have e := mul_right_cancel₀ hw₀ (this w₀)
    have : (1 : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨w₀⟩
    linarith
  obtain ⟨a, b, hab, hnab, hpos⟩ := hP
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := P.exists_max_image (fun p => x p.1 - x p.2)
    ⟨(a, b), by simp [P, hab, hnab]⟩
  simp only [P, mem_filter, mem_univ, true_and] at huv
  have hmax' : ∀ a b, a ≠ b → ¬ G.Adj a b → x a - x b ≤ x u - x v := fun a b p q =>
    hmax (a, b) (by simp [P, p, q])
  have hM : 0 < x u - x v := hpos.trans_le (hmax' a b hab hnab)
  obtain ⟨M, hMd⟩ : ∃ M, M = x u - x v := ⟨_, rfl⟩
  rw [← hMd] at hM hmax'
  have scale : ∀ t : ℝ, ∀ w, l * (t * x w) = lap G (fun z => t * x z) w := by
    intro t w
    have : lap G (fun z => t * x z) w = t * lap G x w := by
      unfold lap; rw [mul_sum]
      exact sum_congr rfl fun z _ => by split_ifs <;> ring
    rw [this, ← h w]; ring
  have hMi : 0 < M⁻¹ := inv_pos.mpr hM
  have hMM : M⁻¹ * M = 1 := inv_mul_cancel₀ hM.ne'
  rcases le_total 0 (x u + x v) with hD | hD
  · refine main_aux hl hl1 (scale M⁻¹) (by rw [← mul_sum, hs, mul_zero]) huv.1 huv.2 ?_ ?_ ?_
    · rw [← mul_sub, ← hMd, hMM]
    · intro a b p q
      rw [← mul_sub, ← hMM]
      exact mul_le_mul_of_nonneg_left (hmax' a b p q) hMi.le
    · rw [← mul_add]; exact mul_nonneg hMi.le hD
  · refine main_aux (u := v) (v := u) hl hl1 (scale (-M⁻¹)) (by rw [← mul_sum, hs, mul_zero])
      huv.1.symm (fun q => huv.2 q.symm) ?_ ?_ ?_
    · rw [← hMM, hMd]; ring
    · intro a b p q
      have := mul_le_mul_of_nonneg_left (hmax' b a p.symm fun r => q r.symm) hMi.le
      rw [hMM] at this; linarith
    · have := mul_nonneg hMi.le (neg_nonneg.mpr hD); linarith

/-- A minimiser of the Rayleigh quotient exists and is an eigenvector. -/
theorem exists_min {x₁ : V → ℝ} (h1 : x₁ ≠ 0) (h1s : ∑ w, x₁ w = 0) :
    ∃ (x : V → ℝ) (l : ℝ), 0 ≤ l ∧ x ≠ 0 ∧ ∑ w, x w = 0 ∧ (∀ w, l * x w = lap G x w) ∧
      ∀ y : V → ℝ, ∑ w, y w = 0 → l * ∑ w, y w ^ 2 ≤ Q G y := by
  have pos : ∀ y : V → ℝ, y ≠ 0 → 0 < ∑ w, y w ^ 2 := by
    intro y hy
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hy
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨w, mem_univ w, by
      have : y w ≠ 0 := hw
      positivity⟩
  let K : Set (V → ℝ) := {y | ∑ w, y w ^ 2 = 1 ∧ ∑ w, y w = 0}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : V → ℝ)) (r := 1)).subset fun y hy => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro w
      have := single_le_sum (f := fun w => y w ^ 2) (s := univ) (fun i _ => sq_nonneg _)
        (mem_univ w)
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      exact this.trans hy.1.le
  have norm : ∀ y : V → ℝ, y ≠ 0 → ∑ w, y w = 0 →
      (fun w => (Real.sqrt (∑ w, y w ^ 2))⁻¹ * y w) ∈ K := by
    intro y hy hys
    refine ⟨?_, by rw [← mul_sum, hys, mul_zero]⟩
    simp only [mul_pow, ← mul_sum, inv_pow]
    rw [Real.sq_sqrt (pos y hy).le, inv_mul_cancel₀ (pos y hy).ne']
  have hQc : Continuous (Q G) := by
    unfold Q
    refine continuous_const.mul (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_)
    split_ifs <;> fun_prop
  obtain ⟨x, hxK, hxm⟩ := hK.exists_isMinOn ⟨_, norm x₁ h1 h1s⟩ hQc.continuousOn
  have hall : ∀ y : V → ℝ, ∑ w, y w = 0 → Q G x * ∑ w, y w ^ 2 ≤ Q G y := by
    intro y hys
    by_cases hy : y = 0
    · subst hy; simpa using Q_nonneg (G := G) 0
    have := hxm (norm y hy hys)
    simp only [Set.mem_setOf_eq] at this
    rw [Q_smul, inv_pow, Real.sq_sqrt (pos y hy).le] at this
    calc Q G x * ∑ w, y w ^ 2 ≤ ((∑ w, y w ^ 2)⁻¹ * Q G y) * ∑ w, y w ^ 2 :=
          mul_le_mul_of_nonneg_right this (pos y hy).le
      _ = Q G y := by field_simp [(pos y hy).ne']
  refine ⟨x, Q G x, Q_nonneg x, ?_, hxK.2, ?_, hall⟩
  · rintro rfl
    have := hxK.1
    simp at this
  -- first variation
  have var : ∀ y : V → ℝ, ∑ w, y w = 0 → ∑ w, lap G x w * y w = Q G x * ∑ w, x w * y w := by
    intro y hys
    have hq : ∀ t : ℝ, 0 ≤ (Q G y - Q G x * ∑ w, y w ^ 2) * (t * t)
        + (2 * (∑ w, lap G x w * y w - Q G x * ∑ w, x w * y w)) * t + 0 := by
      intro t
      have := hall (fun w => x w + t * y w) (by rw [sum_add_distrib, ← mul_sum, hxK.2, hys]; simp)
      rw [Q_add] at this
      have e : ∑ w, (x w + t * y w) ^ 2 = 1 + 2 * t * ∑ w, x w * y w + t ^ 2 * ∑ w, y w ^ 2 := by
        rw [← hxK.1, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun w _ => by ring
      rw [e] at this
      nlinarith
    have := discrim_le_zero hq
    unfold discrim at this
    have z : (2 * (∑ w, lap G x w * y w - Q G x * ∑ w, x w * y w)) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have := pow_eq_zero_iff two_ne_zero |>.mp z
    linarith
  have sl : ∑ w, lap G x w = 0 := by
    have := sum_lap_mul (G := G) x (fun _ => 1)
    simpa using this
  -- test with the residual itself
  let r : V → ℝ := fun w => lap G x w - Q G x * x w
  have hr : ∑ w, r w = 0 := by
    simp only [r, sum_sub_distrib, ← mul_sum, sl, hxK.2]; simp
  have hr2 : ∑ w, r w ^ 2 = 0 := by
    have := var r hr
    have e : ∑ w, r w ^ 2 = ∑ w, lap G x w * r w - Q G x * ∑ w, x w * r w := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun w _ => by simp only [r]; ring
    rw [e, this, sub_self]
  intro w
  have := (sum_eq_zero_iff_of_nonneg fun w _ => sq_nonneg (r w)).mp hr2 w (mem_univ w)
  have := pow_eq_zero_iff two_ne_zero |>.mp this
  simp only [r] at this
  linarith

lemma far_iff (w : V) : Far G w ↔ 3 ≤ G.eccent w := by
  constructor
  · rintro ⟨y, h1, h2, h3⟩
    refine le_trans ?_ (G.edist_le_eccent (u := w) (v := y))
    by_contra hlt
    push Not at hlt
    have hr : G.Reachable w y := by
      by_contra hr
      rw [edist_eq_top_of_not_reachable hr] at hlt
      exact absurd hlt (by simp)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    rw [← hp] at hlt
    have hl : p.length < 3 := by exact_mod_cast hlt
    match p, hl with
    | .nil, _ => exact h1 rfl
    | .cons a .nil, _ => exact h2 a
    | .cons a (.cons b .nil), _ => exact h3 _ ⟨a, b⟩
    | .cons a (.cons b (.cons c q)), hl => simp only [Walk.length_cons] at hl; omega
  · intro h
    obtain ⟨y, hy⟩ := G.exists_edist_eq_eccent_of_finite w
    rw [← hy] at h
    refine ⟨y, ?_, ?_, ?_⟩
    · rintro rfl; simp at h
    · intro a
      have := (Walk.cons a Walk.nil).edist_le
      have := h.trans this
      simp at this
    · rintro c ⟨a, b⟩
      have := (Walk.cons a (Walk.cons b Walk.nil)).edist_le
      have := h.trans this
      simp at this
      exact absurd this (by decide)

end AlgConn

/-! ## The statement, with the definitions of google-deepmind/formal-conjectures
(`FormalConjectures/Arxiv/2201.04225/AlgebraicConnectivityEccentricity.lean`) -/

namespace Arxiv.«2201.04225»

open SimpleGraph

variable {V : Type*} [Fintype V]

open scoped Classical in
noncomputable def algebraicConnectivity (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧
    r = ((1 / 2) * ∑ u, ∑ v, if G.Adj u v then (x u - x v) ^ 2 else 0) / ∑ v, (x v) ^ 2}

def farVertices (G : SimpleGraph V) : Set V :=
  {v | 3 ≤ G.eccent v}

noncomputable def lowerBound (n : ℕ) (x : ℝ) : ℝ :=
  ((n - x + 1) - Real.sqrt ((n - x + 1) ^ 2 - 4 * (n - 2 * x))) / 2

/-- Conjecture 1 of Barrett, Evans, Hall and Kempton. -/
theorem algebraic_connectivity_lower_bound {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    lowerBound n ((farVertices G).ncard / 2 : ℝ) ≤ algebraicConnectivity G := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (univ.filter fun w => AlgConn.Far G w).card := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (univ.filter fun w => ¬ AlgConn.Far G w).card := ⟨_, rfl⟩
  have hcard : ((farVertices G).ncard : ℝ) = d := by
    have : farVertices G = ((univ.filter fun w => AlgConn.Far G w : Finset (Fin n)) : Set (Fin n)) := by
      ext w; simp [farVertices, AlgConn.far_iff]
    rw [this, Set.ncard_coe_finset, hd]
  have hsum : d + m = n := by
    rw [hd, hm]; exact_mod_cast (card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun w => AlgConn.Far G w)).trans (by simp)
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hn' : (n : ℝ) = d + m := hsum.symm
  rw [hcard, lowerBound, hn']
  -- a nonzero vector with sum zero
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₁ ≠ i₀ := by simp [i₀, i₁]
  let x₁ : Fin n → ℝ := fun i => (if i = i₀ then 1 else 0) - (if i = i₁ then 1 else 0)
  have h1 : x₁ ≠ 0 := fun h => by
    have := congrFun h i₀
    simp [x₁, hi.symm] at this
  have h1s : ∑ w, x₁ w = 0 := by simp [x₁, sum_sub_distrib]
  obtain ⟨x, l, hl0, hx, hs, he, hmin⟩ := AlgConn.exists_min (G := G) h1 h1s
  have hl : (d + m - d / 2 + 1 - Real.sqrt ((d + m - d / 2 + 1) ^ 2 - 4 * (d + m - 2 * (d / 2)))) / 2
      ≤ l := by
    rcases lt_or_ge l 1 with hl1 | hl1
    · have key := AlgConn.main hl0 hl1 he hs hx
      rw [← hm, ← hd] at key
      have : d + m - d / 2 + 1 - 2 * l
          ≤ Real.sqrt ((d + m - d / 2 + 1) ^ 2 - 4 * (d + m - 2 * (d / 2))) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith
      linarith
    · have : d + m - d / 2 + 1 - 2
          ≤ Real.sqrt ((d + m - d / 2 + 1) ^ 2 - 4 * (d + m - 2 * (d / 2))) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith
      linarith
  refine hl.trans (le_csInf ⟨_, x₁, h1, h1s, rfl⟩ ?_)
  rintro r ⟨y, hy, hys, rfl⟩
  have hpos : 0 < ∑ w, y w ^ 2 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hy
    have hw : y w ≠ 0 := hw
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨w, mem_univ w, by positivity⟩
  rw [le_div_iff₀ hpos]
  exact hmin y hys

end Arxiv.«2201.04225»

#print axioms Arxiv.«2201.04225».algebraic_connectivity_lower_bound
