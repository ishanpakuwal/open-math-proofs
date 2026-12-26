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

/-- What equality in the main estimate forces at every vertex. -/
structure EqData (G : SimpleGraph V) (x : V → ℝ) (l : ℝ) (u v : V) : Prop where
  xu : x u = 1 / 2
  xv : x v = -1 / 2
  com : ∀ c, ¬ (G.Adj u c ∧ G.Adj v c)
  hle : ∀ w, ¬ G.Adj v w → x w ≤ 1 / 2
  hge : ∀ w, ¬ G.Adj u w → -1 / 2 ≤ x w
  aS : ∀ c, G.Adj u c → x c ≤ 1 / 2 ∧ 1 / 2 - x c ≤ l / 2
  aT : ∀ c, G.Adj v c → -1 / 2 ≤ x c ∧ x c + 1 / 2 ≤ l / 2
  pt : ∀ w, (if Far G w then - (l / 2) else 1 - l) + (if G.Adj u w then l / 2 - (1 / 2 - x w) else 0)
      + (if G.Adj v w then l / 2 - (x w + 1 / 2) else 0) = F G x u w + F G (fun z => - x z) v w

set_option maxHeartbeats 1000000 in
/-- The main estimate, for a normalised extremal pair `u`, `v` with `x u ≥ - x v`. -/
theorem main_aux {x : V → ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (h : ∀ w, l * x w = lap G x w) (hs : ∑ w, x w = 0) {u v : V} (huv : u ≠ v)
    (hna : ¬ G.Adj u v) (hM : x u - x v = 1)
    (hmax : ∀ a b, a ≠ b → ¬ G.Adj a b → x a - x b ≤ 1) (hD : 0 ≤ x u + x v) :
    ((univ.filter fun w => ¬ Far G w).card - l) * (1 - l)
      ≤ ((univ.filter fun w => Far G w).card : ℝ) / 2 * l ∧
    (((univ.filter fun w => ¬ Far G w).card - l) * (1 - l)
      = ((univ.filter fun w => Far G w).card : ℝ) / 2 * l →
      (0 : ℝ) < (univ.filter fun w => Far G w).card → EqData G x l u v) := by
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
  have tot' := tot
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
  have p1 : 0 ≤ d / 2 * l := by positivity
  refine ⟨?_, fun he hdp => ?_⟩
  · by_contra hcon
    push Not at hcon
    have p2 := mul_nonneg (p1.trans hcon.le) hsd
    nlinarith
  have p3 : 0 < d / 2 * l := by positivity
  have hsd0 : s * (X - Y) = 0 := by
    have : (d / 2 * l) * (s * (X - Y)) ≤ 0 := by rw [← he]; rw [← he] at t2; linarith
    nlinarith
  have hD0 : X - Y = 0 := by
    rcases mul_eq_zero.mp hsd0 with q | q
    · rw [q, zero_mul] at hsdef; exact (mul_eq_zero.mp hsdef.symm).resolve_left hl0.ne'
    · exact q
  have hs00 : s = 0 := by
    rw [hD0, mul_zero] at hsdef; exact (mul_eq_zero.mp hsdef).resolve_right (by linarith)
  have hXh : X = 1 / 2 := by linarith
  have hYh : Y = 1 / 2 := by linarith
  have tote : ∀ w ∈ univ, _ := (sum_eq_sum_iff_of_le fun w (_ : w ∈ univ) => key w).mp (by
    refine le_antisymm tot' ?_
    simp only [sum_add_distrib, ← mul_sum]
    rw [sum_F h u, sum_F h' v, hs, e1, e2, e3, yv, ← hX, ← hm, ← hd]
    subst hs00
    rw [hBe, hXh, hYh]
    have he' : (m - l) * (1 - l) = d / 2 * l := he
    linarith)
  refine ⟨by rw [← hX, hXh], by linarith, hcom, fun w q => by rw [← hXh, hX]; exact hle w q, fun w q => by have := hge w q; linarith,
    fun c q => ⟨by rw [← hXh, hX]; exact haS c q, by have := aS c q; rw [hXh] at this; linarith⟩,
    fun c q => ⟨by have := hbT c q; linarith, by have := aT c q; rw [hYh] at this; linarith⟩, fun w => ?_⟩
  have := tote w (mem_univ w)
  subst hs00
  rw [hBe, hXh, hYh] at this
  simp only [add_zero, sub_zero, one_mul, mul_zero, zero_mul, mul_one] at this
  rw [← this]
  congr 2 <;> congr 1 <;> ring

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
      ≤ ((univ.filter fun w => Far G w).card : ℝ) / 2 * l ∧
    (((univ.filter fun w => ¬ Far G w).card - l) * (1 - l)
      = ((univ.filter fun w => Far G w).card : ℝ) / 2 * l →
      (0 : ℝ) < (univ.filter fun w => Far G w).card → 0 < l →
      ∃ (x' : V → ℝ) (u v : V), (∀ w, l * x' w = lap G x' w) ∧ ∑ w, x' w = 0 ∧ u ≠ v ∧ ¬ G.Adj u v ∧ EqData G x' l u v) := by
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
    refine ⟨?_, fun _ _ q => absurd q (lt_irrefl _)⟩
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
  · refine (fun q => ⟨q.1, fun e1 e2 _ => ⟨_, _, _, scale M⁻¹, by rw [← mul_sum, hs, mul_zero], huv.1, huv.2, q.2 e1 e2⟩⟩)
      (main_aux hl hl1 (scale M⁻¹) (by rw [← mul_sum, hs, mul_zero]) huv.1 huv.2 ?_ ?_ ?_)
    · rw [← mul_sub, ← hMd, hMM]
    · intro a b p q
      rw [← mul_sub, ← hMM]
      exact mul_le_mul_of_nonneg_left (hmax' a b p q) hMi.le
    · rw [← mul_add]; exact mul_nonneg hMi.le hD
  · refine (fun q => ⟨q.1, fun e1 e2 _ => ⟨_, _, _, scale (-M⁻¹), by rw [← mul_sum, hs, mul_zero], huv.1.symm,
        fun q => huv.2 q.symm, q.2 e1 e2⟩⟩)
      (main_aux (u := v) (v := u) hl hl1 (scale (-M⁻¹)) (by rw [← mul_sum, hs, mul_zero])
        huv.1.symm (fun q => huv.2 q.symm) ?_ ?_ ?_)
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

/-! ### Theorem 2: the case of equality -/

/-- `G` is a balanced double broom: `V` is the disjoint union of `P`, `Q`, `R` and `{a, b}` with `#P = #Q = k ≥ 1`;
`a ~ b`; every vertex of `P` is adjacent to `a`, every vertex of `Q` to `b`, every vertex of `R` (the rest) to both;
all other edges lie inside `P`, inside `Q` or inside `R`. -/
def IsBroom (G : SimpleGraph V) (k : ℕ) (a b : V) (P Q : Finset V) : Prop :=
  1 ≤ k ∧ #P = k ∧ #Q = k ∧ Disjoint P Q ∧ a ∉ P ∧ a ∉ Q ∧ b ∉ P ∧ b ∉ Q ∧ G.Adj a b ∧
  (∀ p ∈ P, G.Adj p a ∧ ∀ z, G.Adj p z → z ∈ P ∨ z = a) ∧
  (∀ q ∈ Q, G.Adj q b ∧ ∀ z, G.Adj q z → z ∈ Q ∨ z = b) ∧
  ∀ r, r ∉ P → r ∉ Q → r ≠ a → r ≠ b → G.Adj r a ∧ G.Adj r b

/-- the part of the equality analysis at `u`, used for both ends -/
lemma eq_side {x : V → ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (h : ∀ w, l * x w = lap G x w) {u v : V}
    (huv : u ≠ v) (hna : ¬ G.Adj u v) (xu : x u = 1 / 2) (xv : x v = -1 / 2)
    (com : ∀ c, ¬ (G.Adj u c ∧ G.Adj v c))
    (aS : ∀ c, G.Adj u c → x c ≤ 1 / 2 ∧ 1 / 2 - x c ≤ l / 2)
    (aT : ∀ c, G.Adj v c → -1 / 2 ≤ x c ∧ x c + 1 / 2 ≤ l / 2)
    (pt : ∀ w, (if Far G w then - (l / 2) else 1 - l) + (if G.Adj u w then l / 2 - (1 / 2 - x w) else 0)
      + (if G.Adj v w then l / 2 - (x w + 1 / 2) else 0) = F G x u w + F G (fun z => - x z) v w) :
    (∀ w, G.Adj u w → Far G w → x w = 1 / 2 ∧ ∀ c, G.Adj v c → ¬ G.Adj w c) ∧
    (∀ w, G.Adj u w → ¬ Far G w → ∃ b, G.Adj v b ∧ G.Adj w b ∧ x b + 1 / 2 = l / 2 ∧
      (∀ c, G.Adj v c → c ≠ b → x c = -1 / 2) ∧ ∀ c, G.Adj v c → G.Adj w c → c = b) := by
  have hG : ∀ w, G.Adj u w → F G (fun z => - x z) v w = ∑ c, if G.Adj v c ∧ G.Adj w c then x w - x c else 0 := fun w hw => by
    unfold F; rw [if_neg fun q => com w ⟨hw, q⟩]
    exact sum_congr rfl fun c _ => by split_ifs <;> ring
  have hT : ∑ c, (if G.Adj v c then x c + 1 / 2 else 0) = l / 2 := by
    have := sum_alpha' h v
    rw [xv] at this
    have e : ∑ c, (if G.Adj v c then x c + 1 / 2 else 0) = - ∑ c, (if G.Adj v c then -1 / 2 - x c else 0) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun c _ => by split_ifs <;> ring
    rw [e, this]; ring
  have pos : ∀ w, G.Adj u w → ∀ c, G.Adj v c → 0 < x w - x c := fun w hw c hc => by
    have := (aS w hw).2; have := (aT c hc).2; linarith
  have eqn : ∀ w, G.Adj u w → (if Far G w then - (l / 2) else 1 - l) + (l / 2 - (1 / 2 - x w)) =
      ∑ c, if G.Adj v c ∧ G.Adj w c then x w - x c else 0 := fun w hw => by
    have := pt w
    rw [if_pos hw, if_neg fun q => com w ⟨hw, q⟩, hG w hw, show F G x u w = 0 by simp [F, hw]] at this
    linarith
  constructor
  · intro w hw hf
    have e := eqn w hw
    rw [if_pos hf] at e
    have nn : ∀ c ∈ univ, 0 ≤ (if G.Adj v c ∧ G.Adj w c then x w - x c else 0) := fun c _ => by
      split_ifs with q
      · exact (pos w hw c q.1).le
      · exact le_rfl
    have s0 := sum_nonneg nn
    have a1 := (aS w hw).1
    have hz : ∑ c, (if G.Adj v c ∧ G.Adj w c then x w - x c else 0) = 0 := by linarith
    refine ⟨by linarith, fun c hc q => ?_⟩
    have := (sum_eq_zero_iff_of_nonneg nn).mp hz c (mem_univ c)
    rw [if_pos ⟨hc, q⟩] at this
    exact (pos w hw c hc).ne' this
  · intro w hw hf
    have e := eqn w hw
    rw [if_neg hf] at e
    obtain ⟨b, b1, b2⟩ : ∃ c, G.Adj v c ∧ G.Adj w c := by
      by_contra hc
      push Not at hc
      exact hf ⟨v, fun e => hna (e ▸ hw), fun q => com w ⟨hw, q.symm⟩, fun c q => hc c q.2.symm q.1⟩
    -- compare termwise
    have t : ∀ c ∈ univ, (if c = b then x w + 1 / 2 else 0) - (if G.Adj v c then x c + 1 / 2 else 0) ≤
        (if G.Adj v c ∧ G.Adj w c then x w - x c else 0) := fun c _ => by
      by_cases hc : c = b
      · subst hc; rw [if_pos rfl, if_pos b1, if_pos ⟨b1, b2⟩]; linarith
      · rw [if_neg hc]
        by_cases q : G.Adj v c
        · rw [if_pos q]
          have := aT c q
          by_cases q' : G.Adj w c
          · rw [if_pos ⟨q, q'⟩]; have := pos w hw c q; linarith
          · rw [if_neg fun z => q' z.2]; linarith
        · rw [if_neg q, if_neg fun z => q z.1]; simp
    have te := (sum_eq_sum_iff_of_le t).mp (by
      rw [sum_sub_distrib, hT, ← e]; simp; ring)
    have oth : ∀ c, G.Adj v c → c ≠ b → x c = -1 / 2 ∧ ¬ G.Adj w c := fun c hc hcb => by
      have := te c (mem_univ c)
      rw [if_neg hcb, if_pos hc] at this
      have h1 := aT c hc
      by_cases q' : G.Adj w c
      · rw [if_pos ⟨hc, q'⟩] at this; have := pos w hw c hc; linarith
      · rw [if_neg fun z => q' z.2] at this; exact ⟨by linarith, q'⟩
    refine ⟨b, b1, b2, ?_, fun c hc hcb => (oth c hc hcb).1, fun c hc q => ?_⟩
    · rw [← hT, sum_eq_single b]
      · rw [if_pos b1]
      · intro c _ hcb; split_ifs with q
        · rw [(oth c q hcb).1]; norm_num
        · rfl
      · simp
    · by_contra hcb; exact (oth c hc hcb).2 q

lemma far_of {u v : V} (huv : u ≠ v) (hna : ¬ G.Adj u v) (com : ∀ c, ¬ (G.Adj u c ∧ G.Adj v c)) : Far G u ∧ Far G v :=
  ⟨⟨v, huv.symm, hna, fun c q => com c ⟨q.1, q.2.symm⟩⟩, ⟨u, huv, fun q => hna q.symm, fun c q => com c ⟨q.2.symm, q.1⟩⟩⟩

theorem broom_of_eq {x : V → ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (h : ∀ w, l * x w = lap G x w)
    (hs : ∑ w, x w = 0) {u v : V} (huv : u ≠ v) (hna : ¬ G.Adj u v) (E : EqData G x l u v) :
    ∃ a b, ∃ k, IsBroom G k a b (univ.filter fun w => Far G w ∧ x w = 1 / 2) (univ.filter fun w => Far G w ∧ x w = -1 / 2) := by
  obtain ⟨xu, xv, com, hle, hge, aS, aT, pt⟩ := E
  obtain ⟨fu, fv⟩ := far_of huv hna com
  have h' : ∀ w, l * (- x w) = lap G (fun z => - x z) w := fun w => by rw [lap_neg, ← h w]; ring
  have S := eq_side hl0 hl1 h huv hna xu xv com aS aT pt
  have T := eq_side (x := fun z => - x z) hl0 hl1 h' huv.symm (fun q => hna q.symm) (by linarith) (by linarith) (fun c q => com c q.symm)
    (fun c q => by have := aT c q; constructor <;> linarith) (fun c q => by have := aS c q; constructor <;> linarith)
    (fun w => by
      have := pt w
      simp only [neg_neg]
      rw [add_comm (F G _ v w)]
      rw [← this]
      split_ifs <;> ring)
  have T1 : ∀ w, G.Adj v w → Far G w → x w = -1 / 2 ∧ ∀ c, G.Adj u c → ¬ G.Adj w c := fun w q f => by
    have := T.1 w q f; exact ⟨by linarith [this.1], this.2⟩
  have T2 : ∀ w, G.Adj v w → ¬ Far G w → ∃ a, G.Adj u a ∧ G.Adj w a ∧ 1 / 2 - x a = l / 2 ∧
      (∀ c, G.Adj u c → c ≠ a → x c = 1 / 2) ∧ ∀ c, G.Adj u c → G.Adj w c → c = a := fun w q f => by
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := T.2 w q f
    exact ⟨a, a1, a2, by linarith, fun c q n => by linarith [a4 c q n], a5⟩
  obtain ⟨S1, S2⟩ := S
  clear T
  -- the vertex a
  have sS : ∑ c, (if G.Adj u c then 1 / 2 - x c else 0) = l / 2 := by
    have := sum_alpha' h u; rw [xu] at this; rw [this]; ring
  obtain ⟨a, ua, xa'⟩ : ∃ c, G.Adj u c ∧ x c ≠ 1 / 2 := by
    by_contra hc
    push Not at hc
    rw [sum_eq_zero fun c _ => by split_ifs with q <;> [rw [hc c q, sub_self]; rfl]] at sS
    linarith
  have fa : ¬ Far G a := fun f => xa' (S1 a ua f).1
  obtain ⟨b, vb, ab, xb, bo, ub⟩ := S2 a ua fa
  have fb : ¬ Far G b := fun f => by have := (T1 b vb f).1; linarith
  obtain ⟨a', ua', ba', xa, ao, ua''⟩ := T2 b vb fb
  obtain rfl : a = a' := ua'' a ua ab.symm
  -- other vertices of S and T are far
  have Sf : ∀ w, G.Adj u w → w ≠ a → Far G w := fun w q n => by
    by_contra f
    obtain ⟨b', vb', wb', xb', -, -⟩ := S2 w q f
    have : b' = b := by by_contra z; have := bo b' vb' z; linarith
    subst this; exact n (ua'' w q wb'.symm)
  have Tf : ∀ w, G.Adj v w → w ≠ b → Far G w := fun w q n => by
    by_contra f
    obtain ⟨a', ua', wa', xa', -, -⟩ := T2 w q f
    have : a' = a := by by_contra z; have := ao a' ua' z; linarith
    subst this; exact n (ub w q wa'.symm)
  -- global bounds
  have hi : ∀ w, x w ≤ 1 / 2 := fun w => by
    by_cases q : G.Adj v w
    · linarith [(aT w q).2]
    · exact hle w q
  have lo : ∀ w, -1 / 2 ≤ x w := fun w => by
    by_cases q : G.Adj u w
    · linarith [(aS w q).2]
    · exact hge w q
  -- values of F and G off S ∪ T
  have FF : ∀ w, ¬ G.Adj u w → F G x u w = ∑ c, (if G.Adj u c ∧ G.Adj w c then 1 / 2 - x w else 0) - if G.Adj w a then l / 2 else 0 := fun w q => by
    unfold F; rw [if_neg q, eq_sub_iff_add_eq]
    have : (if G.Adj w a then l / 2 else 0) = ∑ c, if G.Adj u c ∧ G.Adj w c then 1 / 2 - x c else 0 := by
      rw [sum_eq_single a]
      · simp only [ua, true_and, xa]
      · intro c _ n; split_ifs with q'
        · rw [ao c q'.1 n, sub_self]
        · rfl
      · simp
    rw [this, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by split_ifs <;> ring
  have GG : ∀ w, ¬ G.Adj v w → F G (fun z => - x z) v w = ∑ c, (if G.Adj v c ∧ G.Adj w c then x w + 1 / 2 else 0) - if G.Adj w b then l / 2 else 0 := fun w q => by
    unfold F; rw [if_neg q, eq_sub_iff_add_eq]
    have : (if G.Adj w b then l / 2 else 0) = ∑ c, if G.Adj v c ∧ G.Adj w c then x c + 1 / 2 else 0 := by
      rw [sum_eq_single b]
      · simp only [vb, true_and, xb]
      · intro c _ n; split_ifs with q'
        · rw [bo c q'.1 n]; norm_num
        · rfl
      · simp
    rw [this, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by split_ifs <;> ring
  have one : ∀ (z w c : V) (t : ℝ), 0 ≤ t → G.Adj z c → G.Adj w c → t ≤ ∑ c, (if G.Adj z c ∧ G.Adj w c then t else 0) := fun z w c t ht q1 q2 => by
    have := single_le_sum (f := fun c => if G.Adj z c ∧ G.Adj w c then t else 0) (s := univ) (fun i _ => by split_ifs <;> [exact ht; exact le_rfl]) (mem_univ c)
    simpa [q1, q2] using this
  have nng : ∀ (z w : V) (t : ℝ), 0 ≤ t → 0 ≤ ∑ c, (if G.Adj z c ∧ G.Adj w c then t else 0) := fun z w t ht => sum_nonneg fun i _ => by split_ifs <;> [exact ht; exact le_rfl]
  have two : ∀ (z w c d : V) (t : ℝ), 0 ≤ t → c ≠ d → G.Adj z c → G.Adj w c → G.Adj z d → G.Adj w d → 2 * t ≤ ∑ c, (if G.Adj z c ∧ G.Adj w c then t else 0) := fun z w c d t ht n q1 q2 q3 q4 => by
    have := sum_le_sum_of_subset_of_nonneg (f := fun c => if G.Adj z c ∧ G.Adj w c then t else 0) (subset_univ {c, d}) (fun i _ _ => by split_ifs <;> [exact ht; exact le_rfl])
    rw [sum_pair n] at this
    simp only [q1, q2, q3, q4, and_self, if_true] at this; linarith
  -- far vertices off S ∪ T
  have D0 : ∀ w, ¬ G.Adj u w → ¬ G.Adj v w → Far G w → (G.Adj w a ∧ x w = 1 / 2) ∨ (G.Adj w b ∧ x w = -1 / 2) := fun w q1 q2 f => by
    have e := pt w
    rw [if_pos f, if_neg q1, if_neg q2, FF w q1, GG w q2] at e
    have h1 := nng u w (1 / 2 - x w) (by linarith [hi w])
    have h2 := nng v w (x w + 1 / 2) (by linarith [lo w])
    by_cases wa : G.Adj w a
    · have h3 := one u w a (1 / 2 - x w) (by linarith [hi w]) ua wa
      by_cases wb : G.Adj w b
      · have h4 := one v w b (x w + 1 / 2) (by linarith [lo w]) vb wb
        rw [if_pos wa, if_pos wb] at e; linarith
      · rw [if_pos wa, if_neg wb] at e
        left; exact ⟨wa, by linarith [hi w]⟩
    · by_cases wb : G.Adj w b
      · have h4 := one v w b (x w + 1 / 2) (by linarith [lo w]) vb wb
        rw [if_neg wa, if_pos wb] at e
        right; exact ⟨wb, by linarith [lo w]⟩
      · rw [if_neg wa, if_neg wb] at e; linarith
  have xb1 : x b = -1 / 2 + l / 2 := by linarith
  have xa1 : x a = 1 / 2 - l / 2 := by linarith
  -- a lower bound from the equation at a vertex
  have atw : ∀ w c, x w = 1 / 2 → G.Adj w c → 1 / 2 - x c ≤ l / 2 := fun w c xw q => by
    have := sum_alpha' h w
    rw [xw] at this
    have h1 := single_le_sum (f := fun c => if G.Adj w c then 1 / 2 - x c else 0) (s := univ) (fun i _ => by split_ifs <;> [linarith [hi i]; exact le_rfl]) (mem_univ c)
    simp only [q, if_true] at h1; rw [this] at h1; linarith
  have atw2 : ∀ w c d, x w = 1 / 2 → c ≠ d → G.Adj w c → G.Adj w d → (1 / 2 - x c) + (1 / 2 - x d) ≤ l / 2 := fun w c d xw n q q' => by
    have := sum_alpha' h w
    rw [xw] at this
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun c => if G.Adj w c then 1 / 2 - x c else 0) (subset_univ {c, d}) (fun i _ _ => by split_ifs <;> [linarith [hi i]; exact le_rfl])
    rw [sum_pair n] at h1
    simp only [q, q', if_true] at h1; rw [this] at h1; linarith
  have btw2 : ∀ w c d, x w = -1 / 2 → c ≠ d → G.Adj w c → G.Adj w d → (x c + 1 / 2) + (x d + 1 / 2) ≤ l / 2 := fun w c d xw n q q' => by
    have := sum_alpha' h w
    rw [xw] at this
    have e : ∑ c, (if G.Adj w c then x c + 1 / 2 else 0) = - ∑ c, (if G.Adj w c then -1 / 2 - x c else 0) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun c _ => by split_ifs <;> ring
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun c => if G.Adj w c then x c + 1 / 2 else 0) (subset_univ {c, d}) (fun i _ _ => by split_ifs <;> [linarith [lo i]; exact le_rfl])
    rw [sum_pair n] at h1
    simp only [q, q', if_true] at h1; rw [e, this] at h1; linarith
  have btw : ∀ w c, x w = -1 / 2 → G.Adj w c → x c + 1 / 2 ≤ l / 2 := fun w c xw q => by
    have := sum_alpha' h w
    rw [xw] at this
    have e : ∑ c, (if G.Adj w c then x c + 1 / 2 else 0) = - ∑ c, (if G.Adj w c then -1 / 2 - x c else 0) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun c _ => by split_ifs <;> ring
    have h1 := single_le_sum (f := fun c => if G.Adj w c then x c + 1 / 2 else 0) (s := univ) (fun i _ => by split_ifs <;> [linarith [lo i]; exact le_rfl]) (mem_univ c)
    simp only [q, if_true] at h1; rw [e, this] at h1; linarith
  have nab : a ≠ b := ab.ne
  -- the remaining vertices
  have RR : ∀ w, ¬ Far G w → w ≠ a → w ≠ b → G.Adj w a ∧ G.Adj w b ∧ x w < 1 / 2 ∧ -1 / 2 < x w ∧
      (∀ c, G.Adj u c → G.Adj w c → c = a) ∧ (∀ c, G.Adj v c → G.Adj w c → c = b) := fun w f na nb => by
    have q1 : ¬ G.Adj u w := fun q => f (Sf w q na)
    have q2 : ¬ G.Adj v w := fun q => f (Tf w q nb)
    have wu : u ≠ w := fun e => f (e ▸ fu)
    have wv : v ≠ w := fun e => f (e ▸ fv)
    obtain ⟨c, c1, c2⟩ : ∃ c, G.Adj u c ∧ G.Adj w c := by
      by_contra hc; push Not at hc
      exact f ⟨u, wu, fun q => q1 q.symm, fun c q => hc c q.2.symm q.1⟩
    obtain ⟨d, d1, d2⟩ : ∃ c, G.Adj v c ∧ G.Adj w c := by
      by_contra hc; push Not at hc
      exact f ⟨v, wv, fun q => q2 q.symm, fun c q => hc c q.2.symm q.1⟩
    have e := pt w
    rw [if_neg f, if_neg q1, if_neg q2, FF w q1, GG w q2] at e
    have h1 := one u w c (1 / 2 - x w) (by linarith [hi w]) c1 c2
    have h2 := one v w d (x w + 1 / 2) (by linarith [lo w]) d1 d2
    have wa : G.Adj w a := by
      by_contra q; rw [if_neg q] at e; split_ifs at e <;> linarith
    have wb : G.Adj w b := by
      by_contra q; rw [if_neg q] at e; split_ifs at e <;> linarith
    rw [if_pos wa, if_pos wb] at e
    have l1 : x w < 1 / 2 := by
      refine lt_of_le_of_ne (hi w) fun q => ?_
      have := atw2 w a b q nab wa wb; linarith
    have l2 : -1 / 2 < x w := by
      refine lt_of_le_of_ne (lo w) fun q => ?_
      have := btw2 w a b q.symm nab wa wb; linarith
    refine ⟨wa, wb, l1, l2, fun c q q' => ?_, fun c q q' => ?_⟩
    · by_contra n
      have := two u w c a (1 / 2 - x w) (by linarith) n q q' ua wa; linarith
    · by_contra n
      have := two v w c b (x w + 1 / 2) (by linarith) n q q' vb wb; linarith
  have DD : ∀ w, Far G w → x w = 1 / 2 ∨ x w = -1 / 2 := fun w f => by
    by_cases q1 : G.Adj u w
    · exact Or.inl (S1 w q1 f).1
    · by_cases q2 : G.Adj v w
      · exact Or.inr (T1 w q2 f).1
      · exact (D0 w q1 q2 f).imp And.right And.right
  -- closure of P
  have clP : ∀ p, Far G p → x p = 1 / 2 → G.Adj p a ∧ ∀ z, G.Adj p z → (Far G z ∧ x z = 1 / 2) ∨ z = a := fun p f xp => by
    have q2 : ¬ G.Adj v p := fun q => by linarith [(aT p q).2]
    have cl : ∀ z, G.Adj p z → (Far G z ∧ x z = 1 / 2) ∨ z = a := fun z q => by
      by_cases za : z = a
      · exact Or.inr za
      left
      have h1 := atw p z xp q
      by_cases fz : Far G z
      · refine ⟨fz, (DD z fz).resolve_right fun e => ?_⟩; linarith
      · exfalso
        have zb : z ≠ b := fun e => by subst e; linarith
        obtain ⟨za1, -, z3, -, z5, -⟩ := RR z fz za zb
        by_cases q1 : G.Adj u p
        · have := z5 p q1 q.symm; subst this; exact fa f
        · have pa : G.Adj p a := by
            rcases D0 p q1 q2 f with t | t
            · exact t.1
            · linarith [t.2]
          have := atw2 p z a xp za q pa; linarith
    refine ⟨?_, cl⟩
    by_contra npa
    have := sum_alpha' h p
    rw [xp, sum_eq_zero fun c _ => ?_] at this
    · linarith
    · split_ifs with q
      · rcases cl c q with t | t
        · rw [t.2, sub_self]
        · subst t; exact absurd q npa
      · rfl
  have clQ : ∀ p, Far G p → x p = -1 / 2 → G.Adj p b ∧ ∀ z, G.Adj p z → (Far G z ∧ x z = -1 / 2) ∨ z = b := fun p f xp => by
    have q1 : ¬ G.Adj u p := fun q => by linarith [(aS p q).2]
    have cl : ∀ z, G.Adj p z → (Far G z ∧ x z = -1 / 2) ∨ z = b := fun z q => by
      by_cases zb : z = b
      · exact Or.inr zb
      left
      have h1 := btw p z xp q
      by_cases fz : Far G z
      · refine ⟨fz, (DD z fz).resolve_left fun e => ?_⟩; linarith
      · exfalso
        have za : z ≠ a := fun e => by subst e; linarith
        obtain ⟨-, zb1, -, z3, -, z5⟩ := RR z fz za zb
        by_cases q2 : G.Adj v p
        · have := z5 p q2 q.symm; subst this; exact fb f
        · have pb : G.Adj p b := by
            rcases D0 p q1 q2 f with t | t
            · linarith [t.2]
            · exact t.1
          have := btw2 p z b xp zb q pb; linarith
    refine ⟨?_, cl⟩
    by_contra npa
    have := sum_alpha' h p
    rw [xp, sum_eq_zero fun c _ => ?_] at this
    · linarith
    · split_ifs with q
      · rcases cl c q with t | t
        · rw [t.2, sub_self]
        · subst t; exact absurd q npa
      · rfl
  set P := univ.filter fun w => Far G w ∧ x w = 1 / 2 with hP
  set Q := univ.filter fun w => Far G w ∧ x w = -1 / 2 with hQ
  set R := univ.filter fun w => ¬ Far G w ∧ w ≠ a ∧ w ≠ b with hR
  -- sums over R
  have sR : ∑ w ∈ R, x w = 0 := by
    have e : ∑ w ∈ R, l * x w = ∑ w ∈ R, (2 * x w) + ∑ w ∈ R, ∑ z ∈ R, (if G.Adj w z then x w - x z else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun w hw => ?_
      obtain ⟨f, na, nb⟩ := (mem_filter.mp hw).2
      obtain ⟨wa, wb, x1, x2, -, -⟩ := RR w f na nb
      rw [h w, lap]
      have : ∀ z, (if G.Adj w z then x w - x z else 0) = (if z = a then x w - x a else 0) + (if z = b then x w - x b else 0) + if z ∈ R then (if G.Adj w z then x w - x z else 0) else 0 := fun z => by
        by_cases za : z = a
        · subst za; rw [if_pos wa, if_pos rfl, if_neg nab, if_neg (by simp [hR])]; ring
        by_cases zb : z = b
        · subst zb; rw [if_pos wb, if_pos rfl, if_neg za, if_neg (by simp [hR])]; ring
        rw [if_neg za, if_neg zb]
        by_cases fz : Far G z
        · have : ¬ G.Adj w z := fun q => by
            rcases DD z fz with t | t
            · rcases (clP z fz t).2 w q.symm with s | s
              · exact f s.1
              · exact na s
            · rcases (clQ z fz t).2 w q.symm with s | s
              · exact f s.1
              · exact nb s
          simp [this]
        · rw [if_pos (show z ∈ R from mem_filter.mpr ⟨mem_univ _, fz, za, zb⟩)]; ring
      rw [sum_congr rfl fun z _ => this z, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _), sum_ite_mem, univ_inter, xa1, xb1]
      ring
    have c : ∑ w ∈ R, ∑ z ∈ R, (if G.Adj w z then x w - x z else 0) = 0 := by
      have : ∑ w ∈ R, ∑ z ∈ R, (if G.Adj w z then x w - x z else 0) = - ∑ w ∈ R, ∑ z ∈ R, (if G.Adj w z then x w - x z else 0) := by
        conv_lhs => rw [sum_comm]
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun b _ => ?_
        rw [G.adj_comm]; split_ifs <;> ring
      linarith
    rw [c, ← mul_sum, ← mul_sum] at e
    have : (2 - l) * ∑ w ∈ R, x w = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have card : (#P : ℝ) = #Q := by
    have : ∀ w, x w = (if w ∈ P then 1 / 2 else 0) + (if w ∈ Q then -1 / 2 else 0) + (if w ∈ R then x w else 0) + (if w = a then x a else 0) + (if w = b then x b else 0) := fun w => by
      by_cases f : Far G w
      · have na : w ≠ a := fun e => fa (e ▸ f)
        have nb : w ≠ b := fun e => fb (e ▸ f)
        rcases DD w f with t | t
        · rw [if_pos (by simp [hP, f, t]), if_neg (by simp [hQ, t]; norm_num), if_neg (by simp [hR, f]), if_neg na, if_neg nb, t]; ring
        · rw [if_neg (by simp [hP, t]; norm_num), if_pos (by simp [hQ, f, t]), if_neg (by simp [hR, f]), if_neg na, if_neg nb, t]; ring
      · rw [if_neg (by simp [hP, f]), if_neg (by simp [hQ, f])]
        by_cases na : w = a
        · subst na; rw [if_neg (by simp [hR]), if_pos rfl, if_neg nab]; ring
        by_cases nb : w = b
        · subst nb; rw [if_neg (by simp [hR]), if_pos rfl, if_neg na]; ring
        rw [if_pos (by simp [hR, f, na, nb]), if_neg na, if_neg nb]; ring
    have e : ∑ w, x w = _ := sum_congr rfl fun w _ => this w
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at e
    rw [hs, sR, xa1, xb1] at e; linarith
  have uP : u ∈ P := by simp [hP, fu, xu]
  refine ⟨a, b, #P, card_pos.mpr ⟨u, uP⟩, rfl, by exact_mod_cast card.symm, ?_, by simp [hP, fa], by simp [hQ, fa], by simp [hP, fb], by simp [hQ, fb], ab, ?_, ?_, ?_⟩
  · refine disjoint_filter.mpr fun w _ p q => ?_
    have := p.2.symm.trans q.2; norm_num at this
  · intro p hp; have := (mem_filter.mp hp).2
    have := clP p this.1 this.2
    exact ⟨this.1, fun z q => (this.2 z q).imp (fun t => by simpa [hP] using t) id⟩
  · intro p hp; have := (mem_filter.mp hp).2
    have := clQ p this.1 this.2
    exact ⟨this.1, fun z q => (this.2 z q).imp (fun t => by simpa [hQ] using t) id⟩
  · intro r r1 r2 r3 r4
    have f : ¬ Far G r := fun f => by
      rcases DD r f with t | t
      · exact r1 (by simp [hP, f, t])
      · exact r2 (by simp [hQ, f, t])
    have := RR r f r3 r4; exact ⟨this.1, this.2.1⟩

lemma far_broom {k : ℕ} {a b : V} {P Q : Finset V} (B : IsBroom G k a b P Q) (w : V) : Far G w ↔ w ∈ P ∪ Q := by
  obtain ⟨hk, hP, hQ, hd, aP, aQ, bP, bQ, ab, clP, clQ, clR⟩ := B
  obtain ⟨p0, hp0⟩ := card_pos.mp (show 0 < #P by omega)
  obtain ⟨q0, hq0⟩ := card_pos.mp (show 0 < #Q by omega)
  have dj : ∀ z, z ∈ P → z ∈ Q → False := fun z p q => Finset.disjoint_left.mp hd p q
  have sep : ∀ p ∈ P, ∀ q ∈ Q, p ≠ q ∧ ¬ G.Adj p q ∧ ∀ c, ¬ (G.Adj p c ∧ G.Adj c q) := fun p hp q hq => by
    refine ⟨fun e => dj p hp (e ▸ hq), fun r => ?_, fun c r => ?_⟩
    · rcases (clP p hp).2 q r with t | t
      · exact dj q t hq
      · exact aQ (t ▸ hq)
    · rcases (clP p hp).2 c r.1 with t | t <;> rcases (clQ q hq).2 c r.2.symm with s | s
      · exact dj c t s
      · exact bP (s ▸ t)
      · exact aQ (t ▸ s)
      · exact ab.ne (t.symm.trans s)
  rw [mem_union]
  constructor
  · rintro ⟨y, h1, h2, h3⟩
    by_contra hw
    push Not at hw
    by_cases wa : w = a
    · subst wa
      by_cases yP : y ∈ P
      · exact h2 (clP y yP).1.symm
      by_cases yQ : y ∈ Q
      · exact h3 b ⟨ab, (clQ y yQ).1.symm⟩
      by_cases yb : y = b
      · exact h2 (yb ▸ ab)
      exact h2 (clR y yP yQ h1 yb).1.symm
    by_cases wb : w = b
    · subst wb
      by_cases yP : y ∈ P
      · exact h3 a ⟨ab.symm, (clP y yP).1.symm⟩
      by_cases yQ : y ∈ Q
      · exact h2 (clQ y yQ).1.symm
      by_cases ya : y = a
      · exact h2 (ya ▸ ab.symm)
      exact h2 (clR y yP yQ ya h1).2.symm
    have r := clR w hw.1 hw.2 wa wb
    by_cases yP : y ∈ P
    · exact h3 a ⟨r.1, (clP y yP).1.symm⟩
    by_cases yQ : y ∈ Q
    · exact h3 b ⟨r.2, (clQ y yQ).1.symm⟩
    by_cases ya : y = a
    · exact h2 (ya ▸ r.1)
    by_cases yb : y = b
    · exact h2 (yb ▸ r.2)
    exact h3 a ⟨r.1, (clR y yP yQ ya yb).1.symm⟩
  · rintro (h | h)
    · have := sep w h q0 hq0
      exact ⟨q0, this.1.symm, this.2.1, this.2.2⟩
    · have := sep p0 hp0 w h
      exact ⟨p0, this.1, fun q => this.2.1 q.symm, fun c q => this.2.2 c ⟨q.2.symm, q.1.symm⟩⟩

/-- the smaller root is an eigenvalue of a balanced double broom -/
theorem broom_eig {k : ℕ} {a b : V} {P Q : Finset V} (B : IsBroom G k a b P Q) {f : ℝ}
    (hf : f ^ 2 - (Fintype.card V - k + 1) * f + (Fintype.card V - 2 * k) = 0) :
    ∃ y : V → ℝ, y ≠ 0 ∧ ∑ w, y w = 0 ∧ ∀ w, f * y w = lap G y w := by
  obtain ⟨hk, hP, hQ, hd, aP, aQ, bP, bQ, ab, clP, clQ, clR⟩ := B
  obtain ⟨p0, hp0⟩ := card_pos.mp (show 0 < #P by omega)
  have dj : ∀ z, z ∈ P → z ∉ Q := fun z p q => Finset.disjoint_left.mp hd p q
  have nab := ab.ne
  let y : V → ℝ := fun w => (if w ∈ P then 1 else 0) - (if w ∈ Q then 1 else 0) + (if w = a then 1 - f else 0) - (if w = b then 1 - f else 0)
  have yP : ∀ w ∈ P, y w = 1 := fun w h => by
    have h1 : w ≠ a := fun e => aP (e ▸ h)
    have h2 : w ≠ b := fun e => bP (e ▸ h)
    simp [y, h, dj w h, h1, h2]
  have yQ : ∀ w ∈ Q, y w = -1 := fun w h => by
    have h1 : w ≠ a := fun e => aQ (e ▸ h)
    have h2 : w ≠ b := fun e => bQ (e ▸ h)
    have h3 : w ∉ P := fun q => dj w q h
    simp [y, h, h3, h1, h2]
  have ya : y a = 1 - f := by simp [y, aP, aQ, nab]
  have yb : y b = -(1 - f) := by simp [y, bP, bQ, nab.symm]
  have yR : ∀ w, w ∉ P → w ∉ Q → w ≠ a → w ≠ b → y w = 0 := fun w h1 h2 h3 h4 => by simp [y, h1, h2, h3, h4]
  have cP : ∑ w, (if w ∈ P then (1 : ℝ) else 0) = k := by simp [hP]
  have cQ : ∑ w, (if w ∈ Q then (1 : ℝ) else 0) = k := by simp [hQ]
  have c1 : ∀ c : V, ∑ w, (if w = c then (1 : ℝ) else 0) = 1 := fun c => by simp
  have cV : ∑ w : V, (1 : ℝ) = Fintype.card V := by simp
  refine ⟨y, fun h => ?_, ?_, fun w => ?_⟩
  · have := congrFun h p0; rw [yP p0 hp0] at this; norm_num at this
  · simp only [y, sum_add_distrib, sum_sub_distrib, cP, cQ, sum_ite_eq', mem_univ, if_true]; ring
  by_cases wP : w ∈ P
  · rw [yP w wP, lap, sum_eq_single a]
    · rw [if_pos (clP w wP).1, yP w wP, ya]; ring
    · intro z _ hz; split_ifs with q
      · rw [yP w wP, yP z (((clP w wP).2 z q).resolve_right hz), sub_self]
      · rfl
    · simp
  by_cases wQ : w ∈ Q
  · rw [yQ w wQ, lap, sum_eq_single b]
    · rw [if_pos (clQ w wQ).1, yQ w wQ, yb]; ring
    · intro z _ hz; split_ifs with q
      · rw [yQ w wQ, yQ z (((clQ w wQ).2 z q).resolve_right hz), sub_self]
      · rfl
    · simp
  by_cases wa : w = a
  · subst wa
    have : ∀ z, (if G.Adj w z then y w - y z else 0) = (1 - f) * (1 - (if z ∈ P then 1 else 0) - (if z ∈ Q then 1 else 0) - (if z = w then 1 else 0) - (if z = b then 1 else 0))
        + (-f) * (if z ∈ P then 1 else 0) + 2 * (1 - f) * (if z = b then 1 else 0) := fun z => by
      rw [ya]
      by_cases zP : z ∈ P
      · have h1 : z ≠ w := fun e => aP (e ▸ zP)
        have h2 : z ≠ b := fun e => bP (e ▸ zP)
        rw [if_pos (clP z zP).1.symm, yP z zP]; simp [zP, dj z zP, h1, h2]
      by_cases zQ : z ∈ Q
      · have h1 : z ≠ w := fun e => aQ (e ▸ zQ)
        have h2 : z ≠ b := fun e => bQ (e ▸ zQ)
        have : ¬ G.Adj w z := fun q => by
          rcases (clQ z zQ).2 w q.symm with s | s
          · exact aQ s
          · exact nab s
        simp [zP, zQ, h1, h2, this]
      by_cases za : z = w
      · subst za; simp [zP, zQ, nab]
      by_cases zb : z = b
      · subst zb; rw [if_pos ab, yb]; simp [zP, zQ, za]; ring
      rw [if_pos (clR z zP zQ za zb).1.symm, yR z zP zQ za zb]; simp [zP, zQ, za, zb]
    rw [lap, sum_congr rfl fun z _ => this z, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, cP, cQ, c1, c1, cV, ya]
    linear_combination (-1) * hf
  by_cases wb : w = b
  · subst wb
    have : ∀ z, (if G.Adj w z then y w - y z else 0) = (-(1 - f)) * (1 - (if z ∈ P then 1 else 0) - (if z ∈ Q then 1 else 0) - (if z = a then 1 else 0) - (if z = w then 1 else 0))
        + f * (if z ∈ Q then 1 else 0) + (-2) * (1 - f) * (if z = a then 1 else 0) := fun z => by
      rw [yb]
      by_cases zQ : z ∈ Q
      · have h1 : z ≠ a := fun e => aQ (e ▸ zQ)
        have h2 : z ≠ w := fun e => bQ (e ▸ zQ)
        have h3 : z ∉ P := fun q => dj z q zQ
        rw [if_pos (clQ z zQ).1.symm, yQ z zQ]; simp [zQ, h3, h1, h2]
      by_cases zP : z ∈ P
      · have h1 : z ≠ a := fun e => aP (e ▸ zP)
        have h2 : z ≠ w := fun e => bP (e ▸ zP)
        have : ¬ G.Adj w z := fun q => by
          rcases (clP z zP).2 w q.symm with s | s
          · exact bP s
          · exact nab s.symm
        simp [zP, zQ, h1, h2, this]
      by_cases za : z = a
      · subst za; rw [if_pos ab.symm, ya]; simp [zP, zQ, nab]; ring
      by_cases zb : z = w
      · subst zb; simp [zP, zQ, za]
      rw [if_pos (clR z zP zQ za zb).2.symm, yR z zP zQ za zb]; simp [zP, zQ, za, zb]
    rw [lap, sum_congr rfl fun z _ => this z, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, cP, cQ, c1, c1, cV, yb]
    linear_combination hf
  · have r := clR w wP wQ wa wb
    have : ∀ z, (if G.Adj w z then y w - y z else 0) = (-(1 - f)) * (if z = a then 1 else 0) + (1 - f) * (if z = b then 1 else 0) := fun z => by
      rw [yR w wP wQ wa wb]
      by_cases za : z = a
      · subst za; rw [if_pos r.1, ya]; simp [nab]
      by_cases zb : z = b
      · subst zb; rw [if_pos r.2, yb]; simp [za]
      by_cases zP : z ∈ P
      · have : ¬ G.Adj w z := fun q => by
          rcases (clP z zP).2 w q.symm with s | s
          · exact wP s
          · exact wa s
        simp [za, zb, this]
      by_cases zQ : z ∈ Q
      · have : ¬ G.Adj w z := fun q => by
          rcases (clQ z zQ).2 w q.symm with s | s
          · exact wQ s
          · exact wb s
        simp [za, zb, this]
      rw [yR z zP zQ za zb]; simp [za, zb]
    rw [lap, sum_congr rfl fun z _ => this z, sum_add_distrib, ← mul_sum, ← mul_sum, c1, c1, yR w wP wQ wa wb]; ring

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
    · have key := (AlgConn.main hl0 hl1 he hs hx).1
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

namespace Arxiv.«2201.04225»

open SimpleGraph

/-- **Theorem 2** (the case of equality): for a connected graph with at least one vertex of eccentricity at least 3,
the lower bound is attained exactly by the balanced double brooms, and then the far vertices are `P ∪ Q`. -/
theorem equality_iff {n : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Connected) (hD : (farVertices G).Nonempty) :
    algebraicConnectivity G = lowerBound n ((farVertices G).ncard / 2 : ℝ) ↔
      ∃ (k : ℕ) (a b : Fin n) (P Q : Finset (Fin n)), AlgConn.IsBroom G k a b P Q ∧ farVertices G = P ∪ Q := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (univ.filter fun w => AlgConn.Far G w).card := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (univ.filter fun w => ¬ AlgConn.Far G w).card := ⟨_, rfl⟩
  have hF : farVertices G = ((univ.filter fun w => AlgConn.Far G w : Finset (Fin n)) : Set (Fin n)) := by
    ext w; simp [farVertices, AlgConn.far_iff]
  have hcard : ((farVertices G).ncard : ℝ) = d := by rw [hF, Set.ncard_coe_finset, hd]
  have hsum : d + m = n := by
    rw [hd, hm]; exact_mod_cast (card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun w => AlgConn.Far G w)).trans (by simp)
  have hd1 : 0 < d := by
    obtain ⟨w, hw⟩ := hD
    rw [hd]; exact_mod_cast card_pos.mpr ⟨w, by rw [hF] at hw; exact_mod_cast hw⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hn' : (n : ℝ) = d + m := hsum.symm
  have hn : 2 ≤ n := by
    obtain ⟨w, hw⟩ := hD
    obtain ⟨y, hy, -⟩ := (AlgConn.far_iff (G := G) w).mpr hw
    have := w.2; have := y.2
    have : w.val ≠ y.val := fun e => hy (Fin.ext e.symm)
    omega
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt ((n - d / 2 + 1) ^ 2 - 4 * (n - 2 * (d / 2))) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = (n - d / 2 + 1) ^ 2 - 4 * (n - 2 * (d / 2)) := by
    rw [hr, Real.sq_sqrt]; nlinarith [sq_nonneg ((n : ℝ) - d / 2 - 1)]
  have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  obtain ⟨f, hf⟩ : ∃ f, f = lowerBound n (d / 2) := ⟨_, rfl⟩
  have hfr : f = ((n - d / 2 + 1) - r) / 2 := by rw [hf, lowerBound, hr]
  have hroot : f ^ 2 - (n - d / 2 + 1) * f + (n - 2 * (d / 2)) = 0 := by rw [hfr]; linear_combination hr2 / 4
  rw [hcard, ← hf]
  have hbdd : BddBelow {r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧
      r = ((1 / 2) * ∑ u, ∑ v, if G.Adj u v then (x u - x v) ^ 2 else 0) / ∑ v, (x v) ^ 2} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, -, -, rfl⟩
    exact div_nonneg (AlgConn.Q_nonneg x) (sum_nonneg fun _ _ => sq_nonneg _)
  have hpos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < ∑ w, y w ^ 2 := fun y hy => by
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hy
    have hw : y w ≠ 0 := hw
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨w, mem_univ w, by positivity⟩
  -- an eigenvector gives an upper bound
  have hup : ∀ (y : Fin n → ℝ) (l : ℝ), y ≠ 0 → ∑ w, y w = 0 → (∀ w, l * y w = AlgConn.lap G y w) → algebraicConnectivity G ≤ l := by
    intro y l hy hs he
    refine csInf_le hbdd ⟨y, hy, hs, ?_⟩
    rw [eq_div_iff (hpos y hy).ne']
    have := AlgConn.sum_lap_mul (G := G) y y
    rw [mul_sum]
    calc ∑ w, l * y w ^ 2 = ∑ w, AlgConn.lap G y w * y w := sum_congr rfl fun w _ => by rw [← he w]; ring
      _ = _ := by rw [this]; congr 1; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
  constructor
  · intro hl
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi : i₁ ≠ i₀ := by simp [i₀, i₁]
    let x₁ : Fin n → ℝ := fun i => (if i = i₀ then 1 else 0) - (if i = i₁ then 1 else 0)
    have h1 : x₁ ≠ 0 := fun h => by
      have := congrFun h i₀
      simp [x₁, hi.symm] at this
    have h1s : ∑ w, x₁ w = 0 := by simp [x₁, sum_sub_distrib]
    obtain ⟨x, l, hl0, hx, hs, he, hmin⟩ := AlgConn.exists_min (G := G) h1 h1s
    have hle : l = f := by
      rw [← hl]
      refine le_antisymm (le_csInf ⟨_, x₁, h1, h1s, rfl⟩ ?_) (hup x l hx hs he)
      rintro r ⟨y, hy, hys, rfl⟩
      rw [le_div_iff₀ (hpos y hy)]
      exact hmin y hys
    have hlt : l < 1 := by
      rw [hle, hfr]
      have : (n - d / 2 - 1 : ℝ) < r := by
        by_contra hcon; push Not at hcon
        nlinarith
      linarith
    have hlp : 0 < l := by
      refine lt_of_le_of_ne hl0 fun e => ?_
      rw [← e] at he
      -- a harmonic function on a connected graph is constant
      have q : ∑ w, ∑ z, (if G.Adj w z then (x w - x z) * (x w - x z) else 0) = 0 := by
        have a := AlgConn.sum_lap_mul (G := G) x x
        have b : ∑ w, AlgConn.lap G x w * x w = 0 := sum_eq_zero fun w _ => by rw [← he w]; ring
        rw [b] at a
        linarith
      have nn : ∀ w z, 0 ≤ (if G.Adj w z then (x w - x z) * (x w - x z) else 0) := fun w z => by
        split_ifs
        · exact mul_self_nonneg _
        · exact le_rfl
      have hadj : ∀ a b, G.Adj a b → x a = x b := by
        intro a b hab
        have q1 := (sum_eq_zero_iff_of_nonneg fun w _ => sum_nonneg fun z _ => nn w z).mp q a (mem_univ a)
        have q2 := (sum_eq_zero_iff_of_nonneg fun z _ => nn a z).mp q1 b (mem_univ b)
        simp only [hab, ite_true] at q2
        exact sub_eq_zero.mp (mul_self_eq_zero.mp q2)
      have hwalk : ∀ a b, G.Walk a b → x a = x b := fun a b p => by
        induction p with
        | nil => rfl
        | cons q _ ih => exact (hadj _ _ q).trans ih
      have hcon : ∀ z, x z = x i₀ := fun z => by obtain ⟨p⟩ := hc.preconnected z i₀; exact hwalk _ _ p
      rw [sum_congr rfl fun w _ => hcon w] at hs
      have hn0 : (n : ℝ) ≠ 0 := by have : n ≠ 0 := by omega
                                   exact_mod_cast this
      have : x i₀ = 0 := by simpa [hn0] using hs
      exact hx (funext fun z => (hcon z).trans this)
    have key := (AlgConn.main hl0 hlt he hs hx).2
    rw [← hm, ← hd] at key
    obtain ⟨x', u, v, k1, k2, k3, k4, k5⟩ := key (by rw [← hle] at hroot; rw [hn'] at hroot; linear_combination hroot) hd1 hlp
    obtain ⟨a, b, k, hB⟩ := AlgConn.broom_of_eq hlp hlt k1 k2 k3 k4 k5
    refine ⟨k, a, b, _, _, hB, ?_⟩
    rw [hF]; ext w
    have := AlgConn.far_broom hB w
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    rw [this]; simp only [Finset.mem_coe, Finset.mem_union]
  · rintro ⟨k, a, b, P, Q, hB, hPQ⟩
    have hdk : d = 2 * k := by
      have h1 : (farVertices G).ncard = 2 * k := by
        rw [hPQ, Set.ncard_coe_finset, card_union_of_disjoint hB.2.2.2.1, hB.2.1, hB.2.2.1]; ring
      rw [← hcard, h1]; push_cast; ring
    obtain ⟨y, y1, y2, y3⟩ := AlgConn.broom_eig hB (f := f) (by rw [Fintype.card_fin]; rw [hdk] at hroot; linear_combination hroot)
    refine le_antisymm (hup y f y1 y2 y3) ?_
    have := algebraic_connectivity_lower_bound hn G
    rwa [hcard, ← hf] at this

end Arxiv.«2201.04225»

#print axioms Arxiv.«2201.04225».equality_iff
