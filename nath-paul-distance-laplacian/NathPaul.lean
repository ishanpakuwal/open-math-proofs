import Mathlib

/-!
# The Nath–Paul conjecture: the top eigenvector of the distance Laplacian of a tree is Fiedler-type monotone
(Nath and Paul 2014; the precise statement is from Bapat, arXiv 1411.0210)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed.
The Lean proof replaces the Perron values of the write-up by the sign of the corresponding quadratic forms.
-/

open Finset

namespace NathPaul

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-! ### Distances in trees -/

section Tree
variable (hT : G.IsTree)
include hT

omit [Fintype V] in
lemma path_dist {u v : V} (p : G.Walk u v) (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq, hq2⟩ := hT.connected.exists_path_of_dist u v
  have := hT.isAcyclic.path_unique ⟨p, hp⟩ ⟨q, hq⟩
  rw [← hq2, congrArg (fun x : G.Path u v => x.1.length) this]

omit [Fintype V] in
/-- distances to the two ends of an edge differ -/
lemma T1 {p w : V} (h : G.Adj p w) (y : V) : G.dist y p ≠ G.dist y w := by
  intro e
  obtain ⟨q, hq, hq2⟩ := hT.connected.exists_path_of_dist y p
  have hw : w ∉ q.support := by
    intro hw
    have h1 : (q.takeUntil w hw).length + (q.dropUntil w hw).length = q.length := by
      rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
    have h2 := G.dist_le (q.takeUntil w hw)
    have h3 : (q.dropUntil w hw).length = 0 := by omega
    exact h.ne' (SimpleGraph.Walk.eq_of_length_eq_zero h3)
  have := path_dist hT (q.concat h) (hq.concat hw h)
  rw [SimpleGraph.Walk.length_concat] at this; omega

omit [Fintype V] in
lemma T1' {p w : V} (h : G.Adj p w) (y : V) : G.dist y p = G.dist y w + 1 ∨ G.dist y w = G.dist y p + 1 := by
  have h1 := T1 hT h y
  have h2 : G.dist p w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
  have h3 := hT.connected.dist_triangle (u := y) (v := p) (w := w); have h4 := hT.connected.dist_triangle (u := y) (v := w) (w := p)
  rw [G.dist_comm (u := w)] at h4; omega

omit [Fintype V] in
/-- the neighbour of `w` closer to `u` is unique -/
lemma T0 {u w a b : V} (ha : G.Adj a w) (hb : G.Adj b w) (h1 : G.dist u w = G.dist u a + 1) (h2 : G.dist u w = G.dist u b + 1) : a = b := by
  have key : ∀ a, G.Adj a w → G.dist u w = G.dist u a + 1 → ∃ p : G.Walk u w, p.IsPath ∧ p.penultimate = a := by
    intro a ha h1
    obtain ⟨q, hq, hq2⟩ := hT.connected.exists_path_of_dist u a
    have hw : w ∉ q.support := fun hw => by
      have := G.dist_le (q.takeUntil w hw); have := q.length_takeUntil_le hw; omega
    exact ⟨q.concat ha, hq.concat hw ha, by simp⟩
  obtain ⟨p, hp, rfl⟩ := key a ha h1; obtain ⟨q, hq, rfl⟩ := key b hb h2
  have := hT.isAcyclic.path_unique ⟨p, hp⟩ ⟨q, hq⟩
  rw [congrArg (fun x : G.Path u w => x.1.penultimate) this]

omit [Fintype V] in
/-- a neighbour closer to `u` exists -/
lemma closer {u w : V} (h : w ≠ u) : ∃ p, G.Adj p w ∧ G.dist u w = G.dist u p + 1 := by
  obtain ⟨q, hq, hq2⟩ := hT.connected.exists_path_of_dist u w
  have h0 : 0 < G.dist u w := hT.connected.pos_dist_of_ne h.symm
  have hn : ¬ q.Nil := by rw [← SimpleGraph.Walk.length_eq_zero_iff]; omega
  have ha := q.adj_penultimate hn
  refine ⟨_, ha, ?_⟩
  have h1 := G.dist_le q.dropLast
  have h2 : q.dropLast.length + 1 = q.length := q.length_dropLast_add_one hn
  rcases T1' hT ha u with h | h <;> omega

/-- `x` lies on the path from `u` to `w` -/
def Anc (G : SimpleGraph V) (u x w : V) : Prop := G.dist u w = G.dist u x + G.dist x w
noncomputable instance (u x w : V) : Decidable (Anc G u x w) := inferInstanceAs (Decidable (_ = _))

omit [Fintype V] in
/-- walking away from `r` across the edge `pq`, and then on to `y` -/
lemma T3 {p q y r : V} (hpq : G.Adj p q) (h1 : G.dist p y = G.dist q y + 1) (h2 : G.dist r q = G.dist r p + 1) : Anc G r q y := by
  obtain ⟨k, hk⟩ : ∃ k, k = G.dist q y := ⟨_, rfl⟩
  induction k generalizing y with
  | zero =>
    have : q = y := (hT.connected.dist_eq_zero_iff).mp hk.symm
    subst this; unfold Anc; simp
  | succ k ih =>
    have hne : y ≠ q := by rintro rfl; simp at hk
    obtain ⟨y', hy', hd⟩ := closer hT hne
    have h3 : G.dist p y ≤ G.dist p y' + 1 := by
      have := hT.connected.dist_triangle (u := p) (v := y') (w := y); rwa [SimpleGraph.dist_eq_one_iff_adj.mpr hy'] at this
    have h4 : G.dist p y' ≤ G.dist q y' + 1 := by
      have := hT.connected.dist_triangle (u := p) (v := q) (w := y'); rw [SimpleGraph.dist_eq_one_iff_adj.mpr hpq] at this; omega
    have h5 := ih (y := y') (by omega) (by omega)
    unfold Anc at h5 ⊢
    rcases T1' hT hy' r with h | h
    · exfalso
      by_cases hq : y' = q
      · subst hq
        have := T0 hT hy'.symm hpq h h2
        subst this; simp at h1
      · obtain ⟨y'', hy'', hd'⟩ := closer hT hq
        have h6 : G.dist r y' = G.dist r y'' + 1 := by
          have := hT.connected.dist_triangle (u := r) (v := q) (w := y'')
          rcases T1' hT hy'' r with h | h <;> omega
        have := T0 hT hy'' hy'.symm h6 h
        subst this; omega
    · omega

omit [Fintype V] in
lemma anc_parent {u x w p : V} (hp : G.Adj p w) (hd : G.dist u w = G.dist u p + 1) : Anc G u x w ↔ x = w ∨ Anc G u x p := by
  constructor
  · intro h
    by_cases hx : x = w
    · exact Or.inl hx
    · right
      obtain ⟨p', hp', hd'⟩ := closer hT (Ne.symm hx)
      have h1 : G.dist u w = G.dist u p' + 1 := by
        have := hT.connected.dist_triangle (u := u) (v := x) (w := p')
        unfold Anc at h
        rcases T1' hT hp' u with h | h <;> omega
      have := T0 hT hp hp' hd h1
      subst this; unfold Anc at h ⊢; omega
  · rintro (rfl | h)
    · unfold Anc; simp
    · unfold Anc at *
      have h1 := hT.connected.dist_triangle (u := u) (v := x) (w := w)
      have h2 := hT.connected.dist_triangle (u := x) (v := p) (w := w)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hp] at h2; omega

omit [Fintype V] in
lemma anc_edge {u p w : V} (hp : G.Adj p w) (hd : G.dist u w = G.dist u p + 1) (y : V) :
    (Anc G u w y ∧ G.dist p y = G.dist w y + 1) ∨ (¬ Anc G u w y ∧ G.dist w y = G.dist p y + 1) := by
  rcases T1' hT hp y with h | h <;> rw [G.dist_comm (u := y) (v := p), G.dist_comm (u := y) (v := w)] at h
  · exact Or.inl ⟨T3 hT hp h hd, h⟩
  · refine Or.inr ⟨fun h1 => ?_, h⟩
    unfold Anc at h1
    have := hT.connected.dist_triangle (u := u) (v := p) (w := y); omega

/-- the distance of two vertices through their common ancestors -/
lemma K (u y w : V) : (G.dist w y : ℤ) = G.dist u w + G.dist u y - 2 * #(univ.filter fun x => x ≠ u ∧ Anc G u x w ∧ Anc G u x y) := by
  obtain ⟨k, hk⟩ : ∃ k, k = G.dist u w := ⟨_, rfl⟩
  induction k generalizing w with
  | zero =>
    have : u = w := (hT.connected.dist_eq_zero_iff).mp hk.symm
    subst this
    have : (univ.filter fun x => x ≠ u ∧ Anc G u x u ∧ Anc G u x y) = ∅ := by
      ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro h1 h2; exfalso; apply h1
      unfold Anc at h2; rw [G.dist_self] at h2; exact ((hT.connected.dist_eq_zero_iff).mp (by omega : G.dist x u = 0))
    rw [this]; simp
  | succ k ih =>
    have hw : w ≠ u := by rintro rfl; simp at hk
    obtain ⟨p, hp, hd⟩ := closer hT hw
    have e := ih p (by omega)
    have hnp : ¬ Anc G u w p := fun h => by unfold Anc at h; omega
    rcases anc_edge hT hp hd y with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (univ.filter fun x => x ≠ u ∧ Anc G u x w ∧ Anc G u x y) = insert w (univ.filter fun x => x ≠ u ∧ Anc G u x p ∧ Anc G u x y) := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, anc_parent hT hp hd]
        constructor
        · rintro ⟨a, b | b, c⟩
          · exact Or.inl b
          · exact Or.inr ⟨a, b, c⟩
        · rintro (rfl | ⟨a, b, c⟩)
          · exact ⟨hw, Or.inl rfl, h1⟩
          · exact ⟨a, Or.inr b, c⟩
      rw [this, card_insert_of_notMem (by simp [hnp])]; push_cast; omega
    · have : (univ.filter fun x => x ≠ u ∧ Anc G u x w ∧ Anc G u x y) = (univ.filter fun x => x ≠ u ∧ Anc G u x p ∧ Anc G u x y) := by
        ext x; simp only [mem_filter, mem_univ, true_and, anc_parent hT hp hd]
        constructor
        · rintro ⟨a, b | b, c⟩
          · exact absurd (b ▸ c) h1
          · exact ⟨a, b, c⟩
        · rintro ⟨a, b, c⟩; exact ⟨a, Or.inr b, c⟩
      rw [this]; omega

omit [Fintype V] in
lemma anc_trans {u c v w : V} (h1 : Anc G u c v) (h2 : Anc G u v w) : Anc G u c w := by
  unfold Anc at *
  have := hT.connected.dist_triangle (u := u) (v := c) (w := w); have := hT.connected.dist_triangle (u := c) (v := v) (w := w); omega

omit [Fintype V] in
/-- children of `u` are ancestors of every ancestor -/
lemma anc_child {u c v w : V} (hc : G.Adj u c) (hv : v ≠ u) (h1 : Anc G u v w) (h2 : Anc G u c w) : Anc G u c v := by
  have hd : G.dist u c = G.dist u u + 1 := by rw [G.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hc]
  rcases anc_edge hT hc hd v with ⟨h, _⟩ | ⟨_, h⟩
  · exact h
  · exfalso
    have h3 := T3 hT (r := w) hc.symm h (by
      unfold Anc at h2; rw [G.dist_comm, G.dist_comm (u := w), h2, SimpleGraph.dist_eq_one_iff_adj.mpr hc, add_comm])
    unfold Anc at h1 h3
    rw [G.dist_comm (u := w), G.dist_comm (u := w) (v := u)] at h3
    exact hv ((hT.connected.dist_eq_zero_iff).mp (by omega : G.dist u v = 0)).symm

omit [Fintype V] in
/-- every vertex other than `u` lies in the branch of a neighbour of `u` -/
lemma exists_branch {u w : V} (h : w ≠ u) : ∃ c, G.Adj u c ∧ Anc G u c w := by
  obtain ⟨c, hc, hd⟩ := closer hT (u := w) h.symm
  exact ⟨c, hc.symm, by unfold Anc; rw [SimpleGraph.dist_eq_one_iff_adj.mpr hc.symm, G.dist_comm, hd, G.dist_comm (u := w)]; ring⟩

omit [Fintype V] in
lemma branch_unique {u c c' w : V} (h : G.Adj u c) (h' : G.Adj u c') (h1 : Anc G u c w) (h2 : Anc G u c' w) : c = c' := by
  unfold Anc at h1 h2
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at h1; rw [SimpleGraph.dist_eq_one_iff_adj.mpr h'] at h2
  exact T0 hT (u := w) h.symm h'.symm (by rw [G.dist_comm, h1, G.dist_comm (u := w)]; ring) (by rw [G.dist_comm, h2, G.dist_comm (u := w)]; ring)

end Tree


/-! ### Quadratic forms -/

/-- transmission -/
noncomputable def tr (G : SimpleGraph V) (i : V) : ℝ := ∑ j, (G.dist i j : ℝ)

/-- the distance Laplacian -/
noncomputable def distLap (G : SimpleGraph V) : Matrix V V ℝ := Matrix.diagonal (tr G) - Matrix.of fun i j => (G.dist i j : ℝ)

/-- sum of `x` over the vertices below `v`, seen from `u` -/
noncomputable def S (G : SimpleGraph V) (u v : V) (x : V → ℝ) : ℝ := ∑ y, if Anc G u v y then x y else 0

/-- the bilinear form belonging to the root `u` -/
noncomputable def bf (G : SimpleGraph V) (lam : ℝ) (u : V) (x y : V → ℝ) : ℝ :=
  ∑ w, (lam - tr G w) * x w * y w - 2 * ∑ v, if v ≠ u then S G u v x * S G u v y else 0

lemma swap_sum (u : V) (z F : V → ℝ) : ∑ w, z w * ∑ v, (if v ≠ u ∧ Anc G u v w then F v else 0) = ∑ v, if v ≠ u then S G u v z * F v else 0 := by
  simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ≠ u
  · rw [if_pos hv, S, sum_mul]; refine sum_congr rfl fun w _ => ?_
    by_cases h : Anc G u v w <;> simp [hv, h]
  · rw [if_neg hv]; exact sum_eq_zero fun w _ => by simp [hv]

lemma dsum (hT : G.IsTree) (u w : V) (x : V → ℝ) (hx : ∑ y, x y = 0) :
    ∑ y, (G.dist w y : ℝ) * x y = ∑ y, (G.dist u y : ℝ) * x y - 2 * ∑ v, if v ≠ u ∧ Anc G u v w then S G u v x else 0 := by
  have h1 : ∀ y, (G.dist w y : ℝ) * x y = G.dist u w * x y + G.dist u y * x y - 2 * ∑ v, if v ≠ u ∧ Anc G u v w then (if Anc G u v y then x y else 0) else 0 := by
    intro y
    have h := K hT u y w
    have h' : (G.dist w y : ℝ) = G.dist u w + G.dist u y - 2 * #(univ.filter fun x => x ≠ u ∧ Anc G u x w ∧ Anc G u x y) := by exact_mod_cast h
    have e : ∑ v, (if v ≠ u ∧ Anc G u v w then (if Anc G u v y then x y else 0) else 0) = #(univ.filter fun x => x ≠ u ∧ Anc G u x w ∧ Anc G u x y) * x y := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun v _ => ?_
      by_cases a : v ≠ u <;> by_cases b : Anc G u v w <;> by_cases c : Anc G u v y <;> simp [a, b, c]
    rw [e, h']; ring
  rw [sum_congr rfl fun y _ => h1 y, sum_sub_distrib, sum_add_distrib, ← mul_sum, hx, mul_zero, zero_add, ← mul_sum, sum_comm]
  congr 2
  refine sum_congr rfl fun v _ => ?_
  split_ifs
  · rfl
  · simp

section Form
variable (hT : G.IsTree) {lam : ℝ} {u : V}

lemma bf_self (hT : G.IsTree) (x : V → ℝ) (hx : ∑ y, x y = 0) :
    bf G lam u x x = lam * ∑ w, x w * x w - ∑ w, x w * (tr G w * x w - ∑ y, (G.dist w y : ℝ) * x y) := by
  have h1 : ∑ w, x w * ∑ y, (G.dist w y : ℝ) * x y = - 2 * ∑ v, if v ≠ u then S G u v x * S G u v x else 0 := by
    rw [← swap_sum]
    rw [sum_congr rfl fun w _ => by rw [dsum hT u w x hx, mul_sub], sum_sub_distrib, ← sum_mul, hx, zero_mul, zero_sub, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun w _ => by ring
  have h2 : ∑ w, x w * (tr G w * x w - ∑ y, (G.dist w y : ℝ) * x y) = ∑ w, tr G w * x w * x w - ∑ w, x w * ∑ y, (G.dist w y : ℝ) * x y := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun w _ => by ring
  rw [h2, h1]; unfold bf
  have h3 : ∑ w, (lam - tr G w) * x w * x w = ∑ w, lam * (x w * x w) - ∑ w, tr G w * x w * x w := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun w _ => by ring
  linarith [mul_sum univ (fun w => x w * x w) lam]

lemma S_add (v : V) (x y : V → ℝ) : S G u v (x + y) = S G u v x + S G u v y := by
  unfold S; rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by split_ifs <;> simp
lemma S_smul (v : V) (a : ℝ) (x : V → ℝ) : S G u v (a • x) = a * S G u v x := by
  unfold S; rw [mul_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> simp

lemma bf_comm (x y : V → ℝ) : bf G lam u x y = bf G lam u y x := by
  unfold bf; congr 1
  · exact sum_congr rfl fun w _ => by ring
  · congr 1; exact sum_congr rfl fun v _ => by split_ifs <;> ring
lemma bf_add (x y z : V → ℝ) : bf G lam u x (y + z) = bf G lam u x y + bf G lam u x z := by
  unfold bf
  have h1 : ∑ w, (lam - tr G w) * x w * (y + z) w = ∑ w, (lam - tr G w) * x w * y w + ∑ w, (lam - tr G w) * x w * z w := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by simp only [Pi.add_apply]; ring
  have h2 : (∑ v, if v ≠ u then S G u v x * S G u v (y + z) else 0) = (∑ v, if v ≠ u then S G u v x * S G u v y else 0) + ∑ v, if v ≠ u then S G u v x * S G u v z else 0 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by rw [S_add]; split_ifs <;> ring
  rw [h1, h2]; ring
lemma bf_smul (a : ℝ) (x y : V → ℝ) : bf G lam u x (a • y) = a * bf G lam u x y := by
  unfold bf
  have h1 : ∑ w, (lam - tr G w) * x w * (a • y) w = a * ∑ w, (lam - tr G w) * x w * y w := by
    rw [mul_sum]; exact sum_congr rfl fun w _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : (∑ v, if v ≠ u then S G u v x * S G u v (a • y) else 0) = a * ∑ v, if v ≠ u then S G u v x * S G u v y else 0 := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => by rw [S_smul]; split_ifs <;> ring
  rw [h1, h2]; ring

/-- `z` lives on the branch of the neighbour `c` of `u` -/
def Supp (G : SimpleGraph V) (u c : V) (z : V → ℝ) : Prop := ∀ w, ¬ Anc G u c w → z w = 0

lemma S_zero (hT : G.IsTree) {c v : V} (hc : G.Adj u c) (hv : v ≠ u) (h : ¬ Anc G u c v) {z : V → ℝ} (hz : Supp G u c z) : S G u v z = 0 := by
  unfold S; refine sum_eq_zero fun w _ => ?_
  split_ifs with h1
  · by_contra h2
    exact h (anc_child hT hc hv h1 (by by_contra h3; exact h2 (hz w h3)))
  · rfl

lemma bf_abs (z : V → ℝ) : bf G lam u (fun w => |z w|) (fun w => |z w|) ≤ bf G lam u z z ∧
    (bf G lam u z z ≤ bf G lam u (fun w => |z w|) (fun w => |z w|) → ∀ v, v ≠ u → |S G u v z| = S G u v fun w => |z w|) := by
  have a : ∀ v, |S G u v z| ≤ S G u v fun w => |z w| := fun v => by
    unfold S; refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun w _ => ?_)); split_ifs <;> simp
  have a0 : ∀ v, S G u v z * S G u v z ≤ S G u v (fun w => |z w|) * S G u v fun w => |z w| := fun v => by
    rw [← abs_mul_abs_self (S G u v z)]; exact mul_self_le_mul_self (abs_nonneg _) (a v)
  have h1 : ∑ w, (lam - tr G w) * |z w| * |z w| = ∑ w, (lam - tr G w) * z w * z w := sum_congr rfl fun w _ => by
    rw [mul_assoc, abs_mul_abs_self, mul_assoc]
  have h2 : ∀ v ∈ (univ : Finset V), (if v ≠ u then S G u v z * S G u v z else 0) ≤ if v ≠ u then S G u v (fun w => |z w|) * S G u v (fun w => |z w|) else 0 := fun v _ => by
    split_ifs; exacts [a0 v, le_rfl]
  have h3 := sum_le_sum h2
  constructor
  · unfold bf; rw [h1]; linarith
  · intro h v hv
    unfold bf at h; rw [h1] at h
    have h4 := (sum_eq_sum_iff_of_le h2).mp (by linarith) v (mem_univ v)
    rw [if_pos hv, if_pos hv, ← abs_mul_abs_self (S G u v z)] at h4
    exact (mul_self_inj (abs_nonneg _) ((abs_nonneg _).trans (a v))).mp h4

/-- the branch of `c` at `u` is heavy: the form is not positive definite on it -/
def Heavy (G : SimpleGraph V) (lam : ℝ) (u c : V) : Prop := ∃ z, Supp G u c z ∧ z ≠ 0 ∧ bf G lam u z z ≤ 0

/-! ### The eigenvector -/

/-- what is used about the eigenvalue and the eigenvector -/
structure Top (G : SimpleGraph V) (lam : ℝ) (f : V → ℝ) : Prop where
  tree : G.IsTree
  psd : ∀ u x, ∑ y, x y = 0 → 0 ≤ bf G lam u x x
  big : ∀ w, tr G w < lam
  ne : f ≠ 0
  sum : ∑ y, f y = 0
  eq : ∀ w, (lam - tr G w) * f w = - ∑ y, (G.dist w y : ℝ) * f y

variable {f : V → ℝ} (H : Top G lam f)
include H

lemma Top.neg : Top G lam (-f) :=
  ⟨H.tree, H.psd, H.big, neg_ne_zero.mpr H.ne, by simp [H.sum], fun w => by simp only [Pi.neg_apply, mul_neg, H.eq, sum_neg_distrib]⟩

lemma Top.step (u w : V) : (lam - tr G w) * f w = (lam - tr G u) * f u + 2 * ∑ v, if v ≠ u ∧ Anc G u v w then S G u v f else 0 := by
  rw [H.eq, H.eq, dsum H.tree u w f H.sum]; ring

lemma Top.pair (u : V) (z : V → ℝ) : bf G lam u z f = (lam - tr G u) * f u * ∑ w, z w := by
  unfold bf
  rw [← swap_sum u z fun v => S G u v f, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun w _ => by linear_combination (z w) * H.step u w

/-- on a light branch the eigenvector has the sign of its value at `u` -/
lemma Top.light {c : V} (hc : G.Adj u c) (hl : ¬ Heavy G lam u c) (h0 : 0 ≤ f u) : ∀ w, Anc G u c w → 0 ≤ f w := by
  have hT := H.tree
  let z : V → ℝ := fun w => if Anc G u c w then max (-f w) 0 else 0
  have zs : Supp G u c z := fun w hw => if_neg hw
  have z0 : ∀ w, 0 ≤ z w := fun w => by simp only [z]; split_ifs; exacts [le_max_right _ _, le_rfl]
  have h1 : 0 ≤ bf G lam u z f := by
    rw [H.pair]; exact mul_nonneg (mul_nonneg (by linarith [H.big u]) h0) (sum_nonneg fun w _ => z0 w)
  have h2 : bf G lam u z (f + z) ≤ 0 := by
    unfold bf
    have e1 : ∑ w, (lam - tr G w) * z w * (f + z) w = 0 := sum_eq_zero fun w _ => by
      simp only [z, Pi.add_apply]
      split_ifs
      · rcases le_total (-f w) 0 with h | h
        · rw [max_eq_right h]; ring
        · rw [max_eq_left h]; ring
      · ring
    rw [e1]
    have e2 : 0 ≤ ∑ v, if v ≠ u then S G u v z * S G u v (f + z) else 0 := sum_nonneg fun v _ => by
      split_ifs with hv
      · by_cases hcv : Anc G u c v
        · refine mul_nonneg (sum_nonneg fun w _ => by split_ifs; exacts [z0 w, le_rfl]) (sum_nonneg fun w _ => ?_)
          split_ifs with hw
          · simp only [z, Pi.add_apply]; rw [if_pos (anc_trans hT hcv hw)]; linarith [le_max_left (-f w) 0]
          · exact le_rfl
        · rw [S_zero hT hc hv hcv zs, zero_mul]
      · exact le_rfl
    linarith
  rw [bf_add] at h2
  have h3 : z = 0 := by by_contra h; exact hl ⟨z, zs, h, by linarith⟩
  intro w hw
  have := congrFun h3 w
  simp only [z, if_pos hw, Pi.zero_apply] at this
  have := le_max_left (-f w) 0; linarith

lemma Top.light_pos {c : V} (hc : G.Adj u c) (hl : ¬ Heavy G lam u c) (h0 : 0 < f u) : ∀ w, Anc G u c w → 0 < f w := by
  have h1 := H.light hc hl h0.le
  intro w hw
  have h2 := H.step u w
  have h3 : 0 ≤ ∑ v, if v ≠ u ∧ Anc G u v w then S G u v f else 0 := sum_nonneg fun v _ => by
    split_ifs with h
    · refine sum_nonneg fun y _ => ?_
      split_ifs with hy
      · exact h1 y (anc_trans H.tree (anc_child H.tree hc h.1 h.2 hw) hy)
      · exact le_rfl
    · exact le_rfl
  have h4 : 0 < (lam - tr G u) * f u := mul_pos (by linarith [H.big u]) h0
  have h5 : 0 < lam - tr G w := by linarith [H.big w]
  by_contra h; push Not at h
  have := mul_nonpos_of_nonneg_of_nonpos h5.le h; linarith

lemma Top.light_zero {c : V} (hc : G.Adj u c) (hl : ¬ Heavy G lam u c) (h0 : f u = 0) : ∀ w, Anc G u c w → f w = 0 := fun w hw => by
  have h1 := H.light hc hl h0.ge w hw
  have h2 := H.neg.light hc hl (by simp [h0]) w hw
  simp only [Pi.neg_apply] at h2; linarith

/-- every vertex has a heavy branch -/
lemma Top.exists_heavy (u : V) : ∃ c, G.Adj u c ∧ Heavy G lam u c := by
  by_contra hn; push Not at hn
  have key : ∀ f, Top G lam f → 0 ≤ f u → False := by
    intro f H h0
    have h1 : ∀ w ∈ (univ : Finset V), 0 ≤ f w := fun w _ => by
      by_cases hw : w = u
      · rw [hw]; exact h0
      · obtain ⟨c, hc, hcw⟩ := exists_branch H.tree hw
        exact H.light hc (hn c hc) h0 w hcw
    exact H.ne (funext fun w => (sum_eq_zero_iff_of_nonneg h1).mp H.sum w (mem_univ w))
  rcases le_total 0 (f u) with h | h
  · exact key f H h
  · exact key (-f) H.neg (by simpa using h)

omit H in
/-- a heavy branch has a nonnegative witness of sum one -/
lemma heavy_wit {c : V} (h : Heavy G lam u c) : ∃ z, Supp G u c z ∧ (∀ w, 0 ≤ z w) ∧ ∑ w, z w = 1 ∧ bf G lam u z z ≤ 0 := by
  obtain ⟨z, h1, h2, h3⟩ := h
  have hs : 0 < ∑ w, |z w| := by
    obtain ⟨w, hw⟩ := Function.ne_iff.mp h2
    exact sum_pos' (fun w _ => abs_nonneg _) ⟨w, mem_univ w, abs_pos.mpr hw⟩
  refine ⟨(∑ w, |z w|)⁻¹ • fun w => |z w|, fun w hw => by simp [h1 w hw], fun w => by simp only [Pi.smul_apply, smul_eq_mul]; positivity, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_sum, inv_mul_cancel₀ hs.ne']
  · rw [bf_smul, bf_comm, bf_smul]
    have := (bf_abs (G := G) (lam := lam) (u := u) z).1
    have h4 : 0 < (∑ w, |z w|)⁻¹ := inv_pos.mpr hs
    exact mul_nonpos_of_nonneg_of_nonpos h4.le (mul_nonpos_of_nonneg_of_nonpos h4.le (this.trans h3))

omit H in
lemma bf_disj (hT : G.IsTree) {c c' : V} (hc : G.Adj u c) (hc' : G.Adj u c') (hne : c ≠ c') {x y : V → ℝ} (hx : Supp G u c x) (hy : Supp G u c' y) : bf G lam u x y = 0 := by
  unfold bf
  have e1 : ∑ w, (lam - tr G w) * x w * y w = 0 := sum_eq_zero fun w _ => by
    by_cases h : Anc G u c w
    · rw [hy w fun h' => hne (branch_unique hT hc hc' h h')]; ring
    · rw [hx w h]; ring
  have e2 : (∑ v, if v ≠ u then S G u v x * S G u v y else 0) = 0 := sum_eq_zero fun v _ => by
    split_ifs with hv
    · by_cases h : Anc G u c v
      · rw [S_zero hT hc' hv (fun h' => hne (branch_unique hT hc hc' h h')) hy, mul_zero]
      · rw [S_zero hT hc hv h hx, zero_mul]
    · rfl
  rw [e1, e2]; ring

omit H in
lemma bf_quad (a : ℝ) (x y : V → ℝ) : bf G lam u (x + a • y) (x + a • y) = bf G lam u x x + 2 * a * bf G lam u x y + a ^ 2 * bf G lam u y y := by
  rw [bf_add, bf_smul, bf_comm _ x, bf_comm _ y, bf_add, bf_add, bf_smul, bf_smul, bf_comm y x]; ring

/-- if `u` has two heavy branches, the form is semidefinite on each of them, with a kernel vector -/
lemma Top.two {c c' : V} (hc : G.Adj u c) (hc' : G.Adj u c') (hne : c ≠ c') (h : Heavy G lam u c) (h' : Heavy G lam u c') :
    (∀ x, Supp G u c x → 0 ≤ bf G lam u x x) ∧ ∃ z, Supp G u c z ∧ ∑ w, z w = 1 ∧ ∀ x, Supp G u c x → bf G lam u z x = 0 := by
  obtain ⟨z, z1, z2, z3, z4⟩ := heavy_wit h; obtain ⟨y, y1, y2, y3, y4⟩ := heavy_wit h'
  have main : ∀ x, Supp G u c x → 0 ≤ bf G lam u x x := by
    intro x hx
    have h1 := H.psd u (x + (-∑ w, x w) • y) (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [sum_add_distrib, ← mul_sum, y3]; ring)
    rw [bf_quad, bf_disj H.tree hc hc' hne hx y1] at h1
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (-∑ w, x w)) y4
    linarith
  refine ⟨main, z, z1, z3, fun x hx => ?_⟩
  have h0 : bf G lam u z z = 0 := le_antisymm z4 (main z z1)
  have h2 : ∀ a : ℝ, 0 ≤ bf G lam u x x + 2 * a * bf G lam u x z := fun a => by
    have := main (x + a • z) (fun w hw => by simp [hx w hw, z1 w hw])
    rwa [bf_quad, h0, mul_zero, add_zero] at this
  rw [bf_comm]
  by_contra hb
  have := h2 (-(bf G lam u x x + 1) / (2 * bf G lam u x z))
  rw [show 2 * (-(bf G lam u x x + 1) / (2 * bf G lam u x z)) * bf G lam u x z = -(bf G lam u x x + 1) by field_simp] at this
  linarith

omit H in
/-- on a branch, `f` may be cut down to the branch -/
lemma bf_cut (hT : G.IsTree) {c : V} (hc : G.Adj u c) {z : V → ℝ} (hz : Supp G u c z) (f : V → ℝ) :
    bf G lam u z f = bf G lam u z (fun w => if Anc G u c w then f w else 0) := by
  unfold bf; congr 1
  · refine sum_congr rfl fun w _ => ?_
    by_cases h : Anc G u c w
    · simp only [if_pos h]
    · rw [hz w h]; ring
  · congr 1; refine sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · by_cases h : Anc G u c v
      · congr 1; unfold S; refine sum_congr rfl fun w _ => ?_
        split_ifs with h1
        · exact (if_pos (anc_trans hT h h1)).symm
        · rfl
      · rw [S_zero hT hc hv h hz]; ring
    · rfl

lemma Top.zero_of_two {c c' : V} (hc : G.Adj u c) (hc' : G.Adj u c') (hne : c ≠ c') (h : Heavy G lam u c) (h' : Heavy G lam u c') : f u = 0 := by
  obtain ⟨_, z, z1, z2, z3⟩ := H.two hc hc' hne h h'
  have e := H.pair u z
  rw [bf_cut H.tree hc z1, z3 _ (fun w hw => if_neg hw), z2, mul_one] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by linarith [H.big u])

/-- three-way alternative on a branch -/
def Sgn (G : SimpleGraph V) (u c : V) (f : V → ℝ) : Prop :=
  (∀ w, Anc G u c w → f w = 0) ∨ (∀ w, Anc G u c w → 0 < f w) ∨ (∀ w, Anc G u c w → f w < 0)

lemma Top.pos_of_nonneg {c : V} (hc : G.Adj u c) (h0 : f u = 0) (h : ∀ w, Anc G u c w → 0 ≤ f w) {a : V} (ha : Anc G u c a) (ha' : f a ≠ 0) :
    ∀ w, Anc G u c w → 0 < f w := by
  intro w hw
  have h2 := H.step u w
  have hcu : c ≠ u := hc.ne'
  have hT := H.tree
  have S0 : ∀ v, v ≠ u → Anc G u v w → 0 ≤ S G u v f := fun v hv hvw => sum_nonneg fun y _ => by
    split_ifs with hy
    · exact h y (anc_trans hT (anc_child hT hc hv hvw hw) hy)
    · exact le_rfl
  have h3 : S G u c f ≤ ∑ v, if v ≠ u ∧ Anc G u v w then S G u v f else 0 := by
    have := single_le_sum (f := fun v => if v ≠ u ∧ Anc G u v w then S G u v f else 0) (s := univ) (fun v _ => by
      split_ifs with h; exacts [S0 v h.1 h.2, le_rfl]) (mem_univ c)
    simpa [hcu, hw] using this
  have h4 : 0 < S G u c f := by
    refine sum_pos' (fun y _ => by split_ifs with hy; exacts [h y hy, le_rfl]) ⟨a, mem_univ a, ?_⟩
    rw [if_pos ha]; exact lt_of_le_of_ne (h a ha) (Ne.symm ha')
  rw [h0, mul_zero, zero_add] at h2
  have h5 : 0 < lam - tr G w := by linarith [H.big w]
  by_contra hn; push Not at hn
  have := mul_nonpos_of_nonneg_of_nonpos h5.le hn; linarith

lemma Top.sgn_of_nonneg {c : V} (hc : G.Adj u c) (h0 : f u = 0) (h : ∀ w, Anc G u c w → 0 ≤ f w) : Sgn G u c f := by
  by_cases h1 : ∀ w, Anc G u c w → f w = 0
  · exact Or.inl h1
  · push Not at h1; obtain ⟨a, ha, ha'⟩ := h1
    exact Or.inr (Or.inl (H.pos_of_nonneg hc h0 h ha ha'))

omit H in
lemma Sgn.neg {c : V} (h : Sgn G u c (-f)) : Sgn G u c f := by
  rcases h with h | h | h
  · exact Or.inl fun w hw => by have := h w hw; simpa using this
  · exact Or.inr (Or.inr fun w hw => by have := h w hw; simp only [Pi.neg_apply] at this; linarith)
  · exact Or.inr (Or.inl fun w hw => by have := h w hw; simp only [Pi.neg_apply] at this; linarith)

lemma Top.sgn_of_two {c c' : V} (hc : G.Adj u c) (hc' : G.Adj u c') (hne : c ≠ c') (h : Heavy G lam u c) (h' : Heavy G lam u c') : Sgn G u c f := by
  have h0 := H.zero_of_two hc hc' hne h h'
  have hT := H.tree
  obtain ⟨hp, -⟩ := H.two hc hc' hne h h'
  let x : V → ℝ := fun w => if Anc G u c w then f w else 0
  have xs : Supp G u c x := fun w hw => if_neg hw
  have e : bf G lam u x x = 0 := by
    have := H.pair u x
    rw [bf_cut hT hc xs, h0] at this; simpa using this
  have h1 := (bf_abs (G := G) (lam := lam) (u := u) x).2 (by rw [e]; exact hp _ fun w hw => by simp [xs w hw]) c hc.ne'
  have s1 : S G u c x = ∑ w, x w := sum_congr rfl fun w _ => by by_cases hw : Anc G u c w <;> simp [x, hw]
  have s2 : S G u c (fun w => |x w|) = ∑ w, |x w| := sum_congr rfl fun w _ => by by_cases hw : Anc G u c w <;> simp [x, hw]
  rw [s1, s2] at h1
  rcases le_total 0 (∑ w, x w) with hs | hs
  · rw [abs_of_nonneg hs] at h1
    refine H.sgn_of_nonneg hc h0 fun w hw => ?_
    have := (sum_eq_sum_iff_of_le (fun w _ => le_abs_self (x w))).mp h1 w (mem_univ w)
    rw [show f w = x w from (if_pos hw).symm, this]; exact abs_nonneg _
  · rw [abs_of_nonpos hs, ← sum_neg_distrib] at h1
    refine Sgn.neg (H.neg.sgn_of_nonneg hc (by simp [h0]) fun w hw => ?_)
    have := (sum_eq_sum_iff_of_le (fun w _ => neg_le_abs (x w))).mp h1 w (mem_univ w)
    rw [Pi.neg_apply, show f w = x w from (if_pos hw).symm, this]; exact abs_nonneg _

/-! ### Monotonicity -/

omit H in
lemma tr_edge (hT : G.IsTree) {p w : V} (hp : G.Adj p w) (hd : G.dist u w = G.dist u p + 1) :
    tr G p - tr G w = 2 * #(univ.filter fun y => Anc G u w y) - Fintype.card V := by
  unfold tr
  rw [← sum_sub_distrib]
  have : ∀ y ∈ (univ : Finset V), (G.dist p y : ℝ) - G.dist w y = 2 * (if Anc G u w y then 1 else 0) - 1 := fun y _ => by
    rcases anc_edge hT hp hd y with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, if_pos h1]; push_cast; ring
    · rw [h2, if_neg h1]; push_cast; ring
  rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, sum_boole]; simp

lemma Top.edge {p w : V} (hp : G.Adj p w) (hd : G.dist u w = G.dist u p + 1) : (lam - tr G w) * f w = (lam - tr G p) * f p + 2 * S G u w f := by
  have hT := H.tree
  have hw : w ≠ u := by rintro rfl; simp at hd
  have hnp : ¬ Anc G u w p := fun h => by unfold Anc at h; omega
  rw [H.step u w, H.step u p]
  have : (∑ v, if v ≠ u ∧ Anc G u v w then S G u v f else 0) = (∑ v, if v ≠ u ∧ Anc G u v p then S G u v f else 0) + ∑ v, if v = w then S G u v f else 0 := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => ?_
    simp only [anc_parent hT hp hd]
    by_cases h : v = w
    · subst h; simp [hw, hnp]
    · simp [h]
  rw [this, sum_ite_eq' univ w, if_pos (mem_univ w)]; ring

/-- away from `u` the values grow, wherever they are positive -/
lemma Top.mono {p w : V} (hp : G.Adj p w) (hd : G.dist u w = G.dist u p + 1) (hpos : ∀ y, Anc G u w y → 0 < f y) : f p < f w := by
  have hT := H.tree
  obtain ⟨k, hk⟩ : ∃ k, k = #(univ.filter fun y => Anc G u w y) := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing p w with
  | _ k ih =>
    have hww : Anc G u w w := by unfold Anc; simp
    have grow : ∀ m y, G.dist w y = m → Anc G u w y → f w ≤ f y := by
      intro m
      induction m with
      | zero => intro y h _; rw [(hT.connected.dist_eq_zero_iff).mp h]
      | succ m ihm =>
        intro y h hy
        have hyw : y ≠ w := by rintro rfl; simp at h
        have hyu : y ≠ u := by rintro rfl; unfold Anc at hy; rw [G.dist_self] at hy; omega
        obtain ⟨q, hq, hqd⟩ := closer hT hyu
        have h1 := ((anc_parent hT hq hqd).mp hy).resolve_left (Ne.symm hyw)
        have h2 : G.dist w q = m := by unfold Anc at h1 hy; omega
        refine (ihm q h2 h1).trans (ih _ ?_ hq hqd (fun z hz => hpos z (anc_trans hT hy hz)) rfl).le
        rw [hk]
        refine card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact anc_trans hT hy hz
        · have := hs (mem_filter.mpr ⟨mem_univ w, hww⟩)
          have := (mem_filter.mp this).2
          unfold Anc at this hy; omega
    have e := H.edge hp hd
    have t := tr_edge hT hp hd
    have s : #(univ.filter fun y => Anc G u w y) * f w ≤ S G u w f := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      exact sum_le_sum fun y _ => by split_ifs with h; exacts [grow _ y rfl h, le_rfl]
    have hn : 0 < (Fintype.card V : ℝ) * f w := mul_pos (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩) (hpos w hww)
    have key : (lam - tr G p) * (f w - f p) > 0 := by
      have : (lam - tr G p) * (f w - f p) = 2 * S G u w f - (tr G p - tr G w) * f w := by linear_combination e
      rw [this, t]; nlinarith
    have := (mul_pos_iff_of_pos_left (by linarith [H.big p] : 0 < lam - tr G p)).mp key
    linarith

end Form

/-! ### Paths -/

section Paths
variable (hT : G.IsTree)
include hT

omit [Fintype V] in
lemma path_chain {u v : V} (p : G.Walk u v) (hp : p.IsPath) : p.support.IsChain fun a b => G.Adj a b ∧ G.dist u b = G.dist u a + 1 := by
  have hd : ∀ i, i ≤ p.length → G.dist u (p.getVert i) = i := fun i hi => by
    rw [← path_dist hT (p.take i) (hp.take i), SimpleGraph.Walk.take_length]; omega
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [SimpleGraph.Walk.length_support] at hi
  rw [SimpleGraph.Walk.support_getElem_eq_getVert, SimpleGraph.Walk.support_getElem_eq_getVert]
  exact ⟨p.adj_getVert_succ (by omega), by rw [hd _ (by omega), hd _ (by omega)]⟩

omit [Fintype V] in
lemma anc_of_mem {u v w : V} (p : G.Walk u v) (hp : p.IsPath) (h : w ∈ p.support) : Anc G u w v := by
  unfold Anc
  rw [← path_dist hT p hp, ← path_dist hT _ (hp.takeUntil h), ← path_dist hT _ (hp.dropUntil h), ← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]

omit [Fintype V] in
lemma mem_of_anc {u v w : V} (p : G.Walk u v) (hp : p.IsPath) (h : Anc G u w v) : w ∈ p.support := by
  obtain ⟨a, ha⟩ := hT.connected.exists_walk_length_eq_dist u w
  obtain ⟨b, hb⟩ := hT.connected.exists_walk_length_eq_dist w v
  have h1 : (a.append b).IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_append, ha, hb]; exact h.symm)
  have := hT.isAcyclic.path_unique ⟨p, hp⟩ ⟨_, h1⟩
  rw [congrArg (fun x : G.Path u v => x.1.support) this]
  simp only [SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl a.end_mem_support

omit [Fintype V] in
lemma anc_flip {u v : V} (h : G.Adj u v) (y : V) : Anc G u v y ↔ ¬ Anc G v u y := by
  have h1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
  have h2 : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
  unfold Anc; rw [h1, h2]
  rcases T1' hT h y with h | h <;> rw [G.dist_comm (u := y), G.dist_comm (u := y)] at h <;> omega

end Paths

/-! ### The theorem -/

/-- Case (i) of the conjecture -/
def CaseI (G : SimpleGraph V) (f : V → ℝ) : Prop :=
  (∀ v, f v ≠ 0) ∧ ∃ u₁ u₂, G.Adj u₁ u₂ ∧ 0 < f u₁ ∧ f u₂ < 0 ∧
    (∀ a b, G.Adj a b → 0 < f a → f b < 0 → a = u₁ ∧ b = u₂) ∧
    (∀ v (p : G.Walk u₁ v), p.IsPath → u₂ ∉ p.support → (p.support.map f).IsChain (· < ·)) ∧
    (∀ v (p : G.Walk u₂ v), p.IsPath → u₁ ∉ p.support → (p.support.map f).IsChain (· > ·))

/-- Case (ii) of the conjecture -/
def CaseII (G : SimpleGraph V) (f : V → ℝ) : Prop :=
  ∃ u, f u = 0 ∧ (∃ a, G.Adj u a ∧ f a ≠ 0) ∧ (∀ v a, f v = 0 → G.Adj v a → f a ≠ 0 → v = u) ∧
    ∀ v (p : G.Walk u v), p.IsPath →
      (p.support.map f).IsChain (· < ·) ∨ (p.support.map f).IsChain (· > ·) ∨ ∀ w ∈ p.support, f w = 0

variable {lam : ℝ} {f : V → ℝ}

lemma Top.chain (H : Top G lam f) {u v : V} (p : G.Walk u v) (hp : p.IsPath) (h : ∀ w ∈ p.support, w ≠ u → ∀ y, Anc G u w y → 0 < f y) :
    (p.support.map f).IsChain (· < ·) := by
  rw [List.isChain_map]
  refine List.IsChain.imp_of_mem_imp ?_ (path_chain H.tree p hp)
  rintro a b ha hb ⟨h1, h2⟩
  exact H.mono h1 h2 (h b hb (by rintro rfl; simp at h2))

lemma chain_neg {l : List V} (h : (l.map (-f)).IsChain (· < ·)) : (l.map f).IsChain (· > ·) := by
  rw [List.isChain_map] at h ⊢
  exact h.imp fun a b h => by simpa using h

lemma Top.caseII (H : Top G lam f) {u : V} (h0 : f u = 0) (h : ∀ c, G.Adj u c → Sgn G u c f) : CaseII G f := by
  have hT := H.tree
  refine ⟨u, h0, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := Function.ne_iff.mp H.ne
    have hwu : w ≠ u := by rintro rfl; exact hw h0
    obtain ⟨c, hc, hcw⟩ := exists_branch hT hwu
    have hcc : Anc G u c c := by unfold Anc; simp
    refine ⟨c, hc, ?_⟩
    rcases h c hc with h | h | h
    · exact absurd (h w hcw) hw
    · exact (h c hcc).ne'
    · exact (h c hcc).ne
  · intro v a hv hva ha
    by_contra hvu
    obtain ⟨c, hc, hcv⟩ := exists_branch hT hvu
    have hz : ∀ w, Anc G u c w → f w = 0 := by
      rcases h c hc with h | h | h
      · exact h
      · exact absurd hv (h v hcv).ne'
      · exact absurd hv (h v hcv).ne
    apply ha
    rcases T1' hT hva u with h1 | h1
    · by_cases hau : a = u
      · rw [hau, h0]
      · rcases (anc_parent hT hva.symm h1).mp hcv with rfl | h2
        · exfalso; rw [SimpleGraph.dist_eq_one_iff_adj.mpr hc] at h1
          exact hau ((hT.connected.dist_eq_zero_iff).mp (by omega : G.dist u a = 0)).symm
        · exact hz a h2
    · exact hz a ((anc_parent hT hva h1).mpr (Or.inr hcv))
  · intro v p hp
    by_cases hvu : v = u
    · subst hvu
      right; right; intro w hw
      have := anc_of_mem hT p hp hw
      unfold Anc at this; rw [G.dist_self] at this
      rw [← (hT.connected.dist_eq_zero_iff).mp (by omega : G.dist v w = 0), h0]
    · obtain ⟨c, hc, hcv⟩ := exists_branch hT hvu
      have hm : ∀ w ∈ p.support, w ≠ u → ∀ y, Anc G u w y → Anc G u c y := fun w hw hwu y hy =>
        anc_trans hT (anc_child hT hc hwu (anc_of_mem hT p hp hw) hcv) hy
      rcases h c hc with h | h | h
      · right; right; intro w hw
        by_cases hwu : w = u
        · rw [hwu, h0]
        · exact h w (hm w hw hwu w (by unfold Anc; simp))
      · left; exact H.chain p hp fun w hw hwu y hy => h y (hm w hw hwu y hy)
      · right; left; exact chain_neg (H.neg.chain p hp fun w hw hwu y hy => by simpa using h y (hm w hw hwu y hy))

lemma Top.caseI (H : Top G lam f) {u v : V} (huv : G.Adj u v) (h1 : ∀ w, ¬ Anc G u v w → 0 < f w) (h2 : ∀ w, Anc G u v w → f w < 0) : CaseI G f := by
  have hT := H.tree
  have d1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv
  have huu : ¬ Anc G u v u := by unfold Anc; rw [G.dist_self, d1]; omega
  have hvv : Anc G u v v := by unfold Anc; simp
  refine ⟨fun w => ?_, u, v, huv, h1 u huu, h2 v hvv, ?_, ?_, ?_⟩
  · by_cases h : Anc G u v w
    · exact (h2 w h).ne
    · exact (h1 w h).ne'
  · intro a b hab ha hb
    have ha' : ¬ Anc G u v a := fun h => by linarith [h2 a h]
    have hb' : Anc G u v b := by by_contra h; linarith [h1 b h]
    rcases T1' hT hab u with h | h
    · exact absurd ((anc_parent hT hab.symm h).mpr (Or.inr hb')) ha'
    · have := ((anc_parent hT hab h).mp hb').resolve_right ha'
      subst this
      exact ⟨T0 hT hab huv h (by rw [G.dist_self, d1]), rfl⟩
  · intro w p hp hn
    refine H.chain p hp fun x hx hxu y hy => h1 y fun h => ?_
    exact hn (mem_of_anc hT p hp (anc_trans hT (anc_child hT huv hxu hy h) (anc_of_mem hT p hp hx)))
  · intro w p hp hn
    refine chain_neg (H.neg.chain p hp fun x hx hxu y hy => ?_)
    have : Anc G u v y := by
      rw [anc_flip hT huv]; intro h
      exact hn (mem_of_anc hT p hp (anc_trans hT (anc_child hT huv.symm hxu hy h) (anc_of_mem hT p hp hx)))
    simpa using h2 y this

lemma Top.side (H : Top G lam f) {u v : V} (hl : ∀ c, G.Adj u c → c ≠ v → ¬ Heavy G lam u c) (huv : G.Adj u v) :
    (0 < f u → ∀ w, ¬ Anc G u v w → 0 < f w) ∧ (f u = 0 → ∀ w, ¬ Anc G u v w → f w = 0) := by
  constructor <;> intro h0 w hw <;> by_cases hwu : w = u
  · rwa [hwu]
  · obtain ⟨c, hc, hcw⟩ := exists_branch H.tree hwu
    exact H.light_pos hc (hl c hc (by rintro rfl; exact hw hcw)) h0 w hcw
  · rwa [hwu]
  · obtain ⟨c, hc, hcw⟩ := exists_branch H.tree hwu
    exact H.light_zero hc (hl c hc (by rintro rfl; exact hw hcw)) h0 w hcw

lemma Top.one_edge (H : Top G lam f) {u v : V} (huv : G.Adj u v) (hu : ∀ c, G.Adj u c → c ≠ v → ¬ Heavy G lam u c)
    (hv : ∀ c, G.Adj v c → c ≠ u → ¬ Heavy G lam v c) (h0 : 0 ≤ f u) : CaseI G f := by
  have hT := H.tree
  have fl := anc_flip hT huv
  obtain ⟨a1, a2⟩ := H.side hu huv
  obtain ⟨b1, b2⟩ := H.side hv huv.symm
  obtain ⟨-, b4⟩ := H.neg.side hv huv.symm
  obtain ⟨b3, -⟩ := H.neg.side hv huv.symm
  have contra : (∀ w, 0 ≤ f w) → False := fun h => H.ne (funext fun w => (sum_eq_zero_iff_of_nonneg fun w _ => h w).mp H.sum w (mem_univ w))
  have contra' : (∀ w, f w ≤ 0) → False := fun h => H.neg.ne (funext fun w => (sum_eq_zero_iff_of_nonneg fun w _ => by simpa using h w).mp H.neg.sum w (mem_univ w))
  have A : ∀ w, ¬ Anc G u v w → 0 ≤ f w := fun w hw => by
    rcases h0.lt_or_eq with h | h
    · exact (a1 h w hw).le
    · exact (a2 h.symm w hw).ge
  have B : f v < 0 := by
    by_contra h; push Not at h
    refine contra fun w => ?_
    by_cases hw : Anc G u v w
    · rcases h.lt_or_eq with h | h
      · exact (b1 h w ((fl w).mp hw)).le
      · exact (b2 h.symm w ((fl w).mp hw)).ge
    · exact A w hw
  have C : ∀ w, Anc G u v w → f w < 0 := fun w hw => by simpa using b3 (by simpa using B) w ((fl w).mp hw)
  refine H.caseI huv (a1 ?_) C
  refine lt_of_le_of_ne h0 fun h => contra' fun w => ?_
  by_cases hw : Anc G u v w
  · exact (C w hw).le
  · exact (a2 h.symm w hw).le

lemma caseI_neg (h : CaseI G (-f)) : CaseI G f := by
  obtain ⟨h1, u, v, huv, h2, h3, h4, h5, h6⟩ := h
  simp only [Pi.neg_apply, Left.neg_pos_iff, Left.neg_neg_iff, ne_eq, neg_eq_zero] at h1 h2 h3 h4
  refine ⟨h1, v, u, huv.symm, h3, h2, fun a b hab ha hb => (h4 b a hab.symm hb ha).symm, ?_, fun w p hp hn => chain_neg (h5 w p hp hn)⟩
  intro w p hp hn
  have := chain_neg (f := -(f)) (l := p.support) (by
    have := h6 w p hp hn
    rw [List.isChain_map] at this ⊢
    exact this.imp fun a b h => by simpa using h)
  have := h6 w p hp hn
  rw [List.isChain_map] at this ⊢
  exact this.imp fun a b h => by simpa using h

theorem Top.cases (H : Top G lam f) : CaseI G f ∨ CaseII G f := by
  have hT := H.tree
  by_cases htwo : ∃ u c c', G.Adj u c ∧ G.Adj u c' ∧ c ≠ c' ∧ Heavy G lam u c ∧ Heavy G lam u c'
  · right
    obtain ⟨u, c, c', hc, hc', hne, h, h'⟩ := htwo
    have h0 := H.zero_of_two hc hc' hne h h'
    refine H.caseII h0 fun e he => ?_
    by_cases hh : Heavy G lam u e
    · by_cases hec : e = c
      · subst hec; exact H.sgn_of_two hc hc' hne h h'
      · exact H.sgn_of_two he hc hec hh h
    · exact Or.inl (H.light_zero he hh h0)
  · left
    push Not at htwo
    choose c hc hh using H.exists_heavy
    have honly : ∀ u e, G.Adj u e → e ≠ c u → ¬ Heavy G lam u e := fun u e he hne h => htwo u e (c u) he (hc u) hne h (hh u)
    classical
    obtain ⟨u, -, v, -, huv, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := (univ : Finset V)) (t := G.edgeFinset) (f := fun u => s(u, c u))
      (by have := hT.card_edgeFinset; rw [card_univ]; omega) (fun u _ => by simpa using hc u)
    have h1 : c u = v ∧ c v = u := by
      rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨h, h'⟩
      · exact absurd h huv
      · exact ⟨h', h.symm⟩
    have hadj : G.Adj u v := h1.1 ▸ hc u
    have l1 := honly u; have l2 := honly v
    rw [h1.1] at l1; rw [h1.2] at l2
    rcases le_total 0 (f u) with h | h
    · exact H.one_edge hadj l1 l2 h
    · exact caseI_neg (H.neg.one_edge hadj l1 l2 (by simpa using h))

lemma distLap_mulVec (x : V → ℝ) (w : V) : (distLap G).mulVec x w = tr G w * x w - ∑ y, (G.dist w y : ℝ) * x y := by
  unfold distLap
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]; rfl

lemma distLap_herm : (distLap G).IsHermitian := by
  unfold distLap
  refine (Matrix.isHermitian_diagonal _).sub (Matrix.IsHermitian.ext fun i j => ?_)
  simp [G.dist_comm]

lemma rayleigh (hmax : ∀ μ, Module.End.HasEigenvalue (Matrix.toLin' (distLap G)) μ → μ ≤ lam) (x : V → ℝ) :
    ∑ w, x w * (tr G w * x w - ∑ y, (G.dist w y : ℝ) * x y) ≤ lam * ∑ w, x w * x w := by
  have hA : (lam • (1 : Matrix V V ℝ) - distLap G).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ distLap_herm
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp [Matrix.one_apply, eq_comm]
  have hP : (lam • (1 : Matrix V V ℝ) - distLap G).PosSemidef := by
    rw [hA.posSemidef_iff_eigenvalues_nonneg]
    intro i
    have h1 := hA.mulVec_eigenvectorBasis i
    set v : V → ℝ := (hA.eigenvectorBasis i).ofLp with hv
    have hv0 : v ≠ 0 := by
      intro h
      have := hA.eigenvectorBasis.orthonormal.ne_zero i
      exact this (by ext j; exact congrFun h j)
    have h2 : (distLap G).mulVec v = (lam - hA.eigenvalues i) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      rw [sub_smul, ← h1]; abel
    have := hmax _ (Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply, h2]), hv0⟩)
    simp only [Pi.zero_apply]; linarith
  have := hP.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul] at this
  simp only [dotProduct, star_trivial, distLap_mulVec, smul_eq_mul] at this
  linarith

lemma big_aux (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) (hR : ∀ x : V → ℝ, ∑ w, x w * (tr G w * x w - ∑ y, (G.dist w y : ℝ) * x y) ≤ lam * ∑ w, x w * x w) (w : V) : tr G w < lam := by
  have h := hR fun a => (Fintype.card V : ℝ) * (if a = w then 1 else 0) - 1
  set n : ℝ := (Fintype.card V : ℝ) with hnn
  have hn' : (2 : ℝ) ≤ n := by rw [hnn]; exact_mod_cast hn
  have e1 : ∀ a, ∑ y, (G.dist a y : ℝ) * (n * (if y = w then 1 else 0) - 1) = n * G.dist a w - tr G a := fun a => by
    simp only [mul_sub, sum_sub_distrib, mul_one, tr, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]; ring
  have e2 : ∑ a, (n * (if a = w then 1 else 0) - 1) * (tr G a * (n * (if a = w then 1 else 0) - 1) - ∑ y, (G.dist a y : ℝ) * (n * (if y = w then 1 else 0) - 1)) = n ^ 2 * tr G w := by
    have : ∀ a ∈ (univ : Finset V), (n * (if a = w then 1 else 0) - 1) * (tr G a * (n * (if a = w then 1 else 0) - 1) - ∑ y, (G.dist a y : ℝ) * (n * (if y = w then 1 else 0) - 1)) =
        (if a = w then n * (n - 1) * tr G w else 0) + n * G.dist w a := fun a _ => by
      rw [e1, G.dist_comm (u := w)]
      split_ifs with h
      · subst h; simp; ring
      · ring
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq', if_pos (mem_univ w), ← mul_sum]
    change _ + n * tr G w = _; ring
  have e3 : ∑ a, (n * (if a = w then 1 else 0) - 1) * (n * (if a = w then 1 else 0) - 1) = n * (n - 1) := by
    have : ∀ a ∈ (univ : Finset V), (n * (if a = w then 1 else 0) - 1) * (n * (if a = w then 1 else 0) - 1) = (if a = w then n * (n - 2) else 0) + 1 := fun a _ => by
      split_ifs <;> ring
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq', if_pos (mem_univ w), sum_const, card_univ, nsmul_eq_mul, ← hnn]; ring
  rw [e2, e3] at h
  have ht : 0 < tr G w := by
    obtain ⟨a, ha⟩ := Fintype.exists_ne_of_one_lt_card (by omega) w
    exact sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨a, mem_univ a, by exact_mod_cast hT.connected.pos_dist_of_ne ha.symm⟩
  have h5 : n * tr G w ≤ lam * (n - 1) := by
    have : n * (n * tr G w) ≤ n * (lam * (n - 1)) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  by_contra hc; push Not at hc
  nlinarith

/-- **The Nath–Paul conjecture** (as stated by Bapat): for a tree on at least two vertices, every eigenvector of the
largest eigenvalue of the distance Laplacian satisfies Case (i) or Case (ii). -/
theorem nath_paul (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) (hf : f ≠ 0) (hev : (distLap G).mulVec f = lam • f)
    (hmax : ∀ μ, Module.End.HasEigenvalue (Matrix.toLin' (distLap G)) μ → μ ≤ lam) : CaseI G f ∨ CaseII G f := by
  have hR := rayleigh hmax
  have hb := big_aux hT hn hR
  have he : ∀ w, tr G w * f w - ∑ y, (G.dist w y : ℝ) * f y = lam * f w := fun w => by
    rw [← distLap_mulVec, hev]; rfl
  refine Top.cases (lam := lam) ⟨hT, fun u x hx => by rw [bf_self hT x hx]; linarith [hR x], hb, hf, ?_, fun w => by linarith [he w]⟩
  have h1 : lam * ∑ w, f w = 0 := by
    rw [mul_sum, ← sum_congr rfl fun w _ => he w, sum_sub_distrib, sum_comm, sub_eq_zero]
    refine sum_congr rfl fun w _ => ?_
    unfold tr; rw [sum_mul]; exact sum_congr rfl fun y _ => by rw [G.dist_comm]
  refine (mul_eq_zero.mp h1).resolve_left ?_
  obtain ⟨w⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : 0 ≤ tr G w := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith [hb w]

omit [Fintype V] [DecidableEq V] in
/-- the two cases exclude each other -/
theorem not_both : ¬ (CaseI G f ∧ CaseII G f) := fun ⟨h, ⟨u, h0, _⟩⟩ => h.1 u h0

end NathPaul

#print axioms NathPaul.nath_paul
#print axioms NathPaul.not_both
