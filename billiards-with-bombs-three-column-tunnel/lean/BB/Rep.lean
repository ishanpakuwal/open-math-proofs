import BB.Conc
import BB.Per

/-! The concrete simulation computes the model. -/

namespace BB

/-- `c` represents `s`: same ball state, and the erased walls are exactly the set bits. -/
def Rep (B : Box) (c : CSt) (s : St) : Prop :=
  c.x = s.x ∧ c.y = s.y ∧ c.dx = s.dx ∧ c.dy = s.dy ∧ c.ph = s.ph ∧ ∀ u, s.E u = mem B c.b u

lemma wall_eq {B : Box} {c : CSt} {s : St} (h : Rep B c s) : c.wall = nextWall s := by
  obtain ⟨hx, hy, hdx, hdy, hph, -⟩ := h
  simp [CSt.wall, nextWall, hx, hy, hdx, hdy, hph]

private lemma key (A A' C C' h : ℤ) (hC : 0 ≤ C) (hC' : C < h) (hD : 0 ≤ C') (hD' : C' < h)
    (e : A * h + C = A' * h + C') : A = A' ∧ C = C' := by
  rcases lt_trichotomy A A' with hl | rfl | hg
  · exfalso; nlinarith
  · exact ⟨rfl, by linarith⟩
  · exfalso; nlinarith

lemma idx_inj (B : Box) (u v : Wall) (hu : inBox B u = true) (hv : inBox B v = true)
    (h : idx B u = idx B v) : u = v := by
  obtain ⟨vu, xu, yu⟩ := u; obtain ⟨vv, xv, yv⟩ := v
  simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at hu hv
  obtain ⟨⟨⟨hu1, hu2⟩, hu3⟩, hu4⟩ := hu
  obtain ⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩ := hv
  have p1 : 0 ≤ (xu - B.x0) * (B.h : ℤ) := mul_nonneg (by linarith) (by positivity)
  have p2 : 0 ≤ (xv - B.x0) * (B.h : ℤ) := mul_nonneg (by linarith) (by positivity)
  have n1 : 0 ≤ idxZ B ⟨vu, xu, yu⟩ := by
    simp only [idxZ]; split_ifs <;> omega
  have n2 : 0 ≤ idxZ B ⟨vv, xv, yv⟩ := by
    simp only [idxZ]; split_ifs <;> omega
  have hz : idxZ B ⟨vu, xu, yu⟩ = idxZ B ⟨vv, xv, yv⟩ := by
    simp only [idx] at h; omega
  simp only [idxZ] at hz
  have hvv : vu = vv := by cases vu <;> cases vv <;> simp at hz ⊢ <;> omega
  subst hvv
  have hz' : (xu - B.x0) * (B.h : ℤ) + (yu - B.y0) = (xv - B.x0) * B.h + (yv - B.y0) := by
    split_ifs at hz <;> omega
  obtain ⟨k1, k2⟩ := key _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) hz'
  simp only [Wall.mk.injEq, true_and]; constructor <;> linarith

lemma mem_set (B : Box) (b : ℕ) (w : Wall) (hw : inBox B w = true) (u : Wall) :
    mem B (b ||| 2 ^ idx B w) u = (mem B b u || decide (u = w)) := by
  unfold mem
  rw [Nat.testBit_lor, Nat.testBit_two_pow]
  by_cases hu : u = w
  · subst hu; simp [hw]
  · simp only [hu, decide_false, Bool.or_false]
    cases hb : inBox B u
    · simp
    · have : ¬ idx B w = idx B u := fun e => hu (idx_inj B u w hb hw e.symm)
      simp [this]

lemma cstep_rep {B : Box} {c c' : CSt} {s : St} (h : Rep B c s) (hc : cstep B c = some c') :
    Rep B c' (step s) := by
  have hw := wall_eq h
  obtain ⟨hx, hy, hdx, hdy, hph, hE⟩ := h
  unfold cstep at hc
  split_ifs at hc with hin hm hp hp <;> simp only [Option.some.injEq] at hc <;> subst hc <;>
    unfold step
  · have : s.E (nextWall s) = true := by rw [hE, ← hw]; exact hm
    simp only [this, ite_true, ← hph, hp]
    exact ⟨by simp [hx, hdx], by simp [hy], by simp [hdx], by simp [hdy], by simp [hph], hE⟩
  · have : s.E (nextWall s) = true := by rw [hE, ← hw]; exact hm
    simp only [this, ite_true, ← hph, hp, if_false]
    exact ⟨by simp [hx], by simp [hy, hdy], by simp [hdx], by simp [hdy], by simp [hph], hE⟩
  · have : s.E (nextWall s) = false := by rw [hE, ← hw]; simpa using hm
    simp only [this, Bool.false_eq_true, ite_false, ← hph, hp, ite_true]
    refine ⟨by simp [hx], by simp [hy], by simp [hdx], by simp [hdy], by simp [hph], ?_⟩
    intro u; simp only [upd, hE, ← hw]; rw [mem_set B c.b c.wall hin u]
  · have : s.E (nextWall s) = false := by rw [hE, ← hw]; simpa using hm
    simp only [this, Bool.false_eq_true, ite_false, ← hph, hp]
    refine ⟨by simp [hx], by simp [hy], by simp [hdx], by simp [hdy], by simp [hph], ?_⟩
    intro u; simp only [upd, hE, ← hw]; rw [mem_set B c.b c.wall hin u]

lemma crun_rep {B : Box} (n : ℕ) : ∀ {c c' : CSt} {s : St}, Rep B c s → crun B n c = some c' →
    Rep B c' (run n s) := by
  induction n with
  | zero => intro c c' s h hc; simp [crun] at hc; subst hc; simpa [run] using h
  | succ n ih =>
    intro c c' s h hc
    simp only [crun] at hc
    split at hc
    · rename_i c1 h1; exact ih (cstep_rep h h1) hc
    · simp at hc

/-- Walls met by the concrete run. -/
def cencs (B : Box) : ℕ → CSt → List Wall
  | 0, _ => []
  | n + 1, c => match cstep B c with
    | some c' => c.wall :: cencs B n c'
    | none => []

lemma cencs_eq {B : Box} (n : ℕ) : ∀ {c c' : CSt} {s : St}, Rep B c s → crun B n c = some c' →
    encs n s = cencs B n c := by
  induction n with
  | zero => intro c c' s _ _; simp [encs, cencs]
  | succ n ih =>
    intro c c' s h hc
    simp only [crun] at hc
    split at hc
    · rename_i c1 h1
      simp only [encs, cencs, h1, wall_eq h]
      rw [ih (cstep_rep h h1) hc]
    · simp at hc

lemma E_out {B : Box} {c : CSt} {s : St} (h : Rep B c s) (u : Wall) (hu : inBox B u = false) :
    s.E u = false := by
  rw [h.2.2.2.2.2]; simp [mem, hu]

lemma start_rep (B : Box) (p : ℕ) : Rep B ⟨0, 0, true, true, p, 0⟩ (start p) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun u => ?_⟩
  simp [start, mem]

lemma trans_of_rep {B : Box} {c c' : CSt} {s s' : St} {a b : ℤ} (h : Rep B c s) (h' : Rep B c' s')
    (e : c'.x = c.x + a ∧ c'.y = c.y + b ∧ c'.dx = c.dx ∧ c'.dy = c.dy ∧ c'.ph = c.ph) :
    Trans s s' a b := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h; obtain ⟨b1, b2, b3, b4, b5, -⟩ := h'
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  exact ⟨by rw [← a1, ← b1, e1], by rw [← a2, ← b2, e2], by rw [← a3, ← b3, e3],
    by rw [← a4, ← b4, e4], by rw [← a5, ← b5, e5]⟩

lemma collides_rep {B : Box} {c : CSt} {s : St} (h : Rep B c s) :
    collides s = !mem B c.b c.wall := by
  unfold collides; rw [← wall_eq h, h.2.2.2.2.2]

end BB
