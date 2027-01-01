import BB.Model

/-! Translation invariance and the periodicity criterion. -/

namespace BB

/-- `s'` is `s` moved by `(a, b)` (ignoring erased walls). -/
def Trans (s s' : St) (a b : ℤ) : Prop :=
  s'.x = s.x + a ∧ s'.y = s.y + b ∧ s'.dx = s.dx ∧ s'.dy = s.dy ∧ s'.ph = s.ph

@[simp] lemma Wall.sh_sh (w : Wall) (a b c d : ℤ) : (w.sh a b).sh c d = w.sh (a + c) (b + d) := by
  simp [Wall.sh, add_assoc]

@[simp] lemma Wall.sh_zero (w : Wall) : w.sh 0 0 = w := by simp [Wall.sh]

lemma Wall.sh_inj {u v : Wall} {a b : ℤ} : u.sh a b = v.sh a b ↔ u = v := by
  obtain ⟨_, _, _⟩ := u; obtain ⟨_, _, _⟩ := v; simp [Wall.sh]

lemma nextWall_trans {s s' : St} {a b : ℤ} (h : Trans s s' a b) :
    nextWall s' = (nextWall s).sh a b := by
  obtain ⟨hx, hy, hdx, hdy, hph⟩ := h
  unfold nextWall; rw [hx, hy, hdx, hdy, hph]
  split_ifs <;> simp [Wall.sh] <;> ring

lemma step_mono (s : St) (u : Wall) (h : s.E u = true) : (step s).E u = true := by
  unfold step; split_ifs <;> simp [upd, h]

lemma run_mono (n : ℕ) : ∀ (s : St) (u : Wall), s.E u = true → (run n s).E u = true := by
  induction n with
  | zero => intro s u h; simpa [run] using h
  | succ n ih => intro s u h; exact ih _ _ (step_mono s u h)

lemma run_add (m n : ℕ) : ∀ s : St, run (m + n) s = run n (run m s) := by
  induction m with
  | zero => intro s; simp [run]
  | succ m ih => intro s; rw [Nat.succ_add]; simp only [run]; exact ih _

lemma encs_add (m n : ℕ) : ∀ s : St, encs (m + n) s = encs m s ++ encs n (run m s) := by
  induction m with
  | zero => intro s; simp [encs, run]
  | succ m ih => intro s; rw [Nat.succ_add]; simp only [encs, run, List.cons_append]; rw [ih]

lemma encs_prefix {m K : ℕ} (h : m ≤ K) (s : St) {w : Wall} (hw : w ∈ encs m s) :
    w ∈ encs K s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [encs_add]; exact List.mem_append_left _ hw

lemma nextWall_mem {m K : ℕ} (h : m < K) (s : St) : nextWall (run m s) ∈ encs K s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show m + k + 1 = m + (k + 1) by ring, encs_add]
  exact List.mem_append_right _ (by simp [encs])

private lemma bool_aux (a b : Bool) (h : a = true → b = true) : (a || (b && !a)) = b := by
  cases a <;> cases b <;> simp_all

/-- One encounter commutes with translation, provided the wall met has the same status. -/
lemma step_trans {s s' : St} {a b : ℤ} (h : Trans s s' a b)
    (hw : s'.E ((nextWall s).sh a b) = s.E (nextWall s)) :
    Trans (step s) (step s') a b ∧
      ∀ u, (step s').E (u.sh a b) = (s'.E (u.sh a b) || ((step s).E u && !s.E u)) := by
  have hn := nextWall_trans h
  obtain ⟨hx, hy, hdx, hdy, hph⟩ := h
  have hw' : s'.E (nextWall s') = s.E (nextWall s) := by rw [hn, hw]
  cases hE : s.E (nextWall s) with
  | true =>
    have hE' : s'.E (nextWall s') = true := by rw [hw', hE]
    unfold step; simp only [hE, hE', ite_true]; rw [hph]
    split_ifs
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [hx, hy, hdx, hdy, hph] <;> ring
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [hx, hy, hdx, hdy, hph] <;> ring
  | false =>
    have hE' : s'.E (nextWall s') = false := by rw [hw', hE]
    unfold step; simp only [hE, hE', Bool.false_eq_true, ite_false]; rw [hph]
    have key : ∀ u, upd s'.E (nextWall s') (u.sh a b) =
        (s'.E (u.sh a b) || (upd s.E (nextWall s) u && !s.E u)) := by
      intro u
      simp only [upd, hn, decide_eq_decide, Wall.sh_inj]
      by_cases hu : u = nextWall s
      · subst hu; simp [hE]
      · simp [hu]
    split_ifs
    · exact ⟨⟨by simp [hx], by simp [hy], by simp [hdx], by simp [hdy], by simp [hph]⟩, key⟩
    · exact ⟨⟨by simp [hx], by simp [hy], by simp [hdx], by simp [hdy], by simp [hph]⟩, key⟩

/-- `K` encounters commute with translation, provided every wall met has the same status. -/
lemma replicate {a b : ℤ} (K : ℕ) : ∀ (s s' : St), Trans s s' a b →
    (∀ w ∈ encs K s, s'.E (w.sh a b) = s.E w) →
    Trans (run K s) (run K s') a b ∧
      ∀ u, (run K s').E (u.sh a b) = (s'.E (u.sh a b) || ((run K s).E u && !s.E u)) := by
  induction K with
  | zero =>
    intro s s' h _; exact ⟨h, fun u => by simp [run]⟩
  | succ K ih =>
    intro s s' h hU
    have hw : s'.E ((nextWall s).sh a b) = s.E (nextWall s) := hU _ (by simp [encs])
    obtain ⟨h1, hE1⟩ := step_trans h hw
    have hU1 : ∀ w ∈ encs K (step s), (step s').E (w.sh a b) = (step s).E w := by
      intro w hwm
      rw [hE1, hU w (by simp [encs, hwm])]
      exact bool_aux _ _ (step_mono s w)
    obtain ⟨h2, hE2⟩ := ih _ _ h1 hU1
    refine ⟨h2, fun u => ?_⟩
    simp only [run]
    rw [hE2, hE1]
    have m1 := step_mono s u
    have m2 := run_mono K (step s) u
    cases h0 : s.E u <;> cases h1' : (step s).E u <;> cases h2' : (run K (step s)).E u <;>
      simp_all

/-- **Periodicity criterion.** If after `K` encounters the state is the start state moved by
`(a, b)`, and the erased walls agree along the rays `w + r(a,b)` through the walls `w` met in
that period, then the same holds after `nK` encounters, for every `n`. -/
theorem periodic (s0 : St) (K : ℕ) (a b : ℤ) (htr : Trans s0 (run K s0) a b)
    (hC : ∀ w ∈ encs K s0, ∀ r : ℕ,
      (run K s0).E (w.sh ((r + 1) * a) ((r + 1) * b)) = s0.E (w.sh (r * a) (r * b))) :
    ∀ n : ℕ, Trans s0 (run (n * K) s0) (n * a) (n * b) ∧
      ∀ w ∈ encs K s0, ∀ r : ℕ,
        (run (n * K) s0).E (w.sh ((r + n) * a) ((r + n) * b)) = s0.E (w.sh (r * a) (r * b)) := by
  intro n
  induction n with
  | zero => exact ⟨⟨by simp [run], by simp [run], by simp [run], by simp [run], by simp [run]⟩,
      fun w _ r => by simp [run]⟩
  | succ n ih =>
    obtain ⟨htn, hEn⟩ := ih
    have hU : ∀ w ∈ encs K s0, (run (n * K) s0).E (w.sh (n * a) (n * b)) = s0.E w := by
      intro w hw; simpa using hEn w hw 0
    obtain ⟨h2, hE2⟩ := replicate K s0 (run (n * K) s0) htn hU
    have hrun : run ((n + 1) * K) s0 = run K (run (n * K) s0) := by
      rw [show (n + 1) * K = n * K + K by ring, run_add]
    rw [hrun]
    refine ⟨?_, ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := htr; obtain ⟨b1, b2, b3, b4, b5⟩ := h2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [b1, a1]; push_cast; ring
      · rw [b2, a2]; push_cast; ring
      · rw [b3, a3]
      · rw [b4, a4]
      · rw [b5, a5]
    · intro w hw r
      have e1 : w.sh ((r + ↑(n + 1)) * a) ((r + ↑(n + 1)) * b) =
          (w.sh ((r + 1) * a) ((r + 1) * b)).sh (n * a) (n * b) := by
        simp only [Wall.sh_sh]; push_cast; congr 1 <;> ring
      have e2 : w.sh ((↑(r + 1) + n) * a) ((↑(r + 1) + n) * b) =
          (w.sh ((r + 1) * a) ((r + 1) * b)).sh (n * a) (n * b) := by
        simp only [Wall.sh_sh]; push_cast; congr 1 <;> ring
      have hn1 := hEn w hw (r + 1)
      rw [e2] at hn1
      have e3 : w.sh (↑(r + 1) * a) (↑(r + 1) * b) = w.sh ((r + 1) * a) ((r + 1) * b) := by
        push_cast; rfl
      rw [e3] at hn1
      rw [e1, hE2, hn1, bool_aux _ _ (run_mono K s0 _), ← hC w hw r]

/-- Consequence: the motion from `s0` repeats with period `K` and displacement `(a, b)`: at every
time the state `K` encounters later is the current one moved by `(a, b)`, and an encounter is a
collision exactly when the encounter `K` steps later is. -/
theorem traj (s0 : St) (K : ℕ) (hK : 0 < K) (a b : ℤ) (htr : Trans s0 (run K s0) a b)
    (hC : ∀ w ∈ encs K s0, ∀ r : ℕ,
      (run K s0).E (w.sh ((r + 1) * a) ((r + 1) * b)) = s0.E (w.sh (r * a) (r * b))) (t : ℕ) :
    Trans (run t s0) (run (t + K) s0) a b ∧ collides (run (t + K) s0) = collides (run t s0) := by
  have P := periodic s0 K a b htr hC
  -- both times are translates of `run m s0`
  have gen : ∀ n m, m < K → Trans (run m s0) (run m (run (n * K) s0)) (n * a) (n * b) ∧
      collides (run m (run (n * K) s0)) = collides (run m s0) := by
    intro n m hm
    obtain ⟨htn, hEn⟩ := P n
    have hU : ∀ w ∈ encs m s0, (run (n * K) s0).E (w.sh (n * a) (n * b)) = s0.E w := by
      intro w hw; simpa using hEn w (encs_prefix hm.le s0 hw) 0
    obtain ⟨h2, hE2⟩ := replicate m s0 (run (n * K) s0) htn hU
    refine ⟨h2, ?_⟩
    unfold collides
    rw [nextWall_trans h2, hE2]
    have hv := hEn _ (nextWall_mem hm s0) 0
    simp only [CharP.cast_eq_zero, zero_add, Wall.sh_zero, zero_mul] at hv
    rw [hv, bool_aux _ _ (run_mono m s0 _)]
  obtain ⟨n, m, hm, rfl⟩ : ∃ n m, m < K ∧ t = n * K + m :=
    ⟨t / K, t % K, Nat.mod_lt _ hK, (Nat.div_add_mod' t K).symm⟩
  have e1 : run (n * K + m) s0 = run m (run (n * K) s0) := run_add _ _ _
  have e2 : run (n * K + m + K) s0 = run m (run ((n + 1) * K) s0) := by
    rw [show n * K + m + K = (n + 1) * K + m by ring, run_add]
  rw [e1, e2]
  obtain ⟨g1, c1⟩ := gen n m hm
  obtain ⟨g2, c2⟩ := gen (n + 1) m hm
  refine ⟨?_, by rw [c1, c2]⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := g1; obtain ⟨b1, b2, b3, b4, b5⟩ := g2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [b1, a1]; push_cast; ring
  · rw [b2, a2]; push_cast; ring
  · rw [b3, a3]
  · rw [b4, a4]
  · rw [b5, a5]

end BB
