import BB.Rep

/-! A generic computable certificate for "starting location `p` digs the slope-11 tunnel". -/

namespace BB

lemma inBox_left (B : Box) (u : Wall) (h : u.x < B.x0) : inBox B u = false := by
  unfold inBox
  have : ¬ (B.x0 ≤ u.x) := by omega
  simp [this]

lemma inBox_right (B : Box) (u : Wall) (h : B.x0 + B.w ≤ u.x) : inBox B u = false := by
  unfold inBox
  have : ¬ (u.x < B.x0 + B.w) := by omega
  simp [this]

/-- `w + r0 (a, ·)` lies beyond the box in the direction of `a` (hence so do all later points). -/
def outside (B : Box) (a : ℤ) (r0 : ℕ) (w : Wall) : Bool :=
  if a < 0 then decide (w.x + (r0 : ℤ) * a < B.x0) else decide (B.x0 + B.w ≤ w.x + (r0 : ℤ) * a)

def rayOK (B : Box) (b0 b1 : ℕ) (a bb : ℤ) (r0 : ℕ) (w : Wall) : Bool :=
  (List.range r0).all (fun r => mem B b1 (w.sh (((r : ℤ) + 1) * a) (((r : ℤ) + 1) * bb)) ==
    mem B b0 (w.sh ((r : ℤ) * a) ((r : ℤ) * bb))) && outside B a r0 w

def colAt (B : Box) (c : CSt) (o : ℕ) (col : ℤ) : Bool :=
  match crun B o c with
  | some d => !mem B d.b d.wall && decide (d.x = col)
  | none => false

/-- What the kernel checks after the transient, from the concrete state `cT`. -/
def checkTail (B : Box) (cT : CSt) (a b : ℤ) (r0 : ℕ) (o1 o2 o3 o4 : ℕ) (col sg : ℤ) : Bool :=
  match crun B 336 cT with
  | none => false
  | some c1 =>
    decide (c1.x = cT.x + a ∧ c1.y = cT.y + b ∧ c1.dx = cT.dx ∧ c1.dy = cT.dy ∧
      c1.ph = cT.ph) &&
    (cencs B 336 cT).all (rayOK B cT.b c1.b a b r0) &&
    colAt B cT o1 col && colAt B cT o2 (col + 2 * sg) && colAt B cT o3 (col + sg) &&
    colAt B cT o4 col

/-- Everything the kernel checks for one starting location. -/
def checkGen (B : Box) (p T : ℕ) (a b : ℤ) (r0 : ℕ) (o1 o2 o3 o4 : ℕ) (col sg : ℤ) : Bool :=
  decide (a = 2 ∨ a = -2) &&
  match crun B T ⟨0, 0, true, true, p, 0⟩ with
  | none => false
  | some cT => checkTail B cT a b r0 o1 o2 o3 o4 col sg

lemma checkGen_of {B : Box} {p T : ℕ} {a b : ℤ} {r0 o1 o2 o3 o4 : ℕ} {col sg : ℤ} {cT : CSt}
    (ha : a = 2 ∨ a = -2) (hT : crun B T ⟨0, 0, true, true, p, 0⟩ = some cT)
    (ht : checkTail B cT a b r0 o1 o2 o3 o4 col sg = true) :
    checkGen B p T a b r0 o1 o2 o3 o4 col sg = true := by
  simp [checkGen, hT, ht, ha]

lemma colAt_spec {B : Box} {c : CSt} {s : St} (h : Rep B c s) {o : ℕ} {col : ℤ}
    (hc : colAt B c o col = true) : collides (run o s) = true ∧ (run o s).x = col := by
  unfold colAt at hc
  split at hc
  · rename_i d hd
    have hr := crun_rep o h hd
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hc
    refine ⟨?_, ?_⟩
    · rw [collides_rep hr, hc.1]; rfl
    · rw [← hr.1, hc.2]
  · simp at hc

set_option maxRecDepth 100000 in
lemma gen_data {B : Box} {p T : ℕ} {a b : ℤ} {r0 o1 o2 o3 o4 : ℕ} {col sg : ℤ}
    (hc : checkGen B p T a b r0 o1 o2 o3 o4 col sg = true) :
    let S := run T (start p)
    Trans S (run 336 S) a b ∧
    (∀ w ∈ encs 336 S, ∀ r : ℕ,
      (run 336 S).E (w.sh ((r + 1) * a) ((r + 1) * b)) = S.E (w.sh (r * a) (r * b))) ∧
    (collides (run o1 S) = true ∧ (run o1 S).x = col) ∧
    (collides (run o2 S) = true ∧ (run o2 S).x = col + 2 * sg) ∧
    (collides (run o3 S) = true ∧ (run o3 S).x = col + sg) ∧
    (collides (run o4 S) = true ∧ (run o4 S).x = col) := by
  intro S
  unfold checkGen at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨ha, hc⟩ := hc
  split at hc
  · simp at hc
  · rename_i cT hT
    unfold checkTail at hc
    split at hc
    · simp at hc
    · rename_i c1 h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨h1', h2', h3', h4', h5'⟩, hray⟩, k1⟩, k2⟩, k3⟩, k4⟩ := hc
      have r0' : Rep B cT S := crun_rep T (start_rep B p) hT
      have r1 : Rep B c1 (run 336 S) := crun_rep 336 r0' h1
      refine ⟨trans_of_rep r0' r1 ⟨h1', h2', h3', h4', h5'⟩, ?_, colAt_spec r0' k1,
        colAt_spec r0' k2, colAt_spec r0' k3, colAt_spec r0' k4⟩
      intro w hw r
      rw [cencs_eq 336 r0' h1] at hw
      have hw' := hray w hw
      simp only [rayOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hw'
      obtain ⟨hlt, hout⟩ := hw'
      by_cases hr : r < r0
      · rw [r1.2.2.2.2.2, r0'.2.2.2.2.2]; exact hlt r hr
      · have hle : (r0 : ℤ) ≤ r := by exact_mod_cast not_lt.mp hr
        unfold outside at hout
        rcases ha with rfl | rfl
        · simp only [show ¬ ((2 : ℤ) < 0) by norm_num, if_false, decide_eq_true_eq] at hout
          have o1 : inBox B (w.sh ((r + 1) * 2) ((r + 1) * b)) = false := by
            apply inBox_right; simp only [Wall.sh]; linarith
          have o0 : inBox B (w.sh (r * 2) (r * b)) = false := by
            apply inBox_right; simp only [Wall.sh]; linarith
          rw [E_out r1 _ o1, E_out r0' _ o0]
        · simp only [show ((-2 : ℤ) < 0) by norm_num, if_true, decide_eq_true_eq] at hout
          have o1 : inBox B (w.sh ((r + 1) * (-2)) ((r + 1) * b)) = false := by
            apply inBox_left; simp only [Wall.sh]; linarith
          have o0 : inBox B (w.sh (r * (-2)) (r * b)) = false := by
            apply inBox_left; simp only [Wall.sh]; linarith
          rw [E_out r1 _ o1, E_out r0' _ o0]

/-- The conclusion for one starting location `p`: from encounter `T` on, the motion repeats
every 336 encounters moved by `(a, b)`, and in every period `n` the ball erases walls in columns
`c, c + 2σ, c + σ, c` in this order (`c = col + n a`, `σ = ±1` points back along the tunnel). -/
def Tunnel (p T : ℕ) (a b : ℤ) (o1 o2 o3 o4 : ℕ) (col sg : ℤ) : Prop :=
  (∀ t, T ≤ t → Trans (run t (start p)) (run (t + 336) (start p)) a b ∧
      collides (run (t + 336) (start p)) = collides (run t (start p))) ∧
  (∀ n : ℕ, let s := fun t => run t (start p)
    let c : ℤ := col + n * a
    let T' := T + n * 336
    o1 < o2 ∧ o2 < o3 ∧ o3 < o4 ∧
    (collides (s (T' + o1)) = true ∧ (s (T' + o1)).x = c) ∧
    (collides (s (T' + o2)) = true ∧ (s (T' + o2)).x = c + 2 * sg) ∧
    (collides (s (T' + o3)) = true ∧ (s (T' + o3)).x = c + sg) ∧
    (collides (s (T' + o4)) = true ∧ (s (T' + o4)).x = c))

theorem tunnel_of_check {B : Box} {p T : ℕ} {a b : ℤ} {r0 o1 o2 o3 o4 : ℕ} {col sg : ℤ}
    (hc : checkGen B p T a b r0 o1 o2 o3 o4 col sg = true)
    (ho : o1 < o2 ∧ o2 < o3 ∧ o3 < o4) :
    Tunnel p T a b o1 o2 o3 o4 col sg := by
  obtain ⟨htr, hC, k1, k2, k3, k4⟩ := gen_data hc
  set S := run T (start p) with hS
  have iter : ∀ n t : ℕ, Trans (run t S) (run (t + n * 336) S) (n * a) (n * b) ∧
      collides (run (t + n * 336) S) = collides (run t S) := by
    intro n t
    induction n with
    | zero => exact ⟨⟨by simp, by simp, rfl, rfl, rfl⟩, by simp⟩
    | succ n ih =>
      obtain ⟨⟨a1, a2, a3, a4, a5⟩, c1⟩ := ih
      obtain ⟨⟨b1, b2, b3, b4, b5⟩, c2⟩ := traj S 336 (by norm_num) a b htr hC (t + n * 336)
      rw [show t + (n + 1) * 336 = t + n * 336 + 336 by ring]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by rw [c2, c1]⟩
      · rw [b1, a1]; push_cast; ring
      · rw [b2, a2]; push_cast; ring
      · rw [b3, a3]
      · rw [b4, a4]
      · rw [b5, a5]
  refine ⟨fun t ht => ?_, fun n => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have e1 : run (T + k) (start p) = run k S := run_add _ _ _
    have e2 : run (T + k + 336) (start p) = run (k + 336) S := by
      rw [add_assoc]; exact run_add _ _ _
    rw [e1, e2]
    exact traj S 336 (by norm_num) a b htr hC k
  · have gen : ∀ o : ℕ, run (T + n * 336 + o) (start p) = run (o + n * 336) S := by
      intro o; rw [show T + n * 336 + o = T + (o + n * 336) by ring]; exact run_add _ _ _
    intro s c T'
    simp only [s, T', gen]
    obtain ⟨⟨x1, -⟩, d1⟩ := iter n o1
    obtain ⟨⟨x2, -⟩, d2⟩ := iter n o2
    obtain ⟨⟨x3, -⟩, d3⟩ := iter n o3
    obtain ⟨⟨x4, -⟩, d4⟩ := iter n o4
    refine ⟨ho.1, ho.2.1, ho.2.2, ⟨by rw [d1, k1.1], ?_⟩, ⟨by rw [d2, k2.1], ?_⟩,
      ⟨by rw [d3, k3.1], ?_⟩, ⟨by rw [d4, k4.1], ?_⟩⟩
    · rw [x1, k1.2] <;> simp only [c] <;> ring
    · rw [x2, k2.2] <;> simp only [c] <;> ring
    · rw [x3, k3.2] <;> simp only [c] <;> ring
    · rw [x4, k4.2] <;> simp only [c] <;> ring

end BB
