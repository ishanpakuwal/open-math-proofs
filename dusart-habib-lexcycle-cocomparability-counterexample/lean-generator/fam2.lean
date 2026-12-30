
/-! ## Symmetry, the shift automorphism, ranges of the keys, cocomparability -/

section Extra


lemma ad_symm (x y : Vx) : ad k x y = ad k y x := by
  cases x <;> cases y <;> simp only [ad, decide_eq_decide] <;> omega

lemma ad_irrefl (x : Vx) : ad k x x = false := by
  cases x <;> simp [ad]

/-- The shift `X_i ↦ X_{i+1}` (indices mod `k`). -/
def sh : Vx → Vx
  | A i => A (nx k i)
  | B i => B (nx k i)
  | C i => C (nx k i)
  | D i => D (nx k i)
  | f => f
  | g => g

def shp : Vx → Vx
  | A i => A (pr k i)
  | B i => B (pr k i)
  | C i => C (pr k i)
  | D i => D (pr k i)
  | f => f
  | g => g

lemma val_sh (hk : 3 ≤ k) (x : Vx) (hx : Val k x) : Val k (sh k x) := by
  cases x <;> simp only [Val, sh] at hx ⊢ <;> (try trivial) <;> addspecs <;> omega

lemma val_shp (hk : 3 ≤ k) (x : Vx) (hx : Val k x) : Val k (shp k x) := by
  cases x <;> simp only [Val, shp] at hx ⊢ <;> (try trivial) <;> addspecs <;> omega

lemma sh_shp (hk : 3 ≤ k) (x : Vx) (hx : Val k x) : sh k (shp k x) = x := by
  cases x <;> simp only [Val, sh, shp, Vx.A.injEq, Vx.B.injEq, Vx.C.injEq, Vx.D.injEq] at hx ⊢ <;>
    addspecs <;> omega

set_option maxHeartbeats 0 in
lemma ad_sh (hk : 3 ≤ k) (x y : Vx) (hx : Val k x) (hy : Val k y) :
    ad k (sh k x) (sh k y) = ad k x y := by
  cases x <;> cases y <;> simp only [Val, ad, sh, decide_eq_decide] at hx hy ⊢ <;> addspecs <;> omega

/-- The certificate is invariant under the shift. -/
theorem KB_sh (hk : 3 ≤ k) (ks kt : Vx → ℤ) (H : KB k ks kt) :
    KB k (fun x => ks (sh k x)) (fun x => kt (sh k x)) := by
  intro a b ha hb hab
  obtain ⟨h1, h2⟩ := H (sh k a) (sh k b) (val_sh k hk a ha) (val_sh k hk b hb) hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    rw [← ad_sh k hk d b hd hb] at hdb
    rw [← ad_sh k hk d a hd ha] at hda
    obtain ⟨e, he, hke, hea, heb⟩ := h1 (sh k d) (val_sh k hk d hd) hkd hdb hda
    refine ⟨shp k e, val_shp k hk e he, ?_, ?_, ?_⟩
    · simp only [sh_shp k hk e he]; exact hke
    · rw [← ad_sh k hk _ a (val_shp k hk e he) ha, sh_shp k hk e he]; exact hea
    · rw [← ad_sh k hk _ b (val_shp k hk e he) hb, sh_shp k hk e he]; exact heb
  · intro hall
    apply h2
    intro d hd hkd
    have := hall (shp k d) (val_shp k hk d hd) (by simp only [sh_shp k hk d hd]; exact hkd)
    rwa [← ad_sh k hk _ a (val_shp k hk d hd) ha, ← ad_sh k hk _ b (val_shp k hk d hd) hb,
      sh_shp k hk d hd] at this

theorem KB_shn (hk : 3 ≤ k) (ks kt : Vx → ℤ) (H : KB k ks kt) :
    ∀ m : ℕ, KB k (fun x => ks ((sh k)^[m] x)) (fun x => kt ((sh k)^[m] x)) := by
  intro m
  induction m with
  | zero => simpa using H
  | succ m ih =>
    have := KB_sh k hk _ _ ih
    simpa only [Function.iterate_succ_apply] using this

lemma val_shn (hk : 3 ≤ k) (m : ℕ) (x : Vx) (hx : Val k x) : Val k ((sh k)^[m] x) := by
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih _ (val_sh k hk x hx)

lemma SSH_eq (x : Vx) : SSH k x = SE k (sh k x) := by
  cases x <;> rfl

/-- Keys are positions `0, …, 4k+1`, and distinct vertices get distinct positions. -/
def GoodV (ks : Vx → ℤ) : Prop :=
  (∀ x, Val k x → 0 ≤ ks x ∧ ks x < 4 * k + 2) ∧ (∀ x y, Val k x → Val k y → ks x = ks y → x = y)

set_option maxHeartbeats 0 in
lemma good_SE (hk : 3 ≤ k) : GoodV k (SE k) := by
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · cases x <;> simp only [Val, SE] at hx ⊢ <;> addspecs <;> omega
  · cases x <;> cases y <;> simp only [Val, SE, Vx.A.injEq, Vx.B.injEq, Vx.C.injEq, Vx.D.injEq,
      reduceCtorEq] at hx hy hxy ⊢ <;> addspecs <;> omega

set_option maxHeartbeats 0 in
lemma good_SO (hk : 3 ≤ k) : GoodV k (SO k) := by
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · cases x <;> simp only [Val, SO] at hx ⊢ <;> addspecs <;> omega
  · cases x <;> cases y <;> simp only [Val, SO, Vx.A.injEq, Vx.B.injEq, Vx.C.injEq, Vx.D.injEq,
      reduceCtorEq] at hx hy hxy ⊢ <;> addspecs <;> omega

set_option maxHeartbeats 0 in
lemma good_RE (hk : 3 ≤ k) : GoodV k (RE k) := by
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · cases x <;> simp only [Val, RE] at hx ⊢ <;> addspecs <;> omega
  · cases x <;> cases y <;> simp only [Val, RE, Vx.A.injEq, Vx.B.injEq, Vx.C.injEq, Vx.D.injEq,
      reduceCtorEq] at hx hy hxy ⊢ <;> addspecs <;> omega

set_option maxHeartbeats 0 in
lemma good_RO (hk : 3 ≤ k) : GoodV k (RO k) := by
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · cases x <;> simp only [Val, RO] at hx ⊢ <;> addspecs <;> omega
  · cases x <;> cases y <;> simp only [Val, RO, Vx.A.injEq, Vx.B.injEq, Vx.C.injEq, Vx.D.injEq,
      reduceCtorEq] at hx hy hxy ⊢ <;> addspecs <;> omega

lemma good_shn (hk : 3 ≤ k) (ks : Vx → ℤ) (h : GoodV k ks) (m : ℕ) :
    GoodV k (fun x => ks ((sh k)^[m] x)) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
    · simp only [Function.iterate_succ_apply]; exact ih.1 _ (val_sh k hk x hx)
    · simp only [Function.iterate_succ_apply] at hxy
      have := ih.2 _ _ (val_sh k hk x hx) (val_sh k hk y hy) hxy
      have e1 := congrArg (shp k) this
      cases x <;> cases y <;> simp only [Val, sh, shp, Vx.A.injEq, Vx.B.injEq, Vx.C.injEq,
        Vx.D.injEq, reduceCtorEq] at hx hy this e1 ⊢ <;> addspecs <;> omega

set_option maxHeartbeats 0 in
/-- `S(1/4)` is an umbrella-free ordering: `f, g, A, B, C, D`. -/
lemma cocomp_SE (hk : 3 ≤ k) (x y z : Vx) (hx : Val k x) (hy : Val k y) (hz : Val k z)
    (h1 : SE k x < SE k y) (h2 : SE k y < SE k z) (h : ad k x z = true) :
    ad k x y = true ∨ ad k y z = true := by
  cases x <;> cases y <;> cases z <;>
    simp only [Val, SE, ad, decide_eq_true_eq, true_or, or_true, not_true_eq_false] at hx hy hz h1 h2 h ⊢ <;>
    (try trivial) <;> addspecs <;> omega

end Extra
