import Mathlib
/-! An equational law with 42 operations and 4 variables that is not flexibly stable.
AI-assisted proof (Claude).
Main theorems: `ShortLaw.law_not_flexibly_stable` (all algebraic consequences of the law hold
almost everywhere in the near models) and the same-set version `ShortLaw.law_not_stable`. -/
namespace ShortLaw
/-- Terms in one binary operation with variables in `V`. -/
inductive Term (V : Type) where
  | var : V → Term V
  | op : Term V → Term V → Term V
namespace Term
variable {V : Type}
/-- Evaluation of a term in a set with a binary operation. -/
def eval {α : Type*} (f : α → α → α) (v : V → α) : Term V → α
  | var i => v i
  | op s t => f (s.eval f v) (t.eval f v)
/-- Number of operation symbols. -/
def ops : Term V → ℕ
  | var _ => 0
  | op s t => s.ops + t.ops + 1
/-- Substitution. -/
def subst {W : Type} (σ : V → Term W) : Term V → Term W
  | var i => σ i
  | op s t => op (s.subst σ) (t.subst σ)
theorem eval_subst {W : Type} {α : Type*} (f : α → α → α) (v : W → α) (σ : V → Term W) :
    ∀ t : Term V, (t.subst σ).eval f v = t.eval f (fun i => (σ i).eval f v)
  | var _ => rfl
  | op s t => by simp only [subst, eval, eval_subst f v σ s, eval_subst f v σ t]
end Term
open Term
/-- Variables: `0` is `x`, `1` is `w`, `2` is `y`, `3` is `z`. -/
def T0 : Term (Fin 4) := var 2
def T1 : Term (Fin 4) := op T0 (var 3)
def T2 : Term (Fin 4) := op T1 (var 3)
def T3 : Term (Fin 4) := op T2 (var 3)
def word : List (Term (Fin 4)) := [var 1, var 1, T1, T2, T0, T3, T0, T3, T2, T1, T3, T0, T3, T0, T3, T0, T3, T0]
/-- The right-hand side `((x ◇ w) ◇ w) ◇ T1 ◇ T2 ◇ ...`, bracketed to the left. -/
def rhs : Term (Fin 4) := word.foldl op (var 0)
example : rhs.ops = 42 := by decide
/-- The law `x = rhs`, a single equation in one binary operation and four variables. -/
def Law {α : Type*} (f : α → α → α) : Prop := ∀ v : Fin 4 → α, v 0 = rhs.eval f v
theorem law_proj (α : Type*) : Law (fun x _ : α => x) := fun _ => rfl
/-- The law written out. -/
theorem law_iff {α : Type*} (f : α → α → α) : Law f ↔ ∀ x w y z : α,
    let a := y; let b := f y z; let c := f (f y z) z; let d := f (f (f y z) z) z
    x = f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f x w) w) b) c) a) d) a) d) c) b)
      d) a) d) a) d) a) d) a := by
  constructor
  · intro h x w y z; exact h ![x, w, y, z]
  · intro h v; exact h (v 0) (v 1) (v 2) (v 3)

/-! ### The group identity -/
/-- The word that must be trivial in every exact finite model. -/
def comm {G : Type*} [Group G] (q : Fin 4 → G) : G :=
  ((q 2 * q 1)⁻¹ * (q 3 * q 0) * (q 2 * q 1) * (q 3 * q 0) ^ 2) *
    ((q 3 * q 0) ^ 2 * ((q 2 * q 1)⁻¹ * (q 3 * q 0) * (q 2 * q 1)))⁻¹

theorem comm_eq_one {G : Type*} [Group G] [Finite G] (q : Fin 4 → G) (hq : ∀ k, q k * q k = 1)
    (hR : (q 0 * q 3) ^ 4 * (q 1 * q 2) * (q 3 * q 0) ^ 2 * (q 2 * q 1) = 1) : comm q = 1 := by
  have hi : ∀ k, (q k)⁻¹ = q k := fun k => inv_eq_of_mul_eq_one_left (hq k)
  have hb' : q 0 * q 3 = (q 3 * q 0)⁻¹ := by rw [mul_inv_rev, hi, hi]
  have ha' : q 1 * q 2 = (q 2 * q 1)⁻¹ := by rw [mul_inv_rev, hi, hi]
  unfold comm
  rw [hb', ha'] at hR
  generalize q 3 * q 0 = b at *
  generalize q 2 * q 1 = a at *
  have key : a⁻¹ * b ^ 2 * a = b ^ 4 := by
    rw [inv_pow, mul_assoc, mul_assoc, inv_mul_eq_one] at hR
    rw [mul_assoc]; exact hR.symm
  have hzp : Subgroup.zpowers (b ^ 4) = Subgroup.zpowers (b ^ 2) := by
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le]
      exact ⟨2, by simp only [zpow_ofNat, ← pow_mul]⟩
    · rw [Nat.card_zpowers, Nat.card_zpowers, ← key]
      have : a⁻¹ * b ^ 2 * a = MulAut.conj a⁻¹ (b ^ 2) := by simp
      rw [this, MulEquiv.orderOf_eq]
  obtain ⟨k, hk⟩ : b ^ 2 ∈ Subgroup.zpowers (b ^ 4) := by rw [hzp]; exact Subgroup.mem_zpowers _
  have hk' : b ^ 2 = a⁻¹ * (b ^ 2) ^ k * a := by
    have h7 := conj_zpow (i := k) (a := a⁻¹) (b := b ^ 2)
    rw [inv_inv, key] at h7
    exact hk.symm.trans h7
  have : Commute (a⁻¹ * b * a) (a⁻¹ * (b ^ 2) ^ k * a) := by
    have h8 : Commute b ((b ^ 2) ^ k) := ((Commute.refl b).pow_right 2).zpow_right k
    have := h8.map (MulAut.conj a⁻¹)
    simpa using this
  rw [← hk'] at this
  rw [mul_inv_eq_one]; exact this.eq

/-! ### Semiconjugate permutations -/
section Rel
variable {α β : Type*} (h : α → β)
def Rel (X : Equiv.Perm α) (Y : Equiv.Perm β) : Prop := ∀ x, h (X x) = Y (h x)
theorem Rel.mul {X X' : Equiv.Perm α} {Y Y' : Equiv.Perm β} (r : Rel h X Y) (r' : Rel h X' Y') :
    Rel h (X * X') (Y * Y') := fun x => by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, r, r']
theorem Rel.inv {X : Equiv.Perm α} {Y : Equiv.Perm β} (r : Rel h X Y) : Rel h X⁻¹ Y⁻¹ := fun x => by
  rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, ← r]; simp
theorem Rel.comm {p : Fin 4 → Equiv.Perm α} {q : Fin 4 → Equiv.Perm β} (r : ∀ k, Rel h (p k) (q k)) :
    Rel h (comm p) (comm q) := by
  have fa := (r 2).mul h (r 1)
  have fb := (r 3).mul h (r 0)
  have fX := ((fa.inv h).mul h fb).mul h fa
  have fY : Rel h ((p 3 * p 0) ^ 2) ((q 3 * q 0) ^ 2) := by
    rw [pow_two, pow_two]; exact fb.mul h fb
  exact (fX.mul h fY).mul h ((fY.mul h fX).inv h)
end Rel

/-- If all `Q k` have the same square `ζ` and the long relation gives `ζ⁻¹`, then `comm Q` is a
power of `ζ`. -/
theorem comm_mem {G : Type*} [Group G] [Finite G] (Q : Fin 4 → G)
    (hR : ∀ k, (Q 0 * Q 3) ^ 4 * (Q 1 * Q 2) * (Q 3 * Q 0) ^ 2 * (Q 2 * Q 1) * (Q k * Q k) = 1) :
    comm Q ∈ Subgroup.zpowers (Q 0 * Q 0) := by
  have hz : ∀ k, Q k * Q k = Q 0 * Q 0 := fun k => mul_left_cancel ((hR k).trans (hR 0).symm)
  have hc : ∀ k, Q k ∈ Subgroup.centralizer {Q 0 * Q 0} := fun k => by
    rw [Subgroup.mem_centralizer_singleton_iff, ← hz k]
    exact (Commute.refl _).mul_right (Commute.refl _)
  let S : Fin 4 → Subgroup.centralizer {Q 0 * Q 0} := fun k => ⟨Q k, hc k⟩
  let Z := Subgroup.zpowers (S 0 * S 0)
  haveI : Z.Normal := by
    constructor
    intro n hn g
    obtain ⟨k, rfl⟩ := hn
    have : Commute g (S 0 * S 0) := by
      have := Subgroup.mem_centralizer_singleton_iff.mp g.2
      exact Subtype.ext this
    simp only
    rw [(this.zpow_right k).eq, mul_inv_cancel_right]
    exact ⟨k, rfl⟩
  have h1 := comm_eq_one (fun k => (S k : _ ⧸ Z)) (fun k => by
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
      have : S k * S k = S 0 * S 0 := Subtype.ext (hz k)
      rw [this]; exact Subgroup.mem_zpowers _) (by
      have h2 : (S 0 * S 3) ^ 4 * (S 1 * S 2) * (S 3 * S 0) ^ 2 * (S 2 * S 1) = (S 0 * S 0)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one]; exact Subtype.ext (hR 0)
      have h3 := congrArg (QuotientGroup.mk : _ → _ ⧸ Z) h2
      have h4 : ((S 0 * S 0 : Subgroup.centralizer {Q 0 * Q 0}) : _ ⧸ Z) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
      rw [QuotientGroup.mk_inv, h4, inv_one] at h3
      exact h3)
  have h5 : ((comm S : Subgroup.centralizer {Q 0 * Q 0}) : _ ⧸ Z) = 1 := h1
  rw [QuotientGroup.eq_one_iff] at h5
  obtain ⟨k, hk⟩ := h5
  exact ⟨k, congrArg Subtype.val hk⟩

/-! ### Approximate permutations -/
section Dist
variable {M N : Type*} [Fintype M] (φ : M → N)
open Classical in
noncomputable def dist (P : Equiv.Perm M) (Q : Equiv.Perm N) : ℕ :=
  (Finset.univ.filter fun x => Q (φ x) ≠ φ (P x)).card

theorem dist_mul (P P' : Equiv.Perm M) (Q Q' : Equiv.Perm N) :
    dist φ (P * P') (Q * Q') ≤ dist φ P Q + dist φ P' Q' := by
  classical
  unfold dist
  have : (Finset.univ.filter fun x => (Q * Q') (φ x) ≠ φ ((P * P') x)) ⊆
      ((Finset.univ.filter fun x => Q (φ x) ≠ φ (P x)).map (P'⁻¹).toEmbedding) ∪
      (Finset.univ.filter fun x => Q' (φ x) ≠ φ (P' x)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map] at hx ⊢
    by_contra hc
    push Not at hc
    apply hx
    have h1 := hc.1 (P' x)
    have h2 := hc.2
    simp only [Equiv.Perm.mul_apply, h2]
    by_contra h3
    exact h1 h3 (by simp)
  calc _ ≤ _ := Finset.card_le_card this
    _ ≤ _ := Finset.card_union_le _ _
    _ = _ := by rw [Finset.card_map, add_comm, add_comm]

theorem dist_inv (P : Equiv.Perm M) (Q : Equiv.Perm N) : dist φ P⁻¹ Q⁻¹ ≤ dist φ P Q := by
  classical
  unfold dist
  rw [← Finset.card_map (s := Finset.univ.filter fun x => Q (φ x) ≠ φ (P x)) P.toEmbedding]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map] at hx ⊢
  refine ⟨P⁻¹ x, ?_, by simp⟩
  intro h; apply hx
  rw [Equiv.Perm.inv_eq_iff_eq, h]; simp

theorem dist_pow (P : Equiv.Perm M) (Q : Equiv.Perm N) (n : ℕ) :
    dist φ (P ^ n) (Q ^ n) ≤ n * dist φ P Q := by
  induction n with
  | zero => simp [dist]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (dist_mul φ _ _ _ _).trans ?_
    rw [add_mul, one_mul]; exact Nat.add_le_add_right ih _
end Dist

/-! ### The chain of permutations -/
theorem chain (H : ℕ) : ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (_ : Nonempty P)
    (b : ℕ → Equiv.Perm P) (c : P → Bool), (∀ h ≤ H, ∀ p, c (b h p) = !c p) ∧
    (∀ p, b H (b H p) ≠ p) ∧
    ∀ h < H, (∀ p, b (h+1) (b (h+1) (b (h+1) (b (h+1) p))) = b h (b h p)) ∧
      ∀ p, b h (b (h+1) (b (h+1) p)) ≠ b (h+1) (b (h+1) (b h p)) := by
  induction H with
  | zero =>
    refine ⟨ZMod 4, inferInstance, inferInstance, inferInstance, fun _ => Equiv.addRight 1,
      fun p => decide (p = 0 ∨ p = 2), ?_, ?_, ?_⟩
    · intro h _; show ∀ p : ZMod 4, _; decide +revert
    · decide
    · intro h hh; omega
  | succ H ih =>
    obtain ⟨P, i1, i2, i3, b, c, hc, hfix, hrel⟩ := ih
    obtain ⟨B, hBdef⟩ : ∃ B, B = b H := ⟨_, rfl⟩
    rw [← hBdef] at hfix
    have hcB : ∀ p, c (B p) = !c p := by rw [hBdef]; exact hc H le_rfl
    have hcB' : ∀ p, c (B.symm p) = !c p := fun p => by
      have := hcB (B.symm p); rw [Equiv.apply_symm_apply] at this; rw [this]; simp
    -- the new permutation
    let F : P × Bool → P × Bool := fun q =>
      if c q.1 then (if q.2 then (B (B (B q.1)), true) else (B q.1, false))
      else (if q.2 then (B.symm q.1, false) else (B.symm q.1, true))
    let F' : P × Bool → P × Bool := fun q =>
      if c q.1 then (if q.2 then (B q.1, false) else (B q.1, true))
      else (if q.2 then (B.symm (B.symm (B.symm q.1)), true) else (B.symm q.1, false))
    have hFF' : ∀ q, F' (F q) = q := by
      rintro ⟨p, e⟩
      cases e <;> cases h : c p <;> simp [F, F', h, hcB, hcB']
    have hF'F : ∀ q, F (F' q) = q := by
      rintro ⟨p, e⟩
      cases e <;> cases h : c p <;> simp [F, F', h, hcB, hcB']
    let nb : Equiv.Perm (P × Bool) := ⟨F, F', hFF', hF'F⟩
    have nbdef : ∀ q, nb q = F q := fun _ => rfl
    let b' : ℕ → Equiv.Perm (P × Bool) := fun h =>
      if h ≤ H then (b h).prodCongr (Equiv.refl _) else nb
    have hb1 : ∀ h ≤ H, ∀ q, b' h q = (b h q.1, q.2) := fun h hh q => by
      simp only [b', if_pos hh]; rfl
    have hb2 : ∀ q, b' (H+1) q = F q := fun q => by simp [b', nbdef]
    refine ⟨P × Bool, inferInstance, inferInstance, inferInstance, b', fun q => c q.1, ?_, ?_, ?_⟩
    · intro h hh q
      rcases Nat.lt_or_ge H h with h1 | h1
      · obtain rfl : h = H + 1 := by omega
        rw [hb2]; obtain ⟨p, e⟩ := q
        cases e <;> cases h : c p <;> simp [F, h, hcB, hcB']
      · rw [hb1 h h1]; exact hc h h1 _
    · rintro ⟨p, e⟩
      rw [hb2, hb2]
      cases e <;> cases h : c p <;> simp [F, h, hcB, hcB']
    · intro h hh
      rcases Nat.lt_or_ge h H with h1 | h1
      · refine ⟨fun q => ?_, fun q => ?_⟩
        · simp only [hb1 h h1.le, hb1 (h+1) h1, (hrel h h1).1]
        · simp only [hb1 h h1.le, hb1 (h+1) h1, ne_eq, Prod.mk.injEq, and_true]
          exact (hrel h h1).2 _
      · obtain rfl : h = H := by omega
        refine ⟨?_, ?_⟩
        · rintro ⟨p, e⟩
          simp only [hb2, hb1 h le_rfl, ← hBdef]
          cases e <;> cases h : c p <;> simp [F, h, hcB, hcB']
        · rintro ⟨p, e⟩
          simp only [hb2, hb1 h le_rfl, ← hBdef]
          have h3 : ∀ q, B (B q) ≠ q := hfix
          have h4 : ∀ q, q ≠ B (B q) := fun q => (hfix q).symm
          cases e <;> cases h : c p <;> simp [F, h, hcB, hcB'] <;> 
            first | exact h3 _ | exact h4 _ | skip
/-! ### The approximate models -/
section Acts
variable {P : Type} (H : ℕ) (b : ℕ → Equiv.Perm P)

abbrev Loc (H : ℕ) (P : Type) := ZMod (H + 1) × P × Bool

def a1 (x : Loc H P) : Loc H P :=
  if x.2.2 then (x.1, (b x.1.val).symm x.2.1, false) else (x.1, b x.1.val x.2.1, true)
def a2 (x : Loc H P) : Loc H P := (1 - x.1, x.2.1, !x.2.2)
def a3 (x : Loc H P) : Loc H P := (-x.1, x.2.1, !x.2.2)
def a4 (x : Loc H P) : Loc H P := (x.1, x.2.1, !x.2.2)

theorem i1 : Function.Involutive (a1 H b) := by
  rintro ⟨h, p, s⟩; cases s <;> simp [a1]
theorem i2 : Function.Involutive (a2 H (P := P)) := by
  rintro ⟨h, p, s⟩; simp [a2]
theorem i3 : Function.Involutive (a3 H (P := P)) := by
  rintro ⟨h, p, s⟩; simp [a3]
theorem i4 : Function.Involutive (a4 H (P := P)) := by
  rintro ⟨h, p, s⟩; simp [a4]

/-- Types `0, 1, 2, 3` act by involutions, the other types act trivially. -/
def acts : ZMod 9 → Equiv.Perm (Loc H P) :=
  ![(i1 H b).toPerm, (i2 H).toPerm, (i3 H).toPerm, (i4 H).toPerm, 1, 1, 1, 1, 1]

@[simp] theorem acts1 (x) : acts H b 0 x = a1 H b x := rfl
@[simp] theorem acts2 (x) : acts H b 1 x = a2 H x := rfl
@[simp] theorem acts3 (x) : acts H b 2 x = a3 H x := rfl
@[simp] theorem acts4 (x) : acts H b 3 x = a4 H x := rfl

theorem acts_inv (j : ZMod 9) (x) : acts H b j (acts H b j x) = x := by
  change Fin 9 at j
  fin_cases j
  · exact i1 H b x
  · exact i2 H x
  · exact i3 H x
  · exact i4 H x
  all_goals rfl

theorem val_pred (h : ZMod (H + 1)) (hh : h ≠ 0) : h.val = (h - 1).val + 1 := by
  have h0 : h.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  have hlt := ZMod.val_lt h
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · omega
  haveI : Fact (1 < H + 1) := ⟨by omega⟩
  rw [ZMod.val_sub (by rw [ZMod.val_one]; omega), ZMod.val_one]; omega

theorem acts_rel (hrel : ∀ h < H, ∀ p, b (h+1) (b (h+1) (b (h+1) (b (h+1) p))) = b h (b h p))
    (x : Loc H P) (hx : x.1 ≠ 0) :
    acts H b 0 (acts H b 3 (acts H b 0 (acts H b 3 (acts H b 0 (acts H b 3 (acts H b 0 (acts H b 3
      (acts H b 1 (acts H b 2 (acts H b 3 (acts H b 0 (acts H b 3 (acts H b 0
        (acts H b 2 (acts H b 1 x))))))))))))))) = x := by
  obtain ⟨h, p, s⟩ := x
  have hv := val_pred H h hx
  have hlt := ZMod.val_lt h
  have hr := hrel (h - 1).val (by omega)
  rw [← hv] at hr
  have hr' : ∀ p, (b (h-1).val).symm ((b (h-1).val).symm p) =
      (b h.val).symm ((b h.val).symm ((b h.val).symm ((b h.val).symm p))) := by
    intro p
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, ← hr]; simp
  cases s
  · simp [a1, a2, a3, a4, neg_sub, ← hr]
  · simp [a1, a2, a3, a4, neg_sub, hr']

theorem bL_pow (n : ℕ) (h : ZMod (H+1)) (p : P) :
    ((acts H b 3 * acts H b 0) ^ n) (h, p, false) = (h, ((b h.val) ^ n) p, false) ∧
    ((acts H b 3 * acts H b 0) ^ n) (h, p, true) = (h, (((b h.val)⁻¹) ^ n) p, true) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih.1]; simp [a1, a4]
    · rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih.2]; simp [a1, a4]

theorem aL (h : ZMod (H+1)) (p : P) (s : Bool) :
    (acts H b 2 * acts H b 1) (h, p, s) = (h - 1, p, s) := by simp [a2, a3]
theorem aL' (h : ZMod (H+1)) (p : P) (s : Bool) :
    (acts H b 2 * acts H b 1)⁻¹ (h, p, s) = (h + 1, p, s) := by
  rw [Equiv.Perm.inv_eq_iff_eq, aL]; simp


theorem noncomm {B B' : Equiv.Perm P} (h2 : ∀ p, B (B' (B' p)) ≠ B' (B' (B p))) (p : P) :
    B ((B' ^ 2) p) ≠ (B' ^ 2) (B p) := by simpa [pow_two] using h2 p

theorem noncomm' {B B' : Equiv.Perm P} (h2 : ∀ p, B (B' (B' p)) ≠ B' (B' (B p))) (p : P) :
    B⁻¹ ((B'⁻¹ ^ 2) p) ≠ (B'⁻¹ ^ 2) (B⁻¹ p) := by
  intro h
  apply noncomm h2 (B⁻¹ ((B'⁻¹ ^ 2) p))
  conv_lhs => rw [h]
  simp

/-- The commutator word moves every point of nonzero level. -/
theorem acts_move (hrel : ∀ h < H, ∀ p, b h (b (h+1) (b (h+1) p)) ≠ b (h+1) (b (h+1) (b h p)))
    (x : Loc H P) (hx : x.1 ≠ 0) :
    comm (fun k : Fin 4 => acts H b (k.val : ZMod 9)) x ≠ x := by
  have b1 := fun h p => (bL_pow H b 1 h p)
  simp only [pow_one] at b1
  have e0 : ((0 : Fin 4).val : ZMod 9) = 0 := rfl
  have e1 : ((1 : Fin 4).val : ZMod 9) = 1 := rfl
  have e2 : ((2 : Fin 4).val : ZMod 9) = 2 := rfl
  have e3 : ((3 : Fin 4).val : ZMod 9) = 3 := rfl
  unfold comm
  simp only [e0, e1, e2, e3]
  set a := acts H b 2 * acts H b 1
  set c := acts H b 3 * acts H b 0
  -- the second factor preserves levels
  have hlev : ∀ z : Loc H P, ((c ^ 2 * (a⁻¹ * c * a)) z).1 = z.1 := by
    rintro ⟨h, p, s⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, aL]
    cases s
    · rw [(b1 _ _).1, aL', (bL_pow H b 2 _ _).1]; simp
    · rw [(b1 _ _).2, aL', (bL_pow H b 2 _ _).2]; simp
  obtain ⟨y, hy⟩ : ∃ y, (c ^ 2 * (a⁻¹ * c * a)) y = x := (c ^ 2 * (a⁻¹ * c * a)).surjective x
  have hy1 : y.1 ≠ 0 := by rw [← hlev y, hy]; exact hx
  rw [Equiv.Perm.mul_apply, ← hy]
  have e : (c ^ 2 * (a⁻¹ * c * a))⁻¹ ((c ^ 2 * (a⁻¹ * c * a)) y) = y :=
    Equiv.symm_apply_apply _ y
  rw [e]
  obtain ⟨h, p, s⟩ := y
  have hv := val_pred H h hy1
  have hlt := ZMod.val_lt h
  have hr := hrel (h - 1).val (by omega)
  rw [← hv] at hr
  rw [Equiv.Perm.mul_apply _ (c ^ 2), Equiv.Perm.mul_apply (c ^ 2),
    Equiv.Perm.mul_apply (a⁻¹ * c), Equiv.Perm.mul_apply a⁻¹,
    Equiv.Perm.mul_apply (a⁻¹ * c), Equiv.Perm.mul_apply a⁻¹]
  cases s
  · rw [(bL_pow H b 2 h p).1, aL, aL, (b1 _ _).1, (b1 _ _).1, aL', aL', sub_add_cancel,
      (bL_pow H b 2 h _).1]
    simp only [ne_eq, Prod.mk.injEq, true_and, and_true]
    exact noncomm hr p
  · rw [(bL_pow H b 2 h p).2, aL, aL, (b1 _ _).2, (b1 _ _).2, aL', aL', sub_add_cancel,
      (bL_pow H b 2 h _).2]
    simp only [ne_eq, Prod.mk.injEq, true_and, and_true]
    exact noncomm' hr p
end Acts
theorem mf {α : Type*} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p i s ↔ a ∈ s ∧ p a := Finset.mem_filter

/-! ### Models of the shape `L × ZMod 9` -/
section Model
variable {L : Type*} (act : ZMod 9 → Equiv.Perm L)

/-- The operation: the type of `y` says how to move the location of `x`; the type of `x` goes up. -/
def fop (x y : L × ZMod 9) : L × ZMod 9 := (act y.2 x.1, x.2 + 1)

/-- The law holds wherever the location of `x` lies in `S`. -/
theorem law_on (S : L → Prop) (hinv : ∀ j x, act j (act j x) = x)
    (h1 : ∀ j : ZMod 9, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 3 → act j = 1)
    (hR : ∀ x, S x → act 0 (act 3 (act 0 (act 3 (act 0 (act 3 (act 0 (act 3
      (act 1 (act 2 (act 3 (act 0 (act 3 (act 0 (act 2 (act 1 x))))))))))))))) = x)
    (v : Fin 4 → L × ZMod 9) (hv : S (v 0).1) : v 0 = rhs.eval (fop act) v := by
  simp only [rhs, word, List.foldl_cons, List.foldl_nil, eval, T0, T1, T2, T3, fop]
  refine Prod.ext ?_ ?_
  · have hR' := hR _ hv
    have e4 := h1 4 (by decide) (by decide) (by decide) (by decide)
    have e5 := h1 5 (by decide) (by decide) (by decide) (by decide)
    have e6 := h1 6 (by decide) (by decide) (by decide) (by decide)
    have e7 := h1 7 (by decide) (by decide) (by decide) (by decide)
    have e8 := h1 8 (by decide) (by decide) (by decide) (by decide)
    simp only [hinv]
    generalize (v 2).2 = j
    generalize (v 0).1 = x at *
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
      revert j; decide
    have a1 : (0 : ZMod 9) + 1 = 1 := rfl
    have a2 : (1 : ZMod 9) + 1 = 2 := rfl
    have a3 : (2 : ZMod 9) + 1 = 3 := rfl
    have a4 : (3 : ZMod 9) + 1 = 4 := rfl
    have a5 : (4 : ZMod 9) + 1 = 5 := rfl
    have a6 : (5 : ZMod 9) + 1 = 6 := rfl
    have a7 : (6 : ZMod 9) + 1 = 7 := rfl
    have a8 : (7 : ZMod 9) + 1 = 8 := rfl
    have a9 : (8 : ZMod 9) + 1 = 0 := rfl
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, e4, e5, e6, e7, e8, Equiv.Perm.one_apply, hinv, hR']
  · simp only [add_assoc]
    generalize (v 0).2 = k
    revert k; decide

variable {m : ℕ}
/-- Leftmost variable. -/
def lead : Term (Fin m) → Fin m
  | var i => i
  | op s _ => lead s
def typ (τ : Fin m → ZMod 9) : Term (Fin m) → ZMod 9
  | var i => τ i
  | op s _ => typ τ s + 1
def pm (τ : Fin m → ZMod 9) : Term (Fin m) → Equiv.Perm L
  | var _ => 1
  | op s t => act (typ τ t) * pm τ s

theorem eval_eq (v : Fin m → L × ZMod 9) : ∀ t : Term (Fin m),
    t.eval (fop act) v = (pm act (fun i => (v i).2) t (v (lead t)).1, typ (fun i => (v i).2) t)
  | var _ => rfl
  | op s t => by simp only [eval, eval_eq v s, eval_eq v t, fop, typ, pm, lead, Equiv.Perm.mul_apply]
end Model

/-! ### Algebraic consequences -/
/-- `s = t` holds in every model of the law. -/
def Consequence {m : ℕ} (s t : Term (Fin m)) : Prop :=
  ∀ (α : Type) (f : α → α → α), Law f → ∀ v : Fin m → α, s.eval f v = t.eval f v

/-- Equational derivations from the law. -/
inductive Der {m : ℕ} : Term (Fin m) → Term (Fin m) → Prop
  | refl (s) : Der s s
  | symm {s t} : Der s t → Der t s
  | trans {s t u} : Der s t → Der t u → Der s u
  | congr {s s' t t'} : Der s s' → Der t t' → Der (op s t) (op s' t')
  | ax (σ : Fin 4 → Term (Fin m)) : Der (σ 0) (rhs.subst σ)

/-- Completeness of equational logic, for this law. -/
theorem der_of_consequence {m : ℕ} {s t : Term (Fin m)} (h : Consequence s t) : Der s t := by
  let S : Setoid (Term (Fin m)) := ⟨Der, ⟨Der.refl, Der.symm, Der.trans⟩⟩
  let f : Quotient S → Quotient S → Quotient S :=
    Quotient.map₂ op fun _ _ h1 _ _ h2 => Der.congr h1 h2
  have hf : ∀ (k : ℕ) (σ : Fin k → Term (Fin m)) (u : Term (Fin k)),
      u.eval f (fun i => (⟦σ i⟧ : Quotient S)) = ⟦u.subst σ⟧ := by
    intro k σ u
    induction u with
    | var i => rfl
    | op a b ha hb => simp only [eval, ha, hb]; rfl
  have hL : Law f := by
    intro v
    obtain ⟨σ, rfl⟩ : ∃ σ : Fin 4 → Term (Fin m), v = fun i => (⟦σ i⟧ : Quotient S) :=
      ⟨fun i => (v i).out, funext fun i => (Quotient.out_eq _).symm⟩
    rw [hf]
    exact Quotient.sound (Der.ax σ)
  have := h _ f hL fun i => ⟦var i⟧
  rw [hf, hf] at this
  have hs : ∀ u : Term (Fin m), u.subst var = u := by
    intro u
    induction u with
    | var i => rfl
    | op a b ha hb => simp only [subst, ha, hb]
  rw [hs, hs] at this
  exact Quotient.exact this

/-- Assignments at which an equation fails. -/
def violations {M : Type*} [Fintype M] [DecidableEq M] (f : M → M → M) {m : ℕ}
    (s t : Term (Fin m)) : Finset (Fin m → M) :=
  Finset.univ.filter fun v => s.eval f v ≠ t.eval f v

section Count
variable {P : Type} [Fintype P] [DecidableEq P] (H : ℕ) (b : ℕ → Equiv.Perm P)

/-- The near models. -/
abbrev Mod (H : ℕ) (P : Type) := Loc H P × ZMod 9
def mop : Mod H P → Mod H P → Mod H P := fop (acts H b)

theorem level_zero {m : ℕ} (s : Term (Fin m)) :
    (Finset.univ.filter fun v : Fin m → Mod H P => (s.eval (mop H b) v).1.1 = 0).card * (H + 1) ≤
      (Fintype.card (Mod H P)) ^ m := by
  set Z := Finset.univ.filter fun v : Fin m → Mod H P => (s.eval (mop H b) v).1.1 = 0
  have : (Z ×ˢ (Finset.univ : Finset (ZMod (H+1)))).card ≤
      (Finset.univ : Finset (Fin m → Mod H P)).card := by
    let T : (Fin m → Mod H P) → Equiv.Perm (Loc H P) := fun v => pm (acts H b) (fun i => (v i).2) s
    apply Finset.card_le_card_of_injOn (fun q : (Fin m → Mod H P) × ZMod (H + 1) =>
      Function.update q.1 (lead s)
        ((T q.1).symm (q.2, ((T q.1) (q.1 (lead s)).1).2), (q.1 (lead s)).2))
    · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · rintro ⟨v, h⟩ hv ⟨v', h'⟩ hv' he
      have hv := (mf.mp (Finset.mem_product.mp hv).1).2
      have hv' := (mf.mp (Finset.mem_product.mp hv').1).2
      simp only at he hv hv'
      have e0 := congrFun he (lead s)
      simp only [Function.update_self, Prod.mk.injEq] at e0
      have et : (fun i => (v i).2) = fun i => (v' i).2 := by
        funext i
        by_cases hi : i = lead s
        · rw [hi]; exact e0.2
        · have := congrFun he i
          simp only [Function.update_of_ne hi] at this
          rw [this]
      have eT : T v = T v' := by simp only [T, et]
      rw [mop, eval_eq] at hv hv'
      rw [eT] at e0
      have e1 := (T v').symm.injective e0.1
      simp only [Prod.mk.injEq] at e1
      have hv1 : (T v' (v (lead s)).1).1 = 0 := by rw [← eT]; exact hv
      have : v = v' := by
        funext i
        by_cases hi : i = lead s
        · subst hi
          refine Prod.ext ((T v').injective (Prod.ext (hv1.trans hv'.symm) e1.2)) e0.2
        · simpa [Function.update_of_ne hi] using congrFun he i
      rw [this, e1.1]
  simpa [Finset.card_product, ZMod.card] using this

/-- Every algebraic consequence of the law holds in the near models up to `O(1/H)`. -/
theorem der_violations {m : ℕ} {s t : Term (Fin m)} (h : Der s t) :
    ∃ C : ℕ, ∀ (P : Type) [Fintype P] [DecidableEq P] (H : ℕ) (b : ℕ → Equiv.Perm P),
      (∀ h < H, ∀ p, b (h+1) (b (h+1) (b (h+1) (b (h+1) p))) = b h (b h p)) →
      (violations (mop H b) s t).card * (H + 1) ≤ C * (Fintype.card (Mod H P)) ^ m := by
  induction h with
  | refl s => exact ⟨0, fun P _ _ H b _ => by simp [violations]⟩
  | symm _ ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C, fun P _ _ H b hb => ?_⟩
    have := hC P H b hb
    simpa only [violations, ne_comm] using this
  | @trans s t u _ _ ih1 ih2 =>
    obtain ⟨C, hC⟩ := ih1
    obtain ⟨C', hC'⟩ := ih2
    refine ⟨C + C', fun P _ _ H b hb => ?_⟩
    have : violations (mop H b) s u ⊆ violations (mop H b) s t ∪ violations (mop H b) t u := by
      intro v hv
      by_contra h
      simp only [violations, Finset.mem_union, mf, Finset.mem_univ, true_and, not_or, not_not] at h
      exact (mf.mp hv).2 (h.1.trans h.2)
    have h1 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    calc _ ≤ _ := Nat.mul_le_mul_right _ h1
      _ ≤ _ := by rw [add_mul, add_mul]; exact Nat.add_le_add (hC P H b hb) (hC' P H b hb)
  | @congr s s' t t' _ _ ih1 ih2 =>
    obtain ⟨C, hC⟩ := ih1
    obtain ⟨C', hC'⟩ := ih2
    refine ⟨C + C', fun P _ _ H b hb => ?_⟩
    have : violations (mop H b) (op s t) (op s' t') ⊆
        violations (mop H b) s s' ∪ violations (mop H b) t t' := by
      intro v hv
      by_contra h
      simp only [violations, Finset.mem_union, mf, Finset.mem_univ, true_and, not_or, not_not] at h
      exact (mf.mp hv).2 (by simp only [eval, h.1, h.2])
    have h1 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    calc _ ≤ _ := Nat.mul_le_mul_right _ h1
      _ ≤ _ := by rw [add_mul, add_mul]; exact Nat.add_le_add (hC P H b hb) (hC' P H b hb)
  | ax σ =>
    refine ⟨1, fun P _ _ H b hb => ?_⟩
    rw [one_mul]
    refine (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)).trans (level_zero H b (σ 0))
    intro v hv
    refine mf.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra h
    apply (mf.mp hv).2
    rw [eval_subst]
    exact law_on (acts H b) (fun x => x.1 ≠ 0) (acts_inv H b)
      (by intro j; change Fin 9 at j; fin_cases j <;> intro h0 h1 h2 h3 <;> first | rfl | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3)
      (acts_rel H b hb) (fun i => (σ i).eval (mop H b) v) h
end Count

/-- Pairs at which the partial map `φ`, defined on `A`, fails to respect the operations. -/
def defect {M N : Type*} [Fintype M] [DecidableEq M] [DecidableEq N] (f : M → M → M)
    (g : N → N → N) (A : Finset M) (φ : M → N) : Finset (M × M) :=
  Finset.univ.filter fun q => ¬ (q.1 ∈ A ∧ q.2 ∈ A ∧ f q.1 q.2 ∈ A ∧
    φ (f q.1 q.2) = g (φ q.1) (φ q.2))

/-- In a finite model, right multiplications by the four letters are permutations, and their
commutator word is a power of the common square. -/
theorem exact_perms {N : Type*} [Finite N] (g : N → N → N) (hg : Law g) (t : Fin 4 → N) (z : N)
    (h1 : t 1 = g (t 0) z) (h2 : t 2 = g (t 1) z) (h3 : t 3 = g (t 2) z) :
    ∃ Q : Fin 4 → Equiv.Perm N, (∀ k x, Q k x = g x (t k)) ∧
      comm Q ∈ Subgroup.zpowers (Q 0 * Q 0) := by
  have key : ∀ x w, x = g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g x w) w) (t 1)) (t 2))
      (t 0)) (t 3)) (t 0)) (t 3)) (t 2)) (t 1)) (t 3)) (t 0)) (t 3)) (t 0)) (t 3)) (t 0)) (t 3))
      (t 0) := by
    intro x w
    have := (law_iff g).mp hg x w (t 0) z
    simp only at this
    rw [h3, h2, h1]
    exact this
  have inj : ∀ w, Function.Injective fun x => g x w := by
    intro w x y hxy
    simp only at hxy
    rw [key x w, key y w, hxy]
  let Q : Fin 4 → Equiv.Perm N := fun k =>
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj (t k)))
  have hQ : ∀ k x, Q k x = g x (t k) := fun k x => rfl
  refine ⟨Q, hQ, comm_mem Q fun k => ?_⟩
  ext x
  have := (key x (t k)).symm
  simp only [← hQ] at this
  simpa [pow_succ, Equiv.Perm.mul_apply] using this

theorem dist_comm {M N : Type*} [Fintype M] (φ : M → N) (p : Fin 4 → Equiv.Perm M)
    (q : Fin 4 → Equiv.Perm N) (c : ℕ) (hc : ∀ j, dist φ (p j) (q j) ≤ c) :
    dist φ (comm p) (comm q) ≤ 20 * c := by
  have d0 := hc 0
  have d1 := hc 1
  have d2 := hc 2
  have d3 := hc 3
  have ha : dist φ (p 2 * p 1) (q 2 * q 1) ≤ 2 * c := (dist_mul φ _ _ _ _).trans (by omega)
  have hb : dist φ (p 3 * p 0) (q 3 * q 0) ≤ 2 * c := (dist_mul φ _ _ _ _).trans (by omega)
  have ha' := (dist_inv φ (p 2 * p 1) (q 2 * q 1)).trans ha
  have hB : dist φ ((p 3 * p 0) ^ 2) ((q 3 * q 0) ^ 2) ≤ 4 * c :=
    (dist_pow φ _ _ 2).trans (by omega)
  have hX : dist φ ((p 2 * p 1)⁻¹ * (p 3 * p 0) * (p 2 * p 1))
      ((q 2 * q 1)⁻¹ * (q 3 * q 0) * (q 2 * q 1)) ≤ 6 * c :=
    (dist_mul φ _ _ _ _).trans (by
      have := dist_mul φ (p 2 * p 1)⁻¹ (p 3 * p 0) (q 2 * q 1)⁻¹ (q 3 * q 0); omega)
  unfold comm
  refine (dist_mul φ _ _ _ _).trans ?_
  have e1 := dist_mul φ ((p 2 * p 1)⁻¹ * (p 3 * p 0) * (p 2 * p 1)) ((p 3 * p 0) ^ 2)
      ((q 2 * q 1)⁻¹ * (q 3 * q 0) * (q 2 * q 1)) ((q 3 * q 0) ^ 2)
  have e2 := (dist_inv φ ((p 3 * p 0) ^ 2 * ((p 2 * p 1)⁻¹ * (p 3 * p 0) * (p 2 * p 1)))
      ((q 3 * q 0) ^ 2 * ((q 2 * q 1)⁻¹ * (q 3 * q 0) * (q 2 * q 1)))).trans (dist_mul φ _ _ _ _)
  omega

section Main
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] (H : ℕ) (b : ℕ → Equiv.Perm P)

/-- Right multiplication by an element of type `k`, in the near model. -/
def pl (k : Fin 4) : Equiv.Perm (Mod H P) := (acts H b (k.val : ZMod 9)).prodCongr (Equiv.addRight 1)
omit [Fintype P] [DecidableEq P] [Nonempty P] in
theorem pl_apply (k : Fin 4) (u : Loc H P) (x : Mod H P) :
    pl H b k x = mop H b x (u, (k.val : ZMod 9)) := rfl

omit [Fintype P] [DecidableEq P] [Nonempty P] in
theorem fst_pl (k : Fin 4) : Rel Prod.fst (pl H b k) (acts H b (k.val : ZMod 9)) := fun _ => rfl

/-- The common square moves types only. -/
def zt : Equiv.Perm (Mod H P) := pl H b 0 * pl H b 0
omit [Fintype P] [DecidableEq P] [Nonempty P] in
theorem zt_pow (n : ℕ) (x : Mod H P) : (zt H b ^ n) x = (x.1, x.2 + 2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    refine Prod.ext (acts_inv H b _ _) ?_
    change x.2 + 2 * (n : ZMod 9) + 1 + 1 = _
    push_cast; ring

theorem core (hH : 1 ≤ H)
    (hrel : ∀ h < H, (∀ p, b (h+1) (b (h+1) (b (h+1) (b (h+1) p))) = b h (b h p)) ∧
      ∀ p, b h (b (h+1) (b (h+1) p)) ≠ b (h+1) (b (h+1) (b h p)))
    {N : Type*} [Finite N] [DecidableEq N] (g : N → N → N) (hg : Law g)
    (A : Finset (Mod H P)) (φ : Mod H P → N) (hφ : Set.InjOn φ A) :
    (Fintype.card (Mod H P)) ^ 2 ≤ 2106 * (defect (mop H b) g A φ).card := by
  by_contra hcon
  rw [not_le] at hcon
  set D := defect (mop H b) g A φ with hDdef
  set n := Fintype.card (Loc H P) with hn
  have hm : Fintype.card (Mod H P) = 9 * n := by
    rw [Fintype.card_prod, ← hn, ZMod.card]; ring
  rw [hm] at hcon
  have hn0 : 0 < n := Fintype.card_pos
  have hD : ∀ x y, (x, y) ∉ D → x ∈ A ∧ φ (mop H b x y) = g (φ x) (φ y) := by
    intro x y h
    by_contra h'
    exact h (mf.mpr ⟨Finset.mem_univ _, fun h'' => h' ⟨h''.1, h''.2.2.2⟩⟩)
  classical
  -- bad columns and bad left factors over a location `u`
  let c : Loc H P → ℕ := fun u =>
    (Finset.univ.filter fun q : Fin 4 × Mod H P => (q.2, (u, (q.1.val : ZMod 9))) ∈ D).card
  let e : Loc H P → ℕ := fun u =>
    (Finset.univ.filter fun q : Fin 3 × Loc H P => ((u, (q.1.val : ZMod 9)), (q.2, 4)) ∈ D).card
  have hc : ∑ u, c u ≤ D.card := by
    have : ∑ u, c u = ((Finset.univ : Finset (Loc H P)).sigma fun u =>
        Finset.univ.filter fun q : Fin 4 × Mod H P => (q.2, (u, (q.1.val : ZMod 9))) ∈ D).card := by
      rw [Finset.card_sigma]
    rw [this]
    apply Finset.card_le_card_of_injOn (fun q => (q.2.2, (q.1, (q.2.1.val : ZMod 9))))
    · intro q hq
      exact (mf.mp (Finset.mem_sigma.mp hq).2).2
    · rintro ⟨u, k, x⟩ - ⟨u', k', x'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, h⟩ := h
      have : k = k' := by revert h; revert k k'; decide
      rw [this]
  have he : ∑ u, e u ≤ D.card := by
    have : ∑ u, e u = ((Finset.univ : Finset (Loc H P)).sigma fun u =>
        Finset.univ.filter fun q : Fin 3 × Loc H P => ((u, (q.1.val : ZMod 9)), (q.2, 4)) ∈ D).card := by
      rw [Finset.card_sigma]
    rw [this]
    apply Finset.card_le_card_of_injOn (fun q => ((q.1, (q.2.1.val : ZMod 9)), (q.2.2, 4)))
    · intro q hq
      exact (mf.mp (Finset.mem_sigma.mp hq).2).2
    · rintro ⟨u, k, x⟩ - ⟨u', k', x'⟩ - h
      simp only [Prod.mk.injEq, and_true] at h
      obtain ⟨⟨rfl, h⟩, rfl⟩ := h
      have : k = k' := by revert h; revert k k'; decide
      rw [this]
  obtain ⟨u, hu⟩ : ∃ u, e u + 25 * c u < n := by
    by_contra h
    push Not at h
    have h1 : ∑ _u : Loc H P, n ≤ ∑ u, (e u + 25 * c u) := Finset.sum_le_sum fun u _ => h u
    rw [Finset.sum_const, Finset.card_univ, ← hn, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at h1
    nlinarith
  obtain ⟨v, hv⟩ : ∃ v, ∀ k : Fin 3, ((u, (k.val : ZMod 9)), (v, 4)) ∉ D := by
    by_contra h
    push Not at h
    choose k hk using h
    have : (Finset.univ : Finset (Loc H P)).card ≤ e u := by
      apply Finset.card_le_card_of_injOn (fun v => (k v, v))
      · intro v _; exact mf.mpr ⟨Finset.mem_univ _, hk v⟩
      · intro v _ v' _ h; exact (Prod.mk.inj h).2
    rw [Finset.card_univ] at this
    omega
  -- exact permutations
  have act4 : ∀ x : Loc H P, acts H b 4 x = x := fun _ => rfl
  obtain ⟨Q, hQ, hz⟩ := exact_perms g hg (fun k => φ (u, (k.val : ZMod 9))) (φ (v, 4))
    ((hD _ _ (hv 0)).2.symm ▸ rfl) ((hD _ _ (hv 1)).2.symm ▸ rfl) ((hD _ _ (hv 2)).2.symm ▸ rfl)
  have hd : ∀ j, dist φ (pl H b j) (Q j) ≤ c u := by
    intro j
    unfold dist
    apply Finset.card_le_card_of_injOn (fun x => (j, x))
    · intro x hx
      have hx := (mf.mp hx).2
      refine mf.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra h
      apply hx
      rw [hQ, ← (hD _ _ h).2]; rfl
    · intro x _ y _ h; exact (Prod.mk.inj h).2
  have hdc := dist_comm φ (pl H b) Q _ hd
  have hdz : dist φ (zt H b) (Q 0 * Q 0) ≤ 2 * c u :=
    (dist_mul φ _ _ _ _).trans (by have := hd 0; omega)
  have hdp : ∀ k, dist φ (zt H b ^ k) ((Q 0 * Q 0) ^ k) ≤ k * (2 * c u) := fun k =>
    (dist_pow φ _ _ k).trans (Nat.mul_le_mul_left _ hdz)
  -- the complement of `A` is small
  have hA : (Aᶜ).card * (9 * n) ≤ D.card := by
    rw [← hm, ← Finset.card_univ (α := Mod H P), ← Finset.card_product]
    apply Finset.card_le_card
    rintro ⟨x, y⟩ hx
    rw [Finset.mem_product, Finset.mem_compl] at hx
    exact mf.mpr ⟨Finset.mem_univ _, fun h => hx.1 h.1⟩
  have hA' : 234 * (Aᶜ).card ≤ n := by
    by_contra h; push Not at h; nlinarith
  -- points of nonzero level
  let Z : Finset (Mod H P) := Finset.univ.filter fun x => x.1.1 ≠ 0
  have hZ : 9 * n ≤ 2 * Z.card := by
    have h1 : (Finset.univ.filter fun x : Mod H P => ¬ x.1.1 ≠ 0).card ≤ Z.card := by
      apply Finset.card_le_card_of_injOn (fun x => ((x.1.1 + 1, x.1.2), x.2))
      · intro x hx
        have hx := (mf.mp hx).2
        rw [not_not] at hx
        refine mf.mpr ⟨Finset.mem_univ _, ?_⟩
        haveI : Fact (1 < H + 1) := ⟨by omega⟩
        simp only [hx, zero_add]; exact one_ne_zero
      · rintro ⟨⟨h, p⟩, k⟩ _ ⟨⟨h', p'⟩, k'⟩ _ h
        simpa using h
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Mod H P))) (fun x => x.1.1 ≠ 0)
    rw [Finset.card_univ, hm] at h2
    change Z.card + _ = _ at h2
    omega
  let B : ℕ → Finset (Mod H P) := fun k =>
    (Finset.univ.filter fun x => ((Q 0 * Q 0) ^ k) (φ x) ≠ φ ((zt H b ^ k) x))
  have hBc : ∀ k, (B k).card ≤ k * (2 * c u) := fun k => by
    have := hdp k; unfold dist at this; convert this
  have hsub : Z ⊆ (Finset.univ.filter fun x => comm Q (φ x) ≠ φ (comm (pl H b) x)) ∪
      (Finset.range 10).biUnion B ∪
      ((Aᶜ).map (comm (pl H b))⁻¹.toEmbedding ∪
      (Finset.range 9).biUnion fun k => (Aᶜ).map (zt H b ^ k)⁻¹.toEmbedding) := by
    intro x hx
    have hx := (mf.mp hx).2
    by_contra h
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not,
      Finset.mem_biUnion, not_exists, not_and, Finset.mem_range, B] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have inA : ∀ X : Equiv.Perm (Mod H P), x ∉ (Aᶜ).map X⁻¹.toEmbedding → X x ∈ A := by
      intro X hX
      by_contra h5
      exact hX (Finset.mem_map.mpr ⟨X x, Finset.mem_compl.mpr h5, by simp⟩)
    have a1 := inA _ h3
    have z9 : ((Q 0 * Q 0) ^ 9) (φ x) = φ x := by
      rw [h2 9 (by omega), zt_pow]
      congr 1
      refine Prod.ext rfl ?_
      have : (2 : ZMod 9) * ((9 : ℕ) : ZMod 9) = 0 := by decide
      simp only [this, add_zero]
    obtain ⟨k, hk, hk'⟩ : ∃ k < 9, comm Q (φ x) = ((Q 0 * Q 0) ^ k) (φ x) := by
      obtain ⟨k, hk⟩ : comm Q ∈ Submonoid.powers (Q 0 * Q 0) := mem_powers_iff_mem_zpowers.mpr hz
      refine ⟨k % 9, Nat.mod_lt _ (by omega), ?_⟩
      have : ∀ j, (((Q 0 * Q 0) ^ 9) ^ j) (φ x) = φ x := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [pow_succ, Equiv.Perm.mul_apply, z9, ih]
      rw [← hk]
      simp only
      conv_lhs => rw [← Nat.mod_add_div k 9, pow_add, pow_mul, Equiv.Perm.mul_apply, this]
    have a2 := inA _ (h4 k hk)
    rw [h1, h2 k (by omega)] at hk'
    have h6 := hφ a1 a2 hk'
    have h7 := (Rel.comm Prod.fst (fst_pl H b)) x
    rw [h6, zt_pow] at h7
    exact acts_move H b (fun h hh => (hrel h hh).2) x.1 hx h7.symm
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  rw [Finset.card_map] at hcard
  have k1 : ((Finset.range 10).biUnion B).card ≤ 90 * c u := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun k _ => hBc k).trans ?_)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; omega
  have k2 : ((Finset.range 9).biUnion fun k => (Aᶜ).map (zt H b ^ k)⁻¹.toEmbedding).card ≤
      9 * (Aᶜ).card := by
    refine Finset.card_biUnion_le.trans ?_
    simp [Finset.card_map]
  have k3 : (Finset.univ.filter fun x => comm Q (φ x) ≠ φ (comm (pl H b) x)).card ≤
      20 * c u := by
    unfold dist at hdc; convert hdc
  omega
end Main

/-- **A law that is unstable together with all its consequences.**  `Law` is a single equation in
one binary operation, with 42 operations and 4 variables.  There is a sequence of finite sets
`M k` with operations `f k` such that
* every algebraic consequence `s = t` of the law (in particular the law itself) fails on a
  fraction of the assignments that tends to `0`;
* for every *finite* model `N` of the law, of any size, and every injective partial map `φ`
  (defined on `A`) into `N`, `φ` fails to respect the operation on at least a fraction `1/2106` of
  all pairs. -/
theorem law_not_flexibly_stable :
    ∃ (M : ℕ → Type) (_ : ∀ k, Fintype (M k)) (_ : ∀ k, DecidableEq (M k))
      (f : ∀ k, M k → M k → M k), (∀ k, k ≤ Fintype.card (M k)) ∧
      (∀ (m : ℕ) (s t : Term (Fin m)), Consequence s t →
        Filter.Tendsto (fun k => ((violations (f k) s t).card : ℝ) / (Fintype.card (M k) : ℝ) ^ m)
          Filter.atTop (nhds 0)) ∧
      ∀ (k : ℕ) (N : Type) [Finite N] [DecidableEq N] (g : N → N → N), Law g →
        ∀ (A : Finset (M k)) (φ : M k → N), Set.InjOn φ A →
          (Fintype.card (M k) : ℝ) ^ 2 / 2106 ≤ ((defect (f k) g A φ).card : ℝ) := by
  choose P i1 i2 i3 b c _ _ hrel using chain
  refine ⟨fun k => Mod (k + 1) (P (k + 1)), fun k => inferInstance, fun k => inferInstance,
    fun k => mop (k + 1) (b (k + 1)), ?_, ?_, ?_⟩
  · intro k
    have h1 : Fintype.card (Mod (k + 1) (P (k + 1))) =
        (k + 1 + 1) * (Fintype.card (P (k + 1)) * 2) * 9 := by
      simp [Fintype.card_prod, ZMod.card]
    have h2 : 0 < Fintype.card (P (k + 1)) := Fintype.card_pos
    rw [h1]
    calc k ≤ (k + 1 + 1) * 1 * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  · intro m s t hst
    obtain ⟨C, hC⟩ := der_violations (der_of_consequence hst)
    refine squeeze_zero (g := fun k : ℕ => (C : ℝ) * (1 / ((k : ℝ) + 1))) (fun k => by positivity)
      (fun k => ?_) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C : ℝ))
    have h1 := hC (P (k + 1)) (k + 1) (b (k + 1)) (fun h hh => (hrel (k + 1) h hh).1)
    have h2 : ((violations (mop (k + 1) (b (k + 1))) s t).card : ℝ) * ((k : ℝ) + 1 + 1) ≤
        C * (Fintype.card (Mod (k + 1) (P (k + 1))) : ℝ) ^ m := by exact_mod_cast h1
    have h3 : (0 : ℝ) < (Fintype.card (Mod (k + 1) (P (k + 1))) : ℝ) ^ m := by
      have : 0 < Fintype.card (Mod (k + 1) (P (k + 1))) := Fintype.card_pos
      positivity
    rw [div_le_iff₀ h3, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h2
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · intro k N _ _ g hg A φ hφ
    have := core (k + 1) (b (k + 1)) (by omega) (hrel (k + 1)) g hg A φ hφ
    rw [div_le_iff₀ (by norm_num)]
    have h2 : ((Fintype.card (Mod (k + 1) (P (k + 1))) : ℝ)) ^ 2 ≤
        2106 * ((defect (mop (k + 1) (b (k + 1))) g A φ).card : ℝ) := by exact_mod_cast this
    linarith

/-- The law is a consequence of itself. -/
theorem law_consequence : Consequence (var 0) rhs := fun _ _ h v => h v

/-- Table entries on which two operations differ. -/
def differences {M : Type*} [Fintype M] [DecidableEq M] (f g : M → M → M) : Finset (M × M) :=
  Finset.univ.filter fun q => f q.1 q.2 ≠ g q.1 q.2

/-- The same-set version: exact models exist on every set, and all of them are far away. -/
theorem law_not_stable (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M) (f : M → M → M), n ≤ Fintype.card M ∧
      ((violations f (var 0) rhs).card : ℝ) ≤ ε * (Fintype.card M : ℝ) ^ 4 ∧
      (∃ g : M → M → M, Law g) ∧
      ∀ g : M → M → M, Law g →
        (Fintype.card M : ℝ) ^ 2 / 2106 ≤ ((differences f g).card : ℝ) := by
  obtain ⟨M, i1, i2, f, h1, h2, h3⟩ := law_not_flexibly_stable
  obtain ⟨k, hk, hk'⟩ := (((h2 4 _ _ law_consequence).eventually (gt_mem_nhds hε)).and
    (Filter.eventually_ge_atTop (n + 1))).exists
  refine ⟨M k, i1 k, i2 k, f k, by have := h1 k; omega, ?_, ⟨_, law_proj _⟩, fun g hg => ?_⟩
  · have : (0 : ℝ) < (Fintype.card (M k) : ℝ) ^ 4 := by
      have : 0 < Fintype.card (M k) := by have := h1 k; omega
      positivity
    rw [div_lt_iff₀ this] at hk
    exact hk.le
  · have := h3 k (M k) g hg Finset.univ id (Function.injective_id.injOn)
    simpa [defect, differences] using this
end ShortLaw
#print axioms ShortLaw.law_not_flexibly_stable
#print axioms ShortLaw.law_not_stable
