import Mathlib
/-! The law `(x ◇ y) ◇ (z ◇ w) = (x ◇ (z ◇ w)) ◇ y` is unstable, even though its near models satisfy
every equation that holds in all finite models of the law.
AI-assisted proof (Claude).
Main theorem: `CentralLaw.law_not_flexibly_stable`. -/
namespace CentralLaw

/-- Right multiplication by a product commutes with every right multiplication. -/
def Law {α : Type*} (f : α → α → α) : Prop := ∀ x y z w, f (f x y) (f z w) = f (f x (f z w)) y

/-! ### The near models -/
/-- Points, translations, swaps, and a sink. -/
inductive El (n : ℕ) where
  | pt : ZMod n → El n
  | tr : ZMod n → El n
  | sw : ZMod n → El n
  | sink : El n
deriving DecidableEq

def El.equiv (n : ℕ) : El n ≃ (ZMod n ⊕ ZMod n ⊕ ZMod n) ⊕ Unit where
  toFun
    | .pt x => .inl (.inl x)
    | .tr x => .inl (.inr (.inl x))
    | .sw x => .inl (.inr (.inr x))
    | .sink => .inr ()
  invFun
    | .inl (.inl x) => .pt x
    | .inl (.inr (.inl x)) => .tr x
    | .inl (.inr (.inr x)) => .sw x
    | .inr () => .sink
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (x | x | x) | x <;> rfl
instance (n : ℕ) [NeZero n] : Fintype (El n) := Fintype.ofEquiv _ (El.equiv n).symm
theorem El.card (n : ℕ) [NeZero n] : Fintype.card (El n) = 3 * n + 1 := by
  rw [Fintype.card_congr (El.equiv n)]; simp [ZMod.card]; ring

variable (q : ℕ) [NeZero q]
/-- Swap the first two quarters of `ZMod (4 q)`. -/
def swF (x : ZMod (4 * q)) : ZMod (4 * q) :=
  if x.val < q then x + q else if x.val < 2 * q then x - q else x

theorem q_pos : 0 < q := NeZero.pos q
theorem val_q : ((q : ZMod (4 * q))).val = q := ZMod.val_cast_of_lt (by have := q_pos q; omega)
theorem val_add_q (x : ZMod (4 * q)) (h : x.val < 3 * q) : (x + q).val = x.val + q := by
  rw [ZMod.val_add_of_lt (by rw [val_q]; omega), val_q]
theorem val_sub_q (x : ZMod (4 * q)) (h : q ≤ x.val) : (x - q).val = x.val - q := by
  rw [ZMod.val_sub (by rw [val_q]; exact h), val_q]
theorem val_swF (x : ZMod (4 * q)) : (swF q x).val =
    if x.val < q then x.val + q else if x.val < 2 * q then x.val - q else x.val := by
  have := q_pos q
  unfold swF
  split_ifs with h1 h2
  · exact val_add_q q x (by omega)
  · exact val_sub_q q x (by omega)
  · rfl
theorem swF_invol : Function.Involutive (swF q) := by
  intro x
  have := q_pos q
  apply ZMod.val_injective
  rw [val_swF, val_swF]
  split_ifs <;> omega
def sw : Equiv.Perm (ZMod (4 * q)) := (swF_invol q).toPerm

theorem sw_far (x : ZMod (4 * q)) : sw q (x + ((2 * q : ℕ) : ZMod (4 * q))) ≠
    sw q x + ((2 * q : ℕ) : ZMod (4 * q)) := by
  have hq := q_pos q
  have h2 : (((2 * q : ℕ) : ZMod (4 * q))).val = 2 * q := ZMod.val_cast_of_lt (by omega)
  have hlt := ZMod.val_lt x
  have key : ∀ y : ZMod (4 * q), (y + ((2 * q : ℕ) : ZMod (4 * q))).val =
      if y.val < 2 * q then y.val + 2 * q else y.val - 2 * q := by
    intro y
    have := ZMod.val_lt y
    rw [ZMod.val_add, h2]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  intro h
  have h := congrArg ZMod.val h
  change (swF q _).val = (swF q x + _).val at h
  rw [key, val_swF, val_swF, key] at h
  split_ifs at h <;> omega

/-- The central letter. -/
def T : Equiv.Perm (ZMod (4 * q)) := Equiv.addRight 1

theorem sw_near (x : ZMod (4 * q)) (h : sw q (T q x) ≠ T q (sw q x)) :
    x = ((q - 1 : ℕ) : ZMod (4 * q)) ∨ x = ((2 * q - 1 : ℕ) : ZMod (4 * q)) ∨
      x = ((4 * q - 1 : ℕ) : ZMod (4 * q)) := by
  have hq := q_pos q
  have hlt := ZMod.val_lt x
  by_contra hc
  rw [not_or, not_or] at hc
  have hv : ∀ k : ℕ, k < 4 * q → x ≠ (k : ZMod (4 * q)) → x.val ≠ k := by
    intro k hk hx h'
    apply hx
    rw [← h', ZMod.natCast_zmod_val]
  have h1 := hv _ (by omega) hc.1
  have h2 := hv _ (by omega) hc.2.1
  have h3 := hv _ (by omega) hc.2.2
  have hone : (1 : ZMod (4 * q)).val = 1 := by
    have := ZMod.val_cast_of_lt (n := 4 * q) (a := 1) (by omega)
    simpa using this
  have key : ∀ y : ZMod (4 * q), y.val + 1 < 4 * q → (y + 1).val = y.val + 1 := by
    intro y hy
    rw [ZMod.val_add_of_lt (by rw [hone]; exact hy), hone]
  apply h
  change swF q (x + 1) = swF q x + 1
  apply ZMod.val_injective
  have e1 := key x (by omega)
  have e2 := val_swF q x
  rw [val_swF, e1, key _ (by rw [e2]; split_ifs <;> omega), e2]
  split_ifs <;> omega

/-- How an element acts on points from the right. -/
def R : El (4 * q) → Equiv.Perm (ZMod (4 * q))
  | .tr y => Equiv.addRight y
  | .sw _ => sw q
  | _ => T q
/-- The near model. -/
def op : El (4 * q) → El (4 * q) → El (4 * q)
  | .pt x, b => .pt (R q b x)
  | _, _ => .sink

/-! ### Distance -/
/-- Pairs at which the partial map `φ`, defined on `A`, fails to respect the operations. -/
def defect {M N : Type*} [Fintype M] [DecidableEq M] [DecidableEq N] (f : M → M → M)
    (g : N → N → N) (A : Finset M) (φ : M → N) : Finset (M × M) :=
  Finset.univ.filter fun p => ¬ (p.1 ∈ A ∧ p.2 ∈ A ∧ f p.1 p.2 ∈ A ∧
    φ (f p.1 p.2) = g (φ p.1) (φ p.2))

theorem mf {α : Type*} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p i s ↔ a ∈ s ∧ p a := Finset.mem_filter

/-- Double counting: many rows with few entries. -/
theorem sum_rows {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {M : Type*} [DecidableEq M] (D : Finset (M × M)) (F : X × Y → M × M) (hF : Function.Injective F) :
    ∑ x, (Finset.univ.filter fun y : Y => F (x, y) ∈ D).card ≤ D.card := by
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun p => F (p.1, p.2))
  · intro p hp; exact (mf.mp (Finset.mem_sigma.mp hp).2).2
  · rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    have := hF h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this; rfl

theorem core {N : Type*} [DecidableEq N] (g : N → N → N) (hg : Law g)
    (A : Finset (El (4 * q))) (φ : El (4 * q) → N) (hφ : Set.InjOn φ A) :
    (4 * q) * (4 * q) ≤ 19 * (defect (op q) g A φ).card := by
  by_contra hcon
  rw [not_le] at hcon
  set D := defect (op q) g A φ
  have hq := q_pos q
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * q := ⟨_, rfl⟩
  have hcard : Fintype.card (ZMod (4 * q)) = n := by rw [ZMod.card, hn]
  have hn0 : 0 < n := by omega
  replace hcon : 19 * D.card < n * n := by rw [hn]; exact hcon
  have hD : ∀ x y, (x, y) ∉ D → x ∈ A ∧ op q x y ∈ A ∧ φ (op q x y) = g (φ x) (φ y) := by
    intro x y h
    by_contra h'
    exact h (mf.mpr ⟨Finset.mem_univ _, fun h'' => h' ⟨h''.1, h''.2.2⟩⟩)
  -- numbers of bad entries
  let c : ZMod (4 * q) → ℕ := fun t => (Finset.univ.filter fun x => (El.pt x, El.pt t) ∈ D).card
  let r : ZMod (4 * q) → ℕ := fun x => (Finset.univ.filter fun t => (El.pt x, El.pt t) ∈ D).card
  let s : ZMod (4 * q) → ℕ := fun t => (Finset.univ.filter fun x => (El.pt x, El.sw t) ∈ D).card
  let d : ZMod (4 * q) → ℕ := fun x => (Finset.univ.filter fun t => (El.pt x, El.tr t) ∈ D).card
  have hc : ∑ t, c t ≤ D.card := sum_rows D (fun p => (El.pt p.2, El.pt p.1)) (by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h; simpa [and_comm] using h)
  have hr : ∑ t, r t ≤ D.card := sum_rows D (fun p => (El.pt p.1, El.pt p.2)) (by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h; simpa using h)
  have hs : ∑ t, s t ≤ D.card := sum_rows D (fun p => (El.pt p.2, El.sw p.1)) (by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h; simpa [and_comm] using h)
  have hd : ∑ t, d t ≤ D.card := sum_rows D (fun p => (El.pt p.1, El.tr p.2)) (by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h; simpa using h)
  have pick : ∀ e : ZMod (4 * q) → ℕ, ∑ t, e t ≤ 19 * D.card → ∃ t, e t < n := by
    intro e he
    by_contra h
    push Not at h
    have h1 : ∑ _t : ZMod (4 * q), n ≤ ∑ t, e t := Finset.sum_le_sum fun t _ => h t
    rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at h1
    omega
  -- the central letter
  obtain ⟨t, ht⟩ := pick (fun t => 18 * c (T q t) + r t) (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp (T q) c]; omega)
  obtain ⟨w, hw⟩ : ∃ w, (El.pt t, El.pt w) ∉ D := by
    by_contra h
    push Not at h
    have : r t = n := by simp only [r]; rw [Finset.filter_true_of_mem fun w _ => h w, Finset.card_univ, hcard]
    omega
  obtain ⟨tt, htt⟩ : ∃ tt, tt = El.pt (T q t) := ⟨_, rfl⟩
  let τ : N → N := fun u => g u (φ tt)
  have hτ : ∀ u v, τ (g u v) = g (τ u) v := by
    intro u v
    have : φ tt = g (φ (.pt t)) (φ (.pt w)) := by rw [htt]; exact (hD _ _ hw).2.2
    simp only [τ]; rw [this]; exact hg u v _ _
  have hτj : ∀ j u v, τ^[j] (g u v) = g (τ^[j] u) v := by
    intro j
    induction j with
    | zero => intro u v; rfl
    | succ j ih => intro u v; rw [Function.iterate_succ_apply', ih, hτ, Function.iterate_succ_apply']
  -- a swap
  obtain ⟨p, hp⟩ := pick (fun t => 19 * s t) (by rw [← Finset.mul_sum]; omega)
  let P : ZMod (4 * q) → N := fun x => φ (.pt x)
  let Dj : ℕ → Finset (ZMod (4 * q)) := fun j =>
    Finset.univ.filter fun x => ¬ τ^[j] (P x) = P (x + (j : ZMod (4 * q)))
  let B : Finset (ZMod (4 * q)) := Finset.univ.filter fun x => n ≤ 5 * d x
  have hB : 19 * B.card ≤ 5 * n := by
    have h1 : ∑ x ∈ B, n ≤ ∑ x ∈ B, 5 * d x := Finset.sum_le_sum fun x hx => (mf.mp hx).2
    have h2 : ∑ x ∈ B, 5 * d x ≤ ∑ x, 5 * d x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_const, smul_eq_mul] at h1
    have h3 : ∑ x, 5 * d x = 5 * ∑ x, d x := (Finset.mul_sum _ _ _).symm
    have h4 : B.card * n ≤ 5 * D.card := by omega
    by_contra h
    push Not at h
    have h5 := Nat.mul_lt_mul_of_pos_right h hn0
    nlinarith
  -- amplification
  have amp : ∀ j x, x ∉ Dj j → x ∉ B → x + (j : ZMod (4 * q)) ∉ B → 5 * (Dj j).card < 2 * n := by
    intro j x hx h1 h2
    have hx : τ^[j] (P x) = P (x + (j : ZMod (4 * q))) := by
      by_contra h; exact hx (mf.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 : 5 * d x < n := by
      by_contra h; exact h1 (mf.mpr ⟨Finset.mem_univ _, not_lt.mp h⟩)
    have h2 : 5 * d (x + (j : ZMod (4 * q))) < n := by
      by_contra h; exact h2 (mf.mpr ⟨Finset.mem_univ _, not_lt.mp h⟩)
    have : (Dj j).card ≤ d x + d (x + (j : ZMod (4 * q))) := by
      refine le_trans ?_ (Finset.card_union_le _ _)
      apply Finset.card_le_card_of_injOn (fun y => y - x)
      · intro y hy
        by_contra h
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, mf, Finset.mem_univ, true_and,
          not_or] at h
        apply (mf.mp hy).2
        have e1 := (hD _ _ h.1).2.2
        have e2 := (hD _ _ h.2).2.2
        have e3 : op q (.pt x) (.tr (y - x)) = .pt y := by
          change El.pt (x + (y - x)) = _; congr 1; ring
        have e4 : op q (.pt (x + (j : ZMod (4 * q)))) (.tr (y - x)) = .pt (y + (j : ZMod (4 * q))) := by
          change El.pt (x + (j : ZMod (4 * q)) + (y - x)) = _; congr 1; ring
        rw [e3] at e1; rw [e4] at e2
        change τ^[j] (φ (.pt y)) = φ (.pt (y + (j : ZMod (4 * q))))
        rw [e1, hτj, e2]
        exact congrArg (g · _) hx
      · intro y _ y' _ h; exact sub_left_injective h
    omega
  have shift : ∀ (S : Finset (ZMod (4 * q))) (e : Equiv.Perm (ZMod (4 * q))),
      (Finset.univ.filter fun x => e x ∈ S).card = S.card := by
    intro S e
    rw [← Finset.card_map e.symm.toEmbedding (s := S)]
    congr 1
    ext x
    simp only [mf, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun h => ⟨_, h, by simp⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  have exists_out : ∀ S₁ S₂ S₃ S₄ : Finset (ZMod (4 * q)), S₁.card + S₂.card + S₃.card + S₄.card < n →
      ∃ x, x ∉ S₁ ∧ x ∉ S₂ ∧ x ∉ S₃ ∧ x ∉ S₄ := by
    intro S₁ S₂ S₃ S₄ h
    by_contra hx
    push Not at hx
    have : (Finset.univ : Finset (ZMod (4 * q))) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
      intro x _
      simp only [Finset.mem_union]
      by_contra h'
      simp only [not_or] at h'
      exact h'.2 (hx x h'.1.1.1 h'.1.1.2 h'.1.2)
    have := (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    rw [Finset.card_univ, hcard] at this
    omega
  have all : ∀ j, 5 * (Dj j).card < 2 * n := by
    intro j
    induction j with
    | zero =>
      have : Dj 0 = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro x _; simp
      rw [this]; simp only [Finset.card_empty]; omega
    | succ j ih =>
      let C : Finset (ZMod (4 * q)) := Finset.univ.filter fun x => (El.pt x, El.pt (T q t)) ∈ D
      have hC : C.card = c (T q t) := rfl
      have h1 := shift C (Equiv.addRight (j : ZMod (4 * q)))
      have h2 := shift B (Equiv.addRight ((j + 1 : ℕ) : ZMod (4 * q)))
      obtain ⟨x, x1, x2, x3, x4⟩ := exists_out (Dj j)
        (Finset.univ.filter fun x => Equiv.addRight (j : ZMod (4 * q)) x ∈ C) B
        (Finset.univ.filter fun x => Equiv.addRight ((j + 1 : ℕ) : ZMod (4 * q)) x ∈ B)
        (by rw [h1, h2]; omega)
      replace x2 : x + (j : ZMod (4 * q)) ∉ C := fun h => x2 (mf.mpr ⟨Finset.mem_univ _, h⟩)
      replace x4 : x + ((j + 1 : ℕ) : ZMod (4 * q)) ∉ B := fun h => x4 (mf.mpr ⟨Finset.mem_univ _, h⟩)
      refine amp (j + 1) x ?_ x3 x4
      intro h
      apply (mf.mp h).2
      have x1 : τ^[j] (P x) = P (x + (j : ZMod (4 * q))) := by
        by_contra h; exact x1 (mf.mpr ⟨Finset.mem_univ _, h⟩)
      rw [Function.iterate_succ_apply', x1]
      have x2 : (El.pt (x + (j : ZMod (4 * q))), El.pt (T q t)) ∉ D := fun h => x2 (mf.mpr ⟨Finset.mem_univ _, h⟩)
      have := (hD _ _ x2).2.2
      simp only [τ, P, htt]
      rw [← this]
      change φ (.pt (x + (j : ZMod (4 * q)) + 1)) = _
      push_cast; rw [add_assoc]
  -- the contradiction
  let h : ℕ := 2 * q
  let S : Finset (ZMod (4 * q)) := Finset.univ.filter fun x => (El.pt x, El.sw p) ∈ D
  have hS : S.card = s p := rfl
  have h1 := shift (Dj h) (sw q)
  have h2 := shift S (Equiv.addRight (h : ZMod (4 * q)))
  let O : Finset (ZMod (4 * q)) := Finset.univ.filter fun x => El.pt x ∉ A
  have hO : 19 * O.card < n := by
    have h1 : ∑ x ∈ O, n ≤ ∑ x ∈ O, r x := by
      apply Finset.sum_le_sum
      intro x hx
      have : r x = n := by
        simp only [r]
        rw [Finset.filter_true_of_mem fun w _ => by
          by_contra h'; exact (mf.mp hx).2 (hD _ _ h').1, Finset.card_univ, hcard]
      omega
    have h2 : ∑ x ∈ O, r x ≤ ∑ x, r x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_const, smul_eq_mul] at h1
    by_contra h
    push Not at h
    nlinarith
  have h3 := shift O ((sw q).trans (Equiv.addRight (h : ZMod (4 * q))))
  obtain ⟨x, x1, x2, x3, x4⟩ := exists_out (Dj h)
    (Finset.univ.filter fun x => sw q x ∈ Dj h) S
    ((Finset.univ.filter fun x => Equiv.addRight (h : ZMod (4 * q)) x ∈ S) ∪
      (Finset.univ.filter fun x => (sw q).trans (Equiv.addRight (h : ZMod (4 * q))) x ∈ O)) (by
    refine lt_of_le_of_lt (Nat.add_le_add_left (Finset.card_union_le _ _) _) ?_
    rw [h1, h2, h3]; have := all h; omega)
  rw [Finset.mem_union, not_or] at x4
  obtain ⟨x4, x5⟩ := x4
  simp only [mf, Finset.mem_univ, true_and, Equiv.coe_addRight, S, O, not_not, Equiv.trans_apply] at x2 x3 x4 x5
  have x1 : τ^[h] (P x) = P (x + (h : ZMod (4 * q))) := by
    by_contra h'; exact x1 (mf.mpr ⟨Finset.mem_univ _, h'⟩)
  have x2 : τ^[h] (P (sw q x)) = P (sw q x + (h : ZMod (4 * q))) := by
    by_contra h'; exact x2 (mf.mpr ⟨Finset.mem_univ _, h'⟩)
  have e1 := (hD _ _ x3).2.2
  have e2 := (hD _ _ x4).2
  change φ (.pt (sw q x)) = _ at e1
  change El.pt (sw q (x + _)) ∈ A ∧ φ (.pt (sw q (x + _))) = _ at e2
  have e3 : φ (.pt (sw q (x + (h : ZMod (4 * q))))) = φ (.pt (sw q x + (h : ZMod (4 * q)))) := by
    rw [e2.2]
    change g (P _) _ = P _
    rw [← x1, ← hτj, ← x2]
    exact congrArg _ e1.symm
  exact sw_far q x (El.pt.inj (hφ e2.1 x5 e3))

/-! ### Terms and consequences in finite models -/
/-- Terms in one binary operation with variables in `Fin m`. -/
inductive Term (m : ℕ) where
  | var : Fin m → Term m
  | mul : Term m → Term m → Term m

namespace Term
variable {m : ℕ}
/-- Evaluation of a term. -/
def eval {α : Type*} (f : α → α → α) (v : Fin m → α) : Term m → α
  | var i => v i
  | mul s t => f (s.eval f v) (t.eval f v)
def size : Term m → ℕ
  | var _ => 1
  | mul s t => s.size + t.size
/-- Leftmost variable. -/
def lead : Term m → Fin m
  | var i => i
  | mul s _ => s.lead
/-- The right factors that are variables, in order. -/
def args : Term m → List (Fin m)
  | var _ => []
  | mul s (var j) => s.args ++ [j]
  | mul s (mul _ _) => s.args
/-- The number of right factors that are products. -/
def prods : Term m → ℕ
  | var _ => 0
  | mul s (var _) => s.prods
  | mul s (mul _ _) => s.prods + 1
theorem size_pos : ∀ t : Term m, 0 < t.size
  | var _ => Nat.one_pos
  | mul s t => by have := s.size_pos; simp only [size]; omega
theorem args_prods_lt : ∀ t : Term m, t.args.length + t.prods < t.size
  | var _ => by simp [args, prods, size]
  | mul s (var j) => by have := args_prods_lt s; simp [args, prods, size]; omega
  | mul s (mul a b) => by
    have := args_prods_lt s; have := a.size_pos; have := b.size_pos
    simp only [args, prods, size]; omega
end Term
open Term

/-- `s = t` holds in every finite model of the law. -/
def FiniteConsequence {m : ℕ} (s t : Term m) : Prop :=
  ∀ (α : Type) [Finite α] (f : α → α → α), Law f → ∀ v : Fin m → α, s.eval f v = t.eval f v

/-! A finite model that separates terms with different normal forms. -/
section Sep
variable (m K : ℕ)
abbrev Sep := Fin m ⊕ ({l : List (Fin m) // l.length ≤ K} × Fin (K + 1))
instance : Finite {l : List (Fin m) // l.length ≤ K} := (List.finite_length_le (Fin m) K)
variable {m K}
def app (y : Sep m K) (p : {l : List (Fin m) // l.length ≤ K} × Fin (K + 1)) :
    {l : List (Fin m) // l.length ≤ K} × Fin (K + 1) :=
  match y with
  | .inl j => (if h : p.1.1.length < K then ⟨p.1.1 ++ [j], by simp; omega⟩ else p.1, p.2)
  | .inr _ => (p.1, if h : p.2.1 < K then ⟨p.2.1 + 1, by omega⟩ else p.2)
def nrm : Sep m K → {l : List (Fin m) // l.length ≤ K} × Fin (K + 1)
  | .inl j => (if h : 0 < K then ⟨[j], by simp; omega⟩ else ⟨[], by simp⟩, 0)
  | .inr p => p
def sepOp (a b : Sep m K) : Sep m K := .inr (app b (nrm a))
theorem sepLaw : Law (sepOp (m := m) (K := K)) := by
  intro x y z w
  rcases y with j | y <;> rfl
theorem sep_eval : ∀ s : Term m, s.size ≤ K → ∀ a b, s = mul a b →
    ∃ (h1 : (s.lead :: s.args).length ≤ K) (h2 : s.prods < K + 1),
      s.eval sepOp (Sum.inl : Fin m → Sep m K) = .inr (⟨_, h1⟩, ⟨_, h2⟩) := by
  intro s
  induction s with
  | var i => intro _ a b h; cases h
  | mul s t ihs _ =>
    intro hK a b _
    have hlt := args_prods_lt (mul s t)
    refine ⟨by simp only [List.length_cons]; omega, by omega, ?_⟩
    have hs := s.size_pos
    have ht := t.size_pos
    simp only [size] at hK
    -- normal form of the left factor
    have hl := args_prods_lt s
    have key : nrm (s.eval sepOp (Sum.inl : Fin m → Sep m K)) =
        (⟨s.lead :: s.args, by simp only [List.length_cons]; omega⟩, ⟨s.prods, by omega⟩) := by
      cases s with
      | var i =>
        have : 0 < K := by omega
        simp [eval, nrm, lead, args, prods, this]
      | mul a b =>
        obtain ⟨_, _, h⟩ := ihs (by omega) a b rfl
        rw [h]; rfl
    simp only [eval, sepOp, key]
    cases t with
    | var j =>
      have : s.args.length + 1 < K := by simp only [size] at hK; omega
      simp [eval, app, lead, args, prods, this]
    | mul a b =>
      have h1 := a.size_pos; have h2 := b.size_pos
      simp only [size] at hK
      have : s.prods < K := by omega
      simp [eval, sepOp, app, lead, args, prods, this]
end Sep

/-- What an equation true in all finite models must look like. -/
theorem consequence_shape {m : ℕ} {s t : Term m} (h : FiniteConsequence s t) :
    s = t ∨ ((∃ a b, s = mul a b) ∧ (∃ a b, t = mul a b) ∧
      s.lead = t.lead ∧ s.args = t.args ∧ s.prods = t.prods) := by
  have h0 := h (Sep m (s.size + t.size)) sepOp sepLaw Sum.inl
  have hs := sep_eval (K := s.size + t.size) s (by omega)
  have ht := sep_eval (K := s.size + t.size) t (by omega)
  cases s with
  | var i =>
    cases t with
    | var j => left; simp only [eval, Sum.inl.injEq] at h0; rw [h0]
    | mul c d => obtain ⟨_, _, e⟩ := ht c d rfl; rw [e] at h0; simp [eval] at h0
  | mul a b =>
    obtain ⟨_, _, e⟩ := hs a b rfl
    cases t with
    | var j => rw [e] at h0; simp [eval] at h0
    | mul c d =>
      obtain ⟨_, _, e'⟩ := ht c d rfl
      right
      rw [e, e'] at h0
      simp only [Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq, List.cons.injEq, Fin.mk.injEq] at h0
      exact ⟨⟨a, b, rfl⟩, ⟨c, d, rfl⟩, h0.1.1, h0.1.2, h0.2⟩

/-! ### Words of permutations -/
section Words
variable {X : Type*} [Fintype X] [DecidableEq X]
/-- Hamming distance. -/
def hd (P Q : Equiv.Perm X) : ℕ := (Finset.univ.filter fun x => P x ≠ Q x).card
theorem hd_tri (P Q S : Equiv.Perm X) : hd P S ≤ hd P Q + hd Q S := by
  unfold hd
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  simp only [Finset.mem_union, mf, Finset.mem_univ, true_and] at hx ⊢
  by_contra h
  simp only [not_or, not_not] at h
  exact hx (h.1.trans h.2)
theorem hd_left (P Q S : Equiv.Perm X) : hd (S * P) (S * Q) = hd P Q := by
  unfold hd; simp
theorem hd_right (P Q S : Equiv.Perm X) : hd (P * S) (Q * S) = hd P Q := by
  unfold hd
  rw [← Finset.card_map S.toEmbedding (s := Finset.univ.filter fun x => (P * S) x ≠ (Q * S) x)]
  congr 1
  ext x
  simp only [mf, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun h => ⟨S⁻¹ x, by simpa using h, by simp⟩⟩
theorem hd_self (P : Equiv.Perm X) : hd P P = 0 := by simp [hd]

variable {m : ℕ} (T : Equiv.Perm X) (r : Fin m → Equiv.Perm X)
/-- The word of a term. -/
def wd : Term m → Equiv.Perm X
  | var _ => 1
  | mul s (var j) => r j * wd s
  | mul s (mul _ _) => T * wd s
def argw (l : List (Fin m)) : Equiv.Perm X := l.foldl (fun P j => r j * P) 1

theorem comm_pow (c : ℕ) (P : Equiv.Perm X) (hP : hd (P * T) (T * P) ≤ c) (k : ℕ) :
    hd (P * T ^ k) (T ^ k * P) ≤ k * c := by
  induction k with
  | zero => simp [hd_self]
  | succ k ih =>
    refine (hd_tri _ (T ^ k * P * T) _).trans ?_
    rw [pow_succ, ← mul_assoc, hd_right, mul_assoc (T ^ k) P T, mul_assoc (T ^ k) T P, hd_left]
    rw [add_mul, one_mul]; exact Nat.add_le_add ih hP

theorem wd_near (c : ℕ) (hr : ∀ j, hd (r j * T) (T * r j) ≤ c) : ∀ s : Term m,
    hd (wd T r s) (T ^ s.prods * argw r s.args) ≤ s.size * s.size * c
  | var i => by simp [wd, prods, args, argw, hd_self]
  | mul s (var j) => by
    have ih := wd_near c hr s
    have h1 := comm_pow T c (r j) (hr j) s.prods
    have h2 := args_prods_lt s
    simp only [wd, prods, args, argw, List.foldl_append, List.foldl_cons, List.foldl_nil, size]
    refine (hd_tri _ (r j * (T ^ s.prods * argw r s.args)) _).trans ?_
    rw [hd_left, ← mul_assoc, ← mul_assoc]
    change _ + hd (r j * T ^ s.prods * argw r s.args) (T ^ s.prods * r j * argw r s.args) ≤ _
    rw [hd_right]
    have h3 : s.prods * c ≤ s.size * c := Nat.mul_le_mul_right _ (by omega)
    calc _ ≤ s.size * s.size * c + s.size * c := Nat.add_le_add ih (h1.trans h3)
      _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by nlinarith)
  | mul s (mul a b) => by
    have ih := wd_near c hr s
    simp only [wd, prods, args, size]
    rw [pow_succ', mul_assoc, hd_left]
    exact ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
end Words

/-! ### Violations in the near models -/
section Near
variable (q : ℕ) [NeZero q]

theorem R_comm (b : El (4 * q)) : hd (R q b * T q) (T q * R q b) ≤ 3 := by
  cases b with
  | sw y =>
    unfold hd
    refine (Finset.card_le_card (t := {((q - 1 : ℕ) : ZMod (4 * q)), ((2 * q - 1 : ℕ) : ZMod (4 * q)),
      ((4 * q - 1 : ℕ) : ZMod (4 * q))}) ?_).trans Finset.card_le_three
    intro x hx
    simpa using sw_near q x (mf.mp hx).2
  | tr y =>
    have : R q (.tr y) * T q = T q * R q (.tr y) := by
      ext x; simp only [R, T, Equiv.Perm.mul_apply, Equiv.coe_addRight, add_right_comm]
    rw [this, hd_self]; omega
  | pt y => rw [show R q (.pt y) = T q from rfl, hd_self]; omega
  | sink => rw [show R q .sink = T q from rfl, hd_self]; omega

theorem R_prod (a b : El (4 * q)) : R q (op q a b) = T q := by cases a <;> rfl

theorem eval_pt {m : ℕ} (v : Fin m → El (4 * q)) (x : ZMod (4 * q)) : ∀ s : Term m, v s.lead = .pt x →
    s.eval (op q) v = .pt (wd (T q) (fun j => R q (v j)) s x)
  | var i, h => h
  | mul s (var j), h => by simp only [eval, eval_pt v x s h, op, wd, Equiv.Perm.mul_apply]
  | mul s (mul a b), h => by
    rw [eval, eval_pt v x s h]
    change El.pt (R q (op q (a.eval (op q) v) (b.eval (op q) v)) _) = _
    rw [R_prod]; rfl
theorem eval_other {m : ℕ} (v : Fin m → El (4 * q)) : ∀ s : Term m, (∀ x, v s.lead ≠ .pt x) →
    ∀ a b, s = mul a b → s.eval (op q) v = .sink
  | var i, _, _, _, h => by cases h
  | mul s t, h, _, _, _ => by
    simp only [eval]
    cases s with
    | var i =>
      cases hv : v i with
      | pt x => exact absurd hv (h x)
      | _ => simp only [eval, hv, op]
    | mul a b => rw [eval_other v (mul a b) h a b rfl]; rfl

/-- Assignments at which an equation fails. -/
def violations {M : Type*} [Fintype M] [DecidableEq M] (f : M → M → M) {m : ℕ}
    (s t : Term m) : Finset (Fin m → M) :=
  Finset.univ.filter fun v => s.eval f v ≠ t.eval f v

theorem violations_le {m : ℕ} {s t : Term m} (h : FiniteConsequence s t) :
    (violations (op q) s t).card * (4 * q) ≤
      (3 * (s.size * s.size + t.size * t.size)) * (Fintype.card (El (4 * q))) ^ m := by
  rcases consequence_shape h with rfl | ⟨⟨a, b, hs⟩, ⟨c, d, ht⟩, hl, ha, hp⟩
  · simp [violations]
  set C := 3 * (s.size * s.size + t.size * t.size)
  have hM : 4 * q ≤ Fintype.card (El (4 * q)) := by rw [El.card]; omega
  -- fibres over the other variables
  let rest : (Fin m → El (4 * q)) → ({j // j ≠ s.lead} → El (4 * q)) := fun v j => v j.1
  have hfib : (violations (op q) s t).card ≤
      C * (Finset.univ : Finset ({j // j ≠ s.lead} → El (4 * q))).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := rest) (fun _ _ => Finset.mem_univ _)
    intro u _
    let r : Fin m → Equiv.Perm (ZMod (4 * q)) := fun j =>
      if hj : j ≠ s.lead then R q (u ⟨j, hj⟩) else R q (.pt 0)
    have hr : ∀ j, hd (r j * T q) (T q * r j) ≤ 3 := by
      intro j; simp only [r]; split_ifs <;> exact R_comm q _
    have hC : hd (wd (T q) r s) (wd (T q) r t) ≤ C := by
      have h1 := wd_near (T q) r 3 hr s
      have h2 := wd_near (T q) r 3 hr t
      have h3 : hd (T q ^ s.prods * argw r s.args) (wd (T q) r t) =
          hd (wd (T q) r t) (T q ^ t.prods * argw r t.args) := by
        rw [ha, hp]; unfold hd; simp only [ne_comm]
      refine (hd_tri _ (T q ^ s.prods * argw r s.args) _).trans ?_
      rw [h3]
      refine (Nat.add_le_add h1 h2).trans (le_of_eq ?_)
      simp only [C]; ring
    refine le_trans ?_ hC
    have hpt : ∀ v ∈ (violations (op q) s t).filter (fun v => rest v = u), ∃ x, v s.lead = .pt x ∧
        wd (T q) r s x ≠ wd (T q) r t x := by
      intro v hv
      obtain ⟨hv, hu⟩ := Finset.mem_filter.mp hv
      have hv := (mf.mp hv).2
      by_cases hx : ∃ x, v s.lead = .pt x
      · obtain ⟨x, hx⟩ := hx
        refine ⟨x, hx, ?_⟩
        have hrv : (fun j => R q (v j)) = r := by
          funext j
          simp only [r]
          split_ifs with hj
          · rw [← hu]
          · rw [not_not] at hj; rw [hj, hx]; rfl
        rw [eval_pt q v x s hx, eval_pt q v x t (by rw [← hl]; exact hx), hrv] at hv
        exact fun h => hv (congrArg _ h)
      · push Not at hx
        exact absurd ((eval_other q v s hx a b hs).trans
          (eval_other q v t (by rw [← hl]; exact hx) c d ht).symm) hv
    unfold hd
    apply Finset.card_le_card_of_injOn (fun v => match v s.lead with | .pt x => x | _ => 0)
    · intro v hv
      obtain ⟨x, h1, h2⟩ := hpt v hv
      simp only [h1]
      exact mf.mpr ⟨Finset.mem_univ _, h2⟩
    · intro v hv v' hv' he
      obtain ⟨x, h1, -⟩ := hpt v hv
      obtain ⟨x', h1', -⟩ := hpt v' hv'
      simp only [h1, h1'] at he
      have hu := (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hv').2.symm
      funext j
      by_cases hj : j = s.lead
      · rw [hj, h1, h1', he]
      · exact congrFun hu ⟨j, hj⟩
  have hcard : (Finset.univ : Finset ({j // j ≠ s.lead} → El (4 * q))).card * Fintype.card (El (4 * q)) =
      (Fintype.card (El (4 * q))) ^ m := by
    have := Fintype.card_congr (Equiv.funSplitAt s.lead (El (4 * q)))
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at this
    rw [this, Finset.card_univ, mul_comm]
  calc _ ≤ (C * (Finset.univ : Finset ({j // j ≠ s.lead} → El (4 * q))).card) *
        Fintype.card (El (4 * q)) := Nat.mul_le_mul hfib hM
    _ = _ := by rw [mul_assoc, hcard]
end Near

/-- **A law that is unstable together with everything true in its finite models.**
The law is `(x ◇ y) ◇ (z ◇ w) = (x ◇ (z ◇ w)) ◇ y`. There is a sequence of finite sets `M k` with
operations `f k` such that
* every equation `s = t` that holds in all *finite* models of the law (in particular the law itself
  and all its algebraic consequences) fails in `M k` on a fraction of the assignments that tends
  to `0`;
* for every model `N` of the law, finite or infinite, and every injective partial map `φ`
  (defined on `A`) into `N`, `φ` fails to respect the operation on at least a fraction `1/200` of
  all pairs. -/
theorem law_not_flexibly_stable :
    ∃ (M : ℕ → Type) (_ : ∀ k, Fintype (M k)) (_ : ∀ k, DecidableEq (M k))
      (f : ∀ k, M k → M k → M k), (∀ k, k ≤ Fintype.card (M k)) ∧
      (∀ (m : ℕ) (s t : Term m), FiniteConsequence s t →
        Filter.Tendsto (fun k => ((violations (f k) s t).card : ℝ) / (Fintype.card (M k) : ℝ) ^ m)
          Filter.atTop (nhds 0)) ∧
      ∀ (k : ℕ) (N : Type) [DecidableEq N] (g : N → N → N), Law g →
        ∀ (A : Finset (M k)) (φ : M k → N), Set.InjOn φ A →
          (Fintype.card (M k) : ℝ) ^ 2 / 200 ≤ ((defect (f k) g A φ).card : ℝ) := by
  refine ⟨fun k => El (4 * (k + 2)), fun k => inferInstance, fun k => inferInstance,
    fun k => op (k + 2), fun k => by rw [El.card]; omega, ?_, ?_⟩
  · intro m s t h
    set C := 3 * (s.size * s.size + t.size * t.size) with hC
    refine squeeze_zero (g := fun k : ℕ => (C : ℝ) * (1 / ((k : ℝ) + 1))) (fun k => by positivity)
      (fun k => ?_) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C : ℝ))
    have h1 := violations_le (k + 2) h
    have h2 : ((violations (op (k + 2)) s t).card : ℝ) * (4 * ((k : ℝ) + 2)) ≤
        C * (Fintype.card (El (4 * (k + 2))) : ℝ) ^ m := by exact_mod_cast h1
    have h3 : (0 : ℝ) < (Fintype.card (El (4 * (k + 2))) : ℝ) ^ m := by
      have : 0 < Fintype.card (El (4 * (k + 2))) := by rw [El.card]; omega
      positivity
    rw [div_le_iff₀ h3, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h2
    exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (Nat.cast_nonneg _)
  · intro k N _ g hg A φ hφ
    have h1 := core (k + 2) g hg A φ hφ
    have h2 : (Fintype.card (El (4 * (k + 2)))) ^ 2 ≤ 200 * (defect (op (k + 2)) g A φ).card := by
      rw [El.card]
      nlinarith
    rw [div_le_iff₀ (by norm_num)]
    have h3 : ((Fintype.card (El (4 * (k + 2))) : ℝ)) ^ 2 ≤
        200 * ((defect (op (k + 2)) g A φ).card : ℝ) := by exact_mod_cast h2
    linarith

/-- The law as a pair of terms. -/
def lawL : Term 4 := mul (mul (var 0) (var 1)) (mul (var 2) (var 3))
def lawR : Term 4 := mul (mul (var 0) (mul (var 2) (var 3))) (var 1)
theorem law_consequence : FiniteConsequence lawL lawR := fun _ _ _ h v => h (v 0) (v 1) (v 2) (v 3)

/-- Table entries on which two operations differ. -/
def differences {M : Type*} [Fintype M] [DecidableEq M] (f g : M → M → M) : Finset (M × M) :=
  Finset.univ.filter fun q => f q.1 q.2 ≠ g q.1 q.2

/-- The same-set version: exact models exist on every set, and all of them are far away. -/
theorem law_not_stable (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M) (f : M → M → M), n ≤ Fintype.card M ∧
      ((violations f lawL lawR).card : ℝ) ≤ ε * (Fintype.card M : ℝ) ^ 4 ∧
      (∃ g : M → M → M, Law g) ∧
      ∀ g : M → M → M, Law g →
        (Fintype.card M : ℝ) ^ 2 / 200 ≤ ((differences f g).card : ℝ) := by
  obtain ⟨M, i1, i2, f, h1, h2, h3⟩ := law_not_flexibly_stable
  obtain ⟨k, hk, hk'⟩ := (((h2 4 _ _ law_consequence).eventually (gt_mem_nhds hε)).and
    (Filter.eventually_ge_atTop (n + 1))).exists
  refine ⟨M k, i1 k, i2 k, f k, by have := h1 k; omega, ?_, ⟨fun x _ => x, fun _ _ _ _ => rfl⟩,
    fun g hg => ?_⟩
  · have : (0 : ℝ) < (Fintype.card (M k) : ℝ) ^ 4 := by
      have : 0 < Fintype.card (M k) := by have := h1 k; omega
      positivity
    rw [div_lt_iff₀ this] at hk
    exact hk.le
  · have := h3 k (M k) g hg Finset.univ id (Function.injective_id.injOn)
    simpa [defect, differences] using this
end CentralLaw
#print axioms CentralLaw.law_not_flexibly_stable
#print axioms CentralLaw.law_not_stable
