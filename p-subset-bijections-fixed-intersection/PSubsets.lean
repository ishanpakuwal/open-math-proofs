import Mathlib

/-!
# Bijections of `p`-subsets fix an intersection size
(Gruslys, arXiv 1311.7082, Question 24).

Theorem A: all pairs with `r ≥ 3p-1` or `2r ≤ 3p+1`. Theorem B: the remaining pairs with `2p ≤ r` and `p ≤ 8`.
Corollary: all pairs with `1 ≤ min(p, r-p) ≤ 8`.

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed.

For Theorem A the Lean proof avoids the spectral theory of the Johnson scheme: if `f` fixes no intersection size, then every
permutation of the points agrees with `f` on exactly one `p`-set, and this makes `f` map the span of the
polytabloids to an orthogonal space, which is too large.

For Theorem B the eigenspaces, eigenvalues and multiplicities of the Johnson scheme are derived from scratch, and 28
exact integer certificates (found by linear programming) are checked in Lean's kernel.
-/

open Finset

namespace PSubsets

/-! ### Signs and polytabloids -/

def sgn {p : ℕ} (ε : Fin p → Bool) : ℝ := ∏ i, if ε i then -1 else 1

lemma sgn_xor {p : ℕ} (ε ζ : Fin p → Bool) : sgn (fun i => xor (ε i) (ζ i)) = sgn ε * sgn ζ := by
  unfold sgn; rw [← prod_mul_distrib]; refine prod_congr rfl fun i _ => ?_
  beta_reduce
  generalize ε i = a; generalize ζ i = b
  cases a <;> cases b <;> norm_num

lemma sgn_sq {p : ℕ} (ε : Fin p → Bool) : sgn ε * sgn ε = 1 := by
  rw [← sgn_xor]; simp [sgn]

/-- flip one coordinate -/
def e1 {p : ℕ} (i : Fin p) : Fin p → Bool := fun j => decide (j = i)

lemma sgn_e1 {p : ℕ} (i : Fin p) : sgn (e1 i) = -1 := by
  unfold sgn e1; simp

def xorEquiv {p : ℕ} (ζ : Fin p → Bool) : (Fin p → Bool) ≃ (Fin p → Bool) where
  toFun ε := fun i => xor (ε i) (ζ i)
  invFun ε := fun i => xor (ε i) (ζ i)
  left_inv ε := by funext i; simp
  right_inv ε := by funext i; simp

lemma cancel {p : ℕ} (i : Fin p) (F : (Fin p → Bool) → ℝ) (h : ∀ ζ, F (xorEquiv (e1 i) ζ) = F ζ) : ∑ ζ, sgn ζ * F ζ = 0 := by
  have h1 := Equiv.sum_comp (xorEquiv (e1 i)) (fun ζ => sgn ζ * F ζ)
  have h2 : ∀ ζ, sgn (xorEquiv (e1 i) ζ) = - sgn ζ := fun ζ => by
    show sgn (fun j => xor (ζ j) (e1 i j)) = _; rw [sgn_xor, sgn_e1]; ring
  simp only [h, h2, neg_mul, sum_neg_distrib] at h1
  linarith

/-- transversal of the pairs `φ(i,false), φ(i,true)` -/
def tb {α : Type*} [DecidableEq α] {p : ℕ} (φ : Fin p × Bool → α) (ε : Fin p → Bool) : Finset α := univ.image fun i => φ (i, ε i)

lemma tb_card {α : Type*} [DecidableEq α] {p : ℕ} {φ : Fin p × Bool → α} (h : Function.Injective φ) (ε : Fin p → Bool) : #(tb φ ε) = p := by
  unfold tb; rw [card_image_of_injective _ (fun i j e => (Prod.ext_iff.mp (h e)).1)]; simp

/-! ### The dimension bound -/

lemma choose_drop {r p : ℕ} (h : r ≤ 2*p+1) : r.choose (p+1) ≤ r.choose p := by
  have h1 := Nat.choose_succ_right_eq r p
  by_contra h2; push Not at h2
  have h3 : r.choose p * (r-p) ≤ r.choose p * (p+1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : r.choose p * (p+1) < r.choose (p+1) * (p+1) := Nat.mul_lt_mul_of_pos_right h2 (by omega)
  omega

/-- number of `(p-1)`-subsets, `0` for `p = 0` -/
def ch (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => r.choose p

lemma determine (r : ℕ) : ∀ p : ℕ, ∃ B : Finset (Finset ℕ), B ⊆ powersetCard p (range r) ∧ #B ≤ ch r p ∧
    ∀ h : Finset ℕ → ℝ, (∀ φ : Fin p × Bool → ℕ, Function.Injective φ → (∀ q, φ q < r) → ∑ ε, sgn ε * h (tb φ ε) = 0) →
      (∀ b ∈ B, h b = 0) → ∀ x ∈ powersetCard p (range r), h x = 0 := by
  have zero : ∀ r : ℕ, ∃ B : Finset (Finset ℕ), B ⊆ powersetCard 0 (range r) ∧ #B ≤ ch r 0 ∧
      ∀ h : Finset ℕ → ℝ, (∀ φ : Fin 0 × Bool → ℕ, Function.Injective φ → (∀ q, φ q < r) → ∑ ε, sgn ε * h (tb φ ε) = 0) →
      (∀ b ∈ B, h b = 0) → ∀ x ∈ powersetCard 0 (range r), h x = 0 := by
    intro r
    refine ⟨∅, by simp, by simp, fun h h1 _ x hx => ?_⟩
    have := h1 (fun q => q.1.elim0) (fun q => q.1.elim0) (fun q => q.1.elim0)
    rw [Fintype.sum_unique] at this
    rw [powersetCard_zero, mem_singleton] at hx
    rw [hx]; simpa [sgn, tb] using this
  have small : ∀ r p : ℕ, r ≤ 2*p+1 → ∃ B : Finset (Finset ℕ), B ⊆ powersetCard (p+1) (range r) ∧ #B ≤ ch r (p+1) ∧
      ∀ h : Finset ℕ → ℝ, (∀ φ : Fin (p+1) × Bool → ℕ, Function.Injective φ → (∀ q, φ q < r) → ∑ ε, sgn ε * h (tb φ ε) = 0) →
      (∀ b ∈ B, h b = 0) → ∀ x ∈ powersetCard (p+1) (range r), h x = 0 := fun r p hr =>
    ⟨powersetCard (p+1) (range r), subset_rfl, by rw [card_powersetCard, card_range]; exact choose_drop hr, fun h _ h2 x hx => h2 x hx⟩
  induction r with
  | zero =>
    intro p; rcases p with _ | p
    · exact zero 0
    · exact small 0 p (by omega)
  | succ r ih =>
    intro p
    rcases p with _ | p
    · exact zero _
    by_cases hr : r+1 ≤ 2*p+1
    · exact small _ p hr
    push Not at hr
    obtain ⟨B1, s1, c1, d1⟩ := ih (p+1)
    obtain ⟨B2, s2, c2, d2⟩ := ih p
    refine ⟨B1 ∪ B2.image (insert r), ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with h | h
      · have := mem_powersetCard.mp (s1 h)
        exact mem_powersetCard.mpr ⟨this.1.trans (range_subset_range.mpr (Nat.le_succ r)), this.2⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
        have := mem_powersetCard.mp (s2 hy)
        have hn : r ∉ y := fun hh => by have := mem_range.mp (this.1 hh); omega
        refine mem_powersetCard.mpr ⟨?_, by rw [card_insert_of_notMem hn, this.2]⟩
        intro z hz
        rcases mem_insert.mp hz with rfl | h
        · simp
        · have := mem_range.mp (this.1 h); exact mem_range.mpr (by omega)
    · refine (card_union_le _ _).trans ((add_le_add c1 (card_image_le.trans c2)).trans (le_of_eq ?_))
      rcases p with _ | p
      · simp [ch]
      · show r.choose (p+1) + r.choose p = (r+1).choose (p+1)
        rw [Nat.choose_succ_succ]; ring
    · intro h h1 h2
      have k1 : ∀ x ∈ powersetCard (p+1) (range r), h x = 0 :=
        d1 h (fun φ i l => h1 φ i (fun q => (l q).trans (Nat.lt_succ_self r))) (fun b hb => h2 b (mem_union_left _ hb))
      have k2 : ∀ x ∈ powersetCard p (range r), h (insert r x) = 0 := by
        apply d2 (fun x => h (insert r x)) ?_ (fun b hb => h2 _ (mem_union_right _ (mem_image_of_mem _ hb)))
        intro φ i l
        obtain ⟨a, ha, ha'⟩ : ∃ a ∈ range r, a ∉ univ.image φ := by
          by_contra hh; push Not at hh
          have h5 := card_le_card (show range r ⊆ univ.image φ from fun a ha => hh a ha)
          rw [card_range] at h5
          have h6 := h5.trans card_image_le
          simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h6; omega
        have ha0 := mem_range.mp ha
        have ha1 : ∀ q, φ q ≠ a := fun q e => ha' (mem_image.mpr ⟨q, mem_univ _, e⟩)
        let ψ : Fin (p+1) × Bool → ℕ := fun q => Fin.cases (motive := fun _ => ℕ) (if q.2 then r else a) (fun i => φ (i, q.2)) q.1
        have p0 : ∀ b, ψ (0, b) = if b then r else a := fun _ => rfl
        have p1 : ∀ i b, ψ (Fin.succ i, b) = φ (i, b) := fun _ _ => rfl
        have hψ : Function.Injective ψ := by
          rintro ⟨x, b⟩ ⟨y, c⟩
          refine Fin.cases ?_ (fun x => ?_) x <;> refine Fin.cases ?_ (fun y => ?_) y
          · rw [p0, p0]; cases b <;> cases c <;> simp <;> omega
          · rw [p0, p1]; intro e; exfalso
            cases b
            · exact ha1 _ e.symm
            · have := l (y, c); simp at e; omega
          · rw [p0, p1]; intro e; exfalso
            cases c
            · exact ha1 _ e
            · have := l (x, b); simp at e; omega
          · rw [p1, p1]; intro e
            have := i e; simp only [Prod.mk.injEq] at this ⊢; exact ⟨by rw [this.1], this.2⟩
        have hl : ∀ q, ψ q < r+1 := by
          rintro ⟨x, b⟩
          refine Fin.cases ?_ (fun x => ?_) x
          · rw [p0]; split_ifs <;> omega
          · rw [p1]; exact (l _).trans (Nat.lt_succ_self r)
        have key := h1 ψ hψ hl
        rw [← (Fin.consEquiv fun _ : Fin (p+1) => Bool).sum_comp, Fintype.sum_prod_type] at key
        have t : ∀ b (ε : Fin p → Bool), tb ψ (Fin.cons b ε : Fin (p+1) → Bool) = insert (if b then r else a) (tb φ ε) := by
          intro b ε; unfold tb
          ext z
          simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, p0, p1]
          exact or_congr_left eq_comm
        have s : ∀ b (ε : Fin p → Bool), sgn (Fin.cons b ε : Fin (p+1) → Bool) = (if b then -1 else 1) * sgn ε := by
          intro b ε; unfold sgn; rw [Fin.prod_univ_succ]; simp
        simp only [Fintype.sum_bool, Fin.consEquiv_apply, t, s, if_true, if_false, Bool.false_eq_true, one_mul, neg_mul, sum_neg_distrib] at key
        have z : ∀ ε, h (insert a (tb φ ε)) = 0 := by
          intro ε
          apply k1
          have hn : a ∉ tb φ ε := by
            unfold tb; simp only [mem_image, mem_univ, true_and, not_exists]; exact fun j => ha1 _
          refine mem_powersetCard.mpr ⟨?_, by rw [card_insert_of_notMem hn, tb_card i]⟩
          intro z hz
          rcases mem_insert.mp hz with rfl | h
          · exact ha
          · obtain ⟨j, _, rfl⟩ := mem_image.mp h; exact mem_range.mpr (l _)
        simp only [z, mul_zero, sum_const_zero, add_zero, neg_eq_zero] at key
        exact key
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_powersetCard.mp hx
      by_cases hr' : r ∈ x
      · rw [← insert_erase hr']
        apply k2
        refine mem_powersetCard.mpr ⟨fun z hz => ?_, by rw [card_erase_of_mem hr', hx2]; rfl⟩
        have h3 := mem_erase.mp hz
        have := mem_range.mp (hx1 h3.2); exact mem_range.mpr (by omega)
      · apply k1
        refine mem_powersetCard.mpr ⟨fun z hz => ?_, hx2⟩
        have := mem_range.mp (hx1 hz)
        have h4 : z ≠ r := fun e => hr' (e ▸ hz)
        exact mem_range.mpr (by omega)

/-! ### Main argument -/

/-- the `p`-subsets of an `r`-set -/
abbrev Sub (r p : ℕ) := {s : Finset (Fin r) // #s = p}

/-- a permutation acting on `p`-subsets -/
def act {r p : ℕ} (g : Equiv.Perm (Fin r)) (x : Sub r p) : Sub r p := ⟨x.1.image g, by rw [card_image_of_injective _ g.injective, x.2]⟩

lemma act_mul {r p : ℕ} (g h : Equiv.Perm (Fin r)) (x : Sub r p) : act (g*h) x = act g (act h x) := by
  apply Subtype.ext; show x.1.image (g*h) = (x.1.image h).image g
  rw [image_image]; rfl

lemma act_one {r p : ℕ} (x : Sub r p) : act 1 x = x := by
  apply Subtype.ext; show x.1.image (1 : Equiv.Perm (Fin r)) = x.1; ext; simp

lemma act_trans {r p : ℕ} (x y : Sub r p) : ∃ g, act g x = y := by
  have hc : Fintype.card {a // a ∈ x.1} = Fintype.card {a // a ∈ y.1} := by simp [x.2, y.2]
  let e := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, Subtype.ext ?_⟩
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    exact e.extendSubtype_mem a ha
  · rw [(act _ x).2, y.2]

/-- if `f` fixes no intersection size, every permutation agrees with `f` exactly once -/
lemma agree {r p : ℕ} (f : Sub r p → Sub r p) (hf : ∀ x y, x ≠ y → #((f x).1 ∩ (f y).1) ≠ #(x.1 ∩ y.1)) (x0 : Sub r p) (g : Equiv.Perm (Fin r)) :
    #(univ.filter fun x => f x = act g x) = 1 := by
  have le1 : ∀ g : Equiv.Perm (Fin r), #(univ.filter fun x => f x = act g x) ≤ 1 := by
    intro g
    rw [card_le_one]
    intro x hx y hy
    by_contra hne
    apply hf x y hne
    rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2]
    show #(x.1.image g ∩ y.1.image g) = _
    rw [← image_inter _ _ g.injective, card_image_of_injective _ g.injective]
  have tot : ∑ g : Equiv.Perm (Fin r), #(univ.filter fun x => f x = act g x) = Fintype.card (Equiv.Perm (Fin r)) := by
    simp only [card_filter]
    rw [sum_comm]
    have : ∀ x : Sub r p, (∑ g : Equiv.Perm (Fin r), if f x = act g x then 1 else 0) = ∑ g : Equiv.Perm (Fin r), if act g x = x then 1 else 0 := by
      intro x
      obtain ⟨k, hk⟩ := act_trans x (f x)
      rw [← Equiv.sum_comp (Equiv.mulLeft k)]
      refine sum_congr rfl fun g _ => ?_
      rw [Equiv.coe_mulLeft, act_mul, ← hk]
      congr 1
      refine propext ⟨fun e => ?_, fun e => by rw [e]⟩
      have := congrArg (act k⁻¹) e
      rw [← act_mul, ← act_mul, inv_mul_cancel, act_one, act_one] at this; exact this.symm
    rw [sum_congr rfl fun x _ => this x]
    -- the same count for `f` constant
    have const : ∀ x y : Sub r p, (∑ g : Equiv.Perm (Fin r), if act g y = y then 1 else 0) = ∑ g : Equiv.Perm (Fin r), if act g x = y then 1 else 0 := by
      intro x y
      obtain ⟨k, hk⟩ := act_trans x y
      rw [← Equiv.sum_comp (Equiv.mulRight k) (fun g => if act g x = y then 1 else 0)]
      refine sum_congr rfl fun g _ => ?_
      rw [Equiv.coe_mulRight, act_mul, hk]
    rw [sum_congr rfl fun y _ => const x0 y, sum_comm]
    simp
  have : ∑ g : Equiv.Perm (Fin r), #(univ.filter fun x => f x = act g x) = ∑ _g : Equiv.Perm (Fin r), 1 := by rw [tot]; simp
  exact (sum_eq_sum_iff_of_le fun g _ => le1 g).mp this g (mem_univ g)

/-! ### Flipping pairs -/

def flip {p : ℕ} (ζ : Fin p → Bool) : Equiv.Perm (Fin p × Bool) where
  toFun q := (q.1, xor q.2 (ζ q.1))
  invFun q := (q.1, xor q.2 (ζ q.1))
  left_inv q := by simp
  right_inv q := by simp

variable {r p : ℕ}

noncomputable def fl (φ : Fin p × Bool ↪ Fin r) (ζ : Fin p → Bool) : Equiv.Perm (Fin r) := (flip ζ).viaEmbedding φ

lemma fl_apply (φ : Fin p × Bool ↪ Fin r) (ζ : Fin p → Bool) (i : Fin p) (b : Bool) : fl φ ζ (φ (i, b)) = φ (i, xor b (ζ i)) :=
  Equiv.Perm.viaEmbedding_apply _ _ _

lemma fl_mul (φ : Fin p × Bool ↪ Fin r) (ζ η : Fin p → Bool) : fl φ (xorEquiv η ζ) = fl φ ζ * fl φ η := by
  have h : flip (xorEquiv η ζ) = flip ζ * flip η := by
    ext q
    · rfl
    · show xor q.2 (xor (ζ q.1) (η q.1)) = xor (xor q.2 (η q.1)) (ζ q.1)
      cases q.2 <;> cases ζ q.1 <;> cases η q.1 <;> rfl
  unfold fl
  rw [h, ← Equiv.Perm.viaEmbeddingHom_apply, map_mul]; rfl

/-- transversals as `p`-sets -/
def Tr (φ : Fin p × Bool ↪ Fin r) (ε : Fin p → Bool) : Sub r p := ⟨tb φ ε, tb_card φ.injective ε⟩

lemma Tr_inj (φ : Fin p × Bool ↪ Fin r) : Function.Injective (Tr φ) := by
  intro ε η h
  funext i
  have h1 : φ (i, ε i) ∈ tb φ η := by
    have := congrArg Subtype.val h
    change tb φ ε = tb φ η at this
    rw [← this]; exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨j, _, hj⟩ := mem_image.mp h1
  have := φ.injective hj
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, h2⟩ := this; exact h2.symm

lemma act_fl_Tr (φ : Fin p × Bool ↪ Fin r) (ζ ε : Fin p → Bool) : act (fl φ ζ) (Tr φ ε) = Tr φ (xorEquiv ζ ε) := by
  apply Subtype.ext
  show (tb φ ε).image (fl φ ζ) = tb φ _
  unfold tb; rw [image_image]
  refine image_congr fun i _ => ?_
  exact fl_apply φ ζ i (ε i)

lemma act_fl_fix' {k : ℕ} (φ : Fin k × Bool ↪ Fin r) (i : Fin k) (x : Finset (Fin r)) (h : φ (i, false) ∈ x ↔ φ (i, true) ∈ x) :
    x.image (fl φ (e1 i)) = x := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    by_cases hr : a ∈ Set.range φ
    · obtain ⟨⟨j, b⟩, rfl⟩ := hr
      rw [fl_apply]
      by_cases hj : j = i
      · subst hj
        cases b
        · simpa [e1] using h.mp ha
        · simpa [e1] using h.mpr ha
      · simpa [e1, hj] using ha
    · have : fl φ (e1 i) a = a := Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hr
      rw [this]; exact ha
  · rw [card_image_of_injective _ (fl φ (e1 i)).injective]

lemma act_fl_fix (φ : Fin p × Bool ↪ Fin r) (i : Fin p) (x : Sub r p) (h : φ (i, false) ∈ x.1 ↔ φ (i, true) ∈ x.1) :
    act (fl φ (e1 i)) x = x := Subtype.ext (act_fl_fix' φ i x.1 h)

/-- a `p`-set that is not a transversal contains both or neither element of some pair -/
lemma not_Tr (φ : Fin p × Bool ↪ Fin r) (x : Sub r p) (h : ∀ i, ¬ (φ (i, false) ∈ x.1 ↔ φ (i, true) ∈ x.1)) : ∃ ε, Tr φ ε = x := by
  classical
  refine ⟨fun i => decide (φ (i, true) ∈ x.1), Subtype.ext ?_⟩
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    by_cases h1 : φ (i, true) ∈ x.1
    · simpa [h1] using h1
    · have : φ (i, false) ∈ x.1 := by by_contra h2; exact h i (by simp [h1, h2])
      simpa [h1] using this
  · rw [x.2, (Tr φ _).2]

lemma ortho_aux (hp : 1 ≤ p) (f : Sub r p → Sub r p) (hf : ∀ x y, x ≠ y → #((f x).1 ∩ (f y).1) ≠ #(x.1 ∩ y.1))
    (φ : Fin p × Bool ↪ Fin r) : ∑ η, ∑ ε, sgn η * (sgn ε * if f (Tr φ η) = Tr φ ε then 1 else 0) = 0 := by
  let D : Sub r p → ℝ := fun x => ∑ ζ, sgn ζ * if f x = act (fl φ ζ) x then 1 else 0
  have h1 : ∑ x, D x = 0 := by
    show ∑ x, ∑ ζ, _ = _
    rw [sum_comm]
    have : ∀ ζ : Fin p → Bool, ∑ x, sgn ζ * (if f x = act (fl φ ζ) x then (1:ℝ) else 0) = sgn ζ * 1 := by
      intro ζ
      rw [← mul_sum, sum_boole, agree f hf (Tr φ fun _ => false)]; simp
    rw [sum_congr rfl fun ζ _ => this ζ]
    exact cancel ⟨0, hp⟩ _ fun _ => rfl
  have h2 : ∀ x, x ∉ univ.image (Tr φ) → D x = 0 := by
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, φ (i, false) ∈ x.1 ↔ φ (i, true) ∈ x.1 := by
      by_contra hh; push Not at hh
      obtain ⟨ε, hε⟩ := not_Tr φ x (fun i hi => by have := hh i; tauto)
      exact hx (mem_image.mpr ⟨ε, mem_univ _, hε⟩)
    apply cancel i
    intro ζ
    rw [fl_mul, act_mul, act_fl_fix φ i x hi]
  rw [← sum_subset (subset_univ (univ.image (Tr φ))) (fun x _ hx => h2 x hx), sum_image (fun a _ b _ h => Tr_inj φ h)] at h1
  refine Eq.trans ?_ h1
  refine sum_congr rfl fun η _ => ?_
  show _ = ∑ ζ, _
  rw [← Equiv.sum_comp (xorEquiv η) (fun ζ => sgn ζ * if f (Tr φ η) = act (fl φ ζ) (Tr φ η) then (1:ℝ) else 0)]
  refine sum_congr rfl fun ε _ => ?_
  have e : xorEquiv (xorEquiv η ε) η = ε := by
    funext i; show xor (η i) (xor (ε i) (η i)) = ε i; cases η i <;> cases ε i <;> rfl
  rw [act_fl_Tr, e, show sgn (xorEquiv η ε) = sgn ε * sgn η from sgn_xor _ _]; ring

lemma ortho (hp : 1 ≤ p) (f : Sub r p → Sub r p) (hf : ∀ x y, x ≠ y → #((f x).1 ∩ (f y).1) ≠ #(x.1 ∩ y.1))
    (φ ψ : Fin p × Bool ↪ Fin r) : ∑ η, ∑ ε, sgn η * (sgn ε * if f (Tr ψ η) = Tr φ ε then 1 else 0) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Equiv.Perm (Fin r), ∀ q, k (φ q) = ψ q := by
    classical
    let e : {a // a ∈ Set.range φ} ≃ {a // a ∈ Set.range ψ} :=
      (Equiv.ofInjective φ φ.injective).symm.trans (Equiv.ofInjective ψ ψ.injective)
    refine ⟨e.extendSubtype, fun q => ?_⟩
    rw [e.extendSubtype_apply_of_mem _ ⟨q, rfl⟩]
    show ((Equiv.ofInjective ψ ψ.injective) ((Equiv.ofInjective φ φ.injective).symm ⟨φ q, ⟨q, rfl⟩⟩)).1 = ψ q
    rw [Equiv.ofInjective_symm_apply]; rfl
  have ht : ∀ η, act k (Tr φ η) = Tr ψ η := by
    intro η; apply Subtype.ext
    show (tb φ η).image k = tb ψ η
    unfold tb; rw [image_image]; exact image_congr fun i _ => hk _
  have := ortho_aux hp (fun x => f (act k x)) (by
    intro x y hne
    have h1 : act k x ≠ act k y := fun h => hne (by
      have := congrArg (act k⁻¹) h; rwa [← act_mul, ← act_mul, inv_mul_cancel, act_one, act_one] at this)
    have h2 : #((act k x).1 ∩ (act k y).1) = #(x.1 ∩ y.1) := by
      show #(x.1.image k ∩ y.1.image k) = _
      rw [← image_inter _ _ k.injective, card_image_of_injective _ k.injective]
    rw [← h2]; exact hf _ _ h1) φ
  simpa only [ht] using this

/-! ### Linear algebra -/

noncomputable def vec (φ : Fin p × Bool ↪ Fin r) : Sub r p → ℝ := fun x => ∑ ε, sgn ε * if Tr φ ε = x then 1 else 0

lemma pair (h : Sub r p → ℝ) (φ : Fin p × Bool ↪ Fin r) : ∑ x, h x * vec φ x = ∑ ε, sgn ε * h (Tr φ ε) := by
  unfold vec; simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun ε _ => ?_
  simp [mul_comm]

def U (r p : ℕ) : Submodule ℝ (Sub r p → ℝ) where
  carrier := {h | ∀ φ : Fin p × Bool ↪ Fin r, ∑ ε, sgn ε * h (Tr φ ε) = 0}
  zero_mem' := fun φ => by simp
  add_mem' := fun {a b} ha hb φ => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]; rw [ha φ, hb φ, add_zero]
  smul_mem' := fun c a ha φ => by
    have : ∀ ε, sgn ε * (c • a) (Tr φ ε) = c * (sgn ε * a (Tr φ ε)) := fun ε => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [sum_congr rfl fun ε _ => this ε, ← mul_sum, ha φ, mul_zero]

lemma finrank_U (r p : ℕ) : Module.finrank ℝ (U r p) ≤ ch r p := by
  classical
  obtain ⟨B, s, c, d⟩ := determine r p
  let R : Finset ℕ → Finset (Fin r) := fun s => univ.filter fun i => (i:ℕ) ∈ s
  let H : (Sub r p → ℝ) → Finset ℕ → ℝ := fun h s => if q : #(R s) = p then h ⟨R s, q⟩ else 0
  let F : U r p →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun h b => H h.1 b.1
      map_add' := fun a b => by funext x; simp only [H, Pi.add_apply, Submodule.coe_add]; split_ifs <;> simp
      map_smul' := fun c a => by funext x; simp only [H, Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply]; split_ifs <;> simp }
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    have key := d (H h.1) (by
      intro φ i l
      let φ' : Fin p × Bool ↪ Fin r := ⟨fun q => ⟨φ q, l q⟩, fun a b e => i (Fin.mk.inj_iff.mp e)⟩
      have h1 := h.2 φ'
      refine Eq.trans (sum_congr rfl fun ε _ => ?_) h1
      have h2 : R (tb φ ε) = (Tr φ' ε).1 := by
        ext z
        simp only [R, Tr, tb, mem_filter, mem_univ, true_and, mem_image, φ', Fin.ext_iff]
        rfl
      have h3 : H h.1 (tb φ ε) = h.1 (Tr φ' ε) := by
        have h4 : #(R (tb φ ε)) = p := by rw [h2]; exact (Tr φ' ε).2
        simp only [H, dif_pos h4]; exact congrArg h.1 (Subtype.ext h2)
      rw [h3]) (fun b hb => congrFun hh ⟨b, hb⟩)
    apply Subtype.ext; funext x
    have h2 : R (x.1.image Fin.val) = x.1 := by
      ext z; simp only [R, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun ⟨a, ha, e⟩ => Fin.ext e ▸ ha, fun hz => ⟨z, hz, rfl⟩⟩
    have h3 := key (x.1.image Fin.val) (mem_powersetCard.mpr ⟨fun z hz => by
      obtain ⟨a, _, rfl⟩ := mem_image.mp hz; exact mem_range.mpr a.2, by rw [card_image_of_injective _ Fin.val_injective, x.2]⟩)
    have h4 : #(R (x.1.image Fin.val)) = p := by rw [h2]; exact x.2
    simp only [H, dif_pos h4] at h3
    rw [← show (⟨R (x.1.image Fin.val), h4⟩ : Sub r p) = x from Subtype.ext h2]; exact h3
  have := LinearMap.finrank_le_finrank_of_injective hF
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  exact this.trans c

noncomputable def Vsp (r p : ℕ) : Submodule ℝ (Sub r p → ℝ) := Submodule.span ℝ (Set.range vec)

lemma dim_sum (r p : ℕ) : r.choose p ≤ Module.finrank ℝ (Vsp r p) + Module.finrank ℝ (U r p) := by
  let L : (Sub r p → ℝ) →ₗ[ℝ] (Vsp r p →ₗ[ℝ] ℝ) := LinearMap.mk₂ ℝ (fun h (v : Vsp r p) => ∑ x, h x * v.1 x)
    (fun a b c => by simp only [Pi.add_apply, add_mul, sum_add_distrib])
    (fun a b c => by simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc])
    (fun a b c => by simp only [Submodule.coe_add, Pi.add_apply, mul_add, sum_add_distrib])
    (fun a b c => by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring)
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Vsp r p) :=
    (Submodule.finrank_le _).trans (le_of_eq Subspace.dual_finrank_eq)
  have h3 : LinearMap.ker L ≤ U r p := by
    intro h hh φ
    rw [← pair]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hh) ⟨vec φ, Submodule.subset_span ⟨φ, rfl⟩⟩
  have h4 := Submodule.finrank_mono h3
  have h5 : Module.finrank ℝ (Sub r p → ℝ) = r.choose p := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_finset_len, Fintype.card_fin]
  omega

/-- **Theorem A**, first range. -/
theorem large (hp : 1 ≤ p) (hpr : p ≤ r) (h : 3*p ≤ r+1) (f : Sub r p → Sub r p) (hb : Function.Bijective f) :
    ∃ x y, x ≠ y ∧ #((f x).1 ∩ (f y).1) = #(x.1 ∩ y.1) := by
  by_contra hh; push Not at hh
  let e := Equiv.ofBijective f hb
  let S : (Sub r p → ℝ) ≃ₗ[ℝ] (Sub r p → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  have hS : ∀ v x, S v x = v (e.symm x) := fun _ _ => rfl
  have h1 : (Vsp r p).map S.toLinearMap ≤ U r p := by
    rw [Vsp, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩ φ
    have := ortho hp f hh φ ψ
    rw [sum_comm] at this
    refine Eq.trans (sum_congr rfl fun ε _ => ?_) this
    show sgn ε * vec ψ (e.symm (Tr φ ε)) = _
    unfold vec; rw [mul_sum]
    refine sum_congr rfl fun η _ => ?_
    have : (Tr ψ η = e.symm (Tr φ ε)) = (f (Tr ψ η) = Tr φ ε) := propext (Equiv.eq_symm_apply e)
    simp only [this]; ring
  have sg : ∑ ε : Fin p → Bool, sgn ε = 0 := by simpa using cancel ⟨0, hp⟩ (fun _ : Fin p → Bool => (1:ℝ)) fun _ => rfl
  have h2 : (fun _ => 1 : Sub r p → ℝ) ∈ U r p := fun φ => by simpa using sg
  have h3 : (fun _ => 1 : Sub r p → ℝ) ∉ (Vsp r p).map S.toLinearMap := by
    rintro ⟨v, hv, hv'⟩
    have z : ∀ v ∈ Vsp r p, ∑ x, v x = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx => obtain ⟨φ, rfl⟩ := hx; have := pair (fun _ => 1) φ; simpa [sg] using this
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply, sum_add_distrib, hx, hy, add_zero]
      | smul a x _ hx => simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hx, mul_zero]
    have e1 : ∑ x, S v x = ∑ x, v x := Equiv.sum_comp e.symm v
    have e2 : ∑ x, S v x = Fintype.card (Sub r p) := by
      rw [show (S v) = fun _ => 1 from hv']; simp
    rw [e1, z v hv] at e2
    have : Fintype.card (Sub r p) = r.choose p := by rw [Fintype.card_finset_len, Fintype.card_fin]
    rw [this] at e2
    have := Nat.choose_pos hpr
    exact absurd e2.symm (by exact_mod_cast this.ne')
  have h4 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h1 fun heq => h3 (heq ▸ h2))
  have h5 : Module.finrank ℝ ((Vsp r p).map S.toLinearMap) = Module.finrank ℝ (Vsp r p) := LinearEquiv.finrank_map_eq S _
  have h6 := finrank_U r p
  have h7 := dim_sum r p
  obtain ⟨q, rfl⟩ : ∃ q, p = q+1 := ⟨p-1, by omega⟩
  have h8 := Nat.choose_succ_right_eq r q
  have h9 : r.choose q * (2*(q+1)) ≤ r.choose q * (r-q) := Nat.mul_le_mul_left _ (by omega)
  have h10 : 2 * r.choose q ≤ r.choose (q+1) := by
    have : (2 * r.choose q) * (q+1) ≤ r.choose (q+1) * (q+1) := by rw [h8]; linarith
    exact Nat.le_of_mul_le_mul_right this (by omega)
  simp only [ch] at h6
  omega

def cpl (h : p ≤ r) : Sub r p ≃ Sub r (r-p) where
  toFun x := ⟨x.1ᶜ, by rw [card_compl, x.2, Fintype.card_fin]⟩
  invFun x := ⟨x.1ᶜ, by rw [card_compl, x.2, Fintype.card_fin]; omega⟩
  left_inv x := Subtype.ext (compl_compl _)
  right_inv x := Subtype.ext (compl_compl _)

lemma cpl_inter (h : p ≤ r) (x y : Sub r p) : #((cpl h x).1 ∩ (cpl h y).1) + 2*p = r + #(x.1 ∩ y.1) := by
  show #(x.1ᶜ ∩ y.1ᶜ) + _ = _
  rw [← compl_union, card_compl, Fintype.card_fin]
  have h1 := card_union_add_card_inter x.1 y.1
  have h2 := card_le_univ (x.1 ∪ y.1)
  rw [Fintype.card_fin] at h2
  rw [x.2, y.2] at h1; omega

/-- **Theorem A.** For `1 ≤ p ≤ r-1`, if `r ≥ 3p-1` or `r ≤ (3p+1)/2`, every bijection of the `p`-subsets of an
`r`-set satisfies `|f(x) ∩ f(y)| = |x ∩ y|` for some distinct `x, y`. -/
theorem theoremA (hp : 1 ≤ p) (hpr : p < r) (h : 3*p ≤ r+1 ∨ 2*r ≤ 3*p+1) (f : Sub r p → Sub r p) (hb : Function.Bijective f) :
    ∃ x y, x ≠ y ∧ #((f x).1 ∩ (f y).1) = #(x.1 ∩ y.1) := by
  rcases h with h | h
  · exact large hp hpr.le h f hb
  · let c := cpl hpr.le
    obtain ⟨x, y, hne, hxy⟩ := large (r := r) (p := r-p) (by omega) (by omega) (by omega) (fun x => c (f (c.symm x)))
      (c.bijective.comp (hb.comp c.symm.bijective))
    refine ⟨c.symm x, c.symm y, fun e => hne (c.symm.injective e), ?_⟩
    have h1 := cpl_inter hpr.le (f (c.symm x)) (f (c.symm y))
    have h2 := cpl_inter hpr.le (c.symm x) (c.symm y)
    rw [show cpl hpr.le (c.symm x) = x from c.apply_symm_apply x, show cpl hpr.le (c.symm y) = y from c.apply_symm_apply y] at h2
    change #((c (f (c.symm x))).1 ∩ (c (f (c.symm y))).1) + _ = _ at h1
    omega

/-! ### The Johnson scheme, from scratch

`uf φ` is the function `x ↦ ∏ᵢ ([aᵢ ∈ x] − [bᵢ ∈ x])` for `k` disjoint pairs `(aᵢ, bᵢ)`. For fixed `k` these functions span
an eigenspace of all the matrices "`|x ∩ y| = t`"; we compute the eigenvalues and the dimensions. -/

section Johnson
variable {r p k : ℕ}

noncomputable def uf (φ : Fin k × Bool ↪ Fin r) (x : Finset (Fin r)) : ℝ := ∑ ε, sgn ε * if tb φ ε ⊆ x then 1 else 0

lemma tb_image (φ : Fin k × Bool ↪ Fin r) (ζ ε : Fin k → Bool) : (tb φ ε).image (fl φ ζ) = tb φ (xorEquiv ζ ε) :=
  congrArg Subtype.val (act_fl_Tr φ ζ ε)

lemma uf_flip (φ : Fin k × Bool ↪ Fin r) (ζ : Fin k → Bool) (x : Finset (Fin r)) : uf φ (x.image (fl φ ζ)) = sgn ζ * uf φ x := by
  unfold uf
  rw [← Equiv.sum_comp (xorEquiv ζ), mul_sum]
  refine sum_congr rfl fun ε _ => ?_
  have h1 : sgn (xorEquiv ζ ε) = sgn ε * sgn ζ := sgn_xor ε ζ
  have h2 : tb φ (xorEquiv ζ ε) ⊆ x.image (fl φ ζ) ↔ tb φ ε ⊆ x := by
    rw [← tb_image, image_subset_image_iff (fl φ ζ).injective]
  rw [h1]; simp only [h2]; ring

lemma image_fix (φ : Fin k × Bool ↪ Fin r) (i : Fin k) (x : Finset (Fin r)) (h : φ (i, false) ∈ x ↔ φ (i, true) ∈ x) :
    x.image (fl φ (e1 i)) = x := by
  have := act_fl_fix' φ i x h
  exact this

/-- summation over `p`-sets is invariant under permutations -/
lemma sum_act (g : Equiv.Perm (Fin r)) (F : Sub r p → ℝ) : ∑ y, F (act g y) = ∑ y, F y :=
  Function.Bijective.sum_comp (e := act g) ⟨fun a b h => by
    have := congrArg (act g⁻¹) h; rwa [← act_mul, ← act_mul, inv_mul_cancel, act_one, act_one] at this,
    fun b => ⟨act g⁻¹ b, by rw [← act_mul, mul_inv_cancel, act_one]⟩⟩ F

lemma sum_zero (φ : Fin k × Bool ↪ Fin r) (i : Fin k) (F : Sub r p → ℝ) (hF : ∀ y, F (act (fl φ (e1 i)) y) = F y) :
    ∑ y, F y * uf φ y.1 = 0 := by
  have h1 := sum_act (fl φ (e1 i)) (fun y => F y * uf φ y.1)
  have h2 : ∀ y : Sub r p, F (act (fl φ (e1 i)) y) * uf φ (act (fl φ (e1 i)) y).1 = -(F y * uf φ y.1) := fun y => by
    rw [hF, show (act (fl φ (e1 i)) y).1 = y.1.image (fl φ (e1 i)) from rfl, uf_flip, sgn_e1]; ring
  rw [sum_congr rfl fun y _ => h2 y, sum_neg_distrib] at h1; linarith

lemma uf_zero (φ : Fin k × Bool ↪ Fin r) (i : Fin k) (x : Finset (Fin r)) (h : φ (i, false) ∈ x ↔ φ (i, true) ∈ x) : uf φ x = 0 := by
  have := uf_flip φ (e1 i) x
  rw [image_fix φ i x h, sgn_e1] at this; linarith

/-- relabel the pairs -/
def re (φ : Fin k × Bool ↪ Fin r) (ζ : Fin k → Bool) : Fin k × Bool ↪ Fin r := (flip ζ).toEmbedding.trans φ

lemma uf_re (φ : Fin k × Bool ↪ Fin r) (ζ : Fin k → Bool) (x : Finset (Fin r)) : uf φ x = sgn ζ * uf (re φ ζ) x := by
  unfold uf
  rw [← Equiv.sum_comp (xorEquiv ζ), mul_sum]
  refine sum_congr rfl fun ε _ => ?_
  rw [show sgn (xorEquiv ζ ε) = sgn ε * sgn ζ from sgn_xor ε ζ, show tb (re φ ζ) ε = tb φ (xorEquiv ζ ε) from rfl]; ring

lemma norm_form (φ : Fin k × Bool ↪ Fin r) (x : Finset (Fin r)) : (∃ i, φ (i, false) ∈ x ↔ φ (i, true) ∈ x) ∨
    ∃ ζ, ∀ i, re φ ζ (i, false) ∈ x ∧ re φ ζ (i, true) ∉ x := by
  classical
  by_cases h : ∃ i, φ (i, false) ∈ x ↔ φ (i, true) ∈ x
  · exact Or.inl h
  right; rw [not_exists] at h
  refine ⟨fun i => decide (φ (i, true) ∈ x), fun i => ?_⟩
  change φ (i, xor false _) ∈ x ∧ φ (i, xor true _) ∉ x
  by_cases h1 : φ (i, true) ∈ x
  · have h2 : φ (i, false) ∉ x := fun q => h i ⟨fun _ => h1, fun _ => q⟩
    simp [h1, h2]
  · have h2 : φ (i, false) ∈ x := by by_contra q; exact h i ⟨fun z => absurd z q, fun z => absurd z h1⟩
    simp [h1, h2]

/-- the first elements of the pairs -/
def As (φ : Fin k × Bool ↪ Fin r) : Finset (Fin r) := tb φ fun _ => false
def Bs (φ : Fin k × Bool ↪ Fin r) : Finset (Fin r) := tb φ fun _ => true

lemma mem_tb {φ : Fin k × Bool ↪ Fin r} {ε : Fin k → Bool} {z : Fin r} : z ∈ tb φ ε ↔ ∃ i, φ (i, ε i) = z := by simp [tb]

lemma uf_val (φ : Fin k × Bool ↪ Fin r) (x : Finset (Fin r)) (h : ∀ i, φ (i, false) ∈ x) : uf φ x = if Disjoint (Bs φ) x then 1 else 0 := by
  split_ifs with hB
  · have hb : ∀ i, φ (i, true) ∉ x := fun i hi => Finset.disjoint_left.mp hB (mem_tb.mpr ⟨i, rfl⟩) hi
    unfold uf
    rw [sum_eq_single fun _ => false]
    · rw [if_pos]
      · simp [sgn]
      · intro z hz; obtain ⟨i, rfl⟩ := mem_tb.mp hz; exact h i
    · intro ε _ hε
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hε
      have hi : ε i = true := by simpa using hi
      rw [if_neg, mul_zero]
      intro hs; exact hb i (hs (mem_tb.mpr ⟨i, by rw [hi]⟩))
    · simp
  · rw [Finset.disjoint_left] at hB; push Not at hB
    obtain ⟨z, h1, h2⟩ := hB
    obtain ⟨i, rfl⟩ := mem_tb.mp h1
    exact uf_zero φ i x ⟨fun _ => h2, fun _ => h i⟩

lemma count {α : Type*} [DecidableEq α] (A T : Finset α) (hd : Disjoint A T) {j : ℕ} (hj : #A ≤ j) :
    #((powersetCard j (A ∪ T)).filter fun z => A ⊆ z) = (#T).choose (j - #A) := by
  rw [← card_powersetCard]
  refine card_nbij' (fun z => z \ A) (fun w => A ∪ w) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hz
    simp only [Set.mem_setOf_eq, mem_coe, mem_powersetCard]
    refine ⟨fun a ha => ?_, by rw [card_sdiff_of_subset hz.2, hz.1.2]⟩
    obtain ⟨h1, h2⟩ := mem_sdiff.mp ha
    exact (mem_union.mp (hz.1.1 h1)).resolve_left h2
  · intro w hw
    simp only [mem_coe, mem_powersetCard] at hw
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq]
    refine ⟨⟨union_subset_union_right hw.1, ?_⟩, subset_union_left⟩
    rw [card_union_of_disjoint (disjoint_of_subset_right hw.1 hd), hw.2]; omega
  · intro z hz
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hz
    exact union_sdiff_of_subset hz.2
  · intro w hw
    simp only [mem_coe, mem_powersetCard] at hw
    exact union_sdiff_cancel_left (disjoint_of_subset_right hw.1 hd)

lemma card_As (φ : Fin k × Bool ↪ Fin r) : #(As φ) = k := tb_card φ.injective _
lemma card_Bs (φ : Fin k × Bool ↪ Fin r) : #(Bs φ) = k := tb_card φ.injective _

lemma Scount (φ : Fin k × Bool ↪ Fin r) (z : Finset (Fin r)) (hz : ∀ i, φ (i, false) ∈ z ∧ φ (i, true) ∉ z) (hj : #z ≤ p) :
    ∑ y : Sub r p, (if z ⊆ y.1 then 1 else 0) * uf φ y.1 = ((r - #z - k).choose (p - #z) : ℝ) := by
  have hzB : Disjoint z (Bs φ) := by
    rw [Finset.disjoint_right]; intro a ha; obtain ⟨i, rfl⟩ := mem_tb.mp ha; exact (hz i).2
  have h1 : ∀ y : Sub r p, (if z ⊆ y.1 then 1 else 0) * uf φ y.1 = if z ⊆ y.1 ∧ Disjoint (Bs φ) y.1 then (1 : ℝ) else 0 := fun y => by
    by_cases h : z ⊆ y.1
    · rw [if_pos h, uf_val φ y.1 fun i => h (hz i).1, one_mul]; simp [h]
    · rw [if_neg h, zero_mul, if_neg fun q => h q.1]
  rw [sum_congr rfl fun y _ => h1 y, sum_boole]
  have hT : #((z ∪ Bs φ)ᶜ) = r - #z - k := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint hzB, card_Bs]; omega
  have hd : Disjoint z (z ∪ Bs φ)ᶜ := by
    rw [Finset.disjoint_right]; intro a ha q; exact (mem_compl.mp ha) (mem_union_left _ q)
  rw [← hT, ← count z _ hd hj]
  congr 1
  refine card_bij (fun y _ => y.1) ?_ (fun a _ b _ h => Subtype.ext h) ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨fun a ha => ?_, y.2⟩, hy.1⟩
    by_cases q : a ∈ z
    · exact mem_union_left _ q
    · refine mem_union_right _ (mem_compl.mpr fun h => ?_)
      rcases mem_union.mp h with h | h
      · exact q h
      · exact Finset.disjoint_left.mp hy.2 h ha
  · intro w hw
    simp only [mem_filter, mem_powersetCard] at hw
    refine ⟨⟨w, hw.1.2⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨hw.2, Finset.disjoint_left.mpr fun a ha q => ?_⟩
    rcases mem_union.mp (hw.1.1 q) with h | h
    · exact Finset.disjoint_left.mp hzB h ha
    · exact (mem_compl.mp h) (mem_union_right _ ha)

lemma not_all (φ : Fin k × Bool ↪ Fin r) (z : Finset (Fin r)) (h : ∃ i, φ (i, false) ∈ z ↔ φ (i, true) ∈ z) :
    ∑ y : Sub r p, (if z ⊆ y.1 then 1 else 0) * uf φ y.1 = 0 := by
  obtain ⟨i, hi⟩ := h
  refine sum_zero φ i _ fun y => ?_
  have : z ⊆ (act (fl φ (e1 i)) y).1 ↔ z ⊆ y.1 := by
    change z ⊆ y.1.image _ ↔ _
    nth_rw 1 [← image_fix φ i z hi]
    rw [image_subset_image_iff (fl φ (e1 i)).injective]
  simp only [this]

/-- eigenvalues of the matrices `C(|x ∩ y|, j)` -/
def mu (r p j k : ℕ) : ℕ := if k ≤ j then (p - k).choose (j - k) * (r - j - k).choose (p - j) else 0

lemma Beig_aux (φ : Fin k × Bool ↪ Fin r) (x : Sub r p) (hx : ∀ i, φ (i, false) ∈ x.1 ∧ φ (i, true) ∉ x.1) {j : ℕ} (hj : j ≤ p) :
    ∑ y : Sub r p, ((#(x.1 ∩ y.1)).choose j : ℝ) * uf φ y.1 = mu r p j k := by
  have h1 : ∀ y : Sub r p, ((#(x.1 ∩ y.1)).choose j : ℝ) = ∑ z ∈ powersetCard j x.1, if z ⊆ y.1 then (1 : ℝ) else 0 := fun y => by
    rw [← card_powersetCard, sum_boole]; congr 2
    ext z; simp only [mem_powersetCard, mem_filter, subset_inter_iff]; tauto
  simp only [h1, sum_mul]
  rw [sum_comm]
  have hA : As φ ⊆ x.1 := fun a ha => by obtain ⟨i, rfl⟩ := mem_tb.mp ha; exact (hx i).1
  have h2 : ∀ z ∈ powersetCard j x.1, ∑ y : Sub r p, (if z ⊆ y.1 then 1 else 0) * uf φ y.1 =
      if As φ ⊆ z then ((r - j - k).choose (p - j) : ℝ) else 0 := fun z hz => by
    obtain ⟨z1, z2⟩ := mem_powersetCard.mp hz
    split_ifs with q
    · rw [Scount φ z (fun i => ⟨q (mem_tb.mpr ⟨i, rfl⟩), fun h => (hx i).2 (z1 h)⟩) (by omega), z2]
    · refine not_all φ z ?_
      by_contra hc; rw [not_exists] at hc
      apply q; intro a ha; obtain ⟨i, rfl⟩ := mem_tb.mp ha
      by_contra hn
      exact hc i ⟨fun h => absurd h hn, fun h => absurd (z1 h) (hx i).2⟩
  rw [sum_congr rfl h2, ← sum_filter, sum_const, nsmul_eq_mul]
  unfold mu
  split_ifs with hkj
  · have h3 := count (As φ) (x.1 \ As φ) disjoint_sdiff (j := j) (by rw [card_As]; exact hkj)
    rw [union_sdiff_of_subset hA, card_sdiff_of_subset hA, card_As, x.2] at h3
    rw [h3]; push_cast; ring
  · rw [filter_eq_empty_iff.mpr, card_empty]
    · simp
    · intro z hz q
      have := card_le_card q; rw [card_As, (mem_powersetCard.mp hz).2] at this; exact hkj this

lemma Beig (φ : Fin k × Bool ↪ Fin r) (x : Sub r p) {j : ℕ} (hj : j ≤ p) :
    ∑ y : Sub r p, ((#(x.1 ∩ y.1)).choose j : ℝ) * uf φ y.1 = mu r p j k * uf φ x.1 := by
  rcases norm_form φ x.1 with ⟨i, hi⟩ | ⟨ζ, hζ⟩
  · rw [uf_zero φ i x.1 hi, mul_zero]
    refine sum_zero φ i _ fun y => ?_
    have : #(x.1 ∩ (act (fl φ (e1 i)) y).1) = #(x.1 ∩ y.1) := by
      change #(x.1 ∩ y.1.image _) = _
      nth_rw 1 [← image_fix φ i x.1 hi]
      rw [← image_inter _ _ (fl φ (e1 i)).injective, card_image_of_injective _ (fl φ (e1 i)).injective]
    simp only [this]
  · have h1 := Beig_aux (re φ ζ) x hζ hj
    have h2 : uf (re φ ζ) x.1 = 1 := by
      rw [uf_val _ _ fun i => (hζ i).1, if_pos]
      rw [Finset.disjoint_left]; intro a ha; obtain ⟨i, rfl⟩ := mem_tb.mp ha; exact (hζ i).2
    rw [uf_re φ ζ x.1, h2, sum_congr rfl fun y _ => by rw [uf_re φ ζ y.1, mul_left_comm], ← mul_sum, h1]; ring

/-- eigenvalues of the matrices `[|x ∩ y| = t]` -/
def PP (r p t k : ℕ) : ℤ := ∑ j ∈ range (p + 1), (-1) ^ (j + t) * (j.choose t) * mu r p j k

/-- binomial inversion up to `p` (checked by computation for `p ≤ 8`) -/
def Inv (p : ℕ) : Prop := ∀ s ≤ p, ∀ t ≤ p, (∑ j ∈ range (p + 1), (-1 : ℤ) ^ (j + t) * (j.choose t) * (s.choose j)) = if s = t then 1 else 0

lemma Aeig (hI : Inv p) (φ : Fin k × Bool ↪ Fin r) (x : Sub r p) {t : ℕ} (ht : t ≤ p) :
    ∑ y : Sub r p, (if #(x.1 ∩ y.1) = t then 1 else 0) * uf φ y.1 = PP r p t k * uf φ x.1 := by
  have h1 : ∀ y : Sub r p, (if #(x.1 ∩ y.1) = t then (1 : ℝ) else 0) = ∑ j ∈ range (p + 1), ((-1) ^ (j + t) * (j.choose t)) * ((#(x.1 ∩ y.1)).choose j : ℝ) := fun y => by
    have := hI _ ((card_le_card inter_subset_left).trans x.2.le : #(x.1 ∩ y.1) ≤ p) t ht
    have := congrArg (fun z : ℤ => (z : ℝ)) this
    push_cast at this; rw [this]
  simp only [h1, sum_mul]
  rw [sum_comm]
  unfold PP; push_cast; rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_assoc ((-1 : ℝ) ^ (j + t) * (j.choose t)), ← Beig φ x (by simp at hj; omega : j ≤ p), mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-! ### Orthogonality and dimensions -/

abbrev EE (r p : ℕ) := EuclideanSpace ℝ (Sub r p)

/-- the eigenspaces -/
noncomputable def Uk (r p k : ℕ) : Submodule ℝ (EE r p) := Submodule.span ℝ (Set.range fun φ : Fin k × Bool ↪ Fin r => WithLp.toLp 2 fun x : Sub r p => uf φ x.1)

lemma inner_eq (a b : EE r p) : inner ℝ a b = ∑ x, a x * b x := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun x _ => by simp [mul_comm]

lemma orth_lt {k l : ℕ} (h : k < l) : Uk r p k ⟂ Uk r p l := by
  unfold Uk
  rw [Submodule.isOrtho_span]
  rintro _ ⟨φ, rfl⟩ _ ⟨ψ, rfl⟩
  rw [inner_eq]
  change ∑ x : Sub r p, uf φ x.1 * uf ψ x.1 = 0
  unfold uf; simp only [sum_mul]; rw [sum_comm]
  refine sum_eq_zero fun ε _ => ?_
  have h1 : ∑ y : Sub r p, (if tb φ ε ⊆ y.1 then 1 else 0) * uf ψ y.1 = 0 := by
    rcases norm_form ψ (tb φ ε) with q | ⟨ζ, hζ⟩
    · exact not_all ψ _ q
    · have : As (re ψ ζ) ⊆ tb φ ε := fun a ha => by obtain ⟨i, rfl⟩ := mem_tb.mp ha; exact (hζ i).1
      have := card_le_card this
      rw [card_As, tb_card φ.injective] at this; omega
  rw [sum_congr rfl fun y _ => mul_assoc _ _ _, ← mul_sum]
  exact mul_eq_zero_of_right _ h1

lemma dim_ge (hk : k ≤ p) (hr : p + k ≤ r) : r.choose k ≤ Module.finrank ℝ (Uk r p k) + ch r k := by
  have h1 := dim_sum r k
  have h2 := finrank_U r k
  let M : EE r p →ₗ[ℝ] (Sub r k → ℝ) :=
    { toFun := fun h z => ∑ x : Sub r p, (if z.1 ⊆ x.1 then 1 else 0) * h x
      map_add' := fun a b => by ext z; simp [mul_add, sum_add_distrib]
      map_smul' := fun c a => by ext z; simp only [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, mul_sum, RingHom.id_apply]; exact sum_congr rfl fun _ _ => by ring }
  have hc : (0 : ℝ) < ((r - k - k).choose (p - k) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hv : ∀ (φ : Fin k × Bool ↪ Fin r) (z : Sub r k), vec φ z = uf φ z.1 := fun φ z => by
    unfold vec uf; refine sum_congr rfl fun ε _ => ?_
    have : Tr φ ε = z ↔ tb φ ε ⊆ z.1 := by
      constructor
      · rintro rfl; exact subset_rfl
      · intro h; exact Subtype.ext (eq_of_subset_of_card_le h (by rw [z.2]; exact (Tr φ ε).2.ge))
    simp only [this]
  have hM : ∀ φ : Fin k × Bool ↪ Fin r, M (WithLp.toLp 2 fun x : Sub r p => uf φ x.1) = (((r - k - k).choose (p - k) : ℕ) : ℝ) • vec φ := fun φ => by
    ext z
    change ∑ x : Sub r p, (if z.1 ⊆ x.1 then 1 else 0) * uf φ x.1 = _ * vec φ z
    rw [hv]
    rcases norm_form φ z.1 with q | ⟨ζ, hζ⟩
    · rw [not_all φ z.1 q]; obtain ⟨i, hi⟩ := q; rw [uf_zero φ i _ hi, mul_zero]
    · have h3 := Scount (p := p) (re φ ζ) z.1 hζ (by rw [z.2]; exact hk)
      have h4 : uf (re φ ζ) z.1 = 1 := by
        rw [uf_val _ _ fun i => (hζ i).1, if_pos]
        rw [Finset.disjoint_left]; intro a ha; obtain ⟨i, rfl⟩ := mem_tb.mp ha; exact (hζ i).2
      rw [z.2] at h3
      rw [uf_re φ ζ z.1, h4, sum_congr rfl fun y _ => by rw [uf_re φ ζ y.1, mul_left_comm], ← mul_sum, h3]; ring
  have h3 : Vsp r k ≤ (Uk r p k).map M := by
    unfold Vsp; rw [Submodule.span_le]
    rintro _ ⟨φ, rfl⟩
    refine ⟨(((r - k - k).choose (p - k) : ℕ) : ℝ)⁻¹ • WithLp.toLp 2 fun x : Sub r p => uf φ x.1, Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ, rfl⟩), ?_⟩
    rw [map_smul, hM, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have h4 := (Submodule.finrank_mono h3).trans (Submodule.finrank_map_le M (Uk r p k))
  omega

lemma tele (r p : ℕ) (h : 2 * p ≤ r) : ∑ k ∈ range (p + 1), (r.choose k - ch r k) = r.choose p := by
  induction p with
  | zero => simp [ch]
  | succ p ih =>
    rw [sum_range_succ, ih (by omega)]
    have : r.choose p ≤ r.choose (p + 1) := Nat.choose_le_succ_of_lt_half_left (by omega)
    change r.choose p + (r.choose (p + 1) - r.choose p) = _; omega

/-- an orthonormal basis of common eigenvectors, with the eigenvalues and multiplicities -/
theorem eigenbasis (h : 2 * p ≤ r) : ∃ (d : Fin (p + 1) → ℕ) (e : OrthonormalBasis (Σ k : Fin (p + 1), Fin (d k)) ℝ (EE r p)),
    (∀ k, d k = r.choose k - ch r k) ∧ ∀ a, e a ∈ Uk r p a.1 := by
  have hO : OrthogonalFamily ℝ (fun k : Fin (p + 1) => Uk r p k) fun k => (Uk r p k).subtypeₗᵢ :=
    OrthogonalFamily.of_pairwise fun k l hkl => by
      rcases lt_or_gt_of_ne (fun q => hkl (Fin.ext q) : k.val ≠ l.val) with q | q
      · exact orth_lt q
      · exact (orth_lt q).symm
  let d : Fin (p + 1) → ℕ := fun k => Module.finrank ℝ (Uk r p k)
  let b : ∀ k : Fin (p + 1), OrthonormalBasis (Fin (d k)) ℝ (Uk r p k) := fun k => stdOrthonormalBasis ℝ _
  have hon := hO.orthonormal_sigma_orthonormal (fun k => (b k).orthonormal)
  have hE : Module.finrank ℝ (EE r p) = r.choose p := by
    rw [finrank_euclideanSpace, Fintype.card_finset_len, Fintype.card_fin]
  have h1 := hon.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_sigma, hE] at h1
  simp only [Fintype.card_fin] at h1
  have h2 : ∀ k : Fin (p + 1), r.choose k - ch r k ≤ d k := fun k => by
    have := dim_ge (r := r) (p := p) (k := k) (by omega) (by omega); change _ ≤ d k + _ at this; omega
  have h3 : ∑ k : Fin (p + 1), (r.choose k - ch r k) = r.choose p := by
    rw [Fin.sum_univ_eq_sum_range fun k => r.choose k - ch r k]; exact tele r p h
  have h4 : ∀ k, d k = r.choose k - ch r k := fun k => by
    have := (sum_eq_sum_iff_of_le fun k (_ : k ∈ univ) => h2 k).mp (le_antisymm (sum_le_sum fun k _ => h2 k) (h1.trans h3.ge))
    exact (this k (mem_univ k)).symm
  have h5 : Fintype.card (Σ k : Fin (p + 1), Fin (d k)) = Module.finrank ℝ (EE r p) := by
    rw [Fintype.card_sigma, hE, ← h3]; simp only [Fintype.card_fin]; exact sum_congr rfl fun k _ => h4 k
  have hp : 0 < r.choose p := Nat.choose_pos (by omega)
  haveI : Nonempty (Σ k : Fin (p + 1), Fin (d k)) := Fintype.card_pos_iff.mp (by rw [h5, hE]; exact hp)
  let B := basisOfOrthonormalOfCardEqFinrank hon h5
  have hB : ⇑B = _ := coe_basisOfOrthonormalOfCardEqFinrank hon h5
  refine ⟨d, B.toOrthonormalBasis (by rw [hB]; exact hon), h4, fun a => ?_⟩
  rw [Module.Basis.coe_toOrthonormalBasis, hB]
  exact (b a.1 a.2).2

lemma eig_Uk (hI : Inv p) {t : ℕ} (ht : t ≤ p) {v : EE r p} (hv : v ∈ Uk r p k) (x : Sub r p) :
    ∑ y : Sub r p, (if #(x.1 ∩ y.1) = t then 1 else 0) * v y = PP r p t k * v x := by
  revert x
  refine Submodule.span_induction (p := fun v _ => ∀ x : Sub r p, ∑ y : Sub r p, (if #(x.1 ∩ y.1) = t then (1 : ℝ) else 0) * v y = (PP r p t k : ℝ) * v x) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨φ, rfl⟩ x; exact Aeig hI φ x ht
  · intro x; simp
  · intro a b _ _ ha hb x; simp only [PiLp.add_apply, mul_add, sum_add_distrib, ha x, hb x]
  · intro c a _ ha x
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [sum_congr rfl fun y _ => mul_left_comm _ _ _, ← mul_sum, ha x]; ring

/-- the linear programming bound: a certificate excludes a bijection that fixes no intersection size -/
theorem lp (h : 2 * p ≤ r) (hI : Inv p) (α β γ : ℕ → ℤ) (δ : ℤ)
    (h2 : ∀ k ≤ p, ∀ l ≤ p, α k + β l + ∑ t ∈ range (p + 1), γ t * PP r p t k * PP r p t l
      + δ * (∑ t ∈ range (p + 1), PP r p t k) * (∑ t ∈ range (p + 1), PP r p t l) ≤ 0)
    (h3 : 0 < ∑ k ∈ range (p + 1), (α k + β k) * ((r.choose k - ch r k : ℕ) : ℤ) + γ p * r.choose p + δ * (r.choose p : ℤ) ^ 2)
    (f : Sub r p → Sub r p) (hb : Function.Bijective f) : ∃ x y, x ≠ y ∧ #((f x).1 ∩ (f y).1) = #(x.1 ∩ y.1) := by
  by_contra hh; push Not at hh
  obtain ⟨d, e, hd, he⟩ := eigenbasis h
  let ι := Σ k : Fin (p + 1), Fin (d k)
  obtain ⟨E, hE⟩ : ∃ E : ι → Sub r p → ℝ, ∀ a x, E a x = e a x := ⟨fun a x => e a x, fun _ _ => rfl⟩
  let F := Equiv.ofBijective f hb
  let c : ι → ι → ℝ := fun a b => ∑ x, E a x * E b (f x)
  have on : ∀ a b, ∑ x, E a x * E b x = if a = b then 1 else 0 := fun a b => by
    simp only [hE]; rw [← inner_eq]; exact orthonormal_iff_ite.mp e.orthonormal a b
  have cmp : ∀ x y, ∑ a, E a x * E a y = if x = y then 1 else 0 := fun x y => by
    simp only [hE]
    have := e.sum_inner_mul_inner (EuclideanSpace.single x (1 : ℝ)) (EuclideanSpace.single y (1 : ℝ))
    rw [EuclideanSpace.inner_single_left] at this
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul, PiLp.single_apply] at this
    simpa using this
  have card : Fintype.card (Sub r p) = r.choose p := by rw [Fintype.card_finset_len, Fintype.card_fin]
  -- spectral expansion of the relation matrices
  have spec : ∀ t ≤ p, ∀ x y : Sub r p, (if #(x.1 ∩ y.1) = t then (1 : ℝ) else 0) = ∑ a, PP r p t a.1 * E a x * E a y := fun t ht x y => by
    have h1 : (if #(x.1 ∩ y.1) = t then (1 : ℝ) else 0) = ∑ z : Sub r p, (if #(x.1 ∩ z.1) = t then (1 : ℝ) else 0) * if z = y then 1 else 0 := by simp
    rw [h1]; simp only [← cmp, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    have := eig_Uk hI ht (he a) x
    simp only [← hE] at this
    rw [← this, sum_mul]; exact sum_congr rfl fun _ _ => by ring
  -- general trace identity
  have trace : ∀ u v : ι → ℝ, ∑ x, ∑ y, (∑ a, u a * E a x * E a y) * (∑ b, v b * E b (f x) * E b (f y)) = ∑ a, ∑ b, u a * v b * c a b ^ 2 := fun u v => by
    have h1 : ∀ x y, (∑ a, u a * E a x * E a y) * (∑ b, v b * E b (f x) * E b (f y)) = ∑ a, ∑ b, (u a * v b) * ((E a x * E b (f x)) * (E a y * E b (f y))) := fun x y => by
      rw [sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [h1]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    simp only [← mul_sum]
    rw [← sum_mul]; simp only [c]; ring
  have row : ∀ a, ∑ b, c a b ^ 2 = 1 := fun a => by
    have : ∀ b, c a b ^ 2 = ∑ x, ∑ y, (E a x * E a y) * (E b (f x) * E b (f y)) := fun b => by
      rw [sq]; change (∑ x, _) * (∑ x, _) = _; rw [sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [this]
    rw [sum_comm, sum_congr rfl fun x _ => sum_comm]
    simp only [← mul_sum, cmp, hb.injective.eq_iff]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [on a a, if_pos rfl]
  have col : ∀ b, ∑ a, c a b ^ 2 = 1 := fun b => by
    have : ∀ a, c a b ^ 2 = ∑ x, ∑ y, (E b (f x) * E b (f y)) * (E a x * E a y) := fun a => by
      rw [sq]; change (∑ x, _) * (∑ x, _) = _; rw [sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [this]
    rw [sum_comm, sum_congr rfl fun x _ => sum_comm]
    simp only [← mul_sum, cmp]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    exact (F.sum_comp fun x => E b x * E b x).trans (by rw [on b b, if_pos rfl])
  -- the relations
  have rel : ∀ t ≤ p, ∑ a : ι, ∑ b : ι, (PP r p t a.1 : ℝ) * PP r p t b.1 * c a b ^ 2 = if t = p then (r.choose p : ℝ) else 0 := fun t ht => by
    rw [← trace]
    simp only [← spec t ht]
    have h1 : ∀ x y : Sub r p, (if #(x.1 ∩ y.1) = t then (1 : ℝ) else 0) * (if #((f x).1 ∩ (f y).1) = t then 1 else 0) = if t = p then (if x = y then 1 else 0) else 0 := fun x y => by
      by_cases hxy : x = y
      · subst hxy; rw [inter_self, inter_self, x.2, (f x).2]; by_cases q : t = p
        · simp [q]
        · simp [q, Ne.symm q]
      · rw [if_neg hxy, ite_self]
        by_cases q1 : #(x.1 ∩ y.1) = t
        · rw [if_neg (fun q2 => hh x y hxy (q2.trans q1.symm) : ¬ #((f x).1 ∩ (f y).1) = t), mul_zero]
        · rw [if_neg q1, zero_mul]
    simp only [h1]
    split_ifs
    · simp [card]
    · simp
  have all : ∑ a : ι, ∑ b : ι, ((∑ t ∈ range (p + 1), PP r p t a.1 : ℤ) : ℝ) * ((∑ t ∈ range (p + 1), PP r p t b.1 : ℤ) : ℝ) * c a b ^ 2 = (r.choose p : ℝ) ^ 2 := by
    rw [← trace]
    have h1 : ∀ x y : Sub r p, ∑ a : ι, ((∑ t ∈ range (p + 1), PP r p t a.1 : ℤ) : ℝ) * E a x * E a y = 1 := fun x y => by
      push_cast; simp only [sum_mul]; rw [sum_comm]
      rw [sum_congr rfl fun t ht => (spec t (by simp at ht; omega) x y).symm, sum_ite_eq, if_pos]
      have : #(x.1 ∩ y.1) ≤ p := (card_le_card inter_subset_left).trans x.2.le
      simp; omega
    simp only [h1]; simp [card, sq]
  have mult : ∀ g : ℕ → ℤ, ∑ a : ι, (g a.1 : ℝ) = ∑ k ∈ range (p + 1), (g k : ℝ) * ((r.choose k - ch r k : ℕ) : ℝ) := fun g => by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range fun k => (g k : ℝ) * ((r.choose k - ch r k : ℕ) : ℝ)]
    refine sum_congr rfl fun k _ => ?_
    change ∑ _y : Fin (d k), (g k.val : ℝ) = _
    rw [sum_const, card_univ, Fintype.card_fin, hd, nsmul_eq_mul, mul_comm]
  have total : ∑ a : ι, ∑ b : ι, ((α a.1 + β b.1 + ∑ t ∈ range (p + 1), γ t * PP r p t a.1 * PP r p t b.1
      + δ * (∑ t ∈ range (p + 1), PP r p t a.1) * (∑ t ∈ range (p + 1), PP r p t b.1) : ℤ) : ℝ) * c a b ^ 2 =
      ((∑ k ∈ range (p + 1), (α k + β k) * ((r.choose k - ch r k : ℕ) : ℤ) + γ p * r.choose p + δ * (r.choose p : ℤ) ^ 2 : ℤ) : ℝ) := by
    have h1 : ∀ a b : ι, ((α a.1 + β b.1 + ∑ t ∈ range (p + 1), γ t * PP r p t a.1 * PP r p t b.1
      + δ * (∑ t ∈ range (p + 1), PP r p t a.1) * (∑ t ∈ range (p + 1), PP r p t b.1) : ℤ) : ℝ) * c a b ^ 2 =
        (α a.1 : ℝ) * c a b ^ 2 + (β b.1 : ℝ) * c a b ^ 2 + ∑ t ∈ range (p + 1), (γ t : ℝ) * ((PP r p t a.1 : ℝ) * PP r p t b.1 * c a b ^ 2)
        + (δ : ℝ) * (((∑ t ∈ range (p + 1), PP r p t a.1 : ℤ) : ℝ) * ((∑ t ∈ range (p + 1), PP r p t b.1 : ℤ) : ℝ) * c a b ^ 2) := fun a b => by
      rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_sum (range (p + 1)) fun t => γ t * PP r p t a.1 * PP r p t b.1, add_mul, add_mul, add_mul, sum_mul]
      congr 1
      · congr 1; exact sum_congr rfl fun t _ => by push_cast; ring
      · ring
    simp only [h1, sum_add_distrib]
    have e1 : ∑ a : ι, ∑ b : ι, (α a.1 : ℝ) * c a b ^ 2 = ∑ k ∈ range (p + 1), (α k : ℝ) * ((r.choose k - ch r k : ℕ) : ℝ) := by
      rw [← mult α]; exact sum_congr rfl fun a _ => by rw [← mul_sum, row, mul_one]
    have e2 : ∑ a : ι, ∑ b : ι, (β b.1 : ℝ) * c a b ^ 2 = ∑ k ∈ range (p + 1), (β k : ℝ) * ((r.choose k - ch r k : ℕ) : ℝ) := by
      rw [← mult β, sum_comm]; exact sum_congr rfl fun a _ => by rw [← mul_sum, col, mul_one]
    have e3 : ∑ a : ι, ∑ b : ι, ∑ t ∈ range (p + 1), (γ t : ℝ) * ((PP r p t a.1 : ℝ) * PP r p t b.1 * c a b ^ 2) = γ p * r.choose p := by
      rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
      simp only [← mul_sum]
      rw [sum_congr rfl fun t ht => by rw [rel t (by simp at ht; omega)]]
      simp
    have e4 : ∑ a : ι, ∑ b : ι, (δ : ℝ) * (((∑ t ∈ range (p + 1), PP r p t a.1 : ℤ) : ℝ) * ((∑ t ∈ range (p + 1), PP r p t b.1 : ℤ) : ℝ) * c a b ^ 2) = δ * (r.choose p : ℝ) ^ 2 := by
      simp only [← mul_sum]; rw [all]
    rw [e1, e2, e3, e4]; push_cast [-Nat.cast_sub]; rw [← sum_add_distrib]
    congr 2; exact sum_congr rfl fun _ _ => by ring
  have neg : ∑ a : ι, ∑ b : ι, ((α a.1 + β b.1 + ∑ t ∈ range (p + 1), γ t * PP r p t a.1 * PP r p t b.1
      + δ * (∑ t ∈ range (p + 1), PP r p t a.1) * (∑ t ∈ range (p + 1), PP r p t b.1) : ℤ) : ℝ) * c a b ^ 2 ≤ 0 :=
    sum_nonpos fun a _ => sum_nonpos fun b _ => mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2 a.1 (by omega) b.1 (by omega)) (sq_nonneg _)
  rw [total] at neg
  have : (0 : ℝ) < _ := Int.cast_pos.mpr h3
  exact absurd neg (not_le.mpr this)

end Johnson

/-! ### Certificates for the small cases -/

/-- a certificate: the table of eigenvalues, the multipliers `α, β, γ` and `δ` -/
structure Cert where
  r : ℕ
  p : ℕ
  T : List (List ℤ)
  α : List ℤ
  β : List ℤ
  γ : List ℤ
  δ : ℤ

def sumTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumTo f n + f n

lemma sumTo_eq (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

/-- binomial coefficients in a form that evaluates quickly -/
def chF (n k : ℕ) : ℕ := n.descFactorial k / k.factorial
lemma chF_eq (n k : ℕ) : chF n k = n.choose k := (Nat.choose_eq_descFactorial_div_factorial n k).symm

def cF (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chF r (k + 1) - chF r k
lemma cF_eq (r k : ℕ) : cF r k = r.choose k - ch r k := by cases k <;> simp [cF, ch, chF_eq]

def muF (r p j k : ℕ) : ℕ := if k ≤ j then chF (p - k) (j - k) * chF (r - j - k) (p - j) else 0
lemma muF_eq (r p j k : ℕ) : muF r p j k = mu r p j k := by simp [muF, mu, chF_eq]

def sg (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1
lemma sg_eq (n : ℕ) : sg n = (-1) ^ n := by
  unfold sg; split_ifs with h
  · exact (Even.neg_one_pow (Nat.even_iff.mpr h)).symm
  · exact (Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))).symm

namespace Cert
variable (c : Cert)
def tab (t k : ℕ) : ℤ := (c.T.getD t []).getD k 0

def ok : Bool :=
  let n := c.p + 1
  decide (2 * c.p ≤ c.r) &&
  ((List.range n).all fun s => (List.range n).all fun t => decide (sumTo (fun j => sg (j + t) * (chF j t : ℤ) * (chF s j : ℤ)) n = if s = t then 1 else 0)) &&
  ((List.range n).all fun t => (List.range n).all fun k => decide (c.tab t k = sumTo (fun j => sg (j + t) * (chF j t : ℤ) * (muF c.r c.p j k : ℤ)) n)) &&
  ((List.range n).all fun k => (List.range n).all fun l => decide (c.α.getD k 0 + c.β.getD l 0 + sumTo (fun t => c.γ.getD t 0 * c.tab t k * c.tab t l) n
    + c.δ * sumTo (fun t => c.tab t k) n * sumTo (fun t => c.tab t l) n ≤ 0)) &&
  decide (0 < sumTo (fun k => (c.α.getD k 0 + c.β.getD k 0) * (cF c.r k : ℤ)) n + c.γ.getD c.p 0 * (chF c.r c.p : ℤ) + c.δ * (chF c.r c.p : ℤ) ^ 2)

theorem sound (h : c.ok = true) (f : Sub c.r c.p → Sub c.r c.p) (hb : Function.Bijective f) :
    ∃ x y, x ≠ y ∧ #((f x).1 ∩ (f y).1) = #(x.1 ∩ y.1) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Nat.lt_succ_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hT : ∀ t ≤ c.p, ∀ k ≤ c.p, c.tab t k = PP c.r c.p t k := fun t ht k hk => by
    rw [h3 t ht k hk, sumTo_eq, PP]; exact sum_congr rfl fun j _ => by rw [sg_eq, chF_eq, muF_eq]
  refine lp h1 (fun s hs t ht => ?_) (fun k => c.α.getD k 0) (fun k => c.β.getD k 0) (fun k => c.γ.getD k 0) c.δ (fun k hk l hl => ?_) ?_ f hb
  · rw [← h2 s hs t ht, sumTo_eq]; exact sum_congr rfl fun j _ => by rw [sg_eq, chF_eq, chF_eq]
  · have := h4 k hk l hl
    simp only [sumTo_eq] at this
    rw [sum_congr rfl fun t ht => by rw [hT t (by simp at ht; omega) k hk, hT t (by simp at ht; omega) l hl],
      sum_congr rfl fun t ht => hT t (by simp at ht; omega) k hk, sum_congr rfl fun t ht => hT t (by simp at ht; omega) l hl] at this
    exact this
  · simp only [sumTo_eq, cF_eq, chF_eq] at h5; exact h5

end Cert

/-- the 28 pairs with `2p ≤ r ≤ 3p − 2` and `p ≤ 8` -/
def certs : List Cert := [
  ⟨4, 2, [[1, -1, 1], [4, 0, -2], [1, 1, 1]], [-66, 6, 6], [-66, 6, 0], [0, -9, -12], 8⟩,
  ⟨6, 3, [[1, -1, 1, -1], [9, -3, -1, 3], [9, 3, -1, -3], [1, 1, 1, 1]], [-2850, -600, 150, 0], [-2850, -600, 150, 0], [-180, 5, -95, -30], 33⟩,
  ⟨7, 3, [[4, -3, 2, -1], [18, -3, -3, 3], [12, 5, 0, -3], [1, 1, 1, 1]], [-299250, 3150, 3150, 0], [-299250, 3150, 3150, 0], [4995, -5540, 1665, -43020], 1728⟩,
  ⟨8, 4, [[1, -1, 1, -1, 1], [16, -8, 2, 2, -4], [36, 0, -6, 0, 6], [16, 8, 2, -2, -4], [1, 1, 1, 1, 1]], [-128772000, 352800, 0, 352800, 0], [-128772000, 352800, 0, 352800, 0], [-10195920, 156555, -645820, 156555, -10548720], 211248⟩,
  ⟨9, 4, [[5, -4, 3, -2, 1], [40, -14, 0, 5, -4], [60, 6, -8, -3, 6], [20, 11, 4, -1, -4], [1, 1, 1, 1, 1]], [-5604228, -2889432, -3000564, -2603664, -3127572], [-5604228, 238140, 127008, 523908, 0], [-523908, -59535, -50274, -134946, 0], 22331⟩,
  ⟨10, 4, [[15, -10, 6, -3, 1], [80, -20, -4, 8, -4], [90, 15, -9, -6, 6], [24, 14, 6, 0, -4], [1, 1, 1, 1, 1]], [-160700400, -23373000, 176400, -10584000, 0], [-160700400, -23373000, 176400, -10584000, 0], [-176400, -176400, -122500, 121275, 0], 54704⟩,
  ⟨10, 5, [[1, -1, 1, -1, 1, -1], [25, -15, 7, -1, -3, 5], [100, -20, -8, 8, 2, -10], [100, 20, -8, -8, 2, 10], [25, 15, 7, 1, -3, -5], [1, 1, 1, 1, 1, 1]], [-23133600, -4082400, -907200, -1814400, -907200, -1814400], [-23133600, -2268000, 907200, 0, 907200, 0], [-907200, -9072, -16443, -16443, -9072, 0], 6100⟩,
  ⟨11, 5, [[6, -5, 4, -3, 2, -1], [75, -35, 10, 3, -7, 5], [200, -20, -20, 8, 8, -10], [150, 40, -5, -12, -2, 10], [30, 19, 10, 3, -2, -5], [1, 1, 1, 1, 1, 1]], [-5586896700, -2534647500, -1814274000, -1926332100, -1712888100, -2001037500], [-5586896700, -533610000, 186763500, 74705400, 288149400, 0], [-288149400, -21130956, -8591121, -13233528, -55495440, 0], 3896825⟩,
  ⟨12, 5, [[21, -15, 10, -6, 3, -1], [175, -65, 10, 10, -11, 5], [350, -10, -35, 5, 14, -10], [210, 66, 1, -15, -6, 10], [35, 23, 13, 5, -1, -5], [1, 1, 1, 1, 1, 1]], [-9656340618078000, 790169688000, -240310607922000, 790169688000, -113388481206000, 0], [-9656340618078000, 790169688000, -240310607922000, 790169688000, -113388481206000, 0], [-1117128016950, -58637059074, -809787187737, 51641989905, 681299385030, -6866124907950], 187632141725⟩,
  ⟨13, 5, [[56, -35, 20, -10, 4, -1], [350, -105, 5, 20, -15, 5], [560, 14, -52, -1, 20, -10], [280, 98, 10, -17, -10, 10], [40, 27, 16, 7, 0, -5], [1, 1, 1, 1, 1, 1]], [-1209062824719750, -27840332970450, -35453336168250, 46958061150, -11353581310500, 46958061150], [-1209062824719750, -27840332970450, -35500294229400, 46958061150, -11400539371650, 0], [-46958061150, -26912683512, -46958061150, 2443144275, -46958061150, 0], 12359461100⟩,
  ⟨12, 6, [[1, -1, 1, -1, 1, -1, 1], [36, -24, 14, -6, 0, 4, -6], [225, -75, 5, 15, -9, -5, 15], [400, 0, -40, 0, 16, 0, -20], [225, 75, 5, -15, -9, 5, 15], [36, 24, 14, 6, 0, -4, -6], [1, 1, 1, 1, 1, 1, 1]], [-2091751200, -21344400, -85377600, -21344400, -42688800, -21344400, -42688800], [-2091751200, 21344400, -42688800, 21344400, 0, 21344400, 0], [-21344400, -296450, -47432, -160083, -47432, -296450, 0], 41450⟩,
  ⟨13, 6, [[7, -6, 5, -4, 3, -2, 1], [126, -69, 30, -6, -6, 9, -6], [525, -125, -15, 30, -5, -15, 15], [700, 50, -60, -15, 20, 10, -20], [315, 120, 21, -15, -15, 0, 15], [42, 29, 18, 9, 2, -3, -6], [1, 1, 1, 1, 1, 1, 1]], [-5062084513200, -589961829600, -633616354800, -554773190400, -524369617200, -496027303200, -564711404400], [-5062084513200, -25250425200, -68904950400, 9938214000, 40341787200, 68684101200, 0], [-68684101200, -3729897600, -906954048, -790640136, -1527949280, -11386003200, 0], 299455725⟩,
  ⟨14, 6, [[28, -21, 15, -10, 6, -3, 1], [336, -154, 50, 0, -16, 14, -6], [1050, -175, -55, 45, 5, -25, 15], [1120, 140, -76, -36, 20, 20, -20], [420, 175, 43, -12, -20, -5, 15], [48, 34, 22, 12, 4, -2, -6], [1, 1, 1, 1, 1, 1, 1]], [-335273221963680, -52818598953120, -36798286324800, -39696073216800, -36382736470080, -37702972987680, -37700568185280], [-335273221963680, -15118030767840, 902281860480, -1995505031520, 1317831715200, -2404802400, 0], [-1317831715200, -107534747320, -36921732848, -34073044005, -84969684800, -760919559400, 0], 12645054720⟩,
  ⟨15, 6, [[84, -56, 35, -20, 10, -4, 1], [756, -294, 70, 15, -30, 19, -6], [1890, -210, -119, 57, 21, -35, 15], [1680, 280, -84, -62, 16, 30, -20], [540, 240, 71, -6, -24, -10, 15], [54, 39, 26, 15, 6, -1, -6], [1, 1, 1, 1, 1, 1, 1]], [-20832155697607254000, -1113408685538549400, -118371272194375200, -144210807959618400, 66488250028200, -49905742640153400, 66488250028200], [-20832155697607254000, -1113475173788577600, -118437760444403400, -144277296209646600, 66488250028200, -49972230890181600, 0], [-66488250028200, -7045223885700, -66488250028200, -35047760973225, 44662828210000, -66488250028200, 0], 14760533336544⟩,
  ⟨16, 6, [[210, -126, 70, -35, 15, -5, 1], [1512, -504, 84, 42, -48, 24, -6], [3150, -210, -210, 63, 43, -45, 15], [2400, 480, -80, -92, 8, 40, -20], [675, 315, 105, 3, -27, -15, 15], [60, 44, 30, 18, 8, 0, -6], [1, 1, 1, 1, 1, 1, 1]], [-5653473048263040, -208023680120256, -26080562988480, -33584316013248, 5963909952, -7536650721600, 5963909952], [-5653473048263040, -208029644030208, -26086526898432, -33590279923200, 0, -7542614631552, 0], [-5963909952, 3446883440, -5963909952, -5963909952, 3527043520, -5963909952, 0], 1491287205⟩,
  ⟨14, 7, [[1, -1, 1, -1, 1, -1, 1, -1], [49, -35, 23, -13, 5, 1, -5, 7], [441, -189, 51, 9, -21, 9, 9, -21], [1225, -175, -75, 45, 15, -25, -5, 35], [1225, 175, -75, -45, 15, 25, -5, -35], [441, 189, 51, -9, -21, -9, 9, 21], [49, 35, 23, 13, 5, -1, -5, -7], [1, 1, 1, 1, 1, 1, 1, 1]], [-21583443021940800, -1579334737780800, -259963949044800, -241495066612800, -96341193748800, -179451164692800, -76140853588800, -170793876052800], [-21583443021940800, -1408540861728000, -89170072992000, -70701190560000, 74452682304000, -8657288640000, 94653022464000, 0], [-94653022464000, -392522644800, -154349052000, -114352771104, -181549821024, 5742079200, -1449948614400, 0], 44200865275⟩,
  ⟨15, 7, [[8, -7, 6, -5, 4, -3, 2, -1], [196, -119, 63, -25, 2, 9, -11, 7], [1176, -399, 56, 45, -36, -1, 24, -21], [2450, -175, -175, 45, 45, -25, -25, 35], [1960, 385, -70, -81, 0, 35, 10, -35], [588, 273, 91, 3, -24, -17, 3, 21], [56, 41, 28, 17, 8, 1, -4, -7], [1, 1, 1, 1, 1, 1, 1, 1]], [-8422771682148273450, -808581407751567450, -356054169799528200, -412496796951439200, -369474512652820575, -356746096830573450, -338464743895728450, -379715270111377200], [-8422771682148273450, -428866137640190250, 23661100311849000, -32781526840062000, 10240757458556625, 22969173280803750, 41250526215648750, 0], [-41250526215648750, -1669978473070050, -269030600081100, -143382285548073, -187422690801060, -546477031611225, -5887337930223750, 0], 54185060401192⟩,
  ⟨16, 7, [[36, -28, 21, -15, 10, -6, 3, -1], [588, -308, 133, -35, -10, 22, -17, 7], [2646, -714, 21, 105, -45, -21, 39, -21], [4410, -70, -315, 21, 81, -15, -45, 35], [2940, 700, -35, -119, -24, 40, 25, -35], [756, 372, 141, 21, -24, -24, -3, 21], [63, 47, 33, 21, 11, 3, -3, -7], [1, 1, 1, 1, 1, 1, 1, 1]], [-84797775924546542457600, -3580377181833349497600, -4150966902216463929600, -3329226383674878086400, -3488394971468581574400, -3270634472982350073600, -3361115983800928953600, -3362453275177149753600], [-84797775924546542457600, -217923906656199744000, -788513627039314176000, 33226891502271667200, -125941696291431820800, 91818802194799680000, 1337291376220800000, 0], [-91818802194799680000, -5562606617057318400, -1248428461474022400, -799437325482132480, -1108877713026969600, -4283028140879488000, -52284099027089529600, 0], 296011766731167081⟩,
  ⟨17, 7, [[120, -84, 56, -35, 20, -10, 4, -1], [1470, -672, 238, -35, -35, 40, -23, 7], [5292, -1134, -84, 189, -42, -51, 54, -21], [7350, 210, -490, -35, 119, 5, -65, 35], [4200, 1140, 40, -155, -56, 40, 40, -35], [945, 486, 201, 45, -21, -30, -9, 21], [70, 53, 38, 25, 14, 5, -2, -7], [1, 1, 1, 1, 1, 1, 1, 1]], [-272142781062767693984505600, -17539854230846044720022400, -2150770452678738689198400, -451856233086416332574400, -432146951494472557062720, 2019315029256486561600, -357173015352753614414400, 2019315029256486561600], [-272142781062767693984505600, -17541873545875301206584000, -2152789767707995175760000, -453875548115672819136000, -434166266523729043624320, 2019315029256486561600, -359192330382010100976000, 0], [-1720624376085484549680, -107589607783870006080, -82845688386006488800, -83525561827189200576, -55594818965823241104, 2970417639893704000, -2019315029256486561600, 0], 22795609268055948975⟩,
  ⟨18, 7, [[330, -210, 126, -70, 35, -15, 5, -1], [3234, -1302, 378, -14, -77, 63, -29, 7], [9702, -1638, -294, 294, -21, -91, 69, -21], [11550, 750, -690, -130, 155, 35, -85, 35], [5775, 1725, 165, -185, -95, 35, 55, -35], [1155, 615, 271, 75, -15, -35, -15, 21], [77, 59, 43, 29, 17, 7, -1, -7], [1, 1, 1, 1, 1, 1, 1, 1]], [-79773457200742279075046400, -4572595932660975858912000, -347723917621519656672000, -219529097873425901433600, -96861926104754853369600, 101607461243078918400, -56408316750547757049600, 101607461243078918400], [-79773457200742279075046400, -4572697540122218937830400, -347825525082762735590400, -219630705334668980352000, -96963533565997932288000, 0, -56509924211790835968000, 0], [-101607461243078918400, 3389307718009824000, -8172934137744979200, -8718556933088061696, -7437920233518657792, -16511988091228680960, -101607461243078918400, 0], 2308763033127736325⟩,
  ⟨19, 7, [[792, -462, 252, -126, 56, -21, 6, -1], [6468, -2310, 546, 42, -140, 91, -35, 7], [16632, -2178, -648, 414, 24, -141, 84, -21], [17325, 1650, -900, -270, 185, 75, -105, 35], [7700, 2475, 350, -205, -140, 25, 70, -35], [1386, 759, 351, 111, -6, -39, -21, 21], [84, 65, 48, 33, 20, 9, 0, -7], [1, 1, 1, 1, 1, 1, 1, 1]], [-8643661928044049770368195600, -201636713750129524327078800, -29817199875501675744634800, -41447619356421940415863200, 4604777599829618484000, -3396706038662945474793600, -4459446834978750818112000, 4604777599829618484000], [-8643661928044049770368195600, -201641318527729353945562800, -29821804653101505363118800, -41452224134021770034347200, 0, -3401310816262775093277600, -4464051612578580436596000, 0], [-4604777599829618484000, -179556098637734231400, -597369355636834385150, -369448318533953179248, -140848568701132989060, -3699015460181629497000, -4604777599829618484000, 0], 125766535263397345975⟩,
  ⟨16, 8, [[1, -1, 1, -1, 1, -1, 1, -1, 1], [64, -48, 34, -22, 12, -4, -2, 6, -8], [784, -392, 154, -28, -22, 26, -8, -14, 28], [3136, -784, -14, 126, -36, -36, 34, 14, -56], [4900, 0, -350, 0, 90, 0, -50, 0, 70], [3136, 784, -14, -126, -36, 36, 34, -14, -56], [784, 392, 154, 28, -22, -26, -8, 14, 28], [64, 48, 34, 22, 12, 4, -2, -6, -8], [1, 1, 1, 1, 1, 1, 1, 1, 1]], [-1305338857427404800, -17564142176380800, -20323875546374400, -1573486945430400, -3636283844793600, -1389160902729600, -2768823523065600, -1359478770249600, -2755466563449600], [-1305338857427404800, -14808675612931200, -17568408982924800, 1181979618019200, -880817281344000, 1366305660720000, -13356959616000, 1395987793200000, 0], [-1395987793200000, -11184424626375, -797541673500, -278228582775, -886727205936, -315331248375, -612028345500, -12854044578375, 0], 185373053600⟩,
  ⟨17, 8, [[9, -8, 7, -6, 5, -4, 3, -2, 1], [288, -188, 112, -57, 20, 2, -12, 13, -8], [2352, -980, 280, 7, -70, 38, 10, -35, 28], [7056, -1274, -224, 231, 0, -81, 24, 49, -56], [8820, 490, -560, -105, 126, 45, -60, -35, 70], [4704, 1372, 112, -161, -84, 24, 52, 7, -56], [1008, 532, 232, 63, -14, -32, -18, 7, 28], [72, 55, 40, 27, 16, 7, 0, -5, -8], [1, 1, 1, 1, 1, 1, 1, 1, 1]], [-122393895041762744400, -4022515680283500400, -2609436758030502400, -1573825452115316400, -1733854522808808400, -1608318859587840400, -1545079015366286400, -1485729945035736400, -1645604960079480400], [-122393895041762744400, -2376910720204020000, -963831797951022000, 71779507964164000, -88249562729328000, 37286100491640000, 100525944713194000, 159875015043744000, 0], [-159875015043744000, -5015879656712925, -596431695867150, -203617564886450, -185883258589600, -311519901896775, -1412126457892150, -19991355717232900, 0], 62612780252904⟩,
  ⟨18, 8, [[45, -36, 28, -21, 15, -10, 6, -3, 1], [960, -552, 280, -112, 20, 20, -28, 20, -8], [5880, -2058, 406, 112, -140, 35, 43, -56, 28], [14112, -1764, -644, 336, 84, -126, -6, 84, -56], [14700, 1470, -770, -280, 140, 105, -55, -70, 70], [6720, 2184, 328, -176, -140, 0, 64, 28, -56], [1260, 693, 325, 108, 0, -35, -27, 0, 28], [80, 62, 46, 32, 20, 10, 2, -4, -8], [1, 1, 1, 1, 1, 1, 1, 1, 1]], [-6655620239472531469222080, -201656213869892919096960, -105838049171086781028480, -110035894384019424300480, -96646209565007025443520, -100061103970757031822720, -95538644211404751477120, -97599973690492713760320, -97687936923769781709120], [-6655620239472531469222080, -103968276946123137387840, -8150112247316999319360, -12347957460249642591360, 1041727358762756265600, -2373167046987250113600, 2149292712365030232000, 87963233277067948800, 0], [-2149292712365030232000, -99379658335723771005, -16100663263444651320, -7127258185794348030, -6716875578313401072, -13928722467310405755, -76134747685366450080, -1196063732682949630500, 0], 2242722200721042320⟩,
  ⟨19, 8, [[165, -120, 84, -56, 35, -20, 10, -4, 1], [2640, -1350, 588, -182, 0, 55, -50, 27, -8], [12936, -3822, 462, 322, -224, 7, 91, -77, 28], [25872, -2058, -1344, 406, 224, -161, -56, 119, -56], [23100, 3150, -930, -530, 120, 175, -35, -105, 70], [9240, 3255, 654, -161, -200, -35, 70, 49, -56], [1540, 875, 433, 163, 20, -35, -35, -7, 28], [88, 69, 52, 37, 24, 13, 4, -3, -8], [1, 1, 1, 1, 1, 1, 1, 1, 1]], [-10412732426705638442459299971900, -671786230400410892267109609000, -77676590056520269529325292500, -15989905060769726864851437000, -5045170207741495199345004300, -4076525294317067900297616900, 20692546415692977832542900, -4375516608175026520263739500, 0], [-10412732426705638442459299971900, -671786230400410892267109609000, -77676590056520269529325292500, -15989905060769726864851437000, -5045170207741495199345004300, -4076525294317067900297616900, 20692546415692977832542900, -4375516608175026520263739500, 0], [-15776142286800822669697500, -729868016335895692184475, -296120804825097939492000, -273648164927338155108375, -240966609479690475396834, -132865654820579538661440, -273805605580680390884940, -20692546415692977832542900, 0], 69985088520822247980725⟩,
  ⟨20, 8, [[495, -330, 210, -126, 70, -35, 15, -5, 1], [6336, -2904, 1092, -252, -56, 112, -78, 34, -8], [25872, -6468, 336, 672, -308, -56, 154, -98, 28], [44352, -1848, -2388, 396, 424, -176, -126, 154, -56], [34650, 5775, -975, -855, 55, 250, 0, -140, 70], [12320, 4620, 1110, -106, -260, -80, 70, 70, -56], [1848, 1078, 556, 228, 46, -32, -42, -14, 28], [96, 76, 58, 42, 28, 16, 6, -2, -8], [1, 1, 1, 1, 1, 1, 1, 1, 1]], [-65716271923844934170251200, -2576573636773819624905600, -197184548204104592476800, -31172348869312163385600, -32805845249856795043200, -10130292696704785441200, -8784615975022541581200, -17381072023977578389200, 150243625579471678800], [-65716271923844934170251200, -2576723880399399096584400, -197334791829684064155600, -31322592494891635064400, -32956088875436266722000, -10280536322284257120000, -8934859600602013260000, -17531315649557050068000, 0], [-30965272128786974160, -1352699054506178925, -854956129726588500, -700266432782163975, -524959661142095088, -725559505442340660, -7368148604514952800, -150243625579471678800, 0], 183385675361105924⟩,
  ⟨21, 8, [[1287, -792, 462, -252, 126, -56, 21, -6, 1], [13728, -5676, 1848, -294, -168, 196, -112, 41, -8], [48048, -10164, -132, 1194, -372, -164, 232, -119, 28], [72072, -693, -3828, 252, 684, -161, -216, 189, -56], [50050, 9625, -825, -1250, -65, 325, 50, -175, 70], [16016, 6314, 1716, -1, -316, -134, 64, 91, -56], [2184, 1302, 694, 303, 78, -26, -48, -21, 28], [104, 83, 64, 47, 32, 19, 8, -1, -8], [1, 1, 1, 1, 1, 1, 1, 1, 1]], [-121543304996653954778915946788400, -1719574727527571236045301440800, -404702533455425428129876594800, -124744884819804518455913025600, -128619339847815278311883359200, 13634285217711372134020800, -6077569137746206278166833600, -20964681046775333544979982400, 13634285217711372134020800], [-121543304996653954778915946788400, -1719588361812788947417435461600, -404716167740643139502010615600, -124758519105022229828047046400, -128632974133032989684017380000, 13634285217711372134020800, -6091203422963917650300854400, -20978315331993044917114003200, 0], [-13634285217711372134020800, -269205073344934164980325, -467140204441058137141950, -571178824340473233194100, -286404503425187006658960, -707627482148477666556900, -10522547107396701445076400, -13634285217711372134020800, 0], 128261182442249062907416⟩,
  ⟨22, 8, [[3003, -1716, 924, -462, 210, -84, 28, -7, 1], [27456, -10296, 2904, -264, -360, 312, -152, 48, -8], [84084, -15015, -1155, 1914, -390, -327, 325, -140, 28], [112112, 2002, -5698, -88, 1000, -106, -326, 224, -56], [70070, 15015, -385, -1705, -249, 395, 115, -210, 70], [20384, 8372, 2492, 164, -364, -196, 52, 112, -56], [2548, 1547, 847, 388, 116, -17, -53, -28, 28], [112, 90, 70, 52, 36, 22, 10, 0, -8], [1, 1, 1, 1, 1, 1, 1, 1, 1]], [-372241158688273870663352751569093964172800, -2174110755818886115550830143292795027200, -961326020926324253832666403759280352000, -188082084569029065835613858012365987200, -252197325545719935133841171875330492800, 12734988545178547349907606717254400, -27630648402689075576260555635209856000, -27691432258664222407216051767967363200, 12734988545178547349907606717254400], [-372241158688273870663352751569093964172800, -2174123490807431294098180050899512281600, -961338755914869432380016311365997606400, -188094819557574244382963765619083241600, -252210060534265113681191079482047747200, 12734988545178547349907606717254400, -27643383391234254123610463241927110400, -27704167247209400954565959374684617600, 0], [-9308757148384769005185428880499200, -296574400741446524352211544811375, -318756450607701063209080011388800, -671197430222857128542380942615200, -371059230128847744591113704871040, -383379916347108195598907719364700, -12734988545178547349907606717254400, -12734988545178547349907606717254400, 0], 135017796394180192560113750713856⟩]

set_option maxRecDepth 100000 in
lemma certs_ok : certs.all Cert.ok = true := by decide +kernel

lemma certs_cover : ∀ p ≤ 8, ∀ r ≤ 22, 2 * p ≤ r → r + 2 ≤ 3 * p → ∃ c ∈ certs, c.r = r ∧ c.p = p := by decide +kernel

/-- **Theorem B.** For `p ≤ 8` and `2p ≤ r ≤ 3p − 2`, every bijection of the `p`-subsets of an `r`-set fixes an
intersection size. -/
theorem theoremB {r p : ℕ} (hp : p ≤ 8) (h1 : 2 * p ≤ r) (h2 : r + 2 ≤ 3 * p) (f : Sub r p → Sub r p) (hb : Function.Bijective f) :
    ∃ x y, x ≠ y ∧ #((f x).1 ∩ (f y).1) = #(x.1 ∩ y.1) := by
  obtain ⟨c, hc, rfl, rfl⟩ := certs_cover p hp r (by omega) h1 h2
  exact c.sound (List.all_eq_true.mp certs_ok c hc) f hb

/-- **Corollary.** Whenever `1 ≤ min(p, r − p) ≤ 8`, every bijection of the `p`-subsets of an `r`-set fixes an
intersection size. -/
theorem corollary {r p : ℕ} (h1 : 1 ≤ min p (r - p)) (h8 : min p (r - p) ≤ 8) (f : Sub r p → Sub r p) (hb : Function.Bijective f) :
    ∃ x y, x ≠ y ∧ #((f x).1 ∩ (f y).1) = #(x.1 ∩ y.1) := by
  by_cases hA : 3*p ≤ r+1 ∨ 2*r ≤ 3*p+1
  · exact theoremA (by omega) (by omega) hA f hb
  push Not at hA
  by_cases h : 2 * p ≤ r
  · exact theoremB (by omega) h (by omega) f hb
  · have hpr : p ≤ r := by omega
    let c := cpl hpr
    obtain ⟨x, y, hne, hxy⟩ := theoremB (r := r) (p := r-p) (by omega) (by omega) (by omega) (fun x => c (f (c.symm x)))
      (c.bijective.comp (hb.comp c.symm.bijective))
    refine ⟨c.symm x, c.symm y, fun e => hne (c.symm.injective e), ?_⟩
    have h1 := cpl_inter hpr (f (c.symm x)) (f (c.symm y))
    have h2 := cpl_inter hpr (c.symm x) (c.symm y)
    rw [show cpl hpr (c.symm x) = x from c.apply_symm_apply x, show cpl hpr (c.symm y) = y from c.apply_symm_apply y] at h2
    change #((c (f (c.symm x))).1 ∩ (c (f (c.symm y))).1) + _ = _ at h1
    omega

end PSubsets

#print axioms PSubsets.theoremA
#print axioms PSubsets.theoremB
#print axioms PSubsets.corollary
