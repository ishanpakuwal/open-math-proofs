import Cds.Pos

/-!
# Theorem 2.18 of Adamyk–Holmes–Mayfield–Moritz–Scheepers–Tenner–Wauck (arXiv:1410.2353)

A permutation `π ∈ S_n` is written in inverse image notation `[a₁ ⋯ aₙ]`. We work with its
*framed* word `u : Perm (Fin (n+1))`, `u 0 = 0`, `u i = aᵢ` (position ↦ letter).

Pointers (Section 1). For `1 ≤ x ≤ n-1` the pointer `(x, x+1)` occurs twice: as the right
pointer of the letter `x` and as the left pointer of the letter `x+1`. The gap between the
letters at positions `g` and `g+1` is gap `g`. In the string of letters and pointers, an
occurrence in gap `g` comes before every occurrence in a later gap, and inside one gap the
right pointer of the letter on the left comes before the left pointer of the letter on the
right. So we give the right pointer of `x` the key `2·pos(x)` and the left pointer of `x+1`
the key `2·(pos(x+1)-1)+1`; keys order the occurrences as in the string.

cds (Definition 2.1). If the pointers `p = (x,x+1)` and `q = (y,y+1)` occur as
`p ⋯ q ⋯ p ⋯ q`, cds swaps the block of letters between the first `p` and the first `q`
with the block between the second `p` and the second `q`.

Sortable: some sequence of cds operations reaches the identity.
`C_π = Y_π X` (Definition 2.4) with `X = (0 1 ⋯ n)` and `Y_π = (aₙ ⋯ a₁ 0)`, so
`C_π(a) = ` the letter before `a+1` in the cyclic word `0 a₁ ⋯ aₙ`.
-/

open Equiv Function

namespace Cds

variable {n : ℕ}

/-- Framed words: `u i` is the letter at position `i`; position `0` holds the frame `0`. -/
abbrev W (n : ℕ) := Perm (Fin (n + 1))

/-- Key of the right pointer `(x, x+1)` of the letter `x`. -/
def rkey (u : W n) (x : Fin (n + 1)) : ℕ := 2 * (u.symm x : ℕ)
/-- Key of the left pointer `(x, x+1)` of the letter `x+1`. -/
def lkey (u : W n) (x : Fin (n + 1)) : ℕ := 2 * ((u.symm (x + 1) : ℕ) - 1) + 1
def lo (u : W n) (x : Fin (n + 1)) : ℕ := min (rkey u x) (lkey u x)
def hi (u : W n) (x : Fin (n + 1)) : ℕ := max (rkey u x) (lkey u x)

/-- `x` names a pointer `(x, x+1)` with `1 ≤ x` and `x + 1 ≤ n`. -/
def Ptr (x : Fin (n + 1)) : Prop := 1 ≤ (x : ℕ) ∧ (x : ℕ) + 1 ≤ n

/-- The occurrences of the pointers `x` and `y` alternate as `x ⋯ y ⋯ x ⋯ y`. -/
def Alt (u : W n) (x y : Fin (n + 1)) : Prop :=
  lo u x < lo u y ∧ lo u y < hi u x ∧ hi u x < hi u y

/-- Swap the blocks of positions `(g1, g2]` and `(g3, g4]`. -/
def blockSwap (u : W n) (g1 g2 g3 g4 : ℕ) : Fin (n + 1) → Fin (n + 1) :=
  fun i => u ⟨iota g1 g2 g3 g4 i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- One cds operation: the gaps of the four occurrences, in order, are
`lo x / 2 ≤ lo y / 2 ≤ hi x / 2 ≤ hi y / 2`. -/
def Step (u v : W n) : Prop :=
  ∃ x y, Ptr x ∧ Ptr y ∧ Alt u x y ∧
    ⇑v = blockSwap u (lo u x / 2) (lo u y / 2) (hi u x / 2) (hi u y / 2)

/-- cds-sortable: some sequence of cds operations ends at the identity. -/
def Sortable (u : W n) : Prop := Relation.ReflTransGen Step u 1

/-- `C_π = Y_π X`. -/
def C (u : W n) (a : Fin (n + 1)) : Fin (n + 1) := u (u.symm (a + 1) - 1)

/-- `0` and `n` lie in the same cycle of `C_π` (strategic pile nonempty). -/
def SameCyc0n (u : W n) : Prop := ∃ k, (C u)^[k] 0 = Fin.last n

/-- Remove `x` and `y` from the cycles of `f` (they become fixed points). -/
def Spl {α : Type*} [DecidableEq α] (f : α → α) (x y a : α) : α :=
  if a = x ∨ a = y then a
  else if f a ≠ x ∧ f a ≠ y then f a
  else if f (f a) ≠ x ∧ f (f a) ≠ y then f (f a)
  else f (f (f a))

/-! ## Basic facts -/

lemma C_injective (u : W n) : Injective (C u) := by
  intro a b h
  unfold C at h
  have h1 := u.injective h
  have h2 : u.symm (a + 1) = u.symm (b + 1) := sub_left_inj.mp h1
  exact add_right_cancel (u.symm.injective h2)

lemma ptr_succ_val {x : Fin (n + 1)} (hx : Ptr x) : ((x + 1 : Fin (n + 1)) : ℕ) = x + 1 := by
  rw [Fin.val_add_one]; split_ifs with h
  · exfalso; have := congrArg Fin.val h; simp at this; unfold Ptr at hx; omega
  · rfl

lemma pos_ne_zero {u : W n} (h0 : u 0 = 0) {v : Fin (n + 1)} (hv : v ≠ 0) :
    1 ≤ (u.symm v : ℕ) := by
  rcases Nat.eq_zero_or_pos (u.symm v : ℕ) with h | h
  · exfalso; apply hv
    have : u.symm v = 0 := Fin.ext h
    rw [← u.apply_symm_apply v, this, h0]
  · exact h

lemma mk_eq_iff (u : W n) (k : ℕ) (hk : k < n + 1) (v : Fin (n + 1)) :
    u ⟨k, hk⟩ = v ↔ k = (u.symm v : ℕ) := by
  constructor
  · rintro rfl; simp
  · intro h; rw [show (⟨k, hk⟩ : Fin (n + 1)) = u.symm v from Fin.ext h]; simp

/-- The letter at position `k` (taken mod `n+1`). -/
def at' (u : W n) (k : ℕ) : Fin (n + 1) := u ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

lemma at'_eq_iff (u : W n) {k : ℕ} (hk : k < n + 1) (v : Fin (n + 1)) :
    at' u k = v ↔ k = (u.symm v : ℕ) := by
  unfold at'
  rw [show (⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = ⟨k, hk⟩ from
    Fin.ext (Nat.mod_eq_of_lt hk)]
  exact mk_eq_iff u k hk v

/-- `C_π(a)` is the letter at the cyclic predecessor of the position of `a+1`. -/
lemma C_eq (u : W n) (a : Fin (n + 1)) : C u a = at' u (pm n (u.symm (a + 1) : ℕ)) := by
  unfold C at'; congr 1; ext
  simp only [Fin.val_mk]
  rw [Nat.mod_eq_of_lt (by unfold pm; split_ifs <;> omega), Fin.coe_sub_one]
  rcases eq_or_ne (u.symm (a + 1)) 0 with h | h
  · simp [h, pm]
  · have : (u.symm (a + 1) : ℕ) ≠ 0 := fun e => h (Fin.ext e)
    simp [h, this, pm]

section geometry

variable {u : W n} {x y : Fin (n + 1)}

/-- The position form of the splice. -/
lemma spl_eq_PS (h0 : u 0 = 0) (hx : Ptr x) (hy : Ptr y) (hxy : x ≠ y) (a : Fin (n + 1)) :
    Spl (C u) x y a = at' u (PS n (u.symm x : ℕ) (u.symm (x + 1) : ℕ) (u.symm y : ℕ)
      (u.symm (y + 1) : ℕ) (u.symm (a + 1) : ℕ)) := by
  set P : ℕ := (u.symm x : ℕ) with hP
  set Q : ℕ := (u.symm (x + 1) : ℕ) with hQ
  set R : ℕ := (u.symm y : ℕ) with hR
  set S : ℕ := (u.symm (y + 1) : ℕ) with hS
  set j : ℕ := (u.symm (a + 1) : ℕ) with hj
  have hx0 : x + 1 ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [ptr_succ_val hx] at this; simp at this
  have hy0 : y + 1 ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [ptr_succ_val hy] at this; simp at this
  have hQ1 : 1 ≤ Q := pos_ne_zero h0 hx0
  have hS1 : 1 ≤ S := pos_ne_zero h0 hy0
  have hPn : P < n + 1 := (u.symm x).isLt
  have hQn : Q < n + 1 := (u.symm (x + 1)).isLt
  have hRn : R < n + 1 := (u.symm y).isLt
  have hSn : S < n + 1 := (u.symm (y + 1)).isLt
  have hjn : j < n + 1 := (u.symm (a + 1)).isLt
  have hPR : P ≠ R := by
    intro h; apply hxy; apply u.symm.injective; exact Fin.ext h
  have eqv : ∀ v w : Fin (n + 1), (v = w ↔ ((u.symm (v + 1)) : ℕ) = u.symm (w + 1)) := by
    intro v w; constructor
    · rintro rfl; rfl
    · intro h; exact add_right_cancel (u.symm.injective (Fin.ext h))
  have hax : a = x ↔ j = Q := eqv a x
  have hay : a = y ↔ j = S := eqv a y
  have mkx : ∀ k, k < n + 1 → (at' u k = x ↔ k = P) := fun k hk => at'_eq_iff u hk x
  have mky : ∀ k, k < n + 1 → (at' u k = y ↔ k = R) := fun k hk => at'_eq_iff u hk y
  have Cx : C u x = at' u (Q - 1) := by
    rw [C_eq]; congr 1; unfold pm; split_ifs <;> omega
  have Cy : C u y = at' u (S - 1) := by
    rw [C_eq]; congr 1; unfold pm; split_ifs <;> omega
  have E : ∀ k, k < n + 1 → (k = P ∨ k = R) → C u (at' u k) = at' u (nx P Q S k) := by
    intro k hk hkPR
    by_cases hkP : k = P
    · rw [(mkx k hk).2 hkP, Cx]; congr 1; unfold nx; simp [hkP]
    · rw [(mky k hk).2 (hkPR.resolve_left hkP), Cy]; congr 1; unfold nx; simp [hkP]
  have hpm : pm n j < n + 1 := by unfold pm; split_ifs <;> omega
  have Ca : C u a = at' u (pm n j) := C_eq u a
  unfold Spl
  by_cases hjQ : j = Q
  · have : a = x := hax.2 hjQ
    rw [if_pos (Or.inl this)]
    simp only [PS, if_pos hjQ]; rw [(mkx P hPn).2 rfl]; exact this
  by_cases hjS : j = S
  · have : a = y := hay.2 hjS
    rw [if_pos (Or.inr this)]
    simp only [PS, if_neg hjQ, if_pos hjS]; rw [(mky R hRn).2 rfl]; exact this
  have hnot : ¬ (a = x ∨ a = y) := by
    rintro (h | h)
    · exact hjQ (hax.1 h)
    · exact hjS (hay.1 h)
  rw [if_neg hnot]
  simp only [PS, if_neg hjQ, if_neg hjS]
  rw [Ca]
  by_cases h1 : pm n j ≠ P ∧ pm n j ≠ R
  · rw [if_pos h1, if_pos ⟨fun h => h1.1 ((mkx _ hpm).1 h), fun h => h1.2 ((mky _ hpm).1 h)⟩]
  have h1' : ¬ (at' u (pm n j) ≠ x ∧ at' u (pm n j) ≠ y) := by
    rintro ⟨h2, h3⟩; apply h1
    exact ⟨fun h => h2 ((mkx _ hpm).2 h), fun h => h3 ((mky _ hpm).2 h)⟩
  rw [if_neg h1, if_neg h1']
  have h1PR : pm n j = P ∨ pm n j = R := by
    by_contra h; push_neg at h; exact h1 h
  rw [E _ hpm h1PR]
  have hnx : nx P Q S (pm n j) < n + 1 := by unfold nx; split_ifs <;> omega
  by_cases h2 : nx P Q S (pm n j) ≠ P ∧ nx P Q S (pm n j) ≠ R
  · rw [if_pos h2, if_pos ⟨fun h => h2.1 ((mkx _ hnx).1 h), fun h => h2.2 ((mky _ hnx).1 h)⟩]
  have h2' : ¬ (at' u (nx P Q S (pm n j)) ≠ x ∧ at' u (nx P Q S (pm n j)) ≠ y) := by
    rintro ⟨h3, h4⟩; apply h2
    exact ⟨fun h => h3 ((mkx _ hnx).2 h), fun h => h4 ((mky _ hnx).2 h)⟩
  rw [if_neg h2, if_neg h2']
  have h2PR : nx P Q S (pm n j) = P ∨ nx P Q S (pm n j) = R := by
    by_contra h; push_neg at h; exact h2 h
  rw [E _ hnx h2PR]

lemma alt_ne (ha : Alt u x y) : x ≠ y := by
  rintro rfl; exact lt_irrefl _ ha.1

lemma gaps_x (h0 : u 0 = 0) (hx : Ptr x) :
    (lo u x / 2 = (u.symm x : ℕ) ∧ hi u x / 2 = (u.symm (x + 1) : ℕ) - 1 ∧
        (u.symm x : ℕ) < u.symm (x + 1)) ∨
      (lo u x / 2 = (u.symm (x + 1) : ℕ) - 1 ∧ hi u x / 2 = (u.symm x : ℕ) ∧
        (u.symm (x + 1) : ℕ) < u.symm x) := by
  have hx0 : x + 1 ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [ptr_succ_val hx] at this; simp at this
  have hQ1 := pos_ne_zero h0 hx0
  have hPQ : (u.symm x : ℕ) ≠ u.symm (x + 1) := by
    intro h; have := u.symm.injective (Fin.ext h)
    have h2 := congrArg Fin.val this; rw [ptr_succ_val hx] at h2; omega
  unfold lo hi rkey lkey
  rcases Nat.lt_or_gt_of_ne hPQ with h | h
  · left; simp only [_root_.min_def, _root_.max_def]; split_ifs <;> omega
  · right; simp only [_root_.min_def, _root_.max_def]; split_ifs <;> omega

lemma keys_le (x : Fin (n + 1)) : hi u x ≤ 2 * n + 1 := by
  have := (u.symm x).isLt; have := (u.symm (x + 1)).isLt
  unfold hi rkey lkey; simp only [_root_.max_def]; split_ifs <;> omega

/-- **Lemma 2.7.** After a cds with context `{x, y}`, `C` is `C` with `x` and `y` spliced out. -/
lemma C_step (h0 : u 0 = 0) (hx : Ptr x) (hy : Ptr y) (ha : Alt u x y) (v : W n)
    (hv : ⇑v = blockSwap u (lo u x / 2) (lo u y / 2) (hi u x / 2) (hi u y / 2))
    (a : Fin (n + 1)) : C v a = Spl (C u) x y a := by
  have hxy := alt_ne ha
  rw [spl_eq_PS h0 hx hy hxy a]
  have gx := gaps_x h0 hx
  have gy := gaps_x h0 hy
  have halt := ha
  unfold Alt at halt
  have kx := keys_le (u := u) x
  have ky := keys_le (u := u) y
  set g1 := lo u x / 2 with hg1
  set g2 := lo u y / 2 with hg2
  set g3 := hi u x / 2 with hg3
  set g4 := hi u y / 2 with hg4
  have h12 : g1 ≤ g2 := Nat.div_le_div_right halt.1.le
  have h23 : g2 ≤ g3 := Nat.div_le_div_right halt.2.1.le
  have h34 : g3 ≤ g4 := Nat.div_le_div_right halt.2.2.le
  have h14 : g1 < g4 := by omega
  have h4 : g4 ≤ n := by omega
  set i := v.symm (a + 1) with hiv
  have hvi : v i = a + 1 := by simp [hiv]
  have hiota : iota g1 g2 g3 g4 i < n + 1 := Nat.lt_succ_of_le (iota_le h12 h23 h34 h4 _ (by omega))
  have hvi2 : v i = at' u (iota g1 g2 g3 g4 i) := by rw [hv]; rfl
  have hj : (u.symm (a + 1) : ℕ) = iota g1 g2 g3 g4 i := by
    rw [← hvi, hvi2]; exact ((at'_eq_iff u hiota _).1 rfl).symm
  have hCv : C v a = at' u (iota g1 g2 g3 g4 (pm n i)) := by
    unfold C; rw [← hiv]
    have : v (i - 1) = at' u (iota g1 g2 g3 g4 ((i - 1 : Fin (n + 1)) : ℕ)) := by rw [hv]; rfl
    rw [this]; congr 2
    rw [Fin.coe_sub_one]; unfold pm
    rcases eq_or_ne i 0 with h | h
    · simp [h]
    · have : (i : ℕ) ≠ 0 := fun e => h (Fin.ext e)
      simp [h, this]
  rw [hCv, iota_pm h12 h23 h34 h14 h4 _ (by omega), ← hj]
  congr 1
  have hP := (u.symm x).isLt
  have hQ := (u.symm (x + 1)).isLt
  have hR := (u.symm y).isLt
  have hS := (u.symm (y + 1)).isLt
  have hx0 : x + 1 ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [ptr_succ_val hx] at this; simp at this
  have hy0 : y + 1 ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [ptr_succ_val hy] at this; simp at this
  have hx1 : x ≠ 0 := by intro h; rw [h] at hx; exact absurd hx.1 (by simp)
  have hy1 : y ≠ 0 := by intro h; rw [h] at hy; exact absurd hy.1 (by simp)
  have hPQ : (u.symm x : ℕ) ≠ u.symm (x + 1) := by omega
  have hRS : (u.symm y : ℕ) ≠ u.symm (y + 1) := by omega
  have hPR : (u.symm x : ℕ) ≠ u.symm y := fun h => hxy (u.symm.injective (Fin.ext h))
  have hQS : (u.symm (x + 1) : ℕ) ≠ u.symm (y + 1) :=
    fun h => hxy (add_right_cancel (u.symm.injective (Fin.ext h)))
  apply Jf_PS_aux ⟨pos_ne_zero h0 hx1, by omega⟩ ⟨pos_ne_zero h0 hx0, by omega⟩
    ⟨pos_ne_zero h0 hy1, by omega⟩ ⟨pos_ne_zero h0 hy0, by omega⟩ hPQ hRS hPR hQS gx gy
  · unfold lo hi rkey lkey at halt; exact halt
  · omega


end geometry

/-! ## Splicing preserves "same cycle" -/

section splice

variable {α : Type*} [DecidableEq α] {f : α → α} {x y : α}

lemma spl_spec (hf : Injective f) (hxy : x ≠ y) {a : α} (ha : ¬ (a = x ∨ a = y)) :
    ∃ j, 1 ≤ j ∧ Spl f x y a = f^[j] a ∧ ¬ (f^[j] a = x ∨ f^[j] a = y) ∧
      ∀ i, 1 ≤ i → i < j → (f^[i] a = x ∨ f^[i] a = y) := by
  unfold Spl; rw [if_neg ha]
  by_cases h1 : f a ≠ x ∧ f a ≠ y
  · refine ⟨1, le_rfl, by rw [if_pos h1]; rfl, ?_, fun i hi hi' => by omega⟩
    simp only [iterate_one]; tauto
  rw [if_neg h1]
  have h1' : f a = x ∨ f a = y := by tauto
  by_cases h2 : f (f a) ≠ x ∧ f (f a) ≠ y
  · refine ⟨2, by norm_num, by rw [if_pos h2]; rfl, ?_, fun i hi hi' => ?_⟩
    · simp only [iterate_succ, comp]; simp only [iterate_zero, id]; tauto
    · obtain rfl : i = 1 := by omega
      simpa using h1'
  rw [if_neg h2]
  have h2' : f (f a) = x ∨ f (f a) = y := by tauto
  refine ⟨3, by norm_num, rfl, ?_, fun i hi hi' => ?_⟩
  · simp only [iterate_succ, comp, iterate_zero, id]
    have n1 : f a ≠ f (f a) := by
      intro e; have e' := hf e; apply ha; rcases h1' with e1 | e1
      · left; rw [e', e1]
      · right; rw [e', e1]
    have n2 : f (f (f a)) ≠ f a := by
      intro e; have e' := hf e; apply ha; rcases h2' with e2 | e2
      · left; rw [← e', e2]
      · right; rw [← e', e2]
    have n3 : f (f (f a)) ≠ f (f a) := fun e => n1 (hf e).symm
    rintro (e | e) <;> rcases h1' with e1 | e1 <;> rcases h2' with e2 | e2 <;>
      first
      | exact n1 (e1.trans e2.symm)
      | exact n2 (e.trans e1.symm)
      | exact n3 (e.trans e2.symm)
  · interval_cases i
    · simpa using h1'
    · simpa using h2'

lemma spl_not_mem (hf : Injective f) (hxy : x ≠ y) {a : α} (ha : ¬ (a = x ∨ a = y)) :
    ¬ (Spl f x y a = x ∨ Spl f x y a = y) := by
  obtain ⟨j, -, hj, hj2, -⟩ := spl_spec hf hxy ha
  rw [hj]; exact hj2

lemma spl_reach_iff (hf : Injective f) (hxy : x ≠ y) {a b : α}
    (ha : ¬ (a = x ∨ a = y)) (hb : ¬ (b = x ∨ b = y)) :
    (∃ k, f^[k] a = b) ↔ ∃ m, (Spl f x y)^[m] a = b := by
  constructor
  · rintro ⟨k, hk⟩
    induction k using Nat.strong_induction_on generalizing a with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact ⟨0, hk⟩
      obtain ⟨j, hj1, hj, hj2, hj3⟩ := spl_spec hf hxy ha
      by_cases hjk : j ≤ k
      · have : f^[k - j] (f^[j] a) = b := by
          rw [← iterate_add_apply, Nat.sub_add_cancel hjk]; exact hk
        obtain ⟨m, hm⟩ := ih (k - j) (by omega) hj2 this
        exact ⟨m + 1, by rw [iterate_succ_apply, hj]; exact hm⟩
      · exact absurd (hk ▸ hj3 k hk0 (by omega)) hb
  · rintro ⟨m, hm⟩
    induction m generalizing a with
    | zero => exact ⟨0, hm⟩
    | succ m ih =>
      obtain ⟨j, -, hj, hj2, -⟩ := spl_spec hf hxy ha
      rw [iterate_succ_apply, hj] at hm
      obtain ⟨k, hk⟩ := ih hj2 hm
      exact ⟨k + j, by rw [iterate_add_apply]; exact hk⟩

end splice

/-! ## Consequences of Lemma 2.7 -/

section consequences

variable {u : W n} {x y : Fin (n + 1)}

lemma ptr_ne_zero {x : Fin (n + 1)} (hx : Ptr x) : x ≠ 0 := by
  intro h; have := hx.1; rw [h] at this; simp at this

lemma ptr_ne_last {x : Fin (n + 1)} (hx : Ptr x) : x ≠ Fin.last n := by
  intro h; have := hx.2; rw [h] at this; simp at this

lemma step_frame {u v : W n} (h0 : u 0 = 0) (h : Step u v) : v 0 = 0 := by
  obtain ⟨x, y, -, -, -, hv⟩ := h
  rw [hv]; unfold blockSwap; convert h0 using 2; ext; simp [iota_zero]

lemma step_C {u v : W n} (h0 : u 0 = 0) (hx : Ptr x) (hy : Ptr y) (ha : Alt u x y)
    (hv : ⇑v = blockSwap u (lo u x / 2) (lo u y / 2) (hi u x / 2) (hi u y / 2)) :
    C v = Spl (C u) x y := funext (C_step h0 hx hy ha v hv)

lemma step_sameCyc {u v : W n} (h0 : u 0 = 0) (h : Step u v) :
    SameCyc0n u ↔ SameCyc0n v := by
  obtain ⟨x, y, hx, hy, ha, hv⟩ := h
  unfold SameCyc0n
  rw [step_C h0 hx hy ha hv]
  apply spl_reach_iff (C_injective u) (alt_ne ha)
  · rintro (e | e)
    · exact ptr_ne_zero hx e.symm
    · exact ptr_ne_zero hy e.symm
  · rintro (e | e)
    · exact ptr_ne_last hx e.symm
    · exact ptr_ne_last hy e.symm

lemma C_ptr_ne (h0 : u 0 = 0) (hx : Ptr x) (ha : Alt u x y) : C u x ≠ x := by
  intro h
  have hx0 : x + 1 ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [ptr_succ_val hx] at this; simp at this
  have hQ1 := pos_ne_zero h0 hx0
  rw [C_eq, at'_eq_iff u (by unfold pm; split_ifs <;> omega)] at h
  unfold pm at h
  unfold Alt lo hi rkey lkey at ha
  simp only [_root_.min_def, _root_.max_def] at ha
  split_ifs at h ha <;> omega

/-- Number of fixed points of `C_π`. -/
def fixc (u : W n) : ℕ := (Finset.univ.filter fun a => C u a = a).card

lemma step_fixc {u v : W n} (h0 : u 0 = 0) (h : Step u v) : fixc u < fixc v := by
  obtain ⟨x, y, hx, hy, ha, hv⟩ := h
  have hC := step_C h0 hx hy ha hv
  unfold fixc
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hC]; unfold Spl; simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact C_ptr_ne h0 hx ha
  · intro a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro ha'
    rw [hC]; unfold Spl
    split_ifs with h1 h2
    · rfl
    · exact ha'
    · exfalso; apply h2; rw [ha']; tauto
    · exfalso; apply h2; rw [ha']; tauto

lemma fixc_le (u : W n) : fixc u ≤ n + 1 := by
  unfold fixc
  calc _ ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_filter_le _ _
    _ = n + 1 := by simp

/-- A cds step exists for an alternating pair. -/
lemma exists_step (h0 : u 0 = 0) (hx : Ptr x) (hy : Ptr y) (ha : Alt u x y) :
    ∃ v : W n, Step u v := by
  have halt := ha
  unfold Alt at halt
  have kx := keys_le (u := u) x
  have ky := keys_le (u := u) y
  have h12 : lo u x / 2 ≤ lo u y / 2 := Nat.div_le_div_right halt.1.le
  have h23 : lo u y / 2 ≤ hi u x / 2 := Nat.div_le_div_right halt.2.1.le
  have h34 : hi u x / 2 ≤ hi u y / 2 := Nat.div_le_div_right halt.2.2.le
  have h4 : hi u y / 2 ≤ n := by omega
  have hinj : Injective (blockSwap u (lo u x / 2) (lo u y / 2) (hi u x / 2) (hi u y / 2)) := by
    intro i i' e
    unfold blockSwap at e
    have e2 := congrArg Fin.val (u.injective e)
    simp only at e2
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (iota_le h12 h23 h34 h4 _ (Nat.lt_succ_iff.mp i.isLt))),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (iota_le h12 h23 h34 h4 _ (Nat.lt_succ_iff.mp i'.isLt)))] at e2
    exact Fin.ext (iota_inj h12 h23 h34 e2)
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), x, y, hx, hy, ha, rfl⟩

end consequences

/-! ## Fixed points of cds (Lemma 2.3, in the form needed) -/

section fixedpoints

variable {u : W n}

/-- The letter with value `t`. -/
def lt' (n t : ℕ) : Fin (n + 1) := ⟨t % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Position of the letter with value `t`. -/
def posn (u : W n) (t : ℕ) : ℕ := (u.symm (lt' n t) : ℕ)

lemma lt'_val {t : ℕ} (ht : t ≤ n) : ((lt' n t : Fin (n + 1)) : ℕ) = t := by
  simp [lt', Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht)]

lemma lt'_of (x : Fin (n + 1)) : lt' n x = x := by
  ext; rw [lt'_val (Nat.lt_succ_iff.mp x.isLt)]

lemma lt'_succ {t : ℕ} (ht : t + 1 ≤ n) : lt' n t + 1 = lt' n (t + 1) := by
  ext; rw [Fin.val_add_one, lt'_val ht]
  split_ifs with h
  · exfalso; have := congrArg Fin.val h; rw [lt'_val (by omega)] at this; simp at this; omega
  · rw [lt'_val (by omega)]

lemma posn_lt (u : W n) (t : ℕ) : posn u t ≤ n := Nat.lt_succ_iff.mp (u.symm _).isLt

lemma posn_inj {t t' : ℕ} (ht : t ≤ n) (ht' : t' ≤ n) (h : posn u t = posn u t') : t = t' := by
  have := u.symm.injective (Fin.ext h)
  have := congrArg Fin.val this; rwa [lt'_val ht, lt'_val ht'] at this

lemma posn_pos (h0 : u 0 = 0) {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) : 1 ≤ posn u t := by
  apply pos_ne_zero h0; intro h; have := congrArg Fin.val h; rw [lt'_val ht] at this; simp at this
  omega

lemma ptr_lt' {t : ℕ} (h1 : 1 ≤ t) (h2 : t + 1 ≤ n) : Ptr (lt' n t) := by
  unfold Ptr; rw [lt'_val (by omega)]; omega

/-- No alternation with `lt' n t`, in terms of positions. -/
lemma noalt_keys {x : Fin (n + 1)} (hx : Ptr x) {t : ℕ} (h1 : 1 ≤ t) (h2 : t + 1 ≤ n)
    (hna : ¬ Alt u x (lt' n t) ∧ ¬ Alt u (lt' n t) x) :
    ¬ (lo u x < min (2 * posn u t) (2 * (posn u (t + 1) - 1) + 1) ∧
        min (2 * posn u t) (2 * (posn u (t + 1) - 1) + 1) < hi u x ∧
        hi u x < max (2 * posn u t) (2 * (posn u (t + 1) - 1) + 1)) ∧
    ¬ (min (2 * posn u t) (2 * (posn u (t + 1) - 1) + 1) < lo u x ∧
        lo u x < max (2 * posn u t) (2 * (posn u (t + 1) - 1) + 1) ∧
        max (2 * posn u t) (2 * (posn u (t + 1) - 1) + 1) < hi u x) := by
  have e : lo u (lt' n t) = min (2 * posn u t) (2 * (posn u (t + 1) - 1) + 1) ∧
      hi u (lt' n t) = max (2 * posn u t) (2 * (posn u (t + 1) - 1) + 1) := by
    unfold lo hi rkey lkey posn; rw [lt'_succ h2]; exact ⟨rfl, rfl⟩
  unfold Alt at hna; rw [e.1, e.2] at hna; exact hna

lemma closure (M : ℕ → Prop) {t0 : ℕ} (h1 : 1 ≤ t0) (h2 : t0 ≤ n) (h : M t0)
    (down : ∀ t, 2 ≤ t → t ≤ n → M t → M (t - 1))
    (up : ∀ t, 1 ≤ t → t + 1 ≤ n → M t → M (t + 1)) : ∀ t, 1 ≤ t → t ≤ n → M t := by
  have hup : ∀ d, t0 + d ≤ n → M (t0 + d) := by
    intro d; induction d with
    | zero => intro; simpa using h
    | succ d ih => intro hd; exact up (t0 + d) (by omega) (by omega) (ih (by omega))
  have hdown : ∀ d, d + 1 ≤ t0 → M (t0 - d) := by
    intro d; induction d with
    | zero => intro; simpa using h
    | succ d ih =>
      intro hd; have := down (t0 - d) (by omega) (by omega) (ih (by omega))
      rwa [show t0 - d - 1 = t0 - (d + 1) by omega] at this
  intro t ht1 ht2
  rcases le_total t0 t with hle | hle
  · have := hup (t - t0) (by omega); rwa [Nat.add_sub_cancel' hle] at this
  · have := hdown (t0 - t) (by omega); rwa [Nat.sub_sub_self hle] at this

/-- The interval argument (proof of Theorem 2.19 / Lemma 2.3): a pointer that alternates
with no other pointer is an adjacency, or `x+1` is the first letter and `x` the last. -/
lemma lonely_ptr (h0 : u 0 = 0) {x : Fin (n + 1)} (hx : Ptr x)
    (hna : ∀ y, Ptr y → ¬ Alt u x y ∧ ¬ Alt u y x) :
    C u x = x ∨ ((u.symm (x + 1) : ℕ) = 1 ∧ (u.symm x : ℕ) = n) := by
  have hx0 : x + 1 ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [ptr_succ_val hx] at this; simp at this
  have hQ1 := pos_ne_zero h0 hx0
  have hP1 := pos_ne_zero h0 (ptr_ne_zero hx)
  set X : ℕ := (x : ℕ) with hX
  have hXn : X + 1 ≤ n := hx.2
  have hX1 : 1 ≤ X := hx.1
  have ePx : posn u X = (u.symm x : ℕ) := by unfold posn; rw [hX, lt'_of]
  have eQx : posn u (X + 1) = (u.symm (x + 1) : ℕ) := by
    unfold posn; rw [← lt'_succ hXn, hX, lt'_of]
  set P := (u.symm x : ℕ) with hP
  set Q := (u.symm (x + 1) : ℕ) with hQ
  have hPn : P ≤ n := Nat.lt_succ_iff.mp (u.symm x).isLt
  have hQn : Q ≤ n := Nat.lt_succ_iff.mp (u.symm (x + 1)).isLt
  have hlohi : (lo u x = 2 * P ∧ hi u x = 2 * (Q - 1) + 1 ∧ P < Q) ∨
      (lo u x = 2 * (Q - 1) + 1 ∧ hi u x = 2 * P ∧ Q < P) := by
    have hPQ : P ≠ Q := by
      rw [← ePx, ← eQx]; intro h; have := posn_inj (by omega) (by omega) h; omega
    unfold lo hi rkey lkey; rw [← hP, ← hQ]
    rcases Nat.lt_or_gt_of_ne hPQ with h | h
    · left; simp only [_root_.min_def, _root_.max_def]; split_ifs <;> omega
    · right; simp only [_root_.min_def, _root_.max_def]; split_ifs <;> omega
  -- positions of other letters
  have hpos_ne : ∀ t, t ≤ n → t ≠ X → posn u t ≠ P := fun t ht htX e =>
    htX (posn_inj ht (by omega) (e.trans ePx.symm))
  have hpos_neQ : ∀ t, t ≤ n → t ≠ X + 1 → posn u t ≠ Q := fun t ht htX e =>
    htX (posn_inj ht (by omega) (e.trans eQx.symm))
  have NA : ∀ t, 1 ≤ t → t + 1 ≤ n → _ := fun t h1 h2 =>
    noalt_keys (u := u) hx h1 h2 (hna _ (ptr_lt' h1 h2))
  by_cases hadj : C u x = x
  · exact Or.inl hadj
  right
  have hnadj : Q - 1 ≠ P := by
    intro e; apply hadj
    rw [C_eq, at'_eq_iff u (by unfold pm; split_ifs <;> omega)]; unfold pm
    rw [← hQ]; split_ifs <;> omega
  rcases hlohi with ⟨hlo, hhi, hPQ⟩ | ⟨hlo, hhi, hPQ⟩
  · -- `x` before `x+1`: impossible
    exfalso
    let M : ℕ → Prop := fun t => P < posn u t ∧ posn u t < Q
    have hall := closure (n := n) M (t0 := (u ⟨P + 1, by omega⟩ : ℕ))
      (by
        apply Nat.one_le_iff_ne_zero.mpr; intro e
        have : u ⟨P + 1, by omega⟩ = 0 := Fin.ext e
        rw [← h0] at this; have := congrArg Fin.val (u.injective this); simp at this)
      (Nat.lt_succ_iff.mp (u _).isLt)
      (by
        show P < posn u _ ∧ posn u _ < Q
        unfold posn; rw [lt'_of]; simp; omega)
      (by
        intro t ht2 htn hM
        obtain ⟨hM1, hM2⟩ := hM
        have htX : t - 1 ≠ X := by
          intro e; have e2 : t = X + 1 := by omega
          rw [e2, eQx] at hM2; omega
        have hb := (NA (t - 1) (by omega) (by omega))
        rw [show t - 1 + 1 = t by omega] at hb
        have := hpos_ne (t - 1) (by omega) htX
        have := posn_lt u (t - 1)
        constructor <;>
        · rw [hlo, hhi] at hb; simp only [_root_.min_def, _root_.max_def] at hb
          split_ifs at hb <;> omega)
      (by
        intro t ht1 htn hM
        obtain ⟨hM1, hM2⟩ := hM
        have htX : t ≠ X := by intro e; rw [e, ePx] at hM1; omega
        have hb := NA t ht1 htn
        have := hpos_neQ (t + 1) htn (by omega)
        have := posn_pos h0 (t := t + 1) (by omega) htn
        have := posn_lt u (t + 1)
        constructor <;>
        · rw [hlo, hhi] at hb; simp only [_root_.min_def, _root_.max_def] at hb
          split_ifs at hb <;> omega)
    have := (hall X hX1 (by omega)).1
    rw [ePx] at this; omega
  · -- `x+1` before `x`
    let M : ℕ → Prop := fun t => Q ≤ posn u t ∧ posn u t ≤ P
    have hall := closure (n := n) M (t0 := X) hX1 (by omega) (by
        show Q ≤ posn u X ∧ posn u X ≤ P
        rw [ePx]; omega)
      (by
        intro t ht2 htn hM
        obtain ⟨hM1, hM2⟩ := hM
        by_cases htX : t - 1 = X
        · show Q ≤ posn u (t - 1) ∧ posn u (t - 1) ≤ P
          rw [htX, ePx]; omega
        have hb := (NA (t - 1) (by omega) (by omega))
        rw [show t - 1 + 1 = t by omega] at hb
        have := hpos_ne (t - 1) (by omega) htX
        have := hpos_neQ t htn (by omega)
        have := posn_lt u (t - 1)
        show Q ≤ posn u (t - 1) ∧ posn u (t - 1) ≤ P
        rw [hlo, hhi] at hb; simp only [_root_.min_def, _root_.max_def] at hb
        split_ifs at hb <;> omega)
      (by
        intro t ht1 htn hM
        obtain ⟨hM1, hM2⟩ := hM
        by_cases htX : t = X
        · show Q ≤ posn u (t + 1) ∧ posn u (t + 1) ≤ P
          rw [htX, eQx]; omega
        have hb := NA t ht1 htn
        have := hpos_ne t (by omega) htX
        have := hpos_neQ (t + 1) htn (by omega)
        have := posn_pos h0 (t := t + 1) (by omega) htn
        have := posn_lt u (t + 1)
        show Q ≤ posn u (t + 1) ∧ posn u (t + 1) ≤ P
        rw [hlo, hhi] at hb; simp only [_root_.min_def, _root_.max_def] at hb
        split_ifs at hb <;> omega)
    -- the letters at positions 1 and n
    have hn1 : 1 ≤ n := by omega
    have first := hall (u ⟨1, by omega⟩ : ℕ)
      (by
        apply Nat.one_le_iff_ne_zero.mpr; intro e
        have : u ⟨1, by omega⟩ = 0 := Fin.ext e
        rw [← h0] at this; have := congrArg Fin.val (u.injective this); simp at this)
      (Nat.lt_succ_iff.mp (u _).isLt)
    have last := hall (u ⟨n, by omega⟩ : ℕ)
      (by
        apply Nat.one_le_iff_ne_zero.mpr; intro e
        have : u ⟨n, by omega⟩ = 0 := Fin.ext e
        rw [← h0] at this; have := congrArg Fin.val (u.injective this); simp at this; omega)
      (Nat.lt_succ_iff.mp (u _).isLt)
    simp only [M, posn, lt'_of, Equiv.symm_apply_apply] at first last
    constructor <;> omega

end fixedpoints

section main

variable {u : W n}

lemma symm_zero (h0 : u 0 = 0) : u.symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact h0.symm

lemma ptr_of {z : Fin (n + 1)} (h1 : z ≠ 0) (h2 : z ≠ Fin.last n) : Ptr z := by
  constructor
  · rcases Nat.eq_zero_or_pos (z : ℕ) with h | h
    · exact absurd (Fin.ext h) h1
    · exact h
  · have : (z : ℕ) ≠ n := fun e => h2 (Fin.ext e)
    have := z.isLt; omega

/-- A permutation with no cds move and with `0`, `n` in different cycles of `C` is the
identity (the cds fixed points other than the identity are the rotations, Lemma 2.3 and
Corollary 2.13, whose strategic pile is nonempty). -/
lemma fixed_class (hn : 1 ≤ n) (h0 : u 0 = 0) (hno : ∀ x y, Ptr x → Ptr y → ¬ Alt u x y)
    (hnsc : ¬ SameCyc0n u) : u = 1 := by
  have L : ∀ x, Ptr x → C u x = x ∨ ((u.symm (x + 1) : ℕ) = 1 ∧ (u.symm x : ℕ) = n) :=
    fun x hx => lonely_ptr h0 hx (fun y hy => ⟨hno x y hx hy, hno y x hy hx⟩)
  have SC1 : C u 0 ≠ Fin.last n := fun e => hnsc ⟨1, by simpa using e⟩
  have hinj := C_injective u
  have h0l : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  have hlast1 : Fin.last n + 1 = 0 := by simp
  -- every pointer is fixed
  have A : ∀ x, Ptr x → C u x = x := by
    intro x hx
    rcases L x hx with h | ⟨hQ, hP⟩
    · exact h
    exfalso
    have Cx : C u x = 0 := by
      rw [C_eq, hQ]; unfold pm at'; simp; exact h0
    have Cl : C u (Fin.last n) = x := by
      rw [C_eq, hlast1, symm_zero h0, at'_eq_iff u (by unfold pm; simp), hP]; unfold pm; simp
    set z := C u 0 with hz
    have hz0 : z ≠ 0 := by
      intro e; have : C u 0 = C u x := by rw [Cx, ← hz]; exact e
      exact ptr_ne_zero hx (hinj this).symm
    have hzp := ptr_of hz0 SC1
    rcases L z hzp with h | ⟨hQz, -⟩
    · exact hz0 (hinj (h.trans hz))
    · have : z = x := add_right_cancel (u.symm.injective (Fin.ext (hQz.trans hQ.symm)))
      exact h0l (hinj (hz.symm.trans (this.trans Cl.symm)))
  have B : C u 0 = 0 := by
    by_contra h
    exact h (hinj (A _ (ptr_of h SC1)))
  have Cl : C u (Fin.last n) = Fin.last n := by
    by_contra h
    by_cases h' : C u (Fin.last n) = 0
    · exact h0l (hinj (B.trans h'.symm))
    · exact h (hinj (A _ (ptr_of h' h)))
  have hall : ∀ a, C u a = a := by
    intro a
    by_cases ha0 : a = 0
    · rw [ha0, B]
    by_cases hal : a = Fin.last n
    · rw [hal, Cl]
    exact A a (ptr_of ha0 hal)
  have hp : ∀ t, t ≤ n → posn u t = t := by
    intro t; induction t with
    | zero => intro; unfold posn; simp [lt', symm_zero h0]
    | succ t ih =>
      intro ht
      have e := hall (lt' n t)
      rw [C_eq, at'_eq_iff u (by unfold pm; split_ifs <;> omega), lt'_succ ht] at e
      have e2 : pm n (posn u (t + 1)) = posn u t := e
      rw [ih (by omega)] at e2
      have := posn_lt u (t + 1)
      unfold pm at e2; split_ifs at e2 <;> omega
  ext v
  have := hp v (Nat.lt_succ_iff.mp v.isLt)
  unfold posn at this; rw [lt'_of] at this
  have e : u.symm v = v := Fin.ext this
  have : u v = v := by rw [← e]; simp; exact e.symm
  simpa using congrArg Fin.val this

lemma not_sameCyc_one (hn : 1 ≤ n) : ¬ SameCyc0n (1 : W n) := by
  have hC : C (1 : W n) = id := by
    funext a; unfold C; rw [show (1 : W n).symm = 1 from rfl]; simp
  rintro ⟨k, hk⟩
  rw [hC, iterate_id] at hk
  have := congrArg Fin.val hk; simp at this; omega

/-- **Theorem 2.18 (cds-Sortability).** For `n ≥ 1`, a permutation is cds-sortable iff its
strategic pile is empty, i.e. `0` and `n` lie in different cycles of `C_π`. -/
theorem sortable_iff (hn : 1 ≤ n) (u : W n) (h0 : u 0 = 0) :
    Sortable u ↔ ¬ SameCyc0n u := by
  constructor
  · have key : ∀ a : W n, Relation.ReflTransGen Step a 1 → a 0 = 0 → ¬ SameCyc0n a := by
      intro a h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => intro _; exact not_sameCyc_one hn
      | head hab _ ih =>
        intro ha0; rw [step_sameCyc ha0 hab]; exact ih (step_frame ha0 hab)
    exact fun hs => key u hs h0
  · suffices H : ∀ m, ∀ u : W n, u 0 = 0 → n + 1 - fixc u = m → ¬ SameCyc0n u → Sortable u from
      H _ u h0 rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro u h0 hm hns
      by_cases hex : ∃ x y, Ptr x ∧ Ptr y ∧ Alt u x y
      · obtain ⟨x, y, hx, hy, ha⟩ := hex
        obtain ⟨v, hv⟩ := exists_step h0 hx hy ha
        have h1 := step_fixc h0 hv
        have h2 := fixc_le v
        exact Relation.ReflTransGen.head hv
          (ih _ (by omega) v (step_frame h0 hv) rfl ((step_sameCyc h0 hv).not.mp hns))
      · have := fixed_class hn h0 (fun x y hx hy ha => hex ⟨x, y, hx, hy, ha⟩) hns
        subst this; exact Relation.ReflTransGen.refl

/-- Inevitability: from a sortable permutation every cds move keeps it sortable, so every
maximal sequence of cds moves ends at the identity. -/
theorem sortable_step (hn : 1 ≤ n) {u v : W n} (h0 : u 0 = 0) (hs : Sortable u) (h : Step u v) :
    Sortable v :=
  (sortable_iff hn v (step_frame h0 h)).2 (by
    rw [← step_sameCyc h0 h]; exact (sortable_iff hn u h0).1 hs)

theorem stuck_is_id (hn : 1 ≤ n) {u : W n} (h0 : u 0 = 0) (hs : Sortable u)
    (hstuck : ∀ v, ¬ Step u v) : u = 1 :=
  fixed_class hn h0 (fun x y hx hy ha => by
    obtain ⟨v, hv⟩ := exists_step h0 hx hy ha; exact hstuck v hv) ((sortable_iff hn u h0).1 hs)

end main

end Cds
