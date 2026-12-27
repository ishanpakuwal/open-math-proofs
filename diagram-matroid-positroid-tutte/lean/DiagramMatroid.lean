import Mathlib

open Finset

namespace DM

/-- Columns `[2n]`: `inl j` is column `j`, `inr j` is column `n + j`. -/
abbrev Col (n : ℕ) := Fin n ⊕ Fin n

variable {n : ℕ}

/-- A column set is independent in the transversal matroid of a zero pattern
(the matroid of a generic matrix with that pattern) iff it can be matched
injectively into rows through allowed (nonzero) positions. -/
def Indep (A : Fin n → Col n → Prop) (Y : Finset (Col n)) : Prop :=
  ∃ f : Col n → Fin n, Set.InjOn f Y ∧ ∀ c ∈ Y, A (f c) c

/-- `X` has rank at least `t`. -/
def RK (A : Fin n → Col n → Prop) (X : Finset (Col n)) (t : ℕ) : Prop :=
  ∃ Y ⊆ X, Y.card = t ∧ Indep A Y

open Classical in
noncomputable def Nb (A : Fin n → Col n → Prop) (S : Finset (Fin n)) (X : Finset (Col n)) :
    Finset (Col n) := X.filter (fun c => ∃ q ∈ S, A q c)

lemma RK_le {A : Fin n → Col n → Prop} {X : Finset (Col n)} {t : ℕ} (h : RK A X t) : t ≤ n := by
  obtain ⟨Y, -, hY, f, hf, -⟩ := h
  rw [← hY]
  have := Finset.card_le_card_of_injOn f (s := Y) (t := (univ : Finset (Fin n)))
    (fun _ _ => Finset.mem_coe.2 (mem_univ _)) hf
  simpa using this

/-- Deficiency version of Hall's theorem. -/
theorem RK_iff_hall (A : Fin n → Col n → Prop) (X : Finset (Col n)) {t : ℕ} (ht : t ≤ n) :
    RK A X t ↔ ∀ S : Finset (Fin n), S.card ≤ (Nb A S X).card + (n - t) := by
  classical
  constructor
  · rintro ⟨Y, hYX, hY, f, hf, hA⟩ S
    -- rows of S hit by f, and rows not hit
    have himg : (Y.image f).card = t := by rw [card_image_of_injOn hf, hY]
    have h1 : (S.filter (fun q => q ∈ Y.image f)).card ≤ (Nb A S X).card := by
      -- injection from Y ∩ f⁻¹ S into Nb
      have : (S.filter (fun q => q ∈ Y.image f)) ⊆ (Y.filter (fun c => f c ∈ S)).image f := by
        intro q hq
        simp only [mem_filter, mem_image] at hq
        obtain ⟨hqS, c, hc, rfl⟩ := hq
        exact mem_image.2 ⟨c, mem_filter.2 ⟨hc, hqS⟩, rfl⟩
      refine (card_le_card this).trans (card_image_le.trans (card_le_card ?_))
      intro c hc
      simp only [mem_filter] at hc
      simp only [Nb, mem_filter]
      exact ⟨hYX hc.1, f c, hc.2, hA c hc.1⟩
    have h2 : (S.filter (fun q => q ∉ Y.image f)).card ≤ n - t := by
      have : (S.filter (fun q => q ∉ Y.image f)) ⊆ univ \ Y.image f := by
        intro q hq; simp only [mem_filter] at hq; simp [hq.2]
      refine (card_le_card this).trans ?_
      rw [card_sdiff_of_subset (subset_univ _), himg]; simp
    have := card_filter_add_card_filter_not (s := S) (fun q => q ∈ Y.image f)
    omega
  · intro hH
    -- dummy columns
    let T : Fin n → Finset (Col n ⊕ Fin (n - t)) := fun q =>
      ((X.filter (fun c => A q c)).map Function.Embedding.inl) ∪
        (univ : Finset (Fin (n - t))).map Function.Embedding.inr
    have hall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion T).card := by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | ⟨q0, hq0⟩
      · simp
      have : s.biUnion T = ((Nb A s X).map Function.Embedding.inl) ∪
          (univ : Finset (Fin (n - t))).map Function.Embedding.inr := by
        ext x
        rcases x with c | d
        · simp [T, Nb, mem_biUnion]
          constructor
          · rintro ⟨q, hq, hc, hA⟩; exact ⟨hc, q, hq, hA⟩
          · rintro ⟨hc, q, hq, hA⟩; exact ⟨q, hq, hc, hA⟩
        · simp [T, mem_biUnion]; exact ⟨q0, hq0⟩
      rw [this, card_union_of_disjoint]
      · simpa using hH s
      · rw [Finset.disjoint_left]; intro x hx hx'
        simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx hx'
        obtain ⟨a, -, rfl⟩ := hx; obtain ⟨b, -, hb⟩ := hx'; cases hb
    obtain ⟨g, hg, hgT⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).1 hall
    let Rl : Finset (Fin n) := univ.filter (fun q => ∃ c, g q = Sum.inl c)
    let Rr : Finset (Fin n) := univ.filter (fun q => ¬ ∃ c, g q = Sum.inl c)
    have hRr : Rr.card ≤ n - t := by
      have := Finset.card_le_card_of_injOn g (s := Rr)
        (t := (univ : Finset (Fin (n - t))).map Function.Embedding.inr) ?_ hg.injOn
      · simpa using this
      · intro q hq
        simp only [Rr, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
        simp only [coe_map, Function.Embedding.inr_apply, coe_univ, Set.image_univ, Set.mem_range]
        rcases hgq : g q with c | d
        · exact absurd ⟨c, hgq⟩ hq
        · exact ⟨d, rfl⟩
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun q => ∃ c, g q = Sum.inl c)
    simp only [card_univ, Fintype.card_fin] at hsplit
    let Yb : Finset (Col n) := X.filter (fun c => ∃ q, g q = Sum.inl c)
    have hYb : t ≤ Yb.card := by
      have := Finset.card_le_card_of_injOn g (s := Rl) (t := Yb.map Function.Embedding.inl) ?_ hg.injOn
      · simp only [card_map] at this
        have : Rl.card + Rr.card = n := hsplit
        omega
      · intro q hq
        simp only [Rl, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
        obtain ⟨c, hc⟩ := hq
        have hm := hgT q
        rw [hc] at hm
        simp only [T, mem_union, mem_map, mem_filter, Function.Embedding.inl_apply,
          Function.Embedding.inr_apply] at hm
        simp only [coe_map, Function.Embedding.inl_apply, Set.mem_image, mem_coe]
        refine ⟨c, ?_, hc.symm⟩
        rcases hm with ⟨c', ⟨hc'X, -⟩, hcc⟩ | ⟨d, -, hd⟩
        · cases hcc; exact mem_filter.2 ⟨hc'X, q, hc⟩
        · cases hd
    obtain ⟨Y, hYsub, hYc⟩ := Finset.exists_subset_card_eq hYb
    refine ⟨Y, hYsub.trans (filter_subset _ _), hYc, ?_⟩
    let f : Col n → Fin n := fun c =>
      if h : ∃ q, g q = Sum.inl c then h.choose else Sum.elim id id c
    have hf : ∀ c ∈ Y, g (f c) = Sum.inl c := by
      intro c hc
      have h : ∃ q, g q = Sum.inl c := (mem_filter.1 (hYsub hc)).2
      rw [show f c = h.choose from dif_pos h]; exact h.choose_spec
    refine ⟨f, ?_, ?_⟩
    · intro c1 h1 c2 h2 he
      have := hf c1 h1; rw [he, hf c2 h2] at this; exact (Sum.inl_injective this).symm
    · intro c hc
      have hm := hgT (f c)
      rw [hf c hc] at hm
      simp only [T, mem_union, mem_map, mem_filter, Function.Embedding.inl_apply,
          Function.Embedding.inr_apply] at hm
      rcases hm with ⟨c', ⟨-, hA⟩, hcc⟩ | ⟨d, -, hd⟩
      · cases hcc; exact hA
      · cases hd

/-! ## Knutson's combinatorial shift of a collection -/

section Shift
variable (a b : Col n)

/-- `X_{a→b}` on one set. -/
def sh (S : Finset (Col n)) : Finset (Col n) := insert b (S.erase a)

open Classical in
/-- `X_{a→b}` on a collection `C` (Knutson; Pawlowski §5). -/
noncomputable def shiftColl (C : Finset (Finset (Col n))) : Finset (Finset (Col n)) :=
  C.image (fun S => if a ∈ S ∧ b ∉ S ∧ sh a b S ∉ C then sh a b S else S)

variable {a b}

lemma sh_sh {S : Finset (Col n)} (ha : a ∈ S) (hb : b ∉ S) :
    sh b a (sh a b S) = S := by
  unfold sh
  rw [erase_insert (fun h => hb (mem_of_mem_erase h)), insert_erase ha]

lemma mem_sh_a (hab : a ≠ b) (S : Finset (Col n)) : a ∉ sh a b S := by
  simp [sh, hab]

lemma mem_sh_b (S : Finset (Col n)) : b ∈ sh a b S := by simp [sh]

lemma card_sh {S : Finset (Col n)} (ha : a ∈ S) (hb : b ∉ S) : (sh a b S).card = S.card := by
  unfold sh
  rw [card_insert_of_notMem (fun h => hb (mem_of_mem_erase h)), card_erase_of_mem ha]
  have := card_pos.2 ⟨a, ha⟩; omega

open Classical in
lemma mem_shiftColl (hab : a ≠ b) (C : Finset (Finset (Col n))) (J : Finset (Col n)) :
    J ∈ shiftColl a b C ↔
      (J ∈ C ∧ ¬ (a ∈ J ∧ b ∉ J ∧ sh a b J ∉ C)) ∨
      (b ∈ J ∧ a ∉ J ∧ sh b a J ∈ C ∧ J ∉ C) := by
  unfold shiftColl
  rw [mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    by_cases h : a ∈ S ∧ b ∉ S ∧ sh a b S ∉ C
    · rw [if_pos h]
      right
      refine ⟨mem_sh_b S, mem_sh_a hab S, ?_, h.2.2⟩
      rw [sh_sh h.1 h.2.1]; exact hS
    · rw [if_neg h]; left; exact ⟨hS, h⟩
  · rintro (⟨hJ, h⟩ | ⟨hb, ha, hC, hJ⟩)
    · exact ⟨J, hJ, by rw [if_neg h]⟩
    · refine ⟨sh b a J, hC, ?_⟩
      have h1 : a ∈ sh b a J := mem_sh_b J
      have h2 : b ∉ sh b a J := mem_sh_a hab.symm J
      have h3 : sh a b (sh b a J) = J := sh_sh hb ha
      rw [if_pos ⟨h1, h2, by rw [h3]; exact hJ⟩, h3]

open Classical in
lemma card_shiftColl (hab : a ≠ b) (C : Finset (Finset (Col n))) :
    (shiftColl a b C).card = C.card := by
  unfold shiftColl
  apply card_image_of_injOn
  intro S hS T hT he
  simp only [mem_coe] at hS hT
  simp only at he
  by_cases h1 : a ∈ S ∧ b ∉ S ∧ sh a b S ∉ C <;> by_cases h2 : a ∈ T ∧ b ∉ T ∧ sh a b T ∉ C
  · rw [if_pos h1, if_pos h2] at he
    rw [← sh_sh h1.1 h1.2.1, he, sh_sh h2.1 h2.2.1]
  · rw [if_pos h1, if_neg h2] at he
    exact absurd (he ▸ hT) h1.2.2
  · rw [if_neg h1, if_pos h2] at he
    exact absurd (he.symm ▸ hS) h2.2.2
  · rw [if_neg h1, if_neg h2] at he; exact he

end Shift

/-! ## Patterns -/

variable (w : Equiv.Perm (Fin n))

/-- Pawlowski's `M_w`: row `q` is supported on the interval `[w(q), q+n]`. -/
def Mpat : Fin n → Col n → Prop
  | q, .inl j => w q ≤ j
  | q, .inr k => k ≤ q

/-- Rothe diagram `D(w) = {(i, w(j)) : i < j, w(i) > w(j)}`. -/
def Rothe : Set (Fin n × Fin n) := {x | ∃ j, x.1 < j ∧ w j < w x.1 ∧ x.2 = w j}

/-- The paper's `M̃_w = [I_n | A]`, `A` zero exactly on `D(w)`. -/
def DMpat : Fin n → Col n → Prop
  | q, .inl j => q = j
  | q, .inr j => (q, j) ∉ Rothe w

/-- `[A | I_n]`: the same matrix with its two blocks of column labels swapped. -/
def DMpat' : Fin n → Col n → Prop
  | q, .inl j => (q, j) ∉ Rothe w
  | q, .inr j => q = j

/-- Intermediate patterns: points in `K` carry (union, SE-quadrant). -/
def pat (K : Finset (Fin n)) : Fin n → Col n → Prop
  | q, .inl c => if w.symm c ∈ K then (w q ≤ c ∨ w.symm c ≤ q) else w q ≤ c
  | q, .inr k => if k ∈ K then (k ≤ q ∧ w q ≤ w k) else k ≤ q

lemma pat_empty : pat w ∅ = Mpat w := by
  funext q c; cases c <;> simp [pat, Mpat]

variable {w}

/-- transfer a matching along pointwise implication -/
lemma indep_mono {A A' : Fin n → Col n → Prop} {Y : Finset (Col n)}
    (h : ∀ c ∈ Y, ∀ q, A q c → A' q c) : Indep A Y → Indep A' Y := by
  rintro ⟨f, hf, hA⟩; exact ⟨f, hf, fun c hc => h c hc _ (hA c hc)⟩

lemma RK_mono {A A' : Fin n → Col n → Prop} {X : Finset (Col n)} {t : ℕ}
    (h : ∀ c ∈ X, ∀ q, A q c → A' q c) : RK A X t → RK A' X t := by
  rintro ⟨Y, hY, hc, hI⟩
  exact ⟨Y, hY, hc, indep_mono (fun c hc' => h c (hY hc')) hI⟩

open Classical in
/-- replace column `x` by `y`, keeping its row -/
lemma indep_replace {A A' : Fin n → Col n → Prop} {Y : Finset (Col n)} {x y : Col n}
    (f : Col n → Fin n) (hf : Set.InjOn f Y) (hA : ∀ c ∈ Y, A (f c) c)
    (hx : x ∈ Y) (hy : y ∉ Y) (hxy : A' (f x) y)
    (hrest : ∀ c ∈ Y, c ≠ x → A (f c) c → A' (f c) c) :
    Indep A' (insert y (Y.erase x)) := by
  refine ⟨Function.update f y (f x), ?_, ?_⟩
  · intro c1 h1 c2 h2 he
    simp only [coe_insert, coe_erase, Set.mem_insert_iff, Set.mem_diff, mem_coe,
      Set.mem_singleton_iff] at h1 h2
    have hne : ∀ c, c ∈ Y → c ≠ y := fun c hc h => hy (h ▸ hc)
    rcases h1 with rfl | ⟨h1, h1x⟩ <;> rcases h2 with rfl | ⟨h2, h2x⟩
    · rfl
    · rw [Function.update_self, Function.update_of_ne (hne c2 h2)] at he
      exact absurd (hf hx h2 he).symm h2x
    · rw [Function.update_self, Function.update_of_ne (hne c1 h1)] at he
      exact absurd (hf h1 hx he) h1x
    · rw [Function.update_of_ne (hne c1 h1), Function.update_of_ne (hne c2 h2)] at he
      exact hf h1 h2 he
  · intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · rw [Function.update_self]; exact hxy
    · have hcY := mem_of_mem_erase hc
      have hcy : c ≠ y := fun h => hy (by subst h; exact hcY)
      rw [Function.update_of_ne hcy]
      exact hrest c hcY (ne_of_mem_erase hc) (hA c hcY)

open Classical in
/-- swap the rows of two columns -/
lemma indep_swap {A A' : Fin n → Col n → Prop} {Y : Finset (Col n)} {x y : Col n}
    (f : Col n → Fin n) (hf : Set.InjOn f Y) (hA : ∀ c ∈ Y, A (f c) c)
    (hx : x ∈ Y) (hy : y ∈ Y) (hxy : x ≠ y) (h1 : A' (f y) x) (h2 : A' (f x) y)
    (hrest : ∀ c ∈ Y, c ≠ x → c ≠ y → A (f c) c → A' (f c) c) : Indep A' Y := by
  refine ⟨fun c => f (Equiv.swap x y c), ?_, ?_⟩
  · have hsw : ∀ c ∈ Y, Equiv.swap x y c ∈ Y := by
      intro c hc
      rcases eq_or_ne c x with rfl | h1
      · rw [Equiv.swap_apply_left]; exact hy
      rcases eq_or_ne c y with rfl | h2
      · rw [Equiv.swap_apply_right]; exact hx
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hc
    intro c1 hc1 c2 hc2 he
    exact (Equiv.swap x y).injective (hf (hsw c1 hc1) (hsw c2 hc2) he)
  · intro c hc
    rcases eq_or_ne c x with rfl | a1
    · simp only [Equiv.swap_apply_left]; exact h1
    rcases eq_or_ne c y with rfl | b1
    · simp only [Equiv.swap_apply_right]; exact h2
    simp only [Equiv.swap_apply_of_ne_of_ne a1 b1]; exact hrest c hc a1 b1 (hA c hc)


/-! ## One shift (Lemma 1) -/

open Classical in
noncomputable def Coll (A : Fin n → Col n → Prop) (s t : ℕ) : Finset (Finset (Col n)) :=
  univ.filter (fun X => X.card = s ∧ RK A X t)

section OneShift
variable {K : Finset (Fin n)} {i : Fin n}

lemma adj_other (hi : i ∉ K) {c : Col n} (ha : c ≠ .inr i) (hb : c ≠ .inl (w i)) (q : Fin n) :
    pat w K q c ↔ pat w (insert i K) q c := by
  cases c with
  | inl c =>
    have : w.symm c ≠ i := fun h => hb (by rw [← h]; simp)
    simp [pat, this]
  | inr k =>
    have : k ≠ i := fun h => ha (by rw [h])
    simp [pat, this]

lemma adj_a (hi : i ∉ K) (q : Fin n) : pat w K q (.inr i) ↔ i ≤ q := by simp [pat, hi]
lemma adj_a' (q : Fin n) : pat w (insert i K) q (.inr i) ↔ i ≤ q ∧ w q ≤ w i := by simp [pat]
lemma adj_b (hi : i ∉ K) (q : Fin n) : pat w K q (.inl (w i)) ↔ w q ≤ w i := by simp [pat, hi]
lemma adj_b' (q : Fin n) : pat w (insert i K) q (.inl (w i)) ↔ w q ≤ w i ∨ i ≤ q := by
  simp [pat]

lemma ab_ne : (Sum.inr i : Col n) ≠ Sum.inl (w i) := by simp

/-- the direction `C(E') ⊆ X C(E)` -/
lemma dir_sup (hi : i ∉ K) {s t : ℕ} {J : Finset (Col n)}
    (hJ : J ∈ Coll (pat w (insert i K)) s t) :
    J ∈ shiftColl (.inr i) (.inl (w i)) (Coll (pat w K) s t) := by
  classical
  set a : Col n := .inr i
  set b : Col n := .inl (w i)
  rw [mem_shiftColl ab_ne]
  simp only [Coll, mem_filter, mem_univ, true_and] at hJ ⊢
  obtain ⟨hs, Y, hYJ, hYt, f, hf, hA⟩ := hJ
  -- generic transfer for columns other than a, b
  have tr : ∀ c, c ≠ a → c ≠ b → ∀ q, pat w (insert i K) q c → pat w K q c :=
    fun c h1 h2 q => (adj_other hi h1 h2 q).2
  -- a's row in E' is in SE_i
  have ha_tr : ∀ q, pat w (insert i K) q a → pat w K q a ∧ pat w K q b := by
    intro q h; rw [adj_a'] at h; exact ⟨(adj_a hi q).2 h.1, (adj_b hi q).2 h.2⟩
  by_cases haJ : a ∈ J <;> by_cases hbJ : b ∈ J
  · -- both in J: show J ∈ C(E)
    left
    refine ⟨⟨hs, ?_⟩, fun h => h.2.1 hbJ⟩
    by_cases hgood : b ∉ Y ∨ w (f b) ≤ w i
    · refine ⟨Y, hYJ, hYt, f, hf, fun c hc => ?_⟩
      by_cases h1 : c = a
      · subst h1; exact (ha_tr _ (hA _ hc)).1
      by_cases h2 : c = b
      · subst h2; rcases hgood with h | h
        · exact absurd hc h
        · exact (adj_b hi _).2 h
      exact tr c h1 h2 _ (hA c hc)
    · push Not at hgood
      obtain ⟨hbY, hbad⟩ := hgood
      have hib : i ≤ f b := by
        have := hA b hbY; rw [adj_b'] at this; exact this.resolve_left (not_le.2 hbad)
      by_cases haY : a ∈ Y
      · refine ⟨Y, hYJ, hYt, ?_⟩
        refine indep_swap f hf hA hbY haY ab_ne.symm ?_ ?_ ?_
        · exact (ha_tr _ (hA a haY)).2
        · exact (adj_a hi _).2 hib
        · intro c hc h1 h2 hc'; exact tr c h2 h1 _ hc'
      · refine ⟨insert a (Y.erase b), ?_, ?_, ?_⟩
        · intro c hc; rcases mem_insert.1 hc with rfl | hc
          · exact haJ
          · exact hYJ (mem_of_mem_erase hc)
        · rw [card_insert_of_notMem (fun h => haY (mem_of_mem_erase h)), card_erase_of_mem hbY]
          have := card_pos.2 ⟨b, hbY⟩; omega
        · refine indep_replace f hf hA hbY haY ((adj_a hi _).2 hib) ?_
          intro c hc h1 hc'
          have h2 : c ≠ a := fun h => haY (by subst h; exact hc)
          exact tr c h2 h1 _ hc'
  · -- a ∈ J, b ∉ J
    left
    have hbY : b ∉ Y := fun h => hbJ (hYJ h)
    have hE : ∀ c ∈ Y, pat w K (f c) c := by
      intro c hc
      by_cases h1 : c = a
      · subst h1; exact (ha_tr _ (hA _ hc)).1
      exact tr c h1 (fun h => hbY (by subst h; exact hc)) _ (hA c hc)
    refine ⟨⟨hs, Y, hYJ, hYt, f, hf, hE⟩, fun h => h.2.2 ⟨?_, ?_⟩⟩
    · rw [card_sh haJ hbJ, hs]
    · by_cases haY : a ∈ Y
      · refine ⟨insert b (Y.erase a), ?_, ?_, ?_⟩
        · intro c hc; rcases mem_insert.1 hc with rfl | hc
          · exact mem_sh_b J
          · exact mem_insert_of_mem (erase_subset_erase a hYJ hc)
        · rw [card_insert_of_notMem (fun h => hbY (mem_of_mem_erase h)), card_erase_of_mem haY]
          have := card_pos.2 ⟨a, haY⟩; omega
        · exact indep_replace f hf hE haY hbY (ha_tr _ (hA a haY)).2 (fun c _ _ h => h)
      · refine ⟨Y, ?_, hYt, f, hf, hE⟩
        intro c hc
        exact mem_insert_of_mem (mem_erase.2 ⟨fun h => haY (by subst h; exact hc), hYJ hc⟩)
  · -- a ∉ J, b ∈ J
    have haY : a ∉ Y := fun h => haJ (hYJ h)
    by_cases hgood : b ∉ Y ∨ w (f b) ≤ w i
    · left
      refine ⟨⟨hs, Y, hYJ, hYt, f, hf, fun c hc => ?_⟩, fun h => haJ h.1⟩
      have h1 : c ≠ a := fun h => haY (by subst h; exact hc)
      by_cases h2 : c = b
      · subst h2; rcases hgood with h | h
        · exact absurd hc h
        · exact (adj_b hi _).2 h
      exact tr c h1 h2 _ (hA c hc)
    · push Not at hgood
      obtain ⟨hbY, hbad⟩ := hgood
      have hib : i ≤ f b := by
        have := hA b hbY; rw [adj_b'] at this; exact this.resolve_left (not_le.2 hbad)
      by_cases hJE : J.card = s ∧ RK (pat w K) J t
      · left; exact ⟨hJE, fun h => haJ h.1⟩
      · right
        refine ⟨hbJ, haJ, ⟨?_, insert a (Y.erase b), ?_, ?_, ?_⟩, hJE⟩
        · rw [card_sh hbJ haJ, hs]
        · intro c hc; rcases mem_insert.1 hc with rfl | hc
          · exact mem_sh_b J
          · exact mem_insert_of_mem (erase_subset_erase b hYJ hc)
        · rw [card_insert_of_notMem (fun h => haY (mem_of_mem_erase h)), card_erase_of_mem hbY]
          have := card_pos.2 ⟨b, hbY⟩; omega
        · refine indep_replace f hf hA hbY haY ((adj_a hi _).2 hib) ?_
          intro c hc h1 hc'
          exact tr c (fun h => haY (by subst h; exact hc)) h1 _ hc'
  · -- neither
    left
    refine ⟨⟨hs, Y, hYJ, hYt, f, hf, fun c hc => ?_⟩, fun h => haJ h.1⟩
    exact tr c (fun h => haJ (by subst h; exact hYJ hc)) (fun h => hbJ (by subst h; exact hYJ hc)) _ (hA c hc)

lemma red_box {K : Finset (Fin n)} {i q : Fin n} (h1 : q < i) (h2 : w i < w q) (c : Col n)
    (h : pat w K q c) : pat w K i c := by
  cases c with
  | inl c =>
    simp only [pat] at h ⊢
    split_ifs at h ⊢ with hk
    · rcases h with h | h
      · left; exact le_of_lt (lt_of_lt_of_le h2 h)
      · right; exact le_of_lt (lt_of_le_of_lt h h1)
    · exact le_of_lt (lt_of_lt_of_le h2 h)
  | inr k =>
    simp only [pat] at h ⊢
    split_ifs at h ⊢ with hk
    · exact ⟨le_of_lt (lt_of_le_of_lt h.1 h1), le_of_lt (lt_of_lt_of_le h2 h.2)⟩
    · exact le_of_lt (lt_of_le_of_lt h h1)

/-- the direction `X C(E) ⊆ C(E')` (the Box argument) -/
lemma dir_sub (hi : i ∉ K) {s t : ℕ} {J : Finset (Col n)}
    (hJ : J ∈ shiftColl (.inr i) (.inl (w i)) (Coll (pat w K) s t)) :
    J ∈ Coll (pat w (insert i K)) s t := by
  classical
  set a : Col n := .inr i
  set b : Col n := .inl (w i)
  rw [mem_shiftColl ab_ne] at hJ
  simp only [Coll, mem_filter, mem_univ, true_and] at hJ ⊢
  have tr : ∀ c, c ≠ a → c ≠ b → ∀ q, pat w K q c → pat w (insert i K) q c :=
    fun c h1 h2 q => (adj_other hi h1 h2 q).1
  rcases hJ with ⟨⟨hs, hRK⟩, hnot⟩ | ⟨hbJ, haJ, ⟨hs, Y, hYJ, hYt, f, hf, hA⟩, -⟩
  swap
  · -- J = sh a b S
    refine ⟨by rw [← card_sh hbJ haJ, hs], ?_⟩
    have hbY : b ∉ Y := fun h => mem_sh_a ab_ne.symm J (hYJ h)
    by_cases haY : a ∈ Y
    · refine ⟨insert b (Y.erase a), ?_, ?_, ?_⟩
      · intro c hc; rcases mem_insert.1 hc with rfl | hc
        · exact hbJ
        · have hc1 := hYJ (mem_of_mem_erase hc)
          have hc2 := ne_of_mem_erase hc
          simp only [sh, mem_insert, mem_erase] at hc1
          rcases hc1 with h | h
          · exact absurd h hc2
          · exact h.2
      · rw [card_insert_of_notMem (fun h => hbY (mem_of_mem_erase h)), card_erase_of_mem haY]
        have := card_pos.2 ⟨a, haY⟩; omega
      · refine indep_replace f hf hA haY hbY ?_ ?_
        · have := (adj_a hi _).1 (hA a haY); exact (adj_b' _).2 (Or.inr this)
        · intro c hc h1 hc'
          exact tr c h1 (fun h => hbY (by subst h; exact hc)) _ hc'
    · refine ⟨Y, ?_, hYt, f, hf, fun c hc => ?_⟩
      · intro c hc
        have hc1 := hYJ hc
        simp only [sh, mem_insert, mem_erase] at hc1
        rcases hc1 with h | h
        · exact absurd (by subst h; exact hc) haY
        · exact h.2
      · exact tr c (fun h => haY (by subst h; exact hc)) (fun h => hbY (by subst h; exact hc)) _
          (hA c hc)
  refine ⟨hs, ?_⟩
  by_cases haJ : a ∉ J
  · refine RK_mono (fun c hc q h => ?_) hRK
    have h1 : c ≠ a := fun h => haJ (by subst h; exact hc)
    by_cases h2 : c = b
    · subst h2; exact (adj_b' _).2 (Or.inl ((adj_b hi _).1 h))
    · exact tr c h1 h2 q h
  push Not at haJ
  have hb' : b ∈ J ∨ RK (pat w K) (sh a b J) t := by
    by_contra hc; push Not at hc
    exact hnot ⟨haJ, hc.1, fun h => hc.2 h.2⟩
  have htn : t ≤ n := RK_le hRK
  rw [RK_iff_hall _ _ htn]
  intro S
  by_contra hlt
  push Not at hlt
  have hK := (RK_iff_hall _ _ htn).1 hRK S
  set N' := Nb (pat w (insert i K)) S J
  have hsub : Nb (pat w K) S J ⊆ insert a N' := by
    intro c hc
    simp only [Nb, mem_filter] at hc
    obtain ⟨hcJ, q, hq, hqc⟩ := hc
    by_cases h1 : c = a
    · rw [h1]; exact mem_insert_self _ _
    apply mem_insert_of_mem
    simp only [N', Nb, mem_filter]
    refine ⟨hcJ, q, hq, ?_⟩
    by_cases h2 : c = b
    · subst h2; exact (adj_b' _).2 (Or.inl ((adj_b hi _).1 hqc))
    · exact tr c h1 h2 q hqc
  have haN : a ∈ Nb (pat w K) S J := by
    by_contra hc
    have : Nb (pat w K) S J ⊆ N' := by
      intro c hc'
      have := hsub hc'
      rcases mem_insert.1 this with h | h
      · exact absurd (h ▸ hc') hc
      · exact h
    have := card_le_card this; omega
  have haN' : a ∉ N' := by
    intro hc
    have := card_le_card hsub
    rw [insert_eq_of_mem hc] at this; omega
  obtain ⟨p, hpS, hp⟩ : ∃ p ∈ S, i ≤ p := by
    simp only [Nb, mem_filter] at haN
    obtain ⟨-, q, hq, hqa⟩ := haN
    exact ⟨q, hq, (adj_a hi _).1 hqa⟩
  have hSE : ∀ q ∈ S, ¬ (i ≤ q ∧ w q ≤ w i) := by
    intro q hq hc
    exact haN' (mem_filter.2 ⟨haJ, q, hq, (adj_a' _).2 hc⟩)
  have hz : ∃ z ∈ S, w z ≤ w i := by
    by_contra hz
    push Not at hz
    rcases hb' with hbJ | hR
    · have hbN' : b ∈ N' := mem_filter.2 ⟨hbJ, p, hpS, (adj_b' _).2 (Or.inr hp)⟩
      have hbN : b ∉ Nb (pat w K) S J := by
        intro hc
        simp only [Nb, mem_filter] at hc
        obtain ⟨-, q, hq, hqb⟩ := hc
        exact absurd ((adj_b hi _).1 hqb) (not_le.2 (hz q hq))
      have : Nb (pat w K) S J ⊆ (insert a N').erase b :=
        fun c hc => mem_erase.2 ⟨fun h => hbN (h ▸ hc), hsub hc⟩
      have h1 := card_le_card this
      rw [card_erase_of_mem (mem_insert_of_mem hbN'), card_insert_of_notMem haN'] at h1
      omega
    · have hK2 := (RK_iff_hall _ _ htn).1 hR S
      have : Nb (pat w K) S (sh a b J) ⊆ N' := by
        intro c hc
        simp only [Nb, mem_filter] at hc
        obtain ⟨hcJ, q, hq, hqc⟩ := hc
        simp only [sh, mem_insert, mem_erase] at hcJ
        rcases hcJ with rfl | ⟨hca, hcJ⟩
        · exact absurd ((adj_b hi _).1 hqc) (not_le.2 (hz q hq))
        · by_cases h2 : c = b
          · subst h2; exact absurd ((adj_b hi _).1 hqc) (not_le.2 (hz q hq))
          · exact mem_filter.2 ⟨hcJ, q, hq, tr c hca h2 q hqc⟩
      have := card_le_card this; omega
  have htight : (Nb (pat w K) S J).card ≤ N'.card + 1 :=
    (card_le_card hsub).trans (card_insert_le _ _)
  -- extremal witnesses
  obtain ⟨zs, hzs, hzmax⟩ := exists_max_image (S.filter (fun q => w q ≤ w i)) id
    (by obtain ⟨z, hz1, hz2⟩ := hz; exact ⟨z, mem_filter.2 ⟨hz1, hz2⟩⟩)
  obtain ⟨ps, hps, hpmin⟩ := exists_min_image (S.filter (fun q => i ≤ q)) (fun q => w q)
    ⟨p, mem_filter.2 ⟨hpS, hp⟩⟩
  simp only [mem_filter, id] at hzs hps hzmax hpmin
  have hzi : zs < i := by
    by_contra h; push Not at h; exact hSE zs hzs.1 ⟨h, hzs.2⟩
  have hwz : w zs < w i := lt_of_le_of_ne hzs.2 (fun h => (ne_of_lt hzi) (w.injective h))
  have hwp : w i < w ps := by
    by_contra h; push Not at h; exact hSE ps hps.1 ⟨hps.2, h⟩
  have hip : i < ps := lt_of_le_of_ne hps.2 (fun h => (ne_of_lt hwp) (by rw [h]))
  set Box : Finset (Fin n) := univ.filter (fun k => zs < k ∧ k < i ∧ w i < w k ∧ w k < w ps)
  have hiS : i ∉ S := fun h => hSE i h ⟨le_refl _, le_refl _⟩
  have hiB : i ∉ Box := by simp [Box]
  -- every column met by i is met by S, or is SE_m for m in Box \ S
  have from_i : ∀ c, pat w K i c → (∃ y ∈ S, pat w K y c) ∨ (∃ m ∈ Box \ S, c = .inr m) := by
    intro c hc
    cases c with
    | inl c =>
      left
      simp only [pat] at hc ⊢
      split_ifs at hc ⊢ with hk
      · rcases hc with h | h
        · exact ⟨zs, hzs.1, Or.inl (le_of_lt (lt_of_lt_of_le hwz h))⟩
        · exact ⟨ps, hps.1, Or.inr (le_of_lt (lt_of_le_of_lt h hip))⟩
      · exact ⟨zs, hzs.1, le_of_lt (lt_of_lt_of_le hwz hc)⟩
    | inr k =>
      simp only [pat] at hc
      split_ifs at hc with hk
      · have hki : k ≠ i := fun h => hi (h ▸ hk)
        by_cases h1 : k ≤ zs
        · left; refine ⟨zs, hzs.1, ?_⟩; simp only [pat, if_pos hk]
          exact ⟨h1, le_of_lt (lt_of_lt_of_le hwz hc.2)⟩
        by_cases h2 : w ps ≤ w k
        · left; refine ⟨ps, hps.1, ?_⟩; simp only [pat, if_pos hk]
          exact ⟨le_of_lt (lt_of_le_of_lt hc.1 hip), h2⟩
        push Not at h1 h2
        by_cases hkS : k ∈ S
        · left; refine ⟨k, hkS, ?_⟩; simp only [pat, if_pos hk]; exact ⟨le_refl _, le_refl _⟩
        · right
          refine ⟨k, mem_sdiff.2 ⟨?_, hkS⟩, rfl⟩
          simp only [Box, mem_filter, mem_univ, true_and]
          exact ⟨h1, lt_of_le_of_ne hc.1 hki,
            lt_of_le_of_ne hc.2 (fun h => hki (w.injective h).symm), h2⟩
      · left; refine ⟨ps, hps.1, ?_⟩; simp only [pat, if_neg hk]
        exact le_of_lt (lt_of_le_of_lt hc hip)
  set S' := insert i (S ∪ Box)
  have hclaim : Nb (pat w K) S' J ⊆ Nb (pat w K) S J ∪ (Box \ S).image Sum.inr := by
    intro c hc
    simp only [Nb, mem_filter] at hc
    obtain ⟨hcJ, q, hq, hqc⟩ := hc
    simp only [S', mem_insert, mem_union] at hq
    have hic : pat w K q c → q ∈ S ∨ pat w K i c := by
      intro h
      rcases hq with rfl | hq | hq
      · right; exact h
      · left; exact hq
      · right
        simp only [Box, mem_filter, mem_univ, true_and] at hq
        exact red_box hq.2.1 hq.2.2.1 c h
    rcases hic hqc with hqS | hi'
    · exact mem_union_left _ (mem_filter.2 ⟨hcJ, q, hqS, hqc⟩)
    · rcases from_i c hi' with ⟨y, hy, hyc⟩ | ⟨m, hm, rfl⟩
      · exact mem_union_left _ (mem_filter.2 ⟨hcJ, y, hy, hyc⟩)
      · exact mem_union_right _ (mem_image_of_mem _ hm)
  have hcS' : S'.card = S.card + (Box \ S).card + 1 := by
    rw [card_insert_of_notMem (by simp [hiS, hiB]), ← union_sdiff_self_eq_union,
      card_union_of_disjoint disjoint_sdiff]
  have hK' := (RK_iff_hall _ _ htn).1 hRK S'
  have h3 := (card_le_card hclaim).trans (card_union_le _ _)
  have h4 : ((Box \ S).image (Sum.inr : Fin n → Col n)).card ≤ (Box \ S).card := card_image_le
  omega

theorem one_shift (hi : i ∉ K) (s t : ℕ) :
    shiftColl (.inr i) (.inl (w i)) (Coll (pat w K) s t) = Coll (pat w (insert i K)) s t := by
  ext J; exact ⟨dir_sub hi, dir_sup hi⟩

end OneShift

/-! ## Lemma 2: the fully shifted pattern is `[A | I_n]` -/

lemma pat_univ_inl (q : Fin n) (c : Fin n) : pat w univ q (.inl c) ↔ DMpat' w q (.inl c) := by
  simp only [pat, mem_univ, if_true, DMpat', Rothe, Set.mem_setOf_eq, not_exists, not_and]
  constructor
  · rintro (h | h) j hqj hwj rfl
    · exact absurd h (not_le.2 hwj)
    · simp at h; exact absurd h (not_le.2 hqj)
  · intro h
    by_contra hc; push Not at hc
    exact h (w.symm c) hc.2 (by simpa using hc.1) (by simp)

lemma A_sub {k q : Fin n} (h1 : k < q) (h2 : w q < w k) (c : Col n) :
    pat w univ k c → pat w univ q c := by
  cases c with
  | inl c =>
    simp only [pat, mem_univ, if_true]
    rintro (h | h)
    · exact Or.inl (le_of_lt (lt_of_lt_of_le h2 h))
    · exact Or.inr (le_of_lt (lt_of_le_of_lt h h1))
  | inr m =>
    simp only [pat, mem_univ, if_true]
    rintro ⟨h, h'⟩
    exact ⟨le_of_lt (lt_of_le_of_lt h h1), le_of_lt (lt_of_lt_of_le h2 h')⟩

open Classical in
lemma indep_univ_to_DM (Y : Finset (Col n)) :
    ∀ m : ℕ, ∀ f : Col n → Fin n, Set.InjOn f Y → (∀ c ∈ Y, pat w univ (f c) c) →
      (univ.filter (fun k => Sum.inr k ∈ Y ∧ f (.inr k) ≠ k)).card = m → Indep (DMpat' w) Y := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro f hf hA hm
  by_cases hbad : (univ.filter (fun k => Sum.inr k ∈ Y ∧ f (.inr k) ≠ k)).Nonempty
  swap
  · refine ⟨f, hf, fun c hc => ?_⟩
    cases c with
    | inl c => exact (pat_univ_inl _ c).1 (hA _ hc)
    | inr k =>
      by_contra hne
      exact hbad ⟨k, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hc, hne⟩⟩
  obtain ⟨k, hk⟩ := hbad
  simp only [mem_filter, mem_univ, true_and] at hk
  obtain ⟨hkY, hfk⟩ := hk
  set q := f (.inr k)
  have hq := hA _ hkY
  simp only [pat, mem_univ, if_true] at hq
  have hkq : k < q := lt_of_le_of_ne hq.1 (fun h => hfk h.symm)
  have hwq : w q < w k := lt_of_le_of_ne hq.2 (fun h => hfk (w.injective h))
  set B := univ.filter (fun k => Sum.inr k ∈ Y ∧ f (.inr k) ≠ k)
  by_cases hy : ∃ y ∈ Y, f y = k
  · obtain ⟨y, hyY, hfy⟩ := hy
    have hyk : y ≠ .inr k := fun h => hfk (by simp only [q]; rw [← h]; exact hfy)
    let f' : Col n → Fin n := fun c => f (Equiv.swap (Sum.inr k) y c)
    have hsw : ∀ c ∈ Y, Equiv.swap (Sum.inr k) y c ∈ Y := by
      intro c hc
      rcases eq_or_ne c (.inr k) with rfl | h1
      · rw [Equiv.swap_apply_left]; exact hyY
      rcases eq_or_ne c y with rfl | h2
      · rw [Equiv.swap_apply_right]; exact hkY
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hc
    have hf' : Set.InjOn f' Y := by
      intro c1 h1 c2 h2 he
      exact (Equiv.swap _ _).injective (hf (hsw c1 h1) (hsw c2 h2) he)
    refine ih (univ.filter (fun k' => Sum.inr k' ∈ Y ∧ f' (.inr k') ≠ k')).card ?_ f' hf' ?_ rfl
    · rw [← hm]
      apply card_lt_card
      refine ⟨fun k' hk' => ?_, fun h => ?_⟩
      · simp only [B, mem_filter, mem_univ, true_and, f'] at hk' ⊢
        refine ⟨hk'.1, ?_⟩
        by_cases e1 : (Sum.inr k' : Col n) = .inr k
        · rw [e1, Equiv.swap_apply_left, hfy] at hk'; simp at e1; exact absurd e1.symm hk'.2
        by_cases e2 : (Sum.inr k' : Col n) = y
        · rw [e2, hfy]; intro h; exact e1 (by rw [h])
        rw [Equiv.swap_apply_of_ne_of_ne e1 e2] at hk'; exact hk'.2
      · have := h (show k ∈ B from mem_filter.2 ⟨mem_univ _, hkY, hfk⟩)
        simp only [mem_filter, mem_univ, true_and, f', Equiv.swap_apply_left, hfy] at this
        exact this.2 rfl
    · intro c hc
      simp only [f']
      rcases eq_or_ne c (.inr k) with rfl | a1
      · rw [Equiv.swap_apply_left, hfy]; simp only [pat, mem_univ, if_true]
        exact ⟨le_refl _, le_refl _⟩
      rcases eq_or_ne c y with rfl | b1
      · rw [Equiv.swap_apply_right]
        exact A_sub hkq hwq _ (hfy ▸ hA _ hyY)
      rw [Equiv.swap_apply_of_ne_of_ne a1 b1]; exact hA c hc
  · push Not at hy
    let f' : Col n → Fin n := Function.update f (.inr k) k
    have hf' : Set.InjOn f' Y := by
      intro c1 h1 c2 h2 he
      simp only [mem_coe] at h1 h2
      simp only [f'] at he
      by_cases a1 : c1 = .inr k <;> by_cases a2 : c2 = .inr k
      · rw [a1, a2]
      · rw [a1, Function.update_self, Function.update_of_ne a2] at he
        exact absurd he.symm (hy c2 h2)
      · rw [a2, Function.update_self, Function.update_of_ne a1] at he
        exact absurd he (hy c1 h1)
      · rw [Function.update_of_ne a1, Function.update_of_ne a2] at he; exact hf h1 h2 he
    refine ih (univ.filter (fun k' => Sum.inr k' ∈ Y ∧ f' (.inr k') ≠ k')).card ?_ f' hf' ?_ rfl
    · rw [← hm]
      apply card_lt_card
      refine ⟨fun k' hk' => ?_, fun h => ?_⟩
      · simp only [B, mem_filter, mem_univ, true_and, f'] at hk' ⊢
        refine ⟨hk'.1, ?_⟩
        by_cases e1 : (Sum.inr k' : Col n) = .inr k
        · rw [e1, Function.update_self] at hk'; simp at e1; exact absurd e1.symm (by
            intro h; exact hk'.2 (by rw [h]))
        rw [Function.update_of_ne e1] at hk'; exact hk'.2
      · have := h (show k ∈ B from mem_filter.2 ⟨mem_univ _, hkY, hfk⟩)
        simp [f'] at this
    · intro c hc
      simp only [f']
      by_cases a1 : c = .inr k
      · subst a1; rw [Function.update_self]; simp only [pat, mem_univ, if_true]
        exact ⟨le_refl _, le_refl _⟩
      rw [Function.update_of_ne a1]; exact hA c hc

lemma indep_univ_iff (Y : Finset (Col n)) : Indep (pat w univ) Y ↔ Indep (DMpat' w) Y := by
  constructor
  · rintro ⟨f, hf, hA⟩; exact indep_univ_to_DM Y _ f hf hA rfl
  · refine indep_mono (fun c _ q h => ?_)
    cases c with
    | inl c => exact (pat_univ_inl q c).2 h
    | inr k =>
      simp only [DMpat'] at h; subst h; simp only [pat, mem_univ, if_true]
      exact ⟨le_refl _, le_refl _⟩

lemma Coll_univ (s t : ℕ) : Coll (pat w univ) s t = Coll (DMpat' w) s t := by
  ext X; simp only [Coll, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, Y, h2, h3, h4⟩; exact ⟨h1, Y, h2, h3, (indep_univ_iff Y).1 h4⟩
  · rintro ⟨h1, Y, h2, h3, h4⟩; exact ⟨h1, Y, h2, h3, (indep_univ_iff Y).2 h4⟩


/-! ## Assembly -/

/-- Points `0, …, j-1` (the first `j` shifts done). -/
def Kp (j : ℕ) : Finset (Fin n) := univ.filter (fun k => k.val < j)

/-- `X_w = X_{2n→w(n)} ∘ ⋯ ∘ X_{n+1→w(1)}`, applying `X_{n+1→w(1)}` first. -/
noncomputable def Xaux (w : Equiv.Perm (Fin n)) (C : Finset (Finset (Col n))) :
    ℕ → Finset (Finset (Col n))
  | 0 => C
  | j + 1 => if h : j < n then shiftColl (.inr ⟨j, h⟩) (.inl (w ⟨j, h⟩)) (Xaux w C j)
      else Xaux w C j

noncomputable def Xw (w : Equiv.Perm (Fin n)) (C : Finset (Finset (Col n))) :
    Finset (Finset (Col n)) := Xaux w C n

lemma Xaux_coll (s t : ℕ) : ∀ j, j ≤ n → Xaux w (Coll (Mpat w) s t) j = Coll (pat w (Kp j)) s t
  | 0, _ => by
    have : (Kp 0 : Finset (Fin n)) = ∅ := by ext k; simp [Kp]
    rw [this, pat_empty]; rfl
  | j + 1, hj => by
    have h : j < n := hj
    simp only [Xaux, dif_pos h]
    rw [Xaux_coll s t j h.le]
    have hK : (Kp (j + 1) : Finset (Fin n)) = insert ⟨j, h⟩ (Kp j) := by
      ext k; simp only [Kp, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hi : (⟨j, h⟩ : Fin n) ∉ Kp j := by simp [Kp]
    rw [hK, one_shift hi]

lemma Kp_n : (Kp n : Finset (Fin n)) = univ := by ext k; simp [Kp, k.isLt]

/-- **Pawlowski's Conjecture 5.8** (with the two blocks of labels of `[I_n | A]` swapped,
i.e. for `[A | I_n]`): `X_w P_w = DM_w`, where bases are the `n`-sets of rank `n`. -/
theorem conj58 : Xw w (Coll (Mpat w) n n) = Coll (DMpat' w) n n := by
  rw [Xw, Xaux_coll n n n le_rfl, Kp_n, Coll_univ]

lemma card_Xaux (C : Finset (Finset (Col n))) : ∀ j, (Xaux w C j).card = C.card
  | 0 => rfl
  | j + 1 => by
    simp only [Xaux]
    split_ifs with h
    · rw [card_shiftColl (by simp), card_Xaux C j]
    · exact card_Xaux C j

lemma card_coll_M_DM' (s t : ℕ) : (Coll (Mpat w) s t).card = (Coll (DMpat' w) s t).card := by
  rw [← conj58_gen s t, Xw, card_Xaux]
where
  conj58_gen (s t : ℕ) : Xw w (Coll (Mpat w) s t) = Coll (DMpat' w) s t := by
    rw [Xw, Xaux_coll s t n le_rfl, Kp_n, Coll_univ]

/-- relabel `j ↔ n + j` -/
lemma card_coll_DM'_DM (s t : ℕ) : (Coll (DMpat' w) s t).card = (Coll (DMpat w) s t).card := by
  classical
  let e : Col n ≃ Col n := Equiv.sumComm _ _
  have hadj : ∀ q c, DMpat w q (e c) ↔ DMpat' w q c := by
    intro q c; cases c <;> rfl
  have key : ∀ X : Finset (Col n), (X.map e.toEmbedding) ∈ Coll (DMpat w) s t ↔
      X ∈ Coll (DMpat' w) s t := by
    intro X
    simp only [Coll, mem_filter, mem_univ, true_and, card_map]
    apply and_congr_right; intro _
    constructor
    · rintro ⟨Y, hY, hc, f, hf, hA⟩
      refine ⟨Y.map e.symm.toEmbedding, ?_, by rw [card_map, hc], f ∘ e, ?_, ?_⟩
      · intro c hc'
        simp only [mem_map, Equiv.coe_toEmbedding] at hc'
        obtain ⟨d, hd, rfl⟩ := hc'
        have := hY hd
        simp only [mem_map, Equiv.coe_toEmbedding] at this
        obtain ⟨x, hx, rfl⟩ := this
        simpa using hx
      · intro c1 h1 c2 h2 he
        simp only [coe_map, Equiv.coe_toEmbedding, Set.mem_image, mem_coe] at h1 h2
        obtain ⟨d1, hd1, rfl⟩ := h1; obtain ⟨d2, hd2, rfl⟩ := h2
        simp only [Function.comp, Equiv.apply_symm_apply] at he
        rw [hf hd1 hd2 he]
      · intro c hc'
        simp only [mem_map, Equiv.coe_toEmbedding] at hc'
        obtain ⟨d, hd, rfl⟩ := hc'
        have := hA d hd
        rw [← hadj]; simpa using this
    · rintro ⟨Y, hY, hc, f, hf, hA⟩
      refine ⟨Y.map e.toEmbedding, map_subset_map.2 hY, by rw [card_map, hc], f ∘ e.symm, ?_, ?_⟩
      · intro c1 h1 c2 h2 he
        simp only [coe_map, Equiv.coe_toEmbedding, Set.mem_image, mem_coe] at h1 h2
        obtain ⟨d1, hd1, rfl⟩ := h1; obtain ⟨d2, hd2, rfl⟩ := h2
        simp only [Function.comp, Equiv.symm_apply_apply] at he
        rw [hf hd1 hd2 he]
      · intro c hc'
        simp only [mem_map, Equiv.coe_toEmbedding] at hc'
        obtain ⟨d, hd, rfl⟩ := hc'
        simp only [Function.comp, Equiv.symm_apply_apply]
        exact (hadj _ _).2 (hA d hd)
  have : Coll (DMpat w) s t = (Coll (DMpat' w) s t).map
      (⟨fun X => X.map e.toEmbedding, fun X Y h => Finset.map_inj.1 h⟩) := by
    ext Z
    simp only [mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hZ
      have hZZ : map e.toEmbedding (map e.symm.toEmbedding Z) = Z := by ext x; simp
      exact ⟨Z.map e.symm.toEmbedding, (key _).1 (by rw [hZZ]; exact hZ), hZZ⟩
    · rintro ⟨X, hX, rfl⟩; exact (key X).2 hX
  rw [this, card_map]

/-- equal numbers of `s`-sets of rank `≥ t`, for the paper's `P_w` and `DM_w = [I_n | A]` -/
theorem card_coll_eq (s t : ℕ) : (Coll (Mpat w) s t).card = (Coll (DMpat w) s t).card := by
  rw [card_coll_M_DM', card_coll_DM'_DM]


/-! ## Rank, corank–nullity counts and the Tutte polynomial -/

open Classical in
/-- rank in the transversal matroid (= matroid of a generic matrix with that zero pattern) -/
noncomputable def rank (A : Fin n → Col n → Prop) (X : Finset (Col n)) : ℕ :=
  Nat.findGreatest (RK A X) n

lemma RK_zero (A : Fin n → Col n → Prop) (X : Finset (Col n)) : RK A X 0 :=
  ⟨∅, empty_subset _, rfl, fun c => Sum.elim id id c, by simp, by simp⟩

lemma RK_anti {A : Fin n → Col n → Prop} {X : Finset (Col n)} {k t : ℕ} (h : RK A X k)
    (htk : t ≤ k) : RK A X t := by
  obtain ⟨Y, hY, hc, f, hf, hA⟩ := h
  obtain ⟨Y', hY', hc'⟩ := exists_subset_card_eq (s := Y) (n := t) (by omega)
  exact ⟨Y', hY'.trans hY, hc', f, hf.mono (by exact_mod_cast hY'), fun c hc => hA c (hY' hc)⟩

lemma rank_eq_iff (A : Fin n → Col n → Prop) (X : Finset (Col n)) (r : ℕ) :
    rank A X = r ↔ RK A X r ∧ ¬ RK A X (r + 1) := by
  classical
  unfold rank
  constructor
  · rintro rfl
    refine ⟨?_, fun h => ?_⟩
    · by_cases h0 : Nat.findGreatest (RK A X) n = 0
      · rw [h0]; exact RK_zero A X
      · exact ((Nat.findGreatest_eq_iff (P := RK A X)).1 rfl).2.1 h0
    · have hle := RK_le h
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle h
  · rintro ⟨h1, h2⟩
    rw [Nat.findGreatest_eq_iff]
    refine ⟨RK_le h1, fun _ => h1, fun k hk _ hRk => h2 (RK_anti hRk hk)⟩

open Classical in
/-- number of `s`-sets of rank exactly `r` (these numbers determine the Tutte polynomial) -/
noncomputable def CN (A : Fin n → Col n → Prop) (s r : ℕ) : ℕ :=
  (univ.filter (fun X : Finset (Col n) => X.card = s ∧ rank A X = r)).card

lemma CN_eq (A : Fin n → Col n → Prop) (s r : ℕ) :
    CN A s r = (Coll A s r).card - (Coll A s (r + 1)).card := by
  classical
  have hsub : Coll A s (r + 1) ⊆ Coll A s r := by
    intro X hX; simp only [Coll, mem_filter, mem_univ, true_and] at hX ⊢
    exact ⟨hX.1, RK_anti hX.2 (Nat.le_succ r)⟩
  have : univ.filter (fun X : Finset (Col n) => X.card = s ∧ rank A X = r) =
      Coll A s r \ Coll A s (r + 1) := by
    ext X
    simp only [Coll, mem_filter, mem_univ, true_and, mem_sdiff, rank_eq_iff]
    tauto
  rw [CN, this, card_sdiff_of_subset hsub]

/-- **Pawlowski's Conjecture 5.4**, in corank–nullity form: `P_w` (from `M_w`) and the
diagram matroid `DM_w` (from `[I_n | A]`) have the same number of `s`-sets of rank `r`
for every `s, r`. -/
theorem conj54_counts (s r : ℕ) : CN (Mpat w) s r = CN (DMpat w) s r := by
  rw [CN_eq, CN_eq, card_coll_eq, card_coll_eq]

open Classical in
/-- The Tutte polynomial `T(x,y) = ∑_X (x-1)^(r(E)-r(X)) (y-1)^(|X|-r(X))`. -/
noncomputable def tutte (A : Fin n → Col n → Prop) : MvPolynomial (Fin 2) ℤ :=
  ∑ X : Finset (Col n), (MvPolynomial.X 0 - 1) ^ (rank A univ - rank A X) *
    (MvPolynomial.X 1 - 1) ^ (X.card - rank A X)

lemma card_col : Fintype.card (Col n) = 2 * n := by simp [Col]; ring

lemma sum_fiber {M : Type*} [AddCommMonoid M] (A : Fin n → Col n → Prop) (G : ℕ × ℕ → M) :
    ∑ X : Finset (Col n), G (X.card, rank A X) =
      ∑ p ∈ range (2 * n + 1) ×ˢ range (n + 1), CN A p.1 p.2 • G p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (2 * n + 1) ×ˢ range (n + 1))
    (g := fun X : Finset (Col n) => (X.card, rank A X))]
  · apply sum_congr rfl
    intro p _
    rw [sum_congr rfl (fun X hX => by rw [(mem_filter.1 hX).2]), sum_const, CN]
    congr 2
  · intro X _
    simp only [mem_product, mem_range]
    refine ⟨?_, Nat.lt_succ_of_le (Nat.findGreatest_le n)⟩
    have := card_le_univ X; rw [card_col] at this; omega

lemma rank_univ_eq : rank (Mpat w) univ = rank (DMpat w) univ := by
  classical
  have huniv : ∀ X : Finset (Col n), X.card = 2 * n → X = univ := by
    intro X hX; apply eq_univ_of_card; rw [card_col, hX]
  set r := rank (Mpat w) univ
  have h1 : 0 < CN (Mpat w) (2 * n) r := by
    rw [CN]; apply card_pos.2; exact ⟨univ, by simp [r]; omega⟩
  rw [conj54_counts, CN] at h1
  obtain ⟨X, hX⟩ := card_pos.1 h1
  simp only [mem_filter, mem_univ, true_and] at hX
  rw [← hX.2, huniv X hX.1]

/-- **Pawlowski's Conjecture 5.4**: equal Tutte polynomials. -/
theorem conj54 : tutte (Mpat w) = tutte (DMpat w) := by
  unfold tutte
  rw [rank_univ_eq]
  rw [sum_fiber (Mpat w) (fun p => (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
      (rank (DMpat w) univ - p.2) * (MvPolynomial.X 1 - 1) ^ (p.1 - p.2)),
    sum_fiber (DMpat w) (fun p => (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
      (rank (DMpat w) univ - p.2) * (MvPolynomial.X 1 - 1) ^ (p.1 - p.2))]
  apply sum_congr rfl; intro p _; rw [conj54_counts]

end DM

#print axioms DM.conj58
#print axioms DM.conj54
#print axioms DM.conj54_counts
