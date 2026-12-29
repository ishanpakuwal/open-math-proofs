import Mathlib

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Function Finset

namespace HallRook

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `a` is realizable if there are injective `i` with `l ↦ i l + a l` also injective. -/
def Realizable {ι : Type*} (a : ι → G) : Prop :=
  ∃ i : ι → G, Injective i ∧ Injective (fun l => i l + a l)

lemma exists_return {f : G → G} (hf : Injective f) (x : G) :
    ∃ t, 0 < t ∧ f^[t] x = x := by
  obtain ⟨s, t, hst, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  rcases lt_or_gt_of_ne hst with h1 | h1
  · refine ⟨t - s, by omega, ?_⟩
    have : f^[s] (f^[t-s] x) = f^[s] x := by
      rw [← iterate_add_apply, show s + (t-s) = t by omega]; exact h.symm
    exact (hf.iterate s) this
  · refine ⟨s - t, by omega, ?_⟩
    have : f^[t] (f^[s-t] x) = f^[t] x := by
      rw [← iterate_add_apply, show t + (s-t) = s by omega]; exact h
    exact (hf.iterate t) this

lemma key {ι : Type*} [Fintype ι] (hcard : Fintype.card ι + 1 = Fintype.card G)
    (f : ι → G) (hf : Injective f) (y z : G) (hyz : y ≠ z)
    (hy : y ∉ Set.range f) : z ∈ Set.range f := by
  by_contra hz
  have hsub : univ.image f ⊆ (univ.erase y).erase z := by
    intro x hx
    simp only [mem_image, mem_univ, true_and] at hx
    obtain ⟨l, rfl⟩ := hx
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨fun h => hz ⟨l, h⟩, fun h => hy ⟨l, h⟩⟩
  have := card_le_card hsub
  rw [card_image_of_injective _ hf, card_erase_of_mem (by simp [hyz.symm]),
    card_erase_of_mem (mem_univ _)] at this
  simp only [card_univ] at this
  have h3 : Fintype.card ι ≤ Fintype.card G - 1 - 1 := this
  have h4 := hcard
  have h5 : 1 < Fintype.card G := Fintype.one_lt_card_iff.mpr ⟨y, z, hyz⟩
  omega

lemma exists_not_mem {ι : Type*} [Fintype ι] (hcard : Fintype.card ι + 1 = Fintype.card G)
    (f : ι → G) : ∃ w, w ∉ Set.range f := by
  by_contra h
  push Not at h
  have := Fintype.card_le_of_surjective f (fun w => h w)
  omega

/-- The exchange step of Hall's argument. -/
theorem change {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι + 1 = Fintype.card G) (a : ι → G)
    (h : Realizable a) (u : ι) (ρ : G) : Realizable (update a u ρ) := by
  classical
  haveI : Nonempty ι := ⟨u⟩
  obtain ⟨i, hi, hv⟩ := h
  set val : ι → G := fun l => i l + a l with hval
  obtain ⟨w, hw⟩ := exists_not_mem hcard i
  obtain ⟨v, hv'⟩ := exists_not_mem hcard val
  have hinv : ∀ y, y ≠ v → val (invFun val y) = y := fun y hy =>
    invFun_eq (key hcard val hv v y hy.symm hv')
  set cu := val u with hcu
  set K := ρ + w + i u with hK
  let Hinv : G → G := fun y => if y = v then i u else if y = cu then w else i (invFun val y)
  have hHinv : Injective Hinv := by
    intro y1 y2 h12
    simp only [Hinv] at h12
    by_cases a1 : y1 = v <;> by_cases a2 : y2 = v
    · rw [a1, a2]
    · exfalso; rw [if_pos a1, if_neg a2] at h12
      by_cases b2 : y2 = cu
      · rw [if_pos b2] at h12; exact hw ⟨u, h12⟩
      · rw [if_neg b2] at h12
        have := hi h12
        apply b2; rw [← hinv y2 a2, ← this]
    · exfalso; rw [if_pos a2, if_neg a1] at h12
      by_cases b1 : y1 = cu
      · rw [if_pos b1] at h12; exact hw ⟨u, h12.symm⟩
      · rw [if_neg b1] at h12
        have := hi h12
        apply b1; rw [← hinv y1 a1, this]
    · rw [if_neg a1, if_neg a2] at h12
      by_cases b1 : y1 = cu <;> by_cases b2 : y2 = cu
      · rw [b1, b2]
      · exfalso; rw [if_pos b1, if_neg b2] at h12; exact hw ⟨_, h12.symm⟩
      · exfalso; rw [if_neg b1, if_pos b2] at h12; exact hw ⟨_, h12⟩
      · rw [if_neg b1, if_neg b2] at h12
        have := hi h12
        rw [← hinv y1 a1, ← hinv y2 a2, this]
  let φ : G → G := fun p => Hinv (K - p)
  have hφ : Injective φ := fun p1 p2 h => by
    have := hHinv h; simpa using this
  let q : ℕ → G := fun t => φ^[t] (i u)
  have hq0 : q 0 = i u := rfl
  have hqs : ∀ t, q (t+1) = Hinv (K - q t) := fun t => by
    simp only [q]; rw [iterate_succ_apply']
  let P : ℕ → Prop := fun t => q t = i u ∨ q t = w
  have hex : ∃ t, 0 < t ∧ P t := by
    obtain ⟨t, ht, h⟩ := exists_return hφ (i u)
    exact ⟨t, ht, Or.inl h⟩
  let M := Nat.find hex
  have hM : 0 < M ∧ P M := Nat.find_spec hex
  have hmin : ∀ t, 0 < t → t < M → ¬ P t := fun t h1 h2 h3 =>
    Nat.find_min hex h2 ⟨h1, h3⟩
  -- distinctness
  have hdist : ∀ s t, s ≤ t → t < M → q s = q t → s = t := by
    intro s t hst htM he
    by_contra hne
    have hlt : s < t := lt_of_le_of_ne hst hne
    have : φ^[s] (q (t - s)) = φ^[s] (q 0) := by
      simp only [q]; rw [← iterate_add_apply, show s + (t - s) = t by omega]; exact he.symm
    have h2 := (hφ.iterate s) this
    exact hmin (t - s) (by omega) (by omega) (Or.inl h2)
  -- chain predicate
  let inC : G → Prop := fun p => ∃ t, 0 < t ∧ t < M ∧ q t = p
  -- a chain point is i of the index invFun val (K - q (t-1)), with that value
  have hchain : ∀ t, 0 < t → t < M →
      K - q (t-1) ≠ v ∧ i (invFun val (K - q (t-1))) = q t := by
    intro t h1 h2
    have hn := hmin t h1 h2
    simp only [P, not_or] at hn
    have e := hqs (t-1)
    rw [show t - 1 + 1 = t by omega] at e
    simp only [Hinv] at e
    by_cases c1 : K - q (t-1) = v
    · rw [if_pos c1] at e; exact absurd e hn.1
    · rw [if_neg c1] at e
      by_cases c2 : K - q (t-1) = cu
      · rw [if_pos c2] at e; exact absurd e hn.2
      · rw [if_neg c2] at e; exact ⟨c1, e.symm⟩
  -- chain indices
  have hchainIdx : ∀ l, l ≠ u → ∀ t, 0 < t → t < M → q t = i l →
      val l = K - q (t-1) := by
    intro l hl t h1 h2 he
    obtain ⟨c1, c2⟩ := hchain t h1 h2
    have : invFun val (K - q (t-1)) = l := hi (c2.trans he)
    rw [← this, hinv _ c1]
  -- values K - q s are never the value of an "other" index
  have hE : ∀ s, s < M → ∀ l, l ≠ u → ¬ inC (i l) → val l ≠ K - q s := by
    intro s hs l hl hnc heq
    have c1 : K - q s ≠ v := fun h => hv' ⟨l, heq.trans h⟩
    have c2 : K - q s ≠ cu := fun h => hl (hv (heq.trans h))
    have e := hqs s
    simp only [Hinv] at e
    rw [if_neg c1, if_neg c2] at e
    have hl' : invFun val (K - q s) = l := hv ((hinv _ c1).trans heq.symm)
    rw [hl'] at e
    by_cases hs1 : s + 1 < M
    · exact hnc ⟨s+1, by omega, hs1, e⟩
    · have : s + 1 = M := by omega
      have hP := hM.2
      rw [← this] at hP
      rcases hP with h | h
      · exact hl (hi (e.symm.trans h))
      · exact hw ⟨l, e.symm.trans h⟩
  -- new map
  let i' : ι → G := fun l => if l = u then w else if inC (i l) then invFun φ (i l) else i l
  have hi'chain : ∀ l, l ≠ u → ∀ t, 0 < t → t < M → q t = i l → i' l = q (t-1) := by
    intro l hl t h1 h2 he
    simp only [i']
    rw [if_neg hl, if_pos ⟨t, h1, h2, he⟩, ← he]
    have : q t = φ (q (t-1)) := by
      simp only [q]; rw [← iterate_succ_apply' φ, show (t-1).succ = t by omega]
    rw [this]; exact leftInverse_invFun hφ _
  refine ⟨i', ?_, ?_⟩
  · intro l1 l2 h12
    by_cases u1 : l1 = u <;> by_cases u2 : l2 = u
    · rw [u1, u2]
    · exfalso
      have e1 : i' l1 = w := by simp [i', u1]
      by_cases c2 : inC (i l2)
      · obtain ⟨t, h1, h2, he⟩ := c2
        rw [hi'chain l2 u2 t h1 h2 he, e1] at h12
        by_cases ht : t - 1 = 0
        · rw [ht, hq0] at h12; exact hw ⟨u, h12.symm⟩
        · exact hmin (t-1) (by omega) (by omega) (Or.inr h12.symm)
      · have : i' l2 = i l2 := by simp [i', u2, c2]
        rw [this, e1] at h12; exact hw ⟨l2, h12.symm⟩
    · exfalso
      have e2 : i' l2 = w := by simp [i', u2]
      by_cases c1 : inC (i l1)
      · obtain ⟨t, h1, h2, he⟩ := c1
        rw [hi'chain l1 u1 t h1 h2 he, e2] at h12
        by_cases ht : t - 1 = 0
        · rw [ht, hq0] at h12; exact hw ⟨u, h12⟩
        · exact hmin (t-1) (by omega) (by omega) (Or.inr h12)
      · have : i' l1 = i l1 := by simp [i', u1, c1]
        rw [this, e2] at h12; exact hw ⟨l1, h12⟩
    · by_cases c1 : inC (i l1) <;> by_cases c2 : inC (i l2)
      · obtain ⟨t1, h1, h2, he1⟩ := c1
        obtain ⟨t2, h3, h4, he2⟩ := c2
        rw [hi'chain l1 u1 t1 h1 h2 he1, hi'chain l2 u2 t2 h3 h4 he2] at h12
        have : t1 = t2 := by
          rcases le_total (t1-1) (t2-1) with h | h
          · have := hdist _ _ h (by omega) h12; omega
          · have := hdist _ _ h (by omega) h12.symm; omega
        subst this
        exact hi (he1.symm.trans he2)
      · exfalso
        obtain ⟨t1, h1, h2, he1⟩ := c1
        have : i' l2 = i l2 := by simp [i', u2, c2]
        rw [hi'chain l1 u1 t1 h1 h2 he1, this] at h12
        by_cases ht : t1 - 1 = 0
        · rw [ht, hq0] at h12; exact u2 (hi h12).symm
        · exact c2 ⟨t1-1, by omega, by omega, h12⟩
      · exfalso
        obtain ⟨t2, h3, h4, he2⟩ := c2
        have : i' l1 = i l1 := by simp [i', u1, c1]
        rw [hi'chain l2 u2 t2 h3 h4 he2, this] at h12
        by_cases ht : t2 - 1 = 0
        · rw [ht, hq0] at h12; exact u1 (hi h12)
        · exact c1 ⟨t2-1, by omega, by omega, h12.symm⟩
      · have e1 : i' l1 = i l1 := by simp [i', u1, c1]
        have e2 : i' l2 = i l2 := by simp [i', u2, c2]
        rw [e1, e2] at h12; exact hi h12
  · -- values
    have vu : i' u + update a u ρ u = K - i u := by
      simp only [i', if_pos rfl, update_self, hK]; abel
    have vchain : ∀ l, l ≠ u → inC (i l) → i' l + update a u ρ l = K - i l := by
      intro l hl ⟨t, h1, h2, he⟩
      rw [hi'chain l hl t h1 h2 he, update_of_ne hl]
      have := hchainIdx l hl t h1 h2 he
      simp only [hval] at this
      have ha : a l = K - q (t-1) - i l := by rw [← this]; abel
      rw [ha]; abel
    have vother : ∀ l, l ≠ u → ¬ inC (i l) → i' l + update a u ρ l = val l := by
      intro l hl hc
      simp [i', hl, hc, update_of_ne hl, hval]
    intro l1 l2 h12
    simp only at h12
    by_cases u1 : l1 = u <;> by_cases u2 : l2 = u
    · rw [u1, u2]
    · exfalso
      rw [u1, vu] at h12
      by_cases c2 : inC (i l2)
      · rw [vchain l2 u2 c2] at h12; exact u2 (hi (sub_right_injective h12)).symm
      · rw [vother l2 u2 c2] at h12; exact hE 0 hM.1 l2 u2 c2 (by rw [hq0]; exact h12.symm)
    · exfalso
      rw [u2, vu] at h12
      by_cases c1 : inC (i l1)
      · rw [vchain l1 u1 c1] at h12; exact u1 (hi (sub_right_injective h12))
      · rw [vother l1 u1 c1] at h12; exact hE 0 hM.1 l1 u1 c1 (by rw [hq0]; exact h12)
    · by_cases c1 : inC (i l1) <;> by_cases c2 : inC (i l2)
      · rw [vchain l1 u1 c1, vchain l2 u2 c2] at h12; exact hi (sub_right_injective h12)
      · exfalso
        rw [vchain l1 u1 c1, vother l2 u2 c2] at h12
        obtain ⟨t, h1, h2, he⟩ := c1
        exact hE t h2 l2 u2 c2 (by rw [he]; exact h12.symm)
      · exfalso
        rw [vother l1 u1 c1, vchain l2 u2 c2] at h12
        obtain ⟨t, h1, h2, he⟩ := c2
        exact hE t h2 l1 u1 c1 (by rw [he]; exact h12)
      · rw [vother l1 u1 c1, vother l2 u2 c2] at h12; exact hv h12


/-- Hall (1952), the form with `|G| - 1` terms: every sequence of `|G| - 1` elements is realizable. -/
theorem realizable_all {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι + 1 = Fintype.card G) (a : ι → G) : Realizable a := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card G by omega)
  have base : Realizable (fun _ : ι => (0:G)) :=
    ⟨e, e.injective, by simpa using e.injective⟩
  have step : ∀ s : Finset ι, Realizable (fun l => if l ∈ s then a l else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using base
    | insert u s hu ih =>
      have h1 := change hcard _ ih u (a u)
      have heq : update (fun l => if l ∈ s then a l else 0) u (a u)
          = (fun l => if l ∈ insert u s then a l else 0) := by
        funext l
        by_cases hl : l = u
        · subst hl; simp
        · simp [update_of_ne hl, hl]
      rwa [heq] at h1
  simpa using step univ

/-- Fewer than `|G|` terms: always realizable. -/
theorem realizable_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hlt : Fintype.card ι < Fintype.card G) (a : ι → G) : Realizable a := by
  classical
  have hc : Fintype.card (ι ⊕ Fin (Fintype.card G - 1 - Fintype.card ι)) + 1
      = Fintype.card G := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨i, hi, hv⟩ := realizable_all hc (Sum.elim a 0)
  refine ⟨i ∘ Sum.inl, hi.comp Sum.inl_injective, fun x y h => Sum.inl_injective (hv ?_)⟩
  simpa using h

lemma sum_eq_of_bij {ι : Type*} [Fintype ι] (hc : Fintype.card ι = Fintype.card G)
    (f : ι → G) (hf : Injective f) : ∑ l, f l = ∑ g : G, g :=
  Fintype.sum_bijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hc⟩)
    _ _ (fun _ => rfl)

/-- Hall's theorem (1952): `|G|` terms are realizable iff their sum is zero. -/
theorem realizable_full_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hc : Fintype.card ι = Fintype.card G) (a : ι → G) :
    Realizable a ↔ ∑ l, a l = 0 := by
  classical
  constructor
  · rintro ⟨i, hi, hv⟩
    have h1 := sum_eq_of_bij hc _ hi
    have h2 := sum_eq_of_bij hc _ hv
    simp only [sum_add_distrib] at h2
    rw [h1] at h2
    simpa using h2
  · intro hs
    by_cases hne : IsEmpty ι
    · exact ⟨fun l => isEmptyElim l, fun l => isEmptyElim l, fun l => isEmptyElim l⟩
    rw [not_isEmpty_iff] at hne
    obtain ⟨l0⟩ := hne
    have hc0 : Fintype.card {l // l ≠ l0} + 1 = Fintype.card G := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨l0⟩
      omega
    obtain ⟨i0, hi0, hv0⟩ := realizable_all hc0 (fun l => a l.1)
    obtain ⟨w, hw⟩ := exists_not_mem hc0 i0
    obtain ⟨v, hv⟩ := exists_not_mem hc0 (fun l => i0 l + a l.1)
    -- sums
    have hcO : Fintype.card (Option {l // l ≠ l0}) = Fintype.card G := by
      rw [Fintype.card_option]; exact hc0
    have inj1 : Injective (fun o : Option {l // l ≠ l0} => o.elim w i0) := by
      rintro (_|x) (_|y) h <;> simp at h
      · rfl
      · exact absurd ⟨y, h.symm⟩ hw
      · exact absurd ⟨x, h⟩ hw
      · rw [hi0 h]
    have inj2 : Injective (fun o : Option {l // l ≠ l0} => o.elim v (fun l => i0 l + a l.1)) := by
      rintro (_|x) (_|y) h <;> simp at h
      · rfl
      · exact absurd ⟨y, h.symm⟩ hv
      · exact absurd ⟨x, h⟩ hv
      · rw [hv0 h]
    have s1 := sum_eq_of_bij hcO _ inj1
    have s2 := sum_eq_of_bij hcO _ inj2
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, sum_add_distrib] at s1 s2
    have hsplit := Fintype.sum_eq_add_sum_subtype_ne a l0
    have hwv : w + a l0 = v := by
      have : v + ((∑ x : {l // l ≠ l0}, i0 x) + ∑ x : {l // l ≠ l0}, a x.1)
          = w + ∑ x : {l // l ≠ l0}, i0 x := by rw [s1, s2]
      have h3 : a l0 + ∑ x : {l // l ≠ l0}, a x.1 = 0 := by rw [← hsplit, hs]
      have h4 : a l0 = - ∑ x : {l // l ≠ l0}, a x.1 := eq_neg_of_add_eq_zero_left h3
      rw [h4]
      have := congrArg (fun z => z - (∑ x : {l // l ≠ l0}, i0 x) - ∑ x : {l // l ≠ l0}, a x.1) this
      beta_reduce at this
      rw [← sub_eq_add_neg]
      calc w - ∑ x : {l // l ≠ l0}, a x.1
          = w + ∑ x : {l // l ≠ l0}, i0 x - ∑ x : {l // l ≠ l0}, i0 x
              - ∑ x : {l // l ≠ l0}, a x.1 := by abel
        _ = v := by rw [← this]; abel
    refine ⟨fun l => if h : l = l0 then w else i0 ⟨l, h⟩, ?_, ?_⟩
    · intro x y h
      by_cases hx : x = l0 <;> by_cases hy : y = l0
      · rw [hx, hy]
      · simp only [hx, hy, dite_true, dite_false] at h; exact absurd ⟨_, h.symm⟩ hw
      · simp only [hx, hy, dite_true, dite_false] at h; exact absurd ⟨_, h⟩ hw
      · simp only [hx, hy, dite_false] at h; exact congrArg Subtype.val (hi0 h)
    · intro x y h
      by_cases hx : x = l0 <;> by_cases hy : y = l0
      · rw [hx, hy]
      · subst hx; simp only [hy, dite_true, dite_false] at h
        rw [hwv] at h; exact absurd ⟨⟨y, hy⟩, h.symm⟩ hv
      · subst hy; simp only [hx, dite_true, dite_false] at h
        rw [hwv] at h; exact absurd ⟨⟨x, hx⟩, h⟩ hv
      · simp only [hx, hy, dite_false] at h
        exact congrArg Subtype.val (hv0 h)

/-! ## The modified rook problem of Gluesing-Luerssen and Tsang

Rows and columns are numbered `0, …, n-1` (the paper uses `1, …, n`; only differences
matter).  `Dhat n a b` is the entry of the matrix `D̂` in eq. (4.2)/(4.3) of the paper:
`b - a` if `b ≥ a` and `n + b - a` otherwise. -/

def Dhat (n : ℕ) (a b : Fin n) : ℕ := if a.val ≤ b.val then b.val - a.val else n + b.val - a.val

/-- Problem 4.5 is solvable for `r` -/
def RookSolvable (n k : ℕ) (r : Fin k → ℕ) : Prop :=
  ∃ i j : Fin k → Fin n, Injective i ∧ Injective j ∧ ∀ l, Dhat n (i l) (j l) = r l

lemma dhat_eq (m : ℕ) (a b : Fin (m+1)) : Dhat (m+1) a b = (b - a : Fin (m+1)).val := by
  unfold Dhat
  rw [Fin.coe_sub]
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · rw [show m + 1 - ↑a + ↑b = (↑b - ↑a) + (m+1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma fin_val_sum (m k : ℕ) (r : Fin k → Fin (m+1)) :
    (∑ l, r l).val = (∑ l, (r l).val) % (m+1) := by
  classical
  have : ∀ s : Finset (Fin k), (∑ l ∈ s, r l).val = (∑ l ∈ s, (r l).val) % (m+1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [sum_insert hx, sum_insert hx, Fin.val_add, ih, Nat.add_mod_mod]
  exact this univ

/-- **Answer to Problem 4.5 (Modified Rook Problem).**  For entries `r l ∈ {0, …, n-1}`,
the problem is solvable exactly when `k < n`, or `k = n` and `∑ r l ≡ 0 (mod n)`.
In particular it is solvable for every `r₁, …, r_{n-1}`, as the authors believed. -/
theorem modified_rook (n k : ℕ) (r : Fin k → ℕ) (hr : ∀ l, r l < n) :
    RookSolvable n k r ↔ k < n ∨ (k = n ∧ (∑ l, r l) % n = 0) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [RookSolvable, univ_eq_empty, sum_empty, Nat.zero_mod, and_self, or_true,
        iff_true, lt_self_iff_false]
      refine ⟨finZeroElim, finZeroElim, ?_, ?_, ?_⟩ <;> intro x <;> exact x.elim0
    · exact absurd (hr ⟨0, hk⟩) (Nat.not_lt_zero _)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let rr : Fin k → Fin (m+1) := fun l => ⟨r l, hr l⟩
  have hiff : RookSolvable (m+1) k r ↔ Realizable rr := by
    constructor
    · rintro ⟨i, j, hi, hj, h⟩
      refine ⟨i, hi, ?_⟩
      have : (fun l => i l + rr l) = j := by
        funext l
        have e := h l
        rw [dhat_eq] at e
        have : j l - i l = rr l := Fin.ext e
        rw [← this]; abel
      rw [this]; exact hj
    · rintro ⟨i, hi, hv⟩
      refine ⟨i, fun l => i l + rr l, hi, hv, fun l => ?_⟩
      rw [dhat_eq, add_sub_cancel_left]
  rw [hiff]
  rcases lt_trichotomy k (m+1) with hk | hk | hk
  · simp only [hk, true_or, iff_true]
    exact realizable_of_lt (by simpa using hk) rr
  · subst hk
    rw [realizable_full_iff (by simp) rr]
    simp only [lt_self_iff_false, true_and, false_or]
    have e := fin_val_sum m (m+1) rr
    have e2 : (∑ l, (rr l).val) = ∑ l, r l := rfl
    rw [e2] at e
    rw [← e]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact Fin.ext h
  · constructor
    · rintro ⟨i, hi, -⟩
      have := Fintype.card_le_of_injective i hi
      simp at this; omega
    · rintro (h | ⟨h, -⟩) <;> omega

/-- The case the paper needs: any `r₁, …, r_k` with `k ≤ n - 1` can be placed. -/
theorem modified_rook_le (n k : ℕ) (hk : k + 1 ≤ n) (r : Fin k → ℕ) (hr : ∀ l, r l < n) :
    RookSolvable n k r :=
  (modified_rook n k r hr).2 (Or.inl (by omega))

end HallRook


#print axioms HallRook.modified_rook
#print axioms HallRook.realizable_full_iff
