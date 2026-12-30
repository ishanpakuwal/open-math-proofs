import Mathlib

/-!
# Coloring complexes determine graphs (Steingrímsson 2001), for d ≥ 5

Main results: `ColCx.steingrimsson` (d ≥ 5: complexes isomorphic iff graphs isomorphic)
and `ColCx.d4_exception` (d = 4: path with two edges vs two disjoint edges).
-/

section part_CC1

/-!
# Coloring complexes (Steingrímsson 2001): definitions and basic lemmas

`G` is a simple graph on `Fin d`. A face of the coloring complex `Δ_G` is a chain
`S_1 ⊂ ⋯ ⊂ S_k` of proper nonempty subsets of `[d]` such that some block
`S_i \ S_{i-1}` (with `S_0 = ∅`, `S_{k+1} = [d]`) contains an edge.  Two vertices `i, j`
lie in the same block exactly when no member of the chain separates them, so the
condition reads: some edge `ij` is separated by no member of the chain.
-/

open Finset

namespace ColCx

variable {d : ℕ}

/-- Faces of the coloring complex of `G`. -/
def IsFace (G : SimpleGraph (Fin d)) (C : Finset (Finset (Fin d))) : Prop :=
  (∀ S ∈ C, S.Nonempty ∧ S ≠ univ) ∧ IsChain (· ⊆ ·) (C : Set (Finset (Fin d))) ∧
  ∃ i j, G.Adj i j ∧ ∀ S ∈ C, (i ∈ S ↔ j ∈ S)

/-- Vertices of the coloring complex. -/
def vertexSet (G : SimpleGraph (Fin d)) : Set (Finset (Fin d)) := {S | IsFace G {S}}

/-- Isomorphism of the coloring complexes: a bijection of the vertex sets that maps faces to
faces in both directions. -/
def ComplexIso (G H : SimpleGraph (Fin d)) : Prop :=
  ∃ f : Finset (Fin d) → Finset (Fin d), Set.BijOn f (vertexSet G) (vertexSet H) ∧
    ∀ C : Finset (Finset (Fin d)), (↑C : Set (Finset (Fin d))) ⊆ vertexSet G →
      (IsFace G C ↔ IsFace H (C.image f))

lemma IsFace.mono {G : SimpleGraph (Fin d)} {C D : Finset (Finset (Fin d))} (h : IsFace G C)
    (hDC : D ⊆ C) : IsFace G D := by
  obtain ⟨h1, h2, i, j, hij, hu⟩ := h
  exact ⟨fun S hS => h1 S (hDC hS), h2.mono (by exact_mod_cast hDC), i, j, hij,
    fun S hS => hu S (hDC hS)⟩

lemma IsFace.vertex {G : SimpleGraph (Fin d)} {C : Finset (Finset (Fin d))} (h : IsFace G C)
    {S : Finset (Fin d)} (hS : S ∈ C) : S ∈ vertexSet G :=
  h.mono (by simpa using hS)

lemma isFace_singleton_iff (G : SimpleGraph (Fin d)) (S : Finset (Fin d)) :
    IsFace G {S} ↔ S.Nonempty ∧ S ≠ univ ∧ ∃ i j, G.Adj i j ∧ (i ∈ S ↔ j ∈ S) := by
  unfold IsFace
  simp only [mem_singleton, forall_eq, coe_singleton, IsChain.singleton, true_and]
  exact and_assoc

/-- A chain of distinct nonempty proper subsets of `R` has at most `|R| - 1` members. -/
lemma chain_card_le (R : Finset (Fin d)) (C : Finset (Finset (Fin d)))
    (hC : IsChain (· ⊆ ·) (C : Set (Finset (Fin d))))
    (hsub : ∀ S ∈ C, S ⊆ R ∧ S.Nonempty ∧ S ≠ R) : C.card ≤ R.card - 1 := by
  have hinj : Set.InjOn (fun S : Finset (Fin d) => S.card) (C : Set (Finset (Fin d))) := by
    intro S hS T hT hST
    by_cases h : S = T
    · exact h
    rcases hC hS hT h with h' | h'
    · exact eq_of_subset_of_card_le h' (le_of_eq hST.symm)
    · exact (eq_of_subset_of_card_le h' (le_of_eq hST)).symm
  have hmaps : ∀ S ∈ C, S.card ∈ Icc 1 (R.card - 1) := by
    intro S hS
    obtain ⟨h1, h2, h3⟩ := hsub S hS
    have : S.card < R.card := card_lt_card (lt_of_le_of_ne h1 h3)
    have : 1 ≤ S.card := h2.card_pos
    simp only [mem_Icc]; omega
  calc C.card = (C.image (fun S => S.card)).card := (card_image_of_injOn hinj).symm
    _ ≤ (Icc 1 (R.card - 1)).card := card_le_card (by
        intro n hn; obtain ⟨S, hS, rfl⟩ := mem_image.mp hn; exact hmaps S hS)
    _ = R.card - 1 := by simp

/-- Key lemma: if two distinct points `x, y` have "partners" `p, q` outside `{x, y}` that no
member of the chain separates from them, then the chain has at most `d - 3` members. -/
lemma card_le_of_two_partners (C : Finset (Finset (Fin d)))
    (hC : IsChain (· ⊆ ·) (C : Set (Finset (Fin d))))
    (hne : ∀ S ∈ C, S.Nonempty ∧ S ≠ univ) {x y p q : Fin d} (hxy : x ≠ y)
    (hp : p ≠ x ∧ p ≠ y) (hq : q ≠ x ∧ q ≠ y)
    (hxp : ∀ S ∈ C, (x ∈ S ↔ p ∈ S)) (hyq : ∀ S ∈ C, (y ∈ S ↔ q ∈ S)) :
    C.card ≤ d - 3 := by
  classical
  set R : Finset (Fin d) := (univ.erase x).erase y with hR
  have hRc : R.card = d - 2 := by
    rw [hR, card_erase_of_mem (by simp [Ne.symm hxy]), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]; omega
  have memR : ∀ z, z ∈ R ↔ z ≠ x ∧ z ≠ y := by
    intro z; simp [hR]; tauto
  set φ : Finset (Fin d) → Finset (Fin d) := fun S => S ∩ R with hφ
  have hinj : Set.InjOn φ (C : Set (Finset (Fin d))) := by
    intro S hS T hT hST
    have key : ∀ z, z ≠ x → z ≠ y → (z ∈ S ↔ z ∈ T) := by
      intro z hzx hzy
      have : z ∈ φ S ↔ z ∈ φ T := by rw [hST]
      simpa [hφ, memR, hzx, hzy] using this
    ext z
    by_cases hzx : z = x
    · subst hzx
      rw [hxp S hS, hxp T hT]; exact key p hp.1 hp.2
    by_cases hzy : z = y
    · subst hzy
      rw [hyq S hS, hyq T hT]; exact key q hq.1 hq.2
    exact key z hzx hzy
  have hchain : IsChain (· ⊆ ·) ((C.image φ : Finset _) : Set (Finset (Fin d))) := by
    intro A hA B hB hAB
    simp only [coe_image, Set.mem_image, mem_coe] at hA hB
    obtain ⟨S, hS, rfl⟩ := hA; obtain ⟨T, hT, rfl⟩ := hB
    have hST : S ≠ T := fun h => hAB (by rw [h])
    rcases hC hS hT hST with h | h
    · exact Or.inl (inter_subset_inter_right h)
    · exact Or.inr (inter_subset_inter_right h)
  have hsub : ∀ A ∈ C.image φ, A ⊆ R ∧ A.Nonempty ∧ A ≠ R := by
    intro A hA
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    refine ⟨inter_subset_right, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := (hne S hS).1
      by_cases hzx : z = x
      · subst hzx; exact ⟨p, by simp [hφ, memR, hp.1, hp.2, (hxp S hS).mp hz]⟩
      by_cases hzy : z = y
      · subst hzy; exact ⟨q, by simp [hφ, memR, hq.1, hq.2, (hyq S hS).mp hz]⟩
      exact ⟨z, by simp [hφ, memR, hzx, hzy, hz]⟩
    · intro hEq
      have hall : ∀ z, z ≠ x → z ≠ y → z ∈ S := by
        intro z hzx hzy
        have : z ∈ φ S := by rw [hEq]; exact (memR z).mpr ⟨hzx, hzy⟩
        exact (mem_inter.mp this).1
      apply (hne S hS).2
      ext z; simp only [mem_univ, iff_true]
      by_cases hzx : z = x
      · subst hzx; exact (hxp S hS).mpr (hall p hp.1 hp.2)
      by_cases hzy : z = y
      · subst hzy; exact (hyq S hS).mpr (hall q hq.1 hq.2)
      exact hall z hzx hzy
  have := chain_card_le R (C.image φ) hchain hsub
  rw [card_image_of_injOn hinj, hRc] at this
  omega

/-- In a chain of `d - 2` members (with `d ≥ 3`) at most one pair of points is unseparated:
two adjacent unseparated ordered pairs give the same unordered pair. -/
lemma unsplit_unique (C : Finset (Finset (Fin d)))
    (hC : IsChain (· ⊆ ·) (C : Set (Finset (Fin d))))
    (hne : ∀ S ∈ C, S.Nonempty ∧ S ≠ univ) (hcard : C.card = d - 2) (hd : 3 ≤ d)
    {i j k l : Fin d} (hij : i ≠ j) (hkl : k ≠ l)
    (h1 : ∀ S ∈ C, (i ∈ S ↔ j ∈ S)) (h2 : ∀ S ∈ C, (k ∈ S ↔ l ∈ S)) :
    (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  by_contra hcon
  push Not at hcon
    -- case analysis on the overlap
  by_cases hA : k = i ∨ k = j ∨ l = i ∨ l = j
  · -- the pairs share exactly one point: three distinct mutually unseparated points
    have tri : ∃ a b c : Fin d, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ S ∈ C, (a ∈ S ↔ b ∈ S)) ∧
        (∀ S ∈ C, (a ∈ S ↔ c ∈ S)) := by
      rcases hA with h | h | h | h
      · subst h
        have : l ≠ j := fun h' => hcon.1 rfl h'
        exact ⟨k, j, l, hij, hkl, this.symm, h1, h2⟩
      · subst h
        have hli : l ≠ i := fun h' => hcon.2 rfl h'
        exact ⟨k, i, l, hij.symm, hkl, hli.symm, fun S hS => (h1 S hS).symm, h2⟩
      · subst h
        have hkj : k ≠ j := fun h' => hcon.2 h' rfl
        exact ⟨l, j, k, hij, hkl.symm, hkj.symm, h1, fun S hS => (h2 S hS).symm⟩
      · subst h
        have hki : k ≠ i := fun h' => hcon.1 h' rfl
        exact ⟨l, i, k, hij.symm, hkl.symm, hki.symm, fun S hS => (h1 S hS).symm,
          fun S hS => (h2 S hS).symm⟩
    obtain ⟨a, b, c, hab, hac, hbc, hb, hc⟩ := tri
    have := card_le_of_two_partners C hC hne hbc ⟨hab, hac⟩ ⟨hab, hac⟩ (fun S hS => (hb S hS).symm)
      (fun S hS => (hc S hS).symm)
    omega
  · push Not at hA
    have := card_le_of_two_partners C hC hne (x := j) (y := l) (p := i) (q := k) (Ne.symm hA.2.2.2)
      ⟨hij, fun h => hA.2.2.1 h.symm⟩ ⟨hA.2.1, hkl⟩
      (fun S hS => (h1 S hS).symm) (fun S hS => (h2 S hS).symm)
    omega

end ColCx

end part_CC1

section part_CC2

/-! # Counting faces of size `d - 2` through a few fixed vertices -/

open Finset

namespace ColCx

variable {d : ℕ}

open Classical in
/-- Chains of `d - 2` nonempty proper subsets containing `X` that do not separate `i` and `j`. -/
noncomputable def Yset (i j : Fin d) (X : Finset (Finset (Fin d))) :
    Finset (Finset (Finset (Fin d))) :=
  univ.filter (fun C => (∀ S ∈ C, S.Nonempty ∧ S ≠ univ) ∧
    IsChain (· ⊆ ·) (C : Set (Finset (Fin d))) ∧ C.card = d - 2 ∧ X ⊆ C ∧
    ∀ S ∈ C, (i ∈ S ↔ j ∈ S))

open Classical in
/-- Number of faces with `d - 2` elements containing `X`. -/
noncomputable def Fcount (G : SimpleGraph (Fin d)) (X : Finset (Finset (Fin d))) : ℕ :=
  (univ.filter (fun C => IsFace G C ∧ C.card = d - 2 ∧ X ⊆ C)).card

open Classical in
/-- Ordered adjacent pairs avoiding `T`. -/
noncomputable def pairs (G : SimpleGraph (Fin d)) (T : Finset (Fin d)) : Finset (Fin d × Fin d) :=
  univ.filter (fun p => G.Adj p.1 p.2 ∧ p.1 ∉ T ∧ p.2 ∉ T)

lemma mem_Yset {i j : Fin d} {X C : Finset (Finset (Fin d))} : C ∈ Yset i j X ↔
    (∀ S ∈ C, S.Nonempty ∧ S ≠ univ) ∧ IsChain (· ⊆ ·) (C : Set (Finset (Fin d))) ∧
      C.card = d - 2 ∧ X ⊆ C ∧ ∀ S ∈ C, (i ∈ S ↔ j ∈ S) := by
  classical
  simp [Yset]

/-- Decomposition: twice the number of `(d-2)`-faces through `X` is the sum over ordered edges. -/
lemma two_Fcount (G : SimpleGraph (Fin d)) (X : Finset (Finset (Fin d))) (hd : 3 ≤ d) :
    2 * Fcount G X = ∑ p ∈ pairs G ∅, (Yset p.1 p.2 X).card := by
  classical
  have h1 : ∀ p ∈ pairs G ∅, (Yset p.1 p.2 X).card =
      ∑ C : Finset (Finset (Fin d)), if C ∈ Yset p.1 p.2 X then 1 else 0 := by
    intro p _; rw [← card_filter]; congr 1; ext C; simp
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ C : Finset (Finset (Fin d)),
      (∑ p ∈ pairs G ∅, if C ∈ Yset p.1 p.2 X then 1 else 0) =
        if IsFace G C ∧ C.card = d - 2 ∧ X ⊆ C then 2 else 0 := by
    intro C
    rw [← card_filter]
    split_ifs with hC
    · obtain ⟨⟨hne, hch, i, j, hij, hu⟩, hcard, hX⟩ := hC
      have hij' : i ≠ j := G.ne_of_adj hij
      have : (pairs G ∅).filter (fun p => C ∈ Yset p.1 p.2 X) = {(i, j), (j, i)} := by
        ext ⟨k, l⟩
        simp only [mem_filter, pairs, mem_univ, true_and, notMem_empty, not_false_eq_true,
          and_true, mem_Yset, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hkl, -, -, -, -, hu2⟩
          exact unsplit_unique C hch hne hcard hd hij' (G.ne_of_adj hkl) hu hu2
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hij, hne, hch, hcard, hX, hu⟩
          · exact ⟨hij.symm, hne, hch, hcard, hX, fun S hS => (hu S hS).symm⟩
      rw [this, card_pair]
      intro h; simp only [Prod.mk.injEq] at h; exact hij' h.1
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro ⟨k, l⟩ hp hY
      simp only [pairs, mem_filter, mem_univ, true_and] at hp
      obtain ⟨hne, hch, hcard, hX, hu⟩ := mem_Yset.mp hY
      exact hC ⟨⟨hne, hch, k, l, hp.1, hu⟩, hcard, hX⟩
  rw [sum_congr rfl (fun C _ => h2 C), ← sum_filter, sum_const, smul_eq_mul, mul_comm]
  simp [Fcount]

/-! ## Relabelling by a permutation -/

lemma image_perm_injective (σ : Equiv.Perm (Fin d)) :
    Function.Injective (fun S : Finset (Fin d) => S.image σ) :=
  fun S T h => image_injective σ.injective h

lemma Yset_card_perm (σ : Equiv.Perm (Fin d)) (i j : Fin d) (X : Finset (Finset (Fin d))) :
    (Yset i j X).card = (Yset (σ i) (σ j) (X.image (fun S => S.image σ))).card := by
  classical
  have key : ∀ (τ : Equiv.Perm (Fin d)) (i j : Fin d) (X C : Finset (Finset (Fin d))),
      C ∈ Yset i j X → C.image (fun S => S.image τ) ∈
        Yset (τ i) (τ j) (X.image (fun S => S.image τ)) := by
    intro τ i j X C hC
    obtain ⟨hne, hch, hcard, hX, hu⟩ := mem_Yset.mp hC
    have hinj := image_perm_injective τ
    rw [mem_Yset]
    refine ⟨?_, ?_, ?_, image_subset_image hX, ?_⟩
    · intro S hS
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
      refine ⟨(hne T hT).1.image _, fun h => (hne T hT).2 ?_⟩
      ext x; simp only [mem_univ, iff_true]
      have : τ x ∈ T.image τ := by rw [h]; exact mem_univ _
      simpa using this
    · intro A hA B hB hAB
      simp only [coe_image, Set.mem_image, mem_coe] at hA hB
      obtain ⟨S, hS, rfl⟩ := hA; obtain ⟨T, hT, rfl⟩ := hB
      have hST : S ≠ T := fun h => hAB (by rw [h])
      rcases hch hS hT hST with h | h
      · exact Or.inl (image_subset_image h)
      · exact Or.inr (image_subset_image h)
    · rw [card_image_of_injective _ hinj, hcard]
    · intro S hS
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
      simpa using hu T hT
  apply le_antisymm
  · apply card_le_card_of_injOn (fun C => C.image (fun S => S.image σ))
    · intro C hC; exact key σ i j X C hC
    · intro C _ D _ h
      exact image_injective (image_perm_injective σ) h
  · apply card_le_card_of_injOn (fun C => C.image (fun S => S.image σ.symm))
    · intro C hC
      have := key σ.symm _ _ _ C hC
      simp only [Equiv.symm_apply_apply, image_image] at this
      have hid : ((fun S : Finset (Fin d) => S.image σ.symm) ∘ fun S => S.image σ) = id := by
        funext S; simp [image_image, Function.comp_def]
      rwa [hid, image_id] at this
    · intro C _ D _ h
      exact image_injective (image_perm_injective σ.symm) h

lemma Yset_eq_empty_of_split {i j : Fin d} {X : Finset (Finset (Fin d))} {S : Finset (Fin d)}
    (hS : S ∈ X) (hsplit : ¬ (i ∈ S ↔ j ∈ S)) : Yset i j X = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨-, -, -, hX, hu⟩ := mem_Yset.mp hC
  exact hsplit (hu S (hX hS))

/-! ## A standard chain -/

/-- The sets `{x : x < k}`. -/
def lowSet (k : ℕ) : Finset (Fin d) := univ.filter (fun x : Fin d => x.val < k)

lemma lowSet_mono {k l : ℕ} (h : k ≤ l) : (lowSet k : Finset (Fin d)) ⊆ lowSet l := by
  intro x; simp only [lowSet, mem_filter, mem_univ, true_and]; omega

/-- The standard chain: `{x < k}` for `k = 1` and `3 ≤ k ≤ d - 1`. -/
def Cstd (d : ℕ) : Finset (Finset (Fin d)) := (insert 1 (Icc 3 (d - 1))).image lowSet

lemma Cstd_mem (hd : 5 ≤ d) :
    Cstd d ∈ Yset ⟨1, by omega⟩ ⟨2, by omega⟩ {lowSet 1, lowSet (d - 1)} := by
  classical
  have hidx : ∀ k ∈ (insert 1 (Icc 3 (d - 1)) : Finset ℕ), 1 ≤ k ∧ k ≤ d - 1 ∧ k ≠ 2 := by
    intro k hk; simp only [mem_insert, mem_Icc] at hk; omega
  have hinj : Set.InjOn (lowSet (d := d)) (insert 1 (Icc 3 (d - 1)) : Finset ℕ) := by
    intro k hk l hl hkl
    have hk' := hidx k hk; have hl' := hidx l hl
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (⟨k, by omega⟩ : Fin d) ∈ (lowSet l : Finset (Fin d)) := by
        simp [lowSet, h]
      rw [← hkl] at this; simp [lowSet] at this
    · have : (⟨l, by omega⟩ : Fin d) ∈ (lowSet k : Finset (Fin d)) := by
        simp [lowSet, h]
      rw [hkl] at this; simp [lowSet] at this
  rw [mem_Yset]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hS
    have := hidx k hk
    refine ⟨⟨⟨0, by omega⟩, by simp [lowSet]; omega⟩, fun h => ?_⟩
    have : (⟨d - 1, by omega⟩ : Fin d) ∈ (lowSet k : Finset (Fin d)) := by rw [h]; exact mem_univ _
    simp [lowSet] at this; omega
  · intro A hA B hB _
    simp only [Cstd, coe_image, Set.mem_image, mem_coe] at hA hB
    obtain ⟨k, -, rfl⟩ := hA; obtain ⟨l, -, rfl⟩ := hB
    rcases le_total k l with h | h
    · exact Or.inl (lowSet_mono h)
    · exact Or.inr (lowSet_mono h)
  · rw [Cstd, card_image_of_injOn hinj, card_insert_of_notMem (by simp), Nat.card_Icc]; omega
  · intro S hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact mem_image.mpr ⟨1, by simp, rfl⟩
    · exact mem_image.mpr ⟨d - 1, by simp; omega, rfl⟩
  · intro S hS
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hS
    have := hidx k hk
    simp only [lowSet, mem_filter, mem_univ, true_and]; omega

lemma lowSet_one (hd : 1 ≤ d) : (lowSet 1 : Finset (Fin d)) = {⟨0, by omega⟩} := by
  ext x; simp only [lowSet, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega

lemma lowSet_last (hd : 1 ≤ d) : (lowSet (d - 1) : Finset (Fin d)) = univ.erase ⟨d - 1, by omega⟩ := by
  ext x; simp only [lowSet, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff,
    and_true]; omega

end ColCx

end part_CC2

section part_CC3

/-! # The four counting formulas -/

open Finset

namespace ColCx

variable {d : ℕ}

section consts
variable (hd : 5 ≤ d)

def i0 : Fin d := ⟨0, by omega⟩
def i1 : Fin d := ⟨1, by omega⟩
def i2 : Fin d := ⟨2, by omega⟩
def iL : Fin d := ⟨d - 1, by omega⟩

noncomputable def K0 : ℕ := (Yset (i1 hd) (i2 hd) ∅).card
noncomputable def K1 : ℕ := (Yset (i1 hd) (i2 hd) {{i0 hd}}).card
noncomputable def K1c : ℕ := (Yset (i1 hd) (i2 hd) {univ.erase (i0 hd)}).card
noncomputable def K2 : ℕ := (Yset (i1 hd) (i2 hd) {{i0 hd}, univ.erase (iL hd)}).card

lemma Yset_anti {i j : Fin d} {X X' : Finset (Finset (Fin d))} (h : X ⊆ X') :
    Yset i j X' ⊆ Yset i j X := by
  intro C hC
  obtain ⟨a, b, c, e, f⟩ := mem_Yset.mp hC
  exact mem_Yset.mpr ⟨a, b, c, h.trans e, f⟩

lemma Cstd_mem2 : Cstd d ∈ Yset (i1 hd) (i2 hd) {{i0 hd}, univ.erase (iL hd)} := by
  have := Cstd_mem hd
  rwa [lowSet_one (by omega), lowSet_last (by omega)] at this

lemma K2_pos : 0 < K2 hd := card_pos.mpr ⟨_, Cstd_mem2 hd⟩
lemma K1_pos : 0 < K1 hd :=
  card_pos.mpr ⟨_, Yset_anti (by intro S; simp; tauto) (Cstd_mem2 hd)⟩
lemma K0_pos : 0 < K0 hd :=
  card_pos.mpr ⟨_, Yset_anti (empty_subset _) (Cstd_mem2 hd)⟩

lemma image_erase_perm (σ : Equiv.Perm (Fin d)) (w : Fin d) :
    (univ.erase w).image σ = univ.erase (σ w) := by
  ext x; simp only [mem_image, mem_erase, mem_univ, and_true, ne_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact fun h => hy (σ.injective h)
  · intro hx; exact ⟨σ.symm x, fun h => hx (by rw [← h]; simp), by simp⟩

lemma K1c_pos : 0 < K1c hd := by
  have hne : i0 hd ≠ iL hd := by simp [i0, iL, Fin.ext_iff]; omega
  have h1 : (Equiv.swap (i0 hd) (iL hd)) (i1 hd) = i1 hd := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [i0, i1, iL, Fin.ext_iff] <;> omega
  have h2 : (Equiv.swap (i0 hd) (iL hd)) (i2 hd) = i2 hd := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [i0, i2, iL, Fin.ext_iff] <;> omega
  unfold K1c
  rw [Yset_card_perm (Equiv.swap (i0 hd) (iL hd)), h1, h2, image_singleton, image_erase_perm,
    Equiv.swap_apply_left]
  exact card_pos.mpr ⟨_, Yset_anti (by intro S; simp; tauto) (Cstd_mem2 hd)⟩

end consts

lemma inj3 {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro x y h; fin_cases x <;> fin_cases y <;> simp_all [eq_comm]

lemma inj4 {a b c e : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c)
    (hbe : b ≠ e) (hce : c ≠ e) : Function.Injective ![a, b, c, e] := by
  intro x y h; fin_cases x <;> fin_cases y <;> simp_all [eq_comm]

section vals
variable (hd : 5 ≤ d)

lemma i_ne : i0 hd ≠ i1 hd ∧ i0 hd ≠ i2 hd ∧ i1 hd ≠ i2 hd ∧ i0 hd ≠ iL hd ∧ i1 hd ≠ iL hd ∧
    i2 hd ≠ iL hd := by
  simp only [i0, i1, i2, iL, ne_eq, Fin.ext_iff]; omega

lemma Yval0 {i j : Fin d} (hij : i ≠ j) : (Yset i j ∅).card = K0 hd := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ![i, j] ![i1 hd, i2 hd]
    (by intro x y h; fin_cases x <;> fin_cases y <;> simp_all [eq_comm])
    (by have := i_ne hd; intro x y h; fin_cases x <;> fin_cases y <;> simp_all [eq_comm])
  have hi : σ i = i1 hd := hσ 0
  have hj : σ j = i2 hd := hσ 1
  rw [Yset_card_perm σ, hi, hj, image_empty]; rfl

lemma Yval1 {i j v : Fin d} (hij : i ≠ j) (hvi : v ≠ i) (hvj : v ≠ j) :
    (Yset i j {{v}}).card = K1 hd := by
  have hn := i_ne hd
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ![v, i, j] ![i0 hd, i1 hd, i2 hd]
    (inj3 hvi hvj hij) (inj3 hn.1 hn.2.1 hn.2.2.1)
  have hv : σ v = i0 hd := hσ 0
  have hi : σ i = i1 hd := hσ 1
  have hj : σ j = i2 hd := hσ 2
  rw [Yset_card_perm σ, hi, hj, image_singleton, image_singleton, hv]; rfl

lemma Yval1c {i j v : Fin d} (hij : i ≠ j) (hvi : v ≠ i) (hvj : v ≠ j) :
    (Yset i j {univ.erase v}).card = K1c hd := by
  have hn := i_ne hd
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ![v, i, j] ![i0 hd, i1 hd, i2 hd]
    (inj3 hvi hvj hij) (inj3 hn.1 hn.2.1 hn.2.2.1)
  have hv : σ v = i0 hd := hσ 0
  have hi : σ i = i1 hd := hσ 1
  have hj : σ j = i2 hd := hσ 2
  rw [Yset_card_perm σ, hi, hj, image_singleton, image_erase_perm, hv]; rfl

lemma Yval2 {i j v w : Fin d} (hij : i ≠ j) (hvw : v ≠ w) (hvi : v ≠ i) (hvj : v ≠ j)
    (hwi : w ≠ i) (hwj : w ≠ j) :
    (Yset i j {{v}, univ.erase w}).card = K2 hd := by
  have hn := i_ne hd
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ![v, w, i, j]
    ![i0 hd, iL hd, i1 hd, i2 hd] (inj4 hvw hvi hvj hwi hwj hij)
    (inj4 hn.2.2.2.1 hn.1 hn.2.1 hn.2.2.2.2.1.symm hn.2.2.2.2.2.symm hn.2.2.1)
  have hv : σ v = i0 hd := hσ 0
  have hw : σ w = iL hd := hσ 1
  have hi : σ i = i1 hd := hσ 2
  have hj : σ j = i2 hd := hσ 3
  rw [Yset_card_perm σ, hi, hj, image_insert, image_singleton, image_singleton,
    image_erase_perm, hv, hw]; rfl

end vals

/-- Generic summation. -/
lemma sum_pairs_ite (G : SimpleGraph (Fin d)) (T : Finset (Fin d)) (K : ℕ)
    (f : Fin d × Fin d → ℕ) (hf : ∀ p ∈ pairs G ∅, f p = if p.1 ∉ T ∧ p.2 ∉ T then K else 0) :
    ∑ p ∈ pairs G ∅, f p = K * (pairs G T).card := by
  classical
  rw [sum_congr rfl hf, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
  congr 2
  ext p; simp [pairs]

section formulas
variable (hd : 5 ≤ d) (G : SimpleGraph (Fin d))

lemma F0 : 2 * Fcount G ∅ = K0 hd * (pairs G ∅).card := by
  rw [two_Fcount G _ (by omega)]
  apply sum_pairs_ite
  intro p hp
  simp only [pairs, mem_filter, mem_univ, true_and] at hp
  simp [Yval0 hd (G.ne_of_adj hp.1)]

lemma split_single {a b v : Fin d} (hab : a ≠ b) (h : a = v ∨ b = v) :
    ¬ (a ∈ ({v} : Finset (Fin d)) ↔ b ∈ ({v} : Finset (Fin d))) := by
  rcases h with rfl | rfl
  · simp [Ne.symm hab]
  · simp [hab]

lemma split_erase {a b w : Fin d} (hab : a ≠ b) (h : a = w ∨ b = w) :
    ¬ (a ∈ univ.erase w ↔ b ∈ univ.erase w) := by
  rcases h with rfl | rfl
  · simp [Ne.symm hab]
  · simp [hab]

lemma F1 (v : Fin d) : 2 * Fcount G {{v}} = K1 hd * (pairs G {v}).card := by
  rw [two_Fcount G _ (by omega)]
  apply sum_pairs_ite
  intro p hp
  simp only [pairs, mem_filter, mem_univ, true_and] at hp
  have hne := G.ne_of_adj hp.1
  by_cases h : p.1 ∉ ({v} : Finset _) ∧ p.2 ∉ ({v} : Finset _)
  · rw [if_pos h]; simp only [mem_singleton] at h
    exact Yval1 hd hne (Ne.symm h.1) (Ne.symm h.2)
  · rw [if_neg h, card_eq_zero]
    apply Yset_eq_empty_of_split (mem_singleton_self _)
    apply split_single hne
    simp only [mem_singleton] at h; tauto

lemma F1c (v : Fin d) : 2 * Fcount G {univ.erase v} = K1c hd * (pairs G {v}).card := by
  rw [two_Fcount G _ (by omega)]
  apply sum_pairs_ite
  intro p hp
  simp only [pairs, mem_filter, mem_univ, true_and] at hp
  have hne := G.ne_of_adj hp.1
  by_cases h : p.1 ∉ ({v} : Finset _) ∧ p.2 ∉ ({v} : Finset _)
  · rw [if_pos h]; simp only [mem_singleton] at h
    exact Yval1c hd hne (Ne.symm h.1) (Ne.symm h.2)
  · rw [if_neg h, card_eq_zero]
    apply Yset_eq_empty_of_split (mem_singleton_self _)
    apply split_erase hne
    simp only [mem_singleton] at h; tauto

lemma F2 {v w : Fin d} (hvw : v ≠ w) :
    2 * Fcount G {{v}, univ.erase w} = K2 hd * (pairs G {v, w}).card := by
  rw [two_Fcount G _ (by omega)]
  apply sum_pairs_ite
  intro p hp
  simp only [pairs, mem_filter, mem_univ, true_and] at hp
  have hne := G.ne_of_adj hp.1
  by_cases h : p.1 ∉ ({v, w} : Finset _) ∧ p.2 ∉ ({v, w} : Finset _)
  · rw [if_pos h]; simp only [mem_insert, mem_singleton, not_or] at h
    exact Yval2 hd hne hvw (Ne.symm h.1.1) (Ne.symm h.2.1) (Ne.symm h.1.2) (Ne.symm h.2.2)
  · rw [if_neg h, card_eq_zero]
    simp only [mem_insert, mem_singleton, not_or] at h
    by_cases hv : p.1 = v ∨ p.2 = v
    · exact Yset_eq_empty_of_split (S := {v}) (by simp) (split_single hne hv)
    · exact Yset_eq_empty_of_split (S := univ.erase w) (by simp) (split_erase hne (by tauto))

lemma F2d (hd3 : 3 ≤ d) (v : Fin d) : Fcount G {{v}, univ.erase v} = 0 := by
  classical
  rw [Fcount, card_eq_zero, filter_eq_empty_iff]
  rintro C - ⟨⟨-, hch, -⟩, -, hX⟩
  have h1 : ({v} : Finset (Fin d)) ∈ C := hX (by simp)
  have h2 : univ.erase v ∈ C := hX (by simp)
  have hne : ({v} : Finset (Fin d)) ≠ univ.erase v := by
    intro h; have : v ∈ univ.erase v := by rw [← h]; simp
    simp at this
  rcases hch h1 h2 hne with h | h
  · have := h (mem_singleton_self v); simp at this
  · have hc := card_le_card h
    rw [card_singleton, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc
    omega

end formulas

end ColCx

end part_CC3

section part_CC4

/-! # Ordered-pair identities and the complement symmetry -/

open Finset

namespace ColCx

variable {d : ℕ}

section pairsId
variable (G : SimpleGraph (Fin d))

open Classical in
/-- Degree, counted through ordered pairs. -/
noncomputable def degc (v : Fin d) : ℕ := ((pairs G ∅).filter (fun p => p.1 = v)).card

lemma card_pairs_fst (v : Fin d) :
    ((pairs G ∅).filter (fun p => p.1 = v)).card = degc G v := rfl

lemma card_pairs_snd (v : Fin d) :
    ((pairs G ∅).filter (fun p => p.2 = v)).card = degc G v := by
  classical
  rw [← card_pairs_fst G v]
  apply card_nbij' Prod.swap Prod.swap
  · intro p hp; simp only [pairs, coe_filter, mem_filter, mem_univ, true_and,
      notMem_empty, not_false_eq_true, and_true] at hp ⊢; exact ⟨hp.1.symm, hp.2⟩
  · intro p hp; simp only [pairs, coe_filter, mem_filter, mem_univ, true_and,
      notMem_empty, not_false_eq_true, and_true] at hp ⊢; exact ⟨hp.1.symm, hp.2⟩
  · intro p _; simp
  · intro p _; simp

lemma pairs_eq_filter (T : Finset (Fin d)) :
    pairs G T = (pairs G ∅).filter (fun p => p.1 ∉ T ∧ p.2 ∉ T) := by
  ext p; simp [pairs]

/-- `P({v}) + 2 deg v = P(∅)`. -/
lemma pairs_one (v : Fin d) : (pairs G {v}).card + 2 * degc G v = (pairs G ∅).card := by
  classical
  have hsplit := card_filter_add_card_filter_not (s := pairs G ∅)
    (fun p : Fin d × Fin d => p.1 ∉ ({v} : Finset _) ∧ p.2 ∉ ({v} : Finset _))
  rw [← pairs_eq_filter] at hsplit
  have hneg : (pairs G ∅).filter (fun p => ¬ (p.1 ∉ ({v} : Finset _) ∧ p.2 ∉ ({v} : Finset _))) =
      (pairs G ∅).filter (fun p => p.1 = v) ∪ (pairs G ∅).filter (fun p => p.2 = v) := by
    ext p; simp only [mem_filter, mem_union, mem_singleton]; tauto
  have hdisj : Disjoint ((pairs G ∅).filter (fun p => p.1 = v))
      ((pairs G ∅).filter (fun p => p.2 = v)) := by
    rw [disjoint_filter]; intro p hp h1 h2
    simp only [pairs, mem_filter] at hp; exact G.ne_of_adj hp.2.1 (h1.trans h2.symm)
  rw [hneg, card_union_of_disjoint hdisj, card_pairs_fst, card_pairs_snd] at hsplit
  omega

open Classical in
/-- `P({v,w}) + 2 deg v + 2 deg w = P(∅) + 2 [v ~ w]` for `v ≠ w`. -/
lemma pairs_two {v w : Fin d} (hvw : v ≠ w) :
    (pairs G {v, w}).card + 2 * degc G v + 2 * degc G w =
      (pairs G ∅).card + (if G.Adj v w then 2 else 0) := by
  classical
  have hsplit := card_filter_add_card_filter_not (s := pairs G ∅)
    (fun p : Fin d × Fin d => p.1 ∉ ({v, w} : Finset _) ∧ p.2 ∉ ({v, w} : Finset _))
  rw [← pairs_eq_filter] at hsplit
  set A := (pairs G ∅).filter (fun p => p.1 = v) with hA
  set B := (pairs G ∅).filter (fun p => p.2 = v) with hB
  set C := (pairs G ∅).filter (fun p => p.1 = w) with hC
  set D := (pairs G ∅).filter (fun p => p.2 = w) with hD
  have hneg : (pairs G ∅).filter
      (fun p => ¬ (p.1 ∉ ({v, w} : Finset _) ∧ p.2 ∉ ({v, w} : Finset _))) =
      (A ∪ B) ∪ (C ∪ D) := by
    ext p; simp only [hA, hB, hC, hD, mem_filter, mem_union, mem_insert, mem_singleton]; tauto
  have hAB : Disjoint A B := by
    rw [hA, hB, disjoint_filter]; intro p hp h1 h2
    simp only [pairs, mem_filter] at hp; exact G.ne_of_adj hp.2.1 (h1.trans h2.symm)
  have hCD : Disjoint C D := by
    rw [hC, hD, disjoint_filter]; intro p hp h1 h2
    simp only [pairs, mem_filter] at hp; exact G.ne_of_adj hp.2.1 (h1.trans h2.symm)
  have hint : (A ∪ B) ∩ (C ∪ D) = (pairs G ∅).filter (fun p => (p = (v, w) ∨ p = (w, v))) := by
    ext p
    simp only [hA, hB, hC, hD, mem_inter, mem_union, mem_filter, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by tauto, ?_⟩
      rcases h1 with ⟨hp, h1⟩ | ⟨hp, h1⟩ <;> rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact absurd (h1.symm.trans h2) hvw
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact absurd (h1.symm.trans h2) hvw
    · rintro ⟨hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨Or.inl ⟨hp, h1⟩, Or.inr ⟨hp, h2⟩⟩
      · exact ⟨Or.inr ⟨hp, h2⟩, Or.inl ⟨hp, h1⟩⟩
  have hintc : ((pairs G ∅).filter (fun p => (p = (v, w) ∨ p = (w, v)))).card =
      if G.Adj v w then 2 else 0 := by
    split_ifs with h
    · have : (pairs G ∅).filter (fun p => (p = (v, w) ∨ p = (w, v))) = {(v, w), (w, v)} := by
        ext p; simp only [pairs, mem_filter, mem_univ, true_and, notMem_empty,
          not_false_eq_true, and_true, mem_insert, mem_singleton]
        constructor
        · exact fun h' => h'.2
        · rintro (rfl | rfl)
          · exact ⟨h, Or.inl rfl⟩
          · exact ⟨h.symm, Or.inr rfl⟩
      rw [this, card_pair]; intro h'; simp [Prod.ext_iff] at h'; exact hvw h'.1
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro p hp (rfl | rfl) <;> simp only [pairs, mem_filter] at hp
      · exact h hp.2.1
      · exact h hp.2.1.symm
  have hu := card_union_add_card_inter (A ∪ B) (C ∪ D)
  rw [card_union_of_disjoint hAB, card_union_of_disjoint hCD, hint, hintc] at hu
  rw [hneg] at hsplit
  have h1 : A.card = degc G v := card_pairs_fst G v
  have h2 : B.card = degc G v := card_pairs_snd G v
  have h3 : C.card = degc G w := card_pairs_fst G w
  have h4 : D.card = degc G w := card_pairs_snd G w
  split_ifs at hu ⊢ <;> omega

end pairsId

/-! ## Complement symmetry -/

lemma isFace_compl (G : SimpleGraph (Fin d)) (C : Finset (Finset (Fin d))) :
    IsFace G C ↔ IsFace G (C.image compl) := by
  classical
  have one : ∀ C : Finset (Finset (Fin d)), IsFace G C → IsFace G (C.image compl) := by
    intro C ⟨h1, h2, i, j, hij, hu⟩
    refine ⟨?_, ?_, i, j, hij, ?_⟩
    · intro S hS; obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
      obtain ⟨hn, hu'⟩ := h1 T hT
      refine ⟨?_, ?_⟩
      · rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]; exact hu'
      · intro h; apply hn.ne_empty; rwa [compl_eq_univ_iff] at h
    · intro A hA B hB hAB
      simp only [coe_image, Set.mem_image, mem_coe] at hA hB
      obtain ⟨S, hS, rfl⟩ := hA; obtain ⟨T, hT, rfl⟩ := hB
      have hST : S ≠ T := fun h => hAB (by rw [h])
      rcases h2 hS hT hST with h | h
      · exact Or.inr (compl_subset_compl.mpr h)
      · exact Or.inl (compl_subset_compl.mpr h)
    · intro S hS; obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
      simp only [mem_compl]; exact not_congr (hu T hT)
  constructor
  · exact one C
  · intro h
    have := one _ h
    rwa [image_image, show (compl ∘ compl : Finset (Fin d) → Finset (Fin d)) = id from
      funext fun S => compl_compl S, image_id] at this

end ColCx

end part_CC4

section part_CC5

/-! # Step 1: neighbour counts in the 1-skeleton -/

open Finset

namespace ColCx

variable {d : ℕ}

open Classical in
/-- Number of neighbours of `S` in the 1-skeleton. -/
noncomputable def Ncount (G : SimpleGraph (Fin d)) (S : Finset (Fin d)) : ℕ :=
  (univ.filter (fun T => T ≠ S ∧ IsFace G {S, T})).card

lemma isFace_pair_iff (G : SimpleGraph (Fin d)) (S T : Finset (Fin d)) :
    IsFace G {S, T} ↔ (S.Nonempty ∧ S ≠ univ) ∧ (T.Nonempty ∧ T ≠ univ) ∧ (S ⊆ T ∨ T ⊆ S) ∧
      ∃ i j, G.Adj i j ∧ (i ∈ S ↔ j ∈ S) ∧ (i ∈ T ↔ j ∈ T) := by
  unfold IsFace
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, coe_insert, coe_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, hc, i, j, hij, hu1, hu2⟩
    refine ⟨h1, h2, ?_, i, j, hij, hu1, hu2⟩
    by_cases h : S = T
    · subst h; exact Or.inl le_rfl
    exact hc (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) h
  · rintro ⟨h1, h2, hc, i, j, hij, hu1, hu2⟩
    refine ⟨⟨h1, h2⟩, ?_, i, j, hij, hu1, hu2⟩
    intro A hA B hB hAB
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact hc
    · exact hc.symm
    · exact absurd rfl hAB

lemma Ncount_compl (G : SimpleGraph (Fin d)) (S : Finset (Fin d)) :
    Ncount G Sᶜ = Ncount G S := by
  classical
  unfold Ncount
  apply card_nbij' compl compl
  · intro T hT
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hT ⊢
    refine ⟨fun h => hT.1 (by rw [← h, compl_compl]), ?_⟩
    rw [isFace_compl]; simpa [image_insert] using hT.2
  · intro T hT
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hT ⊢
    refine ⟨fun h => hT.1 (compl_injective h), ?_⟩
    rw [isFace_compl]; simpa [image_insert] using hT.2
  · intro T _; simp
  · intro T _; simp

lemma two_pow_ineq (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) + 1 := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

/-- Middle-sized vertices have few neighbours. -/
lemma Ncount_mid (G : SimpleGraph (Fin d)) (S : Finset (Fin d)) (h2 : 2 ≤ S.card)
    (h3 : S.card + 2 ≤ d) : Ncount G S ≤ 2 ^ (d - 2) := by
  classical
  set A := (S.powerset.erase S).erase ∅ with hA
  set B := ((univ \ S).powerset.erase ∅).erase (univ \ S) with hB
  have hsub : univ.filter (fun T => T ≠ S ∧ IsFace G {S, T}) ⊆ A ∪ B.image (fun U => S ∪ U) := by
    intro T hT
    simp only [mem_filter, mem_univ, true_and, isFace_pair_iff] at hT
    obtain ⟨hTS, -, ⟨hTn, hTu⟩, hc, -⟩ := hT
    rcases hc with h | h
    · refine mem_union_right _ (mem_image.mpr ⟨T \ S, ?_, union_sdiff_of_subset h⟩)
      simp only [hB, mem_erase, ne_eq, mem_powerset]
      refine ⟨?_, ?_, sdiff_subset_sdiff (subset_univ _) le_rfl⟩
      · intro he; apply hTu
        ext x; simp only [mem_univ, iff_true]
        by_cases hx : x ∈ S
        · exact h hx
        · have : x ∈ univ \ S := by simp [hx]
          rw [← he] at this; exact (mem_sdiff.mp this).1
      · intro he; apply hTS
        exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) h
    · refine mem_union_left _ ?_
      simp only [hA, mem_erase, ne_eq, mem_powerset]
      exact ⟨hTn.ne_empty, hTS, h⟩
  have hSne : S ≠ ∅ := by intro h; rw [h] at h2; simp at h2
  have hcA : A.card = 2 ^ S.card - 2 := by
    rw [hA, card_erase_of_mem (by simp [mem_erase, Ne.symm hSne]),
      card_erase_of_mem (by simp), card_powerset]; omega
  have hcomp : (univ \ S).card = d - S.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hcne : univ \ S ≠ ∅ := by
    intro h; have := congrArg card h; rw [hcomp] at this; simp at this; omega
  have hcB : B.card = 2 ^ (d - S.card) - 2 := by
    rw [hB, card_erase_of_mem (by simp [mem_erase, hcne]),
      card_erase_of_mem (by simp), card_powerset, hcomp]; omega
  have hle := card_le_card hsub
  have hu := card_union_le A (B.image (fun U => S ∪ U))
  have hi := card_image_le (s := B) (f := fun U => S ∪ U)
  obtain ⟨a, ha⟩ : ∃ a, S.card = a + 2 := ⟨S.card - 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, d - S.card = b + 2 := ⟨d - S.card - 2, by omega⟩
  have hd2 : d - 2 = (a + b) + 2 := by omega
  rw [ha] at hcA; rw [hb] at hcB
  have key := two_pow_ineq a b
  have hP : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hQ : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [pow_add] at hcA hcB
  unfold Ncount
  rw [hd2, pow_add]
  omega

end ColCx

end part_CC5

section part_CC6

/-! # Step 1 continued: singletons -/

open Finset

namespace ColCx

variable {d : ℕ}

lemma card_filter_mem (v : Fin d) :
    (univ.filter (fun T : Finset (Fin d) => v ∈ T)).card = 2 ^ (d - 1) := by
  classical
  have : (univ.filter (fun T : Finset (Fin d) => v ∈ T)).card = ((univ.erase v).powerset).card := by
    apply card_nbij' (fun T => T.erase v) (fun U => insert v U)
    · intro T _; simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
      exact erase_subset_erase _ (subset_univ _)
    · intro U _; simp
    · intro T hT; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hT
      exact insert_erase hT
    · intro U hU; simp only [coe_powerset, Set.mem_powerset_iff, coe_subset] at hU
      apply erase_insert; intro h; have := hU h; simp at this
  rw [this, card_powerset, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- Sets containing `v` and splitting two "partner" pairs. -/
lemma split_two_count (v x y p q : Fin d) (hxy : x ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hp : p ≠ x ∧ p ≠ y ∧ p ≠ v) (hq : q ≠ x ∧ q ≠ y ∧ q ≠ v) :
    (univ.filter (fun T : Finset (Fin d) => v ∈ T ∧ (x ∈ T ↔ p ∉ T) ∧ (y ∈ T ↔ q ∉ T))).card
      ≤ 2 ^ (d - 3) := by
  classical
  set R : Finset (Fin d) := ((univ.erase v).erase x).erase y with hR
  have memR : ∀ z, z ∈ R ↔ z ≠ v ∧ z ≠ x ∧ z ≠ y := by intro z; simp [hR]; tauto
  have hRc : R.card = d - 3 := by
    rw [hR, card_erase_of_mem (by simp [Ne.symm hxy, Ne.symm hvy]),
      card_erase_of_mem (by simp [Ne.symm hvx]), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]; omega
  calc _ ≤ R.powerset.card := by
        apply card_le_card_of_injOn (fun T => T ∩ R)
        · intro T _; simp only [coe_powerset, Set.mem_powerset_iff, coe_subset]
          exact inter_subset_right
        · intro T hT U hU hTU
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hT hU
          have key : ∀ z, z ≠ v → z ≠ x → z ≠ y → (z ∈ T ↔ z ∈ U) := by
            intro z h1 h2 h3
            have : z ∈ T ∩ R ↔ z ∈ U ∩ R := by
              simp only at hTU; rw [hTU]
            simpa [memR, h1, h2, h3] using this
          ext z
          by_cases h1 : z = v
          · subst h1; exact ⟨fun _ => hU.1, fun _ => hT.1⟩
          by_cases h2 : z = x
          · subst h2; rw [hT.2.1, hU.2.1, key p hp.2.2 hp.1 hp.2.1]
          by_cases h3 : z = y
          · subst h3; rw [hT.2.2, hU.2.2, key q hq.2.2 hq.1 hq.2.1]
          exact key z h1 h2 h3
    _ = 2 ^ (d - 3) := by rw [card_powerset, hRc]

/-- Sets containing `v` and not separating a pair. -/
lemma unsplit_one_count (v x p : Fin d) (hvx : v ≠ x) (hp : p ≠ x ∧ p ≠ v) :
    (univ.filter (fun T : Finset (Fin d) => v ∈ T ∧ (x ∈ T ↔ p ∈ T))).card ≤ 2 ^ (d - 2) := by
  classical
  set R : Finset (Fin d) := (univ.erase v).erase x with hR
  have memR : ∀ z, z ∈ R ↔ z ≠ v ∧ z ≠ x := by intro z; simp [hR]; tauto
  have hRc : R.card = d - 2 := by
    rw [hR, card_erase_of_mem (by simp [Ne.symm hvx]), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]; omega
  calc _ ≤ R.powerset.card := by
        apply card_le_card_of_injOn (fun T => T ∩ R)
        · intro T _; simp only [coe_powerset, Set.mem_powerset_iff, coe_subset]
          exact inter_subset_right
        · intro T hT U hU hTU
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hT hU
          have key : ∀ z, z ≠ v → z ≠ x → (z ∈ T ↔ z ∈ U) := by
            intro z h1 h2
            have : z ∈ T ∩ R ↔ z ∈ U ∩ R := by simp only at hTU; rw [hTU]
            simpa [memR, h1, h2] using this
          ext z
          by_cases h1 : z = v
          · subst h1; exact ⟨fun _ => hU.1, fun _ => hT.1⟩
          by_cases h2 : z = x
          · subst h2; rw [hT.2, hU.2, key p hp.2 hp.1]
          exact key z h1 h2
    _ = 2 ^ (d - 2) := by rw [card_powerset, hRc]

lemma iffA {P Q : Prop} (h : ¬ (P ↔ Q)) : (Q ↔ ¬ P) := by tauto
lemma iffB {P Q : Prop} (h : ¬ (Q ↔ P)) : (Q ↔ ¬ P) := by tauto

/-- `v` is a good vertex: `G - v` has two different edges. -/
def GoodV (G : SimpleGraph (Fin d)) (v : Fin d) : Prop :=
  ∃ a b c e : Fin d, G.Adj a b ∧ G.Adj c e ∧ a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ e ≠ v ∧
    ¬ ((c = a ∧ e = b) ∨ (c = b ∧ e = a))

lemma neighbour_of_singleton (G : SimpleGraph (Fin d)) {v : Fin d} {T : Finset (Fin d)}
    (h : T ≠ {v} ∧ IsFace G {{v}, T}) : v ∈ T ∧ T ≠ univ := by
  rw [isFace_pair_iff] at h
  obtain ⟨hne, -, ⟨hTn, hTu⟩, hc, -⟩ := h
  refine ⟨?_, hTu⟩
  rcases hc with h | h
  · exact h (mem_singleton_self v)
  · exfalso; apply hne
    obtain ⟨z, hz⟩ := hTn
    have := h hz; rw [mem_singleton] at this; subst this
    exact Subset.antisymm h (singleton_subset_iff.mpr hz)

lemma Ncount_good (G : SimpleGraph (Fin d)) (hd : 5 ≤ d) {v : Fin d} (hv : GoodV G v) :
    2 ^ (d - 2) < Ncount G {v} := by
  classical
  obtain ⟨a, b, c, e, hab, hce, hav, hbv, hcv, hev, hdiff⟩ := hv
  have hab' := G.ne_of_adj hab; have hce' := G.ne_of_adj hce
  -- Z: sets containing v, minus {v}, univ, and sets splitting both edges
  set Z := univ.filter (fun T : Finset (Fin d) => v ∈ T) with hZ
  set Bad := univ.filter (fun T : Finset (Fin d) =>
    v ∈ T ∧ ¬ (a ∈ T ↔ b ∈ T) ∧ ¬ (c ∈ T ↔ e ∈ T)) with hBad
  have hsub : ((Z \ Bad).erase {v}).erase univ ⊆
      univ.filter (fun T => T ≠ {v} ∧ IsFace G {{v}, T}) := by
    intro T hT
    simp only [hZ, hBad, mem_erase, mem_sdiff, mem_filter, mem_univ, true_and, not_and,
      not_not] at hT
    obtain ⟨hTu, hTv, hvT, hnb⟩ := hT
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨hTv, (isFace_pair_iff G _ _).mpr ⟨⟨singleton_nonempty v, ?_⟩, ⟨⟨v, hvT⟩, hTu⟩,
      Or.inl (singleton_subset_iff.mpr hvT), ?_⟩⟩
    · intro h; have : a ∈ ({v} : Finset (Fin d)) := by rw [h]; exact mem_univ _
      exact hav (mem_singleton.mp this)
    · by_cases h1 : (a ∈ T ↔ b ∈ T)
      · exact ⟨a, b, hab, by simp [hav, hbv], h1⟩
      · exact ⟨c, e, hce, by simp [hcv, hev], hnb hvT h1⟩
  -- bound Bad by 2^(d-3)
  have hBadc : Bad.card ≤ 2 ^ (d - 3) := by
    by_cases hshare : a = c ∨ a = e ∨ b = c ∨ b = e
    · -- three distinct points s, x, y with edges s-x and s-y
      obtain ⟨s, x, y, hxy, hsx, hsy, hs, hx, hy, hsplit⟩ : ∃ s x y : Fin d, x ≠ y ∧ s ≠ x ∧
          s ≠ y ∧ s ≠ v ∧ x ≠ v ∧ y ≠ v ∧ ∀ T : Finset (Fin d),
          (¬ (a ∈ T ↔ b ∈ T) ∧ ¬ (c ∈ T ↔ e ∈ T)) → ((x ∈ T ↔ s ∉ T) ∧ (y ∈ T ↔ s ∉ T)) := by
        rcases hshare with h | h | h | h
        · subst h
          have : e ≠ b := fun h' => hdiff (Or.inl ⟨rfl, h'⟩)
          exact ⟨a, b, e, this.symm, hab', hce', hav, hbv, hev, fun T ⟨h1, h2⟩ =>
            ⟨iffA h1, iffA h2⟩⟩
        · subst h
          have : c ≠ b := fun h' => hdiff (Or.inr ⟨h', rfl⟩)
          exact ⟨a, b, c, this.symm, hab', hce'.symm, hav, hbv, hcv, fun T ⟨h1, h2⟩ =>
            ⟨iffA h1, iffB h2⟩⟩
        · subst h
          have : e ≠ a := fun h' => hdiff (Or.inr ⟨rfl, h'⟩)
          exact ⟨b, a, e, this.symm, hab'.symm, hce', hbv, hav, hev, fun T ⟨h1, h2⟩ =>
            ⟨iffB h1, iffA h2⟩⟩
        · subst h
          have : c ≠ a := fun h' => hdiff (Or.inl ⟨h', rfl⟩)
          exact ⟨b, a, c, this.symm, hab'.symm, hce'.symm, hbv, hav, hcv, fun T ⟨h1, h2⟩ =>
            ⟨iffB h1, iffB h2⟩⟩
      calc Bad.card ≤ (univ.filter (fun T : Finset (Fin d) =>
            v ∈ T ∧ (x ∈ T ↔ s ∉ T) ∧ (y ∈ T ↔ s ∉ T))).card := by
            apply card_le_card; intro T hT
            simp only [hBad, mem_filter, mem_univ, true_and] at hT ⊢
            exact ⟨hT.1, hsplit T hT.2⟩
        _ ≤ 2 ^ (d - 3) := split_two_count v x y s s hxy (Ne.symm hx) (Ne.symm hy)
            ⟨hsx, hsy, hs⟩ ⟨hsx, hsy, hs⟩
    · push Not at hshare
      calc Bad.card ≤ (univ.filter (fun T : Finset (Fin d) =>
            v ∈ T ∧ (b ∈ T ↔ a ∉ T) ∧ (e ∈ T ↔ c ∉ T))).card := by
            apply card_le_card; intro T hT
            simp only [hBad, mem_filter, mem_univ, true_and] at hT ⊢
            exact ⟨hT.1, iffA hT.2.1, iffA hT.2.2⟩
        _ ≤ 2 ^ (d - 3) := split_two_count v b e a c hshare.2.2.2 (Ne.symm hbv) (Ne.symm hev)
            ⟨hab', hshare.2.1, hav⟩ ⟨hshare.2.2.1.symm, hce', hcv⟩
  have hZc : Z.card = 2 ^ (d - 1) := card_filter_mem v
  have h1 := card_le_card hsub
  have h2 : (((Z \ Bad).erase {v}).erase univ).card + 2 ≥ (Z \ Bad).card := by
    have := pred_card_le_card_erase (s := (Z \ Bad).erase {v}) (a := univ)
    have := pred_card_le_card_erase (s := Z \ Bad) (a := {v})
    omega
  have h3 : (Z \ Bad).card ≥ Z.card - Bad.card := by
    have := le_card_sdiff Bad Z; omega
  have e1 : 2 ^ (d - 1) = 4 * 2 ^ (d - 3) := by
    rw [show d - 1 = (d - 3) + 2 by omega, pow_add]; ring
  have e2 : 2 ^ (d - 2) = 2 * 2 ^ (d - 3) := by
    rw [show d - 2 = (d - 3) + 1 by omega, pow_add]; ring
  have e3 : 4 ≤ 2 ^ (d - 3) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (d - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold Ncount
  omega

lemma Ncount_bad (G : SimpleGraph (Fin d)) (hd : 3 ≤ d) {v : Fin d} (hv : ¬ GoodV G v) :
    Ncount G {v} ≤ 2 ^ (d - 2) := by
  classical
  by_cases hex : ∃ a b, G.Adj a b ∧ a ≠ v ∧ b ≠ v
  · obtain ⟨a, b, hab, hav, hbv⟩ := hex
    have hab' := G.ne_of_adj hab
    calc Ncount G {v} ≤ (univ.filter (fun T : Finset (Fin d) => v ∈ T ∧ (a ∈ T ↔ b ∈ T))).card := by
          apply card_le_card; intro T hT
          simp only [mem_filter, mem_univ, true_and] at hT ⊢
          have hvT := (neighbour_of_singleton G hT).1
          refine ⟨hvT, ?_⟩
          obtain ⟨-, -, -, i, j, hij, hu1, hu2⟩ := (isFace_pair_iff G _ _).mp hT.2
          have hij' := G.ne_of_adj hij
          have hiv : i ≠ v := by intro h; subst h; simp at hu1; exact hij' hu1.symm
          have hjv : j ≠ v := by intro h; subst h; simp at hu1; exact hij' hu1
          by_contra hne
          apply hv
          refine ⟨a, b, i, j, hab, hij, hav, hbv, hiv, hjv, ?_⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hne hu2
          · exact hne hu2.symm
      _ ≤ 2 ^ (d - 2) := unsplit_one_count v a b (Ne.symm hav) ⟨hab'.symm, hbv⟩
  · push Not at hex
    have : Ncount G {v} = 0 := by
      unfold Ncount; rw [card_eq_zero, filter_eq_empty_iff]
      intro T _ hT
      obtain ⟨-, -, -, i, j, hij, hu1, -⟩ := (isFace_pair_iff G _ _).mp hT.2
      have hij' := G.ne_of_adj hij
      by_cases hi : i = v
      · subst hi; simp at hu1; exact hij' hu1.symm
      · have hj := hex i j hij hi; subst hj; simp at hu1; exact hi hu1
    rw [this]; exact Nat.zero_le _

end ColCx

end part_CC6

section part_CC7

/-! # The high-degree vertices and invariance under complex isomorphisms -/

open Finset

namespace ColCx

variable {d : ℕ}

open Classical in
/-- Vertices of the 1-skeleton with more than `2^(d-2)` neighbours. -/
noncomputable def HiSet (G : SimpleGraph (Fin d)) : Finset (Finset (Fin d)) :=
  univ.filter (fun S => IsFace G {S} ∧ 2 ^ (d - 2) < Ncount G S)

lemma singleton_vertex (G : SimpleGraph (Fin d)) (hd : 2 ≤ d) {v : Fin d} (hv : GoodV G v) :
    IsFace G {{v}} := by
  obtain ⟨a, b, -, -, hab, -, hav, hbv, -⟩ := hv
  rw [isFace_singleton_iff]
  refine ⟨singleton_nonempty v, ?_, a, b, hab, by simp [hav, hbv]⟩
  intro h; have : a ∈ ({v} : Finset (Fin d)) := by rw [h]; exact mem_univ _
  exact hav (mem_singleton.mp this)

lemma isFace_singleton_compl (G : SimpleGraph (Fin d)) (S : Finset (Fin d)) :
    IsFace G {Sᶜ} ↔ IsFace G {S} := by
  rw [isFace_compl G {S}, image_singleton]

lemma mem_HiSet (G : SimpleGraph (Fin d)) (hd : 5 ≤ d) (S : Finset (Fin d)) :
    S ∈ HiSet G ↔ ∃ v, GoodV G v ∧ (S = {v} ∨ S = univ.erase v) := by
  classical
  simp only [HiSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hS, hN⟩
    obtain ⟨hSn, hSu, -⟩ := (isFace_singleton_iff G S).mp hS
    have hc1 : 1 ≤ S.card := hSn.card_pos
    have hc2 : S.card < d := by
      have := card_lt_card (lt_of_le_of_ne (subset_univ S) hSu)
      rwa [card_univ, Fintype.card_fin] at this
    by_cases h1 : S.card = 1
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
      refine ⟨v, ?_, Or.inl rfl⟩
      by_contra hg; have := Ncount_bad G (by omega) hg; omega
    by_cases h2 : S.card = d - 1
    · have hc : Sᶜ.card = 1 := by rw [card_compl, Fintype.card_fin]; omega
      obtain ⟨v, hv⟩ := card_eq_one.mp hc
      have hSv : S = univ.erase v := by rw [← compl_singleton, ← hv, compl_compl]
      refine ⟨v, ?_, Or.inr hSv⟩
      by_contra hg
      have := Ncount_bad G (by omega) hg
      have hNc := Ncount_compl G S
      rw [hv] at hNc; omega
    have := Ncount_mid G S (by omega) (by omega); omega
  · rintro ⟨v, hv, rfl | rfl⟩
    · exact ⟨singleton_vertex G (by omega) hv, Ncount_good G hd hv⟩
    · rw [← compl_singleton]
      refine ⟨(isFace_singleton_compl G _).mpr (singleton_vertex G (by omega) hv), ?_⟩
      rw [Ncount_compl]; exact Ncount_good G hd hv

lemma goodV_iff (G : SimpleGraph (Fin d)) (v : Fin d) :
    GoodV G v ↔ 4 ≤ (pairs G {v}).card := by
  classical
  constructor
  · rintro ⟨a, b, c, e, hab, hce, hav, hbv, hcv, hev, hdiff⟩
    have hab' := G.ne_of_adj hab; have hce' := G.ne_of_adj hce
    have hsub : ({(a, b), (b, a), (c, e), (e, c)} : Finset (Fin d × Fin d)) ⊆ pairs G {v} := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      simp only [pairs, mem_filter, mem_univ, true_and, mem_singleton]
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨hab, hav, hbv⟩
      · exact ⟨hab.symm, hbv, hav⟩
      · exact ⟨hce, hcv, hev⟩
      · exact ⟨hce.symm, hev, hcv⟩
    have hc : ({(a, b), (b, a), (c, e), (e, c)} : Finset (Fin d × Fin d)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · intro h; simp [Prod.ext_iff] at h; exact hce' h.1
      · simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
        refine ⟨fun h => hdiff (Or.inr ⟨h.1.symm, h.2.symm⟩), fun h => hdiff (Or.inl ⟨h.2.symm,
          h.1.symm⟩)⟩
      · simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
        refine ⟨fun h => hab' h.1, fun h => hdiff (Or.inl ⟨h.1.symm, h.2.symm⟩),
          fun h => hdiff (Or.inr ⟨h.2.symm, h.1.symm⟩)⟩
    rw [← hc]; exact card_le_card hsub
  · intro h4
    by_contra hg
    obtain ⟨⟨a, b⟩, hp⟩ : (pairs G {v}).Nonempty := by
      rw [← card_pos]; omega
    simp only [pairs, mem_filter, mem_univ, true_and, mem_singleton] at hp
    have hsub : pairs G {v} ⊆ {(a, b), (b, a)} := by
      rintro ⟨c, e⟩ hq
      simp only [pairs, mem_filter, mem_univ, true_and, mem_singleton] at hq
      simp only [mem_insert, mem_singleton, Prod.ext_iff]
      by_contra hne
      exact hg ⟨a, b, c, e, hp.1, hq.1, hp.2.1, hp.2.2, hq.2.1, hq.2.2, by tauto⟩
    have := card_le_card hsub
    have := card_le_two (a := (a, b)) (b := (b, a))
    omega

/-! ## Invariance -/

section inv
variable {G H : SimpleGraph (Fin d)} {f : Finset (Fin d) → Finset (Fin d)}
  (hf : Set.BijOn f (vertexSet G) (vertexSet H))
  (hface : ∀ C : Finset (Finset (Fin d)), (↑C : Set (Finset (Fin d))) ⊆ vertexSet G →
      (IsFace G C ↔ IsFace H (C.image f)))
include hf hface

lemma Ncount_inv {S : Finset (Fin d)} (hS : S ∈ vertexSet G) : Ncount G S = Ncount H (f S) := by
  classical
  unfold Ncount
  apply card_bij (fun T _ => f T)
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    have hTv : T ∈ vertexSet G := hT.2.vertex (by simp)
    refine ⟨fun h => hT.1 (hf.injOn hTv hS h), ?_⟩
    have := (hface {S, T} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)).mp hT.2
    simpa [image_insert] using this
  · intro T hT U hU h
    simp only [mem_filter, mem_univ, true_and] at hT hU
    exact hf.injOn (hT.2.vertex (by simp)) (hU.2.vertex (by simp)) h
  · intro T' hT'
    simp only [mem_filter, mem_univ, true_and] at hT'
    have hT'v : T' ∈ vertexSet H := hT'.2.vertex (by simp)
    obtain ⟨T, hTv, rfl⟩ := hf.surjOn hT'v
    refine ⟨T, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => hT'.1 (by rw [h]), ?_⟩
    rw [hface {S, T} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)]
    simpa [image_insert] using hT'.2

lemma image_inj_of_injOn {C D : Finset (Finset (Fin d))}
    (hC : (↑C : Set (Finset (Fin d))) ⊆ vertexSet G) (hD : (↑D : Set (Finset (Fin d))) ⊆ vertexSet G)
    (h : C.image f = D.image f) : C = D := by
  ext x; constructor
  · intro hx
    have : f x ∈ D.image f := by rw [← h]; exact mem_image_of_mem f hx
    obtain ⟨y, hy, hxy⟩ := mem_image.mp this
    rwa [← hf.injOn (hD hy) (hC hx) hxy]
  · intro hx
    have : f x ∈ C.image f := by rw [h]; exact mem_image_of_mem f hx
    obtain ⟨y, hy, hxy⟩ := mem_image.mp this
    rwa [← hf.injOn (hC hy) (hD hx) hxy]

lemma Fcount_inv {X : Finset (Finset (Fin d))} (hX : (↑X : Set (Finset (Fin d))) ⊆ vertexSet G) :
    Fcount G X = Fcount H (X.image f) := by
  classical
  unfold Fcount
  have hsubv : ∀ {C : Finset (Finset (Fin d))}, IsFace G C →
      (↑C : Set (Finset (Fin d))) ⊆ vertexSet G := fun hC x hx => hC.vertex hx
  apply card_bij (fun C _ => C.image f)
  · intro C hC
    simp only [mem_filter, mem_univ, true_and] at hC ⊢
    refine ⟨(hface C (hsubv hC.1)).mp hC.1, ?_, image_subset_image hC.2.2⟩
    rw [card_image_of_injOn (hf.injOn.mono (hsubv hC.1)), hC.2.1]
  · intro C hC D hD h
    simp only [mem_filter, mem_univ, true_and] at hC hD
    exact image_inj_of_injOn hf hface (hsubv hC.1) (hsubv hD.1) h
  · intro C' hC'
    simp only [mem_filter, mem_univ, true_and] at hC'
    have hC'v : ∀ T ∈ C', T ∈ vertexSet H := fun T hT => hC'.1.vertex hT
    set C := univ.filter (fun S => S ∈ vertexSet G ∧ f S ∈ C') with hCdef
    have hCv : (↑C : Set (Finset (Fin d))) ⊆ vertexSet G := by
      intro x hx; simp only [hCdef, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx
      exact hx.1
    have hCim : C.image f = C' := by
      ext T; constructor
      · intro hT; obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
        simp only [hCdef, mem_filter, mem_univ, true_and] at hS; exact hS.2
      · intro hT
        obtain ⟨S, hSv, rfl⟩ := hf.surjOn (hC'v T hT)
        exact mem_image_of_mem f (by simp [hCdef, hSv, hT])
    refine ⟨C, ?_, hCim⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨(hface C hCv).mpr (by rw [hCim]; exact hC'.1), ?_, ?_⟩
    · rw [← hC'.2.1, ← hCim, card_image_of_injOn (hf.injOn.mono hCv)]
    · intro S hS
      simp only [hCdef, mem_filter, mem_univ, true_and]
      exact ⟨hX hS, hC'.2.2 (mem_image_of_mem f hS)⟩

lemma HiSet_inv (hd : 5 ≤ d) {S : Finset (Fin d)} (hS : S ∈ vertexSet G) :
    S ∈ HiSet G ↔ f S ∈ HiSet H := by
  classical
  simp only [HiSet, mem_filter, mem_univ, true_and]
  rw [Ncount_inv hf hface hS]
  exact ⟨fun h => ⟨hf.mapsTo hS, h.2⟩, fun h => ⟨hS, h.2⟩⟩

end inv

end ColCx

end part_CC7

section part_CCF4

namespace ColCx

/-- Symmetric `4 × 4` Boolean matrix with diagonal `c` from six bits. -/
def mk4 (c : Bool) (b : Fin 6 → Bool) : Fin 4 → Fin 4 → Bool :=
  ![![c, b 0, b 1, b 2], ![b 0, c, b 3, b 4], ![b 1, b 3, c, b 5], ![b 2, b 4, b 5, c]]

set_option maxRecDepth 100000 in
theorem fin4_core : ∀ (c : Bool) (b : Fin 6 → Bool) (γ : Equiv.Perm (Fin 4)),
    (∀ u v, mk4 c b u (γ.symm v) = mk4 c b v (γ.symm u)) → (∀ u, mk4 c b u (γ.symm u) = c) →
    ∃ π : Equiv.Perm (Fin 4), (∀ u, ∃ n : Fin 5, (γ ^ (n : ℕ)) u = π u) ∧
      ∀ u v, mk4 c b (π u) (γ.symm (π v)) = mk4 c b u v := by
  decide +kernel

end ColCx

end part_CCF4

section part_CCF

/-! # The finite matching lemma for at most four dangerous vertices -/

namespace ColCx

/-- The property checked by computer for `k ≤ 4`. -/
def FinProp (k : ℕ) : Prop :=
  ∀ (c : Bool) (M : Fin k → Fin k → Bool), (∀ u v, M u v = M v u) → (∀ u, M u u = c) →
    ∀ γ : Equiv.Perm (Fin k), (∀ u v, M u (γ.symm v) = M v (γ.symm u)) →
      (∀ u, M u (γ.symm u) = c) →
      ∃ π : Equiv.Perm (Fin k), (∀ u, ∃ n : ℕ, (γ ^ n) u = π u) ∧
        ∀ u v, M (π u) (γ.symm (π v)) = M u v

def mk3 (c : Bool) (b : Fin 3 → Bool) : Fin 3 → Fin 3 → Bool :=
  ![![c, b 0, b 1], ![b 0, c, b 2], ![b 1, b 2, c]]

def mk2 (c : Bool) (b : Bool) : Fin 2 → Fin 2 → Bool := ![![c, b], ![b, c]]

set_option maxRecDepth 100000 in
theorem fin3_core : ∀ (c : Bool) (b : Fin 3 → Bool) (γ : Equiv.Perm (Fin 3)),
    (∀ u v, mk3 c b u (γ.symm v) = mk3 c b v (γ.symm u)) → (∀ u, mk3 c b u (γ.symm u) = c) →
    ∃ π : Equiv.Perm (Fin 3), (∀ u, ∃ n : Fin 4, (γ ^ (n : ℕ)) u = π u) ∧
      ∀ u v, mk3 c b (π u) (γ.symm (π v)) = mk3 c b u v := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fin2_core : ∀ (c : Bool) (b : Bool) (γ : Equiv.Perm (Fin 2)),
    (∀ u v, mk2 c b u (γ.symm v) = mk2 c b v (γ.symm u)) → (∀ u, mk2 c b u (γ.symm u) = c) →
    ∃ π : Equiv.Perm (Fin 2), (∀ u, ∃ n : Fin 3, (γ ^ (n : ℕ)) u = π u) ∧
      ∀ u v, mk2 c b (π u) (γ.symm (π v)) = mk2 c b u v := by
  decide +kernel

theorem finProp_le4 (k : ℕ) (hk : k ≤ 4) : FinProp k := by
  interval_cases k
  · intro c M _ _ γ _ _
    exact ⟨1, fun u => u.elim0, fun u => u.elim0⟩
  · intro c M _ _ γ _ _
    refine ⟨1, fun u => ⟨0, by simp⟩, fun u v => ?_⟩
    have hu : u = 0 := Subsingleton.elim _ _
    have hv : v = 0 := Subsingleton.elim _ _
    have hg : γ.symm 0 = 0 := Subsingleton.elim _ _
    subst hu hv; simp [hg]
  · intro c M h1 h2 γ h3 h4
    have hM : M = mk2 c (M 0 1) := by
      funext u v
      fin_cases u <;> fin_cases v <;> simp [mk2, h2] <;> first | rfl | exact h1 _ _
    rw [hM] at h3 h4 ⊢
    obtain ⟨π, hπ, h⟩ := fin2_core c _ γ h3 h4
    exact ⟨π, fun u => let ⟨n, hn⟩ := hπ u; ⟨n, hn⟩, h⟩
  · intro c M h1 h2 γ h3 h4
    have hM : M = mk3 c ![M 0 1, M 0 2, M 1 2] := by
      funext u v
      fin_cases u <;> fin_cases v <;> simp [mk3, h2] <;> first | rfl | exact h1 _ _
    rw [hM] at h3 h4 ⊢
    obtain ⟨π, hπ, h⟩ := fin3_core c _ γ h3 h4
    exact ⟨π, fun u => let ⟨n, hn⟩ := hπ u; ⟨n, hn⟩, h⟩
  · intro c M h1 h2 γ h3 h4
    have hM : M = mk4 c ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3] := by
      funext u v
      fin_cases u <;> fin_cases v <;> simp [mk4, h2] <;> first | rfl | exact h1 _ _
    rw [hM] at h3 h4 ⊢
    obtain ⟨π, hπ, h⟩ := fin4_core c _ γ h3 h4
    exact ⟨π, fun u => let ⟨n, hn⟩ := hπ u; ⟨n, hn⟩, h⟩

end ColCx

end part_CCF

section part_CC8

/-! # Transport of the finite lemma to a set of at most four points of `Fin d` -/

open Finset

namespace ColCx

theorem finD {d : ℕ} (D : Finset (Fin d)) (hD : D.card ≤ 4) (c : Bool)
    (M : Fin d → Fin d → Bool)
    (hMs : ∀ u ∈ D, ∀ v ∈ D, M u v = M v u) (hMd : ∀ u ∈ D, M u u = c)
    (γ : Equiv.Perm (Fin d)) (hγ : ∀ x, x ∈ D ↔ γ x ∈ D)
    (h3 : ∀ u ∈ D, ∀ v ∈ D, M u (γ.symm v) = M v (γ.symm u))
    (h4 : ∀ u ∈ D, M u (γ.symm u) = c) :
    ∃ π : Equiv.Perm (Fin d), (∀ x, x ∉ D → π x = x) ∧
      (∀ u ∈ D, ∃ n : ℕ, (γ ^ n) u = π u) ∧
      ∀ u ∈ D, ∀ v ∈ D, M (π u) (γ.symm (π v)) = M u v := by
  classical
  set k := D.card with hk
  let e : {x // x ∈ D} ≃ Fin k := D.equivFin
  let γD : Equiv.Perm {x // x ∈ D} := γ.subtypePerm (fun x => (hγ x).symm)
  let γk : Equiv.Perm (Fin k) := e.permCongr γD
  let ι : Fin k → Fin d := fun u => (e.symm u).1
  have hι : ∀ u, ι u ∈ D := fun u => (e.symm u).2
  have hγsymm : ∀ x ∈ D, γ.symm x ∈ D := by
    intro x hx; rw [hγ]; simpa using hx
  have hγD_symm : ∀ (x : {x // x ∈ D}), (γD.symm x).1 = γ.symm x.1 := by
    intro x; rfl
  have hιsymm : ∀ v, ι (γk.symm v) = γ.symm (ι v) := by
    intro v
    have : γk.symm v = e (γD.symm (e.symm v)) := rfl
    show (e.symm (γk.symm v)).1 = _
    rw [this, Equiv.symm_apply_apply]; rfl
  have hpow : ∀ (n : ℕ) (u : Fin k), ι ((γk ^ n) u) = (γ ^ n) (ι u) := by
    intro n; induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
      have : γk ((γk ^ n) u) = e (γD (e.symm ((γk ^ n) u))) := rfl
      show (e.symm (γk ((γk ^ n) u))).1 = _
      rw [this, Equiv.symm_apply_apply]; rfl
  obtain ⟨πk, hπo, hπ⟩ := finProp_le4 k hD c (fun u v => M (ι u) (ι v))
    (fun u v => hMs _ (hι u) _ (hι v)) (fun u => hMd _ (hι u)) γk
    (fun u v => by simp only [hιsymm]; exact h3 _ (hι u) _ (hι v))
    (fun u => by simp only [hιsymm]; exact h4 _ (hι u))
  let πD : Equiv.Perm {x // x ∈ D} := e.symm.permCongr πk
  refine ⟨Equiv.Perm.ofSubtype πD, ?_, ?_, ?_⟩
  · intro x hx; exact Equiv.Perm.ofSubtype_apply_of_not_mem πD (by simpa using hx)
  · intro u hu
    obtain ⟨n, hn⟩ := hπo (e ⟨u, hu⟩)
    refine ⟨n, ?_⟩
    have h1 := hpow n (e ⟨u, hu⟩)
    have h2 : ι (e ⟨u, hu⟩) = u := by simp [ι]
    rw [h2] at h1
    rw [← h1, hn, Equiv.Perm.ofSubtype_apply_of_mem πD (by simpa using hu)]
    simp [πD, ι, Equiv.permCongr_apply]
  · intro u hu v hv
    have hπu : Equiv.Perm.ofSubtype πD u = ι (πk (e ⟨u, hu⟩)) := by
      rw [Equiv.Perm.ofSubtype_apply_of_mem πD (by simpa using hu)]
      simp [πD, ι, Equiv.permCongr_apply]
    have hπv : Equiv.Perm.ofSubtype πD v = ι (πk (e ⟨v, hv⟩)) := by
      rw [Equiv.Perm.ofSubtype_apply_of_mem πD (by simpa using hv)]
      simp [πD, ι, Equiv.permCongr_apply]
    rw [hπu, hπv, ← hιsymm]
    have := hπ (e ⟨u, hu⟩) (e ⟨v, hv⟩)
    rw [this]
    simp [ι]

end ColCx

end part_CC8

section part_CC9

/-! # Step 3: from the matrix relation to a graph isomorphism -/

open Finset

namespace ColCx

variable {d : ℕ}

open Classical in
noncomputable def adjZ (G : SimpleGraph (Fin d)) (x y : Fin d) : ℤ := if G.Adj x y then 1 else 0

noncomputable def Pe (G : SimpleGraph (Fin d)) : ℕ := (pairs G ∅).card

open Classical in
/-- Twice the matrix `A_G`: `4 deg v - P` on the diagonal, `2 a_{vw}` off it. -/
noncomputable def Ad (G : SimpleGraph (Fin d)) (x y : Fin d) : ℤ :=
  if x = y then 4 * (degc G x : ℤ) - Pe G else 2 * adjZ G x y

lemma adjZ_symm (G : SimpleGraph (Fin d)) (x y : Fin d) : adjZ G x y = adjZ G y x := by
  classical
  unfold adjZ; by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have h' : ¬ G.Adj y x := fun h' => h h'.symm
    simp [h, h']

lemma Ad_symm (G : SimpleGraph (Fin d)) (x y : Fin d) : Ad G x y = Ad G y x := by
  unfold Ad
  by_cases h : x = y
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), adjZ_symm]

lemma adjZ_mem (G : SimpleGraph (Fin d)) (x y : Fin d) : adjZ G x y = 0 ∨ adjZ G x y = 1 := by
  classical
  unfold adjZ; split_ifs <;> simp

lemma handshake (G : SimpleGraph (Fin d)) : Pe G = ∑ v, degc G v := by
  classical
  unfold Pe degc
  exact card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)

lemma adj_iff_of_adjZ {G H : SimpleGraph (Fin d)} {x y x' y' : Fin d}
    (h : adjZ G x y = adjZ H x' y') : (G.Adj x y ↔ H.Adj x' y') := by
  classical
  unfold adjZ at h
  split_ifs at h with h1 h2 h2 <;> simp_all

theorem core (G H : SimpleGraph (Fin d)) (hP : 0 < Pe G) (α β : Equiv.Perm (Fin d))
    (hdα : ∀ v, degc G v = degc H (α v)) (hdβ : ∀ v, degc G v = degc H (β v))
    (hPe : Pe G = Pe H) (hrel : ∀ v w, Ad G v w = Ad H (α v) (β w)) :
    ∃ ψ : Equiv.Perm (Fin d), ∀ x y, G.Adj x y ↔ H.Adj (ψ x) (ψ y) := by
  classical
  set D := univ.filter (fun v => Ad G v v = 0 ∨ Ad G v v = 2) with hD
  have memD : ∀ v, v ∈ D ↔ (Ad G v v = 0 ∨ Ad G v v = 2) := by intro v; simp [hD]
  have hdiag : ∀ v, Ad G v v = 4 * (degc G v : ℤ) - Pe G := by intro v; simp [Ad]
  have hdiagH : ∀ v, Ad H v v = 4 * (degc H v : ℤ) - Pe H := by intro v; simp [Ad]
  have hoff : ∀ {K : SimpleGraph (Fin d)} {x y}, x ≠ y → Ad K x y = 2 * adjZ K x y := by
    intro K x y h; simp [Ad, h]
  -- card D ≤ 4
  have hcard : D.card ≤ 4 := by
    have h1 : ∀ v ∈ D, Pe G ≤ 4 * degc G v := by
      intro v hv; rw [memD, hdiag] at hv; omega
    have h2 : D.card * Pe G ≤ 4 * Pe G := by
      calc D.card * Pe G = ∑ v ∈ D, Pe G := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ D, 4 * degc G v := sum_le_sum h1
        _ ≤ ∑ v, 4 * degc G v := sum_le_sum_of_subset (subset_univ _)
        _ = 4 * Pe G := by rw [← mul_sum, handshake]
    exact Nat.le_of_mul_le_mul_right h2 hP
  -- off D, α = β
  have hαβ : ∀ v, v ∉ D → α v = β v := by
    intro v hv; by_contra hne
    apply hv; rw [memD, hrel, hoff hne]
    rcases adjZ_mem H (α v) (β v) with h | h <;> simp [h]
  -- γ
  set γ : Equiv.Perm (Fin d) := α.symm * β with hγdef
  have hβγ : ∀ x, β x = α (γ x) := by intro x; simp [hγdef]
  have hγfix : ∀ x, x ∉ D → γ x = x := by
    intro x hx; rw [hγdef, Equiv.Perm.mul_apply, ← hαβ x hx]; simp
  have hγD : ∀ x, x ∈ D ↔ γ x ∈ D := by
    intro x; constructor
    · intro hx; by_contra hgx
      have := hαβ (γ x) hgx
      rw [← hβγ x] at this
      have := β.injective this
      rw [← this] at hgx; exact hgx hx
    · intro hgx; by_contra hx; rw [hγfix x hx] at hgx; exact hx hgx
  -- F1, F2
  have F1 : ∀ u ∈ D, ∀ z, z ∉ D → adjZ G u z = adjZ H (α u) (α z) := by
    intro u hu z hz
    have hne : u ≠ z := fun h => hz (h ▸ hu)
    have := hrel u z
    rw [← hαβ z hz, hoff hne, hoff (fun h => hne (α.injective h))] at this
    linarith
  have F2 : ∀ u ∈ D, ∀ z, z ∉ D → adjZ G u z = adjZ G (γ u) z := by
    intro u hu z hz
    have hgu : γ u ∈ D := (hγD u).mp hu
    have hne : z ≠ u := fun h => hz (h ▸ hu)
    have hne2 : z ≠ γ u := fun h => hz (h ▸ hgu)
    have := hrel z u
    rw [hβγ u, hoff hne, hoff (fun h => hne2 (α.injective h))] at this
    rw [adjZ_symm G u z, F1 (γ u) hgu z hz, adjZ_symm H]
    linarith
  have F2n : ∀ n : ℕ, ∀ u ∈ D, ∀ z, z ∉ D → adjZ G ((γ ^ n) u) z = adjZ G u z := by
    intro n; induction n with
    | zero => intro u _ z _; simp
    | succ n ih =>
      intro u hu z hz
      have hgu : γ u ∈ D := (hγD u).mp hu
      rw [pow_succ, Equiv.Perm.mul_apply, ih (γ u) hgu z hz, ← F2 u hu z hz]
  -- matrix values on D
  have hval : ∀ u ∈ D, ∀ v ∈ D, Ad G u v = 0 ∨ Ad G u v = 2 := by
    intro u hu v hv
    by_cases h : u = v
    · subst h; exact (memD u).mp hu
    · rw [hoff h]; rcases adjZ_mem G u v with h' | h' <;> simp [h']
  have hvalH : ∀ x ∈ D, ∀ y ∈ D, Ad H (α x) (α y) = 0 ∨ Ad H (α x) (α y) = 2 := by
    intro x hx y hy
    by_cases h : x = y
    · subst h; rw [hdiagH, ← hdα, ← hPe, ← hdiag]; exact (memD x).mp hx
    · rw [hoff (fun h' => h (α.injective h'))]
      rcases adjZ_mem H (α x) (α y) with h' | h' <;> simp [h']
  set c : Bool := decide (Pe G % 4 = 2) with hc
  set M : Fin d → Fin d → Bool := fun u v => decide (Ad G u v = 2) with hM
  have hγsymmD : ∀ x ∈ D, γ.symm x ∈ D := by
    intro x hx; rw [hγD]; simpa using hx
  have hBM : ∀ x ∈ D, ∀ y ∈ D, M x (γ.symm y) = decide (Ad H (α x) (α y) = 2) := by
    intro x hx y hy
    simp only [hM]
    have := hrel x (γ.symm y)
    rw [hβγ, Equiv.apply_symm_apply] at this
    rw [this]
  have hdc : ∀ u ∈ D, (Ad G u u = 2 ↔ Pe G % 4 = 2) := by
    intro u hu; have h := (memD u).mp hu; rw [hdiag] at h ⊢; omega
  have hAA : ∀ u, Ad H (α u) (α u) = Ad G u u := by
    intro u; rw [hdiagH, ← hdα, ← hPe, hdiag]
  obtain ⟨π, hπfix, hπorb, hπ⟩ := finD D hcard c M
    (fun u hu v hv => by simp only [hM, Ad_symm G u v])
    (fun u hu => by simp only [hM, hc]; exact decide_eq_decide.mpr (hdc u hu))
    γ hγD
    (fun u hu v hv => by rw [hBM u hu v hv, hBM v hv u hu, Ad_symm])
    (fun u hu => by
      rw [hBM u hu u hu, hAA, hc]; exact decide_eq_decide.mpr (hdc u hu))
  have hπD : ∀ u ∈ D, π u ∈ D := by
    intro u hu; obtain ⟨n, hn⟩ := hπorb u hu; rw [← hn]
    clear hn; induction n with
    | zero => simpa using hu
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hγD _).mp ih
  refine ⟨α * π, fun x y => ?_⟩
  simp only [Equiv.Perm.mul_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  apply adj_iff_of_adjZ
  have hne' : α (π x) ≠ α (π y) := fun h => hxy (π.injective (α.injective h))
  by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
  · have h1 := hπ x hx y hy
    rw [hBM _ (hπD x hx) _ (hπD y hy)] at h1
    simp only [hM] at h1
    have e1 := hvalH _ (hπD x hx) _ (hπD y hy)
    have e2 := hval x hx y hy
    have hiff := decide_eq_decide.mp h1
    have : Ad H (α (π x)) (α (π y)) = Ad G x y := by
      rcases e1 with h | h <;> rcases e2 with h' | h' <;> omega
    rw [hoff hne', hoff hxy] at this; linarith
  · rw [hπfix y hy, ← F1 _ (hπD x hx) y hy]
    obtain ⟨n, hn⟩ := hπorb x hx
    rw [← hn, F2n n x hx y hy]
  · rw [hπfix x hx, adjZ_symm G, adjZ_symm H, ← F1 _ (hπD y hy) x hx]
    obtain ⟨n, hn⟩ := hπorb y hy
    rw [← hn, F2n n y hy x hx]
  · rw [hπfix x hx, hπfix y hy]
    have := hrel x y
    rw [← hαβ y hy, hoff hxy, hoff (fun h => hxy (α.injective h))] at this
    linarith

end ColCx

end part_CC9

section part_CC10

/-! # Graph lemmas: bad vertices, partners, and the extension over one bad vertex -/

open Finset

namespace ColCx

variable {d : ℕ}

open Classical in
noncomputable def pairsIn (G : SimpleGraph (Fin d)) (T : Finset (Fin d)) : Finset (Fin d × Fin d) :=
  (pairs G ∅).filter (fun p => p.1 ∈ T ∧ p.2 ∈ T)

lemma pairs_gen (G : SimpleGraph (Fin d)) (T : Finset (Fin d)) :
    (pairs G T).card + 2 * ∑ x ∈ T, degc G x = Pe G + (pairsIn G T).card := by
  classical
  have hsplit := card_filter_add_card_filter_not (s := pairs G ∅)
    (fun p : Fin d × Fin d => p.1 ∉ T ∧ p.2 ∉ T)
  rw [← pairs_eq_filter] at hsplit
  set A := (pairs G ∅).filter (fun p => p.1 ∈ T) with hA
  set B := (pairs G ∅).filter (fun p => p.2 ∈ T) with hB
  have hneg : (pairs G ∅).filter (fun p => ¬ (p.1 ∉ T ∧ p.2 ∉ T)) = A ∪ B := by
    ext p; simp only [hA, hB, mem_filter, mem_union]; tauto
  have hint : A ∩ B = pairsIn G T := by
    ext p; simp only [hA, hB, pairsIn, mem_inter, mem_filter]; tauto
  have hAc : A.card = ∑ x ∈ T, degc G x := by
    refine (card_eq_sum_card_fiberwise (f := Prod.fst) (t := T) ?_).trans ?_
    · intro p hp; exact (mem_filter.mp hp).2
    apply sum_congr rfl; intro x hx
    unfold degc; congr 1; ext p; simp only [hA, mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hx⟩, h2⟩
  have hBc : B.card = ∑ x ∈ T, degc G x := by
    refine (card_eq_sum_card_fiberwise (f := Prod.snd) (t := T) ?_).trans ?_
    · intro p hp; exact (mem_filter.mp hp).2
    apply sum_congr rfl; intro x hx
    rw [← card_pairs_snd G x]; congr 1; ext p; simp only [hB, mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hx⟩, h2⟩
  have hu := card_union_add_card_inter A B
  rw [hneg] at hsplit; rw [hint] at hu
  unfold Pe; omega

lemma pairs_even (G : SimpleGraph (Fin d)) (T : Finset (Fin d)) : Even (pairs G T).card := by
  classical
  set L := (pairs G T).filter (fun p => p.1 < p.2)
  set R := (pairs G T).filter (fun p => ¬ p.1 < p.2)
  have hRL : R.card = L.card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro p hp
      simp only [R, L, pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨⟨hp.1.1.symm, hp.1.2.2, hp.1.2.1⟩, ?_⟩
      have := G.ne_of_adj hp.1.1
      rcases lt_or_gt_of_ne this with h | h
      · exact absurd h hp.2
      · exact h
    · intro p hp
      simp only [R, L, pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      exact ⟨⟨hp.1.1.symm, hp.1.2.2, hp.1.2.1⟩, not_lt.mpr hp.2.le⟩
    · intro p _; simp
    · intro p _; simp
  have := card_filter_add_card_filter_not (s := pairs G T) (fun p : Fin d × Fin d => p.1 < p.2)
  have h2 : R.card + L.card = (pairs G T).card := by rw [add_comm]; exact this
  exact ⟨L.card, by omega⟩

lemma pairsIn_pair_le (G : SimpleGraph (Fin d)) (v w : Fin d) : (pairsIn G {v, w}).card ≤ 2 := by
  classical
  calc (pairsIn G {v, w}).card ≤ ({(v, w), (w, v)} : Finset _).card := by
        apply card_le_card; intro p hp
        simp only [pairsIn, pairs, mem_filter, mem_univ, true_and, mem_insert,
          mem_singleton] at hp
        obtain ⟨⟨hadj, -⟩, h1, h2⟩ := hp
        have hne := G.ne_of_adj hadj
        simp only [mem_insert, mem_singleton, Prod.ext_iff]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hne
    _ ≤ 2 := card_le_two

lemma pairsIn_single (G : SimpleGraph (Fin d)) (v : Fin d) : (pairsIn G {v}).card = 0 := by
  classical
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro p hp
  simp only [pairsIn, pairs, mem_filter, mem_univ, true_and, mem_singleton] at hp
  exact G.ne_of_adj hp.1.1 (hp.2.1.trans hp.2.2.symm)

lemma pairsIn_triple_le (G : SimpleGraph (Fin d)) (v w c : Fin d) :
    (pairsIn G {v, w, c}).card ≤ (pairsIn G {v, w}).card + 4 := by
  classical
  have hsub : pairsIn G {v, w, c} ⊆ pairsIn G {v, w} ∪ ({(c, v), (v, c), (c, w), (w, c)} : Finset _) := by
    intro p hp
    simp only [pairsIn, mem_filter, mem_insert, mem_singleton] at hp
    obtain ⟨hp0, h1, h2⟩ := hp
    have hne : p.1 ≠ p.2 := G.ne_of_adj (by simp [pairs] at hp0; exact hp0)
    rw [mem_union]
    by_cases hA : (p.1 = v ∨ p.1 = w) ∧ (p.2 = v ∨ p.2 = w)
    · left; simp only [pairsIn, mem_filter, mem_insert, mem_singleton]; exact ⟨hp0, hA⟩
    · right
      obtain ⟨p1, p2⟩ := p
      simp only at h1 h2 hA hne
      simp only [mem_insert, mem_singleton, Prod.mk.injEq]
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> subst_vars <;> tauto
  calc (pairsIn G {v, w, c}).card ≤ _ := card_le_card hsub
    _ ≤ (pairsIn G {v, w}).card + ({(c, v), (v, c), (c, w), (w, c)} : Finset _).card :=
        card_union_le _ _
    _ ≤ (pairsIn G {v, w}).card + 4 := by
        have : ({(c, v), (v, c), (c, w), (w, c)} : Finset (Fin d × Fin d)).card ≤ 4 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
            (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
        omega

/-- With exactly one bad vertex `c`, no two good vertices are partners. -/
lemma pairs_vw_pos (G : SimpleGraph (Fin d)) {v w c : Fin d} (hvw : v ≠ w) (hvc : v ≠ c)
    (hwc : w ≠ c) (hv : 4 ≤ (pairs G {v}).card) (hw : 4 ≤ (pairs G {w}).card)
    (hc : (pairs G {c}).card ≤ 3) : 0 < (pairs G {v, w}).card := by
  classical
  by_contra h0; push Not at h0
  have g1 := pairs_gen G {v}; have g2 := pairs_gen G {w}; have g3 := pairs_gen G {c}
  have g4 := pairs_gen G {v, w}; have g5 := pairs_gen G {v, w, c}
  rw [sum_singleton, pairsIn_single] at g1 g2 g3
  rw [sum_pair hvw] at g4
  rw [sum_insert (by simp [hvw, hvc]), sum_pair hwc] at g5
  have i2 := pairsIn_pair_le G v w
  have i3 := pairsIn_triple_le G v w c
  omega

/-- Two bad vertices force at most three edges. -/
lemma two_bad (G : SimpleGraph (Fin d)) {u v : Fin d} (huv : u ≠ v)
    (hu : (pairs G {u}).card ≤ 3) (hv : (pairs G {v}).card ≤ 3) : Pe G ≤ 6 := by
  classical
  have g1 := pairs_gen G {u}; have g2 := pairs_gen G {v}; have g4 := pairs_gen G {u, v}
  rw [sum_singleton, pairsIn_single] at g1 g2
  rw [sum_pair huv] at g4
  have i2 := pairsIn_pair_le G u v
  obtain ⟨a, ha⟩ := pairs_even G {u}; obtain ⟨b, hb⟩ := pairs_even G {v}
  omega

lemma edge_touches (G : SimpleGraph (Fin d)) {T : Finset (Fin d)} (h : (pairs G T).card = 0)
    {i j : Fin d} (hij : G.Adj i j) : i ∈ T ∨ j ∈ T := by
  classical
  by_contra hn; push Not at hn
  have : (i, j) ∈ pairs G T := by simp [pairs, hij, hn.1, hn.2]
  rw [card_eq_zero] at h; rw [h] at this; simp at this

lemma two_of {a b x y v : Fin d} (hav : a ≠ v) (hbv : b ≠ v) (hxy : x ≠ y) (hab : a ≠ b)
    (t1 : (a = v ∨ a = x) ∨ (b = v ∨ b = x)) (t2 : (a = v ∨ a = y) ∨ (b = v ∨ b = y)) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  rw [← Fin.val_ne_iff] at hav hbv hxy hab
  simp only [Fin.ext_iff] at t1 t2 ⊢
  omega

/-- A good vertex has at most one partner. -/
lemma partner_unique (G : SimpleGraph (Fin d)) {v x y : Fin d} (hv : GoodV G v) (hxy : x ≠ y)
    (hx : (pairs G {v, x}).card = 0) (hy : (pairs G {v, y}).card = 0) : False := by
  obtain ⟨a, b, c, e, hab, hce, hav, hbv, hcv, hev, hdiff⟩ := hv
  have t1 := edge_touches G hx hab; have t2 := edge_touches G hy hab
  have t3 := edge_touches G hx hce; have t4 := edge_touches G hy hce
  simp only [mem_insert, mem_singleton] at t1 t2 t3 t4
  have h1 := two_of hav hbv hxy (G.ne_of_adj hab) t1 t2
  have h2 := two_of hcv hev hxy (G.ne_of_adj hce) t3 t4
  apply hdiff
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

end ColCx

end part_CC10

section part_CC11

/-! # The side argument: singletons go to singletons (after a complement) -/

open Finset

namespace ColCx

variable {d : ℕ}

lemma compl_bij {G H : SimpleGraph (Fin d)} {f : Finset (Fin d) → Finset (Fin d)}
    (hf : Set.BijOn f (vertexSet G) (vertexSet H)) :
    Set.BijOn (fun S => (f S)ᶜ) (vertexSet G) (vertexSet H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    show IsFace H {(f S)ᶜ}
    rw [isFace_singleton_compl]; exact hf.mapsTo hS
  · intro S hS T hT h
    exact hf.injOn hS hT (compl_injective h)
  · intro T hT
    have hT' : Tᶜ ∈ vertexSet H := by
      show IsFace H {Tᶜ}; rw [isFace_singleton_compl]; exact hT
    obtain ⟨S, hS, hST⟩ := hf.surjOn hT'
    exact ⟨S, hS, by simp only [hST, compl_compl]⟩

lemma compl_face {G H : SimpleGraph (Fin d)} {f : Finset (Fin d) → Finset (Fin d)}
    (hface : ∀ C : Finset (Finset (Fin d)), (↑C : Set (Finset (Fin d))) ⊆ vertexSet G →
      (IsFace G C ↔ IsFace H (C.image f))) :
    ∀ C : Finset (Finset (Fin d)), (↑C : Set (Finset (Fin d))) ⊆ vertexSet G →
      (IsFace G C ↔ IsFace H (C.image (fun S => (f S)ᶜ))) := by
  classical
  intro C hC
  rw [hface C hC, isFace_compl H (C.image f), image_image]; rfl

lemma not_face_two_single (G : SimpleGraph (Fin d)) {a b : Fin d} (hab : a ≠ b) :
    ¬ IsFace G {{a}, {b}} := by
  rintro ⟨-, hch, -⟩
  have hne : ({a} : Finset (Fin d)) ≠ {b} := by simpa using hab
  have := hch (by simp) (by simp) hne
  simp only [singleton_subset_iff, mem_singleton] at this
  rcases this with h | h
  · exact hab h
  · exact hab h.symm

lemma not_face_two_erase (G : SimpleGraph (Fin d)) {a b : Fin d} (hab : a ≠ b) :
    ¬ IsFace G {univ.erase a, univ.erase b} := by
  rintro ⟨-, hch, -⟩
  have hne : univ.erase a ≠ univ.erase b := by
    intro h; have : b ∈ univ.erase a := by simp [Ne.symm hab]
    rw [h] at this; simp at this
  have := hch (by simp) (by simp) hne
  rcases this with h | h
  · have : b ∈ univ.erase a := by simp [Ne.symm hab]
    have := h this; simp at this
  · have : a ∈ univ.erase b := by simp [hab]
    have := h this; simp at this

lemma face_mix (G : SimpleGraph (Fin d)) {v w : Fin d} (hvw : v ≠ w)
    (hp : 0 < (pairs G {v, w}).card) : IsFace G {{v}, univ.erase w} := by
  obtain ⟨⟨i, j⟩, hij⟩ := card_pos.mp hp
  simp only [pairs, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hij
  obtain ⟨hadj, ⟨hiv, hiw⟩, ⟨hjv, hjw⟩⟩ := hij
  refine ⟨?_, ?_, i, j, hadj, ?_⟩
  · intro S hS; simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl
    · refine ⟨singleton_nonempty _, fun h => ?_⟩
      have : w ∈ ({v} : Finset (Fin d)) := h ▸ mem_univ w
      exact hvw (mem_singleton.mp this).symm
    · refine ⟨⟨v, by simp [hvw]⟩, fun h => ?_⟩
      have : w ∈ univ.erase w := by rw [h]; exact mem_univ w
      simp at this
  · intro x hx y hy hne
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · left; simp [hvw]
    · right; simp [hvw]
    · exact absurd rfl hne
  · intro S hS; simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl
    · simp [hiv, hjv]
    · simp [hiw, hjw]

lemma card_erase_univ (v : Fin d) : (univ.erase v).card = d - 1 := by
  rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

/-- Within the high set, faces join a singleton to a co-singleton. -/
lemma opposite (H : SimpleGraph (Fin d)) (hd : 5 ≤ d) {S T : Finset (Fin d)}
    (hS : S ∈ HiSet H) (hT : T ∈ HiSet H) (hST : S ≠ T) (hF : IsFace H {S, T}) :
    (S.card = 1 ↔ T.card ≠ 1) := by
  obtain ⟨a, -, ha⟩ := (mem_HiSet H hd S).mp hS
  obtain ⟨b, -, hb⟩ := (mem_HiSet H hd T).mp hT
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd hF (not_face_two_single H (fun h => hST (by rw [h])))
  · rw [card_erase_univ]; simp; omega
  · rw [card_erase_univ]; simp; omega
  · exact absurd hF (not_face_two_erase H (fun h => hST (by rw [h])))

open Classical in
noncomputable def badSet (G : SimpleGraph (Fin d)) : Finset (Fin d) :=
  univ.filter (fun x => ¬ GoodV G x)

lemma bad_le3 {G : SimpleGraph (Fin d)} {x : Fin d} (h : ¬ GoodV G x) :
    (pairs G {x}).card ≤ 3 := by
  rw [goodV_iff] at h; omega

/-- A common good "neighbour" in the high set. -/
lemma exists_mid (G : SimpleGraph (Fin d)) (hd : 5 ≤ d) (hB : (badSet G).card ≤ 1)
    {v w : Fin d} (hv : GoodV G v) (hw : GoodV G w) :
    ∃ u, GoodV G u ∧ u ≠ v ∧ u ≠ w ∧ 0 < (pairs G {v, u}).card ∧ 0 < (pairs G {w, u}).card := by
  classical
  by_contra hno
  push Not at hno
  set Pv := univ.filter (fun x => x ≠ v ∧ (pairs G {v, x}).card = 0)
  set Pw := univ.filter (fun x => x ≠ w ∧ (pairs G {w, x}).card = 0)
  have hcov : (univ : Finset (Fin d)) ⊆ {v, w} ∪ Pv ∪ Pw ∪ badSet G := by
    intro u _
    simp only [mem_union, mem_insert, mem_singleton, Pv, Pw, badSet, mem_filter, mem_univ,
      true_and]
    by_cases hu : GoodV G u
    · by_cases huv : u = v
      · tauto
      by_cases huw : u = w
      · tauto
      have := hno u hu huv huw
      by_cases h1 : 0 < (pairs G {v, u}).card
      · have := this h1; omega
      · left; left; right; exact ⟨huv, by omega⟩
    · right; exact hu
  have hc := card_le_card hcov
  rw [card_univ, Fintype.card_fin] at hc
  have u1 := card_union_le ({v, w} ∪ Pv ∪ Pw) (badSet G)
  have u2 := card_union_le ({v, w} ∪ Pv) Pw
  have u3 := card_union_le ({v, w} : Finset (Fin d)) Pv
  have h2 : ({v, w} : Finset (Fin d)).card ≤ 2 := card_le_two
  rcases Nat.lt_or_ge (badSet G).card 1 with h0 | h1
  · -- no bad vertex: partners are unique
    have hP : ∀ (y : Fin d) (hy : GoodV G y), (univ.filter
        (fun x => x ≠ y ∧ (pairs G {y, x}).card = 0)).card ≤ 1 := by
      intro y hy
      rw [card_le_one]; intro x hx z hz
      simp only [mem_filter, mem_univ, true_and] at hx hz
      by_contra hxz; exact partner_unique G hy hxz hx.2 hz.2
    have e1 : Pv.card ≤ 1 := hP v hv
    have e2 : Pw.card ≤ 1 := hP w hw
    omega
  · obtain ⟨c, hc1⟩ := card_eq_one.mp (le_antisymm hB h1)
    have hcb : ¬ GoodV G c := by
      have : c ∈ badSet G := by rw [hc1]; exact mem_singleton_self c
      simpa [badSet] using this
    have hsub : ∀ (y : Fin d) (hy : GoodV G y), univ.filter
        (fun x => x ≠ y ∧ (pairs G {y, x}).card = 0) ⊆ badSet G := by
      intro y hy x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      simp only [badSet, mem_filter, mem_univ, true_and]
      intro hxg
      have hyc : y ≠ c := fun h => hcb (h ▸ hy)
      have hxc : x ≠ c := fun h => hcb (h ▸ hxg)
      have := pairs_vw_pos G (Ne.symm hx.1) hyc hxc ((goodV_iff G y).mp hy)
        ((goodV_iff G x).mp hxg) (bad_le3 hcb)
      omega
    have hU : Pv ∪ Pw ∪ badSet G ⊆ badSet G := by
      intro x hx; simp only [mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact hsub v hv hx
      · exact hsub w hw hx
      · exact hx
    have hcov2 : (univ : Finset (Fin d)) ⊆ {v, w} ∪ badSet G := by
      intro u hu; have := hcov hu
      simp only [mem_union] at this ⊢
      rcases this with ((h | h) | h) | h
      · left; exact h
      · right; exact hU (by simp [h])
      · right; exact hU (by simp [h])
      · right; exact h
    have := (card_le_card hcov2).trans (card_union_le _ _)
    rw [card_univ, Fintype.card_fin] at this
    omega

def SidePres (G H : SimpleGraph (Fin d)) (f : Finset (Fin d) → Finset (Fin d)) : Prop :=
  ∀ v, GoodV G v → (∃ a, GoodV H a ∧ f {v} = {a}) ∧ (∃ b, GoodV H b ∧ f (univ.erase v) = univ.erase b)

lemma good_single_mem {G : SimpleGraph (Fin d)} (hd : 5 ≤ d) {v : Fin d} (hv : GoodV G v) : {v} ∈ HiSet G :=
  (mem_HiSet G hd _).mpr ⟨v, hv, Or.inl rfl⟩

lemma good_erase_mem {G : SimpleGraph (Fin d)} (hd : 5 ≤ d) {v : Fin d} (hv : GoodV G v) : univ.erase v ∈ HiSet G :=
  (mem_HiSet G hd _).mpr ⟨v, hv, Or.inr rfl⟩

lemma hi_vertex {G : SimpleGraph (Fin d)} {S : Finset (Fin d)} (hS : S ∈ HiSet G) : S ∈ vertexSet G := by
  classical
  simp only [HiSet, mem_filter, mem_univ, true_and] at hS; exact hS.1

section side
variable {G H : SimpleGraph (Fin d)} {f : Finset (Fin d) → Finset (Fin d)}
  (hf : Set.BijOn f (vertexSet G) (vertexSet H))
  (hface : ∀ C : Finset (Finset (Fin d)), (↑C : Set (Finset (Fin d))) ⊆ vertexSet G →
      (IsFace G C ↔ IsFace H (C.image f)))
include hf hface

lemma mix_opp (hd : 5 ≤ d) {v u : Fin d} (hv : GoodV G v) (hu : GoodV G u) (hvu : v ≠ u)
    (hp : 0 < (pairs G {v, u}).card) :
    ((f {v}).card = 1 ↔ (f (univ.erase u)).card ≠ 1) := by
  classical
  have hS := good_single_mem hd hv
  have hT := good_erase_mem hd hu
  have hSv := hi_vertex hS; have hTv := hi_vertex hT
  have hne : ({v} : Finset (Fin d)) ≠ univ.erase u := by
    intro h; have := congrArg card h; rw [card_singleton, card_erase_univ] at this; omega
  have hF := (hface {{v}, univ.erase u} (by
    intro x hx; simp only [coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption)).mp (face_mix G hvu hp)
  rw [image_insert, image_singleton] at hF
  exact opposite H hd ((HiSet_inv hf hface hd hSv).mp hS) ((HiSet_inv hf hface hd hTv).mp hT)
    (fun h => hne (hf.injOn hSv hTv h)) hF

lemma sidePres_of (hd : 5 ≤ d) (hB : (badSet G).card ≤ 1) {v0 : Fin d} (hv0 : GoodV G v0)
    (h0 : (f {v0}).card = 1) : SidePres G H f := by
  have hsing : ∀ v, GoodV G v → (f {v}).card = 1 := by
    intro v hv
    obtain ⟨u, hu, huv, huw, h1, h2⟩ := exists_mid G hd hB hv0 hv
    have e1 := mix_opp hf hface hd hv0 hu (Ne.symm huv) h1
    have e2 := mix_opp hf hface hd hv hu (Ne.symm huw) h2
    tauto
  intro v hv
  constructor
  · obtain ⟨a, ha, h⟩ := (mem_HiSet H hd _).mp ((HiSet_inv hf hface hd
      (hi_vertex (good_single_mem hd hv))).mp (good_single_mem hd hv))
    refine ⟨a, ha, ?_⟩
    rcases h with h | h
    · exact h
    · have := hsing v hv; rw [h, card_erase_univ] at this; omega
  · obtain ⟨u, hu, huv, -, h1, -⟩ := exists_mid G hd hB hv hv
    obtain ⟨u2, hu2, -, -, -, -⟩ := exists_mid G hd hB hv hv
    have hpu : 0 < (pairs G {u, v}).card := by rw [pair_comm]; exact h1
    have e := mix_opp hf hface hd hu hv huv hpu
    have hn : (f (univ.erase v)).card ≠ 1 := by have := hsing u hu; tauto
    obtain ⟨b, hb, h⟩ := (mem_HiSet H hd _).mp ((HiSet_inv hf hface hd
      (hi_vertex (good_erase_mem hd hv))).mp (good_erase_mem hd hv))
    refine ⟨b, hb, ?_⟩
    rcases h with h | h
    · rw [h, card_singleton] at hn; exact absurd rfl hn
    · exact h

end side

/-- One of `f`, `compl ∘ f` preserves the two sides. -/
lemma side_or (hd : 5 ≤ d) {G H : SimpleGraph (Fin d)} {f : Finset (Fin d) → Finset (Fin d)}
    (hf : Set.BijOn f (vertexSet G) (vertexSet H))
    (hface : ∀ C : Finset (Finset (Fin d)), (↑C : Set (Finset (Fin d))) ⊆ vertexSet G →
      (IsFace G C ↔ IsFace H (C.image f)))
    (hB : (badSet G).card ≤ 1) {v0 : Fin d} (hv0 : GoodV G v0) :
    ∃ g : Finset (Fin d) → Finset (Fin d), Set.BijOn g (vertexSet G) (vertexSet H) ∧
      (∀ C : Finset (Finset (Fin d)), (↑C : Set (Finset (Fin d))) ⊆ vertexSet G →
        (IsFace G C ↔ IsFace H (C.image g))) ∧ SidePres G H g := by
  by_cases h0 : (f {v0}).card = 1
  · exact ⟨f, hf, hface, sidePres_of hf hface hd hB hv0 h0⟩
  · refine ⟨_, compl_bij hf, compl_face hface, sidePres_of (compl_bij hf) (compl_face hface) hd hB
      hv0 ?_⟩
    obtain ⟨a, -, h⟩ := (mem_HiSet H hd _).mp ((HiSet_inv hf hface hd
      (hi_vertex (good_single_mem hd hv0))).mp (good_single_mem hd hv0))
    rcases h with h | h
    · rw [h, card_singleton] at h0; exact absurd rfl h0
    · show (f {v0})ᶜ.card = 1
      rw [h, ← compl_singleton, compl_compl, card_singleton]

end ColCx

end part_CC11

section part_CC12

/-! # Assembly: from a side-preserving complex isomorphism to the matrix relation -/

open Finset

namespace ColCx

variable {d : ℕ}

open Classical in
noncomputable def qv (G : SimpleGraph (Fin d)) (x y : Fin d) : ℕ :=
  if x = y then 0 else (pairs G {x, y}).card

lemma Ad_formula (G : SimpleGraph (Fin d)) (x y : Fin d) :
    Ad G x y = (qv G x y : ℤ) + 2 * degc G x + 2 * degc G y - Pe G := by
  classical
  unfold Ad qv adjZ Pe
  by_cases h : x = y
  · subst h; simp; ring
  · have := pairs_two G h
    simp only [h, if_false]
    split_ifs at this ⊢ <;> push_cast <;> omega

open Classical in
lemma degc_eq (G : SimpleGraph (Fin d)) (x : Fin d) :
    degc G x = (univ.filter (fun y => G.Adj x y)).card := by
  classical
  unfold degc
  apply card_nbij' (fun p => p.2) (fun y => (x, y))
  · intro p hp
    simp only [pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      notMem_empty, not_false_eq_true, and_true] at hp ⊢
    rw [← hp.2]; exact hp.1
  · intro y hy
    simp only [pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      notMem_empty, not_false_eq_true, and_true] at hy ⊢
    exact hy
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq] at hp
    exact Prod.ext hp.2.symm rfl
  · intro y _; rfl

lemma rowsum (G : SimpleGraph (Fin d)) (x : Fin d) :
    ∑ y, Ad G x y = 6 * (degc G x : ℤ) - Pe G := by
  classical
  have hsplit : ∀ y, Ad G x y = 2 * adjZ G x y + (if x = y then 4 * (degc G x : ℤ) - Pe G else 0) := by
    intro y; unfold Ad adjZ
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  rw [sum_congr rfl (fun y _ => hsplit y), sum_add_distrib, ← mul_sum, sum_ite_eq]
  simp only [mem_univ, if_true]
  have : ∑ y, adjZ G x y = (degc G x : ℤ) := by
    unfold adjZ; rw [sum_boole, degc_eq]
  rw [this]; ring

lemma colsum (G : SimpleGraph (Fin d)) (w : Fin d) :
    ∑ v, Ad G v w = 6 * (degc G w : ℤ) - Pe G := by
  rw [← rowsum G w]; exact sum_congr rfl (fun v _ => Ad_symm G v w)

/-- Extension over one exceptional vertex `c`. -/
lemma ext_one (G H : SimpleGraph (Fin d)) (α β : Equiv.Perm (Fin d)) (c : Fin d) (hc : α c = β c)
    (hPe : Pe G = Pe H) (hdα : ∀ v, v ≠ c → degc G v = degc H (α v))
    (hdβ : ∀ v, v ≠ c → degc G v = degc H (β v))
    (hrel : ∀ v, v ≠ c → ∀ w, w ≠ c → Ad G v w = Ad H (α v) (β w)) :
    (∀ v, degc G v = degc H (α v)) ∧ (∀ v, degc G v = degc H (β v)) ∧
      ∀ v w, Ad G v w = Ad H (α v) (β w) := by
  have degs : ∀ γ : Equiv.Perm (Fin d), (∀ v, v ≠ c → degc G v = degc H (γ v)) →
      ∀ v, degc G v = degc H (γ v) := by
    intro γ hγ v
    by_cases hv : v = c
    · subst hv
      have h1 := handshake G; have h2 := handshake H
      rw [← Equiv.sum_comp γ] at h2
      rw [← add_sum_erase _ _ (mem_univ v)] at h1 h2
      have : ∑ x ∈ univ.erase v, degc G x = ∑ x ∈ univ.erase v, degc H (γ x) :=
        sum_congr rfl (fun x hx => hγ x (ne_of_mem_erase hx))
      omega
    · exact hγ v hv
  have dA := degs α hdα; have dB := degs β hdβ
  refine ⟨dA, dB, ?_⟩
  have hPe' : (Pe G : ℤ) = Pe H := by exact_mod_cast hPe
  have rows : ∀ v, v ≠ c → Ad G v c = Ad H (α v) (β c) := by
    intro v hv
    have h1 := rowsum G v; have h2 := rowsum H (α v)
    rw [← Equiv.sum_comp β] at h2
    rw [← add_sum_erase _ _ (mem_univ c)] at h1 h2
    have : ∑ x ∈ univ.erase c, Ad G v x = ∑ x ∈ univ.erase c, Ad H (α v) (β x) :=
      sum_congr rfl (fun x hx => hrel v hv x (ne_of_mem_erase hx))
    have := dA v; push_cast at this ⊢
    have e : (degc G v : ℤ) = degc H (α v) := by exact_mod_cast dA v
    linarith
  have cols : ∀ w, w ≠ c → Ad G c w = Ad H (α c) (β w) := by
    intro w hw
    have h1 := colsum G w; have h2 := colsum H (β w)
    rw [← Equiv.sum_comp α] at h2
    rw [← add_sum_erase _ _ (mem_univ c)] at h1 h2
    have : ∑ x ∈ univ.erase c, Ad G x w = ∑ x ∈ univ.erase c, Ad H (α x) (β w) :=
      sum_congr rfl (fun x hx => hrel x (ne_of_mem_erase hx) w hw)
    have e : (degc G w : ℤ) = degc H (β w) := by exact_mod_cast dB w
    linarith
  intro v w
  by_cases hv : v = c <;> by_cases hw : w = c
  · rw [hv, hw, ← hc]; unfold Ad; simp only [if_true]
    have e : (degc G c : ℤ) = degc H (α c) := by exact_mod_cast dA c
    rw [e, hPe']
  · subst hv; exact cols w hw
  · subst hw; exact rows v hv
  · exact hrel v hv w hw

lemma erase_univ_inj {v w : Fin d} (h : univ.erase v = univ.erase w) : v = w := by
  by_contra hne
  have : v ∈ univ.erase w := by simp [hne]
  rw [← h] at this; simp at this

lemma good_of_not_bad {K : SimpleGraph (Fin d)} {x : Fin d} (h : x ∉ badSet K) : GoodV K x := by
  classical
  simp only [badSet, mem_filter, mem_univ, true_and, not_not] at h; exact h

lemma bad_of_mem {K : SimpleGraph (Fin d)} {x : Fin d} (h : x ∈ badSet K) : ¬ GoodV K x := by
  classical
  simp only [badSet, mem_filter, mem_univ, true_and] at h; exact h

section assemble
variable (hd : 5 ≤ d) {G H : SimpleGraph (Fin d)} {f : Finset (Fin d) → Finset (Fin d)}
  (hf : Set.BijOn f (vertexSet G) (vertexSet H))
  (hface : ∀ C : Finset (Finset (Fin d)), (↑C : Set (Finset (Fin d))) ⊆ vertexSet G →
      (IsFace G C ↔ IsFace H (C.image f)))
  {a b : Fin d → Fin d}
  (hab : ∀ v, GoodV G v → (GoodV H (a v) ∧ f {v} = {a v}) ∧
    (GoodV H (b v) ∧ f (univ.erase v) = univ.erase (b v)))
include hd hf hface

lemma Pe_eq : Pe G = Pe H := by
  have h1 := F0 hd G; have h2 := F0 hd H
  have := Fcount_inv hf hface (X := ∅) (by simp)
  rw [image_empty] at this
  unfold Pe
  exact Nat.eq_of_mul_eq_mul_left (K0_pos hd) (by rw [← h1, ← h2, this])

lemma preimage_hi {T : Finset (Fin d)} (hT : T ∈ HiSet H) :
    ∃ v, GoodV G v ∧ (f {v} = T ∨ f (univ.erase v) = T) := by
  obtain ⟨S, hS, rfl⟩ := hf.surjOn (hi_vertex hT)
  have hS' := (HiSet_inv hf hface hd hS).mpr hT
  obtain ⟨v, hv, h | h⟩ := (mem_HiSet G hd S).mp hS'
  · exact ⟨v, hv, Or.inl (by rw [h])⟩
  · exact ⟨v, hv, Or.inr (by rw [h])⟩

include hab

lemma p1_a {v : Fin d} (hv : GoodV G v) : (pairs G {v}).card = (pairs H {a v}).card := by
  have h1 := F1 hd G v; have h2 := F1 hd H (a v)
  have := Fcount_inv hf hface (X := {{v}}) (by simpa using hi_vertex (good_single_mem hd hv))
  rw [image_singleton, (hab v hv).1.2] at this
  exact Nat.eq_of_mul_eq_mul_left (K1_pos hd) (by rw [← h1, ← h2, this])

lemma p1_b {v : Fin d} (hv : GoodV G v) : (pairs G {v}).card = (pairs H {b v}).card := by
  have h1 := F1c hd G v; have h2 := F1c hd H (b v)
  have := Fcount_inv hf hface (X := {univ.erase v}) (by simpa using hi_vertex (good_erase_mem hd hv))
  rw [image_singleton, (hab v hv).2.2] at this
  exact Nat.eq_of_mul_eq_mul_left (K1c_pos hd) (by rw [← h1, ← h2, this])

lemma deg_a {v : Fin d} (hv : GoodV G v) : degc G v = degc H (a v) := by
  have := p1_a hd hf hface hab hv; have e := Pe_eq hd hf hface
  have := pairs_one G v; have := pairs_one H (a v); unfold Pe at e; omega

lemma deg_b {v : Fin d} (hv : GoodV G v) : degc G v = degc H (b v) := by
  have := p1_b hd hf hface hab hv; have e := Pe_eq hd hf hface
  have := pairs_one G v; have := pairs_one H (b v); unfold Pe at e; omega

lemma q_rel {v w : Fin d} (hv : GoodV G v) (hw : GoodV G w) : qv G v w = qv H (a v) (b w) := by
  classical
  have hX : (↑({{v}, univ.erase w} : Finset (Finset (Fin d))) : Set (Finset (Fin d))) ⊆
      vertexSet G := by
    intro x hx; simp only [coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hi_vertex (good_single_mem hd hv)
    · exact hi_vertex (good_erase_mem hd hw)
  have := Fcount_inv hf hface hX
  rw [image_insert, image_singleton, (hab v hv).1.2, (hab w hw).2.2] at this
  have K := K2_pos hd
  unfold qv
  by_cases hvw : v = w
  · subst hvw
    rw [F2d G (by omega) v] at this
    rw [if_pos rfl]
    by_cases h' : a v = b v
    · rw [if_pos h']
    · rw [if_neg h']
      have h2 := F2 hd H h'; rw [← this] at h2
      exact ((Nat.mul_eq_zero.mp h2.symm).resolve_left (by omega)).symm
  · rw [if_neg hvw]
    have h1 := F2 hd G hvw
    by_cases h' : a v = b w
    · rw [if_pos h']; rw [h', F2d H (by omega)] at this
      rw [this] at h1
      exact (Nat.mul_eq_zero.mp h1.symm).resolve_left (by omega)
    · rw [if_neg h']
      have h2 := F2 hd H h'
      exact Nat.eq_of_mul_eq_mul_left K (by rw [← h1, ← h2, this])

lemma rel_good {v w : Fin d} (hv : GoodV G v) (hw : GoodV G w) :
    Ad G v w = Ad H (a v) (b w) := by
  rw [Ad_formula, Ad_formula, q_rel hd hf hface hab hv hw, deg_a hd hf hface hab hv,
    deg_b hd hf hface hab hw, Pe_eq hd hf hface]

lemma a_inj {v w : Fin d} (hv : GoodV G v) (hw : GoodV G w) (h : a v = a w) : v = w := by
  have : f {v} = f {w} := by rw [(hab v hv).1.2, (hab w hw).1.2, h]
  have := hf.injOn (hi_vertex (good_single_mem hd hv)) (hi_vertex (good_single_mem hd hw)) this
  exact singleton_injective this

lemma b_inj {v w : Fin d} (hv : GoodV G v) (hw : GoodV G w) (h : b v = b w) : v = w := by
  have : f (univ.erase v) = f (univ.erase w) := by rw [(hab v hv).2.2, (hab w hw).2.2, h]
  exact erase_univ_inj (hf.injOn (hi_vertex (good_erase_mem hd hv))
    (hi_vertex (good_erase_mem hd hw)) this)

lemma a_surj {y : Fin d} (hy : GoodV H y) : ∃ v, GoodV G v ∧ a v = y := by
  obtain ⟨v, hv, h | h⟩ := preimage_hi hd hf hface (good_single_mem hd hy)
  · rw [(hab v hv).1.2] at h; exact ⟨v, hv, singleton_injective h⟩
  · rw [(hab v hv).2.2] at h
    have := congrArg card h; rw [card_erase_univ, card_singleton] at this; omega

lemma b_surj {y : Fin d} (hy : GoodV H y) : ∃ v, GoodV G v ∧ b v = y := by
  obtain ⟨v, hv, h | h⟩ := preimage_hi hd hf hface (good_erase_mem hd hy)
  · rw [(hab v hv).1.2] at h
    have := congrArg card h; rw [card_erase_univ, card_singleton] at this; omega
  · rw [(hab v hv).2.2] at h; exact ⟨v, hv, erase_univ_inj h⟩

lemma bad_card_eq : (badSet G).card = (badSet H).card := by
  classical
  have hg : (univ.filter (fun x => GoodV G x)).card = (univ.filter (fun x => GoodV H x)).card := by
    apply card_nbij' a (fun y => if h : ∃ v, GoodV G v ∧ a v = y then h.choose else y)
    · intro v hv; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact (hab v hv).1.1
    · intro y hy; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      have h := a_surj hd hf hface hab hy
      rw [dif_pos h]; exact h.choose_spec.1
    · intro v hv; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
      have h : ∃ w, GoodV G w ∧ a w = a v := ⟨v, hv, rfl⟩
      simp only [dif_pos h]
      exact a_inj hd hf hface hab h.choose_spec.1 hv h.choose_spec.2
    · intro y hy; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
      have h := a_surj hd hf hface hab hy
      simp only [dif_pos h]; exact h.choose_spec.2
  have e1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun x => GoodV G x)
  have e2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun x => GoodV H x)
  unfold badSet
  omega

/-- The case of at most one bad vertex. -/
theorem iso_of_side (hB : (badSet G).card ≤ 1) :
    ∃ ψ : Equiv.Perm (Fin d), ∀ x y, G.Adj x y ↔ H.Adj (ψ x) (ψ y) := by
  classical
  have hBH := bad_card_eq hd hf hface hab
  have hPe := Pe_eq hd hf hface
  have hP : 0 < Pe G := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ badSet G := by
      by_contra h; push Not at h
      have : (univ : Finset (Fin d)) ⊆ badSet G := fun x _ => h x
      have := card_le_card this; rw [card_univ, Fintype.card_fin] at this; omega
    obtain ⟨p, q, -, -, hpq, -⟩ := good_of_not_bad hx
    unfold Pe; exact card_pos.mpr ⟨(p, q), by simp [pairs, hpq]⟩
  rcases Nat.lt_or_ge (badSet G).card 1 with h0 | h1
  · have hG : ∀ x, GoodV G x := fun x => good_of_not_bad (by
      rw [card_eq_zero.mp (show (badSet G).card = 0 by omega)]; exact notMem_empty x)
    have ia : Function.Injective a := fun x y h => a_inj hd hf hface hab (hG x) (hG y) h
    have ib : Function.Injective b := fun x y h => b_inj hd hf hface hab (hG x) (hG y) h
    let α := Equiv.ofBijective a (Finite.injective_iff_bijective.mp ia)
    let β := Equiv.ofBijective b (Finite.injective_iff_bijective.mp ib)
    exact core G H hP α β (fun v => deg_a hd hf hface hab (hG v))
      (fun v => deg_b hd hf hface hab (hG v)) hPe
      (fun v w => rel_good hd hf hface hab (hG v) (hG w))
  · obtain ⟨c, hc⟩ := card_eq_one.mp (le_antisymm hB h1)
    obtain ⟨c', hc'⟩ := card_eq_one.mp (by omega : (badSet H).card = 1)
    have gG : ∀ x, x ≠ c → GoodV G x := fun x hx => good_of_not_bad (by rw [hc]; simpa using hx)
    have bc' : ¬ GoodV H c' := bad_of_mem (by rw [hc']; exact mem_singleton_self _)
    let a' : Fin d → Fin d := fun x => if x = c then c' else a x
    let b' : Fin d → Fin d := fun x => if x = c then c' else b x
    have ia : Function.Injective a' := by
      intro x y h
      simp only [a'] at h
      by_cases hx : x = c <;> by_cases hy : y = c
      · rw [hx, hy]
      · rw [if_pos hx, if_neg hy] at h; exact absurd (h ▸ (hab y (gG y hy)).1.1) bc'
      · rw [if_neg hx, if_pos hy] at h; exact absurd (h ▸ (hab x (gG x hx)).1.1) bc'
      · rw [if_neg hx, if_neg hy] at h; exact a_inj hd hf hface hab (gG x hx) (gG y hy) h
    have ib : Function.Injective b' := by
      intro x y h
      simp only [b'] at h
      by_cases hx : x = c <;> by_cases hy : y = c
      · rw [hx, hy]
      · rw [if_pos hx, if_neg hy] at h; exact absurd (h ▸ (hab y (gG y hy)).2.1) bc'
      · rw [if_neg hx, if_pos hy] at h; exact absurd (h ▸ (hab x (gG x hx)).2.1) bc'
      · rw [if_neg hx, if_neg hy] at h; exact b_inj hd hf hface hab (gG x hx) (gG y hy) h
    let α := Equiv.ofBijective a' (Finite.injective_iff_bijective.mp ia)
    let β := Equiv.ofBijective b' (Finite.injective_iff_bijective.mp ib)
    have hαv : ∀ v, v ≠ c → α v = a v := fun v hv => by
      show a' v = a v; simp only [a', if_neg hv]
    have hβv : ∀ v, v ≠ c → β v = b v := fun v hv => by
      show b' v = b v; simp only [b', if_neg hv]
    obtain ⟨dA, dB, rel⟩ := ext_one G H α β c (by show a' c = b' c; simp [a', b']) hPe
      (fun v hv => by rw [hαv v hv]; exact deg_a hd hf hface hab (gG v hv))
      (fun v hv => by rw [hβv v hv]; exact deg_b hd hf hface hab (gG v hv))
      (fun v hv w hw => by rw [hαv v hv, hβv w hw]; exact rel_good hd hf hface hab (gG v hv) (gG w hw))
    exact core G H hP α β dA dB hPe rel

end assemble

end ColCx

end part_CC12

section part_CC13

/-! # Graphs with at least two bad vertices (at most three edges) -/

open Finset

namespace ColCx

variable {d : ℕ}

/-- `G` is the image of the pattern `L` on `Fin k` under `f`. -/
def IsShape (G : SimpleGraph (Fin d)) {k : ℕ} (L : Finset (Fin k × Fin k)) (f : Fin k → Fin d) : Prop :=
  Function.Injective f ∧ ∀ x y, G.Adj x y ↔ ∃ p ∈ L, f p.1 = x ∧ f p.2 = y

lemma shape_iso {G H : SimpleGraph (Fin d)} {k : ℕ} {L : Finset (Fin k × Fin k)} {f g : Fin k → Fin d}
    (hG : IsShape G L f) (hH : IsShape H L g) :
    ∃ ψ : Equiv.Perm (Fin d), ∀ x y, G.Adj x y ↔ H.Adj (ψ x) (ψ y) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hG.1 hH.1
  refine ⟨σ, fun x y => ?_⟩
  rw [hG.2, hH.2]
  apply exists_congr; intro p; apply and_congr_right; intro _
  rw [← hσ, ← hσ, σ.apply_eq_iff_eq, σ.apply_eq_iff_eq]

lemma shape_of (G : SimpleGraph (Fin d)) {k : ℕ} (L : Finset (Fin k × Fin k)) (f : Fin k → Fin d)
    (hf : Function.Injective f) (hsub : ∀ p ∈ L, G.Adj (f p.1) (f p.2)) (hc : Pe G ≤ L.card) :
    IsShape G L f := by
  classical
  refine ⟨hf, ?_⟩
  have hinj : Function.Injective (Prod.map f f) := hf.prodMap hf
  have hE : L.image (Prod.map f f) = pairs G ∅ := by
    apply eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      simp [pairs, hsub p hp]
    · rw [card_image_of_injective _ hinj]; exact hc
  intro x y
  have : G.Adj x y ↔ (x, y) ∈ pairs G ∅ := by simp [pairs]
  rw [this, ← hE, mem_image]
  apply exists_congr; intro p; apply and_congr_right; intro _
  simp [Prod.ext_iff]

lemma shape_pairs {G : SimpleGraph (Fin d)} {k : ℕ} {L : Finset (Fin k × Fin k)} {f : Fin k → Fin d}
    (h : IsShape G L f) : pairs G ∅ = L.image (Prod.map f f) := by
  classical
  ext ⟨x, y⟩
  simp only [pairs, mem_filter, mem_univ, true_and, notMem_empty, not_false_eq_true, and_true,
    mem_image, h.2, Prod.map, Prod.mk.injEq]

lemma shape_Pe {G : SimpleGraph (Fin d)} {k : ℕ} {L : Finset (Fin k × Fin k)} {f : Fin k → Fin d}
    (h : IsShape G L f) : Pe G = L.card := by
  classical
  unfold Pe; rw [shape_pairs h, card_image_of_injective _ (h.1.prodMap h.1)]

lemma shape_deg {G : SimpleGraph (Fin d)} {k : ℕ} {L : Finset (Fin k × Fin k)} {f : Fin k → Fin d}
    (h : IsShape G L f) (i : Fin k) : degc G (f i) = (L.filter (fun p => p.1 = i)).card := by
  classical
  unfold degc
  rw [shape_pairs h, filter_image, card_image_of_injective _ (h.1.prodMap h.1)]
  congr 1
  apply filter_congr; intro p _
  simp only [Function.comp, Prod.map]
  exact h.1.eq_iff

lemma shape_deg_out {G : SimpleGraph (Fin d)} {k : ℕ} {L : Finset (Fin k × Fin k)} {f : Fin k → Fin d}
    (h : IsShape G L f) {x : Fin d} (hx : ∀ i, f i ≠ x) : degc G x = 0 := by
  classical
  unfold degc
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p hp hpx
  rw [shape_pairs h] at hp
  obtain ⟨q, -, rfl⟩ := mem_image.mp hp
  exact hx q.1 hpx

lemma shape_bad {G : SimpleGraph (Fin d)} {k : ℕ} {L : Finset (Fin k × Fin k)} {f : Fin k → Fin d}
    (h : IsShape G L f) (h4 : 4 ≤ L.card) :
    (badSet G).card = (univ.filter (fun i => L.card ≤ 2 * (L.filter (fun p => p.1 = i)).card + 3)).card := by
  classical
  have key : badSet G = (univ.filter
      (fun i => L.card ≤ 2 * (L.filter (fun p => p.1 = i)).card + 3)).image f := by
    ext x
    have hb : x ∈ badSet G ↔ (pairs G {x}).card ≤ 3 := by
      simp only [badSet, mem_filter, mem_univ, true_and, goodV_iff]; omega
    have h1 := pairs_one G x
    have hP : (pairs G ∅).card = L.card := shape_Pe h
    rw [hb]
    by_cases hx : ∃ i, f i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [h.1.mem_finset_image]
      simp only [mem_filter, mem_univ, true_and]
      have := shape_deg h i
      omega
    · push Not at hx
      have := shape_deg_out h hx
      have : x ∉ (univ.filter
          (fun i => L.card ≤ 2 * (L.filter (fun p => p.1 = i)).card + 3)).image f := by
        intro hm; obtain ⟨i, -, hi⟩ := mem_image.mp hm; exact hx i hi
      simp only [this, iff_false]; omega
  rw [key, card_image_of_injective _ h.1]

/-! Patterns. -/
def LK2 : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
def LP3 : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 0), (1, 2), (2, 1)}
def L2K2 : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 0), (2, 3), (3, 2)}
def LK3 : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)}
def LP4 : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)}

lemma inj2 {a b : Fin d} (h : a ≠ b) : Function.Injective ![a, b] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

lemma inj3' {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

lemma inj4' {a b c e : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c)
    (hbe : b ≠ e) (hce : c ≠ e) : Function.Injective ![a, b, c, e] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

lemma exists_edge {G : SimpleGraph (Fin d)} (h : 0 < Pe G) : ∃ a b, G.Adj a b := by
  obtain ⟨⟨a, b⟩, hp⟩ := card_pos.mp h
  exact ⟨a, b, by simpa [pairs] using hp⟩

lemma shape2 {G : SimpleGraph (Fin d)} (h : Pe G = 2) : ∃ f, IsShape G LK2 f := by
  obtain ⟨a, b, hab⟩ := exists_edge (by omega : 0 < Pe G)
  refine ⟨![a, b], shape_of G LK2 _ (inj2 (G.ne_of_adj hab)) ?_ (by rw [h]; decide)⟩
  intro p hp; simp only [LK2, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · simpa using hab
  · simpa using hab.symm

lemma shape4 {G : SimpleGraph (Fin d)} (h : Pe G = 4) :
    (∃ f, IsShape G LP3 f) ∨ (∃ f, IsShape G L2K2 f) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_edge (by omega : 0 < Pe G)
  have hne := G.ne_of_adj hab
  obtain ⟨⟨c, e⟩, hce⟩ : ((pairs G ∅) \ {(a, b), (b, a)}).Nonempty := by
    rw [← card_pos]
    have := le_card_sdiff ({(a, b), (b, a)} : Finset _) (pairs G ∅)
    have : ({(a, b), (b, a)} : Finset (Fin d × Fin d)).card ≤ 2 := card_le_two
    unfold Pe at h; omega
  simp only [mem_sdiff, pairs, mem_filter, mem_univ, true_and, notMem_empty, not_false_eq_true,
    and_true, mem_insert, mem_singleton, Prod.mk.injEq, not_or] at hce
  obtain ⟨hce, h1, h2⟩ := hce
  have hne2 := G.ne_of_adj hce
  have L4 : (4 : ℕ) ≤ LP3.card := by decide
  have L4' : (4 : ℕ) ≤ L2K2.card := by decide
  by_cases hca : c = a
  · subst hca
    have heb : e ≠ b := fun h => h1 ⟨rfl, h⟩
    left; refine ⟨![b, c, e], shape_of G LP3 _ (inj3' hne.symm (Ne.symm heb) hne2) ?_ (by omega)⟩
    intro p hp; simp only [LP3, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa using hab.symm
    · simpa using hab
    · simpa using hce
    · simpa using hce.symm
  by_cases hcb : c = b
  · subst hcb
    have hea : e ≠ a := fun h => h2 ⟨rfl, h⟩
    left; refine ⟨![a, c, e], shape_of G LP3 _ (inj3' hne (Ne.symm hea) hne2) ?_ (by omega)⟩
    intro p hp; simp only [LP3, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa using hab
    · simpa using hab.symm
    · simpa using hce
    · simpa using hce.symm
  by_cases hea : e = a
  · subst hea
    left; refine ⟨![b, e, c], shape_of G LP3 _ (inj3' hne.symm (Ne.symm hcb) (Ne.symm hca)) ?_ (by omega)⟩
    intro p hp; simp only [LP3, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa using hab.symm
    · simpa using hab
    · simpa using hce.symm
    · simpa using hce
  by_cases heb : e = b
  · subst heb
    left; refine ⟨![a, e, c], shape_of G LP3 _ (inj3' hne (Ne.symm hca) (Ne.symm hcb)) ?_ (by omega)⟩
    intro p hp; simp only [LP3, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa using hab
    · simpa using hab.symm
    · simpa using hce.symm
    · simpa using hce
  right
  refine ⟨![a, b, c, e], shape_of G L2K2 _ (inj4' hne (Ne.symm hca) (Ne.symm hea) (Ne.symm hcb)
    (Ne.symm heb) hne2) ?_ (by omega)⟩
  intro p hp; simp only [L2K2, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · simpa using hab
  · simpa using hab.symm
  · simpa using hce
  · simpa using hce.symm

lemma two_nbrs {G : SimpleGraph (Fin d)} (h : Pe G = 6) {u : Fin d} (hu : ¬ GoodV G u) :
    ∃ x y, x ≠ y ∧ G.Adj u x ∧ G.Adj u y := by
  classical
  have h1 := pairs_one G u; have h2 := bad_le3 hu
  unfold Pe at h
  have : 1 < (univ.filter (fun y => G.Adj u y)).card := by rw [← degc_eq]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp this
  simp only [mem_filter, mem_univ, true_and] at hx hy
  exact ⟨x, y, hxy, hx, hy⟩

lemma shape6 {G : SimpleGraph (Fin d)} (h : Pe G = 6) (hb : 2 ≤ (badSet G).card) :
    (∃ f, IsShape G LK3 f) ∨ (∃ f, IsShape G LP4 f) := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (badSet G).card)
  have bu := bad_of_mem hu; have bv := bad_of_mem hv
  by_cases hadj : G.Adj u v
  swap
  · exfalso
    have := pairs_two G huv
    rw [if_neg hadj] at this
    have := pairs_one G u; have := pairs_one G v
    have := bad_le3 bu; have := bad_le3 bv
    unfold Pe at h; omega
  obtain ⟨x, hx⟩ : ∃ x, G.Adj u x ∧ x ≠ v := by
    obtain ⟨x1, x2, h12, h1, h2⟩ := two_nbrs h bu
    by_cases hx1 : x1 = v
    · exact ⟨x2, h2, fun h => h12 (hx1.trans h.symm)⟩
    · exact ⟨x1, h1, hx1⟩
  obtain ⟨y, hy⟩ : ∃ y, G.Adj v y ∧ y ≠ u := by
    obtain ⟨x1, x2, h12, h1, h2⟩ := two_nbrs h bv
    by_cases hx1 : x1 = u
    · exact ⟨x2, h2, fun h => h12 (hx1.trans h.symm)⟩
    · exact ⟨x1, h1, hx1⟩
  have hux := G.ne_of_adj hx.1; have hvy := G.ne_of_adj hy.1
  by_cases hxy : x = y
  · subst hxy
    left
    refine ⟨![u, v, x], shape_of G LK3 _ (inj3' huv hux (Ne.symm hx.2)) ?_ (by rw [h]; decide)⟩
    intro p hp; simp only [LK3, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using hadj
    · simpa using hadj.symm
    · simpa using hy.1
    · simpa using hy.1.symm
    · simpa using hx.1
    · simpa using hx.1.symm
  · right
    refine ⟨![x, u, v, y], shape_of G LP4 _ (inj4' hux.symm hx.2 hxy huv hy.2.symm hvy) ?_
      (by rw [h]; decide)⟩
    intro p hp; simp only [LP4, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using hx.1.symm
    · simpa using hx.1
    · simpa using hadj
    · simpa using hadj.symm
    · simpa using hy.1
    · simpa using hy.1.symm

lemma no_edges {G : SimpleGraph (Fin d)} (h : Pe G = 0) (x y : Fin d) : ¬ G.Adj x y := by
  intro hxy
  have : (x, y) ∈ pairs G ∅ := by simp [pairs, hxy]
  unfold Pe at h; rw [card_eq_zero] at h; rw [h] at this; simp at this

theorem small_iso {G H : SimpleGraph (Fin d)} (hPe : Pe G = Pe H)
    (hb : (badSet G).card = (badSet H).card) (h2 : 2 ≤ (badSet G).card) :
    ∃ ψ : Equiv.Perm (Fin d), ∀ x y, G.Adj x y ↔ H.Adj (ψ x) (ψ y) := by
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (badSet G).card)
  have h6 := two_bad G huv (bad_le3 (bad_of_mem hu)) (bad_le3 (bad_of_mem hv))
  obtain ⟨m, hm⟩ := pairs_even G ∅
  have hPm : Pe G = m + m := hm
  have hm3 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm3 with rfl | rfl | rfl | rfl
  · refine ⟨Equiv.refl _, fun x y => ?_⟩
    simp only [Equiv.refl_apply]
    exact iff_of_false (no_edges (by omega) x y) (no_edges (by omega) x y)
  · obtain ⟨f, hf⟩ := shape2 (G := G) (by omega)
    obtain ⟨g, hg⟩ := shape2 (G := H) (by omega)
    exact shape_iso hf hg
  · have bP3 : (univ.filter (fun i => LP3.card ≤ 2 * (LP3.filter (fun p => p.1 = i)).card + 3)).card
        = 3 := by decide
    have b2K2 : (univ.filter (fun i => L2K2.card ≤ 2 * (L2K2.filter (fun p => p.1 = i)).card + 3)).card
        = 4 := by decide
    have c3 : (4 : ℕ) ≤ LP3.card := by decide
    have c4 : (4 : ℕ) ≤ L2K2.card := by decide
    rcases shape4 (G := G) (by omega) with ⟨f, hf⟩ | ⟨f, hf⟩ <;>
      rcases shape4 (G := H) (by omega) with ⟨g, hg⟩ | ⟨g, hg⟩
    · exact shape_iso hf hg
    · have := shape_bad hf c3; have := shape_bad hg c4; omega
    · have := shape_bad hf c4; have := shape_bad hg c3; omega
    · exact shape_iso hf hg
  · have bK3 : (univ.filter (fun i => LK3.card ≤ 2 * (LK3.filter (fun p => p.1 = i)).card + 3)).card
        = 3 := by decide
    have bP4 : (univ.filter (fun i => LP4.card ≤ 2 * (LP4.filter (fun p => p.1 = i)).card + 3)).card
        = 2 := by decide
    have c3 : (4 : ℕ) ≤ LK3.card := by decide
    have c4 : (4 : ℕ) ≤ LP4.card := by decide
    rcases shape6 (G := G) (by omega) h2 with ⟨f, hf⟩ | ⟨f, hf⟩ <;>
      rcases shape6 (G := H) (by omega) (by omega) with ⟨g, hg⟩ | ⟨g, hg⟩
    · exact shape_iso hf hg
    · have := shape_bad hf c3; have := shape_bad hg c4; omega
    · have := shape_bad hf c4; have := shape_bad hg c3; omega
    · exact shape_iso hf hg

end ColCx

end part_CC13

section part_CC14

/-! # Main theorem: for `d ≥ 5` the coloring complex determines the graph -/

open Finset

namespace ColCx

variable {d : ℕ}

open Classical in
lemma HiSet_card (G : SimpleGraph (Fin d)) (hd : 5 ≤ d) :
    (HiSet G).card = 2 * (univ.filter (fun x => GoodV G x)).card := by
  set W := univ.filter (fun x => GoodV G x)
  have hU : HiSet G = W.image (fun v => ({v} : Finset (Fin d))) ∪ W.image (fun v => univ.erase v) := by
    ext S
    rw [mem_HiSet G hd, mem_union, mem_image, mem_image]
    simp only [W, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, hv, Or.inl rfl⟩
      · exact ⟨v, hv, Or.inr rfl⟩
  have hdisj : Disjoint (W.image (fun v => ({v} : Finset (Fin d)))) (W.image (fun v => univ.erase v)) := by
    rw [disjoint_left]
    intro S h1 h2
    obtain ⟨v, -, rfl⟩ := mem_image.mp h1
    obtain ⟨w, -, hw⟩ := mem_image.mp h2
    have := congrArg card hw; rw [card_erase_univ, card_singleton] at this; omega
  rw [hU, card_union_of_disjoint hdisj, card_image_of_injective _ singleton_injective,
    card_image_of_injective _ (fun v w h => erase_univ_inj h)]
  ring

lemma HiSet_card_eq (hd : 5 ≤ d) {G H : SimpleGraph (Fin d)} {f : Finset (Fin d) → Finset (Fin d)}
    (hf : Set.BijOn f (vertexSet G) (vertexSet H))
    (hface : ∀ C : Finset (Finset (Fin d)), (↑C : Set (Finset (Fin d))) ⊆ vertexSet G →
      (IsFace G C ↔ IsFace H (C.image f))) : (HiSet G).card = (HiSet H).card := by
  classical
  have him : (HiSet G).image f = HiSet H := by
    ext T; constructor
    · intro hT; obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
      exact (HiSet_inv hf hface hd (hi_vertex hS)).mp hS
    · intro hT
      obtain ⟨S, hS, rfl⟩ := hf.surjOn (hi_vertex hT)
      exact mem_image_of_mem f ((HiSet_inv hf hface hd hS).mpr hT)
  rw [← him, card_image_of_injOn]
  intro S hS T hT h
  exact hf.injOn (hi_vertex hS) (hi_vertex hT) h

lemma bad_card_eq' (hd : 5 ≤ d) {G H : SimpleGraph (Fin d)} {f : Finset (Fin d) → Finset (Fin d)}
    (hf : Set.BijOn f (vertexSet G) (vertexSet H))
    (hface : ∀ C : Finset (Finset (Fin d)), (↑C : Set (Finset (Fin d))) ⊆ vertexSet G →
      (IsFace G C ↔ IsFace H (C.image f))) : (badSet G).card = (badSet H).card := by
  classical
  have h := HiSet_card_eq hd hf hface
  rw [HiSet_card G hd, HiSet_card H hd] at h
  have e1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun x => GoodV G x)
  have e2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun x => GoodV H x)
  unfold badSet
  omega

/-- **Main theorem.** For `d ≥ 5`, isomorphic coloring complexes come from isomorphic graphs. -/
theorem complexIso_imp_iso (hd : 5 ≤ d) {G H : SimpleGraph (Fin d)} (h : ComplexIso G H) :
    ∃ ψ : Equiv.Perm (Fin d), ∀ x y, G.Adj x y ↔ H.Adj (ψ x) (ψ y) := by
  classical
  obtain ⟨f, hf, hface⟩ := h
  by_cases hB : (badSet G).card ≤ 1
  · obtain ⟨v0, hv0⟩ : ∃ x, x ∉ badSet G := by
      by_contra hn; push Not at hn
      have : (univ : Finset (Fin d)) ⊆ badSet G := fun x _ => hn x
      have := card_le_card this; rw [card_univ, Fintype.card_fin] at this; omega
    obtain ⟨g, hg, hgface, hside⟩ := side_or hd hf hface hB (good_of_not_bad hv0)
    have : ∀ v, ∃ ab : Fin d × Fin d, GoodV G v → (GoodV H ab.1 ∧ g {v} = {ab.1}) ∧
        (GoodV H ab.2 ∧ g (univ.erase v) = univ.erase ab.2) := by
      intro v
      by_cases hv : GoodV G v
      · obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ := hside v hv
        exact ⟨(a, b), fun _ => ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩⟩
      · exact ⟨(v, v), fun h => absurd h hv⟩
    choose ab hab using this
    exact iso_of_side hd hg hgface (a := fun v => (ab v).1) (b := fun v => (ab v).2)
      (fun v hv => hab v hv) hB
  · exact small_iso (Pe_eq hd hf hface) (bad_card_eq' hd hf hface) (by omega)

/-! ## The easy converse -/

lemma isFace_map {G H : SimpleGraph (Fin d)} (ψ : Equiv.Perm (Fin d))
    (hψ : ∀ x y, G.Adj x y ↔ H.Adj (ψ x) (ψ y)) {C : Finset (Finset (Fin d))} (hC : IsFace G C) :
    IsFace H (C.image (fun S => S.image ψ)) := by
  classical
  obtain ⟨h1, h2, i, j, hij, hu⟩ := hC
  refine ⟨?_, ?_, ψ i, ψ j, (hψ i j).mp hij, ?_⟩
  · intro T hT; obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    refine ⟨(h1 S hS).1.image _, fun h => (h1 S hS).2 ?_⟩
    apply eq_of_subset_of_card_le (subset_univ S)
    have := congrArg card h
    rw [card_image_of_injective _ ψ.injective] at this; rw [this]
  · intro T hT U hU hne
    simp only [coe_image, Set.mem_image, mem_coe] at hT hU
    obtain ⟨S, hS, rfl⟩ := hT; obtain ⟨R, hR, rfl⟩ := hU
    have hSR : S ≠ R := fun h => hne (by rw [h])
    rcases h2 hS hR hSR with h | h
    · left; exact image_subset_image h
    · right; exact image_subset_image h
  · intro T hT; obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    rw [ψ.injective.mem_finset_image, ψ.injective.mem_finset_image]; exact hu S hS

lemma iso_imp_complexIso {G H : SimpleGraph (Fin d)} (ψ : Equiv.Perm (Fin d))
    (hψ : ∀ x y, G.Adj x y ↔ H.Adj (ψ x) (ψ y)) : ComplexIso G H := by
  classical
  have hψ' : ∀ x y, H.Adj x y ↔ G.Adj (ψ.symm x) (ψ.symm y) := by
    intro x y; rw [hψ]; simp
  have back : ∀ S : Finset (Fin d), (S.image ψ).image ψ.symm = S := by
    intro S; rw [image_image]; simp
  have back' : ∀ C : Finset (Finset (Fin d)),
      (C.image (fun S => S.image ψ)).image (fun S => S.image ψ.symm) = C := by
    intro C; rw [image_image]
    have : ((fun S : Finset (Fin d) => S.image ψ.symm) ∘ fun S => S.image ψ) = id := by
      funext S; exact back S
    rw [this, image_id]
  refine ⟨fun S => S.image ψ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S hS
    have := isFace_map ψ hψ (C := {S}) hS
    simpa [vertexSet] using this
  · intro S _ T _ h; exact image_injective ψ.injective h
  · intro T hT
    refine ⟨T.image ψ.symm, ?_, ?_⟩
    · have := isFace_map ψ.symm hψ' (C := {T}) hT
      simpa [vertexSet] using this
    · show (T.image ψ.symm).image ψ = T
      rw [image_image]; simp
  · intro C _
    constructor
    · exact isFace_map ψ hψ
    · intro h; have := isFace_map ψ.symm hψ' h; rwa [back'] at this

/-- **Steingrímsson's question, answered.** For `d ≥ 5` and simple graphs on `Fin d`, the coloring
complexes are isomorphic exactly when the graphs are isomorphic. -/
theorem steingrimsson (hd : 5 ≤ d) (G H : SimpleGraph (Fin d)) :
    ComplexIso G H ↔ ∃ ψ : Equiv.Perm (Fin d), ∀ x y, G.Adj x y ↔ H.Adj (ψ x) (ψ y) :=
  ⟨complexIso_imp_iso hd, fun ⟨ψ, hψ⟩ => iso_imp_complexIso ψ hψ⟩

end ColCx

end part_CC14

section part_CCD4

/-! # The exception for d = 4: a path with two edges and two disjoint edges -/

open Finset

namespace ColCx

lemma isFace_iff_dec {d : ℕ} (G : SimpleGraph (Fin d)) (C : Finset (Finset (Fin d))) :
    IsFace G C ↔ ((∀ S ∈ C, S.Nonempty ∧ S ≠ univ) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → x ⊆ y ∨ y ⊆ x) ∧ ∃ i j, G.Adj i j ∧ ∀ S ∈ C, (i ∈ S ↔ j ∈ S)) := by
  unfold IsFace IsChain Set.Pairwise; simp only [mem_coe]

set_option synthInstance.maxSize 1000 in
instance decIsFace {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (C : Finset (Finset (Fin d))) : Decidable (IsFace G C) :=
  @decidable_of_iff' _ _ (isFace_iff_dec G C)
    (@instDecidableAnd _ _ (Finset.decidableDforallFinset)
      (@instDecidableAnd _ _ (@Finset.decidableDforallFinset _ _ _ (fun x _ => Finset.decidableDforallFinset))
        inferInstance))

def gP3 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel (fun x y => (x.val, y.val) = (0, 1) ∨ (x.val, y.val) = (1, 2))
def g2K2 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel (fun x y => (x.val, y.val) = (0, 1) ∨ (x.val, y.val) = (2, 3))

instance : DecidableRel gP3.Adj := fun x y => by unfold gP3; infer_instance
instance : DecidableRel g2K2.Adj := fun x y => by unfold g2K2; infer_instance

def V1 : Finset (Finset (Fin 4)) := {{0}, {2}, {3}, {0, 1}, {0, 3}, {1, 2}, {2, 3}, {0, 1, 2}, {0, 1, 3}, {1, 2, 3}}

def f4 (S : Finset (Fin 4)) : Finset (Fin 4) :=
  if S = {0} then {0} else if S = {2} then {1} else if S = {3} then {2, 3}
  else if S = {0, 1} then {0, 1, 2} else if S = {0, 3} then {0, 2, 3}
  else if S = {1, 2} then {0, 1, 3} else if S = {2, 3} then {1, 2, 3}
  else if S = {0, 1, 2} then {0, 1} else if S = {0, 1, 3} then {2}
  else if S = {1, 2, 3} then {3} else S

set_option maxRecDepth 100000 in
lemma V1_iff : ∀ S : Finset (Fin 4), IsFace gP3 {S} ↔ S ∈ V1 := by decide +kernel

set_option maxRecDepth 100000 in
lemma V2_iff : ∀ S : Finset (Fin 4), IsFace g2K2 {S} ↔ S ∈ V1.image f4 := by decide +kernel

set_option maxRecDepth 100000 in
lemma faces4t : ∀ S ∈ V1, ∀ T ∈ V1, ∀ U ∈ V1,
    (IsFace gP3 {S, T, U} ↔ IsFace g2K2 {f4 S, f4 T, f4 U}) := by decide +kernel

set_option maxRecDepth 100000 in
lemma f4_inj : ∀ S ∈ V1, ∀ T ∈ V1, f4 S = f4 T → S = T := by decide +kernel

set_option maxRecDepth 100000 in
lemma empty_faces : IsFace gP3 ∅ ∧ IsFace g2K2 ∅ := by decide +kernel

set_option maxRecDepth 100000 in
lemma not_iso4 : ¬ ∃ ψ : Equiv.Perm (Fin 4), ∀ x y, gP3.Adj x y ↔ g2K2.Adj (ψ x) (ψ y) := by
  decide +kernel

lemma face_card_le {d : ℕ} {G : SimpleGraph (Fin d)} {C : Finset (Finset (Fin d))}
    (h : IsFace G C) : C.card ≤ d - 1 := by
  have := chain_card_le univ C h.2.1 (fun S hS => ⟨subset_univ S, (h.1 S hS).1, (h.1 S hS).2⟩)
  rwa [card_univ, Fintype.card_fin] at this

lemma faces4 (C : Finset (Finset (Fin 4))) (hC : C ⊆ V1) :
    IsFace gP3 C ↔ IsFace g2K2 (C.image f4) := by
  rcases Nat.lt_or_ge 3 C.card with h4 | h3
  · have hc : (C.image f4).card = C.card :=
      card_image_of_injOn (fun S hS T hT h => f4_inj S (hC hS) T (hC hT) h)
    exact iff_of_false (fun h => by have := face_card_le h; omega)
      (fun h => by have := face_card_le h; omega)
  · rcases Nat.lt_or_ge C.card 1 with h0 | h1
    · rw [card_eq_zero.mp (show C.card = 0 by omega), image_empty]; exact iff_of_true empty_faces.1 empty_faces.2
    rcases (by omega : C.card = 1 ∨ C.card = 2 ∨ C.card = 3) with e | e | e
    · obtain ⟨S, rfl⟩ := card_eq_one.mp e
      have hS := hC (mem_singleton_self S)
      have := faces4t S hS S hS S hS
      simpa using this
    · obtain ⟨S, T, -, rfl⟩ := card_eq_two.mp e
      have hS := hC (mem_insert_self S _)
      have hT := hC (show T ∈ ({S, T} : Finset _) by simp)
      have := faces4t S hS T hT T hT
      simpa using this
    · obtain ⟨S, T, U, -, -, -, rfl⟩ := card_eq_three.mp e
      have hS := hC (mem_insert_self S _)
      have hT := hC (show T ∈ ({S, T, U} : Finset _) by simp)
      have hU := hC (show U ∈ ({S, T, U} : Finset _) by simp)
      have := faces4t S hS T hT U hU
      simpa [image_insert] using this

/-- For `d = 4` the conclusion fails: a path with two edges and two disjoint edges have
isomorphic coloring complexes, but the graphs are not isomorphic. -/
theorem d4_exception : ComplexIso gP3 g2K2 ∧
    ¬ ∃ ψ : Equiv.Perm (Fin 4), ∀ x y, gP3.Adj x y ↔ g2K2.Adj (ψ x) (ψ y) := by
  have hV1 : vertexSet gP3 = ↑V1 := by ext S; exact V1_iff S
  have hV2 : vertexSet g2K2 = ↑(V1.image f4) := by ext S; exact V2_iff S
  refine ⟨⟨f4, ?_, ?_⟩, not_iso4⟩
  · rw [hV1, hV2]
    refine ⟨fun S hS => mem_image_of_mem f4 hS, fun S hS T hT h => f4_inj S hS T hT h, ?_⟩
    intro T hT; obtain ⟨S, hS, rfl⟩ := mem_image.mp hT; exact ⟨S, hS, rfl⟩
  · intro C hC
    rw [hV1, coe_subset] at hC
    exact faces4 C hC

end ColCx

end part_CCD4

#print axioms ColCx.steingrimsson
#print axioms ColCx.d4_exception