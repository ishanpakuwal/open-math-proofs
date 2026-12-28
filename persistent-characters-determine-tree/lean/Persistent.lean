import Mathlib
open Finset

namespace Persist

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A rooted binary phylogenetic tree on the leaf set `α`, given by its clusters. -/
structure IsTree (T : Finset (Finset α)) : Prop where
  univ_mem : (univ : Finset α) ∈ T
  single : ∀ x : α, ({x} : Finset α) ∈ T
  ne : ∀ A ∈ T, A.Nonempty
  lam : ∀ A ∈ T, ∀ B ∈ T, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
  bin : ∀ A ∈ T, 2 ≤ A.card → ∃ B ∈ T, ∃ C ∈ T, Disjoint B C ∧ B ∪ C = A

/-- Persistence: the ones-set `S` arises from one 0→1 change above a cluster `A` (the root
edge when `A = X`) followed by at most one 1→0 change above a cluster `B ⊆ A`. -/
def Pers (T : Finset (Finset α)) (S : Finset α) : Prop :=
  S = ∅ ∨ ∃ A ∈ T, ∃ B : Finset α, (B = ∅ ∨ B ∈ T) ∧ B ⊆ A ∧ S = A \ B

theorem child {T : Finset (Finset α)} (hT : IsTree T) {A B C D : Finset α}
    (hB : B ∈ T) (hC : C ∈ T) (hBC : Disjoint B C) (hA : B ∪ C = A) (hD : D ∈ T)
    (hDA : D ⊆ A) (hne : D ≠ A) : D ⊆ B ∨ D ⊆ C := by
  rcases hT.lam D hD B hB with h1 | h1 | h1
  · exact Or.inl h1
  rcases hT.lam D hD C hC with h2 | h2 | h2
  · exact Or.inr h2
  · exact absurd (le_antisymm hDA (hA ▸ union_subset h1 h2)) hne
  · left; intro x hx
    have := hDA hx; rw [← hA, mem_union] at this
    rcases this with h | h
    · exact h
    · exact absurd h (disjoint_left.1 h2 hx)
  · rcases hT.lam D hD C hC with h2 | h2 | h2
    · exact Or.inr h2
    · right; intro x hx
      have := hDA hx; rw [← hA, mem_union] at this
      rcases this with h | h
      · exact absurd h (disjoint_left.1 h1 hx)
      · exact h
    · obtain ⟨x, hx⟩ := hT.ne D hD
      have := hDA hx; rw [← hA, mem_union] at this
      rcases this with h | h
      · exact absurd h (disjoint_left.1 h1 hx)
      · exact absurd h (disjoint_left.1 h2 hx)

/-- Maximality: a tree contained in another tree equals it. -/
theorem maximal {T T' : Finset (Finset α)} (hT : IsTree T) (hT' : IsTree T') (h : T ⊆ T') :
    T' = T := by
  refine le_antisymm (fun D hD => ?_) h
  set M := T.filter (fun A => D ⊆ A)
  have hM : M.Nonempty := ⟨univ, mem_filter.2 ⟨hT.univ_mem, subset_univ _⟩⟩
  obtain ⟨A, hAM, hmin⟩ := M.exists_min_image card hM
  rw [mem_filter] at hAM
  by_contra hDT
  have hne : D ≠ A := fun e => hDT (e ▸ hAM.1)
  have hlt : D ⊂ A := lt_of_le_of_ne hAM.2 hne
  have h2 : 2 ≤ A.card := by
    have := card_lt_card hlt
    have := (hT'.ne D hD).card_pos
    omega
  obtain ⟨B, hB, C, hC, hBC, hA⟩ := hT.bin A hAM.1 h2
  have hBne := hT.ne B hB
  have hCne := hT.ne C hC
  rcases child hT' (h hB) (h hC) hBC hA hD hAM.2 hne with h1 | h1
  · have hBA : B ⊂ A := by
      refine lt_of_le_of_ne (hA ▸ subset_union_left) fun e => ?_
      obtain ⟨c, hc⟩ := hCne
      have : c ∈ B := e ▸ (hA ▸ mem_union_right _ hc : c ∈ A)
      exact disjoint_left.1 hBC this hc
    have := hmin B (mem_filter.2 ⟨hB, h1⟩)
    have := card_lt_card hBA
    omega
  · have hCA : C ⊂ A := by
      refine lt_of_le_of_ne (hA ▸ subset_union_right) fun e => ?_
      obtain ⟨c, hc⟩ := hBne
      have : c ∈ C := e ▸ (hA ▸ mem_union_left _ hc : c ∈ A)
      exact disjoint_left.1 hBC hc this
    have := hmin C (mem_filter.2 ⟨hC, h1⟩)
    have := card_lt_card hCA
    omega

/-- At most |A| − 1 clusters with two or more elements lie inside a cluster A. -/
theorem count {T : Finset (Finset α)} (hT : IsTree T) :
    ∀ k, ∀ A ∈ T, A.card = k → (T.filter (fun D => D ⊆ A ∧ 2 ≤ D.card)).card + 1 ≤ A.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A hA hk
    by_cases h2 : 2 ≤ A.card
    · obtain ⟨B, hB, C, hC, hBC, hBCA⟩ := hT.bin A hA h2
      have hBne := hT.ne B hB
      have hCne := hT.ne C hC
      have hcard : A.card = B.card + C.card := by rw [← hBCA, card_union_of_disjoint hBC]
      have hBl : B.card < k := by have := hCne.card_pos; omega
      have hCl : C.card < k := by have := hBne.card_pos; omega
      have iB := ih _ hBl B hB rfl
      have iC := ih _ hCl C hC rfl
      have hsub : T.filter (fun D => D ⊆ A ∧ 2 ≤ D.card) ⊆
          insert A ((T.filter (fun D => D ⊆ B ∧ 2 ≤ D.card)) ∪
            (T.filter (fun D => D ⊆ C ∧ 2 ≤ D.card))) := by
        intro D hD
        rw [mem_filter] at hD
        rw [mem_insert, mem_union, mem_filter, mem_filter]
        by_cases e : D = A
        · exact Or.inl e
        · right
          rcases child hT hB hC hBC hBCA hD.1 hD.2.1 e with h | h
          · exact Or.inl ⟨hD.1, h, hD.2.2⟩
          · exact Or.inr ⟨hD.1, h, hD.2.2⟩
      have := card_le_card hsub
      have := card_insert_le A ((T.filter (fun D => D ⊆ B ∧ 2 ≤ D.card)) ∪
            (T.filter (fun D => D ⊆ C ∧ 2 ≤ D.card)))
      have := card_union_le (T.filter (fun D => D ⊆ B ∧ 2 ≤ D.card))
            (T.filter (fun D => D ⊆ C ∧ 2 ≤ D.card))
      omega
    · have : T.filter (fun D => D ⊆ A ∧ 2 ≤ D.card) = ∅ := by
        rw [filter_eq_empty_iff]
        intro D _ h
        have := card_le_card h.1
        omega
      rw [this, card_empty]
      have := (hT.ne A hA).card_pos
      omega

/-- Step 2: if a set and its complement are both persistent, one of them is a cluster. -/
theorem split_mem {T' : Finset (Finset α)} (hT' : IsTree T') {C : Finset α}
    (hp : Pers T' C) (hq : Pers T' Cᶜ) (hC : C.Nonempty) (hCc : Cᶜ.Nonempty) :
    C ∈ T' ∨ Cᶜ ∈ T' := by
  rcases hp with h | ⟨A, hA, B, hB, hBA, hCAB⟩
  · exact absurd h hC.ne_empty
  rcases hB with rfl | hB
  · left; rw [hCAB, sdiff_empty]; exact hA
  by_cases hAu : A = univ
  · right
    have : Cᶜ = B := by
      ext x; rw [mem_compl, hCAB, hAu]; simp
    rw [this]; exact hB
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra h; push Not at h; exact hAu (eq_univ_of_forall h)
  obtain ⟨z, hz⟩ := hT'.ne B hB
  have hCc' : ∀ x, x ∈ Cᶜ ↔ x ∉ A ∨ x ∈ B := by
    intro x; rw [mem_compl, hCAB, mem_sdiff]; tauto
  rcases hq with h | ⟨A', hA', B', hB', hBA', hq⟩
  · exact absurd h hCc.ne_empty
  have hsub : Cᶜ ⊆ A' := by rw [hq]; exact sdiff_subset
  have hAA' : A ⊆ A' := by
    rcases hT'.lam A hA A' hA' with h | h | h
    · exact h
    · exact absurd (h (hsub ((hCc' y).2 (Or.inl hy)))) hy
    · exact absurd (hsub ((hCc' z).2 (Or.inr hz))) (disjoint_left.1 h (hBA hz))
  have hBC : B' = C := by
    ext x
    constructor
    · intro hx
      have hxA' := hBA' hx
      by_contra hxC
      have : x ∈ Cᶜ := mem_compl.2 hxC
      rw [hq, mem_sdiff] at this
      exact this.2 hx
    · intro hx
      have hxA : x ∈ A := by rw [hCAB] at hx; exact (mem_sdiff.1 hx).1
      have hxA' := hAA' hxA
      by_contra hxB'
      have : x ∈ Cᶜ := by rw [hq, mem_sdiff]; exact ⟨hxA', hxB'⟩
      exact (mem_compl.1 this) hx
  rcases hB' with h | h
  · rw [h] at hBC; exact absurd hBC.symm hC.ne_empty
  · left; rw [← hBC]; exact h

/-- A set that crosses the root split on both sides, with its complement doing the same,
is not persistent. -/
theorem cross_np {T : Finset (Finset α)} (hT : IsTree T) {L R : Finset α} (hL : L ∈ T)
    (hR : R ∈ T) (hLR : Disjoint L R) (hU : L ∪ R = univ) (S : Finset α)
    (h1 : (S ∩ L).Nonempty) (h2 : (S ∩ R).Nonempty) (h3 : (Sᶜ ∩ L).Nonempty)
    (h4 : (Sᶜ ∩ R).Nonempty) : ¬ Pers T S := by
  obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2; obtain ⟨p', hp'⟩ := h3; obtain ⟨q', hq'⟩ := h4
  rw [mem_inter] at hp hq hp' hq'
  rintro (h | ⟨A, hA, B, hB, hBA, hS⟩)
  · rw [h] at hp; simp at hp
  have hSA : S ⊆ A := by rw [hS]; exact sdiff_subset
  by_cases hAu : A = univ
  · have hBS : B = Sᶜ := by
      ext x; rw [mem_compl, hS, hAu]; simp
    rcases hB with hB | hB
    · rw [hB] at hBS; rw [← hBS] at hp'; simp at hp'
    · have hBu : B ≠ univ := by
        intro e; rw [hBS] at e
        have : p ∈ Sᶜ := e ▸ mem_univ p
        exact (mem_compl.1 this) hp.1
      rcases child hT hL hR hLR hU hB (subset_univ _) hBu with h | h
      · rw [hBS] at h; exact disjoint_left.1 hLR (h hq'.1) hq'.2
      · rw [hBS] at h; exact disjoint_left.1 hLR hp'.2 (h hp'.1)
  · rcases child hT hL hR hLR hU hA (subset_univ _) hAu with h | h
    · exact disjoint_left.1 hLR (h (hSA hq.1)) hq.2
    · exact disjoint_left.1 hLR hp.2 (h (hSA hp.1))

/-- If the complement of P₁ is a cluster of T′, then P₂ ∪ Q₂ is persistent on T′. -/
theorem flip {T' : Finset (Finset α)} (hT' : IsTree T') {P1 P2 Q1 Q2 : Finset α}
    (hcov : ∀ x, x ∈ P1 ∨ x ∈ P2 ∨ x ∈ Q1 ∨ x ∈ Q2)
    (d12 : Disjoint P1 P2) (d13 : Disjoint P1 Q1) (d14 : Disjoint P1 Q2)
    (d23 : Disjoint P2 Q1) (d34 : Disjoint Q1 Q2)
    (n1 : P1.Nonempty) (n2 : P2.Nonempty) (n3 : Q1.Nonempty)
    (hP1 : P1ᶜ ∈ T') (hQ1 : Q1 ∈ T' ∨ Q1ᶜ ∈ T') : Pers T' (P2 ∪ Q2) := by
  have hQ : Q1 ∈ T' := by
    rcases hQ1 with h | h
    · exact h
    exfalso
    obtain ⟨p, hp⟩ := n1; obtain ⟨p2, hp2⟩ := n2; obtain ⟨q, hq⟩ := n3
    rcases hT'.lam _ hP1 _ h with h' | h' | h'
    · have : q ∈ P1ᶜ := mem_compl.2 fun hq' => disjoint_left.1 d13 hq' hq
      exact (mem_compl.1 (h' this)) hq
    · have : p ∈ Q1ᶜ := mem_compl.2 fun hp' => disjoint_left.1 d13 hp hp'
      exact (mem_compl.1 (h' this)) hp
    · exact disjoint_left.1 h' (mem_compl.2 fun e => disjoint_left.1 d12 e hp2)
        (mem_compl.2 fun e => disjoint_left.1 d23 hp2 e)
  right
  refine ⟨P1ᶜ, hP1, Q1, Or.inr hQ, fun x hx => mem_compl.2 fun e => disjoint_left.1 d13 e hx, ?_⟩
  ext x
  simp only [mem_union, mem_sdiff, mem_compl]
  constructor
  · rintro (h | h)
    · exact ⟨fun e => disjoint_left.1 d12 e h, fun e => disjoint_left.1 d23 h e⟩
    · exact ⟨fun e => disjoint_left.1 d14 e h, fun e => disjoint_left.1 d34 e h⟩
  · rintro ⟨h1, h2⟩
    rcases hcov x with h | h | h | h
    · exact absurd h h1
    · exact Or.inl h
    · exact absurd h h2
    · exact Or.inr h

theorem descend {T' : Finset (Finset α)} (hT' : IsTree T') {C D : Finset α} (hCD : C ⊆ D)
    (hC : C.Nonempty) (hCc : Cᶜ ∈ T') (hCT : C ∉ T') (hDu : D ≠ univ) : D ∉ T' := by
  intro hD
  obtain ⟨c, hc⟩ := hC
  rcases hT'.lam D hD _ hCc with h | h | h
  · exact (mem_compl.1 (h (hCD hc))) hc
  · apply hDu; apply eq_univ_of_forall; intro x
    by_cases hx : x ∈ C
    · exact hCD hx
    · exact h (mem_compl.2 hx)
  · have : D = C := by
      apply le_antisymm _ hCD
      intro x hx
      by_contra hxC
      exact disjoint_left.1 h hx (mem_compl.2 hxC)
    exact hCT (this ▸ hD)

theorem three {T' : Finset (Finset α)} (hT' : IsTree T') {U V W : Finset α}
    (hU : U ∈ T') (hV : V ∈ T') (hW : W ∈ T')
    (hcov : ∀ x, x ∈ U ∨ x ∈ V ∨ x ∈ W)
    (dUV : Disjoint U V) (dUW : Disjoint U W) (dVW : Disjoint V W) :
    Uᶜ ∈ T' ∨ Vᶜ ∈ T' ∨ Wᶜ ∈ T' := by
  obtain ⟨u, hu⟩ := hT'.ne U hU
  obtain ⟨v, hv⟩ := hT'.ne V hV
  obtain ⟨w, hw⟩ := hT'.ne W hW
  have h2 : 2 ≤ (univ : Finset α).card := by
    have : ({u, v} : Finset α) ⊆ univ := subset_univ _
    have hne : u ≠ v := fun e => disjoint_left.1 dUV hu (e ▸ hv)
    have := card_le_card this
    rw [card_pair hne] at this; exact this
  obtain ⟨P, hP, Q, hQ, hPQ, hPQu⟩ := hT'.bin univ hT'.univ_mem h2
  have side : ∀ X ∈ T', ∀ y, y ∉ X → X ⊆ P ∨ X ⊆ Q := by
    intro X hX y hy
    exact child hT' hP hQ hPQ hPQu hX (subset_univ _) fun e => hy (e ▸ mem_univ y)
  have sl : ∀ {X1 X2 X3 P Q : Finset α}, Disjoint P Q → P ∪ Q = univ →
      (∀ x, x ∈ X1 ∨ x ∈ X2 ∨ x ∈ X3) → X1 ⊆ P → X2 ⊆ P → X3 ⊆ Q →
      Disjoint X1 X3 → Disjoint X2 X3 → P = X3ᶜ := by
    intro X1 X2 X3 P Q hPQ hu hc h1 h2 h3 d1 d2
    ext x; rw [mem_compl]; constructor
    · intro hx hx3; exact disjoint_left.1 hPQ hx (h3 hx3)
    · intro hx3
      rcases hc x with h | h | h
      · exact h1 h
      · exact h2 h
      · exact absurd h hx3
  have hQP : P ∪ Q = univ := hPQu
  have hQP' : Q ∪ P = univ := by rw [union_comm]; exact hPQu
  have hPQ' : Disjoint Q P := hPQ.symm
  obtain ⟨p, hp⟩ := hT'.ne P hP
  obtain ⟨q, hq⟩ := hT'.ne Q hQ
  rcases side U hU v (fun e => disjoint_left.1 dUV e hv) with a | a <;>
  rcases side V hV u (fun e => disjoint_left.1 dUV hu e) with b | b <;>
  rcases side W hW u (fun e => disjoint_left.1 dUW hu e) with c | c
  · exfalso; rcases hcov q with h | h | h
    · exact disjoint_left.1 hPQ (a h) hq
    · exact disjoint_left.1 hPQ (b h) hq
    · exact disjoint_left.1 hPQ (c h) hq
  · right; right; rw [← sl hPQ hQP hcov a b c dUW dVW]; exact hP
  · right; left
    rw [← sl hPQ hQP (fun x => by rcases hcov x with h | h | h <;> tauto) a c b dUV dVW.symm]
    exact hP
  · left
    rw [← sl hPQ' hQP' (fun x => by rcases hcov x with h | h | h <;> tauto) b c a dUV.symm dUW.symm]
    exact hQ
  · left
    rw [← sl hPQ hQP (fun x => by rcases hcov x with h | h | h <;> tauto) b c a dUV.symm dUW.symm]
    exact hP
  · right; left
    rw [← sl hPQ' hQP' (fun x => by rcases hcov x with h | h | h <;> tauto) a c b dUV dVW.symm]
    exact hQ
  · right; right; rw [← sl hPQ' hQP' hcov a b c dUW dVW]; exact hQ
  · exfalso; rcases hcov p with h | h | h
    · exact disjoint_left.1 hPQ hp (a h)
    · exact disjoint_left.1 hPQ hp (b h)
    · exact disjoint_left.1 hPQ hp (c h)

theorem pers_self {T : Finset (Finset α)} {C : Finset α} (hC : C ∈ T) : Pers T C :=
  Or.inr ⟨C, hC, ∅, Or.inl rfl, empty_subset _, (sdiff_empty).symm⟩

theorem pers_compl {T : Finset (Finset α)} (hT : IsTree T) {C : Finset α} (hC : C ∈ T) :
    Pers T Cᶜ :=
  Or.inr ⟨univ, hT.univ_mem, C, Or.inr hC, subset_univ _, by ext x; simp⟩

theorem compl_of {P Q : Finset α} (h : Disjoint P Q) (hu : P ∪ Q = univ) : Pᶜ = Q := by
  ext x; rw [mem_compl]; constructor
  · intro hx; have := mem_univ x; rw [← hu, mem_union] at this; tauto
  · intro hx hp; exact disjoint_left.1 h hp hx

theorem ne_univ_of {X P Q : Finset α} (hX : X ⊆ P) (h : Disjoint P Q) (hQ : Q.Nonempty) :
    X ≠ univ := by
  intro e; obtain ⟨q, hq⟩ := hQ
  exact disjoint_left.1 h (hX (e ▸ mem_univ q)) hq

theorem cross3 {T' : Finset (Finset α)} (hT' : IsTree T') {X Y : Finset α} (hX : X ∈ T')
    (hY : Y ∈ T') {x y z : α} (hx : x ∈ X) (hx' : x ∈ Y) (hy : y ∈ X) (hy' : y ∉ Y)
    (hz : z ∈ Y) (hz' : z ∉ X) : False := by
  rcases hT'.lam X hX Y hY with h | h | h
  · exact hy' (h hy)
  · exact hz' (h hz)
  · exact disjoint_left.1 h hx hx'

/-- Hypothesis used throughout: every cluster C of T with |C| ≥ 2 and |Cᶜ| ≥ 2 has C and Cᶜ
persistent on T'. -/
def HN (T T' : Finset (Finset α)) : Prop :=
  ∀ C ∈ T, 2 ≤ C.card → 2 ≤ Cᶜ.card → Pers T' C ∧ Pers T' Cᶜ

theorem either {T T' : Finset (Finset α)} (hT' : IsTree T') (hN : HN T T')
    {K : Finset α} (hK : K ∈ T) (hKn : K.Nonempty) (hKu : K ≠ univ) : K ∈ T' ∨ Kᶜ ∈ T' := by
  have hKc : Kᶜ.Nonempty := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
      by_contra h; push Not at h; exact hKu (eq_univ_of_forall h)
    exact ⟨x, mem_compl.2 hx⟩
  by_cases h1 : K.card ≤ 1
  · left
    obtain ⟨x, hx⟩ := card_eq_one.1 (le_antisymm h1 (card_pos.2 hKn))
    rw [hx]; exact hT'.single x
  by_cases h2 : Kᶜ.card ≤ 1
  · right
    obtain ⟨x, hx⟩ := card_eq_one.1 (le_antisymm h2 (card_pos.2 hKc))
    rw [hx]; exact hT'.single x
  obtain ⟨p, q⟩ := hN K hK (by omega) (by omega)
  exact split_mem hT' p q hKn hKc

theorem close {T T' : Finset (Finset α)} (hT : IsTree T) (hT' : IsTree T') (hN : HN T T')
    (hflip : ∀ C ∈ T, 2 ≤ C.card → C ≠ univ → Cᶜ ∈ T' → C ∉ T' → False) : T' = T := by
  apply maximal hT hT'
  intro C hC
  by_cases hu : C = univ
  · rw [hu]; exact hT'.univ_mem
  have hne := hT.ne C hC
  by_cases h1 : C.card ≤ 1
  · obtain ⟨x, hx⟩ := card_eq_one.1 (le_antisymm h1 (card_pos.2 hne))
    rw [hx]; exact hT'.single x
  rcases either hT' hN hC hne hu with h | h
  · exact h
  · by_contra h'; exact hflip C hC (by omega) hu h h'

theorem side_no_flip {T T' : Finset (Finset α)} (hT : IsTree T) (hT' : IsTree T')
    {P Q P1 P2 C : Finset α} (hP1 : P1 ∈ T) (hP2 : P2 ∈ T) (hP12 : Disjoint P1 P2)
    (hPP : P1 ∪ P2 = P) (hPQ : Disjoint P Q) (hPQu : P ∪ Q = univ) (hQne : Q.Nonempty)
    (hP1' : P1 ∈ T') (hP2' : P2 ∈ T') (hP1u : P1ᶜ ∉ T') (hP2u : P2ᶜ ∉ T')
    (hC : C ∈ T) (hCP : C ⊆ P) (hCne : C.Nonempty) (hCc : Cᶜ ∈ T') (hCn : C ∉ T') : False := by
  have s1 : P1 ⊆ P := by rw [← hPP]; exact subset_union_left
  have s2 : P2 ⊆ P := by rw [← hPP]; exact subset_union_right
  by_cases hCe : C = P
  · subst hCe
    have hCQ : Cᶜ = Q := compl_of hPQ hPQu
    rw [hCQ] at hCc
    have hcov : ∀ x, x ∈ P1 ∨ x ∈ P2 ∨ x ∈ Q := by
      intro x; have := mem_univ x; rw [← hPQu, ← hPP, mem_union, mem_union] at this; tauto
    rcases three hT' hP1' hP2' hCc hcov hP12 (Disjoint.mono s1 le_rfl hPQ)
      (Disjoint.mono s2 le_rfl hPQ) with h | h | h
    · exact hP1u h
    · exact hP2u h
    · rw [← hCQ, compl_compl] at h; exact hCn h
  rcases child hT hP1 hP2 hP12 hPP hC hCP hCe with h | h
  · exact descend hT' h hCne hCc hCn (ne_univ_of s1 hPQ hQne) hP1'
  · exact descend hT' h hCne hCc hCn (ne_univ_of s2 hPQ hQne) hP2'

theorem caseA {T T' : Finset (Finset α)} (hT : IsTree T) (hT' : IsTree T') (hN : HN T T')
    {L R L1 L2 R1 R2 : Finset α} (hL : L ∈ T) (hR : R ∈ T) (hLR : Disjoint L R)
    (hU : L ∪ R = univ)
    (hL1 : L1 ∈ T) (hL2 : L2 ∈ T) (hL12 : Disjoint L1 L2) (hLL : L1 ∪ L2 = L)
    (hR1 : R1 ∈ T) (hR2 : R2 ∈ T) (hR12 : Disjoint R1 R2) (hRR : R1 ∪ R2 = R)
    (hS1 : ¬ Pers T' (L1 ∪ R1)) (hS2 : ¬ Pers T' (L2 ∪ R2)) : T' = T := by
  have sL1 : L1 ⊆ L := by rw [← hLL]; exact subset_union_left
  have sL2 : L2 ⊆ L := by rw [← hLL]; exact subset_union_right
  have sR1 : R1 ⊆ R := by rw [← hRR]; exact subset_union_left
  have sR2 : R2 ⊆ R := by rw [← hRR]; exact subset_union_right
  have nL1 := hT.ne _ hL1
  have nL2 := hT.ne _ hL2
  have nR1 := hT.ne _ hR1
  have nR2 := hT.ne _ hR2
  have nL : L.Nonempty := hT.ne _ hL
  have nR : R.Nonempty := hT.ne _ hR
  have d11 : Disjoint L1 R1 := Disjoint.mono sL1 sR1 hLR
  have d12 : Disjoint L1 R2 := Disjoint.mono sL1 sR2 hLR
  have d21 : Disjoint L2 R1 := Disjoint.mono sL2 sR1 hLR
  have d22 : Disjoint L2 R2 := Disjoint.mono sL2 sR2 hLR
  have hcov : ∀ x, x ∈ L1 ∨ x ∈ L2 ∨ x ∈ R1 ∨ x ∈ R2 := by
    intro x; have := mem_univ x
    rw [← hU, ← hLL, ← hRR, mem_union, mem_union, mem_union] at this; tauto
  have uL1 : L1 ≠ univ := ne_univ_of sL1 hLR nR
  have uL2 : L2 ≠ univ := ne_univ_of sL2 hLR nR
  have uR1 : R1 ≠ univ := ne_univ_of sR1 hLR.symm nL
  have uR2 : R2 ≠ univ := ne_univ_of sR2 hLR.symm nL
  have c1 : L1ᶜ ∉ T' := fun h => hS2 (flip hT' hcov hL12 d11 d12 d21 hR12 nL1 nL2 nR1 h
    (either hT' hN hR1 nR1 uR1))
  have c2 : L2ᶜ ∉ T' := fun h => hS1 (flip hT' (fun x => by rcases hcov x with h | h | h | h <;> tauto)
    hL12.symm d22 d21 d12 hR12.symm nL2 nL1 nR2 h (either hT' hN hR2 nR2 uR2))
  have c3 : R1ᶜ ∉ T' := fun h => hS2 (by
    rw [union_comm]
    exact flip hT' (fun x => by rcases hcov x with h | h | h | h <;> tauto)
      hR12 d11.symm d21.symm d12.symm hL12 nR1 nR2 nL1 h (either hT' hN hL1 nL1 uL1))
  have c4 : R2ᶜ ∉ T' := fun h => hS1 (by
    rw [union_comm]
    exact flip hT' (fun x => by rcases hcov x with h | h | h | h <;> tauto)
      hR12.symm d22.symm d12.symm d21.symm hL12.symm nR2 nR1 nL2 h (either hT' hN hL2 nL2 uL2))
  have m1 := (either hT' hN hL1 nL1 uL1).resolve_right c1
  have m2 := (either hT' hN hL2 nL2 uL2).resolve_right c2
  have m3 := (either hT' hN hR1 nR1 uR1).resolve_right c3
  have m4 := (either hT' hN hR2 nR2 uR2).resolve_right c4
  apply close hT hT' hN
  intro C hC h2 hu hCc hCn
  have hCne : C.Nonempty := hT.ne C hC
  rcases child hT hL hR hLR hU hC (subset_univ _) hu with h | h
  · exact side_no_flip hT hT' hL1 hL2 hL12 hLL hLR hU nR m1 m2 c1 c2 hC h hCne hCc hCn
  · rw [union_comm] at hU
    exact side_no_flip hT hT' hR1 hR2 hR12 hRR hLR.symm hU nL m3 m4 c3 c4 hC h hCne hCc hCn

/-- The rooting character univ ∖ {b, u} forces L or univ ∖ {u} into T′. -/
theorem rootchar {T' : Finset (Finset α)} (hT' : IsTree T') {L K : Finset α} {b u v w : α}
    (hbL : b ∉ L) (hLu : ∀ x, x ≠ b → x ∈ L) (hKL : K ⊆ L) (hu : u ∈ K) (hv : v ∈ K)
    (huv : u ≠ v) (hwL : w ∈ L) (hwK : w ∉ K) (hK : K ∈ T' ∨ Kᶜ ∈ T')
    (hS : Pers T' ((univ : Finset α) \ {b, u})) : L ∈ T' ∨ univ.erase u ∈ T' := by
  have hb : ∀ x, x ∈ L → x ≠ b := fun x hx e => hbL (e ▸ hx)
  have vb : v ≠ b := hb v (hKL hv)
  have wb : w ≠ b := hb w hwL
  have wu : w ≠ u := fun e => hwK (e ▸ hu)
  have vS : v ∈ (univ : Finset α) \ {b, u} := by simp [vb, huv.symm]
  have wS : w ∈ (univ : Finset α) \ {b, u} := by simp [wb, wu]
  have uS : u ∉ (univ : Finset α) \ {b, u} := by simp
  have bS : b ∉ (univ : Finset α) \ {b, u} := by simp
  have bK : b ∉ K := fun h => hbL (hKL h)
  have bKc : b ∈ Kᶜ := mem_compl.2 bK
  have wKc : w ∈ Kᶜ := mem_compl.2 hwK
  have uKc : u ∉ Kᶜ := fun h => (mem_compl.1 h) hu
  have vKc : v ∉ Kᶜ := fun h => (mem_compl.1 h) hv
  rcases hS with h | ⟨A, hA, B, hB, hBA, hSAB⟩
  · rw [h] at vS; simp at vS
  have hBsub : ∀ x ∈ B, x = b ∨ x = u := by
    intro x hx
    have : x ∉ (univ : Finset α) \ {b, u} := by rw [hSAB, mem_sdiff]; tauto
    simp at this; tauto
  have hSA : ∀ x, x ∈ (univ : Finset α) \ {b, u} → x ∈ A := by
    intro x hx; rw [hSAB] at hx; exact (mem_sdiff.1 hx).1
  have hAB : ∀ x ∈ A, x ∉ B → x ∈ (univ : Finset α) \ {b, u} := by
    intro x hx hxB; rw [hSAB, mem_sdiff]; exact ⟨hx, hxB⟩
  rcases hB with hB | hB
  · exfalso
    subst hB
    rw [sdiff_empty] at hSAB
    rw [← hSAB] at hA
    rcases hK with h | h
    · exact cross3 hT' h hA hv vS hu uS wS hwK
    · exact cross3 hT' h hA wKc wS bKc bS vS vKc
  have vB : v ∉ B := fun h => by rcases hBsub v h with e | e; exact vb e; exact huv e.symm
  have wB : w ∉ B := fun h => by rcases hBsub w h with e | e; exact wb e; exact wu e
  by_cases hbB : b ∈ B <;> by_cases huB : u ∈ B
  · exfalso
    rcases hK with h | h
    · exact cross3 hT' hB h huB hu hbB bK hv vB
    · exact cross3 hT' hB h hbB bKc huB uKc wKc wB
  · right
    have : A = univ.erase u := by
      ext x; rw [mem_erase]; constructor
      · intro hx; refine ⟨fun e => ?_, mem_univ x⟩
        subst e; exact uS (hAB _ hx huB)
      · rintro ⟨hxu, -⟩
        by_cases hxb : x = b
        · subst hxb; exact hBA hbB
        · exact hSA x (by simp [hxb, hxu])
    rw [← this]; exact hA
  · left
    have : A = L := by
      ext x; constructor
      · intro hx; apply hLu; intro e
        subst e; exact bS (hAB _ hx hbB)
      · intro hx
        have hxb := hb x hx
        by_cases hxu : x = u
        · subst hxu; exact hBA huB
        · exact hSA x (by simp [hxb, hxu])
    rw [← this]; exact hA
  · exfalso
    obtain ⟨x, hx⟩ := hT'.ne B hB
    rcases hBsub x hx with e | e
    · subst e; exact hbB hx
    · subst e; exact huB hx

theorem caseB {T T' : Finset (Finset α)} (hT : IsTree T) (hT' : IsTree T') (hN : HN T T')
    {L K : Finset α} {b u v w : α} (hL : L ∈ T)
    (hbL : b ∉ L) (hLu : ∀ x, x ≠ b → x ∈ L) (hK : K ∈ T) (hKL : K ⊆ L) (hu : u ∈ K)
    (hv : v ∈ K) (huv : u ≠ v) (hwL : w ∈ L) (hwK : w ∉ K)
    (hSu : Pers T' ((univ : Finset α) \ {b, u})) (hSv : Pers T' ((univ : Finset α) \ {b, v})) :
    T' = T := by
  have hK' : K ∈ T' ∨ Kᶜ ∈ T' :=
    either hT' hN hK ⟨u, hu⟩ (fun e => hbL (hKL (e ▸ mem_univ b)))
  have hb : ∀ x, x ∈ L → x ≠ b := fun x hx e => hbL (e ▸ hx)
  have r1 := rootchar hT' hbL hLu hKL hu hv huv hwL hwK hK' hSu
  have r2 := rootchar hT' hbL hLu hKL hv hu huv.symm hwL hwK hK' hSv
  have bu : b ∈ univ.erase u := mem_erase.2 ⟨fun e => hb u (hKL hu) e.symm, mem_univ b⟩
  have bv : b ∈ univ.erase v := mem_erase.2 ⟨fun e => hb v (hKL hv) e.symm, mem_univ b⟩
  have vu : v ∈ univ.erase u := mem_erase.2 ⟨huv.symm, mem_univ v⟩
  have uv : u ∈ univ.erase v := mem_erase.2 ⟨huv, mem_univ u⟩
  have hL' : L ∈ T' := by
    rcases r1 with h | h
    · exact h
    exfalso
    rcases r2 with h' | h'
    · exact cross3 hT' h h' vu (hKL hv) bu hbL (hKL hu) (by simp)
    · exact cross3 hT' h h' bu bv vu (by simp) uv (by simp)
  apply close hT hT' hN
  intro C hC h2 hu' hCc hCn
  have hR : ({b} : Finset α) ∈ T := hT.single b
  have hLR : Disjoint L {b} := disjoint_singleton_right.2 hbL
  have hU : L ∪ {b} = univ := by
    apply eq_univ_of_forall; intro x
    by_cases hx : x = b
    · simp [hx]
    · exact mem_union_left _ (hLu x hx)
  rcases child hT hL hR hLR hU hC (subset_univ _) hu' with h | h
  · exact descend hT' h (hT.ne C hC) hCc hCn (ne_univ_of subset_rfl hLR ⟨b, mem_singleton_self b⟩) hL'
  · have := card_le_card h; simp at this; omega

theorem np4 {T : Finset (Finset α)} (hT : IsTree T) {L R P1 P2 Q1 Q2 : Finset α}
    (hL : L ∈ T) (hR : R ∈ T) (hLR : Disjoint L R) (hU : L ∪ R = univ)
    (hP1 : P1.Nonempty) (hP2 : P2.Nonempty) (hQ1 : Q1.Nonempty) (hQ2 : Q2.Nonempty)
    (hP12 : Disjoint P1 P2) (hPP : P1 ∪ P2 = L) (hQ12 : Disjoint Q1 Q2) (hQQ : Q1 ∪ Q2 = R) :
    ¬ Pers T (P1 ∪ Q1) := by
  have s1 : P1 ⊆ L := by rw [← hPP]; exact subset_union_left
  have s2 : P2 ⊆ L := by rw [← hPP]; exact subset_union_right
  have t1 : Q1 ⊆ R := by rw [← hQQ]; exact subset_union_left
  have t2 : Q2 ⊆ R := by rw [← hQQ]; exact subset_union_right
  obtain ⟨p1, hp1⟩ := hP1; obtain ⟨p2, hp2⟩ := hP2
  obtain ⟨q1, hq1⟩ := hQ1; obtain ⟨q2, hq2⟩ := hQ2
  apply cross_np hT hL hR hLR hU
  · exact ⟨p1, mem_inter.2 ⟨mem_union_left _ hp1, s1 hp1⟩⟩
  · exact ⟨q1, mem_inter.2 ⟨mem_union_right _ hq1, t1 hq1⟩⟩
  · refine ⟨p2, mem_inter.2 ⟨mem_compl.2 ?_, s2 hp2⟩⟩
    rw [mem_union]; rintro (h | h)
    · exact disjoint_left.1 hP12 h hp2
    · exact disjoint_left.1 hLR (s2 hp2) (t1 h)
  · refine ⟨q2, mem_inter.2 ⟨mem_compl.2 ?_, t2 hq2⟩⟩
    rw [mem_union]; rintro (h | h)
    · exact disjoint_left.1 hLR (s1 h) (t2 hq2)
    · exact disjoint_left.1 hQ12 h hq2

theorem big_card_le {T : Finset (Finset α)} (hT : IsTree T) :
    (T.filter (fun C => 2 ≤ C.card ∧ 2 ≤ Cᶜ.card)) ⊆
      (T.filter (fun D => D ⊆ univ ∧ 2 ≤ D.card)).erase univ ∧
    (T.filter (fun D => D ⊆ univ ∧ 2 ≤ D.card)).card + 1 ≤ Fintype.card α := by
  refine ⟨?_, ?_⟩
  · intro C hC
    rw [mem_filter] at hC
    refine mem_erase.2 ⟨?_, mem_filter.2 ⟨hC.1, subset_univ _, hC.2.1⟩⟩
    intro e; have := hC.2.2; rw [e] at this; simp at this
  · have := count hT _ univ hT.univ_mem rfl
    rw [card_univ] at this; exact this

theorem hN_of {T T' F : Finset (Finset α)} (hT : IsTree T)
    (hF : ∀ S ∈ F, Pers T' S ↔ Pers T S)
    (hNF : ∀ C ∈ T, 2 ≤ C.card → 2 ≤ Cᶜ.card → C ∈ F ∧ Cᶜ ∈ F) : HN T T' := by
  intro C hC h1 h2
  obtain ⟨a, b⟩ := hNF C hC h1 h2
  exact ⟨(hF C a).2 (pers_self hC), (hF _ b).2 (pers_compl hT hC)⟩

theorem existsB (hn : 4 ≤ Fintype.card α) {T : Finset (Finset α)} (hT : IsTree T)
    {L : Finset α} {b : α} (hL : L ∈ T) (hbL : b ∉ L) (hLu : ∀ x, x ≠ b → x ∈ L) :
    ∃ F : Finset (Finset α), F.card ≤ 2 * Fintype.card α - 4 ∧
      ∀ T', IsTree T' → (∀ S ∈ F, Pers T' S ↔ Pers T S) → T' = T := by
  have hLe : L = univ.erase b := by
    ext x; rw [mem_erase]; constructor
    · intro hx; exact ⟨fun e => hbL (e ▸ hx), mem_univ x⟩
    · rintro ⟨h, -⟩; exact hLu x h
  have hLc : L.card = Fintype.card α - 1 := by
    rw [hLe, card_erase_of_mem (mem_univ b), card_univ]
  obtain ⟨L1, hL1, L2, hL2, hd, hun⟩ := hT.bin L hL (by omega)
  have hcard : L1.card + L2.card = L.card := by rw [← hun, card_union_of_disjoint hd]
  obtain ⟨K, K2, hK, hK2, hKK, hKU, hKc⟩ : ∃ K K2 : Finset α, K ∈ T ∧ K2 ∈ T ∧
      Disjoint K K2 ∧ K ∪ K2 = L ∧ 2 ≤ K.card := by
    by_cases h : 2 ≤ L1.card
    · exact ⟨L1, L2, hL1, hL2, hd, hun, h⟩
    · exact ⟨L2, L1, hL2, hL1, hd.symm, by rw [union_comm]; exact hun, by omega⟩
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < K.card by omega)
  obtain ⟨w, hw⟩ := hT.ne K2 hK2
  have hKL : K ⊆ L := by rw [← hKU]; exact subset_union_left
  have hwL : w ∈ L := by rw [← hKU]; exact mem_union_right _ hw
  have hwK : w ∉ K := fun h => disjoint_left.1 hKK h hw
  have hLcompl : Lᶜ = {b} := by
    ext x; rw [mem_compl, mem_singleton]; constructor
    · intro h; by_contra h'; exact h (hLu x h')
    · rintro rfl; exact hbL
  obtain ⟨hNG, hGc⟩ := big_card_le hT
  set N := T.filter (fun C => 2 ≤ C.card ∧ 2 ≤ Cᶜ.card) with hNdef
  set G := T.filter (fun D => D ⊆ univ ∧ 2 ≤ D.card) with hGdef
  have hUG : univ ∈ G := mem_filter.2 ⟨hT.univ_mem, subset_rfl, by rw [card_univ]; omega⟩
  have hLG : L ∈ G.erase univ :=
    mem_erase.2 ⟨fun e => hbL (e ▸ mem_univ b), mem_filter.2 ⟨hL, subset_univ _, by omega⟩⟩
  have hNsub : N ⊆ (G.erase univ).erase L := by
    intro C hC
    refine mem_erase.2 ⟨?_, hNG hC⟩
    rintro rfl
    have := (mem_filter.1 hC).2.2; rw [hLcompl] at this; simp at this
  have hNc : N.card ≤ Fintype.card α - 3 := by
    have := card_le_card hNsub
    rw [card_erase_of_mem hLG, card_erase_of_mem hUG] at this
    have : 1 ≤ G.card := card_pos.2 ⟨L, (mem_erase.1 hLG).2⟩
    omega
  refine ⟨N ∪ N.image compl ∪ {(univ : Finset α) \ {b, u}, (univ : Finset α) \ {b, v}}, ?_, ?_⟩
  · calc _ ≤ (N ∪ N.image compl).card + ({(univ : Finset α) \ {b, u},
          (univ : Finset α) \ {b, v}} : Finset (Finset α)).card := card_union_le _ _
      _ ≤ (N.card + (N.image compl).card) + 2 := add_le_add (card_union_le _ _) card_le_two
      _ ≤ (N.card + N.card) + 2 := by have := card_image_le (s := N) (f := compl); omega
      _ ≤ 2 * Fintype.card α - 4 := by omega
  intro T' hT' hF
  have hN : HN T T' := by
    apply hN_of hT hF
    intro C hC h1 h2
    have hCN : C ∈ N := mem_filter.2 ⟨hC, h1, h2⟩
    exact ⟨mem_union_left _ (mem_union_left _ hCN),
      mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hCN))⟩
  have hb : ∀ x, x ∈ L → x ≠ b := fun x hx e => hbL (e ▸ hx)
  have persT : ∀ y ∈ K, Pers T ((univ : Finset α) \ {b, y}) := by
    intro y hy
    refine Or.inr ⟨L, hL, {y}, Or.inr (hT.single y), singleton_subset_iff.2 (hKL hy), ?_⟩
    ext x
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and]
    constructor
    · intro h; push Not at h; exact ⟨hLu x h.1, h.2⟩
    · rintro ⟨h1, h2⟩; push Not; exact ⟨hb x h1, h2⟩
  have hSu := (hF _ (mem_union_right _ (mem_insert_self _ _))).2 (persT u hu)
  have hSv := (hF _ (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))).2
    (persT v hv)
  exact caseB hT hT' hN hL hbL hLu hK hKL hu hv huv hwL hwK hSu hSv

/-- **Main theorem.** For n ≥ 4 leaves, every rooted binary phylogenetic tree T is determined
among all rooted binary phylogenetic trees by which of at most 2n − 4 characters are
persistent on it. -/
theorem persistent_2n_minus_4 (hn : 4 ≤ Fintype.card α) {T : Finset (Finset α)}
    (hT : IsTree T) :
    ∃ F : Finset (Finset α), F.card ≤ 2 * Fintype.card α - 4 ∧
      ∀ T', IsTree T' → (∀ S ∈ F, Pers T' S ↔ Pers T S) → T' = T := by
  have h2 : 2 ≤ (univ : Finset α).card := by rw [card_univ]; omega
  obtain ⟨L, hL, R, hR, hLR, hU⟩ := hT.bin univ hT.univ_mem h2
  have nL := hT.ne L hL
  have nR := hT.ne R hR
  by_cases hA : 2 ≤ L.card ∧ 2 ≤ R.card
  · obtain ⟨L1, hL1, L2, hL2, hL12, hLL⟩ := hT.bin L hL hA.1
    obtain ⟨R1, hR1, R2, hR2, hR12, hRR⟩ := hT.bin R hR hA.2
    have hLc : Lᶜ = R := compl_of hLR hU
    have hRc : Rᶜ = L := compl_of hLR.symm (by rw [union_comm]; exact hU)
    obtain ⟨hNG, hGc⟩ := big_card_le hT
    set N := T.filter (fun C => 2 ≤ C.card ∧ 2 ≤ Cᶜ.card) with hNdef
    have hLN : L ∈ N := mem_filter.2 ⟨hL, hA.1, by rw [hLc]; exact hA.2⟩
    have hRN : R ∈ N := mem_filter.2 ⟨hR, hA.2, by rw [hRc]; exact hA.1⟩
    have hRL : R ≠ L := by
      rintro rfl; obtain ⟨x, hx⟩ := nR; exact disjoint_left.1 hLR hx hx
    have hRN' : R ∈ N.erase L := mem_erase.2 ⟨hRL, hRN⟩
    have hNc : N.card + 2 ≤ Fintype.card α := by
      have := card_le_card hNG
      have hu : univ ∈ T.filter (fun D => D ⊆ univ ∧ 2 ≤ D.card) :=
        mem_filter.2 ⟨hT.univ_mem, subset_rfl, h2⟩
      rw [card_erase_of_mem hu] at this
      have : 1 ≤ (T.filter (fun D => D ⊆ univ ∧ 2 ≤ D.card)).card := card_pos.2 ⟨_, hu⟩
      omega
    have hN2 : ((N.erase L).erase R).card + 2 = N.card := by
      rw [card_erase_of_mem hRN', card_erase_of_mem hLN]
      have := card_pos.2 ⟨R, hRN'⟩
      rw [card_erase_of_mem hLN] at this
      omega
    refine ⟨N ∪ ((N.erase L).erase R).image compl ∪ {L1 ∪ R1, L2 ∪ R2}, ?_, ?_⟩
    · calc _ ≤ (N ∪ ((N.erase L).erase R).image compl).card +
            ({L1 ∪ R1, L2 ∪ R2} : Finset (Finset α)).card := card_union_le _ _
        _ ≤ (N.card + (((N.erase L).erase R).image compl).card) + 2 :=
            add_le_add (card_union_le _ _) card_le_two
        _ ≤ (N.card + ((N.erase L).erase R).card) + 2 := by
            have := card_image_le (s := (N.erase L).erase R) (f := compl); omega
        _ ≤ 2 * Fintype.card α - 4 := by omega
    intro T' hT' hF
    have hN : HN T T' := by
      apply hN_of hT hF
      intro C hC h1 h2
      have hCN : C ∈ N := mem_filter.2 ⟨hC, h1, h2⟩
      refine ⟨mem_union_left _ (mem_union_left _ hCN), ?_⟩
      by_cases hCL : C = L
      · rw [hCL, hLc]; exact mem_union_left _ (mem_union_left _ hRN)
      by_cases hCR : C = R
      · rw [hCR, hRc]; exact mem_union_left _ (mem_union_left _ hLN)
      exact mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_erase.2 ⟨hCR, mem_erase.2 ⟨hCL, hCN⟩⟩)))
    have n1 := hT.ne _ hL1
    have n2 := hT.ne _ hL2
    have m1 := hT.ne _ hR1
    have m2 := hT.ne _ hR2
    have hS1 : ¬ Pers T' (L1 ∪ R1) := fun h =>
      np4 hT hL hR hLR hU n1 n2 m1 m2 hL12 hLL hR12 hRR
        ((hF _ (mem_union_right _ (mem_insert_self _ _))).1 h)
    have hS2 : ¬ Pers T' (L2 ∪ R2) := fun h =>
      np4 hT hL hR hLR hU n2 n1 m2 m1 hL12.symm (by rw [union_comm]; exact hLL) hR12.symm
        (by rw [union_comm]; exact hRR)
        ((hF _ (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))).1 h)
    exact caseA hT hT' hN hL hR hLR hU hL1 hL2 hL12 hLL hR1 hR2 hR12 hRR hS1 hS2
  · -- one side of the root is a single leaf
    have one : ∀ {X : Finset α}, X.Nonempty → ¬ 2 ≤ X.card → ∃ b, X = {b} := by
      intro X hX h
      exact card_eq_one.1 (le_antisymm (by omega) (card_pos.2 hX))
    by_cases hR2 : 2 ≤ R.card
    · have hL1 : ¬ 2 ≤ L.card := fun h => hA ⟨h, hR2⟩
      obtain ⟨b, rfl⟩ := one nL hL1
      apply existsB hn hT hR (fun h => disjoint_left.1 hLR (mem_singleton_self b) h)
      intro x hx
      have := mem_univ x; rw [← hU, mem_union, mem_singleton] at this; tauto
    · obtain ⟨b, rfl⟩ := one nR hR2
      apply existsB hn hT hL (fun h => disjoint_left.1 hLR h (mem_singleton_self b))
      intro x hx
      have := mem_univ x; rw [← hU, mem_union, mem_singleton] at this; tauto

end Persist

