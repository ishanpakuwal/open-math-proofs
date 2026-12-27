import Cnt.Sgn

/-! The indicator of full cycles:
`[σ is one cycle] = Σ_{A ⊆ univ ∖ o, σ A = A} (-1)^|A| sgn(σ|_A)`. -/

open Equiv Finset Function

namespace Cnt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `A` is `σ`-invariant. -/
def Inv (σ : Perm α) (A : Finset α) : Prop := ∀ a ∈ A, σ a ∈ A

instance (σ : Perm α) : DecidablePred (Inv σ) := fun A => by unfold Inv; infer_instance

lemma fr_inv {σ : Perm α} {S : Finset α} (h : Inv σ S) (v : α) :
    fr σ S v = if v ∈ S then σ v else v := by
  split_ifs with hv
  · rw [fr_apply, K_one hv (h v hv)]
  · rw [fr_apply, frf_not_mem hv]

lemma inv_orb (σ : Perm α) (v : α) : Inv σ (orb σ v) := by
  intro a ha; rw [mem_orb] at ha ⊢; exact Perm.sameCycle_apply_right.2 ha

lemma fr_orb (σ : Perm α) (v : α) : fr σ (orb σ v) = σ.cycleOf v := by
  ext y; rw [fr_inv (inv_orb σ v), Perm.cycleOf_apply]
  by_cases h : σ.SameCycle v y
  · rw [if_pos ((mem_orb _ _ _).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((mem_orb _ _ _).1 h')), if_neg h]

lemma sign_fr_orb (σ : Perm α) (v : α) :
    (Perm.sign (fr σ (orb σ v)) : ℤ) = -(-1) ^ (orb σ v).card := by
  rw [fr_orb]
  by_cases hv : σ v = v
  · rw [(Perm.cycleOf_eq_one_iff σ).2 hv]
    have : orb σ v = {v} := by
      ext y; rw [mem_orb, mem_singleton, sc_iff]
      constructor
      · rintro ⟨k, rfl⟩; exact Perm.pow_apply_eq_self_of_apply_eq_self hv k
      · rintro rfl; exact ⟨0, rfl⟩
    rw [this]; simp
  · rw [(Perm.isCycle_cycleOf σ hv).sign]
    have : (σ.cycleOf v).support = orb σ v := by
      ext y; rw [Perm.mem_support_cycleOf_iff' hv, mem_orb]
    rw [this]; simp

lemma orb_sub_or_disjoint {σ : Perm α} {A : Finset α} (hA : Inv σ A) (v : α) :
    orb σ v ⊆ A ∨ Disjoint (orb σ v) A := by
  by_cases h : Disjoint (orb σ v) A
  · exact Or.inr h
  left
  obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.1 h
  have hall : ∀ k : ℕ, (σ ^ k) w ∈ A := by
    intro k; induction k with
    | zero => simpa using hw2
    | succ k ih => rw [pow_succ', Perm.mul_apply]; exact hA _ ih
  intro y hy
  have hwy : σ.SameCycle w y := ((mem_orb _ _ _).1 hw1).symm.trans ((mem_orb _ _ _).1 hy)
  obtain ⟨k, rfl⟩ := (sc_iff _ _ _).1 hwy
  exact hall k

lemma fr_union {σ : Perm α} {A G : Finset α} (hA : Inv σ A) (hG : Inv σ G) (hd : Disjoint A G) :
    fr σ (A ∪ G) = fr σ A * fr σ G := by
  have hAG : Inv σ (A ∪ G) := by
    intro a ha; rcases mem_union.1 ha with h | h
    · exact mem_union_left _ (hA a h)
    · exact mem_union_right _ (hG a h)
  ext v
  rw [fr_inv hAG, Perm.mul_apply, fr_inv hG, fr_inv hA]
  by_cases hv : v ∈ G
  · have : σ v ∉ A := fun h => Finset.disjoint_left.1 hd h (hG v hv)
    simp [hv, this]
  · by_cases hv' : v ∈ A
    · simp [hv, hv']
    · simp [hv, hv']

/-- Weight of an invariant set. -/
noncomputable def wt (σ : Perm α) (A : Finset α) : ℤ := (-1) ^ A.card * (Perm.sign (fr σ A) : ℤ)

/-- Invariant subsets avoiding `o`. -/
def invSets (σ : Perm α) (o : α) : Finset (Finset α) := ((univ.erase o).powerset).filter (Inv σ)

lemma fr_empty (σ : Perm α) : fr σ ∅ = 1 := by
  ext v; rw [fr_apply, frf_not_mem (by simp)]; rfl

lemma wt_union {σ : Perm α} {A : Finset α} (v0 : α) (hA : Inv σ A) (hd : Disjoint A (orb σ v0)) :
    wt σ (A ∪ orb σ v0) = - wt σ A := by
  unfold wt
  rw [fr_union hA (inv_orb σ v0) hd, Perm.sign_mul, card_union_of_disjoint hd]
  push_cast
  rw [sign_fr_orb]
  have h1 : ((-1 : ℤ) ^ (orb σ v0).card) * ((-1 : ℤ) ^ (orb σ v0).card) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (-(↑(Perm.sign (fr σ A)) * (-1 : ℤ) ^ A.card)) * h1

theorem indicator (σ : Perm α) (o : α) :
    (if ∀ v, σ.SameCycle o v then (1 : ℤ) else 0) = ∑ A ∈ invSets σ o, wt σ A := by
  split_ifs with hfull
  · have : invSets σ o = {∅} := by
      ext A; simp only [invSets, mem_filter, mem_powerset, mem_singleton]
      constructor
      · rintro ⟨hsub, hinv⟩
        by_contra hne
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hne
        rcases orb_sub_or_disjoint hinv v with h | h
        · have : o ∈ A := h ((mem_orb _ _ _).2 (hfull v).symm)
          simpa using hsub this
        · exact Finset.disjoint_left.1 h ((mem_orb _ _ _).2 (Perm.SameCycle.refl _ _)) hv
      · rintro rfl; exact ⟨empty_subset _, fun a ha => by simp at ha⟩
    rw [this, sum_singleton, wt, fr_empty]; simp
  · push_neg at hfull
    obtain ⟨v0, hv0⟩ := hfull
    set G := orb σ v0 with hG
    have hGo : o ∉ G := fun h => hv0 ((mem_orb _ _ _).1 h).symm
    have hGinv := inv_orb σ v0
    symm
    apply Finset.sum_involution (fun A _ => symmDiff A G)
    · intro A hA
      simp only [invSets, mem_filter, mem_powerset] at hA
      rcases orb_sub_or_disjoint hA.2 v0 with h | h
      · have hd : Disjoint (A \ G) G := Finset.sdiff_disjoint
        have hinv' : Inv σ (A \ G) := by
          intro a ha; rw [mem_sdiff] at ha ⊢
          refine ⟨hA.2 a ha.1, fun hg => ha.2 ?_⟩
          rw [hG, mem_orb] at hg ⊢
          exact (Perm.sameCycle_apply_right).1 hg
        have hsd : symmDiff A G = A \ G := by
          rw [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset.2 h, union_empty]
        have hAeq : A \ G ∪ G = A := sdiff_union_of_subset h
        rw [hsd]
        have := wt_union v0 hinv' hd
        rw [← hG, hAeq] at this
        linarith
      · have hsd : symmDiff A G = A ∪ G := by
          rw [Finset.symmDiff_def, Finset.sdiff_eq_self_of_disjoint h,
            Finset.sdiff_eq_self_of_disjoint h.symm]
        rw [hsd, hG, wt_union v0 hA.2 h.symm]; ring
    · intro A hA _ heq
      have h1 : G = ∅ := symmDiff_eq_left.1 heq
      have h2 : v0 ∈ G := (mem_orb _ _ _).2 (Perm.SameCycle.refl _ _)
      rw [h1] at h2; simp at h2
    · intro A hA
      simp only [invSets, mem_filter, mem_powerset] at hA ⊢
      constructor
      · intro y hy
        rw [Finset.mem_symmDiff] at hy
        rcases hy with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hA.1 h1
        · exact mem_erase.2 ⟨fun e => hGo (e ▸ h1), mem_univ _⟩
      · intro a ha
        rw [Finset.mem_symmDiff] at ha ⊢
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; refine ⟨hA.2 a h1, fun hg => h2 ?_⟩
          rw [hG, mem_orb] at hg ⊢; exact Perm.sameCycle_apply_right.1 hg
        · right; refine ⟨hGinv a h1, fun hA' => h2 ?_⟩
          rcases orb_sub_or_disjoint hA.2 v0 with h | h
          · exact h h1
          · exact absurd hA' (Finset.disjoint_left.1 h (hGinv a h1))
    · intro A _; exact symmDiff_symmDiff_cancel_right G A

end Cnt
