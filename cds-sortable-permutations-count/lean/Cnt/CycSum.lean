import Cnt.Run

/-! Sums over sets with at most one exit, for a cyclic `Z`. -/

open Equiv Finset Function

namespace Cnt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The signed sum over `a`-subsets of `B` with at most one exit. -/
noncomputable def S (Z : Perm α) (B : Finset α) (a : ℕ) : ℤ :=
  ∑ A ∈ powersetCard a B, if (exits Z A).card ≤ 1 then (Perm.sign (fr Z A) : ℤ) else 0

variable {Z : Perm α}

noncomputable instance (Z : Perm α) (e : α) (a : ℕ) : Decidable (Per Z e a) := Classical.dec _

lemma per_of_cycle (hZ : Z.IsCycle) {e : α} (he : e ∈ Z.support) {a : ℕ}
    (ha : a < Z.support.card) : Per Z e a := by
  intro t ht1 hta h
  have h1 : Z ^ t = 1 := (hZ.pow_eq_one_iff).2 ⟨e, Perm.mem_support.1 he, h⟩
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [hZ.orderOf] at h2
  have := Nat.le_of_dvd (by omega) h2
  omega

lemma not_per_of_cycle (hZ : Z.IsCycle) {e : α} {a : ℕ} (ha : Z.support.card ≤ a)
    (ha1 : 1 ≤ Z.support.card) : ¬ Per Z e a := by
  intro h
  apply h Z.support.card ha1 ha
  rw [← hZ.orderOf, pow_orderOf_eq_one]; rfl

lemma exits_support : exits Z Z.support = ∅ := by
  ext x; simp [exits]

lemma eq_support_of_inv (hZ : Z.IsCycle) {A : Finset α} (hAW : A ⊆ Z.support) {x : α} (hx : x ∈ A)
    (hex : exits Z A = ∅) : A = Z.support := by
  apply Subset.antisymm hAW
  intro y hy
  obtain ⟨i, hi⟩ := hZ.exists_pow_eq (Perm.mem_support.1 (hAW hx)) (Perm.mem_support.1 hy)
  rw [← hi]
  have hinv : ∀ v ∈ A, Z v ∈ A := by
    intro v hv; by_contra h
    have : v ∈ exits Z A := mem_filter.2 ⟨hv, h⟩
    rw [hex] at this; simp at this
  clear hi
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [pow_succ', Perm.mul_apply]; exact hinv _ ih

/-- The main evaluation of `S` for a cycle. -/
theorem S_cycle (hZ : Z.IsCycle) {B : Finset α} (hB : B ⊆ Z.support) {a : ℕ} (ha : 2 ≤ a) :
    S Z B a = (if Z.support ⊆ B ∧ Z.support.card = a then (Perm.sign Z : ℤ) else 0) +
      (-(-1) ^ a) * ((Z.support.filter fun e => Per Z e a ∧ run Z e a ⊆ B).card : ℤ) := by
  set F := Z.support.filter fun e => Per Z e a ∧ run Z e a ⊆ B with hF
  unfold S
  have hsplit : ∀ A ∈ powersetCard a B,
      (if (exits Z A).card ≤ 1 then (Perm.sign (fr Z A) : ℤ) else 0) =
      (if exits Z A = ∅ then (Perm.sign (fr Z A) : ℤ) else 0) +
      (if (exits Z A).card = 1 then (Perm.sign (fr Z A) : ℤ) else 0) := by
    intro A _
    by_cases h0 : exits Z A = ∅
    · simp [h0]
    · have : (exits Z A).card ≠ 0 := by rwa [Ne, card_eq_zero]
      by_cases h1 : (exits Z A).card = 1
      · simp [h0, h1]
      · have : ¬ (exits Z A).card ≤ 1 := by omega
        simp [h0, h1, this]
  rw [sum_congr rfl hsplit, sum_add_distrib]
  congr 1
  · -- the invariant set
    by_cases hW : Z.support ⊆ B ∧ Z.support.card = a
    · rw [if_pos hW]
      rw [sum_eq_single_of_mem Z.support (mem_powersetCard.2 hW)]
      · rw [if_pos exits_support, suppIn_fr_self]
        intro b hb; by_contra h; exact hb (Perm.mem_support.2 h)
      · intro A hA hne
        rw [if_neg]; intro h
        obtain ⟨hAB, hAc⟩ := mem_powersetCard.1 hA
        obtain ⟨x, hx⟩ : A.Nonempty := by rw [← card_pos]; omega
        exact hne (eq_support_of_inv hZ (hAB.trans hB) hx h)
    · rw [if_neg hW]
      apply sum_eq_zero
      intro A hA
      rw [if_neg]; intro h
      obtain ⟨hAB, hAc⟩ := mem_powersetCard.1 hA
      obtain ⟨x, hx⟩ : A.Nonempty := by rw [← card_pos]; omega
      have := eq_support_of_inv hZ (hAB.trans hB) hx h
      exact hW ⟨this ▸ hAB, this ▸ hAc⟩
  · -- one exit: runs
    rw [← sum_filter]
    have hset : (powersetCard a B).filter (fun A => (exits Z A).card = 1) = F.image (run Z · a) := by
      ext A
      simp only [mem_filter, mem_powersetCard, mem_image, hF]
      constructor
      · rintro ⟨⟨hAB, hAc⟩, h1⟩
        obtain ⟨e, he⟩ := card_eq_one.1 h1
        have hAne : A ≠ Z.support := by
          rintro rfl; rw [exits_support] at he; simp at he
        have hH : ∀ x ∈ A, ∃ k, (Z ^ k) x ∉ A := by
          intro x hx
          obtain ⟨y, hyW, hyA⟩ : ∃ y ∈ Z.support, y ∉ A := by
            by_contra hc; push_neg at hc
            exact hAne (Subset.antisymm (hAB.trans hB) hc)
          obtain ⟨i, hi⟩ := hZ.exists_pow_eq (Perm.mem_support.1 (hB (hAB hx)))
            (Perm.mem_support.1 hyW)
          exact ⟨i, hi ▸ hyA⟩
        obtain ⟨hrun, hper⟩ := eq_run he hH
        rw [hAc] at hrun hper
        have heA : e ∈ A := by
          have : e ∈ exits Z A := by rw [he]; simp
          exact (mem_filter.1 this).1
        exact ⟨e, ⟨hB (hAB heA), hper, hrun ▸ hAB⟩, hrun.symm⟩
      · rintro ⟨e, ⟨heW, hper, hsub⟩, rfl⟩
        exact ⟨⟨hsub, card_run hper⟩, by rw [exits_run hper (by omega)]; simp⟩
    rw [hset, sum_image]
    · rw [sum_congr rfl (fun e he => sign_fr_run (mem_filter.1 he).2.1 ha)]
      simp [mul_comm]
    · intro e he e' he' h
      have h1 := exits_run (mem_filter.1 he).2.1 (by omega : 1 ≤ a)
      have h2 := exits_run (mem_filter.1 he').2.1 (by omega : 1 ≤ a)
      simp only at h; rw [h, h2] at h1
      exact (singleton_inj.1 h1).symm

/-- Count when `B` is the whole support. -/
lemma card_F_full (hZ : Z.IsCycle) {a : ℕ} (ha : a < Z.support.card) :
    (Z.support.filter fun e => Per Z e a ∧ run Z e a ⊆ Z.support).card = Z.support.card := by
  congr 1
  apply filter_true_of_mem
  intro e he
  refine ⟨per_of_cycle hZ he ha, ?_⟩
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_run.1 hv
  rw [← Perm.support_inv, Perm.pow_apply_mem_support, Perm.support_inv]; exact he

/-- Count when `Z` moves everything and `B` misses one point `o`. -/
lemma card_F_avoid (hZ : Z.IsCycle) (hW : Z.support = univ) (o : α) {a : ℕ}
    (ha : a < Fintype.card α) :
    (Z.support.filter fun e => Per Z e a ∧ run Z e a ⊆ univ.erase o).card
      = Fintype.card α - a := by
  have haW : a < Z.support.card := by rw [hW]; exact ha
  have hset : (Z.support.filter fun e => Per Z e a ∧ run Z e a ⊆ univ.erase o) =
      univ \ run Z⁻¹ o a := by
    ext e
    simp only [mem_filter, mem_sdiff, mem_univ, true_and, hW]
    constructor
    · rintro ⟨_, hsub⟩ hr
      obtain ⟨i, hi, rfl⟩ := mem_run.1 hr
      have : (Z⁻¹ ^ i) ((Z⁻¹⁻¹ ^ i) o) ∈ univ.erase o := hsub (mem_run.2 ⟨i, hi, rfl⟩)
      rw [inv_inv, ← Perm.mul_apply, inv_pow, inv_mul_cancel, Perm.one_apply] at this
      simp at this
    · intro hr
      refine ⟨per_of_cycle hZ (by rw [hW]; exact mem_univ e) haW, ?_⟩
      intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_run.1 hv
      rw [mem_erase]; refine ⟨fun h => hr (mem_run.2 ⟨i, hi, ?_⟩), mem_univ _⟩
      rw [inv_inv, ← h, ← Perm.mul_apply, inv_pow, mul_inv_cancel, Perm.one_apply]
  have hper : Per Z⁻¹ o a := by
    apply per_of_cycle hZ.inv
    · rw [Perm.support_inv, hW]; exact mem_univ o
    · rw [Perm.support_inv]; exact haW
  rw [hset, card_sdiff, inter_univ, card_run hper, card_univ]

end Cnt
