import Core

open Finset

namespace SC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section fpf
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Fixed-point-free involutions have cycle type `2,2,…,2`. -/
lemma cycleType_fpf (τ : Equiv.Perm α) (hτ : ∀ z, τ (τ z) = z) (hf : ∀ z, τ z ≠ z) (z0 : α) :
    τ.cycleType = Multiset.replicate (Fintype.card α / 2) 2 := by
  have hord : orderOf τ = 2 := by
    apply orderOf_eq_prime
    · ext z; simp [sq, hτ]
    · intro h; apply hf z0; rw [h]; rfl
  obtain ⟨k, hk⟩ := Equiv.Perm.cycleType_prime_order (hord ▸ Nat.prime_two)
  rw [hord] at hk
  have hsupp : τ.support = univ := by
    ext z; simp [Equiv.Perm.mem_support, hf z]
  have hsum := Equiv.Perm.sum_cycleType τ
  rw [hk, hsupp, Multiset.sum_replicate, card_univ, smul_eq_mul] at hsum
  rw [hk, ← hsum]; congr 1; omega

lemma card_fix_fpf (τ ρ : Equiv.Perm α) (hτ : ∀ z, τ (τ z) = z) (hτf : ∀ z, τ z ≠ z)
    (hρ : ∀ z, ρ (ρ z) = z) (hρf : ∀ z, ρ z ≠ z) (z0 : α) :
    (univ.filter (fun π : Part α => permute τ π = π)).card =
      (univ.filter (fun π : Part α => permute ρ π = π)).card := by
  have hc : IsConj τ ρ := by
    rw [Equiv.Perm.isConj_iff_cycleType_eq, cycleType_fpf τ hτ hτf z0, cycleType_fpf ρ hρ hρf z0]
  obtain ⟨c, hc⟩ := isConj_iff.mp hc
  rw [← hc, card_fix_conj]

end fpf

variable (m : ℕ) [NeZero m]

local notation "N" => 2 * m

instance : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩

lemma two_mul_eq_zero (z : ZMod N) (h : 2 * z = 0) : z = 0 ∨ z = (m : ZMod N) := by
  have hm := NeZero.ne m
  have hz : z = ((z.val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val z).symm
  rw [hz] at h
  have h' : ((2 * z.val : ℕ) : ZMod N) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have hlt := ZMod.val_lt z
  obtain ⟨c, hc⟩ := h'
  have : c = 0 ∨ c = 1 := by
    rcases Nat.lt_or_ge c 2 with h2 | h2
    · omega
    · exfalso; nlinarith
  rcases this with rfl | rfl
  · left; rw [hz]; have : z.val = 0 := by omega
    rw [this]; simp
  · right; rw [hz]; congr 1; omega

lemma m_ne_zero : (0 : ZMod N) ≠ (m : ZMod N) := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := NeZero.ne m; omega)] at this
  exact NeZero.ne m this.symm

lemma two_m : (2 : ZMod N) * m = 0 := by
  have : ((2 * m : ℕ) : ZMod N) = 0 := ZMod.natCast_self _
  push_cast at this; exact this

lemma refl1_fpf (z : ZMod N) : refl N 1 z ≠ z := by
  intro h
  change 1 - z = z at h
  have h2 : (1 : ZMod N) = 2 * z := by linear_combination h
  have := congrArg (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)) h2
  rw [map_one, map_mul, map_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul] at this
  exact one_ne_zero this

/-- `N(t,0) = N(t-1,2)` on `ZMod (2m)`: reflections through a vertex and through an edge fix
equally many partitions. -/
theorem card_fix_refl0_refl1 :
    (univ.filter (fun π : Part (ZMod N) => permute (refl N 0) π = π)).card =
      (univ.filter (fun π : Part (ZMod N) => permute (refl N 1) π = π)).card := by
  have hpq := m_ne_zero m
  have h2m := two_m m
  have hmlt : m < N := by have := NeZero.ne m; omega
  have hmval : (m : ZMod N).val = m := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmlt]
  have hσ : ∀ z, refl N 0 (refl N 0 z) = z := fun z => by simp [refl]
  have hσp : refl N 0 0 = 0 := by simp [refl]
  have hσq : refl N 0 (m : ZMod N) = m := by
    change 0 - (m : ZMod N) = m; linear_combination -h2m
  have ho : ∀ z, z ≠ 0 → z ≠ (m : ZMod N) →
      decide ((refl N 0 z).val < m) = !decide (z.val < m) := by
    intro z h0 hm
    change decide ((0 - z).val < m) = _
    rw [zero_sub, ZMod.neg_val, if_neg h0]
    have hlt := ZMod.val_lt z
    have hne : z.val ≠ m := by
      intro h; apply hm; rw [← ZMod.natCast_zmod_val z, h]
    have hpos : z.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    by_cases hz : z.val < m
    · simp only [hz, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
    · simp only [hz, decide_false, Bool.not_false, decide_eq_true_eq]; omega
  rw [card_fix_swap (p := (0 : ZMod N)) (q := (m : ZMod N)) (o := fun z => decide (z.val < m))
    hpq (refl N 0) hσ hσp hσq ho]
  have hsm := swap_mul_apply (hpq := hpq) (σ := refl N 0) (hσ := hσ) (hσp := hσp) (hσq := hσq)
  have hneg : ∀ z : ZMod N, refl N 0 z = -z := fun z => by simp [refl]
  have hmm : -(m : ZMod N) = m := by linear_combination -h2m
  apply card_fix_fpf _ _ _ _ _ (refl1_fpf m) 0
  · intro z
    rw [hsm, hsm]
    by_cases h0 : z = 0
    · simp [h0, hpq.symm]
    by_cases h1 : z = (m : ZMod N)
    · simp [h1, hpq.symm]
    have n0 : -z ≠ 0 := neg_ne_zero.mpr h0
    have n1 : -z ≠ (m : ZMod N) := by
      intro h; apply h1; rw [← hmm, ← h, neg_neg]
    simp only [h0, h1, if_false, hneg, n0, n1, neg_neg]
  · intro z
    rw [hsm]
    by_cases h0 : z = 0
    · simp [h0, hpq.symm]
    by_cases h1 : z = (m : ZMod N)
    · simp [h1, hpq, hpq.symm]
    simp only [h0, h1, if_false, hneg]
    intro h
    rcases two_mul_eq_zero m z (by linear_combination -h) with h | h
    · exact h0 h
    · exact h1 h
  · intro z; simp [refl]

/-- Every reflection fixes as many partitions as `x ↦ 1 - x`, for even `n = 2m`. -/
lemma hrefl_even (a : ZMod N) :
    (univ.filter (fun π : Part (ZMod N) => permute (refl N a) π = π)).card =
      (univ.filter (fun π : Part (ZMod N) => permute (refl N 1) π = π)).card := by
  have ha : a = ((a.val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val a).symm
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' a.val
  · have := card_fix_refl_shift N 0 (k : ZMod N)
    rw [show (0 : ZMod N) + 2 * k = a by rw [ha, hk]; push_cast; ring] at this
    rw [this, card_fix_refl0_refl1]
  · have := card_fix_refl_shift N 1 (k : ZMod N)
    rw [show (1 : ZMod N) + 2 * k = a by rw [ha, hk]; push_cast; ring] at this
    rw [this]

open Classical in
theorem main_even :
    (univ.filter (fun O : MulAction.orbitRel.Quotient (Multiplicative (ZMod N)) (Part (ZMod N)) =>
        ∀ π : Part (ZMod N), (Quotient.mk _ π : MulAction.orbitRel.Quotient _ _) = O →
          permute (compl N) π ∈ MulAction.orbit (Multiplicative (ZMod N)) π)).card =
      (univ.filter (fun π : Part (ZMod N) => permute (compl N) π = π)).card :=
  main_of_refl N (hrefl_even m)

open Classical in
/-- **Callan–Smiley, Concluding Remark 2.** For every `n ≥ 1`, the number of rotation classes of
set partitions of `ZMod n` that are closed under complementation `x ↦ 1 - x` equals the number of
set partitions fixed by complementation. -/
theorem main (n : ℕ) [NeZero n] :
    (univ.filter (fun O : MulAction.orbitRel.Quotient (Multiplicative (ZMod n)) (Part (ZMod n)) =>
        ∀ π : Part (ZMod n), (Quotient.mk _ π : MulAction.orbitRel.Quotient _ _) = O →
          permute (compl n) π ∈ MulAction.orbit (Multiplicative (ZMod n)) π)).card =
      (univ.filter (fun π : Part (ZMod n) => permute (compl n) π = π)).card := by
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by obtain ⟨k, hk⟩ := h; omega⟩
    have : NeZero m := ⟨by have := NeZero.ne (2 * m); omega⟩
    exact main_even m
  · exact main_odd n h

end SC


