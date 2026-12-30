import Mathlib

namespace Heitzig

open Finset

/-! ## Conjecture 12: order accuracy at least 1/2 on the line

Order accuracy (paper, Section 2): of two distinct 2-element subsets `{x,y}`, `{z,w}`, the pair is
represented correctly when `d(x,y) < d(z,w) ⟺ e(fx,fy) < e(fz,fw)`. We count ordered pairs of
distinct 2-subsets; for maps without ties in the image (as below) this is the same proportion. -/

variable {X : Type*} [MetricSpace X] [Fintype X] [DecidableEq X]

/-- the distance of a 2-subset -/
noncomputable def dS (s : Sym2 X) : ℝ := Sym2.lift ⟨fun a b => dist a b, fun a b => dist_comm a b⟩ s
/-- the distance of a 2-subset under a map to the line -/
noncomputable def eS (f : X → ℝ) (s : Sym2 X) : ℝ :=
  Sym2.lift ⟨fun a b => |f a - f b|, fun a b => abs_sub_comm _ _⟩ s

/-- the 2-element subsets -/
def pairs (X : Type*) [Fintype X] [DecidableEq X] : Finset (Sym2 X) :=
  univ.filter (fun s => ¬ s.IsDiag)

/-- ordered pairs of distinct 2-subsets -/
def allPP (X : Type*) [Fintype X] [DecidableEq X] : Finset (Sym2 X × Sym2 X) :=
  (pairs X ×ˢ pairs X).filter (fun st => st.1 ≠ st.2)

open Classical in
/-- number of correctly ordered pairs; the order accuracy is `good f / #allPP` -/
noncomputable def good (f : X → ℝ) : ℕ :=
  ((allPP X).filter (fun st => (dS st.1 < dS st.2 ↔ eS f st.1 < eS f st.2))).card

theorem pow2_sub_inj : ∀ (b a c d : ℕ), b < a → d < c → 2^a - 2^b = 2^c - 2^d → a = c ∧ b = d := by
  intro b
  induction b with
  | zero =>
    intro a c d hab hcd h
    rcases d with _ | d
    · have h1 : 1 ≤ 2^a := Nat.one_le_two_pow
      have h2 : 1 ≤ 2^c := Nat.one_le_two_pow
      have : 2^a = 2^c := by simp at h; omega
      exact ⟨Nat.pow_right_injective le_rfl this, rfl⟩
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have e1 : 2^(a'+1) = 2 * 2^a' := by ring
      have e2 : 2^(c'+1) = 2 * 2^c' := by ring
      have e3 : 2^(d+1) = 2 * 2^d := by ring
      have : 2^d ≤ 2^c' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ 2^a' := Nat.one_le_two_pow
      rw [pow_zero, e1, e2, e3] at h
      omega
  | succ b ih =>
    intro a c d hab hcd h
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have e1 : 2^(a'+1) = 2 * 2^a' := by ring
    have e2 : 2^(c'+1) = 2 * 2^c' := by ring
    have e4 : 2^(b+1) = 2 * 2^b := by ring
    have hb : 2^b ≤ 2^a' := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases d with _ | d
    · have : 1 ≤ 2^c' := Nat.one_le_two_pow
      rw [pow_zero, e1, e2, e4] at h
      omega
    · have e3 : 2^(d+1) = 2 * 2^d := by ring
      have hd : 2^d ≤ 2^c' := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [e1, e2, e3, e4] at h
      have := ih a' c' d (by omega) (by omega) (by omega)
      omega

theorem abs_two_pow_sub (a b : ℕ) (h : b < a) :
    |(2:ℝ)^a - 2^b| = ((2^a - 2^b : ℕ) : ℝ) := by
  have hle : 2^b ≤ 2^a := Nat.pow_le_pow_right (by norm_num) h.le
  rw [Nat.cast_sub hle, abs_of_nonneg]
  · push_cast; ring
  · have : (2:ℝ)^b ≤ 2^a := pow_le_pow_right₀ (by norm_num) h.le
    linarith

/-- distances `|2^a - 2^b|` determine the pair `{a, b}` -/
theorem two_pow_dist_inj (a b c d : ℕ) (hab : a ≠ b) (hcd : c ≠ d)
    (h : |(2:ℝ)^a - 2^b| = |(2:ℝ)^c - 2^d|) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have key : ∀ a b c d : ℕ, b < a → d < c → |(2:ℝ)^a - 2^b| = |(2:ℝ)^c - 2^d| → a = c ∧ b = d := by
    intro a b c d h1 h2 h
    rw [abs_two_pow_sub a b h1, abs_two_pow_sub c d h2] at h
    exact pow2_sub_inj b a c d h1 h2 (by exact_mod_cast h)
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hcd with h2 | h2
  · have := key b a d c h1 h2 (by rw [abs_sub_comm, h, abs_sub_comm]); left; omega
  · have := key b a c d h1 h2 (by rw [abs_sub_comm, h]); right; omega
  · have := key a b d c h1 h2 (by rw [h, abs_sub_comm]); right; omega
  · have := key a b c d h1 h2 h; left; omega

/-- two distinct 2-subsets are swapped by a permutation -/
theorem exists_swap (s t : Sym2 X) (hs : ¬ s.IsDiag) (ht : ¬ t.IsDiag) (hst : s ≠ t) :
    ∃ τ : Equiv.Perm X, s.map τ = t ∧ t.map τ = s := by
  induction s using Sym2.ind with
  | _ x y =>
  induction t using Sym2.ind with
  | _ z w =>
  simp only [Sym2.mk_isDiag_iff] at hs ht
  simp only [ne_eq, Sym2.eq_iff, not_or, not_and] at hst
  simp only [Sym2.map_mk, Sym2.eq_iff]
  have tac : ∀ τ : Equiv.Perm X, ((τ x = z ∧ τ y = w) ∨ (τ x = w ∧ τ y = z)) →
      ((τ z = x ∧ τ w = y) ∨ (τ z = y ∧ τ w = x)) →
      ∃ τ : Equiv.Perm X, ((τ x = z ∧ τ y = w) ∨ (τ x = w ∧ τ y = z)) ∧
        ((τ z = x ∧ τ w = y) ∨ (τ z = y ∧ τ w = x)) := fun τ h1 h2 => ⟨τ, h1, h2⟩
  by_cases hxz : x = z
  · subst hxz
    have hyw : y ≠ w := fun h => hst.1 rfl h
    apply tac (Equiv.swap y w) <;> simp [Equiv.swap_apply_def, *, Ne.symm hs, Ne.symm ht]
  by_cases hxw : x = w
  · subst hxw
    have hyz : y ≠ z := fun h => hst.2 rfl h
    apply tac (Equiv.swap y z) <;> simp [Equiv.swap_apply_def, *, Ne.symm hs, Ne.symm ht]
  by_cases hyz : y = z
  · subst hyz
    apply tac (Equiv.swap x w) <;> simp [Equiv.swap_apply_def, *, Ne.symm hs, Ne.symm ht]
  by_cases hyw : y = w
  · subst hyw
    apply tac (Equiv.swap x z) <;> simp [Equiv.swap_apply_def, *, Ne.symm hs, Ne.symm ht]
  apply tac (Equiv.swap x z * Equiv.swap y w) <;>
    simp [Equiv.swap_apply_def, *, Ne.symm hs, Ne.symm ht, Ne.symm hxz, Ne.symm hxw, Ne.symm hyz, Ne.symm hyw]

section counting
open Classical

noncomputable def fsig (σ : Equiv.Perm X) (x : X) : ℝ := (2:ℝ) ^ ((Fintype.equivFin X (σ x) : ℕ))

theorem eS_mk (f : X → ℝ) (x y : X) : eS f s(x, y) = |f x - f y| := rfl

theorem no_tie (σ : Equiv.Perm X) (s t : Sym2 X) (hs : ¬ s.IsDiag) (ht : ¬ t.IsDiag) (hst : s ≠ t) :
    eS (fsig σ) s ≠ eS (fsig σ) t := by
  induction s using Sym2.ind with
  | _ x y =>
  induction t using Sym2.ind with
  | _ z w =>
  simp only [Sym2.mk_isDiag_iff] at hs ht
  rw [eS_mk, eS_mk]
  intro h
  have inj : ∀ a b : X, a ≠ b → ((Fintype.equivFin X (σ a) : ℕ)) ≠ (Fintype.equivFin X (σ b) : ℕ) := by
    intro a b hab e
    exact hab (σ.injective ((Fintype.equivFin X).injective (Fin.ext e)))
  have back : ∀ a b : X, ((Fintype.equivFin X (σ a) : ℕ)) = (Fintype.equivFin X (σ b) : ℕ) → a = b := by
    intro a b e; by_contra hab; exact inj a b hab e
  rcases two_pow_dist_inj _ _ _ _ (inj x y hs) (inj z w ht) h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hst (by rw [back _ _ h1, back _ _ h2])
  · exact hst (by rw [back _ _ h1, back _ _ h2, Sym2.eq_swap])

theorem eS_shift (σ τ : Equiv.Perm X) (s : Sym2 X) :
    eS (fsig (σ * τ)) s = eS (fsig σ) (s.map τ) := by
  induction s using Sym2.ind with
  | _ x y => rfl

def correct (f : X → ℝ) (st : Sym2 X × Sym2 X) : Prop := (dS st.1 < dS st.2 ↔ eS f st.1 < eS f st.2)

theorem half_count (st : Sym2 X × Sym2 X) (hst : st ∈ allPP X) :
    2 * (univ.filter (fun σ : Equiv.Perm X => correct (fsig σ) st)).card = Fintype.card (Equiv.Perm X) := by
  obtain ⟨s, t⟩ := st
  simp only [allPP, pairs, mem_filter, mem_product, mem_univ, true_and] at hst
  obtain ⟨⟨hs, ht⟩, hne⟩ := hst
  obtain ⟨τ, h1, h2⟩ := exists_swap s t hs ht hne
  have flip : ∀ σ : Equiv.Perm X, correct (fsig (σ * τ)) (s, t) ↔ ¬ correct (fsig σ) (s, t) := by
    intro σ
    simp only [correct, eS_shift, h1, h2]
    have := no_tie σ s t hs ht hne
    rcases lt_or_gt_of_ne this with h | h
    · simp only [h, iff_true, not_lt.mpr h.le, iff_false]
    · simp only [h, iff_true, not_lt.mpr h.le, iff_false, not_not]
  have hcard : (univ.filter (fun σ : Equiv.Perm X => correct (fsig σ) (s, t))).card =
      (univ.filter (fun σ : Equiv.Perm X => ¬ correct (fsig σ) (s, t))).card := by
    apply Finset.card_bij' (fun σ _ => σ * τ) (fun σ _ => σ * τ⁻¹)
    · intro σ hσ; simp only [mem_filter, mem_univ, true_and] at hσ ⊢; rw [flip]; exact not_not.mpr hσ
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      have := flip (σ * τ⁻¹); rw [mul_assoc, inv_mul_cancel, mul_one] at this
      by_contra hc; exact hσ (this.mpr hc)
    · intro σ _; simp [mul_assoc]
    · intro σ _; simp [mul_assoc]
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Equiv.Perm X)))
    (fun σ : Equiv.Perm X => correct (fsig σ) (s, t))
  rw [card_univ] at this
  omega

/-- **Conjecture 12** (Heitzig): every finite metric space maps into the line with order accuracy
at least 1/2, i.e. at least half of all ordered pairs of distinct 2-subsets are ordered correctly. -/
theorem conjecture_12 : ∃ f : X → ℝ, (allPP X).card ≤ 2 * good f := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ σ : Equiv.Perm X, 2 * good (fsig σ) < (allPP X).card := fun σ => hcon _
  have hsum : ∑ σ : Equiv.Perm X, 2 * good (fsig σ) =
      (allPP X).card * Fintype.card (Equiv.Perm X) := by
    have : ∀ σ : Equiv.Perm X, good (fsig σ) =
        ∑ st ∈ allPP X, if correct (fsig σ) st then 1 else 0 := by
      intro σ; unfold good; rw [Finset.card_filter]
      apply Finset.sum_congr rfl; intro st _; unfold correct; split_ifs <;> simp_all
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro st hst
    rw [← half_count st hst, Finset.card_filter, Finset.mul_sum, one_mul]
  have : ∑ σ : Equiv.Perm X, 2 * good (fsig σ) < ∑ σ : Equiv.Perm X, (allPP X).card :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty (fun σ _ => hlt σ)
  rw [hsum, Finset.sum_const, card_univ, smul_eq_mul, mul_comm] at this
  exact lt_irrefl _ this

end counting

end Heitzig
