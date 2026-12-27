import Fayers.Assemble

/-!
# Fayers' Conjectures 4.6 and 4.7

M. Fayers, *Simultaneous core multipartitions*, European J. Combin. 76 (2019), arXiv:1709.00079.

**Stage 1 definition.** For `s ≥ 1`, membership of a bipartition in `C(s | c, d)` is *defined*
here by the beta-set condition of Fayers' Proposition 2.7(2), and membership in `C(0 | c, d)` by
Proposition 2.7(1). (Fayers defines `C(s | c)` through the `(s | c)`-content; the equivalence is his
Proposition 2.7, which is not formalised in this file.)
-/

open Finset

namespace Fayers

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `(λ, μ) ∈ C(s | c, d)` for `s ≥ 1`, by Fayers' Proposition 2.7(2):
`B^λ_e ⊇ B^μ ⊇ B^λ_{e - s}` where `e` is the residue of `c - d` modulo `s`. -/
def CoreS (s : ℕ) (c d : ℤ) (p : Ptn × Ptn) : Prop :=
  p.2.B ⊆ (· + (c - d) % (s : ℤ)) '' p.1.B ∧ (· + ((c - d) % (s : ℤ) - s)) '' p.1.B ⊆ p.2.B

/-- `(λ, μ) ∈ C(0 | c, d)`, by Fayers' Proposition 2.7(1). -/
def Core0 (c d : ℤ) (p : Ptn × Ptn) : Prop :=
  if c ≤ d then (· + c) '' p.1.B ⊆ (· + d) '' p.2.B else (· + d) '' p.2.B ⊆ (· + c) '' p.1.B

variable {s : ℕ} [NeZero s]

lemma coreS_core {c d : ℤ} {p : Ptn × Ptn} (h : CoreS s c d p) :
    (∀ y ∈ p.1.B, y - s ∈ p.1.B) ∧ (∀ y ∈ p.2.B, y - s ∈ p.2.B) := by
  set e := (c - d) % (s : ℤ)
  have h1 : ∀ y ∈ p.1.B, y - s ∈ p.1.B := by
    intro y hy
    have : y + (e - s) ∈ p.2.B := h.2 ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hze⟩ := h.1 this
    simp only at hze
    rw [show y - s = z by linarith]; exact hz
  refine ⟨h1, fun z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := h.1 hz
  exact h.2 ⟨w, hw, by simp only; ring⟩

lemma image_add_zero (S : Set ℤ) : (· + (0 : ℤ)) '' S = S := by simp

/-- Proposition 4.4, in s-set form. -/
lemma coreS_iff {a : ℕ} (ha : a < s) {l m : Ptn} {x y : ZMod s → ℤ} (hx : Valid x)
    (hy : Valid y) (hn : Normal x y) (hl : l.B = maya x) (hm : m.B = maya y) :
    CoreS s 0 a (l, m) ↔ ∃ u ∈ U01 s a, ∀ j, y j = x (j + (a : ℤ)) - a + s * u j := by
  have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
  set e := ((0 : ℤ) - a) % (s : ℤ) with he
  have heZ : ((e : ℤ) : ZMod s) = -(a : ZMod s) := by
    rw [he, ZMod.intCast_mod]; push_cast; ring
  unfold CoreS
  rw [show ((0 : ℤ) - (a : ℤ)) % (s : ℤ) = e from rfl]
  simp only []
  rw [hl, hm, image_maya, image_maya, maya_subset_iff hy (valid_shiftX hx _),
    maya_subset_iff (valid_shiftX hx _) hy]
  simp only [shiftX]
  have hj1 : ∀ j : ZMod s, j - ((e : ℤ) : ZMod s) = j + ((a : ℤ) : ZMod s) := by
    intro j; rw [heZ]; push_cast; ring
  have hj2 : ∀ j : ZMod s, j - ((e - s : ℤ) : ZMod s) = j + ((a : ℤ) : ZMod s) := by
    intro j; push_cast; rw [heZ]; simp
  simp only [hj1, hj2]
  -- d j = y j - x (j + a) + a is divisible by s, and sums to s a
  have hdvd : ∀ j, (s : ℤ) ∣ y j - x (j + (a : ℤ)) + a := by
    intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hy j, hx]; push_cast; ring
  have hsum : ∑ j, (y j - x (j + (a : ℤ)) + a) = s * a := by
    rw [sum_add_distrib, sum_sub_distrib, sum_comp_add x, hn.1, hn.2, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul]; ring
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · -- a = 0: then y = x
    subst ha0
    have he0 : e = 0 := by simp [he]
    rw [he0]
    simp only [Nat.cast_zero, Int.cast_zero, add_zero, sub_zero, zero_sub] at hsum ⊢
    constructor
    · rintro ⟨h1, h2⟩
      have hz : ∀ j ∈ univ, y j - x j = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonpos (s := univ) (f := fun j => y j - x j)
          (fun j _ => by have := h1 j; linarith)).1 (by rw [hsum, mul_zero])
        exact this
      refine ⟨0, mem_U01.2 ⟨fun j => Or.inl rfl, by simp⟩, fun j => ?_⟩
      have := hz j (mem_univ j); simp; linarith
    · rintro ⟨u, hu, hrel⟩
      have hu0 : ∀ j, u j = 0 := by
        have h := (mem_U01.1 hu)
        have := (Finset.sum_eq_zero_iff_of_nonneg (s := univ) (f := u)
          (fun j _ => by rcases h.1 j with h' | h' <;> rw [h'] <;> norm_num)).1 (by
            simpa using h.2)
        exact fun j => this j (mem_univ j)
      refine ⟨fun j => ?_, fun j => ?_⟩ <;> (rw [hrel j, hu0 j]; try linarith)
  · have he1 : e = s - a := by
      rw [he, show (0 : ℤ) - a = (s - a) + (-1) * s by ring, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [he1]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => (y j - x (j + (a : ℤ)) + a) / s, mem_U01.2 ⟨fun j => ?_, ?_⟩, fun j => ?_⟩
      · obtain ⟨q, hq⟩ := hdvd j
        rw [hq, Int.mul_ediv_cancel_left _ hs.ne']
        have b1 := h1 j; have b2 := h2 j
        have : 0 ≤ (s : ℤ) * q := by rw [← hq]; linarith
        have : (s : ℤ) * q ≤ s := by rw [← hq]; linarith
        have : 0 ≤ q := by nlinarith
        have : q ≤ 1 := by nlinarith
        omega
      · have : (s : ℤ) * ∑ j, (y j - x (j + (a : ℤ)) + a) / s = s * a := by
          rw [mul_sum, ← hsum]
          exact sum_congr rfl (fun j _ => Int.mul_ediv_cancel' (hdvd j))
        exact mul_left_cancel₀ hs.ne' this
      · rw [Int.mul_ediv_cancel' (hdvd j)]; ring
    · rintro ⟨u, hu, hrel⟩
      have h := mem_U01.1 hu
      refine ⟨fun j => ?_, fun j => ?_⟩ <;> rw [hrel j] <;>
        rcases h.1 j with h' | h' <;> rw [h'] <;> linarith

lemma core0_iff (b : ℕ) {l m : Ptn} {x y : ZMod s → ℤ} (hx : Valid x)
    (hy : Valid y) (hn : Normal x y) (hl : l.B = maya x) (hm : m.B = maya y) :
    Core0 0 b (l, m) ↔ ∃ v ∈ Comp s b, ∀ j, y j = x (j + (b : ℤ)) - b + s * v j := by
  have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
  unfold Core0
  rw [if_pos (by positivity)]
  simp only
  rw [image_add_zero, hl, hm, image_maya, maya_subset_iff hx (valid_shiftX hy _)]
  simp only [shiftX]
  have hdvd : ∀ j, (s : ℤ) ∣ y j - x (j + (b : ℤ)) + b := by
    intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hy j, hx]; push_cast; ring
  have hsum : ∑ j, (y j - x (j + (b : ℤ)) + b) = s * b := by
    rw [sum_add_distrib, sum_sub_distrib, sum_comp_add x, hn.1, hn.2, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul]; ring
  constructor
  · intro h
    have h' : ∀ i, x (i + (b : ℤ)) ≤ y i + b := by
      intro i; have := h (i + (b : ℤ)); simp only [add_sub_cancel_right] at this; exact this
    refine ⟨fun j => (y j - x (j + (b : ℤ)) + b) / s, mem_Comp.2 ⟨fun j => ?_, ?_⟩, fun j => ?_⟩
    · obtain ⟨q, hq⟩ := hdvd j
      rw [hq, Int.mul_ediv_cancel_left _ hs.ne']
      have : 0 ≤ (s : ℤ) * q := by rw [← hq]; linarith [h' j]
      nlinarith
    · have : (s : ℤ) * ∑ j, (y j - x (j + (b : ℤ)) + b) / s = s * b := by
        rw [mul_sum, ← hsum]
        exact sum_congr rfl (fun j _ => Int.mul_ediv_cancel' (hdvd j))
      exact mul_left_cancel₀ hs.ne' this
    · rw [Int.mul_ediv_cancel' (hdvd j)]; ring
  · rintro ⟨v, hv, hrel⟩ j
    have := hrel (j - (b : ℤ))
    rw [sub_add_cancel] at this
    have h0 := (mem_Comp.1 hv).1 (j - (b : ℤ))
    have : 0 ≤ (s : ℤ) * v (j - (b : ℤ)) := by positivity
    linarith


lemma raw_iff {a b : ℤ} {u v x y : ZMod s → ℤ} (hx : Valid x) (hy : Valid y) :
    Raw a b u v x y ↔ (∀ j, y j = x (j + a) - a + s * u j) ∧ (∀ j, y j = x (j + b) - b + s * v j) :=
  ⟨fun h => ⟨fun j => (h.2.2 j).1, fun j => (h.2.2 j).2⟩, fun h => ⟨hx, hy, fun j => ⟨h.1 j, h.2 j⟩⟩⟩

lemma U01_card_pos {a : ℕ} (ha : a ≤ s) : 0 < (U01 s (a : ℤ)).card := by
  apply card_pos.2
  refine ⟨fun j => if j.val < a then 1 else 0, mem_U01.2 ⟨fun j => by split_ifs <;> simp, ?_⟩⟩
  rw [sum_boole]
  have : (univ.filter fun j : ZMod s => j.val < a).card = (range a).card := by
    apply card_nbij' (fun j : ZMod s => j.val) (fun k : ℕ => (k : ZMod s))
    · intro j hj; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hj
      simpa using hj
    · intro k hk; simp only [coe_range, Set.mem_Iio] at hk
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      rw [ZMod.val_cast_of_lt (by omega)]; exact hk
    · intro j _; exact ZMod.natCast_zmod_val j
    · intro k hk; simp only [coe_range, Set.mem_Iio] at hk
      exact ZMod.val_cast_of_lt (by omega)
  rw [this, card_range]

lemma Comp_card_pos (b : ℕ) : 0 < (Comp s (b : ℤ)).card := by
  apply card_pos.2
  refine ⟨fun j => if j = 0 then (b : ℤ) else 0, mem_Comp.2 ⟨fun j => by split_ifs <;> simp, ?_⟩⟩
  rw [sum_ite_eq' univ (0 : ZMod s), if_pos (mem_univ _)]

lemma T_card_pos {N M Tc : ℕ} (hN : 0 < N) (hM : 0 < M) (h : (N : ℤ) * M = s * Tc) : 0 < Tc := by
  have : (0 : ℤ) < N * M := by positivity
  rw [h] at this
  have : (0 : ℤ) < Tc := by
    by_contra h'; push Not at h'
    have : (s : ℤ) * Tc ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h'
    linarith
  exact_mod_cast this

/-- **Fayers, Conjecture 4.6.** For `0 ≤ a, b < s` with `gcd(s, a - b) = 1`, the average of
`|λ| + |μ|` over `C(s | 0, a) ∩ C(s | 0, b)` is `(s + 1)(a(s - a) + b(s - b) + 1 - s)/12`. -/
theorem fayers_conjecture_4_6 (s : ℕ) (hs : 1 ≤ s) (a b : ℕ) (ha : a < s) (hb : b < s)
    (hg : Int.gcd (s : ℤ) ((a : ℤ) - b) = 1) :
    ∃ T : Finset (Ptn × Ptn), (∀ p, p ∈ T ↔ CoreS s 0 a p ∧ CoreS s 0 b p) ∧ 0 < T.card ∧
      12 * ∑ p ∈ T, ((p.1.size : ℤ) + p.2.size) =
        ((s : ℤ) + 1) * ((a : ℤ) * (s - a) + (b : ℤ) * (s - b) + 1 - s) * T.card := by
  have : NeZero s := ⟨by omega⟩
  have hδ : IsUnit ((((b : ℤ) - a) : ℤ) : ZMod s) := by
    apply unit_of_gcd; rw [← Int.gcd_neg, neg_sub]; exact hg
  obtain ⟨CU, hCU⟩ := moment2 (permClosed_U01 (s := s) (a : ℤ))
  obtain ⟨CV, hCV⟩ := moment2 (permClosed_U01 (s := s) (b : ℤ))
  obtain ⟨T, hT, hsum, hNM⟩ := assemble hδ (fun u hu => (mem_U01.1 hu).2)
    (fun v hv => (mem_U01.1 hv).2) (permClosed_U01 _) (permClosed_U01 _) hCU hCV
    (fun p => CoreS s 0 a p ∧ CoreS s 0 b p) (fun p hp => coreS_core hp.1)
    (fun l m x y hx hy hn hl hm => by
      rw [coreS_iff ha hx hy hn hl hm, coreS_iff hb hx hy hn hl hm]
      constructor
      · rintro ⟨⟨u, hu, h1⟩, ⟨v, hv, h2⟩⟩; exact ⟨u, hu, v, hv, (raw_iff hx hy).2 ⟨h1, h2⟩⟩
      · rintro ⟨u, hu, v, hv, hr⟩
        exact ⟨⟨u, hu, ((raw_iff hx hy).1 hr).1⟩, ⟨v, hv, ((raw_iff hx hy).1 hr).2⟩⟩)
  refine ⟨T, hT, T_card_pos (U01_card_pos ha.le) (U01_card_pos hb.le) hNM, ?_⟩
  have kU := kappa_U01 (s := s) (a : ℤ) hCU
  have kV := kappa_U01 (s := s) (b : ℤ) hCV
  rcases Nat.lt_or_ge s 2 with hs1 | hs2
  · have hs1' : s = 1 := by omega
    subst hs1'
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    push_cast at hsum ⊢; linarith
  · have hne : ((s : ℤ) * (s - 1)) ≠ 0 := by
      have : (2 : ℤ) ≤ s := by exact_mod_cast hs2
      exact mul_ne_zero (by omega) (by omega)
    apply mul_left_cancel₀ hne
    linear_combination ((s : ℤ) - 1) * hsum + ((s : ℤ) ^ 2 - 1) * (U01 s (b : ℤ)).card * kU
      + ((s : ℤ) ^ 2 - 1) * (U01 s (a : ℤ)).card * kV
      + ((s : ℤ) ^ 2 - 1) * ((a : ℤ) * (s - a) + (b : ℤ) * (s - b)) * hNM

/-- **Fayers, Conjecture 4.7.** For `0 ≤ a < s`, `b ≥ 0` with `gcd(s, a - b) = 1`, the average of
`|λ| + |μ|` over `C(s | 0, a) ∩ C(0 | 0, b)` is
`((s + 1) a (s - a) + (s - 1)(b - 1)(b + s + 1))/12`. -/
theorem fayers_conjecture_4_7 (s : ℕ) (hs : 1 ≤ s) (a b : ℕ) (ha : a < s)
    (hg : Int.gcd (s : ℤ) ((a : ℤ) - b) = 1) :
    ∃ T : Finset (Ptn × Ptn), (∀ p, p ∈ T ↔ CoreS s 0 a p ∧ Core0 0 b p) ∧ 0 < T.card ∧
      12 * ∑ p ∈ T, ((p.1.size : ℤ) + p.2.size) =
        (((s : ℤ) + 1) * a * (s - a) + ((s : ℤ) - 1) * ((b : ℤ) - 1) * (b + s + 1)) * T.card := by
  have : NeZero s := ⟨by omega⟩
  have hδ : IsUnit ((((b : ℤ) - a) : ℤ) : ZMod s) := by
    apply unit_of_gcd; rw [← Int.gcd_neg, neg_sub]; exact hg
  obtain ⟨CU, hCU⟩ := moment2 (permClosed_U01 (s := s) (a : ℤ))
  obtain ⟨CV, hCV⟩ := moment2 (permClosed_Comp (s := s) (b : ℤ))
  obtain ⟨T, hT, hsum, hNM⟩ := assemble hδ (fun u hu => (mem_U01.1 hu).2)
    (fun v hv => (mem_Comp.1 hv).2) (permClosed_U01 _) (permClosed_Comp _) hCU hCV
    (fun p => CoreS s 0 a p ∧ Core0 0 b p) (fun p hp => coreS_core hp.1)
    (fun l m x y hx hy hn hl hm => by
      rw [coreS_iff ha hx hy hn hl hm, core0_iff b hx hy hn hl hm]
      constructor
      · rintro ⟨⟨u, hu, h1⟩, ⟨v, hv, h2⟩⟩; exact ⟨u, hu, v, hv, (raw_iff hx hy).2 ⟨h1, h2⟩⟩
      · rintro ⟨u, hu, v, hv, hr⟩
        exact ⟨⟨u, hu, ((raw_iff hx hy).1 hr).1⟩, ⟨v, hv, ((raw_iff hx hy).1 hr).2⟩⟩)
  refine ⟨T, hT, T_card_pos (U01_card_pos ha.le) (Comp_card_pos b) hNM, ?_⟩
  have kU := kappa_U01 (s := s) (a : ℤ) hCU
  have kV := kappa_Comp (s := s) b hCV
  rcases Nat.lt_or_ge s 2 with hs1 | hs2
  · have hs1' : s = 1 := by omega
    subst hs1'
    have ha0 : a = 0 := by omega
    subst ha0
    push_cast at hsum ⊢; linarith
  · have hne : ((s : ℤ) ^ 2 * ((s : ℤ) ^ 2 - 1)) ≠ 0 := by
      have : (2 : ℤ) ≤ s := by exact_mod_cast hs2
      have : (0 : ℤ) < (s : ℤ) ^ 2 - 1 := by nlinarith
      positivity
    apply mul_left_cancel₀ hne
    linear_combination (s : ℤ) * ((s : ℤ) ^ 2 - 1) * hsum
      + ((s : ℤ) ^ 2 - 1) * s * (s + 1) * (Comp s (b : ℤ)).card * kU
      + ((s : ℤ) ^ 2 - 1) * (U01 s (a : ℤ)).card * kV
      + ((s : ℤ) ^ 2 - 1) * s * (((s : ℤ) + 1) * a * (s - a) + ((s : ℤ) - 1) * b * (b + s)) * hNM

end Fayers
