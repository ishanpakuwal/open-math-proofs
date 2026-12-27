import Fayers.Final

/-!
# Fayers' Conjecture 4.8

For coprime `s < t` and `0 ≤ a < s`, the average of `|λ| + |μ|` over
`C(s | 0, a) ∩ C(t | 0, a)` is `((s - 1)(t - 1)(s + t - 2a + 1) - 2a² + 2a)/12`.

Cores are Fayers' content definition (`IsCore`). Writing `x`, `y` for the `s`-sets of `λ`, `μ`,
the two conditions say: `y j = x (j + a) - a + s v j` with `v` a 0/1 vector of sum `a`
(the `s` condition, `coreS_iff`), and `y j ≤ x (j + a - t) - a + t` (the `t` condition,
`coreT_iff`). Together they say that `(x, y)` is a raw solution in the sense of `Param.lean`
for the steps `a - t` and `a`, with `u = (y - x(· + a - t) + a - t)/s` a negated composition of
`t - a`. The general averaging theorem `assemble` then applies, with the family of negated
compositions in place of the first family.
-/

open Finset

namespace Fayers

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {s : ℕ} [NeZero s]

/-- negated weak compositions of `n` into `s` parts -/
noncomputable def NegComp (s : ℕ) [NeZero s] (n : ℤ) : Finset (ZMod s → ℤ) :=
  (Comp s n).image (fun k => -k)

lemma mem_NegComp {n : ℤ} {u : ZMod s → ℤ} :
    u ∈ NegComp s n ↔ (∀ j, u j ≤ 0) ∧ ∑ j, u j = -n := by
  unfold NegComp
  rw [mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [mem_Comp] at hk
    refine ⟨fun j => by simp only [Pi.neg_apply]; linarith [hk.1 j], ?_⟩
    simp only [Pi.neg_apply, sum_neg_distrib, hk.2]
  · rintro ⟨h1, h2⟩
    refine ⟨-u, mem_Comp.2 ⟨fun j => by simp only [Pi.neg_apply]; linarith [h1 j], ?_⟩, by simp⟩
    simp only [Pi.neg_apply, sum_neg_distrib, h2, neg_neg]

lemma permClosed_NegComp (n : ℤ) : PermClosed (NegComp s n) := by
  intro u hu σ; rw [mem_NegComp] at hu ⊢
  exact ⟨fun j => hu.1 (σ j), by rw [← hu.2]; exact Equiv.sum_comp σ u⟩

lemma card_NegComp (n : ℤ) : (NegComp s n).card = (Comp s n).card :=
  card_image_of_injective _ neg_injective

lemma moment_NegComp (n : ℤ) (i j : ZMod s) :
    ∑ u ∈ NegComp s n, u i * u j = ∑ k ∈ Comp s n, k i * k j := by
  unfold NegComp
  rw [sum_image (fun a _ b _ h => neg_injective h)]
  simp

/-- The `t` condition in `s`-set coordinates, given the `s` condition. -/
lemma coreT_iff {a t : ℕ} (ha : a < s) (hst : s < t) {l m : Ptn} {x y : ZMod s → ℤ}
    (hx : Valid x) (hy : Valid y) (hl : l.B = maya x) (hm : m.B = maya y)
    {v : ZMod s → ℤ} (hv : v ∈ U01 s a) (hrel : ∀ j, y j = x (j + (a : ℤ)) - a + s * v j) :
    CoreS t 0 a (l, m) ↔ ∀ j, y j ≤ x (j + (((a : ℤ) - t : ℤ) : ZMod s)) - a + t := by
  have ht : (0 : ℤ) < t := by omega
  have hv01 := (mem_U01.1 hv).1
  unfold CoreS
  simp only
  rw [hl, hm, image_maya, image_maya, maya_subset_iff hy (valid_shiftX hx _),
    maya_subset_iff (valid_shiftX hx _) hy]
  simp only [shiftX]
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · subst ha0
    have hv0 : ∀ j, v j = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (s := univ) (f := v)
        (fun j _ => by rcases hv01 j with h' | h' <;> rw [h'] <;> norm_num)).1
        (by rw [(mem_U01.1 hv).2]; simp)
      exact fun j => h j (mem_univ j)
    have hyx : ∀ j, y j = x j := fun j => by rw [hrel j, hv0 j]; simp
    simp only [Nat.cast_zero, zero_sub, Int.zero_emod, Int.cast_zero, sub_zero, add_zero,
      Int.cast_neg, Int.cast_natCast] at *
    constructor
    · rintro ⟨-, h2⟩ j
      have := h2 (j - t)
      rw [hyx, show j - (t : ZMod s) - -(t : ZMod s) = j by ring] at this
      rw [hyx, show j + -(t : ZMod s) = j - t by ring]; linarith
    · intro h
      refine ⟨fun j => by rw [hyx], fun j => ?_⟩
      have := h (j + t)
      rw [hyx, show j + (t : ZMod s) + -(t : ZMod s) = j by ring] at this
      rw [hyx, show j - -(t : ZMod s) = j + t by ring]; linarith
  · have he : ((0 : ℤ) - a) % (t : ℤ) = t - a := by
      rw [show (0 : ℤ) - a = (t - a) + (-1) * t by ring, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [he]
    have c1 : ∀ j : ZMod s, j - (((t : ℤ) - a : ℤ) : ZMod s) = j + (((a : ℤ) - t : ℤ) : ZMod s) := by
      intro j; push_cast; ring
    have c2 : ∀ j : ZMod s, j - (((t : ℤ) - a - t : ℤ) : ZMod s) = j + ((a : ℤ) : ZMod s) := by
      intro j; push_cast; ring
    simp only [c1, c2]
    constructor
    · rintro ⟨h1, -⟩ j; have := h1 j; linarith
    · intro h
      refine ⟨fun j => by have := h j; linarith, fun j => ?_⟩
      rw [hrel j]
      rcases hv01 j with h' | h' <;> rw [h'] <;> push_cast <;> nlinarith

/-- The pair of conditions as a raw solution for the steps `a - t` and `a`. -/
lemma cond48_iff {a t : ℕ} (ha : a < s) (hst : s < t) {l m : Ptn} {x y : ZMod s → ℤ}
    (hx : Valid x) (hy : Valid y) (hn : Normal x y) (hl : l.B = maya x) (hm : m.B = maya y) :
    (CoreS s 0 a (l, m) ∧ CoreS t 0 a (l, m)) ↔
      ∃ u ∈ NegComp s ((t - a : ℕ) : ℤ), ∃ v ∈ U01 s a, Raw ((a : ℤ) - t) a u v x y := by
  have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
  rw [coreS_iff ha hx hy hn hl hm]
  constructor
  · rintro ⟨⟨v, hv, hrel⟩, hT⟩
    have hT' := (coreT_iff ha hst hx hy hl hm hv hrel).1 hT
    have hdvd : ∀ j, (s : ℤ) ∣ y j - x (j + (((a : ℤ) - t : ℤ) : ZMod s)) + ((a : ℤ) - t) := by
      intro j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hy j, hx]; push_cast; ring
    obtain ⟨u, hu⟩ : ∃ u : ZMod s → ℤ, ∀ j,
        (s : ℤ) * u j = y j - x (j + (((a : ℤ) - t : ℤ) : ZMod s)) + ((a : ℤ) - t) :=
      ⟨fun j => (y j - x (j + (((a : ℤ) - t : ℤ) : ZMod s)) + ((a : ℤ) - t)) / s,
        fun j => Int.mul_ediv_cancel' (hdvd j)⟩
    refine ⟨u, mem_NegComp.2 ⟨fun j => ?_, ?_⟩, v, hv, hx, hy, fun j => ⟨?_, hrel j⟩⟩
    · have := hu j; have := hT' j
      by_contra h; push Not at h
      have : (s : ℤ) * u j ≥ s := by nlinarith
      linarith
    · have e : ∑ j, (y j - x (j + (((a : ℤ) - t : ℤ) : ZMod s)) + ((a : ℤ) - t)) =
          s * ((a : ℤ) - t) := by
        rw [sum_add_distrib, sum_sub_distrib, sum_comp_add x, hn.1, hn.2, sum_const, card_univ,
          ZMod.card, nsmul_eq_mul]; ring
      have : (s : ℤ) * ∑ j, u j = s * (-(((t - a : ℕ) : ℤ))) := by
        rw [mul_sum, ← sum_congr rfl (fun j _ => (hu j).symm), e]; push_cast [ha.le.trans hst.le]
        ring
      exact mul_left_cancel₀ hs.ne' this
    · have := hu j; push_cast at this ⊢; linarith
  · rintro ⟨u, hu, v, hv, -, -, hr⟩
    have hrel : ∀ j, y j = x (j + (a : ℤ)) - a + s * v j := fun j => (hr j).2
    refine ⟨⟨v, hv, hrel⟩, (coreT_iff ha hst hx hy hl hm hv hrel).2 fun j => ?_⟩
    have h1 := (hr j).1
    have h2 := (mem_NegComp.1 hu).1 j
    have : (s : ℤ) * u j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le h2
    push_cast at h1 ⊢; linarith

/-- **Fayers, Conjecture 4.8**, with Fayers' content definition of cores. For coprime `s < t`
and `0 ≤ a < s`, the set `C(s | 0, a) ∩ C(t | 0, a)` is finite and nonempty, and the average of
`|λ| + |μ|` over it is `((s - 1)(t - 1)(s + t - 2a + 1) - 2a² + 2a)/12`. -/
theorem fayers_4_8 (s t a : ℕ) (hs : 1 ≤ s) (hst : s < t) (hcop : Nat.Coprime s t) (ha : a < s) :
    ∃ T : Finset (Ptn × Ptn), (∀ p, p ∈ T ↔ IsCore s 0 a p ∧ IsCore t 0 a p) ∧ 0 < T.card ∧
      12 * ∑ p ∈ T, ((p.1.size : ℤ) + p.2.size) =
        (((s : ℤ) - 1) * ((t : ℤ) - 1) * ((s : ℤ) + t - 2 * a + 1) - 2 * (a : ℤ) ^ 2 + 2 * a)
          * T.card := by
  have : NeZero s := ⟨by omega⟩
  have : NeZero t := ⟨by omega⟩
  set n : ℕ := t - a with hndef
  have hn : (n : ℤ) = t - a := by rw [hndef]; push_cast [ha.le.trans hst.le]; ring
  have hδ : IsUnit ((((a : ℤ) - ((a : ℤ) - t)) : ℤ) : ZMod s) := by
    apply unit_of_gcd
    rw [show (a : ℤ) - ((a : ℤ) - t) = (t : ℤ) by ring, Int.gcd_natCast_natCast]
    exact hcop
  obtain ⟨C, hC⟩ := moment2 (permClosed_Comp (s := s) (n : ℤ))
  have hCU : ∀ i j : ZMod s, i ≠ j → ∑ u ∈ NegComp s n, u i * u j = C := fun i j hij => by
    rw [moment_NegComp]; exact hC i j hij
  obtain ⟨CV, hCV⟩ := moment2 (permClosed_U01 (s := s) (a : ℤ))
  obtain ⟨T, hT, hsum, hNM⟩ := assemble hδ
    (fun u hu => by rw [(mem_NegComp.1 hu).2, hn]; ring)
    (fun v hv => (mem_U01.1 hv).2) (permClosed_NegComp _) (permClosed_U01 _) hCU hCV
    (fun p => CoreS s 0 a p ∧ CoreS t 0 a p) (fun p hp => coreS_core hp.1)
    (fun l m x y hx hy hn' hl hm => cond48_iff ha hst hx hy hn' hl hm)
  rw [card_NegComp] at hsum hNM
  refine ⟨T, fun p => by rw [hT, isCore_iff_coreS ha, isCore_iff_coreS (ha.trans hst)],
    T_card_pos (Comp_card_pos n) (U01_card_pos ha.le) hNM, ?_⟩
  have kC := kappa_Comp (s := s) n hC
  have kU := kappa_U01 (s := s) (a : ℤ) hCV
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
    rw [hn] at kC hsum hNM
    linear_combination (s : ℤ) * ((s : ℤ) ^ 2 - 1) * hsum
      + ((s : ℤ) ^ 2 - 1) * (U01 s (a : ℤ)).card * kC
      + ((s : ℤ) ^ 2 - 1) * s * (s + 1) * (Comp s ((t : ℤ) - a)).card * kU
      + ((s : ℤ) ^ 2 - 1) * s * (((s : ℤ) - 1) * (t - a) * (t - a + s) + ((s : ℤ) + 1) * a * (s - a))
        * hNM

lemma size_empty : Ptn.empty.size = 0 := by
  rw [Ptn.size_eq Ptn.empty (N := 0) rfl]; simp

/-- **Fayers, Conjecture 4.8**, exactly as printed: `s ≤ t` coprime, `0 ≤ a < s`. The extra case
`s = t` forces `s = t = 1`, `a = 0`, where the only bicore is the empty pair. -/
theorem fayers_conjecture_4_8 (s t a : ℕ) (hst : s ≤ t) (hcop : Nat.Coprime s t) (ha : a < s) :
    ∃ T : Finset (Ptn × Ptn), (∀ p, p ∈ T ↔ IsCore s 0 a p ∧ IsCore t 0 a p) ∧ 0 < T.card ∧
      12 * ∑ p ∈ T, ((p.1.size : ℤ) + p.2.size) =
        (((s : ℤ) - 1) * ((t : ℤ) - 1) * ((s : ℤ) + t - 2 * a + 1) - 2 * (a : ℤ) ^ 2 + 2 * a)
          * T.card := by
  rcases Nat.lt_or_ge s t with h | h
  · exact fayers_4_8 s t a (by omega) h hcop ha
  · have he : s = t := le_antisymm hst h
    subst he
    have h1 : s = 1 := by simpa using hcop
    subst h1
    have ha0 : a = 0 := by omega
    subst ha0
    refine ⟨{(Ptn.empty, Ptn.empty)}, fun p => ?_, by simp, ?_⟩
    · rw [Finset.mem_singleton, and_self, isCore_one]
    · simp [size_empty]

end Fayers
