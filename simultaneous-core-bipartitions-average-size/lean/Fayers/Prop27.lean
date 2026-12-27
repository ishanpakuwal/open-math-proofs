import Fayers.Content

/-!
# Proposition 2.7 of Fayers, from the content definition

We prove, for the charges used in Conjectures 4.6 and 4.7, that Fayers' content definition
(`IsCore`) agrees with the beta-set conditions (`CoreS`, `Core0`) used in stage 1.
-/

open Finset

namespace Fayers

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {s : ℕ}

lemma content2_ext {c d : ℤ} {p q : Ptn × Ptn}
    (h : ∀ r, ((q.1.content s c).count r : ℤ) + (q.2.content s d).count r =
      (p.1.content s c).count r + (p.2.content s d).count r) :
    content2 s c d q = content2 s c d p := by
  unfold content2; ext r; rw [Multiset.count_add, Multiset.count_add]; exact_mod_cast h r

lemma size_of_content {c d : ℤ} {p q : Ptn × Ptn} (h : content2 s c d q = content2 s c d p) :
    q.1.size + q.2.size = p.1.size + p.2.size := by
  have := congrArg Multiset.card h
  unfold content2 at this
  rwa [Multiset.card_add, Multiset.card_add, card_content, card_content, card_content,
    card_content] at this

lemma cc_of_content {c d : ℤ} {p q : Ptn × Ptn} (h : content2 s c d q = content2 s c d p)
    (r : ZMod s) :
    cc s q.1 (r - c) + cc s q.2 (r - d) = cc s p.1 (r - c) + cc s p.2 (r - d) := by
  have h1 := congrArg (fun M => ((Multiset.count r M : ℕ) : ℤ)) h
  have h2 := congrArg (fun M => ((Multiset.count (r + 1) M : ℕ) : ℤ)) h
  unfold content2 at h1 h2
  simp only [Multiset.count_add, Nat.cast_add] at h1 h2
  rw [← count_sub_count, ← count_sub_count, ← count_sub_count, ← count_sub_count]
  linarith

lemma eq_of_B_subset {l m : Ptn} (h : l.B ⊆ m.B) : l = m := by
  obtain ⟨N1, hN1⟩ := l.fin
  obtain ⟨N2, hN2⟩ := m.fin
  have hl : l.f (N1 + N2) = 0 := l.eq_zero_of_ge hN1 (by omega)
  have hm : m.f (N1 + N2) = 0 := m.eq_zero_of_ge hN2 (by omega)
  have hsub : (range (N1 + N2)).image l.beta ⊆ (range (N1 + N2)).image m.beta := by
    intro y hy
    rw [← l.window hl] at hy; rw [← m.window hm]
    exact ⟨h hy.1, hy.2⟩
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injective _ l.beta_strictAnti.injective,
      card_image_of_injective _ m.beta_strictAnti.injective])
  apply Ptn.eq_of_B_eq
  ext y
  by_cases hy : -((N1 + N2 : ℕ) : ℤ) ≤ y
  · have e1 := l.window hl y
    have e2 := m.window hm y
    rw [heq] at e1
    constructor
    · intro h'; exact (e2.2 (e1.1 ⟨h', hy⟩)).1
    · intro h'; exact (e1.2 (e2.1 ⟨h', hy⟩)).1
  · push Not at hy
    exact ⟨fun _ => m.mem_B_of_lt hm hy, fun _ => l.mem_B_of_lt hl hy⟩

lemma G_one [NeZero s] (r : ZMod s) (L : ℤ) : G s r L (L + s) = 1 := by
  rw [G_period r le_rfl, G_self]; ring

lemma not_mem_swap {l l' : Ptn} {p q : ℤ} (h' : l'.B = insert q (l.B \ {p})) (hpq : p ≠ q) :
    p ∉ l'.B := by
  rw [h']; rintro (h | ⟨_, h⟩)
  · exact hpq h
  · exact h rfl

lemma mem_swap {l l' : Ptn} {p q : ℤ} (h' : l'.B = insert q (l.B \ {p})) : q ∈ l'.B := by
  rw [h']; exact Set.mem_insert _ _

lemma aux_T {e u : ℤ} (hu : u = 0 ∨ u = 1) : 0 ≤ e ^ 2 - u * e := by
  rcases hu with h | h <;> rw [h] <;> nlinarith [sq_nonneg e]

lemma aux_nonneg {e u : ℤ} (hu : u = 0 ∨ u = 1) (h : e ^ 2 - u * e = 0) : 0 ≤ e := by
  rcases hu with h' | h' <;> rw [h'] at h <;> nlinarith [sq_nonneg e]

/-- **Proposition 2.7(2)** for charge `(0, a)`, `0 ≤ a < s`: Fayers' content definition agrees
with the beta-set condition `B^λ_e ⊇ B^μ ⊇ B^λ_{e-s}`. -/
theorem isCore_iff_coreS [NeZero s] {a : ℕ} (ha : a < s) (p : Ptn × Ptn) :
    IsCore s 0 a p ↔ CoreS s 0 a p := by
  obtain ⟨l, m⟩ := p
  have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
  constructor
  · intro hc
    -- the first component is an s-core
    have hl : ∀ y ∈ l.B, y - s ∈ l.B := by
      by_contra hn; push Not at hn
      obtain ⟨y, hy, hys⟩ := hn
      obtain ⟨l1, h1⟩ := exists_swap l hy hys
      have hm0 : m.beta 0 ∈ m.B := ⟨0, rfl⟩
      obtain ⟨m1, h2⟩ := exists_swap m hm0 (top_not_mem m hs)
      have heq := hc (l1, m1) (content2_ext fun r => by
        simp only
        rw [move_count hy hys h1 0 r (L := y - s + 0 + 1) (by omega) (le_refl _),
          move_count hm0 (top_not_mem m hs) h2 (a : ℤ) r (L := m.beta 0 + a + 1) (le_refl _)
            (by omega),
          show y + 0 + 1 = (y - s + 0 + 1) + s by ring, G_one, G_self,
          show m.beta 0 + s + a + 1 = (m.beta 0 + a + 1) + s by ring, G_one, G_self]
        ring)
      have : l1 = l := congrArg Prod.fst heq
      exact not_mem_swap h1 (show y ≠ y - s by omega) (this ▸ hy)
    -- the second component is an s-core
    have hm : ∀ y ∈ m.B, y - s ∈ m.B := by
      by_contra hn; push Not at hn
      obtain ⟨y, hy, hys⟩ := hn
      obtain ⟨m1, h2⟩ := exists_swap m hy hys
      have hl0 : l.beta 0 ∈ l.B := ⟨0, rfl⟩
      obtain ⟨l1, h1⟩ := exists_swap l hl0 (top_not_mem l hs)
      have heq := hc (l1, m1) (content2_ext fun r => by
        simp only
        rw [move_count hl0 (top_not_mem l hs) h1 0 r (L := l.beta 0 + 0 + 1) (le_refl _)
            (by omega),
          move_count hy hys h2 (a : ℤ) r (L := y - s + a + 1) (by omega) (le_refl _),
          show y + a + 1 = (y - s + a + 1) + s by ring, G_one, G_self,
          show l.beta 0 + s + 0 + 1 = (l.beta 0 + 0 + 1) + s by ring, G_one, G_self]
        ring)
      have : m1 = m := congrArg Prod.snd heq
      exact not_mem_swap h2 (show y ≠ y - s by omega) (this ▸ hy)
    obtain ⟨x, hx, hBx⟩ := exists_sset l hl
    obtain ⟨y, hy, hBy⟩ := exists_sset m hm
    have hn : Normal x y := ⟨(size_of_maya l hx hBx).1, (size_of_maya m hy hBy).1⟩
    rw [coreS_iff ha hx hy hn hBx hBy]
    by_contra hne
    have hdvd : ∀ j, (s : ℤ) ∣ y j - x (j + (a : ℤ)) + a := by
      intro j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hy j, hx]; push_cast; ring
    obtain ⟨w, hw⟩ : ∃ w : ZMod s → ℤ, ∀ j, (s : ℤ) * w j = y j - x (j + (a : ℤ)) + a :=
      ⟨fun j => (y j - x (j + (a : ℤ)) + a) / s, fun j => Int.mul_ediv_cancel' (hdvd j)⟩
    have hsum : ∑ j, w j = a := by
      have e : ∑ j, (y j - x (j + (a : ℤ)) + a) = s * a := by
        rw [sum_add_distrib, sum_sub_distrib, sum_comp_add x, hn.1, hn.2, sum_const, card_univ,
          ZMod.card, nsmul_eq_mul]; ring
      have : (s : ℤ) * ∑ j, w j = s * a := by
        rw [mul_sum, ← e]; exact sum_congr rfl (fun j _ => hw j)
      exact mul_left_cancel₀ hs.ne' this
    have hbad : ∃ j0, w j0 ≠ 0 ∧ w j0 ≠ 1 := by
      by_contra h; push Not at h
      apply hne
      refine ⟨w, mem_U01.2 ⟨fun j => ?_, hsum⟩, fun j => ?_⟩
      · by_cases h0 : w j = 0
        · exact Or.inl h0
        · exact Or.inr (h j h0)
      · linarith [hw j]
    obtain ⟨j0, hj0, hj0'⟩ := hbad
    have hpair : ∃ j1 j2, w j1 - w j2 ≥ 2 := by
      rcases lt_or_gt_of_ne hj0 with hneg | hpos
      · -- w j0 ≤ -1: some w k ≥ 1
        have : ∃ k, 1 ≤ w k := by
          by_contra h; push Not at h
          have e := Finset.add_sum_erase univ w (mem_univ j0)
          have : ∑ j ∈ univ.erase j0, w j ≤ 0 :=
            sum_nonpos (fun j _ => by have := h j; omega)
          omega
        obtain ⟨k, hk⟩ := this
        exact ⟨k, j0, by omega⟩
      · have h2 : 2 ≤ w j0 := by omega
        have : ∃ k, w k ≤ 0 := by
          by_contra h; push Not at h
          have : ∑ j : ZMod s, (1 : ℤ) ≤ ∑ j, w j := sum_le_sum (fun j _ => by have := h j; omega)
          rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, hsum] at this
          omega
        obtain ⟨k, hk⟩ := this
        exact ⟨j0, k, by omega⟩
    obtain ⟨j1, j2, hD⟩ := hpair
    have hcast : ∀ z : ℤ, ((z - s : ℤ) : ZMod s) = (z : ZMod s) := by intro z; push_cast; simp
    -- move in λ: from x(j2+a) - s to x(j1+a)
    have hp : x (j2 + (a : ℤ)) - s ∈ l.B := by
      rw [hBx]; show _ < x _; rw [hcast, hx]; omega
    have hq : x (j1 + (a : ℤ)) ∉ l.B := by
      rw [hBx]; show ¬ (_ < x _); rw [hx]; exact lt_irrefl _
    -- move in μ: from y j1 - s to y j2
    have hp' : y j1 - s ∈ m.B := by rw [hBy]; show _ < y _; rw [hcast, hy]; omega
    have hq' : y j2 ∉ m.B := by rw [hBy]; show ¬ (_ < y _); rw [hy]; exact lt_irrefl _
    obtain ⟨l1, h1⟩ := exists_swap l hp hq
    obtain ⟨m1, h2⟩ := exists_swap m hp' hq'
    obtain ⟨l2, -, hl2⟩ := add_hooks (s := s) (w j1 - w j2 - 2).toNat l1
    have heq := hc (l2, m1) (content2_ext fun r => by
      simp only
      set L := min (min (x (j2 + (a : ℤ)) - s + 0 + 1) (x (j1 + (a : ℤ)) + 0 + 1))
        (min (y j1 - s + a + 1) (y j2 + a + 1)) with hL
      rw [hl2 0 r, move_count hp hq h1 0 r (L := L) (by omega) (by omega),
        move_count hp' hq' h2 (a : ℤ) r (L := L) (by omega) (by omega)]
      have g1 := G_congr r (show L ≤ x (j1 + (a : ℤ)) + 0 + 1 by omega)
        (show L ≤ y j1 - s + a + 1 by omega) (by push_cast; rw [hx, hy]; simp)
      have g2 := G_congr r (show L ≤ y j2 + a + 1 by omega)
        (show L ≤ x (j2 + (a : ℤ)) - s + 0 + 1 by omega) (by push_cast; rw [hx, hy]; simp)
      have hn2 : (((w j1 - w j2 - 2).toNat : ℕ) : ℤ) = w j1 - w j2 - 2 :=
        Int.toNat_of_nonneg (by omega)
      rw [hn2]
      have hw1 := hw j1
      have hw2 := hw j2
      have : (s : ℤ) * ((G s r L (x (j1 + (a : ℤ)) + 0 + 1) - G s r L (x (j2 + (a : ℤ)) - s + 0 + 1))
          + (G s r L (y j2 + a + 1) - G s r L (y j1 - s + a + 1)) + (w j1 - w j2 - 2)) = 0 := by
        linear_combination g1 + g2 + hw1 - hw2
      have := (mul_eq_zero.1 this).resolve_left hs.ne'
      linarith)
    have : m1 = m := congrArg Prod.snd heq
    exact hq' (this ▸ mem_swap h2)
  · intro hC
    obtain ⟨hl, hm⟩ := coreS_core hC
    obtain ⟨x, hx, hBx⟩ := exists_sset l hl
    obtain ⟨y, hy, hBy⟩ := exists_sset m hm
    have hsx := size_of_maya l hx hBx
    have hsy := size_of_maya m hy hBy
    obtain ⟨u, hu, hrel⟩ := (coreS_iff ha hx hy ⟨hsx.1, hsy.1⟩ hBx hBy).1 hC
    rintro ⟨l', m'⟩ heq
    obtain ⟨k1, w1, hk1, hsz1, hcc1, hw1⟩ := reduce_core (s := s) l'
    obtain ⟨k2, w2, hk2, hsz2, hcc2, hw2⟩ := reduce_core (s := s) m'
    obtain ⟨x', hx', hBx'⟩ := exists_sset k1 hk1
    obtain ⟨y', hy', hBy'⟩ := exists_sset k2 hk2
    have hsx' := size_of_maya k1 hx' hBx'
    have hsy' := size_of_maya k2 hy' hBy'
    have hsize := size_of_content heq
    simp only at hsize
    have hcls : ∀ r : ZMod s, x' r + y' (r - (a : ℤ)) = x r + y (r - (a : ℤ)) := by
      intro r
      have h0 := cc_of_content heq r
      simp only [Int.cast_zero, sub_zero] at h0
      rw [← hcc1, ← hcc2] at h0
      have e := congrArg (fun z => (s : ℤ) * z) h0
      simp only [mul_add] at e
      rw [cc_core k1 hx' hBx', cc_core k2 hy' hBy', cc_core l hx hBx, cc_core m hy hBy] at e
      linarith
    -- x' = x + s e on the shifted indices
    have hdv : ∀ j, (s : ℤ) ∣ x' (j + (a : ℤ)) - x (j + (a : ℤ)) := by
      intro j; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hx', hx]; ring
    obtain ⟨e, hse⟩ : ∃ e : ZMod s → ℤ, ∀ j, (s : ℤ) * e j = x' (j + (a : ℤ)) - x (j + (a : ℤ)) :=
      ⟨fun j => (x' (j + (a : ℤ)) - x (j + (a : ℤ))) / s, fun j => Int.mul_ediv_cancel' (hdv j)⟩
    have hxe : ∀ j, x' (j + (a : ℤ)) = x (j + (a : ℤ)) + s * e j := by
      intro j; rw [hse j]; ring
    have hye : ∀ j, y' j = y j - s * e j := by
      intro j
      have := hcls (j + (a : ℤ))
      rw [add_sub_cancel_right] at this
      rw [hse j]; linarith
    have he0 : ∑ j, e j = 0 := by
      have : (s : ℤ) * ∑ j, e j = 0 := by
        rw [mul_sum]
        have : ∑ j, (s : ℤ) * e j = ∑ j, x' (j + (a : ℤ)) - ∑ j, x (j + (a : ℤ)) := by
          rw [← sum_sub_distrib]; exact sum_congr rfl (fun j _ => by rw [hxe j]; ring)
        rw [this, sum_comp_add x', sum_comp_add x, hsx'.1, hsx.1]; ring
      exact (mul_eq_zero.1 this).resolve_left hs.ne'
    obtain ⟨T, hTdef⟩ : ∃ T : ZMod s → ℤ, ∀ j, T j = e j ^ 2 - u j * e j := ⟨_, fun j => rfl⟩
    have hT0 : ∀ j, 0 ≤ T j := by
      intro j
      rw [hTdef j]; exact aux_T ((mem_U01.1 hu).1 j)
    have key : ∑ j, ((x (j + (a : ℤ)) + s * e j) ^ 2 + (y j - s * e j) ^ 2
        - x (j + (a : ℤ)) ^ 2 - y j ^ 2) = 2 * s * a * ∑ j, e j + 2 * s ^ 2 * ∑ j, T j := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      rw [hTdef j, hrel j]; ring
    simp only [sum_add_distrib, sum_sub_distrib] at key
    have hX : ∑ r, x' r ^ 2 = ∑ j, (x (j + (a : ℤ)) + s * e j) ^ 2 := by
      rw [← sum_comp_add (fun r => x' r ^ 2) (a : ℤ)]
      exact sum_congr rfl (fun j _ => by rw [hxe j])
    have hX0 : ∑ r, x r ^ 2 = ∑ j, x (j + (a : ℤ)) ^ 2 :=
      (sum_comp_add (fun r => x r ^ 2) (a : ℤ)).symm
    have hY : ∑ r, y' r ^ 2 = ∑ j, (y j - s * e j) ^ 2 :=
      sum_congr rfl (fun j _ => by rw [hye j])
    rw [← hX, ← hX0, ← hY] at key
    have hz1 : (l'.size : ℤ) = k1.size + s * w1 := by exact_mod_cast hsz1
    have hz2 : (m'.size : ℤ) = k2.size + s * w2 := by exact_mod_cast hsz2
    have hz : (l'.size : ℤ) + m'.size = l.size + m.size := by exact_mod_cast hsize
    have hfin : (2 * (s : ℤ) ^ 2) * (∑ j, T j + (w1 + w2)) = 0 := by
      linear_combination -key - hsx'.2 - hsy'.2 + hsx.2 + hsy.2 - 2 * s * hz1 - 2 * s * hz2
        + 2 * s * hz - 2 * s * a * he0
    have hfin' := (mul_eq_zero.1 hfin).resolve_left (by positivity)
    have hTs : 0 ≤ ∑ j : ZMod s, T j := Finset.sum_nonneg (fun j _ => hT0 j)
    have hW : w1 = 0 ∧ w2 = 0 := by
      have : ((w1 + w2 : ℕ) : ℤ) = 0 := by push_cast; linarith
      omega
    have hTz : ∀ j, T j = 0 := by
      have h0 : ∑ j : ZMod s, T j = 0 := by
        rw [hW.1, hW.2] at hfin'; simpa using hfin'
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => hT0 j)).1 h0
      exact fun j => this j (mem_univ j)
    have hepos : ∀ j, 0 ≤ e j := by
      intro j
      have := hTz j
      rw [hTdef j] at this; exact aux_nonneg ((mem_U01.1 hu).1 j) this
    have hez : ∀ j, e j = 0 := by
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => hepos j)).1 he0
      exact fun j => this j (mem_univ j)
    have hxx : x' = x := by
      funext r
      have := hxe (r - (a : ℤ))
      rw [sub_add_cancel, hez, mul_zero, add_zero] at this; exact this
    have hyy : y' = y := by funext j; rw [hye j, hez, mul_zero, sub_zero]
    have e1 : k1 = l := Ptn.eq_of_B_eq (by rw [hBx', hBx, hxx])
    have e2 : k2 = m := Ptn.eq_of_B_eq (by rw [hBy', hBy, hyy])
    rw [← e1, ← e2, hw1 hW.1, hw2 hW.2]

/-! ### The case `s = 0` -/

/-- an integer, as an element of `ZMod 0` -/
def zc (z : ℤ) : ZMod 0 := Int.cast z

open Classical in
lemma sum_ind_zero (l : Ptn) {N : ℕ} (hN : l.f N = 0) {z : ℤ} (hz : -(N : ℤ) ≤ z) :
    ∑ i ∈ range N, ind 0 (zc z) (l.beta i) = if z ∈ l.B then 1 else 0 := by
  rw [← sum_image (f := ind 0 (zc z)) (fun a _ b _ h => l.beta_strictAnti.injective h)]
  have : ∀ b ∈ (range N).image l.beta, ind 0 (zc z) b = if b = z then 1 else 0 := by
    intro b _; unfold ind zc; simp only [Int.cast_inj]
  rw [sum_congr rfl this, sum_ite_eq']
  have := l.window hN z
  by_cases h : z ∈ l.B
  · rw [if_pos (this.1 ⟨h, hz⟩), if_pos h]
  · rw [if_neg (fun h' => h (this.2 h').1), if_neg h]

open Classical in
lemma cc_zero (l : Ptn) (z : ℤ) :
    cc 0 l (zc z) = (if z ∈ l.B then 1 else 0) - (if z < 0 then 1 else 0) := by
  obtain ⟨N0, hN0⟩ := l.fin
  set N : ℕ := N0 + z.natAbs with hNdef
  have hfN : l.f N = 0 := l.eq_zero_of_ge hN0 (by omega)
  rw [← ccount_eq_cc l _ hfN]
  unfold ccount
  rw [sum_sub_distrib, sum_ind_zero l hfN (by omega)]
  have e := sum_ind_zero Ptn.empty (N := N) rfl (z := z) (by omega)
  have hb : ∀ i : ℕ, Ptn.empty.beta i = -(i : ℤ) - 1 := fun i => by simp [Ptn.beta, Ptn.empty]
  simp only [hb] at e
  rw [e, empty_B]
  by_cases hz : z < 0 <;> simp [hz]

open Classical in
lemma ind_rel_zero {b : ℕ} {l m l' m' : Ptn}
    (h : content2 0 0 b (l', m') = content2 0 0 b (l, m)) (z : ℤ) :
    (if z ∈ l'.B then (1 : ℤ) else 0) + (if z - b ∈ m'.B then 1 else 0) =
      (if z ∈ l.B then 1 else 0) + (if z - b ∈ m.B then 1 else 0) := by
  have h0 := cc_of_content h (zc z)
  dsimp only at h0
  rw [show zc z - (Int.cast (0 : ℤ) : ZMod 0) = zc z by unfold zc; push_cast; ring,
    show zc z - (Int.cast ((b : ℕ) : ℤ) : ZMod 0) = zc (z - b) by unfold zc; push_cast; ring] at h0
  rw [cc_zero, cc_zero, cc_zero, cc_zero] at h0
  linarith

/-- **Proposition 2.7(1)** for charge `(0, b)`, `b ≥ 0`, `s = 0`: Fayers' content definition
agrees with `B^λ ⊆ B^μ + b`. -/
theorem isCore_iff_core0 (b : ℕ) (p : Ptn × Ptn) : IsCore 0 0 b p ↔ Core0 0 b p := by
  classical
  obtain ⟨l, m⟩ := p
  unfold Core0
  rw [if_pos (by positivity)]
  simp only [image_add_zero]
  have hiff : (l.B ⊆ (· + (b : ℤ)) '' m.B) ↔ ∀ z ∈ l.B, z - b ∈ m.B := by
    constructor
    · intro h z hz
      obtain ⟨w, hw, rfl⟩ := h hz
      simpa using hw
    · intro h z hz; exact ⟨z - b, h z hz, by simp⟩
  rw [hiff]
  constructor
  · intro hc
    by_contra hn; push Not at hn
    obtain ⟨p, hp, hpb⟩ := hn
    have hq : ∃ q, q ∉ l.B ∧ q - b ∈ m.B := by
      by_contra hq; push Not at hq
      obtain ⟨N1, hN1⟩ := l.fin
      obtain ⟨N2, hN2⟩ := m.fin
      set N : ℕ := N1 + N2 + p.natAbs + 1 with hNdef
      have hl : l.f N = 0 := l.eq_zero_of_ge hN1 (by omega)
      have hm : m.f (N + b) = 0 := m.eq_zero_of_ge hN2 (by omega)
      set A := ((range (N + b)).image m.beta).image (· + (b : ℤ)) with hA
      have hAc : A.card = N + b := by
        rw [hA, card_image_of_injective _ (add_left_injective _),
          card_image_of_injective _ m.beta_strictAnti.injective, card_range]
      have hsub : A ⊆ ((range N).image l.beta).erase p := by
        intro z hz
        rw [hA, mem_image] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        have hw' := (m.window hm w).2 hw
        rw [mem_erase]
        constructor
        · intro he; apply hpb; rw [← he]; simpa using hw'.1
        · rw [← l.window hl]
          refine ⟨by_contra fun h => hq _ h (by simpa using hw'.1), ?_⟩
          have := hw'.2; push_cast at this; omega
      have := card_le_card hsub
      rw [hAc, card_erase_of_mem ((l.window hl p).1 ⟨hp, by omega⟩),
        card_image_of_injective _ l.beta_strictAnti.injective, card_range] at this
      omega
    obtain ⟨q, hq, hqb⟩ := hq
    obtain ⟨l1, h1⟩ := exists_swap l hp hq
    obtain ⟨m1, h2⟩ := exists_swap m hqb hpb
    have heq := hc (l1, m1) (content2_ext fun r => by
      simp only
      rw [move_count hp hq h1 0 r (L := min (p + 1) (q + 1)) (by omega) (by omega),
        move_count hqb hpb h2 (b : ℤ) r (L := min (p + 1) (q + 1)) (by omega) (by omega),
        show p - b + b + 1 = p + 0 + 1 by ring, show q - b + b + 1 = q + 0 + 1 by ring]
      ring)
    have : l1 = l := congrArg Prod.fst heq
    exact hq (this ▸ mem_swap h1)
  · intro hsub
    rintro ⟨l', m'⟩ heq
    have hr := ind_rel_zero heq
    have e1 : l = l' := eq_of_B_subset (fun z hz => by
      have := hr z
      rw [if_pos hz, if_pos (hsub z hz)] at this
      by_contra h'
      rw [if_neg h'] at this
      split_ifs at this <;> omega)
    subst e1
    have e2 : m' = m := Ptn.eq_of_B_eq (by
      ext w
      have := hr (w + b)
      simp only [add_sub_cancel_right] at this
      constructor
      · intro hw; by_contra h'; rw [if_pos hw, if_neg h'] at this; omega
      · intro hw; by_contra h'; rw [if_pos hw, if_neg h'] at this; omega)
    rw [e2]

end Fayers
