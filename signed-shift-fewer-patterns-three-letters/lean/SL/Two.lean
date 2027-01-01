import SL.Conc
import SL.LemB

/-!
Step 1 and Step 2 from the definitions: deleting ⋆ from π̂⋆ turns σ-segmentations into
σ-splittings of the starless word, conditions (b)–(e) into frozen empty end blocks, and Lemma B
gives a second segmentation unless π lies in the exceptional set `Xcond`.
-/
namespace SL
open Finset Classical
noncomputable section

variable {n k : ℕ} {σ : ℕ → Bool} {π E : ℕ → ℕ}

def invF (n : ℕ) (π : ℕ → ℕ) (u : ℕ) : ℕ :=
  if h : ∃ j, 1 ≤ j ∧ j ≤ n ∧ π j = u then h.choose else 0

lemma invF_spec (hP : IsPerm n π) {u : ℕ} (h1 : 1 ≤ u) (h2 : u ≤ n) :
    1 ≤ invF n π u ∧ invF n π u ≤ n ∧ π (invF n π u) = u := by
  have h := perm_surj hP u h1 h2
  unfold invF; rw [dif_pos h]; exact h.choose_spec

lemma invF_apply (hP : IsPerm n π) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : invF n π (π i) = i := by
  have r := hP.range i h1 h2
  obtain ⟨a, b, c⟩ := invF_spec hP r.1 r.2
  exact hP.inj _ _ a b h1 h2 c

def pos (s i : ℕ) : ℕ := if i + 1 < s then i + 1 else i + 2
def idx (s u : ℕ) : ℕ := if u < s then u - 1 else u - 2
/-- the word π̂⋆ with ⋆ deleted, letters v 0, …, v (n-2) -/
def vw (n : ℕ) (π : ℕ → ℕ) (i : ℕ) : ℤ := (π (invF n π (pos (π n) i) + 1) : ℤ)
def cutOf (s : ℕ) (E : ℕ → ℕ) (t : ℕ) : ℕ := if E t < s then E t else E t - 1
def segOf (n k s : ℕ) (c : ℕ → ℕ) (t : ℕ) : ℕ :=
  if k < t then 0 else if t = k then n else if c t < s then c t else c t + 1

lemma pos_cases (s i : ℕ) : (i + 1 < s ∧ pos s i = i + 1) ∨ (s ≤ i + 1 ∧ pos s i = i + 2) := by
  unfold pos; split_ifs <;> omega
lemma idx_cases (s u : ℕ) : (u < s ∧ idx s u = u - 1) ∨ (s ≤ u ∧ idx s u = u - 2) := by
  unfold idx; split_ifs <;> omega
lemma cut_cases (s : ℕ) (E : ℕ → ℕ) (t : ℕ) :
    (E t < s ∧ cutOf s E t = E t) ∨ (s ≤ E t ∧ cutOf s E t = E t - 1) := by
  unfold cutOf; split_ifs <;> omega
lemma seg_cases (s : ℕ) (c : ℕ → ℕ) {t : ℕ} (ht : t < k) :
    (c t < s ∧ segOf n k s c t = c t) ∨ (s ≤ c t ∧ segOf n k s c t = c t + 1) := by
  unfold segOf; rw [if_neg (by omega), if_neg (by omega)]; split_ifs <;> omega

lemma pos_idx {s u : ℕ} (hs : 1 ≤ s) (h1 : 1 ≤ u) (h2 : u ≠ s) : pos s (idx s u) = u := by
  rcases idx_cases s u with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b] <;>
    rcases pos_cases s (u - 1) with ⟨c, d⟩ | ⟨c, d⟩ <;>
    rcases pos_cases s (u - 2) with ⟨e, f⟩ | ⟨e, f⟩ <;> omega

/-- the conditions (b)–(e) of Definition 3.1, read on the starless cuts -/
def CondC (n k : ℕ) (σ : ℕ → Bool) (π c : ℕ → ℕ) : Prop :=
  (σ 0 = true → π (n-1) = 2 → π n = 1 → c 1 = 0) ∧
  (σ (k-1) = true → π (n-1) = n-1 → π n = n → c (k-1) = n-1) ∧
  (σ 0 = false → σ (k-1) = false → π (n-2) = n-1 → π (n-1) = 1 → π n = n →
    c 1 = 0 ∨ c (k-1) = n-1) ∧
  (σ 0 = false → σ (k-1) = false → π (n-2) = 2 → π (n-1) = n → π n = 1 →
    c 1 = 0 ∨ c (k-1) = n-1)

section
variable (hk : 2 ≤ k) (hn : 3 ≤ n) (hP : IsPerm n π)
include hk hn hP

lemma star_range : 1 ≤ π n ∧ π n ≤ n := hP.range n (by omega) le_rfl

lemma E_le_n (h : IsSeg n k σ π E) (t : ℕ) (ht : t ≤ k) : E t ≤ n := by
  have := E_mono h t k ht le_rfl; rw [h.ek] at this; exact this

lemma seg_split (h : IsSeg n k σ π E) : Split k (n-1) σ (vw n π) (cutOf (π n) E) := by
  have sr := star_range hk hn hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cutOf; rw [h.e0]; split_ifs <;> omega
  · unfold cutOf; rw [h.ek]; split_ifs <;> omega
  · intro t ht
    have m := h.mono t ht
    rcases cut_cases (π n) E t with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases cut_cases (π n) E (t+1) with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
  · intro t ht i h1 h2
    have m := h.mono t ht
    have en := E_le_n hk hn hP h (t+1) (by omega)
    have f0 : t = 0 ∨ E t ≠ π n := by
      rcases Nat.eq_zero_or_pos t with z | z; · left; exact z
      · right; exact h.f t z (by omega)
    have e0 := h.e0
    have g1 : E t < pos (π n) i ∧ pos (π n) i ≠ π n ∧ 1 ≤ pos (π n) i := by
      rcases f0 with z | z
      · subst z
        rcases cut_cases (π n) E 0 with ⟨a, b⟩ | ⟨a, b⟩ <;>
          rcases pos_cases (π n) i with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
      · rcases cut_cases (π n) E t with ⟨a, b⟩ | ⟨a, b⟩ <;>
          rcases pos_cases (π n) i with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
    have g2 : pos (π n) i < pos (π n) (i+1) ∧ pos (π n) (i+1) ≤ E (t+1) ∧ pos (π n) (i+1) ≠ π n := by
      rcases cut_cases (π n) E (t+1) with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rcases pos_cases (π n) i with ⟨c, d⟩ | ⟨c, d⟩ <;>
        rcases pos_cases (π n) (i+1) with ⟨e, f⟩ | ⟨e, f⟩ <;> omega
    obtain ⟨a1, a2, a3⟩ := invF_spec hP g1.2.2 (by omega)
    obtain ⟨b1, b2, b3⟩ := invF_spec hP (by omega) (by omega : pos (π n) (i+1) ≤ n)
    have an : invF n π (pos (π n) i) ≠ n := by intro e; rw [e] at a3; exact g1.2.1 a3.symm
    have bn : invF n π (pos (π n) (i+1)) ≠ n := by intro e; rw [e] at b3; exact g2.2.2 b3.symm
    have := h.a t ht _ _ a1 (by omega) b1 (by omega) (by rw [a3]; exact g1.1) (by rw [a3, b3]; exact g2.1)
      (by rw [b3]; exact g2.2.1)
    unfold rel' at this; unfold rel vw
    split_ifs at this ⊢ <;> exact_mod_cast this

lemma condC_of_seg (h : IsSeg n k σ π E) : CondC n k σ π (cutOf (π n) E) := by
  have sr := star_range hk hn hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c; have := h.b a b c; unfold cutOf; rw [this]; split_ifs <;> omega
  · intro a b c; have := h.c a b c; unfold cutOf; rw [this]; split_ifs <;> omega
  · intro a b c d e; rcases h.d a b c d e with z | z
    · left; unfold cutOf; rw [z]; split_ifs <;> omega
    · right; unfold cutOf; rw [z]; split_ifs <;> omega
  · intro a b c d e; rcases h.e a b c d e with z | z
    · left; unfold cutOf; rw [z]; split_ifs <;> omega
    · right; unfold cutOf; rw [z]; split_ifs <;> omega

lemma vw_idx {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) : vw n π (idx (π n) (π i)) = (π (i+1) : ℤ) := by
  have r := hP.range i h1 (by omega)
  have hne : π i ≠ π n := fun e => by have := hP.inj i n h1 (by omega) (by omega) le_rfl e; omega
  unfold vw; rw [pos_idx (star_range hk hn hP).1 r.1 hne, invF_apply hP h1 (by omega)]

lemma split_seg {c : ℕ → ℕ} (hS : Split k (n-1) σ (vw n π) c) (hC : CondC n k σ π c) :
    IsSeg n k σ π (segOf n k (π n) c) := by
  have sr := star_range hk hn hP
  obtain ⟨c0, cm, cmono, cblk⟩ := hS
  have cle : ∀ t, t ≤ k → c t ≤ n - 1 := by
    intro t ht
    have : ∀ w, t + w ≤ k → c t ≤ c (t + w) := by
      intro w; induction w with
      | zero => intro _; exact le_refl _
      | succ w ih => intro hh; exact (ih (by omega)).trans (by rw [show t + (w+1) = (t+w)+1 by ring]; exact cmono _ (by omega))
    have := this (k - t) (by omega); rwa [show t + (k - t) = k by omega, cm] at this
  have sk : segOf n k (π n) c k = n := by unfold segOf; simp
  have s1 : c 1 = 0 → segOf n k (π n) c 1 = 0 := by
    intro z; rcases seg_cases (n := n) (π n) c (show 1 < k by omega) with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  have s2 : c (k-1) = n - 1 → segOf n k (π n) c (k-1) = if n - 1 < π n then n - 1 else n := by
    intro z; rcases seg_cases (n := n) (π n) c (show k - 1 < k by omega) with ⟨a, b⟩ | ⟨a, b⟩ <;>
      split_ifs <;> omega
  -- chain along a block
  have chain : ∀ t < k, ∀ a d, c t ≤ a → a + d < c (t+1) → 0 < d →
      rel (σ t) (vw n π a) (vw n π (a + d)) := by
    intro t ht a d h1 h2 hd
    induction d with
    | zero => omega
    | succ d ih =>
      rcases Nat.eq_zero_or_pos d with z | z
      · subst z; exact cblk t ht a h1 (by omega)
      · have p := ih (by omega) z
        have q := cblk t ht (a + d) (by omega) (by omega)
        rw [show a + (d+1) = a + d + 1 by ring]
        unfold rel at p q ⊢; split_ifs at p q ⊢ <;> linarith
  refine ⟨?_, sk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases seg_cases (n := n) (π n) c (show 0 < k by omega) with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  · intro t ht
    have := cmono t ht; have := cle t (by omega)
    rcases Nat.lt_or_ge (t+1) k with h1 | h1
    · rcases seg_cases (n := n) (π n) c ht with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rcases seg_cases (n := n) (π n) c h1 with ⟨e, f⟩ | ⟨e, f⟩ <;> omega
    · rw [show t + 1 = k by omega, sk]
      rcases seg_cases (n := n) (π n) c ht with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  · intro t ht; unfold segOf; rw [if_pos ht]
  · intro t ht i j hi hin hj hjn h1 h2 h3
    have ri := hP.range i hi (by omega); have rj := hP.range j hj (by omega)
    have nei : π i ≠ π n := fun e => by have := hP.inj i n hi (by omega) (by omega) le_rfl e; omega
    have nej : π j ≠ π n := fun e => by have := hP.inj j n hj (by omega) (by omega) le_rfl e; omega
    have ct := cle t (by omega); have ct1 := cle (t+1) (by omega)
    have A : c t ≤ idx (π n) (π i) := by
      rcases seg_cases (n := n) (π n) c ht with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rcases idx_cases (π n) (π i) with ⟨e, f⟩ | ⟨e, f⟩ <;> omega
    have B : idx (π n) (π j) < c (t+1) := by
      rcases Nat.lt_or_ge (t+1) k with hk1 | hk1
      · rcases seg_cases (n := n) (π n) c hk1 with ⟨a, b⟩ | ⟨a, b⟩ <;>
          rcases idx_cases (π n) (π j) with ⟨e, f⟩ | ⟨e, f⟩ <;> omega
      · rw [show t + 1 = k by omega, cm]
        rcases idx_cases (π n) (π j) with ⟨e, f⟩ | ⟨e, f⟩ <;> omega
    have C : idx (π n) (π i) < idx (π n) (π j) := by
      rcases idx_cases (π n) (π i) with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rcases idx_cases (π n) (π j) with ⟨e, f⟩ | ⟨e, f⟩ <;> omega
    have := chain t ht (idx (π n) (π i)) (idx (π n) (π j) - idx (π n) (π i)) A (by omega) (by omega)
    rw [show idx (π n) (π i) + (idx (π n) (π j) - idx (π n) (π i)) = idx (π n) (π j) by omega,
      vw_idx hk hn hP hi hin, vw_idx hk hn hP hj hjn] at this
    unfold rel at this; unfold rel'; split_ifs at this ⊢ <;> exact_mod_cast this
  · intro a b d; exact s1 (hC.1 a b d)
  · intro a b d; rw [s2 (hC.2.1 a b d)]; rw [if_pos (by omega)]
  · intro a b d e f; rcases hC.2.2.1 a b d e f with z | z
    · left; exact s1 z
    · right; rw [s2 z, if_pos (by omega)]
  · intro a b d e f; rcases hC.2.2.2 a b d e f with z | z
    · left; exact s1 z
    · right; rw [s2 z, if_neg (by omega)]
  · intro t h1 h2
    rcases seg_cases (n := n) (π n) c (show t < k by omega) with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

lemma seg_cut (h : IsSeg n k σ π E) {u : ℕ} (hu : u < k) :
    E u = if cutOf (π n) E u < π n then cutOf (π n) E u else cutOf (π n) E u + 1 := by
  have sr := star_range hk hn hP
  rcases Nat.eq_zero_or_pos u with z | z
  · subst z; unfold cutOf; rw [h.e0]; split_ifs <;> omega
  · have := h.f u z (by omega)
    rcases cut_cases (π n) E u with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b] <;> split_ifs <;> omega

end

lemma mem_segsF (h : IsSeg n k σ π E) : E ∈ segsF n k := by
  have le : ∀ t, t ≤ k → E t ≤ n := by
    intro t ht; have := E_mono h t k ht le_rfl; rw [h.ek] at this; exact this
  simp only [segsF, mem_image, mem_univ, true_and]
  refine ⟨fun t => ⟨E t, by have := le t (by omega); omega⟩, ?_⟩
  funext t; by_cases ht : t ≤ k
  · rw [dif_pos ht]
  · rw [dif_neg ht, h.out t (by omega)]

lemma adj_change {a b : ℕ} (hab : a ≤ b) (h : ∀ t, a ≤ t → t < b → σ t = σ (t+1)) : σ a = σ b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih => rw [ih (fun t h1 h2 => h t h1 (by omega))]; exact h b hb (by omega)

/-- The exceptional patterns: condition (b) applies and σ₁…σ_{k-1} is constant, or (c) applies
and σ₀…σ_{k-2} is constant. -/
def Xcond (n k : ℕ) (σ : ℕ → Bool) (π : ℕ → ℕ) : Prop :=
  (σ 0 = true ∧ π (n-1) = 2 ∧ π n = 1 ∧ ∀ t, 1 ≤ t → t + 1 ≤ k - 1 → σ t = σ (t+1)) ∨
  (σ (k-1) = true ∧ π (n-1) = n-1 ∧ π n = n ∧ ∀ t, t + 1 ≤ k - 2 → σ t = σ (t+1))

/-- Step 2 from the definitions: for non-constant σ, a pattern outside the exceptional set that
has a σ-segmentation has at least two. -/
theorem two_segs (hk : 2 ≤ k) (hn : 3 ≤ n) (hσ : ∃ t t', t < k ∧ t' < k ∧ σ t ≠ σ t')
    (hπ : π ∈ permsF n) (hE : IsSeg n k σ π E) (hX : ¬ Xcond n k σ π) :
    2 ≤ ((segsF n k).filter (IsSeg n k σ π)).card := by
  have hP := isPerm_of_mem hπ
  have sr := star_range hk hn hP
  set c := cutOf (π n) E
  have hS := seg_split hk hn hP hE
  have hC := condC_of_seg hk hn hP hE
  have hN : 1 ≤ n - 1 := by omega
  have hinj : ∀ i j, i < n - 1 → j < n - 1 → vw n π i = vw n π j → i = j := by
    intro i j hi hj e
    have pi : pos (π n) i ≤ n ∧ pos (π n) i ≠ π n ∧ 1 ≤ pos (π n) i := by
      rcases pos_cases (π n) i with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    have pj : pos (π n) j ≤ n ∧ pos (π n) j ≠ π n ∧ 1 ≤ pos (π n) j := by
      rcases pos_cases (π n) j with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    obtain ⟨a1, a2, a3⟩ := invF_spec hP pi.2.2 pi.1
    obtain ⟨b1, b2, b3⟩ := invF_spec hP pj.2.2 pj.1
    have an : invF n π (pos (π n) i) ≠ n := by intro h; rw [h] at a3; exact pi.2.1 a3.symm
    have bn : invF n π (pos (π n) j) ≠ n := by intro h; rw [h] at b3; exact pj.2.1 b3.symm
    unfold vw at e
    have e' := hP.inj (invF n π (pos (π n) i) + 1) (invF n π (pos (π n) j) + 1) (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast e)
    have : pos (π n) i = pos (π n) j := by rw [← a3, ← b3]; congr 1; omega
    rcases pos_cases (π n) i with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases pos_cases (π n) j with ⟨d, f⟩ | ⟨d, f⟩ <;> omega
  -- a second splitting with the right frozen blocks
  have key : ∃ c', Split k (n-1) σ (vw n π) c' ∧ CondC n k σ π c' ∧ ∃ u, u ≤ k ∧ c' u ≠ c u := by
    have nB : σ 0 = true → π (n-1) = 2 → π n = 1 → ∃ t, 1 ≤ t ∧ t + 1 < k - 0 ∧ σ t ≠ σ (t+1) := by
      intro a b d; by_contra hh; push Not at hh
      exact hX (Or.inl ⟨a, b, d, fun t h1 h2 => hh t h1 (by omega)⟩)
    have nC : σ (k-1) = true → π (n-1) = n-1 → π n = n → ∃ t, 0 ≤ t ∧ t + 1 < k - 1 ∧ σ t ≠ σ (t+1) := by
      intro a b d; by_contra hh; push Not at hh
      exact hX (Or.inr ⟨a, b, d, fun t h1 => hh t (by omega) (by omega)⟩)
    -- σ with both ends − has a + strictly inside, so both one-frozen ranges change sign
    have nMid : σ 0 = false → σ (k-1) = false →
        (∃ t, 1 ≤ t ∧ t + 1 < k - 0 ∧ σ t ≠ σ (t+1)) ∧ (∃ t, 0 ≤ t ∧ t + 1 < k - 1 ∧ σ t ≠ σ (t+1)) := by
      intro a b
      obtain ⟨t, t', ht, ht', hne⟩ := hσ
      have hp : ∃ m, m < k ∧ σ m = true := by
        cases h1 : σ t <;> cases h2 : σ t' <;> simp_all <;> first | exact ⟨t, ht, h1⟩ | exact ⟨t', ht', h2⟩
      obtain ⟨m, hm, hm'⟩ := hp
      have m0 : m ≠ 0 := by intro e; rw [e] at hm'; rw [hm'] at a; exact absurd a (by simp)
      have mk : m ≠ k - 1 := by intro e; rw [e] at hm'; rw [hm'] at b; exact absurd b (by simp)
      constructor
      · by_contra hh; push Not at hh
        have := adj_change (σ := σ) (show m ≤ k - 1 by omega) (fun t h1 h2 => hh t (by omega) (by omega))
        rw [hm', b] at this; exact absurd this (by simp)
      · by_contra hh; push Not at hh
        have := adj_change (σ := σ) (show 0 ≤ m by omega) (fun t h1 h2 => hh t h1 (by omega))
        rw [hm', a] at this; exact absurd this (by simp)
    have fr1 : (∃ t, 1 ≤ t ∧ t + 1 < k - 0 ∧ σ t ≠ σ (t+1)) → c 1 = 0 →
        ∃ c', Split k (n-1) σ (vw n π) c' ∧ c' 1 = 0 ∧ ∃ u, u ≤ k ∧ c' u ≠ c u := by
      intro hτ h0
      obtain ⟨c', a, ⟨b, -⟩, u⟩ := lemmaB k (n-1) 1 0 σ (vw n π) c le_rfl (Nat.zero_le _)
        (by obtain ⟨t, _, h, _⟩ := hτ; omega) hN hinj hτ hS ⟨fun _ => h0, fun h => absurd h (by omega)⟩
      exact ⟨c', a, b rfl, u⟩
    have fr2 : (∃ t, 0 ≤ t ∧ t + 1 < k - 1 ∧ σ t ≠ σ (t+1)) → c (k-1) = n - 1 →
        ∃ c', Split k (n-1) σ (vw n π) c' ∧ c' (k-1) = n - 1 ∧ ∃ u, u ≤ k ∧ c' u ≠ c u := by
      intro hτ h0
      obtain ⟨c', a, ⟨-, b⟩, u⟩ := lemmaB k (n-1) 0 1 σ (vw n π) c (Nat.zero_le _) le_rfl
        (by obtain ⟨t, _, h, _⟩ := hτ; omega) hN hinj hτ hS ⟨fun h => absurd h (by omega), fun _ => h0⟩
      exact ⟨c', a, b rfl, u⟩
    by_cases pB : σ 0 = true ∧ π (n-1) = 2 ∧ π n = 1
    · obtain ⟨c', a, b, u⟩ := fr1 (nB pB.1 pB.2.1 pB.2.2) (hC.1 pB.1 pB.2.1 pB.2.2)
      refine ⟨c', a, ⟨fun _ _ _ => b, fun _ _ h => by omega, fun _ _ _ _ h => by omega,
        fun h _ _ _ _ => by rw [pB.1] at h; exact absurd h (by simp)⟩, u⟩
    by_cases pC : σ (k-1) = true ∧ π (n-1) = n-1 ∧ π n = n
    · obtain ⟨c', a, b, u⟩ := fr2 (nC pC.1 pC.2.1 pC.2.2) (hC.2.1 pC.1 pC.2.1 pC.2.2)
      refine ⟨c', a, ⟨fun _ _ h => by omega, fun _ _ _ => b,
        fun _ h _ _ _ => by rw [pC.1] at h; exact absurd h (by simp), fun _ _ _ _ h => by omega⟩, u⟩
    by_cases pD : σ 0 = false ∧ σ (k-1) = false ∧ π (n-2) = n-1 ∧ π (n-1) = 1 ∧ π n = n
    · obtain ⟨m1, m2⟩ := nMid pD.1 pD.2.1
      rcases hC.2.2.1 pD.1 pD.2.1 pD.2.2.1 pD.2.2.2.1 pD.2.2.2.2 with z | z
      · obtain ⟨c', a, b, u⟩ := fr1 m1 z
        refine ⟨c', a, ⟨fun h _ _ => by rw [pD.1] at h; exact absurd h (by simp),
          fun h _ _ => by rw [pD.2.1] at h; exact absurd h (by simp), fun _ _ _ _ _ => Or.inl b,
          fun _ _ _ _ h => by omega⟩, u⟩
      · obtain ⟨c', a, b, u⟩ := fr2 m2 z
        refine ⟨c', a, ⟨fun h _ _ => by rw [pD.1] at h; exact absurd h (by simp),
          fun h _ _ => by rw [pD.2.1] at h; exact absurd h (by simp), fun _ _ _ _ _ => Or.inr b,
          fun _ _ _ _ h => by omega⟩, u⟩
    by_cases pE : σ 0 = false ∧ σ (k-1) = false ∧ π (n-2) = 2 ∧ π (n-1) = n ∧ π n = 1
    · obtain ⟨m1, m2⟩ := nMid pE.1 pE.2.1
      rcases hC.2.2.2 pE.1 pE.2.1 pE.2.2.1 pE.2.2.2.1 pE.2.2.2.2 with z | z
      · obtain ⟨c', a, b, u⟩ := fr1 m1 z
        refine ⟨c', a, ⟨fun h _ _ => by rw [pE.1] at h; exact absurd h (by simp),
          fun h _ _ => by rw [pE.2.1] at h; exact absurd h (by simp), fun _ _ _ _ h => by omega,
          fun _ _ _ _ _ => Or.inl b⟩, u⟩
      · obtain ⟨c', a, b, u⟩ := fr2 m2 z
        refine ⟨c', a, ⟨fun h _ _ => by rw [pE.1] at h; exact absurd h (by simp),
          fun h _ _ => by rw [pE.2.1] at h; exact absurd h (by simp), fun _ _ _ _ h => by omega,
          fun _ _ _ _ _ => Or.inr b⟩, u⟩
    -- no condition applies: Lemma A
    have hτ : ∃ t, t + 1 < k ∧ σ t ≠ σ (t+1) := by
      by_contra hh; push Not at hh
      obtain ⟨t, t', ht, ht', hne⟩ := hσ
      have e1 := adj_change (σ := σ) (show 0 ≤ t by omega) (fun s _ h2 => hh s (by omega))
      have e2 := adj_change (σ := σ) (show 0 ≤ t' by omega) (fun s _ h2 => hh s (by omega))
      exact hne (e1.symm.trans e2)
    obtain ⟨c', a, u⟩ := lemmaA k (n-1) σ (vw n π) c hN hinj hτ hS
    refine ⟨c', a, ⟨fun x y z => absurd ⟨x, y, z⟩ pB, fun x y z => absurd ⟨x, y, z⟩ pC,
      fun x y z w v => absurd ⟨x, y, z, w, v⟩ pD, fun x y z w v => absurd ⟨x, y, z, w, v⟩ pE⟩, u⟩
  obtain ⟨c', hS', hC', u, hu, hne⟩ := key
  have hE' := split_seg hk hn hP hS' hC'
  have hne' : segOf n k (π n) c' ≠ E := by
    intro e
    have uk : u ≠ k := by
      intro h; rw [h] at hne; exact hne (by rw [hS'.2.1]; exact hS.2.1.symm)
    have := congrFun e u
    rw [seg_cut hk hn hP hE (show u < k by omega)] at this
    unfold segOf at this; rw [if_neg (by omega), if_neg uk] at this
    have hcu : c u = cutOf (π n) E u := rfl
    split_ifs at this <;> omega
  show 1 < _
  rw [one_lt_card_iff]
  exact ⟨_, E, mem_filter.mpr ⟨mem_segsF hE', hE'⟩, mem_filter.mpr ⟨mem_segsF hE, hE⟩, hne'⟩

end
end SL
