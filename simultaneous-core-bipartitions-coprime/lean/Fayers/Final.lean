import Fayers.Prop27

/-!
# Fayers' Conjectures 4.6 and 4.7, with Fayers' own definition of cores

`IsCore s c d` is Fayers' definition (Section 2.3): no other bipartition has the same
`(s | c, d)`-content, the content being the multiset of residues `j - i + c_k` of the nodes.
Stage 1 used Proposition 2.7 as the definition; `isCore_iff_coreS` and `isCore_iff_core0`
(file `Prop27.lean`) prove Proposition 2.7 for the charges needed here, so nothing is assumed.
-/

open Finset

namespace Fayers

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **Fayers, Conjecture 4.6**, with Fayers' content definition of cores. For `s ≥ 1`,
`0 ≤ a, b < s` with `gcd(s, a - b) = 1`, the set `C(s | 0, a) ∩ C(s | 0, b)` is finite and
nonempty, and the average of `|λ| + |μ|` over it is `(s + 1)(a(s - a) + b(s - b) + 1 - s)/12`. -/
theorem fayers_4_6 (s : ℕ) (hs : 1 ≤ s) (a b : ℕ) (ha : a < s) (hb : b < s)
    (hg : Int.gcd (s : ℤ) ((a : ℤ) - b) = 1) :
    ∃ T : Finset (Ptn × Ptn), (∀ p, p ∈ T ↔ IsCore s 0 a p ∧ IsCore s 0 b p) ∧ 0 < T.card ∧
      12 * ∑ p ∈ T, ((p.1.size : ℤ) + p.2.size) =
        ((s : ℤ) + 1) * ((a : ℤ) * (s - a) + (b : ℤ) * (s - b) + 1 - s) * T.card := by
  have : NeZero s := ⟨by omega⟩
  obtain ⟨T, hT, hpos, hsum⟩ := fayers_conjecture_4_6 s hs a b ha hb hg
  exact ⟨T, fun p => by rw [hT, isCore_iff_coreS ha, isCore_iff_coreS hb], hpos, hsum⟩

/-- **Fayers, Conjecture 4.7**, with Fayers' content definition of cores. For `s ≥ 1`,
`0 ≤ a < s`, `b ≥ 0` with `gcd(s, a - b) = 1`, the set `C(s | 0, a) ∩ C(0 | 0, b)` is finite and
nonempty, and the average of `|λ| + |μ|` over it is
`((s + 1) a (s - a) + (s - 1)(b - 1)(b + s + 1))/12`. -/
theorem fayers_4_7 (s : ℕ) (hs : 1 ≤ s) (a b : ℕ) (ha : a < s)
    (hg : Int.gcd (s : ℤ) ((a : ℤ) - b) = 1) :
    ∃ T : Finset (Ptn × Ptn), (∀ p, p ∈ T ↔ IsCore s 0 a p ∧ IsCore 0 0 b p) ∧ 0 < T.card ∧
      12 * ∑ p ∈ T, ((p.1.size : ℤ) + p.2.size) =
        (((s : ℤ) + 1) * a * (s - a) + ((s : ℤ) - 1) * ((b : ℤ) - 1) * (b + s + 1)) * T.card := by
  have : NeZero s := ⟨by omega⟩
  obtain ⟨T, hT, hpos, hsum⟩ := fayers_conjecture_4_7 s hs a b ha hg
  exact ⟨T, fun p => by rw [hT, isCore_iff_coreS ha, isCore_iff_core0 b], hpos, hsum⟩

/-- For `s = 1` the content definition gives Fayers' convention `C(1 | 0, 0) = {(∅, ∅)}`. -/
theorem isCore_one (p : Ptn × Ptn) : IsCore 1 0 (0 : ℕ) p ↔ p = (Ptn.empty, Ptn.empty) := by
  rw [isCore_iff_coreS (show 0 < 1 by norm_num)]
  have hval : Valid (fun r : ZMod 1 => (r.val : ℤ)) := fun r => val_cast r
  have hE : Ptn.empty.B = maya (fun r : ZMod 1 => (r.val : ℤ)) := empty_maya
  have key : ∀ l : Ptn, ∀ x : ZMod 1 → ℤ, Valid x → l.B = maya x → l = Ptn.empty := by
    intro l x hx hB
    have h1 := (size_of_maya l hx hB).1
    have hx0 : x = fun r : ZMod 1 => (r.val : ℤ) := by
      funext r
      have hr : r = 0 := Subsingleton.elim r 0
      rw [Fintype.sum_subsingleton _ (0 : ZMod 1), Fintype.sum_subsingleton _ (0 : ZMod 1)] at h1
      subst hr; exact h1
    exact Ptn.eq_of_B_eq (by rw [hB, hE, hx0])
  obtain ⟨l, m⟩ := p
  constructor
  · intro h
    obtain ⟨hl, hm⟩ := coreS_core h
    obtain ⟨x, hx, hBx⟩ := exists_sset l hl
    obtain ⟨y, hy, hBy⟩ := exists_sset m hm
    rw [key l x hx hBx, key m y hy hBy]
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [coreS_iff (show 0 < 1 by norm_num) hval hval ⟨rfl, rfl⟩ hE hE]
    refine ⟨0, mem_U01.2 ⟨fun j => Or.inl rfl, by simp⟩, fun j => ?_⟩
    simp

end Fayers
