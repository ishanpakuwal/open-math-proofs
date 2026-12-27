import Mathlib

namespace Cds

/-- Old position of the letter at new position `i` after swapping the blocks
`(g1, g2]` and `(g3, g4]` of positions (the middle block `(g2, g3]` stays). -/
def iota (g1 g2 g3 g4 i : ℕ) : ℕ :=
  if i ≤ g1 then i
  else if i ≤ g1 + (g4 - g3) then i - g1 + g3
  else if i ≤ g1 + (g4 - g2) then i - g1 - (g4 - g3) + g2
  else if i ≤ g4 then i - (g4 - g2)
  else i

/-- Cyclic predecessor of a position in `0..n`. -/
def pm (n j : ℕ) : ℕ := if j = 0 then n else j - 1

/-- Old position of the new cyclic predecessor of old position `j`. -/
def Jf (g1 g2 g3 g4 n j : ℕ) : ℕ :=
  if j = g3 + 1 ∧ g3 < g4 then g1
  else if j = g2 + 1 ∧ g2 < g3 then (if g3 < g4 then g4 else g1)
  else if j = g1 + 1 ∧ g1 < g2 then (if g2 < g3 then g3 else if g3 < g4 then g4 else g1)
  else if j = (g4 + 1) % (n + 1) then
    (if g1 < g2 then g2 else if g2 < g3 then g3 else if g3 < g4 then g4 else g1)
  else pm n j

variable {g1 g2 g3 g4 n : ℕ}

lemma iota_le (h12 : g1 ≤ g2) (h23 : g2 ≤ g3) (h34 : g3 ≤ g4) (h4 : g4 ≤ n) (i : ℕ) (hi : i ≤ n) :
    iota g1 g2 g3 g4 i ≤ n := by
  unfold iota; split_ifs <;> omega

lemma iota_inj (h12 : g1 ≤ g2) (h23 : g2 ≤ g3) (h34 : g3 ≤ g4) {i i' : ℕ}
    (h : iota g1 g2 g3 g4 i = iota g1 g2 g3 g4 i') : i = i' := by
  unfold iota at h; split_ifs at h <;> omega

lemma iota_zero : iota g1 g2 g3 g4 0 = 0 := by unfold iota; simp

set_option maxHeartbeats 8000000 in
lemma iota_pm (h12 : g1 ≤ g2) (h23 : g2 ≤ g3) (h34 : g3 ≤ g4) (h14 : g1 < g4) (h4 : g4 ≤ n)
    (i : ℕ) (hi : i ≤ n) :
    iota g1 g2 g3 g4 (pm n i) = Jf g1 g2 g3 g4 n (iota g1 g2 g3 g4 i) := by
  have key : (g4 + 1) % (n + 1) = if g4 = n then 0 else g4 + 1 := by
    split_ifs with hn
    · subst hn; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  unfold Jf
  rw [key]
  unfold iota pm
  split_ifs <;> omega

end Cds
