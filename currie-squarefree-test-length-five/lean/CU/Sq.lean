import CU.Core

namespace CU
variable {α : Type*}
variable {a : ℕ → Fin 3} {len : Fin 3 → ℕ} {cont : Fin 3 → ℕ → α} {c : ℕ → ℕ} {g : ℕ → α}

namespace H
variable (h : H a len cont c g)
include h

theorem sq1 (l : ℕ) : a l ≠ a (l+1) := by
  obtain ⟨d, hd, hne⟩ := h.sq l 1 one_pos
  have : d = 0 := by omega
  subst this; simpa using hne

theorem sq2 (l : ℕ) : ¬ (a l = a (l+2) ∧ a (l+1) = a (l+3)) := by
  rintro ⟨e1, e2⟩
  obtain ⟨d, hd, hne⟩ := h.sq l 2 two_pos
  interval_cases d
  · exact hne (by simpa using e1)
  · exact hne (by simpa [show l + 2 + 1 = l + 3 by ring] using e2)

theorem sq3 (l : ℕ) : ¬ (a l = a (l+3) ∧ a (l+1) = a (l+4) ∧ a (l+2) = a (l+5)) := by
  rintro ⟨e1, e2, e3⟩
  obtain ⟨d, hd, hne⟩ := h.sq l 3 (by norm_num)
  interval_cases d
  · exact hne (by simpa using e1)
  · exact hne (by simpa [show l + 3 + 1 = l + 4 by ring] using e2)
  · exact hne (by simpa [show l + 3 + 2 = l + 5 by ring] using e3)

/-- Every letter occurs among four consecutive letters of a square-free word. -/
theorem window4 (x : Fin 3) (l : ℕ) : x = a l ∨ x = a (l+1) ∨ x = a (l+2) ∨ x = a (l+3) := by
  have s1 := h.sq1 l; have s2 := h.sq1 (l+1); have s3 := h.sq1 (l+2)
  have t1 := h.sq2 l
  simp only [show l+1+1 = l+2 by ring, show l+2+1 = l+3 by ring] at s2 s3
  revert s1 s2 s3 t1
  generalize a l = y0; generalize a (l+1) = y1; generalize a (l+2) = y2; generalize a (l+3) = y3
  revert x y0 y1 y2 y3; decide

end H
end CU

namespace CU
namespace H
variable {α : Type*}
variable {a : ℕ → Fin 3} {len : Fin 3 → ℕ} {cont : Fin 3 → ℕ → α} {c : ℕ → ℕ} {g : ℕ → α}
variable (h : H a len cont c g)
include h

theorem sq4 (l : ℕ) :
    ¬ (a l = a (l+4) ∧ a (l+1) = a (l+5) ∧ a (l+2) = a (l+6) ∧ a (l+3) = a (l+7)) := by
  rintro ⟨e1, e2, e3, e4⟩
  obtain ⟨d, hd, hne⟩ := h.sq l 4 (by norm_num)
  interval_cases d
  · exact hne (by simpa using e1)
  · exact hne (by simpa [show l + 4 + 1 = l + 5 by ring] using e2)
  · exact hne (by simpa [show l + 4 + 2 = l + 6 by ring] using e3)
  · exact hne (by simpa [show l + 4 + 3 = l + 7 by ring] using e4)

end H
end CU
