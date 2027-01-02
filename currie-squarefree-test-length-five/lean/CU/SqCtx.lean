import CU.Sq

namespace CU
variable {α : Type*}
variable {a : ℕ → Fin 3} {len : Fin 3 → ℕ} {cont : Fin 3 → ℕ → α} {c : ℕ → ℕ} {g : ℕ → α}

/-- A square `xx` at position `P`, `|x| = L`, with `P` in block `i`, `P+L` in block `j` and
`P+2L` in block `k`. -/
structure Ctx (h : H a len cont c g) (P L i j k : ℕ) : Prop where
  L0 : 0 < L
  per : ∀ l < L, g (P+l) = g (P+L+l)
  hi1 : c i ≤ P
  hi2 : P < c (i+1)
  hj1 : c j ≤ P + L
  hj2 : P + L < c (j+1)
  hk1 : c k ≤ P + 2*L
  hk2 : P + 2*L < c (k+1)

namespace Ctx
variable {h : H a len cont c g} {P L i j k : ℕ} (X : Ctx h P L i j k)
include X

theorem period {y : ℕ} (h1 : P ≤ y) (h2 : y < P + L) : g y = g (y + L) := by
  have := X.per (y - P) (by omega)
  rw [show P + (y - P) = y by omega, show P + L + (y - P) = y + L by omega] at this; exact this

theorem ki : i + 5 ≤ k := by
  have hik : i ≤ k := h.le_of_c_lt_succ (by have := X.hi1; have := X.hk2; omega)
  by_contra hh
  exact h.noSq (i := i) (n := k - i + 1) (P := P) (L := L) (by omega) X.L0 X.hi1
    (by rw [show i + (k - i + 1) = k + 1 by omega]; exact le_of_lt X.hk2) X.per

theorem ij : i < j := by
  have hij : i ≤ j := h.le_of_c_lt_succ (by have := X.hi1; have := X.hj2; omega)
  rcases Nat.lt_or_ge i j with hh | hh
  · exact hh
  exfalso
  have hji : j = i := by omega
  subst hji
  have hk := X.ki
  obtain ⟨s, hs, hse⟩ : ∃ s, s < 4 ∧ a j = a (j+1+s) := by
    rcases h.window4 (a j) (j+1) with e | e | e | e
    · exact ⟨0, by norm_num, e⟩
    · exact ⟨1, by norm_num, by simpa [show j+1+1 = j+2 by ring] using e⟩
    · exact ⟨2, by norm_num, by simpa [show j+1+2 = j+3 by ring] using e⟩
    · exact ⟨3, by norm_num, by simpa [show j+1+3 = j+4 by ring] using e⟩
  -- blocks j+1 .. j+4 lie in [P+L, P+2L), hence have total length < len (a j)
  have e1 := h.cs (j+1+s)
  have m1 := h.c_le_add (j+1) s
  have m2 := h.c_le_add (j+1+s+1) (3 - s)
  have m3 := h.c_mono (show j+1+s+1+(3-s) ≤ k by omega)
  have hj := h.cs j
  have := X.hi1
  have := X.hi2
  have := X.hj1
  have := X.hk1
  rw [← hse] at e1
  have := X.hj2
  omega

theorem jk : j < k := by
  have hjk : j ≤ k := h.le_of_c_lt_succ (by have := X.hj1; have := X.hk2; omega)
  rcases Nat.lt_or_ge j k with hh | hh
  · exact hh
  exfalso
  have hkj : k = j := by omega
  subst hkj
  have hk := X.ki
  have hij := X.ij
  obtain ⟨s, hs, hse⟩ : ∃ s, s < 4 ∧ a k = a (i+1+s) := by
    rcases h.window4 (a k) (i+1) with e | e | e | e
    · exact ⟨0, by norm_num, e⟩
    · exact ⟨1, by norm_num, by simpa [show i+1+1 = i+2 by ring] using e⟩
    · exact ⟨2, by norm_num, by simpa [show i+1+2 = i+3 by ring] using e⟩
    · exact ⟨3, by norm_num, by simpa [show i+1+3 = i+4 by ring] using e⟩
  have e1 := h.cs (i+1+s)
  have m1 := h.c_le_add (i+1) s
  have m2 := h.c_le_add (i+1+s+1) (3 - s)
  have m3 := h.c_mono (show i+1+s+1+(3-s) ≤ k by omega)
  have hk' := h.cs k
  have := X.hj1
  have := X.hj2
  have := X.hi2
  have := X.hk1
  have := X.hk2
  rw [← hse] at e1
  omega

end Ctx
end CU
