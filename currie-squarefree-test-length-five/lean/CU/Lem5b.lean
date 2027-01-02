import CU.Lem5a

namespace CU
variable {α : Type*}
variable {a : ℕ → Fin 3} {len : Fin 3 → ℕ} {cont : Fin 3 → ℕ → α} {c : ℕ → ℕ} {g : ℕ → α}

namespace Ctx
variable {h : H a len cont c g} {P L i j k : ℕ} (X : Ctx h P L i j k)
include X

section
variable (hT : c k < c (i+1) + L)
include hT

theorem aik : a i = a k := by
  have hij := X.ij; have hjk := X.jk
  have ci := h.cs i; have ck := h.cs k
  have m1 := h.c_succ_le hij; have m2 := h.c_succ_le hjk
  have := X.hi1; have := X.hi2; have := X.hj1; have := X.hj2; have := X.hk1; have := X.hk2
  by_contra hne
  obtain ⟨e, he⟩ : ∃ e, e = c (i+1) + L - c k := ⟨_, rfl⟩
  refine h.noBorder hne (n := e) (by omega) (by omega) (by omega) ?_
  intro r hr
  have g1 := h.gc i (len (a i) - e + r) (by omega)
  have g2 := h.gc k r (by omega)
  rw [← g1, ← g2, show c i + (len (a i) - e + r) = c k - L + r by omega,
    X.period (by omega) (by omega)]
  congr 1; omega

theorem leftForb2 {l ι : ℕ} (hl1 : i < l) (hl2 : l ≤ j) (hl3 : l - i - 1 ≤ 3)
    (h0 : a ι = a k) (hd : ∀ d < l - i - 1, a (ι+1+d) = a (i+1+d))
    (hlast : a (ι + 1 + (l - i - 1)) = a k) : False := by
  have hij := X.ij; have hjk := X.jk; have hik := X.aik hT
  obtain ⟨hD, hval⟩ := h.transfer (ι+1) (i+1) (l-i-1) hd
  rw [show i + 1 + (l - i - 1) = l by omega] at hD
  have ci := h.cs i; have ck := h.cs k; have cι := h.cs ι; have cm := h.cs (ι+1+(l-i-1))
  rw [h0] at cι; rw [hlast] at cm; rw [hik] at ci
  have m4 := h.c_mono (show ι + 1 ≤ ι + 1 + (l - i - 1) by omega)
  have m1 := h.c_mono (show i + 1 ≤ l by omega); have m2 := h.c_mono hl2
  have m3 := h.c_succ_le hjk
  have := X.hi1; have := X.hi2; have := X.hj1; have := X.hj2; have := X.hk1; have := X.hk2
  obtain ⟨D, hDd⟩ : ∃ D, D = c l - c (i+1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = c (i+1) + L - c k := ⟨_, rfl⟩
  refine h.noSq (i := ι) (n := l - i - 1 + 2) (P := c (ι+1) - e) (L := e + D) (by omega)
    (by omega) (by omega) (by rw [show ι + (l - i - 1 + 2) = ι + 1 + (l - i - 1) + 1 by omega]; omega) ?_
  intro r hr
  have gk := h.gc k r (by omega)
  have gm := h.gc (ι+1+(l-i-1)) r (by rw [hlast]; omega)
  rw [hlast] at gm
  rw [show c (ι+1) - e + (e + D) + r = c (ι+1+(l-i-1)) + r by omega, gm, ← gk]
  by_cases hre : r < e
  · have g1 := h.gc ι (len (a k) - e + r) (by rw [h0]; omega)
    have g2 := h.gc i (len (a k) - e + r) (by rw [hik]; omega)
    rw [h0] at g1; rw [hik] at g2
    rw [show c (ι+1) - e + r = c ι + (len (a k) - e + r) by omega, g1, ← g2,
      show c i + (len (a k) - e + r) = c k - L + r by omega, X.period (by omega) (by omega)]
    congr 1; omega
  · rw [show c (ι+1) - e + r = c (ι+1) + (r - e) by omega, hval _ (by omega),
      X.period (y := c (i+1) + (r - e)) (by omega) (by omega)]
    congr 1; omega

theorem rightForb2 {l ι : ℕ} (hl1 : j ≤ l) (hl2 : l < k) (hl3 : k - l - 1 ≤ 3)
    (h0 : a ι = a k) (hd : ∀ d < k - l - 1, a (ι+1+d) = a (l+1+d))
    (hlast : a (ι + 1 + (k - l - 1)) = a k) : False := by
  have hij := X.ij; have hjk := X.jk; have hik := X.aik hT
  obtain ⟨hD, hval⟩ := h.transfer (ι+1) (l+1) (k-l-1) hd
  rw [show l + 1 + (k - l - 1) = k by omega] at hD
  have ci := h.cs i; have ck := h.cs k; have cι := h.cs ι; have cm := h.cs (ι+1+(k-l-1))
  rw [h0] at cι; rw [hlast] at cm; rw [hik] at ci
  have m4 := h.c_mono (show ι + 1 ≤ ι + 1 + (k - l - 1) by omega)
  have m1 := h.c_mono (show j + 1 ≤ l + 1 by omega); have m2 := h.c_mono (show l + 1 ≤ k by omega)
  have m3 := h.c_succ_le hij
  have := X.hi1; have := X.hi2; have := X.hj1; have := X.hj2; have := X.hk1; have := X.hk2
  obtain ⟨D, hDd⟩ : ∃ D, D = c k - c (l+1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = c (i+1) + L - c k := ⟨_, rfl⟩
  refine h.noSq (i := ι) (n := k - l - 1 + 2) (P := c ι + len (a k) - (D + e)) (L := D + e)
    (by omega) (by omega) (by omega)
    (by rw [show ι + (k - l - 1 + 2) = ι + 1 + (k - l - 1) + 1 by omega]; omega) ?_
  intro r hr
  have eL : g (c ι + len (a k) - (D + e) + r) = g (c (l+1) + r) := by
    have g1 := h.gc ι (len (a k) - (D + e) + r) (by rw [h0]; omega)
    have g2 := h.gc i (len (a k) - (D + e) + r) (by rw [hik]; omega)
    rw [h0] at g1; rw [hik] at g2
    rw [show c ι + len (a k) - (D + e) + r = c ι + (len (a k) - (D + e) + r) by omega, g1, ← g2,
      X.period (by omega) (by omega)]
    congr 1; omega
  rw [eL, show c ι + len (a k) - (D + e) + (D + e) + r = c (ι+1) + r by omega]
  by_cases hrD : r < D
  · exact (hval r (by omega)).symm
  · have gk := h.gc k (r - D) (by omega)
    have gm := h.gc (ι+1+(k-l-1)) (r - D) (by rw [hlast]; omega)
    rw [hlast] at gm
    rw [show c (ι+1) + r = c (ι+1+(k-l-1)) + (r - D) by omega, gm, ← gk]
    congr 1; omega

end

/-- Lemma 5′, second inequality: `|A″_i| + |A′_k| ≤ |x|`, i.e. `c (i+1) + L ≤ c k`. -/
theorem lem5b : c (i+1) + L ≤ c k := by
  by_contra hT'
  have hT : c k < c (i+1) + L := by omega
  have hki := X.ki; have hij := X.ij; have hjk := X.jk; have hik := X.aik hT
  have nL : ∀ l, i < l → l ≤ j → l - i - 1 ≤ 3 → a l ≠ a k := fun l h1 h2 h3 heq =>
    X.leftForb2 hT h1 h2 h3 (ι := i) hik (fun d _ => rfl)
      (by rw [show i+1+(l-i-1) = l by omega]; exact heq)
  have nR : ∀ l, j ≤ l → l < k → k - l - 1 ≤ 3 → a l ≠ a k := fun l h1 h2 h3 heq =>
    X.rightForb2 hT h1 h2 h3 (ι := l) heq (fun d _ => by rw [show l+1+d = l+1+d by rfl])
      (by rw [show l+1+(k-l-1) = k by omega])
  have hx : ∀ s, i < s → s < k → (s ≤ j ∧ s - i - 1 ≤ 3 ∨ j ≤ s ∧ k - s - 1 ≤ 3) → a s ≠ a k := by
    intro s hs1 hs2 hs3
    rcases hs3 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact nL s hs1 a1 a2
    · exact nR s a1 hs2 a2
  by_cases hk4 : j + 4 ≤ k
  · rcases h.window4 (a k) (k-4) with e | e | e | e
    · exact hx (k-4) (by omega) (by omega) (by omega) e.symm
    · exact hx (k-4+1) (by omega) (by omega) (by omega) e.symm
    · exact hx (k-4+2) (by omega) (by omega) (by omega) e.symm
    · exact hx (k-4+3) (by omega) (by omega) (by omega) e.symm
  · rcases h.window4 (a k) (i+1) with e | e | e | e
    · exact hx (i+1) (by omega) (by omega) (by omega) e.symm
    · exact hx (i+1+1) (by omega) (by omega) (by omega) e.symm
    · exact hx (i+1+2) (by omega) (by omega) (by omega) e.symm
    · exact hx (i+1+3) (by omega) (by omega) (by omega) e.symm

end Ctx
end CU
