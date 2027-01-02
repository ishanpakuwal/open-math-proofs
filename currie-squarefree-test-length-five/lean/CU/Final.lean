import CU.Lem6

namespace CU
variable {α : Type*}
variable {a : ℕ → Fin 3} {len : Fin 3 → ℕ} {cont : Fin 3 → ℕ → α} {c : ℕ → ℕ} {g : ℕ → α}

theorem finalLetters : ∀ (S : Bool) (x y z z1 z2 zm : Fin 3), Forb3 S x y z = true → x ≠ z1 → y ≠ z1 →
    zm ≠ y → zm ≠ z → z1 ≠ z2 → Forb3 S x z1 z2 = false → Forb3 S zm y z1 = false →
    ¬ (zm = z1 ∧ y = z2) → False := by decide

namespace Ctx
variable {h : H a len cont c g} {P L i j k : ℕ} (X : Ctx h P L i j k)
include X

theorem matchStep (hck : c k = c j + L) {d : ℕ} (hd1 : d + 1 ≤ j - i - 1) (hd2 : d + 1 ≤ k - j - 1)
    (hc : c (j - d) + L = c (k - d)) :
    a (j - d - 1) = a (k - d - 1) ∧ c (j - d - 1) + L = c (k - d - 1) := by
  have hij := X.ij; have hjk := X.jk
  have := X.hi1; have := X.hi2; have := X.hj1; have := X.hj2; have := X.hk1; have := X.hk2
  have cu := h.cs (j-d-1); have cv := h.cs (k-d-1)
  rw [show j - d - 1 + 1 = j - d by omega] at cu; rw [show k - d - 1 + 1 = k - d by omega] at cv
  have m1 := h.c_mono (show i + 1 ≤ j - d - 1 by omega); have m2 := h.c_mono (show j - d ≤ j by omega)
  have m3 := h.c_mono (show j + 1 ≤ k - d - 1 by omega); have m4 := h.c_mono (show k - d ≤ k by omega)
  by_cases hle : len (a (j-d-1)) ≤ len (a (k-d-1))
  · have e := h.suff_eq hle (fun r hr => by
      rw [← h.gc _ r hr, ← h.gc (k-d-1) _ (by omega), X.period (by omega) (by omega)]
      congr 1; omega)
    exact ⟨e, by rw [e] at cu; omega⟩
  · exfalso
    have e := h.suff_eq (u := a (k-d-1)) (v := a (j-d-1)) (by omega) (fun r hr => by
      rw [← h.gc _ r hr, ← h.gc (j-d-1) _ (by omega)]
      rw [show c (k-d-1) + r = c (j-d-1) + (len (a (j-d-1)) - len (a (k-d-1)) + r) + L by omega,
        ← X.period (by omega) (by omega)])
    rw [e] at hle; omega

theorem matchAll (hck : c k = c j + L) : ∀ d, d ≤ j - i - 1 → d ≤ k - j - 1 →
    c (j - d) + L = c (k - d) ∧ ∀ s, 1 ≤ s → s ≤ d → a (j - s) = a (k - s) := by
  intro d
  induction d with
  | zero => intro _ _; exact ⟨by simpa using hck.symm, fun s h1 h2 => by omega⟩
  | succ d ih =>
    intro h1 h2
    obtain ⟨hc, hs⟩ := ih (by omega) (by omega)
    obtain ⟨e1, e2⟩ := X.matchStep hck (by omega) (by omega) hc
    refine ⟨by rw [show j - (d+1) = j - d - 1 by omega, show k - (d+1) = k - d - 1 by omega]; exact e2, ?_⟩
    intro s hs1 hs2
    rcases Nat.lt_or_ge s (d+1) with hlt | hge
    · exact hs s hs1 (by omega)
    · rw [show s = d + 1 by omega, show j - (d+1) = j - d - 1 by omega,
        show k - (d+1) = k - d - 1 by omega]; exact e1

/-- The main contradiction: no square in the image. -/
theorem false (S : Bool) (mo : ∀ wd, MustOcc S wd = true → Occ a wd)
    (av : ∀ l, Forb3 S (a l) (a (l+1)) (a (l+2)) = false) : False := by
  have hck := X.six S mo
  have hki := X.ki; have hij := X.ij; have hjk := X.jk
  have := X.hi1; have := X.hi2; have := X.hj1; have := X.hj2; have := X.hk1; have := X.hk2
  have h5 := X.lem5b
  -- j - i = k - j
  have heq : j - i = k - j := by
    rcases Nat.lt_trichotomy (j - i) (k - j) with hlt | heq | hgt
    · exfalso
      obtain ⟨hc, -⟩ := X.matchAll hck (j - i - 1) le_rfl (by omega)
      rw [show j - (j - i - 1) = i + 1 by omega] at hc
      -- block r0 = k - (j - i) ends at c (i+1) + L
      have cr := h.cs (k - (j - i))
      rw [show k - (j - i) + 1 = k - (j - i - 1) by omega] at cr
      have mr := h.c_mono (show j + 1 ≤ k - (j - i) by omega)
      have ci := h.cs i
      have hle : len (a (k - (j-i))) < len (a i) := by omega
      have e := h.suff_eq hle.le (fun r hr => by
        rw [← h.gc _ r hr, ← h.gc i _ (by omega), X.period (y := c i + (len (a i) - len (a (k-(j-i))) + r))
          (by omega) (by omega)]
        congr 1; omega)
      rw [e] at hle; omega
    · exact heq
    · exfalso
      obtain ⟨hc, -⟩ := X.matchAll hck (k - j - 1) (by omega) le_rfl
      rw [show k - (k - j - 1) = j + 1 by omega] at hc
      have cs0 := h.cs (j - (k - j))
      rw [show j - (k - j) + 1 = j - (k - j - 1) by omega] at cs0
      have ms := h.c_mono (show i + 1 ≤ j - (k - j) by omega)
      have ms2 := h.c_mono (show j - (k - j - 1) ≤ j by omega)
      have mi := h.c_succ_le hij
      have cj := h.cs j
      have hle : len (a (j - (k-j))) < len (a j) := by omega
      have e := h.suff_eq hle.le (fun r hr => by
        rw [← h.gc _ r hr, ← h.gc j _ (by omega), X.period (y := c (j - (k-j)) + r) (by omega) (by omega)]
        congr 1; omega)
      rw [e] at hle; omega
  obtain ⟨hc, hs⟩ := X.matchAll hck (j - i - 1) le_rfl (by omega)
  rw [show j - (j - i - 1) = i + 1 by omega, show k - (j - i - 1) = j + 1 by omega] at hc
  -- the word a_i a_j a_k does not occur
  have noOcc : ∀ ι, a ι = a i → a (ι+1) = a j → a (ι+2) = a k → False := by
    intro ι e0 e1 e2
    have c0 := h.cs ι; have c1 := h.cs (ι+1); have ci := h.cs i; have cj := h.cs j; have ck := h.cs k
    rw [e0] at c0; rw [e1] at c1
    rw [show ι + 1 + 1 = ι + 2 by ring] at c1
    refine h.noSq (i := ι) (n := 3) (P := c ι + (P - c i)) (L := (c (i+1) - P) + (P + L - c j))
      (by norm_num) (by omega) (by omega) (by
        have := h.cs (ι+2); rw [e2, show ι + 2 + 1 = ι + 3 by ring] at this; omega) ?_
    intro r hr
    by_cases hrs : r < c (i+1) - P
    · have g1 := h.gc ι (P - c i + r) (by rw [e0]; omega)
      have g2 := h.gc (ι+1) (P + L - c j + r) (by rw [e1]; omega)
      rw [e0] at g1; rw [e1] at g2
      rw [show c ι + (P - c i) + r = c ι + (P - c i + r) by ring, g1, ← h.gc i _ (by omega),
        show c ι + (P - c i) + (c (i+1) - P + (P + L - c j)) + r = c (ι+1) + (P + L - c j + r) by omega,
        g2, ← h.gc j _ (by omega), show c i + (P - c i + r) = P + r by omega,
        show c j + (P + L - c j + r) = P + r + L by omega]
      exact X.period (by omega) (by omega)
    · have g1 := h.gc (ι+1) (r - (c (i+1) - P)) (by rw [e1]; omega)
      have g2 := h.gc (ι+2) (r - (c (i+1) - P)) (by rw [e2]; omega)
      rw [e1] at g1; rw [e2] at g2
      rw [show c ι + (P - c i) + r = c (ι+1) + (r - (c (i+1) - P)) by omega, g1,
        show c ι + (P - c i) + (c (i+1) - P + (P + L - c j)) + r = c (ι+2) + (r - (c (i+1) - P)) by omega,
        g2, ← h.gc j _ (by omega), ← h.gc k _ (by omega), hck,
        show c j + L + (r - (c (i+1) - P)) = c j + (r - (c (i+1) - P)) + L by ring]
      exact X.period (by omega) (by omega)
  -- a_i ≠ a_j and a_j ≠ a_k (otherwise w has a square)
  have hm : j - i - 1 ≥ 2 := by omega
  have zz : ∀ l, 1 ≤ l → l ≤ j - i - 1 → a (i + l) = a (j + l) := fun l h1 h2 => by
    have := hs (j - i - l) (by omega) (by omega)
    rw [show j - (j - i - l) = i + l by omega, show k - (j - i - l) = j + l by omega] at this
    exact this
  have hne1 : a i ≠ a j := by
    intro e
    obtain ⟨l, hl, hne⟩ := h.sq i (j - i) (by omega)
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact hne (by simpa [show i + (j - i) = j by omega] using e)
    · exact hne (by rw [show i + (j - i) + l = j + l by omega]; exact zz l hl0 (by omega))
  have hne2 : a j ≠ a k := by
    intro e
    obtain ⟨l, hl, hne⟩ := h.sq (i+1) (j - i) (by omega)
    rcases Nat.lt_or_ge l (j - i - 1) with hl1 | hl1
    · have := zz (l+1) (by omega) (by omega)
      rw [show i + 1 + (j - i) + l = j + (l+1) by omega, show i + 1 + l = i + (l+1) by omega] at hne
      exact hne this
    · rw [show i + 1 + l = j by omega, show i + 1 + (j - i) + l = k by omega] at hne
      exact hne e
  -- so a_i a_j a_k is forbidden in the class
  have hF : Forb3 S (a i) (a j) (a k) = true := by
    by_contra hF
    have hmo : MustOcc S [a i, a j, a k] = true := by
      simp only [MustOcc]; simp [hne1, hne2]; simpa using hF
    obtain ⟨ι, e0, e1, e2⟩ := occ3 rfl (mo _ hmo)
    exact noOcc ι e0 e1 e2
  have z1 := zz 1 le_rfl (by omega)
  have z2 := zz 2 (by omega) (by omega)
  have zm := hs 1 le_rfl (by omega)
  have a1 := h.sq1 i; have a2 := h.sq1 j; have a3 := h.sq1 (j-1); have a4 := h.sq1 (k-1)
  rw [show j - 1 + 1 = j by omega] at a3; rw [show k - 1 + 1 = k by omega] at a4
  have a5 := h.sq1 (i+1)
  have f1 := av i; have f2 := av (j-1)
  have s2 := h.sq2 (j-1)
  rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at f2
  rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega, show j - 1 + 3 = j + 2 by omega] at s2
  rw [z1] at a1 a5 f1; rw [show i + 1 + 1 = i + 2 by ring, z2] at a5 f1
  rw [zm] at a3
  rw [zm] at f2 s2
  rw [← zm] at a4
  exact finalLetters S (a i) (a j) (a k) (a (j+1)) (a (j+2)) (a (k-1)) hF a1 a2 a3
    (by rw [← zm]; exact a4) a5 f1 f2 s2

end Ctx
end CU

namespace CU
variable {α : Type*}
variable {a : ℕ → Fin 3} {len : Fin 3 → ℕ} {cont : Fin 3 → ℕ → α} {c : ℕ → ℕ} {g : ℕ → α}

/-- Positional form of the theorem: the image word has no square. -/
theorem H.noSquare (h : H a len cont c g) (S : Bool) (mo : ∀ wd, MustOcc S wd = true → Occ a wd)
    (av : ∀ l, Forb3 S (a l) (a (l+1)) (a (l+2)) = false) :
    ∀ P L, 0 < L → ∃ l < L, g (P+l) ≠ g (P+L+l) := by
  intro P L hL
  by_contra hh
  push_neg at hh
  obtain ⟨i, hi1, hi2⟩ := h.block P
  obtain ⟨j, hj1, hj2⟩ := h.block (P+L)
  obtain ⟨k, hk1, hk2⟩ := h.block (P+2*L)
  exact (Ctx.mk (h := h) (i := i) (j := j) (k := k) hL hh hi1 hi2 hj1 hj2 hk1 hk2).false S mo av

end CU
