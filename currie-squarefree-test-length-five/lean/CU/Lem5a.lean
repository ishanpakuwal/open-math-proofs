import CU.SqCtx
import CU.Cls

namespace CU
variable {α : Type*}
variable {a : ℕ → Fin 3} {len : Fin 3 → ℕ} {cont : Fin 3 → ℕ → α} {c : ℕ → ℕ} {g : ℕ → α}

namespace Ctx
variable {h : H a len cont c g} {P L i j k : ℕ} (X : Ctx h P L i j k)
include X

section
variable (hT : L < len (a j))
include hT

theorem Tper {s : ℕ} (hs : s < len (a j) - L) : g (c j + s) = g (c j + s + L) := by
  have := X.ij; have := X.jk
  have := h.c_succ_le X.ij; have := h.c_succ_le X.jk; have := h.cs j
  have := X.hi2; have := X.hk1
  exact X.period (by omega) (by omega)

/-- Left side of Lemma 5′ (first inequality): `t zs t` does not occur, where `zs` is a
suffix of `a_{i+1} … a_{j-1}` of length ≤ 3 and `t = a_j`. -/
theorem leftForb {l ι : ℕ} (hl1 : i < l) (hl2 : l ≤ j) (hl3 : j - l ≤ 3)
    (h0 : a ι = a j) (hd : ∀ d < j - l, a (ι+1+d) = a (l+d))
    (hlast : a (ι + 1 + (j - l)) = a j) : False := by
  have hij := X.ij; have hjk := X.jk
  obtain ⟨hD, hval⟩ := h.transfer (ι+1) l (j-l) hd
  rw [show l + (j - l) = j by omega] at hD
  have cj1 := h.cs j; have cι := h.cs ι; have cm := h.cs (ι+1+(j-l))
  rw [h0] at cι; rw [hlast] at cm
  have m4 := h.c_mono (show ι + 1 ≤ ι + 1 + (j - l) by omega)
  have m1 := h.c_succ_le hl1; have m2 := h.c_mono hl2; have m3 := h.c_succ_le hjk
  have := X.hi2; have := X.hj1; have := X.hk1; have := X.hj2
  obtain ⟨D, hDd⟩ : ∃ D, D = c j - c l := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = len (a j) - L := ⟨_, rfl⟩
  have hDL : D < L := by omega
  refine h.noSq (i := ι) (n := j - l + 2) (P := c (ι+1) - (D + e)) (L := D + e) (by omega)
    (by omega) (by omega) (by rw [show ι + (j - l + 2) = ι + 1 + (j - l) + 1 by omega]; omega) ?_
  intro r hr
  have eR : c (ι+1) - (D+e) + (D+e) + r = c (ι+1) + r := by omega
  have eL : g (c (ι+1) - (D+e) + r) = g (c j + (L - D + r)) := by
    have e1 := h.gc ι (len (a j) - (D+e) + r) (by rw [h0]; omega)
    have e2 := h.gc j (len (a j) - (D+e) + r) (by omega)
    rw [h0] at e1
    rw [show c (ι+1) - (D+e) + r = c ι + (len (a j) - (D+e) + r) by omega, e1, ← e2]
    congr 2; omega
  rw [eR, eL]
  by_cases hrD : r < D
  · rw [hval r (by omega), show c j + (L - D + r) = c l + r + L by omega]
    exact (X.period (by omega) (by omega)).symm
  · have hs : r - D < e := by omega
    have e1 := h.gc (ι+1+(j-l)) (r - D) (by rw [hlast]; omega)
    have e2 := h.gc j (r - D) (by omega)
    rw [hlast] at e1
    rw [show c (ι+1) + r = c (ι+1+(j-l)) + (r - D) by omega, e1, ← e2,
      show c j + (L - D + r) = c j + (r - D) + L by omega]
    exact (X.Tper hT (by omega)).symm

/-- Right side of Lemma 5′ (first inequality). -/
theorem rightForb {l ι : ℕ} (hl1 : j < l) (hl2 : l ≤ k) (hl3 : l - j - 1 ≤ 3)
    (h0 : a ι = a j) (hd : ∀ d < l - j - 1, a (ι+1+d) = a (j+1+d))
    (hlast : a (ι + 1 + (l - j - 1)) = a j) : False := by
  have hij := X.ij; have hjk := X.jk
  obtain ⟨hD, hval⟩ := h.transfer (ι+1) (j+1) (l-j-1) hd
  rw [show j + 1 + (l - j - 1) = l by omega] at hD
  have cj1 := h.cs j; have cι := h.cs ι; have cm := h.cs (ι+1+(l-j-1))
  rw [h0] at cι; rw [hlast] at cm
  have m4 := h.c_mono (show ι + 1 ≤ ι + 1 + (l - j - 1) by omega)
  have m2 := h.c_mono hl2; have m3 := h.c_mono (show j + 1 ≤ l by omega)
  have := X.hi2; have := X.hj1; have := X.hk1; have := X.hj2
  have := h.c_succ_le hij
  set D := c l - c (j+1) with hDdef
  set e := len (a j) - L with he
  refine h.noSq (i := ι) (n := l - j - 1 + 2) (P := c (ι+1) - e) (L := e + D) (by omega)
    (by omega) (by omega) (by rw [show ι + (l - j - 1 + 2) = ι + 1 + (l - j - 1) + 1 by omega]; omega) ?_
  intro r hr
  rw [show c (ι+1) - e + (e + D) + r = c (ι+1+(l-j-1)) + r by omega,
    h.gc _ _ (by rw [hlast]; omega), hlast, ← h.gc j _ (by omega)]
  by_cases hre : r < e
  · rw [show c (ι+1) - e + r = c ι + (len (a j) - e + r) by omega, h.gc ι _ (by rw [h0]; omega),
      h0, ← h.gc j _ (by omega), show c j + (len (a j) - e + r) = c j + r + L by omega]
    exact (X.Tper hT hre).symm
  · rw [show c (ι+1) - e + r = c (ι+1) + (r - e) by omega, hval _ (by omega),
      show c j + r = c j + e + (r - e) by omega]
    rw [X.period (y := c j + e + (r - e)) (by omega) (by omega)]
    congr 1; omega

/-- Case (i): if `a_{k-1} = a_i` and `a_{i+1} = a_k`, the image of `a_j` contains a square. -/
theorem caseI (hm : i + 2 ≤ j) (hn : j + 2 ≤ k) (e1 : a (k-1) = a i) (e2 : a (i+1) = a k) :
    False := by
  have hij := X.ij; have hjk := X.jk
  have cj1 := h.cs j; have ci := h.cs i; have ci1 := h.cs (i+1); have ck := h.cs k
  have ck1 := h.cs (k-1)
  rw [show k - 1 + 1 = k by omega, e1] at ck1
  rw [e2, show i + 1 + 1 = i + 2 by ring] at ci1
  have m1 := h.c_mono (show i + 2 ≤ j by omega); have m2 := h.c_mono (show j + 1 ≤ k - 1 by omega)
  have := X.hi1; have := X.hi2; have := X.hj1; have := X.hk1; have := X.hj2; have := X.hk2
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = c (i+1) - P := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = P + 2*L - c k := ⟨_, rfl⟩
  refine h.noSq (i := j) (n := 1) (P := c k - L - σ) (L := σ + ρ) (by norm_num) (by omega)
    (by omega) (by omega) ?_
  intro r hr
  have eR : c k - L - σ + (σ + ρ) + r = P + L + r := by omega
  rw [eR]
  have p1 := X.period (y := c k - L - σ + r) (by omega) (by omega)
  rw [p1]
  by_cases hrs : r < σ
  · have g1 := h.gc (k-1) (len (a i) - σ + r) (by rw [e1]; omega)
    have g2 := h.gc i (len (a i) - σ + r) (by omega)
    rw [e1] at g1
    have p2 := X.period (y := P + r) (by omega) (by omega)
    rw [show c k - L - σ + r + L = c (k-1) + (len (a i) - σ + r) by omega, g1, ← g2,
      show P + L + r = P + r + L by ring, ← p2]
    congr 1; omega
  · have g1 := h.gc k (r - σ) (by omega)
    have g2 := h.gc (i+1) (r - σ) (by rw [e2]; omega)
    rw [e2] at g2
    have p2 := X.period (y := c (i+1) + (r - σ)) (by omega) (by omega)
    rw [show c k - L - σ + r + L = c k + (r - σ) by omega, g1, ← g2, p2]
    congr 1; omega

end

end Ctx

theorem occ3 {wd : List (Fin 3)} {x y z : Fin 3} (hw : wd = [x, y, z]) (ho : Occ a wd) :
    ∃ ι, a ι = x ∧ a (ι+1) = y ∧ a (ι+2) = z := by
  subst hw; obtain ⟨ι, hι⟩ := ho
  exact ⟨ι, by simpa using hι 0 (by simp), by simpa using hι 1 (by simp), by simpa using hι 2 (by simp)⟩

theorem occ4 {wd : List (Fin 3)} {x y z u : Fin 3} (hw : wd = [x, y, z, u]) (ho : Occ a wd) :
    ∃ ι, a ι = x ∧ a (ι+1) = y ∧ a (ι+2) = z ∧ a (ι+3) = u := by
  subst hw; obtain ⟨ι, hι⟩ := ho
  exact ⟨ι, by simpa using hι 0 (by simp), by simpa using hι 1 (by simp),
    by simpa using hι 2 (by simp), by simpa using hι 3 (by simp)⟩

namespace Ctx
variable {h : H a len cont c g} {P L i j k : ℕ} (X : Ctx h P L i j k)
include X

/-- Lemma 5′, first inequality: `|A″_j| + |A′_j| ≤ |x|`, i.e. `len (a j) ≤ L`. -/
theorem lem5a (S : Bool) (mo : ∀ wd, MustOcc S wd = true → Occ a wd) : len (a j) ≤ L := by
  by_contra hT'
  have hT : L < len (a j) := by omega
  have hki := X.ki; have hij := X.ij; have hjk := X.jk
  have nL : ∀ l, i < l → l ≤ j → j - l ≤ 3 → a (l-1) ≠ a j := fun l h1 h2 h3 heq =>
    X.leftForb hT h1 h2 h3 (ι := l-1) heq (fun d _ => by rw [show l-1+1+d = l+d by omega])
      (by rw [show l-1+1+(j-l) = j by omega])
  have nR : ∀ l, j < l → l ≤ k → l - j - 1 ≤ 3 → a l ≠ a j := fun l h1 h2 h3 heq =>
    X.rightForb hT h1 h2 h3 (ι := j) rfl (fun d _ => rfl)
      (by rw [show j+1+(l-j-1) = l by omega]; exact heq)
  have hm : j ≤ i + 3 := by
    by_contra hh
    rcases h.window4 (a j) (j-4) with e | e | e | e
    · exact nL (j-3) (by omega) (by omega) (by omega) (by rw [show j-3-1 = j-4 by omega]; exact e.symm)
    · exact nL (j-2) (by omega) (by omega) (by omega) (by rw [show j-2-1 = j-4+1 by omega]; exact e.symm)
    · exact nL (j-1) (by omega) (by omega) (by omega) (by rw [show j-1-1 = j-4+2 by omega]; exact e.symm)
    · exact nL j (by omega) le_rfl (by omega) (by rw [show j-1 = j-4+3 by omega]; exact e.symm)
  have hn : k ≤ j + 3 := by
    by_contra hh
    rcases h.window4 (a j) (j+1) with e | e | e | e
    · exact nR (j+1) (by omega) (by omega) (by omega) e.symm
    · exact nR (j+2) (by omega) (by omega) (by omega) (by simpa [show j+1+1 = j+2 by ring] using e.symm)
    · exact nR (j+3) (by omega) (by omega) (by omega) (by simpa [show j+1+2 = j+3 by ring] using e.symm)
    · exact nR (j+4) (by omega) (by omega) (by omega) (by simpa [show j+1+3 = j+4 by ring] using e.symm)
  have hLF : ∀ l, i < l → l ≤ j → j - l ≤ 3 → ∀ ι, a ι = a j → (∀ d < j - l, a (ι+1+d) = a (l+d)) →
      a (ι + 1 + (j - l)) = a j → False := fun l h1 h2 h3 ι => X.leftForb hT h1 h2 h3
  have hRF : ∀ l, j < l → l ≤ k → l - j - 1 ≤ 3 → ∀ ι, a ι = a j →
      (∀ d < l - j - 1, a (ι+1+d) = a (j+1+d)) → a (ι + 1 + (l - j - 1)) = a j → False :=
    fun l h1 h2 h3 ι => X.rightForb hT h1 h2 h3
  have hCI := X.caseI hT
  rcases (show (j = i + 2 ∧ k = i + 5) ∨ (j = i + 3 ∧ k = i + 5) ∨ (j = i + 3 ∧ k = i + 6) by omega)
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- m = 1, n = 2
    have s0 := h.sq1 i; have s3 := h.sq1 (i+3); have s4 := h.sq1 (i+4)
    have n0 := nL (i+1) (by omega) (by omega) (by omega); have n1 := nL (i+2) (by omega) le_rfl (by omega)
    have n3 := nR (i+3) (by omega) (by omega) (by omega); have n4 := nR (i+4) (by omega) (by omega) (by omega)
    have n5 := nR (i+5) (by omega) le_rfl (by omega)
    simp only [Nat.add_sub_cancel, show i + 2 - 1 = i + 1 by omega, Nat.add_assoc, Nat.reduceAdd] at n0 n1 s3 s4
    rcases case12 S (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4)) (a (i+5)) s0 s3 s4 n0 n1 n3 n4 n5
      with ⟨e1, e2⟩ | ho | ho | ho
    · exact hCI (by omega) (by omega) (by simpa using e1) e2
    · obtain ⟨ι, h1, h2, h3⟩ := occ3 rfl (mo _ ho)
      exact hLF (i+1) (by omega) (by omega) (by omega) ι h1
        (fun d hd => by (obtain rfl : d = 0 := by omega); simpa using h2) (by simpa using h3)
    · obtain ⟨ι, h1, h2, h3⟩ := occ3 rfl (mo _ ho)
      exact hRF (i+4) (by omega) (by omega) (by omega) ι h1
        (fun d hd => by (obtain rfl : d = 0 := by omega); simpa using h2) (by simpa using h3)
    · obtain ⟨ι, h1, h2, h3, h4⟩ := occ4 rfl (mo _ ho)
      exact hRF (i+5) (by omega) (by omega) (by omega) ι h1
        (fun d hd => by
          rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
          · simpa using h2
          · simpa [Nat.add_assoc] using h3) (by simpa [Nat.add_assoc] using h4)
  · -- m = 2, n = 1
    have s0 := h.sq1 i; have s1 := h.sq1 (i+1); have s4 := h.sq1 (i+4)
    have n0 := nL (i+1) (by omega) (by omega) (by omega); have n1 := nL (i+2) (by omega) (by omega) (by omega)
    have n2 := nL (i+3) (by omega) le_rfl (by omega)
    have n4 := nR (i+4) (by omega) (by omega) (by omega); have n5 := nR (i+5) (by omega) le_rfl (by omega)
    simp only [Nat.add_sub_cancel, show i + 2 - 1 = i + 1 by omega, show i + 3 - 1 = i + 2 by omega,
      Nat.add_assoc, Nat.reduceAdd] at n0 n1 n2 s1 s4
    rcases case21 S (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4)) (a (i+5)) s0 s1 s4 n0 n1 n2 n4 n5
      with ⟨e1, e2⟩ | ho | ho | ho
    · exact hCI (by omega) (by omega) (by simpa using e1) e2
    · obtain ⟨ι, h1, h2, h3⟩ := occ3 rfl (mo _ ho)
      exact hLF (i+2) (by omega) (by omega) (by omega) ι h1
        (fun d hd => by (obtain rfl : d = 0 := by omega); simpa using h2) (by simpa using h3)
    · obtain ⟨ι, h1, h2, h3, h4⟩ := occ4 rfl (mo _ ho)
      exact hLF (i+1) (by omega) (by omega) (by omega) ι h1
        (fun d hd => by
          rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
          · simpa using h2
          · simpa [Nat.add_assoc] using h3) (by simpa [Nat.add_assoc] using h4)
    · obtain ⟨ι, h1, h2, h3⟩ := occ3 rfl (mo _ ho)
      exact hRF (i+5) (by omega) (by omega) (by omega) ι h1
        (fun d hd => by (obtain rfl : d = 0 := by omega); simpa using h2) (by simpa using h3)
  · -- m = 2, n = 2
    have s0 := h.sq1 i; have s1 := h.sq1 (i+1); have s4 := h.sq1 (i+4); have s5 := h.sq1 (i+5)
    have s6 := h.sq1 (i+6); have t4 := h.sq2 (i+4); have u0 := h.sq4 i
    have n0 := nL (i+1) (by omega) (by omega) (by omega); have n1 := nL (i+2) (by omega) (by omega) (by omega)
    have n2 := nL (i+3) (by omega) le_rfl (by omega)
    have n4 := nR (i+4) (by omega) (by omega) (by omega); have n5 := nR (i+5) (by omega) (by omega) (by omega)
    have n6 := nR (i+6) (by omega) le_rfl (by omega)
    simp only [Nat.add_sub_cancel, show i + 2 - 1 = i + 1 by omega, show i + 3 - 1 = i + 2 by omega,
      Nat.add_assoc, Nat.reduceAdd] at n0 n1 n2 s1 s4 s5 s6 t4 u0
    obtain ⟨e1, e2⟩ := case22 (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4)) (a (i+5)) (a (i+6))
      (a (i+7)) s0 s1 s4 s5 s6 t4 u0 n0 n1 n2 n4 n5 n6
    exact hCI (by omega) (by omega) (by simpa using e1) e2

end Ctx
end CU
