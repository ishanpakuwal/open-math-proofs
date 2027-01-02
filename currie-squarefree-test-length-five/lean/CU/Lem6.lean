import CU.Lem5b

namespace CU
variable {α : Type*}
variable {a : ℕ → Fin 3} {len : Fin 3 → ℕ} {cont : Fin 3 → ℕ → α} {c : ℕ → ℕ} {g : ℕ → α}

namespace H
variable (h : H a len cont c g)
include h

/-- The last occurrence of `t` at or before `j - 1` (when there is one at `n ≥ i`) is at most
three letters before `j`. -/
theorem lastOcc {t : Fin 3} {n j : ℕ} (hn : n < j) (hnt : a n = t) :
    ∃ q, n ≤ q ∧ q < j ∧ a q = t ∧ j - q ≤ 4 := by
  classical
  have h1 : n ≤ Nat.findGreatest (fun q => a q = t) (j-1) := Nat.le_findGreatest (by omega) hnt
  have h2 : Nat.findGreatest (fun q => a q = t) (j-1) ≤ j - 1 := Nat.findGreatest_le (j-1)
  have h3 : a (Nat.findGreatest (fun q => a q = t) (j-1)) = t :=
    Nat.findGreatest_spec (P := fun q => a q = t) (by omega : n ≤ j-1) hnt
  have h4 : ∀ s, Nat.findGreatest (fun q => a q = t) (j-1) < s → s ≤ j - 1 → a s ≠ t :=
    fun s hs1 hs2 => Nat.findGreatest_is_greatest hs1 hs2
  refine ⟨_, h1, by omega, h3, ?_⟩
  by_contra hh
  rcases h.window4 t (Nat.findGreatest (fun q => a q = t) (j-1) + 1) with e | e | e | e
  · exact h4 _ (by omega) (by omega) e.symm
  · exact h4 _ (by omega) (by omega) e.symm
  · exact h4 _ (by omega) (by omega) e.symm
  · exact h4 _ (by omega) (by omega) e.symm

end H

namespace Ctx
variable {h : H a len cont c g} {P L i j k : ℕ} (X : Ctx h P L i j k)
include X

theorem six_a (S : Bool) (mo : ∀ wd, MustOcc S wd = true → Occ a wd) : ¬ c j + L < c k := by
  intro hlt
  have h5 := X.lem5a S mo; have hij := X.ij; have hjk := X.jk
  have cj := h.cs j; have ck := h.cs k
  have := X.hi1; have := X.hi2; have := X.hj1; have := X.hj2; have := X.hk1; have := X.hk2
  have m0 := h.c_succ_le hij
  obtain ⟨m, hm1, hm2⟩ := h.block (c j + L)
  have hjm : j + 1 ≤ m := h.le_of_c_lt_succ (by omega)
  have hmk : m < k := h.lt_of_c_lt (by omega)
  have cm := h.cs m
  have mk := h.c_succ_le hmk
  have mj := h.c_mono hjm
  rcases Nat.eq_or_lt_of_le hm1 with heq | hlt'
  · have hle : len (a m) < len (a j) := by omega
    have := h.pref_eq hle.le (fun r hr => by
      rw [← h.gc m r hr, ← h.gc j r (by omega), heq,
        show c j + L + r = c j + r + L by ring, ← X.period (by omega) (by omega)])
    rw [this] at hle; omega
  · have hmj : a m = a j := by
      by_contra hne
      refine h.noBorder hne (n := c (m+1) - (c j + L)) (by omega) (by omega) (by omega) ?_
      intro r hr
      rw [← h.gc m _ (by omega), ← h.gc j r (by omega),
        show c m + (len (a m) - (c (m+1) - (c j + L)) + r) = c j + r + L by omega,
        ← X.period (by omega) (by omega)]
    rw [hmj] at cm
    obtain ⟨n, hn1, hn2⟩ := h.block (c m - L)
    have hnj : n < j := h.lt_of_c_lt (by omega)
    have hin : i ≤ n := h.le_of_c_lt_succ (by omega)
    have cn := h.cs n
    have nj := h.c_succ_le hnj
    have hnt : a n = a j := by
      by_contra hne
      refine h.noBorder hne (n := c (n+1) - (c m - L)) (by omega) (by omega) (by omega) ?_
      intro r hr
      have g1 := h.gc n (len (a n) - (c (n+1) - (c m - L)) + r) (by omega)
      have g2 := h.gc m r (by rw [hmj]; omega)
      rw [hmj] at g2
      rw [← g1, ← g2, show c n + (len (a n) - (c (n+1) - (c m - L)) + r) = c m - L + r by omega,
        X.period (by omega) (by omega)]
      congr 1; omega
    obtain ⟨q, hq1, hq2, hq3, hq4⟩ := h.lastOcc hnj hnt
    have cq := h.cs q
    have qj := h.c_succ_le hq2
    rw [hq3] at cq
    refine h.noSq (i := q) (n := j - q + 1) (P := c m - L) (L := c j + L - c m) (by omega) (by omega)
      (by omega) (by rw [show q + (j - q + 1) = j + 1 by omega]; omega) ?_
    intro r hr
    have g1 := h.gc j r (by omega)
    have g2 := h.gc m r (by rw [hmj]; omega)
    rw [hmj] at g2
    rw [show c m - L + (c j + L - c m) + r = c j + r by omega, g1, ← g2,
      X.period (by omega) (by omega)]
    congr 1; omega

theorem six_b : ¬ c k < c j + L := by
  intro hlt
  have h5 := X.lem5b; have hij := X.ij; have hjk := X.jk
  have ci := h.cs i; have ck := h.cs k
  have := X.hi1; have := X.hi2; have := X.hj1; have := X.hj2; have := X.hk1; have := X.hk2
  have m0 := h.c_succ_le hjk
  obtain ⟨m, hm1, hm2⟩ := h.block (c k - L)
  have him : i + 1 ≤ m := h.le_of_c_lt_succ (by omega)
  have hmj : m < j := h.lt_of_c_lt (by omega)
  have cm := h.cs m
  have mj := h.c_succ_le hmj
  have mi := h.c_mono him
  rcases Nat.eq_or_lt_of_le hm1 with heq | hlt'
  · have hle : len (a m) < len (a k) := by omega
    have := h.pref_eq hle.le (fun r hr => by
      rw [← h.gc m r hr, ← h.gc k r (by omega), X.period (by omega) (by omega)]
      congr 1; omega)
    rw [this] at hle; omega
  · have hmk : a m = a k := by
      by_contra hne
      refine h.noBorder hne (n := c (m+1) - (c k - L)) (by omega) (by omega) (by omega) ?_
      intro r hr
      have g1 := h.gc m (len (a m) - (c (m+1) - (c k - L)) + r) (by omega)
      have g2 := h.gc k r (by omega)
      rw [← g1, ← g2, show c m + (len (a m) - (c (m+1) - (c k - L)) + r) = c k - L + r by omega,
        X.period (by omega) (by omega)]
      congr 1; omega
    rw [hmk] at cm
    obtain ⟨n, hn1, hn2⟩ := h.block (c m + L)
    have hnk : n < k := h.lt_of_c_lt (by omega)
    have hjn : j ≤ n := h.le_of_c_lt_succ (by have := h.c_succ_le (show i < m by omega); omega)
    have cn := h.cs n
    have nk := h.c_succ_le hnk
    have hnt : a n = a k := by
      by_contra hne
      refine h.noBorder hne (n := c (n+1) - (c m + L)) (by omega) (by omega) (by omega) ?_
      intro r hr
      have g1 := h.gc n (len (a n) - (c (n+1) - (c m + L)) + r) (by omega)
      have g2 := h.gc m r (by rw [hmk]; omega)
      rw [hmk] at g2
      rw [← g1, ← g2, show c n + (len (a n) - (c (n+1) - (c m + L)) + r) = c m + r + L by omega,
        ← X.period (by omega) (by omega)]
    obtain ⟨q, hq1, hq2, hq3, hq4⟩ := h.lastOcc hnk hnt
    have cq := h.cs q
    have qk := h.c_succ_le hq2
    rw [hq3] at cq
    refine h.noSq (i := q) (n := k - q + 1) (P := c m + L) (L := c k - L - c m) (by omega) (by omega)
      (by omega) (by rw [show q + (k - q + 1) = k + 1 by omega]; omega) ?_
    intro r hr
    have g1 := h.gc k r (by omega)
    have g2 := h.gc m r (by rw [hmk]; omega)
    rw [hmk] at g2
    rw [show c m + L + (c k - L - c m) + r = c k + r by omega, g1, ← g2,
      show c m + L + r = c m + r + L by ring, ← X.period (by omega) (by omega)]

theorem six (S : Bool) (mo : ∀ wd, MustOcc S wd = true → Occ a wd) : c k = c j + L := by
  have := X.six_a S mo; have := X.six_b; omega

end Ctx
end CU
