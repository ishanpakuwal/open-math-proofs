import Mathlib
import Dpt.Reduce
/-!
# Dudek–Pikhurko–Thomason, Conjecture 4.12

A. Dudek, O. Pikhurko, A. Thomason, *On minimum saturated matrices*, arXiv 0909.1970.

All matrices are 0-1 matrices with `n` rows. A simple matrix is a finite set of distinct columns
`Fin n → Bool`. `F = [T₃⁰, T₃², T₃³]` is the 3 × 5 matrix with columns 000, 110, 101, 011, 111.
`M` contains `F` if some 3 rows and 5 columns of `M` form `F` after permuting rows and columns.
`M` is `F`-saturated if it does not contain `F` but adding any column not in `M` creates a copy.
Conjecture 4.12: `sat(n, F) = 7` for every `n ≥ 8`.
-/
namespace Dpt

/-- the forbidden matrix `F = [T₃⁰, T₃², T₃³]`; its columns are 000, 110, 101, 011, 111 -/
def Fmat : Fin 3 → Fin 5 → Bool :=
  ![![false, true, true, false, true],
    ![false, true, false, true, true],
    ![false, false, true, true, true]]

/-- `M` contains `F`: an injective choice of 3 rows and 5 columns of `M` reproducing `F` -/
def Contains {n : ℕ} (M : Finset (Fin n → Bool)) : Prop :=
  ∃ (r : Fin 3 → Fin n) (c : Fin 5 → (Fin n → Bool)), Function.Injective r ∧ Function.Injective c ∧
    (∀ j, c j ∈ M) ∧ ∀ i j, c j (r i) = Fmat i j

/-- `M` (a set of distinct columns) is `F`-saturated -/
def Saturated {n : ℕ} (M : Finset (Fin n → Bool)) : Prop :=
  ¬ Contains M ∧ ∀ T : Fin n → Bool, T ∉ M → Contains (insert T M)

/-- the column patterns of `F` are exactly `allPP` -/
lemma Fcol_mem : ∀ j : Fin 5, (Fmat 0 j, Fmat 1 j, Fmat 2 j) ∈ allPP := by decide
lemma Fcol_surj : ∀ p ∈ allPP, ∃ j : Fin 5, (Fmat 0 j, Fmat 1 j, Fmat 2 j) = p := by decide
lemma Fcol_inj : ∀ j j' : Fin 5, (Fmat 0 j, Fmat 1 j, Fmat 2 j) = (Fmat 0 j', Fmat 1 j', Fmat 2 j') →
    j = j' := by decide

theorem contains_iff {n : ℕ} (M : Finset (Fin n → Bool)) :
    Contains M ↔ ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ∀ p ∈ allPP, ∃ S ∈ M, (S a, S b, S c) = p := by
  constructor
  · rintro ⟨r, c, hr, -, hcM, hrc⟩
    refine ⟨r 0, r 1, r 2, fun h => absurd (hr h) (by decide), fun h => absurd (hr h) (by decide),
      fun h => absurd (hr h) (by decide), fun p hp => ?_⟩
    obtain ⟨j, rfl⟩ := Fcol_surj p hp
    exact ⟨c j, hcM j, by rw [hrc 0 j, hrc 1 j, hrc 2 j]⟩
  · rintro ⟨a, b, c, hab, hbc, hac, h⟩
    choose S hSM hSp using h
    let col : Fin 5 → (Fin n → Bool) := fun j =>
      S (Fmat 0 j, Fmat 1 j, Fmat 2 j) (Fcol_mem j)
    have hcol : ∀ j, (col j a, col j b, col j c) = (Fmat 0 j, Fmat 1 j, Fmat 2 j) :=
      fun j => hSp _ (Fcol_mem j)
    refine ⟨![a, b, c], col, ?_, ?_, fun j => hSM _ _, ?_⟩
    · intro i i' h
      fin_cases i <;> fin_cases i' <;> simp at h ⊢
      all_goals first
        | exact hab h | exact hab h.symm | exact hbc h | exact hbc h.symm
        | exact hac h | exact hac h.symm
    · intro j j' h
      apply Fcol_inj
      rw [← hcol j, ← hcol j', h]
    · intro i j
      have := hcol j
      simp only [Prod.mk.injEq] at this
      fin_cases i
      · exact this.1
      · exact this.2.1
      · exact this.2.2

/-- for each missing pattern, the other four separate every position and every pair -/
lemma sep : ∀ p0 ∈ allPP.toFinset,
    (∃ p ∈ allPP.toFinset, p ≠ p0 ∧ p.1 = true) ∧ (∃ p ∈ allPP.toFinset, p ≠ p0 ∧ p.1 = false) ∧
    (∃ p ∈ allPP.toFinset, p ≠ p0 ∧ p.2.1 = true) ∧ (∃ p ∈ allPP.toFinset, p ≠ p0 ∧ p.2.1 = false) ∧
    (∃ p ∈ allPP.toFinset, p ≠ p0 ∧ p.2.2 = true) ∧ (∃ p ∈ allPP.toFinset, p ≠ p0 ∧ p.2.2 = false) ∧
    (∃ p ∈ allPP.toFinset, p ≠ p0 ∧ p.1 ≠ p.2.1) ∧ (∃ p ∈ allPP.toFinset, p ≠ p0 ∧ p.2.1 ≠ p.2.2) ∧
    (∃ p ∈ allPP.toFinset, p ≠ p0 ∧ p.1 ≠ p.2.2) := by decide

/-! ## Lower bound -/

section lower
variable {n : ℕ} (M : Finset (Fin n → Bool))

/-- the columns of `M`, numbered -/
noncomputable def colOf (j : Fin M.card) : Fin n → Bool := (M.equivFin.symm j : Fin n → Bool)

lemma colOf_mem (j : Fin M.card) : colOf M j ∈ M := (M.equivFin.symm j).2

lemma exists_colOf {S : Fin n → Bool} (hS : S ∈ M) : ∃ j, colOf M j = S :=
  ⟨M.equivFin ⟨S, hS⟩, by simp [colOf]⟩

/-- the code of row `i`: bit `j` is the entry in column `j` -/
noncomputable def rho (i : Fin n) : ℕ := encL (List.ofFn fun j : Fin M.card => colOf M j i)

lemma testBit_rho (i : Fin n) (j : Fin M.card) : (rho M i).testBit j = colOf M j i := by
  simp [rho, testBit_encL_ofFn]

def RowNC (i : Fin n) : Prop := ∃ S ∈ M, ∃ S' ∈ M, S i ≠ S' i

open Classical in
noncomputable def codeSet : Finset ℕ := (Finset.univ.filter (RowNC M)).image (rho M)

lemma pat_rho (a b c : Fin n) (j : Fin M.card) :
    pat (rho M a) (rho M b) (rho M c) j = (colOf M j a, colOf M j b, colOf M j c) := by
  simp [pat, testBit_rho]

/-- a triple of rows carrying all patterns but `p0` from columns of `M` gives distinct
non-constant codes -/
lemma triple_codes {a b c : Fin n} {p0 : Pat} (hp0 : p0 ∈ allPP)
    (h : ∀ p ∈ allPP, p ≠ p0 → ∃ S ∈ M, (S a, S b, S c) = p) :
    RowNC M a ∧ RowNC M b ∧ RowNC M c ∧ rho M a ≠ rho M b ∧ rho M b ≠ rho M c ∧
      rho M a ≠ rho M c := by
  obtain ⟨⟨q1, hq1, n1, e1⟩, ⟨q2, hq2, n2, e2⟩, ⟨q3, hq3, n3, e3⟩, ⟨q4, hq4, n4, e4⟩,
    ⟨q5, hq5, n5, e5⟩, ⟨q6, hq6, n6, e6⟩, ⟨q7, hq7, n7, e7⟩, ⟨q8, hq8, n8, e8⟩,
    ⟨q9, hq9, n9, e9⟩⟩ := sep p0 (List.mem_toFinset.mpr hp0)
  simp only [List.mem_toFinset] at hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9
  obtain ⟨S1, hS1, f1⟩ := h q1 hq1 n1
  obtain ⟨S2, hS2, f2⟩ := h q2 hq2 n2
  obtain ⟨S3, hS3, f3⟩ := h q3 hq3 n3
  obtain ⟨S4, hS4, f4⟩ := h q4 hq4 n4
  obtain ⟨S5, hS5, f5⟩ := h q5 hq5 n5
  obtain ⟨S6, hS6, f6⟩ := h q6 hq6 n6
  obtain ⟨S7, hS7, f7⟩ := h q7 hq7 n7
  obtain ⟨S8, hS8, f8⟩ := h q8 hq8 n8
  obtain ⟨S9, hS9, f9⟩ := h q9 hq9 n9
  subst f1 f2 f3 f4 f5 f6 f7 f8 f9
  have eqcol : ∀ x y : Fin n, rho M x = rho M y → ∀ S ∈ M, S x = S y := by
    intro x y hxy S hS
    obtain ⟨j, rfl⟩ := exists_colOf M hS
    rw [← testBit_rho, ← testBit_rho, hxy]
  refine ⟨⟨S1, hS1, S2, hS2, ?_⟩, ⟨S3, hS3, S4, hS4, ?_⟩, ⟨S5, hS5, S6, hS6, ?_⟩, ?_, ?_, ?_⟩
  · simp only at e1 e2; rw [e1, e2]; simp
  · simp only at e3 e4; rw [e3, e4]; simp
  · simp only at e5 e6; rw [e5, e6]; simp
  · intro hab; exact e7 (eqcol a b hab S7 hS7)
  · intro hbc; exact e8 (eqcol b c hbc S8 hS8)
  · intro hac; exact e9 (eqcol a c hac S9 hS9)

lemma mem_codeSet {i : Fin n} (hi : RowNC M i) : rho M i ∈ codeSet M := by
  classical
  simp only [codeSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨i, hi, rfl⟩

lemma codeSet_cases {x : ℕ} (hx : x ∈ codeSet M) : ∃ i, RowNC M i ∧ rho M i = x := by
  classical
  simpa [codeSet] using hx

variable {M}

theorem ffree_codeSet (hM : ¬ Contains M) : Ffree M.card (codeSet M) := by
  intro a' ha' b' hb' c' hc' h1 h2 h3
  obtain ⟨a, -, rfl⟩ := codeSet_cases M ha'
  obtain ⟨b, -, rfl⟩ := codeSet_cases M hb'
  obtain ⟨c, -, rfl⟩ := codeSet_cases M hc'
  by_contra hall
  push_neg at hall
  apply hM
  rw [contains_iff]
  refine ⟨a, b, c, fun h => h1 (h ▸ rfl), fun h => h2 (h ▸ rfl), fun h => h3 (h ▸ rfl),
    fun p hp => ?_⟩
  obtain ⟨j, hj, hpj⟩ := hall p hp
  refine ⟨colOf M ⟨j, hj⟩, colOf_mem M _, ?_⟩
  rw [← hpj, pat_rho M a b c ⟨j, hj⟩]

/-- every test column on codes is a column or creates `F` -/
theorem good_codeSet (hsat : Saturated M) (T' : ℕ → Bool) : Good M.card (codeSet M) T' := by
  classical
  let T : Fin n → Bool := fun i => if RowNC M i then T' (rho M i) else (rho M i).testBit 0
  have hTnc : ∀ i, RowNC M i → T i = T' (rho M i) := fun i hi => by simp [T, hi]
  have hTc : ∀ i, ¬ RowNC M i → ∀ S ∈ M, S i = T i := by
    intro i hi S hS
    obtain ⟨j, rfl⟩ := exists_colOf M hS
    have h0 : 0 < M.card := lt_of_le_of_lt (Nat.zero_le _) j.2
    have := testBit_rho M i ⟨0, h0⟩
    simp only [T, hi, if_false]
    rw [this]
    by_contra hne
    exact hi ⟨colOf M j, colOf_mem M j, colOf M ⟨0, h0⟩, colOf_mem M _, hne⟩
  by_cases hTM : T ∈ M
  · left
    obtain ⟨k, hk⟩ := exists_colOf M hTM
    refine ⟨k, k.2, fun w hw => ?_⟩
    obtain ⟨i, hi, rfl⟩ := codeSet_cases M hw
    rw [← hTnc i hi, testBit_rho, hk]
  · right
    obtain ⟨a, b, c, hab, hbc, hac, h⟩ := (contains_iff _).mp (hsat.2 T hTM)
    -- every row of the copy is non-constant
    have hnc : ∀ x : Fin n, (∃ S ∈ insert T M, S x = true) → (∃ S ∈ insert T M, S x = false) →
        RowNC M x := by
      intro x ⟨S, hS, hSx⟩ ⟨S', hS', hS'x⟩
      by_contra hx
      have key : ∀ S ∈ insert T M, S x = T x := by
        intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS
        · rfl
        · exact hTc x hx S hS
      rw [key S hS] at hSx; rw [key S' hS'] at hS'x
      rw [hSx] at hS'x; exact absurd hS'x (by simp)
    have pick : ∀ p ∈ allPP, ∃ S ∈ insert T M, (S a, S b, S c) = p := h
    obtain ⟨St, hSt, et⟩ := pick (true, true, true) (by decide)
    obtain ⟨Sf, hSf, ef⟩ := pick (false, false, false) (by decide)
    simp only [Prod.mk.injEq] at et ef
    have ra := hnc a ⟨St, hSt, et.1⟩ ⟨Sf, hSf, ef.1⟩
    have rb := hnc b ⟨St, hSt, et.2.1⟩ ⟨Sf, hSf, ef.2.1⟩
    have rc := hnc c ⟨St, hSt, et.2.2⟩ ⟨Sf, hSf, ef.2.2⟩
    have eqcol : ∀ x y : Fin n, RowNC M x → RowNC M y → rho M x = rho M y →
        ∀ S ∈ insert T M, S x = S y := by
      intro x y hx hy hxy S hS
      rcases Finset.mem_insert.mp hS with rfl | hS
      · rw [hTnc x hx, hTnc y hy, hxy]
      · obtain ⟨j, rfl⟩ := exists_colOf M hS
        rw [← testBit_rho, ← testBit_rho, hxy]
    obtain ⟨S1, hS1, e1⟩ := pick (true, false, true) (by decide)
    obtain ⟨S2, hS2, e2⟩ := pick (true, true, false) (by decide)
    simp only [Prod.mk.injEq] at e1 e2
    refine ⟨rho M a, mem_codeSet M ra, rho M b, mem_codeSet M rb, rho M c, mem_codeSet M rc,
      ?_, ?_, ?_, fun p hp => ?_⟩
    · intro hh; have := eqcol a b ra rb hh S1 hS1; rw [e1.1, e1.2.1] at this; exact absurd this (by simp)
    · intro hh; have := eqcol b c rb rc hh S2 hS2; rw [e2.2.1, e2.2.2] at this; exact absurd this (by simp)
    · intro hh; have := eqcol a c ra rc hh S2 hS2; rw [e2.1, e2.2.2] at this; exact absurd this (by simp)
    obtain ⟨S, hS, hSp⟩ := pick p hp
    rcases Finset.mem_insert.mp hS with rfl | hS
    · right; rw [← hTnc a ra, ← hTnc b rb, ← hTnc c rc]; exact hSp
    · left
      obtain ⟨j, rfl⟩ := exists_colOf M hS
      exact ⟨j, j.2, by rw [pat_rho M a b c j]; exact hSp⟩

theorem valid_codeSet (hsat : Saturated M) : Valid M.card (codeSet M) := by
  refine ⟨?_, ?_, ffree_codeSet hsat.1, fun v _ j _ => good_codeSet hsat _⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := codeSet_cases M hx
    exact encL_ofFn_lt _
  · intro x hx
    obtain ⟨i, ⟨S, hS, S', hS', hne⟩, rfl⟩ := codeSet_cases M hx
    obtain ⟨j, rfl⟩ := exists_colOf M hS
    obtain ⟨j', rfl⟩ := exists_colOf M hS'
    exact ⟨j, j.2, j', j'.2, by rw [testBit_rho, testBit_rho]; exact hne⟩

theorem lower_bound (hn : 3 ≤ n) (hsat : Saturated M) : 7 ≤ M.card := by
  classical
  by_contra hlt
  push_neg at hlt
  -- a column not in `M`
  obtain ⟨T, -, hT⟩ : ∃ T ∈ (Finset.univ : Finset (Fin n → Bool)), T ∉ M := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc M.card < 7 := hlt
      _ < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨a, b, c, hab, hbc, hac, h⟩ := (contains_iff _).mp (hsat.2 T hT)
  -- some pattern is not supplied by `M`
  obtain ⟨p0, hp0, hno⟩ : ∃ p0 ∈ allPP, ¬ ∃ S ∈ M, (S a, S b, S c) = p0 := by
    by_contra hall
    push_neg at hall
    exact hsat.1 ((contains_iff M).mpr ⟨a, b, c, hab, hbc, hac, hall⟩)
  have hrest : ∀ p ∈ allPP, p ≠ p0 → ∃ S ∈ M, (S a, S b, S c) = p := by
    intro p hp hne
    obtain ⟨S, hS, hSp⟩ := h p hp
    rcases Finset.mem_insert.mp hS with rfl | hS
    · obtain ⟨S', hS', hS'p⟩ := h p0 hp0
      rcases Finset.mem_insert.mp hS' with rfl | hS'
      · exact absurd (hSp.symm.trans hS'p) hne
      · exact absurd ⟨S', hS', hS'p⟩ hno
    · exact ⟨S, hS, hSp⟩
  obtain ⟨ra, rb, rc, d1, d2, d3⟩ := triple_codes M hp0 hrest
  refine codes_contra (by omega) (valid_codeSet hsat) (good_codeSet hsat _)
    ⟨rho M a, mem_codeSet M ra, rho M b, mem_codeSet M rb, rho M c, mem_codeSet M rc, d1, d2, d3,
      p0, hp0, fun p hp hne => ?_⟩
  obtain ⟨S, hS, hSp⟩ := hrest p hp hne
  obtain ⟨j, rfl⟩ := exists_colOf M hS
  exact ⟨j, j.2, by rw [pat_rho M a b c j]; exact hSp⟩

end lower

end Dpt
