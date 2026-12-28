import D416.Count
/-!
# Dudek–Pikhurko–Thomason, Conjecture 4.16

A. Dudek, O. Pikhurko, A. Thomason, *On minimum saturated matrices*, arXiv 0909.1970
(Graphs and Combinatorics 29 (2013)).

All matrices are 0-1 matrices with `n` rows. A simple matrix is a finite set of distinct
columns `Fin n → Bool`. `M` contains a `3 × k` matrix `F` if some 3 distinct rows and `k`
distinct columns of `M` form `F` (rows and columns in any order). `M` is `F`-saturated if it does
not contain `F` but adding any column not in `M` creates a copy. `sat(n, F)` is the least number
of columns of an `F`-saturated matrix with `n` rows.

`T₃²` has columns 110, 101, 011; `[T₃², T₃³]` has columns 110, 101, 011, 111.

Conjecture 4.16: `sat(n, T₃²) = sat(n, [T₃², T₃³]) = 3n - 2`. Proved below for every `n ≥ 2`.
-/
namespace D416
open Module Submodule

variable {n : ℕ}

/-- `T₃²`: columns 110, 101, 011 -/
def T32 : Fin 3 → Fin 3 → Bool :=
  ![![true, true, false],
    ![true, false, true],
    ![false, true, true]]

/-- `[T₃², T₃³]`: columns 110, 101, 011, 111 -/
def T32T33 : Fin 3 → Fin 4 → Bool :=
  ![![true, true, false, true],
    ![true, false, true, true],
    ![false, true, true, true]]

/-- `M` contains `F`: an injective choice of 3 rows and `k` columns of `M` reproducing `F` -/
def Contains {k : ℕ} (F : Fin 3 → Fin k → Bool) (M : Finset (Fin n → Bool)) : Prop :=
  ∃ (r : Fin 3 → Fin n) (c : Fin k → (Fin n → Bool)), Function.Injective r ∧
    Function.Injective c ∧ (∀ j, c j ∈ M) ∧ ∀ i j, c j (r i) = F i j

/-- `M` (a set of distinct columns) is `F`-saturated -/
def Saturated {k : ℕ} (F : Fin 3 → Fin k → Bool) (M : Finset (Fin n → Bool)) : Prop :=
  ¬ Contains F M ∧ ∀ T : Fin n → Bool, T ∉ M → Contains F (insert T M)

/-! ## Contains, in terms of patterns on a triple of rows -/

def pat {k : ℕ} (F : Fin 3 → Fin k → Bool) (j : Fin k) : Bool × Bool × Bool := (F 0 j, F 1 j, F 2 j)

theorem contains_iff {k : ℕ} (F : Fin 3 → Fin k → Bool)
    (hF : ∀ j j', pat F j = pat F j' → j = j') (M : Finset (Fin n → Bool)) :
    Contains F M ↔ ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ∀ j, ∃ S ∈ M, (S a, S b, S c) = pat F j := by
  constructor
  · rintro ⟨r, c, hr, -, hcM, hrc⟩
    refine ⟨r 0, r 1, r 2, fun h => absurd (hr h) (by decide), fun h => absurd (hr h) (by decide),
      fun h => absurd (hr h) (by decide), fun j => ⟨c j, hcM j, ?_⟩⟩
    simp [pat, hrc]
  · rintro ⟨a, b, c, hab, hbc, hac, h⟩
    choose S hSM hSp using h
    refine ⟨![a, b, c], S, ?_, ?_, hSM, ?_⟩
    · intro i i' h
      fin_cases i <;> fin_cases i' <;> simp at h ⊢
      all_goals first
        | exact hab h | exact hab h.symm | exact hbc h | exact hbc h.symm
        | exact hac h | exact hac h.symm
    · intro j j' h
      apply hF
      rw [← hSp j, ← hSp j', h]
    · intro i j
      have := hSp j
      simp only [pat, Prod.mk.injEq] at this
      fin_cases i
      · exact this.1
      · exact this.2.1
      · exact this.2.2

lemma T32_inj : ∀ j j', pat T32 j = pat T32 j' → j = j' := by decide
lemma T32T33_inj : ∀ j j', pat T32T33 j = pat T32T33 j' → j = j' := by decide

/-- what adding a column to a saturated matrix gives -/
theorem core {k : ℕ} (F : Fin 3 → Fin k → Bool) (hF : ∀ j j', pat F j = pat F j' → j = j')
    {M : Finset (Fin n → Bool)} (hM : Saturated F M) {Y : Fin n → Bool} (hY : Y ∉ M) :
    ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ∃ j0, (Y a, Y b, Y c) = pat F j0 ∧
      (∀ S ∈ M, (S a, S b, S c) ≠ pat F j0) ∧ ∀ j, j ≠ j0 → ∃ S ∈ M, (S a, S b, S c) = pat F j := by
  obtain ⟨a, b, c, hab, hbc, hac, h⟩ := (contains_iff F hF _).mp (hM.2 Y hY)
  have hnot : ∃ j0, ∀ S ∈ M, (S a, S b, S c) ≠ pat F j0 := by
    by_contra hh
    push_neg at hh
    exact hM.1 ((contains_iff F hF M).mpr ⟨a, b, c, hab, hbc, hac, hh⟩)
  obtain ⟨j0, hj0⟩ := hnot
  obtain ⟨S0, hS0, hS0p⟩ := h j0
  have hYp : (Y a, Y b, Y c) = pat F j0 := by
    rcases Finset.mem_insert.mp hS0 with rfl | hS0
    · exact hS0p
    · exact absurd hS0p (hj0 _ hS0)
  refine ⟨a, b, c, hab, hbc, hac, j0, hYp, hj0, fun j hj => ?_⟩
  obtain ⟨S, hS, hSp⟩ := h j
  rcases Finset.mem_insert.mp hS with rfl | hS
  · exact absurd (hF _ _ (hSp.symm.trans hYp)) hj
  · exact ⟨S, hS, hSp⟩

/-! ## From columns to sets -/

def toFS (S : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun i => S i = true
def toCol (T : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ T)

@[simp] lemma mem_toFS {S : Fin n → Bool} {i : Fin n} : i ∈ toFS S ↔ S i = true := by simp [toFS]
@[simp] lemma toCol_apply {T : Finset (Fin n)} {i : Fin n} : toCol T i = decide (i ∈ T) := rfl
lemma toFS_toCol (T : Finset (Fin n)) : toFS (toCol T) = T := by ext; simp
lemma toCol_toFS (S : Fin n → Bool) : toCol (toFS S) = S := by funext i; simp
lemma toFS_inj : Function.Injective (toFS (n := n)) := fun S S' h => by
  rw [← toCol_toFS S, ← toCol_toFS S', h]
lemma toCol_inj : Function.Injective (toCol (n := n)) := fun T T' h => by
  rw [← toFS_toCol T, ← toFS_toCol T', h]

lemma mem_img {M : Finset (Fin n → Bool)} {Y : Finset (Fin n)} :
    Y ∈ M.image toFS ↔ toCol Y ∈ M := by
  constructor
  · rintro h
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h
    rwa [toCol_toFS]
  · intro h; exact Finset.mem_image.mpr ⟨_, h, toFS_toCol Y⟩

lemma two_le_card {Y : Fin n → Bool} {x y : Fin n} (hx : Y x = true) (hy : Y y = true)
    (hxy : x ≠ y) : 2 ≤ (toFS Y).card := by
  rw [← Finset.card_pair hxy]
  exact Finset.card_le_card (Finset.insert_subset (by simpa using hx) (by simpa using hy))

/-- the facts of Step 1, for columns -/
structure BHyp (M : Finset (Fin n → Bool)) : Prop where
  small : ∀ Y, (toFS Y).card ≤ 1 → Y ∈ M
  sat : ∀ Y, Y ∉ M → ∀ S ∈ M, (∀ i, Y i = true → S i = true) → ∃ a b c : Fin n,
    Y a = true ∧ Y b = true ∧ Y c = false ∧ a ≠ b ∧
    (∀ T ∈ M, T a = true → T b = true → T c = true) ∧
    (∃ P ∈ M, P a = true ∧ P c = true ∧ P b = false) ∧
    (∃ Q ∈ M, Q b = true ∧ Q c = true ∧ Q a = false)
  pair : ∀ a b : Fin n, ∃ S ∈ M, S a = true ∧ S b = true

theorem BHyp.hyp {M : Finset (Fin n → Bool)} (h : BHyp M) : Hyp (M.image toFS) where
  small Y hY := mem_img.mpr (h.small _ (by rwa [toFS_toCol]))
  sat Y hY S hS hYS := by
    rw [mem_img] at hY hS
    obtain ⟨a, b, c, ha, hb, hc, hab, hcl, ⟨P, hP, hPa, hPc, hPb⟩, ⟨Q, hQ, hQb, hQc, hQa⟩⟩ :=
      h.sat _ hY _ hS (fun i hi => by simpa using hYS (by simpa using hi))
    refine ⟨a, by simpa using ha, b, by simpa using hb, c, by simpa using hc, hab, ?_,
      ⟨toFS P, Finset.mem_image_of_mem _ hP, by simpa using hPa, by simpa using hPc,
        by simpa using hPb⟩,
      ⟨toFS Q, Finset.mem_image_of_mem _ hQ, by simpa using hQb, by simpa using hQc,
        by simpa using hQa⟩⟩
    intro T hT haT hbT
    rw [mem_img] at hT
    simpa using hcl _ hT (by simpa using haT) (by simpa using hbT)
  pair a b := by
    obtain ⟨S, hS, ha, hb⟩ := h.pair a b
    exact ⟨toFS S, Finset.mem_image_of_mem _ hS, by simpa using ha, by simpa using hb⟩

theorem BHyp.lower {M : Finset (Fin n → Bool)} (h : BHyp M) (hn : 2 ≤ n) : 3 * n - 2 ≤ M.card := by
  have := D416.lower h.hyp hn
  rwa [Finset.card_image_of_injective _ toFS_inj] at this

/-- the case where the new column shows `110` on `(a, b, c)` -/
lemma two_case {M : Finset (Fin n → Bool)} {Y : Fin n → Bool} {a b c : Fin n} (hab : a ≠ b)
    (hY : Y a = true ∧ Y b = true ∧ Y c = false)
    (hno : ∀ S ∈ M, ¬ (S a = true ∧ S b = true ∧ S c = false))
    (hP : ∃ P ∈ M, P a = true ∧ P b = false ∧ P c = true)
    (hQ : ∃ Q ∈ M, Q a = false ∧ Q b = true ∧ Q c = true) :
    ∃ a b c : Fin n,
    Y a = true ∧ Y b = true ∧ Y c = false ∧ a ≠ b ∧
    (∀ T ∈ M, T a = true → T b = true → T c = true) ∧
    (∃ P ∈ M, P a = true ∧ P c = true ∧ P b = false) ∧
    (∃ Q ∈ M, Q b = true ∧ Q c = true ∧ Q a = false) := by
  obtain ⟨P, hPM, h1, h2, h3⟩ := hP
  obtain ⟨Q, hQM, h4, h5, h6⟩ := hQ
  refine ⟨a, b, c, hY.1, hY.2.1, hY.2.2, hab, fun T hT ha hb => ?_, ⟨P, hPM, h1, h3, h2⟩,
    ⟨Q, hQM, h5, h6, h4⟩⟩
  by_contra hc
  exact hno T hT ⟨ha, hb, by simpa using hc⟩

/-! ## Step 1 for `T₃²` -/

theorem bhyp_T32 {M : Finset (Fin n → Bool)} (hM : Saturated T32 M) : BHyp M where
  small Y hY := by
    by_contra hYM
    obtain ⟨a, b, c, hab, hbc, hac, j0, hp, -, -⟩ := core T32 T32_inj hM hYM
    fin_cases j0 <;> simp [pat, T32] at hp
    · have := two_le_card hp.1 hp.2.1 hab; omega
    · have := two_le_card hp.1 hp.2.2 hac; omega
    · have := two_le_card hp.2.1 hp.2.2 hbc; omega
  sat Y hYM S hS hYS := by
    obtain ⟨a, b, c, hab, hbc, hac, j0, hp, hno, hoth⟩ := core T32 T32_inj hM hYM
    fin_cases j0
    · obtain ⟨S1, h1, e1⟩ := hoth 1 (by decide)
      obtain ⟨S2, h2, e2⟩ := hoth 2 (by decide)
      simp [pat, T32] at hp hno e1 e2
      exact two_case hab hp (fun S hS h => by have := hno S hS; obtain ⟨q1, q2, q3⟩ := h; simp [q1, q2, q3] at this) ⟨S1, h1, e1⟩ ⟨S2, h2, e2⟩
    · obtain ⟨S0, h0, e0⟩ := hoth 0 (by decide)
      obtain ⟨S2, h2, e2⟩ := hoth 2 (by decide)
      simp [pat, T32] at hp hno e0 e2
      exact two_case hac ⟨hp.1, hp.2.2, hp.2.1⟩ (fun S hS h => by have := hno S hS; obtain ⟨q1, q2, q3⟩ := h; simp [q1, q2, q3] at this)
        ⟨S0, h0, e0.1, e0.2.2, e0.2.1⟩ ⟨S2, h2, e2.1, e2.2.2, e2.2.1⟩
    · obtain ⟨S0, h0, e0⟩ := hoth 0 (by decide)
      obtain ⟨S1, h1, e1⟩ := hoth 1 (by decide)
      simp [pat, T32] at hp hno e0 e1
      exact two_case hbc ⟨hp.2.1, hp.2.2, hp.1⟩ (fun S hS h => by have := hno S hS; obtain ⟨q1, q2, q3⟩ := h; simp [q1, q2, q3] at this)
        ⟨S0, h0, e0.2.1, e0.2.2, e0.1⟩ ⟨S1, h1, e1.2.1, e1.2.2, e1.1⟩
  pair a b := by
    have htop : (fun _ => true : Fin n → Bool) ∈ M := by
      by_contra hY
      obtain ⟨a, b, c, -, -, -, j0, hp, -, -⟩ := core T32 T32_inj hM hY
      fin_cases j0 <;> simp [pat, T32] at hp
    exact ⟨_, htop, rfl, rfl⟩

/-! ## Step 1 for `[T₃², T₃³]` -/

lemma pair_helper {S : Fin n → Bool} {a b x y : Fin n} (hxy : x ≠ y) (hx : x = a ∨ x = b)
    (hy : y = a ∨ y = b) (hSx : S x = true) (hSy : S y = true) : S a = true ∧ S b = true := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨hSx, hSy⟩
  · exact ⟨hSy, hSx⟩
  · exact absurd rfl hxy

theorem bhyp_T32T33 {M : Finset (Fin n → Bool)} (hM : Saturated T32T33 M) : BHyp M where
  small Y hY := by
    by_contra hYM
    obtain ⟨a, b, c, hab, hbc, hac, j0, hp, -, -⟩ := core T32T33 T32T33_inj hM hYM
    fin_cases j0 <;> simp [pat, T32T33] at hp
    · have := two_le_card hp.1 hp.2.1 hab; omega
    · have := two_le_card hp.1 hp.2.2 hac; omega
    · have := two_le_card hp.2.1 hp.2.2 hbc; omega
    · have := two_le_card hp.1 hp.2.1 hab; omega
  sat Y hYM S hS hYS := by
    obtain ⟨a, b, c, hab, hbc, hac, j0, hp, hno, hoth⟩ := core T32T33 T32T33_inj hM hYM
    fin_cases j0
    · obtain ⟨S1, h1, e1⟩ := hoth 1 (by decide)
      obtain ⟨S2, h2, e2⟩ := hoth 2 (by decide)
      simp [pat, T32T33] at hp hno e1 e2
      exact two_case hab hp (fun S hS h => by have := hno S hS; obtain ⟨q1, q2, q3⟩ := h; simp [q1, q2, q3] at this) ⟨S1, h1, e1⟩ ⟨S2, h2, e2⟩
    · obtain ⟨S0, h0, e0⟩ := hoth 0 (by decide)
      obtain ⟨S2, h2, e2⟩ := hoth 2 (by decide)
      simp [pat, T32T33] at hp hno e0 e2
      exact two_case hac ⟨hp.1, hp.2.2, hp.2.1⟩ (fun S hS h => by have := hno S hS; obtain ⟨q1, q2, q3⟩ := h; simp [q1, q2, q3] at this)
        ⟨S0, h0, e0.1, e0.2.2, e0.2.1⟩ ⟨S2, h2, e2.1, e2.2.2, e2.2.1⟩
    · obtain ⟨S0, h0, e0⟩ := hoth 0 (by decide)
      obtain ⟨S1, h1, e1⟩ := hoth 1 (by decide)
      simp [pat, T32T33] at hp hno e0 e1
      exact two_case hbc ⟨hp.2.1, hp.2.2, hp.1⟩ (fun S hS h => by have := hno S hS; obtain ⟨q1, q2, q3⟩ := h; simp [q1, q2, q3] at this)
        ⟨S0, h0, e0.2.1, e0.2.2, e0.1⟩ ⟨S1, h1, e1.2.1, e1.2.2, e1.1⟩
    · simp [pat, T32T33] at hp hno
      exact absurd (hno S hS) (by simp [hYS a hp.1, hYS b hp.2.1, hYS c hp.2.2])
  pair a b := by
    by_cases hab : a = b
    · subst hab
      have hY : toCol ({a} : Finset (Fin n)) ∈ M := by
        by_contra hY
        obtain ⟨x, y, z, hxy, hyz, hxz, j0, hp, -, -⟩ := core T32T33 T32T33_inj hM hY
        fin_cases j0 <;> simp [pat, T32T33] at hp
        all_goals first
          | exact hxy (hp.1.trans hp.2.1.symm)
          | exact hxz (hp.1.trans hp.2.2.symm)
          | exact hyz (hp.2.1.trans hp.2.2.symm)
          | exact hxy (hp.1.trans hp.2.symm)
      exact ⟨_, hY, by simp, by simp⟩
    let Y : Fin n → Bool := fun i => decide (i = a ∨ i = b)
    by_cases hY : Y ∈ M
    · exact ⟨Y, hY, by simp [Y], by simp [Y]⟩
    obtain ⟨x, y, z, hxy, hyz, hxz, j0, hp, -, hoth⟩ := core T32T33 T32T33_inj hM hY
    fin_cases j0
    · obtain ⟨S, hS, e⟩ := hoth 3 (by decide)
      simp [pat, T32T33, Y] at hp e
      exact ⟨S, hS, pair_helper hxy hp.1 hp.2.1 e.1 e.2.1⟩
    · obtain ⟨S, hS, e⟩ := hoth 3 (by decide)
      simp [pat, T32T33, Y] at hp e
      exact ⟨S, hS, pair_helper hxz hp.1 hp.2.2 e.1 e.2.2⟩
    · obtain ⟨S, hS, e⟩ := hoth 3 (by decide)
      simp [pat, T32T33, Y] at hp e
      exact ⟨S, hS, pair_helper hyz hp.2.1 hp.2.2 e.2.1 e.2.2⟩
    · simp [pat, T32T33, Y] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with h3 | h3 <;>
        simp_all

/-! ## The construction: `K_{2,n-2}` -/

section construction
variable {m : ℕ}

/-- the ends `0` and `m + 1` -/
def isEnd (x : Fin (m + 2)) : Prop := x = 0 ∨ x = Fin.last (m + 1)

lemma zero_ne_last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]

/-- the middle vertices -/
def mids (m : ℕ) : Finset (Fin (m + 2)) := Finset.univ.filter fun i => i ≠ 0 ∧ i ≠ Fin.last (m + 1)

lemma last_notin {i : Fin (m + 2)} (hi : i ≠ Fin.last (m + 1)) :
    Fin.last (m + 1) ∉ ({0, i} : Finset (Fin (m + 2))) := by
  intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · exact zero_ne_last h.symm
  · exact hi h.symm

lemma zero_notin {i : Fin (m + 2)} (hi : i ≠ 0) :
    (0 : Fin (m + 2)) ∉ ({i, Fin.last (m + 1)} : Finset (Fin (m + 2))) := by
  intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · exact hi h.symm
  · exact zero_ne_last h

/-- the family: `∅`, singletons, `[n]`, and the edges of `K_{2,n-2}` -/
def NN (m : ℕ) : Finset (Finset (Fin (m + 2))) :=
  (Finset.univ.powersetCard 0 ∪ Finset.univ.powersetCard 1) ∪
    ({Finset.univ} ∪ ((mids m).image (fun i => {0, i}) ∪
      (mids m).image (fun i => {i, Fin.last (m + 1)})))

lemma mem_NN {T : Finset (Fin (m + 2))} : T ∈ NN m ↔ T.card ≤ 1 ∨ T = Finset.univ ∨
    ∃ i, i ≠ 0 ∧ i ≠ Fin.last (m + 1) ∧ (T = {0, i} ∨ T = {i, Fin.last (m + 1)}) := by
  simp only [NN, mids, Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
  constructor
  · rintro ((h | h) | h | ⟨i, ⟨hi1, hi2⟩, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i, hi1, hi2, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi1, hi2, Or.inr rfl⟩)
  · rintro (h | h | ⟨i, hi1, hi2, rfl | rfl⟩)
    · left; omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i, ⟨hi1, hi2⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, ⟨hi1, hi2⟩, rfl⟩))

lemma card_mids : (mids m).card = m := by
  have : mids m = Finset.univ \ {0, Fin.last (m + 1)} := by
    ext x; simp [mids]
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair zero_ne_last]
  simp

lemma card_NN : (NN m).card = 3 * (m + 2) - 2 := by
  have hpair : ∀ i ∈ mids m, ∀ T, (T = ({0, i} : Finset (Fin (m + 2))) ∨ T = {i, Fin.last (m + 1)}) →
      T.card = 2 := by
    intro i hi T hT
    simp only [mids, Finset.mem_filter] at hi
    rcases hT with rfl | rfl
    · exact Finset.card_pair (Ne.symm hi.2.1)
    · exact Finset.card_pair hi.2.2
  have h0 : (Finset.univ.powersetCard 0 ∪ Finset.univ.powersetCard 1 :
      Finset (Finset (Fin (m + 2)))).card = m + 3 := by
    rw [Finset.card_union_of_disjoint]
    · simp [Finset.card_powersetCard]; omega
    · rw [Finset.disjoint_left]; intro T h1 h2
      simp only [Finset.mem_powersetCard] at h1 h2; omega
  have hinj1 : Set.InjOn (fun i => ({0, i} : Finset (Fin (m + 2)))) (mids m) := by
    intro i hi j hj e
    simp only [mids, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hi hj
    have : i ∈ ({0, j} : Finset (Fin (m + 2))) := by simp only at e; rw [← e]; simp
    simp at this; tauto
  have hinj2 : Set.InjOn (fun i => ({i, Fin.last (m + 1)} : Finset (Fin (m + 2)))) (mids m) := by
    intro i hi j hj e
    simp only [mids, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hi hj
    have : i ∈ ({j, Fin.last (m + 1)} : Finset (Fin (m + 2))) := by simp only at e; rw [← e]; simp
    simp at this; tauto
  have hd1 : Disjoint ((mids m).image (fun i => ({0, i} : Finset (Fin (m + 2)))))
      ((mids m).image (fun i => {i, Fin.last (m + 1)})) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp h2
    simp only [mids, Finset.mem_filter] at hi
    exact last_notin hi.2.2 (by rw [← e]; simp)
  have hd2 : Disjoint ({Finset.univ} : Finset (Finset (Fin (m + 2))))
      ((mids m).image (fun i => {0, i}) ∪ (mids m).image (fun i => {i, Fin.last (m + 1)})) := by
    rw [Finset.disjoint_singleton_left]
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
      simp only [mids, Finset.mem_filter] at hi
      exact last_notin hi.2.2 (by rw [e]; simp)
    · obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
      simp only [mids, Finset.mem_filter] at hi
      exact zero_notin hi.2.1 (by rw [e]; simp)
  have hd3 : Disjoint (Finset.univ.powersetCard 0 ∪ Finset.univ.powersetCard 1 :
      Finset (Finset (Fin (m + 2))))
      ({Finset.univ} ∪ ((mids m).image (fun i => {0, i}) ∪
        (mids m).image (fun i => {i, Fin.last (m + 1)}))) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    have hc : T.card ≤ 1 := by
      simp only [Finset.mem_union, Finset.mem_powersetCard] at h1; omega
    rcases Finset.mem_union.mp h2 with h | h
    · rw [Finset.mem_singleton] at h; subst h; simp at hc
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
        have := hpair i hi _ (Or.inl rfl); omega
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
        have := hpair i hi _ (Or.inr rfl); omega
  rw [NN, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, h0, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2, card_mids]
  simp; omega

/-- an edge of the family contains exactly one end -/
lemma edge {T : Finset (Fin (m + 2))} (hT : T ∈ NN m) {a b c : Fin (m + 2)} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≠ b) (hc : c ∉ T) : (isEnd a ↔ ¬ isEnd b) := by
  rcases mem_NN.mp hT with h | rfl | ⟨i, hi1, hi2, rfl | rfl⟩
  · have := Finset.card_le_card (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
    rw [Finset.card_pair hab] at this; omega
  · exact absurd (Finset.mem_univ c) hc
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    have := zero_ne_last (m := m)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [isEnd] <;> tauto
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    have := zero_ne_last (m := m)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [isEnd] <;> tauto

/-- the matrix of the construction -/
def Mc (m : ℕ) : Finset (Fin (m + 2) → Bool) := (NN m).image toCol

lemma mem_Mc {S : Fin (m + 2) → Bool} : S ∈ Mc m ↔ toFS S ∈ NN m := by
  constructor
  · intro h; obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h; rwa [toFS_toCol]
  · intro h; exact Finset.mem_image.mpr ⟨_, h, toCol_toFS S⟩

lemma card_Mc : (Mc m).card = 3 * (m + 2) - 2 := by
  rw [Mc, Finset.card_image_of_injective _ toCol_inj, card_NN]

/-- no triple shows 110, 101, 011 in the construction -/
lemma Mc_free (a b c : Fin (m + 2)) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h0 : ∃ S ∈ Mc m, (S a, S b, S c) = (true, true, false))
    (h1 : ∃ S ∈ Mc m, (S a, S b, S c) = (true, false, true))
    (h2 : ∃ S ∈ Mc m, (S a, S b, S c) = (false, true, true)) : False := by
  obtain ⟨S0, hS0, e0⟩ := h0
  obtain ⟨S1, hS1, e1⟩ := h1
  obtain ⟨S2, hS2, e2⟩ := h2
  simp only [Prod.mk.injEq] at e0 e1 e2
  have q0 := edge (mem_Mc.mp hS0) (by simpa using e0.1) (by simpa using e0.2.1) hab
    (by simpa using e0.2.2)
  have q1 := edge (mem_Mc.mp hS1) (by simpa using e1.1) (by simpa using e1.2.2) hac
    (by simpa using e1.2.1)
  have q2 := edge (mem_Mc.mp hS2) (by simpa using e2.2.1) (by simpa using e2.2.2) hbc
    (by simpa using e2.1)
  tauto

/-- adding any new column completes 110, 101, 011 and 111 on some triple -/
lemma Mc_sat (Y : Fin (m + 2) → Bool) (hY : Y ∉ Mc m) :
    ∃ a b c : Fin (m + 2), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ∀ p ∈ ({(true, true, false), (true, false, true), (false, true, true), (true, true, true)} :
        Finset (Bool × Bool × Bool)), ∃ S ∈ insert Y (Mc m), (S a, S b, S c) = p := by
  set Ys := toFS Y with hYs
  have hYsN : Ys ∉ NN m := fun h => hY (mem_Mc.mpr h)
  have hcard : 2 ≤ Ys.card := by
    by_contra h; exact hYsN (mem_NN.mpr (Or.inl (by omega)))
  have huniv : Ys ≠ Finset.univ := fun h => hYsN (mem_NN.mpr (Or.inr (Or.inl h)))
  have hYc : Y = toCol Ys := (toCol_toFS Y).symm
  have memT : ∀ i, Y i = true ↔ i ∈ Ys := fun i => by simp [hYs]
  have hz := zero_ne_last (m := m)
  have mem_ins : ∀ T ∈ NN m, toCol T ∈ insert Y (Mc m) := fun T hT =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hT)
  have huN : (Finset.univ : Finset (Fin (m + 2))) ∈ NN m := mem_NN.mpr (Or.inr (Or.inl rfl))
  by_cases hends : (0 : Fin (m + 2)) ∈ Ys ∧ Fin.last (m + 1) ∈ Ys
  · obtain ⟨k, hk⟩ : ∃ k, k ∉ Ys := by
      by_contra hh; push_neg at hh; exact huniv (Finset.eq_univ_iff_forall.mpr hh)
    have hk0 : k ≠ 0 := fun e => hk (e ▸ hends.1)
    have hkl : k ≠ Fin.last (m + 1) := fun e => hk (e ▸ hends.2)
    refine ⟨0, k, Fin.last (m + 1), Ne.symm hk0, hkl, hz, ?_⟩
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨toCol {0, k}, mem_ins _ (mem_NN.mpr (Or.inr (Or.inr ⟨k, hk0, hkl, Or.inl rfl⟩))), ?_⟩
      simp [Ne.symm hz, Ne.symm hkl]
    · refine ⟨Y, Finset.mem_insert_self _ _, ?_⟩
      have h1 := (memT 0).mpr hends.1
      have h2 := (memT _).mpr hends.2
      have h3 : Y k = false := by
        cases hYk : Y k
        · rfl
        · exact absurd ((memT k).mp hYk) hk
      simp [h1, h2, h3]
    · refine ⟨toCol {k, Fin.last (m + 1)},
        mem_ins _ (mem_NN.mpr (Or.inr (Or.inr ⟨k, hk0, hkl, Or.inr rfl⟩))), ?_⟩
      simp [hz, Ne.symm hk0]
    · exact ⟨toCol Finset.univ, mem_ins _ huN, by simp⟩
  · -- two middle elements
    set mid := Ys.filter fun x => x ≠ 0 ∧ x ≠ Fin.last (m + 1) with hmid
    set ends := Ys.filter fun x => ¬ (x ≠ 0 ∧ x ≠ Fin.last (m + 1)) with hendsd
    have hsplit : mid.card + ends.card = Ys.card := by
      rw [hmid, hendsd]; exact Finset.card_filter_add_card_filter_not _
    have hends1 : ends.card ≤ 1 := by
      by_cases h0 : (0 : Fin (m + 2)) ∈ Ys
      · have : ends ⊆ {0} := by
          intro x hx
          simp only [hendsd, Finset.mem_filter] at hx
          simp only [Finset.mem_singleton]
          by_contra hx0
          have : x = Fin.last (m + 1) := by tauto
          exact hends ⟨h0, this ▸ hx.1⟩
        simpa using Finset.card_le_card this
      · have : ends ⊆ {Fin.last (m + 1)} := by
          intro x hx
          simp only [hendsd, Finset.mem_filter] at hx
          simp only [Finset.mem_singleton]
          by_contra hxl
          have : x = 0 := by tauto
          exact h0 (this ▸ hx.1)
        simpa using Finset.card_le_card this
    have hmid2 : 2 ≤ mid.card := by
      by_contra hlt
      have hm1 : mid.card = 1 := by omega
      have he1 : ends.card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hm1
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp he1
      have hiY : i ∈ mid := by rw [hi]; simp
      have heY : e ∈ ends := by rw [he]; simp
      simp only [hmid, hendsd, Finset.mem_filter] at hiY heY
      have hYeq : Ys = {e, i} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxm : x ≠ 0 ∧ x ≠ Fin.last (m + 1)
          · have : x ∈ mid := by rw [hmid]; exact Finset.mem_filter.mpr ⟨hx, hxm⟩
            rw [hi] at this; exact Or.inr (by simpa using this)
          · have : x ∈ ends := by rw [hendsd]; exact Finset.mem_filter.mpr ⟨hx, hxm⟩
            rw [he] at this; exact Or.inl (by simpa using this)
        · rintro (rfl | rfl)
          · exact heY.1
          · exact hiY.1
      apply hYsN
      rw [hYeq, mem_NN]
      right; right
      refine ⟨i, hiY.2.1, hiY.2.2, ?_⟩
      have : e = 0 ∨ e = Fin.last (m + 1) := by tauto
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Finset.pair_comm _ _)
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hmid2
    simp only [hmid, Finset.mem_filter] at hi hj
    obtain ⟨e, he_end, heY⟩ : ∃ e, (e = 0 ∨ e = Fin.last (m + 1)) ∧ e ∉ Ys := by
      by_cases h0 : (0 : Fin (m + 2)) ∈ Ys
      · exact ⟨Fin.last (m + 1), Or.inr rfl, fun h => hends ⟨h0, h⟩⟩
      · exact ⟨0, Or.inl rfl, h0⟩
    have hie : i ≠ e := by rcases he_end with rfl | rfl <;> tauto
    have hje : j ≠ e := by rcases he_end with rfl | rfl <;> tauto
    have edgeN : ∀ k, k ≠ 0 ∧ k ≠ Fin.last (m + 1) → ({k, e} : Finset (Fin (m + 2))) ∈ NN m := by
      intro k hk
      apply mem_NN.mpr; right; right
      refine ⟨k, hk.1, hk.2, ?_⟩
      rcases he_end with rfl | rfl
      · exact Or.inl (Finset.pair_comm _ _)
      · exact Or.inr rfl
    refine ⟨i, j, e, hij, hje, hie, ?_⟩
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨Y, Finset.mem_insert_self _ _, ?_⟩
      have h1 := (memT i).mpr hi.1
      have h2 := (memT j).mpr hj.1
      have h3 : Y e = false := by
        cases hYk : Y e
        · rfl
        · exact absurd ((memT e).mp hYk) heY
      simp [h1, h2, h3]
    · exact ⟨toCol {i, e}, mem_ins _ (edgeN i hi.2), by simp [Ne.symm hij, hje]⟩
    · exact ⟨toCol {j, e}, mem_ins _ (edgeN j hj.2), by simp [hij, hie]⟩
    · exact ⟨toCol Finset.univ, mem_ins _ huN, by simp⟩

end construction

/-! ## The two theorems -/

lemma contains_T32 {M : Finset (Fin n → Bool)} : Contains T32 M ↔ ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧
    a ≠ c ∧ (∃ S ∈ M, (S a, S b, S c) = (true, true, false)) ∧
    (∃ S ∈ M, (S a, S b, S c) = (true, false, true)) ∧
    (∃ S ∈ M, (S a, S b, S c) = (false, true, true)) := by
  rw [contains_iff T32 T32_inj]
  constructor
  · rintro ⟨a, b, c, h1, h2, h3, h⟩
    exact ⟨a, b, c, h1, h2, h3, h 0, h 1, h 2⟩
  · rintro ⟨a, b, c, h1, h2, h3, q0, q1, q2⟩
    exact ⟨a, b, c, h1, h2, h3, fun j => by fin_cases j <;> assumption⟩

lemma contains_T32T33 {M : Finset (Fin n → Bool)} : Contains T32T33 M ↔ ∃ a b c : Fin n, a ≠ b ∧
    b ≠ c ∧ a ≠ c ∧ (∃ S ∈ M, (S a, S b, S c) = (true, true, false)) ∧
    (∃ S ∈ M, (S a, S b, S c) = (true, false, true)) ∧
    (∃ S ∈ M, (S a, S b, S c) = (false, true, true)) ∧
    (∃ S ∈ M, (S a, S b, S c) = (true, true, true)) := by
  rw [contains_iff T32T33 T32T33_inj]
  constructor
  · rintro ⟨a, b, c, h1, h2, h3, h⟩
    exact ⟨a, b, c, h1, h2, h3, h 0, h 1, h 2, h 3⟩
  · rintro ⟨a, b, c, h1, h2, h3, q0, q1, q2, q3⟩
    exact ⟨a, b, c, h1, h2, h3, fun j => by fin_cases j <;> assumption⟩

theorem Mc_sat_T32 (m : ℕ) : Saturated T32 (Mc m) := by
  refine ⟨fun h => ?_, fun Y hY => ?_⟩
  · obtain ⟨a, b, c, h1, h2, h3, q0, q1, q2⟩ := contains_T32.mp h
    exact Mc_free a b c h1 h2 h3 q0 q1 q2
  · obtain ⟨a, b, c, h1, h2, h3, h⟩ := Mc_sat Y hY
    exact contains_T32.mpr ⟨a, b, c, h1, h2, h3, h _ (by simp), h _ (by simp), h _ (by simp)⟩

theorem Mc_sat_T32T33 (m : ℕ) : Saturated T32T33 (Mc m) := by
  refine ⟨fun h => ?_, fun Y hY => ?_⟩
  · obtain ⟨a, b, c, h1, h2, h3, q0, q1, q2, -⟩ := contains_T32T33.mp h
    exact Mc_free a b c h1 h2 h3 q0 q1 q2
  · obtain ⟨a, b, c, h1, h2, h3, h⟩ := Mc_sat Y hY
    exact contains_T32T33.mpr ⟨a, b, c, h1, h2, h3, h _ (by simp), h _ (by simp), h _ (by simp),
      h _ (by simp)⟩

/-- **Dudek–Pikhurko–Thomason, Conjecture 4.16, first half.** For every `n ≥ 2`,
`sat(n, T₃²) = 3n - 2`. -/
theorem conjecture_4_16_T32 (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {k | ∃ M : Finset (Fin n → Bool), Saturated T32 M ∧ M.card = k} (3 * n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ⟨⟨Mc m, Mc_sat_T32 m, card_Mc⟩,
    fun _ ⟨_, hM, hk⟩ => hk ▸ (bhyp_T32 hM).lower hn⟩

/-- **Dudek–Pikhurko–Thomason, Conjecture 4.16, second half.** For every `n ≥ 2`,
`sat(n, [T₃², T₃³]) = 3n - 2`. -/
theorem conjecture_4_16_T32T33 (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {k | ∃ M : Finset (Fin n → Bool), Saturated T32T33 M ∧ M.card = k} (3 * n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ⟨⟨Mc m, Mc_sat_T32T33 m, card_Mc⟩,
    fun _ ⟨_, hM, hk⟩ => hk ▸ (bhyp_T32T33 hM).lower hn⟩

end D416
