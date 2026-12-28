import Mathlib

open Matrix Module

namespace PLCD

variable {F : Type*} [Field F]

/-- multi-affine functions with "top coefficient" `c`. -/
def TA (c : F) : (m : ℕ) → ((Fin m → F) → F) → Prop
  | 0, f => ∀ l, f l = c
  | m + 1, f => ∃ a b : (Fin m → F) → F, TA c m b ∧ ∀ l, f l = a (Fin.tail l) + l 0 * b (Fin.tail l)

theorem TA_prod (hav : ∀ v w : F, ∃ x : F, x ≠ 0 ∧ x ≠ v ∧ x ≠ w) :
    ∀ (m : ℕ) (c c' : F) (f g : (Fin m → F) → F), c ≠ 0 → c' ≠ 0 → TA c m f → TA c' m g →
      ∃ l : Fin m → F, (∀ i, l i ≠ 0) ∧ f l ≠ 0 ∧ g l ≠ 0
  | 0, c, c', f, g, hc, hc', hf, hg => ⟨Fin.elim0, fun i => i.elim0, by rw [hf]; exact hc,
      by rw [hg]; exact hc'⟩
  | m + 1, c, c', f, g, hc, hc', hf, hg => by
    obtain ⟨a, b, hb, hfab⟩ := hf
    obtain ⟨a', b', hb', hgab⟩ := hg
    obtain ⟨t, ht, hbt, hbt'⟩ := TA_prod hav m c c' b b' hc hc' hb hb'
    obtain ⟨x, hx0, hx1, hx2⟩ := hav (-(a t) / b t) (-(a' t) / b' t)
    refine ⟨Fin.cons x t, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx0
      · simpa using ht j
    · rw [hfab]
      simp only [Fin.tail_cons, Fin.cons_zero]
      intro h
      apply hx1
      field_simp
      linear_combination h
    · rw [hgab]
      simp only [Fin.tail_cons, Fin.cons_zero]
      intro h
      apply hx2
      field_simp
      linear_combination h

/-- expansion of a determinant in one diagonal variable. -/
theorem det_expand {m : ℕ} (l : Fin (m + 1) → F) (N : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (i : Fin (m + 1)) :
    (diagonal l + N).det = (diagonal (Function.update l i 0) + N).det +
      l i * (diagonal (l ∘ i.succAbove) + N.submatrix i.succAbove i.succAbove).det := by
  have hrow : (diagonal l + N) = Matrix.updateRow (diagonal (Function.update l i 0) + N) i
      ((diagonal (Function.update l i 0) + N) i + l i • Pi.single i 1) := by
    ext r s
    by_cases hr : r = i
    · subst hr
      by_cases hs : s = r
      · subst hs; simp [Matrix.updateRow_self, diagonal_apply_eq]; ring
      · simp [Matrix.updateRow_self, diagonal_apply_ne _ (Ne.symm hs), Pi.single_apply, hs]
    · rw [Matrix.updateRow_ne hr]
      by_cases hs : r = s
      · subst hs; simp [diagonal_apply_eq, Function.update_of_ne hr]
      · simp [diagonal_apply_ne _ hs]
  conv_lhs => rw [hrow]
  rw [det_updateRow_add, det_updateRow_smul, Matrix.updateRow_eq_self]
  congr 2
  rw [det_succ_row _ i]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
    rw [show ((-1 : F) ^ ((i : ℕ) + (i : ℕ))) = 1 by
      rw [← two_mul, pow_mul]; simp]
    rw [one_mul]
    congr 1
    ext r s
    simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne i r), add_apply,
      Function.comp_apply]
    by_cases h : r = s
    · subst h; simp [diagonal_apply_eq, Function.update_of_ne (Fin.succAbove_ne i r)]
    · have h' : i.succAbove r ≠ i.succAbove s := fun e => h (Fin.succAbove_right_injective e)
      simp [diagonal_apply_ne _ h, diagonal_apply_ne _ h']
  · intro j _ hj
    simp [Matrix.updateRow_self, Pi.single_apply, hj]
  · simp

theorem TA_det : ∀ (m : ℕ) (N : Matrix (Fin m) (Fin m) F),
    TA (1 : F) m (fun l => (diagonal l + N).det)
  | 0, N => fun l => by simp [Matrix.det_isEmpty]
  | m + 1, N => by
    refine ⟨fun t => (diagonal (Fin.cons 0 t) + N).det,
      fun t => (diagonal t + N.submatrix Fin.succ Fin.succ).det, TA_det m _, fun l => ?_⟩
    show (diagonal l + N).det = _
    rw [det_expand l N 0]
    have h1 : Function.update l 0 0 = Fin.cons 0 (Fin.tail l) := by
      ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.tail]
    have h2 : l ∘ (0 : Fin (m + 1)).succAbove = Fin.tail l := by
      ext j; simp [Fin.tail]
    rw [h1, h2]
    simp [Fin.succAbove_zero]

theorem TA_det0 : ∀ (m : ℕ) (N : Matrix (Fin (m + 1)) (Fin (m + 1)) F),
    TA (N 0 0) m (fun l => (diagonal (Fin.cons 0 l) + N).det)
  | 0, N => fun l => by
    show (diagonal (Fin.cons 0 l) + N).det = N 0 0
    rw [Matrix.det_fin_one]; simp
  | m + 1, N => by
    refine ⟨fun t => (diagonal (Fin.cons 0 (Fin.cons 0 t)) + N).det,
      fun t => (diagonal (Fin.cons 0 t) + N.submatrix (1 : Fin (m + 2)).succAbove
        (1 : Fin (m + 2)).succAbove).det, ?_, fun l => ?_⟩
    · have := TA_det0 m (N.submatrix (1 : Fin (m + 2)).succAbove (1 : Fin (m + 2)).succAbove)
      have h0 : (1 : Fin (m + 2)).succAbove 0 = 0 := rfl
      simpa [Matrix.submatrix_apply, h0] using this
    · show (diagonal (Fin.cons 0 l) + N).det = _
      rw [det_expand (Fin.cons 0 l) N 1]
      have h1 : Function.update (Fin.cons 0 l : Fin (m + 2) → F) 1 0 =
          Fin.cons 0 (Fin.cons 0 (Fin.tail l)) := by
        ext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · refine Fin.cases ?_ (fun k => ?_) j
          · simp
          · simp [Fin.tail, Function.update_of_ne (show (k.succ.succ : Fin (m+2)) ≠ 1 from
              fun h => by simpa [Fin.ext_iff] using h)]
      have h2 : (Fin.cons 0 l : Fin (m + 2) → F) ∘ (1 : Fin (m + 2)).succAbove =
          Fin.cons 0 (Fin.tail l) := by
        ext j
        refine Fin.cases ?_ (fun j => ?_) j
        · rfl
        · have : (1 : Fin (m + 2)).succAbove j.succ = j.succ.succ := by
            rw [Fin.succAbove_of_le_castSucc]
            simp [Fin.le_def]
          simp [this, Fin.tail]
      rw [h1, h2]
      simp

/-- Core matrix lemma. -/
theorem exists_det_zero (hav : ∀ v w : F, ∃ x : F, x ≠ 0 ∧ x ≠ v ∧ x ≠ w) {m : ℕ}
    (N : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hN : N 0 0 ≠ 0) :
    ∃ l : Fin (m + 1) → F, (∀ i, l i ≠ 0) ∧ (diagonal l + N).det = 0 := by
  obtain ⟨t, ht, hA, hB⟩ := TA_prod hav m (N 0 0) 1 _ _ hN one_ne_zero (TA_det0 m N)
    (TA_det m (N.submatrix Fin.succ Fin.succ))
  refine ⟨Fin.cons (-(diagonal (Fin.cons 0 t) + N).det /
    (diagonal t + N.submatrix Fin.succ Fin.succ).det) t, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact div_ne_zero (neg_ne_zero.mpr hA) hB
    · simpa using ht j
  · rw [det_expand _ N 0]
    have h1 : Function.update (Fin.cons (-(diagonal (Fin.cons 0 t) + N).det /
        (diagonal t + N.submatrix Fin.succ Fin.succ).det) t : Fin (m + 1) → F) 0 0 =
        Fin.cons 0 t := by
      ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
    have h2 : (Fin.cons (-(diagonal (Fin.cons 0 t) + N).det /
        (diagonal t + N.submatrix Fin.succ Fin.succ).det) t : Fin (m + 1) → F) ∘
        (0 : Fin (m + 1)).succAbove = t := by
      ext j; simp
    rw [h1, h2]
    simp only [Fin.cons_zero, Fin.succAbove_zero]
    field_simp
    ring

theorem exists_infoSet {F : Type*} [Field F] {n k : ℕ} (C : Submodule F (Fin n → F))
    (hk : finrank F C = k) :
    ∃ e : Fin k → Fin n, Function.Injective e ∧ (∀ c ∈ C, (∀ s, c (e s) = 0) → c = 0) ∧
      ∃ b : Fin k → (Fin n → F), (∀ r, b r ∈ C) ∧ ∀ r s, b r (e s) = if r = s then 1 else 0 := by
  classical
  let φ : Fin n → Dual F C := fun j => (LinearMap.proj j).comp C.subtype
  have hφ : ∀ j (v : C), φ j v = (v : Fin n → F) j := fun j v => rfl
  let W : Submodule F (Dual F C) := Submodule.span F (Set.range φ)
  have hWc : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_dualCoannihilator] at hv
    have : (v : Fin n → F) = 0 := by
      funext j
      exact hv (φ j) (Submodule.subset_span ⟨j, rfl⟩)
    simp [Subtype.ext_iff, this]
  have hW : W = ⊤ := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [hWc, finrank_bot, add_zero, ← Subspace.dual_finrank_eq] at h
    exact Submodule.eq_top_of_finrank_eq h
  obtain ⟨b, hbφ, hspan, hli⟩ := exists_linearIndependent F (Set.range φ)
  have hspan' : Submodule.span F b = ⊤ := by rw [hspan]; exact hW
  have hfin : b.Finite := LinearIndependent.setFinite hli
  let _ : Fintype b := hfin.fintype
  let B : Basis b F (Dual F C) := Basis.mk hli (by rw [Subtype.range_coe, hspan'])
  have hcard : Fintype.card b = k := by
    rw [← finrank_eq_card_basis B, Subspace.dual_finrank_eq, hk]
  let σ : Fin k ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ s : Fin k, ∃ j, φ j = (σ s : Dual F C) := fun s => hbφ (σ s).2
  choose e he using hpre
  have heinj : Function.Injective e := by
    intro s t hst
    have : (σ s : Dual F C) = σ t := by rw [← he s, ← he t, hst]
    exact σ.injective (Subtype.ext this)
  -- restriction map
  let R : C →ₗ[F] (Fin k → F) := LinearMap.pi (fun s => φ (e s))
  have hRapp : ∀ v s, R v s = (v : Fin n → F) (e s) := fun v s => rfl
  have hRinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hall : ∀ f : Dual F C, f v = 0 := by
      intro f
      have hle : Submodule.span F b ≤ LinearMap.ker (Dual.eval F C v) := by
        rw [Submodule.span_le]
        intro g hg
        obtain ⟨s, hs⟩ := σ.surjective ⟨g, hg⟩
        have : g = φ (e s) := by rw [he s, hs]
        simp only [SetLike.mem_coe, LinearMap.mem_ker, Dual.eval_apply, this]
        exact congrFun hv s
      have : f ∈ LinearMap.ker (Dual.eval F C v) := hle (by rw [hspan']; trivial)
      simpa using this
    simpa using (forall_dual_apply_eq_zero_iff F v).mp hall
  have hRsurj : Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hk])).mp hRinj
  refine ⟨e, heinj, ?_, ?_⟩
  · intro c hc h0
    have : R ⟨c, hc⟩ = 0 := by funext s; exact h0 s
    have := hRinj (this.trans (map_zero R).symm)
    simpa using congrArg Subtype.val this
  · choose pre hpre using fun r : Fin k => hRsurj (Pi.single r 1)
    refine ⟨fun r => (pre r : Fin n → F), fun r => (pre r).2, fun r s => ?_⟩
    have := congrFun (hpre r) s
    rw [hRapp] at this
    show (pre r : Fin n → F) (e s) = _
    rw [this, Pi.single_apply]
    by_cases h : s = r
    · simp [h]
    · simp [h, Ne.symm h]

end PLCD

/-! ### Definitions copied verbatim from TauCeti and Google DeepMind's PaperLib -/

namespace TauCeti

/-- The monomial equivalence of coordinate spaces attached to a family of units `u : ι → Rˣ`
and a relabelling `e : ι ≃ κ` of coordinates: it rescales the `i`-th coordinate by `u i` and
places the result in the coordinate `e i`. -/
def monomialEquiv {R ι κ : Type*} [CommSemiring R] (u : ι → Rˣ) (e : ι ≃ κ) :
    (ι → R) ≃ₗ[R] (κ → R) :=
  (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfUnit (M := R) (u i)).trans
    (LinearEquiv.funCongrLeft R R e.symm)

theorem monomialEquiv_apply {R ι κ : Type*} [CommSemiring R] (u : ι → Rˣ) (e : ι ≃ κ)
    (x : ι → R) (j : κ) :
    monomialEquiv u e x j = u (e.symm j) * x (e.symm j) :=
  (rfl)

end TauCeti

namespace Set

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]

/-- The least distance between distinct words of `C`, or zero if there are no such words. -/
noncomputable def hammingMinDist (C : Set (∀ i, β i)) : ℕ :=
  sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = d}

end Set

namespace Submodule

open Matrix

section Defs

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The Euclidean dual of a linear code: its orthogonal complement for the standard dot product. -/
def euclideanDual (C : _root_.Submodule R (ι → R)) : _root_.Submodule R (ι → R) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin R R) C

/-- A submodule `C ≤ (ι → R)` is *linear complementary dual* (*LCD*) when it is disjoint from its
Euclidean dual `euclideanDual C`. -/
def IsLCD (C : Submodule R (ι → R)) : Prop :=
  Disjoint C (euclideanDual C)

/-- Coordinatewise diagonal unit scaling of a linear code `C ≤ (ι → R)` by a family of units
`u : ι → Rˣ`, defined as the image of `C` under `TauCeti.monomialEquiv u (Equiv.refl ι)`. -/
def unitDiagScale (u : ι → Rˣ) (C : Submodule R (ι → R)) : Submodule R (ι → R) :=
  C.map (TauCeti.monomialEquiv u (Equiv.refl ι) : (ι → R) →ₗ[R] (ι → R))

/-- A linear code `C ≤ (ι → R)` is *pure LCD* (`IsPureLCD`) if every unit-diagonally scaled code
`C.unitDiagScale u` (`u : ι → Rˣ`) is LCD. -/
def IsPureLCD (C : Submodule R (ι → R)) : Prop :=
  ∀ u : ι → Rˣ, (C.unitDiagScale u).IsLCD

end Defs

/-- Maouche's conjecture at fixed field, length and dimension: every `k`-dimensional linear code
`C ≤ (Fin n → F)` with minimum Hamming distance at least `2` is not pure LCD. -/
def EvenCharNoPureLCDConjectureFor (F : Type*) [Field F] [DecidableEq F] (n k : ℕ) : Prop :=
  ∀ C : Submodule F (Fin n → F),
    Module.finrank F C = k → 2 ≤ (C : Set (Fin n → F)).hammingMinDist → ¬ C.IsPureLCD

/-- **Maouche's even-characteristic pure-LCD conjecture**
(Y. Maouche, *Pure LCD codes*, Finite Fields Appl. **89** (2023), 102204, Conjecture 4.1):
for every integer `t > 1`, every finite field `F` of cardinality `2 ^ t`, and all integers
`1 ≤ k < n`, no `[n, k, d ≥ 2]` linear code over `F` is pure LCD. -/
def EvenCharNoPureLCDConjecture : Prop :=
  ∀ (t : ℕ), 1 < t →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F = 2 ^ t →
        ∀ (n k : ℕ), 1 ≤ k → k < n → EvenCharNoPureLCDConjectureFor F n k

end Submodule

/-! ### The proof -/

namespace PLCD

open Matrix Module

/-- Core statement: some nonzero diagonal weighting makes the code degenerate. -/
theorem core {F : Type*} [Field F] (hav : ∀ v w : F, ∃ x : F, x ≠ 0 ∧ x ≠ v ∧ x ≠ w)
    {n k : ℕ} (C : Submodule F (Fin n → F)) (hk : finrank F C = k) (hk1 : 1 ≤ k) (hkn : k < n)
    (hw1 : ∀ (i : Fin n) (a : F), a ≠ 0 → Pi.single i a ∉ C) :
    ∃ w : Fin n → F, (∀ i, w i ≠ 0) ∧ ∃ c ∈ C, c ≠ 0 ∧ ∀ c' ∈ C, ∑ i, w i * c i * c' i = 0 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨e, he, hres, b, hbC, hbe⟩ := exists_infoSet C hk
  -- the coordinates outside the information set
  let Out : Finset (Fin n) := Finset.univ.filter (fun j => ∀ s, e s ≠ j)
  have hmemOut : ∀ j, j ∈ Out ↔ ∀ s, e s ≠ j := fun j => by simp [Out]
  -- row 0 of the systematic generator has a nonzero entry outside the information set
  have hj1 : ∃ j1 ∈ Out, b 0 j1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw1 (e 0) 1 one_ne_zero
    have : b 0 = Pi.single (e 0) 1 := by
      funext j
      by_cases hj : ∃ s, e s = j
      · obtain ⟨s, rfl⟩ := hj
        rw [hbe, Pi.single_apply]
        by_cases h0 : (0 : Fin (m + 1)) = s
        · subst h0; simp
        · rw [if_neg h0, if_neg (fun h => h0 (he h).symm)]
      · push Not at hj
        rw [hcon j ((hmemOut j).2 hj), Pi.single_apply, if_neg (fun h => hj 0 h.symm)]
    rw [← this]; exact hbC 0
  obtain ⟨j1, hj1O, hj1b⟩ := hj1
  let s0 : F := ∑ j ∈ Out.erase j1, b 0 j * b 0 j
  obtain ⟨x, hx0, hx1, -⟩ := hav (-s0 / (b 0 j1 * b 0 j1)) 0
  let wJ : Fin n → F := fun j => if j = j1 then x else 1
  have hwJ : ∀ j, wJ j ≠ 0 := fun j => by
    by_cases h : j = j1 <;> simp [wJ, h, hx0]
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) F := fun r s => ∑ j ∈ Out, wJ j * b r j * b s j
  have hN : N 0 0 ≠ 0 := by
    have : N 0 0 = x * (b 0 j1 * b 0 j1) + s0 := by
      simp only [N, s0]
      rw [← Finset.add_sum_erase _ _ hj1O]
      congr 1
      · simp [wJ]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp [wJ, Finset.ne_of_mem_erase hj]
    rw [this]
    intro h
    apply hx1
    have hb2 : b 0 j1 * b 0 j1 ≠ 0 := mul_ne_zero hj1b hj1b
    field_simp
    linear_combination h
  obtain ⟨μ, hμ, hdet⟩ := exists_det_zero hav N hN
  -- the full weighting
  let w : Fin n → F := fun j => if h : ∃ s, e s = j then μ h.choose else wJ j
  have hw : ∀ i, w i ≠ 0 := fun i => by
    by_cases h : ∃ s, e s = i
    · simp only [w, dif_pos h]; exact hμ _
    · simp only [w, dif_neg h]; exact hwJ i
  have hwe : ∀ s, w (e s) = μ s := fun s => by
    have h : ∃ t, e t = e s := ⟨s, rfl⟩
    simp only [w, dif_pos h]
    rw [he h.choose_spec]
  have hwO : ∀ j ∈ Out, w j = wJ j := fun j hj => by
    have h : ¬ ∃ s, e s = j := fun ⟨s, hs⟩ => (hmemOut j).1 hj s hs
    simp only [w, dif_neg h]
  -- Gram matrix
  have hgram : ∀ r s, ∑ j, w j * b r j * b s j = (diagonal μ + N) r s := by
    intro r s
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => ∃ t, e t = j)]
    have hf : Finset.univ.filter (fun j => ∃ t, e t = j) = Finset.univ.image e := by
      ext j; simp
    have hnf : Finset.univ.filter (fun j => ¬ ∃ t, e t = j) = Out := by
      ext j; simp [Out]
    rw [hf, hnf, Finset.sum_image (fun a _ b _ h => he h)]
    rw [Matrix.add_apply]
    congr 1
    · simp_rw [hwe, hbe]
      rw [diagonal_apply]
      by_cases hrs : r = s
      · subst hrs; simp
      · simp only [if_neg hrs]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases h1 : r = t
        · subst h1
          have hsr : s ≠ r := Ne.symm hrs
          simp [hrs, hsr]
        · simp [h1]
    · exact Finset.sum_congr rfl fun j hj => by rw [hwO j hj]
  obtain ⟨y, hy0, hy⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  refine ⟨w, hw, ∑ r, y r • b r, Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hbC r),
    ?_, ?_⟩
  · intro h0
    apply hy0
    funext s
    have := congrFun h0 (e s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbe, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply] at this
    simpa using this
  · intro c' hc'
    have hc'rep : c' = ∑ s, c' (e s) • b s := by
      have hsub : c' - ∑ s, c' (e s) • b s ∈ C :=
        Submodule.sub_mem _ hc' (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hbC s))
      have := hres _ hsub (fun t => by
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbe, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self])
      exact sub_eq_zero.mp this
    have hsym : ∀ r s, (diagonal μ + N) r s = (diagonal μ + N) s r := by
      intro r s
      rw [← hgram, ← hgram]
      exact Finset.sum_congr rfl fun j _ => by ring
    calc ∑ i, w i * (∑ r, y r • b r) i * c' i
        = ∑ i, w i * (∑ r, y r • b r) i * (∑ s, c' (e s) • b s) i := by
          conv_lhs => rw [hc'rep]
      _ = ∑ s, c' (e s) * ∑ r, (diagonal μ + N) s r * y r := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hgram, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have := congrFun hy s
          simp only [mulVec, dotProduct, Pi.zero_apply] at this
          rw [this, mul_zero]

/-- **Maouche's conjecture holds.** -/
theorem evenCharNoPureLCDConjecture_holds : Submodule.EvenCharNoPureLCDConjecture := by
  intro t ht F _ _ _ hcard n k hk1 hkn C hCk hd hpure
  classical
  -- at least four elements
  have hav : ∀ v w : F, ∃ x : F, x ≠ 0 ∧ x ≠ v ∧ x ≠ w := by
    intro v w
    have h4 : 4 ≤ Fintype.card F := by
      rw [hcard]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    have hlt : ({0, v, w} : Finset F).card < (Finset.univ : Finset F).card := by
      calc ({0, v, w} : Finset F).card ≤ 3 := Finset.card_le_three
        _ < 4 := by norm_num
        _ ≤ _ := by simpa using h4
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact ⟨x, hx.1, hx.2.1, hx.2.2⟩
  -- no codeword of weight one
  have hw1 : ∀ (i : Fin n) (a : F), a ≠ 0 → Pi.single i a ∉ C := by
    intro i a ha hmem
    have hle : (C : Set (Fin n → F)).hammingMinDist ≤ 1 := by
      have h1 : hammingDist (Pi.single i a : Fin n → F) 0 = 1 := by
        rw [hammingDist_zero_right, hammingNorm]
        rw [Finset.card_eq_one]
        refine ⟨i, ?_⟩
        ext j
        by_cases hj : j = i
        · subst hj; simp [ha]
        · simp [hj, Pi.single_apply]
      refine Nat.sInf_le ⟨Pi.single i a, hmem, 0, C.zero_mem, ?_, h1⟩
      intro h
      have := congrFun h i
      simp [ha] at this
    omega
  obtain ⟨w, hw, c, hc, hc0, horth⟩ := core hav C hCk hk1 hkn hw1
  -- characteristic two: every element is a square
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : CharP F 2 := charP_of_card_eq_prime_pow hcard
  have hchar : ringChar F = 2 := ringChar.eq F 2
  have hsq : ∀ i, ∃ r : F, w i = r * r := fun i => FiniteField.isSquare_of_char_two hchar (w i)
  choose μ hμ using hsq
  have hμ0 : ∀ i, μ i ≠ 0 := fun i h => hw i (by rw [hμ i, h, mul_zero])
  let u : Fin n → Fˣ := fun i => Units.mk0 (μ i) (hμ0 i)
  have hu : ∀ (z : Fin n → F) j,
      TauCeti.monomialEquiv u (Equiv.refl (Fin n)) z j = μ j * z j := fun z j => by
    rw [TauCeti.monomialEquiv_apply]; rfl
  let xv := TauCeti.monomialEquiv u (Equiv.refl (Fin n)) c
  have hx1 : xv ∈ C.unitDiagScale u := Submodule.mem_map_of_mem hc
  have hx2 : xv ∈ Submodule.euclideanDual (C.unitDiagScale u) := by
    rw [Submodule.euclideanDual, LinearMap.BilinForm.mem_orthogonal_iff]
    intro z hz
    obtain ⟨c', hc', rfl⟩ := Submodule.mem_map.mp hz
    simp only [dotProductBilin_apply_apply, dotProduct]
    show ∑ i, TauCeti.monomialEquiv u (Equiv.refl (Fin n)) c' i *
      TauCeti.monomialEquiv u (Equiv.refl (Fin n)) c i = 0
    simp_rw [hu]
    rw [← horth c' hc']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hμ i]; ring
  have hx0 : xv ≠ 0 := by
    intro h
    apply hc0
    funext j
    have := congrFun h j
    simp only [xv, hu, Pi.zero_apply] at this
    simpa [hμ0 j] using this
  exact hx0 ((Submodule.disjoint_def.mp (hpure u)) xv hx1 hx2)

end PLCD
#print axioms PLCD.evenCharNoPureLCDConjecture_holds
