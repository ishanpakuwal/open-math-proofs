import Mathlib

open Matrix

namespace LozengeDet

/-- `|det|` does not change when rows and columns are reindexed by two bijections. -/
lemma abs_det_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix α α ℤ) (f g : β ≃ α) : |(X.submatrix f g).det| = |X.det| := by
  have h : X.submatrix f g = (X.submatrix f f).submatrix id (g.trans f.symm) := by
    ext i j; simp
  rw [h, det_permute', det_submatrix_equiv_self, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (g.trans f.symm)) with h1 | h1 <;> simp [h1]

/-- Jacobi's complementary minor identity, up to sign, for an integer matrix with an
integer inverse `P`. -/
lemma jacobi {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ]
    (M P : Matrix ι ι ℤ) (hMP : M * P = 1) (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
    (fa : κ ≃ {i // p i}) (fe : κ ≃ {i // q i}) (ga : μ ≃ {i // ¬ p i}) (ge : μ ≃ {i // ¬ q i}) :
    |(Matrix.of fun k k' => P (fa k) (fe k')).det| = |(Matrix.of fun l l' => M (ge l) (ga l')).det| := by
  let α : κ ⊕ μ ≃ ι := (Equiv.sumCongr fa ga).trans (Equiv.sumCompl p)
  let β : κ ⊕ μ ≃ ι := (Equiv.sumCongr fe ge).trans (Equiv.sumCompl q)
  let Y : Matrix ι (κ ⊕ μ) ℤ := Matrix.of fun i s =>
    Sum.elim (fun k => P i (fe k)) (fun l => if i = (ga l : ι) then 1 else 0) s
  have hY : Y.submatrix α id = fromBlocks (Matrix.of fun k k' => P (fa k) (fe k')) 0
      (Matrix.of fun l k' => P (ga l) (fe k')) 1 := by
    ext (k|l) (k'|l')
    · simp [Y, α]
    · have : ((fa k : ι)) ≠ (ga l' : ι) := fun h => (ga l').2 (h ▸ (fa k).2)
      simp [Y, α, this]
    · simp [Y, α]
    · by_cases h : l = l'
      · subst h; simp [Y, α]
      · have : (ga l : ι) ≠ ga l' := fun e => h (ga.injective (Subtype.ext e))
        simp [Y, α, this, one_apply_ne h]
  have hMY : (M * Y).submatrix β id = fromBlocks 1 (Matrix.of fun k l' => M (fe k) (ga l')) 0
      (Matrix.of fun l l' => M (ge l) (ga l')) := by
    have h1 : ∀ i k, (M * Y) i (Sum.inl k) = (1 : Matrix ι ι ℤ) i (fe k) := by
      intro i k; rw [← hMP, Matrix.mul_apply, Matrix.mul_apply]; rfl
    have h2 : ∀ i l, (M * Y) i (Sum.inr l) = M i (ga l) := by
      intro i l; rw [Matrix.mul_apply]; simp [Y]
    ext (k|l) (k'|l')
    · by_cases h : k = k'
      · subst h; simp [β, h1]
      · have : (fe k : ι) ≠ fe k' := fun e => h (fe.injective (Subtype.ext e))
        simp [β, h1, this, one_apply_ne h]
    · simp [β, h2]
    · have : ((ge l : ι)) ≠ (fe k' : ι) := fun h => (ge l).2 (h ▸ (fe k').2)
      simp [β, h1, this]
    · simp [β, h2]
  have hsplit : (M * Y).submatrix β id = M.submatrix β α * Y.submatrix α id :=
    submatrix_mul M Y β α id α.bijective
  have hdetM : |M.det| = 1 := by
    have := congrArg det hMP
    rw [det_mul, det_one] at this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h <;> simp [h]
  have key : |((M * Y).submatrix β id).det| = |(M.submatrix β α * Y.submatrix α id).det| := by
    rw [hsplit]
  rw [det_mul, abs_mul, abs_det_submatrix_equiv, hdetM, one_mul, hMY, hY,
    det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, one_mul, mul_one] at key
  exact key.symm


/-! ## Lozenge regions

A unit triangle is named by its label `(a, b, c)` (the monomial `x^a y^b z^c`).  A region `T`
is given by a finite set `U` of upward triangles and a finite set `D` of downward ones; an
upward triangle `u` and a downward triangle `v` share an edge iff `u = v + e_x`, `v + e_y` or
`v + e_z`.  (We need no bound `a + b + c = d - 1`: the result holds for any finite sets.) -/

abbrev Lab := ℕ × ℕ × ℕ

def ex (v : Lab) : Lab := (v.1 + 1, v.2.1, v.2.2)
def ey (v : Lab) : Lab := (v.1, v.2.1 + 1, v.2.2)
def ez (v : Lab) : Lab := (v.1, v.2.1, v.2.2 + 1)

lemma ez_injective : Function.Injective ez := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp only [ez, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h3⟩ := h; rw [Nat.add_right_cancel h3]

/-- The bi-adjacency entry `Z(T)(v, u)` for a downward `v` and an upward `u`. -/
def Zent (v u : Lab) : ℤ := if u = ex v ∨ u = ey v ∨ u = ez v then 1 else 0

variable (U D : Finset Lab)

/-! The vertices of `L(T)`: one on the upper-left edge of each upward triangle `u` of `T_d`;
that edge is shared with the downward triangle `u - e_z`.  So the vertex named `u` lies on a
triangle of `T` iff `u ∈ U` or `u ∈ ez '' D`. -/

/-- labels of the vertices of `L(T)` lying on a downward triangle of `T` -/
def upD : Finset Lab := D.image ez
/-- the vertices of `L(T)` -/
def Vs : Finset Lab := U ∪ upD D
/-- `A`: vertices lying only on an upward triangle of `T` -/
def Aset : Finset Lab := U \ upD D
/-- `E`: vertices lying only on a downward triangle of `T` -/
def Eset : Finset Lab := upD D \ U

/-- **The paper's steps** (Section 5.2): a lattice path in `L(T)` is a sequence of vertices of
`L(T)` in which every step goes East or Southeast.  In labels, from `u` to `w = u - e_x + e_z`
or `w = u - e_y + e_z` (in the paper's coordinates `(d-1-b, a)` these are the steps down and to
the right), i.e. `w + e_x = u + e_z` or `w + e_y = u + e_z`. -/
def stepV (u w : Lab) : Prop := u ∈ Vs U D ∧ w ∈ Vs U D ∧ (ex w = ez u ∨ ey w = ez u)

/-- **Lozenge steps**: from the vertex `u` (with `u ∈ U`) across the lozenge formed by `u` and
the downward triangle `v = u - e_x` or `v = u - e_y` of `T`, to the vertex `v + e_z`.  These are
the steps that the tiling–path bijection uses. -/
def stepL (u w : Lab) : Prop := u ∈ U ∧ ∃ v ∈ D, w = ez v ∧ (u = ex v ∨ u = ey v)

/-- What the proof needs from a step relation `st` on vertices: every step raises `c` by one,
and a step from `u ∈ U` to the vertex `v + e_z` of a downward triangle `v ∈ D` exists exactly
when `u = v + e_x` or `u = v + e_y`.  (Steps out of `E` or into `A` may be anything.) -/
structure StepRule (st : Lab → Lab → Prop) : Prop where
  c_succ : ∀ u w, st u w → w.2.2 = u.2.2 + 1
  ez_iff : ∀ u v, u ∈ U → v ∈ D → (st u (ez v) ↔ (u = ex v ∨ u = ey v))

variable (st : Lab → Lab → Prop)

open Classical in
/-- `nPaths k u w`: the number of lattice paths (for the step relation `st`) with exactly `k` steps from `u` to `w`
(by the first step). -/
noncomputable def nPaths : ℕ → Lab → Lab → ℕ
  | 0, u, w => if u = w then 1 else 0
  | k + 1, u, w => ∑ x ∈ Vs U D, if st u x then nPaths k x w else 0

/-- Every step raises `c` by one, so no path in `L(T)` has `bound` or more steps. -/
def bound : ℕ := (Vs U D).sup (fun u => u.2.2) + 1

/-- `N_L(T)(u, w)`: the number of lattice paths in `L(T)` from `u` to `w`. -/
noncomputable def pathsL (u w : Lab) : ℕ := ∑ k ∈ Finset.range (bound U D), nPaths U D st k u w

lemma nPaths_c (hst : StepRule U D st) (k : ℕ) : ∀ u w, nPaths U D st k u w ≠ 0 → w.2.2 = u.2.2 + k := by
  induction k with
  | zero => intro u w h; simp only [nPaths] at h; split_ifs at h with h1 <;> simp_all
  | succ k ih =>
    intro u w h
    simp only [nPaths] at h
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hs : st u x
    · simp only [hs, ite_true] at hx; rw [ih x w hx, hst.c_succ u x hs]; ring
    · simp [hs] at hx

lemma nPaths_big (hst : StepRule U D st) {k : ℕ} (hk : bound U D ≤ k) {u w : Lab} (hw : w ∈ Vs U D) :
    nPaths U D st k u w = 0 := by
  by_contra h
  have h1 := nPaths_c U D st hst k u w h
  have h2 : w.2.2 ≤ (Vs U D).sup (fun u => u.2.2) := Finset.le_sup (f := fun u => u.2.2) hw
  simp only [bound] at hk; omega

/-! Matrices indexed by the vertices of `L(T)`. -/

abbrev ι := ↥(Vs U D)

open Classical in
noncomputable def S : Matrix (ι U D) (ι U D) ℤ := Matrix.of fun i j => if st i j then 1 else 0

lemma S_pow (k : ℕ) (i j : ι U D) : (S U D st ^ k) i j = nPaths U D st k i j := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; simp only [nPaths]
    by_cases h : i = j
    · simp [h]
    · have : (i : Lab) ≠ j := fun e => h (Subtype.ext e)
      simp [h, this]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [nPaths, ih]
    push_cast
    rw [← Finset.sum_coe_sort (Vs U D)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [S, of_apply]; split_ifs <;> simp

lemma S_pow_bound (hst : StepRule U D st) : S U D st ^ bound U D = 0 := by
  ext i j; rw [S_pow, nPaths_big U D st hst le_rfl j.2]; simp

noncomputable def Pm : Matrix (ι U D) (ι U D) ℤ := Matrix.of fun i j => (pathsL U D st i j : ℤ)

lemma Pm_eq : Pm U D st = ∑ k ∈ Finset.range (bound U D), S U D st ^ k := by
  ext i j; simp [Pm, pathsL, Matrix.sum_apply, S_pow]

lemma M_mul_P (hst : StepRule U D st) : (1 - S U D st) * Pm U D st = 1 := by
  rw [Pm_eq, mul_neg_geom_sum, S_pow_bound U D st hst, sub_zero]


/-! ## From `M = 1 - S` to `Z(T)` -/

/-- `↥s ≃ {i : L(T) // i ∈ s}` for a set `s` of vertices. -/
def subEquiv {s : Finset Lab} (h : s ⊆ Vs U D) : ↥s ≃ {i : ι U D // (i : Lab) ∈ s} where
  toFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  invFun i := ⟨i.1.1, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- downward triangles of `T` ≃ vertices of `L(T)` on them -/
def dEquiv : ↥D ≃ ↥(upD D) where
  toFun v := ⟨ez v.1, Finset.mem_image_of_mem _ v.2⟩
  invFun w := ⟨(w.1.1, w.1.2.1, w.1.2.2 - 1), by
    obtain ⟨v, hv, hw⟩ := Finset.mem_image.mp w.2
    rw [← hw]; simpa [ez] using hv⟩
  left_inv v := by ext <;> simp [ez]
  right_inv w := by
    obtain ⟨v, hv, hw⟩ := Finset.mem_image.mp w.2
    apply Subtype.ext
    simp only
    rw [← hw]; simp [ez]

lemma Aset_sub : Aset U D ⊆ Vs U D := fun _ hx =>
  Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1
lemma Eset_sub : Eset U D ⊆ Vs U D := fun _ hx =>
  Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1
lemma U_sub : U ⊆ Vs U D := Finset.subset_union_left
lemma upD_sub : upD D ⊆ Vs U D := Finset.subset_union_right

lemma notA_iff (i : ι U D) : (i : Lab) ∈ upD D ↔ ¬ (i : Lab) ∈ Aset U D := by
  have := i.2; simp only [Vs, Finset.mem_union] at this
  simp only [Aset, Finset.mem_sdiff]; tauto

lemma notE_iff (i : ι U D) : (i : Lab) ∈ U ↔ ¬ (i : Lab) ∈ Eset U D := by
  have := i.2; simp only [Vs, Finset.mem_union] at this
  simp only [Eset, Finset.mem_sdiff]; tauto

lemma stepL_rule : StepRule U D (stepL U D) where
  c_succ := by
    rintro u w ⟨-, v, -, rfl, h | h⟩ <;> subst h <;> simp [ex, ey, ez]
  ez_iff := by
    intro u v hu hv
    constructor
    · rintro ⟨-, v', -, h, h'⟩; rwa [ez_injective h]
    · intro h; exact ⟨hu, v, hv, rfl, h⟩

lemma stepV_rule : StepRule U D (stepV U D) where
  c_succ := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨-, -, h | h⟩ <;> simp only [ex, ey, ez, Prod.mk.injEq] at h <;> dsimp only <;> omega
  ez_iff := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ hu hv
    have hu' : (a, b, c) ∈ Vs U D := Finset.mem_union_left _ hu
    have hv' : (a', b', c' + 1) ∈ Vs U D :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem ez hv)
    simp only [stepV, hu', hv', true_and, ex, ey, ez, Prod.mk.injEq]
    omega

lemma sq_neg_one (c : ℕ) : ((-1 : ℤ) ^ c) * (-1) ^ c = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

open Classical in
lemma entry (hst : StepRule U D st) {u v : Lab} (hu : u ∈ U) (hv : v ∈ D) :
    (if u = ez v then (1 : ℤ) else 0) - (if st u (ez v) then 1 else 0)
      = (-1) ^ u.2.2 * Zent v u * (-1) ^ (v.2.2 + 1) := by
  rw [hst.ez_iff u v hu hv]
  obtain ⟨a, b, c⟩ := v
  have hzx : ez (a, b, c) ≠ ex (a, b, c) := by simp [ez, ex]
  have hzy : ez (a, b, c) ≠ ey (a, b, c) := by simp [ez, ey]
  have hxy : ex (a, b, c) ≠ ey (a, b, c) := by simp [ex, ey]
  rcases eq_or_ne u (ez (a, b, c)) with h | h
  · subst h
    have hc : (ez (a, b, c)).2.2 = c + 1 := rfl
    simp only [Zent, hzx, hzy, or_true, or_false, ↓reduceIte, hc]
    rw [mul_one, sq_neg_one]; norm_num
  · rcases eq_or_ne u (ex (a, b, c)) with h' | h'
    · subst h'
      have hc : (ex (a, b, c)).2.2 = c := rfl
      simp only [Zent, h, true_or, ↓reduceIte, hc]
      rw [pow_succ, mul_one, ← mul_assoc, sq_neg_one]; norm_num
    · rcases eq_or_ne u (ey (a, b, c)) with h'' | h''
      · subst h''
        have hc : (ey (a, b, c)).2.2 = c := rfl
        simp only [Zent, h, h', true_or, or_true, ↓reduceIte, hc]
        rw [pow_succ, mul_one, ← mul_assoc, sq_neg_one]; norm_num
      · simp [Zent, h, h', h'']

lemma abs_det_diag {n : ℕ} (f : Fin n → ℕ) :
    |(Matrix.diagonal fun i => (-1 : ℤ) ^ f i).det| = 1 := by
  rw [det_diagonal, Finset.abs_prod]; simp

/-! ## The theorem -/

/-- The determinant identity for any step relation satisfying `StepRule`.  For any finite sets `U` (upward
triangles) and `D` (downward triangles), any orderings `b`, `c` of `D` and `U` and any
orderings `a`, `e` of the vertex sets `A` and `E`: the bi-adjacency matrix `Z(T)` (rows `D`,
columns `U`) and the matrix `N_L(T)` of lattice path counts in `L(T)` from `A` to `E` have
determinants of the same absolute value.  (Orderings exist exactly when `T` is balanced; see
`balanced_card`.) -/
theorem main (hst : StepRule U D st) {m n : ℕ} (a : Fin m ≃ ↥(Aset U D)) (e : Fin m ≃ ↥(Eset U D))
    (b : Fin n ≃ ↥D) (c : Fin n ≃ ↥U) :
    |(Matrix.of fun i j => Zent (b i) (c j)).det|
      = |(Matrix.of fun i j => (pathsL U D st (a i) (e j) : ℤ)).det| := by
  classical
  let p : ι U D → Prop := fun i => (i : Lab) ∈ Aset U D
  let q : ι U D → Prop := fun i => (i : Lab) ∈ Eset U D
  let fa : Fin m ≃ {i // p i} := a.trans (subEquiv U D (Aset_sub U D))
  let fe : Fin m ≃ {i // q i} := e.trans (subEquiv U D (Eset_sub U D))
  let ga : Fin n ≃ {i // ¬ p i} := ((b.trans (dEquiv D)).trans (subEquiv U D (upD_sub U D))).trans
    (Equiv.subtypeEquivRight (notA_iff U D))
  let ge : Fin n ≃ {i // ¬ q i} := (c.trans (subEquiv U D (U_sub U D))).trans
    (Equiv.subtypeEquivRight (notE_iff U D))
  have J := jacobi (1 - S U D st) (Pm U D st) (M_mul_P U D st hst) p q fa fe ga ge
  have hL : (Matrix.of fun k k' => Pm U D st (fa k) (fe k'))
      = Matrix.of fun i j => (pathsL U D st (a i) (e j) : ℤ) := rfl
  have hR : (Matrix.of fun l l' => (1 - S U D st) (ge l) (ga l'))
      = Matrix.diagonal (fun l => (-1 : ℤ) ^ (c l : Lab).2.2) *
          (Matrix.of fun i j => Zent (b i) (c j)).transpose *
          Matrix.diagonal (fun l => (-1 : ℤ) ^ ((b l : Lab).2.2 + 1)) := by
    ext l l'
    rw [mul_diagonal, diagonal_mul]
    simp only [of_apply, transpose_apply, S]
    have e1 : ((ge l : ι U D) : Lab) = c l := rfl
    have e2 : ((ga l' : ι U D) : Lab) = ez (b l') := rfl
    rw [← entry U D st hst (c l).2 (b l').2, ← e1, ← e2]
    by_cases h : (ge l : ι U D) = ga l'
    · simp [h]
    · have : ((ge l : ι U D) : Lab) ≠ ga l' := fun e => h (Subtype.ext e)
      simp [h, this]
  rw [hL, hR, det_mul, det_mul, abs_mul, abs_mul, abs_det_diag, abs_det_diag, det_transpose] at J
  simpa using J.symm

/-- **Cook–Nagel, Question 12.1, with the paper's lattice paths in `L(T)`** (sequences of
vertices of `L(T)` with East/Southeast steps).  For any finite sets `U` (upward triangles) and
`D` (downward triangles) of a region `T`, any orderings `b`, `c` of `D` and `U`, and any orderings
`a`, `e` of `A` and `E`: `|det Z(T)| = |det N_L(T)|`, where `Z(T)` has rows `D` and columns `U`,
and `N_L(T)(i, j)` counts the lattice paths in `L(T)` from `A_i` to `E_j`. -/
theorem question_12_1 {m n : ℕ} (a : Fin m ≃ ↥(Aset U D)) (e : Fin m ≃ ↥(Eset U D))
    (b : Fin n ≃ ↥D) (c : Fin n ≃ ↥U) :
    |(Matrix.of fun i j => Zent (b i) (c j)).det|
      = |(Matrix.of fun i j => (pathsL U D (stepV U D) (a i) (e j) : ℤ)).det| :=
  main U D (stepV U D) (stepV_rule U D) a e b c

/-- The same with paths whose steps cross lozenges of `T` (the paths of the tiling bijection). -/
theorem question_12_1_lozenge {m n : ℕ} (a : Fin m ≃ ↥(Aset U D)) (e : Fin m ≃ ↥(Eset U D))
    (b : Fin n ≃ ↥D) (c : Fin n ≃ ↥U) :
    |(Matrix.of fun i j => Zent (b i) (c j)).det|
      = |(Matrix.of fun i j => (pathsL U D (stepL U D) (a i) (e j) : ℤ)).det| :=
  main U D (stepL U D) (stepL_rule U D) a e b c

/-- A region is balanced (`|U| = |D|`) iff `|A| = |E|`, so the orderings above exist. -/
theorem balanced_card : (Aset U D).card = (Eset U D).card ↔ U.card = D.card := by
  have h1 := Finset.card_sdiff_add_card_inter U (upD D)
  have h2 := Finset.card_sdiff_add_card_inter (upD D) U
  have h3 : (upD D).card = D.card := Finset.card_image_of_injective _ ez_injective
  rw [Finset.inter_comm] at h2
  simp only [Aset, Eset]; omega

end LozengeDet
