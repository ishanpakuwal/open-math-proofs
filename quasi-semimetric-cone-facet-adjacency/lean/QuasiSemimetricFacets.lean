import Mathlib

section part_QL1

/-! # Quasi-semimetric cone QMET and oriented multicut cone OMCUT: definitions -/

open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QM

/-- Facet-defining inequalities: oriented triangle `OT i j k : d_ik + d_kj - d_ij ≥ 0`
and non-negativity `NN x y : d_xy ≥ 0`. -/
inductive Fac (β : Type*) where
  | OT : β → β → β → Fac β
  | NN : β → β → Fac β
  deriving DecidableEq

namespace Fac
variable {β γ : Type*}
def map (e : β → γ) : Fac β → Fac γ
  | OT i j k => OT (e i) (e j) (e k)
  | NN x y => NN (e x) (e y)
def pts : Fac β → List β
  | OT i j k => [i, j, k]
  | NN x y => [x, y]
/-- the points of the inequality are distinct -/
def Valid (F : Fac β) : Prop := F.pts.Nodup
/-- the linear form as a list of (coefficient, coordinate) -/
def terms : Fac β → List (ℤ × β × β)
  | OT i j k => [(1, i, k), (1, k, j), (-1, i, j)]
  | NN x y => [(1, x, y)]
end Fac

/-- coefficient of the inequality `F` at the coordinate `(a,b)` -/
def coefAt {β : Type*} [DecidableEq β] (F : Fac β) (a b : β) : ℤ :=
  (F.terms.map fun t => if t.2.1 = a ∧ t.2.2 = b then t.1 else 0).sum

/-- Two inequalities conflict if some coordinate has coefficients of opposite signs. -/
def Conflict {β : Type*} [DecidableEq β] (F G : Fac β) : Prop :=
  ∃ a b, a ≠ b ∧ coefAt F a b * coefAt G a b < 0

/-- `NN_ab` and `NN_bc` (where `c = a` is allowed), in either order. -/
def NNChain {β : Type*} (F G : Fac β) : Prop :=
  (∃ a b c, F = Fac.NN a b ∧ G = Fac.NN b c) ∨ (∃ a b c, G = Fac.NN a b ∧ F = Fac.NN b c)

/-- The adjacency rule of Deza–Dutour–Panteleeva, Conjecture 1 (i), (ii) together with
their Theorem 6. -/
def Rule {β : Type*} [DecidableEq β] (F G : Fac β) : Prop := ¬ Conflict F G ∧ ¬ NNChain F G

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- coordinates: ordered pairs of distinct points -/
abbrev Off (α : Type*) := {p : α × α // p.1 ≠ p.2}
/-- the ambient space `ℝ^{n(n-1)}` -/
abbrev V (α : Type*) := Off α → ℝ

/-- the coordinate `d_xy` (zero on the diagonal, never used there) -/
noncomputable def dvL (x y : α) : V α →ₗ[ℝ] ℝ :=
  if h : x = y then 0 else LinearMap.proj (R := ℝ) (φ := fun _ : Off α => ℝ) ⟨(x, y), h⟩

/-- the linear form of an inequality -/
noncomputable def evalL : Fac α → V α →ₗ[ℝ] ℝ
  | Fac.OT i j k => dvL i k + dvL k j - dvL i j
  | Fac.NN x y => dvL x y

/-- the cone of quasi-semimetrics -/
def QMET (α : Type*) [Fintype α] [DecidableEq α] : Set (V α) :=
  {d | ∀ F : Fac α, F.Valid → 0 ≤ evalL F d}

/-- the oriented multicut of an ordered partition given by block values `c`
(`x` lies in an earlier block than `y` iff `c x < c y`) -/
def mc (c : α → ℕ) : V α := fun u => if c u.1.1 < c u.1.2 then 1 else 0

/-- the cone of oriented multicuts -/
noncomputable def OMCUT (α : Type*) [Fintype α] [DecidableEq α] : PointedCone ℝ (V α) :=
  Submodule.span {c : ℝ // 0 ≤ c} (Set.range (mc (α := α)))

/-- faces cut out by a list of inequalities -/
def faceQ (T : List (Fac α)) : Set (V α) := {d | d ∈ QMET α ∧ ∀ F ∈ T, evalL F d = 0}
def faceO (T : List (Fac α)) : Set (V α) := {d | d ∈ OMCUT α ∧ ∀ F ∈ T, evalL F d = 0}

/-- the common kernel -/
def Kr (T : List (Fac α)) : Submodule ℝ (V α) where
  carrier := {d | ∀ F ∈ T, evalL F d = 0}
  add_mem' := by intro a b ha hb F hF; simp [ha F hF, hb F hF]
  zero_mem' := by intro F _; simp
  smul_mem' := by intro c a ha F hF; simp [ha F hF]

/-- span of the multicuts lying on all of `T` -/
noncomputable def Wm (T : List (Fac α)) : Submodule ℝ (V α) :=
  Submodule.span ℝ {v | ∃ c, v = mc c ∧ ∀ F ∈ T, evalL F (mc c) = 0}

lemma dvL_apply (x y : α) (d : V α) (h : x ≠ y) : dvL x y d = d ⟨(x, y), h⟩ := by
  simp [dvL, h]

lemma dvL_mc (c : α → ℕ) (x y : α) (h : x ≠ y) :
    dvL x y (mc c) = if c x < c y then 1 else 0 := by
  rw [dvL_apply _ _ _ h]; rfl

/-- multicuts are quasi-semimetrics -/
lemma mc_mem_QMET (c : α → ℕ) : mc c ∈ QMET α := by
  intro F hF
  cases F with
  | OT i j k =>
    simp only [Fac.Valid, Fac.pts, List.nodup_cons, List.mem_cons, List.mem_singleton,
      not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hF
    obtain ⟨⟨hij, hik⟩, hjk⟩ := hF
    simp only [evalL, LinearMap.sub_apply, LinearMap.add_apply]
    rw [dvL_mc _ _ _ hik, dvL_mc _ _ _ (fun h => hjk (h.symm)), dvL_mc _ _ _ hij]
    split_ifs <;> (try norm_num) <;> omega
  | NN x y =>
    simp only [Fac.Valid, Fac.pts, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hF
    simp only [evalL]; rw [dvL_mc _ _ _ hF]; split_ifs <;> norm_num

lemma QMET_cone_mem {d : V α} (hd : d ∈ OMCUT α) : d ∈ QMET α := by
  unfold OMCUT at hd
  induction hd using Submodule.span_induction with
  | mem x hx => obtain ⟨c, rfl⟩ := hx; exact mc_mem_QMET c
  | zero => intro F _; simp
  | add x y _ _ hx hy => intro F hF; simpa using add_nonneg (hx F hF) (hy F hF)
  | smul a x _ hx =>
    intro F hF
    have h1 : a • x = (a : ℝ) • x := rfl
    rw [h1, map_smul, smul_eq_mul]
    exact mul_nonneg a.2 (hx F hF)

lemma mc_mem_OMCUT (c : α → ℕ) : mc c ∈ OMCUT α :=
  Submodule.subset_span ⟨c, rfl⟩

lemma Wm_le_faceQ (T : List (Fac α)) : Wm T ≤ Submodule.span ℝ (faceQ T) := by
  apply Submodule.span_le.2
  rintro v ⟨c, rfl, hc⟩
  exact Submodule.subset_span ⟨mc_mem_QMET c, hc⟩

lemma Wm_le_faceO (T : List (Fac α)) : Wm T ≤ Submodule.span ℝ (faceO T) := by
  apply Submodule.span_le.2
  rintro v ⟨c, rfl, hc⟩
  exact Submodule.subset_span ⟨mc_mem_OMCUT c, hc⟩

lemma faceQ_le_Kr (T : List (Fac α)) : Submodule.span ℝ (faceQ T) ≤ Kr T :=
  Submodule.span_le.2 (fun _ hd => hd.2)

lemma faceO_le_Kr (T : List (Fac α)) : Submodule.span ℝ (faceO T) ≤ Kr T :=
  Submodule.span_le.2 (fun _ hd => hd.2)

lemma faceO_sub_faceQ (T : List (Fac α)) : faceO T ⊆ faceQ T :=
  fun _ hd => ⟨QMET_cone_mem hd.1, hd.2⟩

/-! ### Linear algebra: rank of a subspace sandwiched between `Wm T` and `Kr T` -/

/-- the unit vector of a coordinate -/
def ev (u : Off α) : V α := fun u' => if u' = u then 1 else 0

lemma finrank_le_of_inj {K : Submodule ℝ (V α)} (P : Finset (Off α))
    (inj : ∀ d ∈ K, (∀ u ∉ P, d u = 0) → d = 0) :
    finrank ℝ K ≤ Fintype.card {u : Off α // u ∉ P} := by
  let R : K →ₗ[ℝ] ({u : Off α // u ∉ P} → ℝ) :=
    { toFun := fun d u => (d : V α) u
      map_add' := by intro a b; ext; simp
      map_smul' := by intro a b; ext; simp }
  have hR : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro d hd
    have h0 : (d : V α) = 0 := inj d d.2 (fun u hu => congrFun hd ⟨u, hu⟩)
    exact Subtype.ext h0
  have := LinearMap.finrank_le_finrank_of_injective hR
  simpa using this

lemma le_finrank_of_surj {W : Submodule ℝ (V α)} (P : Finset (Off α))
    (surj : ∀ u ∉ P, ∃ w ∈ W, ∀ u' ∉ P, w u' = if u' = u then 1 else 0) :
    Fintype.card {u : Off α // u ∉ P} ≤ finrank ℝ W := by
  classical
  choose! w hwW hw using surj
  let S : ({u : Off α // u ∉ P} → ℝ) →ₗ[ℝ] W :=
    { toFun := fun g => ⟨∑ u, g u • w u.1, Submodule.sum_mem _ (fun u _ => W.smul_mem _ (hwW u.1 u.2))⟩
      map_add' := by intro a b; ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro a b; ext; simp [Finset.mul_sum, mul_smul, mul_assoc] }
  have hS : Function.Injective S := by
    intro g g' h
    funext u
    have := congrArg (fun x : W => (x : V α) u.1) h
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    rw [Finset.sum_eq_single u, Finset.sum_eq_single u] at this
    · simpa [hw u.1 u.2 u.1 u.2] using this
    all_goals first
      | (intro b _ hb; rw [hw b.1 b.2 u.1 u.2, if_neg (fun e => hb (Subtype.ext e).symm)]; simp)
      | (intro h; exact absurd (Finset.mem_univ _) h)
  have := LinearMap.finrank_le_finrank_of_injective hS
  simpa using this

lemma card_compl (P : Finset (Off α)) :
    Fintype.card {u : Off α // u ∉ P} = Fintype.card (Off α) - P.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- sandwich lemma -/
lemma finrank_sandwich (T : List (Fac α)) (X : Submodule ℝ (V α)) (P : Finset (Off α))
    (hWX : Wm T ≤ X) (hXK : X ≤ Kr T)
    (inj : ∀ d ∈ Kr T, (∀ u ∉ P, d u = 0) → d = 0)
    (surj : ∀ u ∉ P, ∃ w ∈ Wm T, ∀ u' ∉ P, w u' = if u' = u then 1 else 0) :
    finrank ℝ X = Fintype.card (Off α) - P.card := by
  rw [← card_compl]
  apply le_antisymm
  · exact (Submodule.finrank_mono hXK).trans (finrank_le_of_inj P inj)
  · exact (le_finrank_of_surj P surj).trans (Submodule.finrank_mono hWX)

lemma finrank_le_of_le_Kr (T : List (Fac α)) (X : Submodule ℝ (V α)) (P : Finset (Off α))
    (hXK : X ≤ Kr T) (inj : ∀ d ∈ Kr T, (∀ u ∉ P, d u = 0) → d = 0) :
    finrank ℝ X ≤ Fintype.card (Off α) - P.card := by
  rw [← card_compl]
  exact (Submodule.finrank_mono hXK).trans (finrank_le_of_inj P inj)

lemma card_Off : Fintype.card (Off α) = Fintype.card α * (Fintype.card α - 1) := by
  have h1 : Fintype.card (Off α) = Fintype.card (α × α) - Fintype.card {p : α × α // p.1 = p.2} := by
    rw [← Fintype.card_subtype_compl]
  have h2 : Fintype.card {p : α × α // p.1 = p.2} = Fintype.card α := by
    apply Fintype.card_congr
    exact { toFun := fun p => p.1.1, invFun := fun a => ⟨(a, a), rfl⟩,
            left_inv := by rintro ⟨⟨a, b⟩, h⟩; simp at h; subst h; rfl,
            right_inv := fun a => rfl }
  rw [h1, h2, Fintype.card_prod, Nat.mul_sub_one]

end QM

end part_QL1

section part_QL2

/-! # Patterns on `{0,…,m-1}` and their transport along an embedding into `α` -/

open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QM

/-- block value of point `x` in a multicut given as a list -/
def wget (w : List ℕ) (x : ℕ) : ℕ := w.getD x 0

/-- the integer value of an inequality on the multicut with block values `wf` -/
def evZ : Fac ℕ → (ℕ → ℕ) → ℤ
  | Fac.OT i j k, wf => (if wf i < wf k then 1 else 0) + (if wf k < wf j then 1 else 0)
      - (if wf i < wf j then 1 else 0)
  | Fac.NN x y, wf => if wf x < wf y then 1 else 0

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- an embedding of the pattern points `0,…,m-1` into `α` -/
structure Emb (α : Type*) (m : ℕ) where
  e : ℕ → α
  inj : ∀ x < m, ∀ y < m, e x = e y → x = y

namespace Emb
variable {m : ℕ} (E : Emb α m)

def Inn (a : α) : Prop := ∃ x, x < m ∧ E.e x = a
instance (a : α) : Decidable (E.Inn a) := by unfold Inn; infer_instance

noncomputable def idx (a : α) : ℕ := if h : E.Inn a then Nat.find h else 0

lemma inn_e {x : ℕ} (hx : x < m) : E.Inn (E.e x) := ⟨x, hx, rfl⟩

lemma idx_spec {a : α} (h : E.Inn a) : E.idx a < m ∧ E.e (E.idx a) = a := by
  unfold idx; rw [dif_pos h]; exact Nat.find_spec h

lemma idx_e {x : ℕ} (hx : x < m) : E.idx (E.e x) = x := by
  have := E.idx_spec (E.inn_e hx)
  exact E.inj _ this.1 _ hx this.2

/-- an inequality of the pattern, moved into `α` -/
def mapF (F : Fac ℕ) : Fac α := F.map E.e

/-- pattern points of an inequality lie in `{0,…,m-1}` and are distinct -/
def Good (m : ℕ) (F : Fac ℕ) : Prop := F.Valid ∧ ∀ x ∈ F.pts, x < m

lemma ne_of {x y : ℕ} (hx : x < m) (hy : y < m) (h : x ≠ y) : E.e x ≠ E.e y :=
  fun h' => h (E.inj x hx y hy h')

/-- transport of the value of an inequality on a multicut -/
lemma eval_mc (F : Fac ℕ) (hF : Good m F) (c : α → ℕ) (wf : ℕ → ℕ)
    (hc : ∀ x < m, ∀ y < m, (c (E.e x) < c (E.e y) ↔ wf x < wf y)) :
    evalL (E.mapF F) (mc c) = (evZ F wf : ℝ) := by
  obtain ⟨hv, hp⟩ := hF
  cases F with
  | OT i j k =>
    simp only [Fac.Valid, Fac.pts, List.nodup_cons, List.mem_cons, List.mem_singleton,
      not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hv
    obtain ⟨⟨hij, hik⟩, hjk⟩ := hv
    have hi : i < m := hp i (by simp [Fac.pts])
    have hj : j < m := hp j (by simp [Fac.pts])
    have hk : k < m := hp k (by simp [Fac.pts])
    simp only [mapF, Fac.map, evalL, LinearMap.sub_apply, LinearMap.add_apply, evZ]
    rw [dvL_mc _ _ _ (E.ne_of hi hk hik), dvL_mc _ _ _ (E.ne_of hk hj (Ne.symm hjk)),
      dvL_mc _ _ _ (E.ne_of hi hj hij)]
    simp only [hc i hi k hk, hc k hk j hj, hc i hi j hj]
    push_cast
    split_ifs <;> norm_num
  | NN x y =>
    simp only [Fac.Valid, Fac.pts, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hv
    have hx : x < m := hp x (by simp [Fac.pts])
    have hy : y < m := hp y (by simp [Fac.pts])
    simp only [mapF, Fac.map, evalL, evZ]
    rw [dvL_mc _ _ _ (E.ne_of hx hy hv)]; simp only [hc x hx y hy]
    push_cast; split_ifs <;> norm_num

/-- the pattern coordinates -/
def coordsF (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 ≠ p.2)

lemma mem_coordsF {m : ℕ} {p : ℕ × ℕ} : p ∈ coordsF m ↔ p.1 < m ∧ p.2 < m ∧ p.1 ≠ p.2 := by
  simp [coordsF, and_assoc]

lemma coefAt_OT (i j k a b : ℕ) : coefAt (Fac.OT i j k) a b =
    (if (i, k) = (a, b) then 1 else 0) + (if (k, j) = (a, b) then 1 else 0)
      + (if (i, j) = (a, b) then -1 else 0) := by
  simp [coefAt, Fac.terms, Prod.ext_iff, add_assoc]

lemma coefAt_NN (x y a b : ℕ) : coefAt (Fac.NN x y) a b = if (x, y) = (a, b) then 1 else 0 := by
  simp [coefAt, Fac.terms, Prod.ext_iff]

/-- `d` at the image of a pattern coordinate -/
noncomputable def dE (d : V α) (p : ℕ × ℕ) : ℝ := dvL (E.e p.1) (E.e p.2) d

/-- expansion of an inequality in pattern coordinates -/
lemma eval_expand (F : Fac ℕ) (hF : Good m F) (d : V α) :
    evalL (E.mapF F) d = ∑ p ∈ coordsF m, (coefAt F p.1 p.2 : ℝ) * E.dE d p := by
  obtain ⟨hv, hp⟩ := hF
  cases F with
  | OT i j k =>
    simp only [Fac.Valid, Fac.pts, List.nodup_cons, List.mem_cons, List.mem_singleton,
      not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hv
    obtain ⟨⟨hij, hik⟩, hjk⟩ := hv
    have hi : i < m := hp i (by simp [Fac.pts])
    have hj : j < m := hp j (by simp [Fac.pts])
    have hk : k < m := hp k (by simp [Fac.pts])
    simp only [coefAt_OT]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, neg_mul]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq]
    rw [if_pos (mem_coordsF.2 ⟨hi, hk, hik⟩), if_pos (mem_coordsF.2 ⟨hk, hj, Ne.symm hjk⟩),
      if_pos (mem_coordsF.2 ⟨hi, hj, hij⟩)]
    simp only [mapF, Fac.map, evalL, LinearMap.sub_apply, LinearMap.add_apply, dE]
    ring
  | NN x y =>
    simp only [Fac.Valid, Fac.pts, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hv
    have hx : x < m := hp x (by simp [Fac.pts])
    have hy : y < m := hp y (by simp [Fac.pts])
    simp only [coefAt_NN]
    push_cast
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (mem_coordsF.2 ⟨hx, hy, hv⟩)]
    simp [mapF, Fac.map, evalL, dE]

end Emb
end QM

end part_QL2

section part_QL3

/-! # Certificates for adjacent pairs, and their soundness for every `α` -/

open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QM

lemma contains_false (piv : List (ℕ×ℕ)) (q : ℕ × ℕ) : piv.contains q = false ↔ q ∉ piv := by simp

def mcZ (w : List ℕ) (x y : ℕ) : ℤ := if wget w x < wget w y then 1 else 0
def combVal (cs : List (ℤ × List ℕ)) (x y : ℕ) : ℤ := (cs.map fun p => p.1 * mcZ p.2 x y).sum
def blkVal (cs : List (ℤ × List ℕ × ℕ)) (x : ℕ) : ℤ :=
  (cs.map fun p => p.1 * if wget p.2.1 x = p.2.2 then 1 else 0).sum

/-- a multicut on the pattern face, with small block values -/
def OnFace (T : List (Fac ℕ)) (w : List ℕ) : Prop :=
  (∀ F ∈ T, evZ F (wget w) = 0) ∧ ∀ v ∈ w, v < 100

def pivOK : List (Fac ℕ) → List (ℕ × ℕ) → Prop
  | [F], [p] => coefAt F p.1 p.2 ≠ 0
  | [F, G], [p, q] => coefAt F p.1 p.2 * coefAt G q.1 q.2 - coefAt F q.1 q.2 * coefAt G p.1 p.2 ≠ 0
  | [F, G, H], [p, q, r] =>
      coefAt F p.1 p.2 * (coefAt G q.1 q.2 * coefAt H r.1 r.2 - coefAt G r.1 r.2 * coefAt H q.1 q.2)
      - coefAt F q.1 q.2 * (coefAt G p.1 p.2 * coefAt H r.1 r.2 - coefAt G r.1 r.2 * coefAt H p.1 p.2)
      + coefAt F r.1 r.2 * (coefAt G p.1 p.2 * coefAt H q.1 q.2 - coefAt G q.1 q.2 * coefAt H p.1 p.2) ≠ 0
  | _, _ => False

instance (T : List (Fac ℕ)) (piv : List (ℕ × ℕ)) : Decidable (pivOK T piv) := by
  unfold pivOK; split <;> infer_instance

/-- certificate data for a pattern -/
structure PatCert where
  m : ℕ
  T : List (Fac ℕ)
  piv : List (ℕ × ℕ)
  span : List ((ℕ × ℕ) × List (ℤ × List ℕ))
  blk : List (ℕ × List (ℤ × List ℕ × ℕ))

def PivBasic (m : ℕ) (T : List (Fac ℕ)) (piv : List (ℕ × ℕ)) : Prop :=
  (∀ F ∈ T, Emb.Good m F) ∧ piv.Nodup ∧ (∀ q ∈ piv, q.1 < m ∧ q.2 < m ∧ q.1 ≠ q.2) ∧
    pivOK T piv

instance (m T piv) : Decidable (PivBasic m T piv) := by unfold PivBasic Emb.Good Fac.Valid; infer_instance

def PatOK (P : PatCert) : Prop :=
  PivBasic P.m P.T P.piv ∧ P.piv.length = P.T.length ∧
  (∀ x < P.m, ∀ y < P.m, x ≠ y → P.piv.contains (x, y) = false → ∃ s ∈ P.span, s.1 = (x, y) ∧
      (∀ p ∈ s.2, OnFace P.T p.2) ∧
      ∀ x' < P.m, ∀ y' < P.m, x' ≠ y' → P.piv.contains (x', y') = false →
        combVal s.2 x' y' = if x' = x ∧ y' = y then 1 else 0) ∧
  (∀ a < P.m, ∃ b ∈ P.blk, b.1 = a ∧ (∀ p ∈ b.2, OnFace P.T p.2.1 ∧ p.2.2 < 100) ∧
      ∀ x < P.m, blkVal b.2 x = if x = a then 1 else 0)

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
instance (P : PatCert) : Decidable (PatOK P) := by
  unfold PatOK OnFace; infer_instance

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma list_sum_apply {ι : Type*} (l : List ι) (f : ι → V α) (u : Off α) :
    (l.map f).sum u = (l.map fun i => f i u).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma cast_sum {ι : Type*} (l : List ι) (c : ι → ℤ) (g : ι → ℤ) :
    ((l.map fun i => (c i : ℝ) * (g i : ℝ)).sum) = (((l.map fun i => c i * g i).sum : ℤ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma wget_lt {w : List ℕ} (hw : ∀ v ∈ w, v < 100) (x : ℕ) : wget w x < 100 := by
  unfold wget
  rcases Nat.lt_or_ge x w.length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact hw _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; norm_num

lemma evZ_const (F : Fac ℕ) : evZ F (fun _ => 0) = 0 := by
  cases F <;> simp [evZ]

namespace Emb
variable {m : ℕ} (E : Emb α m)

/-- the pivot coordinates in `α` -/
def Pα (piv : List (ℕ × ℕ)) : Finset (Off α) :=
  Finset.univ.filter (fun u => ∃ q ∈ piv, E.e q.1 = u.1.1 ∧ E.e q.2 = u.1.2)

lemma card_Pα (piv : List (ℕ × ℕ)) (hn : piv.Nodup)
    (hq : ∀ q ∈ piv, q.1 < m ∧ q.2 < m ∧ q.1 ≠ q.2) : (E.Pα piv).card = piv.length := by
  rw [← List.toFinset_card_of_nodup hn]
  refine Finset.card_bij' (fun u _ => (E.idx u.1.1, E.idx u.1.2))
    (fun q hq' => ⟨(E.e q.1, E.e q.2), E.ne_of (hq q (List.mem_toFinset.1 hq')).1
      (hq q (List.mem_toFinset.1 hq')).2.1 (hq q (List.mem_toFinset.1 hq')).2.2⟩) ?hi ?hj ?li ?ri
  case hi =>
    intro u hu
    simp only [Pα, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨q, hq1, h1, h2⟩ := hu
    have := hq q hq1
    have e1 : E.idx u.1.1 = q.1 := by rw [← h1, E.idx_e this.1]
    have e2 : E.idx u.1.2 = q.2 := by rw [← h2, E.idx_e this.2.1]
    rw [List.mem_toFinset, e1, e2]; exact hq1
  case hj =>
    intro q hq'
    simp only [Pα, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨q, List.mem_toFinset.1 hq', rfl, rfl⟩
  case li =>
    intro u hu
    simp only [Pα, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨q, hq1, h1, h2⟩ := hu
    have := hq q hq1
    have e1 : E.idx u.1.1 = q.1 := by rw [← h1, E.idx_e this.1]
    have e2 : E.idx u.1.2 = q.2 := by rw [← h2, E.idx_e this.2.1]
    apply Subtype.ext
    simp only [e1, e2, h1, h2]
  case ri =>
    intro q hq'
    have := hq q (List.mem_toFinset.1 hq')
    simp [E.idx_e this.1, E.idx_e this.2.1]

lemma dE_eq (d : V α) {p : ℕ × ℕ} (hp : p.1 < m ∧ p.2 < m ∧ p.1 ≠ p.2) :
    E.dE d p = d ⟨(E.e p.1, E.e p.2), E.ne_of hp.1 hp.2.1 hp.2.2⟩ := by
  unfold dE; rw [dvL_apply]

lemma pivot_sum (F : Fac ℕ) (hF : Good m F) (piv : List (ℕ × ℕ))
    (hq : ∀ q ∈ piv, q.1 < m ∧ q.2 < m ∧ q.1 ≠ q.2)
    (d : V α) (hd : ∀ u ∉ E.Pα piv, d u = 0) :
    evalL (E.mapF F) d = ∑ p ∈ piv.toFinset, (coefAt F p.1 p.2 : ℝ) * E.dE d p := by
  rw [E.eval_expand F hF]
  symm
  apply Finset.sum_subset
  · intro p hp; exact mem_coordsF.2 (hq p (List.mem_toFinset.1 hp))
  · intro p hp hnp
    have hp' := mem_coordsF.1 hp
    rw [E.dE_eq d hp', hd, mul_zero]
    simp only [Pα, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro q hq1 h1 h2
    have := hq q hq1
    apply hnp; rw [List.mem_toFinset]
    have e1 := E.inj _ this.1 _ hp'.1 h1
    have e2 := E.inj _ this.2.1 _ hp'.2.1 h2
    rw [← Prod.mk.eta (p := p), ← e1, ← e2]; exact hq1

/-- injectivity on the pivots -/
lemma pivot_inj (T : List (Fac ℕ)) (piv : List (ℕ × ℕ)) (hB : PivBasic m T piv)
    (d : V α) (hK : ∀ F ∈ T, evalL (E.mapF F) d = 0) (hd : ∀ u ∉ E.Pα piv, d u = 0) :
    d = 0 := by
  obtain ⟨hG, hn, hq, hpiv⟩ := hB
  have hsum : ∀ F ∈ T, ∑ p ∈ piv.toFinset, (coefAt F p.1 p.2 : ℝ) * E.dE d p = 0 := by
    intro F hF; rw [← E.pivot_sum F (hG F hF) piv hq d hd]; exact hK F hF
  have hz : ∀ q ∈ piv, E.dE d q = 0 := by
    match T, piv, hpiv with
    | [F], [p], h =>
      have e1 := hsum F (by simp); simp at e1
      have h' : (coefAt F p.1 p.2 : ℝ) ≠ 0 := by exact_mod_cast h
      intro q hq'; simp at hq'; subst hq'
      rcases e1 with e1 | e1
      · exact absurd (by exact_mod_cast e1) h'
      · exact e1
    | [F, G], [p, q], h =>
      have hpq : p ≠ q := by simpa using hn
      have e1 := hsum F (by simp); have e2 := hsum G (by simp)
      simp [Finset.sum_insert, hpq] at e1 e2
      have h' : ((coefAt F p.1 p.2 * coefAt G q.1 q.2 - coefAt F q.1 q.2 * coefAt G p.1 p.2 : ℤ) : ℝ) ≠ 0 := by
        exact_mod_cast h
      push_cast at h'
      intro r hr; simp at hr
      rcases hr with rfl | rfl
      · apply (mul_eq_zero.1 _).resolve_left h'
        linear_combination (coefAt G q.1 q.2 : ℝ) * e1 - (coefAt F q.1 q.2 : ℝ) * e2
      · apply (mul_eq_zero.1 _).resolve_left h'
        linear_combination (coefAt F p.1 p.2 : ℝ) * e2 - (coefAt G p.1 p.2 : ℝ) * e1
    | [F, G, H], [p, q, r], h =>
      have hpq : p ≠ q ∧ p ≠ r ∧ q ≠ r := by simp at hn; tauto
      have e1 := hsum F (by simp); have e2 := hsum G (by simp); have e3 := hsum H (by simp)
      simp [Finset.sum_insert, hpq.1, hpq.2.1, hpq.2.2] at e1 e2 e3
      set a1 := (coefAt F p.1 p.2 : ℝ); set a2 := (coefAt F q.1 q.2 : ℝ); set a3 := (coefAt F r.1 r.2 : ℝ)
      set b1 := (coefAt G p.1 p.2 : ℝ); set b2 := (coefAt G q.1 q.2 : ℝ); set b3 := (coefAt G r.1 r.2 : ℝ)
      set c1 := (coefAt H p.1 p.2 : ℝ); set c2 := (coefAt H q.1 q.2 : ℝ); set c3 := (coefAt H r.1 r.2 : ℝ)
      have h' : a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1) ≠ 0 := by
        simp only [a1, a2, a3, b1, b2, b3, c1, c2, c3]; exact_mod_cast h
      set D := a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)
      intro s hs; simp at hs
      rcases hs with rfl | rfl | rfl
      · apply (mul_eq_zero.1 _).resolve_left h'
        linear_combination (b2 * c3 - b3 * c2) * e1 - (a2 * c3 - a3 * c2) * e2 + (a2 * b3 - a3 * b2) * e3
      · apply (mul_eq_zero.1 _).resolve_left h'
        linear_combination -(b1 * c3 - b3 * c1) * e1 + (a1 * c3 - a3 * c1) * e2 - (a1 * b3 - a3 * b1) * e3
      · apply (mul_eq_zero.1 _).resolve_left h'
        linear_combination (b1 * c2 - b2 * c1) * e1 - (a1 * c2 - a2 * c1) * e2 + (a1 * b2 - a2 * b1) * e3
  funext u
  by_cases hu : u ∈ E.Pα piv
  · simp only [Pα, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨q, hq1, h1, h2⟩ := hu
    have := hz q hq1
    rw [E.dE_eq d (hq q hq1)] at this
    have hu' : u = ⟨(E.e q.1, E.e q.2), E.ne_of (hq q hq1).1 (hq q hq1).2.1 (hq q hq1).2.2⟩ := by
      apply Subtype.ext; simp [h1, h2]
    rw [hu', this]; rfl
  · exact hd u hu

end Emb
end QM

end part_QL3

section part_QL4

/-! # Lifting: every coordinate touching a point outside the pattern is in the span -/

open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QM

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma blk_cast (l : List (ℤ × List ℕ × ℕ)) (x : ℕ) :
    (l.map fun p => (p.1 : ℝ) * if wget p.2.1 x = p.2.2 then 1 else 0).sum = (blkVal l x : ℝ) := by
  induction l with
  | nil => simp [blkVal]
  | cons a l ih =>
    simp only [blkVal, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; split_ifs <;> simp

lemma comb_cast (l : List (ℤ × List ℕ)) (x y : ℕ) :
    (l.map fun p => (p.1 : ℝ) * if wget p.2 x < wget p.2 y then 1 else 0).sum
      = (combVal l x y : ℝ) := by
  induction l with
  | nil => simp [combVal]
  | cons a l ih =>
    simp only [combVal, mcZ, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; split_ifs <;> simp

namespace Emb
variable {m : ℕ} (E : Emb α m)

/-- block values: pattern points by `w` (doubled, shifted), one outside point `b` at `vb`,
the rest last -/
noncomputable def cB (w : List ℕ) (b : α) (vb : ℕ) (t : α) : ℕ :=
  if E.Inn t then 2 * wget w (E.idx t) + 2 else if t = b then vb else 1000

lemma cB_e (w : List ℕ) (b : α) (vb : ℕ) {x : ℕ} (hx : x < m) :
    E.cB w b vb (E.e x) = 2 * wget w x + 2 := by
  simp [cB, E.inn_e hx, E.idx_e hx]

lemma cB_compat (w : List ℕ) (b : α) (vb : ℕ) :
    ∀ x < m, ∀ y < m, (E.cB w b vb (E.e x) < E.cB w b vb (E.e y) ↔ wget w x < wget w y) := by
  intro x hx y hy; rw [E.cB_e w b vb hx, E.cB_e w b vb hy]; omega

lemma diff1 (w : List ℕ) (hw : ∀ v ∈ w, v < 100) (b : α) (hb : ¬ E.Inn b) (s : ℕ) (hs : s < 100)
    (u : Off α) :
    (mc (E.cB w b (2 * s + 3)) - mc (E.cB w b (2 * s + 2))) u =
      if u.1.2 = b ∧ E.Inn u.1.1 ∧ wget w (E.idx u.1.1) = s then 1 else 0 := by
  obtain ⟨⟨p, q⟩, hpq⟩ := u
  simp only [Pi.sub_apply, mc, cB]
  have h1 := wget_lt hw (E.idx p)
  have h2 := wget_lt hw (E.idx q)
  by_cases hq : q = b
  · subst hq
    have hp : p ≠ q := hpq
    by_cases hip : E.Inn p
    · simp only [hip, hb, if_true, if_false, true_and]
      split_ifs <;> (try norm_num) <;> (try omega)
    · simp only [hip, hb, hp, if_false, false_and, and_false]
      split_ifs <;> (try norm_num) <;> (try omega)
  · by_cases hp : p = b
    · subst hp
      simp only [hb, if_false, if_true, hq, false_and]
      split_ifs <;> (try norm_num) <;> (try omega)
    · simp only [hp, hq, if_false, false_and]
      split_ifs <;> (try norm_num) <;> (try omega)

lemma diff2 (w : List ℕ) (hw : ∀ v ∈ w, v < 100) (a : α) (ha : ¬ E.Inn a) (s : ℕ) (hs : s < 100)
    (u : Off α) :
    (mc (E.cB w a (2 * s + 1)) - mc (E.cB w a (2 * s + 2))) u =
      if u.1.1 = a ∧ E.Inn u.1.2 ∧ wget w (E.idx u.1.2) = s then 1 else 0 := by
  obtain ⟨⟨p, q⟩, hpq⟩ := u
  simp only [Pi.sub_apply, mc, cB]
  have h1 := wget_lt hw (E.idx p)
  have h2 := wget_lt hw (E.idx q)
  by_cases hp : p = a
  · subst hp
    have hq : q ≠ p := fun h => hpq h.symm
    by_cases hiq : E.Inn q
    · simp only [hiq, ha, if_true, if_false, true_and]
      split_ifs <;> (try norm_num) <;> (try omega)
    · simp only [hiq, ha, hq, if_false, false_and, and_false]
      split_ifs <;> (try norm_num) <;> (try omega)
  · by_cases hq : q = a
    · subst hq
      simp only [ha, if_false, if_true, hp, false_and]
      split_ifs <;> (try norm_num) <;> (try omega)
    · simp only [hp, hq, if_false, false_and]
      split_ifs <;> (try norm_num) <;> (try omega)

/-- block values for two outside points -/
noncomputable def cC (a b : α) (vb : ℕ) (t : α) : ℕ :=
  if E.Inn t then 0 else if t = a then 2 else if t = b then vb else 1000

lemma diff3 (a b : α) (ha : ¬ E.Inn a) (hb : ¬ E.Inn b) (hab : a ≠ b) (u : Off α) :
    (mc (E.cC a b 3) - mc (E.cC a b 2)) u = if u.1 = (a, b) then 1 else 0 := by
  obtain ⟨⟨p, q⟩, hpq⟩ := u
  simp only [Pi.sub_apply, mc, cC, Prod.mk.injEq]
  have hba : b ≠ a := fun h => hab h.symm
  by_cases hp : p = a <;> by_cases hq : q = b
  · subst hp; subst hq; simp [ha, hb, hab, hba]
  · subst hp
    by_cases hq' : q = p
    · exact absurd hq'.symm hpq
    · by_cases hiq : E.Inn q <;> simp [ha, hab, hiq, hq, hq']
  · subst hq
    by_cases hp' : p = q
    · exact absurd hp' hpq
    · by_cases hip : E.Inn p <;> simp [hb, hba, hip, hp, hp'] <;> split_ifs <;> norm_num
  · simp only [hp, hq, and_false, if_false, false_and]
    split_ifs <;> (try norm_num) <;> (try omega)

lemma cC_compat (a b : α) (vb : ℕ) :
    ∀ x < m, ∀ y < m, (E.cC a b vb (E.e x) < E.cC a b vb (E.e y) ↔ (fun _ => 0) x < (fun _ : ℕ => 0) y) := by
  intro x hx y hy; simp [cC, E.inn_e hx, E.inn_e hy]

/-- the inequalities of the pattern, moved into `α` -/
def TT (T : List (Fac ℕ)) : List (Fac α) := T.map E.mapF

lemma mc_mem_Wm (T : List (Fac ℕ)) (hT : ∀ F ∈ T, Good m F) (c : α → ℕ) (wf : ℕ → ℕ)
    (hc : ∀ x < m, ∀ y < m, (c (E.e x) < c (E.e y) ↔ wf x < wf y))
    (hz : ∀ F ∈ T, evZ F wf = 0) : mc c ∈ Wm (E.TT T) := by
  apply Submodule.subset_span
  refine ⟨c, rfl, ?_⟩
  intro F hF
  simp only [TT, List.mem_map] at hF
  obtain ⟨F₀, hF₀, rfl⟩ := hF
  rw [E.eval_mc F₀ (hT F₀ hF₀) c wf hc, hz F₀ hF₀]; simp

/-- every unit vector of a coordinate touching a point outside the pattern is in the span -/
lemma outer_mem (P : PatCert) (hP : PatOK P) (E : Emb α P.m) (u : Off α)
    (hu : ¬ E.Inn u.1.1 ∨ ¬ E.Inn u.1.2) : ev u ∈ Wm (E.TT P.T) := by
  obtain ⟨⟨hG, -, -, -⟩, -, -, hblk⟩ := hP
  obtain ⟨⟨a, b⟩, hab⟩ := u
  simp only at hu hab
  by_cases ha : E.Inn a <;> by_cases hb : E.Inn b
  · exfalso; tauto
  · -- (a, b), `a` in the pattern, `b` outside
    obtain ⟨x0lt, hx0⟩ := E.idx_spec ha
    obtain ⟨bb, hbb, hb1, hbf, hbv⟩ := hblk (E.idx a) x0lt
    have key : ev ⟨(a, b), hab⟩ = (bb.2.map fun p => (p.1 : ℝ) •
        (mc (E.cB p.2.1 b (2 * p.2.2 + 3)) - mc (E.cB p.2.1 b (2 * p.2.2 + 2)))).sum := by
      funext u'
      rw [list_sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have : ∀ p ∈ bb.2, (p.1 : ℝ) * (mc (E.cB p.2.1 b (2 * p.2.2 + 3)) - mc (E.cB p.2.1 b (2 * p.2.2 + 2))) u'
          = (p.1 : ℝ) * if u'.1.2 = b ∧ E.Inn u'.1.1 ∧ wget p.2.1 (E.idx u'.1.1) = p.2.2 then 1 else 0 := by
        intro p hp
        rw [E.diff1 p.2.1 (hbf p hp).1.2 b hb p.2.2 (hbf p hp).2 u']
      rw [List.map_congr_left this]
      by_cases hc : u'.1.2 = b ∧ E.Inn u'.1.1
      · simp only [hc, true_and]
        rw [blk_cast, hbv _ (E.idx_spec hc.2).1]
        simp only [ev]
        by_cases hx : E.idx u'.1.1 = E.idx a
        · have : u'.1.1 = a := by rw [← (E.idx_spec hc.2).2, hx, hx0]
          rw [if_pos hx, if_pos (Subtype.ext (Prod.ext this hc.1))]; simp
        · rw [if_neg hx, if_neg (fun h => hx (by rw [h]))]; simp
      · have : ∀ p ∈ bb.2, (p.1 : ℝ) * (if u'.1.2 = b ∧ E.Inn u'.1.1 ∧ wget p.2.1 (E.idx u'.1.1) = p.2.2 then 1 else 0) = 0 := by
          intro p _; rw [if_neg (by tauto)]; simp
        rw [List.map_congr_left this]
        simp only [ev, List.map_const', List.sum_replicate, smul_zero]
        rw [if_neg]; intro h; apply hc; rw [h]; exact ⟨rfl, ha⟩
    rw [key]
    apply list_sum_mem
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    apply Submodule.smul_mem
    apply Submodule.sub_mem
    · exact E.mc_mem_Wm P.T hG _ (wget p.2.1) (E.cB_compat _ _ _) (hbf p hp).1.1
    · exact E.mc_mem_Wm P.T hG _ (wget p.2.1) (E.cB_compat _ _ _) (hbf p hp).1.1
  · -- (a, b), `a` outside, `b` in the pattern
    obtain ⟨x0lt, hx0⟩ := E.idx_spec hb
    obtain ⟨bb, hbb, hb1, hbf, hbv⟩ := hblk (E.idx b) x0lt
    have key : ev ⟨(a, b), hab⟩ = (bb.2.map fun p => (p.1 : ℝ) •
        (mc (E.cB p.2.1 a (2 * p.2.2 + 1)) - mc (E.cB p.2.1 a (2 * p.2.2 + 2)))).sum := by
      funext u'
      rw [list_sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have : ∀ p ∈ bb.2, (p.1 : ℝ) * (mc (E.cB p.2.1 a (2 * p.2.2 + 1)) - mc (E.cB p.2.1 a (2 * p.2.2 + 2))) u'
          = (p.1 : ℝ) * if u'.1.1 = a ∧ E.Inn u'.1.2 ∧ wget p.2.1 (E.idx u'.1.2) = p.2.2 then 1 else 0 := by
        intro p hp
        rw [E.diff2 p.2.1 (hbf p hp).1.2 a ha p.2.2 (hbf p hp).2 u']
      rw [List.map_congr_left this]
      by_cases hc : u'.1.1 = a ∧ E.Inn u'.1.2
      · simp only [hc, true_and]
        rw [blk_cast, hbv _ (E.idx_spec hc.2).1]
        simp only [ev]
        by_cases hx : E.idx u'.1.2 = E.idx b
        · have : u'.1.2 = b := by rw [← (E.idx_spec hc.2).2, hx, hx0]
          rw [if_pos hx, if_pos (Subtype.ext (Prod.ext hc.1 this))]; simp
        · rw [if_neg hx, if_neg (fun h => hx (by rw [h]))]; simp
      · have : ∀ p ∈ bb.2, (p.1 : ℝ) * (if u'.1.1 = a ∧ E.Inn u'.1.2 ∧ wget p.2.1 (E.idx u'.1.2) = p.2.2 then 1 else 0) = 0 := by
          intro p _; rw [if_neg (by tauto)]; simp
        rw [List.map_congr_left this]
        simp only [ev, List.map_const', List.sum_replicate, smul_zero]
        rw [if_neg]; intro h; apply hc; rw [h]; exact ⟨rfl, hb⟩
    rw [key]
    apply list_sum_mem
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    apply Submodule.smul_mem
    apply Submodule.sub_mem
    · exact E.mc_mem_Wm P.T hG _ (wget p.2.1) (E.cB_compat _ _ _) (hbf p hp).1.1
    · exact E.mc_mem_Wm P.T hG _ (wget p.2.1) (E.cB_compat _ _ _) (hbf p hp).1.1
  · -- both outside
    have key : ev ⟨(a, b), hab⟩ = mc (E.cC a b 3) - mc (E.cC a b 2) := by
      funext u'; rw [E.diff3 a b ha hb hab u']; simp only [ev]
      congr 1; apply propext; exact ⟨fun h => by rw [h], fun h => Subtype.ext h⟩
    rw [key]
    apply Submodule.sub_mem
    · exact E.mc_mem_Wm P.T hG _ _ (E.cC_compat _ _ _) (fun F _ => evZ_const F)
    · exact E.mc_mem_Wm P.T hG _ _ (E.cC_compat _ _ _) (fun F _ => evZ_const F)

end Emb
end QM

end part_QL4

section part_QL5

/-! # Soundness: adjacent patterns (rank) and non-adjacent patterns (third equation) -/

open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QM

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace Emb
variable {m : ℕ}

/-- pattern multicut lifted to `α`, outside points last -/
noncomputable def liftI (E : Emb α m) (w : List ℕ) (t : α) : ℕ :=
  if E.Inn t then wget w (E.idx t) else 1000

lemma liftI_compat (E : Emb α m) (w : List ℕ) :
    ∀ x < m, ∀ y < m, (E.liftI w (E.e x) < E.liftI w (E.e y) ↔ wget w x < wget w y) := by
  intro x hx y hy; simp [liftI, E.inn_e hx, E.inn_e hy, E.idx_e hx, E.idx_e hy]

lemma mem_Kr_TT (E : Emb α m) (T : List (Fac ℕ)) (d : V α) (hd : d ∈ Kr (E.TT T)) :
    ∀ F ∈ T, evalL (E.mapF F) d = 0 := by
  intro F hF; exact hd _ (List.mem_map.2 ⟨F, hF, rfl⟩)

/-- **Rank of an adjacent pair (or a single facet).** -/
theorem allowed_rank (P : PatCert) (hP : PatOK P) (E : Emb α P.m) (X : Submodule ℝ (V α))
    (hWX : Wm (E.TT P.T) ≤ X) (hXK : X ≤ Kr (E.TT P.T)) :
    finrank ℝ X = Fintype.card (Off α) - P.T.length := by
  have hP' := hP
  obtain ⟨hB, hlen, hspan, -⟩ := hP'
  have hcard := E.card_Pα P.piv hB.2.1 hB.2.2.1
  rw [← hlen, ← hcard]
  apply finrank_sandwich _ X (E.Pα P.piv) hWX hXK
  · intro d hd h0
    exact E.pivot_inj P.T P.piv hB d (E.mem_Kr_TT P.T d hd) h0
  · intro u hu
    by_cases hin : E.Inn u.1.1 ∧ E.Inn u.1.2
    · -- inner coordinate
      obtain ⟨hx, hex⟩ := E.idx_spec hin.1
      obtain ⟨hy, hey⟩ := E.idx_spec hin.2
      set x := E.idx u.1.1
      set y := E.idx u.1.2
      have hxy : x ≠ y := by intro h; apply u.2; rw [← hex, ← hey, h]
      have hnp : P.piv.contains (x, y) = false := by
        rw [contains_false]; intro hm; apply hu
        simp only [Pα, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(x, y), hm, hex, hey⟩
      obtain ⟨s, -, hs1, hsf, hsv⟩ := hspan x hx y hy hxy hnp
      let w0 : V α := (s.2.map fun p => (p.1 : ℝ) • mc (E.liftI p.2)).sum
      let Sout : Finset (Off α) := Finset.univ.filter (fun v => ¬ (E.Inn v.1.1 ∧ E.Inn v.1.2))
      refine ⟨w0 - ∑ v ∈ Sout, w0 v • ev v, ?_, ?_⟩
      · apply Submodule.sub_mem
        · apply list_sum_mem
          intro v hv; simp only [List.mem_map] at hv
          obtain ⟨p, hp, rfl⟩ := hv
          exact Submodule.smul_mem _ _ (E.mc_mem_Wm P.T hB.1 _ (wget p.2) (E.liftI_compat p.2)
            (hsf p hp).1)
        · apply Submodule.sum_mem; intro v hv
          apply Submodule.smul_mem
          simp only [Sout, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact outer_mem P hP E v (by tauto)
      · intro u' hu'
        have hsum : (∑ v ∈ Sout, w0 v • ev v) u' = if u' ∈ Sout then w0 u' else 0 := by
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, ev, smul_eq_mul, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq]
        rw [Pi.sub_apply, hsum]
        by_cases hout : u' ∈ Sout
        · rw [if_pos hout, sub_self, if_neg]
          intro h; rw [h] at hout
          simp only [Sout, Finset.mem_filter, Finset.mem_univ, true_and] at hout
          exact hout hin
        · rw [if_neg hout, sub_zero]
          have hin' : E.Inn u'.1.1 ∧ E.Inn u'.1.2 := by
            simp only [Sout, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hout
            exact hout
          obtain ⟨hx', hex'⟩ := E.idx_spec hin'.1
          obtain ⟨hy', hey'⟩ := E.idx_spec hin'.2
          have hxy' : E.idx u'.1.1 ≠ E.idx u'.1.2 := by
            intro h; apply u'.2; rw [← hex', ← hey', h]
          have hnp' : P.piv.contains (E.idx u'.1.1, E.idx u'.1.2) = false := by
            rw [contains_false]; intro hm; apply hu'
            simp only [Pα, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨_, hm, hex', hey'⟩
          have hv := hsv _ hx' _ hy' hxy' hnp'
          simp only [w0]
          rw [list_sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, mc, liftI, hin'.1, hin'.2, if_true]
          rw [comb_cast, hv]
          by_cases he : E.idx u'.1.1 = x ∧ E.idx u'.1.2 = y
          · rw [if_pos he, if_pos]; · simp
            apply Subtype.ext; apply Prod.ext
            · rw [← hex', he.1, hex]
            · rw [← hey', he.2, hey]
          · rw [if_neg he, if_neg]; · simp
            intro h; apply he; rw [h]; exact ⟨rfl, rfl⟩
    · refine ⟨ev u, outer_mem P hP E u (by tauto), ?_⟩
      intro u' _; rfl

end Emb

/-! ### Non-adjacency certificates -/

/-- `F + G = H + K` on the pattern coordinates, with `F, G, H` independent -/
structure NCert where
  m : ℕ
  F : Fac ℕ
  G : Fac ℕ
  H : Fac ℕ
  K : Fac ℕ
  piv : List (ℕ × ℕ)

def NOK (c : NCert) : Prop :=
  Emb.Good c.m c.K ∧ PivBasic c.m [c.F, c.G, c.H] c.piv ∧
  ∀ x < c.m, ∀ y < c.m, x ≠ y →
    coefAt c.F x y + coefAt c.G x y = coefAt c.H x y + coefAt c.K x y

instance (c : NCert) : Decidable (NOK c) := by unfold NOK Emb.Good Fac.Valid; infer_instance

namespace Emb
variable {m : ℕ}

lemma valid_map (E : Emb α m) (F : Fac ℕ) (hF : Good m F) : (E.mapF F).Valid := by
  obtain ⟨hv, hp⟩ := hF
  cases F with
  | OT i j k =>
    simp only [Fac.Valid, Fac.pts, List.nodup_cons, List.mem_cons, List.mem_singleton,
      not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hv
    have hi : i < m := hp i (by simp [Fac.pts])
    have hj : j < m := hp j (by simp [Fac.pts])
    have hk : k < m := hp k (by simp [Fac.pts])
    simp only [mapF, Fac.map, Fac.Valid, Fac.pts, List.nodup_cons, List.mem_cons,
      List.mem_singleton, not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨E.ne_of hi hj hv.1.1, E.ne_of hi hk hv.1.2⟩, E.ne_of hj hk hv.2⟩
  | NN x y =>
    simp only [Fac.Valid, Fac.pts, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hv
    have hx : x < m := hp x (by simp [Fac.pts])
    have hy : y < m := hp y (by simp [Fac.pts])
    simp only [mapF, Fac.map, Fac.Valid, Fac.pts, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact E.ne_of hx hy hv

/-- on the QMET face of `F, G` the third inequality `H` is tight -/
lemma third_tight (c : NCert) (hc : NOK c) (E : Emb α c.m) (d : V α) (hd : d ∈ QMET α)
    (hF : evalL (E.mapF c.F) d = 0) (hG : evalL (E.mapF c.G) d = 0) :
    evalL (E.mapF c.H) d = 0 := by
  obtain ⟨hK, ⟨hgood, -, -, -⟩, hid⟩ := hc
  have gF := hgood c.F (by simp); have gG := hgood c.G (by simp); have gH := hgood c.H (by simp)
  have key : evalL (E.mapF c.F) d + evalL (E.mapF c.G) d =
      evalL (E.mapF c.H) d + evalL (E.mapF c.K) d := by
    rw [E.eval_expand _ gF, E.eval_expand _ gG, E.eval_expand _ gH, E.eval_expand _ hK,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := mem_coordsF.1 hp
    have := hid p.1 hp'.1 p.2 hp'.2.1 hp'.2.2
    rw [← add_mul, ← add_mul]; congr 1; exact_mod_cast this
  have h1 := hd _ (E.valid_map c.H gH)
  have h2 := hd _ (E.valid_map c.K hK)
  linarith

/-- **Rank bound for a non-adjacent pair.** -/
theorem nonadj_rank (c : NCert) (hc : NOK c) (E : Emb α c.m) (X : Submodule ℝ (V α))
    (hX : X ≤ Submodule.span ℝ (faceQ [E.mapF c.F, E.mapF c.G])) :
    finrank ℝ X ≤ Fintype.card (Off α) - 3 := by
  have hB := hc.2.1
  have hcard := E.card_Pα c.piv hB.2.1 hB.2.2.1
  have h3 : c.piv.length = 3 := by
    have := hB.2.2.2
    unfold pivOK at this
    split at this <;> simp_all
  rw [← h3, ← hcard]
  apply finrank_le_of_le_Kr (E.TT [c.F, c.G, c.H]) X (E.Pα c.piv)
  · refine hX.trans (Submodule.span_le.2 ?_)
    rintro d ⟨hdQ, hd⟩
    have hF := hd (E.mapF c.F) (by simp); have hG := hd (E.mapF c.G) (by simp)
    have hH := E.third_tight c hc d hdQ hF hG
    intro F hF'
    simp only [TT, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hF'
    rcases hF' with rfl | rfl | rfl <;> assumption
  · intro d hd h0
    exact E.pivot_inj [c.F, c.G, c.H] c.piv hB d (E.mem_Kr_TT _ d hd) h0

end Emb
end QM

end part_QL5

section part_QLD

/-! # Certificate tables (generated) -/

namespace QM

def certs : List PatCert := [
  ⟨4, [Fac.OT 0 1 2, Fac.OT 0 1 3], [(0,1), (0,2)],
   [((0,3), [(1, [0,1,1,1])]),
    ((1,0), [(1, [0,1,1,1]), (-1, [0,1,0,0]), (1, [0,1,1,0]), (1, [0,1,0,1]), (-1, [0,1,1,2]), (-1, [0,1,2,1]), (1, [1,0,1,1])]),
    ((1,2), [(-1, [0,1,1,0]), (1, [0,1,2,0])]),
    ((1,3), [(-1, [0,1,1,1]), (1, [0,1,0,0]), (-1, [0,1,0,1]), (1, [0,1,1,2]), (-1, [0,1,2,0]), (1, [0,1,2,1])]),
    ((2,0), [(-1, [0,1,1,1]), (1, [0,1,0,0]), (-1, [0,1,0,1]), (1, [0,1,1,2]), (1, [0,1,2,1]), (1, [1,0,0,0]), (-1, [1,0,1,1]), (-1, [1,2,2,0])]),
    ((2,1), [(-1, [0,1,1,1]), (1, [0,1,0,0]), (-1, [0,1,2,0]), (1, [0,1,2,1])]),
    ((2,3), [(-1, [0,1,0,0]), (1, [0,1,0,1]), (1, [0,1,2,0]), (-1, [0,1,2,1])]),
    ((3,0), [(-1, [0,1,1,0]), (1, [1,2,2,0])]),
    ((3,1), [(1, [0,1,1,1]), (1, [0,1,2,0]), (-1, [0,1,2,1])]),
    ((3,2), [(-1, [0,1,1,1]), (1, [0,1,1,0]), (-1, [0,1,2,0]), (1, [0,1,2,1])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(1, [0,1,0,0], 0), (-1, [0,1,1,0], 0)]),
    (3, [(-1, [0,1,1,1], 0), (1, [0,1,1,0], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 0 3 2], [(0,1), (0,2)],
   [((0,3), [(1, [0,1,1,1])]),
    ((1,0), [(1, [0,1,1,1]), (-1, [0,1,2,2]), (1, [1,0,1,1])]),
    ((1,2), [(-1, [0,1,1,1]), (1, [0,1,0,1]), (1, [0,1,2,2]), (-1, [0,1,0,2])]),
    ((1,3), [(-1, [0,1,0,1]), (1, [0,1,0,2])]),
    ((2,0), [(-1, [0,1,1,1]), (1, [0,1,0,0]), (1, [0,0,0,1]), (-1, [0,1,0,1]), (1, [0,1,2,1]), (1, [1,0,0,0]), (-1, [1,0,1,1]), (-1, [1,1,1,0])]),
    ((2,1), [(-1, [0,0,0,1]), (1, [0,1,0,2])]),
    ((2,3), [(-1, [0,1,1,1]), (1, [0,0,0,1]), (1, [0,1,0,1]), (-1, [0,1,0,2])]),
    ((3,0), [(-1, [0,1,0,0]), (-1, [0,0,0,1]), (1, [0,1,0,1]), (-1, [0,1,2,1]), (1, [0,1,2,2]), (1, [1,1,1,0])]),
    ((3,1), [(1, [0,1,0,0]), (1, [0,0,0,1]), (-1, [0,1,0,2])]),
    ((3,2), [(-1, [0,1,0,1]), (1, [0,1,2,1]), (-1, [0,1,2,2]), (1, [0,1,0,2])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(-1, [0,0,0,0], 0), (-1, [0,1,1,1], 0), (1, [0,1,0,0], 0), (1, [0,0,0,1], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨5, [Fac.OT 0 1 2, Fac.OT 0 3 4], [(0,1), (0,3)],
   [((0,2), [(-1, [0,1,0,0,0]), (1, [0,1,0,1,1]), (-1, [0,0,0,1,1]), (1, [0,1,1,0,0]), (-1, [0,1,2,1,1]), (1, [0,1,2,2,2])]),
    ((0,4), [(1, [0,1,1,1,1]), (1, [0,1,0,0,0]), (-1, [0,1,0,1,1]), (1, [0,0,0,1,1]), (-1, [0,1,1,0,0]), (1, [0,1,2,1,1]), (-1, [0,1,2,2,2])]),
    ((1,0), [(1, [0,1,1,1,1]), (1, [1,0,1,1,1]), (-1, [0,1,2,2,2])]),
    ((1,2), [(-1, [0,1,1,1,1]), (1, [0,1,0,1,0]), (1, [0,1,0,1,1]), (-1, [0,0,0,1,1]), (-1, [0,1,0,2,0]), (1, [0,1,2,2,2]), (1, [0,0,0,1,2]), (-1, [0,1,0,1,2])]),
    ((1,3), [(-1, [0,1,0,1,0]), (1, [0,1,0,2,0])]),
    ((1,4), [(-1, [0,1,0,1,1]), (1, [0,0,0,1,1]), (-1, [0,0,0,1,2]), (1, [0,1,0,1,2])]),
    ((2,0), [(-1, [0,1,0,1,1]), (1, [1,2,0,2,2])]),
    ((2,1), [(-1, [0,1,0,1,0]), (1, [0,1,0,2,0]), (-1, [0,0,0,1,2]), (1, [0,1,0,1,2])]),
    ((2,3), [(-1, [0,1,0,0,0]), (1, [0,1,0,1,0]), (1, [0,1,0,1,1]), (-1, [0,0,0,1,1]), (-1, [0,1,0,2,0]), (1, [0,1,1,0,0]), (-1, [0,1,1,1,2]), (-1, [0,1,2,1,1]), (1, [0,1,2,2,2]), (1, [0,0,0,1,2])]),
    ((2,4), [(-1, [0,1,1,1,1]), (1, [0,1,0,1,1]), (1, [0,1,1,1,2]), (-1, [0,1,0,1,2])]),
    ((3,0), [(-1, [0,0,0,1,0]), (-1, [0,1,0,0,0]), (1, [0,1,0,1,1]), (1, [0,1,1,1,0]), (1, [1,1,1,0,1]), (-1, [0,1,1,1,2]), (-1, [0,1,2,1,1]), (1, [0,1,2,2,2])]),
    ((3,1), [(1, [0,0,0,1,0]), (1, [0,1,0,0,0]), (-1, [0,1,0,2,0])]),
    ((3,2), [(-1, [0,1,0,1,1]), (-1, [0,1,1,1,0]), (1, [0,0,0,1,1]), (1, [0,1,0,2,0]), (1, [0,1,1,1,2]), (1, [0,1,2,1,1]), (-1, [0,1,2,2,2]), (-1, [0,0,0,1,2])]),
    ((3,4), [(-1, [0,0,0,1,1]), (1, [0,0,0,1,2])]),
    ((4,0), [(-1, [0,1,1,1,1]), (1, [0,0,0,1,0]), (1, [0,1,0,0,0]), (-1, [0,1,1,1,0]), (1, [1,0,0,0,0]), (-1, [1,0,1,1,1]), (-1, [1,1,1,0,1]), (1, [0,1,1,1,2]), (1, [0,1,2,1,1]), (-1, [1,2,0,2,2])]),
    ((4,1), [(-1, [0,0,0,1,0]), (1, [0,1,0,1,0]), (1, [0,0,0,1,2]), (-1, [0,1,0,1,2])]),
    ((4,2), [(-1, [0,1,0,1,0]), (1, [0,1,1,1,0]), (-1, [0,1,1,1,2]), (1, [0,1,0,1,2])]),
    ((4,3), [(1, [0,0,0,1,0]), (1, [0,1,0,0,0]), (-1, [0,1,0,1,1]), (1, [0,0,0,1,1]), (-1, [0,1,1,0,0]), (1, [0,1,1,1,2]), (1, [0,1,2,1,1]), (-1, [0,1,2,2,2]), (-1, [0,0,0,1,2])])],
   [(0, [(1, [0,1,1,1,1], 0)]),
    (1, [(1, [0,0,0,0,0], 0), (-1, [0,1,0,0,0], 0)]),
    (2, [(-1, [0,1,1,1,1], 0), (1, [0,1,0,1,1], 0)]),
    (3, [(1, [0,0,0,0,0], 0), (-1, [0,0,0,1,0], 0)]),
    (4, [(-1, [0,0,0,0,0], 0), (1, [0,0,0,1,0], 0), (1, [0,1,0,0,0], 0), (-1, [0,1,0,1,1], 0)])]⟩,
  ⟨3, [Fac.OT 0 1 2, Fac.OT 1 0 2], [(0,1), (1,0)],
   [((0,2), [(1, [0,1,1])]),
    ((1,2), [(1, [1,0,1])]),
    ((2,0), [(1, [1,0,0])]),
    ((2,1), [(1, [0,1,0])])],
   [(0, [(1, [0,1,1], 0)]),
    (1, [(1, [0,0,0], 0), (-1, [0,1,0], 0)]),
    (2, [(1, [0,1,0], 0), (-1, [0,1,1], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 1 0 3], [(0,1), (1,0)],
   [((0,2), [(1, [0,1,1,1]), (1, [0,1,0,1]), (1, [0,1,2,0]), (-1, [0,1,2,1]), (-1, [0,2,0,1])]),
    ((0,3), [(-1, [0,1,0,1]), (-1, [0,1,2,0]), (1, [0,1,2,1]), (1, [0,2,0,1])]),
    ((1,2), [(-1, [0,1,1,0]), (1, [0,1,2,0])]),
    ((1,3), [(1, [1,0,1,1]), (1, [0,1,1,0]), (-1, [0,1,2,0])]),
    ((2,0), [(1, [0,1,0,0]), (-1, [1,0,1,1]), (-1, [0,1,0,1]), (-1, [0,1,1,0]), (1, [1,0,0,1]), (1, [0,1,2,1])]),
    ((2,1), [(1, [0,1,0,0]), (1, [0,1,0,1]), (-1, [0,2,0,1])]),
    ((2,3), [(-1, [0,1,0,0]), (1, [0,1,0,1]), (1, [0,1,2,0]), (-1, [0,1,2,1])]),
    ((3,0), [(-1, [0,1,0,0]), (1, [1,0,0,0]), (1, [1,0,1,1]), (1, [0,1,0,1]), (1, [0,1,1,0]), (-1, [1,0,0,1]), (-1, [0,1,2,1])]),
    ((3,1), [(-1, [0,1,0,1]), (1, [0,2,0,1])]),
    ((3,2), [(-1, [0,1,1,1]), (1, [0,1,1,0]), (-1, [0,1,2,0]), (1, [0,1,2,1])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(-1, [0,1,1,1], 0), (1, [0,1,0,1], 0)]),
    (3, [(1, [0,1,0,0], 0), (-1, [0,1,0,1], 0)])]⟩,
  ⟨3, [Fac.OT 0 1 2, Fac.OT 1 2 0], [(0,1), (0,2)],
   [((1,0), [(-1, [0,1,2]), (1, [1,0,1])]),
    ((1,2), [(1, [0,1,2])]),
    ((2,0), [(-1, [0,1,0]), (1, [1,2,0])]),
    ((2,1), [(1, [0,1,0])])],
   [(0, [(1, [0,1,2], 0)]),
    (1, [(1, [0,0,0], 0), (-1, [0,1,0], 0)]),
    (2, [(1, [0,1,0], 0), (-1, [0,1,2], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 1 2 3], [(0,1), (1,2)],
   [((0,2), [(1, [0,1,1,1]), (1, [0,1,0,1]), (1, [0,1,2,0]), (-1, [0,1,2,1]), (-1, [0,2,0,1])]),
    ((0,3), [(-1, [0,1,0,1]), (-1, [0,1,2,0]), (1, [0,1,2,1]), (1, [0,2,0,1])]),
    ((1,0), [(1, [0,1,1,1]), (1, [1,0,1,1]), (-1, [0,1,2,2])]),
    ((1,3), [(-1, [0,1,1,1]), (1, [0,1,2,2])]),
    ((2,0), [(-1, [0,1,1,1]), (1, [0,1,2,1]), (1, [1,0,0,0]), (-1, [1,0,1,0])]),
    ((2,1), [(1, [0,1,0,0]), (1, [0,1,0,1]), (-1, [0,2,0,1])]),
    ((2,3), [(-1, [0,1,0,0]), (1, [0,1,0,1]), (1, [0,1,2,0]), (-1, [0,1,2,1])]),
    ((3,0), [(-1, [1,0,1,1]), (-1, [0,1,2,1]), (1, [0,1,2,2]), (1, [1,0,1,0])]),
    ((3,1), [(-1, [0,1,0,1]), (1, [0,2,0,1])]),
    ((3,2), [(-1, [0,1,1,1]), (1, [0,1,2,1])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(-1, [0,1,1,1], 0), (1, [0,1,0,1], 0)]),
    (3, [(1, [0,1,0,0], 0), (-1, [0,1,0,1], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 1 3 0], [(0,1), (0,3)],
   [((0,2), [(-1, [0,0,0,1]), (1, [0,1,1,2])]),
    ((1,0), [(-1, [0,0,0,1]), (1, [0,1,1,2]), (-1, [0,1,2,2]), (1, [1,0,1,1])]),
    ((1,2), [(-1, [0,1,1,0]), (1, [0,1,2,0])]),
    ((1,3), [(1, [0,0,0,1]), (1, [0,1,1,0]), (-1, [0,1,1,2]), (1, [0,1,2,2]), (-1, [0,1,2,0])]),
    ((2,0), [(-1, [0,1,1,2]), (1, [0,1,2,2]), (-1, [1,0,1,1]), (1, [1,0,0,1])]),
    ((2,1), [(-1, [0,0,0,1]), (1, [0,1,0,2])]),
    ((2,3), [(-1, [0,1,1,0]), (1, [0,1,1,2]), (-1, [0,1,2,2]), (1, [0,1,2,0])]),
    ((3,0), [(-1, [0,0,0,1]), (-1, [0,1,1,0]), (1, [0,1,1,2]), (1, [1,1,1,0])]),
    ((3,1), [(1, [0,0,0,1]), (1, [0,1,0,0]), (-1, [0,1,0,2])]),
    ((3,2), [(-1, [0,1,0,0]), (1, [0,1,0,2]), (1, [0,1,1,0]), (-1, [0,1,1,2])])],
   [(0, [(-1, [0,0,0,0], 0), (1, [0,0,0,1], 0), (1, [0,1,1,0], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(1, [0,1,0,0], 0), (-1, [0,1,1,0], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 1 3 2], [(0,1), (1,2)],
   [((0,2), [(-1, [0,0,0,1]), (1, [0,1,1,2])]),
    ((0,3), [(1, [0,1,1,1]), (1, [0,0,0,1]), (-1, [0,1,1,2])]),
    ((1,0), [(1, [0,1,1,1]), (1, [1,0,1,1]), (-1, [0,1,2,2])]),
    ((1,3), [(-1, [0,1,1,1]), (1, [0,1,2,2])]),
    ((2,0), [(-1, [0,1,1,1]), (-1, [1,0,1,1]), (1, [0,0,0,1]), (1, [0,1,1,0]), (1, [0,1,2,2]), (1, [1,0,0,0]), (-1, [1,1,1,0]), (-1, [0,1,1,2])]),
    ((2,1), [(-1, [0,0,0,1]), (1, [0,1,0,2])]),
    ((2,3), [(-1, [0,1,2,2]), (1, [0,1,1,2])]),
    ((3,0), [(-1, [0,0,0,1]), (-1, [0,1,1,0]), (1, [1,1,1,0]), (1, [0,1,1,2])]),
    ((3,1), [(1, [0,1,0,0]), (1, [0,0,0,1]), (-1, [0,1,0,2])]),
    ((3,2), [(-1, [0,1,0,0]), (1, [0,1,1,0]), (1, [0,1,0,2]), (-1, [0,1,1,2])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(-1, [0,0,0,0], 0), (1, [0,1,0,0], 0), (-1, [0,1,1,1], 0), (1, [0,0,0,1], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨5, [Fac.OT 0 1 2, Fac.OT 1 3 4], [(0,1), (1,3)],
   [((0,2), [(-1, [0,0,0,1,1]), (1, [0,1,1,2,2])]),
    ((0,3), [(1, [0,0,0,1,0]), (1, [0,1,1,1,1]), (-1, [0,1,1,2,1])]),
    ((0,4), [(-1, [0,0,0,1,0]), (1, [0,0,0,1,1]), (1, [0,1,1,2,1]), (-1, [0,1,1,2,2])]),
    ((1,0), [(1, [0,1,1,1,1]), (1, [1,0,1,1,1]), (-1, [0,1,2,2,2])]),
    ((1,2), [(-1, [0,1,1,1,1]), (1, [0,1,0,1,1]), (1, [0,1,2,2,2]), (-1, [0,1,0,2,2])]),
    ((1,4), [(-1, [0,1,0,1,1]), (1, [0,1,0,2,2])]),
    ((2,0), [(-1, [1,0,1,1,1]), (1, [0,1,2,2,2]), (1, [1,0,0,1,1]), (-1, [0,1,1,2,2])]),
    ((2,1), [(-1, [0,0,0,1,1]), (1, [0,1,0,2,2])]),
    ((2,3), [(1, [0,1,0,0,0]), (-1, [0,1,1,1,1]), (-1, [0,0,0,1,1]), (-1, [0,1,0,0,1]), (1, [0,1,0,1,1]), (-1, [0,1,0,2,0]), (1, [0,1,1,2,1]), (1, [0,0,0,1,2])]),
    ((2,4), [(-1, [0,1,0,0,0]), (1, [0,0,0,1,1]), (1, [0,1,0,0,1]), (1, [0,1,0,2,0]), (-1, [0,1,1,2,1]), (-1, [0,0,0,1,2]), (-1, [0,1,0,2,2]), (1, [0,1,1,2,2])]),
    ((3,0), [(-1, [0,0,0,1,0]), (1, [1,1,1,0,1]), (-1, [0,1,1,0,1]), (1, [0,1,1,2,1])]),
    ((3,1), [(1, [0,0,0,1,0]), (1, [0,1,0,0,0]), (-1, [0,1,0,2,0])]),
    ((3,2), [(-1, [0,1,0,0,0]), (1, [0,0,0,1,1]), (1, [0,1,0,2,0]), (1, [0,1,1,0,1]), (-1, [0,1,1,2,1]), (-1, [0,0,0,1,2])]),
    ((3,4), [(-1, [0,0,0,1,1]), (1, [0,0,0,1,2])]),
    ((4,0), [(1, [0,0,0,1,0]), (-1, [0,1,1,1,1]), (1, [1,0,0,0,0]), (-1, [1,1,1,0,1]), (1, [0,1,1,0,1]), (-1, [0,1,1,2,1]), (-1, [1,0,0,1,1]), (1, [0,1,1,2,2])]),
    ((4,1), [(-1, [0,0,0,1,0]), (1, [0,0,0,1,1]), (1, [0,1,0,2,0]), (-1, [0,1,0,2,2])]),
    ((4,2), [(-1, [0,0,0,1,1]), (-1, [0,1,0,2,0]), (1, [0,1,1,0,0]), (-1, [0,1,1,0,1]), (1, [0,1,1,2,1]), (1, [0,0,0,1,2]), (1, [0,1,0,2,2]), (-1, [0,1,1,2,2])]),
    ((4,3), [(-1, [0,1,0,0,0]), (1, [0,0,0,1,1]), (1, [0,1,0,0,1]), (-1, [0,1,0,1,1]), (1, [0,1,0,2,0]), (-1, [0,0,0,1,2])])],
   [(0, [(1, [0,1,1,1,1], 0)]),
    (1, [(1, [0,0,0,0,0], 0), (-1, [0,1,0,0,0], 0)]),
    (2, [(-1, [0,0,0,0,0], 0), (1, [0,1,0,0,0], 0), (-1, [0,1,1,1,1], 0), (1, [0,0,0,1,1], 0)]),
    (3, [(1, [0,0,0,0,0], 0), (-1, [0,0,0,1,0], 0)]),
    (4, [(1, [0,0,0,1,0], 0), (-1, [0,0,0,1,1], 0)])]⟩,
  ⟨3, [Fac.OT 0 1 2, Fac.OT 2 0 1], [(0,1), (1,0)],
   [((0,2), [(1, [0,1,1])]),
    ((1,2), [(-1, [0,1,1]), (1, [0,1,2])]),
    ((2,0), [(1, [1,0,0])]),
    ((2,1), [(-1, [1,0,0]), (1, [1,2,0])])],
   [(0, [(1, [0,1,1], 0)]),
    (1, [(1, [0,1,2], 1)]),
    (2, [(1, [0,0,0], 0), (-1, [0,1,1], 0), (-1, [0,1,2], 1)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 2 0 3], [(0,1), (2,0)],
   [((0,2), [(1, [0,1,1,1]), (1, [0,1,1,0]), (-1, [0,2,2,1])]),
    ((0,3), [(-1, [0,1,1,0]), (1, [0,2,2,1])]),
    ((1,0), [(1, [0,1,0,0]), (1, [1,0,0,0]), (-1, [1,2,0,0])]),
    ((1,2), [(-1, [0,1,0,0]), (-1, [1,0,0,1]), (1, [1,0,1,1]), (1, [1,2,0,1])]),
    ((1,3), [(-1, [1,0,0,0]), (1, [1,0,0,1]), (1, [1,2,0,0]), (-1, [1,2,0,1])]),
    ((2,1), [(1, [0,1,0,0]), (1, [0,1,1,0]), (-1, [1,2,0,1]), (1, [1,2,0,2]), (-1, [0,2,2,1])]),
    ((2,3), [(-1, [0,1,0,0]), (1, [1,2,0,1])]),
    ((3,0), [(-1, [0,1,0,0]), (1, [1,2,0,0])]),
    ((3,1), [(-1, [0,1,1,0]), (1, [1,2,0,1]), (-1, [1,2,0,2]), (1, [0,2,2,1])]),
    ((3,2), [(-1, [0,1,1,1]), (1, [0,1,1,0]), (-1, [1,2,0,1]), (1, [1,2,0,2])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(1, [0,1,0,0], 0), (-1, [0,1,1,0], 0)]),
    (3, [(-1, [0,1,1,1], 0), (1, [0,1,1,0], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 2 3 0], [(0,1), (0,3)],
   [((0,2), [(-1, [0,0,0,1]), (1, [0,1,1,2])]),
    ((1,0), [(1, [0,1,0,1]), (-1, [0,1,0,2]), (1, [0,1,1,0]), (1, [1,0,1,1]), (-1, [0,1,2,0])]),
    ((1,2), [(-1, [0,1,1,0]), (1, [0,1,2,0])]),
    ((1,3), [(-1, [0,1,0,1]), (1, [0,1,0,2])]),
    ((2,0), [(-1, [0,0,0,1]), (-1, [0,1,0,1]), (1, [0,1,0,2]), (-1, [0,1,1,0]), (-1, [1,0,1,1]), (1, [0,1,2,0]), (1, [1,0,0,1])]),
    ((2,1), [(-1, [0,0,0,1]), (1, [0,1,0,2])]),
    ((2,3), [(1, [0,0,0,1]), (1, [0,1,0,1]), (-1, [0,1,0,2])]),
    ((3,0), [(-1, [0,0,0,1]), (-1, [0,1,1,0]), (1, [0,1,1,2]), (1, [1,1,1,0])]),
    ((3,1), [(1, [0,0,0,1]), (1, [0,1,0,0]), (-1, [0,1,0,2])]),
    ((3,2), [(-1, [0,1,0,0]), (1, [0,1,0,2]), (1, [0,1,1,0]), (-1, [0,1,1,2])])],
   [(0, [(-1, [0,0,0,0], 0), (1, [0,0,0,1], 0), (1, [0,1,1,0], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(1, [0,1,0,0], 0), (-1, [0,1,1,0], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 2 3 1], [(0,1), (1,3)],
   [((0,2), [(-1, [0,0,0,1]), (1, [0,1,1,2])]),
    ((0,3), [(1, [0,0,0,1]), (1, [0,1,1,1]), (-1, [0,1,1,2])]),
    ((1,0), [(2, [0,1,1,1]), (-1, [0,1,1,2]), (-1, [1,0,0,0]), (1, [1,0,0,1]), (-1, [0,1,2,1]), (1, [1,0,1,0])]),
    ((1,2), [(-1, [0,1,1,0]), (1, [0,1,2,0])]),
    ((2,0), [(-1, [0,1,1,1]), (1, [1,0,0,0]), (1, [0,1,2,1]), (-1, [1,0,1,0])]),
    ((2,1), [(-1, [0,0,0,1]), (1, [0,1,0,1])]),
    ((2,3), [(-1, [0,1,1,1]), (1, [0,1,1,2])]),
    ((3,0), [(-1, [0,1,1,1]), (1, [0,1,1,2]), (1, [1,0,0,0]), (-1, [1,0,0,1])]),
    ((3,1), [(1, [0,0,0,1]), (1, [0,1,1,1]), (-1, [0,1,1,2]), (1, [0,1,2,0]), (-1, [0,1,2,1])]),
    ((3,2), [(-1, [0,1,1,1]), (1, [0,1,1,0]), (-1, [0,1,2,0]), (1, [0,1,2,1])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,1], 0), (-1, [0,1,0,1], 0)]),
    (2, [(-1, [0,1,1,1], 0), (1, [0,1,0,1], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨5, [Fac.OT 0 1 2, Fac.OT 2 3 4], [(0,1), (2,3)],
   [((0,2), [(-1, [0,1,0,0,0]), (1, [0,1,1,1,1]), (-1, [0,1,0,1,0]), (1, [0,1,0,2,0]), (1, [1,2,0,1,1]), (-1, [1,2,0,2,2]), (-1, [0,0,0,1,2]), (1, [0,1,0,1,2])]),
    ((0,3), [(1, [0,0,0,1,0]), (1, [0,1,1,1,1]), (-1, [0,1,1,2,1])]),
    ((0,4), [(-1, [0,0,0,1,0]), (1, [0,1,0,0,0]), (-1, [0,1,1,1,1]), (1, [0,1,0,1,0]), (-1, [0,1,0,2,0]), (1, [0,1,1,2,1]), (-1, [1,2,0,1,1]), (1, [1,2,0,2,2]), (1, [0,0,0,1,2]), (-1, [0,1,0,1,2])]),
    ((1,0), [(1, [0,1,0,0,0]), (1, [0,1,0,1,0]), (1, [0,1,0,1,1]), (-1, [0,0,0,1,1]), (-1, [0,1,0,2,0]), (1, [1,0,0,1,1]), (-1, [1,2,0,1,1]), (1, [0,0,0,1,2]), (-1, [0,1,0,1,2])]),
    ((1,2), [(-1, [0,1,0,0,0]), (1, [1,0,1,1,1]), (-1, [1,0,0,1,1]), (1, [1,2,0,1,1])]),
    ((1,3), [(-1, [0,1,0,1,0]), (1, [0,1,0,2,0])]),
    ((1,4), [(-1, [0,1,0,1,1]), (1, [0,0,0,1,1]), (-1, [0,0,0,1,2]), (1, [0,1,0,1,2])]),
    ((2,0), [(-1, [0,1,0,1,1]), (1, [1,2,0,2,2])]),
    ((2,1), [(-1, [0,1,0,1,0]), (1, [0,1,0,2,0]), (-1, [0,0,0,1,2]), (1, [0,1,0,1,2])]),
    ((2,4), [(-1, [0,1,0,0,0]), (1, [0,1,0,1,1]), (1, [1,2,0,1,1]), (-1, [1,2,0,2,2])]),
    ((3,0), [(-1, [0,0,0,1,0]), (1, [1,1,1,0,1]), (-1, [0,1,1,0,1]), (1, [0,1,1,2,1])]),
    ((3,1), [(1, [0,0,0,1,0]), (1, [0,1,0,0,0]), (-1, [0,1,0,2,0])]),
    ((3,2), [(-1, [0,1,0,0,0]), (1, [0,0,0,1,1]), (1, [0,1,0,2,0]), (1, [0,1,1,0,1]), (-1, [0,1,1,2,1]), (-1, [0,0,0,1,2])]),
    ((3,4), [(-1, [0,0,0,1,1]), (1, [0,0,0,1,2])]),
    ((4,0), [(1, [0,0,0,1,0]), (-1, [0,1,0,0,0]), (-1, [0,1,0,1,0]), (1, [1,0,0,0,0]), (-1, [1,1,1,0,1]), (1, [0,0,0,1,1]), (1, [0,1,0,2,0]), (1, [0,1,1,0,1]), (-1, [0,1,1,2,1]), (-1, [1,0,0,1,1]), (1, [1,2,0,1,1]), (-1, [1,2,0,2,2]), (-1, [0,0,0,1,2]), (1, [0,1,0,1,2])]),
    ((4,1), [(-1, [0,0,0,1,0]), (1, [0,1,0,1,0]), (1, [0,0,0,1,2]), (-1, [0,1,0,1,2])]),
    ((4,2), [(1, [0,1,0,0,0]), (-1, [0,1,1,1,1]), (-1, [0,0,0,1,1]), (-1, [0,1,0,2,0]), (1, [0,1,1,0,0]), (-1, [0,1,1,0,1]), (1, [0,1,1,2,1]), (-1, [1,2,0,1,1]), (1, [1,2,0,2,2]), (1, [0,0,0,1,2])]),
    ((4,3), [(-1, [0,1,1,1,1]), (1, [0,1,0,1,0]), (-1, [0,1,0,2,0]), (1, [0,1,1,2,1])])],
   [(0, [(1, [0,1,1,1,1], 0)]),
    (1, [(1, [0,0,0,0,0], 0), (-1, [0,1,0,0,0], 0)]),
    (2, [(-1, [0,1,1,1,1], 0), (1, [0,1,0,1,1], 0)]),
    (3, [(1, [0,0,0,0,0], 0), (-1, [0,0,0,1,0], 0)]),
    (4, [(-1, [0,0,0,0,0], 0), (1, [0,0,0,1,0], 0), (1, [0,1,0,0,0], 0), (-1, [0,1,0,1,1], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 3 0 1], [(0,1), (1,0)],
   [((0,2), [(-1, [0,0,0,1]), (1, [0,1,1,2])]),
    ((0,3), [(1, [0,1,1,1]), (1, [0,0,0,1]), (-1, [0,1,1,2])]),
    ((1,2), [(-1, [0,1,1,1]), (1, [0,1,0,1]), (-1, [0,1,0,2]), (1, [0,1,2,2])]),
    ((1,3), [(-1, [0,1,0,1]), (1, [0,1,0,2])]),
    ((2,0), [(-1, [0,1,1,1]), (1, [1,0,0,0]), (-1, [1,0,1,0]), (1, [0,1,2,1])]),
    ((2,1), [(-1, [0,0,0,1]), (1, [0,1,0,2])]),
    ((2,3), [(-1, [0,1,1,1]), (1, [0,1,0,1]), (-1, [0,1,0,2]), (1, [0,1,1,2])]),
    ((3,0), [(1, [0,1,1,1]), (1, [1,0,1,0]), (-1, [0,1,2,1])]),
    ((3,1), [(-1, [0,1,1,1]), (1, [0,1,0,1]), (-1, [1,0,1,0]), (1, [1,1,1,0]), (-1, [0,1,0,2]), (1, [0,1,2,2])]),
    ((3,2), [(-1, [0,1,0,1]), (1, [0,1,0,2]), (1, [0,1,2,1]), (-1, [0,1,2,2])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,1], 0), (-1, [0,1,0,1], 0)]),
    (2, [(-1, [0,1,1,1], 0), (1, [0,1,0,1], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 3 0 2], [(0,1), (2,0)],
   [((0,2), [(-1, [0,0,0,1]), (1, [0,1,1,2])]),
    ((0,3), [(1, [0,1,1,1]), (1, [0,0,0,1]), (-1, [0,1,1,2])]),
    ((1,0), [(1, [0,1,0,0]), (1, [1,0,0,0]), (-1, [1,2,0,0])]),
    ((1,2), [(-1, [0,1,0,0]), (-1, [1,0,0,0]), (1, [0,1,0,1]), (1, [1,0,1,1]), (1, [1,2,0,0]), (-1, [0,1,0,2])]),
    ((1,3), [(-1, [0,1,0,1]), (1, [0,1,0,2])]),
    ((2,1), [(-1, [0,0,0,1]), (1, [0,1,0,2])]),
    ((2,3), [(-1, [0,1,1,1]), (1, [0,1,0,1]), (-1, [0,1,0,2]), (1, [0,1,1,2])]),
    ((3,0), [(-1, [0,1,0,0]), (1, [1,2,0,0])]),
    ((3,1), [(1, [0,1,0,0]), (1, [0,0,0,1]), (-1, [0,1,0,2])]),
    ((3,2), [(-1, [0,0,0,1]), (1, [1,1,1,0]), (-1, [1,2,0,0]), (1, [0,1,0,2])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(-1, [0,0,0,0], 0), (1, [0,1,0,0], 0), (-1, [0,1,1,1], 0), (1, [0,0,0,1], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨5, [Fac.OT 0 1 2, Fac.OT 3 0 4], [(0,1), (3,0)],
   [((0,2), [(-2, [0,1,0,0,0]), (1, [1,1,1,0,1]), (-1, [0,0,0,1,0]), (1, [1,0,1,1,1]), (1, [0,1,0,1,1]), (1, [0,1,1,0,0]), (1, [0,1,1,1,0]), (-1, [1,0,0,0,1]), (-1, [1,1,1,0,0]), (1, [1,2,0,0,0]), (-1, [0,1,2,1,1])]),
    ((0,3), [(1, [0,1,1,1,1]), (1, [1,1,1,0,1]), (-1, [1,2,2,0,2])]),
    ((0,4), [(2, [0,1,0,0,0]), (-2, [1,1,1,0,1]), (1, [0,0,0,1,0]), (-1, [1,0,1,1,1]), (-1, [0,1,0,1,1]), (-1, [0,1,1,0,0]), (-1, [0,1,1,1,0]), (1, [1,0,0,0,1]), (1, [1,1,1,0,0]), (-1, [1,2,0,0,0]), (1, [1,2,2,0,2]), (1, [0,1,2,1,1])]),
    ((1,0), [(1, [0,1,0,0,0]), (1, [1,0,0,0,0]), (-1, [1,2,0,0,0])]),
    ((1,2), [(-1, [0,1,1,0,0]), (1, [0,1,2,0,0])]),
    ((1,3), [(-1, [1,1,1,0,1]), (1, [0,0,0,1,0]), (-1, [0,1,0,1,0]), (1, [1,2,1,0,1])]),
    ((1,4), [(-1, [0,1,0,0,0]), (-1, [1,0,0,0,0]), (1, [1,1,1,0,1]), (-1, [0,0,0,1,0]), (1, [1,0,1,1,1]), (1, [0,1,0,1,0]), (1, [0,1,1,0,0]), (1, [1,2,0,0,0]), (-1, [1,2,1,0,1]), (-1, [0,1,2,0,0])]),
    ((2,0), [(1, [0,1,0,0,0]), (-1, [1,1,1,0,1]), (1, [0,0,0,1,0]), (-1, [1,0,1,1,1]), (-1, [0,1,0,1,1]), (-1, [0,1,1,1,0]), (1, [1,0,0,0,1]), (1, [0,1,2,1,1])]),
    ((2,1), [(-1, [0,1,0,0,0]), (-1, [0,1,1,1,1]), (1, [1,1,1,0,1]), (-1, [0,0,0,1,0]), (1, [1,0,1,1,1]), (1, [0,1,0,1,1]), (1, [0,1,1,0,0]), (1, [0,1,1,1,0]), (-1, [1,0,0,0,1]), (-1, [1,1,1,0,0]), (1, [1,2,0,0,0]), (-1, [0,1,2,0,0])]),
    ((2,3), [(-1, [1,0,0,0,0]), (1, [0,1,0,1,0]), (-1, [0,1,1,1,0]), (1, [1,0,0,0,1]), (1, [1,1,1,0,0]), (-1, [1,2,1,0,1]), (1, [1,2,2,0,2]), (-1, [1,1,1,0,2])]),
    ((2,4), [(-1, [0,1,0,0,0]), (1, [1,0,0,0,0]), (-1, [0,1,0,1,0]), (1, [0,1,0,1,1]), (1, [0,1,1,1,0]), (-1, [1,0,0,0,1]), (-1, [1,1,1,0,0]), (1, [1,2,1,0,1]), (-1, [1,2,2,0,2]), (1, [0,1,2,0,0]), (-1, [0,1,2,1,1]), (1, [1,1,1,0,2])]),
    ((3,1), [(1, [0,1,0,0,0]), (1, [1,1,1,0,1]), (-1, [1,2,1,0,1])]),
    ((3,2), [(-1, [0,1,0,0,0]), (1, [1,0,0,0,0]), (1, [0,1,1,0,0]), (-1, [1,0,0,0,1]), (-1, [1,1,1,0,0]), (1, [1,2,1,0,1]), (-1, [1,2,2,0,2]), (1, [1,1,1,0,2])]),
    ((3,4), [(-1, [1,0,0,0,0]), (-1, [0,1,1,0,0]), (1, [1,0,0,0,1]), (1, [1,1,1,0,0]), (1, [1,2,2,0,2]), (-1, [1,1,1,0,2])]),
    ((4,0), [(-2, [0,1,0,0,0]), (1, [1,1,1,0,1]), (-1, [0,0,0,1,0]), (1, [1,0,1,1,1]), (1, [0,1,0,1,1]), (1, [0,1,1,1,0]), (-1, [1,0,0,0,1]), (1, [1,2,0,0,0]), (-1, [0,1,2,1,1])]),
    ((4,1), [(1, [0,1,0,0,0]), (1, [0,1,1,1,1]), (-2, [1,1,1,0,1]), (1, [0,0,0,1,0]), (-1, [1,0,1,1,1]), (-1, [0,1,0,1,1]), (-1, [0,1,1,0,0]), (-1, [0,1,1,1,0]), (1, [1,0,0,0,1]), (1, [1,1,1,0,0]), (-1, [1,2,0,0,0]), (1, [1,2,1,0,1]), (1, [0,1,2,0,0])]),
    ((4,2), [(1, [0,1,0,0,0]), (-1, [0,1,1,1,1]), (-1, [1,0,0,0,0]), (1, [1,0,0,0,1]), (1, [1,1,1,0,0]), (-1, [1,2,1,0,1]), (1, [1,2,2,0,2]), (-1, [0,1,2,0,0]), (1, [0,1,2,1,1]), (-1, [1,1,1,0,2])]),
    ((4,3), [(-1, [0,1,1,1,1]), (1, [1,0,0,0,0]), (1, [0,1,1,1,0]), (-1, [1,0,0,0,1]), (-1, [1,1,1,0,0]), (1, [1,1,1,0,2])])],
   [(0, [(1, [0,1,1,1,1], 0)]),
    (1, [(1, [0,0,0,0,0], 0), (-1, [0,1,0,0,0], 0)]),
    (2, [(-1, [0,1,1,1,1], 0), (1, [0,1,0,1,1], 0)]),
    (3, [(1, [1,1,1,0,1], 0)]),
    (4, [(1, [0,1,0,0,0], 0), (-1, [1,1,1,0,1], 0), (-1, [0,1,0,1,1], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 3 1 2], [(0,1), (2,1)],
   [((0,2), [(-1, [0,0,0,1]), (1, [0,1,1,2])]),
    ((0,3), [(1, [0,1,1,1]), (1, [0,0,0,1]), (-1, [0,1,1,2])]),
    ((1,0), [(1, [0,1,0,0]), (1, [1,0,0,0]), (-1, [1,2,0,0])]),
    ((1,2), [(-2, [0,1,0,0]), (-1, [0,0,0,1]), (1, [0,2,0,1]), (-1, [1,0,0,0]), (1, [1,0,1,1]), (1, [1,2,0,0])]),
    ((1,3), [(1, [0,1,0,0]), (1, [0,0,0,1]), (-1, [0,2,0,1])]),
    ((2,0), [(-1, [0,1,0,0]), (1, [0,0,0,1]), (1, [0,1,1,0]), (-1, [1,1,1,0]), (1, [1,2,0,0]), (-1, [0,1,1,2])]),
    ((2,3), [(-1, [0,1,0,0]), (-1, [0,1,1,1]), (-1, [0,0,0,1]), (1, [0,2,0,1]), (1, [0,1,1,2])]),
    ((3,0), [(-1, [0,0,0,1]), (-1, [0,1,1,0]), (1, [1,1,1,0]), (1, [0,1,1,2])]),
    ((3,1), [(1, [0,1,0,0])]),
    ((3,2), [(-1, [0,1,0,0]), (1, [0,0,0,1]), (1, [0,1,1,0]), (-1, [0,1,1,2])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(-1, [0,0,0,0], 0), (1, [0,1,0,0], 0), (-1, [0,1,1,1], 0), (1, [0,0,0,1], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨5, [Fac.OT 0 1 2, Fac.OT 3 1 4], [(0,1), (3,1)],
   [((0,2), [(1, [0,1,0,0,0]), (1, [0,0,0,1,0]), (-1, [0,1,0,0,1]), (1, [1,0,0,0,0]), (-1, [1,0,1,1,1]), (1, [0,1,0,0,2]), (1, [0,1,0,1,1]), (2, [0,1,2,0,0]), (-1, [0,2,0,1,0]), (-1, [1,1,1,0,0]), (-1, [1,2,0,1,1]), (-1, [0,1,2,1,1])]),
    ((0,3), [(-1, [0,1,1,0,1]), (1, [0,2,2,1,2])]),
    ((0,4), [(-1, [0,1,0,0,0]), (1, [0,1,1,1,1]), (-1, [0,0,0,1,0]), (1, [0,1,0,0,1]), (1, [0,1,1,0,1]), (-1, [1,0,0,0,0]), (1, [1,0,1,1,1]), (-1, [0,1,0,0,2]), (-1, [0,1,0,1,1]), (-2, [0,1,2,0,0]), (1, [0,2,0,1,0]), (-1, [0,2,2,1,2]), (1, [1,1,1,0,0]), (1, [1,2,0,1,1]), (1, [0,1,2,1,1])]),
    ((1,0), [(-1, [0,1,0,0,0]), (-1, [0,0,0,1,0]), (1, [0,1,0,0,1]), (1, [0,1,1,0,0]), (1, [1,0,1,1,1]), (-1, [0,1,0,0,2]), (-1, [0,1,2,0,0]), (1, [0,2,0,1,0])]),
    ((1,2), [(-1, [0,1,1,0,0]), (1, [0,1,2,0,0])]),
    ((1,3), [(1, [0,1,0,0,0]), (1, [0,0,0,1,0]), (-1, [0,2,0,1,0])]),
    ((1,4), [(-1, [0,1,0,0,1]), (1, [0,1,0,0,2])]),
    ((2,0), [(-1, [0,1,0,1,1]), (-1, [0,1,2,0,0]), (1, [1,2,0,1,1]), (1, [0,1,2,1,1])]),
    ((2,1), [(2, [0,1,0,0,0]), (-1, [0,1,1,1,1]), (1, [0,0,0,1,0]), (-1, [0,1,0,0,1]), (1, [1,0,0,0,0]), (-1, [1,0,1,1,1]), (1, [0,1,0,0,2]), (1, [0,1,0,1,1]), (1, [0,1,2,0,0]), (-1, [0,2,0,1,0]), (-1, [1,1,1,0,0]), (-1, [1,2,0,1,1])]),
    ((2,3), [(-1, [0,1,0,0,0]), (-1, [0,1,0,0,1]), (1, [0,1,1,0,1]), (1, [0,1,0,0,2]), (1, [0,1,0,1,1]), (1, [0,1,2,0,0]), (-1, [0,1,1,0,2]), (-1, [0,1,2,1,1])]),
    ((2,4), [(1, [0,1,0,0,1]), (-1, [0,1,1,0,1]), (-1, [0,1,0,0,2]), (1, [0,1,1,0,2])]),
    ((3,0), [(1, [0,1,1,1,1]), (1, [1,1,1,0,1]), (-1, [0,2,2,1,2])]),
    ((3,2), [(1, [0,1,0,0,0]), (-1, [0,1,1,1,1]), (-1, [0,1,0,0,2]), (-1, [0,1,2,0,0]), (1, [0,1,1,0,2]), (1, [0,1,2,1,1])]),
    ((3,4), [(-1, [0,1,0,0,0]), (1, [0,1,0,0,2]), (1, [0,1,2,0,0]), (1, [0,2,2,1,2]), (-1, [0,1,1,0,2]), (-1, [0,1,2,1,1])]),
    ((4,0), [(1, [0,1,0,0,0]), (-1, [0,1,1,1,1]), (-1, [1,1,1,0,1]), (1, [0,0,0,1,0]), (-1, [0,1,0,0,1]), (-1, [0,1,1,0,0]), (1, [1,0,0,0,0]), (-1, [1,0,1,1,1]), (1, [0,1,0,0,2]), (1, [0,1,0,1,1]), (2, [0,1,2,0,0]), (-1, [0,2,0,1,0]), (1, [0,2,2,1,2]), (-1, [1,2,0,1,1]), (-1, [0,1,2,1,1])]),
    ((4,1), [(-1, [0,1,0,0,0]), (1, [0,1,1,1,1]), (-1, [0,0,0,1,0]), (1, [0,1,0,0,1]), (-1, [1,0,0,0,0]), (1, [1,0,1,1,1]), (-1, [0,1,0,0,2]), (-1, [0,1,0,1,1]), (-1, [0,1,2,0,0]), (1, [0,2,0,1,0]), (1, [1,1,1,0,0]), (1, [1,2,0,1,1])]),
    ((4,2), [(-1, [0,1,0,0,0]), (1, [0,1,1,0,0]), (1, [0,1,0,0,2]), (-1, [0,1,1,0,2])]),
    ((4,3), [(1, [0,1,0,0,1]), (-1, [0,1,0,0,2]), (-1, [0,1,0,1,1]), (-1, [0,1,2,0,0]), (1, [0,2,0,1,0]), (-1, [0,2,2,1,2]), (1, [0,1,1,0,2]), (1, [0,1,2,1,1])])],
   [(0, [(1, [0,1,1,1,1], 0)]),
    (1, [(1, [0,0,0,0,0], 0), (-1, [0,1,0,0,0], 0)]),
    (2, [(-1, [0,1,1,1,1], 0), (-1, [1,1,1,0,1], 0), (1, [0,1,0,0,1], 0)]),
    (3, [(1, [1,1,1,0,1], 0)]),
    (4, [(1, [0,1,0,0,0], 0), (-1, [0,1,0,0,1], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 3 2 0], [(0,1), (0,2)],
   [((0,3), [(-1, [0,1,1,0]), (1, [0,2,2,1])]),
    ((1,0), [(-1, [0,1,0,0]), (-1, [0,0,0,1]), (1, [0,1,0,1]), (-1, [0,1,2,1]), (1, [0,2,2,1]), (1, [1,0,1,1])]),
    ((1,2), [(-1, [0,1,1,0]), (1, [0,1,2,0])]),
    ((1,3), [(1, [0,1,0,0]), (1, [0,1,1,0]), (1, [0,0,0,1]), (-1, [0,1,0,1]), (-1, [0,1,2,0]), (1, [0,1,2,1]), (-1, [0,2,2,1])]),
    ((2,0), [(1, [0,1,0,0]), (-1, [0,1,1,0]), (-1, [0,1,0,1]), (1, [0,1,2,1]), (-1, [1,0,1,1]), (1, [1,0,0,1])]),
    ((2,1), [(1, [0,1,0,0]), (1, [0,1,1,0]), (-1, [0,1,2,0]), (1, [0,1,2,1]), (-1, [0,2,2,1])]),
    ((2,3), [(-1, [0,1,0,0]), (1, [0,1,0,1]), (1, [0,1,2,0]), (-1, [0,1,2,1])]),
    ((3,0), [(-1, [0,1,1,0]), (1, [1,1,1,0])]),
    ((3,1), [(-1, [0,1,1,0]), (1, [0,1,2,0]), (-1, [0,1,2,1]), (1, [0,2,2,1])]),
    ((3,2), [(2, [0,1,1,0]), (-1, [0,1,2,0]), (1, [0,1,2,1]), (-1, [0,2,2,1])])],
   [(0, [(-1, [0,0,0,0], 0), (1, [0,1,1,0], 0), (1, [0,0,0,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(1, [0,1,0,0], 0), (-1, [0,1,1,0], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.OT 3 2 1], [(0,1), (1,2)],
   [((0,2), [(-1, [0,0,0,1]), (1, [0,1,1,2])]),
    ((0,3), [(1, [0,1,1,1]), (1, [0,0,0,1]), (-1, [0,1,1,2])]),
    ((1,0), [(1, [0,1,1,1]), (1, [0,0,0,1]), (1, [0,1,1,0]), (-1, [0,1,2,1]), (1, [1,0,1,0]), (-1, [1,1,1,0]), (-1, [0,1,1,2])]),
    ((1,3), [(-1, [0,1,0,1]), (1, [0,1,0,2])]),
    ((2,0), [(-1, [0,1,1,1]), (1, [0,1,2,1]), (1, [1,0,0,0]), (-1, [1,0,1,0])]),
    ((2,1), [(-1, [0,0,0,1]), (1, [0,1,0,2])]),
    ((2,3), [(-1, [0,1,1,1]), (1, [0,1,0,1]), (-1, [0,1,0,2]), (1, [0,1,1,2])]),
    ((3,0), [(-1, [0,0,0,1]), (-1, [0,1,1,0]), (1, [1,1,1,0]), (1, [0,1,1,2])]),
    ((3,1), [(1, [0,1,1,1]), (1, [0,0,0,1]), (1, [0,1,1,0]), (-1, [0,1,2,1]), (-1, [0,1,1,2])]),
    ((3,2), [(-1, [0,1,1,1]), (1, [0,1,2,1])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,1], 0), (-1, [0,1,0,1], 0)]),
    (2, [(-1, [0,1,1,1], 0), (1, [0,1,0,1], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨5, [Fac.OT 0 1 2, Fac.OT 3 2 4], [(0,1), (3,2)],
   [((0,2), [(1, [0,1,1,1,1]), (-1, [1,1,1,0,1]), (1, [0,0,0,1,0]), (1, [0,1,1,0,0]), (-1, [0,1,1,0,1]), (-1, [1,0,1,1,1]), (-1, [0,1,0,1,0]), (-1, [0,1,2,1,1]), (1, [1,0,1,0,0]), (-1, [1,1,1,0,0]), (1, [1,2,1,0,1]), (1, [0,1,2,0,2])]),
    ((0,3), [(-1, [0,1,1,0,1]), (1, [0,2,2,1,2])]),
    ((0,4), [(1, [1,1,1,0,1]), (-1, [0,0,0,1,0]), (-1, [0,1,1,0,0]), (2, [0,1,1,0,1]), (1, [1,0,1,1,1]), (1, [0,1,0,1,0]), (1, [0,1,2,1,1]), (-1, [0,2,2,1,2]), (-1, [1,0,1,0,0]), (1, [1,1,1,0,0]), (-1, [1,2,1,0,1]), (-1, [0,1,2,0,2])]),
    ((1,0), [(1, [1,1,1,0,1]), (-1, [0,0,0,1,0]), (1, [0,1,1,0,1]), (1, [1,0,1,1,1]), (1, [0,1,0,1,0]), (-1, [1,2,1,0,1]), (-1, [0,1,2,0,2])]),
    ((1,2), [(-1, [0,1,1,0,0]), (1, [0,1,2,0,0])]),
    ((1,3), [(-1, [1,1,1,0,1]), (1, [0,0,0,1,0]), (-1, [0,1,0,1,0]), (1, [1,2,1,0,1])]),
    ((1,4), [(1, [0,1,1,0,0]), (-1, [0,1,1,0,1]), (-1, [0,1,2,0,0]), (1, [0,1,2,0,2])]),
    ((2,0), [(-1, [0,1,1,1,1]), (1, [1,0,0,0,0]), (1, [0,1,2,1,1]), (-1, [1,0,1,0,0])]),
    ((2,1), [(1, [0,1,0,0,0]), (-1, [1,1,1,0,1]), (1, [0,0,0,1,0]), (1, [0,1,1,0,0]), (-1, [0,1,1,0,1]), (-1, [1,0,1,1,1]), (-1, [0,1,0,1,0]), (-1, [0,1,2,0,0]), (1, [1,0,1,0,0]), (-1, [1,1,1,0,0]), (1, [1,2,1,0,1]), (1, [0,1,2,0,2])]),
    ((2,3), [(-1, [0,1,0,0,0]), (1, [0,1,1,0,0]), (1, [0,1,0,1,1]), (-1, [0,1,2,1,1]), (-1, [0,1,1,0,2]), (1, [0,1,2,0,2])]),
    ((2,4), [(-1, [0,1,1,0,0]), (1, [0,1,2,0,0]), (1, [0,1,1,0,2]), (-1, [0,1,2,0,2])]),
    ((3,0), [(1, [0,1,1,1,1]), (1, [1,1,1,0,1]), (-1, [0,2,2,1,2])]),
    ((3,1), [(1, [0,1,0,0,0]), (1, [1,1,1,0,1]), (-1, [1,2,1,0,1])]),
    ((3,4), [(-1, [0,1,0,0,0]), (-1, [0,1,1,1,1]), (-1, [1,1,1,0,1]), (1, [0,2,2,1,2]), (1, [1,2,1,0,1])]),
    ((4,0), [(-2, [1,1,1,0,1]), (1, [0,0,0,1,0]), (-1, [0,1,1,0,1]), (-1, [1,0,1,1,1]), (-1, [0,1,0,1,0]), (-1, [0,1,2,1,1]), (1, [0,2,2,1,2]), (1, [1,0,1,0,0]), (1, [1,2,1,0,1]), (1, [0,1,2,0,2])]),
    ((4,1), [(-1, [0,1,0,0,0]), (-1, [0,0,0,1,0]), (-1, [0,1,1,0,0]), (1, [0,1,1,0,1]), (1, [1,0,1,1,1]), (1, [0,1,0,1,0]), (1, [0,1,2,0,0]), (-1, [1,0,1,0,0]), (1, [1,1,1,0,0]), (-1, [0,1,2,0,2])]),
    ((4,2), [(-1, [0,1,1,1,1]), (1, [0,1,1,0,0]), (-1, [0,1,2,0,0]), (1, [0,1,2,1,1])]),
    ((4,3), [(1, [0,1,0,0,0]), (1, [1,1,1,0,1]), (-1, [0,1,1,0,0]), (1, [0,1,1,0,1]), (1, [0,1,0,1,0]), (-1, [0,1,0,1,1]), (1, [0,1,2,1,1]), (-1, [0,2,2,1,2]), (-1, [1,2,1,0,1]), (1, [0,1,1,0,2]), (-1, [0,1,2,0,2])])],
   [(0, [(1, [0,1,1,1,1], 0)]),
    (1, [(1, [0,0,0,0,0], 0), (-1, [0,1,0,0,0], 0)]),
    (2, [(1, [0,1,0,0,0], 0), (-1, [0,1,1,0,0], 0)]),
    (3, [(1, [1,1,1,0,1], 0)]),
    (4, [(-1, [0,1,1,1,1], 0), (-1, [1,1,1,0,1], 0), (1, [0,1,1,0,0], 0)])]⟩,
  ⟨5, [Fac.OT 0 1 2, Fac.OT 3 4 0], [(0,1), (0,4)],
   [((0,2), [(-1, [0,0,0,0,1]), (1, [0,1,1,0,1]), (1, [0,1,1,1,2]), (-1, [0,2,2,1,2])]),
    ((0,3), [(-1, [0,1,1,0,1]), (1, [0,2,2,1,2])]),
    ((1,0), [(1, [0,1,0,0,1]), (1, [1,0,1,1,1]), (-1, [0,1,0,0,2]), (1, [0,1,0,1,0]), (1, [0,1,1,0,0]), (-1, [0,1,0,2,0]), (-1, [0,1,2,0,0])]),
    ((1,2), [(-1, [0,1,1,0,0]), (1, [0,1,2,0,0])]),
    ((1,3), [(-1, [0,1,0,1,0]), (1, [0,1,0,2,0])]),
    ((1,4), [(-1, [0,1,0,0,1]), (1, [0,1,0,0,2])]),
    ((2,0), [(-1, [0,1,0,0,1]), (-1, [1,0,1,1,1]), (-1, [1,1,1,0,1]), (1, [0,1,0,0,2]), (-1, [0,1,0,1,0]), (-1, [0,1,1,0,0]), (-1, [0,1,1,1,2]), (1, [0,2,2,1,2]), (1, [0,1,0,2,0]), (1, [0,1,2,0,0]), (1, [1,0,0,0,1])]),
    ((2,1), [(-1, [0,0,0,0,1]), (-1, [0,1,0,0,0]), (-1, [0,0,0,1,0]), (1, [0,1,0,0,2]), (1, [0,1,0,2,0])]),
    ((2,3), [(-1, [0,0,0,0,1]), (1, [0,1,1,0,1]), (1, [0,1,0,1,0]), (-1, [0,2,2,1,2]), (1, [0,0,0,1,2]), (-1, [0,1,0,2,0])]),
    ((2,4), [(1, [0,0,0,0,1]), (1, [0,0,0,1,0]), (1, [0,1,0,0,1]), (-1, [0,1,1,0,1]), (-1, [0,1,0,0,2]), (1, [0,1,1,0,0]), (-1, [0,1,1,1,0]), (1, [0,1,1,1,2]), (-1, [0,0,0,1,2])]),
    ((3,0), [(-1, [0,0,0,0,1]), (1, [1,1,1,0,1]), (1, [0,1,1,1,2]), (-1, [0,2,2,1,2])]),
    ((3,1), [(1, [0,1,0,0,0]), (1, [0,0,0,1,0]), (-1, [0,1,0,2,0])]),
    ((3,2), [(1, [0,0,0,0,1]), (-1, [0,1,0,0,0]), (-1, [0,1,1,0,1]), (1, [0,1,1,0,0]), (-1, [0,1,1,1,0]), (1, [0,2,2,1,2]), (-1, [0,0,0,1,2]), (1, [0,1,0,2,0])]),
    ((3,4), [(-1, [0,0,0,1,0]), (1, [0,1,1,0,1]), (-1, [0,1,1,0,0]), (1, [0,1,1,1,0]), (-1, [0,1,1,1,2]), (1, [0,0,0,1,2])]),
    ((4,0), [(-1, [0,0,0,0,1]), (1, [1,1,1,1,0]), (-1, [0,1,1,1,0]), (1, [0,1,1,1,2])]),
    ((4,1), [(1, [0,0,0,0,1]), (1, [0,1,0,0,0]), (-1, [0,1,0,0,2])]),
    ((4,2), [(-1, [0,0,0,0,1]), (-1, [0,1,0,0,0]), (-1, [0,0,0,1,0]), (1, [0,1,0,0,2]), (1, [0,1,1,1,0]), (-1, [0,1,1,1,2]), (1, [0,0,0,1,2])]),
    ((4,3), [(1, [0,0,0,0,1]), (1, [0,0,0,1,0]), (-1, [0,0,0,1,2])])],
   [(0, [(-1, [0,0,0,0,0], 0), (1, [0,0,0,1,0], 0), (1, [0,1,1,0,1], 0)]),
    (1, [(1, [0,0,0,0,0], 0), (-1, [0,1,0,0,0], 0)]),
    (2, [(-1, [0,0,0,0,0], 0), (1, [0,0,0,0,1], 0), (1, [0,1,0,0,0], 0), (-1, [0,1,1,0,1], 0)]),
    (3, [(1, [0,0,0,0,0], 0), (-1, [0,0,0,1,0], 0)]),
    (4, [(1, [0,0,0,0,0], 0), (-1, [0,0,0,0,1], 0)])]⟩,
  ⟨5, [Fac.OT 0 1 2, Fac.OT 3 4 1], [(0,1), (1,4)],
   [((0,2), [(-1, [0,0,0,0,1]), (-1, [0,1,1,1,1]), (-1, [0,0,0,1,0]), (1, [0,1,1,1,2]), (1, [0,1,1,2,1])]),
    ((0,3), [(1, [0,1,1,1,1]), (1, [0,0,0,1,0]), (-1, [0,1,1,2,1])]),
    ((0,4), [(1, [0,0,0,0,1]), (1, [0,1,1,1,1]), (-1, [0,1,1,1,2])]),
    ((1,0), [(1, [0,1,1,1,1]), (1, [0,0,0,1,0]), (-1, [1,1,1,0,1]), (-1, [0,1,0,1,0]), (1, [0,1,0,1,1]), (1, [0,1,1,0,1]), (1, [0,1,1,1,0]), (-1, [0,1,1,1,2]), (1, [1,0,1,0,1]), (-1, [0,1,1,2,1]), (-1, [0,1,2,1,1])]),
    ((1,2), [(-1, [0,0,0,0,1]), (-1, [0,1,1,1,1]), (-1, [0,0,0,1,0]), (1, [0,1,0,0,1]), (2, [0,1,0,1,0]), (-1, [0,1,0,1,1]), (-1, [0,1,1,0,1]), (-1, [0,1,1,1,0]), (1, [0,1,1,1,2]), (1, [0,0,0,1,2]), (-1, [0,1,0,1,2]), (-1, [0,1,0,2,0]), (1, [0,1,1,2,1]), (1, [0,1,2,1,1])]),
    ((1,3), [(-1, [0,1,0,1,0]), (1, [0,1,0,2,0])]),
    ((2,0), [(1, [0,0,0,0,1]), (-1, [0,1,1,1,1]), (1, [1,0,0,0,0]), (-1, [1,1,1,1,0]), (1, [0,1,0,1,0]), (-1, [0,1,0,1,1]), (-1, [1,0,1,0,1]), (1, [0,1,2,1,1])]),
    ((2,1), [(-1, [0,1,0,1,0]), (-1, [0,0,0,1,2]), (1, [0,1,0,1,2]), (1, [0,1,0,2,0])]),
    ((2,3), [(-1, [0,0,0,0,1]), (-1, [0,1,1,1,1]), (-1, [0,0,0,1,0]), (1, [0,1,0,1,0]), (1, [0,0,0,1,2]), (-1, [0,1,0,2,0]), (1, [0,1,1,2,1])]),
    ((2,4), [(-1, [0,1,1,1,1]), (1, [0,1,0,1,1]), (1, [0,1,1,1,2]), (-1, [0,1,0,1,2])]),
    ((3,0), [(-1, [0,0,0,1,0]), (1, [1,1,1,0,1]), (-1, [0,1,1,0,1]), (1, [0,1,1,2,1])]),
    ((3,1), [(-1, [0,0,0,0,1]), (1, [0,1,0,0,1]), (1, [0,1,0,1,0]), (1, [0,0,0,1,2]), (-1, [0,1,0,1,2]), (-1, [0,1,0,2,0])]),
    ((3,2), [(1, [0,0,0,0,1]), (1, [0,0,0,1,0]), (-1, [0,1,0,0,1]), (-1, [0,1,0,1,0]), (1, [0,1,0,1,1]), (1, [0,1,1,0,1]), (-1, [0,0,0,1,2]), (1, [0,1,0,2,0]), (-1, [0,1,1,2,1])]),
    ((3,4), [(-1, [0,1,0,1,1]), (1, [0,1,0,1,2])]),
    ((4,0), [(-1, [0,0,0,0,1]), (1, [1,1,1,1,0]), (-1, [0,1,1,1,0]), (1, [0,1,1,1,2])]),
    ((4,1), [(-1, [0,0,0,1,0]), (1, [0,1,0,1,0]), (1, [0,0,0,1,2]), (-1, [0,1,0,1,2])]),
    ((4,2), [(-1, [0,1,0,1,0]), (1, [0,1,1,1,0]), (-1, [0,1,1,1,2]), (1, [0,1,0,1,2])]),
    ((4,3), [(1, [0,0,0,0,1]), (1, [0,0,0,1,0]), (-1, [0,0,0,1,2])])],
   [(0, [(1, [0,1,1,1,1], 0)]),
    (1, [(1, [0,0,0,0,1], 0), (-1, [0,1,0,0,1], 0)]),
    (2, [(-1, [0,0,0,0,0], 0), (-1, [0,1,1,1,1], 0), (1, [0,0,0,1,0], 0), (1, [0,1,0,0,1], 0)]),
    (3, [(1, [0,0,0,0,0], 0), (-1, [0,0,0,1,0], 0)]),
    (4, [(1, [0,0,0,0,0], 0), (-1, [0,0,0,0,1], 0)])]⟩,
  ⟨5, [Fac.OT 0 1 2, Fac.OT 3 4 2], [(0,1), (2,4)],
   [((0,2), [(-1, [0,0,0,0,1]), (-1, [0,1,1,1,1]), (-1, [0,0,0,1,0]), (1, [0,1,1,1,2]), (1, [0,1,1,2,1])]),
    ((0,3), [(1, [0,1,1,1,1]), (1, [0,0,0,1,0]), (-1, [0,1,1,2,1])]),
    ((0,4), [(1, [0,0,0,0,1]), (1, [0,1,1,1,1]), (-1, [0,1,1,1,2])]),
    ((1,0), [(1, [0,1,1,1,1]), (1, [1,0,1,1,1]), (-1, [0,1,2,2,2])]),
    ((1,2), [(-1, [0,1,1,1,1]), (1, [0,1,0,0,1]), (-1, [0,1,0,0,2]), (1, [0,1,0,1,0]), (-1, [0,1,0,2,0]), (1, [0,1,2,2,2])]),
    ((1,3), [(-1, [0,1,0,1,0]), (1, [0,1,0,2,0])]),
    ((1,4), [(-1, [0,1,0,0,1]), (1, [0,1,0,0,2])]),
    ((2,0), [(1, [0,0,0,0,1]), (-1, [0,1,1,1,1]), (1, [0,0,0,1,0]), (1, [1,0,0,0,0]), (-1, [1,0,1,1,1]), (-1, [1,1,1,0,1]), (-1, [1,1,1,1,0]), (1, [0,1,1,0,1]), (1, [0,1,1,1,0]), (-1, [0,1,1,1,2]), (-1, [0,1,1,2,1]), (1, [0,1,2,2,2])]),
    ((2,1), [(-1, [0,0,0,0,1]), (-1, [0,1,0,0,0]), (-1, [0,0,0,1,0]), (1, [0,1,0,0,2]), (1, [0,1,0,2,0])]),
    ((2,3), [(-1, [0,0,0,0,1]), (-1, [0,1,1,1,1]), (-1, [0,0,0,1,0]), (1, [0,1,0,1,0]), (1, [0,0,0,1,2]), (-1, [0,1,0,2,0]), (1, [0,1,1,2,1])]),
    ((3,0), [(-1, [0,0,0,1,0]), (1, [1,1,1,0,1]), (-1, [0,1,1,0,1]), (1, [0,1,1,2,1])]),
    ((3,1), [(1, [0,1,0,0,0]), (1, [0,0,0,1,0]), (-1, [0,1,0,2,0])]),
    ((3,2), [(-1, [0,1,0,0,0]), (1, [0,1,1,1,1]), (-1, [0,1,0,0,1]), (1, [0,1,0,0,2]), (1, [0,1,1,0,1]), (-1, [0,1,1,1,2]), (1, [0,1,0,2,0]), (-1, [0,1,1,2,1])]),
    ((3,4), [(-1, [0,1,1,1,1]), (1, [0,1,0,0,1]), (-1, [0,1,0,0,2]), (1, [0,1,1,1,2])]),
    ((4,0), [(-1, [0,0,0,0,1]), (1, [1,1,1,1,0]), (-1, [0,1,1,1,0]), (1, [0,1,1,1,2])]),
    ((4,1), [(1, [0,0,0,0,1]), (1, [0,1,0,0,0]), (-1, [0,1,0,0,2])]),
    ((4,2), [(-1, [0,0,0,0,1]), (-1, [0,1,0,0,0]), (-1, [0,0,0,1,0]), (1, [0,1,0,0,2]), (1, [0,1,1,1,0]), (-1, [0,1,1,1,2]), (1, [0,0,0,1,2])]),
    ((4,3), [(1, [0,0,0,0,1]), (1, [0,0,0,1,0]), (-1, [0,0,0,1,2])])],
   [(0, [(1, [0,1,1,1,1], 0)]),
    (1, [(1, [0,0,0,0,0], 0), (-1, [0,1,0,0,0], 0)]),
    (2, [(-2, [0,0,0,0,0], 0), (1, [0,0,0,0,1], 0), (1, [0,1,0,0,0], 0), (-1, [0,1,1,1,1], 0), (1, [0,0,0,1,0], 0)]),
    (3, [(1, [0,0,0,0,0], 0), (-1, [0,0,0,1,0], 0)]),
    (4, [(1, [0,0,0,0,0], 0), (-1, [0,0,0,0,1], 0)])]⟩,
  ⟨6, [Fac.OT 0 1 2, Fac.OT 3 4 5], [(0,1), (3,4)],
   [((0,2), [(-2, [0,1,0,0,0,0]), (-1, [0,0,0,1,0,0]), (-1, [0,0,0,0,1,1]), (1, [0,1,0,0,1,1]), (1, [0,1,0,1,0,0]), (1, [0,1,1,0,0,0]), (-1, [0,1,2,1,1,1]), (1, [0,1,2,2,2,2])]),
    ((0,3), [(-1, [0,1,1,0,1,1]), (1, [0,2,2,1,2,2])]),
    ((0,4), [(1, [0,0,0,0,1,0]), (1, [0,1,1,1,1,1]), (-1, [0,1,1,1,2,1])]),
    ((0,5), [(-1, [0,0,0,0,1,0]), (2, [0,1,0,0,0,0]), (1, [0,0,0,1,0,0]), (1, [0,1,1,0,1,1]), (1, [0,0,0,0,1,1]), (-1, [0,1,0,0,1,1]), (-1, [0,1,0,1,0,0]), (-1, [0,1,1,0,0,0]), (1, [0,1,1,1,2,1]), (-1, [0,2,2,1,2,2]), (1, [0,1,2,1,1,1]), (-1, [0,1,2,2,2,2])]),
    ((1,0), [(1, [0,1,1,1,1,1]), (1, [1,0,1,1,1,1]), (-1, [0,1,2,2,2,2])]),
    ((1,2), [(-1, [0,1,1,0,0,0]), (1, [0,1,2,0,0,0])]),
    ((1,3), [(-1, [1,1,1,0,1,1]), (1, [0,0,0,1,0,0]), (-1, [0,1,0,1,0,0]), (1, [1,2,1,0,1,1])]),
    ((1,4), [(-1, [0,1,0,0,1,0]), (1, [0,1,0,0,2,0])]),
    ((1,5), [(-1, [0,1,1,1,1,1]), (1, [1,1,1,0,1,1]), (-1, [0,0,0,1,0,0]), (1, [0,1,0,0,1,0]), (-1, [0,1,0,0,2,0]), (1, [0,1,0,1,0,0]), (1, [0,1,1,0,0,0]), (-1, [1,2,1,0,1,1]), (-1, [0,1,2,0,0,0]), (1, [0,1,2,2,2,2])]),
    ((2,0), [(2, [0,1,0,0,0,0]), (-2, [0,1,1,1,1,1]), (1, [0,0,0,1,0,0]), (1, [1,0,0,0,0,0]), (-1, [1,0,1,1,1,1]), (-1, [1,1,1,1,0,1]), (1, [0,0,0,0,1,1]), (-1, [0,1,0,0,1,1]), (-1, [0,1,0,1,0,0]), (-1, [0,1,1,0,0,0]), (1, [0,1,1,0,1,0]), (1, [0,1,1,1,0,1]), (-1, [1,1,1,0,1,0]), (1, [0,1,2,1,1,1])]),
    ((2,1), [(-1, [0,1,0,0,0,0]), (-1, [0,1,1,1,1,1]), (-1, [0,0,0,1,0,0]), (-1, [0,0,0,0,1,1]), (1, [0,1,0,0,1,1]), (1, [0,1,0,1,0,0]), (1, [0,1,1,0,0,0]), (-1, [0,1,2,0,0,0]), (1, [0,1,2,2,2,2])]),
    ((2,3), [(-2, [0,0,0,0,1,0]), (1, [0,1,0,0,0,0]), (-1, [0,1,1,1,1,1]), (2, [1,1,1,0,1,1]), (-1, [0,0,0,1,0,0]), (1, [0,1,1,0,1,1]), (1, [0,0,0,0,1,1]), (-1, [0,1,0,0,1,1]), (1, [0,1,0,1,1,1]), (-1, [0,1,1,0,0,0]), (1, [0,1,1,0,1,0]), (1, [0,1,1,1,0,1]), (-1, [0,2,2,1,2,2]), (-1, [1,2,1,0,1,1]), (1, [0,0,0,1,2,0]), (-1, [1,1,1,0,1,2])]),
    ((2,4), [(1, [0,0,0,0,1,0]), (1, [0,0,0,1,0,0]), (1, [0,1,0,0,1,0]), (-1, [0,0,0,0,1,1]), (-1, [0,1,0,0,2,0]), (1, [0,1,1,0,0,0]), (-1, [0,1,1,0,1,0]), (-1, [0,1,1,1,0,1]), (1, [0,1,1,1,2,1]), (1, [0,0,0,0,1,2]), (-1, [0,0,0,1,2,0])]),
    ((2,5), [(1, [0,0,0,0,1,0]), (-2, [0,1,0,0,0,0]), (1, [0,1,1,1,1,1]), (-2, [1,1,1,0,1,1]), (-1, [0,1,0,0,1,0]), (-1, [0,1,1,0,1,1]), (1, [0,1,0,0,1,1]), (1, [0,1,0,0,2,0]), (-1, [0,1,1,1,2,1]), (1, [0,2,2,1,2,2]), (1, [1,2,1,0,1,1]), (-1, [0,0,0,0,1,2]), (1, [0,1,2,0,0,0]), (-1, [0,1,2,1,1,1]), (1, [1,1,1,0,1,2])]),
    ((3,0), [(1, [0,1,1,1,1,1]), (1, [1,1,1,0,1,1]), (-1, [0,2,2,1,2,2])]),
    ((3,1), [(1, [0,1,0,0,0,0]), (1, [1,1,1,0,1,1]), (-1, [1,2,1,0,1,1])]),
    ((3,2), [(2, [0,0,0,0,1,0]), (-1, [0,1,0,0,0,0]), (-2, [1,1,1,0,1,1]), (1, [0,0,0,1,0,0]), (-1, [0,0,0,0,1,1]), (1, [0,1,1,0,0,0]), (-1, [0,1,1,0,1,0]), (-1, [0,1,1,1,0,1]), (1, [0,2,2,1,2,2]), (1, [1,2,1,0,1,1]), (-1, [0,0,0,1,2,0]), (1, [1,1,1,0,1,2])]),
    ((3,5), [(-2, [0,0,0,0,1,0]), (-1, [0,1,1,1,1,1]), (1, [1,1,1,0,1,1]), (-1, [0,0,0,1,0,0]), (1, [0,0,0,0,1,1]), (-1, [0,1,1,0,0,0]), (1, [0,1,1,0,1,0]), (1, [0,1,1,1,0,1]), (1, [0,0,0,1,2,0]), (-1, [1,1,1,0,1,2])]),
    ((4,0), [(-1, [0,0,0,0,1,0]), (1, [1,1,1,1,0,1]), (-1, [0,1,1,1,0,1]), (1, [0,1,1,1,2,1])]),
    ((4,1), [(1, [0,0,0,0,1,0]), (1, [0,1,0,0,0,0]), (-1, [0,1,0,0,2,0])]),
    ((4,2), [(-1, [0,0,0,0,1,0]), (-1, [0,1,0,0,0,0]), (-1, [0,0,0,1,0,0]), (1, [0,0,0,0,1,1]), (1, [0,1,0,0,2,0]), (1, [0,1,1,1,0,1]), (-1, [0,1,1,1,2,1]), (-1, [0,0,0,0,1,2]), (1, [0,0,0,1,2,0])]),
    ((4,3), [(1, [0,0,0,0,1,0]), (1, [0,0,0,1,0,0]), (-1, [0,0,0,1,2,0])]),
    ((4,5), [(-1, [0,0,0,0,1,1]), (1, [0,0,0,0,1,2])]),
    ((5,0), [(1, [0,0,0,0,1,0]), (-2, [0,1,0,0,0,0]), (-1, [1,1,1,0,1,1]), (-1, [0,0,0,1,0,0]), (-1, [0,0,0,0,1,1]), (1, [0,1,0,0,1,1]), (1, [0,1,0,1,0,0]), (1, [0,1,1,0,0,0]), (-1, [0,1,1,0,1,0]), (-1, [0,1,1,1,2,1]), (1, [0,2,2,1,2,2]), (1, [1,1,1,0,1,0]), (-1, [0,1,2,1,1,1]), (1, [0,1,2,2,2,2])]),
    ((5,1), [(-1, [0,0,0,0,1,0]), (1, [0,1,1,1,1,1]), (-1, [1,1,1,0,1,1]), (1, [0,0,0,1,0,0]), (1, [0,0,0,0,1,1]), (-1, [0,1,0,0,1,1]), (1, [0,1,0,0,2,0]), (-1, [0,1,0,1,0,0]), (-1, [0,1,1,0,0,0]), (1, [1,2,1,0,1,1]), (1, [0,1,2,0,0,0]), (-1, [0,1,2,2,2,2])]),
    ((5,2), [(-1, [0,0,0,0,1,0]), (2, [0,1,0,0,0,0]), (-1, [0,1,1,1,1,1]), (2, [1,1,1,0,1,1]), (-1, [0,1,0,0,2,0]), (1, [0,1,1,0,1,0]), (1, [0,1,1,1,2,1]), (-1, [0,2,2,1,2,2]), (-1, [1,2,1,0,1,1]), (1, [0,0,0,0,1,2]), (-1, [0,1,2,0,0,0]), (1, [0,1,2,1,1,1]), (-1, [1,1,1,0,1,2])]),
    ((5,3), [(1, [0,0,0,0,1,0]), (-1, [0,1,0,0,0,0]), (1, [0,1,1,1,1,1]), (-1, [1,1,1,0,1,1]), (-1, [0,0,0,0,1,1]), (1, [0,1,0,0,1,1]), (1, [0,1,0,1,0,0]), (-1, [0,1,0,1,1,1]), (1, [0,1,1,0,0,0]), (-1, [0,1,1,0,1,0]), (-1, [0,1,1,1,0,1]), (1, [1,1,1,0,1,2])]),
    ((5,4), [(-1, [0,0,0,0,1,0]), (-1, [0,1,1,1,1,1]), (-1, [0,0,0,1,0,0]), (1, [0,0,0,0,1,1]), (-1, [0,1,1,0,0,0]), (1, [0,1,1,0,1,0]), (1, [0,1,1,1,0,1]), (-1, [0,0,0,0,1,2]), (1, [0,0,0,1,2,0])])],
   [(0, [(1, [0,1,1,1,1,1], 0)]),
    (1, [(1, [0,0,0,0,0,0], 0), (-1, [0,1,0,0,0,0], 0)]),
    (2, [(-1, [0,0,0,0,0,0], 0), (1, [0,1,0,0,0,0], 0), (-1, [0,1,1,1,1,1], 0), (-1, [1,1,1,0,1,1], 0), (1, [0,0,0,0,1,1], 0)]),
    (3, [(1, [1,1,1,0,1,1], 0)]),
    (4, [(1, [0,0,0,0,0,0], 0), (-1, [0,0,0,0,1,0], 0)]),
    (5, [(1, [0,0,0,0,1,0], 0), (-1, [0,0,0,0,1,1], 0)])]⟩,
  ⟨3, [Fac.NN 0 1, Fac.NN 0 2], [(0,1), (0,2)],
   [((1,0), [(1, [1,0,0]), (1, [1,0,1]), (-1, [2,0,1])]),
    ((1,2), [(-1, [1,0,0]), (1, [2,0,1])]),
    ((2,0), [(-1, [1,0,1]), (1, [2,0,1])]),
    ((2,1), [(1, [1,0,1]), (1, [1,1,0]), (-1, [2,0,1])])],
   [(0, [(1, [0,0,0], 0), (-1, [1,0,0], 0)]),
    (1, [(1, [1,0,1], 0)]),
    (2, [(1, [1,0,0], 0), (-1, [1,0,1], 0)])]⟩,
  ⟨4, [Fac.NN 0 1, Fac.NN 0 2], [(0,1), (0,2)],
   [((0,3), [(-1, [1,0,0,1]), (1, [1,0,0,2])]),
    ((1,0), [(-1, [0,0,0,1]), (1, [1,0,1,0]), (1, [1,0,0,2]), (-1, [2,0,1,0])]),
    ((1,2), [(-1, [1,0,1,0]), (-1, [1,0,0,2]), (1, [1,0,1,2]), (1, [2,0,1,0])]),
    ((1,3), [(1, [0,0,0,1]), (1, [1,0,1,1]), (-1, [1,0,1,2])]),
    ((2,0), [(-1, [1,0,1,0]), (1, [2,0,1,0])]),
    ((2,1), [(1, [1,0,1,1]), (1, [1,1,0,1]), (-1, [1,0,0,1]), (1, [1,0,1,0]), (1, [1,0,0,2]), (-1, [1,0,1,2]), (-1, [2,0,1,0])]),
    ((2,3), [(-1, [1,0,1,1]), (1, [1,0,0,1]), (-1, [1,0,0,2]), (1, [1,0,1,2])]),
    ((3,0), [(1, [0,0,0,1]), (1, [1,0,0,0]), (-1, [1,0,0,2])]),
    ((3,1), [(-1, [0,0,0,1]), (1, [1,1,1,0]), (-1, [1,0,1,0]), (1, [1,0,1,2])]),
    ((3,2), [(-1, [1,0,0,0]), (1, [1,0,1,0]), (1, [1,0,0,2]), (-1, [1,0,1,2])])],
   [(0, [(1, [0,0,0,0], 0), (-1, [1,0,0,0], 0)]),
    (1, [(1, [1,0,1,1], 0)]),
    (2, [(-1, [0,0,0,0], 0), (1, [0,0,0,1], 0), (1, [1,0,0,0], 0), (-1, [1,0,1,1], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨3, [Fac.OT 0 1 2, Fac.NN 0 2], [(0,1), (0,2)],
   [((1,0), [(1, [0,1,0]), (1, [1,0,0]), (-1, [1,2,0])]),
    ((1,2), [(-1, [0,1,0]), (-1, [1,0,0]), (1, [1,0,1]), (1, [1,2,0])]),
    ((2,0), [(-1, [0,1,0]), (1, [1,2,0])]),
    ((2,1), [(1, [0,1,0])])],
   [(0, [(1, [0,0,0], 0), (-1, [1,0,0], 0)]),
    (1, [(1, [0,0,0], 0), (-1, [0,1,0], 0)]),
    (2, [(-1, [0,0,0], 0), (1, [0,1,0], 0), (1, [1,0,0], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.NN 0 3], [(0,1), (0,3)],
   [((0,2), [(-1, [1,1,1,0]), (1, [1,2,2,0])]),
    ((1,0), [(1, [0,1,0,0]), (1, [1,0,0,0]), (-1, [1,2,0,0])]),
    ((1,2), [(-1, [0,1,1,0]), (1, [0,1,2,0])]),
    ((1,3), [(-1, [0,1,0,0]), (1, [0,1,1,0]), (-1, [1,0,0,0]), (1, [1,0,1,1]), (-1, [0,1,2,0]), (1, [1,2,0,0])]),
    ((2,0), [(-1, [0,1,0,0]), (1, [0,1,1,0]), (1, [1,2,0,0]), (-1, [1,2,2,0])]),
    ((2,1), [(1, [0,1,1,0]), (-1, [1,0,0,0]), (-1, [1,1,1,0]), (-1, [0,1,2,0]), (1, [1,0,1,0]), (1, [1,2,0,0])]),
    ((2,3), [(1, [0,1,0,0]), (-2, [0,1,1,0]), (-1, [1,0,1,1]), (1, [0,1,2,0]), (1, [1,0,0,1]), (-1, [1,2,0,0]), (1, [1,2,2,0])]),
    ((3,0), [(-1, [0,1,1,0]), (1, [1,2,2,0])]),
    ((3,1), [(1, [0,1,0,0]), (-1, [0,1,1,0]), (1, [1,0,0,0]), (1, [1,1,1,0]), (1, [0,1,2,0]), (-1, [1,0,1,0]), (-1, [1,2,0,0])]),
    ((3,2), [(-1, [0,1,0,0]), (2, [0,1,1,0]), (-1, [1,0,0,0]), (-1, [0,1,2,0]), (1, [1,0,1,0]), (1, [1,2,0,0]), (-1, [1,2,2,0])])],
   [(0, [(1, [0,0,0,0], 0), (-1, [1,0,0,0], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(1, [0,1,0,0], 0), (-1, [0,1,1,0], 0)]),
    (3, [(-1, [0,0,0,0], 0), (1, [0,1,1,0], 0), (1, [1,0,0,0], 0)])]⟩,
  ⟨3, [Fac.OT 0 1 2, Fac.NN 1 0], [(0,1), (1,0)],
   [((0,2), [(1, [0,1,1])]),
    ((1,2), [(-1, [0,1,1]), (1, [0,1,2])]),
    ((2,0), [(-1, [0,1,0]), (1, [1,2,0])]),
    ((2,1), [(1, [0,1,0])])],
   [(0, [(1, [0,1,1], 0)]),
    (1, [(1, [0,0,0], 0), (-1, [0,1,0], 0)]),
    (2, [(1, [0,1,0], 0), (-1, [0,1,1], 0)])]⟩,
  ⟨3, [Fac.OT 0 1 2, Fac.NN 1 2], [(0,1), (1,2)],
   [((0,2), [(1, [0,1,1])]),
    ((1,0), [(1, [0,1,0]), (1, [1,0,0]), (-1, [1,2,0])]),
    ((2,0), [(-1, [0,1,0]), (1, [1,2,0])]),
    ((2,1), [(1, [0,1,0])])],
   [(0, [(1, [0,1,1], 0)]),
    (1, [(1, [0,0,0], 0), (-1, [0,1,0], 0)]),
    (2, [(1, [0,1,0], 0), (-1, [0,1,1], 0)])]⟩,
  ⟨3, [Fac.NN 0 1, Fac.NN 2 1], [(0,1), (2,1)],
   [((0,2), [(-1, [1,0,1]), (1, [1,0,2])]),
    ((1,0), [(-1, [0,0,1]), (1, [1,0,2])]),
    ((1,2), [(1, [0,0,1]), (1, [1,0,1]), (-1, [1,0,2])]),
    ((2,0), [(1, [0,0,1]), (1, [1,0,0]), (-1, [1,0,2])])],
   [(0, [(1, [0,0,0], 0), (-1, [1,0,0], 0)]),
    (1, [(-1, [0,0,0], 0), (1, [0,0,1], 0), (1, [1,0,0], 0)]),
    (2, [(1, [0,0,0], 0), (-1, [0,0,1], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.NN 1 3], [(0,1), (1,3)],
   [((0,2), [(1, [0,1,1,1]), (1, [0,1,0,1]), (1, [0,1,2,0]), (-1, [0,1,2,1]), (-1, [0,2,0,1])]),
    ((0,3), [(-1, [0,1,0,1]), (-1, [0,1,2,0]), (1, [0,1,2,1]), (1, [0,2,0,1])]),
    ((1,0), [(-1, [0,1,0,1]), (1, [0,1,1,0]), (-1, [1,1,1,0]), (-1, [0,1,2,0]), (1, [0,2,0,1]), (1, [1,0,1,0])]),
    ((1,2), [(-1, [0,1,1,0]), (1, [0,1,2,0])]),
    ((2,0), [(-1, [0,1,1,1]), (1, [1,0,0,0]), (1, [0,1,2,1]), (-1, [1,0,1,0])]),
    ((2,1), [(1, [0,1,0,0]), (1, [0,1,0,1]), (-1, [0,2,0,1])]),
    ((2,3), [(-1, [0,1,0,0]), (1, [0,1,0,1]), (1, [0,1,2,0]), (-1, [0,1,2,1])]),
    ((3,0), [(1, [0,1,1,1]), (1, [0,1,0,1]), (-1, [0,1,1,0]), (1, [1,1,1,0]), (1, [0,1,2,0]), (-1, [0,1,2,1]), (-1, [0,2,0,1])]),
    ((3,1), [(-1, [0,1,0,1]), (1, [0,2,0,1])]),
    ((3,2), [(-1, [0,1,1,1]), (1, [0,1,1,0]), (-1, [0,1,2,0]), (1, [0,1,2,1])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(-1, [0,1,1,1], 0), (1, [0,1,0,1], 0)]),
    (3, [(1, [0,1,0,0], 0), (-1, [0,1,0,1], 0)])]⟩,
  ⟨4, [Fac.NN 0 1, Fac.NN 2 1], [(0,1), (2,1)],
   [((0,2), [(-1, [0,0,0,1]), (-1, [0,0,1,0]), (-1, [1,0,0,0]), (-1, [1,0,1,1]), (1, [0,0,1,1]), (1, [1,0,0,1]), (1, [1,0,2,0])]),
    ((0,3), [(-1, [1,0,0,1]), (1, [1,0,0,2])]),
    ((1,0), [(-1, [0,0,0,1]), (-1, [0,0,1,0]), (-1, [1,0,0,0]), (1, [1,0,0,2]), (1, [1,0,2,0])]),
    ((1,2), [(1, [0,0,1,0]), (1, [1,0,0,0]), (1, [1,0,1,1]), (-1, [0,0,1,1]), (-1, [1,0,0,1]), (1, [0,0,1,2]), (-1, [1,0,2,0])]),
    ((1,3), [(1, [0,0,0,1]), (1, [0,0,1,1]), (1, [1,0,0,1]), (-1, [0,0,1,2]), (-1, [1,0,0,2])]),
    ((2,0), [(1, [0,0,1,0]), (1, [1,0,0,0]), (-1, [1,0,2,0])]),
    ((2,3), [(-1, [0,0,1,1]), (1, [0,0,1,2])]),
    ((3,0), [(1, [0,0,0,1]), (1, [1,0,0,0]), (-1, [1,0,0,2])]),
    ((3,1), [(-2, [0,0,0,1]), (-1, [0,0,1,0]), (-1, [1,0,0,0]), (1, [1,1,1,0]), (1, [0,0,1,2]), (1, [1,0,0,2])]),
    ((3,2), [(1, [0,0,0,1]), (1, [0,0,1,0]), (-1, [0,0,1,2])])],
   [(0, [(1, [0,0,0,0], 0), (-1, [1,0,0,0], 0)]),
    (1, [(-2, [0,0,0,0], 0), (1, [0,0,0,1], 0), (1, [0,0,1,0], 0), (1, [1,0,0,0], 0)]),
    (2, [(1, [0,0,0,0], 0), (-1, [0,0,1,0], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨3, [Fac.OT 0 1 2, Fac.NN 2 0], [(0,1), (2,0)],
   [((0,2), [(1, [0,1,1])]),
    ((1,0), [(1, [0,1,1]), (-1, [0,1,2]), (1, [1,0,1])]),
    ((1,2), [(-1, [0,1,1]), (1, [0,1,2])]),
    ((2,1), [(1, [0,1,0])])],
   [(0, [(1, [0,1,1], 0)]),
    (1, [(1, [0,0,0], 0), (-1, [0,1,0], 0)]),
    (2, [(1, [0,1,0], 0), (-1, [0,1,1], 0)])]⟩,
  ⟨3, [Fac.OT 0 1 2, Fac.NN 2 1], [(0,1), (2,1)],
   [((0,2), [(1, [0,1,1])]),
    ((1,0), [(1, [0,1,1]), (-1, [0,1,2]), (1, [1,0,1])]),
    ((1,2), [(-1, [0,1,1]), (1, [0,1,2])]),
    ((2,0), [(-1, [0,1,1]), (1, [0,1,2]), (1, [1,0,0]), (-1, [1,0,1])])],
   [(0, [(1, [0,1,1], 0)]),
    (1, [(1, [0,1,2], 1)]),
    (2, [(1, [0,0,0], 0), (-1, [0,1,1], 0), (-1, [0,1,2], 1)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.NN 2 3], [(0,1), (2,3)],
   [((0,2), [(1, [0,1,1,1]), (1, [0,1,1,0]), (-1, [0,2,2,1])]),
    ((0,3), [(-1, [0,1,1,0]), (1, [0,2,2,1])]),
    ((1,0), [(1, [0,1,1,1]), (1, [1,0,1,1]), (-1, [0,1,2,2])]),
    ((1,2), [(-1, [0,1,1,0]), (1, [0,1,2,0])]),
    ((1,3), [(-1, [0,1,1,1]), (1, [0,1,1,0]), (-1, [0,1,2,0]), (1, [0,1,2,2])]),
    ((2,0), [(-2, [0,1,1,1]), (1, [1,0,0,0]), (-1, [1,0,1,1]), (-1, [1,1,1,0]), (1, [0,1,2,2]), (1, [0,2,2,1])]),
    ((2,1), [(1, [0,1,0,0]), (1, [0,1,1,0]), (-1, [0,1,2,0]), (1, [0,1,2,1]), (-1, [0,2,2,1])]),
    ((3,0), [(1, [0,1,1,1]), (1, [1,1,1,0]), (-1, [0,2,2,1])]),
    ((3,1), [(-1, [0,1,1,0]), (1, [0,1,2,0]), (-1, [0,1,2,1]), (1, [0,2,2,1])]),
    ((3,2), [(-1, [0,1,1,1]), (1, [0,1,1,0]), (-1, [0,1,2,0]), (1, [0,1,2,1])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(1, [0,1,0,0], 0), (-1, [0,1,1,0], 0)]),
    (3, [(-1, [0,1,1,1], 0), (1, [0,1,1,0], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.NN 3 0], [(0,1), (3,0)],
   [((0,2), [(-1, [0,0,0,1]), (1, [0,1,1,2])]),
    ((0,3), [(1, [0,1,1,1]), (1, [0,0,0,1]), (-1, [0,1,1,2])]),
    ((1,0), [(1, [0,1,0,1]), (1, [0,1,1,0]), (1, [1,0,1,1]), (-1, [0,1,0,2]), (-1, [0,1,2,0])]),
    ((1,2), [(-1, [0,1,1,0]), (1, [0,1,2,0])]),
    ((1,3), [(-1, [0,1,0,1]), (1, [0,1,0,2])]),
    ((2,0), [(1, [0,1,1,1]), (-1, [0,1,0,1]), (-1, [0,1,1,0]), (-1, [1,0,1,1]), (1, [0,1,0,2]), (-1, [0,1,1,2]), (1, [0,1,2,0]), (1, [1,0,0,1])]),
    ((2,1), [(-1, [0,0,0,1]), (1, [0,1,0,2])]),
    ((2,3), [(-1, [0,1,1,1]), (1, [0,1,0,1]), (-1, [0,1,0,2]), (1, [0,1,1,2])]),
    ((3,1), [(1, [0,1,0,0]), (1, [0,0,0,1]), (-1, [0,1,0,2])]),
    ((3,2), [(-1, [0,1,0,0]), (1, [0,1,1,0]), (1, [0,1,0,2]), (-1, [0,1,1,2])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(-1, [0,0,0,0], 0), (1, [0,1,0,0], 0), (-1, [0,1,1,1], 0), (1, [0,0,0,1], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.NN 3 1], [(0,1), (3,1)],
   [((0,2), [(-1, [0,0,0,1]), (1, [0,1,1,2])]),
    ((0,3), [(1, [0,1,1,1]), (1, [0,0,0,1]), (-1, [0,1,1,2])]),
    ((1,0), [(1, [0,1,1,1]), (1, [1,0,1,1]), (-1, [0,1,2,2])]),
    ((1,2), [(-1, [0,1,1,1]), (1, [0,1,0,1]), (-1, [0,1,0,2]), (1, [0,1,2,2])]),
    ((1,3), [(-1, [0,1,0,1]), (1, [0,1,0,2])]),
    ((2,0), [(-1, [1,0,1,1]), (-1, [0,1,1,2]), (1, [0,1,2,2]), (1, [1,0,0,1])]),
    ((2,1), [(-1, [0,0,0,1]), (1, [0,1,0,2])]),
    ((2,3), [(-1, [0,1,1,1]), (1, [0,1,0,1]), (-1, [0,1,0,2]), (1, [0,1,1,2])]),
    ((3,0), [(-1, [0,1,1,1]), (1, [1,0,0,0]), (1, [0,1,1,2]), (-1, [1,0,0,1])]),
    ((3,2), [(-1, [0,1,0,1]), (1, [0,1,0,2]), (1, [0,1,2,1]), (-1, [0,1,2,2])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,1], 0), (-1, [0,1,0,1], 0)]),
    (2, [(-1, [0,1,1,1], 0), (1, [0,1,0,1], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨4, [Fac.OT 0 1 2, Fac.NN 3 2], [(0,1), (3,2)],
   [((0,2), [(-1, [0,0,0,1]), (1, [0,1,1,2])]),
    ((0,3), [(1, [0,1,1,1]), (1, [0,0,0,1]), (-1, [0,1,1,2])]),
    ((1,0), [(1, [0,1,1,1]), (1, [1,0,1,1]), (-1, [0,1,2,2])]),
    ((1,2), [(-1, [0,1,1,1]), (1, [0,1,0,1]), (-1, [0,1,0,2]), (1, [0,1,2,2])]),
    ((1,3), [(-1, [0,1,0,1]), (1, [0,1,0,2])]),
    ((2,0), [(-1, [1,0,1,1]), (-1, [0,1,1,2]), (1, [0,1,2,2]), (1, [1,0,0,1])]),
    ((2,1), [(-1, [0,0,0,1]), (1, [0,1,0,2])]),
    ((2,3), [(-1, [0,1,1,1]), (1, [0,1,0,1]), (-1, [0,1,0,2]), (1, [0,1,1,2])]),
    ((3,0), [(-1, [0,1,1,1]), (1, [1,0,0,0]), (1, [0,1,1,2]), (-1, [1,0,0,1])]),
    ((3,1), [(1, [0,1,0,0]), (1, [0,0,0,1]), (-1, [0,1,0,2])])],
   [(0, [(1, [0,1,1,1], 0)]),
    (1, [(1, [0,0,0,0], 0), (-1, [0,1,0,0], 0)]),
    (2, [(-1, [0,0,0,0], 0), (1, [0,1,0,0], 0), (-1, [0,1,1,1], 0), (1, [0,0,0,1], 0)]),
    (3, [(1, [0,0,0,0], 0), (-1, [0,0,0,1], 0)])]⟩,
  ⟨4, [Fac.NN 0 1, Fac.NN 2 3], [(0,1), (2,3)],
   [((0,2), [(-1, [1,0,1,0]), (1, [1,0,2,0])]),
    ((0,3), [(-1, [1,0,1,1]), (1, [1,0,1,0]), (-1, [1,0,2,0]), (1, [1,0,2,2])]),
    ((1,0), [(-1, [0,0,1,1]), (1, [1,0,2,2])]),
    ((1,2), [(1, [0,0,1,0]), (1, [0,0,1,1]), (1, [1,0,1,0]), (-1, [0,0,2,1]), (-1, [1,0,2,0])]),
    ((1,3), [(-1, [0,0,1,0]), (1, [1,0,1,1]), (-1, [1,0,1,0]), (1, [0,0,2,1]), (1, [1,0,2,0]), (-1, [1,0,2,2])]),
    ((2,0), [(1, [0,0,1,0]), (1, [1,0,0,0]), (-1, [1,0,2,0])]),
    ((2,1), [(-1, [0,0,1,0]), (-1, [1,0,0,0]), (-1, [1,1,1,0]), (-1, [0,0,1,1]), (1, [1,1,0,0]), (1, [0,0,2,1]), (1, [1,0,2,0])]),
    ((3,0), [(-1, [0,0,1,0]), (1, [0,0,1,1]), (1, [1,0,2,0]), (-1, [1,0,2,2])]),
    ((3,1), [(1, [0,0,1,0]), (1, [1,1,1,0]), (-1, [0,0,2,1]), (-1, [1,0,2,0]), (1, [1,0,2,2])]),
    ((3,2), [(-1, [0,0,1,1]), (1, [0,0,2,1])])],
   [(0, [(1, [0,0,0,0], 0), (-1, [1,0,0,0], 0)]),
    (1, [(1, [1,0,1,1], 0)]),
    (2, [(1, [0,0,0,0], 0), (-1, [0,0,1,0], 0)]),
    (3, [(-1, [0,0,0,0], 0), (1, [0,0,1,0], 0), (1, [1,0,0,0], 0), (-1, [1,0,1,1], 0)])]⟩,
  ⟨5, [Fac.OT 0 1 2, Fac.NN 3 4], [(0,1), (3,4)],
   [((0,2), [(-1, [0,1,0,0,0]), (1, [0,1,0,1,1]), (1, [0,1,1,0,0]), (-1, [0,0,0,1,1]), (-1, [0,1,2,1,1]), (1, [0,1,2,2,2])]),
    ((0,3), [(1, [0,1,1,1,1]), (1, [0,0,0,1,0]), (-1, [0,1,1,2,1])]),
    ((0,4), [(1, [0,1,0,0,0]), (-1, [0,0,0,1,0]), (-1, [0,1,0,1,1]), (-1, [0,1,1,0,0]), (1, [0,0,0,1,1]), (1, [0,1,1,2,1]), (1, [0,1,2,1,1]), (-1, [0,1,2,2,2])]),
    ((1,0), [(1, [0,1,1,1,1]), (1, [1,0,1,1,1]), (-1, [0,1,2,2,2])]),
    ((1,2), [(-1, [0,1,1,0,0]), (1, [0,1,2,0,0])]),
    ((1,3), [(-1, [0,1,0,1,0]), (1, [0,1,0,2,0])]),
    ((1,4), [(-1, [0,1,1,1,1]), (1, [0,1,0,1,0]), (1, [0,1,1,0,0]), (-1, [0,1,0,2,0]), (-1, [0,1,2,0,0]), (1, [0,1,2,2,2])]),
    ((2,0), [(1, [0,1,0,0,0]), (-1, [0,1,1,1,1]), (-1, [0,0,0,1,0]), (-1, [1,0,1,1,1]), (-1, [1,1,1,1,0]), (-1, [0,1,0,1,1]), (-1, [0,1,1,0,0]), (1, [0,1,1,1,0]), (1, [0,0,0,1,1]), (1, [0,1,2,1,1]), (1, [1,0,0,1,0])]),
    ((2,1), [(-1, [0,1,1,1,1]), (1, [0,1,0,1,1]), (1, [0,1,1,0,0]), (-1, [0,0,0,1,1]), (-1, [0,1,2,0,0]), (1, [0,1,2,2,2])]),
    ((2,3), [(-1, [0,1,1,1,1]), (1, [0,1,0,1,0]), (1, [0,0,0,1,1]), (-1, [0,1,0,2,0]), (1, [0,1,1,2,1]), (-1, [0,0,0,2,1])]),
    ((2,4), [(-1, [0,1,0,0,0]), (1, [0,1,1,1,1]), (-1, [0,1,0,1,0]), (1, [0,1,0,1,1]), (-1, [0,0,0,1,1]), (1, [0,1,0,2,0]), (-1, [0,1,1,2,1]), (1, [0,1,2,0,0]), (-1, [0,1,2,1,1]), (1, [0,0,0,2,1])]),
    ((3,0), [(-1, [0,1,1,1,1]), (1, [1,0,0,0,0]), (1, [0,1,1,2,1]), (-1, [1,0,0,1,0])]),
    ((3,1), [(1, [0,1,0,0,0]), (1, [0,0,0,1,0]), (-1, [0,1,0,2,0])]),
    ((3,2), [(-1, [0,1,0,0,0]), (1, [0,1,1,1,1]), (1, [0,1,1,0,0]), (-1, [0,1,1,1,0]), (-1, [0,0,0,1,1]), (1, [0,1,0,2,0]), (-1, [0,1,1,2,1]), (1, [0,0,0,2,1])]),
    ((4,0), [(-1, [0,1,0,0,0]), (1, [0,1,1,1,1]), (1, [0,0,0,1,0]), (1, [1,1,1,1,0]), (1, [0,1,0,1,1]), (1, [0,1,1,0,0]), (-1, [0,1,1,1,0]), (-1, [0,0,0,1,1]), (-1, [0,1,1,2,1]), (-1, [0,1,2,1,1]), (1, [0,1,2,2,2])]),
    ((4,1), [(1, [0,1,1,1,1]), (-1, [0,0,0,1,0]), (-1, [0,1,0,1,1]), (-1, [0,1,1,0,0]), (1, [0,0,0,1,1]), (1, [0,1,0,2,0]), (1, [0,1,2,0,0]), (-1, [0,1,2,2,2])]),
    ((4,2), [(1, [0,1,0,0,0]), (-2, [0,1,1,1,1]), (1, [0,1,1,1,0]), (1, [0,0,0,1,1]), (-1, [0,1,0,2,0]), (1, [0,1,1,2,1]), (-1, [0,1,2,0,0]), (1, [0,1,2,1,1]), (-1, [0,0,0,2,1])]),
    ((4,3), [(-1, [0,0,0,1,1]), (1, [0,0,0,2,1])])],
   [(0, [(1, [0,1,1,1,1], 0)]),
    (1, [(1, [0,0,0,0,0], 0), (-1, [0,1,0,0,0], 0)]),
    (2, [(-1, [0,0,0,0,0], 0), (1, [0,1,0,0,0], 0), (-1, [0,1,1,1,1], 0), (1, [0,0,0,1,0], 0), (-1, [1,1,1,1,0], 0)]),
    (3, [(1, [0,0,0,0,0], 0), (-1, [0,0,0,1,0], 0)]),
    (4, [(1, [1,1,1,1,0], 0)])]⟩,
  ⟨5, [Fac.NN 0 1, Fac.NN 2 3], [(0,1), (2,3)],
   [((0,2), [(-1, [1,0,1,0,0]), (1, [1,0,2,0,0])]),
    ((0,3), [(-1, [1,0,1,1,1]), (1, [1,0,0,0,1]), (1, [1,0,1,0,0]), (-1, [1,0,0,0,2]), (-1, [1,0,2,0,0]), (1, [1,0,2,2,2])]),
    ((0,4), [(-1, [1,0,0,0,1]), (1, [1,0,0,0,2])]),
    ((1,0), [(-1, [0,0,1,1,1]), (1, [1,0,2,2,2])]),
    ((1,2), [(-1, [0,0,0,0,1]), (1, [0,0,1,1,0]), (1, [1,0,1,0,0]), (1, [0,0,1,0,2]), (-1, [0,0,2,1,0]), (-1, [1,0,2,0,0])]),
    ((1,3), [(-1, [0,0,1,1,0]), (1, [0,0,1,1,1]), (-1, [1,0,1,0,0]), (-1, [0,0,1,0,2]), (1, [0,0,2,1,0]), (1, [1,0,1,1,2]), (1, [1,0,2,0,0]), (-1, [1,0,2,2,2])]),
    ((1,4), [(1, [0,0,0,0,1]), (1, [1,0,1,1,1]), (-1, [1,0,1,1,2])]),
    ((2,0), [(1, [0,0,1,0,0]), (1, [1,0,0,0,0]), (-1, [1,0,2,0,0])]),
    ((2,1), [(1, [0,0,0,0,1]), (-1, [0,0,1,0,0]), (-1, [1,0,0,0,0]), (-1, [1,1,1,0,1]), (-1, [1,1,1,1,0]), (1, [0,0,1,0,1]), (-1, [0,0,1,1,1]), (1, [1,1,0,0,0]), (-1, [0,0,1,0,2]), (1, [0,0,2,1,0]), (1, [1,0,2,0,0])]),
    ((2,4), [(-1, [0,0,1,0,1]), (1, [0,0,1,0,2])]),
    ((3,0), [(-1, [0,0,0,0,1]), (-1, [0,0,1,0,0]), (-1, [1,0,0,0,0]), (1, [0,0,1,1,1]), (1, [1,0,0,0,2]), (1, [1,0,2,0,0]), (-1, [1,0,2,2,2])]),
    ((3,1), [(1, [0,0,0,0,1]), (1, [0,0,1,0,0]), (1, [1,0,0,0,0]), (1, [1,0,1,1,1]), (1, [1,1,1,0,1]), (-1, [0,0,1,0,1]), (1, [0,0,1,1,0]), (-1, [0,0,1,1,1]), (-1, [1,0,0,0,1]), (1, [0,0,1,0,2]), (-1, [0,0,2,1,0]), (-1, [1,0,1,1,2]), (-1, [1,0,2,0,0]), (1, [1,0,2,2,2])]),
    ((3,2), [(-1, [0,0,1,1,0]), (1, [0,0,2,1,0])]),
    ((3,4), [(-1, [1,0,1,1,1]), (1, [0,0,1,0,1]), (1, [1,0,0,0,1]), (-1, [0,0,1,0,2]), (-1, [1,0,0,0,2]), (1, [1,0,1,1,2])]),
    ((4,0), [(1, [0,0,0,0,1]), (1, [1,0,0,0,0]), (-1, [1,0,0,0,2])]),
    ((4,1), [(-2, [0,0,0,0,1]), (-1, [1,0,0,0,0]), (-1, [1,0,1,1,1]), (1, [1,1,1,1,0]), (-1, [0,0,1,1,0]), (1, [0,0,1,1,1]), (1, [1,0,0,0,1]), (1, [1,0,1,1,2])]),
    ((4,2), [(1, [0,0,0,0,1]), (1, [0,0,1,0,0]), (-1, [0,0,1,0,2])]),
    ((4,3), [(-1, [0,0,1,0,0]), (1, [1,0,1,1,1]), (1, [0,0,1,1,0]), (-1, [0,0,1,1,1]), (-1, [1,0,0,0,1]), (1, [0,0,1,0,2]), (1, [1,0,0,0,2]), (-1, [1,0,1,1,2])])],
   [(0, [(1, [0,0,0,0,0], 0), (-1, [1,0,0,0,0], 0)]),
    (1, [(1, [1,0,1,1,1], 0)]),
    (2, [(1, [0,0,0,0,0], 0), (-1, [0,0,1,0,0], 0)]),
    (3, [(-2, [0,0,0,0,0], 0), (1, [0,0,0,0,1], 0), (1, [0,0,1,0,0], 0), (1, [1,0,0,0,0], 0), (-1, [1,0,1,1,1], 0)]),
    (4, [(1, [0,0,0,0,0], 0), (-1, [0,0,0,0,1], 0)])]⟩,
  ⟨3, [Fac.OT 0 1 2], [(0,1)],
   [((0,2), [(1, [0,1,1])]),
    ((1,0), [(1, [0,1,1]), (-1, [0,1,2]), (1, [1,0,1])]),
    ((1,2), [(-1, [0,1,1]), (1, [0,1,2])]),
    ((2,0), [(-1, [0,1,1]), (1, [0,1,2]), (1, [1,0,0]), (-1, [1,0,1])]),
    ((2,1), [(1, [0,1,0])])],
   [(0, [(1, [0,1,1], 0)]),
    (1, [(1, [0,0,0], 0), (-1, [0,1,0], 0)]),
    (2, [(1, [0,1,0], 0), (-1, [0,1,1], 0)])]⟩,
  ⟨2, [Fac.NN 0 1], [(0,1)],
   [((1,0), [(1, [1,0])])],
   [(0, [(1, [0,0], 0), (-1, [1,0], 0)]),
    (1, [(1, [1,0], 0)])]⟩]

def ncerts : List NCert := [
  ⟨3, Fac.OT 0 1 2, Fac.OT 0 2 1, Fac.OT 1 0 2, Fac.OT 2 0 1, [(0,1), (1,0), (1,2)]⟩,
  ⟨4, Fac.OT 0 1 2, Fac.OT 0 2 3, Fac.OT 0 1 3, Fac.OT 3 1 2, [(0,1), (0,2), (2,1)]⟩,
  ⟨4, Fac.OT 0 1 2, Fac.OT 0 3 1, Fac.OT 0 3 2, Fac.OT 2 3 1, [(0,1), (0,2), (1,3)]⟩,
  ⟨3, Fac.OT 0 1 2, Fac.OT 2 1 0, Fac.OT 1 0 2, Fac.OT 1 2 0, [(0,1), (0,2), (1,0)]⟩,
  ⟨4, Fac.OT 0 1 2, Fac.OT 2 1 3, Fac.OT 0 1 3, Fac.OT 0 3 2, [(0,1), (0,2), (2,1)]⟩,
  ⟨4, Fac.OT 0 1 2, Fac.OT 3 1 0, Fac.OT 3 1 2, Fac.OT 3 2 0, [(0,1), (0,2), (2,1)]⟩,
  ⟨3, Fac.NN 0 1, Fac.NN 1 0, Fac.OT 0 2 1, Fac.OT 1 2 0, [(0,1), (0,2), (1,0)]⟩,
  ⟨3, Fac.NN 0 1, Fac.NN 1 2, Fac.OT 0 2 1, Fac.NN 0 2, [(0,1), (0,2), (1,2)]⟩,
  ⟨4, Fac.NN 0 1, Fac.NN 1 2, Fac.OT 0 2 1, Fac.NN 0 2, [(0,1), (0,2), (1,2)]⟩,
  ⟨3, Fac.OT 0 1 2, Fac.NN 0 1, Fac.NN 0 2, Fac.NN 2 1, [(0,1), (0,2), (2,1)]⟩,
  ⟨3, Fac.NN 0 1, Fac.NN 2 0, Fac.OT 2 1 0, Fac.NN 2 1, [(0,1), (2,0), (2,1)]⟩,
  ⟨4, Fac.NN 0 1, Fac.NN 2 0, Fac.OT 2 1 0, Fac.NN 2 1, [(0,1), (2,0), (2,1)]⟩]

end QM
namespace QM
set_option maxRecDepth 100000 in
theorem ncerts_ok : ∀ c ∈ ncerts, NOK c := by decide +kernel
set_option maxRecDepth 100000 in
theorem certs_ok : ∀ c ∈ certs, PatOK c := by decide +kernel
end QM

end part_QLD

section part_QL6

/-! # Labelling the points of a pair, the rule on patterns, and coverage of all patterns -/

open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QM

/-! ### restricted-growth words -/

def rgStep (k v : ℕ) : ℕ := if v = k then k + 1 else k

def RGl : ℕ → List ℕ → Prop
  | _, [] => True
  | k, v :: vs => v ≤ k ∧ RGl (rgStep k v) vs

def rgEnd : ℕ → List ℕ → ℕ
  | k, [] => k
  | k, v :: vs => rgEnd (rgStep k v) vs

def rgAll : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | k, n + 1 => (List.range (k + 1)).flatMap (fun v => (rgAll (rgStep k v) n).map (v :: ·))

lemma mem_rgAll : ∀ (ws : List ℕ) (k : ℕ), RGl k ws → ws ∈ rgAll k ws.length
  | [], k, _ => by simp [rgAll]
  | v :: vs, k, h => by
    simp only [RGl] at h
    simp only [rgAll, List.length_cons, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨v, Nat.lt_succ_of_le h.1, vs, mem_rgAll vs _ h.2, rfl⟩

/-! ### labelling by first appearance -/

variable {α : Type*} [DecidableEq α]

def lab : List α → List α → List ℕ × List α
  | seen, [] => ([], seen)
  | seen, x :: xs =>
    if x ∈ seen then (seen.idxOf x :: (lab seen xs).1, (lab seen xs).2)
    else (seen.length :: (lab (seen ++ [x]) xs).1, (lab (seen ++ [x]) xs).2)

lemma prefix_getElem? {l₁ l₂ : List α} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₂[i]? = l₁[i]? := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left hi]

lemma lab_props : ∀ (xs seen : List α), seen.Nodup →
    (lab seen xs).2.Nodup ∧ seen <+: (lab seen xs).2 ∧ RGl seen.length (lab seen xs).1 ∧
    rgEnd seen.length (lab seen xs).1 = (lab seen xs).2.length ∧
    List.Forall₂ (fun l x => (lab seen xs).2[l]? = some x) (lab seen xs).1 xs
  | [], seen, hs => by simp [lab, RGl, rgEnd, hs]
  | x :: xs, seen, hs => by
    by_cases hx : x ∈ seen
    · obtain ⟨h1, h2, h3, h4, h5⟩ := lab_props xs seen hs
      have hlt : seen.idxOf x < seen.length := List.idxOf_lt_length_of_mem hx
      have hne : seen.idxOf x ≠ seen.length := Nat.ne_of_lt hlt
      simp only [lab, if_pos hx]
      refine ⟨h1, h2, ⟨hlt.le, ?_⟩, ?_, List.Forall₂.cons ?_ h5⟩
      · simp only [rgStep, if_neg hne]; exact h3
      · simp only [rgEnd, rgStep, if_neg hne]; exact h4
      · rw [prefix_getElem? h2 hlt, List.getElem?_eq_getElem hlt, List.getElem_idxOf]
    · have hs' : (seen ++ [x]).Nodup := by
        rw [List.nodup_append]; simp only [hs, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, List.mem_singleton, true_and]; intro a ha b hb he; subst hb; subst he; exact hx ha
      obtain ⟨h1, h2, h3, h4, h5⟩ := lab_props xs (seen ++ [x]) hs'
      have hp : seen <+: (lab (seen ++ [x]) xs).2 := (List.prefix_append seen [x]).trans h2
      simp only [lab, if_neg hx]
      refine ⟨h1, hp, ⟨le_refl _, ?_⟩, ?_, List.Forall₂.cons ?_ h5⟩
      · simp only [rgStep, if_pos rfl]; simpa using h3
      · simp only [rgEnd, rgStep, if_pos rfl]; simpa using h4
      · rw [prefix_getElem? h2 (by simp)]; simp

/-- the embedding given by the list of distinct points -/
def embOf (fin : List α) (hn : fin.Nodup) (a0 : α) : Emb α fin.length where
  e := fun i => fin.getD i a0
  inj := by
    intro x hx y hy h
    simp only [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at h
    exact (List.Nodup.getElem_inj_iff hn).1 h

lemma embOf_e {fin : List α} (hn : fin.Nodup) (a0 : α) {l : ℕ} {x : α} (h : fin[l]? = some x) :
    l < fin.length ∧ (embOf fin hn a0).e l = x := by
  have hl : l < fin.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; exact absurd h (by simp)
  refine ⟨hl, ?_⟩
  simp only [embOf, List.getD_eq_getElem _ _ hl]
  rw [List.getElem?_eq_getElem hl] at h; exact Option.some_inj.1 h

/-! ### the rule on patterns -/

def chainZ : Fac ℕ → Fac ℕ → Prop
  | Fac.NN p q, Fac.NN r s => q = r ∨ s = p
  | _, _ => False

instance (F G : Fac ℕ) : Decidable (chainZ F G) := by unfold chainZ; split <;> infer_instance

def RuleZ (m : ℕ) (F G : Fac ℕ) : Prop :=
  ¬ (∃ x < m, ∃ y < m, x ≠ y ∧ coefAt F x y * coefAt G x y < 0) ∧ ¬ chainZ F G

instance (m : ℕ) (F G : Fac ℕ) : Decidable (RuleZ m F G) := by unfold RuleZ; infer_instance

lemma coefAt_OT' {β : Type*} [DecidableEq β] (i j k a b : β) : coefAt (Fac.OT i j k) a b =
    (if (i, k) = (a, b) then 1 else 0) + (if (k, j) = (a, b) then 1 else 0)
      + (if (i, j) = (a, b) then -1 else 0) := by
  simp [coefAt, Fac.terms, Prod.ext_iff, add_assoc]

lemma coefAt_NN' {β : Type*} [DecidableEq β] (x y a b : β) :
    coefAt (Fac.NN x y) a b = if (x, y) = (a, b) then 1 else 0 := by
  simp [coefAt, Fac.terms, Prod.ext_iff]

namespace Emb
variable [Fintype α] {m : ℕ} (E : Emb α m)

lemma coef_map_e (F : Fac ℕ) (hF : Good m F) {x y : ℕ} (hx : x < m) (hy : y < m) :
    coefAt (E.mapF F) (E.e x) (E.e y) = coefAt F x y := by
  obtain ⟨-, hp⟩ := hF
  have key : ∀ a b, a < m → b < m → ((E.e a, E.e b) = (E.e x, E.e y) ↔ (a, b) = (x, y)) := by
    intro a b ha hb
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨E.inj _ ha _ hx h1, E.inj _ hb _ hy h2⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  cases F with
  | OT i j k =>
    have hi : i < m := hp i (by simp [Fac.pts])
    have hj : j < m := hp j (by simp [Fac.pts])
    have hk : k < m := hp k (by simp [Fac.pts])
    simp only [mapF, Fac.map, coefAt_OT', key i k hi hk, key k j hk hj, key i j hi hj]
  | NN p q =>
    have hp' : p < m := hp p (by simp [Fac.pts])
    have hq : q < m := hp q (by simp [Fac.pts])
    simp only [mapF, Fac.map, coefAt_NN', key p q hp' hq]

lemma coef_map_out (F : Fac ℕ) (hF : Good m F) (a b : α) (h : ¬ (E.Inn a ∧ E.Inn b)) :
    coefAt (E.mapF F) a b = 0 := by
  obtain ⟨-, hp⟩ := hF
  have key : ∀ u v, u < m → v < m → (E.e u, E.e v) ≠ (a, b) := by
    intro u v hu hv he
    simp only [Prod.mk.injEq] at he
    exact h ⟨⟨u, hu, he.1⟩, ⟨v, hv, he.2⟩⟩
  cases F with
  | OT i j k =>
    have hi : i < m := hp i (by simp [Fac.pts])
    have hj : j < m := hp j (by simp [Fac.pts])
    have hk : k < m := hp k (by simp [Fac.pts])
    simp [mapF, Fac.map, coefAt_OT', key i k hi hk, key k j hk hj, key i j hi hj]
  | NN p q =>
    have hp' : p < m := hp p (by simp [Fac.pts])
    have hq : q < m := hp q (by simp [Fac.pts])
    simp [mapF, Fac.map, coefAt_NN', key p q hp' hq]

lemma rule_iff (F G : Fac ℕ) (hF : Good m F) (hG : Good m G) :
    Rule (E.mapF F) (E.mapF G) ↔ RuleZ m F G := by
  unfold Rule RuleZ
  apply and_congr
  · apply not_congr
    constructor
    · rintro ⟨a, b, hab, h⟩
      by_cases hin : E.Inn a ∧ E.Inn b
      · obtain ⟨hx, hex⟩ := E.idx_spec hin.1
        obtain ⟨hy, hey⟩ := E.idx_spec hin.2
        refine ⟨E.idx a, hx, E.idx b, hy, fun he => hab (by rw [← hex, ← hey, he]), ?_⟩
        rw [← E.coef_map_e F hF hx hy, ← E.coef_map_e G hG hx hy, hex, hey]; exact h
      · rw [E.coef_map_out F hF a b hin] at h; simp at h
    · rintro ⟨x, hx, y, hy, hxy, h⟩
      exact ⟨E.e x, E.e y, E.ne_of hx hy hxy, by
        rw [E.coef_map_e F hF hx hy, E.coef_map_e G hG hx hy]; exact h⟩
  · apply not_congr
    obtain ⟨-, hpF⟩ := hF
    obtain ⟨-, hpG⟩ := hG
    cases F with
    | OT i j k =>
      simp only [NNChain, mapF, Fac.map, chainZ]
      constructor
      · rintro (⟨a, b, c, h, -⟩ | ⟨a, b, c, -, h⟩) <;> cases h
      · intro h; cases G <;> exact h.elim
    | NN p q =>
      cases G with
      | OT i j k =>
        simp only [NNChain, mapF, Fac.map, chainZ]
        constructor
        · rintro (⟨a, b, c, -, h⟩ | ⟨a, b, c, h, -⟩) <;> cases h
        · intro h; exact h.elim
      | NN r s =>
        have hp : p < m := hpF p (by simp [Fac.pts])
        have hq : q < m := hpF q (by simp [Fac.pts])
        have hr : r < m := hpG r (by simp [Fac.pts])
        have hs : s < m := hpG s (by simp [Fac.pts])
        simp only [NNChain, mapF, Fac.map, chainZ, Fac.NN.injEq]
        constructor
        · rintro (⟨a, b, c, ⟨-, h1⟩, ⟨h2, -⟩⟩ | ⟨a, b, c, ⟨-, h1⟩, ⟨h2, -⟩⟩)
          · left; exact E.inj _ hq _ hr (h1.trans h2.symm)
          · right; exact E.inj _ hs _ hp (h1.trans h2.symm)
        · rintro (h | h)
          · left; exact ⟨E.e p, E.e q, E.e s, ⟨rfl, rfl⟩, ⟨by rw [h], rfl⟩⟩
          · right; exact ⟨E.e r, E.e s, E.e q, ⟨rfl, rfl⟩, ⟨by rw [h], rfl⟩⟩

end Emb

/-! ### coverage of all patterns (checked by computation) -/

/-- all inequalities with points below `m` -/
def allFac (m : ℕ) : List (Fac ℕ) :=
  ((List.range m).flatMap fun i => (List.range m).flatMap fun j => (List.range m).map fun k =>
    Fac.OT i j k) ++ ((List.range m).flatMap fun i => (List.range m).map fun j => Fac.NN i j)

def CovPair (m : ℕ) (F G : Fac ℕ) : Prop :=
  Emb.Good m F → Emb.Good m G → F ≠ G →
    (RuleZ m F G → ∃ c ∈ certs, c.m = m ∧ c.T = [F, G]) ∧
    (¬ RuleZ m F G → (∃ c ∈ ncerts, c.m = m ∧ c.F = F ∧ c.G = G) ∧
      ∃ M ∈ allFac m, Emb.Good m M ∧ M ≠ F ∧ M ≠ G ∧ RuleZ m F M ∧ RuleZ m M G)

instance (m F G) : Decidable (CovPair m F G) := by
  unfold CovPair Emb.Good Fac.Valid; infer_instance

def CovOO : List ℕ → Prop
  | [a, b, c, d, e, f] => CovPair (rgEnd 0 [a, b, c, d, e, f]) (Fac.OT a b c) (Fac.OT d e f)
  | _ => True
instance (ws : List ℕ) : Decidable (CovOO ws) := by unfold CovOO; split <;> infer_instance

def CovON : List ℕ → Prop
  | [a, b, c, d, e] => CovPair (rgEnd 0 [a, b, c, d, e]) (Fac.OT a b c) (Fac.NN d e)
  | _ => True
instance (ws : List ℕ) : Decidable (CovON ws) := by unfold CovON; split <;> infer_instance

def CovNN : List ℕ → Prop
  | [a, b, c, d, z] => z ≠ a → z ≠ b → CovPair (rgEnd 0 [a, b, c, d, z]) (Fac.NN a b) (Fac.NN c d)
  | _ => True
instance (ws : List ℕ) : Decidable (CovNN ws) := by unfold CovNN; split <;> infer_instance

def CovS : List ℕ → Prop
  | [a, b, c] => Emb.Good (rgEnd 0 [a, b, c]) (Fac.OT a b c) →
      ∃ P ∈ certs, P.m = rgEnd 0 [a, b, c] ∧ P.T = [Fac.OT a b c]
  | [a, b] => Emb.Good (rgEnd 0 [a, b]) (Fac.NN a b) →
      ∃ P ∈ certs, P.m = rgEnd 0 [a, b] ∧ P.T = [Fac.NN a b]
  | _ => True
instance (ws : List ℕ) : Decidable (CovS ws) := by
  unfold CovS Emb.Good Fac.Valid; split <;> infer_instance

set_option maxRecDepth 100000 in
theorem cov_OO : ∀ ws ∈ rgAll 0 6, CovOO ws := by decide +kernel
set_option maxRecDepth 100000 in
theorem cov_ON : ∀ ws ∈ rgAll 0 5, CovON ws := by decide +kernel
set_option maxRecDepth 100000 in
theorem cov_NN : ∀ ws ∈ rgAll 0 5, CovNN ws := by decide +kernel
set_option maxRecDepth 100000 in
theorem cov_S3 : ∀ ws ∈ rgAll 0 3, CovS ws := by decide +kernel
set_option maxRecDepth 100000 in
theorem cov_S2 : ∀ ws ∈ rgAll 0 2, CovS ws := by decide +kernel

end QM

end part_QL6

section part_QL7

/-! # Main theorems: Deza–Dutour–Panteleeva Conjecture 1 for every `n ≥ 3` -/

open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QM

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma faceQ_swap (F G : Fac α) : faceQ [F, G] = faceQ [G, F] := by
  ext d; simp only [faceQ, List.mem_cons, List.not_mem_nil, or_false, Set.mem_setOf_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, fun F hF => h2 F (by tauto)⟩

lemma faceO_swap (F G : Fac α) : faceO [F, G] = faceO [G, F] := by
  ext d; simp only [faceO, List.mem_cons, List.not_mem_nil, or_false, Set.mem_setOf_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, fun F hF => h2 F (by tauto)⟩

lemma rule_swap (F G : Fac α) : Rule F G ↔ Rule G F := by
  have hc : Conflict F G ↔ Conflict G F := by
    constructor <;> rintro ⟨a, b, h, h'⟩ <;> exact ⟨a, b, h, by rwa [mul_comm]⟩
  have hn : NNChain F G ↔ NNChain G F := by unfold NNChain; exact or_comm
  unfold Rule; rw [hc, hn]

/-- what we prove about a pair of distinct facets -/
def PairRes (F G : Fac α) : Prop :=
  (Rule F G → finrank ℝ (Submodule.span ℝ (faceQ [F, G])) = Fintype.card (Off α) - 2 ∧
      finrank ℝ (Submodule.span ℝ (faceO [F, G])) = Fintype.card (Off α) - 2) ∧
  (¬ Rule F G → finrank ℝ (Submodule.span ℝ (faceQ [F, G])) ≤ Fintype.card (Off α) - 3 ∧
      finrank ℝ (Submodule.span ℝ (faceO [F, G])) ≤ Fintype.card (Off α) - 3 ∧
      ∃ H : Fac α, H.Valid ∧ H ≠ F ∧ H ≠ G ∧ Rule F H ∧ Rule H G)

lemma pairRes_swap {F G : Fac α} (h : PairRes G F) : PairRes F G := by
  unfold PairRes at *
  rw [faceQ_swap, faceO_swap, rule_swap]
  refine ⟨h.1, fun hR => ?_⟩
  obtain ⟨h1, h2, H, hH, hHG, hHF, hr1, hr2⟩ := h.2 hR
  exact ⟨h1, h2, H, hH, hHF, hHG, (rule_swap _ _).1 hr2, (rule_swap _ _).1 hr1⟩

namespace Emb
variable {m : ℕ}

lemma pts_map (E : Emb α m) (F : Fac ℕ) : (E.mapF F).pts = F.pts.map E.e := by
  cases F <;> rfl

lemma good_of (E : Emb α m) (F : Fac ℕ) (h : (E.mapF F).Valid) (hp : ∀ x ∈ F.pts, x < m) :
    Good m F := by
  refine ⟨?_, hp⟩
  unfold Fac.Valid at h ⊢; rw [pts_map] at h; exact List.Nodup.of_map _ h

lemma mapF_inj (E : Emb α m) {A B : Fac ℕ} (hA : Good m A) (hB : Good m B)
    (h : E.mapF A = E.mapF B) : A = B := by
  obtain ⟨-, pA⟩ := hA; obtain ⟨-, pB⟩ := hB
  cases A <;> cases B <;> simp only [mapF, Fac.map, reduceCtorEq, Fac.OT.injEq, Fac.NN.injEq] at h
  · obtain ⟨h1, h2, h3⟩ := h
    simp only [Fac.pts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at pA pB
    rw [E.inj _ pA.1 _ pB.1 h1, E.inj _ pA.2.1 _ pB.2.1 h2, E.inj _ pA.2.2 _ pB.2.2 h3]
  · obtain ⟨h1, h2⟩ := h
    simp only [Fac.pts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at pA pB
    rw [E.inj _ pA.1 _ pB.1 h1, E.inj _ pA.2 _ pB.2 h2]

/-- one pattern settles one pair -/
lemma case_main (E : Emb α m) (F₀ G₀ : Fac ℕ) (gF : Good m F₀) (gG : Good m G₀) (hne : F₀ ≠ G₀)
    (hcov : CovPair m F₀ G₀) : PairRes (E.mapF F₀) (E.mapF G₀) := by
  obtain ⟨hA, hN⟩ := hcov gF gG hne
  refine ⟨fun hR => ?_, fun hR => ?_⟩
  · rw [E.rule_iff F₀ G₀ gF gG] at hR
    obtain ⟨c, hc, hm, hT⟩ := hA hR
    have hP := certs_ok c hc
    subst hm
    have hTT : E.TT c.T = [E.mapF F₀, E.mapF G₀] := by rw [hT]; rfl
    have hl : c.T.length = 2 := by rw [hT]; rfl
    constructor
    · have := Emb.allowed_rank c hP E _ (Wm_le_faceQ _) (faceQ_le_Kr _)
      rw [hTT, hl] at this; exact this
    · have := Emb.allowed_rank c hP E _ (Wm_le_faceO _) (faceO_le_Kr _)
      rw [hTT, hl] at this; exact this
  · rw [E.rule_iff F₀ G₀ gF gG] at hR
    obtain ⟨⟨c, hc, hm, hF, hG⟩, M, -, gM, hMF, hMG, hR1, hR2⟩ := hN hR
    have hc' := ncerts_ok c hc
    subst hm; subst hF; subst hG
    refine ⟨Emb.nonadj_rank c hc' E _ le_rfl,
      Emb.nonadj_rank c hc' E _ (Submodule.span_mono (faceO_sub_faceQ _)),
      E.mapF M, E.valid_map M gM, fun h => hMF (E.mapF_inj gM gF h),
      fun h => hMG (E.mapF_inj gM gG h), (E.rule_iff _ _ gF gM).2 hR1, (E.rule_iff _ _ gM gG).2 hR2⟩

end Emb

lemma slots (L : List α) : ∃ (ws : List ℕ) (fin : List α) (hn : fin.Nodup), RGl 0 ws ∧
    rgEnd 0 ws = fin.length ∧ List.Forall₂ (fun l x => fin[l]? = some x) ws L := by
  obtain ⟨h1, -, h3, h4, h5⟩ := lab_props L [] List.nodup_nil
  exact ⟨_, _, h1, by simpa using h3, by simpa using h4, h5⟩

lemma valid_OT {i j k : α} (h : (Fac.OT i j k).Valid) : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  simp only [Fac.Valid, Fac.pts, List.nodup_cons, List.mem_cons, List.mem_singleton,
    not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma valid_NN {x y : α} (h : (Fac.NN x y).Valid) : x ≠ y := by
  simpa [Fac.Valid, Fac.pts] using h

theorem pair_res (F G : Fac α) (hF : F.Valid) (hG : G.Valid) (hFG : F ≠ G)
    (h3 : 3 ≤ Fintype.card α) : PairRes F G := by
  -- the OT/OT, OT/NN and NN/NN cases
  have hOO : ∀ i j k a b c : α, (Fac.OT i j k).Valid → (Fac.OT a b c).Valid →
      Fac.OT i j k ≠ Fac.OT a b c → PairRes (Fac.OT i j k) (Fac.OT a b c) := by
    intro i j k a b c hF hG hFG
    obtain ⟨ws, fin, hn, hrg, hend, h5⟩ := slots [i, j, k, a, b, c]
    rcases h5 with _ | @⟨l0, _, _, _, e0, _ | @⟨l1, _, _, _, e1, _ | @⟨l2, _, _, _, e2,
      _ | @⟨l3, _, _, _, e3, _ | @⟨l4, _, _, _, e4, _ | @⟨l5, _, _, _, e5, _ | _⟩⟩⟩⟩⟩⟩
    let E := embOf fin hn i
    obtain ⟨t0, q0⟩ := embOf_e hn i e0; obtain ⟨t1, q1⟩ := embOf_e hn i e1
    obtain ⟨t2, q2⟩ := embOf_e hn i e2; obtain ⟨t3, q3⟩ := embOf_e hn i e3
    obtain ⟨t4, q4⟩ := embOf_e hn i e4; obtain ⟨t5, q5⟩ := embOf_e hn i e5
    have hcov := cov_OO _ (mem_rgAll _ 0 hrg)
    simp only [CovOO] at hcov; rw [hend] at hcov
    have mF : E.mapF (Fac.OT l0 l1 l2) = Fac.OT i j k := by simp [Emb.mapF, Fac.map, E, q0, q1, q2]
    have mG : E.mapF (Fac.OT l3 l4 l5) = Fac.OT a b c := by simp [Emb.mapF, Fac.map, E, q3, q4, q5]
    have gF : Emb.Good fin.length (Fac.OT l0 l1 l2) :=
      E.good_of _ (by rw [mF]; exact hF) (by simp [Fac.pts, t0, t1, t2])
    have gG : Emb.Good fin.length (Fac.OT l3 l4 l5) :=
      E.good_of _ (by rw [mG]; exact hG) (by simp [Fac.pts, t3, t4, t5])
    have := E.case_main _ _ gF gG (fun h => hFG (by rw [← mF, ← mG, h])) hcov
    rwa [mF, mG] at this
  have hON : ∀ i j k a b : α, (Fac.OT i j k).Valid → (Fac.NN a b).Valid →
      PairRes (Fac.OT i j k) (Fac.NN a b) := by
    intro i j k a b hF hG
    obtain ⟨ws, fin, hn, hrg, hend, h5⟩ := slots [i, j, k, a, b]
    rcases h5 with _ | @⟨l0, _, _, _, e0, _ | @⟨l1, _, _, _, e1, _ | @⟨l2, _, _, _, e2,
      _ | @⟨l3, _, _, _, e3, _ | @⟨l4, _, _, _, e4, _ | _⟩⟩⟩⟩⟩
    let E := embOf fin hn i
    obtain ⟨t0, q0⟩ := embOf_e hn i e0; obtain ⟨t1, q1⟩ := embOf_e hn i e1
    obtain ⟨t2, q2⟩ := embOf_e hn i e2; obtain ⟨t3, q3⟩ := embOf_e hn i e3
    obtain ⟨t4, q4⟩ := embOf_e hn i e4
    have hcov := cov_ON _ (mem_rgAll _ 0 hrg)
    simp only [CovON] at hcov; rw [hend] at hcov
    have mF : E.mapF (Fac.OT l0 l1 l2) = Fac.OT i j k := by simp [Emb.mapF, Fac.map, E, q0, q1, q2]
    have mG : E.mapF (Fac.NN l3 l4) = Fac.NN a b := by simp [Emb.mapF, Fac.map, E, q3, q4]
    have gF : Emb.Good fin.length (Fac.OT l0 l1 l2) :=
      E.good_of _ (by rw [mF]; exact hF) (by simp [Fac.pts, t0, t1, t2])
    have gG : Emb.Good fin.length (Fac.NN l3 l4) :=
      E.good_of _ (by rw [mG]; exact hG) (by simp [Fac.pts, t3, t4])
    have := E.case_main _ _ gF gG (by simp) hcov
    rwa [mF, mG] at this
  have hNN : ∀ x y a b : α, (Fac.NN x y).Valid → (Fac.NN a b).Valid →
      Fac.NN x y ≠ Fac.NN a b → PairRes (Fac.NN x y) (Fac.NN a b) := by
    intro x y a b hF hG hFG
    have hxy := valid_NN hF
    obtain ⟨z, hzx, hzy⟩ : ∃ z, z ≠ x ∧ z ≠ y := by
      by_contra hc
      push Not at hc
      have : (Finset.univ : Finset α) ⊆ {x, y} := by
        intro t _; by_cases h : t = x
        · simp [h]
        · simp [hc t h]
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this
      have := this.trans (Finset.card_le_two)
      omega
    obtain ⟨ws, fin, hn, hrg, hend, h5⟩ := slots [x, y, a, b, z]
    rcases h5 with _ | @⟨l0, _, _, _, e0, _ | @⟨l1, _, _, _, e1, _ | @⟨l2, _, _, _, e2,
      _ | @⟨l3, _, _, _, e3, _ | @⟨l4, _, _, _, e4, _ | _⟩⟩⟩⟩⟩
    let E := embOf fin hn x
    obtain ⟨t0, q0⟩ := embOf_e hn x e0; obtain ⟨t1, q1⟩ := embOf_e hn x e1
    obtain ⟨t2, q2⟩ := embOf_e hn x e2; obtain ⟨t3, q3⟩ := embOf_e hn x e3
    obtain ⟨t4, q4⟩ := embOf_e hn x e4
    have hcov := cov_NN _ (mem_rgAll _ 0 hrg)
    simp only [CovNN] at hcov; rw [hend] at hcov
    have hz0 : l4 ≠ l0 := fun h => hzx (by rw [← q4, h, q0])
    have hz1 : l4 ≠ l1 := fun h => hzy (by rw [← q4, h, q1])
    have mF : E.mapF (Fac.NN l0 l1) = Fac.NN x y := by simp [Emb.mapF, Fac.map, E, q0, q1]
    have mG : E.mapF (Fac.NN l2 l3) = Fac.NN a b := by simp [Emb.mapF, Fac.map, E, q2, q3]
    have gF : Emb.Good fin.length (Fac.NN l0 l1) :=
      E.good_of _ (by rw [mF]; exact hF) (by simp [Fac.pts, t0, t1])
    have gG : Emb.Good fin.length (Fac.NN l2 l3) :=
      E.good_of _ (by rw [mG]; exact hG) (by simp [Fac.pts, t2, t3])
    have := E.case_main _ _ gF gG (fun h => hFG (by rw [← mF, ← mG, h])) (hcov hz0 hz1)
    rwa [mF, mG] at this
  cases F with
  | OT i j k =>
    cases G with
    | OT a b c => exact hOO i j k a b c hF hG hFG
    | NN a b => exact hON i j k a b hF hG
  | NN x y =>
    cases G with
    | OT a b c => exact pairRes_swap (hON a b c x y hG hF)
    | NN a b => exact hNN x y a b hF hG hFG

/-- **Facets.** Every oriented triangle and non-negativity inequality defines a facet of
`QMET_n` and of `OMCUT_n`. -/
theorem facet_rank (F : Fac α) (hF : F.Valid) :
    finrank ℝ (Submodule.span ℝ (faceQ [F])) = Fintype.card (Off α) - 1 ∧
    finrank ℝ (Submodule.span ℝ (faceO [F])) = Fintype.card (Off α) - 1 := by
  have key : ∀ {m : ℕ} (E : Emb α m) (F₀ : Fac ℕ), ∀ c ∈ certs, c.m = m → c.T = [F₀] →
      finrank ℝ (Submodule.span ℝ (faceQ [E.mapF F₀])) = Fintype.card (Off α) - 1 ∧
      finrank ℝ (Submodule.span ℝ (faceO [E.mapF F₀])) = Fintype.card (Off α) - 1 := by
    intro m E F₀ c hc hm hT
    have hP := certs_ok c hc
    subst hm
    have hTT : E.TT c.T = [E.mapF F₀] := by rw [hT]; rfl
    have hl : c.T.length = 1 := by rw [hT]; rfl
    constructor
    · have := Emb.allowed_rank c hP E _ (Wm_le_faceQ _) (faceQ_le_Kr _)
      rw [hTT, hl] at this; exact this
    · have := Emb.allowed_rank c hP E _ (Wm_le_faceO _) (faceO_le_Kr _)
      rw [hTT, hl] at this; exact this
  cases F with
  | OT i j k =>
    obtain ⟨ws, fin, hn, hrg, hend, h5⟩ := slots [i, j, k]
    rcases h5 with _ | @⟨l0, _, _, _, e0, _ | @⟨l1, _, _, _, e1, _ | @⟨l2, _, _, _, e2, _ | _⟩⟩⟩
    let E := embOf fin hn i
    obtain ⟨t0, q0⟩ := embOf_e hn i e0; obtain ⟨t1, q1⟩ := embOf_e hn i e1
    obtain ⟨t2, q2⟩ := embOf_e hn i e2
    have hcov := cov_S3 _ (mem_rgAll _ 0 hrg)
    simp only [CovS] at hcov; rw [hend] at hcov
    have mF : E.mapF (Fac.OT l0 l1 l2) = Fac.OT i j k := by simp [Emb.mapF, Fac.map, E, q0, q1, q2]
    have gF : Emb.Good fin.length (Fac.OT l0 l1 l2) :=
      E.good_of _ (by rw [mF]; exact hF) (by simp [Fac.pts, t0, t1, t2])
    obtain ⟨c, hc, hm, hT⟩ := hcov gF
    have := key E _ c hc hm hT
    rwa [mF] at this
  | NN x y =>
    obtain ⟨ws, fin, hn, hrg, hend, h5⟩ := slots [x, y]
    rcases h5 with _ | @⟨l0, _, _, _, e0, _ | @⟨l1, _, _, _, e1, _ | _⟩⟩
    let E := embOf fin hn x
    obtain ⟨t0, q0⟩ := embOf_e hn x e0; obtain ⟨t1, q1⟩ := embOf_e hn x e1
    have hcov := cov_S2 _ (mem_rgAll _ 0 hrg)
    simp only [CovS] at hcov; rw [hend] at hcov
    have mF : E.mapF (Fac.NN l0 l1) = Fac.NN x y := by simp [Emb.mapF, Fac.map, E, q0, q1]
    have gF : Emb.Good fin.length (Fac.NN l0 l1) :=
      E.good_of _ (by rw [mF]; exact hF) (by simp [Fac.pts, t0, t1])
    obtain ⟨c, hc, hm, hT⟩ := hcov gF
    have := key E _ c hc hm hT
    rwa [mF] at this

end QM

end part_QL7

section part_QL8

/-! # Deza–Dutour–Panteleeva, "Small cones of oriented semi-metrics" (2002), Conjecture 1

For every finite set of `n ≥ 3` points (any `Fintype α`), with `N = n(n-1)`:
* every `OT` and `NN` inequality is a facet of `QMET_n` and of `OMCUT_n`;
* two distinct ones are adjacent (their face has dimension `N - 2`) in `QMET_n` iff they are
  adjacent in `OMCUT_n` iff they do not conflict and are not `NN_ab, NN_bc` (`c = a` allowed);
* so the ridge graph of `QMET_n` is the induced subgraph of that of `OMCUT_n` on these facets,
  and it has diameter 2. -/

open Module

set_option linter.unusedSectionVars false

namespace QM

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- dimension of a face, as the dimension of its linear span -/
noncomputable def dimQ (T : List (Fac α)) : ℕ := finrank ℝ (Submodule.span ℝ (faceQ T))
noncomputable def dimO (T : List (Fac α)) : ℕ := finrank ℝ (Submodule.span ℝ (faceO T))

theorem facets (F : Fac α) (hF : F.Valid) :
    dimQ [F] = Fintype.card α * (Fintype.card α - 1) - 1 ∧
    dimO [F] = Fintype.card α * (Fintype.card α - 1) - 1 := by
  rw [← card_Off]; exact facet_rank F hF

lemma card_Off_ge (h3 : 3 ≤ Fintype.card α) : 6 ≤ Fintype.card (Off α) := by
  rw [card_Off]
  calc 6 = 3 * (3 - 1) := rfl
    _ ≤ Fintype.card α * (Fintype.card α - 1) := Nat.mul_le_mul h3 (by omega)

/-- **Adjacency rule** (Conjecture 1 (i), (ii) together with the paper's Theorem 6),
in both cones. -/
theorem adjacency_rule (F G : Fac α) (hF : F.Valid) (hG : G.Valid) (hFG : F ≠ G)
    (h3 : 3 ≤ Fintype.card α) :
    (dimQ [F, G] = Fintype.card α * (Fintype.card α - 1) - 2 ↔ Rule F G) ∧
    (dimO [F, G] = Fintype.card α * (Fintype.card α - 1) - 2 ↔ Rule F G) := by
  rw [← card_Off]
  have h6 := card_Off_ge (α := α) h3
  obtain ⟨hA, hN⟩ := pair_res F G hF hG hFG h3
  by_cases hR : Rule F G
  · exact ⟨⟨fun _ => hR, fun _ => (hA hR).1⟩, ⟨fun _ => hR, fun _ => (hA hR).2⟩⟩
  · obtain ⟨h1, h2, -⟩ := hN hR
    refine ⟨⟨fun h => ?_, fun h => absurd h hR⟩, ⟨fun h => ?_, fun h => absurd h hR⟩⟩
    · unfold dimQ at h; omega
    · unfold dimO at h; omega

/-- adjacency in the ridge graphs -/
def AdjQ (F G : Fac α) : Prop :=
  F.Valid ∧ G.Valid ∧ F ≠ G ∧ dimQ [F, G] = Fintype.card α * (Fintype.card α - 1) - 2
def AdjO (F G : Fac α) : Prop :=
  F.Valid ∧ G.Valid ∧ F ≠ G ∧ dimO [F, G] = Fintype.card α * (Fintype.card α - 1) - 2

/-- **Conjecture 1 (iv)**: the ridge graph of `QMET_n` is the subgraph of the ridge graph of
`OMCUT_n` induced by the `OT` and `NN` facets. -/
theorem induced_subgraph (h3 : 3 ≤ Fintype.card α) (F G : Fac α) : AdjQ F G ↔ AdjO F G := by
  unfold AdjQ AdjO
  constructor
  · rintro ⟨hF, hG, hFG, h⟩
    have := adjacency_rule F G hF hG hFG h3
    exact ⟨hF, hG, hFG, this.2.2 (this.1.1 h)⟩
  · rintro ⟨hF, hG, hFG, h⟩
    have := adjacency_rule F G hF hG hFG h3
    exact ⟨hF, hG, hFG, this.1.2 (this.2.1 h)⟩

/-- **Conjecture 1 (iii)**: the ridge graph of `QMET_n` has diameter 2. -/
theorem diameter_two (h3 : 3 ≤ Fintype.card α) :
    (∀ F G : Fac α, F.Valid → G.Valid → F ≠ G → ¬ AdjQ F G → ∃ H, AdjQ F H ∧ AdjQ H G) ∧
    (∃ F G : Fac α, F.Valid ∧ G.Valid ∧ F ≠ G ∧ ¬ AdjQ F G) := by
  constructor
  · intro F G hF hG hFG hn
    have hR : ¬ Rule F G := fun hR =>
      hn ⟨hF, hG, hFG, ((adjacency_rule F G hF hG hFG h3).1).2 hR⟩
    obtain ⟨-, -, H, hH, hHF, hHG, h1, h2⟩ := (pair_res F G hF hG hFG h3).2 hR
    refine ⟨H, ⟨hF, hH, fun h => hHF h.symm, ?_⟩, ⟨hH, hG, hHG, ?_⟩⟩
    · exact ((adjacency_rule F H hF hH (fun h => hHF h.symm) h3).1).2 h1
    · exact ((adjacency_rule H G hH hG hHG h3).1).2 h2
  · obtain ⟨x, y, hxy⟩ : ∃ x y : α, x ≠ y := by
      by_contra hc; push Not at hc
      have : Fintype.card α ≤ 1 := Fintype.card_le_one_iff.2 hc
      omega
    have hF : (Fac.NN x y).Valid := by simp [Fac.Valid, Fac.pts, hxy]
    have hG : (Fac.NN y x).Valid := by simp [Fac.Valid, Fac.pts, Ne.symm hxy]
    have hne : Fac.NN x y ≠ Fac.NN y x := by simp [hxy]
    refine ⟨_, _, hF, hG, hne, fun h => ?_⟩
    have hR := ((adjacency_rule _ _ hF hG hne h3).1).1 h.2.2.2
    exact hR.2 (Or.inl ⟨x, y, x, rfl, rfl⟩)

end QM

end part_QL8

#print axioms QM.facets
#print axioms QM.adjacency_rule
#print axioms QM.induced_subgraph
#print axioms QM.diameter_two