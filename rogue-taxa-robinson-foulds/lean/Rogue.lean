import Mathlib

open Finset BigOperators

namespace Rogue

/-- Rooted binary trees with leaf labels in ℕ.  The upper tree `s` on `L ∪ {x}` is
stored rooted at the extra taxon `x`: `x` hangs from the root vertex. -/
inductive Tr
  | leaf : ℕ → Tr
  | node : Tr → Tr → Tr

namespace Tr

def lv : Tr → Finset ℕ
  | leaf i => {i}
  | node l r => l.lv ∪ r.lv

def WF : Tr → Prop
  | leaf _ => True
  | node l r => l.WF ∧ r.WF ∧ Disjoint l.lv r.lv

/-- distance (number of edges) from the root vertex to leaf `i` -/
def depth : Tr → ℕ → ℕ
  | leaf _, _ => 0
  | node l r, i => if i ∈ l.lv then l.depth i + 1 else r.depth i + 1

/-- number of edges on the path between leaves `i` and `j` -/
def plen : Tr → ℕ → ℕ → ℕ
  | leaf _, _, _ => 0
  | node l r, i, j =>
      if i ∈ l.lv ∧ j ∈ l.lv then l.plen i j
      else if i ∈ r.lv ∧ j ∈ r.lv then r.plen i j
      else if i ∈ l.lv then l.depth i + r.depth j + 2
      else r.depth i + l.depth j + 2

/-- the leaf sets of the subtrees (clades) -/
def clades : Tr → Finset (Finset ℕ)
  | leaf i => {{i}}
  | node l r => insert (l.lv ∪ r.lv) (l.clades ∪ r.clades)

end Tr

open Tr

/-- Pauplin weight `2^(1-p)` -/
noncomputable def w (p : ℕ) : ℚ := 2 * (1/2 : ℚ) ^ p

/-- `p_{x i}` : the extra taxon `x` hangs from the root vertex -/
def px (T : Tr) (i : ℕ) : ℕ := T.depth i + 1

/-- reduced weight, edge coordinate for the split `A | L \ A` (Cueto–Matsen eq. (5)):
sum of `ω_ij` over pairs separated by the split -/
noncomputable def nuE (T : Tr) (A : Finset ℕ) : ℚ :=
  ∑ i ∈ A, ∑ j ∈ T.lv \ A, w (T.plen i j)

/-- reduced weight, coordinate `i` : `ω_{i,x}` -/
noncomputable def nuX (T : Tr) (i : ℕ) : ℚ := w (px T i)

/-- the restriction of `T` to `L = T.lv` displays the split `A | L \ A` -/
def Displays (T : Tr) (A : Finset ℕ) : Prop := A ∈ T.clades ∨ T.lv \ A ∈ T.clades

noncomputable def kr (T : Tr) (i : ℕ) : ℚ := (1/2 : ℚ) ^ T.depth i
noncomputable def aw (T : Tr) (A : Finset ℕ) : ℚ := ∑ i ∈ A, kr T i
noncomputable def G (T : Tr) (A : Finset ℕ) : ℚ := nuE T A + aw T A

lemma nuX_eq (T : Tr) (i : ℕ) : nuX T i = kr T i := by
  unfold nuX kr w px; rw [pow_succ]; ring

lemma lv_nonempty : ∀ T : Tr, T.lv.Nonempty
  | .leaf i => by simp [Tr.lv]
  | .node l r => by simp only [Tr.lv]; exact (lv_nonempty l).mono subset_union_left

lemma clade_sub : ∀ (T : Tr) (c : Finset ℕ), c ∈ T.clades → c ⊆ T.lv
  | .leaf i, c, h => by simp [Tr.clades] at h; subst h; simp [Tr.lv]
  | .node l r, c, h => by
      simp only [Tr.clades, mem_insert, mem_union] at h
      simp only [Tr.lv]
      rcases h with h | h | h
      · subst h; exact Subset.rfl
      · exact (clade_sub l c h).trans subset_union_left
      · exact (clade_sub r c h).trans subset_union_right

lemma kraft : ∀ T : Tr, T.WF → aw T T.lv = 1
  | .leaf i, _ => by simp [aw, kr, Tr.lv, Tr.depth]
  | .node l r, ⟨hl, hr, hd⟩ => by
      unfold aw
      simp only [Tr.lv]
      rw [sum_union hd]
      have e1 : ∑ i ∈ l.lv, kr (.node l r) i = (1/2) * aw l l.lv := by
        unfold aw; rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
        simp [kr, Tr.depth, hi, pow_succ]; ring
      have e2 : ∑ i ∈ r.lv, kr (.node l r) i = (1/2) * aw r r.lv := by
        unfold aw; rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
        have : i ∉ l.lv := fun h => (disjoint_left.mp hd) h hi
        simp [kr, Tr.depth, this, pow_succ]; ring
      rw [e1, e2, kraft l hl, kraft r hr]; norm_num

lemma kr_pos (T : Tr) (i : ℕ) : 0 < kr T i := by unfold kr; positivity

lemma aw_nonneg (T : Tr) (A : Finset ℕ) : 0 ≤ aw T A :=
  sum_nonneg fun i _ => (kr_pos T i).le

lemma aw_le_one (T : Tr) (hT : T.WF) (A : Finset ℕ) (hA : A ⊆ T.lv) : aw T A ≤ 1 := by
  rw [← kraft T hT]; exact sum_le_sum_of_subset_of_nonneg hA fun i _ _ => (kr_pos T i).le

lemma aw_eq_one (T : Tr) (hT : T.WF) (A : Finset ℕ) (hA : A ⊆ T.lv) (h : aw T A = 1) :
    A = T.lv := by
  by_contra hne
  obtain ⟨i, hi, hiA⟩ : ∃ i ∈ T.lv, i ∉ A := by
    by_contra h'; push Not at h'; exact hne (Subset.antisymm hA h')
  have := kraft T hT
  unfold aw at this h
  rw [← sum_sdiff hA] at this
  have hpos : 0 < ∑ x ∈ T.lv \ A, kr T x :=
    sum_pos (fun x _ => kr_pos T x) ⟨i, mem_sdiff.mpr ⟨hi, hiA⟩⟩
  linarith

lemma aw_pos (T : Tr) (A : Finset ℕ) (hA : A.Nonempty) : 0 < aw T A :=
  sum_pos (fun x _ => kr_pos T x) hA

lemma nuE_nonneg (T : Tr) (A : Finset ℕ) : 0 ≤ nuE T A := by
  unfold nuE w; positivity


lemma w_mixed (a b : ℕ) : w (a + b + 2) = (1/2) * ((1/2:ℚ)^a * (1/2:ℚ)^b) := by
  unfold w; rw [pow_add, pow_add]; ring

lemma sdiff_inter (s A : Finset ℕ) : s \ (A ∩ s) = s \ A := by
  ext x; simp

lemma comp_sum (T : Tr) (hT : T.WF) (A : Finset ℕ) :
    ∑ j ∈ T.lv \ A, kr T j = 1 - aw T (A ∩ T.lv) := by
  have h := kraft T hT
  unfold aw at h ⊢
  rw [← sum_sdiff (inter_subset_right : A ∩ T.lv ⊆ T.lv), sdiff_inter] at h
  linarith

lemma node_split (l r : Tr) (hd : Disjoint l.lv r.lv) (A : Finset ℕ) (hA : A ⊆ (Tr.node l r).lv) :
    A = (A ∩ l.lv) ∪ (A ∩ r.lv) ∧ Disjoint (A ∩ l.lv) (A ∩ r.lv) := by
  refine ⟨?_, ?_⟩
  · ext x; constructor
    · intro hx; have := hA hx; simp only [Tr.lv, mem_union] at this
      rcases this with h | h <;> simp [hx, h]
    · intro hx; simp at hx; tauto
  · exact disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hd)

lemma aw_node (l r : Tr) (hd : Disjoint l.lv r.lv) (A : Finset ℕ) (hA : A ⊆ (Tr.node l r).lv) :
    aw (.node l r) A = (1/2) * aw l (A ∩ l.lv) + (1/2) * aw r (A ∩ r.lv) := by
  obtain ⟨e, dj⟩ := node_split l r hd A hA
  unfold aw; conv_lhs => rw [e]
  rw [sum_union dj, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have : i ∈ l.lv := (mem_inter.mp hi).2
    simp [kr, Tr.depth, this, pow_succ]; ring
  · refine sum_congr rfl fun i hi => ?_
    have h2 : i ∈ r.lv := (mem_inter.mp hi).2
    have : i ∉ l.lv := fun h => (disjoint_left.mp hd) h h2
    simp [kr, Tr.depth, this, pow_succ]; ring

lemma nuE_node (l r : Tr) (hl : l.WF) (hr : r.WF) (hd : Disjoint l.lv r.lv) (A : Finset ℕ)
    (hA : A ⊆ (Tr.node l r).lv) :
    nuE (.node l r) A = nuE l (A ∩ l.lv) + nuE r (A ∩ r.lv)
      + (1/2) * aw l (A ∩ l.lv) * (1 - aw r (A ∩ r.lv))
      + (1/2) * aw r (A ∩ r.lv) * (1 - aw l (A ∩ l.lv)) := by
  obtain ⟨e, dj⟩ := node_split l r hd A hA
  have ec : (Tr.node l r).lv \ A = (l.lv \ A) ∪ (r.lv \ A) := by simp [Tr.lv, union_sdiff_distrib]
  have dc : Disjoint (l.lv \ A) (r.lv \ A) :=
    disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hd)
  have hs : ∀ f : ℕ → ℚ, ∑ i ∈ A, f i = ∑ i ∈ A ∩ l.lv, f i + ∑ i ∈ A ∩ r.lv, f i :=
    fun f => by rw [← sum_union dj, ← e]
  unfold nuE
  rw [ec, hs]
  simp_rw [sum_union dc, sum_add_distrib]
  rw [← comp_sum l hl A, ← comp_sum r hr A, sdiff_inter, sdiff_inter]
  unfold aw
  have nl : ∀ i ∈ A ∩ r.lv, i ∉ l.lv := fun i hi h => (disjoint_left.mp hd) h (mem_inter.mp hi).2
  have nl' : ∀ j ∈ r.lv \ A, j ∉ l.lv := fun j hj h => (disjoint_left.mp hd) h (mem_sdiff.mp hj).1
  have t1 : ∑ i ∈ A ∩ l.lv, ∑ j ∈ l.lv \ A, w ((Tr.node l r).plen i j)
      = ∑ i ∈ A ∩ l.lv, ∑ j ∈ l.lv \ A, w (l.plen i j) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp [Tr.plen, (mem_inter.mp hi).2, (mem_sdiff.mp hj).1]
  have t2 : ∑ i ∈ A ∩ l.lv, ∑ j ∈ r.lv \ A, w ((Tr.node l r).plen i j)
      = ∑ i ∈ A ∩ l.lv, ∑ j ∈ r.lv \ A, (1/2) * (kr l i * kr r j) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have hi' := (mem_inter.mp hi).2
    have hj' := nl' j hj
    have hir : i ∉ r.lv := fun h => (disjoint_left.mp hd) hi' h
    simp only [Tr.plen, hi', hj', hir, kr, and_false, false_and, if_false, if_true, and_self]; rw [w_mixed]
  have t3 : ∑ i ∈ A ∩ r.lv, ∑ j ∈ l.lv \ A, w ((Tr.node l r).plen i j)
      = ∑ i ∈ A ∩ r.lv, ∑ j ∈ l.lv \ A, (1/2) * (kr r i * kr l j) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have hi' := nl i hi
    have hj' := (mem_sdiff.mp hj).1
    have hjr : j ∉ r.lv := fun h => (disjoint_left.mp hd) hj' h
    simp only [Tr.plen, hi', hjr, kr, and_false, false_and, if_false, if_true, and_self]; rw [w_mixed]
  have t4 : ∑ i ∈ A ∩ r.lv, ∑ j ∈ r.lv \ A, w ((Tr.node l r).plen i j)
      = ∑ i ∈ A ∩ r.lv, ∑ j ∈ r.lv \ A, w (r.plen i j) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp [Tr.plen, nl i hi, (mem_inter.mp hi).2, (mem_sdiff.mp hj).1]
  rw [t1, t2, t3, t4]
  have m1 : (1/2 * ∑ i ∈ A ∩ l.lv, kr l i) * ∑ j ∈ r.lv \ A, kr r j
      = ∑ i ∈ A ∩ l.lv, ∑ j ∈ r.lv \ A, (1/2) * (kr l i * kr r j) := by
    rw [mul_assoc, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [mul_sum]
  have m2 : (1/2 * ∑ i ∈ A ∩ r.lv, kr r i) * ∑ j ∈ l.lv \ A, kr l j
      = ∑ i ∈ A ∩ r.lv, ∑ j ∈ l.lv \ A, (1/2) * (kr r i * kr l j) := by
    rw [mul_assoc, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [mul_sum]
  rw [m1, m2]
  ring


lemma G_node (l r : Tr) (hl : l.WF) (hr : r.WF) (hd : Disjoint l.lv r.lv) (A : Finset ℕ)
    (hA : A ⊆ (Tr.node l r).lv) :
    G (.node l r) A = G l (A ∩ l.lv) + G r (A ∩ r.lv) - aw l (A ∩ l.lv) * aw r (A ∩ r.lv) := by
  unfold G; rw [nuE_node l r hl hr hd A hA, aw_node l r hd A hA]; ring

lemma G_empty (T : Tr) : G T ∅ = 0 := by simp [G, nuE, aw]

lemma G_full (T : Tr) (hT : T.WF) : G T T.lv = 1 := by
  simp [G, nuE, kraft T hT]

lemma clade_node_iff_l (l r : Tr) (hd : Disjoint l.lv r.lv) (A : Finset ℕ) (hA : A ⊆ l.lv)
    (hne : A.Nonempty) : A ∈ (Tr.node l r).clades ↔ A ∈ l.clades := by
  simp only [Tr.clades, mem_insert, mem_union]
  constructor
  · rintro (h | h | h)
    · exfalso
      obtain ⟨j, hj⟩ := lv_nonempty r
      have : j ∈ A := by rw [h]; exact mem_union_right _ hj
      exact (disjoint_left.mp hd) (hA this) hj
    · exact h
    · exfalso
      obtain ⟨j, hj⟩ := hne
      exact (disjoint_left.mp hd) (hA hj) (clade_sub r A h hj)
  · intro h; exact Or.inr (Or.inl h)

lemma clade_node_iff_r (l r : Tr) (hd : Disjoint l.lv r.lv) (A : Finset ℕ) (hA : A ⊆ r.lv)
    (hne : A.Nonempty) : A ∈ (Tr.node l r).clades ↔ A ∈ r.clades := by
  simp only [Tr.clades, mem_insert, mem_union]
  constructor
  · rintro (h | h | h)
    · exfalso
      obtain ⟨j, hj⟩ := lv_nonempty l
      have : j ∈ A := by rw [h]; exact mem_union_left _ hj
      exact (disjoint_left.mp hd) hj (hA this)
    · exfalso
      obtain ⟨j, hj⟩ := hne
      exact (disjoint_left.mp hd) (clade_sub l A h hj) (hA hj)
    · exact h
  · intro h; exact Or.inr (Or.inr h)

/-- **Split lemma** (cf. Forcey–Keefe–Sands, Lemma 6.1): for a nonempty set `A` of leaves,
`Σ_{i∈A, j∉A} 2^(1-p_ij) + Σ_{i∈A} 2^(1-p_ix) ≥ 1`, with equality iff `A` is a clade. -/
theorem split_lemma : ∀ (T : Tr), T.WF → ∀ A : Finset ℕ, A ⊆ T.lv → A.Nonempty →
    1 ≤ G T A ∧ (G T A = 1 ↔ A ∈ T.clades)
  | .leaf i, _, A, hA, hne => by
      have : A = {i} := by
        simp only [Tr.lv] at hA
        exact (subset_singleton_iff.mp hA).resolve_left hne.ne_empty
      subst this
      have h1 : G (.leaf i) {i} = 1 := by simp [G, nuE, aw, kr, Tr.lv, Tr.depth]
      simp [h1, Tr.clades]
  | .node l r, ⟨hl, hr, hd⟩, A, hA, hne => by
      obtain ⟨e, _⟩ := node_split l r hd A hA
      rw [G_node l r hl hr hd A hA]
      by_cases hL : (A ∩ l.lv).Nonempty <;> by_cases hR : (A ∩ r.lv).Nonempty
      · obtain ⟨g1, i1⟩ := split_lemma l hl _ inter_subset_right hL
        obtain ⟨g2, i2⟩ := split_lemma r hr _ inter_subset_right hR
        have a1 := aw_le_one l hl (A ∩ l.lv) inter_subset_right
        have a2 := aw_le_one r hr (A ∩ r.lv) inter_subset_right
        have b1 := aw_nonneg l (A ∩ l.lv)
        have b2 := aw_nonneg r (A ∩ r.lv)
        have hp : aw l (A ∩ l.lv) * aw r (A ∩ r.lv) ≤ 1 := by nlinarith
        refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
        · have q1 : aw l (A ∩ l.lv) = 1 := by nlinarith
          have q2 : aw r (A ∩ r.lv) = 1 := by nlinarith
          have f1 := aw_eq_one l hl _ inter_subset_right q1
          have f2 := aw_eq_one r hr _ inter_subset_right q2
          have : A = l.lv ∪ r.lv := by rw [e, f1, f2]
          simp [Tr.clades, this]
        · -- a clade meeting both sides is the whole leaf set
          have hfull : A = l.lv ∪ r.lv := by
            simp only [Tr.clades, mem_insert, mem_union] at h
            rcases h with h | h | h
            · exact h
            · exfalso; obtain ⟨j, hj⟩ := hR
              exact (disjoint_left.mp hd) (clade_sub l A h (mem_inter.mp hj).1) (mem_inter.mp hj).2
            · exfalso; obtain ⟨j, hj⟩ := hL
              exact (disjoint_left.mp hd) (mem_inter.mp hj).2 (clade_sub r A h (mem_inter.mp hj).1)
          have f1 : A ∩ l.lv = l.lv := by rw [hfull]; ext x; simp
          have f2 : A ∩ r.lv = r.lv := by rw [hfull]; ext x; simp
          rw [f1, f2, G_full l hl, G_full r hr, kraft l hl, kraft r hr]; norm_num
      · have hRe : A ∩ r.lv = ∅ := not_nonempty_iff_eq_empty.mp hR
        have hAl : A ⊆ l.lv := by
          intro x hx; rw [e, hRe, union_empty] at hx; exact (mem_inter.mp hx).2
        have hAe : A ∩ l.lv = A := inter_eq_left.mpr hAl
        rw [hRe, G_empty, hAe, clade_node_iff_l l r hd A hAl hne]
        simp [aw]
        exact split_lemma l hl A hAl hne
      · have hLe : A ∩ l.lv = ∅ := not_nonempty_iff_eq_empty.mp hL
        have hAr : A ⊆ r.lv := by
          intro x hx; rw [e, hLe, empty_union] at hx; exact (mem_inter.mp hx).2
        have hAe : A ∩ r.lv = A := inter_eq_left.mpr hAr
        rw [hLe, G_empty, hAe, clade_node_iff_r l r hd A hAr hne]
        simp [aw]
        exact split_lemma r hr A hAr hne
      · exfalso
        obtain ⟨x, hx⟩ := hne
        rw [e] at hx
        rcases mem_union.mp hx with h | h
        · exact hL ⟨x, h⟩
        · exact hR ⟨x, h⟩


lemma plen_symm : ∀ (T : Tr), T.WF → ∀ i ∈ T.lv, ∀ j ∈ T.lv, T.plen i j = T.plen j i
  | .leaf _, _, _, _, _, _ => rfl
  | .node l r, ⟨hl, hr, hd⟩, i, hi, j, hj => by
      simp only [Tr.lv, mem_union] at hi hj
      have nlr : ∀ x, x ∈ l.lv → x ∉ r.lv := fun x h h' => (disjoint_left.mp hd) h h'
      have nrl : ∀ x, x ∈ r.lv → x ∉ l.lv := fun x h h' => (disjoint_left.mp hd) h' h
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · simp only [Tr.plen, hi, hj, and_self, if_true]; exact plen_symm l hl i hi j hj
      · simp only [Tr.plen, hi, hj, nlr i hi, nrl j hj, and_false, false_and, if_false, if_true]
        ring
      · simp only [Tr.plen, hi, hj, nlr j hj, nrl i hi, and_false, false_and, if_false, if_true]
        ring
      · simp only [Tr.plen, hi, hj, nrl i hi, nrl j hj, and_self, false_and, if_false, if_true]
        exact plen_symm r hr i hi j hj

lemma nuE_compl (T : Tr) (hT : T.WF) (A : Finset ℕ) (hA : A ⊆ T.lv) :
    nuE T (T.lv \ A) = nuE T A := by
  unfold nuE
  rw [Finset.sdiff_sdiff_eq_self hA, Finset.sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [plen_symm T hT j (mem_sdiff.mp hj).1 i (hA hi)]

/-- Whether the restriction of `s` to its taxa `L` displays the split `A | L \ A` is decided
by the reduced weight: the edge coordinate of the split and the coordinates `ν_i`. -/
theorem displays_iff (s : Tr) (hs : s.WF) (A : Finset ℕ) (hA : A ⊆ s.lv) (h1 : A.Nonempty)
    (h2 : (s.lv \ A).Nonempty) :
    Displays s A ↔
      (nuE s A + ∑ i ∈ A, nuX s i = 1 ∨ nuE s A + ∑ i ∈ s.lv \ A, nuX s i = 1) := by
  have eA : nuE s A + ∑ i ∈ A, nuX s i = G s A := by simp [G, aw, nuX_eq]
  have eB : nuE s A + ∑ i ∈ s.lv \ A, nuX s i = G s (s.lv \ A) := by
    simp [G, aw, nuX_eq, nuE_compl s hs A hA]
  rw [eA, eB, (split_lemma s hs A hA h1).2, (split_lemma s hs _ sdiff_subset h2).2]
  rfl

/-- **Answer to Cueto–Matsen (arXiv 1001.5241, end of Sec. 4).**  Let `s`, `s'` be upper trees
on the same taxa `L` plus the rogue taxon `x` (each stored rooted at `x`), and let `E` be any
family of splits `A | L \ A` of `L` (e.g. the splits of the lower tree `t`).  If the reduced
weights agree on the coordinates of `E` and on all coordinates `ν_i`, then `s|L` and `s'|L`
display exactly the same splits from `E`. -/
theorem same_displayed_splits (s s' : Tr) (hs : s.WF) (hs' : s'.WF) (hL : s.lv = s'.lv)
    (E : Finset (Finset ℕ)) (hE : ∀ A ∈ E, A ⊆ s.lv ∧ A.Nonempty ∧ (s.lv \ A).Nonempty)
    (hνE : ∀ A ∈ E, nuE s A = nuE s' A) (hνX : ∀ i ∈ s.lv, nuX s i = nuX s' i) :
    ∀ A ∈ E, (Displays s A ↔ Displays s' A) := by
  intro A hAE
  obtain ⟨hA, h1, h2⟩ := hE A hAE
  have hA' : A ⊆ s'.lv := hL ▸ hA
  have h2' : (s'.lv \ A).Nonempty := hL ▸ h2
  rw [displays_iff s hs A hA h1 h2, displays_iff s' hs' A hA' h1 h2', hνE A hAE, ← hL]
  have q1 : ∑ i ∈ A, nuX s i = ∑ i ∈ A, nuX s' i :=
    sum_congr rfl fun i hi => hνX i (hA hi)
  have q2 : ∑ i ∈ s.lv \ A, nuX s i = ∑ i ∈ s.lv \ A, nuX s' i :=
    sum_congr rfl fun i hi => hνX i (mem_sdiff.mp hi).1
  rw [q1, q2]

/-- Hence the number of splits of `E` shared with `s|L` is the same for `s` and `s'`. -/
theorem same_shared_count (s s' : Tr) (hs : s.WF) (hs' : s'.WF) (hL : s.lv = s'.lv)
    (E : Finset (Finset ℕ)) (hE : ∀ A ∈ E, A ⊆ s.lv ∧ A.Nonempty ∧ (s.lv \ A).Nonempty)
    (hνE : ∀ A ∈ E, nuE s A = nuE s' A) (hνX : ∀ i ∈ s.lv, nuX s i = nuX s' i)
    [DecidablePred (Displays s)] [DecidablePred (Displays s')] :
    E.filter (Displays s) = E.filter (Displays s') := by
  ext A
  simp only [mem_filter]
  constructor
  · rintro ⟨h, hd⟩; exact ⟨h, (same_displayed_splits s s' hs hs' hL E hE hνE hνX A h).1 hd⟩
  · rintro ⟨h, hd⟩; exact ⟨h, (same_displayed_splits s s' hs hs' hL E hE hνE hνX A h).2 hd⟩


lemma clade_nonempty : ∀ (T : Tr) (c : Finset ℕ), c ∈ T.clades → c.Nonempty
  | .leaf i, c, h => by simp [Tr.clades] at h; subst h; simp
  | .node l r, c, h => by
      simp only [Tr.clades, mem_insert, mem_union] at h
      rcases h with h | h | h
      · subst h; exact (lv_nonempty l).mono subset_union_left
      · exact clade_nonempty l c h
      · exact clade_nonempty r c h

/-- The same, with `E` the splits of a lower tree `t` on the same taxa (`t` stored rooted at
any vertex: its edges are the clades other than the whole leaf set). -/
theorem cueto_matsen (s s' t : Tr) (hs : s.WF) (hs' : s'.WF) (hL : s.lv = s'.lv)
    (htL : t.lv = s.lv)
    (hνE : ∀ A ∈ t.clades.erase t.lv, nuE s A = nuE s' A)
    (hνX : ∀ i ∈ s.lv, nuX s i = nuX s' i) :
    ∀ A ∈ t.clades.erase t.lv, (Displays s A ↔ Displays s' A) := by
  refine same_displayed_splits s s' hs hs' hL _ (fun A hA => ?_) hνE hνX
  obtain ⟨hne, hc⟩ := mem_erase.mp hA
  have hsub := clade_sub t A hc
  refine ⟨htL ▸ hsub, clade_nonempty t A hc, ?_⟩
  rw [← htL]
  obtain ⟨x, hx, hxA⟩ : ∃ x ∈ t.lv, x ∉ A := by
    by_contra h'; push Not at h'; exact hne (Subset.antisymm hsub h')
  exact ⟨x, mem_sdiff.mpr ⟨hx, hxA⟩⟩

/-! ### Robinson–Foulds distance -/

/-- the splits `{A, L \ A}` of the unrooted tree on `L = T.lv` (trivial splits included;
they are shared by all trees on `L`, so including them does not change the RF distance) -/
def splits (T : Tr) : Finset (Finset (Finset ℕ)) :=
  (T.clades.erase T.lv).image (fun A => ({A, T.lv \ A} : Finset (Finset ℕ)))

/-- Robinson–Foulds distance: size of the symmetric difference of the split sets -/
def RF (T t : Tr) : ℕ := (splits T \ splits t).card + (splits t \ splits T).card

lemma clades_card : ∀ T : Tr, T.WF → T.clades.card + 1 = 2 * T.lv.card
  | .leaf i, _ => by simp [Tr.clades, Tr.lv]
  | .node l r, ⟨hl, hr, hd⟩ => by
      have dj : Disjoint l.clades r.clades := by
        rw [disjoint_left]; intro c hc hc'
        obtain ⟨x, hx⟩ := clade_nonempty l c hc
        exact (disjoint_left.mp hd) (clade_sub l c hc hx) (clade_sub r c hc' hx)
      have nm : l.lv ∪ r.lv ∉ l.clades ∪ r.clades := by
        intro h
        obtain ⟨a, ha⟩ := lv_nonempty l
        obtain ⟨b, hb⟩ := lv_nonempty r
        rcases mem_union.mp h with h | h
        · exact (disjoint_left.mp hd) (clade_sub l _ h (mem_union_right _ hb)) hb
        · exact (disjoint_left.mp hd) ha (clade_sub r _ h (mem_union_left _ ha))
      simp only [Tr.clades, Tr.lv]
      rw [card_insert_of_notMem nm, card_union_of_disjoint dj, card_union_of_disjoint hd]
      have := clades_card l hl; have := clades_card r hr; omega

/-- in `node l r`, a proper clade whose complement is also a clade is `l.lv` or `r.lv` -/
lemma compl_clade (l r : Tr) (hd : Disjoint l.lv r.lv) (c : Finset ℕ)
    (hc : c ∈ (Tr.node l r).clades) (hcL : c ≠ (Tr.node l r).lv)
    (hc' : (Tr.node l r).lv \ c ∈ (Tr.node l r).clades) : c = l.lv ∨ c = r.lv := by
  simp only [Tr.clades, Tr.lv, mem_insert, mem_union] at hc hc' hcL
  have cne := clade_nonempty (.node l r) c (by simp [Tr.clades]; tauto)
  rcases hc with h | h | h
  · exact absurd h hcL
  · -- c ⊆ l.lv
    have csub := clade_sub l c h
    by_contra hne; push Not at hne
    obtain ⟨y, hy, hyc⟩ : ∃ y ∈ l.lv, y ∉ c := by
      by_contra h'; push Not at h'; exact hne.1 (Subset.antisymm csub h')
    obtain ⟨b, hb⟩ := lv_nonempty r
    have hbm : b ∈ (l.lv ∪ r.lv) \ c := mem_sdiff.mpr ⟨mem_union_right _ hb,
      fun h => (disjoint_left.mp hd) (csub h) hb⟩
    have hym : y ∈ (l.lv ∪ r.lv) \ c := mem_sdiff.mpr ⟨mem_union_left _ hy, hyc⟩
    rcases hc' with h2 | h2 | h2
    · obtain ⟨x, hx⟩ := cne
      have : x ∈ (l.lv ∪ r.lv) \ c := by rw [h2]; exact mem_union_left _ (csub hx)
      exact (mem_sdiff.mp this).2 hx
    · exact (disjoint_left.mp hd) (clade_sub l _ h2 hbm) hb
    · exact (disjoint_left.mp hd) hy (clade_sub r _ h2 hym)
  · have csub := clade_sub r c h
    by_contra hne; push Not at hne
    obtain ⟨y, hy, hyc⟩ : ∃ y ∈ r.lv, y ∉ c := by
      by_contra h'; push Not at h'; exact hne.2 (Subset.antisymm csub h')
    obtain ⟨a, ha⟩ := lv_nonempty l
    have ham : a ∈ (l.lv ∪ r.lv) \ c := mem_sdiff.mpr ⟨mem_union_left _ ha,
      fun h => (disjoint_left.mp hd) ha (csub h)⟩
    have hym : y ∈ (l.lv ∪ r.lv) \ c := mem_sdiff.mpr ⟨mem_union_right _ hy, hyc⟩
    rcases hc' with h2 | h2 | h2
    · obtain ⟨x, hx⟩ := cne
      have : x ∈ (l.lv ∪ r.lv) \ c := by rw [h2]; exact mem_union_right _ (csub hx)
      exact (mem_sdiff.mp this).2 hx
    · exact (disjoint_left.mp hd) (clade_sub l _ h2 hym) hy
    · exact (disjoint_left.mp hd) ha (clade_sub r _ h2 ham)

lemma pair_eq {L c c' : Finset ℕ} (h : ({c, L \ c} : Finset (Finset ℕ)) = {c', L \ c'}) :
    c = c' ∨ c = L \ c' := by
  have : c ∈ ({c', L \ c'} : Finset (Finset ℕ)) := by rw [← h]; simp
  simpa using this

/-- every well-formed tree with `n ≥ 2` taxa has `2n - 3` splits (trivial ones included) -/
lemma splits_card (l r : Tr) (hT : (Tr.node l r).WF) :
    (splits (.node l r)).card + 3 = 2 * (Tr.node l r).lv.card := by
  obtain ⟨hl, hr, hd⟩ := hT
  set T := Tr.node l r
  have hcl := clades_card T ⟨hl, hr, hd⟩
  have hLmem : T.lv ∈ T.clades := by simp [T, Tr.clades, Tr.lv]
  have hlmem : l.lv ∈ T.clades := by
    simp only [T, Tr.clades, mem_insert, mem_union]; right; left
    cases l <;> simp [Tr.clades, Tr.lv]
  have hrmem : r.lv ∈ T.clades := by
    simp only [T, Tr.clades, mem_insert, mem_union]; right; right
    cases r <;> simp [Tr.clades, Tr.lv]
  have hlL : l.lv ≠ T.lv := by
    intro h; obtain ⟨b, hb⟩ := lv_nonempty r
    have : b ∈ l.lv := by rw [h]; simp [T, Tr.lv, hb]
    exact (disjoint_left.mp hd) this hb
  have hrL : r.lv ≠ T.lv := by
    intro h; obtain ⟨a, ha⟩ := lv_nonempty l
    have : a ∈ r.lv := by rw [h]; simp [T, Tr.lv, ha]
    exact (disjoint_left.mp hd) ha this
  have hTlr : T.lv \ l.lv = r.lv := by
    ext x; simp only [T, Tr.lv, mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩; exact absurd h1 h2; exact h1
    · intro h; exact ⟨Or.inr h, fun h' => (disjoint_left.mp hd) h' h⟩
  have hTrl : T.lv \ r.lv = l.lv := by
    ext x; simp only [T, Tr.lv, mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩; exact h1; exact absurd h1 h2
    · intro h; exact ⟨Or.inl h, fun h' => (disjoint_left.mp hd) h h'⟩
  set S := T.clades.erase T.lv
  set S' := S.erase r.lv
  have hrS : r.lv ∈ S := mem_erase.mpr ⟨hrL, hrmem⟩
  have hlS' : l.lv ∈ S' := mem_erase.mpr ⟨fun h => hlL (by
      obtain ⟨a, ha⟩ := lv_nonempty l
      exact absurd (h ▸ ha) (fun h' => (disjoint_left.mp hd) ha h')), mem_erase.mpr ⟨hlL, hlmem⟩⟩
  let f : Finset ℕ → Finset (Finset ℕ) := fun A => {A, T.lv \ A}
  have himg : S.image f = S'.image f := by
    have : S = insert r.lv S' := (insert_erase hrS).symm
    rw [this, image_insert]
    apply insert_eq_of_mem
    refine mem_image.mpr ⟨l.lv, hlS', ?_⟩
    simp only [f, hTlr, hTrl]; exact pair_comm _ _
  have inj : Set.InjOn f S' := by
    intro c hc c' hc' h
    have hc1 := mem_erase.mp hc; have hc2 := mem_erase.mp hc1.2
    have hc1' := mem_erase.mp hc'; have hc2' := mem_erase.mp hc1'.2
    rcases pair_eq h with h1 | h1
    · exact h1
    · exfalso
      have hsub' := clade_sub T c' hc2'.2
      have hcomp : T.lv \ c = c' := by rw [h1]; exact Finset.sdiff_sdiff_eq_self hsub'
      have : T.lv \ c ∈ T.clades := hcomp ▸ hc2'.2
      rcases compl_clade l r hd c hc2.2 hc2.1 this with h2 | h2
      · apply hc1'.1; rw [← hcomp, h2, hTlr]
      · exact hc1.1 h2
  have : (splits T).card = S'.card := by
    unfold splits; rw [show (T.clades.erase T.lv).image _ = S.image f from rfl, himg,
      card_image_of_injOn inj]
  rw [this, card_erase_of_mem hrS, card_erase_of_mem hLmem]
  have h2 : 2 ≤ T.clades.card := by
    have : ({T.lv, r.lv} : Finset (Finset ℕ)) ⊆ T.clades := by
      intro x hx; simp at hx; rcases hx with h | h <;> subst h; exacts [hLmem, hrmem]
    have := card_le_card this; rw [card_pair (Ne.symm hrL)] at this; exact this
  omega

lemma mem_splits_iff (T : Tr) (hT : T.WF) (A : Finset ℕ) (hA : A ⊆ T.lv) (h1 : A.Nonempty)
    (h2 : (T.lv \ A).Nonempty) : ({A, T.lv \ A} : Finset (Finset ℕ)) ∈ splits T ↔ Displays T A := by
  unfold splits Displays
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := mem_image.mp h
    have hcs := clade_sub T c (mem_erase.mp hc).2
    rcases pair_eq he with h' | h'
    · left; rw [← h']; exact (mem_erase.mp hc).2
    · right; rw [show T.lv \ A = c by rw [h']]; exact (mem_erase.mp hc).2
  · rintro (h | h)
    · refine mem_image.mpr ⟨A, mem_erase.mpr ⟨?_, h⟩, rfl⟩
      intro e; obtain ⟨x, hx⟩ := h2; rw [e] at hx; simp at hx
    · refine mem_image.mpr ⟨T.lv \ A, mem_erase.mpr ⟨?_, h⟩, ?_⟩
      · intro e; obtain ⟨x, hx⟩ := h1
        have : x ∈ T.lv \ A := by rw [e]; exact hA hx
        exact (mem_sdiff.mp this).2 hx
      · rw [Finset.sdiff_sdiff_eq_self hA]; exact pair_comm _ _

lemma inter_splits_eq (s s' t : Tr) (hs : s.WF) (hs' : s'.WF) (ht : t.WF) (hL : s.lv = s'.lv)
    (htL : t.lv = s.lv)
    (hνE : ∀ A ∈ t.clades.erase t.lv, nuE s A = nuE s' A)
    (hνX : ∀ i ∈ s.lv, nuX s i = nuX s' i) :
    splits t ∩ splits s = splits t ∩ splits s' := by
  have key := cueto_matsen s s' t hs hs' hL htL hνE hνX
  ext P
  simp only [mem_inter]
  constructor <;> rintro ⟨hP, hP2⟩ <;> refine ⟨hP, ?_⟩ <;>
  · obtain ⟨A, hA, rfl⟩ := mem_image.mp hP
    obtain ⟨hne, hc⟩ := mem_erase.mp hA
    have hsub := clade_sub t A hc
    have h1 := clade_nonempty t A hc
    have h2 : (t.lv \ A).Nonempty := by
      obtain ⟨x, hx, hxA⟩ : ∃ x ∈ t.lv, x ∉ A := by
        by_contra h'; push Not at h'; exact hne (Subset.antisymm hsub h')
      exact ⟨x, mem_sdiff.mpr ⟨hx, hxA⟩⟩
    first
    | (rw [htL] at hsub h2 hP2 ⊢
       rw [mem_splits_iff s hs A hsub h1 h2] at hP2
       rw [hL] at hsub h2 ⊢
       rw [mem_splits_iff s' hs' A hsub h1 h2]
       exact (key A hA).1 hP2)
    | (rw [htL, hL] at hsub h2 hP2 ⊢
       rw [mem_splits_iff s' hs' A hsub h1 h2] at hP2
       rw [← hL] at hsub h2 ⊢
       rw [mem_splits_iff s hs A hsub h1 h2]
       exact (key A hA).2 hP2)

/-- **Headline.**  Cueto–Matsen (arXiv 1001.5241, end of Sec. 4): two upper trees `s`, `s'`
(rogue taxon `x` at the root) with the same reduced weight on the lower tree `t` have the same
Robinson–Foulds distance to `t` after restriction to the lower taxa. -/
theorem rf_equal (s s' t : Tr) (hs : s.WF) (hs' : s'.WF) (ht : t.WF) (hL : s.lv = s'.lv)
    (htL : t.lv = s.lv) (hn : 2 ≤ s.lv.card)
    (hνE : ∀ A ∈ t.clades.erase t.lv, nuE s A = nuE s' A)
    (hνX : ∀ i ∈ s.lv, nuX s i = nuX s' i) :
    RF s t = RF s' t := by
  have hI := inter_splits_eq s s' t hs hs' ht hL htL hνE hνX
  have cnt : ∀ T : Tr, T.WF → 2 ≤ T.lv.card → (splits T).card + 3 = 2 * T.lv.card := by
    intro T hT h2
    cases T with
    | leaf i => simp [Tr.lv] at h2
    | node l r => exact splits_card l r hT
  have c1 := cnt s hs hn
  have c2 := cnt s' hs' (hL ▸ hn)
  rw [hL] at c1
  have e1 := card_sdiff_add_card_inter (splits s) (splits t)
  have e2 := card_sdiff_add_card_inter (splits s') (splits t)
  have e3 := card_sdiff_add_card_inter (splits t) (splits s)
  have e4 := card_sdiff_add_card_inter (splits t) (splits s')
  rw [inter_comm] at e1 e2
  rw [hI] at e1 e3
  unfold RF; omega

end Rogue

#print axioms Rogue.same_shared_count
#print axioms Rogue.split_lemma
#print axioms Rogue.cueto_matsen
#print axioms Rogue.rf_equal
