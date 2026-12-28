import Mathlib

/-!
# Simplices with nonobtuse k-faces (Brandts–Cihangir, LAA 506 (2016), Conjecture 3.25)

Points `v : ι → V` in a real inner product space, `ι` finite; a face is a finset `T` of indices.
An inward normal of the face `T` at its vertex `i` (i.e. to the facet of `T` opposite `v i`) is a
vector in the direction of `T`, orthogonal to that facet, pointing towards `v i`.
The dihedral angle between the facets opposite `i` and `j` is `π - angle q q'`.
-/

open Finset InnerProductGeometry Real RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace NonobtuseFaces

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `q` is an inward normal of the face `T` to its facet opposite the vertex `v i`. -/
def IsNormal (v : ι → V) (T : Finset ι) (i : ι) (q : V) : Prop :=
  q ∈ vectorSpan ℝ (v '' (T : Set ι)) ∧
  (∀ a ∈ T, ∀ b ∈ T, a ≠ i → b ≠ i → ⟪q, v a - v b⟫ = 0) ∧
  (∀ b ∈ T, b ≠ i → 0 < ⟪q, v i - v b⟫)

/-- Dihedral angle between two facets with inward normals `q`, `q'`. -/
noncomputable def dihedral (q q' : V) : ℝ := π - angle q q'

/-- In the face `T`, the facets opposite `v i` and `v j` make an obtuse dihedral angle. -/
def Obtuse (v : ι → V) (T : Finset ι) (i j : ι) : Prop :=
  ∃ q q', IsNormal v T i q ∧ IsNormal v T j q' ∧ π / 2 < dihedral q q'

/-- The face `T` (as a simplex in its own affine hull) is nonobtuse. -/
def Nonobtuse (v : ι → V) (T : Finset ι) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ Obtuse v T i j

lemma dihedral_obtuse_iff (q q' : V) : π / 2 < dihedral q q' ↔ 0 < ⟪q, q'⟫ := by
  have := (inner_nonpos_iff_pi_div_two_le_angle (x := q) (y := q')).not
  push_neg at this
  rw [this, dihedral]; constructor <;> intro h <;> linarith

lemma inner_eq_zero_of_forall {v : ι → V} {T : Finset ι} {z : V}
    (hz : z ∈ vectorSpan ℝ (v '' (T : Set ι)))
    (h : ∀ a ∈ T, ∀ b ∈ T, ⟪z, v a - v b⟫ = 0) : z = 0 := by
  have key : ∀ u ∈ vectorSpan ℝ (v '' (T : Set ι)), ⟪z, u⟫ = 0 := by
    intro u hu
    rw [vectorSpan_def] at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p1, ⟨a, ha, rfl⟩, p2, ⟨b, hb, rfl⟩, rfl⟩ := hx
      simpa [vsub_eq_sub] using h a ha b hb
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  exact inner_self_eq_zero.1 (key z hz)

lemma IsNormal.inner_eq {v : ι → V} {T : Finset ι} {i : ι} {q : V} (h : IsNormal v T i q)
    {b c : ι} (hb : b ∈ T) (hc : c ∈ T) (hbi : b ≠ i) (hci : c ≠ i) :
    ⟪q, v i - v b⟫ = ⟪q, v i - v c⟫ := by
  have := h.2.1 c hc b hb hci hbi
  have e : v i - v b = (v i - v c) + (v c - v b) := by abel
  rw [e, inner_add_right, this, add_zero]

/-- Inward normals of the same facet are positive multiples of each other. -/
lemma IsNormal.smul_eq {v : ι → V} {T : Finset ι} {i : ι} {q q' : V} (hi : i ∈ T)
    {b : ι} (hb : b ∈ T) (hbi : b ≠ i) (h : IsNormal v T i q) (h' : IsNormal v T i q') :
    ∃ c : ℝ, 0 < c ∧ q' = c • q := by
  set α := ⟪q, v i - v b⟫
  set β := ⟪q', v i - v b⟫
  have hα : 0 < α := h.2.2 b hb hbi
  have hβ : 0 < β := h'.2.2 b hb hbi
  refine ⟨β / α, div_pos hβ hα, ?_⟩
  have hz : α • q' - β • q = 0 := by
    apply inner_eq_zero_of_forall (T := T) (v := v)
    · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h'.1) (Submodule.smul_mem _ _ h.1)
    · intro a ha c hc
      -- value of ⟪q, v a - v c⟫ in terms of α
      have gen : ∀ (r : V), IsNormal v T i r → ⟪r, v a - v c⟫ =
          (if a = i then ⟪r, v i - v b⟫ else 0) - (if c = i then ⟪r, v i - v b⟫ else 0) := by
        intro r hr
        by_cases hai : a = i <;> by_cases hci : c = i
        · subst hai; subst hci; simp
        · subst hai
          simp only [if_true, if_neg hci, sub_zero]
          exact hr.inner_eq hc hb hci hbi
        · subst hci
          simp only [if_true, if_neg hai, zero_sub]
          have := hr.inner_eq ha hb hai hbi
          rw [← neg_sub, inner_neg_right, this]
        · simp only [if_neg hai, if_neg hci, sub_zero]
          exact hr.2.1 a ha c hc hai hci
      rw [inner_sub_left, inner_smul_left, inner_smul_left, gen q h, gen q' h']
      simp only [conj_trivial]
      split_ifs <;> ring
  rw [sub_eq_zero] at hz
  have : q' = α⁻¹ • (β • q) := by rw [← hz, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  rw [this, smul_smul, div_eq_inv_mul]

/-- Obtuseness does not depend on the choice of normals. -/
lemma obtuse_iff {v : ι → V} {T : Finset ι} {i j : ι} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j)
    {q q' : V} (hq : IsNormal v T i q) (hq' : IsNormal v T j q') :
    Obtuse v T i j ↔ 0 < ⟪q, q'⟫ := by
  constructor
  · rintro ⟨r, r', hr, hr', hd⟩
    rw [dihedral_obtuse_iff] at hd
    obtain ⟨c, hc, rfl⟩ := hq.smul_eq hi hj hij.symm hr
    obtain ⟨c', hc', rfl⟩ := hq'.smul_eq hj hi hij hr'
    rw [inner_smul_left, inner_smul_right] at hd
    simp only [conj_trivial] at hd
    by_contra hn; push_neg at hn
    have : c * (c' * ⟪q, q'⟫) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc.le (mul_nonpos_of_nonneg_of_nonpos hc'.le hn)
    linarith
  · intro h; exact ⟨q, q', hq, hq', (dihedral_obtuse_iff q q').2 h⟩

lemma obtuse_comm {v : ι → V} {T : Finset ι} {i j : ι} : Obtuse v T i j ↔ Obtuse v T j i := by
  constructor <;> rintro ⟨q, q', h, h', hd⟩ <;>
    exact ⟨q', q, h', h, by rw [dihedral, angle_comm]; exact hd⟩

/-- Lemma 1 of the write-up. -/
lemma key_inner {v : ι → V} {T Φ : Finset ι} {u w : ι} {q : V} (hq : IsNormal v T u q)
    (hΦ : Φ ⊆ T) (hw : w ∈ T) (huw : u ≠ w) (lam : ι → ℝ) (hlam : ∑ t ∈ Φ, lam t = 1)
    (huΦ : u ∈ Φ) :
    ⟪q, v w - ∑ t ∈ Φ, lam t • v t⟫ = - lam u * ⟪q, v u - v w⟫ := by
  have e : v w - ∑ t ∈ Φ, lam t • v t = ∑ t ∈ Φ, lam t • (v w - v t) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hlam, one_smul]
  rw [e, inner_sum, ← add_sum_erase _ _ huΦ]
  have : ∑ t ∈ Φ.erase u, ⟪q, lam t • (v w - v t)⟫ = 0 := by
    apply sum_eq_zero; intro t ht
    rw [inner_smul_right, hq.2.1 w hw t (hΦ (mem_of_mem_erase ht)) huw.symm (ne_of_mem_erase ht),
      mul_zero]
  rw [this, add_zero, inner_smul_right, ← neg_sub, inner_neg_right]; ring

/-- Existence of the foot of the perpendicular on the affine hull of a face. -/
lemma exists_foot (v : ι → V) (A : Finset ι) (hA : A.Nonempty) (x : V) :
    ∃ lam : ι → ℝ, ∑ t ∈ A, lam t = 1 ∧
      ∀ a ∈ A, ∀ b ∈ A, ⟪x - ∑ t ∈ A, lam t • v t, v a - v b⟫ = 0 := by
  have hne : Nonempty (affineSpan ℝ (v '' (A : Set ι))) := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨⟨v a, subset_affineSpan ℝ _ ⟨a, ha, rfl⟩⟩⟩
  set p := (EuclideanGeometry.orthogonalProjection (affineSpan ℝ (v '' (A : Set ι))) x : V)
  have hp : p ∈ affineSpan ℝ (v '' (A : Set ι)) := EuclideanGeometry.orthogonalProjection_mem _
  have horth : ∀ u ∈ vectorSpan ℝ (v '' (A : Set ι)), ⟪x - p, u⟫ = 0 := by
    intro u hu
    have h := EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal
      (affineSpan ℝ (v '' (A : Set ι))) x
    have hu' : u ∈ (affineSpan ℝ (v '' (A : Set ι))).direction := by
      rw [direction_affineSpan]; exact hu
    have := Submodule.inner_right_of_mem_orthogonal hu' h
    rw [real_inner_comm]; simpa [vsub_eq_sub] using this
  obtain ⟨fs, w, hfs, hw, hpw⟩ := eq_affineCombination_of_mem_affineSpan_image hp
  refine ⟨fun t => if t ∈ fs then w t else 0, ?_, ?_⟩
  · rw [← hw]; rw [sum_ite_mem]; congr 1
    exact Finset.inter_eq_right.2 (fun t ht => by exact_mod_cast hfs ht)
  · intro a ha b hb
    have hpe : ∑ t ∈ A, (if t ∈ fs then w t else 0) • v t = p := by
      rw [hpw, affineCombination_eq_linear_combination _ _ _ hw]
      simp only [ite_smul, zero_smul]
      rw [sum_ite_mem]; congr 1
      exact Finset.inter_eq_right.2 (fun t ht => by exact_mod_cast hfs ht)
    rw [hpe]
    exact horth _ (by simpa [vsub_eq_sub] using
      vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem v ha) (Set.mem_image_of_mem v hb))

/-- Barycentric coordinates are unique. -/
lemma coords_unique {v : ι → V} (hv : AffineIndependent ℝ v) {A : Finset ι} {w1 w2 : ι → ℝ}
    (h1 : ∑ t ∈ A, w1 t = 1) (h2 : ∑ t ∈ A, w2 t = 1)
    (he : ∑ t ∈ A, w1 t • v t = ∑ t ∈ A, w2 t • v t) : ∀ a ∈ A, w1 a = w2 a := by
  intro a ha
  have := (affineIndependent_iff_indicator_eq_of_affineCombination_eq ℝ v).1 hv A A w1 w2 h1 h2
    (by rw [affineCombination_eq_linear_combination _ _ _ h1,
      affineCombination_eq_linear_combination _ _ _ h2, he])
  have := congrFun this a
  simpa [Set.indicator_of_mem (show a ∈ (A : Set ι) from ha)] using this

/-- The foot of the perpendicular is unique. -/
lemma foot_unique {v : ι → V} {A : Finset ι} {x : V} {w1 w2 : ι → ℝ}
    (h1 : ∑ t ∈ A, w1 t = 1) (h2 : ∑ t ∈ A, w2 t = 1)
    (o1 : ∀ a ∈ A, ∀ b ∈ A, ⟪x - ∑ t ∈ A, w1 t • v t, v a - v b⟫ = 0)
    (o2 : ∀ a ∈ A, ∀ b ∈ A, ⟪x - ∑ t ∈ A, w2 t • v t, v a - v b⟫ = 0) :
    ∑ t ∈ A, w1 t • v t = ∑ t ∈ A, w2 t • v t := by
  set d := ∑ t ∈ A, w1 t • v t - ∑ t ∈ A, w2 t • v t
  have hd : ∀ a ∈ A, ∀ b ∈ A, ⟪d, v a - v b⟫ = 0 := by
    intro a ha b hb
    have : d = (x - ∑ t ∈ A, w2 t • v t) - (x - ∑ t ∈ A, w1 t • v t) := by simp only [d]; abel
    rw [this, inner_sub_left, o1 a ha b hb, o2 a ha b hb, sub_zero]
  obtain ⟨a0, ha0⟩ : A.Nonempty := by
    by_contra hA; rw [not_nonempty_iff_eq_empty] at hA; simp [hA] at h1
  have e : d = ∑ t ∈ A, (w1 t - w2 t) • (v t - v a0) := by
    simp only [d, sub_smul, smul_sub, sum_sub_distrib, ← sum_smul, h1, h2, one_smul]; abel
  have : ⟪d, d⟫ = 0 := by
    conv_rhs => skip
    nth_rewrite 2 [e]
    rw [inner_sum]; apply sum_eq_zero; intro t ht
    rw [inner_smul_right, hd t ht a0 ha0, mul_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- The altitude vector from `v i` to the opposite facet of `T` is an inward normal. -/
lemma isNormal_foot {v : ι → V} (hv : AffineIndependent ℝ v) {T : Finset ι} {i : ι} (hi : i ∈ T)
    {lam : ι → ℝ} (hlam : ∑ t ∈ T.erase i, lam t = 1)
    (ho : ∀ a ∈ T.erase i, ∀ b ∈ T.erase i,
      ⟪v i - ∑ t ∈ T.erase i, lam t • v t, v a - v b⟫ = 0) :
    IsNormal v T i (v i - ∑ t ∈ T.erase i, lam t • v t) := by
  set q := v i - ∑ t ∈ T.erase i, lam t • v t
  have hmem : ∀ a ∈ T, ∀ b ∈ T, v a - v b ∈ vectorSpan ℝ (v '' (T : Set ι)) := fun a ha b hb => by
    simpa [vsub_eq_sub] using
      vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem v (show a ∈ (T : Set ι) from ha))
        (Set.mem_image_of_mem v (show b ∈ (T : Set ι) from hb))
  have hqe : q = ∑ t ∈ T.erase i, lam t • (v i - v t) := by
    simp only [q, smul_sub, sum_sub_distrib, ← sum_smul, hlam, one_smul]
  have hq0 : q ≠ 0 := by
    intro h0
    have hc := coords_unique hv (A := T) (w1 := fun t => if t = i then 1 else 0)
      (w2 := fun t => if t = i then 0 else lam t) (by simp [hi])
      (by rw [← hlam, sum_ite, sum_const_zero, zero_add, filter_ne' T i])
      (by
        simp only [ite_smul, one_smul, zero_smul, sum_ite_eq', if_pos hi]
        rw [sum_ite, sum_const_zero, zero_add, filter_ne' T i]
        exact sub_eq_zero.1 h0) i hi
    simp at hc
  refine ⟨?_, ?_, ?_⟩
  · rw [hqe]; exact Submodule.sum_mem _ (fun t ht => Submodule.smul_mem _ _
      (hmem i hi t (mem_of_mem_erase ht)))
  · intro a ha b hb hai hbi
    exact ho a (mem_erase.2 ⟨hai, ha⟩) b (mem_erase.2 ⟨hbi, hb⟩)
  · intro b hb hbi
    have hb' : b ∈ T.erase i := mem_erase.2 ⟨hbi, hb⟩
    have e : v i - v b = q + (∑ t ∈ T.erase i, lam t • v t - v b) := by simp only [q]; abel
    have e2 : ∑ t ∈ T.erase i, lam t • v t - v b = ∑ t ∈ T.erase i, lam t • (v t - v b) := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hlam, one_smul]
    have h0 : ⟪q, ∑ t ∈ T.erase i, lam t • v t - v b⟫ = 0 := by
      rw [e2, inner_sum]; apply sum_eq_zero; intro t ht
      rw [inner_smul_right, ho t ht b hb', mul_zero]
    rw [e, inner_add_right, h0, add_zero, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hq0) 2

lemma exists_normal {v : ι → V} (hv : AffineIndependent ℝ v) {T : Finset ι} {i : ι} (hi : i ∈ T)
    {b : ι} (hb : b ∈ T) (hbi : b ≠ i) : ∃ q, IsNormal v T i q := by
  obtain ⟨lam, hlam, ho⟩ := exists_foot v (T.erase i) ⟨b, mem_erase.2 ⟨hbi, hb⟩⟩ (v i)
  exact ⟨_, isNormal_foot hv hi hlam ho⟩

/-- In a nonobtuse face, every vertex projects into the closed opposite facet. -/
lemma foot_nonneg {v : ι → V} (hv : AffineIndependent ℝ v) {A : Finset ι} {w : ι} (hw : w ∉ A)
    (hA : A.Nonempty) (hT : Nonobtuse v (insert w A)) {ρ : ι → ℝ} (hρ : ∑ t ∈ A, ρ t = 1)
    (ho : ∀ a ∈ A, ∀ b ∈ A, ⟪v w - ∑ t ∈ A, ρ t • v t, v a - v b⟫ = 0) :
    ∀ a ∈ A, 0 ≤ ρ a := by
  intro a ha
  by_contra hneg; push_neg at hneg
  have hE : (insert w A).erase w = A := erase_insert hw
  have hwT : w ∈ insert w A := mem_insert_self w A
  have haT : a ∈ insert w A := mem_insert_of_mem ha
  have haw : a ≠ w := fun h => hw (h ▸ ha)
  have hqw := isNormal_foot hv hwT (lam := ρ) (by rw [hE]; exact hρ) (by rw [hE]; exact ho)
  rw [hE] at hqw
  obtain ⟨qa, hqa⟩ := exists_normal hv haT hwT haw.symm
  have hk := key_inner hqa (subset_insert w A) hwT haw ρ hρ ha
  have hpos : 0 < ⟪qa, v a - v w⟫ := hqa.2.2 w hwT haw.symm
  have : 0 < ⟪v w - ∑ t ∈ A, ρ t • v t, qa⟫ := by
    rw [real_inner_comm, hk]; nlinarith
  exact hT w hwT a haT haw.symm ((obtuse_iff hwT haT haw.symm hqw hqa).2 this)

open Classical Matrix in
/-- **Brandts–Cihangir, Conjecture 3.25, first bullet.** If all faces with `k + 1` vertices of the
simplex `v` (with `n + 1` vertices) are nonobtuse, each facet makes an obtuse dihedral angle with at
most `n - k` of the other facets. -/
theorem obtuse_card_le {v : ι → V} (hv : AffineIndependent ℝ v) {n k : ℕ}
    (hcard : Fintype.card ι = n + 1) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hfaces : ∀ T : Finset ι, T.card = k + 1 → Nonobtuse v T) (j : ι) :
    (univ.filter (fun i => i ≠ j ∧ Obtuse v univ j i)).card ≤ n - k := by
  set F := univ.erase j with hFdef
  have hFc : F.card = n := by rw [card_erase_of_mem (mem_univ j), card_univ, hcard]; simp
  have hFne : F.Nonempty := by rw [← card_pos, hFc]; omega
  obtain ⟨lam, hlam, ho⟩ := exists_foot v F hFne (v j)
  have hq0 := isNormal_foot hv (mem_univ j) hlam ho
  set N := F.filter (fun i => lam i < 0)
  have hsub : univ.filter (fun i => i ≠ j ∧ Obtuse v univ j i) ⊆ N := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨hij, hob⟩ := hi
    obtain ⟨q', hq'⟩ := exists_normal hv (mem_univ i) (mem_univ j) hij.symm
    have h1 := (obtuse_iff (mem_univ j) (mem_univ i) hij.symm hq0 hq').1 hob
    have hiF : i ∈ F := mem_erase.2 ⟨hij, mem_univ i⟩
    have h2 := key_inner hq' (subset_univ F) (mem_univ j) hij lam hlam hiF
    have h3 : 0 < ⟪q', v i - v j⟫ := hq'.2.2 j (mem_univ j) hij.symm
    rw [real_inner_comm] at h1
    refine mem_filter.2 ⟨hiF, ?_⟩
    nlinarith
  refine le_trans (card_le_card hsub) ?_
  by_contra hN
  push_neg at hN
  set P := F.filter (fun i => ¬ lam i < 0)
  have hPN : N.card + P.card = n := by rw [← hFc]; exact card_filter_add_card_filter_not _
  obtain ⟨i0, hi0⟩ : N.Nonempty := by rw [← card_pos]; omega
  have hi0F : i0 ∈ F := (mem_filter.1 hi0).1
  have hi0neg : lam i0 < 0 := (mem_filter.1 hi0).2
  have hS0F : insert i0 P ⊆ F := insert_subset hi0F (filter_subset _ _)
  have hS0c : (insert i0 P).card ≤ k := by
    have := card_insert_le i0 P; omega
  obtain ⟨A, hS0A, hAF, hAc⟩ := exists_subsuperset_card_eq hS0F hS0c (by omega)
  have hjA : j ∉ A := fun h => by simpa [hFdef] using hAF h
  have hi0A : i0 ∈ A := hS0A (mem_insert_self _ _)
  have hAne : A.Nonempty := ⟨i0, hi0A⟩
  have hcardins : ∀ i ∉ A, (insert i A).card = k + 1 := fun i hi => by
    rw [card_insert_of_notMem hi, hAc]
  obtain ⟨rho, hrho, hro⟩ := exists_foot v A hAne (v j)
  have hrho_nn := foot_nonneg hv hjA hAne (hfaces _ (hcardins j hjA)) hrho hro
  have hex : ∀ i, ∃ m : ι → ℝ, ∑ t ∈ A, m t = 1 ∧
      ∀ a ∈ A, ∀ b ∈ A, ⟪v i - ∑ t ∈ A, m t • v t, v a - v b⟫ = 0 :=
    fun i => exists_foot v A hAne (v i)
  choose mu hmu1 hmu2 using hex
  have hmu_nn : ∀ i ∈ F \ A, ∀ a ∈ A, 0 ≤ mu i a := fun i hi =>
    foot_nonneg hv (mem_sdiff.1 hi).2 hAne (hfaces _ (hcardins i (mem_sdiff.1 hi).2))
      (hmu1 i) (hmu2 i)
  have hlam_neg : ∀ i ∈ F \ A, lam i < 0 := by
    intro i hi
    obtain ⟨hiF, hiA⟩ := mem_sdiff.1 hi
    by_contra h
    exact hiA (hS0A (mem_insert_of_mem (mem_filter.2 ⟨hiF, h⟩)))
  set w : ι → ℝ := fun a => lam a + ∑ i ∈ F \ A, lam i * mu i a
  have hsplit : ∀ f : ι → ℝ, ∑ t ∈ F, f t = ∑ t ∈ F \ A, f t + ∑ t ∈ A, f t :=
    fun f => (sum_sdiff hAF).symm
  have hw1 : ∑ t ∈ A, w t = 1 := by
    simp only [w, sum_add_distrib]
    rw [sum_comm]
    simp only [← mul_sum, hmu1, mul_one]
    rw [← hlam, hsplit lam]; ring
  have hwv : ∑ t ∈ A, w t • v t =
      ∑ t ∈ A, lam t • v t + ∑ i ∈ F \ A, lam i • ∑ t ∈ A, mu i t • v t := by
    simp only [w, add_smul, sum_add_distrib, sum_smul, smul_sum, mul_smul]
    rw [sum_comm (s := A) (t := F \ A)]
  have hortho : ∀ a ∈ A, ∀ b ∈ A, ⟪v j - ∑ t ∈ A, w t • v t, v a - v b⟫ = 0 := by
    intro a ha b hb
    have e : v j - ∑ t ∈ A, w t • v t = (v j - ∑ t ∈ F, lam t • v t) +
        ∑ i ∈ F \ A, lam i • (v i - ∑ t ∈ A, mu i t • v t) := by
      rw [hwv, ← sum_sdiff hAF (f := fun t => lam t • v t)]
      simp only [smul_sub, sum_sub_distrib]; abel
    rw [e, inner_add_left, ho a (hAF ha) b (hAF hb), zero_add, sum_inner]
    apply sum_eq_zero; intro i hi
    rw [inner_smul_left, hmu2 i a ha b hb, mul_zero]
  have heq := foot_unique hw1 hrho hortho hro
  have hc := coords_unique hv hw1 hrho heq i0 hi0A
  have hle : ∑ i ∈ F \ A, lam i * mu i i0 ≤ 0 := by
    apply sum_nonpos; intro i hi
    exact mul_nonpos_of_nonpos_of_nonneg (hlam_neg i hi).le (hmu_nn i hi i0 hi0A)
  have := hrho_nn i0 hi0A
  simp only [w] at hc
  linarith

open Classical Matrix in
/-- **Brandts–Cihangir, Conjecture 3.25, second bullet.** At most `⌊(n+1)(n-k)/2⌋` obtuse dihedral
angles in total. -/
theorem obtuse_pairs_card_le [LinearOrder ι] {v : ι → V} (hv : AffineIndependent ℝ v) {n k : ℕ}
    (hcard : Fintype.card ι = n + 1) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hfaces : ∀ T : Finset ι, T.card = k + 1 → Nonobtuse v T) :
    ((univ : Finset (ι × ι)).filter (fun p => p.1 < p.2 ∧ Obtuse v univ p.1 p.2)).card ≤
      (n + 1) * (n - k) / 2 := by
  set U := (univ : Finset (ι × ι)).filter (fun p => p.1 < p.2 ∧ Obtuse v univ p.1 p.2)
  set U' := (univ : Finset (ι × ι)).filter (fun p => p.2 < p.1 ∧ Obtuse v univ p.1 p.2)
  set O := (univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2 ∧ Obtuse v univ p.1 p.2)
  have hO : O.card ≤ (n + 1) * (n - k) := by
    have : O.card = ∑ j : ι, (univ.filter (fun i => i ≠ j ∧ Obtuse v univ j i)).card := by
      simp only [O, card_filter, ← univ_product_univ, sum_product]
      apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _
      simp [ne_comm]
    rw [this]
    calc ∑ j : ι, (univ.filter (fun i => i ≠ j ∧ Obtuse v univ j i)).card
        ≤ ∑ _j : ι, (n - k) := sum_le_sum (fun j _ => obtuse_card_le hv hcard hk1 hkn hfaces j)
      _ = (n + 1) * (n - k) := by simp [hcard]
  have hUU' : U'.card = U.card := by
    apply card_bij (fun p _ => p.swap)
    · intro p hp; simp only [U, U', mem_filter, mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨hp.1, obtuse_comm.1 hp.2⟩
    · intro p _ q _ h; simpa using h
    · intro p hp; refine ⟨p.swap, ?_, by simp⟩
      simp only [U, U', mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hp.1, obtuse_comm.1 hp.2⟩
  have hOU : O = U ∪ U' := by
    ext p; simp only [O, U, U', mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h1, h2⟩; rcases lt_or_gt_of_ne h1 with h | h
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1.ne, h2⟩
      · exact ⟨h1.ne', h2⟩
  have hdisj : Disjoint U U' := by
    rw [disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1.1 h2.1
  rw [hOU, card_union_of_disjoint hdisj, hUU'] at hO
  rw [Nat.le_div_iff_mul_le (by norm_num)]; omega

/-- The (row) vector `x ↦ Σ_c x_c (v_c - v_j)` against a normal of the facet opposite `a`. -/
lemma inner_comb_normal {v : ι → V} {j : ι} (z : {c // c ≠ j} → ℝ) (a : {c // c ≠ j}) {q : V}
    (hq : IsNormal v univ a q) :
    ⟪∑ c, z c • (v c - v j), q⟫ = z a * ⟪q, v a - v j⟫ := by
  rw [sum_inner, sum_eq_single a]
  · rw [inner_smul_left, real_inner_comm]; simp
  · intro c _ hca
    rw [inner_smul_left, real_inner_comm,
      hq.2.1 c (mem_univ _) j (mem_univ _) (fun h => hca (Subtype.ext h)) a.2.symm, mul_zero]
  · intro h; exact absurd (mem_univ a) h

open Classical Matrix in
/-- The vertex Gramian of the simplex at the vertex `v j`. -/
def vertexGramian (v : ι → V) (j : ι) : Matrix {c // c ≠ j} {c // c ≠ j} ℝ :=
  fun a b => ⟪v a - v j, v b - v j⟫

open Classical Matrix in
lemma gram_mulVec (v : ι → V) (j : ι) (z : {c // c ≠ j} → ℝ) (b : {c // c ≠ j}) :
    (vertexGramian v j *ᵥ z) b = ⟪∑ c, z c • (v c - v j), v b - v j⟫ := by
  simp only [Matrix.mulVec, dotProduct, vertexGramian, sum_inner, inner_smul_left, conj_trivial]
  apply sum_congr rfl; intro c _; rw [real_inner_comm]; ring

lemma comb_mem {v : ι → V} {j : ι} (z : {c // c ≠ j} → ℝ) :
    ∑ c, z c • (v c - v j) ∈ vectorSpan ℝ (v '' ((univ : Finset ι) : Set ι)) :=
  Submodule.sum_mem _ (fun c _ => Submodule.smul_mem _ _ (by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem v (by simp : (c : ι) ∈
      ((univ : Finset ι) : Set ι))) (Set.mem_image_of_mem v (by simp : j ∈ ((univ : Finset ι) : Set ι)))))

open Classical Matrix in
/-- **Conjecture 3.25, matrix form, `x`.** If `G x = e` for the vertex Gramian `G`, then `x` has at
most `n - k` negative entries. -/
theorem gramian_x {v : ι → V} (hv : AffineIndependent ℝ v) {n k : ℕ}
    (hcard : Fintype.card ι = n + 1) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hfaces : ∀ T : Finset ι, T.card = k + 1 → Nonobtuse v T) (j : ι)
    (x : {c // c ≠ j} → ℝ) (hx : vertexGramian v j *ᵥ x = fun _ => 1) :
    (univ.filter (fun a => x a < 0)).card ≤ n - k := by
  set w := ∑ c, x c • (v c - v j)
  have hw : ∀ b : {c // c ≠ j}, ⟪w, v b - v j⟫ = 1 := fun b => by
    rw [← gram_mulVec, hx]
  have hval : ∀ b : ι, b ≠ j → ⟪w, v b - v j⟫ = 1 := fun b hb => hw ⟨b, hb⟩
  have hnorm : IsNormal v univ j (-w) := by
    refine ⟨Submodule.neg_mem _ (comb_mem x), ?_, ?_⟩
    · intro a _ b _ ha hb
      have e : v a - v b = (v a - v j) - (v b - v j) := by abel
      rw [inner_neg_left, e, inner_sub_right, hval a ha, hval b hb]; simp
    · intro b _ hb
      rw [inner_neg_left, ← neg_sub, inner_neg_right, neg_neg, hval b hb]; norm_num
  have hmap : (univ.filter (fun a : {c // c ≠ j} => x a < 0)).map (Function.Embedding.subtype _) ⊆
      univ.filter (fun i => i ≠ j ∧ Obtuse v univ j i) := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hi
    have hxa : x a < 0 := (mem_filter.1 ha).2
    obtain ⟨q', hq'⟩ := exists_normal hv (mem_univ (a : ι)) (mem_univ j) a.2.symm
    have hpos : 0 < ⟪q', v a - v j⟫ := hq'.2.2 j (mem_univ _) a.2.symm
    have hin := inner_comb_normal x a hq'
    refine mem_filter.2 ⟨mem_univ _, a.2, (obtuse_iff (mem_univ j) (mem_univ _) a.2.symm hnorm hq').2 ?_⟩
    rw [inner_neg_left, hin]; nlinarith
  have := card_le_card hmap
  rw [card_map] at this
  exact this.trans (obtuse_card_le hv hcard hk1 hkn hfaces j)

open Classical Matrix in
/-- **Conjecture 3.25, matrix form, `y_i`** (with the bound `n - k + 1`). -/
theorem gramian_y {v : ι → V} (hv : AffineIndependent ℝ v) {n k : ℕ}
    (hcard : Fintype.card ι = n + 1) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hfaces : ∀ T : Finset ι, T.card = k + 1 → Nonobtuse v T) (j : ι) (i : {c // c ≠ j})
    (y : {c // c ≠ j} → ℝ) (hy : vertexGramian v j *ᵥ y = Pi.single i 1) :
    (univ.filter (fun a => 0 < y a)).card ≤ n - k + 1 := by
  set w := ∑ c, y c • (v c - v j)
  have hval : ∀ b : ι, (hb : b ≠ j) → ⟪w, v b - v j⟫ = if b = (i : ι) then 1 else 0 := by
    intro b hb
    have := congrFun hy ⟨b, hb⟩
    rw [gram_mulVec] at this
    rw [this]
    by_cases h : b = (i : ι)
    · have : (⟨b, hb⟩ : {c // c ≠ j}) = i := Subtype.ext h
      simp [this, h]
    · have : (⟨b, hb⟩ : {c // c ≠ j}) ≠ i := fun e => h (congrArg Subtype.val e)
      simp [Pi.single_apply, this, h]
  have hval' : ∀ b : ι, b ≠ (i : ι) → ⟪w, v b - v j⟫ = 0 := by
    intro b hbi
    by_cases hb : b = j
    · subst hb; simp
    · rw [hval b hb, if_neg hbi]
  have hnorm : IsNormal v univ i w := by
    refine ⟨comb_mem y, ?_, ?_⟩
    · intro a _ b _ ha hb
      have e : v a - v b = (v a - v j) - (v b - v j) := by abel
      rw [e, inner_sub_right, hval' a ha, hval' b hb, sub_zero]
    · intro b _ hb
      have e : v i - v b = (v i - v j) - (v b - v j) := by abel
      rw [e, inner_sub_right, hval i i.2, if_pos rfl, hval' b hb]; norm_num
  have hsub : (univ.filter (fun a : {c // c ≠ j} => 0 < y a)).map (Function.Embedding.subtype _) ⊆
      insert (i : ι) (univ.filter (fun m => m ≠ (i : ι) ∧ Obtuse v univ i m)) := by
    intro m hm
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hm
    have hya : 0 < y a := (mem_filter.1 ha).2
    by_cases hai : (a : ι) = i
    · simp [hai]
    · apply mem_insert_of_mem
      obtain ⟨q', hq'⟩ := exists_normal hv (mem_univ (a : ι)) (mem_univ j) a.2.symm
      have hpos : 0 < ⟪q', v a - v j⟫ := hq'.2.2 j (mem_univ _) a.2.symm
      have hin := inner_comb_normal y a hq'
      refine mem_filter.2 ⟨mem_univ _, hai, (obtuse_iff (mem_univ _) (mem_univ _)
        (Ne.symm hai) hnorm hq').2 ?_⟩
      rw [hin]; positivity
  have h1 := card_le_card hsub
  rw [card_map] at h1
  have h2 := card_insert_le (i : ι) (univ.filter (fun m => m ≠ (i : ι) ∧ Obtuse v univ i m))
  have h3 := obtuse_card_le hv hcard hk1 hkn hfaces (i : ι)
  omega

/-- Normals exist, so the definitions are not vacuous. -/
example {v : ι → V} (hv : AffineIndependent ℝ v) (i b : ι) (hbi : b ≠ i) :
    ∃ q, IsNormal v univ i q := exists_normal hv (mem_univ i) (mem_univ b) hbi

end NonobtuseFaces

#print axioms NonobtuseFaces.obtuse_card_le
#print axioms NonobtuseFaces.obtuse_pairs_card_le
#print axioms NonobtuseFaces.gramian_x
#print axioms NonobtuseFaces.gramian_y
#print axioms NonobtuseFaces.obtuse_iff
