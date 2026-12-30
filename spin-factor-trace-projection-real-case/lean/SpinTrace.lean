import Mathlib

open scoped InnerProductSpace RealInnerProductSpace
open Module

namespace SpinTrace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The `+1` eigenspace of `s`. -/
def Ep (s : E →ₗ[ℝ] E) : Submodule ℝ E := LinearMap.ker (s - LinearMap.id)
/-- The `-1` eigenspace of `s`. -/
def Em (s : E →ₗ[ℝ] E) : Submodule ℝ E := LinearMap.ker (s + LinearMap.id)

lemma mem_Ep {s : E →ₗ[ℝ] E} {x : E} : x ∈ Ep s ↔ s x = x := by
  simp [Ep, sub_eq_zero]

lemma mem_Em {s : E →ₗ[ℝ] E} {x : E} : x ∈ Em s ↔ s x = -x := by
  simp [Em, add_eq_zero_iff_eq_neg]

lemma inner_eq_zero_of {s : E →ₗ[ℝ] E} (hs : s.IsSymmetric) {a b : E}
    (ha : s a = a) (hb : s b = -b) : ⟪a, b⟫ = 0 := by
  have h := hs a b
  rw [ha, hb, inner_neg_right] at h
  linarith

lemma finrank_Ep_add_Em {s : E →ₗ[ℝ] E} (hss : ∀ x, s (s x) = x) :
    finrank ℝ (Ep s) + finrank ℝ (Em s) = finrank ℝ E := by
  have hsup : Ep s ⊔ Em s = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have h1 : (2:ℝ)⁻¹ • (z + s z) ∈ Ep s := by
      rw [mem_Ep, map_smul, map_add, hss, add_comm]
    have h2 : (2:ℝ)⁻¹ • (z - s z) ∈ Em s := by
      rw [mem_Em, map_smul, map_sub, hss, ← smul_neg, neg_sub]
    have : z = (2:ℝ)⁻¹ • (z + s z) + (2:ℝ)⁻¹ • (z - s z) := by
      rw [← smul_add]; rw [show z + s z + (z - s z) = (2:ℝ) • z by rw [two_smul]; abel]
      rw [smul_smul]; norm_num
    rw [this]
    exact Submodule.add_mem_sup h1 h2
  have hinf : Ep s ⊓ Em s = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rcases hz with ⟨h1, h2⟩
    rw [SetLike.mem_coe, mem_Ep] at h1
    rw [SetLike.mem_coe, mem_Em] at h2
    rw [Submodule.mem_bot]
    have : z = -z := h1.symm.trans h2
    have h3 : (2:ℝ) • z = 0 := by rw [two_smul]; nth_rewrite 2 [this]; simp
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Ep s) (Em s)
  rw [hsup, hinf, finrank_top, finrank_bot] at h
  omega

/-- A linear map anticommuting with `s` and injective swaps the eigenspaces, so they have
equal dimension. -/
lemma finrank_Ep_le_Em {s t : E →ₗ[ℝ] E} (htt : ∀ x, t (t x) = x)
    (hst : ∀ x, s (t x) = -(t (s x))) :
    finrank ℝ (Ep s) ≤ finrank ℝ (Em s) := by
  let f : Ep s →ₗ[ℝ] Em s :=
    (t.comp (Ep s).subtype).codRestrict (Em s) (fun x => by
      have hx := (mem_Ep).mp x.2
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      rw [mem_Em, hst, hx])
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro a b hab
  have : t (a : E) = t (b : E) := congrArg Subtype.val hab
  have := congrArg t this
  rw [htt, htt] at this
  exact Subtype.ext this

lemma finrank_Em_le_Ep {s t : E →ₗ[ℝ] E} (htt : ∀ x, t (t x) = x)
    (hst : ∀ x, s (t x) = -(t (s x))) :
    finrank ℝ (Em s) ≤ finrank ℝ (Ep s) := by
  let f : Em s →ₗ[ℝ] Ep s :=
    (t.comp (Em s).subtype).codRestrict (Ep s) (fun x => by
      have hx := (mem_Em).mp x.2
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      rw [mem_Ep, hst, hx, map_neg, neg_neg])
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro a b hab
  have : t (a : E) = t (b : E) := congrArg Subtype.val hab
  have := congrArg t this
  rw [htt, htt] at this
  exact Subtype.ext this

lemma exists_unit_mem {K : Submodule ℝ E} (h : 0 < finrank ℝ K) :
    ∃ x : E, x ∈ K ∧ ‖x‖ = 1 := by
  have : Nontrivial K := Module.finrank_pos_iff.mp h
  obtain ⟨y, hy⟩ := exists_ne (0 : K)
  have hy' : (y : E) ≠ 0 := fun h0 => hy (Subtype.ext h0)
  refine ⟨‖(y:E)‖⁻¹ • (y : E), K.smul_mem _ y.2, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy')]

/-- **Main theorem.** Let `s` be a symmetric involution and `t i` symmetric maps anticommuting
with `s`, one of which (`t i₀`) is an involution. If `2 * |ι| < dim E`, some unit vector `v` is
isotropic for `s` and every `t i`: `⟪v, s v⟫ = 0` and `⟪v, t i v⟫ = 0`. -/
theorem exists_isotropic {ι : Type*} [Fintype ι] (s : E →ₗ[ℝ] E) (t : ι → E →ₗ[ℝ] E)
    (hs : s.IsSymmetric) (hss : ∀ x, s (s x) = x)
    (ht : ∀ i, (t i).IsSymmetric)
    (hst : ∀ i x, s (t i x) = -(t i (s x)))
    (i₀ : ι) (htt : ∀ x, t i₀ (t i₀ x) = x)
    (hdim : 2 * Fintype.card ι < finrank ℝ E) :
    ∃ v : E, ‖v‖ = 1 ∧ ⟪v, s v⟫ = 0 ∧ ∀ i, ⟪v, t i v⟫ = 0 := by
  have hsum := finrank_Ep_add_Em hss
  have h1 := finrank_Ep_le_Em htt (hst i₀)
  have h2 := finrank_Em_le_Ep htt (hst i₀)
  -- the unit vector `y` in the `+1` eigenspace
  obtain ⟨y, hyE, hy1⟩ := exists_unit_mem (K := Ep s) (by omega)
  have hy : s y = y := mem_Ep.mp hyE
  -- the span of the `t i y`
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range fun i => t i y)
  have hW : finrank ℝ W ≤ Fintype.card ι := finrank_range_le_card _
  have hWo := Submodule.finrank_add_finrank_orthogonal W
  have hI := Submodule.finrank_sup_add_finrank_inf_eq (Em s) Wᗮ
  have hle := Submodule.finrank_le (Em s ⊔ Wᗮ)
  obtain ⟨x, hxK, hx1⟩ := exists_unit_mem (K := Em s ⊓ Wᗮ) (by omega)
  have hx : s x = -x := mem_Em.mp hxK.1
  have hxW : ∀ i, ⟪t i y, x⟫ = 0 := by
    intro i
    exact (Submodule.mem_orthogonal W x).mp hxK.2 _ (Submodule.subset_span ⟨i, rfl⟩)
  -- basic orthogonality facts
  have hxy : ⟪y, x⟫ = 0 := inner_eq_zero_of hs hy hx
  have htx : ∀ i, s (t i x) = t i x := fun i => by simp [hst, hx]
  have hty : ∀ i, s (t i y) = -(t i y) := fun i => by rw [hst, hy]
  let v := x + y
  have hvs : ⟪v, s v⟫ = 0 := by
    simp only [v, map_add, hx, hy, inner_add_left, inner_add_right, inner_neg_right,
      real_inner_self_eq_norm_sq, hx1, hy1, real_inner_comm x y, hxy]
    ring
  have hvt : ∀ i, ⟪v, t i v⟫ = 0 := by
    intro i
    have a1 : ⟪x, t i x⟫ = 0 := by
      rw [real_inner_comm]; exact inner_eq_zero_of hs (htx i) hx
    have a2 : ⟪y, t i y⟫ = 0 := inner_eq_zero_of hs hy (hty i)
    have a3 : ⟪x, t i y⟫ = 0 := by rw [real_inner_comm]; exact hxW i
    have a4 : ⟪y, t i x⟫ = 0 := by rw [← ht i y x]; exact hxW i
    simp only [v, map_add, inner_add_left, inner_add_right, a1, a2, a3, a4]
    ring
  have hvv : ‖v‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hx1, hy1,
      real_inner_comm x y, hxy]
    rw [real_inner_comm, hxy]; norm_num
  have hv0 : ‖v‖ ≠ 0 := by
    intro h; rw [h] at hvv; norm_num at hvv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0]
  · rw [map_smul, real_inner_smul_left, real_inner_smul_right, hvs]; ring
  · intro i
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, hvt i]; ring

end SpinTrace
