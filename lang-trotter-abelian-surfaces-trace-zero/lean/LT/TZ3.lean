import Mathlib

/-!
# Level-one counts for GSp₄ over a finite field, by Lagrangian frames (part 1: linear algebra)

Vectors are `Fin 4 → F`; `om x y = x₀y₂ + x₁y₃ − x₂y₀ − x₃y₁` is the form with Gram matrix
`J = [[0, I], [−I, 0]]`.
-/

open Finset BigOperators Matrix

namespace TZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def om (x y : Fin 4 → F) : F := x 0 * y 2 + x 1 * y 3 - x 2 * y 0 - x 3 * y 1

/-- `Jv c` with `om c x = Jv c ⬝ᵥ x`. -/
def Jm : Matrix (Fin 4) (Fin 4) F := !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]

lemma om_eq (c x : Fin 4 → F) : om c x = (Jm *ᵥ c) ⬝ᵥ x := by
  simp [om, Jm, Matrix.mulVec, dotProduct, Fin.sum_univ_four, vecHead, vecTail]; ring

lemma om_anti (x y : Fin 4 → F) : om x y = - om y x := by unfold om; ring
lemma om_self (x : Fin 4 → F) : om x x = 0 := by unfold om; ring
lemma om_add_right (x y z : Fin 4 → F) : om x (y + z) = om x y + om x z := by
  simp [om]; ring
lemma om_smul_right (x y : Fin 4 → F) (a : F) : om x (a • y) = a * om x y := by
  simp [om]; ring
lemma om_add_left (x y z : Fin 4 → F) : om (x + y) z = om x z + om y z := by
  simp [om]; ring
lemma om_smul_left (x y : Fin 4 → F) (a : F) : om (a • x) y = a * om x y := by
  simp [om]; ring

lemma Jm_sq : (Jm : Matrix (Fin 4) (Fin 4) F) * Jm = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, Matrix.mul_apply, Fin.sum_univ_four]

lemma Jm_inj : Function.Injective (fun c : Fin 4 → F => Jm *ᵥ c) := by
  intro a b h
  have := congrArg (fun v => Jm *ᵥ v) h
  simp only [Matrix.mulVec_mulVec, Jm_sq, Matrix.neg_mulVec, Matrix.one_mulVec] at this
  exact neg_inj.mp this

/-- `Φ x = (om c₀ x, om c₁ x)` -/
def Phi (c0 c1 : Fin 4 → F) : (Fin 4 → F) →ₗ[F] (Fin 2 → F) :=
  (Matrix.of ![Jm *ᵥ c0, Jm *ᵥ c1]).mulVecLin

lemma Phi_apply (c0 c1 x : Fin 4 → F) : Phi c0 c1 x = ![om c0 x, om c1 x] := by
  ext i; fin_cases i <;> simp [Phi, Matrix.mulVec, om_eq, dotProduct]

lemma Phi_surj (c0 c1 : Fin 4 → F) (hli : LinearIndependent F ![c0, c1]) :
    Function.Surjective (Phi c0 c1) := by
  have hJ : LinearIndependent F ![Jm *ᵥ c0, Jm *ᵥ c1] := by
    have := hli.map' (Matrix.mulVecLin (Jm : Matrix (Fin 4) (Fin 4) F))
      (LinearMap.ker_eq_bot.mpr Jm_inj)
    convert this using 1
    ext i; fin_cases i <;> rfl
  have hr : (Matrix.of ![Jm *ᵥ c0, Jm *ᵥ c1]).rank = 2 := by
    rw [Matrix.rank_eq_finrank_span_row]
    have := finrank_span_eq_card hJ
    rw [Fintype.card_fin] at this
    exact this
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun]
  exact hr

lemma Phi_ker (c0 c1 : Fin 4 → F) (hli : LinearIndependent F ![c0, c1]) (h01 : om c0 c1 = 0) :
    LinearMap.ker (Phi c0 c1) = Submodule.span F {c0, c1} := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe, LinearMap.mem_ker, Phi_apply]
    rcases hx with h | h <;> rw [h] <;> (ext i; fin_cases i <;> simp [om_self, om_anti c1 c0, h01])
  · have h1 := LinearMap.finrank_range_add_finrank_ker (Phi c0 c1)
    rw [LinearMap.range_eq_top.mpr (Phi_surj c0 c1 hli), finrank_top,
      Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h2
    have : Submodule.span F (Set.range ![c0, c1]) = Submodule.span F {c0, c1} := by
      congr 1; ext x; simp [eq_comm, or_comm]
    rw [this] at h2
    omega

/-! ## completions of a frame -/

def Comp (μ : F) (c0 c1 : Fin 4 → F) : Finset ((Fin 4 → F) × (Fin 4 → F)) :=
  univ.filter (fun xy => om c0 xy.1 = μ ∧ om c1 xy.1 = 0 ∧ om c0 xy.2 = 0 ∧ om c1 xy.2 = μ ∧
    om xy.1 xy.2 = 0)

/-- trace of the matrix with columns `c0, c1, x, y` -/
def trc (c0 c1 x y : Fin 4 → F) : F := c0 0 + c1 1 + x 2 + y 3

lemma pair_eq (c0 c1 : Fin 4 → F) (hli : LinearIndependent F ![c0, c1]) {s t s' t' : F}
    (h : s • c0 + t • c1 = s' • c0 + t' • c1) : s = s' ∧ t = t' := by
  have h2 : (s - s') • c0 + (t - t') • c1 = 0 := by
    rw [sub_smul, sub_smul]; rw [← sub_eq_zero] at h; rw [← h]; abel
  have := LinearIndependent.pair_iff.mp hli _ _ h2
  exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2⟩

section param
variable (μ : F) (c0 c1 x0 y0 : Fin 4 → F)

/-- the parametrisation `(s,t,v) ↦ (x₀ + s c₀ + t c₁, y₀ + (t + k) c₀ + v c₁)` -/
def gpar (p : F × F × F) : (Fin 4 → F) × (Fin 4 → F) :=
  (x0 + p.1 • c0 + p.2.1 • c1, y0 + (p.2.1 + om x0 y0 / μ) • c0 + p.2.2 • c1)

variable {μ c0 c1 x0 y0}
variable (hμ : μ ≠ 0) (hli : LinearIndependent F ![c0, c1]) (h01 : om c0 c1 = 0)
  (hx : om c0 x0 = μ ∧ om c1 x0 = 0) (hy : om c0 y0 = 0 ∧ om c1 y0 = μ)
include hμ hli h01 hx hy

lemma gpar_inj : Function.Injective (gpar μ c0 c1 x0 y0) := by
  rintro ⟨s, t, v⟩ ⟨s', t', v'⟩ h
  simp only [gpar, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [add_assoc, add_assoc] at h1 h2
  have e1 := pair_eq c0 c1 hli (add_left_cancel h1)
  have e2 := pair_eq c0 c1 hli (add_left_cancel h2)
  simp [e1.1, e1.2, e2.2]

lemma comp_eq : Comp μ c0 c1 = (univ : Finset (F × F × F)).image (gpar μ c0 c1 x0 y0) := by
  have h10 : om c1 c0 = 0 := by rw [om_anti, h01, neg_zero]
  ext ⟨x, y⟩
  simp only [Comp, mem_filter, mem_univ, true_and, mem_image, gpar]
  constructor
  · rintro ⟨e1, e2, e3, e4, e5⟩
    have hkx : x - x0 ∈ LinearMap.ker (Phi c0 c1) := by
      rw [LinearMap.mem_ker, Phi_apply]
      ext i; fin_cases i <;> simp [sub_eq_add_neg, om_add_right, om_eq, e1, e2, hx.1, hx.2] <;>
        simp [← om_eq, e1, e2, hx.1, hx.2]
    have hky : y - y0 ∈ LinearMap.ker (Phi c0 c1) := by
      rw [LinearMap.mem_ker, Phi_apply]
      ext i; fin_cases i <;> simp [sub_eq_add_neg, om_add_right, om_eq, e3, e4, hy.1, hy.2] <;>
        simp [← om_eq, e3, e4, hy.1, hy.2]
    rw [Phi_ker c0 c1 hli h01, Submodule.mem_span_pair] at hkx hky
    obtain ⟨s, t, hst⟩ := hkx
    obtain ⟨u, v, huv⟩ := hky
    have hx' : x = x0 + s • c0 + t • c1 := by rw [add_assoc, hst]; abel
    have hy' : y = y0 + u • c0 + v • c1 := by rw [add_assoc, huv]; abel
    refine ⟨(s, t, v), ?_⟩
    have hu : u = t + om x0 y0 / μ := by
      rw [hx', hy'] at e5
      simp only [om_add_left, om_add_right, om_smul_left, om_smul_right, om_self, h01, h10,
        hx.1, hx.2, hy.1, hy.2, om_anti x0 c0, om_anti x0 c1] at e5
      have e6 : u * μ = t * μ + om x0 y0 := by linear_combination -e5
      field_simp
      linear_combination e6
    simp only [Prod.mk.injEq]
    exact ⟨hx'.symm, by rw [hy', hu]⟩
  · rintro ⟨⟨s, t, v⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [om_add_left, om_add_right, om_smul_left, om_smul_right, om_self, h01, h10,
      hx.1, hx.2, hy.1, hy.2, om_anti x0 c0, om_anti x0 c1, om_anti c0 x0]
    refine ⟨by ring, by ring, by ring, by ring, ?_⟩
    field_simp
    ring

lemma card_comp : (Comp μ c0 c1).card = Fintype.card F ^ 3 := by
  rw [comp_eq hμ hli h01 hx hy, card_image_of_injective _ (gpar_inj hμ hli h01 hx hy)]
  simp [Fintype.card_prod]; ring

lemma trc_gpar (p : F × F × F) :
    trc c0 c1 (gpar μ c0 c1 x0 y0 p).1 (gpar μ c0 c1 x0 y0 p).2 =
      (trc c0 c1 x0 y0 + om x0 y0 / μ * c0 3) + p.1 * c0 2 + p.2.1 * (c1 2 + c0 3) +
        p.2.2 * c1 3 := by
  simp [trc, gpar]; ring

lemma card_comp_trc :
    ((Comp μ c0 c1).filter (fun xy => trc c0 c1 xy.1 xy.2 = 0)).card =
      ((univ : Finset (F × F × F)).filter (fun p =>
        (trc c0 c1 x0 y0 + om x0 y0 / μ * c0 3) + p.1 * c0 2 + p.2.1 * (c1 2 + c0 3) +
          p.2.2 * c1 3 = 0)).card := by
  rw [comp_eq hμ hli h01 hx hy, filter_image, card_image_of_injective _ (gpar_inj hμ hli h01 hx hy)]
  congr 1
  ext p; simp [trc_gpar hμ hli h01 hx hy]

end param

/-! ## one linear equation in three unknowns -/

lemma lin3 (κ a b c : F) :
    ((univ : Finset (F × F × F)).filter (fun p => κ + p.1 * a + p.2.1 * b + p.2.2 * c = 0)).card =
      if a = 0 ∧ b = 0 ∧ c = 0 then (if κ = 0 then Fintype.card F ^ 3 else 0)
      else Fintype.card F ^ 2 := by
  by_cases hc : c ≠ 0
  · rw [if_neg (by tauto)]
    have : (univ : Finset (F × F × F)).filter (fun p => κ + p.1 * a + p.2.1 * b + p.2.2 * c = 0) =
        (univ : Finset (F × F)).image (fun q => (q.1, q.2, -(κ + q.1 * a + q.2 * b) / c)) := by
      ext ⟨s, t, v⟩; simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨(s, t), rfl, rfl, by field_simp; linear_combination -h⟩
      · rintro ⟨⟨s', t'⟩, rfl, rfl, rfl⟩; field_simp; ring
    rw [this, card_image_of_injective]
    · simp [Fintype.card_prod]; ring
    · intro q q' h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
  push_neg at hc
  by_cases hb : b ≠ 0
  · rw [if_neg (by tauto)]
    have : (univ : Finset (F × F × F)).filter (fun p => κ + p.1 * a + p.2.1 * b + p.2.2 * c = 0) =
        (univ : Finset (F × F)).image (fun q => (q.1, -(κ + q.1 * a) / b, q.2)) := by
      ext ⟨s, t, v⟩; simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, hc,
        mul_zero, add_zero]
      constructor
      · intro h; exact ⟨(s, v), rfl, by field_simp; linear_combination -h, rfl⟩
      · rintro ⟨⟨s', v'⟩, rfl, rfl, rfl⟩; field_simp; ring
    rw [this, card_image_of_injective]
    · simp [Fintype.card_prod]; ring
    · intro q q' h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2
  push_neg at hb
  by_cases ha : a ≠ 0
  · rw [if_neg (by tauto)]
    have : (univ : Finset (F × F × F)).filter (fun p => κ + p.1 * a + p.2.1 * b + p.2.2 * c = 0) =
        (univ : Finset (F × F)).image (fun q => (-κ / a, q.1, q.2)) := by
      ext ⟨s, t, v⟩; simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, hc, hb,
        mul_zero, add_zero]
      constructor
      · intro h; exact ⟨(t, v), by field_simp; linear_combination -h, rfl, rfl⟩
      · rintro ⟨⟨t', v'⟩, rfl, rfl, rfl⟩; field_simp; ring
    rw [this, card_image_of_injective]
    · simp [Fintype.card_prod]; ring
    · intro q q' h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2
  push_neg at ha
  rw [if_pos ⟨ha, hb, hc⟩]
  simp only [ha, hb, hc, mul_zero, add_zero]
  by_cases hk : κ = 0
  · simp [hk, Fintype.card_prod]; ring
  · simp [hk]

/-! ## the count for one frame -/

/-- `C` block antisymmetric -/
def As (c0 c1 : Fin 4 → F) : Prop := c0 2 = 0 ∧ c1 2 + c0 3 = 0 ∧ c1 3 = 0

lemma exists_base {μ : F} {c0 c1 : Fin 4 → F} (hli : LinearIndependent F ![c0, c1]) :
    ∃ x0 y0 : Fin 4 → F, (om c0 x0 = μ ∧ om c1 x0 = 0) ∧ (om c0 y0 = 0 ∧ om c1 y0 = μ) := by
  obtain ⟨x0, hx⟩ := Phi_surj c0 c1 hli ![μ, 0]
  obtain ⟨y0, hy⟩ := Phi_surj c0 c1 hli ![0, μ]
  rw [Phi_apply] at hx hy
  refine ⟨x0, y0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa using congrFun hx 0
  · simpa using congrFun hx 1
  · simpa using congrFun hy 0
  · simpa using congrFun hy 1

theorem frame_card {μ : F} (hμ : μ ≠ 0) {c0 c1 : Fin 4 → F}
    (hli : LinearIndependent F ![c0, c1]) (h01 : om c0 c1 = 0) :
    (Comp μ c0 c1).card = Fintype.card F ^ 3 := by
  obtain ⟨x0, y0, hx, hy⟩ := exists_base (μ := μ) hli
  exact card_comp hμ hli h01 hx hy

theorem frame_trc_nonanti {μ : F} (hμ : μ ≠ 0) {c0 c1 : Fin 4 → F}
    (hli : LinearIndependent F ![c0, c1]) (h01 : om c0 c1 = 0) (hA : ¬ As c0 c1) :
    ((Comp μ c0 c1).filter (fun xy => trc c0 c1 xy.1 xy.2 = 0)).card = Fintype.card F ^ 2 := by
  obtain ⟨x0, y0, hx, hy⟩ := exists_base (μ := μ) hli
  rw [card_comp_trc hμ hli h01 hx hy, lin3, if_neg]
  exact hA

theorem frame_trc_anti {μ : F} (hμ : μ ≠ 0) {c0 c1 : Fin 4 → F}
    (hli : LinearIndependent F ![c0, c1]) (h01 : om c0 c1 = 0) (hA : As c0 c1)
    {z : (Fin 4 → F) × (Fin 4 → F)} (hz : z ∈ Comp μ c0 c1) :
    ((Comp μ c0 c1).filter (fun xy => trc c0 c1 xy.1 xy.2 = 0)).card =
      if trc c0 c1 z.1 z.2 = 0 then Fintype.card F ^ 3 else 0 := by
  obtain ⟨x0, y0, hx, hy⟩ := exists_base (μ := μ) hli
  rw [card_comp_trc hμ hli h01 hx hy, lin3, if_pos (show c0 2 = 0 ∧ c1 2 + c0 3 = 0 ∧ c1 3 = 0 from hA)]
  rw [comp_eq hμ hli h01 hx hy, mem_image] at hz
  obtain ⟨p, _, rfl⟩ := hz
  rw [trc_gpar hμ hli h01 hx hy, hA.1, hA.2.1, hA.2.2]
  simp

end TZ
