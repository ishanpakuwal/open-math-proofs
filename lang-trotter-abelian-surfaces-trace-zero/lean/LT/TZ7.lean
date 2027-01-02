import LT.TZ6

/-! # Level-one counts for GSp₄ (part 5: the number of Lagrangian frames, and the final counts) -/

open Finset BigOperators Matrix

namespace TZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => Fintype.card F

/-- the functional `x ↦ om c x` -/
def omL (c : Fin 4 → F) : (Fin 4 → F) →ₗ[F] F where
  toFun x := om c x
  map_add' x y := om_add_right c x y
  map_smul' a x := by simp [om_smul_right]

lemma omL_ne {c : Fin 4 → F} (hc : c ≠ 0) : omL c ≠ 0 := by
  intro h
  apply hc
  apply Jm_inj
  simp only [mulVec_zero]
  ext i
  have := LinearMap.congr_fun h (Pi.single i 1)
  simp only [omL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, om_eq] at this
  simpa [dotProduct_single] using this

lemma card_ker {c : Fin 4 → F} (hc : c ≠ 0) :
    ((univ : Finset (Fin 4 → F)).filter (fun x => om c x = 0)).card = q ^ 3 := by
  classical
  have hsurj : Function.Surjective (omL c) := by
    obtain ⟨x, hx⟩ : ∃ x, omL c x ≠ 0 := by
      by_contra h; push_neg at h; exact omL_ne hc (LinearMap.ext h)
    intro y; refine ⟨(y / omL c x) • x, ?_⟩
    rw [map_smul, smul_eq_mul]; field_simp
  have hr : LinearMap.range (omL c) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrank := LinearMap.finrank_range_add_finrank_ker (omL c)
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrank
  have hk : Module.finrank F (LinearMap.ker (omL c)) = 3 := by omega
  have hcard := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker (omL c))
  rw [hk] at hcard
  rw [← hcard, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact { toFun := fun x => ⟨x.1, by simpa [omL] using (mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, by simpa [omL] using x.2⟩
          left_inv := fun x => rfl
          right_inv := fun x => rfl }

lemma not_li_iff {c0 : Fin 4 → F} (hc : c0 ≠ 0) (c1 : Fin 4 → F) :
    ¬ LinearIndependent F ![c0, c1] ↔ ∃ s : F, s • c0 = c1 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h
    push_neg at h
    obtain ⟨s, t, hst, hne⟩ := h
    have ht : t ≠ 0 := by
      rintro rfl
      have hs : s ≠ 0 := fun hs => hne hs rfl
      simp only [zero_smul, add_zero] at hst
      exact hc ((smul_eq_zero.mp hst).resolve_left hs)
    refine ⟨-s / t, ?_⟩
    have : t • c1 = -(s • c0) := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, hst]
    calc (-s / t) • c0 = t⁻¹ • (-(s • c0)) := by rw [smul_neg, smul_smul, ← neg_smul]; congr 1; field_simp
      _ = c1 := by rw [← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
  · rintro ⟨s, rfl⟩ h
    have := h s (-1) (by rw [neg_one_smul, add_neg_cancel])
    simp at this

open scoped Classical in
lemma card_c1 {c0 : Fin 4 → F} (hc : c0 ≠ 0) :
    (((univ : Finset (Fin 4 → F)).filter
      (fun c1 => LinearIndependent F ![c0, c1] ∧ om c0 c1 = 0)).card : ℚ) = q ^ 3 - q := by
  classical
  have h1 := card_ker hc
  have hsplit := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 4 → F)).filter (fun x => om c0 x = 0))
    (fun c1 => LinearIndependent F ![c0, c1])
  rw [filter_filter, filter_filter] at hsplit
  have hdep : ((univ : Finset (Fin 4 → F)).filter
      (fun c1 => om c0 c1 = 0 ∧ ¬ LinearIndependent F ![c0, c1])) =
      (univ : Finset F).image (fun s => s • c0) := by
    ext c1
    simp only [mem_filter, mem_univ, true_and, mem_image, not_li_iff hc]
    constructor
    · exact fun h => h.2
    · rintro ⟨s, rfl⟩; exact ⟨by rw [om_smul_right, om_self, mul_zero], s, rfl⟩
  rw [hdep, card_image_of_injective _ (smul_left_injective F hc), card_univ, h1] at hsplit
  have : ((univ : Finset (Fin 4 → F)).filter
      (fun c1 => LinearIndependent F ![c0, c1] ∧ om c0 c1 = 0)) =
      ((univ : Finset (Fin 4 → F)).filter
      (fun c1 => om c0 c1 = 0 ∧ LinearIndependent F ![c0, c1])) := by
    ext; simp [and_comm]
  rw [this]
  have : (((univ : Finset (Fin 4 → F)).filter
      (fun c1 => om c0 c1 = 0 ∧ LinearIndependent F ![c0, c1])).card : ℚ) + q = q ^ 3 := by
    exact_mod_cast hsplit
  linarith

open scoped Classical in
theorem card_Fr : ((Fr : Finset (V4 F × V4 F)).card : ℚ) = (q ^ 4 - 1) * (q ^ 3 - q) := by
  rw [Fr, card_filter]; push_cast
  rw [Fintype.sum_prod_type, Fintype.sum_eq_add_sum_compl 0]
  have h0 : (∑ y : V4 F, if LinearIndependent F ![(0 : V4 F), y] ∧ om 0 y = 0 then (1:ℚ) else 0) = 0 := by
    apply sum_eq_zero; intro y _
    rw [if_neg]; rintro ⟨h, -⟩
    exact h.ne_zero 0 rfl
  simp only at h0 ⊢
  rw [h0, zero_add]
  rw [Finset.sum_congr rfl (g := fun _ => (q:ℚ) ^ 3 - q)]
  · simp only [sum_const, card_compl, card_singleton, card_univ, nsmul_eq_mul]
    have h4 : Fintype.card (V4 F) = q ^ 4 := by simp [V4]
    rw [h4]
    have : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ (one_le_q (F := F))
    push_cast [this]; ring
  · intro c0 hc0
    have hc : c0 ≠ 0 := by simpa using hc0
    rw [← card_c1 hc, card_filter]; push_cast; rfl

open scoped Classical in
/-- `|GSp₄(F)| = q⁴ (q-1)(q²-1)(q⁴-1)` (column 4-tuples with some multiplier `μ ≠ 0`). -/
theorem card_G :
    ∑ μ ∈ (univ : Finset F).filter (fun μ => μ ≠ 0), ((GS μ).card : ℚ) =
      q ^ 4 * (q - 1) * (q ^ 2 - 1) * (q ^ 4 - 1) := by
  rw [Finset.sum_congr rfl (fun μ hμ => card_GS (mem_filter.mp hμ).2), sum_const, card_ne_zero',
    card_Fr, nsmul_eq_mul]
  have := one_le_q (F := F); push_cast [this]; ring

open scoped Classical in
/-- `N₀ = |G|/q + (q-1) q³ (q⁴ - q³ - 1)`: the number of trace-zero elements of `GSp₄(F)`. -/
theorem card_N0 :
    ∑ μ ∈ (univ : Finset F).filter (fun μ => μ ≠ 0), (N0mu μ : ℚ) =
      q ^ 3 * (q - 1) * (q ^ 2 - 1) * (q ^ 4 - 1) + (q - 1) * q ^ 3 * (q ^ 4 - q ^ 3 - 1) := by
  have h := N0_rel (F := F)
  rw [card_G] at h
  have hq : (q : ℚ) ≠ 0 := by have := one_le_q (F := F); positivity
  apply mul_left_cancel₀ hq
  rw [h]; ring

end TZ
