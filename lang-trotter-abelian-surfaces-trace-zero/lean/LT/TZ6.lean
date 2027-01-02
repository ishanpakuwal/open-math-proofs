import LT.TZ5

/-! # Level-one counts for GSp₄ (part 4: the global count of trace-zero elements) -/

open Finset BigOperators

namespace TZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => Fintype.card F

/-- determinant of the `phi0` frame -/
def dl (t : F × F × F × F) : F := t.1 * t.2.2.2 - t.2.1 * t.2.2.1

open scoped Classical in
lemma phi1_mem {t : F × F × F × F} (ht : t ∈ (D1 : Finset (F × F × F × F))) :
    phi1 t ∈ (Fr : Finset (V4 F × V4 F)).filter (fun c => As c.1 c.2) := by
  rw [As_frames]; exact mem_union_left _ (mem_image_of_mem _ ht)

open scoped Classical in
lemma phi0_mem {t : F × F × F × F} (ht : t ∈ (D0 : Finset (F × F × F × F))) :
    phi0 t ∈ (Fr : Finset (V4 F × V4 F)).filter (fun c => As c.1 c.2) := by
  rw [As_frames]; exact mem_union_right _ (mem_image_of_mem _ ht)

lemma g_phi1 {μ : F} (hμ : μ ≠ 0) {t : F × F × F × F} (ht : t ∈ (D1 : Finset (F × F × F × F))) :
    ((Comp μ (phi1 t).1 (phi1 t).2).filter
      (fun xy => trc (phi1 t).1 (phi1 t).2 xy.1 xy.2 = 0)).card = q ^ 3 := by
  classical
  have hm := phi1_mem ht
  simp only [Fr, mem_filter, mem_univ, true_and] at hm
  obtain ⟨⟨hli, h01⟩, hA⟩ := hm
  have hc : t.2.2.2 ≠ 0 := by simpa [D1] using ht
  obtain ⟨a, b, e, c⟩ := t
  simp only at hc
  have hz : ((![0, μ / c, 0, 0] : V4 F), (![-(μ / c), 0, 0, 0] : V4 F)) ∈
      Comp μ (phi1 (a, b, e, c)).1 (phi1 (a, b, e, c)).2 := by
    simp only [Comp, mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [om, phi1] <;> field_simp
  rw [frame_trc_anti hμ hli h01 hA hz, if_pos]
  simp [trc, phi1]

lemma g_phi0 {μ : F} (hμ : μ ≠ 0) {t : F × F × F × F} (ht : t ∈ (D0 : Finset (F × F × F × F))) :
    ((Comp μ (phi0 t).1 (phi0 t).2).filter
      (fun xy => trc (phi0 t).1 (phi0 t).2 xy.1 xy.2 = 0)).card =
      if (t.1 + t.2.2.2) * (dl t + μ) = 0 then q ^ 3 else 0 := by
  classical
  have hm := phi0_mem ht
  simp only [Fr, mem_filter, mem_univ, true_and] at hm
  obtain ⟨⟨hli, h01⟩, hA⟩ := hm
  have hΔ : dl t ≠ 0 := by simpa [D0, dl] using ht
  obtain ⟨a, b, e, d⟩ := t
  simp only [dl] at hΔ ⊢
  have hΔ' : -(e * b) + a * d ≠ 0 := by intro h; apply hΔ; linear_combination h
  have hz : ((![0, 0, μ * d / (a * d - b * e), -(μ * e / (a * d - b * e))] : V4 F),
      (![0, 0, -(μ * b / (a * d - b * e)), μ * a / (a * d - b * e)] : V4 F)) ∈
      Comp μ (phi0 (a, b, e, d)).1 (phi0 (a, b, e, d)).2 := by
    simp only [Comp, mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [om, phi0] <;>
      first | (field_simp; ring1) | (field_simp; linear_combination mul_inv_cancel₀ hΔ') |
        linear_combination mul_inv_cancel₀ hΔ' | field_simp
  rw [frame_trc_anti hμ hli h01 hA hz]
  congr 1
  apply propext
  simp only [trc, phi0]
  simp
  have key : a + d + μ * d / (a * d - b * e) + μ * a / (a * d - b * e) =
      (a + d) * (a * d - b * e + μ) / (a * d - b * e) := by field_simp; ring
  rw [key, div_eq_zero_iff, mul_eq_zero]
  simp [hΔ]

lemma phi1_inj : Function.Injective (phi1 : F × F × F × F → V4 F × V4 F) := by
  rintro ⟨a, b, e, c⟩ ⟨a', b', e', c'⟩ h
  simp only [phi1, Prod.mk.injEq] at h
  have h0 := congrFun h.1 0; have h1 := congrFun h.1 1
  have h2 := congrFun h.2 0; have h3 := congrFun h.2 2
  simp at h0 h1 h2 h3; simp [h0, h1, h2, h3]

lemma phi0_inj : Function.Injective (phi0 : F × F × F × F → V4 F × V4 F) := by
  rintro ⟨a, b, e, d⟩ ⟨a', b', e', d'⟩ h
  simp only [phi0, Prod.mk.injEq] at h
  have h0 := congrFun h.1 0; have h1 := congrFun h.1 1
  have h2 := congrFun h.2 0; have h3 := congrFun h.2 1
  simp at h0 h1 h2 h3; simp [h0, h1, h2, h3]

lemma phi_disj : Disjoint ((D1 : Finset (F × F × F × F)).image phi1) ((D0 : Finset (F × F × F × F)).image phi0) := by
  rw [Finset.disjoint_left]
  rintro c h1 h0
  obtain ⟨t, ht, rfl⟩ := mem_image.mp h1
  obtain ⟨s, -, hs⟩ := mem_image.mp h0
  have := congrFun (congrArg Prod.snd hs) 2
  simp [phi0, phi1] at this
  simp [D1] at ht; exact ht this.symm

open scoped Classical in
noncomputable def N0mu (μ : F) : ℕ :=
  ((GS μ).filter (fun w => trc w.1.1 w.1.2 w.2.1 w.2.2 = 0)).card

noncomputable def Tmu (μ : F) : ℕ :=
  ((D0 : Finset (F × F × F × F)).filter (fun t => (t.1 + t.2.2.2) * (dl t + μ) = 0)).card

open scoped Classical in
lemma card_FrAs : (((Fr : Finset (V4 F × V4 F)).filter (fun c => As c.1 c.2)).card : ℚ) =
    (D1 : Finset (F × F × F × F)).card + (D0 : Finset (F × F × F × F)).card := by
  rw [As_frames, card_union_of_disjoint phi_disj, card_image_of_injective _ phi1_inj,
    card_image_of_injective _ phi0_inj]; push_cast; ring

open scoped Classical in
lemma N0mu_eq {μ : F} (hμ : μ ≠ 0) :
    (N0mu μ : ℚ) = q ^ 2 * ((Fr : Finset (V4 F × V4 F)).card -
        (D1 : Finset (F × F × F × F)).card - (D0 : Finset (F × F × F × F)).card) +
      q ^ 3 * (D1 : Finset (F × F × F × F)).card + q ^ 3 * Tmu μ := by
  rw [N0mu, sum_over_frames hμ (fun a b c d => trc a b c d = 0)]
  rw [← sum_filter_add_sum_filter_not (Fr : Finset (V4 F × V4 F)) (fun c => As c.1 c.2)]
  have hn : ∑ c ∈ (Fr : Finset (V4 F × V4 F)).filter (fun c => ¬ As c.1 c.2),
      ((Comp μ c.1 c.2).filter (fun xy => trc c.1 c.2 xy.1 xy.2 = 0)).card =
      ∑ c ∈ (Fr : Finset (V4 F × V4 F)).filter (fun c => ¬ As c.1 c.2), q ^ 2 := by
    apply sum_congr rfl; intro c hc
    simp only [Fr, mem_filter, mem_univ, true_and] at hc
    exact frame_trc_nonanti hμ hc.1.1 hc.1.2 hc.2
  have ha : ∑ c ∈ (Fr : Finset (V4 F × V4 F)).filter (fun c => As c.1 c.2),
      ((Comp μ c.1 c.2).filter (fun xy => trc c.1 c.2 xy.1 xy.2 = 0)).card =
      ∑ t ∈ (D1 : Finset (F × F × F × F)), q ^ 3 +
        ∑ t ∈ (D0 : Finset (F × F × F × F)),
          (if (t.1 + t.2.2.2) * (dl t + μ) = 0 then q ^ 3 else 0) := by
    rw [As_frames, sum_union phi_disj, sum_image (fun x _ y _ h => phi1_inj h),
      sum_image (fun x _ y _ h => phi0_inj h)]
    congr 1
    · exact sum_congr rfl (fun t ht => g_phi1 hμ ht)
    · exact sum_congr rfl (fun t ht => g_phi0 hμ ht)
  rw [hn, ha, sum_const, sum_const, ← sum_filter, sum_const]
  have hc := card_filter_add_card_filter_not (s := (Fr : Finset (V4 F × V4 F))) (fun c => As c.1 c.2)
  have hc' : (((Fr : Finset (V4 F × V4 F)).filter (fun c => ¬ As c.1 c.2)).card : ℚ) =
      (Fr : Finset (V4 F × V4 F)).card - ((D1 : Finset (F × F × F × F)).card +
        (D0 : Finset (F × F × F × F)).card) := by
    rw [← card_FrAs]; rw [← hc]; push_cast; ring
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  rw [hc', Tmu]; ring

lemma card_mu_filter (t : F × F × F × F) (ht : t ∈ (D0 : Finset (F × F × F × F))) :
    ((((univ : Finset F).filter (fun μ => μ ≠ 0)).filter
      (fun μ => (t.1 + t.2.2.2) * (dl t + μ) = 0)).card : ℚ) =
      if t.1 + t.2.2.2 = 0 then (q : ℚ) - 1 else 1 := by
  have hΔ : dl t ≠ 0 := by simpa [D0, dl] using ht
  split_ifs with hs
  · rw [filter_true_of_mem (fun μ _ => by rw [hs, zero_mul]), card_ne_zero']
    have := one_le_q (F := F); push_cast [this]; ring
  · have : (((univ : Finset F).filter (fun μ => μ ≠ 0)).filter
        (fun μ => (t.1 + t.2.2.2) * (dl t + μ) = 0)) = {-dl t} := by
      ext μ; simp only [mem_filter, mem_univ, true_and, mem_singleton, mul_eq_zero, hs, false_or]
      constructor
      · rintro ⟨-, h⟩; linear_combination h
      · rintro rfl; exact ⟨neg_ne_zero.mpr hΔ, by ring⟩
    rw [this, card_singleton]; simp

lemma sum_Tmu : ∑ μ ∈ (univ : Finset F).filter (fun μ => μ ≠ 0), (Tmu μ : ℚ) =
    (q - 1) * (q ^ 3 - q ^ 2) + ((q ^ 4 - q ^ 3 - q ^ 2 + q) - (q ^ 3 - q ^ 2)) := by
  simp only [Tmu, card_filter]; push_cast
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (g := fun t => if t.1 + t.2.2.2 = 0 then (q : ℚ) - 1 else 1)]
  · rw [Finset.sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_Z]
    have hc := card_filter_add_card_filter_not (s := (D0 : Finset (F × F × F × F)))
      (fun t => t.1 + t.2.2.2 = 0)
    have hc' : (((D0 : Finset (F × F × F × F)).filter (fun t => ¬ t.1 + t.2.2.2 = 0)).card : ℚ) =
        (q ^ 4 - q ^ 3 - q ^ 2 + q) - (q ^ 3 - q ^ 2) := by
      rw [← card_D0, ← card_Z, ← hc]; push_cast; ring
    rw [hc']; ring
  · intro t ht
    rw [← card_mu_filter t ht, card_filter]; push_cast; rfl

open scoped Classical in
lemma card_GS {μ : F} (hμ : μ ≠ 0) :
    ((GS μ).card : ℚ) = q ^ 3 * (Fr : Finset (V4 F × V4 F)).card := by
  have := sum_over_frames hμ (fun _ _ _ _ => True)
  rw [filter_true_of_mem (fun _ _ => trivial)] at this
  rw [this, Finset.sum_congr rfl (g := fun _ => q ^ 3)]
  · simp [mul_comm]
  · intro c hc
    simp only [Fr, mem_filter, mem_univ, true_and] at hc
    rw [filter_true_of_mem (fun _ _ => trivial)]; exact frame_card hμ hc.1 hc.2

open scoped Classical in
/-- **Level-one count** (relative form): `q · N₀ = |G| + q (q-1) q³ (q⁴ - q³ - 1)`, where `N₀` is the
number of trace-zero elements of `GSp₄(F)` (as column 4-tuples with multiplier `μ ≠ 0`). -/
theorem N0_rel :
    (q : ℚ) * ∑ μ ∈ (univ : Finset F).filter (fun μ => μ ≠ 0), (N0mu μ : ℚ) =
      ∑ μ ∈ (univ : Finset F).filter (fun μ => μ ≠ 0), ((GS μ).card : ℚ) +
        q * (q - 1) * q ^ 3 * (q ^ 4 - q ^ 3 - 1) := by
  rw [Finset.sum_congr rfl (fun μ hμ => N0mu_eq (mem_filter.mp hμ).2),
    Finset.sum_congr rfl (fun μ hμ => card_GS (mem_filter.mp hμ).2)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, sum_Tmu, sum_const, card_ne_zero', nsmul_eq_mul]
  rw [card_D1, card_D0]
  have := one_le_q (F := F); push_cast [this]; ring

end TZ
