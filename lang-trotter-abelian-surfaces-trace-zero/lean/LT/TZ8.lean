import LT.TZ7

/-! # Level-one counts for GSp₄ (part 6: matrices)

`GSp₄(F) = {M : Mᵀ Ω M = μ Ω for some μ ≠ 0}` with `Ω = Jmᵀ` the matrix of the form `om`. -/

open Finset BigOperators Matrix

namespace TZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => Fintype.card F

/-- the Gram matrix of the symplectic form `om`:
`om x y = x₀y₂ + x₁y₃ - x₂y₀ - x₃y₁` -/
def Om : Matrix (Fin 4) (Fin 4) F := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

lemma gram_apply (M : Matrix (Fin 4) (Fin 4) F) (i j : Fin 4) :
    (Mᵀ * Om * M : Matrix (Fin 4) (Fin 4) F) i j = om (fun k => M k i) (fun k => M k j) := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, om, Om]; ring

/-- the columns of a matrix, as a 4-tuple -/
def cols (M : Matrix (Fin 4) (Fin 4) F) : (V4 F × V4 F) × (V4 F × V4 F) :=
  ((fun k => M k 0, fun k => M k 1), (fun k => M k 2, fun k => M k 3))

lemma cols_inj : Function.Injective (cols : Matrix (Fin 4) (Fin 4) F → _) := by
  intro M N h
  simp only [cols, Prod.mk.injEq] at h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  ext k i
  fin_cases i
  · exact congrFun h0 k
  · exact congrFun h1 k
  · exact congrFun h2 k
  · exact congrFun h3 k

lemma gsp_iff_cols (M : Matrix (Fin 4) (Fin 4) F) (μ : F) :
    Mᵀ * Om * M = μ • Om ↔ cols M ∈ GS μ := by
  simp only [GS, Comp, cols, mem_filter, mem_univ, true_and]
  set c0 : V4 F := fun k => M k 0
  set c1 : V4 F := fun k => M k 1
  set c2 : V4 F := fun k => M k 2
  set c3 : V4 F := fun k => M k 3
  constructor
  · intro h
    have e : ∀ i j, (Mᵀ * Om * M : Matrix (Fin 4) (Fin 4) F) i j = (μ • Om : Matrix (Fin 4) (Fin 4) F) i j := fun i j => by rw [h]
    have e01 := e 0 1; have e02 := e 0 2; have e12 := e 1 2
    have e03 := e 0 3; have e13 := e 1 3; have e23 := e 2 3
    simp only [gram_apply] at e01 e02 e12 e03 e13 e23
    simp [Om] at e01 e02 e12 e03 e13 e23
    exact ⟨e01, e02, e12, e03, e13, e23⟩
  · rintro ⟨h01, h02, h12, h03, h13, h23⟩
    have h10 : om c1 c0 = 0 := by rw [om_anti, h01, neg_zero]
    have h20 : om c2 c0 = -μ := by rw [om_anti, h02]
    have h21 : om c2 c1 = 0 := by rw [om_anti, h12, neg_zero]
    have h30 : om c3 c0 = 0 := by rw [om_anti, h03, neg_zero]
    have h31 : om c3 c1 = -μ := by rw [om_anti, h13]
    have h32 : om c3 c2 = 0 := by rw [om_anti, h23, neg_zero]
    ext i j
    rw [gram_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Om, om_self, c0, c1, c2, c3] at h01 h02 h12 h03 h13 h23 h10 h20 h21 h30 h31 h32 ⊢ <;>
      assumption

open scoped Classical in
/-- `GSp₄(F)` with multiplier `μ` -/
noncomputable def Gmu (μ : F) : Finset (Matrix (Fin 4) (Fin 4) F) :=
  univ.filter (fun M => Mᵀ * Om * M = μ • Om)

open scoped Classical in
/-- `GSp₄(F)` -/
noncomputable def GSp4 : Finset (Matrix (Fin 4) (Fin 4) F) :=
  univ.filter (fun M => ∃ μ : F, μ ≠ 0 ∧ Mᵀ * Om * M = μ • Om)

lemma Gmu_image (μ : F) : (Gmu μ).image cols = GS μ := by
  classical
  ext w
  simp only [mem_image, Gmu, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨M, hM, rfl⟩; exact (gsp_iff_cols M μ).mp hM
  · intro hw
    refine ⟨Matrix.of (fun k i => ![w.1.1, w.1.2, w.2.1, w.2.2] i k), ?_, ?_⟩
    · rw [gsp_iff_cols]; convert hw
      ext <;> simp [cols]
    · ext <;> simp [cols]

lemma card_Gmu (μ : F) : (Gmu μ).card = (GS μ).card := by
  rw [← Gmu_image, card_image_of_injective _ cols_inj]

lemma GSp4_eq : (GSp4 : Finset (Matrix (Fin 4) (Fin 4) F)) =
    ((univ : Finset F).filter (fun μ => μ ≠ 0)).biUnion Gmu := by
  classical
  ext M; simp [GSp4, Gmu]

lemma Gmu_disj : ((univ : Finset F).filter (fun μ => μ ≠ 0) : Set F).PairwiseDisjoint Gmu := by
  intro μ _ ν _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro M hM hN
  simp only [Gmu, mem_filter, mem_univ, true_and] at hM hN
  have := congrFun (congrFun (hM.symm.trans hN) 0) 2
  simp [Om] at this
  exact hne this

/-- `|GSp₄(F)| = q⁴ (q-1)(q²-1)(q⁴-1)` -/
theorem card_GSp4 : ((GSp4 : Finset (Matrix (Fin 4) (Fin 4) F)).card : ℚ) =
    q ^ 4 * (q - 1) * (q ^ 2 - 1) * (q ^ 4 - 1) := by
  classical
  rw [GSp4_eq, card_biUnion Gmu_disj, ← card_G]; push_cast
  exact sum_congr rfl (fun μ _ => by rw [card_Gmu])

/-- `N₀ = #{M ∈ GSp₄(F) : tr M = 0} = |G|/q + (q-1) q³ (q⁴ - q³ - 1)` -/
theorem card_trace_zero :
    (((GSp4 : Finset (Matrix (Fin 4) (Fin 4) F)).filter (fun M => M.trace = 0)).card : ℚ) =
      q ^ 3 * (q - 1) * (q ^ 2 - 1) * (q ^ 4 - 1) + (q - 1) * q ^ 3 * (q ^ 4 - q ^ 3 - 1) := by
  classical
  rw [GSp4_eq, filter_biUnion, card_biUnion (fun μ hμ ν hν hne => by
      rw [Function.onFun]; exact disjoint_filter_filter (Gmu_disj hμ hν hne)), ← card_N0]
  push_cast
  apply sum_congr rfl; intro μ _
  rw [N0mu, ← Gmu_image, filter_image, card_image_of_injective _ cols_inj]
  congr 2
  apply Finset.filter_congr; intro M _
  simp [Matrix.trace, Fin.sum_univ_four, trc, cols]

end TZ
