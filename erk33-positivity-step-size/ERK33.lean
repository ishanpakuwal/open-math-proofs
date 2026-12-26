import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

noncomputable section
namespace ERK33

/-- The generic ("Case I") three-stage third-order tableau with parameters α, β. -/
def A21 (α : ℝ) : ℝ := α
def A32 (α β : ℝ) : ℝ := (α - β) * β / (α * (3*α - 2))
def A31 (α β : ℝ) : ℝ := β - A32 α β
def B1 (α β : ℝ) : ℝ := (6*α*β - 3*α - 3*β + 2) / (6*α*β)
def B2 (α β : ℝ) : ℝ := (2 - 3*β) / (6*α*(α - β))
def B3 (α β : ℝ) : ℝ := (3*α - 2) / (6*β*(α - β))

lemma v1_0 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) : (0:ℝ) ≤ 1 := by norm_num

lemma v1_1 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ 1 - B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : 1 - B3 α β = (-6*α*β + 3*α + 6*β^2 - 2) / (6 * (β)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -6*α*β + 3*α + 6*β^2 - 2 = 6 * (β - 2/3)^1 + 18 * (β - 2/3)^2 + 1 * (2 - α - 2*β)^1 + 6 * (2 - α - 2*β)^1 * (β - 2/3)^1 := by ring
  rw [e, c]; positivity

lemma v1_2 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ 1 - B2 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : 1 - B2 α β = (-6*α^2 + 6*α*β - 3*β + 2) / (6 * (α)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -6*α^2 + 6*α*β - 3*β + 2 = 6 * (β - 2/3)^1 + 3 * (2 - α - 2*β)^1 + 18 * (α - 1/2)^1 * (β - 2/3)^1 + 6 * (α - 1/2)^1 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v1_3 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ A32 α β*B3 α β - B2 α β - B3 α β + 1 := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A32 α β*B3 α β - B2 α β - B3 α β + 1 = (6*α*β - 3*α - 2*β + 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 6*α*β - 3*α - 2*β + 2 = 7/6 + 1 * (β - 2/3)^1 + 1 * (α - 1/2)^1 + 6 * (α - 1/2)^1 * (β - 2/3)^1 := by ring
  rw [e, c]; positivity

lemma v1_4 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ 1 - B1 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : 1 - B1 α β = (3*α + 3*β - 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α + 3*β - 2 = 3/2 + 3 * (β - 2/3)^1 + 3 * (α - 1/2)^1 := by ring
  rw [e, c]; positivity

lemma v1_5 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ A31 α β*B3 α β - B1 α β - B3 α β + 1 := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A31 α β*B3 α β - B1 α β - B3 α β + 1 = (-3*α^2 + 3*α + 2*β - 2) / (6 * (α)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -3*α^2 + 3*α + 2*β - 2 = 3 * (β - 2/3)^1 + 1/2 * (2 - α - 2*β)^1 + 6 * (α - 1/2)^1 * (β - 2/3)^1 + 3 * (α - 1/2)^1 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v1_6 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ A21 α*B2 α β - B1 α β - B2 α β + 1 := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*B2 α β - B1 α β - B2 α β + 1 = (-3*α + 3*β^2 - 2*β + 2) / (6 * (β)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -3*α + 3*β^2 - 2*β + 2 = 8 * (β - 2/3)^1 + 3 * (β - 2/3)^2 + 3 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v1_7 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -A21 α*A32 α β*B3 α β + A21 α*B2 α β + A31 α β*B3 α β + A32 α β*B3 α β - B1 α β - B2 α β - B3 α β + 1 := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A21 α*A32 α β*B3 α β + A21 α*B2 α β + A31 α β*B3 α β + A32 α β*B3 α β - B1 α β - B2 α β - B3 α β + 1 = (1) / (3) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 1 = 1 := by ring
  rw [e]; positivity

lemma v1_8 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) : (0:ℝ) ≤ 0 := by norm_num

lemma v1_9 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : B3 α β = (2 - 3*α) / (6 * (β)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 2 - 3*α = 6 * (β - 2/3)^1 + 3 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v1_10 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -A32 α β*B3 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A32 α β*B3 α β + B3 α β = (-3*α^2 + α*β + 2*α - β^2) / (6 * (α)^1 * (β)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -3*α^2 + α*β + 2*α - β^2 = 3/4 * (β - 2/3)^1 + 5/6 * (2 - α - 2*β)^1 + 1/2 * (2 - α - 2*β)^1 * (β - 2/3)^1 + 15/2 * (α - 1/2)^1 * (β - 2/3)^1 + 3 * (α - 1/2)^1 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v1_11 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ B2 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : B2 α β = (3*β - 2) / (6 * (α)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*β - 2 = 3 * (β - 2/3)^1 := by ring
  rw [e, c]; positivity

lemma v1_12 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -A32 α β*B3 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A32 α β*B3 α β + B2 α β + B3 α β = (3*α + 2*β - 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α + 2*β - 2 = 5/6 + 2 * (β - 2/3)^1 + 3 * (α - 1/2)^1 := by ring
  rw [e, c]; positivity

lemma v1_13 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -2*A32 α β*B3 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -2*A32 α β*B3 α β + B2 α β + B3 α β = (3*α + β - 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α + β - 2 = 1/6 + 1 * (β - 2/3)^1 + 3 * (α - 1/2)^1 := by ring
  rw [e, c]; positivity

lemma v1_14 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -A31 α β*B3 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A31 α β*B3 α β + B3 α β = (3*α^2*β - 3*α^2 - 3*α*β + 2*α + β^2) / (6 * (α)^1 * (β)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α^2*β - 3*α^2 - 3*α*β + 2*α + β^2 = 3 * (β - 2/3)^1 + 9/8 * (2 - α - 2*β)^1 + 1/4 * (2 - α - 2*β)^2 + 3/2 * (α - 1/2)^1 * (β - 2/3)^1 + 5/4 * (α - 1/2)^1 * (2 - α - 2*β)^1 + 3 * (α - 1/2)^2 * (β - 2/3)^1 := by ring
  rw [e, c]; positivity

lemma v1_15 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ A21 α*A32 α β*B3 α β - A31 α β*B3 α β - A32 α β*B3 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*A32 α β*B3 α β - A31 α β*B3 α β - A32 α β*B3 α β + B3 α β = (2*α*β - 3*α + β^2 - 2*β + 2) / (6 * (β)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 2*α*β - 3*α + β^2 - 2*β + 2 = 15/4 * (β - 2/3)^1 + 13/8 * (2 - α - 2*β)^1 + 1/4 * (2 - α - 2*β)^2 + 3/2 * (α - 1/2)^1 * (β - 2/3)^1 + 1/4 * (α - 1/2)^1 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v1_16 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -A21 α*B2 α β + B2 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A21 α*B2 α β + B2 α β = (-3*α*β + 2*α + 3*β - 2) / (6 * (α)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -3*α*β + 2*α + 3*β - 2 = 1 * (β - 2/3)^1 + 6 * (β - 2/3)^2 + 3 * (2 - α - 2*β)^1 * (β - 2/3)^1 := by ring
  rw [e, c]; positivity

lemma v1_17 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - A32 α β*B3 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - A32 α β*B3 α β + B2 α β + B3 α β = (-2*α*β + 3*α + 3*β - 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -2*α*β + 3*α + 3*β - 2 = 5/6 + 2 * (β - 2/3)^1 + 3/2 * (α - 1/2)^1 + 1 * (α - 1/2)^1 * (2 - α - 2*β)^1 + 1 * (α - 1/2)^2 := by ring
  rw [e, c]; positivity

lemma v1_18 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ 2*A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - 2*A32 α β*B3 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : 2*A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - 2*A32 α β*B3 α β + B2 α β + B3 α β = (-α*β + 3*α + 2*β - 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -α*β + 3*α + 2*β - 2 = 1/2 + 3/2 * (β - 2/3)^1 + 9/4 * (α - 1/2)^1 + 1/2 * (α - 1/2)^1 * (2 - α - 2*β)^1 + 1/2 * (α - 1/2)^2 := by ring
  rw [e, c]; positivity

lemma v1_19 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ B1 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : B1 α β = (6*α*β - 3*α - 3*β + 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 6*α*β - 3*α - 3*β + 2 = 1/2 + 1 * (α - 1/2)^1 + 6 * (α - 1/2)^1 * (β - 2/3)^1 := by ring
  rw [e, c]; positivity

lemma v1_20 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -A31 α β*B3 α β + B1 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A31 α β*B3 α β + B1 α β + B3 α β = (-3*α^2 + 6*α*β - 3*α - 2*β + 2) / (6 * (α)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -3*α^2 + 6*α*β - 3*α - 2*β + 2 = 6 * (β - 2/3)^1 + 5/2 * (2 - α - 2*β)^1 + 12 * (α - 1/2)^1 * (β - 2/3)^1 + 3 * (α - 1/2)^1 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v1_21 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B3 α β = (-3*α^2 + 6*α*β - 2*α - 3*β + 2) / (6 * (α)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -3*α^2 + 6*α*β - 2*α - 3*β + 2 = 3 * (β - 2/3)^1 + 3/2 * (2 - α - 2*β)^1 + 12 * (α - 1/2)^1 * (β - 2/3)^1 + 3 * (α - 1/2)^1 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v1_22 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -A21 α*B2 α β + B1 α β + B2 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A21 α*B2 α β + B1 α β + B2 α β = (-6*α*β + 3*α + 3*β^2 + 2*β - 2) / (6 * (β)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -6*α*β + 3*α + 3*β^2 + 2*β - 2 = 4 * (β - 2/3)^1 + 15 * (β - 2/3)^2 + 1 * (2 - α - 2*β)^1 + 6 * (2 - α - 2*β)^1 * (β - 2/3)^1 := by ring
  rw [e, c]; positivity

lemma v1_23 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B2 α β + B3 α β = (2) / (3) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 2 = 2 := by ring
  rw [e]; positivity

lemma v1_24 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - 2*A32 α β*B3 α β + B1 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - 2*A32 α β*B3 α β + B1 α β + B2 α β + B3 α β = (4*α - 1) / (6 * (α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 4*α - 1 = 1 + 4 * (α - 1/2)^1 := by ring
  rw [e, c]; positivity

lemma v1_25 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -2*A31 α β*B3 α β + B1 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -2*A31 α β*B3 α β + B1 α β + B3 α β = (6*α*β - 6*α - β + 2) / (6 * (α)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 6*α*β - 6*α - β + 2 = 6 * (β - 2/3)^1 + 2 * (2 - α - 2*β)^1 + 6 * (α - 1/2)^1 * (β - 2/3)^1 := by ring
  rw [e, c]; positivity

lemma v1_26 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ A21 α*A32 α β*B3 α β - 2*A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*A32 α β*B3 α β - 2*A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B3 α β = (-α^2 + 7*α*β - 5*α - 2*β + 2) / (6 * (α)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -α^2 + 7*α*β - 5*α - 2*β + 2 = 9/2 * (β - 2/3)^1 + 3/2 * (2 - α - 2*β)^1 + 9 * (α - 1/2)^1 * (β - 2/3)^1 + 1 * (α - 1/2)^1 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v1_27 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -2*A21 α*B2 α β + B1 α β + B2 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -2*A21 α*B2 α β + B1 α β + B2 α β = (-6*α*β + 3*α + 4*β - 2) / (6 * (β)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -6*α*β + 3*α + 4*β - 2 = 2 * (β - 2/3)^1 + 12 * (β - 2/3)^2 + 1 * (2 - α - 2*β)^1 + 6 * (2 - α - 2*β)^1 * (β - 2/3)^1 := by ring
  rw [e, c]; positivity

lemma v1_28 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ 2*A21 α*A32 α β*B3 α β - 2*A21 α*B2 α β - 2*A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : 2*A21 α*A32 α β*B3 α β - 2*A21 α*B2 α β - 2*A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B2 α β + B3 α β = (2*α + 1) / (6 * (α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 2*α + 1 = 2 + 2 * (α - 1/2)^1 := by ring
  rw [e, c]; positivity

lemma v1_29 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ 3*A21 α*A32 α β*B3 α β - 2*A21 α*B2 α β - 2*A31 α β*B3 α β - 2*A32 α β*B3 α β + B1 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : 3*A21 α*A32 α β*B3 α β - 2*A21 α*B2 α β - 2*A31 α β*B3 α β - 2*A32 α β*B3 α β + B1 α β + B2 α β + B3 α β = (1) / (2) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 1 = 1 := by ring
  rw [e]; positivity

lemma v1_30 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ A32 α β*B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A32 α β*B3 α β = (1) / (6 * (α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 1 = 1 := by ring
  rw [e]; positivity

lemma v1_31 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -A21 α*A32 α β*B3 α β + A32 α β*B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A21 α*A32 α β*B3 α β + A32 α β*B3 α β = (1 - α) / (6 * (α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 1 - α = 1/3 + 2 * (β - 2/3)^1 + 1 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v1_32 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ A31 α β*B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A31 α β*B3 α β = (-3*α^2 + 3*α - β) / (6 * (α)^1 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -3*α^2 + 3*α - β = 1/2 * (2 - α - 2*β)^1 + 6 * (α - 1/2)^1 * (β - 2/3)^1 + 3 * (α - 1/2)^1 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v1_33 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -A21 α*A32 α β*B3 α β + A31 α β*B3 α β + A32 α β*B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A21 α*A32 α β*B3 α β + A31 α β*B3 α β + A32 α β*B3 α β = (-2*α - β + 2) / (6 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -2*α - β + 2 = 3 * (β - 2/3)^1 + 2 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v1_34 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ A21 α*B2 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*B2 α β = (3*β - 2) / (6 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*β - 2 = 3 * (β - 2/3)^1 := by ring
  rw [e, c]; positivity

lemma v1_35 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -A21 α*A32 α β*B3 α β + A21 α*B2 α β + A31 α β*B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A21 α*A32 α β*B3 α β + A21 α*B2 α β + A31 α β*B3 α β = (2*α - 1) / (6 * (α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 2*α - 1 = 2 * (α - 1/2)^1 := by ring
  rw [e, c]; positivity

lemma v1_36 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ A21 α*A32 α β*B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*A32 α β*B3 α β = (1) / (6) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 1 = 1 := by ring
  rw [e]; positivity

lemma v1_37 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) :
    0 ≤ -2*A21 α*A32 α β*B3 α β + A31 α β*B3 α β + A32 α β*B3 α β := by
  have p1 : 0 ≤ α - 1/2 := by linarith
  have p2 : 0 ≤ 2 - α - 2*β := by linarith
  have p3 : 0 ≤ β - 2/3 := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < β - α := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -2*A21 α*A32 α β*B3 α β + A31 α β*B3 α β + A32 α β*B3 α β = (-α - 2*β + 2) / (6 * (β - α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -α - 2*β + 2 = 1 * (2 - α - 2*β)^1 := by ring
  rw [e, c]; positivity

lemma v2_0 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) : (0:ℝ) ≤ 1 := by norm_num

lemma v2_1 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ 1 - B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : 1 - B3 α β = (6*α*β - 3*α - 6*β^2 + 2) / (6 * (β)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 6*α*β - 3*α - 6*β^2 + 2 = 1 * (α + 2*β - 2)^1 + 3 * (2/3 - β)^1 + 9 * (2/3 - β)^1 * (1 - α)^1 + 3 * (2/3 - β)^1 * (α + 2*β - 2)^1 := by ring
  rw [e, c]; positivity

lemma v2_2 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ 1 - B2 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : 1 - B2 α β = (6*α^2 - 6*α*β + 3*β - 2) / (6 * (α)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 6*α^2 - 6*α*β + 3*β - 2 = 4 * (α + 2*β - 2)^1 + 6 * (α + 2*β - 2)^2 + 9 * (2/3 - β)^1 + 30 * (2/3 - β)^1 * (α + 2*β - 2)^1 + 36 * (2/3 - β)^2 := by ring
  rw [e, c]; positivity

lemma v2_3 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ A32 α β*B3 α β - B2 α β - B3 α β + 1 := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A32 α β*B3 α β - B2 α β - B3 α β + 1 = (6*α*β - 3*α - 2*β + 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 6*α*β - 3*α - 2*β + 2 = 1 + 1 * (1 - α)^1 + 2 * (α + 2*β - 2)^1 + 6 * (2/3 - β)^1 * (1 - α)^1 := by ring
  rw [e, c]; positivity

lemma v2_4 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ 1 - B1 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : 1 - B1 α β = (3*α + 3*β - 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α + 3*β - 2 = 2 + 3 * (α + 2*β - 2)^1 + 3 * (2/3 - β)^1 := by ring
  rw [e, c]; positivity

lemma v2_5 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ A31 α β*B3 α β - B1 α β - B3 α β + 1 := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A31 α β*B3 α β - B1 α β - B3 α β + 1 = (3*α^2 - 3*α - 2*β + 2) / (6 * (α)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α^2 - 3*α - 2*β + 2 = 1 * (α + 2*β - 2)^1 + 3 * (α + 2*β - 2)^2 + 4 * (2/3 - β)^1 + 12 * (2/3 - β)^1 * (α + 2*β - 2)^1 + 12 * (2/3 - β)^2 := by ring
  rw [e, c]; positivity

lemma v2_6 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ A21 α*B2 α β - B1 α β - B2 α β + 1 := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*B2 α β - B1 α β - B2 α β + 1 = (3*α - 3*β^2 + 2*β - 2) / (6 * (β)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α - 3*β^2 + 2*β - 2 = 3 * (α + 2*β - 2)^1 + 15/2 * (2/3 - β)^1 + 3/2 * (2/3 - β)^1 * (1 - α)^1 + 3/2 * (2/3 - β)^1 * (α + 2*β - 2)^1 := by ring
  rw [e, c]; positivity

lemma v2_7 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -A21 α*A32 α β*B3 α β + A21 α*B2 α β + A31 α β*B3 α β + A32 α β*B3 α β - B1 α β - B2 α β - B3 α β + 1 := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A21 α*A32 α β*B3 α β + A21 α*B2 α β + A31 α β*B3 α β + A32 α β*B3 α β - B1 α β - B2 α β - B3 α β + 1 = (1) / (3) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 1 = 1 := by ring
  rw [e]; positivity

lemma v2_8 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) : (0:ℝ) ≤ 0 := by norm_num

lemma v2_9 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : B3 α β = (3*α - 2) / (6 * (β)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α - 2 = 3 * (α + 2*β - 2)^1 + 6 * (2/3 - β)^1 := by ring
  rw [e, c]; positivity

lemma v2_10 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -A32 α β*B3 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A32 α β*B3 α β + B3 α β = (3*α^2 - α*β - 2*α + β^2) / (6 * (α)^1 * (β)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α^2 - α*β - 2*α + β^2 = 4/3 * (α + 2*β - 2)^1 + 3 * (α + 2*β - 2)^2 + 2 * (2/3 - β)^1 + 13 * (2/3 - β)^1 * (α + 2*β - 2)^1 + 15 * (2/3 - β)^2 := by ring
  rw [e, c]; positivity

lemma v2_11 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ B2 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : B2 α β = (2 - 3*β) / (6 * (α)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 2 - 3*β = 3 * (2/3 - β)^1 := by ring
  rw [e, c]; positivity

lemma v2_12 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -A32 α β*B3 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A32 α β*B3 α β + B2 α β + B3 α β = (3*α + 2*β - 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α + 2*β - 2 = 4/3 + 3 * (α + 2*β - 2)^1 + 4 * (2/3 - β)^1 := by ring
  rw [e, c]; positivity

lemma v2_13 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -2*A32 α β*B3 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -2*A32 α β*B3 α β + B2 α β + B3 α β = (3*α + β - 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α + β - 2 = 2/3 + 3 * (α + 2*β - 2)^1 + 5 * (2/3 - β)^1 := by ring
  rw [e, c]; positivity

lemma v2_14 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -A31 α β*B3 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A31 α β*B3 α β + B3 α β = (-3*α^2*β + 3*α^2 + 3*α*β - 2*α - β^2) / (6 * (α)^1 * (β)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -3*α^2*β + 3*α^2 + 3*α*β - 2*α - β^2 = 4/3 * (α + 2*β - 2)^1 + 1 * (α + 2*β - 2)^2 + 3 * (2/3 - β)^1 + 3 * (2/3 - β)^1 * (1 - α)^2 + 7 * (2/3 - β)^1 * (α + 2*β - 2)^1 + 9 * (2/3 - β)^2 := by ring
  rw [e, c]; positivity

lemma v2_15 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ A21 α*A32 α β*B3 α β - A31 α β*B3 α β - A32 α β*B3 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*A32 α β*B3 α β - A31 α β*B3 α β - A32 α β*B3 α β + B3 α β = (-2*α*β + 3*α - β^2 + 2*β - 2) / (6 * (β)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -2*α*β + 3*α - β^2 + 2*β - 2 = 5/3 * (α + 2*β - 2)^1 + 4 * (2/3 - β)^1 + 2 * (2/3 - β)^1 * (α + 2*β - 2)^1 + 3 * (2/3 - β)^2 := by ring
  rw [e, c]; positivity

lemma v2_16 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -A21 α*B2 α β + B2 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A21 α*B2 α β + B2 α β = (3*α*β - 2*α - 3*β + 2) / (6 * (α)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α*β - 2*α - 3*β + 2 = 3 * (2/3 - β)^1 * (1 - α)^1 := by ring
  rw [e, c]; positivity

lemma v2_17 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - A32 α β*B3 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - A32 α β*B3 α β + B2 α β + B3 α β = (-2*α*β + 3*α + 3*β - 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -2*α*β + 3*α + 3*β - 2 = 1 + 1 * (1 - α)^2 + 2 * (α + 2*β - 2)^1 + 1 * (α + 2*β - 2)^1 * (1 - α)^1 + 3 * (2/3 - β)^1 := by ring
  rw [e, c]; positivity

lemma v2_18 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ 2*A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - 2*A32 α β*B3 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : 2*A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - 2*A32 α β*B3 α β + B2 α β + B3 α β = (-α*β + 3*α + 2*β - 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -α*β + 3*α + 2*β - 2 = 5/6 + 1/2 * (1 - α)^2 + 5/2 * (α + 2*β - 2)^1 + 1/2 * (α + 2*β - 2)^1 * (1 - α)^1 + 4 * (2/3 - β)^1 := by ring
  rw [e, c]; positivity

lemma v2_19 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ B1 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : B1 α β = (6*α*β - 3*α - 3*β + 2) / (6 * (α)^1 * (β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 6*α*β - 3*α - 3*β + 2 = 1/2 + 1/2 * (1 - α)^1 + 3/2 * (α + 2*β - 2)^1 + 6 * (2/3 - β)^1 * (1 - α)^1 := by ring
  rw [e, c]; positivity

lemma v2_20 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -A31 α β*B3 α β + B1 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A31 α β*B3 α β + B1 α β + B3 α β = (3*α^2 - 6*α*β + 3*α + 2*β - 2) / (6 * (α)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α^2 - 6*α*β + 3*α + 2*β - 2 = 3 * (α + 2*β - 2)^1 + 3 * (α + 2*β - 2)^2 + 8 * (2/3 - β)^1 + 18 * (2/3 - β)^1 * (α + 2*β - 2)^1 + 24 * (2/3 - β)^2 := by ring
  rw [e, c]; positivity

lemma v2_21 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B3 α β = (3*α^2 - 6*α*β + 2*α + 3*β - 2) / (6 * (α)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α^2 - 6*α*β + 2*α + 3*β - 2 = 2 * (α + 2*β - 2)^1 + 3 * (α + 2*β - 2)^2 + 5 * (2/3 - β)^1 + 18 * (2/3 - β)^1 * (α + 2*β - 2)^1 + 24 * (2/3 - β)^2 := by ring
  rw [e, c]; positivity

lemma v2_22 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -A21 α*B2 α β + B1 α β + B2 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A21 α*B2 α β + B1 α β + B2 α β = (6*α*β - 3*α - 3*β^2 - 2*β + 2) / (6 * (β)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 6*α*β - 3*α - 3*β^2 - 2*β + 2 = 1 * (α + 2*β - 2)^1 + 3/2 * (2/3 - β)^1 + 15/2 * (2/3 - β)^1 * (1 - α)^1 + 3/2 * (2/3 - β)^1 * (α + 2*β - 2)^1 := by ring
  rw [e, c]; positivity

lemma v2_23 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B2 α β + B3 α β = (2) / (3) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 2 = 2 := by ring
  rw [e]; positivity

lemma v2_24 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - 2*A32 α β*B3 α β + B1 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*A32 α β*B3 α β - A21 α*B2 α β - A31 α β*B3 α β - 2*A32 α β*B3 α β + B1 α β + B2 α β + B3 α β = (4*α - 1) / (6 * (α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 4*α - 1 = 5/3 + 4 * (α + 2*β - 2)^1 + 8 * (2/3 - β)^1 := by ring
  rw [e, c]; positivity

lemma v2_25 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -2*A31 α β*B3 α β + B1 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -2*A31 α β*B3 α β + B1 α β + B3 α β = (-6*α*β + 6*α + β - 2) / (6 * (α)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : -6*α*β + 6*α + β - 2 = 2 * (α + 2*β - 2)^1 + 7 * (2/3 - β)^1 + 6 * (2/3 - β)^1 * (α + 2*β - 2)^1 + 12 * (2/3 - β)^2 := by ring
  rw [e, c]; positivity

lemma v2_26 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ A21 α*A32 α β*B3 α β - 2*A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*A32 α β*B3 α β - 2*A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B3 α β = (α^2 - 7*α*β + 5*α + 2*β - 2) / (6 * (α)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : α^2 - 7*α*β + 5*α + 2*β - 2 = 5/3 * (α + 2*β - 2)^1 + 1 * (α + 2*β - 2)^2 + 6 * (2/3 - β)^1 + 11 * (2/3 - β)^1 * (α + 2*β - 2)^1 + 18 * (2/3 - β)^2 := by ring
  rw [e, c]; positivity

lemma v2_27 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -2*A21 α*B2 α β + B1 α β + B2 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -2*A21 α*B2 α β + B1 α β + B2 α β = (6*α*β - 3*α - 4*β + 2) / (6 * (β)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 6*α*β - 3*α - 4*β + 2 = 1 * (α + 2*β - 2)^1 + 6 * (2/3 - β)^1 * (1 - α)^1 := by ring
  rw [e, c]; positivity

lemma v2_28 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ 2*A21 α*A32 α β*B3 α β - 2*A21 α*B2 α β - 2*A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : 2*A21 α*A32 α β*B3 α β - 2*A21 α*B2 α β - 2*A31 α β*B3 α β - A32 α β*B3 α β + B1 α β + B2 α β + B3 α β = (2*α + 1) / (6 * (α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 2*α + 1 = 7/3 + 2 * (α + 2*β - 2)^1 + 4 * (2/3 - β)^1 := by ring
  rw [e, c]; positivity

lemma v2_29 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ 3*A21 α*A32 α β*B3 α β - 2*A21 α*B2 α β - 2*A31 α β*B3 α β - 2*A32 α β*B3 α β + B1 α β + B2 α β + B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : 3*A21 α*A32 α β*B3 α β - 2*A21 α*B2 α β - 2*A31 α β*B3 α β - 2*A32 α β*B3 α β + B1 α β + B2 α β + B3 α β = (1) / (2) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 1 = 1 := by ring
  rw [e]; positivity

lemma v2_30 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ A32 α β*B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A32 α β*B3 α β = (1) / (6 * (α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 1 = 1 := by ring
  rw [e]; positivity

lemma v2_31 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -A21 α*A32 α β*B3 α β + A32 α β*B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A21 α*A32 α β*B3 α β + A32 α β*B3 α β = (1 - α) / (6 * (α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 1 - α = 1 * (1 - α)^1 := by ring
  rw [e, c]; positivity

lemma v2_32 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ A31 α β*B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A31 α β*B3 α β = (3*α^2 - 3*α + β) / (6 * (α)^1 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 3*α^2 - 3*α + β = 1 * (α + 2*β - 2)^1 + 3 * (α + 2*β - 2)^2 + 1 * (2/3 - β)^1 + 12 * (2/3 - β)^1 * (α + 2*β - 2)^1 + 12 * (2/3 - β)^2 := by ring
  rw [e, c]; positivity

lemma v2_33 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -A21 α*A32 α β*B3 α β + A31 α β*B3 α β + A32 α β*B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A21 α*A32 α β*B3 α β + A31 α β*B3 α β + A32 α β*B3 α β = (2*α + β - 2) / (6 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 2*α + β - 2 = 2 * (α + 2*β - 2)^1 + 3 * (2/3 - β)^1 := by ring
  rw [e, c]; positivity

lemma v2_34 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ A21 α*B2 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*B2 α β = (2 - 3*β) / (6 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 2 - 3*β = 3 * (2/3 - β)^1 := by ring
  rw [e, c]; positivity

lemma v2_35 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -A21 α*A32 α β*B3 α β + A21 α*B2 α β + A31 α β*B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -A21 α*A32 α β*B3 α β + A21 α*B2 α β + A31 α β*B3 α β = (2*α - 1) / (6 * (α)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 2*α - 1 = 1/3 + 2 * (α + 2*β - 2)^1 + 4 * (2/3 - β)^1 := by ring
  rw [e, c]; positivity

lemma v2_36 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ A21 α*A32 α β*B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : A21 α*A32 α β*B3 α β = (1) / (6) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : 1 = 1 := by ring
  rw [e]; positivity

lemma v2_37 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) :
    0 ≤ -2*A21 α*A32 α β*B3 α β + A31 α β*B3 α β + A32 α β*B3 α β := by
  have p1 : 0 ≤ 2/3 - β := by linarith
  have p2 : 0 ≤ α + 2*β - 2 := by linarith
  have p3 : 0 ≤ 1 - α := by linarith
  have a0 : 0 < α := by linarith
  have b0 : 0 < β := by linarith
  have d0 : 0 < α - β := by linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; linarith
  have e : -2*A21 α*A32 α β*B3 α β + A31 α β*B3 α β + A32 α β*B3 α β = (α + 2*β - 2) / (6 * (α - β)^1) := by
    simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring
  have c : α + 2*β - 2 = 1 * (α + 2*β - 2)^1 := by ring
  rw [e, c]; positivity

/-- Stage values: `y j k` is the value of stage `j` in cell `k`, for the problem
u_k' = q_k(u)(u_{k-1} - u_k); `ξ j k` is Δt·q/Δx at stage `j`, cell `k`. -/
def y1 (U : ℤ → ℝ) (k : ℤ) : ℝ := U k
def y2 (α : ℝ) (ξ : Fin 3 → ℤ → ℝ) (U : ℤ → ℝ) (k : ℤ) : ℝ :=
  U k + A21 α * ξ 0 k * (y1 U (k-1) - y1 U k)
def y3 (α β : ℝ) (ξ : Fin 3 → ℤ → ℝ) (U : ℤ → ℝ) (k : ℤ) : ℝ :=
  U k + A31 α β * ξ 0 k * (y1 U (k-1) - y1 U k) + A32 α β * ξ 1 k * (y2 α ξ U (k-1) - y2 α ξ U k)
/-- One step of the Runge–Kutta method. -/
def step (α β : ℝ) (ξ : Fin 3 → ℤ → ℝ) (U : ℤ → ℝ) (k : ℤ) : ℝ :=
  U k + B1 α β * ξ 0 k * (y1 U (k-1) - y1 U k) + B2 α β * ξ 1 k * (y2 α ξ U (k-1) - y2 α ξ U k)
    + B3 α β * ξ 2 k * (y3 α β ξ U (k-1) - y3 α β ξ U k)

/-- The step preserves nonnegativity whenever all the numbers ξ lie in [0, δ]. -/
def PositiveUpTo (α β δ : ℝ) : Prop :=
  ∀ ξ : Fin 3 → ℤ → ℝ, (∀ j k, 0 ≤ ξ j k ∧ ξ j k ≤ δ) →
    ∀ U : ℤ → ℝ, (∀ k, 0 ≤ U k) → ∀ k, 0 ≤ step α β ξ U k

/-- The positivity step-size coefficient γ (Definition 1 of the paper). -/
def gammaCoeff (α β : ℝ) : ℝ := sSup {δ : ℝ | 0 ≤ δ ∧ PositiveUpTo α β δ}

/-- The bow-tie region B. -/
def Bowtie (α β : ℝ) : Prop :=
  (1/2 ≤ α ∧ α < 2/3 ∧ 2/3 ≤ β ∧ β ≤ 1 - α/2) ∨ (2/3 < α ∧ α ≤ 1 ∧ 1 - α/2 ≤ β ∧ β ≤ 2/3)

def P0 (a21 a31 a32 b1 b2 b3 x10 x11 x12 x20 x21 x30 : ℝ) : ℝ := -a21*a32*b3*x10*x20*x30 + a21*b2*x10*x20 + a31*b3*x10*x30 + a32*b3*x20*x30 - b1*x10 - b2*x20 - b3*x30 + 1
def P1 (a21 a31 a32 b1 b2 b3 x10 x11 x12 x20 x21 x30 : ℝ) : ℝ := a21*a32*b3*x10*x20*x30 + a21*a32*b3*x11*x20*x30 + a21*a32*b3*x11*x21*x30 - a21*b2*x10*x20 - a21*b2*x11*x20 - a31*b3*x10*x30 - a31*b3*x11*x30 - a32*b3*x20*x30 - a32*b3*x21*x30 + b1*x10 + b2*x20 + b3*x30
def P2 (a21 a31 a32 b1 b2 b3 x10 x11 x12 x20 x21 x30 : ℝ) : ℝ := -a21*a32*b3*x11*x20*x30 - a21*a32*b3*x11*x21*x30 - a21*a32*b3*x12*x21*x30 + a21*b2*x11*x20 + a31*b3*x11*x30 + a32*b3*x21*x30
def P3 (a21 a31 a32 b1 b2 b3 x10 x11 x12 x20 x21 x30 : ℝ) : ℝ := a21*a32*b3*x12*x21*x30

lemma step_eq (α β : ℝ) (ξ : Fin 3 → ℤ → ℝ) (U : ℤ → ℝ) (k : ℤ) :
    step α β ξ U k =
      P0 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) (ξ 0 k) (ξ 0 (k-1)) (ξ 0 (k-2)) (ξ 1 k) (ξ 1 (k-1)) (ξ 2 k) * U k
      + P1 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) (ξ 0 k) (ξ 0 (k-1)) (ξ 0 (k-2)) (ξ 1 k) (ξ 1 (k-1)) (ξ 2 k) * U (k-1)
      + P2 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) (ξ 0 k) (ξ 0 (k-1)) (ξ 0 (k-2)) (ξ 1 k) (ξ 1 (k-1)) (ξ 2 k) * U (k-2)
      + P3 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) (ξ 0 k) (ξ 0 (k-1)) (ξ 0 (k-2)) (ξ 1 k) (ξ 1 (k-1)) (ξ 2 k) * U (k-3) := by
  have e2 : k - 1 - 1 = k - 2 := by ring
  have e3 : k - 2 - 1 = k - 3 := by ring
  have e4 : k - 1 - 1 - 1 = k - 3 := by ring
  simp only [step, y3, y2, y1, P0, P1, P2, P3, e2, e3, e4]
  generalize A21 α = a; generalize A31 α β = a'; generalize A32 α β = a''
  generalize B1 α β = b; generalize B2 α β = b'; generalize B3 α β = b''
  ring

/-- A function that is affine in each of six variables is nonnegative on the cube
as soon as it is nonnegative at the 64 vertices. -/
lemma multilinear_nonneg (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (h1 : ∀ a b c d e f, F a b c d e f = (1-a) * F 0 b c d e f + a * F 1 b c d e f)
    (h2 : ∀ a b c d e f, F a b c d e f = (1-b) * F a 0 c d e f + b * F a 1 c d e f)
    (h3 : ∀ a b c d e f, F a b c d e f = (1-c) * F a b 0 d e f + c * F a b 1 d e f)
    (h4 : ∀ a b c d e f, F a b c d e f = (1-d) * F a b c 0 e f + d * F a b c 1 e f)
    (h5 : ∀ a b c d e f, F a b c d e f = (1-e) * F a b c d 0 f + e * F a b c d 1 f)
    (h6 : ∀ a b c d e f, F a b c d e f = (1-f) * F a b c d e 0 + f * F a b c d e 1)
    (hv : ∀ a b c d e f : ℝ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      (d = 0 ∨ d = 1) → (e = 0 ∨ e = 1) → (f = 0 ∨ f = 1) → 0 ≤ F a b c d e f)
    (a b c d e f : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1) : 0 ≤ F a b c d e f := by
  have key : ∀ x p q : ℝ, 0 ≤ x ∧ x ≤ 1 → 0 ≤ p → 0 ≤ q → 0 ≤ (1-x) * p + x * q := by
    intro x p q hx hp hq
    have : 0 ≤ 1 - x := by linarith [hx.2]
    have := hx.1
    positivity
  have s6 : ∀ a b c d e f : ℝ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      (d = 0 ∨ d = 1) → (e = 0 ∨ e = 1) → (0 ≤ f ∧ f ≤ 1) → 0 ≤ F a b c d e f := by
    intro a b c d e f ha hb hc hd he hf; rw [h6]
    exact key f _ _ hf (hv _ _ _ _ _ _ ha hb hc hd he (.inl rfl)) (hv _ _ _ _ _ _ ha hb hc hd he (.inr rfl))
  have s5 : ∀ a b c d e f : ℝ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      (d = 0 ∨ d = 1) → (0 ≤ e ∧ e ≤ 1) → (0 ≤ f ∧ f ≤ 1) → 0 ≤ F a b c d e f := by
    intro a b c d e f ha hb hc hd he hf; rw [h5]
    exact key e _ _ he (s6 _ _ _ _ _ _ ha hb hc hd (.inl rfl) hf) (s6 _ _ _ _ _ _ ha hb hc hd (.inr rfl) hf)
  have s4 : ∀ a b c d e f : ℝ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      (0 ≤ d ∧ d ≤ 1) → (0 ≤ e ∧ e ≤ 1) → (0 ≤ f ∧ f ≤ 1) → 0 ≤ F a b c d e f := by
    intro a b c d e f ha hb hc hd he hf; rw [h4]
    exact key d _ _ hd (s5 _ _ _ _ _ _ ha hb hc (.inl rfl) he hf) (s5 _ _ _ _ _ _ ha hb hc (.inr rfl) he hf)
  have s3 : ∀ a b c d e f : ℝ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (0 ≤ c ∧ c ≤ 1) →
      (0 ≤ d ∧ d ≤ 1) → (0 ≤ e ∧ e ≤ 1) → (0 ≤ f ∧ f ≤ 1) → 0 ≤ F a b c d e f := by
    intro a b c d e f ha hb hc hd he hf; rw [h3]
    exact key c _ _ hc (s4 _ _ _ _ _ _ ha hb (.inl rfl) hd he hf) (s4 _ _ _ _ _ _ ha hb (.inr rfl) hd he hf)
  have s2 : ∀ a b c d e f : ℝ, (a = 0 ∨ a = 1) → (0 ≤ b ∧ b ≤ 1) → (0 ≤ c ∧ c ≤ 1) →
      (0 ≤ d ∧ d ≤ 1) → (0 ≤ e ∧ e ≤ 1) → (0 ≤ f ∧ f ≤ 1) → 0 ≤ F a b c d e f := by
    intro a b c d e f ha hb hc hd he hf; rw [h2]
    exact key b _ _ hb (s3 _ _ _ _ _ _ ha (.inl rfl) hc hd he hf) (s3 _ _ _ _ _ _ ha (.inr rfl) hc hd he hf)
  rw [h1]
  exact key a _ _ ha (s2 _ _ _ _ _ _ (.inl rfl) hb hc hd he hf) (s2 _ _ _ _ _ _ (.inr rfl) hb hc hd he hf)


lemma sums (α β : ℝ) (a0 : α ≠ 0) (b0 : β ≠ 0) (n1 : α - β ≠ 0) (n2 : 3*α - 2 ≠ 0) :
    A21 α * A32 α β * B3 α β = 1/6 := by
  have n3 : α*3 - 2 ≠ 0 := by intro h; apply n2; linarith
  simp only [B3, A21, A32]; field_simp; try ring

lemma sum_half (α β : ℝ) (a0 : α ≠ 0) (b0 : β ≠ 0) (n1 : α - β ≠ 0) (n2 : 3*α - 2 ≠ 0) :
    A21 α * B2 α β + A31 α β * B3 α β + A32 α β * B3 α β = 1/2 := by
  have n3 : α*3 - 2 ≠ 0 := by intro h; apply n2; linarith
  simp only [B2, B3, A21, A31, A32]; field_simp; try ring


lemma sum_one (α β : ℝ) (a0 : α ≠ 0) (b0 : β ≠ 0) (n1 : α - β ≠ 0) (n2 : 3*α - 2 ≠ 0) :
    B1 α β + B2 α β + B3 α β = 1 := by
  have n3 : α*3 - 2 ≠ 0 := by intro h; apply n2; linarith
  simp only [B1, B2, B3, A21, A31, A32]; field_simp; try ring

lemma vert1_0 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) (a b c d e f : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    0 ≤ P0 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) a b c d e f := by
  have a0 : α ≠ 0 := by intro h; linarith
  have b0 : β ≠ 0 := by intro h; linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have q1 := sums α β a0 b0 n1 n2
  have q2 := sum_half α β a0 b0 n1 n2
  have q3 := sum_one α β a0 b0 n1 n2
  have w0 := v1_0 α β h1 h2 h3 h4
  have w1 := v1_1 α β h1 h2 h3 h4
  have w2 := v1_2 α β h1 h2 h3 h4
  have w3 := v1_3 α β h1 h2 h3 h4
  have w4 := v1_4 α β h1 h2 h3 h4
  have w5 := v1_5 α β h1 h2 h3 h4
  have w6 := v1_6 α β h1 h2 h3 h4
  have w7 := v1_7 α β h1 h2 h3 h4
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simp only [P0] <;> linarith
lemma vert1_1 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) (a b c d e f : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    0 ≤ P1 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) a b c d e f := by
  have a0 : α ≠ 0 := by intro h; linarith
  have b0 : β ≠ 0 := by intro h; linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have q1 := sums α β a0 b0 n1 n2
  have q2 := sum_half α β a0 b0 n1 n2
  have q3 := sum_one α β a0 b0 n1 n2
  have w8 := v1_8 α β h1 h2 h3 h4
  have w9 := v1_9 α β h1 h2 h3 h4
  have w10 := v1_10 α β h1 h2 h3 h4
  have w11 := v1_11 α β h1 h2 h3 h4
  have w12 := v1_12 α β h1 h2 h3 h4
  have w13 := v1_13 α β h1 h2 h3 h4
  have w14 := v1_14 α β h1 h2 h3 h4
  have w15 := v1_15 α β h1 h2 h3 h4
  have w16 := v1_16 α β h1 h2 h3 h4
  have w17 := v1_17 α β h1 h2 h3 h4
  have w18 := v1_18 α β h1 h2 h3 h4
  have w19 := v1_19 α β h1 h2 h3 h4
  have w20 := v1_20 α β h1 h2 h3 h4
  have w21 := v1_21 α β h1 h2 h3 h4
  have w22 := v1_22 α β h1 h2 h3 h4
  have w23 := v1_23 α β h1 h2 h3 h4
  have w24 := v1_24 α β h1 h2 h3 h4
  have w25 := v1_25 α β h1 h2 h3 h4
  have w26 := v1_26 α β h1 h2 h3 h4
  have w27 := v1_27 α β h1 h2 h3 h4
  have w28 := v1_28 α β h1 h2 h3 h4
  have w29 := v1_29 α β h1 h2 h3 h4
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simp only [P1] <;> linarith
lemma vert1_2 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) (a b c d e f : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    0 ≤ P2 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) a b c d e f := by
  have a0 : α ≠ 0 := by intro h; linarith
  have b0 : β ≠ 0 := by intro h; linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have q1 := sums α β a0 b0 n1 n2
  have q2 := sum_half α β a0 b0 n1 n2
  have q3 := sum_one α β a0 b0 n1 n2
  have w8 := v1_8 α β h1 h2 h3 h4
  have w30 := v1_30 α β h1 h2 h3 h4
  have w31 := v1_31 α β h1 h2 h3 h4
  have w32 := v1_32 α β h1 h2 h3 h4
  have w33 := v1_33 α β h1 h2 h3 h4
  have w34 := v1_34 α β h1 h2 h3 h4
  have w35 := v1_35 α β h1 h2 h3 h4
  have w36 := v1_36 α β h1 h2 h3 h4
  have w37 := v1_37 α β h1 h2 h3 h4
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simp only [P2] <;> linarith
lemma vert1_3 (α β : ℝ) (h1 : 1/2 ≤ α) (h2 : α < 2/3) (h3 : 2/3 ≤ β) (h4 : β ≤ 1 - α/2) (a b c d e f : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    0 ≤ P3 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) a b c d e f := by
  have a0 : α ≠ 0 := by intro h; linarith
  have b0 : β ≠ 0 := by intro h; linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have q1 := sums α β a0 b0 n1 n2
  have q2 := sum_half α β a0 b0 n1 n2
  have q3 := sum_one α β a0 b0 n1 n2
  have w8 := v1_8 α β h1 h2 h3 h4
  have w36 := v1_36 α β h1 h2 h3 h4
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simp only [P3] <;> linarith
lemma vert2_0 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) (a b c d e f : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    0 ≤ P0 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) a b c d e f := by
  have a0 : α ≠ 0 := by intro h; linarith
  have b0 : β ≠ 0 := by intro h; linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have q1 := sums α β a0 b0 n1 n2
  have q2 := sum_half α β a0 b0 n1 n2
  have q3 := sum_one α β a0 b0 n1 n2
  have w0 := v2_0 α β h1 h2 h3 h4
  have w1 := v2_1 α β h1 h2 h3 h4
  have w2 := v2_2 α β h1 h2 h3 h4
  have w3 := v2_3 α β h1 h2 h3 h4
  have w4 := v2_4 α β h1 h2 h3 h4
  have w5 := v2_5 α β h1 h2 h3 h4
  have w6 := v2_6 α β h1 h2 h3 h4
  have w7 := v2_7 α β h1 h2 h3 h4
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simp only [P0] <;> linarith
lemma vert2_1 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) (a b c d e f : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    0 ≤ P1 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) a b c d e f := by
  have a0 : α ≠ 0 := by intro h; linarith
  have b0 : β ≠ 0 := by intro h; linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have q1 := sums α β a0 b0 n1 n2
  have q2 := sum_half α β a0 b0 n1 n2
  have q3 := sum_one α β a0 b0 n1 n2
  have w8 := v2_8 α β h1 h2 h3 h4
  have w9 := v2_9 α β h1 h2 h3 h4
  have w10 := v2_10 α β h1 h2 h3 h4
  have w11 := v2_11 α β h1 h2 h3 h4
  have w12 := v2_12 α β h1 h2 h3 h4
  have w13 := v2_13 α β h1 h2 h3 h4
  have w14 := v2_14 α β h1 h2 h3 h4
  have w15 := v2_15 α β h1 h2 h3 h4
  have w16 := v2_16 α β h1 h2 h3 h4
  have w17 := v2_17 α β h1 h2 h3 h4
  have w18 := v2_18 α β h1 h2 h3 h4
  have w19 := v2_19 α β h1 h2 h3 h4
  have w20 := v2_20 α β h1 h2 h3 h4
  have w21 := v2_21 α β h1 h2 h3 h4
  have w22 := v2_22 α β h1 h2 h3 h4
  have w23 := v2_23 α β h1 h2 h3 h4
  have w24 := v2_24 α β h1 h2 h3 h4
  have w25 := v2_25 α β h1 h2 h3 h4
  have w26 := v2_26 α β h1 h2 h3 h4
  have w27 := v2_27 α β h1 h2 h3 h4
  have w28 := v2_28 α β h1 h2 h3 h4
  have w29 := v2_29 α β h1 h2 h3 h4
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simp only [P1] <;> linarith
lemma vert2_2 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) (a b c d e f : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    0 ≤ P2 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) a b c d e f := by
  have a0 : α ≠ 0 := by intro h; linarith
  have b0 : β ≠ 0 := by intro h; linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have q1 := sums α β a0 b0 n1 n2
  have q2 := sum_half α β a0 b0 n1 n2
  have q3 := sum_one α β a0 b0 n1 n2
  have w8 := v2_8 α β h1 h2 h3 h4
  have w30 := v2_30 α β h1 h2 h3 h4
  have w31 := v2_31 α β h1 h2 h3 h4
  have w32 := v2_32 α β h1 h2 h3 h4
  have w33 := v2_33 α β h1 h2 h3 h4
  have w34 := v2_34 α β h1 h2 h3 h4
  have w35 := v2_35 α β h1 h2 h3 h4
  have w36 := v2_36 α β h1 h2 h3 h4
  have w37 := v2_37 α β h1 h2 h3 h4
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simp only [P2] <;> linarith
lemma vert2_3 (α β : ℝ) (h1 : 2/3 < α) (h2 : α ≤ 1) (h3 : 1 - α/2 ≤ β) (h4 : β ≤ 2/3) (a b c d e f : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    0 ≤ P3 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) a b c d e f := by
  have a0 : α ≠ 0 := by intro h; linarith
  have b0 : β ≠ 0 := by intro h; linarith
  have n1 : α - β ≠ 0 := by intro h; linarith
  have n2 : 3*α - 2 ≠ 0 := by intro h; linarith
  have q1 := sums α β a0 b0 n1 n2
  have q2 := sum_half α β a0 b0 n1 n2
  have q3 := sum_one α β a0 b0 n1 n2
  have w8 := v2_8 α β h1 h2 h3 h4
  have w36 := v2_36 α β h1 h2 h3 h4
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simp only [P3] <;> linarith

lemma mem_cube {ξ : Fin 3 → ℤ → ℝ} (h : ∀ j k, 0 ≤ ξ j k ∧ ξ j k ≤ 1) (j k) : 0 ≤ ξ j k ∧ ξ j k ≤ 1 := h j k

/-- Sufficiency: in the bow-tie the step is positive for all ξ in the unit cube. -/
theorem positive_one (α β : ℝ) (hB : Bowtie α β) : PositiveUpTo α β 1 := by
  intro ξ hξ U hU k
  rw [step_eq]
  have g0 := multilinear_nonneg (P0 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β))
    (by intros; simp only [P0]; ring) (by intros; simp only [P0]; ring) (by intros; simp only [P0]; ring)
    (by intros; simp only [P0]; ring) (by intros; simp only [P0]; ring) (by intros; simp only [P0]; ring)
    (by rcases hB with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact vert1_0 α β h1 h2 h3 h4
        · exact vert2_0 α β h1 h2 h3 h4)
    _ _ _ _ _ _ (hξ 0 k) (hξ 0 (k-1)) (hξ 0 (k-2)) (hξ 1 k) (hξ 1 (k-1)) (hξ 2 k)
  have g1 := multilinear_nonneg (P1 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β))
    (by intros; simp only [P1]; ring) (by intros; simp only [P1]; ring) (by intros; simp only [P1]; ring)
    (by intros; simp only [P1]; ring) (by intros; simp only [P1]; ring) (by intros; simp only [P1]; ring)
    (by rcases hB with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact vert1_1 α β h1 h2 h3 h4
        · exact vert2_1 α β h1 h2 h3 h4)
    _ _ _ _ _ _ (hξ 0 k) (hξ 0 (k-1)) (hξ 0 (k-2)) (hξ 1 k) (hξ 1 (k-1)) (hξ 2 k)
  have g2 := multilinear_nonneg (P2 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β))
    (by intros; simp only [P2]; ring) (by intros; simp only [P2]; ring) (by intros; simp only [P2]; ring)
    (by intros; simp only [P2]; ring) (by intros; simp only [P2]; ring) (by intros; simp only [P2]; ring)
    (by rcases hB with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact vert1_2 α β h1 h2 h3 h4
        · exact vert2_2 α β h1 h2 h3 h4)
    _ _ _ _ _ _ (hξ 0 k) (hξ 0 (k-1)) (hξ 0 (k-2)) (hξ 1 k) (hξ 1 (k-1)) (hξ 2 k)
  have g3 := multilinear_nonneg (P3 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β))
    (by intros; simp only [P3]; ring) (by intros; simp only [P3]; ring) (by intros; simp only [P3]; ring)
    (by intros; simp only [P3]; ring) (by intros; simp only [P3]; ring) (by intros; simp only [P3]; ring)
    (by rcases hB with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact vert1_3 α β h1 h2 h3 h4
        · exact vert2_3 α β h1 h2 h3 h4)
    _ _ _ _ _ _ (hξ 0 k) (hξ 0 (k-1)) (hξ 0 (k-2)) (hξ 1 k) (hξ 1 (k-1)) (hξ 2 k)
  have := mul_nonneg g0 (hU k)
  have := mul_nonneg g1 (hU (k-1))
  have := mul_nonneg g2 (hU (k-2))
  have := mul_nonneg g3 (hU (k-3))
  linarith

/-- Reading off the coefficient of U(-2). -/
lemma P2_nonneg {α β δ : ℝ} (h : PositiveUpTo α β δ) (x10 x11 x12 x20 x21 x30 : ℝ)
    (h1 : 0 ≤ x10 ∧ x10 ≤ δ) (h2 : 0 ≤ x11 ∧ x11 ≤ δ) (h3 : 0 ≤ x12 ∧ x12 ≤ δ)
    (h4 : 0 ≤ x20 ∧ x20 ≤ δ) (h5 : 0 ≤ x21 ∧ x21 ≤ δ) (h6 : 0 ≤ x30 ∧ x30 ≤ δ) :
    0 ≤ P2 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) x10 x11 x12 x20 x21 x30 := by
  have hh := h (fun j k => ![if k = 0 then x10 else if k = -1 then x11 else x12,
      if k = 0 then x20 else x21, x30] j) (by
        intro j k; fin_cases j
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]; split_ifs <;> assumption
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; split_ifs <;> assumption
        · simpa using h6)
    (fun k => if k = -2 then 1 else 0) (by intro k; split_ifs <;> norm_num) 0
  rw [step_eq] at hh
  simpa using hh

/-- γ ≤ 1 for every method of the family. -/
lemma le_one_of_positive {α β δ : ℝ} (a0 : α ≠ 0) (b0 : β ≠ 0) (n1 : α ≠ β) (n2 : α ≠ 2/3)
    (hδ : 0 ≤ δ) (h : PositiveUpTo α β δ) : δ ≤ 1 := by
  by_contra hc
  push Not at hc
  have h2 := P2_nonneg h δ δ δ δ δ δ ⟨hδ, le_rfl⟩ ⟨hδ, le_rfl⟩ ⟨hδ, le_rfl⟩ ⟨hδ, le_rfl⟩ ⟨hδ, le_rfl⟩ ⟨hδ, le_rfl⟩
  have n1' : α - β ≠ 0 := sub_ne_zero.mpr n1
  have n2' : 3*α - 2 ≠ 0 := by intro h; apply n2; linarith
  have s1 := sums α β a0 b0 n1' n2'
  have s2 := sum_half α β a0 b0 n1' n2'
  have : P2 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) δ δ δ δ δ δ = δ^2 * (1 - δ) / 2 := by
    simp only [P2]; linear_combination (-3*δ^3) * s1 + δ^2 * s2
  rw [this] at h2
  have : 0 < δ^2 * (δ - 1) := mul_pos (by positivity) (by linarith)
  linarith

/-- Positivity for every δ < 1 passes to δ = 1. -/
lemma positive_limit {α β : ℝ} (h : ∀ δ, 0 ≤ δ → δ < 1 → PositiveUpTo α β δ) : PositiveUpTo α β 1 := by
  intro ξ hξ U hU k
  have hc : Continuous (fun t : ℝ => step α β (fun j k => t * ξ j k) U k) := by
    simp only [step, y3, y2, y1]; fun_prop
  have ht : Filter.Tendsto (fun t : ℝ => step α β (fun j k => t * ξ j k) U k) (nhdsWithin 1 (Set.Iio 1))
      (nhds (step α β (fun j k => 1 * ξ j k) U k)) := (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have : 0 ≤ step α β (fun j k => 1 * ξ j k) U k := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    refine h t ht.1.le ht.2 _ ?_ U hU k
    intro j k
    exact ⟨mul_nonneg ht.1.le (hξ j k).1, by nlinarith [(hξ j k).1, (hξ j k).2, ht.1]⟩
  simpa using this

/-- Necessity: positivity on the unit cube forces (α, β) into the bow-tie. -/
theorem bowtie_of_positive {α β : ℝ} (a0 : α ≠ 0) (b0 : β ≠ 0) (n1 : α ≠ β) (n2 : α ≠ 2/3)
    (h : PositiveUpTo α β 1) : Bowtie α β := by
  have z : (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1 := by norm_num
  have o : (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 := by norm_num
  have n1' : α - β ≠ 0 := sub_ne_zero.mpr n1
  have n2' : 3*α - 2 ≠ 0 := by intro h; apply n2; linarith
  have n3 : α*3 - 2 ≠ 0 := by intro h; apply n2; linarith
  have e1 : 0 ≤ 1/(6*α) := by
    have := P2_nonneg h 0 0 0 0 1 1 z z z z o o
    have q : P2 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) 0 0 0 0 1 1 = 1/(6*α) := by
      simp only [P2, B1, B2, B3, A21, A31, A32]; field_simp; try ring
    rwa [q] at this
  have e2 : 0 ≤ (1-α)/(6*α) := by
    have := P2_nonneg h 0 0 1 0 1 1 z z o z o o
    have q : P2 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) 0 0 1 0 1 1 = (1-α)/(6*α) := by
      simp only [P2, B1, B2, B3, A21, A31, A32]; field_simp; try ring
    rwa [q] at this
  have e3 : 0 ≤ (2*α-1)/(6*α) := by
    have := P2_nonneg h 0 1 0 1 0 1 z o z o z o
    have q : P2 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) 0 1 0 1 0 1 = (2*α-1)/(6*α) := by
      simp only [P2, B1, B2, B3, A21, A31, A32]; field_simp; try ring
    rwa [q] at this
  have e4 : 0 ≤ (2-3*β)/(6*(α-β)) := by
    have := P2_nonneg h 0 1 0 1 0 0 z o z o z z
    have q : P2 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) 0 1 0 1 0 0 = (2-3*β)/(6*(α-β)) := by
      simp only [P2, B1, B2, B3, A21, A31, A32]; field_simp; try ring
    rwa [q] at this
  have e5 : 0 ≤ (α+2*β-2)/(6*(α-β)) := by
    have := P2_nonneg h 0 1 1 0 1 1 z o o z o o
    have q : P2 (A21 α) (A31 α β) (A32 α β) (B1 α β) (B2 α β) (B3 α β) 0 1 1 0 1 1 = (α+2*β-2)/(6*(α-β)) := by
      simp only [P2, B1, B2, B3, A21, A31, A32]; field_simp; try ring
    rwa [q] at this
  have ha : 0 < α := by
    by_contra hc
    have : 1/(6*α) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
    have h0 : 1/(6*α) ≠ 0 := by positivity
    exact h0 (le_antisymm this e1)
  have e2' : 0 ≤ 1 - α := by
    by_contra hc
    have : (1-α)/(6*α) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  have e3' : 0 ≤ 2*α - 1 := by
    by_contra hc
    have : (2*α-1)/(6*α) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  rcases lt_or_gt_of_ne n1 with hl | hl
  · have e4' : 2 - 3*β ≤ 0 := by
      by_contra hc
      have : (2-3*β)/(6*(α-β)) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    have e5' : α + 2*β - 2 ≤ 0 := by
      by_contra hc
      have : (α+2*β-2)/(6*(α-β)) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    left
    refine ⟨by linarith, lt_of_le_of_ne (by linarith) n2, by linarith, by linarith⟩
  · have e4' : 0 ≤ 2 - 3*β := by
      by_contra hc
      have : (2-3*β)/(6*(α-β)) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    have e5' : 0 ≤ α + 2*β - 2 := by
      by_contra hc
      have : (α+2*β-2)/(6*(α-β)) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    right
    refine ⟨lt_of_le_of_ne (by linarith) (Ne.symm n2), by linarith, by linarith, by linarith⟩

lemma positive_mono {α β δ δ' : ℝ} (h : δ' ≤ δ) (hp : PositiveUpTo α β δ) : PositiveUpTo α β δ' :=
  fun ξ hξ => hp ξ (fun j k => ⟨(hξ j k).1, (hξ j k).2.trans h⟩)

/-- **Conjecture 1 of Fekete–Ketcheson–Lóczi, with its converse.**
For a generic ("Case I") ERK(3,3) method, γ = 1 exactly when (α, β) lies in the bow-tie. -/
theorem gamma_eq_one_iff (α β : ℝ) (a0 : α ≠ 0) (b0 : β ≠ 0) (n1 : α ≠ β) (n2 : α ≠ 2/3) :
    gammaCoeff α β = 1 ↔ Bowtie α β := by
  constructor
  · intro hg
    refine bowtie_of_positive a0 b0 n1 n2 (positive_limit ?_)
    intro δ h0 h1
    have hne : {δ : ℝ | 0 ≤ δ ∧ PositiveUpTo α β δ}.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      rw [gammaCoeff, he, Real.sSup_empty] at hg
      norm_num at hg
    obtain ⟨d, hd, hlt⟩ := exists_lt_of_lt_csSup hne (show δ < sSup _ by rw [gammaCoeff] at hg; rw [hg]; exact h1)
    exact positive_mono hlt.le hd.2
  · intro hB
    exact IsGreatest.csSup_eq ⟨⟨by norm_num, positive_one α β hB⟩,
      fun δ hδ => le_one_of_positive a0 b0 n1 n2 hδ.1 hδ.2⟩

/-- Points of the bow-tie are automatically generic, so Conjecture 1 needs no side conditions. -/
theorem conjecture_1 (α β : ℝ) (hB : Bowtie α β) : gammaCoeff α β = 1 := by
  refine (gamma_eq_one_iff α β ?_ ?_ ?_ ?_).mpr hB <;>
    rcases hB with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> intro h <;> linarith

/-- The tableau satisfies the four conditions for order three. -/
theorem order_conditions (α β : ℝ) (a0 : α ≠ 0) (b0 : β ≠ 0) (n1 : α ≠ β) (n2 : α ≠ 2/3) :
    B1 α β + B2 α β + B3 α β = 1 ∧ B2 α β * α + B3 α β * β = 1/2 ∧
    B2 α β * α^2 + B3 α β * β^2 = 1/3 ∧ B3 α β * A32 α β * A21 α = 1/6 := by
  have n1' : α - β ≠ 0 := sub_ne_zero.mpr n1
  have n2' : 3*α - 2 ≠ 0 := by intro h; apply n2; linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [B1, B2, B3, A21, A32] <;> field_simp <;> ring

end ERK33

#print axioms ERK33.gamma_eq_one_iff
#print axioms ERK33.conjecture_1
