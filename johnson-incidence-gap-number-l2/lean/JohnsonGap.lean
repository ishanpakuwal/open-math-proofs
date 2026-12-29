import Mathlib
open Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

theorem block (w : ℝ) (y xi xj xk xl : E) :
    2 * (w - 1) * (‖y - xi‖ ^ 2 + ‖y - xj‖ ^ 2 - (2 - w) * (‖y - xk‖ ^ 2 + ‖y - xl‖ ^ 2))
      = ‖(2 * (w - 1)) • y - xi - xj + (2 - w) • xk + (2 - w) • xl‖ ^ 2
        + (2 * (w - 1) * (‖xi‖ ^ 2 + ‖xj‖ ^ 2 - (2 - w) * (‖xk‖ ^ 2 + ‖xl‖ ^ 2))
          - ‖xi + xj - (2 - w) • xk - (2 - w) • xl‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm]
  ring_nf

theorem rest (w : ℝ) (hw : w ^ 2 = 3) (x0 x1 x2 x3 : E) :
    (2 * (w - 1) * (‖x0‖ ^ 2 + ‖x1‖ ^ 2 - (2 - w) * (‖x2‖ ^ 2 + ‖x3‖ ^ 2))
          - ‖x0 + x1 - (2 - w) • x2 - (2 - w) • x3‖ ^ 2)
    + (2 * (w - 1) * (‖x0‖ ^ 2 + ‖x2‖ ^ 2 - (2 - w) * (‖x1‖ ^ 2 + ‖x3‖ ^ 2))
          - ‖x0 + x2 - (2 - w) • x1 - (2 - w) • x3‖ ^ 2)
    + (2 * (w - 1) * (‖x0‖ ^ 2 + ‖x3‖ ^ 2 - (2 - w) * (‖x1‖ ^ 2 + ‖x2‖ ^ 2))
          - ‖x0 + x3 - (2 - w) • x1 - (2 - w) • x2‖ ^ 2)
    + (2 * (w - 1) * (‖x1‖ ^ 2 + ‖x2‖ ^ 2 - (2 - w) * (‖x0‖ ^ 2 + ‖x3‖ ^ 2))
          - ‖x1 + x2 - (2 - w) • x0 - (2 - w) • x3‖ ^ 2)
    + (2 * (w - 1) * (‖x1‖ ^ 2 + ‖x3‖ ^ 2 - (2 - w) * (‖x0‖ ^ 2 + ‖x2‖ ^ 2))
          - ‖x1 + x3 - (2 - w) • x0 - (2 - w) • x2‖ ^ 2)
    + (2 * (w - 1) * (‖x2‖ ^ 2 + ‖x3‖ ^ 2 - (2 - w) * (‖x0‖ ^ 2 + ‖x1‖ ^ 2))
          - ‖x2 + x3 - (2 - w) • x0 - (2 - w) • x1‖ ^ 2) = 0 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm]
  ring_nf
  rw [hw]
  ring_nf

/-- A gap realization of the Johnson incidence graph `J(q,t)` (Definition 3.3 of
Cohen-Addad–Karthik–Lee): the vertices are the `t`-subsets `T` and the `(t-1)`-subsets `S` of
`Fin q`, `S ~ T` iff `S ⊆ T`; every edge has length exactly `β > 0` and every non-edge length at
least `lam * β`. -/
def IsGapRealization {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (q t : ℕ)
    (τA τB : Finset (Fin q) → F) (lam β : ℝ) : Prop :=
  0 < β ∧ ∀ T S : Finset (Fin q), T.card = t → S.card = t - 1 →
    (S ⊆ T → ‖τA T - τB S‖ = β) ∧ (¬ S ⊆ T → lam * β ≤ ‖τA T - τB S‖)

/-- The gaps achievable in some finite-dimensional Euclidean space. -/
def gapSet (q t : ℕ) : Set ℝ :=
  {lam | ∃ n : ℕ, ∃ τA τB : Finset (Fin q) → EuclideanSpace ℝ (Fin n), ∃ β : ℝ,
    IsGapRealization q t τA τB lam β}

/-- The gap number `g₂(J(q,t))` (Definition 3.4), valued in `EReal` (it is `⊤` when there are
no non-edges). -/
noncomputable def g2 (q t : ℕ) : EReal := sSup ((fun x : ℝ => (x : EReal)) '' gapSet q t)

/-- `γ₂ = inf_{q ≥ t} g₂(J(q,t))` (Definition 3.10). -/
noncomputable def gamma2 : EReal := ⨅ (q : ℕ) (t : ℕ) (_ : t ≤ q), g2 q t

theorem sum_identity (w : ℝ) (hw : w ^ 2 = 3) (x : Fin 4 → E) (y : Fin 4 → Fin 4 → E) :
    2 * (w - 1) * (
      (‖y 0 1 - x 0‖ ^ 2 + ‖y 0 1 - x 1‖ ^ 2 - (2 - w) * (‖y 0 1 - x 2‖ ^ 2 + ‖y 0 1 - x 3‖ ^ 2))
      + (‖y 0 2 - x 0‖ ^ 2 + ‖y 0 2 - x 2‖ ^ 2 - (2 - w) * (‖y 0 2 - x 1‖ ^ 2 + ‖y 0 2 - x 3‖ ^ 2))
      + (‖y 0 3 - x 0‖ ^ 2 + ‖y 0 3 - x 3‖ ^ 2 - (2 - w) * (‖y 0 3 - x 1‖ ^ 2 + ‖y 0 3 - x 2‖ ^ 2))
      + (‖y 1 2 - x 1‖ ^ 2 + ‖y 1 2 - x 2‖ ^ 2 - (2 - w) * (‖y 1 2 - x 0‖ ^ 2 + ‖y 1 2 - x 3‖ ^ 2))
      + (‖y 1 3 - x 1‖ ^ 2 + ‖y 1 3 - x 3‖ ^ 2 - (2 - w) * (‖y 1 3 - x 0‖ ^ 2 + ‖y 1 3 - x 2‖ ^ 2))
      + (‖y 2 3 - x 2‖ ^ 2 + ‖y 2 3 - x 3‖ ^ 2 - (2 - w) * (‖y 2 3 - x 0‖ ^ 2 + ‖y 2 3 - x 1‖ ^ 2)))
    = ‖(2 * (w - 1)) • y 0 1 - x 0 - x 1 + (2 - w) • x 2 + (2 - w) • x 3‖ ^ 2
      + ‖(2 * (w - 1)) • y 0 2 - x 0 - x 2 + (2 - w) • x 1 + (2 - w) • x 3‖ ^ 2
      + ‖(2 * (w - 1)) • y 0 3 - x 0 - x 3 + (2 - w) • x 1 + (2 - w) • x 2‖ ^ 2
      + ‖(2 * (w - 1)) • y 1 2 - x 1 - x 2 + (2 - w) • x 0 + (2 - w) • x 3‖ ^ 2
      + ‖(2 * (w - 1)) • y 1 3 - x 1 - x 3 + (2 - w) • x 0 + (2 - w) • x 2‖ ^ 2
      + ‖(2 * (w - 1)) • y 2 3 - x 2 - x 3 + (2 - w) • x 0 + (2 - w) • x 1‖ ^ 2 := by
  have h := rest w hw (x 0) (x 1) (x 2) (x 3)
  have b01 := block w (y 0 1) (x 0) (x 1) (x 2) (x 3)
  have b02 := block w (y 0 2) (x 0) (x 2) (x 1) (x 3)
  have b03 := block w (y 0 3) (x 0) (x 3) (x 1) (x 2)
  have b12 := block w (y 1 2) (x 1) (x 2) (x 0) (x 3)
  have b13 := block w (y 1 3) (x 1) (x 3) (x 0) (x 2)
  have b23 := block w (y 2 3) (x 2) (x 3) (x 0) (x 1)
  linear_combination b01 + b02 + b03 + b12 + b13 + b23 + h

theorem j42_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (τA τB : Finset (Fin 4) → F) (lam β : ℝ) (h : IsGapRealization 4 2 τA τB lam β) :
    lam ≤ √(2 + √3) := by
  rcases le_or_gt lam 0 with hl | hl
  · exact hl.trans (Real.sqrt_nonneg _)
  obtain ⟨hβ, hR⟩ := h
  set x : Fin 4 → F := fun i => τB {i} with hx
  set y : Fin 4 → Fin 4 → F := fun i j => τA {i, j} with hy
  have edge : ∀ i j : Fin 4, i < j → ∀ k : Fin 4, (k = i ∨ k = j) → ‖y i j - x k‖ ^ 2 = β ^ 2 := by
    intro i j hij k hk
    have := (hR {i, j} {k} (by rw [Finset.card_pair hij.ne]) (by simp)).1
      (by rcases hk with rfl | rfl <;> simp)
    simp only [hx, hy]; rw [this]
  have non : ∀ i j : Fin 4, i < j → ∀ k : Fin 4, k ≠ i → k ≠ j →
      (lam * β) ^ 2 ≤ ‖y i j - x k‖ ^ 2 := by
    intro i j hij k hki hkj
    have := (hR {i, j} {k} (by rw [Finset.card_pair hij.ne]) (by simp)).2
      (by simp [Finset.singleton_subset_iff, hki, hkj])
    exact pow_le_pow_left₀ (by positivity) this 2
  set w := √3 with hwdef
  have hw : w ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have w1 : 1 < w := by rw [hwdef]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have w2 : w < 2 := by rw [hwdef, Real.sqrt_lt' (by norm_num)]; norm_num
  have id := sum_identity w hw x y
  have pos : 0 ≤ (2 * (w - 1)) * (
      (‖y 0 1 - x 0‖ ^ 2 + ‖y 0 1 - x 1‖ ^ 2 - (2 - w) * (‖y 0 1 - x 2‖ ^ 2 + ‖y 0 1 - x 3‖ ^ 2))
      + (‖y 0 2 - x 0‖ ^ 2 + ‖y 0 2 - x 2‖ ^ 2 - (2 - w) * (‖y 0 2 - x 1‖ ^ 2 + ‖y 0 2 - x 3‖ ^ 2))
      + (‖y 0 3 - x 0‖ ^ 2 + ‖y 0 3 - x 3‖ ^ 2 - (2 - w) * (‖y 0 3 - x 1‖ ^ 2 + ‖y 0 3 - x 2‖ ^ 2))
      + (‖y 1 2 - x 1‖ ^ 2 + ‖y 1 2 - x 2‖ ^ 2 - (2 - w) * (‖y 1 2 - x 0‖ ^ 2 + ‖y 1 2 - x 3‖ ^ 2))
      + (‖y 1 3 - x 1‖ ^ 2 + ‖y 1 3 - x 3‖ ^ 2 - (2 - w) * (‖y 1 3 - x 0‖ ^ 2 + ‖y 1 3 - x 2‖ ^ 2))
      + (‖y 2 3 - x 2‖ ^ 2 + ‖y 2 3 - x 3‖ ^ 2 - (2 - w) * (‖y 2 3 - x 0‖ ^ 2 + ‖y 2 3 - x 1‖ ^ 2))) := by
    rw [id]; positivity
  have hS : 0 ≤ (‖y 0 1 - x 0‖ ^ 2 + ‖y 0 1 - x 1‖ ^ 2 - (2 - w) * (‖y 0 1 - x 2‖ ^ 2 + ‖y 0 1 - x 3‖ ^ 2))
      + (‖y 0 2 - x 0‖ ^ 2 + ‖y 0 2 - x 2‖ ^ 2 - (2 - w) * (‖y 0 2 - x 1‖ ^ 2 + ‖y 0 2 - x 3‖ ^ 2))
      + (‖y 0 3 - x 0‖ ^ 2 + ‖y 0 3 - x 3‖ ^ 2 - (2 - w) * (‖y 0 3 - x 1‖ ^ 2 + ‖y 0 3 - x 2‖ ^ 2))
      + (‖y 1 2 - x 1‖ ^ 2 + ‖y 1 2 - x 2‖ ^ 2 - (2 - w) * (‖y 1 2 - x 0‖ ^ 2 + ‖y 1 2 - x 3‖ ^ 2))
      + (‖y 1 3 - x 1‖ ^ 2 + ‖y 1 3 - x 3‖ ^ 2 - (2 - w) * (‖y 1 3 - x 0‖ ^ 2 + ‖y 1 3 - x 2‖ ^ 2))
      + (‖y 2 3 - x 2‖ ^ 2 + ‖y 2 3 - x 3‖ ^ 2 - (2 - w) * (‖y 2 3 - x 0‖ ^ 2 + ‖y 2 3 - x 1‖ ^ 2)) := by
    by_contra hc; push Not at hc
    have : (2 * (w - 1)) * ((‖y 0 1 - x 0‖ ^ 2 + ‖y 0 1 - x 1‖ ^ 2 - (2 - w) * (‖y 0 1 - x 2‖ ^ 2 + ‖y 0 1 - x 3‖ ^ 2))
      + (‖y 0 2 - x 0‖ ^ 2 + ‖y 0 2 - x 2‖ ^ 2 - (2 - w) * (‖y 0 2 - x 1‖ ^ 2 + ‖y 0 2 - x 3‖ ^ 2))
      + (‖y 0 3 - x 0‖ ^ 2 + ‖y 0 3 - x 3‖ ^ 2 - (2 - w) * (‖y 0 3 - x 1‖ ^ 2 + ‖y 0 3 - x 2‖ ^ 2))
      + (‖y 1 2 - x 1‖ ^ 2 + ‖y 1 2 - x 2‖ ^ 2 - (2 - w) * (‖y 1 2 - x 0‖ ^ 2 + ‖y 1 2 - x 3‖ ^ 2))
      + (‖y 1 3 - x 1‖ ^ 2 + ‖y 1 3 - x 3‖ ^ 2 - (2 - w) * (‖y 1 3 - x 0‖ ^ 2 + ‖y 1 3 - x 2‖ ^ 2))
      + (‖y 2 3 - x 2‖ ^ 2 + ‖y 2 3 - x 3‖ ^ 2 - (2 - w) * (‖y 2 3 - x 0‖ ^ 2 + ‖y 2 3 - x 1‖ ^ 2))) < 0 := mul_neg_of_pos_of_neg (by linarith) hc
    linarith
  rw [edge 0 1 (by decide) 0 (Or.inl rfl), edge 0 1 (by decide) 1 (Or.inr rfl), edge 0 2 (by decide) 0 (Or.inl rfl), edge 0 2 (by decide) 2 (Or.inr rfl), edge 0 3 (by decide) 0 (Or.inl rfl), edge 0 3 (by decide) 3 (Or.inr rfl), edge 1 2 (by decide) 1 (Or.inl rfl), edge 1 2 (by decide) 2 (Or.inr rfl), edge 1 3 (by decide) 1 (Or.inl rfl), edge 1 3 (by decide) 3 (Or.inr rfl), edge 2 3 (by decide) 2 (Or.inl rfl), edge 2 3 (by decide) 3 (Or.inr rfl)] at hS
  have := non 0 1 (by decide) 2 (by decide) (by decide)
  have := non 0 1 (by decide) 3 (by decide) (by decide)
  have := non 0 2 (by decide) 1 (by decide) (by decide)
  have := non 0 2 (by decide) 3 (by decide) (by decide)
  have := non 0 3 (by decide) 1 (by decide) (by decide)
  have := non 0 3 (by decide) 2 (by decide) (by decide)
  have := non 1 2 (by decide) 0 (by decide) (by decide)
  have := non 1 2 (by decide) 3 (by decide) (by decide)
  have := non 1 3 (by decide) 0 (by decide) (by decide)
  have := non 1 3 (by decide) 2 (by decide) (by decide)
  have := non 2 3 (by decide) 0 (by decide) (by decide)
  have := non 2 3 (by decide) 1 (by decide) (by decide)
  have hb2 : 0 < β ^ 2 := by positivity
  have hz : 0 < 2 - w := by linarith
  have eq1 : (β ^ 2 + β ^ 2 - (2 - w) * (‖y 0 1 - x 2‖ ^ 2 + ‖y 0 1 - x 3‖ ^ 2)) + (β ^ 2 + β ^ 2 - (2 - w) * (‖y 0 2 - x 1‖ ^ 2 + ‖y 0 2 - x 3‖ ^ 2)) + (β ^ 2 + β ^ 2 - (2 - w) * (‖y 0 3 - x 1‖ ^ 2 + ‖y 0 3 - x 2‖ ^ 2)) + (β ^ 2 + β ^ 2 - (2 - w) * (‖y 1 2 - x 0‖ ^ 2 + ‖y 1 2 - x 3‖ ^ 2)) + (β ^ 2 + β ^ 2 - (2 - w) * (‖y 1 3 - x 0‖ ^ 2 + ‖y 1 3 - x 2‖ ^ 2)) + (β ^ 2 + β ^ 2 - (2 - w) * (‖y 2 3 - x 0‖ ^ 2 + ‖y 2 3 - x 1‖ ^ 2)) = 12 * β ^ 2 - (2 - w) * (‖y 0 1 - x 2‖ ^ 2 + ‖y 0 1 - x 3‖ ^ 2 + ‖y 0 2 - x 1‖ ^ 2 + ‖y 0 2 - x 3‖ ^ 2 + ‖y 0 3 - x 1‖ ^ 2 + ‖y 0 3 - x 2‖ ^ 2 + ‖y 1 2 - x 0‖ ^ 2 + ‖y 1 2 - x 3‖ ^ 2 + ‖y 1 3 - x 0‖ ^ 2 + ‖y 1 3 - x 2‖ ^ 2 + ‖y 2 3 - x 0‖ ^ 2 + ‖y 2 3 - x 1‖ ^ 2) := by ring
  have hS' : (2 - w) * (‖y 0 1 - x 2‖ ^ 2 + ‖y 0 1 - x 3‖ ^ 2 + ‖y 0 2 - x 1‖ ^ 2 + ‖y 0 2 - x 3‖ ^ 2 + ‖y 0 3 - x 1‖ ^ 2 + ‖y 0 3 - x 2‖ ^ 2 + ‖y 1 2 - x 0‖ ^ 2 + ‖y 1 2 - x 3‖ ^ 2 + ‖y 1 3 - x 0‖ ^ 2 + ‖y 1 3 - x 2‖ ^ 2 + ‖y 2 3 - x 0‖ ^ 2 + ‖y 2 3 - x 1‖ ^ 2) ≤ 12 * β ^ 2 := by linarith
  have hN : 12 * (lam * β) ^ 2 ≤ ‖y 0 1 - x 2‖ ^ 2 + ‖y 0 1 - x 3‖ ^ 2 + ‖y 0 2 - x 1‖ ^ 2 + ‖y 0 2 - x 3‖ ^ 2 + ‖y 0 3 - x 1‖ ^ 2 + ‖y 0 3 - x 2‖ ^ 2 + ‖y 1 2 - x 0‖ ^ 2 + ‖y 1 2 - x 3‖ ^ 2 + ‖y 1 3 - x 0‖ ^ 2 + ‖y 1 3 - x 2‖ ^ 2 + ‖y 2 3 - x 0‖ ^ 2 + ‖y 2 3 - x 1‖ ^ 2 := by linarith
  have key : (2 - w) * (12 * (lam * β) ^ 2) ≤ 12 * β ^ 2 :=
    (mul_le_mul_of_nonneg_left hN hz.le).trans hS'
  have key2 : (2 - w) * lam ^ 2 ≤ 1 := by
    have e : (2 - w) * (12 * (lam * β) ^ 2) = ((2 - w) * lam ^ 2) * (12 * β ^ 2) := by ring
    rw [e] at key
    have : ((2 - w) * lam ^ 2) * (12 * β ^ 2) ≤ 1 * (12 * β ^ 2) := by rw [one_mul]; exact key
    exact le_of_mul_le_mul_right this (by positivity)
  have key3 : lam ^ 2 ≤ 2 + w := by
    have h1 : (2 + w) * (2 - w) = 1 := by
      have : (2 + w) * (2 - w) = 4 - w ^ 2 := by ring
      rw [this, hw]; norm_num
    have := mul_le_mul_of_nonneg_left key2 (by linarith : (0:ℝ) ≤ 2 + w)
    calc lam ^ 2 = (2 + w) * ((2 - w) * lam ^ 2) := by rw [← mul_assoc, h1, one_mul]
      _ ≤ (2 + w) * 1 := this
      _ = 2 + w := mul_one _
  exact Real.le_sqrt_of_sq_le key3

theorem g2_J42_le : g2 4 2 ≤ ((√(2 + √3) : ℝ) : EReal) := by
  apply sSup_le
  rintro _ ⟨lam, ⟨n, τA, τB, β, h⟩, rfl⟩
  exact EReal.coe_le_coe_iff.2 (j42_le τA τB lam β h)

theorem sqrt_lt_two : √(2 + √3) < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  have : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- **Open Problem 5.3 of Cohen-Addad–Karthik–Lee, answered: no.** -/
theorem not_gamma2_ge_two : ¬ ((2 : EReal) ≤ gamma2) := by
  intro h
  have h1 : gamma2 ≤ g2 4 2 := (iInf_le _ 4).trans ((iInf_le _ 2).trans (iInf_le _ (by norm_num)))
  have h2 := (h.trans h1).trans g2_J42_le
  have h3 : ((√(2 + √3) : ℝ) : EReal) < ((2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 sqrt_lt_two
  have e : ((2 : ℝ) : EReal) = 2 := rfl
  rw [e] at h3
  exact absurd (h2.trans_lt h3) (lt_irrefl _)
