import Mathlib
/-! Equation 12, `x = x ◇ (y ◇ z)`, and Equation 387, `x ◇ y = (y ◇ y) ◇ x`, of the Equational
Theories Project are not stable, even if elements may be added or removed.
AI-assisted proof (Claude).
Main theorems: `Eq12.equation12_not_flexibly_stable`, `Eq387.equation387_not_flexibly_stable`. -/
namespace Eq387

/-- Equation 387 of the Equational Theories Project. -/
def Law {α : Type*} (f : α → α → α) : Prop := ∀ x y, f x y = f (f y y) x

/-- Every exact model, finite or not, is commutative. -/
theorem Law.comm {α : Type*} {g : α → α → α} (h : Law g) (x y : α) : g x y = g y x := by
  have h1 : ∀ y, g (g y y) (g y y) = g y y := fun y =>
    (h (g y y) y).symm.trans (h y y).symm
  have h2 : ∀ x y, g x (g y y) = g x y := fun x y => by
    rw [h x (g y y), h1, ← h x y]
  calc g x y = g (g y y) x := h x y
    _ = g (g y y) (g x x) := (h2 _ _).symm
    _ = g (g (g x x) (g x x)) (g y y) := h _ _
    _ = g (g x x) (g y y) := by rw [h1]
    _ = g (g x x) y := h2 _ _
    _ = g y x := (h y x).symm

theorem law_const {α : Type*} (c : α) : Law (fun _ _ : α => c) := fun _ _ => rfl

/-- The near model: `0 ◇ y = y`, `x ◇ x = 0`, and `x ◇ y = x` otherwise. -/
def op {n : ℕ} (x y : Fin (n + 1)) : Fin (n + 1) := if x = 0 then y else if x = y then 0 else x

theorem op_law {n : ℕ} (x y : Fin (n + 1)) (hx : x ≠ 0) (hxy : x ≠ y) : op x y = op (op y y) x := by
  have : op y y = 0 := by unfold op; split_ifs <;> simp_all
  rw [this]; simp [op, hx, hxy]

/-- Assignments at which the law fails. -/
def violations {M : Type*} [Fintype M] [DecidableEq M] (f : M → M → M) : Finset (M × M) :=
  Finset.univ.filter fun q => f q.1 q.2 ≠ f (f q.2 q.2) q.1

theorem violations_le (n : ℕ) : (violations (op (n := n))).card ≤ 2 * (n + 1) := by
  have : violations (op (n := n)) ⊆
      (Finset.univ.image fun y => ((0 : Fin (n + 1)), y)) ∪ Finset.univ.image fun x => (x, x) := by
    rintro ⟨x, y⟩ h
    have h := (Finset.mem_filter.mp h).2
    by_contra h'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
      not_or, not_exists, not_and] at h'
    exact h (op_law x y (fun e => h'.1 y e.symm rfl) (fun e => h'.2 x rfl e))
  refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin (n+1)))) (f := fun y => ((0 : Fin (n + 1)), y))
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin (n+1)))) (f := fun x => (x, x))
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

/-- Pairs at which the partial map `φ`, defined on `A`, fails to respect the operations. -/
def defect {M N : Type*} [Fintype M] [DecidableEq M] [DecidableEq N] (f : M → M → M)
    (g : N → N → N) (A : Finset M) (φ : M → N) : Finset (M × M) :=
  Finset.univ.filter fun q => ¬ (q.1 ∈ A ∧ q.2 ∈ A ∧ f q.1 q.2 ∈ A ∧ φ (f q.1 q.2) = g (φ q.1) (φ q.2))

theorem defect_ge (n : ℕ) {N : Type*} [DecidableEq N] (g : N → N → N) (hg : Law g)
    (A : Finset (Fin (n + 1))) (φ : Fin (n + 1) → N) (hφ : Set.InjOn φ A) :
    n * n ≤ 2 * (defect op g A φ).card + n := by
  set D := defect op g A φ
  -- off-diagonal pairs of nonzero elements
  let S : Finset (Fin (n + 1) × Fin (n + 1)) := (Finset.univ.filter fun x => x ≠ 0).offDiag
  have hS : S.card = n * n - n := by
    have : (Finset.univ.filter fun x : Fin (n + 1) => x ≠ 0).card = n := by
      rw [Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    rw [Finset.offDiag_card, this]
  have hsub : S ⊆ D ∪ D.map (Equiv.prodComm _ _).toEmbedding := by
    rintro ⟨x, y⟩ hxy
    simp only [S, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    obtain ⟨hx, hy, hne⟩ := hxy
    by_contra h
    rw [Finset.mem_union, not_or] at h
    have h1 : ∀ q, q ∉ D → q.1 ∈ A ∧ q.2 ∈ A ∧ op q.1 q.2 ∈ A ∧ φ (op q.1 q.2) = g (φ q.1) (φ q.2) := by
      intro q hq
      by_contra h'
      exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
    have h2 := h1 (x, y) h.1
    have h3 := h1 (y, x) (fun h' => h.2 (Finset.mem_map.mpr ⟨(y, x), h', rfl⟩))
    have e1 : op x y = x := by simp [op, hx, hne]
    have e2 : op y x = y := by simp [op, hy, hne.symm]
    simp only [e1, e2] at h2 h3
    exact hne (hφ h2.1 h2.2.1 (h2.2.2.2.trans ((hg.comm _ _).trans h3.2.2.2.symm)))
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_map, hS] at this
  omega

/-- **Equation 387 is not stable**, on the same set or after adding and removing elements.
For every `ε > 0` there are arbitrarily large finite sets with an operation violating the law on at
most a fraction `ε` of the pairs, such that for *every* model `N` of the law and every injective
partial map `φ` (defined on `A`) into `N`, `φ` fails to respect the operation on at least a
fraction `1/2 - ε` of all pairs. -/
theorem equation387_not_flexibly_stable (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∃ f : Fin n → Fin n → Fin n,
      ((violations f).card : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧
      ∀ (N : Type) [DecidableEq N] (g : N → N → N), Law g →
        ∀ (A : Finset (Fin n)) (φ : Fin n → N), Set.InjOn φ A →
          (1 / 2 - ε) * (n : ℝ) ^ 2 ≤ ((defect f g A φ).card : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk' : 2 < k * ε := by rwa [div_lt_iff₀ hε] at hk
  refine ⟨m + k + 1, by omega, op, ?_, ?_⟩
  · have h1 : ((violations (op (n := m + k))).card : ℝ) ≤ 2 * ((m + k : ℕ) + 1) := by
      exact_mod_cast violations_le (m + k)
    push_cast at h1 ⊢
    have : 2 ≤ ε * ((m : ℝ) + k + 1) := by nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m), (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  · intro N _ g hg A φ hφ
    have h1 : (((m + k : ℕ) : ℝ)) * (m + k : ℕ) ≤ 2 * (defect op g A φ).card + (m + k : ℕ) := by
      exact_mod_cast defect_ge (m + k) g hg A φ hφ
    push_cast at h1 ⊢
    have : 2 ≤ ε * ((m : ℝ) + k + 1) := by nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m), (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- Table entries on which two operations differ. -/
def differences {M : Type*} [Fintype M] [DecidableEq M] (f g : M → M → M) : Finset (M × M) :=
  Finset.univ.filter fun q => f q.1 q.2 ≠ g q.1 q.2

/-- The same-set version: exact models exist on the set, and all of them are far away. -/
theorem equation387_not_stable (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∃ f : Fin n → Fin n → Fin n,
      ((violations f).card : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧ (∃ g : Fin n → Fin n → Fin n, Law g) ∧
      ∀ g : Fin n → Fin n → Fin n, Law g →
        (1 / 2 - ε) * (n : ℝ) ^ 2 ≤ ((differences f g).card : ℝ) := by
  obtain ⟨n, h0, f, h1, h2⟩ := equation387_not_flexibly_stable ε hε (m + 1)
  refine ⟨n, by omega, f, h1, ⟨_, law_const ⟨0, by omega⟩⟩, fun g hg => ?_⟩
  have := h2 _ g hg Finset.univ id Function.injective_id.injOn
  simpa [defect, differences] using this
end Eq387
#print axioms Eq387.equation387_not_flexibly_stable
#print axioms Eq387.equation387_not_stable

namespace Eq12
open Eq387 (defect differences)

/-- Equation 12 of the Equational Theories Project. -/
def Law {α : Type*} (f : α → α → α) : Prop := ∀ x y z, x = f x (f y z)

/-- The only models are the left projections. -/
theorem Law.proj {α : Type*} {g : α → α → α} (h : Law g) (x y : α) : g x y = x := by
  conv_lhs => rw [h y y y]
  exact (h x y (g y y)).symm

theorem law_proj {α : Type*} : Law (fun x _ : α => x) := fun _ _ _ => rfl

/-- The near model: `x ◇ 0 = x`, and `x ◇ y = 0` otherwise. -/
def op {n : ℕ} (x y : Fin (n + 1)) : Fin (n + 1) := if y = 0 then x else 0

/-- Assignments at which the law fails. -/
def violations {M : Type*} [Fintype M] [DecidableEq M] (f : M → M → M) : Finset (M × M × M) :=
  Finset.univ.filter fun q => q.1 ≠ f q.1 (f q.2.1 q.2.2)

theorem violations_le (n : ℕ) : (violations (op (n := n))).card ≤ (n + 1) ^ 2 := by
  have : violations (op (n := n)) ⊆
      Finset.univ.image fun q : Fin (n + 1) × Fin (n + 1) => (q.1, q.2, (0 : Fin (n + 1))) := by
    rintro ⟨x, y, z⟩ h
    have h := (Finset.mem_filter.mp h).2
    refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, ?_⟩
    by_cases hz : z = 0
    · rw [hz]
    · exact absurd (by simp [op, hz]) h
  refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
  simp [pow_two]

theorem defect_ge (n : ℕ) {N : Type*} [DecidableEq N] (g : N → N → N) (hg : Law g)
    (A : Finset (Fin (n + 1))) (φ : Fin (n + 1) → N) (hφ : Set.InjOn φ A) :
    n * n ≤ (defect op g A φ).card := by
  have hs : ((Finset.univ.filter fun x : Fin (n + 1) => x ≠ 0) ×ˢ
      (Finset.univ.filter fun x : Fin (n + 1) => x ≠ 0)) ⊆ defect op g A φ := by
    rintro ⟨x, y⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨h1, -, h3, h4⟩
    have e : op x y = 0 := by simp [op, h.2]
    simp only [e] at h3 h4
    rw [hg.proj] at h4
    exact h.1 (hφ h1 h3 h4.symm)
  have := Finset.card_le_card hs
  have h1 : (Finset.univ.filter fun x : Fin (n + 1) => x ≠ 0).card = n := by
    rw [Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  rwa [Finset.card_product, h1] at this

/-- **Equation 12 is not stable**, on the same set or after adding and removing elements, in the
strongest possible way: the distance to every model tends to the whole table. -/
theorem equation12_not_flexibly_stable (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∃ f : Fin n → Fin n → Fin n,
      ((violations f).card : ℝ) ≤ ε * (n : ℝ) ^ 3 ∧
      ∀ (N : Type) [DecidableEq N] (g : N → N → N), Law g →
        ∀ (A : Finset (Fin n)) (φ : Fin n → N), Set.InjOn φ A →
          (1 - ε) * (n : ℝ) ^ 2 ≤ ((defect f g A φ).card : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk' : 2 < k * ε := by rwa [div_lt_iff₀ hε] at hk
  have h2 : 2 ≤ ε * (((m + k : ℕ) : ℝ) + 1) := by
    push_cast; nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  refine ⟨m + k + 1, by omega, op, ?_, ?_⟩
  · have h1 : ((violations (op (n := m + k))).card : ℝ) ≤ (((m + k : ℕ) : ℝ) + 1) ^ 2 := by
      exact_mod_cast violations_le (m + k)
    rw [Nat.cast_add_one]
    generalize ((m + k : ℕ) : ℝ) = r at *
    nlinarith [sq_nonneg (r + 1), mul_le_mul_of_nonneg_right h2 (sq_nonneg (r + 1))]
  · intro N _ g hg A φ hφ
    have h1 : (((m + k : ℕ) : ℝ)) * (m + k : ℕ) ≤ (defect op g A φ).card := by
      exact_mod_cast defect_ge (m + k) g hg A φ hφ
    rw [Nat.cast_add_one]
    have h3 : (0 : ℝ) ≤ ((m + k : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((m + k : ℕ) : ℝ) = r at *
    nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ r + 1)]

/-- The same-set version. -/
theorem equation12_not_stable (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∃ f : Fin n → Fin n → Fin n,
      ((violations f).card : ℝ) ≤ ε * (n : ℝ) ^ 3 ∧ (∃ g : Fin n → Fin n → Fin n, Law g) ∧
      ∀ g : Fin n → Fin n → Fin n, Law g →
        (1 - ε) * (n : ℝ) ^ 2 ≤ ((differences f g).card : ℝ) := by
  obtain ⟨n, h0, f, h1, h2⟩ := equation12_not_flexibly_stable ε hε m
  refine ⟨n, h0, f, h1, ⟨_, law_proj⟩, fun g hg => ?_⟩
  have := h2 _ g hg Finset.univ id Function.injective_id.injOn
  simpa [defect, differences] using this
end Eq12
#print axioms Eq12.equation12_not_flexibly_stable
#print axioms Eq12.equation12_not_stable
