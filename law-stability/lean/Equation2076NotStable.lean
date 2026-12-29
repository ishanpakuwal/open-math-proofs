import Mathlib
/-! Equation 2076 is not stable: AI-assisted proof (Claude). -/
namespace LawStability
class Magma (α : Type*) where
  op : α → α → α
infixl:65 " ◇ " => Magma.op
/-- Equation 2076 of the Equational Theories Project. -/
abbrev Equation2076 (G : Type*) [Magma G] := ∀ x y z : G, x = ((x ◇ y) ◇ z) ◇ (y ◇ z)

section
variable {M : Type*} [Magma M] [Finite M]

theorem inj_right (h : Equation2076 M) (y : M) : Function.Injective (fun x : M => x ◇ y) := by
  intro a b hab
  have hab' : a ◇ y = b ◇ y := hab
  rw [h a y y, h b y y, hab']

noncomputable def r (h : Equation2076 M) (y : M) : Equiv.Perm M :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj_right h y))

omit [Finite M] in
theorem dummy : True := trivial

@[simp] theorem r_apply (h : Equation2076 M) (y x : M) : r h y x = x ◇ y := rfl

theorem r_op (h : Equation2076 M) (y z : M) : r h (y ◇ z) = (r h z * r h y)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  ext x
  simp only [Equiv.Perm.mul_apply, r_apply, Equiv.Perm.one_apply]
  exact (h x y z).symm

theorem r_rel (h : Equation2076 M) (x z : M) : r h x = r h z * (r h x)⁻¹ * r h z := by
  conv_lhs => rw [h x z z]
  simp only [r_op]
  group

/-- A finite model of 2076 of odd size has an operation that ignores its second argument. -/
theorem odd_const (h : Equation2076 M) (hodd : Odd (Nat.card M)) (x y z : M) :
    x ◇ y = x ◇ z := by
  set e := x
  let S : Set (Equiv.Perm M) := Set.range fun z => r h z * (r h e)⁻¹
  have sq : ∀ a b, (r h a * (r h b)⁻¹) * (r h a * (r h b)⁻¹) = 1 := fun a b => by
    have := r_rel h b a
    calc _ = (r h a * (r h b)⁻¹ * r h a) * (r h b)⁻¹ := by group
      _ = 1 := by rw [← this]; group
  have sq' : ∀ a b, ((r h a)⁻¹ * r h b) * ((r h a)⁻¹ * r h b) = 1 := fun a b => by
    have := r_rel h a b
    calc _ = (r h a)⁻¹ * (r h b * (r h a)⁻¹ * r h b) := by group
      _ = 1 := by rw [← this]; group
  have inv_of_sq : ∀ g : Equiv.Perm M, g * g = 1 → g⁻¹ = g := fun g hg =>
    inv_eq_of_mul_eq_one_left hg
  have comm : ∀ s ∈ S, ∀ t ∈ S, s * t = t * s := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have h1 : (r h a * (r h e)⁻¹)⁻¹ = r h a * (r h e)⁻¹ := inv_of_sq _ (sq a e)
    have h2 : (r h b * (r h e)⁻¹)⁻¹ = r h b * (r h e)⁻¹ := inv_of_sq _ (sq b e)
    have h3 : ((r h a * (r h e)⁻¹)⁻¹ * (r h b * (r h e)⁻¹)) *
        ((r h a * (r h e)⁻¹)⁻¹ * (r h b * (r h e)⁻¹)) = 1 := by
      calc _ = r h e * (((r h a)⁻¹ * r h b) * ((r h a)⁻¹ * r h b)) * (r h e)⁻¹ := by group
        _ = 1 := by rw [sq']; group
    rw [h1] at h3
    have h4 := inv_of_sq _ h3
    rw [mul_inv_rev, h1, h2] at h4
    exact h4.symm
  let D := Subgroup.closure S
  have hD1 : D ≤ Subgroup.centralizer S := by
    rw [Subgroup.closure_le]
    intro s hs t ht
    exact comm t ht s hs
  have hD2 : ∀ g ∈ D, ∀ k ∈ D, g * k = k * g := by
    intro g hg
    have : D ≤ Subgroup.centralizer {g} := by
      rw [Subgroup.closure_le]
      intro s hs t ht
      rw [Set.mem_singleton_iff.mp ht]
      exact ((hD1 hg) s hs).symm
    intro k hk
    exact (this hk) g rfl
  have hD3 : ∀ g ∈ D, g * g = 1 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem s hs => obtain ⟨a, rfl⟩ := hs; exact sq a e
    | one => simp
    | mul a b ha hb h1 h2 =>
      calc a * b * (a * b) = a * (b * a) * b := by group
        _ = a * (a * b) * b := by rw [hD2 b hb a ha]
        _ = (a * a) * (b * b) := by group
        _ = 1 := by rw [h1, h2, one_mul]
    | inv a ha h1 => rw [← mul_inv_rev, h1, inv_one]
  have hp : IsPGroup 2 D := fun g => ⟨1, by
    ext1; simpa [pow_two] using congrArg (fun q => q) (hD3 g g.2)⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨p, hpf⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card M
    (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hodd)
  have hp' : ∀ a, r h a ((r h e)⁻¹ p) = p := fun a =>
    hpf ⟨r h a * (r h e)⁻¹, Subgroup.subset_closure ⟨a, rfl⟩⟩
  have hc : ∀ a b, r h a = r h b := by
    intro a b
    have h1 := r_op h ((r h e)⁻¹ p) a
    have h2 := r_op h ((r h e)⁻¹ p) b
    have e1 : ((r h e)⁻¹ p) ◇ a = p := hp' a
    have e2 : ((r h e)⁻¹ p) ◇ b = p := hp' b
    rw [e1] at h1; rw [e2] at h2
    have := h1.symm.trans h2
    exact mul_right_cancel (inv_injective this)
  exact congrArg (fun q : Equiv.Perm M => q x) (hc y z)
end

/-- The Boolean group with one extra element `none`. -/
abbrev Carrier (k : ℕ) := Option (Fin k → ZMod 2)

/-- `u ◇ v = u + v`, `u ◇ none = u`, `none ◇ y = none`. -/
def nearOp {k : ℕ} : Carrier k → Carrier k → Carrier k
  | some u, some v => some (u + v)
  | some u, none => some u
  | none, _ => none

theorem card_carrier (k : ℕ) : Fintype.card (Carrier k) = 2 ^ k + 1 := by
  simp [Carrier, ZMod.card]

/-- Assignments violating 2076 for a given operation. -/
def violations {α : Type*} [Fintype α] [DecidableEq α] (f : α → α → α) : Finset (α × α × α) :=
  Finset.univ.filter fun t => t.1 ≠ f (f (f t.1 t.2.1) t.2.2) (f t.2.1 t.2.2)

/-- Table entries on which two operations differ. -/
def differences {α : Type*} [Fintype α] [DecidableEq α] (f g : α → α → α) : Finset (α × α) :=
  Finset.univ.filter fun t => f t.1 t.2 ≠ g t.1 t.2

theorem violations_le (k : ℕ) :
    (violations (nearOp (k := k))).card ≤ (2 ^ k + 1) ^ 2 := by
  classical
  have hsub : violations (nearOp (k := k)) ⊆
      (Finset.univ : Finset (Carrier k × Carrier k)).image fun t => (t.1, none, t.2) := by
    rintro ⟨x, y, z⟩ ht
    simp only [violations, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    refine ⟨x, z, ?_⟩
    rcases x with _ | x
    · exact absurd rfl ht
    rcases y with _ | y
    · rfl
    exfalso; apply ht
    rcases z with _ | z
    · simp only [nearOp]; congr 1; ext i
      have := CharTwo.add_self_eq_zero (y i)
      simp [Pi.add_apply, add_assoc, this]
    · simp only [nearOp]; congr 1; ext i
      have h1 := CharTwo.add_self_eq_zero (y i)
      have h2 := CharTwo.add_self_eq_zero (z i)
      simp only [Pi.add_apply]; linear_combination -h1 - h2
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Finset.card_univ, Fintype.card_prod, card_carrier]; ring

/-- Every exact model of 2076 on the same carrier differs from `nearOp` in all but at most
`3 n` of the `n ^ 2` entries. -/
theorem far (k : ℕ) (hk : k ≠ 0) (g : Carrier k → Carrier k → Carrier k)
    (hg : ∀ x y z, x = g (g (g x y) z) (g y z)) :
    (2 ^ k + 1) ^ 2 ≤ (differences (nearOp (k := k)) g).card + 3 * (2 ^ k + 1) := by
  classical
  letI : Magma (Carrier k) := ⟨g⟩
  have hodd : Odd (Nat.card (Carrier k)) := by
    rw [Nat.card_eq_fintype_card, card_carrier]
    exact (Nat.even_pow.mpr ⟨even_two, hk⟩).add_one
  have hc : ∀ x y z, g x y = g x z := fun x y z => odd_const (M := Carrier k) hg hodd x y z
  have hagree : (Finset.univ.filter fun t : Carrier k × Carrier k =>
      ¬ nearOp t.1 t.2 ≠ g t.1 t.2).card ≤ 3 * (2 ^ k + 1) := by
    have hsub : (Finset.univ.filter fun t : Carrier k × Carrier k =>
      ¬ nearOp t.1 t.2 ≠ g t.1 t.2) ⊆
      ((Finset.univ : Finset (Carrier k)).image fun y => (none, y)) ∪
      ((Finset.univ : Finset (Carrier k)).image fun x => (x, none)) ∪
      ((Finset.univ : Finset (Carrier k)).image fun x =>
        (x, some ((g x none).getD 0 + x.getD 0))) := by
      rintro ⟨x, y⟩ ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ht
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      rcases x with _ | u
      · left; left; exact ⟨y, rfl, rfl⟩
      rcases y with _ | v
      · left; right; exact ⟨some u, rfl, rfl⟩
      right
      refine ⟨some u, rfl, ?_⟩
      rw [hc (some u) none (some v), ← ht]
      simp only [nearOp, Option.getD_some]; congr 1; ext i
      have h1 := CharTwo.add_self_eq_zero (u i)
      simp only [Pi.add_apply]; linear_combination h1
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ (2 ^ k + 1) + (2 ^ k + 1) + (2 ^ k + 1) := by
        rw [← card_carrier k, ← Finset.card_univ]
        gcongr <;> exact Finset.card_image_le
      _ = _ := by ring
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Carrier k × Carrier k)))
    (fun t => nearOp t.1 t.2 ≠ g t.1 t.2)
  rw [Finset.card_univ, Fintype.card_prod, card_carrier] at hsum
  unfold differences
  nlinarith

/-- Exact models exist at every size. -/
theorem exact_exists (α : Type*) : ∃ g : α → α → α, ∀ x y z, x = g (g (g x y) z) (g y z) :=
  ⟨fun x _ => x, fun _ _ _ => rfl⟩

/-- **Equation 2076 is not stable.**  For every `ε > 0` there are arbitrarily large finite sets
with an operation that violates 2076 on at most a fraction `ε` of the assignments, while every
operation on the same set that satisfies 2076 (one exists) differs from it on at least a fraction
`1 - ε` of the table. -/
theorem equation2076_not_stable (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (f : α → α → α),
      N ≤ Fintype.card α ∧
      ((violations f).card : ℝ) ≤ ε * (Fintype.card α : ℝ) ^ 3 ∧
      (∃ g : α → α → α, ∀ x y z, x = g (g (g x y) z) (g y z)) ∧
      ∀ g : α → α → α, (∀ x y z, x = g (g (g x y) z) (g y z)) →
        (1 - ε) * (Fintype.card α : ℝ) ^ 2 ≤ ((differences f g).card : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
  set k := N + m + 1
  have hk : (k : ℝ) < 2 ^ k + 1 := by
    have : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hb : 3 ≤ ε * (2 ^ k + 1) := by
    have h1 : (3 / ε) < 2 ^ k + 1 := hm.trans (lt_of_le_of_lt (by push_cast [k]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]) hk)
    rw [div_lt_iff₀ hε] at h1; linarith
  refine ⟨Carrier k, inferInstance, inferInstance, nearOp, ?_, ?_, exact_exists _, ?_⟩
  · rw [card_carrier]
    have : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  · rw [card_carrier]; push_cast
    have h1 : ((violations (nearOp (k := k))).card : ℝ) ≤ (2 ^ k + 1) ^ 2 := by
      exact_mod_cast violations_le k
    nlinarith [sq_nonneg ((2:ℝ) ^ k + 1)]
  · intro g hg
    rw [card_carrier]; push_cast
    have h1 : ((2:ℝ) ^ k + 1) ^ 2 ≤ (differences (nearOp (k := k)) g).card + 3 * (2 ^ k + 1) := by
      exact_mod_cast far k (by omega) g hg
    nlinarith [show (0:ℝ) < 2 ^ k + 1 by positivity]
end LawStability
#print axioms LawStability.equation2076_not_stable
