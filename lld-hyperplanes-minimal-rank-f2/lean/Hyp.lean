import Mathlib

/-!
# Hyperplanes of locally linearly dependent operator spaces over 𝔽₂

C. de Seguins Pazzis, "On the minimal rank in non-reflexive operator spaces over finite
fields", Linear Algebra Appl. 462 (2014), arXiv 1406.3367, p. 4: "We do not know whether
the upper bound 2n − 2 in Theorem 1.4 holds for linear hyperplanes of locally linearly
dependent spaces as well (with n ≥ 2)."  See also arXiv 1306.1845, Section 4.4 (fields with
fewer than n + 1 elements).  For #K > n the bound is Meshulam–Šemrl's theorem.

Answer: no.  Over 𝔽₂, for every n ≥ 2 there is an (n+1)-dimensional LLD operator space
with a hyperplane in which every nonzero operator has rank 2n − 1.
-/

noncomputable section

namespace Hyp

set_option linter.unusedSectionVars false

open Module

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- `S` is locally linearly dependent: every vector is annihilated by a nonzero operator of `S`. -/
def LLD (S : Submodule K (U →ₗ[K] V)) : Prop :=
  ∀ x : U, ∃ f ∈ S, f ≠ 0 ∧ f x = 0

/-- "mrk T ≤ r": some nonzero element of `T` has rank at most `r`. -/
def MrkLE (T : Submodule K (U →ₗ[K] V)) (r : ℕ) : Prop :=
  ∃ f ∈ T, f ≠ 0 ∧ finrank K (LinearMap.range f) ≤ r

section Construction

variable (k : ℕ) [NeZero k]

local notation "F" => GaloisField 2 k

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma two_eq_zero : (2 : F) = 0 := CharP.ofNat_eq_zero' F 2 2 (dvd_refl 2)

lemma frob_add (a b : F) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have := two_eq_zero k; linear_combination a * b * this

lemma cmap_sq (c : ZMod 2) : (algebraMap (ZMod 2) F c) ^ 2 = algebraMap (ZMod 2) F c := by
  rw [← map_pow, ZMod.pow_card]

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl

/-- The line spanned by `1` in `F`, and the quotient `W = F / ⟨1⟩`. -/
abbrev E : Submodule (ZMod 2) F := Submodule.span (ZMod 2) {(1 : F)}

abbrev W := F ⧸ E k

abbrev ψ : F →ₗ[ZMod 2] W k := (E k).mkQ

lemma mem_E (z : F) : z ∈ E k ↔ z = 0 ∨ z = 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod2_cases c with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- `L'(a)(x, y) = (a x, ψ(a y + a² x))`. -/
def op (a : F) : (F × F) →ₗ[ZMod 2] (F × W k) where
  toFun v := (a * v.1, ψ k (a * v.2 + a ^ 2 * v.1))
  map_add' v w := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]; ring
    · simp only [Prod.fst_add, Prod.snd_add, ← map_add]; congr 1; ring
  map_smul' r v := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, RingHom.id_apply]
      simp only [Algebra.smul_def]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, ← map_smul]
      congr 1; simp only [Algebra.smul_def]; ring

/-- `g(x, y) = (y, 0)`. -/
def g : (F × F) →ₗ[ZMod 2] (F × W k) where
  toFun v := (v.2, 0)
  map_add' v w := by simp
  map_smul' r v := by simp

/-- `Φ(a, c) = L'(a) + c g`. -/
def Φ : (F × ZMod 2) →ₗ[ZMod 2] ((F × F) →ₗ[ZMod 2] (F × W k)) where
  toFun p := op k p.1 + p.2 • g k
  map_add' p q := by
    refine LinearMap.ext fun v => Prod.ext ?_ ?_
    · simp only [op, g, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.fst_add, Prod.smul_fst, Prod.snd_add, add_smul]; ring
    · simp only [op, g, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero,
        ← map_add, frob_add]
      congr 1; ring
  map_smul' r p := by
    refine LinearMap.ext fun v => Prod.ext ?_ ?_
    · simp only [op, g, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, RingHom.id_apply,
        smul_eq_mul, mul_smul, smul_add]
      simp only [Algebra.smul_def]; ring
    · simp only [op, g, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd, Prod.snd_add, RingHom.id_apply,
        smul_eq_mul, smul_zero, add_zero, ← map_smul]
      congr 1
      simp only [Algebra.smul_def, mul_pow]
      have h := cmap_sq k r
      linear_combination (v.1 * p.1 ^ 2) * h

lemma Φ_apply (a : F) (c : ZMod 2) (v : F × F) :
    Φ k (a, c) v = (a * v.1 + algebraMap (ZMod 2) F c * v.2, ψ k (a * v.2 + a ^ 2 * v.1)) := by
  simp only [Φ, op, g, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, Algebra.smul_def]

lemma Φ_injective : Function.Injective (Φ k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, c⟩ h
  have h1 := congrArg Prod.fst (LinearMap.congr_fun h ((1 : F), (0 : F)))
  simp only [Φ_apply, mul_one, mul_zero, add_zero, LinearMap.zero_apply, Prod.fst_zero] at h1
  subst h1
  have h2 := congrArg Prod.fst (LinearMap.congr_fun h ((0 : F), (1 : F)))
  simp only [Φ_apply, mul_one, mul_zero, zero_add, LinearMap.zero_apply,
    Prod.fst_zero] at h2
  rcases zmod2_cases c with rfl | rfl <;> simp_all

/-- The ambient LLD space `S` and its hyperplane `T`. -/
def S : Submodule (ZMod 2) ((F × F) →ₗ[ZMod 2] (F × W k)) := LinearMap.range (Φ k)

def T : Submodule (ZMod 2) ((F × F) →ₗ[ZMod 2] (F × W k)) :=
  LinearMap.range ((Φ k).comp (LinearMap.inl (ZMod 2) F (ZMod 2)))

lemma T_le_S : T k ≤ S k := by
  rintro f ⟨a, rfl⟩; exact ⟨_, rfl⟩

lemma finrank_S : finrank (ZMod 2) (S k) = k + 1 := by
  rw [S, LinearMap.finrank_range_of_inj (Φ_injective k), finrank_prod,
    GaloisField.finrank 2 (NeZero.ne k), finrank_self]

lemma finrank_T : finrank (ZMod 2) (T k) = k := by
  have hinj : Function.Injective ((Φ k).comp (LinearMap.inl (ZMod 2) F (ZMod 2))) := by
    intro a b h
    have := Φ_injective k h
    simpa using congrArg Prod.fst this
  rw [T, LinearMap.finrank_range_of_inj hinj, GaloisField.finrank 2 (NeZero.ne k)]

lemma Φ_ne_zero (p : F × ZMod 2) (hp : p ≠ 0) : Φ k p ≠ 0 := by
  intro h; exact hp (Φ_injective k (by rw [h, map_zero]))

lemma S_LLD : LLD (S k) := by
  rintro ⟨x, y⟩
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy
      exact ⟨Φ k (0, 1), ⟨_, rfl⟩, Φ_ne_zero k _ (by simp [Prod.ext_iff]), map_zero _⟩
    · refine ⟨Φ k (y⁻¹, 0), ⟨_, rfl⟩, Φ_ne_zero k _ (by simp [Prod.ext_iff, hy]), ?_⟩
      rw [Φ_apply]
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_zero, map_zero, zero_mul, mul_zero, add_zero, inv_mul_cancel₀ hy]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_E k 1).mpr (Or.inr rfl))
  · refine ⟨Φ k (y / x, 1), ⟨_, rfl⟩, Φ_ne_zero k _ (by simp [Prod.ext_iff]), ?_⟩
    rw [Φ_apply]
    have h2 := two_eq_zero k
    refine Prod.ext ?_ ?_
    · simp only [map_one, one_mul, Prod.fst_zero]
      rw [div_mul_cancel₀ y hx]; linear_combination y * h2
    · simp only [Prod.snd_zero]
      have : y / x * y + (y / x) ^ 2 * x = 0 := by
        field_simp; linear_combination y ^ 2 * h2
      rw [this, map_zero]

lemma ker_op (a : F) (ha : a ≠ 0) :
    LinearMap.ker (op k a) = Submodule.span (ZMod 2) {((0 : F), a⁻¹)} := by
  ext ⟨x, y⟩
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  simp only [op, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hx : x = 0 := (mul_eq_zero.mp h1).resolve_left ha
    subst hx
    simp only [mul_zero, add_zero] at h2
    rcases (mem_E k _).mp ((Submodule.Quotient.mk_eq_zero _).mp h2) with h | h
    · refine ⟨0, ?_⟩
      have : y = 0 := (mul_eq_zero.mp h).resolve_left ha
      simp [this, Prod.ext_iff]
    · refine ⟨1, ?_⟩
      have : y = a⁻¹ := by field_simp; linear_combination h
      simp [this]
  · rintro ⟨c, hc⟩
    have hx : x = 0 := by have := congrArg Prod.fst hc; simpa using this.symm
    have hy : y = c • a⁻¹ := (congrArg Prod.snd hc).symm
    subst hx hy
    rcases zmod2_cases c with rfl | rfl
    · simp
    · simp only [one_smul, mul_zero, add_zero, mul_inv_cancel₀ ha]
      refine Prod.ext (by simp) ?_
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_E k 1).mpr (Or.inr rfl))

lemma finrank_W : finrank (ZMod 2) (W k) = k - 1 := by
  have h := Submodule.finrank_quotient_add_finrank (E k)
  rw [GaloisField.finrank 2 (NeZero.ne k), finrank_span_singleton one_ne_zero] at h
  show finrank (ZMod 2) (F ⧸ E k) = k - 1
  omega

lemma rank_of_mem_T (f) (hf : f ∈ T k) (h0 : f ≠ 0) :
    finrank (ZMod 2) (LinearMap.range f) = 2 * k - 1 := by
  obtain ⟨a, rfl⟩ := hf
  have ha : a ≠ 0 := by rintro rfl; exact h0 (map_zero _)
  have hf : (Φ k).comp (LinearMap.inl (ZMod 2) F (ZMod 2)) a = op k a := by
    simp [Φ]
  rw [hf]
  have h := LinearMap.finrank_range_add_finrank_ker (op k a)
  rw [ker_op k a ha, finrank_span_singleton (by simp [Prod.ext_iff, ha]), finrank_prod,
    GaloisField.finrank 2 (NeZero.ne k)] at h
  omega

end Construction

/-- Main theorem: over `𝔽₂`, for every `n ≥ 2` there is an `(n+1)`-dimensional LLD operator
space `S` between finite-dimensional spaces with a hyperplane `T` (an `n`-dimensional
subspace) in which every nonzero operator has rank exactly `2n - 1`. -/
theorem exists_LLD_hyperplane (n : ℕ) (hn : 2 ≤ n) :
    ∃ (U V : Type) (_ : AddCommGroup U) (_ : Module (ZMod 2) U) (_ : AddCommGroup V)
      (_ : Module (ZMod 2) V) (_ : FiniteDimensional (ZMod 2) U)
      (_ : FiniteDimensional (ZMod 2) V) (S T : Submodule (ZMod 2) (U →ₗ[ZMod 2] V)),
      finrank (ZMod 2) S = n + 1 ∧ LLD S ∧ T ≤ S ∧ finrank (ZMod 2) T = n ∧
      ∀ f ∈ T, f ≠ 0 → finrank (ZMod 2) (LinearMap.range f) = 2 * n - 1 := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨GaloisField 2 n × GaloisField 2 n, GaloisField 2 n × W n,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    S n, T n, finrank_S n, S_LLD n, T_le_S n, finrank_T n, rank_of_mem_T n⟩

/-- The answer to de Seguins Pazzis's question: over `𝔽₂` the bound `2n - 2` does NOT hold
for hyperplanes of `(n+1)`-dimensional LLD spaces, for any `n ≥ 2`. -/
theorem answer (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∀ (U V : Type) [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V]
      [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) U] [FiniteDimensional (ZMod 2) V]
      (S T : Submodule (ZMod 2) (U →ₗ[ZMod 2] V)),
      finrank (ZMod 2) S = n + 1 → LLD S → T ≤ S → finrank (ZMod 2) T = n →
      MrkLE T (2 * n - 2) := by
  intro H
  obtain ⟨U, V, i1, i2, i3, i4, i5, i6, S, T, hS, hL, hTS, hT, hrank⟩ :=
    exists_LLD_hyperplane n hn
  obtain ⟨f, hf, h0, hle⟩ := H U V S T hS hL hTS hT
  rw [hrank f hf h0] at hle
  omega

end Hyp

end

#print axioms Hyp.answer
