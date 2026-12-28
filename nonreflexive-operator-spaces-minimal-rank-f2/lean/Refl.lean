import Mathlib

/-!
# de Seguins Pazzis's question on non-reflexive operator spaces over finite fields

C. de Seguins Pazzis, "On the minimal rank in non-reflexive operator spaces over
finite fields", Linear Algebra Appl. 462 (2014) 126–132 (arXiv 1406.3367).
Theorem 1.4: mrk S ≤ 2n-2 for every non-reflexive n-dimensional operator space.
Theorem 1.2: mrk S ≤ 2n-3 over a finite field K with #K > n ≥ 3.
Question: does mrk S ≤ 2n-3 hold for arbitrary finite fields when n ≥ 3?

Answer: no.  Over 𝔽₂, for every n ≥ 2 there is a non-reflexive n-dimensional operator
space all of whose nonzero elements have rank 2n-2.
-/

noncomputable section

namespace Refl

set_option linter.unusedSectionVars false

open Module

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- The reflexive closure of an operator space (paper, Section 1). -/
def reflClosure (S : Submodule K (U →ₗ[K] V)) : Set (U →ₗ[K] V) :=
  {g | ∀ x : U, ∃ f ∈ S, g x = f x}

/-- `S` is (algebraically) non-reflexive when `R(S) ≠ S`. -/
def NonReflexive (S : Submodule K (U →ₗ[K] V)) : Prop :=
  reflClosure S ≠ (S : Set (U →ₗ[K] V))

/-- "mrk S ≤ r": some nonzero element of `S` has rank at most `r`. -/
def MrkLE (S : Submodule K (U →ₗ[K] V)) (r : ℕ) : Prop :=
  ∃ f ∈ S, f ≠ 0 ∧ finrank K (LinearMap.range f) ≤ r

section Construction

variable (k : ℕ) [NeZero k]

local notation "F" => GaloisField 2 k

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma two_eq_zero : (2 : F) = 0 := CharP.ofNat_eq_zero' F 2 2 (dvd_refl 2)

lemma frob_add (a b : F) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have := two_eq_zero k; linear_combination a * b * this

lemma neg_eq (a : F) : -a = a := by
  have := two_eq_zero k; linear_combination (-a) * this

lemma cmap_sq (c : ZMod 2) : (algebraMap (ZMod 2) F c) ^ 2 = algebraMap (ZMod 2) F c := by
  rw [← map_pow, ZMod.pow_card]

/-- The operator `(x, y) ↦ (a x + c y, a y + a² x + c x)`, i.e. `L(a) + c M`. -/
def op (a : F) (c : F) : (F × F) →ₗ[ZMod 2] (F × F) where
  toFun v := (a * v.1 + c * v.2, a * v.2 + a ^ 2 * v.1 + c * v.1)
  map_add' v w := by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r v := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;>
      simp only [Algebra.smul_def] <;> ring

/-- The parametrisation `Φ : F × 𝔽₂ → L(F², F²)`, `(a, c) ↦ L(a) + c M`. -/
def Φ : (F × ZMod 2) →ₗ[ZMod 2] ((F × F) →ₗ[ZMod 2] (F × F)) where
  toFun p := op k p.1 (algebraMap (ZMod 2) F p.2)
  map_add' p q := by
    refine LinearMap.ext fun v => Prod.ext ?_ ?_
    · simp only [op, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
        Prod.snd_add, map_add]; ring
    · simp only [op, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
        Prod.snd_add, map_add, frob_add]; ring
  map_smul' r p := by
    refine LinearMap.ext fun v => Prod.ext ?_ ?_
    · simp only [op, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
        Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      simp only [Algebra.smul_def, map_mul]
      ring
    · simp only [op, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
        Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      simp only [Algebra.smul_def, map_mul]
      have h := cmap_sq k r
      linear_combination (v.1 * p.1 ^ 2) * h

lemma Φ_apply (p : F × ZMod 2) (v : F × F) :
    Φ k p v = (p.1 * v.1 + algebraMap (ZMod 2) F p.2 * v.2,
      p.1 * v.2 + p.1 ^ 2 * v.1 + algebraMap (ZMod 2) F p.2 * v.1) := rfl

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl

/-- Every nonzero element of the space is injective (hence invertible). -/
lemma Φ_injective_of_ne (p : F × ZMod 2) (hp : p ≠ 0) : Function.Injective (Φ k p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, y⟩ h
  rw [Φ_apply] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  obtain ⟨a, c⟩ := p
  simp only at h1 h2
  rcases zmod2_cases c with rfl | rfl
  · have ha : a ≠ 0 := by rintro rfl; exact hp rfl
    simp only [map_zero, zero_mul, add_zero] at h1 h2
    have hx : x = 0 := (mul_eq_zero.mp h1).resolve_left ha
    subst hx
    simp only [mul_zero, add_zero] at h2
    have hy : y = 0 := (mul_eq_zero.mp h2).resolve_left ha
    simp [hy]
  · simp only [map_one, one_mul] at h1 h2
    have hy : y = a * x := by
      have := neg_eq k (a * x); linear_combination h1 + this
    subst hy
    have h2' : x = 0 := by
      have := two_eq_zero k; linear_combination h2 - a ^ 2 * x * this
    subst h2'
    simp

lemma Φ_injective : Function.Injective (Φ k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  by_contra hne
  have hinj := Φ_injective_of_ne k p hne
  rw [hp] at hinj
  have : ((1 : F), (0 : F)) = 0 := hinj (by simp)
  simp [Prod.ext_iff] at this

/-- The operator space `S`. -/
def S : Submodule (ZMod 2) ((F × F) →ₗ[ZMod 2] (F × F)) := LinearMap.range (Φ k)

/-- The witness `g = t₀ : (x, y) ↦ (y, 0)`. -/
def g : (F × F) →ₗ[ZMod 2] (F × F) where
  toFun v := (v.2, 0)
  map_add' v w := by simp
  map_smul' r v := by simp

lemma finrank_S : finrank (ZMod 2) (S k) = k + 1 := by
  rw [S, LinearMap.finrank_range_of_inj (Φ_injective k), finrank_prod,
    GaloisField.finrank 2 (NeZero.ne k), finrank_self]

lemma rank_of_mem (f) (hf : f ∈ S k) (h0 : f ≠ 0) :
    finrank (ZMod 2) (LinearMap.range f) = 2 * k := by
  obtain ⟨p, rfl⟩ := hf
  have hp : p ≠ 0 := by rintro rfl; exact h0 (map_zero _)
  rw [LinearMap.finrank_range_of_inj (Φ_injective_of_ne k p hp), finrank_prod,
    GaloisField.finrank 2 (NeZero.ne k)]
  ring

lemma g_mem_refl : g k ∈ reflClosure (S k) := by
  rintro ⟨x, y⟩
  by_cases hx : x = 0
  · subst hx
    refine ⟨Φ k (0, 1), ⟨_, rfl⟩, ?_⟩
    simp [g, Φ_apply]
  · refine ⟨Φ k (y / x, 0), ⟨_, rfl⟩, ?_⟩
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, Φ_apply, map_zero, zero_mul, add_zero]
    ext
    · simp [div_mul_cancel₀ y hx]
    · simp only
      have := two_eq_zero k
      field_simp
      linear_combination (-y ^ 2) * this

lemma g_not_mem : g k ∉ S k := by
  rintro ⟨p, hp⟩
  by_cases h : p = 0
  · subst h
    have := LinearMap.congr_fun hp ((0 : F), (1 : F))
    simp [g] at this
    exact one_ne_zero (congrArg Prod.fst this).symm
  · have hinj := Φ_injective_of_ne k p h
    rw [hp] at hinj
    have : ((1 : F), (0 : F)) = 0 := hinj (by simp [g])
    simp [Prod.ext_iff] at this

lemma nonReflexive_S : NonReflexive (S k) := by
  intro h
  exact g_not_mem k (by
    have := g_mem_refl k
    rw [h] at this
    exact this)

end Construction

/-- Main theorem: over `𝔽₂`, for every `n ≥ 2` there is a non-reflexive `n`-dimensional
operator space between finite-dimensional spaces in which every nonzero operator has
rank exactly `2n - 2`. -/
theorem exists_nonreflexive_full_rank (n : ℕ) (hn : 2 ≤ n) :
    ∃ (U V : Type) (_ : AddCommGroup U) (_ : Module (ZMod 2) U) (_ : AddCommGroup V)
      (_ : Module (ZMod 2) V) (_ : FiniteDimensional (ZMod 2) U)
      (_ : FiniteDimensional (ZMod 2) V) (S : Submodule (ZMod 2) (U →ₗ[ZMod 2] V)),
      finrank (ZMod 2) S = n ∧ NonReflexive S ∧
      ∀ f ∈ S, f ≠ 0 → finrank (ZMod 2) (LinearMap.range f) = 2 * n - 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : NeZero k := ⟨by omega⟩
  refine ⟨GaloisField 2 k × GaloisField 2 k, GaloisField 2 k × GaloisField 2 k,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    S k, finrank_S k, nonReflexive_S k, fun f hf h0 => ?_⟩
  rw [rank_of_mem k f hf h0]; omega

/-- The answer to de Seguins Pazzis's question: the bound `mrk S ≤ 2n - 3` of his
Theorem 1.2 does NOT extend to all finite fields, for any `n ≥ 3` (indeed `n ≥ 2`):
it fails over `𝔽₂`. -/
theorem answer (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∀ (U V : Type) [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V]
      [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) U] [FiniteDimensional (ZMod 2) V]
      (S : Submodule (ZMod 2) (U →ₗ[ZMod 2] V)),
      finrank (ZMod 2) S = n → NonReflexive S → MrkLE S (2 * n - 3) := by
  intro H
  obtain ⟨U, V, i1, i2, i3, i4, i5, i6, S, hdim, hnr, hrank⟩ :=
    exists_nonreflexive_full_rank n hn
  obtain ⟨f, hf, h0, hle⟩ := H U V S hdim hnr
  rw [hrank f hf h0] at hle
  omega

end Refl

end

#print axioms Refl.answer
#print axioms Refl.exists_nonreflexive_full_rank
