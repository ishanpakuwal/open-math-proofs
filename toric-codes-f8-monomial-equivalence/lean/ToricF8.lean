import Mathlib

open scoped Pointwise

set_option linter.unusedSectionVars false

namespace ToricF8

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The torus `(Kˣ)²`. -/
abbrev T (K : Type*) [Field K] := Kˣ × Kˣ

/-- The monomial `x^a y^b` as a function on the torus. -/
def mono (p : ℤ × ℤ) (t : T K) : K := ((t.1 ^ p.1 * t.2 ^ p.2 : Kˣ) : K)

/-- The toric code of a finite set of exponents: the span of the evaluation vectors. -/
def toric (P : Set (ℤ × ℤ)) : Submodule K (T K → K) := Submodule.span K (mono '' P)

/-- The monomial transformation `f ↦ (t ↦ μ t * f (σ t))`. -/
def monoMap (σ : T K ≃ T K) (μ : T K → Kˣ) : (T K → K) →ₗ[K] (T K → K) where
  toFun f t := (μ t : K) * f (σ t)
  map_add' f g := by funext t; simp [mul_add]
  map_smul' c f := by funext t; simp; ring

/-- Monomial equivalence of two codes on the torus: a permutation of the coordinates and
nonzero scalars carry one code onto the other. -/
def MonoEquiv (C D : Submodule K (T K → K)) : Prop :=
  ∃ (σ : T K ≃ T K) (μ : T K → Kˣ), D = C.map (monoMap σ μ)

/-- Exponents only matter modulo `n = |Kˣ|`. -/
lemma zpow_mod (u : Kˣ) (a b : ℤ) (h : a ≡ b [ZMOD (Fintype.card Kˣ)]) : u ^ a = u ^ b := by
  have hn : u ^ (Fintype.card Kˣ : ℤ) = 1 := by
    rw [zpow_natCast]; exact pow_card_eq_one
  obtain ⟨k, hk⟩ := (Int.ModEq.dvd h.symm)
  have : a = b + (Fintype.card Kˣ : ℤ) * k := by linarith
  rw [this, zpow_add, zpow_mul, hn, one_zpow, mul_one]

/-- An integer 2×2 matrix acting on the torus: `(x, y) ↦ (x^a y^c, x^b y^d)`. -/
def act (a b c d : ℤ) (t : T K) : T K := (t.1 ^ a * t.2 ^ c, t.1 ^ b * t.2 ^ d)

lemma act_act (a b c d a' b' c' d' : ℤ) (t : T K) :
    act a b c d (act a' b' c' d' t) =
      act (a' * a + b' * c) (a' * b + b' * d) (c' * a + d' * c) (c' * b + d' * d) t := by
  simp only [act, Prod.mk.injEq]
  constructor <;> simp only [mul_zpow, ← zpow_mul, zpow_add] <;>
    simp only [mul_comm, mul_left_comm, mul_assoc]

lemma act_mod {a b c d : ℤ} (ha : a ≡ 1 [ZMOD (Fintype.card Kˣ)])
    (hb : b ≡ 0 [ZMOD (Fintype.card Kˣ)]) (hc : c ≡ 0 [ZMOD (Fintype.card Kˣ)])
    (hd : d ≡ 1 [ZMOD (Fintype.card Kˣ)]) (t : T K) : act a b c d t = t := by
  simp only [act]
  rw [zpow_mod t.1 a 1 ha, zpow_mod t.2 c 0 hc, zpow_mod t.1 b 0 hb, zpow_mod t.2 d 1 hd]
  simp

lemma mono_act (a b c d : ℤ) (p : ℤ × ℤ) (t : T K) :
    mono p (act a b c d t) = mono (a * p.1 + b * p.2, c * p.1 + d * p.2) t := by
  simp only [mono, act]
  congr 1
  simp only [mul_zpow, ← zpow_mul, zpow_add]
  simp only [mul_comm, mul_left_comm, mul_assoc]

lemma mono_mod {p q : ℤ × ℤ} (h1 : p.1 ≡ q.1 [ZMOD (Fintype.card Kˣ)])
    (h2 : p.2 ≡ q.2 [ZMOD (Fintype.card Kˣ)]) : (mono p : T K → K) = mono q := by
  funext t; simp only [mono, zpow_mod t.1 _ _ h1, zpow_mod t.2 _ _ h2]

/-- The affine image of an exponent: `p ↦ A p + s`. -/
def aff (a b c d : ℤ) (s : ℤ × ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (a * p.1 + b * p.2 + s.1, c * p.1 + d * p.2 + s.2)

/-- **Affine maps of exponents modulo `|Kˣ|` give monomially equivalent toric codes.**
If `A = (a b; c d)` is invertible modulo `n = |Kˣ|` with inverse `A' = (a' b'; c' d')`, and
the exponent set `Q` is the image of `P` under `p ↦ A p + s`, modulo `n`, then the toric codes
of `P` and `Q` are monomially equivalent. -/
theorem monoEquiv_of_affine (P Q : Set (ℤ × ℤ)) (a b c d a' b' c' d' : ℤ) (s : ℤ × ℤ)
    (h1 : a' * a + b' * c ≡ 1 [ZMOD (Fintype.card Kˣ)])
    (h2 : a' * b + b' * d ≡ 0 [ZMOD (Fintype.card Kˣ)])
    (h3 : c' * a + d' * c ≡ 0 [ZMOD (Fintype.card Kˣ)])
    (h4 : c' * b + d' * d ≡ 1 [ZMOD (Fintype.card Kˣ)])
    (h1' : a * a' + b * c' ≡ 1 [ZMOD (Fintype.card Kˣ)])
    (h2' : a * b' + b * d' ≡ 0 [ZMOD (Fintype.card Kˣ)])
    (h3' : c * a' + d * c' ≡ 0 [ZMOD (Fintype.card Kˣ)])
    (h4' : c * b' + d * d' ≡ 1 [ZMOD (Fintype.card Kˣ)])
    (hPQ : ∀ p ∈ P, ∃ q ∈ Q, (aff a b c d s p).1 ≡ q.1 [ZMOD (Fintype.card Kˣ)] ∧
      (aff a b c d s p).2 ≡ q.2 [ZMOD (Fintype.card Kˣ)])
    (hQP : ∀ q ∈ Q, ∃ p ∈ P, (aff a b c d s p).1 ≡ q.1 [ZMOD (Fintype.card Kˣ)] ∧
      (aff a b c d s p).2 ≡ q.2 [ZMOD (Fintype.card Kˣ)]) :
    MonoEquiv (toric (K := K) P) (toric Q) := by
  let σ : T K ≃ T K :=
    { toFun := act a b c d
      invFun := act a' b' c' d'
      left_inv := fun t => by rw [act_act]; exact act_mod h1' h2' h3' h4' t
      right_inv := fun t => by rw [act_act]; exact act_mod h1 h2 h3 h4 t }
  let μ : T K → Kˣ := fun t => t.1 ^ s.1 * t.2 ^ s.2
  refine ⟨σ, μ, ?_⟩
  have key : ∀ p, monoMap σ μ (mono p) = mono (aff a b c d s p) := by
    intro p; funext t
    simp only [monoMap, LinearMap.coe_mk, AddHom.coe_mk, σ, Equiv.coe_fn_mk, μ, mono_act]
    simp only [mono, aff, ← Units.val_mul]
    congr 1
    simp only [zpow_add]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [toric, toric, Submodule.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, e1, e2⟩ := hQP q hq
    exact ⟨p, hp, by rw [key, mono_mod e1 e2]⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, e1, e2⟩ := hPQ p hp
    exact ⟨q, hq, by rw [key, mono_mod e1 e2]⟩

/-! ## The three open cases over a field with 8 elements -/

section F8

variable (hK : Fintype.card K = 8)
include hK

lemma card_units_eq : Fintype.card Kˣ = 7 := by rw [Fintype.card_units, hK]

/-- The exponent sets (lattice points) of the polygons. -/
def P6_4 : Finset (ℤ × ℤ) := {(0, -1), (0, 0), (1, 0), (2, 0), (3, 0), (0, 1)}
def P6_5 : Finset (ℤ × ℤ) := {(-1, -1), (0, 0), (1, 0), (2, 0), (3, 0), (0, 1)}
def P7_4 : Finset (ℤ × ℤ) := {(0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-1, -1)}
def P7_7 : Finset (ℤ × ℤ) := {(-1, 1), (-1, 0), (0, 0), (1, 0), (2, 0), (3, 0), (1, -1)}
def P7_6 : Finset (ℤ × ℤ) := {(-1, 1), (-1, 0), (0, 0), (1, 0), (2, 0), (3, 0), (0, -1)}
def P7_5 : Finset (ℤ × ℤ) := {(-1, 1), (-1, 0), (-1, -1), (0, 0), (1, 0), (2, 0), (3, 0)}

/-- Luo–Yau–Zhang–Zuo, Conjecture 1.1: `C_{P6^(4)}` and `C_{P6^(5)}` over `F_8` are
monomially equivalent. Map: `p ↦ (-p₁ + 3p₂ + 3, -p₂)` modulo 7. -/
theorem conjecture_1_1 : MonoEquiv (toric (K := K) (P6_4 : Set (ℤ × ℤ))) (toric (P6_5 : Set _)) := by
  have h7 := card_units_eq hK
  refine monoEquiv_of_affine _ _ 6 3 0 6 6 4 0 6 (3, 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [h7, Finset.mem_coe] <;> decide

/-- Open case (d) of the dimension-7 classification: `P7^(4)` and `P7^(7)` over `F_8`. -/
theorem case_d : MonoEquiv (toric (K := K) (P7_4 : Set (ℤ × ℤ))) (toric (P7_7 : Set _)) := by
  have h7 := card_units_eq hK
  refine monoEquiv_of_affine _ _ 6 3 0 1 6 3 0 1 (3, 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [h7, Finset.mem_coe] <;> decide

/-- Open case (e) of the dimension-7 classification: `P7^(6)` and `P7^(5)` over `F_8`. -/
theorem case_e : MonoEquiv (toric (K := K) (P7_6 : Set (ℤ × ℤ))) (toric (P7_5 : Set _)) := by
  have h7 := card_units_eq hK
  refine monoEquiv_of_affine _ _ 6 3 0 1 6 3 0 1 (2, 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [h7, Finset.mem_coe] <;> decide

end F8

end ToricF8

#print axioms ToricF8.conjecture_1_1
#print axioms ToricF8.case_d
#print axioms ToricF8.case_e

/-- A field with 8 elements exists, so the theorems above are not vacuous. -/
theorem exists_field_8 : ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = 8 := by
  haveI : Finite (GaloisField 2 3) := inferInstance
  letI : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  refine ⟨GaloisField 2 3, inferInstance, this, ?_⟩
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by norm_num)]; norm_num
#print axioms exists_field_8
