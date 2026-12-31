import Mathlib

/-!
# Hultman, *Twisted identities in Coxeter groups* (J. Algebraic Combin. 28 (2008)), Question 6.2

"Is `Br(ι(θ))` graded whenever the Coxeter graph of `W` is a tree?"  No.

`W` is Mathlib's Coxeter group `MX.Group` for the Coxeter matrix of affine type `C̃₃`
(Coxeter graph the path `s₀ —4— s₁ —3— s₂ —4— s₃`, a tree), and `θ` is the diagram flip
`sᵢ ↦ s₃₋ᵢ`, defined as an automorphism of `MX.Group` by the universal property. Length and
reflections are Mathlib's `CoxeterSystem.length` and `CoxeterSystem.IsReflection`; the Bruhat order
is the reflexive–transitive closure of `u < u t` (`t` a reflection, `ℓ(u) < ℓ(u t)`), and
`ι(θ) = {θ(w⁻¹) w}` carries the induced order, as in the paper.

The integer reflection representation `ρ : W →* Q` (`Q` = 4×4 integer matrices, written as a
structure for fast kernel evaluation) is used only as a computational aid: it is NOT assumed to be
faithful. Exact lengths up to 12 come from explicit braid-move normal forms in `W` itself.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Hult
open CoxeterSystem

/-! ## 4×4 integer matrices as a structure -/

@[ext] structure Q where
  a00 : ℤ
  a01 : ℤ
  a02 : ℤ
  a03 : ℤ
  a10 : ℤ
  a11 : ℤ
  a12 : ℤ
  a13 : ℤ
  a20 : ℤ
  a21 : ℤ
  a22 : ℤ
  a23 : ℤ
  a30 : ℤ
  a31 : ℤ
  a32 : ℤ
  a33 : ℤ
deriving DecidableEq

QMULDEF

instance : Mul Q := ⟨Q.mul⟩
instance : One Q := ⟨⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩⟩
instance : Pow Q ℕ := ⟨fun x n => npowRec n x⟩

def toMat (x : Q) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![x.a00, x.a01, x.a02, x.a03; x.a10, x.a11, x.a12, x.a13;
    x.a20, x.a21, x.a22, x.a23; x.a30, x.a31, x.a32, x.a33]

theorem toMat_inj : Function.Injective toMat := by
  intro x y h
  have e := fun i j => congrFun (congrFun h i) j
  exact Q.ext (e 0 0) (e 0 1) (e 0 2) (e 0 3) (e 1 0) (e 1 1) (e 1 2) (e 1 3)
    (e 2 0) (e 2 1) (e 2 2) (e 2 3) (e 3 0) (e 3 1) (e 3 2) (e 3 3)

theorem toMat_mul (x y : Q) : toMat (x * y) = toMat x * toMat y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [toMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue] <;> rfl

theorem toMat_one : toMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem toMat_pow (x : Q) (n : ℕ) : toMat (x ^ n) = toMat x ^ n := by
  induction n with
  | zero => exact toMat_one
  | succ n ih =>
    show toMat (npowRec n x * x) = _
    rw [toMat_mul, pow_succ]
    exact congrArg (· * toMat x) ih

instance : Monoid Q := Function.Injective.monoid toMat toMat_inj toMat_one toMat_mul toMat_pow

/-! ## The Coxeter system of type `C̃₃` -/

/-- The Coxeter matrix of affine type `C̃₃`: `m(s₀,s₁) = 4`, `m(s₁,s₂) = 3`, `m(s₂,s₃) = 4`. -/
def MX : CoxeterMatrix (Fin 4) where
  M := !![1, 4, 2, 2; 4, 1, 3, 2; 2, 3, 1, 4; 2, 2, 4, 1]
  off_diagonal := by intro i i'; fin_cases i <;> fin_cases i' <;> simp

abbrev W := MX.Group
abbrev cs : CoxeterSystem MX W := MX.toCoxeterSystem
local notation "π" => cs.wordProd
local notation "ℓ" => cs.length

GENDEF

theorem liftable : MX.IsLiftable gen := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- The reflection representation (a computational aid; not claimed to be faithful). -/
noncomputable def ρ : W →* Q := cs.lift ⟨gen, liftable⟩

theorem ρ_word (l : List (Fin 4)) : ρ (π l) = (l.map gen).prod := by
  induction l with
  | nil => simp [CoxeterSystem.wordProd]
  | cons i l ih => rw [cs.wordProd_cons, map_mul, ih, ρ, cs.lift_apply_simple]; rfl

/-- The diagram flip on the index set. -/
def fl : Fin 4 → Fin 4 := ![3, 2, 1, 0]

theorem liftableθ : MX.IsLiftable (fun i => cs.simple (fl i)) := by
  intro i j
  rw [show MX i j = MX (fl i) (fl j) by fin_cases i <;> fin_cases j <;> rfl]
  exact cs.simple_mul_simple_pow _ _

/-- The diagram automorphism `θ : sᵢ ↦ s₃₋ᵢ` of `W`. -/
noncomputable def θ : W →* W := cs.lift ⟨_, liftableθ⟩

theorem θ_simple (i : Fin 4) : θ (cs.simple i) = cs.simple (fl i) := cs.lift_apply_simple _ i

theorem θ_word (l : List (Fin 4)) : θ (π l) = π (l.map fl) := by
  induction l with
  | nil => simp [CoxeterSystem.wordProd]
  | cons i l ih => rw [cs.wordProd_cons, map_mul, ih, θ_simple, List.map_cons, cs.wordProd_cons]

theorem θ_involutive (i : Fin 4) : fl (fl i) = i := by fin_cases i <;> rfl

/-! ## Bruhat order, twisted identities, gradedness -/

/-- One step `u < u t` of the Bruhat order. -/
def brc (u v : W) : Prop := ∃ t, cs.IsReflection t ∧ v = u * t ∧ ℓ u < ℓ v
/-- The Bruhat order of `W`. -/
def bru : W → W → Prop := Relation.ReflTransGen brc

/-- Twisted identities `ι(θ) = {θ(w⁻¹) w}`. -/
def TwId (c : W) : Prop := ∃ w : W, c = θ w⁻¹ * w

/-- Covers in the induced order `Br(ι(θ))`. -/
def CovI (a b : W) : Prop :=
  TwId a ∧ TwId b ∧ a ≠ b ∧ bru a b ∧ ∀ c, TwId c → bru a c → bru c b → c = a ∨ c = b

/-- A maximal chain of the interval `[x, y]` of `Br(ι(θ))`: a sequence of covers from `x` to `y`. -/
def MaxChainI (x y : W) (l : List W) : Prop :=
  l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain CovI

/-- `Br(ι(θ))` is graded: in every interval all maximal chains have the same length. -/
def Graded : Prop :=
  ∀ x y (l l' : List W), MaxChainI x y l → MaxChainI x y l' → l.length = l'.length

theorem bru_mono {a b : W} (h : bru a b) : a = b ∨ ℓ a < ℓ b := by
  induction h with
  | refl => left; rfl
  | tail _ hbc ih =>
    obtain ⟨t, -, rfl, hl⟩ := hbc
    rcases ih with rfl | h
    · right; exact hl
    · right; omega

/-! ## Invariants of twisted identities -/

def Pm : Q := ⟨0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩
theorem P_sq : Pm * Pm = 1 := by decide
theorem P_gen (i : Fin 4) : Pm * gen i * Pm = gen (fl i) := by fin_cases i <;> decide

noncomputable def conjP : W →* Q where
  toFun x := Pm * ρ x * Pm
  map_one' := by rw [map_one, mul_one, P_sq]
  map_mul' x y := by
    rw [map_mul]
    calc Pm * (ρ x * ρ y) * Pm = Pm * ρ x * (Pm * Pm) * ρ y * Pm := by
          rw [P_sq, mul_one]; simp only [mul_assoc]
      _ = Pm * ρ x * Pm * (Pm * ρ y * Pm) := by simp only [mul_assoc]

theorem ρθ (x : W) : ρ (θ x) = Pm * ρ x * Pm := by
  have : ρ.comp θ = conjP := by
    apply cs.ext_simple
    intro i
    simp only [MonoidHom.comp_apply, θ_simple, conjP, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [ρ, cs.lift_apply_simple, cs.lift_apply_simple, P_gen]
  exact congrArg (fun f : W →* Q => f x) this

/-- Twisted identities are twisted involutions in the representation. -/
theorem twid_twinv {c : W} (h : TwId c) : Pm * ρ c * Pm * ρ c = 1 := by
  obtain ⟨w, rfl⟩ := h
  have h1 : ρ w * ρ w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : ρ w⁻¹ * ρ w = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  rw [map_mul, ρθ]
  calc Pm * (Pm * ρ w⁻¹ * Pm * ρ w) * Pm * (Pm * ρ w⁻¹ * Pm * ρ w)
      = (Pm * Pm) * ρ w⁻¹ * Pm * (ρ w * (Pm * Pm) * ρ w⁻¹) * Pm * ρ w := by simp only [mul_assoc]
    _ = 1 := by
      rw [P_sq, one_mul, mul_one, h1, mul_one]; simp only [mul_assoc]
      rw [← mul_assoc Pm Pm, P_sq, one_mul, h2]

/-- Twisted identities have even length. -/
theorem twid_even {c : W} (h : TwId c) : ℓ c % 2 = 0 := by
  obtain ⟨w, rfl⟩ := h
  have hp : cs.lengthParity.comp θ = cs.lengthParity := by
    apply cs.ext_simple; intro i
    simp only [MonoidHom.comp_apply, θ_simple, cs.lengthParity_simple]
  have h1 : cs.lengthParity (θ w⁻¹ * w) = 1 := by
    rw [map_mul, ← MonoidHom.comp_apply, hp, ← map_mul, inv_mul_cancel, map_one]
  rw [cs.lengthParity_eq_ofAdd_length] at h1
  have h2 : ((ℓ (θ w⁻¹ * w) : ℕ) : ZMod 2) = 0 := by
    simpa using congrArg Multiplicative.toAdd h1
  rw [ZMod.natCast_eq_zero_iff] at h2
  omega

/-! ## Reflections in the representation: `ρ(t) - 1` has rank one -/

MINORSDEF

def rowv : Fin 4 → Fin 4 → ℤ := ROWV
theorem gen_sub (i : Fin 4) : toMat (gen i) - 1 = Matrix.vecMulVec (Pi.single i 1) (rowv i) := by
  fin_cases i <;> (ext a b; fin_cases a <;> fin_cases b <;> rfl)

theorem refl_minors {t : W} (h : cs.IsReflection t) : MinorsOK (ρ t) := by
  obtain ⟨w, i, rfl⟩ := h
  have hAB : toMat (ρ w) * toMat (ρ w⁻¹) = 1 := by
    rw [← toMat_mul, ← map_mul, mul_inv_cancel, map_one, toMat_one]
  have hm : toMat (ρ (w * cs.simple i * w⁻¹)) - 1 =
      Matrix.vecMulVec (Matrix.mulVec (toMat (ρ w)) (Pi.single i 1)) (Matrix.vecMul (rowv i) (toMat (ρ w⁻¹))) := by
    rw [map_mul, map_mul, toMat_mul, toMat_mul, ρ, cs.lift_apply_simple, ← ρ]
    show _ = Matrix.vecMulVec (Matrix.mulVec (toMat (ρ w)) (Pi.single i 1)) (Matrix.vecMul (rowv i) (toMat (ρ w⁻¹)))
    rw [← Matrix.mul_vecMulVec, ← Matrix.vecMulVec_mul, ← gen_sub, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, ← Matrix.mul_assoc, hAB]
  set q := ρ (w * cs.simple i * w⁻¹)
  set x := Matrix.mulVec (toMat (ρ w)) (Pi.single i 1)
  set y := Matrix.vecMul (rowv i) (toMat (ρ w⁻¹))
  have e : ∀ a b, (toMat q - 1) a b = x a * y b := fun a b => by
    rw [hm, Matrix.vecMulVec_apply]
  MINORSPROOF
