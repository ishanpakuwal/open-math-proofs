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

def Q.mul (x y : Q) : Q :=
  ⟨x.a00 * y.a00 + x.a01 * y.a10 + x.a02 * y.a20 + x.a03 * y.a30,
   x.a00 * y.a01 + x.a01 * y.a11 + x.a02 * y.a21 + x.a03 * y.a31,
   x.a00 * y.a02 + x.a01 * y.a12 + x.a02 * y.a22 + x.a03 * y.a32,
   x.a00 * y.a03 + x.a01 * y.a13 + x.a02 * y.a23 + x.a03 * y.a33,
   x.a10 * y.a00 + x.a11 * y.a10 + x.a12 * y.a20 + x.a13 * y.a30,
   x.a10 * y.a01 + x.a11 * y.a11 + x.a12 * y.a21 + x.a13 * y.a31,
   x.a10 * y.a02 + x.a11 * y.a12 + x.a12 * y.a22 + x.a13 * y.a32,
   x.a10 * y.a03 + x.a11 * y.a13 + x.a12 * y.a23 + x.a13 * y.a33,
   x.a20 * y.a00 + x.a21 * y.a10 + x.a22 * y.a20 + x.a23 * y.a30,
   x.a20 * y.a01 + x.a21 * y.a11 + x.a22 * y.a21 + x.a23 * y.a31,
   x.a20 * y.a02 + x.a21 * y.a12 + x.a22 * y.a22 + x.a23 * y.a32,
   x.a20 * y.a03 + x.a21 * y.a13 + x.a22 * y.a23 + x.a23 * y.a33,
   x.a30 * y.a00 + x.a31 * y.a10 + x.a32 * y.a20 + x.a33 * y.a30,
   x.a30 * y.a01 + x.a31 * y.a11 + x.a32 * y.a21 + x.a33 * y.a31,
   x.a30 * y.a02 + x.a31 * y.a12 + x.a32 * y.a22 + x.a33 * y.a32,
   x.a30 * y.a03 + x.a31 * y.a13 + x.a32 * y.a23 + x.a33 * y.a33⟩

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

def gen : Fin 4 → Q := ![(Q.mk (-1) 1 0 0 0 1 0 0 0 0 1 0 0 0 0 1), (Q.mk 1 0 0 0 2 (-1) 1 0 0 0 1 0 0 0 0 1), (Q.mk 1 0 0 0 0 1 0 0 0 1 (-1) 2 0 0 0 1), (Q.mk 1 0 0 0 0 1 0 0 0 0 1 0 0 0 1 (-1))]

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

/-- All 2×2 minors of `q - 1` vanish. -/
def MinorsOK (q : Q) : Prop :=
  (q.a00 - 1) * (q.a11 - 1) - q.a01 * q.a10 = 0 ∧
  (q.a00 - 1) * q.a12 - q.a02 * q.a10 = 0 ∧
  (q.a00 - 1) * q.a13 - q.a03 * q.a10 = 0 ∧
  q.a01 * q.a12 - q.a02 * (q.a11 - 1) = 0 ∧
  q.a01 * q.a13 - q.a03 * (q.a11 - 1) = 0 ∧
  q.a02 * q.a13 - q.a03 * q.a12 = 0 ∧
  (q.a00 - 1) * q.a21 - q.a01 * q.a20 = 0 ∧
  (q.a00 - 1) * (q.a22 - 1) - q.a02 * q.a20 = 0 ∧
  (q.a00 - 1) * q.a23 - q.a03 * q.a20 = 0 ∧
  q.a01 * (q.a22 - 1) - q.a02 * q.a21 = 0 ∧
  q.a01 * q.a23 - q.a03 * q.a21 = 0 ∧
  q.a02 * q.a23 - q.a03 * (q.a22 - 1) = 0 ∧
  (q.a00 - 1) * q.a31 - q.a01 * q.a30 = 0 ∧
  (q.a00 - 1) * q.a32 - q.a02 * q.a30 = 0 ∧
  (q.a00 - 1) * (q.a33 - 1) - q.a03 * q.a30 = 0 ∧
  q.a01 * q.a32 - q.a02 * q.a31 = 0 ∧
  q.a01 * (q.a33 - 1) - q.a03 * q.a31 = 0 ∧
  q.a02 * (q.a33 - 1) - q.a03 * q.a32 = 0 ∧
  q.a10 * q.a21 - (q.a11 - 1) * q.a20 = 0 ∧
  q.a10 * (q.a22 - 1) - q.a12 * q.a20 = 0 ∧
  q.a10 * q.a23 - q.a13 * q.a20 = 0 ∧
  (q.a11 - 1) * (q.a22 - 1) - q.a12 * q.a21 = 0 ∧
  (q.a11 - 1) * q.a23 - q.a13 * q.a21 = 0 ∧
  q.a12 * q.a23 - q.a13 * (q.a22 - 1) = 0 ∧
  q.a10 * q.a31 - (q.a11 - 1) * q.a30 = 0 ∧
  q.a10 * q.a32 - q.a12 * q.a30 = 0 ∧
  q.a10 * (q.a33 - 1) - q.a13 * q.a30 = 0 ∧
  (q.a11 - 1) * q.a32 - q.a12 * q.a31 = 0 ∧
  (q.a11 - 1) * (q.a33 - 1) - q.a13 * q.a31 = 0 ∧
  q.a12 * (q.a33 - 1) - q.a13 * q.a32 = 0 ∧
  q.a20 * q.a31 - q.a21 * q.a30 = 0 ∧
  q.a20 * q.a32 - (q.a22 - 1) * q.a30 = 0 ∧
  q.a20 * (q.a33 - 1) - q.a23 * q.a30 = 0 ∧
  q.a21 * q.a32 - (q.a22 - 1) * q.a31 = 0 ∧
  q.a21 * (q.a33 - 1) - q.a23 * q.a31 = 0 ∧
  (q.a22 - 1) * (q.a33 - 1) - q.a23 * q.a32 = 0
instance (q : Q) : Decidable (MinorsOK q) := by unfold MinorsOK; infer_instance

def rowv : Fin 4 → Fin 4 → ℤ := ![![-2, 1, 0, 0], ![2, -2, 1, 0], ![0, 1, -2, 2], ![0, 0, 1, -2]]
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
  have h00 : q.a00 - 1 = x 0 * y 0 := by have := e 0 0; simpa [toMat] using this
  have h01 : q.a01 = x 0 * y 1 := by have := e 0 1; simpa [toMat] using this
  have h02 : q.a02 = x 0 * y 2 := by have := e 0 2; simpa [toMat] using this
  have h03 : q.a03 = x 0 * y 3 := by have := e 0 3; simpa [toMat] using this
  have h10 : q.a10 = x 1 * y 0 := by have := e 1 0; simpa [toMat] using this
  have h11 : q.a11 - 1 = x 1 * y 1 := by have := e 1 1; simpa [toMat] using this
  have h12 : q.a12 = x 1 * y 2 := by have := e 1 2; simpa [toMat] using this
  have h13 : q.a13 = x 1 * y 3 := by have := e 1 3; simpa [toMat] using this
  have h20 : q.a20 = x 2 * y 0 := by have := e 2 0; simpa [toMat] using this
  have h21 : q.a21 = x 2 * y 1 := by have := e 2 1; simpa [toMat] using this
  have h22 : q.a22 - 1 = x 2 * y 2 := by have := e 2 2; simpa [toMat] using this
  have h23 : q.a23 = x 2 * y 3 := by have := e 2 3; simpa [toMat] using this
  have h30 : q.a30 = x 3 * y 0 := by have := e 3 0; simpa [toMat] using this
  have h31 : q.a31 = x 3 * y 1 := by have := e 3 1; simpa [toMat] using this
  have h32 : q.a32 = x 3 * y 2 := by have := e 3 2; simpa [toMat] using this
  have h33 : q.a33 - 1 = x 3 * y 3 := by have := e 3 3; simpa [toMat] using this
  unfold MinorsOK
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring


/-! ## The ball of radius 12: normal forms, matrices, successor table (a balanced tree) -/

structure Ent where
  word : List (Fin 4)
  mat : Q
  inv : Q
  sc : List ℕ

inductive BT
  | lf (e : Ent)
  | nd (m : ℕ) (l r : BT)

def BT.get : BT → ℕ → Ent
  | lf e, _ => e
  | nd m l r, k => if k < m then l.get k else r.get k

def ch0 : BT :=
  (BT.nd 16 (BT.nd 8 (BT.nd 4 (BT.nd 2 (BT.nd 1 (BT.lf (Ent.mk [] (Q.mk 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1) (Q.mk 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1) [1, 2, 3, 4])) (BT.lf (Ent.mk [0] (Q.mk (-1) 1 0 0 0 1 0 0 0 0 1 0 0 0 0 1) (Q.mk (-1) 1 0 0 0 1 0 0 0 0 1 0 0 0 0 1) [0, 5, 6, 7]))) (BT.nd 3 (BT.lf (Ent.mk [1] (Q.mk 1 0 0 0 2 (-1) 1 0 0 0 1 0 0 0 0 1) (Q.mk 1 0 0 0 2 (-1) 1 0 0 0 1 0 0 0 0 1) [8, 0, 9, 10])) (BT.lf (Ent.mk [2] (Q.mk 1 0 0 0 0 1 0 0 0 1 (-1) 2 0 0 0 1) (Q.mk 1 0 0 0 0 1 0 0 0 1 (-1) 2 0 0 0 1) [6, 11, 0, 12])))) (BT.nd 6 (BT.nd 5 (BT.lf (Ent.mk [3] (Q.mk 1 0 0 0 0 1 0 0 0 0 1 0 0 0 1 (-1)) (Q.mk 1 0 0 0 0 1 0 0 0 0 1 0 0 0 1 (-1)) [7, 10, 13, 0])) (BT.lf (Ent.mk [1, 0] (Q.mk (-1) 1 0 0 (-2) 1 1 0 0 0 1 0 0 0 0 1) (Q.mk 1 (-1) 1 0 2 (-1) 1 0 0 0 1 0 0 0 0 1) [14, 1, 15, 16]))) (BT.nd 7 (BT.lf (Ent.mk [2, 0] (Q.mk (-1) 1 0 0 0 1 0 0 0 1 (-1) 2 0 0 0 1) (Q.mk (-1) 1 0 0 0 1 0 0 0 1 (-1) 2 0 0 0 1) [3, 17, 1, 18])) (BT.lf (Ent.mk [3, 0] (Q.mk (-1) 1 0 0 0 1 0 0 0 0 1 0 0 0 1 (-1)) (Q.mk (-1) 1 0 0 0 1 0 0 0 0 1 0 0 0 1 (-1)) [4, 16, 19, 1]))))) (BT.nd 12 (BT.nd 10 (BT.nd 9 (BT.lf (Ent.mk [0, 1] (Q.mk 1 (-1) 1 0 2 (-1) 1 0 0 0 1 0 0 0 0 1) (Q.mk (-1) 1 0 0 (-2) 1 1 0 0 0 1 0 0 0 0 1) [2, 20, 21, 22])) (BT.lf (Ent.mk [2, 1] (Q.mk 1 0 0 0 2 (-1) 1 0 2 (-1) 0 2 0 0 0 1) (Q.mk 1 0 0 0 2 0 (-1) 2 0 1 (-1) 2 0 0 0 1) [21, 23, 2, 24]))) (BT.nd 11 (BT.lf (Ent.mk [3, 1] (Q.mk 1 0 0 0 2 (-1) 1 0 0 0 1 0 0 0 1 (-1)) (Q.mk 1 0 0 0 2 (-1) 1 0 0 0 1 0 0 0 1 (-1)) [22, 4, 25, 2])) (BT.lf (Ent.mk [1, 2] (Q.mk 1 0 0 0 2 0 (-1) 2 0 1 (-1) 2 0 0 0 1) (Q.mk 1 0 0 0 2 (-1) 1 0 2 (-1) 0 2 0 0 0 1) [26, 3, 23, 27])))) (BT.nd 14 (BT.nd 13 (BT.lf (Ent.mk [3, 2] (Q.mk 1 0 0 0 0 1 0 0 0 1 (-1) 2 0 1 (-1) 1) (Q.mk 1 0 0 0 0 1 0 0 0 1 1 (-2) 0 0 1 (-1)) [18, 27, 28, 3])) (BT.lf (Ent.mk [2, 3] (Q.mk 1 0 0 0 0 1 0 0 0 1 1 (-2) 0 0 1 (-1)) (Q.mk 1 0 0 0 0 1 0 0 0 1 (-1) 2 0 1 (-1) 1) [19, 29, 4, 30]))) (BT.nd 15 (BT.lf (Ent.mk [0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 1 1 0 0 0 1 0 0 0 0 1) (Q.mk (-1) 0 1 0 (-2) 1 1 0 0 0 1 0 0 0 0 1) [5, 31, 32, 33])) (BT.lf (Ent.mk [2, 1, 0] (Q.mk (-1) 1 0 0 (-2) 1 1 0 (-2) 1 0 2 0 0 0 1) (Q.mk 1 0 (-1) 2 2 0 (-1) 2 0 1 (-1) 2 0 0 0 1) [32, 34, 5, 35])))))) (BT.nd 24 (BT.nd 20 (BT.nd 18 (BT.nd 17 (BT.lf (Ent.mk [3, 1, 0] (Q.mk (-1) 1 0 0 (-2) 1 1 0 0 0 1 0 0 0 1 (-1)) (Q.mk 1 (-1) 1 0 2 (-1) 1 0 0 0 1 0 0 0 1 (-1)) [33, 7, 36, 5])) (BT.lf (Ent.mk [1, 2, 0] (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 0 1 (-1) 2 0 0 0 1) (Q.mk 1 (-1) 1 0 2 (-1) 1 0 2 (-1) 0 2 0 0 0 1) [37, 6, 34, 38]))) (BT.nd 19 (BT.lf (Ent.mk [3, 2, 0] (Q.mk (-1) 1 0 0 0 1 0 0 0 1 (-1) 2 0 1 (-1) 1) (Q.mk (-1) 1 0 0 0 1 0 0 0 1 1 (-2) 0 0 1 (-1)) [12, 38, 39, 6])) (BT.lf (Ent.mk [2, 3, 0] (Q.mk (-1) 1 0 0 0 1 0 0 0 1 1 (-2) 0 0 1 (-1)) (Q.mk (-1) 1 0 0 0 1 0 0 0 1 (-1) 2 0 1 (-1) 1) [13, 40, 7, 41])))) (BT.nd 22 (BT.nd 21 (BT.lf (Ent.mk [1, 0, 1] (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 0 1 0 0 0 0 1) (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 0 1 0 0 0 0 1) [31, 8, 42, 43])) (BT.lf (Ent.mk [2, 0, 1] (Q.mk 1 (-1) 1 0 2 (-1) 1 0 2 (-1) 0 2 0 0 0 1) (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 0 1 (-1) 2 0 0 0 1) [9, 44, 8, 45]))) (BT.nd 23 (BT.lf (Ent.mk [3, 0, 1] (Q.mk 1 (-1) 1 0 2 (-1) 1 0 0 0 1 0 0 0 1 (-1)) (Q.mk (-1) 1 0 0 (-2) 1 1 0 0 0 1 0 0 0 1 (-1)) [10, 43, 46, 8])) (BT.lf (Ent.mk [1, 2, 1] (Q.mk 1 0 0 0 2 0 (-1) 2 2 (-1) 0 2 0 0 0 1) (Q.mk 1 0 0 0 2 0 (-1) 2 2 (-1) 0 2 0 0 0 1) [47, 9, 11, 48]))))) (BT.nd 28 (BT.nd 26 (BT.nd 25 (BT.lf (Ent.mk [3, 2, 1] (Q.mk 1 0 0 0 2 (-1) 1 0 2 (-1) 0 2 2 (-1) 0 1) (Q.mk 1 0 0 0 2 0 1 (-2) 0 1 1 (-2) 0 0 1 (-1)) [45, 48, 49, 9])) (BT.lf (Ent.mk [2, 3, 1] (Q.mk 1 0 0 0 2 (-1) 1 0 2 (-1) 2 (-2) 0 0 1 (-1)) (Q.mk 1 0 0 0 2 0 (-1) 2 0 1 (-1) 2 0 1 (-1) 1) [46, 50, 10, 51]))) (BT.nd 27 (BT.lf (Ent.mk [0, 1, 2] (Q.mk 1 0 (-1) 2 2 0 (-1) 2 0 1 (-1) 2 0 0 0 1) (Q.mk (-1) 1 0 0 (-2) 1 1 0 (-2) 1 0 2 0 0 0 1) [11, 52, 47, 53])) (BT.lf (Ent.mk [3, 1, 2] (Q.mk 1 0 0 0 2 0 (-1) 2 0 1 (-1) 2 0 1 (-1) 1) (Q.mk 1 0 0 0 2 (-1) 1 0 2 (-1) 2 (-2) 0 0 1 (-1)) [53, 12, 54, 11])))) (BT.nd 30 (BT.nd 29 (BT.lf (Ent.mk [2, 3, 2] (Q.mk 1 0 0 0 0 1 0 0 0 2 (-1) 0 0 1 (-1) 1) (Q.mk 1 0 0 0 0 1 0 0 0 2 (-1) 0 0 1 (-1) 1) [39, 55, 12, 56])) (BT.lf (Ent.mk [1, 2, 3] (Q.mk 1 0 0 0 2 0 1 (-2) 0 1 1 (-2) 0 0 1 (-1)) (Q.mk 1 0 0 0 2 (-1) 1 0 2 (-1) 0 2 2 (-1) 0 1) [57, 13, 50, 58]))) (BT.nd 31 (BT.lf (Ent.mk [3, 2, 3] (Q.mk 1 0 0 0 0 1 0 0 0 1 1 (-2) 0 1 0 (-1)) (Q.mk 1 0 0 0 0 1 0 0 0 1 1 (-2) 0 1 0 (-1)) [41, 58, 56, 13])) (BT.lf (Ent.mk [1, 0, 1, 0] (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 0 1 0 0 0 0 1) (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 0 1 0 0 0 0 1) [20, 14, 59, 60])))))))
def ch1 : BT :=
  (BT.nd 48 (BT.nd 40 (BT.nd 36 (BT.nd 34 (BT.nd 33 (BT.lf (Ent.mk [2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 1 1 0 (-2) 1 0 2 0 0 0 1) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 0 1 (-1) 2 0 0 0 1) [15, 61, 14, 62])) (BT.lf (Ent.mk [3, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 1 1 0 0 0 1 0 0 0 1 (-1)) (Q.mk (-1) 0 1 0 (-2) 1 1 0 0 0 1 0 0 0 1 (-1)) [16, 60, 63, 14]))) (BT.nd 35 (BT.lf (Ent.mk [1, 2, 1, 0] (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 (-2) 1 0 2 0 0 0 1) (Q.mk 1 0 (-1) 2 2 0 (-1) 2 2 (-1) 0 2 0 0 0 1) [64, 15, 17, 65])) (BT.lf (Ent.mk [3, 2, 1, 0] (Q.mk (-1) 1 0 0 (-2) 1 1 0 (-2) 1 0 2 (-2) 1 0 1) (Q.mk 1 0 1 (-2) 2 0 1 (-2) 0 1 1 (-2) 0 0 1 (-1)) [62, 65, 66, 15])))) (BT.nd 38 (BT.nd 37 (BT.lf (Ent.mk [2, 3, 1, 0] (Q.mk (-1) 1 0 0 (-2) 1 1 0 (-2) 1 2 (-2) 0 0 1 (-1)) (Q.mk 1 0 (-1) 2 2 0 (-1) 2 0 1 (-1) 2 0 1 (-1) 1) [63, 67, 16, 68])) (BT.lf (Ent.mk [0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 0 1 (-1) 2 0 0 0 1) (Q.mk (-1) 0 1 0 (-2) 1 1 0 (-2) 1 0 2 0 0 0 1) [17, 69, 64, 70]))) (BT.nd 39 (BT.lf (Ent.mk [3, 1, 2, 0] (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 0 1 (-1) 2 0 1 (-1) 1) (Q.mk 1 (-1) 1 0 2 (-1) 1 0 2 (-1) 2 (-2) 0 0 1 (-1)) [70, 18, 71, 17])) (BT.lf (Ent.mk [2, 3, 2, 0] (Q.mk (-1) 1 0 0 0 1 0 0 0 2 (-1) 0 0 1 (-1) 1) (Q.mk (-1) 1 0 0 0 1 0 0 0 2 (-1) 0 0 1 (-1) 1) [28, 72, 18, 73]))))) (BT.nd 44 (BT.nd 42 (BT.nd 41 (BT.lf (Ent.mk [1, 2, 3, 0] (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) 0 1 1 (-2) 0 0 1 (-1)) (Q.mk 1 (-1) 1 0 2 (-1) 1 0 2 (-1) 0 2 2 (-1) 0 1) [74, 19, 67, 75])) (BT.lf (Ent.mk [3, 2, 3, 0] (Q.mk (-1) 1 0 0 0 1 0 0 0 1 1 (-2) 0 1 0 (-1)) (Q.mk (-1) 1 0 0 0 1 0 0 0 1 1 (-2) 0 1 0 (-1)) [30, 75, 73, 19]))) (BT.nd 43 (BT.lf (Ent.mk [2, 1, 0, 1] (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 (-1) 1 2 0 0 0 1) (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 1 (-1) 2 0 0 0 1) [59, 76, 20, 77])) (BT.lf (Ent.mk [3, 1, 0, 1] (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 0 1 0 0 0 1 (-1)) (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 0 1 0 0 0 1 (-1)) [60, 22, 78, 20])))) (BT.nd 46 (BT.nd 45 (BT.lf (Ent.mk [1, 2, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 1 2 2 (-1) 0 2 0 0 0 1) (Q.mk 1 (-1) 1 0 2 (-2) 1 2 2 (-1) 0 2 0 0 0 1) [79, 21, 76, 80])) (BT.lf (Ent.mk [3, 2, 0, 1] (Q.mk 1 (-1) 1 0 2 (-1) 1 0 2 (-1) 0 2 2 (-1) 0 1) (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) 0 1 1 (-2) 0 0 1 (-1)) [24, 80, 81, 21]))) (BT.nd 47 (BT.lf (Ent.mk [2, 3, 0, 1] (Q.mk 1 (-1) 1 0 2 (-1) 1 0 2 (-1) 2 (-2) 0 0 1 (-1)) (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 0 1 (-1) 2 0 1 (-1) 1) [25, 82, 22, 83])) (BT.lf (Ent.mk [0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 0 (-1) 2 2 (-1) 0 2 0 0 0 1) (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 (-2) 1 0 2 0 0 0 1) [23, 84, 26, 85])))))) (BT.nd 56 (BT.nd 52 (BT.nd 50 (BT.nd 49 (BT.lf (Ent.mk [3, 1, 2, 1] (Q.mk 1 0 0 0 2 0 (-1) 2 2 (-1) 0 2 2 (-1) 0 1) (Q.mk 1 0 0 0 2 0 1 (-2) 2 (-1) 2 (-2) 0 0 1 (-1)) [85, 24, 86, 23])) (BT.lf (Ent.mk [2, 3, 2, 1] (Q.mk 1 0 0 0 2 (-1) 1 0 4 (-2) 1 0 2 (-1) 0 1) (Q.mk 1 0 0 0 2 1 (-1) 0 0 2 (-1) 0 0 1 (-1) 1) [81, 87, 24, 88]))) (BT.nd 51 (BT.lf (Ent.mk [1, 2, 3, 1] (Q.mk 1 0 0 0 2 0 1 (-2) 2 (-1) 2 (-2) 0 0 1 (-1)) (Q.mk 1 0 0 0 2 0 (-1) 2 2 (-1) 0 2 2 (-1) 0 1) [89, 25, 29, 90])) (BT.lf (Ent.mk [3, 2, 3, 1] (Q.mk 1 0 0 0 2 (-1) 1 0 2 (-1) 2 (-2) 2 (-1) 1 (-1)) (Q.mk 1 0 0 0 2 0 1 (-2) 0 1 1 (-2) 0 1 0 (-1)) [83, 90, 88, 25])))) (BT.nd 54 (BT.nd 53 (BT.lf (Ent.mk [1, 0, 1, 2] (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 1 (-1) 2 0 0 0 1) (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 (-1) 1 2 0 0 0 1) [69, 26, 91, 92])) (BT.lf (Ent.mk [3, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 0 (-1) 2 0 1 (-1) 2 0 1 (-1) 1) (Q.mk (-1) 1 0 0 (-2) 1 1 0 (-2) 1 2 (-2) 0 0 1 (-1)) [27, 92, 93, 26]))) (BT.nd 55 (BT.lf (Ent.mk [2, 3, 1, 2] (Q.mk 1 0 0 0 2 0 (-1) 2 2 1 (-2) 2 0 1 (-1) 1) (Q.mk 1 0 0 0 2 0 (-1) 2 2 1 (-2) 2 0 1 (-1) 1) [93, 94, 27, 95])) (BT.lf (Ent.mk [1, 2, 3, 2] (Q.mk 1 0 0 0 2 1 (-1) 0 0 2 (-1) 0 0 1 (-1) 1) (Q.mk 1 0 0 0 2 (-1) 1 0 4 (-2) 1 0 2 (-1) 0 1) [96, 28, 94, 97]))))) (BT.nd 60 (BT.nd 58 (BT.nd 57 (BT.lf (Ent.mk [3, 2, 3, 2] (Q.mk 1 0 0 0 0 1 0 0 0 2 (-1) 0 0 1 0 (-1)) (Q.mk 1 0 0 0 0 1 0 0 0 2 (-1) 0 0 1 0 (-1)) [73, 97, 30, 28])) (BT.lf (Ent.mk [0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 0 1 (-2) 0 1 1 (-2) 0 0 1 (-1)) (Q.mk (-1) 1 0 0 (-2) 1 1 0 (-2) 1 0 2 (-2) 1 0 1) [29, 98, 89, 99]))) (BT.nd 59 (BT.lf (Ent.mk [3, 1, 2, 3] (Q.mk 1 0 0 0 2 0 1 (-2) 0 1 1 (-2) 0 1 0 (-1)) (Q.mk 1 0 0 0 2 (-1) 1 0 2 (-1) 2 (-2) 2 (-1) 1 (-1)) [99, 30, 100, 29])) (BT.lf (Ent.mk [2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 (-1) 1 2 0 0 0 1) (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 1 (-1) 2 0 0 0 1) [42, 101, 31, 102])))) (BT.nd 62 (BT.nd 61 (BT.lf (Ent.mk [3, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 0 1 0 0 0 1 (-1)) (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 0 1 0 0 0 1 (-1)) [43, 33, 103, 31])) (BT.lf (Ent.mk [1, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 1 2 (-2) 1 0 2 0 0 0 1) (Q.mk 1 (-1) 0 2 2 (-2) 1 2 2 (-1) 0 2 0 0 0 1) [104, 32, 101, 105]))) (BT.nd 63 (BT.lf (Ent.mk [3, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 1 1 0 (-2) 1 0 2 (-2) 1 0 1) (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) 0 1 1 (-2) 0 0 1 (-1)) [35, 105, 106, 32])) (BT.lf (Ent.mk [2, 3, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 1 1 0 (-2) 1 2 (-2) 0 0 1 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 0 1 (-1) 2 0 1 (-1) 1) [36, 107, 33, 108])))))))
def ch2 : BT :=
  (BT.nd 80 (BT.nd 72 (BT.nd 68 (BT.nd 66 (BT.nd 65 (BT.lf (Ent.mk [0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 (-2) 1 0 2 0 0 0 1) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 (-2) 1 0 2 0 0 0 1) [34, 109, 37, 110])) (BT.lf (Ent.mk [3, 1, 2, 1, 0] (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 (-2) 1 0 2 (-2) 1 0 1) (Q.mk 1 0 1 (-2) 2 0 1 (-2) 2 (-1) 2 (-2) 0 0 1 (-1)) [110, 35, 111, 34]))) (BT.nd 67 (BT.lf (Ent.mk [2, 3, 2, 1, 0] (Q.mk (-1) 1 0 0 (-2) 1 1 0 (-4) 2 1 0 (-2) 1 0 1) (Q.mk 1 1 (-1) 0 2 1 (-1) 0 0 2 (-1) 0 0 1 (-1) 1) [106, 112, 35, 113])) (BT.lf (Ent.mk [1, 2, 3, 1, 0] (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) (-2) 1 2 (-2) 0 0 1 (-1)) (Q.mk 1 0 (-1) 2 2 0 (-1) 2 2 (-1) 0 2 2 (-1) 0 1) [114, 36, 40, 115])))) (BT.nd 70 (BT.nd 69 (BT.lf (Ent.mk [3, 2, 3, 1, 0] (Q.mk (-1) 1 0 0 (-2) 1 1 0 (-2) 1 2 (-2) (-2) 1 1 (-1)) (Q.mk 1 0 1 (-2) 2 0 1 (-2) 0 1 1 (-2) 0 1 0 (-1)) [108, 115, 113, 36])) (BT.lf (Ent.mk [1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 1 (-1) 2 0 0 0 1) (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 (-1) 1 2 0 0 0 1) [52, 37, 116, 117]))) (BT.nd 71 (BT.lf (Ent.mk [3, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 0 1 (-1) 2 0 1 (-1) 1) (Q.mk (-1) 0 1 0 (-2) 1 1 0 (-2) 1 2 (-2) 0 0 1 (-1)) [38, 117, 118, 37])) (BT.lf (Ent.mk [2, 3, 1, 2, 0] (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 (-2) 3 (-2) 2 0 1 (-1) 1) (Q.mk 1 0 (-1) 2 2 0 (-1) 2 2 1 (-2) 2 0 1 (-1) 1) [118, 119, 38, 120]))))) (BT.nd 76 (BT.nd 74 (BT.nd 73 (BT.lf (Ent.mk [1, 2, 3, 2, 0] (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 0 2 (-1) 0 0 1 (-1) 1) (Q.mk 1 (-1) 1 0 2 (-1) 1 0 4 (-2) 1 0 2 (-1) 0 1) [121, 39, 119, 122])) (BT.lf (Ent.mk [3, 2, 3, 2, 0] (Q.mk (-1) 1 0 0 0 1 0 0 0 2 (-1) 0 0 1 0 (-1)) (Q.mk (-1) 1 0 0 0 1 0 0 0 2 (-1) 0 0 1 0 (-1)) [56, 122, 41, 39]))) (BT.nd 75 (BT.lf (Ent.mk [0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) 0 1 1 (-2) 0 0 1 (-1)) (Q.mk (-1) 0 1 0 (-2) 1 1 0 (-2) 1 0 2 (-2) 1 0 1) [40, 123, 114, 124])) (BT.lf (Ent.mk [3, 1, 2, 3, 0] (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) 0 1 1 (-2) 0 1 0 (-1)) (Q.mk 1 (-1) 1 0 2 (-1) 1 0 2 (-1) 2 (-2) 2 (-1) 1 (-1)) [124, 41, 125, 40])))) (BT.nd 78 (BT.nd 77 (BT.lf (Ent.mk [1, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 1 2 0 (-1) 1 2 0 0 0 1) (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 2 (-1) 0 2 0 0 0 1) [126, 42, 44, 127])) (BT.lf (Ent.mk [3, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 (-1) 1 2 0 (-1) 1 1) (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 1 1 (-2) 0 0 1 (-1)) [102, 127, 128, 42]))) (BT.nd 79 (BT.lf (Ent.mk [2, 3, 1, 0, 1] (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 (-1) 3 (-2) 0 0 1 (-1)) (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 1 (-1) 2 0 1 (-1) 1) [103, 129, 43, 130])) (BT.lf (Ent.mk [0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) 1 2 2 (-1) 0 2 0 0 0 1) (Q.mk (-1) 0 1 0 (-2) 0 1 2 (-2) 1 0 2 0 0 0 1) [44, 131, 126, 132])))))) (BT.nd 88 (BT.nd 84 (BT.nd 82 (BT.nd 81 (BT.lf (Ent.mk [3, 1, 2, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 1 2 2 (-1) 0 2 2 (-1) 0 1) (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 2 (-1) 2 (-2) 0 0 1 (-1)) [132, 45, 133, 44])) (BT.lf (Ent.mk [2, 3, 2, 0, 1] (Q.mk 1 (-1) 1 0 2 (-1) 1 0 4 (-2) 1 0 2 (-1) 0 1) (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 0 2 (-1) 0 0 1 (-1) 1) [49, 134, 45, 135]))) (BT.nd 83 (BT.lf (Ent.mk [1, 2, 3, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 2 (-1) 2 (-2) 0 0 1 (-1)) (Q.mk 1 (-1) 1 0 2 (-2) 1 2 2 (-1) 0 2 2 (-1) 0 1) [136, 46, 129, 137])) (BT.lf (Ent.mk [3, 2, 3, 0, 1] (Q.mk 1 (-1) 1 0 2 (-1) 1 0 2 (-1) 2 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) 0 1 1 (-2) 0 1 0 (-1)) [51, 137, 135, 46])))) (BT.nd 86 (BT.nd 85 (BT.lf (Ent.mk [1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 2 (-1) 0 2 0 0 0 1) (Q.mk 1 (-1) 1 0 2 (-2) 1 2 0 (-1) 1 2 0 0 0 1) [131, 47, 138, 139])) (BT.lf (Ent.mk [3, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 0 (-1) 2 2 (-1) 0 2 2 (-1) 0 1) (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) (-2) 1 2 (-2) 0 0 1 (-1)) [48, 139, 140, 47]))) (BT.nd 87 (BT.lf (Ent.mk [2, 3, 1, 2, 1] (Q.mk 1 0 0 0 2 0 (-1) 2 4 (-1) (-1) 2 2 (-1) 0 1) (Q.mk 1 0 0 0 2 1 (-1) 0 2 1 (-2) 2 0 1 (-1) 1) [140, 141, 48, 142])) (BT.lf (Ent.mk [1, 2, 3, 2, 1] (Q.mk 1 0 0 0 4 (-1) 0 0 4 (-2) 1 0 2 (-1) 0 1) (Q.mk 1 0 0 0 4 (-1) 0 0 4 (-2) 1 0 2 (-1) 0 1) [143, 49, 141, 144]))))) (BT.nd 92 (BT.nd 90 (BT.nd 89 (BT.lf (Ent.mk [3, 2, 3, 2, 1] (Q.mk 1 0 0 0 2 (-1) 1 0 4 (-2) 1 0 2 (-1) 1 (-1)) (Q.mk 1 0 0 0 2 1 (-1) 0 0 2 (-1) 0 0 1 0 (-1)) [135, 144, 51, 49])) (BT.lf (Ent.mk [0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 0 1 (-2) 2 (-1) 2 (-2) 0 0 1 (-1)) (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 (-2) 1 0 2 (-2) 1 0 1) [50, 145, 57, 146]))) (BT.nd 91 (BT.lf (Ent.mk [3, 1, 2, 3, 1] (Q.mk 1 0 0 0 2 0 1 (-2) 2 (-1) 2 (-2) 2 (-1) 1 (-1)) (Q.mk 1 0 0 0 2 0 1 (-2) 2 (-1) 2 (-2) 2 (-1) 1 (-1)) [146, 51, 147, 50])) (BT.lf (Ent.mk [2, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 0 (-1) 4 0 0 0 1) (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 0 (-1) 4 0 0 0 1) [116, 138, 52, 148])))) (BT.nd 94 (BT.nd 93 (BT.lf (Ent.mk [3, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 1 (-1) 2 0 1 (-1) 1) (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 (-1) 3 (-2) 0 0 1 (-1)) [117, 53, 149, 52])) (BT.lf (Ent.mk [2, 3, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 0 (-1) 2 2 1 (-2) 2 0 1 (-1) 1) (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 (-2) 3 (-2) 2 0 1 (-1) 1) [54, 150, 53, 151]))) (BT.nd 95 (BT.lf (Ent.mk [1, 2, 3, 1, 2] (Q.mk 1 0 0 0 2 1 (-1) 0 2 1 (-2) 2 0 1 (-1) 1) (Q.mk 1 0 0 0 2 0 (-1) 2 4 (-1) (-1) 2 2 (-1) 0 1) [152, 54, 55, 153])) (BT.lf (Ent.mk [3, 2, 3, 1, 2] (Q.mk 1 0 0 0 2 0 (-1) 2 2 1 (-2) 2 2 0 (-1) 1) (Q.mk 1 0 0 0 2 0 1 (-2) 2 1 0 (-2) 0 1 0 (-1)) [151, 153, 142, 54])))))))
def ch3 : BT :=
  (BT.nd 112 (BT.nd 104 (BT.nd 100 (BT.nd 98 (BT.nd 97 (BT.lf (Ent.mk [0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 1 (-1) 0 0 2 (-1) 0 0 1 (-1) 1) (Q.mk (-1) 1 0 0 (-2) 1 1 0 (-4) 2 1 0 (-2) 1 0 1) [55, 154, 152, 155])) (BT.lf (Ent.mk [3, 1, 2, 3, 2] (Q.mk 1 0 0 0 2 1 (-1) 0 0 2 (-1) 0 0 1 0 (-1)) (Q.mk 1 0 0 0 2 (-1) 1 0 4 (-2) 1 0 2 (-1) 1 (-1)) [155, 56, 156, 55]))) (BT.nd 99 (BT.lf (Ent.mk [1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 1 1 (-2) 0 0 1 (-1)) (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 (-1) 1 2 0 (-1) 1 1) [123, 57, 157, 158])) (BT.lf (Ent.mk [3, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 0 1 (-2) 0 1 1 (-2) 0 1 0 (-1)) (Q.mk (-1) 1 0 0 (-2) 1 1 0 (-2) 1 2 (-2) (-2) 1 1 (-1)) [58, 158, 159, 57])))) (BT.nd 102 (BT.nd 101 (BT.lf (Ent.mk [2, 3, 1, 2, 3] (Q.mk 1 0 0 0 2 0 1 (-2) 2 1 0 (-2) 0 1 0 (-1)) (Q.mk 1 0 0 0 2 0 (-1) 2 2 1 (-2) 2 2 0 (-1) 1) [159, 156, 58, 160])) (BT.lf (Ent.mk [1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 1 2 0 (-1) 1 2 0 0 0 1) (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 2 (-1) 0 2 0 0 0 1) [161, 59, 61, 162]))) (BT.nd 103 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 (-1) 1 2 0 (-1) 1 1) (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 1 1 (-2) 0 0 1 (-1)) [77, 162, 163, 59])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 (-1) 3 (-2) 0 0 1 (-1)) (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 1 (-1) 2 0 1 (-1) 1) [78, 164, 60, 165]))))) (BT.nd 108 (BT.nd 106 (BT.nd 105 (BT.lf (Ent.mk [0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 0 1 2 (-2) 1 0 2 0 0 0 1) (Q.mk (-1) 0 0 2 (-2) 0 1 2 (-2) 1 0 2 0 0 0 1) [61, 166, 161, 167])) (BT.lf (Ent.mk [3, 1, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 1 2 (-2) 1 0 2 (-2) 1 0 1) (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 2 (-1) 2 (-2) 0 0 1 (-1)) [167, 62, 168, 61]))) (BT.nd 107 (BT.lf (Ent.mk [2, 3, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 1 1 0 (-4) 2 1 0 (-2) 1 0 1) (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 0 2 (-1) 0 0 1 (-1) 1) [66, 169, 62, 170])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) (-2) 1 2 (-2) 0 0 1 (-1)) (Q.mk 1 (-1) 0 2 2 (-2) 1 2 2 (-1) 0 2 2 (-1) 0 1) [171, 63, 164, 172])))) (BT.nd 110 (BT.nd 109 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 1 1 0 (-2) 1 2 (-2) (-2) 1 1 (-1)) (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) 0 1 1 (-2) 0 1 0 (-1)) [68, 172, 170, 63])) (BT.lf (Ent.mk [1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 (-2) 1 0 2 0 0 0 1) (Q.mk 1 (-1) 0 2 2 (-2) 1 2 0 (-1) 1 2 0 0 0 1) [166, 64, 173, 174]))) (BT.nd 111 (BT.lf (Ent.mk [3, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 (-2) 1 0 2 (-2) 1 0 1) (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) (-2) 1 2 (-2) 0 0 1 (-1)) [65, 174, 175, 64])) (BT.lf (Ent.mk [2, 3, 1, 2, 1, 0] (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 (-4) 3 (-1) 2 (-2) 1 0 1) (Q.mk 1 1 (-1) 0 2 1 (-1) 0 2 1 (-2) 2 0 1 (-1) 1) [175, 176, 65, 177])))))) (BT.nd 120 (BT.nd 116 (BT.nd 114 (BT.nd 113 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0] (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 2 1 0 (-2) 1 0 1) (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 (-2) 1 0 2 (-1) 0 1) [178, 66, 176, 179])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0] (Q.mk (-1) 1 0 0 (-2) 1 1 0 (-4) 2 1 0 (-2) 1 1 (-1)) (Q.mk 1 1 (-1) 0 2 1 (-1) 0 0 2 (-1) 0 0 1 0 (-1)) [170, 179, 68, 66]))) (BT.nd 115 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) (-2) 1 2 (-2) 0 0 1 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 (-2) 1 0 2 (-2) 1 0 1) [67, 180, 74, 181])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0] (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) (-2) 1 2 (-2) (-2) 1 1 (-1)) (Q.mk 1 0 1 (-2) 2 0 1 (-2) 2 (-1) 2 (-2) 2 (-1) 1 (-1)) [181, 68, 182, 67])))) (BT.nd 118 (BT.nd 117 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 0 (-1) 4 0 0 0 1) (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 0 (-1) 4 0 0 0 1) [91, 173, 69, 183])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 1 (-1) 2 0 1 (-1) 1) (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 (-1) 3 (-2) 0 0 1 (-1)) [92, 70, 184, 69]))) (BT.nd 119 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 (-2) 3 (-2) 2 0 1 (-1) 1) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 (-2) 3 (-2) 2 0 1 (-1) 1) [71, 185, 70, 186])) (BT.lf (Ent.mk [1, 2, 3, 1, 2, 0] (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 (-2) 3 (-2) 2 0 1 (-1) 1) (Q.mk 1 0 (-1) 2 2 0 (-1) 2 4 (-1) (-1) 2 2 (-1) 0 1) [187, 71, 72, 188]))))) (BT.nd 124 (BT.nd 122 (BT.nd 121 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 0] (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 (-2) 3 (-2) 2 (-2) 2 (-1) 1) (Q.mk 1 0 1 (-2) 2 0 1 (-2) 2 1 0 (-2) 0 1 0 (-1)) [186, 188, 177, 71])) (BT.lf (Ent.mk [0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 0 2 (-1) 0 0 1 (-1) 1) (Q.mk (-1) 0 1 0 (-2) 1 1 0 (-4) 2 1 0 (-2) 1 0 1) [72, 189, 187, 190]))) (BT.nd 123 (BT.lf (Ent.mk [3, 1, 2, 3, 2, 0] (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 0 2 (-1) 0 0 1 0 (-1)) (Q.mk 1 (-1) 1 0 2 (-1) 1 0 4 (-2) 1 0 2 (-1) 1 (-1)) [190, 73, 191, 72])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 1 1 (-2) 0 0 1 (-1)) (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 (-1) 1 2 0 (-1) 1 1) [98, 74, 192, 193])))) (BT.nd 126 (BT.nd 125 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) 0 1 1 (-2) 0 1 0 (-1)) (Q.mk (-1) 0 1 0 (-2) 1 1 0 (-2) 1 2 (-2) (-2) 1 1 (-1)) [75, 193, 194, 74])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0] (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) (-2) 3 0 (-2) 0 1 0 (-1)) (Q.mk 1 0 (-1) 2 2 0 (-1) 2 2 1 (-2) 2 2 0 (-1) 1) [194, 191, 75, 195]))) (BT.nd 127 (BT.lf (Ent.mk [0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) 1 2 0 (-1) 1 2 0 0 0 1) (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 (-2) 1 0 2 0 0 0 1) [76, 196, 79, 197])) (BT.lf (Ent.mk [3, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 1 2 0 (-1) 1 2 0 (-1) 1 1) (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 2 (-1) 2 (-2) 0 0 1 (-1)) [197, 77, 198, 76])))))))
def ch4 : BT :=
  (BT.nd 144 (BT.nd 136 (BT.nd 132 (BT.nd 130 (BT.nd 129 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 (-2) 3 0 0 (-1) 1 1) (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 2 (-1) 0 0 1 (-1) 1) [163, 199, 77, 200])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 0 (-1) 3 (-2) 0 0 1 (-1)) (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 2 (-1) 0 2 2 (-1) 0 1) [201, 78, 82, 202]))) (BT.nd 131 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 (-1) 3 (-2) 0 (-1) 2 (-1)) (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 1 1 (-2) 0 1 0 (-1)) [165, 202, 200, 78])) (BT.lf (Ent.mk [1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 2 (-1) 0 2 0 0 0 1) (Q.mk (-1) 0 1 0 (-2) 0 1 2 0 (-1) 1 2 0 0 0 1) [84, 79, 203, 204])))) (BT.nd 134 (BT.nd 133 (BT.lf (Ent.mk [3, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) 1 2 2 (-1) 0 2 2 (-1) 0 1) (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) (-2) 1 2 (-2) 0 0 1 (-1)) [80, 204, 205, 79])) (BT.lf (Ent.mk [2, 3, 1, 2, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 1 2 4 (-3) 1 2 2 (-1) 0 1) (Q.mk 1 0 (-1) 2 2 1 (-3) 4 2 1 (-2) 2 0 1 (-1) 1) [205, 206, 80, 207]))) (BT.nd 135 (BT.lf (Ent.mk [1, 2, 3, 2, 0, 1] (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-2) 1 0 2 (-1) 0 1) (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-2) 1 0 2 (-1) 0 1) [208, 81, 206, 209])) (BT.lf (Ent.mk [3, 2, 3, 2, 0, 1] (Q.mk 1 (-1) 1 0 2 (-1) 1 0 4 (-2) 1 0 2 (-1) 1 (-1)) (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 0 2 (-1) 0 0 1 0 (-1)) [88, 209, 83, 81]))))) (BT.nd 140 (BT.nd 138 (BT.nd 137 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 2 (-1) 2 (-2) 0 0 1 (-1)) (Q.mk (-1) 0 1 0 (-2) 0 1 2 (-2) 1 0 2 (-2) 1 0 1) [82, 210, 201, 211])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 2 (-1) 2 (-2) 2 (-1) 1 (-1)) (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 2 (-1) 2 (-2) 2 (-1) 1 (-1)) [211, 83, 212, 82]))) (BT.nd 139 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 0 0 (-1) 4 0 0 0 1) (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 0 0 (-1) 4 0 0 0 1) [203, 91, 84, 213])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 2 (-1) 0 2 2 (-1) 0 1) (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 0 (-1) 3 (-2) 0 0 1 (-1)) [204, 85, 214, 84])))) (BT.nd 142 (BT.nd 141 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 0 (-1) 2 4 (-1) (-1) 2 2 (-1) 0 1) (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 (-2) 3 (-2) 2 0 1 (-1) 1) [86, 215, 85, 216])) (BT.lf (Ent.mk [1, 2, 3, 1, 2, 1] (Q.mk 1 0 0 0 4 (-1) 0 0 4 (-1) (-1) 2 2 (-1) 0 1) (Q.mk 1 0 0 0 4 (-1) 0 0 4 (-1) (-1) 2 2 (-1) 0 1) [217, 86, 87, 218]))) (BT.nd 143 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 1] (Q.mk 1 0 0 0 2 0 (-1) 2 4 (-1) (-1) 2 2 0 (-1) 1) (Q.mk 1 0 0 0 2 1 (-1) 0 2 1 0 (-2) 0 1 0 (-1)) [216, 218, 95, 86])) (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 (-2) 1 0 2 (-1) 0 1) (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 2 1 0 (-2) 1 0 1) [87, 219, 217, 220])))))) (BT.nd 152 (BT.nd 148 (BT.nd 146 (BT.nd 145 (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1] (Q.mk 1 0 0 0 4 (-1) 0 0 4 (-2) 1 0 2 (-1) 1 (-1)) (Q.mk 1 0 0 0 4 (-1) 0 0 4 (-2) 1 0 2 (-1) 1 (-1)) [220, 88, 221, 87])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 2 (-1) 2 (-2) 0 0 1 (-1)) (Q.mk 1 (-1) 1 0 2 (-2) 1 2 0 (-1) 1 2 0 (-1) 1 1) [210, 89, 222, 223]))) (BT.nd 147 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 0 1 (-2) 2 (-1) 2 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) (-2) 1 2 (-2) (-2) 1 1 (-1)) [90, 223, 224, 89])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1] (Q.mk 1 0 0 0 2 0 1 (-2) 4 (-1) 1 (-2) 2 (-1) 1 (-1)) (Q.mk 1 0 0 0 2 1 (-1) 0 2 1 (-2) 2 2 0 (-1) 1) [224, 221, 90, 225])))) (BT.nd 150 (BT.nd 149 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 0 (-1) 4 0 0 (-1) 3) (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 0 3 (-4) 0 0 1 (-1)) [183, 213, 226, 91])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 2 (-3) 4 0 1 (-1) 1) (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 2 (-3) 4 0 1 (-1) 1) [184, 227, 92, 228]))) (BT.nd 151 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 1 (-3) 4 2 1 (-2) 2 0 1 (-1) 1) (Q.mk 1 (-1) 1 0 2 (-2) 1 2 4 (-3) 1 2 2 (-1) 0 1) [229, 93, 227, 230])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 0 (-1) 2 2 1 (-2) 2 2 0 (-1) 1) (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) (-2) 3 0 (-2) 0 1 0 (-1)) [95, 230, 216, 93]))))) (BT.nd 156 (BT.nd 154 (BT.nd 153 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 1 (-1) 0 2 1 (-2) 2 0 1 (-1) 1) (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 (-4) 3 (-1) 2 (-2) 1 0 1) [94, 231, 96, 232])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 2] (Q.mk 1 0 0 0 2 1 (-1) 0 2 1 (-2) 2 2 0 (-1) 1) (Q.mk 1 0 0 0 2 0 1 (-2) 4 (-1) 1 (-2) 2 (-1) 1 (-1)) [232, 95, 233, 94]))) (BT.nd 155 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 2 (-1) 0 0 1 (-1) 1) (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 (-2) 3 0 0 (-1) 1 1) [189, 96, 234, 235])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 1 (-1) 0 0 2 (-1) 0 0 1 0 (-1)) (Q.mk (-1) 1 0 0 (-2) 1 1 0 (-4) 2 1 0 (-2) 1 1 (-1)) [97, 235, 236, 96])))) (BT.nd 158 (BT.nd 157 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2] (Q.mk 1 0 0 0 2 1 (-1) 0 2 1 0 (-2) 0 1 0 (-1)) (Q.mk 1 0 0 0 2 0 (-1) 2 4 (-1) (-1) 2 2 0 (-1) 1) [236, 100, 97, 237])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 0 3 (-4) 0 0 1 (-1)) (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 0 (-1) 4 0 0 (-1) 3) [192, 222, 98, 238]))) (BT.nd 159 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 1 1 (-2) 0 1 0 (-1)) (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 (-1) 3 (-2) 0 (-1) 2 (-1)) [193, 99, 239, 98])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 0 1 (-2) 2 1 0 (-2) 0 1 0 (-1)) (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 (-2) 3 (-2) 2 (-2) 2 (-1) 1) [100, 240, 99, 241])))))))
def ch5 : BT :=
  (BT.nd 176 (BT.nd 168 (BT.nd 164 (BT.nd 162 (BT.nd 161 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3] (Q.mk 1 0 0 0 2 0 1 (-2) 2 1 0 (-2) 2 0 0 (-1)) (Q.mk 1 0 0 0 2 0 1 (-2) 2 1 0 (-2) 2 0 0 (-1)) [241, 237, 225, 100])) (BT.lf (Ent.mk [0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 0 1 2 0 (-1) 1 2 0 0 0 1) (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 (-2) 1 0 2 0 0 0 1) [101, 242, 104, 243]))) (BT.nd 163 (BT.lf (Ent.mk [3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 1 2 0 (-1) 1 2 0 (-1) 1 1) (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 2 (-1) 2 (-2) 0 0 1 (-1)) [243, 102, 244, 101])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 (-2) 3 0 0 (-1) 1 1) (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 2 (-1) 0 0 1 (-1) 1) [128, 245, 102, 246])))) (BT.nd 166 (BT.nd 165 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) 0 (-1) 3 (-2) 0 0 1 (-1)) (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 2 (-1) 0 2 2 (-1) 0 1) [247, 103, 107, 248])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 (-1) 3 (-2) 0 (-1) 2 (-1)) (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 1 1 (-2) 0 1 0 (-1)) [130, 248, 246, 103]))) (BT.nd 167 (BT.lf (Ent.mk [1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 (-2) 1 0 2 0 0 0 1) (Q.mk (-1) 0 0 2 (-2) 0 1 2 0 (-1) 1 2 0 0 0 1) [109, 104, 249, 250])) (BT.lf (Ent.mk [3, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 0 1 2 (-2) 1 0 2 (-2) 1 0 1) (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) (-2) 1 2 (-2) 0 0 1 (-1)) [105, 250, 251, 104]))))) (BT.nd 172 (BT.nd 170 (BT.nd 169 (BT.lf (Ent.mk [2, 3, 1, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 1 2 (-4) 1 1 2 (-2) 1 0 1) (Q.mk 1 1 (-2) 2 2 1 (-3) 4 2 1 (-2) 2 0 1 (-1) 1) [251, 252, 105, 253])) (BT.lf (Ent.mk [1, 2, 3, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 2 1 0 (-2) 1 0 1) (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-2) 1 0 2 (-1) 0 1) [254, 106, 252, 255]))) (BT.nd 171 (BT.lf (Ent.mk [3, 2, 3, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 1 1 0 (-4) 2 1 0 (-2) 1 1 (-1)) (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 0 2 (-1) 0 0 1 0 (-1)) [113, 255, 108, 106])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) (-2) 1 2 (-2) 0 0 1 (-1)) (Q.mk (-1) 0 0 2 (-2) 0 1 2 (-2) 1 0 2 (-2) 1 0 1) [107, 256, 247, 257])))) (BT.nd 174 (BT.nd 173 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) (-2) 1 2 (-2) (-2) 1 1 (-1)) (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 2 (-1) 2 (-2) 2 (-1) 1 (-1)) [257, 108, 258, 107])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 0 0 (-1) 4 0 0 0 1) (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 0 0 (-1) 4 0 0 0 1) [249, 116, 109, 259]))) (BT.nd 175 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 (-2) 1 0 2 (-2) 1 0 1) (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 0 (-1) 3 (-2) 0 0 1 (-1)) [250, 110, 260, 109])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 (-4) 3 (-1) 2 (-2) 1 0 1) (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 (-2) 3 (-2) 2 0 1 (-1) 1) [111, 261, 110, 262])))))) (BT.nd 184 (BT.nd 180 (BT.nd 178 (BT.nd 177 (BT.lf (Ent.mk [1, 2, 3, 1, 2, 1, 0] (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 3 (-1) 2 (-2) 1 0 1) (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 (-1) (-1) 2 2 (-1) 0 1) [263, 111, 112, 264])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 1, 0] (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 (-4) 3 (-1) 2 (-2) 2 (-1) 1) (Q.mk 1 1 (-1) 0 2 1 (-1) 0 2 1 0 (-2) 0 1 0 (-1)) [262, 264, 120, 111]))) (BT.nd 179 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 2 1 0 (-2) 1 0 1) (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 2 1 0 (-2) 1 0 1) [112, 265, 263, 266])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0] (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 2 1 0 (-2) 1 1 (-1)) (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 (-2) 1 0 2 (-1) 1 (-1)) [266, 113, 267, 112])))) (BT.nd 182 (BT.nd 181 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) (-2) 1 2 (-2) 0 0 1 (-1)) (Q.mk 1 (-1) 0 2 2 (-2) 1 2 0 (-1) 1 2 0 (-1) 1 1) [256, 114, 268, 269])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) (-2) 1 2 (-2) (-2) 1 1 (-1)) (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) (-2) 1 2 (-2) (-2) 1 1 (-1)) [115, 269, 270, 114]))) (BT.nd 183 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0] (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) (-4) 3 1 (-2) (-2) 1 1 (-1)) (Q.mk 1 1 (-1) 0 2 1 (-1) 0 2 1 (-2) 2 2 0 (-1) 1) [270, 267, 115, 271])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 0 (-1) 4 0 0 (-1) 3) (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 0 3 (-4) 0 0 1 (-1)) [148, 259, 272, 116]))))) (BT.nd 188 (BT.nd 186 (BT.nd 185 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 2 (-3) 4 0 1 (-1) 1) (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 2 (-3) 4 0 1 (-1) 1) [149, 273, 117, 274])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 (-2) 3 (-2) 2 0 1 (-1) 1) (Q.mk 1 (-1) 0 2 2 (-2) 1 2 4 (-3) 1 2 2 (-1) 0 1) [275, 118, 273, 276]))) (BT.nd 187 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 (-2) 3 (-2) 2 (-2) 2 (-1) 1) (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) (-2) 3 0 (-2) 0 1 0 (-1)) [120, 276, 262, 118])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 (-2) 3 (-2) 2 0 1 (-1) 1) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 (-4) 3 (-1) 2 (-2) 1 0 1) [119, 277, 121, 278])))) (BT.nd 190 (BT.nd 189 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 (-2) 3 (-2) 2 (-2) 2 (-1) 1) (Q.mk 1 0 1 (-2) 2 0 1 (-2) 4 (-1) 1 (-2) 2 (-1) 1 (-1)) [278, 120, 279, 119])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 2 (-1) 0 0 1 (-1) 1) (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 (-2) 3 0 0 (-1) 1 1) [154, 121, 280, 281]))) (BT.nd 191 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 0 2 (-1) 0 0 1 0 (-1)) (Q.mk (-1) 0 1 0 (-2) 1 1 0 (-4) 2 1 0 (-2) 1 1 (-1)) [122, 281, 282, 121])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 0] (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 (-2) 3 0 (-2) 0 1 0 (-1)) (Q.mk 1 0 (-1) 2 2 0 (-1) 2 4 (-1) (-1) 2 2 0 (-1) 1) [282, 125, 122, 283])))))))
def ch6 : BT :=
  (BT.nd 208 (BT.nd 200 (BT.nd 196 (BT.nd 194 (BT.nd 193 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 0 3 (-4) 0 0 1 (-1)) (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 0 (-1) 4 0 0 (-1) 3) [157, 268, 123, 284])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 1 1 (-2) 0 1 0 (-1)) (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 (-1) 3 (-2) 0 (-1) 2 (-1)) [158, 124, 285, 123]))) (BT.nd 195 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) (-2) 3 0 (-2) 0 1 0 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 (-2) 3 (-2) 2 (-2) 2 (-1) 1) [125, 286, 124, 287])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0] (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) (-2) 3 0 (-2) (-2) 2 0 (-1)) (Q.mk 1 0 1 (-2) 2 0 1 (-2) 2 1 0 (-2) 2 0 0 (-1)) [287, 283, 271, 125])))) (BT.nd 198 (BT.nd 197 (BT.lf (Ent.mk [1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 (-1) 1 2 0 0 0 1) (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 (-1) 1 2 0 0 0 1) [242, 126, 288, 289])) (BT.lf (Ent.mk [3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) 1 2 0 (-1) 1 2 0 (-1) 1 1) (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) (-2) 1 2 (-2) 0 0 1 (-1)) [127, 289, 290, 126]))) (BT.nd 199 (BT.lf (Ent.mk [2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 1 2 2 (-3) 2 2 0 (-1) 1 1) (Q.mk 1 1 (-1) 0 2 2 (-3) 2 2 1 (-2) 2 0 1 (-1) 1) [290, 291, 127, 292])) (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-3) 3 0 0 (-2) 3 0 0 (-1) 1 1) (Q.mk 3 (-1) 0 0 6 (-3) 1 0 4 (-2) 1 0 2 (-1) 0 1) [293, 128, 291, 294]))))) (BT.nd 204 (BT.nd 202 (BT.nd 201 (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 (-2) 3 0 0 (-1) 2 (-1)) (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 2 (-1) 0 0 1 0 (-1)) [246, 294, 130, 128])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 0 (-1) 3 (-2) 0 0 1 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 (-2) 1 0 2 (-2) 1 0 1) [129, 295, 136, 296]))) (BT.nd 203 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 0 (-1) 3 (-2) 0 (-1) 2 (-1)) (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 2 (-1) 2 (-2) 2 (-1) 1 (-1)) [296, 130, 297, 129])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 0 0 (-1) 4 0 0 0 1) (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 0 0 (-1) 4 0 0 0 1) [138, 288, 131, 298])))) (BT.nd 206 (BT.nd 205 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 2 (-1) 0 2 2 (-1) 0 1) (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) 0 (-1) 3 (-2) 0 0 1 (-1)) [139, 132, 299, 131])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) 1 2 4 (-3) 1 2 2 (-1) 0 1) (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 (-2) 3 (-2) 2 0 1 (-1) 1) [133, 300, 132, 301]))) (BT.nd 207 (BT.lf (Ent.mk [1, 2, 3, 1, 2, 0, 1] (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-3) 1 2 2 (-1) 0 1) (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 (-1) (-1) 2 2 (-1) 0 1) [302, 133, 134, 303])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 1 2 4 (-3) 1 2 2 (-2) 1 1) (Q.mk 1 0 1 (-2) 2 1 1 (-4) 2 1 0 (-2) 0 1 0 (-1)) [301, 303, 292, 133])))))) (BT.nd 216 (BT.nd 212 (BT.nd 210 (BT.nd 209 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-2) 1 0 2 (-1) 0 1) (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 2 1 0 (-2) 1 0 1) [134, 304, 302, 305])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 0, 1] (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-2) 1 0 2 (-1) 1 (-1)) (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-2) 1 0 2 (-1) 1 (-1)) [305, 135, 306, 134]))) (BT.nd 211 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 2 (-1) 2 (-2) 0 0 1 (-1)) (Q.mk (-1) 0 1 0 (-2) 0 1 2 0 (-1) 1 2 0 (-1) 1 1) [145, 136, 307, 308])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 2 (-1) 2 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) (-2) 1 2 (-2) (-2) 1 1 (-1)) [137, 308, 309, 136])))) (BT.nd 214 (BT.nd 213 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 4 (-3) 3 (-2) 2 (-1) 1 (-1)) (Q.mk 1 0 (-1) 2 2 1 (-3) 4 2 1 (-2) 2 2 0 (-1) 1) [309, 306, 137, 310])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 0 0 (-1) 4 0 0 (-1) 3) (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 0 0 3 (-4) 0 0 1 (-1)) [298, 148, 311, 138]))) (BT.nd 215 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 4 (-2) (-1) 4 2 (-1) 0 1) (Q.mk 1 0 (-1) 2 2 1 (-3) 4 0 2 (-3) 4 0 1 (-1) 1) [299, 312, 139, 313])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 (-1) (-1) 2 2 (-1) 0 1) (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-3) 1 2 2 (-1) 0 1) [314, 140, 312, 315]))))) (BT.nd 220 (BT.nd 218 (BT.nd 217 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 0 (-1) 2 4 (-1) (-1) 2 2 0 (-1) 1) (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 (-2) 3 0 (-2) 0 1 0 (-1)) [142, 315, 151, 140])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 (-1) (-1) 2 2 (-1) 0 1) (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 3 (-1) 2 (-2) 1 0 1) [141, 316, 143, 317]))) (BT.nd 219 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 2, 1] (Q.mk 1 0 0 0 4 (-1) 0 0 4 (-1) (-1) 2 2 0 (-1) 1) (Q.mk 1 0 0 0 4 (-1) 0 0 4 (-1) 1 (-2) 2 (-1) 1 (-1)) [317, 142, 318, 141])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-3) 1 0 4 (-2) 1 0 2 (-1) 0 1) (Q.mk 1 (-1) 1 0 2 (-3) 3 0 0 (-2) 3 0 0 (-1) 1 1) [304, 143, 319, 320])))) (BT.nd 222 (BT.nd 221 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 (-2) 1 0 2 (-1) 1 (-1)) (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 2 1 0 (-2) 1 1 (-1)) [144, 320, 321, 143])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1] (Q.mk 1 0 0 0 4 (-1) 0 0 4 (-1) 1 (-2) 2 (-1) 1 (-1)) (Q.mk 1 0 0 0 4 (-1) 0 0 4 (-1) (-1) 2 2 0 (-1) 1) [321, 147, 144, 322]))) (BT.nd 223 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 0 0 3 (-4) 0 0 1 (-1)) (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 0 0 (-1) 4 0 0 (-1) 3) [307, 157, 145, 323])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 2 (-1) 2 (-2) 2 (-1) 1 (-1)) (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 0 (-1) 3 (-2) 0 (-1) 2 (-1)) [308, 146, 324, 145])))))))
def ch7 : BT :=
  (BT.nd 240 (BT.nd 232 (BT.nd 228 (BT.nd 226 (BT.nd 225 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 0 1 (-2) 4 (-1) 1 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 (-2) 3 (-2) 2 (-2) 2 (-1) 1) [147, 325, 146, 326])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1] (Q.mk 1 0 0 0 2 0 1 (-2) 4 (-1) 1 (-2) 2 0 0 (-1)) (Q.mk 1 0 0 0 2 1 (-1) 0 2 1 0 (-2) 2 0 0 (-1)) [326, 322, 160, 147]))) (BT.nd 227 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 1 (-3) 6 0 0 (-1) 3) (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 3 (-3) 2 0 1 (-1) 1) [272, 327, 148, 328])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 1 (-3) 4 0 2 (-3) 4 0 1 (-1) 1) (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 4 (-2) (-1) 4 2 (-1) 0 1) [329, 149, 150, 330])))) (BT.nd 230 (BT.nd 229 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 2 (-3) 4 0 1 (-2) 3) (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 2 1 (-4) 0 1 0 (-1)) [274, 330, 328, 149])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 1 (-3) 4 2 1 (-2) 2 0 1 (-1) 1) (Q.mk (-1) 0 1 0 (-2) 0 1 2 (-4) 1 1 2 (-2) 1 0 1) [150, 331, 329, 332]))) (BT.nd 231 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 1 (-3) 4 2 1 (-2) 2 2 0 (-1) 1) (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 4 (-3) 3 (-2) 2 (-1) 1 (-1)) [332, 151, 333, 150])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 2 (-3) 2 2 1 (-2) 2 0 1 (-1) 1) (Q.mk 1 (-1) 1 0 2 (-2) 1 2 2 (-3) 2 2 0 (-1) 1 1) [331, 152, 334, 335]))))) (BT.nd 236 (BT.nd 234 (BT.nd 233 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 1 (-1) 0 2 1 (-2) 2 2 0 (-1) 1) (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) (-4) 3 1 (-2) (-2) 1 1 (-1)) [153, 335, 336, 152])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 2] (Q.mk 1 0 0 0 2 1 (-1) 0 4 0 (-1) 0 2 0 (-1) 1) (Q.mk 1 0 0 0 2 1 (-1) 0 4 0 (-1) 0 2 0 (-1) 1) [336, 318, 153, 337]))) (BT.nd 235 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 3 (-3) 2 0 1 (-1) 1) (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 1 (-3) 6 0 0 (-1) 3) [280, 334, 154, 338])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 2 (-1) 0 0 1 0 (-1)) (Q.mk 1 (-1) 1 0 0 (-1) 2 0 0 (-2) 3 0 0 (-1) 2 (-1)) [281, 155, 339, 154])))) (BT.nd 238 (BT.nd 237 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 1 (-1) 0 2 1 0 (-2) 0 1 0 (-1)) (Q.mk (-1) 1 0 0 (-2) 2 (-1) 2 (-4) 3 (-1) 2 (-2) 2 (-1) 1) [156, 340, 155, 341])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 2] (Q.mk 1 0 0 0 2 1 (-1) 0 2 1 0 (-2) 2 0 0 (-1)) (Q.mk 1 0 0 0 2 0 1 (-2) 4 (-1) 1 (-2) 2 0 0 (-1)) [341, 160, 337, 156]))) (BT.nd 239 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 0 3 (-4) 0 0 2 (-3)) (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 0 3 (-4) 0 0 2 (-3)) [284, 323, 342, 157])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 2 1 (-4) 0 1 0 (-1)) (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 2 (-3) 4 0 1 (-2) 3) [285, 343, 158, 344])))))) (BT.nd 248 (BT.nd 244 (BT.nd 242 (BT.nd 241 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 1 1 (-4) 2 1 0 (-2) 0 1 0 (-1)) (Q.mk 1 (-1) 1 0 2 (-2) 1 2 4 (-3) 1 2 2 (-2) 1 1) [345, 159, 343, 346])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 0 1 (-2) 2 1 0 (-2) 2 0 0 (-1)) (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) (-2) 3 0 (-2) (-2) 2 0 (-1)) [160, 346, 326, 159]))) (BT.nd 243 (BT.lf (Ent.mk [1, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 (-1) 1 2 0 0 0 1) (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 (-1) 1 2 0 0 0 1) [196, 161, 347, 348])) (BT.lf (Ent.mk [3, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 0 1 2 0 (-1) 1 2 0 (-1) 1 1) (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) (-2) 1 2 (-2) 0 0 1 (-1)) [162, 348, 349, 161])))) (BT.nd 246 (BT.nd 245 (BT.lf (Ent.mk [2, 3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 1 2 (-2) (-1) 2 2 0 (-1) 1 1) (Q.mk 1 1 (-2) 2 2 2 (-3) 2 2 1 (-2) 2 0 1 (-1) 1) [349, 350, 162, 351])) (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 0 (-2) 3 0 0 (-1) 1 1) (Q.mk 3 (-2) 1 0 6 (-3) 1 0 4 (-2) 1 0 2 (-1) 0 1) [352, 163, 350, 353]))) (BT.nd 247 (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 (-2) 3 0 0 (-1) 2 (-1)) (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 2 (-1) 0 0 1 0 (-1)) [200, 353, 165, 163])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) 0 (-1) 3 (-2) 0 0 1 (-1)) (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 (-2) 1 0 2 (-2) 1 0 1) [164, 354, 171, 355]))))) (BT.nd 252 (BT.nd 250 (BT.nd 249 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) 0 (-1) 3 (-2) 0 (-1) 2 (-1)) (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 2 (-1) 2 (-2) 2 (-1) 1 (-1)) [355, 165, 356, 164])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 0 0 (-1) 4 0 0 0 1) (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 0 0 (-1) 4 0 0 0 1) [173, 347, 166, 357]))) (BT.nd 251 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 (-2) 1 0 2 (-2) 1 0 1) (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) 0 (-1) 3 (-2) 0 0 1 (-1)) [174, 167, 358, 166])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 0 1 2 (-4) 1 1 2 (-2) 1 0 1) (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 (-2) 3 (-2) 2 0 1 (-1) 1) [168, 359, 167, 360])))) (BT.nd 254 (BT.nd 253 (BT.lf (Ent.mk [1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 1 1 2 (-2) 1 0 1) (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 (-1) (-1) 2 2 (-1) 0 1) [361, 168, 169, 362])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 1 2 (-4) 1 1 2 (-2) 0 1 1) (Q.mk 1 1 0 (-2) 2 1 1 (-4) 2 1 0 (-2) 0 1 0 (-1)) [360, 362, 351, 168]))) (BT.nd 255 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 2 1 0 (-2) 1 0 1) (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 2 1 0 (-2) 1 0 1) [169, 363, 361, 364])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 2 1 0 (-2) 1 1 (-1)) (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-2) 1 0 2 (-1) 1 (-1)) [364, 170, 365, 169])))))))
def ch8 : BT :=
  (BT.nd 272 (BT.nd 264 (BT.nd 260 (BT.nd 258 (BT.nd 257 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) (-2) 1 2 (-2) 0 0 1 (-1)) (Q.mk (-1) 0 0 2 (-2) 0 1 2 0 (-1) 1 2 0 (-1) 1 1) [180, 171, 366, 367])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) (-2) 1 2 (-2) (-2) 1 1 (-1)) (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) (-2) 1 2 (-2) (-2) 1 1 (-1)) [172, 367, 368, 171]))) (BT.nd 259 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) (-4) 1 3 (-2) (-2) 1 1 (-1)) (Q.mk 1 1 (-2) 2 2 1 (-3) 4 2 1 (-2) 2 2 0 (-1) 1) [368, 365, 172, 369])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 0 0 (-1) 4 0 0 (-1) 3) (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 0 0 3 (-4) 0 0 1 (-1)) [357, 183, 370, 173])))) (BT.nd 262 (BT.nd 261 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 (-4) 2 (-1) 4 (-2) 1 0 1) (Q.mk 1 1 (-2) 2 2 1 (-3) 4 0 2 (-3) 4 0 1 (-1) 1) [358, 371, 174, 372])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-1) 2 (-2) 1 0 1) (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-3) 1 2 2 (-1) 0 1) [373, 175, 371, 374]))) (BT.nd 263 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 (-4) 3 (-1) 2 (-2) 2 (-1) 1) (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 (-2) 3 0 (-2) 0 1 0 (-1)) [177, 374, 186, 175])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 3 (-1) 2 (-2) 1 0 1) (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 3 (-1) 2 (-2) 1 0 1) [176, 375, 178, 376]))))) (BT.nd 268 (BT.nd 266 (BT.nd 265 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 3 (-1) 2 (-2) 2 (-1) 1) (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 (-1) 1 (-2) 2 (-1) 1 (-1)) [376, 177, 377, 176])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-4) 2 1 0 (-2) 1 0 1) (Q.mk 1 (-2) 2 0 2 (-3) 3 0 0 (-2) 3 0 0 (-1) 1 1) [363, 178, 378, 379]))) (BT.nd 267 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 2 1 0 (-2) 1 1 (-1)) (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 2 1 0 (-2) 1 1 (-1)) [179, 379, 380, 178])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1, 0] (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 3 1 (-2) (-2) 1 1 (-1)) (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 (-1) (-1) 2 2 0 (-1) 1) [380, 182, 179, 381])))) (BT.nd 270 (BT.nd 269 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) 0 0 3 (-4) 0 0 1 (-1)) (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 0 0 (-1) 4 0 0 (-1) 3) [366, 192, 180, 382])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) (-2) 1 2 (-2) (-2) 1 1 (-1)) (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 0 (-1) 3 (-2) 0 (-1) 2 (-1)) [367, 181, 383, 180]))) (BT.nd 271 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) (-4) 3 1 (-2) (-2) 1 1 (-1)) (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 (-2) 3 (-2) 2 (-2) 2 (-1) 1) [182, 384, 181, 385])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 0] (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) (-4) 3 1 (-2) (-2) 2 0 (-1)) (Q.mk 1 1 (-1) 0 2 1 (-1) 0 2 1 0 (-2) 2 0 0 (-1)) [385, 381, 195, 182])))))) (BT.nd 280 (BT.nd 276 (BT.nd 274 (BT.nd 273 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 1 (-3) 6 0 0 (-1) 3) (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 3 (-3) 2 0 1 (-1) 1) [226, 386, 183, 387])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 0 2 (-3) 4 0 1 (-1) 1) (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 4 (-2) (-1) 4 2 (-1) 0 1) [388, 184, 185, 389]))) (BT.nd 275 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 2 (-3) 4 0 1 (-2) 3) (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 2 1 (-4) 0 1 0 (-1)) [228, 389, 387, 184])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 (-2) 3 (-2) 2 0 1 (-1) 1) (Q.mk (-1) 0 0 2 (-2) 0 1 2 (-4) 1 1 2 (-2) 1 0 1) [185, 390, 388, 391])))) (BT.nd 278 (BT.nd 277 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 (-2) 3 (-2) 2 (-2) 2 (-1) 1) (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 4 (-3) 3 (-2) 2 (-1) 1 (-1)) [391, 186, 392, 185])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 (-2) 3 (-2) 2 0 1 (-1) 1) (Q.mk 1 (-1) 0 2 2 (-2) 1 2 2 (-3) 2 2 0 (-1) 1 1) [390, 187, 393, 394]))) (BT.nd 279 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 (-2) 3 (-2) 2 (-2) 2 (-1) 1) (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) (-4) 3 1 (-2) (-2) 1 1 (-1)) [188, 394, 395, 187])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) (Q.mk 1 1 (-1) 0 2 1 (-1) 0 4 0 (-1) 0 2 0 (-1) 1) [395, 377, 188, 396]))))) (BT.nd 284 (BT.nd 282 (BT.nd 281 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 3 (-3) 2 0 1 (-1) 1) (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 1 (-3) 6 0 0 (-1) 3) [234, 393, 189, 397])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 2 (-1) 0 0 1 0 (-1)) (Q.mk (-1) 0 1 0 0 (-1) 2 0 0 (-2) 3 0 0 (-1) 2 (-1)) [235, 190, 398, 189]))) (BT.nd 283 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 (-2) 3 0 (-2) 0 1 0 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-1) 2 (-4) 3 (-1) 2 (-2) 2 (-1) 1) [191, 399, 190, 400])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 2, 0] (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 (-2) 3 0 (-2) (-2) 2 0 (-1)) (Q.mk 1 0 1 (-2) 2 0 1 (-2) 4 (-1) 1 (-2) 2 0 0 (-1)) [400, 195, 396, 191])))) (BT.nd 286 (BT.nd 285 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 0 3 (-4) 0 0 2 (-3)) (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 0 3 (-4) 0 0 2 (-3)) [238, 382, 401, 192])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 2 1 (-4) 0 1 0 (-1)) (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 2 (-3) 4 0 1 (-2) 3) [239, 402, 193, 403]))) (BT.nd 287 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) (-2) 3 0 (-2) 0 1 0 (-1)) (Q.mk 1 (-1) 0 2 2 (-2) 1 2 4 (-3) 1 2 2 (-2) 1 1) [404, 194, 402, 405])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) (-2) 3 0 (-2) (-2) 2 0 (-1)) (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) (-2) 3 0 (-2) (-2) 2 0 (-1)) [195, 405, 385, 194])))))))
def ch9 : BT :=
  (BT.nd 304 (BT.nd 296 (BT.nd 292 (BT.nd 290 (BT.nd 289 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 0 (-1) 4 0 0 0 1) (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 0 (-1) 4 0 0 0 1) [347, 203, 196, 406])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 (-1) 1 2 0 (-1) 1 1) (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 (-1) 3 (-2) 0 0 1 (-1)) [348, 197, 407, 196]))) (BT.nd 291 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) 1 2 2 (-3) 2 2 0 (-1) 1 1) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 (-2) 3 (-2) 2 0 1 (-1) 1) [198, 408, 197, 409])) (BT.lf (Ent.mk [1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-3) 3 0 2 (-3) 2 2 0 (-1) 1 1) (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 4 (-1) (-1) 2 2 (-1) 0 1) [410, 198, 199, 411])))) (BT.nd 294 (BT.nd 293 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 1 2 2 (-3) 2 2 2 (-2) 1 1) (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 2 1 0 (-2) 0 1 0 (-1)) [409, 411, 207, 198])) (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-3) 3 0 0 (-2) 3 0 0 (-1) 1 1) (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-4) 2 1 0 (-2) 1 0 1) [199, 412, 410, 413]))) (BT.nd 295 (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-3) 3 0 0 (-2) 3 0 0 (-1) 2 (-1)) (Q.mk 3 (-1) 0 0 6 (-3) 1 0 4 (-2) 1 0 2 (-1) 1 (-1)) [413, 200, 414, 199])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 (-1) 3 (-2) 0 0 1 (-1)) (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 (-1) 1 2 0 (-1) 1 1) [354, 201, 415, 416]))))) (BT.nd 300 (BT.nd 298 (BT.nd 297 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 0 (-1) 3 (-2) 0 (-1) 2 (-1)) (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) (-2) 1 2 (-2) (-2) 1 1 (-1)) [202, 416, 417, 201])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 2 (-3) 4 (-2) 0 (-1) 2 (-1)) (Q.mk 1 1 (-1) 0 2 2 (-3) 2 2 1 (-2) 2 2 0 (-1) 1) [417, 414, 202, 418]))) (BT.nd 299 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 0 0 (-1) 4 0 0 (-1) 3) (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) 0 0 3 (-4) 0 0 1 (-1)) [213, 406, 419, 203])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 4 (-2) (-1) 4 2 (-1) 0 1) (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 0 2 (-3) 4 0 1 (-1) 1) [214, 420, 204, 421])))) (BT.nd 302 (BT.nd 301 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-3) 1 2 2 (-1) 0 1) (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-3) 1 2 2 (-1) 0 1) [422, 205, 420, 423])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) 1 2 4 (-3) 1 2 2 (-2) 1 1) (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) (-2) 3 0 (-2) 0 1 0 (-1)) [207, 423, 409, 205]))) (BT.nd 303 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-3) 1 2 2 (-1) 0 1) (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-1) 2 (-2) 1 0 1) [206, 424, 208, 425])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 2, 0, 1] (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-3) 1 2 2 (-2) 1 1) (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 (-1) 1 (-2) 2 (-1) 1 (-1)) [425, 207, 426, 206])))))) (BT.nd 312 (BT.nd 308 (BT.nd 306 (BT.nd 305 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-3) 1 0 4 (-2) 1 0 2 (-1) 0 1) (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 0 (-2) 3 0 0 (-1) 1 1) [219, 208, 427, 428])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-2) 1 0 2 (-1) 1 (-1)) (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 2 1 0 (-2) 1 1 (-1)) [209, 428, 429, 208]))) (BT.nd 307 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 0, 1] (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-3) 3 (-2) 2 (-1) 1 (-1)) (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 (-1) (-1) 2 2 0 (-1) 1) [429, 212, 209, 430])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 0 0 3 (-4) 0 0 1 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 0 0 (-1) 4 0 0 (-1) 3) [222, 415, 210, 431])))) (BT.nd 310 (BT.nd 309 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 2 (-1) 2 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) 0 (-1) 3 (-2) 0 (-1) 2 (-1)) [223, 211, 432, 210])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 4 (-3) 3 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 (-2) 3 (-2) 2 (-2) 2 (-1) 1) [212, 433, 211, 434]))) (BT.nd 311 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 4 (-3) 3 (-2) 2 (-2) 2 (-1)) (Q.mk 1 0 1 (-2) 2 1 1 (-4) 2 1 0 (-2) 2 0 0 (-1)) [434, 430, 418, 212])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 2 (-1) (-2) 6 0 0 (-1) 3) (Q.mk 1 1 (-1) 0 2 2 (-3) 2 0 3 (-3) 2 0 1 (-1) 1) [419, 435, 213, 436]))))) (BT.nd 316 (BT.nd 314 (BT.nd 313 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 (-2) (-1) 4 2 (-1) 0 1) (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 (-2) (-1) 4 2 (-1) 0 1) [437, 214, 215, 438])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 4 (-2) (-1) 4 2 (-1) (-1) 3) (Q.mk 1 0 1 (-2) 2 1 1 (-4) 0 2 1 (-4) 0 1 0 (-1)) [421, 438, 436, 214]))) (BT.nd 315 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 (-1) (-1) 2 2 (-1) 0 1) (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 1 1 2 (-2) 1 0 1) [215, 439, 437, 440])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 (-1) (-1) 2 2 0 (-1) 1) (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-3) 3 (-2) 2 (-1) 1 (-1)) [440, 216, 441, 215])))) (BT.nd 318 (BT.nd 317 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 4 (-1) (-1) 2 2 (-1) 0 1) (Q.mk 1 (-1) 1 0 2 (-3) 3 0 2 (-3) 2 2 0 (-1) 1 1) [439, 217, 442, 443])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 (-1) (-1) 2 2 0 (-1) 1) (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 3 1 (-2) (-2) 1 1 (-1)) [218, 443, 444, 217]))) (BT.nd 319 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 2, 1] (Q.mk 1 0 0 0 4 (-1) 0 0 4 0 (-1) 0 2 0 (-1) 1) (Q.mk 1 0 0 0 4 (-1) 0 0 4 0 (-1) 0 2 0 (-1) 1) [444, 233, 218, 445])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-3) 1 0 6 (-3) 0 2 2 (-1) 0 1) (Q.mk 1 0 (-1) 2 2 0 (-3) 6 0 1 (-3) 6 0 0 (-1) 3) [427, 442, 219, 446])))))))
def ch10 : BT :=
  (BT.nd 336 (BT.nd 328 (BT.nd 324 (BT.nd 322 (BT.nd 321 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-3) 1 0 4 (-2) 1 0 2 (-1) 1 (-1)) (Q.mk 1 (-1) 1 0 2 (-3) 3 0 0 (-2) 3 0 0 (-1) 2 (-1)) [428, 220, 447, 219])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 (-1) 1 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 3 (-1) 2 (-2) 2 (-1) 1) [221, 448, 220, 449]))) (BT.nd 323 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 2, 1] (Q.mk 1 0 0 0 4 (-1) 0 0 4 (-1) 1 (-2) 2 0 0 (-1)) (Q.mk 1 0 0 0 4 (-1) 0 0 4 (-1) 1 (-2) 2 0 0 (-1)) [449, 225, 445, 221])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 0 0 3 (-4) 0 0 2 (-3)) (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 0 0 3 (-4) 0 0 2 (-3)) [431, 238, 450, 222])))) (BT.nd 326 (BT.nd 325 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) (Q.mk 1 0 (-1) 2 2 1 (-3) 4 0 2 (-3) 4 0 1 (-2) 3) [432, 451, 223, 452])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 (-1) 1 (-2) 2 (-1) 1 (-1)) (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-3) 1 2 2 (-2) 1 1) [453, 224, 451, 454]))) (BT.nd 327 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 0 1 (-2) 4 (-1) 1 (-2) 2 0 0 (-1)) (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 (-2) 3 0 (-2) (-2) 2 0 (-1)) [225, 454, 241, 224])) (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 0 (-3) 6 0 1 (-3) 6 0 0 (-1) 3) (Q.mk 3 (-1) 0 0 6 (-3) 1 0 6 (-3) 0 2 2 (-1) 0 1) [455, 226, 435, 456]))))) (BT.nd 332 (BT.nd 330 (BT.nd 329 (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 1 (-3) 6 0 1 (-2) 3) (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 3 (-1) (-2) 0 1 0 (-1)) [387, 456, 228, 226])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 1 (-3) 4 0 2 (-3) 4 0 1 (-1) 1) (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 (-4) 2 (-1) 4 (-2) 1 0 1) [227, 457, 229, 458]))) (BT.nd 331 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 1 (-3) 4 0 2 (-3) 4 0 1 (-2) 3) (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) [458, 228, 459, 227])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 2 (-3) 2 2 1 (-2) 2 0 1 (-1) 1) (Q.mk (-1) 0 1 0 (-2) 0 1 2 (-2) (-1) 2 2 0 (-1) 1 1) [231, 229, 460, 461])))) (BT.nd 334 (BT.nd 333 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 1 (-3) 4 2 1 (-2) 2 2 0 (-1) 1) (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) (-4) 1 3 (-2) (-2) 1 1 (-1)) [230, 461, 462, 229])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 1 (-3) 4 4 0 (-3) 4 2 0 (-1) 1) (Q.mk 1 0 (-1) 2 2 1 (-3) 4 4 0 (-3) 4 2 0 (-1) 1) [462, 441, 230, 463]))) (BT.nd 335 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 2 (-3) 2 0 3 (-3) 2 0 1 (-1) 1) (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 2 (-1) (-2) 6 0 0 (-1) 3) [460, 234, 231, 464])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 2 (-3) 2 2 1 (-2) 2 2 0 (-1) 1) (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 2 (-3) 4 (-2) 0 (-1) 2 (-1)) [461, 232, 465, 231])))))) (BT.nd 344 (BT.nd 340 (BT.nd 338 (BT.nd 337 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 1 (-1) 0 4 0 (-1) 0 2 0 (-1) 1) (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) [233, 466, 232, 467])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 2] (Q.mk 1 0 0 0 2 1 (-1) 0 4 0 (-1) 0 2 0 0 (-1)) (Q.mk 1 0 0 0 2 1 (-1) 0 4 0 (-1) 0 2 0 0 (-1)) [467, 445, 237, 233]))) (BT.nd 339 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 3 (-3) 2 0 2 (-2) 1) (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 1 3 (-6) 0 0 2 (-3)) [397, 464, 468, 234])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 3 (-1) (-2) 0 1 0 (-1)) (Q.mk 1 0 (-1) 2 0 1 (-2) 4 0 1 (-3) 6 0 1 (-2) 3) [398, 469, 235, 470])))) (BT.nd 342 (BT.nd 341 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 2 1 0 (-2) 0 1 0 (-1)) (Q.mk 1 (-1) 1 0 2 (-2) 1 2 2 (-3) 2 2 2 (-2) 1 1) [471, 236, 469, 472])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 1 (-1) 0 2 1 0 (-2) 2 0 0 (-1)) (Q.mk (-1) 1 0 0 (-2) 2 1 (-2) (-4) 3 1 (-2) (-2) 2 0 (-1)) [237, 472, 467, 236]))) (BT.nd 343 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 1 3 (-6) 0 0 2 (-3)) (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 3 (-3) 2 0 2 (-2) 1) [401, 473, 238, 474])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 1 1 (-4) 0 2 1 (-4) 0 1 0 (-1)) (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 4 (-2) (-1) 4 2 (-1) (-1) 3) [475, 239, 240, 476]))))) (BT.nd 348 (BT.nd 346 (BT.nd 345 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 2 1 (-4) 0 1 1 (-3)) (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 2 1 (-4) 0 1 1 (-3)) [403, 476, 474, 239])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 2 1 1 (-4) 2 1 0 (-2) 0 1 0 (-1)) (Q.mk (-1) 0 1 0 (-2) 0 1 2 (-4) 1 1 2 (-2) 0 1 1) [240, 471, 475, 477]))) (BT.nd 347 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 1 1 (-4) 2 1 0 (-2) 2 0 0 (-1)) (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 4 (-3) 3 (-2) 2 (-2) 2 (-1)) [477, 241, 478, 240])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 0 (-1) 4 0 0 0 1) (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 0 (-1) 4 0 0 0 1) [288, 249, 242, 479])))) (BT.nd 350 (BT.nd 349 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 (-1) 1 2 0 (-1) 1 1) (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 (-1) 3 (-2) 0 0 1 (-1)) [289, 243, 480, 242])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 0 1 2 (-2) (-1) 2 2 0 (-1) 1 1) (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 (-2) 3 (-2) 2 0 1 (-1) 1) [244, 481, 243, 482]))) (BT.nd 351 (BT.lf (Ent.mk [1, 2, 3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 (-2) (-1) 2 2 0 (-1) 1 1) (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 4 (-1) (-1) 2 2 (-1) 0 1) [483, 244, 245, 484])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 1 2 (-2) (-1) 2 2 (-2) 0 1 1) (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 2 1 0 (-2) 0 1 0 (-1)) [482, 484, 253, 244])))))))
def ch11 : BT :=
  (BT.nd 368 (BT.nd 360 (BT.nd 356 (BT.nd 354 (BT.nd 353 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 0 (-2) 3 0 0 (-1) 1 1) (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-4) 2 1 0 (-2) 1 0 1) [245, 485, 483, 486])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 0 (-2) 3 0 0 (-1) 2 (-1)) (Q.mk 3 (-2) 1 0 6 (-3) 1 0 4 (-2) 1 0 2 (-1) 1 (-1)) [486, 246, 487, 245]))) (BT.nd 355 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 (-1) 3 (-2) 0 0 1 (-1)) (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 (-1) 1 2 0 (-1) 1 1) [295, 247, 488, 489])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) 0 (-1) 3 (-2) 0 (-1) 2 (-1)) (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) (-2) 1 2 (-2) (-2) 1 1 (-1)) [248, 489, 490, 247])))) (BT.nd 358 (BT.nd 357 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) (Q.mk 1 1 (-2) 2 2 2 (-3) 2 2 1 (-2) 2 2 0 (-1) 1) [490, 487, 248, 491])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 0 0 (-1) 4 0 0 (-1) 3) (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) 0 0 3 (-4) 0 0 1 (-1)) [259, 479, 492, 249]))) (BT.nd 359 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 (-4) 2 (-1) 4 (-2) 1 0 1) (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 0 2 (-3) 4 0 1 (-1) 1) [260, 493, 250, 494])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 1 1 2 (-2) 1 0 1) (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-3) 1 2 2 (-1) 0 1) [495, 251, 493, 496]))))) (BT.nd 364 (BT.nd 362 (BT.nd 361 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 0 1 2 (-4) 1 1 2 (-2) 0 1 1) (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) (-2) 3 0 (-2) 0 1 0 (-1)) [253, 496, 482, 251])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 1 1 2 (-2) 1 0 1) (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-1) 2 (-2) 1 0 1) [252, 497, 254, 498]))) (BT.nd 363 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 1 1 2 (-2) 0 1 1) (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 (-1) 1 (-2) 2 (-1) 1 (-1)) [498, 253, 499, 252])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-4) 2 1 0 (-2) 1 0 1) (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 0 (-2) 3 0 0 (-1) 1 1) [265, 254, 500, 501])))) (BT.nd 366 (BT.nd 365 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 2 1 0 (-2) 1 1 (-1)) (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 2 1 0 (-2) 1 1 (-1)) [255, 501, 502, 254])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 1 3 (-2) (-2) 1 1 (-1)) (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 (-1) (-1) 2 2 0 (-1) 1) [502, 258, 255, 503]))) (BT.nd 367 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) 0 0 3 (-4) 0 0 1 (-1)) (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 0 0 (-1) 4 0 0 (-1) 3) [268, 488, 256, 504])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) (-2) 1 2 (-2) (-2) 1 1 (-1)) (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) 0 (-1) 3 (-2) 0 (-1) 2 (-1)) [269, 257, 505, 256])))))) (BT.nd 376 (BT.nd 372 (BT.nd 370 (BT.nd 369 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) (-4) 1 3 (-2) (-2) 1 1 (-1)) (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 (-2) 3 (-2) 2 (-2) 2 (-1) 1) [258, 506, 257, 507])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) (-4) 1 3 (-2) (-2) 0 2 (-1)) (Q.mk 1 1 0 (-2) 2 1 1 (-4) 2 1 0 (-2) 2 0 0 (-1)) [507, 503, 491, 258]))) (BT.nd 371 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 (-2) 1 (-2) 6 0 0 (-1) 3) (Q.mk 1 1 (-2) 2 2 2 (-3) 2 0 3 (-3) 2 0 1 (-1) 1) [492, 508, 259, 509])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 2 (-1) 4 (-2) 1 0 1) (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 (-2) (-1) 4 2 (-1) 0 1) [510, 260, 261, 511])))) (BT.nd 374 (BT.nd 373 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) (Q.mk 1 1 0 (-2) 2 1 1 (-4) 0 2 1 (-4) 0 1 0 (-1)) [494, 511, 509, 260])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-1) 2 (-2) 1 0 1) (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 1 1 2 (-2) 1 0 1) [261, 512, 510, 513]))) (BT.nd 375 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-1) 2 (-2) 2 (-1) 1) (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-3) 3 (-2) 2 (-1) 1 (-1)) [513, 262, 514, 261])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-4) 3 (-1) 2 (-2) 1 0 1) (Q.mk 1 (-2) 2 0 2 (-3) 3 0 2 (-3) 2 2 0 (-1) 1 1) [512, 263, 515, 516]))))) (BT.nd 380 (BT.nd 378 (BT.nd 377 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 3 (-1) 2 (-2) 2 (-1) 1) (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 3 1 (-2) (-2) 1 1 (-1)) [264, 516, 517, 263])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 0 (-1) 0 2 0 (-1) 1) [517, 279, 264, 518]))) (BT.nd 379 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-6) 3 0 2 (-2) 1 0 1) (Q.mk 1 0 (-2) 4 2 0 (-3) 6 0 1 (-3) 6 0 0 (-1) 3) [500, 515, 265, 519])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-4) 2 1 0 (-2) 1 1 (-1)) (Q.mk 1 (-2) 2 0 2 (-3) 3 0 0 (-2) 3 0 0 (-1) 2 (-1)) [501, 266, 520, 265])))) (BT.nd 382 (BT.nd 381 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 3 1 (-2) (-2) 1 1 (-1)) (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 3 (-1) 2 (-2) 2 (-1) 1) [267, 521, 266, 522])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 2, 1, 0] (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 3 1 (-2) (-2) 2 0 (-1)) (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 (-1) 1 (-2) 2 0 0 (-1)) [522, 271, 518, 267]))) (BT.nd 383 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) 0 0 3 (-4) 0 0 2 (-3)) (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 0 0 3 (-4) 0 0 2 (-3)) [504, 284, 523, 268])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) (Q.mk 1 1 (-2) 2 2 1 (-3) 4 0 2 (-3) 4 0 1 (-2) 3) [505, 524, 269, 525])))))))
def ch12 : BT :=
  (BT.nd 400 (BT.nd 392 (BT.nd 388 (BT.nd 386 (BT.nd 385 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 3 1 (-2) (-2) 1 1 (-1)) (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-3) 1 2 2 (-2) 1 1) [526, 270, 524, 527])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) (-4) 3 1 (-2) (-2) 2 0 (-1)) (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 (-2) 3 0 (-2) (-2) 2 0 (-1)) [271, 527, 287, 270]))) (BT.nd 387 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 0 1 (-3) 6 0 0 (-1) 3) (Q.mk 3 (-2) 1 0 6 (-3) 1 0 6 (-3) 0 2 2 (-1) 0 1) [528, 272, 508, 529])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 1 (-3) 6 0 1 (-2) 3) (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 3 (-1) (-2) 0 1 0 (-1)) [328, 529, 274, 272])))) (BT.nd 390 (BT.nd 389 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 0 2 (-3) 4 0 1 (-1) 1) (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 (-4) 2 (-1) 4 (-2) 1 0 1) [273, 530, 275, 531])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 0 2 (-3) 4 0 1 (-2) 3) (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) [531, 274, 532, 273]))) (BT.nd 391 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 (-2) 3 (-2) 2 0 1 (-1) 1) (Q.mk (-1) 0 0 2 (-2) 0 1 2 (-2) (-1) 2 2 0 (-1) 1 1) [277, 275, 533, 534])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 (-2) 3 (-2) 2 (-2) 2 (-1) 1) (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) (-4) 1 3 (-2) (-2) 1 1 (-1)) [276, 534, 535, 275]))))) (BT.nd 396 (BT.nd 394 (BT.nd 393 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) (Q.mk 1 1 (-2) 2 2 1 (-3) 4 4 0 (-3) 4 2 0 (-1) 1) [535, 514, 276, 536])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 0 3 (-3) 2 0 1 (-1) 1) (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 2 (-1) (-2) 6 0 0 (-1) 3) [533, 280, 277, 537]))) (BT.nd 395 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 (-2) 3 (-2) 2 (-2) 2 (-1) 1) (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 2 (-3) 4 (-2) 0 (-1) 2 (-1)) [534, 278, 538, 277])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) [279, 539, 278, 540])))) (BT.nd 398 (BT.nd 397 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) (Q.mk 1 1 (-1) 0 2 1 (-1) 0 4 0 (-1) 0 2 0 0 (-1)) [540, 518, 283, 279])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 3 (-3) 2 0 2 (-2) 1) (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 1 3 (-6) 0 0 2 (-3)) [338, 537, 541, 280]))) (BT.nd 399 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 3 (-1) (-2) 0 1 0 (-1)) (Q.mk (-1) 1 (-1) 2 0 1 (-2) 4 0 1 (-3) 6 0 1 (-2) 3) [339, 542, 281, 543])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) (-2) 3 0 (-2) 0 1 0 (-1)) (Q.mk 1 (-1) 0 2 2 (-2) 1 2 2 (-3) 2 2 2 (-2) 1 1) [544, 282, 542, 545])))))) (BT.nd 408 (BT.nd 404 (BT.nd 402 (BT.nd 401 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 (-2) 3 0 (-2) (-2) 2 0 (-1)) (Q.mk (-1) 1 1 (-2) (-2) 2 1 (-2) (-4) 3 1 (-2) (-2) 2 0 (-1)) [283, 545, 540, 282])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 1 3 (-6) 0 0 2 (-3)) (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 3 (-3) 2 0 2 (-2) 1) [342, 546, 284, 547]))) (BT.nd 403 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) 0 2 1 (-4) 0 1 0 (-1)) (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 4 (-2) (-1) 4 2 (-1) (-1) 3) [548, 285, 286, 549])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 2 1 (-4) 0 1 1 (-3)) (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 2 1 (-4) 0 1 1 (-3)) [344, 549, 547, 285])))) (BT.nd 406 (BT.nd 405 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 0] (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) (-2) 3 0 (-2) 0 1 0 (-1)) (Q.mk (-1) 0 0 2 (-2) 0 1 2 (-4) 1 1 2 (-2) 0 1 1) [286, 544, 548, 550])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) (-2) 3 0 (-2) (-2) 2 0 (-1)) (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 4 (-3) 3 (-2) 2 (-2) 2 (-1)) [550, 287, 551, 286]))) (BT.nd 407 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 0 (-1) 4 0 0 (-1) 3) (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 0 3 (-4) 0 0 1 (-1)) [479, 298, 552, 288])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 (-2) 1 4 0 (-1) 1 1) (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 2 (-3) 4 0 1 (-1) 1) [480, 553, 289, 554]))))) (BT.nd 412 (BT.nd 410 (BT.nd 409 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-3) 1 4 2 (-3) 2 2 0 (-1) 1 1) (Q.mk 3 (-2) 1 0 6 (-4) 1 2 4 (-3) 1 2 2 (-1) 0 1) [555, 290, 553, 556])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) 1 2 2 (-3) 2 2 2 (-2) 1 1) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) (-2) 3 0 (-2) 0 1 0 (-1)) [292, 556, 301, 290]))) (BT.nd 411 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-3) 3 0 2 (-3) 2 2 0 (-1) 1 1) (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-4) 3 (-1) 2 (-2) 1 0 1) [291, 557, 293, 558])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-3) 3 0 2 (-3) 2 2 2 (-2) 1 1) (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 4 (-1) 1 (-2) 2 (-1) 1 (-1)) [558, 292, 559, 291])))) (BT.nd 414 (BT.nd 413 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-2) 3 0 0 (-1) 1 1) (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-2) 3 0 0 (-1) 1 1) [485, 293, 560, 561])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-3) 3 0 0 (-2) 3 0 0 (-1) 2 (-1)) (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-4) 2 1 0 (-2) 1 1 (-1)) [294, 561, 562, 293]))) (BT.nd 415 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-3) 3 0 2 (-3) 4 (-2) 0 (-1) 2 (-1)) (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 4 (-1) (-1) 2 2 0 (-1) 1) [562, 297, 294, 563])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 0 3 (-4) 0 0 1 (-1)) (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 0 (-1) 4 0 0 (-1) 3) [488, 307, 295, 564])))))))
def ch13 : BT :=
  (BT.nd 432 (BT.nd 424 (BT.nd 420 (BT.nd 418 (BT.nd 417 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 (-1) 3 (-2) 0 (-1) 2 (-1)) (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 (-1) 3 (-2) 0 (-1) 2 (-1)) [489, 296, 565, 295])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 2 (-3) 4 (-2) 0 (-1) 2 (-1)) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 (-2) 3 (-2) 2 (-2) 2 (-1) 1) [297, 566, 296, 567]))) (BT.nd 419 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 2 (-3) 4 (-2) 2 (-2) 2 (-1)) (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 2 1 0 (-2) 2 0 0 (-1)) [567, 563, 310, 297])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 2 (-1) (-2) 6 0 0 (-1) 3) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 0 3 (-3) 2 0 1 (-1) 1) [311, 568, 298, 569])))) (BT.nd 422 (BT.nd 421 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-2) (-1) 4 2 (-1) 0 1) (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-2) (-1) 4 2 (-1) 0 1) [570, 299, 300, 571])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 4 (-2) (-1) 4 2 (-1) (-1) 3) (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) 0 2 1 (-4) 0 1 0 (-1)) [313, 571, 569, 299]))) (BT.nd 423 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-3) 1 2 2 (-1) 0 1) (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 1 1 2 (-2) 1 0 1) [300, 572, 570, 573])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-3) 1 2 2 (-2) 1 1) (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-3) 3 (-2) 2 (-1) 1 (-1)) [573, 301, 574, 300]))))) (BT.nd 428 (BT.nd 426 (BT.nd 425 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-4) 1 2 4 (-3) 1 2 2 (-1) 0 1) (Q.mk 1 (-1) 0 2 2 (-3) 1 4 2 (-3) 2 2 0 (-1) 1 1) [572, 302, 575, 576])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-3) 1 2 2 (-2) 1 1) (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 3 1 (-2) (-2) 1 1 (-1)) [303, 576, 577, 302]))) (BT.nd 427 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 2, 0, 1] (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-4) 3 0 2 (-2) 1 1) (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 0 (-1) 0 2 0 (-1) 1) [577, 559, 303, 578])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-3) 1 0 6 (-3) 0 2 2 (-1) 0 1) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 0 1 (-3) 6 0 0 (-1) 3) [319, 575, 304, 579])))) (BT.nd 430 (BT.nd 429 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-3) 1 0 4 (-2) 1 0 2 (-1) 1 (-1)) (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 0 (-2) 3 0 0 (-1) 2 (-1)) [320, 305, 580, 304])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-3) 3 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-1) 2 (-2) 2 (-1) 1) [306, 581, 305, 582]))) (BT.nd 431 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 2, 0, 1] (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-3) 3 (-2) 2 (-2) 2 (-1)) (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 (-1) 1 (-2) 2 0 0 (-1)) [582, 310, 578, 306])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 0 0 3 (-4) 0 0 2 (-3)) (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) 0 0 3 (-4) 0 0 2 (-3)) [323, 564, 583, 307])))))) (BT.nd 440 (BT.nd 436 (BT.nd 434 (BT.nd 433 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 0 2 (-3) 4 0 1 (-2) 3) [324, 584, 308, 585])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-3) 3 (-2) 2 (-1) 1 (-1)) (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-3) 1 2 2 (-2) 1 1) [586, 309, 584, 587]))) (BT.nd 435 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 4 (-3) 3 (-2) 2 (-2) 2 (-1)) (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) (-2) 3 0 (-2) (-2) 2 0 (-1)) [310, 587, 567, 309])) (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 0 (-3) 6 2 (-1) (-2) 6 0 0 (-1) 3) (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 6 (-3) 0 2 2 (-1) 0 1) [588, 311, 327, 589])))) (BT.nd 438 (BT.nd 437 (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 2 (-1) (-2) 6 2 (-1) (-1) 3) (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 0 3 (-1) (-2) 0 1 0 (-1)) [569, 589, 313, 311])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 (-2) (-1) 4 2 (-1) 0 1) (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 2 (-1) 4 (-2) 1 0 1) [312, 590, 314, 591]))) (BT.nd 439 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 (-2) (-1) 4 2 (-1) (-1) 3) (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) [591, 313, 592, 312])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 4 (-1) (-1) 2 2 (-1) 0 1) (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 (-2) (-1) 2 2 0 (-1) 1 1) [316, 314, 593, 594]))))) (BT.nd 444 (BT.nd 442 (BT.nd 441 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 (-1) (-1) 2 2 0 (-1) 1) (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 1 3 (-2) (-2) 1 1 (-1)) [315, 594, 595, 314])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 0 (-3) 4 2 0 (-1) 1) (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 0 (-3) 4 2 0 (-1) 1) [595, 333, 315, 596]))) (BT.nd 443 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 6 (-3) 0 2 2 (-1) 0 1) (Q.mk 1 0 (-1) 2 2 0 (-3) 6 2 (-1) (-2) 6 0 0 (-1) 3) [593, 319, 316, 597])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 4 (-1) (-1) 2 2 0 (-1) 1) (Q.mk 1 (-1) 1 0 2 (-3) 3 0 2 (-3) 4 (-2) 0 (-1) 2 (-1)) [594, 317, 598, 316])))) (BT.nd 446 (BT.nd 445 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 0 (-1) 0 2 0 (-1) 1) (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) [318, 599, 317, 600])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 2, 1] (Q.mk 1 0 0 0 4 (-1) 0 0 4 0 (-1) 0 2 0 0 (-1)) (Q.mk 1 0 0 0 4 (-1) 0 0 4 0 (-1) 0 2 0 0 (-1)) [600, 337, 322, 318]))) (BT.nd 447 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-3) 1 0 6 (-3) 0 2 4 (-2) 0 1) (Q.mk 1 0 1 (-2) 2 0 3 (-6) 0 1 3 (-6) 0 0 2 (-3)) [579, 597, 601, 319])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-3) 1 0 6 (-3) 2 (-2) 2 (-1) 1 (-1)) (Q.mk 1 0 (-1) 2 2 0 (-3) 6 0 1 (-3) 6 0 1 (-2) 3) [580, 602, 320, 603])))))))
def ch14 : BT :=
  (BT.nd 464 (BT.nd 456 (BT.nd 452 (BT.nd 450 (BT.nd 449 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 4 (-1) 1 (-2) 2 (-1) 1 (-1)) (Q.mk 1 (-1) 1 0 2 (-3) 3 0 2 (-3) 2 2 2 (-2) 1 1) [604, 321, 602, 605])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 (-1) 1 (-2) 2 0 0 (-1)) (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 3 1 (-2) (-2) 2 0 (-1)) [322, 605, 600, 321]))) (BT.nd 451 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 2 (-1) 4 (-6) 0 0 2 (-3)) (Q.mk 1 1 (-1) 0 2 2 (-3) 2 0 3 (-3) 2 0 2 (-2) 1) [583, 606, 323, 607])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 (-2) (-1) 4 2 (-1) (-1) 3) [608, 324, 325, 609])))) (BT.nd 454 (BT.nd 453 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) (Q.mk 1 0 1 (-2) 2 1 1 (-4) 0 2 1 (-4) 0 1 1 (-3)) [585, 609, 607, 324])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 1] (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 (-1) 1 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 1 1 2 (-2) 0 1 1) [325, 604, 608, 610]))) (BT.nd 455 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 (-1) 1 (-2) 2 0 0 (-1)) (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-3) 3 (-2) 2 (-2) 2 (-1)) [610, 326, 611, 325])) (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-2) 4 2 0 (-3) 6 0 1 (-3) 6 0 0 (-1) 3) (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-6) 3 0 2 (-2) 1 0 1) [327, 612, 588, 613]))))) (BT.nd 460 (BT.nd 458 (BT.nd 457 (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 0 (-3) 6 0 1 (-3) 6 0 1 (-2) 3) (Q.mk 3 (-1) 0 0 6 (-3) 1 0 6 (-3) 2 (-2) 2 (-1) 1 (-1)) [613, 328, 614, 327])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 2 (-3) 4 0 1 (-1) 1) (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 (-2) 1 4 0 (-1) 1 1) [530, 329, 615, 616]))) (BT.nd 459 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 1 (-3) 4 0 2 (-3) 4 0 1 (-2) 3) (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) [330, 616, 617, 329])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 1 (-3) 4 2 1 (-4) 6 0 1 (-2) 3) (Q.mk 1 1 (-1) 0 2 2 (-3) 2 4 1 (-3) 2 2 0 (-1) 1) [617, 614, 330, 618])))) (BT.nd 462 (BT.nd 461 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 2 (-3) 2 0 3 (-3) 2 0 1 (-1) 1) (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 (-2) 1 (-2) 6 0 0 (-1) 3) [334, 615, 331, 619])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 2 (-3) 2 2 1 (-2) 2 2 0 (-1) 1) (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) [335, 332, 620, 331]))) (BT.nd 463 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 1 (-3) 4 4 0 (-3) 4 2 0 (-1) 1) (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) [333, 621, 332, 622])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 1 (-3) 4 4 0 (-3) 4 2 0 (-2) 3) (Q.mk 1 0 1 (-2) 2 1 1 (-4) 4 0 1 (-4) 2 0 0 (-1)) [622, 596, 618, 333])))))) (BT.nd 472 (BT.nd 468 (BT.nd 466 (BT.nd 465 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 2 (-3) 2 0 3 (-3) 2 0 2 (-2) 1) (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 2 (-1) 4 (-6) 0 0 2 (-3)) [619, 338, 623, 334])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 2 (-3) 2 4 1 (-3) 2 2 0 (-1) 1) (Q.mk 1 0 (-1) 2 2 1 (-3) 4 2 1 (-4) 6 0 1 (-2) 3) [620, 624, 335, 625]))) (BT.nd 467 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 0 (-1) 0 2 0 (-1) 1) (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-4) 3 0 2 (-2) 1 1) [626, 336, 624, 627])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 1 (-1) 0 4 0 (-1) 0 2 0 0 (-1)) (Q.mk (-1) 1 0 0 (-2) 3 (-1) 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) [337, 627, 341, 336])))) (BT.nd 470 (BT.nd 469 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 4 (-3) 0 0 2 (-2) 1) (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 4 (-3) 0 0 2 (-2) 1) [541, 628, 338, 629])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 0 3 (-1) (-2) 0 1 0 (-1)) (Q.mk 1 0 (-1) 2 2 (-1) (-1) 4 2 (-1) (-2) 6 2 (-1) (-1) 3) [630, 339, 340, 631]))) (BT.nd 471 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 3 (-1) (-2) 0 2 (-1) (-1)) (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 1 3 (-6) 0 1 1 (-3)) [543, 631, 629, 339])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 2] (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 2 1 0 (-2) 0 1 0 (-1)) (Q.mk (-1) 0 1 0 (-2) 0 1 2 (-2) (-1) 2 2 (-2) 0 1 1) [340, 345, 630, 632]))))) (BT.nd 476 (BT.nd 474 (BT.nd 473 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 2 1 0 (-2) 2 0 0 (-1)) (Q.mk 1 (-1) 1 0 2 (-2) 3 (-2) 2 (-3) 4 (-2) 2 (-2) 2 (-1)) [632, 341, 633, 340])) (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 0 3 (-6) 0 1 3 (-6) 0 0 2 (-3)) (Q.mk 3 (-1) 0 0 6 (-3) 1 0 6 (-3) 0 2 4 (-2) 0 1) [634, 342, 606, 635]))) (BT.nd 475 (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 0 1 2 (-4) 0 1 3 (-6) 0 1 1 (-3)) (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 3 (-1) (-2) 0 2 (-1) (-1)) [547, 635, 344, 342])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 2 1 1 (-4) 0 2 1 (-4) 0 1 0 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) [343, 636, 345, 637])))) (BT.nd 478 (BT.nd 477 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 1 1 (-4) 0 2 1 (-4) 0 1 1 (-3)) (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) [637, 344, 638, 343])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 2 1 1 (-4) 2 1 0 (-2) 2 0 0 (-1)) (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) (-4) 1 3 (-2) (-2) 0 2 (-1)) [346, 632, 639, 345]))) (BT.nd 479 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 1 1 (-4) 4 0 1 (-4) 2 0 0 (-1)) (Q.mk 1 0 (-1) 2 2 1 (-3) 4 4 0 (-3) 4 2 0 (-2) 3) [639, 611, 346, 640])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 0 (-1) 4 0 0 (-1) 3) (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 0 3 (-4) 0 0 1 (-1)) [406, 357, 641, 347])))))))
def ch15 : BT :=
  (BT.nd 496 (BT.nd 488 (BT.nd 484 (BT.nd 482 (BT.nd 481 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 (-2) 1 4 0 (-1) 1 1) (Q.mk (-1) 2 (-2) 2 0 3 (-4) 4 0 2 (-3) 4 0 1 (-1) 1) [407, 642, 348, 643])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) (-1) 1 4 (-2) (-1) 2 2 0 (-1) 1 1) (Q.mk 3 (-2) 0 2 6 (-4) 1 2 4 (-3) 1 2 2 (-1) 0 1) [644, 349, 642, 645]))) (BT.nd 483 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 0 1 2 (-2) (-1) 2 2 (-2) 0 1 1) (Q.mk (-1) 2 0 (-2) (-2) 4 (-1) (-2) (-2) 3 0 (-2) 0 1 0 (-1)) [351, 645, 360, 349])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 (-2) (-1) 2 2 0 (-1) 1 1) (Q.mk (-3) 2 (-1) 2 (-6) 4 (-1) 2 (-4) 3 (-1) 2 (-2) 1 0 1) [350, 646, 352, 647])))) (BT.nd 486 (BT.nd 485 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 (-2) (-1) 2 2 (-2) 0 1 1) (Q.mk 3 (-1) 1 (-2) 6 (-2) 1 (-2) 4 (-1) 1 (-2) 2 (-1) 1 (-1)) [647, 351, 648, 350])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 0 (-3) 4 0 0 (-2) 3 0 0 (-1) 1 1) (Q.mk (-1) (-1) 2 0 0 (-3) 4 0 0 (-2) 3 0 0 (-1) 1 1) [412, 352, 649, 650]))) (BT.nd 487 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 0 (-2) 3 0 0 (-1) 2 (-1)) (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-4) 2 1 0 (-2) 1 1 (-1)) [353, 650, 651, 352])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 4 (-1) (-1) 2 2 0 (-1) 1) [651, 356, 353, 652]))))) (BT.nd 492 (BT.nd 490 (BT.nd 489 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 0 3 (-4) 0 0 1 (-1)) (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 0 (-1) 4 0 0 (-1) 3) [415, 366, 354, 653])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 (-1) 3 (-2) 0 (-1) 2 (-1)) (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 (-1) 3 (-2) 0 (-1) 2 (-1)) [416, 355, 654, 354]))) (BT.nd 491 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 (-2) 3 (-2) 2 (-2) 2 (-1) 1) [356, 655, 355, 656])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) (-2) (-1) 4 (-2) (-2) 0 2 (-1)) (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 2 1 0 (-2) 2 0 0 (-1)) [656, 652, 369, 356])))) (BT.nd 494 (BT.nd 493 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 (-2) 1 (-2) 6 0 0 (-1) 3) (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 0 3 (-3) 2 0 1 (-1) 1) [370, 657, 357, 658])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 2 (-1) 4 (-2) 1 0 1) (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-2) (-1) 4 2 (-1) 0 1) [659, 358, 359, 660]))) (BT.nd 495 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) 0 2 1 (-4) 0 1 0 (-1)) [372, 660, 658, 358])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 0, 1, 0] (Q.mk (-3) 1 0 2 (-4) 1 0 4 (-4) 1 1 2 (-2) 1 0 1) (Q.mk (-3) 1 0 2 (-4) 1 0 4 (-4) 1 1 2 (-2) 1 0 1) [359, 661, 659, 662])))))) (BT.nd 504 (BT.nd 500 (BT.nd 498 (BT.nd 497 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 1 1 2 (-2) 0 1 1) (Q.mk 3 (-2) 2 (-2) 4 (-3) 4 (-4) 4 (-3) 3 (-2) 2 (-1) 1 (-1)) [662, 360, 663, 359])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 2 1 2 (-4) 1 1 2 (-2) 1 0 1) (Q.mk 1 (-2) 1 2 2 (-3) 1 4 2 (-3) 2 2 0 (-1) 1 1) [661, 361, 664, 665]))) (BT.nd 499 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 1 1 2 (-2) 0 1 1) (Q.mk (-3) 2 1 (-2) (-4) 3 2 (-4) (-4) 3 1 (-2) (-2) 1 1 (-1)) [362, 665, 666, 361])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 0 3 0 (-2) 0 1 1) (Q.mk 3 0 (-1) 0 4 1 (-2) 0 4 0 (-1) 0 2 0 (-1) 1) [666, 648, 362, 667])))) (BT.nd 502 (BT.nd 501 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-6) 3 0 2 (-2) 1 0 1) (Q.mk (-1) 1 (-2) 4 (-2) 2 (-3) 6 0 1 (-3) 6 0 0 (-1) 3) [378, 664, 363, 668])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-4) 2 1 0 (-2) 1 1 (-1)) (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 0 (-2) 3 0 0 (-1) 2 (-1)) [379, 364, 669, 363]))) (BT.nd 503 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 1 3 (-2) (-2) 1 1 (-1)) (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-1) 2 (-2) 2 (-1) 1) [365, 670, 364, 671])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 1 3 (-2) (-2) 0 2 (-1)) (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 (-1) 1 (-2) 2 0 0 (-1)) [671, 369, 667, 365]))))) (BT.nd 508 (BT.nd 506 (BT.nd 505 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) 0 0 3 (-4) 0 0 2 (-3)) (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) 0 0 3 (-4) 0 0 2 (-3)) [382, 653, 672, 366])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 0 2 (-3) 4 0 1 (-2) 3) [383, 673, 367, 674]))) (BT.nd 507 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-4) 1 4 (-4) (-4) 1 3 (-2) (-2) 1 1 (-1)) (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-3) 1 2 2 (-2) 1 1) [675, 368, 673, 676])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) (-4) 1 3 (-2) (-2) 0 2 (-1)) (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) (-2) 3 0 (-2) (-2) 2 0 (-1)) [369, 676, 656, 368])))) (BT.nd 510 (BT.nd 509 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 (-2) 1 (-2) 6 0 0 (-1) 3) (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 6 (-3) 0 2 2 (-1) 0 1) [677, 370, 386, 678])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 (-2) 1 (-2) 6 (-2) 1 (-1) 3) (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 0 3 (-1) (-2) 0 1 0 (-1)) [658, 678, 372, 370]))) (BT.nd 511 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 2 (-1) 4 (-2) 1 0 1) (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 2 (-1) 4 (-2) 1 0 1) [371, 679, 373, 680])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) [680, 372, 681, 371])))))))
def ch16 : BT :=
  (BT.nd 528 (BT.nd 520 (BT.nd 516 (BT.nd 514 (BT.nd 513 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-6) 4 (-1) 2 (-4) 3 (-1) 2 (-2) 1 0 1) (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 (-2) (-1) 2 2 0 (-1) 1 1) [375, 373, 682, 683])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-1) 2 (-2) 2 (-1) 1) (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 1 3 (-2) (-2) 1 1 (-1)) [374, 683, 684, 373]))) (BT.nd 515 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 0 (-3) 4 2 0 (-1) 1) [684, 392, 374, 685])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-6) 3 0 2 (-2) 1 0 1) (Q.mk 1 0 (-2) 4 2 0 (-3) 6 2 (-1) (-2) 6 0 0 (-1) 3) [682, 378, 375, 686])))) (BT.nd 518 (BT.nd 517 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-4) 3 (-1) 2 (-2) 2 (-1) 1) (Q.mk 1 (-2) 2 0 2 (-3) 3 0 2 (-3) 4 (-2) 0 (-1) 2 (-1)) [683, 376, 687, 375])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) [377, 688, 376, 689]))) (BT.nd 519 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 0 (-1) 0 2 0 0 (-1)) [689, 396, 381, 377])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-6) 3 0 2 (-4) 2 0 1) (Q.mk 1 0 2 (-4) 2 0 3 (-6) 0 1 3 (-6) 0 0 2 (-3)) [668, 686, 690, 378]))))) (BT.nd 524 (BT.nd 522 (BT.nd 521 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-6) 3 2 (-2) (-2) 1 1 (-1)) (Q.mk 1 0 (-2) 4 2 0 (-3) 6 0 1 (-3) 6 0 1 (-2) 3) [669, 691, 379, 692])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 4 1 (-2) (-4) 3 1 (-2) (-2) 1 1 (-1)) (Q.mk 1 (-2) 2 0 2 (-3) 3 0 2 (-3) 2 2 2 (-2) 1 1) [693, 380, 691, 694]))) (BT.nd 523 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 3 1 (-2) (-2) 2 0 (-1)) (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 3 1 (-2) (-2) 2 0 (-1)) [381, 694, 689, 380])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) (-2) 1 4 (-6) 0 0 2 (-3)) (Q.mk 1 1 (-2) 2 2 2 (-3) 2 0 3 (-3) 2 0 2 (-2) 1) [672, 695, 382, 696])))) (BT.nd 526 (BT.nd 525 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 (-2) (-1) 4 2 (-1) (-1) 3) [697, 383, 384, 698])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) (-4) 2 3 (-4) (-2) 1 2 (-3)) (Q.mk 1 1 0 (-2) 2 1 1 (-4) 0 2 1 (-4) 0 1 1 (-3)) [674, 698, 696, 383]))) (BT.nd 527 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 1, 0] (Q.mk (-3) 2 1 (-2) (-4) 3 2 (-4) (-4) 3 1 (-2) (-2) 1 1 (-1)) (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 1 1 2 (-2) 0 1 1) [384, 693, 697, 699])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 3 1 (-2) (-2) 2 0 (-1)) (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-3) 3 (-2) 2 (-2) 2 (-1)) [699, 385, 700, 384])))))) (BT.nd 536 (BT.nd 532 (BT.nd 530 (BT.nd 529 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-2) 4 (-2) 2 (-3) 6 0 1 (-3) 6 0 0 (-1) 3) (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-6) 3 0 2 (-2) 1 0 1) [386, 701, 677, 702])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 0 1 (-3) 6 0 1 (-2) 3) (Q.mk 3 (-2) 1 0 6 (-3) 1 0 6 (-3) 2 (-2) 2 (-1) 1 (-1)) [702, 387, 703, 386]))) (BT.nd 531 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 0 3 (-4) 4 0 2 (-3) 4 0 1 (-1) 1) (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 (-2) 1 4 0 (-1) 1 1) [457, 388, 704, 705])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 0 2 (-3) 4 0 1 (-2) 3) (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) [389, 705, 706, 388])))) (BT.nd 534 (BT.nd 533 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 (-2) 3 (-4) 6 0 1 (-2) 3) (Q.mk 1 1 (-2) 2 2 2 (-3) 2 4 1 (-3) 2 2 0 (-1) 1) [706, 703, 389, 707])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 0 3 (-3) 2 0 1 (-1) 1) (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 (-2) 1 (-2) 6 0 0 (-1) 3) [393, 704, 390, 708]))) (BT.nd 535 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 (-2) 3 (-2) 2 (-2) 2 (-1) 1) (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) [394, 391, 709, 390])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) [392, 710, 391, 711]))))) (BT.nd 540 (BT.nd 538 (BT.nd 537 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 (-4) 4 (-3) 4 (-2) 2 (-2) 3) (Q.mk 1 1 0 (-2) 2 1 1 (-4) 4 0 1 (-4) 2 0 0 (-1)) [711, 685, 707, 392])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 0 3 (-3) 2 0 2 (-2) 1) (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 2 (-1) 4 (-6) 0 0 2 (-3)) [708, 397, 712, 393]))) (BT.nd 539 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 (-4) 5 (-3) 2 (-2) 2 (-1) 1) (Q.mk 1 1 (-2) 2 2 1 (-3) 4 2 1 (-4) 6 0 1 (-2) 3) [709, 713, 394, 714])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-4) 5 (-2) 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-4) 3 0 2 (-2) 1 1) [715, 395, 713, 716])))) (BT.nd 542 (BT.nd 541 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) (Q.mk (-1) 2 (-1) 0 (-2) 3 (-1) 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) [396, 716, 400, 395])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 4 (-3) 0 0 2 (-2) 1) (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 4 (-3) 0 0 2 (-2) 1) [468, 717, 397, 718]))) (BT.nd 543 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) 0 3 (-1) (-2) 0 1 0 (-1)) (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 2 (-1) (-2) 6 2 (-1) (-1) 3) [719, 398, 399, 720])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 3 (-1) (-2) 0 2 (-1) (-1)) (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 1 3 (-6) 0 1 1 (-3)) [470, 720, 718, 398])))))))
def ch17 : BT :=
  (BT.nd 560 (BT.nd 552 (BT.nd 548 (BT.nd 546 (BT.nd 545 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 0 (-2) (-2) 4 (-1) (-2) (-2) 3 0 (-2) 0 1 0 (-1)) (Q.mk (-1) 0 0 2 (-2) 0 1 2 (-2) (-1) 2 2 (-2) 0 1 1) [399, 404, 719, 721])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) (-2) 3 0 (-2) (-2) 2 0 (-1)) (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 2 (-3) 4 (-2) 2 (-2) 2 (-1)) [721, 400, 722, 399]))) (BT.nd 547 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 3 (-6) 0 1 3 (-6) 0 0 2 (-3)) (Q.mk 3 (-2) 1 0 6 (-3) 1 0 6 (-3) 0 2 4 (-2) 0 1) [723, 401, 695, 724])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) 0 1 2 (-4) 0 1 3 (-6) 0 1 1 (-3)) (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 3 (-1) (-2) 0 2 (-1) (-1)) [474, 724, 403, 401])))) (BT.nd 550 (BT.nd 549 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) 0 2 1 (-4) 0 1 0 (-1)) (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) [402, 725, 404, 726])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) 0 2 1 (-4) 0 1 1 (-3)) (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) [726, 403, 727, 402]))) (BT.nd 551 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 0] (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) (-2) 3 0 (-2) (-2) 2 0 (-1)) (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) (-4) 1 3 (-2) (-2) 0 2 (-1)) [405, 721, 728, 404])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) (-4) 4 1 (-4) (-2) 2 0 (-1)) (Q.mk 1 1 (-2) 2 2 1 (-3) 4 4 0 (-3) 4 2 0 (-2) 3) [728, 700, 405, 729]))))) (BT.nd 556 (BT.nd 554 (BT.nd 553 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 (-1) (-1) 6 0 0 (-1) 3) (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 3 (-3) 2 0 1 (-1) 1) [641, 730, 406, 731])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-3) 1 4 0 (-2) 1 4 0 (-1) 1 1) (Q.mk 3 (-1) (-1) 2 6 (-3) (-1) 4 4 (-2) (-1) 4 2 (-1) 0 1) [732, 407, 408, 733]))) (BT.nd 555 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 (-2) 1 4 0 (-1) 0 3) (Q.mk 1 1 0 (-2) 0 3 0 (-4) 0 2 1 (-4) 0 1 0 (-1)) [643, 733, 731, 407])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 1 2 2 (-3) 1 4 2 (-3) 2 2 0 (-1) 1 1) (Q.mk (-3) 1 1 0 (-6) 2 1 2 (-4) 1 1 2 (-2) 1 0 1) [408, 734, 732, 735])))) (BT.nd 558 (BT.nd 557 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-3) 1 4 2 (-3) 2 2 2 (-2) 1 1) (Q.mk 3 (-2) 1 0 6 (-4) 3 (-2) 4 (-3) 3 (-2) 2 (-1) 1 (-1)) [735, 409, 736, 408])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-4) 3 2 2 (-3) 2 2 0 (-1) 1 1) (Q.mk 1 (-2) 2 0 2 (-4) 3 2 2 (-3) 2 2 0 (-1) 1 1) [734, 410, 737, 738]))) (BT.nd 559 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-3) 3 0 2 (-3) 2 2 2 (-2) 1 1) (Q.mk (-3) 2 0 0 (-6) 4 1 (-2) (-4) 3 1 (-2) (-2) 1 1 (-1)) [411, 738, 739, 410])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-3) 3 0 4 (-4) 3 0 2 (-2) 1 1) (Q.mk 3 (-1) 0 0 6 (-1) (-1) 0 4 0 (-1) 0 2 0 (-1) 1) [739, 426, 411, 740])))))) (BT.nd 568 (BT.nd 564 (BT.nd 562 (BT.nd 561 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-3) 3 2 0 (-1) 1 1) (Q.mk 1 0 (-2) 4 0 1 (-4) 8 0 1 (-3) 6 0 0 (-1) 3) [649, 737, 412, 741])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-2) 3 0 0 (-1) 2 (-1)) (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-2) 3 0 0 (-1) 2 (-1)) [650, 413, 742, 412]))) (BT.nd 563 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-3) 3 0 2 (-3) 4 (-2) 0 (-1) 2 (-1)) (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-4) 3 (-1) 2 (-2) 2 (-1) 1) [414, 743, 413, 744])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-3) 3 0 2 (-3) 4 (-2) 2 (-2) 2 (-1)) (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 4 (-1) 1 (-2) 2 0 0 (-1)) [744, 418, 740, 414])))) (BT.nd 566 (BT.nd 565 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 0 3 (-4) 0 0 2 (-3)) (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 0 3 (-4) 0 0 2 (-3)) [653, 431, 745, 415])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 (-2) 5 (-4) 0 (-1) 2 (-1)) (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 2 (-3) 4 0 1 (-2) 3) [654, 746, 416, 747]))) (BT.nd 567 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-3) 5 (-4) 2 (-3) 4 (-2) 0 (-1) 2 (-1)) (Q.mk 3 (-2) 1 0 6 (-4) 1 2 4 (-3) 1 2 2 (-2) 1 1) [748, 417, 746, 749])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-2) 3 (-2) 2 (-3) 4 (-2) 2 (-2) 2 (-1)) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) (-2) 3 0 (-2) (-2) 2 0 (-1)) [418, 749, 434, 417]))))) (BT.nd 572 (BT.nd 570 (BT.nd 569 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) (-1) 6 2 (-1) (-2) 6 0 0 (-1) 3) (Q.mk 3 (-2) 1 0 6 (-4) 1 2 6 (-3) 0 2 2 (-1) 0 1) [750, 419, 730, 751])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-1) (-1) 4 2 (-1) (-2) 6 2 (-1) (-1) 3) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) 0 3 (-1) (-2) 0 1 0 (-1)) [436, 751, 421, 419]))) (BT.nd 571 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-2) (-1) 4 2 (-1) 0 1) (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 2 (-1) 4 (-2) 1 0 1) [420, 752, 422, 753])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-2) (-1) 4 2 (-1) (-1) 3) (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) [753, 421, 754, 420])))) (BT.nd 574 (BT.nd 573 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 6 (-4) 1 2 4 (-3) 1 2 2 (-1) 0 1) (Q.mk (-1) 0 0 2 (-2) (-1) 1 4 (-2) (-1) 2 2 0 (-1) 1 1) [424, 422, 755, 756])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-3) 1 2 2 (-2) 1 1) (Q.mk (-1) 0 2 (-2) (-4) 1 4 (-4) (-4) 1 3 (-2) (-2) 1 1 (-1)) [423, 756, 757, 422]))) (BT.nd 575 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-4) 1 4 2 (-2) 1 1) (Q.mk 1 1 (-2) 2 4 1 (-4) 4 4 0 (-3) 4 2 0 (-1) 1) [757, 736, 423, 758])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-4) 1 2 6 (-3) 0 2 2 (-1) 0 1) (Q.mk 1 (-1) 0 2 2 (-2) (-1) 6 2 (-1) (-2) 6 0 0 (-1) 3) [755, 427, 424, 759])))))))
def ch18 : BT :=
  (BT.nd 592 (BT.nd 584 (BT.nd 580 (BT.nd 578 (BT.nd 577 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-4) 1 2 4 (-3) 1 2 2 (-2) 1 1) (Q.mk 1 (-1) 2 (-2) 2 (-3) 5 (-4) 2 (-3) 4 (-2) 0 (-1) 2 (-1)) [756, 425, 760, 424])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-4) 3 0 2 (-2) 1 1) (Q.mk (-1) 2 (-1) 0 (-4) 5 (-2) 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) [426, 761, 425, 762]))) (BT.nd 579 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 2, 0, 1] (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-4) 3 0 2 (-2) 2 (-1)) (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 0 (-1) 0 2 0 0 (-1)) [762, 740, 430, 426])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-3) 1 0 6 (-3) 0 2 4 (-2) 0 1) (Q.mk (-1) 1 1 (-2) (-2) 2 3 (-6) 0 1 3 (-6) 0 0 2 (-3)) [446, 759, 763, 427])))) (BT.nd 582 (BT.nd 581 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-3) 1 0 6 (-3) 2 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 0 1 (-3) 6 0 1 (-2) 3) [447, 764, 428, 765])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-4) 3 (-2) 4 (-3) 3 (-2) 2 (-1) 1 (-1)) (Q.mk 1 (-1) 0 2 2 (-3) 1 4 2 (-3) 2 2 2 (-2) 1 1) [766, 429, 764, 767]))) (BT.nd 583 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-3) 3 (-2) 2 (-2) 2 (-1)) (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 3 1 (-2) (-2) 2 0 (-1)) [430, 767, 762, 429])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 2 (-1) 4 (-6) 0 0 2 (-3)) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 0 3 (-3) 2 0 2 (-2) 1) [450, 768, 431, 769]))))) (BT.nd 588 (BT.nd 586 (BT.nd 585 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-2) (-1) 4 2 (-1) (-1) 3) [770, 432, 433, 771])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) 0 2 1 (-4) 0 1 1 (-3)) [452, 771, 769, 432]))) (BT.nd 587 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 0, 1] (Q.mk 3 (-2) 2 (-2) 4 (-3) 4 (-4) 4 (-3) 3 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 1 1 2 (-2) 0 1 1) [433, 766, 770, 772])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-3) 3 (-2) 2 (-2) 2 (-1)) (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-3) 3 (-2) 2 (-2) 2 (-1)) [772, 434, 773, 433])))) (BT.nd 590 (BT.nd 589 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-2) 4 2 0 (-3) 6 2 (-1) (-2) 6 0 0 (-1) 3) (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-6) 3 0 2 (-2) 1 0 1) [435, 774, 455, 775])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 0 (-3) 6 2 (-1) (-2) 6 2 (-1) (-1) 3) (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 6 (-3) 2 (-2) 2 (-1) 1 (-1)) [775, 436, 776, 435]))) (BT.nd 591 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-3) (-1) 4 4 (-2) (-1) 4 2 (-1) 0 1) (Q.mk 1 (-1) 0 2 2 (-3) 1 4 0 (-2) 1 4 0 (-1) 1 1) [752, 437, 777, 778])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 (-2) (-1) 4 2 (-1) (-1) 3) (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) [438, 778, 779, 437])))))) (BT.nd 600 (BT.nd 596 (BT.nd 594 (BT.nd 593 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 (-1) (-3) 6 2 (-1) (-1) 3) (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 1 (-3) 2 2 0 (-1) 1) [779, 776, 438, 780])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 6 (-3) 0 2 2 (-1) 0 1) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 (-2) 1 (-2) 6 0 0 (-1) 3) [442, 777, 439, 781]))) (BT.nd 595 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 4 (-1) (-1) 2 2 0 (-1) 1) (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) [443, 440, 782, 439])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 0 (-3) 4 2 0 (-1) 1) (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) [441, 783, 440, 784])))) (BT.nd 598 (BT.nd 597 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 0 (-3) 4 2 0 (-2) 3) (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 0 1 (-4) 2 0 0 (-1)) [784, 463, 780, 441])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 6 (-3) 0 2 4 (-2) 0 1) (Q.mk 1 0 1 (-2) 2 0 3 (-6) 2 (-1) 4 (-6) 0 0 2 (-3)) [781, 446, 785, 442]))) (BT.nd 599 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 6 (-1) (-2) 2 2 0 (-1) 1) (Q.mk 1 0 (-1) 2 2 0 (-3) 6 2 1 (-4) 6 0 1 (-2) 3) [782, 786, 443, 787])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-1) (-1) 0 4 0 (-1) 0 2 0 (-1) 1) (Q.mk 1 (-1) 1 0 2 (-3) 3 0 4 (-4) 3 0 2 (-2) 1 1) [788, 444, 786, 789]))))) (BT.nd 604 (BT.nd 602 (BT.nd 601 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 4 (-1) 0 0 4 0 (-1) 0 2 0 0 (-1)) (Q.mk (-1) 1 0 0 (-4) 3 0 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) [445, 789, 449, 444])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-3) 1 0 8 (-4) 1 0 4 (-2) 0 1) (Q.mk 1 1 (-1) 0 2 3 (-3) 0 0 4 (-3) 0 0 2 (-2) 1) [763, 790, 446, 791]))) (BT.nd 603 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 6 (-3) 2 (-2) 2 (-1) 1 (-1)) (Q.mk 1 0 (-1) 2 2 0 (-3) 6 2 (-1) (-2) 6 2 (-1) (-1) 3) [792, 447, 448, 793])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-3) 1 0 6 (-3) 2 (-2) 4 (-2) 1 (-1)) (Q.mk 1 0 1 (-2) 2 0 3 (-6) 0 1 3 (-6) 0 1 1 (-3)) [765, 793, 791, 447])))) (BT.nd 606 (BT.nd 605 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 1 (-2) 6 (-2) 1 (-2) 4 (-1) 1 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 (-2) (-1) 2 2 (-2) 0 1 1) [448, 453, 792, 794])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 4 (-1) 1 (-2) 2 0 0 (-1)) (Q.mk 1 (-1) 1 0 2 (-3) 3 0 2 (-3) 4 (-2) 2 (-2) 2 (-1)) [794, 449, 795, 448]))) (BT.nd 607 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 0 3 (-6) 2 (-1) 4 (-6) 0 0 2 (-3)) (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 6 (-3) 0 2 4 (-2) 0 1) [796, 450, 473, 797])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 2 (-1) 4 (-6) 2 (-1) 2 (-3)) (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 0 3 (-1) (-2) 0 2 (-1) (-1)) [769, 797, 452, 450])))))))
def ch19 : BT :=
  (BT.nd 624 (BT.nd 616 (BT.nd 612 (BT.nd 610 (BT.nd 609 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 1] (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) [451, 798, 453, 799])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) [799, 452, 800, 451]))) (BT.nd 611 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 1] (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 (-1) 1 (-2) 2 0 0 (-1)) (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 1 3 (-2) (-2) 0 2 (-1)) [454, 794, 801, 453])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 0 1 (-4) 2 0 0 (-1)) (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 0 (-3) 4 2 0 (-2) 3) [801, 478, 454, 802])))) (BT.nd 614 (BT.nd 613 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-2) 4 0 1 (-4) 8 0 1 (-3) 6 0 0 (-1) 3) (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-3) 3 2 0 (-1) 1 1) [701, 455, 803, 804])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-2) 4 2 0 (-3) 6 0 1 (-3) 6 0 1 (-2) 3) (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-6) 3 2 (-2) (-2) 1 1 (-1)) [456, 804, 805, 455]))) (BT.nd 615 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 0 (-3) 6 2 1 (-4) 6 0 1 (-2) 3) (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 6 (-1) (-2) 2 2 0 (-1) 1) [805, 459, 456, 806])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 3 (-3) 2 0 1 (-1) 1) (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 (-1) (-1) 6 0 0 (-1) 3) [704, 460, 457, 807]))))) (BT.nd 620 (BT.nd 618 (BT.nd 617 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 2 (-3) 4 0 1 (-2) 3) (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 (-2) 5 (-4) 0 (-1) 2 (-1)) [705, 458, 808, 457])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 1 (-3) 4 2 1 (-4) 6 0 1 (-2) 3) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 (-4) 5 (-3) 2 (-2) 2 (-1) 1) [459, 809, 458, 810]))) (BT.nd 619 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 1 (-3) 4 2 1 (-4) 6 2 0 (-2) 3) (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 4 1 (-1) (-2) 2 0 0 (-1)) [810, 806, 463, 459])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 2 (-3) 2 0 3 (-3) 2 0 2 (-2) 1) (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) (-2) 1 4 (-6) 0 0 2 (-3)) [464, 807, 811, 460])))) (BT.nd 622 (BT.nd 621 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 2 (-3) 2 4 1 (-3) 2 2 0 (-1) 1) (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 (-2) 3 (-4) 6 0 1 (-2) 3) [465, 812, 461, 813])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 4 1 (-4) 4 4 0 (-3) 4 2 0 (-1) 1) (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-4) 1 4 2 (-2) 1 1) [814, 462, 812, 815]))) (BT.nd 623 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 1 (-3) 4 4 0 (-3) 4 2 0 (-2) 3) (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) (-4) 4 1 (-4) (-2) 2 0 (-1)) [463, 815, 810, 462])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 2 (-3) 2 2 3 (-4) 2 0 2 (-2) 1) (Q.mk 1 1 (-1) 0 2 2 (-3) 2 2 3 (-4) 2 0 2 (-2) 1) [811, 816, 464, 817])))))) (BT.nd 632 (BT.nd 628 (BT.nd 626 (BT.nd 625 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 1 (-3) 2 2 0 (-1) 1) (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 (-1) (-3) 6 2 (-1) (-1) 3) [818, 465, 466, 819])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 2 (-3) 2 4 1 (-3) 2 2 1 (-2) 1) (Q.mk 1 0 1 (-2) 2 1 1 (-4) 2 1 2 (-6) 0 1 1 (-3)) [813, 819, 817, 465]))) (BT.nd 627 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 1, 2] (Q.mk 3 0 (-1) 0 4 1 (-2) 0 4 0 (-1) 0 2 0 (-1) 1) (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 0 3 0 (-2) 0 1 1) [466, 788, 818, 820])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 0 (-1) 0 2 0 0 (-1)) (Q.mk 1 (-1) 1 0 4 (-3) 2 0 4 (-4) 3 0 2 (-2) 2 (-1)) [820, 467, 821, 466])))) (BT.nd 630 (BT.nd 629 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 3 (-3) 0 0 4 (-3) 0 0 2 (-2) 1) (Q.mk 3 (-1) 0 0 6 (-3) 1 0 8 (-4) 1 0 4 (-2) 0 1) [822, 468, 816, 823])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 4 (-3) 0 0 2 (-1) (-1)) (Q.mk 1 1 (-1) 0 0 3 (-2) 0 0 4 (-3) 0 0 2 (-1) (-1)) [718, 823, 470, 468]))) (BT.nd 631 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 0 3 (-1) (-2) 0 1 0 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 1 (-1) 4 (-2) 1 (-2) 6 (-2) 1 (-1) 3) [469, 824, 471, 825])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 0 3 (-1) (-2) 0 2 (-1) (-1)) (Q.mk 1 0 1 (-2) 2 (-1) 3 (-4) 2 (-1) 4 (-6) 2 (-1) 2 (-3)) [825, 470, 826, 469]))))) (BT.nd 636 (BT.nd 634 (BT.nd 633 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 2] (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 2 1 0 (-2) 2 0 0 (-1)) (Q.mk (-1) 0 1 0 (-2) 0 3 (-2) (-2) (-1) 4 (-2) (-2) 0 2 (-1)) [472, 477, 827, 471])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 4 1 (-1) (-2) 2 0 0 (-1)) (Q.mk 1 0 (-1) 2 2 1 (-3) 4 2 1 (-4) 6 2 0 (-2) 3) [827, 821, 472, 828]))) (BT.nd 635 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 2 (-4) 2 0 3 (-6) 0 1 3 (-6) 0 0 2 (-3)) (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-6) 3 0 2 (-4) 2 0 1) [473, 829, 796, 830])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 0 3 (-6) 0 1 3 (-6) 0 1 1 (-3)) (Q.mk 3 (-1) 0 0 6 (-3) 1 0 6 (-3) 2 (-2) 4 (-2) 1 (-1)) [830, 474, 831, 473])))) (BT.nd 638 (BT.nd 637 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 0 3 0 (-4) 0 2 1 (-4) 0 1 0 (-1)) (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 (-2) 1 4 0 (-1) 0 3) [725, 475, 824, 832])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 2 1 1 (-4) 0 2 1 (-4) 0 1 1 (-3)) (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) (-4) 2 3 (-4) (-2) 1 2 (-3)) [476, 832, 833, 475]))) (BT.nd 639 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 1 1 (-4) 2 1 2 (-6) 0 1 1 (-3)) (Q.mk 1 1 (-1) 0 2 2 (-3) 2 4 1 (-3) 2 2 1 (-2) 1) [833, 831, 476, 834])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 2 1 1 (-4) 4 0 1 (-4) 2 0 0 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 (-4) 4 (-3) 4 (-2) 2 (-2) 3) [478, 835, 477, 836])))))))
def ch20 : BT :=
  (BT.nd 656 (BT.nd 648 (BT.nd 644 (BT.nd 642 (BT.nd 641 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 1 1 (-4) 4 0 1 (-4) 2 0 1 (-3)) (Q.mk 1 0 1 (-2) 2 1 1 (-4) 4 0 1 (-4) 2 0 1 (-3)) [836, 802, 834, 478])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 (-1) (-1) 6 0 0 (-1) 3) (Q.mk (-1) 2 (-2) 2 0 3 (-4) 4 0 3 (-3) 2 0 1 (-1) 1) [552, 837, 479, 838]))) (BT.nd 643 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) (-1) 1 4 0 (-2) 1 4 0 (-1) 1 1) (Q.mk 3 (-2) 0 2 6 (-3) (-1) 4 4 (-2) (-1) 4 2 (-1) 0 1) [839, 480, 481, 840])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 (-2) 1 4 0 (-1) 0 3) (Q.mk (-1) 2 0 (-2) 0 3 0 (-4) 0 2 1 (-4) 0 1 0 (-1)) [554, 840, 838, 480])))) (BT.nd 646 (BT.nd 645 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 1 2 (-2) (-1) 1 4 (-2) (-1) 2 2 0 (-1) 1 1) (Q.mk (-3) 1 0 2 (-6) 2 1 2 (-4) 1 1 2 (-2) 1 0 1) [481, 841, 839, 842])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) (-1) 1 4 (-2) (-1) 2 2 (-2) 0 1 1) (Q.mk 3 (-2) 2 (-2) 6 (-4) 3 (-2) 4 (-3) 3 (-2) 2 (-1) 1 (-1)) [842, 482, 843, 481]))) (BT.nd 647 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 (-2) (-2) 3 2 (-2) (-1) 2 2 0 (-1) 1 1) (Q.mk 1 (-2) 1 2 2 (-4) 3 2 2 (-3) 2 2 0 (-1) 1 1) [841, 483, 844, 845])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 (-2) (-1) 2 2 (-2) 0 1 1) (Q.mk (-3) 2 1 (-2) (-6) 4 1 (-2) (-4) 3 1 (-2) (-2) 1 1 (-1)) [484, 845, 846, 483]))))) (BT.nd 652 (BT.nd 650 (BT.nd 649 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 (-4) 0 3 0 (-2) 0 1 1) (Q.mk 3 0 (-1) 0 6 (-1) (-1) 0 4 0 (-1) 0 2 0 (-1) 1) [846, 499, 484, 847])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 0 (-3) 4 0 0 (-3) 3 2 0 (-1) 1 1) (Q.mk (-1) 1 (-2) 4 0 1 (-4) 8 0 1 (-3) 6 0 0 (-1) 3) [560, 844, 485, 848]))) (BT.nd 651 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 0 (-3) 4 0 0 (-2) 3 0 0 (-1) 2 (-1)) (Q.mk (-1) (-1) 2 0 0 (-3) 4 0 0 (-2) 3 0 0 (-1) 2 (-1)) [561, 486, 849, 485])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) (Q.mk (-3) 2 (-1) 2 (-6) 4 (-1) 2 (-4) 3 (-1) 2 (-2) 2 (-1) 1) [487, 850, 486, 851])))) (BT.nd 654 (BT.nd 653 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 (-2) (-1) 4 (-2) (-2) 0 2 (-1)) (Q.mk 3 (-1) 1 (-2) 6 (-2) 1 (-2) 4 (-1) 1 (-2) 2 0 0 (-1)) [851, 491, 847, 487])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 0 3 (-4) 0 0 2 (-3)) (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 0 3 (-4) 0 0 2 (-3)) [564, 504, 852, 488]))) (BT.nd 655 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 (-2) 5 (-4) 0 (-1) 2 (-1)) (Q.mk (-1) 2 (-2) 2 0 3 (-4) 4 0 2 (-3) 4 0 1 (-2) 3) [565, 853, 489, 854])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) (-1) 5 (-4) (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) (Q.mk 3 (-2) 0 2 6 (-4) 1 2 4 (-3) 1 2 2 (-2) 1 1) [855, 490, 853, 856])))))) (BT.nd 664 (BT.nd 660 (BT.nd 658 (BT.nd 657 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) (-2) (-1) 4 (-2) (-2) 0 2 (-1)) (Q.mk (-1) 2 0 (-2) (-2) 4 (-1) (-2) (-2) 3 0 (-2) (-2) 2 0 (-1)) [491, 856, 507, 490])) (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 0 (-1) 6 (-2) 1 (-2) 6 0 0 (-1) 3) (Q.mk 3 (-2) 0 2 6 (-4) 1 2 6 (-3) 0 2 2 (-1) 0 1) [857, 492, 837, 858]))) (BT.nd 659 (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 (-2) 1 (-2) 6 (-2) 1 (-1) 3) (Q.mk (-1) 2 0 (-2) (-2) 4 (-1) (-2) 0 3 (-1) (-2) 0 1 0 (-1)) [509, 858, 494, 492])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-3) 1 0 2 (-4) 1 0 4 (-4) 2 (-1) 4 (-2) 1 0 1) (Q.mk (-3) 1 0 2 (-4) 1 0 4 (-4) 2 (-1) 4 (-2) 1 0 1) [493, 859, 495, 860])))) (BT.nd 662 (BT.nd 661 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) (Q.mk 3 (-2) 2 (-2) 4 (-3) 4 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) [860, 494, 861, 493])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] (Q.mk (-3) 1 0 2 (-6) 2 1 2 (-4) 1 1 2 (-2) 1 0 1) (Q.mk (-1) (-1) 1 2 (-2) (-1) 1 4 (-2) (-1) 2 2 0 (-1) 1 1) [497, 495, 862, 863]))) (BT.nd 663 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] (Q.mk (-3) 1 0 2 (-4) 1 0 4 (-4) 1 1 2 (-2) 0 1 1) (Q.mk (-3) 1 2 (-2) (-4) 1 4 (-4) (-4) 1 3 (-2) (-2) 1 1 (-1)) [496, 863, 864, 495])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 0 1 4 (-2) 0 1 1) (Q.mk 3 0 (-2) 2 4 1 (-4) 4 4 0 (-3) 4 2 0 (-1) 1) [864, 843, 496, 865]))))) (BT.nd 668 (BT.nd 666 (BT.nd 665 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 2 1 2 (-6) 3 0 2 (-2) 1 0 1) (Q.mk 1 (-1) (-1) 4 2 (-2) (-1) 6 2 (-1) (-2) 6 0 0 (-1) 3) [862, 500, 497, 866])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 2 1 2 (-4) 1 1 2 (-2) 0 1 1) (Q.mk 1 (-2) 3 (-2) 2 (-3) 5 (-4) 2 (-3) 4 (-2) 0 (-1) 2 (-1)) [863, 498, 867, 497]))) (BT.nd 667 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 0 3 0 (-2) 0 1 1) (Q.mk (-3) 3 (-1) 0 (-4) 5 (-2) 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) [499, 868, 498, 869])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 0 3 0 (-2) 0 2 (-1)) (Q.mk 3 0 (-1) 0 4 1 (-2) 0 4 0 (-1) 0 2 0 0 (-1)) [869, 847, 503, 499])))) (BT.nd 670 (BT.nd 669 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-6) 3 0 2 (-4) 2 0 1) (Q.mk (-1) 1 2 (-4) (-2) 2 3 (-6) 0 1 3 (-6) 0 0 2 (-3)) [519, 866, 870, 500])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-6) 3 2 (-2) (-2) 1 1 (-1)) (Q.mk (-1) 1 (-2) 4 (-2) 2 (-3) 6 0 1 (-3) 6 0 1 (-2) 3) [520, 871, 501, 872]))) (BT.nd 671 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 2 3 (-2) (-4) 1 3 (-2) (-2) 1 1 (-1)) (Q.mk 1 (-2) 1 2 2 (-3) 1 4 2 (-3) 2 2 2 (-2) 1 1) [873, 502, 871, 874])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 1 3 (-2) (-2) 0 2 (-1)) (Q.mk (-3) 2 1 (-2) (-4) 3 2 (-4) (-4) 3 1 (-2) (-2) 2 0 (-1)) [503, 874, 869, 502])))))))
def ch21 : BT :=
  (BT.nd 688 (BT.nd 680 (BT.nd 676 (BT.nd 674 (BT.nd 673 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) (-2) 1 4 (-6) 0 0 2 (-3)) (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 0 3 (-3) 2 0 2 (-2) 1) [523, 875, 504, 876])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-4) 1 4 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-2) (-1) 4 2 (-1) (-1) 3) [877, 505, 506, 878]))) (BT.nd 675 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) (-4) 2 3 (-4) (-2) 1 2 (-3)) (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) 0 2 1 (-4) 0 1 1 (-3)) [525, 878, 876, 505])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-3) 1 2 (-2) (-4) 1 4 (-4) (-4) 1 3 (-2) (-2) 1 1 (-1)) (Q.mk (-3) 1 0 2 (-4) 1 0 4 (-4) 1 1 2 (-2) 0 1 1) [506, 873, 877, 879])))) (BT.nd 678 (BT.nd 677 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-4) 1 4 (-4) (-4) 1 3 (-2) (-2) 0 2 (-1)) (Q.mk 3 (-2) 2 (-2) 4 (-3) 4 (-4) 4 (-3) 3 (-2) 2 (-2) 2 (-1)) [879, 507, 880, 506])) (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-2) 4 (-2) 2 (-3) 6 (-2) 1 (-2) 6 0 0 (-1) 3) (Q.mk (-3) 2 (-1) 2 (-6) 4 (-1) 2 (-6) 3 0 2 (-2) 1 0 1) [508, 881, 528, 882]))) (BT.nd 679 (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 (-2) 1 (-2) 6 (-2) 1 (-1) 3) (Q.mk 3 (-1) 1 (-2) 6 (-2) 1 (-2) 6 (-3) 2 (-2) 2 (-1) 1 (-1)) [882, 509, 883, 508])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-6) 3 (-1) 4 (-4) 2 (-1) 4 (-2) 1 0 1) (Q.mk 1 (-2) 1 2 2 (-3) 1 4 0 (-2) 1 4 0 (-1) 1 1) [859, 510, 884, 885]))))) (BT.nd 684 (BT.nd 682 (BT.nd 681 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) (Q.mk (-3) 2 1 (-2) (-4) 3 2 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) [511, 885, 886, 510])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-3) 6 (-2) 1 (-1) 3) (Q.mk 3 0 (-1) 0 4 1 (-2) 0 4 1 (-3) 2 2 0 (-1) 1) [886, 883, 511, 887]))) (BT.nd 683 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-6) 4 (-1) 2 (-6) 3 0 2 (-2) 1 0 1) (Q.mk (-1) 1 (-2) 4 (-2) 2 (-3) 6 (-2) 1 (-2) 6 0 0 (-1) 3) [515, 884, 512, 888])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-6) 4 (-1) 2 (-4) 3 (-1) 2 (-2) 2 (-1) 1) (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) [516, 513, 889, 512])))) (BT.nd 686 (BT.nd 685 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) [514, 890, 513, 891])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 4 (-3) 4 (-2) 2 (-2) 3) (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 0 1 (-4) 2 0 0 (-1)) [891, 536, 887, 514]))) (BT.nd 687 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-6) 3 0 2 (-4) 2 0 1) (Q.mk 1 0 2 (-4) 2 0 3 (-6) 2 (-1) 4 (-6) 0 0 2 (-3)) [888, 519, 892, 515])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-6) 5 (-2) 2 (-2) 2 (-1) 1) (Q.mk 1 0 (-2) 4 2 0 (-3) 6 2 1 (-4) 6 0 1 (-2) 3) [889, 893, 516, 894])))))) (BT.nd 696 (BT.nd 692 (BT.nd 690 (BT.nd 689 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 5 (-1) 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) (Q.mk 1 (-2) 2 0 2 (-3) 3 0 4 (-4) 3 0 2 (-2) 1 1) [895, 517, 893, 896])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) (Q.mk (-3) 2 0 0 (-4) 3 0 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) [518, 896, 522, 517]))) (BT.nd 691 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-8) 4 1 0 (-4) 2 0 1) (Q.mk 1 2 (-2) 0 2 3 (-3) 0 0 4 (-3) 0 0 2 (-2) 1) [870, 897, 519, 898])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 4 1 (-2) (-6) 3 2 (-2) (-2) 1 1 (-1)) (Q.mk 1 0 (-2) 4 2 0 (-3) 6 2 (-1) (-2) 6 2 (-1) (-1) 3) [899, 520, 521, 900])))) (BT.nd 694 (BT.nd 693 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-6) 3 2 (-2) (-4) 2 1 (-1)) (Q.mk 1 0 2 (-4) 2 0 3 (-6) 0 1 3 (-6) 0 1 1 (-3)) [872, 900, 898, 520])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 1 (-2) (-6) 4 1 (-2) (-4) 3 1 (-2) (-2) 1 1 (-1)) (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 (-2) (-1) 2 2 (-2) 0 1 1) [521, 526, 899, 901]))) (BT.nd 695 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 4 1 (-2) (-4) 3 1 (-2) (-2) 2 0 (-1)) (Q.mk 1 (-2) 2 0 2 (-3) 3 0 2 (-3) 4 (-2) 2 (-2) 2 (-1)) [901, 522, 902, 521])) (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 3 (-6) (-2) 1 4 (-6) 0 0 2 (-3)) (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 6 (-3) 0 2 4 (-2) 0 1) [903, 523, 546, 904]))))) (BT.nd 700 (BT.nd 698 (BT.nd 697 (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) (-2) 1 4 (-6) (-2) 1 2 (-3)) (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 0 3 (-1) (-2) 0 2 (-1) (-1)) [876, 904, 525, 523])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-3) 2 1 (-2) (-4) 3 2 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) [524, 905, 526, 906]))) (BT.nd 699 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 2 3 (-4) (-2) 1 2 (-3)) (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) [906, 525, 907, 524])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0] (Q.mk (-3) 2 1 (-2) (-4) 3 2 (-4) (-4) 3 1 (-2) (-2) 2 0 (-1)) (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 1 3 (-2) (-2) 0 2 (-1)) [527, 901, 908, 526])))) (BT.nd 702 (BT.nd 701 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 4 1 (-4) (-2) 2 0 (-1)) (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 0 (-3) 4 2 0 (-2) 3) [908, 551, 527, 909])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-2) 4 0 1 (-4) 8 0 1 (-3) 6 0 0 (-1) 3) (Q.mk (-1) (-1) 2 0 0 (-3) 4 0 0 (-3) 3 2 0 (-1) 1 1) [612, 528, 910, 911]))) (BT.nd 703 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-2) 4 (-2) 2 (-3) 6 0 1 (-3) 6 0 1 (-2) 3) (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-6) 3 2 (-2) (-2) 1 1 (-1)) [529, 911, 912, 528])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 (-2) 3 (-4) 6 0 1 (-2) 3) (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 6 (-1) (-2) 2 2 0 (-1) 1) [912, 532, 529, 913])))))))
def ch22 : BT :=
  (BT.nd 720 (BT.nd 712 (BT.nd 708 (BT.nd 706 (BT.nd 705 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 0 3 (-4) 4 0 3 (-3) 2 0 1 (-1) 1) (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 (-1) (-1) 6 0 0 (-1) 3) [615, 533, 530, 914])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 0 3 (-4) 4 0 2 (-3) 4 0 1 (-2) 3) (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 (-2) 5 (-4) 0 (-1) 2 (-1)) [616, 531, 915, 530]))) (BT.nd 707 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 (-2) 3 (-4) 6 0 1 (-2) 3) (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 (-4) 5 (-3) 2 (-2) 2 (-1) 1) [532, 916, 531, 917])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 (-2) 3 (-4) 6 (-2) 2 (-2) 3) (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 4 1 (-1) (-2) 2 0 0 (-1)) [917, 913, 536, 532])))) (BT.nd 710 (BT.nd 709 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 0 3 (-3) 2 0 2 (-2) 1) (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) (-2) 1 4 (-6) 0 0 2 (-3)) [537, 914, 918, 533])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 (-4) 5 (-3) 2 (-2) 2 (-1) 1) (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 (-2) 3 (-4) 6 0 1 (-2) 3) [538, 919, 534, 920]))) (BT.nd 711 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-4) 5 (-4) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-4) 1 4 2 (-2) 1 1) [921, 535, 919, 922])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 (-4) 4 (-3) 4 (-2) 2 (-2) 3) (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) (-4) 4 1 (-4) (-2) 2 0 (-1)) [536, 922, 917, 535]))))) (BT.nd 716 (BT.nd 714 (BT.nd 713 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 (-2) 5 (-4) 2 0 2 (-2) 1) (Q.mk 1 1 (-2) 2 2 2 (-3) 2 2 3 (-4) 2 0 2 (-2) 1) [918, 923, 537, 924])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-4) 5 (-2) 0 (-4) 5 (-3) 2 (-2) 2 (-1) 1) (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 (-1) (-3) 6 2 (-1) (-1) 3) [925, 538, 539, 926]))) (BT.nd 715 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 (-4) 5 (-3) 2 (-2) 3 (-2) 1) (Q.mk 1 1 0 (-2) 2 1 1 (-4) 2 1 2 (-6) 0 1 1 (-3)) [920, 926, 924, 538])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-3) 3 (-1) 0 (-4) 5 (-2) 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 0 3 0 (-2) 0 1 1) [539, 895, 925, 927])))) (BT.nd 718 (BT.nd 717 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-4) 5 (-2) 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-4) 3 0 2 (-2) 2 (-1)) [927, 540, 928, 539])) (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 5 (-3) 0 0 4 (-3) 0 0 2 (-2) 1) (Q.mk 3 (-2) 1 0 6 (-3) 1 0 8 (-4) 1 0 4 (-2) 0 1) [929, 541, 923, 930]))) (BT.nd 719 (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 4 (-3) 0 0 2 (-1) (-1)) (Q.mk (-1) 2 (-1) 0 0 3 (-2) 0 0 4 (-3) 0 0 2 (-1) (-1)) [629, 930, 543, 541])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 0 (-2) (-2) 4 (-1) (-2) 0 3 (-1) (-2) 0 1 0 (-1)) (Q.mk (-1) 0 0 2 (-2) 1 (-1) 4 (-2) 1 (-2) 6 (-2) 1 (-1) 3) [542, 931, 544, 932])))))) (BT.nd 728 (BT.nd 724 (BT.nd 722 (BT.nd 721 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) 0 3 (-1) (-2) 0 2 (-1) (-1)) (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 2 (-1) 4 (-6) 2 (-1) 2 (-3)) [932, 543, 933, 542])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 0 (-2) (-2) 4 (-1) (-2) (-2) 3 0 (-2) (-2) 2 0 (-1)) (Q.mk (-1) 0 2 (-2) (-2) 0 3 (-2) (-2) (-1) 4 (-2) (-2) 0 2 (-1)) [545, 550, 934, 544]))) (BT.nd 723 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) (-4) 5 (-1) (-2) (-2) 2 0 (-1)) (Q.mk 1 1 (-2) 2 2 1 (-3) 4 2 1 (-4) 6 2 0 (-2) 3) [934, 928, 545, 935])) (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 2 (-4) (-2) 2 3 (-6) 0 1 3 (-6) 0 0 2 (-3)) (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-6) 3 0 2 (-4) 2 0 1) [546, 936, 903, 937])))) (BT.nd 726 (BT.nd 725 (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 3 (-6) 0 1 3 (-6) 0 1 1 (-3)) (Q.mk 3 (-2) 1 0 6 (-3) 1 0 6 (-3) 2 (-2) 4 (-2) 1 (-1)) [937, 547, 938, 546])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 2 0 (-2) 0 3 0 (-4) 0 2 1 (-4) 0 1 0 (-1)) (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 (-2) 1 4 0 (-1) 0 3) [636, 548, 931, 939]))) (BT.nd 727 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) 0 2 1 (-4) 0 1 1 (-3)) (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) (-4) 2 3 (-4) (-2) 1 2 (-3)) [549, 939, 940, 548])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) (-2) 3 2 (-6) 0 1 1 (-3)) (Q.mk 1 1 (-2) 2 2 2 (-3) 2 4 1 (-3) 2 2 1 (-2) 1) [940, 938, 549, 941]))))) (BT.nd 732 (BT.nd 730 (BT.nd 729 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0] (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) (-4) 4 1 (-4) (-2) 2 0 (-1)) (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 (-4) 4 (-3) 4 (-2) 2 (-2) 3) [551, 942, 550, 943])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) (-4) 4 1 (-4) (-2) 2 1 (-3)) (Q.mk 1 1 0 (-2) 2 1 1 (-4) 4 0 1 (-4) 2 0 1 (-3)) [943, 909, 941, 551]))) (BT.nd 731 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) (-1) 6 0 (-1) (-1) 6 0 0 (-1) 3) (Q.mk 3 (-1) (-1) 2 6 (-3) (-1) 4 6 (-3) 0 2 2 (-1) 0 1) [944, 552, 568, 945])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 (-1) (-1) 6 0 (-1) 0 3) (Q.mk 1 1 0 (-2) 0 3 0 (-4) 0 3 (-1) (-2) 0 1 0 (-1)) [838, 945, 554, 552])))) (BT.nd 734 (BT.nd 733 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 1 2 2 (-3) 1 4 0 (-2) 1 4 0 (-1) 1 1) (Q.mk (-3) 2 (-1) 2 (-6) 3 (-1) 4 (-4) 2 (-1) 4 (-2) 1 0 1) [553, 946, 555, 947])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-3) 1 4 0 (-2) 1 4 0 (-1) 0 3) (Q.mk 3 (-1) 1 (-2) 6 (-3) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) [947, 554, 948, 553]))) (BT.nd 735 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 1 2 2 (-4) 3 2 2 (-3) 2 2 0 (-1) 1 1) (Q.mk (-1) (-1) 2 0 (-2) (-2) 3 2 (-2) (-1) 2 2 0 (-1) 1 1) [557, 555, 949, 950])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 1 2 2 (-3) 1 4 2 (-3) 2 2 2 (-2) 1 1) (Q.mk (-3) 1 1 0 (-6) 2 3 (-2) (-4) 1 3 (-2) (-2) 1 1 (-1)) [556, 950, 951, 555])))))))
def ch23 : BT :=
  (BT.nd 752 (BT.nd 744 (BT.nd 740 (BT.nd 738 (BT.nd 737 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-3) 1 4 4 (-4) 1 4 2 (-2) 1 1) (Q.mk 3 (-1) (-1) 2 6 (-1) (-3) 4 4 0 (-3) 4 2 0 (-1) 1) [951, 574, 556, 952])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-4) 3 2 0 (-3) 3 2 0 (-1) 1 1) (Q.mk 1 0 (-2) 4 2 (-1) (-3) 8 2 (-1) (-2) 6 0 0 (-1) 3) [949, 560, 557, 953]))) (BT.nd 739 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-4) 3 2 2 (-3) 2 2 2 (-2) 1 1) (Q.mk 1 (-2) 2 0 2 (-4) 5 (-2) 2 (-3) 4 (-2) 0 (-1) 2 (-1)) [950, 558, 954, 557])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-3) 3 0 4 (-4) 3 0 2 (-2) 1 1) (Q.mk (-3) 2 0 0 (-6) 5 (-1) 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) [559, 955, 558, 956])))) (BT.nd 742 (BT.nd 741 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 1 0 2 (-3) 3 0 4 (-4) 3 0 2 (-2) 2 (-1)) (Q.mk 3 (-1) 0 0 6 (-1) (-1) 0 4 0 (-1) 0 2 0 0 (-1)) [956, 578, 563, 559])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-3) 3 2 0 (-2) 2 1) (Q.mk 1 0 2 (-4) 0 1 4 (-8) 0 1 3 (-6) 0 0 2 (-3)) [848, 953, 957, 560]))) (BT.nd 743 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-3) 5 (-2) 0 (-1) 2 (-1)) (Q.mk 1 0 (-2) 4 0 1 (-4) 8 0 1 (-3) 6 0 1 (-2) 3) [849, 958, 561, 959])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-4) 5 (-2) 2 (-3) 4 (-2) 0 (-1) 2 (-1)) (Q.mk 1 (-2) 2 0 2 (-4) 3 2 2 (-3) 2 2 2 (-2) 1 1) [960, 562, 958, 961]))))) (BT.nd 748 (BT.nd 746 (BT.nd 745 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-3) 3 0 2 (-3) 4 (-2) 2 (-2) 2 (-1)) (Q.mk (-3) 2 0 0 (-6) 4 1 (-2) (-4) 3 1 (-2) (-2) 2 0 (-1)) [563, 961, 956, 562])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 (-1) 5 (-6) 0 0 2 (-3)) (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 3 (-3) 2 0 2 (-2) 1) [852, 962, 564, 963]))) (BT.nd 747 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-3) 5 (-4) 0 (-2) 5 (-4) 0 (-1) 2 (-1)) (Q.mk 3 (-1) (-1) 2 6 (-3) (-1) 4 4 (-2) (-1) 4 2 (-1) (-1) 3) [964, 565, 566, 965])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 (-2) 5 (-4) 0 (-1) 3 (-3)) (Q.mk 1 1 0 (-2) 0 3 0 (-4) 0 2 1 (-4) 0 1 1 (-3)) [854, 965, 963, 565])))) (BT.nd 750 (BT.nd 749 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-2) 3 (-2) 2 (-3) 5 (-4) 2 (-3) 4 (-2) 0 (-1) 2 (-1)) (Q.mk (-3) 1 1 0 (-6) 2 1 2 (-4) 1 1 2 (-2) 0 1 1) [566, 960, 964, 966])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-3) 5 (-4) 2 (-3) 4 (-2) 2 (-2) 2 (-1)) (Q.mk 3 (-2) 1 0 6 (-4) 3 (-2) 4 (-3) 3 (-2) 2 (-2) 2 (-1)) [966, 567, 967, 566]))) (BT.nd 751 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) (-1) 4 2 (-2) (-1) 6 2 (-1) (-2) 6 0 0 (-1) 3) (Q.mk (-3) 1 1 0 (-6) 2 1 2 (-6) 3 0 2 (-2) 1 0 1) [568, 968, 944, 969])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) (-1) 6 2 (-1) (-2) 6 2 (-1) (-1) 3) (Q.mk 3 (-2) 1 0 6 (-4) 3 (-2) 6 (-3) 2 (-2) 2 (-1) 1 (-1)) [969, 569, 970, 568])))))) (BT.nd 760 (BT.nd 756 (BT.nd 754 (BT.nd 753 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 6 (-3) (-1) 4 4 (-2) (-1) 4 2 (-1) 0 1) (Q.mk (-1) 0 0 2 (-2) (-1) 1 4 0 (-2) 1 4 0 (-1) 1 1) [590, 570, 971, 972])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-2) (-1) 4 2 (-1) (-1) 3) (Q.mk (-1) 0 2 (-2) (-4) 1 4 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) [571, 972, 973, 570]))) (BT.nd 755 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-3) (-1) 6 2 (-1) (-1) 3) (Q.mk 1 1 (-2) 2 4 1 (-4) 4 4 1 (-3) 2 2 0 (-1) 1) [973, 970, 571, 974])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 6 (-4) 1 2 6 (-3) 0 2 2 (-1) 0 1) (Q.mk (-1) 0 0 2 (-2) 0 (-1) 6 (-2) 1 (-2) 6 0 0 (-1) 3) [575, 971, 572, 975])))) (BT.nd 758 (BT.nd 757 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 6 (-4) 1 2 4 (-3) 1 2 2 (-2) 1 1) (Q.mk (-1) 0 2 (-2) (-2) (-1) 5 (-4) (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) [576, 573, 976, 572])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-4) 1 4 2 (-2) 1 1) (Q.mk (-1) 2 (-2) 2 (-4) 5 (-4) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) [574, 977, 573, 978]))) (BT.nd 759 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-4) 1 4 2 (-2) 0 3) (Q.mk 1 1 0 (-2) 4 1 0 (-4) 4 0 1 (-4) 2 0 0 (-1)) [978, 952, 974, 574])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-4) 1 2 6 (-3) 0 2 4 (-2) 0 1) (Q.mk 1 (-1) 2 (-2) 2 (-2) 5 (-6) 2 (-1) 4 (-6) 0 0 2 (-3)) [975, 579, 979, 575]))))) (BT.nd 764 (BT.nd 762 (BT.nd 761 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-4) 1 2 6 (-5) 2 2 2 (-2) 1 1) (Q.mk 1 1 (-2) 2 2 2 (-5) 6 2 1 (-4) 6 0 1 (-2) 3) [976, 980, 576, 981])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-5) 3 0 4 (-4) 3 0 2 (-2) 1 1) (Q.mk 3 (-2) 1 0 6 (-5) 3 0 4 (-4) 3 0 2 (-2) 1 1) [982, 577, 980, 983]))) (BT.nd 763 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 4 (-3) 2 0 4 (-4) 3 0 2 (-2) 2 (-1)) (Q.mk (-1) 2 (-1) 0 (-4) 5 (-2) 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) [578, 983, 582, 577])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-3) 1 0 8 (-4) 1 0 4 (-2) 0 1) (Q.mk (-1) 2 (-1) 0 (-2) 5 (-3) 0 0 4 (-3) 0 0 2 (-2) 1) [601, 984, 579, 985])))) (BT.nd 766 (BT.nd 765 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-4) 3 (-2) 6 (-3) 2 (-2) 2 (-1) 1 (-1)) (Q.mk 1 (-1) 0 2 2 (-2) (-1) 6 2 (-1) (-2) 6 2 (-1) (-1) 3) [986, 580, 581, 987])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-3) 1 0 6 (-3) 2 (-2) 4 (-2) 1 (-1)) (Q.mk (-1) 1 1 (-2) (-2) 2 3 (-6) 0 1 3 (-6) 0 1 1 (-3)) [603, 987, 985, 580]))) (BT.nd 767 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 2 (-2) 6 (-4) 3 (-2) 4 (-3) 3 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 0 0 2 (-2) (-1) 1 4 (-2) (-1) 2 2 (-2) 0 1 1) [581, 586, 986, 988])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-4) 3 (-2) 4 (-3) 3 (-2) 2 (-2) 2 (-1)) (Q.mk 1 (-1) 2 (-2) 2 (-3) 5 (-4) 2 (-3) 4 (-2) 2 (-2) 2 (-1)) [988, 582, 989, 581])))))))
def ch24 : BT :=
  (BT.nd 784 (BT.nd 776 (BT.nd 772 (BT.nd 770 (BT.nd 769 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-2) 5 (-6) 2 (-1) 4 (-6) 0 0 2 (-3)) (Q.mk 3 (-2) 1 0 6 (-4) 1 2 6 (-3) 0 2 4 (-2) 0 1) [990, 583, 962, 991])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-1) 3 (-4) 2 (-1) 4 (-6) 2 (-1) 2 (-3)) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) 0 3 (-1) (-2) 0 2 (-1) (-1)) [607, 991, 585, 583]))) (BT.nd 771 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] (Q.mk 3 (-2) 2 (-2) 4 (-3) 4 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) [584, 992, 586, 993])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) [993, 585, 994, 584])))) (BT.nd 774 (BT.nd 773 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1] (Q.mk 3 (-2) 2 (-2) 4 (-3) 4 (-4) 4 (-3) 3 (-2) 2 (-2) 2 (-1)) (Q.mk (-1) 0 2 (-2) (-4) 1 4 (-4) (-4) 1 3 (-2) (-2) 0 2 (-1)) [587, 988, 995, 586])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-4) 5 (-4) 2 (-2) 2 (-1)) (Q.mk 1 1 (-2) 2 4 1 (-4) 4 4 0 (-3) 4 2 0 (-2) 3) [995, 967, 587, 996]))) (BT.nd 775 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-2) 4 2 (-1) (-3) 8 2 (-1) (-2) 6 0 0 (-1) 3) (Q.mk 1 (-2) 2 0 2 (-4) 3 2 0 (-3) 3 2 0 (-1) 1 1) [968, 588, 997, 998])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-2) 4 2 0 (-3) 6 2 (-1) (-2) 6 2 (-1) (-1) 3) (Q.mk (-3) 2 0 0 (-6) 4 1 (-2) (-6) 3 2 (-2) (-2) 1 1 (-1)) [589, 998, 999, 588]))))) (BT.nd 780 (BT.nd 778 (BT.nd 777 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 0 (-3) 6 4 (-1) (-3) 6 2 (-1) (-1) 3) (Q.mk 3 (-1) 0 0 6 (-1) (-1) 0 6 (-1) (-2) 2 2 0 (-1) 1) [999, 592, 589, 1000])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-3) (-1) 4 6 (-3) 0 2 2 (-1) 0 1) (Q.mk 1 (-1) 0 2 2 (-2) (-1) 6 0 (-1) (-1) 6 0 0 (-1) 3) [971, 593, 590, 1001]))) (BT.nd 779 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-3) (-1) 4 4 (-2) (-1) 4 2 (-1) (-1) 3) (Q.mk 1 (-1) 2 (-2) 2 (-3) 5 (-4) 0 (-2) 5 (-4) 0 (-1) 2 (-1)) [972, 591, 1002, 590])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 (-1) (-3) 6 2 (-1) (-1) 3) (Q.mk (-1) 2 (-1) 0 (-4) 5 (-2) 0 (-4) 5 (-3) 2 (-2) 2 (-1) 1) [592, 1003, 591, 1004])))) (BT.nd 782 (BT.nd 781 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 (-1) (-3) 6 2 0 (-2) 3) (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 1 (-1) (-2) 2 0 0 (-1)) [1004, 1000, 596, 592])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 6 (-3) 0 2 4 (-2) 0 1) (Q.mk (-1) 1 1 (-2) (-2) 2 3 (-6) (-2) 1 4 (-6) 0 0 2 (-3)) [597, 1001, 1005, 593]))) (BT.nd 783 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 6 (-1) (-2) 2 2 0 (-1) 1) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 (-2) 3 (-4) 6 0 1 (-2) 3) [598, 1006, 594, 1007])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-1) (-3) 4 4 0 (-3) 4 2 0 (-1) 1) (Q.mk 1 (-1) 0 2 2 (-3) 1 4 4 (-4) 1 4 2 (-2) 1 1) [1008, 595, 1006, 1009])))))) (BT.nd 792 (BT.nd 788 (BT.nd 786 (BT.nd 785 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 0 (-3) 4 2 0 (-2) 3) (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 4 1 (-4) (-2) 2 0 (-1)) [596, 1009, 1004, 595])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 8 (-3) (-1) 2 4 (-2) 0 1) (Q.mk 1 1 (-1) 0 2 3 (-3) 0 2 3 (-4) 2 0 2 (-2) 1) [1005, 1010, 597, 1011]))) (BT.nd 787 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-1) (-1) 0 6 (-1) (-2) 2 2 0 (-1) 1) (Q.mk 1 0 (-1) 2 2 0 (-3) 6 4 (-1) (-3) 6 2 (-1) (-1) 3) [1012, 598, 599, 1013])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 6 (-1) (-2) 2 4 (-1) (-1) 1) (Q.mk 1 0 1 (-2) 2 0 3 (-6) 2 1 2 (-6) 0 1 1 (-3)) [1007, 1013, 1011, 598])))) (BT.nd 790 (BT.nd 789 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 0 (-1) 0 6 (-1) (-1) 0 4 0 (-1) 0 2 0 (-1) 1) (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 (-4) 0 3 0 (-2) 0 1 1) [599, 626, 1012, 1014])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-1) (-1) 0 4 0 (-1) 0 2 0 0 (-1)) (Q.mk 1 (-1) 1 0 2 (-3) 3 0 4 (-4) 3 0 2 (-2) 2 (-1)) [1014, 600, 1015, 599]))) (BT.nd 791 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 8 (-3) 0 0 8 (-4) 1 0 4 (-2) 0 1) (Q.mk 3 (-1) 0 0 8 (-3) 0 0 8 (-4) 1 0 4 (-2) 0 1) [1016, 601, 1010, 1017])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-3) 1 0 8 (-4) 1 0 4 (-2) 1 (-1)) (Q.mk 1 1 (-1) 0 2 3 (-3) 0 0 4 (-3) 0 0 2 (-1) (-1)) [985, 1017, 603, 601]))))) (BT.nd 796 (BT.nd 794 (BT.nd 793 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 1 (-2) 6 (-2) 1 (-2) 6 (-3) 2 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 (-2) 1 (-2) 6 (-2) 1 (-1) 3) [602, 1018, 604, 1019])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 6 (-3) 2 (-2) 4 (-2) 1 (-1)) (Q.mk 1 0 1 (-2) 2 0 3 (-6) 2 (-1) 4 (-6) 2 (-1) 2 (-3)) [1019, 603, 1020, 602]))) (BT.nd 795 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 1 (-2) 6 (-2) 1 (-2) 4 (-1) 1 (-2) 2 0 0 (-1)) (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 (-2) (-1) 4 (-2) (-2) 0 2 (-1)) [605, 610, 1021, 604])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 6 (-1) 0 (-2) 2 0 0 (-1)) (Q.mk 1 0 (-1) 2 2 0 (-3) 6 2 1 (-4) 6 2 0 (-2) 3) [1021, 1015, 605, 1022])))) (BT.nd 798 (BT.nd 797 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 2 (-4) 2 0 3 (-6) 2 (-1) 4 (-6) 0 0 2 (-3)) (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-6) 3 0 2 (-4) 2 0 1) [606, 1023, 634, 1024])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 0 3 (-6) 2 (-1) 4 (-6) 2 (-1) 2 (-3)) (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 6 (-3) 2 (-2) 4 (-2) 1 (-1)) [1024, 607, 1025, 606]))) (BT.nd 799 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] (Q.mk 3 (-1) 1 (-2) 6 (-3) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) (Q.mk 1 (-1) 0 2 2 (-3) 1 4 0 (-2) 1 4 0 (-1) 0 3) [992, 608, 1018, 1026])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 2 3 (-4) (-2) 1 2 (-3)) [609, 1026, 1027, 608])))))))
def ch25 : BT :=
  (BT.nd 816 (BT.nd 808 (BT.nd 804 (BT.nd 802 (BT.nd 801 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 (-1) 3 (-6) 2 (-1) 2 (-3)) (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 1 (-3) 2 2 1 (-2) 1) [1027, 1025, 609, 1028])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1] (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 0 1 (-4) 2 0 0 (-1)) (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 4 (-3) 4 (-2) 2 (-2) 3) [611, 1029, 610, 1030]))) (BT.nd 803 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 0 1 (-4) 2 0 1 (-3)) (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 0 1 (-4) 2 0 1 (-3)) [1030, 640, 1028, 611])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-2) 4 0 1 (-4) 8 0 0 (-3) 8 0 0 (-1) 3) (Q.mk 1 0 (-2) 4 0 1 (-4) 8 0 0 (-3) 8 0 0 (-1) 3) [910, 997, 612, 1031])))) (BT.nd 806 (BT.nd 805 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-2) 4 0 1 (-4) 8 0 1 (-3) 6 0 1 (-2) 3) (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-3) 5 (-2) 0 (-1) 2 (-1)) [911, 613, 1032, 612])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-2) 4 2 0 (-3) 6 2 1 (-4) 6 0 1 (-2) 3) (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-6) 5 (-2) 2 (-2) 2 (-1) 1) [614, 1033, 613, 1034]))) (BT.nd 807 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-1) 2 2 0 (-3) 6 2 1 (-4) 6 2 0 (-2) 3) (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 6 (-1) 0 (-2) 2 0 0 (-1)) [1034, 618, 1000, 614])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 3 (-3) 2 0 2 (-2) 1) (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 (-1) 5 (-6) 0 0 2 (-3)) [914, 619, 1035, 615]))))) (BT.nd 812 (BT.nd 810 (BT.nd 809 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 3 (-5) 6 0 1 (-2) 3) (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 3 (-5) 6 0 1 (-2) 3) [915, 1036, 616, 1037])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 2 (-5) 6 2 1 (-4) 6 0 1 (-2) 3) (Q.mk 3 (-2) 1 0 6 (-4) 1 2 6 (-5) 2 2 2 (-2) 1 1) [1038, 617, 1036, 1039]))) (BT.nd 811 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 1 (-3) 4 2 1 (-4) 6 2 0 (-2) 3) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) (-4) 5 (-1) (-2) (-2) 2 0 (-1)) [618, 1039, 622, 617])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 2 (-3) 2 2 3 (-4) 2 0 2 (-2) 1) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 (-2) 5 (-4) 2 0 2 (-2) 1) [623, 1040, 619, 1041])))) (BT.nd 814 (BT.nd 813 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 4 1 (-4) 4 4 1 (-3) 2 2 0 (-1) 1) (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-3) (-1) 6 2 (-1) (-1) 3) [1042, 620, 621, 1043])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 2 (-3) 2 4 1 (-3) 2 2 1 (-2) 1) (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) (-2) 3 2 (-6) 0 1 1 (-3)) [625, 1043, 1041, 620]))) (BT.nd 815 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] (Q.mk 3 0 (-2) 2 4 1 (-4) 4 4 0 (-3) 4 2 0 (-1) 1) (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 0 1 4 (-2) 0 1 1) [621, 1008, 1042, 1044])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 4 1 (-4) 4 4 0 (-3) 4 2 0 (-2) 3) (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-4) 5 (-4) 2 (-2) 2 (-1)) [1044, 622, 1045, 621])))))) (BT.nd 824 (BT.nd 820 (BT.nd 818 (BT.nd 817 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 3 (-3) 0 2 3 (-4) 2 0 2 (-2) 1) (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 8 (-3) (-1) 2 4 (-2) 0 1) [1046, 623, 628, 1047])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 2 (-3) 2 2 3 (-4) 2 2 1 (-2) 1) (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 2 3 (-2) (-2) 0 2 (-1) (-1)) [1041, 1047, 625, 623]))) (BT.nd 819 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] (Q.mk 3 0 (-1) 0 4 1 (-2) 0 4 1 (-3) 2 2 0 (-1) 1) (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-3) 6 (-2) 1 (-1) 3) [624, 1048, 626, 1049])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 1 (-3) 2 2 1 (-2) 1) (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 (-1) 3 (-6) 2 (-1) 2 (-3)) [1049, 625, 1050, 624])))) (BT.nd 822 (BT.nd 821 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2] (Q.mk 3 0 (-1) 0 4 1 (-2) 0 4 0 (-1) 0 2 0 0 (-1)) (Q.mk (-1) 0 1 0 (-4) 1 2 0 (-4) 0 3 0 (-2) 0 2 (-1)) [627, 1014, 1051, 626])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 1 (-1) (-2) 2 0 0 (-1)) (Q.mk 1 0 (-1) 2 4 (-1) (-2) 4 4 (-1) (-3) 6 2 0 (-2) 3) [1051, 633, 627, 1052]))) (BT.nd 823 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] (Q.mk 1 2 (-2) 0 2 3 (-3) 0 0 4 (-3) 0 0 2 (-2) 1) (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-8) 4 1 0 (-4) 2 0 1) [628, 1053, 1046, 1054])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 3 (-3) 0 0 4 (-3) 0 0 2 (-1) (-1)) (Q.mk 3 (-1) 0 0 6 (-3) 1 0 8 (-4) 1 0 4 (-2) 1 (-1)) [1054, 629, 1055, 628]))))) (BT.nd 828 (BT.nd 826 (BT.nd 825 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 0 (-2) 0 3 0 (-4) 0 3 (-1) (-2) 0 1 0 (-1)) (Q.mk 1 (-1) 0 2 0 (-1) 0 4 0 (-1) (-1) 6 0 (-1) 0 3) [931, 630, 636, 1056])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 0 3 (-1) (-2) 0 2 (-1) (-1)) (Q.mk (-1) 1 1 (-2) (-2) 1 3 (-4) (-2) 1 4 (-6) (-2) 1 2 (-3)) [631, 1056, 1057, 630]))) (BT.nd 827 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 2 3 (-2) (-2) 0 2 (-1) (-1)) (Q.mk 1 1 (-1) 0 2 2 (-3) 2 2 3 (-4) 2 2 1 (-2) 1) [1057, 1055, 631, 1058])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2] (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 4 1 (-1) (-2) 2 0 0 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 3 (-3) 4 (-2) 3 (-4) 6 (-2) 2 (-2) 3) [633, 1059, 632, 1060])))) (BT.nd 830 (BT.nd 829 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 4 1 (-1) (-2) 2 1 (-1) (-1)) (Q.mk 1 0 1 (-2) 2 1 1 (-4) 2 1 2 (-6) 2 0 1 (-3)) [1060, 1052, 1058, 633])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 2 (-4) 0 1 4 (-8) 0 1 3 (-6) 0 0 2 (-3)) (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-3) 3 2 0 (-2) 2 1) [936, 634, 1061, 1062]))) (BT.nd 831 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 2 (-4) 2 0 3 (-6) 0 1 3 (-6) 0 1 1 (-3)) (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-6) 3 2 (-2) (-4) 2 1 (-1)) [635, 1062, 1063, 634])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 0 3 (-6) 2 1 2 (-6) 0 1 1 (-3)) (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 6 (-1) (-2) 2 4 (-1) (-1) 1) [1063, 638, 635, 1064])))))))
def ch26 : BT :=
  (BT.nd 848 (BT.nd 840 (BT.nd 836 (BT.nd 834 (BT.nd 833 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 0 3 0 (-4) 0 2 1 (-4) 0 1 1 (-3)) (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 (-2) 5 (-4) 0 (-1) 3 (-3)) [939, 637, 1065, 636])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 2 1 1 (-4) 2 1 2 (-6) 0 1 1 (-3)) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 (-4) 5 (-3) 2 (-2) 3 (-2) 1) [638, 1066, 637, 1067]))) (BT.nd 835 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 1 1 (-4) 2 1 2 (-6) 2 0 1 (-3)) (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 4 1 (-1) (-2) 2 1 (-1) (-1)) [1067, 1064, 640, 638])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 4 1 0 (-4) 4 0 1 (-4) 2 0 0 (-1)) (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-4) 1 4 2 (-2) 0 3) [1068, 639, 1059, 1069])))) (BT.nd 838 (BT.nd 837 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 2 1 1 (-4) 4 0 1 (-4) 2 0 1 (-3)) (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) (-4) 4 1 (-4) (-2) 2 1 (-3)) [640, 1069, 1067, 639])) (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 0 (-1) 6 0 (-1) (-1) 6 0 0 (-1) 3) (Q.mk 3 (-2) 0 2 6 (-3) (-1) 4 6 (-3) 0 2 2 (-1) 0 1) []))) (BT.nd 839 (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 (-1) (-1) 6 0 (-1) 0 3) (Q.mk (-1) 2 0 (-2) 0 3 0 (-4) 0 3 (-1) (-2) 0 1 0 (-1)) [])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 1 2 (-2) (-1) 1 4 0 (-2) 1 4 0 (-1) 1 1) (Q.mk (-3) 1 0 2 (-6) 3 (-1) 4 (-4) 2 (-1) 4 (-2) 1 0 1) []))))) (BT.nd 844 (BT.nd 842 (BT.nd 841 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) (-1) 1 4 0 (-2) 1 4 0 (-1) 0 3) (Q.mk 3 (-2) 2 (-2) 6 (-3) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) [])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 1 2 (-2) (-2) 3 2 (-2) (-1) 2 2 0 (-1) 1 1) (Q.mk (-1) (-1) 1 2 (-2) (-2) 3 2 (-2) (-1) 2 2 0 (-1) 1 1) []))) (BT.nd 843 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 1 2 (-2) (-1) 1 4 (-2) (-1) 2 2 (-2) 0 1 1) (Q.mk (-3) 1 2 (-2) (-6) 2 3 (-2) (-4) 1 3 (-2) (-2) 1 1 (-1)) [])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) (-1) 1 4 (-4) 0 1 4 (-2) 0 1 1) (Q.mk 3 0 (-2) 2 6 (-1) (-3) 4 4 0 (-3) 4 2 0 (-1) 1) [])))) (BT.nd 846 (BT.nd 845 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 (-2) (-2) 3 2 0 (-3) 3 2 0 (-1) 1 1) (Q.mk 1 (-1) (-1) 4 2 (-1) (-3) 8 2 (-1) (-2) 6 0 0 (-1) 3) [])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 (-2) (-2) 3 2 (-2) (-1) 2 2 (-2) 0 1 1) (Q.mk 1 (-2) 3 (-2) 2 (-4) 5 (-2) 2 (-3) 4 (-2) 0 (-1) 2 (-1)) []))) (BT.nd 847 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 (-4) 0 3 0 (-2) 0 1 1) (Q.mk (-3) 3 (-1) 0 (-6) 5 (-1) 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) [])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0] (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 (-4) 0 3 0 (-2) 0 2 (-1)) (Q.mk 3 0 (-1) 0 6 (-1) (-1) 0 4 0 (-1) 0 2 0 0 (-1)) [])))))) (BT.nd 856 (BT.nd 852 (BT.nd 850 (BT.nd 849 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 0 (-3) 4 0 0 (-3) 3 2 0 (-2) 2 1) (Q.mk (-1) 1 2 (-4) 0 1 4 (-8) 0 1 3 (-6) 0 0 2 (-3)) [])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 0 (-3) 4 0 0 (-3) 5 (-2) 0 (-1) 2 (-1)) (Q.mk (-1) 1 (-2) 4 0 1 (-4) 8 0 1 (-3) 6 0 1 (-2) 3) []))) (BT.nd 851 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 (-2) (-2) 5 (-2) (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) (Q.mk 1 (-2) 1 2 2 (-4) 3 2 2 (-3) 2 2 2 (-2) 1 1) [])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0] (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 (-2) (-1) 4 (-2) (-2) 0 2 (-1)) (Q.mk (-3) 2 1 (-2) (-6) 4 1 (-2) (-4) 3 1 (-2) (-2) 2 0 (-1)) [])))) (BT.nd 854 (BT.nd 853 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 (-1) 5 (-6) 0 0 2 (-3)) (Q.mk (-1) 2 (-2) 2 0 3 (-4) 4 0 3 (-3) 2 0 2 (-2) 1) [])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) (-1) 5 (-4) 0 (-2) 5 (-4) 0 (-1) 2 (-1)) (Q.mk 3 (-2) 0 2 6 (-3) (-1) 4 4 (-2) (-1) 4 2 (-1) (-1) 3) []))) (BT.nd 855 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 (-2) 5 (-4) 0 (-1) 3 (-3)) (Q.mk (-1) 2 0 (-2) 0 3 0 (-4) 0 2 1 (-4) 0 1 1 (-3)) [])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) (-1) 3 (-2) (-2) (-1) 5 (-4) (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) (Q.mk (-3) 1 0 2 (-6) 2 1 2 (-4) 1 1 2 (-2) 0 1 1) []))))) (BT.nd 860 (BT.nd 858 (BT.nd 857 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) (-1) 5 (-4) (-2) (-1) 4 (-2) (-2) 0 2 (-1)) (Q.mk 3 (-2) 2 (-2) 6 (-4) 3 (-2) 4 (-3) 3 (-2) 2 (-2) 2 (-1)) [])) (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 (-1) 4 (-2) 0 (-1) 6 (-2) 1 (-2) 6 0 0 (-1) 3) (Q.mk (-3) 1 0 2 (-6) 2 1 2 (-6) 3 0 2 (-2) 1 0 1) []))) (BT.nd 859 (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-2) 0 (-1) 6 (-2) 1 (-2) 6 (-2) 1 (-1) 3) (Q.mk 3 (-2) 2 (-2) 6 (-4) 3 (-2) 6 (-3) 2 (-2) 2 (-1) 1 (-1)) [])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-3) 1 0 2 (-6) 3 (-1) 4 (-4) 2 (-1) 4 (-2) 1 0 1) (Q.mk (-1) (-1) 1 2 (-2) (-1) 1 4 0 (-2) 1 4 0 (-1) 1 1) [])))) (BT.nd 862 (BT.nd 861 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-3) 1 0 2 (-4) 1 0 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) (Q.mk (-3) 1 2 (-2) (-4) 1 4 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) [])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 1 (-1) 6 (-2) 1 (-1) 3) (Q.mk 3 0 (-2) 2 4 1 (-4) 4 4 1 (-3) 2 2 0 (-1) 1) []))) (BT.nd 863 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] (Q.mk (-3) 1 0 2 (-6) 2 1 2 (-6) 3 0 2 (-2) 1 0 1) (Q.mk (-1) 0 (-1) 4 (-2) 0 (-1) 6 (-2) 1 (-2) 6 0 0 (-1) 3) [])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] (Q.mk (-3) 1 0 2 (-6) 2 1 2 (-4) 1 1 2 (-2) 0 1 1) (Q.mk (-1) (-1) 3 (-2) (-2) (-1) 5 (-4) (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) [])))))))
def ch27 : BT :=
  (BT.nd 880 (BT.nd 872 (BT.nd 868 (BT.nd 866 (BT.nd 865 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] (Q.mk (-3) 1 0 2 (-4) 1 0 4 (-4) 0 1 4 (-2) 0 1 1) (Q.mk (-3) 3 (-2) 2 (-4) 5 (-4) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) [])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0] (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 0 1 4 (-2) 0 0 3) (Q.mk 3 0 0 (-2) 4 1 0 (-4) 4 0 1 (-4) 2 0 0 (-1)) []))) (BT.nd 867 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 2 1 2 (-6) 3 0 2 (-4) 2 0 1) (Q.mk 1 (-1) 3 (-4) 2 (-2) 5 (-6) 2 (-1) 4 (-6) 0 0 2 (-3)) [])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 2 1 2 (-6) 1 2 2 (-2) 0 1 1) (Q.mk 1 1 (-3) 4 2 2 (-5) 6 2 1 (-4) 6 0 1 (-2) 3) [])))) (BT.nd 870 (BT.nd 869 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 1 3 0 (-4) 0 3 0 (-2) 0 1 1) (Q.mk 3 (-3) 2 0 6 (-5) 3 0 4 (-4) 3 0 2 (-2) 1 1) [])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 0 3 0 (-2) 0 2 (-1)) (Q.mk (-3) 3 (-1) 0 (-4) 5 (-2) 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) []))) (BT.nd 871 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-8) 4 1 0 (-4) 2 0 1) (Q.mk (-1) 3 (-2) 0 (-2) 5 (-3) 0 0 4 (-3) 0 0 2 (-2) 1) [])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 2 3 (-2) (-6) 3 2 (-2) (-2) 1 1 (-1)) (Q.mk 1 (-1) (-1) 4 2 (-2) (-1) 6 2 (-1) (-2) 6 2 (-1) (-1) 3) []))))) (BT.nd 876 (BT.nd 874 (BT.nd 873 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-6) 3 2 (-2) (-4) 2 1 (-1)) (Q.mk (-1) 1 2 (-4) (-2) 2 3 (-6) 0 1 3 (-6) 0 1 1 (-3)) [])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 2 (-2) (-6) 2 3 (-2) (-4) 1 3 (-2) (-2) 1 1 (-1)) (Q.mk (-1) (-1) 1 2 (-2) (-1) 1 4 (-2) (-1) 2 2 (-2) 0 1 1) []))) (BT.nd 875 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] (Q.mk (-3) 1 1 0 (-6) 2 3 (-2) (-4) 1 3 (-2) (-2) 0 2 (-1)) (Q.mk 1 (-2) 3 (-2) 2 (-3) 5 (-4) 2 (-3) 4 (-2) 2 (-2) 2 (-1)) [])) (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 0 5 (-6) (-2) 1 4 (-6) 0 0 2 (-3)) (Q.mk 3 (-2) 0 2 6 (-4) 1 2 6 (-3) 0 2 4 (-2) 0 1) [])))) (BT.nd 878 (BT.nd 877 (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) (-2) 1 4 (-6) (-2) 1 2 (-3)) (Q.mk (-1) 2 0 (-2) (-2) 4 (-1) (-2) 0 3 (-1) (-2) 0 2 (-1) (-1)) [])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-3) 1 2 (-2) (-4) 1 4 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) (Q.mk (-3) 1 0 2 (-4) 1 0 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) []))) (BT.nd 879 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-4) 1 4 (-4) (-4) 2 3 (-4) (-2) 1 2 (-3)) (Q.mk 3 (-2) 2 (-2) 4 (-3) 4 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) [])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-3) 1 2 (-2) (-4) 1 4 (-4) (-4) 1 3 (-2) (-2) 0 2 (-1)) (Q.mk (-3) 1 2 (-2) (-4) 1 4 (-4) (-4) 1 3 (-2) (-2) 0 2 (-1)) [])))))) (BT.nd 888 (BT.nd 884 (BT.nd 882 (BT.nd 881 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] (Q.mk (-1) 0 2 (-2) (-4) 1 4 (-4) (-4) 0 5 (-4) (-2) 0 2 (-1)) (Q.mk 3 0 (-2) 2 4 1 (-4) 4 4 0 (-3) 4 2 0 (-2) 3) [])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-2) 4 (-2) 1 (-3) 8 (-2) 1 (-2) 6 0 0 (-1) 3) (Q.mk 1 (-2) 1 2 2 (-4) 3 2 0 (-3) 3 2 0 (-1) 1 1) []))) (BT.nd 883 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-2) 4 (-2) 2 (-3) 6 (-2) 1 (-2) 6 (-2) 1 (-1) 3) (Q.mk (-3) 2 1 (-2) (-6) 4 1 (-2) (-6) 3 2 (-2) (-2) 1 1 (-1)) [])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 (-4) 3 (-3) 6 (-2) 1 (-1) 3) (Q.mk 3 0 (-1) 0 6 (-1) (-1) 0 6 (-1) (-2) 2 2 0 (-1) 1) [])))) (BT.nd 886 (BT.nd 885 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-6) 3 (-1) 4 (-6) 3 0 2 (-2) 1 0 1) (Q.mk 1 (-1) (-1) 4 2 (-2) (-1) 6 0 (-1) (-1) 6 0 0 (-1) 3) [])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-6) 3 (-1) 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) (Q.mk 1 (-2) 3 (-2) 2 (-3) 5 (-4) 0 (-2) 5 (-4) 0 (-1) 2 (-1)) []))) (BT.nd 887 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-3) 6 (-2) 1 (-1) 3) (Q.mk (-3) 3 (-1) 0 (-4) 5 (-2) 0 (-4) 5 (-3) 2 (-2) 2 (-1) 1) [])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0] (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-3) 6 (-2) 2 (-2) 3) (Q.mk 3 0 (-1) 0 4 1 (-2) 0 4 1 (-1) (-2) 2 0 0 (-1)) []))))) (BT.nd 892 (BT.nd 890 (BT.nd 889 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-6) 4 (-1) 2 (-6) 3 0 2 (-4) 2 0 1) (Q.mk (-1) 1 2 (-4) (-2) 2 3 (-6) (-2) 1 4 (-6) 0 0 2 (-3)) [])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-6) 4 (-1) 2 (-6) 5 (-2) 2 (-2) 2 (-1) 1) (Q.mk (-1) 1 (-2) 4 (-2) 2 (-3) 6 (-2) 3 (-4) 6 0 1 (-2) 3) []))) (BT.nd 891 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-6) 5 (-3) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) (Q.mk 1 (-2) 1 2 2 (-3) 1 4 4 (-4) 1 4 2 (-2) 1 1) [])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0] (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 4 (-3) 4 (-2) 2 (-2) 3) (Q.mk (-3) 2 1 (-2) (-4) 3 2 (-4) (-4) 4 1 (-4) (-2) 2 0 (-1)) [])))) (BT.nd 894 (BT.nd 893 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-8) 5 (-1) 2 (-4) 2 0 1) (Q.mk 1 2 (-2) 0 2 3 (-3) 0 2 3 (-4) 2 0 2 (-2) 1) [])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 5 (-1) 0 (-6) 5 (-2) 2 (-2) 2 (-1) 1) (Q.mk 1 0 (-2) 4 2 0 (-3) 6 4 (-1) (-3) 6 2 (-1) (-1) 3) []))) (BT.nd 895 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-6) 5 (-2) 2 (-4) 3 (-1) 1) (Q.mk 1 0 2 (-4) 2 0 3 (-6) 2 1 2 (-6) 0 1 1 (-3)) [])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 3 (-1) 0 (-6) 5 (-1) 0 (-4) 4 (-1) 0 (-2) 2 (-1) 1) (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 (-4) 0 3 0 (-2) 0 1 1) [])))))))
def ch28 : BT :=
  (BT.nd 912 (BT.nd 904 (BT.nd 900 (BT.nd 898 (BT.nd 897 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 5 (-1) 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) (Q.mk 1 (-2) 2 0 2 (-3) 3 0 4 (-4) 3 0 2 (-2) 2 (-1)) [])) (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-8) 5 0 0 (-8) 4 1 0 (-4) 2 0 1) (Q.mk 5 (-2) 0 0 8 (-3) 0 0 8 (-4) 1 0 4 (-2) 0 1) []))) (BT.nd 899 (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-8) 4 1 0 (-4) 2 1 (-1)) (Q.mk 1 2 (-2) 0 2 3 (-3) 0 0 4 (-3) 0 0 2 (-1) (-1)) [])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 1 (-2) (-6) 4 1 (-2) (-6) 3 2 (-2) (-2) 1 1 (-1)) (Q.mk (-1) 1 (-2) 4 (-2) 2 (-3) 6 (-2) 1 (-2) 6 (-2) 1 (-1) 3) [])))) (BT.nd 902 (BT.nd 901 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 4 1 (-2) (-6) 3 2 (-2) (-4) 2 1 (-1)) (Q.mk 1 0 2 (-4) 2 0 3 (-6) 2 (-1) 4 (-6) 2 (-1) 2 (-3)) [])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 1 (-2) (-6) 4 1 (-2) (-4) 3 1 (-2) (-2) 2 0 (-1)) (Q.mk (-1) (-1) 2 0 (-2) (-1) 3 0 (-2) (-1) 4 (-2) (-2) 0 2 (-1)) []))) (BT.nd 903 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] (Q.mk (-3) 2 0 0 (-6) 4 1 (-2) (-6) 5 0 (-2) (-2) 2 0 (-1)) (Q.mk 1 0 (-2) 4 2 0 (-3) 6 2 1 (-4) 6 2 0 (-2) 3) [])) (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 2 (-4) (-2) 2 3 (-6) (-2) 1 4 (-6) 0 0 2 (-3)) (Q.mk (-3) 2 (-1) 2 (-6) 4 (-1) 2 (-6) 3 0 2 (-4) 2 0 1) []))))) (BT.nd 908 (BT.nd 906 (BT.nd 905 (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 3 (-6) (-2) 1 4 (-6) (-2) 1 2 (-3)) (Q.mk 3 (-1) 1 (-2) 6 (-2) 1 (-2) 6 (-3) 2 (-2) 4 (-2) 1 (-1)) [])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-3) 2 1 (-2) (-6) 3 3 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) (Q.mk 1 (-2) 1 2 2 (-3) 1 4 0 (-2) 1 4 0 (-1) 0 3) []))) (BT.nd 907 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-3) 2 1 (-2) (-4) 3 2 (-4) (-4) 2 3 (-4) (-2) 1 2 (-3)) (Q.mk (-3) 2 1 (-2) (-4) 3 2 (-4) (-4) 2 3 (-4) (-2) 1 2 (-3)) [])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 3 3 (-6) (-2) 1 2 (-3)) (Q.mk 3 0 (-1) 0 4 1 (-2) 0 4 1 (-3) 2 2 1 (-2) 1) [])))) (BT.nd 910 (BT.nd 909 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0] (Q.mk (-3) 2 1 (-2) (-4) 3 2 (-4) (-4) 4 1 (-4) (-2) 2 0 (-1)) (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 4 (-3) 4 (-2) 2 (-2) 3) [])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0] (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 4 1 (-4) (-2) 2 1 (-3)) (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 0 1 (-4) 2 0 1 (-3)) []))) (BT.nd 911 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-2) 4 0 1 (-4) 8 0 0 (-3) 8 0 0 (-1) 3) (Q.mk (-1) 1 (-2) 4 0 1 (-4) 8 0 0 (-3) 8 0 0 (-1) 3) [])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-2) 4 0 1 (-4) 8 0 1 (-3) 6 0 1 (-2) 3) (Q.mk (-1) (-1) 2 0 0 (-3) 4 0 0 (-3) 5 (-2) 0 (-1) 2 (-1)) [])))))) (BT.nd 920 (BT.nd 916 (BT.nd 914 (BT.nd 913 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-2) 4 (-2) 2 (-3) 6 (-2) 3 (-4) 6 0 1 (-2) 3) (Q.mk (-3) 2 (-1) 2 (-6) 4 (-1) 2 (-6) 5 (-2) 2 (-2) 2 (-1) 1) [])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0] (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 (-2) 3 (-4) 6 (-2) 2 (-2) 3) (Q.mk 3 (-1) 1 (-2) 6 (-2) 1 (-2) 6 (-1) 0 (-2) 2 0 0 (-1)) []))) (BT.nd 915 (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 0 3 (-4) 4 0 3 (-3) 2 0 2 (-2) 1) (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 (-1) 5 (-6) 0 0 2 (-3)) [])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 0 3 (-4) 4 0 3 (-5) 6 0 1 (-2) 3) (Q.mk (-1) 2 (-2) 2 0 3 (-4) 4 0 3 (-5) 6 0 1 (-2) 3) [])))) (BT.nd 918 (BT.nd 917 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 4 (-5) 6 (-2) 3 (-4) 6 0 1 (-2) 3) (Q.mk 3 (-2) 0 2 6 (-4) 1 2 6 (-5) 2 2 2 (-2) 1 1) [])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 (-2) 3 (-4) 6 (-2) 2 (-2) 3) (Q.mk (-1) 2 0 (-2) (-2) 4 (-1) (-2) (-4) 5 (-1) (-2) (-2) 2 0 (-1)) []))) (BT.nd 919 (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 (-2) 5 (-4) 2 0 2 (-2) 1) (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 (-2) 5 (-4) 2 0 2 (-2) 1) [])) (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-4) 5 (-4) 4 (-4) 5 (-3) 2 (-2) 2 (-1) 1) (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-3) (-1) 6 2 (-1) (-1) 3) []))))) (BT.nd 924 (BT.nd 922 (BT.nd 921 (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 (-4) 5 (-3) 2 (-2) 3 (-2) 1) (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) (-2) 3 2 (-6) 0 1 1 (-3)) [])) (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-3) 3 (-2) 2 (-4) 5 (-4) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) (Q.mk (-3) 1 0 2 (-4) 1 0 4 (-4) 0 1 4 (-2) 0 1 1) []))) (BT.nd 923 (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] (Q.mk (-1) 2 (-2) 2 (-4) 5 (-4) 4 (-4) 4 (-3) 4 (-2) 2 (-2) 3) (Q.mk 3 (-2) 2 (-2) 4 (-3) 4 (-4) 4 (-4) 5 (-4) 2 (-2) 2 (-1)) [])) (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 5 (-3) 0 (-2) 5 (-4) 2 0 2 (-2) 1) (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 8 (-3) (-1) 2 4 (-2) 0 1) [])))) (BT.nd 926 (BT.nd 925 (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 (-2) 5 (-4) 2 (-2) 3 (-2) 1) (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 2 3 (-2) (-2) 0 2 (-1) (-1)) [])) (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-3) 3 (-1) 0 (-4) 5 (-2) 0 (-4) 5 (-3) 2 (-2) 2 (-1) 1) (Q.mk (-3) 2 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-3) 6 (-2) 1 (-1) 3) []))) (BT.nd 927 (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-4) 5 (-2) 0 (-4) 5 (-3) 2 (-2) 3 (-2) 1) (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 (-1) 3 (-6) 2 (-1) 2 (-3)) [])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-3) 3 (-1) 0 (-4) 5 (-2) 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) (Q.mk (-3) 1 1 0 (-4) 1 2 0 (-4) 0 3 0 (-2) 0 2 (-1)) [])))))))
def ch29 : BT :=
  (BT.nd 944 (BT.nd 936 (BT.nd 932 (BT.nd 930 (BT.nd 929 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] (Q.mk (-1) 2 (-1) 0 (-4) 5 (-2) 0 (-4) 5 (-1) (-2) (-2) 2 0 (-1)) (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 (-1) (-3) 6 2 0 (-2) 3) [])) (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 3 (-2) 0 (-2) 5 (-3) 0 0 4 (-3) 0 0 2 (-2) 1) (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-8) 4 1 0 (-4) 2 0 1) []))) (BT.nd 931 (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 5 (-3) 0 0 4 (-3) 0 0 2 (-1) (-1)) (Q.mk 3 (-2) 1 0 6 (-3) 1 0 8 (-4) 1 0 4 (-2) 1 (-1)) [])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 0 (-2) 0 3 0 (-4) 0 3 (-1) (-2) 0 1 0 (-1)) (Q.mk (-1) 0 0 2 0 (-1) 0 4 0 (-1) (-1) 6 0 (-1) 0 3) [])))) (BT.nd 934 (BT.nd 933 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 0 (-2) (-2) 4 (-1) (-2) 0 3 (-1) (-2) 0 2 (-1) (-1)) (Q.mk (-1) 0 2 (-2) (-2) 1 3 (-4) (-2) 1 4 (-6) (-2) 1 2 (-3)) [])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) (-2) 5 (-2) (-2) 0 2 (-1) (-1)) (Q.mk 1 1 (-2) 2 2 2 (-3) 2 2 3 (-4) 2 2 1 (-2) 1) []))) (BT.nd 935 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 0 (-2) (-2) 4 (-1) (-2) (-4) 5 (-1) (-2) (-2) 2 0 (-1)) (Q.mk (-1) 2 (-2) 2 (-2) 3 (-3) 4 (-2) 3 (-4) 6 (-2) 2 (-2) 3) [])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0] (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) (-4) 5 (-1) (-2) (-2) 3 (-1) (-1)) (Q.mk 1 1 0 (-2) 2 1 1 (-4) 2 1 2 (-6) 2 0 1 (-3)) []))))) (BT.nd 940 (BT.nd 938 (BT.nd 937 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 2 (-4) 0 1 4 (-8) 0 1 3 (-6) 0 0 2 (-3)) (Q.mk (-1) (-1) 2 0 0 (-3) 4 0 0 (-3) 3 2 0 (-2) 2 1) [])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 2 (-4) (-2) 2 3 (-6) 0 1 3 (-6) 0 1 1 (-3)) (Q.mk (-3) 1 1 0 (-6) 3 1 0 (-6) 3 2 (-2) (-4) 2 1 (-1)) []))) (BT.nd 939 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 2 3 (-6) (-2) 3 2 (-6) 0 1 1 (-3)) (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 6 (-1) (-2) 2 4 (-1) (-1) 1) [])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 2 0 (-2) 0 3 0 (-4) 0 2 1 (-4) 0 1 1 (-3)) (Q.mk (-1) 0 2 (-2) 0 (-1) 4 (-4) 0 (-2) 5 (-4) 0 (-1) 3 (-3)) [])))) (BT.nd 942 (BT.nd 941 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) (-2) 3 2 (-6) 0 1 1 (-3)) (Q.mk (-1) 2 (-2) 2 (-2) 4 (-3) 2 (-4) 5 (-3) 2 (-2) 3 (-2) 1) [])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0] (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) (-2) 3 2 (-6) (-2) 2 1 (-3)) (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 4 1 (-1) (-2) 2 1 (-1) (-1)) []))) (BT.nd 943 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0] (Q.mk (-1) 2 0 (-2) (-4) 5 0 (-4) (-4) 4 1 (-4) (-2) 2 0 (-1)) (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-4) 1 4 2 (-2) 0 3) [])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0] (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) (-4) 4 1 (-4) (-2) 2 1 (-3)) (Q.mk (-1) 2 0 (-2) (-2) 3 1 (-4) (-4) 4 1 (-4) (-2) 2 1 (-3)) [])))))) (BT.nd 952 (BT.nd 948 (BT.nd 946 (BT.nd 945 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) (-1) 4 2 (-2) (-1) 6 0 (-1) (-1) 6 0 0 (-1) 3) (Q.mk (-3) 2 (-1) 2 (-6) 3 (-1) 4 (-6) 3 0 2 (-2) 1 0 1) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) (-1) 6 0 (-1) (-1) 6 0 (-1) 0 3) (Q.mk 3 (-1) 1 (-2) 6 (-3) 3 (-4) 6 (-3) 2 (-2) 2 (-1) 1 (-1)) []))) (BT.nd 947 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 1 2 0 (-3) 2 4 0 (-2) 1 4 0 (-1) 1 1) (Q.mk 1 (-2) 1 2 0 (-3) 2 4 0 (-2) 1 4 0 (-1) 1 1) [])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 1 2 2 (-3) 1 4 0 (-2) 1 4 0 (-1) 0 3) (Q.mk (-3) 2 1 (-2) (-6) 3 3 (-4) (-4) 2 3 (-4) (-2) 1 1 (-1)) [])))) (BT.nd 950 (BT.nd 949 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-3) 1 4 2 (-3) 0 6 0 (-1) 0 3) (Q.mk 3 0 (-1) 0 6 0 (-3) 2 4 1 (-3) 2 2 0 (-1) 1) [])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 1 2 2 (-4) 3 2 0 (-3) 3 2 0 (-1) 1 1) (Q.mk (-1) 1 (-2) 4 (-2) 1 (-3) 8 (-2) 1 (-2) 6 0 0 (-1) 3) []))) (BT.nd 951 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 1 2 2 (-4) 3 2 2 (-3) 2 2 2 (-2) 1 1) (Q.mk (-1) (-1) 2 0 (-2) (-2) 5 (-2) (-2) (-1) 4 (-2) 0 (-1) 2 (-1)) [])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 1 2 2 (-3) 1 4 4 (-4) 1 4 2 (-2) 1 1) (Q.mk (-3) 2 (-1) 2 (-6) 5 (-3) 4 (-4) 4 (-3) 4 (-2) 2 (-1) 1) []))))) (BT.nd 956 (BT.nd 954 (BT.nd 953 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1] (Q.mk 1 (-1) 0 2 2 (-3) 1 4 4 (-4) 1 4 2 (-2) 0 3) (Q.mk 3 (-1) 1 (-2) 6 (-1) 1 (-4) 4 0 1 (-4) 2 0 0 (-1)) [])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-4) 3 2 0 (-3) 3 2 0 (-2) 2 1) (Q.mk 1 0 2 (-4) 2 (-1) 5 (-8) 2 (-1) 4 (-6) 0 0 2 (-3)) []))) (BT.nd 955 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-4) 3 2 4 (-5) 3 2 2 (-2) 1 1) (Q.mk 1 0 (-2) 4 2 1 (-5) 8 2 1 (-4) 6 0 1 (-2) 3) [])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 4 (-5) 4 0 4 (-4) 3 0 2 (-2) 1 1) (Q.mk 1 (-2) 2 0 4 (-5) 4 0 4 (-4) 3 0 2 (-2) 1 1) [])))) (BT.nd 958 (BT.nd 957 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-3) 3 0 4 (-4) 3 0 2 (-2) 2 (-1)) (Q.mk (-3) 2 0 0 (-6) 5 (-1) 0 (-4) 4 (-1) 0 (-2) 2 0 (-1)) [])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-4) 5 0 0 (-2) 2 1) (Q.mk 1 2 (-2) 0 0 5 (-4) 0 0 4 (-3) 0 0 2 (-2) 1) []))) (BT.nd 959 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-4) 5 (-2) 0 (-3) 5 (-2) 0 (-1) 2 (-1)) (Q.mk 1 0 (-2) 4 2 (-1) (-3) 8 2 (-1) (-2) 6 2 (-1) (-1) 3) [])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-3) 5 (-2) 0 (-2) 3 (-1)) (Q.mk 1 0 2 (-4) 0 1 4 (-8) 0 1 3 (-6) 0 1 1 (-3)) [])))))))
def ch30 : BT :=
  (BT.nd 976 (BT.nd 968 (BT.nd 964 (BT.nd 962 (BT.nd 961 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 3 (-2) 2 (-4) 5 (-2) 2 (-3) 4 (-2) 0 (-1) 2 (-1)) (Q.mk (-1) (-1) 2 0 (-2) (-2) 3 2 (-2) (-1) 2 2 (-2) 0 1 1) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] (Q.mk 1 (-2) 2 0 2 (-4) 5 (-2) 2 (-3) 4 (-2) 2 (-2) 2 (-1)) (Q.mk 1 (-2) 2 0 2 (-4) 5 (-2) 2 (-3) 4 (-2) 2 (-2) 2 (-1)) []))) (BT.nd 963 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-2) 5 (-6) 0 (-1) 5 (-6) 0 0 2 (-3)) (Q.mk 3 (-1) (-1) 2 6 (-3) (-1) 4 6 (-3) 0 2 4 (-2) 0 1) [])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 (-1) 5 (-6) 0 (-1) 3 (-3)) (Q.mk 1 1 0 (-2) 0 3 0 (-4) 0 3 (-1) (-2) 0 2 (-1) (-1)) [])))) (BT.nd 966 (BT.nd 965 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-2) 3 (-2) 2 (-3) 5 (-4) 0 (-2) 5 (-4) 0 (-1) 2 (-1)) (Q.mk (-3) 2 (-1) 2 (-6) 3 (-1) 4 (-4) 2 (-1) 4 (-2) 1 (-1) 3) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-3) 5 (-4) 0 (-2) 5 (-4) 0 (-1) 3 (-3)) (Q.mk 3 (-1) 1 (-2) 6 (-3) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) []))) (BT.nd 967 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-2) 3 (-2) 2 (-3) 5 (-4) 2 (-3) 4 (-2) 2 (-2) 2 (-1)) (Q.mk (-3) 1 1 0 (-6) 2 3 (-2) (-4) 1 3 (-2) (-2) 0 2 (-1)) [])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-3) 5 (-4) 4 (-4) 5 (-4) 2 (-2) 2 (-1)) (Q.mk 3 (-1) (-1) 2 6 (-1) (-3) 4 4 0 (-3) 4 2 0 (-2) 3) []))))) (BT.nd 972 (BT.nd 970 (BT.nd 969 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) (-1) 4 2 (-1) (-3) 8 2 (-1) (-2) 6 0 0 (-1) 3) (Q.mk (-1) (-1) 2 0 (-2) (-2) 3 2 0 (-3) 3 2 0 (-1) 1 1) [])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) (-1) 4 2 (-2) (-1) 6 2 (-1) (-2) 6 2 (-1) (-1) 3) (Q.mk (-3) 1 1 0 (-6) 2 3 (-2) (-6) 3 2 (-2) (-2) 1 1 (-1)) []))) (BT.nd 971 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 2 (-2) (-1) 6 4 (-3) (-1) 6 2 (-1) (-1) 3) (Q.mk 3 (-1) (-1) 2 6 (-1) (-3) 4 6 (-1) (-2) 2 2 0 (-1) 1) [])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 6 (-3) (-1) 4 6 (-3) 0 2 2 (-1) 0 1) (Q.mk (-1) 0 0 2 (-2) 0 (-1) 6 0 (-1) (-1) 6 0 0 (-1) 3) [])))) (BT.nd 974 (BT.nd 973 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 6 (-3) (-1) 4 4 (-2) (-1) 4 2 (-1) (-1) 3) (Q.mk (-1) 0 2 (-2) (-2) (-1) 5 (-4) 0 (-2) 5 (-4) 0 (-1) 2 (-1)) [])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-3) (-1) 6 2 (-1) (-1) 3) (Q.mk (-1) 2 (-2) 2 (-4) 5 (-4) 4 (-4) 5 (-3) 2 (-2) 2 (-1) 1) []))) (BT.nd 975 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1] (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-3) (-1) 6 2 (-2) 0 3) (Q.mk 1 1 0 (-2) 4 1 0 (-4) 4 1 (-1) (-2) 2 0 0 (-1)) [])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 6 (-4) 1 2 6 (-3) 0 2 4 (-2) 0 1) (Q.mk (-1) 0 2 (-2) (-2) 0 5 (-6) (-2) 1 4 (-6) 0 0 2 (-3)) [])))))) (BT.nd 984 (BT.nd 980 (BT.nd 978 (BT.nd 977 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 6 (-4) 1 2 6 (-5) 2 2 2 (-2) 1 1) (Q.mk (-1) 2 (-2) 2 (-2) 4 (-5) 6 (-2) 3 (-4) 6 0 1 (-2) 3) [])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 6 (-5) 1 4 4 (-4) 1 4 2 (-2) 1 1) (Q.mk 3 (-2) 0 2 6 (-5) 1 4 4 (-4) 1 4 2 (-2) 1 1) []))) (BT.nd 979 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1] (Q.mk 3 (-2) 0 2 4 (-3) 0 4 4 (-4) 1 4 2 (-2) 0 3) (Q.mk (-1) 2 0 (-2) (-4) 5 0 (-4) (-4) 4 1 (-4) (-2) 2 0 (-1)) [])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-4) 1 2 8 (-5) 1 2 4 (-2) 0 1) (Q.mk 1 1 (-2) 2 2 3 (-5) 4 2 3 (-4) 2 0 2 (-2) 1) [])))) (BT.nd 982 (BT.nd 981 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-5) 3 0 6 (-5) 2 2 2 (-2) 1 1) (Q.mk 3 (-1) (-1) 2 6 (-2) (-3) 6 4 (-1) (-3) 6 2 (-1) (-1) 3) [])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-4) 1 2 6 (-5) 2 2 4 (-3) 1 1) (Q.mk 1 1 0 (-2) 2 2 1 (-6) 2 1 2 (-6) 0 1 1 (-3)) []))) (BT.nd 983 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-3) 2 0 6 (-5) 3 0 4 (-4) 3 0 2 (-2) 1 1) (Q.mk (-3) 1 1 0 (-6) 1 3 0 (-4) 0 3 0 (-2) 0 1 1) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-5) 3 0 4 (-4) 3 0 2 (-2) 2 (-1)) (Q.mk 3 (-2) 1 0 6 (-5) 3 0 4 (-4) 3 0 2 (-2) 2 (-1)) []))))) (BT.nd 988 (BT.nd 986 (BT.nd 985 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 8 (-5) 2 0 8 (-4) 1 0 4 (-2) 0 1) (Q.mk 3 (-2) 1 0 8 (-5) 2 0 8 (-4) 1 0 4 (-2) 0 1) [])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-3) 1 0 8 (-4) 1 0 4 (-2) 1 (-1)) (Q.mk (-1) 2 (-1) 0 (-2) 5 (-3) 0 0 4 (-3) 0 0 2 (-1) (-1)) []))) (BT.nd 987 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 2 (-2) 6 (-4) 3 (-2) 6 (-3) 2 (-2) 2 (-1) 1 (-1)) (Q.mk (-1) 0 0 2 (-2) 0 (-1) 6 (-2) 1 (-2) 6 (-2) 1 (-1) 3) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-4) 3 (-2) 6 (-3) 2 (-2) 4 (-2) 1 (-1)) (Q.mk 1 (-1) 2 (-2) 2 (-2) 5 (-6) 2 (-1) 4 (-6) 2 (-1) 2 (-3)) [])))) (BT.nd 990 (BT.nd 989 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 2 (-2) 6 (-4) 3 (-2) 4 (-3) 3 (-2) 2 (-2) 2 (-1)) (Q.mk (-1) 0 2 (-2) (-2) (-1) 5 (-4) (-2) (-1) 4 (-2) (-2) 0 2 (-1)) [])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] (Q.mk 3 (-2) 1 0 6 (-4) 3 (-2) 6 (-5) 4 (-2) 2 (-2) 2 (-1)) (Q.mk 1 1 (-2) 2 2 2 (-5) 6 2 1 (-4) 6 2 0 (-2) 3) []))) (BT.nd 991 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 3 (-4) 2 (-2) 5 (-6) 2 (-1) 4 (-6) 0 0 2 (-3)) (Q.mk (-3) 1 1 0 (-6) 2 1 2 (-6) 3 0 2 (-4) 2 0 1) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 2 (-2) 5 (-6) 2 (-1) 4 (-6) 2 (-1) 2 (-3)) (Q.mk 3 (-2) 1 0 6 (-4) 3 (-2) 6 (-3) 2 (-2) 4 (-2) 1 (-1)) [])))))))
def ch31 : BT :=
  (BT.nd 1008 (BT.nd 1000 (BT.nd 996 (BT.nd 994 (BT.nd 993 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] (Q.mk 3 (-2) 2 (-2) 6 (-3) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 1 (-1)) (Q.mk (-1) 0 0 2 (-2) (-1) 1 4 0 (-2) 1 4 0 (-1) 0 3) [])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] (Q.mk 3 (-2) 2 (-2) 4 (-3) 4 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) (Q.mk (-1) 0 2 (-2) (-4) 1 4 (-4) (-4) 2 3 (-4) (-2) 1 2 (-3)) []))) (BT.nd 995 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-3) 5 (-6) 2 (-1) 2 (-3)) (Q.mk 1 1 (-2) 2 4 1 (-4) 4 4 1 (-3) 2 2 1 (-2) 1) [])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1] (Q.mk 3 (-2) 2 (-2) 4 (-3) 4 (-4) 4 (-4) 5 (-4) 2 (-2) 2 (-1)) (Q.mk (-1) 2 (-2) 2 (-4) 5 (-4) 4 (-4) 4 (-3) 4 (-2) 2 (-2) 3) [])))) (BT.nd 998 (BT.nd 997 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1] (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-4) 5 (-4) 2 (-2) 3 (-3)) (Q.mk 1 1 0 (-2) 4 1 0 (-4) 4 0 1 (-4) 2 0 1 (-3)) [])) (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-2) 4 2 (-1) (-3) 8 0 0 (-3) 8 0 0 (-1) 3) (Q.mk 1 0 (-2) 4 2 (-1) (-3) 8 0 0 (-3) 8 0 0 (-1) 3) []))) (BT.nd 999 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-2) 4 2 (-1) (-3) 8 2 (-1) (-2) 6 2 (-1) (-1) 3) (Q.mk 1 (-2) 2 0 2 (-4) 5 (-2) 0 (-3) 5 (-2) 0 (-1) 2 (-1)) [])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-2) 4 2 0 (-3) 6 4 (-1) (-3) 6 2 (-1) (-1) 3) (Q.mk (-3) 2 0 0 (-6) 5 (-1) 0 (-6) 5 (-2) 2 (-2) 2 (-1) 1) []))))) (BT.nd 1004 (BT.nd 1002 (BT.nd 1001 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1] (Q.mk 1 0 (-1) 2 2 0 (-3) 6 4 (-1) (-3) 6 2 0 (-2) 3) (Q.mk 3 (-1) 0 0 6 (-1) (-1) 0 6 (-1) 0 (-2) 2 0 0 (-1)) [])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-3) (-1) 4 6 (-3) 0 2 4 (-2) 0 1) (Q.mk 1 (-1) 2 (-2) 2 (-2) 5 (-6) 0 (-1) 5 (-6) 0 0 2 (-3)) []))) (BT.nd 1003 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-3) (-1) 4 6 (-3) (-2) 6 2 (-1) (-1) 3) (Q.mk 1 1 (-2) 2 2 2 (-5) 6 0 3 (-5) 6 0 1 (-2) 3) [])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-2) (-3) 6 4 (-1) (-3) 6 2 (-1) (-1) 3) (Q.mk 3 (-2) 1 0 6 (-5) 3 0 6 (-5) 2 2 2 (-2) 1 1) [])))) (BT.nd 1006 (BT.nd 1005 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 4 (-1) (-2) 4 4 (-1) (-3) 6 2 0 (-2) 3) (Q.mk (-1) 2 (-1) 0 (-4) 5 (-2) 0 (-4) 5 (-1) (-2) (-2) 2 0 (-1)) [])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 8 (-3) (-1) 2 4 (-2) 0 1) (Q.mk (-1) 2 (-1) 0 (-2) 5 (-3) 0 (-2) 5 (-4) 2 0 2 (-2) 1) []))) (BT.nd 1007 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-1) (-3) 4 6 (-1) (-2) 2 2 0 (-1) 1) (Q.mk 1 (-1) 0 2 2 (-2) (-1) 6 4 (-3) (-1) 6 2 (-1) (-1) 3) [])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-2) (-1) 2 6 (-1) (-2) 2 4 (-1) (-1) 1) (Q.mk (-1) 1 1 (-2) (-2) 2 3 (-6) (-2) 3 2 (-6) 0 1 1 (-3)) [])))))) (BT.nd 1016 (BT.nd 1012 (BT.nd 1010 (BT.nd 1009 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 0 (-2) 2 6 (-1) (-3) 4 4 0 (-3) 4 2 0 (-1) 1) (Q.mk (-1) 0 0 2 (-2) (-1) 1 4 (-4) 0 1 4 (-2) 0 1 1) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] (Q.mk 3 (-1) (-1) 2 6 (-1) (-3) 4 4 0 (-3) 4 2 0 (-2) 3) (Q.mk 1 (-1) 2 (-2) 2 (-3) 5 (-4) 4 (-4) 5 (-4) 2 (-2) 2 (-1)) []))) (BT.nd 1011 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 8 (-3) 0 0 8 (-3) (-1) 2 4 (-2) 0 1) (Q.mk 3 (-1) 0 0 8 (-3) 0 0 8 (-3) (-1) 2 4 (-2) 0 1) [])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 8 (-3) (-1) 2 4 (-1) (-1) 1) (Q.mk 1 1 (-1) 0 2 3 (-3) 0 2 3 (-2) (-2) 0 2 (-1) (-1)) [])))) (BT.nd 1014 (BT.nd 1013 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 0 (-1) 0 6 (-1) (-1) 0 6 (-1) (-2) 2 2 0 (-1) 1) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 (-4) 3 (-3) 6 (-2) 1 (-1) 3) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-1) (-1) 0 6 (-1) (-2) 2 4 (-1) (-1) 1) (Q.mk 1 0 1 (-2) 2 0 3 (-6) 4 (-1) 3 (-6) 2 (-1) 2 (-3)) []))) (BT.nd 1015 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 0 (-1) 0 6 (-1) (-1) 0 4 0 (-1) 0 2 0 0 (-1)) (Q.mk (-1) 0 1 0 (-2) (-1) 3 0 (-4) 0 3 0 (-2) 0 2 (-1)) [])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] (Q.mk 3 (-1) 0 0 6 (-1) (-1) 0 6 (-1) 0 (-2) 2 0 0 (-1)) (Q.mk 1 0 (-1) 2 2 0 (-3) 6 4 (-1) (-3) 6 2 0 (-2) 3) []))))) (BT.nd 1020 (BT.nd 1018 (BT.nd 1017 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] (Q.mk 5 (-2) 0 0 8 (-3) 0 0 8 (-4) 1 0 4 (-2) 0 1) (Q.mk (-3) 2 0 0 (-8) 5 0 0 (-8) 4 1 0 (-4) 2 0 1) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 8 (-3) 0 0 8 (-4) 1 0 4 (-2) 1 (-1)) (Q.mk 3 (-1) 0 0 8 (-3) 0 0 8 (-4) 1 0 4 (-2) 1 (-1)) []))) (BT.nd 1019 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 1 (-2) 6 (-3) 3 (-4) 6 (-3) 2 (-2) 2 (-1) 1 (-1)) (Q.mk 1 (-1) 0 2 2 (-2) (-1) 6 0 (-1) (-1) 6 0 (-1) 0 3) [])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 1 (-2) 6 (-2) 1 (-2) 6 (-3) 2 (-2) 4 (-2) 1 (-1)) (Q.mk (-1) 1 1 (-2) (-2) 2 3 (-6) (-2) 1 4 (-6) (-2) 1 2 (-3)) [])))) (BT.nd 1022 (BT.nd 1021 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 8 (-3) 1 (-2) 4 (-2) 1 (-1)) (Q.mk 1 1 (-1) 0 2 3 (-3) 0 2 3 (-4) 2 2 1 (-2) 1) [])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 1 (-2) 6 (-2) 1 (-2) 6 (-1) 0 (-2) 2 0 0 (-1)) (Q.mk (-1) 1 (-1) 2 (-2) 2 (-3) 6 (-2) 3 (-4) 6 (-2) 2 (-2) 3) []))) (BT.nd 1023 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1] (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 6 (-1) 0 (-2) 4 (-1) 0 (-1)) (Q.mk 1 0 1 (-2) 2 0 3 (-6) 2 1 2 (-6) 2 0 1 (-3)) [])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 2 (-4) 2 (-1) 5 (-8) 2 (-1) 4 (-6) 0 0 2 (-3)) (Q.mk 1 (-2) 2 0 2 (-4) 3 2 0 (-3) 3 2 0 (-2) 2 1) [])))))))
def ch32 : BT :=
  (BT.nd 1040 (BT.nd 1032 (BT.nd 1028 (BT.nd 1026 (BT.nd 1025 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 2 (-4) 2 0 3 (-6) 2 (-1) 4 (-6) 2 (-1) 2 (-3)) (Q.mk (-3) 2 0 0 (-6) 4 1 (-2) (-6) 3 2 (-2) (-4) 2 1 (-1)) [])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 2 0 3 (-6) 4 (-1) 3 (-6) 2 (-1) 2 (-3)) (Q.mk 3 (-1) 0 0 6 (-1) (-1) 0 6 (-1) (-2) 2 4 (-1) (-1) 1) []))) (BT.nd 1027 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] (Q.mk 3 (-1) 1 (-2) 6 (-3) 3 (-4) 4 (-2) 3 (-4) 2 (-1) 2 (-3)) (Q.mk 1 (-1) 2 (-2) 2 (-3) 5 (-4) 0 (-2) 5 (-4) 0 (-1) 3 (-3)) [])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 (-1) 3 (-6) 2 (-1) 2 (-3)) (Q.mk (-1) 2 (-1) 0 (-4) 5 (-2) 0 (-4) 5 (-3) 2 (-2) 3 (-2) 1) [])))) (BT.nd 1030 (BT.nd 1029 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1] (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 (-1) 3 (-6) 2 0 1 (-3)) (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 1 (-1) (-2) 2 1 (-1) (-1)) [])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1] (Q.mk 3 (-1) 1 (-2) 6 (-1) 1 (-4) 4 0 1 (-4) 2 0 0 (-1)) (Q.mk 1 (-1) 0 2 2 (-3) 1 4 4 (-4) 1 4 2 (-2) 0 3) []))) (BT.nd 1031 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1] (Q.mk 3 (-1) 1 (-2) 4 (-1) 2 (-4) 4 0 1 (-4) 2 0 1 (-3)) (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 4 1 (-4) (-2) 2 1 (-3)) [])) (BT.lf (Ent.mk [3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-2) 4 0 1 (-4) 8 0 0 (-3) 8 0 0 (-2) 5) (Q.mk 1 0 2 (-4) 0 1 4 (-8) 0 0 5 (-8) 0 0 2 (-3)) []))))) (BT.nd 1036 (BT.nd 1034 (BT.nd 1033 (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-2) 4 0 1 (-4) 8 0 2 (-5) 8 0 1 (-2) 3) (Q.mk 1 0 (-2) 4 0 1 (-4) 8 0 2 (-5) 8 0 1 (-2) 3) [])) (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-2) 4 2 1 (-5) 8 2 1 (-4) 6 0 1 (-2) 3) (Q.mk 1 (-2) 2 0 2 (-4) 3 2 4 (-5) 3 2 2 (-2) 1 1) []))) (BT.nd 1035 (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2] (Q.mk 1 0 (-2) 4 2 0 (-3) 6 2 1 (-4) 6 2 0 (-2) 3) (Q.mk (-3) 2 0 0 (-6) 4 1 (-2) (-6) 5 0 (-2) (-2) 2 0 (-1)) [])) (BT.lf (Ent.mk [2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 4 (-5) 4 0 2 (-2) 1) (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 4 (-5) 4 0 2 (-2) 1) [])))) (BT.nd 1038 (BT.nd 1037 (BT.lf (Ent.mk [1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 2 (-5) 6 0 3 (-5) 6 0 1 (-2) 3) (Q.mk 3 (-1) (-1) 2 6 (-3) (-1) 4 6 (-3) (-2) 6 2 (-1) (-1) 3) [])) (BT.lf (Ent.mk [3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 3 (-5) 6 0 2 (-3) 3) (Q.mk 1 1 0 (-2) 0 3 0 (-4) 0 3 1 (-6) 0 1 1 (-3)) []))) (BT.nd 1039 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-3) 4 2 2 (-5) 6 2 1 (-4) 6 0 1 (-2) 3) (Q.mk (-3) 1 1 0 (-6) 2 1 2 (-6) 1 2 2 (-2) 0 1 1) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 2 (-5) 6 2 1 (-4) 6 2 0 (-2) 3) (Q.mk 3 (-2) 1 0 6 (-4) 3 (-2) 6 (-5) 4 (-2) 2 (-2) 2 (-1)) [])))))) (BT.nd 1048 (BT.nd 1044 (BT.nd 1042 (BT.nd 1041 (BT.lf (Ent.mk [1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 3 (-5) 4 2 3 (-4) 2 0 2 (-2) 1) (Q.mk 3 (-2) 1 0 6 (-4) 1 2 8 (-5) 1 2 4 (-2) 0 1) [])) (BT.lf (Ent.mk [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 2 2 (-3) 2 2 3 (-4) 2 2 1 (-2) 1) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) (-2) 5 (-2) (-2) 0 2 (-1) (-1)) []))) (BT.nd 1043 (BT.lf (Ent.mk [0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] (Q.mk 3 0 (-2) 2 4 1 (-4) 4 4 1 (-3) 2 2 0 (-1) 1) (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 1 (-1) 6 (-2) 1 (-1) 3) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 4 1 (-4) 4 4 1 (-3) 2 2 1 (-2) 1) (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-3) 5 (-6) 2 (-1) 2 (-3)) [])))) (BT.nd 1046 (BT.nd 1045 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] (Q.mk 3 0 (-2) 2 4 1 (-4) 4 4 0 (-3) 4 2 0 (-2) 3) (Q.mk (-1) 0 2 (-2) (-4) 1 4 (-4) (-4) 0 5 (-4) (-2) 0 2 (-1)) [])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] (Q.mk 1 1 (-2) 2 4 1 (-4) 4 4 1 (-5) 6 2 0 (-2) 3) (Q.mk 1 1 (-2) 2 4 1 (-4) 4 4 1 (-5) 6 2 0 (-2) 3) []))) (BT.nd 1047 (BT.lf (Ent.mk [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 2 (-2) 0 2 3 (-3) 0 2 3 (-4) 2 0 2 (-2) 1) (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-8) 5 (-1) 2 (-4) 2 0 1) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 2 3 (-3) 0 2 3 (-4) 2 2 1 (-2) 1) (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 8 (-3) 1 (-2) 4 (-2) 1 (-1)) []))))) (BT.nd 1052 (BT.nd 1050 (BT.nd 1049 (BT.lf (Ent.mk [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] (Q.mk 3 0 (-1) 0 6 0 (-3) 2 4 1 (-3) 2 2 0 (-1) 1) (Q.mk 1 (-1) 0 2 2 (-3) 1 4 2 (-3) 0 6 0 (-1) 0 3) [])) (BT.lf (Ent.mk [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] (Q.mk 3 0 (-1) 0 4 1 (-2) 0 4 1 (-3) 2 2 1 (-2) 1) (Q.mk (-1) 1 1 (-2) (-4) 3 2 (-4) (-4) 3 3 (-6) (-2) 1 2 (-3)) []))) (BT.nd 1051 (BT.lf (Ent.mk [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 2 (-3) 0 2 1 (-2) 1) (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 2 (-3) 0 2 1 (-2) 1) [])) (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2] (Q.mk 3 0 (-1) 0 4 1 (-2) 0 4 1 (-1) (-2) 2 0 0 (-1)) (Q.mk (-1) 1 (-1) 2 (-4) 3 (-2) 4 (-4) 3 (-3) 6 (-2) 2 (-2) 3) [])))) (BT.nd 1054 (BT.nd 1053 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2] (Q.mk 1 1 (-1) 0 4 1 (-2) 0 4 1 (-1) (-2) 2 1 (-1) (-1)) (Q.mk 1 0 1 (-2) 4 (-1) 2 (-4) 4 (-1) 3 (-6) 2 0 1 (-3)) [])) (BT.lf (Ent.mk [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] (Q.mk 1 2 (-2) 0 0 5 (-4) 0 0 4 (-3) 0 0 2 (-2) 1) (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-4) 5 0 0 (-2) 2 1) []))) (BT.nd 1055 (BT.lf (Ent.mk [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] (Q.mk 1 2 (-2) 0 2 3 (-3) 0 0 4 (-3) 0 0 2 (-1) (-1)) (Q.mk (-3) 2 0 0 (-6) 3 1 0 (-8) 4 1 0 (-4) 2 1 (-1)) [])) (BT.lf (Ent.mk [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 3 (-3) 0 2 3 (-2) (-2) 0 2 (-1) (-1)) (Q.mk 3 (-1) 0 0 6 (-2) (-1) 2 8 (-3) (-1) 2 4 (-1) (-1) 1) [])))))))
def ch33 : BT :=
  (BT.nd 1063 (BT.nd 1059 (BT.nd 1057 (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 0 (-2) 0 3 0 (-4) 0 3 (-1) (-2) 0 2 (-1) (-1)) (Q.mk 1 (-1) 2 (-2) 0 (-1) 4 (-4) 0 (-1) 5 (-6) 0 (-1) 3 (-3)) [])) (BT.nd 1058 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 2 3 (-2) (-2) 0 2 (-1) (-1)) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-3) 2 (-2) 5 (-4) 2 (-2) 3 (-2) 1) [])) (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2] (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 2 3 (-2) (-2) 2 1 (-1) (-1)) (Q.mk 1 1 (-1) 0 2 2 (-1) (-2) 2 3 (-2) (-2) 2 1 (-1) (-1)) [])))) (BT.nd 1061 (BT.nd 1060 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2] (Q.mk 1 1 0 (-2) 4 1 0 (-4) 4 1 (-1) (-2) 2 0 0 (-1)) (Q.mk 1 (-1) 0 2 4 (-3) 0 4 4 (-3) (-1) 6 2 (-2) 0 3) [])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2] (Q.mk 1 1 0 (-2) 2 2 (-1) (-2) 4 1 (-1) (-2) 2 1 (-1) (-1)) (Q.mk (-1) 1 1 (-2) (-2) 3 1 (-4) (-2) 3 2 (-6) (-2) 2 1 (-3)) []))) (BT.nd 1062 (BT.lf (Ent.mk [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 2 (-4) 0 1 4 (-8) 0 0 5 (-8) 0 0 2 (-3)) (Q.mk 1 0 (-2) 4 0 1 (-4) 8 0 0 (-3) 8 0 0 (-2) 5) [])) (BT.lf (Ent.mk [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 2 (-4) 0 1 4 (-8) 0 1 3 (-6) 0 1 1 (-3)) (Q.mk 1 (-2) 2 0 0 (-3) 4 0 0 (-3) 5 (-2) 0 (-2) 3 (-1)) []))))) (BT.nd 1066 (BT.nd 1064 (BT.lf (Ent.mk [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 2 (-4) 2 0 3 (-6) 2 1 2 (-6) 0 1 1 (-3)) (Q.mk (-3) 2 0 0 (-6) 4 (-1) 2 (-6) 5 (-2) 2 (-4) 3 (-1) 1) [])) (BT.nd 1065 (BT.lf (Ent.mk [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3] (Q.mk 1 0 1 (-2) 2 0 3 (-6) 2 1 2 (-6) 2 0 1 (-3)) (Q.mk 3 (-1) 0 0 6 (-2) 1 (-2) 6 (-1) 0 (-2) 4 (-1) 0 (-1)) [])) (BT.lf (Ent.mk [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 0 3 0 (-4) 0 3 1 (-6) 0 1 1 (-3)) (Q.mk 1 1 (-2) 2 0 3 (-4) 4 0 3 (-5) 6 0 2 (-3) 3) [])))) (BT.nd 1068 (BT.nd 1067 (BT.lf (Ent.mk [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 2 2 1 (-6) 2 1 2 (-6) 0 1 1 (-3)) (Q.mk 3 (-2) 1 0 6 (-4) 1 2 6 (-5) 2 2 4 (-3) 1 1) [])) (BT.lf (Ent.mk [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 2 1 1 (-4) 2 1 2 (-6) 2 0 1 (-3)) (Q.mk (-1) 2 (-1) 0 (-2) 4 (-1) (-2) (-4) 5 (-1) (-2) (-2) 3 (-1) (-1)) []))) (BT.nd 1069 (BT.lf (Ent.mk [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] (Q.mk 3 0 0 (-2) 4 1 0 (-4) 4 0 1 (-4) 2 0 0 (-1)) (Q.mk (-1) 0 0 2 (-4) 1 0 4 (-4) 0 1 4 (-2) 0 0 3) [])) (BT.lf (Ent.mk [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] (Q.mk 1 1 0 (-2) 4 1 0 (-4) 4 0 1 (-4) 2 0 1 (-3)) (Q.mk 1 (-1) 2 (-2) 4 (-3) 4 (-4) 4 (-4) 5 (-4) 2 (-2) 3 (-3)) []))))))
def tabT : BT := (BT.nd 544 (BT.nd 256 (BT.nd 128 (BT.nd 64 (BT.nd 32 ch0 ch1) (BT.nd 96 ch2 ch3)) (BT.nd 192 (BT.nd 160 ch4 ch5) (BT.nd 224 ch6 ch7))) (BT.nd 384 (BT.nd 320 (BT.nd 288 ch8 ch9) (BT.nd 352 ch10 ch11)) (BT.nd 448 (BT.nd 416 ch12 ch13) (BT.nd 480 ch14 (BT.nd 512 ch15 ch16))))) (BT.nd 800 (BT.nd 672 (BT.nd 608 (BT.nd 576 ch17 ch18) (BT.nd 640 ch19 ch20)) (BT.nd 736 (BT.nd 704 ch21 ch22) (BT.nd 768 ch23 ch24))) (BT.nd 928 (BT.nd 864 (BT.nd 832 ch25 ch26) (BT.nd 896 ch27 ch28)) (BT.nd 992 (BT.nd 960 ch29 ch30) (BT.nd 1024 ch31 (BT.nd 1056 ch32 ch33))))))

def ent (k : ℕ) : Ent := tabT.get k
def nf (k : ℕ) : List (Fin 4) := (ent k).word
def lev (k : ℕ) : ℕ := (nf k).length
def matT (k : ℕ) : Q := (ent k).mat
def invT (k : ℕ) : Q := (ent k).inv
def succ (i : Fin 4) (k : ℕ) : ℕ := (ent k).sc.getD i.val 0

theorem mat_ok : ∀ k < 1070, matT k = ((nf k).map gen).prod := by decide +kernel
theorem ρ_nf (k : ℕ) (hk : k < 1070) : ρ (π (nf k)) = matT k := by
  rw [ρ_word]; exact (mat_ok k hk).symm
theorem tab_ok : ∀ k < 837, ∀ i : Fin 4, succ i k < 1070 ∧ lev (succ i k) ≤ lev k + 1 := by
  decide +kernel
theorem lev_lt : ∀ k < 1070, lev k ≤ 11 → k < 837 := by decide +kernel
theorem lev_le : ∀ k < 1070, lev k ≤ 12 := by decide +kernel

/-! ## Braid moves in `W` -/

theorem st (x r r' y : List (Fin 4)) (h : π r = π r') : π (x ++ r ++ y) = π (x ++ r' ++ y) := by
  simp only [cs.wordProd_append, h]
theorem Rd (i : Fin 4) : π [i, i] = π [] := by
  simp only [CoxeterSystem.wordProd, List.map, List.prod_cons, List.prod_nil, mul_one]
  exact cs.simple_mul_simple_self i
theorem Rd0 : π [0, 0] = π [] := Rd 0
theorem Rd1 : π [1, 1] = π [] := Rd 1
theorem Rd2 : π [2, 2] = π [] := Rd 2
theorem Rd3 : π [3, 3] = π [] := Rd 3

theorem B01 : π [0, 1, 0, 1] = π [1, 0, 1, 0] := by
  have h := cs.wordProd_braidWord_eq 0 1
  rwa [show CoxeterSystem.braidWord MX 0 1 = [0, 1, 0, 1] by decide,
    show CoxeterSystem.braidWord MX 1 0 = [1, 0, 1, 0] by decide] at h

theorem B02 : π [0, 2] = π [2, 0] := by
  have h := cs.wordProd_braidWord_eq 0 2
  rwa [show CoxeterSystem.braidWord MX 0 2 = [0, 2] by decide,
    show CoxeterSystem.braidWord MX 2 0 = [2, 0] by decide] at h

theorem B03 : π [0, 3] = π [3, 0] := by
  have h := cs.wordProd_braidWord_eq 0 3
  rwa [show CoxeterSystem.braidWord MX 0 3 = [0, 3] by decide,
    show CoxeterSystem.braidWord MX 3 0 = [3, 0] by decide] at h

theorem B12 : π [2, 1, 2] = π [1, 2, 1] := by
  have h := cs.wordProd_braidWord_eq 1 2
  rwa [show CoxeterSystem.braidWord MX 1 2 = [2, 1, 2] by decide,
    show CoxeterSystem.braidWord MX 2 1 = [1, 2, 1] by decide] at h

theorem B13 : π [1, 3] = π [3, 1] := by
  have h := cs.wordProd_braidWord_eq 1 3
  rwa [show CoxeterSystem.braidWord MX 1 3 = [1, 3] by decide,
    show CoxeterSystem.braidWord MX 3 1 = [3, 1] by decide] at h

theorem B23 : π [2, 3, 2, 3] = π [3, 2, 3, 2] := by
  have h := cs.wordProd_braidWord_eq 2 3
  rwa [show CoxeterSystem.braidWord MX 2 3 = [2, 3, 2, 3] by decide,
    show CoxeterSystem.braidWord MX 3 2 = [3, 2, 3, 2] by decide] at h


/-! ## Every element of length ≤ 12 is the product of its normal form -/

def Qc (k : ℕ) : Prop := ∀ i : Fin 4, π (i :: nf k) = π (nf (succ i k))
theorem rsplit {P : ℕ → Prop} {a m b : ℕ} (h1 : ∀ k, a ≤ k → k < m → P k)
    (h2 : ∀ k, m ≤ k → k < b → P k) : ∀ k, a ≤ k → k < b → P k :=
  fun k ha hb => if h : k < m then h1 k ha h else h2 k (by omega) hb
theorem rone {P : ℕ → Prop} {a : ℕ} (h : P a) : ∀ k, a ≤ k → k < a + 1 → P k := fun k ha hb => by
  obtain rfl : k = a := by omega
  exact h

theorem cl0 : Qc 0 := by
  intro i; fin_cases i
  · show π [0] = π [0]
    rfl
  · show π [1] = π [1]
    rfl
  · show π [2] = π [2]
    rfl
  · show π [3] = π [3]
    rfl

theorem cl1 : Qc 1 := by
  intro i; fin_cases i
  · show π [0, 0] = π []
    exact (st [] [0, 0] [] [] Rd0)
  · show π [1, 0] = π [1, 0]
    rfl
  · show π [2, 0] = π [2, 0]
    rfl
  · show π [3, 0] = π [3, 0]
    rfl

theorem cl2 : Qc 2 := by
  intro i; fin_cases i
  · show π [0, 1] = π [0, 1]
    rfl
  · show π [1, 1] = π []
    exact (st [] [1, 1] [] [] Rd1)
  · show π [2, 1] = π [2, 1]
    rfl
  · show π [3, 1] = π [3, 1]
    rfl

theorem cl3 : Qc 3 := by
  intro i; fin_cases i
  · show π [0, 2] = π [2, 0]
    exact (st [] [0, 2] [2, 0] [] B02)
  · show π [1, 2] = π [1, 2]
    rfl
  · show π [2, 2] = π []
    exact (st [] [2, 2] [] [] Rd2)
  · show π [3, 2] = π [3, 2]
    rfl

theorem cl4 : Qc 4 := by
  intro i; fin_cases i
  · show π [0, 3] = π [3, 0]
    exact (st [] [0, 3] [3, 0] [] B03)
  · show π [1, 3] = π [3, 1]
    exact (st [] [1, 3] [3, 1] [] B13)
  · show π [2, 3] = π [2, 3]
    rfl
  · show π [3, 3] = π []
    exact (st [] [3, 3] [] [] Rd3)

theorem cl5 : Qc 5 := by
  intro i; fin_cases i
  · show π [0, 1, 0] = π [0, 1, 0]
    rfl
  · show π [1, 1, 0] = π [0]
    exact (st [] [1, 1] [] [0] Rd1)
  · show π [2, 1, 0] = π [2, 1, 0]
    rfl
  · show π [3, 1, 0] = π [3, 1, 0]
    rfl

theorem cl6 : Qc 6 := by
  intro i; fin_cases i
  · show π [0, 2, 0] = π [2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [0] B02) (st [2] [0, 0] [] [] Rd0))
  · show π [1, 2, 0] = π [1, 2, 0]
    rfl
  · show π [2, 2, 0] = π [0]
    exact (st [] [2, 2] [] [0] Rd2)
  · show π [3, 2, 0] = π [3, 2, 0]
    rfl

theorem cl7 : Qc 7 := by
  intro i; fin_cases i
  · show π [0, 3, 0] = π [3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0] B03) (st [3] [0, 0] [] [] Rd0))
  · show π [1, 3, 0] = π [3, 1, 0]
    exact (st [] [1, 3] [3, 1] [0] B13)
  · show π [2, 3, 0] = π [2, 3, 0]
    rfl
  · show π [3, 3, 0] = π [0]
    exact (st [] [3, 3] [] [0] Rd3)

theorem cl8 : Qc 8 := by
  intro i; fin_cases i
  · show π [0, 0, 1] = π [1]
    exact (st [] [0, 0] [] [1] Rd0)
  · show π [1, 0, 1] = π [1, 0, 1]
    rfl
  · show π [2, 0, 1] = π [2, 0, 1]
    rfl
  · show π [3, 0, 1] = π [3, 0, 1]
    rfl

theorem cl9 : Qc 9 := by
  intro i; fin_cases i
  · show π [0, 2, 1] = π [2, 0, 1]
    exact (st [] [0, 2] [2, 0] [1] B02)
  · show π [1, 2, 1] = π [1, 2, 1]
    rfl
  · show π [2, 2, 1] = π [1]
    exact (st [] [2, 2] [] [1] Rd2)
  · show π [3, 2, 1] = π [3, 2, 1]
    rfl

theorem cl10 : Qc 10 := by
  intro i; fin_cases i
  · show π [0, 3, 1] = π [3, 0, 1]
    exact (st [] [0, 3] [3, 0] [1] B03)
  · show π [1, 3, 1] = π [3]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1] B13) (st [3] [1, 1] [] [] Rd1))
  · show π [2, 3, 1] = π [2, 3, 1]
    rfl
  · show π [3, 3, 1] = π [1]
    exact (st [] [3, 3] [] [1] Rd3)

theorem cl11 : Qc 11 := by
  intro i; fin_cases i
  · show π [0, 1, 2] = π [0, 1, 2]
    rfl
  · show π [1, 1, 2] = π [2]
    exact (st [] [1, 1] [] [2] Rd1)
  · show π [2, 1, 2] = π [1, 2, 1]
    exact (st [] [2, 1, 2] [1, 2, 1] [] B12)
  · show π [3, 1, 2] = π [3, 1, 2]
    rfl

theorem cl12 : Qc 12 := by
  intro i; fin_cases i
  · show π [0, 3, 2] = π [3, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2] B03) (st [3] [0, 2] [2, 0] [] B02))
  · show π [1, 3, 2] = π [3, 1, 2]
    exact (st [] [1, 3] [3, 1] [2] B13)
  · show π [2, 3, 2] = π [2, 3, 2]
    rfl
  · show π [3, 3, 2] = π [2]
    exact (st [] [3, 3] [] [2] Rd3)

theorem cl13 : Qc 13 := by
  intro i; fin_cases i
  · show π [0, 2, 3] = π [2, 3, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3] B02) (st [2] [0, 3] [3, 0] [] B03))
  · show π [1, 2, 3] = π [1, 2, 3]
    rfl
  · show π [2, 2, 3] = π [3]
    exact (st [] [2, 2] [] [3] Rd2)
  · show π [3, 2, 3] = π [3, 2, 3]
    rfl

theorem cl14 : Qc 14 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 0] = π [1, 0]
    exact (st [] [0, 0] [] [1, 0] Rd0)
  · show π [1, 0, 1, 0] = π [1, 0, 1, 0]
    rfl
  · show π [2, 0, 1, 0] = π [2, 0, 1, 0]
    rfl
  · show π [3, 0, 1, 0] = π [3, 0, 1, 0]
    rfl

theorem cl15 : Qc 15 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0] = π [2, 0, 1, 0]
    exact (st [] [0, 2] [2, 0] [1, 0] B02)
  · show π [1, 2, 1, 0] = π [1, 2, 1, 0]
    rfl
  · show π [2, 2, 1, 0] = π [1, 0]
    exact (st [] [2, 2] [] [1, 0] Rd2)
  · show π [3, 2, 1, 0] = π [3, 2, 1, 0]
    rfl

theorem cl16 : Qc 16 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0] = π [3, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 0] B03)
  · show π [1, 3, 1, 0] = π [3, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0] B13) (st [3] [1, 1] [] [0] Rd1))
  · show π [2, 3, 1, 0] = π [2, 3, 1, 0]
    rfl
  · show π [3, 3, 1, 0] = π [1, 0]
    exact (st [] [3, 3] [] [1, 0] Rd3)

theorem cl17 : Qc 17 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 0] = π [0, 1, 2, 0]
    rfl
  · show π [1, 1, 2, 0] = π [2, 0]
    exact (st [] [1, 1] [] [2, 0] Rd1)
  · show π [2, 1, 2, 0] = π [1, 2, 1, 0]
    exact (st [] [2, 1, 2] [1, 2, 1] [0] B12)
  · show π [3, 1, 2, 0] = π [3, 1, 2, 0]
    rfl

theorem cl18 : Qc 18 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 0] = π [3, 2]
    exact (Eq.trans (st [0, 3] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 2] B03) (st [3] [0, 0] [] [2] Rd0)))
  · show π [1, 3, 2, 0] = π [3, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [2, 0] B13)
  · show π [2, 3, 2, 0] = π [2, 3, 2, 0]
    rfl
  · show π [3, 3, 2, 0] = π [2, 0]
    exact (st [] [3, 3] [] [2, 0] Rd3)

theorem cl19 : Qc 19 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0] = π [2, 3]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0] B03) (st [2, 3] [0, 0] [] [] Rd0)))
  · show π [1, 2, 3, 0] = π [1, 2, 3, 0]
    rfl
  · show π [2, 2, 3, 0] = π [3, 0]
    exact (st [] [2, 2] [] [3, 0] Rd2)
  · show π [3, 2, 3, 0] = π [3, 2, 3, 0]
    rfl

theorem cl20 : Qc 20 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1] = π [1, 0, 1, 0]
    exact (st [] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)
  · show π [1, 1, 0, 1] = π [0, 1]
    exact (st [] [1, 1] [] [0, 1] Rd1)
  · show π [2, 1, 0, 1] = π [2, 1, 0, 1]
    rfl
  · show π [3, 1, 0, 1] = π [3, 1, 0, 1]
    rfl

theorem cl21 : Qc 21 := by
  intro i; fin_cases i
  · show π [0, 2, 0, 1] = π [2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [0, 1] B02) (st [2] [0, 0] [] [1] Rd0))
  · show π [1, 2, 0, 1] = π [1, 2, 0, 1]
    rfl
  · show π [2, 2, 0, 1] = π [0, 1]
    exact (st [] [2, 2] [] [0, 1] Rd2)
  · show π [3, 2, 0, 1] = π [3, 2, 0, 1]
    rfl

theorem cl22 : Qc 22 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1] = π [3, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1] B03) (st [3] [0, 0] [] [1] Rd0))
  · show π [1, 3, 0, 1] = π [3, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [0, 1] B13)
  · show π [2, 3, 0, 1] = π [2, 3, 0, 1]
    rfl
  · show π [3, 3, 0, 1] = π [0, 1]
    exact (st [] [3, 3] [] [0, 1] Rd3)

theorem cl23 : Qc 23 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 1] = π [0, 1, 2, 1]
    rfl
  · show π [1, 1, 2, 1] = π [2, 1]
    exact (st [] [1, 1] [] [2, 1] Rd1)
  · show π [2, 1, 2, 1] = π [1, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [1] B12) (st [1, 2] [1, 1] [] [] Rd1))
  · show π [3, 1, 2, 1] = π [3, 1, 2, 1]
    rfl

theorem cl24 : Qc 24 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1] = π [3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1] B03) (st [3] [0, 2] [2, 0] [1] B02))
  · show π [1, 3, 2, 1] = π [3, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [2, 1] B13)
  · show π [2, 3, 2, 1] = π [2, 3, 2, 1]
    rfl
  · show π [3, 3, 2, 1] = π [2, 1]
    exact (st [] [3, 3] [] [2, 1] Rd3)

theorem cl25 : Qc 25 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1] = π [2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1] B02) (st [2] [0, 3] [3, 0] [1] B03))
  · show π [1, 2, 3, 1] = π [1, 2, 3, 1]
    rfl
  · show π [2, 2, 3, 1] = π [3, 1]
    exact (st [] [2, 2] [] [3, 1] Rd2)
  · show π [3, 2, 3, 1] = π [3, 2, 3, 1]
    rfl

theorem cl26 : Qc 26 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2] = π [1, 2]
    exact (st [] [0, 0] [] [1, 2] Rd0)
  · show π [1, 0, 1, 2] = π [1, 0, 1, 2]
    rfl
  · show π [2, 0, 1, 2] = π [0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2] B02.symm) (st [0] [2, 1, 2] [1, 2, 1] [] B12))
  · show π [3, 0, 1, 2] = π [3, 0, 1, 2]
    rfl

theorem cl27 : Qc 27 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2] = π [3, 0, 1, 2]
    exact (st [] [0, 3] [3, 0] [1, 2] B03)
  · show π [1, 3, 1, 2] = π [3, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2] B13) (st [3] [1, 1] [] [2] Rd1))
  · show π [2, 3, 1, 2] = π [2, 3, 1, 2]
    rfl
  · show π [3, 3, 1, 2] = π [1, 2]
    exact (st [] [3, 3] [] [1, 2] Rd3)

theorem cl28 : Qc 28 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2] = π [2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2] B03) (st [2, 3] [0, 2] [2, 0] [] B02)))
  · show π [1, 2, 3, 2] = π [1, 2, 3, 2]
    rfl
  · show π [2, 2, 3, 2] = π [3, 2]
    exact (st [] [2, 2] [] [3, 2] Rd2)
  · show π [3, 2, 3, 2] = π [3, 2, 3, 2]
    rfl

theorem cl29 : Qc 29 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3] = π [0, 1, 2, 3]
    rfl
  · show π [1, 1, 2, 3] = π [2, 3]
    exact (st [] [1, 1] [] [2, 3] Rd1)
  · show π [2, 1, 2, 3] = π [1, 2, 3, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3] B12) (st [1, 2] [1, 3] [3, 1] [] B13))
  · show π [3, 1, 2, 3] = π [3, 1, 2, 3]
    rfl

theorem cl30 : Qc 30 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3] = π [3, 2, 3, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3] B02) (st [3, 2] [0, 3] [3, 0] [] B03)))
  · show π [1, 3, 2, 3] = π [3, 1, 2, 3]
    exact (st [] [1, 3] [3, 1] [2, 3] B13)
  · show π [2, 3, 2, 3] = π [3, 2, 3, 2]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [] B23)
  · show π [3, 3, 2, 3] = π [2, 3]
    exact (st [] [3, 3] [] [2, 3] Rd3)

theorem cl31 : Qc 31 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 0] = π [1, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [0] B01) (st [1, 0, 1] [0, 0] [] [] Rd0))
  · show π [1, 1, 0, 1, 0] = π [0, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 0] = π [2, 1, 0, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 0] = π [3, 1, 0, 1, 0]
    rfl

theorem cl32 : Qc 32 := by
  intro i; fin_cases i
  · show π [0, 2, 0, 1, 0] = π [2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [0, 1, 0] B02) (st [2] [0, 0] [] [1, 0] Rd0))
  · show π [1, 2, 0, 1, 0] = π [1, 2, 0, 1, 0]
    rfl
  · show π [2, 2, 0, 1, 0] = π [0, 1, 0]
    exact (st [] [2, 2] [] [0, 1, 0] Rd2)
  · show π [3, 2, 0, 1, 0] = π [3, 2, 0, 1, 0]
    rfl

theorem cl33 : Qc 33 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 0] = π [3, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 0] B03) (st [3] [0, 0] [] [1, 0] Rd0))
  · show π [1, 3, 0, 1, 0] = π [3, 1, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 0] B13)
  · show π [2, 3, 0, 1, 0] = π [2, 3, 0, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 0] = π [0, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 0] Rd3)

theorem cl34 : Qc 34 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 1, 0] = π [0, 1, 2, 1, 0]
    rfl
  · show π [1, 1, 2, 1, 0] = π [2, 1, 0]
    exact (st [] [1, 1] [] [2, 1, 0] Rd1)
  · show π [2, 1, 2, 1, 0] = π [1, 2, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [1, 0] B12) (st [1, 2] [1, 1] [] [0] Rd1))
  · show π [3, 1, 2, 1, 0] = π [3, 1, 2, 1, 0]
    rfl

theorem cl35 : Qc 35 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0] = π [3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0] B03) (st [3] [0, 2] [2, 0] [1, 0] B02))
  · show π [1, 3, 2, 1, 0] = π [3, 1, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 1, 0] B13)
  · show π [2, 3, 2, 1, 0] = π [2, 3, 2, 1, 0]
    rfl
  · show π [3, 3, 2, 1, 0] = π [2, 1, 0]
    exact (st [] [3, 3] [] [2, 1, 0] Rd3)

theorem cl36 : Qc 36 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0] = π [2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 0] B03))
  · show π [1, 2, 3, 1, 0] = π [1, 2, 3, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 0] = π [3, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 0] = π [3, 2, 3, 1, 0]
    rfl

theorem cl37 : Qc 37 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 0] = π [1, 2, 0]
    exact (st [] [0, 0] [] [1, 2, 0] Rd0)
  · show π [1, 0, 1, 2, 0] = π [1, 0, 1, 2, 0]
    rfl
  · show π [2, 0, 1, 2, 0] = π [0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 0] B02.symm) (st [0] [2, 1, 2] [1, 2, 1] [0] B12))
  · show π [3, 0, 1, 2, 0] = π [3, 0, 1, 2, 0]
    rfl

theorem cl38 : Qc 38 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 0] = π [3, 0, 1, 2, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 0] B03)
  · show π [1, 3, 1, 2, 0] = π [3, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 0] B13) (st [3] [1, 1] [] [2, 0] Rd1))
  · show π [2, 3, 1, 2, 0] = π [2, 3, 1, 2, 0]
    rfl
  · show π [3, 3, 1, 2, 0] = π [1, 2, 0]
    exact (st [] [3, 3] [] [1, 2, 0] Rd3)

theorem cl39 : Qc 39 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 0] = π [2, 3, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 0] B02) (Eq.trans (st [2, 0, 3] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [0, 2] B03) (st [2, 3] [0, 0] [] [2] Rd0))))
  · show π [1, 2, 3, 2, 0] = π [1, 2, 3, 2, 0]
    rfl
  · show π [2, 2, 3, 2, 0] = π [3, 2, 0]
    exact (st [] [2, 2] [] [3, 2, 0] Rd2)
  · show π [3, 2, 3, 2, 0] = π [3, 2, 3, 2, 0]
    rfl

theorem cl40 : Qc 40 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0] = π [0, 1, 2, 3, 0]
    rfl
  · show π [1, 1, 2, 3, 0] = π [2, 3, 0]
    exact (st [] [1, 1] [] [2, 3, 0] Rd1)
  · show π [2, 1, 2, 3, 0] = π [1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0] B12) (st [1, 2] [1, 3] [3, 1] [0] B13))
  · show π [3, 1, 2, 3, 0] = π [3, 1, 2, 3, 0]
    rfl

theorem cl41 : Qc 41 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0] = π [3, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0] B03) (st [3, 2, 3] [0, 0] [] [] Rd0))))
  · show π [1, 3, 2, 3, 0] = π [3, 1, 2, 3, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0] B13)
  · show π [2, 3, 2, 3, 0] = π [3, 2, 3, 2, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0] B23)
  · show π [3, 3, 2, 3, 0] = π [2, 3, 0]
    exact (st [] [3, 3] [] [2, 3, 0] Rd3)

theorem cl42 : Qc 42 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1] = π [2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1] B02) (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))
  · show π [1, 2, 1, 0, 1] = π [1, 2, 1, 0, 1]
    rfl
  · show π [2, 2, 1, 0, 1] = π [1, 0, 1]
    exact (st [] [2, 2] [] [1, 0, 1] Rd2)
  · show π [3, 2, 1, 0, 1] = π [3, 2, 1, 0, 1]
    rfl

theorem cl43 : Qc 43 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1] = π [3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1] B03) (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))
  · show π [1, 3, 1, 0, 1] = π [3, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1] B13) (st [3] [1, 1] [] [0, 1] Rd1))
  · show π [2, 3, 1, 0, 1] = π [2, 3, 1, 0, 1]
    rfl
  · show π [3, 3, 1, 0, 1] = π [1, 0, 1]
    exact (st [] [3, 3] [] [1, 0, 1] Rd3)

theorem cl44 : Qc 44 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 0, 1] = π [0, 1, 2, 0, 1]
    rfl
  · show π [1, 1, 2, 0, 1] = π [2, 0, 1]
    exact (st [] [1, 1] [] [2, 0, 1] Rd1)
  · show π [2, 1, 2, 0, 1] = π [1, 2, 1, 0, 1]
    exact (st [] [2, 1, 2] [1, 2, 1] [0, 1] B12)
  · show π [3, 1, 2, 0, 1] = π [3, 1, 2, 0, 1]
    rfl

theorem cl45 : Qc 45 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 0, 1] = π [3, 2, 1]
    exact (Eq.trans (st [0, 3] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 2, 1] B03) (st [3] [0, 0] [] [2, 1] Rd0)))
  · show π [1, 3, 2, 0, 1] = π [3, 1, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 0, 1] B13)
  · show π [2, 3, 2, 0, 1] = π [2, 3, 2, 0, 1]
    rfl
  · show π [3, 3, 2, 0, 1] = π [2, 0, 1]
    exact (st [] [3, 3] [] [2, 0, 1] Rd3)

theorem cl46 : Qc 46 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1] = π [2, 3, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1] B03) (st [2, 3] [0, 0] [] [1] Rd0)))
  · show π [1, 2, 3, 0, 1] = π [1, 2, 3, 0, 1]
    rfl
  · show π [2, 2, 3, 0, 1] = π [3, 0, 1]
    exact (st [] [2, 2] [] [3, 0, 1] Rd2)
  · show π [3, 2, 3, 0, 1] = π [3, 2, 3, 0, 1]
    rfl

theorem cl47 : Qc 47 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 1] = π [1, 2, 1]
    exact (st [] [0, 0] [] [1, 2, 1] Rd0)
  · show π [1, 0, 1, 2, 1] = π [1, 0, 1, 2, 1]
    rfl
  · show π [2, 0, 1, 2, 1] = π [0, 1, 2]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [1] B12) (st [0, 1, 2] [1, 1] [] [] Rd1)))
  · show π [3, 0, 1, 2, 1] = π [3, 0, 1, 2, 1]
    rfl

theorem cl48 : Qc 48 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 1] = π [3, 0, 1, 2, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 1] B03)
  · show π [1, 3, 1, 2, 1] = π [3, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 1] B13) (st [3] [1, 1] [] [2, 1] Rd1))
  · show π [2, 3, 1, 2, 1] = π [2, 3, 1, 2, 1]
    rfl
  · show π [3, 3, 1, 2, 1] = π [1, 2, 1]
    exact (st [] [3, 3] [] [1, 2, 1] Rd3)

theorem cl49 : Qc 49 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1] = π [2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1] B03) (st [2, 3] [0, 2] [2, 0] [1] B02)))
  · show π [1, 2, 3, 2, 1] = π [1, 2, 3, 2, 1]
    rfl
  · show π [2, 2, 3, 2, 1] = π [3, 2, 1]
    exact (st [] [2, 2] [] [3, 2, 1] Rd2)
  · show π [3, 2, 3, 2, 1] = π [3, 2, 3, 2, 1]
    rfl

theorem cl50 : Qc 50 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1] = π [0, 1, 2, 3, 1]
    rfl
  · show π [1, 1, 2, 3, 1] = π [2, 3, 1]
    exact (st [] [1, 1] [] [2, 3, 1] Rd1)
  · show π [2, 1, 2, 3, 1] = π [1, 2, 3]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1] B13) (st [1, 2, 3] [1, 1] [] [] Rd1)))
  · show π [3, 1, 2, 3, 1] = π [3, 1, 2, 3, 1]
    rfl

theorem cl51 : Qc 51 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1] = π [3, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1] B02) (st [3, 2] [0, 3] [3, 0] [1] B03)))
  · show π [1, 3, 2, 3, 1] = π [3, 1, 2, 3, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1] B13)
  · show π [2, 3, 2, 3, 1] = π [3, 2, 3, 2, 1]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1] B23)
  · show π [3, 3, 2, 3, 1] = π [2, 3, 1]
    exact (st [] [3, 3] [] [2, 3, 1] Rd3)

theorem cl52 : Qc 52 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2] = π [1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [1, 0, 1] [0, 2] [2, 0] [] B02))
  · show π [1, 1, 0, 1, 2] = π [0, 1, 2]
    exact (st [] [1, 1] [] [0, 1, 2] Rd1)
  · show π [2, 1, 0, 1, 2] = π [2, 1, 0, 1, 2]
    rfl
  · show π [3, 1, 0, 1, 2] = π [3, 1, 0, 1, 2]
    rfl

theorem cl53 : Qc 53 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2] = π [3, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2] B03) (st [3] [0, 0] [] [1, 2] Rd0))
  · show π [1, 3, 0, 1, 2] = π [3, 1, 0, 1, 2]
    exact (st [] [1, 3] [3, 1] [0, 1, 2] B13)
  · show π [2, 3, 0, 1, 2] = π [2, 3, 0, 1, 2]
    rfl
  · show π [3, 3, 0, 1, 2] = π [0, 1, 2]
    exact (st [] [3, 3] [] [0, 1, 2] Rd3)

theorem cl54 : Qc 54 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2] = π [2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2] B02) (st [2] [0, 3] [3, 0] [1, 2] B03))
  · show π [1, 2, 3, 1, 2] = π [1, 2, 3, 1, 2]
    rfl
  · show π [2, 2, 3, 1, 2] = π [3, 1, 2]
    exact (st [] [2, 2] [] [3, 1, 2] Rd2)
  · show π [3, 2, 3, 1, 2] = π [3, 2, 3, 1, 2]
    rfl

theorem cl55 : Qc 55 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2] = π [0, 1, 2, 3, 2]
    rfl
  · show π [1, 1, 2, 3, 2] = π [2, 3, 2]
    exact (st [] [1, 1] [] [2, 3, 2] Rd1)
  · show π [2, 1, 2, 3, 2] = π [1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2] B12) (st [1, 2] [1, 3] [3, 1] [2] B13))
  · show π [3, 1, 2, 3, 2] = π [3, 1, 2, 3, 2]
    rfl

theorem cl56 : Qc 56 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2] = π [3, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2] B03) (st [3, 2, 3] [0, 2] [2, 0] [] B02))))
  · show π [1, 3, 2, 3, 2] = π [3, 1, 2, 3, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 2] B13)
  · show π [2, 3, 2, 3, 2] = π [3, 2, 3]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2] B23) (st [3, 2, 3] [2, 2] [] [] Rd2))
  · show π [3, 3, 2, 3, 2] = π [2, 3, 2]
    exact (st [] [3, 3] [] [2, 3, 2] Rd3)

theorem cl57 : Qc 57 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3] = π [1, 2, 3]
    exact (st [] [0, 0] [] [1, 2, 3] Rd0)
  · show π [1, 0, 1, 2, 3] = π [1, 0, 1, 2, 3]
    rfl
  · show π [2, 0, 1, 2, 3] = π [0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3] B12) (st [0, 1, 2] [1, 3] [3, 1] [] B13)))
  · show π [3, 0, 1, 2, 3] = π [3, 0, 1, 2, 3]
    rfl

theorem cl58 : Qc 58 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3] = π [3, 0, 1, 2, 3]
    exact (st [] [0, 3] [3, 0] [1, 2, 3] B03)
  · show π [1, 3, 1, 2, 3] = π [3, 2, 3]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3] B13) (st [3] [1, 1] [] [2, 3] Rd1))
  · show π [2, 3, 1, 2, 3] = π [2, 3, 1, 2, 3]
    rfl
  · show π [3, 3, 1, 2, 3] = π [1, 2, 3]
    exact (st [] [3, 3] [] [1, 2, 3] Rd3)

theorem cl59 : Qc 59 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 0] = π [2, 1, 0, 1]
    exact (Eq.trans (st [0, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 2] [2, 0] [0, 1, 0, 1] B02) (st [2] [0, 0] [] [1, 0, 1] Rd0)))
  · show π [1, 2, 1, 0, 1, 0] = π [1, 2, 1, 0, 1, 0]
    rfl
  · show π [2, 2, 1, 0, 1, 0] = π [1, 0, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 0] = π [3, 2, 1, 0, 1, 0]
    rfl

theorem cl60 : Qc 60 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 0] = π [3, 1, 0, 1]
    exact (Eq.trans (st [0, 3] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 0, 1] B03) (st [3] [0, 0] [] [1, 0, 1] Rd0)))
  · show π [1, 3, 1, 0, 1, 0] = π [3, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 0] = π [2, 3, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 0] = π [1, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 0] Rd3)

theorem cl61 : Qc 61 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 0, 1, 0] = π [0, 1, 2, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 0, 1, 0] = π [2, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 0, 1, 0] = π [1, 2, 1, 0, 1, 0]
    exact (st [] [2, 1, 2] [1, 2, 1] [0, 1, 0] B12)
  · show π [3, 1, 2, 0, 1, 0] = π [3, 1, 2, 0, 1, 0]
    rfl

theorem cl62 : Qc 62 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 0, 1, 0] = π [3, 2, 1, 0]
    exact (Eq.trans (st [0, 3] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 2, 1, 0] B03) (st [3] [0, 0] [] [2, 1, 0] Rd0)))
  · show π [1, 3, 2, 0, 1, 0] = π [3, 1, 2, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 0, 1, 0] B13)
  · show π [2, 3, 2, 0, 1, 0] = π [2, 3, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 2, 0, 1, 0] = π [2, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 0, 1, 0] Rd3)

theorem cl63 : Qc 63 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 0] = π [2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 0] = π [1, 2, 3, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 0] = π [3, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 0] = π [3, 2, 3, 0, 1, 0]
    rfl

theorem cl64 : Qc 64 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 1, 0] = π [1, 2, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 1, 0] = π [1, 0, 1, 2, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 1, 0] = π [0, 1, 2, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [1, 0] B12) (st [0, 1, 2] [1, 1] [] [0] Rd1)))
  · show π [3, 0, 1, 2, 1, 0] = π [3, 0, 1, 2, 1, 0]
    rfl

theorem cl65 : Qc 65 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 1, 0] = π [3, 0, 1, 2, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 1, 0] B03)
  · show π [1, 3, 1, 2, 1, 0] = π [3, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 1, 0] B13) (st [3] [1, 1] [] [2, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 1, 0] = π [2, 3, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 1, 0] = π [1, 2, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 1, 0] Rd3)

theorem cl66 : Qc 66 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0] = π [2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0] B03) (st [2, 3] [0, 2] [2, 0] [1, 0] B02)))
  · show π [1, 2, 3, 2, 1, 0] = π [1, 2, 3, 2, 1, 0]
    rfl
  · show π [2, 2, 3, 2, 1, 0] = π [3, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 2, 1, 0] = π [3, 2, 3, 2, 1, 0]
    rfl

theorem cl67 : Qc 67 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0] = π [0, 1, 2, 3, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 0] = π [2, 3, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 0] = π [1, 2, 3, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0] B13) (st [1, 2, 3] [1, 1] [] [0] Rd1)))
  · show π [3, 1, 2, 3, 1, 0] = π [3, 1, 2, 3, 1, 0]
    rfl

theorem cl68 : Qc 68 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0] = π [3, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 0] = π [3, 1, 2, 3, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0] B13)
  · show π [2, 3, 2, 3, 1, 0] = π [3, 2, 3, 2, 1, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0] B23)
  · show π [3, 3, 2, 3, 1, 0] = π [2, 3, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 0] Rd3)

theorem cl69 : Qc 69 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 0] = π [1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [0] B02) (st [1, 0, 1, 2] [0, 0] [] [] Rd0)))
  · show π [1, 1, 0, 1, 2, 0] = π [0, 1, 2, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 0] = π [2, 1, 0, 1, 2, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 0] = π [3, 1, 0, 1, 2, 0]
    rfl

theorem cl70 : Qc 70 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 0] = π [3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 0] B03) (st [3] [0, 0] [] [1, 2, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 0] = π [3, 1, 0, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 0] B13)
  · show π [2, 3, 0, 1, 2, 0] = π [2, 3, 0, 1, 2, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 0] = π [0, 1, 2, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 0] Rd3)

theorem cl71 : Qc 71 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 0] = π [2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 0] B03))
  · show π [1, 2, 3, 1, 2, 0] = π [1, 2, 3, 1, 2, 0]
    rfl
  · show π [2, 2, 3, 1, 2, 0] = π [3, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 0] = π [3, 2, 3, 1, 2, 0]
    rfl

theorem cl72 : Qc 72 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 0] = π [0, 1, 2, 3, 2, 0]
    rfl
  · show π [1, 1, 2, 3, 2, 0] = π [2, 3, 2, 0]
    exact (st [] [1, 1] [] [2, 3, 2, 0] Rd1)
  · show π [2, 1, 2, 3, 2, 0] = π [1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 0] B12) (st [1, 2] [1, 3] [3, 1] [2, 0] B13))
  · show π [3, 1, 2, 3, 2, 0] = π [3, 1, 2, 3, 2, 0]
    rfl

theorem cl73 : Qc 73 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 0] = π [3, 2, 3, 2]
    exact (Eq.trans (st [0, 3, 2, 3] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 2] B03) (st [3, 2, 3] [0, 0] [] [2] Rd0)))))
  · show π [1, 3, 2, 3, 2, 0] = π [3, 1, 2, 3, 2, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 0] B13)
  · show π [2, 3, 2, 3, 2, 0] = π [3, 2, 3, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0] B23) (st [3, 2, 3] [2, 2] [] [0] Rd2))
  · show π [3, 3, 2, 3, 2, 0] = π [2, 3, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 2, 0] Rd3)

theorem cl74 : Qc 74 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0] = π [1, 2, 3, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 0] = π [1, 0, 1, 2, 3, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [0] B13)))
  · show π [3, 0, 1, 2, 3, 0] = π [3, 0, 1, 2, 3, 0]
    rfl

theorem cl75 : Qc 75 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0] = π [3, 0, 1, 2, 3, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0] B03)
  · show π [1, 3, 1, 2, 3, 0] = π [3, 2, 3, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0] B13) (st [3] [1, 1] [] [2, 3, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 0] = π [2, 3, 1, 2, 3, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 0] = π [1, 2, 3, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 0] Rd3)

theorem cl76 : Qc 76 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 1, 0, 1] = π [0, 1, 2, 1, 0, 1]
    rfl
  · show π [1, 1, 2, 1, 0, 1] = π [2, 1, 0, 1]
    exact (st [] [1, 1] [] [2, 1, 0, 1] Rd1)
  · show π [2, 1, 2, 1, 0, 1] = π [1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [1, 0, 1] B12) (st [1, 2] [1, 1] [] [0, 1] Rd1))
  · show π [3, 1, 2, 1, 0, 1] = π [3, 1, 2, 1, 0, 1]
    rfl

theorem cl77 : Qc 77 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1] = π [3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1] B02) (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))
  · show π [1, 3, 2, 1, 0, 1] = π [3, 1, 2, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 1, 0, 1] B13)
  · show π [2, 3, 2, 1, 0, 1] = π [2, 3, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1] = π [2, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1] Rd3)

theorem cl78 : Qc 78 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1] = π [2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1] B03) (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))
  · show π [1, 2, 3, 1, 0, 1] = π [1, 2, 3, 1, 0, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1] = π [3, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1] = π [3, 2, 3, 1, 0, 1]
    rfl

theorem cl79 : Qc 79 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 0, 1] = π [1, 2, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 0, 1] = π [1, 0, 1, 2, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 0, 1] = π [0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 0, 1] B02.symm) (st [0] [2, 1, 2] [1, 2, 1] [0, 1] B12))
  · show π [3, 0, 1, 2, 0, 1] = π [3, 0, 1, 2, 0, 1]
    rfl

theorem cl80 : Qc 80 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 0, 1] = π [3, 0, 1, 2, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 0, 1] B03)
  · show π [1, 3, 1, 2, 0, 1] = π [3, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 0, 1] B13) (st [3] [1, 1] [] [2, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 0, 1] = π [2, 3, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 0, 1] = π [1, 2, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 0, 1] Rd3)

theorem cl81 : Qc 81 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 0, 1] = π [2, 3, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 0, 1] B02) (Eq.trans (st [2, 0, 3] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [0, 2, 1] B03) (st [2, 3] [0, 0] [] [2, 1] Rd0))))
  · show π [1, 2, 3, 2, 0, 1] = π [1, 2, 3, 2, 0, 1]
    rfl
  · show π [2, 2, 3, 2, 0, 1] = π [3, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 2, 0, 1] = π [3, 2, 3, 2, 0, 1]
    rfl

theorem cl82 : Qc 82 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1] = π [0, 1, 2, 3, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1] = π [2, 3, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1] = π [1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1] B13))
  · show π [3, 1, 2, 3, 0, 1] = π [3, 1, 2, 3, 0, 1]
    rfl

theorem cl83 : Qc 83 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1] = π [3, 2, 3, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1] B03) (st [3, 2, 3] [0, 0] [] [1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1] = π [3, 1, 2, 3, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1] B13)
  · show π [2, 3, 2, 3, 0, 1] = π [3, 2, 3, 2, 0, 1]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1] B23)
  · show π [3, 3, 2, 3, 0, 1] = π [2, 3, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1] Rd3)

theorem cl84 : Qc 84 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 1] = π [1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01) (st [1, 0, 1] [0, 2] [2, 0] [1] B02))
  · show π [1, 1, 0, 1, 2, 1] = π [0, 1, 2, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 1] = π [2, 1, 0, 1, 2, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 1]
    rfl

theorem cl85 : Qc 85 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 1] = π [3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 1] B03) (st [3] [0, 0] [] [1, 2, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 1] B13)
  · show π [2, 3, 0, 1, 2, 1] = π [2, 3, 0, 1, 2, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 1] = π [0, 1, 2, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 1] Rd3)

theorem cl86 : Qc 86 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 1] = π [2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 1] B03))
  · show π [1, 2, 3, 1, 2, 1] = π [1, 2, 3, 1, 2, 1]
    rfl
  · show π [2, 2, 3, 1, 2, 1] = π [3, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 1] = π [3, 2, 3, 1, 2, 1]
    rfl

theorem cl87 : Qc 87 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1] = π [0, 1, 2, 3, 2, 1]
    rfl
  · show π [1, 1, 2, 3, 2, 1] = π [2, 3, 2, 1]
    exact (st [] [1, 1] [] [2, 3, 2, 1] Rd1)
  · show π [2, 1, 2, 3, 2, 1] = π [1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1] B12) (st [1, 2] [1, 3] [3, 1] [2, 1] B13))
  · show π [3, 1, 2, 3, 2, 1] = π [3, 1, 2, 3, 2, 1]
    rfl

theorem cl88 : Qc 88 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1] = π [3, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1] B03) (st [3, 2, 3] [0, 2] [2, 0] [1] B02))))
  · show π [1, 3, 2, 3, 2, 1] = π [3, 1, 2, 3, 2, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1] B13)
  · show π [2, 3, 2, 3, 2, 1] = π [3, 2, 3, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1] B23) (st [3, 2, 3] [2, 2] [] [1] Rd2))
  · show π [3, 3, 2, 3, 2, 1] = π [2, 3, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 2, 1] Rd3)

theorem cl89 : Qc 89 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1] = π [1, 2, 3, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 1] = π [1, 0, 1, 2, 3, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 1] = π [0, 1, 2, 3]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1] B13) (st [0, 1, 2, 3] [1, 1] [] [] Rd1))))
  · show π [3, 0, 1, 2, 3, 1] = π [3, 0, 1, 2, 3, 1]
    rfl

theorem cl90 : Qc 90 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1] = π [3, 0, 1, 2, 3, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1] B03)
  · show π [1, 3, 1, 2, 3, 1] = π [3, 2, 3, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1] B13) (st [3] [1, 1] [] [2, 3, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 1] = π [2, 3, 1, 2, 3, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 1] = π [1, 2, 3, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 1] Rd3)

theorem cl91 : Qc 91 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2] = π [2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [2, 1, 0, 1] [0, 2] [2, 0] [] B02)))
  · show π [1, 2, 1, 0, 1, 2] = π [2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2] B02.symm) (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [] B12)))
  · show π [2, 2, 1, 0, 1, 2] = π [1, 0, 1, 2]
    exact (st [] [2, 2] [] [1, 0, 1, 2] Rd2)
  · show π [3, 2, 1, 0, 1, 2] = π [3, 2, 1, 0, 1, 2]
    rfl

theorem cl92 : Qc 92 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2] = π [3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [3, 1, 0, 1] [0, 2] [2, 0] [] B02)))
  · show π [1, 3, 1, 0, 1, 2] = π [3, 0, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2] B13) (st [3] [1, 1] [] [0, 1, 2] Rd1))
  · show π [2, 3, 1, 0, 1, 2] = π [2, 3, 1, 0, 1, 2]
    rfl
  · show π [3, 3, 1, 0, 1, 2] = π [1, 0, 1, 2]
    exact (st [] [3, 3] [] [1, 0, 1, 2] Rd3)

theorem cl93 : Qc 93 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2] = π [2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2] B03) (st [2, 3] [0, 0] [] [1, 2] Rd0)))
  · show π [1, 2, 3, 0, 1, 2] = π [1, 2, 3, 0, 1, 2]
    rfl
  · show π [2, 2, 3, 0, 1, 2] = π [3, 0, 1, 2]
    exact (st [] [2, 2] [] [3, 0, 1, 2] Rd2)
  · show π [3, 2, 3, 0, 1, 2] = π [3, 2, 3, 0, 1, 2]
    rfl

theorem cl94 : Qc 94 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 2] = π [0, 1, 2, 3, 1, 2]
    rfl
  · show π [1, 1, 2, 3, 1, 2] = π [2, 3, 1, 2]
    exact (st [] [1, 1] [] [2, 3, 1, 2] Rd1)
  · show π [2, 1, 2, 3, 1, 2] = π [1, 2, 3, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 2] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 2] B13) (st [1, 2, 3] [1, 1] [] [2] Rd1)))
  · show π [3, 1, 2, 3, 1, 2] = π [3, 1, 2, 3, 1, 2]
    rfl

theorem cl95 : Qc 95 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2] = π [3, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2] B02) (st [3, 2] [0, 3] [3, 0] [1, 2] B03)))
  · show π [1, 3, 2, 3, 1, 2] = π [3, 1, 2, 3, 1, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 2] B13)
  · show π [2, 3, 2, 3, 1, 2] = π [3, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2] B23) (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [] B12))
  · show π [3, 3, 2, 3, 1, 2] = π [2, 3, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 1, 2] Rd3)

theorem cl96 : Qc 96 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2] = π [1, 2, 3, 2]
    exact (st [] [0, 0] [] [1, 2, 3, 2] Rd0)
  · show π [1, 0, 1, 2, 3, 2] = π [1, 0, 1, 2, 3, 2]
    rfl
  · show π [2, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2] B12) (st [0, 1, 2] [1, 3] [3, 1] [2] B13)))
  · show π [3, 0, 1, 2, 3, 2] = π [3, 0, 1, 2, 3, 2]
    rfl

theorem cl97 : Qc 97 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2] = π [3, 0, 1, 2, 3, 2]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2] B03)
  · show π [1, 3, 1, 2, 3, 2] = π [3, 2, 3, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2] B13) (st [3] [1, 1] [] [2, 3, 2] Rd1))
  · show π [2, 3, 1, 2, 3, 2] = π [2, 3, 1, 2, 3, 2]
    rfl
  · show π [3, 3, 1, 2, 3, 2] = π [1, 2, 3, 2]
    exact (st [] [3, 3] [] [1, 2, 3, 2] Rd3)

theorem cl98 : Qc 98 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3] = π [1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3] B02) (st [1, 0, 1, 2] [0, 3] [3, 0] [] B03)))
  · show π [1, 1, 0, 1, 2, 3] = π [0, 1, 2, 3]
    exact (st [] [1, 1] [] [0, 1, 2, 3] Rd1)
  · show π [2, 1, 0, 1, 2, 3] = π [2, 1, 0, 1, 2, 3]
    rfl
  · show π [3, 1, 0, 1, 2, 3] = π [3, 1, 0, 1, 2, 3]
    rfl

theorem cl99 : Qc 99 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3] = π [3, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3] B03) (st [3] [0, 0] [] [1, 2, 3] Rd0))
  · show π [1, 3, 0, 1, 2, 3] = π [3, 1, 0, 1, 2, 3]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3] B13)
  · show π [2, 3, 0, 1, 2, 3] = π [2, 3, 0, 1, 2, 3]
    rfl
  · show π [3, 3, 0, 1, 2, 3] = π [0, 1, 2, 3]
    exact (st [] [3, 3] [] [0, 1, 2, 3] Rd3)

theorem cl100 : Qc 100 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3] = π [2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3] B02) (st [2] [0, 3] [3, 0] [1, 2, 3] B03))
  · show π [1, 2, 3, 1, 2, 3] = π [2, 3, 1, 2, 3, 2]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [] B23) (st [2] [1, 3] [3, 1] [2, 3, 2] B13))))
  · show π [2, 2, 3, 1, 2, 3] = π [3, 1, 2, 3]
    exact (st [] [2, 2] [] [3, 1, 2, 3] Rd2)
  · show π [3, 2, 3, 1, 2, 3] = π [3, 2, 3, 1, 2, 3]
    rfl

theorem cl101 : Qc 101 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 1, 0, 1, 0] = π [0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 1, 0, 1, 0] = π [2, 1, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 1, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 1, 0, 1, 0] = π [1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [1, 0, 1, 0] B12) (st [1, 2] [1, 1] [] [0, 1, 0] Rd1))
  · show π [3, 1, 2, 1, 0, 1, 0] = π [3, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl102 : Qc 102 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 0] = π [3, 2, 1, 0, 1]
    exact (Eq.trans (st [0, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [0, 3] [2, 0] [0, 2] [1, 0, 1] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 2, 1, 0, 1] B03) (st [3] [0, 0] [] [2, 1, 0, 1] Rd0))))
  · show π [1, 3, 2, 1, 0, 1, 0] = π [3, 1, 2, 1, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 1, 0, 1, 0] B13)
  · show π [2, 3, 2, 1, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 0] = π [2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 0] Rd3)

theorem cl103 : Qc 103 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 0] = π [2, 3, 1, 0, 1]
    exact (Eq.trans (st [0, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 0, 1] B03) (st [2, 3] [0, 0] [] [1, 0, 1] Rd0))))
  · show π [1, 2, 3, 1, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 0] = π [3, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 0]
    rfl

theorem cl104 : Qc 104 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 0, 1, 0] = π [1, 2, 0, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 0, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 0, 1, 0] = π [1, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 0, 1, 0] = π [0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 0, 1, 0] B02.symm) (st [0] [2, 1, 2] [1, 2, 1] [0, 1, 0] B12))
  · show π [3, 0, 1, 2, 0, 1, 0] = π [3, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl105 : Qc 105 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 0, 1, 0] = π [3, 0, 1, 2, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 0, 1, 0] B03)
  · show π [1, 3, 1, 2, 0, 1, 0] = π [3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 0, 1, 0] = π [2, 3, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 0, 1, 0] = π [1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 0, 1, 0] Rd3)

theorem cl106 : Qc 106 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 0, 1, 0] = π [2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 0, 1, 0] B02) (Eq.trans (st [2, 0, 3] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [0, 2, 1, 0] B03) (st [2, 3] [0, 0] [] [2, 1, 0] Rd0))))
  · show π [1, 2, 3, 2, 0, 1, 0] = π [1, 2, 3, 2, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 2, 0, 1, 0] = π [3, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 2, 0, 1, 0] = π [3, 2, 3, 2, 0, 1, 0]
    rfl

theorem cl107 : Qc 107 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 0] = π [2, 3, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 0]
    rfl

theorem cl108 : Qc 108 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 0] = π [3, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 0] = π [3, 2, 3, 2, 0, 1, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 0] B23)
  · show π [3, 3, 2, 3, 0, 1, 0] = π [2, 3, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 0] Rd3)

theorem cl109 : Qc 109 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 1, 0] = π [1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0] B01) (st [1, 0, 1] [0, 2] [2, 0] [1, 0] B02))
  · show π [1, 1, 0, 1, 2, 1, 0] = π [0, 1, 2, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 1, 0] = π [2, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 1, 0]
    rfl

theorem cl110 : Qc 110 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 1, 0] = π [3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 1, 0] = π [2, 3, 0, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 1, 0] = π [0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 1, 0] Rd3)

theorem cl111 : Qc 111 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 1, 0] = π [2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 1, 0] = π [1, 2, 3, 1, 2, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 2, 1, 0] = π [3, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 1, 0] = π [3, 2, 3, 1, 2, 1, 0]
    rfl

theorem cl112 : Qc 112 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0] = π [0, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0] = π [2, 3, 2, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0] = π [1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [2, 1, 0] B13))
  · show π [3, 1, 2, 3, 2, 1, 0] = π [3, 1, 2, 3, 2, 1, 0]
    rfl

theorem cl113 : Qc 113 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0] = π [3, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0] B03) (st [3, 2, 3] [0, 2] [2, 0] [1, 0] B02))))
  · show π [1, 3, 2, 3, 2, 1, 0] = π [3, 1, 2, 3, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0] B13)
  · show π [2, 3, 2, 3, 2, 1, 0] = π [3, 2, 3, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 0] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0] = π [2, 3, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0] Rd3)

theorem cl114 : Qc 114 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0] = π [1, 2, 3, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0] = π [1, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0] = π [0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [0] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0] = π [3, 0, 1, 2, 3, 1, 0]
    rfl

theorem cl115 : Qc 115 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0] = π [3, 0, 1, 2, 3, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 1, 0] = π [3, 2, 3, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0] = π [2, 3, 1, 2, 3, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0] = π [1, 2, 3, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0] Rd3)

theorem cl116 : Qc 116 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 0] = π [2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [0] B02) (st [2, 1, 0, 1, 2] [0, 0] [] [] Rd0))))
  · show π [1, 2, 1, 0, 1, 2, 0] = π [2, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 0] B02.symm) (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [0] B12)))
  · show π [2, 2, 1, 0, 1, 2, 0] = π [1, 0, 1, 2, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 0] = π [3, 2, 1, 0, 1, 2, 0]
    rfl

theorem cl117 : Qc 117 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 0] = π [3, 1, 0, 1, 2]
    exact (Eq.trans (st [0, 3, 1, 0, 1] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [0, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 0, 1, 2] B03) (st [3] [0, 0] [] [1, 0, 1, 2] Rd0))))
  · show π [1, 3, 1, 0, 1, 2, 0] = π [3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 0] = π [2, 3, 1, 0, 1, 2, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 0] = π [1, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 0] Rd3)

theorem cl118 : Qc 118 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 0] = π [2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 0] = π [1, 2, 3, 0, 1, 2, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 0] = π [3, 0, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 0]
    rfl

theorem cl119 : Qc 119 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 2, 0] = π [0, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 2, 0] = π [2, 3, 1, 2, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 2, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 2, 0] = π [1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 2, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 2, 0] B13) (st [1, 2, 3] [1, 1] [] [2, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 2, 0] = π [3, 1, 2, 3, 1, 2, 0]
    rfl

theorem cl120 : Qc 120 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 0] = π [3, 1, 2, 3, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 2, 0] B13)
  · show π [2, 3, 2, 3, 1, 2, 0] = π [3, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 0] B23) (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [0] B12))
  · show π [3, 3, 2, 3, 1, 2, 0] = π [2, 3, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 0] Rd3)

theorem cl121 : Qc 121 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 0] = π [1, 2, 3, 2, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 0] = π [1, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 0] = π [0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [2, 0] B13)))
  · show π [3, 0, 1, 2, 3, 2, 0] = π [3, 0, 1, 2, 3, 2, 0]
    rfl

theorem cl122 : Qc 122 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 0] = π [3, 0, 1, 2, 3, 2, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 0] B03)
  · show π [1, 3, 1, 2, 3, 2, 0] = π [3, 2, 3, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 0] B13) (st [3] [1, 1] [] [2, 3, 2, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 0] = π [2, 3, 1, 2, 3, 2, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 0] = π [1, 2, 3, 2, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 0] Rd3)

theorem cl123 : Qc 123 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 0] = π [1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 0] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [] Rd0))))
  · show π [1, 1, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 0] = π [2, 1, 0, 1, 2, 3, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 0] = π [3, 1, 0, 1, 2, 3, 0]
    rfl

theorem cl124 : Qc 124 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0] = π [3, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0] = π [3, 1, 0, 1, 2, 3, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 0] = π [2, 3, 0, 1, 2, 3, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0] Rd3)

theorem cl125 : Qc 125 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0] = π [2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 0] = π [2, 3, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 0] B13))))
  · show π [2, 2, 3, 1, 2, 3, 0] = π [3, 1, 2, 3, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0] = π [3, 2, 3, 1, 2, 3, 0]
    rfl

theorem cl126 : Qc 126 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 1, 0, 1] = π [1, 2, 1, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 1, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 1, 0, 1] = π [1, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 1, 0, 1] = π [0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 1, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [1, 0, 1] B12) (st [0, 1, 2] [1, 1] [] [0, 1] Rd1)))
  · show π [3, 0, 1, 2, 1, 0, 1] = π [3, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl127 : Qc 127 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 1, 0, 1] = π [3, 0, 1, 2, 1, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 1, 0, 1] B03)
  · show π [1, 3, 1, 2, 1, 0, 1] = π [3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 1, 0, 1] B13) (st [3] [1, 1] [] [2, 1, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 1, 0, 1] = π [2, 3, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 1, 0, 1] = π [1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 1, 0, 1] Rd3)

theorem cl128 : Qc 128 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1] = π [2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1] B02) (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))))
  · show π [1, 2, 3, 2, 1, 0, 1] = π [1, 2, 3, 2, 1, 0, 1]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1] = π [3, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1] = π [3, 2, 3, 2, 1, 0, 1]
    rfl

theorem cl129 : Qc 129 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1] = π [0, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1] = π [2, 3, 1, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1] = π [1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1] B13) (st [1, 2, 3] [1, 1] [] [0, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1] = π [3, 1, 2, 3, 1, 0, 1]
    rfl

theorem cl130 : Qc 130 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1] = π [3, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1] B03) (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))))
  · show π [1, 3, 2, 3, 1, 0, 1] = π [3, 1, 2, 3, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1] B13)
  · show π [2, 3, 2, 3, 1, 0, 1] = π [3, 2, 3, 2, 1, 0, 1]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1] B23)
  · show π [3, 3, 2, 3, 1, 0, 1] = π [2, 3, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1] Rd3)

theorem cl131 : Qc 131 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 0, 1] = π [1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 0, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [0, 1] B02) (st [1, 0, 1, 2] [0, 0] [] [1] Rd0)))
  · show π [1, 1, 0, 1, 2, 0, 1] = π [0, 1, 2, 0, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 0, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 0, 1] = π [2, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 0, 1]
    rfl

theorem cl132 : Qc 132 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 0, 1] = π [3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 0, 1] B03) (st [3] [0, 0] [] [1, 2, 0, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 0, 1] B13)
  · show π [2, 3, 0, 1, 2, 0, 1] = π [2, 3, 0, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 0, 1] = π [0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 0, 1] Rd3)

theorem cl133 : Qc 133 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 0, 1] = π [2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 0, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 0, 1] B03))
  · show π [1, 2, 3, 1, 2, 0, 1] = π [1, 2, 3, 1, 2, 0, 1]
    rfl
  · show π [2, 2, 3, 1, 2, 0, 1] = π [3, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 0, 1] = π [3, 2, 3, 1, 2, 0, 1]
    rfl

theorem cl134 : Qc 134 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 0, 1] = π [0, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 2, 0, 1] = π [2, 3, 2, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 2, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 2, 0, 1] = π [1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 0, 1] B12) (st [1, 2] [1, 3] [3, 1] [2, 0, 1] B13))
  · show π [3, 1, 2, 3, 2, 0, 1] = π [3, 1, 2, 3, 2, 0, 1]
    rfl

theorem cl135 : Qc 135 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 0, 1] = π [3, 2, 3, 2, 1]
    exact (Eq.trans (st [0, 3, 2, 3] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 2, 1] B03) (st [3, 2, 3] [0, 0] [] [2, 1] Rd0)))))
  · show π [1, 3, 2, 3, 2, 0, 1] = π [3, 1, 2, 3, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 0, 1] B13)
  · show π [2, 3, 2, 3, 2, 0, 1] = π [3, 2, 3, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1] B23) (st [3, 2, 3] [2, 2] [] [0, 1] Rd2))
  · show π [3, 3, 2, 3, 2, 0, 1] = π [2, 3, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 2, 0, 1] Rd3)

theorem cl136 : Qc 136 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1] = π [1, 2, 3, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1] = π [1, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 0, 1] = π [0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1] = π [3, 0, 1, 2, 3, 0, 1]
    rfl

theorem cl137 : Qc 137 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1] = π [3, 0, 1, 2, 3, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 0, 1] = π [3, 2, 3, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1] = π [2, 3, 1, 2, 3, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1] = π [1, 2, 3, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1] Rd3)

theorem cl138 : Qc 138 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 1] = π [2, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01) (st [2, 1, 0, 1] [0, 2] [2, 0] [1] B02)))
  · show π [1, 2, 1, 0, 1, 2, 1] = π [2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [1] B12) (st [2, 1, 0, 1, 2] [1, 1] [] [] Rd1))))
  · show π [2, 2, 1, 0, 1, 2, 1] = π [1, 0, 1, 2, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 1] = π [3, 2, 1, 0, 1, 2, 1]
    rfl

theorem cl139 : Qc 139 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01) (st [3, 1, 0, 1] [0, 2] [2, 0] [1] B02)))
  · show π [1, 3, 1, 0, 1, 2, 1] = π [3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 1] = π [2, 3, 1, 0, 1, 2, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 1] = π [1, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 1] Rd3)

theorem cl140 : Qc 140 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 1] = π [2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 1] = π [1, 2, 3, 0, 1, 2, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 1] = π [3, 0, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 1] = π [3, 2, 3, 0, 1, 2, 1]
    rfl

theorem cl141 : Qc 141 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 2, 1] = π [0, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 2, 1] = π [2, 3, 1, 2, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 2, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 2, 1] = π [1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 2, 1] B13) (st [1, 2, 3] [1, 1] [] [2, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 2, 1] = π [3, 1, 2, 3, 1, 2, 1]
    rfl

theorem cl142 : Qc 142 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 1] = π [3, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 1] = π [3, 1, 2, 3, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 2, 1] B13)
  · show π [2, 3, 2, 3, 1, 2, 1] = π [3, 2, 3, 1, 2]
    exact (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2] B23) (st [3, 2, 3] [2, 2] [] [1, 2] Rd2)))
  · show π [3, 3, 2, 3, 1, 2, 1] = π [2, 3, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 1] Rd3)

theorem cl143 : Qc 143 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1] = π [1, 2, 3, 2, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1] = π [1, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1] = π [0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [2, 1] B13)))
  · show π [3, 0, 1, 2, 3, 2, 1] = π [3, 0, 1, 2, 3, 2, 1]
    rfl

theorem cl144 : Qc 144 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1] = π [3, 0, 1, 2, 3, 2, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1] B03)
  · show π [1, 3, 1, 2, 3, 2, 1] = π [3, 2, 3, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1] B13) (st [3] [1, 1] [] [2, 3, 2, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1] = π [2, 3, 1, 2, 3, 2, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1] = π [1, 2, 3, 2, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1] Rd3)

theorem cl145 : Qc 145 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1] = π [1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1] B02) (st [1, 0, 1, 2] [0, 3] [3, 0] [1] B03)))
  · show π [1, 1, 0, 1, 2, 3, 1] = π [0, 1, 2, 3, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1] = π [2, 1, 0, 1, 2, 3, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1] = π [3, 1, 0, 1, 2, 3, 1]
    rfl

theorem cl146 : Qc 146 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1] = π [3, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1] = π [3, 1, 0, 1, 2, 3, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 1] = π [2, 3, 0, 1, 2, 3, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1] = π [0, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1] Rd3)

theorem cl147 : Qc 147 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1] = π [2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 1] = π [2, 3, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1] = π [3, 1, 2, 3, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1] = π [3, 2, 3, 1, 2, 3, 1]
    rfl

theorem cl148 : Qc 148 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2] = π [3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [] B02))))
  · show π [1, 3, 2, 1, 0, 1, 2] = π [3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2] B02.symm) (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [] B12))))
  · show π [2, 3, 2, 1, 0, 1, 2] = π [2, 3, 2, 1, 0, 1, 2]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2] = π [2, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2] Rd3)

theorem cl149 : Qc 149 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2] = π [2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [] B02))))
  · show π [1, 2, 3, 1, 0, 1, 2] = π [1, 2, 3, 1, 0, 1, 2]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2] = π [3, 1, 0, 1, 2]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2] = π [3, 2, 3, 1, 0, 1, 2]
    rfl

theorem cl150 : Qc 150 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2] = π [0, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2] = π [2, 3, 0, 1, 2]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2] = π [1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2] B13))
  · show π [3, 1, 2, 3, 0, 1, 2] = π [3, 1, 2, 3, 0, 1, 2]
    rfl

theorem cl151 : Qc 151 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2] = π [3, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2] B03) (st [3, 2, 3] [0, 0] [] [1, 2] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2] = π [3, 1, 2, 3, 0, 1, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2] B13)
  · show π [2, 3, 2, 3, 0, 1, 2] = π [3, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2] B02.symm) (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [] B12)))
  · show π [3, 3, 2, 3, 0, 1, 2] = π [2, 3, 0, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2] Rd3)

theorem cl152 : Qc 152 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 2] = π [1, 2, 3, 1, 2]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 2] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 2] = π [1, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 2] = π [0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 2] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 2] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 2] B13) (st [0, 1, 2, 3] [1, 1] [] [2] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 2] = π [3, 0, 1, 2, 3, 1, 2]
    rfl

theorem cl153 : Qc 153 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 2] = π [3, 0, 1, 2, 3, 1, 2]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 2] B03)
  · show π [1, 3, 1, 2, 3, 1, 2] = π [3, 2, 3, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 2] B13) (st [3] [1, 1] [] [2, 3, 1, 2] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 2] = π [2, 3, 1, 2, 3, 1, 2]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 2] = π [1, 2, 3, 1, 2]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 2] Rd3)

theorem cl154 : Qc 154 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 2] = π [1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 2] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [2] B03) (st [1, 0, 1, 2, 3] [0, 2] [2, 0] [] B02))))
  · show π [1, 1, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 2]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 2] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 2] = π [2, 1, 0, 1, 2, 3, 2]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 2] = π [3, 1, 0, 1, 2, 3, 2]
    rfl

theorem cl155 : Qc 155 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 2] = π [3, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 2] B03) (st [3] [0, 0] [] [1, 2, 3, 2] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 2] = π [3, 1, 0, 1, 2, 3, 2]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 2] B13)
  · show π [2, 3, 0, 1, 2, 3, 2] = π [2, 3, 0, 1, 2, 3, 2]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 2] Rd3)

theorem cl156 : Qc 156 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 2] = π [2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 2] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 2] B03))
  · show π [1, 2, 3, 1, 2, 3, 2] = π [2, 3, 1, 2, 3]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [] Rd2) (st [2] [1, 3] [3, 1] [2, 3] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 2] = π [3, 1, 2, 3, 2]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 2] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 2] = π [3, 2, 3, 1, 2, 3, 2]
    rfl

theorem cl157 : Qc 157 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3] = π [2, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3] B02) (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [] B03))))
  · show π [1, 2, 1, 0, 1, 2, 3] = π [2, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3] = π [1, 0, 1, 2, 3]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3] = π [3, 2, 1, 0, 1, 2, 3]
    rfl

theorem cl158 : Qc 158 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3] = π [3, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3] B02) (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [] B03))))
  · show π [1, 3, 1, 0, 1, 2, 3] = π [3, 0, 1, 2, 3]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3] B13) (st [3] [1, 1] [] [0, 1, 2, 3] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3] = π [2, 3, 1, 0, 1, 2, 3]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3] = π [1, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3] Rd3)

theorem cl159 : Qc 159 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3] = π [2, 3, 1, 2, 3]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3] B03) (st [2, 3] [0, 0] [] [1, 2, 3] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3] = π [1, 2, 3, 0, 1, 2, 3]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3] = π [3, 0, 1, 2, 3]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3] = π [3, 2, 3, 0, 1, 2, 3]
    rfl

theorem cl160 : Qc 160 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3] = π [3, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3] = π [3, 2, 3, 1, 2, 3, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [] B23) (st [3, 2] [1, 3] [3, 1] [2, 3, 2] B13)))))
  · show π [2, 3, 2, 3, 1, 2, 3] = π [3, 2, 3, 1, 2, 3, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3] = π [2, 3, 1, 2, 3]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3] Rd3)

theorem cl161 : Qc 161 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 1, 0, 1, 0] = π [1, 2, 1, 0, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 1, 0, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 1, 0, 1, 0] = π [1, 0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 1, 0, 1, 0] = π [0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 1, 0, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [1, 0, 1, 0] B12) (st [0, 1, 2] [1, 1] [] [0, 1, 0] Rd1)))
  · show π [3, 0, 1, 2, 1, 0, 1, 0] = π [3, 0, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl162 : Qc 162 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 1, 0, 1, 0] = π [3, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 1, 0, 1, 0] B03)
  · show π [1, 3, 1, 2, 1, 0, 1, 0] = π [3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 1, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 1, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 1, 0, 1, 0] = π [2, 3, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 1, 0, 1, 0] = π [1, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 1, 0, 1, 0] Rd3)

theorem cl163 : Qc 163 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 0] = π [2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [0, 2, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 0, 1, 0, 1] B02) (Eq.trans (st [2, 0, 3] [2, 0] [0, 2] [1, 0, 1] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [0, 2, 1, 0, 1] B03) (st [2, 3] [0, 0] [] [2, 1, 0, 1] Rd0)))))
  · show π [1, 2, 3, 2, 1, 0, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 0] = π [3, 2, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 0]
    rfl

theorem cl164 : Qc 164 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 0] = π [2, 3, 1, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 0] = π [1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 0] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 0]
    rfl

theorem cl165 : Qc 165 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 0] = π [3, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [0, 3, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 0, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 0, 1] Rd0)))))
  · show π [1, 3, 2, 3, 1, 0, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 0] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 0] = π [2, 3, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 0] Rd3)

theorem cl166 : Qc 166 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 0, 1, 0] = π [1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 0, 1, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [0, 1, 0] B02) (st [1, 0, 1, 2] [0, 0] [] [1, 0] Rd0)))
  · show π [1, 1, 0, 1, 2, 0, 1, 0] = π [0, 1, 2, 0, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 0, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 0, 1, 0] = π [2, 1, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl167 : Qc 167 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 0, 1, 0] = π [3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 0, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 0, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 0, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 0, 1, 0] = π [2, 3, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 0, 1, 0] = π [0, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 0, 1, 0] Rd3)

theorem cl168 : Qc 168 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 0, 1, 0] = π [2, 3, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 0, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 0, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 0, 1, 0] = π [1, 2, 3, 1, 2, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 2, 0, 1, 0] = π [3, 1, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 0, 1, 0] = π [3, 2, 3, 1, 2, 0, 1, 0]
    rfl

theorem cl169 : Qc 169 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 0, 1, 0] = π [0, 1, 2, 3, 2, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 2, 0, 1, 0] = π [2, 3, 2, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 2, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 2, 0, 1, 0] = π [1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 0, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [2, 0, 1, 0] B13))
  · show π [3, 1, 2, 3, 2, 0, 1, 0] = π [3, 1, 2, 3, 2, 0, 1, 0]
    rfl

theorem cl170 : Qc 170 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 0, 1, 0] = π [3, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [0, 3, 2, 3] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 2, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [2, 1, 0] Rd0)))))
  · show π [1, 3, 2, 3, 2, 0, 1, 0] = π [3, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 2, 0, 1, 0] = π [3, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 0] Rd2))
  · show π [3, 3, 2, 3, 2, 0, 1, 0] = π [2, 3, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 2, 0, 1, 0] Rd3)

theorem cl171 : Qc 171 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 0] = π [1, 2, 3, 0, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 0] = π [1, 0, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 0, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 0] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 0]
    rfl

theorem cl172 : Qc 172 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 0] = π [1, 2, 3, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 0] Rd3)

theorem cl173 : Qc 173 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 1, 0] = π [2, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 1, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0] B01) (st [2, 1, 0, 1] [0, 2] [2, 0] [1, 0] B02)))
  · show π [1, 2, 1, 0, 1, 2, 1, 0] = π [2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 1, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [1, 0] B12) (st [2, 1, 0, 1, 2] [1, 1] [] [0] Rd1))))
  · show π [2, 2, 1, 0, 1, 2, 1, 0] = π [1, 0, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 1, 0] = π [3, 2, 1, 0, 1, 2, 1, 0]
    rfl

theorem cl174 : Qc 174 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0] B01) (st [3, 1, 0, 1] [0, 2] [2, 0] [1, 0] B02)))
  · show π [1, 3, 1, 0, 1, 2, 1, 0] = π [3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 1, 0] = π [2, 3, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 1, 0] = π [1, 0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 1, 0] Rd3)

theorem cl175 : Qc 175 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 1, 0] = π [2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 1, 0] = π [1, 2, 3, 0, 1, 2, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 1, 0] = π [3, 0, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 1, 0]
    rfl

theorem cl176 : Qc 176 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 2, 1, 0] = π [0, 1, 2, 3, 1, 2, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 2, 1, 0] = π [2, 3, 1, 2, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 2, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 2, 1, 0] = π [1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 2, 1, 0] B13) (st [1, 2, 3] [1, 1] [] [2, 1, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 2, 1, 0] = π [3, 1, 2, 3, 1, 2, 1, 0]
    rfl

theorem cl177 : Qc 177 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 1, 0] = π [3, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 2, 1, 0] B13)
  · show π [2, 3, 2, 3, 1, 2, 1, 0] = π [3, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [0] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 0] Rd2)))
  · show π [3, 3, 2, 3, 1, 2, 1, 0] = π [2, 3, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 1, 0] Rd3)

theorem cl178 : Qc 178 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1, 0] = π [1, 2, 3, 2, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1, 0] = π [1, 0, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1, 0] = π [0, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [2, 1, 0] B13)))
  · show π [3, 0, 1, 2, 3, 2, 1, 0] = π [3, 0, 1, 2, 3, 2, 1, 0]
    rfl

theorem cl179 : Qc 179 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1, 0] = π [3, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 2, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1, 0] = π [2, 3, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1, 0] = π [1, 2, 3, 2, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1, 0] Rd3)

theorem cl180 : Qc 180 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 0] = π [1, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 0] B02) (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 0] B03)))
  · show π [1, 1, 0, 1, 2, 3, 1, 0] = π [0, 1, 2, 3, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 0]
    rfl

theorem cl181 : Qc 181 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 0] = π [3, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 0] = π [0, 1, 2, 3, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 0] Rd3)

theorem cl182 : Qc 182 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 0] = π [2, 3, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1, 0] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1, 0] = π [3, 1, 2, 3, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 0]
    rfl

theorem cl183 : Qc 183 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 0] = π [3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [0, 3, 2, 1, 0, 1] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [0, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2] B01.symm) (Eq.trans (st [0, 3] [2, 0] [0, 2] [1, 0, 1, 2] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 2, 1, 0, 1, 2] B03) (st [3] [0, 0] [] [2, 1, 0, 1, 2] Rd0)))))
  · show π [1, 3, 2, 1, 0, 1, 2, 0] = π [3, 2, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 0] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 0] B02.symm) (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [0] B12))))
  · show π [2, 3, 2, 1, 0, 1, 2, 0] = π [2, 3, 2, 1, 0, 1, 2, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 0] = π [2, 1, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 0] Rd3)

theorem cl184 : Qc 184 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 0] = π [2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 0] B02) (Eq.trans (st [2, 0, 3, 1, 0, 1] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [2, 0, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2] B01.symm) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 0, 1, 2] B03) (st [2, 3] [0, 0] [] [1, 0, 1, 2] Rd0)))))
  · show π [1, 2, 3, 1, 0, 1, 2, 0] = π [1, 2, 3, 1, 0, 1, 2, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 0] = π [3, 1, 0, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 0] = π [3, 2, 3, 1, 0, 1, 2, 0]
    rfl

theorem cl185 : Qc 185 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 0] = π [0, 1, 2, 3, 0, 1, 2, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 0] = π [2, 3, 0, 1, 2, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 0] = π [1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 0] = π [3, 1, 2, 3, 0, 1, 2, 0]
    rfl

theorem cl186 : Qc 186 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 0] = π [3, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 0] = π [3, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 0] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 0] B02.symm) (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [0] B12)))
  · show π [3, 3, 2, 3, 0, 1, 2, 0] = π [2, 3, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 0] Rd3)

theorem cl187 : Qc 187 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 2, 0] = π [1, 2, 3, 1, 2, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 2, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 2, 0] = π [1, 0, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 2, 0] = π [0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 2, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 2, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [2, 0] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 2, 0] = π [3, 0, 1, 2, 3, 1, 2, 0]
    rfl

theorem cl188 : Qc 188 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 2, 0] = π [3, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 2, 0] B03)
  · show π [1, 3, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 2, 0] B13) (st [3] [1, 1] [] [2, 3, 1, 2, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 2, 0] = π [2, 3, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 2, 0] = π [1, 2, 3, 1, 2, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 2, 0] Rd3)

theorem cl189 : Qc 189 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 2, 0] = π [1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 2, 0] B02) (Eq.trans (st [1, 0, 1, 2, 0, 3] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 2] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [2] Rd0)))))
  · show π [1, 1, 0, 1, 2, 3, 2, 0] = π [0, 1, 2, 3, 2, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 2, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 2, 0] = π [2, 1, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 2, 0] = π [3, 1, 0, 1, 2, 3, 2, 0]
    rfl

theorem cl190 : Qc 190 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 2, 0] = π [3, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 2, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 2, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 2, 0] = π [3, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 2, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 2, 0] = π [2, 3, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 2, 0] = π [0, 1, 2, 3, 2, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 2, 0] Rd3)

theorem cl191 : Qc 191 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 2, 0] = π [2, 3, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 2, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 2, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 2, 0] = π [2, 3, 1, 2, 3, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [0] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 0] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 2, 0] = π [3, 1, 2, 3, 2, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 2, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 2, 0] = π [3, 2, 3, 1, 2, 3, 2, 0]
    rfl

theorem cl192 : Qc 192 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 0] = π [2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 0] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [] Rd0)))))
  · show π [1, 2, 1, 0, 1, 2, 3, 0] = π [2, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [0] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 0] = π [1, 0, 1, 2, 3, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 0] = π [3, 2, 1, 0, 1, 2, 3, 0]
    rfl

theorem cl193 : Qc 193 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 0] = π [3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [] Rd0)))))
  · show π [1, 3, 1, 0, 1, 2, 3, 0] = π [3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 0] = π [2, 3, 1, 0, 1, 2, 3, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 0] = π [1, 0, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 0] Rd3)

theorem cl194 : Qc 194 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 0] = π [2, 3, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 0] = π [1, 2, 3, 0, 1, 2, 3, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 0] = π [3, 0, 1, 2, 3, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 0] = π [3, 2, 3, 0, 1, 2, 3, 0]
    rfl

theorem cl195 : Qc 195 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 0] = π [3, 2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 0] = π [3, 2, 3, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0] B23) (st [3, 2] [1, 3] [3, 1] [2, 3, 2, 0] B13)))))
  · show π [2, 3, 2, 3, 1, 2, 3, 0] = π [3, 2, 3, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 0] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 0] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [0] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 0] = π [2, 3, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 0] Rd3)

theorem cl196 : Qc 196 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 1, 0, 1] = π [1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [1, 0, 1] B02) (st [1, 0, 1, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))
  · show π [1, 1, 0, 1, 2, 1, 0, 1] = π [0, 1, 2, 1, 0, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 1, 0, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 1, 0, 1] = π [2, 1, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl197 : Qc 197 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 1, 0, 1] = π [3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 1, 0, 1] B03) (st [3] [0, 0] [] [1, 2, 1, 0, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 1, 0, 1] B13)
  · show π [2, 3, 0, 1, 2, 1, 0, 1] = π [2, 3, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 1, 0, 1] = π [0, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 1, 0, 1] Rd3)

theorem cl198 : Qc 198 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 1, 0, 1] = π [2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 1, 0, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 1, 0, 1] B03))
  · show π [1, 2, 3, 1, 2, 1, 0, 1] = π [1, 2, 3, 1, 2, 1, 0, 1]
    rfl
  · show π [2, 2, 3, 1, 2, 1, 0, 1] = π [3, 1, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 1, 0, 1] = π [3, 2, 3, 1, 2, 1, 0, 1]
    rfl

theorem cl199 : Qc 199 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1] = π [0, 1, 2, 3, 2, 1, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1] = π [2, 3, 2, 1, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1] = π [1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1] B12) (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1] B13))
  · show π [3, 1, 2, 3, 2, 1, 0, 1] = π [3, 1, 2, 3, 2, 1, 0, 1]
    rfl

theorem cl200 : Qc 200 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1] B02) (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1] = π [3, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1] = π [3, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1] = π [2, 3, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1] Rd3)

theorem cl201 : Qc 201 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1] = π [1, 2, 3, 1, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1] = π [1, 0, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1] = π [0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1] = π [3, 0, 1, 2, 3, 1, 0, 1]
    rfl

theorem cl202 : Qc 202 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1] = π [3, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1] = π [2, 3, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1] = π [1, 2, 3, 1, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1] Rd3)

theorem cl203 : Qc 203 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 0, 1] = π [2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 0, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 0, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [0, 1] B02) (st [2, 1, 0, 1, 2] [0, 0] [] [1] Rd0))))
  · show π [1, 2, 1, 0, 1, 2, 0, 1] = π [2, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 0, 1] B02.symm) (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [0, 1] B12)))
  · show π [2, 2, 1, 0, 1, 2, 0, 1] = π [1, 0, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 0, 1] = π [3, 2, 1, 0, 1, 2, 0, 1]
    rfl

theorem cl204 : Qc 204 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [0, 3, 1, 0, 1] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [0, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 0, 1, 2, 1] B03) (st [3] [0, 0] [] [1, 0, 1, 2, 1] Rd0))))
  · show π [1, 3, 1, 0, 1, 2, 0, 1] = π [3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 0, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 0, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 0, 1] = π [2, 3, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 0, 1] = π [1, 0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 0, 1] Rd3)

theorem cl205 : Qc 205 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 0, 1] = π [2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 0, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 0, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 0, 1] = π [1, 2, 3, 0, 1, 2, 0, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 0, 1] = π [3, 0, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 0, 1]
    rfl

theorem cl206 : Qc 206 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 2, 0, 1] = π [0, 1, 2, 3, 1, 2, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 2, 0, 1] = π [2, 3, 1, 2, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 2, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 2, 0, 1] = π [1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 2, 0, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 2, 0, 1] B13) (st [1, 2, 3] [1, 1] [] [2, 0, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 2, 0, 1] = π [3, 1, 2, 3, 1, 2, 0, 1]
    rfl

theorem cl207 : Qc 207 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 0, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 0, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 0, 1] = π [3, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 2, 0, 1] B13)
  · show π [2, 3, 2, 3, 1, 2, 0, 1] = π [3, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 0, 1] B23) (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [0, 1] B12))
  · show π [3, 3, 2, 3, 1, 2, 0, 1] = π [2, 3, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 0, 1] Rd3)

theorem cl208 : Qc 208 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 0, 1] = π [1, 2, 3, 2, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 0, 1] = π [1, 0, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 0, 1] = π [0, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 0, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [2, 0, 1] B13)))
  · show π [3, 0, 1, 2, 3, 2, 0, 1] = π [3, 0, 1, 2, 3, 2, 0, 1]
    rfl

theorem cl209 : Qc 209 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 0, 1] = π [3, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 2, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 0, 1] = π [2, 3, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 0, 1] = π [1, 2, 3, 2, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 0, 1] Rd3)

theorem cl210 : Qc 210 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 0, 1] = π [1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 0, 1] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 1] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [1] Rd0))))
  · show π [1, 1, 0, 1, 2, 3, 0, 1] = π [0, 1, 2, 3, 0, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 0, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 0, 1] = π [2, 1, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 0, 1] = π [3, 1, 0, 1, 2, 3, 0, 1]
    rfl

theorem cl211 : Qc 211 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1] = π [3, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1] = π [3, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 0, 1] = π [2, 3, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1] = π [0, 1, 2, 3, 0, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1] Rd3)

theorem cl212 : Qc 212 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1] = π [2, 3, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1] = π [2, 3, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 0, 1] B13))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1] = π [3, 1, 2, 3, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1] = π [3, 2, 3, 1, 2, 3, 0, 1]
    rfl

theorem cl213 : Qc 213 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 1] = π [3, 2, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 1] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01) (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [1] B02))))
  · show π [1, 3, 2, 1, 0, 1, 2, 1] = π [3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [1, 3, 2, 1, 0] [1, 2, 1] [2, 1, 2] [] B12.symm) (Eq.trans (st [1, 3, 2, 1] [0, 2] [2, 0] [1, 2] B02) (Eq.trans (st [1, 3] [2, 1, 2] [1, 2, 1] [0, 1, 2] B12) (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 1, 0, 1, 2] B13) (st [3] [1, 1] [] [2, 1, 0, 1, 2] Rd1)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 1] = π [2, 3, 2, 1, 0, 1, 2, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 1] = π [2, 1, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 1] Rd3)

theorem cl214 : Qc 214 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 1] = π [2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 1] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01) (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [1] B02))))
  · show π [1, 2, 3, 1, 0, 1, 2, 1] = π [1, 2, 3, 1, 0, 1, 2, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 1] = π [3, 2, 3, 1, 0, 1, 2, 1]
    rfl

theorem cl215 : Qc 215 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 1] = π [0, 1, 2, 3, 0, 1, 2, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 1] = π [2, 3, 0, 1, 2, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 1] = π [1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 1] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 1] = π [3, 1, 2, 3, 0, 1, 2, 1]
    rfl

theorem cl216 : Qc 216 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 1] = π [3, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 1] = π [3, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 1] = π [3, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2] Rd2))))
  · show π [3, 3, 2, 3, 0, 1, 2, 1] = π [2, 3, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 1] Rd3)

theorem cl217 : Qc 217 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 2, 1] = π [1, 2, 3, 1, 2, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 2, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 2, 1] = π [1, 0, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 2, 1] = π [0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 2, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 2, 1] B13) (st [0, 1, 2, 3] [1, 1] [] [2, 1] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 2, 1] = π [3, 0, 1, 2, 3, 1, 2, 1]
    rfl

theorem cl218 : Qc 218 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 2, 1] = π [3, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1] B03)
  · show π [1, 3, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 2, 1] B13) (st [3] [1, 1] [] [2, 3, 1, 2, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 2, 1] = π [2, 3, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 2, 1] = π [1, 2, 3, 1, 2, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 2, 1] Rd3)

theorem cl219 : Qc 219 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 2, 1] = π [1, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 2, 1] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [2, 1] B03) (st [1, 0, 1, 2, 3] [0, 2] [2, 0] [1] B02))))
  · show π [1, 1, 0, 1, 2, 3, 2, 1] = π [0, 1, 2, 3, 2, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 2, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 2, 1] = π [2, 1, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 2, 1] = π [3, 1, 0, 1, 2, 3, 2, 1]
    rfl

theorem cl220 : Qc 220 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 2, 1] = π [3, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 2, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 2, 1] = π [3, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 2, 1] = π [2, 3, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 2, 1] = π [0, 1, 2, 3, 2, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 2, 1] Rd3)

theorem cl221 : Qc 221 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 2, 1] = π [2, 3, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 2, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 2, 1] = π [2, 3, 1, 2, 3, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [1] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 1] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 2, 1] = π [3, 1, 2, 3, 2, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 2, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 2, 1] = π [3, 2, 3, 1, 2, 3, 2, 1]
    rfl

theorem cl222 : Qc 222 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1] = π [2, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1] B02) (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [1] B03))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1] = π [2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1] = π [1, 0, 1, 2, 3, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1] = π [3, 2, 1, 0, 1, 2, 3, 1]
    rfl

theorem cl223 : Qc 223 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1] = π [3, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1] B02) (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1] B03))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1] = π [3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1] = π [2, 3, 1, 0, 1, 2, 3, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1] = π [1, 0, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1] Rd3)

theorem cl224 : Qc 224 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1] = π [2, 3, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1] = π [1, 2, 3, 0, 1, 2, 3, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1] = π [3, 0, 1, 2, 3, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1] = π [3, 2, 3, 0, 1, 2, 3, 1]
    rfl

theorem cl225 : Qc 225 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1] = π [3, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1] = π [3, 2, 3, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 1] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 1] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1] B23) (st [3, 2] [1, 3] [3, 1] [2, 3, 2, 1] B13)))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1] = π [3, 2, 3, 1, 2, 3]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1] = π [2, 3, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1] Rd3)

theorem cl226 : Qc 226 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2] = π [2, 3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [] B02)))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2] = π [1, 2, 3, 2, 1, 0, 1, 2]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2] = π [3, 2, 1, 0, 1, 2]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2] = π [3, 2, 3, 2, 1, 0, 1, 2]
    rfl

theorem cl227 : Qc 227 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2] = π [0, 1, 2, 3, 1, 0, 1, 2]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2] = π [2, 3, 1, 0, 1, 2]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2] = π [1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2] = π [3, 1, 2, 3, 1, 0, 1, 2]
    rfl

theorem cl228 : Qc 228 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2] = π [3, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [] B02)))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2] = π [3, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2] = π [3, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2] = π [2, 3, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2] Rd3)

theorem cl229 : Qc 229 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2] = π [1, 2, 3, 0, 1, 2]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2] = π [1, 0, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [2, 0, 1, 2, 3, 0, 1, 2] = π [0, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2] = π [3, 0, 1, 2, 3, 0, 1, 2]
    rfl

theorem cl230 : Qc 230 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2] = π [3, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2] = π [2, 3, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2] = π [1, 2, 3, 0, 1, 2]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2] Rd3)

theorem cl231 : Qc 231 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 2] = π [1, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 2] B02) (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 2] B03)))
  · show π [1, 1, 0, 1, 2, 3, 1, 2] = π [0, 1, 2, 3, 1, 2]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 2] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 2] = π [2, 1, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 2] = π [3, 1, 0, 1, 2, 3, 1, 2]
    rfl

theorem cl232 : Qc 232 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 2] = π [3, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 2] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 2] = π [3, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 2] = π [2, 3, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 2] = π [0, 1, 2, 3, 1, 2]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 2] Rd3)

theorem cl233 : Qc 233 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 2] = π [2, 3, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 2] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 2] = π [2, 3, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 2] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 2] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 1, 2] [1, 2, 1] [] B12) (st [2] [1, 3] [3, 1] [2, 3, 1, 2, 1] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 1, 2] = π [3, 1, 2, 3, 1, 2]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 2] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 2] = π [3, 2, 3, 1, 2, 3, 1, 2]
    rfl

theorem cl234 : Qc 234 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 2] = π [2, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 2] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [2] B03) (st [2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [] B02)))))
  · show π [1, 2, 1, 0, 1, 2, 3, 2] = π [2, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 2] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [2] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 2] = π [1, 0, 1, 2, 3, 2]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 2] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 2] = π [3, 2, 1, 0, 1, 2, 3, 2]
    rfl

theorem cl235 : Qc 235 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 2] = π [3, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 2] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [2] B03) (st [3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [] B02)))))
  · show π [1, 3, 1, 0, 1, 2, 3, 2] = π [3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 2] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 2] = π [2, 3, 1, 0, 1, 2, 3, 2]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 2] = π [1, 0, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 2] Rd3)

theorem cl236 : Qc 236 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 2] = π [2, 3, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 2] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 2] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 2] = π [1, 2, 3, 0, 1, 2, 3, 2]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 2] = π [3, 0, 1, 2, 3, 2]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 2] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 2] = π [3, 2, 3, 0, 1, 2, 3, 2]
    rfl

theorem cl237 : Qc 237 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 2] = π [3, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 2] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 2] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 2] = π [3, 2, 3, 1, 2, 3]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 2] = π [3, 2, 3, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 2] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 2] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [2] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 2] = π [2, 3, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 2] Rd3)

theorem cl238 : Qc 238 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3] = π [3, 2, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3] B02) (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [] B03)))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3] = π [3, 2, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3] = π [2, 3, 2, 1, 0, 1, 2, 3]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3] = π [2, 1, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3] Rd3)

theorem cl239 : Qc 239 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3] = π [2, 3, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3] B02) (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [] B03)))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3] = π [1, 2, 3, 1, 0, 1, 2, 3]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3] = π [3, 1, 0, 1, 2, 3]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3] = π [3, 2, 3, 1, 0, 1, 2, 3]
    rfl

theorem cl240 : Qc 240 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3] = π [0, 1, 2, 3, 0, 1, 2, 3]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3] = π [2, 3, 0, 1, 2, 3]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3] = π [1, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3] = π [3, 1, 2, 3, 0, 1, 2, 3]
    rfl

theorem cl241 : Qc 241 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3] = π [3, 2, 3, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3] = π [3, 1, 2, 3, 0, 1, 2, 3]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3] = π [3, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3] = π [2, 3, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3] Rd3)

theorem cl242 : Qc 242 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 1, 0, 1, 0] = π [1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0, 1, 0] B01) (Eq.trans (st [1, 0, 1, 0, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [0, 1, 0, 1] B02) (st [1, 0, 1, 2] [0, 0] [] [1, 0, 1] Rd0))))
  · show π [1, 1, 0, 1, 2, 1, 0, 1, 0] = π [0, 1, 2, 1, 0, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 1, 0, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 1, 0, 1, 0] = π [2, 1, 0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl243 : Qc 243 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 1, 0, 1, 0] = π [3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 1, 0, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 1, 0, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 1, 0, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 1, 0, 1, 0] = π [2, 3, 0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 1, 0, 1, 0] = π [0, 1, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 1, 0, 1, 0] Rd3)

theorem cl244 : Qc 244 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 1, 0, 1, 0] = π [2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 1, 0, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 1, 0, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 1, 0, 1, 0] = π [1, 2, 3, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 1, 2, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl245 : Qc 245 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 0] = π [1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 0] B13))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl

theorem cl246 : Qc 246 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 0] = π [3, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [0, 3, 2, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [0, 3, 2, 3] [2, 0] [0, 2] [1, 0, 1] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 2, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 2, 1, 0, 1] B03) (st [3, 2, 3] [0, 0] [] [2, 1, 0, 1] Rd0))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 0] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 0] Rd3)

theorem cl247 : Qc 247 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 0] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl

theorem cl248 : Qc 248 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 0] Rd3)

theorem cl249 : Qc 249 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 0, 1, 0] = π [2, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 0, 1, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 0, 1, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [0, 1, 0] B02) (st [2, 1, 0, 1, 2] [0, 0] [] [1, 0] Rd0))))
  · show π [1, 2, 1, 0, 1, 2, 0, 1, 0] = π [2, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 0, 1, 0] B02.symm) (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [0, 1, 0] B12)))
  · show π [2, 2, 1, 0, 1, 2, 0, 1, 0] = π [1, 0, 1, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl250 : Qc 250 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [0, 3, 1, 0, 1] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [0, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 0, 1, 2, 1, 0] B03) (st [3] [0, 0] [] [1, 0, 1, 2, 1, 0] Rd0))))
  · show π [1, 3, 1, 0, 1, 2, 0, 1, 0] = π [3, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 0, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 0, 1, 0] = π [1, 0, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 0, 1, 0] Rd3)

theorem cl251 : Qc 251 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 0, 1, 0] = π [2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 0, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 0, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 0, 1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 0, 1, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl252 : Qc 252 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 2, 0, 1, 0] = π [0, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 2, 0, 1, 0] = π [2, 3, 1, 2, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 2, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 2, 0, 1, 0] = π [1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 2, 0, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 2, 0, 1, 0] B13) (st [1, 2, 3] [1, 1] [] [2, 0, 1, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl

theorem cl253 : Qc 253 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 0, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 0, 1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 0, 1, 0] = π [3, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 2, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 1, 2, 0, 1, 0] = π [3, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 0, 1, 0] B23) (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [0, 1, 0] B12))
  · show π [3, 3, 2, 3, 1, 2, 0, 1, 0] = π [2, 3, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 0, 1, 0] Rd3)

theorem cl254 : Qc 254 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 0, 1, 0] = π [1, 2, 3, 2, 0, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 0, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 0, 1, 0] = π [1, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 0, 1, 0] = π [0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 0, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 0, 1, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [2, 0, 1, 0] B13)))
  · show π [3, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl

theorem cl255 : Qc 255 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 0, 1, 0] = π [3, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 0, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 2, 0, 1, 0] = π [3, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 2, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 0, 1, 0] = π [2, 3, 1, 2, 3, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 0, 1, 0] = π [1, 2, 3, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 0, 1, 0] Rd3)

theorem cl256 : Qc 256 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 0, 1, 0] = π [1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [1, 0] Rd0))))
  · show π [1, 1, 0, 1, 2, 3, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 0, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 0]
    rfl

theorem cl257 : Qc 257 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 0] Rd3)

theorem cl258 : Qc 258 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 0] = π [2, 3, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 0] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 0, 1, 0] B13))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 0]
    rfl

theorem cl259 : Qc 259 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 1, 0] = π [3, 2, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0] B01) (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [1, 0] B02))))
  · show π [1, 3, 2, 1, 0, 1, 2, 1, 0] = π [3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [1, 3, 2, 1, 0] [1, 2, 1] [2, 1, 2] [0] B12.symm) (Eq.trans (st [1, 3, 2, 1] [0, 2] [2, 0] [1, 2, 0] B02) (Eq.trans (st [1, 3] [2, 1, 2] [1, 2, 1] [0, 1, 2, 0] B12) (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 1, 0, 1, 2, 0] B13) (st [3] [1, 1] [] [2, 1, 0, 1, 2, 0] Rd1)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 1, 0] = π [2, 1, 0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 1, 0] Rd3)

theorem cl260 : Qc 260 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 1, 0] = π [2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 1, 0] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0] B01) (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [1, 0] B02))))
  · show π [1, 2, 3, 1, 0, 1, 2, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 1, 0]
    rfl

theorem cl261 : Qc 261 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 1, 0] = π [2, 3, 0, 1, 2, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 1, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl

theorem cl262 : Qc 262 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 1, 0] = π [3, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 1, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [0] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 0] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 0] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 0] Rd2))))
  · show π [3, 3, 2, 3, 0, 1, 2, 1, 0] = π [2, 3, 0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 1, 0] Rd3)

theorem cl263 : Qc 263 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 2, 1, 0] = π [1, 2, 3, 1, 2, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 2, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 2, 1, 0] = π [1, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 2, 1, 0] = π [0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 2, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 2, 1, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [2, 1, 0] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl

theorem cl264 : Qc 264 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 2, 1, 0] = π [3, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 1, 2, 1, 0] = π [3, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 2, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 1, 2, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 2, 1, 0] = π [2, 3, 1, 2, 3, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 2, 1, 0] = π [1, 2, 3, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 2, 1, 0] Rd3)

theorem cl265 : Qc 265 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 2, 1, 0] = π [1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0] B03) (st [1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0] B02))))
  · show π [1, 1, 0, 1, 2, 3, 2, 1, 0] = π [0, 1, 2, 3, 2, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 2, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 2, 1, 0] = π [2, 1, 0, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 2, 1, 0]
    rfl

theorem cl266 : Qc 266 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 2, 1, 0] = π [3, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 2, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 2, 1, 0] = π [2, 3, 0, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 2, 1, 0] = π [0, 1, 2, 3, 2, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 2, 1, 0] Rd3)

theorem cl267 : Qc 267 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 2, 1, 0] = π [2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 2, 1, 0] = π [2, 3, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [1, 0] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 1, 0] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 2, 1, 0] = π [3, 1, 2, 3, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 1, 2, 3, 2, 1, 0]
    rfl

theorem cl268 : Qc 268 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 0] = π [2, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0] B02) (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0] B03))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 0] = π [2, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 0] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 0] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [0] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 0] = π [1, 0, 1, 2, 3, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 0]
    rfl

theorem cl269 : Qc 269 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 0] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0] B02) (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0] B03))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 0] = π [3, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 0] = π [1, 0, 1, 2, 3, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 0] Rd3)

theorem cl270 : Qc 270 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 0] = π [2, 3, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 0, 1, 2, 3, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 0]
    rfl

theorem cl271 : Qc 271 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 0] = π [3, 2, 3, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 1, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 1, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0] B23) (st [3, 2] [1, 3] [3, 1] [2, 3, 2, 1, 0] B13)))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 0] = π [3, 2, 3, 1, 2, 3, 0]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [0] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 0] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 0] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 0] = π [2, 3, 1, 2, 3, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 0] Rd3)

theorem cl272 : Qc 272 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 0] = π [2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 0] B02) (Eq.trans (st [2, 0, 3, 2, 1, 0, 1] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [2, 0, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2] B01.symm) (Eq.trans (st [2, 0, 3] [2, 0] [0, 2] [1, 0, 1, 2] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [0, 2, 1, 0, 1, 2] B03) (st [2, 3] [0, 0] [] [2, 1, 0, 1, 2] Rd0))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 0]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 2, 1, 0, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 0]
    rfl

theorem cl273 : Qc 273 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 0] = π [2, 3, 1, 0, 1, 2, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 0] = π [1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 0] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl

theorem cl274 : Qc 274 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 0] = π [3, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [0, 3, 2, 3, 1, 0, 1] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [0, 3, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 0, 1, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 0, 1, 2] B03) (st [3, 2, 3] [0, 0] [] [1, 0, 1, 2] Rd0))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 0] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 0] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 0] = π [2, 3, 1, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 0] Rd3)

theorem cl275 : Qc 275 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 0] = π [1, 2, 3, 0, 1, 2, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 0] = π [1, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 0] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl

theorem cl276 : Qc 276 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 0] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 0] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 0] = π [1, 2, 3, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 0] Rd3)

theorem cl277 : Qc 277 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 2, 0] = π [1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0] B02) (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0] B03)))
  · show π [1, 1, 0, 1, 2, 3, 1, 2, 0] = π [0, 1, 2, 3, 1, 2, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 2, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 2, 0] = π [2, 1, 0, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 1, 2, 0]
    rfl

theorem cl278 : Qc 278 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 2, 0] = π [3, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 2, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 2, 0] = π [2, 3, 0, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 2, 0] = π [0, 1, 2, 3, 1, 2, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 2, 0] Rd3)

theorem cl279 : Qc 279 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 2, 0] = π [2, 3, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 2, 0] = π [2, 3, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 2, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 1, 2] [1, 2, 1] [0] B12) (st [2] [1, 3] [3, 1] [2, 3, 1, 2, 1, 0] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 1, 2, 0] = π [3, 1, 2, 3, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 0]
    rfl

theorem cl280 : Qc 280 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 2, 0] = π [2, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 0] B02) (Eq.trans (st [2, 1, 0, 1, 2, 0, 3] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [2] Rd0))))))
  · show π [1, 2, 1, 0, 1, 2, 3, 2, 0] = π [2, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 0] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 0] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 2, 0] = π [1, 0, 1, 2, 3, 2, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 2, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 2, 0] = π [3, 2, 1, 0, 1, 2, 3, 2, 0]
    rfl

theorem cl281 : Qc 281 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 2, 0] = π [3, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [0, 3, 1, 0, 1, 2, 3] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 2] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [2] Rd0))))))
  · show π [1, 3, 1, 0, 1, 2, 3, 2, 0] = π [3, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 2, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 2, 0] = π [2, 3, 1, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 2, 0] = π [1, 0, 1, 2, 3, 2, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 2, 0] Rd3)

theorem cl282 : Qc 282 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 2, 0] = π [2, 3, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 2, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 2, 0] = π [1, 2, 3, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 0, 1, 2, 3, 2, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 2, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 2, 0]
    rfl

theorem cl283 : Qc 283 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 2, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 2, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 2, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 2, 0] = π [3, 2, 3, 1, 2, 3, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [0] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 0] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 2, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 2, 0] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 2, 0] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [2, 0] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 2, 0] = π [2, 3, 1, 2, 3, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 2, 0] Rd3)

theorem cl284 : Qc 284 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 0] = π [3, 2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 0] [] [] Rd0))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 0] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 0] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [0] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 0] = π [2, 1, 0, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 0] Rd3)

theorem cl285 : Qc 285 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 0] = π [2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 0] [] [] Rd0))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 1, 0, 1, 2, 3, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 0]
    rfl

theorem cl286 : Qc 286 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 0] = π [2, 3, 0, 1, 2, 3, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 0]
    rfl

theorem cl287 : Qc 287 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 0] = π [3, 2, 3, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 0] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 0] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 0] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [0] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 0] = π [2, 3, 0, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 0] Rd3)

theorem cl288 : Qc 288 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 1, 0, 1] = π [2, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 1, 0, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [1, 0, 1] B02) (st [2, 1, 0, 1, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))))
  · show π [1, 2, 1, 0, 1, 2, 1, 0, 1] = π [2, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 1, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 1, 0, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [1, 0, 1] B12) (st [2, 1, 0, 1, 2] [1, 1] [] [0, 1] Rd1))))
  · show π [2, 2, 1, 0, 1, 2, 1, 0, 1] = π [1, 0, 1, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 1, 0, 1] = π [3, 2, 1, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl289 : Qc 289 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [1, 0, 1] B02) (st [3, 1, 0, 1, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))))
  · show π [1, 3, 1, 0, 1, 2, 1, 0, 1] = π [3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 1, 0, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 1, 0, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 1, 0, 1] = π [2, 3, 1, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 1, 0, 1] = π [1, 0, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 1, 0, 1] Rd3)

theorem cl290 : Qc 290 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 1, 0, 1] = π [2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 1, 0, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 1, 0, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 1, 0, 1] = π [1, 2, 3, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 0, 1, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl291 : Qc 291 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 2, 1, 0, 1] = π [0, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 2, 1, 0, 1] = π [2, 3, 1, 2, 1, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 2, 1, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 2, 1, 0, 1] = π [1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1, 0, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 2, 1, 0, 1] B13) (st [1, 2, 3] [1, 1] [] [2, 1, 0, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl

theorem cl292 : Qc 292 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 1, 0, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 1, 0, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 1, 0, 1] = π [3, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 2, 1, 0, 1] B13)
  · show π [2, 3, 2, 3, 1, 2, 1, 0, 1] = π [3, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 0, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 0, 1] Rd2)))
  · show π [3, 3, 2, 3, 1, 2, 1, 0, 1] = π [2, 3, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 1, 0, 1] Rd3)

theorem cl293 : Qc 293 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1, 0, 1] = π [1, 2, 3, 2, 1, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1, 0, 1] = π [1, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1, 0, 1] = π [0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1] B13)))
  · show π [3, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl

theorem cl294 : Qc 294 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1, 0, 1] = π [3, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 2, 1, 0, 1] = π [3, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 2, 1, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1, 0, 1] = π [2, 3, 1, 2, 3, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1, 0, 1] = π [1, 2, 3, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1, 0, 1] Rd3)

theorem cl295 : Qc 295 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 0, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1] B03) (st [1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))))
  · show π [1, 1, 0, 1, 2, 3, 1, 0, 1] = π [0, 1, 2, 3, 1, 0, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 0, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 0, 1] = π [2, 1, 0, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 1, 0, 1]
    rfl

theorem cl296 : Qc 296 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 0, 1] = π [3, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 0, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 0, 1] = π [2, 3, 0, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 0, 1] = π [0, 1, 2, 3, 1, 0, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 0, 1] Rd3)

theorem cl297 : Qc 297 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 0, 1] = π [2, 3, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 0, 1] = π [2, 3, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1, 0, 1] = π [3, 1, 2, 3, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 0, 1]
    rfl

theorem cl298 : Qc 298 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 0, 1] = π [3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [0, 3, 2, 1, 0, 1] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [0, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1] B01.symm) (Eq.trans (st [0, 3] [2, 0] [0, 2] [1, 0, 1, 2, 1] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 2, 1, 0, 1, 2, 1] B03) (st [3] [0, 0] [] [2, 1, 0, 1, 2, 1] Rd0)))))
  · show π [1, 3, 2, 1, 0, 1, 2, 0, 1] = π [3, 2, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 0, 1] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 0, 1] B02.symm) (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [0, 1] B12))))
  · show π [2, 3, 2, 1, 0, 1, 2, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 0, 1] = π [2, 1, 0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 0, 1] Rd3)

theorem cl299 : Qc 299 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 0, 1] = π [2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 0, 1] B02) (Eq.trans (st [2, 0, 3, 1, 0, 1] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [2, 0, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1] B01.symm) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 0, 1, 2, 1] B03) (st [2, 3] [0, 0] [] [1, 0, 1, 2, 1] Rd0)))))
  · show π [1, 2, 3, 1, 0, 1, 2, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 0, 1]
    rfl

theorem cl300 : Qc 300 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 0, 1] = π [2, 3, 0, 1, 2, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 0, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 0, 1] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl

theorem cl301 : Qc 301 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 0, 1] = π [3, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 0, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 0, 1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 0, 1] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 0, 1] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 0, 1] B02.symm) (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [0, 1] B12)))
  · show π [3, 3, 2, 3, 0, 1, 2, 0, 1] = π [2, 3, 0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 0, 1] Rd3)

theorem cl302 : Qc 302 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 2, 0, 1] = π [1, 2, 3, 1, 2, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 2, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 2, 0, 1] = π [1, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 2, 0, 1] = π [0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 2, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 0, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 2, 0, 1] B13) (st [0, 1, 2, 3] [1, 1] [] [2, 0, 1] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl

theorem cl303 : Qc 303 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 2, 0, 1] = π [3, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 2, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 1, 2, 0, 1] = π [3, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 2, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 1, 2, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 2, 0, 1] = π [2, 3, 1, 2, 3, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 2, 0, 1] = π [1, 2, 3, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 2, 0, 1] Rd3)

theorem cl304 : Qc 304 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 2, 0, 1] = π [1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 0, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 2, 0, 1] B02) (Eq.trans (st [1, 0, 1, 2, 0, 3] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [2, 1] Rd0)))))
  · show π [1, 1, 0, 1, 2, 3, 2, 0, 1] = π [0, 1, 2, 3, 2, 0, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 2, 0, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 2, 0, 1] = π [2, 1, 0, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 2, 0, 1]
    rfl

theorem cl305 : Qc 305 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 2, 0, 1] = π [3, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 2, 0, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 2, 0, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 2, 0, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 2, 0, 1] = π [2, 3, 0, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 2, 0, 1] = π [0, 1, 2, 3, 2, 0, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 2, 0, 1] Rd3)

theorem cl306 : Qc 306 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 2, 0, 1] = π [2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 2, 0, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 2, 0, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 2, 0, 1] = π [2, 3, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 0, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [0, 1] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 0, 1] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 2, 0, 1] = π [3, 1, 2, 3, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 1, 2, 3, 2, 0, 1]
    rfl

theorem cl307 : Qc 307 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 0, 1] = π [2, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [1] Rd0)))))
  · show π [1, 2, 1, 0, 1, 2, 3, 0, 1] = π [2, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 0, 1] = π [1, 0, 1, 2, 3, 0, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 0, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 0, 1]
    rfl

theorem cl308 : Qc 308 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 0, 1] = π [3, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [1] Rd0)))))
  · show π [1, 3, 1, 0, 1, 2, 3, 0, 1] = π [3, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 0, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 0, 1] = π [1, 0, 1, 2, 3, 0, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 0, 1] Rd3)

theorem cl309 : Qc 309 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 0, 1] = π [2, 3, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 0, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 0, 1, 2, 3, 0, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 0, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 0, 1]
    rfl

theorem cl310 : Qc 310 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 0, 1] = π [3, 2, 3, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 0, 1] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1] B23) (st [3, 2] [1, 3] [3, 1] [2, 3, 2, 0, 1] B13)))))
  · show π [2, 3, 2, 3, 1, 2, 3, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 0, 1] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 0, 1] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [0, 1] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 0, 1] = π [2, 3, 1, 2, 3, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 0, 1] Rd3)

theorem cl311 : Qc 311 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 1] = π [2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 1] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 1] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01) (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [1] B02)))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 1]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 2, 1, 0, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 1]
    rfl

theorem cl312 : Qc 312 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 1] = π [2, 3, 1, 0, 1, 2, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 1] = π [1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 1] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl

theorem cl313 : Qc 313 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 1] = π [3, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 1] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01) (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [1] B02)))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 1] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 1] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 1] = π [2, 3, 1, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 1] Rd3)

theorem cl314 : Qc 314 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 1] = π [1, 2, 3, 0, 1, 2, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 1] = π [1, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 1] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl

theorem cl315 : Qc 315 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 1] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 1] = π [3, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 1] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 1] = π [1, 2, 3, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 1] Rd3)

theorem cl316 : Qc 316 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 2, 1] = π [1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1] B02) (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1] B03)))
  · show π [1, 1, 0, 1, 2, 3, 1, 2, 1] = π [0, 1, 2, 3, 1, 2, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 2, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 2, 1] = π [2, 1, 0, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 1, 2, 1]
    rfl

theorem cl317 : Qc 317 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 2, 1] = π [3, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 2, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 2, 1] = π [2, 3, 0, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 2, 1] = π [0, 1, 2, 3, 1, 2, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 2, 1] Rd3)

theorem cl318 : Qc 318 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 2, 1] = π [2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 2, 1] = π [2, 3, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [1, 2, 3, 1, 2, 3] [1, 2, 1] [2, 1, 2] [] B12.symm) (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 2] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 2] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [1, 2] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 1, 2] B13))))))
  · show π [2, 2, 3, 1, 2, 3, 1, 2, 1] = π [3, 1, 2, 3, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 1, 2, 3, 1, 2, 1]
    rfl

theorem cl319 : Qc 319 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 2, 1] = π [2, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1] B03) (st [2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1] B02)))))
  · show π [1, 2, 1, 0, 1, 2, 3, 2, 1] = π [2, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 1] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 2, 1] = π [1, 0, 1, 2, 3, 2, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 2, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 2, 1] = π [3, 2, 1, 0, 1, 2, 3, 2, 1]
    rfl

theorem cl320 : Qc 320 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 2, 1] = π [3, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1] B03) (st [3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1] B02)))))
  · show π [1, 3, 1, 0, 1, 2, 3, 2, 1] = π [3, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 2, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 2, 1] = π [2, 3, 1, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 2, 1] = π [1, 0, 1, 2, 3, 2, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 2, 1] Rd3)

theorem cl321 : Qc 321 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 2, 1] = π [2, 3, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 2, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 2, 1] = π [1, 2, 3, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 0, 1, 2, 3, 2, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 2, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 2, 1]
    rfl

theorem cl322 : Qc 322 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 2, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 2, 1] = π [3, 2, 3, 1, 2, 3, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 1] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 1] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [1] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 1] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 2, 1] = π [3, 2, 3, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 2, 1] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 2, 1] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [2, 1] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 2, 1] = π [2, 3, 1, 2, 3, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 2, 1] Rd3)

theorem cl323 : Qc 323 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 1] = π [3, 2, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1] B02) (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1] B03)))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 1] = π [3, 2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1] B12) (Eq.trans (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1] B13) (st [3, 2, 1, 0, 1, 2, 3] [1, 1] [] [] Rd1))))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 1] = π [2, 1, 0, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 1] Rd3)

theorem cl324 : Qc 324 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 1] = π [2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1] B02) (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1] B03)))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 1, 0, 1, 2, 3, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 1]
    rfl

theorem cl325 : Qc 325 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 1] = π [2, 3, 0, 1, 2, 3, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 1]
    rfl

theorem cl326 : Qc 326 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 1] = π [3, 2, 3, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 1] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 1] = π [3, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [] B13.symm) (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 3] Rd2)))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 1] = π [2, 3, 0, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 1] Rd3)

theorem cl327 : Qc 327 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2] = π [0, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2] = π [2, 3, 2, 1, 0, 1, 2]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2] = π [1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2] B02.symm) (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [] B12)))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl

theorem cl328 : Qc 328 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2] = π [3, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [] B02))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2] = π [3, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2] = π [3, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2] = π [2, 3, 2, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2] Rd3)

theorem cl329 : Qc 329 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2] = π [1, 2, 3, 1, 0, 1, 2]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2] = π [1, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2] = π [0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl

theorem cl330 : Qc 330 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2] = π [3, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2] = π [3, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2] = π [2, 3, 1, 2, 3, 1, 0, 1, 2]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2] = π [1, 2, 3, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2] Rd3)

theorem cl331 : Qc 331 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 0, 1, 2] = π [1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [1, 2] Rd0))))
  · show π [1, 1, 0, 1, 2, 3, 0, 1, 2] = π [0, 1, 2, 3, 0, 1, 2]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 0, 1, 2] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 0, 1, 2] = π [2, 1, 0, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 1, 0, 1, 2, 3, 0, 1, 2]
    rfl

theorem cl332 : Qc 332 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2] = π [3, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2] = π [3, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 2] B13)
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2] = π [2, 3, 0, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2] = π [0, 1, 2, 3, 0, 1, 2]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2] Rd3)

theorem cl333 : Qc 333 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2] = π [2, 3, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2] = π [2, 3, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2] B02.symm) (Eq.trans (st [2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [] B12) (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1] B13))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2] = π [3, 1, 2, 3, 0, 1, 2]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 1, 2, 3, 0, 1, 2]
    rfl

theorem cl334 : Qc 334 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 2] = π [2, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2] B02) (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2] B03))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 2] = π [2, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [2] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 2] = π [1, 0, 1, 2, 3, 1, 2]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 2] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 2] = π [3, 2, 1, 0, 1, 2, 3, 1, 2]
    rfl

theorem cl335 : Qc 335 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 2] = π [3, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2] B02) (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2] B03))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 2] = π [3, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 2] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 2] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 2] = π [2, 3, 1, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 2] = π [1, 0, 1, 2, 3, 1, 2]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 2] Rd3)

theorem cl336 : Qc 336 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 2] = π [2, 3, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 2] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 2] = π [1, 2, 3, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 0, 1, 2, 3, 1, 2]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 2] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 1, 2]
    rfl

theorem cl337 : Qc 337 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 2] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 2] = π [3, 2, 3, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 1, 2] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 1, 2] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 1, 2] [1, 2, 1] [] B12) (st [3, 2] [1, 3] [3, 1] [2, 3, 1, 2, 1] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 2] = π [3, 2, 3, 1, 2, 3, 2]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [2] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 2] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 2] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 2] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 2] = π [2, 3, 1, 2, 3, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 2] Rd3)

theorem cl338 : Qc 338 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 2] = π [3, 2, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 2] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [2] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [] B02))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 2] = π [3, 2, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 2] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 2] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [2] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 2] = π [2, 3, 2, 1, 0, 1, 2, 3, 2]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 2] = π [2, 1, 0, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 2] Rd3)

theorem cl339 : Qc 339 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 2] = π [2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 2] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [2] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [] B02))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 2] = π [1, 2, 3, 1, 0, 1, 2, 3, 2]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 1, 0, 1, 2, 3, 2]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 2] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 2, 3, 1, 0, 1, 2, 3, 2]
    rfl

theorem cl340 : Qc 340 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 0, 1, 2, 3, 2]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 2] = π [2, 3, 0, 1, 2, 3, 2]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 2] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 2] = π [1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 1, 2, 3, 0, 1, 2, 3, 2]
    rfl

theorem cl341 : Qc 341 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 2] = π [3, 2, 3, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 2] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 2] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 2] = π [3, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 2] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 2] = π [3, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 2] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 2] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 2] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [2] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 2] = π [2, 3, 0, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 2] Rd3)

theorem cl342 : Qc 342 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3] = π [2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3] B02) (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [] B03))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3] = π [1, 2, 3, 2, 1, 0, 1, 2, 3]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 2, 1, 0, 1, 2, 3]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 2, 3, 2, 1, 0, 1, 2, 3]
    rfl

theorem cl343 : Qc 343 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3] = π [0, 1, 2, 3, 1, 0, 1, 2, 3]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3] = π [2, 3, 1, 0, 1, 2, 3]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3] = π [1, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 1, 2, 3, 1, 0, 1, 2, 3]
    rfl

theorem cl344 : Qc 344 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3] = π [3, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3] B02) (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [] B03))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3] = π [3, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3] = π [3, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3] = π [2, 3, 1, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3] Rd3)

theorem cl345 : Qc 345 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3] = π [1, 2, 3, 0, 1, 2, 3]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3] = π [0, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [] B23) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2] B03)))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3] = π [0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3] = π [3, 0, 1, 2, 3, 0, 1, 2, 3]
    rfl

theorem cl346 : Qc 346 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3] = π [3, 0, 1, 2, 3, 0, 1, 2, 3]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3] = π [3, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3] = π [2, 3, 1, 2, 3, 0, 1, 2, 3]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3] = π [1, 2, 3, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3] Rd3)

theorem cl347 : Qc 347 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 1, 0, 1, 0] = π [2, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [0, 2, 1, 0, 1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 0, 1, 0, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 0, 1, 0, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [0, 1, 0, 1] B02) (st [2, 1, 0, 1, 2] [0, 0] [] [1, 0, 1] Rd0)))))
  · show π [1, 2, 1, 0, 1, 2, 1, 0, 1, 0] = π [2, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 1, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 1, 0, 1, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [1, 0, 1, 0] B12) (st [2, 1, 0, 1, 2] [1, 1] [] [0, 1, 0] Rd1))))
  · show π [2, 2, 1, 0, 1, 2, 1, 0, 1, 0] = π [1, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl348 : Qc 348 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [0, 3, 1, 0, 1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [0, 3, 1, 0, 1] [2, 0] [0, 2] [1, 0, 1] B02.symm) (Eq.trans (st [0, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0, 1] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 0, 1, 2, 1, 0, 1] B03) (st [3] [0, 0] [] [1, 0, 1, 2, 1, 0, 1] Rd0)))))
  · show π [1, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 1, 0, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 1, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [1, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 1, 0, 1, 0] Rd3)

theorem cl349 : Qc 349 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [2, 3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 1, 0, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 1, 0, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 1, 0, 1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [3, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl350 : Qc 350 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [2, 3, 1, 2, 1, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 2, 1, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1, 0, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 2, 1, 0, 1, 0] B13) (st [1, 2, 3] [1, 1] [] [2, 1, 0, 1, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl351 : Qc 351 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 1, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 1, 0, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 1, 0, 1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 2, 1, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 0] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 0, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 0, 1, 0] Rd2)))
  · show π [3, 3, 2, 3, 1, 2, 1, 0, 1, 0] = π [2, 3, 1, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 1, 0, 1, 0] Rd3)

theorem cl352 : Qc 352 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 0] B13)))
  · show π [3, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl

theorem cl353 : Qc 353 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 2, 1, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1, 0, 1, 0] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1, 0, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1, 0, 1, 0] Rd3)

theorem cl354 : Qc 354 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [1, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 0] B01) (Eq.trans (st [1, 0, 1, 0, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0, 1] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0, 1] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [1, 0, 1] Rd0)))))
  · show π [1, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl

theorem cl355 : Qc 355 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 0, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 0, 1, 0] Rd3)

theorem cl356 : Qc 356 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 0, 1, 0] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 0] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 0] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1, 0, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 0]
    rfl

theorem cl357 : Qc 357 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [0, 3, 2, 1, 0, 1] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [0, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0] B01.symm) (Eq.trans (st [0, 3] [2, 0] [0, 2] [1, 0, 1, 2, 1, 0] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 2, 1, 0, 1, 2, 1, 0] B03) (st [3] [0, 0] [] [2, 1, 0, 1, 2, 1, 0] Rd0)))))
  · show π [1, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 0, 1, 0] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 0, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 0, 1, 0] B02.symm) (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [0, 1, 0] B12))))
  · show π [2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [2, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 0, 1, 0] Rd3)

theorem cl358 : Qc 358 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 0, 1, 0] B02) (Eq.trans (st [2, 0, 3, 1, 0, 1] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [2, 0, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0] B01.symm) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 0, 1, 2, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 0, 1, 2, 1, 0] Rd0)))))
  · show π [1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl359 : Qc 359 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [2, 3, 0, 1, 2, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 0, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 0, 1, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl360 : Qc 360 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 0, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 0, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 0, 1, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 0, 1, 0] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 0, 1, 0] B02.symm) (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [0, 1, 0] B12)))
  · show π [3, 3, 2, 3, 0, 1, 2, 0, 1, 0] = π [2, 3, 0, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 0, 1, 0] Rd3)

theorem cl361 : Qc 361 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [1, 2, 3, 1, 2, 0, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 2, 0, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [1, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 2, 0, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 0, 1, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 2, 0, 1, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [2, 0, 1, 0] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl

theorem cl362 : Qc 362 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 2, 0, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 2, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 1, 2, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 2, 0, 1, 0] = π [2, 3, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 2, 0, 1, 0] = π [1, 2, 3, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 2, 0, 1, 0] Rd3)

theorem cl363 : Qc 363 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [1, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 0, 1, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 2, 0, 1, 0] B02) (Eq.trans (st [1, 0, 1, 2, 0, 3] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1, 0] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [2, 1, 0] Rd0)))))
  · show π [1, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [0, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 2, 0, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl

theorem cl364 : Qc 364 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 2, 0, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 2, 0, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 2, 0, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [0, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 2, 0, 1, 0] Rd3)

theorem cl365 : Qc 365 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 2, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 2, 0, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 2, 0, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 2, 0, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 0, 1, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [0, 1, 0] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 0] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 2, 0, 1, 0] = π [3, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 2, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 2, 0, 1, 0]
    rfl

theorem cl366 : Qc 366 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [1, 0] Rd0)))))
  · show π [1, 2, 1, 0, 1, 2, 3, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 0] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 0] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 0, 1, 0] = π [1, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 0, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 0]
    rfl

theorem cl367 : Qc 367 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 0] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 0] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [1, 0] Rd0)))))
  · show π [1, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [1, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 0, 1, 0] Rd3)

theorem cl368 : Qc 368 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 0, 1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    rfl

theorem cl369 : Qc 369 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 0, 1, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 0] B23) (st [3, 2] [1, 3] [3, 1] [2, 3, 2, 0, 1, 0] B13)))))
  · show π [2, 3, 2, 3, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 0, 1, 0] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 0, 1, 0] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [0, 1, 0] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 0, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 0, 1, 0] Rd3)

theorem cl370 : Qc 370 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 1, 0] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 1, 0] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0] B01) (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [1, 0] B02)))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [3, 2, 1, 0, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    rfl

theorem cl371 : Qc 371 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [2, 3, 1, 0, 1, 2, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 1, 0] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 1, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    rfl

theorem cl372 : Qc 372 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 1, 0] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0] B01) (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [1, 0] B02)))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 1, 0] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 1, 0] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 1, 0] = π [2, 3, 1, 0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 1, 0] Rd3)

theorem cl373 : Qc 373 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [1, 2, 3, 0, 1, 2, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 1, 0] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl

theorem cl374 : Qc 374 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 1, 0] = π [1, 2, 3, 0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 1, 0] Rd3)

theorem cl375 : Qc 375 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1, 0] B02) (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1, 0] B03)))
  · show π [1, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [0, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 2, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl

theorem cl376 : Qc 376 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 2, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [0, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 2, 1, 0] Rd3)

theorem cl377 : Qc 377 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 2, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 2, 1, 0] = π [2, 3, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [1, 2, 3, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0] B12.symm) (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 2, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [1, 2, 0] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 1, 2, 0] B13))))))
  · show π [2, 2, 3, 1, 2, 3, 1, 2, 1, 0] = π [3, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0]
    rfl

theorem cl378 : Qc 378 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 2, 1, 0] = π [2, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 1, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0] B03) (st [2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0] B02)))))
  · show π [1, 2, 1, 0, 1, 2, 3, 2, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 1, 0] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 2, 1, 0] = π [1, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 2, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 2, 1, 0]
    rfl

theorem cl379 : Qc 379 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2, 1, 0] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0] B03) (st [3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0] B02)))))
  · show π [1, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 2, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [1, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 2, 1, 0] Rd3)

theorem cl380 : Qc 380 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [2, 3, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 2, 1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [3, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    rfl

theorem cl381 : Qc 381 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 1, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [1, 0] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 1, 0] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 2, 1, 0] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [2, 1, 0] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 2, 1, 0] = π [2, 3, 1, 2, 3, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 2, 1, 0] Rd3)

theorem cl382 : Qc 382 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 0] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0] B02) (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0] B03)))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1, 0] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 0] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 0] B12) (Eq.trans (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 0] B13) (st [3, 2, 1, 0, 1, 2, 3] [1, 1] [] [0] Rd1))))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 1, 0] Rd3)

theorem cl383 : Qc 383 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 0] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0] B02) (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0] B03)))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    rfl

theorem cl384 : Qc 384 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    rfl

theorem cl385 : Qc 385 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 1, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 1, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [0] B13.symm) (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3, 0] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3, 0] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3, 0] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 3, 0] Rd2)))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 1, 0] Rd3)

theorem cl386 : Qc 386 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [2, 3, 2, 1, 0, 1, 2, 0]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 0] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 0] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 0] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 0] B02.symm) (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [0] B12)))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    rfl

theorem cl387 : Qc 387 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [0, 3, 2, 3, 2, 1, 0, 1] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [0, 3, 2, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2] B01.symm) (Eq.trans (st [0, 3, 2, 3] [2, 0] [0, 2] [1, 0, 1, 2] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 2, 1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 2, 1, 0, 1, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 2, 1, 0, 1, 2] B03) (st [3, 2, 3] [0, 0] [] [2, 1, 0, 1, 2] Rd0)))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 0] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 0] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 0] = π [2, 3, 2, 1, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 0] Rd3)

theorem cl388 : Qc 388 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [1, 2, 3, 1, 0, 1, 2, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 0] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl

theorem cl389 : Qc 389 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 0] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 0] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 0] = π [1, 2, 3, 1, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 0] Rd3)

theorem cl390 : Qc 390 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [1, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 0] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 0] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [1, 2, 0] Rd0))))
  · show π [1, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [0, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 0, 1, 2, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl

theorem cl391 : Qc 391 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 2, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [0, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 0] Rd3)

theorem cl392 : Qc 392 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 0] B02.symm) (Eq.trans (st [2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [0] B12) (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 0] B13))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 0] = π [3, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 0]
    rfl

theorem cl393 : Qc 393 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 2, 0] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0] B02) (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0] B03))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 2, 0] = π [2, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 0] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2, 0] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [2, 0] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 2, 0] = π [1, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 2, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 0]
    rfl

theorem cl394 : Qc 394 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2, 0] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0] B02) (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0] B03))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 2, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 2, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [1, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 2, 0] Rd3)

theorem cl395 : Qc 395 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [2, 3, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 2, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 2, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [1, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [3, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    rfl

theorem cl396 : Qc 396 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 2, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 1, 2, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 1, 2, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 2, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 0] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 1, 2] [1, 2, 1] [0] B12) (st [3, 2] [1, 3] [3, 1] [2, 3, 1, 2, 1, 0] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [2, 0] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 2, 0] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 2, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 2, 0] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 2, 0] = π [2, 3, 1, 2, 3, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 2, 0] Rd3)

theorem cl397 : Qc 397 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [3, 2, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [0, 3, 2, 1, 0, 1, 2, 3] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 2] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 0] [] [2] Rd0)))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 2, 0] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 0] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 0] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 0] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [2, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 2, 0] Rd3)

theorem cl398 : Qc 398 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [2, 3, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 2, 0] B02) (Eq.trans (st [2, 0, 3, 1, 0, 1, 2, 3] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 2] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 0] [] [2] Rd0)))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [3, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 2, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    rfl

theorem cl399 : Qc 399 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [2, 3, 0, 1, 2, 3, 2, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 2, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    rfl

theorem cl400 : Qc 400 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 2, 3, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 2, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 2, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 2, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 2, 0] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 2, 0] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 2, 0] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [2, 0] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 2, 0] = π [2, 3, 0, 1, 2, 3, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 2, 0] Rd3)

theorem cl401 : Qc 401 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [2, 3, 2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0] B02) (Eq.trans (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0] B03) (st [2, 3, 2, 1, 0, 1, 2, 3] [0, 0] [] [] Rd0)))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [3, 2, 1, 0, 1, 2, 3, 0]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 0] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    rfl

theorem cl402 : Qc 402 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [2, 3, 1, 0, 1, 2, 3, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [1, 2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    rfl

theorem cl403 : Qc 403 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0] B02) (Eq.trans (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0] B03) (st [3, 2, 3, 1, 0, 1, 2, 3] [0, 0] [] [] Rd0)))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 0] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 0] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 0] = π [2, 3, 1, 0, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 0] Rd3)

theorem cl404 : Qc 404 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 0] = π [1, 2, 3, 0, 1, 2, 3, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 0] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 0] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 0] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 0] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 0] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0] B23) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2, 0] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2, 0] B03)))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 0] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0]
    rfl

theorem cl405 : Qc 405 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 0] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 0] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 0] = π [1, 2, 3, 0, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 0] Rd3)

theorem cl406 : Qc 406 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [3, 2, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0, 1] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [1, 0, 1] B02) (st [3, 2, 1, 0, 1, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))))
  · show π [1, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [3, 2, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [1, 3, 2, 1, 0] [1, 2, 1] [2, 1, 2] [0, 1] B12.symm) (Eq.trans (st [1, 3, 2, 1] [0, 2] [2, 0] [1, 2, 0, 1] B02) (Eq.trans (st [1, 3] [2, 1, 2] [1, 2, 1] [0, 1, 2, 0, 1] B12) (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 1, 0, 1, 2, 0, 1] B13) (st [3] [1, 1] [] [2, 1, 0, 1, 2, 0, 1] Rd1)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [2, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 1, 0, 1] Rd3)

theorem cl407 : Qc 407 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [2, 3, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 1, 0, 1] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0, 1] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [1, 0, 1] B02) (st [2, 3, 1, 0, 1, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))))
  · show π [1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl408 : Qc 408 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [2, 3, 0, 1, 2, 1, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 1, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1, 0, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 1, 0, 1] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl409 : Qc 409 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 1, 0, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 1, 0, 1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 0, 1] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [0, 1] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 0, 1] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 0, 1] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 0, 1] Rd2))))
  · show π [3, 3, 2, 3, 0, 1, 2, 1, 0, 1] = π [2, 3, 0, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 1, 0, 1] Rd3)

theorem cl410 : Qc 410 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [1, 2, 3, 1, 2, 1, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 2, 1, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [1, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [0, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 2, 1, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1, 0, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 2, 1, 0, 1] B13) (st [0, 1, 2, 3] [1, 1] [] [2, 1, 0, 1] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl

theorem cl411 : Qc 411 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 2, 1, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 1, 2, 1, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 2, 1, 0, 1] = π [2, 3, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 2, 1, 0, 1] = π [1, 2, 3, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 2, 1, 0, 1] Rd3)

theorem cl412 : Qc 412 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0, 1] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0, 1] B03) (Eq.trans (st [1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0, 1] B02) (st [1, 0, 1, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))))
  · show π [1, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [0, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 2, 1, 0, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl

theorem cl413 : Qc 413 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 2, 1, 0, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1, 0, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [0, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 2, 1, 0, 1] Rd3)

theorem cl414 : Qc 414 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 2, 1, 0, 1] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1, 0, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 2, 1, 0, 1] = π [2, 3, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 0, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [1, 0, 1] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 1, 0, 1] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 2, 1, 0, 1] = π [3, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1]
    rfl

theorem cl415 : Qc 415 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 0, 1] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 0, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1] B03) (st [2, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 0, 1] = π [2, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 0, 1] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [0, 1] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 0, 1] = π [1, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 0, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1]
    rfl

theorem cl416 : Qc 416 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 0, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1] B03) (st [3, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 0, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 0, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [1, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 0, 1] Rd3)

theorem cl417 : Qc 417 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [2, 3, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 0, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [3, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    rfl

theorem cl418 : Qc 418 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 1, 0, 1] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1] B23) (st [3, 2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1] B13)))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [0, 1] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 0, 1] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 0, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 0, 1] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 0, 1] = π [2, 3, 1, 2, 3, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 0, 1] Rd3)

theorem cl419 : Qc 419 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 0, 1] B02) (Eq.trans (st [2, 0, 3, 2, 1, 0, 1] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [2, 0, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1] B01.symm) (Eq.trans (st [2, 0, 3] [2, 0] [0, 2] [1, 0, 1, 2, 1] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [0, 2, 1, 0, 1, 2, 1] B03) (st [2, 3] [0, 0] [] [2, 1, 0, 1, 2, 1] Rd0))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [3, 2, 1, 0, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    rfl

theorem cl420 : Qc 420 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [2, 3, 1, 0, 1, 2, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 0, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 0, 1] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 0, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    rfl

theorem cl421 : Qc 421 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [0, 3, 2, 3, 1, 0, 1] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [0, 3, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 0, 1, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 0, 1, 2, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 0, 1, 2, 1] Rd0))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 0, 1] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 0, 1] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 0, 1] = π [2, 3, 1, 0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 0, 1] Rd3)

theorem cl422 : Qc 422 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [1, 2, 3, 0, 1, 2, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 0, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 0, 1] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl

theorem cl423 : Qc 423 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 0, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 0, 1] = π [1, 2, 3, 0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 0, 1] Rd3)

theorem cl424 : Qc 424 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0, 1] B02) (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0, 1] B03)))
  · show π [1, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [0, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 2, 0, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [2, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl

theorem cl425 : Qc 425 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 0, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 2, 0, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 0, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [2, 3, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [0, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 2, 0, 1] Rd3)

theorem cl426 : Qc 426 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 2, 0, 1] = π [2, 3, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 0, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 0, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 2, 0, 1] = π [2, 3, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 2, 0, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 2, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 0, 1] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 1, 2] [1, 2, 1] [0, 1] B12) (st [2] [1, 3] [3, 1] [2, 3, 1, 2, 1, 0, 1] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 1, 2, 0, 1] = π [3, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 2, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 2, 0, 1]
    rfl

theorem cl427 : Qc 427 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 2, 0, 1] = π [2, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 0, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 0, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 0, 1] B02) (Eq.trans (st [2, 1, 0, 1, 2, 0, 3] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [2, 1] Rd0))))))
  · show π [1, 2, 1, 0, 1, 2, 3, 2, 0, 1] = π [2, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 0, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 0, 1] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 0, 1] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 2, 0, 1] = π [1, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 2, 0, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 2, 0, 1]
    rfl

theorem cl428 : Qc 428 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [0, 3, 1, 0, 1, 2, 3] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 2, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2, 1] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [2, 1] Rd0))))))
  · show π [1, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 0, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 2, 0, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [1, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 2, 0, 1] Rd3)

theorem cl429 : Qc 429 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [2, 3, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 0, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 2, 0, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [3, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    rfl

theorem cl430 : Qc 430 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 2, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 2, 0, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 2, 0, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 0, 1] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 0, 1] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [0, 1] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 0, 1] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 2, 0, 1] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 2, 0, 1] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [2, 0, 1] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 2, 0, 1] = π [2, 3, 1, 2, 3, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 2, 0, 1] Rd3)

theorem cl431 : Qc 431 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 0] [] [1] Rd0))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 0, 1] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [2, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 0, 1] Rd3)

theorem cl432 : Qc 432 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 0] [] [1] Rd0))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [3, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    rfl

theorem cl433 : Qc 433 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [2, 3, 0, 1, 2, 3, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 0, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    rfl

theorem cl434 : Qc 434 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 2, 3, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 0, 1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 0, 1] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 0, 1] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 0, 1] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [0, 1] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 0, 1] = π [2, 3, 0, 1, 2, 3, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 0, 1] Rd3)

theorem cl435 : Qc 435 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [2, 3, 2, 1, 0, 1, 2, 1]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 1] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [1, 2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 1] B12) (Eq.trans (st [1, 2, 1, 3, 2, 1, 0] [1, 2, 1] [2, 1, 2] [] B12.symm) (Eq.trans (st [1, 2, 1, 3, 2, 1] [0, 2] [2, 0] [1, 2] B02) (Eq.trans (st [1, 2, 1, 3] [2, 1, 2] [1, 2, 1] [0, 1, 2] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 2, 1, 0, 1, 2] B13) (st [1, 2, 3] [1, 1] [] [2, 1, 0, 1, 2] Rd1))))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    rfl

theorem cl436 : Qc 436 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 1] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 1] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01) (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [1] B02))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 1] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 1] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 1] = π [2, 3, 2, 1, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 1] Rd3)

theorem cl437 : Qc 437 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [1, 2, 3, 1, 0, 1, 2, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 1] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 1] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl

theorem cl438 : Qc 438 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 1] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 1] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 1] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 1] = π [1, 2, 3, 1, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 1] Rd3)

theorem cl439 : Qc 439 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [1, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 1] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 1] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [1, 2, 1] Rd0))))
  · show π [1, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [0, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 0, 1, 2, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl

theorem cl440 : Qc 440 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 2, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [0, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 1] Rd3)

theorem cl441 : Qc 441 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 1] = π [2, 3, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [1, 2, 3, 1, 2, 3, 0] [1, 2, 1] [2, 1, 2] [] B12.symm) (Eq.trans (st [1, 2, 3, 1, 2, 3] [0, 2] [2, 0] [1, 2] B02) (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 0, 1, 2] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0, 1, 2] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [0, 1, 2] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2] B13)))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 1] = π [3, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 1] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 1]
    rfl

theorem cl442 : Qc 442 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 2, 1] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1] B02) (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1] B03))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 2, 1] = π [2, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2, 1] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [2, 1] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 2, 1] = π [1, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 2, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 1]
    rfl

theorem cl443 : Qc 443 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1] B02) (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1] B03))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 2, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 2, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [2, 3, 1, 0, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [1, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 2, 1] Rd3)

theorem cl444 : Qc 444 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [2, 3, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 2, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [3, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    rfl

theorem cl445 : Qc 445 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [1, 3, 2, 3, 1, 2, 3] [1, 2, 1] [2, 1, 2] [] B12.symm) (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 1, 2] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 2] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [1, 2] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 1, 2] B13)))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [2, 1] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 2, 1] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 2, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 2, 1] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 2, 1] = π [2, 3, 1, 2, 3, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 2, 1] Rd3)

theorem cl446 : Qc 446 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [3, 2, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 1] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1] B02))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 2, 1] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 1] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 1] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [2, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 2, 1] Rd3)

theorem cl447 : Qc 447 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [2, 3, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2, 1] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1] B02))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [3, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 2, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    rfl

theorem cl448 : Qc 448 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [2, 3, 0, 1, 2, 3, 2, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 2, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    rfl

theorem cl449 : Qc 449 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 2, 3, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 2, 1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 2, 1] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 2, 1] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 2, 1] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [2, 1] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 2, 1] = π [2, 3, 0, 1, 2, 3, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 2, 1] Rd3)

theorem cl450 : Qc 450 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1] B02) (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1] B03))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [3, 2, 1, 0, 1, 2, 3, 1]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 1] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    rfl

theorem cl451 : Qc 451 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [2, 3, 1, 0, 1, 2, 3, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [1, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    rfl

theorem cl452 : Qc 452 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1] B02) (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1] B03))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 1] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 1] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 1] = π [2, 3, 1, 0, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 1] Rd3)

theorem cl453 : Qc 453 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 1] = π [1, 2, 3, 0, 1, 2, 3, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 1] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 1] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 1] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 1] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 1] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1] B23) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2, 1] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2, 1] B03)))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1]
    rfl

theorem cl454 : Qc 454 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 1] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 1] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 1] = π [1, 2, 3, 0, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 1] Rd3)

theorem cl455 : Qc 455 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [1, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1, 2] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2] B13) (Eq.trans (st [0, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2] B12.symm) (Eq.trans (st [0, 1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2] B02.symm) (st [0, 1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [] B12))))))
  · show π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl

theorem cl456 : Qc 456 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2] B03)
  · show π [1, 3, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1, 0, 1, 2] B13) (st [3] [1, 1] [] [2, 3, 2, 1, 0, 1, 2] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1, 0, 1, 2] = π [1, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1, 0, 1, 2] Rd3)

theorem cl457 : Qc 457 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2] B03) (Eq.trans (st [1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [] B02)))))
  · show π [1, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [0, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl

theorem cl458 : Qc 458 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1, 2] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [0, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 0, 1, 2] Rd3)

theorem cl459 : Qc 459 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 0, 1, 2] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 0, 1, 2] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1, 0, 1, 2] = π [3, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 0, 1, 2] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2]
    rfl

theorem cl460 : Qc 460 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 0, 1, 2] = π [2, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 2] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [1, 2] Rd0)))))
  · show π [1, 2, 1, 0, 1, 2, 3, 0, 1, 2] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1, 2] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 0, 1, 2] = π [1, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 0, 1, 2] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2]
    rfl

theorem cl461 : Qc 461 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 2] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [1, 2] Rd0)))))
  · show π [1, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0, 1, 2] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 0, 1, 2] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [1, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 0, 1, 2] Rd3)

theorem cl462 : Qc 462 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [2, 3, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [3, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 0, 1, 2] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    rfl

theorem cl463 : Qc 463 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 0, 1, 2] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2] B02.symm) (Eq.trans (st [3, 2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [] B12) (st [3, 2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1] B13)))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 0, 1, 2] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [0, 1, 2] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 0, 1, 2] = π [2, 3, 1, 2, 3, 0, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 0, 1, 2] Rd3)

theorem cl464 : Qc 464 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2] B02) (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2] B03)))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [3, 2, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1, 2] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2] B12) (Eq.trans (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2] B13) (st [3, 2, 1, 0, 1, 2, 3] [1, 1] [] [2] Rd1))))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [2, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 1, 2] Rd3)

theorem cl465 : Qc 465 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2] B02) (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2] B03)))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [3, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 1, 2] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    rfl

theorem cl466 : Qc 466 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [2, 3, 0, 1, 2, 3, 1, 2]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 2] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 2] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    rfl

theorem cl467 : Qc 467 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 2, 3, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 1, 2] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 1, 2] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [2] B13.symm) (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3, 2] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3, 2] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3, 2] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 3, 2] Rd2)))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 1, 2] = π [2, 3, 0, 1, 2, 3, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 1, 2] Rd3)

theorem cl468 : Qc 468 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 2] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 2] B02) (Eq.trans (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [2] B03) (st [2, 3, 2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [] B02)))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [3, 2, 1, 0, 1, 2, 3, 2]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 2] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    rfl

theorem cl469 : Qc 469 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [2, 3, 1, 0, 1, 2, 3, 2]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 2] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [1, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 2] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 2] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    rfl

theorem cl470 : Qc 470 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 2] B02) (Eq.trans (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [2] B03) (st [3, 2, 3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [] B02)))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 2] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 2] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 2] = π [2, 3, 1, 0, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 2] Rd3)

theorem cl471 : Qc 471 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 2] = π [1, 2, 3, 0, 1, 2, 3, 2]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 2] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 2] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 2] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 2] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 2] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 2] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2] B23) (Eq.trans (st [0, 1, 2, 0, 1, 3, 2, 3] [2, 2] [] [] Rd2) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3] B03))))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 2] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2]
    rfl

theorem cl472 : Qc 472 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 2] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 2] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 2] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 2] = π [1, 2, 3, 0, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 2] Rd3)

theorem cl473 : Qc 473 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [2, 3, 2, 1, 0, 1, 2, 3]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3] B02.symm) (Eq.trans (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3] B12) (st [1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [] B13))))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    rfl

theorem cl474 : Qc 474 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2, 3] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3] B01) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3] B02) (st [3, 2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [] B03)))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 3] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 3] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 3] = π [2, 3, 2, 1, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 3] Rd3)

theorem cl475 : Qc 475 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [1, 2, 3, 1, 0, 1, 2, 3]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [0, 1, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 3] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 3] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    rfl

theorem cl476 : Qc 476 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 3] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 3] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 3] = π [1, 2, 3, 1, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 3] Rd3)

theorem cl477 : Qc 477 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [3, 1, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [1, 3, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3] B03.symm) (Eq.trans (st [1, 3, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3] B02.symm) (Eq.trans (st [] [1, 3] [3, 1] [0, 1, 0, 2, 3, 1, 2, 3] B13) (Eq.trans (st [3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3] B01.symm) (Eq.trans (st [3, 0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3] B13.symm) (Eq.trans (st [3, 0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3] B12.symm) (Eq.trans (st [3, 0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3] B02) (Eq.trans (st [3, 0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [] B23) (Eq.trans (st [3, 0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2] B13) (st [3, 0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2] B03))))))))))
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [0, 1, 2, 3, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 3] Rd3)

theorem cl478 : Qc 478 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 3] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 3] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 3] B02.symm) (Eq.trans (st [2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3] B12) (Eq.trans (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 3] B13) (st [2, 3, 1, 2, 3, 0, 1, 2] [1, 3] [3, 1] [] B13)))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 3] = π [3, 1, 2, 3, 0, 1, 2, 3]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 3] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3]
    rfl

theorem cl479 : Qc 479 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [0, 3, 2, 1, 0, 1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [0, 3, 2, 1, 0, 1] [2, 0] [0, 2] [1, 0, 1] B02.symm) (Eq.trans (st [0, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0, 1] B01.symm) (Eq.trans (st [0, 3] [2, 0] [0, 2] [1, 0, 1, 2, 1, 0, 1] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [0, 2, 1, 0, 1, 2, 1, 0, 1] B03) (st [3] [0, 0] [] [2, 1, 0, 1, 2, 1, 0, 1] Rd0))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [1, 3, 2, 1, 0] [1, 2, 1] [2, 1, 2] [0, 1, 0] B12.symm) (Eq.trans (st [1, 3, 2, 1] [0, 2] [2, 0] [1, 2, 0, 1, 0] B02) (Eq.trans (st [1, 3] [2, 1, 2] [1, 2, 1] [0, 1, 2, 0, 1, 0] B12) (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 1, 0, 1, 2, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 1, 0, 1, 2, 0, 1, 0] Rd1)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0] = π [2, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 1, 0, 1, 0] Rd3)

theorem cl480 : Qc 480 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [0, 2, 3, 1, 0, 1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 0, 1, 0, 1] B02) (Eq.trans (st [2, 0, 3, 1, 0, 1] [2, 0] [0, 2] [1, 0, 1] B02.symm) (Eq.trans (st [2, 0, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0, 1] B01.symm) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 0, 1, 2, 1, 0, 1] B03) (st [2, 3] [0, 0] [] [1, 0, 1, 2, 1, 0, 1] Rd0))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl481 : Qc 481 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 1, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1, 0, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 1, 0, 1, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl482 : Qc 482 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 1, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 1, 0, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 1, 0, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 1, 0, 1, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [0, 1, 0] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 0, 1, 0] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 0, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 0, 1, 0] Rd2))))
  · show π [3, 3, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 1, 0, 1, 0] Rd3)

theorem cl483 : Qc 483 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 2, 1, 0, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 2, 1, 0, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1, 0, 1, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 2, 1, 0, 1, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [2, 1, 0, 1, 0] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl484 : Qc 484 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1, 0, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 2, 1, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 1, 2, 1, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [2, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 2, 1, 0, 1, 0] Rd3)

theorem cl485 : Qc 485 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [1, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0, 1, 0] B01) (Eq.trans (st [1, 0, 1, 0, 2, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 2, 0, 1, 0, 1] B02) (Eq.trans (st [1, 0, 1, 2, 0, 3] [2, 0] [0, 2] [1, 0, 1] B02.symm) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1, 0, 1] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [2, 1, 0, 1] Rd0))))))
  · show π [1, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 2, 1, 0, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl

theorem cl486 : Qc 486 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1, 0, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 2, 1, 0, 1, 0] Rd3)

theorem cl487 : Qc 487 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 2, 1, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1, 0, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 2, 1, 0, 1, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 0, 1, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [1, 0, 1, 0] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 1, 0, 1, 0] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 2, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl

theorem cl488 : Qc 488 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [0, 2, 1, 0, 1, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 0, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 0, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0, 1] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0, 1] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [1, 0, 1] Rd0))))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 0] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 0] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [0, 1, 0] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl

theorem cl489 : Qc 489 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [0, 3, 1, 0, 1, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 0, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 0, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0, 1] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0, 1] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [1, 0, 1] Rd0))))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 0, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 0, 1, 0] Rd3)

theorem cl490 : Qc 490 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 0, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 0, 1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl

theorem cl491 : Qc 491 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 1, 0, 1, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 0] B23) (st [3, 2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 0] B13)))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [0, 1, 0] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 0, 1, 0] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 0, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 0, 1, 0] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 0, 1, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 0, 1, 0] Rd3)

theorem cl492 : Qc 492 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 0, 1, 0] B02) (Eq.trans (st [2, 0, 3, 2, 1, 0, 1] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [2, 0, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0] B01.symm) (Eq.trans (st [2, 0, 3] [2, 0] [0, 2] [1, 0, 1, 2, 1, 0] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [0, 2, 1, 0, 1, 2, 1, 0] B03) (st [2, 3] [0, 0] [] [2, 1, 0, 1, 2, 1, 0] Rd0))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl493 : Qc 493 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 0, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 0, 1, 0] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 0, 1, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl494 : Qc 494 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [0, 3, 2, 3, 1, 0, 1] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [0, 3, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 0, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 0, 1, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 0, 1, 2, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 0, 1, 2, 1, 0] Rd0))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 0, 1, 0] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 0, 1, 0] Rd3)

theorem cl495 : Qc 495 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 0, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 0, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 0, 1, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 0, 1, 0] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl496 : Qc 496 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 0, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 0, 1, 0] Rd3)

theorem cl497 : Qc 497 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0, 1, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0, 1, 0] B02) (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0, 1, 0] B03)))
  · show π [1, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 2, 0, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl

theorem cl498 : Qc 498 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 0, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 2, 0, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 0, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 2, 0, 1, 0] Rd3)

theorem cl499 : Qc 499 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 0, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 0, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0] = π [2, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 2, 0, 1, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 2, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 0, 1, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 1, 2] [1, 2, 1] [0, 1, 0] B12) (st [2] [1, 3] [3, 1] [2, 3, 1, 2, 1, 0, 1, 0] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl

theorem cl500 : Qc 500 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 0, 1, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 0, 1, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 0, 1, 0] B02) (Eq.trans (st [2, 1, 0, 1, 2, 0, 3] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1, 0] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [2, 1, 0] Rd0))))))
  · show π [1, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 0, 1, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 0, 1, 0] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 0, 1, 0] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl

theorem cl501 : Qc 501 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [0, 3, 1, 0, 1, 2, 3] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 2, 1, 0] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2, 1, 0] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2, 1, 0] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1, 0] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [2, 1, 0] Rd0))))))
  · show π [1, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 0, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 2, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 2, 0, 1, 0] Rd3)

theorem cl502 : Qc 502 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [2, 3, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 0, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 0, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 2, 0, 1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl

theorem cl503 : Qc 503 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 2, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 2, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 2, 0, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 2, 0, 1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 2, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 0, 1, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 0, 1, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 0] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [0, 1, 0] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 0, 1, 0] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 2, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 2, 0, 1, 0] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 2, 0, 1, 0] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [2, 0, 1, 0] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 2, 0, 1, 0] = π [2, 3, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 2, 0, 1, 0] Rd3)

theorem cl504 : Qc 504 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 0] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 0] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 0] [] [1, 0] Rd0))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 0, 1, 0] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1, 0] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 0] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 0] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 0, 1, 0] Rd3)

theorem cl505 : Qc 505 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 0] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 0] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 0] [] [1, 0] Rd0))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0]
    rfl

theorem cl506 : Qc 506 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 0, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    rfl

theorem cl507 : Qc 507 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 0, 1, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 0, 1, 0] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 0, 1, 0] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 0] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [0, 1, 0] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 0, 1, 0] Rd3)

theorem cl508 : Qc 508 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 1, 0] B12) (Eq.trans (st [1, 2, 1, 3, 2, 1, 0] [1, 2, 1] [2, 1, 2] [0] B12.symm) (Eq.trans (st [1, 2, 1, 3, 2, 1] [0, 2] [2, 0] [1, 2, 0] B02) (Eq.trans (st [1, 2, 1, 3] [2, 1, 2] [1, 2, 1] [0, 1, 2, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 2, 1, 0, 1, 2, 0] B13) (st [1, 2, 3] [1, 1] [] [2, 1, 0, 1, 2, 0] Rd1))))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    rfl

theorem cl509 : Qc 509 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 1, 0] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 1, 0] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0] B01) (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [1, 0] B02))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 1, 0] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 1, 0] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 1, 0] Rd3)

theorem cl510 : Qc 510 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 1, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 1, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 1, 0] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    rfl

theorem cl511 : Qc 511 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 1, 0] Rd3)

theorem cl512 : Qc 512 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [1, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 1, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 1, 0] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 1, 0] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [1, 2, 1, 0] Rd0))))
  · show π [1, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 0, 1, 2, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl

theorem cl513 : Qc 513 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 2, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 1, 0] Rd3)

theorem cl514 : Qc 514 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [1, 2, 3, 1, 2, 3, 0] [1, 2, 1] [2, 1, 2] [0] B12.symm) (Eq.trans (st [1, 2, 3, 1, 2, 3] [0, 2] [2, 0] [1, 2, 0] B02) (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 0, 1, 2, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0, 1, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [0, 1, 2, 0] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 0] B13)))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl

theorem cl515 : Qc 515 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2, 1, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1, 0] B02) (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1, 0] B03))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [2, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2, 1, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1, 0] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2, 1, 0] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [2, 1, 0] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [1, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl

theorem cl516 : Qc 516 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1, 0] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1, 0] B02) (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1, 0] B03))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 2, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 2, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [1, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 2, 1, 0] Rd3)

theorem cl517 : Qc 517 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [2, 3, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 2, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 2, 1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl

theorem cl518 : Qc 518 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 2, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [1, 3, 2, 3, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0] B12.symm) (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 1, 2, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 2, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 2, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 0] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [1, 2, 0] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 1, 2, 0] B13)))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 2, 1, 0] = π [3, 2, 3, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [2, 1, 0] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 2, 1, 0] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 2, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 2, 1, 0] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 2, 1, 0] = π [2, 3, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 2, 1, 0] Rd3)

theorem cl519 : Qc 519 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0] B02))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 2, 1, 0] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 1, 0] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0] = π [2, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 2, 1, 0] Rd3)

theorem cl520 : Qc 520 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 2, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2, 1, 0] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0] B02))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0]
    rfl

theorem cl521 : Qc 521 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 2, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    rfl

theorem cl522 : Qc 522 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 2, 1, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 2, 1, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 2, 1, 0] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [2, 1, 0] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 2, 1, 0] Rd3)

theorem cl523 : Qc 523 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 0] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 0] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0] B02) (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0] B03))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 1, 0] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0]
    rfl

theorem cl524 : Qc 524 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 0] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 1, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    rfl

theorem cl525 : Qc 525 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 0] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0] B02) (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0] B03))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 1, 0] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 1, 0] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 1, 0] Rd3)

theorem cl526 : Qc 526 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 1, 0] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 1, 0] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 1, 0] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 1, 0] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 1, 0] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0] B23) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2, 1, 0] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0] B03)))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    rfl

theorem cl527 : Qc 527 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 1, 0] Rd3)

theorem cl528 : Qc 528 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1, 2, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 0] B13) (Eq.trans (st [0, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 0] B12.symm) (Eq.trans (st [0, 1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 0] B02.symm) (st [0, 1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [0] B12))))))
  · show π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    rfl

theorem cl529 : Qc 529 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2, 0] B03)
  · show π [1, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1, 0, 1, 2, 0] B13) (st [3] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1, 0, 1, 2, 0] Rd3)

theorem cl530 : Qc 530 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2, 0] B02) (Eq.trans (st [1, 0, 1, 2, 0, 3, 1, 0, 1] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [1, 0, 1, 2, 0, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2] B01.symm) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0, 1, 2] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [1, 0, 1, 2] Rd0))))))
  · show π [1, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl

theorem cl531 : Qc 531 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1, 2, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 0, 1, 2, 0] Rd3)

theorem cl532 : Qc 532 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 0] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 0] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 0, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl

theorem cl533 : Qc 533 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [2, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 2, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 0] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 0] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [1, 2, 0] Rd0)))))
  · show π [1, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 0] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 0] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 0, 1, 2, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl

theorem cl534 : Qc 534 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 2, 0] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 0] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 0] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 0] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [1, 2, 0] Rd0)))))
  · show π [1, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0, 1, 2, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 0, 1, 2, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 0, 1, 2, 0] Rd3)

theorem cl535 : Qc 535 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 0, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl

theorem cl536 : Qc 536 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 0, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 0, 1, 2, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 0, 1, 2, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 0, 1, 2, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 0] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 0] B02.symm) (Eq.trans (st [3, 2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [0] B12) (st [3, 2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 0] B13)))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 0] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 0, 1, 2, 0] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 0] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [0, 1, 2, 0] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 0, 1, 2, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 0, 1, 2, 0] Rd3)

theorem cl537 : Qc 537 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 2, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2, 0] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0] B02) (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0] B03)))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 2, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1, 2, 0] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2, 0] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 0] B12) (Eq.trans (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2, 0] B13) (st [3, 2, 1, 0, 1, 2, 3] [1, 1] [] [2, 0] Rd1))))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0] = π [2, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 1, 2, 0] Rd3)

theorem cl538 : Qc 538 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 2, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2, 0] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0] B02) (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0] B03)))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0]
    rfl

theorem cl539 : Qc 539 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [2, 3, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 2, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 2, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    rfl

theorem cl540 : Qc 540 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 1, 2, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 2, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 1, 2, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 1, 2, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [2, 0] B13.symm) (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3, 2, 0] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3, 2, 0] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3, 2, 0] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 3, 2, 0] Rd2)))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [2, 3, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 1, 2, 0] Rd3)

theorem cl541 : Qc 541 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 2, 0] B02) (Eq.trans (st [2, 0, 3, 2, 1, 0, 1, 2, 3] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 2] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 2] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2] B02) (Eq.trans (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2] B03) (st [2, 3, 2, 1, 0, 1, 2, 3] [0, 0] [] [2] Rd0))))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [3, 2, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 2, 0] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0]
    rfl

theorem cl542 : Qc 542 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 2, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [1, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 2, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 0] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 2, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    rfl

theorem cl543 : Qc 543 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [0, 3, 2, 3, 1, 0, 1, 2, 3] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 0, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 2] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2] B02) (Eq.trans (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2] B03) (st [3, 2, 3, 1, 0, 1, 2, 3] [0, 0] [] [2] Rd0))))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 2, 0] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 2, 0] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 2, 0] Rd3)

theorem cl544 : Qc 544 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [1, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 2, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 2, 0] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 2, 0] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 2, 0] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 2, 0] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 2, 0] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0] B23) (Eq.trans (st [0, 1, 2, 0, 1, 3, 2, 3] [2, 2] [] [0] Rd2) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 0] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 0] B03))))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 2, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2, 0] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    rfl

theorem cl545 : Qc 545 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 2, 0] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 2, 0] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 2, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [1, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 2, 0] Rd3)

theorem cl546 : Qc 546 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3, 0] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 0] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 0] B02.symm) (Eq.trans (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0] B12) (st [1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [0] B13))))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    rfl

theorem cl547 : Qc 547 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2, 3, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0] B01) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0] B02) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0] B03) (st [3, 2, 3, 2, 1, 0, 1, 2, 3] [0, 0] [] [] Rd0))))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3, 0] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 3, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 3, 0] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 3, 0] Rd3)

theorem cl548 : Qc 548 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 3, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 3, 0] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    rfl

theorem cl549 : Qc 549 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3, 0] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 3, 0] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 3, 0] Rd3)

theorem cl550 : Qc 550 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [1, 3, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 0] B03.symm) (Eq.trans (st [1, 3, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 0] B02.symm) (Eq.trans (st [] [1, 3] [3, 1] [0, 1, 0, 2, 3, 1, 2, 3, 0] B13) (Eq.trans (st [3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 0] B01.symm) (Eq.trans (st [3, 0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 0] B13.symm) (Eq.trans (st [3, 0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0] B12.symm) (Eq.trans (st [3, 0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 0] B02) (Eq.trans (st [3, 0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0] B23) (Eq.trans (st [3, 0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2, 0] B13) (st [3, 0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2, 0] B03))))))))))
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 3, 0] Rd3)

theorem cl551 : Qc 551 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 0] B02.symm) (Eq.trans (st [2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 0] B12) (Eq.trans (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 3, 0] B13) (st [2, 3, 1, 2, 3, 0, 1, 2] [1, 3] [3, 1] [0] B13)))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 3, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0]
    rfl

theorem cl552 : Qc 552 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 1, 0, 1] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 1, 0, 1] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0, 1] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [1, 0, 1] B02) (st [2, 3, 2, 1, 0, 1, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [3, 2, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl553 : Qc 553 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [2, 3, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 1, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 1, 0, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 1, 0, 1] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 1, 0, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl554 : Qc 554 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 1, 0, 1] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0, 1] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [1, 0, 1] B02) (st [3, 2, 3, 1, 0, 1, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 1, 0, 1] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 1, 0, 1] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [2, 3, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 1, 0, 1] Rd3)

theorem cl555 : Qc 555 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 1, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 1, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1, 0, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 1, 0, 1] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl556 : Qc 556 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 1, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 1, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 1, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 1, 0, 1] Rd3)

theorem cl557 : Qc 557 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1, 0, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1, 0, 1] B02) (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1, 0, 1] B03)))
  · show π [1, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 2, 1, 0, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl

theorem cl558 : Qc 558 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 1, 0, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 2, 1, 0, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 1, 0, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 2, 1, 0, 1] Rd3)

theorem cl559 : Qc 559 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1] = π [2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 1, 0, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1, 0, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1] = π [2, 3, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [1, 2, 3, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1] B12.symm) (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 2, 0, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 2, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 0, 1] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [1, 2, 0, 1] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 1, 2, 0, 1] B13))))))
  · show π [2, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl

theorem cl560 : Qc 560 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 1, 0, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0, 1] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0, 1] B03) (Eq.trans (st [2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0, 1] B02) (st [2, 1, 0, 1, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))))))
  · show π [1, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 1, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [1, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl

theorem cl561 : Qc 561 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0, 1] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0, 1] B03) (Eq.trans (st [3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0, 1] B02) (st [3, 1, 0, 1, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))))))
  · show π [1, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 1, 0, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 2, 1, 0, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [1, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 2, 1, 0, 1] Rd3)

theorem cl562 : Qc 562 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [2, 3, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 2, 1, 0, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl

theorem cl563 : Qc 563 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 2, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1, 0, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 2, 1, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 1, 0, 1] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 0, 1] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [1, 0, 1] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 1, 0, 1] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 2, 1, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 2, 1, 0, 1] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 2, 1, 0, 1] = π [2, 3, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 2, 1, 0, 1] Rd3)

theorem cl564 : Qc 564 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1, 0, 1] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1] B12) (Eq.trans (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 0, 1] B13) (st [3, 2, 1, 0, 1, 2, 3] [1, 1] [] [0, 1] Rd1))))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1] = π [2, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 1, 0, 1] Rd3)

theorem cl565 : Qc 565 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 0, 1] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [] B01))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1]
    rfl

theorem cl566 : Qc 566 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [2, 3, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 0, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    rfl

theorem cl567 : Qc 567 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 1, 0, 1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 1, 0, 1] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [0, 1] B13.symm) (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3, 0, 1] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3, 0, 1] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3, 0, 1] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 3, 0, 1] Rd2)))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [2, 3, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 1, 0, 1] Rd3)

theorem cl568 : Qc 568 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 0, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 0, 1] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 0, 1] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 0, 1] B02.symm) (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [0, 1] B12)))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    rfl

theorem cl569 : Qc 569 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [0, 3, 2, 3, 2, 1, 0, 1] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [0, 3, 2, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1] B01.symm) (Eq.trans (st [0, 3, 2, 3] [2, 0] [0, 2] [1, 0, 1, 2, 1] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 2, 1, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 2, 1, 0, 1, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 2, 1, 0, 1, 2, 1] B03) (st [3, 2, 3] [0, 0] [] [2, 1, 0, 1, 2, 1] Rd0)))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 0, 1] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 0, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 0, 1] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 0, 1] Rd3)

theorem cl570 : Qc 570 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 0, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 0, 1] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 0, 1] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    rfl

theorem cl571 : Qc 571 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 0, 1] Rd3)

theorem cl572 : Qc 572 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [1, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 0, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 0, 1] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 0, 1] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [1, 2, 0, 1] Rd0))))
  · show π [1, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 0, 1, 2, 0, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl

theorem cl573 : Qc 573 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 0, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 0, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 2, 0, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 0, 1] Rd3)

theorem cl574 : Qc 574 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 0, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 0, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 0, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 0, 1] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 0, 1] B02.symm) (Eq.trans (st [2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [0, 1] B12) (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 0, 1] B13))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl

theorem cl575 : Qc 575 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2, 0, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0, 1] B02) (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0, 1] B03))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [2, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2, 0, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 0, 1] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2, 0, 1] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [2, 0, 1] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [1, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl

theorem cl576 : Qc 576 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2, 0, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0, 1] B02) (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0, 1] B03))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 2, 0, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 2, 0, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [1, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 2, 0, 1] Rd3)

theorem cl577 : Qc 577 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [2, 3, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 2, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 0, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 2, 0, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl

theorem cl578 : Qc 578 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 2, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 0, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 0, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 2, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 1, 2, 0, 1] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 1, 2, 0, 1] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 2, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 0, 1] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 1, 2] [1, 2, 1] [0, 1] B12) (st [3, 2] [1, 3] [3, 1] [2, 3, 1, 2, 1, 0, 1] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 2, 0, 1] = π [3, 2, 3, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [2, 0, 1] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 2, 0, 1] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 2, 0, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 2, 0, 1] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 2, 0, 1] = π [2, 3, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 2, 0, 1] Rd3)

theorem cl579 : Qc 579 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [0, 3, 2, 1, 0, 1, 2, 3] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 2, 1] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2, 1] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2, 1] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 0] [] [2, 1] Rd0)))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 2, 0, 1] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 0, 1] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 0, 1] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 0, 1] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1] = π [2, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 2, 0, 1] Rd3)

theorem cl580 : Qc 580 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 2, 0, 1] B02) (Eq.trans (st [2, 0, 3, 1, 0, 1, 2, 3] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 2, 1] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2, 1] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2, 1] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 0] [] [2, 1] Rd0)))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1]
    rfl

theorem cl581 : Qc 581 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 2, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2, 0, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2, 0, 1] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    rfl

theorem cl582 : Qc 582 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 2, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 0, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 2, 0, 1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 2, 0, 1] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 2, 0, 1] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 2, 0, 1] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 2, 0, 1] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [2, 0, 1] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 2, 0, 1] Rd3)

theorem cl583 : Qc 583 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 1] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1] B02) (Eq.trans (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1] B03) (st [2, 3, 2, 1, 0, 1, 2, 3] [0, 0] [] [1] Rd0)))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 0, 1] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1]
    rfl

theorem cl584 : Qc 584 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 0, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0, 1] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 0, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    rfl

theorem cl585 : Qc 585 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1] B02) (Eq.trans (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1] B03) (st [3, 2, 3, 1, 0, 1, 2, 3] [0, 0] [] [1] Rd0)))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 0, 1] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 0, 1] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 0, 1] Rd3)

theorem cl586 : Qc 586 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 0, 1] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 0, 1] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 0, 1] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 0, 1] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1] B23) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2, 0, 1] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2, 0, 1] B03)))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 0, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    rfl

theorem cl587 : Qc 587 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 0, 1] Rd3)

theorem cl588 : Qc 588 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [0, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1, 2, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 1] B12) (Eq.trans (st [0, 1, 2, 1, 3, 2, 1, 0] [1, 2, 1] [2, 1, 2] [] B12.symm) (Eq.trans (st [0, 1, 2, 1, 3, 2, 1] [0, 2] [2, 0] [1, 2] B02) (Eq.trans (st [0, 1, 2, 1, 3] [2, 1, 2] [1, 2, 1] [0, 1, 2] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 2, 1, 0, 1, 2] B13) (st [0, 1, 2, 3] [1, 1] [] [2, 1, 0, 1, 2] Rd1)))))))
  · show π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    rfl

theorem cl589 : Qc 589 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2, 1] B03)
  · show π [1, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1, 0, 1, 2, 1] B13) (st [3] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1, 0, 1, 2, 1] Rd3)

theorem cl590 : Qc 590 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2, 1] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2, 1] B03) (Eq.trans (st [1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01) (st [1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [1] B02)))))
  · show π [1, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl

theorem cl591 : Qc 591 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1, 2, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 0, 1, 2, 1] Rd3)

theorem cl592 : Qc 592 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 1] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 1] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 0, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl

theorem cl593 : Qc 593 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [2, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 2, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 1] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 1] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [1, 2, 1] Rd0)))))
  · show π [1, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1, 2, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 1] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 0, 1, 2, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl

theorem cl594 : Qc 594 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 1] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 1] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [1, 2, 1] Rd0)))))
  · show π [1, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0, 1, 2, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 0, 1, 2, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 0, 1, 2, 1] Rd3)

theorem cl595 : Qc 595 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 0, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl

theorem cl596 : Qc 596 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 0, 1, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 0, 1, 2, 1] = π [3, 2, 3, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [1, 3, 2, 3, 1, 2, 3, 0] [1, 2, 1] [2, 1, 2] [] B12.symm) (Eq.trans (st [1, 3, 2, 3, 1, 2, 3] [0, 2] [2, 0] [1, 2] B02) (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 0, 1, 2] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 0, 1, 2] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0, 1, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [0, 1, 2] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 0, 1, 2] B13))))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 1] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 0, 1, 2, 1] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [0, 1, 2, 1] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 0, 1, 2, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 0, 1, 2, 1] Rd3)

theorem cl597 : Qc 597 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2, 1] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1] B02) (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1] B03)))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 2, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1, 2, 1] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2, 1] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1] B12) (Eq.trans (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2, 1] B13) (st [3, 2, 1, 0, 1, 2, 3] [1, 1] [] [2, 1] Rd1))))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1] = π [2, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 1, 2, 1] Rd3)

theorem cl598 : Qc 598 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2, 1] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1] B02) (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1] B03)))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1]
    rfl

theorem cl599 : Qc 599 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 2, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 2, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 1] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    rfl

theorem cl600 : Qc 600 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 1, 2, 1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 1, 2, 1] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [2, 1] B13.symm) (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3, 2, 1] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3, 2, 1] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3, 2, 1] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 3, 2, 1] Rd2)))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 1, 2, 1] Rd3)

theorem cl601 : Qc 601 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 2, 1] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 1] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1] B02) (Eq.trans (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1] B03) (st [2, 3, 2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1] B02)))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [3, 2, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 2, 1] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1]
    rfl

theorem cl602 : Qc 602 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 2, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [1, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 2, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 1] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 2, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    rfl

theorem cl603 : Qc 603 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2, 1] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1] B02) (Eq.trans (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1] B03) (st [3, 2, 3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1] B02)))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 2, 1] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 2, 1] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 2, 1] Rd3)

theorem cl604 : Qc 604 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [1, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 2, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 2, 1] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 2, 1] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 2, 1] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 2, 1] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 2, 1] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1] B23) (Eq.trans (st [0, 1, 2, 0, 1, 3, 2, 3] [2, 2] [] [1] Rd2) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 1] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 1] B03))))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 2, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    rfl

theorem cl605 : Qc 605 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 2, 1] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 2, 1] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 2, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [1, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 2, 1] Rd3)

theorem cl606 : Qc 606 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3, 1] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1] B02.symm) (Eq.trans (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1] B12) (Eq.trans (st [1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1] B13) (st [1, 2, 3, 2, 1, 0, 1, 2, 3] [1, 1] [] [] Rd1)))))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    rfl

theorem cl607 : Qc 607 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2, 3, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1] B01) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1] B02) (st [3, 2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1] B03)))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3, 1] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 3, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 3, 1] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 3, 1] Rd3)

theorem cl608 : Qc 608 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 3, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 3, 1] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    rfl

theorem cl609 : Qc 609 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3, 1] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 3, 1] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 3, 1] Rd3)

theorem cl610 : Qc 610 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [1, 3, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 1] B03.symm) (Eq.trans (st [1, 3, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 1] B02.symm) (Eq.trans (st [] [1, 3] [3, 1] [0, 1, 0, 2, 3, 1, 2, 3, 1] B13) (Eq.trans (st [3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 1] B01.symm) (Eq.trans (st [3, 0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 1] B13.symm) (Eq.trans (st [3, 0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1] B12.symm) (Eq.trans (st [3, 0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 1] B02) (Eq.trans (st [3, 0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1] B23) (Eq.trans (st [3, 0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2, 1] B13) (st [3, 0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2, 1] B03))))))))))
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 3, 1] Rd3)

theorem cl611 : Qc 611 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3, 1] B12.symm) (Eq.trans (st [2, 1, 2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [] B13.symm) (Eq.trans (st [2, 1, 2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3] B12.symm) (Eq.trans (st [2, 1, 2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3] B02) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [0, 1, 2, 3] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3] B13))))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 3, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1]
    rfl

theorem cl612 : Qc 612 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0, 1, 2] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2] B03) (Eq.trans (st [1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2] B02) (Eq.trans (st [1, 0, 1, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [1, 0, 1, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [] B02))))))
  · show π [1, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [0, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 2, 1, 0, 1, 2] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl

theorem cl613 : Qc 613 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0, 1, 2] B03) (st [3] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1, 0, 1, 2] B13)
  · show π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [0, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 2, 1, 0, 1, 2] Rd3)

theorem cl614 : Qc 614 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1, 0, 1, 2] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2] B03))
  · show π [1, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2] = π [2, 3, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 0, 1, 2] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 0, 1, 2] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [1, 0, 1, 2] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 2, 1, 0, 1, 2] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl

theorem cl615 : Qc 615 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 0, 1, 2] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2] B03) (Eq.trans (st [2, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [2, 1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [] B02))))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [2, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 0, 1, 2] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [0, 1, 2] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [1, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 0, 1, 2] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl

theorem cl616 : Qc 616 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2] B03) (Eq.trans (st [3, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [3, 1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [] B02))))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 0, 1, 2] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [1, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 0, 1, 2] Rd3)

theorem cl617 : Qc 617 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [2, 3, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 0, 1, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 0, 1, 2] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl

theorem cl618 : Qc 618 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 1, 0, 1, 2] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2] B23) (st [3, 2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2] B13)))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2] = π [3, 2, 3, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [0, 1, 2] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 0, 1, 2] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 0, 1, 2] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 0, 1, 2] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2] = π [2, 3, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 0, 1, 2] Rd3)

theorem cl619 : Qc 619 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 2, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 2] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 0] [] [1, 2] Rd0))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 0, 1, 2] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2] = π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2] = π [2, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 0, 1, 2] Rd3)

theorem cl620 : Qc 620 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [2, 3, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0, 1, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 2] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 0] [] [1, 2] Rd0))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 0, 1, 2] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2]
    rfl

theorem cl621 : Qc 621 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [2, 3, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 0, 1, 2] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 0, 1, 2] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 2] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    rfl

theorem cl622 : Qc 622 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 0, 1, 2] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 0, 1, 2] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [2, 3, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 0, 1, 2] Rd3)

theorem cl623 : Qc 623 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 1, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 2] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2] B02) (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2] B03))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [3, 2, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 1, 2] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2]
    rfl

theorem cl624 : Qc 624 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [2, 3, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 1, 2] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 1, 2] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 2] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 1, 2] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    rfl

theorem cl625 : Qc 625 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2] B02) (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2] B03))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 1, 2] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 1, 2] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [2, 3, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 1, 2] Rd3)

theorem cl626 : Qc 626 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 1, 2] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 1, 2] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 1, 2] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 1, 2] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 1, 2] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 2] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 1, 2] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2] B23) (Eq.trans (st [0, 1, 2, 0, 1, 3, 2, 3] [2, 1, 2] [1, 2, 1] [] B12) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 1, 2, 1] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1] B03))))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 1, 2] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 2] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    rfl

theorem cl627 : Qc 627 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 1, 2] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 1, 2] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 2] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 1, 2] Rd3)

theorem cl628 : Qc 628 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [2, 3, 2, 1, 0, 1, 2, 3, 2]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3, 2] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3, 2] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 2] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 2] B02.symm) (Eq.trans (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2] B12) (st [1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [2] B13))))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    rfl

theorem cl629 : Qc 629 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2, 3, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 2] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2] B01) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 2] B02) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [2] B03) (st [3, 2, 3, 2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [] B02))))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3, 2] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [3, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 3, 2] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 3, 2] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [2, 3, 2, 1, 0, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 3, 2] Rd3)

theorem cl630 : Qc 630 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3, 2] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 3, 2] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 2] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 3, 2] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    rfl

theorem cl631 : Qc 631 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3, 2] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 3, 2] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 2] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 3, 2] Rd3)

theorem cl632 : Qc 632 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3, 2] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 2] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 0, 1, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [1, 3, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 2] B03.symm) (Eq.trans (st [1, 3, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 2] B02.symm) (Eq.trans (st [] [1, 3] [3, 1] [0, 1, 0, 2, 3, 1, 2, 3, 2] B13) (Eq.trans (st [3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 2] B01.symm) (Eq.trans (st [3, 0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 2] B13.symm) (Eq.trans (st [3, 0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2] B12.symm) (Eq.trans (st [3, 0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 2] B02) (Eq.trans (st [3, 0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2] B23) (Eq.trans (st [3, 0, 1, 2, 0, 1, 3, 2, 3] [2, 2] [] [] Rd2) (Eq.trans (st [3, 0, 1, 2, 0] [1, 3] [3, 1] [2, 3] B13) (st [3, 0, 1, 2] [0, 3] [3, 0] [1, 2, 3] B03)))))))))))
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 3, 2] Rd3)

theorem cl633 : Qc 633 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3, 2] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 2] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3, 2] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3, 2] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 2] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 2] B02.symm) (Eq.trans (st [2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 2] B12) (Eq.trans (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 3, 2] B13) (st [2, 3, 1, 2, 3, 0, 1, 2] [1, 3] [3, 1] [2] B13)))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 3, 2] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2]
    rfl

theorem cl634 : Qc 634 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2, 3] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1, 2, 3] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3] B13) (Eq.trans (st [0, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3] B12.symm) (Eq.trans (st [0, 1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3] B02.symm) (Eq.trans (st [0, 1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3] B12) (st [0, 1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [] B13)))))))
  · show π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    rfl

theorem cl635 : Qc 635 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2, 3] B03)
  · show π [1, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1, 0, 1, 2, 3] B13) (st [3] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1, 0, 1, 2, 3] Rd3)

theorem cl636 : Qc 636 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2, 3] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3] B03) (Eq.trans (st [1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3] B01) (Eq.trans (st [1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3] B02) (st [1, 0, 1, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [] B03))))))
  · show π [1, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2, 3] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [2, 1, 0, 1, 2] [3, 1] [1, 3] [0, 1, 2, 3] B13.symm) (Eq.trans (st [2, 1, 0, 1, 2, 1] [3, 0] [0, 3] [1, 2, 3] B03.symm) (Eq.trans (st [2, 1, 0] [1, 2, 1] [2, 1, 2] [0, 3, 1, 2, 3] B12.symm) (Eq.trans (st [2, 1] [0, 2] [2, 0] [1, 2, 0, 3, 1, 2, 3] B02) (Eq.trans (st [2, 1, 2, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3] B02.symm) (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [0, 1, 0, 2, 3, 1, 2, 3] B12) (Eq.trans (st [1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3] B01.symm) (Eq.trans (st [1] [2, 0] [0, 2] [1, 0, 1, 2, 3, 1, 2, 3] B02.symm) (Eq.trans (st [1, 0, 2, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3] B13.symm) (Eq.trans (st [1, 0, 2, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3] B12.symm) (Eq.trans (st [1, 0, 2, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3] B02) (Eq.trans (st [1, 0] [2, 1, 2] [1, 2, 1] [0, 1, 2, 3, 2, 3] B12) (Eq.trans (st [1, 0, 1, 2, 1, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [] B23) (Eq.trans (st [1, 0, 1, 2, 1, 0] [1, 3] [3, 1] [2, 3, 2] B13) (Eq.trans (st [1, 0, 1, 2, 1] [0, 3] [3, 0] [1, 2, 3, 2] B03) (st [1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2] B13))))))))))))))))
  · show π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    rfl

theorem cl637 : Qc 637 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2, 3] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1, 2, 3] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 0, 1, 2, 3] Rd3)

theorem cl638 : Qc 638 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2, 3] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2, 3] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2, 3] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 0, 1, 2, 3] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3]
    rfl

theorem cl639 : Qc 639 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [2, 3, 1, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2, 3] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [3, 0, 1, 2, 3, 0, 1, 2, 3]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 0, 1, 2, 3] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
    rfl

theorem cl640 : Qc 640 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 0, 1, 2, 3] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 0, 1, 2, 3] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 3] B02.symm) (Eq.trans (st [3, 2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3] B12) (Eq.trans (st [3, 2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 3] B13) (st [3, 2, 3, 1, 2, 3, 0, 1, 2] [1, 3] [3, 1] [] B13))))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 0, 1, 2, 3] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3] = π [2, 3, 1, 2, 3, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 0, 1, 2, 3] Rd3)

theorem cl641 : Qc 641 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [0, 2, 3, 2, 1, 0, 1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 0, 1, 0, 1] B02) (Eq.trans (st [2, 0, 3, 2, 1, 0, 1] [2, 0] [0, 2] [1, 0, 1] B02.symm) (Eq.trans (st [2, 0, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0, 1] B01.symm) (Eq.trans (st [2, 0, 3] [2, 0] [0, 2] [1, 0, 1, 2, 1, 0, 1] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [0, 2, 1, 0, 1, 2, 1, 0, 1] B03) (st [2, 3] [0, 0] [] [2, 1, 0, 1, 2, 1, 0, 1] Rd0)))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl642 : Qc 642 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 1, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 1, 0, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 1, 0, 1, 0] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 1, 0, 1, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl643 : Qc 643 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [0, 3, 2, 3, 1, 0, 1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [0, 3, 2, 3, 1, 0, 1] [2, 0] [0, 2] [1, 0, 1] B02.symm) (Eq.trans (st [0, 3, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0, 1] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 0, 1, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 0, 1, 2, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 0, 1, 2, 1, 0, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 0, 1, 2, 1, 0, 1] Rd0)))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 1, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 1, 0, 1, 0] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 1, 0, 1, 0] Rd3)

theorem cl644 : Qc 644 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 1, 0, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 1, 0, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1, 0, 1, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 1, 0, 1, 0] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl645 : Qc 645 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 1, 0, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 1, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 1, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 1, 0, 1, 0] Rd3)

theorem cl646 : Qc 646 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1, 0, 1, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1, 0, 1, 0] B02) (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1, 0, 1, 0] B03)))
  · show π [1, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 2, 1, 0, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl647 : Qc 647 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 1, 0, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 2, 1, 0, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 1, 0, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 2, 1, 0, 1, 0] Rd3)

theorem cl648 : Qc 648 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 1, 0, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1, 0, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [2, 3, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [1, 2, 3, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 0] B12.symm) (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 2, 0, 1, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 2, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 0, 1, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [1, 2, 0, 1, 0] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 1, 2, 0, 1, 0] B13))))))
  · show π [2, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 2, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    rfl

theorem cl649 : Qc 649 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [0, 2, 1, 0, 1, 2, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 0, 1, 0, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 0, 1, 0, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 0, 1, 0, 1] B02) (Eq.trans (st [2, 1, 0, 1, 2, 0, 3] [2, 0] [0, 2] [1, 0, 1] B02.symm) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1, 0, 1] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [2, 1, 0, 1] Rd0)))))))
  · show π [1, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 1, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 0] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 0] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 2, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl

theorem cl650 : Qc 650 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [0, 3, 1, 0, 1, 2, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [0, 3, 1, 0, 1, 2, 3] [2, 0] [0, 2] [1, 0, 1] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2, 1, 0, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2, 1, 0, 1] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1, 0, 1] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [2, 1, 0, 1] Rd0)))))))
  · show π [1, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 1, 0, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 2, 1, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 2, 1, 0, 1, 0] Rd3)

theorem cl651 : Qc 651 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 1, 0, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 2, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    rfl

theorem cl652 : Qc 652 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 2, 1, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1, 0, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 1, 0, 1, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 0, 1, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 0, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 0] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [1, 0, 1, 0] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 1, 0, 1, 0] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 2, 1, 0, 1, 0] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 0] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 0] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 0] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 2, 1, 0, 1, 0] Rd3)

theorem cl653 : Qc 653 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [0, 3, 2, 1, 0, 1, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 0, 1] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0, 1] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0, 1] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 0] [] [1, 0, 1] Rd0)))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1, 0, 1, 0] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 0, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 0] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 0] B12) (Eq.trans (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 0] B13) (st [3, 2, 1, 0, 1, 2, 3] [1, 1] [] [0, 1, 0] Rd1))))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 1, 0, 1, 0] Rd3)

theorem cl654 : Qc 654 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [0, 2, 3, 1, 0, 1, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [] B01.symm) (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 0, 1] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 0, 1] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0, 1] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0, 1] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 0] [] [1, 0, 1] Rd0)))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 1, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl

theorem cl655 : Qc 655 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 0, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0]
    rfl

theorem cl656 : Qc 656 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 1, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 0, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 1, 0, 1, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 1, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [0, 1, 0] B13.symm) (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3, 0, 1, 0] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3, 0, 1, 0] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3, 0, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 3, 0, 1, 0] Rd2)))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 1, 0, 1, 0] Rd3)

theorem cl657 : Qc 657 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 0, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 0, 1, 0] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 0, 1, 0] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 0, 1, 0] B02.symm) (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [0, 1, 0] B12)))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl658 : Qc 658 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [0, 3, 2, 3, 2, 1, 0, 1] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [0, 3, 2, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0] B01.symm) (Eq.trans (st [0, 3, 2, 3] [2, 0] [0, 2] [1, 0, 1, 2, 1, 0] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 2, 1, 0, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 2, 1, 0, 1, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 2, 1, 0, 1, 2, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [2, 1, 0, 1, 2, 1, 0] Rd0)))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 0, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 0, 1, 0] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 0, 1, 0] Rd3)

theorem cl659 : Qc 659 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 0, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 0, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 0, 1, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 0, 1, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 0, 1, 0] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl660 : Qc 660 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 0, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 0, 1, 0] Rd3)

theorem cl661 : Qc 661 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [1, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 0, 1, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 0, 1, 0] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 0, 1, 0] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [1, 2, 0, 1, 0] Rd0))))
  · show π [1, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 0, 1, 2, 0, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl662 : Qc 662 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 0, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 0, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 2, 0, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 0, 1, 0] Rd3)

theorem cl663 : Qc 663 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 0, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 0, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 0, 1, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 0, 1, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 0, 1, 0] B02.symm) (Eq.trans (st [2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [0, 1, 0] B12) (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 0, 1, 0] B13))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    rfl

theorem cl664 : Qc 664 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2, 0, 1, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0, 1, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0, 1, 0] B02) (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0, 1, 0] B03))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2, 0, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2, 0, 1, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 0, 1, 0] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2, 0, 1, 0] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [2, 0, 1, 0] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [1, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl

theorem cl665 : Qc 665 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2, 0, 1, 0] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0, 1, 0] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0, 1, 0] B02) (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0, 1, 0] B03))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 2, 0, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 2, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [1, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 2, 0, 1, 0] Rd3)

theorem cl666 : Qc 666 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [2, 3, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 2, 0, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 0, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 2, 0, 1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    rfl

theorem cl667 : Qc 667 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 2, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 0, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 0, 1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 1, 2, 0, 1, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 1, 2, 0, 1, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 2, 0, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 0, 1, 0] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 1, 2] [1, 2, 1] [0, 1, 0] B12) (st [3, 2] [1, 3] [3, 1] [2, 3, 1, 2, 1, 0, 1, 0] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [2, 0, 1, 0] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 2, 0, 1, 0] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 2, 0, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 2, 0, 1, 0] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0] = π [2, 3, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 2, 0, 1, 0] Rd3)

theorem cl668 : Qc 668 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [0, 3, 2, 1, 0, 1, 2, 3] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2, 1, 0] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2, 1, 0] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1, 0] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 0] [] [2, 1, 0] Rd0)))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 2, 0, 1, 0] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 0, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 0, 1, 0] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 0, 1, 0] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 0, 1, 0] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [2, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 2, 0, 1, 0] Rd3)

theorem cl669 : Qc 669 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 2, 0, 1, 0] B02) (Eq.trans (st [2, 0, 3, 1, 0, 1, 2, 3] [2, 0] [0, 2] [1, 0] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 2, 1, 0] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2, 1, 0] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2, 1, 0] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1, 0] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 0] [] [2, 1, 0] Rd0)))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 2, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl

theorem cl670 : Qc 670 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 2, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2, 0, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2, 0, 1, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0]
    rfl

theorem cl671 : Qc 671 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 2, 3, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 2, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 0, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 0, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 2, 0, 1, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 2, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 2, 0, 1, 0] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 2, 0, 1, 0] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 2, 0, 1, 0] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [2, 0, 1, 0] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0] = π [2, 3, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 2, 0, 1, 0] Rd3)

theorem cl672 : Qc 672 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 0, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 1, 0] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 0] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 0] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0] B02) (Eq.trans (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0] B03) (st [2, 3, 2, 1, 0, 1, 2, 3] [0, 0] [] [1, 0] Rd0)))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 0, 1, 0] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0]
    rfl

theorem cl673 : Qc 673 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 0, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 0, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0, 1, 0] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 0, 1, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0]
    rfl

theorem cl674 : Qc 674 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 0, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 0] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 0] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0] B02) (Eq.trans (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0] B03) (st [3, 2, 3, 1, 0, 1, 2, 3] [0, 0] [] [1, 0] Rd0)))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 0, 1, 0] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 0, 1, 0] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 0, 1, 0] Rd3)

theorem cl675 : Qc 675 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 0, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 0, 1, 0] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 0, 1, 0] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 0, 1, 0] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 0] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 0] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 0, 1, 0] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 0] B23) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2, 0, 1, 0] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2, 0, 1, 0] B03)))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 0, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 0, 1, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 0] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    rfl

theorem cl676 : Qc 676 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 0, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 0, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 0, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 0, 1, 0] Rd3)

theorem cl677 : Qc 677 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1, 2, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 1, 0] B12) (Eq.trans (st [0, 1, 2, 1, 3, 2, 1, 0] [1, 2, 1] [2, 1, 2] [0] B12.symm) (Eq.trans (st [0, 1, 2, 1, 3, 2, 1] [0, 2] [2, 0] [1, 2, 0] B02) (Eq.trans (st [0, 1, 2, 1, 3] [2, 1, 2] [1, 2, 1] [0, 1, 2, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 2, 1, 0, 1, 2, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [2, 1, 0, 1, 2, 0] Rd1)))))))
  · show π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    rfl

theorem cl678 : Qc 678 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1, 0, 1, 2, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1, 0, 1, 2, 1, 0] Rd3)

theorem cl679 : Qc 679 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2, 1, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2, 1, 0] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2, 1, 0] B03) (Eq.trans (st [1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0] B01) (st [1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [1, 0] B02)))))
  · show π [1, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2, 1, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    rfl

theorem cl680 : Qc 680 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1, 2, 1, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 0, 1, 2, 1, 0] Rd3)

theorem cl681 : Qc 681 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2, 1, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 1, 0] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 1, 0] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 0, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    rfl

theorem cl682 : Qc 682 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 2, 1, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 1, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 1, 0] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 1, 0] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [1, 2, 1, 0] Rd0)))))
  · show π [1, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1, 2, 1, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 1, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1, 0] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 1, 0] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 0, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl

theorem cl683 : Qc 683 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 1, 0] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 1, 0] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 1, 0] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [1, 2, 1, 0] Rd0)))))
  · show π [1, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0, 1, 2, 1, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 0, 1, 2, 1, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 0, 1, 2, 1, 0] Rd3)

theorem cl684 : Qc 684 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 1, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2, 1, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 0, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    rfl

theorem cl685 : Qc 685 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 0, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 1, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 1, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [1, 3, 2, 3, 1, 2, 3, 0] [1, 2, 1] [2, 1, 2] [0] B12.symm) (Eq.trans (st [1, 3, 2, 3, 1, 2, 3] [0, 2] [2, 0] [1, 2, 0] B02) (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 0, 1, 2, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 0, 1, 2, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0, 1, 2, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 0] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [0, 1, 2, 0] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 0] B13))))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 0, 1, 2, 1, 0] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1, 0] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [0, 1, 2, 1, 0] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 0, 1, 2, 1, 0] Rd3)

theorem cl686 : Qc 686 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1, 0] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1, 0] B02) (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1, 0] B03)))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1, 2, 1, 0] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2, 1, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2, 1, 0] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1, 0] B12) (Eq.trans (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2, 1, 0] B13) (st [3, 2, 1, 0, 1, 2, 3] [1, 1] [] [2, 1, 0] Rd1))))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [2, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 1, 2, 1, 0] Rd3)

theorem cl687 : Qc 687 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 2, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2, 1, 0] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1, 0] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1, 0] B02) (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1, 0] B03)))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 1, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl

theorem cl688 : Qc 688 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 2, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 2, 1, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 1, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0]
    rfl

theorem cl689 : Qc 689 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 2, 3, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 1, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 1, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 1, 2, 1, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 1, 2, 1, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [2, 1, 0] B13.symm) (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3, 2, 1, 0] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3, 2, 1, 0] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3, 2, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 3, 2, 1, 0] Rd2)))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0] = π [2, 3, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 1, 2, 1, 0] Rd3)

theorem cl690 : Qc 690 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 2, 1, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 2, 1, 0] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 1, 0] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0] B02) (Eq.trans (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0] B03) (st [2, 3, 2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0] B02)))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 2, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 2, 1, 0] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0]
    rfl

theorem cl691 : Qc 691 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 2, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 2, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 1, 0] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 2, 1, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0]
    rfl

theorem cl692 : Qc 692 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 2, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 2, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2, 1, 0] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0] B02) (Eq.trans (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0] B03) (st [3, 2, 3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0] B02)))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 2, 1, 0] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 2, 1, 0] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0] = π [2, 3, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 2, 1, 0] Rd3)

theorem cl693 : Qc 693 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 2, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 2, 1, 0] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 2, 1, 0] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 2, 1, 0] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 0] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 0] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 2, 1, 0] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0] B23) (Eq.trans (st [0, 1, 2, 0, 1, 3, 2, 3] [2, 2] [] [1, 0] Rd2) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 1, 0] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 1, 0] B03))))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 2, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2, 1, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1, 0] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    rfl

theorem cl694 : Qc 694 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 2, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 2, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 2, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0] = π [1, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 2, 1, 0] Rd3)

theorem cl695 : Qc 695 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3, 1, 0] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3, 1, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1, 0] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 0] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 0] B02.symm) (Eq.trans (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 0] B12) (Eq.trans (st [1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 0] B13) (st [1, 2, 3, 2, 1, 0, 1, 2, 3] [1, 1] [] [0] Rd1)))))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0]
    rfl

theorem cl696 : Qc 696 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2, 3, 1, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 1, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 0] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 0] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0] B01) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0] B02) (st [3, 2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0] B03)))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3, 1, 0] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 3, 1, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 3, 1, 0] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 3, 1, 0] Rd3)

theorem cl697 : Qc 697 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3, 1, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 3, 1, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 1, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 3, 1, 0] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    rfl

theorem cl698 : Qc 698 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3, 1, 0] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 3, 1, 0] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 1, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 3, 1, 0] Rd3)

theorem cl699 : Qc 699 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3, 1, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 1, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]
    exact (Eq.trans (st [1, 3, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 1, 0] B03.symm) (Eq.trans (st [1, 3, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 1, 0] B02.symm) (Eq.trans (st [] [1, 3] [3, 1] [0, 1, 0, 2, 3, 1, 2, 3, 1, 0] B13) (Eq.trans (st [3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 1, 0] B01.symm) (Eq.trans (st [3, 0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 1, 0] B13.symm) (Eq.trans (st [3, 0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0] B12.symm) (Eq.trans (st [3, 0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 1, 0] B02) (Eq.trans (st [3, 0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0] B23) (Eq.trans (st [3, 0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2, 1, 0] B13) (st [3, 0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0] B03))))))))))
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 3, 1, 0] Rd3)

theorem cl700 : Qc 700 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3, 1, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 1, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3, 1, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3, 1, 0] B12.symm) (Eq.trans (st [2, 1, 2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [0] B13.symm) (Eq.trans (st [2, 1, 2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3, 0] B12.symm) (Eq.trans (st [2, 1, 2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3, 0] B02) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [0, 1, 2, 3, 0] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 0] B13))))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 3, 1, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    rfl

theorem cl701 : Qc 701 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0, 1, 2, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 0] B02) (Eq.trans (st [1, 0, 1, 2, 0, 3, 2, 1, 0, 1] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [1, 0, 1, 2, 0, 3, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2] B01.symm) (Eq.trans (st [1, 0, 1, 2, 0, 3] [2, 0] [0, 2] [1, 0, 1, 2] B02.symm) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1, 0, 1, 2] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [2, 1, 0, 1, 2] Rd0)))))))
  · show π [1, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 2, 1, 0, 1, 2, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    rfl

theorem cl702 : Qc 702 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0, 1, 2, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1, 0, 1, 2, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 2, 1, 0, 1, 2, 0] Rd3)

theorem cl703 : Qc 703 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1, 0, 1, 2, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 0, 1, 2, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 0, 1, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [1, 0, 1, 2, 0] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 0] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 2, 1, 0, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    rfl

theorem cl704 : Qc 704 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 0, 1, 2, 0] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2, 0] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2, 0] B02) (Eq.trans (st [2, 1, 0, 1, 2, 0, 3, 1, 0, 1] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [2, 1, 0, 1, 2, 0, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2] B01.symm) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0, 1, 2] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [1, 0, 1, 2] Rd0)))))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 0, 1, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 0] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 0] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 0] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [0, 1, 2, 0] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 0, 1, 2, 0] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl

theorem cl705 : Qc 705 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [0, 3, 1, 0, 1, 2, 3, 1, 0, 1] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [0, 3, 1, 0, 1, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2] B01.symm) (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 0, 1, 2] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 0, 1, 2] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0, 1, 2] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [1, 0, 1, 2] Rd0)))))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 0, 1, 2, 0] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2, 0] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 0, 1, 2, 0] Rd3)

theorem cl706 : Qc 706 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 0, 1, 2, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 0, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    rfl

theorem cl707 : Qc 707 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 0, 1, 2, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 1, 0, 1, 2, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 0] B23) (st [3, 2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 0] B13)))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [0, 1, 2, 0] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 0, 1, 2, 0] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 0, 1, 2, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 0, 1, 2, 0] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 0, 1, 2, 0] Rd3)

theorem cl708 : Qc 708 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 1, 2, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 2, 0] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 0] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 0] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 0] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 0] [] [1, 2, 0] Rd0))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 0, 1, 2, 0] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1, 2, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 0] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 0] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 0] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 0, 1, 2, 0] Rd3)

theorem cl709 : Qc 709 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0, 1, 2, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 2, 0] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 0] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 0] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 0] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 0] [] [1, 2, 0] Rd0))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 0, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl

theorem cl710 : Qc 710 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 0, 1, 2, 0] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 0, 1, 2, 0] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 2, 0] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]
    rfl

theorem cl711 : Qc 711 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 0, 1, 2, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 0] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2, 0] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 0, 1, 2, 0] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 0, 1, 2, 0] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 0] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 0] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 0] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 0, 1, 2, 0] Rd3)

theorem cl712 : Qc 712 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 1, 2, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 2, 0] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2, 0] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0] B02) (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0] B03))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 1, 2, 0] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0]
    rfl

theorem cl713 : Qc 713 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 1, 2, 0] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [1, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 1, 2, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 2, 0] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 1, 2, 0] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0]
    rfl

theorem cl714 : Qc 714 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 1, 2, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 2, 0] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2, 0] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0] B02) (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0] B03))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 1, 2, 0] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 1, 2, 0] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0] = π [2, 3, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 1, 2, 0] Rd3)

theorem cl715 : Qc 715 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [1, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 1, 2, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 1, 2, 0] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 1, 2, 0] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 1, 2, 0] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 1, 2, 0] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 2, 0] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 1, 2, 0] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 0] B23) (Eq.trans (st [0, 1, 2, 0, 1, 3, 2, 3] [2, 1, 2] [1, 2, 1] [0] B12) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 1, 2, 1, 0] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1, 0] B03))))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 1, 2, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 2, 0] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 0] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    rfl

theorem cl716 : Qc 716 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 1, 2, 0] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 1, 2, 0] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 2, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0] = π [1, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 1, 2, 0] Rd3)

theorem cl717 : Qc 717 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3, 2, 0] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3, 2, 0] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 2, 0] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 0] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 0] B02.symm) (Eq.trans (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 0] B12) (st [1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 0] B13))))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0]
    rfl

theorem cl718 : Qc 718 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [0, 3, 2, 3, 2, 1, 0, 1, 2, 3] [2, 0] [0, 2] [] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2, 3, 0, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 0, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 2] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 2] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2] B01) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2] B02) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2] B03) (st [3, 2, 3, 2, 1, 0, 1, 2, 3] [0, 0] [] [2] Rd0)))))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3, 2, 0] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 3, 2, 0] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 3, 2, 0] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 3, 2, 0] Rd3)

theorem cl719 : Qc 719 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3, 2, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 3, 2, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 2, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 0] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 3, 2, 0] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    rfl

theorem cl720 : Qc 720 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3, 2, 0] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 3, 2, 0] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 2, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 3, 2, 0] Rd3)

theorem cl721 : Qc 721 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3, 2, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 2, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [1, 3, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 2, 0] B03.symm) (Eq.trans (st [1, 3, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 2, 0] B02.symm) (Eq.trans (st [] [1, 3] [3, 1] [0, 1, 0, 2, 3, 1, 2, 3, 2, 0] B13) (Eq.trans (st [3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 2, 0] B01.symm) (Eq.trans (st [3, 0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 2, 0] B13.symm) (Eq.trans (st [3, 0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0] B12.symm) (Eq.trans (st [3, 0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 2, 0] B02) (Eq.trans (st [3, 0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0] B23) (Eq.trans (st [3, 0, 1, 2, 0, 1, 3, 2, 3] [2, 2] [] [0] Rd2) (Eq.trans (st [3, 0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 0] B13) (st [3, 0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 0] B03)))))))))))
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 3, 2, 0] Rd3)

theorem cl722 : Qc 722 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3, 2, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 2, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3, 2, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3, 2, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 2, 0] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 2, 0] B02.symm) (Eq.trans (st [2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 2, 0] B12) (Eq.trans (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 3, 2, 0] B13) (st [2, 3, 1, 2, 3, 0, 1, 2] [1, 3] [3, 1] [2, 0] B13)))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 3, 2, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0]
    rfl

theorem cl723 : Qc 723 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2, 3, 0] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1, 2, 3, 0] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3, 0] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 0] B13) (Eq.trans (st [0, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0] B12.symm) (Eq.trans (st [0, 1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 0] B02.symm) (Eq.trans (st [0, 1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0] B12) (st [0, 1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [0] B13)))))))
  · show π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    rfl

theorem cl724 : Qc 724 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2, 3, 0] B03)
  · show π [1, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1, 0, 1, 2, 3, 0] B13) (st [3] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3, 0] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1, 0, 1, 2, 3, 0] Rd3)

theorem cl725 : Qc 725 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2, 3, 0] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0] B03) (Eq.trans (st [1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0] B01) (Eq.trans (st [1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0] B02) (Eq.trans (st [1, 0, 1, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0] B03) (st [1, 0, 1, 2, 3, 1, 0, 1, 2, 3] [0, 0] [] [] Rd0)))))))
  · show π [1, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2, 3, 0] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [2, 1, 0, 1, 2] [3, 1] [1, 3] [0, 1, 2, 3, 0] B13.symm) (Eq.trans (st [2, 1, 0, 1, 2, 1] [3, 0] [0, 3] [1, 2, 3, 0] B03.symm) (Eq.trans (st [2, 1, 0] [1, 2, 1] [2, 1, 2] [0, 3, 1, 2, 3, 0] B12.symm) (Eq.trans (st [2, 1] [0, 2] [2, 0] [1, 2, 0, 3, 1, 2, 3, 0] B02) (Eq.trans (st [2, 1, 2, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 0] B02.symm) (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [0, 1, 0, 2, 3, 1, 2, 3, 0] B12) (Eq.trans (st [1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 0] B01.symm) (Eq.trans (st [1] [2, 0] [0, 2] [1, 0, 1, 2, 3, 1, 2, 3, 0] B02.symm) (Eq.trans (st [1, 0, 2, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 0] B13.symm) (Eq.trans (st [1, 0, 2, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0] B12.symm) (Eq.trans (st [1, 0, 2, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 0] B02) (Eq.trans (st [1, 0] [2, 1, 2] [1, 2, 1] [0, 1, 2, 3, 2, 3, 0] B12) (Eq.trans (st [1, 0, 1, 2, 1, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0] B23) (Eq.trans (st [1, 0, 1, 2, 1, 0] [1, 3] [3, 1] [2, 3, 2, 0] B13) (Eq.trans (st [1, 0, 1, 2, 1] [0, 3] [3, 0] [1, 2, 3, 2, 0] B03) (st [1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2, 0] B13))))))))))))))))
  · show π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    rfl

theorem cl726 : Qc 726 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2, 3, 0] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3, 0] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1, 2, 3, 0] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 0, 1, 2, 3, 0] Rd3)

theorem cl727 : Qc 727 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2, 3, 0] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3, 0] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2, 3, 0] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2, 3, 0] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 0] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3, 0] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 0, 1, 2, 3, 0] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    rfl

theorem cl728 : Qc 728 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2, 3, 0] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3, 0] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 0] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 0, 1, 2, 3, 0] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]
    rfl

theorem cl729 : Qc 729 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 0, 1, 2, 3, 0] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3, 0] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 0] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 0, 1, 2, 3, 0] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3, 0] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3, 0] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 0] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 0] B02.symm) (Eq.trans (st [3, 2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 0] B12) (Eq.trans (st [3, 2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 3, 0] B13) (st [3, 2, 3, 1, 2, 3, 0, 1, 2] [1, 3] [3, 1] [0] B13))))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 0, 1, 2, 3, 0] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 0] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 0] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 0]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 0, 1, 2, 3, 0] Rd3)

theorem cl730 : Qc 730 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 1, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 1, 0, 1] B12) (Eq.trans (st [1, 2, 1, 3, 2, 1, 0] [1, 2, 1] [2, 1, 2] [0, 1] B12.symm) (Eq.trans (st [1, 2, 1, 3, 2, 1] [0, 2] [2, 0] [1, 2, 0, 1] B02) (Eq.trans (st [1, 2, 1, 3] [2, 1, 2] [1, 2, 1] [0, 1, 2, 0, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 2, 1, 0, 1, 2, 0, 1] B13) (st [1, 2, 3] [1, 1] [] [2, 1, 0, 1, 2, 0, 1] Rd1))))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl731 : Qc 731 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 1, 0, 1] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 1, 0, 1] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0, 1] B01) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [1, 0, 1] B02) (st [3, 2, 3, 2, 1, 0, 1, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 1, 0, 1] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 1, 0, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 1, 0, 1] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 1, 0, 1] Rd3)

theorem cl732 : Qc 732 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 1, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 1, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 1, 0, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 1, 0, 1] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 1, 0, 1] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl733 : Qc 733 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 1, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 1, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 1, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 1, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 1, 0, 1] Rd3)

theorem cl734 : Qc 734 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [1, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 1, 0, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 1, 0, 1] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 1, 0, 1] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [1, 2, 1, 0, 1] Rd0))))
  · show π [1, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 0, 1, 2, 1, 0, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl735 : Qc 735 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 1, 0, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 1, 0, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 2, 1, 0, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 1, 0, 1] Rd3)

theorem cl736 : Qc 736 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 1, 0, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 1, 0, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [1, 2, 3, 1, 2, 3, 0] [1, 2, 1] [2, 1, 2] [0, 1] B12.symm) (Eq.trans (st [1, 2, 3, 1, 2, 3] [0, 2] [2, 0] [1, 2, 0, 1] B02) (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 0, 1, 2, 0, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0, 1, 2, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 0, 1] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [0, 1, 2, 0, 1] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 0, 1] B13)))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    rfl

theorem cl737 : Qc 737 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2, 1, 0, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1, 0, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1, 0, 1] B02) (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1, 0, 1] B03))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2, 1, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2, 1, 0, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 1, 0, 1] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2, 1, 0, 1] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [2, 1, 0, 1] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [1, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl

theorem cl738 : Qc 738 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1, 0, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1, 0, 1] B02) (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1, 0, 1] B03))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 2, 1, 0, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 2, 1, 0, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [1, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 2, 1, 0, 1] Rd3)

theorem cl739 : Qc 739 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [2, 3, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 2, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 1, 0, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 2, 1, 0, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    rfl

theorem cl740 : Qc 740 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 2, 1, 0, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1, 0, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [1, 3, 2, 3, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1] B12.symm) (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 1, 2, 0, 1] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 2, 0, 1] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 2, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 0, 1] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [1, 2, 0, 1] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 1, 2, 0, 1] B13)))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [2, 1, 0, 1] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 2, 1, 0, 1] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 2, 1, 0, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 2, 1, 0, 1] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 2, 1, 0, 1] = π [2, 3, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 2, 1, 0, 1] Rd3)

theorem cl741 : Qc 741 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0, 1] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0, 1] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0, 1] B03) (Eq.trans (st [3, 2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0, 1] B02) (st [3, 2, 1, 0, 1, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 2, 1, 0, 1] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 1, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 2, 1, 0, 1] Rd3)

theorem cl742 : Qc 742 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 2, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2, 1, 0, 1] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0, 1] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0, 1] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0, 1] B03) (Eq.trans (st [2, 3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0, 1] B02) (st [2, 3, 1, 0, 1, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 2, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl

theorem cl743 : Qc 743 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 2, 1, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2, 1, 0, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1, 0, 1] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1]
    rfl

theorem cl744 : Qc 744 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 2, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 2, 1, 0, 1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 2, 1, 0, 1] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 2, 1, 0, 1] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 2, 1, 0, 1] Rd3)

theorem cl745 : Qc 745 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 1, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 0, 1] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 0, 1] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1] B02) (Eq.trans (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1] B03) (st [2, 3, 2, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 1, 0, 1] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1]
    rfl

theorem cl746 : Qc 746 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 1, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 1, 0, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 0, 1] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 1, 0, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1]
    rfl

theorem cl747 : Qc 747 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 1, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 0, 1] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1] B02) (Eq.trans (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1] B03) (st [3, 2, 3, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [] B01)))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 1, 0, 1] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 1, 0, 1] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 1, 0, 1] Rd3)

theorem cl748 : Qc 748 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 1, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 1, 0, 1] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 1, 0, 1] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 1, 0, 1] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 1, 0, 1] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1] B23) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1] B03)))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 1, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 0, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    rfl

theorem cl749 : Qc 749 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 1, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 1, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 1, 0, 1] Rd3)

theorem cl750 : Qc 750 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1, 2, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 0, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 0, 1] B13) (Eq.trans (st [0, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 0, 1] B12.symm) (Eq.trans (st [0, 1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 0, 1] B02.symm) (st [0, 1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [0, 1] B12))))))
  · show π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    rfl

theorem cl751 : Qc 751 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1, 0, 1, 2, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1, 0, 1, 2, 0, 1] Rd3)

theorem cl752 : Qc 752 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2, 0, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2, 0, 1] B02) (Eq.trans (st [1, 0, 1, 2, 0, 3, 1, 0, 1] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [1, 0, 1, 2, 0, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1] B01.symm) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 0, 1, 2, 1] B03) (st [1, 0, 1, 2, 3] [0, 0] [] [1, 0, 1, 2, 1] Rd0))))))
  · show π [1, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2, 0, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    rfl

theorem cl753 : Qc 753 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2, 0, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 0, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1, 2, 0, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 0, 1, 2, 0, 1] Rd3)

theorem cl754 : Qc 754 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2, 0, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 0, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2, 0, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 0, 1] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 0, 1] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 0, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    rfl

theorem cl755 : Qc 755 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [2, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 2, 0, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 0, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 0, 1] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 0, 1] B03) (st [2, 1, 0, 1, 2, 3] [0, 0] [] [1, 2, 0, 1] Rd0)))))
  · show π [1, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1, 2, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 0, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 0, 1] B12) (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 0, 1] B13))))
  · show π [2, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 0, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl

theorem cl756 : Qc 756 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 2, 0, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 0, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 0, 1] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 0, 1] B03) (st [3, 1, 0, 1, 2, 3] [0, 0] [] [1, 2, 0, 1] Rd0)))))
  · show π [1, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0, 1, 2, 0, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 0, 1, 2, 0, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 0, 1, 2, 0, 1] Rd3)

theorem cl757 : Qc 757 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 0, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2, 0, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 0, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    rfl

theorem cl758 : Qc 758 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 0, 1, 2, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 0, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 0, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 1, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 0, 1, 2, 0, 1] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 0, 1] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 0, 1] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 0, 1] B02.symm) (Eq.trans (st [3, 2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [0, 1] B12) (st [3, 2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 0, 1] B13)))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 0, 1, 2, 0, 1] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 0, 1] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [0, 1, 2, 0, 1] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 0, 1, 2, 0, 1] Rd3)

theorem cl759 : Qc 759 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 2, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2, 0, 1] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0, 1] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0, 1] B02) (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0, 1] B03)))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1, 2, 0, 1] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2, 0, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2, 0, 1] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2, 0, 1] B12) (Eq.trans (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2, 0, 1] B13) (st [3, 2, 1, 0, 1, 2, 3] [1, 1] [] [2, 0, 1] Rd1))))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [2, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 1, 2, 0, 1] Rd3)

theorem cl760 : Qc 760 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 2, 0, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2, 0, 1] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 0, 1] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 0, 1] B02) (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 0, 1] B03)))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 1, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl

theorem cl761 : Qc 761 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [2, 3, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 2, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 2, 0, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 0, 1] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]
    rfl

theorem cl762 : Qc 762 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 2, 3, 1, 2, 3, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 1, 2, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 2, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 2, 0, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 1, 2, 0, 1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 1, 2, 0, 1] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [2, 0, 1] B13.symm) (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3, 2, 0, 1] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3, 2, 0, 1] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3, 2, 0, 1] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 3, 2, 0, 1] Rd2)))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1] = π [2, 3, 0, 1, 2, 3, 1, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 1, 2, 0, 1] Rd3)

theorem cl763 : Qc 763 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 2, 0, 1] B02) (Eq.trans (st [2, 0, 3, 2, 1, 0, 1, 2, 3] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 2, 1] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 2, 1] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2, 1] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2, 1] B02) (Eq.trans (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1] B03) (st [2, 3, 2, 1, 0, 1, 2, 3] [0, 0] [] [2, 1] Rd0))))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 2, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 2, 0, 1] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1]
    rfl

theorem cl764 : Qc 764 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 2, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 2, 0, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 0, 1] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 2, 0, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1]
    rfl

theorem cl765 : Qc 765 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [0, 3, 2, 3, 1, 0, 1, 2, 3] [2, 0] [0, 2] [1] B02.symm) (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 0, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 2, 1] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 2, 1] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 2, 1] B02) (Eq.trans (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 2, 1] B03) (st [3, 2, 3, 1, 0, 1, 2, 3] [0, 0] [] [2, 1] Rd0))))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 2, 0, 1] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 2, 0, 1] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1] = π [2, 3, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 2, 0, 1] Rd3)

theorem cl766 : Qc 766 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 2, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 2, 0, 1] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 2, 0, 1] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 2, 0, 1] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 2, 0, 1] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 0, 1] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 2, 0, 1] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1] B23) (Eq.trans (st [0, 1, 2, 0, 1, 3, 2, 3] [2, 2] [] [0, 1] Rd2) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 0, 1] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1] B03))))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 2, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2, 0, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2, 0, 1] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    rfl

theorem cl767 : Qc 767 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 2, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [3, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 2, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 2, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1] = π [1, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 2, 0, 1] Rd3)

theorem cl768 : Qc 768 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3, 0, 1] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3, 0, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 0, 1] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1] B02.symm) (Eq.trans (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1] B12) (st [1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1] B13))))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1]
    rfl

theorem cl769 : Qc 769 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2, 3, 0, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 0, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 1] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1] B01) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1] B02) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1] B03) (st [3, 2, 3, 2, 1, 0, 1, 2, 3] [0, 0] [] [1] Rd0))))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3, 0, 1] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 3, 0, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 3, 0, 1] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 3, 0, 1] Rd3)

theorem cl770 : Qc 770 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3, 0, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 3, 0, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 0, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0, 1] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 3, 0, 1] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    rfl

theorem cl771 : Qc 771 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3, 0, 1] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 3, 0, 1] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 0, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 3, 0, 1] Rd3)

theorem cl772 : Qc 772 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3, 0, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 0, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [1, 3, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 0, 1] B03.symm) (Eq.trans (st [1, 3, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 0, 1] B02.symm) (Eq.trans (st [] [1, 3] [3, 1] [0, 1, 0, 2, 3, 1, 2, 3, 0, 1] B13) (Eq.trans (st [3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 0, 1] B01.symm) (Eq.trans (st [3, 0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1] B13.symm) (Eq.trans (st [3, 0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1] B12.symm) (Eq.trans (st [3, 0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 0, 1] B02) (Eq.trans (st [3, 0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1] B23) (Eq.trans (st [3, 0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2, 0, 1] B13) (st [3, 0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2, 0, 1] B03))))))))))
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 3, 0, 1] Rd3)

theorem cl773 : Qc 773 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3, 0, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 0, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3, 0, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3, 0, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 0, 1] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 0, 1] B02.symm) (Eq.trans (st [2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1] B12) (Eq.trans (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 3, 0, 1] B13) (st [2, 3, 1, 2, 3, 0, 1, 2] [1, 3] [3, 1] [0, 1] B13)))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 3, 0, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    rfl

theorem cl774 : Qc 774 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0, 1, 2, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 1] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 1] B03) (Eq.trans (st [1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 1] B02) (Eq.trans (st [1, 0, 1, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01) (st [1, 0, 1, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [1] B02))))))
  · show π [1, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 2, 1, 0, 1, 2, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    rfl

theorem cl775 : Qc 775 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0, 1, 2, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1, 0, 1, 2, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 2, 1, 0, 1, 2, 1] Rd3)

theorem cl776 : Qc 776 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1, 0, 1, 2, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 0, 1, 2, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 0, 1, 2, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 1] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [1, 0, 1, 2, 1] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 1] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 2, 1, 0, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    rfl

theorem cl777 : Qc 777 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 0, 1, 2, 1] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2, 1] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2, 1] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2, 1] B03) (Eq.trans (st [2, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01) (st [2, 1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [1] B02))))))
  · show π [1, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 0, 1, 2, 1] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 1] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 1] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 1] B13) (st [2, 1, 0, 1, 2, 3] [1, 1] [] [0, 1, 2, 1] Rd1)))))
  · show π [2, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 1, 0, 1, 2, 1] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl

theorem cl778 : Qc 778 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2, 1] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2, 1] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2, 1] B03) (Eq.trans (st [3, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01) (st [3, 1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [1] B02))))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 0, 1, 2, 1] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2, 1] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 0, 1, 2, 1] Rd3)

theorem cl779 : Qc 779 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 0, 1, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 0, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    rfl

theorem cl780 : Qc 780 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 1, 0, 1, 2, 1] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2, 1] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 1] B23) (st [3, 2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 1] B13)))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [0, 1, 2, 1] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 0, 1, 2, 1] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 0, 1, 2, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 0, 1, 2, 1] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 1] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 0, 1, 2, 1] Rd3)

theorem cl781 : Qc 781 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 2, 1] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 1] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 1] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 1] B03) (st [3, 2, 1, 0, 1, 2, 3] [0, 0] [] [1, 2, 1] Rd0))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 0, 1, 2, 1] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 0, 1, 2, 1] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 1] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1] B12) (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 1] B13)))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [2, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 0, 1, 2, 1] Rd3)

theorem cl782 : Qc 782 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [2, 3, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0, 1, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 2, 1] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2, 1] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2, 1] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2, 1] B03) (st [2, 3, 1, 0, 1, 2, 3] [0, 0] [] [1, 2, 1] Rd0))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 0, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl

theorem cl783 : Qc 783 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 0, 1, 2, 1] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 0, 1, 2, 1] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 2, 1] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1]
    rfl

theorem cl784 : Qc 784 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 0, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 1] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2, 1] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 0, 1, 2, 1] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 0, 1, 2, 1] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 1] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 1] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 1] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 0, 1, 2, 1] Rd3)

theorem cl785 : Qc 785 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 1, 2, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 2, 1] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2, 1] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1] B02) (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1] B03))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 2, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 1, 2, 1] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1]
    rfl

theorem cl786 : Qc 786 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [2, 3, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 1, 2, 1] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 1, 2, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 2, 1] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 1, 2, 1] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1]
    rfl

theorem cl787 : Qc 787 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 1, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 2, 1] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2, 1] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2, 1] B02) (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2, 1] B03))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 1, 2, 1] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 1, 2, 1] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1] = π [2, 3, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 1, 2, 1] Rd3)

theorem cl788 : Qc 788 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 1, 2, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 1, 2, 1] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 1, 2, 1] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 1, 2, 1] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2, 3, 1, 2, 3] [1, 2, 1] [2, 1, 2] [] B12.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 2] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 2] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 2, 1, 2] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2] B23) (Eq.trans (st [0, 1, 2, 0, 1, 3, 2, 3] [2, 2] [] [1, 2] Rd2) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 1, 2] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 1, 2] B03)))))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 1, 2, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 2, 1] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 2, 1] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    rfl

theorem cl789 : Qc 789 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 1, 2, 1] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [3, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 1, 2, 1] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 2, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1] = π [1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 1, 2, 1] Rd3)

theorem cl790 : Qc 790 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3, 2, 1] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3, 2, 1] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 2, 1] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 1] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 1] B02.symm) (Eq.trans (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1] B12) (st [1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 1] B13))))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1]
    rfl

theorem cl791 : Qc 791 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 0, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2, 3, 2, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 2, 1] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 2, 1] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 1] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1] B01) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1] B02) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1] B03) (st [3, 2, 3, 2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1] B02))))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3, 2, 1] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 3, 2, 1] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 3, 2, 1] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1] = π [2, 3, 2, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 3, 2, 1] Rd3)

theorem cl792 : Qc 792 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3, 2, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 3, 2, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 2, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 1] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 3, 2, 1] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    rfl

theorem cl793 : Qc 793 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3, 2, 1] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [3, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 3, 2, 1] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 2, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1] = π [1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 3, 2, 1] Rd3)

theorem cl794 : Qc 794 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3, 2, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 2, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [1, 3, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 2, 1] B03.symm) (Eq.trans (st [1, 3, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 2, 1] B02.symm) (Eq.trans (st [] [1, 3] [3, 1] [0, 1, 0, 2, 3, 1, 2, 3, 2, 1] B13) (Eq.trans (st [3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 2, 1] B01.symm) (Eq.trans (st [3, 0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 2, 1] B13.symm) (Eq.trans (st [3, 0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1] B12.symm) (Eq.trans (st [3, 0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 2, 1] B02) (Eq.trans (st [3, 0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1] B23) (Eq.trans (st [3, 0, 1, 2, 0, 1, 3, 2, 3] [2, 2] [] [1] Rd2) (Eq.trans (st [3, 0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 1] B13) (st [3, 0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 1] B03)))))))))))
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [0, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 3, 2, 1] Rd3)

theorem cl795 : Qc 795 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3, 2, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 2, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3, 2, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3, 2, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 2, 1] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 2, 1] B02.symm) (Eq.trans (st [2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1] B12) (Eq.trans (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 3, 2, 1] B13) (st [2, 3, 1, 2, 3, 0, 1, 2] [1, 3] [3, 1] [2, 1] B13)))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 3, 2, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]
    rfl

theorem cl796 : Qc 796 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2, 3, 1] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1, 2, 3, 1] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3, 1] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1] B13) (Eq.trans (st [0, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1] B12.symm) (Eq.trans (st [0, 1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1] B02.symm) (Eq.trans (st [0, 1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1] B12) (Eq.trans (st [0, 1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1] B13) (st [0, 1, 2, 3, 2, 1, 0, 1, 2, 3] [1, 1] [] [] Rd1))))))))
  · show π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    rfl

theorem cl797 : Qc 797 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2, 3, 1] B03)
  · show π [1, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1, 0, 1, 2, 3, 1] B13) (st [3] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3, 1] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1, 0, 1, 2, 3, 1] Rd3)

theorem cl798 : Qc 798 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2, 3, 1] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1] B03) (Eq.trans (st [1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1] B01) (Eq.trans (st [1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1] B02) (st [1, 0, 1, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1] B03))))))
  · show π [1, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2, 3, 1] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1]
    exact (Eq.trans (st [2, 1, 0, 1, 2] [3, 1] [1, 3] [0, 1, 2, 3, 1] B13.symm) (Eq.trans (st [2, 1, 0, 1, 2, 1] [3, 0] [0, 3] [1, 2, 3, 1] B03.symm) (Eq.trans (st [2, 1, 0] [1, 2, 1] [2, 1, 2] [0, 3, 1, 2, 3, 1] B12.symm) (Eq.trans (st [2, 1] [0, 2] [2, 0] [1, 2, 0, 3, 1, 2, 3, 1] B02) (Eq.trans (st [2, 1, 2, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 1] B02.symm) (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [0, 1, 0, 2, 3, 1, 2, 3, 1] B12) (Eq.trans (st [1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 1] B01.symm) (Eq.trans (st [1] [2, 0] [0, 2] [1, 0, 1, 2, 3, 1, 2, 3, 1] B02.symm) (Eq.trans (st [1, 0, 2, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 1] B13.symm) (Eq.trans (st [1, 0, 2, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1] B12.symm) (Eq.trans (st [1, 0, 2, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 1] B02) (Eq.trans (st [1, 0] [2, 1, 2] [1, 2, 1] [0, 1, 2, 3, 2, 3, 1] B12) (Eq.trans (st [1, 0, 1, 2, 1, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1] B23) (Eq.trans (st [1, 0, 1, 2, 1, 0] [1, 3] [3, 1] [2, 3, 2, 1] B13) (Eq.trans (st [1, 0, 1, 2, 1] [0, 3] [3, 0] [1, 2, 3, 2, 1] B03) (st [1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1] B13))))))))))))))))
  · show π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    rfl

theorem cl799 : Qc 799 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2, 3, 1] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3, 1] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1, 2, 3, 1] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 0, 1, 2, 3, 1] Rd3)

theorem cl800 : Qc 800 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2, 3, 1] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3, 1] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2, 3, 1] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2, 3, 1] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 1] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3, 1] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 0, 1, 2, 3, 1] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    rfl

theorem cl801 : Qc 801 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2, 3, 1] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3, 1] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 1] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 0, 1, 2, 3, 1] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]
    rfl

theorem cl802 : Qc 802 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 0, 1, 2, 3, 1] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3, 1] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 1] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 0, 1, 2, 3, 1] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3, 1] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3, 1] B12.symm) (Eq.trans (st [3, 2, 1, 2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [] B13.symm) (Eq.trans (st [3, 2, 1, 2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3] B12.symm) (Eq.trans (st [3, 2, 1, 2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3] B02) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [0, 1, 2, 3] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3] B13)))))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 0, 1, 2, 3, 1] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 1]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 0, 1, 2, 3, 1] Rd3)

theorem cl803 : Qc 803 := by
  intro i; fin_cases i
  · show π [0, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [1, 0, 1, 2, 3, 2, 1, 0, 1, 2] B02) (Eq.trans (st [2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0, 1, 2] B01) (Eq.trans (st [2, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2] B02) (Eq.trans (st [2, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2] B03) (Eq.trans (st [2, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2] B02) (Eq.trans (st [2, 1, 0, 1, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [2, 1, 0, 1, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [] B02)))))))
  · show π [1, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2, 1, 0, 1, 2] B12.symm) (Eq.trans (st [2, 1] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1, 2] B02.symm) (Eq.trans (st [2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2] B12) (Eq.trans (st [2, 1, 0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2] B13) (Eq.trans (st [2, 1, 0, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2] B12.symm) (Eq.trans (st [2, 1, 0, 1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2] B02.symm) (st [2, 1, 0, 1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [] B12)))))))
  · show π [2, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [2, 2] [] [1, 0, 1, 2, 3, 2, 1, 0, 1, 2] Rd2)
  · show π [3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl

theorem cl804 : Qc 804 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2, 1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0, 1, 2] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2] B03) (Eq.trans (st [3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2] B02) (Eq.trans (st [3, 1, 0, 1, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [3, 1, 0, 1, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [] B02)))))))
  · show π [1, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 2, 1, 0, 1, 2] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 2, 1, 0, 1, 2] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [2, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 2, 1, 0, 1, 2] Rd3)

theorem cl805 : Qc 805 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 2, 1, 0, 1, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0, 1, 2] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 2, 1, 0, 1, 2] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    rfl

theorem cl806 : Qc 806 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 2, 1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1, 0, 1, 2] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 2, 1, 0, 1, 2] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 0, 1, 2] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 0, 1, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 2] [] [1, 0, 1, 2] Rd2) (st [3, 2] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2] B13))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 1]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 2, 1, 0, 1, 2] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2] B12) (Eq.trans (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2] B13) (Eq.trans (st [3, 2, 3, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2] B12.symm) (Eq.trans (st [3, 2, 3, 1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2] B02.symm) (st [3, 2, 3, 1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [] B12))))))
  · show π [3, 3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 2, 1, 0, 1, 2] Rd3)

theorem cl807 : Qc 807 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 0, 1, 2] B02) (Eq.trans (st [3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2] B01) (Eq.trans (st [3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2] B02) (Eq.trans (st [3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2] B03) (Eq.trans (st [3, 2, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [3, 2, 1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [] B02)))))))
  · show π [1, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1, 0, 1, 2] B13) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 0, 1, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2] B02.symm) (Eq.trans (st [3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2] B12) (Eq.trans (st [3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2] B13) (st [3, 2, 1, 0, 1, 2, 3] [1, 1] [] [0, 1, 2] Rd1))))))
  · show π [2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl
  · show π [3, 3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [2, 1, 0, 1, 2, 3, 1, 0, 1, 2] Rd3)

theorem cl808 : Qc 808 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 1, 0, 1, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 0, 1, 2] B03) (Eq.trans (st [2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2] B01) (Eq.trans (st [2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2] B02) (Eq.trans (st [2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2] B03) (Eq.trans (st [2, 3, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01) (st [2, 3, 1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [] B02)))))))
  · show π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl
  · show π [2, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [2, 2] [] [3, 1, 0, 1, 2, 3, 1, 0, 1, 2] Rd2)
  · show π [3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl

theorem cl809 : Qc 809 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 1, 0, 1, 2] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 1, 0, 1, 2] B12) (st [1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1, 2] B13))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2]
    rfl

theorem cl810 : Qc 810 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 1, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 0, 1, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 1, 0, 1, 2] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [0, 1, 2] B13.symm) (Eq.trans (st [2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3, 0, 1, 2] B12.symm) (Eq.trans (st [2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3, 0, 1, 2] B02) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3, 0, 1, 2] B23) (st [3, 2, 3] [2, 2] [] [0, 1, 2, 3, 0, 1, 2] Rd2)))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 1, 0, 1, 2] Rd3)

theorem cl811 : Qc 811 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 0, 1, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 0, 1, 2] B03) (Eq.trans (st [2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 0, 1, 2] B02) (Eq.trans (st [2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2] B01) (Eq.trans (st [2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2] B02) (Eq.trans (st [2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2] B03) (st [2, 3, 2, 1, 0, 1, 2, 3] [0, 0] [] [1, 2] Rd0)))))))
  · show π [1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [2, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 2, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [2, 2] [] [3, 2, 1, 0, 1, 2, 3, 0, 1, 2] Rd2)
  · show π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2]
    rfl

theorem cl812 : Qc 812 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [1, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 0, 1, 2] Rd1)
  · show π [2, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 0, 1, 2] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 0, 1, 2] B13) (st [1, 2, 3] [1, 1] [] [0, 1, 2, 3, 0, 1, 2] Rd1)))
  · show π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2]
    rfl

theorem cl813 : Qc 813 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 0, 1, 2, 3, 0, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 0, 1, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 0, 1, 2] B03) (Eq.trans (st [3, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 0, 1, 2] B01) (Eq.trans (st [3, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 0, 1, 2] B02) (Eq.trans (st [3, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [0, 1, 2] B03) (st [3, 2, 3, 1, 0, 1, 2, 3] [0, 0] [] [1, 2] Rd0)))))))
  · show π [1, 3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3, 0, 1, 2] B13)
  · show π [2, 3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 0, 1, 2] B23)
  · show π [3, 3, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2] = π [2, 3, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 1, 0, 1, 2, 3, 0, 1, 2] Rd3)

theorem cl814 : Qc 814 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 0, 1, 2] Rd0)
  · show π [1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1]
    exact (Eq.trans (st [1, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 0, 1, 2] B03.symm) (Eq.trans (st [1, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 0, 1, 2] B02.symm) (Eq.trans (st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 0, 1, 2] B01.symm) (Eq.trans (st [0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2] B13.symm) (Eq.trans (st [0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2] B12.symm) (Eq.trans (st [0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 0, 1, 2] B02) (Eq.trans (st [0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2] B23) (Eq.trans (st [0, 1, 2, 0, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2] B02.symm) (Eq.trans (st [0, 1, 2, 0, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [] B12) (Eq.trans (st [0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1] B13) (st [0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 1] B03)))))))))))
  · show π [2, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3, 0, 1, 2] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 0, 1, 2] B12) (st [0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 0, 1, 2] B13)))
  · show π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    rfl

theorem cl815 : Qc 815 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 0, 1, 2] B03)
  · show π [1, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 0, 1, 2, 3, 0, 1, 2] B13) (st [3] [1, 1] [] [2, 3, 0, 1, 2, 3, 0, 1, 2] Rd1))
  · show π [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    rfl
  · show π [3, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2]
    exact (st [] [3, 3] [] [1, 2, 3, 0, 1, 2, 3, 0, 1, 2] Rd3)

theorem cl816 : Qc 816 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [1, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3, 1, 2] Rd1)
  · show π [2, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3, 1, 2] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 1, 2] B13) (Eq.trans (st [1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 1, 2] B12.symm) (Eq.trans (st [1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 1, 2] B02.symm) (Eq.trans (st [1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 1, 2] B12) (Eq.trans (st [1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [1, 2] B13) (st [1, 2, 3, 2, 1, 0, 1, 2, 3] [1, 1] [] [2] Rd1)))))))
  · show π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2]
    rfl

theorem cl817 : Qc 817 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 2, 1, 0, 1, 2, 3, 1, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3, 1, 2] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3, 1, 2] B03) (Eq.trans (st [3, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3, 1, 2] B02) (Eq.trans (st [3, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 2] B01) (Eq.trans (st [3, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3, 1, 2] B02) (st [3, 2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [1, 2] B03)))))))
  · show π [1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3, 1, 2] B13)
  · show π [2, 3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 3, 1, 2] B23) (st [3, 2, 3] [2, 2] [] [1, 0, 1, 2, 3, 1, 2] Rd2))
  · show π [3, 3, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2] = π [2, 3, 2, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [3, 3] [] [2, 3, 2, 1, 0, 1, 2, 3, 1, 2] Rd3)

theorem cl818 : Qc 818 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3, 1, 2] Rd0)
  · show π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [2, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 1, 0, 1, 2, 3, 1, 2] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 1, 0, 1, 2, 3, 1, 2] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 2] B13) (st [0, 1, 2, 3] [1, 1] [] [0, 1, 2, 3, 1, 2] Rd1))))
  · show π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    rfl

theorem cl819 : Qc 819 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3, 1, 2] B03)
  · show π [1, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [3, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 1, 0, 1, 2, 3, 1, 2] B13) (st [3] [1, 1] [] [2, 3, 1, 0, 1, 2, 3, 1, 2] Rd1))
  · show π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [3, 3, 1, 2, 3, 1, 0, 1, 2, 3, 1, 2] = π [1, 2, 3, 1, 0, 1, 2, 3, 1, 2]
    exact (st [] [3, 3] [] [1, 2, 3, 1, 0, 1, 2, 3, 1, 2] Rd3)

theorem cl820 : Qc 820 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3, 1, 2] B03) (st [3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 1, 2] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]
    exact (Eq.trans (st [1, 3, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3, 1, 2] B03.symm) (Eq.trans (st [1, 3, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 1, 2] B02.symm) (Eq.trans (st [] [1, 3] [3, 1] [0, 1, 0, 2, 3, 1, 2, 3, 1, 2] B13) (Eq.trans (st [3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 1, 2] B01.symm) (Eq.trans (st [3, 0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 1, 2] B13.symm) (Eq.trans (st [3, 0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 2] B12.symm) (Eq.trans (st [3, 0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 1, 2] B02) (Eq.trans (st [3, 0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2] B23) (Eq.trans (st [3, 0, 1, 2, 0, 1, 3, 2, 3] [2, 1, 2] [1, 2, 1] [] B12) (Eq.trans (st [3, 0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 1, 2, 1] B13) (st [3, 0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 1, 2, 1] B03)))))))))))
  · show π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [0, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 0, 1, 2, 3, 1, 2] Rd3)

theorem cl821 : Qc 821 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3, 1, 2] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 1, 2] B03))
  · show π [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3, 1, 2] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3, 1, 2] B12.symm) (Eq.trans (st [2, 1, 2, 3, 2, 3, 0, 1, 2] [3, 1] [1, 3] [2] B13.symm) (Eq.trans (st [2, 1, 2, 3, 2, 3, 0] [1, 2, 1] [2, 1, 2] [3, 2] B12.symm) (Eq.trans (st [2, 1, 2, 3, 2, 3] [0, 2] [2, 0] [1, 2, 3, 2] B02) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 0, 1, 2, 3, 2] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [0, 1, 2, 3, 2] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 2] B13))))))))
  · show π [2, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 0, 1, 2, 3, 1, 2] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    rfl

theorem cl822 : Qc 822 := by
  intro i; fin_cases i
  · show π [0, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    exact (st [] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2, 3, 2] Rd0)
  · show π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    rfl
  · show π [2, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [2, 0] [0, 2] [1, 2, 3, 2, 1, 0, 1, 2, 3, 2] B02.symm) (Eq.trans (st [0] [2, 1, 2] [1, 2, 1] [3, 2, 1, 0, 1, 2, 3, 2] B12) (Eq.trans (st [0, 1, 2] [1, 3] [3, 1] [2, 1, 0, 1, 2, 3, 2] B13) (Eq.trans (st [0, 1, 2, 3] [1, 2, 1] [2, 1, 2] [0, 1, 2, 3, 2] B12.symm) (Eq.trans (st [0, 1, 2, 3, 2, 1] [2, 0] [0, 2] [1, 2, 3, 2] B02.symm) (Eq.trans (st [0, 1, 2, 3, 2, 1, 0] [2, 1, 2] [1, 2, 1] [3, 2] B12) (st [0, 1, 2, 3, 2, 1, 0, 1, 2] [1, 3] [3, 1] [2] B13)))))))
  · show π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    rfl

theorem cl823 : Qc 823 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    exact (st [] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2, 3, 2] B03)
  · show π [1, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [3, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 2, 3, 2, 1, 0, 1, 2, 3, 2] B13) (st [3] [1, 1] [] [2, 3, 2, 1, 0, 1, 2, 3, 2] Rd1))
  · show π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    rfl
  · show π [3, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = π [1, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [1, 2, 3, 2, 1, 0, 1, 2, 3, 2] Rd3)

theorem cl824 : Qc 824 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2, 3, 2] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3, 2] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3, 2] B03) (Eq.trans (st [1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2] B01) (Eq.trans (st [1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3, 2] B02) (Eq.trans (st [1, 0, 1, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [2] B03) (st [1, 0, 1, 2, 3, 1, 0, 1, 2, 3] [0, 2] [2, 0] [] B02)))))))
  · show π [1, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2, 3, 2] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [2, 1, 0, 1, 2] [3, 1] [1, 3] [0, 1, 2, 3, 2] B13.symm) (Eq.trans (st [2, 1, 0, 1, 2, 1] [3, 0] [0, 3] [1, 2, 3, 2] B03.symm) (Eq.trans (st [2, 1, 0] [1, 2, 1] [2, 1, 2] [0, 3, 1, 2, 3, 2] B12.symm) (Eq.trans (st [2, 1] [0, 2] [2, 0] [1, 2, 0, 3, 1, 2, 3, 2] B02) (Eq.trans (st [2, 1, 2, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3, 2] B02.symm) (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [0, 1, 0, 2, 3, 1, 2, 3, 2] B12) (Eq.trans (st [1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3, 2] B01.symm) (Eq.trans (st [1] [2, 0] [0, 2] [1, 0, 1, 2, 3, 1, 2, 3, 2] B02.symm) (Eq.trans (st [1, 0, 2, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3, 2] B13.symm) (Eq.trans (st [1, 0, 2, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2] B12.symm) (Eq.trans (st [1, 0, 2, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3, 2] B02) (Eq.trans (st [1, 0] [2, 1, 2] [1, 2, 1] [0, 1, 2, 3, 2, 3, 2] B12) (Eq.trans (st [1, 0, 1, 2, 1, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2] B23) (Eq.trans (st [1, 0, 1, 2, 1, 0, 1, 3, 2, 3] [2, 2] [] [] Rd2) (Eq.trans (st [1, 0, 1, 2, 1, 0] [1, 3] [3, 1] [2, 3] B13) (Eq.trans (st [1, 0, 1, 2, 1] [0, 3] [3, 0] [1, 2, 3] B03) (st [1, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3] B13)))))))))))))))))
  · show π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    rfl

theorem cl825 : Qc 825 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2, 3, 2] B03) (st [3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3, 2] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 1, 0, 1, 2, 3, 2] B13)
  · show π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [0, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 1, 0, 1, 2, 3, 2] Rd3)

theorem cl826 : Qc 826 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2, 3, 2] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3, 2] B03))
  · show π [1, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2, 3, 2] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2, 3, 2] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3, 2] B23) (st [2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3, 2] B13))))
  · show π [2, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 1, 0, 1, 2, 3, 2] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    rfl

theorem cl827 : Qc 827 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2, 3, 2] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3, 2] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3, 2] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 0, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 0, 1, 2, 3, 2] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2]
    rfl

theorem cl828 : Qc 828 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 0, 1, 2, 3, 2] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 0, 1, 2, 3, 2] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 0, 1, 2, 3, 2] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 0, 1, 2, 3, 2] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 0, 1, 2, 3, 2] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 0, 1, 2, 3, 2] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 2] B23) (Eq.trans (st [3, 2, 1, 3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 2] B02.symm) (Eq.trans (st [3, 2, 1, 3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 2] B12) (Eq.trans (st [3, 2] [1, 3] [3, 1] [2, 3, 0, 1, 2, 1, 3, 2] B13) (st [3, 2, 3, 1, 2, 3, 0, 1, 2] [1, 3] [3, 1] [2] B13))))))))
  · show π [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2] = π [3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [1, 2, 3, 0, 1, 2, 3, 2] B23) (Eq.trans (st [3, 2, 3] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3, 2] B12) (st [3, 2, 3, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3, 2] B13)))
  · show π [3, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2] = π [2, 3, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 0, 1, 2, 3, 2] Rd3)

theorem cl829 : Qc 829 := by
  intro i; fin_cases i
  · show π [0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 2, 1, 0, 1, 2, 3] B01) (Eq.trans (st [1, 0, 1] [0, 2] [2, 0] [3, 2, 1, 0, 1, 2, 3] B02) (Eq.trans (st [1, 0, 1, 2] [0, 3] [3, 0] [2, 1, 0, 1, 2, 3] B03) (Eq.trans (st [1, 0, 1, 2, 3] [0, 2] [2, 0] [1, 0, 1, 2, 3] B02) (Eq.trans (st [1, 0, 1, 2, 3, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3] B01) (Eq.trans (st [1, 0, 1, 2, 3, 2, 1, 0, 1] [0, 2] [2, 0] [3] B02) (st [1, 0, 1, 2, 3, 2, 1, 0, 1, 2] [0, 3] [3, 0] [] B03)))))))
  · show π [1, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (st [] [1, 1] [] [0, 1, 2, 3, 2, 1, 0, 1, 2, 3] Rd1)
  · show π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    rfl
  · show π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    rfl

theorem cl830 : Qc 830 := by
  intro i; fin_cases i
  · show π [0, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [0, 1, 2, 3, 2, 1, 0, 1, 2, 3] B03) (st [3] [0, 0] [] [1, 2, 3, 2, 1, 0, 1, 2, 3] Rd0))
  · show π [1, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (st [] [1, 3] [3, 1] [0, 1, 2, 3, 2, 1, 0, 1, 2, 3] B13)
  · show π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    rfl
  · show π [3, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [0, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [0, 1, 2, 3, 2, 1, 0, 1, 2, 3] Rd3)

theorem cl831 : Qc 831 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 1, 2, 3, 2, 1, 0, 1, 2, 3] B02) (st [2] [0, 3] [3, 0] [1, 2, 3, 2, 1, 0, 1, 2, 3] B03))
  · show π [1, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [1, 2] [3, 1] [1, 3] [2, 3, 2, 1, 0, 1, 2, 3] B13.symm) (Eq.trans (st [] [1, 2, 1] [2, 1, 2] [3, 2, 3, 2, 1, 0, 1, 2, 3] B12.symm) (Eq.trans (st [2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 0, 1, 2, 3] B23) (Eq.trans (st [2, 1, 3, 2, 3] [2, 2] [] [1, 0, 1, 2, 3] Rd2) (st [2] [1, 3] [3, 1] [2, 3, 1, 0, 1, 2, 3] B13)))))
  · show π [2, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (st [] [2, 2] [] [3, 1, 2, 3, 2, 1, 0, 1, 2, 3] Rd2)
  · show π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    rfl

theorem cl832 : Qc 832 := by
  intro i; fin_cases i
  · show π [0, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3, 0]
    exact (Eq.trans (st [] [0, 3] [3, 0] [1, 0, 1, 2, 3, 1, 0, 1, 2, 3] B03) (Eq.trans (st [3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3, 1, 0, 1, 2, 3] B01) (Eq.trans (st [3, 1, 0, 1] [0, 2] [2, 0] [3, 1, 0, 1, 2, 3] B02) (Eq.trans (st [3, 1, 0, 1, 2] [0, 3] [3, 0] [1, 0, 1, 2, 3] B03) (Eq.trans (st [3, 1, 0, 1, 2, 3] [0, 1, 0, 1] [1, 0, 1, 0] [2, 3] B01) (Eq.trans (st [3, 1, 0, 1, 2, 3, 1, 0, 1] [0, 2] [2, 0] [3] B02) (st [3, 1, 0, 1, 2, 3, 1, 0, 1, 2] [0, 3] [3, 0] [] B03)))))))
  · show π [1, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [1, 3] [3, 1] [1, 0, 1, 2, 3, 1, 0, 1, 2, 3] B13) (st [3] [1, 1] [] [0, 1, 2, 3, 1, 0, 1, 2, 3] Rd1))
  · show π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [2, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    rfl
  · show π [3, 3, 1, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [1, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [1, 0, 1, 2, 3, 1, 0, 1, 2, 3] Rd3)

theorem cl833 : Qc 833 := by
  intro i; fin_cases i
  · show π [0, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 2] [2, 0] [3, 0, 1, 2, 3, 1, 0, 1, 2, 3] B02) (Eq.trans (st [2] [0, 3] [3, 0] [0, 1, 2, 3, 1, 0, 1, 2, 3] B03) (st [2, 3] [0, 0] [] [1, 2, 3, 1, 0, 1, 2, 3] Rd0)))
  · show π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    rfl
  · show π [2, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (st [] [2, 2] [] [3, 0, 1, 2, 3, 1, 0, 1, 2, 3] Rd2)
  · show π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    rfl

theorem cl834 : Qc 834 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 1, 2, 3, 1, 0, 1, 2, 3] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 1, 2, 3, 1, 0, 1, 2, 3] B02) (st [3, 2] [0, 3] [3, 0] [1, 2, 3, 1, 0, 1, 2, 3] B03)))
  · show π [1, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 2, 3, 1, 2, 3, 2, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [1, 3] [3, 1] [2, 3, 1, 2, 3, 1, 0, 1, 2, 3] B13) (Eq.trans (st [3, 1, 2] [3, 1] [1, 3] [2, 3, 1, 0, 1, 2, 3] B13.symm) (Eq.trans (st [3] [1, 2, 1] [2, 1, 2] [3, 2, 3, 1, 0, 1, 2, 3] B12.symm) (Eq.trans (st [3, 2, 1] [2, 3, 2, 3] [3, 2, 3, 2] [1, 0, 1, 2, 3] B23) (st [3, 2] [1, 3] [3, 1] [2, 3, 2, 1, 0, 1, 2, 3] B13)))))
  · show π [2, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [2, 3, 2, 3, 1, 2] [3, 1] [1, 3] [0, 1, 2, 3] B13.symm) (Eq.trans (st [2, 3, 2, 3] [1, 2, 1] [2, 1, 2] [3, 0, 1, 2, 3] B12.symm) (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [2, 1, 2, 3, 0, 1, 2, 3] B23) (st [3, 2, 3] [2, 2] [] [1, 2, 3, 0, 1, 2, 3] Rd2))))
  · show π [3, 3, 2, 3, 1, 2, 3, 1, 0, 1, 2, 3] = π [2, 3, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [2, 3, 1, 2, 3, 1, 0, 1, 2, 3] Rd3)

theorem cl835 : Qc 835 := by
  intro i; fin_cases i
  · show π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
    rfl
  · show π [1, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
    exact (st [] [1, 1] [] [2, 3, 0, 1, 2, 3, 0, 1, 2, 3] Rd1)
  · show π [2, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2]
    exact (Eq.trans (st [2, 1, 2, 3, 0, 1, 2] [3, 0] [0, 3] [1, 2, 3] B03.symm) (Eq.trans (st [2, 1, 2, 3, 0, 1] [2, 0] [0, 2] [3, 1, 2, 3] B02.symm) (Eq.trans (st [] [2, 1, 2] [1, 2, 1] [3, 0, 1, 0, 2, 3, 1, 2, 3] B12) (Eq.trans (st [1, 2] [1, 3] [3, 1] [0, 1, 0, 2, 3, 1, 2, 3] B13) (Eq.trans (st [1, 2, 3] [1, 0, 1, 0] [0, 1, 0, 1] [2, 3, 1, 2, 3] B01.symm) (Eq.trans (st [1, 2, 3, 0, 1, 0, 1, 2] [3, 1] [1, 3] [2, 3] B13.symm) (Eq.trans (st [1, 2, 3, 0, 1, 0] [1, 2, 1] [2, 1, 2] [3, 2, 3] B12.symm) (Eq.trans (st [1, 2, 3, 0, 1] [0, 2] [2, 0] [1, 2, 3, 2, 3] B02) (Eq.trans (st [1, 2, 3, 0, 1, 2, 0, 1] [2, 3, 2, 3] [3, 2, 3, 2] [] B23) (Eq.trans (st [1, 2, 3, 0, 1, 2, 0] [1, 3] [3, 1] [2, 3, 2] B13) (st [1, 2, 3, 0, 1, 2] [0, 3] [3, 0] [1, 2, 3, 2] B03)))))))))))
  · show π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
    rfl

theorem cl836 : Qc 836 := by
  intro i; fin_cases i
  · show π [0, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [3, 2, 3, 1, 2, 3, 0, 1, 2, 3]
    exact (Eq.trans (st [] [0, 3] [3, 0] [2, 3, 0, 1, 2, 3, 0, 1, 2, 3] B03) (Eq.trans (st [3] [0, 2] [2, 0] [3, 0, 1, 2, 3, 0, 1, 2, 3] B02) (Eq.trans (st [3, 2] [0, 3] [3, 0] [0, 1, 2, 3, 0, 1, 2, 3] B03) (st [3, 2, 3] [0, 0] [] [1, 2, 3, 0, 1, 2, 3] Rd0))))
  · show π [1, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
    exact (st [] [1, 3] [3, 1] [2, 3, 0, 1, 2, 3, 0, 1, 2, 3] B13)
  · show π [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 2, 3]
    exact (Eq.trans (st [] [2, 3, 2, 3] [3, 2, 3, 2] [0, 1, 2, 3, 0, 1, 2, 3] B23) (Eq.trans (st [3, 2, 3] [2, 0] [0, 2] [1, 2, 3, 0, 1, 2, 3] B02.symm) (Eq.trans (st [3, 2, 3, 0] [2, 1, 2] [1, 2, 1] [3, 0, 1, 2, 3] B12) (st [3, 2, 3, 0, 1, 2] [1, 3] [3, 1] [0, 1, 2, 3] B13))))
  · show π [3, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] = π [2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
    exact (st [] [3, 3] [] [2, 3, 0, 1, 2, 3, 0, 1, 2, 3] Rd3)

theorem allcl : ∀ k, 0 ≤ k → k < 837 → Qc k :=
  (rsplit (m := 418)
    (rsplit (m := 209)
    (rsplit (m := 104)
    (rsplit (m := 52)
    (rsplit (m := 26)
    (rsplit (m := 13)
    (rsplit (m := 6)
    (rsplit (m := 3)
    (rsplit (m := 1)
    (rone (P := Qc) (a := 0) cl0)
    (rsplit (m := 2)
    (rone (P := Qc) (a := 1) cl1)
    (rone (P := Qc) (a := 2) cl2)))
    (rsplit (m := 4)
    (rone (P := Qc) (a := 3) cl3)
    (rsplit (m := 5)
    (rone (P := Qc) (a := 4) cl4)
    (rone (P := Qc) (a := 5) cl5))))
    (rsplit (m := 9)
    (rsplit (m := 7)
    (rone (P := Qc) (a := 6) cl6)
    (rsplit (m := 8)
    (rone (P := Qc) (a := 7) cl7)
    (rone (P := Qc) (a := 8) cl8)))
    (rsplit (m := 11)
    (rsplit (m := 10)
    (rone (P := Qc) (a := 9) cl9)
    (rone (P := Qc) (a := 10) cl10))
    (rsplit (m := 12)
    (rone (P := Qc) (a := 11) cl11)
    (rone (P := Qc) (a := 12) cl12)))))
    (rsplit (m := 19)
    (rsplit (m := 16)
    (rsplit (m := 14)
    (rone (P := Qc) (a := 13) cl13)
    (rsplit (m := 15)
    (rone (P := Qc) (a := 14) cl14)
    (rone (P := Qc) (a := 15) cl15)))
    (rsplit (m := 17)
    (rone (P := Qc) (a := 16) cl16)
    (rsplit (m := 18)
    (rone (P := Qc) (a := 17) cl17)
    (rone (P := Qc) (a := 18) cl18))))
    (rsplit (m := 22)
    (rsplit (m := 20)
    (rone (P := Qc) (a := 19) cl19)
    (rsplit (m := 21)
    (rone (P := Qc) (a := 20) cl20)
    (rone (P := Qc) (a := 21) cl21)))
    (rsplit (m := 24)
    (rsplit (m := 23)
    (rone (P := Qc) (a := 22) cl22)
    (rone (P := Qc) (a := 23) cl23))
    (rsplit (m := 25)
    (rone (P := Qc) (a := 24) cl24)
    (rone (P := Qc) (a := 25) cl25))))))
    (rsplit (m := 39)
    (rsplit (m := 32)
    (rsplit (m := 29)
    (rsplit (m := 27)
    (rone (P := Qc) (a := 26) cl26)
    (rsplit (m := 28)
    (rone (P := Qc) (a := 27) cl27)
    (rone (P := Qc) (a := 28) cl28)))
    (rsplit (m := 30)
    (rone (P := Qc) (a := 29) cl29)
    (rsplit (m := 31)
    (rone (P := Qc) (a := 30) cl30)
    (rone (P := Qc) (a := 31) cl31))))
    (rsplit (m := 35)
    (rsplit (m := 33)
    (rone (P := Qc) (a := 32) cl32)
    (rsplit (m := 34)
    (rone (P := Qc) (a := 33) cl33)
    (rone (P := Qc) (a := 34) cl34)))
    (rsplit (m := 37)
    (rsplit (m := 36)
    (rone (P := Qc) (a := 35) cl35)
    (rone (P := Qc) (a := 36) cl36))
    (rsplit (m := 38)
    (rone (P := Qc) (a := 37) cl37)
    (rone (P := Qc) (a := 38) cl38)))))
    (rsplit (m := 45)
    (rsplit (m := 42)
    (rsplit (m := 40)
    (rone (P := Qc) (a := 39) cl39)
    (rsplit (m := 41)
    (rone (P := Qc) (a := 40) cl40)
    (rone (P := Qc) (a := 41) cl41)))
    (rsplit (m := 43)
    (rone (P := Qc) (a := 42) cl42)
    (rsplit (m := 44)
    (rone (P := Qc) (a := 43) cl43)
    (rone (P := Qc) (a := 44) cl44))))
    (rsplit (m := 48)
    (rsplit (m := 46)
    (rone (P := Qc) (a := 45) cl45)
    (rsplit (m := 47)
    (rone (P := Qc) (a := 46) cl46)
    (rone (P := Qc) (a := 47) cl47)))
    (rsplit (m := 50)
    (rsplit (m := 49)
    (rone (P := Qc) (a := 48) cl48)
    (rone (P := Qc) (a := 49) cl49))
    (rsplit (m := 51)
    (rone (P := Qc) (a := 50) cl50)
    (rone (P := Qc) (a := 51) cl51)))))))
    (rsplit (m := 78)
    (rsplit (m := 65)
    (rsplit (m := 58)
    (rsplit (m := 55)
    (rsplit (m := 53)
    (rone (P := Qc) (a := 52) cl52)
    (rsplit (m := 54)
    (rone (P := Qc) (a := 53) cl53)
    (rone (P := Qc) (a := 54) cl54)))
    (rsplit (m := 56)
    (rone (P := Qc) (a := 55) cl55)
    (rsplit (m := 57)
    (rone (P := Qc) (a := 56) cl56)
    (rone (P := Qc) (a := 57) cl57))))
    (rsplit (m := 61)
    (rsplit (m := 59)
    (rone (P := Qc) (a := 58) cl58)
    (rsplit (m := 60)
    (rone (P := Qc) (a := 59) cl59)
    (rone (P := Qc) (a := 60) cl60)))
    (rsplit (m := 63)
    (rsplit (m := 62)
    (rone (P := Qc) (a := 61) cl61)
    (rone (P := Qc) (a := 62) cl62))
    (rsplit (m := 64)
    (rone (P := Qc) (a := 63) cl63)
    (rone (P := Qc) (a := 64) cl64)))))
    (rsplit (m := 71)
    (rsplit (m := 68)
    (rsplit (m := 66)
    (rone (P := Qc) (a := 65) cl65)
    (rsplit (m := 67)
    (rone (P := Qc) (a := 66) cl66)
    (rone (P := Qc) (a := 67) cl67)))
    (rsplit (m := 69)
    (rone (P := Qc) (a := 68) cl68)
    (rsplit (m := 70)
    (rone (P := Qc) (a := 69) cl69)
    (rone (P := Qc) (a := 70) cl70))))
    (rsplit (m := 74)
    (rsplit (m := 72)
    (rone (P := Qc) (a := 71) cl71)
    (rsplit (m := 73)
    (rone (P := Qc) (a := 72) cl72)
    (rone (P := Qc) (a := 73) cl73)))
    (rsplit (m := 76)
    (rsplit (m := 75)
    (rone (P := Qc) (a := 74) cl74)
    (rone (P := Qc) (a := 75) cl75))
    (rsplit (m := 77)
    (rone (P := Qc) (a := 76) cl76)
    (rone (P := Qc) (a := 77) cl77))))))
    (rsplit (m := 91)
    (rsplit (m := 84)
    (rsplit (m := 81)
    (rsplit (m := 79)
    (rone (P := Qc) (a := 78) cl78)
    (rsplit (m := 80)
    (rone (P := Qc) (a := 79) cl79)
    (rone (P := Qc) (a := 80) cl80)))
    (rsplit (m := 82)
    (rone (P := Qc) (a := 81) cl81)
    (rsplit (m := 83)
    (rone (P := Qc) (a := 82) cl82)
    (rone (P := Qc) (a := 83) cl83))))
    (rsplit (m := 87)
    (rsplit (m := 85)
    (rone (P := Qc) (a := 84) cl84)
    (rsplit (m := 86)
    (rone (P := Qc) (a := 85) cl85)
    (rone (P := Qc) (a := 86) cl86)))
    (rsplit (m := 89)
    (rsplit (m := 88)
    (rone (P := Qc) (a := 87) cl87)
    (rone (P := Qc) (a := 88) cl88))
    (rsplit (m := 90)
    (rone (P := Qc) (a := 89) cl89)
    (rone (P := Qc) (a := 90) cl90)))))
    (rsplit (m := 97)
    (rsplit (m := 94)
    (rsplit (m := 92)
    (rone (P := Qc) (a := 91) cl91)
    (rsplit (m := 93)
    (rone (P := Qc) (a := 92) cl92)
    (rone (P := Qc) (a := 93) cl93)))
    (rsplit (m := 95)
    (rone (P := Qc) (a := 94) cl94)
    (rsplit (m := 96)
    (rone (P := Qc) (a := 95) cl95)
    (rone (P := Qc) (a := 96) cl96))))
    (rsplit (m := 100)
    (rsplit (m := 98)
    (rone (P := Qc) (a := 97) cl97)
    (rsplit (m := 99)
    (rone (P := Qc) (a := 98) cl98)
    (rone (P := Qc) (a := 99) cl99)))
    (rsplit (m := 102)
    (rsplit (m := 101)
    (rone (P := Qc) (a := 100) cl100)
    (rone (P := Qc) (a := 101) cl101))
    (rsplit (m := 103)
    (rone (P := Qc) (a := 102) cl102)
    (rone (P := Qc) (a := 103) cl103))))))))
    (rsplit (m := 156)
    (rsplit (m := 130)
    (rsplit (m := 117)
    (rsplit (m := 110)
    (rsplit (m := 107)
    (rsplit (m := 105)
    (rone (P := Qc) (a := 104) cl104)
    (rsplit (m := 106)
    (rone (P := Qc) (a := 105) cl105)
    (rone (P := Qc) (a := 106) cl106)))
    (rsplit (m := 108)
    (rone (P := Qc) (a := 107) cl107)
    (rsplit (m := 109)
    (rone (P := Qc) (a := 108) cl108)
    (rone (P := Qc) (a := 109) cl109))))
    (rsplit (m := 113)
    (rsplit (m := 111)
    (rone (P := Qc) (a := 110) cl110)
    (rsplit (m := 112)
    (rone (P := Qc) (a := 111) cl111)
    (rone (P := Qc) (a := 112) cl112)))
    (rsplit (m := 115)
    (rsplit (m := 114)
    (rone (P := Qc) (a := 113) cl113)
    (rone (P := Qc) (a := 114) cl114))
    (rsplit (m := 116)
    (rone (P := Qc) (a := 115) cl115)
    (rone (P := Qc) (a := 116) cl116)))))
    (rsplit (m := 123)
    (rsplit (m := 120)
    (rsplit (m := 118)
    (rone (P := Qc) (a := 117) cl117)
    (rsplit (m := 119)
    (rone (P := Qc) (a := 118) cl118)
    (rone (P := Qc) (a := 119) cl119)))
    (rsplit (m := 121)
    (rone (P := Qc) (a := 120) cl120)
    (rsplit (m := 122)
    (rone (P := Qc) (a := 121) cl121)
    (rone (P := Qc) (a := 122) cl122))))
    (rsplit (m := 126)
    (rsplit (m := 124)
    (rone (P := Qc) (a := 123) cl123)
    (rsplit (m := 125)
    (rone (P := Qc) (a := 124) cl124)
    (rone (P := Qc) (a := 125) cl125)))
    (rsplit (m := 128)
    (rsplit (m := 127)
    (rone (P := Qc) (a := 126) cl126)
    (rone (P := Qc) (a := 127) cl127))
    (rsplit (m := 129)
    (rone (P := Qc) (a := 128) cl128)
    (rone (P := Qc) (a := 129) cl129))))))
    (rsplit (m := 143)
    (rsplit (m := 136)
    (rsplit (m := 133)
    (rsplit (m := 131)
    (rone (P := Qc) (a := 130) cl130)
    (rsplit (m := 132)
    (rone (P := Qc) (a := 131) cl131)
    (rone (P := Qc) (a := 132) cl132)))
    (rsplit (m := 134)
    (rone (P := Qc) (a := 133) cl133)
    (rsplit (m := 135)
    (rone (P := Qc) (a := 134) cl134)
    (rone (P := Qc) (a := 135) cl135))))
    (rsplit (m := 139)
    (rsplit (m := 137)
    (rone (P := Qc) (a := 136) cl136)
    (rsplit (m := 138)
    (rone (P := Qc) (a := 137) cl137)
    (rone (P := Qc) (a := 138) cl138)))
    (rsplit (m := 141)
    (rsplit (m := 140)
    (rone (P := Qc) (a := 139) cl139)
    (rone (P := Qc) (a := 140) cl140))
    (rsplit (m := 142)
    (rone (P := Qc) (a := 141) cl141)
    (rone (P := Qc) (a := 142) cl142)))))
    (rsplit (m := 149)
    (rsplit (m := 146)
    (rsplit (m := 144)
    (rone (P := Qc) (a := 143) cl143)
    (rsplit (m := 145)
    (rone (P := Qc) (a := 144) cl144)
    (rone (P := Qc) (a := 145) cl145)))
    (rsplit (m := 147)
    (rone (P := Qc) (a := 146) cl146)
    (rsplit (m := 148)
    (rone (P := Qc) (a := 147) cl147)
    (rone (P := Qc) (a := 148) cl148))))
    (rsplit (m := 152)
    (rsplit (m := 150)
    (rone (P := Qc) (a := 149) cl149)
    (rsplit (m := 151)
    (rone (P := Qc) (a := 150) cl150)
    (rone (P := Qc) (a := 151) cl151)))
    (rsplit (m := 154)
    (rsplit (m := 153)
    (rone (P := Qc) (a := 152) cl152)
    (rone (P := Qc) (a := 153) cl153))
    (rsplit (m := 155)
    (rone (P := Qc) (a := 154) cl154)
    (rone (P := Qc) (a := 155) cl155)))))))
    (rsplit (m := 182)
    (rsplit (m := 169)
    (rsplit (m := 162)
    (rsplit (m := 159)
    (rsplit (m := 157)
    (rone (P := Qc) (a := 156) cl156)
    (rsplit (m := 158)
    (rone (P := Qc) (a := 157) cl157)
    (rone (P := Qc) (a := 158) cl158)))
    (rsplit (m := 160)
    (rone (P := Qc) (a := 159) cl159)
    (rsplit (m := 161)
    (rone (P := Qc) (a := 160) cl160)
    (rone (P := Qc) (a := 161) cl161))))
    (rsplit (m := 165)
    (rsplit (m := 163)
    (rone (P := Qc) (a := 162) cl162)
    (rsplit (m := 164)
    (rone (P := Qc) (a := 163) cl163)
    (rone (P := Qc) (a := 164) cl164)))
    (rsplit (m := 167)
    (rsplit (m := 166)
    (rone (P := Qc) (a := 165) cl165)
    (rone (P := Qc) (a := 166) cl166))
    (rsplit (m := 168)
    (rone (P := Qc) (a := 167) cl167)
    (rone (P := Qc) (a := 168) cl168)))))
    (rsplit (m := 175)
    (rsplit (m := 172)
    (rsplit (m := 170)
    (rone (P := Qc) (a := 169) cl169)
    (rsplit (m := 171)
    (rone (P := Qc) (a := 170) cl170)
    (rone (P := Qc) (a := 171) cl171)))
    (rsplit (m := 173)
    (rone (P := Qc) (a := 172) cl172)
    (rsplit (m := 174)
    (rone (P := Qc) (a := 173) cl173)
    (rone (P := Qc) (a := 174) cl174))))
    (rsplit (m := 178)
    (rsplit (m := 176)
    (rone (P := Qc) (a := 175) cl175)
    (rsplit (m := 177)
    (rone (P := Qc) (a := 176) cl176)
    (rone (P := Qc) (a := 177) cl177)))
    (rsplit (m := 180)
    (rsplit (m := 179)
    (rone (P := Qc) (a := 178) cl178)
    (rone (P := Qc) (a := 179) cl179))
    (rsplit (m := 181)
    (rone (P := Qc) (a := 180) cl180)
    (rone (P := Qc) (a := 181) cl181))))))
    (rsplit (m := 195)
    (rsplit (m := 188)
    (rsplit (m := 185)
    (rsplit (m := 183)
    (rone (P := Qc) (a := 182) cl182)
    (rsplit (m := 184)
    (rone (P := Qc) (a := 183) cl183)
    (rone (P := Qc) (a := 184) cl184)))
    (rsplit (m := 186)
    (rone (P := Qc) (a := 185) cl185)
    (rsplit (m := 187)
    (rone (P := Qc) (a := 186) cl186)
    (rone (P := Qc) (a := 187) cl187))))
    (rsplit (m := 191)
    (rsplit (m := 189)
    (rone (P := Qc) (a := 188) cl188)
    (rsplit (m := 190)
    (rone (P := Qc) (a := 189) cl189)
    (rone (P := Qc) (a := 190) cl190)))
    (rsplit (m := 193)
    (rsplit (m := 192)
    (rone (P := Qc) (a := 191) cl191)
    (rone (P := Qc) (a := 192) cl192))
    (rsplit (m := 194)
    (rone (P := Qc) (a := 193) cl193)
    (rone (P := Qc) (a := 194) cl194)))))
    (rsplit (m := 202)
    (rsplit (m := 198)
    (rsplit (m := 196)
    (rone (P := Qc) (a := 195) cl195)
    (rsplit (m := 197)
    (rone (P := Qc) (a := 196) cl196)
    (rone (P := Qc) (a := 197) cl197)))
    (rsplit (m := 200)
    (rsplit (m := 199)
    (rone (P := Qc) (a := 198) cl198)
    (rone (P := Qc) (a := 199) cl199))
    (rsplit (m := 201)
    (rone (P := Qc) (a := 200) cl200)
    (rone (P := Qc) (a := 201) cl201))))
    (rsplit (m := 205)
    (rsplit (m := 203)
    (rone (P := Qc) (a := 202) cl202)
    (rsplit (m := 204)
    (rone (P := Qc) (a := 203) cl203)
    (rone (P := Qc) (a := 204) cl204)))
    (rsplit (m := 207)
    (rsplit (m := 206)
    (rone (P := Qc) (a := 205) cl205)
    (rone (P := Qc) (a := 206) cl206))
    (rsplit (m := 208)
    (rone (P := Qc) (a := 207) cl207)
    (rone (P := Qc) (a := 208) cl208)))))))))
    (rsplit (m := 313)
    (rsplit (m := 261)
    (rsplit (m := 235)
    (rsplit (m := 222)
    (rsplit (m := 215)
    (rsplit (m := 212)
    (rsplit (m := 210)
    (rone (P := Qc) (a := 209) cl209)
    (rsplit (m := 211)
    (rone (P := Qc) (a := 210) cl210)
    (rone (P := Qc) (a := 211) cl211)))
    (rsplit (m := 213)
    (rone (P := Qc) (a := 212) cl212)
    (rsplit (m := 214)
    (rone (P := Qc) (a := 213) cl213)
    (rone (P := Qc) (a := 214) cl214))))
    (rsplit (m := 218)
    (rsplit (m := 216)
    (rone (P := Qc) (a := 215) cl215)
    (rsplit (m := 217)
    (rone (P := Qc) (a := 216) cl216)
    (rone (P := Qc) (a := 217) cl217)))
    (rsplit (m := 220)
    (rsplit (m := 219)
    (rone (P := Qc) (a := 218) cl218)
    (rone (P := Qc) (a := 219) cl219))
    (rsplit (m := 221)
    (rone (P := Qc) (a := 220) cl220)
    (rone (P := Qc) (a := 221) cl221)))))
    (rsplit (m := 228)
    (rsplit (m := 225)
    (rsplit (m := 223)
    (rone (P := Qc) (a := 222) cl222)
    (rsplit (m := 224)
    (rone (P := Qc) (a := 223) cl223)
    (rone (P := Qc) (a := 224) cl224)))
    (rsplit (m := 226)
    (rone (P := Qc) (a := 225) cl225)
    (rsplit (m := 227)
    (rone (P := Qc) (a := 226) cl226)
    (rone (P := Qc) (a := 227) cl227))))
    (rsplit (m := 231)
    (rsplit (m := 229)
    (rone (P := Qc) (a := 228) cl228)
    (rsplit (m := 230)
    (rone (P := Qc) (a := 229) cl229)
    (rone (P := Qc) (a := 230) cl230)))
    (rsplit (m := 233)
    (rsplit (m := 232)
    (rone (P := Qc) (a := 231) cl231)
    (rone (P := Qc) (a := 232) cl232))
    (rsplit (m := 234)
    (rone (P := Qc) (a := 233) cl233)
    (rone (P := Qc) (a := 234) cl234))))))
    (rsplit (m := 248)
    (rsplit (m := 241)
    (rsplit (m := 238)
    (rsplit (m := 236)
    (rone (P := Qc) (a := 235) cl235)
    (rsplit (m := 237)
    (rone (P := Qc) (a := 236) cl236)
    (rone (P := Qc) (a := 237) cl237)))
    (rsplit (m := 239)
    (rone (P := Qc) (a := 238) cl238)
    (rsplit (m := 240)
    (rone (P := Qc) (a := 239) cl239)
    (rone (P := Qc) (a := 240) cl240))))
    (rsplit (m := 244)
    (rsplit (m := 242)
    (rone (P := Qc) (a := 241) cl241)
    (rsplit (m := 243)
    (rone (P := Qc) (a := 242) cl242)
    (rone (P := Qc) (a := 243) cl243)))
    (rsplit (m := 246)
    (rsplit (m := 245)
    (rone (P := Qc) (a := 244) cl244)
    (rone (P := Qc) (a := 245) cl245))
    (rsplit (m := 247)
    (rone (P := Qc) (a := 246) cl246)
    (rone (P := Qc) (a := 247) cl247)))))
    (rsplit (m := 254)
    (rsplit (m := 251)
    (rsplit (m := 249)
    (rone (P := Qc) (a := 248) cl248)
    (rsplit (m := 250)
    (rone (P := Qc) (a := 249) cl249)
    (rone (P := Qc) (a := 250) cl250)))
    (rsplit (m := 252)
    (rone (P := Qc) (a := 251) cl251)
    (rsplit (m := 253)
    (rone (P := Qc) (a := 252) cl252)
    (rone (P := Qc) (a := 253) cl253))))
    (rsplit (m := 257)
    (rsplit (m := 255)
    (rone (P := Qc) (a := 254) cl254)
    (rsplit (m := 256)
    (rone (P := Qc) (a := 255) cl255)
    (rone (P := Qc) (a := 256) cl256)))
    (rsplit (m := 259)
    (rsplit (m := 258)
    (rone (P := Qc) (a := 257) cl257)
    (rone (P := Qc) (a := 258) cl258))
    (rsplit (m := 260)
    (rone (P := Qc) (a := 259) cl259)
    (rone (P := Qc) (a := 260) cl260)))))))
    (rsplit (m := 287)
    (rsplit (m := 274)
    (rsplit (m := 267)
    (rsplit (m := 264)
    (rsplit (m := 262)
    (rone (P := Qc) (a := 261) cl261)
    (rsplit (m := 263)
    (rone (P := Qc) (a := 262) cl262)
    (rone (P := Qc) (a := 263) cl263)))
    (rsplit (m := 265)
    (rone (P := Qc) (a := 264) cl264)
    (rsplit (m := 266)
    (rone (P := Qc) (a := 265) cl265)
    (rone (P := Qc) (a := 266) cl266))))
    (rsplit (m := 270)
    (rsplit (m := 268)
    (rone (P := Qc) (a := 267) cl267)
    (rsplit (m := 269)
    (rone (P := Qc) (a := 268) cl268)
    (rone (P := Qc) (a := 269) cl269)))
    (rsplit (m := 272)
    (rsplit (m := 271)
    (rone (P := Qc) (a := 270) cl270)
    (rone (P := Qc) (a := 271) cl271))
    (rsplit (m := 273)
    (rone (P := Qc) (a := 272) cl272)
    (rone (P := Qc) (a := 273) cl273)))))
    (rsplit (m := 280)
    (rsplit (m := 277)
    (rsplit (m := 275)
    (rone (P := Qc) (a := 274) cl274)
    (rsplit (m := 276)
    (rone (P := Qc) (a := 275) cl275)
    (rone (P := Qc) (a := 276) cl276)))
    (rsplit (m := 278)
    (rone (P := Qc) (a := 277) cl277)
    (rsplit (m := 279)
    (rone (P := Qc) (a := 278) cl278)
    (rone (P := Qc) (a := 279) cl279))))
    (rsplit (m := 283)
    (rsplit (m := 281)
    (rone (P := Qc) (a := 280) cl280)
    (rsplit (m := 282)
    (rone (P := Qc) (a := 281) cl281)
    (rone (P := Qc) (a := 282) cl282)))
    (rsplit (m := 285)
    (rsplit (m := 284)
    (rone (P := Qc) (a := 283) cl283)
    (rone (P := Qc) (a := 284) cl284))
    (rsplit (m := 286)
    (rone (P := Qc) (a := 285) cl285)
    (rone (P := Qc) (a := 286) cl286))))))
    (rsplit (m := 300)
    (rsplit (m := 293)
    (rsplit (m := 290)
    (rsplit (m := 288)
    (rone (P := Qc) (a := 287) cl287)
    (rsplit (m := 289)
    (rone (P := Qc) (a := 288) cl288)
    (rone (P := Qc) (a := 289) cl289)))
    (rsplit (m := 291)
    (rone (P := Qc) (a := 290) cl290)
    (rsplit (m := 292)
    (rone (P := Qc) (a := 291) cl291)
    (rone (P := Qc) (a := 292) cl292))))
    (rsplit (m := 296)
    (rsplit (m := 294)
    (rone (P := Qc) (a := 293) cl293)
    (rsplit (m := 295)
    (rone (P := Qc) (a := 294) cl294)
    (rone (P := Qc) (a := 295) cl295)))
    (rsplit (m := 298)
    (rsplit (m := 297)
    (rone (P := Qc) (a := 296) cl296)
    (rone (P := Qc) (a := 297) cl297))
    (rsplit (m := 299)
    (rone (P := Qc) (a := 298) cl298)
    (rone (P := Qc) (a := 299) cl299)))))
    (rsplit (m := 306)
    (rsplit (m := 303)
    (rsplit (m := 301)
    (rone (P := Qc) (a := 300) cl300)
    (rsplit (m := 302)
    (rone (P := Qc) (a := 301) cl301)
    (rone (P := Qc) (a := 302) cl302)))
    (rsplit (m := 304)
    (rone (P := Qc) (a := 303) cl303)
    (rsplit (m := 305)
    (rone (P := Qc) (a := 304) cl304)
    (rone (P := Qc) (a := 305) cl305))))
    (rsplit (m := 309)
    (rsplit (m := 307)
    (rone (P := Qc) (a := 306) cl306)
    (rsplit (m := 308)
    (rone (P := Qc) (a := 307) cl307)
    (rone (P := Qc) (a := 308) cl308)))
    (rsplit (m := 311)
    (rsplit (m := 310)
    (rone (P := Qc) (a := 309) cl309)
    (rone (P := Qc) (a := 310) cl310))
    (rsplit (m := 312)
    (rone (P := Qc) (a := 311) cl311)
    (rone (P := Qc) (a := 312) cl312))))))))
    (rsplit (m := 365)
    (rsplit (m := 339)
    (rsplit (m := 326)
    (rsplit (m := 319)
    (rsplit (m := 316)
    (rsplit (m := 314)
    (rone (P := Qc) (a := 313) cl313)
    (rsplit (m := 315)
    (rone (P := Qc) (a := 314) cl314)
    (rone (P := Qc) (a := 315) cl315)))
    (rsplit (m := 317)
    (rone (P := Qc) (a := 316) cl316)
    (rsplit (m := 318)
    (rone (P := Qc) (a := 317) cl317)
    (rone (P := Qc) (a := 318) cl318))))
    (rsplit (m := 322)
    (rsplit (m := 320)
    (rone (P := Qc) (a := 319) cl319)
    (rsplit (m := 321)
    (rone (P := Qc) (a := 320) cl320)
    (rone (P := Qc) (a := 321) cl321)))
    (rsplit (m := 324)
    (rsplit (m := 323)
    (rone (P := Qc) (a := 322) cl322)
    (rone (P := Qc) (a := 323) cl323))
    (rsplit (m := 325)
    (rone (P := Qc) (a := 324) cl324)
    (rone (P := Qc) (a := 325) cl325)))))
    (rsplit (m := 332)
    (rsplit (m := 329)
    (rsplit (m := 327)
    (rone (P := Qc) (a := 326) cl326)
    (rsplit (m := 328)
    (rone (P := Qc) (a := 327) cl327)
    (rone (P := Qc) (a := 328) cl328)))
    (rsplit (m := 330)
    (rone (P := Qc) (a := 329) cl329)
    (rsplit (m := 331)
    (rone (P := Qc) (a := 330) cl330)
    (rone (P := Qc) (a := 331) cl331))))
    (rsplit (m := 335)
    (rsplit (m := 333)
    (rone (P := Qc) (a := 332) cl332)
    (rsplit (m := 334)
    (rone (P := Qc) (a := 333) cl333)
    (rone (P := Qc) (a := 334) cl334)))
    (rsplit (m := 337)
    (rsplit (m := 336)
    (rone (P := Qc) (a := 335) cl335)
    (rone (P := Qc) (a := 336) cl336))
    (rsplit (m := 338)
    (rone (P := Qc) (a := 337) cl337)
    (rone (P := Qc) (a := 338) cl338))))))
    (rsplit (m := 352)
    (rsplit (m := 345)
    (rsplit (m := 342)
    (rsplit (m := 340)
    (rone (P := Qc) (a := 339) cl339)
    (rsplit (m := 341)
    (rone (P := Qc) (a := 340) cl340)
    (rone (P := Qc) (a := 341) cl341)))
    (rsplit (m := 343)
    (rone (P := Qc) (a := 342) cl342)
    (rsplit (m := 344)
    (rone (P := Qc) (a := 343) cl343)
    (rone (P := Qc) (a := 344) cl344))))
    (rsplit (m := 348)
    (rsplit (m := 346)
    (rone (P := Qc) (a := 345) cl345)
    (rsplit (m := 347)
    (rone (P := Qc) (a := 346) cl346)
    (rone (P := Qc) (a := 347) cl347)))
    (rsplit (m := 350)
    (rsplit (m := 349)
    (rone (P := Qc) (a := 348) cl348)
    (rone (P := Qc) (a := 349) cl349))
    (rsplit (m := 351)
    (rone (P := Qc) (a := 350) cl350)
    (rone (P := Qc) (a := 351) cl351)))))
    (rsplit (m := 358)
    (rsplit (m := 355)
    (rsplit (m := 353)
    (rone (P := Qc) (a := 352) cl352)
    (rsplit (m := 354)
    (rone (P := Qc) (a := 353) cl353)
    (rone (P := Qc) (a := 354) cl354)))
    (rsplit (m := 356)
    (rone (P := Qc) (a := 355) cl355)
    (rsplit (m := 357)
    (rone (P := Qc) (a := 356) cl356)
    (rone (P := Qc) (a := 357) cl357))))
    (rsplit (m := 361)
    (rsplit (m := 359)
    (rone (P := Qc) (a := 358) cl358)
    (rsplit (m := 360)
    (rone (P := Qc) (a := 359) cl359)
    (rone (P := Qc) (a := 360) cl360)))
    (rsplit (m := 363)
    (rsplit (m := 362)
    (rone (P := Qc) (a := 361) cl361)
    (rone (P := Qc) (a := 362) cl362))
    (rsplit (m := 364)
    (rone (P := Qc) (a := 363) cl363)
    (rone (P := Qc) (a := 364) cl364)))))))
    (rsplit (m := 391)
    (rsplit (m := 378)
    (rsplit (m := 371)
    (rsplit (m := 368)
    (rsplit (m := 366)
    (rone (P := Qc) (a := 365) cl365)
    (rsplit (m := 367)
    (rone (P := Qc) (a := 366) cl366)
    (rone (P := Qc) (a := 367) cl367)))
    (rsplit (m := 369)
    (rone (P := Qc) (a := 368) cl368)
    (rsplit (m := 370)
    (rone (P := Qc) (a := 369) cl369)
    (rone (P := Qc) (a := 370) cl370))))
    (rsplit (m := 374)
    (rsplit (m := 372)
    (rone (P := Qc) (a := 371) cl371)
    (rsplit (m := 373)
    (rone (P := Qc) (a := 372) cl372)
    (rone (P := Qc) (a := 373) cl373)))
    (rsplit (m := 376)
    (rsplit (m := 375)
    (rone (P := Qc) (a := 374) cl374)
    (rone (P := Qc) (a := 375) cl375))
    (rsplit (m := 377)
    (rone (P := Qc) (a := 376) cl376)
    (rone (P := Qc) (a := 377) cl377)))))
    (rsplit (m := 384)
    (rsplit (m := 381)
    (rsplit (m := 379)
    (rone (P := Qc) (a := 378) cl378)
    (rsplit (m := 380)
    (rone (P := Qc) (a := 379) cl379)
    (rone (P := Qc) (a := 380) cl380)))
    (rsplit (m := 382)
    (rone (P := Qc) (a := 381) cl381)
    (rsplit (m := 383)
    (rone (P := Qc) (a := 382) cl382)
    (rone (P := Qc) (a := 383) cl383))))
    (rsplit (m := 387)
    (rsplit (m := 385)
    (rone (P := Qc) (a := 384) cl384)
    (rsplit (m := 386)
    (rone (P := Qc) (a := 385) cl385)
    (rone (P := Qc) (a := 386) cl386)))
    (rsplit (m := 389)
    (rsplit (m := 388)
    (rone (P := Qc) (a := 387) cl387)
    (rone (P := Qc) (a := 388) cl388))
    (rsplit (m := 390)
    (rone (P := Qc) (a := 389) cl389)
    (rone (P := Qc) (a := 390) cl390))))))
    (rsplit (m := 404)
    (rsplit (m := 397)
    (rsplit (m := 394)
    (rsplit (m := 392)
    (rone (P := Qc) (a := 391) cl391)
    (rsplit (m := 393)
    (rone (P := Qc) (a := 392) cl392)
    (rone (P := Qc) (a := 393) cl393)))
    (rsplit (m := 395)
    (rone (P := Qc) (a := 394) cl394)
    (rsplit (m := 396)
    (rone (P := Qc) (a := 395) cl395)
    (rone (P := Qc) (a := 396) cl396))))
    (rsplit (m := 400)
    (rsplit (m := 398)
    (rone (P := Qc) (a := 397) cl397)
    (rsplit (m := 399)
    (rone (P := Qc) (a := 398) cl398)
    (rone (P := Qc) (a := 399) cl399)))
    (rsplit (m := 402)
    (rsplit (m := 401)
    (rone (P := Qc) (a := 400) cl400)
    (rone (P := Qc) (a := 401) cl401))
    (rsplit (m := 403)
    (rone (P := Qc) (a := 402) cl402)
    (rone (P := Qc) (a := 403) cl403)))))
    (rsplit (m := 411)
    (rsplit (m := 407)
    (rsplit (m := 405)
    (rone (P := Qc) (a := 404) cl404)
    (rsplit (m := 406)
    (rone (P := Qc) (a := 405) cl405)
    (rone (P := Qc) (a := 406) cl406)))
    (rsplit (m := 409)
    (rsplit (m := 408)
    (rone (P := Qc) (a := 407) cl407)
    (rone (P := Qc) (a := 408) cl408))
    (rsplit (m := 410)
    (rone (P := Qc) (a := 409) cl409)
    (rone (P := Qc) (a := 410) cl410))))
    (rsplit (m := 414)
    (rsplit (m := 412)
    (rone (P := Qc) (a := 411) cl411)
    (rsplit (m := 413)
    (rone (P := Qc) (a := 412) cl412)
    (rone (P := Qc) (a := 413) cl413)))
    (rsplit (m := 416)
    (rsplit (m := 415)
    (rone (P := Qc) (a := 414) cl414)
    (rone (P := Qc) (a := 415) cl415))
    (rsplit (m := 417)
    (rone (P := Qc) (a := 416) cl416)
    (rone (P := Qc) (a := 417) cl417))))))))))
    (rsplit (m := 627)
    (rsplit (m := 522)
    (rsplit (m := 470)
    (rsplit (m := 444)
    (rsplit (m := 431)
    (rsplit (m := 424)
    (rsplit (m := 421)
    (rsplit (m := 419)
    (rone (P := Qc) (a := 418) cl418)
    (rsplit (m := 420)
    (rone (P := Qc) (a := 419) cl419)
    (rone (P := Qc) (a := 420) cl420)))
    (rsplit (m := 422)
    (rone (P := Qc) (a := 421) cl421)
    (rsplit (m := 423)
    (rone (P := Qc) (a := 422) cl422)
    (rone (P := Qc) (a := 423) cl423))))
    (rsplit (m := 427)
    (rsplit (m := 425)
    (rone (P := Qc) (a := 424) cl424)
    (rsplit (m := 426)
    (rone (P := Qc) (a := 425) cl425)
    (rone (P := Qc) (a := 426) cl426)))
    (rsplit (m := 429)
    (rsplit (m := 428)
    (rone (P := Qc) (a := 427) cl427)
    (rone (P := Qc) (a := 428) cl428))
    (rsplit (m := 430)
    (rone (P := Qc) (a := 429) cl429)
    (rone (P := Qc) (a := 430) cl430)))))
    (rsplit (m := 437)
    (rsplit (m := 434)
    (rsplit (m := 432)
    (rone (P := Qc) (a := 431) cl431)
    (rsplit (m := 433)
    (rone (P := Qc) (a := 432) cl432)
    (rone (P := Qc) (a := 433) cl433)))
    (rsplit (m := 435)
    (rone (P := Qc) (a := 434) cl434)
    (rsplit (m := 436)
    (rone (P := Qc) (a := 435) cl435)
    (rone (P := Qc) (a := 436) cl436))))
    (rsplit (m := 440)
    (rsplit (m := 438)
    (rone (P := Qc) (a := 437) cl437)
    (rsplit (m := 439)
    (rone (P := Qc) (a := 438) cl438)
    (rone (P := Qc) (a := 439) cl439)))
    (rsplit (m := 442)
    (rsplit (m := 441)
    (rone (P := Qc) (a := 440) cl440)
    (rone (P := Qc) (a := 441) cl441))
    (rsplit (m := 443)
    (rone (P := Qc) (a := 442) cl442)
    (rone (P := Qc) (a := 443) cl443))))))
    (rsplit (m := 457)
    (rsplit (m := 450)
    (rsplit (m := 447)
    (rsplit (m := 445)
    (rone (P := Qc) (a := 444) cl444)
    (rsplit (m := 446)
    (rone (P := Qc) (a := 445) cl445)
    (rone (P := Qc) (a := 446) cl446)))
    (rsplit (m := 448)
    (rone (P := Qc) (a := 447) cl447)
    (rsplit (m := 449)
    (rone (P := Qc) (a := 448) cl448)
    (rone (P := Qc) (a := 449) cl449))))
    (rsplit (m := 453)
    (rsplit (m := 451)
    (rone (P := Qc) (a := 450) cl450)
    (rsplit (m := 452)
    (rone (P := Qc) (a := 451) cl451)
    (rone (P := Qc) (a := 452) cl452)))
    (rsplit (m := 455)
    (rsplit (m := 454)
    (rone (P := Qc) (a := 453) cl453)
    (rone (P := Qc) (a := 454) cl454))
    (rsplit (m := 456)
    (rone (P := Qc) (a := 455) cl455)
    (rone (P := Qc) (a := 456) cl456)))))
    (rsplit (m := 463)
    (rsplit (m := 460)
    (rsplit (m := 458)
    (rone (P := Qc) (a := 457) cl457)
    (rsplit (m := 459)
    (rone (P := Qc) (a := 458) cl458)
    (rone (P := Qc) (a := 459) cl459)))
    (rsplit (m := 461)
    (rone (P := Qc) (a := 460) cl460)
    (rsplit (m := 462)
    (rone (P := Qc) (a := 461) cl461)
    (rone (P := Qc) (a := 462) cl462))))
    (rsplit (m := 466)
    (rsplit (m := 464)
    (rone (P := Qc) (a := 463) cl463)
    (rsplit (m := 465)
    (rone (P := Qc) (a := 464) cl464)
    (rone (P := Qc) (a := 465) cl465)))
    (rsplit (m := 468)
    (rsplit (m := 467)
    (rone (P := Qc) (a := 466) cl466)
    (rone (P := Qc) (a := 467) cl467))
    (rsplit (m := 469)
    (rone (P := Qc) (a := 468) cl468)
    (rone (P := Qc) (a := 469) cl469)))))))
    (rsplit (m := 496)
    (rsplit (m := 483)
    (rsplit (m := 476)
    (rsplit (m := 473)
    (rsplit (m := 471)
    (rone (P := Qc) (a := 470) cl470)
    (rsplit (m := 472)
    (rone (P := Qc) (a := 471) cl471)
    (rone (P := Qc) (a := 472) cl472)))
    (rsplit (m := 474)
    (rone (P := Qc) (a := 473) cl473)
    (rsplit (m := 475)
    (rone (P := Qc) (a := 474) cl474)
    (rone (P := Qc) (a := 475) cl475))))
    (rsplit (m := 479)
    (rsplit (m := 477)
    (rone (P := Qc) (a := 476) cl476)
    (rsplit (m := 478)
    (rone (P := Qc) (a := 477) cl477)
    (rone (P := Qc) (a := 478) cl478)))
    (rsplit (m := 481)
    (rsplit (m := 480)
    (rone (P := Qc) (a := 479) cl479)
    (rone (P := Qc) (a := 480) cl480))
    (rsplit (m := 482)
    (rone (P := Qc) (a := 481) cl481)
    (rone (P := Qc) (a := 482) cl482)))))
    (rsplit (m := 489)
    (rsplit (m := 486)
    (rsplit (m := 484)
    (rone (P := Qc) (a := 483) cl483)
    (rsplit (m := 485)
    (rone (P := Qc) (a := 484) cl484)
    (rone (P := Qc) (a := 485) cl485)))
    (rsplit (m := 487)
    (rone (P := Qc) (a := 486) cl486)
    (rsplit (m := 488)
    (rone (P := Qc) (a := 487) cl487)
    (rone (P := Qc) (a := 488) cl488))))
    (rsplit (m := 492)
    (rsplit (m := 490)
    (rone (P := Qc) (a := 489) cl489)
    (rsplit (m := 491)
    (rone (P := Qc) (a := 490) cl490)
    (rone (P := Qc) (a := 491) cl491)))
    (rsplit (m := 494)
    (rsplit (m := 493)
    (rone (P := Qc) (a := 492) cl492)
    (rone (P := Qc) (a := 493) cl493))
    (rsplit (m := 495)
    (rone (P := Qc) (a := 494) cl494)
    (rone (P := Qc) (a := 495) cl495))))))
    (rsplit (m := 509)
    (rsplit (m := 502)
    (rsplit (m := 499)
    (rsplit (m := 497)
    (rone (P := Qc) (a := 496) cl496)
    (rsplit (m := 498)
    (rone (P := Qc) (a := 497) cl497)
    (rone (P := Qc) (a := 498) cl498)))
    (rsplit (m := 500)
    (rone (P := Qc) (a := 499) cl499)
    (rsplit (m := 501)
    (rone (P := Qc) (a := 500) cl500)
    (rone (P := Qc) (a := 501) cl501))))
    (rsplit (m := 505)
    (rsplit (m := 503)
    (rone (P := Qc) (a := 502) cl502)
    (rsplit (m := 504)
    (rone (P := Qc) (a := 503) cl503)
    (rone (P := Qc) (a := 504) cl504)))
    (rsplit (m := 507)
    (rsplit (m := 506)
    (rone (P := Qc) (a := 505) cl505)
    (rone (P := Qc) (a := 506) cl506))
    (rsplit (m := 508)
    (rone (P := Qc) (a := 507) cl507)
    (rone (P := Qc) (a := 508) cl508)))))
    (rsplit (m := 515)
    (rsplit (m := 512)
    (rsplit (m := 510)
    (rone (P := Qc) (a := 509) cl509)
    (rsplit (m := 511)
    (rone (P := Qc) (a := 510) cl510)
    (rone (P := Qc) (a := 511) cl511)))
    (rsplit (m := 513)
    (rone (P := Qc) (a := 512) cl512)
    (rsplit (m := 514)
    (rone (P := Qc) (a := 513) cl513)
    (rone (P := Qc) (a := 514) cl514))))
    (rsplit (m := 518)
    (rsplit (m := 516)
    (rone (P := Qc) (a := 515) cl515)
    (rsplit (m := 517)
    (rone (P := Qc) (a := 516) cl516)
    (rone (P := Qc) (a := 517) cl517)))
    (rsplit (m := 520)
    (rsplit (m := 519)
    (rone (P := Qc) (a := 518) cl518)
    (rone (P := Qc) (a := 519) cl519))
    (rsplit (m := 521)
    (rone (P := Qc) (a := 520) cl520)
    (rone (P := Qc) (a := 521) cl521))))))))
    (rsplit (m := 574)
    (rsplit (m := 548)
    (rsplit (m := 535)
    (rsplit (m := 528)
    (rsplit (m := 525)
    (rsplit (m := 523)
    (rone (P := Qc) (a := 522) cl522)
    (rsplit (m := 524)
    (rone (P := Qc) (a := 523) cl523)
    (rone (P := Qc) (a := 524) cl524)))
    (rsplit (m := 526)
    (rone (P := Qc) (a := 525) cl525)
    (rsplit (m := 527)
    (rone (P := Qc) (a := 526) cl526)
    (rone (P := Qc) (a := 527) cl527))))
    (rsplit (m := 531)
    (rsplit (m := 529)
    (rone (P := Qc) (a := 528) cl528)
    (rsplit (m := 530)
    (rone (P := Qc) (a := 529) cl529)
    (rone (P := Qc) (a := 530) cl530)))
    (rsplit (m := 533)
    (rsplit (m := 532)
    (rone (P := Qc) (a := 531) cl531)
    (rone (P := Qc) (a := 532) cl532))
    (rsplit (m := 534)
    (rone (P := Qc) (a := 533) cl533)
    (rone (P := Qc) (a := 534) cl534)))))
    (rsplit (m := 541)
    (rsplit (m := 538)
    (rsplit (m := 536)
    (rone (P := Qc) (a := 535) cl535)
    (rsplit (m := 537)
    (rone (P := Qc) (a := 536) cl536)
    (rone (P := Qc) (a := 537) cl537)))
    (rsplit (m := 539)
    (rone (P := Qc) (a := 538) cl538)
    (rsplit (m := 540)
    (rone (P := Qc) (a := 539) cl539)
    (rone (P := Qc) (a := 540) cl540))))
    (rsplit (m := 544)
    (rsplit (m := 542)
    (rone (P := Qc) (a := 541) cl541)
    (rsplit (m := 543)
    (rone (P := Qc) (a := 542) cl542)
    (rone (P := Qc) (a := 543) cl543)))
    (rsplit (m := 546)
    (rsplit (m := 545)
    (rone (P := Qc) (a := 544) cl544)
    (rone (P := Qc) (a := 545) cl545))
    (rsplit (m := 547)
    (rone (P := Qc) (a := 546) cl546)
    (rone (P := Qc) (a := 547) cl547))))))
    (rsplit (m := 561)
    (rsplit (m := 554)
    (rsplit (m := 551)
    (rsplit (m := 549)
    (rone (P := Qc) (a := 548) cl548)
    (rsplit (m := 550)
    (rone (P := Qc) (a := 549) cl549)
    (rone (P := Qc) (a := 550) cl550)))
    (rsplit (m := 552)
    (rone (P := Qc) (a := 551) cl551)
    (rsplit (m := 553)
    (rone (P := Qc) (a := 552) cl552)
    (rone (P := Qc) (a := 553) cl553))))
    (rsplit (m := 557)
    (rsplit (m := 555)
    (rone (P := Qc) (a := 554) cl554)
    (rsplit (m := 556)
    (rone (P := Qc) (a := 555) cl555)
    (rone (P := Qc) (a := 556) cl556)))
    (rsplit (m := 559)
    (rsplit (m := 558)
    (rone (P := Qc) (a := 557) cl557)
    (rone (P := Qc) (a := 558) cl558))
    (rsplit (m := 560)
    (rone (P := Qc) (a := 559) cl559)
    (rone (P := Qc) (a := 560) cl560)))))
    (rsplit (m := 567)
    (rsplit (m := 564)
    (rsplit (m := 562)
    (rone (P := Qc) (a := 561) cl561)
    (rsplit (m := 563)
    (rone (P := Qc) (a := 562) cl562)
    (rone (P := Qc) (a := 563) cl563)))
    (rsplit (m := 565)
    (rone (P := Qc) (a := 564) cl564)
    (rsplit (m := 566)
    (rone (P := Qc) (a := 565) cl565)
    (rone (P := Qc) (a := 566) cl566))))
    (rsplit (m := 570)
    (rsplit (m := 568)
    (rone (P := Qc) (a := 567) cl567)
    (rsplit (m := 569)
    (rone (P := Qc) (a := 568) cl568)
    (rone (P := Qc) (a := 569) cl569)))
    (rsplit (m := 572)
    (rsplit (m := 571)
    (rone (P := Qc) (a := 570) cl570)
    (rone (P := Qc) (a := 571) cl571))
    (rsplit (m := 573)
    (rone (P := Qc) (a := 572) cl572)
    (rone (P := Qc) (a := 573) cl573)))))))
    (rsplit (m := 600)
    (rsplit (m := 587)
    (rsplit (m := 580)
    (rsplit (m := 577)
    (rsplit (m := 575)
    (rone (P := Qc) (a := 574) cl574)
    (rsplit (m := 576)
    (rone (P := Qc) (a := 575) cl575)
    (rone (P := Qc) (a := 576) cl576)))
    (rsplit (m := 578)
    (rone (P := Qc) (a := 577) cl577)
    (rsplit (m := 579)
    (rone (P := Qc) (a := 578) cl578)
    (rone (P := Qc) (a := 579) cl579))))
    (rsplit (m := 583)
    (rsplit (m := 581)
    (rone (P := Qc) (a := 580) cl580)
    (rsplit (m := 582)
    (rone (P := Qc) (a := 581) cl581)
    (rone (P := Qc) (a := 582) cl582)))
    (rsplit (m := 585)
    (rsplit (m := 584)
    (rone (P := Qc) (a := 583) cl583)
    (rone (P := Qc) (a := 584) cl584))
    (rsplit (m := 586)
    (rone (P := Qc) (a := 585) cl585)
    (rone (P := Qc) (a := 586) cl586)))))
    (rsplit (m := 593)
    (rsplit (m := 590)
    (rsplit (m := 588)
    (rone (P := Qc) (a := 587) cl587)
    (rsplit (m := 589)
    (rone (P := Qc) (a := 588) cl588)
    (rone (P := Qc) (a := 589) cl589)))
    (rsplit (m := 591)
    (rone (P := Qc) (a := 590) cl590)
    (rsplit (m := 592)
    (rone (P := Qc) (a := 591) cl591)
    (rone (P := Qc) (a := 592) cl592))))
    (rsplit (m := 596)
    (rsplit (m := 594)
    (rone (P := Qc) (a := 593) cl593)
    (rsplit (m := 595)
    (rone (P := Qc) (a := 594) cl594)
    (rone (P := Qc) (a := 595) cl595)))
    (rsplit (m := 598)
    (rsplit (m := 597)
    (rone (P := Qc) (a := 596) cl596)
    (rone (P := Qc) (a := 597) cl597))
    (rsplit (m := 599)
    (rone (P := Qc) (a := 598) cl598)
    (rone (P := Qc) (a := 599) cl599))))))
    (rsplit (m := 613)
    (rsplit (m := 606)
    (rsplit (m := 603)
    (rsplit (m := 601)
    (rone (P := Qc) (a := 600) cl600)
    (rsplit (m := 602)
    (rone (P := Qc) (a := 601) cl601)
    (rone (P := Qc) (a := 602) cl602)))
    (rsplit (m := 604)
    (rone (P := Qc) (a := 603) cl603)
    (rsplit (m := 605)
    (rone (P := Qc) (a := 604) cl604)
    (rone (P := Qc) (a := 605) cl605))))
    (rsplit (m := 609)
    (rsplit (m := 607)
    (rone (P := Qc) (a := 606) cl606)
    (rsplit (m := 608)
    (rone (P := Qc) (a := 607) cl607)
    (rone (P := Qc) (a := 608) cl608)))
    (rsplit (m := 611)
    (rsplit (m := 610)
    (rone (P := Qc) (a := 609) cl609)
    (rone (P := Qc) (a := 610) cl610))
    (rsplit (m := 612)
    (rone (P := Qc) (a := 611) cl611)
    (rone (P := Qc) (a := 612) cl612)))))
    (rsplit (m := 620)
    (rsplit (m := 616)
    (rsplit (m := 614)
    (rone (P := Qc) (a := 613) cl613)
    (rsplit (m := 615)
    (rone (P := Qc) (a := 614) cl614)
    (rone (P := Qc) (a := 615) cl615)))
    (rsplit (m := 618)
    (rsplit (m := 617)
    (rone (P := Qc) (a := 616) cl616)
    (rone (P := Qc) (a := 617) cl617))
    (rsplit (m := 619)
    (rone (P := Qc) (a := 618) cl618)
    (rone (P := Qc) (a := 619) cl619))))
    (rsplit (m := 623)
    (rsplit (m := 621)
    (rone (P := Qc) (a := 620) cl620)
    (rsplit (m := 622)
    (rone (P := Qc) (a := 621) cl621)
    (rone (P := Qc) (a := 622) cl622)))
    (rsplit (m := 625)
    (rsplit (m := 624)
    (rone (P := Qc) (a := 623) cl623)
    (rone (P := Qc) (a := 624) cl624))
    (rsplit (m := 626)
    (rone (P := Qc) (a := 625) cl625)
    (rone (P := Qc) (a := 626) cl626)))))))))
    (rsplit (m := 732)
    (rsplit (m := 679)
    (rsplit (m := 653)
    (rsplit (m := 640)
    (rsplit (m := 633)
    (rsplit (m := 630)
    (rsplit (m := 628)
    (rone (P := Qc) (a := 627) cl627)
    (rsplit (m := 629)
    (rone (P := Qc) (a := 628) cl628)
    (rone (P := Qc) (a := 629) cl629)))
    (rsplit (m := 631)
    (rone (P := Qc) (a := 630) cl630)
    (rsplit (m := 632)
    (rone (P := Qc) (a := 631) cl631)
    (rone (P := Qc) (a := 632) cl632))))
    (rsplit (m := 636)
    (rsplit (m := 634)
    (rone (P := Qc) (a := 633) cl633)
    (rsplit (m := 635)
    (rone (P := Qc) (a := 634) cl634)
    (rone (P := Qc) (a := 635) cl635)))
    (rsplit (m := 638)
    (rsplit (m := 637)
    (rone (P := Qc) (a := 636) cl636)
    (rone (P := Qc) (a := 637) cl637))
    (rsplit (m := 639)
    (rone (P := Qc) (a := 638) cl638)
    (rone (P := Qc) (a := 639) cl639)))))
    (rsplit (m := 646)
    (rsplit (m := 643)
    (rsplit (m := 641)
    (rone (P := Qc) (a := 640) cl640)
    (rsplit (m := 642)
    (rone (P := Qc) (a := 641) cl641)
    (rone (P := Qc) (a := 642) cl642)))
    (rsplit (m := 644)
    (rone (P := Qc) (a := 643) cl643)
    (rsplit (m := 645)
    (rone (P := Qc) (a := 644) cl644)
    (rone (P := Qc) (a := 645) cl645))))
    (rsplit (m := 649)
    (rsplit (m := 647)
    (rone (P := Qc) (a := 646) cl646)
    (rsplit (m := 648)
    (rone (P := Qc) (a := 647) cl647)
    (rone (P := Qc) (a := 648) cl648)))
    (rsplit (m := 651)
    (rsplit (m := 650)
    (rone (P := Qc) (a := 649) cl649)
    (rone (P := Qc) (a := 650) cl650))
    (rsplit (m := 652)
    (rone (P := Qc) (a := 651) cl651)
    (rone (P := Qc) (a := 652) cl652))))))
    (rsplit (m := 666)
    (rsplit (m := 659)
    (rsplit (m := 656)
    (rsplit (m := 654)
    (rone (P := Qc) (a := 653) cl653)
    (rsplit (m := 655)
    (rone (P := Qc) (a := 654) cl654)
    (rone (P := Qc) (a := 655) cl655)))
    (rsplit (m := 657)
    (rone (P := Qc) (a := 656) cl656)
    (rsplit (m := 658)
    (rone (P := Qc) (a := 657) cl657)
    (rone (P := Qc) (a := 658) cl658))))
    (rsplit (m := 662)
    (rsplit (m := 660)
    (rone (P := Qc) (a := 659) cl659)
    (rsplit (m := 661)
    (rone (P := Qc) (a := 660) cl660)
    (rone (P := Qc) (a := 661) cl661)))
    (rsplit (m := 664)
    (rsplit (m := 663)
    (rone (P := Qc) (a := 662) cl662)
    (rone (P := Qc) (a := 663) cl663))
    (rsplit (m := 665)
    (rone (P := Qc) (a := 664) cl664)
    (rone (P := Qc) (a := 665) cl665)))))
    (rsplit (m := 672)
    (rsplit (m := 669)
    (rsplit (m := 667)
    (rone (P := Qc) (a := 666) cl666)
    (rsplit (m := 668)
    (rone (P := Qc) (a := 667) cl667)
    (rone (P := Qc) (a := 668) cl668)))
    (rsplit (m := 670)
    (rone (P := Qc) (a := 669) cl669)
    (rsplit (m := 671)
    (rone (P := Qc) (a := 670) cl670)
    (rone (P := Qc) (a := 671) cl671))))
    (rsplit (m := 675)
    (rsplit (m := 673)
    (rone (P := Qc) (a := 672) cl672)
    (rsplit (m := 674)
    (rone (P := Qc) (a := 673) cl673)
    (rone (P := Qc) (a := 674) cl674)))
    (rsplit (m := 677)
    (rsplit (m := 676)
    (rone (P := Qc) (a := 675) cl675)
    (rone (P := Qc) (a := 676) cl676))
    (rsplit (m := 678)
    (rone (P := Qc) (a := 677) cl677)
    (rone (P := Qc) (a := 678) cl678)))))))
    (rsplit (m := 705)
    (rsplit (m := 692)
    (rsplit (m := 685)
    (rsplit (m := 682)
    (rsplit (m := 680)
    (rone (P := Qc) (a := 679) cl679)
    (rsplit (m := 681)
    (rone (P := Qc) (a := 680) cl680)
    (rone (P := Qc) (a := 681) cl681)))
    (rsplit (m := 683)
    (rone (P := Qc) (a := 682) cl682)
    (rsplit (m := 684)
    (rone (P := Qc) (a := 683) cl683)
    (rone (P := Qc) (a := 684) cl684))))
    (rsplit (m := 688)
    (rsplit (m := 686)
    (rone (P := Qc) (a := 685) cl685)
    (rsplit (m := 687)
    (rone (P := Qc) (a := 686) cl686)
    (rone (P := Qc) (a := 687) cl687)))
    (rsplit (m := 690)
    (rsplit (m := 689)
    (rone (P := Qc) (a := 688) cl688)
    (rone (P := Qc) (a := 689) cl689))
    (rsplit (m := 691)
    (rone (P := Qc) (a := 690) cl690)
    (rone (P := Qc) (a := 691) cl691)))))
    (rsplit (m := 698)
    (rsplit (m := 695)
    (rsplit (m := 693)
    (rone (P := Qc) (a := 692) cl692)
    (rsplit (m := 694)
    (rone (P := Qc) (a := 693) cl693)
    (rone (P := Qc) (a := 694) cl694)))
    (rsplit (m := 696)
    (rone (P := Qc) (a := 695) cl695)
    (rsplit (m := 697)
    (rone (P := Qc) (a := 696) cl696)
    (rone (P := Qc) (a := 697) cl697))))
    (rsplit (m := 701)
    (rsplit (m := 699)
    (rone (P := Qc) (a := 698) cl698)
    (rsplit (m := 700)
    (rone (P := Qc) (a := 699) cl699)
    (rone (P := Qc) (a := 700) cl700)))
    (rsplit (m := 703)
    (rsplit (m := 702)
    (rone (P := Qc) (a := 701) cl701)
    (rone (P := Qc) (a := 702) cl702))
    (rsplit (m := 704)
    (rone (P := Qc) (a := 703) cl703)
    (rone (P := Qc) (a := 704) cl704))))))
    (rsplit (m := 718)
    (rsplit (m := 711)
    (rsplit (m := 708)
    (rsplit (m := 706)
    (rone (P := Qc) (a := 705) cl705)
    (rsplit (m := 707)
    (rone (P := Qc) (a := 706) cl706)
    (rone (P := Qc) (a := 707) cl707)))
    (rsplit (m := 709)
    (rone (P := Qc) (a := 708) cl708)
    (rsplit (m := 710)
    (rone (P := Qc) (a := 709) cl709)
    (rone (P := Qc) (a := 710) cl710))))
    (rsplit (m := 714)
    (rsplit (m := 712)
    (rone (P := Qc) (a := 711) cl711)
    (rsplit (m := 713)
    (rone (P := Qc) (a := 712) cl712)
    (rone (P := Qc) (a := 713) cl713)))
    (rsplit (m := 716)
    (rsplit (m := 715)
    (rone (P := Qc) (a := 714) cl714)
    (rone (P := Qc) (a := 715) cl715))
    (rsplit (m := 717)
    (rone (P := Qc) (a := 716) cl716)
    (rone (P := Qc) (a := 717) cl717)))))
    (rsplit (m := 725)
    (rsplit (m := 721)
    (rsplit (m := 719)
    (rone (P := Qc) (a := 718) cl718)
    (rsplit (m := 720)
    (rone (P := Qc) (a := 719) cl719)
    (rone (P := Qc) (a := 720) cl720)))
    (rsplit (m := 723)
    (rsplit (m := 722)
    (rone (P := Qc) (a := 721) cl721)
    (rone (P := Qc) (a := 722) cl722))
    (rsplit (m := 724)
    (rone (P := Qc) (a := 723) cl723)
    (rone (P := Qc) (a := 724) cl724))))
    (rsplit (m := 728)
    (rsplit (m := 726)
    (rone (P := Qc) (a := 725) cl725)
    (rsplit (m := 727)
    (rone (P := Qc) (a := 726) cl726)
    (rone (P := Qc) (a := 727) cl727)))
    (rsplit (m := 730)
    (rsplit (m := 729)
    (rone (P := Qc) (a := 728) cl728)
    (rone (P := Qc) (a := 729) cl729))
    (rsplit (m := 731)
    (rone (P := Qc) (a := 730) cl730)
    (rone (P := Qc) (a := 731) cl731))))))))
    (rsplit (m := 784)
    (rsplit (m := 758)
    (rsplit (m := 745)
    (rsplit (m := 738)
    (rsplit (m := 735)
    (rsplit (m := 733)
    (rone (P := Qc) (a := 732) cl732)
    (rsplit (m := 734)
    (rone (P := Qc) (a := 733) cl733)
    (rone (P := Qc) (a := 734) cl734)))
    (rsplit (m := 736)
    (rone (P := Qc) (a := 735) cl735)
    (rsplit (m := 737)
    (rone (P := Qc) (a := 736) cl736)
    (rone (P := Qc) (a := 737) cl737))))
    (rsplit (m := 741)
    (rsplit (m := 739)
    (rone (P := Qc) (a := 738) cl738)
    (rsplit (m := 740)
    (rone (P := Qc) (a := 739) cl739)
    (rone (P := Qc) (a := 740) cl740)))
    (rsplit (m := 743)
    (rsplit (m := 742)
    (rone (P := Qc) (a := 741) cl741)
    (rone (P := Qc) (a := 742) cl742))
    (rsplit (m := 744)
    (rone (P := Qc) (a := 743) cl743)
    (rone (P := Qc) (a := 744) cl744)))))
    (rsplit (m := 751)
    (rsplit (m := 748)
    (rsplit (m := 746)
    (rone (P := Qc) (a := 745) cl745)
    (rsplit (m := 747)
    (rone (P := Qc) (a := 746) cl746)
    (rone (P := Qc) (a := 747) cl747)))
    (rsplit (m := 749)
    (rone (P := Qc) (a := 748) cl748)
    (rsplit (m := 750)
    (rone (P := Qc) (a := 749) cl749)
    (rone (P := Qc) (a := 750) cl750))))
    (rsplit (m := 754)
    (rsplit (m := 752)
    (rone (P := Qc) (a := 751) cl751)
    (rsplit (m := 753)
    (rone (P := Qc) (a := 752) cl752)
    (rone (P := Qc) (a := 753) cl753)))
    (rsplit (m := 756)
    (rsplit (m := 755)
    (rone (P := Qc) (a := 754) cl754)
    (rone (P := Qc) (a := 755) cl755))
    (rsplit (m := 757)
    (rone (P := Qc) (a := 756) cl756)
    (rone (P := Qc) (a := 757) cl757))))))
    (rsplit (m := 771)
    (rsplit (m := 764)
    (rsplit (m := 761)
    (rsplit (m := 759)
    (rone (P := Qc) (a := 758) cl758)
    (rsplit (m := 760)
    (rone (P := Qc) (a := 759) cl759)
    (rone (P := Qc) (a := 760) cl760)))
    (rsplit (m := 762)
    (rone (P := Qc) (a := 761) cl761)
    (rsplit (m := 763)
    (rone (P := Qc) (a := 762) cl762)
    (rone (P := Qc) (a := 763) cl763))))
    (rsplit (m := 767)
    (rsplit (m := 765)
    (rone (P := Qc) (a := 764) cl764)
    (rsplit (m := 766)
    (rone (P := Qc) (a := 765) cl765)
    (rone (P := Qc) (a := 766) cl766)))
    (rsplit (m := 769)
    (rsplit (m := 768)
    (rone (P := Qc) (a := 767) cl767)
    (rone (P := Qc) (a := 768) cl768))
    (rsplit (m := 770)
    (rone (P := Qc) (a := 769) cl769)
    (rone (P := Qc) (a := 770) cl770)))))
    (rsplit (m := 777)
    (rsplit (m := 774)
    (rsplit (m := 772)
    (rone (P := Qc) (a := 771) cl771)
    (rsplit (m := 773)
    (rone (P := Qc) (a := 772) cl772)
    (rone (P := Qc) (a := 773) cl773)))
    (rsplit (m := 775)
    (rone (P := Qc) (a := 774) cl774)
    (rsplit (m := 776)
    (rone (P := Qc) (a := 775) cl775)
    (rone (P := Qc) (a := 776) cl776))))
    (rsplit (m := 780)
    (rsplit (m := 778)
    (rone (P := Qc) (a := 777) cl777)
    (rsplit (m := 779)
    (rone (P := Qc) (a := 778) cl778)
    (rone (P := Qc) (a := 779) cl779)))
    (rsplit (m := 782)
    (rsplit (m := 781)
    (rone (P := Qc) (a := 780) cl780)
    (rone (P := Qc) (a := 781) cl781))
    (rsplit (m := 783)
    (rone (P := Qc) (a := 782) cl782)
    (rone (P := Qc) (a := 783) cl783)))))))
    (rsplit (m := 810)
    (rsplit (m := 797)
    (rsplit (m := 790)
    (rsplit (m := 787)
    (rsplit (m := 785)
    (rone (P := Qc) (a := 784) cl784)
    (rsplit (m := 786)
    (rone (P := Qc) (a := 785) cl785)
    (rone (P := Qc) (a := 786) cl786)))
    (rsplit (m := 788)
    (rone (P := Qc) (a := 787) cl787)
    (rsplit (m := 789)
    (rone (P := Qc) (a := 788) cl788)
    (rone (P := Qc) (a := 789) cl789))))
    (rsplit (m := 793)
    (rsplit (m := 791)
    (rone (P := Qc) (a := 790) cl790)
    (rsplit (m := 792)
    (rone (P := Qc) (a := 791) cl791)
    (rone (P := Qc) (a := 792) cl792)))
    (rsplit (m := 795)
    (rsplit (m := 794)
    (rone (P := Qc) (a := 793) cl793)
    (rone (P := Qc) (a := 794) cl794))
    (rsplit (m := 796)
    (rone (P := Qc) (a := 795) cl795)
    (rone (P := Qc) (a := 796) cl796)))))
    (rsplit (m := 803)
    (rsplit (m := 800)
    (rsplit (m := 798)
    (rone (P := Qc) (a := 797) cl797)
    (rsplit (m := 799)
    (rone (P := Qc) (a := 798) cl798)
    (rone (P := Qc) (a := 799) cl799)))
    (rsplit (m := 801)
    (rone (P := Qc) (a := 800) cl800)
    (rsplit (m := 802)
    (rone (P := Qc) (a := 801) cl801)
    (rone (P := Qc) (a := 802) cl802))))
    (rsplit (m := 806)
    (rsplit (m := 804)
    (rone (P := Qc) (a := 803) cl803)
    (rsplit (m := 805)
    (rone (P := Qc) (a := 804) cl804)
    (rone (P := Qc) (a := 805) cl805)))
    (rsplit (m := 808)
    (rsplit (m := 807)
    (rone (P := Qc) (a := 806) cl806)
    (rone (P := Qc) (a := 807) cl807))
    (rsplit (m := 809)
    (rone (P := Qc) (a := 808) cl808)
    (rone (P := Qc) (a := 809) cl809))))))
    (rsplit (m := 823)
    (rsplit (m := 816)
    (rsplit (m := 813)
    (rsplit (m := 811)
    (rone (P := Qc) (a := 810) cl810)
    (rsplit (m := 812)
    (rone (P := Qc) (a := 811) cl811)
    (rone (P := Qc) (a := 812) cl812)))
    (rsplit (m := 814)
    (rone (P := Qc) (a := 813) cl813)
    (rsplit (m := 815)
    (rone (P := Qc) (a := 814) cl814)
    (rone (P := Qc) (a := 815) cl815))))
    (rsplit (m := 819)
    (rsplit (m := 817)
    (rone (P := Qc) (a := 816) cl816)
    (rsplit (m := 818)
    (rone (P := Qc) (a := 817) cl817)
    (rone (P := Qc) (a := 818) cl818)))
    (rsplit (m := 821)
    (rsplit (m := 820)
    (rone (P := Qc) (a := 819) cl819)
    (rone (P := Qc) (a := 820) cl820))
    (rsplit (m := 822)
    (rone (P := Qc) (a := 821) cl821)
    (rone (P := Qc) (a := 822) cl822)))))
    (rsplit (m := 830)
    (rsplit (m := 826)
    (rsplit (m := 824)
    (rone (P := Qc) (a := 823) cl823)
    (rsplit (m := 825)
    (rone (P := Qc) (a := 824) cl824)
    (rone (P := Qc) (a := 825) cl825)))
    (rsplit (m := 828)
    (rsplit (m := 827)
    (rone (P := Qc) (a := 826) cl826)
    (rone (P := Qc) (a := 827) cl827))
    (rsplit (m := 829)
    (rone (P := Qc) (a := 828) cl828)
    (rone (P := Qc) (a := 829) cl829))))
    (rsplit (m := 833)
    (rsplit (m := 831)
    (rone (P := Qc) (a := 830) cl830)
    (rsplit (m := 832)
    (rone (P := Qc) (a := 831) cl831)
    (rone (P := Qc) (a := 832) cl832)))
    (rsplit (m := 835)
    (rsplit (m := 834)
    (rone (P := Qc) (a := 833) cl833)
    (rone (P := Qc) (a := 834) cl834))
    (rsplit (m := 836)
    (rone (P := Qc) (a := 835) cl835)
    (rone (P := Qc) (a := 836) cl836)))))))))))


end Hult
