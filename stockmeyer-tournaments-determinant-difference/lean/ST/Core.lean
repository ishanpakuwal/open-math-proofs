import Mathlib

open Matrix

namespace ST

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Constant 2×2 matrices used in the block decomposition. -/
def E01 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, -1; 0, 0]
def E00 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, 0]
def E11 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 0; 0, 1]
def C0 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, 1]
def C1 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]
def C0J (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, -1; -1, 0]
def C1J (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![-1, 0; 0, -1]

variable {R : Type*} [CommRing R]

/-- `Dl W X = det(Xᵀ - ε ωᵀ) - det(X - ε ωᵀ)`, with ε, ω the columns of `W`. -/
def Dl (W : Matrix m (Fin 2) R) (X : Matrix m m R) : R :=
  det (Xᵀ + W * E01 R * Wᵀ) - det (X + W * E01 R * Wᵀ)

/-- `Sd W X = det(X + ε εᵀ) - det(X + ω ωᵀ)`. -/
def Sd (W : Matrix m (Fin 2) R) (X : Matrix m m R) : R :=
  det (X + W * E00 R * Wᵀ) - det (X + W * E11 R * Wᵀ)

/-- The same difference one level up, in block coordinates. -/
def Dn (W : Matrix m (Fin 2) R) (X : Matrix m m R) : R :=
  det (fromBlocks Xᵀ (W * C1 R * Wᵀ) (W * C0J R * Wᵀ) Xᵀ) -
  det (fromBlocks X (W * C0 R * Wᵀ) (W * C1J R * Wᵀ) X)

section field
variable {K : Type*} [Field K]

lemma rank2 (W : Matrix m (Fin 2) K) (X : Matrix m m K) (hX : IsUnit X.det)
    (C : Matrix (Fin 2) (Fin 2) K) :
    det (X + W * C * Wᵀ) = det X * det (1 + (Wᵀ * X⁻¹ * W) * C) := by
  rw [det_add_mul (W * C) Wᵀ hX]
  congr 2
  simp only [Matrix.mul_assoc]

lemma block (W : Matrix m (Fin 2) K) (X : Matrix m m K) (hX : IsUnit X.det)
    (Cu Cv : Matrix (Fin 2) (Fin 2) K) :
    det (fromBlocks X (W * Cu * Wᵀ) (W * Cv * Wᵀ) X) =
      det X * (det X * det (1 + (Wᵀ * X⁻¹ * W) * (-(Cv * (Wᵀ * X⁻¹ * W) * Cu)))) := by
  letI := invertibleOfIsUnitDet X hX
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 1
  have : X - W * Cv * Wᵀ * X⁻¹ * (W * Cu * Wᵀ) =
      X + W * (-(Cv * (Wᵀ * X⁻¹ * W) * Cu)) * Wᵀ := by
    simp only [Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg, Matrix.mul_assoc]
  rw [this, rank2 W X hX]

lemma core_field (W : Matrix m (Fin 2) K) (X : Matrix m m K) (hX : IsUnit X.det) :
    Dn W X = Dl W X ^ 2 - Sd W X ^ 2 := by
  have hXT : IsUnit Xᵀ.det := by rwa [det_transpose]
  have hG : Wᵀ * Xᵀ⁻¹ * W = (Wᵀ * X⁻¹ * W)ᵀ := by
    rw [← transpose_nonsing_inv]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  unfold Dn Dl Sd
  rw [block W Xᵀ hXT, block W X hX, rank2 W Xᵀ hXT, rank2 W X hX, rank2 W X hX,
    rank2 W X hX, hG, det_transpose]
  set G := Wᵀ * X⁻¹ * W
  have hT : Gᵀ = !![G 0 0, G 1 0; G 0 1, G 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hT, Matrix.eta_fin_two G]
  generalize G 0 0 = a, G 0 1 = b, G 1 0 = c, G 1 1 = f
  generalize X.det = d
  simp [E01, E00, E11, C0, C1, C0J, C1J, det_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two]
  ring

end field

end ST
