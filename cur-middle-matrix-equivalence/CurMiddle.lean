import Mathlib

/-!
# CUR decomposition: the two middle matrices agree

AI-assisted proof (Claude)

`IsPinv A X`: `X` is a Moore–Penrose pseudoinverse of `A` (the four Penrose equations).
Main result `CUR.middle_eq`: with `C` the chosen columns, `R` the chosen rows and `U` their
intersection, if `C U† R = C C† A R† R` then `U† = C† A R†`.
-/

open Matrix

namespace CUR

variable {𝕜 : Type*} [RCLike 𝕜]

/-- the four Penrose equations -/
structure IsPinv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) (X : Matrix n m 𝕜) : Prop where
  axa : A * X * A = A
  xax : X * A * X = X
  ax : (A * X)ᴴ = A * X
  xa : (X * A)ᴴ = X * A

variable {m n k l : Type*} [Fintype m] [Fintype n] [Fintype k] [Fintype l]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [DecidableEq l]


/-- core identity `U† = C†C U† R R†` when `U` is a row selection of `C` and a column selection of `R` -/
theorem core {C : Matrix m k 𝕜} {R : Matrix l n 𝕜} {U : Matrix l k 𝕜} {Cp : Matrix k m 𝕜} {Rp : Matrix n l 𝕜}
    {Up : Matrix k l 𝕜} (P : Matrix l m 𝕜) (Q : Matrix n k 𝕜) (hU1 : U = P * C) (hU2 : U = R * Q)
    (hC : IsPinv C Cp) (hR : IsPinv R Rp) (hUp : IsPinv U Up) : Up = Cp * C * Up * R * Rp := by
  -- `C†C Uᴴ = Uᴴ` and `Uᴴ R R† = Uᴴ`
  have e1 : Cp * C * Uᴴ = Uᴴ := by
    rw [← hC.xa, ← conjTranspose_mul, hU1, Matrix.mul_assoc, ← Matrix.mul_assoc C, hC.axa]
  have e2 : Uᴴ * (R * Rp) = Uᴴ := by
    rw [← hR.ax, ← conjTranspose_mul, hU2, ← Matrix.mul_assoc, hR.axa]
  -- `U† = Uᴴ U†ᴴ U†` and `U† = U† U†ᴴ Uᴴ`
  have f1 : Up = Uᴴ * Upᴴ * Up := by
    conv_lhs => rw [← hUp.xax, ← hUp.xa]
    rw [conjTranspose_mul]
  have f2 : Up = Up * Upᴴ * Uᴴ := by
    conv_lhs => rw [← hUp.xax, Matrix.mul_assoc, ← hUp.ax]
    rw [conjTranspose_mul, Matrix.mul_assoc]
  have g1 : Cp * C * Up = Up := by
    conv_lhs => rw [f1]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, ← f1]
  have g2 : Up * (R * Rp) = Up := by
    conv_lhs => rw [f2]
    rw [Matrix.mul_assoc, e2, ← f2]
  rw [Matrix.mul_assoc (Cp * C * Up), g1, g2]

theorem middle_eq_of {C : Matrix m k 𝕜} {R : Matrix l n 𝕜} {U : Matrix l k 𝕜} {A : Matrix m n 𝕜}
    {Cp : Matrix k m 𝕜} {Rp : Matrix n l 𝕜} {Up : Matrix k l 𝕜} (P : Matrix l m 𝕜) (Q : Matrix n k 𝕜)
    (hU1 : U = P * C) (hU2 : U = R * Q) (hC : IsPinv C Cp) (hR : IsPinv R Rp) (hUp : IsPinv U Up)
    (h : C * Up * R = C * (Cp * A * Rp) * R) : Up = Cp * A * Rp := by
  rw [core P Q hU1 hU2 hC hR hUp]
  calc Cp * C * Up * R * Rp = Cp * (C * Up * R) * Rp := by simp only [Matrix.mul_assoc]
    _ = Cp * (C * (Cp * A * Rp) * R) * Rp := by rw [h]
    _ = (Cp * C * Cp) * A * (Rp * R * Rp) := by simp only [Matrix.mul_assoc]
    _ = Cp * A * Rp := by rw [hC.xax, hR.xax]

/-- **Main result.** `A` is `m × n`, `I` picks rows and `J` picks columns; `C = A[:, J]`, `R = A[I, :]`,
`U = A[I, J]`. If `C U† R = C C† A R† R` then `U† = C† A R†`. -/
theorem middle_eq (A : Matrix m n 𝕜) (I : l → m) (J : k → n) {Cp : Matrix k m 𝕜} {Rp : Matrix n l 𝕜}
    {Up : Matrix k l 𝕜} (hC : IsPinv (A.submatrix id J) Cp) (hR : IsPinv (A.submatrix I id) Rp)
    (hUp : IsPinv (A.submatrix I J) Up)
    (h : A.submatrix id J * Up * A.submatrix I id = A.submatrix id J * (Cp * A * Rp) * A.submatrix I id) :
    Up = Cp * A * Rp := by
  refine middle_eq_of ((1 : Matrix m m 𝕜).submatrix I id) ((1 : Matrix n n 𝕜).submatrix id J) ?_ ?_ hC hR hUp h
  · ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  · ext i j; simp [Matrix.mul_apply, Matrix.one_apply]

/-- the identity `U† = C†C U† R R†` for the submatrices -/
theorem key_identity (A : Matrix m n 𝕜) (I : l → m) (J : k → n) {Cp : Matrix k m 𝕜} {Rp : Matrix n l 𝕜}
    {Up : Matrix k l 𝕜} (hC : IsPinv (A.submatrix id J) Cp) (hR : IsPinv (A.submatrix I id) Rp)
    (hUp : IsPinv (A.submatrix I J) Up) :
    Up = Cp * A.submatrix id J * Up * A.submatrix I id * Rp := by
  refine core ((1 : Matrix m m 𝕜).submatrix I id) ((1 : Matrix n n 𝕜).submatrix id J) ?_ ?_ hC hR hUp
  · ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  · ext i j; simp [Matrix.mul_apply, Matrix.one_apply]

/-- **Answer to the question**: `U† = C†AR† ↔ CU†R = CC†AR†R`, for any index maps (repeats allowed). -/
theorem answer (A : Matrix m n 𝕜) (I : l → m) (J : k → n) {Cp : Matrix k m 𝕜} {Rp : Matrix n l 𝕜}
    {Up : Matrix k l 𝕜} (hC : IsPinv (A.submatrix id J) Cp) (hR : IsPinv (A.submatrix I id) Rp)
    (hUp : IsPinv (A.submatrix I J) Up) :
    Up = Cp * A * Rp ↔ A.submatrix id J * Up * A.submatrix I id = A.submatrix id J * (Cp * A * Rp) * A.submatrix I id :=
  ⟨fun h => by rw [h], middle_eq A I J hC hR hUp⟩

end CUR
#print axioms CUR.answer
#print axioms CUR.key_identity
