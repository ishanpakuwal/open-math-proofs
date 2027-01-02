import ST.Core

open Matrix Polynomial

namespace ST

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma map_consts {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (E01 R).map f = E01 S ∧ (E00 R).map f = E00 S ∧ (E11 R).map f = E11 S ∧
    (C0 R).map f = C0 S ∧ (C1 R).map f = C1 S ∧ (C0J R).map f = C0J S ∧
    (C1J R).map f = C1J S := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E01, E00, E11, C0, C1, C0J, C1J]

/-- `Φ = Dn - Dl² + Sd²`. -/
def Phi {R : Type*} [CommRing R] (W : Matrix m (Fin 2) R) (X : Matrix m m R) : R :=
  Dn W X - (Dl W X ^ 2 - Sd W X ^ 2)

lemma Phi_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (W : Matrix m (Fin 2) R) (X : Matrix m m R) :
    Phi (W.map f) (X.map f) = f (Phi W X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := map_consts f
  simp only [Phi, Dn, Dl, Sd, map_sub, map_pow, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.map_add f (map_add f), Matrix.map_mul, fromBlocks_map, transpose_map, h1, h2, h3, h4, h5, h6, h7]

lemma core_rat (W : Matrix m (Fin 2) ℚ) (Z : Matrix m m ℚ) : Phi W Z = 0 := by
  let F := FractionRing ℚ[X]
  let φ : ℚ[X] →+* F := algebraMap ℚ[X] F
  have hφ : Function.Injective φ := IsFractionRing.injective ℚ[X] F
  let Y : Matrix m m ℚ[X] := charmatrix (-Z)
  have hdet : Y.det ≠ 0 := (charpoly_monic (-Z)).ne_zero
  have hunit : IsUnit ((Y.map φ).det) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ hφ).mpr hdet)
  have h1 : Phi ((W.map C).map φ) (Y.map φ) = 0 := by
    unfold Phi; rw [core_field _ _ hunit]; ring
  rw [Phi_map] at h1
  have h2 : Phi (W.map C) Y = 0 := hφ (by rw [h1, map_zero])
  have hY : Y.map (evalRingHom 0) = Z := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Y, charmatrix_apply]
    · simp [Y, charmatrix_apply, h]
  have hW : (W.map C).map (evalRingHom 0) = W := by ext i j; simp
  have := congrArg (evalRingHom 0) h2
  rw [← Phi_map, hY, hW, map_zero] at this
  exact this

theorem core (W : Matrix m (Fin 2) ℤ) (X : Matrix m m ℤ) :
    Dn W X = Dl W X ^ 2 - Sd W X ^ 2 := by
  have h := core_rat (W.map (Int.castRingHom ℚ)) (X.map (Int.castRingHom ℚ))
  rw [Phi_map] at h
  have h' : Phi W X = 0 := by simpa using h
  unfold Phi at h'; linarith

end ST
