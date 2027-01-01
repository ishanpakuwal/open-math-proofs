import CB.Main

namespace CB

/-- Orientation of `X` relative to the plane through `A, B, C` (sign = side of the plane). -/
def orient (A B C X : V) : ℝ := det3 (B - A) (C - A) (X - A)

/-- Vertex `v` of the cube is `(x, y, z)` with `v = x + 2y + 4z`. -/
def cube (v : Fin 8) : V := ![((v.val % 2 : ℕ) : ℝ), ((v.val / 2 % 2 : ℕ) : ℝ), ((v.val / 4 : ℕ) : ℝ)]

/-- The six faces of the cube: three vertices spanning the face plane, then the fourth vertex.
(Faces 4576, 1375, 2376, 0154, 0264, 0132.) -/
def faces : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(7, 5, 6, 4), (7, 5, 3, 1), (7, 6, 3, 2), (0, 1, 5, 4), (0, 2, 6, 4), (0, 1, 3, 2)]

def OnFace (f : Fin 8 × Fin 8 × Fin 8 × Fin 8) (v : Fin 8) : Prop :=
  v = f.1 ∨ v = f.2.1 ∨ v = f.2.2.1 ∨ v = f.2.2.2

instance (f : Fin 8 × Fin 8 × Fin 8 × Fin 8) (v : Fin 8) : Decidable (OnFace f v) := by
  unfold OnFace; infer_instance

/-- The four vertices of every face are coplanar (a hexahedron with the cube's combinatorics). -/
def PlanarFaces (P : Fin 8 → V) : Prop :=
  ∀ f ∈ faces, orient (P f.1) (P f.2.1) (P f.2.2.1) (P f.2.2.2) = 0

/-- Convexity: for every face, any two vertices not on it lie strictly on the same side of its plane. -/
def Convex (P : Fin 8 → V) : Prop :=
  ∀ f ∈ faces, ∀ v w : Fin 8, ¬ OnFace f v → ¬ OnFace f w →
    0 < orient (P f.1) (P f.2.1) (P f.2.2.1) (P v) * orient (P f.1) (P f.2.1) (P f.2.2.1) (P w)

/-- The nine squared distances: five edges (01, 02, 37, 57, 67) and four face diagonals
(03, 05, 06, 56) of the unit cube. -/
def NineDistances (P : Fin 8 → V) : Prop :=
  sqd (P 0) (P 1) = 1 ∧ sqd (P 0) (P 2) = 1 ∧ sqd (P 3) (P 7) = 1 ∧ sqd (P 5) (P 7) = 1 ∧
  sqd (P 6) (P 7) = 1 ∧ sqd (P 0) (P 3) = 2 ∧ sqd (P 0) (P 5) = 2 ∧ sqd (P 0) (P 6) = 2 ∧
  sqd (P 5) (P 6) = 2

lemma sub7 (P : Fin 8 → V) (i j : Fin 8) : (P i - P 7) - (P j - P 7) = P i - P j := by
  funext k; simp only [Pi.sub_apply]; ring

/-- **Main theorem.** A convex hexahedron with the cube's combinatorics and the nine distances of the
unit cube has all 28 vertex distances of the unit cube (so it is congruent to the unit cube). -/
theorem main (P : Fin 8 → V) (hd : NineDistances P) (hf : PlanarFaces P) (hc : Convex P) :
    ∀ i j, sqd (P i) (P j) = sqd (cube i) (cube j) := by
  obtain ⟨d01, d02, d37, d57, d67, d03, d05, d06, d56⟩ := hd
  have f4576 := hf (7, 5, 6, 4) (by decide)
  have f1375 := hf (7, 5, 3, 1) (by decide)
  have f2376 := hf (7, 6, 3, 2) (by decide)
  have f0154 := hf (0, 1, 5, 4) (by decide)
  have f0264 := hf (0, 2, 6, 4) (by decide)
  have c4576 := hc (7, 5, 6, 4) (by decide) 0 3 (by decide) (by decide)
  have c1375 := hc (7, 5, 3, 1) (by decide) 0 6 (by decide) (by decide)
  have c2376 := hc (7, 6, 3, 2) (by decide) 0 5 (by decide) (by decide)
  simp only [orient] at f4576 f1375 f2376 f0154 f0264 c4576 c1375 c2376
  unfold sqd at d01 d02 d37 d57 d67 d03 d05 d06 d56
  rw [← sub7 P 0 1] at d01
  rw [← sub7 P 0 2] at d02
  rw [← sub7 P 0 3] at d03
  rw [← sub7 P 0 5] at d05
  rw [← sub7 P 0 6] at d06
  rw [← sub7 P 5 6] at d56
  rw [← sub7 P 1 0, ← sub7 P 5 0, ← sub7 P 4 0] at f0154
  rw [← sub7 P 2 0, ← sub7 P 6 0, ← sub7 P 4 0] at f0264
  obtain ⟨h12, h1p, h2p, ho, hy1, hy2, hy4⟩ :=
    core (P 5 - P 7) (P 6 - P 7) (P 3 - P 7) (P 0 - P 7) (P 1 - P 7) (P 2 - P 7) (P 4 - P 7)
      d57 d67 d56 d37 d05 d06 d03 d01 d02 f1375 f2376 f4576 f0154 f0264 c4576 c1375 c2376
  set e1 := P 5 - P 7
  set e2 := P 6 - P 7
  set p := P 3 - P 7
  have DC := dot_comb d57 d67 d37 h12 h1p h2p
  have hx : ∀ i, P i - P 7 = comb e1 e2 p (1 - cube i 1) (1 - cube i 0) (1 - cube i 2) := by
    intro i
    fin_cases i <;> simp [cube] <;> norm_num
    · exact ho
    · exact hy1
    · exact hy2
    · funext k; simp [comb, p]
    · exact hy4
    · funext k; simp [comb, e1]
    · funext k; simp [comb, e2]
    · funext k; simp [comb]
  intro i j
  unfold sqd
  rw [← sub7 P i j, hx i, hx j, comb_sub, DC]
  simp only [dot, Pi.sub_apply]; ring

end CB
