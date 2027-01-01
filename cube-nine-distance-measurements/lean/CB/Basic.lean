import Mathlib

namespace CB

/-- Points of ℝ³ as coordinate triples. -/
abbrev V := Fin 3 → ℝ

def dot (u v : V) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared Euclidean distance. -/
def sqd (u v : V) : ℝ := dot (u - v) (u - v)

def det3 (u v w : V) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Cauchy–Binet for 3×3. -/
lemma cb (u v w u' v' w' : V) : det3 u v w * det3 u' v' w' =
    dot u u' * (dot v v' * dot w w' - dot v w' * dot w v')
    - dot u v' * (dot v u' * dot w w' - dot v w' * dot w u')
    + dot u w' * (dot v u' * dot w v' - dot v v' * dot w u') := by
  simp only [det3, dot]; ring

/-- `det(u,v,w)² ≤ Gram(u,v)·|w|²`. -/
lemma det_sq_le (u v w : V) :
    det3 u v w ^ 2 ≤ (dot u u * dot v v - dot u v ^ 2) * dot w w := by
  simp only [det3, dot]
  set n0 := u 1 * v 2 - u 2 * v 1
  set n1 := u 2 * v 0 - u 0 * v 2
  set n2 := u 0 * v 1 - u 1 * v 0
  nlinarith [sq_nonneg (n1 * w 2 - n2 * w 1), sq_nonneg (n2 * w 0 - n0 * w 2),
    sq_nonneg (n0 * w 1 - n1 * w 0)]

end CB
