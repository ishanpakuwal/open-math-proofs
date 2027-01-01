import CB.Basic

namespace CB

lemma dot_comm (u v : V) : dot u v = dot v u := by simp only [dot]; ring

lemma dot_sub_sub (u v : V) : dot (u - v) (u - v) = dot u u - 2 * dot u v + dot v v := by
  simp only [dot, Pi.sub_apply]; ring

lemma det_sub_right (u v w z : V) : det3 u v (w - z) = det3 u v w - det3 u v z := by
  simp only [det3, Pi.sub_apply]; ring

/-- linear combination of the frame -/
def comb (e1 e2 p : V) (α β γ : ℝ) : V := α • e1 + β • e2 + γ • p

lemma dot_comb {e1 e2 p : V} (h11 : dot e1 e1 = 1) (h22 : dot e2 e2 = 1) (hpp : dot p p = 1)
    (h12 : dot e1 e2 = 0) (h1p : dot e1 p = 0) (h2p : dot e2 p = 0) (α β γ α' β' γ' : ℝ) :
    dot (comb e1 e2 p α β γ) (comb e1 e2 p α' β' γ') = α * α' + β * β' + γ * γ' := by
  simp only [dot, comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  linear_combination α * α' * h11 + β * β' * h22 + γ * γ' * hpp + (α * β' + β * α') * h12
    + (α * γ' + γ * α') * h1p + (β * γ' + γ * β') * h2p

lemma det_comb (e1 e2 p : V) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    det3 (comb e1 e2 p a1 a2 a3) (comb e1 e2 p b1 b2 b3) (comb e1 e2 p c1 c2 c3) =
    (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) * det3 e1 e2 p := by
  simp only [det3, comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma comb_sub (e1 e2 p : V) (a1 a2 a3 b1 b2 b3 : ℝ) :
    comb e1 e2 p a1 a2 a3 - comb e1 e2 p b1 b2 b3 = comb e1 e2 p (a1 - b1) (a2 - b2) (a3 - b3) := by
  funext i; simp only [comb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Every vector is a combination of an orthonormal frame in ℝ³. -/
lemma expand {e1 e2 p : V} (h11 : dot e1 e1 = 1) (h22 : dot e2 e2 = 1) (hpp : dot p p = 1)
    (h12 : dot e1 e2 = 0) (h1p : dot e1 p = 0) (h2p : dot e2 p = 0) (x : V) :
    x = comb e1 e2 p (dot x e1) (dot x e2) (dot x p) := by
  have h21 : dot e2 e1 = 0 := by rw [dot_comm]; exact h12
  have hp1 : dot p e1 = 0 := by rw [dot_comm]; exact h1p
  have hp2 : dot p e2 = 0 := by rw [dot_comm]; exact h2p
  have hc : det3 e1 e2 p ^ 2 = 1 := by
    rw [sq, cb]; simp only [h11, h22, hpp, h12, h21, h1p, hp1, h2p, hp2]; ring
  have hc0 : det3 e1 e2 p ≠ 0 := by intro h; rw [h] at hc; norm_num at hc
  have k1 : det3 x e2 p * det3 e1 e2 p = dot x e1 := by
    rw [cb]; simp only [h11, h22, hpp, h12, h21, h1p, hp1, h2p, hp2]; ring
  have k2 : det3 e1 x p * det3 e1 e2 p = dot x e2 := by
    rw [cb]; simp only [h11, h22, hpp, h12, h21, h1p, hp1, h2p, hp2, dot_comm e1 x, dot_comm p x,
      dot_comm e2 x]; ring
  have k3 : det3 e1 e2 x * det3 e1 e2 p = dot x p := by
    rw [cb]; simp only [h11, h22, hpp, h12, h21, h1p, hp1, h2p, hp2, dot_comm e1 x, dot_comm e2 x,
      dot_comm p x]; ring
  funext i
  have cr : det3 e1 e2 p * x i = det3 x e2 p * e1 i + det3 e1 x p * e2 i + det3 e1 e2 x * p i := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, det3] <;> ring
  simp only [comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← k1, ← k2, ← k3]
  apply mul_left_cancel₀ hc0
  have : det3 e1 e2 p * det3 e1 e2 p = 1 := by rw [← sq]; exact hc
  linear_combination cr - (det3 x e2 p * e1 i + det3 e1 x p * e2 i + det3 e1 e2 x * p i) * this

end CB
