import Mathlib

/-!
Havel, arXiv 2204.08089 (Part IV, Appendix on two involutions): the conjecture that the
compositions of the reciprocal and twinning involutions of tetrahedra have finite order.
We show they do not.  Tetrahedra up to isometry are described by the interior areal Gram
matrix of the paper's Eq. (intgramat): the Gram matrix of the three bivectors
AB×CD, AC×BD, AD×BC.
-/

namespace HavelTwin

noncomputable section

open Real

@[ext] structure V3 where
  x : ℝ
  y : ℝ
  z : ℝ

def V3.sub (u v : V3) : V3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def cross (u v : V3) : V3 := ⟨u.y*v.z - u.z*v.y, u.z*v.x - u.x*v.z, u.x*v.y - u.y*v.x⟩
def dot (u v : V3) : ℝ := u.x*v.x + u.y*v.y + u.z*v.z

/-- A symmetric 3×3 matrix, by its six entries. -/
@[ext] structure S3 where
  g11 : ℝ
  g12 : ℝ
  g13 : ℝ
  g22 : ℝ
  g23 : ℝ
  g33 : ℝ

instance : SMul ℝ S3 := ⟨fun l P => ⟨l*P.g11, l*P.g12, l*P.g13, l*P.g22, l*P.g23, l*P.g33⟩⟩

@[simp] lemma smul_g11 (l : ℝ) (P : S3) : (l • P).g11 = l * P.g11 := rfl
@[simp] lemma smul_g12 (l : ℝ) (P : S3) : (l • P).g12 = l * P.g12 := rfl
@[simp] lemma smul_g13 (l : ℝ) (P : S3) : (l • P).g13 = l * P.g13 := rfl
@[simp] lemma smul_g22 (l : ℝ) (P : S3) : (l • P).g22 = l * P.g22 := rfl
@[simp] lemma smul_g23 (l : ℝ) (P : S3) : (l • P).g23 = l * P.g23 := rfl
@[simp] lemma smul_g33 (l : ℝ) (P : S3) : (l • P).g33 = l * P.g33 := rfl

/-- The paper's interior areal Gram matrix `G_int` (Eq. intgramat) of the tetrahedron ABCD. -/
def gram (A B C D : V3) : S3 :=
  let b1 := cross (B.sub A) (D.sub C)
  let b2 := cross (C.sub A) (D.sub B)
  let b3 := cross (D.sub A) (C.sub B)
  ⟨dot b1 b1, dot b1 b2, dot b1 b3, dot b2 b2, dot b2 b3, dot b3 b3⟩

/-- Six times the signed volume. -/
def vol6 (A B C D : V3) : ℝ := dot (B.sub A) (cross (C.sub A) (D.sub A))

/-- The four squared doubled face areas, as linear functions of the Gram matrix
(the diagonal of `G_ext = M G_int Mᵀ`). -/
def Q1 (P : S3) : ℝ := (P.g11 + P.g22 + P.g33 - 2*P.g12 - 2*P.g13 + 2*P.g23) / 4
def Q2 (P : S3) : ℝ := (P.g11 + P.g22 + P.g33 + 2*P.g12 + 2*P.g13 + 2*P.g23) / 4
def Q3 (P : S3) : ℝ := (P.g11 + P.g22 + P.g33 + 2*P.g12 - 2*P.g13 - 2*P.g23) / 4
def Q4 (P : S3) : ℝ := (P.g11 + P.g22 + P.g33 - 2*P.g12 + 2*P.g13 - 2*P.g23) / 4

/-- The faces: `|AB × AC|² = Q1`, etc.  So face ABC has area `√Q1 / 2`, and so on. -/
theorem face_ABC (A B C D : V3) :
    dot (cross (B.sub A) (C.sub A)) (cross (B.sub A) (C.sub A)) = Q1 (gram A B C D) := by
  simp only [dot, cross, V3.sub, Q1, gram]; ring
theorem face_ABD (A B C D : V3) :
    dot (cross (B.sub A) (D.sub A)) (cross (B.sub A) (D.sub A)) = Q2 (gram A B C D) := by
  simp only [dot, cross, V3.sub, Q2, gram]; ring
theorem face_ACD (A B C D : V3) :
    dot (cross (C.sub A) (D.sub A)) (cross (C.sub A) (D.sub A)) = Q3 (gram A B C D) := by
  simp only [dot, cross, V3.sub, Q3, gram]; ring
theorem face_BCD (A B C D : V3) :
    dot (cross (C.sub B) (D.sub B)) (cross (C.sub B) (D.sub B)) = Q4 (gram A B C D) := by
  simp only [dot, cross, V3.sub, Q4, gram]; ring

/-- The seven areas determine the Gram matrix. -/
theorem gram_determined (P P' : S3) (h11 : P.g11 = P'.g11) (h22 : P.g22 = P'.g22)
    (h33 : P.g33 = P'.g33) (h1 : Q1 P = Q1 P') (h2 : Q2 P = Q2 P') (h3 : Q3 P = Q3 P')
    (h4 : Q4 P = Q4 P') : P = P' := by
  simp only [Q1, Q2, Q3, Q4] at h1 h2 h3 h4
  ext <;> linarith

/-- The twin (paper's Proposition: interior areas kept, each face area `a ↦ Σ/2 - a`). -/
noncomputable def twin (P : S3) : S3 :=
  let A1 := √(Q1 P); let A2 := √(Q2 P); let A3 := √(Q3 P); let A4 := √(Q4 P)
  ⟨P.g11, A1*A4 - A2*A3, A1*A3 - A2*A4, P.g22, A3*A4 - A1*A2, P.g33⟩

theorem twin_areas (P : S3) (h1 : 0 ≤ Q1 P) (h2 : 0 ≤ Q2 P) (h3 : 0 ≤ Q3 P) (h4 : 0 ≤ Q4 P) :
    let S := √(Q1 P) + √(Q2 P) + √(Q3 P) + √(Q4 P)
    (twin P).g11 = P.g11 ∧ (twin P).g22 = P.g22 ∧ (twin P).g33 = P.g33 ∧
    Q1 (twin P) = (S/2 - √(Q1 P))^2 ∧ Q2 (twin P) = (S/2 - √(Q2 P))^2 ∧
    Q3 (twin P) = (S/2 - √(Q3 P))^2 ∧ Q4 (twin P) = (S/2 - √(Q4 P))^2 := by
  intro S
  have e1 := sq_sqrt h1; have e2 := sq_sqrt h2; have e3 := sq_sqrt h3; have e4 := sq_sqrt h4
  have tr : P.g11 + P.g22 + P.g33 = Q1 P + Q2 P + Q3 P + Q4 P := by
    simp only [Q1, Q2, Q3, Q4]; ring
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [twin, Q1, Q2, Q3, Q4, S] at *
    nlinarith [e1, e2, e3, e4, tr]

/-- The reciprocal: the inverse Gram matrix (adjugate over determinant). -/
noncomputable def det (P : S3) : ℝ :=
  P.g11*(P.g22*P.g33 - P.g23^2) - P.g12*(P.g12*P.g33 - P.g23*P.g13)
    + P.g13*(P.g12*P.g23 - P.g22*P.g13)

noncomputable def recip (P : S3) : S3 :=
  ⟨(P.g22*P.g33 - P.g23^2)/det P, (P.g13*P.g23 - P.g12*P.g33)/det P,
   (P.g12*P.g23 - P.g13*P.g22)/det P, (P.g11*P.g33 - P.g13^2)/det P,
   (P.g12*P.g13 - P.g11*P.g23)/det P, (P.g11*P.g22 - P.g12^2)/det P⟩

def toMat (P : S3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![P.g11, P.g12, P.g13; P.g12, P.g22, P.g23; P.g13, P.g23, P.g33]

theorem recip_mul (P : S3) (h : det P ≠ 0) : toMat (recip P) * toMat P = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [toMat, recip, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp
    simp only [det]; ring

/-- The composition "twin, then reciprocal". -/
noncomputable def Φ (P : S3) : S3 := recip (twin P)


/-! ## A three-parameter invariant family and its dynamics -/

/-- The symmetric family `[[a,b,e],[b,a,e],[e,e,c]]`, `x = (a, b, c, e)`. -/
def emb (x : Fin 4 → ℝ) : S3 := ⟨x 0, x 1, x 3, x 0, x 3, x 2⟩

def qa (x : Fin 4 → ℝ) : ℝ := (2 * x 0 + x 2 - 2 * x 1) / 4
def qb (x : Fin 4 → ℝ) : ℝ := (2 * x 0 + x 2 + 2 * x 1 + 4 * x 3) / 4
def qc (x : Fin 4 → ℝ) : ℝ := (2 * x 0 + x 2 + 2 * x 1 - 4 * x 3) / 4
def pp (x : Fin 4 → ℝ) : ℝ := √(qa x) * √(qa x) - √(qb x) * √(qc x)
def qq (x : Fin 4 → ℝ) : ℝ := √(qa x) * (√(qc x) - √(qb x))
def DD (x : Fin 4 → ℝ) : ℝ :=
  x 0 * (x 0 * x 2 - qq x ^ 2) - pp x * (pp x * x 2 - qq x * qq x) + qq x * (pp x * qq x - x 0 * qq x)

def f0 (x : Fin 4 → ℝ) : ℝ := (x 0 * x 2 - qq x ^ 2) / DD x
def f1 (x : Fin 4 → ℝ) : ℝ := (qq x * qq x - pp x * x 2) / DD x
def f2 (x : Fin 4 → ℝ) : ℝ := (x 0 * x 0 - pp x ^ 2) / DD x
def f3 (x : Fin 4 → ℝ) : ℝ := (pp x * qq x - qq x * x 0) / DD x

def φ (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![f0 x, f1 x, f2 x, f3 x]

@[simp] lemma φ0 (x : Fin 4 → ℝ) : φ x 0 = f0 x := rfl
@[simp] lemma φ1 (x : Fin 4 → ℝ) : φ x 1 = f1 x := rfl
@[simp] lemma φ2 (x : Fin 4 → ℝ) : φ x 2 = f2 x := rfl
@[simp] lemma φ3 (x : Fin 4 → ℝ) : φ x 3 = f3 x := rfl

theorem conj (x : Fin 4 → ℝ) : Φ (emb x) = emb (φ x) := by
  have h1 : Q1 (emb x) = qa x := by simp only [Q1, emb, qa]; ring
  have h2 : Q2 (emb x) = qb x := by simp only [Q2, emb, qb]; ring
  have h3 : Q3 (emb x) = qc x := by simp only [Q3, emb, qc]; ring
  have h4 : Q4 (emb x) = qa x := by simp only [Q4, emb, qa]; ring
  have hd : det (twin (emb x)) = DD x := by
    simp only [det, twin, h1, h2, h3, h4]
    simp only [DD, pp, qq, emb]; ring
  simp only [Φ, recip, hd]
  ext <;> simp only [twin, h1, h2, h3, h4] <;> simp only [emb, φ0, φ1, φ2, φ3, f0, f1, f2, f3, pp, qq] <;> ring

theorem conj_iter (j : ℕ) (x : Fin 4 → ℝ) : Φ^[j] (emb x) = emb (φ^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, conj, ih]

lemma sqrt16 (t : ℝ) : √(16 * t) = 4 * √t := by
  rw [Real.sqrt_mul (by norm_num), show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Homogeneity of degree `-1`. -/
theorem φ_hom (y : Fin 4 → ℝ) : φ ((16:ℝ) • y) = (1/16 : ℝ) • φ y := by
  have ha : qa ((16:ℝ) • y) = 16 * qa y := by simp only [qa, Pi.smul_apply, smul_eq_mul]; ring
  have hb : qb ((16:ℝ) • y) = 16 * qb y := by simp only [qb, Pi.smul_apply, smul_eq_mul]; ring
  have hc : qc ((16:ℝ) • y) = 16 * qc y := by simp only [qc, Pi.smul_apply, smul_eq_mul]; ring
  have hp : pp ((16:ℝ) • y) = 16 * pp y := by
    simp only [pp, ha, hb, hc, sqrt16]; ring
  have hq : qq ((16:ℝ) • y) = 16 * qq y := by
    simp only [qq, ha, hb, hc, sqrt16]; ring
  have hD : DD ((16:ℝ) • y) = 4096 * DD y := by
    simp only [DD, hp, hq, Pi.smul_apply, smul_eq_mul]; ring
  have key : ∀ N : ℝ, (256 * N) / (4096 * DD y) = 1/16 * (N / DD y) := by
    intro N; rw [show (4096:ℝ) * DD y = 256 * (DD y * 16) by ring, mul_div_mul_left _ _ (by norm_num : (256:ℝ) ≠ 0),
      ← div_div]; ring
  ext i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, φ0, φ1, φ2, φ3, f0, f1, f2, f3, hp, hq, hD,
      Pi.smul_apply, smul_eq_mul]
    rw [← key]; ring_nf

def x0 : Fin 4 → ℝ := ![5, 3, 4, 0]
def e4 : Fin 4 → ℝ := ![0, 0, 0, 1]

lemma qa_x0 : qa x0 = 2 := by simp [qa, x0]; norm_num
lemma qb_x0 : qb x0 = 5 := by simp [qb, x0]; norm_num
lemma qc_x0 : qc x0 = 5 := by simp [qc, x0]; norm_num
lemma pp_x0 : pp x0 = -3 := by
  simp only [pp, qa_x0, qb_x0, qc_x0, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5)]; norm_num
lemma qq_x0 : qq x0 = 0 := by simp [qq, qb_x0, qc_x0]
lemma DD_x0 : DD x0 = 64 := by
  simp only [DD, pp_x0, qq_x0]; simp [x0]; norm_num

theorem φ_x0 : φ x0 = (1/16 : ℝ) • x0 := by
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, φ0, φ1, φ2, φ3, f0, f1, f2, f3, pp_x0, qq_x0, DD_x0] <;> simp [x0] <;> norm_num

theorem φ_x0' : φ ((1/16 : ℝ) • x0) = x0 := by
  have h := φ_hom ((1/16 : ℝ) • x0)
  rw [smul_smul, show (16:ℝ) * (1/16) = 1 by norm_num, one_smul, φ_x0] at h
  exact (smul_right_injective _ (by norm_num : (1/16 : ℝ) ≠ 0) h).symm

theorem diff_x0 : DifferentiableAt ℝ φ x0 := by
  have ha : qa x0 ≠ 0 := by rw [qa_x0]; norm_num
  have hb : qb x0 ≠ 0 := by rw [qb_x0]; norm_num
  have hc : qc x0 ≠ 0 := by rw [qc_x0]; norm_num
  have hD : DD x0 ≠ 0 := by rw [DD_x0]; norm_num
  have dqa : DifferentiableAt ℝ qa x0 := by unfold qa; fun_prop
  have dqb : DifferentiableAt ℝ qb x0 := by unfold qb; fun_prop
  have dqc : DifferentiableAt ℝ qc x0 := by unfold qc; fun_prop
  have sa : DifferentiableAt ℝ (fun x => √(qa x)) x0 := dqa.sqrt ha
  have sb : DifferentiableAt ℝ (fun x => √(qb x)) x0 := dqb.sqrt hb
  have sc : DifferentiableAt ℝ (fun x => √(qc x)) x0 := dqc.sqrt hc
  have dp : DifferentiableAt ℝ pp x0 := by unfold pp; fun_prop
  have dq : DifferentiableAt ℝ qq x0 := by unfold qq; fun_prop
  have dD : DifferentiableAt ℝ DD x0 := by unfold DD; fun_prop
  rw [differentiableAt_pi]
  intro i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, φ0, φ1, φ2, φ3, f0, f1, f2, f3]
    fun_prop (disch := exact hD)


/-! ## The derivative along the bivector-tilt direction -/

def L (s : ℝ) : Fin 4 → ℝ := x0 + s • e4

lemma qa_L (s : ℝ) : qa (L s) = 2 := by simp [qa, L, x0, e4]; norm_num
lemma qb_L (s : ℝ) : qb (L s) = 5 + s := by simp [qb, L, x0, e4]; ring
lemma qc_L (s : ℝ) : qc (L s) = 5 - s := by simp [qc, L, x0, e4]; ring

def pL (s : ℝ) : ℝ := √2 * √2 - √(5 + s) * √(5 - s)
def qL (s : ℝ) : ℝ := √2 * (√(5 - s) - √(5 + s))
def DL (s : ℝ) : ℝ := 5 * (5 * 4 - qL s ^ 2) - pL s * (pL s * 4 - qL s * qL s) + qL s * (pL s * qL s - 5 * qL s)

lemma pp_L (s : ℝ) : pp (L s) = pL s := by simp only [pp, pL, qa_L, qb_L, qc_L]
lemma qq_L (s : ℝ) : qq (L s) = qL s := by simp only [qq, qL, qa_L, qb_L, qc_L]
lemma DD_L (s : ℝ) : DD (L s) = DL s := by
  simp only [DD, DL, pp_L, qq_L]; simp [L, x0, e4]

lemma s5 : √5 ≠ 0 := by positivity
lemma sq5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
lemma sq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma r1 : HasDerivAt (fun s : ℝ => √(5 + s)) (1 / (2 * √5)) 0 := by
  have := ((hasDerivAt_id (0:ℝ)).const_add 5).sqrt (by norm_num)
  simpa using this
lemma r2 : HasDerivAt (fun s : ℝ => √(5 - s)) (-1 / (2 * √5)) 0 := by
  have := ((hasDerivAt_id (0:ℝ)).const_sub 5).sqrt (by norm_num)
  simpa [neg_div] using this

lemma hpL : HasDerivAt pL 0 0 := by
  have h := (hasDerivAt_const (0:ℝ) (√2 * √2)).sub (r1.mul r2)
  have e : (0:ℝ) - (1 / (2 * √5) * √(5 - 0) + √(5 + 0) * (-1 / (2 * √5))) = 0 := by
    simp only [sub_zero, add_zero]; field_simp; ring
  rw [e] at h
  exact h

lemma hqL : HasDerivAt qL (-(√2 / √5)) 0 := by
  have h := (r2.sub r1).const_mul (√2)
  have e : √2 * (-1 / (2 * √5) - 1 / (2 * √5)) = -(√2 / √5) := by field_simp; ring
  rw [e] at h
  convert h using 1
  funext s; simp [qL]

lemma pL0 : pL 0 = -3 := by simp only [pL, add_zero, sub_zero, sq2, sq5]; norm_num
lemma qL0 : qL 0 = 0 := by simp [qL]
lemma DL0 : DL 0 = 64 := by simp only [DL, pL0, qL0]; norm_num

lemma hDL : HasDerivAt DL 0 0 := by
  have hp := hpL; have hq := hqL
  have := (((hasDerivAt_const (0:ℝ) (5:ℝ)).mul ((hasDerivAt_const (0:ℝ) (5*4:ℝ)).sub (hq.pow 2))).sub
    (hp.mul ((hp.mul_const 4).sub (hq.mul hq)))).add (hq.mul ((hp.mul hq).sub (hq.const_mul 5)))
  convert this using 1
  · funext s; simp [DL]
  · simp [pL0, qL0]

/-- The eigenvalue of `φ` at `x0` in the direction `e4`. -/
def μ1 : ℝ := √2 / (8 * √5)

lemma line_deriv : HasDerivAt (fun s => φ (L s)) (μ1 • e4) 0 := by
  rw [hasDerivAt_pi]
  intro i
  have hD0 : DL 0 ≠ 0 := by rw [DL0]; norm_num
  fin_cases i
  · simp only [Fin.zero_eta, φ0, f0, pp_L, qq_L, DD_L]
    have := ((hasDerivAt_const (0:ℝ) ((L 0) 0 * (L 0) 2)).sub (hqL.pow 2)).div hDL hD0
    convert this using 1
    · funext s; simp [L, x0, e4]
    · simp [e4, qL0]
  · simp only [Fin.mk_one, φ1, f1, pp_L, qq_L, DD_L]
    have := ((hqL.mul hqL).sub (hpL.mul_const 4)).div hDL hD0
    convert this using 1
    · funext s; simp [L, x0, e4]
    · simp [e4, qL0]
  · simp only [Fin.reduceFinMk, φ2, f2, pp_L, qq_L, DD_L]
    have := ((hasDerivAt_const (0:ℝ) ((5:ℝ) * 5)).sub (hpL.pow 2)).div hDL hD0
    convert this using 1
    · funext s; simp [L, x0, e4]
    · simp [e4]
  · simp only [Fin.reduceFinMk, φ3, f3, pp_L, qq_L, DD_L]
    have := ((hpL.mul hqL).sub (hqL.mul_const 5)).div hDL hD0
    convert this using 1
    · funext s; simp [L, x0, e4]
    · simp only [e4, μ1, pL0, qL0, DL0, Pi.smul_apply, smul_eq_mul]
      simp
      field_simp
      ring

lemma hasDerivAt_L : HasDerivAt L e4 0 := by
  have := ((hasDerivAt_id (0:ℝ)).smul_const e4).const_add x0
  convert this using 1
  · funext s; simp [L]
  · simp

lemma L0 : L 0 = x0 := by simp [L]

theorem fderiv_e4 : fderiv ℝ φ x0 e4 = μ1 • e4 := by
  have h1 : HasDerivAt (fun s => φ (L s)) (fderiv ℝ φ x0 e4) 0 := by
    have hf : HasFDerivAt φ (fderiv ℝ φ x0) (L 0) := by rw [L0]; exact diff_x0.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hasDerivAt_L
  exact h1.unique line_deriv


/-! ## Iterates along a curve of genuine tetrahedra -/

def cv (s : ℝ) : Fin 4 → ℝ := ![5, 3, 4 + s ^ 2 / 4, s]

lemma cv0 : cv 0 = x0 := by ext i; fin_cases i <;> simp [cv, x0]

lemma hasDerivAt_cv : HasDerivAt cv e4 0 := by
  rw [hasDerivAt_pi]; intro i
  fin_cases i
  · simpa [cv, e4] using hasDerivAt_const (0:ℝ) (5:ℝ)
  · simpa [cv, e4] using hasDerivAt_const (0:ℝ) (3:ℝ)
  · have := ((hasDerivAt_id (0:ℝ)).pow 2).div_const 4 |>.const_add 4
    convert this using 1
    · funext s; simp [cv]
    · simp [e4]
  · simpa [cv, e4] using hasDerivAt_id' (0:ℝ)

/-- The product of the eigenvalues met along the orbit `x0, x0/16, x0, …`. -/
def πk : ℕ → ℝ
  | 0 => 1
  | j + 1 => (if Even j then μ1 else 256 * μ1) * πk j

lemma φ_eq_scaled (y : Fin 4 → ℝ) : φ y = (16:ℝ) • φ ((16:ℝ) • y) := by
  rw [φ_hom, smul_smul]; norm_num

theorem iter (j : ℕ) :
    HasDerivAt (fun s => φ^[j] (cv s)) (πk j • e4) 0 ∧
      φ^[j] (cv 0) = (if Even j then x0 else (1/16 : ℝ) • x0) := by
  induction j with
  | zero => exact ⟨by simpa [πk] using hasDerivAt_cv, by simp [cv0]⟩
  | succ j ih =>
    obtain ⟨hd, hv⟩ := ih
    have hfun : (fun s => φ^[j+1] (cv s)) = fun s => φ (φ^[j] (cv s)) := by
      funext s; exact Function.iterate_succ_apply' φ j (cv s)
    rw [hfun]
    by_cases hj : Even j
    · rw [if_pos hj] at hv
      have hf : HasFDerivAt φ (fderiv ℝ φ x0) ((fun s => φ^[j] (cv s)) 0) := by
        simp only [hv]; exact diff_x0.hasFDerivAt
      refine ⟨?_, ?_⟩
      · have := hf.comp_hasDerivAt 0 hd
        refine HasDerivAt.congr_deriv this ?_
        rw [ContinuousLinearMap.map_smul, fderiv_e4, smul_smul, πk, if_pos hj, mul_comm]
      · have : ¬ Even (j+1) := by simpa [Nat.even_add_one] using hj
        rw [Function.iterate_succ_apply', hv, φ_x0, if_neg this]
    · rw [if_neg hj] at hv
      have hd16 : HasDerivAt (fun s => (16:ℝ) • φ^[j] (cv s)) ((16:ℝ) • (πk j • e4)) 0 := by
        convert hd.const_smul (16:ℝ) using 1
      have hv16 : (fun s => (16:ℝ) • φ^[j] (cv s)) 0 = x0 := by
        simp only [hv, smul_smul]; norm_num
      have hf : HasFDerivAt φ (fderiv ℝ φ x0) ((fun s => (16:ℝ) • φ^[j] (cv s)) 0) := by
        rw [hv16]; exact diff_x0.hasFDerivAt
      have h2 := (hf.comp_hasDerivAt 0 hd16).const_smul (16:ℝ)
      refine ⟨?_, ?_⟩
      · have hfun2 : (fun s => φ (φ^[j] (cv s))) = fun s => (16:ℝ) • (φ ∘ fun s => (16:ℝ) • φ^[j] (cv s)) s := by
          funext s; simp only [Function.comp]; exact φ_eq_scaled _
        rw [hfun2]
        convert h2 using 1
        rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, fderiv_e4, smul_smul, smul_smul,
          smul_smul, πk, if_neg hj]
        congr 1; ring
      · have : Even (j+1) := by simpa [Nat.even_add_one] using hj
        rw [Function.iterate_succ_apply', hv, φ_x0', if_pos this]

lemma πk_even (m : ℕ) : πk (2*m) = (8/5 : ℝ) ^ m := by
  induction m with
  | zero => simp [πk]
  | succ m ih =>
    have h1 : 2 * (m+1) = (2*m + 1) + 1 := by ring
    rw [h1, πk, πk, ih]
    have he : Even (2*m) := even_two_mul m
    have ho : ¬ Even (2*m+1) := by simpa [Nat.even_add_one] using he
    simp only [if_pos he, if_neg ho]
    have : μ1 * μ1 = 1/160 := by
      rw [μ1, div_mul_div_comm, sq2, mul_mul_mul_comm, sq5]; norm_num
    rw [pow_succ, show 256 * μ1 * (μ1 * (8/5 : ℝ) ^ m) = 256 * (μ1 * μ1) * (8/5) ^ m by ring, this]
    ring

lemma πk_odd (m : ℕ) : πk (2*m+1) = μ1 * (8/5 : ℝ) ^ m := by
  rw [πk, πk_even, if_pos (even_two_mul m)]

lemma μ1_gt : (1/16 : ℝ) < μ1 := by
  have h2 : (0:ℝ) < √2 := by positivity
  have h5 : (0:ℝ) < √5 := by positivity
  rw [μ1, lt_div_iff₀ (by positivity)]
  nlinarith [sq2, sq5, Real.sqrt_nonneg 2, Real.sqrt_nonneg 5, sq_nonneg (√2 * 2 - √5)]

/-! ## Genuine tetrahedra on the curve -/

def tA (_s : ℝ) : V3 := ⟨0, 0, 0⟩
def tB (s : ℝ) : V3 := ⟨-1, 1/2, -s/8 - 1⟩
def tC (s : ℝ) : V3 := ⟨-1, -1/2, s/8 - 1⟩
def tD (_s : ℝ) : V3 := ⟨-2, 0, 0⟩

lemma gram_t (s : ℝ) : gram (tA s) (tB s) (tC s) (tD s) = emb (cv s) := by
  ext <;> simp [gram, emb, cv, tA, tB, tC, tD, dot, cross, V3.sub] <;> ring

lemma vol_t (s : ℝ) : vol6 (tA s) (tB s) (tC s) (tD s) = 2 := by
  simp [vol6, tA, tB, tC, tD, dot, cross, V3.sub]; ring

lemma emb_smul (l : ℝ) (y : Fin 4 → ℝ) : l • emb y = emb (l • y) := by
  ext <;> simp [emb]

lemma emb_inj {y z : Fin 4 → ℝ} (h : emb y = emb z) : y = z := by
  have h0 := congrArg S3.g11 h; have h1 := congrArg S3.g12 h
  have h2 := congrArg S3.g33 h; have h3 := congrArg S3.g13 h
  simp only [emb] at h0 h1 h2 h3
  ext i; fin_cases i <;> assumption

/-- **Main theorem.**  No iterate of "twin, then reciprocal" returns every tetrahedron to a
tetrahedron similar to it: for every `k ≥ 1` there is a non-degenerate tetrahedron
whose `k`-th image is not a positive multiple of it (in the Gram description). -/
theorem not_finite_order (k : ℕ) (hk : 1 ≤ k) :
    ∃ A B C D : V3, vol6 A B C D ≠ 0 ∧
      ∀ l : ℝ, l ≠ 0 → Φ^[k] (gram A B C D) ≠ l • gram A B C D := by
  by_contra hcon
  push_neg at hcon
  -- along the whole curve, the ratio e/c is preserved by φ^[k]
  have hratio : ∀ s : ℝ, (φ^[k] (cv s)) 3 / (φ^[k] (cv s)) 2 = (cv s) 3 / (cv s) 2 := by
    intro s
    obtain ⟨l, hl, hP⟩ := hcon (tA s) (tB s) (tC s) (tD s) (by rw [vol_t]; norm_num)
    rw [gram_t, conj_iter, emb_smul] at hP
    have := emb_inj hP
    rw [this]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hl]
  obtain ⟨hd, hv⟩ := iter k
  have hd3 : HasDerivAt (fun s => (φ^[k] (cv s)) 3) (πk k) 0 := by
    have := (hasDerivAt_pi.1 hd) 3; simpa [e4] using this
  have hd2 : HasDerivAt (fun s => (φ^[k] (cv s)) 2) 0 0 := by
    have := (hasDerivAt_pi.1 hd) 2; simpa [e4] using this
  have hv3 : (φ^[k] (cv 0)) 3 = 0 := by rw [hv]; split_ifs <;> simp [x0]
  set c0 := (φ^[k] (cv 0)) 2 with hc0
  have hc0' : c0 = if Even k then 4 else 1/4 := by
    rw [hc0, hv]; split_ifs <;> simp [x0]; norm_num
  have hc0ne : c0 ≠ 0 := by rw [hc0']; split_ifs <;> norm_num
  have hL := hd3.div hd2 hc0ne
  have hR : HasDerivAt (fun s => (cv s) 3 / (cv s) 2) (1/4) 0 := by
    have h3 : HasDerivAt (fun s => (cv s) 3) 1 0 := by simpa [cv] using hasDerivAt_id' (0:ℝ)
    have h2 : HasDerivAt (fun s => (cv s) 2) 0 0 := by
      have := (hasDerivAt_pi.1 hasDerivAt_cv) 2; simpa [e4] using this
    have := h3.div h2 (by simp [cv])
    convert this using 1; simp [cv]; norm_num
  have heq : ((fun s => (φ^[k] (cv s)) 3) / fun s => (φ^[k] (cv s)) 2) = fun s => (cv s) 3 / (cv s) 2 := by
    funext s; exact hratio s
  rw [heq] at hL
  have key := hL.unique hR
  rw [hv3] at key
  simp only [mul_zero, zero_mul, sub_zero] at key
  -- key : πk k * c0 / c0 ^ 2 = 1/4
  have key2 : πk k / c0 = 1/4 := by
    have hX : φ^[k] (cv 0) 2 ≠ 0 := hc0ne
    rw [← key, hc0]; field_simp
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hm : 1 ≤ m := by omega
    rw [πk_even, hc0', if_pos (even_two_mul m)] at key2
    have : (1:ℝ) < (8/5) ^ m := one_lt_pow₀ (by norm_num) (by omega)
    linarith [show (8/5 : ℝ) ^ m = 1 by linarith]
  · rw [πk_odd, hc0', if_neg (by simpa [Nat.even_add_one] using even_two_mul m)] at key2
    have h1 : (1:ℝ) ≤ (8/5) ^ m := one_le_pow₀ (by norm_num)
    have h2 := μ1_gt
    have : μ1 * (8/5 : ℝ) ^ m = 1/16 := by linarith [key2]
    nlinarith

/-! ## Any positive normalisation of the reciprocal gives the same similarity classes -/

lemma sqrt_mul_pos {l : ℝ} (hl : 0 < l) (t : ℝ) : √(l * t) = √l * √t := Real.sqrt_mul hl.le t

lemma twin_smul {l : ℝ} (hl : 0 < l) (P : S3) : twin (l • P) = l • twin P := by
  have hq1 : Q1 (l • P) = l * Q1 P := by simp [Q1]; ring
  have hq2 : Q2 (l • P) = l * Q2 P := by simp [Q2]; ring
  have hq3 : Q3 (l • P) = l * Q3 P := by simp [Q3]; ring
  have hq4 : Q4 (l • P) = l * Q4 P := by simp [Q4]; ring
  have hs : √l * √l = l := Real.mul_self_sqrt hl.le
  ext <;> simp only [twin, hq1, hq2, hq3, hq4, sqrt_mul_pos hl, smul_g11, smul_g12, smul_g13,
    smul_g22, smul_g23, smul_g33] <;> ring_nf <;> simp only [Real.sq_sqrt hl.le] <;> ring


lemma s3_smul_smul (a b : ℝ) (P : S3) : a • b • P = (a * b) • P := by ext <;> simp <;> ring
lemma s3_one_smul (P : S3) : (1:ℝ) • P = P := by ext <;> simp

lemma recip_smul {l : ℝ} (hl : l ≠ 0) (P : S3) : recip (l • P) = l⁻¹ • recip P := by
  have hd : det (l • P) = l^3 * det P := by simp [det]; ring
  by_cases hD : det P = 0
  · ext <;> simp [recip, hd, hD]
  · ext <;> simp only [recip, hd, smul_g11, smul_g12, smul_g13, smul_g22, smul_g23, smul_g33] <;>
      field_simp <;> ring

/-- "Twin, then reciprocal", with the reciprocal normalised by any positive factor `κ`
(the paper's Fiedler inverse differs from the plain inverse by such factors). -/
def ΦS (κ : S3 → ℝ) (P : S3) : S3 := κ P • recip (twin P)

theorem iter_scaled (κ : S3 → ℝ) (hκ : ∀ P, 0 < κ P) (j : ℕ) (P : S3) :
    ∃ l : ℝ, 0 < l ∧ (ΦS κ)^[j] P = l • Φ^[j] P := by
  induction j with
  | zero => exact ⟨1, one_pos, by simp [s3_one_smul]⟩
  | succ j ih =>
    obtain ⟨l, hl, h⟩ := ih
    refine ⟨κ ((ΦS κ)^[j] P) * l⁻¹, mul_pos (hκ _) (inv_pos.2 hl), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ΦS, h, twin_smul hl,
      recip_smul hl.ne', s3_smul_smul, Φ, ← h]

theorem not_finite_order_scaled (κ : S3 → ℝ) (hκ : ∀ P, 0 < κ P) (k : ℕ) (hk : 1 ≤ k) :
    ∃ A B C D : V3, vol6 A B C D ≠ 0 ∧
      ∀ l : ℝ, l ≠ 0 → (ΦS κ)^[k] (gram A B C D) ≠ l • gram A B C D := by
  obtain ⟨A, B, C, D, hv, hne⟩ := not_finite_order k hk
  refine ⟨A, B, C, D, hv, fun l hl heq => ?_⟩
  obtain ⟨m, hm, h⟩ := iter_scaled κ hκ k (gram A B C D)
  apply hne (m⁻¹ * l) (mul_ne_zero (inv_ne_zero hm.ne') hl)
  rw [← s3_smul_smul, ← heq, h, s3_smul_smul, inv_mul_cancel₀ hm.ne', s3_one_smul]


/-! ## Norms, the triangle inequality for faces, non-degeneracy -/

lemma dot_self_nonneg (u : V3) : 0 ≤ dot u u := by
  simp only [dot]; nlinarith [mul_self_nonneg u.x, mul_self_nonneg u.y, mul_self_nonneg u.z]

lemma lagrange (u v : V3) : dot u u * dot v v - (dot u v) ^ 2 = dot (cross u v) (cross u v) := by
  simp only [dot, cross]; ring

lemma cs (u v : V3) : (dot u v) ^ 2 ≤ dot u u * dot v v := by
  have := lagrange u v; have := dot_self_nonneg (cross u v); linarith

def V3.add (u v : V3) : V3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def V3.neg (u : V3) : V3 := ⟨-u.x, -u.y, -u.z⟩

lemma dot_le_sqrt (u v : V3) : dot u v ≤ √(dot u u) * √(dot v v) := by
  rw [← Real.sqrt_mul (dot_self_nonneg u)]
  calc dot u v ≤ |dot u v| := le_abs_self _
    _ = √((dot u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(dot u u * dot v v) := Real.sqrt_le_sqrt (cs u v)

lemma norm_add_le (u v : V3) : √(dot (u.add v) (u.add v)) ≤ √(dot u u) + √(dot v v) := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have h := dot_le_sqrt u v
  have e : dot (u.add v) (u.add v) = dot u u + 2 * dot u v + dot v v := by
    simp only [dot, V3.add]; ring
  rw [e, add_sq, Real.sq_sqrt (dot_self_nonneg u), Real.sq_sqrt (dot_self_nonneg v)]
  nlinarith

lemma norm_neg (u : V3) : √(dot u.neg u.neg) = √(dot u u) := by
  congr 1; simp only [dot, V3.neg]; ring

/-- Each face area is at most the sum of the other three. -/
theorem face_triangle (A B C D : V3) :
    let P := gram A B C D
    √(Q1 P) ≤ √(Q2 P) + √(Q3 P) + √(Q4 P) ∧ √(Q2 P) ≤ √(Q1 P) + √(Q3 P) + √(Q4 P) ∧
    √(Q3 P) ≤ √(Q1 P) + √(Q2 P) + √(Q4 P) ∧ √(Q4 P) ≤ √(Q1 P) + √(Q2 P) + √(Q3 P) := by
  intro P
  have h1 : Q1 P = dot (cross (B.sub A) (C.sub A)) (cross (B.sub A) (C.sub A)) := (face_ABC A B C D).symm
  have h2 : Q2 P = dot (cross (B.sub A) (D.sub A)) (cross (B.sub A) (D.sub A)) := (face_ABD A B C D).symm
  have h3 : Q3 P = dot (cross (C.sub A) (D.sub A)) (cross (C.sub A) (D.sub A)) := (face_ACD A B C D).symm
  have h4 : Q4 P = dot (cross (C.sub B) (D.sub B)) (cross (C.sub B) (D.sub B)) := (face_BCD A B C D).symm
  rw [h1, h2, h3, h4]
  have t3 : ∀ a b c d : V3, a = (b.add c.neg).add d →
      √(dot a a) ≤ √(dot b b) + √(dot c c) + √(dot d d) := by
    intro a b c d h
    rw [h]
    calc √(dot ((b.add c.neg).add d) ((b.add c.neg).add d))
        ≤ √(dot (b.add c.neg) (b.add c.neg)) + √(dot d d) := norm_add_le _ _
      _ ≤ (√(dot b b) + √(dot c.neg c.neg)) + √(dot d d) := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_neg]
  have e1 := t3 _ _ _ _ (by ext <;> simp only [cross, V3.sub, V3.add, V3.neg] <;> ring : (cross (B.sub A) (C.sub A)) = ((cross (B.sub A) (D.sub A)).add (cross (C.sub A) (D.sub A)).neg).add (cross (C.sub B) (D.sub B)))
  have e2 := t3 _ _ _ _ (by ext <;> simp only [cross, V3.sub, V3.add, V3.neg] <;> ring : (cross (B.sub A) (D.sub A)) = ((cross (B.sub A) (C.sub A)).add (cross (C.sub B) (D.sub B)).neg).add (cross (C.sub A) (D.sub A)))
  have e3 := t3 _ _ _ _ (by ext <;> simp only [cross, V3.sub, V3.add, V3.neg] <;> ring : (cross (C.sub A) (D.sub A)) = ((cross (B.sub A) (D.sub A)).add (cross (B.sub A) (C.sub A)).neg).add (cross (C.sub B) (D.sub B)))
  have e4 := t3 _ _ _ _ (by ext <;> simp only [cross, V3.sub, V3.add, V3.neg] <;> ring : (cross (C.sub B) (D.sub B)) = ((cross (B.sub A) (C.sub A)).add (cross (B.sub A) (D.sub A)).neg).add (cross (C.sub A) (D.sub A)))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- A tetrahedron with nonzero volume has a face of positive area. -/
lemma Q1_pos (A B C D : V3) (h : vol6 A B C D ≠ 0) : 0 < Q1 (gram A B C D) := by
  rw [← face_ABC]
  rcases (dot_self_nonneg (cross (B.sub A) (C.sub A))).lt_or_eq with h1 | h1
  · exact h1
  · exfalso; apply h
    have hc := cs (cross (B.sub A) (C.sub A)) (D.sub A)
    rw [← h1, zero_mul] at hc
    have : dot (cross (B.sub A) (C.sub A)) (D.sub A) = 0 := by nlinarith [sq_nonneg (dot (cross (B.sub A) (C.sub A)) (D.sub A))]
    rw [show vol6 A B C D = dot (cross (B.sub A) (C.sub A)) (D.sub A) by
      simp only [vol6, dot, cross, V3.sub]; ring]
    exact this


/-! ## The paper's natural parameters (Part II, Definition and Proposition `natpar`) -/

/-- The seven areas: faces ABC, ABD, ACD, BCD and the medial parallelograms
AB|CD, AC|BD, AD|BC. -/
structure Areas where
  F1 : ℝ
  F2 : ℝ
  F3 : ℝ
  F4 : ℝ
  I1 : ℝ
  I2 : ℝ
  I3 : ℝ

/-- Areas read off a Gram matrix: face area `|AB×AC|/2 = √Q1/2`, medial parallelogram
area `|AB×CD|/4 = √g11/4`. -/
def areasOf (P : S3) : Areas :=
  ⟨√(Q1 P) / 2, √(Q2 P) / 2, √(Q3 P) / 2, √(Q4 P) / 2, √P.g11 / 4, √P.g22 / 4, √P.g33 / 4⟩

/-- `s` = twice the surface area. -/
def sArea (a : Areas) : ℝ := 2 * (a.F1 + a.F2 + a.F3 + a.F4)

/-- `u = Τ₀[A,B] Τ₁[A,B] / (2s)` with `Τ₀,₁[a,b] = 2|abc| + 2|abd| ± 4|ab|cd|`, etc. -/
def nu (a : Areas) : ℝ := ((2*a.F1 + 2*a.F2)^2 - 16*a.I1^2) / (2 * sArea a)  -- pair AB
def nv (a : Areas) : ℝ := ((2*a.F1 + 2*a.F3)^2 - 16*a.I2^2) / (2 * sArea a)  -- pair AC
def nw (a : Areas) : ℝ := ((2*a.F2 + 2*a.F3)^2 - 16*a.I3^2) / (2 * sArea a)  -- pair AD
def nx (a : Areas) : ℝ := ((2*a.F1 + 2*a.F4)^2 - 16*a.I3^2) / (2 * sArea a)  -- pair BC
def ny (a : Areas) : ℝ := ((2*a.F2 + 2*a.F4)^2 - 16*a.I2^2) / (2 * sArea a)  -- pair BD
def nz (a : Areas) : ℝ := ((2*a.F3 + 2*a.F4)^2 - 16*a.I1^2) / (2 * sArea a)  -- pair CD

def natPar (a : Areas) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := (nu a, nv a, nw a, nx a, ny a, nz a)

/-- The twin swaps the natural parameters in opposite pairs: `u↔z, v↔y, w↔x` (Definition 7). -/
def swap6 (t : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (t.2.2.2.2.2, t.2.2.2.2.1, t.2.2.2.1, t.2.2.1, t.2.1, t.1)

/-- The Gram-matrix twin has exactly the swapped natural parameters, as soon as each face
area is at most the sum of the others (true for every tetrahedron, `face_triangle`). -/
theorem natPar_twin (P : S3) (h1 : 0 ≤ Q1 P) (h2 : 0 ≤ Q2 P) (h3 : 0 ≤ Q3 P) (h4 : 0 ≤ Q4 P)
    (t1 : √(Q1 P) ≤ √(Q2 P) + √(Q3 P) + √(Q4 P)) (t2 : √(Q2 P) ≤ √(Q1 P) + √(Q3 P) + √(Q4 P))
    (t3 : √(Q3 P) ≤ √(Q1 P) + √(Q2 P) + √(Q4 P)) (t4 : √(Q4 P) ≤ √(Q1 P) + √(Q2 P) + √(Q3 P)) :
    natPar (areasOf (twin P)) = swap6 (natPar (areasOf P)) := by
  obtain ⟨-, -, -, e1, e2, e3, e4⟩ := twin_areas P h1 h2 h3 h4
  set S := √(Q1 P) + √(Q2 P) + √(Q3 P) + √(Q4 P)
  have r1 : √(Q1 (twin P)) = S/2 - √(Q1 P) := by rw [e1, Real.sqrt_sq]; linarith
  have r2 : √(Q2 (twin P)) = S/2 - √(Q2 P) := by rw [e2, Real.sqrt_sq]; linarith
  have r3 : √(Q3 (twin P)) = S/2 - √(Q3 P) := by rw [e3, Real.sqrt_sq]; linarith
  have r4 : √(Q4 (twin P)) = S/2 - √(Q4 P) := by rw [e4, Real.sqrt_sq]; linarith
  have d1 : (twin P).g11 = P.g11 := rfl
  have d2 : (twin P).g22 = P.g22 := rfl
  have d3 : (twin P).g33 = P.g33 := rfl
  simp only [natPar, swap6, areasOf, nu, nv, nw, nx, ny, nz, sArea, r1, r2, r3, r4, d1, d2, d3, S]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;> dsimp only <;> ring_nf

/-- Identities of the paper's Corollary (`idb`, `ide`), valid for areas coming from a Gram
matrix (where Yetter's identity holds). -/
lemma yetter (P : S3) (h1 : 0 ≤ Q1 P) (h2 : 0 ≤ Q2 P) (h3 : 0 ≤ Q3 P) (h4 : 0 ≤ Q4 P)
    (g1 : 0 ≤ P.g11) (g2 : 0 ≤ P.g22) (g3 : 0 ≤ P.g33) :
    let a := areasOf P
    a.F1^2 + a.F2^2 + a.F3^2 + a.F4^2 - 4*(a.I1^2 + a.I2^2 + a.I3^2) = 0 := by
  intro a
  simp only [a, areasOf, div_pow, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3, Real.sq_sqrt h4,
    Real.sq_sqrt g1, Real.sq_sqrt g2, Real.sq_sqrt g3]
  simp only [Q1, Q2, Q3, Q4]
  ring

lemma recover_face (a : Areas) (hs : a.F1 + a.F2 + a.F3 + a.F4 ≠ 0)
    (hY : a.F1^2 + a.F2^2 + a.F3^2 + a.F4^2 - 4*(a.I1^2 + a.I2^2 + a.I3^2) = 0) :
    nu a + nv a + nx a = 2 * a.F1 ∧ nu a + nw a + ny a = 2 * a.F2 ∧
    nv a + nw a + nz a = 2 * a.F3 ∧ nx a + ny a + nz a = 2 * a.F4 := by
  have hs2 : 2 * sArea a ≠ 0 := by simp only [sArea]; intro h; apply hs; linarith
  have ht : (2 * sArea a)⁻¹ * (2 * sArea a) = 1 := inv_mul_cancel₀ hs2
  simp only [nu, nv, nw, nx, ny, nz, div_eq_mul_inv]
  generalize (2 * sArea a)⁻¹ = t at ht ⊢
  simp only [sArea] at ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (4*t) * hY + (2*a.F1) * ht
  · linear_combination (4*t) * hY + (2*a.F2) * ht
  · linear_combination (4*t) * hY + (2*a.F3) * ht
  · linear_combination (4*t) * hY + (2*a.F4) * ht

lemma recover_int (a : Areas) (hs : a.F1 + a.F2 + a.F3 + a.F4 ≠ 0)
    (hY : a.F1^2 + a.F2^2 + a.F3^2 + a.F4^2 - 4*(a.I1^2 + a.I2^2 + a.I3^2) = 0) :
    16 * a.I1^2 = (nv a + nw a + nx a + ny a)^2 - 4 * nu a * nz a ∧
    16 * a.I2^2 = (nu a + nw a + nx a + nz a)^2 - 4 * nv a * ny a ∧
    16 * a.I3^2 = (nu a + nv a + ny a + nz a)^2 - 4 * nw a * nx a := by
  have hs2 : 2 * sArea a ≠ 0 := by simp only [sArea]; intro h; apply hs; linarith
  have ht : (2 * sArea a)⁻¹ * (2 * sArea a) = 1 := inv_mul_cancel₀ hs2
  simp only [nu, nv, nw, nx, ny, nz, div_eq_mul_inv]
  generalize (2 * sArea a)⁻¹ = t at ht ⊢
  simp only [sArea] at ht
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-16*a.I1^2*(1 + t*(2*(2*(a.F1+a.F2+a.F3+a.F4))))) * ht + (-64*t^2*(a.F1^2 + 2*a.F1*a.F3 + 2*a.F1*a.F4 + a.F2^2 + 2*a.F2*a.F3 + 2*a.F2*a.F4 + a.F3^2 + a.F4^2 + 4*a.I1^2 - 4*a.I2^2 - 4*a.I3^2)) * hY
  · linear_combination (-16*a.I2^2*(1 + t*(2*(2*(a.F1+a.F2+a.F3+a.F4))))) * ht + (-64*t^2*(a.F1^2 + 2*a.F1*a.F2 + 2*a.F1*a.F4 + a.F2^2 + 2*a.F2*a.F3 + a.F3^2 + 2*a.F3*a.F4 + a.F4^2 - 4*a.I1^2 + 4*a.I2^2 - 4*a.I3^2)) * hY
  · linear_combination (-16*a.I3^2*(1 + t*(2*(2*(a.F1+a.F2+a.F3+a.F4))))) * ht + (-64*t^2*(a.F1^2 + 2*a.F1*a.F2 + 2*a.F1*a.F3 + a.F2^2 + 2*a.F2*a.F4 + a.F3^2 + 2*a.F3*a.F4 + a.F4^2 - 4*a.I1^2 - 4*a.I2^2 + 4*a.I3^2)) * hY


/-! ## Tetrahedra, their seven areas, similarity -/

structure Tet where
  A : V3
  B : V3
  C : V3
  D : V3

def Tet.gram (T : Tet) : S3 := HavelTwin.gram T.A T.B T.C T.D
def Tet.vol (T : Tet) : ℝ := vol6 T.A T.B T.C T.D

def nrm (u : V3) : ℝ := √(dot u u)

/-- The seven areas of a tetrahedron, from its vertices: faces ABC, ABD, ACD, BCD and the
medial parallelograms separating AB|CD, AC|BD, AD|BC (area `|AB × CD| / 4`, etc.). -/
def Tet.areas (T : Tet) : Areas :=
  ⟨nrm (cross (T.B.sub T.A) (T.C.sub T.A)) / 2, nrm (cross (T.B.sub T.A) (T.D.sub T.A)) / 2,
   nrm (cross (T.C.sub T.A) (T.D.sub T.A)) / 2, nrm (cross (T.C.sub T.B) (T.D.sub T.B)) / 2,
   nrm (cross (T.B.sub T.A) (T.D.sub T.C)) / 4, nrm (cross (T.C.sub T.A) (T.D.sub T.B)) / 4,
   nrm (cross (T.D.sub T.A) (T.C.sub T.B)) / 4⟩

lemma areas_eq (T : Tet) : T.areas = areasOf T.gram := by
  unfold Tet.areas areasOf nrm Tet.gram
  rw [face_ABC, face_ABD, face_ACD, face_BCD]
  rfl

/-- Squared edge lengths. -/
def Tet.pt (T : Tet) : Fin 4 → V3
  | 0 => T.A
  | 1 => T.B
  | 2 => T.C
  | 3 => T.D
def Tet.sd (T : Tet) (i j : Fin 4) : ℝ := dot ((T.pt i).sub (T.pt j)) ((T.pt i).sub (T.pt j))

/-- Similar, with the labels kept: all squared edge lengths scale by one factor `c > 0`
(reflections allowed). -/
def Similar (T T' : Tet) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ i j, T'.sd i j = c * T.sd i j

/-- `(P - Q)·(R - S)` from squared distances. -/
def pol (d : Fin 4 → Fin 4 → ℝ) (p q r s : Fin 4) : ℝ := (d p s + d q r - d p r - d q s) / 2

/-- Binet–Cauchy: `(a × b)·(c × d) = (a·c)(b·d) - (a·d)(b·c)`, with `a = P-Q` etc. -/
def bc (d : Fin 4 → Fin 4 → ℝ) (p q r s p' q' r' s' : Fin 4) : ℝ :=
  pol d p q p' q' * pol d r s r' s' - pol d p q r' s' * pol d r s p' q'

/-- The Gram matrix from the squared edge lengths: AB×CD, AC×BD, AD×BC. -/
def gramD (d : Fin 4 → Fin 4 → ℝ) : S3 :=
  ⟨bc d 1 0 3 2 1 0 3 2, bc d 1 0 3 2 2 0 3 1, bc d 1 0 3 2 3 0 2 1,
   bc d 2 0 3 1 2 0 3 1, bc d 2 0 3 1 3 0 2 1, bc d 3 0 2 1 3 0 2 1⟩

lemma gram_eq_gramD (T : Tet) : T.gram = gramD T.sd := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩⟩ := T
  simp only [Tet.gram, gramD, bc, pol, Tet.sd, Tet.pt]
  ext <;> simp only [gram, dot, cross, V3.sub] <;> ring

lemma gramD_smul (c : ℝ) (d : Fin 4 → Fin 4 → ℝ) :
    gramD (fun i j => c * d i j) = c^2 • gramD d := by
  ext <;> simp [gramD, bc, pol] <;> ring

lemma Similar.gram {T T' : Tet} (h : Similar T T') : ∃ c : ℝ, 0 < c ∧ T'.gram = c • T.gram := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c^2, by positivity, ?_⟩
  rw [gram_eq_gramD, gram_eq_gramD, ← gramD_smul]
  congr 1; funext i j; exact h i j

/-! ## Twin and reciprocal of tetrahedra -/

/-- `W` is a twin of `T` (Definition 7): the natural parameters of `W` are those of `T` with
`u ↔ z`, `v ↔ y`, `w ↔ x`. -/
def IsTwin (T W : Tet) : Prop := natPar W.areas = swap6 (natPar T.areas)

/-- `T'` is a reciprocal of `W`, at any positive scale: `G_int(T') = κ G_int(W)⁻¹`. -/
def IsRecip (W T' : Tet) : Prop := ∃ κ : ℝ, 0 < κ ∧ T'.gram = κ • recip W.gram

lemma Q_nonneg (T : Tet) : 0 ≤ Q1 T.gram ∧ 0 ≤ Q2 T.gram ∧ 0 ≤ Q3 T.gram ∧ 0 ≤ Q4 T.gram := by
  simp only [Tet.gram]
  rw [← face_ABC, ← face_ABD, ← face_ACD, ← face_BCD]
  exact ⟨dot_self_nonneg _, dot_self_nonneg _, dot_self_nonneg _, dot_self_nonneg _⟩

lemma diag_nonneg (T : Tet) : 0 ≤ T.gram.g11 ∧ 0 ≤ T.gram.g22 ∧ 0 ≤ T.gram.g33 :=
  ⟨dot_self_nonneg _, dot_self_nonneg _, dot_self_nonneg _⟩

lemma tri (T : Tet) :
    √(Q1 T.gram) ≤ √(Q2 T.gram) + √(Q3 T.gram) + √(Q4 T.gram) ∧
    √(Q2 T.gram) ≤ √(Q1 T.gram) + √(Q3 T.gram) + √(Q4 T.gram) ∧
    √(Q3 T.gram) ≤ √(Q1 T.gram) + √(Q2 T.gram) + √(Q4 T.gram) ∧
    √(Q4 T.gram) ≤ √(Q1 T.gram) + √(Q2 T.gram) + √(Q3 T.gram) :=
  face_triangle T.A T.B T.C T.D

lemma natPar_twinT (T : Tet) : natPar (areasOf (twin T.gram)) = swap6 (natPar T.areas) := by
  obtain ⟨h1, h2, h3, h4⟩ := Q_nonneg T
  obtain ⟨t1, t2, t3, t4⟩ := tri T
  rw [areas_eq]; exact natPar_twin _ h1 h2 h3 h4 t1 t2 t3 t4

lemma sqrt_eq_of {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : √x = √y) : x = y := by
  rw [← Real.sq_sqrt hx, ← Real.sq_sqrt hy, h]

/-- A twin in the sense of the natural parameters has the Gram matrix of the paper's
Proposition 8: `G_int(W) = twin (G_int T)`. -/
theorem twin_gram (T W : Tet) (hT : T.vol ≠ 0) (hW : W.vol ≠ 0) (h : IsTwin T W) :
    W.gram = twin T.gram := by
  set P := T.gram with hP
  obtain ⟨h1, h2, h3, h4⟩ := Q_nonneg T
  obtain ⟨t1, t2, t3, t4⟩ := tri T
  obtain ⟨-, -, -, e1, e2, e3, e4⟩ := twin_areas P h1 h2 h3 h4
  set S := √(Q1 P) + √(Q2 P) + √(Q3 P) + √(Q4 P) with hS
  have r1 : √(Q1 (twin P)) = S/2 - √(Q1 P) := by rw [e1, Real.sqrt_sq]; linarith
  have r2 : √(Q2 (twin P)) = S/2 - √(Q2 P) := by rw [e2, Real.sqrt_sq]; linarith
  have r3 : √(Q3 (twin P)) = S/2 - √(Q3 P) := by rw [e3, Real.sqrt_sq]; linarith
  have r4 : √(Q4 (twin P)) = S/2 - √(Q4 P) := by rw [e4, Real.sqrt_sq]; linarith
  have tq1 : 0 ≤ Q1 (twin P) := by rw [e1]; positivity
  have tq2 : 0 ≤ Q2 (twin P) := by rw [e2]; positivity
  have tq3 : 0 ≤ Q3 (twin P) := by rw [e3]; positivity
  have tq4 : 0 ≤ Q4 (twin P) := by rw [e4]; positivity
  obtain ⟨d1, d2, d3⟩ := diag_nonneg T
  obtain ⟨w1, w2, w3, w4⟩ := Q_nonneg W
  obtain ⟨v1, v2, v3⟩ := diag_nonneg W
  have hn : natPar (areasOf W.gram) = natPar (areasOf (twin P)) := by
    rw [← areas_eq, h, natPar_twinT]
  have pT : 0 < Q1 P := Q1_pos T.A T.B T.C T.D hT
  have pW : 0 < Q1 W.gram := Q1_pos W.A W.B W.C W.D hW
  have sP : 0 < √(Q1 P) := Real.sqrt_pos.2 pT
  have sW : 0 < √(Q1 W.gram) := Real.sqrt_pos.2 pW
  have Ya := yetter W.gram w1 w2 w3 w4 v1 v2 v3
  have Yb := yetter (twin P) tq1 tq2 tq3 tq4 d1 d2 d3
  have sa : (areasOf W.gram).F1 + (areasOf W.gram).F2 + (areasOf W.gram).F3 +
      (areasOf W.gram).F4 ≠ 0 := by
    simp only [areasOf]; positivity
  have sb : (areasOf (twin P)).F1 + (areasOf (twin P)).F2 + (areasOf (twin P)).F3 +
      (areasOf (twin P)).F4 ≠ 0 := by
    simp only [areasOf, r1, r2, r3, r4, hS]
    have := Real.sqrt_nonneg (Q2 P); have := Real.sqrt_nonneg (Q3 P)
    have := Real.sqrt_nonneg (Q4 P)
    intro hc; linarith
  obtain ⟨fa1, fa2, fa3, fa4⟩ := recover_face _ sa Ya
  obtain ⟨fb1, fb2, fb3, fb4⟩ := recover_face _ sb Yb
  obtain ⟨ia1, ia2, ia3⟩ := recover_int _ sa Ya
  obtain ⟨ib1, ib2, ib3⟩ := recover_int _ sb Yb
  simp only [natPar, Prod.mk.injEq] at hn
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hn
  simp only [n1, n2, n3, n4, n5, n6] at fa1 fa2 fa3 fa4 ia1 ia2 ia3
  simp only [areasOf] at fa1 fa2 fa3 fa4 fb1 fb2 fb3 fb4 ia1 ia2 ia3 ib1 ib2 ib3
  have hI : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 16 * (√x / 4)^2 = 16 * (√y / 4)^2 → x = y := by
    intro x y hx hy hxy
    rw [div_pow, div_pow, Real.sq_sqrt hx, Real.sq_sqrt hy] at hxy; linarith
  apply gram_determined
  · exact hI _ _ v1 d1 (by rw [ia1, ← ib1])
  · exact hI _ _ v2 d2 (by rw [ia2, ← ib2])
  · exact hI _ _ v3 d3 (by rw [ia3, ← ib3])
  · exact sqrt_eq_of w1 tq1 (by linarith)
  · exact sqrt_eq_of w2 tq2 (by linarith)
  · exact sqrt_eq_of w3 tq3 (by linarith)
  · exact sqrt_eq_of w4 tq4 (by linarith)

/-- Along any chain `T₀ → W₀ → T₁ → … → T_k` of twins and reciprocals, the Gram matrices
are positive multiples of the iterates of `Φ = recip ∘ twin`. -/
theorem chain (T W : ℕ → Tet) (k : ℕ) (hT : ∀ i ≤ k, (T i).vol ≠ 0)
    (hW : ∀ i < k, (W i).vol ≠ 0) (htw : ∀ i < k, IsTwin (T i) (W i))
    (hre : ∀ i < k, IsRecip (W i) (T (i+1))) :
    ∀ i ≤ k, ∃ l : ℝ, 0 < l ∧ (T i).gram = l • Φ^[i] (T 0).gram := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, one_pos, by simp [s3_one_smul]⟩
  | succ i ih =>
    intro hi
    obtain ⟨l, hl, hTi⟩ := ih (by omega)
    have hg := twin_gram (T i) (W i) (hT i (by omega)) (hW i (by omega)) (htw i (by omega))
    obtain ⟨κ, hκ, hr⟩ := hre i (by omega)
    refine ⟨κ * l⁻¹, mul_pos hκ (inv_pos.2 hl), ?_⟩
    rw [hr, hg, hTi, twin_smul hl, recip_smul hl.ne', s3_smul_smul, Function.iterate_succ_apply']
    rfl


/-! ## Every positive definite matrix is the Gram matrix of a tetrahedron -/

def pdv (P : S3) : Fin 3 → ℝ := ![P.g11, P.g11 * P.g22 - P.g12^2, det P]

/-- Positive definite (leading minors). -/
def PD (P : S3) : Prop := ∀ j, 0 < pdv P j

def V3.smul (k : ℝ) (u : V3) : V3 := ⟨k * u.x, k * u.y, k * u.z⟩

def O3 : V3 := ⟨0, 0, 0⟩

/-- Vertices `0, e₁, e₂, e₃` built from three bivectors `b₀, b₁, b₂`. -/
def mkPts (b0 b1 b2 : V3) (k : ℝ) : Tet :=
  ⟨O3, V3.smul k ((cross b2 b0).sub (cross b0 b1)),
   V3.smul (-k) (V3.add (cross b1 b2) (cross b0 b1)),
   V3.smul k ((cross b2 b0).sub (cross b1 b2))⟩

lemma mkPts_gram (b0 b1 b2 : V3) (k : ℝ) (hk : k^2 * (2 * dot b0 (cross b1 b2)) = 1) :
    (mkPts b0 b1 b2 k).gram = ⟨dot b0 b0, dot b0 b1, dot b0 b2, dot b1 b1, dot b1 b2, dot b2 b2⟩ := by
  obtain ⟨p1, p2, p3⟩ := b0; obtain ⟨q1, q2, q3⟩ := b1; obtain ⟨r1, r2, r3⟩ := b2
  have c1 : cross ((mkPts ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ ⟨r1, r2, r3⟩ k).B.sub O3)
      ((mkPts ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ ⟨r1, r2, r3⟩ k).D.sub
        (mkPts ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ ⟨r1, r2, r3⟩ k).C) = ⟨p1, p2, p3⟩ := by
    simp only [mkPts, dot, cross, V3.sub, V3.smul, V3.add, O3] at hk ⊢
    ext <;> dsimp only
    · linear_combination p1 * hk
    · linear_combination p2 * hk
    · linear_combination p3 * hk
  have c2 : cross ((mkPts ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ ⟨r1, r2, r3⟩ k).C.sub O3)
      ((mkPts ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ ⟨r1, r2, r3⟩ k).D.sub
        (mkPts ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ ⟨r1, r2, r3⟩ k).B) = ⟨q1, q2, q3⟩ := by
    simp only [mkPts, dot, cross, V3.sub, V3.smul, V3.add, O3] at hk ⊢
    ext <;> dsimp only
    · linear_combination q1 * hk
    · linear_combination q2 * hk
    · linear_combination q3 * hk
  have c3 : cross ((mkPts ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ ⟨r1, r2, r3⟩ k).D.sub O3)
      ((mkPts ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ ⟨r1, r2, r3⟩ k).C.sub
        (mkPts ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ ⟨r1, r2, r3⟩ k).B) = ⟨r1, r2, r3⟩ := by
    simp only [mkPts, dot, cross, V3.sub, V3.smul, V3.add, O3] at hk ⊢
    ext <;> dsimp only
    · linear_combination r1 * hk
    · linear_combination r2 * hk
    · linear_combination r3 * hk
  have hA : (mkPts ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ ⟨r1, r2, r3⟩ k).A = O3 := rfl
  simp only [Tet.gram, gram, hA, c1, c2, c3]

lemma mkPts_vol (b0 b1 b2 : V3) (k : ℝ) :
    (mkPts b0 b1 b2 k).vol = 2 * k^3 * (dot b0 (cross b1 b2))^2 := by
  simp only [Tet.vol, vol6, mkPts, dot, cross, V3.sub, V3.smul, V3.add, O3]; ring

theorem realize (P : S3) (h : PD P) : ∃ T : Tet, T.vol ≠ 0 ∧ T.gram = P := by
  have h1 : 0 < P.g11 := h 0
  have h2 : 0 < P.g11 * P.g22 - P.g12^2 := h 1
  have h3 : 0 < det P := h 2
  set m := P.g11 * P.g22 - P.g12^2 with hm
  set a := √P.g11 with ha_def
  set r := √m with hr_def
  set t := √(det P / m) with ht_def
  have ha : 0 < a := Real.sqrt_pos.2 h1
  have hr : 0 < r := Real.sqrt_pos.2 h2
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos h3 h2)
  have ha2 : a^2 = P.g11 := Real.sq_sqrt h1.le
  have hr2 : r^2 = m := Real.sq_sqrt h2.le
  have ht2 : t^2 = det P / m := Real.sq_sqrt (div_pos h3 h2).le
  set b0 : V3 := ⟨a, 0, 0⟩
  set b1 : V3 := ⟨P.g12 / a, r / a, 0⟩
  set b2 : V3 := ⟨P.g13 / a, (P.g11 * P.g23 - P.g12 * P.g13) / (a * r), t⟩
  have hdb : dot b0 (cross b1 b2) = r * t := by
    simp only [b0, b1, b2, dot, cross]; field_simp; ring
  have hdb0 : 0 < dot b0 (cross b1 b2) := by rw [hdb]; positivity
  set k := (√(2 * dot b0 (cross b1 b2)))⁻¹ with hk_def
  have hk : k^2 * (2 * dot b0 (cross b1 b2)) = 1 := by
    rw [hk_def, inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hk0 : k ≠ 0 := by rw [hk_def]; positivity
  refine ⟨mkPts b0 b1 b2 k, ?_, ?_⟩
  · rw [mkPts_vol]; positivity
  · rw [mkPts_gram b0 b1 b2 k hk]
    have ht2' : t^2 * m = det P := by rw [ht2]; field_simp
    have hD : det P = P.g11*(P.g22*P.g33 - P.g23^2) - P.g12*(P.g12*P.g33 - P.g23*P.g13)
        + P.g13*(P.g12*P.g23 - P.g22*P.g13) := rfl
    ext <;> simp only [b0, b1, b2, dot] <;> field_simp
    · linear_combination ha2
    · ring
    · ring
    · linear_combination hr2 + hm - P.g22 * ha2
    · linear_combination -P.g23 * ha2
    · linear_combination (P.g13^2 + a^2*t^2 - a^2*P.g33) * hr2 + a^2 * ht2' +
        (det P - m * P.g33) * ha2 + (P.g13^2 - P.g11*P.g33) * hm + P.g11 * hD


open Classical in
noncomputable def mkTet (P : S3) : Tet :=
  if h : PD P then (realize P h).choose else ⟨O3, O3, O3, O3⟩

lemma mkTet_spec {P : S3} (h : PD P) : (mkTet P).vol ≠ 0 ∧ (mkTet P).gram = P := by
  rw [mkTet, dif_pos h]; exact (realize P h).choose_spec

/-! ## The invariant family stays positive definite near the special tetrahedron -/

lemma twin_emb (y : Fin 4 → ℝ) : twin (emb y) = ⟨y 0, pp y, qq y, y 0, qq y, y 2⟩ := by
  have h1 : Q1 (emb y) = qa y := by simp only [Q1, emb, qa]; ring
  have h2 : Q2 (emb y) = qb y := by simp only [Q2, emb, qb]; ring
  have h3 : Q3 (emb y) = qc y := by simp only [Q3, emb, qc]; ring
  have h4 : Q4 (emb y) = qa y := by simp only [Q4, emb, qa]; ring
  ext <;> simp only [twin, h1, h2, h3, h4] <;> simp only [emb, pp, qq] <;> ring

lemma cont_pdv_emb (j : Fin 3) : Continuous fun y : Fin 4 → ℝ => pdv (emb y) j := by
  fin_cases j <;> simp [pdv, emb, det] <;> fun_prop

lemma cont_pdv_twin (j : Fin 3) : Continuous fun y : Fin 4 → ℝ => pdv (twin (emb y)) j := by
  simp only [twin_emb]
  fin_cases j <;> simp [pdv, det, pp, qq, qa, qb, qc] <;> fun_prop

lemma pd_emb_x0 : PD (emb x0) := by
  intro j; fin_cases j <;> simp [pdv, emb, x0, det] <;> norm_num

lemma pd_twin_x0 : PD (twin (emb x0)) := by
  rw [twin_emb, pp_x0, qq_x0]
  intro j; fin_cases j <;> simp [pdv, x0, det] <;> norm_num

lemma PD_smul {l : ℝ} (hl : 0 < l) {P : S3} (h : PD P) : PD (l • P) := by
  have a0 := h 0; have a1 := h 1; have a2 := h 2
  simp only [pdv] at a0 a1 a2
  simp at a0 a1 a2
  intro j; fin_cases j <;> simp [pdv]
  · exact mul_pos hl a0
  · have e : l * P.g11 * (l * P.g22) - (l * P.g12)^2 = l^2 * (P.g11 * P.g22 - P.g12^2) := by ring
    have := mul_pos (pow_pos hl 2) (sub_pos.2 a1)
    linarith
  · have e : det (l • P) = l^3 * det P := by simp [det]; ring
    rw [e]; exact mul_pos (by positivity) a2

lemma pd_at0 (i : ℕ) : PD (emb (φ^[i] (cv 0))) ∧ PD (twin (emb (φ^[i] (cv 0)))) := by
  rw [(iter i).2]
  split_ifs
  · exact ⟨pd_emb_x0, pd_twin_x0⟩
  · rw [← emb_smul, twin_smul (by norm_num)]
    exact ⟨PD_smul (by norm_num) pd_emb_x0, PD_smul (by norm_num) pd_twin_x0⟩

lemma ev_pd (i : ℕ) :
    ∀ᶠ s in nhds (0:ℝ), PD (emb (φ^[i] (cv s))) ∧ PD (twin (emb (φ^[i] (cv s)))) := by
  have hc : ContinuousAt (fun s => φ^[i] (cv s)) 0 := (iter i).1.continuousAt
  have e1 : ∀ j, ∀ᶠ s in nhds (0:ℝ), 0 < pdv (emb (φ^[i] (cv s))) j := fun j =>
    (((cont_pdv_emb j).continuousAt.comp hc).eventually_const_lt ((pd_at0 i).1 j)).mono
      fun s hs => hs
  have e2 : ∀ j, ∀ᶠ s in nhds (0:ℝ), 0 < pdv (twin (emb (φ^[i] (cv s)))) j := fun j =>
    (((cont_pdv_twin j).continuousAt.comp hc).eventually_const_lt ((pd_at0 i).2 j)).mono
      fun s hs => hs
  exact (Filter.eventually_all.2 e1).and (Filter.eventually_all.2 e2)

/-- Local form of `not_finite_order`: arbitrarily close to the special tetrahedron there are
tetrahedra of the family whose `k`-th image is not proportional to them. -/
theorem not_finite_order_near (k : ℕ) (hk : 1 ≤ k) :
    ∃ᶠ s in nhds (0:ℝ), ∀ l : ℝ, l ≠ 0 → Φ^[k] (emb (cv s)) ≠ l • emb (cv s) := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hratio : ∀ᶠ s in nhds (0:ℝ),
      (φ^[k] (cv s)) 3 / (φ^[k] (cv s)) 2 = (cv s) 3 / (cv s) 2 := by
    refine hcon.mono fun s hs => ?_
    push_neg at hs
    obtain ⟨l, hl, hP⟩ := hs
    rw [conj_iter, emb_smul] at hP
    have := emb_inj hP
    rw [this]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hl]
  obtain ⟨hd, hv⟩ := iter k
  have hd3 : HasDerivAt (fun s => (φ^[k] (cv s)) 3) (πk k) 0 := by
    have := (hasDerivAt_pi.1 hd) 3; simpa [e4] using this
  have hd2 : HasDerivAt (fun s => (φ^[k] (cv s)) 2) 0 0 := by
    have := (hasDerivAt_pi.1 hd) 2; simpa [e4] using this
  have hv3 : (φ^[k] (cv 0)) 3 = 0 := by rw [hv]; split_ifs <;> simp [x0]
  set c0 := (φ^[k] (cv 0)) 2 with hc0
  have hc0' : c0 = if Even k then 4 else 1/4 := by
    rw [hc0, hv]; split_ifs <;> simp [x0]; norm_num
  have hc0ne : c0 ≠ 0 := by rw [hc0']; split_ifs <;> norm_num
  have hL := hd3.div hd2 hc0ne
  have hR : HasDerivAt (fun s => (cv s) 3 / (cv s) 2) (1/4) 0 := by
    have h3 : HasDerivAt (fun s => (cv s) 3) 1 0 := by simpa [cv] using hasDerivAt_id' (0:ℝ)
    have h2 : HasDerivAt (fun s => (cv s) 2) 0 0 := by
      have := (hasDerivAt_pi.1 hasDerivAt_cv) 2; simpa [e4] using this
    have := h3.div h2 (by simp [cv])
    convert this using 1; simp [cv]; norm_num
  have hR' : HasDerivAt (fun s => (φ^[k] (cv s)) 3 / (φ^[k] (cv s)) 2) (1/4) 0 :=
    hR.congr_of_eventuallyEq hratio
  have key := hL.unique hR'
  rw [hv3] at key
  simp only [mul_zero, zero_mul, sub_zero] at key
  have key2 : πk k / c0 = 1/4 := by
    have hX : φ^[k] (cv 0) 2 ≠ 0 := hc0ne
    rw [← key, hc0]; field_simp
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hm : 1 ≤ m := by omega
    rw [πk_even, hc0', if_pos (even_two_mul m)] at key2
    have : (1:ℝ) < (8/5) ^ m := one_lt_pow₀ (by norm_num) (by omega)
    linarith [show (8/5 : ℝ) ^ m = 1 by linarith]
  · rw [πk_odd, hc0', if_neg (by simpa [Nat.even_add_one] using even_two_mul m)] at key2
    have h1 : (1:ℝ) ≤ (8/5) ^ m := one_le_pow₀ (by norm_num)
    have h2 := μ1_gt
    have : μ1 * (8/5 : ℝ) ^ m = 1/16 := by linarith [key2]
    nlinarith

/-! ## The conjecture, for tetrahedra -/

/-- **Havel's Conjecture 9 is false.**  For every `k ≥ 1` there is a non-degenerate tetrahedron
`T₀` such that: (i) chains `T₀ → W₀ → T₁ → W₁ → ⋯ → T_k` exist, where each `W_i` is a twin of
`T_i` in the sense of Definition 7 (natural parameters swapped `u↔z, v↔y, w↔x`) and each
`T_{i+1}` is a reciprocal of `W_i` (at any positive scale), all of them non-degenerate
tetrahedra; and (ii) for every such chain, `T_k` is not similar to `T₀` (with the vertex labels
kept). -/
theorem havel_conjecture9_false (k : ℕ) (hk : 1 ≤ k) :
    ∃ T₀ : Tet, T₀.vol ≠ 0 ∧
      (∃ T W : ℕ → Tet, T 0 = T₀ ∧ (∀ i ≤ k, (T i).vol ≠ 0) ∧ (∀ i < k, (W i).vol ≠ 0) ∧
        (∀ i < k, IsTwin (T i) (W i)) ∧ (∀ i < k, IsRecip (W i) (T (i+1)))) ∧
      ∀ T W : ℕ → Tet, T 0 = T₀ → (∀ i ≤ k, (T i).vol ≠ 0) → (∀ i < k, (W i).vol ≠ 0) →
        (∀ i < k, IsTwin (T i) (W i)) → (∀ i < k, IsRecip (W i) (T (i+1))) →
        ¬ Similar T₀ (T k) := by
  obtain ⟨s, hne, hpd⟩ := ((not_finite_order_near k hk).and_eventually
    ((Filter.eventually_all_finset (Finset.range (k+1))).2 (fun i _ => ev_pd i))).exists
  set T0 : Tet := ⟨tA s, tB s, tC s, tD s⟩ with hT0
  have hg0 : T0.gram = emb (cv s) := gram_t s
  have hv0 : T0.vol ≠ 0 := by simp only [T0, Tet.vol, vol_t]; norm_num
  refine ⟨T0, hv0, ?_, ?_⟩
  · let T : ℕ → Tet := fun i => if i = 0 then T0 else mkTet (emb (φ^[i] (cv s)))
    let W : ℕ → Tet := fun i => mkTet (twin (emb (φ^[i] (cv s))))
    have gT : ∀ i ≤ k, (T i).gram = emb (φ^[i] (cv s)) ∧ (T i).vol ≠ 0 := by
      intro i hi
      by_cases h0 : i = 0
      · subst h0; simp only [T, if_pos rfl]; exact ⟨hg0, hv0⟩
      · simp only [T, if_neg h0]
        have := mkTet_spec (hpd i (Finset.mem_range.2 (by omega))).1
        exact ⟨this.2, this.1⟩
    have gW : ∀ i ≤ k, (W i).gram = twin (emb (φ^[i] (cv s))) ∧ (W i).vol ≠ 0 := by
      intro i hi
      have := mkTet_spec (hpd i (Finset.mem_range.2 (by omega))).2
      exact ⟨this.2, this.1⟩
    refine ⟨T, W, by simp [T], fun i hi => (gT i hi).2, fun i hi => (gW i hi.le).2, ?_, ?_⟩
    · intro i hi
      unfold IsTwin
      rw [areas_eq (W i), (gW i hi.le).1, ← (gT i hi.le).1]
      exact natPar_twinT (T i)
    · intro i hi
      refine ⟨1, one_pos, ?_⟩
      rw [(gT (i+1) hi).1, s3_one_smul, (gW i hi.le).1, Function.iterate_succ_apply', ← conj]
      rfl
  · intro T W h0 hT hW htw hre hsim
    obtain ⟨l, hl, hTk⟩ := chain T W k hT hW htw hre k le_rfl
    obtain ⟨c, hc, hgc⟩ := hsim.gram
    rw [h0, hg0] at hTk
    rw [hg0] at hgc
    apply hne (l⁻¹ * c) (mul_ne_zero (inv_ne_zero hl.ne') hc.ne')
    rw [← s3_smul_smul, ← hgc, hTk, s3_smul_smul, inv_mul_cancel₀ hl.ne', s3_one_smul]


/-! ## The natural parameters as contact-triangle areas (Part II, Definition 2) -/

def V3.neg' (u : V3) : V3 := ⟨-u.x, -u.y, -u.z⟩

/-- Orthogonal projection of `X` on the plane through `P` with normal `n`. -/
def foot (X P n : V3) : V3 := X.sub (V3.smul (dot (X.sub P) n / dot n n) n)

lemma nrm_congr {u v : V3} (h : dot u u = dot v v) : nrm u = nrm v := by
  unfold nrm; rw [h]

lemma contact (P Q R S I : V3) (σ wQ Fn Fm Fk : ℝ) (hσ : 0 < σ)
    (hn0 : 0 < dot (cross (Q.sub P) (R.sub P)) (cross (Q.sub P) (R.sub P)))
    (hFn : Fn = nrm (cross (Q.sub P) (R.sub P))) (hFm : Fm = nrm (cross (Q.sub P) (S.sub P)))
    (hFk : 0 ≤ Fk) (hk : Fk ^ 2 = dot (cross (Q.sub P) (R.sub P)) (cross (Q.sub P) (R.sub P))
        + dot (cross (Q.sub P) (S.sub P)) (cross (Q.sub P) (S.sub P))
        - 2 * dot (cross (Q.sub P) (R.sub P)) (cross (Q.sub P) (S.sub P)))
    (hI : V3.smul σ (I.sub P) =
      (V3.smul wQ (Q.sub P)).add ((V3.smul (Fm/2) (R.sub P)).add (V3.smul (Fn/2) (S.sub P)))) :
    nrm (cross (Q.sub P) ((foot I P (cross (Q.sub P) (R.sub P))).sub P)) =
      ((2*(Fn/2) + 2*(Fm/2))^2 - 16*(Fk/4)^2) / (2*(2*σ)) := by
  set a := Q.sub P; set c := R.sub P; set d := S.sub P
  set n := cross a c; set m := cross a d; set e := I.sub P
  set t := dot e n / dot n n with ht
  have hnn : dot n n ≠ 0 := hn0.ne'
  have hfoot : (foot I P n).sub P = e.sub (V3.smul t n) := by
    simp only [foot, e, t]; ext <;> simp only [V3.sub, V3.smul] <;> ring
  set v := cross a ((foot I P n).sub P)
  have hcr : cross v n = V3.smul (-(dot e n - t * dot n n)) a := by
    simp only [v, hfoot, n]; ext <;> simp only [cross, dot, V3.sub, V3.smul] <;> ring
  have h0 : dot e n - t * dot n n = 0 := by rw [ht]; field_simp; ring
  have hlag := lagrange v n
  rw [hcr, h0] at hlag
  have hvv : dot v v * dot n n = (dot v n)^2 := by
    simp only [dot, V3.smul, neg_zero, zero_mul] at hlag ⊢; linarith
  have hvn : dot v n = dot (cross a e) n := by
    simp only [v, hfoot, n]; simp only [dot, cross, V3.sub, V3.smul]; ring
  have hae : σ * dot (cross a e) n = Fm/2 * dot n n + Fn/2 * dot m n := by
    have : σ * dot (cross a e) n = dot (cross a (V3.smul σ e)) n := by
      simp only [dot, cross, V3.smul]; ring
    rw [this, hI]; simp only [n, m, dot, cross, V3.add, V3.smul]; ring
  -- sizes
  have nn : nrm n ^ 2 = dot n n := Real.sq_sqrt (dot_self_nonneg n)
  have mm : nrm m ^ 2 = dot m m := Real.sq_sqrt (dot_self_nonneg m)
  have npos : 0 < nrm n := Real.sqrt_pos.2 hn0
  have cs' : - dot m n ≤ nrm m * nrm n := by
    have := dot_le_sqrt m.neg n
    have e1 : dot m.neg n = - dot m n := by simp only [dot, V3.neg]; ring
    rw [e1, norm_neg] at this; exact this
  have hK : 0 ≤ nrm m * nrm n + dot m n := by linarith
  -- |v| |n| = |v·n|
  have hv : nrm v * nrm n = |dot v n| := by
    unfold nrm
    rw [← Real.sqrt_mul (dot_self_nonneg v), hvv, Real.sqrt_sq_eq_abs]
  have hvn' : dot v n = nrm n * (nrm m * nrm n + dot m n) / (2 * σ) := by
    rw [hvn]; field_simp
    linear_combination 2 * hae + dot n n * hFm + dot m n * hFn - nrm m * nn
  rw [hvn', abs_of_nonneg (by positivity)] at hv
  have hv2 : nrm v = (nrm m * nrm n + dot m n) / (2 * σ) := by
    field_simp at hv ⊢; nlinarith [hv]
  rw [hv2, hFn, hFm]
  have hdm : dot m n = dot n m := by simp only [dot]; ring
  rw [hdm]
  field_simp
  rw [hk, ← nn, ← mm]; ring

/-- The in-centre: the face areas as weights on the opposite vertices. -/
def incenter (T : Tet) : V3 :=
  V3.smul (T.areas.F1 + T.areas.F2 + T.areas.F3 + T.areas.F4)⁻¹
    ((V3.smul T.areas.F4 T.A).add ((V3.smul T.areas.F3 T.B).add
      ((V3.smul T.areas.F2 T.C).add (V3.smul T.areas.F1 T.D))))

/-- The in-sphere touch points on the faces ABC, ABD, ACD. -/
def tABC (T : Tet) : V3 := foot (incenter T) T.A (cross (T.B.sub T.A) (T.C.sub T.A))
def tABD (T : Tet) : V3 := foot (incenter T) T.A (cross (T.B.sub T.A) (T.D.sub T.A))
def tACD (T : Tet) : V3 := foot (incenter T) T.A (cross (T.C.sub T.A) (T.D.sub T.A))

/-- The natural parameters by Definition 2 of Part II: `u = 2|ABN|` with `N` the touch
point on a face through `AB` (here `|PQ × PN| = 2|PQN|`), and likewise for the other edges. -/
def natGeo (T : Tet) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (nrm (cross (T.B.sub T.A) ((tABC T).sub T.A)), nrm (cross (T.C.sub T.A) ((tABC T).sub T.A)),
   nrm (cross (T.D.sub T.A) ((tABD T).sub T.A)), nrm (cross (T.C.sub T.B) ((tABC T).sub T.B)),
   nrm (cross (T.D.sub T.B) ((tABD T).sub T.B)), nrm (cross (T.D.sub T.C) ((tACD T).sub T.C)))

lemma pos_of_dot {n x : V3} (h : dot n x ≠ 0) : 0 < dot n n := by
  rcases (dot_self_nonneg n).lt_or_eq with h1 | h1
  · exact h1
  · exfalso; apply h
    have hc := cs n x
    rw [← h1, zero_mul] at hc
    nlinarith [sq_nonneg (dot n x)]

lemma sum_pos (T : Tet) (hT : T.vol ≠ 0) :
    0 < T.areas.F1 + T.areas.F2 + T.areas.F3 + T.areas.F4 := by
  have h : 0 < dot (cross (T.B.sub T.A) (T.C.sub T.A)) (cross (T.B.sub T.A) (T.C.sub T.A)) :=
    pos_of_dot (x := T.D.sub T.A) (by
      intro h; apply hT; simp only [Tet.vol, vol6, dot, cross, V3.sub] at h ⊢; linear_combination h)
  have h1 : 0 < T.areas.F1 := by simp only [Tet.areas, nrm]; positivity
  have : 0 ≤ T.areas.F2 := by simp only [Tet.areas, nrm]; positivity
  have : 0 ≤ T.areas.F3 := by simp only [Tet.areas, nrm]; positivity
  have : 0 ≤ T.areas.F4 := by simp only [Tet.areas, nrm]; positivity
  linarith

lemma geo_u (T : Tet) (hT : T.vol ≠ 0) :
    nrm (cross (T.B.sub T.A) ((tABC T).sub T.A)) =
      ((2*(nrm (cross (T.B.sub T.A) (T.C.sub T.A))/2) + 2*(nrm (cross (T.B.sub T.A) (T.D.sub T.A))/2))^2 - 16*(nrm (cross (T.B.sub T.A) (T.D.sub T.C))/4)^2) /
        (2*(2*(T.areas.F1 + T.areas.F2 + T.areas.F3 + T.areas.F4))) := by
  have hσ := sum_pos T hT
  have hσ0 := hσ.ne'
  have ht : tABC T = foot (incenter T) T.A (cross (T.B.sub T.A) (T.C.sub T.A)) := by
    simp only [tABC, foot] <;> first | rfl | (ext <;> simp only [dot, cross, V3.sub, V3.smul] <;> ring)
  rw [ht]
  refine contact T.A T.B T.C T.D (incenter T) _ (nrm (cross (T.C.sub T.A) (T.D.sub T.A))/2) _ _ _ hσ ?_ ?_ ?_
    (Real.sqrt_nonneg _) ?_ ?_
  · exact pos_of_dot (x := (T.D.sub T.A)) (by
      intro h; apply hT; simp only [Tet.vol, vol6, dot, cross, V3.sub] at h ⊢
      linear_combination (1:ℝ) * h)
  · exact nrm_congr (by simp only [dot, cross, V3.sub]; try ring)
  · exact nrm_congr (by simp only [dot, cross, V3.sub]; try ring)
  · rw [nrm, Real.sq_sqrt (dot_self_nonneg _)]; simp only [dot, cross, V3.sub]; ring
  · simp only [Tet.areas] at hσ0 ⊢
    simp only [incenter, Tet.areas]
    generalize nrm (cross (T.B.sub T.A) (T.C.sub T.A)) = f1 at hσ0 ⊢
    generalize nrm (cross (T.B.sub T.A) (T.D.sub T.A)) = f2 at hσ0 ⊢
    generalize nrm (cross (T.C.sub T.A) (T.D.sub T.A)) = f3 at hσ0 ⊢
    generalize nrm (cross (T.C.sub T.B) (T.D.sub T.B)) = f4 at hσ0 ⊢
    have hs : f1 + f2 + f3 + f4 ≠ 0 := by intro h; apply hσ0; linarith
    ext <;> simp only [V3.smul, V3.add, V3.sub] <;> field_simp <;> ring

lemma geo_v (T : Tet) (hT : T.vol ≠ 0) :
    nrm (cross (T.C.sub T.A) ((tABC T).sub T.A)) =
      ((2*(nrm (cross (T.B.sub T.A) (T.C.sub T.A))/2) + 2*(nrm (cross (T.C.sub T.A) (T.D.sub T.A))/2))^2 - 16*(nrm (cross (T.C.sub T.A) (T.D.sub T.B))/4)^2) /
        (2*(2*(T.areas.F1 + T.areas.F2 + T.areas.F3 + T.areas.F4))) := by
  have hσ := sum_pos T hT
  have hσ0 := hσ.ne'
  have ht : tABC T = foot (incenter T) T.A (cross (T.C.sub T.A) (T.B.sub T.A)) := by
    simp only [tABC, foot] <;> first | rfl | (ext <;> simp only [dot, cross, V3.sub, V3.smul] <;> ring)
  rw [ht]
  refine contact T.A T.C T.B T.D (incenter T) _ (nrm (cross (T.B.sub T.A) (T.D.sub T.A))/2) _ _ _ hσ ?_ ?_ ?_
    (Real.sqrt_nonneg _) ?_ ?_
  · exact pos_of_dot (x := (T.D.sub T.A)) (by
      intro h; apply hT; simp only [Tet.vol, vol6, dot, cross, V3.sub] at h ⊢
      linear_combination (-1:ℝ) * h)
  · exact nrm_congr (by simp only [dot, cross, V3.sub]; try ring)
  · exact nrm_congr (by simp only [dot, cross, V3.sub]; try ring)
  · rw [nrm, Real.sq_sqrt (dot_self_nonneg _)]; simp only [dot, cross, V3.sub]; ring
  · simp only [Tet.areas] at hσ0 ⊢
    simp only [incenter, Tet.areas]
    generalize nrm (cross (T.B.sub T.A) (T.C.sub T.A)) = f1 at hσ0 ⊢
    generalize nrm (cross (T.B.sub T.A) (T.D.sub T.A)) = f2 at hσ0 ⊢
    generalize nrm (cross (T.C.sub T.A) (T.D.sub T.A)) = f3 at hσ0 ⊢
    generalize nrm (cross (T.C.sub T.B) (T.D.sub T.B)) = f4 at hσ0 ⊢
    have hs : f1 + f2 + f3 + f4 ≠ 0 := by intro h; apply hσ0; linarith
    ext <;> simp only [V3.smul, V3.add, V3.sub] <;> field_simp <;> ring

lemma geo_w (T : Tet) (hT : T.vol ≠ 0) :
    nrm (cross (T.D.sub T.A) ((tABD T).sub T.A)) =
      ((2*(nrm (cross (T.B.sub T.A) (T.D.sub T.A))/2) + 2*(nrm (cross (T.C.sub T.A) (T.D.sub T.A))/2))^2 - 16*(nrm (cross (T.D.sub T.A) (T.C.sub T.B))/4)^2) /
        (2*(2*(T.areas.F1 + T.areas.F2 + T.areas.F3 + T.areas.F4))) := by
  have hσ := sum_pos T hT
  have hσ0 := hσ.ne'
  have ht : tABD T = foot (incenter T) T.A (cross (T.D.sub T.A) (T.B.sub T.A)) := by
    simp only [tABD, foot] <;> first | rfl | (ext <;> simp only [dot, cross, V3.sub, V3.smul] <;> ring)
  rw [ht]
  refine contact T.A T.D T.B T.C (incenter T) _ (nrm (cross (T.B.sub T.A) (T.C.sub T.A))/2) _ _ _ hσ ?_ ?_ ?_
    (Real.sqrt_nonneg _) ?_ ?_
  · exact pos_of_dot (x := (T.C.sub T.A)) (by
      intro h; apply hT; simp only [Tet.vol, vol6, dot, cross, V3.sub] at h ⊢
      linear_combination (1:ℝ) * h)
  · exact nrm_congr (by simp only [dot, cross, V3.sub]; try ring)
  · exact nrm_congr (by simp only [dot, cross, V3.sub]; try ring)
  · rw [nrm, Real.sq_sqrt (dot_self_nonneg _)]; simp only [dot, cross, V3.sub]; ring
  · simp only [Tet.areas] at hσ0 ⊢
    simp only [incenter, Tet.areas]
    generalize nrm (cross (T.B.sub T.A) (T.C.sub T.A)) = f1 at hσ0 ⊢
    generalize nrm (cross (T.B.sub T.A) (T.D.sub T.A)) = f2 at hσ0 ⊢
    generalize nrm (cross (T.C.sub T.A) (T.D.sub T.A)) = f3 at hσ0 ⊢
    generalize nrm (cross (T.C.sub T.B) (T.D.sub T.B)) = f4 at hσ0 ⊢
    have hs : f1 + f2 + f3 + f4 ≠ 0 := by intro h; apply hσ0; linarith
    ext <;> simp only [V3.smul, V3.add, V3.sub] <;> field_simp <;> ring

lemma geo_x (T : Tet) (hT : T.vol ≠ 0) :
    nrm (cross (T.C.sub T.B) ((tABC T).sub T.B)) =
      ((2*(nrm (cross (T.B.sub T.A) (T.C.sub T.A))/2) + 2*(nrm (cross (T.C.sub T.B) (T.D.sub T.B))/2))^2 - 16*(nrm (cross (T.D.sub T.A) (T.C.sub T.B))/4)^2) /
        (2*(2*(T.areas.F1 + T.areas.F2 + T.areas.F3 + T.areas.F4))) := by
  have hσ := sum_pos T hT
  have hσ0 := hσ.ne'
  have ht : tABC T = foot (incenter T) T.B (cross (T.C.sub T.B) (T.A.sub T.B)) := by
    simp only [tABC, foot] <;> first | rfl | (ext <;> simp only [dot, cross, V3.sub, V3.smul] <;> ring)
  rw [ht]
  refine contact T.B T.C T.A T.D (incenter T) _ (nrm (cross (T.B.sub T.A) (T.D.sub T.A))/2) _ _ _ hσ ?_ ?_ ?_
    (Real.sqrt_nonneg _) ?_ ?_
  · exact pos_of_dot (x := (T.D.sub T.B)) (by
      intro h; apply hT; simp only [Tet.vol, vol6, dot, cross, V3.sub] at h ⊢
      linear_combination (1:ℝ) * h)
  · exact nrm_congr (by simp only [dot, cross, V3.sub]; try ring)
  · exact nrm_congr (by simp only [dot, cross, V3.sub]; try ring)
  · rw [nrm, Real.sq_sqrt (dot_self_nonneg _)]; simp only [dot, cross, V3.sub]; ring
  · simp only [Tet.areas] at hσ0 ⊢
    simp only [incenter, Tet.areas]
    generalize nrm (cross (T.B.sub T.A) (T.C.sub T.A)) = f1 at hσ0 ⊢
    generalize nrm (cross (T.B.sub T.A) (T.D.sub T.A)) = f2 at hσ0 ⊢
    generalize nrm (cross (T.C.sub T.A) (T.D.sub T.A)) = f3 at hσ0 ⊢
    generalize nrm (cross (T.C.sub T.B) (T.D.sub T.B)) = f4 at hσ0 ⊢
    have hs : f1 + f2 + f3 + f4 ≠ 0 := by intro h; apply hσ0; linarith
    ext <;> simp only [V3.smul, V3.add, V3.sub] <;> field_simp <;> ring

lemma geo_y (T : Tet) (hT : T.vol ≠ 0) :
    nrm (cross (T.D.sub T.B) ((tABD T).sub T.B)) =
      ((2*(nrm (cross (T.B.sub T.A) (T.D.sub T.A))/2) + 2*(nrm (cross (T.C.sub T.B) (T.D.sub T.B))/2))^2 - 16*(nrm (cross (T.C.sub T.A) (T.D.sub T.B))/4)^2) /
        (2*(2*(T.areas.F1 + T.areas.F2 + T.areas.F3 + T.areas.F4))) := by
  have hσ := sum_pos T hT
  have hσ0 := hσ.ne'
  have ht : tABD T = foot (incenter T) T.B (cross (T.D.sub T.B) (T.A.sub T.B)) := by
    simp only [tABD, foot] <;> first | rfl | (ext <;> simp only [dot, cross, V3.sub, V3.smul] <;> ring)
  rw [ht]
  refine contact T.B T.D T.A T.C (incenter T) _ (nrm (cross (T.B.sub T.A) (T.C.sub T.A))/2) _ _ _ hσ ?_ ?_ ?_
    (Real.sqrt_nonneg _) ?_ ?_
  · exact pos_of_dot (x := (T.C.sub T.B)) (by
      intro h; apply hT; simp only [Tet.vol, vol6, dot, cross, V3.sub] at h ⊢
      linear_combination (-1:ℝ) * h)
  · exact nrm_congr (by simp only [dot, cross, V3.sub]; try ring)
  · exact nrm_congr (by simp only [dot, cross, V3.sub]; try ring)
  · rw [nrm, Real.sq_sqrt (dot_self_nonneg _)]; simp only [dot, cross, V3.sub]; ring
  · simp only [Tet.areas] at hσ0 ⊢
    simp only [incenter, Tet.areas]
    generalize nrm (cross (T.B.sub T.A) (T.C.sub T.A)) = f1 at hσ0 ⊢
    generalize nrm (cross (T.B.sub T.A) (T.D.sub T.A)) = f2 at hσ0 ⊢
    generalize nrm (cross (T.C.sub T.A) (T.D.sub T.A)) = f3 at hσ0 ⊢
    generalize nrm (cross (T.C.sub T.B) (T.D.sub T.B)) = f4 at hσ0 ⊢
    have hs : f1 + f2 + f3 + f4 ≠ 0 := by intro h; apply hσ0; linarith
    ext <;> simp only [V3.smul, V3.add, V3.sub] <;> field_simp <;> ring

lemma geo_z (T : Tet) (hT : T.vol ≠ 0) :
    nrm (cross (T.D.sub T.C) ((tACD T).sub T.C)) =
      ((2*(nrm (cross (T.C.sub T.A) (T.D.sub T.A))/2) + 2*(nrm (cross (T.C.sub T.B) (T.D.sub T.B))/2))^2 - 16*(nrm (cross (T.B.sub T.A) (T.D.sub T.C))/4)^2) /
        (2*(2*(T.areas.F1 + T.areas.F2 + T.areas.F3 + T.areas.F4))) := by
  have hσ := sum_pos T hT
  have hσ0 := hσ.ne'
  have ht : tACD T = foot (incenter T) T.C (cross (T.D.sub T.C) (T.A.sub T.C)) := by
    simp only [tACD, foot] <;> first | rfl | (ext <;> simp only [dot, cross, V3.sub, V3.smul] <;> ring)
  rw [ht]
  refine contact T.C T.D T.A T.B (incenter T) _ (nrm (cross (T.B.sub T.A) (T.C.sub T.A))/2) _ _ _ hσ ?_ ?_ ?_
    (Real.sqrt_nonneg _) ?_ ?_
  · exact pos_of_dot (x := (T.B.sub T.C)) (by
      intro h; apply hT; simp only [Tet.vol, vol6, dot, cross, V3.sub] at h ⊢
      linear_combination (1:ℝ) * h)
  · exact nrm_congr (by simp only [dot, cross, V3.sub]; try ring)
  · exact nrm_congr (by simp only [dot, cross, V3.sub]; try ring)
  · rw [nrm, Real.sq_sqrt (dot_self_nonneg _)]; simp only [dot, cross, V3.sub]; ring
  · simp only [Tet.areas] at hσ0 ⊢
    simp only [incenter, Tet.areas]
    generalize nrm (cross (T.B.sub T.A) (T.C.sub T.A)) = f1 at hσ0 ⊢
    generalize nrm (cross (T.B.sub T.A) (T.D.sub T.A)) = f2 at hσ0 ⊢
    generalize nrm (cross (T.C.sub T.A) (T.D.sub T.A)) = f3 at hσ0 ⊢
    generalize nrm (cross (T.C.sub T.B) (T.D.sub T.B)) = f4 at hσ0 ⊢
    have hs : f1 + f2 + f3 + f4 ≠ 0 := by intro h; apply hσ0; linarith
    ext <;> simp only [V3.smul, V3.add, V3.sub] <;> field_simp <;> ring

/-- The contact-triangle natural parameters equal the rational expressions in the seven areas. -/
theorem natGeo_eq (T : Tet) (hT : T.vol ≠ 0) : natGeo T = natPar T.areas := by
  simp only [natGeo, natPar, nu, nv, nw, nx, ny, nz, sArea]
  rw [geo_u T hT, geo_v T hT, geo_w T hT, geo_x T hT, geo_y T hT, geo_z T hT]
  rfl

/-- The in-centre is on the inner side of each face plane, at distance `|6V| / (2 Σ)` from it
(`Σ` the total surface area): it is the centre of the in-sphere. -/
theorem incenter_dist (T : Tet) (hT : T.vol ≠ 0) :
    let σ := T.areas.F1 + T.areas.F2 + T.areas.F3 + T.areas.F4
    dot ((incenter T).sub T.A) (cross (T.B.sub T.A) (T.C.sub T.A)) * (2 * σ) =
        nrm (cross (T.B.sub T.A) (T.C.sub T.A)) * T.vol ∧
    dot ((incenter T).sub T.A) (cross (T.B.sub T.A) (T.D.sub T.A)) * (2 * σ) =
        - nrm (cross (T.B.sub T.A) (T.D.sub T.A)) * T.vol ∧
    dot ((incenter T).sub T.A) (cross (T.C.sub T.A) (T.D.sub T.A)) * (2 * σ) =
        nrm (cross (T.C.sub T.A) (T.D.sub T.A)) * T.vol ∧
    dot ((incenter T).sub T.B) (cross (T.C.sub T.B) (T.D.sub T.B)) * (2 * σ) =
        - nrm (cross (T.C.sub T.B) (T.D.sub T.B)) * T.vol := by
  intro σ
  have hσ := sum_pos T hT
  simp only [σ, incenter, Tet.areas, Tet.vol, vol6] at hσ ⊢
  generalize nrm (cross (T.B.sub T.A) (T.C.sub T.A)) = f1 at hσ ⊢
  generalize nrm (cross (T.B.sub T.A) (T.D.sub T.A)) = f2 at hσ ⊢
  generalize nrm (cross (T.C.sub T.A) (T.D.sub T.A)) = f3 at hσ ⊢
  generalize nrm (cross (T.C.sub T.B) (T.D.sub T.B)) = f4 at hσ ⊢
  have hs : f1 + f2 + f3 + f4 ≠ 0 := by intro h; linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [dot, cross, V3.smul, V3.add, V3.sub]
    field_simp
    ring

/-! ## The conjecture with the natural parameters of Definition 2 -/

/-- `W` is a twin of `T` in the sense of Definition 7, with the natural parameters of
Definition 2 (contact-triangle areas). -/
def IsTwinGeo (T W : Tet) : Prop := natGeo W = swap6 (natGeo T)

lemma isTwinGeo_iff {T W : Tet} (hT : T.vol ≠ 0) (hW : W.vol ≠ 0) :
    IsTwinGeo T W ↔ IsTwin T W := by
  unfold IsTwinGeo IsTwin; rw [natGeo_eq T hT, natGeo_eq W hW]

/-- **Havel's Conjecture 9 is false**, with the paper's own definitions: natural parameters as
contact-triangle areas (Part II, Definition 2), twin by swapping them (Definition 7),
reciprocal `G_int ↦ κ G_int⁻¹` at any scale `κ > 0`, similarity with the labels kept. -/
theorem havel_conjecture9_false_geo (k : ℕ) (hk : 1 ≤ k) :
    ∃ T₀ : Tet, T₀.vol ≠ 0 ∧
      (∃ T W : ℕ → Tet, T 0 = T₀ ∧ (∀ i ≤ k, (T i).vol ≠ 0) ∧ (∀ i < k, (W i).vol ≠ 0) ∧
        (∀ i < k, IsTwinGeo (T i) (W i)) ∧ (∀ i < k, IsRecip (W i) (T (i+1)))) ∧
      ∀ T W : ℕ → Tet, T 0 = T₀ → (∀ i ≤ k, (T i).vol ≠ 0) → (∀ i < k, (W i).vol ≠ 0) →
        (∀ i < k, IsTwinGeo (T i) (W i)) → (∀ i < k, IsRecip (W i) (T (i+1))) →
        ¬ Similar T₀ (T k) := by
  obtain ⟨T₀, hv, ⟨T, W, h0, hT, hW, htw, hre⟩, hall⟩ := havel_conjecture9_false k hk
  refine ⟨T₀, hv, ⟨T, W, h0, hT, hW, fun i hi => ?_, hre⟩, ?_⟩
  · exact (isTwinGeo_iff (hT i hi.le) (hW i hi)).2 (htw i hi)
  · intro T' W' h0' hT' hW' htw' hre'
    exact hall T' W' h0' hT' hW'
      (fun i hi => (isTwinGeo_iff (hT' i hi.le) (hW' i hi)).1 (htw' i hi)) hre'

end

end HavelTwin

#print axioms HavelTwin.havel_conjecture9_false_geo
#print axioms HavelTwin.havel_conjecture9_false
#print axioms HavelTwin.natGeo_eq
#print axioms HavelTwin.incenter_dist
#print axioms HavelTwin.not_finite_order_scaled
