import Mathlib

open Matrix Filter Topology

namespace GCE

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- quadratic form -/
def qf {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℝ) : ℝ := v ⬝ᵥ (M *ᵥ v)

/-- `[L, B] Γ [L, B]ᵀ` for `Γ = fromBlocks P Q Qᵀ T`. -/
def qb {Z : Type*} (P : Matrix X X ℝ) (Q : Matrix X Y ℝ) (C : Matrix Y X ℝ) (T : Matrix Y Y ℝ)
    (L : Matrix Z X ℝ) (B : Matrix Z Y ℝ) : Matrix Z Z ℝ :=
  L * P * Lᵀ + L * Q * Bᵀ + B * C * Lᵀ + B * T * Bᵀ

/-- How `qb` transforms under `Γ ↦ A Γ Aᵀ + Σ̃` with `A_xy = 0` (a ring identity). -/
lemma qb_lyap {Z : Type*} (P : Matrix X X ℝ) (Q : Matrix X Y ℝ) (C : Matrix Y X ℝ)
    (T : Matrix Y Y ℝ) (Axx : Matrix X X ℝ) (Ayx : Matrix Y X ℝ) (Ayy : Matrix Y Y ℝ)
    (Sxx : Matrix X X ℝ) (Sxy : Matrix X Y ℝ) (Syx : Matrix Y X ℝ) (Syy : Matrix Y Y ℝ)
    (L : Matrix Z X ℝ) (B : Matrix Z Y ℝ) :
    qb (Axx * P * Axxᵀ + Sxx) (Axx * P * Ayxᵀ + Axx * Q * Ayyᵀ + Sxy)
      ((Ayx * P + Ayy * C) * Axxᵀ + Syx)
      ((Ayx * P + Ayy * C) * Ayxᵀ + (Ayx * Q + Ayy * T) * Ayyᵀ + Syy) L B
    = qb P Q C T (L * Axx + B * Ayx) (B * Ayy) + qb Sxx Sxy Syx Syy L B := by
  unfold qb
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  abel

/-- Schur complement `T - Qᵀ P⁻¹ Q`, i.e. `([Γ⁻¹]_yy)⁻¹`. -/
noncomputable def schur (P : Matrix X X ℝ) (Q : Matrix X Y ℝ) (T : Matrix Y Y ℝ) :
    Matrix Y Y ℝ := T - Qᵀ * P⁻¹ * Q

lemma qf_conj {n m : Type*} [Fintype n] [Fintype m] (N : Matrix n m ℝ) (M : Matrix m m ℝ)
    (v : n → ℝ) : qf (N * M * Nᵀ) v = qf M (Nᵀ *ᵥ v) := by
  unfold qf
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

lemma qf_sub {n : Type*} [Fintype n] (M N : Matrix n n ℝ) (v : n → ℝ) :
    qf (M - N) v = qf M v - qf N v := by
  unfold qf; rw [Matrix.sub_mulVec, dotProduct_sub]

lemma qf_add {n : Type*} [Fintype n] (M N : Matrix n n ℝ) (v : n → ℝ) :
    qf (M + N) v = qf M v + qf N v := by
  unfold qf; rw [Matrix.add_mulVec, dotProduct_add]

/-- Key identity: `[L,B]Γ[L,B]ᵀ - B S Bᵀ = (L + B K) P (L + B K)ᵀ` with `K = Qᵀ P⁻¹`. -/
lemma qb_sub_schur {Z : Type*} [Fintype Z] (P : Matrix X X ℝ) (Q : Matrix X Y ℝ)
    (T : Matrix Y Y ℝ) (hP : IsUnit P.det) (hPt : Pᵀ = P)
    (L : Matrix Z X ℝ) (B : Matrix Z Y ℝ) :
    qb P Q Qᵀ T L B - B * schur P Q T * Bᵀ
      = (L + B * (Qᵀ * P⁻¹)) * P * (L + B * (Qᵀ * P⁻¹))ᵀ := by
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hit : (P⁻¹)ᵀ = P⁻¹ := by rw [Matrix.transpose_nonsing_inv, hPt]
  have h1' : ∀ (M : Matrix X Z ℝ), P * (P⁻¹ * M) = M := by
    intro M; rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h2' : ∀ (M : Matrix X Z ℝ), P⁻¹ * (P * M) = M := by
    intro M; rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  unfold qb schur
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hit,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h1', h2',
    h1, h2, Matrix.mul_one]
  abel

lemma schur_le_qb {Z : Type*} [Fintype Z] (P : Matrix X X ℝ) (Q : Matrix X Y ℝ)
    (T : Matrix Y Y ℝ) (hP : IsUnit P.det) (hPt : Pᵀ = P) (hPpsd : ∀ w, 0 ≤ qf P w)
    (L : Matrix Z X ℝ) (B : Matrix Z Y ℝ) (v : Z → ℝ) :
    qf (B * schur P Q T * Bᵀ) v ≤ qf (qb P Q Qᵀ T L B) v := by
  have := qb_sub_schur P Q T hP hPt L B
  have h0 : 0 ≤ qf (qb P Q Qᵀ T L B - B * schur P Q T * Bᵀ) v := by
    rw [this, qf_conj]; exact hPpsd _
  rw [qf_sub] at h0; linarith

lemma schur_eq_qb (P : Matrix X X ℝ) (Q : Matrix X Y ℝ)
    (T : Matrix Y Y ℝ) (hP : IsUnit P.det) (hPt : Pᵀ = P) :
    schur P Q T = qb P Q Qᵀ T (-(Qᵀ * P⁻¹)) 1 := by
  have := qb_sub_schur P Q T hP hPt (-(Qᵀ * P⁻¹)) (1 : Matrix Y Y ℝ)
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, neg_add_cancel,
    Matrix.zero_mul] at this
  exact (sub_eq_zero.mp this).symm

/-- Main theorem (algebraic form of Gutknecht–Barnett Conjecture 1).
`Γ = fromBlocks P Q Qᵀ T` solves `Γ = A Γ Aᵀ + Σ̃` with `A = fromBlocks Axx 0 Ayx Ayy` (null
hypothesis `A_xy = 0`); `G = Ayy G Ayyᵀ + R` where `R` lies below every `[L, I] Σ̃ [L, I]ᵀ`;
`Ayy^n → 0`. Then `G ≤ S` in the Loewner order, `S = ([Γ⁻¹]_yy)⁻¹`. -/
theorem loewner (P : Matrix X X ℝ) (Q : Matrix X Y ℝ) (T : Matrix Y Y ℝ)
    (hP : IsUnit P.det) (hPt : Pᵀ = P) (hPpsd : ∀ w, 0 ≤ qf P w)
    (Axx : Matrix X X ℝ) (Ayx : Matrix Y X ℝ) (Ayy : Matrix Y Y ℝ)
    (Sxx : Matrix X X ℝ) (Sxy : Matrix X Y ℝ) (Syx : Matrix Y X ℝ) (Syy : Matrix Y Y ℝ)
    (hLyap : fromBlocks P Q Qᵀ T
      = fromBlocks Axx 0 Ayx Ayy * fromBlocks P Q Qᵀ T * (fromBlocks Axx 0 Ayx Ayy)ᵀ
        + fromBlocks Sxx Sxy Syx Syy)
    (R G : Matrix Y Y ℝ)
    (hR : ∀ (L : Matrix Y X ℝ) (v : Y → ℝ),
      qf R v ≤ qf (L * Sxx * Lᵀ + L * Sxy + Syx * Lᵀ + Syy) v)
    (hG : G = Ayy * G * Ayyᵀ + R)
    (hstab : Tendsto (fun n : ℕ => Ayy ^ n) atTop (𝓝 0)) :
    ∀ v, qf G v ≤ qf (schur P Q T) v := by
  -- blocks of the Lyapunov equation
  simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_zero] at hLyap
  obtain ⟨hxx, hxy, hyx, hyy⟩ := Matrix.fromBlocks_inj.mp hLyap
  set K := Qᵀ * P⁻¹ with hK
  set S := schur P Q T with hS
  -- S = q(-K, 1) = q(L', Ayy) + Σ-part
  have key : ∀ v, qf (Ayy * S * Ayyᵀ) v + qf R v ≤ qf S v := by
    intro v
    have e1 : S = qb P Q Qᵀ T (-K * Axx + Ayx) Ayy
        + ((-K) * Sxx * (-K)ᵀ + (-K) * Sxy + Syx * (-K)ᵀ + Syy) := by
      rw [hS, schur_eq_qb P Q T hP hPt]
      have hb : qb P Q Qᵀ T (-K) (1 : Matrix Y Y ℝ) = qb (Axx * P * Axxᵀ + Sxx)
          (Axx * P * Ayxᵀ + Axx * Q * Ayyᵀ + Sxy) ((Ayx * P + Ayy * Qᵀ) * Axxᵀ + Syx)
          ((Ayx * P + Ayy * Qᵀ) * Ayxᵀ + (Ayx * Q + Ayy * T) * Ayyᵀ + Syy) (-K) 1 := by
        rw [← hxx, ← hxy, ← hyx, ← hyy]
      rw [hb, qb_lyap]
      unfold qb
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one]
    have a1 := schur_le_qb P Q T hP hPt hPpsd (-K * Axx + Ayx) Ayy v
    have a2 := hR (-K) v
    have hSv : qf S v = qf (qb P Q Qᵀ T (-K * Axx + Ayx) Ayy) v
        + qf ((-K) * Sxx * (-K)ᵀ + (-K) * Sxy + Syx * (-K)ᵀ + Syy) v := by
      conv_lhs => rw [e1]
      rw [qf_add]
    linarith
  -- D = S - G satisfies qf D v ≥ qf D (Ayyᵀ v)
  set D := S - G
  have step : ∀ v, qf D (Ayyᵀ *ᵥ v) ≤ qf D v := by
    intro v
    have h := key v
    have hGv : qf G v = qf (Ayy * G * Ayyᵀ) v + qf R v := by rw [← qf_add, ← hG]
    have : qf D (Ayyᵀ *ᵥ v) = qf (Ayy * S * Ayyᵀ) v - qf (Ayy * G * Ayyᵀ) v := by
      rw [qf_sub, qf_conj, qf_conj]
    show qf D (Ayyᵀ *ᵥ v) ≤ qf (S - G) v
    rw [this, qf_sub]; linarith
  have iter : ∀ n v, qf D (((Ayyᵀ) ^ n) *ᵥ v) ≤ qf D v := by
    intro n; induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (step _).trans (ih v)
  intro v
  have hlim : Tendsto (fun n : ℕ => qf D (((Ayyᵀ) ^ n) *ᵥ v)) atTop
      (𝓝 (qf D ((0 : Matrix Y Y ℝ) *ᵥ v))) := by
    have hc : Continuous (fun w : Y → ℝ => qf D w) := by
      unfold qf; fun_prop
    have ht : Tendsto (fun n : ℕ => ((Ayyᵀ) ^ n) *ᵥ v) atTop (𝓝 ((0 : Matrix Y Y ℝ) *ᵥ v)) := by
      have : Tendsto (fun n : ℕ => (Ayy ^ n)ᵀ) atTop (𝓝 (0ᵀ)) :=
        (continuous_id.matrix_transpose.tendsto 0).comp hstab
      simp only [Matrix.transpose_pow, Matrix.transpose_zero] at this
      exact ((continuous_id.matrix_mulVec continuous_const).tendsto 0).comp this
    exact (hc.tendsto _).comp ht
  have h0 : qf D ((0 : Matrix Y Y ℝ) *ᵥ v) = 0 := by simp [qf]
  have : 0 ≤ qf D v := by
    rw [← h0]; exact le_of_tendsto' hlim (fun n => iter n v)
  have := qf_sub S G v
  linarith

/-- Eigenvalue form: every real eigenvalue of `S⁻¹ G` (i.e. of `[Γ⁻¹]_yy Γ_{yy|x}`) is `≤ 1`,
given `G ≤ S` in the Loewner order and `G` positive definite. -/
theorem eig_le_one (S G : Matrix Y Y ℝ) (hle : ∀ v, qf G v ≤ qf S v)
    (hGpd : ∀ v, v ≠ 0 → 0 < qf G v) (v : Y → ℝ) (hv : v ≠ 0) (μ : ℝ)
    (heig : (S⁻¹ * G) *ᵥ v = μ • v) : μ ≤ 1 := by
  -- S is invertible: S w = 0 with w ≠ 0 would give qf S w = 0 < qf G w ≤ qf S w
  have hinj : Function.Injective S.mulVec := by
    intro a b hab
    by_contra hne
    have hw : a - b ≠ 0 := sub_ne_zero.mpr hne
    have h0 : S *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have := (hGpd _ hw).trans_le (hle _)
    simp [qf, h0] at this
  have hS : IsUnit S := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hSd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hGv : G *ᵥ v = μ • (S *ᵥ v) := by
    have : S *ᵥ ((S⁻¹ * G) *ᵥ v) = G *ᵥ v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hSd, Matrix.one_mul]
    rw [← this, heig, Matrix.mulVec_smul]
  have hq : qf G v = μ * qf S v := by
    unfold qf; rw [hGv, dotProduct_smul, smul_eq_mul]
  have hGpos := hGpd v hv
  have hSpos : 0 < qf S v := hGpos.trans_le (hle v)
  have h := hle v
  rw [hq] at h hGpos
  nlinarith

/-- The paper's innovation structure: `Σ̃` is the stacked innovation covariance, nonzero only on the
first lag, `Σ̃ = E Σ Eᵀ` with `E = diag(Ex, Ey)`, and `R = Ey Σ_{yy|x} Eyᵀ`. Then `R` lies below every
`[L, I] Σ̃ [L, I]ᵀ`. -/
theorem innovation_bound {X0 Y0 : Type*} [Fintype X0] [Fintype Y0] [DecidableEq X0]
    [DecidableEq Y0]
    (Wxx : Matrix X0 X0 ℝ) (Wxy : Matrix X0 Y0 ℝ) (Wyy : Matrix Y0 Y0 ℝ)
    (hW : IsUnit Wxx.det) (hWt : Wxxᵀ = Wxx) (hWpsd : ∀ w, 0 ≤ qf Wxx w)
    (Ex : Matrix X X0 ℝ) (Ey : Matrix Y Y0 ℝ) (L : Matrix Y X ℝ) (v : Y → ℝ) :
    qf (Ey * schur Wxx Wxy Wyy * Eyᵀ) v ≤
      qf (L * (Ex * Wxx * Exᵀ) * Lᵀ + L * (Ex * Wxy * Eyᵀ) + (Ey * Wxyᵀ * Exᵀ) * Lᵀ
        + Ey * Wyy * Eyᵀ) v := by
  have h := schur_le_qb Wxx Wxy Wyy hW hWt hWpsd (L * Ex) Ey v
  have e : qb Wxx Wxy Wxyᵀ Wyy (L * Ex) Ey = L * (Ex * Wxx * Exᵀ) * Lᵀ + L * (Ex * Wxy * Eyᵀ)
      + (Ey * Wxyᵀ * Exᵀ) * Lᵀ + Ey * Wyy * Eyᵀ := by
    unfold qb; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [e] at h; exact h

/-- `[Γ⁻¹]_yy = S⁻¹` (block inverse through the Schur complement), so `S⁻¹ G` is the paper's
`[Γ⁻¹]_yy Γ_{yy|x}`. -/
theorem inv_block_yy (P : Matrix X X ℝ) (Q : Matrix X Y ℝ) (C : Matrix Y X ℝ) (T : Matrix Y Y ℝ)
    (hP : IsUnit P.det) (hSc : IsUnit (T - C * P⁻¹ * Q).det) :
    (fromBlocks P Q C T)⁻¹.toBlocks₂₂ = (T - C * P⁻¹ * Q)⁻¹ := by
  let := P.invertibleOfIsUnitDet hP
  let := (T - C * ⅟P * Q).invertibleOfIsUnitDet (by rwa [Matrix.invOf_eq_nonsing_inv])
  let := fromBlocks₁₁Invertible P Q C T
  rw [← Matrix.invOf_eq_nonsing_inv, invOf_fromBlocks₁₁_eq, toBlocks_fromBlocks₂₂,
    Matrix.invOf_eq_nonsing_inv, Matrix.invOf_eq_nonsing_inv]

lemma det_unit_of_dom (S G : Matrix Y Y ℝ) (hle : ∀ v, qf G v ≤ qf S v)
    (hGpd : ∀ v, v ≠ 0 → 0 < qf G v) : IsUnit S.det := by
  have hinj : Function.Injective S.mulVec := by
    intro a b hab
    by_contra hne
    have hw : a - b ≠ 0 := sub_ne_zero.mpr hne
    have h0 : S *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have := (hGpd _ hw).trans_le (hle _)
    simp [qf, h0] at this
  exact (Matrix.isUnit_iff_isUnit_det S).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

/-- **Gutknecht–Barnett, Conjecture 1**, in the form of the paper's Theorem 1.
State ordering (x-lags, y-lags). `Γ = fromBlocks P Q Qᵀ T` solves `Γ = A Γ Aᵀ + Σ̃`, `A` has
`A_xy = 0` (null hypothesis), `Σ̃` is the innovation covariance placed by `E = diag(Ex, Ey)`,
`G = Γ_{yy|x}` solves `G = Ayy G Ayyᵀ + Ey Σ_{yy|x} Eyᵀ` and is positive definite, and
`Ayy^n → 0`. Then every real eigenvalue of `[Γ⁻¹]_yy Γ_{yy|x}` is at most `1`. -/
theorem conjecture {X0 Y0 : Type*} [Fintype X0] [Fintype Y0] [DecidableEq X0] [DecidableEq Y0]
    (P : Matrix X X ℝ) (Q : Matrix X Y ℝ) (T : Matrix Y Y ℝ)
    (hP : IsUnit P.det) (hPt : Pᵀ = P) (hPpsd : ∀ w, 0 ≤ qf P w)
    (Axx : Matrix X X ℝ) (Ayx : Matrix Y X ℝ) (Ayy : Matrix Y Y ℝ)
    (Wxx : Matrix X0 X0 ℝ) (Wxy : Matrix X0 Y0 ℝ) (Wyy : Matrix Y0 Y0 ℝ)
    (hW : IsUnit Wxx.det) (hWt : Wxxᵀ = Wxx) (hWpsd : ∀ w, 0 ≤ qf Wxx w)
    (Ex : Matrix X X0 ℝ) (Ey : Matrix Y Y0 ℝ)
    (hLyap : fromBlocks P Q Qᵀ T
      = fromBlocks Axx 0 Ayx Ayy * fromBlocks P Q Qᵀ T * (fromBlocks Axx 0 Ayx Ayy)ᵀ
        + fromBlocks (Ex * Wxx * Exᵀ) (Ex * Wxy * Eyᵀ) (Ey * Wxyᵀ * Exᵀ) (Ey * Wyy * Eyᵀ))
    (G : Matrix Y Y ℝ)
    (hG : G = Ayy * G * Ayyᵀ + Ey * schur Wxx Wxy Wyy * Eyᵀ)
    (hGpd : ∀ v, v ≠ 0 → 0 < qf G v)
    (hstab : Tendsto (fun n : ℕ => Ayy ^ n) atTop (𝓝 0))
    (v : Y → ℝ) (hv : v ≠ 0) (μ : ℝ)
    (heig : ((fromBlocks P Q Qᵀ T)⁻¹.toBlocks₂₂ * G) *ᵥ v = μ • v) : μ ≤ 1 := by
  have hle := loewner P Q T hP hPt hPpsd Axx Ayx Ayy _ _ _ _ hLyap _ G
    (fun L w => innovation_bound Wxx Wxy Wyy hW hWt hWpsd Ex Ey L w) hG hstab
  have hSd := det_unit_of_dom _ G hle hGpd
  rw [inv_block_yy P Q Qᵀ T hP hSd] at heig
  exact eig_le_one (schur P Q T) G hle hGpd v hv μ heig

end GCE
