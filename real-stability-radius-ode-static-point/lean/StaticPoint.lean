import Mathlib

open Complex Filter Topology

namespace GGO

/-- characteristic polynomial `det(λI - M(E))` of the example, with `a = e₁+e₂`, `b = e₂`. -/
noncomputable def f (v : (ℝ × ℝ) × ℂ) : ℂ :=
  (v.2 ^ 2 + 2) * (v.2 + 1) - ((v.1.1 : ℂ) + (v.1.2 : ℂ)) * (v.2 + 1) - (v.1.2 : ℂ) * (v.2 ^ 2 + 1)

def Estar : ℝ × ℝ := (1, 0)

noncomputable def u0 : (ℝ × ℝ) × ℂ := (Estar, I)

lemma f_u0 : f u0 = 0 := by
  simp [f, u0, Estar]; ring_nf

lemma f_contDiff : ContDiff ℝ 1 f := by
  unfold f
  have h1 : ContDiff ℝ 1 (fun v : (ℝ × ℝ) × ℂ => (v.1.1 : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have h2 : ContDiff ℝ 1 (fun v : (ℝ × ℝ) × ℂ => (v.1.2 : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
  have h3 : ContDiff ℝ 1 (fun v : (ℝ × ℝ) × ℂ => v.2) := contDiff_snd
  fun_prop

/-- the constant `c = ∂f/∂λ (E*, i) = -2 + 2i`. -/
noncomputable def c0 : ℂ := -2 + 2 * I

lemma c0_ne : c0 ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp [c0] at this

lemma partial_lam : HasFDerivAt (fun l : ℂ => f (Estar, l))
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c0).restrictScalars ℝ) I := by
  have h : HasDerivAt (fun l : ℂ => f (Estar, l)) c0 I := by
    have : (fun l : ℂ => f (Estar, l)) = fun l => (l ^ 2 + 1) * (l + 1) := by
      funext l; simp [f, Estar]; ring
    rw [this]
    have := ((hasDerivAt_pow 2 I).add_const 1).mul ((hasDerivAt_id I).add_const 1)
    convert this using 1
    · funext l; simp
    · simp only [c0, id]; ring_nf; norm_num [I_sq]; ring
  exact h.hasFDerivAt.restrictScalars ℝ

lemma fderiv_inr : (fderiv ℝ f u0).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℂ) =
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c0).restrictScalars ℝ) := by
  have hf : HasFDerivAt f (fderiv ℝ f u0) u0 :=
    (f_contDiff.differentiable one_ne_zero u0).hasFDerivAt
  have hi : HasFDerivAt (fun l : ℂ => ((Estar, l) : (ℝ × ℝ) × ℂ))
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℂ) I := by
    exact (hasFDerivAt_const Estar I).prodMk (hasFDerivAt_id I)
  have := hf.comp I hi
  exact this.unique partial_lam

noncomputable def eqv : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c0 c0_ne)).restrictScalars ℝ

lemma eqv_coe : (eqv : ℂ →L[ℝ] ℂ) =
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c0).restrictScalars ℝ) := by
  ext x; simp [eqv, ContinuousLinearEquiv.unitsEquivAut_apply]

lemma inv_hyp : ((fderiv ℝ f u0).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℂ)).IsInvertible := by
  rw [fderiv_inr, ← eqv_coe]; exact ⟨eqv, rfl⟩

lemma cdf : ContDiffAt ℝ 1 f u0 := f_contDiff.contDiffAt

/-- the rightmost eigenvalue near `E*`, given by the implicit function theorem. -/
noncomputable def lam : ℝ × ℝ → ℂ := cdf.implicitFunction one_ne_zero inv_hyp

lemma lam_Estar : lam Estar = I := cdf.implicitFunction_apply_self one_ne_zero inv_hyp

lemma lam_root : ∀ᶠ E in 𝓝 Estar, f (E, lam E) = 0 := by
  have h := cdf.eventually_apply_implicitFunction one_ne_zero inv_hyp
  rw [f_u0] at h; exact h

lemma lam_unique : ∀ᶠ v in 𝓝 u0, f v = 0 ↔ lam v.1 = v.2 := by
  have h := cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero inv_hyp
  rw [f_u0] at h; exact h

lemma lam_strict : HasStrictFDerivAt lam
    (-((fderiv ℝ f u0).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℂ)).inverse ∘L
      ((fderiv ℝ f u0).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℂ))) Estar :=
  cdf.hasStrictFDerivAt_implicitFunction one_ne_zero inv_hyp

lemma D1_val : (fderiv ℝ f u0) (((0 : ℝ), (1 : ℝ)), (0 : ℂ)) = -(1 + I) := by
  have hf : HasFDerivAt f (fderiv ℝ f u0) u0 :=
    (f_contDiff.differentiable one_ne_zero u0).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => (((1 : ℝ), t), I) : ℝ → (ℝ × ℝ) × ℂ)
      (((0 : ℝ), (1 : ℝ)), (0 : ℂ)) 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 I)
  have h1 := hf.comp_hasDerivAt (0 : ℝ) (by simpa [u0, Estar] using hc)
  have h2 : HasDerivAt (fun t : ℝ => f (((1 : ℝ), t), I)) (-(1 + I)) 0 := by
    have e : (fun t : ℝ => f (((1 : ℝ), t), I)) = fun t : ℝ => -((t : ℂ) * (1 + I)) := by
      funext t; simp only [f]; push_cast; ring_nf; simp [I_sq]; ring
    rw [e]
    have := ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const (1 + I)).neg
    convert this using 1 <;> first | (funext t; simp) | simp
  exact h1.unique h2

lemma lam_circle : HasDerivAt (fun θ : ℝ => lam (Real.cos θ, Real.sin θ)) (-I / 2) 0 := by
  have hc : HasDerivAt (fun θ : ℝ => (Real.cos θ, Real.sin θ)) ((0 : ℝ), (1 : ℝ)) 0 := by
    have := (Real.hasDerivAt_cos 0).prodMk (Real.hasDerivAt_sin 0)
    simpa using this
  have hl : HasFDerivAt (𝕜 := ℝ) lam
      (-((fderiv ℝ f u0).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℂ)).inverse ∘L
      ((fderiv ℝ f u0).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℂ)))
      ((fun θ : ℝ => (Real.cos θ, Real.sin θ)) 0) := by
    simpa [Estar] using lam_strict.hasFDerivAt
  have h : HasDerivAt (fun θ : ℝ => lam (Real.cos θ, Real.sin θ)) _ 0 :=
    hl.comp_hasDerivAt (0 : ℝ) hc
  convert h using 1
  rw [fderiv_inr, ← eqv_coe, ContinuousLinearMap.inverse_equiv]
  simp only [neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearEquiv.coe_coe]
  rw [show (((0 : ℝ), (1 : ℝ)), (0 : ℂ)) = (((0 : ℝ), (1 : ℝ)), (0 : ℂ)) from rfl, D1_val]
  simp [eqv, ContinuousLinearEquiv.unitsEquivAut_apply_symm, c0]
  have e : (-2 + 2 * I)⁻¹ = (-1 - I) / 4 := by
    apply inv_eq_of_mul_eq_one_right
    ring_nf; simp [I_sq]; ring
  rw [e]; ring_nf; simp [I_sq]

/-! ## Eigenvectors and the vector field -/

/-- `q = λ + 1 - e₂` -/
noncomputable def qq (E : ℝ × ℝ) (l : ℂ) : ℂ := l + 1 - (E.2 : ℂ)
/-- unnormalised right eigenvector `x̃ = (q, λq, e₂)` -/
noncomputable def xt (E : ℝ × ℝ) (l : ℂ) : Fin 3 → ℂ := ![qq E l, l * qq E l, (E.2 : ℂ)]
/-- `w̃ = conj(ỹ)`, where `ỹ` is an unnormalised left eigenvector: `w̃ = (λq, q, e₁+e₂-1)` -/
noncomputable def wt (E : ℝ × ℝ) (l : ℂ) : Fin 3 → ℂ :=
  ![l * qq E l, qq E l, (E.1 : ℂ) + (E.2 : ℂ) - 1]
/-- `C x̃` -/
noncomputable def Xc (E : ℝ × ℝ) (l : ℂ) : ℂ := qq E l + (E.2 : ℂ)
/-- `Bᵀ w̃` -/
noncomputable def Wc (E : ℝ × ℝ) (l : ℂ) : Fin 2 → ℂ :=
  ![qq E l, qq E l + (E.1 : ℂ) + (E.2 : ℂ) - 1]
/-- `s = w̃ᵀ x̃ = ỹ* x̃` -/
noncomputable def sc (E : ℝ × ℝ) (l : ℂ) : ℂ :=
  2 * l * qq E l ^ 2 + ((E.1 : ℂ) + (E.2 : ℂ) - 1) * (E.2 : ℂ)
/-- numerators of `Re (u v*)`: `N j = Re (conj (W_j X) s)` -/
noncomputable def Nn (E : ℝ × ℝ) (l : ℂ) (j : Fin 2) : ℝ :=
  (starRingEnd ℂ (Wc E l j * Xc E l) * sc E l).re
/-- tangential numerator `-e₂ N₁ + e₁ N₂` -/
noncomputable def Nt (E : ℝ × ℝ) (l : ℂ) : ℝ := -E.2 * Nn E l 0 + E.1 * Nn E l 1

lemma Nt_circle_deriv :
    HasDerivAt (fun θ : ℝ => Nt (Real.cos θ, Real.sin θ) (lam (Real.cos θ, Real.sin θ))) (-8) 0 := by
  set L : ℝ → ℂ := fun θ => lam (Real.cos θ, Real.sin θ) with hL
  have hL' : HasDerivAt L (-I / 2) 0 := lam_circle
  have hL0 : L 0 = I := by simp [hL, lam_Estar.symm, Estar]
  have hc : HasDerivAt (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ)) (((-Real.sin 0 : ℝ)) : ℂ) 0 :=
    (Real.hasDerivAt_cos 0).ofReal_comp
  have hs : HasDerivAt (fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ)) (((Real.cos 0 : ℝ)) : ℂ) 0 :=
    (Real.hasDerivAt_sin 0).ofReal_comp
  have hQ := (hL'.add_const 1).sub hs
  have hX := hQ.add hs
  have hW0 := hQ
  have hW1 := ((hQ.add hc).add hs).sub_const 1
  have hS := ((hL'.const_mul 2).mul (hQ.pow 2)).add (((hc.add hs).sub_const 1).mul hs)
  have hN1 := reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (((hW0.mul hX).star).mul hS)
  have hN2 := reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (((hW1.mul hX).star).mul hS)
  have hNt := ((Real.hasDerivAt_sin 0).neg.mul hN1).add ((Real.hasDerivAt_cos 0).mul hN2)
  convert hNt using 1
  · funext θ; rfl
  · have e : (I + 1) ^ 2 = 2 * I := by linear_combination I_sq
    simp [hL0, e]; norm_num

/-! ## The matrices of the example and the eigentriple -/

def Am : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -2, 0, -1; 0, 0, -1]
def Bm : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 1, 1; 0, 1]
def Cm : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 1]
/-- `E` as a real `2 × 1` matrix -/
def Em (E : ℝ × ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![E.1; E.2]
/-- `M(εE) = A + B (εE) C` with `ε = 1`, `D = 0` -/
def Mm (E : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Am + Bm * Em E * Cm
noncomputable def Mc (E : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ := (Mm E).map (fun r : ℝ => (r : ℂ))

lemma Mc_eq (E : ℝ × ℝ) : Mc E = !![0, 1, 0;
    (E.1 : ℂ) + E.2 - 2, 0, (E.1 : ℂ) + E.2 - 1;
    (E.2 : ℂ), 0, (E.2 : ℂ) - 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mc, Mm, Am, Bm, Cm, Em] <;> ring

lemma det_eq (E : ℝ × ℝ) (l : ℂ) : (l • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Mc E).det = f (E, l) := by
  rw [Mc_eq, Matrix.det_fin_three]
  simp [f]
  ring

lemma right_eig (E : ℝ × ℝ) (l : ℂ) (h : f (E, l) = 0) : Matrix.mulVec (Mc E) (xt E l) = l • xt E l := by
  simp only [f] at h
  rw [Mc_eq]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, xt, qq] <;> first | ring1 | linear_combination h | linear_combination (-1 : ℂ) * h | linear_combination l * h

/-- unnormalised left eigenvector `ỹ = conj w̃` -/
noncomputable def yt (E : ℝ × ℝ) (l : ℂ) : Fin 3 → ℂ := fun i => starRingEnd ℂ (wt E l i)

lemma left_eig (E : ℝ × ℝ) (l : ℂ) (h : f (E, l) = 0) :
    Matrix.vecMul (star (yt E l)) (Mc E) = l • star (yt E l) := by
  have hs : star (yt E l) = wt E l := by
    funext i; simp [yt]
  rw [hs]
  simp only [f] at h
  rw [Mc_eq]
  ext i; fin_cases i <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, wt, qq] <;> first | ring1 | linear_combination h | linear_combination (-1 : ℂ) * h | linear_combination l * h

/-! ## Normalised (RP-compatible) eigentriple and the ODE (21) -/

/-- Euclidean norm on `ℂ³` -/
noncomputable def vnorm (v : Fin 3 → ℂ) : ℝ := Real.sqrt (∑ i, Complex.normSq (v i))

noncomputable def den (E : ℝ × ℝ) : ℝ :=
  ‖sc E (lam E)‖ * vnorm (xt E (lam E)) * vnorm (wt E (lam E))

/-- normalised right eigenvector -/
noncomputable def xN (E : ℝ × ℝ) : Fin 3 → ℂ :=
  ((vnorm (xt E (lam E)))⁻¹ : ℂ) • xt E (lam E)
/-- normalised left eigenvector, with `y* x > 0` -/
noncomputable def yN (E : ℝ × ℝ) : Fin 3 → ℂ :=
  (sc E (lam E) / ((‖sc E (lam E)‖ * vnorm (wt E (lam E)) : ℝ) : ℂ)) • yt E (lam E)

noncomputable def Bc : Matrix (Fin 3) (Fin 2) ℂ := Bm.map (fun r : ℝ => (r : ℂ))
noncomputable def Cc : Matrix (Fin 1) (Fin 3) ℂ := Cm.map (fun r : ℝ => (r : ℂ))

/-- `u = Bᵀ y` -/
noncomputable def uvec (E : ℝ × ℝ) : Fin 2 → ℂ := Matrix.mulVec Bc.transpose (yN E)
/-- `v = C x` -/
noncomputable def vvec (E : ℝ × ℝ) : Fin 1 → ℂ := Matrix.mulVec Cc (xN E)
/-- `Re (u v*)`, a real `2 × 1` matrix, written as a pair -/
noncomputable def G (E : ℝ × ℝ) : ℝ × ℝ :=
  ((uvec E 0 * starRingEnd ℂ (vvec E 0)).re, (uvec E 1 * starRingEnd ℂ (vvec E 0)).re)
/-- right-hand side of the ODE (21): `Re(uv*) - ⟨E, Re(uv*)⟩ E` -/
noncomputable def V (E : ℝ × ℝ) : ℝ × ℝ :=
  let g := G E
  let ip := E.1 * g.1 + E.2 * g.2
  (g.1 - ip * E.1, g.2 - ip * E.2)

lemma G_eq (E : ℝ × ℝ) :
    G E = (Nn E (lam E) 0 / den E, Nn E (lam E) 1 / den E) := by
  have key : ∀ j : Fin 2, uvec E j * starRingEnd ℂ (vvec E 0) =
      ((den E)⁻¹ : ℂ) * (starRingEnd ℂ (Wc E (lam E) j * Xc E (lam E)) * sc E (lam E)) := by
    intro j
    simp only [uvec, vvec, yN, xN, den, yt, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Bc, Cc, Bm, Cm]
    fin_cases j <;> simp [Wc, Xc, yt, wt, xt, map_mul, map_add, map_sub] <;> ring
  ext
  · show (uvec E 0 * starRingEnd ℂ (vvec E 0)).re = _
    rw [key 0, ← Complex.ofReal_inv, Complex.re_ofReal_mul]; simp [Nn, div_eq_inv_mul]
  · show (uvec E 1 * starRingEnd ℂ (vvec E 0)).re = _
    rw [key 1, ← Complex.ofReal_inv, Complex.re_ofReal_mul]; simp [Nn, div_eq_inv_mul]

/-- on the unit circle, the second component of the vector field is `e₁ · N_t / den` -/
lemma V2_eq (E : ℝ × ℝ) (hE : E.1 ^ 2 + E.2 ^ 2 = 1) :
    (V E).2 = E.1 * (Nt E (lam E) / den E) := by
  simp only [V, G_eq, Nt]
  have : E.2 ^ 2 = 1 - E.1 ^ 2 := by linarith
  field_simp
  ring_nf
  rw [this]; ring

/-! ## Values at `E*` and local bounds -/

lemma lam_cont : ContinuousAt lam Estar := lam_strict.hasFDerivAt.continuousAt

lemma vnorm_cont : Continuous vnorm := by
  unfold vnorm; fun_prop

noncomputable def dfun (v : (ℝ × ℝ) × ℂ) : ℝ :=
  ‖sc v.1 v.2‖ * vnorm (xt v.1 v.2) * vnorm (wt v.1 v.2)

lemma xt_cont : Continuous (fun v : (ℝ × ℝ) × ℂ => xt v.1 v.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [xt, qq] <;> fun_prop

lemma wt_cont : Continuous (fun v : (ℝ × ℝ) × ℂ => wt v.1 v.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [wt, qq] <;> fun_prop

lemma dfun_cont : Continuous dfun := by
  have hsc : Continuous (fun v : (ℝ × ℝ) × ℂ => ‖sc v.1 v.2‖) := by
    unfold sc qq; fun_prop
  exact (hsc.mul (vnorm_cont.comp xt_cont)).mul (vnorm_cont.comp wt_cont)

lemma den_cont : ContinuousAt den Estar := by
  have h1 : ContinuousAt (fun E : ℝ × ℝ => (E, lam E)) Estar := continuousAt_id.prodMk lam_cont
  have e : den = dfun ∘ (fun E : ℝ × ℝ => (E, lam E)) := by funext E; rfl
  rw [e]
  exact ContinuousAt.comp (f := fun E : ℝ × ℝ => (E, lam E)) dfun_cont.continuousAt h1

lemma den_Estar : den Estar = 16 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hl : lam (1, 0) = I := lam_Estar
  have h2 : ‖I + 1‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
  simp [den, hl, sc, qq, xt, wt, vnorm, Estar, Fin.sum_univ_succ, Complex.normSq_apply]
  norm_num [h4]
  rw [h2]; norm_num

lemma circle_bound : ∃ δ > 0, ∀ θ : ℝ, |θ| < δ →
    |Nt (Real.cos θ, Real.sin θ) (lam (Real.cos θ, Real.sin θ)) + 8 * θ| ≤ 4 * |θ| := by
  have h := Nt_circle_deriv
  rw [hasDerivAt_iff_isLittleO] at h
  have h0 : Nt (Real.cos 0, Real.sin 0) (lam (Real.cos 0, Real.sin 0)) = 0 := by
    have hl : lam (1, 0) = I := lam_Estar
    simp [Nt, Nn, hl, Wc, Xc, sc, qq]
    have e : (I + 1) ^ 2 = 2 * I := by linear_combination I_sq
    rw [e]; simp
  have := h.def (show (0:ℝ) < 4 by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨δ, hδ, fun θ hθ => ?_⟩
  have := hball (show dist θ 0 < δ by simpa [Real.dist_eq] using hθ)
  simp only [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at this
  have e : Nt (Real.cos θ, Real.sin θ) (lam (Real.cos θ, Real.sin θ)) + 8 * θ =
      Nt (Real.cos θ, Real.sin θ) (lam (Real.cos θ, Real.sin θ)) - θ * (-8) := by ring
  rw [e]; exact this

/-- on the unit circle with `e₁ > 0`, `E = (cos θ, sin θ)` with `θ = arcsin e₂` -/
lemma circle_param (E : ℝ × ℝ) (h1 : E.1 ^ 2 + E.2 ^ 2 = 1) (hp : 0 < E.1) :
    (Real.cos (Real.arcsin E.2), Real.sin (Real.arcsin E.2)) = E := by
  have hb : -1 ≤ E.2 ∧ E.2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg E.1, sq_nonneg (E.2 + 1), sq_nonneg (E.2 - 1)]
  ext
  · simp only
    rw [Real.cos_arcsin]
    rw [show 1 - E.2 ^ 2 = E.1 ^ 2 by linarith, Real.sqrt_sq hp.le]
  · simp only; rw [Real.sin_arcsin hb.1 hb.2]

lemma abs_arcsin_le (x : ℝ) (hx : |x| ≤ 1) : |Real.arcsin x| ≤ 2 * |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Real.arcsin y ≤ 2 * y := by
    intro y h0 h1
    have ha0 : 0 ≤ Real.arcsin y := Real.arcsin_nonneg.2 h0
    have ha1 : Real.arcsin y ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two y
    have hs := Real.mul_le_sin ha0 ha1
    rw [Real.sin_arcsin (by linarith) h1] at hs
    have hpi : (2:ℝ) / Real.pi * Real.arcsin y ≥ Real.arcsin y / 2 := by
      have : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
      have hp : 0 < Real.pi := Real.pi_pos
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hp]; nlinarith
    linarith
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.arcsin_nonneg.2 h)]
    exact key x h (by rw [abs_of_nonneg h] at hx; exact hx)
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.arcsin_nonpos.2 h), ← Real.arcsin_neg]
    have := key (-x) (by linarith) (by rw [abs_of_nonpos h] at hx; linarith); linarith

lemma region : ∃ ρ > 0, ρ ≤ 1 / 2 ∧ ∀ E : ℝ × ℝ, E.1 ^ 2 + E.2 ^ 2 = 1 → 0 < E.1 → |E.2| < ρ →
    (V E).2 * E.2 ≤ -(E.2 ^ 2 / 8) ∧ -(3 * E.2 ^ 2) ≤ (V E).2 * E.2 ∧ dist E Estar < ρ := by
  obtain ⟨δ, hδ, hb⟩ := circle_bound
  obtain ⟨η, hη, hd⟩ := Metric.eventually_nhds_iff.1
    (den_cont.eventually (by rw [den_Estar]; exact Metric.ball_mem_nhds (16:ℝ) (show (0:ℝ) < 8 by norm_num)))
  refine ⟨min (1/2) (min (δ/4) (η/2)), by positivity, min_le_left _ _, ?_⟩
  intro E h1 hp hρ
  have hρ1 : |E.2| < 1/2 := lt_of_lt_of_le hρ (min_le_left _ _)
  have hρδ : |E.2| < δ/4 := lt_of_lt_of_le hρ ((min_le_right _ _).trans (min_le_left _ _))
  have hρη : |E.2| < η/2 := lt_of_lt_of_le hρ ((min_le_right _ _).trans (min_le_right _ _))
  have he2sq : E.2 ^ 2 = |E.2| ^ 2 := (sq_abs _).symm
  have he1le : E.1 ≤ 1 := by nlinarith [sq_nonneg E.2]
  have he1ge : 1 - E.2 ^ 2 ≤ E.1 := by nlinarith
  have habs2 : |E.2| ^ 2 ≤ |E.2| := by nlinarith [abs_nonneg E.2]
  have hdist : dist E Estar < min (1/2) (min (δ/4) (η/2)) := by
    rw [Prod.dist_eq, max_lt_iff]; simp only [Estar, Real.dist_eq]
    constructor
    · rw [abs_of_nonpos (by linarith)]; nlinarith [abs_nonneg E.2]
    · simpa using hρ
  refine ⟨?_, ?_, hdist⟩ <;>
  · set θ := Real.arcsin E.2 with hθ
    have hθb : |θ| ≤ 2 * |E.2| := abs_arcsin_le _ (by linarith)
    have hθδ : |θ| < δ := by linarith
    have hpar := circle_param E h1 hp
    have hN := hb θ hθδ
    rw [hpar] at hN
    have hsinθ : Real.sin θ = E.2 := by
      have := congrArg Prod.snd hpar; simpa using this
    have hθge : |E.2| ≤ |θ| := by rw [← hsinθ]; exact Real.abs_sin_le_abs
    have hsign : E.2 * θ = |E.2| * |θ| := by
      rcases le_total 0 E.2 with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.arcsin_nonneg.2 h)]
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.arcsin_nonpos.2 h)]; ring
    have hden := hd (show dist E Estar < η by
      have := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)); linarith)
    rw [Real.dist_eq] at hden
    have hd8 : 8 < den E := by linarith [(abs_lt.1 hden).1]
    have hd24 : den E < 24 := by linarith [(abs_lt.1 hden).2]
    rw [V2_eq E h1]
    generalize hNdef : Nt E (lam E) = N at *
    generalize hDdef : den E = D at *
    have hN1 : E.2 * N ≤ -4 * E.2 ^ 2 := by
      have hr := abs_le.1 hN
      have h2 : E.2 * (N + 8 * θ) ≤ |E.2| * (4 * |θ|) := by
        calc E.2 * (N + 8 * θ) ≤ |E.2 * (N + 8 * θ)| := le_abs_self _
          _ = |E.2| * |N + 8 * θ| := abs_mul _ _
          _ ≤ |E.2| * (4 * |θ|) := mul_le_mul_of_nonneg_left hN (abs_nonneg _)
      have p1 : |E.2| * |E.2| ≤ |E.2| * |θ| := mul_le_mul_of_nonneg_left hθge (abs_nonneg _)
      have p2 : E.2 ^ 2 = |E.2| * |E.2| := by rw [he2sq]; ring
      linarith
    have hN2 : -24 * E.2 ^ 2 ≤ E.2 * N := by
      have h2 : -(|E.2| * (4 * |θ|)) ≤ E.2 * (N + 8 * θ) := by
        have : |E.2 * (N + 8 * θ)| ≤ |E.2| * (4 * |θ|) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hN (abs_nonneg _)
        linarith [neg_abs_le (E.2 * (N + 8 * θ))]
      have p1 : |E.2| * |θ| ≤ |E.2| * (2 * |E.2|) := mul_le_mul_of_nonneg_left hθb (abs_nonneg _)
      have p2 : E.2 ^ 2 = |E.2| * |E.2| := by rw [he2sq]; ring
      linarith
    have hdpos : 0 < D := by linarith
    have e : E.1 * (N / D) * E.2 = E.1 * (E.2 * N) / D := by ring
    rw [e]
    have he34 : 3 / 4 ≤ E.1 := by
      have : E.2 ^ 2 < 1 / 4 := by
        rw [he2sq]; have := abs_nonneg E.2; nlinarith
      linarith
    have hsq : 0 ≤ E.2 ^ 2 := sq_nonneg _
    have k1 := mul_le_mul_of_nonneg_left hN1 hp.le
    have k2 := mul_le_mul_of_nonneg_left hN2 hp.le
    have k3 := mul_nonneg (sub_nonneg.2 he34) hsq
    have k4 := mul_nonneg (sub_nonneg.2 hd24.le) hsq
    have k5 := mul_nonneg (sub_nonneg.2 hd8.le) hsq
    have k6 := mul_nonneg (sub_nonneg.2 he1le) hsq
    clear hb hd hN hθb hθge hsign hpar hsinθ hdist hρ hρδ hρη hNdef hDdef
    first
    | (rw [div_le_iff₀ hdpos]; nlinarith)
    | (rw [le_div_iff₀ hdpos]; nlinarith)

/-! ## Dynamics on the circle -/

lemma right_nonpos {h : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt h d x) (hx : h x ≤ 0)
    (hneg : h x = 0 → d < 0) : ∀ᶠ y in 𝓝[>] x, h y ≤ 0 := by
  rcases hx.lt_or_eq with hlt | heq
  · exact nhdsWithin_le_nhds ((hd.continuousAt.eventually (gt_mem_nhds hlt)).mono fun y hy => hy.le)
  · have hs := (hasDerivAt_iff_tendsto_slope.1 hd)
    have h1 : ∀ᶠ y in 𝓝[≠] x, slope h x y < 0 := hs.eventually (gt_mem_nhds (hneg heq))
    have h2 : ∀ᶠ y in 𝓝[>] x, slope h x y < 0 :=
      nhdsWithin_mono _ (fun y (hy : y ∈ Set.Ioi x) => (ne_of_gt hy : y ≠ x)) h1
    filter_upwards [h2, self_mem_nhdsWithin] with y hy hyx
    rw [slope_def_field, heq] at hy
    have : 0 < y - x := sub_pos.2 hyx
    rcases div_neg_iff.1 hy with ⟨_, h'⟩ | ⟨h', _⟩
    · linarith
    · linarith

lemma snd_deriv {E : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ} (h : HasDerivAt E w t) :
    HasDerivAt (fun s => (E s).2) w.2 t := by
  have := (hasFDerivAt_snd (𝕜 := ℝ) (p := E t)).comp_hasDerivAt t h
  exact this

lemma fst_cont {E : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ} (h : HasDerivAt E w t) :
    ContinuousAt (fun s => (E s).1) t :=
  continuous_fst.continuousAt.comp h.continuousAt

lemma flow_generic (W : ℝ × ℝ → ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hreg : ∀ E : ℝ × ℝ, E.1 ^ 2 + E.2 ^ 2 = 1 → 0 < E.1 → |E.2| < ρ →
      (W E).2 * E.2 ≤ -(E.2 ^ 2 / 8) ∧ -(3 * E.2 ^ 2) ≤ (W E).2 * E.2)
    (E : ℝ → ℝ × ℝ) (hD : ∀ t ≥ 0, HasDerivAt E (W (E t)) t)
    (hS : ∀ t ≥ 0, (E t).1 ^ 2 + (E t).2 ^ 2 = 1) (h1 : 0 < (E 0).1) (h2 : |(E 0).2| < ρ / 2)
    (h3 : (E 0).2 ≠ 0) :
    ∀ t ≥ 0, 1 / 2 ≤ (E t).1 ∧ (E 0).2 ^ 2 * Real.exp (-7 * t) ≤ (E t).2 ^ 2 ∧
      (E t).2 ^ 2 ≤ (E 0).2 ^ 2 * Real.exp (-(t / 8)) := by
  set z0 := (E 0).2 ^ 2 with hz0
  have hz0p : 0 < z0 := by rw [hz0]; positivity
  have hz0s : z0 < ρ ^ 2 / 4 := by
    rw [hz0, ← sq_abs]; have := abs_nonneg (E 0).2; nlinarith
  have hz0s' : z0 < 1 / 16 := by nlinarith
  intro T hT
  let s : Set ℝ := {t | 1 / 2 ≤ (E t).1 ∧ z0 * Real.exp (-7 * t) ≤ (E t).2 ^ 2 ∧
      (E t).2 ^ 2 ≤ z0 * Real.exp (-(t / 8))}
  have hcont : ContinuousOn E (Set.Icc 0 T) := fun t ht => (hD t ht.1).continuousAt.continuousWithinAt
  have hclosed : IsClosed (s ∩ Set.Icc 0 T) := by
    have c1 : ContinuousOn (fun t => (E t).1) (Set.Icc 0 T) := continuous_fst.comp_continuousOn hcont
    have c2 : ContinuousOn (fun t => (E t).2) (Set.Icc 0 T) := continuous_snd.comp_continuousOn hcont
    have e7 : ContinuousOn (fun t : ℝ => z0 * Real.exp (-7 * t)) (Set.Icc 0 T) := by fun_prop
    have e8 : ContinuousOn (fun t : ℝ => z0 * Real.exp (-(t / 8))) (Set.Icc 0 T) := by fun_prop
    have A := c1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (1/2:ℝ)))
    have B := (c2.pow 2).sub e7 |>.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0:ℝ)))
    have C := e8.sub (c2.pow 2) |>.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0:ℝ)))
    convert (A.inter B).inter C using 1
    ext t; simp only [s, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Pi.sub_apply, Pi.pow_apply, sub_nonneg]
    constructor
    · rintro ⟨⟨a, b, c⟩, ht⟩; exact ⟨⟨⟨ht, a⟩, ht, b⟩, ht, c⟩
    · rintro ⟨⟨⟨ht, a⟩, _, b⟩, _, c⟩; exact ⟨⟨a, b, c⟩, ht⟩
  have h0s : (0:ℝ) ∈ s := by
    refine ⟨?_, by simp [hz0], by simp [hz0]⟩
    have := hS 0 le_rfl
    nlinarith
  have hsub := hclosed.Icc_subset_of_forall_mem_nhdsWithin h0s ?_
  · exact hsub ⟨hT, le_rfl⟩
  rintro x ⟨⟨hx1, hx2, hx3⟩, hx0, hxT⟩
  have hxS := hS x hx0
  have hDx := hD x hx0
  have hE2 := snd_deriv hDx
  have hpos1 : 0 < Real.exp (-7 * x) := Real.exp_pos _
  have hpos8 : 0 < Real.exp (-(x / 8)) := Real.exp_pos _
  have hle7 : Real.exp (-7 * x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hle8 : Real.exp (-(x / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hsq : (E x).2 ^ 2 ≤ z0 := by nlinarith
  have habs : |(E x).2| < ρ := by
    have : |(E x).2| ^ 2 < ρ ^ 2 := by rw [sq_abs]; nlinarith
    exact abs_lt_of_sq_lt_sq' (by rw [sq_abs] at this; nlinarith [sq_abs (E x).2]) hρ.le |>.2 |>
      fun h => by nlinarith [abs_nonneg (E x).2, sq_abs (E x).2]
  have hreg' := hreg (E x) hxS (by linarith) habs
  -- first component
  have ev1 : ∀ᶠ y in 𝓝[>] x, 1 / 2 ≤ (E y).1 := by
    have : 1 / 2 < (E x).1 := by nlinarith
    exact nhdsWithin_le_nhds (((fst_cont hDx).eventually (lt_mem_nhds this)).mono fun y hy => hy.le)
  -- lower bound
  have ev2 : ∀ᶠ y in 𝓝[>] x, z0 * Real.exp (-7 * y) - (E y).2 ^ 2 ≤ 0 := by
    have hd : HasDerivAt (fun y => z0 * Real.exp (-7 * y) - (E y).2 ^ 2)
        (z0 * (Real.exp (-7 * x) * (-7)) - 2 * (E x).2 * (W (E x)).2) x := by
      have a := (((hasDerivAt_id x).const_mul (-7)).exp).const_mul z0
      have b := hE2.pow 2
      convert a.sub b using 1
      · funext y; simp
      · simp
    refine right_nonpos hd (by linarith) fun h0 => ?_
    have : z0 * Real.exp (-7 * x) = (E x).2 ^ 2 := by linarith
    have hp : 0 < (E x).2 ^ 2 := by rw [← this]; positivity
    nlinarith [hreg'.2]
  have ev3 : ∀ᶠ y in 𝓝[>] x, (E y).2 ^ 2 - z0 * Real.exp (-(y / 8)) ≤ 0 := by
    have hd : HasDerivAt (fun y => (E y).2 ^ 2 - z0 * Real.exp (-(y / 8)))
        (2 * (E x).2 * (W (E x)).2 - z0 * (Real.exp (-(x / 8)) * (-(1 / 8)))) x := by
      have a := ((((hasDerivAt_id x).div_const 8).neg).exp).const_mul z0
      have b := hE2.pow 2
      convert b.sub a using 1
      · funext y; simp
      · simp
    refine right_nonpos hd (by linarith) fun h0 => ?_
    have : z0 * Real.exp (-(x / 8)) = (E x).2 ^ 2 := by linarith
    have hp : 0 < (E x).2 ^ 2 := by rw [← this]; positivity
    nlinarith [hreg'.1]
  filter_upwards [ev1, ev2, ev3] with y a b c
  exact ⟨a, by linarith, by linarith⟩

/-! ## The eigenvalue `lam E` is simple and the unique rightmost one in the closed upper half plane -/

/-- `∂f/∂λ`. -/
noncomputable def fl (E : ℝ × ℝ) (l : ℂ) : ℂ :=
  2 * l * (l + 1) + (l ^ 2 + 2) - ((E.1 : ℂ) + (E.2 : ℂ)) - 2 * (E.2 : ℂ) * l

lemma fl_deriv (E : ℝ × ℝ) (l : ℂ) : HasDerivAt (fun m => f (E, m)) (fl E l) l := by
  have h := ((((hasDerivAt_id l).pow 2).add_const 2).mul ((hasDerivAt_id l).add_const 1)).sub
    (((hasDerivAt_id l).add_const 1).const_mul ((E.1 : ℂ) + (E.2 : ℂ))) |>.sub
    ((((hasDerivAt_id l).pow 2).add_const 1).const_mul (E.2 : ℂ))
  convert h using 1
  · funext m; simp [f]
  · simp [fl]; ring

lemma fl_cont : ContinuousAt (fun E => fl E (lam E)) Estar := by
  have hl := lam_cont
  unfold fl
  have a : ContinuousAt (fun E : ℝ × ℝ => (E.1 : ℂ)) Estar := by fun_prop
  have b : ContinuousAt (fun E : ℝ × ℝ => (E.2 : ℂ)) Estar := by fun_prop
  exact ((((continuousAt_const.mul hl).mul (hl.add continuousAt_const)).add
    ((hl.pow 2).add continuousAt_const)).sub (a.add b)).sub ((continuousAt_const.mul b).mul hl)

lemma fl_Estar : fl Estar (lam Estar) ≠ 0 := by
  rw [lam_Estar]
  have : fl Estar I = c0 := by
    simp [fl, Estar, c0]; ring_nf; rw [I_sq]; ring
  rw [this]; exact c0_ne

lemma spectral : ∃ η > 0, ∀ E : ℝ × ℝ, dist E Estar < η →
    f (E, lam E) = 0 ∧ 0 < (lam E).im ∧ fl E (lam E) ≠ 0 ∧
    ∀ μ : ℂ, f (E, μ) = 0 → 0 ≤ μ.im → μ ≠ lam E → μ.re < (lam E).re := by
  obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff.1 lam_unique
  set r := min (ε / 2) (1 / 4) with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr4 : r ≤ 1 / 4 := min_le_right _ _
  have hB : ∀ᶠ E in 𝓝 Estar, dist (lam E) I < r := by
    have := lam_cont.eventually (Metric.ball_mem_nhds (lam Estar) hr0)
    rw [lam_Estar] at this; exact this
  have hC : ∀ᶠ E in 𝓝 Estar, fl E (lam E) ≠ 0 := fl_cont.eventually_ne fl_Estar
  have hD1 : ∀ᶠ E : ℝ × ℝ in 𝓝 Estar, |E.1 + E.2 - 1| < r / 4 := by
    have hc : ContinuousAt (fun E : ℝ × ℝ => E.1 + E.2 - 1) Estar := by fun_prop
    have h0 : (fun E : ℝ × ℝ => E.1 + E.2 - 1) Estar = 0 := by simp [Estar]
    have := hc.eventually (Metric.ball_mem_nhds _ (show (0:ℝ) < r / 4 by positivity))
    rw [h0] at this
    exact this.mono fun E hE => by simpa [Real.dist_eq] using hE
  have hD2 : ∀ᶠ E : ℝ × ℝ in 𝓝 Estar, |E.2| < r / 4 := by
    have hc : ContinuousAt (fun E : ℝ × ℝ => E.2) Estar := by fun_prop
    have h0 : (fun E : ℝ × ℝ => E.2) Estar = 0 := by simp [Estar]
    have := hc.eventually (Metric.ball_mem_nhds _ (show (0:ℝ) < r / 4 by positivity))
    rw [h0] at this
    exact this.mono fun E hE => by simpa [Real.dist_eq] using hE
  have hball : ∀ᶠ E in 𝓝 Estar, dist E Estar < ε := Metric.ball_mem_nhds _ hε
  obtain ⟨η, hη, hall⟩ := Metric.eventually_nhds_iff.1
    (lam_root.and (hB.and (hC.and (hD1.and (hD2.and hball)))))
  refine ⟨η, hη, fun E hE => ?_⟩
  obtain ⟨hA, hB, hC, hD1, hD2, hEε⟩ := hall hE
  have hlI : ‖lam E - I‖ < r := by rwa [← dist_eq_norm]
  have hre : -(1/4) < (lam E).re := by
    have := abs_le.1 (Complex.abs_re_le_norm (lam E - I)); simp at this; linarith
  have him : 0 < (lam E).im := by
    have := abs_le.1 (Complex.abs_im_le_norm (lam E - I)); simp at this; linarith
  refine ⟨hA, him, hC, fun μ hμ hμim hne => ?_⟩
  have hfar : r ≤ ‖μ - I‖ := by
    by_contra hlt; push Not at hlt
    have hd : dist (E, μ) u0 < ε := by
      rw [Prod.dist_eq]; simp only [u0]
      refine max_lt hEε ?_
      rw [dist_eq_norm]; linarith
    exact hne ((hU hd).1 hμ).symm
  by_contra hge; push Not at hge
  have hP : 1 / 2 ≤ ‖μ + 1‖ := by
    have := Complex.re_le_norm (μ + 1); simp at this; linarith
  have hI : 1 ≤ ‖μ + I‖ := by
    have := Complex.im_le_norm (μ + I); simp at this; linarith
  have hQ : r ≤ ‖μ ^ 2 + 1‖ := by
    have : μ ^ 2 + 1 = (μ - I) * (μ + I) := by ring_nf; rw [I_sq]; ring
    rw [this, norm_mul]; nlinarith [norm_nonneg (μ - I)]
  have hsplit : (μ + 1) * (μ ^ 2 + 1) = ((E.1 : ℂ) + E.2 - 1) * (μ + 1) + (E.2 : ℂ) * (μ ^ 2 + 1) := by
    have := hμ; simp only [f] at this; linear_combination this
  have hn := congrArg (‖·‖) hsplit
  rw [norm_mul] at hn
  have htri := norm_add_le (((E.1 : ℂ) + E.2 - 1) * (μ + 1)) ((E.2 : ℂ) * (μ ^ 2 + 1))
  rw [norm_mul, norm_mul] at htri
  have ha : ‖((E.1 : ℂ) + E.2 - 1)‖ = |E.1 + E.2 - 1| := by
    rw [show ((E.1 : ℂ) + E.2 - 1) = ((E.1 + E.2 - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_real _ |>.trans (Real.norm_eq_abs _)
  have hb : ‖(E.2 : ℂ)‖ = |E.2| := Complex.norm_real _ |>.trans (Real.norm_eq_abs _)
  rw [ha, hb] at htri
  set P := ‖μ + 1‖
  set Q := ‖μ ^ 2 + 1‖
  have k1 : |E.1 + E.2 - 1| * P ≤ r / 4 * P := mul_le_mul_of_nonneg_right hD1.le (by linarith)
  have k2 : |E.2| * Q ≤ r / 4 * Q := mul_le_mul_of_nonneg_right hD2.le (by linarith)
  have k3 : r * P ≤ Q * P := mul_le_mul_of_nonneg_right hQ (by linarith)
  have k4 : Q / 2 ≤ P * Q := by nlinarith
  nlinarith

lemma G_Estar : G Estar = 0 := by
  rw [G_eq, lam_Estar, den_Estar]
  have h2 : (I + 1) ^ 2 = 2 * I := by linear_combination I_sq
  ext <;> simp [Nn, Wc, Xc, sc, qq, Estar, h2] <;> ring_nf <;> simp [I_sq]

lemma one_sub_le {E : ℝ × ℝ} (hS : E.1 ^ 2 + E.2 ^ 2 = 1) (h : 0 ≤ E.1) :
    |E.1 - 1| ≤ E.2 ^ 2 := by
  have h1 : E.1 ≤ 1 := by nlinarith
  rw [abs_of_nonpos (by linarith)]
  nlinarith

/-- **Main theorem.** For every start on the unit circle at a small nonzero angle from `E* = (1,0)`,
every solution of the ODE (21) on the circle stays in the region where `λ(E)` is a simple eigenvalue
and the unique rightmost eigenvalue of `M(E)` in the closed upper half plane, never reaches `E*`,
and converges to `E*`; and `Re(u v*) = 0` at `E*`, so `E*` is a static point. -/
theorem main : G Estar = 0 ∧ ∃ δ > 0, ∀ θ₀ : ℝ, 0 < |θ₀| → |θ₀| < δ →
    ∀ E : ℝ → ℝ × ℝ, E 0 = (Real.cos θ₀, Real.sin θ₀) →
    (∀ t ≥ 0, HasDerivAt E (V (E t)) t) → (∀ t ≥ 0, (E t).1 ^ 2 + (E t).2 ^ 2 = 1) →
    (∀ t ≥ 0, E t ≠ Estar ∧
      ((lam (E t)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Mc (E t)).det = 0 ∧ 0 < (lam (E t)).im ∧
      (∃ d ≠ 0, HasDerivAt (fun m : ℂ => (m • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Mc (E t)).det) d
        (lam (E t))) ∧
      ∀ μ : ℂ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Mc (E t)).det = 0 → 0 ≤ μ.im →
        μ ≠ lam (E t) → μ.re < (lam (E t)).re) ∧
    Tendsto E atTop (𝓝 Estar) := by
  refine ⟨G_Estar, ?_⟩
  obtain ⟨ρ, hρ, hρ1, hreg⟩ := region
  obtain ⟨η, hη, hsp⟩ := spectral
  refine ⟨min (ρ / 2) (min η (1 / 2)), by positivity, ?_⟩
  intro θ₀ hθ0 hθδ E hE0 hD hS
  have hθρ : |θ₀| < ρ / 2 := lt_of_lt_of_le hθδ (min_le_left _ _)
  have hθη : |θ₀| < η := lt_of_lt_of_le hθδ ((min_le_right _ _).trans (min_le_left _ _))
  have hθ1 : |θ₀| < 1 / 2 := lt_of_lt_of_le hθδ ((min_le_right _ _).trans (min_le_right _ _))
  have hpi := Real.pi_gt_three
  have hc : 0 < (E 0).1 := by
    rw [hE0]; apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [abs_lt.1 (hθ1.trans (by linarith : (1:ℝ)/2 < Real.pi / 2))]
  have hs : |(E 0).2| ≤ |θ₀| := by rw [hE0]; exact Real.abs_sin_le_abs
  have hs0 : (E 0).2 ≠ 0 := by
    rw [hE0]; intro h
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(abs_lt.1 hθ1).1])
      (by linarith [(abs_lt.1 hθ1).2])] at h
    simp [h] at hθ0
  have hfl := flow_generic V ρ hρ hρ1 (fun E h1 h2 h3 => ⟨(hreg E h1 h2 h3).1, (hreg E h1 h2 h3).2.1⟩)
    E hD hS hc (lt_of_le_of_lt hs hθρ) hs0
  have hz1 : (E 0).2 ^ 2 ≤ |θ₀| := by
    have : (E 0).2 ^ 2 = |(E 0).2| * |(E 0).2| := by rw [← sq_abs]; ring
    rw [this]; nlinarith [abs_nonneg (E 0).2]
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨hA, hB, hC⟩ := hfl t ht
    have hSt := hS t ht
    have hexp : 0 < Real.exp (-7 * t) := Real.exp_pos _
    have hexp8 : Real.exp (-(t / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hz : 0 < (E 0).2 ^ 2 := by positivity
    have h2pos : 0 < (E t).2 ^ 2 := lt_of_lt_of_le (by positivity) hB
    have h2le : (E t).2 ^ 2 < η := by nlinarith
    have hdist : dist (E t) Estar < η := by
      rw [Prod.dist_eq]
      simp only [Estar, Real.dist_eq, sub_zero]
      refine max_lt (lt_of_le_of_lt (one_sub_le hSt (by linarith)) h2le) ?_
      have e1 : (E t).2 ^ 2 ≤ (E 0).2 ^ 2 := by nlinarith
      have e2 : (E 0).2 ^ 2 ≤ θ₀ ^ 2 := by
        rw [← sq_abs (E 0).2, ← sq_abs θ₀]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      have e3 : θ₀ ^ 2 < η ^ 2 := by
        rw [← sq_abs θ₀]; exact pow_lt_pow_left₀ hθη (abs_nonneg _) (by norm_num)
      have h : |(E t).2| ^ 2 < η ^ 2 := by rw [sq_abs]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 hη.le h
    obtain ⟨s1, s2, s3, s4⟩ := hsp (E t) hdist
    refine ⟨?_, by rw [det_eq]; exact s1, s2, ⟨fl (E t) (lam (E t)), s3, ?_⟩, ?_⟩
    · intro h; rw [h] at h2pos; simp [Estar] at h2pos
    · have := fl_deriv (E t) (lam (E t))
      simpa only [det_eq] using this
    · intro μ hμ; rw [det_eq] at hμ; exact s4 μ hμ
  · -- convergence
    have h2 : Tendsto (fun t => (E t).2 ^ 2) atTop (𝓝 0) := by
      have hup : Tendsto (fun t : ℝ => (E 0).2 ^ 2 * Real.exp (-(t / 8))) atTop (𝓝 0) := by
        have : Tendsto (fun t : ℝ => Real.exp (-(t / 8))) atTop (𝓝 0) := by
          apply Real.tendsto_exp_atBot.comp
          apply tendsto_neg_atTop_atBot.comp
          exact tendsto_id.atTop_div_const (by norm_num)
        simpa using this.const_mul ((E 0).2 ^ 2)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      · exact Filter.Eventually.of_forall fun t => sq_nonneg _
      · filter_upwards [eventually_ge_atTop 0] with t ht using (hfl t ht).2.2
    have h2' : Tendsto (fun t => (E t).2) atTop (𝓝 0) := by
      have := h2.sqrt
      simp only [Real.sqrt_zero, Real.sqrt_sq_eq_abs] at this
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 this
    have h1 : Tendsto (fun t => (E t).1) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1:ℝ))).sub h2
      simp only [sub_zero] at this
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' this tendsto_const_nhds
      · filter_upwards [eventually_ge_atTop 0] with t ht
        have := one_sub_le (hS t ht) (by linarith [(hfl t ht).1])
        linarith [(abs_le.1 this).1]
      · filter_upwards [eventually_ge_atTop 0] with t ht
        nlinarith [hS t ht, (hfl t ht).1]
    have := h1.prodMk_nhds h2'
    simpa [Estar] using this

/-! ## Local existence (Picard–Lindelöf): `V` is `C¹` near `E*` -/

lemma lam_cd : ContDiffAt ℝ 1 lam Estar :=
  cdf.contDiffAt_implicitFunction one_ne_zero inv_hyp

lemma normSq_cd : ContDiff ℝ 1 (fun z : ℂ => Complex.normSq z) := by
  have : (fun z : ℂ => Complex.normSq z) = fun z => ‖z‖ ^ 2 := by
    funext z; exact Complex.normSq_eq_norm_sq z
  rw [this]; exact contDiff_norm_sq ℝ

lemma conj_cd : ContDiff ℝ 1 (fun z : ℂ => starRingEnd ℂ z) := conjCLE.contDiff

lemma re_cd : ContDiff ℝ 1 (fun z : ℂ => z.re) := reCLM.contDiff

lemma den_parts_ne : ‖sc Estar (lam Estar)‖ ≠ 0 ∧ vnorm (xt Estar (lam Estar)) ≠ 0 ∧
    vnorm (wt Estar (lam Estar)) ≠ 0 := by
  have h := den_Estar
  unfold den at h
  have h' : ‖sc Estar (lam Estar)‖ * vnorm (xt Estar (lam Estar)) * vnorm (wt Estar (lam Estar)) ≠ 0 := by
    rw [h]; norm_num
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h'), right_ne_zero_of_mul (left_ne_zero_of_mul h'),
    right_ne_zero_of_mul h'⟩

lemma vnorm_cd (v : ℝ × ℝ → Fin 3 → ℂ) (hv : ∀ i, ContDiffAt ℝ 1 (fun E => v E i) Estar)
    (hne : vnorm (v Estar) ≠ 0) : ContDiffAt ℝ 1 (fun E => vnorm (v E)) Estar := by
  unfold vnorm
  refine ContDiffAt.sqrt ?_ (fun h => hne (by simp only [vnorm]; rw [h, Real.sqrt_zero]))
  simp only [Fin.sum_univ_three]
  have := fun i => normSq_cd.contDiffAt.comp Estar (hv i)
  exact ((this 0).add (this 1)).add (this 2)

lemma V_cd : ContDiffAt ℝ 1 V Estar := by
  obtain ⟨h1, h2, h3⟩ := den_parts_ne
  have hl := lam_cd
  have a : ContDiffAt ℝ 1 (fun E : ℝ × ℝ => (E.1 : ℂ)) Estar :=
    ofRealCLM.contDiff.contDiffAt.comp Estar contDiffAt_fst
  have b : ContDiffAt ℝ 1 (fun E : ℝ × ℝ => (E.2 : ℂ)) Estar :=
    ofRealCLM.contDiff.contDiffAt.comp Estar contDiffAt_snd
  have hq : ContDiffAt ℝ 1 (fun E => qq E (lam E)) Estar := by
    unfold qq; exact (hl.add contDiffAt_const).sub b
  have hs : ContDiffAt ℝ 1 (fun E => sc E (lam E)) Estar := by
    unfold sc; exact ((contDiffAt_const.mul hl).mul (hq.pow 2)).add (((a.add b).sub contDiffAt_const).mul b)
  have hX : ContDiffAt ℝ 1 (fun E => Xc E (lam E)) Estar := by unfold Xc; exact hq.add b
  have hW : ∀ j, ContDiffAt ℝ 1 (fun E => Wc E (lam E) j) Estar := by
    intro j; fin_cases j
    · simp [Wc]; exact (hl.add contDiffAt_const).sub b
    · simp [Wc]; exact ((hq.add a).add b).sub contDiffAt_const
  have hxt : ∀ i, ContDiffAt ℝ 1 (fun E => xt E (lam E) i) Estar := by
    intro i; fin_cases i <;> simp [xt]
    · exact hq
    · exact hl.mul hq
    · exact b
  have hwt : ∀ i, ContDiffAt ℝ 1 (fun E => wt E (lam E) i) Estar := by
    intro i; fin_cases i <;> simp [wt]
    · exact hl.mul hq
    · exact hq
    · exact (a.add b).sub contDiffAt_const
  have hN : ∀ j, ContDiffAt ℝ 1 (fun E => Nn E (lam E) j) Estar := by
    intro j; unfold Nn
    exact re_cd.contDiffAt.comp Estar ((conj_cd.contDiffAt.comp Estar ((hW j).mul hX)).mul hs)
  have hden : ContDiffAt ℝ 1 den Estar := by
    unfold den
    exact ((hs.norm ℝ (norm_ne_zero_iff.1 h1)).mul (vnorm_cd _ hxt h2)).mul (vnorm_cd _ hwt h3)
  have hd0 : den Estar ≠ 0 := by rw [den_Estar]; norm_num
  have hG1 : ContDiffAt ℝ 1 (fun E => (G E).1) Estar := by
    simp only [G_eq]; exact (hN 0).div hden hd0
  have hG2 : ContDiffAt ℝ 1 (fun E => (G E).2) Estar := by
    simp only [G_eq]; exact (hN 1).div hden hd0
  have e1 : ContDiffAt ℝ 1 (fun E : ℝ × ℝ => E.1) Estar := contDiffAt_fst
  have e2 : ContDiffAt ℝ 1 (fun E : ℝ × ℝ => E.2) Estar := contDiffAt_snd
  have hip := (e1.mul hG1).add (e2.mul hG2)
  exact (hG1.sub (hip.mul e1)).prodMk (hG2.sub (hip.mul e2))

/-- Local existence: near `E*` every initial point has a solution of (21) on a fixed time interval. -/
theorem local_existence : ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x ∈ Metric.closedBall Estar r,
    ∃ α : ℝ → ℝ × ℝ, α 0 = x ∧ ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt α (V (α t)) t := by
  obtain ⟨r, hr, ε, hε, H⟩ := V_cd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  refine ⟨r, hr, ε, hε, fun x hx => ?_⟩
  obtain ⟨α, h0, hα⟩ := H x hx
  exact ⟨α, h0, fun t ht => hα t (by simpa using ht)⟩

/-! ## The eigenvector normalisation is RP-compatible (Definition 3.2) -/

lemma vnorm_smul (c : ℂ) (v : Fin 3 → ℂ) : vnorm (c • v) = ‖c‖ * vnorm v := by
  simp only [vnorm, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]
  rw [Real.sqrt_mul (Complex.normSq_nonneg _), Complex.norm_def]

lemma vnorm_yt (E : ℝ × ℝ) (l : ℂ) : vnorm (yt E l) = vnorm (wt E l) := by
  simp [vnorm, yt, Complex.normSq_conj]

lemma dot_wx (E : ℝ × ℝ) (l : ℂ) : ∑ i, wt E l i * xt E l i = sc E l := by
  simp [Fin.sum_univ_three, wt, xt, sc]; ring

lemma rp_compatible : ∀ᶠ E in 𝓝 Estar,
    (Mc E).mulVec (xN E) = lam E • xN E ∧
    Matrix.vecMul (star (yN E)) (Mc E) = lam E • star (yN E) ∧
    vnorm (xN E) = 1 ∧ vnorm (yN E) = 1 ∧
    star (yN E) ⬝ᵥ xN E = ((‖sc E (lam E)‖ / (vnorm (wt E (lam E)) * vnorm (xt E (lam E))) : ℝ) : ℂ) ∧
    0 < ‖sc E (lam E)‖ / (vnorm (wt E (lam E)) * vnorm (xt E (lam E))) := by
  have hd : ∀ᶠ E in 𝓝 Estar, 0 < den E := by
    have := den_cont.eventually (lt_mem_nhds (show (0:ℝ) < den Estar by rw [den_Estar]; norm_num))
    exact this
  filter_upwards [lam_root, hd] with E hf hdE
  unfold den at hdE
  have hs : 0 < ‖sc E (lam E)‖ := by
    rcases (norm_nonneg (sc E (lam E))).lt_or_eq with h | h
    · exact h
    · rw [← h] at hdE; simp at hdE
  have hx : 0 < vnorm (xt E (lam E)) := by
    have h0 : (0:ℝ) ≤ vnorm (xt E (lam E)) := Real.sqrt_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hdE; simp at hdE
  have hw : 0 < vnorm (wt E (lam E)) := by
    have h0 : (0:ℝ) ≤ vnorm (wt E (lam E)) := Real.sqrt_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hdE; simp at hdE
  refine ⟨?_, ?_, ?_, ?_, ?_, by positivity⟩
  · simp only [xN, Matrix.mulVec_smul, right_eig E (lam E) hf, smul_comm (lam E)]
  · simp only [yN, star_smul]
    rw [Matrix.smul_vecMul, left_eig E (lam E) hf, smul_comm]
  · rw [xN, vnorm_smul]; simp [abs_of_pos hx, hx.ne']
  · rw [yN, vnorm_smul, vnorm_yt, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    field_simp
  · have key : star (yN E) ⬝ᵥ xN E = starRingEnd ℂ (sc E (lam E) /
        ((‖sc E (lam E)‖ * vnorm (wt E (lam E)) : ℝ) : ℂ)) * ((vnorm (xt E (lam E)))⁻¹ : ℂ) *
        ∑ i, wt E (lam E) i * xt E (lam E) i := by
      simp only [yN, xN, yt, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.star_def]; ring
    rw [key, dot_wx, map_div₀, Complex.conj_ofReal]
    have hc := Complex.conj_mul' (sc E (lam E))
    have hs' : ((‖sc E (lam E)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hw' : ((vnorm (wt E (lam E)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    have hx' : ((vnorm (xt E (lam E)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    push_cast
    field_simp
    exact hc

/-! ## Existence for all `t ≥ 0` on the circle, through the angle equation -/

/-- circle point at angle `θ` -/
noncomputable def cpt (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- angular speed: `θ' = gfun θ` -/
noncomputable def gfun (θ : ℝ) : ℝ := -Real.sin θ * (V (cpt θ)).1 + Real.cos θ * (V (cpt θ)).2

lemma V_tangent (θ : ℝ) : V (cpt θ) = (gfun θ * -Real.sin θ, gfun θ * Real.cos θ) := by
  have h := Real.cos_sq_add_sin_sq θ
  simp only [gfun, V, cpt]
  ext
  · simp only; linear_combination (-(G (Real.cos θ, Real.sin θ)).1) * h
  · simp only; linear_combination (-(G (Real.cos θ, Real.sin θ)).2) * h

lemma cpt_deriv (θ : ℝ → ℝ) (d t : ℝ) (h : HasDerivAt θ d t) :
    HasDerivAt (fun s => cpt (θ s)) (d * -Real.sin (θ t), d * Real.cos (θ t)) t := by
  have a := (Real.hasDerivAt_cos (θ t)).comp t h
  have b := (Real.hasDerivAt_sin (θ t)).comp t h
  have := a.prodMk b
  convert this using 1
  · funext x; simp [cpt]
  · ext <;> simp <;> ring

lemma gfun_cd : ContDiffAt ℝ 1 gfun 0 := by
  have hc : ContDiffAt ℝ 1 cpt 0 := by unfold cpt; fun_prop
  have h0 : cpt 0 = Estar := by simp [cpt, Estar]
  have hV : ContDiffAt ℝ 1 (fun θ => V (cpt θ)) 0 := by
    have := V_cd; rw [← h0] at this; exact this.comp 0 hc
  have h1 : ContDiffAt ℝ 1 (fun θ => (V (cpt θ)).1) 0 := contDiffAt_fst.comp 0 hV
  have h2 : ContDiffAt ℝ 1 (fun θ => (V (cpt θ)).2) 0 := contDiffAt_snd.comp 0 hV
  unfold gfun
  have s1 : ContDiffAt ℝ 1 Real.sin 0 := Real.contDiff_sin.contDiffAt
  have c1 : ContDiffAt ℝ 1 Real.cos 0 := Real.contDiff_cos.contDiffAt
  exact (s1.neg.mul h1).add (c1.mul h2)

/-- sign of the angular speed near `0` -/
lemma gfun_sign : ∃ c > 0, ∀ θ : ℝ, 0 < |θ| → |θ| < c → θ * gfun θ < 0 := by
  obtain ⟨ρ, hρ, hρ1, hreg⟩ := region
  refine ⟨ρ, hρ, fun θ h0 hθ => ?_⟩
  have hpi := Real.pi_gt_three
  have hθ1 : |θ| < 1 / 2 := by linarith
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hθ1).1],
    by linarith [(abs_lt.1 hθ1).2]⟩
  have hS : (cpt θ).1 ^ 2 + (cpt θ).2 ^ 2 = 1 := by simp [cpt, Real.cos_sq_add_sin_sq]
  have hsin : |Real.sin θ| < ρ := lt_of_le_of_lt Real.abs_sin_le_abs hθ
  have hr := (hreg (cpt θ) hS (by simpa [cpt] using hcos) (by simpa [cpt] using hsin)).1
  rw [V_tangent] at hr
  have hr' : gfun θ * Real.cos θ * Real.sin θ ≤ -(Real.sin θ ^ 2 / 8) := by simpa [cpt] using hr
  have hts : 0 < θ * Real.sin θ := by
    rcases lt_or_gt_of_ne (abs_pos.1 h0) with hn | hp
    · have : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hn (by linarith [(abs_lt.1 hθ1).1])
      nlinarith
    · have : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [(abs_lt.1 hθ1).2])
      nlinarith
  have hs2 : 0 < Real.sin θ ^ 2 := by
    have : Real.sin θ ≠ 0 := fun h => by rw [h] at hts; simp at hts
    positivity
  -- gfun * cos * sin ≤ -(sin²/8) < 0
  have k1 : gfun θ * Real.sin θ * Real.cos θ < 0 := by nlinarith [hr']
  have k2 : gfun θ * Real.sin θ < 0 := by
    by_contra hh; push Not at hh; nlinarith
  have k3 : (gfun θ * θ) * (θ * Real.sin θ) * Real.sin θ ^ 2 < 0 ∨ True := Or.inr trivial
  by_contra hh; push Not at hh
  have : 0 ≤ (θ * gfun θ) * (θ * Real.sin θ) := mul_nonneg hh hts.le
  nlinarith [sq_nonneg θ]

/-- Global existence for a scalar autonomous equation with a bounded, globally Lipschitz field. -/
lemma global_sol (g : ℝ → ℝ) (K : NNReal) (M : ℝ) (hL : LipschitzWith K g) (hM : ∀ x, |g x| ≤ M)
    (x0 : ℝ) : ∃ θ : ℝ → ℝ, θ 0 = x0 ∧ ∀ t > -1, HasDerivAt θ (g (θ t)) t := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hPL : ∀ n : ℕ, ∃ α : ℝ → ℝ, α 0 = x0 ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) (n + 1), HasDerivWithinAt α (g (α t)) (Set.Icc (-1 : ℝ) (n + 1)) t := by
    intro n
    have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (n + 1) := ⟨by norm_num, by positivity⟩
    have hP : IsPicardLindelof (fun _ => g) (⟨0, h0⟩ : Set.Icc (-1 : ℝ) (n + 1)) x0
        (M * (n + 2)).toNNReal 0 M.toNNReal K := by
      refine ⟨fun _ _ => hL.lipschitzOnWith, fun _ _ => continuousOn_const, ?_, ?_⟩
      · intro _ _ x _
        rw [Real.norm_eq_abs, Real.coe_toNNReal _ hM0]; exact hM x
      · simp only [NNReal.coe_zero, sub_zero, Real.coe_toNNReal _ hM0,
          Real.coe_toNNReal _ (by positivity : 0 ≤ M * (n + 2))]
        have : max ((n : ℝ) + 1) (0 - -1) ≤ n + 2 := max_le (by linarith) (by
          have : (0:ℝ) ≤ n := Nat.cast_nonneg n
          linarith)
        exact mul_le_mul_of_nonneg_left this hM0
    obtain ⟨α, hα0, hα⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, hα0, hα⟩
  choose sol hsol0 hsol using hPL
  have hd : ∀ n : ℕ, ∀ t ∈ Set.Ioo (-1 : ℝ) (n + 1), HasDerivAt (sol n) (g (sol n t)) t :=
    fun n t ht => (hsol n t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have agree : ∀ m n : ℕ, m ≤ n → ∀ s ∈ Set.Ioo (-1 : ℝ) (m + 1), sol m s = sol n s := by
    intro m n hmn s hs
    have hmn' : (m : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => g) (s := fun _ => Set.univ) (K := K)
      (fun _ _ => hL.lipschitzOnWith) (t₀ := 0) ⟨by norm_num, by positivity⟩
      (fun t ht => ⟨hd m t ht, trivial⟩)
      (fun t ht => ⟨hd n t ⟨ht.1, lt_of_lt_of_le ht.2 hmn'⟩, trivial⟩)
      (by rw [hsol0, hsol0]) hs
  refine ⟨fun t => sol ⌈t⌉₊ t, by simp [hsol0], fun t ht => ?_⟩
  set N := ⌈t⌉₊ + 1
  have htN : t ∈ Set.Ioo (-1 : ℝ) (N + 1) := by
    refine ⟨ht, ?_⟩
    have := Nat.le_ceil t
    simp only [N]; push_cast; linarith
  have hev : (fun s => sol ⌈s⌉₊ s) =ᶠ[𝓝 t] sol N := by
    have hU : Set.Ioo (-1 : ℝ) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds ht (by linarith)
    filter_upwards [hU] with s hs
    refine agree _ _ ?_ s ⟨hs.1, ?_⟩
    · have h1 : ⌈s⌉₊ ≤ ⌈t + 1⌉₊ := Nat.ceil_mono hs.2.le
      have h2 : ⌈t + 1⌉₊ ≤ ⌈t⌉₊ + ⌈(1:ℝ)⌉₊ := Nat.ceil_add_le t 1
      simp only [Nat.ceil_one] at h2
      omega
    · have := Nat.le_ceil s; linarith
  have h := (hd N t htN).congr_of_eventuallyEq hev
  have hv : sol N t = sol ⌈t⌉₊ t := hev.eq_of_nhds.symm
  rw [hv] at h; exact h

lemma clamp_mem (c θ : ℝ) (hc : 0 ≤ c) : |max (-c) (min c θ)| ≤ c := by
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma clamp_eq (c θ : ℝ) (h : |θ| ≤ c) : max (-c) (min c θ) = θ := by
  rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

lemma clamp_lip (c x y : ℝ) : |max (-c) (min c x) - max (-c) (min c y)| ≤ |x - y| := by
  rw [max_comm (-c), max_comm (-c)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max c x c y).trans ?_
  simp

lemma gtil : ∃ c > 0, ∃ K : NNReal, ∃ M : ℝ, (∀ θ, 0 < |θ| → |θ| ≤ c → θ * gfun θ < 0) ∧
    LipschitzWith K (fun θ => gfun (max (-c) (min c θ))) ∧ ∀ θ, |gfun (max (-c) (min c θ))| ≤ M := by
  obtain ⟨K, T, hT, hL⟩ := gfun_cd.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨c0, hc0, hsg⟩ := gfun_sign
  set c := min (ε / 2) (c0 / 2) with hc
  have hcp : 0 < c := by positivity
  have hcε : c < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmem : ∀ θ, max (-c) (min c θ) ∈ T := fun θ => hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (clamp_mem c θ hcp.le) hcε)
  have h0T : (0:ℝ) ∈ T := hball (Metric.mem_ball_self hε)
  refine ⟨c, hcp, K, |gfun 0| + K * c, fun θ h1 h2 => hsg θ h1 (lt_of_le_of_lt h2
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))), ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (hL.dist_le_mul _ (hmem x) _ (hmem y)).trans ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (clamp_lip c x y) K.2
  · intro θ
    have := hL.dist_le_mul _ (hmem θ) _ h0T
    simp only [Real.dist_eq, sub_zero] at this
    have h2 := mul_le_mul_of_nonneg_left (clamp_mem c θ hcp.le) (NNReal.coe_nonneg K)
    have h3 := abs_sub_abs_le_abs_sub (gfun (max (-c) (min c θ))) (gfun 0)
    show |gfun (max (-c) (min c θ))| ≤ |gfun 0| + (K : ℝ) * c
    linarith

/-- **Existence for all time.** Every start on the circle at a small nonzero angle has a solution
of (21) for all `t ≥ 0` that stays on the unit circle. -/
theorem existence : ∃ δ > 0, ∀ θ₀ : ℝ, 0 < |θ₀| → |θ₀| < δ → ∃ E : ℝ → ℝ × ℝ,
    E 0 = (Real.cos θ₀, Real.sin θ₀) ∧ (∀ t ≥ 0, HasDerivAt E (V (E t)) t) ∧
    ∀ t, (E t).1 ^ 2 + (E t).2 ^ 2 = 1 := by
  obtain ⟨c, hc, K, M, hsg, hL, hM⟩ := gtil
  refine ⟨c, hc, fun θ₀ hθ0 hθc => ?_⟩
  set gt := fun θ => gfun (max (-c) (min c θ))
  obtain ⟨θ, h0, hθ⟩ := global_sol gt K M hL hM θ₀
  -- a priori bound: |θ t| ≤ |θ₀|
  have apriori : ∀ T ≥ 0, θ T ^ 2 ≤ θ₀ ^ 2 := by
    intro T hT
    let s : Set ℝ := {t | θ t ^ 2 ≤ θ₀ ^ 2}
    have hcont : ContinuousOn θ (Set.Icc 0 T) :=
      fun t ht => (hθ t (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hclosed : IsClosed (s ∩ Set.Icc 0 T) := by
      have := (hcont.pow 2).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := θ₀ ^ 2))
      convert this using 1
      ext t; simp only [s, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      tauto
    have h0s : (0:ℝ) ∈ s := by simp [s, h0]
    have hsub := hclosed.Icc_subset_of_forall_mem_nhdsWithin h0s ?_
    · exact hsub ⟨hT, le_rfl⟩
    rintro x ⟨hx, hx0, hxT⟩
    have hdx := hθ x (by linarith)
    have hd : HasDerivAt (fun y => θ y ^ 2 - θ₀ ^ 2) (2 * θ x * gt (θ x)) x := by
      have := (hdx.pow 2).sub_const (θ₀ ^ 2)
      convert this using 1; simp
    have hev := right_nonpos hd (by simp only [s, Set.mem_ofPred_eq] at hx; linarith) (fun heq => by
      have hsq : θ x ^ 2 = θ₀ ^ 2 := by linarith
      have habs : |θ x| = |θ₀| := by
        rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq_eq_abs]
      have hcl : gt (θ x) = gfun (θ x) := by
        simp only [gt]; rw [clamp_eq c (θ x) (by rw [habs]; exact hθc.le)]
      rw [hcl]
      have := hsg (θ x) (by rw [habs]; exact hθ0) (by rw [habs]; exact hθc.le)
      linarith)
    filter_upwards [hev] with y hy
    simp only [s, Set.mem_ofPred_eq]; linarith
  refine ⟨fun t => cpt (θ t), by simp [cpt, h0], fun t ht => ?_, fun t => by
    simp [cpt, Real.cos_sq_add_sin_sq]⟩
  have hle : |θ t| ≤ c := by
    have h1 := apriori t ht
    have : |θ t| ≤ |θ₀| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs θ₀]; exact Real.sqrt_le_sqrt h1
    linarith
  have hcl : gt (θ t) = gfun (θ t) := by simp only [gt]; rw [clamp_eq c (θ t) hle]
  have := cpt_deriv θ _ t (hθ t (by linarith))
  rw [hcl, ← V_tangent] at this
  exact this

/-- **Static point theorem** (answers the question of §3.1 of Guglielmi–Gürbüzbalaban–Mitchell–Overton).
`Re(u v*) = 0` at `E* = (1,0)`; and there is `δ > 0` such that for every starting angle
`0 < |θ₀| < δ` there is a solution of (21) for all `t ≥ 0` on the unit circle, and every such
solution never reaches `E*`, keeps `λ(E(t))` a simple eigenvalue of `M(E(t))` that is the unique
rightmost eigenvalue in the closed upper half plane, and converges to `E*`. -/
theorem static_point : G Estar = 0 ∧ ∃ δ > 0, ∀ θ₀ : ℝ, 0 < |θ₀| → |θ₀| < δ →
    (∃ E : ℝ → ℝ × ℝ, E 0 = (Real.cos θ₀, Real.sin θ₀) ∧ (∀ t ≥ 0, HasDerivAt E (V (E t)) t) ∧
      ∀ t ≥ 0, (E t).1 ^ 2 + (E t).2 ^ 2 = 1) ∧
    ∀ E : ℝ → ℝ × ℝ, E 0 = (Real.cos θ₀, Real.sin θ₀) →
      (∀ t ≥ 0, HasDerivAt E (V (E t)) t) → (∀ t ≥ 0, (E t).1 ^ 2 + (E t).2 ^ 2 = 1) →
      (∀ t ≥ 0, E t ≠ Estar ∧
        ((lam (E t)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Mc (E t)).det = 0 ∧ 0 < (lam (E t)).im ∧
        (∃ d ≠ 0, HasDerivAt (fun m : ℂ => (m • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Mc (E t)).det) d
          (lam (E t))) ∧
        ∀ μ : ℂ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Mc (E t)).det = 0 → 0 ≤ μ.im →
          μ ≠ lam (E t) → μ.re < (lam (E t)).re) ∧
      Tendsto E atTop (𝓝 Estar) := by
  obtain ⟨hG, δ1, hδ1, hmain⟩ := main
  obtain ⟨δ2, hδ2, hex⟩ := existence
  refine ⟨hG, min δ1 δ2, lt_min hδ1 hδ2, fun θ₀ h0 hθ => ⟨?_, fun E hE0 hD hS =>
    hmain θ₀ h0 (lt_of_lt_of_le hθ (min_le_left _ _)) E hE0 hD hS⟩⟩
  obtain ⟨E, hE0, hD, hS⟩ := hex θ₀ h0 (lt_of_lt_of_le hθ (min_le_right _ _))
  exact ⟨E, hE0, hD, fun t _ => hS t⟩

end GGO
