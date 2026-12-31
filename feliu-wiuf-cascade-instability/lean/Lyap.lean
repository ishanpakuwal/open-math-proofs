import Mathlib

open Matrix Filter Topology

namespace CascLyap

variable {n m r : ℕ}

lemma hasDerivAt_mulVec {k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) {y : ℝ → Fin n → ℝ} {y' : Fin n → ℝ} {t : ℝ}
    (h : HasDerivAt y y' t) : HasDerivAt (fun s => A *ᵥ y s) (A *ᵥ y') t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [mulVec, dotProduct]
  exact HasDerivAt.fun_sum (fun j _ => ((hasDerivAt_pi.1 h) j).const_mul _)

lemma hasDerivAt_quad (P : Matrix (Fin m) (Fin m) ℝ) {z : ℝ → Fin m → ℝ} {z' : Fin m → ℝ} {t : ℝ}
    (h : HasDerivAt z z' t) :
    HasDerivAt (fun s => z s ⬝ᵥ (P *ᵥ z s)) (z' ⬝ᵥ (P *ᵥ z t) + z t ⬝ᵥ (P *ᵥ z')) t := by
  have h1 := hasDerivAt_mulVec P h
  have hz := hasDerivAt_pi.1 h
  have hp := hasDerivAt_pi.1 h1
  have : HasDerivAt (fun s => ∑ i, z s i * (P *ᵥ z s) i)
      (∑ i, (z' i * (P *ᵥ z t) i + z t i * (P *ᵥ z') i)) t :=
    HasDerivAt.fun_sum (fun i _ => (hz i).mul (hp i))
  convert this using 1
  · rfl
  · rw [Finset.sum_add_distrib]; rfl

/-- Lyapunov instability: a linear ODE `y' = J y` restricted to the invariant subspace `W y = 0`,
with reduced matrix `M = L J B` and a symmetric `P` with `Mᵀ P + P M = 1`, has no solution from
`y0` tending to `0` when `(L y0)ᵀ P (L y0) > 0`. -/
theorem not_tendsto (J : Matrix (Fin n) (Fin n) ℝ) (W : Matrix (Fin r) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (L : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (hWJ : W * J = 0) (hBL : ∀ y, W *ᵥ y = 0 → B *ᵥ (L *ᵥ y) = y) (_hP : Pᵀ = P)
    (hLy : (L * J * B)ᵀ * P + P * (L * J * B) = 1)
    (y0 : Fin n → ℝ) (hy0 : W *ᵥ y0 = 0) (hpos : 0 < (L *ᵥ y0) ⬝ᵥ (P *ᵥ (L *ᵥ y0)))
    (y : ℝ → Fin n → ℝ) (h0 : y 0 = y0) (hy : ∀ t, HasDerivAt y (J *ᵥ y t) t) :
    ¬ Tendsto y atTop (𝓝 0) := by
  -- invariance of W y = 0
  have hW : ∀ t, W *ᵥ y t = 0 := by
    have hd : ∀ t, HasDerivAt (fun s => W *ᵥ y s) 0 t := by
      intro t
      have := hasDerivAt_mulVec W (hy t)
      rwa [mulVec_mulVec, hWJ, zero_mulVec] at this
    intro t
    have hc := is_const_of_deriv_eq_zero (f := fun s => W *ᵥ y s)
      (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    rw [hc, h0, hy0]
  set z : ℝ → Fin m → ℝ := fun s => L *ᵥ y s with hzdef
  have hz : ∀ t, HasDerivAt z ((L * J * B) *ᵥ z t) t := by
    intro t
    have := hasDerivAt_mulVec L (hy t)
    have e : (L * J * B) *ᵥ z t = L *ᵥ (J *ᵥ y t) := by
      simp only [hzdef]
      rw [← mulVec_mulVec, ← mulVec_mulVec, hBL _ (hW t), mulVec_mulVec]
    rw [e]; exact this
  set V : ℝ → ℝ := fun s => z s ⬝ᵥ (P *ᵥ z s) with hVdef
  have hV : ∀ t, HasDerivAt V (z t ⬝ᵥ z t) t := by
    intro t
    have := hasDerivAt_quad P (hz t)
    convert this using 1
    have e1 : ∀ v : Fin m → ℝ, ((L * J * B) *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (((L * J * B)ᵀ * P) *ᵥ v) :=
      fun v => by conv_rhs => rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have e2 : ∀ v : Fin m → ℝ, v ⬝ᵥ (P *ᵥ ((L * J * B) *ᵥ v)) = v ⬝ᵥ ((P * (L * J * B)) *ᵥ v) :=
      fun v => by rw [mulVec_mulVec]
    rw [e1, e2, ← dotProduct_add, ← add_mulVec, hLy, one_mulVec]
  have hmono : Monotone V :=
    monotone_of_hasDerivAt_nonneg hV (fun t => by
      simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (z t i)))
  intro hT
  have hzT : Tendsto z atTop (𝓝 0) := by
    have hc : Continuous (fun v : Fin n → ℝ => L *ᵥ v) := Continuous.matrix_mulVec continuous_const continuous_id
    have := (hc.tendsto 0).comp hT
    simpa using (show Tendsto z atTop (𝓝 (L *ᵥ 0)) from this)
  have hVT : Tendsto V atTop (𝓝 0) := by
    have hc : Continuous (fun v : Fin m → ℝ => v ⬝ᵥ (P *ᵥ v)) :=
      Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const continuous_id)
    have := (hc.tendsto 0).comp hzT
    simpa using (show Tendsto V atTop (𝓝 ((0:Fin m → ℝ) ⬝ᵥ (P *ᵥ 0))) from this)
  have hV0 : V 0 = (L *ᵥ y0) ⬝ᵥ (P *ᵥ (L *ᵥ y0)) := by simp [hVdef, hzdef, h0]
  have hge : ∀ᶠ t in atTop, V 0 ≤ V t := eventually_atTop.2 ⟨0, fun t ht => hmono ht⟩
  have := ge_of_tendsto hVT hge
  linarith [hV0 ▸ hpos]

end CascLyap
