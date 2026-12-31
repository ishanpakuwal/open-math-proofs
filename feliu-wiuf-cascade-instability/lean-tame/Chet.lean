import Mathlib
import Cs2.Lyap

open Matrix Filter Topology Set

namespace CascChet

variable {m : ℕ}

lemma norm_sq_le_dot (v : Fin m → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have hs : 0 ≤ v ⬝ᵥ v := by
    simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  have h : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i => ?_)
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    have : v i * v i ≤ ∑ j, v j * v j :=
      Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
        (Finset.mem_univ i)
    simpa [dotProduct, sq] using this
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (v ⬝ᵥ v)) ^ 2 := by gcongr
    _ = v ⬝ᵥ v := Real.sq_sqrt hs

/-- Chetaev-type instability with a quadratic form. -/
theorem chetaev (M P : Matrix (Fin m) (Fin m) ℝ) (R : (Fin m → ℝ) → (Fin m → ℝ))
    (hP : Pᵀ = P) (hLy : Mᵀ * P + P * M = 1) (δ K : ℝ) (hK : 0 < K)
    (hR : ∀ v, ‖v‖ < δ → |v ⬝ᵥ (P *ᵥ R v)| ≤ ‖v‖ ^ 2 / 4)
    (hPb : ∀ v, v ⬝ᵥ (P *ᵥ v) ≤ K * ‖v‖ ^ 2)
    (z : ℝ → Fin m → ℝ) (hc : ContinuousOn z (Ici 0))
    (hz : ∀ t > 0, HasDerivAt z (M *ᵥ z t + R (z t)) t)
    (hpos : 0 < z 0 ⬝ᵥ (P *ᵥ z 0)) : ∃ t ≥ 0, δ ≤ ‖z t‖ := by
  by_contra hcon
  push Not at hcon
  set V : ℝ → ℝ := fun s => z s ⬝ᵥ (P *ᵥ z s) with hVdef
  set v0 := V 0
  have hVc : ContinuousOn V (Ici 0) := by
    have hq : Continuous (fun v : Fin m → ℝ => v ⬝ᵥ (P *ᵥ v)) :=
      Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const continuous_id)
    exact hq.comp_continuousOn hc
  -- derivative of V
  have hsym : ∀ u w : Fin m → ℝ, u ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ (P *ᵥ u) := by
    intro u w
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hP]
  have hV' : ∀ t > 0, HasDerivAt V (z t ⬝ᵥ z t + 2 * (z t ⬝ᵥ (P *ᵥ R (z t)))) t := by
    intro t ht
    have := CascLyap.hasDerivAt_quad P (hz t ht)
    convert this using 1
    have e1 : ∀ v : Fin m → ℝ, (M *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ ((Mᵀ * P) *ᵥ v) :=
      fun v => by conv_rhs => rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have e2 : ∀ v : Fin m → ℝ, v ⬝ᵥ (P *ᵥ (M *ᵥ v)) = v ⬝ᵥ ((P * M) *ᵥ v) :=
      fun v => by rw [mulVec_mulVec]
    have e3 : z t ⬝ᵥ z t = (M *ᵥ z t) ⬝ᵥ (P *ᵥ z t) + z t ⬝ᵥ (P *ᵥ (M *ᵥ z t)) := by
      rw [e1, e2, ← dotProduct_add, ← add_mulVec, hLy, one_mulVec]
    rw [e3, add_dotProduct, mulVec_add, dotProduct_add, hsym (R (z t)) (z t)]
    ring
  have hlow : ∀ t > 0, ‖z t‖ ^ 2 / 2 ≤ z t ⬝ᵥ z t + 2 * (z t ⬝ᵥ (P *ᵥ R (z t))) := by
    intro t ht
    have h1 := norm_sq_le_dot (z t)
    have h2 := hR (z t) (hcon t ht.le)
    have h3 := neg_abs_le (z t ⬝ᵥ (P *ᵥ R (z t)))
    nlinarith
  have hint : interior (Ici (0:ℝ)) = Ioi 0 := interior_Ici
  have hmono : MonotoneOn V (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => z t ⬝ᵥ z t + 2 * (z t ⬝ᵥ (P *ᵥ R (z t))))
      (convex_Ici 0) hVc ?_ ?_
    · intro t ht; rw [hint] at ht ⊢; exact (hV' t ht).hasDerivWithinAt
    · intro t ht; rw [hint] at ht
      have := hlow t ht; have : 0 ≤ ‖z t‖ ^ 2 / 2 := by positivity
      linarith
  have hVge : ∀ t ≥ 0, v0 ≤ V t := fun t ht => hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hrate : ∀ t > 0, v0 / (2 * K) ≤ z t ⬝ᵥ z t + 2 * (z t ⬝ᵥ (P *ᵥ R (z t))) := by
    intro t ht
    have h1 := hlow t ht
    have h2 : v0 ≤ K * ‖z t‖ ^ 2 := le_trans (hVge t ht.le) (hPb (z t))
    have h3 : v0 / (2 * K) ≤ ‖z t‖ ^ 2 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  set g : ℝ → ℝ := fun s => V s - s * (v0 / (2 * K)) with hg
  have hgmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => z t ⬝ᵥ z t + 2 * (z t ⬝ᵥ (P *ᵥ R (z t))) - 1 * (v0 / (2 * K))) (convex_Ici 0)
      (hVc.sub (continuous_id.mul continuous_const).continuousOn) ?_ ?_
    · intro t ht; rw [hint] at ht ⊢
      exact ((hV' t ht).sub ((hasDerivAt_id t).mul_const (v0 / (2 * K)))).hasDerivWithinAt
    · intro t ht; rw [hint] at ht
      have := hrate t ht; simp; linarith
  have hδ : 0 < δ := lt_of_le_of_lt (norm_nonneg _) (hcon 0 le_rfl)
  set T := 2 * K * (K * δ ^ 2) / v0 + 1 with hT
  have hv0 : 0 < v0 := hpos
  have hT0 : 0 ≤ T := by positivity
  have hgT := hgmono (mem_Ici.2 le_rfl) (mem_Ici.2 hT0) hT0
  simp only [hg] at hgT
  have hup : V T ≤ K * δ ^ 2 := by
    have := hPb (z T)
    have h2 : ‖z T‖ ^ 2 ≤ δ ^ 2 := by
      have := hcon T hT0; have := norm_nonneg (z T); nlinarith
    nlinarith
  have : T * (v0 / (2 * K)) = K * δ ^ 2 + v0 / (2 * K) := by
    rw [hT]; field_simp
  have hpos2 : 0 < v0 / (2 * K) := by positivity
  simp at hgT
  nlinarith

end CascChet
