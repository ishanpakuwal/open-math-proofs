import Mathlib
import Cs2.NLdata

open Matrix Filter Topology Set

set_option linter.unusedSimpArgs false

namespace CascTame

lemma c_ge_one (i : Fin 11) : 1 / 10000 ≤ c i := by
  fin_cases i <;> norm_num [c]

lemma hPsym : Pᵀ = P := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]

/-- the nonlinear remainder in reduced coordinates -/
noncomputable def R (v : Fin 6 → ℝ) : Fin 6 → ℝ := L *ᵥ (N *ᵥ qv (B *ᵥ v))

lemma hR (v : Fin 6 → ℝ) (hv : ‖v‖ < 1 / (4 * 36175411200000000000)) :
    |v ⬝ᵥ (P *ᵥ R v)| ≤ ‖v‖ ^ 2 / 4 := by
  have e : P *ᵥ R v = G *ᵥ qv (B *ᵥ v) := by
    simp only [R, mulVec_mulVec, ← hG]
  rw [e]
  have h1 := abs_dot_le v (G *ᵥ qv (B *ᵥ v))
  have h2 := norm_mulVec_le G (qv (B *ᵥ v))
  have h3 := qv_bound (B *ᵥ v)
  have h4 := norm_mulVec_le B v
  have hSG := SG_le; have hSB := SB_le
  have n0 := norm_nonneg v
  have hBv : ‖B *ᵥ v‖ ≤ 16 * ‖v‖ := le_trans h4 (by gcongr)
  have hq : ‖qv (B *ᵥ v)‖ ≤ 5011 * (256 * ‖v‖ ^ 2) := by
    have := norm_nonneg (B *ᵥ v); nlinarith
  have hGq : ‖G *ᵥ qv (B *ᵥ v)‖ ≤ 4700000000000 * (5011 * (256 * ‖v‖ ^ 2)) := by
    have := norm_nonneg (qv (B *ᵥ v))
    calc _ ≤ _ := h2
      _ ≤ 4700000000000 * ‖qv (B *ᵥ v)‖ := by gcongr
      _ ≤ _ := by gcongr
  have : |v ⬝ᵥ (G *ᵥ qv (B *ᵥ v))| ≤ 36175411200000000000 * ‖v‖ ^ 3 := by
    have := norm_nonneg (G *ᵥ qv (B *ᵥ v))
    calc _ ≤ _ := h1
      _ ≤ (6:ℝ) * (‖v‖ * (4700000000000 * (5011 * (256 * ‖v‖ ^ 2)))) := by push_cast; gcongr
      _ = _ := by ring
  have h5 : 36175411200000000000 * ‖v‖ ^ 3 ≤ ‖v‖ ^ 2 / 4 := by
    have : 36175411200000000000 * ‖v‖ ≤ 1 / 4 := by
      have := hv; rw [lt_div_iff₀ (by norm_num)] at this; nlinarith
    nlinarith [sq_nonneg ‖v‖]
  linarith

lemma hPb (v : Fin 6 → ℝ) : v ⬝ᵥ (P *ᵥ v) ≤ 20400000000000 * ‖v‖ ^ 2 := by
  have h1 := abs_dot_le v (P *ᵥ v)
  have h2 := norm_mulVec_le P v
  have hSP := SP_le
  have n0 := norm_nonneg v
  have : ‖P *ᵥ v‖ ≤ 3400000000000 * ‖v‖ := le_trans h2 (by gcongr)
  have h3 : |v ⬝ᵥ (P *ᵥ v)| ≤ 20400000000000 * ‖v‖ ^ 2 := by
    have := norm_nonneg (P *ᵥ v)
    calc _ ≤ _ := h1
      _ ≤ (6:ℝ) * (‖v‖ * (3400000000000 * ‖v‖)) := by push_cast; gcongr
      _ = _ := by ring
  exact le_trans (le_abs_self _) h3

/-- **Nonlinear instability.** The positive steady state `c` of Feliu–Wiuf's Motif (j), with the
rate constants of `rate`, is not Lyapunov stable: there is `δ > 0` such that arbitrarily close to
`c`, in the same stoichiometric class and in the positive orthant, there are initial points from
which every forward solution of `x' = f x` gets at distance `≥ δ` from `c`. -/
theorem motif_j_not_lyapunov_stable :
    ∃ δ > 0, ∀ ε > 0, ∃ x0 : Fin 11 → ℝ, (∀ i, 0 < x0 i) ∧ (∃ w, x0 = c + N *ᵥ w) ∧
      ‖x0 - c‖ < ε ∧
      ∀ x : ℝ → Fin 11 → ℝ, x 0 = x0 → ContinuousOn x (Ici 0) →
        (∀ t > 0, HasDerivAt x (f (x t)) t) → ∃ t ≥ 0, δ ≤ ‖x t - c‖ := by
  refine ⟨1 / (4 * 36175411200000000000), by norm_num, fun ε hε => ?_⟩
  set β := ‖B *ᵥ z0‖ with hβ
  have hβ0 : 0 ≤ β := norm_nonneg _
  set s := min (1/10000) ε / (2 * (β + 1)) with hs
  have hm : 0 < min (1/10000) ε := lt_min (by norm_num) hε
  have hs0 : 0 < s := by positivity
  have hsβ : s * β < min (1/10000) ε := by
    rw [hs, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨c + s • (B *ᵥ z0), ?_, ⟨s • w0, by rw [mulVec_smul, hw0]⟩, ?_, ?_⟩
  · intro i
    have h1 := c_ge_one i
    have h2 : |(B *ᵥ z0) i| ≤ β := by simpa using norm_le_pi_norm (B *ᵥ z0) i
    have h3 : s * |(B *ᵥ z0) i| ≤ s * β := mul_le_mul_of_nonneg_left h2 hs0.le
    have h4 := min_le_left (1/10000:ℝ) ε
    have h5 := neg_abs_le ((B *ᵥ z0) i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    exact lt_of_lt_of_le hsβ (min_le_right _ _)
  · intro x hx0 hxc hx
    -- conservation: W (x t - c) = 0
    have hWx : ∀ t ≥ 0, W *ᵥ x t = W *ᵥ x 0 := by
      have hd : ∀ t > 0, HasDerivAt (fun s => W *ᵥ x s) 0 t := by
        intro t ht
        have := CascLyap.hasDerivAt_mulVec W (hx t ht)
        rwa [cons_law] at this
      have hcont : ContinuousOn (fun s => W *ᵥ x s) (Ici 0) :=
        (Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn hxc
      intro t ht
      funext i
      have hdi : ∀ t > 0, HasDerivAt (fun s => (W *ᵥ x s) i) 0 t :=
        fun t ht => (hasDerivAt_pi.1 (hd t ht)) i
      have hci : ContinuousOn (fun s => (W *ᵥ x s) i) (Ici 0) :=
        (continuous_apply i).comp_continuousOn hcont
      have hint : interior (Ici (0:ℝ)) = Ioi 0 := interior_Ici
      have m1 : MonotoneOn (fun s => (W *ᵥ x s) i) (Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ => 0) (convex_Ici 0) hci
          (fun u hu => by rw [hint] at hu ⊢; exact (hdi u hu).hasDerivWithinAt)
          (fun _ _ => le_rfl)
      have m2 : MonotoneOn (fun s => -(W *ᵥ x s) i) (Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ => -0) (convex_Ici 0) hci.neg
          (fun u hu => by rw [hint] at hu ⊢; exact (hdi u hu).neg.hasDerivWithinAt)
          (fun _ _ => by norm_num)
      have a1 := m1 (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
      have a2 := m2 (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
      simp only at a1 a2
      linarith
    have hWe : ∀ t ≥ 0, W *ᵥ (x t - c) = 0 := by
      intro t ht
      rw [mulVec_sub, hWx t ht, hx0, mulVec_add, add_sub_cancel_left, mulVec_smul, mulVec_mulVec,
        WB, zero_mulVec, smul_zero]
    set z : ℝ → Fin 6 → ℝ := fun t => L *ᵥ (x t - c) with hz
    have hzc : ContinuousOn z (Ici 0) :=
      (Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn
        (hxc.sub continuousOn_const)
    have hzd : ∀ t > 0, HasDerivAt z ((L * J * B) *ᵥ z t + R (z t)) t := by
      intro t ht
      have h1 := CascLyap.hasDerivAt_mulVec L ((hx t ht).sub_const c)
      convert h1 using 1
      have he : B *ᵥ z t = x t - c := hBL _ (hWe t ht.le)
      have hxe : x t = c + (x t - c) := by abel
      rw [hxe, f_expand, ← he, R]
      simp only [hz, he, ← mulVec_mulVec, mulVec_add]
    have hz0 : z 0 = s • z0 := by
      simp only [hz, hx0, add_sub_cancel_left, mulVec_smul, mulVec_mulVec, LB, one_mulVec]
    have hpos0 : 0 < z 0 ⬝ᵥ (P *ᵥ z 0) := by
      rw [hz0, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have := hpos
      positivity
    obtain ⟨t, ht, hδ⟩ := CascChet.chetaev (L * J * B) P R hPsym hLy (1 / (4 * 36175411200000000000))
      20400000000000 (by norm_num) hR hPb z hzc hzd hpos0
    exact ⟨t, ht, le_trans hδ (norm_L_le _)⟩

end CascTame

#print axioms CascTame.motif_j_not_lyapunov_stable
