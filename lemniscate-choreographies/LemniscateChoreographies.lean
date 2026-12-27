import Mathlib
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Choreographies of N bodies on the lemniscate of Bernoulli

AI-assisted proof (Claude).  Conjectures of J. C. Lopez Vieyra and A. V. Turbiner, arXiv 2103.14642
(Int. J. Mod. Phys. A 36, 2150116, 2021).  Main statement: `Lemniscate.main` at the end.
-/

section Part_J
open Real MeasureTheory intervalIntegral Set
namespace Lemniscate

/-- integrand of the elliptic integral of the first kind -/
noncomputable def wt (k θ : ℝ) : ℝ := (√(1 - k ^ 2 * sin θ ^ 2))⁻¹
/-- incomplete elliptic integral of the first kind (modulus `k`) -/
noncomputable def F (k φ : ℝ) : ℝ := ∫ θ in (0:ℝ)..φ, wt k θ
/-- complete elliptic integral of the first kind -/
noncomputable def K (k : ℝ) : ℝ := F k (π / 2)
/-- Jacobi amplitude: the inverse function of `F k` -/
noncomputable def am (k : ℝ) : ℝ → ℝ := Function.invFun (F k)
/-- the Jacobi elliptic functions -/
noncomputable def sn (k u : ℝ) : ℝ := sin (am k u)
noncomputable def cn (k u : ℝ) : ℝ := cos (am k u)
noncomputable def dn (k u : ℝ) : ℝ := √(1 - k ^ 2 * sin (am k u) ^ 2)

variable {k : ℝ}

lemma rad_pos (h0 : 0 < k) (h1 : k < 1) (θ : ℝ) : 0 < 1 - k ^ 2 * sin θ ^ 2 := by
  have h2 : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
  have h3 : k ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg (sin θ), sq_nonneg k]

lemma wt_pos (h0 : 0 < k) (h1 : k < 1) (θ : ℝ) : 0 < wt k θ :=
  inv_pos.2 (sqrt_pos.2 (rad_pos h0 h1 θ))

lemma one_le_wt (h0 : 0 < k) (h1 : k < 1) (θ : ℝ) : 1 ≤ wt k θ := by
  unfold wt
  rw [one_le_inv₀ (sqrt_pos.2 (rad_pos h0 h1 θ))]
  refine sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
  nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (sin θ))]

lemma wt_cont (h0 : 0 < k) (h1 : k < 1) : Continuous (wt k) := by
  unfold wt
  refine Continuous.inv₀ (by fun_prop) fun θ => (sqrt_pos.2 (rad_pos h0 h1 θ)).ne'

lemma F_deriv (h0 : 0 < k) (h1 : k < 1) (φ : ℝ) : HasDerivAt (F k) (wt k φ) φ :=
  integral_hasDerivAt_right ((wt_cont h0 h1).intervalIntegrable _ _)
    ((wt_cont h0 h1).stronglyMeasurableAtFilter _ _) (wt_cont h0 h1).continuousAt

lemma F_mono (h0 : 0 < k) (h1 : k < 1) : StrictMono (F k) :=
  strictMono_of_hasDerivAt_pos (fun x => F_deriv h0 h1 x) fun x => wt_pos h0 h1 x

lemma F_zero : F k 0 = 0 := by simp [F]

lemma F_ge (h0 : 0 < k) (h1 : k < 1) {φ : ℝ} (h : 0 ≤ φ) : φ ≤ F k φ := by
  have : ∫ θ in (0:ℝ)..φ, (1:ℝ) ≤ F k φ :=
    integral_mono_on h (by simp) ((wt_cont h0 h1).intervalIntegrable _ _)
      fun x _ => one_le_wt h0 h1 x
  simpa using this

lemma F_neg (φ : ℝ) : F k (-φ) = - F k φ := by
  unfold F
  have := intervalIntegral.integral_comp_neg (a := 0) (b := φ) (f := wt k)
  rw [neg_zero] at this
  rw [integral_symm, ← this]
  simp [wt]

lemma F_surj (h0 : 0 < k) (h1 : k < 1) : Function.Surjective (F k) := by
  have hc : Continuous (F k) := continuous_iff_continuousAt.2 fun x => (F_deriv h0 h1 x).continuousAt
  refine hc.surjective ?_ ?_
  · refine Filter.tendsto_atTop_mono' _ ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop 0] with x hx using F_ge h0 h1 hx
  · refine Filter.tendsto_atBot_mono' _ ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_le_atBot 0] with x hx
    have := F_ge h0 h1 (φ := -x) (by linarith)
    rw [F_neg] at this; simp only [id]; linarith

lemma F_am (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : F k (am k u) = u :=
  Function.rightInverse_invFun (F_surj h0 h1) u
lemma am_F (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : am k (F k u) = u :=
  Function.leftInverse_invFun (F_mono h0 h1).injective u

lemma am_cont (h0 : 0 < k) (h1 : k < 1) : Continuous (am k) := by
  let e := (F_mono h0 h1).orderIsoOfSurjective _ (F_surj h0 h1)
  have : am k = e.symm := by
    funext u; apply (F_mono h0 h1).injective
    rw [F_am h0 h1]; exact (e.apply_symm_apply u).symm
  rw [this]; exact e.symm.continuous

lemma am_deriv (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : HasDerivAt (am k) (dn k u) u := by
  have := HasDerivAt.of_local_left_inverse (am_cont h0 h1).continuousAt
    (F_deriv h0 h1 (am k u)) (wt_pos h0 h1 _).ne' (Filter.Eventually.of_forall (F_am h0 h1))
  simpa [wt, dn] using this

lemma am_zero (h0 : 0 < k) (h1 : k < 1) : am k 0 = 0 := by
  have := am_F h0 h1 0; rwa [F_zero] at this

lemma am_neg (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : am k (-u) = - am k u := by
  apply (F_mono h0 h1).injective
  rw [F_am h0 h1, F_neg, F_am h0 h1]

lemma F_add_pi (h0 : 0 < k) (h1 : k < 1) (φ : ℝ) : F k (φ + π) = F k φ + 2 * K k := by
  have hp : Function.Periodic (wt k) π := fun x => by simp [wt, sin_add_pi]
  have hi : ∀ a b, IntervalIntegrable (wt k) volume a b := fun a b =>
    (wt_cont h0 h1).intervalIntegrable a b
  have e1 : F k (φ + π) = F k φ + ∫ θ in φ..(φ + π), wt k θ :=
    (integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
  have e2 : ∫ θ in φ..(φ + π), wt k θ = ∫ θ in (-(π/2))..(-(π/2) + π), wt k θ :=
    hp.intervalIntegral_add_eq φ (-(π/2))
  have e3 : ∫ θ in (-(π/2))..(-(π/2) + π), wt k θ = F k (π/2) - F k (-(π/2)) := by
    rw [show -(π/2) + π = π/2 by ring]
    exact (integral_interval_sub_left (hi _ _) (hi _ _)).symm
  rw [e1, e2, e3, F_neg, K]; ring

lemma am_add (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : am k (u + 2 * K k) = am k u + π := by
  apply (F_mono h0 h1).injective
  rw [F_am h0 h1, F_add_pi h0 h1, F_am h0 h1]

lemma K_pos (h0 : 0 < k) (h1 : k < 1) : 0 < K k :=
  lt_of_lt_of_le (by positivity) (F_ge h0 h1 (φ := π/2) (by positivity))

lemma sn_two (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : sn k (u + 2 * K k) = - sn k u := by
  simp [sn, am_add h0 h1, sin_add_pi]
lemma cn_two (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : cn k (u + 2 * K k) = - cn k u := by
  simp [cn, am_add h0 h1, cos_add_pi]
lemma dn_two (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : dn k (u + 2 * K k) = dn k u := by
  simp [dn, am_add h0 h1, sin_add_pi]
lemma sn_neg (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : sn k (-u) = - sn k u := by simp [sn, am_neg h0 h1]
lemma cn_neg (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : cn k (-u) = cn k u := by simp [cn, am_neg h0 h1]
lemma dn_neg (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : dn k (-u) = dn k u := by simp [dn, am_neg h0 h1]
lemma sn_zero (h0 : 0 < k) (h1 : k < 1) : sn k 0 = 0 := by simp [sn, am_zero h0 h1]
lemma cn_zero (h0 : 0 < k) (h1 : k < 1) : cn k 0 = 1 := by simp [cn, am_zero h0 h1]
lemma dn_zero (h0 : 0 < k) (h1 : k < 1) : dn k 0 = 1 := by simp [dn, am_zero h0 h1]
lemma dn_pos (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : 0 < dn k u := sqrt_pos.2 (rad_pos h0 h1 _)
lemma cn_sq (u : ℝ) : cn k u ^ 2 = 1 - sn k u ^ 2 := by unfold cn sn; rw [cos_sq']
lemma dn_sq (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : dn k u ^ 2 = 1 - k ^ 2 * sn k u ^ 2 :=
  sq_sqrt (rad_pos h0 h1 _).le
lemma sn_sq_le (u : ℝ) : sn k u ^ 2 ≤ 1 := sin_sq_le_one _

lemma sn_deriv (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : HasDerivAt (sn k) (cn k u * dn k u) u :=
  (am_deriv h0 h1 u).sin
lemma cn_deriv (h0 : 0 < k) (h1 : k < 1) (u : ℝ) : HasDerivAt (cn k) (-(sn k u * dn k u)) u := by
  have := (am_deriv h0 h1 u).cos
  rwa [neg_mul] at this
lemma dn_deriv (h0 : 0 < k) (h1 : k < 1) (u : ℝ) :
    HasDerivAt (dn k) (-(k ^ 2 * sn k u * cn k u)) u := by
  have h := (((sn_deriv h0 h1 u).pow 2).const_mul (k^2)).const_sub 1
  have h2 := h.sqrt (rad_pos h0 h1 _).ne'
  have hd := dn_pos h0 h1 u
  refine (h2.congr_deriv ?_ : HasDerivAt (dn k) _ u)
  change _ / (2 * dn k u) = _
  field_simp
  push_cast; ring

lemma den_pos (h0 : 0 < k) (h1 : k < 1) (u v : ℝ) : 0 < 1 - k ^ 2 * sn k u ^ 2 * sn k v ^ 2 := by
  have a := sn_sq_le (k := k) u
  have b := sn_sq_le (k := k) v
  have c : k^2 < 1 := by nlinarith
  have d : sn k u ^ 2 * sn k v ^ 2 ≤ 1 := by nlinarith [sq_nonneg (sn k u), sq_nonneg (sn k v)]
  have e : 0 ≤ sn k u ^ 2 * sn k v ^ 2 := by positivity
  nlinarith [sq_nonneg k]

end Lemniscate
end Part_J

section Part_J2
open Real
namespace Lemniscate
variable {k : ℝ}


section add
variable (h0 : 0 < k) (h1 : k < 1)
include h0 h1

lemma rev_deriv {f : ℝ → ℝ} {f' : ℝ} (c t : ℝ) (h : HasDerivAt f f' (c - t)) :
    HasDerivAt (fun t => f (c - t)) (-f') t := by
  exact h.comp_const_sub c t

lemma sn_add (u v : ℝ) : sn k (u + v) =
    (sn k u * cn k v * dn k v + sn k v * cn k u * dn k u) / (1 - k ^ 2 * sn k u ^ 2 * sn k v ^ 2) := by
  have key : ∀ t, HasDerivAt (fun t => (sn k t * cn k (u+v-t) * dn k (u+v-t)
      + sn k (u+v-t) * cn k t * dn k t) / (1 - k ^ 2 * sn k t ^ 2 * sn k (u+v-t) ^ 2)) 0 t := by
    intro t
    have hs := sn_deriv h0 h1 t
    have hc := cn_deriv h0 h1 t
    have hd := dn_deriv h0 h1 t
    have hS := rev_deriv h0 h1 (u+v) t (sn_deriv h0 h1 (u+v-t))
    have hC := rev_deriv h0 h1 (u+v) t (cn_deriv h0 h1 (u+v-t))
    have hD := rev_deriv h0 h1 (u+v) t (dn_deriv h0 h1 (u+v-t))
    have hden := (den_pos h0 h1 t (u+v-t)).ne'
    refine ((((hs.mul hC).mul hD).add ((hS.mul hc).mul hd)).div
      ((((hs.pow 2).const_mul (k^2)).mul (hS.pow 2)).const_sub 1) hden).congr_deriv ?_
    have r1 := cn_sq (k := k) t
    have r2 := dn_sq h0 h1 t
    have r3 := cn_sq (k := k) (u+v-t)
    have r4 := dn_sq h0 h1 (u+v-t)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
    generalize sn k t = s at *
    generalize cn k t = c at *
    generalize dn k t = d at *
    generalize sn k (u+v-t) = S at *
    generalize cn k (u+v-t) = C at *
    generalize dn k (u+v-t) = D at *
    rw [div_eq_zero_iff]; left
    push_cast
    linear_combination (S*k^2*s*(2*S^2*d^2 + S^2*k^2*s^2 - 1)) * r1 + (-S*s*(2*C^2*D^2 + C^2*S^2*k^2 + D^2*S^2 + S^2*k^2*s^2 - S^2*k^2 + S^2 - 1)) * r2 + (S*s*(2*D^2*d^2 - 2*D^2 + S^2*d^2*k^2 - S^2*k^2 + k^2)) * r3 + (-S*s*(S^2*d^2 - S^2 - 2*d^2 + 1)) * r4
  have := is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt) (fun t => (key t).deriv) u (u+v)
  simp only [add_sub_cancel_left, sub_self, sn_zero h0 h1, cn_zero h0 h1, dn_zero h0 h1] at this
  rw [this]; simp

lemma cn_add (u v : ℝ) : cn k (u + v) =
    (cn k u * cn k v - sn k u * dn k u * sn k v * dn k v) / (1 - k ^ 2 * sn k u ^ 2 * sn k v ^ 2) := by
  have key : ∀ t, HasDerivAt (fun t => (cn k t * cn k (u+v-t)
      - sn k t * dn k t * sn k (u+v-t) * dn k (u+v-t)) / (1 - k ^ 2 * sn k t ^ 2 * sn k (u+v-t) ^ 2)) 0 t := by
    intro t
    have hs := sn_deriv h0 h1 t
    have hc := cn_deriv h0 h1 t
    have hd := dn_deriv h0 h1 t
    have hS := rev_deriv h0 h1 (u+v) t (sn_deriv h0 h1 (u+v-t))
    have hC := rev_deriv h0 h1 (u+v) t (cn_deriv h0 h1 (u+v-t))
    have hD := rev_deriv h0 h1 (u+v) t (dn_deriv h0 h1 (u+v-t))
    have hden := (den_pos h0 h1 t (u+v-t)).ne'
    refine (((hc.mul hC).sub (((hs.mul hd).mul hS).mul hD)).div
      ((((hs.pow 2).const_mul (k^2)).mul (hS.pow 2)).const_sub 1) hden).congr_deriv ?_
    have r1 := cn_sq (k := k) t
    have r2 := dn_sq h0 h1 t
    have r3 := cn_sq (k := k) (u+v-t)
    have r4 := dn_sq h0 h1 (u+v-t)
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    generalize sn k t = s at *
    generalize cn k t = c at *
    generalize dn k t = d at *
    generalize sn k (u+v-t) = S at *
    generalize cn k (u+v-t) = C at *
    generalize dn k (u+v-t) = D at *
    rw [div_eq_zero_iff]; left
    push_cast
    linear_combination (2*C*S^2*d*k^2*s) * r1 + (-S*(2*C^2*D*c - C*D^2*S*d*s - C*S^3*d*k^2*s + C*S*d*s + D*S^2*c*k^2*s^2 + 2*D*S^2*c - D*c)) * r2 + (2*D*S*c*(d - 1)*(d + 1)) * r3 + (-C*d*s*(S^2*d^2 - S^2 - 1)) * r4
  have := is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt) (fun t => (key t).deriv) u (u+v)
  simp only [add_sub_cancel_left, sub_self, sn_zero h0 h1, cn_zero h0 h1, dn_zero h0 h1] at this
  rw [this]; simp

lemma dn_add (u v : ℝ) : dn k (u + v) =
    (dn k u * dn k v - k ^ 2 * sn k u * cn k u * sn k v * cn k v) / (1 - k ^ 2 * sn k u ^ 2 * sn k v ^ 2) := by
  have key : ∀ t, HasDerivAt (fun t => (dn k t * dn k (u+v-t)
      - k ^ 2 * sn k t * cn k t * sn k (u+v-t) * cn k (u+v-t)) / (1 - k ^ 2 * sn k t ^ 2 * sn k (u+v-t) ^ 2)) 0 t := by
    intro t
    have hs := sn_deriv h0 h1 t
    have hc := cn_deriv h0 h1 t
    have hd := dn_deriv h0 h1 t
    have hS := rev_deriv h0 h1 (u+v) t (sn_deriv h0 h1 (u+v-t))
    have hC := rev_deriv h0 h1 (u+v) t (cn_deriv h0 h1 (u+v-t))
    have hD := rev_deriv h0 h1 (u+v) t (dn_deriv h0 h1 (u+v-t))
    have hden := (den_pos h0 h1 t (u+v-t)).ne'
    refine (((hd.mul hD).sub ((((hs.const_mul (k^2)).mul hc).mul hS).mul hC)).div
      ((((hs.pow 2).const_mul (k^2)).mul (hS.pow 2)).const_sub 1) hden).congr_deriv ?_
    have r1 := cn_sq (k := k) t
    have r2 := dn_sq h0 h1 t
    have r3 := cn_sq (k := k) (u+v-t)
    have r4 := dn_sq h0 h1 (u+v-t)
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    generalize sn k t = s at *
    generalize cn k t = c at *
    generalize dn k t = d at *
    generalize sn k (u+v-t) = S at *
    generalize cn k (u+v-t) = C at *
    generalize dn k (u+v-t) = D at *
    rw [div_eq_zero_iff]; left
    push_cast
    linear_combination (-C*S*d*k^2*(S^2*k^2*s^2 + 1)) * r1 + (S*(C^2*D*S*c*k^2*s - 2*C*D^2*d - 2*C*S^2*d*k^2 + 2*C*d + D*S^3*c*k^2*s + D*S*c*k^2*s)) * r2 + (-D*c*k^2*s*(S^2*d^2 - S^2 - 1)) * r3 + (2*C*S*d*(d - 1)*(d + 1)) * r4
  have := is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt) (fun t => (key t).deriv) u (u+v)
  simp only [add_sub_cancel_left, sub_self, sn_zero h0 h1, cn_zero h0 h1, dn_zero h0 h1] at this
  rw [this]; simp

end add
end Lemniscate
end Part_J2

section Part_J3
open Real
namespace Lemniscate
variable {k : ℝ}

/-- the two auxiliary functions `cn/dn` and `1/dn` -/
noncomputable def cd (k u : ℝ) : ℝ := cn k u / dn k u
noncomputable def nd (k u : ℝ) : ℝ := 1 / dn k u
/-- `dn² b - k² cn² b sn² u` -/
noncomputable def G (k b u : ℝ) : ℝ := dn k b ^ 2 - k ^ 2 * cn k b ^ 2 * sn k u ^ 2

section
variable (h0 : 0 < k) (h1 : k < 1)
include h0 h1

lemma G_pos (b u : ℝ) : 0 < G k b u := by
  have a := sn_sq_le (k := k) u
  have r1 := cn_sq (k := k) b
  have r2 := dn_sq h0 h1 b
  have c : k^2 < 1 := by nlinarith
  have e : k ^ 2 * cn k b ^ 2 * sn k u ^ 2 ≤ k ^ 2 * cn k b ^ 2 := by
    have : 0 ≤ k ^ 2 * cn k b ^ 2 := by positivity
    nlinarith
  unfold G; nlinarith

lemma sn_sub (u v : ℝ) : sn k (u - v) =
    (sn k u * cn k v * dn k v - sn k v * cn k u * dn k u) / (1 - k ^ 2 * sn k u ^ 2 * sn k v ^ 2) := by
  rw [sub_eq_add_neg, sn_add h0 h1, sn_neg h0 h1, cn_neg h0 h1, dn_neg h0 h1]; congr 1 <;> ring
lemma cn_sub (u v : ℝ) : cn k (u - v) =
    (cn k u * cn k v + sn k u * dn k u * sn k v * dn k v) / (1 - k ^ 2 * sn k u ^ 2 * sn k v ^ 2) := by
  rw [sub_eq_add_neg, cn_add h0 h1, sn_neg h0 h1, cn_neg h0 h1, dn_neg h0 h1]; congr 1 <;> ring
lemma dn_sub (u v : ℝ) : dn k (u - v) =
    (dn k u * dn k v + k ^ 2 * sn k u * cn k u * sn k v * cn k v) / (1 - k ^ 2 * sn k u ^ 2 * sn k v ^ 2) := by
  rw [sub_eq_add_neg, dn_add h0 h1, sn_neg h0 h1, cn_neg h0 h1, dn_neg h0 h1]; congr 1 <;> ring

lemma dn_mul_dn (u b : ℝ) :
    (dn k u * dn k b - k ^ 2 * sn k u * cn k u * sn k b * cn k b) *
    (dn k u * dn k b + k ^ 2 * sn k u * cn k u * sn k b * cn k b) =
    (1 - k ^ 2 * sn k u ^ 2 * sn k b ^ 2) * G k b u := by
  have r1 := cn_sq (k := k) u
  have r2 := dn_sq h0 h1 u
  have r3 := cn_sq (k := k) b
  have r4 := dn_sq h0 h1 b
  unfold G
  generalize sn k u = S at *
  generalize cn k u = C at *
  generalize dn k u = D at *
  generalize sn k b = A at *
  generalize cn k b = B at *
  generalize dn k b = E at *
  linear_combination E^2 * r2 - k^4*S^2*A^2*B^2 * r1 + (k^2*S^2*A^2 - k^2*S^2) * r4
    + (-(k^4*S^2*A^2*(1-S^2)) + (1 - k^2*S^2*A^2)*k^2*S^2) * r3

lemma num_pos (u b : ℝ) :
    0 < dn k u * dn k b - k ^ 2 * sn k u * cn k u * sn k b * cn k b ∧
    0 < dn k u * dn k b + k ^ 2 * sn k u * cn k u * sn k b * cn k b := by
  have d := den_pos h0 h1 u b
  have a := dn_pos h0 h1 (u+b)
  have c := dn_pos h0 h1 (u-b)
  rw [dn_add h0 h1] at a
  rw [dn_sub h0 h1] at c
  exact ⟨(div_pos_iff_of_pos_right d).1 a, (div_pos_iff_of_pos_right d).1 c⟩

lemma cd_add' (u b : ℝ) : cd k (u+b) = (cn k u * cn k b - sn k u * dn k u * sn k b * dn k b) /
    (dn k u * dn k b - k ^ 2 * sn k u * cn k u * sn k b * cn k b) := by
  unfold cd; rw [cn_add h0 h1, dn_add h0 h1, div_div_div_cancel_right₀ (den_pos h0 h1 u b).ne']
lemma cd_sub' (u b : ℝ) : cd k (u-b) = (cn k u * cn k b + sn k u * dn k u * sn k b * dn k b) /
    (dn k u * dn k b + k ^ 2 * sn k u * cn k u * sn k b * cn k b) := by
  unfold cd; rw [cn_sub h0 h1, dn_sub h0 h1, div_div_div_cancel_right₀ (den_pos h0 h1 u b).ne']
lemma nd_add' (u b : ℝ) : nd k (u+b) = (1 - k ^ 2 * sn k u ^ 2 * sn k b ^ 2) /
    (dn k u * dn k b - k ^ 2 * sn k u * cn k u * sn k b * cn k b) := by
  unfold nd; rw [dn_add h0 h1, one_div_div]
lemma nd_sub' (u b : ℝ) : nd k (u-b) = (1 - k ^ 2 * sn k u ^ 2 * sn k b ^ 2) /
    (dn k u * dn k b + k ^ 2 * sn k u * cn k u * sn k b * cn k b) := by
  unfold nd; rw [dn_sub h0 h1, one_div_div]

lemma cd_sum (u b : ℝ) : cd k (u+b) + cd k (u-b) =
    2 * cn k b * dn k b * cn k u * dn k u / G k b u := by
  obtain ⟨p1, p2⟩ := num_pos h0 h1 u b
  rw [cd_add' h0 h1, cd_sub' h0 h1, div_add_div _ _ p1.ne' p2.ne', dn_mul_dn h0 h1,
    div_eq_div_iff (mul_pos (den_pos h0 h1 u b) (G_pos h0 h1 b u)).ne' (G_pos h0 h1 b u).ne']
  ring
lemma cd_diff (u b : ℝ) : cd k (u+b) - cd k (u-b) =
    -(2 * (1 - k^2) * sn k b * sn k u / G k b u) := by
  obtain ⟨p1, p2⟩ := num_pos h0 h1 u b
  rw [cd_add' h0 h1, cd_sub' h0 h1, div_sub_div _ _ p1.ne' p2.ne', dn_mul_dn h0 h1, ← neg_div,
    div_eq_div_iff (mul_pos (den_pos h0 h1 u b) (G_pos h0 h1 b u)).ne' (G_pos h0 h1 b u).ne']
  have r1 := cn_sq (k := k) u
  have r2 := dn_sq h0 h1 u
  have r3 := cn_sq (k := k) b
  have r4 := dn_sq h0 h1 b
  linear_combination G k b u * 2 * sn k b * sn k u * (k^2 * cn k b^2 * r1 + k^2*(1-sn k u^2) * r3
    - dn k b^2 * r2 - (1 - k^2*sn k u^2) * r4)
lemma nd_sum (u b : ℝ) : nd k (u+b) + nd k (u-b) = 2 * dn k b * dn k u / G k b u := by
  obtain ⟨p1, p2⟩ := num_pos h0 h1 u b
  rw [nd_add' h0 h1, nd_sub' h0 h1, div_add_div _ _ p1.ne' p2.ne', dn_mul_dn h0 h1,
    div_eq_div_iff (mul_pos (den_pos h0 h1 u b) (G_pos h0 h1 b u)).ne' (G_pos h0 h1 b u).ne']
  ring
lemma nd_diff (u b : ℝ) : nd k (u+b) - nd k (u-b) =
    2 * k^2 * sn k b * cn k b * sn k u * cn k u / G k b u := by
  obtain ⟨p1, p2⟩ := num_pos h0 h1 u b
  rw [nd_add' h0 h1, nd_sub' h0 h1, div_sub_div _ _ p1.ne' p2.ne', dn_mul_dn h0 h1,
    div_eq_div_iff (mul_pos (den_pos h0 h1 u b) (G_pos h0 h1 b u)).ne' (G_pos h0 h1 b u).ne']
  ring

/-- `dn²/G` -/
noncomputable def Fb (k b u : ℝ) : ℝ := dn k u ^ 2 / G k b u

omit h0 h1 in
lemma Fb_def (b u : ℝ) : Fb k b u = dn k u ^ 2 / G k b u := rfl

lemma Fb_pos (b u : ℝ) : 0 < Fb k b u := div_pos (pow_pos (dn_pos h0 h1 u) 2) (G_pos h0 h1 b u)

lemma G_deriv (b u : ℝ) : HasDerivAt (G k b)
    (-(2 * k^2 * cn k b^2 * sn k u * cn k u * dn k u)) u := by
  have := (((sn_deriv h0 h1 u).pow 2).const_mul (k^2 * cn k b^2)).const_sub (dn k b^2)
  refine this.congr_deriv ?_
  push_cast; ring

/-- the derivative of `Fb` telescopes -/
lemma Fb_deriv (b u : ℝ) (hb : cn k b ≠ 0) : HasDerivAt (Fb k b)
    (-(sn k b * (1-k^2) / (2 * cn k b * dn k b)) * (nd k (u+b)^2 - nd k (u-b)^2)) u := by
  have g := (G_pos h0 h1 b u).ne'
  have := ((dn_deriv h0 h1 u).pow 2).div (G_deriv h0 h1 b u) g
  refine this.congr_deriv ?_
  have e := (dn_pos h0 h1 b).ne'
  rw [show nd k (u+b)^2 - nd k (u-b)^2 = (nd k (u+b) + nd k (u-b)) * (nd k (u+b) - nd k (u-b)) by ring,
    nd_sum h0 h1, nd_diff h0 h1]
  have r2 := dn_sq h0 h1 u
  have r3 := cn_sq (k := k) b
  have r4 := dn_sq h0 h1 b
  field_simp
  simp only [Pi.pow_apply]
  have hG : G k b u = dn k b ^ 2 - k ^ 2 * cn k b ^ 2 * sn k u ^ 2 := rfl
  push_cast
  linear_combination 2 * sn k u * cn k u * dn k u * (-hG + cn k b^2 * r2 - r4 + r3)

end
end Lemniscate
end Part_J3

section Part_J4
open Real
namespace Lemniscate
variable {k : ℝ}

/-- logarithmic derivative of `Fb` -/
noncomputable def lb (k b u : ℝ) : ℝ :=
  -(2 * k^2 * sn k u * cn k u / dn k u) + 2 * k^2 * cn k b^2 * sn k u * cn k u * dn k u / G k b u

section
variable (h0 : 0 < k) (h1 : k < 1)
include h0 h1

lemma logFb_deriv (b u : ℝ) : HasDerivAt (fun u => log (Fb k b u)) (lb k b u) u := by
  have g := (G_pos h0 h1 b u).ne'
  have d := (dn_pos h0 h1 u).ne'
  have := (((dn_deriv h0 h1 u).pow 2).div (G_deriv h0 h1 b u) g).log (Fb_pos h0 h1 b u).ne'
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.div_apply, lb]
  field_simp
  push_cast; ring

/-- the second derivative of `log Fb` telescopes -/
lemma lb_deriv (b u : ℝ) : HasDerivAt (lb k b)
    (-(1 - k^2) * (nd k (u+b)^2 + nd k (u-b)^2 - 2 * nd k u^2)) u := by
  have g := (G_pos h0 h1 b u).ne'
  have d := (dn_pos h0 h1 u).ne'
  have hs := sn_deriv h0 h1 u
  have hc := cn_deriv h0 h1 u
  have hd := dn_deriv h0 h1 u
  have := (((hs.const_mul (2*k^2)).mul hc).div hd d).neg.add
    (((((hs.const_mul (2*k^2*cn k b^2)).mul hc).mul hd).div (G_deriv h0 h1 b u) g))
  have h2 := this.congr_deriv (g' := (-(1 - k^2) * (nd k (u+b)^2 + nd k (u-b)^2 - 2 * nd k u^2))) ?_
  · refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    simp only [lb, Pi.add_apply, Pi.neg_apply, Pi.div_apply, Pi.mul_apply]
  rw [show nd k (u+b)^2 + nd k (u-b)^2 = ((nd k (u+b) + nd k (u-b))^2 + (nd k (u+b) - nd k (u-b))^2)/2 by ring,
    nd_sum h0 h1, nd_diff h0 h1]
  have r1 := cn_sq (k := k) u
  have r2 := dn_sq h0 h1 u
  have r3 := cn_sq (k := k) b
  have r4 := dn_sq h0 h1 b
  simp only [Pi.mul_apply, nd]
  unfold G at *
  generalize sn k u = S at *
  generalize cn k u = C at *
  generalize dn k u = D at *
  generalize sn k b = A at *
  generalize cn k b = B at *
  generalize dn k b = E at *
  have g' : E ^ 2 - k ^ 2 * S ^ 2 * B ^ 2 ≠ 0 := by convert g using 1; ring
  field_simp
  linear_combination (-(k^2)*(A^2*B^2*D^2*S^2*k^4 - A^2*B^2*D^2*S^2*k^2 - B^4*D^4*S^2*k^2 + B^4*S^6*k^6 - B^2*D^4*E^2 - B^2*D^2*E^2*S^2*k^2 - 2*B^2*E^2*S^4*k^4 + D^2*E^4 + E^4*S^2*k^2)) * r1 + (-A^2*B^2*D^4*k^2 + A^2*B^2*D^4 + A^2*B^2*D^2*S^2*k^4 - A^2*B^2*D^2*S^2*k^2 - A^2*B^2*D^2*k^4 + 2*A^2*B^2*D^2*k^2 - A^2*B^2*D^2 + B^4*D^4 + B^4*D^2*S^2*k^4 - B^4*D^2*S^2*k^2 + B^4*D^2*k^2 - B^4*D^2 + B^4*S^6*k^6 - B^4*S^4*k^6 + B^4*S^4*k^4 - B^2*D^4*E^2 - B^2*D^2*E^2*S^2*k^2 - B^2*D^2*E^2*k^2 + B^2*D^2*E^2 - 2*B^2*E^2*S^4*k^4 + 2*B^2*E^2*S^2*k^4 - 2*B^2*E^2*S^2*k^2 + D^2*E^4 + E^4*S^2*k^2 - E^4*k^2 + E^4) * r2 + (D^2*(A^2*D^4*k^2 + A^2*D^2*k^4 - 2*A^2*D^2*k^2 - A^2*k^4 + A^2*k^2 - B^2*D^4 - B^2*D^2*k^2 + 2*B^2*D^2 + B^2*k^2 - B^2 + D^4*E^2 - D^4 + 2*D^2*E^2*k^2 - 2*D^2*E^2 - D^2*k^2 + 2*D^2 - E^2*k^2 + E^2 + k^2 - 1)) * r3 + (-D^2*(A^2*D^4 + A^2*D^2*k^2 - 2*A^2*D^2 - A^2*k^2 + A^2 - D^4 + D^2*E^2 - D^2*k^2 + 2*D^2 + k^2 - 1)) * r4

end
end Lemniscate
end Part_J4

section Part_J5
open Real
namespace Lemniscate
variable {k : ℝ}

/-- the lemniscate of Bernoulli, parametrised by Jacobi functions -/
noncomputable def x (k u : ℝ) : ℝ := sn k u / (1 + cn k u ^ 2)
noncomputable def y (k u : ℝ) : ℝ := sn k u * cn k u / (1 + cn k u ^ 2)
noncomputable def vx (k u : ℝ) : ℝ := cn k u * dn k u * (3 - cn k u ^ 2) / (1 + cn k u ^ 2) ^ 2
noncomputable def vy (k u : ℝ) : ℝ := dn k u * (3 * cn k u ^ 2 - 1) / (1 + cn k u ^ 2) ^ 2

lemma on_lemniscate (u : ℝ) : (x k u ^ 2 + y k u ^ 2) ^ 2 = x k u ^ 2 - y k u ^ 2 := by
  have r1 := cn_sq (k := k) u
  have : (1 + cn k u ^ 2) ≠ 0 := by positivity
  unfold x y
  field_simp
  linear_combination (sn k u ^ 2) * r1

noncomputable def cd1 (k u : ℝ) : ℝ := -(1 - k^2) * sn k u * nd k u ^ 2
noncomputable def nd1 (k u : ℝ) : ℝ := k^2 * sn k u * cn k u * nd k u ^ 2
noncomputable def cd2 (k u : ℝ) : ℝ := -(1 + k^2) * cd k u + 2 * k^2 * cd k u ^ 3
noncomputable def nd2 (k u : ℝ) : ℝ := (2 - k^2) * nd k u - 2 * (1 - k^2) * nd k u ^ 3

section
variable (h0 : 0 < k) (h1 : k < 1)
include h0 h1

lemma cd_deriv (u : ℝ) : HasDerivAt (cd k) (cd1 k u) u := by
  have d := (dn_pos h0 h1 u).ne'
  refine ((cn_deriv h0 h1 u).div (dn_deriv h0 h1 u) d).congr_deriv ?_
  unfold cd1 nd
  have r1 := cn_sq (k := k) u
  have r2 := dn_sq h0 h1 u
  field_simp
  linear_combination sn k u * (k^2 * r1 - r2)
lemma nd_deriv (u : ℝ) : HasDerivAt (nd k) (nd1 k u) u := by
  have d := (dn_pos h0 h1 u).ne'
  refine ((hasDerivAt_const u (1:ℝ)).div (dn_deriv h0 h1 u) d).congr_deriv ?_
  unfold nd1 nd
  field_simp; ring
lemma cd1_deriv (u : ℝ) : HasDerivAt (cd1 k) (cd2 k u) u := by
  have d := (dn_pos h0 h1 u).ne'
  refine (((sn_deriv h0 h1 u).const_mul (-(1-k^2))).mul ((nd_deriv h0 h1 u).pow 2)).congr_deriv ?_
  simp only [cd2, cd, nd1, nd, Pi.pow_apply, Nat.add_one_sub_one, pow_one]
  have r1 := cn_sq (k := k) u
  have r2 := dn_sq h0 h1 u
  field_simp
  push_cast
  generalize sn k u = S at *
  generalize cn k u = C at *
  generalize dn k u = D at *
  linear_combination (-2*k^2*C) * r1 + (2*k^2*C) * r2
lemma nd1_deriv (u : ℝ) : HasDerivAt (nd1 k) (nd2 k u) u := by
  have d := (dn_pos h0 h1 u).ne'
  refine ((((sn_deriv h0 h1 u).const_mul (k^2)).mul (cn_deriv h0 h1 u)).mul
    ((nd_deriv h0 h1 u).pow 2)).congr_deriv ?_
  simp only [nd2, nd1, nd, Pi.pow_apply, Pi.mul_apply, Nat.add_one_sub_one, pow_one]
  have r1 := cn_sq (k := k) u
  have r2 := dn_sq h0 h1 u
  field_simp
  push_cast
  generalize sn k u = S at *
  generalize cn k u = C at *
  generalize dn k u = D at *
  linear_combination (k^2*(D^2 + 2*k^2*S^2)) * r1 + (-2*k^2*S^2 + 2*k^2 - 2) * r2
lemma x_deriv (u : ℝ) : HasDerivAt (x k) (vx k u) u := by
  have q : (1 + cn k u ^ 2) ≠ 0 := by positivity
  refine ((sn_deriv h0 h1 u).div (((cn_deriv h0 h1 u).pow 2).const_add 1) q).congr_deriv ?_
  unfold vx
  have r1 := cn_sq (k := k) u
  simp only [Pi.pow_apply]
  field_simp
  push_cast
  linear_combination (2 * cn k u * dn k u) * r1
lemma y_deriv (u : ℝ) : HasDerivAt (y k) (vy k u) u := by
  have q : (1 + cn k u ^ 2) ≠ 0 := by positivity
  refine (((sn_deriv h0 h1 u).mul (cn_deriv h0 h1 u)).div
    (((cn_deriv h0 h1 u).pow 2).const_add 1) q).congr_deriv ?_
  unfold vy
  have r1 := cn_sq (k := k) u
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.add_one_sub_one, pow_one]
  field_simp
  push_cast
  linear_combination (dn k u * (cn k u^2 - 1)) * r1
end

/-- the half-shift `a` adapted to the modulus -/
structure Adapted (k a : ℝ) : Prop where
  h0 : 0 < k
  h1 : k < 1
  hs : sn k a ≠ 0
  hd : dn k a ^ 2 = 2 * (1 - k ^ 2)

namespace Adapted
variable {a : ℝ} (H : Adapted k a)
include H

lemma sA : k^2 * sn k a ^ 2 = 2 * k^2 - 1 := by
  have := dn_sq H.h0 H.h1 a; rw [H.hd] at this; linarith
lemma sB : k^2 * cn k a ^ 2 = 1 - k^2 := by
  have := cn_sq (k := k) a; rw [this]; linarith [H.sA]
lemma half : 0 < 2 * k^2 - 1 := by
  rw [← H.sA]; have := H.h0; have := H.hs; positivity
lemma p1 : 0 < 1 - k^2 := by nlinarith [H.h0, H.h1]
lemma cnz : cn k a ≠ 0 := by
  intro h; have := H.sB; rw [h] at this; linarith [H.p1]
lemma G_a (u : ℝ) : G k a u = (1 - k^2) * (1 + cn k u ^ 2) := by
  unfold G; rw [H.hd, H.sB, cn_sq]; ring

lemma x_tel (u : ℝ) : x k u = (cd k (u-a) - cd k (u+a)) / (2 * sn k a) := by
  have h := cd_diff H.h0 H.h1 u a
  have q : (1 + cn k u ^ 2) ≠ 0 := by positivity
  have := H.hs; have := H.p1.ne'
  rw [← neg_sub, h, H.G_a]; unfold x; field_simp
lemma y_tel (u : ℝ) : y k u = cn k a * (nd k (u+a) - nd k (u-a)) / (2 * sn k a) := by
  have h := nd_diff H.h0 H.h1 u a
  have q : (1 + cn k u ^ 2) ≠ 0 := by positivity
  have := H.hs; have := H.p1.ne'
  rw [h, H.G_a]; unfold y; field_simp
  linear_combination (-sn k u * cn k u) * H.sB

lemma dbl_den : k^2 * (1 - k^2 * sn k a^2 * sn k a^2) = (1 - k^2) * (4 * k^2 - 1) := by
  linear_combination (-(k^2 * sn k a^2) - (2*k^2-1)) * H.sA
lemma cn_dbl : (4 * k^2 - 1) * cn k (a+a) = 3 - 4 * k^2 := by
  have d := (den_pos H.h0 H.h1 a a).ne'
  rw [cn_add H.h0 H.h1]
  have hk := H.h0.ne'
  rw [mul_div_assoc', div_eq_iff d]
  have e := H.dbl_den; have hA := H.sA; have hB := H.sB; have hD := H.hd; have p := H.p1.ne'
  apply mul_left_cancel₀ (mul_ne_zero p (pow_ne_zero 2 hk))
  linear_combination (4*k^2-1)*(1-k^2)*(hB - k^2*sn k a^2 * hD - 2*(1-k^2)*hA) - (3-4*k^2)*(1-k^2)*e
lemma dn_dbl : (4 * k^2 - 1) * dn k (a+a) = 1 := by
  have d := (den_pos H.h0 H.h1 a a).ne'
  rw [dn_add H.h0 H.h1]
  have hk := H.h0.ne'
  rw [mul_div_assoc', div_eq_iff d]
  have e := H.dbl_den; have hA := H.sA; have hB := H.sB; have hD := H.hd; have p := H.p1.ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 hk)
  linear_combination (4*k^2-1)*(k^2*hD - k^2*cn k a^2*hA - (2*k^2-1)*hB) - e

/-- squared distance of the points with parameters `u + a` and `u - a` -/
noncomputable def R (k a u : ℝ) : ℝ := (x k (u+a) - x k (u-a))^2 + (y k (u+a) - y k (u-a))^2

lemma q41 : 0 < 4 * k^2 - 1 := by linarith [H.half]
lemma G_2a (u : ℝ) : (4*k^2-1)^2 * G k (a+a) u = 1 - k^2 * (3-4*k^2)^2 * sn k u^2 := by
  unfold G; rw [← H.cn_dbl]; linear_combination ((4*k^2-1)*dn k (a+a) + 1) * H.dn_dbl
lemma W_pos (u : ℝ) : 0 < 1 - k^2 * (3-4*k^2)^2 * sn k u^2 := by
  rw [← H.G_2a]; exact mul_pos (pow_pos H.q41 2) (G_pos H.h0 H.h1 _ _)
lemma cd_sum2 (u : ℝ) : cd k (u+a+a) + cd k (u-a-a) =
    2 * (3-4*k^2) * cn k u * dn k u / (1 - k^2 * (3-4*k^2)^2 * sn k u^2) := by
  rw [show u-a-a = u-(a+a) by ring, add_assoc, cd_sum H.h0 H.h1, div_eq_div_iff (G_pos H.h0 H.h1 _ _).ne' (H.W_pos u).ne', ← H.G_2a]
  linear_combination (2*(4*k^2-1)*dn k (a+a)*cn k u*dn k u*G k (a+a) u) * H.cn_dbl + (2*(3-4*k^2)*cn k u*dn k u*G k (a+a) u)*H.dn_dbl
lemma nd_sum2 (u : ℝ) : nd k (u+a+a) + nd k (u-a-a) =
    2 * (4*k^2-1) * dn k u / (1 - k^2 * (3-4*k^2)^2 * sn k u^2) := by
  rw [show u-a-a = u-(a+a) by ring, add_assoc, nd_sum H.h0 H.h1, div_eq_div_iff (G_pos H.h0 H.h1 _ _).ne' (H.W_pos u).ne', ← H.G_2a]
  linear_combination (2*(4*k^2-1)*dn k u*G k (a+a) u) * H.dn_dbl

lemma dx (u : ℝ) : x k (u+a) - x k (u-a) = (2*k^2-1) * cn k u * (2 * (1 + k^2*(3-4*k^2)*sn k u^2)) /
    (sn k a * dn k u * (1 - k^2 * (3-4*k^2)^2 * sn k u^2)) := by
  have h := H.cd_sum2 u
  have w := (H.W_pos u).ne'
  have d := (dn_pos H.h0 H.h1 u).ne'
  have s := H.hs
  have r2 := dn_sq H.h0 H.h1 u
  have e : x k (u+a) - x k (u-a) = (2 * cd k u - (cd k (u+a+a) + cd k (u-a-a))) / (2 * sn k a) := by
    rw [H.x_tel, H.x_tel, add_sub_cancel_right, sub_add_cancel]; ring
  rw [e, h]; unfold cd
  generalize hW : 1 - k^2 * (3-4*k^2)^2 * sn k u^2 = W at *
  field_simp
  rw [r2, ← hW]; ring
lemma dy (u : ℝ) : y k (u+a) - y k (u-a) = (2*k^2-1) * cn k a * (2 * (1 + k^2*(4*k^2-5)*sn k u^2)) /
    (sn k a * dn k u * (1 - k^2 * (3-4*k^2)^2 * sn k u^2)) := by
  have h := H.nd_sum2 u
  have w := (H.W_pos u).ne'
  have d := (dn_pos H.h0 H.h1 u).ne'
  have s := H.hs
  have r2 := dn_sq H.h0 H.h1 u
  have e : y k (u+a) - y k (u-a) = cn k a * ((nd k (u+a+a) + nd k (u-a-a)) - 2 * nd k u) / (2 * sn k a) := by
    rw [H.y_tel, H.y_tel, add_sub_cancel_right, sub_add_cancel]; ring
  rw [e, h]; unfold nd
  generalize hW : 1 - k^2 * (3-4*k^2)^2 * sn k u^2 = W at *
  field_simp
  rw [r2, ← hW]; ring

lemma R_eq (u : ℝ) : R k a u = 4 * (2*k^2-1) * dn k u^2 / (1 - k^2 * (3-4*k^2)^2 * sn k u^2) := by
  have w := (H.W_pos u).ne'
  have d := (dn_pos H.h0 H.h1 u).ne'
  have s := H.hs
  have r1 := cn_sq (k := k) u
  have r2 := dn_sq H.h0 H.h1 u
  have hA := H.sA; have hB := H.sB
  have hk := H.h0.ne'
  have key : (2*k^2-1) * (k^2 * cn k u^2 * (1 + k^2*(3-4*k^2)*sn k u^2)^2 + k^2 * cn k a^2 * (1 + k^2*(4*k^2-5)*sn k u^2)^2)
      = k^2 * sn k a^2 * (dn k u^2)^2 * (1 - k^2 * (3-4*k^2)^2 * sn k u^2) := by
    rw [hA, hB, r1, r2]; ring
  unfold R
  rw [H.dx, H.dy]
  generalize hW : 1 - k^2 * (3-4*k^2)^2 * sn k u^2 = W at *
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 2 hk)
  linear_combination (4*(2*k^2-1)) * key

/-- the force functions: `Δ/|Δ|²` in closed form -/
noncomputable def hx (k a u : ℝ) : ℝ := -(cd2 k u - (k^2-1/2) * cd k u) / sn k a
noncomputable def hy (k a u : ℝ) : ℝ := cn k a * (nd2 k u - (k^2-1/2) * nd k u) / sn k a

lemma R_pos (u : ℝ) : 0 < R k a u := by
  rw [H.R_eq]
  exact div_pos (mul_pos (mul_pos four_pos H.half) (pow_pos (dn_pos H.h0 H.h1 u) 2)) (H.W_pos u)

lemma dx_div (u : ℝ) : (x k (u+a) - x k (u-a)) / R k a u = hx k a u := by
  have w := (H.W_pos u).ne'
  have d := (dn_pos H.h0 H.h1 u).ne'
  have s := H.hs
  have p := H.half.ne'
  have r1 := cn_sq (k := k) u
  have r2 := dn_sq H.h0 H.h1 u
  rw [H.R_eq, H.dx]; unfold hx cd2 cd
  generalize 1 - k^2 * (3-4*k^2)^2 * sn k u^2 = W at *
  field_simp
  linear_combination (4*cn k u) * (4*k^2 * r1 - (4*k^2+1) * r2)
lemma dy_div (u : ℝ) : (y k (u+a) - y k (u-a)) / R k a u = hy k a u := by
  have w := (H.W_pos u).ne'
  have d := (dn_pos H.h0 H.h1 u).ne'
  have s := H.hs
  have p := H.half.ne'
  have r1 := cn_sq (k := k) u
  have r2 := dn_sq H.h0 H.h1 u
  rw [H.R_eq, H.dy]; unfold hy nd2 nd
  generalize 1 - k^2 * (3-4*k^2)^2 * sn k u^2 = W at *
  field_simp
  linear_combination (-(4*cn k a) * (5 - 4*k^2)) * r2
end Adapted
end Lemniscate
end Part_J5

section Part_J6
open Real
namespace Lemniscate
variable {k : ℝ}
namespace Adapted
variable {a : ℝ} (H : Adapted k a)
include H

lemma vsq_F (u : ℝ) : vx k u ^ 2 + vy k u ^ 2 = (1 - k^2) * Fb k a u := by
  have q : (1 + cn k u ^ 2) ≠ 0 := by positivity
  have p := H.p1.ne'
  rw [Fb_def, H.G_a]; unfold vx vy
  field_simp; ring
lemma energy (u : ℝ) : vx k u ^ 2 + vy k u ^ 2 + (k^2 - 1/2) * (x k u ^ 2 + y k u ^ 2) = 1/2 := by
  have q : (1 + cn k u ^ 2) ≠ 0 := by positivity
  have r1 := cn_sq (k := k) u
  have r2 := dn_sq H.h0 H.h1 u
  have e1 : vx k u ^ 2 + vy k u ^ 2 = dn k u ^ 2 / (1 + cn k u ^ 2) := by
    unfold vx vy; field_simp; ring
  have e2 : x k u ^ 2 + y k u ^ 2 = sn k u ^ 2 / (1 + cn k u ^ 2) := by
    unfold x y; field_simp
  rw [e1, e2]; field_simp
  linear_combination 2 * r2 - r1
lemma R_F (u : ℝ) : R k a u = 4 * (2*k^2-1) / (4*k^2-1)^2 * Fb k (a+a) u := by
  have g := (G_pos H.h0 H.h1 (a+a) u).ne'
  have q := H.q41.ne'
  rw [H.R_eq, Fb_def, ← H.G_2a]; field_simp

lemma ang (u : ℝ) : x k u * vy k u - y k u * vx k u =
    (1 - k^2) / (2 * sn k a * dn k a) * (cd k (u+a) * nd k (u+a) - cd k (u-a) * nd k (u-a)) := by
  have e : cd k (u+a) * nd k (u+a) - cd k (u-a) * nd k (u-a) =
    ((cd k (u+a) - cd k (u-a)) * (nd k (u+a) + nd k (u-a)) +
     (cd k (u+a) + cd k (u-a)) * (nd k (u+a) - nd k (u-a))) / 2 := by ring
  have q : (1 + cn k u ^ 2) ≠ 0 := by positivity
  have p := H.p1.ne'; have s := H.hs; have d := (dn_pos H.h0 H.h1 a).ne'
  have r1 := cn_sq (k := k) u
  have hB := H.sB
  rw [e, cd_diff H.h0 H.h1, cd_sum H.h0 H.h1, nd_diff H.h0 H.h1, nd_sum H.h0 H.h1, H.G_a]
  unfold x y vx vy
  field_simp
  linear_combination (-(sn k u * dn k u * (1 + cn k u^2) * cn k u^2)) * hB

/-- acceleration -/
noncomputable def ax (k a u : ℝ) : ℝ := (k^2 - 1/2) * x k u + (hx k a (u+a) - hx k a (u-a)) / 2
noncomputable def ay (k a u : ℝ) : ℝ := (k^2 - 1/2) * y k u + (hy k a (u+a) - hy k a (u-a)) / 2

lemma vx_tel (u : ℝ) : vx k u = (cd1 k (u-a) - cd1 k (u+a)) / (2 * sn k a) := by
  refine (x_deriv H.h0 H.h1 u).unique ?_
  have := (((cd_deriv H.h0 H.h1 (u-a)).comp_sub_const u a).sub
    ((cd_deriv H.h0 H.h1 (u+a)).comp_add_const u a)).div_const (2 * sn k a)
  exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall H.x_tel)
lemma vy_tel (u : ℝ) : vy k u = cn k a * (nd1 k (u+a) - nd1 k (u-a)) / (2 * sn k a) := by
  refine (y_deriv H.h0 H.h1 u).unique ?_
  have := ((((nd_deriv H.h0 H.h1 (u+a)).comp_add_const u a).sub
    ((nd_deriv H.h0 H.h1 (u-a)).comp_sub_const u a)).const_mul (cn k a)).div_const (2 * sn k a)
  exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall H.y_tel)
lemma vx_deriv (u : ℝ) : HasDerivAt (vx k) (ax k a u) u := by
  have := (((cd1_deriv H.h0 H.h1 (u-a)).comp_sub_const u a).sub
    ((cd1_deriv H.h0 H.h1 (u+a)).comp_add_const u a)).div_const (2 * sn k a)
  refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall H.vx_tel)).congr_deriv ?_
  have s := H.hs
  unfold ax hx; rw [H.x_tel]; field_simp; ring
lemma vy_deriv (u : ℝ) : HasDerivAt (vy k) (ay k a u) u := by
  have := ((((nd1_deriv H.h0 H.h1 (u+a)).comp_add_const u a).sub
    ((nd1_deriv H.h0 H.h1 (u-a)).comp_sub_const u a)).const_mul (cn k a)).div_const (2 * sn k a)
  refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall H.vy_tel)).congr_deriv ?_
  have s := H.hs
  unfold ay hy; rw [H.y_tel]; field_simp; ring
end Adapted

section
variable (h0 : 0 < k) (h1 : k < 1)
include h0 h1
lemma per_sn : Function.Periodic (sn k) (4 * K k) := fun u => by
  rw [show u + 4 * K k = u + 2 * K k + 2 * K k by ring, sn_two h0 h1, sn_two h0 h1, neg_neg]
lemma per_cn : Function.Periodic (cn k) (4 * K k) := fun u => by
  rw [show u + 4 * K k = u + 2 * K k + 2 * K k by ring, cn_two h0 h1, cn_two h0 h1, neg_neg]
lemma per_dn : Function.Periodic (dn k) (4 * K k) := fun u => by
  rw [show u + 4 * K k = u + 2 * K k + 2 * K k by ring, dn_two h0 h1, dn_two h0 h1]
end
end Lemniscate
end Part_J6

section Part_J7
open Real Finset
namespace Lemniscate
variable {k : ℝ}

/-- the parameter of body `j` at time `t`: equal time delays `4K/N` -/
noncomputable def par (k : ℝ) (N : ℕ) (t : ℝ) (j : ZMod N) : ℝ := t + j.val * (4 * K k / N)

/-- the potential: `1/4 log r²` between bodies `i` and `i+m`, and `-β r²` between all pairs -/
noncomputable def V (N m : ℕ) [NeZero N] (β : ℝ) (X Y : ZMod N → ℝ) : ℝ :=
  1/4 * ∑ i, log ((X i - X (i + m))^2 + (Y i - Y (i + m))^2)
    - β * (1/2 * ∑ i, ∑ j, ((X i - X j)^2 + (Y i - Y j)^2))

section shift
variable {N : ℕ} [NeZero N]

lemma par_add {f : ℝ → ℝ} (hf : Function.Periodic f (4 * K k)) (t : ℝ) (j : ZMod N) (q : ℕ) (s : ℝ) :
    f (par k N t (j + q) + s) = f (par k N t j + q * (4 * K k / N) + s) := by
  have hN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have e : (j + (q : ZMod N)).val = (j.val + q) % N := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have e2 := Nat.div_add_mod (j.val + q) N
  have e3 : (N:ℝ) * ((j.val + q) / N : ℕ) + ((j.val + q) % N : ℕ) = j.val + q := by exact_mod_cast e2
  have := hf.nat_mul ((j.val + q) / N) (par k N t (j + q) + s)
  rw [← this]; congr 1
  unfold par; rw [e]
  have : ((j.val + q) / N : ℕ) * (4 * K k) = (N:ℝ) * ((j.val + q) / N : ℕ) * (4 * K k / N) := by
    field_simp
  rw [this]
  linear_combination (4 * K k / N) * e3

lemma sum_shift {f : ℝ → ℝ} (hf : Function.Periodic f (4 * K k)) (t s : ℝ) (q : ℕ) :
    ∑ j : ZMod N, f (par k N t j + q * (4 * K k / N) + s) = ∑ j : ZMod N, f (par k N t j + s) := by
  simp_rw [← par_add hf]
  exact Equiv.sum_comp (Equiv.addRight (q : ZMod N)) fun j => f (par k N t j + s)

lemma par_t (t s : ℝ) (j : ZMod N) : par k N (t + s) j = par k N t j + s := by unfold par; ring

lemma par_deriv {f f' : ℝ → ℝ} (h : ∀ u, HasDerivAt f (f' u) u) (t : ℝ) (j : ZMod N) :
    HasDerivAt (fun t => f (par k N t j)) (f' (par k N t j)) t := (h _).comp_add_const t _

lemma const_of_zero {Q : ℝ → ℝ} (h : ∀ t, HasDerivAt Q 0 t) (t s : ℝ) : Q t = Q s :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t s

/-- sums over the bodies of a function with telescoping derivative are constant -/
lemma sum_const {f g : ℝ → ℝ} {c b : ℝ} {q : ℕ} (hg : Function.Periodic g (4 * K k))
    (hb : 2 * b = q * (4 * K k / N)) (h : ∀ u, HasDerivAt f (c * (g (u+b) - g (u-b))) u) (t s : ℝ) :
    ∑ j : ZMod N, f (par k N t j) = ∑ j : ZMod N, f (par k N s j) := by
  refine const_of_zero (Q := fun t => ∑ j : ZMod N, f (par k N t j)) (fun t => ?_) t s
  have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (ZMod N))) fun j _ => par_deriv (N := N) (k := k) h t j
  refine this.congr_deriv ?_
  rw [← mul_sum, sum_sub_distrib]
  have := sum_shift (N := N) hg t (-b) q
  rw [← hb] at this
  have e : ∀ j : ZMod N, par k N t j + 2 * b + -b = par k N t j + b := fun j => by ring
  simp_rw [e, ← sub_eq_add_neg] at this
  rw [this]; ring

/-- products over the bodies of `Fb` are constant -/
lemma prod_const (h0 : 0 < k) (h1 : k < 1) {b : ℝ}
    (hb : ∀ t, ∑ j : ZMod N, nd k (par k N t j + b)^2 = ∑ j : ZMod N, nd k (par k N t j)^2) (t s : ℝ) :
    ∏ j : ZMod N, Fb k b (par k N t j) = ∏ j : ZMod N, Fb k b (par k N s j) := by
  have hN : (0:ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hb' : ∀ t, ∑ j : ZMod N, nd k (par k N t j - b)^2 = ∑ j : ZMod N, nd k (par k N t j)^2 := by
    intro t
    have := hb (t - b)
    simp_rw [sub_eq_add_neg t b, par_t, neg_add_cancel_right] at this
    simp_rw [sub_eq_add_neg]; exact this.symm
  set P := fun t => ∑ j : ZMod N, log (Fb k b (par k N t j)) with hP
  set L := fun t => ∑ j : ZMod N, lb k b (par k N t j) with hL
  have dP : ∀ t, HasDerivAt P (L t) t := fun t =>
    HasDerivAt.fun_sum fun j _ => par_deriv (logFb_deriv h0 h1 b) t j
  have dL : ∀ t, HasDerivAt L 0 t := fun t => by
    refine (HasDerivAt.fun_sum fun j _ => par_deriv (lb_deriv h0 h1 b) t j).congr_deriv ?_
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, hb, hb', ← mul_sum]; ring
  have cL : ∀ t, L t = L 0 := fun t => const_of_zero dL t 0
  have dQ : ∀ t, HasDerivAt (fun t => P t - L 0 * t) 0 t := fun t => by
    refine ((dP t).sub ((hasDerivAt_id t).const_mul (L 0))).congr_deriv ?_
    rw [cL]; ring
  have hKp := K_pos h0 h1
  have per : P (4 * K k) = P 0 := by
    simp only [hP]
    refine sum_congr rfl fun j _ => ?_
    have pF : Function.Periodic (Fb k b) (4 * K k) := fun u => by
      simp only [Fb, G, per_dn h0 h1 u, per_sn h0 h1 u]
    rw [show par k N (4 * K k) j = par k N 0 j + 4 * K k by unfold par; ring, pF]
  have z : L 0 = 0 := by
    have := const_of_zero dQ (4 * K k) 0
    simp only [per] at this
    have h3 : L 0 * (4 * K k) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · linarith
  have cP : P t = P s := by
    have := const_of_zero dQ t s
    simpa [z] using this
  have pe : ∀ t, ∏ j : ZMod N, Fb k b (par k N t j) = exp (P t) := fun t => by
    simp only [hP]
    rw [exp_sum]
    exact prod_congr rfl fun j _ => (exp_log (Fb_pos h0 h1 b _)).symm
  rw [pe, pe, cP]
end shift

/-- directional derivative of the potential, general configuration -/
lemma V_deriv {N : ℕ} (m : ℕ) [NeZero N] (β : ℝ) (X Y ξ η : ZMod N → ℝ)
    (hr : ∀ i, (X i - X (i + m))^2 + (Y i - Y (i + m))^2 ≠ 0) :
    HasDerivAt (fun s : ℝ => V N m β (fun i => X i + s * ξ i) (fun i => Y i + s * η i))
      (1/2 * ∑ i, ((X i - X (i + m)) * (ξ i - ξ (i + m)) + (Y i - Y (i + m)) * (η i - η (i + m))) /
          ((X i - X (i + m))^2 + (Y i - Y (i + m))^2)
        - β * ∑ i, ∑ j, ((X i - X j) * (ξ i - ξ j) + (Y i - Y j) * (η i - η j))) 0 := by
  have d : ∀ (A : ZMod N → ℝ) (B : ZMod N → ℝ) i j,
      HasDerivAt (fun s : ℝ => ((A i + s * B i) - (A j + s * B j))^2) (2 * ((A i - A j) * (B i - B j))) 0 := by
    intro A B i j
    have l : ∀ i, HasDerivAt (fun s : ℝ => A i + s * B i) (B i) 0 := fun i => by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (B i)).const_add (A i)
    refine (((l i).sub (l j)).pow 2).congr_deriv ?_
    simp
    ring
  unfold V
  have h1 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (ZMod N))) fun i _ =>
    ((d X ξ i (i+m)).add (d Y η i (i+m))).log (by simpa using hr i)
  have h2 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (ZMod N))) fun i _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset (ZMod N))) fun j _ => (d X ξ i j).add (d Y η i j)
  refine ((h1.const_mul (1/4)).sub ((h2.const_mul (1/2)).const_mul β)).congr_deriv ?_
  simp only [Pi.add_apply, zero_mul, add_zero, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
end Lemniscate
end Part_J7

section Part_J8
open Real Finset
namespace Lemniscate
variable {k : ℝ}

/-- the paper's condition (30), (44) on the modulus, for `N` bodies and the index `m` -/
def IsModulus (k : ℝ) (N m : ℕ) : Prop :=
  0 < k ∧ k < 1 ∧ dn k ((1 + 2 * m / N) * K k) = 1 / √2

lemma am_K (h0 : 0 < k) (h1 : k < 1) : am k (K k) = π / 2 := am_F h0 h1 _

lemma sn_pos (h0 : 0 < k) (h1 : k < 1) {a : ℝ} (ha : 0 < a) (hK : a < 2 * K k) : 0 < sn k a := by
  have mono : StrictMono (am k) := by
    intro u v huv
    by_contra hc
    have := (F_mono h0 h1).monotone (not_lt.1 hc)
    rw [F_am h0 h1, F_am h0 h1] at this; linarith
  have e1 := mono ha
  have e2 := mono hK
  rw [am_zero h0 h1] at e1
  rw [← zero_add (2 * K k), am_add h0 h1, am_zero h0 h1, zero_add] at e2
  exact sin_pos_of_pos_of_lt_pi e1 e2

/-- the condition of the paper in terms of the half-shift -/
lemma dn_K_add (h0 : 0 < k) (h1 : k < 1) (a : ℝ) :
    dn k (a + K k) ^ 2 * dn k a ^ 2 = 1 - k ^ 2 := by
  have s : sn k (K k) = 1 := by simp [sn, am_K h0 h1]
  have c : cn k (K k) = 0 := by simp [cn, am_K h0 h1]
  have d := dn_sq h0 h1 (K k)
  have e := dn_sq h0 h1 a
  have p := (dn_pos h0 h1 a).ne'
  rw [s] at d
  rw [dn_add h0 h1, s, c, one_pow, mul_one, mul_zero, sub_zero, mul_one, ← e]
  field_simp
  linarith

lemma IsModulus.adapted {N m : ℕ} (H : IsModulus k N m) (hm : 0 < m) (hmN : 2 * m < N) :
    Adapted k (2 * m / N * K k) := by
  obtain ⟨h0, h1, h⟩ := H
  have hK := K_pos h0 h1
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h2 : (2 * m / N : ℝ) < 1 := by
    rw [div_lt_one hN]; exact_mod_cast hmN
  refine ⟨h0, h1, (sn_pos h0 h1 (by positivity) (by nlinarith)).ne', ?_⟩
  have := dn_K_add h0 h1 (2 * m / N * K k)
  rw [show 2 * (m:ℝ) / N * K k + K k = (1 + 2 * m / N) * K k by ring, h, div_pow, one_pow,
    sq_sqrt zero_le_two] at this
  linarith

section main
variable {N m : ℕ} [NeZero N]

/-- coordinates of body `j` at time `t` -/
noncomputable def X (k : ℝ) (N : ℕ) (j : ZMod N) (t : ℝ) : ℝ := x k (par k N t j)
noncomputable def Y (k : ℝ) (N : ℕ) (j : ZMod N) (t : ℝ) : ℝ := y k (par k N t j)

lemma per_x (h0 : 0 < k) (h1 : k < 1) : Function.Periodic (x k) (4 * K k) := fun u => by
  simp only [x, per_sn h0 h1 u, per_cn h0 h1 u]
lemma per_y (h0 : 0 < k) (h1 : k < 1) : Function.Periodic (y k) (4 * K k) := fun u => by
  simp only [y, per_sn h0 h1 u, per_cn h0 h1 u]
lemma per_cd (h0 : 0 < k) (h1 : k < 1) : Function.Periodic (cd k) (4 * K k) := fun u => by
  simp only [cd, per_dn h0 h1 u, per_cn h0 h1 u]
lemma per_nd (h0 : 0 < k) (h1 : k < 1) : Function.Periodic (nd k) (4 * K k) := fun u => by
  simp only [nd, per_dn h0 h1 u]

lemma two_a : 2 * (2 * m / N * K k) = m * (4 * K k / N) := by ring

variable (H : IsModulus k N m) (hm : 0 < m) (hmN : 2 * m < N)
include H hm hmN

lemma X_shift (j : ZMod N) (t : ℝ) :
    X k N (j + m) t = x k (par k N t j + (2 * m / N * K k) + (2 * m / N * K k)) := by
  have := par_add (per_x H.1 H.2.1) t j m 0
  rw [add_zero, add_zero] at this
  unfold X; rw [this, ← two_a]; congr 1; ring
lemma Y_shift (j : ZMod N) (t : ℝ) :
    Y k N (j + m) t = y k (par k N t j + (2 * m / N * K k) + (2 * m / N * K k)) := by
  have := par_add (per_y H.1 H.2.1) t j m 0
  rw [add_zero, add_zero] at this
  unfold Y; rw [this, ← two_a]; congr 1; ring

lemma r_eq (j : ZMod N) (t : ℝ) : (X k N j t - X k N (j+m) t)^2 + (Y k N j t - Y k N (j+m) t)^2 =
    Adapted.R k (2 * m / N * K k) (par k N t j + 2 * m / N * K k) := by
  rw [X_shift H hm hmN, Y_shift H hm hmN]
  unfold Adapted.R X Y
  rw [add_sub_cancel_right]; ring

/-- interacting bodies never collide -/
theorem no_collision (j : ZMod N) (t : ℝ) :
    0 < (X k N j t - X k N (j+m) t)^2 + (Y k N j t - Y k N (j+m) t)^2 := by
  rw [r_eq H hm hmN]; exact (H.adapted hm hmN).R_pos _

lemma tel {g : ℝ → ℝ} (hg : Function.Periodic g (4 * K k)) (t : ℝ) :
    ∑ j : ZMod N, (g (par k N t j + 2 * m / N * K k) - g (par k N t j - 2 * m / N * K k)) = 0 := by
  have := sum_shift (N := N) hg t (-(2 * m / N * K k)) m
  rw [← two_a] at this
  have e : ∀ j : ZMod N, par k N t j + 2 * (2 * m / N * K k) + -(2 * m / N * K k)
    = par k N t j + 2 * m / N * K k := fun j => by ring
  simp_rw [e, ← sub_eq_add_neg] at this
  rw [sum_sub_distrib, this, sub_self]

/-- the centre of mass is at rest at the origin -/
theorem com_x (t : ℝ) : ∑ j, X k N j t = 0 := by
  have A := H.adapted hm hmN
  have := tel H hm hmN (per_cd H.1 H.2.1) t
  have e : ∀ j, X k N j t = -(cd k (par k N t j + 2 * m / N * K k) - cd k (par k N t j - 2 * m / N * K k))
      / (2 * sn k (2 * m / N * K k)) := fun j => by unfold X; rw [A.x_tel, neg_sub]
  simp_rw [e]; rw [← sum_div, sum_neg_distrib, this]; simp
theorem com_y (t : ℝ) : ∑ j, Y k N j t = 0 := by
  have A := H.adapted hm hmN
  have := tel H hm hmN (per_nd H.1 H.2.1) t
  have e : ∀ j, Y k N j t = cn k (2 * m / N * K k) * (nd k (par k N t j + 2 * m / N * K k) - nd k (par k N t j - 2 * m / N * K k))
      / (2 * sn k (2 * m / N * K k)) := fun j => by unfold Y; rw [A.y_tel]
  simp_rw [e]; rw [← sum_div, ← mul_sum, this]; simp

lemma dX (j : ZMod N) : deriv (X k N j) = fun t => vx k (par k N t j) :=
  funext fun t => (par_deriv (x_deriv H.1 H.2.1) t j).deriv
lemma dY (j : ZMod N) : deriv (Y k N j) = fun t => vy k (par k N t j) :=
  funext fun t => (par_deriv (y_deriv H.1 H.2.1) t j).deriv
lemma ddX (j : ZMod N) (t : ℝ) : deriv (deriv (X k N j)) t =
    Adapted.ax k (2 * m / N * K k) (par k N t j) := by
  rw [dX H hm hmN]; exact (par_deriv (H.adapted hm hmN).vx_deriv t j).deriv
lemma ddY (j : ZMod N) (t : ℝ) : deriv (deriv (Y k N j)) t =
    Adapted.ay k (2 * m / N * K k) (par k N t j) := by
  rw [dY H hm hmN]; exact (par_deriv (H.adapted hm hmN).vy_deriv t j).deriv

omit H hm hmN in
lemma pair_sum (A ξ : ZMod N → ℝ) (h : ∑ j, A j = 0) :
    ∑ i, ∑ j, (A i - A j) * (ξ i - ξ j) = 2 * N * ∑ i, A i * ξ i := by
  have e : ∀ i, ∑ j, (A i - A j) * (ξ i - ξ j) = N * (A i * ξ i) - A i * ∑ j, ξ j + ∑ j, A j * ξ j := by
    intro i
    have : ∀ j, (A i - A j) * (ξ i - ξ j) = A i * ξ i - A i * ξ j - A j * ξ i + A j * ξ j := fun j => by ring
    simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h]
    simp; ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h]
  simp; ring

lemma force_sum {g : ℝ → ℝ} (hg : Function.Periodic g (4 * K k)) (t : ℝ) (D ξ : ZMod N → ℝ)
    (hD : ∀ j, D j = - g (par k N t j + 2 * m / N * K k)) :
    ∑ i, D i * (ξ i - ξ (i + m)) =
    - ∑ i, (g (par k N t i + 2 * m / N * K k) - g (par k N t i - 2 * m / N * K k)) * ξ i := by
  have e : ∑ i, g (par k N t i + 2 * m / N * K k) * ξ (i + m) =
      ∑ i, g (par k N t i - 2 * m / N * K k) * ξ i := by
    rw [← Equiv.sum_comp (Equiv.addRight (m : ZMod N)) fun i => g (par k N t i - 2 * m / N * K k) * ξ i]
    refine sum_congr rfl fun i _ => ?_
    simp only [Equiv.coe_addRight]
    rw [sub_eq_add_neg, par_add hg, ← two_a]; congr 2; ring
  simp_rw [hD, mul_sub, sub_mul, sum_sub_distrib, neg_mul, sum_neg_distrib, e]
  ring

/-- **Newton's equations**: the accelerations are minus the gradient of the potential
(all directional derivatives), with `β = (k² - 1/2)/(2N)` -/
theorem newton (t : ℝ) (ξ η : ZMod N → ℝ) :
    HasDerivAt (fun s : ℝ => V N m ((k^2 - 1/2) / (2 * N))
        (fun j => X k N j t + s * ξ j) (fun j => Y k N j t + s * η j))
      (-∑ j, (deriv (deriv (X k N j)) t * ξ j + deriv (deriv (Y k N j)) t * η j)) 0 := by
  have A := H.adapted hm hmN
  have hN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have phx : Function.Periodic (Adapted.hx k (2 * m / N * K k)) (4 * K k) := fun u => by
    simp only [Adapted.hx, cd2, per_cd H.1 H.2.1 u]
  have phy : Function.Periodic (Adapted.hy k (2 * m / N * K k)) (4 * K k) := fun u => by
    simp only [Adapted.hy, nd2, per_nd H.1 H.2.1 u]
  refine (V_deriv m _ (fun j => X k N j t) (fun j => Y k N j t) ξ η
    fun i => (no_collision H hm hmN i t).ne').congr_deriv ?_
  have fx := force_sum H hm hmN phx t
    (fun j => (X k N j t - X k N (j+m) t) / ((X k N j t - X k N (j+m) t)^2 + (Y k N j t - Y k N (j+m) t)^2)) ξ
    fun j => by
      rw [r_eq H hm hmN, X_shift H hm hmN, ← A.dx_div, add_sub_cancel_right]; unfold X; ring
  have fy := force_sum H hm hmN phy t
    (fun j => (Y k N j t - Y k N (j+m) t) / ((X k N j t - X k N (j+m) t)^2 + (Y k N j t - Y k N (j+m) t)^2)) η
    fun j => by
      rw [r_eq H hm hmN, Y_shift H hm hmN, ← A.dy_div, add_sub_cancel_right]; unfold Y; ring
  have e1 : ∀ i, ((X k N i t - X k N (i+m) t) * (ξ i - ξ (i+m)) + (Y k N i t - Y k N (i+m) t) * (η i - η (i+m)))
      / ((X k N i t - X k N (i+m) t)^2 + (Y k N i t - Y k N (i+m) t)^2) =
      (X k N i t - X k N (i+m) t) / ((X k N i t - X k N (i+m) t)^2 + (Y k N i t - Y k N (i+m) t)^2) * (ξ i - ξ (i+m))
      + (Y k N i t - Y k N (i+m) t) / ((X k N i t - X k N (i+m) t)^2 + (Y k N i t - Y k N (i+m) t)^2) * (η i - η (i+m)) :=
    fun i => by ring
  simp_rw [e1, sum_add_distrib]
  rw [fx, fy, pair_sum _ _ (com_x H hm hmN t), pair_sum _ _ (com_y H hm hmN t)]
  simp_rw [ddX H hm hmN, ddY H hm hmN, Adapted.ax, Adapted.ay]
  have e2 : ∀ (u v : ZMod N → ℝ) (ζ : ZMod N → ℝ), ∑ j, ((k^2-1/2) * u j + v j / 2) * ζ j =
      (k^2-1/2) * ∑ j, u j * ζ j + 1/2 * ∑ j, v j * ζ j := by
    intro u v ζ; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [e2, e2]
  unfold X Y
  field_simp
  ring

/-- total angular momentum vanishes -/
theorem angular_momentum (t : ℝ) :
    ∑ j, (X k N j t * deriv (Y k N j) t - Y k N j t * deriv (X k N j) t) = 0 := by
  have A := H.adapted hm hmN
  have := tel H hm hmN (g := fun u => cd k u * nd k u)
    (fun u => by simp only [per_cd H.1 H.2.1 u, per_nd H.1 H.2.1 u]) t
  simp_rw [dX H hm hmN, dY H hm hmN, X, Y, A.ang]
  rw [← mul_sum, this, mul_zero]

/-- `v² + (k² - 1/2) r² = 1/2` along the curve -/
lemma speed (j : ZMod N) (t : ℝ) : deriv (X k N j) t ^ 2 + deriv (Y k N j) t ^ 2 =
    1/2 - (k^2 - 1/2) * (X k N j t ^ 2 + Y k N j t ^ 2) := by
  rw [dX H hm hmN, dY H hm hmN]
  have := (H.adapted hm hmN).energy (par k N t j)
  unfold X Y; dsimp only; linarith

/-- the kinetic energy is constant -/
theorem kinetic (t s : ℝ) : ∑ j, (deriv (X k N j) t ^ 2 + deriv (Y k N j) t ^ 2) =
    ∑ j, (deriv (X k N j) s ^ 2 + deriv (Y k N j) s ^ 2) := by
  have A := H.adapted hm hmN
  simp_rw [dX H hm hmN, dY H hm hmN, A.vsq_F, ← mul_sum]
  refine congrArg (HMul.hMul _) ?_
  exact sum_const (k := k) (N := N) (c := -(sn k (2 * m / N * K k) * (1-k^2) / (2 * cn k (2 * m / N * K k) * dn k (2 * m / N * K k)))) (f := Fb k (2 * m / N * K k)) (b := 2 * m / N * K k) (q := m) (g := fun u => nd k u ^ 2)
    (fun u => by simp only [per_nd H.1 H.2.1 u]) (two_a (k := k) (N := N) (m := m))
    (fun u => Fb_deriv H.1 H.2.1 _ u A.cnz) t s

/-- the moment of inertia is constant -/
theorem inertia (t s : ℝ) : ∑ j, (X k N j t ^ 2 + Y k N j t ^ 2) =
    ∑ j, (X k N j s ^ 2 + Y k N j s ^ 2) := by
  have h := kinetic H hm hmN t s
  simp_rw [speed H hm hmN, sum_sub_distrib, ← mul_sum] at h
  have := (H.adapted hm hmN).half
  have h2 : k^2 - 1/2 ≠ 0 := by intro h; linarith
  exact mul_left_cancel₀ h2 (by linarith)

omit H hm hmN in
lemma pair_sq (A : ZMod N → ℝ) (h : ∑ j, A j = 0) :
    ∑ i, ∑ j, (A i - A j)^2 = 2 * N * ∑ i, A i ^ 2 := by
  have := pair_sum A A h
  simp_rw [← sq] at this; exact this

/-- the hyperradius (sum of all squared distances, over ordered pairs) is constant -/
theorem hyperradius (t s : ℝ) :
    ∑ i, ∑ j, ((X k N i t - X k N j t)^2 + (Y k N i t - Y k N j t)^2) =
    ∑ i, ∑ j, ((X k N i s - X k N j s)^2 + (Y k N i s - Y k N j s)^2) := by
  have h := inertia H hm hmN t s
  simp_rw [sum_add_distrib] at h ⊢
  rw [pair_sq _ (com_x H hm hmN t), pair_sq _ (com_y H hm hmN t), pair_sq _ (com_x H hm hmN s),
    pair_sq _ (com_y H hm hmN s)]
  linear_combination 2 * N * h

/-- the mixed quantities `J_i` equal `1/2` -/
theorem mixed (i : ZMod N) (t : ℝ) : deriv (X k N i) t ^ 2 + deriv (Y k N i) t ^ 2 +
    (k^2 - 1/2) / N^2 * (N * ∑ l, ((X k N i t - X k N l t)^2 + (Y k N i t - Y k N l t)^2)
      - 1/2 * ∑ l, ∑ n, ((X k N l t - X k N n t)^2 + (Y k N l t - Y k N n t)^2)) = 1/2 := by
  have hN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have e : ∀ (A : ZMod N → ℝ), ∑ j, A j = 0 → ∑ l, (A i - A l)^2 = N * A i ^ 2 + ∑ l, A l ^ 2 := by
    intro A h
    have : ∀ l, (A i - A l)^2 = A i ^ 2 - 2 * A i * A l + A l ^ 2 := fun l => by ring
    simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h]; simp
  rw [speed H hm hmN]
  simp_rw [sum_add_distrib]
  rw [pair_sq _ (com_x H hm hmN t), pair_sq _ (com_y H hm hmN t),
    e _ (com_x H hm hmN t), e _ (com_y H hm hmN t)]
  field_simp; ring

lemma nd_shift (t : ℝ) : ∑ j : ZMod N, nd k (par k N t j + (2 * m / N * K k + 2 * m / N * K k))^2 =
    ∑ j : ZMod N, nd k (par k N t j)^2 := by
  have pn : Function.Periodic (fun u => nd k u ^ 2) (4 * K k) := fun u => by
    simp only [per_nd H.1 H.2.1 u]
  have := sum_shift (N := N) pn t 0 m
  simp only [add_zero] at this
  rw [← this]
  refine sum_congr rfl fun j _ => ?_
  congr 3; rw [← two_a]; ring

/-- `I₁`: the product of the squared distances of interacting bodies is constant -/
theorem I1_const (t s : ℝ) :
    ∏ j, ((X k N j t - X k N (j+m) t)^2 + (Y k N j t - Y k N (j+m) t)^2) =
    ∏ j, ((X k N j s - X k N (j+m) s)^2 + (Y k N j s - Y k N (j+m) s)^2) := by
  have A := H.adapted hm hmN
  simp_rw [r_eq H hm hmN, A.R_F, prod_mul_distrib, ← par_t]
  refine congrArg (HMul.hMul _) ?_
  exact prod_const H.1 H.2.1 (b := 2 * m / N * K k + 2 * m / N * K k) (k := k) (N := N) (nd_shift H hm hmN) _ _

/-- `I₂`: the sum of the squared distances of interacting bodies is constant -/
theorem I2_const (h4 : 4 * m ≠ N) (t s : ℝ) :
    ∑ j, ((X k N j t - X k N (j+m) t)^2 + (Y k N j t - Y k N (j+m) t)^2) =
    ∑ j, ((X k N j s - X k N (j+m) s)^2 + (Y k N j s - Y k N (j+m) s)^2) := by
  have A := H.adapted hm hmN
  have hN : (0:ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hK := K_pos H.1 H.2.1
  simp_rw [r_eq H hm hmN, A.R_F, ← mul_sum, ← par_t]
  refine congrArg (HMul.hMul _) ?_
  refine sum_const (k := k) (N := N) (c := -(sn k (2 * m / N * K k + 2 * m / N * K k) * (1-k^2) / (2 * cn k (2 * m / N * K k + 2 * m / N * K k) * dn k (2 * m / N * K k + 2 * m / N * K k)))) (f := Fb k (2 * m / N * K k + 2 * m / N * K k)) (b := 2 * m / N * K k + 2 * m / N * K k)
    (q := 2 * m) (g := fun u => nd k u ^ 2) (fun u => by simp only [per_nd H.1 H.2.1 u])
    (by push_cast; ring) (fun u => Fb_deriv H.1 H.2.1 _ u ?_) _ _
  -- `cn (2a) ≠ 0`
  intro hc
  apply h4
  have h34 := A.cn_dbl
  rw [hc, mul_zero] at h34
  -- then `dn(2a)² = 1 - k²`, `sn(2a)² = 1`; use `am`
  have hs := cn_sq (k := k) (2 * m / N * K k + 2 * m / N * K k)
  have hlt : (2 * m / N : ℝ) < 1 := by rw [div_lt_one hN]; exact_mod_cast hmN
  have hpos : (0:ℝ) < 2 * m / N := by have : (0:ℝ) < m := by exact_mod_cast hm
                                      positivity
  have mono : StrictMono (am k) := by
    intro u v huv
    by_contra hc
    have := (F_mono H.1 H.2.1).monotone (not_lt.1 hc)
    rw [F_am H.1 H.2.1, F_am H.1 H.2.1] at this; linarith
  have hb1 : 0 < am k (2 * m / N * K k + 2 * m / N * K k) := by
    rw [← am_zero H.1 H.2.1]; exact mono (by positivity)
  have hb2 : am k (2 * m / N * K k + 2 * m / N * K k) < π := by
    have := mono (show 2 * m / N * K k + 2 * m / N * K k < 0 + 2 * K k by nlinarith)
    rwa [am_add H.1 H.2.1, am_zero H.1 H.2.1, zero_add] at this
  have heq : am k (2 * m / N * K k + 2 * m / N * K k) = π / 2 := by
    apply injOn_cos ⟨hb1.le, hb2.le⟩ ⟨by positivity, by linarith [pi_pos]⟩
    rw [cos_pi_div_two]; exact hc
  rw [← am_K H.1 H.2.1] at heq
  have := mono.injective heq
  have h5 : (2 * m / N + 2 * m / N : ℝ) = 1 := by
    apply mul_right_cancel₀ hK.ne'; linarith
  field_simp at h5
  have h6 : (4 * m : ℝ) = N := by linarith
  exact_mod_cast h6

/-- the conjecture on `T̃`: for odd `N` the product of the squared velocities is constant -/
theorem speed_product (hodd : Odd N) (t s : ℝ) :
    ∏ j, (deriv (X k N j) t ^ 2 + deriv (Y k N j) t ^ 2) =
    ∏ j, (deriv (X k N j) s ^ 2 + deriv (Y k N j) s ^ 2) := by
  have A := H.adapted hm hmN
  have hN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  simp_rw [dX H hm hmN, dY H hm hmN, A.vsq_F, prod_mul_distrib]
  refine congrArg (HMul.hMul _) ?_
  refine prod_const (k := k) (N := N) H.1 H.2.1 (b := 2 * m / N * K k) (fun t => ?_) t s
  have pn : Function.Periodic (fun u => nd k u ^ 2) (4 * K k) := fun u => by
    simp only [per_nd H.1 H.2.1 u]
  rcases Nat.even_or_odd m with ⟨q, hq⟩ | hmo
  · have := sum_shift (N := N) pn t 0 q
    simp only [add_zero] at this
    rw [← this]
    refine sum_congr rfl fun j _ => ?_
    rw [hq]; push_cast; congr 3; ring
  · obtain ⟨q, hq⟩ := hmo.add_odd hodd
    have := sum_shift (N := N) pn t 0 q
    simp only [add_zero] at this
    rw [← this]
    refine sum_congr rfl fun j _ => ?_
    have h2 : nd k (par k N t j + 2 * m / N * K k) = nd k (par k N t j + 2 * m / N * K k + 2 * K k) := by
      simp only [nd, dn_two H.1 H.2.1]
    rw [h2]; congr 2
    have : (m:ℝ) + N = q + q := by exact_mod_cast hq
    field_simp
    linear_combination (2 * K k) * this
end main
end Lemniscate
end Part_J8

section Part_J9
open Real Set MeasureTheory intervalIntegral
namespace Lemniscate
variable {k : ℝ}

lemma inv_sqrt_two_sq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, sq_sqrt zero_le_two]

lemma am_mono (h0 : 0 < k) (h1 : k < 1) : StrictMono (am k) := by
  intro u v huv
  by_contra hc
  have := (F_mono h0 h1).monotone (not_lt.1 hc)
  rw [F_am h0 h1, F_am h0 h1] at this; linarith

/-! ### Existence of the modulus -/

lemma K_large {M : ℝ} (h0 : 0 < k) (h1 : k < 1) (hk : √(1 - k^2) = exp (-M)) : M ≤ K k := by
  obtain ⟨e, he⟩ : ∃ e, e = exp (-M) := ⟨_, rfl⟩
  rw [← he] at hk
  have e0 : 0 < e := he ▸ exp_pos _
  have e2 : e ^ 2 = 1 - k^2 := by rw [← hk, sq_sqrt (by nlinarith)]
  have hpos : ∀ θ ∈ uIcc (0:ℝ) (π/2), 0 < e + (π/2 - θ) := by
    intro θ hθ; rw [uIcc_of_le (by positivity)] at hθ; linarith [hθ.2]
  have d : ∀ θ ∈ uIcc (0:ℝ) (π/2), HasDerivAt (fun θ => -log (e + (π/2 - θ))) ((e + (π/2 - θ))⁻¹) θ := by
    intro θ hθ
    have := ((((hasDerivAt_id θ).const_sub (π/2)).const_add e).log (hpos θ hθ).ne').neg
    refine this.congr_deriv ?_
    simp [neg_div]
  have ci : IntervalIntegrable (fun θ => (e + (π/2 - θ))⁻¹) volume 0 (π/2) := by
    apply ContinuousOn.intervalIntegrable
    have c : Continuous (fun θ : ℝ => e + (π/2 - θ)) := by fun_prop
    exact ContinuousOn.inv₀ c.continuousOn fun θ hθ => (hpos θ hθ).ne'
  have I := integral_eq_sub_of_hasDerivAt d ci
  have L : ∫ θ in (0:ℝ)..(π/2), (e + (π/2 - θ))⁻¹ ≤ K k := by
    change _ ≤ ∫ θ in (0:ℝ)..(π/2), wt k θ
    refine integral_mono_on (by positivity) ci ((wt_cont h0 h1).intervalIntegrable _ _) fun θ hθ => ?_
    have h2 : 0 ≤ π/2 - θ := by linarith [hθ.2]
    refine inv_anti₀ (sqrt_pos.2 (rad_pos h0 h1 θ)) ?_
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have c1 : cos θ ≤ π/2 - θ := by rw [← sin_pi_div_two_sub]; exact sin_le h2
    have c0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have c2 : cos θ ^ 2 ≤ (π/2 - θ)^2 := by gcongr
    have s := sin_sq_add_cos_sq θ
    have : k^2 * cos θ ^2 ≤ cos θ ^ 2 := by nlinarith [sq_nonneg (cos θ)]
    nlinarith [mul_nonneg e0.le h2]
  rw [I] at L
  simp only [sub_self, add_zero, sub_zero] at L
  have l1 : log e = -M := by rw [he, log_exp]
  have l2 : 0 ≤ log (e + π/2) := log_nonneg (by linarith [pi_gt_three])
  rw [l1] at L; linarith

/-- the amplitude attached to the modulus -/
noncomputable def ph (k : ℝ) : ℝ := arcsin (√(2*k^2-1) / k)

lemma sin_ph (h0 : 0 < k) (h1 : k ≤ 1) : sin (ph k) = √(2*k^2-1) / k := by
  apply sin_arcsin
  · have : 0 ≤ √(2*k^2-1) / k := by positivity
    linarith
  · rw [div_le_one h0]; exact sqrt_le_iff.2 ⟨h0.le, by nlinarith⟩

lemma gap (h0 : 1/2 ≤ k) (h2 : 1 ≤ 2 * k^2) (h1 : k < 1) : K k - F k (ph k) ≤ π := by
  have hk : 0 < k := by linarith
  have hp : 0 < 1 - k^2 := by nlinarith
  have p1 : ph k ≤ π/2 := arcsin_le_pi_div_two _
  have p0 : -(π/2) ≤ ph k := neg_pi_div_two_le_arcsin _
  have pn : 0 ≤ ph k := arcsin_nonneg.2 (by positivity)
  have ii := fun a b => (wt_cont hk h1).intervalIntegrable (μ := volume) a b
  have e : K k - F k (ph k) = ∫ θ in (ph k)..(π/2), wt k θ := integral_interval_sub_left (ii _ _) (ii _ _)
  have s0 : 0 < √(1-k^2) := sqrt_pos.2 hp
  have b : ∫ θ in (ph k)..(π/2), wt k θ ≤ ∫ θ in (ph k)..(π/2), (√(1-k^2))⁻¹ := by
    refine integral_mono_on p1 (ii _ _) (by simp) fun θ _ => ?_
    refine inv_anti₀ s0 (sqrt_le_sqrt ?_)
    nlinarith [sin_sq_le_one θ, sq_nonneg k]
  rw [intervalIntegral.integral_const, smul_eq_mul] at b
  have c : cos (ph k) = √(1-k^2) / k := by
    have h : cos (ph k) ^ 2 = (√(1-k^2) / k)^2 := by
      rw [cos_sq', sin_ph hk h1.le, div_pow, div_pow, sq_sqrt (by linarith), sq_sqrt hp.le]
      field_simp; ring
    exact (pow_left_inj₀ (cos_nonneg_of_mem_Icc ⟨p0, p1⟩) (by positivity) two_ne_zero).1 h
  have j := mul_le_sin (x := π/2 - ph k) (by linarith) (by linarith)
  rw [sin_pi_div_two_sub, c] at j
  rw [e]
  refine b.trans ?_
  have j2 : π/2 - ph k ≤ π * √(1-k^2) := by
    have : √(1-k^2) / k ≤ 2 * √(1-k^2) := by
      rw [div_le_iff₀ hk]; nlinarith
    have h3 := j.trans this
    have hpi := pi_pos
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ π/2 by positivity)
    have h5 : π/2 * (2/π * (π/2 - ph k)) = π/2 - ph k := by field_simp
    rw [h5] at h4; linarith
  rw [← div_eq_mul_inv, div_le_iff₀ s0]; exact j2

/-- For every `r` in `(0,1)` there is a modulus `k` in `(1/√2, 1)` with `dn((1+r)K) = 1/√2`. -/
theorem exists_modulus {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    ∃ k, 1/√2 < k ∧ k < 1 ∧ dn k ((1 + r) * K k) = 1/√2 := by
  set M := 2 * π / (1 - r) with hM
  have hr : 0 < 1 - r := by linarith
  have M1 : 2 * π ≤ M := by
    rw [hM, le_div_iff₀ hr]; nlinarith [pi_pos]
  have M0 : 0 < M := by linarith [pi_pos]
  set k1 := √(1 - exp (-M)^2) with hk1
  have ex0 := exp_pos (-M)
  have ex1 : exp (-M) < 1/2 := by
    have a1 : exp (-M) ≤ exp (-1) := exp_le_exp.2 (by linarith [pi_gt_three])
    have a2 := exp_one_gt_d9
    have a3 : exp (-1) < 1/2 := by
      rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]; linarith
    linarith
  have k1sq : k1^2 = 1 - exp (-M)^2 := sq_sqrt (by nlinarith)
  have k10 : 0 < k1 := sqrt_pos.2 (by nlinarith)
  have k11 : k1 < 1 := by nlinarith
  set k0 : ℝ := 1/√2 with hk0
  have k0sq : k0^2 = 1/2 := inv_sqrt_two_sq
  have k00 : 0 < k0 := by positivity
  have k01 : k0 < k1 := by nlinarith
  -- clipped integrand
  let c : ℝ → ℝ := fun k => max 0 (min k k1)
  have cc : Continuous c := by fun_prop
  have cb : ∀ k, 0 ≤ c k ∧ c k ≤ k1 := fun k => ⟨le_max_left _ _, max_le k10.le (min_le_right _ _)⟩
  have ce : ∀ k ∈ Icc k0 k1, c k = k := fun k hk => by
    simp only [c]; rw [min_eq_left hk.2, max_eq_right (k00.le.trans hk.1)]
  have cw : Continuous (Function.uncurry fun k θ => wt (c k) θ) := by
    unfold wt Function.uncurry
    refine Continuous.inv₀ (by fun_prop) fun p => ?_
    refine (sqrt_pos.2 ?_).ne'
    have := cb p.1
    have h1 : c p.1 ^ 2 ≤ k1^2 := by nlinarith [this.1, this.2]
    have h2 := sin_sq_le_one p.2
    nlinarith [sq_nonneg (c p.1), sq_nonneg (sin p.2)]
  have cF : Continuous (fun p : ℝ × ℝ => F (c p.1) p.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous cw
  let g : ℝ → ℝ := fun k => F (c k) (ph k) - r * F (c k) (π/2)
  have cg : ContinuousOn g (Icc k0 k1) := by
    have cph : ContinuousOn ph (Icc k0 k1) := by
      unfold ph
      refine continuous_arcsin.comp_continuousOn (ContinuousOn.div (by fun_prop) continuousOn_id
        fun k hk => (k00.trans_le hk.1).ne')
    refine ContinuousOn.sub ?_ (ContinuousOn.mul continuousOn_const ?_)
    · have := cF.comp_continuousOn (f := fun k => (k, ph k)) (s := Icc k0 k1) (continuousOn_id.prodMk cph)
      exact this
    · have : Continuous (fun k => F (c k) (π/2)) :=
        cF.comp (f := fun k : ℝ => (k, π/2)) (continuous_id.prodMk continuous_const)
      exact this.continuousOn
  have m0 : k0 ∈ Icc k0 k1 := ⟨le_rfl, k01.le⟩
  have m1 : k1 ∈ Icc k0 k1 := ⟨k01.le, le_rfl⟩
  have g0 : g k0 < 0 := by
    simp only [g]; rw [ce _ m0]
    have : ph k0 = 0 := by unfold ph; rw [k0sq]; norm_num
    rw [this, F_zero]
    have := K_pos k00 (k01.trans k11)
    unfold K at this
    nlinarith
  have g1 : 0 < g k1 := by
    simp only [g]; rw [ce _ m1]
    have a := gap (k := k1) (by nlinarith) (by nlinarith) k11
    have b := K_large k10 k11 (by rw [k1sq, sub_sub_cancel, sqrt_sq ex0.le])
    have d : (1-r) * M = 2 * π := by rw [hM]; field_simp
    have e : (1-r) * M ≤ (1-r) * K k1 := mul_le_mul_of_nonneg_left b hr.le
    change 0 < F k1 (ph k1) - r * K k1
    nlinarith [pi_pos]
  obtain ⟨k, hk, hgk⟩ := intermediate_value_Icc k01.le cg ⟨g0.le, g1.le⟩
  simp only [g] at hgk
  rw [ce _ hk] at hgk
  have hk0' : k0 < k := lt_of_le_of_ne hk.1 (by
    rintro rfl
    simp only [g] at g0; rw [ce _ hk] at g0; linarith)
  have hkp := k00.trans hk0'
  have hk1' := hk.2.trans_lt k11
  refine ⟨k, hk0', hk1', ?_⟩
  have ha : r * K k = F k (ph k) := by unfold K; linarith
  have hd := dn_K_add hkp hk1' (r * K k)
  have hs := dn_sq hkp hk1' (r * K k)
  have hs2 : sn k (r * K k) = √(2*k^2-1)/k := by
    rw [ha]; unfold sn; rw [am_F hkp hk1', sin_ph hkp hk1'.le]
  have h2 : 1 / 2 < k^2 := by rw [← k0sq]; nlinarith
  rw [hs2, div_pow, sq_sqrt (by linarith)] at hs
  have hs3 : dn k (r * K k)^2 = 2 * (1 - k^2) := by rw [hs]; field_simp; ring
  rw [hs3] at hd
  have hp : (1 - k^2) ≠ 0 := by nlinarith
  have hf : dn k (r * K k + K k)^2 = 1/2 := by
    apply mul_right_cancel₀ hp; linarith
  rw [show (1 + r) * K k = r * K k + K k by ring]
  refine (pow_left_inj₀ (dn_pos hkp hk1' _).le (by positivity) two_ne_zero).1 ?_
  rw [hf, k0sq]

/-! ### Uniqueness and ordering of the moduli -/

/-- `K - a` as an integral over a fixed interval -/
lemma comp_int (h0 : 0 < k) (h1 : k < 1) {b : ℝ} (b0 : 0 < b) (bK : b < K k) (hb : dn k b = 1/√2) :
    1/2 < k^2 ∧ b = ∫ t in (0:ℝ)..(π/4), (√(k^2 - sin t ^ 2))⁻¹ := by
  have a0 := am_mono h0 h1 b0
  have a1 := am_mono h0 h1 bK
  rw [am_zero h0 h1] at a0
  rw [am_K h0 h1] at a1
  have d := dn_sq h0 h1 b
  rw [hb, inv_sqrt_two_sq] at d
  have s0 : 0 < sn k b := sin_pos_of_pos_of_lt_pi a0 (by linarith [pi_pos])
  have c0 : 0 < cn k b := cos_pos_of_mem_Ioo ⟨by linarith, a1⟩
  have c := cn_sq (k := k) b
  have hk : 1/2 < k^2 := by nlinarith [sq_nonneg k, pow_pos c0 2, pow_pos h0 2, mul_pos (pow_pos h0 2) (pow_pos c0 2)]
  refine ⟨hk, ?_⟩
  have sq4 : ∀ t ∈ uIcc (0:ℝ) (π/4), 0 ≤ sin t ∧ sin t ^ 2 ≤ 1/2 ∧ 0 < cos t := by
    intro t ht
    rw [uIcc_of_le (by positivity)] at ht
    have s0 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
    refine ⟨s0, ?_, cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_pos]⟩⟩
    have : sin t ≤ sin (π/4) := sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, pi_pos]) (by linarith [pi_pos]) ht.2
    calc sin t ^ 2 ≤ sin (π/4)^2 := by gcongr
      _ = 1/2 := by rw [sin_pi_div_four, div_pow, sq_sqrt zero_le_two]; norm_num
  have der : ∀ t ∈ uIcc (0:ℝ) (π/4), HasDerivAt (fun t => F k (arcsin (sin t / k))) ((√(k^2 - sin t ^ 2))⁻¹) t := by
    intro t ht
    obtain ⟨p1, p2, p3⟩ := sq4 t ht
    have q : sin t < k := by nlinarith
    have q1 : sin t / k < 1 := (div_lt_one h0).2 q
    have q2 : 0 ≤ sin t / k := by positivity
    have i1 : HasDerivAt (fun t => sin t / k) (cos t / k) t := (hasDerivAt_sin t).div_const k
    have i2 : HasDerivAt (fun t => arcsin (sin t / k)) (1 / √(1 - (sin t / k)^2) * (cos t / k)) t :=
      HasDerivAt.comp (h₂ := arcsin) (h := fun t => sin t / k) t (hasDerivAt_arcsin (by linarith) q1.ne) i1
    have h : HasDerivAt (fun t => F k (arcsin (sin t / k)))
        (wt k (arcsin (sin t / k)) * (1 / √(1 - (sin t / k)^2) * (cos t / k))) t :=
      HasDerivAt.comp (h₂ := F k) (h := fun t => arcsin (sin t / k)) t (F_deriv h0 h1 _) i2
    refine h.congr_deriv ?_
    unfold wt
    rw [sin_arcsin (by linarith) q1.le]
    have e1 : 1 - k^2 * (sin t / k)^2 = cos t ^ 2 := by rw [cos_sq']; field_simp
    have e2 : 1 - (sin t / k)^2 = (k^2 - sin t ^2) / k^2 := by field_simp
    rw [e1, e2, sqrt_sq p3.le, sqrt_div (by nlinarith), sqrt_sq h0.le]
    have : √(k^2 - sin t ^ 2) ≠ 0 := (sqrt_pos.2 (by nlinarith)).ne'
    field_simp
  have ci : IntervalIntegrable (fun t => (√(k^2 - sin t ^ 2))⁻¹) volume 0 (π/4) := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => (sqrt_pos.2 ?_).ne'
    linarith [(sq4 t ht).2.1]
  rw [integral_eq_sub_of_hasDerivAt der ci]
  simp only [sin_zero, zero_div, arcsin_zero, F_zero, sub_zero]
  have e : sin (π/4) / k = sn k b := by
    refine (pow_left_inj₀ (div_nonneg (sq4 _ right_mem_uIcc).1 h0.le) s0.le two_ne_zero).1 ?_
    rw [div_pow, sin_pi_div_four, div_pow, sq_sqrt zero_le_two]
    field_simp; linarith
  rw [e]; unfold sn
  rw [arcsin_sin (by linarith [pi_pos]) a1.le, F_am h0 h1]

lemma K_mono {k k' : ℝ} (h0 : 0 < k) (h : k ≤ k') (h1 : k' < 1) : K k ≤ K k' := by
  refine integral_mono_on (by positivity) ((wt_cont h0 (h.trans_lt h1)).intervalIntegrable _ _)
    ((wt_cont (h0.trans_le h) h1).intervalIntegrable _ _) fun θ _ => ?_
  refine inv_anti₀ (sqrt_pos.2 (rad_pos (h0.trans_le h) h1 θ)) (sqrt_le_sqrt ?_)
  have : k^2 ≤ k'^2 := by gcongr
  nlinarith [sq_nonneg (sin θ)]

lemma one_sub_mul_K_anti {k k' r r' : ℝ} (hk : 0 < k) (hk1 : k < 1) (hk' : 0 < k') (hk1' : k' < 1)
    (r0 : 0 < r) (r1 : r < 1) (r0' : 0 < r') (r1' : r' < 1)
    (h : dn k ((1 + r) * K k) = 1/√2) (h' : dn k' ((1 + r') * K k') = 1/√2) (hkk : k ≤ k') :
    (1 - r') * K k' ≤ (1 - r) * K k := by
  have aux : ∀ {k r : ℝ}, 0 < k → k < 1 → 0 < r → r < 1 → dn k ((1 + r) * K k) = 1/√2 →
      1/2 < k^2 ∧ (1 - r) * K k = ∫ t in (0:ℝ)..(π/4), (√(k^2 - sin t ^ 2))⁻¹ := by
    intro k r a1 a2 a3 a4 a5
    have hK := K_pos a1 a2
    refine comp_int a1 a2 (by nlinarith) (by nlinarith) ?_
    rw [← a5, ← dn_neg a1 a2 ((1+r) * K k), ← dn_two a1 a2 (-((1+r) * K k))]
    exact congrArg (dn k) (by ring)
  obtain ⟨p, e⟩ := aux hk hk1 r0 r1 h
  obtain ⟨p', e'⟩ := aux hk' hk1' r0' r1' h'
  have s4 : ∀ t ∈ Icc (0:ℝ) (π/4), sin t ^ 2 ≤ 1/2 := by
    intro t ht
    have s0 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
    have : sin t ≤ sin (π/4) := sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, pi_pos]) (by linarith [pi_pos]) ht.2
    calc sin t ^ 2 ≤ sin (π/4)^2 := by gcongr
      _ = 1/2 := by rw [sin_pi_div_four, div_pow, sq_sqrt zero_le_two]; norm_num
  have ci : ∀ k : ℝ, 1/2 < k^2 → IntervalIntegrable (fun t => (√(k^2 - sin t ^ 2))⁻¹) volume 0 (π/4) := by
    intro k hk
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => (sqrt_pos.2 ?_).ne'
    rw [uIcc_of_le (by positivity)] at ht
    linarith [s4 t ht]
  rw [e, e']
  refine integral_mono_on (by positivity) (ci _ p') (ci _ p) fun t ht => ?_
  refine inv_anti₀ (sqrt_pos.2 (by linarith [s4 t ht])) (sqrt_le_sqrt ?_)
  have : k^2 ≤ k'^2 := by gcongr
  linarith

/-- larger moduli belong to larger shifts -/
theorem modulus_mono {k k' r r' : ℝ} (hk : 0 < k) (hk1 : k < 1) (hk' : 0 < k') (hk1' : k' < 1)
    (r0 : 0 < r) (r1 : r < 1) (r0' : 0 < r') (r1' : r' < 1)
    (h : dn k ((1 + r) * K k) = 1/√2) (h' : dn k' ((1 + r') * K k') = 1/√2) (hkk : k ≤ k') : r ≤ r' := by
  have m := one_sub_mul_K_anti hk hk1 hk' hk1' r0 r1 r0' r1' h h' hkk
  have mK := K_mono hk hkk hk1'
  have := K_pos hk hk1
  by_contra hc
  push Not at hc
  nlinarith

/-- **The moduli of the paper**: for each `N` and `0 < m < N/2` there is one. -/
theorem exists_isModulus {N m : ℕ} (hm : 0 < m) (hmN : 2 * m < N) :
    ∃ k, 1/√2 < k ∧ IsModulus k N m := by
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨k, a, b, c⟩ := exists_modulus (r := 2 * m / N) (by positivity)
    (by rw [div_lt_one hN]; exact_mod_cast hmN)
  exact ⟨k, a, lt_trans (by positivity) a, b, c⟩

/-- they are ordered as in the paper: `k_1 < k_2 < ...` -/
theorem isModulus_strictMono {N m m' : ℕ} {k k' : ℝ} (hm : 0 < m) (hmm : m < m') (hmN : 2 * m' < N)
    (H : IsModulus k N m) (H' : IsModulus k' N m') : k < k' := by
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (m:ℝ) < m' := by exact_mod_cast hmm
  have hm2 : 2 * (m':ℝ) < N := by exact_mod_cast hmN
  by_contra hc
  have := modulus_mono (r := 2 * m' / N) (r' := 2 * m / N) H'.1 H'.2.1 H.1 H.2.1
    (by have := hm0.trans hm1; positivity) (by rwa [div_lt_one hN]) (by positivity)
    (by rw [div_lt_one hN]; linarith) H'.2.2 H.2.2 (not_lt.1 hc)
  rw [div_le_div_iff_of_pos_right hN] at this
  linarith
end Lemniscate
end Part_J9

section Part_J10
open Real Set MeasureTheory intervalIntegral
namespace Lemniscate
variable {k : ℝ}

lemma K_strict {k k' : ℝ} (h0 : 0 < k) (h : k < k') (h1 : k' < 1) : K k < K k' := by
  have hk : k^2 < k'^2 := by gcongr
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
    (wt_cont h0 (h.trans h1)).continuousOn (wt_cont (h0.trans h) h1).continuousOn (fun θ _ => ?_)
    ⟨π/2, ⟨by positivity, le_rfl⟩, ?_⟩
  · refine inv_anti₀ (sqrt_pos.2 (rad_pos (h0.trans h) h1 θ)) (sqrt_le_sqrt ?_)
    nlinarith [sq_nonneg (sin θ)]
  · refine inv_strictAnti₀ (sqrt_pos.2 (rad_pos (h0.trans h) h1 _)) (sqrt_lt_sqrt (rad_pos (h0.trans h) h1 _).le ?_)
    rw [sin_pi_div_two]; linarith

/-- For every `N` and `0 < m < N/2` there is exactly one modulus. -/
theorem existsUnique_isModulus {N m : ℕ} (hm : 0 < m) (hmN : 2 * m < N) : ∃! k, IsModulus k N m := by
  obtain ⟨k, _, hk⟩ := exists_isModulus hm hmN
  refine ⟨k, hk, ?_⟩
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have r0 : (0:ℝ) < 2 * m / N := by positivity
  have r1 : (2 * m / N : ℝ) < 1 := by rw [div_lt_one hN]; exact_mod_cast hmN
  have key : ∀ {k k' : ℝ}, IsModulus k N m → IsModulus k' N m → ¬ k < k' := by
    intro k k' H H' hlt
    have m := one_sub_mul_K_anti H.1 H.2.1 H'.1 H'.2.1 r0 r1 r0 r1 H.2.2 H'.2.2 hlt.le
    have s := K_strict H.1 hlt H'.2.1
    have := mul_lt_mul_of_pos_left s (sub_pos.2 r1)
    linarith
  intro k' hk'
  exact le_antisymm (not_lt.1 (key hk hk')) (not_lt.1 (key hk' hk))

/-- **Main theorem.** For odd `N = 2n+1` and `1 ≤ m ≤ n` there is exactly one modulus `k` satisfying
the condition of Lopez Vieyra and Turbiner. For it the `N` bodies, equally spaced in time on the
lemniscate, solve Newton's equations for the potential
`V = 1/4 ∑ log r²(i,i+m) - β ∑_{i<j} r²(i,j)`, `β = (k² - 1/2)/(2N)`, and all the quantities
in their conjecture are constants of the motion. -/
theorem main {N m : ℕ} [NeZero N] (hodd : Odd N) (hm : 0 < m) (hmN : 2 * m < N) :
    ∃! k, IsModulus k N m ∧
      -- the bodies move on the lemniscate, and interacting bodies never collide
      (∀ j t, (X k N j t ^ 2 + Y k N j t ^ 2) ^ 2 = X k N j t ^ 2 - Y k N j t ^ 2) ∧
      (∀ j t, 0 < (X k N j t - X k N (j+m) t)^2 + (Y k N j t - Y k N (j+m) t)^2) ∧
      -- Newton's equations
      (∀ t (ξ η : ZMod N → ℝ), HasDerivAt (fun s : ℝ => V N m ((k^2 - 1/2) / (2 * N))
          (fun j => X k N j t + s * ξ j) (fun j => Y k N j t + s * η j))
        (-∑ j, (deriv (deriv (X k N j)) t * ξ j + deriv (deriv (Y k N j)) t * η j)) 0) ∧
      -- centre of mass and angular momentum
      (∀ t, ∑ j, X k N j t = 0 ∧ ∑ j, Y k N j t = 0 ∧
        ∑ j, (X k N j t * deriv (Y k N j) t - Y k N j t * deriv (X k N j) t) = 0) ∧
      -- `I₁`, `I₂`, the hyperradius, `2T`, `T̃` are constant
      (∃ c₁ c₂ c₃ c₄ c₅ : ℝ, ∀ t,
        ∏ j, ((X k N j t - X k N (j+m) t)^2 + (Y k N j t - Y k N (j+m) t)^2) = c₁ ∧
        ∑ j, ((X k N j t - X k N (j+m) t)^2 + (Y k N j t - Y k N (j+m) t)^2) = c₂ ∧
        ∑ i, ∑ j, ((X k N i t - X k N j t)^2 + (Y k N i t - Y k N j t)^2) = c₃ ∧
        ∑ j, (deriv (X k N j) t ^ 2 + deriv (Y k N j) t ^ 2) = c₄ ∧
        ∏ j, (deriv (X k N j) t ^ 2 + deriv (Y k N j) t ^ 2) = c₅) ∧
      -- the mixed quantities `J_i` equal `1/2`
      (∀ i t, deriv (X k N i) t ^ 2 + deriv (Y k N i) t ^ 2 + (k^2 - 1/2) / N^2 *
        (N * ∑ l, ((X k N i t - X k N l t)^2 + (Y k N i t - Y k N l t)^2)
          - 1/2 * ∑ l, ∑ n, ((X k N l t - X k N n t)^2 + (Y k N l t - Y k N n t)^2)) = 1/2) := by
  obtain ⟨k, H, hu⟩ := existsUnique_isModulus hm hmN
  have h4 : 4 * m ≠ N := by rintro rfl; exact absurd hodd (by simp [Nat.not_odd_iff_even]; exact ⟨2*m, by ring⟩)
  refine ⟨k, ⟨H, fun j t => on_lemniscate _, no_collision H hm hmN, newton H hm hmN,
    fun t => ⟨com_x H hm hmN t, com_y H hm hmN t, angular_momentum H hm hmN t⟩,
    ⟨_, _, _, _, _, fun t => ⟨I1_const H hm hmN t 0, I2_const H hm hmN h4 t 0, hyperradius H hm hmN t 0,
      kinetic H hm hmN t 0, speed_product H hm hmN hodd t 0⟩⟩, mixed H hm hmN⟩, fun k' h' => hu k' h'.1⟩
end Lemniscate
end Part_J10

#print axioms Lemniscate.main
#print axioms Lemniscate.isModulus_strictMono