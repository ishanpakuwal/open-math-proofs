import Mathlib

/-!
# Quadratic growth without subregularity of the subdifferential

Counterexample to the conjecture in Remark 3.4 of Drusvyatskiy–Ioffe,
"Quadratic growth and critical point stability of semi-algebraic functions"
(Math. Program. 153 (2015), arXiv 1309.1446).

`g (x,y) = y²(y-x²)² / (y² + (y-x²)²)`, `g 0 = 0` (Lean's `x / 0 = 0` gives this).
-/

open Metric Set Filter

noncomputable section

namespace QGS

abbrev E := EuclideanSpace ℝ (Fin 2)

def a (p : E) : ℝ := (p 1) ^ 2
def b (p : E) : ℝ := (p 1 - (p 0) ^ 2) ^ 2
def g (p : E) : ℝ := a p * b p / (a p + b p)

/-- derivative of `a` -/
def Da (p : E) : E →L[ℝ] ℝ := (2 * p 1) • EuclideanSpace.proj (1 : Fin 2)
/-- derivative of `b` -/
def Db (p : E) : E →L[ℝ] ℝ :=
  (2 * (p 1 - (p 0) ^ 2)) • (EuclideanSpace.proj (1 : Fin 2) -
    (2 * p 0) • EuclideanSpace.proj (0 : Fin 2))
/-- the derivative of `g` -/
def D (p : E) : E →L[ℝ] ℝ :=
  ((b p) ^ 2 / (a p + b p) ^ 2) • Da p + ((a p) ^ 2 / (a p + b p) ^ 2) • Db p

lemma hasFDerivAt_coord (i : Fin 2) (p : E) :
    HasFDerivAt (fun q : E => q i) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt

lemma hasFDerivAt_a (p : E) : HasFDerivAt a (Da p) p := by
  have h := (hasFDerivAt_coord 1 p).pow 2
  unfold a Da
  convert h using 1
  ext v; simp; (try ring)

lemma hasFDerivAt_b (p : E) : HasFDerivAt b (Db p) p := by
  have h := ((hasFDerivAt_coord 1 p).sub ((hasFDerivAt_coord 0 p).pow 2)).pow 2
  unfold b Db
  convert h using 1
  ext v; simp; (try ring)

lemma a_nonneg (p : E) : 0 ≤ a p := sq_nonneg _
lemma b_nonneg (p : E) : 0 ≤ b p := sq_nonneg _

lemma ab_zero_iff (p : E) : a p + b p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have ha : a p = 0 := by linarith [a_nonneg p, b_nonneg p]
    have hb : b p = 0 := by linarith [a_nonneg p, b_nonneg p]
    unfold a at ha; unfold b at hb
    have h1 : p 1 = 0 := by simpa using ha
    have h0 : p 0 = 0 := by
      have : p 1 - p 0 ^ 2 = 0 := by simpa using hb
      rw [h1] at this; nlinarith [sq_nonneg (p 0)]
    ext i; fin_cases i <;> simp [h0, h1]
  · rintro rfl; simp [a, b]

lemma g_le (p : E) : |g p| ≤ (p 1) ^ 2 := by
  unfold g
  rcases eq_or_lt_of_le (add_nonneg (a_nonneg p) (b_nonneg p)) with h | h
  · rw [← h]; simp; positivity
  · rw [abs_of_nonneg (div_nonneg (mul_nonneg (a_nonneg p) (b_nonneg p)) h.le),
      div_le_iff₀ h]
    unfold a; nlinarith [a_nonneg p, b_nonneg p, sq_nonneg (p 1)]

lemma coord_le (p : E) (i : Fin 2) : |p i| ≤ ‖p‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i

lemma hasFDerivAt_g_ne (p : E) (hp : p ≠ 0) : HasFDerivAt g (D p) p := by
  have hne : a p + b p ≠ 0 := fun h => hp ((ab_zero_iff p).1 h)
  have h := (HasFDerivAt.mul (hasFDerivAt_a p) (hasFDerivAt_b p)).mul
    ((hasFDerivAt_inv (𝕜 := ℝ) hne).comp p (HasFDerivAt.add (hasFDerivAt_a p) (hasFDerivAt_b p)))
  have hg : g = fun q => a q * b q * (a q + b q)⁻¹ := by
    funext q; simp [g, div_eq_mul_inv]
  rw [hg]
  refine h.congr_fderiv ?_
  ext v
  simp [D]
  field_simp
  ring

lemma hasFDerivAt_g_zero : HasFDerivAt g (D 0) 0 := by
  have hD : D 0 = 0 := by
    ext v; simp [D, Da, Db, a, b]
  rw [hD]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, map_zero, sub_zero, ContinuousLinearMap.zero_apply]
  have hg0 : g 0 = 0 := by simp [g, a, b]
  rw [hg0]
  simp only [sub_zero]
  refine Asymptotics.IsLittleO.of_bound (fun c hc => ?_)
  have : ∀ᶠ h : E in nhds 0, ‖h‖ < c := by
    have := Metric.ball_mem_nhds (0 : E) hc
    filter_upwards [this] with h hh
    simpa using hh
  filter_upwards [this] with h hh
  rw [Real.norm_eq_abs]
  calc |g h| ≤ (h 1) ^ 2 := g_le h
    _ ≤ ‖h‖ ^ 2 := by
        have := coord_le h 1
        nlinarith [abs_nonneg (h 1), sq_abs (h 1)]
    _ = ‖h‖ * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by nlinarith [norm_nonneg h]

lemma hasFDerivAt_g (p : E) : HasFDerivAt g (D p) p := by
  by_cases hp : p = 0
  · subst hp; exact hasFDerivAt_g_zero
  · exact hasFDerivAt_g_ne p hp

lemma continuous_coord (i : Fin 2) : Continuous (fun q : E => q i) :=
  (EuclideanSpace.proj i).continuous

lemma continuous_Da : Continuous Da := by
  unfold Da; fun_prop

lemma continuous_Db : Continuous Db := by
  unfold Db; fun_prop

lemma norm_weight_le (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : ‖u ^ 2 / (u + v) ^ 2‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · rw [← h]; simp
  · rw [div_le_one (by positivity)]; nlinarith

lemma continuousAt_D_zero : ContinuousAt D 0 := by
  have hD : D 0 = 0 := by ext v; simp [D, Da, Db, a, b]
  have hDa : Tendsto Da (nhds 0) (nhds 0) := by
    have := continuous_Da.tendsto 0
    have h0 : Da 0 = 0 := by ext v; simp [Da]
    rwa [h0] at this
  have hDb : Tendsto Db (nhds 0) (nhds 0) := by
    have := continuous_Db.tendsto 0
    have h0 : Db 0 = 0 := by ext v; simp [Db]
    rwa [h0] at this
  unfold ContinuousAt; rw [hD]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsum : Tendsto (fun p => ‖Da p‖ + ‖Db p‖) (nhds 0) (nhds 0) := by
    simpa using (hDa.norm.add hDb.norm)
  refine squeeze_zero (fun p => norm_nonneg _) (fun p => ?_) hsum
  calc ‖D p‖ ≤ ‖(b p) ^ 2 / (a p + b p) ^ 2‖ * ‖Da p‖ + ‖(a p) ^ 2 / (a p + b p) ^ 2‖ * ‖Db p‖ := by
        unfold D
        refine (norm_add_le _ _).trans ?_
        gcongr <;> exact (norm_smul _ _).le
    _ ≤ 1 * ‖Da p‖ + 1 * ‖Db p‖ := by
        gcongr
        · rw [add_comm (a p)]; exact norm_weight_le _ _ (b_nonneg p) (a_nonneg p)
        · exact norm_weight_le _ _ (a_nonneg p) (b_nonneg p)
    _ = ‖Da p‖ + ‖Db p‖ := by ring

lemma continuous_D : Continuous D := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = 0
  · subst hp; exact continuousAt_D_zero
  · have hne : a p + b p ≠ 0 := fun h => hp ((ab_zero_iff p).1 h)
    have ha : Continuous a := by unfold a; fun_prop
    have hb : Continuous b := by unfold b; fun_prop
    have hden : ContinuousAt (fun q => (a q + b q) ^ 2) p :=
      (ha.continuousAt.add hb.continuousAt).pow 2
    have hden0 : (a p + b p) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    unfold D
    apply ContinuousAt.add
    · have h1 : ContinuousAt (fun q => b q ^ 2 / (a q + b q) ^ 2) p :=
        ContinuousAt.div (hb.continuousAt.pow 2) hden hden0
      exact h1.smul continuous_Da.continuousAt
    · have h1 : ContinuousAt (fun q => a q ^ 2 / (a q + b q) ^ 2) p :=
        ContinuousAt.div (ha.continuousAt.pow 2) hden hden0
      exact h1.smul continuous_Db.continuousAt

/-- `g` is `C¹`. Hence its limiting (Mordukhovich) subdifferential is `{∇g}`. -/
theorem g_contDiff : ContDiff ℝ 1 g :=
  contDiff_one_iff_hasFDerivAt.2 ⟨D, continuous_D, hasFDerivAt_g⟩

theorem fderiv_g (p : E) : fderiv ℝ g p = D p := (hasFDerivAt_g p).fderiv

/-- Semialgebraicity, concretely: the graph of `g` is cut out by polynomial conditions. -/
theorem graph_semialgebraic (p : E) (z : ℝ) :
    z = g p ↔
      (z * ((p 1) ^ 2 + (p 1 - (p 0) ^ 2) ^ 2) = (p 1) ^ 2 * (p 1 - (p 0) ^ 2) ^ 2 ∧
        (p 0 ≠ 0 ∨ p 1 ≠ 0)) ∨ (p 0 = 0 ∧ p 1 = 0 ∧ z = 0) := by
  have key : a p + b p = 0 ↔ p 0 = 0 ∧ p 1 = 0 := by
    rw [ab_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]
  change z = a p * b p / (a p + b p) ↔
    (z * (a p + b p) = a p * b p ∧ (p 0 ≠ 0 ∨ p 1 ≠ 0)) ∨ (p 0 = 0 ∧ p 1 = 0 ∧ z = 0)
  by_cases h : a p + b p = 0
  · have h' := key.1 h
    have hab : a p * b p = 0 := by
      have : a p = 0 := by linarith [a_nonneg p, b_nonneg p]
      rw [this, zero_mul]
    rw [h, hab, div_zero]
    constructor
    · rintro rfl; right; exact ⟨h'.1, h'.2, rfl⟩
    · rintro (⟨_, h2⟩ | ⟨_, _, h3⟩)
      · exfalso; rcases h2 with h2 | h2
        · exact h2 h'.1
        · exact h2 h'.2
      · exact h3
  · have h' : ¬ (p 0 = 0 ∧ p 1 = 0) := fun hh => h (key.2 hh)
    constructor
    · intro hz; left
      refine ⟨by rw [hz]; field_simp, ?_⟩
      by_contra hc; push_neg at hc; exact h' hc
    · rintro (⟨h1, _⟩ | ⟨h0, h1, _⟩)
      · field_simp; linarith
      · exact absurd ⟨h0, h1⟩ h'

/-- the set of critical points, `(∂g)⁻¹(0)` -/
def S : Set E := {p | fderiv ℝ g p = 0}

/-- the two branches of minimizers -/
def Z : Set E := {p | p 1 = 0 ∨ p 1 = (p 0) ^ 2}

theorem S_eq : S = Z := by
  ext p
  simp only [S, Z, mem_setOf_eq, fderiv_g]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have ha : 0 < a p := by
      unfold a; exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc.1))
    have hb : 0 < b p := by
      unfold b; have : p 1 - p 0 ^ 2 ≠ 0 := sub_ne_zero.2 hc.2
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 this))
    have hs : 0 < a p + b p := by linarith
    -- evaluate at e₀ and e₁
    have e0 := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h
    have e1 := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single 1 1)) h
    simp [D, Da, Db] at e0 e1
    have hy : p 1 - p 0 ^ 2 ≠ 0 := sub_ne_zero.2 hc.2
    have hx : p 0 = 0 := by
      rcases e0 with (e0 | e0) | e0 | e0
      · linarith
      · linarith
      · exact absurd e0 hy
      · exact e0
    have hX : 0 < b p ^ 2 / (a p + b p) ^ 2 := by positivity
    have hY : 0 ≤ a p ^ 2 / (a p + b p) ^ 2 := by positivity
    rw [hx] at e1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at e1
    have : (b p ^ 2 / (a p + b p) ^ 2 + a p ^ 2 / (a p + b p) ^ 2) * (2 * p 1) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · linarith
    · exact hc.1 (by linarith)
  · intro h
    ext v
    rcases h with h | h
    · simp [D, Da, Db, a, b, h]
    · simp [D, Da, Db, a, b, h]

lemma dist_coord_le (p q : E) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  simpa [Real.dist_eq] using PiLp.dist_apply_le p q i

/-- the point `(x, y)` -/
def pt (x y : ℝ) : E := !₂[x, y]

@[simp] lemma pt0 (x y : ℝ) : pt x y 0 = x := by simp [pt]
@[simp] lemma pt1 (x y : ℝ) : pt x y 1 = y := by simp [pt]

lemma dist_vertical (p : E) (y : ℝ) : dist p (pt (p 0) y) = |p 1 - y| := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq]
  rw [Real.sqrt_sq_eq_abs]

/-- Quadratic growth (QG) at `0`, with `α = 1`, on all of `ℝ²`. -/
theorem quadratic_growth (p : E) : g p ≥ g 0 + (1 / 2) * infDist p S ^ 2 := by
  have hg0 : g 0 = 0 := by simp [g, a, b]
  rw [hg0, zero_add, S_eq]
  have hmem1 : pt (p 0) 0 ∈ Z := by simp [Z]
  have hmem2 : pt (p 0) ((p 0) ^ 2) ∈ Z := by simp [Z]
  have d1 : infDist p Z ≤ |p 1| := by
    have := infDist_le_dist_of_mem (x := p) hmem1
    rwa [dist_vertical, sub_zero] at this
  have d2 : infDist p Z ≤ |p 1 - (p 0) ^ 2| := by
    have := infDist_le_dist_of_mem (x := p) hmem2
    rwa [dist_vertical] at this
  have hd := infDist_nonneg (x := p) (s := Z)
  have ha : infDist p Z ^ 2 ≤ a p := by
    have := pow_le_pow_left₀ hd d1 2; rw [sq_abs] at this; exact this
  have hb : infDist p Z ^ 2 ≤ b p := by
    have := pow_le_pow_left₀ hd d2 2; rw [sq_abs] at this; exact this
  unfold g
  rcases eq_or_lt_of_le (add_nonneg (a_nonneg p) (b_nonneg p)) with h | h
  · have : a p = 0 := by linarith [a_nonneg p, b_nonneg p]
    rw [← h, div_zero]; nlinarith
  · rw [ge_iff_le, le_div_iff₀ h]
    nlinarith [a_nonneg p, b_nonneg p, mul_le_mul ha hb (sq_nonneg _) (a_nonneg p)]

/-- the ridge points `(t, t²/2)` -/
def ridge (t : ℝ) : E := pt t (t ^ 2 / 2)

lemma D_ridge (t : ℝ) : D (ridge t) = (t ^ 3 / 2) • EuclideanSpace.proj (0 : Fin 2) := by
  by_cases ht : t = 0
  · subst ht; ext v; simp [D, Da, Db, a, b, ridge]
  ext v
  have hb : b (ridge t) = t ^ 4 / 4 := by simp [b, ridge]; ring
  have ha : a (ridge t) = t ^ 4 / 4 := by simp [a, ridge]; ring
  simp only [D, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, ha, hb]
  simp [Da, Db, ridge]
  field_simp
  ring

lemma norm_D_ridge (t : ℝ) : ‖D (ridge t)‖ ≤ |t| ^ 3 / 2 := by
  rw [D_ridge]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  have h := coord_le v 0
  have : |t ^ 3 / 2| = |t| ^ 3 / 2 := by rw [abs_div, abs_pow]; norm_num
  rw [this]
  simp only [EuclideanSpace.proj, PiLp.proj_apply]
  gcongr

lemma dist_ridge (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1 / 4) (z : E) (hz : z ∈ Z) :
    t ^ 2 / 8 ≤ dist (ridge t) z := by
  show t ^ 2 / 8 ≤ dist (pt t (t ^ 2 / 2)) z
  have c0 := dist_coord_le (ridge t) z 0
  have c1 := dist_coord_le (ridge t) z 1
  simp only [ridge, pt0, pt1] at c0 c1
  rcases hz with hz | hz
  · rw [hz, sub_zero, abs_of_nonneg (by positivity)] at c1
    nlinarith [sq_nonneg t]
  · rw [hz] at c1
    by_cases hc : t ^ 2 / 8 ≤ |t - z 0|
    · linarith
    · push_neg at hc
      rw [abs_lt] at hc
      have hs : z 0 ≥ t - t ^ 2 / 8 := by linarith [hc.1]
      have hpos : t - t ^ 2 / 8 > 0 := by nlinarith
      have hsq : (z 0) ^ 2 ≥ (t - t ^ 2 / 8) ^ 2 := by nlinarith
      have : (z 0) ^ 2 - t ^ 2 / 2 ≥ t ^ 2 / 8 := by nlinarith
      calc t ^ 2 / 8 ≤ |t ^ 2 / 2 - z 0 ^ 2| := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        _ ≤ _ := c1

lemma ridge_norm (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : ‖ridge t‖ ≤ 2 * t := by
  rw [EuclideanSpace.norm_eq]
  simp [ridge, Fin.sum_univ_two]
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : t ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg t)]

/-- Metric subregularity (SR) of `∂g = ∇g` at `(0,0)` fails: no `κ, δ` work. -/
theorem not_subregular :
    ¬ ∃ κ δ : ℝ, 0 < δ ∧ ∀ p : E, ‖p‖ < δ → infDist p S ≤ κ * ‖gradient g p‖ := by
  rintro ⟨κ, δ, hδ, h⟩
  set t : ℝ := min (1 / 4) (min (δ / 4) (1 / (8 * (|κ| + 1)))) with htdef
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 / 4 := min_le_left _ _
  have htδ : t ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have htκ : t ≤ 1 / (8 * (|κ| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hn : ‖ridge t‖ < δ := by linarith [ridge_norm t ht (by linarith)]
  have key := h (ridge t) hn
  have hne : Z.Nonempty := ⟨0, by simp [Z]⟩
  have hlow : t ^ 2 / 8 ≤ infDist (ridge t) S := by
    rw [S_eq, le_infDist hne]
    intro z hz; exact dist_ridge t ht ht1 z hz
  have hgrad : ‖gradient g (ridge t)‖ ≤ t ^ 3 / 2 := by
    rw [gradient, LinearIsometryEquiv.norm_map, fderiv_g]
    simpa [abs_of_pos ht] using norm_D_ridge t
  have : t ^ 2 / 8 ≤ |κ| * (t ^ 3 / 2) := by
    calc t ^ 2 / 8 ≤ κ * ‖gradient g (ridge t)‖ := hlow.trans key
      _ ≤ |κ| * ‖gradient g (ridge t)‖ := by
          gcongr; exact le_abs_self κ
      _ ≤ |κ| * (t ^ 3 / 2) := by gcongr
  have h8 : 8 * (|κ| + 1) * t ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htκ; linarith
  have : t ^ 2 * (1 - 4 * |κ| * t) ≤ 0 := by nlinarith
  have : 1 - 4 * |κ| * t > 0 := by nlinarith [abs_nonneg κ]
  nlinarith [sq_pos_of_pos ht]

/-- Summary: `g` is `C¹` and semialgebraic, `0` is a global minimizer, (QG) holds at `0`,
and (SR) fails at `(0,0)`. -/
theorem main :
    ContDiff ℝ 1 g ∧ (∀ p, g 0 ≤ g p) ∧
    (∀ p, g p ≥ g 0 + (1 / 2) * infDist p S ^ 2) ∧
    ¬ ∃ κ δ : ℝ, 0 < δ ∧ ∀ p : E, ‖p‖ < δ → infDist p S ≤ κ * ‖gradient g p‖ := by
  refine ⟨g_contDiff, fun p => ?_, quadratic_growth, not_subregular⟩
  have := quadratic_growth p
  nlinarith [infDist_nonneg (x := p) (s := S)]

end QGS

#print axioms QGS.main
