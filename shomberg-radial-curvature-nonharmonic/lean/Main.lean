import Mathlib

/-!
# Shomberg (Math. Bohemica 130 (2005)), Conjecture 4.1: a counterexample for n = 2, r = 1

Conjecture 4.1 asks: if `u` is `C²` on a region `Ω ⊆ ℝ²` and the Gaussian curvature of its graph is
`K_u = -[d/ds arctan(r n s^(n-1))]² < 0` with `s = |z|`, must `u` be harmonic?

For `n = 2`, `r = 1`, take any `F` with `F'(s) = √((4s²+3)/(4s²-1))` for `s > 1/2` (one exists by the
fundamental theorem of calculus) and `u(x,y) = F(√(x²+y²))` on the region `|z| > 1/2`.
Then `u` is `C²` (indeed smooth) there, `K_u = -[d/ds arctan(2s)]²`, and `u_xx + u_yy ≠ 0` at `(1,0)`.
-/

open Real Filter Topology

noncomputable section

namespace SH

/-- Partial derivative in `x` of `u : ℝ → ℝ → ℝ` (as real partial derivatives). -/
def px (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun t => u t y) x
/-- Partial derivative in `y`. -/
def py (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun t => u x t) y

/-- Gaussian curvature of the graph of `u`: `(u_xx u_yy - u_xy²)/(1 + u_x² + u_y²)²`. -/
def curv (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (px (px u) x y * py (py u) x y - py (px u) x y ^ 2) / (1 + px u x y ^ 2 + py u x y ^ 2) ^ 2

/-- Laplacian `u_xx + u_yy`. -/
def lap (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := px (px u) x y + py (py u) x y

/-- `s = |z|`. -/
def rho (x y : ℝ) : ℝ := √(x ^ 2 + y ^ 2)

def h (s : ℝ) : ℝ := (4 * s ^ 2 + 3) / (4 * s ^ 2 - 1)
/-- The prescribed derivative `F'`. -/
def g (s : ℝ) : ℝ := √(h s)
def h' (s : ℝ) : ℝ := -32 * s / (4 * s ^ 2 - 1) ^ 2
def g' (s : ℝ) : ℝ := h' s / (2 * √(h s))

lemma den_pos {s : ℝ} (hs : 1 / 2 < s) : 0 < 4 * s ^ 2 - 1 := by nlinarith

lemma h_pos {s : ℝ} (hs : 1 / 2 < s) : 0 < h s := by
  unfold h; have := den_pos hs; positivity

lemma g_pos {s : ℝ} (hs : 1 / 2 < s) : 0 < g s := Real.sqrt_pos.mpr (h_pos hs)

lemma g_sq {s : ℝ} (hs : 1 / 2 < s) : g s ^ 2 = h s := Real.sq_sqrt (h_pos hs).le

lemma hasDerivAt_h {s : ℝ} (hs : 1 / 2 < s) : HasDerivAt h (h' s) s := by
  have hd := den_pos hs
  have h1 : HasDerivAt (fun t : ℝ => 4 * t ^ 2 + 3) (4 * (2 * s)) s := by
    simpa using ((hasDerivAt_pow 2 s).const_mul 4).add_const 3
  have h2 : HasDerivAt (fun t : ℝ => 4 * t ^ 2 - 1) (4 * (2 * s)) s := by
    simpa using ((hasDerivAt_pow 2 s).const_mul 4).sub_const 1
  have := h1.div h2 hd.ne'
  unfold h h'
  convert this using 1
  field_simp; ring

lemma hasDerivAt_g {s : ℝ} (hs : 1 / 2 < s) : HasDerivAt g (g' s) s :=
  (hasDerivAt_h hs).sqrt (h_pos hs).ne'

/-- `g · g' = h'/2`. -/
lemma g_mul_g' {s : ℝ} (hs : 1 / 2 < s) : g s * g' s = h' s / 2 := by
  have := g_pos hs
  unfold g' ; rw [show √(h s) = g s from rfl]; field_simp

lemma rho_pos {x y : ℝ} (hr : 1 / 2 < rho x y) : 0 < rho x y := by linarith

lemma rho_sq (x y : ℝ) : rho x y ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)

lemma hasDerivAt_rho_x {x y : ℝ} (hr : 1 / 2 < rho x y) :
    HasDerivAt (fun t => rho t y) (x / rho x y) x := by
  have hp : 0 < x ^ 2 + y ^ 2 := by
    have := rho_pos hr; rw [← rho_sq]; positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have := h1.sqrt hp.ne'
  refine this.congr_deriv ?_
  unfold rho; rw [mul_div_mul_left _ _ two_ne_zero]

lemma hasDerivAt_rho_y {x y : ℝ} (hr : 1 / 2 < rho x y) :
    HasDerivAt (fun t => rho x t) (y / rho x y) y := by
  have hp : 0 < x ^ 2 + y ^ 2 := by
    have := rho_pos hr; rw [← rho_sq]; positivity
  have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have := h1.sqrt hp.ne'
  refine this.congr_deriv ?_
  unfold rho; rw [mul_div_mul_left _ _ two_ne_zero]

lemma continuous_rho_x (y : ℝ) : Continuous (fun t => rho t y) := by
  unfold rho; fun_prop

lemma continuous_rho_y (x : ℝ) : Continuous (fun t => rho x t) := by
  unfold rho; fun_prop

lemma ev_x {x y : ℝ} (hr : 1 / 2 < rho x y) : ∀ᶠ t in 𝓝 x, 1 / 2 < rho t y :=
  (continuous_rho_x y).continuousAt.tendsto.eventually (lt_mem_nhds hr)

lemma ev_y {x y : ℝ} (hr : 1 / 2 < rho x y) : ∀ᶠ t in 𝓝 y, 1 / 2 < rho x t :=
  (continuous_rho_y x).continuousAt.tendsto.eventually (lt_mem_nhds hr)

lemma hasDerivAt_quot_x {x y : ℝ} (hr : 1 / 2 < rho x y) :
    HasDerivAt (fun t => t / rho t y) (y ^ 2 / rho x y ^ 3) x := by
  have hp := rho_pos hr
  have := (hasDerivAt_id x).div (hasDerivAt_rho_x hr) hp.ne'
  refine this.congr_deriv ?_
  have e : (1 * rho x y - id x * (x / rho x y)) / rho x y ^ 2
      = (rho x y ^ 2 - x ^ 2) / rho x y ^ 3 := by
    simp only [id]; field_simp
  rw [e, rho_sq]; ring

lemma hasDerivAt_quot_y {x y : ℝ} (hr : 1 / 2 < rho x y) :
    HasDerivAt (fun t => t / rho x t) (x ^ 2 / rho x y ^ 3) y := by
  have hp := rho_pos hr
  have := (hasDerivAt_id y).div (hasDerivAt_rho_y hr) hp.ne'
  refine this.congr_deriv ?_
  have e : (1 * rho x y - id y * (y / rho x y)) / rho x y ^ 2
      = (rho x y ^ 2 - y ^ 2) / rho x y ^ 3 := by
    simp only [id]; field_simp
  rw [e, rho_sq]; ring

lemma hasDerivAt_quot_xy {x y : ℝ} (hr : 1 / 2 < rho x y) :
    HasDerivAt (fun t => x / rho x t) (-(x * y) / rho x y ^ 3) y := by
  have hp := rho_pos hr
  have := (hasDerivAt_const y x).div (hasDerivAt_rho_y hr) hp.ne'
  refine this.congr_deriv ?_
  field_simp
  ring

lemma alg (a b c d k : ℝ) (hcd : c ^ 2 + d ^ 2 = 1) :
    (b * c * c + a * (d ^ 2 * k)) * (b * d * d + a * (c ^ 2 * k)) - (b * d * c + a * (-(c * d) * k)) ^ 2
      = a * b * k := by
  linear_combination (a * b * k * (c ^ 2 + d ^ 2 + 1)) * hcd

lemma deriv_arctan (s : ℝ) : deriv (fun t => Real.arctan (2 * t)) s = 2 / (1 + (2 * s) ^ 2) := by
  have := ((hasDerivAt_id s).const_mul 2).arctan
  rw [this.deriv.symm.trans (by rfl)] at *
  simp only [id, mul_one] at this
  exact (by simpa [div_eq_mul_inv, mul_comm] using this.deriv)

section F

variable (F : ℝ → ℝ) (hF : ∀ s, 1 / 2 < s → HasDerivAt F (g s) s)
include hF

/-- The candidate `u(x,y) = F(|z|)`. -/
def U (x y : ℝ) : ℝ := F (rho x y)

lemma px_U {x y : ℝ} (hr : 1 / 2 < rho x y) :
    px (U F) x y = g (rho x y) * (x / rho x y) :=
  ((hF _ hr).comp x (hasDerivAt_rho_x hr)).deriv

lemma py_U {x y : ℝ} (hr : 1 / 2 < rho x y) :
    py (U F) x y = g (rho x y) * (y / rho x y) :=
  ((hF _ hr).comp y (hasDerivAt_rho_y hr)).deriv

lemma px_U_ev {x y : ℝ} (hr : 1 / 2 < rho x y) :
    (fun t => px (U F) t y) =ᶠ[𝓝 x] (fun t => g (rho t y) * (t / rho t y)) :=
  (ev_x hr).mono fun t ht => px_U F hF ht

lemma py_U_ev {x y : ℝ} (hr : 1 / 2 < rho x y) :
    (fun t => py (U F) x t) =ᶠ[𝓝 y] (fun t => g (rho x t) * (t / rho x t)) :=
  (ev_y hr).mono fun t ht => py_U F hF ht

lemma pxy_U_ev {x y : ℝ} (hr : 1 / 2 < rho x y) :
    (fun t => px (U F) x t) =ᶠ[𝓝 y] (fun t => g (rho x t) * (x / rho x t)) :=
  (ev_y hr).mono fun t ht => px_U F hF ht

lemma pxx_U {x y : ℝ} (hr : 1 / 2 < rho x y) :
    px (px (U F)) x y = g' (rho x y) * (x / rho x y) * (x / rho x y)
      + g (rho x y) * (y ^ 2 / rho x y ^ 3) := by
  have h1 := (hasDerivAt_g hr).comp x (hasDerivAt_rho_x hr)
  have h2 := (h1.mul (hasDerivAt_quot_x hr)).congr_of_eventuallyEq (px_U_ev F hF hr)
  exact h2.deriv

lemma pyy_U {x y : ℝ} (hr : 1 / 2 < rho x y) :
    py (py (U F)) x y = g' (rho x y) * (y / rho x y) * (y / rho x y)
      + g (rho x y) * (x ^ 2 / rho x y ^ 3) := by
  have h1 := (hasDerivAt_g hr).comp y (hasDerivAt_rho_y hr)
  have h2 := (h1.mul (hasDerivAt_quot_y hr)).congr_of_eventuallyEq (py_U_ev F hF hr)
  exact h2.deriv

lemma pxy_U {x y : ℝ} (hr : 1 / 2 < rho x y) :
    py (px (U F)) x y = g' (rho x y) * (y / rho x y) * (x / rho x y)
      + g (rho x y) * (-(x * y) / rho x y ^ 3) := by
  have h1 := (hasDerivAt_g hr).comp y (hasDerivAt_rho_y hr)
  have h2 := (h1.mul (hasDerivAt_quot_xy hr)).congr_of_eventuallyEq (pxy_U_ev F hF hr)
  exact h2.deriv

/-- The curvature of the graph of `u` is `-[d/ds arctan(2s)]²`, `s = |z|`. -/
theorem curv_U {x y : ℝ} (hr : 1 / 2 < rho x y) :
    curv (U F) x y = -(deriv (fun t => Real.arctan (2 * t)) (rho x y)) ^ 2 := by
  have hp := rho_pos hr
  set r := rho x y with hrdef
  have hcd : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← rho_sq x y, ← hrdef]; field_simp
  have e1 : y ^ 2 / r ^ 3 = (y / r) ^ 2 * (1 / r) := by ring
  have e2 : x ^ 2 / r ^ 3 = (x / r) ^ 2 * (1 / r) := by ring
  have e3 : -(x * y) / r ^ 3 = -((x / r) * (y / r)) * (1 / r) := by ring
  unfold curv
  rw [pxx_U F hF hr, pyy_U F hF hr, pxy_U F hF hr, px_U F hF hr, py_U F hF hr, ← hrdef,
    e1, e2, e3, alg _ _ _ _ _ hcd, deriv_arctan]
  have hnum : g r * g' r * (1 / r) = h' r / 2 * (1 / r) := by rw [g_mul_g' hr]
  have hden : 1 + (g r * (x / r)) ^ 2 + (g r * (y / r)) ^ 2 = 1 + h r := by
    rw [← g_sq hr]; linear_combination g r ^ 2 * hcd
  rw [hnum, hden]
  have hd := (den_pos hr).ne'
  have hq : (1 + (2 * r) ^ 2) ≠ 0 := by positivity
  have h1h : 1 + h r = 2 * (4 * r ^ 2 + 1) / (4 * r ^ 2 - 1) := by
    unfold h; field_simp; ring
  have hq2 : (4 * r ^ 2 + 1) ≠ 0 := by positivity
  rw [h1h]
  unfold h'
  have hd2 : -1 + r ^ 2 * 4 ≠ 0 := by intro hh; apply hd; linarith
  field_simp
  ring_nf
  field_simp
  ring

/-- `u` is not harmonic: `u_xx + u_yy ≠ 0` at `(1, 0)`. -/
theorem lap_U_ne : lap (U F) 1 0 ≠ 0 := by
  have h1 : rho 1 0 = 1 := by simp [rho]
  have hr : 1 / 2 < rho 1 0 := by rw [h1]; norm_num
  unfold lap
  rw [pxx_U F hF hr, pyy_U F hF hr, h1]
  have hg := g_pos (show (1 / 2 : ℝ) < 1 by norm_num)
  have hgg := g_mul_g' (show (1 / 2 : ℝ) < 1 by norm_num)
  have hsq := g_sq (show (1 / 2 : ℝ) < 1 by norm_num)
  intro H
  have : g 1 * (g' 1 * (1 / 1) * (1 / 1) + g 1 * (0 ^ 2 / 1 ^ 3) + (g' 1 * (0 / 1) * (0 / 1)
      + g 1 * (1 ^ 2 / 1 ^ 3))) = 0 := by rw [H, mul_zero]
  have e : g 1 * (g' 1 * (1 / 1) * (1 / 1) + g 1 * (0 ^ 2 / 1 ^ 3) + (g' 1 * (0 / 1) * (0 / 1)
      + g 1 * (1 ^ 2 / 1 ^ 3))) = g 1 * g' 1 + g 1 ^ 2 := by ring
  rw [e, hgg, hsq] at this
  unfold h h' at this
  norm_num at this

/-- The region: the open square `(1/2, 3/2) × (-1/2, 1/2)` (convex, hence simply connected),
inside the annulus `|z| > 1/2`. -/
def Om : Set (ℝ × ℝ) := Set.Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ Set.Ioo (-1 / 2 : ℝ) (1 / 2)

omit hF in
lemma Om_sub {p : ℝ × ℝ} (hp : p ∈ Om) : 1 / 2 < rho p.1 p.2 := by
  obtain ⟨⟨h1, _⟩, _⟩ := hp
  unfold rho
  rw [show (1 / 2 : ℝ) = √((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith [sq_nonneg p.2]

omit hF in
lemma contDiffOn_g : ContDiffOn ℝ ⊤ g (Set.Ioi (1 / 2)) := by
  unfold g h
  apply ContDiffOn.sqrt
  · apply ContDiffOn.div (by fun_prop) (by fun_prop)
    intro s hs; exact (den_pos hs).ne'
  · intro s hs; exact (h_pos hs).ne'

lemma contDiffOn_F : ContDiffOn ℝ 2 F (Set.Ioi (1 / 2)) := by
  have hderiv : ∀ s ∈ Set.Ioi (1 / 2 : ℝ), deriv F s = g s := fun s hs => (hF s hs).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun s hs => (hF s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact ((contDiffOn_g).of_le le_top).congr hderiv

/-- `u` is `C²` on the region. -/
theorem contDiffOn_U : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => U F p.1 p.2) Om := by
  have hrho : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => rho p.1 p.2) Om := by
    unfold rho
    apply ContDiffOn.sqrt (by fun_prop)
    intro p hp
    have := rho_pos (Om_sub hp)
    rw [← rho_sq]; positivity
  exact (contDiffOn_F F hF).comp hrho (fun p hp => Om_sub hp)

end F

/-- Such an `F` exists (fundamental theorem of calculus). -/
theorem exists_F : ∃ F : ℝ → ℝ, ∀ s, 1 / 2 < s → HasDerivAt F (g s) s := by
  have hc : ContinuousOn g (Set.Ioi (1 / 2)) := contDiffOn_g.continuousOn
  refine ⟨fun u => ∫ t in (1 : ℝ)..u, g t, fun s hs => ?_⟩
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    apply hc.mono
    intro t ht
    simp only [Set.mem_Ioi]
    rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  · exact hc.stronglyMeasurableAtFilter isOpen_Ioi s hs
  · exact hc.continuousAt (Ioi_mem_nhds hs)

/-- **Shomberg, Conjecture 4.1, fails for `n = 2`, `r = 1`.** There are a region `Ω` (an open
square, so convex and simply connected) and a `C²` function `u` on `Ω` whose graph has Gaussian
curvature `K_u = -[d/ds arctan(r n s^(n-1))]² < 0` (here `r n s^(n-1) = 2 s`, `s = |z|`), but `u` is not
harmonic. (The formula for `K_u` holds on the whole annulus `|z| > 1/2`, see `curv_U`.) -/
theorem conjecture_4_1_fails :
    ∃ (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ), IsOpen Ω ∧ IsConnected Ω ∧
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) Ω ∧
      (∀ p ∈ Ω, curv u p.1 p.2 = -(deriv (fun t => Real.arctan (1 * 2 * t ^ (2 - 1)))
          (rho p.1 p.2)) ^ 2 ∧ curv u p.1 p.2 < 0) ∧
      ∃ p ∈ Ω, lap u p.1 p.2 ≠ 0 := by
  obtain ⟨F, hF⟩ := exists_F
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ Om := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num
  refine ⟨Om, U F, isOpen_Ioo.prod isOpen_Ioo,
    ⟨⟨_, hmem⟩, ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected⟩,
    contDiffOn_U F hF, fun p hp => ?_, ⟨_, hmem, lap_U_ne F hF⟩⟩
  have hfun : (fun t : ℝ => Real.arctan (1 * 2 * t ^ (2 - 1))) = fun t => Real.arctan (2 * t) := by
    funext t; norm_num
  rw [hfun]
  have hc := curv_U F hF (Om_sub hp)
  refine ⟨hc, ?_⟩
  rw [hc, deriv_arctan]
  have : 0 < 2 / (1 + (2 * rho p.1 p.2) ^ 2) := by positivity
  nlinarith

end SH
