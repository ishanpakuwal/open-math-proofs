import Mathlib

/-!
# HEALPix: some spherical cap meets more than `2^(3+ℓ)` pixels, for every resolution `ℓ`

Conjecture 1 of Ferizović, Hofstadler and Mastrianni (arXiv:2203.07552) says that the largest number
of pixels of the HEALPix tessellation with `12 · 4^ℓ` pixels met by the boundary of one spherical cap
is `2^(3+ℓ)`. We show that it is at least `2^(3+ℓ) + 2`, for every `ℓ`.

Main results: `Healpix.many` (the pixels) and `Healpix.conjecture_false` (the conjecture).
-/

open Real Set

namespace Healpix

/-! ### Definitions, following the paper -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- the parametrization `γ(φ, θ)` of the sphere -/
noncomputable def gam (φ θ : ℝ) : E3 := !₂[cos φ * sin θ, sin φ * sin θ, cos θ]

/-- `φ mod π/2` -/
noncomputable def modq (φ : ℝ) : ℝ := φ - (π / 2) * ⌊φ / (π / 2)⌋

/-- the HEALPix projection `Γ` of the paper, at the point `γ(φ, θ)` -/
noncomputable def Gam (φ θ : ℝ) : ℝ × ℝ :=
  if |cos θ| ≤ 2 / 3 then (φ / π, 3 / 8 * cos θ)
  else if 2 / 3 < cos θ then
    (1 / π * (φ - (1 - √(1 - cos θ) * √3) * (modq φ - π / 4)), 1 / π * (π / 4 * (2 - √(1 - cos θ) * √3)))
  else
    (1 / π * (φ - (1 - √(1 - |cos θ|) * √3) * (modq φ - π / 4)), 1 / π * (π / 4 * (√(1 - |cos θ|) * √3 - 2)))

/-- The interior of a pixel at resolution `L = 2^ℓ`: the preimage under `Γ` of an open square of a grid
of squares with diagonals parallel to the axes. At `L = 1` these are the base pixels. -/
def pix (L : ℕ) (n m : ℤ) : Set E3 :=
  {p | ∃ φ θ : ℝ, 0 < θ ∧ θ < π ∧ p = gam φ θ ∧
    (n < L * (2 * ((Gam φ θ).1 + (Gam φ θ).2) + 1 / 2) ∧ L * (2 * ((Gam φ θ).1 + (Gam φ θ).2) + 1 / 2) < n + 1) ∧
    (m < L * (2 * ((Gam φ θ).1 - (Gam φ θ).2) + 1 / 2) ∧ L * (2 * ((Gam φ θ).1 - (Gam φ θ).2) + 1 / 2) < m + 1)}

/-- the family of (interiors of) pixels at resolution `L` -/
def Pixels (L : ℕ) : Set (Set E3) := {S | ∃ n m : ℤ, S = pix L n m ∧ S.Nonempty}

/-- the spherical cap `C(w, t)` -/
def Cap (w : E3) (t : ℝ) : Set E3 := {x | ‖x‖ = 1 ∧ t ≤ inner ℝ x w}

/-- its boundary circle -/
def Circ (w : E3) (t : ℝ) : Set E3 := {x | ‖x‖ = 1 ∧ inner ℝ x w = t}

/-- largest number of (closed) pixels met by the boundary of a spherical cap -/
noncomputable def I (L : ℕ) : ℕ∞ :=
  ⨆ (w : E3) (_ : ‖w‖ = 1) (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1), {S ∈ Pixels L | (closure S ∩ Circ w t).Nonempty}.encard

/-- the same count for pixels whose interior is met by the boundary -/
noncomputable def Iint (L : ℕ) : ℕ∞ :=
  ⨆ (w : E3) (_ : ‖w‖ = 1) (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1), {S ∈ Pixels L | (S ∩ Circ w t).Nonempty}.encard

/-- the same count for pixels that meet the cap without lying inside it -/
noncomputable def Icut (L : ℕ) : ℕ∞ :=
  ⨆ (w : E3) (_ : ‖w‖ = 1) (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1),
    {S ∈ Pixels L | (closure S ∩ Cap w t).Nonempty ∧ ¬ closure S ⊆ Cap w t}.encard

/-! ### The grid lines are the pixel boundaries given in the paper -/

/-- in the equatorial belt, the line with index `j + L` is the curve `m^e_j` -/
lemma belt_m {L : ℕ} (hL : 0 < L) {φ θ : ℝ} (h : |cos θ| ≤ 2 / 3) (j : ℝ) :
    L * (2 * ((Gam φ θ).1 + (Gam φ θ).2) + 1 / 2) = j + L ↔ cos θ = 2 / 3 - 8 / (3 * π) * (φ - j / L * (π / 2)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hp := pi_pos
  rw [Gam, if_pos h]
  constructor
  · intro e; field_simp at e ⊢; linear_combination (1 / 2 : ℝ) * e
  · intro e; rw [e]; field_simp; ring

/-- in the equatorial belt, the line with index `j + L` is the curve `p^e_j` -/
lemma belt_p {L : ℕ} (hL : 0 < L) {φ θ : ℝ} (h : |cos θ| ≤ 2 / 3) (j : ℝ) :
    L * (2 * ((Gam φ θ).1 - (Gam φ θ).2) + 1 / 2) = j + L ↔ cos θ = -(2 / 3) + 8 / (3 * π) * (φ - j / L * (π / 2)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hp := pi_pos
  rw [Gam, if_pos h]
  constructor
  · intro e; field_simp at e ⊢; linear_combination (-(1 / 2) : ℝ) * e
  · intro e; rw [e]; field_simp; ring

/-! ### One formula for `Γ` -/

noncomputable def sg (z : ℝ) : ℝ := min 1 √(3 * (1 - z))
noncomputable def XX (c u z : ℝ) : ℝ := c + (u - c) * (sg z * sg (-z))
noncomputable def YY (z : ℝ) : ℝ := max (min (3 / 4 * z) (1 / 2)) (-(1 / 2)) + (1 - sg z) / 2 - (1 - sg (-z)) / 2

lemma sg_one {z : ℝ} (h : z ≤ 2 / 3) : sg z = 1 := by
  refine min_eq_left ?_
  rw [Real.one_le_sqrt]; linarith

lemma sg_cap {z : ℝ} (h : 2 / 3 ≤ z) : sg z = √(3 * (1 - z)) := by
  refine min_eq_right ?_
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

lemma sg_pos {z : ℝ} (h : z < 1) : 0 < sg z := lt_min one_pos (Real.sqrt_pos.2 (by linarith))

lemma YY_neg (z : ℝ) : YY (-z) = -YY z := by
  have : max (min (3 / 4 * -z) (1 / 2)) (-(1 / 2)) = -max (min (3 / 4 * z) (1 / 2)) (-(1 / 2)) := by
    rcases le_total (3 / 4 * z) (1 / 2) with h | h <;> rcases le_total (3 / 4 * z) (-(1 / 2)) with h' | h'
    · rw [min_eq_right (by linarith), min_eq_left h, max_eq_left (by linarith), max_eq_right h']; ring
    · rw [min_eq_left (by linarith), min_eq_left h, max_eq_left (by linarith), max_eq_left h']; ring
    · linarith
    · rw [min_eq_left (by linarith), min_eq_right h, max_eq_right (by linarith), max_eq_left (by linarith)]
  unfold YY
  rw [this, neg_neg]; ring

lemma YY_belt {z : ℝ} (h : |z| ≤ 2 / 3) : YY z = 3 / 4 * z := by
  have := abs_le.1 h
  unfold YY
  rw [sg_one this.2, sg_one (by linarith), min_eq_left (by linarith), max_eq_left (by linarith)]; ring

lemma YY_cap {z : ℝ} (h : 2 / 3 ≤ z) : YY z = 1 - √(3 * (1 - z)) / 2 := by
  unfold YY
  rw [sg_cap h, sg_one (show -z ≤ 2 / 3 by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma Gam_eq (u θ : ℝ) : Gam (π / 2 * u) θ = (XX (⌊u⌋ + 1 / 2) u (cos θ) / 2, YY (cos θ) / 2) := by
  have hp := pi_pos
  have hf : π / 2 * u / (π / 2) = u := by field_simp
  have hm : ∀ x : ℝ, √(1 - x) * √3 = √(3 * (1 - x)) := fun x => by
    rw [Real.sqrt_mul (by norm_num), mul_comm]
  unfold Gam modq
  rw [hf]
  split_ifs with h1 h2
  · have := abs_le.1 h1
    rw [YY_belt h1, XX, sg_one this.2, sg_one (by linarith)]
    ext
    · simp only; field_simp; ring
    · simp only; ring
  · rw [YY_cap h2.le, XX, sg_cap h2.le, sg_one (show -cos θ ≤ 2 / 3 by linarith), hm]
    ext
    · simp only; field_simp; ring
    · simp only; field_simp; ring
  · have h3 : cos θ < -(2 / 3) := by
      rw [not_le, lt_abs] at h1; rcases h1 with h | h
      · exact absurd h h2
      · linarith
    rw [abs_of_neg (by linarith), hm, XX, sg_one (show cos θ ≤ 2 / 3 by linarith), sg_cap (show 2 / 3 ≤ -cos θ by linarith)]
    have : YY (cos θ) = -(1 - √(3 * (1 - -cos θ)) / 2) := by rw [← YY_cap (by linarith), YY_neg, neg_neg]
    rw [this]
    ext
    · simp only; field_simp; ring
    · simp only; field_simp; ring

/-! ### Distinct indices give distinct pixels, up to a full turn -/

lemma pix_index {L : ℕ} {n m n' m' : ℤ} {p : E3} (h : p ∈ pix L n m) (h' : p ∈ pix L n' m') :
    ∃ j : ℤ, n' = n + 4 * L * j ∧ m' = m + 4 * L * j := by
  obtain ⟨φ, θ, h1, h2, h3, ⟨a1, a2⟩, b1, b2⟩ := h
  obtain ⟨φ', θ', h1', h2', h3', ⟨a1', a2'⟩, b1', b2'⟩ := h'
  have hp := pi_pos
  have e := h3.symm.trans h3'
  have e0 : cos φ * sin θ = cos φ' * sin θ' := by simpa [gam] using congrArg (fun v : E3 => v 0) e
  have e1 : sin φ * sin θ = sin φ' * sin θ' := by simpa [gam] using congrArg (fun v : E3 => v 1) e
  have e2 : cos θ = cos θ' := by simpa [gam] using congrArg (fun v : E3 => v 2) e
  have hθ : θ = θ' := injOn_cos ⟨h1.le, h2.le⟩ ⟨h1'.le, h2'.le⟩ e2
  subst hθ
  have hs := (sin_pos_of_pos_of_lt_pi h1 h2).ne'
  have c0 := mul_right_cancel₀ hs e0
  have c1 := mul_right_cancel₀ hs e1
  have hc : cos (φ' - φ) = 1 := by rw [cos_sub, ← c0, ← c1]; nlinarith [sin_sq_add_cos_sq φ]
  obtain ⟨j, hj⟩ := (cos_eq_one_iff _).1 hc
  obtain ⟨u, rfl⟩ : ∃ u, φ = π / 2 * u := ⟨2 * φ / π, by field_simp⟩
  have hφ' : φ' = π / 2 * (u + (4 * j : ℤ)) := by push_cast; linarith
  subst hφ'
  rw [Gam_eq] at a1 a2 b1 b2 a1' a2' b1' b2'
  have hX : XX (⌊u + (4 * j : ℤ)⌋ + 1 / 2) (u + (4 * j : ℤ)) (cos θ) = XX (⌊u⌋ + 1 / 2) u (cos θ) + 4 * j := by
    rw [Int.floor_add_intCast]; unfold XX; push_cast; ring
  rw [hX] at a1' a2' b1' b2'
  simp only at a1 a2 b1 b2 a1' a2' b1' b2'
  refine ⟨j, ?_, ?_⟩
  · have h1 : (n' : ℝ) < n + 4 * L * j + 1 := by linarith
    have h2 : (n : ℝ) + 4 * L * j < n' + 1 := by linarith
    have h1 : n' < n + 4 * L * j + 1 := by exact_mod_cast h1
    have h2 : n + 4 * L * j < n' + 1 := by exact_mod_cast h2
    omega
  · have h1 : (m' : ℝ) < m + 4 * L * j + 1 := by linarith
    have h2 : (m : ℝ) + 4 * L * j < m' + 1 := by linarith
    have h1 : m' < m + 4 * L * j + 1 := by exact_mod_cast h1
    have h2 : m + 4 * L * j < m' + 1 := by exact_mod_cast h2
    omega

/-! ### A path in the plane that avoids the corners of the grid meets every antidiagonal -/

lemma floor_near {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t) (h : f t ≠ ⌊f t⌋) :
    ∀ᶠ u in nhds t, (⌊f t⌋ : ℝ) < f u ∧ f u < ⌊f t⌋ + 1 :=
  hf.eventually (Ioo_mem_nhds (lt_of_le_of_ne (Int.floor_le _) h.symm) (Int.lt_floor_add_one _))

lemma floor_of {x : ℝ} {i : ℤ} (h1 : (i : ℝ) < x) (h2 : x < i + 1) : ⌊x⌋ = i := Int.floor_eq_iff.2 ⟨h1.le, h2⟩

/-- the crossing step: `N` passes an integer at `t` while `M` does not -/
lemma cross {N M : ℝ → ℝ} {t : ℝ} {d : ℤ} (hN : ContinuousAt N t) (hM : ContinuousAt M t) (h1 : N t = ⌊N t⌋) (h2 : M t ≠ ⌊M t⌋) {A : Set ℝ}
    (ha : ∃ᶠ u in nhds t, u ∈ A ∧ ⌊N u⌋ + ⌊M u⌋ ≤ d) (hb : ∃ᶠ u in nhds t, d < ⌊N u⌋ + ⌊M u⌋) :
    ∃ u ∈ A, N u ≠ ⌊N u⌋ ∧ M u ≠ ⌊M u⌋ ∧ ⌊N u⌋ + ⌊M u⌋ = d := by
  have e1 := floor_near hM h2
  have e2 : ∀ᶠ u in nhds t, (⌊N t⌋ : ℝ) - 1 < N u ∧ N u < ⌊N t⌋ + 1 :=
    hN.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨v, hv, v1, v2⟩ := (hb.and_eventually (e1.and e2)).exists
  obtain ⟨u, ⟨hu, hu'⟩, u1, u2⟩ := (ha.and_eventually (e1.and e2)).exists
  have fv := floor_of v1.1 v1.2
  have fu := floor_of u1.1 u1.2
  have gv : ⌊N v⌋ < ⌊N t⌋ + 1 := Int.floor_lt.2 (by push_cast; exact v2.2)
  have hlt : N u < ⌊N t⌋ := by
    by_contra hc
    have : ⌊N t⌋ ≤ ⌊N u⌋ := Int.le_floor.2 (not_lt.1 hc)
    omega
  have gu : ⌊N u⌋ = ⌊N t⌋ - 1 := floor_of (by push_cast; exact u2.1) (by push_cast; linarith)
  refine ⟨u, hu, ?_, ?_, by omega⟩
  · rw [gu]; push_cast; exact (u2.1).ne'
  · rw [fu]; exact u1.1.ne'

lemma antidiagonal {N M : ℝ → ℝ} (hN : Continuous N) (hM : Continuous M) {α β : ℝ} (hab : α ≤ β)
    (hno : ∀ u ∈ Icc α β, ¬ (N u = ⌊N u⌋ ∧ M u = ⌊M u⌋)) (hβ : N β ≠ ⌊N β⌋ ∧ M β ≠ ⌊M β⌋) {d : ℤ}
    (h1 : ⌊N α⌋ + ⌊M α⌋ ≤ d) (h2 : d ≤ ⌊N β⌋ + ⌊M β⌋) :
    ∃ u ∈ Icc α β, N u ≠ ⌊N u⌋ ∧ M u ≠ ⌊M u⌋ ∧ ⌊N u⌋ + ⌊M u⌋ = d := by
  rcases h2.eq_or_lt with h2 | h2
  · exact ⟨β, right_mem_Icc.2 hab, hβ.1, hβ.2, h2.symm⟩
  let S : Set ℝ := {u | u ∈ Icc α β ∧ ⌊N u⌋ + ⌊M u⌋ ≤ d}
  have hS : S.Nonempty := ⟨α, left_mem_Icc.2 hab, h1⟩
  have hB : BddAbove S := ⟨β, fun u hu => hu.1.2⟩
  let t := sSup S
  have htm : t ∈ Icc α β := ⟨le_csSup hB ⟨left_mem_Icc.2 hab, h1⟩, csSup_le hS fun u hu => hu.1.2⟩
  have hfr : ∃ᶠ u in nhds t, u ∈ Icc α β ∧ ⌊N u⌋ + ⌊M u⌋ ≤ d := mem_closure_iff_frequently.1 (csSup_mem_closure hS hB)
  have hright : ∀ u, t < u → u ≤ β → d < ⌊N u⌋ + ⌊M u⌋ := by
    intro u h h'
    by_contra hc
    exact absurd (le_csSup hB (show u ∈ S from ⟨⟨htm.1.trans h.le, h'⟩, not_lt.1 hc⟩)) (not_le.2 h)
  have hfr2 : t < β → ∃ᶠ u in nhds t, d < ⌊N u⌋ + ⌊M u⌋ := by
    intro h
    have h3 : ∀ᶠ u in nhdsWithin t (Ioi t), d < ⌊N u⌋ + ⌊M u⌋ := by
      filter_upwards [Ioc_mem_nhdsGT h] with u hu using hright u hu.1 hu.2
    exact h3.frequently.filter_mono nhdsWithin_le_nhds
  by_cases n1 : N t = ⌊N t⌋
  · have n2 : M t ≠ ⌊M t⌋ := fun h => hno t htm ⟨n1, h⟩
    have : t < β := lt_of_le_of_ne htm.2 fun h => hβ.1 (h ▸ n1)
    exact cross hN.continuousAt hM.continuousAt n1 n2 hfr (hfr2 this)
  by_cases n2 : M t = ⌊M t⌋
  · have : t < β := lt_of_le_of_ne htm.2 fun h => hβ.2 (h ▸ n2)
    obtain ⟨u, hu, a, b, c⟩ := cross (d := d) hM.continuousAt hN.continuousAt n2 n1 (by simpa only [add_comm] using hfr)
      (by simpa only [add_comm] using hfr2 this)
    exact ⟨u, hu, b, a, by rw [add_comm]; exact c⟩
  have hloc : ∀ᶠ u in nhds t, ⌊N u⌋ + ⌊M u⌋ = ⌊N t⌋ + ⌊M t⌋ := by
    filter_upwards [floor_near hN.continuousAt n1, floor_near hM.continuousAt n2] with u a b
    rw [floor_of a.1 a.2, floor_of b.1 b.2]
  exfalso
  obtain ⟨u, ⟨_, hu⟩, hu'⟩ := (hfr.and_eventually hloc).exists
  rcases htm.2.eq_or_lt with h | h
  · rw [hu', h] at hu; omega
  · obtain ⟨v, hv, hv'⟩ := ((hfr2 h).and_eventually hloc).exists
    omega

/-! ### The circles `lam x + lam y + z = 0` -/

/-- `cot θ` along the circle, at longitude `π u / 2` -/
noncomputable def kap (lam u : ℝ) : ℝ := -(lam * (cos (π / 2 * u) + sin (π / 2 * u)))
noncomputable def zz (lam u : ℝ) : ℝ := kap lam u / √(1 + kap lam u ^ 2)

lemma root_pos (k : ℝ) : 0 < √(1 + k ^ 2) := Real.sqrt_pos.2 (by positivity)

lemma zz_sq (k : ℝ) : (k / √(1 + k ^ 2)) ^ 2 = k ^ 2 / (1 + k ^ 2) := by
  rw [div_pow, Real.sq_sqrt (by positivity)]

lemma zz_abs (k : ℝ) : |k / √(1 + k ^ 2)| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one, zz_sq, div_lt_one (by positivity)]; linarith

lemma root_one_sub (k : ℝ) : √(1 - (k / √(1 + k ^ 2)) ^ 2) = 1 / √(1 + k ^ 2) := by
  have : 1 - (k / √(1 + k ^ 2)) ^ 2 = 1 / (1 + k ^ 2) := by rw [zz_sq]; field_simp; ring
  rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_one]

lemma kap_of_zz (k : ℝ) : k = (k / √(1 + k ^ 2)) / √(1 - (k / √(1 + k ^ 2)) ^ 2) := by
  rw [root_one_sub]; have := (root_pos k).ne'; field_simp

lemma cont_zz (lam : ℝ) : Continuous (zz lam) := by
  have h : Continuous (kap lam) := by unfold kap; fun_prop
  unfold zz
  exact Continuous.div h (by fun_prop) fun u => (root_pos _).ne'

lemma cont_sg : Continuous sg := by unfold sg; fun_prop

/-- the angle `θ` along the circle -/
noncomputable def th (lam u : ℝ) : ℝ := arccos (zz lam u)

lemma cos_th (lam u : ℝ) : cos (th lam u) = zz lam u := by
  have := abs_lt.1 (zz_abs (kap lam u)); exact cos_arccos this.1.le this.2.le

lemma th_mem (lam u : ℝ) : 0 < th lam u ∧ th lam u < π := by
  have := abs_lt.1 (zz_abs (kap lam u))
  exact ⟨arccos_pos.2 this.2, by rw [th, ← arccos_neg_one]; exact arccos_lt_arccos le_rfl this.1 this.2.le⟩

/-- normal vector of the circle -/
noncomputable def nor (lam : ℝ) : E3 := (1 / √(1 + 2 * lam ^ 2)) • !₂[lam, lam, 1]

lemma nor_norm (lam : ℝ) : ‖nor lam‖ = 1 := by
  have h : 0 < 1 + 2 * lam ^ 2 := by positivity
  have h1 : ‖(!₂[lam, lam, 1] : E3)‖ = √(1 + 2 * lam ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1; simp [Fin.sum_univ_three]; ring
  have h2 := Real.sqrt_pos.2 h
  rw [nor, norm_smul, h1, Real.norm_of_nonneg (by positivity)]
  field_simp

lemma gam_norm (φ θ : ℝ) : ‖gam φ θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [gam, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [sin_sq_add_cos_sq φ, sin_sq_add_cos_sq θ]

lemma gam_inner (lam u θ : ℝ) : inner ℝ (gam (π / 2 * u) θ) (nor lam) = 1 / √(1 + 2 * lam ^ 2) * (cos θ - kap lam u * sin θ) := by
  rw [nor, inner_smul_right]
  congr 1
  simp [gam, PiLp.inner_apply, Fin.sum_univ_three, kap]; ring

lemma sin_th (lam u : ℝ) : sin (th lam u) = 1 / √(1 + kap lam u ^ 2) := by
  rw [th, sin_arccos]; exact root_one_sub _

lemma on_circ (lam u : ℝ) : gam (π / 2 * u) (th lam u) ∈ Circ (nor lam) 0 := by
  refine ⟨gam_norm _ _, ?_⟩
  rw [gam_inner, cos_th, sin_th, zz]; ring

/-- a point of the circle inside a pixel -/
def At (lam : ℝ) (L : ℕ) (u : ℝ) (n m : ℤ) : Prop :=
  (n < L * (XX (⌊u⌋ + 1 / 2) u (zz lam u) + YY (zz lam u) + 1 / 2) ∧ L * (XX (⌊u⌋ + 1 / 2) u (zz lam u) + YY (zz lam u) + 1 / 2) < n + 1) ∧
  (m < L * (XX (⌊u⌋ + 1 / 2) u (zz lam u) - YY (zz lam u) + 1 / 2) ∧ L * (XX (⌊u⌋ + 1 / 2) u (zz lam u) - YY (zz lam u) + 1 / 2) < m + 1)

lemma At.mem {lam : ℝ} {L : ℕ} {u : ℝ} {n m : ℤ} (h : At lam L u n m) : gam (π / 2 * u) (th lam u) ∈ pix L n m := by
  refine ⟨_, _, (th_mem lam u).1, (th_mem lam u).2, rfl, ?_⟩
  rw [Gam_eq, cos_th]
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> [convert a using 1; convert b using 1; convert c using 1; convert d using 1] <;> ring

/-- the pixel also contains a point outside the cap -/
lemma At.out {lam : ℝ} {L : ℕ} {u : ℝ} {n m : ℤ} (h : At lam L u n m) : ∃ p ∈ pix L n m, inner ℝ p (nor lam) < 0 := by
  have c1 : Continuous fun θ => L * (XX (⌊u⌋ + 1 / 2) u (cos θ) + YY (cos θ) + 1 / 2) := by
    have := cont_sg; unfold XX YY; fun_prop
  have c2 : Continuous fun θ => L * (XX (⌊u⌋ + 1 / 2) u (cos θ) - YY (cos θ) + 1 / 2) := by
    have := cont_sg; unfold XX YY; fun_prop
  obtain ⟨a, b⟩ := h
  rw [← cos_th] at a b
  have e1 := c1.continuousAt.eventually (Ioo_mem_nhds a.1 a.2)
  have e2 := c2.continuousAt.eventually (Ioo_mem_nhds b.1 b.2)
  have ht := th_mem lam u
  have e3 : ∀ᶠ θ in nhdsWithin (th lam u) (Ioi (th lam u)), θ ∈ Ioo (th lam u) π := Ioo_mem_nhdsGT ht.2
  obtain ⟨θ, ⟨h1, h2⟩, h3⟩ := (((e1.and e2).filter_mono nhdsWithin_le_nhds).and e3).exists
  refine ⟨gam (π / 2 * u) θ, ⟨_, _, ht.1.trans h3.1, h3.2, rfl, ?_⟩, ?_⟩
  · rw [Gam_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;>
      [convert h1.1 using 1; convert h1.2 using 1; convert h2.1 using 1; convert h2.2 using 1] <;> ring
  · rw [gam_inner]
    refine mul_neg_of_pos_of_neg (by have : 0 < 1 + 2 * lam ^ 2 := by positivity
                                     positivity) ?_
    have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hk : kap lam u * sin (th lam u) = cos (th lam u) := by rw [sin_th, cos_th, zz]; ring
    have h4 := sin_pos_of_pos_of_lt_pi (show 0 < θ - th lam u by linarith [h3.1]) (by linarith [h3.2])
    rw [sin_sub] at h4
    have h5 : (cos θ - kap lam u * sin θ) * sin (th lam u) < 0 := by
      calc _ = cos θ * sin (th lam u) - (kap lam u * sin (th lam u)) * sin θ := by ring
        _ < 0 := by rw [hk]; linarith
    rcases lt_or_ge (cos θ - kap lam u * sin θ) 0 with h7 | h7
    · exact h7
    · exact absurd (mul_nonneg h7 hs.le) (by linarith)

/-! ### Half of the circle, `3/2 ≤ u ≤ 7/2`, in one chart -/

lemma kap_eq (lam u : ℝ) : kap lam u = -(lam * (√2 * cos (π / 2 * u - π / 4))) := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold kap
  rw [cos_sub, cos_pi_div_four, sin_pi_div_four]
  linear_combination (lam / 2 * (cos (π / 2 * u) + sin (π / 2 * u))) * h

lemma kap_nonneg {lam u : ℝ} (hl : 0 ≤ lam) (h1 : 3 / 2 ≤ u) (h2 : u ≤ 7 / 2) : 0 ≤ kap lam u := by
  have hp := pi_pos
  have : cos (π / 2 * u - π / 4) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  rw [kap_eq]
  have := mul_nonneg hl (mul_nonneg (Real.sqrt_nonneg 2) (neg_nonneg.2 this))
  linarith

lemma cos_neg' {u : ℝ} (h1 : 3 / 2 < u) (h2 : u < 7 / 2) : cos (π / 2 * u - π / 4) < 0 := by
  have hp := pi_pos
  exact cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)

lemma zz_le_of_kap {lam u : ℝ} (h0 : 0 ≤ kap lam u) (h : kap lam u ≤ 4 / 5) : zz lam u ≤ 2 / 3 := by
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  rw [zz, zz_sq, div_le_iff₀ (by positivity)]
  nlinarith

lemma zz_nonneg {lam u : ℝ} (h0 : 0 ≤ kap lam u) : 0 ≤ zz lam u := div_nonneg h0 (Real.sqrt_nonneg _)

lemma XX_belt {c u z : ℝ} (h1 : z ≤ 2 / 3) (h2 : -z ≤ 2 / 3) : XX c u z = u := by
  unfold XX; rw [sg_one h1, sg_one h2]; ring

lemma XX_half {lam u : ℝ} (hl : 0 ≤ lam) (hl2 : lam ≤ 4 / 5) (h1 : 3 / 2 ≤ u) (h2 : u ≤ 7 / 2) :
    XX (⌊u⌋ + 1 / 2) u (zz lam u) = XX (5 / 2) u (zz lam u) := by
  have hp := pi_pos
  have k0 := kap_nonneg hl h1 h2
  have z0 := zz_nonneg k0
  have key : kap lam u ≤ lam → XX (⌊u⌋ + 1 / 2) u (zz lam u) = XX (5 / 2) u (zz lam u) := fun h => by
    have := zz_le_of_kap k0 (h.trans hl2)
    rw [XX_belt this (by linarith), XX_belt this (by linarith)]
  rcases le_or_gt u 2 with h | h
  · apply key
    have := sin_nonneg_of_nonneg_of_le_pi (x := π / 2 * u) (by nlinarith) (by nlinarith)
    have := neg_one_le_cos (π / 2 * u)
    unfold kap; nlinarith
  rcases le_or_gt 3 u with h' | h'
  · apply key
    have := cos_nonneg_of_neg_pi_div_two_le_of_le (x := π / 2 * u - 2 * π) (by nlinarith) (by nlinarith)
    rw [cos_sub_two_pi] at this
    have := neg_one_le_sin (π / 2 * u)
    unfold kap; nlinarith
  · have : ⌊u⌋ = 2 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [this]; norm_num

noncomputable def NN (L : ℕ) (lam u : ℝ) : ℝ := L * (XX (5 / 2) u (zz lam u) + YY (zz lam u) + 1 / 2)
noncomputable def MM (L : ℕ) (lam u : ℝ) : ℝ := L * (XX (5 / 2) u (zz lam u) - YY (zz lam u) + 1 / 2)

lemma cont_NN (L : ℕ) (lam : ℝ) : Continuous (NN L lam) := by
  have := cont_sg; have := cont_zz lam; unfold NN XX YY; fun_prop
lemma cont_MM (L : ℕ) (lam : ℝ) : Continuous (MM L lam) := by
  have := cont_sg; have := cont_zz lam; unfold MM XX YY; fun_prop

/-! ### A circle of the family that avoids all corners of the grid -/

lemma YY_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) : YY a < YY b := by
  rcases le_or_gt b (2 / 3) with h | h
  · rw [YY_belt (abs_le.2 ⟨by linarith, by linarith⟩), YY_belt (abs_le.2 ⟨by linarith, h⟩)]; linarith
  rcases le_or_gt (2 / 3) a with h' | h'
  · rw [YY_cap h', YY_cap h.le]
    have := Real.sqrt_lt_sqrt (show 0 ≤ 3 * (1 - b) by linarith) (show 3 * (1 - b) < 3 * (1 - a) by linarith)
    linarith
  · rw [YY_belt (abs_le.2 ⟨by linarith, h'.le⟩), YY_cap h.le, ← sg_cap h.le]
    have : sg b ≤ 1 := min_le_left _ _
    linarith

lemma corner_unique {L : ℕ} (hL : 0 < L) (x y : ℝ) :
    {lam : ℝ | 0 < lam ∧ ∃ u, 3 / 2 < u ∧ u < 7 / 2 ∧ NN L lam u = x ∧ MM L lam u = y}.Subsingleton := by
  rintro lam ⟨hl, u, a1, a2, a3, a4⟩ lam' ⟨hl', u', b1, b2, b3, b4⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have e1 := mul_left_cancel₀ hL'.ne' (a3.trans b3.symm)
  have e2 := mul_left_cancel₀ hL'.ne' (a4.trans b4.symm)
  have eY : YY (zz lam u) = YY (zz lam' u') := by linarith
  have eX : XX (5 / 2) u (zz lam u) = XX (5 / 2) u' (zz lam' u') := by linarith
  have z0 := zz_nonneg (kap_nonneg hl.le a1.le a2.le)
  have z0' := zz_nonneg (kap_nonneg hl'.le b1.le b2.le)
  have z1 := (abs_lt.1 (zz_abs (kap lam u))).2
  have z1' := (abs_lt.1 (zz_abs (kap lam' u'))).2
  have ez : zz lam u = zz lam' u' := by
    rcases lt_trichotomy (zz lam u) (zz lam' u') with h | h | h
    · exact absurd eY (YY_strict z0 h z1').ne
    · exact h
    · exact absurd eY.symm (YY_strict z0' h z1).ne
  have eu : u = u' := by
    rw [ez] at eX
    unfold XX at eX
    have s1 := sg_pos z1'
    have s2 : 0 < sg (-zz lam' u') := sg_pos (by linarith)
    have := mul_right_cancel₀ (mul_pos s1 s2).ne' (add_left_cancel eX)
    linarith
  subst eu
  have ek : kap lam u = kap lam' u := by
    rw [kap_of_zz (kap lam u), kap_of_zz (kap lam' u)]
    unfold zz at ez; rw [ez]
  rw [kap_eq, kap_eq] at ek
  have hc := cos_neg' a1 a2
  have h2 : √2 * cos (π / 2 * u - π / 4) ≠ 0 := mul_ne_zero (by positivity) hc.ne
  exact mul_right_cancel₀ h2 (neg_injective ek)

lemma exists_good {L : ℕ} (hL : 0 < L) : ∃ lam : ℝ, 7 / 10 < lam ∧ lam < 4 / 5 ∧
    ∀ u, 3 / 2 < u → u < 7 / 2 → ¬ (NN L lam u = ⌊NN L lam u⌋ ∧ MM L lam u = ⌊MM L lam u⌋) := by
  have hc : (⋃ (i : ℤ) (j : ℤ), {lam : ℝ | 0 < lam ∧ ∃ u, 3 / 2 < u ∧ u < 7 / 2 ∧ NN L lam u = i ∧ MM L lam u = j}).Countable :=
    countable_iUnion fun i => countable_iUnion fun j => (corner_unique hL _ _).countable
  by_contra hno
  push Not at hno
  have hsub : Ioo (7 / 10 : ℝ) (4 / 5) ⊆ ⋃ (i : ℤ) (j : ℤ), {lam : ℝ | 0 < lam ∧ ∃ u, 3 / 2 < u ∧ u < 7 / 2 ∧ NN L lam u = i ∧ MM L lam u = j} := by
    rintro lam ⟨h1, h2⟩
    obtain ⟨u, a, b, c, d⟩ := hno lam h1 h2
    exact mem_iUnion₂.2 ⟨_, _, by linarith, u, a, b, c, d⟩
  have h1 := (hc.mono hsub).le_aleph0
  rw [Cardinal.mk_Ioo_real (by norm_num)] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

/-! ### The two ends of the half circle -/

lemma sin_est {δ x : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1 / 10) (hx : x = π / 2 * δ) : 1.559 * δ ≤ sin x ∧ sin x ≤ 1.5709 * δ := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : 1.5707 * δ ≤ x := by rw [hx]; exact mul_le_mul_of_nonneg_right (by linarith) d0.le
  have x2 : x ≤ 1.5709 * δ := by rw [hx]; exact mul_le_mul_of_nonneg_right (by linarith) d0.le
  have s2 : x - x ^ 3 / 6 < sin x := sin_gt_sub_cube x0
  have x3 : x ≤ 0.158 := by linarith
  have x4 : x ^ 2 ≤ 0.158 ^ 2 := pow_le_pow_left₀ x0.le x3 2
  have x5 : x ^ 3 ≤ 0.025 * x := by rw [show x ^ 3 = x ^ 2 * x by ring]; exact mul_le_mul_of_nonneg_right (by linarith) x0.le
  exact ⟨by linarith, (sin_lt x0).le.trans x2⟩

lemma kap_est {δ lam : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1 / 10) (h1 : 7 / 10 < lam) (h2 : lam < 4 / 5) :
    1.54 * δ ≤ kap lam (3 / 2 + δ) ∧ kap lam (3 / 2 + δ) ≤ 1.78 * δ := by
  obtain ⟨s1, s2⟩ := sin_est d0 d1 rfl
  have r1 : 1.4142 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have r2 : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hk : kap lam (3 / 2 + δ) = lam * √2 * sin (π / 2 * δ) := by
    rw [kap_eq, show π / 2 * (3 / 2 + δ) - π / 4 = π / 2 * δ + π / 2 by ring, cos_add_pi_div_two]; ring
  have q1 : 0.7 * 1.4142 ≤ lam * √2 := mul_le_mul (by linarith) r1.le (by norm_num) (by linarith)
  have q2 : lam * √2 ≤ 0.8 * 1.4143 := mul_le_mul (by linarith) r2.le (by positivity) (by norm_num)
  have e1 : 0.7 * 1.4142 * (1.559 * δ) ≤ lam * √2 * sin (π / 2 * δ) := mul_le_mul q1 s1 (by positivity) (by linarith)
  have e2 : lam * √2 * sin (π / 2 * δ) ≤ 0.8 * 1.4143 * (1.5709 * δ) := mul_le_mul q2 s2 (by linarith) (by norm_num)
  rw [hk]
  exact ⟨by linarith, by linarith⟩

lemma zz_est {δ lam : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1 / 10) (h1 : 7 / 10 < lam) (h2 : lam < 4 / 5) :
    4 / 3 * δ < zz lam (3 / 2 + δ) ∧ zz lam (3 / 2 + δ) ≤ 1.78 * δ := by
  obtain ⟨k1, k2⟩ := kap_est d0 d1 h1 h2
  unfold zz
  set k := kap lam (3 / 2 + δ)
  have k0 : 0 < k := by linarith
  have k3 : k ^ 2 ≤ 0.178 ^ 2 := pow_le_pow_left₀ k0.le (by linarith) 2
  have t1 : 1 ≤ √(1 + k ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg k])
  have t2 : √(1 + k ^ 2) ≤ 1.1 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  refine ⟨?_, (div_le_self k0.le t1).trans k2⟩
  rw [lt_div_iff₀ (by linarith)]
  calc 4 / 3 * δ * √(1 + k ^ 2) ≤ 4 / 3 * δ * 1.1 := mul_le_mul_of_nonneg_left t2 (by positivity)
    _ < k := by linarith

lemma start {L : ℕ} (hL : 0 < L) {lam : ℝ} (h1 : 7 / 10 < lam) (h2 : lam < 4 / 5) :
    (2 * L < NN L lam (3 / 2 + 1 / (10 * L)) ∧ NN L lam (3 / 2 + 1 / (10 * L)) < 2 * L + 1) ∧
    (2 * L - 1 < MM L lam (3 / 2 + 1 / (10 * L)) ∧ MM L lam (3 / 2 + 1 / (10 * L)) < 2 * L) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have dL : L * (1 / (10 * (L : ℝ))) = 1 / 10 := by field_simp
  have d0 : 0 < 1 / (10 * (L : ℝ)) := by positivity
  have d1 : 1 / (10 * (L : ℝ)) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  generalize 1 / (10 * (L : ℝ)) = δ at *
  obtain ⟨z2, z1⟩ := zz_est d0 d1 h1 h2
  unfold NN MM
  generalize zz lam (3 / 2 + δ) = z at *
  have hY : YY z = 3 / 4 * z := YY_belt (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [hY, XX_belt (by linarith) (by linarith)]
  have L0 : (0 : ℝ) < L := by linarith
  have w1 : L * z ≤ L * (1.78 * δ) := mul_le_mul_of_nonneg_left z1 L0.le
  have w2 : L * (4 / 3 * δ) < L * z := mul_lt_mul_of_pos_left z2 L0
  have w3 : L * (1.78 * δ) = 0.178 := by linear_combination (1.78 : ℝ) * dL
  have w4 : L * (4 / 3 * δ) = 4 / 30 := by linear_combination (4 / 3 : ℝ) * dL
  have e1 : (L : ℝ) * (3 / 2 + δ + 3 / 4 * z + 1 / 2) = 2 * L + L * δ + 3 / 4 * (L * z) := by ring
  have e2 : (L : ℝ) * (3 / 2 + δ - 3 / 4 * z + 1 / 2) = 2 * L + L * δ - 3 / 4 * (L * z) := by ring
  rw [e1, e2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma zz_refl (lam u : ℝ) : zz lam (5 - u) = zz lam u := by
  have : kap lam (5 - u) = kap lam u := by
    unfold kap
    rw [show π / 2 * (5 - u) = π / 2 - π / 2 * u + 2 * π by ring, cos_add_two_pi, sin_add_two_pi, cos_pi_div_two_sub, sin_pi_div_two_sub, add_comm]
  unfold zz; rw [this]

lemma NN_refl (L : ℕ) (lam u : ℝ) : NN L lam (5 - u) = 6 * L - MM L lam u := by
  unfold NN MM; rw [zz_refl]; unfold XX; ring
lemma MM_refl (L : ℕ) (lam u : ℝ) : MM L lam (5 - u) = 6 * L - NN L lam u := by
  unfold NN MM; rw [zz_refl]; unfold XX; ring

lemma zz_add_two (lam u : ℝ) : zz lam (u + 2) = -zz lam u := by
  have : kap lam (u + 2) = -kap lam u := by
    unfold kap
    rw [show π / 2 * (u + 2) = π / 2 * u + π by ring, cos_add_pi, sin_add_pi]; ring
  unfold zz; rw [this, neg_sq, neg_div]

/-- the opposite half of the circle -/
lemma At.shift {lam : ℝ} {L : ℕ} {u : ℝ} {n m : ℤ} (h : At lam L u n m) : At lam L (u + 2) (m + 2 * L) (n + 2 * L) := by
  have hX : XX (⌊u + 2⌋ + 1 / 2) (u + 2) (zz lam (u + 2)) = XX (⌊u⌋ + 1 / 2) u (zz lam u) + 2 := by
    rw [zz_add_two, show u + 2 = u + (2 : ℤ) by push_cast; ring, Int.floor_add_intCast]
    unfold XX; rw [neg_neg]; push_cast; ring
  unfold At at h ⊢
  rw [hX, zz_add_two, YY_neg]
  push_cast
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- `4L + 1` pixels on one half of the circle -/
lemma half {L : ℕ} (hL : 0 < L) : ∃ lam : ℝ, ∀ k : Fin (4 * L + 1), ∃ (n m : ℤ) (u : ℝ), At lam L u n m ∧ n + m = 4 * L - 1 + (k : ℕ) ∧
    ((k : ℕ) = 0 → n = 2 * L) ∧ ((k : ℕ) = 4 * L → n = 4 * L) := by
  obtain ⟨lam, h1, h2, hno⟩ := exists_good hL
  refine ⟨lam, fun k => ?_⟩
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := start hL h1 h2
  have d0 : 0 < 1 / (10 * (L : ℝ)) := by positivity
  have d1 : 1 / (10 * (L : ℝ)) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set α : ℝ := 3 / 2 + 1 / (10 * L) with hα
  have b1 := NN_refl L lam α
  have b2 := MM_refl L lam α
  have hat : ∀ u, 3 / 2 < u → u < 7 / 2 → NN L lam u ≠ ⌊NN L lam u⌋ → MM L lam u ≠ ⌊MM L lam u⌋ → At lam L u ⌊NN L lam u⌋ ⌊MM L lam u⌋ := by
    intro u h3 h4 h5 h6
    unfold At
    rw [XX_half (by linarith) h2.le h3.le h4.le]
    exact ⟨⟨lt_of_le_of_ne (Int.floor_le _) h5.symm, Int.lt_floor_add_one _⟩, lt_of_le_of_ne (Int.floor_le _) h6.symm, Int.lt_floor_add_one _⟩
  have fα : ⌊NN L lam α⌋ = 2 * L := floor_of (by push_cast; exact a1) (by push_cast; exact a2)
  have gα : ⌊MM L lam α⌋ = 2 * L - 1 := floor_of (by push_cast; exact a3) (by push_cast; linarith)
  have fβ : ⌊NN L lam (5 - α)⌋ = 4 * L := floor_of (by push_cast; linarith) (by push_cast; linarith)
  have gβ : ⌊MM L lam (5 - α)⌋ = 4 * L - 1 := floor_of (by push_cast; linarith) (by push_cast; linarith)
  have nα : NN L lam α ≠ ⌊NN L lam α⌋ ∧ MM L lam α ≠ ⌊MM L lam α⌋ := by
    rw [fα, gα]; push_cast; exact ⟨a1.ne', a3.ne'⟩
  have nβ : NN L lam (5 - α) ≠ ⌊NN L lam (5 - α)⌋ ∧ MM L lam (5 - α) ≠ ⌊MM L lam (5 - α)⌋ := by
    rw [fβ, gβ]; push_cast; exact ⟨by intro h; linarith, by intro h; linarith⟩
  by_cases k0 : (k : ℕ) = 0
  · refine ⟨_, _, α, hat α (by linarith) (by linarith) nα.1 nα.2, ?_, fun _ => fα, fun h => by omega⟩
    rw [fα, gα, k0]; push_cast; ring
  by_cases k1 : (k : ℕ) = 4 * L
  · refine ⟨_, _, 5 - α, hat _ (by linarith) (by linarith) nβ.1 nβ.2, ?_, fun h => by omega, fun _ => fβ⟩
    rw [fβ, gβ, k1]; push_cast; ring
  have hk := k.2
  obtain ⟨u, ⟨u1, u2⟩, c1, c2, c3⟩ := antidiagonal (cont_NN L lam) (cont_MM L lam) (α := α) (β := 5 - α) (by linarith)
    (fun u hu => hno u (by linarith [hu.1]) (by linarith [hu.2])) nβ (d := 4 * L - 1 + (k : ℕ)) (by rw [fα, gα]; omega) (by rw [fβ, gβ]; omega)
  exact ⟨_, _, u, hat u (by linarith) (by linarith) c1 c2, c3, fun h => absurd h k0, fun h => absurd h k1⟩

/-- **Main lemma.** At every resolution some great circle meets the interiors of `8L + 2` pixels, and
each of these pixels also has a point outside the cap. -/
theorem many {L : ℕ} (hL : 0 < L) : ∃ lam : ℝ, (8 * L + 2 : ℕ) ≤
    {S ∈ Pixels L | (S ∩ Circ (nor lam) 0).Nonempty ∧ ∃ p ∈ S, inner ℝ p (nor lam) < 0}.encard := by
  obtain ⟨lam, h⟩ := half hL
  choose n m u hat hs h0 h1 using h
  refine ⟨lam, ?_⟩
  let N : Bool × Fin (4 * L + 1) → ℤ := fun x => if x.1 then m x.2 + 2 * L else n x.2
  let M : Bool × Fin (4 * L + 1) → ℤ := fun x => if x.1 then n x.2 + 2 * L else m x.2
  have hA : ∀ x, ∃ v, At lam L v (N x) (M x) := by
    rintro ⟨b, k⟩
    cases b
    · exact ⟨_, hat k⟩
    · exact ⟨_, (hat k).shift⟩
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hinj : Function.Injective fun x => pix L (N x) (M x) := by
    intro x y hxy
    obtain ⟨v, hv⟩ := hA x
    have hv' := hv.mem
    simp only at hxy
    obtain ⟨j, j1, j2⟩ := pix_index hv' (hxy ▸ hv')
    have key : ∀ T : ℤ, T = 8 * L * j → -(8 * L) < T → T ≤ 8 * L → (j = 0 ∧ T = 0) ∨ (j = 1 ∧ T = 8 * L) := by
      intro T h1 h2 h3
      have : -1 < j := by by_contra hc; nlinarith
      have : j ≤ 1 := by by_contra hc; nlinarith
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact .inl ⟨rfl, by linarith⟩
      · exact .inr ⟨rfl, by linarith⟩
    obtain ⟨b, k⟩ := x
    obtain ⟨b', k'⟩ := y
    have s1 := hs k; have s2 := hs k'
    have l1 := k.2; have l2 := k'.2
    cases b <;> cases b' <;> simp only [N, M, if_true, Bool.false_eq_true, if_false] at j1 j2
    · have := key ((k' : ℕ) - (k : ℕ)) (by linarith) (by omega) (by omega)
      have : k = k' := Fin.ext (by omega)
      rw [this]
    · exfalso
      rcases key (4 * L + (k' : ℕ) - (k : ℕ)) (by linarith) (by omega) (by omega) with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · have a := h0 k' (by omega); have b := h1 k (by omega); omega
      · have a := h1 k' (by omega); have b := h0 k (by omega); omega
    · exfalso
      have h2 : (4 * L + (k : ℕ) - (k' : ℕ) : ℤ) = 8 * L * (-j) := by linarith
      have : -1 < -j := by by_contra hc; nlinarith
      have : -j ≤ 1 := by by_contra hc; nlinarith
      obtain rfl | rfl : j = 0 ∨ j = -1 := by omega
      · have a := h0 k (by omega); have b := h1 k' (by omega); omega
      · have a := h1 k (by omega); have b := h0 k' (by omega); omega
    · have := key ((k' : ℕ) - (k : ℕ)) (by linarith) (by omega) (by omega)
      have : k = k' := Fin.ext (by omega)
      rw [this]
  have hsub : range (fun x => pix L (N x) (M x)) ⊆
      {S ∈ Pixels L | (S ∩ Circ (nor lam) 0).Nonempty ∧ ∃ p ∈ S, inner ℝ p (nor lam) < 0} := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := hA x
    exact ⟨⟨_, _, rfl, _, hv.mem⟩, ⟨_, hv.mem, on_circ lam v⟩, hv.out⟩
  refine le_trans ?_ (encard_le_encard hsub)
  rw [hinj.encard_range, ENat.card_eq_coe_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  exact_mod_cast (by omega : 8 * L + 2 ≤ 2 * (4 * L + 1))

/-! ### The conjecture -/

theorem Iint_ge {L : ℕ} (hL : 0 < L) : (8 * L + 2 : ℕ) ≤ Iint L := by
  obtain ⟨lam, h⟩ := many hL
  refine h.trans ((encard_le_encard ?_).trans
    (le_iSup₂_of_le (nor lam) (nor_norm lam) (le_iSup₂_of_le (0 : ℝ) ⟨by norm_num, by norm_num⟩ le_rfl)))
  exact fun S hS => ⟨hS.1, hS.2.1⟩

theorem I_ge {L : ℕ} (hL : 0 < L) : (8 * L + 2 : ℕ) ≤ I L := by
  obtain ⟨lam, h⟩ := many hL
  refine h.trans ((encard_le_encard ?_).trans
    (le_iSup₂_of_le (nor lam) (nor_norm lam) (le_iSup₂_of_le (0 : ℝ) ⟨by norm_num, by norm_num⟩ le_rfl)))
  exact fun S hS => ⟨hS.1, hS.2.1.mono (inter_subset_inter_left _ subset_closure)⟩

theorem Icut_ge {L : ℕ} (hL : 0 < L) : (8 * L + 2 : ℕ) ≤ Icut L := by
  obtain ⟨lam, h⟩ := many hL
  refine h.trans ((encard_le_encard ?_).trans
    (le_iSup₂_of_le (nor lam) (nor_norm lam) (le_iSup₂_of_le (0 : ℝ) ⟨by norm_num, by norm_num⟩ le_rfl)))
  rintro S ⟨h1, ⟨p, hp, hp1, hp2⟩, q, hq, hq2⟩
  exact ⟨h1, ⟨p, subset_closure hp, hp1, hp2.ge⟩, fun hc => absurd (hc (subset_closure hq)).2 (not_le.2 hq2)⟩

/-- **Conjecture 1 is false at every resolution `ℓ`**, whether "a pixel is met by the cap" means that the closed
pixel meets the boundary circle, that its interior does, or that the pixel meets the cap without
lying inside it. The true maximum is at least `2^(3+ℓ) + 2`. -/
theorem conjecture_false (l : ℕ) :
    ((2 ^ (3 + l) + 2 : ℕ) ≤ I (2 ^ l) ∧ (2 ^ (3 + l) + 2 : ℕ) ≤ Iint (2 ^ l) ∧ (2 ^ (3 + l) + 2 : ℕ) ≤ Icut (2 ^ l)) ∧
    I (2 ^ l) ≠ (2 ^ (3 + l) : ℕ) ∧ Iint (2 ^ l) ≠ (2 ^ (3 + l) : ℕ) ∧ Icut (2 ^ l) ≠ (2 ^ (3 + l) : ℕ) := by
  have e : 2 ^ (3 + l) + 2 = 8 * 2 ^ l + 2 := by rw [pow_add]; norm_num
  have h0 : 0 < 2 ^ l := by positivity
  have h1 := I_ge h0; have h2 := Iint_ge h0; have h3 := Icut_ge h0
  rw [← e] at h1 h2 h3
  have key : ∀ x : ℕ∞, (2 ^ (3 + l) + 2 : ℕ) ≤ x → x ≠ (2 ^ (3 + l) : ℕ) := by
    rintro x hx rfl
    have : 2 ^ (3 + l) + 2 ≤ 2 ^ (3 + l) := by exact_mod_cast hx
    omega
  exact ⟨⟨h1, h2, h3⟩, key _ h1, key _ h2, key _ h3⟩

end Healpix
#print axioms Healpix.conjecture_false
