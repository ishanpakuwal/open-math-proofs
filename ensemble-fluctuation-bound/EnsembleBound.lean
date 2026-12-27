import Mathlib

/-!
# The lower bound on fluctuations fails for ensembles of tight-coupling thermal machines

M. Gerry, N. Kalantar, D. Segal, "Bounds on fluctuations for ensembles of quantum thermal
machines", J. Phys. A 55 (2022) 104005, arXiv:2109.03526.
-/

open Filter Topology Real Matrix

namespace Ensemble

/-- `Violates a₁ b₁ J₁ S₁ a₂ b₂ J₂ S₂`: two independent tight-coupling machines, machine `k` with
mean cycle current `J k` and noise `S k`, output `a k` and input `b k` per cycle.  The ratio of the
total output noise to the total input noise is strictly below the squared efficiency of the pair,
that is, the lower bound `η₂² ≤ η₂⁽²⁾` fails. -/
def Violates (a₁ b₁ J₁ S₁ a₂ b₂ J₂ S₂ : ℝ) : Prop :=
  (a₁ ^ 2 * S₁ + a₂ ^ 2 * S₂) / (b₁ ^ 2 * S₁ + b₂ ^ 2 * S₂) <
    ((a₁ * J₁ + a₂ * J₂) / (b₁ * J₁ + b₂ * J₂)) ^ 2

theorem Violates.neg {a₁ b₁ J₁ S₁ a₂ b₂ J₂ S₂ : ℝ} (h : Violates a₁ b₁ (-J₁) S₁ a₂ b₂ (-J₂) S₂) :
    Violates a₁ b₁ J₁ S₁ a₂ b₂ J₂ S₂ := by
  unfold Violates at *
  rwa [show a₁ * -J₁ + a₂ * -J₂ = -(a₁ * J₁ + a₂ * J₂) by ring,
    show b₁ * -J₁ + b₂ * -J₂ = -(b₁ * J₁ + b₂ * J₂) by ring, neg_div_neg_eq] at h

/-- The mechanism.  If the second machine is noisier per unit of current and only slightly less
efficient than the first, the pair violates the bound. -/
theorem eventually_violates {l : Filter ℝ} {x₀ : ℝ} (hl : l ≤ 𝓝 x₀) {a b J S : ℝ → ℝ}
    {a₁ b₁ J₁ S₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hJ₁ : 0 < J₁) (hS₁ : 0 < S₁)
    (ha : ContinuousAt a x₀) (hb : ContinuousAt b x₀) (hJ : ContinuousAt J x₀)
    (hS : ContinuousAt S x₀) (ea : a x₀ = a₁) (eb : b x₀ = b₁) (hJ₀ : 0 < J x₀) (hS₀ : 0 < S x₀)
    (noisier : S₁ / J₁ < S x₀ / J x₀) (less : ∀ᶠ x in l, a x / b x < a₁ / b₁) :
    ∀ᶠ x in l, Violates a₁ b₁ J₁ S₁ (a x) (b x) (J x) (S x) := by
  set p : ℝ → ℝ := fun x => b x * J x / (b₁ * J₁ + b x * J x)
  set q : ℝ → ℝ := fun x => b x ^ 2 * S x / (b₁ ^ 2 * S₁ + b x ^ 2 * S x)
  set η := a₁ / b₁
  have hη : 0 < η := div_pos ha₁ hb₁
  have hb₀ : 0 < b x₀ := eb ▸ hb₁
  have pc : ContinuousAt p x₀ := (hb.mul hJ).div (continuousAt_const.add (hb.mul hJ)) (by positivity)
  have qc : ContinuousAt q x₀ := ((hb.pow 2).mul hS).div
    (continuousAt_const.add ((hb.pow 2).mul hS)) (by positivity)
  have pq : p x₀ < q x₀ := by
    simp only [p, q, eb]
    rw [div_lt_div_iff₀ hJ₁ hJ₀] at noisier
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < b₁ ^ 3 := by positivity
    nlinarith [mul_lt_mul_of_pos_left noisier this]
  have hc : ContinuousAt (fun x => a x / b x) x₀ := ha.div hb hb₀.ne'
  -- the sign-determining factor
  have fc : ContinuousAt (fun x => 2 * η * (p x - q x) + (a x / b x - η) * (p x ^ 2 - q x)) x₀ :=
    ((continuousAt_const.mul (pc.sub qc))).add ((hc.sub continuousAt_const).mul ((pc.pow 2).sub qc))
  have f0 : 2 * η * (p x₀ - q x₀) + (a x₀ / b x₀ - η) * (p x₀ ^ 2 - q x₀) < 0 := by
    rw [ea, eb, sub_self, zero_mul, add_zero]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have e1 := hl (fc.eventually_lt continuousAt_const f0)
  have e2 := hl (hb.eventually_const_lt hb₀)
  have e3 := hl (hJ.eventually_const_lt hJ₀)
  have e4 := hl (hS.eventually_const_lt hS₀)
  filter_upwards [e1, e2, e3, e4, less] with x h1 h2 h3 h4 h5
  have key : 0 < (a x / b x - η) *
      (2 * η * (p x - q x) + (a x / b x - η) * (p x ^ 2 - q x)) :=
    mul_pos_of_neg_of_neg (by linarith) h1
  have L : (a₁ ^ 2 * S₁ + a x ^ 2 * S x) / (b₁ ^ 2 * S₁ + b x ^ 2 * S x) =
      η ^ 2 + q x * ((a x / b x) ^ 2 - η ^ 2) := by
    simp only [q, η]; field_simp; ring
  have R : (a₁ * J₁ + a x * J x) / (b₁ * J₁ + b x * J x) = η + p x * (a x / b x - η) := by
    simp only [p, η]; field_simp; ring
  unfold Violates
  rw [L, R]
  nlinarith [key]

/-! ## Thermoelectric junctions -/

/-- Fermi function. -/
noncomputable def fermi (β μ ε : ℝ) : ℝ := 1 / (exp (β * (ε - μ)) + 1)

/-- Transmission coefficients of the resonant level, below Eq. (31). -/
noncomputable def T1 (ΓL ΓR : ℝ) : ℝ := ΓL * ΓR / (ΓL + ΓR)
noncomputable def T2 (ΓL ΓR : ℝ) : ℝ := 2 * ΓL ^ 2 * ΓR ^ 2 / (ΓL + ΓR) ^ 3

/-- Mean charge current, Eq. (31). -/
noncomputable def current (βL βR μL μR ΓL ΓR ε : ℝ) : ℝ :=
  T1 ΓL ΓR * (fermi βL μL ε - fermi βR μR ε)

/-- Charge noise, Eq. (31). -/
noncomputable def noise (βL βR μL μR ΓL ΓR ε : ℝ) : ℝ :=
  T1 ΓL ΓR * (fermi βL μL ε * (1 - fermi βR μR ε) + fermi βR μR ε * (1 - fermi βL μL ε)) -
    T2 ΓL ΓR * (fermi βL μL ε - fermi βR μR ε) ^ 2

theorem fermi_pos (β μ ε : ℝ) : 0 < fermi β μ ε := by unfold fermi; positivity
theorem fermi_lt_one (β μ ε : ℝ) : fermi β μ ε < 1 := by
  unfold fermi
  rw [div_lt_one (by positivity)]
  linarith [exp_pos (β * (ε - μ))]
theorem fermi_cont (β μ : ℝ) : Continuous (fermi β μ) := by
  unfold fermi
  have h : Continuous fun ε : ℝ => exp (β * (ε - μ)) + 1 := by fun_prop
  exact continuous_const.div h (fun ε => (by positivity : (0 : ℝ) < exp (β * (ε - μ)) + 1).ne')

theorem noise_eq {ΓL ΓR : ℝ} (hL : 0 < ΓL) (hR : 0 < ΓR) (βL βR μL μR ε : ℝ) :
    noise βL βR μL μR ΓL ΓR ε = T1 ΓL ΓR *
      (fermi βL μL ε * (1 - fermi βR μR ε) + fermi βR μR ε * (1 - fermi βL μL ε) -
        2 * ΓL * ΓR / (ΓL + ΓR) ^ 2 * (fermi βL μL ε - fermi βR μR ε) ^ 2) := by
  unfold noise T1 T2; field_simp

theorem noise_pos {ΓL ΓR : ℝ} (hL : 0 < ΓL) (hR : 0 < ΓR) (βL βR μL μR ε : ℝ) :
    0 < noise βL βR μL μR ΓL ΓR ε := by
  rw [noise_eq hL hR]
  have h1 := fermi_pos βL μL ε
  have h2 := fermi_pos βR μR ε
  have h3 := fermi_lt_one βL μL ε
  have h4 := fermi_lt_one βR μR ε
  set x := fermi βL μL ε
  set y := fermi βR μR ε
  have ht : 2 * ΓL * ΓR / (ΓL + ΓR) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (ΓL - ΓR)]
  refine mul_pos (by unfold T1; positivity) ?_
  have h5 : 2 * ΓL * ΓR / (ΓL + ΓR) ^ 2 * (x - y) ^ 2 ≤ 1 * (x - y) ^ 2 :=
    mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  nlinarith [mul_pos h1 (sub_pos.2 h3), mul_pos h2 (sub_pos.2 h4)]

/-- **Thermoelectric refrigerators.**  Take any junction that works as a refrigerator, at any
temperatures and chemical potentials.  There are couplings such that every junction with these
couplings and a level slightly below the given one also refrigerates, and violates the lower
bound together with the given one.  Output and input per electron are `ε - μL` and `μL - μR`. -/
theorem thermoelectric {βL βR μL μR : ℝ} (hμ : μR < μL) {ΓL ΓR ε : ℝ} (hL : 0 < ΓL) (hR : 0 < ΓR)
    (hε : μL < ε) (cool : 0 < current βL βR μL μR ΓL ΓR ε) :
    ∃ ΓL' > 0, ∃ ΓR' > 0, ∀ᶠ ε' in 𝓝[<] ε, μL < ε' ∧ 0 < current βL βR μL μR ΓL' ΓR' ε' ∧
      Violates (ε - μL) (μL - μR) (current βL βR μL μR ΓL ΓR ε) (noise βL βR μL μR ΓL ΓR ε)
        (ε' - μL) (μL - μR) (current βL βR μL μR ΓL' ΓR' ε')
        (noise βL βR μL μR ΓL' ΓR' ε') := by
  set r := ΓL * ΓR / (ΓL + ΓR) ^ 2 with hr
  have r0 : 0 < r := by positivity
  have hT : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < T1 x y := fun hx hy => by unfold T1; positivity
  have hd : 0 < fermi βL μL ε - fermi βR μR ε := (mul_pos_iff_of_pos_left (hT hL hR)).1 cool
  have cont : Continuous (current βL βR μL μR 1 r) := by
    unfold current; exact continuous_const.mul ((fermi_cont _ _).sub (fermi_cont _ _))
  have contS : Continuous (noise βL βR μL μR 1 r) := by
    have h1 := fermi_cont βL μL
    have h2 := fermi_cont βR μR
    unfold noise; fun_prop
  have cool' : 0 < current βL βR μL μR 1 r ε := mul_pos (hT one_pos r0) hd
  refine ⟨1, one_pos, r, r0, ?_⟩
  have e1 : ∀ᶠ ε' in 𝓝[<] ε, μL < ε' := nhdsWithin_le_nhds (eventually_gt_nhds hε)
  have e2 : ∀ᶠ ε' in 𝓝[<] ε, 0 < current βL βR μL μR 1 r ε' :=
    nhdsWithin_le_nhds (cont.continuousAt.eventually_const_lt cool')
  refine e1.and (e2.and ?_)
  refine eventually_violates (x₀ := ε) nhdsWithin_le_nhds (a := fun x => x - μL)
    (b := fun _ => μL - μR) (sub_pos.2 hε) (sub_pos.2 hμ) cool (noise_pos hL hR ..)
    (by fun_prop) continuousAt_const cont.continuousAt contS.continuousAt rfl rfl cool'
    (noise_pos one_pos r0 ..) ?_ ?_
  · rw [noise_eq hL hR, noise_eq one_pos r0, current, current,
      mul_div_mul_left _ _ (hT hL hR).ne', mul_div_mul_left _ _ (hT one_pos r0).ne']
    refine div_lt_div_of_pos_right (sub_lt_sub_left (mul_lt_mul_of_pos_right ?_ (by positivity)) _) hd
    have : 2 * ΓL * ΓR / (ΓL + ΓR) ^ 2 = 2 * r := by rw [hr]; ring
    rw [this, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos r0 r0, mul_pos r0 (mul_pos r0 r0)]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_lt_div_of_pos_right (sub_lt_sub_right hx _) (sub_pos.2 hμ)

/-! ## Three-level machines

The states are 0, 1, 2.  The cold bath drives 0-1 (rates `p₀` up, `m₀` down), the work bath 1-2
(rates `p₁` up, `m₁` down), the hot bath 0-2 (rates `p₂` down, `m₂` up).  A cooling cycle is
0 → 1 → 2 → 0. -/

section rates
variable (p₀ p₁ p₂ m₀ m₁ m₂ : ℝ)

def c1 : ℝ := p₀ * p₁ + m₂ * p₁ + m₂ * m₀ + p₁ * p₂ + m₀ * p₂ + m₀ * m₁ + p₂ * p₀ + m₁ * p₀ + m₁ * m₂
def c2 : ℝ := p₀ + p₁ + p₂ + m₀ + m₁ + m₂
/-- Mean number of cooling cycles per unit time. -/
noncomputable def cyc : ℝ := (p₀ * p₁ * p₂ - m₀ * m₁ * m₂) / c1 p₀ p₁ p₂ m₀ m₁ m₂
/-- Second cumulant (per unit time) of the number of cooling cycles. -/
noncomputable def cycNoise : ℝ :=
  (p₀ * p₁ * p₂ + m₀ * m₁ * m₂ - 2 * c2 p₀ p₁ p₂ m₀ m₁ m₂ * cyc p₀ p₁ p₂ m₀ m₁ m₂ ^ 2) /
    c1 p₀ p₁ p₂ m₀ m₁ m₂

/-- Generator of the master equation, with counting field `z`.  Each quantum from the cold, work and
hot bath is counted with weight `aq`, `aw`, `ah`. -/
noncomputable def gen (aq aw ah z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(p₀ + m₂), m₀ * exp (-(aq * z)), p₂ * exp (-(ah * z));
     p₀ * exp (aq * z), -(m₀ + p₁), m₁ * exp (-(aw * z));
     m₂ * exp (ah * z), p₁ * exp (aw * z), -(m₁ + p₂)]

/-- **Current and noise from full counting statistics.**  Let `lam z` be the eigenvalue of the
counting generator that vanishes at `z = 0`.  Its first two derivatives at zero are the mean and the
variance of the counted heat.  They equal `A * cyc` and `A² * cycNoise` with
`A = aq + aw - ah`, so the three heat currents are strictly proportional to each other. -/
theorem counting (hc : c1 p₀ p₁ p₂ m₀ m₁ m₂ ≠ 0) (aq aw ah : ℝ) {lam : ℝ → ℝ} (h0 : lam 0 = 0)
    (hd : ContDiffAt ℝ 2 lam 0)
    (hdet : ∀ᶠ z in 𝓝 (0 : ℝ), (gen p₀ p₁ p₂ m₀ m₁ m₂ aq aw ah z - lam z • 1).det = 0) :
    deriv lam 0 = (aq + aw - ah) * cyc p₀ p₁ p₂ m₀ m₁ m₂ ∧
      deriv (deriv lam) 0 = (aq + aw - ah) ^ 2 * cycNoise p₀ p₁ p₂ m₀ m₁ m₂ := by
  set A := aq + aw - ah with hA
  set C1 := c1 p₀ p₁ p₂ m₀ m₁ m₂ with hC1
  set C2 := c2 p₀ p₁ p₂ m₀ m₁ m₂ with hC2
  set P := p₀ * p₁ * p₂ with hP
  set M := m₀ * m₁ * m₂ with hM
  have e1 : ∀ᶠ z in 𝓝 (0 : ℝ), lam z ^ 3 + C2 * lam z ^ 2 + C1 * lam z =
      P * (exp (A * z) - 1) + M * (exp (-(A * z)) - 1) := by
    filter_upwards [hdet] with z hz
    have ex : exp (A * z) = exp (aq * z) * exp (aw * z) * exp (-(ah * z)) := by
      rw [← exp_add, ← exp_add, hA]; congr 1; ring
    have ey : exp (-(A * z)) = exp (-(aq * z)) * exp (-(aw * z)) * exp (ah * z) := by
      rw [← exp_add, ← exp_add, hA]; congr 1; ring
    have i1 : exp (aq * z) * exp (-(aq * z)) = 1 := by rw [← exp_add]; simp
    have i2 : exp (aw * z) * exp (-(aw * z)) = 1 := by rw [← exp_add]; simp
    have i3 : exp (ah * z) * exp (-(ah * z)) = 1 := by rw [← exp_add]; simp
    rw [Matrix.det_fin_three] at hz
    simp [gen] at hz
    rw [ex, ey, hC1, hC2, hP, hM, c1, c2]
    generalize exp (aq * z) = x1 at *
    generalize exp (-(aq * z)) = y1 at *
    generalize exp (aw * z) = x2 at *
    generalize exp (-(aw * z)) = y2 at *
    generalize exp (ah * z) = x3 at *
    generalize exp (-(ah * z)) = y3 at *
    linear_combination -hz + (m₀ * p₀ * (m₁ + p₂ + lam z)) * i1 +
      (m₁ * p₁ * (p₀ + m₂ + lam z)) * i2 + (m₂ * p₂ * (m₀ + p₁ + lam z)) * i3
  have dl : ∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ lam z :=
    (hd.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  have dE : ∀ z, HasDerivAt (fun z => P * (exp (A * z) - 1) + M * (exp (-(A * z)) - 1))
      (A * (P * exp (A * z) - M * exp (-(A * z)))) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℝ => A * z) A z := by simpa using (hasDerivAt_id z).const_mul A
    convert ((h1.exp.sub_const 1).const_mul P).add ((h1.neg.exp.sub_const 1).const_mul M) using 1
    simp only [Pi.neg_apply]
    ring
  have e2 : ∀ᶠ z in 𝓝 (0 : ℝ), deriv lam z * (3 * lam z ^ 2 + 2 * C2 * lam z + C1) =
      A * (P * exp (A * z) - M * exp (-(A * z))) := by
    filter_upwards [e1.eventually_nhds, dl] with z hz hl
    have h1 := hl.hasDerivAt
    have h2 := ((h1.pow 3).add ((h1.pow 2).const_mul C2)).add (h1.const_mul C1)
    have h3 := (dE z).congr_of_eventuallyEq hz
    have := h2.unique h3
    rw [← this]; push_cast; ring
  have f1 : deriv lam 0 * C1 = A * (P - M) := by simpa [h0] using e2.self_of_nhds
  have hd' : DifferentiableAt ℝ (deriv lam) 0 := by
    have : ContDiffAt ℝ 1 (deriv lam) 0 := by
      have h := hd.fderiv_right (m := 1) (by norm_num)
      exact h.clm_apply contDiffAt_const
    exact this.differentiableAt (by simp)
  have f2 : deriv (deriv lam) 0 * C1 + deriv lam 0 * (2 * C2 * deriv lam 0) = A ^ 2 * (P + M) := by
    have h1 := dl.self_of_nhds.hasDerivAt
    have h2 := hd'.hasDerivAt.mul
      ((((h1.pow 2).const_mul 3).add (h1.const_mul (2 * C2))).add_const C1)
    have h4 : HasDerivAt (fun z : ℝ => A * z) A 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul A
    have h3 := ((h4.exp.const_mul P).sub (h4.neg.exp.const_mul M)).const_mul A
    have := h2.unique (h3.congr_of_eventuallyEq e2)
    simp [h0] at this
    linear_combination this
  have g1 : deriv lam 0 = A * cyc p₀ p₁ p₂ m₀ m₁ m₂ := by
    unfold cyc; rw [← hC1, ← hP, ← hM, ← mul_div_assoc, eq_div_iff hc, f1]
  refine ⟨g1, ?_⟩
  unfold cycNoise
  rw [← hC1, ← hC2, ← hP, ← hM, ← mul_div_assoc, eq_div_iff hc]
  rw [g1] at f2
  linear_combination f2

variable {p₀ p₁ p₂ m₀ m₁ m₂}
variable (h0 : 0 < p₀) (h1 : 0 < p₁) (h2 : 0 < p₂) (k0 : 0 < m₀) (k1 : 0 < m₁) (k2 : 0 < m₂)
include h0 h1 h2 k0 k1 k2

theorem c1_pos : 0 < c1 p₀ p₁ p₂ m₀ m₁ m₂ := by unfold c1; positivity
theorem c2_pos : 0 < c2 p₀ p₁ p₂ m₀ m₁ m₂ := by unfold c2; positivity

theorem c1_sq_gt : 2 * c2 p₀ p₁ p₂ m₀ m₁ m₂ * (p₀ * p₁ * p₂) < c1 p₀ p₁ p₂ m₀ m₁ m₂ ^ 2 := by
  have : 0 < c1 p₀ p₁ p₂ m₀ m₁ m₂ ^ 2 - 2 * c2 p₀ p₁ p₂ m₀ m₁ m₂ * (p₀ * p₁ * p₂) := by
    have e : c1 p₀ p₁ p₂ m₀ m₁ m₂ ^ 2 - 2 * c2 p₀ p₁ p₂ m₀ m₁ m₂ * (p₀ * p₁ * p₂) =
      m₀^2*m₁^2 + 2*m₀^2*m₁*m₂ + 2*m₀^2*m₁*p₂ + m₀^2*m₂^2 + 2*m₀^2*m₂*p₂ + m₀^2*p₂^2 + 2*m₀*m₁^2*m₂ + 2*m₀*m₁^2*p₀ + 2*m₀*m₁*m₂^2 + 2*m₀*m₁*m₂*p₀ + 2*m₀*m₁*m₂*p₁ + 2*m₀*m₁*m₂*p₂ + 2*m₀*m₁*p₀*p₁ + 4*m₀*m₁*p₀*p₂ + 2*m₀*m₁*p₁*p₂ + 2*m₀*m₂^2*p₁ + 2*m₀*m₂*p₀*p₁ + 2*m₀*m₂*p₀*p₂ + 4*m₀*m₂*p₁*p₂ + 2*m₀*p₀*p₂^2 + 2*m₀*p₁*p₂^2 + m₁^2*m₂^2 + 2*m₁^2*m₂*p₀ + m₁^2*p₀^2 + 2*m₁*m₂^2*p₁ + 4*m₁*m₂*p₀*p₁ + 2*m₁*m₂*p₀*p₂ + 2*m₁*m₂*p₁*p₂ + 2*m₁*p₀^2*p₁ + 2*m₁*p₀^2*p₂ + m₂^2*p₁^2 + 2*m₂*p₀*p₁^2 + 2*m₂*p₁^2*p₂ + p₀^2*p₁^2 + p₀^2*p₂^2 + p₁^2*p₂^2 := by unfold c1 c2; ring
    rw [e]; positivity
  linarith

theorem c1_sq_gt' : 2 * c2 p₀ p₁ p₂ m₀ m₁ m₂ * (m₀ * m₁ * m₂) < c1 p₀ p₁ p₂ m₀ m₁ m₂ ^ 2 := by
  have : 0 < c1 p₀ p₁ p₂ m₀ m₁ m₂ ^ 2 - 2 * c2 p₀ p₁ p₂ m₀ m₁ m₂ * (m₀ * m₁ * m₂) := by
    have e : c1 p₀ p₁ p₂ m₀ m₁ m₂ ^ 2 - 2 * c2 p₀ p₁ p₂ m₀ m₁ m₂ * (m₀ * m₁ * m₂) =
      m₀^2*m₁^2 + 2*m₀^2*m₁*p₂ + m₀^2*m₂^2 + 2*m₀^2*m₂*p₂ + m₀^2*p₂^2 + 2*m₀*m₁^2*p₀ + 2*m₀*m₁*p₀*p₁ + 4*m₀*m₁*p₀*p₂ + 2*m₀*m₁*p₁*p₂ + 2*m₀*m₂^2*p₁ + 2*m₀*m₂*p₀*p₁ + 2*m₀*m₂*p₀*p₂ + 4*m₀*m₂*p₁*p₂ + 2*m₀*p₀*p₁*p₂ + 2*m₀*p₀*p₂^2 + 2*m₀*p₁*p₂^2 + m₁^2*m₂^2 + 2*m₁^2*m₂*p₀ + m₁^2*p₀^2 + 2*m₁*m₂^2*p₁ + 4*m₁*m₂*p₀*p₁ + 2*m₁*m₂*p₀*p₂ + 2*m₁*m₂*p₁*p₂ + 2*m₁*p₀^2*p₁ + 2*m₁*p₀^2*p₂ + 2*m₁*p₀*p₁*p₂ + m₂^2*p₁^2 + 2*m₂*p₀*p₁^2 + 2*m₂*p₀*p₁*p₂ + 2*m₂*p₁^2*p₂ + p₀^2*p₁^2 + 2*p₀^2*p₁*p₂ + p₀^2*p₂^2 + 2*p₀*p₁^2*p₂ + 2*p₀*p₁*p₂^2 + p₁^2*p₂^2 := by unfold c1 c2; ring
    rw [e]; positivity
  linarith

theorem cycNoise_pos : 0 < cycNoise p₀ p₁ p₂ m₀ m₁ m₂ := by
  have hc := c1_pos h0 h1 h2 k0 k1 k2
  have hc2 := c2_pos h0 h1 h2 k0 k1 k2
  have a1 := c1_sq_gt h0 h1 h2 k0 k1 k2
  have a2 := c1_sq_gt' h0 h1 h2 k0 k1 k2
  unfold cycNoise cyc
  set C1 := c1 p₀ p₁ p₂ m₀ m₁ m₂
  set C2 := c2 p₀ p₁ p₂ m₀ m₁ m₂
  have hP : 0 < p₀ * p₁ * p₂ := by positivity
  have hM : 0 < m₀ * m₁ * m₂ := by positivity
  set P := p₀ * p₁ * p₂
  set M := m₀ * m₁ * m₂
  refine div_pos ?_ hc
  rw [div_pow, ← mul_div_assoc, sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right a1 hP, mul_lt_mul_of_pos_right a2 hM,
    mul_pos hc2 (mul_pos hP hM)]

/-- Noise per unit of current. -/
theorem fano (hne : p₀ * p₁ * p₂ - m₀ * m₁ * m₂ ≠ 0) :
    cycNoise p₀ p₁ p₂ m₀ m₁ m₂ / |cyc p₀ p₁ p₂ m₀ m₁ m₂| =
      (p₀ * p₁ * p₂ + m₀ * m₁ * m₂) / |p₀ * p₁ * p₂ - m₀ * m₁ * m₂| -
        2 * c2 p₀ p₁ p₂ m₀ m₁ m₂ * |p₀ * p₁ * p₂ - m₀ * m₁ * m₂| / c1 p₀ p₁ p₂ m₀ m₁ m₂ ^ 2 := by
  have hc := c1_pos h0 h1 h2 k0 k1 k2
  have hD := abs_pos.2 hne
  unfold cycNoise cyc
  rw [abs_div, abs_of_pos hc, div_pow, ← sq_abs (p₀ * p₁ * p₂ - m₀ * m₁ * m₂)]
  set D := |p₀ * p₁ * p₂ - m₀ * m₁ * m₂|
  field_simp

/-- Weakening the coupling to the cold bath makes the machine noisier per unit of current. -/
theorem noisier (hne : p₀ * p₁ * p₂ - m₀ * m₁ * m₂ ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), cycNoise p₀ p₁ p₂ m₀ m₁ m₂ / |cyc p₀ p₁ p₂ m₀ m₁ m₂| <
      cycNoise (s * p₀) p₁ p₂ (s * m₀) m₁ m₂ / |cyc (s * p₀) p₁ p₂ (s * m₀) m₁ m₂| := by
  have hc := c1_pos h0 h1 h2 k0 k1 k2
  have hc2 := c2_pos h0 h1 h2 k0 k1 k2
  have hD := abs_pos.2 hne
  have C : ContinuousAt (fun s : ℝ => 2 * c2 (s * p₀) p₁ p₂ (s * m₀) m₁ m₂ *
      (s * |p₀ * p₁ * p₂ - m₀ * m₁ * m₂|) / c1 (s * p₀) p₁ p₂ (s * m₀) m₁ m₂ ^ 2) 0 := by
    have a1 : ContinuousAt (fun s : ℝ => 2 * c2 (s * p₀) p₁ p₂ (s * m₀) m₁ m₂ *
        (s * |p₀ * p₁ * p₂ - m₀ * m₁ * m₂|)) 0 := by unfold c2; fun_prop
    have a2 : ContinuousAt (fun s : ℝ => c1 (s * p₀) p₁ p₂ (s * m₀) m₁ m₂ ^ 2) 0 := by
      unfold c1; fun_prop
    refine a1.div a2 ?_
    have : 0 < c1 (0 * p₀) p₁ p₂ (0 * m₀) m₁ m₂ := by unfold c1; simp only [zero_mul, mul_zero]; positivity
    positivity
  have R : 0 < 2 * c2 p₀ p₁ p₂ m₀ m₁ m₂ * |p₀ * p₁ * p₂ - m₀ * m₁ * m₂| /
      c1 p₀ p₁ p₂ m₀ m₁ m₂ ^ 2 := by positivity
  filter_upwards [nhdsWithin_le_nhds (C.eventually_lt continuousAt_const (by simpa using R)),
    self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
  have e : s * p₀ * p₁ * p₂ - s * m₀ * m₁ * m₂ = s * (p₀ * p₁ * p₂ - m₀ * m₁ * m₂) := by ring
  rw [fano h0 h1 h2 k0 k1 k2 hne, fano (mul_pos hs0 h0) h1 h2 (mul_pos hs0 k0) k1 k2
    (by rw [e]; exact mul_ne_zero hs0.ne' hne), e, abs_mul, abs_of_pos hs0,
    show s * p₀ * p₁ * p₂ + s * m₀ * m₁ * m₂ = s * (p₀ * p₁ * p₂ + m₀ * m₁ * m₂) by ring,
    mul_div_mul_left _ _ hs0.ne']
  exact sub_lt_sub_left hs _

end rates

theorem cont_aux {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ → ℝ} {x : ℝ} (a₀ : ContinuousAt f₀ x)
    (a₁ : ContinuousAt f₁ x) (a₂ : ContinuousAt f₂ x) (b₀ : ContinuousAt g₀ x)
    (b₁ : ContinuousAt g₁ x) (b₂ : ContinuousAt g₂ x)
    (hc : c1 (f₀ x) (f₁ x) (f₂ x) (g₀ x) (g₁ x) (g₂ x) ≠ 0) :
    ContinuousAt (fun y => cyc (f₀ y) (f₁ y) (f₂ y) (g₀ y) (g₁ y) (g₂ y)) x ∧
    ContinuousAt (fun y => cycNoise (f₀ y) (f₁ y) (f₂ y) (g₀ y) (g₁ y) (g₂ y)) x := by
  have cc : ContinuousAt (fun y => c1 (f₀ y) (f₁ y) (f₂ y) (g₀ y) (g₁ y) (g₂ y)) x := by
    unfold c1; fun_prop
  have cc2 : ContinuousAt (fun y => c2 (f₀ y) (f₁ y) (f₂ y) (g₀ y) (g₁ y) (g₂ y)) x := by
    unfold c2; fun_prop
  have j : ContinuousAt (fun y => cyc (f₀ y) (f₁ y) (f₂ y) (g₀ y) (g₁ y) (g₂ y)) x := by
    have n : ContinuousAt (fun y => f₀ y * f₁ y * f₂ y - g₀ y * g₁ y * g₂ y) x := by fun_prop
    exact n.div cc hc
  have n : ContinuousAt (fun y => f₀ y * f₁ y * f₂ y + g₀ y * g₁ y * g₂ y -
      2 * c2 (f₀ y) (f₁ y) (f₂ y) (g₀ y) (g₁ y) (g₂ y) *
        cyc (f₀ y) (f₁ y) (f₂ y) (g₀ y) (g₁ y) (g₂ y) ^ 2) x := by fun_prop
  exact ⟨j, n.div cc hc⟩

/-- Bose–Einstein occupation. -/
noncomputable def bose (β θ : ℝ) : ℝ := 1 / (exp (β * θ) - 1)

theorem bose_pos {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) : 0 < bose β θ :=
  one_div_pos.2 (sub_pos.2 (one_lt_exp_iff.2 (mul_pos hβ hθ)))

/-- Excitation and relaxation rates at a transition of energy `θ` (Ohmic bath, coupling `γ`). -/
noncomputable def up (γ β θ : ℝ) : ℝ := γ * θ * bose β θ
noncomputable def down (γ β θ : ℝ) : ℝ := γ * θ * (bose β θ + 1)

theorem up_pos {γ β θ : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hθ : 0 < θ) : 0 < up γ β θ := by
  have := bose_pos hβ hθ; unfold up; positivity
theorem down_pos {γ β θ : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hθ : 0 < θ) : 0 < down γ β θ := by
  have := bose_pos hβ hθ; unfold down; positivity

section machine
variable (βq βw βh θh γq γw γh θ : ℝ)

/-- Mean cycle current of the three-level machine with cold gap `θ`, work gap `θh - θ` and total
gap `θh`.  It is positive for a refrigerator and negative for an engine. -/
noncomputable def J3 : ℝ := cyc (up γq βq θ) (up γw βw (θh - θ)) (down γh βh θh)
  (down γq βq θ) (down γw βw (θh - θ)) (up γh βh θh)
/-- Its noise. -/
noncomputable def S3 : ℝ := cycNoise (up γq βq θ) (up γw βw (θh - θ)) (down γh βh θh)
  (down γq βq θ) (down γw βw (θh - θ)) (up γh βh θh)
end machine

section
variable {βq βw βh θh γq γw γh θ : ℝ} (hq : 0 < βq) (hw : 0 < βw) (hh : 0 < βh)
  (gq : 0 < γq) (gw : 0 < γw) (gh : 0 < γh) (h0 : 0 < θ) (h1 : θ < θh)
include hq hw hh gq gw gh h0 h1

theorem S3_pos : 0 < S3 βq βw βh θh γq γw γh θ :=
  cycNoise_pos (up_pos gq hq h0) (up_pos gw hw (sub_pos.2 h1)) (down_pos gh hh (h0.trans h1))
    (down_pos gq hq h0) (down_pos gw hw (sub_pos.2 h1)) (up_pos gh hh (h0.trans h1))

theorem cont3 : ContinuousAt (J3 βq βw βh θh γq γw γh) θ ∧
    ContinuousAt (S3 βq βw βh θh γq γw γh) θ := by
  have b1 : ContinuousAt (bose βq) θ := by
    have h : ContinuousAt (fun x : ℝ => exp (βq * x) - 1) θ := by fun_prop
    exact continuousAt_const.div h (sub_pos.2 (one_lt_exp_iff.2 (mul_pos hq h0))).ne'
  have b2 : ContinuousAt (fun x => bose βw (θh - x)) θ := by
    have h : ContinuousAt (fun x : ℝ => exp (βw * (θh - x)) - 1) θ := by fun_prop
    exact continuousAt_const.div h
      (sub_pos.2 (one_lt_exp_iff.2 (mul_pos hw (sub_pos.2 h1)))).ne'
  have u1 : ContinuousAt (fun x => up γq βq x) θ := by unfold up; fun_prop
  have d1 : ContinuousAt (fun x => down γq βq x) θ := by unfold down; fun_prop
  have u2 : ContinuousAt (fun x => up γw βw (θh - x)) θ := by unfold up; fun_prop
  have d2 : ContinuousAt (fun x => down γw βw (θh - x)) θ := by unfold down; fun_prop
  exact cont_aux u1 u2 continuousAt_const d1 d2 continuousAt_const
    (c1_pos (up_pos gq hq h0) (up_pos gw hw (sub_pos.2 h1))
      (down_pos gh hh (h0.trans h1)) (down_pos gq hq h0) (down_pos gw hw (sub_pos.2 h1))
      (up_pos gh hh (h0.trans h1))).ne'

/-- A weaker coupling to the cold bath keeps the direction of the current and raises the noise per
unit of current. -/
theorem exists_noisier (hJ : J3 βq βw βh θh γq γw γh θ ≠ 0) : ∃ γ' > 0,
    0 < J3 βq βw βh θh γ' γw γh θ * J3 βq βw βh θh γq γw γh θ ∧
    S3 βq βw βh θh γq γw γh θ / |J3 βq βw βh θh γq γw γh θ| <
      S3 βq βw βh θh γ' γw γh θ / |J3 βq βw βh θh γ' γw γh θ| := by
  have a0 := up_pos gq hq h0
  have a1 := up_pos gw hw (sub_pos.2 h1)
  have a2 := down_pos gh hh (h0.trans h1)
  have b0 := down_pos gq hq h0
  have b1 := down_pos gw hw (sub_pos.2 h1)
  have b2 := up_pos gh hh (h0.trans h1)
  have hne : up γq βq θ * up γw βw (θh - θ) * down γh βh θh -
      down γq βq θ * down γw βw (θh - θ) * up γh βh θh ≠ 0 := by
    intro h; apply hJ; unfold J3 cyc; rw [h, zero_div]
  obtain ⟨s, hs, hs0⟩ := ((noisier a0 a1 a2 b0 b1 b2 hne).and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs0
  have e1 : up (s * γq) βq θ = s * up γq βq θ := by unfold up; ring
  have e2 : down (s * γq) βq θ = s * down γq βq θ := by unfold down; ring
  refine ⟨s * γq, mul_pos hs0 gq, ?_, ?_⟩
  · unfold J3 cyc
    rw [e1, e2, div_mul_div_comm]
    refine div_pos ?_ (mul_pos (c1_pos (mul_pos hs0 a0) a1 a2 (mul_pos hs0 b0) b1 b2)
      (c1_pos a0 a1 a2 b0 b1 b2))
    have := mul_pos hs0 (mul_self_pos.2 hne)
    linarith [this]
  · unfold S3 J3; rw [e1, e2]; exact hs

/-- **Three-level refrigerators.**  Take any three-level machine that works as a refrigerator, at any
temperatures and couplings.  After weakening only its coupling to the cold bath, every machine with
a slightly smaller cold gap is also a refrigerator and violates the lower bound together with the
given one.  Output and input per cycle are `θ` and `θh - θ`. -/
theorem refrigerator (cool : 0 < J3 βq βw βh θh γq γw γh θ) :
    ∃ γ' > 0, ∀ᶠ θ' in 𝓝[<] θ, 0 < θ' ∧ θ' < θh ∧ 0 < J3 βq βw βh θh γ' γw γh θ' ∧
      Violates θ (θh - θ) (J3 βq βw βh θh γq γw γh θ) (S3 βq βw βh θh γq γw γh θ)
        θ' (θh - θ') (J3 βq βw βh θh γ' γw γh θ') (S3 βq βw βh θh γ' γw γh θ') := by
  obtain ⟨γ', g', hs, hn⟩ := exists_noisier hq hw hh gq gw gh h0 h1 cool.ne'
  have cool' := pos_of_mul_pos_left hs cool.le
  rw [abs_of_pos cool, abs_of_pos cool'] at hn
  obtain ⟨cJ, cS⟩ := cont3 hq hw hh g' gw gh h0 h1
  have e1 : ∀ᶠ x in 𝓝[<] θ, 0 < x := nhdsWithin_le_nhds (eventually_gt_nhds h0)
  have e2 : ∀ᶠ x in 𝓝[<] θ, x < θh := nhdsWithin_le_nhds (eventually_lt_nhds h1)
  have e3 := (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] θ ≤ 𝓝 θ)).eventually (cJ.eventually_const_lt cool')
  refine ⟨γ', g', e1.and (e2.and (e3.and ?_))⟩
  refine eventually_violates (x₀ := θ) nhdsWithin_le_nhds (a := fun x => x) (b := fun x => θh - x)
    h0 (sub_pos.2 h1) cool (S3_pos hq hw hh gq gw gh h0 h1) (by fun_prop) (by fun_prop) cJ cS rfl rfl
    cool' (S3_pos hq hw hh g' gw gh h0 h1) hn ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds h0)] with x hx hx0
  have hx : x < θ := hx
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Three-level engines.**  The same for machines that run as engines: the output is the work
`θh - θ` and the input is the heat `θh` from the hot bath, per cycle run backwards. -/
theorem engine (run : J3 βq βw βh θh γq γw γh θ < 0) :
    ∃ γ' > 0, ∀ᶠ θ' in 𝓝[>] θ, 0 < θ' ∧ θ' < θh ∧ J3 βq βw βh θh γ' γw γh θ' < 0 ∧
      Violates (θh - θ) θh (J3 βq βw βh θh γq γw γh θ) (S3 βq βw βh θh γq γw γh θ)
        (θh - θ') θh (J3 βq βw βh θh γ' γw γh θ') (S3 βq βw βh θh γ' γw γh θ') := by
  obtain ⟨γ', g', hs, hn⟩ := exists_noisier hq hw hh gq gw gh h0 h1 run.ne
  have run' : J3 βq βw βh θh γ' γw γh θ < 0 := by
    by_contra h
    exact absurd hs (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h) run.le))
  rw [abs_of_neg run, abs_of_neg run'] at hn
  obtain ⟨cJ, cS⟩ := cont3 hq hw hh g' gw gh h0 h1
  have e1 : ∀ᶠ x in 𝓝[>] θ, 0 < x := nhdsWithin_le_nhds (eventually_gt_nhds h0)
  have e2 : ∀ᶠ x in 𝓝[>] θ, x < θh := nhdsWithin_le_nhds (eventually_lt_nhds h1)
  have e3 := (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] θ ≤ 𝓝 θ)).eventually (cJ.eventually_lt_const run')
  refine ⟨γ', g', e1.and (e2.and (e3.and ?_))⟩
  have := eventually_violates (l := 𝓝[>] θ) (x₀ := θ) nhdsWithin_le_nhds (a := fun x => θh - x)
    (b := fun _ => θh) (sub_pos.2 h1) (h0.trans h1) (neg_pos.2 run)
    (S3_pos hq hw hh gq gw gh h0 h1) (by fun_prop) (by fun_prop) cJ.neg cS rfl rfl
    (neg_pos.2 run') (S3_pos hq hw hh g' gw gh h0 h1) hn ?_
  · filter_upwards [this] with x hx using hx.neg
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_lt_div_of_pos_right (sub_lt_sub_left hx _) (h0.trans h1)

end

end Ensemble

#print axioms Ensemble.thermoelectric
#print axioms Ensemble.refrigerator
#print axioms Ensemble.engine
#print axioms Ensemble.counting
