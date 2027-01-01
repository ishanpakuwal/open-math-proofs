import Mathlib

/-!
Csetnek–Malitsky–Tam, "Shadow Douglas–Rachford splitting for monotone inclusions"
(arXiv 1903.03393, Appl. Math. Optim. 2019), Remark 3 conjectures that the step range
λ ∈ (0, 1/(3L)) of Theorem 3 extends to λ ∈ (0, 1/(2L)). It does not: the plane ℝ² is ℂ,
A = γ·J and B = J with J the rotation by π/2 (multiplication by i), L = 1.
For every t ≥ 1, with λ = t³/(2t²+1) and γ = (2t²+1)/t⁴, the shadow DR iteration
  x_{k+1} = J_{λA}(x_k − λ B x_k) − λ (B x_k − B x_{k−1})
has the solution x_k = (−i t)^{k+1}, of modulus t^{k+1}; the only zero of A + B is 0.
-/

open Complex

noncomputable section

namespace SDR

/-- real inner product on ℂ = ℝ² -/
def ip (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

/-- monotone graph -/
def MonotoneGraph (G : Set (ℂ × ℂ)) : Prop :=
  ∀ p ∈ G, ∀ q ∈ G, 0 ≤ ip (p.2 - q.2) (p.1 - q.1)

/-- maximally monotone graph -/
def MaximalMonotone (G : Set (ℂ × ℂ)) : Prop :=
  MonotoneGraph G ∧ ∀ p : ℂ × ℂ, (∀ q ∈ G, 0 ≤ ip (p.2 - q.2) (p.1 - q.1)) → p ∈ G

/-- graph of the linear map z ↦ c * z -/
def lin (c : ℂ) : Set (ℂ × ℂ) := {p | p.2 = c * p.1}

lemma ip_I_mul (c : ℝ) (z : ℂ) : ip (I * c * z) z = 0 := by
  simp [ip, mul_re, mul_im]; ring

/-- a skew map z ↦ i c z (c real) is maximally monotone -/
lemma skew_maximal (c : ℝ) : MaximalMonotone (lin (I * c)) := by
  constructor
  · rintro p hp q hq
    simp only [lin, Set.mem_ofPred_eq] at hp hq
    rw [hp, hq, ← mul_sub, ip_I_mul]
  · rintro ⟨x, u⟩ h
    simp only [lin, Set.mem_ofPred_eq]
    set d := u - I * c * x with hd
    -- test with y = x + d
    have h1 := h (x + d, I * c * (x + d)) (by simp [lin])
    simp only at h1
    have e1 : u - I * c * (x + d) = d - I * c * d := by rw [hd]; ring
    have e2 : x - (x + d) = -d := by ring
    rw [e1, e2] at h1
    have : ip (d - I * c * d) (-d) = -(d.re ^ 2 + d.im ^ 2) := by
      simp [ip, mul_re, mul_im]; ring
    rw [this] at h1
    have hre : d.re = 0 := by nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    have him : d.im = 0 := by nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    have : d = 0 := Complex.ext hre him
    rw [hd] at this
    exact sub_eq_zero.1 this

/-- B = J (multiplication by i) is monotone and 1-Lipschitz -/
lemma B_monotone (z w : ℂ) : 0 ≤ ip (I * z - I * w) (z - w) := by
  rw [← mul_sub]
  exact le_of_eq (by simp only [ip, mul_re, mul_im, I_re, I_im]; ring)

lemma B_lipschitz (z w : ℂ) : ‖I * z - I * w‖ = ‖z - w‖ := by
  rw [← mul_sub, norm_mul, norm_I, one_mul]

section family

variable (t : ℝ)

def lam : ℝ := t ^ 3 / (2 * t ^ 2 + 1)
def gam : ℝ := (2 * t ^ 2 + 1) / t ^ 4

/-- the resolvent J_{λA} for A = i γ: z ↦ z / (1 + i λ γ) -/
def res (z : ℂ) : ℂ := z / (1 + I * (lam t * gam t))

lemma lam_gam (ht : 0 < t) : lam t * gam t = 1 / t := by
  unfold lam gam; field_simp

lemma one_add_ne (c : ℝ) : (1 + I * c : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- res is the resolvent: w = res z iff (w, (z - w)/λ) ∈ graph A -/
lemma res_spec (ht : 0 < t) (z w : ℂ) :
    w = res t z ↔ (w, (z - w) / (lam t : ℂ)) ∈ lin (I * gam t) := by
  have hl : (lam t : ℂ) ≠ 0 := by
    have : 0 < lam t := by unfold lam; positivity
    exact_mod_cast this.ne'
  have hne := one_add_ne (lam t * gam t)
  have hne' : (1 + I * ((lam t : ℂ) * gam t)) ≠ 0 := by push_cast at hne; exact hne
  simp only [lin, Set.mem_ofPred_eq, res]
  push_cast
  rw [eq_div_iff hne', div_eq_iff hl]
  constructor <;> intro h <;> linear_combination -h

/-- the iterates x_n (x_0 plays the role of x_{-1}) -/
def x (n : ℕ) : ℂ := (-I * t) ^ n

/-- shadow DR recurrence holds for the sequence x -/
theorem recurrence (ht : 0 < t) (k : ℕ) :
    x t (k + 2) = res t (x t (k + 1) - lam t * (I * x t (k + 1)))
      - lam t * (I * x t (k + 1) - I * x t k) := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have ht' : (t : ℂ) + I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hlg : (lam t : ℂ) * (gam t : ℂ) = 1 / (t : ℂ) := by
    have := lam_gam t ht
    rw [← ofReal_mul, this]; push_cast; ring
  have hden : (1 + I * ((lam t : ℂ) * (gam t : ℂ))) = ((t : ℂ) + I) / t := by
    rw [hlg]; field_simp
  have hl : (lam t : ℂ) * (2 * (t : ℂ) ^ 2 + 1) = (t : ℂ) ^ 3 := by
    have : lam t * (2 * t ^ 2 + 1) = t ^ 3 := by
      unfold lam; field_simp
    exact_mod_cast this
  simp only [x, res, pow_succ]
  rw [hden]
  set P := (-I * (t : ℂ)) ^ k
  set l := (lam t : ℂ)
  rw [div_div_eq_mul_div, eq_sub_iff_add_eq, eq_div_iff ht']
  linear_combination (-I*P*l*t + I*P*t^2 - 2*P*l*t^2 - P*l + P*t^3) * I_sq + P * hl

lemma norm_x (ht : 0 ≤ t) (n : ℕ) : ‖x t n‖ = t ^ n := by
  simp [x, norm_pow, norm_mul, norm_I, abs_of_nonneg ht]

/-- the only zero of A + B is 0 -/
lemma zero_unique (ht : 0 < t) (z : ℂ) (h : I * gam t * z + I * z = 0) : z = 0 := by
  have hg : 0 < gam t := by unfold gam; positivity
  have : (I * (gam t + 1)) * z = 0 := by rw [← h]; push_cast; ring
  rcases mul_eq_zero.1 this with h1 | h1
  · exfalso
    have := congrArg Complex.im h1
    simp at this; linarith
  · exact h1

lemma lam_one : lam 1 = 1 / 3 := by unfold lam; norm_num

lemma lam_continuous : ContinuousOn lam (Set.Icc 1 2) := by
  have : Continuous fun x : ℝ => x ^ 3 / (2 * x ^ 2 + 1) :=
    Continuous.div (by continuity) (by continuity)
      (fun x => by have : (0 : ℝ) < 2 * x ^ 2 + 1 := by positivity
                   exact this.ne')
  exact this.continuousOn

end family

/-- Main theorem. For every λ ∈ (1/3, 1/2) (L = 1) there is a maximally monotone A
(a skew linear map) such that, with B = J monotone and 1-Lipschitz, the shadow DR
iteration has an unbounded solution; in particular it does not converge to the unique
zero 0 of A + B. -/
theorem conjecture_false (l : ℝ) (h1 : 1 / 3 < l) (h2 : l < 1 / 2) :
    ∃ γ : ℝ, ∃ xs : ℕ → ℂ, ∃ R : ℂ → ℂ,
      MaximalMonotone (lin (I * γ)) ∧
      (∀ z w : ℂ, R z = w ↔ (w, (z - w) / (l : ℂ)) ∈ lin (I * γ)) ∧
      (∀ z, I * γ * z + I * z = 0 → z = 0) ∧
      (∀ k, xs (k + 2) = R (xs (k + 1) - l * (I * xs (k + 1)))
          - l * (I * xs (k + 1) - I * xs k)) ∧
      Filter.Tendsto (fun n => ‖xs n‖) Filter.atTop Filter.atTop := by
  -- find t ∈ (1, 2) with lam t = l
  have hmem : l ∈ Set.Icc (lam 1) (lam 2) := by
    rw [lam_one]; unfold lam; norm_num; constructor <;> linarith
  obtain ⟨t, ⟨ht1, ht2⟩, hlt⟩ := intermediate_value_Icc (by norm_num) lam_continuous hmem
  have htpos : 0 < t := by linarith
  have ht1' : 1 < t := by
    rcases ht1.lt_or_eq with h | h
    · exact h
    · subst h; rw [lam_one] at hlt; linarith
  subst hlt
  refine ⟨gam t, x t, res t, skew_maximal _, fun z w => ?_, zero_unique t htpos,
    recurrence t htpos, ?_⟩
  · rw [← res_spec t htpos z w, eq_comm]
  · simp only [norm_x t htpos.le]
    exact tendsto_pow_atTop_atTop_of_one_lt ht1'

/-- At the endpoint λ = 1/3 (t = 1, γ = 3) the iterates keep modulus 1, so they do not
converge to the unique zero 0: Theorem 3's range (0, 1/(3L)) is exactly sharp. -/
theorem endpoint : lam 1 = 1 / 3 ∧ gam 1 = 3 ∧
    (∀ k, x 1 (k + 2) = res 1 (x 1 (k + 1) - lam 1 * (I * x 1 (k + 1)))
      - lam 1 * (I * x 1 (k + 1) - I * x 1 k)) ∧ (∀ n, ‖x 1 n‖ = 1) := by
  refine ⟨lam_one, by unfold gam; norm_num, recurrence 1 one_pos, fun n => ?_⟩
  rw [norm_x 1 zero_le_one]; simp

end SDR

#print axioms SDR.conjecture_false
#print axioms SDR.endpoint
