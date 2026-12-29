import Mathlib

open MeasureTheory Finset

noncomputable section

namespace HallLucha

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `N = n + 3` particles; momenta `p : Fin (n+3) → E3`. -/
def kin (n : ℕ) (m : ℝ) (p : Fin (n + 3) → E3) : ℝ :=
  ∑ i, Real.sqrt (‖p i‖ ^ 2 + m ^ 2)

/-- Pair sum `∑_{i<j} √(c‖p_i - p_j‖² + m²)` with `c = (N-1)/(2N)`. -/
def pairSum (n : ℕ) (m : ℝ) (p : Fin (n + 3) → E3) : ℝ :=
  ∑ i, ∑ j, if i < j then
    Real.sqrt (((n + 2 : ℝ) / (2 * (n + 3))) * ‖p i - p j‖ ^ 2 + m ^ 2) else 0

/-- Hall–Lucha's `δ(m,N)`, eq. (2.13) of arXiv 0704.3580, with `N = n + 3`. -/
def delta (n : ℕ) (m : ℝ) (p : Fin (n + 3) → E3) : ℝ :=
  kin n m p - (2 / (n + 2 : ℝ)) * pairSum n m p

/-- Coordinates on the hyperplane `∑ p_i = 0`: the first `N-1` momenta. -/
def pmap {n : ℕ} (q : Fin (n + 2) → E3) : Fin (n + 3) → E3 :=
  Fin.snoc q (-(∑ i, q i))

def qmap {n : ℕ} (p : Fin (n + 3) → E3) : Fin (n + 2) → E3 := Fin.init p

/-- The action of a permutation of the particles on the coordinates. -/
def permAct {n : ℕ} (σ : Equiv.Perm (Fin (n + 3))) (q : Fin (n + 2) → E3) :
    Fin (n + 2) → E3 := qmap (pmap q ∘ σ)

lemma sum_pmap {n : ℕ} (q : Fin (n + 2) → E3) : ∑ i, pmap q i = 0 := by
  rw [Fin.sum_univ_castSucc]; simp [pmap]

lemma pmap_qmap {n : ℕ} (p : Fin (n + 3) → E3) (h : ∑ i, p i = 0) : pmap (qmap p) = p := by
  have h' : -(∑ i : Fin (n + 2), p i.castSucc) = p (Fin.last _) := by
    rw [Fin.sum_univ_castSucc] at h; rw [neg_eq_iff_add_eq_zero, add_comm]; rw [add_comm]; exact h
  unfold pmap qmap
  conv_rhs => rw [← Fin.snoc_init_self p]
  congr 1

lemma pmap_permAct {n : ℕ} (σ : Equiv.Perm (Fin (n + 3))) (q : Fin (n + 2) → E3) :
    pmap (permAct σ q) = pmap q ∘ σ := by
  apply pmap_qmap
  simp only [Function.comp]
  rw [Equiv.sum_comp σ (fun i => pmap q i)]; exact sum_pmap q

lemma kin_perm (n : ℕ) (m : ℝ) (p : Fin (n + 3) → E3) (σ : Equiv.Perm (Fin (n + 3))) :
    kin n m (p ∘ σ) = kin n m p := by
  unfold kin; exact Equiv.sum_comp σ (fun i => Real.sqrt (‖p i‖ ^ 2 + m ^ 2))

lemma pairSum_eq (n : ℕ) (m : ℝ) (p : Fin (n + 3) → E3) :
    2 * pairSum n m p = ∑ i, ∑ j, Real.sqrt (((n + 2 : ℝ) / (2 * (n + 3))) * ‖p i - p j‖ ^ 2 + m ^ 2)
      - (n + 3) * Real.sqrt (m ^ 2) := by
  set g : Fin (n + 3) → Fin (n + 3) → ℝ :=
    fun i j => Real.sqrt (((n + 2 : ℝ) / (2 * (n + 3))) * ‖p i - p j‖ ^ 2 + m ^ 2) with hg
  have gs : ∀ i j, g i j = g j i := by intro i j; simp only [hg]; rw [norm_sub_rev]
  have split : ∀ i j, g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0)
      + (if i = j then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le]
  have e1 : ∑ i, ∑ j, g i j = ∑ i, ∑ j, ((if i < j then g i j else 0) + (if j < i then g i j else 0)
      + (if i = j then g i j else 0)) := by
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; exact split i j
  have e2 : ∑ i, ∑ j, (if j < i then g i j else 0) = ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    split_ifs <;> simp [gs]
  have e3 : ∑ i, ∑ j, (if i = j then g i j else 0) = (n + 3) * Real.sqrt (m ^ 2) := by
    simp [hg]
  simp only [sum_add_distrib] at e1
  unfold pairSum
  rw [e1, e2, e3]; ring

lemma pairSum_perm (n : ℕ) (m : ℝ) (p : Fin (n + 3) → E3) (σ : Equiv.Perm (Fin (n + 3))) :
    pairSum n m (p ∘ σ) = pairSum n m p := by
  have h1 := pairSum_eq n m (p ∘ σ)
  have h2 := pairSum_eq n m p
  have : ∑ i, ∑ j, Real.sqrt (((n + 2 : ℝ) / (2 * (n + 3))) * ‖(p ∘ σ) i - (p ∘ σ) j‖ ^ 2 + m ^ 2)
      = ∑ i, ∑ j, Real.sqrt (((n + 2 : ℝ) / (2 * (n + 3))) * ‖p i - p j‖ ^ 2 + m ^ 2) := by
    simp only [Function.comp]
    rw [Equiv.sum_comp σ (fun i => ∑ j, Real.sqrt (((n + 2 : ℝ) / (2 * (n + 3))) *
      ‖p i - p (σ j)‖ ^ 2 + m ^ 2))]
    apply sum_congr rfl; intro i _
    exact Equiv.sum_comp σ (fun j => Real.sqrt (((n + 2 : ℝ) / (2 * (n + 3))) * ‖p i - p j‖ ^ 2 + m ^ 2))
  linarith

lemma delta_perm (n : ℕ) (m : ℝ) (p : Fin (n + 3) → E3) (σ : Equiv.Perm (Fin (n + 3))) :
    delta n m (p ∘ σ) = delta n m p := by
  unfold delta; rw [kin_perm, pairSum_perm]


/-- unit vector -/
def e0 : E3 := EuclideanSpace.single 0 1

lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

/-- The configuration `(L e, -L e, 0, …, 0)`. -/
def p0 (n : ℕ) (L : ℝ) : Fin (n + 3) → E3 :=
  fun i => if i = 0 then L • e0 else if i = 1 then -(L • e0) else 0

lemma sum_p0 (n : ℕ) (L : ℝ) : ∑ i, p0 n L i = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have : ∀ i : Fin (n + 1), p0 n L i.succ.succ = 0 := by
    intro i; simp [p0, Fin.succ_ne_zero]
    intro h; exact absurd (Fin.succ_injective _ h) (Fin.succ_ne_zero _)
  simp only [this, sum_const_zero, add_zero]
  simp [p0]

lemma sqrt_le_add {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) : Real.sqrt (x ^ 2 + m ^ 2) ≤ x + m := by
  rw [Real.sqrt_le_left (by positivity)]; nlinarith

lemma delta_p0_le (n : ℕ) (m L : ℝ) (hm : 0 ≤ m) (hL : 0 ≤ L) :
    delta n m (p0 n L) ≤
      (2 - 4 * Real.sqrt ((n + 2 : ℝ) / (2 * (n + 3)))) * L + (n + 3) * m := by
  set c : ℝ := (n + 2 : ℝ) / (2 * (n + 3)) with hc
  have c0 : 0 ≤ c := by positivity
  -- kinetic part
  have hk : kin n m (p0 n L) ≤ 2 * (L + m) + (n + 1) * m := by
    unfold kin
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have : ∀ i : Fin (n + 1), p0 n L i.succ.succ = 0 := by
      intro i; simp [p0, Fin.succ_ne_zero]
      intro h; exact absurd (Fin.succ_injective _ h) (Fin.succ_ne_zero _)
    simp only [this, norm_zero]
    have a0 : p0 n L 0 = L • e0 := by simp [p0]
    have a1 : p0 n L (Fin.succ 0) = -(L • e0) := by simp [p0]
    rw [a0, a1]
    simp only [norm_neg, norm_smul, norm_e0, Real.norm_eq_abs, abs_of_nonneg hL, mul_one, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := sqrt_le_add hL hm
    have hs : Real.sqrt ((0:ℝ) ^ 2 + m ^ 2) = m := by simp [Real.sqrt_sq hm]
    rw [hs]; push_cast; linarith
  -- pair part: keep only rows i = 0 and i = 1
  have hp : 2 * (n + 1) * (Real.sqrt c * L) + 2 * (Real.sqrt c * L) ≤ pairSum n m (p0 n L) := by
    set F : Fin (n + 3) → ℝ := fun i => ∑ j : Fin (n + 3), (if i < j then
        Real.sqrt (c * ‖p0 n L i - p0 n L j‖ ^ 2 + m ^ 2) else 0) with hF
    have hsplit : pairSum n m (p0 n L) = F 0 + F (Fin.succ 0) + ∑ i : Fin (n + 1), F i.succ.succ := by
      have : pairSum n m (p0 n L) = ∑ i, F i := rfl
      rw [this, Fin.sum_univ_succ (f := F), Fin.sum_univ_succ (f := fun i => F i.succ)]; ring
    rw [hsplit]
    have rest : 0 ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 3), (if i.succ.succ < j then
        Real.sqrt (c * ‖p0 n L i.succ.succ - p0 n L j‖ ^ 2 + m ^ 2) else 0) := by
      apply sum_nonneg; intro i _; apply sum_nonneg; intro j _; split_ifs <;> positivity
    have z : ∀ i : Fin (n + 1), p0 n L i.succ.succ = 0 := by
      intro i; simp [p0, Fin.succ_ne_zero]
      intro h; exact absurd (Fin.succ_injective _ h) (Fin.succ_ne_zero _)
    have a0 : p0 n L 0 = L • e0 := by simp [p0]
    have a1 : p0 n L (Fin.succ 0) = -(L • e0) := by simp [p0]
    have lb : ∀ x : E3, ‖x‖ = L → Real.sqrt c * L ≤ Real.sqrt (c * ‖x‖ ^ 2 + m ^ 2) := by
      intro x hx; rw [hx]
      calc Real.sqrt c * L = Real.sqrt (c * L ^ 2) := by
            rw [Real.sqrt_mul c0, Real.sqrt_sq hL]
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
    have r0 : (2 * Real.sqrt c * L) + (n + 1) * (Real.sqrt c * L) ≤
        ∑ j : Fin (n + 3), (if (0 : Fin (n + 3)) < j then
          Real.sqrt (c * ‖p0 n L 0 - p0 n L j‖ ^ 2 + m ^ 2) else 0) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [lt_irrefl, if_false, zero_add, Fin.succ_pos, if_true, z, a0, a1, sub_zero, sub_neg_eq_add]
      have h2 : Real.sqrt c * (2 * L) ≤ Real.sqrt (c * ‖L • e0 + L • e0‖ ^ 2 + m ^ 2) := by
        have : ‖L • e0 + L • e0‖ = 2 * L := by
          rw [← two_smul ℝ (L • e0), norm_smul, norm_smul, norm_e0]; simp [abs_of_nonneg hL]
        rw [this]
        calc Real.sqrt c * (2 * L) = Real.sqrt (c * (2 * L) ^ 2) := by
              rw [Real.sqrt_mul c0, Real.sqrt_sq (by linarith)]
          _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
      have h3 : (n + 1) * (Real.sqrt c * L) ≤ ∑ _j : Fin (n + 1),
          Real.sqrt (c * ‖L • e0‖ ^ 2 + m ^ 2) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        have := lb (L • e0) (by rw [norm_smul, norm_e0]; simp [abs_of_nonneg hL])
        nlinarith
      have h2' : 2 * Real.sqrt c * L = Real.sqrt c * (2 * L) := by ring
      linarith
    have r1 : (n + 1) * (Real.sqrt c * L) ≤
        ∑ j : Fin (n + 3), (if (Fin.succ 0 : Fin (n + 3)) < j then
          Real.sqrt (c * ‖p0 n L (Fin.succ 0) - p0 n L j‖ ^ 2 + m ^ 2) else 0) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have n1 : ¬ ((Fin.succ 0 : Fin (n + 3)) < 0) := by simp
      have n2 : ¬ ((Fin.succ 0 : Fin (n + 3)) < Fin.succ 0) := lt_irrefl _
      have y : ∀ j : Fin (n + 1), (Fin.succ 0 : Fin (n + 3)) < j.succ.succ := by
        intro j; rw [Fin.succ_lt_succ_iff]; exact Fin.succ_pos _
      simp only [n1, n2, if_false, zero_add, y, if_true, z, a1, sub_zero, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have := lb (-(L • e0)) (by rw [norm_neg, norm_smul, norm_e0]; simp [abs_of_nonneg hL])
      nlinarith
    have rest' : 0 ≤ ∑ i : Fin (n + 1), F i.succ.succ := rest
    have r0' : 2 * Real.sqrt c * L + (n + 1) * (Real.sqrt c * L) ≤ F 0 := r0
    have r1' : (n + 1) * (Real.sqrt c * L) ≤ F (Fin.succ 0) := r1
    linarith
  have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
  have hcoef : (0 : ℝ) < 2 / (n + 2) := by positivity
  unfold delta
  have e : (2 / (n + 2 : ℝ)) * (2 * (n + 1) * (Real.sqrt c * L) + 2 * (Real.sqrt c * L))
      = 4 * Real.sqrt c * L := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left hp hcoef.le]

lemma four_sqrt_c_gt (n : ℕ) : 2 < 4 * Real.sqrt ((n + 2 : ℝ) / (2 * (n + 3))) := by
  have h : (1 / 2 : ℝ) < Real.sqrt ((n + 2 : ℝ) / (2 * (n + 3))) := by
    rw [Real.lt_sqrt (by norm_num)]
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- For every `N ≥ 3` and `m ≥ 0`, `δ` is negative somewhere on `∑ p_i = 0`. -/
theorem exists_delta_neg (n : ℕ) (m : ℝ) (hm : 0 ≤ m) :
    ∃ L : ℝ, 0 ≤ L ∧ delta n m (p0 n L) < 0 := by
  set k := 4 * Real.sqrt ((n + 2 : ℝ) / (2 * (n + 3))) - 2
  have hk : 0 < k := by have := four_sqrt_c_gt n; simp only [k]; linarith
  refine ⟨((n + 3) * m + 1) / k, by positivity, ?_⟩
  have := delta_p0_le n m (((n + 3) * m + 1) / k) hm (by positivity)
  have e : (2 - 4 * Real.sqrt ((n + 2 : ℝ) / (2 * (n + 3)))) * (((n + 3) * m + 1) / k)
      = -((n + 3) * m + 1) := by
    have : (2 - 4 * Real.sqrt ((n + 2 : ℝ) / (2 * (n + 3)))) = -k := by simp only [k]; ring
    rw [this]; field_simp
  linarith


lemma cont_kin (n : ℕ) (m : ℝ) : Continuous (fun q : Fin (n + 2) → E3 => kin n m (pmap q)) := by
  unfold kin pmap; fun_prop

lemma cont_pmap (n : ℕ) : Continuous (fun q : Fin (n + 2) → E3 => pmap q) := by
  unfold pmap
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; fun_prop
  · simp only [Fin.snoc_castSucc]; fun_prop

lemma cont_delta (n : ℕ) (m : ℝ) : Continuous (fun q : Fin (n + 2) → E3 => delta n m (pmap q)) := by
  have hp := cont_pmap n
  have hc : ∀ i, Continuous fun q : Fin (n + 2) → E3 => pmap q i :=
    fun i => (continuous_apply i).comp hp
  have h1 : Continuous fun q : Fin (n + 2) → E3 => kin n m (pmap q) := by
    have : (fun q : Fin (n + 2) → E3 => kin n m (pmap q)) =
        fun q => ∑ i ∈ univ, Real.sqrt (‖pmap q i‖ ^ 2 + m ^ 2) := rfl
    rw [this]
    exact continuous_finsetSum _ fun i _ => Real.continuous_sqrt.comp
      (((hc i).norm.pow 2).add continuous_const)
  have h2 : Continuous fun q : Fin (n + 2) → E3 => pairSum n m (pmap q) := by
    have : (fun q : Fin (n + 2) → E3 => pairSum n m (pmap q)) =
        fun q => ∑ i ∈ univ, ∑ j ∈ univ, (if i < j then
          Real.sqrt (((n + 2 : ℝ) / (2 * (n + 3))) * ‖pmap q i - pmap q j‖ ^ 2 + m ^ 2) else 0) := rfl
    rw [this]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact Real.continuous_sqrt.comp ((continuous_const.mul
        (((hc i).sub (hc j)).norm.pow 2)).add continuous_const)
    · exact continuous_const
  have : (fun q : Fin (n + 2) → E3 => delta n m (pmap q)) =
      fun q => kin n m (pmap q) - (2 / (n + 2 : ℝ)) * pairSum n m (pmap q) := rfl
  rw [this]; exact h1.sub (continuous_const.mul h2)

lemma cont_normsum (n : ℕ) : Continuous (fun q : Fin (n + 2) → E3 => ∑ i, ‖pmap q i‖) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (cont_pmap n)).norm

/-- **Part A.** For every `N = n + 3 ≥ 3` and every `m ≥ 0` there is a normalised,
permutation-symmetric, square-integrable momentum density on the hyperplane `∑ p_i = 0`
(written in the coordinates `q = (p_1, …, p_{N-1})`) with finite kinetic energy and
`⟨δ(m,N)⟩ = ∫ δ |ψ|² < 0`. So `⟨H⟩ < ⟨H_c⟩` for this state, for every pair potential. -/
theorem state_counterexample (n : ℕ) (m : ℝ) (hm : 0 ≤ m) :
    ∃ ψ : (Fin (n + 2) → E3) → ℝ, Measurable ψ ∧
      (∀ (σ : Equiv.Perm (Fin (n + 3))) q, ψ (permAct σ q) = ψ q) ∧
      ∫ q, ψ q ^ 2 = 1 ∧
      Integrable (fun q => kin n m (pmap q) * ψ q ^ 2) ∧
      ∫ q, delta n m (pmap q) * ψ q ^ 2 < 0 := by
  obtain ⟨L, hL, hneg⟩ := exists_delta_neg n m hm
  set R : ℝ := ∑ i, ‖p0 n L i‖ + 1
  set S : Set (Fin (n + 2) → E3) :=
    {q | delta n m (pmap q) < 0} ∩ {q | ∑ i, ‖pmap q i‖ < R} with hS
  have Sopen : IsOpen S :=
    (isOpen_lt (cont_delta n m) continuous_const).inter (isOpen_lt (cont_normsum n) continuous_const)
  have Smeas : MeasurableSet S := Sopen.measurableSet
  have q0S : qmap (p0 n L) ∈ S := by
    have h := pmap_qmap (p0 n L) (sum_p0 n L)
    refine ⟨?_, ?_⟩
    · show delta n m (pmap (qmap (p0 n L))) < 0; rw [h]; exact hneg
    · show ∑ i, ‖pmap (qmap (p0 n L)) i‖ < R; rw [h]; simp only [R]; linarith
  have Spos : 0 < volume S := Sopen.measure_pos volume ⟨_, q0S⟩
  have Sbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun q hq => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hq2 : ∑ i, ‖pmap q i‖ < R := hq.2
    refine (pi_norm_le_iff_of_nonneg (by
      have : 0 ≤ ∑ i, ‖pmap q i‖ := sum_nonneg fun i _ => norm_nonneg _
      linarith)).2 fun i => ?_
    have : ‖q i‖ = ‖pmap q i.castSucc‖ := by simp [pmap]
    rw [this]
    have := single_le_sum (f := fun j => ‖pmap q j‖) (fun j _ => norm_nonneg _) (mem_univ i.castSucc)
    linarith
  have Sfin : volume S < ⊤ := Sbdd.measure_lt_top
  set v : ℝ := volume.real S with hv
  have vpos : 0 < v := ENNReal.toReal_pos Spos.ne' Sfin.ne
  set ψ : (Fin (n + 2) → E3) → ℝ := S.indicator (fun _ => 1 / Real.sqrt v) with hψ
  have hsq : ∀ q, ψ q ^ 2 = S.indicator (fun _ => 1 / v) q := by
    intro q; by_cases h : q ∈ S
    · simp only [ψ, Set.indicator_of_mem h, div_pow, one_pow, Real.sq_sqrt vpos.le]
    · simp [ψ, Set.indicator_of_notMem h]
  have Kc : IsCompact (closure S) := Sbdd.isCompact_closure
  have intOn : ∀ f : (Fin (n + 2) → E3) → ℝ, Continuous f → IntegrableOn f S :=
    fun f hf => (hf.continuousOn.integrableOn_compact Kc).mono_set subset_closure
  refine ⟨ψ, (measurable_const.indicator Smeas), ?_, ?_, ?_, ?_⟩
  · intro σ q
    have hmem : permAct σ q ∈ S ↔ q ∈ S := by
      simp only [hS, Set.mem_inter_iff, Set.mem_setOf_eq, pmap_permAct, delta_perm]
      have : ∑ i, ‖(pmap q ∘ σ) i‖ = ∑ i, ‖pmap q i‖ :=
        Equiv.sum_comp σ (fun i => ‖pmap q i‖)
      rw [this]
    by_cases h : q ∈ S
    · simp [ψ, Set.indicator_of_mem h, Set.indicator_of_mem (hmem.2 h)]
    · simp [ψ, Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hmem.1 h'))]
  · simp only [hsq]
    rw [integral_indicator_const _ Smeas]
    simp only [smul_eq_mul, ← hv]; field_simp
  · have : (fun q => kin n m (pmap q) * ψ q ^ 2) =
        S.indicator (fun q => kin n m (pmap q) * (1 / v)) := by
      funext q; rw [hsq]; by_cases h : q ∈ S <;> simp [h]
    rw [this]
    exact IntegrableOn.integrable_indicator ((intOn _ (cont_kin n m)).mul_const _) Smeas
  · have : (fun q => delta n m (pmap q) * ψ q ^ 2) =
        S.indicator (fun q => delta n m (pmap q) * (1 / v)) := by
      funext q; rw [hsq]; by_cases h : q ∈ S <;> simp [h]
    rw [this, integral_indicator Smeas, integral_mul_const]
    have key : 0 < ∫ q in S, -delta n m (pmap q) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have : Function.support (fun q => -delta n m (pmap q)) ∩ S = S := by
          ext q; constructor
          · exact fun h => h.2
          · intro h; refine ⟨?_, h⟩
            simp only [Function.mem_support]; linarith [h.1.out]
        rw [this]; exact Spos
      · rw [Filter.EventuallyLE, ae_restrict_iff' Smeas]
        exact Filter.Eventually.of_forall fun q hq => by
          simp only [Pi.zero_apply]; linarith [hq.1.out]
      · exact (intOn _ (cont_delta n m)).neg
    rw [integral_neg] at key
    have : 0 < 1 / v := by positivity
    nlinarith

end HallLucha

#print axioms HallLucha.state_counterexample
