/-
AI-assisted proof (Claude).

The n-site approximation of the one-dimensional extended majority-vote model is exact for n >= 3
(question of P. F. C. Tilles and J. F. Fontanari, arXiv:1203.0162, J. Stat. Mech. 2012).
Main theorem: `Majority.nsite_exact`. Lean 4.36.0, Mathlib v4.36.0.
-/
import Mathlib
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false
open Finset Filter Topology
noncomputable section

section Part1
namespace Majority

variable {L : ℕ} [NeZero L]

/-- Configurations of the ring: `true` is opinion 1. -/
abbrev Cfg (L : ℕ) := ZMod L → Bool

/-- The agent at `i` changes its opinion. -/
def flip (σ : Cfg L) (i : ZMod L) : Cfg L := Function.update σ i (!σ i)

/-- Flip rate: the agent changes exactly when both neighbours disagree with it. -/
def W (σ : Cfg L) (i : ZMod L) : ℝ := if σ (i - 1) ≠ σ i ∧ σ (i + 1) ≠ σ i then 1 else 0

/-- `W` is the rate in Eq. (2) of the paper. -/
lemma W_eq_paper (σ : Cfg L) (i : ZMod L) :
    W σ i = (if σ i then 1 else 0) * (1 - (if σ (i - 1) then 1 else 0) - (if σ (i + 1) then 1 else 0))
      + (if σ (i - 1) then 1 else 0) * (if σ (i + 1) then 1 else 0) := by
  unfold W
  cases σ i <;> cases σ (i - 1) <;> cases σ (i + 1) <;> simp

lemma W_nonneg (σ : Cfg L) (i : ZMod L) : 0 ≤ W σ i := by unfold W; split_ifs <;> norm_num

lemma flip_flip (σ : Cfg L) (i : ZMod L) : flip (flip σ i) i = σ := by
  unfold flip; simp

/-- Generator acting on observables. -/
def gen (f : Cfg L → ℝ) (σ : Cfg L) : ℝ := ∑ i, W σ i * (f (flip σ i) - f σ)

/-- Generator acting on probabilities (right side of the master equation (1)). -/
def master (P : Cfg L → ℝ) (σ : Cfg L) : ℝ :=
  ∑ i, (W (flip σ i) i * P (flip σ i) - W σ i * P σ)

/-- Expectation of an observable. -/
def ex (P : Cfg L → ℝ) (f : Cfg L → ℝ) : ℝ := ∑ σ, P σ * f σ

lemma ex_master (P f : Cfg L → ℝ) : ex (master P) f = ex P (gen f) := by
  unfold ex master gen
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (Cfg L)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∑ σ, W (flip σ i) i * P (flip σ i) * f σ = ∑ σ, W σ i * P σ * f (flip σ i) := by
    refine Finset.sum_nbij' (fun σ => flip σ i) (fun σ => flip σ i) (by simp) (by simp)
      (fun σ _ => flip_flip σ i) (fun σ _ => flip_flip σ i) fun σ _ => ?_
    rw [flip_flip]
  calc ∑ σ, (W (flip σ i) i * P (flip σ i) - W σ i * P σ) * f σ
      = ∑ σ, W (flip σ i) i * P (flip σ i) * f σ - ∑ σ, W σ i * P σ * f σ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun σ _ => by ring
    _ = _ := by
        rw [h, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun σ _ => by ring

/-! ### Alternating strings -/

/-- Alternating pattern starting with `c`. -/
def pat (c : Bool) (k : ℕ) : Bool := if Even k then c else !c

lemma pat_succ (c : Bool) (k : ℕ) : pat c (k + 1) = !(pat c k) := by
  unfold pat; by_cases h : Even k
  · rw [if_pos h, if_neg (by simpa [Nat.even_add_one] using h)]
  · rw [if_neg h, if_pos (by simpa [Nat.even_add_one] using h)]; simp
lemma pat_not (c : Bool) (k : ℕ) : pat (!c) k = !(pat c k) := by
  unfold pat; split_ifs <;> simp
lemma pat_shift (c : Bool) (k : ℕ) : pat (!c) (k + 1) = pat c k := by
  rw [pat_succ, pat_not, Bool.not_not]
@[simp] lemma pat_zero (c : Bool) : pat c 0 = c := by simp [pat]

/-- The `m` sites from `j` on alternate, starting with opinion `c`. -/
def Alt (m : ℕ) (c : Bool) (σ : Cfg L) (j : ZMod L) : Prop := ∀ k < m, σ (j + k) = pat c k

instance (m : ℕ) (c : Bool) (σ : Cfg L) (j : ZMod L) : Decidable (Alt m c σ j) := by
  unfold Alt; infer_instance

def s (m : ℕ) (c : Bool) (σ : Cfg L) (j : ZMod L) : ℝ := if Alt m c σ j then 1 else 0

lemma s_nonneg (m : ℕ) (c : Bool) (σ : Cfg L) (j : ZMod L) : 0 ≤ s m c σ j := by
  unfold s; split_ifs <;> norm_num
lemma s_le_one (m : ℕ) (c : Bool) (σ : Cfg L) (j : ZMod L) : s m c σ j ≤ 1 := by
  unfold s; split_ifs <;> norm_num

lemma alt_succ (m : ℕ) (c : Bool) (σ : Cfg L) (j : ZMod L) :
    Alt (m + 1) c σ j ↔ Alt m c σ j ∧ σ (j + m) = pat c m := by
  unfold Alt
  constructor
  · exact fun h => ⟨fun k hk => h k (by omega), h m (by omega)⟩
  · rintro ⟨h1, h2⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    exacts [h1 k h, h2]

lemma alt_succ_left (m : ℕ) (c : Bool) (σ : Cfg L) (j : ZMod L) :
    Alt (m + 1) (!c) σ (j - 1) ↔ Alt m c σ j ∧ σ (j - 1) = !c := by
  unfold Alt
  constructor
  · refine fun h => ⟨fun k hk => ?_, by simpa using h 0 (by omega)⟩
    have := h (k + 1) (by omega)
    rw [pat_shift] at this
    rw [← this]; congr 1; push_cast; ring
  · rintro ⟨h1, h2⟩ k hk
    rcases k with _ | k
    · simpa using h2
    · rw [pat_shift, ← h1 k (by omega)]; congr 1; push_cast; ring

lemma cast_inj {k l : ℕ} (hk : k < L) (hl : l < L) (h : (k : ZMod L) = l) : k = l := by
  have := (ZMod.natCast_eq_natCast_iff' k l L).1 h
  rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at this

/-- One flip never creates an alternating string and destroys one exactly when it hits it. -/
lemma flip_term {m : ℕ} (hm : 2 ≤ m) (hL : m ≤ L) (c : Bool) (σ : Cfg L) (i j : ZMod L) :
    W σ i * (s m c (flip σ i) j - s m c σ j)
      = -(if ∃ k < m, i = j + k then W σ i * s m c σ j else 0) := by
  by_cases hin : ∃ k < m, i = j + (k : ℕ)
  · rw [if_pos hin]
    obtain ⟨k, hk, rfl⟩ := hin
    by_cases hW : σ (j + k - 1) ≠ σ (j + k) ∧ σ (j + k + 1) ≠ σ (j + k)
    · have h0 : s m c (flip σ (j + k)) j = 0 := by
        unfold s; rw [if_neg]
        intro hA
        have h1 := hA k hk
        have h1' : (!σ (j + k)) = pat c k := by simpa [flip] using h1
        by_cases hk1 : k + 1 < m
        · have h2 := hA (k + 1) hk1
          have hne : j + ((k + 1 : ℕ) : ZMod L) ≠ j + (k : ℕ) := fun h => by
            have := cast_inj (by omega) (by omega) (add_left_cancel h); omega
          rw [flip, Function.update_of_ne hne, pat_succ, ← h1'] at h2
          apply hW.2
          rw [Bool.not_not] at h2
          rw [← h2]; congr 1; push_cast; ring
        · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
          have h2 := hA l (by omega)
          have hne : j + (l : ZMod L) ≠ j + ((l + 1 : ℕ) : ZMod L) := fun h => by
            have := cast_inj (by omega) (by omega) (add_left_cancel h); omega
          rw [flip, Function.update_of_ne hne] at h2
          rw [pat_succ, ← h2] at h1'
          apply hW.1
          have h3 : σ (j + ((l + 1 : ℕ) : ZMod L)) = σ (j + l) := by simpa using h1'
          rw [h3]; congr 1; push_cast; ring
      rw [h0]; ring
    · have : W σ (j + k) = 0 := by unfold W; rw [if_neg hW]
      rw [this]; simp
  · rw [if_neg hin]
    have : s m c (flip σ i) j = s m c σ j := by
      unfold s
      have h : Alt m c (flip σ i) j ↔ Alt m c σ j := by
        unfold Alt
        refine forall₂_congr fun k hk => ?_
        rw [flip, Function.update_of_ne fun h => hin ⟨k, hk, h.symm⟩]
      simp only [h]
    rw [this]; simp

lemma gen_s {m : ℕ} (hm : 2 ≤ m) (hL : m ≤ L) (c : Bool) (σ : Cfg L) (j : ZMod L) :
    gen (fun σ => s m c σ j) σ
      = -((m : ℝ) - 2) * s m c σ j - s (m + 1) (!c) σ (j - 1) - s (m + 1) c σ j := by
  unfold gen
  simp_rw [flip_term hm hL]
  have hinj : Set.InjOn (fun k : ℕ => j + (k : ZMod L)) (range m : Finset ℕ) := by
    intro k hk l hl h
    simp only [coe_range, Set.mem_Iio] at hk hl
    exact cast_inj (by omega) (by omega) (add_left_cancel h)
  have h1 : ∑ i, -(if ∃ k < m, i = j + (k : ℕ) then W σ i * s m c σ j else 0)
      = -((∑ k ∈ range m, W σ (j + k)) * s m c σ j) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.sum_mul]
    congr 1
    rw [← Finset.sum_image (f := fun i => W σ i * s m c σ j) hinj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩
  rw [h1]
  by_cases hA : Alt m c σ j
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have hsm : s (n + 2) c σ j = 1 := by unfold s; rw [if_pos hA]
    have hmid : ∀ k ∈ range n, W σ (j + ((k + 1 : ℕ) : ZMod L)) = 1 := by
      intro k hk
      have hk := mem_range.1 hk
      have a := hA k (by omega); have b := hA (k + 1) (by omega); have d := hA (k + 1 + 1) (by omega)
      unfold W; rw [if_pos]
      rw [show j + ((k + 1 : ℕ) : ZMod L) - 1 = j + k by push_cast; ring,
        show j + ((k + 1 : ℕ) : ZMod L) + 1 = j + ((k + 1 + 1 : ℕ) : ZMod L) by push_cast; ring,
        a, b, d]
      simp only [pat_succ]
      cases pat c k <;> simp
    have hfirst : W σ (j + ((0 : ℕ) : ZMod L)) = s (n + 2 + 1) (!c) σ (j - 1) := by
      have a := hA 0 (by omega); have b := hA 1 (by omega)
      simp only [Nat.cast_zero, add_zero, Nat.cast_one, pat_zero] at a b
      have b' : σ (j + 1) = !c := by rw [b]; simpa using pat_succ c 0
      unfold W s
      simp only [Nat.cast_zero, add_zero, alt_succ_left, hA, true_and, a, b']
      cases c <;> cases σ (j - 1) <;> simp
    have hlast : W σ (j + ((n + 1 : ℕ) : ZMod L)) = s (n + 2 + 1) c σ j := by
      have a := hA n (by omega); have b := hA (n + 1) (by omega)
      unfold W s
      rw [show j + ((n + 1 : ℕ) : ZMod L) - 1 = j + n by push_cast; ring,
        show j + ((n + 1 : ℕ) : ZMod L) + 1 = j + ((n + 2 : ℕ) : ZMod L) by push_cast; ring]
      simp only [alt_succ (n + 2), hA, true_and, a, b, pat_succ c n, pat_succ c (n + 1)]
      cases pat c n <;> cases σ (j + ((n + 2 : ℕ) : ZMod L)) <;> simp
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_congr rfl hmid, hfirst, hlast, hsm]
    simp; ring
  · have h0 : s m c σ j = 0 := by unfold s; rw [if_neg hA]
    have h2 : s (m + 1) c σ j = 0 := by unfold s; rw [if_neg fun h => hA ((alt_succ m c σ j).1 h).1]
    have h3 : s (m + 1) (!c) σ (j - 1) = 0 := by
      unfold s; rw [if_neg fun h => hA ((alt_succ_left m c σ j).1 h).1]
    rw [h0, h2, h3]; simp

/-- Fraction of sites at which an alternating string of length `m` starting with `c` begins. -/
def N (m : ℕ) (c : Bool) (σ : Cfg L) : ℝ := (∑ j, s m c σ j) / L

/-- Fraction of sites with opinion 1. -/
def ones (σ : Cfg L) : ℝ := (∑ j, if σ j then (1:ℝ) else 0) / L

lemma gen_sum_div {ι : Type*} (S : Finset ι) (f : ι → Cfg L → ℝ) (r : ℝ) (σ : Cfg L) :
    gen (fun σ => (∑ j ∈ S, f j σ) / r) σ = (∑ j ∈ S, gen (f j) σ) / r := by
  unfold gen
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]; ring

lemma sum_shift (f : ZMod L → ℝ) : ∑ j, f (j - 1) = ∑ j, f j :=
  Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) f

/-- Closed hierarchy for the alternating strings. -/
lemma gen_N {m : ℕ} (hm : 2 ≤ m) (hL : m ≤ L) (c : Bool) (σ : Cfg L) :
    gen (N m c) σ = -((m : ℝ) - 2) * N m c σ - N (m + 1) (!c) σ - N (m + 1) c σ := by
  unfold N
  rw [gen_sum_div]
  simp_rw [gen_s hm hL]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_shift (fun j => s (m + 1) (!c) σ j)]
  ring

lemma gen_ones (hL : 2 ≤ L) (σ : Cfg L) : gen ones σ = N 3 true σ - N 3 false σ := by
  have h1 : ∀ j, gen (fun σ : Cfg L => if σ j then (1:ℝ) else 0) σ
      = s 3 true σ (j - 1) - s 3 false σ (j - 1) := by
    intro j
    unfold gen
    rw [Finset.sum_eq_single j]
    · have e : ∀ c, Alt 3 c σ (j - 1) ↔ σ (j - 1) = c ∧ σ j = !c ∧ σ (j + 1) = c := fun c => by
        unfold Alt
        constructor
        · intro h
          have a := h 0 (by omega); have b := h 1 (by omega); have d := h 2 (by omega)
          simp only [Nat.cast_zero, add_zero, pat_zero, Nat.cast_one, sub_add_cancel] at a b
          rw [show j - 1 + ((2 : ℕ) : ZMod L) = j + 1 by push_cast; ring] at d
          exact ⟨a, by rw [b]; simpa using pat_succ c 0, by rw [d]; simp [pat]⟩
        · rintro ⟨a, b, d⟩ k hk
          interval_cases k
          · simpa using a
          · simp only [Nat.cast_one, sub_add_cancel]; rw [b]; simp [pat]
          · rw [show j - 1 + ((2 : ℕ) : ZMod L) = j + 1 by push_cast; ring, d]; simp [pat]
      unfold W s flip
      simp only [e, Function.update_self]
      cases σ j <;> cases σ (j - 1) <;> cases σ (j + 1) <;> simp
    · intro i _ hij
      have : flip σ i j = σ j := by unfold flip; rw [Function.update_of_ne (Ne.symm hij)]
      simp only [this, sub_self, mul_zero]
    · simp
  unfold ones N
  rw [gen_sum_div (f := fun j σ => if σ j then (1:ℝ) else 0)]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, sum_shift (fun j => s 3 true σ j),
    sum_shift (fun j => s 3 false σ j)]
  ring

end Majority
end Part1

section Part2
namespace Majority
variable {L : ℕ} [NeZero L]

/-! ### The master equation: existence, uniqueness, positivity -/

/-- The master operator as a linear map. -/
def masterL : (Cfg L → ℝ) →ₗ[ℝ] (Cfg L → ℝ) where
  toFun := master
  map_add' P Q := by
    ext σ; simp only [master, Pi.add_apply]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' r P := by
    ext σ; simp only [master, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

def masterC : (Cfg L → ℝ) →L[ℝ] (Cfg L → ℝ) := LinearMap.toContinuousLinearMap masterL

lemma masterC_apply (P : Cfg L → ℝ) : masterC P = master P := rfl

/-- Product measure: every agent independently holds opinion 1 with probability `p`. -/
def prod (p : ℝ) (σ : Cfg L) : ℝ := ∏ i, if σ i then p else 1 - p

/-- `P` solves the master equation from the product measure of density `p`. -/
structure Sol (p : ℝ) (P : ℝ → Cfg L → ℝ) : Prop where
  init : P 0 = prod p
  deriv : ∀ t, HasDerivAt P (master (P t)) t

/-- Uniformised operator. -/
def K : (Cfg L → ℝ) →L[ℝ] (Cfg L → ℝ) := masterC + (L : ℝ) • ContinuousLinearMap.id ℝ _

/-- The solution. -/
def sol (p : ℝ) (t : ℝ) : Cfg L → ℝ :=
  Real.exp (-(L : ℝ) * t) • (NormedSpace.exp (t • (K : (Cfg L → ℝ) →L[ℝ] (Cfg L → ℝ)))) (prod p)

lemma W_le_one (σ : Cfg L) (i : ZMod L) : W σ i ≤ 1 := by unfold W; split_ifs <;> norm_num

lemma K_nonneg {f : Cfg L → ℝ} (hf : ∀ σ, 0 ≤ f σ) (σ : Cfg L) : 0 ≤ K f σ := by
  have h : K f σ = ∑ i, (W (flip σ i) i * f (flip σ i) + (1 - W σ i) * f σ) := by
    have : (L : ℝ) * f σ = ∑ _i : ZMod L, f σ := by simp [ZMod.card]
    simp only [K, ContinuousLinearMap.add_apply, masterC_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this, master]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  exact Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg (W_nonneg _ _) (hf _))
    (mul_nonneg (by linarith [W_le_one σ i]) (hf _))

lemma prod_nonneg' {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (σ : Cfg L) : 0 ≤ prod p σ :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

lemma sol_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) (σ : Cfg L) :
    0 ≤ sol p t σ := by
  unfold sol
  refine mul_nonneg (Real.exp_nonneg _) ?_
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • (K : (Cfg L → ℝ) →L[ℝ] (Cfg L → ℝ)))
  have h2 := (hs.mapL (ContinuousLinearMap.apply ℝ (Cfg L → ℝ) (prod p : Cfg L → ℝ)))
  have h3 := Pi.hasSum.1 h2 σ
  refine h3.nonneg fun n => ?_
  have hpow : ∀ n (σ : Cfg L), 0 ≤ ((K : (Cfg L → ℝ) →L[ℝ] (Cfg L → ℝ)) ^ n) (prod p) σ := by
    intro n; induction n with
    | zero => exact fun σ => prod_nonneg' h0 h1 σ
    | succ n ih => intro σ; rw [pow_succ']; exact K_nonneg ih σ
  simp only [ContinuousLinearMap.apply_apply, smul_pow, ContinuousLinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hpow n σ))

lemma sol_sol (p : ℝ) : Sol p (sol p : ℝ → Cfg L → ℝ) := by
  constructor
  · simp [sol]
  · intro t
    have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (K : (Cfg L → ℝ) →L[ℝ] (Cfg L → ℝ))))
      (K * NormedSpace.exp (t • (K : (Cfg L → ℝ) →L[ℝ] (Cfg L → ℝ)))) t :=
      hasDerivAt_exp_smul_const' K t
    have h2 := h1.clm_apply (hasDerivAt_const t (prod p : Cfg L → ℝ))
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-(L : ℝ) * t))
        (Real.exp (-(L : ℝ) * t) * (-(L : ℝ))) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(L : ℝ))).exp
    refine (h3.smul h2).congr_deriv ?_
    rw [← masterC_apply]
    unfold sol
    rw [map_smul]
    set v := NormedSpace.exp (t • (K : (Cfg L → ℝ) →L[ℝ] (Cfg L → ℝ))) (prod p) with hv
    have : K v = masterC v + (L : ℝ) • v := by simp [K]
    simp only [map_zero, add_zero, ContinuousLinearMap.mul_apply, ← hv, this]
    module

lemma Sol.unique {p : ℝ} {P Q : ℝ → Cfg L → ℝ} (hP : Sol p P) (hQ : Sol p Q) : P = Q := by
  refine ODE_solution_unique_univ (v := fun _ x => masterC x) (s := fun _ => Set.univ)
    (K := ‖(masterC : (Cfg L → ℝ) →L[ℝ] (Cfg L → ℝ))‖₊) (t₀ := 0)
    (fun _ => (ContinuousLinearMap.lipschitz _).lipschitzOnWith) (fun t => ⟨hP.deriv t, trivial⟩)
    (fun t => ⟨hQ.deriv t, trivial⟩) (by rw [hP.init, hQ.init])

lemma Sol.nonneg {p : ℝ} {P : ℝ → Cfg L → ℝ} (hP : Sol p P) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (σ : Cfg L) : 0 ≤ P t σ := by
  rw [hP.unique (sol_sol p)]; exact sol_nonneg h0 h1 ht σ

/-- Evolution of expectations. -/
lemma Sol.ex_deriv {p : ℝ} {P : ℝ → Cfg L → ℝ} (hP : Sol p P) (f : Cfg L → ℝ) (t : ℝ) :
    HasDerivAt (fun t => ex (P t) f) (ex (P t) (gen f)) t := by
  rw [← ex_master]
  unfold ex
  exact HasDerivAt.fun_sum fun σ _ => ((hasDerivAt_pi.1 (hP.deriv t)) σ).mul_const _

/-! ### Product measure -/

/-- Expectation of a product observable. -/
lemma ex_prod_prod (p : ℝ) (g : ZMod L → Bool → ℝ) :
    ex (prod p) (fun σ : Cfg L => ∏ i, g i (σ i)) = ∏ i, (p * g i true + (1 - p) * g i false) := by
  unfold ex prod
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => (if b = true then p else 1 - p) * g i b)]
  exact Finset.prod_congr rfl fun i _ => by simp

lemma ex_one (p : ℝ) : ex (prod p) (fun _ : Cfg L => 1) = 1 := by
  have := ex_prod_prod (L := L) p (fun _ _ => 1)
  simpa using this

lemma Sol.mass {p : ℝ} {P : ℝ → Cfg L → ℝ} (hP : Sol p P) (t : ℝ) : ex (P t) (fun _ => 1) = 1 := by
  have h : ∀ t, HasDerivAt (fun t => ex (P t) (fun _ => 1)) 0 t := fun t => by
    have := hP.ex_deriv (fun _ => 1) t
    simpa [gen, ex] using this
  have := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  rw [this, hP.init, ex_one]

lemma ex_mono {P f g : Cfg L → ℝ} (hP : ∀ σ, 0 ≤ P σ) (h : ∀ σ, f σ ≤ g σ) : ex P f ≤ ex P g :=
  Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (hP σ)

lemma ex_add (P f g : Cfg L → ℝ) : ex P (fun σ => f σ + g σ) = ex P f + ex P g := by
  unfold ex; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma ex_sub (P f g : Cfg L → ℝ) : ex P (fun σ => f σ - g σ) = ex P f - ex P g := by
  unfold ex; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma ex_smul (P f : Cfg L → ℝ) (r : ℝ) : ex P (fun σ => r * f σ) = r * ex P f := by
  unfold ex; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Probability of an alternating string under the product measure. -/
lemma ex_s (p : ℝ) {m : ℕ} (hm : m ≤ L) (c : Bool) (j : ZMod L) :
    ex (prod p) (fun σ : Cfg L => s m c σ j) = ∏ k ∈ range m, (if pat c k then p else 1 - p) := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => j + (k : ZMod L)) (range m : Finset ℕ) := by
    intro k hk l hl h
    simp only [coe_range, Set.mem_Iio] at hk hl
    exact cast_inj (by omega) (by omega) (add_left_cancel h)
  -- the constraint on site `i`
  let g : ZMod L → Bool → ℝ := fun i b => ∏ k ∈ (range m).filter (fun k : ℕ => j + (k : ZMod L) = i),
    if b = pat c k then 1 else 0
  have h1 : (fun σ : Cfg L => s m c σ j) = fun σ => ∏ i, g i (σ i) := by
    ext σ
    have : ∏ i, g i (σ i) = ∏ k ∈ range m, if σ (j + k) = pat c k then (1:ℝ) else 0 := by
      rw [← Finset.prod_fiberwise (range m) (fun k : ℕ => j + (k : ZMod L))]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k hk => ?_
      rw [(mem_filter.1 hk).2]
    rw [this, Finset.prod_boole]
    unfold s Alt; simp
  rw [h1, ex_prod_prod, ← Finset.prod_subset (Finset.subset_univ ((range m).image fun k : ℕ => j + (k : ZMod L))),
    Finset.prod_image hinj]
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hf : (range m).filter (fun l : ℕ => j + (l : ZMod L) = j + (k : ZMod L)) = {k} := by
      ext l; simp only [mem_filter, mem_singleton]
      exact ⟨fun h => hinj (by simpa using h.1) (by simpa using hk) h.2, fun h => by rw [h]; exact ⟨hk, rfl⟩⟩
    simp only [g, hf, Finset.prod_singleton]
    cases pat c k <;> simp
  · intro i _ hi
    have hf : (range m).filter (fun l : ℕ => j + (l : ZMod L) = i) = ∅ := by
      ext l; simp only [mem_filter, notMem_empty, iff_false]
      exact fun h => hi (mem_image.2 ⟨l, h.1, h.2⟩)
    simp [g, hf]

/-! ### Translation invariance -/

/-- Rotation of the ring. -/
def rot (a : ZMod L) (σ : Cfg L) : Cfg L := fun i => σ (i + a)

lemma rot_flip (a : ZMod L) (σ : Cfg L) (i : ZMod L) : rot a (flip σ i) = flip (rot a σ) (i - a) := by
  ext k; unfold rot flip
  by_cases h : k + a = i
  · have : k = i - a := by rw [← h]; ring
    subst this; simp
  · have : k ≠ i - a := fun h' => h (by rw [h']; ring)
    rw [Function.update_of_ne h, Function.update_of_ne this]

lemma W_rot (a : ZMod L) (σ : Cfg L) (i : ZMod L) : W (rot a σ) (i - a) = W σ i := by
  unfold W rot
  rw [show i - a - 1 + a = i - 1 by ring, show i - a + 1 + a = i + 1 by ring, sub_add_cancel]

lemma Sol.rot {p : ℝ} {P : ℝ → Cfg L → ℝ} (hP : Sol p P) (a : ZMod L) :
    Sol p (fun t σ => P t (Majority.rot a σ)) := by
  constructor
  · ext σ
    simp only [hP.init, prod, Majority.rot]
    exact Equiv.prod_comp (Equiv.addRight a) (fun i => if σ i = true then p else 1 - p)
  · intro t
    refine hasDerivAt_pi.2 fun σ => ?_
    refine ((hasDerivAt_pi.1 (hP.deriv t)) (Majority.rot a σ)).congr_deriv ?_
    unfold master
    rw [← Equiv.sum_comp (Equiv.subRight a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.subRight_apply, ← rot_flip, W_rot]

lemma Sol.ex_rot {p : ℝ} {P : ℝ → Cfg L → ℝ} (hP : Sol p P) (a : ZMod L) (f : Cfg L → ℝ) (t : ℝ) :
    ex (P t) (fun σ => f (Majority.rot a σ)) = ex (P t) f := by
  have h := hP.unique (hP.rot a)
  unfold ex
  refine Finset.sum_nbij' (Majority.rot a) (Majority.rot (-a)) (by simp) (by simp) ?_ ?_ ?_
  · intro σ _; ext i; simp [Majority.rot]
  · intro σ _; ext i; simp [Majority.rot]
  · intro σ _
    have : P t σ = P t (Majority.rot a σ) := congrFun (congrFun h t) σ
    rw [this]

lemma s_rot (m : ℕ) (c : Bool) (σ : Cfg L) (j a : ZMod L) : s m c (rot a σ) j = s m c σ (j + a) := by
  unfold s Alt rot
  simp only [show ∀ k : ℕ, j + (k : ZMod L) + a = j + a + k from fun k => by ring]

/-- Alternating strings start everywhere with the same probability. -/
lemma Sol.ex_s_eq {p : ℝ} {P : ℝ → Cfg L → ℝ} (hP : Sol p P) (m : ℕ) (c : Bool) (i : ZMod L) (t : ℝ) :
    ex (P t) (fun σ => s m c σ i) = ex (P t) (N m c) := by
  have h : ∀ j, ex (P t) (fun σ => s m c σ j) = ex (P t) (fun σ => s m c σ i) := fun j => by
    rw [← hP.ex_rot (j - i) (fun σ => s m c σ i)]
    simp only [s_rot, add_sub_cancel]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have : ex (P t) (N m c) = (∑ j, ex (P t) (fun σ => s m c σ j)) / L := by
    unfold ex N; rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum]; ring
  rw [this, Finset.sum_congr rfl fun j _ => h j]
  simp [ZMod.card]; field_simp

/-- Opinion of agent `i` as a number. -/
def o (σ : Cfg L) (i : ZMod L) : ℝ := if σ i then 1 else 0

lemma Sol.ex_o_eq {p : ℝ} {P : ℝ → Cfg L → ℝ} (hP : Sol p P) (i : ZMod L) (t : ℝ) :
    ex (P t) (fun σ => o σ i) = ex (P t) ones := by
  have h : ∀ j, ex (P t) (fun σ => o σ j) = ex (P t) (fun σ => o σ i) := fun j => by
    rw [← hP.ex_rot (j - i) (fun σ => o σ i)]
    simp only [o, Majority.rot, add_sub_cancel]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have : ex (P t) ones = (∑ j, ex (P t) (fun σ => o σ j)) / L := by
    unfold ex ones o; rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum]; ring
  rw [this, Finset.sum_congr rfl fun j _ => h j]
  simp [ZMod.card]; field_simp

end Majority
end Part2

section Part3
namespace Majority
variable {L : ℕ} [NeZero L] {p : ℝ} {P : ℝ → Cfg L → ℝ}

/-- Probability that an alternating string of length `m` (either colour) starts at a given site. -/
def S (P : ℝ → Cfg L → ℝ) (m : ℕ) (t : ℝ) : ℝ := ex (P t) (N m true) + ex (P t) (N m false)

lemma Sol.N_deriv (hP : Sol p P) {m : ℕ} (hm : 2 ≤ m) (hL : m ≤ L) (c : Bool) (t : ℝ) :
    HasDerivAt (fun t => ex (P t) (N m c))
      (-((m:ℝ) - 2) * ex (P t) (N m c) - ex (P t) (N (m+1) (!c)) - ex (P t) (N (m+1) c)) t := by
  refine (hP.ex_deriv (N m c) t).congr_deriv ?_
  rw [← ex_smul, ← ex_sub, ← ex_sub]
  congr 1; ext σ; exact gen_N hm hL c σ

lemma Sol.S_deriv (hP : Sol p P) {m : ℕ} (hm : 2 ≤ m) (hL : m ≤ L) (t : ℝ) :
    HasDerivAt (S P m) (-((m:ℝ) - 2) * S P m t - 2 * S P (m+1) t) t := by
  refine ((hP.N_deriv hm hL true t).add (hP.N_deriv hm hL false t)).congr_deriv ?_
  unfold S; simp only [Bool.not_true, Bool.not_false]; ring

lemma N_nonneg (m : ℕ) (c : Bool) (σ : Cfg L) : 0 ≤ N m c σ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => s_nonneg _ _ _ _) (Nat.cast_nonneg _)

lemma Sol.eN_nonneg (hP : Sol p P) (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) (c : Bool) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ex (P t) (N m c) :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (hP.nonneg h0 h1 ht σ) (N_nonneg m c σ)

lemma Sol.S_nonneg (hP : Sol p P) (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S P m t := add_nonneg (hP.eN_nonneg h0 h1 m _ ht) (hP.eN_nonneg h0 h1 m _ ht)

/-! ### Initial values -/

lemma pat_prod (p : ℝ) (c : Bool) (n : ℕ) :
    ∏ k ∈ range (2 * n), (if pat c k then p else 1 - p) = (p * (1 - p)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ,
      pat_succ]
    have : pat c (2 * n) = c := by unfold pat; simp
    rw [this]; cases c <;> simp <;> ring

/-- Infinite-ring value of the rescaled string probabilities. -/
def F (p : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  let r := √(p * (1 - p))
  if Even m then 2 * r ^ m * Real.cosh (2 * r * u) - r ^ (m - 1) * Real.sinh (2 * r * u)
  else r ^ (m - 1) * Real.cosh (2 * r * u) - 2 * r ^ m * Real.sinh (2 * r * u)

lemma Sol.S_zero (hP : Sol p P) (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hL : m ≤ L) :
    S P m 0 = F p m 0 := by
  have hq : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  unfold S F
  rw [← hP.ex_s_eq m true 0, ← hP.ex_s_eq m false 0, hP.init, ex_s p hL, ex_s p hL]
  simp only [mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, sub_zero]
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · rw [if_pos (by simp), pat_prod, pat_prod, pow_mul, Real.sq_sqrt hq]; ring
  · rw [if_neg (by simp), Finset.prod_range_succ, Finset.prod_range_succ, pat_prod, pat_prod,
      Nat.add_sub_cancel, pow_mul, Real.sq_sqrt hq]
    simp [pat]; ring

lemma F_deriv (p : ℝ) {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    HasDerivAt (F p m) (-2 * F p (m + 1) u) u := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set r := √(p * (1 - p)) with hr
  have hl : HasDerivAt (fun u => 2 * r * u) (2 * r) u := by simpa using (hasDerivAt_id u).const_mul (2 * r)
  by_cases h : Even (n + 1)
  · have h' : ¬ Even (n + 1 + 1) := by simpa [Nat.even_add_one] using h
    have e : F p (n + 1) = fun u => 2 * r ^ (n+1) * Real.cosh (2 * r * u) - r ^ n * Real.sinh (2 * r * u) := by
      ext u; unfold F; simp only [if_pos h, Nat.add_sub_cancel, ← hr]
    rw [e]
    refine ((hl.cosh.const_mul _).sub (hl.sinh.const_mul _)).congr_deriv ?_
    unfold F; simp only [if_neg h', Nat.add_sub_cancel, ← hr]; ring
  · have h' : Even (n + 1 + 1) := by simpa [Nat.even_add_one] using h
    have e : F p (n + 1) = fun u => r ^ n * Real.cosh (2 * r * u) - 2 * r ^ (n+1) * Real.sinh (2 * r * u) := by
      ext u; unfold F; simp only [if_neg h, Nat.add_sub_cancel, ← hr]
    rw [e]
    refine ((hl.cosh.const_mul _).sub (hl.sinh.const_mul _)).congr_deriv ?_
    unfold F; simp only [if_pos h', Nat.add_sub_cancel, ← hr]; ring

lemma F_bound (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ} (hm : 2 ≤ m) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |F p m u| ≤ 4 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  unfold F
  set r := √(p * (1 - p)) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 / 2 := by
    rw [hr]; apply Real.sqrt_le_iff.2; constructor
    · norm_num
    · nlinarith [sq_nonneg (p - 1/2)]
  have hx0 : 0 ≤ 2 * r * u := by positivity
  have hx1 : 2 * r * u ≤ 1 := by nlinarith
  have he : Real.exp (2 * r * u) ≤ 2.7182818286 := (Real.exp_le_exp.2 hx1).trans Real.exp_one_lt_d9.le
  have he' : Real.exp (-(2 * r * u)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hc0 : 0 ≤ Real.cosh (2 * r * u) := (Real.cosh_pos _).le
  have hs0 : 0 ≤ Real.sinh (2 * r * u) := Real.sinh_nonneg_iff.2 hx0
  have hc : Real.cosh (2 * r * u) ≤ 2 := by rw [Real.cosh_eq]; linarith
  have hs : Real.sinh (2 * r * u) ≤ 2 := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-(2 * r * u))]
  have a1 : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr0 (by linarith)
  have a0 : 0 ≤ r ^ (n + 1) := by positivity
  have b1 : 2 * r ^ (n + 2) ≤ 1 := by rw [pow_succ]; nlinarith
  have b0 : 0 ≤ 2 * r ^ (n + 2) := by positivity
  have c1 := mul_le_mul b1 hc hc0 zero_le_one
  have c2 := mul_le_mul b1 hs hs0 zero_le_one
  have c3 := mul_le_mul a1 hc hc0 zero_le_one
  have c4 := mul_le_mul a1 hs hs0 zero_le_one
  have d1 := mul_nonneg b0 hc0
  have d2 := mul_nonneg b0 hs0
  have d3 := mul_nonneg a0 hc0
  have d4 := mul_nonneg a0 hs0
  simp only [show n + 2 - 1 = n + 1 by omega]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-! ### Comparison with the infinite ring -/

/-- Rescaled time. -/
def ut (t : ℝ) : ℝ := 1 - Real.exp (-t)

lemma ut_deriv (t : ℝ) : HasDerivAt ut (Real.exp (-t)) t := by
  have := ((hasDerivAt_id t).neg.exp).const_sub 1
  exact this.congr_deriv (by simp)
lemma ut_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ut t := by
  unfold ut; linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht)]
lemma ut_le (t : ℝ) : ut t ≤ 1 := by unfold ut; linarith [Real.exp_pos (-t)]

def G (P : ℝ → Cfg L → ℝ) (m : ℕ) (t : ℝ) : ℝ := Real.exp (((m:ℝ) - 2) * t) * S P m t

lemma Sol.G_deriv (hP : Sol p P) {m : ℕ} (hm : 2 ≤ m) (hL : m ≤ L) (t : ℝ) :
    HasDerivAt (G P m) (-2 * Real.exp (-t) * G P (m+1) t) t := by
  have h1 : HasDerivAt (fun t => Real.exp (((m:ℝ) - 2) * t)) (Real.exp (((m:ℝ) - 2) * t) * ((m:ℝ) - 2)) t := by
    simpa using ((hasDerivAt_id t).const_mul ((m:ℝ) - 2)).exp
  refine (h1.mul (hP.S_deriv hm hL t)).congr_deriv ?_
  have : Real.exp (((m:ℝ) - 2) * t) = Real.exp (-t) * Real.exp ((((m+1:ℕ):ℝ) - 2) * t) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  unfold G
  rw [this]; ring

lemma Sol.G_nonneg (hP : Sol p P) (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ G P m t :=
  mul_nonneg (Real.exp_nonneg _) (hP.S_nonneg h0 h1 m ht)

lemma Sol.G_anti (hP : Sol p P) (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ} (hm : 2 ≤ m) (hL : m ≤ L) :
    AntitoneOn (G P m) (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hP.G_deriv hm hL t).continuousAt.continuousWithinAt)
    (fun t _ => (hP.G_deriv hm hL t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(hP.G_deriv hm hL t).deriv]
  have := mul_nonneg (Real.exp_nonneg (-t)) (hP.G_nonneg h0 h1 (m+1) (le_of_lt ht))
  linarith

lemma Sol.compare (hP : Sol p P) (h0 : 0 ≤ p) (h1 : p ≤ 1) (j : ℕ) :
    ∀ m, 2 ≤ m → m + j = L → ∀ t, 0 ≤ t → |G P m t - F p m (ut t)| ≤ 8 * (2 * ut t) ^ j / j.factorial := by
  induction j with
  | zero =>
    intro m hm hL t ht
    have a := hP.G_anti h0 h1 hm (by omega) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    have b := hP.G_nonneg h0 h1 m ht
    have c : G P m 0 = F p m 0 := by
      unfold G; rw [hP.S_zero h0 h1 (by omega) (by omega)]; simp
    have d := abs_le.1 (F_bound h0 h1 hm le_rfl zero_le_one)
    have e := abs_le.1 (F_bound h0 h1 hm (ut_nonneg ht) (ut_le t))
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one]
    rw [abs_le]; constructor <;> linarith
  | succ j ih =>
    intro m hm hL T hT
    have hd : ∀ t, HasDerivAt (fun t => G P m t - F p m (ut t))
        (-2 * Real.exp (-t) * (G P (m+1) t - F p (m+1) (ut t))) t := fun t => by
      refine ((hP.G_deriv hm (by omega) t).sub ((F_deriv p (by omega) (ut t)).comp t (ut_deriv t))).congr_deriv ?_
      ring
    have hB : ∀ t, HasDerivAt (fun t => 8 * (2 * ut t) ^ (j+1) / (j+1).factorial)
        (2 * Real.exp (-t) * (8 * (2 * ut t) ^ j / j.factorial)) t := fun t => by
      refine ((((ut_deriv t).const_mul 2).pow (j+1)).const_mul 8 |>.div_const _).congr_deriv ?_
      rw [Nat.factorial_succ]; push_cast
      have : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := T)
      (f := fun t => G P m t - F p m (ut t)) (f' := fun t => -2 * Real.exp (-t) * (G P (m+1) t - F p (m+1) (ut t)))
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      (B := fun t => 8 * (2 * ut t) ^ (j+1) / (j+1).factorial)
      (B' := fun t => 2 * Real.exp (-t) * (8 * (2 * ut t) ^ j / j.factorial))
      (by
        have c : G P m 0 = F p m 0 := by
          unfold G; rw [hP.S_zero h0 h1 (by omega) (by omega)]; simp
        simp [c, ut])
      hB
      (fun t ht => by
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_two,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (ih (m+1) (by omega) (by omega) t ht.1) (by positivity))
      (Set.right_mem_Icc.2 hT)
    simpa [Real.norm_eq_abs] using this

end Majority
end Part3

section Part4
namespace Majority

lemma choose_step (N k : ℕ) (C s : ℝ) :
    C * (N + 1) * (((N + 1 + k).choose k : ℝ) * (C ^ k * s ^ (k+1) / (k+1)))
      = ((N + (k + 1)).choose (k+1) : ℝ) * (C ^ (k+1) * s ^ (k+1)) := by
  have h : (N + 1 + k).choose k * (N + 1) = (N + (k + 1)).choose (k + 1) * (k + 1) := by
    have := Nat.choose_succ_right_eq (N + 1 + k) k
    rw [show N + (k + 1) = N + 1 + k by ring, this, show N + 1 + k - k = N + 1 by omega]
  have h' : ((N + 1 + k).choose k : ℝ) * (N + 1) = ((N + (k + 1)).choose (k + 1) : ℝ) * (k + 1) := by
    exact_mod_cast h
  have hk : (k:ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination C ^ (k+1) * s ^ (k+1) * h'

/-- A hierarchy of linear equations in which every quantity is driven by slightly longer ones:
small initial values stay small. -/
theorem hierarchy {ι X : Type*} (l : Filter ι) (Λ : ι → ℕ) (hΛ : Tendsto Λ l atTop) (size : X → ℕ)
    (D D' : ι → ℝ → X → ℝ) {M C : ℝ} (hC : 0 < C)
    (hM : ∀ i t x, 0 ≤ t → |D i t x| ≤ M)
    (hder : ∀ i x, size x ≤ Λ i → ∀ t, 0 ≤ t → HasDerivAt (fun t => D i t x) (D' i t x) t)
    (hb : ∀ i x t B, size x ≤ Λ i → 0 ≤ t → (∀ y, size y ≤ size x + 1 → |D i t y| ≤ B) →
      |D' i t x| ≤ C * (size x + 1) * B)
    (h0 : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in l, ∀ x, size x ≤ N → |D i 0 x| ≤ ε) :
    ∀ (t : ℝ), 0 ≤ t → ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in l, ∀ x, size x ≤ N → |D i t x| ≤ ε := by
  set τ : ℝ := 1 / (4 * C) with hτ
  have hτ0 : 0 < τ := by positivity
  -- one time step
  have step : ∀ t₀, 0 ≤ t₀ →
      (∀ (N : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in l, ∀ x, size x ≤ N → |D i t₀ x| ≤ ε) →
      ∀ t, t₀ ≤ t → t ≤ t₀ + τ → ∀ (N : ℕ) (ε : ℝ), 0 < ε →
        ∀ᶠ i in l, ∀ x, size x ≤ N → |D i t x| ≤ ε := by
    intro t₀ ht₀ hin
    have key : ∀ k : ℕ, ∀ (N : ℕ) (η : ℝ), 0 < η → ∀ᶠ i in l, ∀ t ∈ Set.Icc t₀ (t₀ + τ), ∀ x, size x ≤ N →
        |D i t x| ≤ η + |M| * (((N + k).choose k : ℝ) * (C ^ k * (t - t₀) ^ k)) := by
      intro k
      induction k with
      | zero =>
        intro N η hη
        refine Eventually.of_forall fun i t ht x _ => ?_
        have := hM i t x (ht₀.trans ht.1)
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        linarith [le_abs_self M]
      | succ k ih =>
        intro N η hη
        have hη' : 0 < η / 2 / (C * (N + 1) * τ) := by positivity
        filter_upwards [ih (N+1) _ hη', hin N (η/2) (by positivity), hΛ.eventually_ge_atTop N]
          with i h1 h2 h3 t ht x hx
        set η' := η / 2 / (C * (N + 1) * τ) with hη'd
        have hB : ∀ s, HasDerivAt (fun s => η / 2 + C * (N + 1) * (η' * (s - t₀)
              + |M| * (((N + 1 + k).choose k : ℝ) * (C ^ k * (s - t₀) ^ (k+1) / (k+1)))))
            (C * (N + 1) * (η' + |M| * (((N + 1 + k).choose k : ℝ) * (C ^ k * (s - t₀) ^ k)))) s := fun s => by
          have a := (hasDerivAt_id s).sub_const t₀
          refine ((((a.const_mul η').add ((((a.pow (k+1)).const_mul (C^k)).div_const ((k:ℝ)+1)).const_mul
            ((N + 1 + k).choose k : ℝ) |>.const_mul |M|)).const_mul (C * (N+1))).const_add (η/2)).congr_deriv ?_
          have hk : (k:ℝ) + 1 ≠ 0 := by positivity
          simp only [id]; push_cast; field_simp
        have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := t₀) (b := t)
          (f := fun s => D i s x) (f' := fun s => D' i s x)
          (fun s hs => (hder i x (hx.trans h3) s (ht₀.trans hs.1)).continuousAt.continuousWithinAt)
          (fun s hs => (hder i x (hx.trans h3) s (ht₀.trans hs.1)).hasDerivWithinAt)
          (by simpa using h2 x hx) hB
          (fun s hs => by
            have hs' : s ∈ Set.Icc t₀ (t₀ + τ) := ⟨hs.1, hs.2.le.trans ht.2⟩
            have hnn : 0 ≤ η' + |M| * (((N + 1 + k).choose k : ℝ) * (C ^ k * (s - t₀) ^ k)) := by
              have : 0 ≤ s - t₀ := sub_nonneg.2 hs.1
              positivity
            refine (hb i x s _ (hx.trans h3) (ht₀.trans hs.1) fun y hy => h1 s hs' y (by omega)).trans ?_
            have : (size x : ℝ) ≤ N := by exact_mod_cast hx
            gcongr)
          (Set.right_mem_Icc.2 ht.1)
        rw [Real.norm_eq_abs] at hmain
        refine hmain.trans ?_
        have e := choose_step N k C (t - t₀)
        have h4 : C * (N + 1) * (η' * (t - t₀)) ≤ η / 2 := by
          have : C * (N + 1) * (η' * τ) = η / 2 := by rw [hη'd]; field_simp
          rw [← this]
          have := ht.2
          gcongr; linarith
        calc _ = η / 2 + C * (N + 1) * (η' * (t - t₀)) + |M| * (C * (N + 1) * (((N + 1 + k).choose k : ℝ)
                * (C ^ k * (t - t₀) ^ (k+1) / (k+1)))) := by ring
          _ ≤ _ := by rw [e]; linarith
    intro t ht1 ht2 N ε hε
    -- choose the number of steps
    have hlim : Tendsto (fun k : ℕ => |M| * 2 ^ N * (1/2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul
        (|M| * 2 ^ N)
    obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 (ε/2) (by positivity)).exists
    filter_upwards [key k N (ε/2) (by positivity)] with i hi x hx
    refine (hi t ⟨ht1, ht2⟩ x hx).trans ?_
    have h1 : C ^ k * (t - t₀) ^ k ≤ (1/4 : ℝ) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg hC.le (by linarith)) ?_ k
      have : C * τ = 1/4 := by rw [hτ]; field_simp
      rw [← this]; exact mul_le_mul_of_nonneg_left (by linarith) hC.le
    have h2 : ((N + k).choose k : ℝ) ≤ 2 ^ (N + k) := by exact_mod_cast Nat.choose_le_two_pow (N + k) k
    have h3 : ((N + k).choose k : ℝ) * (C ^ k * (t - t₀) ^ k) ≤ 2 ^ N * (1/2 : ℝ) ^ k := by
      calc _ ≤ (2:ℝ) ^ (N + k) * (1/4 : ℝ) ^ k := by
            refine mul_le_mul h2 h1 (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (by positivity)
        _ = _ := by rw [pow_add, mul_assoc, ← mul_pow]; norm_num
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg M)
    linarith [h4, hk, mul_assoc |M| (2 ^ N) ((1/2:ℝ) ^ k)]
  -- iterate
  have all : ∀ n : ℕ, ∀ t, 0 ≤ t → t ≤ n * τ → ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ i in l, ∀ x, size x ≤ N → |D i t x| ≤ ε := by
    intro n
    induction n with
    | zero => intro t h1 h2; have : t = 0 := le_antisymm (by simpa using h2) h1; subst this; exact h0
    | succ n ih =>
      intro t h1 h2
      by_cases h : t ≤ n * τ
      · exact ih t h1 h
      · push_cast at h2
        exact step (n * τ) (by positivity) (ih _ (by positivity) le_rfl) t (not_le.1 h).le (by linarith)
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (t / τ)
  exact all n t ht ((div_le_iff₀ hτ0).1 hn)

end Majority
end Part4

section Part5
namespace Majority
variable {L : ℕ} [NeZero L] {p : ℝ} {P : ℝ → Cfg L → ℝ}

/-! ### Strings of opinions -/

/-- `k`-th opinion of a string. -/
abbrev at' (z : List Bool) (k : ℕ) : Bool := z.getD k false

/-- Effect of flips of agent `k+1` of the string `z` on the probability of `z`:
gain if the two neighbours agree with it, loss if both disagree with it. -/
def term (f : List Bool → ℝ) (z : List Bool) (k : ℕ) : ℝ :=
  if at' z k = at' z (k+2) then
    (if at' z (k+1) = at' z k then f (z.set (k+1) (!at' z (k+1))) else -f z) else 0

/-- Effect of flips of all interior agents of a string. -/
def T (f : List Bool → ℝ) (z : List Bool) : ℝ := ∑ k ∈ range (z.length - 2), term f z k

/-- Indicator that the string `z` is seen from site `i` on. -/
def cyl (z : List Bool) (i : ZMod L) (σ : Cfg L) : ℝ :=
  if ∀ k < z.length, σ (i + k) = at' z k then 1 else 0

lemma cyl_nonneg (z : List Bool) (i : ZMod L) (σ : Cfg L) : 0 ≤ cyl z i σ := by
  unfold cyl; split_ifs <;> norm_num
lemma cyl_le_one (z : List Bool) (i : ZMod L) (σ : Cfg L) : cyl z i σ ≤ 1 := by
  unfold cyl; split_ifs <;> norm_num

lemma at_set (z : List Bool) (j : ℕ) (v : Bool) (m : ℕ) (hj : j < z.length) :
    at' (z.set j v) m = if m = j then v else at' z m := by
  unfold at'
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : m = j
  · subst h; simp [hj]
  · simp [h, Ne.symm h]

lemma term_cyl (z : List Bool) (k : ℕ) (hk : k + 2 < z.length) (i : ZMod L) (σ : Cfg L) :
    term (fun x => cyl x i σ) z k =
      if ∀ m < z.length, m ≠ k + 1 → σ (i + m) = at' z m then
        (if σ (i + k) = σ (i + (k + 2 : ℕ)) then
          (if at' z (k+1) = σ (i + k) then (if σ (i + (k+1 : ℕ)) = !at' z (k+1) then 1 else 0)
            else -(if σ (i + (k+1 : ℕ)) = at' z (k+1) then 1 else 0)) else 0) else 0 := by
  have hset : ∀ v, cyl (z.set (k+1) v) i σ =
      if (∀ m < z.length, m ≠ k + 1 → σ (i + m) = at' z m) ∧ σ (i + (k+1 : ℕ)) = v then 1 else 0 := by
    intro v; unfold cyl
    congr 1; apply propext
    simp only [List.length_set]
    constructor
    · intro h
      refine ⟨fun m hm hne => ?_, ?_⟩
      · have := h m hm; rwa [at_set z _ _ _ (by omega), if_neg hne] at this
      · have := h (k+1) (by omega); rwa [at_set z _ _ _ (by omega), if_pos rfl] at this
    · rintro ⟨h1, h2⟩ m hm
      rw [at_set z _ _ _ (by omega)]
      split_ifs with h
      · subst h; exact h2
      · exact h1 m hm h
  have hz : cyl z i σ =
      if (∀ m < z.length, m ≠ k + 1 → σ (i + m) = at' z m) ∧ σ (i + (k+1 : ℕ)) = at' z (k+1) then 1 else 0 := by
    rw [← hset]; congr 1
    refine (List.ext_getElem? fun m => ?_)
    rw [List.getElem?_set]
    split_ifs with h h'
    · subst h; simp [at', List.getD_eq_getElem?_getD, h']
    · subst h; omega
    · rfl
  unfold term
  simp only [hset, hz]
  by_cases hR : ∀ m < z.length, m ≠ k + 1 → σ (i + m) = at' z m
  · rw [hR k (by omega) (by omega), hR (k+2) (by omega) (by omega)]
    simp only [eq_true hR, true_and, if_true]
  · simp only [hR, false_and, if_false, neg_zero, ite_self]

lemma at_cons_append (w : List Bool) (b c : Bool) (m : ℕ) :
    at' (b :: (w ++ [c])) m = if m = 0 then b else if m = w.length + 1 then c
      else at' w (m - 1) := by
  unfold at'
  rcases m with _ | m
  · simp
  · simp only [List.getElem?_cons_succ, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, add_left_inj,
      List.getD_eq_getElem?_getD]
    split_ifs with h
    · subst h; simp
    · rcases lt_or_gt_of_ne h with h | h
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- Evolution of the indicator of a string. -/
lemma gen_cyl (w : List Bool) (hL : w.length + 2 ≤ L) (i : ZMod L) (σ : Cfg L) :
    gen (cyl w i) σ = ∑ b, ∑ c, T (fun x => cyl x (i - 1) σ) (b :: (w ++ [c])) := by
  have hinj : Set.InjOn (fun k : ℕ => i + (k : ZMod L)) (range w.length : Finset ℕ) := by
    intro k hk l hl h
    simp only [coe_range, Set.mem_Iio] at hk hl
    exact cast_inj (by omega) (by omega) (add_left_cancel h)
  have h1 : gen (cyl w i) σ
      = ∑ k ∈ range w.length, W σ (i + k) * (cyl w i (flip σ (i + k)) - cyl w i σ) := by
    unfold gen
    rw [← Finset.sum_image (f := fun j => W σ j * (cyl w i (flip σ j) - cyl w i σ)) hinj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have : cyl w i (flip σ j) = cyl w i σ := by
      unfold cyl
      congr 1; apply propext
      refine forall₂_congr fun k hk => ?_
      rw [flip, Function.update_of_ne fun h => hj (mem_image.2 ⟨k, mem_range.2 hk, h⟩)]
    rw [this]; ring
  rw [h1]
  unfold T
  simp only [List.length_cons, List.length_append, List.length_nil, zero_add]
  simp_rw [show ∀ n : ℕ, n + 1 + 1 - 2 = n from fun n => by omega]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  have e1 : ∀ m : ℕ, i - 1 + ((m + 1 : ℕ) : ZMod L) = i + m := fun m => by push_cast; ring
  have hterm : ∀ b c, term (fun x => cyl x (i - 1) σ) (b :: (w ++ [c])) k =
      if σ (i - 1) = b ∧ σ (i + w.length) = c ∧ (∀ m < w.length, m ≠ k → σ (i + m) = at' w m) then
        (if σ (i + k - 1) = σ (i + k + 1) then
          (if at' w k = σ (i + k - 1) then (if σ (i + k) = !at' w k then 1 else 0)
            else -(if σ (i + k) = at' w k then 1 else 0)) else 0) else 0 := by
    intro b c
    rw [term_cyl _ _ (by simp; omega)]
    have e2 : i - 1 + (k : ZMod L) = i + k - 1 := by ring
    have e3 : i - 1 + ((k + 2 : ℕ) : ZMod L) = i + k + 1 := by push_cast; ring
    rw [e3, e1, e2]
    have e4 : at' (b :: (w ++ [c])) (k + 1) = at' w k := by
      rw [at_cons_append, if_neg (by omega), if_neg (by omega)]; rfl
    rw [e4]
    congr 1; apply propext
    constructor
    · intro h
      refine ⟨?_, ?_, fun m hm hne => ?_⟩
      · have := h 0 (by simp) (by omega); rw [at_cons_append] at this; simpa using this
      · have := h (w.length + 1) (by simp) (by omega); rw [at_cons_append, e1] at this; simpa using this
      · have := h (m + 1) (by simp; omega) (by omega)
        rw [at_cons_append, e1, if_neg (by omega), if_neg (by omega)] at this; simpa using this
    · rintro ⟨h1, h2, h3⟩ m hm hne
      simp only [List.length_cons, List.length_append, List.length_nil] at hm
      rw [at_cons_append]
      split_ifs with h h'
      · subst h; simpa using h1
      · subst h'; rw [e1]; exact h2
      · obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
        rw [e1]; exact h3 m (by omega) (by omega)
  simp_rw [hterm]
  rw [Finset.sum_eq_single (σ (i - 1)) (by
        intro b _ hb; refine Finset.sum_eq_zero fun c _ => ?_
        rw [if_neg]; exact fun h => hb h.1.symm) (by simp),
    Finset.sum_eq_single (σ (i + w.length)) (by
        intro c _ hc; rw [if_neg]; exact fun h => hc h.2.1.symm) (by simp)]
  simp only [true_and]
  have hf : cyl w i (flip σ (i + k)) =
      if (∀ m < w.length, m ≠ k → σ (i + m) = at' w m) ∧ (!σ (i + k)) = at' w k then 1 else 0 := by
    unfold cyl
    congr 1; apply propext
    constructor
    · intro h
      refine ⟨fun m hm hne => ?_, by simpa [flip] using h k hk⟩
      have := h m hm
      rwa [flip, Function.update_of_ne fun h' => hne (cast_inj (by omega) (by omega) (add_left_cancel h'))]
        at this
    · rintro ⟨h1, h2⟩ m hm
      by_cases hne : m = k
      · subst hne; simpa [flip] using h2
      · rw [flip, Function.update_of_ne fun h' => hne (cast_inj (by omega) (by omega) (add_left_cancel h'))]
        exact h1 m hm hne
  have hg : cyl w i σ =
      if (∀ m < w.length, m ≠ k → σ (i + m) = at' w m) ∧ σ (i + k) = at' w k then 1 else 0 := by
    unfold cyl
    congr 1; apply propext
    constructor
    · exact fun h => ⟨fun m hm _ => h m hm, h k hk⟩
    · rintro ⟨h1, h2⟩ m hm
      by_cases hne : m = k
      · subst hne; exact h2
      · exact h1 m hm hne
  rw [hf, hg]
  by_cases hR : ∀ m < w.length, m ≠ k → σ (i + m) = at' w m
  · simp only [eq_true hR, true_and, if_true]
    unfold W
    generalize at' w k = x
    cases σ (i + k) <;> cases σ (i + k - 1) <;> cases σ (i + k + 1) <;> cases x <;> simp
  · simp only [eq_false hR, false_and, if_false, sub_self, mul_zero]

/-! ### String probabilities -/

/-- Probability of seeing the string `w` from a given site on. -/
def pr (P : ℝ → Cfg L → ℝ) (t : ℝ) (w : List Bool) : ℝ := ex (P t) (cyl w 0)

lemma Sol.pr_eq (hP : Sol p P) (t : ℝ) (w : List Bool) (i : ZMod L) : ex (P t) (cyl w i) = pr P t w := by
  unfold pr
  rw [← hP.ex_rot i (cyl w 0)]
  congr 1; ext σ; unfold cyl Majority.rot
  simp only [zero_add, add_comm i]

lemma ex_sum {ι : Type*} (s : Finset ι) (Q : Cfg L → ℝ) (f : ι → Cfg L → ℝ) :
    ex Q (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, ex Q (f i) := by
  unfold ex; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

lemma ex_T (Q : Cfg L → ℝ) (f : List Bool → Cfg L → ℝ) (z : List Bool) :
    ex Q (fun σ => T (fun x => f x σ) z) = T (fun x => ex Q (f x)) z := by
  unfold T; rw [ex_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold term; split_ifs <;> simp [ex]

/-- The hierarchy of equations for string probabilities on the ring. -/
lemma Sol.pr_deriv (hP : Sol p P) (w : List Bool) (hL : w.length + 2 ≤ L) (t : ℝ) :
    HasDerivAt (fun t => pr P t w) (∑ b, ∑ c, T (pr P t) (b :: (w ++ [c]))) t := by
  refine (hP.ex_deriv (cyl w 0) t).congr_deriv ?_
  have : gen (cyl w (0 : ZMod L)) = fun σ => ∑ b, ∑ c, T (fun x => cyl x (0 - 1) σ) (b :: (w ++ [c])) :=
    funext fun σ => gen_cyl w hL 0 σ
  rw [this, ex_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ex_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ex_T (P t) (fun x σ => cyl x (0 - 1) σ)]
  congr 1; ext x; exact hP.pr_eq t x _

lemma Sol.pr_append (hP : Sol p P) (t : ℝ) (w : List Bool) :
    ∑ c, pr P t (w ++ [c]) = pr P t w := by
  unfold pr; rw [← ex_sum]; congr 1; ext σ
  have h : ∀ c, cyl (w ++ [c]) (0 : ZMod L) σ = if σ (0 + w.length) = c then cyl w 0 σ else 0 := by
    intro c; unfold cyl
    have : (∀ k < (w ++ [c]).length, σ (0 + k) = at' (w ++ [c]) k) ↔
        (∀ k < w.length, σ (0 + k) = at' w k) ∧ σ (0 + w.length) = c := by
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add, at', List.getD_eq_getElem?_getD]
      constructor
      · intro h
        refine ⟨fun k hk => ?_, ?_⟩
        · have := h k (by omega); rwa [List.getElem?_append_left hk] at this
        · have := h w.length (by omega); simpa using this
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
        · rw [List.getElem?_append_left h]; exact h1 k h
        · simpa using h2
    simp only [this]; split_ifs <;> simp_all
  simp_rw [h]; simp

lemma Sol.pr_cons (hP : Sol p P) (t : ℝ) (w : List Bool) : ∑ b, pr P t (b :: w) = pr P t w := by
  rw [← hP.pr_eq t w 1]
  unfold pr; rw [← ex_sum]; congr 1; ext σ
  have h : ∀ b, cyl (b :: w) (0 : ZMod L) σ = if σ 0 = b then cyl w 1 σ else 0 := by
    intro b; unfold cyl
    have : (∀ k < (b :: w).length, σ (0 + k) = at' (b :: w) k) ↔
        σ 0 = b ∧ (∀ k < w.length, σ (1 + k) = at' w k) := by
      simp only [List.length_cons, zero_add, at']
      constructor
      · intro h
        refine ⟨by simpa using h 0 (by omega), fun k hk => ?_⟩
        have := h (k+1) (by omega); rw [List.getD_cons_succ] at this; rw [← this]; congr 1; push_cast; ring
      · rintro ⟨h1, h2⟩ k hk
        rcases k with _ | k
        · simpa using h1
        · rw [List.getD_cons_succ, ← h2 k (by omega)]; congr 1; push_cast; ring
    simp only [this]; split_ifs <;> simp_all
  simp_rw [h]; simp

lemma Sol.pr_nonneg (hP : Sol p P) (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) (w : List Bool) :
    0 ≤ pr P t w := Finset.sum_nonneg fun σ _ => mul_nonneg (hP.nonneg h0 h1 ht σ) (cyl_nonneg _ _ _)

lemma Sol.pr_le_one (hP : Sol p P) (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) (w : List Bool) :
    pr P t w ≤ 1 := by
  rw [← hP.mass t]; exact ex_mono (hP.nonneg h0 h1 ht) fun σ => cyl_le_one _ _ _

/-- Probability of a string under the product measure. -/
def bern (p : ℝ) (w : List Bool) : ℝ := (w.map fun b => if b then p else 1 - p).prod

lemma bern_eq (p : ℝ) (w : List Bool) :
    bern p w = ∏ k ∈ range w.length, (if at' w k then p else 1 - p) := by
  induction w with
  | nil => simp [bern]
  | cons a w ih =>
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [at', List.getD_cons_succ, List.getD_cons_zero] at ih ⊢
    rw [← ih]; simp [bern, mul_comm]

lemma Sol.pr_zero (hP : Sol p P) (w : List Bool) (hL : w.length ≤ L) : pr P 0 w = bern p w := by
  classical
  unfold pr; rw [hP.init]
  have hinj : Set.InjOn (fun k : ℕ => ((k : ℕ) : ZMod L)) (range w.length : Finset ℕ) := by
    intro k hk l hl h
    simp only [coe_range, Set.mem_Iio] at hk hl
    exact cast_inj (by omega) (by omega) h
  let g : ZMod L → Bool → ℝ := fun i b => ∏ k ∈ (range w.length).filter (fun k : ℕ => (k : ZMod L) = i),
    if b = at' w k then 1 else 0
  have h1 : (cyl w (0 : ZMod L)) = fun σ => ∏ i, g i (σ i) := by
    ext σ
    have : ∏ i, g i (σ i) = ∏ k ∈ range w.length, if σ k = at' w k then (1:ℝ) else 0 := by
      rw [← Finset.prod_fiberwise (range w.length) (fun k : ℕ => (k : ZMod L))]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k hk => ?_
      rw [(mem_filter.1 hk).2]
    rw [this, Finset.prod_boole]
    unfold cyl; simp
  rw [h1, ex_prod_prod, ← Finset.prod_subset (Finset.subset_univ ((range w.length).image fun k : ℕ => (k : ZMod L))),
    Finset.prod_image hinj]
  · rw [bern_eq]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hf : (range w.length).filter (fun l : ℕ => (l : ZMod L) = (k : ZMod L)) = {k} := by
      ext l; simp only [mem_filter, mem_singleton]
      exact ⟨fun h => hinj (by simpa using h.1) (by simpa using hk) h.2, fun h => by rw [h]; exact ⟨hk, rfl⟩⟩
    simp only [g, hf, Finset.prod_singleton]
    cases at' w k <;> simp
  · intro i _ hi
    have hf : (range w.length).filter (fun l : ℕ => (l : ZMod L) = i) = ∅ := by
      ext l; simp only [mem_filter, notMem_empty, iff_false]
      exact fun h => hi (mem_image.2 ⟨l, h.1, h.2⟩)
    simp [g, hf]

end Majority
end Part5

section Part6
namespace Majority
variable {L : ℕ} [NeZero L] {p : ℝ} {P : ℝ → Cfg L → ℝ}

/-! ### Two neighbours that disagree separate the ring -/

/-- The string `v`, then the two disagreeing agents `a`, `!a`, then `u`. -/
def anc (a : Bool) (v u : List Bool) : List Bool := v ++ a :: (!a) :: u

def tl (a : Bool) (g : List Bool → ℝ) (v : List Bool) (k : ℕ) : ℝ :=
  if at' (v ++ [a, !a]) k = at' (v ++ [a, !a]) (k+2) then
    (if at' (v ++ [a, !a]) (k+1) = at' (v ++ [a, !a]) k then g (v.set (k+1) (!at' (v ++ [a, !a]) (k+1)))
      else -g v) else 0
def tr (a : Bool) (g : List Bool → ℝ) (u : List Bool) (k : ℕ) : ℝ :=
  if at' (a :: (!a) :: u) k = at' (a :: (!a) :: u) (k+2) then
    (if at' (a :: (!a) :: u) (k+1) = at' (a :: (!a) :: u) k then g (u.set (k-1) (!at' (a :: (!a) :: u) (k+1)))
      else -g u) else 0
def TL (a : Bool) (g : List Bool → ℝ) (v : List Bool) : ℝ := ∑ k ∈ range v.length, tl a g v k
def TR (a : Bool) (g : List Bool → ℝ) (u : List Bool) : ℝ := ∑ k ∈ range u.length, tr a g u k

lemma T_split (a : Bool) (f : List Bool → ℝ) (v u : List Bool) :
    T f (anc a v u) = TL a (fun v' => f (anc a v' u)) v + TR a (fun u' => f (anc a v u')) u := by
  unfold T TL TR
  have hl : (anc a v u).length - 2 = v.length + u.length := by unfold anc; simp; omega
  rw [hl, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    have e : ∀ j ≤ v.length + 1, at' (anc a v u) j = at' (v ++ [a, !a]) j := fun j hj => by
      have : anc a v u = (v ++ [a, !a]) ++ u := by simp [anc]
      rw [this]; unfold at'
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp; omega)]
    unfold term tl
    rw [e k (by omega), e (k+1) (by omega), e (k+2) (by omega)]
    split_ifs with h1 h2
    · have hlt : k + 1 < v.length := by
        by_contra h
        have hkv : v.length = k + 1 := by omega
        have a1 : at' (v ++ [a, !a]) (k+1) = a := by
          unfold at'; rw [List.getD_eq_getElem?_getD, ← hkv]; simp
        have a2 : at' (v ++ [a, !a]) (k+2) = !a := by
          unfold at'; rw [List.getD_eq_getElem?_getD, show k + 2 = v.length + 1 by omega]
          rw [List.getElem?_append_right (by omega)]; simp
        rw [← h2, a1, a2] at h1; cases a <;> simp at h1
      unfold anc; rw [List.set_append_left _ _ hlt]
    · rfl
    · rfl
  · refine Finset.sum_congr rfl fun k hk => ?_
    have e : ∀ j, at' (anc a v u) (v.length + j) = at' (a :: (!a) :: u) j := fun j => by
      unfold at' anc
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    unfold term tr
    rw [show v.length + k + 2 = v.length + (k + 2) by ring, show v.length + k + 1 = v.length + (k + 1) by ring,
      e, e, e]
    split_ifs with h1 h2
    · rcases k with _ | k
      · exfalso; simp [at'] at h2
      · unfold anc; rw [List.set_append_right _ _ (by omega)]
        simp
    · rfl
    · rfl

lemma tl_lin (a : Bool) (g h : List Bool → ℝ) (r s : ℝ) (v : List Bool) :
    TL a (fun x => g x * r - h x * s) v = TL a g v * r - TL a h v * s := by
  unfold TL; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold tl; split_ifs <;> ring
lemma tr_lin (a : Bool) (g h : List Bool → ℝ) (r s : ℝ) (v : List Bool) :
    TR a (fun x => g x * r - h x * s) v = TR a g v * r - TR a h v * s := by
  unfold TR; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold tr; split_ifs <;> ring
lemma tl_add (a : Bool) (g : Bool → List Bool → ℝ) (v : List Bool) :
    ∑ c, TL a (g c) v = TL a (fun x => ∑ c, g c x) v := by
  unfold TL; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold tl; simp only [Fintype.sum_bool]; split_ifs <;> ring
lemma tr_add (a : Bool) (g : Bool → List Bool → ℝ) (v : List Bool) :
    ∑ c, TR a (g c) v = TR a (fun x => ∑ c, g c x) v := by
  unfold TR; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold tr; simp only [Fintype.sum_bool]; split_ifs <;> ring

lemma tl_bound (a : Bool) (g : List Bool → ℝ) (v : List Bool) {B : ℝ}
    (hB : ∀ x, x.length = v.length → |g x| ≤ B) : |TL a g v| ≤ v.length * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB v rfl)
  unfold TL
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun k _ => ?_).trans (by simp)
  unfold tl; split_ifs
  · exact hB _ (by simp)
  · rw [abs_neg]; exact hB _ rfl
  · simpa using hB0
lemma tr_bound (a : Bool) (g : List Bool → ℝ) (v : List Bool) {B : ℝ}
    (hB : ∀ x, x.length = v.length → |g x| ≤ B) : |TR a g v| ≤ v.length * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB v rfl)
  unfold TR
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun k _ => ?_).trans (by simp)
  unfold tr; split_ifs
  · exact hB _ (by simp)
  · rw [abs_neg]; exact hB _ rfl
  · simpa using hB0
lemma T_bound (f : List Bool → ℝ) (z : List Bool) {B : ℝ}
    (hB : ∀ x, x.length = z.length → |f x| ≤ B) : |T f z| ≤ (z.length - 2 : ℕ) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z rfl)
  unfold T
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun k _ => ?_).trans (by simp)
  unfold term; split_ifs
  · exact hB _ (by simp)
  · rw [abs_neg]; exact hB _ rfl
  · simpa using hB0

/-- Right side of the equation for strings containing a disagreeing pair. -/
def LA (a : Bool) (f : List Bool → ℝ) (v u : List Bool) : ℝ :=
  ∑ b, TL a (fun v' => f (anc a v' u)) (b :: v) + ∑ c, TR a (fun u' => f (anc a v u')) (u ++ [c])

lemma Sol.anc_deriv (hP : Sol p P) (a : Bool) (v u : List Bool) (hL : v.length + u.length + 4 ≤ L) (t : ℝ) :
    HasDerivAt (fun t => pr P t (anc a v u)) (LA a (pr P t) v u) t := by
  refine (hP.pr_deriv (anc a v u) (by unfold anc; simp; omega) t).congr_deriv ?_
  have h1 : ∀ b c, b :: (anc a v u ++ [c]) = anc a (b :: v) (u ++ [c]) := fun b c => by simp [anc]
  simp_rw [h1, T_split, Finset.sum_add_distrib]
  unfold LA
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [tl_add a (fun c v' => pr P t (anc a v' (u ++ [c])))]
    congr 1; ext v'
    rw [← hP.pr_append t (anc a v' u)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [anc]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [tr_add a (fun b u' => pr P t (anc a (b :: v) u'))]
    congr 1; ext u'
    rw [← hP.pr_cons t (anc a v u')]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [anc]

/-- Defect of independence. -/
def dfc (a : Bool) (f : List Bool → ℝ) (x : List Bool × List Bool × List Bool × List Bool) : ℝ :=
  f (anc a x.1 x.2.1) * f (anc a x.2.2.1 x.2.2.2) - f (anc a x.1 x.2.2.2) * f (anc a x.2.2.1 x.2.1)

def dfc' (a : Bool) (f : List Bool → ℝ) (x : List Bool × List Bool × List Bool × List Bool) : ℝ :=
  (LA a f x.1 x.2.1 * f (anc a x.2.2.1 x.2.2.2) + f (anc a x.1 x.2.1) * LA a f x.2.2.1 x.2.2.2)
    - (LA a f x.1 x.2.2.2 * f (anc a x.2.2.1 x.2.1) + f (anc a x.1 x.2.2.2) * LA a f x.2.2.1 x.2.1)

lemma dfc_ap (a : Bool) (f : List Bool → ℝ) (v u v' u' : List Bool) : dfc a f (v, u, v', u') =
    f (anc a v u) * f (anc a v' u') - f (anc a v u') * f (anc a v' u) := rfl

lemma dfc'_eq (a : Bool) (f : List Bool → ℝ) (v u v' u' : List Bool) :
    dfc' a f (v, u, v', u') = (∑ b, TL a (fun x => dfc a f (x, u, v', u')) (b :: v))
      + (∑ b, TL a (fun x => dfc a f (v, u, x, u')) (b :: v'))
      + (∑ c, TR a (fun x => dfc a f (v, x, v', u')) (u ++ [c]))
      + (∑ c, TR a (fun x => dfc a f (v, u, v', x)) (u' ++ [c])) := by
  have h1 : ∀ z, TL a (fun x => dfc a f (x, u, v', u')) z = TL a (fun x => f (anc a x u)) z * f (anc a v' u')
      - TL a (fun x => f (anc a x u')) z * f (anc a v' u) := fun z => by
    rw [← tl_lin]; rfl
  have h2 : ∀ z, TL a (fun x => dfc a f (v, u, x, u')) z = TL a (fun x => f (anc a x u')) z * f (anc a v u)
      - TL a (fun x => f (anc a x u)) z * f (anc a v u') := fun z => by
    rw [← tl_lin]; congr 1; ext x; simp only [dfc_ap]; ring
  have h3 : ∀ z, TR a (fun x => dfc a f (v, x, v', u')) z = TR a (fun x => f (anc a v x)) z * f (anc a v' u')
      - TR a (fun x => f (anc a v' x)) z * f (anc a v u') := fun z => by
    rw [← tr_lin]; congr 1; ext x; simp only [dfc_ap]; ring
  have h4 : ∀ z, TR a (fun x => dfc a f (v, u, v', x)) z = TR a (fun x => f (anc a v' x)) z * f (anc a v u)
      - TR a (fun x => f (anc a v x)) z * f (anc a v' u) := fun z => by
    rw [← tr_lin]; congr 1; ext x; simp only [dfc_ap]; ring
  simp only [h1, h2, h3, h4, dfc', LA, Fintype.sum_bool]
  ring

lemma bern_append (p : ℝ) (x y : List Bool) : bern p (x ++ y) = bern p x * bern p y := by simp [bern]
lemma bern_cons (p : ℝ) (b : Bool) (y : List Bool) : bern p (b :: y) = (if b then p else 1 - p) * bern p y := by
  simp [bern]

/-- String probabilities on the ring of `i + 5` agents. -/
def q (p : ℝ) (i : ℕ) (t : ℝ) (w : List Bool) : ℝ := pr (sol p : ℝ → Cfg (i + 5) → ℝ) t w

/-- Independence of the two sides of a disagreeing pair, on long rings, at all times. -/
theorem shield (h0 : 0 ≤ p) (h1 : p ≤ 1) (a : Bool) {t : ℝ} (ht : 0 ≤ t) (v u v' u' : List Bool) :
    Tendsto (fun i => q p i t (anc a v u) * q p i t (anc a v' u')
      - q p i t (anc a v u') * q p i t (anc a v' u)) atTop (𝓝 0) := by
  have hq0 : ∀ i t w, 0 ≤ t → 0 ≤ q p i t w := fun i t w ht => (sol_sol p).pr_nonneg h0 h1 ht w
  have hq1 : ∀ i t w, 0 ≤ t → q p i t w ≤ 1 := fun i t w ht => (sol_sol p).pr_le_one h0 h1 ht w
  have H := hierarchy atTop (fun i : ℕ => i) tendsto_id
    (fun x : List Bool × List Bool × List Bool × List Bool =>
      x.1.length + x.2.1.length + x.2.2.1.length + x.2.2.2.length)
    (fun i t x => dfc a (q p i t) x) (fun i t x => dfc' a (q p i t) x) (M := 1) (C := 8) (by norm_num)
    (by
      intro i t x ht
      have b1 := mul_le_one₀ (hq1 i t (anc a x.1 x.2.1) ht) (hq0 i t (anc a x.2.2.1 x.2.2.2) ht) (hq1 i t _ ht)
      have b2 := mul_le_one₀ (hq1 i t (anc a x.1 x.2.2.2) ht) (hq0 i t (anc a x.2.2.1 x.2.1) ht) (hq1 i t _ ht)
      have b3 := mul_nonneg (hq0 i t (anc a x.1 x.2.1) ht) (hq0 i t (anc a x.2.2.1 x.2.2.2) ht)
      have b4 := mul_nonneg (hq0 i t (anc a x.1 x.2.2.2) ht) (hq0 i t (anc a x.2.2.1 x.2.1) ht)
      unfold dfc; rw [abs_le]; constructor <;> linarith)
    (by
      intro i x hx t _
      have hS : Sol p (sol p : ℝ → Cfg (i+5) → ℝ) := sol_sol p
      exact ((hS.anc_deriv a x.1 x.2.1 (by omega) t).mul (hS.anc_deriv a x.2.2.1 x.2.2.2 (by omega) t)).sub
        ((hS.anc_deriv a x.1 x.2.2.2 (by omega) t).mul (hS.anc_deriv a x.2.2.1 x.2.1 (by omega) t)))
    (by
      rintro i ⟨v, u, v', u'⟩ t B hx _ hB
      simp only at hB hx ⊢
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (v, u, v', u') (by simp))
      rw [dfc'_eq]
      have e1 : ∀ b, |TL a (fun x => dfc a (q p i t) (x, u, v', u')) (b :: v)| ≤ (v.length + 1) * B := fun b => by
        have := tl_bound a (fun x => dfc a (q p i t) (x, u, v', u')) (b :: v) (B := B)
          fun x hx => hB _ (by simp at hx ⊢; omega)
        simpa using this
      have e2 : ∀ b, |TL a (fun x => dfc a (q p i t) (v, u, x, u')) (b :: v')| ≤ (v'.length + 1) * B := fun b => by
        have := tl_bound a (fun x => dfc a (q p i t) (v, u, x, u')) (b :: v') (B := B)
          fun x hx => hB _ (by simp at hx ⊢; omega)
        simpa using this
      have e3 : ∀ c, |TR a (fun x => dfc a (q p i t) (v, x, v', u')) (u ++ [c])| ≤ (u.length + 1) * B := fun b => by
        have := tr_bound a (fun x => dfc a (q p i t) (v, x, v', u')) (u ++ [b]) (B := B)
          fun x hx => hB _ (by simp at hx ⊢; omega)
        simpa using this
      have e4 : ∀ c, |TR a (fun x => dfc a (q p i t) (v, u, v', x)) (u' ++ [c])| ≤ (u'.length + 1) * B := fun b => by
        have := tr_bound a (fun x => dfc a (q p i t) (v, u, v', x)) (u' ++ [b]) (B := B)
          fun x hx => hB _ (by simp at hx ⊢; omega)
        simpa using this
      simp only [Fintype.sum_bool]
      have a1 := abs_le.1 (e1 true); have a2 := abs_le.1 (e1 false)
      have a3 := abs_le.1 (e2 true); have a4 := abs_le.1 (e2 false)
      have a5 := abs_le.1 (e3 true); have a6 := abs_le.1 (e3 false)
      have a7 := abs_le.1 (e4 true); have a8 := abs_le.1 (e4 false)
      have hv : 0 ≤ (v.length : ℝ) * B := by positivity
      have hu : 0 ≤ (u.length : ℝ) * B := by positivity
      have hv' : 0 ≤ (v'.length : ℝ) * B := by positivity
      have hu' : 0 ≤ (u'.length : ℝ) * B := by positivity
      push_cast
      rw [abs_le]; constructor <;> nlinarith)
    (by
      intro N ε hε
      filter_upwards [eventually_ge_atTop N] with i hi x hx
      have hS : Sol p (sol p : ℝ → Cfg (i+5) → ℝ) := sol_sol p
      have : dfc a (q p i 0) x = 0 := by
        unfold dfc q
        rw [hS.pr_zero _ (by unfold anc; simp; omega), hS.pr_zero _ (by unfold anc; simp; omega),
          hS.pr_zero _ (by unfold anc; simp; omega), hS.pr_zero _ (by unfold anc; simp; omega)]
        unfold anc; simp only [bern_append, bern_cons]; ring
      rw [this]; simpa using hε.le)
    t ht
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (H (v.length + u.length + v'.length + u'.length) (ε/2) (by positivity))
  refine ⟨N, fun i hi => ?_⟩
  have := hN i hi.le (v, u, v', u') le_rfl
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt this (by linarith)

/-- On long rings the string probabilities converge. -/
theorem q_cauchy (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) (w : List Bool) :
    CauchySeq fun i => q p i t w := by
  have hq0 : ∀ i t w, 0 ≤ t → 0 ≤ q p i t w := fun i t w ht => (sol_sol p).pr_nonneg h0 h1 ht w
  have hq1 : ∀ i t w, 0 ≤ t → q p i t w ≤ 1 := fun i t w ht => (sol_sol p).pr_le_one h0 h1 ht w
  have hmin : Tendsto (fun x : ℕ × ℕ => min x.1 x.2 / 2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b, 2*b)] with x hx
    have := hx.1; have := hx.2; simp only at *; omega
  have H := hierarchy (atTop : Filter (ℕ × ℕ)) (fun x => min x.1 x.2 / 2) hmin
    (fun w : List Bool => (w.length + 1) / 2)
    (fun i t w => q p i.1 t w - q p i.2 t w)
    (fun i t w => ∑ b, ∑ c, T (fun x => q p i.1 t x - q p i.2 t x) (b :: (w ++ [c]))) (M := 1) (C := 8) (by norm_num)
    (by
      intro i t x ht
      have := hq0 i.1 t x ht; have := hq0 i.2 t x ht; have := hq1 i.1 t x ht; have := hq1 i.2 t x ht
      rw [abs_le]; constructor <;> linarith)
    (by
      intro i x hx t _
      refine (((sol_sol p : Sol p (sol p : ℝ → Cfg (i.1+5) → ℝ)).pr_deriv x (by omega) t).sub
        ((sol_sol p : Sol p (sol p : ℝ → Cfg (i.2+5) → ℝ)).pr_deriv x (by omega) t)).congr_deriv ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun c _ => ?_
      unfold T; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      unfold term q; split_ifs <;> ring)
    (by
      intro i x t B hx _ hB
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x (by omega))
      have e : ∀ b c, |T (fun x => q p i.1 t x - q p i.2 t x) (b :: (x ++ [c]))| ≤ x.length * B := fun b c => by
        have := T_bound (fun x => q p i.1 t x - q p i.2 t x) (b :: (x ++ [c])) (B := B)
          fun y hy => hB _ (by simp at hy; omega)
        simpa using this
      have a1 := abs_le.1 (e true true); have a2 := abs_le.1 (e true false)
      have a3 := abs_le.1 (e false true); have a4 := abs_le.1 (e false false)
      have : (x.length : ℝ) ≤ 2 * ((x.length + 1) / 2 : ℕ) := by exact_mod_cast (by omega)
      have := mul_le_mul_of_nonneg_right this hB0
      simp only [Fintype.sum_bool]
      rw [abs_le]; constructor <;> nlinarith)
    (by
      intro N ε hε
      filter_upwards [eventually_ge_atTop (2*N, 2*N)] with i hi x hx
      have h1 := hi.1; have h2 := hi.2
      simp only at h1 h2
      unfold q
      rw [(sol_sol p).pr_zero x (by omega), (sol_sol p).pr_zero x (by omega), sub_self, abs_zero]
      exact hε.le)
    t ht
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨⟨N1, N2⟩, hN⟩ := eventually_atTop.1 (H ((w.length + 1)/2) (ε/2) (by positivity))
  refine ⟨max N1 N2, fun m hm n hn => ?_⟩
  have := hN (m, n) ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hn⟩ w le_rfl
  rw [Real.dist_eq]
  exact lt_of_le_of_lt this (by linarith)

end Majority
end Part6

section Part7
namespace Majority
variable {p : ℝ}

/-! ### The infinite ring -/

/-- String probabilities in the limit of an infinite ring. -/
def pinf (p t : ℝ) (w : List Bool) : ℝ := limUnder atTop fun i => q p i t w

lemma q_sol (p : ℝ) (i : ℕ) : Sol p (sol p : ℝ → Cfg (i+5) → ℝ) := sol_sol p

variable (h0 : 0 ≤ p) (h1 : p ≤ 1)
include h0 h1

lemma pinf_tendsto {t : ℝ} (ht : 0 ≤ t) (w : List Bool) :
    Tendsto (fun i => q p i t w) atTop (𝓝 (pinf p t w)) := (q_cauchy h0 h1 ht w).tendsto_limUnder

lemma q_nonneg (i : ℕ) {t : ℝ} (ht : 0 ≤ t) (w : List Bool) : 0 ≤ q p i t w :=
  (q_sol p i).pr_nonneg h0 h1 ht w
lemma q_le_one (i : ℕ) {t : ℝ} (ht : 0 ≤ t) (w : List Bool) : q p i t w ≤ 1 :=
  (q_sol p i).pr_le_one h0 h1 ht w

lemma pinf_nonneg {t : ℝ} (ht : 0 ≤ t) (w : List Bool) : 0 ≤ pinf p t w :=
  ge_of_tendsto' (pinf_tendsto h0 h1 ht w) fun i => q_nonneg h0 h1 i ht w

lemma pinf_append {t : ℝ} (ht : 0 ≤ t) (w : List Bool) : ∑ c, pinf p t (w ++ [c]) = pinf p t w := by
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun c _ => pinf_tendsto h0 h1 ht (w ++ [c])) ?_
  refine (pinf_tendsto h0 h1 ht w).congr fun i => ((q_sol p i).pr_append t w).symm
lemma pinf_cons {t : ℝ} (ht : 0 ≤ t) (w : List Bool) : ∑ b, pinf p t (b :: w) = pinf p t w := by
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun c _ => pinf_tendsto h0 h1 ht (c :: w)) ?_
  refine (pinf_tendsto h0 h1 ht w).congr fun i => ((q_sol p i).pr_cons t w).symm

lemma pinf_zero (w : List Bool) : pinf p 0 w = bern p w := by
  refine tendsto_nhds_unique (pinf_tendsto h0 h1 le_rfl w) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop w.length] with i hi
  exact ((q_sol p i).pr_zero w (by omega)).symm

/-- Exact independence of the two sides of a disagreeing pair. -/
theorem pinf_shield (a : Bool) {t : ℝ} (ht : 0 ≤ t) (v u v' u' : List Bool) :
    pinf p t (anc a v u) * pinf p t (anc a v' u') = pinf p t (anc a v u') * pinf p t (anc a v' u) := by
  have h := tendsto_nhds_unique (shield h0 h1 a ht v u v' u')
    (((pinf_tendsto h0 h1 ht _).mul (pinf_tendsto h0 h1 ht _)).sub
      ((pinf_tendsto h0 h1 ht _).mul (pinf_tendsto h0 h1 ht _)))
  linarith

omit h0 h1 in
/-- Right side of the exact hierarchy. -/
def E (f : List Bool → ℝ) (w : List Bool) : ℝ := ∑ b, ∑ c, T f (b :: (w ++ [c]))

omit h0 h1 in
lemma E_bound (f : List Bool → ℝ) (w : List Bool) (hf : ∀ x, |f x| ≤ 1) : |E f w| ≤ 4 * w.length := by
  have e : ∀ b c, |T f (b :: (w ++ [c]))| ≤ w.length := fun b c => by
    have := T_bound f (b :: (w ++ [c])) (B := 1) fun y _ => hf y
    simpa using this
  have a1 := abs_le.1 (e true true); have a2 := abs_le.1 (e true false)
  have a3 := abs_le.1 (e false true); have a4 := abs_le.1 (e false false)
  unfold E; simp only [Fintype.sum_bool]
  rw [abs_le]; constructor <;> linarith

omit h0 h1 in
lemma T_tendsto {ι : Type*} {l : Filter ι} {f : ι → List Bool → ℝ} {g : List Bool → ℝ}
    (h : ∀ w, Tendsto (fun i => f i w) l (𝓝 (g w))) (z : List Bool) :
    Tendsto (fun i => T (f i) z) l (𝓝 (T g z)) := by
  unfold T
  refine tendsto_finsetSum _ fun k _ => ?_
  unfold term; split_ifs
  · exact h _
  · exact (h _).neg
  · exact tendsto_const_nhds
omit h0 h1 in
lemma E_tendsto {ι : Type*} {l : Filter ι} {f : ι → List Bool → ℝ} {g : List Bool → ℝ}
    (h : ∀ w, Tendsto (fun i => f i w) l (𝓝 (g w))) (w : List Bool) :
    Tendsto (fun i => E (f i) w) l (𝓝 (E g w)) :=
  tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => T_tendsto h _

omit h0 h1 in
lemma q_deriv (i : ℕ) (w : List Bool) (hw : w.length ≤ i) (t : ℝ) :
    HasDerivAt (fun t => q p i t w) (E (q p i t) w) t := (q_sol p i).pr_deriv w (by omega) t

omit h0 h1 in
lemma q_cont (i : ℕ) (w : List Bool) : Continuous fun t => q p i t w := by
  have : ∀ t, HasDerivAt (fun t => q p i t w) _ t := fun t => (q_sol p i).ex_deriv (cyl w 0) t
  exact continuous_iff_continuousAt.2 fun t => (this t).continuousAt

lemma abs_q (i : ℕ) {t : ℝ} (ht : 0 ≤ t) (w : List Bool) : |q p i t w| ≤ 1 := by
  rw [abs_of_nonneg (q_nonneg h0 h1 i ht w)]; exact q_le_one h0 h1 i ht w

/-- Probability of an isolated agent decays. -/
lemma q_decay (i : ℕ) (w : List Bool) (hw : w.length ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    |E (q p i t) w| ≤ 2 * w.length * Real.exp (-t) := by
  have hS := q_sol p i
  have e : E (q p i t) w = ex (sol p t : Cfg (i+5) → ℝ) (gen (cyl w 0)) :=
    (q_deriv i w hw t).unique (hS.ex_deriv (cyl w 0) t)
  have hW : ∀ (σ : Cfg (i+5)) j, W σ j = s 3 true σ (j-1) + s 3 false σ (j-1) := by
    intro σ j
    have e : ∀ c, Alt 3 c σ (j - 1) ↔ σ (j - 1) = c ∧ σ j = !c ∧ σ (j + 1) = c := fun c => by
      unfold Alt
      constructor
      · intro h
        have a := h 0 (by omega); have b := h 1 (by omega); have d := h 2 (by omega)
        simp only [Nat.cast_zero, add_zero, pat_zero, Nat.cast_one, sub_add_cancel] at a b
        rw [show j - 1 + ((2 : ℕ) : ZMod (i+5)) = j + 1 by push_cast; ring] at d
        exact ⟨a, by rw [b]; simpa using pat_succ c 0, by rw [d]; simp [pat]⟩
      · rintro ⟨a, b, d⟩ k hk
        interval_cases k
        · simpa using a
        · simp only [Nat.cast_one, sub_add_cancel]; rw [b]; simp [pat]
        · rw [show j - 1 + ((2 : ℕ) : ZMod (i+5)) = j + 1 by push_cast; ring, d]; simp [pat]
    unfold W s; simp only [e]
    cases σ j <;> cases σ (j - 1) <;> cases σ (j + 1) <;> simp
  have hexW : ∀ j, ex (sol p t : Cfg (i+5) → ℝ) (fun σ => W σ j) = S (sol p : ℝ → Cfg (i+5) → ℝ) 3 t := by
    intro j
    simp_rw [hW]
    rw [ex_add, hS.ex_s_eq, hS.ex_s_eq]; rfl
  have hS3 : S (sol p : ℝ → Cfg (i+5) → ℝ) 3 t ≤ 2 * Real.exp (-t) := by
    have a := hS.G_anti h0 h1 (m := 3) (by norm_num) (by omega) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    have b : S (sol p : ℝ → Cfg (i+5) → ℝ) 3 0 ≤ 2 := by
      have : ∀ c, ex (sol p 0 : Cfg (i+5) → ℝ) (N 3 c) ≤ 1 := fun c => by
        rw [← hS.ex_s_eq 3 c 0 0, ← hS.mass 0]
        exact ex_mono (hS.nonneg h0 h1 le_rfl) fun σ => s_le_one _ _ _ _
      unfold S; linarith [this true, this false]
    unfold G at a
    simp only [mul_zero, Real.exp_zero, one_mul] at a
    norm_num at a
    have c := mul_le_mul_of_nonneg_left (a.trans b) (Real.exp_nonneg (-t))
    rw [← mul_assoc, ← Real.exp_add] at c
    simp at c; linarith
  have hpt : ∀ σ : Cfg (i+5), |gen (cyl w 0) σ| ≤ ∑ k ∈ range w.length, W σ (k : ZMod (i+5)) := by
    intro σ
    have hinj : Set.InjOn (fun k : ℕ => (k : ZMod (i+5))) (range w.length : Finset ℕ) := by
      intro k hk l hl h
      simp only [coe_range, Set.mem_Iio] at hk hl
      exact cast_inj (by omega) (by omega) h
    unfold gen
    rw [← Finset.sum_image (f := fun j => W σ j) hinj]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_subset (Finset.subset_univ ((range w.length).image fun k : ℕ => (k : ZMod (i+5))))]
    · refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (W_nonneg _ _)]
      refine mul_le_of_le_one_right (W_nonneg _ _) ?_
      have a1 := cyl_nonneg w 0 σ; have a2 := cyl_le_one w 0 σ
      have a3 := cyl_nonneg w 0 (flip σ j); have a4 := cyl_le_one w 0 (flip σ j)
      rw [abs_le]; constructor <;> linarith
    · intro j _ hj
      have : cyl w 0 (flip σ j) = cyl w 0 σ := by
        unfold cyl
        congr 1; apply propext
        refine forall₂_congr fun k hk => ?_
        rw [flip, Function.update_of_ne fun h => hj (mem_image.2 ⟨k, mem_range.2 hk, by rw [← h]; simp⟩)]
      rw [this]; simp
  rw [e]
  calc |ex (sol p t : Cfg (i+5) → ℝ) (gen (cyl w 0))|
      ≤ ex (sol p t : Cfg (i+5) → ℝ) (fun σ => ∑ k ∈ range w.length, W σ (k : ZMod (i+5))) := by
        unfold ex
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        rw [abs_mul, abs_of_nonneg (hS.nonneg h0 h1 ht σ)]
        exact mul_le_mul_of_nonneg_left (hpt σ) (hS.nonneg h0 h1 ht σ)
    _ = w.length * S (sol p : ℝ → Cfg (i+5) → ℝ) 3 t := by
        rw [ex_sum, Finset.sum_congr rfl fun k _ => hexW _]; simp
    _ ≤ w.length * (2 * Real.exp (-t)) := by gcongr
    _ = _ := by ring

lemma q_close (i : ℕ) (w : List Bool) (hw : w.length ≤ i) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    |q p i u w - q p i t w| ≤ 2 * w.length * (Real.exp (-t) - Real.exp (-u)) := by
  have hE : ∀ x, HasDerivAt (fun x => 2 * (w.length : ℝ) * Real.exp (-x)) (-(2 * w.length * Real.exp (-x))) x :=
    fun x => by
      have := ((hasDerivAt_id x).neg.exp).const_mul (2 * (w.length : ℝ))
      exact this.congr_deriv (by simp)
  have a : AntitoneOn (fun x => q p i x w + 2 * w.length * Real.exp (-x)) (Set.Ici 0) := by
    have hd := fun x => (q_deriv (p := p) i w hw x).fun_add (hE x)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]; linarith [(abs_le.1 (q_decay h0 h1 i w hw (le_of_lt hx))).2]
  have b : MonotoneOn (fun x => q p i x w - 2 * w.length * Real.exp (-x)) (Set.Ici 0) := by
    have hd := fun x => (q_deriv (p := p) i w hw x).fun_sub (hE x)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]; linarith [(abs_le.1 (q_decay h0 h1 i w hw (le_of_lt hx))).1]
  have a' := a (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (ht.trans htu)) htu
  have b' := b (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (ht.trans htu)) htu
  simp only at a' b'
  rw [abs_le]; constructor <;> linarith

lemma pinf_close (w : List Bool) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    |pinf p u w - pinf p t w| ≤ 2 * w.length * (Real.exp (-t) - Real.exp (-u)) := by
  refine le_of_tendsto ((pinf_tendsto h0 h1 (ht.trans htu) w).sub (pinf_tendsto h0 h1 ht w)).abs ?_
  filter_upwards [eventually_ge_atTop w.length] with i hi using q_close h0 h1 i w hi ht htu

lemma pinf_cont (w : List Bool) : Continuous fun t => pinf p (max t 0) w := by
  have : Continuous fun t : ℝ => 2 * (w.length : ℝ) * Real.exp (-(max t 0)) := by fun_prop
  rw [Metric.continuous_iff] at this ⊢
  intro b ε hε
  obtain ⟨δ, hδ, h⟩ := this b ε hε
  refine ⟨δ, hδ, fun a ha => lt_of_le_of_lt ?_ (h a ha)⟩
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total (max a 0) (max b 0) with hab | hab
  · rw [abs_sub_comm]
    refine (pinf_close h0 h1 w (le_max_right _ _) hab).trans ((le_of_eq (by ring)).trans (le_abs_self _))
  · rw [abs_sub_comm (2 * (w.length : ℝ) * _)]
    refine (pinf_close h0 h1 w (le_max_right _ _) hab).trans ((le_of_eq (by ring)).trans (le_abs_self _))

/-- The infinite ring satisfies the exact hierarchy. -/
theorem pinf_deriv (w : List Bool) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => pinf p t w) (E (pinf p t) w) (Set.Ici 0) t := by
  have hc : Continuous fun s => E (pinf p (max s 0)) w := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    exact E_tendsto (fun w => (pinf_cont h0 h1 w).continuousAt) w
  have hint : ∀ t, 0 ≤ t → pinf p t w = bern p w + ∫ s in (0:ℝ)..t, E (pinf p (max s 0)) w := by
    intro t ht
    have hlim : Tendsto (fun i => ∫ s in (0:ℝ)..t, E (q p i s) w) atTop
        (𝓝 (∫ s in (0:ℝ)..t, E (pinf p (max s 0)) w)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 4 * w.length) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun i => ?_
        have : Continuous fun s => E (q p i s) w := continuous_iff_continuousAt.2 fun s =>
          E_tendsto (fun w => (q_cont i w).continuousAt) w
        exact this.aestronglyMeasurable
      · refine Eventually.of_forall fun i => Eventually.of_forall fun s hs => ?_
        rw [Set.uIoc_of_le ht] at hs
        exact E_bound _ w fun x => abs_q h0 h1 i hs.1.le x
      · exact intervalIntegrable_const
      · refine Eventually.of_forall fun s hs => ?_
        rw [Set.uIoc_of_le ht] at hs
        rw [max_eq_left hs.1.le]
        exact E_tendsto (fun w => pinf_tendsto h0 h1 hs.1.le w) w
    refine tendsto_nhds_unique (pinf_tendsto h0 h1 ht w) ((hlim.const_add (bern p w)).congr' ?_)
    filter_upwards [eventually_ge_atTop w.length] with i hi
    have hcont : Continuous fun s => E (q p i s) w := continuous_iff_continuousAt.2 fun s =>
      E_tendsto (fun w => (q_cont i w).continuousAt) w
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => q_deriv i w hi s) (hcont.intervalIntegrable _ _)]
    have : q p i 0 w = bern p w := (q_sol p i).pr_zero w (by omega)
    rw [this]; ring
  have hF : HasDerivAt (fun t => bern p w + ∫ s in (0:ℝ)..t, E (pinf p (max s 0)) w) (E (pinf p (max t 0)) w) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  rw [max_eq_left ht] at hF
  exact hF.hasDerivWithinAt.congr (fun s hs => hint s hs) (hint t ht)

omit h0 h1 in
lemma E_lower (f : List Bool → ℝ) (hf : ∀ x, 0 ≤ f x) (w : List Bool)
    (h1 : ∀ w, ∑ c, f (w ++ [c]) = f w) (h2 : ∀ w, ∑ b, f (b :: w) = f w) : -(w.length * f w) ≤ E f w := by
  have e : ∀ b c, -(w.length * f (b :: (w ++ [c]))) ≤ T f (b :: (w ++ [c])) := fun b c => by
    unfold T
    have : (b :: (w ++ [c])).length - 2 = w.length := by simp
    rw [this]
    have : -((w.length : ℝ) * f (b :: (w ++ [c]))) = ∑ k ∈ range w.length, -f (b :: (w ++ [c])) := by simp
    rw [this]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold term; split_ifs
    · linarith [hf (b :: (w ++ [c])), hf ((b :: (w ++ [c])).set (k + 1) !at' (b :: (w ++ [c])) (k + 1))]
    · exact le_rfl
    · linarith [hf (b :: (w ++ [c]))]
  have hs : f w = ∑ b, ∑ c, f (b :: (w ++ [c])) := by
    rw [← h2 w]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [← h1 (b :: w)]; rfl
  rw [hs]
  have a1 := e true true; have a2 := e true false; have a3 := e false true; have a4 := e false false
  unfold E; simp only [Fintype.sum_bool]; linarith

lemma pinf_lower (w : List Bool) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(w.length * t)) * bern p w ≤ pinf p t w := by
  refine ge_of_tendsto (pinf_tendsto h0 h1 ht w) ?_
  filter_upwards [eventually_ge_atTop w.length] with i hi
  have hexp : ∀ x, HasDerivAt (fun x => Real.exp (w.length * x)) (Real.exp (w.length * x) * w.length) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul (w.length : ℝ)).exp
  have b : MonotoneOn (fun x => Real.exp (w.length * x) * q p i x w) (Set.Ici 0) := by
    have hd := fun x => (hexp x).fun_mul (q_deriv (p := p) i w hi x)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have := E_lower (q p i x) (fun y => q_nonneg h0 h1 i (le_of_lt hx) y) w
      (fun w => (q_sol p i).pr_append x w) (fun w => (q_sol p i).pr_cons x w)
    have := mul_le_mul_of_nonneg_left this (Real.exp_nonneg (w.length * x))
    linarith
  have b' := b (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  have hz : q p i 0 w = bern p w := (q_sol p i).pr_zero w (by omega)
  simp only [mul_zero, Real.exp_zero, one_mul, hz] at b'
  have := mul_le_mul_of_nonneg_left b' (Real.exp_nonneg (-(w.length * t)))
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this

omit h0 h1 in
lemma bern_pos (h0 : 0 < p) (h1 : p < 1) (w : List Bool) : 0 < bern p w := by
  induction w with
  | nil => simp [bern]
  | cons a w ih => rw [bern_cons]; refine mul_pos ?_ ih; split_ifs <;> linarith

omit h0 h1 in
lemma pinf_pos (h0 : 0 < p) (h1 : p < 1) (w : List Bool) {t : ℝ} (ht : 0 ≤ t) : 0 < pinf p t w :=
  (mul_pos (Real.exp_pos _) (bern_pos h0 h1 w)).trans_le (pinf_lower h0.le h1.le w ht)

/-! ### Steady states -/

/-- Steady state of the infinite ring. -/
def pst (p : ℝ) (w : List Bool) : ℝ := limUnder atTop fun t => pinf p t w
/-- Steady state of the ring of `i + 5` agents. -/
def qst (p : ℝ) (i : ℕ) (w : List Bool) : ℝ := limUnder atTop fun t => q p i t w

omit h0 h1 in
lemma exp_lim (c : ℝ) : Tendsto (fun t : ℝ => 2 * c * Real.exp (-t)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (2 * c)

omit h0 h1 in
lemma cauchy_of_close {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t u, 0 ≤ t → t ≤ u → |f u - f t| ≤ 2 * c * (Real.exp (-t) - Real.exp (-u))) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧ ∀ t, 0 ≤ t → |limUnder atTop f - f t| ≤ 2 * c * Real.exp (-t) := by
  have hC : CauchySeq f := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 (exp_lim c)).2 ε hε)
    refine ⟨max N 0, fun n hn => ?_⟩
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (h _ n (le_max_right _ _) hn) (lt_of_le_of_lt ?_ (hN (max N 0) (le_max_left _ _)))
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-n)]) (by positivity)
  refine ⟨hC.tendsto_limUnder, fun t ht => ?_⟩
  refine le_of_tendsto (hC.tendsto_limUnder.sub_const (f t)).abs ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  exact (h t u ht hu).trans (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-u)]) (by positivity))

lemma pst_spec (w : List Bool) : Tendsto (fun t => pinf p t w) atTop (𝓝 (pst p w)) ∧
    ∀ t, 0 ≤ t → |pst p w - pinf p t w| ≤ 2 * w.length * Real.exp (-t) :=
  cauchy_of_close (Nat.cast_nonneg _) fun t u ht htu => pinf_close h0 h1 w ht htu
lemma qst_spec (i : ℕ) (w : List Bool) (hw : w.length ≤ i) : Tendsto (fun t => q p i t w) atTop (𝓝 (qst p i w)) ∧
    ∀ t, 0 ≤ t → |qst p i w - q p i t w| ≤ 2 * w.length * Real.exp (-t) :=
  cauchy_of_close (Nat.cast_nonneg _) fun t u ht htu => q_close h0 h1 i w hw ht htu

/-- The steady state of long rings converges to that of the infinite ring. -/
theorem qst_tendsto (w : List Bool) : Tendsto (fun i => qst p i w) atTop (𝓝 (pst p w)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t, ht, ht0⟩ := (((tendsto_order.1 (exp_lim (w.length:ℝ))).2 (ε/3) (by positivity)).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (pinf_tendsto h0 h1 ht0 w) (ε/3) (by positivity)
  refine ⟨max N w.length, fun i hi => ?_⟩
  have a := (qst_spec h0 h1 i w ((le_max_right _ _).trans hi)).2 t ht0
  have b := (pst_spec h0 h1 w).2 t ht0
  have c := hN i ((le_max_left _ _).trans hi)
  rw [Real.dist_eq, abs_lt] at c
  rw [abs_le] at a b
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

end Majority
end Part7

section Part8
namespace Majority
variable {p : ℝ}

/-! ### The n-site approximation -/

/-- The n-site closure: the probability of a string of `n+1` agents is expressed through strings of `n`
agents, `p(x₀…xₙ) = p(x₀…xₙ₋₁) p(x₁…xₙ) / p(x₁…xₙ₋₁)`. -/
def cl (f : List Bool → ℝ) (x : List Bool) : ℝ :=
  f x.dropLast * f x.tail / ∑ c, f (x.tail.dropLast ++ [c])

/-- Flips of the first agent; `g` gives the probability of the string with the left neighbour added. -/
def first (g : List Bool → ℝ) (w : List Bool) : ℝ :=
  if at' w 0 = at' w 1 then g (at' w 1 :: w.set 0 (!at' w 0)) else -g (at' w 1 :: w)

/-- Flips of the last agent; `g` gives the probability of the string with the right neighbour added. -/
def last (g : List Bool → ℝ) (w : List Bool) : ℝ :=
  if at' w (w.length - 1) = at' w (w.length - 2) then
    g (w.set (w.length - 1) (!at' w (w.length - 1)) ++ [at' w (w.length - 2)])
  else -g (w ++ [at' w (w.length - 2)])

/-- Right side of the equations of the n-site approximation. -/
def rhs (f : List Bool → ℝ) (w : List Bool) : ℝ := first (cl f) w + T f w + last (cl f) w

/-- `f` solves the n-site approximation started from the product measure of density `p`;
`κ` is the time scale (the paper has `κ = 1/3` for `n = 3` and `κ = 1/4` for `n = 4`). -/
structure NSite (p κ : ℝ) (n : ℕ) (f : ℝ → List Bool → ℝ) : Prop where
  init : ∀ w : List Bool, w.length = n → f 0 w = bern p w
  deriv : ∀ t, 0 ≤ t → ∀ w : List Bool, w.length = n →
    HasDerivWithinAt (fun t => f t w) (κ * rhs (f t) w) (Set.Ici 0) t

/-- For consistent probabilities the exact hierarchy involves one neighbour at a time. -/
lemma E_eq (f : List Bool → ℝ) (h1 : ∀ w, ∑ c, f (w ++ [c]) = f w) (h2 : ∀ w, ∑ b, f (b :: w) = f w)
    (w : List Bool) (hw : 3 ≤ w.length) : E f w = first f w + T f w + last f w := by
  obtain ⟨n, hn⟩ : ∃ n, w.length = n + 2 := ⟨w.length - 2, by omega⟩
  have hT : ∀ b c, T f (b :: (w ++ [c])) = term f (b :: (w ++ [c])) 0
      + ∑ k ∈ range n, term f (b :: (w ++ [c])) (k+1) + term f (b :: (w ++ [c])) (n+1) := by
    intro b c
    unfold T
    rw [show (b :: (w ++ [c])).length - 2 = n + 1 + 1 by simp [hn], Finset.sum_range_succ,
      Finset.sum_range_succ']
    ring
  have hat : ∀ b c m, m < w.length → at' (b :: (w ++ [c])) (m+1) = at' w m := fun b c m hm => by
    rw [at_cons_append, if_neg (by omega), if_neg (by omega)]; rfl
  have hset : ∀ b c m v, m < w.length → (b :: (w ++ [c])).set (m+1) v = b :: (w.set m v ++ [c]) :=
    fun b c m v hm => by rw [List.set_cons_succ, List.set_append_left _ _ hm]
  have hf1 : ∀ x b, ∑ c, f (b :: (x ++ [c])) = f (b :: x) := fun x b => h1 (b :: x)
  have hf2 : ∀ x c, ∑ b, f (b :: (x ++ [c])) = f (x ++ [c]) := fun x c => h2 _
  unfold E
  simp only [hT, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · have ht : ∀ b c, term f (b :: (w ++ [c])) 0 = if b = at' w 1 then
          (if at' w 0 = at' w 1 then f (at' w 1 :: (w.set 0 (!at' w 0) ++ [c])) else -f (at' w 1 :: (w ++ [c])))
          else 0 := fun b c => by
        unfold term
        rw [show (0:ℕ) + 2 = 1 + 1 by rfl, hat _ _ 0 (by omega), hat _ _ 1 (by omega), hset _ _ 0 _ (by omega)]
        have : at' (b :: (w ++ [c])) 0 = b := by simp [at']
        rw [this]
        by_cases hb : b = at' w 1
        · subst hb; simp only [if_true]
        · rw [if_neg hb, if_neg hb]
      simp only [ht]
      rw [Finset.sum_eq_single (at' w 1) (fun b _ hb => Finset.sum_eq_zero fun c _ => if_neg hb) (by simp)]
      simp only [if_true]
      unfold first
      split_ifs
      · exact hf1 _ _
      · rw [Finset.sum_neg_distrib, hf1]
    · unfold T
      rw [show w.length - 2 = n by omega]
      simp_rw [Finset.sum_comm (s := (univ : Finset Bool)) (t := range n)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := mem_range.1 hk
      have ht : ∀ b c, term f (b :: (w ++ [c])) (k+1) = term (fun x => f (b :: (x ++ [c]))) w k := fun b c => by
        unfold term
        rw [show k + 1 + 2 = (k + 2) + 1 by ring, hat _ _ k (by omega), hat _ _ (k+1) (by omega),
          hat _ _ (k+2) (by omega), hset _ _ (k+1) _ (by omega)]
      simp only [ht]
      unfold term
      split_ifs
      · simp_rw [hf1]; exact h2 _
      · simp_rw [Finset.sum_neg_distrib, hf1]; rw [h2]
      · simp
  · have ht : ∀ b c, term f (b :: (w ++ [c])) (n+1) = if c = at' w n then
          (if at' w (n+1) = at' w n then f (b :: (w.set (n+1) (!at' w (n+1)) ++ [at' w n]))
            else -f (b :: (w ++ [at' w n]))) else 0 := fun b c => by
      unfold term
      have : at' (b :: (w ++ [c])) (n + 1 + 2) = c := by
        rw [at_cons_append, if_neg (by omega), if_pos (by omega)]
      rw [hat _ _ n (by omega), hat _ _ (n+1) (by omega), hset _ _ (n+1) _ (by omega), this]
      by_cases hb : c = at' w n
      · subst hb; simp only [if_true]
      · rw [if_neg hb, if_neg (fun h => hb h.symm)]
    simp only [ht]
    rw [Finset.sum_comm, Finset.sum_eq_single (at' w n) (fun b _ hb => Finset.sum_eq_zero fun c _ => if_neg hb) (by simp)]
    simp only [if_true]
    unfold last
    rw [show w.length - 1 = n + 1 by omega, show w.length - 2 = n by omega]
    split_ifs
    · exact hf2 _ _
    · rw [Finset.sum_neg_distrib, hf2]

/-- The closure is exact for every string that contains an agent just about to flip at one end. -/
lemma cl_left (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : 0 ≤ t) (b : Bool) (r : List Bool) (hr : r ≠ []) :
    cl (pinf p t) (b :: (!b) :: b :: r) = pinf p t (b :: (!b) :: b :: r) := by
  obtain ⟨r, c, rfl⟩ : ∃ r' c, r = r' ++ [c] := ⟨r.dropLast, r.getLast hr, (List.dropLast_append_getLast hr).symm⟩
  unfold cl
  have e1 : (b :: (!b) :: b :: (r ++ [c])).dropLast = anc (!b) [b] r := by
    rw [show b :: (!b) :: b :: (r ++ [c]) = (b :: (!b) :: b :: r) ++ [c] by simp, List.dropLast_concat]
    simp [anc]
  have e2 : (b :: (!b) :: b :: (r ++ [c])).tail = anc (!b) [] (r ++ [c]) := by simp [anc]
  have e3 : (b :: (!b) :: b :: (r ++ [c])).tail.dropLast = anc (!b) [] r := by
    rw [show b :: (!b) :: b :: (r ++ [c]) = b :: ((!b) :: b :: r ++ [c]) by simp, List.tail_cons,
      List.dropLast_concat]; simp [anc]
  have e4 : b :: (!b) :: b :: (r ++ [c]) = anc (!b) [b] (r ++ [c]) := by simp [anc]
  rw [e3, pinf_append h0.le h1.le ht, e1, e2, e4, div_eq_iff (pinf_pos h0 h1 _ ht).ne',
    pinf_shield h0.le h1.le (!b) ht [b] r [] (r ++ [c])]

lemma cl_right (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : 0 ≤ t) (c : Bool) (r : List Bool) (hr : r ≠ []) :
    cl (pinf p t) (r ++ [c, !c, c]) = pinf p t (r ++ [c, !c, c]) := by
  obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  unfold cl
  have e1 : (b :: r ++ [c, !c, c]).dropLast = anc c (b :: r) [] := by
    rw [show b :: r ++ [c, !c, c] = (b :: r ++ [c, !c]) ++ [c] by simp, List.dropLast_concat]; simp [anc]
  have e2 : (b :: r ++ [c, !c, c]).tail = anc c r [c] := by simp [anc]
  have e3 : (b :: r ++ [c, !c, c]).tail.dropLast = anc c r [] := by
    rw [show (b :: r ++ [c, !c, c]).tail = (r ++ [c, !c]) ++ [c] by simp, List.dropLast_concat]; simp [anc]
  have e4 : b :: r ++ [c, !c, c] = anc c (b :: r) [c] := by simp [anc]
  rw [e3, pinf_append h0.le h1.le ht, e1, e2, e4, div_eq_iff (pinf_pos h0 h1 _ ht).ne',
    pinf_shield h0.le h1.le c ht (b :: r) [c] r []]

lemma first_cl (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : 0 ≤ t) (w : List Bool) (hw : 3 ≤ w.length) :
    first (cl (pinf p t)) w = first (pinf p t) w := by
  obtain ⟨x, y, z, r, rfl⟩ : ∃ x y z r, w = x :: y :: z :: r := by
    rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
    · simp at hw
    · simp at hw
    · simp at hw
    · exact ⟨x, y, z, r, rfl⟩
  unfold first
  simp only [at', List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  split_ifs with h
  · subst h; exact cl_left h0 h1 ht x (z :: r) (by simp)
  · have : x = !y := by cases x <;> cases y <;> simp_all
    subst this; rw [cl_left h0 h1 ht y (z :: r) (by simp)]

lemma last_cl (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : 0 ≤ t) (w : List Bool) (hw : 3 ≤ w.length) :
    last (cl (pinf p t)) w = last (pinf p t) w := by
  obtain ⟨r, y, x, hr, rfl⟩ : ∃ r y x, r ≠ [] ∧ w = r ++ [y, x] := by
    have h2 : w.drop (w.length - 2) = [w[w.length - 2], w[w.length - 1]] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
        List.drop_eq_nil_of_le (by omega)]
      congr 2; congr 1; omega
    refine ⟨w.take (w.length - 2), w[w.length - 2], w[w.length - 1], ?_, ?_⟩
    · intro h; have := congrArg List.length h; simp at this; omega
    · rw [← h2, List.take_append_drop]
  have a1 : at' (r ++ [y, x]) (r.length + 1) = x := by simp [at', List.getElem?_append_right]
  have a2 : at' (r ++ [y, x]) r.length = y := by simp [at', List.getElem?_append_right]
  unfold last
  rw [show (r ++ [y, x]).length - 1 = r.length + 1 by simp, show (r ++ [y, x]).length - 2 = r.length by simp,
    a1, a2]
  split_ifs with h
  · subst h
    have : (r ++ [x, x]).set (r.length + 1) (!x) ++ [x] = r ++ [x, !x, x] := by
      rw [List.set_append_right _ _ (by omega)]; simp
    rw [this]; exact cl_right h0 h1 ht x r hr
  · have : x = !y := by cases x <;> cases y <;> simp_all
    subst this
    have : r ++ [y, !y] ++ [y] = r ++ [y, !y, y] := by simp
    rw [this, cl_right h0 h1 ht y r hr]

/-- The exact probabilities of `n` contiguous agents solve the n-site approximation, for every `n ≥ 3`. -/
theorem pinf_nsite (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 3 ≤ n) :
    NSite p κ n (fun t => pinf p (κ * t)) := by
  constructor
  · intro w _; simp only [mul_zero]; exact pinf_zero h0.le h1.le w
  · intro t ht w hw
    have hκt : 0 ≤ κ * t := by positivity
    have h := pinf_deriv h0.le h1.le w hκt
    have e : E (pinf p (κ * t)) w = rhs (pinf p (κ * t)) w := by
      rw [E_eq _ (pinf_append h0.le h1.le hκt) (pinf_cons h0.le h1.le hκt) w (by omega)]
      unfold rhs
      rw [first_cl h0 h1 hκt w (by omega), last_cl h0 h1 hκt w (by omega)]
    rw [e] at h
    have hm : HasDerivWithinAt (fun t => κ * t) κ (Set.Ici 0) t := by
      simpa using ((hasDerivAt_id t).const_mul κ).hasDerivWithinAt
    refine (h.comp t hm fun s hs => ?_).congr_deriv (mul_comm _ _)
    exact mul_nonneg hκ.le hs

/-! ### Uniqueness of the solution of the n-site approximation -/

/-- Probability vectors of strings of length `n`. -/
abbrev V (n : ℕ) := List.Vector Bool n → ℝ

def extd {n : ℕ} (g : V n) (w : List Bool) : ℝ := if h : w.length = n then g ⟨w, h⟩ else 0

lemma extd_eq {n : ℕ} (f : List Bool → ℝ) (w : List Bool) (hw : w.length = n) :
    extd (fun x : List.Vector Bool n => f x.1) w = f w := by unfold extd; rw [dif_pos hw]

lemma cl_congr {f g : List Bool → ℝ} {n : ℕ} (h : ∀ w, w.length = n → f w = g w) (x : List Bool)
    (hx : x.length = n + 1) (hn : 1 ≤ n) : cl f x = cl g x := by
  unfold cl
  rw [h _ (by simp [hx]), h _ (by simp [hx])]
  congr 1
  exact Finset.sum_congr rfl fun c _ => h _ (by simp [hx]; omega)

lemma rhs_congr {f g : List Bool → ℝ} {n : ℕ} (h : ∀ w, w.length = n → f w = g w) (w : List Bool)
    (hw : w.length = n) (hn : 1 ≤ n) : rhs f w = rhs g w := by
  unfold rhs first last T term
  congr 1
  · congr 1
    · split_ifs
      · exact cl_congr h _ (by simp [hw]) hn
      · rw [cl_congr h _ (by simp [hw]) hn]
    · refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · exact h _ (by simp [hw])
      · rw [h _ hw]
      · rfl
  · split_ifs
    · exact cl_congr h _ (by simp [hw]) hn
    · rw [cl_congr h _ (by simp [hw]) hn]

/-- Vector field of the n-site approximation. -/
def vf (κ : ℝ) (n : ℕ) (g : V n) : V n := fun x => κ * rhs (extd g) x.1

lemma extd_contDiff {n : ℕ} (w : List Bool) : ContDiff ℝ 1 (fun g : V n => extd g w) := by
  unfold extd; split_ifs with h
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : List.Vector Bool n => ℝ) ⟨w, h⟩).contDiff
  · exact contDiff_const

lemma vf_contDiffAt (κ : ℝ) {n : ℕ} (g : V n) (hg : ∀ w : List Bool, w.length + 1 = n → ∑ c, extd g (w ++ [c]) ≠ 0)
    (hn : 1 ≤ n) : ContDiffAt ℝ 1 (vf κ n) g := by
  have hcl : ∀ x : List Bool, x.length = n + 1 → ContDiffAt ℝ 1 (fun g : V n => cl (extd g) x) g := by
    intro x hx
    unfold cl
    refine ((extd_contDiff _).contDiffAt.mul (extd_contDiff _).contDiffAt).div ?_ (hg _ (by simp [hx]; omega))
    exact ContDiffAt.sum fun c _ => (extd_contDiff _).contDiffAt
  refine contDiffAt_pi.2 fun x => ?_
  unfold vf
  refine contDiffAt_const.mul ?_
  unfold rhs first last T term
  refine (ContDiffAt.add ?_ ?_).add ?_
  · split_ifs
    · exact hcl _ (by simp)
    · exact (hcl _ (by simp)).neg
  · refine ContDiffAt.sum fun k _ => ?_
    split_ifs
    · exact (extd_contDiff _).contDiffAt
    · exact (extd_contDiff _).contDiffAt.neg
    · exact contDiffAt_const
  · split_ifs
    · exact hcl _ (by simp)
    · exact (hcl _ (by simp)).neg

/-- The n-site approximation has only one solution, the exact one. -/
theorem NSite.exact (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 3 ≤ n)
    {f : ℝ → List Bool → ℝ} (hf : NSite p κ n f) {t : ℝ} (ht : 0 ≤ t) {w : List Bool} (hw : w.length = n) :
    f t w = pinf p (κ * t) w := by
  have hg := pinf_nsite h0 h1 hκ hn
  let F : ℝ → V n := fun t x => f t x.1
  let G : ℝ → V n := fun t x => pinf p (κ * t) x.1
  have toV : ∀ {f : ℝ → List Bool → ℝ}, NSite p κ n f → ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun t => (fun x => f t x.1 : V n)) (vf κ n (fun x => f t x.1)) (Set.Ici 0) t := by
    intro f hf t ht
    refine hasDerivWithinAt_pi.2 fun x => ?_
    refine (hf.deriv t ht x.1 x.2).congr_deriv ?_
    unfold vf
    rw [rhs_congr (fun w hw => (extd_eq (f t) w hw).symm) x.1 x.2 (by omega)]
  have hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (vf κ n (F t)) (Set.Ici 0) t := toV hf
  have hG : ∀ t, 0 ≤ t → HasDerivWithinAt G (vf κ n (G t)) (Set.Ici 0) t := toV hg
  have hFc : ContinuousOn F (Set.Ici 0) := fun t ht => (hF t ht).continuousWithinAt
  have hGc : ContinuousOn G (Set.Ici 0) := fun t ht => (hG t ht).continuousWithinAt
  have key : Set.Icc 0 t ⊆ {s | F s = G s} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · have : IsClosed (Set.Icc 0 t ∩ {s | F s = G s}) := by
        have := (hFc.mono (Set.Icc_subset_Ici_self : Set.Icc 0 t ⊆ _)).prodMk (hGc.mono Set.Icc_subset_Ici_self)
        exact this.preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
      rwa [Set.inter_comm] at this
    · show F 0 = G 0
      ext x; exact (hf.init x.1 x.2).trans (hg.init x.1 x.2).symm
    · rintro s ⟨hs, hst⟩ y hy
      have hs0 : 0 ≤ s := hst.1
      obtain ⟨K, U, hU, hLip⟩ := (vf_contDiffAt κ (G s) (fun w hw => by
        have : ∀ c, extd (G s) (w ++ [c]) = pinf p (κ * s) (w ++ [c]) := fun c =>
          extd_eq (pinf p (κ * s)) _ (by simp [hw])
        simp_rw [this]
        rw [pinf_append h0.le h1.le (by positivity)]
        exact (pinf_pos h0 h1 w (by positivity)).ne') (by omega)).exists_lipschitzOnWith
      have hsub : Set.Ici s ⊆ Set.Ici (0:ℝ) := Set.Ici_subset_Ici.2 hs0
      have e1 : ∀ᶠ r in 𝓝[≥] s, F r ∈ U := by
        have := ((hFc s hs0).mono hsub).tendsto
        rw [show F s = G s from hs] at this
        exact this hU
      have e2 : ∀ᶠ r in 𝓝[≥] s, G r ∈ U := ((hGc s hs0).mono hsub).tendsto hU
      obtain ⟨u, hu, hu'⟩ := (mem_nhdsGE_iff_exists_Icc_subset.1 (e1.and e2))
      have hu : s < u := hu
      have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => vf κ n) (s := fun _ => U) (K := K)
        (f := F) (g := G) (a := s) (b := u) (fun _ _ => hLip)
        (hFc.mono (Set.Icc_subset_Ici_self.trans hsub))
        (fun r hr => (hF r (hs0.trans hr.1)).mono (Set.Ici_subset_Ici.2 (hs0.trans hr.1)))
        (fun r hr => (hu' ⟨hr.1, hr.2.le⟩).1)
        (hGc.mono (Set.Icc_subset_Ici_self.trans hsub))
        (fun r hr => (hG r (hs0.trans hr.1)).mono (Set.Ici_subset_Ici.2 (hs0.trans hr.1)))
        (fun r hr => (hu' ⟨hr.1, hr.2.le⟩).2) hs
      exact ⟨min u y, this ⟨le_min hu.le (le_of_lt hy), min_le_left _ _⟩, lt_min hu hy, min_le_right _ _⟩
  exact congrFun (key (Set.right_mem_Icc.2 ht)) (⟨w, hw⟩ : List.Vector Bool n)

end Majority
end Part8

section Part9
namespace Majority
variable {p : ℝ}

/-- `ȳ(ρ₀)`, Eq. (30) of the paper. -/
def ybar (p : ℝ) : ℝ := p * (1 - p) * Real.cosh (2 * √(p * (1 - p)))
  - 1 / 2 * √(p * (1 - p)) * Real.sinh (2 * √(p * (1 - p)))
/-- `ρ̄(ρ₀)`, Eq. (24). -/
def rhobar (p : ℝ) : ℝ := p ^ 2 * (3 - 2 * p)
/-- `φ̄(ρ₀)`, Eq. (34). -/
def phibar (p : ℝ) : ℝ := p ^ 2 * (3 - 2 * p) - ybar p
/-- `ψ̄(ρ₀)`, Eq. (35). -/
def psibar (p : ℝ) : ℝ := p ^ 2 * (3 - 2 * p) - 2 * ybar p

variable (h0 : 0 ≤ p) (h1 : p ≤ 1)
include h0 h1

omit h0 h1 in
lemma cyl_s (i : ℕ) (σ : Cfg (i+5)) :
    cyl [true] 0 σ = o σ 0 ∧ cyl [true, false] 0 σ = s 2 true σ 0 ∧ cyl [false, true] 0 σ = s 2 false σ 0
      ∧ cyl [true, false, true] 0 σ = s 3 true σ 0 ∧ cyl [false, true, false] 0 σ = s 3 false σ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold cyl
  · unfold o; simp [at']
  all_goals
    unfold s Alt; congr 1; apply propext
    refine forall₂_congr fun k hk => ?_
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k <;> simp [at', pat]

/-- Density of opinion 1 at time `t`, on every ring. -/
theorem density_exact (i : ℕ) (t : ℝ) :
    q p i t [true] = p + p * (1 - p) * (2 * p - 1) * (1 - Real.exp (-t)) := by
  have hS := q_sol p i
  set D : ℝ → ℝ := fun t => ex (sol p t : Cfg (i+5) → ℝ) (N 3 true) - ex (sol p t : Cfg (i+5) → ℝ) (N 3 false) with hD
  have hDd : ∀ t, HasDerivAt D (-D t) t := fun t => by
    refine ((hS.N_deriv (m := 3) (by norm_num) (by omega) true t).sub
      (hS.N_deriv (m := 3) (by norm_num) (by omega) false t)).congr_deriv ?_
    simp only [hD, Bool.not_true, Bool.not_false]; push_cast; ring
  have hO : ∀ t, HasDerivAt (fun t => q p i t [true]) (D t) t := fun t => by
    have e : (fun t => q p i t [true]) = fun t => ex (sol p t : Cfg (i+5) → ℝ) ones := by
      ext t; rw [← hS.ex_o_eq 0 t]; unfold q pr; congr 1; ext σ; exact (cyl_s i σ).1
    rw [e]
    refine (hS.ex_deriv ones t).congr_deriv ?_
    simp only [hD]; rw [← ex_sub]; congr 1; ext σ; exact gen_ones (by omega) σ
  have hD0 : D 0 = p * (1 - p) * (2 * p - 1) := by
    simp only [hD]
    rw [← hS.ex_s_eq 3 true 0, ← hS.ex_s_eq 3 false 0, hS.init, ex_s p (by omega), ex_s p (by omega)]
    simp [Finset.prod_range_succ, pat, show ¬ Odd 2 by decide]; ring
  have hq0 : q p i 0 [true] = p := by
    have := hS.pr_zero [true] (by simp); unfold q; rw [this]; simp [bern]
  have c1 : ∀ t, HasDerivAt (fun t => q p i t [true] + D t) 0 t := fun t =>
    ((hO t).fun_add (hDd t)).congr_deriv (by ring)
  have c2 : ∀ t, HasDerivAt (fun t => Real.exp t * D t) 0 t := fun t =>
    ((Real.hasDerivAt_exp t).fun_mul (hDd t)).congr_deriv (by ring)
  have k1 := is_const_of_deriv_eq_zero (fun t => (c1 t).differentiableAt) (fun t => (c1 t).deriv) t 0
  have k2 := is_const_of_deriv_eq_zero (fun t => (c2 t).differentiableAt) (fun t => (c2 t).deriv) t 0
  simp only [Real.exp_zero, one_mul] at k1 k2
  have k3 : D t = Real.exp (-t) * D 0 := by rw [← k2, ← mul_assoc, ← Real.exp_add]; simp
  rw [hq0, k3, hD0] at k1
  linarith

/-- Probability that two neighbours disagree, on the infinite ring at time `t`. -/
lemma pair_exact {t : ℝ} (ht : 0 ≤ t) :
    pinf p t [true, false] + pinf p t [false, true] = F p 2 (ut t) := by
  refine tendsto_nhds_unique ((pinf_tendsto h0 h1 ht _).add (pinf_tendsto h0 h1 ht _)) ?_
  have e : ∀ i, q p i t [true, false] + q p i t [false, true] = G (sol p : ℝ → Cfg (i+5) → ℝ) 2 t := fun i => by
    have hS := q_sol p i
    unfold G S
    rw [← hS.ex_s_eq 2 true 0, ← hS.ex_s_eq 2 false 0]
    unfold q pr
    rw [show (cyl [true, false] 0 : Cfg (i+5) → ℝ) = fun σ => s 2 true σ 0 from funext fun σ => (cyl_s i σ).2.1,
      show (cyl [false, true] 0 : Cfg (i+5) → ℝ) = fun σ => s 2 false σ 0 from funext fun σ => (cyl_s i σ).2.2.1]
    norm_num
  simp_rw [e]
  rw [tendsto_iff_dist_tendsto_zero]
  have hz : Tendsto (fun i : ℕ => 8 * ((2 * ut t) ^ (i+3) / ((i+3).factorial : ℝ))) atTop (𝓝 0) := by
    simpa using ((FloorSemiring.tendsto_pow_div_factorial_atTop (2 * ut t)).comp (tendsto_add_atTop_nat 3)).const_mul 8
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hz
  rw [Real.dist_eq, ← mul_div_assoc]
  exact (q_sol p i).compare h0 h1 (i+3) 2 le_rfl (by omega) t ht

lemma ut_tendsto : Tendsto ut atTop (𝓝 1) := by
  unfold ut; simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1

/-- Steady state: marginals. -/
lemma pst_append (w : List Bool) : ∑ c, pst p (w ++ [c]) = pst p w := by
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun c _ => (pst_spec h0 h1 (w ++ [c])).1) ?_
  refine (pst_spec h0 h1 w).1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht using (pinf_append h0 h1 ht w).symm
lemma pst_cons (w : List Bool) : ∑ b, pst p (b :: w) = pst p w := by
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun c _ => (pst_spec h0 h1 (c :: w)).1) ?_
  refine (pst_spec h0 h1 w).1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht using (pinf_cons h0 h1 ht w).symm

lemma pst_one : pst p [true] = rhobar p := by
  refine tendsto_nhds_unique (pst_spec h0 h1 [true]).1 ?_
  have : Tendsto (fun t => p + p * (1 - p) * (2 * p - 1) * ut t) atTop (𝓝 (rhobar p)) := by
    have := ((ut_tendsto h0 h1).const_mul (p * (1 - p) * (2 * p - 1))).const_add p
    convert this using 2; unfold rhobar; ring
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun i => (density_exact h0 h1 i t).symm)
    (pinf_tendsto h0 h1 ht [true])

lemma pst_pair : pst p [true, false] + pst p [false, true] = 2 * ybar p := by
  refine tendsto_nhds_unique ((pst_spec h0 h1 _).1.add (pst_spec h0 h1 _).1) ?_
  have hc : Continuous (F p 2) := continuous_iff_continuousAt.2 fun u => (F_deriv p (by norm_num) u).continuousAt
  have := (hc.tendsto 1).comp (ut_tendsto h0 h1)
  have e : F p 2 1 = 2 * ybar p := by
    have hq : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
    unfold F ybar
    simp only [show Even 2 from even_two, if_true, mul_one, Real.sq_sqrt hq]; norm_num; ring
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht using (pair_exact h0 h1 ht).symm

lemma pst_isolated (c : Bool) : pst p [c, !c, c] = 0 := by
  have hb : ∀ i t, 0 ≤ t → q p i t [c, !c, c] ≤ 2 * Real.exp (-t) := by
    intro i t ht
    have hS := q_sol p i
    have a := hS.G_anti h0 h1 (m := 3) (by norm_num) (by omega) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    have b : S (sol p : ℝ → Cfg (i+5) → ℝ) 3 0 ≤ 2 := by
      have : ∀ c, ex (sol p 0 : Cfg (i+5) → ℝ) (N 3 c) ≤ 1 := fun c => by
        rw [← hS.ex_s_eq 3 c 0 0, ← hS.mass 0]
        exact ex_mono (hS.nonneg h0 h1 le_rfl) fun σ => s_le_one _ _ _ _
      unfold S; linarith [this true, this false]
    unfold G at a
    simp only [mul_zero, Real.exp_zero, one_mul] at a
    norm_num at a
    have c' := mul_le_mul_of_nonneg_left (a.trans b) (Real.exp_nonneg (-t))
    rw [← mul_assoc, ← Real.exp_add] at c'
    simp at c'
    have d : q p i t [c, !c, c] = ex (sol p t : Cfg (i+5) → ℝ) (N 3 c) := by
      rw [← hS.ex_s_eq 3 c 0]; unfold q pr; congr 1; ext σ
      cases c
      · exact (cyl_s i σ).2.2.2.2
      · exact (cyl_s i σ).2.2.2.1
    have n1 := hS.eN_nonneg h0 h1 3 true ht
    have n2 := hS.eN_nonneg h0 h1 3 false ht
    have : q p i t [c, !c, c] ≤ S (sol p : ℝ → Cfg (i+5) → ℝ) 3 t := by
      rw [d]; unfold S; cases c <;> linarith
    linarith
  refine tendsto_nhds_unique (pst_spec h0 h1 _).1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using exp_lim 1 : Tendsto (fun t : ℝ => 2 * Real.exp (-t)) atTop (𝓝 0)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using pinf_nonneg h0 h1 ht _
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact le_of_tendsto' (pinf_tendsto h0 h1 ht _) fun i => hb i t ht

theorem steady_formulas : pst p [true] = rhobar p ∧ pst p [true, true] = phibar p ∧
    pst p [true, true, true] = psibar p ∧ pst p [true, false, true] = 0 := by
  have a1 := pst_one h0 h1
  have a2 := pst_pair h0 h1
  have a3 := pst_isolated h0 h1 true
  have a4 := pst_isolated h0 h1 false
  have b1 := pst_append h0 h1 [true]
  have b2 := pst_cons h0 h1 [true]
  have b3 := pst_append h0 h1 [false, true]
  have b4 := pst_cons h0 h1 [true, true]
  simp only [Fintype.sum_bool, List.cons_append, List.nil_append, Bool.not_true, Bool.not_false] at *
  unfold phibar psibar
  unfold rhobar at a1
  refine ⟨a1, ?_, ?_, a3⟩ <;> linarith

omit h0 h1 in
/-- For `n = 3` the equations are Eq. (20) of the paper, up to its time scale 1/3. Here
`x0 = p(000)`, `x1 = p(100) = p(001)`, `x2 = p(110) = p(011)`, `x1C = p(010)`, `x2C = p(101)`, `x3 = p(111)`,
and `y = x1C + x2 = x2C + x1`. -/
theorem paper_eq20 (f : List Bool → ℝ) (x0 x1 x2 x1C x2C x3 : ℝ)
    (e0 : f [false, false, false] = x0) (e1 : f [true, false, false] = x1) (e1' : f [false, false, true] = x1)
    (e2 : f [true, true, false] = x2) (e2' : f [false, true, true] = x2) (e3 : f [false, true, false] = x1C)
    (e4 : f [true, false, true] = x2C) (e5 : f [true, true, true] = x3) (hy : x1C + x2 = x2C + x1)
    (hy0 : x2C + x1 ≠ 0) :
    rhs f [true, false, false] = x1C / (x1C + x2) * (x2C - x1) ∧
    rhs f [true, true, false] = x2C / (x2C + x1) * (x1C - x2) ∧
    rhs f [false, true, false] = -(x1C / (x2C + x1) * (3 * x2C + x1)) ∧
    rhs f [true, false, true] = -(x2C / (x1C + x2) * (3 * x1C + x2)) ∧
    rhs f [false, false, false] = x1C / (x1C + x2) * (x1C + 2 * x1 + x2) ∧
    rhs f [true, true, true] = x2C / (x2C + x1) * (x2C + x1 + 2 * x2) := by
  have hy1 : x1C + x2 ≠ 0 := by rw [hy]; exact hy0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rhs, first, last, T, term, cl, at', List.length_cons, List.length_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, List.tail_cons, List.dropLast_cons₂,
      List.dropLast_singleton, List.cons_append, List.nil_append, Fintype.sum_bool, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, Bool.not_true, Bool.not_false, reduceIte, Nat.reduceAdd, Nat.reduceSub,
      Bool.true_eq_false, Bool.false_eq_true, Finset.range_one, Finset.sum_singleton,
      e0, e1, e1', e2, e2', e3, e4, e5]
  all_goals
    try rw [show x2 + x1C = x2C + x1 by linarith]
    try rw [show x1C + x2 = x2C + x1 by linarith]
    try rw [show x1 + x2C = x2C + x1 by ring]
    try field_simp
  · ring
  · ring
  · ring
  · linear_combination x2C * hy
  · linear_combination -x1C * hy
  · ring

/-- **Main theorem.** Opinions on a ring of `i + 5` agents start independent with density `p` and follow the
extended majority-vote dynamics. (1) Every string probability has a limit for `t → ∞`. (2) These steady-state
values converge as the ring grows. (3) For every `n ≥ 3` the n-site approximation has a solution, and every solution
gives, for all strings of `n` contiguous agents, the exact infinite-ring probabilities at all times (up to
the time scale) and the exact steady-state values. (4) For strings of up to three agents these are Eqs. (24), (34), (35). -/
theorem nsite_exact (h0 : 0 < p) (h1 : p < 1) :
    (∀ i w, w.length ≤ i → Tendsto (fun t => q p i t w) atTop (𝓝 (qst p i w))) ∧
    (∀ w, Tendsto (fun i => qst p i w) atTop (𝓝 (pst p w))) ∧
    (∀ n, 3 ≤ n → ∀ κ, 0 < κ → (∃ f, NSite p κ n f) ∧ ∀ f, NSite p κ n f → ∀ w : List Bool, w.length = n →
      (∀ t, 0 ≤ t → Tendsto (fun i => q p i (κ * t) w) atTop (𝓝 (f t w))) ∧
      Tendsto (fun t => f t w) atTop (𝓝 (pst p w))) ∧
    (pst p [true] = rhobar p ∧ pst p [true, true] = phibar p ∧
      pst p [true, true, true] = psibar p ∧ pst p [true, false, true] = 0) := by
  refine ⟨fun i w hw => (qst_spec h0.le h1.le i w hw).1, qst_tendsto h0.le h1.le, fun n hn κ hκ =>
    ⟨⟨_, pinf_nsite h0 h1 hκ hn⟩, fun f hf w hw => ⟨fun t ht => ?_, ?_⟩⟩, steady_formulas h0.le h1.le⟩
  · rw [hf.exact h0 h1 hκ hn ht hw]; exact pinf_tendsto h0.le h1.le (by positivity) w
  · have := (pst_spec h0.le h1.le w).1.comp (tendsto_id.const_mul_atTop hκ)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (hf.exact h0 h1 hκ hn ht hw).symm

end Majority
end Part9

#print axioms Majority.nsite_exact
#print axioms Majority.density_exact
#print axioms Majority.pinf_shield
#print axioms Majority.paper_eq20
