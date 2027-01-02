import Mathlib
open Complex

namespace JLLH

/-- z = 7/10 + 9/20 i, w = -3/10 + 3/5 i. -/
noncomputable def z : ℂ := ⟨7/10, 9/20⟩
noncomputable def w : ℂ := ⟨-3/10, 3/5⟩
noncomputable def Λ : Multiset ℂ := {1, z, starRingEnd ℂ z, w, starRingEnd ℂ w}

/-- power sums -/
noncomputable def ps (k : ℕ) : ℂ := (Λ.map (· ^ k)).sum

/-- rational recurrences for z^n and w^n -/
def zp : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n+1 => let p := zp n; (7/10 * p.1 - 9/20 * p.2, 7/10 * p.2 + 9/20 * p.1)
def wp : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n+1 => let p := wp n; (-3/10 * p.1 - 3/5 * p.2, -3/10 * p.2 + 3/5 * p.1)

lemma z_pow (n : ℕ) : z ^ n = ⟨((zp n).1 : ℝ), ((zp n).2 : ℝ)⟩ := by
  induction n with
  | zero => simp [zp]; rfl
  | succ n ih =>
    rw [pow_succ, ih]; apply Complex.ext <;> simp [zp, z] <;> push_cast <;> ring

lemma w_pow (n : ℕ) : w ^ n = ⟨((wp n).1 : ℝ), ((wp n).2 : ℝ)⟩ := by
  induction n with
  | zero => simp [wp]; rfl
  | succ n ih =>
    rw [pow_succ, ih]; apply Complex.ext <;> simp [wp, w] <;> push_cast <;> ring

def sQ (k : ℕ) : ℚ := 1 + 2 * (zp k).1 + 2 * (wp k).1

lemma ps_eq (k : ℕ) : ps k = ((sQ k : ℝ) : ℂ) := by
  simp only [ps, Λ, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton, one_pow, ← map_pow, z_pow, w_pow, sQ]
  apply Complex.ext <;> simp <;> push_cast <;> ring

/-- the (real) power sums s_k -/
noncomputable def s (k : ℕ) : ℝ := (ps k).re

lemma s_eq (k : ℕ) : s k = (sQ k : ℝ) := by simp [s, ps_eq]

lemma ps_real (k : ℕ) : ps k = (s k : ℂ) := by rw [s_eq, ps_eq]

/-- bounds from the moduli -/
lemma norm_z : ‖z‖ ≤ 5/6 := by
  have h : ‖z‖ ^ 2 ≤ (5/6) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, z]; norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h
lemma norm_w : ‖w‖ ≤ 17/25 := by
  have h : ‖w‖ ^ 2 ≤ (17/25) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, w]; norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h

lemma re_z_pow (k : ℕ) : |(z ^ k).re| ≤ (5/6) ^ k :=
  (abs_re_le_norm _).trans (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) norm_z k)
lemma re_w_pow (k : ℕ) : |(w ^ k).re| ≤ (17/25) ^ k :=
  (abs_re_le_norm _).trans (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) norm_w k)

lemma s_formula (k : ℕ) : s k = 1 + 2 * (z ^ k).re + 2 * (w ^ k).re := by
  rw [s_eq, sQ, z_pow, w_pow]; push_cast; ring

lemma s_upper (k : ℕ) : |s k| ≤ 1 + 2 * (5/6) ^ k + 2 * (17/25) ^ k := by
  rw [s_formula]
  have h1 := re_z_pow k; have h2 := re_w_pow k
  rw [abs_le] at *; constructor <;> nlinarith [pow_pos (show (0:ℝ) < 5/6 by norm_num) k,
    pow_pos (show (0:ℝ) < 17/25 by norm_num) k, abs_nonneg (z ^ k).re]

lemma s_lower (k : ℕ) : 1 - 2 * (5/6) ^ k - 2 * (17/25) ^ k ≤ s k := by
  rw [s_formula]
  have h1 := re_z_pow k; have h2 := re_w_pow k
  rw [abs_le] at h1 h2; linarith [h1.1, h2.1]


/-- finite part of JLL, checked in exact rational arithmetic -/
lemma finite_check : ∀ k < 20, ∀ m < 20, 1 ≤ k → 2 ≤ m → k * m < 20 →
    sQ k ^ m ≤ 5 ^ (m - 1) * sQ (k * m) := by decide +kernel


lemma s_big (j : ℕ) (hj : 20 ≤ j) : 9/10 ≤ s j := by
  have h1 : (5/6:ℝ) ^ j ≤ (5/6) ^ 20 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have h2 : (17/25:ℝ) ^ j ≤ (17/25) ^ 20 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have := s_lower j
  nlinarith

lemma grow (U : ℝ) (m0 : ℕ) (hm0 : 1 ≤ m0) (h0 : 0 ≤ U) (h5 : U ≤ 5)
    (h : U ^ m0 ≤ 9/10 * 5 ^ (m0 - 1)) : ∀ m, m0 ≤ m → U ^ m ≤ 9/10 * 5 ^ (m - 1) := by
  intro m hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  have e : m0 + j - 1 = (m0 - 1) + j := by omega
  rw [pow_add, e, pow_add]
  have := pow_le_pow_left₀ h0 h5 j
  calc U ^ m0 * U ^ j ≤ (9/10 * 5 ^ (m0 - 1)) * 5 ^ j :=
        mul_le_mul h this (pow_nonneg h0 _) (by positivity)
    _ = 9/10 * (5 ^ (m0 - 1) * 5 ^ j) := by ring

lemma tail_case (k0 m0 : ℕ) (hm0 : 1 ≤ m0)
    (h5 : 1 + 2 * (5/6:ℝ) ^ k0 + 2 * (17/25:ℝ) ^ k0 ≤ 5)
    (hU : (1 + 2 * (5/6:ℝ) ^ k0 + 2 * (17/25:ℝ) ^ k0) ^ m0 ≤ 9/10 * 5 ^ (m0 - 1)) :
    ∀ k, k0 ≤ k → ∀ m, m0 ≤ m → 20 ≤ k * m → s k ^ m ≤ 5 ^ (m - 1) * s (k * m) := by
  intro k hk m hm hkm
  set U := 1 + 2 * (5/6:ℝ) ^ k0 + 2 * (17/25:ℝ) ^ k0
  have hsk : |s k| ≤ U := by
    have a := pow_le_pow_of_le_one (show (0:ℝ) ≤ 5/6 by norm_num) (by norm_num) hk
    have b := pow_le_pow_of_le_one (show (0:ℝ) ≤ 17/25 by norm_num) (by norm_num) hk
    have := s_upper k; simp only [U]; linarith
  have hU0 : 0 ≤ U := (abs_nonneg _).trans hsk
  have g := grow U m0 hm0 hU0 h5 hU m hm
  have hb := s_big (k * m) hkm
  calc s k ^ m ≤ |s k| ^ m := by
        rw [← abs_pow]; exact le_abs_self _
    _ ≤ U ^ m := pow_le_pow_left₀ (abs_nonneg _) hsk m
    _ ≤ 9/10 * 5 ^ (m - 1) := g
    _ ≤ 5 ^ (m - 1) * s (k * m) := by nlinarith [pow_pos (show (0:ℝ) < 5 by norm_num) (m - 1)]

/-- (JLL) holds for the list Λ: s_k^m ≤ 5^{m-1} s_{km} for all k, m ≥ 1. -/
theorem jll (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) : s k ^ m ≤ 5 ^ (m - 1) * s (k * m) := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this; simp
  rcases Nat.lt_or_ge (k * m) 20 with hs | hs
  · have hk20 : k < 20 := by nlinarith
    have hm20 : m < 20 := by nlinarith
    have := finite_check k hk20 m hm20 hk h hs
    rw [s_eq, s_eq]; exact_mod_cast this
  · rcases Nat.lt_or_ge k 2 with h1 | h1
    · have hk1 : k = 1 := by omega
      subst hk1
      exact tail_case 1 20 (by norm_num) (by norm_num) (by norm_num) 1 le_rfl m (by omega) hs
    rcases Nat.lt_or_ge k 3 with h2 | h2
    · have : k = 2 := by omega
      subst this
      exact tail_case 2 10 (by norm_num) (by norm_num) (by norm_num) 2 le_rfl m (by omega) hs
    rcases Nat.lt_or_ge k 4 with h3 | h3
    · have : k = 3 := by omega
      subst this
      exact tail_case 3 7 (by norm_num) (by norm_num) (by norm_num) 3 le_rfl m (by omega) hs
    rcases Nat.lt_or_ge k 5 with h4 | h4
    · have : k = 4 := by omega
      subst this
      exact tail_case 4 5 (by norm_num) (by norm_num) (by norm_num) 4 le_rfl m (by omega) hs
    rcases Nat.lt_or_ge k 7 with h6 | h6
    · exact tail_case 5 4 (by norm_num) (by norm_num) (by norm_num) k h4 m
        (by by_contra hc; push_neg at hc; interval_cases k <;> omega) hs
    rcases Nat.lt_or_ge k 10 with h9 | h9
    · exact tail_case 7 3 (by norm_num) (by norm_num) (by norm_num) k h6 m
        (by by_contra hc; push_neg at hc; interval_cases k <;> omega) hs
    · exact tail_case 10 2 (by norm_num) (by norm_num) (by norm_num) k h9 m h hs


/-- ρ = 1 is in Λ and is the spectral radius. -/
theorem perron : (1:ℂ) ∈ Λ ∧ ∀ x ∈ Λ, ‖x‖ ≤ 1 := by
  refine ⟨by simp [Λ], ?_⟩
  intro x hx
  simp only [Λ, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · simp
  · linarith [norm_z]
  · rw [Complex.norm_conj]; linarith [norm_z]
  · linarith [norm_w]
  · rw [Complex.norm_conj]; linarith [norm_w]

lemma e1 : Λ.esymm 1 = 9/5 := by
  simp [Λ, Multiset.esymm, Multiset.powersetCard_one, z, w]
  apply Complex.ext <;> simp <;> norm_num


noncomputable def μ : Multiset ℂ := Λ.map (fun x => 1 - x)

lemma e2 : Λ.esymm 2 = 441/400 := by
  simp [Λ, Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one, z, w]
  apply Complex.ext <;> simp <;> norm_num

lemma e3 : Λ.esymm 3 = 517/1000 := by
  simp [Λ, Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one, z, w]
  apply Complex.ext <;> simp <;> norm_num

lemma f2 : μ.esymm 2 = 1561/400 := by
  simp [μ, Λ, Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one, z, w]
  apply Complex.ext <;> simp <;> norm_num

lemma f3 : μ.esymm 3 = 3981/2000 := by
  simp [μ, Λ, Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one, z, w]
  apply Complex.ext <;> simp <;> norm_num

lemma f4 : μ.esymm 4 = 4797/8000 := by
  simp [μ, Λ, Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one, z, w]
  apply Complex.ext <;> simp <;> norm_num


/-- The (JLL) condition for a list of n complex numbers. -/
def JLL (L : Multiset ℂ) (n : ℕ) : Prop :=
  ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
    ((L.map (· ^ k)).sum.re) ^ m ≤ (n:ℝ) ^ (m - 1) * (L.map (· ^ (k * m))).sum.re

/-- The (TAAMP) conditions on the first three coefficients of ∏ (x - λ),
  x^n + k₁x^{n-1} + k₂x^{n-2} + k₃x^{n-3} + ⋯, with kᵢ = (-1)^i eᵢ. -/
def TAAMP (L : Multiset ℂ) (n : ℕ) : Prop :=
  let k1 : ℝ := -(L.esymm 1).re
  let k2 : ℝ := (L.esymm 2).re
  let k3 : ℝ := -(L.esymm 3).re
  let N : ℝ := n
  k1 ≤ 0 ∧ k2 ≤ (N - 1) / (2 * N) * k1 ^ 2 ∧
  k3 ≤ (if (N - 1) * (N - 4) / (2 * (N - 2) ^ 2) * k1 ^ 2 < k2 then
          (N - 2) / N * (k1 * k2 + (N - 1) / (3 * N) *
            ((k1 ^ 2 - 2 * N * k2 / (N - 1)) ^ ((3:ℝ)/2) - k1 ^ 3))
        else k1 * k2 - (N - 1) * (N - 3) / (3 * (N - 2) ^ 2) * k1 ^ 3)

/-- Holtz's condition (H): the Newton inequalities for ρ - Λ. -/
def HoltzH (L : Multiset ℂ) (ρ : ℂ) (n : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n - 1 →
    (((L.map (fun x => ρ - x)).esymm k).re / (n.choose k)) ^ 2 ≥
      (((L.map (fun x => ρ - x)).esymm (k - 1)).re / (n.choose (k - 1))) *
      (((L.map (fun x => ρ - x)).esymm (k + 1)).re / (n.choose (k + 1)))

theorem jll_holds : JLL Λ 5 := by
  intro k m hk hm
  have := jll k m hk hm
  simpa [s, ps] using this

theorem taamp_holds : TAAMP Λ 5 := by
  simp only [TAAMP, e1, e2, e3]
  norm_num
  have h := Real.rpow_nonneg (show (0:ℝ) ≤ 387/800 by norm_num) ((3:ℝ)/2)
  norm_num at h ⊢
  nlinarith [h]

theorem holtz_fails : ¬ HoltzH Λ 1 5 := by
  intro h
  have := h 3 (by norm_num) (by norm_num)
  have f2' : (Λ.map (fun x => 1 - x)).esymm 2 = 1561/400 := f2
  have f3' : (Λ.map (fun x => 1 - x)).esymm 3 = 3981/2000 := f3
  have f4' : (Λ.map (fun x => 1 - x)).esymm 4 = 4797/8000 := f4
  simp only [show (3:ℕ) - 1 = 2 by rfl, show (3:ℕ) + 1 = 4 by rfl, f2', f3', f4'] at this
  norm_num [Nat.choose] at this

/-- every power sum is positive, so all trace conditions hold -/
lemma finite_pos : ∀ k < 20, 0 < sQ k := by decide +kernel

theorem s_pos (k : ℕ) : 0 < s k := by
  rcases Nat.lt_or_ge k 20 with h | h
  · rw [s_eq]; exact_mod_cast finite_pos k h
  · linarith [s_big k h]

/-- Counterexample to the conjecture in Johnson–Marijuán–Paparella–Pisonero, "The NIEP"
  (2018): (JLL) and (TAAMP) hold for Λ = {1, z, z̄, w, w̄}, whose Perron element is 1,
  but Holtz's necessary condition (H) fails. -/
theorem conjecture_false :
    ((1:ℂ) ∈ Λ ∧ ∀ x ∈ Λ, ‖x‖ ≤ 1) ∧ Λ.card = 5 ∧ (∀ k, 0 < (Λ.map (· ^ k)).sum.re) ∧
      JLL Λ 5 ∧ TAAMP Λ 5 ∧ ¬ HoltzH Λ 1 5 :=
  ⟨perron, by simp [Λ], fun k => by simpa [s, ps] using s_pos k, jll_holds, taamp_holds, holtz_fails⟩

end JLLH
#print axioms JLLH.conjecture_false
