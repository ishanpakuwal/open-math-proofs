import Mathlib

open Set

namespace Havel22

/-- The cubic along the line, multiplied by `a^2`. -/
def G (a b c K T : ℝ) : ℝ := T * (-c + (b - a) * T) * (c - b * T) - a ^ 2 * K

/-- The discriminant of a cubic `A T^3 + B T^2 + C T + D`. -/
def disc3 (A B C D : ℝ) : ℝ :=
  B^2*C^2 - 4*A*C^3 - 4*B^3*D - 27*A^2*D^2 + 18*A*B*C*D

def cA (a b : ℝ) : ℝ := -b * (b - a)
def cB (a b c : ℝ) : ℝ := c * (2 * b - a)
def cC (c : ℝ) : ℝ := -c ^ 2
def cD (a K : ℝ) : ℝ := -a ^ 2 * K

/-- The discriminant of `G` as a cubic in `T`. -/
def discG (a b c K : ℝ) : ℝ := disc3 (cA a b) (cB a b c) (cC c) (cD a K)

lemma G_expand (a b c K T : ℝ) :
    G a b c K T = cA a b * T^3 + cB a b c * T^2 + cC c * T + cD a K := by
  unfold G cA cB cC cD; ring

lemma prod3_lt {x1 x2 y1 y2 z1 z2 : ℝ} (hx1 : 0 < x1) (hy1 : 0 < y1) (hz1 : 0 < z1)
    (hx : x1 < x2) (hy : y1 ≤ y2) (hz : z1 ≤ z2) : x1 * y1 * z1 < x2 * y2 * z2 := by
  have h1 : x1 * y1 * z1 < x2 * y1 * z1 := by
    have := mul_pos hy1 hz1
    nlinarith
  have h2 : x2 * y1 * z1 ≤ x2 * y2 * z2 := by
    have hx2 : 0 < x2 := lt_trans hx1 hx
    have : y1 * z1 ≤ y2 * z2 := mul_le_mul hy hz hz1.le (le_trans hy1.le hy)
    nlinarith
  linarith

section core
variable {a b c K : ℝ}

/-- Membership in the open interval `(c/b, 0)`. -/
def inI (b c T : ℝ) : Prop := c / b < T ∧ T < 0

/-- Roots outside the interval lie on a branch where the product is strictly monotone,
so there is at most one of them. -/
lemma outside_unique (ha : a < 0) (hb : b < 0) (hc : 0 < c) (hK : 0 < K)
    {T1 T2 : ℝ} (h1 : G a b c K T1 = 0) (h2 : G a b c K T2 = 0)
    (o1 : ¬ inI b c T1) (o2 : ¬ inI b c T2) : T1 = T2 := by
  unfold G at h1 h2
  unfold inI at o1 o2
  have haK : 0 < a ^ 2 * K := mul_pos (by nlinarith) hK
  -- classification of an outside root
  have key : ∀ T, T * (-c + (b - a) * T) * (c - b * T) - a ^ 2 * K = 0 → ¬ (c / b < T ∧ T < 0) →
      (0 < T ∧ 0 < -c + (b - a) * T ∧ 0 < c - b * T) ∨
      (T < 0 ∧ 0 < -c + (b - a) * T ∧ c - b * T < 0) := by
    intro T hT hn
    have hprod : 0 < T * (-c + (b - a) * T) * (c - b * T) := by linarith
    rcases lt_trichotomy T 0 with hT0 | hT0 | hT0
    · -- T < 0, so T ≤ c / b
      have hle : T ≤ c / b := by
        by_contra h; exact hn ⟨lt_of_not_ge h, hT0⟩
      have hq : c - b * T ≤ 0 := by
        have : c ≤ b * T := by
          have := (le_div_iff_of_neg hb).mp hle
          linarith
        linarith
      rcases hq.lt_or_eq with hq | hq
      · right
        refine ⟨hT0, ?_, hq⟩
        by_contra hp
        push_neg at hp
        have : T * (-c + (b - a) * T) * (c - b * T) ≤ 0 := by
          have : 0 ≤ T * (-c + (b - a) * T) := mul_nonneg_of_nonpos_of_nonpos hT0.le hp
          nlinarith
        linarith
      · rw [hq] at hprod; simp at hprod
    · subst hT0; simp at hprod
    · have hq : 0 < c - b * T := by nlinarith
      left
      refine ⟨hT0, ?_, hq⟩
      by_contra hp
      push_neg at hp
      have : T * (-c + (b - a) * T) * (c - b * T) ≤ 0 := by
        have : T * (-c + (b - a) * T) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT0.le hp
        nlinarith
      linarith
  have k1 := key T1 h1 o1
  have k2 := key T2 h2 o2
  have e : T1 * (-c + (b - a) * T1) * (c - b * T1) = T2 * (-c + (b - a) * T2) * (c - b * T2) := by
    linarith
  rcases k1 with ⟨p1, q1, r1⟩ | ⟨p1, q1, r1⟩ <;> rcases k2 with ⟨p2, q2, r2⟩ | ⟨p2, q2, r2⟩
  · -- both on the increasing branch (forces b > a)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hba : 0 ≤ b - a := by
        by_contra h; push_neg at h; nlinarith
      have := prod3_lt (y2 := -c + (b - a) * T2) (z2 := c - b * T2) p1 q1 r1 hlt
        (by have := mul_le_mul_of_nonneg_left hlt.le hba; linarith)
        (by have := mul_le_mul_of_nonneg_left hlt.le (show (0:ℝ) ≤ -b by linarith); linarith)
      linarith
    · have hba : 0 ≤ b - a := by
        by_contra h; push_neg at h; nlinarith
      have := prod3_lt (y2 := -c + (b - a) * T1) (z2 := c - b * T1) p2 q2 r2 hlt
        (by have := mul_le_mul_of_nonneg_left hlt.le hba; linarith)
        (by have := mul_le_mul_of_nonneg_left hlt.le (show (0:ℝ) ≤ -b by linarith); linarith)
      linarith
  · exfalso
    -- T1 > 0 with positive middle factor needs b - a > 0, T2 < 0 with positive middle needs b - a < 0
    nlinarith
  · exfalso; nlinarith
  · by_contra hne
    have e' : (-T1) * (-c + (b - a) * T1) * (-(c - b * T1)) =
        (-T2) * (-c + (b - a) * T2) * (-(c - b * T2)) := by linarith
    have hab : b - a ≤ 0 := by
      by_contra h; push_neg at h; nlinarith
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := prod3_lt (x1 := -T2) (x2 := -T1) (y1 := -c + (b - a) * T2) (y2 := -c + (b - a) * T1)
        (z1 := -(c - b * T2)) (z2 := -(c - b * T1)) (by linarith) q2 (by linarith) (by linarith)
        (by nlinarith) (by nlinarith)
      linarith
    · have := prod3_lt (x1 := -T1) (x2 := -T2) (y1 := -c + (b - a) * T1) (y2 := -c + (b - a) * T2)
        (z1 := -(c - b * T1)) (z2 := -(c - b * T2)) (by linarith) q1 (by linarith) (by linarith)
        (by nlinarith) (by nlinarith)
      linarith

lemma G_cont (a b c K : ℝ) : Continuous (G a b c K) := by
  unfold G; fun_prop

/-- There is always a root outside the interval. -/
lemma outside_exists (ha : a < 0) (hb : b < 0) (hab : a ≠ b) (hc : 0 < c) (hK : 0 < K) :
    ∃ r, G a b c K r = 0 ∧ ¬ inI b c r := by
  have haK : 0 < a ^ 2 * K := mul_pos (by nlinarith) hK
  rcases lt_or_gt_of_ne hab with h | h
  · -- a < b : increasing branch to the right
    have hba : 0 < b - a := by linarith
    set T0 := c / (b - a) with hT0
    have hT0pos : 0 < T0 := div_pos hc hba
    have hp0 : -c + (b - a) * T0 = 0 := by rw [hT0]; field_simp; ring
    set M := a ^ 2 * K / ((b - a) * (-b)) with hM
    have hMpos : 0 < M := by apply div_pos haK; nlinarith
    set T1 := T0 + 1 + M
    have hG0 : G a b c K T0 < 0 := by unfold G; rw [hp0]; simp; linarith
    have hG1 : 0 < G a b c K T1 := by
      unfold G
      have hp : -c + (b - a) * T1 = (b - a) * (1 + M) := by
        have : -c + (b - a) * T1 = (-c + (b - a) * T0) + (b - a) * (1 + M) := by ring
        rw [this, hp0]; ring
      have hT1 : 1 ≤ T1 := by simp only [T1]; linarith
      have hq : -b ≤ c - b * T1 := by nlinarith
      have hMe : (b - a) * M * (-b) = a ^ 2 * K := by
        rw [hM]; field_simp [hb.ne]
      rw [hp]
      have h1 : (b - a) * (1 + M) * (-b) ≤ T1 * ((b - a) * (1 + M)) * (c - b * T1) := by
        have hpos : 0 < (b - a) * (1 + M) := by positivity
        have : (b - a) * (1 + M) * (-b) ≤ (b - a) * (1 + M) * (c - b * T1) :=
          mul_le_mul_of_nonneg_left hq hpos.le
        have h2 : (b - a) * (1 + M) * (c - b * T1) ≤ T1 * ((b - a) * (1 + M) * (c - b * T1)) := by
          have : 0 ≤ (b - a) * (1 + M) * (c - b * T1) := by nlinarith
          nlinarith
        nlinarith
      nlinarith
    have hle : T0 ≤ T1 := by simp only [T1]; linarith
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hle (G_cont a b c K).continuousOn
      ⟨hG0.le, hG1.le⟩
    refine ⟨r, hr0, ?_⟩
    rintro ⟨_, h2⟩
    linarith [hr.1]
  · -- b < a : decreasing branch to the left
    have hab' : 0 < a - b := by linarith
    set T0 := c / (b - a) with hT0
    have hT0neg : T0 < 0 := div_neg_of_pos_of_neg hc (by linarith)
    have hp0 : -c + (b - a) * T0 = 0 := by
      rw [hT0]; field_simp; ring
    have hq0 : c - b * T0 < 0 := by
      have : (c - b * T0) * (b - a) = -c * a + 0 := by
        have : (c - b * T0) * (b - a) = c * (b - a) - b * ((b - a) * T0) := by ring
        rw [this]
        have : (b - a) * T0 = c := by linarith
        rw [this]; ring
      have : 0 < (c - b * T0) * (b - a) := by rw [this]; nlinarith
      nlinarith
    set M := a ^ 2 * K / ((a - b) * (-b)) with hM
    have hMpos : 0 < M := by apply div_pos haK; nlinarith
    set T1 := T0 - 1 - M
    have hG0 : G a b c K T0 < 0 := by unfold G; rw [hp0]; simp; linarith
    have hG1 : 0 < G a b c K T1 := by
      unfold G
      have hp : -c + (b - a) * T1 = (a - b) * (1 + M) := by
        have : -c + (b - a) * T1 = (-c + (b - a) * T0) + (a - b) * (1 + M) := by ring
        rw [this, hp0]; ring
      have hT1 : T1 ≤ -1 := by simp only [T1]; linarith
      have hq : -b ≤ -(c - b * T1) := by
        have : -(c - b * T1) = -(c - b * T0) + (-b) * (1 + M) := by simp only [T1]; ring
        rw [this]; nlinarith
      have hMe : (a - b) * M * (-b) = a ^ 2 * K := by
        rw [hM]; field_simp [hb.ne]
      rw [hp]
      have hpos : 0 < (a - b) * (1 + M) := by positivity
      have h1 : (a - b) * (1 + M) * (-b) ≤ (-T1) * ((a - b) * (1 + M)) * (-(c - b * T1)) := by
        have : (a - b) * (1 + M) * (-b) ≤ (a - b) * (1 + M) * (-(c - b * T1)) :=
          mul_le_mul_of_nonneg_left hq hpos.le
        have h2 : (a - b) * (1 + M) * (-(c - b * T1)) ≤ (-T1) * ((a - b) * (1 + M) * (-(c - b * T1))) := by
          have : 0 ≤ (a - b) * (1 + M) * (-(c - b * T1)) := by nlinarith
          nlinarith
        nlinarith
      have : T1 * ((a - b) * (1 + M)) * (c - b * T1) = (-T1) * ((a - b) * (1 + M)) * (-(c - b * T1)) := by ring
      nlinarith
    have hle : T1 ≤ T0 := by simp only [T1]; linarith
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hle (G_cont a b c K).continuousOn
      ⟨hG0.le, hG1.le⟩
    refine ⟨r, hr0, ?_⟩
    rintro ⟨h1, _⟩
    -- r ≤ T0 < c / b
    have : T0 < c / b := by
      have hba0 : b - a ≠ 0 := by linarith
      have e : c / b - c / (b - a) = (-a * c) / (b * (b - a)) := by
        field_simp [hb.ne, hba0]; ring
      have : 0 < (-a * c) / (b * (b - a)) := div_pos (by nlinarith) (by nlinarith)
      rw [hT0]; linarith
    linarith [hr.2]

/-- Factorisation through a root. -/
lemma G_factor {r : ℝ} (hr : G a b c K r = 0) (T : ℝ) :
    G a b c K T = (T - r) * (cA a b * (T * T) + (cB a b c + cA a b * r) * T +
      (cC c + cB a b c * r + cA a b * r ^ 2)) := by
  rw [G_expand] at hr ⊢
  have : cD a K = -(cA a b * r^3 + cB a b c * r^2 + cC c * r) := by linarith
  rw [this]; ring

lemma disc_factor {r : ℝ} (hr : G a b c K r = 0) :
    discG a b c K = discrim (cA a b) (cB a b c + cA a b * r) (cC c + cB a b c * r + cA a b * r ^ 2) *
      (3 * cA a b * r^2 + 2 * cB a b c * r + cC c) ^ 2 := by
  rw [G_expand] at hr
  have : cD a K = -(cA a b * r^3 + cB a b c * r^2 + cC c * r) := by linarith
  unfold discG disc3 discrim
  rw [this]; ring

/-- The core count. -/
theorem core (ha : a < 0) (hb : b < 0) (hab : a ≠ b) (hc : 0 < c) (hK : 0 < K) :
    (0 < discG a b c K → ∃ s1 s2, s1 ≠ s2 ∧ {T | G a b c K T = 0 ∧ inI b c T} = {s1, s2}) ∧
    (discG a b c K < 0 → {T | G a b c K T = 0 ∧ inI b c T} = ∅) := by
  obtain ⟨r, hr, hro⟩ := outside_exists ha hb hab hc hK
  have hA : cA a b ≠ 0 := by
    unfold cA; have : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    exact mul_ne_zero (neg_ne_zero.mpr hb.ne) this
  set qa := cA a b
  set qb := cB a b c + cA a b * r
  set qc := cC c + cB a b c * r + cA a b * r ^ 2
  have hdisc := disc_factor (K := K) hr
  have hfac := G_factor hr
  constructor
  · intro hpos
    rw [hdisc] at hpos
    have hdq : 0 < discrim qa qb qc := by
      by_contra h; push_neg at h
      have : discrim qa qb qc * (3 * cA a b * r^2 + 2 * cB a b c * r + cC c) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
      linarith
    have hqr : qa * (r * r) + qb * r + qc ≠ 0 := by
      intro h0
      have : 3 * cA a b * r^2 + 2 * cB a b c * r + cC c = qa * (r * r) + qb * r + qc := by
        simp only [qa, qb, qc]; ring
      rw [this, h0] at hpos; simp at hpos
    set sq := Real.sqrt (discrim qa qb qc)
    have hsq : discrim qa qb qc = sq * sq := (Real.mul_self_sqrt hdq.le).symm
    have hsqpos : 0 < sq := Real.sqrt_pos.mpr hdq
    have hroots := quadratic_eq_zero_iff hA hsq
    set s1 := (-qb + sq) / (2 * qa)
    set s2 := (-qb - sq) / (2 * qa)
    have hs12 : s1 ≠ s2 := by
      intro h
      have h2a : 2 * qa ≠ 0 := mul_ne_zero two_ne_zero hA
      have : -qb + sq = -qb - sq := by
        have := congrArg (· * (2 * qa)) h
        simpa [s1, s2, div_mul_cancel₀ _ h2a] using this
      linarith
    have hq1 : qa * (s1 * s1) + qb * s1 + qc = 0 := (hroots s1).mpr (Or.inl rfl)
    have hq2 : qa * (s2 * s2) + qb * s2 + qc = 0 := (hroots s2).mpr (Or.inr rfl)
    have hG1 : G a b c K s1 = 0 := by rw [hfac, show qa * (s1 * s1) + qb * s1 + qc = 0 from hq1, mul_zero]
    have hG2 : G a b c K s2 = 0 := by rw [hfac, show qa * (s2 * s2) + qb * s2 + qc = 0 from hq2, mul_zero]
    have hne1 : s1 ≠ r := by intro h; rw [h] at hq1; exact hqr hq1
    have hne2 : s2 ≠ r := by intro h; rw [h] at hq2; exact hqr hq2
    have hin1 : inI b c s1 := by
      by_contra h; exact hne1 (outside_unique ha hb hc hK hG1 hr h hro)
    have hin2 : inI b c s2 := by
      by_contra h; exact hne2 (outside_unique ha hb hc hK hG2 hr h hro)
    refine ⟨s1, s2, hs12, ?_⟩
    ext T
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hT, hTI⟩
      have hTr : T ≠ r := by rintro rfl; exact hro hTI
      rw [hfac] at hT
      have : qa * (T * T) + qb * T + qc = 0 := by
        rcases mul_eq_zero.mp hT with h | h
        · exact absurd (sub_eq_zero.mp h) hTr
        · simpa [qa, qb, qc] using h
      exact (hroots T).mp this
    · rintro (rfl | rfl)
      · exact ⟨hG1, hin1⟩
      · exact ⟨hG2, hin2⟩
  · intro hneg
    rw [hdisc] at hneg
    have hdq : discrim qa qb qc < 0 := by
      by_contra h; push_neg at h
      have := mul_nonneg h (sq_nonneg (3 * cA a b * r^2 + 2 * cB a b c * r + cC c))
      linarith
    ext T
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hT hTI
    have hTr : T ≠ r := by rintro rfl; exact hro hTI
    rw [hfac] at hT
    have : qa * (T * T) + qb * T + qc = 0 := by
      rcases mul_eq_zero.mp hT with h | h
      · exact absurd (sub_eq_zero.mp h) hTr
      · simpa [qa, qb, qc] using h
    have := discrim_eq_sq_of_quadratic_eq_zero this
    nlinarith [sq_nonneg (2 * qa * T + qb)]

end core


section havel

/-- Havel's linear factor `Ω₀(u,v,w)` (Part IV, eq. omegauvw). -/
def Om0 (β γ δ u v w : ℝ) : ℝ := γ*δ*u + β*δ*v + β*γ*w
/-- Havel's `Σ(u,v,w)` (Part IV, eq. sigmauvw). -/
def Sig (α β γ δ u v w : ℝ) : ℝ :=
  2*(α*β+γ*δ)*γ*δ*u + 2*(α*γ+β*δ)*β*δ*v + 2*(α*δ+β*γ)*β*γ*w

/-- Positive solutions `(u,v,w)` of Havel's system (eqns4uvw). -/
def Sol (α β γ δ ς : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ Om0 β γ δ p.1 p.2.1 p.2.2 = 0 ∧
       Sig α β γ δ p.1 p.2.1 p.2.2 = α*β*γ*δ*ς ∧ p.1*p.2.1*p.2.2 = ς*α^2/2}

def Vd (α β γ δ : ℝ) : ℝ := (α-β)*(α-γ)*(α-δ)*(β-γ)*(β-δ)*(γ-δ)
def mm (α β γ δ : ℝ) : ℝ :=
  8*(α*β*γ*δ)*((α*β-2*α*δ+α*γ+β*δ-2*β*γ+δ*γ)*(α*β+α*δ-2*α*γ-2*β*δ+β*γ+δ*γ)*
    (2*α*β-α*δ-α*γ-β*δ-β*γ+2*δ*γ))
def kk (α β γ δ : ℝ) : ℝ := 432 * Vd α β γ δ ^ 2

/-- The quadratic whose sign decides the count: Havel's discriminant is a positive
multiple of `ς^2 * Nq (ς^2)`. -/
def Nq (α β γ δ x : ℝ) : ℝ := (α*β*γ*δ)^2*x^2 - mm α β γ δ * x - kk α β γ δ

/-- `ρ₊`, the positive root of `Nq`. -/
noncomputable def rhoPlus (α β γ δ : ℝ) : ℝ :=
  (mm α β γ δ + Real.sqrt (mm α β γ δ ^ 2 + 4*(α*β*γ*δ)^2 * kk α β γ δ)) / (2*(α*β*γ*δ)^2)

/-- Havel's condition `|α|+|β|+|γ|+|δ| > |α+β+γ+δ|` (not all of the same sign). -/
def NotSame (α β γ δ : ℝ) : Prop := |α+β+γ+δ| < |α|+|β|+|γ|+|δ|

lemma discG_eq (α β γ δ ς : ℝ) :
    discG ((α-δ)*(γ-β)) ((α-γ)*(δ-β)) (α*β*γ*δ*ς/2) ((α*β*γ*δ)^2*ς/2) =
      (α*β*γ*δ)^4*ς^2*(α-δ)^2*(β-γ)^2/64 * Nq α β γ δ (ς^2) := by
  unfold discG disc3 cA cB cC cD Nq mm kk Vd; ring

lemma signs_of (α β γ δ : ℝ) (hP : 0 < α*β*γ*δ) (hgd : 0 < γ*δ) (hns : NotSame α β γ δ) :
    (0 < α ∧ 0 < β ∧ γ < 0 ∧ δ < 0) ∨ (α < 0 ∧ β < 0 ∧ 0 < γ ∧ 0 < δ) := by
  have hab : 0 < α*β := by
    by_contra h; push_neg at h
    have : α*β*γ*δ = (α*β)*(γ*δ) := by ring
    nlinarith
  unfold NotSame at hns
  rcases lt_or_gt_of_ne (show α ≠ 0 by rintro rfl; simp at hab) with ha | ha <;>
  rcases lt_or_gt_of_ne (show γ ≠ 0 by rintro rfl; simp at hgd) with hg | hg
  · exfalso
    have hb : β < 0 := by nlinarith
    have hd : δ < 0 := by nlinarith
    rw [abs_of_neg ha, abs_of_neg hb, abs_of_neg hg, abs_of_neg hd,
      abs_of_neg (by linarith : α+β+γ+δ < 0)] at hns
    linarith
  · right; exact ⟨ha, by nlinarith, hg, by nlinarith⟩
  · left; exact ⟨ha, by nlinarith, hg, by nlinarith⟩
  · exfalso
    have hb : 0 < β := by nlinarith
    have hd : 0 < δ := by nlinarith
    rw [abs_of_pos ha, abs_of_pos hb, abs_of_pos hg, abs_of_pos hd,
      abs_of_pos (by linarith : 0 < α+β+γ+δ)] at hns
    linarith

lemma hS_lemma (α β γ δ ς u v w : ℝ) (h0 : Om0 β γ δ u v w = 0)
    (hs : Sig α β γ δ u v w = α*β*γ*δ*ς) :
    ((α-δ)*(γ-β))*(β*δ*v) + ((α-γ)*(δ-β))*(β*γ*w) = α*β*γ*δ*ς/2 := by
  unfold Om0 Sig at *
  linear_combination (1/2:ℝ)*hs - (α*β+γ*δ)*h0

/-- The case `γδ > 0` (then `u` is the coordinate that is positive on the bounded branch). -/
theorem caseX (α β γ δ ς : ℝ) (hP : 0 < α*β*γ*δ) (hgd : 0 < γ*δ) (hns : NotSame α β γ δ)
    (hV : Vd α β γ δ ≠ 0) (hς : 0 < ς) :
    (0 < Nq α β γ δ (ς^2) → (Sol α β γ δ ς).ncard = 2) ∧
    (Nq α β γ δ (ς^2) < 0 → Sol α β γ δ ς = ∅) := by
  have hsg := signs_of α β γ δ hP hgd hns
  set a := (α-δ)*(γ-β) with ha_def
  set b := (α-γ)*(δ-β) with hb_def
  set c := α*β*γ*δ*ς/2 with hc_def
  set K := (α*β*γ*δ)^2*ς/2 with hK_def
  have ha : a < 0 := by
    rcases hsg with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hb : b < 0 := by
    rcases hsg with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hab : a ≠ b := by
    intro h
    have : a - b = (α-β)*(γ-δ) := by rw [ha_def, hb_def]; ring
    have h0 : (α-β)*(γ-δ) = 0 := by rw [← this, h, sub_self]
    apply hV; unfold Vd
    rcases mul_eq_zero.mp h0 with h | h
    · have : α - β = 0 := h; rw [this]; ring
    · have : γ - δ = 0 := h; rw [this]; ring
  have hc : 0 < c := by positivity
  have hK : 0 < K := by positivity
  have hbd : β*δ < 0 := by rcases hsg with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ <;> nlinarith
  have hbg : β*γ < 0 := by rcases hsg with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ <;> nlinarith
  have hb0 : b ≠ 0 := hb.ne
  have ha0 : a ≠ 0 := ha.ne
  have hα0 : α ≠ 0 := by rintro rfl; simp at hP
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hP
  have hγ0 : γ ≠ 0 := by rintro rfl; simp at hP
  have hδ0 : δ ≠ 0 := by rintro rfl; simp at hP
  -- the parametrisation of solutions by T = βγ w
  let f : ℝ → ℝ × ℝ × ℝ := fun T =>
    ((-((c - b*T)/a) - T)/(γ*δ), ((c - b*T)/a)/(β*δ), T/(β*γ))
  have hf_inj : Function.Injective f := by
    intro T1 T2 h
    have := congrArg (fun p => p.2.2) h
    simp only [f] at this
    exact (div_left_inj' hbg.ne).mp this
  have hSol : Sol α β γ δ ς = f '' {T | G a b c K T = 0 ∧ inI b c T} := by
    ext ⟨u, v, w⟩
    simp only [Sol, mem_ofPred_eq, mem_image, f, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, hw, h0, hs, hp⟩
      refine ⟨β*γ*w, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · -- the cubic
        have hS : a*(β*δ*v) + b*(β*γ*w) = c := hS_lemma α β γ δ ς u v w h0 hs
        have hR : γ*δ*u = -(β*δ*v) - β*γ*w := by unfold Om0 at h0; linarith
        unfold G
        have e1 : -c + (b-a)*(β*γ*w) = a*(γ*δ*u) := by rw [hR]; linear_combination hS
        have e2 : c - b*(β*γ*w) = a*(β*δ*v) := by linear_combination -hS
        rw [e1, e2, hK_def]
        have : (γ*δ*u)*(β*δ*v)*(β*γ*w) = (β*γ*δ)^2*(u*v*w) := by ring
        linear_combination a^2*(β*γ*δ)^2*hp
      · -- c/b < T
        have hS : a*(β*δ*v) + b*(β*γ*w) = c := hS_lemma α β γ δ ς u v w h0 hs
        rw [div_lt_iff_of_neg hb]
        have : a*(β*δ*v) > 0 := mul_pos_of_neg_of_neg ha (by nlinarith)
        linarith
      · nlinarith
      · have hS : a*(β*δ*v) + b*(β*γ*w) = c := by
          unfold Om0 Sig at *
          rw [ha_def, hb_def, hc_def]
          linear_combination (1/2:ℝ)*hs - (α*β+γ*δ)*h0
        have : (c - b*(β*γ*w))/a = β*δ*v := by
          rw [div_eq_iff ha0]; linarith
        rw [this]
        have hR : γ*δ*u = -(β*δ*v) - β*γ*w := by unfold Om0 at h0; linarith
        rw [div_eq_iff hgd.ne']; linarith
      · have hS : a*(β*δ*v) + b*(β*γ*w) = c := by
          unfold Om0 Sig at *
          rw [ha_def, hb_def, hc_def]
          linear_combination (1/2:ℝ)*hs - (α*β+γ*δ)*h0
        have : (c - b*(β*γ*w))/a = β*δ*v := by
          rw [div_eq_iff ha0]; linarith
        rw [this]; field_simp [hβ0, hδ0]
      · field_simp [hβ0, hγ0]
    · rintro ⟨T, ⟨hG, hI1, hI2⟩, hu, hv, hw⟩
      subst hu hv hw
      set S := (c - b*T)/a with hS_def
      have hSa : a*S = c - b*T := by rw [hS_def]; field_simp
      have hSneg : S < 0 := by
        have : c - b*T > 0 := by
          have := (div_lt_iff_of_neg hb).mp hI1; linarith
        rw [hS_def]; exact div_neg_of_pos_of_neg this ha
      clear_value S
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply div_pos (by linarith) hgd
      · exact div_pos_of_neg_of_neg hSneg hbd
      · exact div_pos_of_neg_of_neg hI2 hbg
      · unfold Om0; field_simp [hβ0, hγ0, hδ0]; ring
      · unfold Sig
        have e : 2*(α*β+γ*δ)*γ*δ*((-S - T)/(γ*δ)) + 2*(α*γ+β*δ)*β*δ*(S/(β*δ))
            + 2*(α*δ+β*γ)*β*γ*(T/(β*γ)) = 2*(a*S + b*T) := by
          field_simp [hβ0, hγ0, hδ0]; rw [ha_def, hb_def]; ring
        rw [e]; linear_combination 2*hSa
      · unfold G at hG
        have eR : -c + (b-a)*T = a*(-S - T) := by linear_combination hSa
        rw [eR, ← hSa] at hG
        have hP0 : α*β*γ*δ ≠ 0 := hP.ne'
        have hK' : (-S - T)*S*T = K := by
          have : a^2*((-S-T)*S*T - K) = 0 := by linear_combination hG
          have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 ha0)
          linarith
        have : (-S - T)/(γ*δ) * (S/(β*δ)) * (T/(β*γ)) = ((-S-T)*S*T)/((β*γ*δ)^2) := by
          field_simp [hβ0, hγ0, hδ0]
        rw [this, hK', hK_def]
        have hbgd : (β*γ*δ) ≠ 0 := by
          intro h; apply hP0; linear_combination α*h
        field_simp [hbgd]
  have hdisc := discG_eq α β γ δ ς
  have hfac : 0 < (α*β*γ*δ)^4*ς^2*(α-δ)^2*(β-γ)^2/64 := by
    have h1 : α - δ ≠ 0 := by
      rcases hsg with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ <;> intro h <;> linarith
    have h2 : β - γ ≠ 0 := by
      rcases hsg with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ <;> intro h <;> linarith
    positivity
  obtain ⟨core1, core2⟩ := core (K := K) ha hb hab hc hK
  constructor
  · intro hN
    obtain ⟨s1, s2, hne, hset⟩ := core1 (by rw [hdisc]; positivity)
    rw [hSol, ncard_image_of_injective _ hf_inj, hset, ncard_pair hne]
  · intro hN
    have : discG a b c K < 0 := by rw [hdisc]; exact mul_neg_of_pos_of_neg hfac hN
    rw [hSol, core2 this, image_empty]




lemma Sol_swap_bg (α β γ δ ς : ℝ) :
    Sol α γ β δ ς = (fun p : ℝ × ℝ × ℝ => (p.2.1, p.1, p.2.2)) '' Sol α β γ δ ς := by
  ext ⟨u, v, w⟩
  simp only [Sol, Om0, Sig, mem_ofPred_eq, mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨v, u, w, ⟨h2, h1, h3, by linear_combination h4, by linear_combination h5,
      by linear_combination h6⟩, rfl, rfl, rfl⟩
  · rintro ⟨u', v', w', ⟨h1, h2, h3, h4, h5, h6⟩, rfl, rfl, rfl⟩
    exact ⟨h2, h1, h3, by linear_combination h4, by linear_combination h5,
      by linear_combination h6⟩

lemma Sol_swap_bd (α β γ δ ς : ℝ) :
    Sol α δ γ β ς = (fun p : ℝ × ℝ × ℝ => (p.2.2, p.2.1, p.1)) '' Sol α β γ δ ς := by
  ext ⟨u, v, w⟩
  simp only [Sol, Om0, Sig, mem_ofPred_eq, mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨w, v, u, ⟨h3, h2, h1, by linear_combination h4, by linear_combination h5,
      by linear_combination h6⟩, rfl, rfl, rfl⟩
  · rintro ⟨u', v', w', ⟨h1, h2, h3, h4, h5, h6⟩, rfl, rfl, rfl⟩
    exact ⟨h3, h2, h1, by linear_combination h4, by linear_combination h5,
      by linear_combination h6⟩

lemma Nq_swap_bg (α β γ δ x : ℝ) : Nq α γ β δ x = Nq α β γ δ x := by
  unfold Nq mm kk Vd; ring
lemma Nq_swap_bd (α β γ δ x : ℝ) : Nq α δ γ β x = Nq α β γ δ x := by
  unfold Nq mm kk Vd; ring
lemma Vd_swap_bg (α β γ δ : ℝ) : Vd α γ β δ = -Vd α β γ δ := by unfold Vd; ring
lemma Vd_swap_bd (α β γ δ : ℝ) : Vd α δ γ β = -Vd α β γ δ := by unfold Vd; ring
lemma NotSame_swap_bg (α β γ δ : ℝ) : NotSame α γ β δ ↔ NotSame α β γ δ := by
  unfold NotSame; rw [show α+γ+β+δ = α+β+γ+δ by ring]; constructor <;> intro h <;> linarith
lemma NotSame_swap_bd (α β γ δ : ℝ) : NotSame α δ γ β ↔ NotSame α β γ δ := by
  unfold NotSame; rw [show α+δ+γ+β = α+β+γ+δ by ring]; constructor <;> intro h <;> linarith

/-- The count, in terms of the sign of `Nq (ς^2)`. -/
theorem count_Nq (α β γ δ ς : ℝ) (hP : 0 < α*β*γ*δ) (hns : NotSame α β γ δ)
    (hV : Vd α β γ δ ≠ 0) (hς : 0 < ς) :
    (0 < Nq α β γ δ (ς^2) → (Sol α β γ δ ς).ncard = 2) ∧
    (Nq α β γ δ (ς^2) < 0 → Sol α β γ δ ς = ∅) := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at hP
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hP
  have hγ0 : γ ≠ 0 := by rintro rfl; simp at hP
  have hδ0 : δ ≠ 0 := by rintro rfl; simp at hP
  have swap_inj1 : Function.Injective (fun p : ℝ × ℝ × ℝ => (p.2.1, p.1, p.2.2)) := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto
  have swap_inj2 : Function.Injective (fun p : ℝ × ℝ × ℝ => (p.2.2, p.2.1, p.1)) := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto
  by_cases h1 : 0 < γ*δ
  · exact caseX α β γ δ ς hP h1 hns hV hς
  by_cases h2 : 0 < β*δ
  · have := caseX α γ β δ ς (by linarith [show α*γ*β*δ = α*β*γ*δ by ring])
      (by linarith [show β*δ = β*δ by ring]) ((NotSame_swap_bg α β γ δ).mpr hns)
      (by rw [Vd_swap_bg]; exact neg_ne_zero.mpr hV) hς
    rw [Nq_swap_bg, Sol_swap_bg, ncard_image_of_injective _ swap_inj1, image_eq_empty] at this
    exact this
  · have hgd : γ*δ < 0 := lt_of_le_of_ne (not_lt.mp h1) (mul_ne_zero hγ0 hδ0)
    have hbd : β*δ < 0 := lt_of_le_of_ne (not_lt.mp h2) (mul_ne_zero hβ0 hδ0)
    have h3 : 0 < γ*β := by
      have : 0 < (γ*δ)*(β*δ) := mul_pos_of_neg_of_neg hgd hbd
      have e : (γ*δ)*(β*δ) = (γ*β)*(δ*δ) := by ring
      rw [e] at this
      exact pos_of_mul_pos_left this (mul_self_nonneg δ) |> fun h => by
        rcases (mul_pos_iff.mp this) with ⟨h, _⟩ | ⟨_, h'⟩
        · exact h
        · exact absurd h' (not_lt.mpr (mul_self_nonneg δ))
    have := caseX α δ γ β ς (by linarith [show α*δ*γ*β = α*β*γ*δ by ring])
      h3 ((NotSame_swap_bd α β γ δ).mpr hns)
      (by rw [Vd_swap_bd]; exact neg_ne_zero.mpr hV) hς
    rw [Nq_swap_bd, Sol_swap_bd, ncard_image_of_injective _ swap_inj2, image_eq_empty] at this
    exact this

/-- `Nq x = P² (x - ρ₊)(x - ρ₋)`, and the sign of `Nq (ς²)` is the sign of `ς - √ρ₊`. -/
lemma rho_facts (α β γ δ : ℝ) (hP : α*β*γ*δ ≠ 0) (hV : Vd α β γ δ ≠ 0) :
    0 < rhoPlus α β γ δ ∧ Nq α β γ δ (rhoPlus α β γ δ) = 0 ∧
    ∀ x, 0 < x → (0 < Nq α β γ δ x ↔ rhoPlus α β γ δ < x) ∧
                 (Nq α β γ δ x < 0 ↔ x < rhoPlus α β γ δ) := by
  set P := α*β*γ*δ
  set m := mm α β γ δ
  set k := kk α β γ δ
  have hk : 0 < k := by unfold k kk; positivity
  have hP2 : 0 < P^2 := by positivity
  set d := m^2 + 4*P^2*k
  have hd : 0 ≤ d := by positivity
  set sq := Real.sqrt d
  have hsq : sq^2 = d := Real.sq_sqrt hd
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg d
  have hgt : |m| < sq := by
    rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_lt_sqrt (sq_nonneg _)
    have : 0 < 4*P^2*k := by positivity
    linarith
  have hm1 := neg_abs_le m
  have hm2 := le_abs_self m
  set rp := (m + sq) / (2*P^2)
  set rm := (m - sq) / (2*P^2)
  have hrp_def : rhoPlus α β γ δ = rp := rfl
  have hrp : 0 < rp := div_pos (by linarith) (by positivity)
  have hrm : rm < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hfac : ∀ x, Nq α β γ δ x = P^2 * (x - rp) * (x - rm) := by
    intro x
    have hP2' : P^2 ≠ 0 := hP2.ne'
    have e1 : P^2*(rp+rm) = m := by
      simp only [rp, rm]; field_simp; ring
    have hprod : (m + sq) * (m - sq) = -4*P^2*k := by linear_combination -hsq
    have e2 : P^2*(rp*rm) = -k := by
      simp only [rp, rm]; rw [div_mul_div_comm, hprod]; field_simp; ring
    unfold Nq
    linear_combination x*e1 - e2
  rw [hrp_def]
  refine ⟨hrp, by rw [hfac]; ring, fun x hx => ⟨?_, ?_⟩⟩
  · rw [hfac]
    have h1 : 0 < x - rm := by linarith
    constructor
    · intro h
      by_contra h'; push_neg at h'
      have : P^2 * (x - rp) * (x - rm) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hP2.le (by linarith)) h1.le
      linarith
    · intro h; exact mul_pos (mul_pos hP2 (by linarith)) h1
  · rw [hfac]
    have h1 : 0 < x - rm := by linarith
    constructor
    · intro h
      by_contra h'; push_neg at h'
      have : 0 ≤ P^2 * (x - rp) * (x - rm) :=
        mul_nonneg (mul_nonneg hP2.le (by linarith)) h1.le
      linarith
    · intro h; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hP2 (by linarith)) h1

/-- **Havel's conjecture, first half.** For `α, β, γ, δ` with `αβγδ > 0`, not all of the same
sign and pairwise distinct (Havel's "generically"), and `ς > 0`: if `ς > √ρ₊` the system
(eqns4uvw) has exactly two solutions with `u, v, w > 0`; if `ς < √ρ₊` it has none. -/
theorem havel_two_solutions (α β γ δ ς : ℝ) (hns : NotSame α β γ δ) (hP : 0 < α*β*γ*δ)
    (hV : Vd α β γ δ ≠ 0) (hς : 0 < ς) :
    (Real.sqrt (rhoPlus α β γ δ) < ς → (Sol α β γ δ ς).ncard = 2) ∧
    (ς < Real.sqrt (rhoPlus α β γ δ) → Sol α β γ δ ς = ∅) := by
  obtain ⟨hr, -, hiff⟩ := rho_facts α β γ δ hP.ne' hV
  obtain ⟨c1, c2⟩ := count_Nq α β γ δ ς hP hns hV hς
  have hx : 0 < ς^2 := by positivity
  constructor
  · intro h
    apply c1
    rw [(hiff _ hx).1]
    rwa [Real.sqrt_lt' hς] at h
  · intro h
    apply c2
    rw [(hiff _ hx).2]
    rwa [Real.lt_sqrt hς.le] at h

/-- Havel's cubic `Ψ(u)` (Part IV, eq. cubic) and its printed discriminant. -/
def aPsi (α β γ δ : ℝ) : ℝ := 4*γ*δ*(α-γ)*(α-δ)*(β-γ)*(β-δ)
def bPsi (α β γ δ ς : ℝ) : ℝ := -2*α*β*γ*δ*((α-γ)*(β-δ)+(α-δ)*(β-γ))*ς
def cPsi (α β γ δ ς : ℝ) : ℝ := α^2*β^2*γ*δ*ς^2
def dPsi (α β γ δ ς : ℝ) : ℝ := 2*α^2*β^2*(α-β)^2*(γ-δ)^2*ς
def printedDisc (α β γ δ ς : ℝ) : ℝ :=
  4*α^6*β^6*γ^4*δ^4*(α-β)^2*(γ-δ)^2*ς^6
  + 32*α^5*β^5*γ^3*δ^3*((α-γ)*(β-δ)+(α-δ)*(β-γ))*((α-β)*(γ-δ)+(α-γ)*(β-δ))
      *((α-β)*(γ-δ)-(α-δ)*(β-γ))*(α-β)^2*(γ-δ)^2*ς^4
  - 1728*α^4*β^4*γ^2*δ^2*(α-β)^4*(α-γ)^2*(α-δ)^2*(β-γ)^2*(β-δ)^2*(γ-δ)^4*ς^2

/-- Havel's printed discriminant is exactly the discriminant of his cubic, and it equals
`4 α⁴β⁴γ²δ²(α-β)²(γ-δ)² ς² · Nq(ς²)`; so `ρ₊` is the positive root of his quadratic. -/
theorem printedDisc_eq (α β γ δ ς : ℝ) :
    disc3 (aPsi α β γ δ) (bPsi α β γ δ ς) (cPsi α β γ δ ς) (dPsi α β γ δ ς) = printedDisc α β γ δ ς ∧
    printedDisc α β γ δ ς = 4*α^4*β^4*γ^2*δ^2*(α-β)^2*(γ-δ)^2*ς^2 * Nq α β γ δ (ς^2) := by
  constructor
  · unfold disc3 aPsi bPsi cPsi dPsi printedDisc; ring
  · unfold printedDisc Nq mm kk Vd; ring


/-! ### Degenerate tetrahedra and the 2:2 relation -/

/-- Natural parameters `u, v, w, x, y, z` of a (possibly degenerate) tetrahedron. -/
@[ext] structure NP where
  (u v w x y z : ℝ)

/-- Havel's quartic `Ω(u,v,w,x,y,z)` (Part II, eq. myform); it equals minus the determinant
of the bordered matrix, see `Omega_eq_neg_det`. -/
def Omega (t : NP) : ℝ :=
  2*(t.u*t.z*(t.v*t.y) + t.u*t.z*(t.w*t.x) + t.v*t.y*(t.w*t.x))
    - (t.u*t.z)^2 - (t.v*t.y)^2 - (t.w*t.x)^2

lemma Omega_eq_neg_det (t : NP) :
    Omega t = -Matrix.det !![(0:ℝ), t.u, t.v, t.w; t.u, 0, t.x, t.y; t.v, t.x, 0, t.z;
      t.w, t.y, t.z, 0] := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Fin.succAbove, Matrix.head_cons]
  simp [Fin.succ, Fin.castSucc, Fin.lt_def, Matrix.vecHead, Matrix.vecTail]
  unfold Omega; ring

/-- Generic degenerate tetrahedra in Havel's sense: positive natural parameters with
`Ω = 0` (Part III). -/
def Deg (t : NP) : Prop :=
  0 < t.u ∧ 0 < t.v ∧ 0 < t.w ∧ 0 < t.x ∧ 0 < t.y ∧ 0 < t.z ∧ Omega t = 0

@[ext] structure Par where
  (α β γ δ ς : ℝ)

def Par.neg (p : Par) : Par := ⟨-p.α, -p.β, -p.γ, -p.δ, p.ς⟩

/-- Havel's relation: the equations (eqns4uvw) for `u, v, w` and (onprats) for `x, y, z`. -/
def Rel (t : NP) (p : Par) : Prop :=
  Om0 p.β p.γ p.δ t.u t.v t.w = 0 ∧
  Sig p.α p.β p.γ p.δ t.u t.v t.w = p.α*p.β*p.γ*p.δ*p.ς ∧
  t.u*t.v*t.w = p.ς*p.α^2/2 ∧
  t.x = t.w*(p.β*p.γ)/(p.α*p.δ) ∧ t.y = t.v*(p.β*p.δ)/(p.α*p.γ) ∧
  t.z = t.u*(p.γ*p.δ)/(p.α*p.β)

/-- Havel's semi-algebraic set `{|α|+|β|+|γ|+|δ| > |α+β+γ+δ|, αβγδ > 0, ς > √ρ₊}`. -/
def InSet (p : Par) : Prop :=
  NotSame p.α p.β p.γ p.δ ∧ 0 < p.α*p.β*p.γ*p.δ ∧ Real.sqrt (rhoPlus p.α p.β p.γ p.δ) < p.ς

/-- Havel's factorisation (Part IV, eq. omegauvw). -/
lemma omega_onprats (α β γ δ u v w : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    (α*β*γ*δ)^2 * Omega ⟨u, v, w, w*(β*γ)/(α*δ), v*(β*δ)/(α*γ), u*(γ*δ)/(α*β)⟩ =
      Om0 β γ δ u v w * (-(γ*δ*u) + β*δ*v + β*γ*w) * (γ*δ*u - β*δ*v + β*γ*w) *
        (γ*δ*u + β*δ*v - β*γ*w) := by
  unfold Omega Om0; field_simp; ring

/-- Havel's identity (Part IV, eq. sigmauvw). -/
lemma sigma_onprats (α β γ δ u v w : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    Sig α β γ δ u v w = α*β*γ*δ *
      (2*(u + v + w + w*(β*γ)/(α*δ) + v*(β*δ)/(α*γ) + u*(γ*δ)/(α*β))) := by
  unfold Sig; field_simp; ring

lemma ratio_pos {α β γ δ : ℝ} (hP : 0 < α*β*γ*δ) : 0 < (β*γ)/(α*δ) := by
  have : (β*γ)/(α*δ) = (α*β*γ*δ)/((α*δ)^2) := by
    have hα : α ≠ 0 := by rintro rfl; simp at hP
    have hδ : δ ≠ 0 := by rintro rfl; simp at hP
    field_simp
  rw [this]; apply div_pos hP; have : α*δ ≠ 0 := by rintro h; rw [show α*β*γ*δ = (α*δ)*(β*γ) by ring, h] at hP; simp at hP
  positivity

/-- **Havel's conjecture, second half (points of the set over a tetrahedron is 2).**
For every point of Havel's set (generic: `α, β, γ, δ` pairwise distinct) there are exactly
two degenerate tetrahedra related to it. -/
theorem two_tetrahedra (p : Par) (hp : InSet p) (hV : Vd p.α p.β p.γ p.δ ≠ 0) :
    {t : NP | Deg t ∧ Rel t p}.ncard = 2 := by
  obtain ⟨hns, hP, hlt⟩ := hp
  have hς : 0 < p.ς := lt_of_le_of_lt (Real.sqrt_nonneg _) hlt
  have hα : p.α ≠ 0 := by intro h; rw [h] at hP; simp at hP
  have hβ : p.β ≠ 0 := by intro h; rw [h] at hP; simp at hP
  have hγ : p.γ ≠ 0 := by intro h; rw [h] at hP; simp at hP
  have hδ : p.δ ≠ 0 := by intro h; rw [h] at hP; simp at hP
  have hcount := (havel_two_solutions p.α p.β p.γ p.δ p.ς hns hP hV hς).1 hlt
  let g : ℝ × ℝ × ℝ → NP := fun q => ⟨q.1, q.2.1, q.2.2, q.2.2*(p.β*p.γ)/(p.α*p.δ),
    q.2.1*(p.β*p.δ)/(p.α*p.γ), q.1*(p.γ*p.δ)/(p.α*p.β)⟩
  have hg : Function.Injective g := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
    simp only [g, NP.mk.injEq] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    rw [h1, h2, h3]
  have r1 : 0 < (p.β*p.γ)/(p.α*p.δ) := ratio_pos hP
  have r2 : 0 < (p.β*p.δ)/(p.α*p.γ) := ratio_pos (by linarith [show p.α*p.β*p.δ*p.γ = p.α*p.β*p.γ*p.δ by ring])
  have r3 : 0 < (p.γ*p.δ)/(p.α*p.β) := ratio_pos (by linarith [show p.α*p.γ*p.δ*p.β = p.α*p.β*p.γ*p.δ by ring])
  have hset : {t : NP | Deg t ∧ Rel t p} = g '' Sol p.α p.β p.γ p.δ p.ς := by
    ext t
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨hu, hv, hw, -, -, -, -⟩, h0, hs, hpr, hx, hy, hz⟩
      refine ⟨(t.u, t.v, t.w), ⟨hu, hv, hw, h0, hs, hpr⟩, ?_⟩
      ext <;> simp [g, hx, hy, hz, mul_div_assoc]
    · rintro ⟨⟨u, v, w⟩, ⟨hu, hv, hw, h0, hs, hpr⟩, rfl⟩
      refine ⟨⟨hu, hv, hw, ?_, ?_, ?_, ?_⟩, h0, hs, hpr, rfl, rfl, rfl⟩
      · simp only [g]; rw [mul_div_assoc]; exact mul_pos hw r1
      · simp only [g]; rw [mul_div_assoc]; exact mul_pos hv r2
      · simp only [g]; rw [mul_div_assoc]; exact mul_pos hu r3
      · have := omega_onprats p.α p.β p.γ p.δ u v w hα hβ hγ hδ
        rw [h0] at this
        simp only [zero_mul] at this
        have hP2 : (p.α*p.β*p.γ*p.δ)^2 ≠ 0 := by positivity
        exact (mul_eq_zero.mp this).resolve_left hP2
  rw [hset, ncard_image_of_injective _ hg, hcount]


lemma notSame_of {α β γ δ : ℝ} (hα : α < 0) (h : 0 < β ∨ 0 < γ ∨ 0 < δ) :
    NotSame α β γ δ := by
  unfold NotSame
  have a1 := le_abs_self β; have a2 := le_abs_self γ; have a3 := le_abs_self δ
  have b1 := neg_abs_le β; have b2 := neg_abs_le γ; have b3 := neg_abs_le δ
  have hα' : |α| = -α := abs_of_neg hα
  rcases le_or_gt 0 (α+β+γ+δ) with hs | hs
  · rw [abs_of_nonneg hs]; linarith
  · rw [abs_of_neg hs]
    rcases h with h | h | h
    · rw [abs_of_pos h] at a1 b1 ⊢; linarith
    · rw [abs_of_pos h] at a2 b2 ⊢; linarith
    · rw [abs_of_pos h] at a3 b3 ⊢; linarith

lemma notSame_neg {α β γ δ : ℝ} (h : NotSame α β γ δ) : NotSame (-α) (-β) (-γ) (-δ) := by
  unfold NotSame at *
  rw [show -α + -β + -γ + -δ = -(α+β+γ+δ) by ring, abs_neg, abs_neg, abs_neg, abs_neg, abs_neg]
  exact h

lemma rhoPlus_neg (α β γ δ : ℝ) : rhoPlus (-α) (-β) (-γ) (-δ) = rhoPlus α β γ δ := by
  have h1 : mm (-α) (-β) (-γ) (-δ) = mm α β γ δ := by unfold mm; ring
  have h2 : kk (-α) (-β) (-γ) (-δ) = kk α β γ δ := by unfold kk Vd; ring
  have h3 : (-α)*(-β)*(-γ)*(-δ) = α*β*γ*δ := by ring
  unfold rhoPlus; rw [h1, h2, h3]

lemma Vd_neg (α β γ δ : ℝ) : Vd (-α) (-β) (-γ) (-δ) = Vd α β γ δ := by unfold Vd; ring

/-- Twice the exterior surface area, `s = 2(u+v+w+x+y+z)`. -/
def sArea (t : NP) : ℝ := 2*(t.u+t.v+t.w+t.x+t.y+t.z)
noncomputable def sA (t : NP) : ℝ := Real.sqrt (2*t.u*t.v*t.w/sArea t)
noncomputable def sB (t : NP) : ℝ := Real.sqrt (2*t.u*t.x*t.y/sArea t)
noncomputable def sC (t : NP) : ℝ := Real.sqrt (2*t.v*t.x*t.z/sArea t)
noncomputable def sD (t : NP) : ℝ := Real.sqrt (2*t.w*t.y*t.z/sArea t)

/-- The candidate parameter point with sign choice `e1, e2, e3` for `β, γ, δ` (and `α < 0`). -/
noncomputable def cand (t : NP) (e1 e2 e3 : ℝ) : Par :=
  ⟨-sA t, e1 * sB t, e2 * sC t, e3 * sD t, sArea t⟩

lemma sq_facts (t : NP) (ht : Deg t) :
    0 < sArea t ∧ 0 < sA t ∧ 0 < sB t ∧ 0 < sC t ∧ 0 < sD t ∧
    sA t ^ 2 = 2*t.u*t.v*t.w/sArea t ∧ sB t ^ 2 = 2*t.u*t.x*t.y/sArea t ∧
    sC t ^ 2 = 2*t.v*t.x*t.z/sArea t ∧ sD t ^ 2 = 2*t.w*t.y*t.z/sArea t := by
  obtain ⟨hu, hv, hw, hx, hy, hz, -⟩ := ht
  have hs : 0 < sArea t := by unfold sArea; positivity
  refine ⟨hs, Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity),
    Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)⟩

lemma build (t : NP) (ht : Deg t) (e1 e2 e3 : ℝ) (he1 : e1 = 1 ∨ e1 = -1)
    (he2 : e2 = 1 ∨ e2 = -1) (he3 : e3 = 1 ∨ e3 = -1) (hprod : e1*e2*e3 = -1)
    (hpos : 0 < e1 ∨ 0 < e2 ∨ 0 < e3)
    (hOm : Om0 (e1 * sB t) (e2 * sC t) (e3 * sD t) t.u t.v t.w = 0) :
    Rel t (cand t e1 e2 e3) ∧ NotSame (-sA t) (e1 * sB t) (e2 * sC t) (e3 * sD t) ∧
      0 < (-sA t) * (e1 * sB t) * (e2 * sC t) * (e3 * sD t) := by
  obtain ⟨hs, A0, B0, C0, D0, A2, B2, C2, D2⟩ := sq_facts t ht
  obtain ⟨hu, hv, hw, hx, hy, hz, -⟩ := ht
  set A := sA t; set B := sB t; set C := sC t; set D := sD t; set s := sArea t
  have esq : ∀ e : ℝ, (e = 1 ∨ e = -1) → e^2 = 1 := by
    rintro e (rfl | rfl) <;> norm_num
  have q1 := esq e1 he1; have q2 := esq e2 he2; have q3 := esq e3 he3
  have ne1 : e1 ≠ 0 := by rcases he1 with rfl | rfl <;> norm_num
  have ne2 : e2 ≠ 0 := by rcases he2 with rfl | rfl <;> norm_num
  have ne3 : e3 ≠ 0 := by rcases he3 with rfl | rfl <;> norm_num
  have i1 : B*C*t.w = t.x*A*D := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, mul_pow, A2, B2, C2, D2]; field_simp
  have i2 : B*D*t.v = t.y*A*C := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, mul_pow, A2, B2, C2, D2]; field_simp
  have i3 : C*D*t.u = t.z*A*B := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, mul_pow, A2, B2, C2, D2]; field_simp
  have hα : -A ≠ 0 := by linarith
  have hβ : e1*B ≠ 0 := mul_ne_zero ne1 B0.ne'
  have hγ : e2*C ≠ 0 := mul_ne_zero ne2 C0.ne'
  have hδ : e3*D ≠ 0 := mul_ne_zero ne3 D0.ne'
  have h12 : e1*e2 = -e3 := by linear_combination e3*hprod - e1*e2*q3
  have h13 : e1*e3 = -e2 := by linear_combination e2*hprod - e1*e3*q2
  have h23 : e2*e3 = -e1 := by linear_combination e1*hprod - e2*e3*q1
  have ox : t.x = t.w*((e1*B)*(e2*C))/((-A)*(e3*D)) := by
    rw [eq_div_iff (mul_ne_zero hα hδ)]
    linear_combination e3*i1 - t.w*B*C*h12
  have oy : t.y = t.v*((e1*B)*(e3*D))/((-A)*(e2*C)) := by
    rw [eq_div_iff (mul_ne_zero hα hγ)]
    linear_combination e2*i2 - t.v*B*D*h13
  have oz : t.z = t.u*((e2*C)*(e3*D))/((-A)*(e1*B)) := by
    rw [eq_div_iff (mul_ne_zero hα hβ)]
    linear_combination e1*i3 - t.u*C*D*h23
  refine ⟨⟨hOm, ?_, ?_, ox, oy, oz⟩, ?_, ?_⟩
  · show Sig (-A) (e1*B) (e2*C) (e3*D) t.u t.v t.w = (-A)*(e1*B)*(e2*C)*(e3*D)*s
    rw [sigma_onprats _ _ _ _ _ _ _ hα hβ hγ hδ, ← ox, ← oy, ← oz]
    simp only [s, sArea]
  · show t.u*t.v*t.w = s*(-A)^2/2
    rw [neg_sq, A2]; field_simp
  · apply notSame_of (by linarith)
    rcases hpos with h | h | h
    · left; positivity
    · right; left; positivity
    · right; right; positivity
  · have : (-A)*(e1*B)*(e2*C)*(e3*D) = -(e1*e2*e3)*(A*B*C*D) := by ring
    rw [this, hprod]; simp only [neg_neg, one_mul]; positivity

/-- Square identities used to check `Ω₀ = 0` for the candidate. -/
lemma k_ids (t : NP) (ht : Deg t) :
    let pp := Real.sqrt (t.u*t.z); let qq := Real.sqrt (t.v*t.y); let rr := Real.sqrt (t.w*t.x)
    sC t * sD t * t.u * qq = sB t * sD t * t.v * pp ∧
    sB t * sC t * t.w * qq = sB t * sD t * t.v * rr := by
  intro pp qq rr
  obtain ⟨hs, A0, B0, C0, D0, A2, B2, C2, D2⟩ := sq_facts t ht
  obtain ⟨hu, hv, hw, hx, hy, hz, -⟩ := ht
  have P2 : pp^2 = t.u*t.z := Real.sq_sqrt (by positivity)
  have Q2 : qq^2 = t.v*t.y := Real.sq_sqrt (by positivity)
  have R2 : rr^2 = t.w*t.x := Real.sq_sqrt (by positivity)
  have : 0 ≤ pp := Real.sqrt_nonneg _
  have : 0 ≤ qq := Real.sqrt_nonneg _
  have : 0 ≤ rr := Real.sqrt_nonneg _
  constructor
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, B2, C2, D2, P2, Q2]
    field_simp
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, B2, C2, D2, R2, Q2]
    field_simp

/-- Every degenerate tetrahedron is related to some point with the sign conditions. -/
lemma exists_rel (t : NP) (ht : Deg t) :
    ∃ e1 e2 e3 : ℝ, Rel t (cand t e1 e2 e3) ∧
      NotSame (-sA t) (e1 * sB t) (e2 * sC t) (e3 * sD t) ∧
      0 < (-sA t) * (e1 * sB t) * (e2 * sC t) * (e3 * sD t) := by
  obtain ⟨hs, A0, B0, C0, D0, A2, B2, C2, D2⟩ := sq_facts t ht
  have hOmega := ht.2.2.2.2.2.2
  obtain ⟨hu, hv, hw, hx, hy, hz, -⟩ := ht
  obtain ⟨k1, k2⟩ := k_ids t ⟨hu, hv, hw, hx, hy, hz, hOmega⟩
  set pp := Real.sqrt (t.u*t.z); set qq := Real.sqrt (t.v*t.y); set rr := Real.sqrt (t.w*t.x)
  have P2 : pp^2 = t.u*t.z := Real.sq_sqrt (by positivity)
  have Q2 : qq^2 = t.v*t.y := Real.sq_sqrt (by positivity)
  have R2 : rr^2 = t.w*t.x := Real.sq_sqrt (by positivity)
  have P0 : 0 < pp := Real.sqrt_pos.mpr (by positivity)
  have Q0 : 0 < qq := Real.sqrt_pos.mpr (by positivity)
  have R0 : 0 < rr := Real.sqrt_pos.mpr (by positivity)
  have heron : Omega t = (pp+qq+rr)*(-pp+qq+rr)*(pp-qq+rr)*(pp+qq-rr) := by
    unfold Omega; rw [← P2, ← Q2, ← R2]; ring
  rw [heron] at hOmega
  have h0 : pp + qq + rr ≠ 0 := by positivity
  have ht' : Deg t := ⟨hu, hv, hw, hx, hy, hz, by rw [heron]; exact hOmega⟩
  rcases mul_eq_zero.mp hOmega with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h h0
      · -- pp = qq + rr
        refine ⟨-1, 1, 1, build t ht' (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
          (by norm_num) (by norm_num) ?_⟩
        unfold Om0
        have : sC t * sD t * t.u - sB t * sD t * t.v - sB t * sC t * t.w = 0 := by
          have hq : qq ≠ 0 := Q0.ne'
          apply (mul_left_inj' hq).mp
          linear_combination k1 - k2 - (sB t * sD t * t.v) * h
        linear_combination this
    · -- qq = pp + rr
      refine ⟨1, -1, 1, build t ht' 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
        (by norm_num) (by norm_num) ?_⟩
      unfold Om0
      have : -(sC t * sD t * t.u) + sB t * sD t * t.v - sB t * sC t * t.w = 0 := by
        have hq : qq ≠ 0 := Q0.ne'
        apply (mul_left_inj' hq).mp
        linear_combination -k1 - k2 - (sB t * sD t * t.v) * h
      linear_combination this
  · -- rr = pp + qq
    refine ⟨1, 1, -1, build t ht' 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      (by norm_num) (by norm_num) ?_⟩
    unfold Om0
    have : -(sC t * sD t * t.u) - sB t * sD t * t.v + sB t * sC t * t.w = 0 := by
      have hq : qq ≠ 0 := Q0.ne'
      apply (mul_left_inj' hq).mp
      linear_combination -k1 + k2 - (sB t * sD t * t.v) * h
    linear_combination this


lemma rel_basic (t : NP) (ht : Deg t) (p : Par) (h : Rel t p) :
    p.α ≠ 0 ∧ p.β ≠ 0 ∧ p.γ ≠ 0 ∧ p.δ ≠ 0 ∧ p.ς = sArea t ∧
    t.x*(p.α*p.δ) = t.w*(p.β*p.γ) ∧ t.y*(p.α*p.γ) = t.v*(p.β*p.δ) ∧
    t.z*(p.α*p.β) = t.u*(p.γ*p.δ) ∧
    p.α^2 = sA t ^ 2 ∧ p.β^2 = sB t ^ 2 ∧ p.γ^2 = sC t ^ 2 ∧ p.δ^2 = sD t ^ 2 := by
  obtain ⟨hs, -, -, -, -, A2, B2, C2, D2⟩ := sq_facts t ht
  obtain ⟨hu, hv, hw, hx, hy, hz, -⟩ := ht
  obtain ⟨h0, hS, hpr, ex, ey, ez⟩ := h
  obtain ⟨α, β, γ, δ, ς⟩ := p
  simp only at *
  have had : α*δ ≠ 0 := by intro h; rw [h, div_zero] at ex; linarith
  have hbg : β*γ ≠ 0 := by intro h; rw [h, mul_zero, zero_div] at ex; linarith
  have hag : α*γ ≠ 0 := by intro h; rw [h, div_zero] at ey; linarith
  have hbd : β*δ ≠ 0 := by intro h; rw [h, mul_zero, zero_div] at ey; linarith
  have hα : α ≠ 0 := left_ne_zero_of_mul had
  have hδ : δ ≠ 0 := right_ne_zero_of_mul had
  have hβ : β ≠ 0 := left_ne_zero_of_mul hbg
  have hγ : γ ≠ 0 := right_ne_zero_of_mul hbg
  have E1 : t.x*(α*δ) = t.w*(β*γ) := by rw [ex]; field_simp
  have E2 : t.y*(α*γ) = t.v*(β*δ) := by rw [ey]; field_simp
  have E3 : t.z*(α*β) = t.u*(γ*δ) := by rw [ez]; field_simp
  have hς : ς = sArea t := by
    rw [sigma_onprats _ _ _ _ _ _ _ hα hβ hγ hδ, ← ex, ← ey, ← ez] at hS
    have hP : α*β*γ*δ ≠ 0 := by positivity
    unfold sArea
    have := mul_left_cancel₀ hP hS
    linarith
  subst hς
  have a2 : α^2 = 2*t.u*t.v*t.w/sArea t := by
    rw [eq_div_iff hs.ne']; linarith
  refine ⟨hα, hβ, hγ, hδ, rfl, E1, E2, E3, by rw [a2, A2], ?_, ?_, ?_⟩
  · rw [B2]
    have k : γ*δ*(t.x*t.y*α^2 - t.v*t.w*β^2) = 0 := by linear_combination (t.y*(α*γ))*E1 + (t.w*(β*γ))*E2
    have k' := (mul_eq_zero.mp k).resolve_left (mul_ne_zero hγ hδ)
    rw [eq_div_iff hs.ne']
    have hvw : t.v*t.w ≠ 0 := by positivity
    apply mul_left_cancel₀ hvw
    rw [a2] at k'
    field_simp at k'
    linear_combination (-1:ℝ)*k'
  · rw [C2]
    have k : β*δ*(t.x*t.z*α^2 - t.u*t.w*γ^2) = 0 := by linear_combination (t.z*(α*β))*E1 + (t.w*(β*γ))*E3
    have k' := (mul_eq_zero.mp k).resolve_left (mul_ne_zero hβ hδ)
    rw [eq_div_iff hs.ne']
    have huw : t.u*t.w ≠ 0 := by positivity
    apply mul_left_cancel₀ huw
    rw [a2] at k'
    field_simp at k'
    linear_combination (-1:ℝ)*k'
  · rw [D2]
    have k : β*γ*(t.y*t.z*α^2 - t.u*t.v*δ^2) = 0 := by linear_combination (t.z*(α*β))*E2 + (t.v*(β*δ))*E3
    have k' := (mul_eq_zero.mp k).resolve_left (mul_ne_zero hβ hγ)
    rw [eq_div_iff hs.ne']
    have huv : t.u*t.v ≠ 0 := by positivity
    apply mul_left_cancel₀ huv
    rw [a2] at k'
    field_simp at k'
    linear_combination (-1:ℝ)*k'

lemma xyz_unique {X Y Z X' Y' Z' : ℝ} (h1 : X'^2 = X^2) (h2 : Y'^2 = Y^2) (h3 : Z'^2 = Z^2)
    (s : X+Y+Z = 0) (s' : X'+Y'+Z' = 0) (p : 0 < X*Y*Z) (p' : 0 < X'*Y'*Z') :
    X' = X ∧ Y' = Y ∧ Z' = Z := by
  have hX : X ≠ 0 := by rintro rfl; simp at p
  have hY : Y ≠ 0 := by rintro rfl; simp at p
  have hZ : Z ≠ 0 := by rintro rfl; simp at p
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with a | a <;>
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with b | b <;>
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with c | c <;>
  rw [a, b, c] at s' p' <;>
  first
    | exact ⟨a, b, c⟩
    | (exfalso; apply hX; linarith)
    | (exfalso; apply hY; linarith)
    | (exfalso; apply hZ; linarith)
    | (exfalso; nlinarith)

lemma rel_unique (t : NP) (ht : Deg t) (p q : Par) (hp : Rel t p) (hq : Rel t q) :
    q = p ∨ q = p.neg := by
  obtain ⟨pa, pb, pc, pd, ps, pE1, pE2, pE3, pA, pB, pC, pD⟩ := rel_basic t ht p hp
  obtain ⟨qa, qb, qc, qd, qs, qE1, qE2, qE3, qA, qB, qC, qD⟩ := rel_basic t ht q hq
  have h0p := hp.1
  have h0q := hq.1
  have prp := hp.2.2.1
  have prq := hq.2.2.1
  obtain ⟨hu, hv, hw, hx, hy, hz, -⟩ := ht
  obtain ⟨α, β, γ, δ, ς⟩ := p
  obtain ⟨α', β', γ', δ', ς'⟩ := q
  simp only [Om0] at *
  have hpos : ∀ a b c d s : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      0 < (c*d*t.u)*(b*d*t.v)*(b*c*t.w) := by
    intro a b c d s ha hb hc hd
    have : (c*d*t.u)*(b*d*t.v)*(b*c*t.w) = (b*c*d)^2*(t.u*t.v*t.w) := by ring
    rw [this]; positivity
  obtain ⟨eX, eY, eZ⟩ := xyz_unique (X := γ*δ*t.u) (Y := β*δ*t.v) (Z := β*γ*t.w)
    (X' := γ'*δ'*t.u) (Y' := β'*δ'*t.v) (Z' := β'*γ'*t.w)
    (by rw [mul_pow, mul_pow, mul_pow, mul_pow, qC, qD, pC, pD])
    (by rw [mul_pow, mul_pow, mul_pow, mul_pow, qB, qD, pB, pD])
    (by rw [mul_pow, mul_pow, mul_pow, mul_pow, qB, qC, pB, pC])
    h0p h0q (hpos α β γ δ ς pa pb pc pd) (hpos α' β' γ' δ' ς' qa qb qc qd)
  have gd : γ'*δ' = γ*δ := mul_right_cancel₀ hu.ne' eX
  have bd : β'*δ' = β*δ := mul_right_cancel₀ hv.ne' eY
  have bg : β'*γ' = β*γ := mul_right_cancel₀ hw.ne' eZ
  have hss : ς' = ς := by rw [qs, ps]
  subst hss
  have hb2 : β'^2 = β^2 := by rw [qB, pB]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb2 with hb | hb
  · subst hb
    have hd : δ' = δ := mul_left_cancel₀ pb bd
    have hg : γ' = γ := mul_left_cancel₀ pb bg
    subst hd hg
    have : α'*δ' = α*δ' := by
      apply mul_left_cancel₀ hx.ne'; rw [qE1, pE1]
    have ha : α' = α := mul_right_cancel₀ pd this
    subst ha
    left; rfl
  · subst hb
    have hd : δ' = -δ := by
      apply mul_left_cancel₀ pb; linear_combination -bd
    have hg : γ' = -γ := by
      apply mul_left_cancel₀ pb; linear_combination -bg
    subst hd hg
    have : α'*(-δ) = (-α)*(-δ) := by
      apply mul_left_cancel₀ hx.ne'; rw [qE1]; linear_combination -pE1
    have ha : α' = -α := mul_right_cancel₀ (neg_ne_zero.mpr pd) this
    subst ha
    right; rfl

lemma rel_neg (t : NP) (p : Par) (h : Rel t p) : Rel t p.neg := by
  obtain ⟨h0, hS, hpr, ex, ey, ez⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Par.neg, Om0, Sig, neg_mul_neg, neg_sq] at * <;>
    [linear_combination h0; linear_combination hS; exact hpr; exact ex; exact ey; exact ez]

/-- **Havel's conjecture, second direction.** Every generic degenerate tetrahedron is related
to exactly two points of Havel's set, `p₀` and `-p₀`. Without any genericity assumption,
the points related to it are exactly `p₀` and `-p₀`, both with `αβγδ > 0` and not all of the
same sign. -/
theorem two_points (t : NP) (ht : Deg t) :
    ∃ p0 : Par, Rel t p0 ∧ Rel t p0.neg ∧ p0 ≠ p0.neg ∧
      (∀ p, Rel t p → p = p0 ∨ p = p0.neg) ∧
      NotSame p0.α p0.β p0.γ p0.δ ∧ 0 < p0.α*p0.β*p0.γ*p0.δ ∧
      NotSame p0.neg.α p0.neg.β p0.neg.γ p0.neg.δ ∧ 0 < p0.neg.α*p0.neg.β*p0.neg.γ*p0.neg.δ ∧
      (Vd p0.α p0.β p0.γ p0.δ ≠ 0 → p0.ς ≠ Real.sqrt (rhoPlus p0.α p0.β p0.γ p0.δ) →
        {p | InSet p ∧ Rel t p} = {p0, p0.neg} ∧ {p | InSet p ∧ Rel t p}.ncard = 2) := by
  obtain ⟨e1, e2, e3, hrel, hns, hP⟩ := exists_rel t ht
  obtain ⟨hs, A0, -, -, -, -, -, -, -⟩ := sq_facts t ht
  set p0 := cand t e1 e2 e3 with hp0
  have hrel' := rel_neg t p0 hrel
  have hne : p0 ≠ p0.neg := by
    intro h
    have : -sA t = -(-sA t) := congrArg Par.α h
    linarith
  have hnsn : NotSame p0.neg.α p0.neg.β p0.neg.γ p0.neg.δ := notSame_neg hns
  have hPn : 0 < p0.neg.α*p0.neg.β*p0.neg.γ*p0.neg.δ := by
    have hP0 : 0 < p0.α*p0.β*p0.γ*p0.δ := hP
    simp only [Par.neg]; linarith [show (-p0.α)*(-p0.β)*(-p0.γ)*(-p0.δ) = p0.α*p0.β*p0.γ*p0.δ by ring]
  refine ⟨p0, hrel, hrel', hne, fun p hp => rel_unique t ht p0 p hrel hp, hns, hP, hnsn, hPn, ?_⟩
  intro hV hρ
  have hς : 0 < p0.ς := hs
  -- `(u, v, w)` solves the system for `p0`, so the set of solutions is not empty
  have hne' : Sol p0.α p0.β p0.γ p0.δ p0.ς ≠ ∅ := by
    intro he
    have : (t.u, t.v, t.w) ∈ Sol p0.α p0.β p0.γ p0.δ p0.ς :=
      ⟨ht.1, ht.2.1, ht.2.2.1, hrel.1, hrel.2.1, hrel.2.2.1⟩
    rw [he] at this; exact this
  have hlt : Real.sqrt (rhoPlus p0.α p0.β p0.γ p0.δ) < p0.ς := by
    rcases lt_or_gt_of_ne hρ with h | h
    · exact absurd ((havel_two_solutions _ _ _ _ _ hns hP hV hς).2 h) hne'
    · exact h
  have in0 : InSet p0 := ⟨hns, hP, hlt⟩
  have in1 : InSet p0.neg := by
    refine ⟨hnsn, hPn, ?_⟩
    simp only [Par.neg]; rw [rhoPlus_neg]; exact hlt
  have hset : {p | InSet p ∧ Rel t p} = {p0, p0.neg} := by
    ext p
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨-, hp⟩; exact rel_unique t ht p0 p hrel hp
    · rintro (rfl | rfl)
      · exact ⟨in0, hrel⟩
      · exact ⟨in1, hrel'⟩
  exact ⟨hset, by rw [hset, ncard_pair hne]⟩

end havel
end Havel22

#print axioms Havel22.havel_two_solutions
#print axioms Havel22.two_tetrahedra
#print axioms Havel22.two_points
#print axioms Havel22.printedDisc_eq
#print axioms Havel22.Omega_eq_neg_det
