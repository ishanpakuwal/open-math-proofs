import Mathlib

/-!
AI-assisted proof (Claude).
Optimal Kamada–Kawai layouts of a graph of diameter `D` have diameter `< 18 D`, in every dimension.
This removes the factor `log log D` from Lemma 5 of Demaine, Hesterberg, Koehler, Lynch and Urschel,
"Multidimensional Scaling: Approximation and Complexity" (ICML 2021).
-/

open Finset
open scoped InnerProductSpace

namespace LayoutDiameter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Kamada–Kawai objective, summed over ordered pairs (twice the sum over unordered pairs). -/
noncomputable def energy (d : ι → ι → ℝ) (x : ι → E) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (‖x i - x j‖ / d i j - 1) ^ 2

/-- `x` is an optimal layout. -/
def Optimal (d : ι → ι → ℝ) (x : ι → E) : Prop := ∀ y : ι → E, energy d x ≤ energy d y

/-! ### One pair -/

/-- Increase of the cost of a pair whose distance drops from `R` to `R'`. -/
lemma pair_inc {R R' d a h : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hR' : 0 ≤ R') (hle : R' ≤ R)
    (hh : R - R' ≤ h) (ha : a - h ≤ R') (hpos : 0 < (R' / d - 1) ^ 2 - (R / d - 1) ^ 2) :
    (R' / d - 1) ^ 2 - (R / d - 1) ^ 2 ≤ 1 ∧
    ((R' / d - 1) ^ 2 - (R / d - 1) ^ 2) * a ≤ 4 * h ∧ a < 1 + h := by
  have h0 : 0 ≤ h := by linarith
  have hlt : R' < d := by
    by_contra hc
    have h1 : 1 ≤ R' / d := by rw [le_div_iff₀ hd]; linarith
    have h2 : R' / d ≤ R / d := by gcongr
    nlinarith
  have e1 : 0 ≤ R' / d := by positivity
  have e2 : R' / d < 1 := by rw [div_lt_one hd]; exact hlt
  have e3 : R' / d ≤ R / d := by gcongr
  have b1 : (R' / d - 1) ^ 2 - (R / d - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (R / d - 1)]
  refine ⟨b1, ?_, by linarith⟩
  rcases le_or_gt a (4 * h) with hc | hc
  · rcases le_or_gt a 0 with ha0 | ha0
    · nlinarith
    · nlinarith
  · have ha0 : 0 < a := by linarith
    have b2 : (R' / d - 1) ^ 2 - (R / d - 1) ^ 2 ≤ 2 * h / d := by
      have : (R' / d - 1) ^ 2 - (R / d - 1) ^ 2 = (R - R') / d * (2 - (R / d + R' / d)) := by
        field_simp; ring
      rw [this]
      have h1 : 0 ≤ (R - R') / d := div_nonneg (by linarith) hd.le
      have h2 : (R - R') / d ≤ h / d := by gcongr
      have h3 : 2 * h / d = h / d * 2 := by ring
      rw [h3]
      have h4 : 0 ≤ R / d := e1.trans e3
      nlinarith
    have b3 : a / d ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hd (by norm_num)]; linarith
    calc _ ≤ 2 * h / d * a := by gcongr
      _ = 2 * h * (a / d) := by ring
      _ ≤ 2 * h * (4 / 3) := by gcongr
      _ ≤ 4 * h := by linarith

/-- Gain for a pair on opposite sides. -/
lemma pair_gain {R R' d a h s : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (h0 : 0 ≤ h) (hs : 1 ≤ s)
    (hh : R - R' ≤ h) (hsq : R' ^ 2 = R ^ 2 - a ^ 2 + (a - h) ^ 2) (ha : s + h ≤ a) :
    (R' / d - 1) ^ 2 - (R / d - 1) ^ 2 ≤ -(2 * h * (s - 1)) := by
  set e := d⁻¹ with he
  have he1 : 1 ≤ e := (one_le_inv₀ hd).mpr hd1
  have : (R' / d - 1) ^ 2 - (R / d - 1) ^ 2 =
      -(h * (2 * a - h)) * e ^ 2 + 2 * (R - R') * e := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← he]
    linear_combination e ^ 2 * hsq
  rw [this]
  have h1 : 2 * (R - R') * e ≤ 2 * h * e := by gcongr
  have h2 : 2 * (s - 1) ≤ e * (e * (2 * a - h) - 2) := by
    have h3 : 2 * s - 2 ≤ e * (2 * a - h) - 2 := by nlinarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h0]

/-! ### The compression move -/

/-- The amount by which a point at height `t` is lowered. -/
noncomputable def del (s h t : ℝ) : ℝ := min h (max 0 (t - s))

lemma del_facts {s h t t' : ℝ} (h0 : 0 ≤ h) (ht : t ≤ t') :
    0 ≤ del s h t' - del s h t ∧ del s h t' - del s h t ≤ h ∧
      del s h t' - del s h t ≤ t' - t := by
  unfold del
  refine ⟨?_, ?_, ?_⟩ <;>
  · rcases min_cases h (max 0 (t - s)) with ⟨a, _⟩ | ⟨a, _⟩ <;>
    rcases min_cases h (max 0 (t' - s)) with ⟨b, _⟩ | ⟨b, _⟩ <;>
    rcases max_cases 0 (t - s) with ⟨c, _⟩ | ⟨c, _⟩ <;>
    rcases max_cases 0 (t' - s) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rw [a, b] <;> linarith

lemma del_low {s h t : ℝ} (h0 : 0 ≤ h) (ht : t ≤ s) : del s h t = 0 := by
  unfold del; rw [max_eq_left (by linarith), min_eq_right h0]

lemma del_high {s h t : ℝ} (h0 : 0 ≤ h) (ht : s + h ≤ t) : del s h t = h := by
  unfold del; rw [max_eq_right (by linarith), min_eq_left (by linarith)]

/-- The heights `⟨u, x i⟩ - m`. -/
noncomputable def height (u : E) (m : ℝ) (x : ι → E) (i : ι) : ℝ := ⟪u, x i⟫_ℝ - m

/-- The compressed layout. -/
noncomputable def compress (u : E) (m s h : ℝ) (x : ι → E) (i : ι) : E :=
  x i - del s h (height u m x i) • u

/-- Change of the cost of a pair. -/
noncomputable def chg (d : ι → ι → ℝ) (u : E) (m s h : ℝ) (x : ι → E) (i j : ι) : ℝ :=
  (‖compress u m s h x i - compress u m s h x j‖ / d i j - 1) ^ 2 -
    (‖x i - x j‖ / d i j - 1) ^ 2

lemma compress_geom {u : E} (hu : ‖u‖ = 1) {m s h : ℝ} (h0 : 0 ≤ h) (x : ι → E) {i j : ι}
    (hij : height u m x i ≤ height u m x j) :
    let a := height u m x j - height u m x i
    let R := ‖x i - x j‖
    let R' := ‖compress u m s h x i - compress u m s h x j‖
    let e := del s h (height u m x j) - del s h (height u m x i)
    R' ^ 2 = R ^ 2 - a ^ 2 + (a - e) ^ 2 ∧ R - R' ≤ h ∧ R' ≤ R ∧ a - h ≤ R' := by
  intro a R R' e
  obtain ⟨e0, e1, e2⟩ := del_facts (s := s) h0 hij
  have hw : compress u m s h x i - compress u m s h x j = (x i - x j) + e • u := by
    simp only [compress, e, sub_smul]; abel
  have hin : ⟪x i - x j, u⟫_ℝ = -a := by
    rw [real_inner_comm, inner_sub_right]; simp only [a, height]; ring
  have hsq : R' ^ 2 = R ^ 2 - a ^ 2 + (a - e) ^ 2 := by
    change ‖compress u m s h x i - compress u m s h x j‖ ^ 2 = _
    rw [hw, norm_add_sq_real, inner_smul_right, hin, norm_smul, hu, Real.norm_eq_abs, mul_one,
      sq_abs]
    ring
  have hR : 0 ≤ R := norm_nonneg _
  have hR' : 0 ≤ R' := norm_nonneg _
  have ha : 0 ≤ a := sub_nonneg.mpr hij
  have hea : e ≤ a := e2
  have hRa : a ≤ R := by
    have := abs_real_inner_le_norm (x i - x j) u
    rw [hin, hu, mul_one, abs_neg, abs_of_nonneg ha] at this
    exact this
  refine ⟨hsq, ?_, ?_, ?_⟩
  · have : ‖x i - x j‖ ≤ ‖(x i - x j) + e • u‖ + ‖e • u‖ := by
      have := norm_sub_le ((x i - x j) + e • u) (e • u)
      simpa using this
    rw [← hw, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg e0] at this
    change ‖x i - x j‖ - ‖compress u m s h x i - compress u m s h x j‖ ≤ h
    linarith [show e ≤ h from e1]
  · apply le_of_sq_le_sq _ hR
    nlinarith [show 0 ≤ e from e0]
  · have : a - e ≤ R' := by
      apply le_of_sq_le_sq _ hR'
      rw [hsq]; nlinarith
    linarith [show e ≤ h from e1]

lemma chg_symm {d : ι → ι → ℝ} (hsymm : ∀ i j, d i j = d j i) (u : E) (m s h : ℝ) (x : ι → E)
    (i j : ι) : chg d u m s h x i j = chg d u m s h x j i := by
  unfold chg; rw [norm_sub_rev, norm_sub_rev (x i), hsymm]

/-! ### Counting -/

/-- Number of points of height at least `s`. -/
noncomputable def cnt (t : ι → ℝ) (s : ℝ) : ℝ := ∑ i, if s ≤ t i then (1:ℝ) else 0

lemma cnt_anti (t : ι → ℝ) {s s' : ℝ} (h : s ≤ s') : cnt t s' ≤ cnt t s := by
  unfold cnt
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> linarith

lemma cnt_nonneg (t : ι → ℝ) (s : ℝ) : 0 ≤ cnt t s :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

/-- The compression inequality. -/
lemma compression {d : ι → ι → ℝ} (hsymm : ∀ i j, d i j = d j i)
    (hd : ∀ i j, i ≠ j → 0 < d i j) (hd1 : ∀ i j, d i j ≤ 1) {x : ι → E} (hopt : Optimal d x)
    {u : E} (hu : ‖u‖ = 1) {m s h G : ℝ} (h0 : 0 ≤ h) (hs : 1 < s)
    (hG : ∀ j, s ≤ height u m x j → ∀ I : ι → ℝ, (∀ i, 0 ≤ I i ∧ I i ≤ 1 ∧
        I i * (height u m x j - height u m x i) ≤ 4 * h ∧
        (1 + h ≤ height u m x j - height u m x i → I i = 0)) → ∑ i, I i ≤ G) :
    (∑ i, if height u m x i ≤ 0 then (1:ℝ) else 0) * cnt (height u m x) (s + h) *
      (2 * h * (s - 1)) ≤ cnt (height u m x) s * G := by
  set t := height u m x with ht
  let P : ι → ι → ℝ := fun i j => if i = j then 0 else chg d u m s h x i j
  let I : ι → ι → ℝ := fun i j => if s ≤ t j ∧ t i ≤ t j then max 0 (P i j) else 0
  let B : ι → ι → ℝ := fun i j => I i j -
    (if t i ≤ 0 then (1:ℝ) else 0) * (if s + h ≤ t j then 1 else 0) * (2 * h * (s - 1))
  have hPs : ∀ i j, P i j = P j i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [P, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
      exact chg_symm hsymm u m s h x i j
  have hI0 : ∀ i j, 0 ≤ I i j := by
    intro i j; simp only [I]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hgainpos : 0 ≤ 2 * h * (s - 1) := by
    have : 0 ≤ s - 1 := by linarith
    positivity
  have hP1 : ∀ i j, i ≠ j → t i ≤ t j → 0 < P i j →
      P i j ≤ 1 ∧ P i j * (t j - t i) ≤ 4 * h ∧ t j - t i < 1 + h := by
    intro i j hij hle hpos
    obtain ⟨_, g2, g3, g4⟩ := compress_geom hu (s := s) h0 x (i := i) (j := j) hle
    simp only [P, ite_eq_right hij] at hpos ⊢
    exact pair_inc (hd i j hij) (hd1 i j) (norm_nonneg _) g3 g2 g4 hpos
  have hPB : ∀ i j, t i ≤ t j → P i j ≤ B i j := by
    intro i j hle
    by_cases hij : i = j
    · subst hij
      have : ¬ (t i ≤ 0 ∧ s + h ≤ t i) := fun hc => by linarith [hc.1, hc.2]
      have h1 : (if t i ≤ 0 then (1:ℝ) else 0) * (if s + h ≤ t i then 1 else 0) = 0 := by
        by_cases h1 : t i ≤ 0
        · have h2 : ¬ s + h ≤ t i := fun h2 => this ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      simp only [B, h1, zero_mul, sub_zero]
      simpa [P] using hI0 i i
    by_cases hc : t i ≤ 0 ∧ s + h ≤ t j
    · have e1 : I i j ≥ 0 := hI0 i j
      have : P i j ≤ -(2 * h * (s - 1)) := by
        obtain ⟨g1, g2, _, _⟩ := compress_geom hu (s := s) h0 x (i := i) (j := j) hle
        have ei : del s h (height u m x i) = 0 := del_low h0 (by linarith [hc.1])
        have ej : del s h (height u m x j) = h := del_high h0 hc.2
        simp only [ei, ej, sub_zero] at g1
        simp only [P, ite_eq_right hij]
        exact pair_gain (hd i j hij) (hd1 i j) h0 hs.le g2 g1 (by linarith [hc.1, hc.2])
      simp only [B, ite_eq_left hc.1, ite_eq_left hc.2]
      linarith
    · have h1 : (if t i ≤ 0 then (1:ℝ) else 0) * (if s + h ≤ t j then 1 else 0) = 0 := by
        by_cases h1 : t i ≤ 0
        · have h2 : ¬ s + h ≤ t j := fun h2 => hc ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      simp only [B, h1, zero_mul, sub_zero]
      by_cases hsj : s ≤ t j
      · simp only [I, ite_eq_left (⟨hsj, hle⟩ : s ≤ t j ∧ t i ≤ t j)]; exact le_max_right _ _
      · have ei : del s h (height u m x i) = 0 := del_low h0 (by linarith [not_le.mp hsj])
        have ej : del s h (height u m x j) = 0 := del_low h0 (not_le.mp hsj).le
        have : P i j = 0 := by simp [P, chg, compress, ei, ej]
        rw [this]; exact hI0 i j
  have hBnn : ∀ i j, t i ≤ t j → 0 ≤ B j i := by
    intro i j hle
    have h1 : (if t j ≤ 0 then (1:ℝ) else 0) * (if s + h ≤ t i then 1 else 0) = 0 := by
      by_cases h1 : t j ≤ 0
      · have h2 : ¬ s + h ≤ t i := fun h2 => by linarith
        simp [h2]
      · simp [h1]
    simp only [B, h1, zero_mul, sub_zero]; exact hI0 j i
  have hsum : 0 ≤ ∑ i, ∑ j, P i j := by
    have h1 := hopt (compress u m s h x)
    have h2 : ∑ i, ∑ j, P i j = energy d (compress u m s h x) - energy d x := by
      unfold energy
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [P, hij]
      · simp [P, hij, chg]
    rw [h2]; linarith
  have hsumB : ∑ i, ∑ j, P i j ≤ 2 * ∑ i, ∑ j, B i j := by
    have h1 : ∑ i, ∑ j, P i j ≤ ∑ i, ∑ j, (B i j + B j i) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rcases le_total (t i) (t j) with hle | hle
      · linarith [hPB i j hle, hBnn i j hle]
      · rw [hPs]; linarith [hPB j i hle, hBnn j i hle]
    have h2 : ∑ i, ∑ j, (B i j + B j i) = 2 * ∑ i, ∑ j, B i j := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => B j i)]; ring
    linarith
  have hB0 : 0 ≤ ∑ i, ∑ j, B i j := by linarith
  have hBeq : ∑ i, ∑ j, B i j = (∑ j, ∑ i, I i j) -
      (∑ i, if t i ≤ 0 then (1:ℝ) else 0) * cnt t (s + h) * (2 * h * (s - 1)) := by
    simp only [B, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := I)]
    congr 1
    rw [cnt, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  have hIG : ∑ j, ∑ i, I i j ≤ cnt t s * G := by
    rw [cnt, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hsj : s ≤ t j
    · rw [ite_eq_left hsj, one_mul]
      refine hG j hsj (fun i => I i j) fun i => ⟨hI0 i j, ?_⟩
      by_cases hle : t i ≤ t j
      · simp only [I, ite_eq_left (⟨hsj, hle⟩ : s ≤ t j ∧ t i ≤ t j)]
        by_cases hij : i = j
        · subst hij; simp [P, h0]
        rcases le_or_gt (P i j) 0 with hp | hp
        · rw [max_eq_left hp]; refine ⟨by norm_num, by linarith, fun _ => rfl⟩
        · rw [max_eq_right hp.le]
          obtain ⟨p1, p2, p3⟩ := hP1 i j hij hle hp
          exact ⟨p1, p2, fun hc => absurd hc (not_le.mpr p3)⟩
      · have : ¬ (s ≤ t j ∧ t i ≤ t j) := fun hc => hle hc.2
        simp only [I, ite_eq_right this]
        exact ⟨by norm_num, by linarith, fun _ => trivial⟩
    · have : ∀ i, I i j = 0 := fun i => ite_eq_right fun hc => hsj hc.1
      simp [this, hsj]
  rw [hBeq] at hB0
  linarith

/-! ### The iteration -/

/-- Thresholds `s_k = 9 - (3/4)^k`, from `8` up to `9`. -/
noncomputable def sk (k : ℕ) : ℝ := 9 - (3 / 4) ^ k

/-- Step lengths `h_k = (3/4)^k / 4`. -/
noncomputable def hk (k : ℕ) : ℝ := (3 / 4) ^ k / 4

lemma sk_succ (k : ℕ) : sk (k + 1) = sk k + hk k := by unfold sk hk; ring

lemma hk_pos (k : ℕ) : 0 < hk k := by unfold hk; positivity

lemma sk_mono : Monotone sk :=
  monotone_nat_of_le_succ fun k => by rw [sk_succ]; linarith [hk_pos k]

lemma sk_zero : sk 0 = 8 := by unfold sk; norm_num

lemma hk_le (k : ℕ) : hk k ≤ 1 / 4 := by
  unfold hk
  have : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma exists_level {t : ℝ} (h8 : 8 ≤ t) (K : ℕ) (h : t < sk K) :
    ∃ m < K, sk m ≤ t ∧ t < sk (m + 1) := by
  induction K with
  | zero => rw [sk_zero] at h; linarith
  | succ K ih =>
    by_cases hc : t < sk K
    · obtain ⟨m, hm, h1⟩ := ih hc
      exact ⟨m, by omega, h1⟩
    · exact ⟨K, by omega, not_lt.mp hc, h⟩

lemma geom_le (K : ℕ) : ∑ m ∈ range K, (2 / 3 : ℝ) ^ m ≤ 3 := by
  rw [geom_sum_eq (by norm_num)]
  have : (0:ℝ) ≤ (2 / 3) ^ K := by positivity
  have e : ((2 / 3 : ℝ) ^ K - 1) / (2 / 3 - 1) = 3 - 3 * (2 / 3) ^ K := by ring
  rw [e]; linarith

/-- The first bound: few points are above height `6`. -/
lemma cnt_six {d : ι → ι → ℝ} (hd : ∀ i j, i ≠ j → 0 < d i j) (hsymm : ∀ i j, d i j = d j i)
    (hd1 : ∀ i j, d i j ≤ 1) {x : ι → E} (hopt : Optimal d x) {u : E} (hu : ‖u‖ = 1) {m : ℝ}
    (hmed : (Fintype.card ι : ℝ) ≤ 2 * ∑ i, if height u m x i ≤ 0 then (1:ℝ) else 0) :
    cnt (height u m x) 6 ≤ Fintype.card ι / 25 := by
  set t := height u m x with ht
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set lo : ℝ := ∑ i, if t i ≤ 0 then (1:ℝ) else 0 with hlo
  rcases isEmpty_or_nonempty ι with he | he
  · simp [cnt, hn]
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have h1 : energy d x ≤ n * n := by
    refine (hopt fun _ => 0).trans ?_
    unfold energy
    have : ∀ i j : ι, (if i = j then (0:ℝ) else (‖(0:E) - 0‖ / d i j - 1) ^ 2) ≤ 1 := by
      intro i j; split_ifs <;> simp
    calc _ ≤ ∑ i : ι, ∑ j : ι, (1:ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => this i j
      _ = n * n := by simp [hn]
  have key : ∀ i j, t i ≤ 0 → 6 ≤ t j → 25 ≤ (if i = j then (0:ℝ) else (‖x i - x j‖ / d i j - 1) ^ 2) := by
    intro i j hi hj
    have hij : i ≠ j := by rintro rfl; linarith
    rw [ite_eq_right hij]
    have hin : ⟪u, x j - x i⟫_ℝ = t j - t i := by rw [inner_sub_right, ht]; simp only [height]; ring
    have h2 : 6 ≤ ‖x i - x j‖ := by
      have := real_inner_le_norm u (x j - x i)
      rw [hin, hu, one_mul, norm_sub_rev] at this
      linarith
    have h3 : 6 ≤ ‖x i - x j‖ / d i j := by
      rw [le_div_iff₀ (hd i j hij)]; nlinarith [hd1 i j, hd i j hij]
    nlinarith
  have h2 : 2 * 25 * (lo * cnt t 6) ≤ energy d x := by
    have e1 : lo * cnt t 6 = ∑ i, ∑ j, (if t i ≤ 0 then (1:ℝ) else 0) * (if 6 ≤ t j then 1 else 0) := by
      rw [hlo, cnt, Finset.sum_mul_sum]
    have e2 : lo * cnt t 6 = ∑ i, ∑ j, (if t j ≤ 0 then (1:ℝ) else 0) * (if 6 ≤ t i then 1 else 0) := by
      rw [e1, Finset.sum_comm]
    have : 2 * 25 * (lo * cnt t 6) = 25 * (lo * cnt t 6) + 25 * (lo * cnt t 6) := by ring
    rw [this]; nth_rewrite 1 [e1]; rw [e2]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    unfold energy
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hnn : (0:ℝ) ≤ (if i = j then (0:ℝ) else (‖x i - x j‖ / d i j - 1) ^ 2) := by
      split_ifs <;> positivity
    have hsw : (if j = i then (0:ℝ) else (‖x j - x i‖ / d j i - 1) ^ 2) =
        (if i = j then (0:ℝ) else (‖x i - x j‖ / d i j - 1) ^ 2) := by
      rw [norm_sub_rev, hsymm]; simp only [eq_comm]
    by_cases c1 : t i ≤ 0 ∧ 6 ≤ t j
    · have c2 : ¬ t j ≤ 0 := by intro h; linarith [c1.2]
      rw [ite_eq_left c1.1, ite_eq_left c1.2, ite_eq_right c2]
      linarith [key i j c1.1 c1.2]
    · have z1 : (if t i ≤ 0 then (1:ℝ) else 0) * (if 6 ≤ t j then 1 else 0) = 0 := by
        by_cases a : t i ≤ 0
        · have b : ¬ 6 ≤ t j := fun b => c1 ⟨a, b⟩
          simp [b]
        · simp [a]
      by_cases c2 : t j ≤ 0 ∧ 6 ≤ t i
      · rw [z1, ite_eq_left c2.1, ite_eq_left c2.2]
        have := key j i c2.1 c2.2
        rw [hsw] at this; linarith
      · have z2 : (if t j ≤ 0 then (1:ℝ) else 0) * (if 6 ≤ t i then 1 else 0) = 0 := by
          by_cases a : t j ≤ 0
          · have b : ¬ 6 ≤ t i := fun b => c2 ⟨a, b⟩
            simp [b]
          · simp [a]
        rw [z1, z2]; simpa using hnn
  have hc0 := cnt_nonneg t 6
  have h3 : 25 * (n * cnt t 6) ≤ n * n := by nlinarith
  rw [le_div_iff₀ (by norm_num)]
  have : n * (cnt t 6 * 25) ≤ n * n := by linarith
  exact le_of_mul_le_mul_left this hn0

/-- Halving at every step. -/
lemma chain {d : ι → ι → ℝ} (hsymm : ∀ i j, d i j = d j i)
    (hd : ∀ i j, i ≠ j → 0 < d i j) (hd1 : ∀ i j, d i j ≤ 1) {x : ι → E} (hopt : Optimal d x)
    {u : E} (hu : ‖u‖ = 1) {m : ℝ}
    (hmed : (Fintype.card ι : ℝ) ≤ 2 * ∑ i, if height u m x i ≤ 0 then (1:ℝ) else 0) (k : ℕ) :
    cnt (height u m x) (sk k) ≤ Fintype.card ι / 25 * (1 / 2) ^ k := by
  have h6 := cnt_six hd hsymm hd1 hopt hu hmed
  set t := height u m x with ht
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  rcases isEmpty_or_nonempty ι with he | he
  · simp [cnt, hn]
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · rw [pow_zero, mul_one, sk_zero]; exact (cnt_anti t (by norm_num)).trans h6
  have ihk := ih k (by omega)
  have hh := hk_pos k
  have hh4 := hk_le k
  have hs8 : 8 ≤ sk k := by rw [← sk_zero]; exact sk_mono (Nat.zero_le k)
  have hstep := compression hsymm hd hd1 hopt hu (m := m) (s := sk k) (h := hk k)
    (G := 7 / 2 * n * hk k) hh.le (by linarith) ?_
  · rw [← sk_succ, ← ht] at hstep
    set c' := cnt t (sk (k + 1))
    set c := cnt t (sk k)
    have hc' : 0 ≤ c' := cnt_nonneg _ _
    have h1 : n / 2 * c' * (2 * hk k * 7) ≤ c * (7 / 2 * n * hk k) := by
      refine le_trans ?_ hstep
      have a1 : n / 2 ≤ ∑ i, if t i ≤ 0 then (1:ℝ) else 0 := by linarith
      have a2 : 2 * hk k * 7 ≤ 2 * hk k * (sk k - 1) := by gcongr; linarith
      gcongr
    have hp : 0 < 7 * n * hk k := by positivity
    have h2 : c' * (7 * n * hk k) ≤ c / 2 * (7 * n * hk k) := by linarith
    have h3 := le_of_mul_le_mul_right h2 hp
    rw [pow_succ]; linarith
  · intro j hj I hI
    rcases k with _ | K
    · have hb : ∀ i, I i ≤ if 6 ≤ t i then (1:ℝ) else 0 := by
        intro i
        split_ifs with hc
        · exact (hI i).2.1
        · exact ((hI i).2.2.2 (by linarith [not_le.mp hc])).le
      calc ∑ i, I i ≤ cnt t 6 := Finset.sum_le_sum fun i _ => hb i
        _ ≤ n / 25 := h6
        _ ≤ 7 / 2 * n * hk 0 := by unfold hk; norm_num; linarith
    · set h := hk (K + 1) with hhdef
      have hb : ∀ i, I i ≤ (if sk K ≤ t i then (1:ℝ) else 0) +
          ∑ m ∈ range K, 4 * h / hk (m + 1) * (if sk m ≤ t i then (1:ℝ) else 0) +
          4 * h / hk 0 * (if 6 ≤ t i then (1:ℝ) else 0) := by
        intro i
        obtain ⟨i0, i1, i2, i3⟩ := hI i
        have n1 : (0:ℝ) ≤ if sk K ≤ t i then (1:ℝ) else 0 := by split_ifs <;> norm_num
        have n2 : ∀ m ∈ range K, (0:ℝ) ≤ 4 * h / hk (m + 1) * (if sk m ≤ t i then (1:ℝ) else 0) := by
          intro m _
          have := hk_pos (m + 1)
          split_ifs <;> positivity
        have n2' := Finset.sum_nonneg n2
        have n3 : (0:ℝ) ≤ 4 * h / hk 0 * (if 6 ≤ t i then (1:ℝ) else 0) := by
          have := hk_pos 0
          split_ifs <;> positivity
        have use : ∀ q, 0 < q → q ≤ t j - t i → I i ≤ 4 * h / q := by
          intro q hq hle
          rw [le_div_iff₀ hq]; nlinarith
        rcases le_or_gt (sk K) (t i) with c1 | c1
        · rw [ite_eq_left c1] at n1 ⊢; linarith
        rcases lt_or_ge (t i) 6 with c2 | c2
        · have := i3 (by linarith); linarith
        rcases lt_or_ge (t i) 8 with c3 | c3
        · have h0 := use (hk 0) (hk_pos 0) (by
            have a1 : sk 1 ≤ sk (K + 1) := sk_mono (by omega)
            have a2 : sk 1 = sk 0 + hk 0 := sk_succ 0
            rw [sk_zero] at a2; linarith)
          rw [ite_eq_left c2] at n3 ⊢; linarith
        · obtain ⟨m, hm, m1, m2⟩ := exists_level c3 K c1
          have h0 := use (hk (m + 1)) (hk_pos _) (by
            have a1 : sk (m + 1 + 1) ≤ sk (K + 1) := sk_mono (by omega)
            rw [sk_succ (m + 1)] at a1; linarith)
          have h1 := Finset.single_le_sum n2 (Finset.mem_range.mpr hm)
          rw [ite_eq_left m1, mul_one] at h1
          linarith
      have hsum : ∑ i, I i ≤ cnt t (sk K) + ∑ m ∈ range K, 4 * h / hk (m + 1) * cnt t (sk m) +
          4 * h / hk 0 * cnt t 6 := by
        refine (Finset.sum_le_sum fun i _ => hb i).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        rfl
      have b1 : cnt t (sk K) ≤ n / 25 * (16 / 3 * h) := by
        refine (ih K (by omega)).trans ?_
        have : (1 / 2 : ℝ) ^ K ≤ (3 / 4) ^ K :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) K
        have e : 16 / 3 * h = (3 / 4 : ℝ) ^ K := by rw [hhdef, hk, pow_succ]; ring
        rw [e]; gcongr
      have b2 : ∑ m ∈ range K, 4 * h / hk (m + 1) * cnt t (sk m) ≤ n / 25 * (64 * h) := by
        have : ∀ m ∈ range K, 4 * h / hk (m + 1) * cnt t (sk m) ≤
            n / 25 * (64 / 3 * h) * (2 / 3) ^ m := by
          intro m hm
          have a := ih m (by have := Finset.mem_range.mp hm; omega)
          have p := hk_pos (m + 1)
          calc _ ≤ 4 * h / hk (m + 1) * (n / 25 * (1 / 2) ^ m) := by gcongr
            _ = _ := by
              have e : (2 / 3 : ℝ) ^ m = (1 / 2) ^ m / (3 / 4) ^ m := by
                rw [← div_pow]; norm_num
              rw [e, hk, pow_succ]
              have : (3 / 4 : ℝ) ^ m ≠ 0 := by positivity
              field_simp
              ring
        refine (Finset.sum_le_sum this).trans ?_
        rw [← Finset.mul_sum]
        have := geom_le K
        have p : 0 ≤ n / 25 * (64 / 3 * h) := by positivity
        nlinarith
      have b3 : 4 * h / hk 0 * cnt t 6 ≤ n / 25 * (16 * h) := by
        have e : 4 * h / hk 0 = 16 * h := by unfold hk; norm_num; ring
        rw [e]
        calc _ ≤ 16 * h * (n / 25) := by gcongr
          _ = _ := by ring
      have : 0 < n * h := by positivity
      nlinarith

/-- All points lie below height `9`. -/
lemma height_lt {d : ι → ι → ℝ} (hsymm : ∀ i j, d i j = d j i)
    (hd : ∀ i j, i ≠ j → 0 < d i j) (hd1 : ∀ i j, d i j ≤ 1) {x : ι → E} (hopt : Optimal d x)
    {u : E} (hu : ‖u‖ = 1) {m : ℝ}
    (hmed : (Fintype.card ι : ℝ) ≤ 2 * ∑ i, if height u m x i ≤ 0 then (1:ℝ) else 0) (i : ι) :
    height u m x i < 9 := by
  obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / (Fintype.card ι + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have h1 := chain hsymm hd hd1 hopt hu hmed k
  by_contra hc
  have h2 : sk k ≤ height u m x i := by
    have : sk k ≤ 9 := by unfold sk; linarith [show (0:ℝ) ≤ (3 / 4) ^ k by positivity]
    linarith [not_lt.mp hc]
  have h3 : 1 ≤ cnt (height u m x) (sk k) := by
    have := Finset.single_le_sum (f := fun i => if sk k ≤ height u m x i then (1:ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    simp only [ite_eq_left h2] at this
    exact this
  rw [lt_div_iff₀ (by positivity)] at hk'
  have : (0:ℝ) ≤ (1 / 2) ^ k := by positivity
  nlinarith

/-- A median. -/
lemma exists_median [Nonempty ι] (t : ι → ℝ) : ∃ m : ℝ,
    (Fintype.card ι : ℝ) ≤ 2 * (∑ i, if t i ≤ m then (1:ℝ) else 0) ∧
    (Fintype.card ι : ℝ) ≤ 2 * (∑ i, if m ≤ t i then (1:ℝ) else 0) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  let f : ℝ → ℝ := fun m => ∑ i, if t i ≤ m then (1:ℝ) else 0
  let S := Finset.univ.filter fun i => n ≤ 2 * f (t i)
  have hSne : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have : f (t i) = n := by
      simp only [f]
      rw [Finset.sum_congr rfl fun j _ => ite_eq_left (hi j (Finset.mem_univ j))]
      simp [hn]
    rw [this]; have : 0 ≤ n := by positivity
    linarith
  obtain ⟨i, hiS, hi⟩ := Finset.exists_min_image S t hSne
  refine ⟨t i, (Finset.mem_filter.mp hiS).2, ?_⟩
  have hsum : (∑ j, if t i ≤ t j then (1:ℝ) else 0) + ∑ j, (if t j < t i then (1:ℝ) else 0) = n := by
    rw [← Finset.sum_add_distrib]
    have : ∀ j, ((if t i ≤ t j then (1:ℝ) else 0) + if t j < t i then (1:ℝ) else 0) = 1 := by
      intro j
      by_cases h : t i ≤ t j
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h]
    simp [this, hn]
  have hlow : 2 * ∑ j, (if t j < t i then (1:ℝ) else 0) ≤ n := by
    let L := Finset.univ.filter fun j => t j < t i
    rcases L.eq_empty_or_nonempty with hL | hL
    · have : ∀ j, ¬ t j < t i := fun j hj => by
        have : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        rw [hL] at this; simp at this
      simp only [this, ite_false, Finset.sum_const_zero, mul_zero]; positivity
    · obtain ⟨j, hjL, hj⟩ := Finset.exists_max_image L t hL
      have hjlt := (Finset.mem_filter.mp hjL).2
      have hjS : j ∉ S := fun h => by linarith [hi j h]
      have h1 : ¬ n ≤ 2 * f (t j) := fun h => hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2 : ∑ l, (if t l < t i then (1:ℝ) else 0) = f (t j) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h : t l < t i
        · rw [ite_eq_left h, ite_eq_left (hj l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (h'.trans_lt hjlt))]
      rw [h2]; linarith [not_le.mp h1]
  linarith

theorem diameter_one {d : ι → ι → ℝ} (hsymm : ∀ i j, d i j = d j i)
    (hd : ∀ i j, i ≠ j → 0 < d i j) (hd1 : ∀ i j, d i j ≤ 1) {x : ι → E} (hopt : Optimal d x)
    (i j : ι) : ‖x i - x j‖ < 18 := by
  by_cases h0 : x i - x j = 0
  · rw [h0]; simp
  have hp : 0 < ‖x i - x j‖ := norm_pos_iff.mpr h0
  set u : E := (‖x i - x j‖)⁻¹ • (x i - x j) with hu'
  have hu : ‖u‖ = 1 := by rw [hu', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, m1, m2⟩ := exists_median fun i => ⟪u, x i⟫_ℝ
  have h1 := height_lt hsymm hd hd1 hopt hu (m := m) (by
    refine m1.trans (le_of_eq ?_); simp only [height, sub_nonpos]) i
  have h2 := height_lt hsymm hd hd1 hopt (u := -u) (by rw [norm_neg, hu]) (m := -m) (by
    refine m2.trans (le_of_eq ?_)
    simp only [height, inner_neg_left, sub_neg_eq_add, neg_add_nonpos_iff]) j
  have h3 : ⟪u, x i - x j⟫_ℝ = ‖x i - x j‖ := by
    rw [hu', real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
  rw [inner_sub_right] at h3
  simp only [height, inner_neg_left] at h1 h2
  linarith

/-- **Main theorem.** For any symmetric positive dissimilarities `d ≤ D`, every optimal layout in
any real inner product space has all pairwise distances below `18 D`. -/
theorem diameter_lt {d : ι → ι → ℝ} {D : ℝ} (hD : 0 < D) (hsymm : ∀ i j, d i j = d j i)
    (hd : ∀ i j, i ≠ j → 0 < d i j) (hdD : ∀ i j, d i j ≤ D) {x : ι → E} (hopt : Optimal d x)
    (i j : ι) : ‖x i - x j‖ < 18 * D := by
  have hen : ∀ y : ι → E, energy (fun i j => d i j / D) (fun i => D⁻¹ • y i) = energy d y := by
    intro y
    unfold energy
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij, ite_eq_right hij, ← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hD]
      have := (hd i j hij).ne'
      congr 2; field_simp
  have hopt' : Optimal (fun i j => d i j / D) (fun i => D⁻¹ • x i) := by
    intro y
    have h1 := hen fun i => D • y i
    simp only [inv_smul_smul₀ hD.ne'] at h1
    rw [hen, h1]; exact hopt _
  have h := diameter_one (fun i j => by simp only [hsymm]) (fun i j hij => div_pos (hd i j hij) hD)
    (fun i j => (div_le_one hD).mpr (hdD i j)) hopt' i j
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hD, inv_mul_lt_iff₀ hD] at h
  linarith

/-- The Kamada–Kawai objective of a graph, as in the paper: a sum over pairs `i < j`. -/
noncomputable def kamadaKawai {n r : ℕ} (G : SimpleGraph (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (‖x i - x j‖ / G.dist i j - 1) ^ 2

lemma energy_eq {n r : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → EuclideanSpace ℝ (Fin r)) :
    energy (fun i j => (G.dist i j : ℝ)) x = 2 * kamadaKawai G x := by
  have h1 : energy (fun i j => (G.dist i j : ℝ)) x =
      ∑ i, ∑ j, ((if i < j then (‖x i - x j‖ / G.dist i j - 1) ^ 2 else 0) +
        if j < i then (‖x j - x i‖ / G.dist j i - 1) ^ 2 else 0) := by
    unfold energy
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt, norm_sub_rev (x j), SimpleGraph.dist_comm (u := j)]
  rw [h1]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then (‖x j - x i‖ / G.dist j i - 1) ^ 2 else 0)]
  simp only [kamadaKawai, Finset.sum_filter]
  ring

/-- **Graph version.** If `G` is a connected graph, every layout in `ℝ^r` minimizing the
Kamada–Kawai objective has diameter at most `18 · diam G`. -/
theorem graph_layout_diameter {n r : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (x : Fin n → EuclideanSpace ℝ (Fin r)) 
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin r), kamadaKawai G x ≤ kamadaKawai G y)
    (i j : Fin n) : ‖x i - x j‖ ≤ 18 * G.diam := by
  have : Nonempty (Fin n) := ⟨i⟩
  by_cases hij : i = j
  · subst hij; simp
  have hle : ∀ a b, G.dist a b ≤ G.diam := fun a b =>
    SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hG)
  have hpos : ∀ a b, a ≠ b → 0 < G.dist a b := fun a b hab => hG.pos_dist_of_ne hab
  have hD : 0 < G.diam := (hpos i j hij).trans_le (hle i j)
  refine (diameter_lt (d := fun a b => (G.dist a b : ℝ)) (by exact_mod_cast hD)
    (fun a b => by rw [SimpleGraph.dist_comm]) (fun a b hab => by exact_mod_cast hpos a b hab)
    (fun a b => by exact_mod_cast hle a b) (fun y => ?_) i j).le
  rw [energy_eq, energy_eq]
  linarith [hopt y]

end LayoutDiameter

#print axioms LayoutDiameter.diameter_lt
#print axioms LayoutDiameter.graph_layout_diameter
