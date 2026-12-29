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

open Finset
namespace TwoD
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- sums over a cluster around its mean -/
lemma var_id (A : Finset ι) (x : ι → ℝ) (μ : ℝ) (hμ : ∑ a ∈ A, x a = #A * μ) (s : ℝ) :
    ∑ a ∈ A, (s - x a) ^ 2 = #A * (s - μ) ^ 2 + ∑ a ∈ A, (x a - μ) ^ 2 := by
  have h : ∀ a, (s - x a)^2 = (s-μ)^2 + 2*(s-μ)*μ - 2*(s-μ)*x a + (x a - μ)^2 := fun a => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hμ, Finset.sum_const, nsmul_eq_mul]
  ring

lemma abs_dev (A : Finset ι) (x : ι → ℝ) (μ δ : ℝ) (hδ : 0 ≤ δ)
    (hV : ∑ a ∈ A, (x a - μ) ^ 2 ≤ #A * δ ^ 2) : ∑ a ∈ A, |x a - μ| ≤ #A * δ := by
  have h := sq_sum_le_card_mul_sum_sq (s := A) (f := fun a => |x a - μ|)
  simp only [sq_abs] at h
  have h2 : (∑ a ∈ A, |x a - μ|) ^ 2 ≤ (#A * δ) ^ 2 := by
    refine h.trans ?_
    calc _ ≤ (#A:ℝ) * (#A * δ^2) := by gcongr
      _ = _ := by ring
  exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2

/-- cluster cost versus the cost of a point mass at the mean -/
lemma cluster_cost (A : Finset ι) (x : ι → ℝ) (μ δ α : ℝ) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hμ : ∑ a ∈ A, x a = #A * μ) (hV : ∑ a ∈ A, (x a - μ) ^ 2 ≤ #A * δ ^ 2) (s : ℝ) :
    ∑ a ∈ A, (|s - x a| / α - 1) ^ 2 ≤
        #A * (|s - μ| / α - 1) ^ 2 + (∑ a ∈ A, (x a - μ) ^ 2) / α ^ 2 ∧
    #A * (|s - μ| / α - 1) ^ 2 + (∑ a ∈ A, (x a - μ) ^ 2) / α ^ 2 - 2 * #A * δ / α ≤
      ∑ a ∈ A, (|s - x a| / α - 1) ^ 2 := by
  have e : ∑ a ∈ A, (|s - x a| / α - 1) ^ 2 =
      (#A * (s - μ) ^ 2 + ∑ a ∈ A, (x a - μ) ^ 2) / α^2 - 2 / α * ∑ a ∈ A, |s - x a| + #A := by
    rw [← var_id A x μ hμ s, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [show (#A:ℝ) = ∑ a ∈ A, (1:ℝ) by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sq_abs (s - x a)]; field_simp; ring
  have e2 : #A * (|s - μ| / α - 1) ^ 2 = #A * (s - μ)^2 / α^2 - 2/α * (#A * |s - μ|) + #A := by
    rw [← sq_abs (s - μ)]; field_simp; ring
  have lo : #A * |s - μ| ≤ ∑ a ∈ A, |s - x a| := by
    have : #A * (s - μ) = ∑ a ∈ A, (s - x a) := by
      rw [Finset.sum_sub_distrib, hμ]; simp; ring
    calc (#A:ℝ) * |s - μ| = |∑ a ∈ A, (s - x a)| := by rw [← this, abs_mul, Nat.abs_cast]
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
  have hi : ∑ a ∈ A, |s - x a| ≤ #A * |s - μ| + #A * δ := by
    calc _ ≤ ∑ a ∈ A, (|s - μ| + |x a - μ|) := Finset.sum_le_sum fun a _ => by
          have := abs_sub (s - μ) (x a - μ); rwa [show s - μ - (x a - μ) = s - x a by ring] at this
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          linarith [abs_dev A x μ δ hδ hV]
  have h2 : 0 < 2 / α := by positivity
  have m1 := mul_le_mul_of_nonneg_left lo h2.le
  have m2 := mul_le_mul_of_nonneg_left hi h2.le
  rw [e, e2, add_div]
  constructor
  · linarith
  · have : 2 * #A * δ / α = 2/α * (#A * δ) := by ring
    rw [this]; linarith

/-- The upper light point settles above 1.13. -/
lemma phi_up {Δ r : ℝ} (h1 : 0.9949 ≤ Δ) (h2 : Δ ≤ 0.9951)
    (h : (|r - Δ| / (3/10) - 1) ^ 2 + 10 * (|r| / 1 - 1) ^ 2 ≤
      (|1.155 - Δ| / (3/10) - 1) ^ 2 + 10 * (|1.155| / 1 - 1) ^ 2 + 0.01) : 1.13 < r := by
  by_contra hr
  push Not at hr
  rw [abs_of_pos (by linarith : (0:ℝ) < 1.155 - Δ), abs_of_pos (by norm_num : (0:ℝ) < 1.155)] at h
  have hv : ((1.155 - Δ) / (3/10) - 1) ^ 2 + 10 * ((1.155:ℝ) / 1 - 1) ^ 2 + 0.01 ≤ 0.4685 := by
    nlinarith
  have h := h.trans hv
  rcases le_total 0 (r - Δ) with a | a
  · rw [abs_of_nonneg a, abs_of_nonneg (by linarith : 0 ≤ r)] at h
    nlinarith
  · rw [abs_of_nonpos a] at h
    rcases le_total 0 r with b | b
    · rw [abs_of_nonneg b] at h
      nlinarith [sq_nonneg (r - 0.835)]
    · rw [abs_of_nonpos b] at h
      nlinarith [sq_nonneg (r + 0.6)]

/-- The lower light point settles below -0.87. -/
lemma phi_dn {Δ r : ℝ} (h1 : 0.9949 ≤ Δ) (h2 : Δ ≤ 0.9951)
    (h : (|r - Δ| / 1 - 1) ^ 2 + 10 * (|r| / 0.995 - 1) ^ 2 ≤
      (|-0.906 - Δ| / 1 - 1) ^ 2 + 10 * (|-0.906| / 0.995 - 1) ^ 2 + 0.01) : r < -0.87 := by
  by_contra hr
  push Not at hr
  rw [abs_of_neg (by linarith : -0.906 - Δ < (0:ℝ)), abs_of_neg (by norm_num : (-0.906:ℝ) < 0)] at h
  have hv : (-(-0.906 - Δ) / 1 - 1) ^ 2 + 10 * (-(-0.906:ℝ) / 0.995 - 1) ^ 2 + 0.01 ≤ 0.9032 := by
    nlinarith
  have h := h.trans hv
  have gen : ∀ u v : ℝ, 0.9999 ≤ v - u → u ^ 2 + 10 / 0.995 ^ 2 * v ^ 2 ≤ 0.9032 → False := by
    intro u v h1 h2
    have h3 : (0.9999:ℝ)^2 ≤ (v - u)^2 := pow_le_pow_left₀ (by norm_num) h1 2
    have h4 := sq_nonneg (u + 10 / 0.995^2 * v)
    norm_num at h2 h3 h4
    nlinarith
  rcases le_total 0 (r - Δ) with a | a
  · rw [abs_of_nonneg a, abs_of_nonneg (by linarith : 0 ≤ r)] at h
    refine gen (r - Δ - 1) (r - 0.995) (by linarith) (le_trans (le_of_eq ?_) h)
    ring
  · rw [abs_of_nonpos a] at h
    rcases le_total 0 r with b | b
    · rw [abs_of_nonneg b] at h
      -- here the first centre is `Δ - 1`, below the second
      refine gen (-(r - (Δ - 1))) (0.995 - r) ?_ ?_
      · linarith
      · refine le_trans (le_of_eq ?_) h
        ring
    · rw [abs_of_nonpos b] at h
      obtain ⟨t, rfl⟩ : ∃ t, r = t - 0.87 := ⟨r + 0.87, by ring⟩
      have ht : 0 ≤ t := by linarith
      have m1 := mul_nonneg ht (by linarith : 0 ≤ 0.9951 - Δ)
      norm_num at h m1 ⊢
      nlinarith [sq_nonneg t, mul_nonneg (by linarith : 0 ≤ Δ - 0.9949) (by linarith : 0 ≤ Δ + 0.9)]
end TwoD

namespace TwoD
open LayoutDiameter
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- cost of the ordered pair `(i,j)` -/
noncomputable def pc (d : ι → ι → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  if i = j then 0 else (|x i - x j| / d i j - 1) ^ 2

lemma energy_pc (d : ι → ι → ℝ) (x : ι → ℝ) : energy d x = ∑ i, ∑ j, pc d x i j := by
  simp only [energy, pc, Real.norm_eq_abs]

lemma pc_nonneg (d : ι → ι → ℝ) (x : ι → ℝ) (i j : ι) : 0 ≤ pc d x i j := by
  unfold pc; split_ifs <;> positivity

lemma pc_symm {d : ι → ι → ℝ} (hs : ∀ i j, d i j = d j i) (x : ι → ℝ) (i j : ι) :
    pc d x i j = pc d x j i := by
  unfold pc
  by_cases h : i = j
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), hs i j, abs_sub_comm]

/-- energy split at one vertex -/
lemma split_vertex (c : ι → ι → ℝ) (hs : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0) (g : ι) :
    ∑ i, ∑ j, c i j =
      ∑ i ∈ univ.erase g, ∑ j ∈ univ.erase g, c i j + 2 * ∑ j ∈ univ.erase g, c g j := by
  rw [← Finset.add_sum_erase _ _ (mem_univ g)]
  have h1 : ∑ j, c g j = ∑ j ∈ univ.erase g, c g j := by
    rw [← Finset.add_sum_erase _ _ (mem_univ g), h0, zero_add]
  have h2 : ∀ i, ∑ j, c i j = c g i + ∑ j ∈ univ.erase g, c i j := by
    intro i; rw [← Finset.add_sum_erase _ _ (mem_univ g), hs i g]
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib]
  ring

/-- best response of a single vertex -/
lemma response {d : ι → ι → ℝ} (hs : ∀ i j, d i j = d j i) {x : ι → ℝ} (hopt : Optimal d x)
    (g : ι) (s : ℝ) :
    ∑ j ∈ univ.erase g, (|x g - x j| / d g j - 1) ^ 2 ≤
      ∑ j ∈ univ.erase g, (|s - x j| / d g j - 1) ^ 2 := by
  have h := hopt (Function.update x g s)
  rw [energy_pc, energy_pc, split_vertex _ (pc_symm hs x) (fun i => by simp [pc]) g,
    split_vertex _ (pc_symm hs _) (fun i => by simp [pc]) g] at h
  have e1 : ∑ i ∈ univ.erase g, ∑ j ∈ univ.erase g, pc d (Function.update x g s) i j =
      ∑ i ∈ univ.erase g, ∑ j ∈ univ.erase g, pc d x i j := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp [pc, Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have e2 : ∀ y : ι → ℝ, ∑ j ∈ univ.erase g, pc d y g j =
      ∑ j ∈ univ.erase g, (|y g - y j| / d g j - 1) ^ 2 := fun y =>
    Finset.sum_congr rfl fun j hj => by simp [pc, (Finset.ne_of_mem_erase hj).symm]
  have e3 : ∑ j ∈ univ.erase g, pc d (Function.update x g s) g j =
      ∑ j ∈ univ.erase g, (|s - x j| / d g j - 1) ^ 2 := by
    rw [e2]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e1, e2, e3] at h
  linarith

/-- the energy of an optimal layout is at most `n²` -/
lemma energy_le_card {d : ι → ι → ℝ} {x : ι → ℝ} (hopt : Optimal d x) :
    energy d x ≤ (Fintype.card ι : ℝ) ^ 2 := by
  refine (hopt fun _ => 0).trans ?_
  rw [energy_pc]
  calc _ ≤ ∑ _i : ι, ∑ _j : ι, (1:ℝ) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        unfold pc; split_ifs <;> simp
    _ = _ := by simp; ring

lemma block_le (d : ι → ι → ℝ) (x : ι → ℝ) (P Q : Finset ι) :
    ∑ i ∈ P, ∑ j ∈ Q, pc d x i j ≤ energy d x := by
  rw [energy_pc]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (subset_univ Q)
    fun j _ _ => pc_nonneg d x i j).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ P)
    fun i _ _ => Finset.sum_nonneg fun j _ => pc_nonneg d x i j

/-- a clique with tiny distances has tiny variance -/
lemma cluster_var {d : ι → ι → ℝ} {x : ι → ℝ} (A : Finset ι) {ε M : ℝ} (hε : 0 < ε)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → d i j = ε) (hE : energy d x ≤ M) {μ : ℝ}
    (hμ : ∑ a ∈ A, x a = #A * μ) :
    #A * ∑ a ∈ A, (x a - μ) ^ 2 ≤ ε ^ 2 * (M + (#A : ℝ) ^ 2) := by
  have h1 : ∑ i ∈ A, ∑ j ∈ A, (x i - x j) ^ 2 = 2 * (#A * ∑ a ∈ A, (x a - μ) ^ 2) := by
    rw [Finset.sum_congr rfl fun i _ => var_id A x μ hμ (x i), Finset.sum_add_distrib,
      ← Finset.mul_sum]; simp; ring
  have h2 : ∀ i ∈ A, ∀ j ∈ A, (x i - x j) ^ 2 ≤ 2 * ε ^ 2 * (pc d x i j + 1) := by
    intro i hi j hj
    by_cases h : i = j
    · subst h; have := pc_nonneg d x i i; simp; positivity
    · rw [pc, if_neg h, hd i hi j hj h, ← sq_abs (x i - x j)]
      obtain ⟨t, ht⟩ : ∃ t, |x i - x j| = ε * t := ⟨|x i - x j| / ε, by field_simp⟩
      rw [ht, mul_div_cancel_left₀ _ hε.ne', mul_pow]
      have : 0 ≤ ε^2 * (t-2)^2 := by positivity
      nlinarith
  have h3 := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (h2 i hi)
  have h4 : ∑ i ∈ A, ∑ j ∈ A, 2 * ε ^ 2 * (pc d x i j + 1) =
      2 * ε ^ 2 * (∑ i ∈ A, ∑ j ∈ A, pc d x i j + (#A:ℝ)^2) := by
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; ring
  rw [h1, h4] at h3
  have h5 := (block_le d x A A).trans hE
  have h6 : 0 ≤ 2 * ε^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h5 h6]
end TwoD

namespace TwoD
open LayoutDiameter
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- block sums of the energy -/
noncomputable def bl (d : ι → ι → ℝ) (x : ι → ℝ) (P Q : Finset ι) : ℝ :=
  ∑ i ∈ P, ∑ j ∈ Q, pc d x i j

lemma bl_nonneg (d : ι → ι → ℝ) (x : ι → ℝ) (P Q : Finset ι) : 0 ≤ bl d x P Q :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pc_nonneg d x i j

lemma bl_symm {d : ι → ι → ℝ} (hs : ∀ i j, d i j = d j i) (x : ι → ℝ) (P Q : Finset ι) :
    bl d x P Q = bl d x Q P := by
  unfold bl; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => pc_symm hs x _ _

lemma sum3 (A B : Finset ι) (hAB : Disjoint A B) (f : ι → ℝ) :
    ∑ i, f i = ∑ i ∈ A, f i + ∑ i ∈ B, f i + ∑ i ∈ (A ∪ B)ᶜ, f i := by
  rw [← Finset.sum_union hAB, Finset.sum_add_sum_compl]

lemma energy3 {d : ι → ι → ℝ} (hs : ∀ i j, d i j = d j i) (x : ι → ℝ) (A B : Finset ι)
    (hAB : Disjoint A B) :
    bl d x A A + bl d x B B + 2 * bl d x A B ≤ energy d x ∧
    energy d x ≤ bl d x A A + bl d x B B + 2 * bl d x A B +
      2 * ∑ i ∈ (A ∪ B)ᶜ, ∑ j, pc d x i j := by
  set R := (A ∪ B)ᶜ with hR
  have key : energy d x = bl d x A A + bl d x B B + 2 * bl d x A B +
      2 * (bl d x R A + bl d x R B) + bl d x R R := by
    rw [energy_pc, sum3 A B hAB]
    simp_rw [sum3 A B hAB (fun j => pc d x _ j), Finset.sum_add_distrib]
    have e1 := bl_symm hs x A B
    have e2 := bl_symm hs x R A
    have e3 := bl_symm hs x R B
    unfold bl at *
    linarith
  have key2 : ∑ i ∈ R, ∑ j, pc d x i j = bl d x R A + bl d x R B + bl d x R R := by
    simp_rw [sum3 A B hAB (fun j => pc d x _ j), Finset.sum_add_distrib]; rfl
  rw [key, key2]
  have := bl_nonneg d x R A; have := bl_nonneg d x R B; have := bl_nonneg d x R R
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
/-- The two big cliques form a stick of the right length. -/
lemma frame {d : ι → ι → ℝ} (hs : ∀ i j, d i j = d j i) {x : ι → ℝ} (hopt : Optimal d x)
    {A B : Finset ι} (hAB : Disjoint A B) {N ε L : ℝ} (hN : 0 < N) (hA : #A = N) (hB : #B = 10 * N)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 6) (hL : 0.99 ≤ L) (hL1 : L ≤ 1)
    (hd : ∀ i j, i ≠ j → ε ≤ d i j)
    (hdA : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → d i j = ε) (hdB : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → d i j = ε)
    (hdAB : ∀ i ∈ A, ∀ j ∈ B, d i j = L)
    (hR : (#(A ∪ B)ᶜ : ℝ) ≤ ε ^ 2 * N / 10 ^ 11) :
    ∃ μ ν : ℝ, ∑ a ∈ A, x a = #A * μ ∧ ∑ b ∈ B, x b = #B * ν ∧
      ∑ a ∈ A, (x a - μ) ^ 2 ≤ 145 * ε ^ 2 * N ∧ ∑ b ∈ B, (x b - ν) ^ 2 ≤ 25 * ε ^ 2 * N ∧
      (|μ - ν| - L) ^ 2 ≤ 1 / 10 ^ 8 := by
  have hε2 : ε ^ 2 ≤ 1 / 10 ^ 12 := by nlinarith
  have hε20 : 0 < ε ^ 2 := by positivity
  have hcard : (Fintype.card ι : ℝ) = 11 * N + #(A ∪ B)ᶜ := by
    rw [← Finset.card_add_card_compl (A ∪ B), Finset.card_union_of_disjoint hAB]; push_cast
    rw [hA, hB]; ring
  have hRN : (#(A ∪ B)ᶜ : ℝ) ≤ N := by nlinarith
  have hE : energy d x ≤ 144 * N ^ 2 := by
    refine (energy_le_card hopt).trans ?_
    rw [hcard]
    have : (0:ℝ) ≤ #(A ∪ B)ᶜ := by positivity
    nlinarith
  refine ⟨(∑ a ∈ A, x a) / N, (∑ b ∈ B, x b) / (10 * N), by rw [hA]; field_simp,
    by rw [hB]; field_simp, ?_⟩
  set μ := (∑ a ∈ A, x a) / N with hμd
  set ν := (∑ b ∈ B, x b) / (10 * N) with hνd
  have hμ : ∑ a ∈ A, x a = #A * μ := by rw [hA, hμd]; field_simp
  have hν : ∑ b ∈ B, x b = #B * ν := by rw [hB, hνd]; field_simp
  have vA := cluster_var A hε hdA hE hμ
  have vB := cluster_var B hε hdB hE hν
  rw [hA] at vA; rw [hB] at vB
  set VA := ∑ a ∈ A, (x a - μ) ^ 2 with hVA
  set VB := ∑ b ∈ B, (x b - ν) ^ 2 with hVB
  have hVA0 : 0 ≤ VA := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hVB0 : 0 ≤ VB := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bA : VA ≤ 145 * ε ^ 2 * N := by
    refine le_of_mul_le_mul_left ?_ hN; linarith
  have bB : VB ≤ 25 * ε ^ 2 * N := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 10 * N)
    have : 0 ≤ ε^2 * N^2 := by positivity
    linarith
  refine ⟨bA, bB, ?_⟩
  have zA : ∑ a ∈ A, (x a - μ) = 0 := by
    rw [Finset.sum_sub_distrib, hμ]; simp
  have zB : ∑ b ∈ B, (x b - ν) = 0 := by
    rw [Finset.sum_sub_distrib, hν]; simp
  have cross : ∑ a ∈ A, ∑ b ∈ B, ((x a - μ) - (x b - ν)) ^ 2 = 10 * N * VA + N * VB := by
    have : ∀ a, ∑ b ∈ B, ((x a - μ) - (x b - ν)) ^ 2 =
        10 * N * (x a - μ)^2 + VB := by
      intro a
      have h : ∀ b, ((x a - μ) - (x b - ν)) ^ 2 =
        (x a - μ)^2 - 2 * (x a - μ) * (x b - ν) + (x b - ν)^2 := fun b => by ring
      simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, zB]
      simp [hB, hVB]
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]; simp [hA, hVA]
  -- the comparison layout
  let y : ι → ℝ := fun i => if i ∈ A then x i - μ + L else if i ∈ B then x i - ν else 0
  have yA : ∀ i ∈ A, y i = x i - μ + L := fun i hi => by simp [y, hi]
  have yB : ∀ i ∈ B, y i = x i - ν := fun i hi => by
    have : i ∉ A := fun h => (Finset.disjoint_left.mp hAB h hi)
    simp [y, hi, this]
  have yR : ∀ i ∈ (A ∪ B)ᶜ, y i = 0 := fun i hi => by
    simp only [Finset.mem_compl, Finset.mem_union, not_or] at hi; simp [y, hi]
  have eAA : bl d y A A = bl d x A A := Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => by
      unfold pc; rw [yA i hi, yA j hj, show x i - μ + L - (x j - μ + L) = x i - x j by ring]
  have eBB : bl d y B B = bl d x B B := Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => by
      unfold pc; rw [yB i hi, yB j hj, show x i - ν - (x j - ν) = x i - x j by ring]
  have nAB : ∀ i ∈ A, ∀ j ∈ B, i ≠ j := fun i hi j hj h =>
    Finset.disjoint_left.mp hAB hi (h ▸ hj)
  have hL0 : 0 < L := by linarith
  have eAB : bl d y A B ≤ (10 * N * VA + N * VB) / L ^ 2 := by
    rw [← cross, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [pc, if_neg (nAB i hi j hj), hdAB i hi j hj, yA i hi, yB j hj,
      show |x i - μ + L - (x j - ν)| / L - 1 = (|x i - μ + L - (x j - ν)| - L) / L by field_simp,
      div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [sq_le_sq]
    have := abs_abs_sub_abs_le_abs_sub (x i - μ + L - (x j - ν)) L
    rw [abs_of_pos hL0] at this
    refine this.trans (le_of_eq ?_); congr 1; ring
  have eR : ∀ i ∈ (A ∪ B)ᶜ, ∑ j, pc d y i j ≤ 3 * N / ε ^ 2 := by
    intro i hi
    have h1 : ∀ j, pc d y i j ≤ 2 / ε ^ 2 * y j ^ 2 + 2 := by
      intro j
      by_cases h : i = j
      · simp [pc, h]; positivity
      · rw [pc, if_neg h, yR i hi, zero_sub, abs_neg]
        have hdp : 0 < d i j := hε.trans_le (hd i j h)
        have h2 : |y j| / d i j ≤ |y j| / ε := by gcongr; exact hd i j h
        have h3 : 0 ≤ |y j| / d i j := by positivity
        have h4 : (|y j| / d i j) ^ 2 ≤ (|y j| / ε) ^ 2 := pow_le_pow_left₀ h3 h2 2
        rw [div_pow |y j| ε, sq_abs] at h4
        have : 2 / ε ^ 2 * y j ^ 2 = 2 * (y j ^ 2 / ε ^ 2) := by ring
        rw [this]
        nlinarith [sq_nonneg (|y j| / d i j + 1)]
    have h5 : ∑ j, y j ^ 2 = VA + N * L ^ 2 + VB := by
      rw [sum3 A B hAB, Finset.sum_congr rfl fun j hj => by rw [yA j hj],
        Finset.sum_congr (s₁ := B) rfl fun j hj => by rw [yB j hj],
        Finset.sum_congr (s₁ := (A ∪ B)ᶜ) rfl fun j hj => by rw [yR j hj]]
      have h : ∀ j, (x j - μ + L)^2 = (x j - μ)^2 + 2 * L * (x j - μ) + L^2 := fun j => by ring
      simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, zA]
      simp [hA, hVA, hVB]
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h5]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [div_mul_eq_mul_div, div_add' _ _ _ hε20.ne', div_le_div_iff_of_pos_right hε20]
    have q0 : L ^ 2 ≤ 1 := pow_le_one₀ hL0.le hL1
    have q1 : N * L^2 ≤ N := mul_le_of_le_one_right hN.le q0
    have q2 : ε^2 * N ≤ 1/10^12 * N := by gcongr
    have q3 : (11 * N + (#(A ∪ B)ᶜ : ℝ)) * ε ^ 2 ≤ 12 * N * ε ^ 2 := by gcongr; linarith
    linarith
  have hc1 := (energy3 hs x A B hAB).1
  have hc2 := (energy3 hs y A B hAB).2
  have hcR : ∑ i ∈ (A ∪ B)ᶜ, ∑ j, pc d y i j ≤ 3 * N ^ 2 / 10 ^ 11 := by
    refine (Finset.sum_le_sum eR).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ ε ^ 2 * N / 10 ^ 11 * (3 * N / ε ^ 2) := by gcongr
      _ = _ := by field_simp
  have hc3 := hopt y
  rw [eAA, eBB] at hc2
  have eAB' : (10 * N * VA + N * VB) / L ^ 2 ≤ 1600 / 10 ^ 12 * N ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 10 * N * VA + N * VB ≤ 1475 * ε^2 * N^2 := by nlinarith
    have h2 : 1475 * ε^2 * N^2 ≤ 1475 * (1/10^12) * N^2 := by gcongr
    have h3 : 0.98 ≤ L^2 := by nlinarith
    have h4 : 1600 / 10 ^ 12 * N ^ 2 * 0.98 ≤ 1600 / 10 ^ 12 * N ^ 2 * L^2 := by gcongr
    have : 0 ≤ N^2 := by positivity
    linarith
  have main : bl d x A B ≤ 1700 / 10 ^ 12 * N ^ 2 := by
    have : 0 ≤ N^2 := by positivity
    linarith
  -- from the block cost to the distance of the means
  have pt : ∀ i ∈ A, ∀ j ∈ B, (|μ - ν| - L) ^ 2 ≤
      2 * pc d x i j + 2 * ((x i - μ) - (x j - ν)) ^ 2 := by
    intro i hi j hj
    rw [pc, if_neg (nAB i hi j hj), hdAB i hi j hj]
    have h1 : (|x i - x j| - L) ^ 2 ≤ (|x i - x j| / L - 1) ^ 2 := by
      have : |x i - x j| - L = L * (|x i - x j| / L - 1) := by field_simp
      rw [this, mul_pow]
      have : L^2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (|x i - x j| / L - 1)]
    have h2 : (|μ - ν| - |x i - x j|) ^ 2 ≤ ((x i - μ) - (x j - ν)) ^ 2 := by
      rw [sq_le_sq]
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
      rw [← abs_neg]; congr 1; ring
    nlinarith [sq_nonneg ((|x i - x j| - L) - (|μ - ν| - |x i - x j|))]
  have fin := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (pt i hi)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at fin
  rw [cross] at fin
  simp only [Finset.sum_const, nsmul_eq_mul, hA, hB] at fin
  change _ ≤ 2 * bl d x A B + _ at fin
  have h1 : 10 * N * VA + N * VB ≤ 1475 * ε^2 * N^2 := by nlinarith
  have h2 : 1475 * ε^2 * N^2 ≤ 1475 * (1/10^12) * N^2 := by gcongr
  have hN2 : 0 < N ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 10 * N ^ 2)
  nlinarith
end TwoD

namespace TwoD
open LayoutDiameter
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000 in
/-- A light vertex nearly minimizes the cost against two point masses. -/
lemma settle {d : ι → ι → ℝ} (hs : ∀ i j, d i j = d j i) {x : ι → ℝ} (hopt : Optimal d x)
    {A B : Finset ι} (hAB : Disjoint A B) {N ε : ℝ} (hN : 0 < N) (hA : #A = N) (hB : #B = 10 * N)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 6)
    (hd : ∀ i j, i ≠ j → ε ≤ d i j) (hd1 : ∀ i j, d i j ≤ 1)
    (hR : (#(A ∪ B)ᶜ : ℝ) ≤ ε ^ 2 * N / 10 ^ 11)
    {μ ν : ℝ} (hμ : ∑ a ∈ A, x a = #A * μ) (hν : ∑ b ∈ B, x b = #B * ν)
    (vA : ∑ a ∈ A, (x a - μ) ^ 2 ≤ 145 * ε ^ 2 * N) (vB : ∑ b ∈ B, (x b - ν) ^ 2 ≤ 25 * ε ^ 2 * N)
    {g : ι} (hg : g ∉ A ∪ B) {α β : ℝ} (hα : 3 / 10 ≤ α) (hβ : 3 / 10 ≤ β)
    (dA : ∀ a ∈ A, d g a = α) (dB : ∀ b ∈ B, d g b = β) {s : ℝ} (hs2 : |s - ν| ≤ 2) :
    (|x g - μ| / α - 1) ^ 2 + 10 * (|x g - ν| / β - 1) ^ 2 ≤
      (|s - μ| / α - 1) ^ 2 + 10 * (|s - ν| / β - 1) ^ 2 + 0.01 := by
  have hgA : g ∉ A := fun h => hg (Finset.mem_union_left _ h)
  have hgB : g ∉ B := fun h => hg (Finset.mem_union_right _ h)
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have r := response hs hopt g s
  have sp : univ.erase g = (A ∪ B) ∪ (A ∪ B)ᶜ.erase g := by
    ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_compl]
    constructor
    · intro h; by_cases h2 : i ∈ A ∨ i ∈ B
      · exact Or.inl h2
      · exact Or.inr ⟨h, h2⟩
    · rintro (h | h)
      · rintro rfl; exact hg (Finset.mem_union.mpr h)
      · exact h.1
  have dj : Disjoint (A ∪ B) ((A ∪ B)ᶜ.erase g) :=
    Finset.disjoint_left.mpr fun i h h2 => (Finset.mem_compl.mp (Finset.mem_of_mem_erase h2)) h
  have ssum : ∀ t : ℝ, ∑ j ∈ univ.erase g, (|t - x j| / d g j - 1) ^ 2 =
      ∑ a ∈ A, (|t - x a| / α - 1) ^ 2 + ∑ b ∈ B, (|t - x b| / β - 1) ^ 2 +
        ∑ j ∈ (A ∪ B)ᶜ.erase g, (|t - x j| / d g j - 1) ^ 2 := by
    intro t
    rw [sp, Finset.sum_union dj, Finset.sum_union hAB]
    congr 2
    · exact Finset.sum_congr rfl fun a ha => by rw [dA a ha]
    · exact Finset.sum_congr rfl fun b hb => by rw [dB b hb]
  rw [ssum, ssum] at r
  have hB0 : (0:ℝ) < #B := by rw [hB]; positivity
  have far : ∀ j, |s - x j| ≤ 20 := by
    intro j
    have h1 : |∑ b ∈ B, (x b - x j)| ≤ ∑ _b ∈ B, (18:ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun b _ => by
        have := diameter_lt (d := d) one_pos hs (fun i j h => hε.trans_le (hd i j h)) hd1 hopt b j
        rw [Real.norm_eq_abs] at this; linarith
    rw [Finset.sum_sub_distrib, hν] at h1
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    rw [← mul_sub, abs_mul, abs_of_pos hB0] at h1
    have h2 := le_of_mul_le_mul_left h1 hB0
    have := abs_sub_le s ν (x j)
    linarith
  have rest : ∑ j ∈ (A ∪ B)ᶜ.erase g, (|s - x j| / d g j - 1) ^ 2 ≤ N / 10 ^ 8 := by
    have h1 : ∀ j ∈ (A ∪ B)ᶜ.erase g, (|s - x j| / d g j - 1) ^ 2 ≤ 400 / ε ^ 2 := by
      intro j hj
      have hne : g ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hdp : 0 < d g j := hε.trans_le (hd g j hne)
      have h2 : |s - x j| / d g j ≤ 20 / ε := by gcongr; exacts [far j, hd g j hne]
      have h3 : 0 ≤ |s - x j| / d g j := by positivity
      have h4 : 1 ≤ 20 / ε := by rw [le_div_iff₀ hε]; linarith
      have : (400:ℝ) / ε^2 = (20/ε)^2 := by rw [div_pow]; norm_num
      rw [this, sq_le_sq, abs_of_pos (by positivity : 0 < 20/ε), abs_le]
      constructor <;> linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h5 : (#((A ∪ B)ᶜ.erase g) : ℝ) ≤ ε ^ 2 * N / 10 ^ 11 :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)) hR
    calc _ ≤ ε ^ 2 * N / 10 ^ 11 * (400 / ε ^ 2) := by gcongr
      _ = 400 * N / 10 ^ 11 := by field_simp
      _ ≤ _ := by linarith
  have rest0 : 0 ≤ ∑ j ∈ (A ∪ B)ᶜ.erase g, (|x g - x j| / d g j - 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hεN : 0 ≤ ε^2 * N := by positivity
  have wA : ∑ a ∈ A, (x a - μ) ^ 2 ≤ #A * (13 * ε) ^ 2 := by rw [hA]; linarith
  have wB : ∑ b ∈ B, (x b - ν) ^ 2 ≤ #B * (13 * ε) ^ 2 := by rw [hB]; linarith
  have a1 := (cluster_cost A x μ (13*ε) α hα0 (by positivity) hμ wA s).1
  have a2 := (cluster_cost A x μ (13*ε) α hα0 (by positivity) hμ wA (x g)).2
  have b1 := (cluster_cost B x ν (13*ε) β hβ0 (by positivity) hν wB s).1
  have b2 := (cluster_cost B x ν (13*ε) β hβ0 (by positivity) hν wB (x g)).2
  rw [hA] at a1 a2; rw [hB] at b1 b2
  have eA : 2 * N * (13 * ε) / α ≤ N * (1 / 10 ^ 4) := by
    rw [div_le_iff₀ hα0]
    have : N * ε ≤ N * (1/10^6) := by gcongr
    have : N * (1/10^4) * (3/10) ≤ N * (1/10^4) * α := by gcongr
    linarith
  have eB : 2 * (10 * N) * (13 * ε) / β ≤ N * (1 / 10 ^ 3) := by
    rw [div_le_iff₀ hβ0]
    have : N * ε ≤ N * (1/10^6) := by gcongr
    have : N * (1/10^3) * (3/10) ≤ N * (1/10^3) * β := by gcongr
    linarith
  refine le_of_mul_le_mul_left ?_ hN
  linarith

lemma optimal_neg {d : ι → ι → ℝ} {x : ι → ℝ} (h : Optimal d x) : Optimal d fun i => -x i := by
  intro y
  have e : ∀ z : ι → ℝ, energy d (fun i => -z i) = energy d z := by
    intro z; unfold energy
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show -z i - -z j = -(z i - z j) by ring, norm_neg]
  rw [e]; exact h y

/-- **The metric counterexample.** -/
theorem wide {d : ι → ι → ℝ} (hs : ∀ i j, d i j = d j i) {x : ι → ℝ} (hopt : Optimal d x)
    {A B : Finset ι} (hAB : Disjoint A B) {N ε : ℝ} (hN : 0 < N) (hA : #A = N) (hB : #B = 10 * N)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 6)
    (hd : ∀ i j, i ≠ j → ε ≤ d i j) (hd1 : ∀ i j, d i j ≤ 1)
    (hdA : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → d i j = ε) (hdB : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → d i j = ε)
    (hdAB : ∀ i ∈ A, ∀ j ∈ B, d i j = 0.995)
    (hR : (#(A ∪ B)ᶜ : ℝ) ≤ ε ^ 2 * N / 10 ^ 11)
    {o o' : ι} (ho : o ∉ A ∪ B) (ho' : o' ∉ A ∪ B)
    (oA : ∀ a ∈ A, d o a = 3 / 10) (oB : ∀ b ∈ B, d o b = 1)
    (oA' : ∀ a ∈ A, d o' a = 1) (oB' : ∀ b ∈ B, d o' b = 0.995) :
    2 < |x o - x o'| := by
  have core : ∀ x : ι → ℝ, Optimal d x → ∀ μ ν : ℝ, ∑ a ∈ A, x a = #A * μ →
      ∑ b ∈ B, x b = #B * ν → ∑ a ∈ A, (x a - μ) ^ 2 ≤ 145 * ε ^ 2 * N →
      ∑ b ∈ B, (x b - ν) ^ 2 ≤ 25 * ε ^ 2 * N → (|μ - ν| - 0.995) ^ 2 ≤ 1 / 10 ^ 8 →
      ν ≤ μ → 2 < x o - x o' := by
    intro x hopt μ ν hμ hν vA vB hf hle
    rw [abs_of_nonneg (by linarith : 0 ≤ μ - ν)] at hf
    have hf' : |μ - ν - 0.995| ≤ 1 / 10 ^ 4 :=
      abs_le_of_sq_le_sq (by linarith [show ((1:ℝ)/10^4)^2 = 1/10^8 by norm_num]) (by norm_num)
    rw [abs_le] at hf'
    have u := settle hs hopt hAB hN hA hB hε hε1 hd hd1 hR hμ hν vA vB ho (by norm_num) (by norm_num)
      oA oB (s := ν + 1.155) (by rw [add_sub_cancel_left]; norm_num [abs_le])
    have l := settle hs hopt hAB hN hA hB hε hε1 hd hd1 hR hμ hν vA vB ho' (by norm_num) (by norm_num)
      oA' oB' (s := ν + -0.906) (by rw [add_sub_cancel_left]; norm_num [abs_le])
    rw [show ν + 1.155 - μ = 1.155 - (μ - ν) by ring, add_sub_cancel_left,
      show x o - μ = x o - ν - (μ - ν) by ring] at u
    rw [show ν + -0.906 - μ = -0.906 - (μ - ν) by ring, add_sub_cancel_left,
      show x o' - μ = x o' - ν - (μ - ν) by ring] at l
    have u' := phi_up (by linarith) (by linarith) u
    have l' := phi_dn (by linarith) (by linarith) l
    linarith
  obtain ⟨μ, ν, hμ, hν, vA, vB, hf⟩ := frame hs hopt hAB hN hA hB hε hε1 (by norm_num) (by norm_num)
    hd hdA hdB hdAB hR
  rcases le_total ν μ with h | h
  · exact (core x hopt μ ν hμ hν vA vB hf h).trans_le (le_abs_self _)
  · have := core (fun i => -x i) (optimal_neg hopt) (-μ) (-ν) (by simp [hμ]) (by simp [hν])
      (by convert vA using 2; ring) (by convert vB using 2; ring)
      (by rwa [show -μ - -ν = -(μ - ν) by ring, abs_neg]) (by linarith)
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
end TwoD

namespace TwoD
open LayoutDiameter

/-- Chebyshev distance on pairs of naturals -/
def cd (p q : ℕ × ℕ) : ℕ := max (Nat.dist p.1 q.1) (Nat.dist p.2 q.2)

lemma cd_comm (p q : ℕ × ℕ) : cd p q = cd q p := by simp [cd, Nat.dist_comm]
lemma cd_tri (p q r : ℕ × ℕ) : cd p r ≤ cd p q + cd q r := by
  simp only [cd, Nat.dist]; omega
lemma cd_eq_zero {p q : ℕ × ℕ} (h : cd p q = 0) : p = q := by
  simp only [cd, Nat.dist] at h; ext <;> omega

/-- `X` has `N` copies, `Y` has `10 N`, every other grid point one. -/
def mult (K N : ℕ) (p : ℕ × ℕ) : ℕ :=
  if p = (0, 199 * K) then N else if p = (199 * K, 0) then 10 * N else 1

/-- Vertices: grid points of `{0,…,200K}²` with their copies. -/
abbrev Vtx (K N : ℕ) := Σ p : Fin (200 * K + 1) × Fin (200 * K + 1), Fin (mult K N (p.1, p.2))

def pos {K N : ℕ} (v : Vtx K N) : ℕ × ℕ := (v.1.1, v.1.2)

/-- The king's graph on the grid with two vertices blown up into cliques. -/
def king (K N : ℕ) : SimpleGraph (Vtx K N) where
  Adj u v := u ≠ v ∧ cd (pos u) (pos v) ≤ 1
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [cd_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

lemma king_adj {K N : ℕ} {u v : Vtx K N} (h : u ≠ v) (h1 : cd (pos u) (pos v) ≤ 1) :
    (king K N).Adj u v := ⟨h, h1⟩

lemma mult_pos {K N : ℕ} (hN : 0 < N) (p : ℕ × ℕ) : 0 < mult K N p := by
  unfold mult; split_ifs <;> omega

lemma walk_ge {K N : ℕ} {u v : Vtx K N} (w : (king K N).Walk u v) :
    cd (pos u) (pos v) ≤ w.length := by
  induction w with
  | nil => simp [cd]
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h2 := h.2
    exact (cd_tri _ _ _).trans (by rw [add_comm]; exact Nat.add_le_add ih h2)

/-- one step from `a` towards `b` -/
def st (a b : ℕ) : ℕ := if a < b then a + 1 else if b < a then a - 1 else a

lemma exists_walk {K N : ℕ} (hN : 0 < N) : ∀ (n : ℕ) (u v : Vtx K N),
    cd (pos u) (pos v) = n + 1 → ∃ w : (king K N).Walk u v, w.length = n + 1 := by
  intro n
  induction n with
  | zero =>
    intro u v h
    have hne : u ≠ v := by rintro rfl; simp [cd] at h
    exact ⟨SimpleGraph.Walk.cons (king_adj hne h.le) SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    rintro u v h
    have hu1 := u.1.1.2; have hu2 := u.1.2.2; have hv1 := v.1.1.2; have hv2 := v.1.2.2
    let p : Fin (200 * K + 1) × Fin (200 * K + 1) :=
      (⟨st u.1.1 v.1.1, by unfold st; split_ifs <;> omega⟩,
       ⟨st u.1.2 v.1.2, by unfold st; split_ifs <;> omega⟩)
    let m : Vtx K N := ⟨p, ⟨0, mult_pos hN _⟩⟩
    have e1 : cd (pos m) (pos v) = n + 1 := by
      simp only [cd, pos, m, p, st, Nat.dist] at h ⊢; split_ifs <;> omega
    have e2 : cd (pos u) (pos m) = 1 := by
      simp only [cd, pos, m, p, st, Nat.dist] at h ⊢; split_ifs <;> omega
    obtain ⟨w, hw⟩ := ih m v e1
    have hne : u ≠ m := by intro hh; rw [← hh] at e2; simp [cd] at e2
    exact ⟨SimpleGraph.Walk.cons (king_adj hne e2.le) w, by rw [SimpleGraph.Walk.length_cons, hw]⟩

lemma king_connected {K N : ℕ} (hN : 0 < N) : (king K N).Connected := by
  have : Nonempty (Vtx K N) := ⟨⟨(0, 0), ⟨0, mult_pos hN _⟩⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst h; exact SimpleGraph.Reachable.refl _
  rcases Nat.eq_zero_or_pos (cd (pos u) (pos v)) with h0 | h0
  · exact SimpleGraph.Adj.reachable ⟨h, by omega⟩
  · obtain ⟨w, _⟩ := exists_walk hN (cd (pos u) (pos v) - 1) u v (by omega)
    exact ⟨w⟩

/-- Distances in the blown-up king's graph. -/
lemma king_dist {K N : ℕ} (hN : 0 < N) {u v : Vtx K N} (h : u ≠ v) :
    (king K N).dist u v = max 1 (cd (pos u) (pos v)) := by
  have hc := king_connected (K := K) hN
  have pos1 : 0 < (king K N).dist u v := hc.pos_dist_of_ne h
  obtain ⟨w, hw⟩ := (hc.preconnected u v).exists_walk_length_eq_dist
  have lo := walk_ge w
  rw [hw] at lo
  rcases Nat.eq_zero_or_pos (cd (pos u) (pos v)) with h0 | h0
  · have : (king K N).dist u v ≤ 1 := by
      have := SimpleGraph.dist_le (SimpleGraph.Walk.cons (king_adj h (by omega))
        SimpleGraph.Walk.nil)
      simpa using this
    omega
  · obtain ⟨w', hw'⟩ := exists_walk hN (cd (pos u) (pos v) - 1) u v (by omega)
    have := SimpleGraph.dist_le w'
    omega

lemma cd_le {K N : ℕ} (u v : Vtx K N) : cd (pos u) (pos v) ≤ 200 * K := by
  have hu1 := u.1.1.2; have hu2 := u.1.2.2; have hv1 := v.1.1.2; have hv2 := v.1.2.2
  simp only [cd, pos, Nat.dist]; omega

lemma king_diam {K N : ℕ} (hK : 0 < K) (hN : 0 < N) : (king K N).diam = 200 * K := by
  have : Nonempty (Vtx K N) := ⟨⟨(0, 0), ⟨0, mult_pos hN _⟩⟩⟩
  have hc := king_connected (K := K) hN
  apply le_antisymm
  · obtain ⟨u, v, h⟩ := (king K N).exists_dist_eq_diam
    rw [← h]
    by_cases huv : u = v
    · subst huv; simp
    · rw [king_dist hN huv]; have := cd_le u v; omega
  · let u : Vtx K N := ⟨(0, 0), ⟨0, mult_pos hN _⟩⟩
    let v : Vtx K N := ⟨(⟨200 * K, by omega⟩, 0), ⟨0, mult_pos hN _⟩⟩
    have e : cd (pos u) (pos v) = 200 * K := by simp [cd, pos, u, v, Nat.dist]
    have huv : u ≠ v := by intro h; rw [h] at e; simp [cd] at e; omega
    have h := SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hc) (u := u) (v := v)
    rw [king_dist hN huv, e] at h; omega
end TwoD

namespace TwoD
open LayoutDiameter

lemma iso_diam_le {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (hG : G.Connected) (hH : H.Connected) : G.diam ≤ H.diam := by
  have := hG.nonempty; have := hH.nonempty
  obtain ⟨u, v, h⟩ := G.exists_dist_eq_diam
  rw [← h, ← f.dist_eq]
  exact SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hH)

lemma iso_diam {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (hG : G.Connected) (hH : H.Connected) : G.diam = H.diam :=
  le_antisymm (iso_diam_le f hG hH) (iso_diam_le f.symm hH hG)

/-- Every finite connected graph has an optimal layout. -/
theorem exists_optimal {n r : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin r), ∀ y : Fin n → EuclideanSpace ℝ (Fin r), kamadaKawai G x ≤ kamadaKawai G y := by
  have hne0 := hG.nonempty
  obtain ⟨i0⟩ := id hne0
  set F := kamadaKawai (r := r) G with hF
  have hcont : Continuous F := by
    rw [hF]; unfold kamadaKawai
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((((continuous_apply i).sub (continuous_apply j)).norm).div_const _).sub
        continuous_const).pow 2
  have hF0 : ∀ y, 0 ≤ F y := fun y => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  set M := F 0 with hM
  set R : ℝ := (G.diam : ℝ) * (M + 2) with hR
  have hR0 : 0 ≤ R := by have := hF0 0; positivity
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : Fin n → EuclideanSpace ℝ (Fin r)) R).exists_isMinOn
    ⟨0, by simp [hR0]⟩ hcont.continuousOn
  refine ⟨x, fun y => ?_⟩
  let z : Fin n → EuclideanSpace ℝ (Fin r) := fun i => y i - y i0
  have hz : F z = F y := by simp [hF, kamadaKawai, z]
  have h0 : F x ≤ M := hmin (by simp [hR0])
  change F x ≤ F y
  rw [← hz]
  by_cases hb : ∀ i, ‖z i‖ ≤ R
  · exact hmin (by rw [mem_closedBall_zero_iff]; exact (pi_norm_le_iff_of_nonneg hR0).mpr hb)
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    have hne : i ≠ i0 := by rintro rfl; simp [z] at hi; linarith
    have hp : 0 < G.dist i i0 := hG.pos_dist_of_ne hne
    have hle : G.dist i i0 ≤ G.diam :=
      SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hG)
    have hp' : (0:ℝ) < G.dist i i0 := by exact_mod_cast hp
    have hle' : (G.dist i i0 : ℝ) ≤ G.diam := by exact_mod_cast hle
    have hM0 := hF0 0
    have h1 : M + 2 ≤ ‖z i - z i0‖ / G.dist i i0 := by
      rw [le_div_iff₀ hp', show z i0 = 0 by simp [z], sub_zero]
      calc (M+2) * (G.dist i i0:ℝ) ≤ (M + 2) * G.diam := by gcongr
        _ = R := by rw [hR]; ring
        _ ≤ _ := hi.le
    have h2 : M ≤ (‖z i - z i0‖ / G.dist i i0 - 1) ^ 2 := by nlinarith
    have h3 : (‖z i - z i0‖ / G.dist i i0 - 1) ^ 2 ≤ F z := by
      have pr : ∀ a b : Fin n, a < b → (‖z a - z b‖ / G.dist a b - 1) ^ 2 ≤ F z := by
        intro a b hab
        have s1 := Finset.single_le_sum (s := Finset.univ.filter (fun j => a < j))
          (f := fun j => (‖z a - z j‖ / G.dist a j - 1) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
        have s2 := Finset.single_le_sum (s := Finset.univ)
          (f := fun a => ∑ j ∈ Finset.univ.filter (fun j => a < j),
            (‖z a - z j‖ / G.dist a j - 1) ^ 2)
          (fun a _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a)
        exact s1.trans s2
      rcases lt_or_gt_of_ne hne with h | h
      · exact pr i i0 h
      · have := pr i0 i h
        rwa [norm_sub_rev, SimpleGraph.dist_comm] at this
    linarith

set_option maxHeartbeats 1000000 in
/-- For large parameters every optimal layout on the line of the blown-up king's graph,
with vertices numbered in any way, is wider than twice the diameter. -/
theorem king_wide {K N n : ℕ} (hK : 5000 ≤ K) (hN : (200 * K + 1) ^ 2 * (200 * K) ^ 2 * 10 ^ 11 ≤ N)
    (e : Vtx K N ≃ Fin n) (x : Fin n → EuclideanSpace ℝ (Fin 1))
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin 1), kamadaKawai ((king K N).comap e.symm) x ≤
      kamadaKawai ((king K N).comap e.symm) y) :
    ∃ i j, 2 * ((king K N).diam : ℝ) < ‖x i - x j‖ := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hK0 : 0 < K := by omega
  set G := (king K N).comap e.symm with hG
  have hdist : ∀ i j, G.dist i j = (king K N).dist (e.symm i) (e.symm j) := fun i j =>
    ((SimpleGraph.Iso.comap e.symm (king K N)).dist_eq (u := i) (v := j)).symm
  have hdist' : ∀ i j, i ≠ j →
      G.dist i j = max 1 (cd (pos (e.symm i)) (pos (e.symm j))) := fun i j h => by
    rw [hdist, king_dist hN0 (fun h2 => h (e.symm.injective h2))]
  set D : ℝ := 200 * K with hD
  have hKr : (5000:ℝ) ≤ K := by exact_mod_cast hK
  have hD0 : 0 < D := by rw [hD]; positivity
  let d : Fin n → Fin n → ℝ := fun i j => G.dist i j / D
  let xr : Fin n → ℝ := fun i => x i 0 / D
  have nrm : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v => by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hen : ∀ y : Fin n → EuclideanSpace ℝ (Fin 1),
      energy d (fun i => y i 0 / D) = 2 * kamadaKawai G y := by
    intro y
    rw [← energy_eq]; unfold energy
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · rw [if_neg hij, if_neg hij, nrm, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hD0]
      simp only [d, PiLp.sub_apply]
      rw [div_div_div_cancel_right₀ hD0.ne']
  have hoptr : Optimal d xr := by
    intro y
    have h := hen fun i => EuclideanSpace.single 0 (D * y i)
    have h2 : (fun i => (EuclideanSpace.single (0 : Fin 1) (D * y i) : EuclideanSpace ℝ (Fin 1)) 0 / D)
        = y := by funext i; simp; field_simp
    rw [h2] at h
    rw [h, hen x]; linarith [hopt fun i => EuclideanSpace.single 0 (D * y i)]
  have lt199 : 199 * K < 200 * K + 1 := by omega
  -- the cliques
  have mX : mult K N (((0 : Fin (200*K+1)) : ℕ), ((⟨199 * K, lt199⟩ : Fin (200*K+1)) : ℕ)) = N := by
    simp [mult]
  have mY : mult K N (((⟨199 * K, lt199⟩ : Fin (200*K+1)) : ℕ), ((0 : Fin (200*K+1)) : ℕ)) = 10 * N := by
    have : 199 * K ≠ 0 := by omega
    simp [mult, this]
  let eX : Fin N → Fin n := fun k => e ⟨(0, ⟨199 * K, lt199⟩), Fin.cast mX.symm k⟩
  let eY : Fin (10 * N) → Fin n := fun k => e ⟨(⟨199 * K, lt199⟩, 0), Fin.cast mY.symm k⟩
  have iX : Function.Injective eX := fun a b h => by
    have h1 := e.injective h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
    exact Fin.cast_injective _ h1
  have iY : Function.Injective eY := fun a b h => by
    have h1 := e.injective h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
    exact Fin.cast_injective _ h1
  let A : Finset (Fin n) := Finset.univ.image eX
  let B : Finset (Fin n) := Finset.univ.image eY
  have cA : #A = N := by rw [Finset.card_image_of_injective _ iX]; simp
  have cB : #B = 10 * N := by rw [Finset.card_image_of_injective _ iY]; simp
  have pA : ∀ a ∈ A, pos (e.symm a) = (0, 199 * K) := by
    intro a ha; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha; simp [eX, pos]
  have pB : ∀ b ∈ B, pos (e.symm b) = (199 * K, 0) := by
    intro a ha; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha; simp [eY, pos]
  have qA : ∀ i, pos (e.symm i) = (0, 199 * K) → i ∈ A := by
    intro i hi
    obtain ⟨v, rfl⟩ := e.surjective i
    rw [Equiv.symm_apply_apply] at hi
    obtain ⟨⟨a, b⟩, k⟩ := v
    simp only [pos, Prod.mk.injEq] at hi
    obtain rfl : a = 0 := Fin.ext hi.1
    obtain rfl : b = ⟨199 * K, lt199⟩ := Fin.ext hi.2
    exact Finset.mem_image.mpr ⟨Fin.cast mX k, Finset.mem_univ _, rfl⟩
  have qB : ∀ i, pos (e.symm i) = (199 * K, 0) → i ∈ B := by
    intro i hi
    obtain ⟨v, rfl⟩ := e.surjective i
    rw [Equiv.symm_apply_apply] at hi
    obtain ⟨⟨a, b⟩, k⟩ := v
    simp only [pos, Prod.mk.injEq] at hi
    obtain rfl : b = 0 := Fin.ext hi.2
    obtain rfl : a = ⟨199 * K, lt199⟩ := Fin.ext hi.1
    exact Finset.mem_image.mpr ⟨Fin.cast mY k, Finset.mem_univ _, rfl⟩
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun i h1 h2 => by
    have := (pA i h1).symm.trans (pB i h2); simp at this; omega
  -- few other vertices
  have hRc : #(A ∪ B)ᶜ ≤ (200 * K + 1) ^ 2 := by
    have : #(A ∪ B)ᶜ ≤ #(Finset.univ : Finset (Fin (200 * K + 1) × Fin (200 * K + 1))) := by
      refine Finset.card_le_card_of_injOn (fun i => (e.symm i).1) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
      intro i hi j hj hij
      have ni : ∀ i ∈ (A ∪ B)ᶜ, mult K N (pos (e.symm i)) = 1 := by
        intro i hi
        simp only [Finset.mem_compl, Finset.mem_union, not_or] at hi
        unfold mult
        rw [if_neg fun h => hi.1 (qA i h), if_neg fun h => hi.2 (qB i h)]
      have n1 := ni i (Finset.mem_coe.mp hi)
      apply e.symm.injective
      have sub : ∀ u v : Vtx K N, mult K N (pos u) = 1 → u.1 = v.1 → u = v := by
        rintro ⟨p, k⟩ ⟨q, l⟩ h1 h2
        obtain rfl : p = q := h2
        have : Subsingleton (Fin (mult K N (p.1, p.2))) := by
          change mult K N (p.1, p.2) = 1 at h1
          rw [h1]; infer_instance
        rw [Subsingleton.elim k l]
      exact sub _ _ n1 hij
    simpa [sq] using this
  have hdv : ∀ i j, i ≠ j → d i j = (max 1 (cd (pos (e.symm i)) (pos (e.symm j))) : ℕ) / D := by
    intro i j h; simp only [d]; rw [hdist' i j h]
  let o : Vtx K N := ⟨(⟨60 * K, by omega⟩, ⟨200 * K, by omega⟩), ⟨0, mult_pos hN0 _⟩⟩
  let o' : Vtx K N := ⟨(⟨200 * K, by omega⟩, ⟨199 * K, by omega⟩), ⟨0, mult_pos hN0 _⟩⟩
  have po : pos (e.symm (e o)) = (60 * K, 200 * K) := by simp [pos, o]
  have po' : pos (e.symm (e o')) = (200 * K, 199 * K) := by simp [pos, o']
  have no : e o ∉ A ∪ B := fun h => by
    rcases Finset.mem_union.mp h with h | h
    · have := po.symm.trans (pA _ h); simp at this; omega
    · have := po.symm.trans (pB _ h); simp at this; omega
  have no' : e o' ∉ A ∪ B := fun h => by
    rcases Finset.mem_union.mp h with h | h
    · have := po'.symm.trans (pA _ h); simp at this; omega
    · have := po'.symm.trans (pB _ h); simp at this; omega
  have neA : ∀ {g}, g ∉ A ∪ B → ∀ a ∈ A, g ≠ a := fun hg a ha h =>
    hg (Finset.mem_union_left _ (h ▸ ha))
  have neB : ∀ {g}, g ∉ A ∪ B → ∀ a ∈ B, g ≠ a := fun hg a ha h =>
    hg (Finset.mem_union_right _ (h ▸ ha))
  have val : ∀ i j, i ≠ j → ∀ p q : ℕ × ℕ, pos (e.symm i) = p → pos (e.symm j) = q →
      ∀ m : ℕ, max 1 (cd p q) = m → ∀ t : ℝ, (m : ℝ) = t * D → d i j = t := by
    rintro i j h p q rfl rfl m rfl t ht
    rw [hdv i j h, ht]; field_simp
  have key := wide (d := d) (x := xr) (fun i j => by simp only [d]; rw [SimpleGraph.dist_comm]) hoptr
    (A := A) (B := B) hAB (N := N) (ε := 1 / D) (by exact_mod_cast hN0) (by rw [cA])
    (by rw [cB]; push_cast; ring) (by positivity)
    (by rw [div_le_div_iff₀ hD0 (by norm_num)]; rw [hD]; linarith)
    (fun i j h => by
      rw [hdv i j h]; gcongr
      exact_mod_cast le_max_left _ _)
    (fun i j => by
      by_cases h : i = j
      · simp [d, h]
      · rw [hdv i j h, div_le_one hD0, hD]
        have := cd_le (e.symm i) (e.symm j)
        have : max 1 (cd (pos (e.symm i)) (pos (e.symm j))) ≤ 200 * K := by omega
        exact_mod_cast this)
    (fun i hi j hj h => val i j h _ _ (pA i hi) (pA j hj) 1 (by simp [cd]) _ (by field_simp; simp))
    (fun i hi j hj h => val i j h _ _ (pB i hi) (pB j hj) 1 (by simp [cd]) _ (by field_simp; simp))
    (fun i hi j hj => val i j (fun h => Finset.disjoint_left.mp hAB hi (h ▸ hj)) _ _
      (pA i hi) (pB j hj) (199 * K) (by simp only [cd, Nat.dist]; omega) _ (by rw [hD]; push_cast; ring))
    (by
      have h1 : (#(A ∪ B)ᶜ : ℝ) ≤ (200 * K + 1) ^ 2 := by exact_mod_cast hRc
      have h2 : ((200 * K + 1) ^ 2 * (200 * K) ^ 2 * 10 ^ 11 : ℝ) ≤ N := by exact_mod_cast hN
      refine h1.trans ?_
      rw [← hD] at h2 ⊢
      rw [div_pow, one_pow, le_div_iff₀ (by norm_num), one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith)
    (o := e o) (o' := e o') no no'
    (fun a ha => val _ _ (neA no a ha) _ _ po (pA a ha) (60 * K)
      (by simp only [cd, Nat.dist]; omega) _ (by rw [hD]; push_cast; ring))
    (fun a ha => val _ _ (neB no a ha) _ _ po (pB a ha) (200 * K)
      (by simp only [cd, Nat.dist]; omega) _ (by rw [hD]; push_cast; ring))
    (fun a ha => val _ _ (neA no' a ha) _ _ po' (pA a ha) (200 * K)
      (by simp only [cd, Nat.dist]; omega) _ (by rw [hD]; push_cast; ring))
    (fun a ha => val _ _ (neB no' a ha) _ _ po' (pB a ha) (199 * K)
      (by simp only [cd, Nat.dist]; omega) _ (by rw [hD]; push_cast; ring))
  refine ⟨e o, e o', ?_⟩
  rw [king_diam hK0 hN0, nrm]
  simp only [xr, ← sub_div, abs_div, abs_of_pos hD0] at key
  rw [lt_div_iff₀ hD0] at key
  push_cast; rw [← hD]; simpa using key

/-- **The 2D conjecture is false on the line.** There is a connected graph that has an optimal
Kamada–Kawai layout in `ℝ^1`, and every such layout has two vertices more than twice the
diameter of the graph apart. -/
theorem two_diam_false : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧
    (∃ x : Fin n → EuclideanSpace ℝ (Fin 1), ∀ y : Fin n → EuclideanSpace ℝ (Fin 1), kamadaKawai G x ≤ kamadaKawai G y) ∧
    ∀ x : Fin n → EuclideanSpace ℝ (Fin 1),
      (∀ y : Fin n → EuclideanSpace ℝ (Fin 1), kamadaKawai G x ≤ kamadaKawai G y) →
      ∃ i j, 2 * (G.diam : ℝ) < ‖x i - x j‖ := by
  obtain ⟨K, hK⟩ : ∃ K, K = 5000 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (200 * K + 1) ^ 2 * (200 * K) ^ 2 * 10 ^ 11 := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN, hK]; positivity
  let e := Fintype.equivFin (Vtx K N)
  have iso := SimpleGraph.Iso.comap e.symm (king K N)
  have hc : ((king K N).comap e.symm).Connected := iso.connected_iff.mpr (king_connected hN0)
  refine ⟨_, (king K N).comap e.symm, hc, exists_optimal _ hc, fun x hx => ?_⟩
  have hd : ((king K N).comap e.symm).diam = (king K N).diam :=
    iso_diam iso hc (king_connected hN0)
  rw [hd]
  exact king_wide hK.ge hN.ge e x hx

/-- The conjecture as stated, for layouts in every `ℝ^r`, fails (already for `r = 1`). -/
theorem conjecture_false : ¬ ∀ (n r : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    ∀ x : Fin n → EuclideanSpace ℝ (Fin r),
      (∀ y : Fin n → EuclideanSpace ℝ (Fin r), kamadaKawai G x ≤ kamadaKawai G y) →
        ∀ i j, ‖x i - x j‖ ≤ 2 * (G.diam : ℝ) := by
  intro h
  obtain ⟨n, G, hG, ⟨x, hx⟩, hw⟩ := two_diam_false
  obtain ⟨i, j, hij⟩ := hw x hx
  exact absurd (h n 1 G hG x hx i j) (not_le.mpr hij)
end TwoD

#print axioms LayoutDiameter.graph_layout_diameter
#print axioms TwoD.two_diam_false
#print axioms TwoD.conjecture_false
