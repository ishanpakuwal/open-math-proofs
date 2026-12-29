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


/-! ## Dimensions two and up -/

section
open scoped InnerProductSpace
namespace HD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma num_part {s ε G κ c a τ θ : ℝ} (hs : 0 < s) (hG : 0 < G) (hc : 0 < c) (hκ : 0 < κ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (h2 : 8 * (G + 1) * ε ≤ (κ / 2) ^ 2) (h3 : 8 * (G + 1) * ε ≤ κ * c / 2)
    (hτ : |τ| ≤ s * G / 2) (main : (a - τ) ^ 2 + s * c * θ ^ 2 ≤ s * ε * (|a| + |τ|)) :
    |a - τ| ≤ s * (κ / 2) ∧ θ ^ 2 ≤ s * (κ / 8) := by
  have hθ0 : 0 ≤ s * c * θ ^ 2 := by positivity
  have ha : |a| ≤ |a - τ| + |τ| := by
    have := abs_add_le (a - τ) τ; simpa using this
  set A := |a - τ| with hAd
  have hA : A ^ 2 = (a - τ) ^ 2 := sq_abs _
  have hA0 : 0 ≤ A := abs_nonneg _
  have hsG : 0 < s * G := mul_pos hs hG
  have q1 : A ^ 2 ≤ s * ε * (A + s * G) := by
    rw [hA]; exact le_trans (b := s * ε * (|a| + |τ|)) (by linarith) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hdev : A ≤ s * (G + 1) := by
    by_contra hcon
    push Not at hcon
    have q2 : s * ε ≤ s := by nlinarith
    have q3 : A ^ 2 ≤ s * (A + s * G) := q1.trans (mul_le_mul_of_nonneg_right q2 (by positivity))
    have q4 : 0 < A - s * (G + 1) := by linarith
    have q5 : 0 < A * (A - s * (G + 1)) := mul_pos (lt_trans (by positivity) hcon) q4
    have q6 : 0 ≤ s * G * (A - s * (G + 1)) := by positivity
    have q7 : 0 < s * G * (s * G) := by positivity
    nlinarith
  have rhs : s * ε * (|a| + |τ|) ≤ s ^ 2 * (2 * (G + 1) * ε) := by
    have : |a| + |τ| ≤ s * (2 * (G + 1)) := by linarith
    calc _ ≤ s * ε * (s * (2 * (G + 1))) := by gcongr
      _ = _ := by ring
  have hs2 : 0 < s ^ 2 := by positivity
  constructor
  · apply abs_le_of_sq_le_sq _ (by positivity)
    have : s ^ 2 * (2 * (G + 1) * ε) ≤ s ^ 2 * (κ / 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hs2.le; nlinarith
    rw [mul_pow]; linarith
  · have h5 : s ^ 2 * (2 * (G + 1) * ε) ≤ s ^ 2 * (κ * c / 8) := by
      apply mul_le_mul_of_nonneg_left _ hs2.le; linarith
    have h7 : (s * c) * θ ^ 2 ≤ (s * c) * (s * (κ / 8)) := by
      have : (s * c) * (s * (κ / 8)) = s ^ 2 * (κ * c / 8) := by ring
      rw [this]; linarith [sq_nonneg (a - τ)]
    exact le_of_mul_le_mul_left h7 (by positivity)

set_option maxHeartbeats 1600000 in
/-- A light point tied to a heavy centre at `0` with preferred distance 1 and a weak extra cost `V`. -/
lemma settle_near {V : E → ℝ} {V' : E →L[ℝ] ℝ} {e : E} (he : ‖e‖ = 1) (h0 : ∀ x, 0 ≤ V x)
    (hLip : ∃ L, 0 < L ∧ ∀ x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → |V x - V y| ≤ L * ‖x - y‖)
    (hd : HasStrictFDerivAt V V' e) {c : ℝ} (hc : 0 < c)
    (hq : ∀ u : E, ‖u‖ = 1 → V e + c * ‖u - e‖ ^ 2 ≤ V u) {κ : ℝ} (hκ : 0 < κ) :
    ∃ s₀ > 0, ∀ s, 0 < s → s < s₀ → ∀ x : E,
      (∀ y : E, (‖x‖ - 1) ^ 2 + s * V x ≤ (‖y‖ - 1) ^ 2 + s * V y) →
        1 - s * V' e / 2 - κ * s ≤ ⟪x, e⟫_ℝ := by
  obtain ⟨L, hL, hLip⟩ := hLip
  set g := V' e with hg
  set G := ‖V'‖ + 1 with hG
  have hGpos : 0 < G := by positivity
  have hgG : |g| ≤ G := by
    have := V'.le_opNorm e
    rw [he, mul_one, Real.norm_eq_abs] at this; linarith
  -- choose ε
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε > 0, ε ≤ 1 ∧ 8 * (G + 1) * ε ≤ (κ / 2) ^ 2 ∧ 8 * (G + 1) * ε ≤ κ * c / 2 := by
    refine ⟨min 1 (min ((κ / 2) ^ 2 / (8 * (G + 1))) (κ * c / 2 / (8 * (G + 1)))), by positivity,
      min_le_left _ _, ?_, ?_⟩
    · have := (min_le_right 1 (min ((κ / 2) ^ 2 / (8 * (G + 1))) (κ * c / 2 / (8 * (G + 1))))).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
    · have := (min_le_right 1 (min ((κ / 2) ^ 2 / (8 * (G + 1))) (κ * c / 2 / (8 * (G + 1))))).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
  have hs1 := hd.isLittleO.def (show 0 < ε / 2 by positivity)
  rw [Metric.eventually_nhds_iff] at hs1
  obtain ⟨ρ, hρ, hs1⟩ := hs1
  -- uniform estimate
  obtain ⟨ρ', hρ', hρ1, hρ2, hρ3⟩ : ∃ ρ' > 0, ρ' ≤ ρ / 4 ∧ ρ' ≤ 1 / 2 ∧ ‖V'‖ * ρ' ≤ ε / 2 := by
    refine ⟨min (ρ / 4) (min (1 / 2) (ε / 2 / G)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have := (min_le_right (ρ / 4) (min (1 / 2) (ε / 2 / G))).trans (min_le_right _ _)
    rw [le_div_iff₀ hGpos] at this
    have h2 : 0 ≤ min (ρ / 4) (min (1 / 2) (ε / 2 / G)) := by positivity
    nlinarith
  have key : ∀ (t : ℝ) (u : E), ‖u‖ = 1 → ‖u - e‖ < ρ' → |t - 1| < ρ' →
      |V (t • u) - V u - (t - 1) * g| ≤ ε * |t - 1| := by
    intro t u hu hue ht
    have h1 : dist (t • u, u) (e, e) < ρ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm]
        have : t • u - e = (t - 1) • u + (u - e) := by module
        rw [this]
        calc _ ≤ ‖(t - 1) • u‖ + ‖u - e‖ := norm_add_le _ _
          _ < ρ := by rw [norm_smul, hu, Real.norm_eq_abs]; linarith
      · rw [dist_eq_norm]; linarith
    have h2 := hs1 h1
    have h3 : t • u - u = (t - 1) • u := by module
    simp only [h3, norm_smul, hu, Real.norm_eq_abs, mul_one, map_smul, smul_eq_mul] at h2
    have h4 : |V' u - g| ≤ ε / 2 := by
      rw [hg, ← map_sub, ← Real.norm_eq_abs]
      refine (V'.le_opNorm _).trans (le_trans ?_ hρ3)
      exact mul_le_mul_of_nonneg_left hue.le (norm_nonneg _)
    calc |V (t • u) - V u - (t - 1) * g| = |(V (t • u) - V u - (t - 1) * V' u) + (t - 1) * (V' u - g)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ ε / 2 * |t - 1| + |t - 1| * (ε / 2) := by
          rw [abs_mul]; gcongr
      _ = _ := by ring
  -- smallness of s
  set M := V e with hM
  have hM0 : 0 ≤ M := h0 e
  obtain ⟨s₀, hs₀, h1, h2, h3⟩ : ∃ s₀ > 0, s₀ * (M + 1) ≤ (ρ' / 2) ^ 2 ∧
      s₀ * (M + 1) ≤ (c * ρ' ^ 2 / (4 * L)) ^ 2 ∧ s₀ * (G + 1) ≤ ρ' / 2 := by
    refine ⟨min ((ρ' / 2) ^ 2 / (M + 1)) (min ((c * ρ' ^ 2 / (4 * L)) ^ 2 / (M + 1)) (ρ' / 2 / (G + 1))),
      by positivity, ?_, ?_, ?_⟩
    · rw [← le_div_iff₀ (by positivity)]; exact min_le_left _ _
    · rw [← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min s₀ 1, by positivity, fun s hs hss x hx => ?_⟩
  have hss0 : s < s₀ := hss.trans_le (min_le_left _ _)
  have hsone : s < 1 := hss.trans_le (min_le_right _ _)
  set t := ‖x‖ with ht
  have hsM : s * (M + 1) ≤ s₀ * (M + 1) := by gcongr
  have ht1 : (t - 1) ^ 2 ≤ s * M := by
    have := hx e
    rw [he] at this
    have h5 := mul_nonneg hs.le (h0 x)
    linarith
  have ht2 : |t - 1| < ρ' := by
    have : |t - 1| ≤ ρ' / 2 := abs_le_of_sq_le_sq (by linarith) (by positivity)
    linarith
  have ht3 : |t - 1| ≤ c * ρ' ^ 2 / (4 * L) := abs_le_of_sq_le_sq (by linarith) (by positivity)
  have htb := abs_lt.1 ht2
  have htpos : 0 < t := by linarith
  set u := t⁻¹ • x with hu
  have hxu : x = t • u := by rw [hu, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos htpos, ← ht, inv_mul_cancel₀ htpos.ne']
  have hrot : V x ≤ V (t • e) := by
    have := hx (t • e)
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos htpos] at this
    have : s * V x ≤ s * V (t • e) := by linarith
    exact le_of_mul_le_mul_left this hs
  have hue : ‖u - e‖ < ρ' := by
    have a1 := (abs_le.1 (hLip x u (by linarith) (by linarith))).1
    have a2 := (abs_le.1 (hLip (t • e) e (by rw [norm_smul, he, Real.norm_eq_abs, abs_of_pos htpos]; linarith) (by linarith))).2
    have n1 : ‖x - u‖ = |t - 1| := by
      have : x - u = (t - 1) • u := by rw [hxu]; module
      rw [this, norm_smul, hu1, mul_one, Real.norm_eq_abs]
    have n2 : ‖t • e - e‖ = |t - 1| := by
      have : t • e - e = (t - 1) • e := by module
      rw [this, norm_smul, he, mul_one, Real.norm_eq_abs]
    rw [n1] at a1; rw [n2] at a2
    have a3 := hq u hu1
    have a4 : L * |t - 1| ≤ c * ρ' ^ 2 / 4 := by
      calc _ ≤ L * (c * ρ' ^ 2 / (4 * L)) := by gcongr
        _ = _ := by field_simp
    have a5 : c * ‖u - e‖ ^ 2 ≤ c * (ρ' ^ 2 / 2) := by linarith
    have a6 := le_of_mul_le_mul_left a5 hc
    exact lt_of_pow_lt_pow_left₀ 2 hρ'.le (by nlinarith)
  -- comparison with the predicted point
  set τ := -(s * g / 2) with hτ
  have hsG : s * G ≤ ρ' / 2 := by
    have : s * G ≤ s₀ * (G + 1) := mul_le_mul hss0.le (by linarith) hGpos.le hs₀.le
    linarith
  have hτb : |τ| ≤ s * G / 2 := by
    rw [hτ, abs_neg, abs_div, abs_mul, abs_of_pos hs]; norm_num; gcongr
  have hτ1 := key (1 + τ) e he (by simpa using hρ') (by ring_nf; linarith)
  have hτ2 := key t u hu1 hue ht2
  rw [← hxu] at hτ2
  have hcmp := hx ((1 + τ) • e)
  have hτpos : 0 < 1 + τ := by have := abs_le.1 hτb; linarith
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hτpos] at hcmp
  have e1 : (1 + τ - 1) = τ := by ring
  rw [e1] at hτ1 hcmp
  have hqu := hq u hu1
  have b1 := (abs_le.1 hτ1).2
  have b2 := (abs_le.1 hτ2).1
  set θ := ‖u - e‖ with hθ
  have main : (t - 1 - τ) ^ 2 + s * c * θ ^ 2 ≤ s * ε * (|t - 1| + |τ|) := by
    have c1 : s * V x ≥ s * (M + c * θ ^ 2 + (t - 1) * g - ε * |t - 1|) := by
      apply mul_le_mul_of_nonneg_left _ hs.le; linarith
    have c2 : s * V ((1 + τ) • e) ≤ s * (M + τ * g + ε * |τ|) := by
      apply mul_le_mul_of_nonneg_left _ hs.le; linarith
    have c3 : s * g = -2 * τ := by rw [hτ]; ring
    have c4 : s * (M + c * θ ^ 2 + (t - 1) * g - ε * |t - 1|) = s * M + s * c * θ ^ 2 + (t - 1) * (s * g) - s * ε * |t - 1| := by ring
    have c5 : s * (M + τ * g + ε * |τ|) = s * M + τ * (s * g) + s * ε * |τ| := by ring
    rw [c3] at c4 c5
    have c6 : (t - 1 - τ) ^ 2 = (t - 1) ^ 2 + (t - 1) * (-2 * τ) + τ ^ 2 := by ring
    have c7 : τ * (-2 * τ) = - (2 * τ ^ 2) := by ring
    rw [c6]; rw [c7] at c5; linarith
  obtain ⟨hdev2, hθ2⟩ := num_part hs hGpos hc hκ hε.le hε1 hε2 hε3 hτb main
  have hin : ⟪x, e⟫_ℝ = t * (1 - θ ^ 2 / 2) := by
    rw [hxu, inner_smul_left]
    have := @norm_sub_sq_real E _ _ u e
    rw [hu1, he, ← hθ] at this
    simp only [conj_trivial]
    congr 1; linarith
  rw [hin]
  have d1 := (abs_le.1 hdev2).1
  have d2 : t * (θ ^ 2 / 2) ≤ 2 * (s * (κ / 8) / 2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have d3 : 0 < κ * s := mul_pos hκ hs
  have d4 : t * (1 - θ ^ 2 / 2) = t - t * (θ ^ 2 / 2) := by ring
  rw [d4]; linarith
end HD
end

section
namespace HD
open Finset

/-- concavity of the square root with its second-order term -/
lemma sqrt_pair {Q t : ℝ} (hQ : 0 < Q) (ht : |t| ≤ Q) :
    √(Q + t) + √(Q - t) ≤ 2 * √Q - t ^ 2 / (4 * Q * √Q) := by
  have h := abs_le.1 ht
  have ha : 0 ≤ Q + t := by linarith
  have hb : 0 ≤ Q - t := by linarith
  have ht2 : t ^ 2 ≤ Q ^ 2 := by nlinarith
  have hs : 0 < √Q := Real.sqrt_pos.2 hQ
  have hsq : √Q ^ 2 = Q := Real.sq_sqrt hQ.le
  have hp : √(Q + t) * √(Q - t) ≤ Q - t ^ 2 / (2 * Q) := by
    rw [← Real.sqrt_mul ha]
    apply Real.sqrt_le_iff.2
    constructor
    · rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith
    · have : (Q - t ^ 2 / (2 * Q)) ^ 2 = (Q + t) * (Q - t) + (t ^ 2 / (2 * Q)) ^ 2 := by field_simp; ring
      rw [this]; nlinarith [sq_nonneg (t ^ 2 / (2 * Q))]
  have hR : 0 ≤ 2 * √Q - t ^ 2 / (4 * Q * √Q) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    have : 2 * √Q * (4 * Q * √Q) = 8 * Q * √Q ^ 2 := by ring
    rw [this, hsq]; nlinarith
  refine (abs_le_of_sq_le_sq' ?_ hR).2
  have e1 : (√(Q + t) + √(Q - t)) ^ 2 = 2 * Q + 2 * (√(Q + t) * √(Q - t)) := by
    have a := Real.sq_sqrt ha
    have b := Real.sq_sqrt hb
    linear_combination a + b
  have e2 : (2 * √Q - t ^ 2 / (4 * Q * √Q)) ^ 2 = 4 * Q - t ^ 2 / Q + (t ^ 2 / (4 * Q * √Q)) ^ 2 := by
    have : (2 * √Q - t ^ 2 / (4 * Q * √Q)) ^ 2 = 4 * √Q ^ 2 - t ^ 2 / Q + (t ^ 2 / (4 * Q * √Q)) ^ 2 := by
      field_simp; ring
    rw [this, hsq]
  rw [e1, e2]
  have e3 : t ^ 2 / Q = 2 * (t ^ 2 / (2 * Q)) := by field_simp
  rw [e3]; nlinarith [sq_nonneg (t ^ 2 / (4 * Q * √Q))]

/-- average over the `2n` points `±i` -/
noncomputable def av {n : ℕ} (f : Fin n → Bool → ℝ) : ℝ := (∑ i, (f i true + f i false)) / (2 * n)

/-- mean cost of a point at squared distances `Q ∓ s v_i`, preferred distance `d` -/
noncomputable def mc {n : ℕ} (Q s d : ℝ) (v : Fin n → ℝ) : ℝ :=
  (∑ i, ((√(Q + s * v i) - d) ^ 2 + (√(Q - s * v i) - d) ^ 2)) / (2 * n)

/-- lower bound for the mean cost -/
lemma mc_ge {n : ℕ} (hn : 0 < n) {Q s d : ℝ} (hQ : 0 < Q) (hd : 0 ≤ d) (v : Fin n → ℝ)
    (hv : ∀ i, |s * v i| ≤ Q) :
    (√Q - d) ^ 2 + d * s ^ 2 * (∑ i, v i ^ 2) / (4 * n * Q * √Q) ≤ mc Q s d v := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √Q := Real.sqrt_pos.2 hQ
  have hsq : √Q ^ 2 = Q := Real.sq_sqrt hQ.le
  unfold mc
  rw [le_div_iff₀ (by positivity)]
  have hi : ∀ i, 2 * (√Q - d) ^ 2 + 2 * d * (s ^ 2 * v i ^ 2 / (4 * Q * √Q)) ≤
      (√(Q + s * v i) - d) ^ 2 + (√(Q - s * v i) - d) ^ 2 := by
    intro i
    have h := abs_le.1 (hv i)
    have a := Real.sq_sqrt (show 0 ≤ Q + s * v i by linarith)
    have b := Real.sq_sqrt (show 0 ≤ Q - s * v i by linarith)
    have c := mul_le_mul_of_nonneg_left (sqrt_pair hQ (hv i)) hd
    rw [mul_pow] at c
    nlinarith
  calc _ = ∑ i, (2 * (√Q - d) ^ 2 + 2 * d * (s ^ 2 * v i ^ 2 / (4 * Q * √Q))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum (f := fun i => s ^ 2 * v i ^ 2 / (4 * Q * √Q)),
          ← Finset.sum_div, ← Finset.mul_sum]
        rw [← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => hi i

lemma mc_zero {n : ℕ} (hn : 0 < n) (Q s d : ℝ) : mc (n := n) Q s d 0 = (√Q - d) ^ 2 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp [mc]; field_simp; ring
end HD
end

section
namespace HD
open Finset

/-- difference of squared deviations -/
lemma dev_diff {p q d : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (p - d) ^ 2 - (q - d) ^ 2 = (p ^ 2 - q ^ 2) * (1 - 2 * d / (p + q)) := by
  have : p + q ≠ 0 := by positivity
  field_simp; ring

set_option maxHeartbeats 1000000 in
/-- cluster A pins `o` at `-e`: the scalar inequality -/
lemma pinA {N η a u q : ℝ} (hN : 1 ≤ N) (hη : 0 < η) (hη1 : η ≤ 1 / 100) (ha : a = 1 - η)
    (hu : 0 ≤ u) (hu2 : u ≤ 2) (hq : 0 < q) (hqq : q ^ 2 = 25 / 16 * η ^ 2 + 2 * a * u) :
    let δ := 5 / 4 * (1 + 1 / (16 * N))
    (5 / 4 * η - δ * η) ^ 2 + u / (20 * N) ≤
      (q - δ * η) ^ 2 + δ * η * (3 / 2 * η) ^ 2 * (u * (2 - u)) / (4 * N * q ^ 2 * q) := by
  intro δ
  have hN0 : 0 < N := by linarith
  have ha0 : 0.99 ≤ a := by rw [ha]; linarith
  have ha1 : a ≤ 1 := by rw [ha]; linarith
  set z := 5 / 4 * η / q with hz
  have hz0 : 0 < z := by positivity
  have hη' : 5 / 4 * η = z * q := by rw [hz]; field_simp
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one hq]
    have h0 : 0 ≤ a * u := by positivity
    have h1 : (5 / 4 * η) ^ 2 ≤ q ^ 2 := by rw [hqq]; nlinarith
    exact (abs_le_of_sq_le_sq' h1 hq.le).2
  have hδ : δ * η = (1 + 1 / (16 * N)) * (z * q) := by rw [← hη']; ring
  have hd := dev_diff (p := q) (q := 5 / 4 * η) (d := δ * η) hq (by positivity)
  have hd1 : q ^ 2 - (5 / 4 * η) ^ 2 = 2 * a * u := by rw [hqq]; ring
  rw [hd1, hδ, hη'] at hd
  have hd2 : 2 * ((1 + 1 / (16 * N)) * (z * q)) / (q + z * q) = (1 + 1 / (16 * N)) * (2 * z / (1 + z)) := by
    field_simp
  rw [hd2] at hd
  have hthird : δ * η * (3 / 2 * η) ^ 2 * (u * (2 - u)) / (4 * N * q ^ 2 * q) =
      u * ((1 + 1 / (16 * N)) * (9 / 25 * z ^ 3 * (2 - u) / N)) := by
    have h1 : (3 / 2 * η) ^ 2 = 36 / 25 * (z * q) ^ 2 := by rw [← hη']; ring
    rw [hδ, h1]; field_simp; ring
  rw [hthird, hδ, hη']
  set ε := 1 / (16 * N) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 16 := by rw [hε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hinv : 1 / N = 16 * ε := by rw [hε]; field_simp
  set w := 2 * z / (1 + z) with hw
  have hw1 : w ≤ 1 - (1 - z) / 2 := by
    rw [hw, div_le_iff₀ (by positivity)]; nlinarith
  have hw0 : 0 ≤ w := by positivity
  have hw2 : w ≤ 2 * z := by rw [hw, div_le_iff₀ (by positivity)]; nlinarith
  -- it suffices to bound the bracket
  have hT : 0 ≤ 9 / 25 * z ^ 3 * (2 - u) / N := by
    have : 0 ≤ 2 - u := by linarith
    positivity
  suffices hB : 1 / (20 * N) ≤ 2 * a * (1 - (1 + ε) * w) + (1 + ε) * (9 / 25 * z ^ 3 * (2 - u) / N) by
    have := mul_le_mul_of_nonneg_left hB hu
    have e1 : u * (1 / (20 * N)) = u / (20 * N) := by ring
    rw [e1] at this
    nlinarith
  have e2 : 1 / (20 * N) = 4 / 5 * ε := by rw [hε]; field_simp; norm_num
  rw [e2]
  by_cases hc : u ≤ 1 / 5
  · set Z := z ^ 3 with hZ
    have hz3 : 0 < Z := by positivity
    have hT2 : ε * (16 * (0.648 * Z)) ≤ 9 / 25 * Z * (2 - u) / N := by
      have h1 : 9 / 25 * Z * (2 - u) / N = 9 / 25 * Z * (2 - u) * (1 / N) := by ring
      rw [h1, hinv]
      have h2 := mul_nonneg (mul_nonneg hz3.le hε0.le) (show 0 ≤ 1 / 5 - u by linarith)
      linarith
    have hpoly : 0.25 ≤ (1 - z) / 2 + 0.324 * Z := by
      rw [hZ]; nlinarith [mul_nonneg hz0.le (sq_nonneg (z - 0.717)), sq_nonneg (z - 0.717)]
    set P := (1 - z) / 2 with hP
    have hP0 : 0 ≤ P := by rw [hP]; linarith
    set T := 9 / 25 * Z * (2 - u) / N
    have h5 : 16 * ε * P - ε ≤ 1 - (1 + ε) * w := by
      have a1 := mul_le_mul_of_nonneg_left hw1 (show 0 ≤ 1 + ε by linarith)
      have a2 : 16 * ε * P ≤ 1 * P := mul_le_mul_of_nonneg_right (by linarith) hP0
      have a3 := mul_nonneg hε0.le hP0
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * a by linarith)
    have h7 : 1.98 * (16 * ε * P) - 2 * ε ≤ 2 * a * (16 * ε * P - ε) := by
      have a1 := mul_nonneg (show 0 ≤ 2 * a - 1.98 by linarith) (mul_nonneg hε0.le hP0)
      have a2 := mul_nonneg (show 0 ≤ 2 - 2 * a by linarith) hε0.le
      linarith
    have h8 : T ≤ (1 + ε) * T := by nlinarith
    have h9 := mul_le_mul_of_nonneg_left hpoly hε0.le
    have h10 := mul_pos hε0 hz3
    linarith
  · push Not at hc
    have h1 : 0.39 ≤ q ^ 2 := by rw [hqq]; nlinarith [sq_nonneg η]
    have h2 : z ≤ 0.03 := by
      rw [hz, div_le_iff₀ hq]
      have : 0.6 ≤ q := by nlinarith
      nlinarith
    have h3 : (1 + ε) * w ≤ 0.1 := by nlinarith
    have h4 : 0 ≤ (1 + ε) * (9 / 25 * z ^ 3 * (2 - u) / N) := by positivity
    nlinarith

/-- cluster B costs `o` almost nothing -/
lemma pinB {η h u Q Q0 : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hh : h = η / 4) (hu : 0 ≤ u) (hu2 : u ≤ 2)
    (hQ0 : Q0 = (1 + h) ^ 2 + η) (hQ : Q = Q0 - 2 * h * u) :
    (√Q0 - 1) ^ 2 - η ^ 2 * u ≤ (√Q - 1) ^ 2 := by
  have hhu : 2 * h * u ≤ 4 * h := by rw [hh]; nlinarith
  have hQ0' : 1 ≤ Q0 := by rw [hQ0, hh]; nlinarith [sq_nonneg η]
  have hQp : 0.9 ≤ Q := by rw [hQ]; rw [hh] at hhu ⊢; linarith
  have p1 : 0 < √Q := Real.sqrt_pos.2 (by linarith)
  have p0 : 0 < √Q0 := Real.sqrt_pos.2 (by linarith)
  have s1 := Real.sq_sqrt (show 0 ≤ Q by linarith)
  have s0 := Real.sq_sqrt (show 0 ≤ Q0 by linarith)
  have hle : √Q ≤ √Q0 := Real.sqrt_le_sqrt (by rw [hQ, hh]; have := mul_nonneg hη.le hu; linarith)
  have h1 : 1 ≤ √Q0 := Real.one_le_sqrt.2 hQ0'
  have hb : √Q0 ≤ 1 + η := by
    apply Real.sqrt_le_iff.2 ⟨by linarith, _⟩
    rw [hQ0, hh]; nlinarith [sq_nonneg η]
  have hd := dev_diff (p := √Q) (q := √Q0) (d := 1) p1 p0
  rw [s1, s0] at hd
  have h2 : 1 - 2 * 1 / (√Q + √Q0) ≤ η := by
    have : 2 * 1 / (√Q + √Q0) ≥ 1 - η := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have h3 : Q - Q0 = -(2 * h * u) := by rw [hQ]; ring
  have h4 : 2 * h * u * (1 - 2 * 1 / (√Q + √Q0)) ≤ 2 * h * u * η := by
    apply mul_le_mul_of_nonneg_left h2; rw [hh]; positivity
  rw [h3] at hd
  have h5 : 2 * h * u * η ≤ η ^ 2 * u := by rw [hh]; nlinarith [mul_nonneg (sq_nonneg η) hu]
  linarith

end HD
end

section
namespace HD
open Finset

lemma sideB {N η h e u q q1 : ℝ} (hN : 1 ≤ N) (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hh : h = η / 4) (he : e = 1 - h)
    (hu : 0 ≤ u) (hu2 : u ≤ 2) (hq : 0 < q) (hq1 : 0 < q1) (h1 : q1 ^ 2 = e ^ 2 + η) (h2 : q ^ 2 = q1 ^ 2 + 2 * h * u) :
    (q1 - e) ^ 2 + η ^ 2 * u / 8 + η * (u * (2 - u)) / (2 * N) ≤
      (q - e) ^ 2 + e * (4 * η) * (u * (2 - u)) / (4 * N * q ^ 2 * q) := by
  have hN0 : 0 < N := by linarith
  have he0 : 0.99 ≤ e := by rw [he, hh]; linarith
  have he1 : e ≤ 1 := by rw [he, hh]; linarith
  have hhu0 : 0 ≤ 2 * h * u := by rw [hh]; positivity
  have hhu : 2 * h * u ≤ η := by rw [hh]; nlinarith
  have hq2 : q ^ 2 ≤ 1.0201 := by
    rw [h2, h1]; have : e ^ 2 ≤ 1 := pow_le_one₀ (by linarith) he1
    linarith
  have hqb : q ≤ 1.01 := by nlinarith
  have hq1q : q1 ≤ q := (abs_le_of_sq_le_sq' (by rw [h2]; linarith) hq.le).2
  -- slope
  have hsl : η / 4 ≤ 1 - 2 * e / (q + q1) := by
    have hq1e : e ≤ (1 - η / 4) * q1 := by
      have h0 : 0 ≤ (1 - η / 4) * q1 := mul_nonneg (by linarith) hq1.le
      refine (abs_le_of_sq_le_sq' ?_ h0).2
      rw [mul_pow, h1]
      have : e ^ 2 ≤ 1 := pow_le_one₀ (by linarith) he1
      nlinarith [sq_nonneg η, sq_nonneg e, mul_pos hη hη]
    have : 2 * e / (q + q1) ≤ 1 - η / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hd := dev_diff (p := q) (q := q1) (d := e) hq hq1
  have h3 : q ^ 2 - q1 ^ 2 = 2 * h * u := by rw [h2]; ring
  rw [h3] at hd
  have h4 := mul_le_mul_of_nonneg_left hsl hhu0
  have h5 : 2 * h * u * (η / 4) = η ^ 2 * u / 8 := by rw [hh]; ring
  rw [h5] at h4
  have hw : 0 ≤ u * (2 - u) := mul_nonneg hu (by linarith)
  have h6 : η * (u * (2 - u)) / (2 * N) ≤ e * (4 * η) * (u * (2 - u)) / (4 * N * q ^ 2 * q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : q ^ 2 * q ≤ 2 * e := by nlinarith [mul_le_mul hq2 hqb hq.le (by norm_num : (0:ℝ) ≤ 1.0201)]
    have := mul_le_mul_of_nonneg_left hc (show 0 ≤ η * (u * (2 - u)) * (4 * N) by positivity)
    linarith
  linarith

lemma sideA {a η u p p1 : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (ha : a = 1 - η) (hu : 0 ≤ u) (hu2 : u ≤ 2)
    (hp : 0 < p) (hp1 : 0 < p1) (h1 : p1 ^ 2 = (1 + a) ^ 2 + 9 / 16 * η ^ 2) (h2 : p ^ 2 = p1 ^ 2 - 2 * a * u) :
    p1 ≤ 2 ∧ 1 ≤ p1 ∧ (p1 - 1) ^ 2 - u ≤ (p - 1) ^ 2 ∧ (p1 - 1) ^ 2 - 2 * p ≤ (p - 1) ^ 2 := by
  have hau : 0 ≤ a * u := mul_nonneg (by rw [ha]; linarith) hu
  have hp12 : p1 ≤ 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [h1, ha]; nlinarith
  have hp11 : 1 ≤ p1 := by
    refine (abs_le_of_sq_le_sq' ?_ hp1.le).2
    rw [h1, ha]; nlinarith
  have hpp : p ≤ p1 := (abs_le_of_sq_le_sq' (by rw [h2]; linarith) hp1.le).2
  refine ⟨hp12, hp11, ?_, ?_⟩
  · have hd := dev_diff (p := p) (q := p1) (d := 1) hp hp1
    have h3 : p ^ 2 - p1 ^ 2 = -(2 * (a * u)) := by rw [h2]; ring
    rw [h3] at hd
    have h4 : 1 - 2 * 1 / (p + p1) ≤ 1 / 2 := by
      have : 1 / 2 ≤ 2 * 1 / (p + p1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * (a * u) by linarith)
    have h6 : a * u ≤ u := by rw [ha]; nlinarith
    linarith
  · nlinarith

lemma delta_sq {N δ : ℝ} (hN : 1 ≤ N) (hδ : δ = 5 / 4 * (1 + 1 / (16 * N))) : δ ^ 2 ≤ 1.8 := by
  have hN0 : 0 < N := by linarith
  have : 1 / (16 * N) ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h0 : 0 < 1 / (16 * N) := by positivity
  have : δ ≤ 1.3282 := by rw [hδ]; linarith
  have : 0 ≤ δ := by rw [hδ]; positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- the side condition for `o'` -/
lemma sideTot {N η h e a u p p1 q q1 δ β : ℝ} (hN : 1 ≤ N) (hη : 0 < η) (hη1 : η * (10 ^ 10 * N ^ 4) ≤ 1)
    (hδ : δ = 5 / 4 * (1 + 1 / (16 * N))) (hβ : β = 1 / (40 * N))
    (hh : h = η / 4) (he : e = 1 - h) (ha : a = 1 - η)
    (hu : 0 ≤ u) (hu2 : u ≤ 2) (hq : 0 < q) (hq1 : 0 < q1) (h1 : q1 ^ 2 = e ^ 2 + η) (h2 : q ^ 2 = q1 ^ 2 + 2 * h * u)
    (hp : 0 < p) (hp1 : 0 < p1) (g1 : p1 ^ 2 = (1 + a) ^ 2 + 9 / 16 * η ^ 2) (g2 : p ^ 2 = p1 ^ 2 - 2 * a * u) :
    (δ * η) ^ 2 * (p1 - 1) ^ 2 + β / e ^ 2 * (q1 - e) ^ 2 + β * η ^ 2 / 16 * u ≤
      (δ * η) ^ 2 * (p - 1) ^ 2 +
        β / e ^ 2 * ((q - e) ^ 2 + e * (4 * η) * (u * (2 - u)) / (4 * N * q ^ 2 * q)) := by
  have hN0 : 0 < N := by linarith
  have hN4 : 1 ≤ N ^ 4 := one_le_pow₀ hN
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have hη2 : η ≤ 1 / 100 := by nlinarith
  have hB := sideB hN hη hη2 hh he hu hu2 hq hq1 h1 h2
  obtain ⟨-, -, hA1, hA2⟩ := sideA hη hη2 ha hu hu2 hp hp1 g1 g2
  have he0 : 0.99 ≤ e := by rw [he, hh]; linarith
  have he1 : e ≤ 1 := by rw [he, hh]; linarith
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hw : 0 ≤ u * (2 - u) := mul_nonneg hu (by linarith)
  have hββ : β ≤ β / e ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : e ^ 2 ≤ 1 := pow_le_one₀ (by linarith) he1
    nlinarith
  set R := η ^ 2 * u / 8 + η * (u * (2 - u)) / (2 * N) with hR
  have hR0 : 0 ≤ R := by positivity
  have hB' : β / e ^ 2 * (q1 - e) ^ 2 + β * R ≤
      β / e ^ 2 * ((q - e) ^ 2 + e * (4 * η) * (u * (2 - u)) / (4 * N * q ^ 2 * q)) := by
    have := mul_le_mul_of_nonneg_left hB (show 0 ≤ β / e ^ 2 by positivity)
    have a2 := mul_le_mul_of_nonneg_right hββ hR0
    rw [hR] at a2 ⊢
    linarith
  have hδ1 : δ ^ 2 ≤ 1.8 := delta_sq hN hδ
  have hβR : β * R = β * η ^ 2 / 8 * u + β * η / (2 * N) * (u * (2 - u)) := by rw [hR]; ring
  have key : (δ * η) ^ 2 * (p1 - 1) ^ 2 + β * η ^ 2 / 16 * u ≤ (δ * η) ^ 2 * (p - 1) ^ 2 + β * R := by
    rw [hβR]
    by_cases hc : 144 * N ^ 2 * η ≤ 2 - u
    · have a1 := mul_le_mul_of_nonneg_left hA1 (sq_nonneg (δ * η))
      have a2 : (δ * η) ^ 2 * u ≤ β * η / (2 * N) * (u * (2 - u)) := by
        have b1 : β * η / (2 * N) = η / (80 * N ^ 2) := by rw [hβ]; field_simp; norm_num
        rw [b1]
        have b2 : η / (80 * N ^ 2) * (u * (144 * N ^ 2 * η)) = 1.8 * η ^ 2 * u := by field_simp; ring
        have b3 : η / (80 * N ^ 2) * (u * (144 * N ^ 2 * η)) ≤ η / (80 * N ^ 2) * (u * (2 - u)) := by gcongr
        have b4 : (δ * η) ^ 2 * u ≤ 1.8 * η ^ 2 * u := by rw [mul_pow]; gcongr
        linarith
      have a3 : 0 ≤ β * η ^ 2 / 16 * u := by positivity
      linarith
    · push Not at hc
      have hu1 : 1 ≤ u := by
        have : N ^ 2 * η ≤ N ^ 4 * η := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN (by norm_num)) hη.le
        linarith
      have hp2 : p ^ 2 ≤ 290 * N ^ 2 * η := by
        have c1 : p ^ 2 = 25 / 16 * η ^ 2 + 2 * ((1 - η) * (2 - u)) := by rw [g2, g1, ha]; ring
        have c2 : (1 - η) * (2 - u) ≤ 1 * (2 - u) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have c3 : η ^ 2 ≤ 1 * η := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hη.le
        have c4 : 1 * η ≤ N ^ 2 * η := mul_le_mul_of_nonneg_right hN2 hη.le
        rw [c1]; linarith
      have hpb : p ≤ 1 / (2400 * N) := by
        refine (abs_le_of_sq_le_sq' (hp2.trans ?_) (by positivity)).2
        rw [div_pow, le_div_iff₀ (by positivity)]
        calc 290 * N ^ 2 * η * (2400 * N) ^ 2 = 1670400000 * (η * N ^ 4) := by ring
          _ ≤ 1 ^ 2 := by nlinarith
      have a1 := mul_le_mul_of_nonneg_left hA2 (sq_nonneg (δ * η))
      have a2 : (δ * η) ^ 2 * (2 * p) ≤ β * η ^ 2 / 16 * u := by
        have b1 : (δ * η) ^ 2 * (2 * p) ≤ 1.8 * η ^ 2 * (2 * (1 / (2400 * N))) := by rw [mul_pow]; gcongr
        have b2 : 1.8 * η ^ 2 * (2 * (1 / (2400 * N))) ≤ β * η ^ 2 / 16 * 1 := by
          rw [hβ]
          have : 1.8 * η ^ 2 * (2 * (1 / (2400 * N))) = 0.0015 * (η ^ 2 / N) := by field_simp; norm_num
          rw [this]
          have : 1 / (40 * N) * η ^ 2 / 16 * 1 = 0.0015625 * (η ^ 2 / N) := by field_simp; norm_num
          rw [this]; gcongr; norm_num
        have b3 : β * η ^ 2 / 16 * 1 ≤ β * η ^ 2 / 16 * u := by gcongr
        linarith
      have a3 : 0 ≤ β * η / (2 * N) * (u * (2 - u)) := by positivity
      linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- the outward pushes win -/
lemma radial {N η h e a p1 q1 r δ β : ℝ} (hN : 1 ≤ N) (hη : 0 < η) (hη1 : η * (10 ^ 10 * N ^ 4) ≤ 1)
    (hδ : δ = 5 / 4 * (1 + 1 / (16 * N))) (hβ : β = 1 / (40 * N))
    (hh : h = η / 4) (he : e = 1 - h) (ha : a = 1 - η) (hr : 0 < r) (hr2 : r ^ 2 = (1 + h) ^ 2 + η)
    (hq1 : 0 < q1) (h1 : q1 ^ 2 = e ^ 2 + η)
    (hp1 : 0 < p1) (g1 : p1 ^ 2 = (1 + a) ^ 2 + 9 / 16 * η ^ 2) :
    2 * (5 / 4 * η - δ * η) * η / (5 / 4 * η) + β * (2 * (r - 1) * (1 + h) / r) +
      ((δ * η) ^ 2 * (2 * (p1 - 1) * (1 + a) / p1) + β / e ^ 2 * (2 * (q1 - e) * e / q1)) < 0 := by
  have hN0 : 0 < N := by linarith
  have hN4 : N ≤ N ^ 4 := le_self_pow₀ hN (by norm_num)
  have hη2 : η ≤ 1 / 10 ^ 10 := by nlinarith
  have he0 : 0.99 ≤ e := by rw [he, hh]; linarith
  have he1 : e ≤ 1 := by rw [he, hh]; linarith
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hh0 : 0 < h := by rw [hh]; positivity
  have t1 : 2 * (5 / 4 * η - δ * η) * η / (5 / 4 * η) = -(η / (8 * N)) := by
    rw [hδ]; field_simp; ring
  have hηs : 0 < η ^ 2 := by positivity
  have r1 : 1 ≤ r := (abs_le_of_sq_le_sq' (by rw [hr2, hh]; ring_nf; linarith) hr.le).2
  have r2 : r ≤ 1 + 0.8 * η := (abs_le_of_sq_le_sq' (by rw [hr2, hh]; ring_nf; linarith) (by positivity)).2
  have r3 : 1 + h ≤ r := (abs_le_of_sq_le_sq' (by rw [hr2]; linarith) hr.le).2
  have t2 : 2 * (r - 1) * (1 + h) / r ≤ 1.6 * η := by
    rw [div_le_iff₀ hr]
    have := mul_le_mul_of_nonneg_left r3 (show 0 ≤ 2 * (r - 1) by linarith)
    have := mul_le_mul_of_nonneg_right (show 2 * (r - 1) ≤ 1.6 * η by linarith) hr.le
    linarith
  have q2 : e ≤ q1 := (abs_le_of_sq_le_sq' (by rw [h1]; linarith) hq1.le).2
  have q3 : q1 ≤ e + 0.52 * η := (abs_le_of_sq_le_sq' (by
    rw [h1]
    have : 0.98 * η ≤ e * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    have e1 : (e + 0.52 * η) ^ 2 = e ^ 2 + 1.04 * (e * η) + 0.2704 * η ^ 2 := by ring
    rw [e1]; linarith) (by positivity)).2
  have t3 : 2 * (q1 - e) * e / q1 ≤ 1.04 * η := by
    rw [div_le_iff₀ hq1]
    have := mul_le_mul_of_nonneg_left q2 (show 0 ≤ 2 * (q1 - e) by linarith)
    have := mul_le_mul_of_nonneg_right (show 2 * (q1 - e) ≤ 1.04 * η by linarith) hq1.le
    linarith
  have t4 : β / e ^ 2 * (2 * (q1 - e) * e / q1) ≤ β * (1.1 * η) := by
    have : β / e ^ 2 ≤ β * 1.03 := by
      rw [div_le_iff₀ (by positivity)]
      have : 0.98 ≤ e ^ 2 := by nlinarith
      nlinarith
    calc _ ≤ β / e ^ 2 * (1.04 * η) := by gcongr
      _ ≤ β * 1.03 * (1.04 * η) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos hβ0 hη]
  obtain ⟨p2, p3, -, -⟩ := sideA (u := 0) hη (by linarith) ha le_rfl (by norm_num) hp1 hp1 g1 (by ring)
  have t5 : 2 * (p1 - 1) * (1 + a) / p1 ≤ 4 := by
    have ha2 : 1 + a ≤ p1 := (abs_le_of_sq_le_sq' (by rw [g1]; nlinarith) hp1.le).2
    rw [div_le_iff₀ hp1]
    have := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ 2 * (p1 - 1) by linarith)
    have := mul_le_mul_of_nonneg_right (show 2 * (p1 - 1) ≤ 4 by linarith) hp1.le
    linarith
  have hδ1 : δ ^ 2 ≤ 1.8 := delta_sq hN hδ
  have t6 : (δ * η) ^ 2 * (2 * (p1 - 1) * (1 + a) / p1) ≤ 7.2 * η ^ 2 := by
    calc _ ≤ (δ * η) ^ 2 * 4 := by gcongr
      _ = δ ^ 2 * (4 * η ^ 2) := by ring
      _ ≤ 1.8 * (4 * η ^ 2) := by gcongr
      _ = _ := by ring
  have t7 := mul_le_mul_of_nonneg_left t2 hβ0.le
  have t8 : β * (1.6 * η) + β * (1.1 * η) = 0.54 * (η / (8 * N)) := by rw [hβ]; field_simp; norm_num
  have t9 : 7.2 * η ^ 2 < 0.4 * (η / (8 * N)) := by
    have : 0.4 * (η / (8 * N)) = 0.05 * η / N := by field_simp; norm_num
    rw [this, lt_div_iff₀ hN0]
    have c1 : η * N ≤ 1 / 10 ^ 10 := by
      have := mul_le_mul_of_nonneg_left hN4 hη.le
      linarith
    have c2 := mul_le_mul_of_nonneg_left c1 hη.le
    have c3 : 7.2 * η ^ 2 * N = 7.2 * (η * (η * N)) := by ring
    rw [c3]; linarith
  rw [t1]
  have : 0 < η / (8 * N) := by positivity
  linarith
end HD
end

section
open scoped InnerProductSpace
namespace HD
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J]

/-- cost of a light point at `x`: masses `w`, positions `q`, preferred distances `d` -/
noncomputable def cost (w : J → ℝ) (q : J → E) (d : J → ℝ) (x : E) : ℝ :=
  ∑ j, w j * (‖x - q j‖ / d j - 1) ^ 2

lemma cost_nonneg {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (q : J → E) (d : J → ℝ) (x : E) : 0 ≤ cost w q d x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)

lemma cost_lip (w : J → ℝ) (q : J → E) (d : J → ℝ) :
    ∃ L, 0 < L ∧ ∀ x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → |cost w q d x - cost w q d y| ≤ L * ‖x - y‖ := by
  set l : J → ℝ := fun j => |w j| * (1 / |d j| * ((2 + ‖q j‖) / |d j| * 2 + 2)) with hl
  have hl0 : ∀ j, 0 ≤ l j := fun j => by simp only [hl]; positivity
  refine ⟨∑ j, l j + 1, by have := Finset.sum_nonneg fun j (_ : j ∈ univ) => hl0 j; linarith, fun x y hx hy => ?_⟩
  have h1 : |cost w q d x - cost w q d y| ≤ ∑ j, l j * ‖x - y‖ := by
    unfold cost
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    set A := ‖x - q j‖
    set B := ‖y - q j‖
    have hAB : |A - B| ≤ ‖x - y‖ := by
      have := abs_norm_sub_norm_le (x - q j) (y - q j)
      simpa using this
    have hA : A ≤ 2 + ‖q j‖ := (norm_sub_le _ _).trans (by linarith)
    have hB : B ≤ 2 + ‖q j‖ := (norm_sub_le _ _).trans (by linarith)
    have hA0 : 0 ≤ A := norm_nonneg _
    have hB0 : 0 ≤ B := norm_nonneg _
    have e1 : w j * (A / d j - 1) ^ 2 - w j * (B / d j - 1) ^ 2 =
        w j * ((1 / d j * (A - B)) * (A / d j + B / d j - 2)) := by ring
    rw [e1, abs_mul, abs_mul, abs_mul, abs_div, abs_one]
    have e2 : |A / d j + B / d j - 2| ≤ (2 + ‖q j‖) / |d j| * 2 + 2 := by
      have a1 := abs_sub (A / d j + B / d j) 2
      have a2 := abs_add_le (A / d j) (B / d j)
      rw [abs_div, abs_div, abs_of_nonneg hA0, abs_of_nonneg hB0] at a2
      have a3 : A / |d j| ≤ (2 + ‖q j‖) / |d j| := by gcongr
      have a4 : B / |d j| ≤ (2 + ‖q j‖) / |d j| := by gcongr
      have a5 : |(2:ℝ)| = 2 := by norm_num
      linarith
    calc _ ≤ |w j| * (1 / |d j| * ‖x - y‖ * ((2 + ‖q j‖) / |d j| * 2 + 2)) := by gcongr
      _ = _ := by simp only [hl]; ring
  refine h1.trans ?_
  rw [← Finset.sum_mul, add_mul]
  have := norm_nonneg (x - y)
  linarith

lemma cost_deriv (w : J → ℝ) (q : J → E) (d : J → ℝ) {e : E} (he : ∀ j, e ≠ q j) :
    ∃ V' : E →L[ℝ] ℝ, HasStrictFDerivAt (cost w q d) V' e ∧
      V' e = ∑ j, w j * (2 * (‖e - q j‖ / d j - 1) * (⟪e - q j, e⟫_ℝ / ‖e - q j‖ / d j)) := by
  have h : ∀ j, ∃ V' : E →L[ℝ] ℝ, HasStrictFDerivAt (fun x => w j * (‖x - q j‖ / d j - 1) ^ 2) V' e ∧
      V' e = w j * (2 * (‖e - q j‖ / d j - 1) * (⟪e - q j, e⟫_ℝ / ‖e - q j‖ / d j)) := by
    intro j
    have hne : ‖e - q j‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (he j))
    have h1 : HasStrictFDerivAt (fun x : E => x - q j) (ContinuousLinearMap.id ℝ E) e :=
      (hasStrictFDerivAt_id e).sub_const (q j)
    have h2 := (hasStrictFDerivAt_norm_sq (e - q j)).comp e h1
    have h3 := h2.sqrt (by simpa using hne)
    have h4 := (((h3.mul_const (d j)⁻¹).sub_const 1).pow 2).const_mul (w j)
    refine ⟨_, h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_), ?_⟩
    · simp [Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv]
    · simp [Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv]
      left; left; rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
  choose V' h1 h2 using h
  refine ⟨∑ j, V' j, ?_, ?_⟩
  · unfold cost
    exact HasStrictFDerivAt.fun_sum fun j _ => h1 j
  · rw [sum_apply]
    exact Finset.sum_congr rfl fun j _ => h2 j
end HD
end

section
open scoped InnerProductSpace
namespace HD
open Finset

abbrev Sp (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
/-- light part of the frame: `(false,i,σ)` is `A_i^σ`, `(true,i,σ)` is `B_i^σ` -/
abbrev J (n : ℕ) := Bool × Fin n × Bool

noncomputable def sg (σ : Bool) : ℝ := if σ then 1 else -1

/-- the point `x₀ e₀ + t e_{i+1}` -/
noncomputable def P2 {n : ℕ} (x t : ℝ) (i : Fin n) : Sp n :=
  EuclideanSpace.single 0 x + EuclideanSpace.single i.succ t

noncomputable def e0 (n : ℕ) : Sp n := EuclideanSpace.single 0 1

lemma norm_e0 (n : ℕ) : ‖e0 n‖ = 1 := by simp [e0]

lemma inner_P2 {n : ℕ} (y : Sp n) (x t : ℝ) (i : Fin n) : ⟪y, P2 x t i⟫_ℝ = x * y 0 + t * y i.succ := by
  simp [P2, inner_add_right, EuclideanSpace.inner_single_right]

lemma norm_P2 {n : ℕ} (x t : ℝ) (i : Fin n) : ‖P2 x t i‖ ^ 2 = x ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_P2]
  simp [P2, (Fin.succ_ne_zero i).symm, Fin.succ_ne_zero i]; ring

lemma dist_P2 {n : ℕ} (y : Sp n) (x t : ℝ) (i : Fin n) :
    ‖y - P2 x t i‖ = √(‖y‖ ^ 2 + x ^ 2 + t ^ 2 - 2 * x * y 0 - 2 * t * y i.succ) := by
  rw [← Real.sqrt_sq (norm_nonneg (y - P2 x t i)), norm_sub_sq_real, inner_P2, norm_P2]
  congr 1; ring

noncomputable def qJ {n : ℕ} (a α h b : ℝ) : J n → Sp n
  | (false, i, σ) => P2 (-a) (sg σ * α) i
  | (true, i, σ) => P2 h (sg σ * b) i

def cJ {n : ℕ} {R : Type*} (u v : R) : J n → R
  | (false, _, _) => u
  | (true, _, _) => v

lemma sum_J {n : ℕ} (f : J n → ℝ) :
    ∑ j, f j = ∑ i, (f (false, i, true) + f (false, i, false)) + ∑ i, (f (true, i, true) + f (true, i, false)) := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_prod_type]; ring

/-- the cost on the unit sphere through `mc` -/
lemma cost_mc {n : ℕ} (hn : 0 < n) {a α h b wA wB dA dB : ℝ} (hA : dA ≠ 0) (hB : dB ≠ 0) {x : Sp n} (hx : ‖x‖ = 1) :
    cost (cJ (wA / (2 * n)) (wB / (2 * n))) (qJ a α h b) (cJ dA dB) x =
      wA / dA ^ 2 * mc (1 + a ^ 2 + α ^ 2 + 2 * a * x 0) (2 * α) dA (fun i : Fin n => x i.succ) +
      wB / dB ^ 2 * mc (1 + h ^ 2 + b ^ 2 - 2 * h * x 0) (2 * b) dB (fun i : Fin n => x i.succ) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold cost
  rw [sum_J]
  have e1 : ∀ (d r : ℝ), d ≠ 0 → (r / d - 1) ^ 2 = (r - d) ^ 2 / d ^ 2 := fun d r hd => by field_simp
  simp only [cJ, qJ, dist_P2, sg, hx, e1 _ _ hA, e1 _ _ hB, mc, ite_true, Bool.false_eq_true, ite_false]
  rw [mul_div_assoc', mul_div_assoc', Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have a1 : (1:ℝ) ^ 2 + (-a) ^ 2 + (1 * α) ^ 2 - 2 * (-a) * x 0 - 2 * (1 * α) * x i.succ =
      1 + a ^ 2 + α ^ 2 + 2 * a * x 0 - 2 * α * x i.succ := by ring
    have a2 : (1:ℝ) ^ 2 + (-a) ^ 2 + (-1 * α) ^ 2 - 2 * (-a) * x 0 - 2 * (-1 * α) * x i.succ =
      1 + a ^ 2 + α ^ 2 + 2 * a * x 0 + 2 * α * x i.succ := by ring
    rw [a1, a2]; field_simp; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    have a1 : (1:ℝ) ^ 2 + h ^ 2 + (1 * b) ^ 2 - 2 * h * x 0 - 2 * (1 * b) * x i.succ =
      1 + h ^ 2 + b ^ 2 - 2 * h * x 0 - 2 * b * x i.succ := by ring
    have a2 : (1:ℝ) ^ 2 + h ^ 2 + (-1 * b) ^ 2 - 2 * h * x 0 - 2 * (-1 * b) * x i.succ =
      1 + h ^ 2 + b ^ 2 - 2 * h * x 0 + 2 * b * x i.succ := by ring
    rw [a1, a2]; field_simp; ring

lemma unit_sq {n : ℕ} {x : Sp n} (hx : ‖x‖ = 1) : ∑ i : Fin n, x i.succ ^ 2 = 1 - x 0 ^ 2 := by
  have := EuclideanSpace.norm_sq_eq x
  rw [hx, Fin.sum_univ_succ] at this
  simp only [Real.norm_eq_abs, sq_abs] at this
  linarith

lemma unit_coord {n : ℕ} {x : Sp n} (hx : ‖x‖ = 1) (i : Fin n) : x i.succ ^ 2 ≤ 1 - x 0 ^ 2 := by
  rw [← unit_sq hx]
  exact Finset.single_le_sum (f := fun i : Fin n => x i.succ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

/-- the squared distances are nonnegative, so `mc_ge` applies -/
lemma arg_ok {c v a α : ℝ} (hv : v ^ 2 ≤ 1 - c ^ 2) : |2 * α * v| ≤ 1 + a ^ 2 + α ^ 2 - 2 * a * c := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (c - a), sq_nonneg (v - α), sq_nonneg (v + α)]
end HD
end

section
open scoped InnerProductSpace
namespace HD
open Finset

/-- all constants of the frame -/
structure Con (n : ℕ) where
  N : ℝ
  η : ℝ
  h : ℝ
  b : ℝ
  e : ℝ
  a : ℝ
  δ : ℝ
  β : ℝ
  hn : 0 < n
  hNn : N = n
  hη : 0 < η
  hη1 : η * (10 ^ 10 * N ^ 4) ≤ 1
  hh : h = η / 4
  hb : 0 < b
  hb2 : b ^ 2 = η
  he : e = 1 - h
  ha : a = 1 - η
  hδ : δ = 5 / 4 * (1 + 1 / (16 * N))
  hβ : β = 1 / (40 * N)

namespace Con
variable {n : ℕ} (C : Con n)

lemma hN : 1 ≤ C.N := by rw [C.hNn]; exact_mod_cast C.hn
lemma hηs : C.η ≤ 1 / 10 ^ 10 := by
  have := one_le_pow₀ C.hN (n := 4)
  have := mul_le_mul_of_nonneg_left this C.hη.le
  have := C.hη1
  linarith
lemma hδ0 : 0 < C.δ := by have := C.hN; rw [C.hδ]; positivity
lemma hβ0 : 0 < C.β := by have := C.hN; rw [C.hβ]; positivity
lemma he0 : 0.99 ≤ C.e := by have := C.hηs; rw [C.he, C.hh]; linarith
lemma ha0 : 0.99 ≤ C.a := by have := C.hηs; rw [C.ha]; linarith
lemma hh0 : 0 < C.h := by have := C.hη; rw [C.hh]; positivity

noncomputable def q : J n → Sp n := qJ C.a (3 / 4 * C.η) C.h C.b
noncomputable def w : J n → ℝ := cJ ((C.δ * C.η) ^ 2 / (2 * n)) (C.β / (2 * n))
noncomputable def Vo : Sp n → ℝ := cost C.w C.q (cJ (C.δ * C.η) 1)
noncomputable def Vp : Sp n → ℝ := cost C.w C.q (cJ 1 C.e)

lemma w_pos (j : J n) : 0 < C.w j := by
  have hn : (0:ℝ) < n := by exact_mod_cast C.hn
  have := C.hδ0; have := C.hβ0; have := C.hη
  obtain ⟨t, i, σ⟩ := j
  cases t <;> simp only [w, cJ] <;> positivity

lemma succ_e0 (i : Fin n) : (e0 n) i.succ = 0 := by simp [e0, Fin.succ_ne_zero]
lemma zero_e0 : (e0 n) 0 = 1 := by simp [e0]

set_option maxHeartbeats 1000000 in
lemma growth_o {u : Sp n} (hu : ‖u‖ = 1) :
    C.Vo (-e0 n) + 1 / (80 * C.N) * ‖u - -e0 n‖ ^ 2 ≤ C.Vo u := by
  have hn := C.hn
  have hη := C.hη
  have hηs := C.hηs
  have hδ := C.hδ0
  have hβ := C.hβ0
  have hN := C.hN
  have hd0 : C.δ * C.η ≠ 0 := by positivity
  have hc := unit_sq hu
  have hci := fun i => unit_coord hu i
  have hS0 : 0 ≤ 1 - u 0 ^ 2 := by rw [← hc]; positivity
  set c := u 0 with hcd
  have hc1 : -1 ≤ c := by nlinarith
  have hc2 : c ≤ 1 := by nlinarith
  have hnorm : ‖u - -e0 n‖ ^ 2 = 2 * (1 + c) := by
    rw [norm_sub_sq_real, hu, norm_neg, norm_e0, inner_neg_right, e0, EuclideanSpace.inner_single_right]
    simp; ring
  unfold Vo w q
  rw [cost_mc hn hd0 one_ne_zero hu, cost_mc hn hd0 one_ne_zero (by rw [norm_neg, norm_e0])]
  have hz : (fun i : Fin n => (-e0 n) i.succ) = 0 := by funext i; simp [succ_e0]
  have hz0 : (-e0 n) 0 = -1 := by simp [zero_e0]
  rw [hz, hz0, mc_zero hn, mc_zero hn, hnorm, ← hcd]
  have w1 : (C.δ * C.η) ^ 2 / (C.δ * C.η) ^ 2 = 1 := div_self (by positivity)
  rw [w1, one_mul, one_mul, one_pow, div_one]
  -- A
  have ha0 := C.ha0
  have QA : 1 + C.a ^ 2 + (3 / 4 * C.η) ^ 2 + 2 * C.a * c = 25 / 16 * C.η ^ 2 + 2 * C.a * (1 + c) := by
    rw [C.ha]; ring
  have QA0 : 1 + C.a ^ 2 + (3 / 4 * C.η) ^ 2 + 2 * C.a * -1 = (5 / 4 * C.η) ^ 2 := by
    rw [C.ha]; ring
  have hQA : 0 < 25 / 16 * C.η ^ 2 + 2 * C.a * (1 + c) := by
    have := mul_nonneg (show 0 ≤ C.a by linarith) (show 0 ≤ 1 + c by linarith)
    have : 0 < C.η ^ 2 := by positivity
    linarith
  have mA := mc_ge hn hQA (show 0 ≤ C.δ * C.η by positivity) (s := 2 * (3 / 4 * C.η)) (fun i : Fin n => u i.succ)
    (fun i => by
      have := arg_ok (a := -C.a) (α := 3 / 4 * C.η) (hci i)
      rw [← QA]; convert this using 1; ring)
  rw [hc] at mA
  have pA := pinA hN hη (by linarith) C.ha (show 0 ≤ 1 + c by linarith) (by linarith) (Real.sqrt_pos.2 hQA)
    (Real.sq_sqrt hQA.le)
  simp only [← C.hδ] at pA
  rw [QA, QA0, Real.sqrt_sq (by positivity)]
  rw [Real.sq_sqrt hQA.le, C.hNn] at pA
  have eA : C.δ * C.η * (2 * (3 / 4 * C.η)) ^ 2 * (1 - c ^ 2) = C.δ * C.η * (3 / 2 * C.η) ^ 2 * ((1 + c) * (2 - (1 + c))) := by ring
  rw [eA] at mA
  -- B
  have hh0 := C.hh0
  have QB : 1 + C.h ^ 2 + C.b ^ 2 - 2 * C.h * c = ((1 + C.h) ^ 2 + C.η) - 2 * C.h * (1 + c) := by rw [C.hb2]; ring
  have QB0 : 1 + C.h ^ 2 + C.b ^ 2 - 2 * C.h * -1 = (1 + C.h) ^ 2 + C.η := by rw [C.hb2]; ring
  have hQB : 0 < 1 + C.h ^ 2 + C.b ^ 2 - 2 * C.h * c := by
    have : C.h ≤ 1 / 100 := by rw [C.hh]; linarith
    nlinarith [sq_nonneg C.h, sq_nonneg C.b]
  have mB := mc_ge hn hQB zero_le_one (s := 2 * C.b) (fun i : Fin n => u i.succ)
    (fun i => arg_ok (hci i))
  have pB := pinB hη (by linarith) C.hh (show 0 ≤ 1 + c by linarith) (by linarith) rfl QB
  have mB' : 0 ≤ 1 * (2 * C.b) ^ 2 * (∑ i : Fin n, u i.succ ^ 2) / (4 * n * (1 + C.h ^ 2 + C.b ^ 2 - 2 * C.h * c) * √(1 + C.h ^ 2 + C.b ^ 2 - 2 * C.h * c)) := by
    positivity
  rw [QB0]
  have fB := mul_le_mul_of_nonneg_left (pB.trans (le_trans (le_add_of_nonneg_right mB') mB)) hβ.le
  have small : C.β * (C.η ^ 2 * (1 + c)) ≤ (1 + c) / (40 * C.N) := by
    have : C.η ^ 2 ≤ 1 := by nlinarith
    calc _ ≤ C.β * (1 * (1 + c)) := by
          apply mul_le_mul_of_nonneg_left _ hβ.le
          exact mul_le_mul_of_nonneg_right this (by linarith)
      _ = _ := by rw [C.hβ]; ring
  have e5 : 1 / (80 * C.N) * (2 * (1 + c)) = (1 + c) / (40 * C.N) := by field_simp; ring
  have e6 : (1 + c) / (20 * C.N) = (1 + c) / (40 * C.N) + (1 + c) / (40 * C.N) := by field_simp; ring
  rw [e5]
  rw [← C.hNn] at pA mA
  rw [e6] at pA
  linarith

set_option maxHeartbeats 1000000 in
lemma growth_p {u : Sp n} (hu : ‖u‖ = 1) :
    C.Vp (e0 n) + C.β * C.η ^ 2 / 32 * ‖u - e0 n‖ ^ 2 ≤ C.Vp u := by
  have hn := C.hn
  have hη := C.hη
  have hηs := C.hηs
  have hδ := C.hδ0
  have hβ := C.hβ0
  have hN := C.hN
  have he0 := C.he0
  have hene : C.e ≠ 0 := by linarith
  have hc := unit_sq hu
  have hci := fun i => unit_coord hu i
  have hS0 : 0 ≤ 1 - u 0 ^ 2 := by rw [← hc]; positivity
  set c := u 0 with hcd
  have hc1 : -1 ≤ c := by nlinarith
  have hc2 : c ≤ 1 := by nlinarith
  have hnorm : ‖u - e0 n‖ ^ 2 = 2 * (1 - c) := by
    rw [norm_sub_sq_real, hu, norm_e0, e0, EuclideanSpace.inner_single_right]
    simp; ring
  unfold Vp w q
  rw [cost_mc hn one_ne_zero hene hu, cost_mc hn one_ne_zero hene (norm_e0 n)]
  have hz : (fun i : Fin n => (e0 n) i.succ) = 0 := by funext i; simp [succ_e0]
  rw [hz, zero_e0, mc_zero hn, mc_zero hn, hnorm, ← hcd, one_pow, div_one]
  have ha0 := C.ha0
  have hh0 := C.hh0
  have hQA : 0 < 1 + C.a ^ 2 + (3 / 4 * C.η) ^ 2 + 2 * C.a * c := by
    have : 1 + C.a ^ 2 + (3 / 4 * C.η) ^ 2 + 2 * C.a * c = 25 / 16 * C.η ^ 2 + 2 * C.a * (1 + c) := by rw [C.ha]; ring
    rw [this]
    have := mul_nonneg (show 0 ≤ C.a by linarith) (show 0 ≤ 1 + c by linarith)
    have : 0 < C.η ^ 2 := by positivity
    linarith
  have hQB : 0 < 1 + C.h ^ 2 + C.b ^ 2 - 2 * C.h * c := by
    have : C.h ≤ 1 / 100 := by rw [C.hh]; linarith
    nlinarith [sq_nonneg C.h, sq_nonneg C.b]
  have hQA1 : 0 < 1 + C.a ^ 2 + (3 / 4 * C.η) ^ 2 + 2 * C.a * 1 := by positivity
  have QB1 : 1 + C.h ^ 2 + C.b ^ 2 - 2 * C.h * 1 = C.e ^ 2 + C.η := by rw [C.hb2, C.he]; ring
  have hQB1 : 0 < 1 + C.h ^ 2 + C.b ^ 2 - 2 * C.h * 1 := by rw [QB1]; positivity
  have mA := mc_ge hn hQA zero_le_one (s := 2 * (3 / 4 * C.η)) (fun i : Fin n => u i.succ)
    (fun i => by
      have := arg_ok (a := -C.a) (α := 3 / 4 * C.η) (hci i)
      convert this using 1; ring)
  have mA' : 0 ≤ 1 * (2 * (3 / 4 * C.η)) ^ 2 * (∑ i : Fin n, u i.succ ^ 2) / (4 * n * (1 + C.a ^ 2 + (3 / 4 * C.η) ^ 2 + 2 * C.a * c) * √(1 + C.a ^ 2 + (3 / 4 * C.η) ^ 2 + 2 * C.a * c)) := by
    positivity
  have mB := mc_ge hn hQB (show 0 ≤ C.e by linarith) (s := 2 * C.b) (fun i : Fin n => u i.succ)
    (fun i => arg_ok (hci i))
  rw [hc] at mB
  have T := sideTot hN hη C.hη1 C.hδ C.hβ C.hh C.he C.ha (show 0 ≤ 1 - c by linarith) (by linarith)
    (Real.sqrt_pos.2 hQB) (Real.sqrt_pos.2 hQB1)
    (by rw [Real.sq_sqrt hQB1.le, QB1]) (by rw [Real.sq_sqrt hQB1.le, Real.sq_sqrt hQB.le]; ring)
    (Real.sqrt_pos.2 hQA) (Real.sqrt_pos.2 hQA1)
    (by rw [Real.sq_sqrt hQA1.le]; ring) (by rw [Real.sq_sqrt hQA1.le, Real.sq_sqrt hQA.le]; ring)
  rw [Real.sq_sqrt hQB.le] at T
  have eB : C.e * (2 * C.b) ^ 2 * (1 - c ^ 2) = C.e * (4 * C.η) * ((1 - c) * (2 - (1 - c))) := by
    rw [mul_pow, C.hb2]; ring
  rw [eB, ← C.hNn] at mB
  have fA := mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right mA') mA) (sq_nonneg (C.δ * C.η))
  have fB := mul_le_mul_of_nonneg_left mB (show 0 ≤ C.β / C.e ^ 2 by positivity)
  have e5 : C.β * C.η ^ 2 / 32 * (2 * (1 - c)) = C.β * C.η ^ 2 / 16 * (1 - c) := by ring
  rw [e5]
  linarith

end Con
end HD
end

section
open scoped InnerProductSpace
namespace HD
open Finset
namespace Con
variable {n : ℕ} (C : Con n)

lemma d_o (i : Fin n) (σ : Bool) : ‖-e0 n - C.q (false, i, σ)‖ = 5 / 4 * C.η := by
  have hη := C.hη
  have hs : sg σ ^ 2 = 1 := by cases σ <;> simp [sg]
  rw [q, qJ, dist_P2, norm_neg, norm_e0]
  simp only [PiLp.neg_apply, succ_e0, zero_e0]
  rw [show (1:ℝ) ^ 2 + (-C.a) ^ 2 + (sg σ * (3 / 4 * C.η)) ^ 2 - 2 * -C.a * -1 - 2 * (sg σ * (3 / 4 * C.η)) * -0 = (5 / 4 * C.η) ^ 2 by
    rw [mul_pow, hs, C.ha]; ring, Real.sqrt_sq (by positivity)]

lemma d_oB (i : Fin n) (σ : Bool) : ‖-e0 n - C.q (true, i, σ)‖ = √((1 + C.h) ^ 2 + C.η) := by
  have hs : sg σ ^ 2 = 1 := by cases σ <;> simp [sg]
  rw [q, qJ, dist_P2, norm_neg, norm_e0]
  simp only [PiLp.neg_apply, succ_e0, zero_e0]
  congr 1; rw [mul_pow, hs, C.hb2]; ring

lemma d_p (i : Fin n) (σ : Bool) : ‖e0 n - C.q (false, i, σ)‖ = √((1 + C.a) ^ 2 + 9 / 16 * C.η ^ 2) := by
  have hs : sg σ ^ 2 = 1 := by cases σ <;> simp [sg]
  rw [q, qJ, dist_P2, norm_e0]
  simp only [succ_e0, zero_e0]
  congr 1; rw [mul_pow, hs]; ring

lemma d_pB (i : Fin n) (σ : Bool) : ‖e0 n - C.q (true, i, σ)‖ = √(C.e ^ 2 + C.η) := by
  have hs : sg σ ^ 2 = 1 := by cases σ <;> simp [sg]
  rw [q, qJ, dist_P2, norm_e0]
  simp only [succ_e0, zero_e0]
  congr 1; rw [mul_pow, hs, C.hb2, C.he]; ring

lemma in_q (t : Bool) (i : Fin n) (σ : Bool) (y : ℝ) (hy : y ^ 2 = 1) :
    ⟪y • e0 n - C.q (t, i, σ), y • e0 n⟫_ℝ = 1 - y * (if t then C.h else -C.a) := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e0,
    real_inner_comm, q]
  cases t <;> simp only [qJ, inner_P2] <;> simp [succ_e0, zero_e0] <;> linear_combination hy

lemma pos_o : 0 < √((1 + C.h) ^ 2 + C.η) := by have := C.hη; positivity
lemma pos_p : 0 < √((1 + C.a) ^ 2 + 9 / 16 * C.η ^ 2) := by have := C.hη; positivity
lemma pos_pB : 0 < √(C.e ^ 2 + C.η) := by have := C.hη; positivity

/-- both derivatives exist and their radial parts add up to something negative -/
lemma derivs : ∃ (U W : Sp n →L[ℝ] ℝ), HasStrictFDerivAt C.Vo U (-e0 n) ∧ HasStrictFDerivAt C.Vp W (e0 n) ∧
    U (-e0 n) + W (e0 n) < 0 := by
  have hη := C.hη
  have hδ := C.hδ0
  have hn' : (0:ℝ) < n := by exact_mod_cast C.hn
  have he0 := C.he0
  have p1 := C.pos_o
  have p2 := C.pos_p
  have p3 := C.pos_pB
  have hne : ∀ j, -e0 n ≠ C.q j := by
    rintro ⟨t, i, σ⟩ h
    have h' : ‖-e0 n - C.q (t, i, σ)‖ = 0 := by rw [h, sub_self, norm_zero]
    cases t
    · rw [d_o] at h'; linarith
    · rw [d_oB] at h'; linarith
  have hne' : ∀ j, e0 n ≠ C.q j := by
    rintro ⟨t, i, σ⟩ h
    have h' : ‖e0 n - C.q (t, i, σ)‖ = 0 := by rw [h, sub_self, norm_zero]
    cases t
    · rw [d_p] at h'; linarith
    · rw [d_pB] at h'; linarith
  obtain ⟨U, hU, hU2⟩ := cost_deriv C.w C.q (cJ (C.δ * C.η) 1) hne
  obtain ⟨W, hW, hW2⟩ := cost_deriv C.w C.q (cJ 1 C.e) hne'
  refine ⟨U, W, hU, hW, ?_⟩
  have i1 : ∀ t i σ, ⟪-e0 n - C.q (t, i, σ), -e0 n⟫_ℝ = 1 - -1 * (if t then C.h else -C.a) := by
    intro t i σ; have := C.in_q t i σ (-1) (by norm_num); simpa using this
  have i2 : ∀ t i σ, ⟪e0 n - C.q (t, i, σ), e0 n⟫_ℝ = 1 - 1 * (if t then C.h else -C.a) := by
    intro t i σ; have := C.in_q t i σ 1 (by norm_num); simpa using this
  rw [hU2, hW2, sum_J, sum_J]
  simp only [d_o, d_oB, d_p, d_pB, i1, i2, w, cJ, ite_true, Bool.false_eq_true, ite_false, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have R := radial C.hN hη C.hη1 C.hδ C.hβ C.hh C.he C.ha p1 (Real.sq_sqrt (by positivity)) p3
    (Real.sq_sqrt (by positivity)) p2 (Real.sq_sqrt (by positivity))
  refine lt_of_eq_of_lt ?_ R
  have ea : 1 - -1 * -C.a = C.η := by rw [C.ha]; ring
  have eh : 1 - 1 * C.h = C.e := by rw [C.he]; ring
  rw [ea, eh]
  have hene : C.e ≠ 0 := by linarith
  generalize √((1 + C.h) ^ 2 + C.η) = r at *
  generalize √((1 + C.a) ^ 2 + 9 / 16 * C.η ^ 2) = p at *
  generalize √(C.e ^ 2 + C.η) = s at *
  field_simp
  ring

/-- the two light points settle more than 2 apart when the light masses are small -/
theorem wide : ∃ s₀ > 0, ∀ s, 0 < s → s < s₀ → ∀ x x' : Sp n,
    (∀ y, (‖x‖ - 1) ^ 2 + s * C.Vo x ≤ (‖y‖ - 1) ^ 2 + s * C.Vo y) →
    (∀ y, (‖x'‖ - 1) ^ 2 + s * C.Vp x' ≤ (‖y‖ - 1) ^ 2 + s * C.Vp y) → 2 < ‖x - x'‖ := by
  obtain ⟨U, W, hU, hW, hlt⟩ := C.derivs
  have hN : 0 < C.N := by linarith [C.hN]
  have hη := C.hη
  have hβ := C.hβ0
  set κ := -(U (-e0 n) + W (e0 n)) / 8 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hw := fun j => (C.w_pos j).le
  obtain ⟨s1, h1, H1⟩ := settle_near (V := C.Vo) (by rw [norm_neg, norm_e0]) (cost_nonneg hw _ _) (cost_lip _ _ _) hU
    (by positivity) (fun u hu => C.growth_o hu) hκ0
  obtain ⟨s2, h2, H2⟩ := settle_near (V := C.Vp) (norm_e0 n) (cost_nonneg hw _ _) (cost_lip _ _ _) hW
    (by positivity) (fun u hu => C.growth_p hu) hκ0
  refine ⟨min s1 s2, by positivity, fun s hs hss x x' hx hx' => ?_⟩
  have a1 := H1 s hs (hss.trans_le (min_le_left _ _)) x hx
  have a2 := H2 s hs (hss.trans_le (min_le_right _ _)) x' hx'
  have a3 : ⟪x' - x, e0 n⟫_ℝ ≤ ‖x' - x‖ := by
    have := real_inner_le_norm (x' - x) (e0 n)
    rwa [norm_e0, mul_one] at this
  rw [inner_sub_left] at a3
  rw [inner_neg_right] at a1
  rw [norm_sub_rev]
  have a4 : U (-e0 n) + W (e0 n) = -(8 * κ) := by rw [hκ]; ring
  have a5 := mul_pos hκ0 hs
  have a6 : s * U (-e0 n) / 2 + s * W (e0 n) / 2 = -(4 * (κ * s)) := by
    have : s * U (-e0 n) / 2 + s * W (e0 n) / 2 = s * (U (-e0 n) + W (e0 n)) / 2 := by ring
    rw [this, a4]; ring
  linarith

end Con
end HD
end

section
namespace HD
open Finset
variable {S : Type*} [Fintype S]

def gd {K : ℕ} (p q : S → Fin (K + 1)) : ℕ := univ.sup fun s => Nat.dist (p s) (q s)

lemma gd_le {K : ℕ} {p q : S → Fin (K + 1)} {n : ℕ} : gd p q ≤ n ↔ ∀ s, Nat.dist (p s) (q s) ≤ n := by
  simp [gd, Finset.sup_le_iff]
lemma gd_comm {K : ℕ} (p q : S → Fin (K + 1)) : gd p q = gd q p := by simp [gd, Nat.dist_comm]
lemma gd_tri {K : ℕ} (p q r : S → Fin (K + 1)) : gd p r ≤ gd p q + gd q r := by
  rw [gd_le]; intro s
  have h1 := gd_le.1 (le_refl (gd p q)) s
  have h2 := gd_le.1 (le_refl (gd q r)) s
  simp only [Nat.dist] at *; omega
lemma gd_self {K : ℕ} (p : S → Fin (K + 1)) : gd p p = 0 := by
  have : gd p p ≤ 0 := by rw [gd_le]; simp
  omega
lemma gd_le_K {K : ℕ} (p q : S → Fin (K + 1)) : gd p q ≤ K := by
  rw [gd_le]; intro s
  have h1 := (p s).2; have h2 := (q s).2
  simp only [Nat.dist]; omega

/-- grid points of `{0,…,K}^S`, the point `p` with `M p` copies -/
abbrev GV (K : ℕ) (M : (S → Fin (K + 1)) → ℕ) := Σ p : S → Fin (K + 1), Fin (M p)

/-- king's graph with blown-up vertices -/
def gking (K : ℕ) (M : (S → Fin (K + 1)) → ℕ) : SimpleGraph (GV K M) where
  Adj u v := u ≠ v ∧ gd u.1 v.1 ≤ 1
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [gd_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

variable {K : ℕ} {M : (S → Fin (K + 1)) → ℕ}

lemma gwalk_ge {u v : GV K M} (w : (gking K M).Walk u v) : gd u.1 v.1 ≤ w.length := by
  induction w with
  | nil => simp [gd_self]
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h2 := h.2
    exact (gd_tri _ _ _).trans (by rw [add_comm]; exact Nat.add_le_add ih h2)

/-- one step from `a` towards `b` -/
def stp (a b : ℕ) : ℕ := if a < b then a + 1 else if b < a then a - 1 else a

lemma gexists_walk (hM : ∀ p, 0 < M p) : ∀ (n : ℕ) (u v : GV K M),
    gd u.1 v.1 = n + 1 → ∃ w : (gking K M).Walk u v, w.length ≤ n + 1 := by
  intro n
  induction n with
  | zero =>
    intro u v h
    have hne : u ≠ v := by rintro rfl; simp [gd_self] at h
    exact ⟨SimpleGraph.Walk.cons ⟨hne, h.le⟩ SimpleGraph.Walk.nil, le_rfl⟩
  | succ n ih =>
    rintro u v h
    let p : S → Fin (K + 1) := fun s => ⟨stp (u.1 s) (v.1 s), by
      have h1 := (u.1 s).2; have h2 := (v.1 s).2
      unfold stp; split_ifs <;> omega⟩
    let m : GV K M := ⟨p, ⟨0, hM _⟩⟩
    have hs := gd_le.1 h.le
    have e1 : gd m.1 v.1 ≤ n + 1 := by
      rw [gd_le]; intro s
      have := hs s
      simp only [m, p, stp, Nat.dist] at this ⊢; split_ifs <;> omega
    have e2 : gd u.1 m.1 ≤ 1 := by
      rw [gd_le]; intro s
      simp only [m, p, stp, Nat.dist]; split_ifs <;> omega
    have e3 := gd_tri u.1 m.1 v.1
    have e4 : gd m.1 v.1 = n + 1 := by omega
    obtain ⟨w, hw⟩ := ih m v e4
    have hne : u ≠ m := by intro hh; rw [← hh] at e4; omega
    have hadj : (gking K M).Adj u m := ⟨hne, e2⟩
    exact ⟨SimpleGraph.Walk.cons hadj w, by rw [SimpleGraph.Walk.length_cons]; omega⟩

lemma gking_connected (hM : ∀ p, 0 < M p) : (gking K M).Connected := by
  have : Nonempty (GV K M) := ⟨⟨fun _ => 0, ⟨0, hM _⟩⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst h; exact SimpleGraph.Reachable.refl _
  rcases Nat.eq_zero_or_pos (gd u.1 v.1) with h0 | h0
  · exact SimpleGraph.Adj.reachable ⟨h, by omega⟩
  · obtain ⟨w, _⟩ := gexists_walk hM (gd u.1 v.1 - 1) u v (by omega)
    exact ⟨w⟩

lemma gking_dist (hM : ∀ p, 0 < M p) {u v : GV K M} (h : u ≠ v) :
    (gking K M).dist u v = max 1 (gd u.1 v.1) := by
  have hc := gking_connected hM
  have pos1 : 0 < (gking K M).dist u v := hc.pos_dist_of_ne h
  obtain ⟨w, hw⟩ := (hc.preconnected u v).exists_walk_length_eq_dist
  have lo := gwalk_ge w
  rw [hw] at lo
  rcases Nat.eq_zero_or_pos (gd u.1 v.1) with h0 | h0
  · have : (gking K M).dist u v ≤ 1 := by
      have := SimpleGraph.dist_le (SimpleGraph.Walk.cons (show (gking K M).Adj u v from ⟨h, by omega⟩)
        SimpleGraph.Walk.nil)
      simpa using this
    omega
  · obtain ⟨w', hw'⟩ := gexists_walk hM (gd u.1 v.1 - 1) u v (by omega)
    have := SimpleGraph.dist_le w'
    omega

lemma gking_diam (hK : 0 < K) (hM : ∀ p, 0 < M p) : (gking K M).diam ≤ K := by
  have : Nonempty (GV K M) := ⟨⟨fun _ => 0, ⟨0, hM _⟩⟩⟩
  obtain ⟨u, v, h⟩ := (gking K M).exists_dist_eq_diam
  rw [← h]
  by_cases huv : u = v
  · subst huv; simp
  · rw [gking_dist hM huv]; have := gd_le_K u.1 v.1; omega

/-- integer distances from a real metric with values at most one: rounding up keeps the triangle inequality, and the
sup-embedding is isometric -/
noncomputable def rd (K : ℕ) (ρ : S → S → ℝ) (s t : S) : ℕ := ⌈K * ρ s t⌉₊

lemma rd_le {ρ : S → S → ℝ} (h1 : ∀ s t, ρ s t ≤ 1) (s t : S) : rd K ρ s t ≤ K := by
  unfold rd; rw [Nat.ceil_le]
  have := h1 s t; nlinarith [Nat.cast_nonneg (α := ℝ) K]

noncomputable def emb (K : ℕ) (ρ : S → S → ℝ) (h1 : ∀ s t, ρ s t ≤ 1) (s : S) : S → Fin (K + 1) :=
  fun t => ⟨rd K ρ s t, Nat.lt_succ_of_le (rd_le h1 s t)⟩

lemma emb_dist {ρ : S → S → ℝ} (h1 : ∀ s t, ρ s t ≤ 1) (h0 : ∀ s, ρ s s = 0) (hsy : ∀ s t, ρ s t = ρ t s)
    (htr : ∀ s t u, ρ s u ≤ ρ s t + ρ t u) (s t : S) :
    gd (emb K ρ h1 s) (emb K ρ h1 t) = rd K ρ s t := by
  have tri : ∀ s t u, rd K ρ s u ≤ rd K ρ s t + rd K ρ t u := by
    intro s t u
    unfold rd
    refine le_trans (Nat.ceil_mono ?_) (Nat.ceil_add_le _ _)
    have := mul_le_mul_of_nonneg_left (htr s t u) (Nat.cast_nonneg (α := ℝ) K)
    linarith
  have sy : ∀ s t, rd K ρ s t = rd K ρ t s := fun s t => by unfold rd; rw [hsy]
  apply le_antisymm
  · rw [gd_le]; intro u
    have a := tri s t u; have b := tri t s u; have c := sy s t
    simp only [emb, Nat.dist]; omega
  · have := gd_le.1 (le_refl (gd (emb K ρ h1 s) (emb K ρ h1 t))) t
    have h : rd K ρ t t = 0 := by simp [rd, h0]
    simp only [emb, h, Nat.dist] at this; omega
end HD
end

section
open Finset
open scoped InnerProductSpace
namespace HD
open LayoutDiameter TwoD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Fintype F] [DecidableEq F]

/-- cost of the ordered pair `(i,j)` -/
noncomputable def vc (d : ι → ι → ℝ) (x : ι → E) (i j : ι) : ℝ :=
  if i = j then 0 else (‖x i - x j‖ / d i j - 1) ^ 2

lemma energy_vc (d : ι → ι → ℝ) (x : ι → E) : energy d x = ∑ i, ∑ j, vc d x i j := rfl

lemma vc_nonneg (d : ι → ι → ℝ) (x : ι → E) (i j : ι) : 0 ≤ vc d x i j := by
  unfold vc; split_ifs <;> positivity

lemma vc_symm {d : ι → ι → ℝ} (hs : ∀ i j, d i j = d j i) (x : ι → E) (i j : ι) :
    vc d x i j = vc d x j i := by
  unfold vc
  by_cases h : i = j
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), hs i j, norm_sub_rev]

/-- best response of a single vertex -/
lemma vresponse {d : ι → ι → ℝ} (hs : ∀ i j, d i j = d j i) {x : ι → E} (hopt : Optimal d x)
    (g : ι) (s : E) :
    ∑ j ∈ univ.erase g, (‖x g - x j‖ / d g j - 1) ^ 2 ≤
      ∑ j ∈ univ.erase g, (‖s - x j‖ / d g j - 1) ^ 2 := by
  have h := hopt (Function.update x g s)
  rw [energy_vc, energy_vc, split_vertex _ (vc_symm hs x) (fun i => by simp [vc]) g,
    split_vertex _ (vc_symm hs _) (fun i => by simp [vc]) g] at h
  have e1 : ∑ i ∈ univ.erase g, ∑ j ∈ univ.erase g, vc d (Function.update x g s) i j =
      ∑ i ∈ univ.erase g, ∑ j ∈ univ.erase g, vc d x i j := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp [vc, Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have e2 : ∀ y : ι → E, ∑ j ∈ univ.erase g, vc d y g j =
      ∑ j ∈ univ.erase g, (‖y g - y j‖ / d g j - 1) ^ 2 := fun y =>
    Finset.sum_congr rfl fun j hj => by simp [vc, (Finset.ne_of_mem_erase hj).symm]
  have e3 : ∑ j ∈ univ.erase g, vc d (Function.update x g s) g j =
      ∑ j ∈ univ.erase g, (‖s - x j‖ / d g j - 1) ^ 2 := by
    rw [e2]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e1, e2, e3] at h
  linarith

lemma venergy_le_card {d : ι → ι → ℝ} {x : ι → E} (hopt : Optimal d x) :
    energy d x ≤ (Fintype.card ι : ℝ) ^ 2 := by
  refine (hopt fun _ => 0).trans ?_
  rw [energy_vc]
  calc _ ≤ ∑ _i : ι, ∑ _j : ι, (1:ℝ) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        unfold vc; split_ifs <;> simp
    _ = _ := by simp; ring

/-- a graph metric with heavy cliques placed like the frame `pt`, scale `K` -/
structure Blow (pt : F → E) (m : F → ℕ) (l : ℝ) (K N R : ℕ) (cl : ι → Option F) (d : ι → ι → ℝ) : Prop where
  hl : 0 < l
  hl1 : l ≤ 1
  hF : Nonempty F
  hm : ∀ p, 1 ≤ m p
  hlo : ∀ p p', p ≠ p' → l ≤ ‖pt p - pt p'‖
  hhi : ∀ p p', ‖pt p - pt p'‖ ≤ 1
  hK : 1 ≤ K
  hR : 1 ≤ R
  hN : R * K ^ 4 ≤ N
  card : ∀ p, #(univ.filter fun i => cl i = some p) = N * m p
  rest : #(univ.filter fun i => cl i = none) ≤ R
  symm : ∀ i j, d i j = d j i
  one : ∀ i j p, cl i = some p → cl j = some p → i ≠ j → d i j = 1
  lo : ∀ i j p p', cl i = some p → cl j = some p' → p ≠ p' → K * ‖pt p - pt p'‖ ≤ d i j
  hi : ∀ i j p p', cl i = some p → cl j = some p' → p ≠ p' → d i j ≤ K * ‖pt p - pt p'‖ + 1
  ge1 : ∀ i j, i ≠ j → 1 ≤ d i j

namespace Blow
variable {pt : F → E} {m : F → ℕ} {l : ℝ} {K N R : ℕ} {cl : ι → Option F} {d : ι → ι → ℝ}

def mu (m : F → ℕ) : ℝ := ∑ p, (m p : ℝ)
def TT (m : F → ℕ) : ℝ := 10 * mu m ^ 2
noncomputable def C2 (m : F → ℕ) (l : ℝ) : ℝ := 12 * mu m ^ 2 * (1 + TT m) / l ^ 2 + 196 * mu m
noncomputable def C3 (m : F → ℕ) (l : ℝ) : ℝ := 16 * C2 m l + 16 * mu m ^ 2 * (1 + TT m)

section
variable (B : Blow pt m l K N R cl d)
include B

lemma mu_ge (p : F) : (m p : ℝ) ≤ mu m :=
  Finset.single_le_sum (f := fun p => (m p : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ p)
lemma mu1 : 1 ≤ mu m := by
  obtain ⟨p⟩ := B.hF
  refine le_trans ?_ (B.mu_ge p); exact_mod_cast B.hm p
lemma T0 : 0 ≤ TT m := by unfold TT; positivity
lemma Kr : (1:ℝ) ≤ K := by exact_mod_cast B.hK
lemma Rr : (1:ℝ) ≤ R := by exact_mod_cast B.hR
lemma Nr : (R:ℝ) * K ^ 4 ≤ N := by exact_mod_cast B.hN
lemma RN : (R:ℝ) ≤ N := by
  have := B.Nr
  have h := one_le_pow₀ B.Kr (n := 4)
  have := B.Rr
  nlinarith
lemma N1 : (1:ℝ) ≤ N := B.Rr.trans B.RN
lemma cardr (p : F) : (#(univ.filter fun i => cl i = some p) : ℝ) = N * m p := by
  rw [B.card p]; push_cast; ring
lemma cardN (p : F) : (N:ℝ) ≤ #(univ.filter fun i => cl i = some p) := by
  rw [B.cardr]
  have : (1:ℝ) ≤ m p := by exact_mod_cast B.hm p
  have := B.N1; nlinarith

/-- sums over vertices split by cluster -/
lemma sum_cl (f : ι → ℝ) : ∑ i, f i =
    ∑ i ∈ univ.filter (fun i => cl i = none), f i + ∑ p, ∑ i ∈ univ.filter (fun i => cl i = some p), f i := by
  rw [← Finset.sum_fiberwise univ cl f, Fintype.sum_option]

lemma card_le : (Fintype.card ι : ℝ) ≤ 2 * N * mu m := by
  have h := B.sum_cl (fun _ => (1:ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
  rw [h, Finset.sum_congr rfl fun p _ => B.cardr p, ← Finset.mul_sum]
  have h1 : (#(univ.filter fun i => cl i = none) : ℝ) ≤ R := by exact_mod_cast B.rest
  have h2 := B.RN
  have h3 := B.mu1
  have h4 := B.N1
  change _ + (N:ℝ) * mu m ≤ _
  nlinarith

variable {x : ι → E} (hx : Optimal d x)
include hx

/-- every cluster has a representative around which it is concentrated -/
lemma tight (p : F) : ∃ a, cl a = some p ∧
    ∑ i ∈ univ.filter (fun i => cl i = some p), ‖x i - x a‖ ^ 2 ≤ TT m * N := by
  set A := univ.filter fun i => cl i = some p with hA
  have hAN := B.cardN p
  have hN1 := B.N1
  have hA0 : (0:ℝ) < #A := by linarith
  have hne : A.Nonempty := by rw [← Finset.card_pos]; exact_mod_cast hA0
  have hE := venergy_le_card hx
  have hc := B.card_le
  have hmu := B.mu1
  have h1 : ∑ a ∈ A, ∑ i ∈ A, ‖x i - x a‖ ^ 2 ≤ ∑ a ∈ A, ∑ i ∈ A, (2 * vc d x i a + 2) := by
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun i hi => ?_
    simp only [hA, mem_filter, mem_univ, true_and] at ha hi
    unfold vc
    split_ifs with h
    · subst h; simp
    · rw [B.one i a p hi ha h, div_one]; nlinarith [sq_nonneg (‖x i - x a‖ - 2)]
  have h2 : ∑ a ∈ A, ∑ i ∈ A, vc d x i a ≤ energy d x := by
    rw [energy_vc, Finset.sum_comm (s := A)]
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun _ _ _ => vc_nonneg _ _ _ _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => vc_nonneg _ _ _ _
  have h3 : ∑ a ∈ A, ∑ i ∈ A, (2 * vc d x i a + 2) = 2 * ∑ a ∈ A, ∑ i ∈ A, vc d x i a + 2 * (#A:ℝ) * #A := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have hAc : (#A : ℝ) ≤ N * mu m := by
    rw [B.cardr p]; have := B.mu_ge p; gcongr
  have h4 : ∑ a ∈ A, ∑ i ∈ A, ‖x i - x a‖ ^ 2 ≤ ∑ _a ∈ A, (TT m * N) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have e1 : (Fintype.card ι : ℝ) ^ 2 ≤ (2 * N * mu m) ^ 2 := by gcongr
    have e2 : (#A:ℝ) * #A ≤ (N * mu m) * (N * mu m) := by gcongr
    have e3 : (N:ℝ) * (TT m * N) ≤ #A * (TT m * N) := by
      have := B.T0; gcongr
    have e4 : (N:ℝ) * (TT m * N) = 10 * (N * mu m) ^ 2 := by unfold TT; ring
    have e5 : (2 * (N:ℝ) * mu m) ^ 2 = 4 * (N * mu m) ^ 2 := by ring
    have e6 : ((N:ℝ) * mu m) * (N * mu m) = (N * mu m) ^ 2 := by ring
    linarith
  obtain ⟨a, ha, h5⟩ := Finset.exists_le_of_sum_le hne h4
  exact ⟨a, by simpa [hA] using ha, h5⟩

end
end Blow
end HD
end

section
open Finset
open scoped InnerProductSpace
namespace HD
open LayoutDiameter TwoD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Fintype F] [DecidableEq F]
namespace Blow
variable {pt : F → E} {m : F → ℕ} {l : ℝ} {K N R : ℕ} {cl : ι → Option F} {d : ι → ι → ℝ}

/-- deviation of a vertex from the representative of its cluster -/
noncomputable def dev (cl : ι → Option F) (x : ι → E) (a : F → ι) (i : ι) : ℝ :=
  match cl i with
  | some p => ‖x i - x (a p)‖
  | none => 0

lemma dev_some {x : ι → E} {a : F → ι} {i : ι} {p : F} (h : cl i = some p) : dev cl x a i = ‖x i - x (a p)‖ := by
  simp [dev, h]
lemma dev_none {x : ι → E} {a : F → ι} {i : ι} (h : cl i = none) : dev cl x a i = 0 := by simp [dev, h]
lemma dev_nonneg (x : ι → E) (a : F → ι) (i : ι) : 0 ≤ dev cl x a i := by
  unfold dev; split <;> simp

def Cr (cl : ι → Option F) (i j : ι) : Prop := (cl i).isSome ∧ (cl j).isSome ∧ cl i ≠ cl j
instance (cl : ι → Option F) (i j : ι) : Decidable (Cr cl i j) := by unfold Cr; infer_instance

/-- comparison layout: clusters moved rigidly to the exact frame -/
noncomputable def cmp (pt : F → E) (K : ℕ) (cl : ι → Option F) (x : ι → E) (a : F → ι) (p0 : F) (i : ι) : E :=
  match cl i with
  | some p => (K:ℝ) • pt p + (x i - x (a p))
  | none => (K:ℝ) • pt p0

section
variable (B : Blow pt m l K N R cl d)
include B

lemma dev_sum {x : ι → E} {a : F → ι}
    (ha : ∀ p, ∑ i ∈ univ.filter (fun i => cl i = some p), ‖x i - x (a p)‖ ^ 2 ≤ TT m * N) :
    ∑ i, dev cl x a i ^ 2 ≤ mu m * (TT m * N) := by
  rw [B.sum_cl]
  have h1 : ∑ i ∈ univ.filter (fun i => cl i = none), dev cl x a i ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [dev_none (by simpa using hi)]; norm_num
  rw [h1, zero_add]
  have h0 : 0 ≤ TT m * N := mul_nonneg B.T0 (Nat.cast_nonneg _)
  calc _ ≤ ∑ p : F, (m p : ℝ) * (TT m * N) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h2 : (1:ℝ) ≤ m p := by exact_mod_cast B.hm p
        calc _ = ∑ i ∈ univ.filter (fun i => cl i = some p), ‖x i - x (a p)‖ ^ 2 :=
              Finset.sum_congr rfl fun i hi => by rw [dev_some (by simpa using hi)]
          _ ≤ _ := ha p
          _ ≤ _ := by nlinarith
    _ = _ := by rw [← Finset.sum_mul]; rfl

lemma ratio_far {r D : ℝ} (hr : 0 ≤ r) (hr3 : r ≤ 3 * K) (hD : 1 ≤ D) : (r / D - 1) ^ 2 ≤ 9 * (K:ℝ) ^ 2 := by
  have hK := B.Kr
  have h1 : 0 ≤ r / D := by positivity
  have h2 : r / D ≤ 3 * K := (div_le_self hr hD).trans hr3
  nlinarith

lemma pointwise {x : ι → E} {a : F → ι} (ha : ∀ p, cl (a p) = some p) (p0 : F)
    (hw : ∀ i j, ‖x i - x j‖ ≤ 2 * K) (i j : ι) :
    vc d (cmp pt K cl x a p0) i j ≤ (vc d x i j - if Cr cl i j then vc d x i j else 0) +
      3 / (K * l) ^ 2 * (1 + dev cl x a i ^ 2 + dev cl x a j ^ 2) +
      9 * (K:ℝ) ^ 2 * ((if cl i = none then 1 else 0) + if cl j = none then 1 else 0) := by
  have hK := B.Kr
  have hl := B.hl
  have hK0 : (0:ℝ) < K := by linarith
  have t1 : 0 ≤ 3 / (K * l) ^ 2 * (1 + dev cl x a i ^ 2 + dev cl x a j ^ 2) := by positivity
  have hv := vc_nonneg d x i j
  by_cases hij : i = j
  · subst hij
    have : vc d (cmp pt K cl x a p0) i i = 0 := by simp [vc]
    rw [this]
    have : vc d x i i = 0 := by simp [vc]
    rw [this]; simp only [ite_self, sub_zero, zero_add]
    positivity
  have hd1 := B.ge1 i j hij
  have far : ∀ (u v : E), ‖u - v‖ ≤ 3 * K → (‖u - v‖ / d i j - 1) ^ 2 ≤ 9 * (K:ℝ) ^ 2 := fun u v h =>
    B.ratio_far (norm_nonneg _) h hd1
  have fr : ∀ p p' : F, ‖(K:ℝ) • pt p - (K:ℝ) • pt p'‖ ≤ K := fun p p' => by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hK0.le]
    have := B.hhi p p'; nlinarith
  rcases hi : cl i with _ | p <;> rcases hj : cl j with _ | p'
  · have hc : ¬ Cr cl i j := by simp [Cr, hi]
    have h1 : vc d (cmp pt K cl x a p0) i j ≤ 9 * (K:ℝ) ^ 2 := by
      rw [vc, if_neg hij]; apply far; simp only [cmp, hi, hj, sub_self, norm_zero]; positivity
    simp only [hc, if_false, if_true]
    nlinarith [sq_nonneg (K:ℝ)]
  · have hc : ¬ Cr cl i j := by simp [Cr, hi]
    have h1 : vc d (cmp pt K cl x a p0) i j ≤ 9 * (K:ℝ) ^ 2 := by
      rw [vc, if_neg hij]; apply far; simp only [cmp, hi, hj]
      calc _ = ‖((K:ℝ) • pt p0 - (K:ℝ) • pt p') - (x j - x (a p'))‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
        _ ≤ K + 2 * K := add_le_add (fr _ _) (hw _ _)
        _ = _ := by ring
    simp only [hc, if_false, if_true, reduceCtorEq]
    linarith
  · have hc : ¬ Cr cl i j := by simp [Cr, hj]
    have h1 : vc d (cmp pt K cl x a p0) i j ≤ 9 * (K:ℝ) ^ 2 := by
      rw [vc, if_neg hij]; apply far; simp only [cmp, hi, hj]
      calc _ = ‖((K:ℝ) • pt p - (K:ℝ) • pt p0) + (x i - x (a p))‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ K + 2 * K := add_le_add (fr _ _) (hw _ _)
        _ = _ := by ring
    simp only [hc, if_false, if_true, reduceCtorEq]
    linarith
  · by_cases hpp : p = p'
    · subst hpp
      have hc : ¬ Cr cl i j := by simp [Cr, hi, hj]
      have h1 : vc d (cmp pt K cl x a p0) i j = vc d x i j := by
        rw [vc, vc, if_neg hij, if_neg hij]; simp only [cmp, hi, hj]
        congr 4; abel
      rw [h1]
      simp only [hc, if_false, reduceCtorEq]
      linarith
    · have hc : Cr cl i j := by simp [Cr, hi, hj, hpp]
      simp only [hc, if_true, if_false, reduceCtorEq]
      have hlo := B.lo i j p p' hi hj hpp
      have hhi := B.hi i j p p' hi hj hpp
      have hle := B.hlo p p' hpp
      set u := dev cl x a i with hu
      set v := dev cl x a j with hv'
      have hu0 : 0 ≤ u := dev_nonneg _ _ _
      have hv0 : 0 ≤ v := dev_nonneg _ _ _
      set r := ‖cmp pt K cl x a p0 i - cmp pt K cl x a p0 j‖ with hr
      have hr1 : |r - K * ‖pt p - pt p'‖| ≤ u + v := by
        have e1 : (K:ℝ) * ‖pt p - pt p'‖ = ‖(K:ℝ) • pt p - (K:ℝ) • pt p'‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hK0.le]
        rw [e1, hr]
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [hu, hv', dev_some hi, dev_some hj]
        simp only [cmp, hi, hj]
        calc _ = ‖(x i - x (a p)) - (x j - x (a p'))‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      have hr2 : |r - d i j| ≤ 1 + u + v := by
        have := abs_le.1 hr1; rw [abs_le]; constructor <;> linarith
      have hD : K * l ≤ d i j := le_trans (by gcongr) hlo
      have hKl : 0 < K * l := by positivity
      have hdp : 0 < d i j := by linarith
      have h1 : vc d (cmp pt K cl x a p0) i j ≤ 3 / (K * l) ^ 2 * (1 + u ^ 2 + v ^ 2) := by
        rw [vc, if_neg hij, ← hr]
        have e2 : (r / d i j - 1) ^ 2 = (r - d i j) ^ 2 / d i j ^ 2 := by field_simp
        rw [e2, div_mul_eq_mul_div]
        apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
        have := sq_abs (r - d i j)
        have h3 : |r - d i j| ^ 2 ≤ (1 + u + v) ^ 2 := by gcongr
        nlinarith [sq_nonneg (u - v), sq_nonneg (u - 1), sq_nonneg (v - 1)]
      linarith

/-- energy between different clusters is small -/
lemma cross {x : ι → E} (hx : Optimal d x) {a : F → ι} (ha : ∀ p, cl (a p) = some p)
    (hT : ∀ p, ∑ i ∈ univ.filter (fun i => cl i = some p), ‖x i - x (a p)‖ ^ 2 ≤ TT m * N)
    (hw : ∀ i j, ‖x i - x j‖ ≤ 2 * K) :
    ∑ i, ∑ j, (if Cr cl i j then vc d x i j else 0) ≤ C2 m l * (N ^ 2 / K ^ 2) := by
  obtain ⟨p0⟩ := B.hF
  have h := hx (cmp pt K cl x a p0)
  rw [energy_vc, energy_vc] at h
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ univ) => Finset.sum_le_sum fun j (_ : j ∈ univ) =>
    B.pointwise ha p0 hw i j
  have hS := B.dev_sum hT
  set S := ∑ i, dev cl x a i ^ 2
  set c : ℝ := (Fintype.card ι : ℝ) with hc
  have hcle := B.card_le
  have e1 : ∑ i : ι, ∑ j : ι, (1 + dev cl x a i ^ 2 + dev cl x a j ^ 2) = c ^ 2 + 2 * c * S := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    change c * c + c * S + c * S = _; ring
  have e2 : ∑ i : ι, ∑ j : ι, (((if cl i = none then 1 else 0) + if cl j = none then 1 else 0) : ℝ) =
      2 * c * #(univ.filter fun i => cl i = none) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_boole]
    ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at e1 e2
  rw [e1, e2] at h2
  have hK := B.Kr
  have hK0 : (0:ℝ) < K := by linarith
  have hl := B.hl
  have hmu := B.mu1
  have hN1 := B.N1
  have hT0 := B.T0
  have hrest : (#(univ.filter fun i => cl i = none) : ℝ) ≤ R := by exact_mod_cast B.rest
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have b1 : c ^ 2 + 2 * c * S ≤ 4 * mu m ^ 2 * (1 + TT m) * N ^ 2 := by
    have a1 : c ^ 2 ≤ (2 * N * mu m) ^ 2 := by gcongr
    have a2 : 2 * c * S ≤ 2 * (2 * N * mu m) * (mu m * (TT m * N)) := by gcongr
    nlinarith
  have b2 : 3 / (K * l) ^ 2 * (c ^ 2 + 2 * c * S) ≤ 12 * mu m ^ 2 * (1 + TT m) / l ^ 2 * (N ^ 2 / K ^ 2) := by
    calc _ ≤ 3 / (K * l) ^ 2 * (4 * mu m ^ 2 * (1 + TT m) * N ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have b3 : 9 * (K:ℝ) ^ 2 * (2 * c * #(univ.filter fun i => cl i = none)) ≤ 196 * mu m * (N ^ 2 / K ^ 2) := by
    have a1 : 2 * c * #(univ.filter fun i => cl i = none) ≤ 2 * (2 * N * mu m) * R := by gcongr
    have a2 : (K:ℝ) ^ 2 * R ≤ N / K ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; have := B.Nr; nlinarith
    calc _ ≤ 9 * (K:ℝ) ^ 2 * (2 * (2 * N * mu m) * R) := by gcongr
      _ = 36 * mu m * N * (K ^ 2 * R) := by ring
      _ ≤ 36 * mu m * N * (N / K ^ 2) := by gcongr
      _ = 36 * (mu m * (N ^ 2 / K ^ 2)) := by ring
      _ ≤ 196 * (mu m * (N ^ 2 / K ^ 2)) := by gcongr; norm_num
      _ = _ := by ring
  have e3 : C2 m l * (N ^ 2 / K ^ 2) = 12 * mu m ^ 2 * (1 + TT m) / l ^ 2 * (N ^ 2 / K ^ 2) + 196 * mu m * (N ^ 2 / K ^ 2) := by
    unfold C2; ring
  rw [e3]; linarith
end
end Blow
end HD
end

section
open Finset
open scoped InnerProductSpace
namespace HD
open LayoutDiameter TwoD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Fintype F] [DecidableEq F]
namespace Blow
variable {pt : F → E} {m : F → ℕ} {l : ℝ} {K N R : ℕ} {cl : ι → Option F} {d : ι → ι → ℝ}

noncomputable def C6 (m : F → ℕ) (l : ℝ) : ℝ := 24 / l ^ 3 * (mu m * (2 + TT m))

section
variable (B : Blow pt m l K N R cl d)
include B

lemma dev_all {x : ι → E} {a : F → ι}
    (hT : ∀ p, ∑ i ∈ univ.filter (fun i => cl i = some p), ‖x i - x (a p)‖ ^ 2 ≤ TT m * N) :
    ∑ i : ι, ∑ j : ι, (1 + dev cl x a i ^ 2 + dev cl x a j ^ 2) ≤ 4 * mu m ^ 2 * (1 + TT m) * N ^ 2 := by
  have hS := B.dev_sum hT
  set S := ∑ i, dev cl x a i ^ 2
  set c : ℝ := (Fintype.card ι : ℝ) with hc
  have hcle := B.card_le
  have e1 : ∑ i : ι, ∑ j : ι, (1 + dev cl x a i ^ 2 + dev cl x a j ^ 2) = c ^ 2 + 2 * c * S := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    change c * c + c * S + c * S = _; ring
  rw [e1]
  have hmu := B.mu1
  have hT0 := B.T0
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have a1 : c ^ 2 ≤ (2 * N * mu m) ^ 2 := by gcongr
  have a2 : 2 * c * S ≤ 2 * (2 * N * mu m) * (mu m * (TT m * N)) := by gcongr
  nlinarith

/-- representatives keep the distances of the frame up to a bounded error -/
lemma rigid {x : ι → E} (hx : Optimal d x) {a : F → ι} (ha : ∀ p, cl (a p) = some p)
    (hT : ∀ p, ∑ i ∈ univ.filter (fun i => cl i = some p), ‖x i - x (a p)‖ ^ 2 ≤ TT m * N)
    (hw : ∀ i j, ‖x i - x j‖ ≤ 2 * K) {p p' : F} (hpp : p ≠ p') :
    (‖x (a p) - x (a p')‖ - K * ‖pt p - pt p'‖) ^ 2 ≤ C3 m l := by
  have hcr := B.cross hx ha hT hw
  have hda := B.dev_all hT
  have hK := B.Kr
  have hK0 : (0:ℝ) < K := by linarith
  have hN1 := B.N1
  set Q := (‖x (a p) - x (a p')‖ - K * ‖pt p - pt p'‖) ^ 2 with hQ
  set A := univ.filter fun i => cl i = some p with hA
  set A' := univ.filter fun i => cl i = some p' with hA'
  set f : ι → ι → ℝ := fun i j => 16 * (K:ℝ) ^ 2 * (if Cr cl i j then vc d x i j else 0) +
    4 * (1 + dev cl x a i ^ 2 + dev cl x a j ^ 2) with hf
  have hf0 : ∀ i j, 0 ≤ f i j := fun i j => by
    have : 0 ≤ (if Cr cl i j then vc d x i j else 0) := by split_ifs; exacts [vc_nonneg _ _ _ _, le_rfl]
    simp only [hf]; positivity
  have pw : ∀ i ∈ A, ∀ j ∈ A', Q ≤ f i j := by
    intro i hi j hj
    simp only [hA, hA', mem_filter, mem_univ, true_and] at hi hj
    have hij : i ≠ j := by rintro rfl; rw [hi] at hj; exact hpp (Option.some.inj hj)
    have hc : Cr cl i j := by simp [Cr, hi, hj, hpp]
    simp only [hf, hc, if_true]
    have hlo := B.lo i j p p' hi hj hpp
    have hhi := B.hi i j p p' hi hj hpp
    have hd1 := B.ge1 i j hij
    have hdK : d i j ≤ 2 * K := by have := B.hhi p p'; nlinarith
    set u := dev cl x a i with hu
    set v := dev cl x a j with hv'
    have e1 : |‖x (a p) - x (a p')‖ - ‖x i - x j‖| ≤ u + v := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [hu, hv', dev_some hi, dev_some hj]
      calc _ = ‖(x j - x (a p')) - (x i - x (a p))‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
        _ = _ := add_comm _ _
    set g := |‖x i - x j‖ - d i j| with hg
    have hg0 : 0 ≤ g := abs_nonneg _
    have e2 : g ^ 2 ≤ 4 * K ^ 2 * vc d x i j := by
      rw [hg, sq_abs, vc, if_neg hij]
      have : (‖x i - x j‖ - d i j) ^ 2 = d i j ^ 2 * (‖x i - x j‖ / d i j - 1) ^ 2 := by
        have : d i j ≠ 0 := by linarith
        field_simp
      rw [this]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    have e3 : |‖x (a p) - x (a p')‖ - K * ‖pt p - pt p'‖| ≤ g + 1 + u + v := by
      have h1 := abs_le.1 e1
      have h2 := abs_le.1 (le_refl g)
      rw [abs_le]; constructor <;> linarith
    have hu0 : 0 ≤ u := dev_nonneg _ _ _
    have hv0 : 0 ≤ v := dev_nonneg _ _ _
    have e4 : Q ≤ (g + 1 + u + v) ^ 2 := by rw [hQ, ← sq_abs]; gcongr
    have e5 : (g + 1 + u + v) ^ 2 ≤ 4 * (g ^ 2 + 1 + u ^ 2 + v ^ 2) := by
      nlinarith [sq_nonneg (g - 1), sq_nonneg (g - u), sq_nonneg (g - v), sq_nonneg (1 - u), sq_nonneg (1 - v), sq_nonneg (u - v)]
    linarith
  have h1 : (#A : ℝ) * (#A' * Q) ≤ ∑ i ∈ A, ∑ j ∈ A', f i j := by
    have : ∑ _i ∈ A, ∑ _j ∈ A', Q ≤ ∑ i ∈ A, ∑ j ∈ A', f i j :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => pw i hi j hj
    simpa only [Finset.sum_const, nsmul_eq_mul] using this
  have h2 : ∑ i ∈ A, ∑ j ∈ A', f i j ≤ ∑ i, ∑ j, f i j :=
    le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A')
      fun _ _ _ => hf0 _ _) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => hf0 _ _)
  have h3 : ∑ i, ∑ j, f i j = 16 * (K:ℝ) ^ 2 * (∑ i, ∑ j, if Cr cl i j then vc d x i j else 0) +
      4 * ∑ i : ι, ∑ j : ι, (1 + dev cl x a i ^ 2 + dev cl x a j ^ 2) := by
    simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h4 : (N:ℝ) * (N * Q) ≤ #A * (#A' * Q) := by
    have a1 := B.cardN p; have a2 := B.cardN p'
    have hQ0 : 0 ≤ Q := sq_nonneg _
    gcongr
  have h5 : 16 * (K:ℝ) ^ 2 * (∑ i, ∑ j, if Cr cl i j then vc d x i j else 0) ≤ 16 * C2 m l * N ^ 2 := by
    calc _ ≤ 16 * (K:ℝ) ^ 2 * (C2 m l * (N ^ 2 / K ^ 2)) := by gcongr
      _ = _ := by field_simp
  have h6 : (N:ℝ) ^ 2 * Q ≤ N ^ 2 * C3 m l := by unfold C3; nlinarith
  exact le_of_mul_le_mul_left h6 (by positivity)

omit B in
lemma near {l K D δ do' f g : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hK : 1 ≤ K) (hd : l ≤ do') (hd1 : do' ≤ 1) (hD : K * do' ≤ D)
    (hD1 : D ≤ K * do' + 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2 * K) (hg : 0 ≤ g) (hg3 : g ≤ 3 * K) (hf : 0 ≤ f)
    (hfg : |f - g| ≤ δ) :
    |(f / D - 1) ^ 2 - (g / (K * do') - 1) ^ 2| ≤ 24 / l ^ 3 / K * (1 + δ) := by
  have hK0 : 0 < K := by linarith
  have hdo : 0 < do' := by linarith
  have hKd : 0 < K * do' := by positivity
  have hD0 : 0 < D := by linarith
  have hKl : K * l ≤ K * do' := by gcongr
  have hKl0 : 0 < K * l := by positivity
  have hfg' := abs_le.1 hfg
  have a1 : |f / D - g / (K * do')| ≤ 3 * (1 + δ) / (K * l ^ 2) := by
    have e1 : f / D - g / (K * do') = (f - g) / D - g * (D - K * do') / (D * (K * do')) := by field_simp; ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    have b1 : |(f - g) / D| ≤ δ / (K * l) := by
      rw [abs_div, abs_of_pos hD0]; gcongr; linarith
    have b2 : |g * (D - K * do') / (D * (K * do'))| ≤ 3 * K * 1 / (K * l * (K * l)) := by
      rw [abs_of_nonneg (by have : 0 ≤ D - K * do' := by linarith
                            positivity)]
      have : 0 ≤ D - K * do' := by linarith
      gcongr <;> linarith
    have b3 : δ / (K * l) ≤ 3 * δ / (K * l ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : δ * (K * l ^ 2) ≤ δ * (K * l) := by gcongr; nlinarith
      have : 0 ≤ δ * (K * l) := by positivity
      nlinarith
    have b4 : 3 * K * 1 / (K * l * (K * l)) = 3 / (K * l ^ 2) := by field_simp
    have b5 : 3 * (1 + δ) / (K * l ^ 2) = 3 / (K * l ^ 2) + 3 * δ / (K * l ^ 2) := by ring
    rw [b5]; linarith
  have c1 : f / D ≤ 5 / l := by
    rw [div_le_div_iff₀ hD0 hl]
    calc f * l ≤ 5 * K * l := by gcongr; linarith
      _ ≤ 5 * D := by nlinarith
  have c2 : g / (K * do') ≤ 3 / l := by
    rw [div_le_div_iff₀ hKd hl]
    calc g * l ≤ 3 * K * l := by gcongr
      _ ≤ 3 * (K * do') := by nlinarith
  have c3 : 0 ≤ f / D := by positivity
  have c4 : 0 ≤ g / (K * do') := by positivity
  have c5 : 2 ≤ 8 / l := by rw [le_div_iff₀ hl]; linarith
  have a2 : |f / D + g / (K * do') - 2| ≤ 8 / l := by
    have : 5 / l + 3 / l = 8 / l := by ring
    rw [abs_le]; constructor <;> linarith
  have e2 : (f / D - 1) ^ 2 - (g / (K * do') - 1) ^ 2 = (f / D - g / (K * do')) * (f / D + g / (K * do') - 2) := by ring
  rw [e2, abs_mul]
  calc _ ≤ 3 * (1 + δ) / (K * l ^ 2) * (8 / l) := by gcongr
    _ = _ := by field_simp; ring

/-- the frame part of a light vertex's energy is close to `N` times the cost in the limit problem -/
lemma frame_cost {x : ι → E} {a : F → ι}
    (hT : ∀ p, ∑ i ∈ univ.filter (fun i => cl i = some p), ‖x i - x (a p)‖ ^ 2 ≤ TT m * N)
    (hw : ∀ i j, ‖x i - x j‖ ≤ 2 * K) {g : ι} {dl : F → ℝ} (hdl : ∀ p, l ≤ dl p) (hdl1 : ∀ p, dl p ≤ 1)
    (hD : ∀ i p, cl i = some p → K * dl p ≤ d g i) (hD1 : ∀ i p, cl i = some p → d g i ≤ K * dl p + 1)
    {z : E} (hz : ∀ p, ‖z - x (a p)‖ ≤ 3 * K) :
    |∑ p, ∑ i ∈ univ.filter (fun i => cl i = some p), (‖z - x i‖ / d g i - 1) ^ 2 -
      N * cost (fun p => (m p : ℝ)) (fun p => (K:ℝ)⁻¹ • x (a p)) dl ((K:ℝ)⁻¹ • z)| ≤ N * (C6 m l / K) := by
  have hK := B.Kr
  have hK0 : (0:ℝ) < K := by linarith
  have hl := B.hl
  have hT0 := B.T0
  have e1 : N * cost (fun p => (m p : ℝ)) (fun p => (K:ℝ)⁻¹ • x (a p)) dl ((K:ℝ)⁻¹ • z) =
      ∑ p, ∑ _i ∈ univ.filter (fun i => cl i = some p), (‖z - x (a p)‖ / (K * dl p) - 1) ^ 2 := by
    unfold cost
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, B.cardr, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : (K:ℝ)⁻¹ * ‖z - x (a p)‖ / dl p = ‖z - x (a p)‖ / (K * dl p) := by field_simp
    rw [this]; ring
  rw [e1, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  have h1 : ∀ p, |∑ i ∈ univ.filter (fun i => cl i = some p), ((‖z - x i‖ / d g i - 1) ^ 2 -
      (‖z - x (a p)‖ / (K * dl p) - 1) ^ 2)| ≤ 24 / l ^ 3 / K * (m p * ((2 + TT m) * N)) := by
    intro p
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i ∈ univ.filter (fun i => cl i = some p), 24 / l ^ 3 / K * (2 + ‖x i - x (a p)‖ ^ 2) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : cl i = some p := by simpa using hi
          refine (near hl B.hl1 hK (hdl p) (hdl1 p) (hD i p hi') (hD1 i p hi') (norm_nonneg (x i - x (a p))) (hw _ _)
            (norm_nonneg _) (hz p) (norm_nonneg _) ?_).trans ?_
          · refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
            rw [norm_sub_rev (x i)]; congr 1; abel
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [sq_nonneg (‖x i - x (a p)‖ - 1)]
      _ = 24 / l ^ 3 / K * (2 * (N * m p) + ∑ i ∈ univ.filter (fun i => cl i = some p), ‖x i - x (a p)‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, B.cardr]; ring
      _ ≤ _ := by
          have hm1 : (1:ℝ) ≤ m p := by exact_mod_cast B.hm p
          have h0 : 0 ≤ TT m * N := mul_nonneg hT0 (Nat.cast_nonneg _)
          have := hT p
          gcongr
          nlinarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_))
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  unfold C6 mu; ring

/-- a light vertex nearly minimises the limit cost -/
lemma light {x : ι → E} (hx : Optimal d x) {a : F → ι} 
    (hT : ∀ p, ∑ i ∈ univ.filter (fun i => cl i = some p), ‖x i - x (a p)‖ ^ 2 ≤ TT m * N)
    (hw : ∀ i j, ‖x i - x j‖ ≤ 2 * K) {g : ι} (hg : cl g = none) {dl : F → ℝ} (hdl : ∀ p, l ≤ dl p) (hdl1 : ∀ p, dl p ≤ 1)
    (hD : ∀ i p, cl i = some p → K * dl p ≤ d g i) (hD1 : ∀ i p, cl i = some p → d g i ≤ K * dl p + 1)
    {y : E} (hy : ∀ p, ‖y - (K:ℝ)⁻¹ • x (a p)‖ ≤ 3) :
    cost (fun p => (m p : ℝ)) (fun p => (K:ℝ)⁻¹ • x (a p)) dl ((K:ℝ)⁻¹ • x g) ≤
      cost (fun p => (m p : ℝ)) (fun p => (K:ℝ)⁻¹ • x (a p)) dl y + (2 * C6 m l + 25) / K := by
  have hK := B.Kr
  have hK0 : (0:ℝ) < K := by linarith
  have hN1 := B.N1
  obtain ⟨p0⟩ := B.hF
  set z := (K:ℝ) • y with hzd
  have hyz : y = (K:ℝ)⁻¹ • z := by rw [hzd, smul_smul, inv_mul_cancel₀ hK0.ne', one_smul]
  have hz : ∀ p, ‖z - x (a p)‖ ≤ 3 * K := by
    intro p
    have : z - x (a p) = (K:ℝ) • (y - (K:ℝ)⁻¹ • x (a p)) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hK0.ne', one_smul]
    rw [this, norm_smul, Real.norm_of_nonneg hK0.le]
    have := hy p; nlinarith
  have f1 := B.frame_cost hT hw hdl hdl1 hD hD1 (z := x g) (fun p => (hw _ _).trans (by linarith))
  have f2 := B.frame_cost hT hw hdl hdl1 hD hD1 hz
  rw [← hyz] at f2
  have hr := vresponse B.symm hx g z
  have sp : ∀ v : E, ∑ j ∈ univ.erase g, (‖v - x j‖ / d g j - 1) ^ 2 =
      ∑ j ∈ (univ.filter (fun i => cl i = none)).erase g, (‖v - x j‖ / d g j - 1) ^ 2 +
      ∑ p, ∑ i ∈ univ.filter (fun i => cl i = some p), (‖v - x i‖ / d g i - 1) ^ 2 := by
    intro v
    have h1 := B.sum_cl (fun j => (‖v - x j‖ / d g j - 1) ^ 2)
    rw [← Finset.add_sum_erase _ _ (mem_univ g),
      ← Finset.add_sum_erase (univ.filter fun i => cl i = none) _ (show g ∈ _ by simp [hg])] at h1
    linarith
  rw [sp, sp] at hr
  have hn : 0 ≤ ∑ j ∈ (univ.filter (fun i => cl i = none)).erase g, (‖x g - x j‖ / d g j - 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hot : ∑ j ∈ (univ.filter (fun i => cl i = none)).erase g, (‖z - x j‖ / d g j - 1) ^ 2 ≤ (N:ℝ) * (25 / K) := by
    calc _ ≤ ∑ _j ∈ (univ.filter (fun i => cl i = none)).erase g, 25 * (K:ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h1 : ‖z - x j‖ ≤ 5 * K := by
            calc _ = ‖(z - x (a p0)) + (x (a p0) - x j)‖ := by congr 1; abel
              _ ≤ _ := norm_add_le _ _
              _ ≤ 3 * K + 2 * K := add_le_add (hz _) (hw _ _)
              _ = _ := by ring
          have hd1 := B.ge1 g j (Finset.ne_of_mem_erase hj).symm
          have h2 : 0 ≤ ‖z - x j‖ / d g j := by positivity
          have h3 : ‖z - x j‖ / d g j ≤ 5 * K := (div_le_self (norm_nonneg _) hd1).trans h1
          nlinarith
      _ = (#((univ.filter (fun i => cl i = none)).erase g) : ℝ) * (25 * (K:ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ R * (25 * (K:ℝ) ^ 2) := by
          have : (#((univ.filter (fun i => cl i = none)).erase g) : ℝ) ≤ R := by
            exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans B.rest
          gcongr
      _ ≤ _ := by
          rw [mul_div_assoc', le_div_iff₀ hK0]
          have h1 := B.Nr
          have h2 : (K:ℝ) ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
          have h3 : (R:ℝ) * K ^ 3 ≤ R * K ^ 4 := by gcongr
          nlinarith
  have g1 := abs_le.1 f1
  have g2 := abs_le.1 f2
  have : (N:ℝ) * cost (fun p => (m p : ℝ)) (fun p => (K:ℝ)⁻¹ • x (a p)) dl ((K:ℝ)⁻¹ • x g) ≤
      N * (cost (fun p => (m p : ℝ)) (fun p => (K:ℝ)⁻¹ • x (a p)) dl y + (2 * C6 m l + 25) / K) := by
    have : (N:ℝ) * (cost (fun p => (m p : ℝ)) (fun p => (K:ℝ)⁻¹ • x (a p)) dl y + (2 * C6 m l + 25) / K) =
      N * cost (fun p => (m p : ℝ)) (fun p => (K:ℝ)⁻¹ • x (a p)) dl y + 2 * (N * (C6 m l / K)) + N * (25 / K) := by ring
    rw [this]; linarith
  exact le_of_mul_le_mul_left this (by linarith)
end
end Blow
end HD
end

section
open Finset Filter Topology
open scoped InnerProductSpace
namespace HD
open LayoutDiameter TwoD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [Fintype F] [DecidableEq F]

lemma cost_trans (w : F → ℝ) (q : F → E) (d : F → ℝ) (v z : E) :
    cost w (fun p => q p - v) d (z - v) = cost w q d z := by
  unfold cost; simp

/-- one scale: from an optimal layout of width `≤ 2K` to an almost exact limit configuration -/
lemma one_scale {pt : F → E} {m : F → ℕ} {l : ℝ} {K N R : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cl : ι → Option F} {d : ι → ι → ℝ} (B : Blow pt m l K N R cl d) {x : ι → E} (hx : Optimal d x)
    (hw : ∀ i j, ‖x i - x j‖ ≤ 2 * K) {g g' : ι} (hg : cl g = none) (hg' : cl g' = none)
    {dl dl' : F → ℝ} (hdl : ∀ p, l ≤ dl p) (hdl1 : ∀ p, dl p ≤ 1) (hdl' : ∀ p, l ≤ dl' p) (hdl1' : ∀ p, dl' p ≤ 1)
    (hD : ∀ i p, cl i = some p → K * dl p ≤ d g i) (hD1 : ∀ i p, cl i = some p → d g i ≤ K * dl p + 1)
    (hD' : ∀ i p, cl i = some p → K * dl' p ≤ d g' i) (hD1' : ∀ i p, cl i = some p → d g' i ≤ K * dl' p + 1) :
    ∃ (q : F → E) (z z' : E), (∀ p, ‖q p‖ ≤ 2) ∧ ‖z‖ ≤ 2 ∧ ‖z'‖ ≤ 2 ∧ ‖z - z'‖ ≤ 2 ∧
      (∀ p p', |‖q p - q p'‖ - ‖pt p - pt p'‖| ≤ (Blow.C3 m l + 1) / K) ∧
      (∀ y, (∀ p, ‖y - q p‖ ≤ 3) → cost (fun p => (m p : ℝ)) q dl z ≤ cost (fun p => (m p : ℝ)) q dl y + (2 * Blow.C6 m l + 25) / K) ∧
      (∀ y, (∀ p, ‖y - q p‖ ≤ 3) → cost (fun p => (m p : ℝ)) q dl' z' ≤ cost (fun p => (m p : ℝ)) q dl' y + (2 * Blow.C6 m l + 25) / K) := by
  have hK := B.Kr
  have hK0 : (0:ℝ) < K := by linarith
  obtain ⟨p0⟩ := B.hF
  choose a ha hT using fun p => B.tight hx p
  have sc : ∀ i j, ‖(K:ℝ)⁻¹ • x i - (K:ℝ)⁻¹ • x j‖ = ‖x i - x j‖ / K := by
    intro i j; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have sc2 : ∀ i j, ‖(K:ℝ)⁻¹ • x i - (K:ℝ)⁻¹ • x j‖ ≤ 2 := by
    intro i j; rw [sc, div_le_iff₀ hK0]; exact hw i j
  set v := (K:ℝ)⁻¹ • x (a p0) with hv
  refine ⟨fun p => (K:ℝ)⁻¹ • x (a p) - v, (K:ℝ)⁻¹ • x g - v, (K:ℝ)⁻¹ • x g' - v, fun p => sc2 _ _, sc2 _ _, sc2 _ _,
    ?_, ?_, ?_, ?_⟩
  · rw [sub_sub_sub_cancel_right]; exact sc2 _ _
  · intro p p'
    simp only [sub_sub_sub_cancel_right]
    by_cases hpp : p = p'
    · subst hpp; simp
      have := B.mu1
      have := B.T0
      have := B.hl
      unfold Blow.C3 Blow.C2; positivity
    · rw [sc]
      have h := B.rigid hx ha hT hw hpp
      have e : ‖x (a p) - x (a p')‖ / K - ‖pt p - pt p'‖ = (‖x (a p) - x (a p')‖ - K * ‖pt p - pt p'‖) / K := by field_simp
      rw [e, abs_div, abs_of_pos hK0]
      gcongr
      set t := ‖x (a p) - x (a p')‖ - K * ‖pt p - pt p'‖
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  · intro y hy
    have h := B.light hx hT hw hg hdl hdl1 hD hD1 (y := y + v) (fun p => by
      have := hy p; rwa [show y - ((K:ℝ)⁻¹ • x (a p) - v) = y + v - (K:ℝ)⁻¹ • x (a p) by abel] at this)
    rw [cost_trans (fun p => (m p : ℝ)) (fun p => (K:ℝ)⁻¹ • x (a p))]
    have := cost_trans (fun p => (m p : ℝ)) (fun p => (K:ℝ)⁻¹ • x (a p)) dl v (y + v)
    rw [add_sub_cancel_right] at this
    rw [this]; exact h
  · intro y hy
    have h := B.light hx hT hw hg' hdl' hdl1' hD' hD1' (y := y + v) (fun p => by
      have := hy p; rwa [show y - ((K:ℝ)⁻¹ • x (a p) - v) = y + v - (K:ℝ)⁻¹ • x (a p) by abel] at this)
    rw [cost_trans (fun p => (m p : ℝ)) (fun p => (K:ℝ)⁻¹ • x (a p))]
    have := cost_trans (fun p => (m p : ℝ)) (fun p => (K:ℝ)⁻¹ • x (a p)) dl' v (y + v)
    rw [add_sub_cancel_right] at this
    rw [this]; exact h

/-- far away points are never better than a frame point -/
lemma far_cost {w : F → ℝ} (hw : ∀ p, 0 ≤ w p) {q : F → E} (hq : ∀ p p', ‖q p - q p'‖ ≤ 1) {dl : F → ℝ}
    (h0 : ∀ p, 0 < dl p) (h1 : ∀ p, dl p ≤ 1) {y : E} {p0 : F} (hy : 3 ≤ ‖y - q p0‖) :
    cost w q dl (q p0) ≤ cost w q dl y := by
  unfold cost
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
  have a1 : 2 ≤ ‖y - q p‖ := by
    have h2 : ‖y - q p0‖ ≤ ‖y - q p‖ + ‖q p - q p0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have := hq p p0; linarith
  have a2 := hq p0 p
  have hd := h0 p
  set s := ‖q p0 - q p‖
  have hs : 0 ≤ s := norm_nonneg _
  have b1 : 2 ≤ ‖y - q p‖ / dl p := by rw [le_div_iff₀ hd]; nlinarith [h1 p]
  have b2 : s / dl p + 1 ≤ ‖y - q p‖ / dl p := by
    rw [div_add_one hd.ne']; gcongr; linarith [h1 p]
  have b3 : 0 ≤ s / dl p := by positivity
  nlinarith

lemma cost_cont (w : F → ℝ) (dl : F → ℝ) : Continuous fun t : (F → E) × E => cost w t.1 dl t.2 := by
  unfold cost; fun_prop

set_option maxHeartbeats 1000000 in
/-- compactness: almost exact configurations at all scales give an exact one -/
lemma limit_config [FiniteDimensional ℝ E] {pt : F → E} (hhi : ∀ p p', ‖pt p - pt p'‖ ≤ 1) {w : F → ℝ} (hwt : ∀ p, 0 ≤ w p) {dl dl' : F → ℝ}
    (h0 : ∀ p, 0 < dl p) (h1 : ∀ p, dl p ≤ 1) (h0' : ∀ p, 0 < dl' p) (h1' : ∀ p, dl' p ≤ 1) {C C' : ℝ}
    (H : ∀ K : ℕ, 1 ≤ K → ∃ (q : F → E) (z z' : E), (∀ p, ‖q p‖ ≤ 2) ∧ ‖z‖ ≤ 2 ∧ ‖z'‖ ≤ 2 ∧ ‖z - z'‖ ≤ 2 ∧
      (∀ p p', |‖q p - q p'‖ - ‖pt p - pt p'‖| ≤ C / K) ∧
      (∀ y, (∀ p, ‖y - q p‖ ≤ 3) → cost w q dl z ≤ cost w q dl y + C' / K) ∧
      (∀ y, (∀ p, ‖y - q p‖ ≤ 3) → cost w q dl' z' ≤ cost w q dl' y + C' / K)) :
    ∃ (q : F → E) (z z' : E), (∀ p p', ‖q p - q p'‖ = ‖pt p - pt p'‖) ∧ ‖z - z'‖ ≤ 2 ∧
      (∀ y, cost w q dl z ≤ cost w q dl y) ∧ (∀ y, cost w q dl' z' ≤ cost w q dl' y) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  choose q z z' hq hz hz' hzz hr hc hc' using fun k : ℕ => H (k + 1) (by omega)
  let u : ℕ → (F → E) × E × E := fun k => (q k, z k, z' k)
  have hu : ∀ k, u k ∈ Metric.closedBall (0 : (F → E) × E × E) 2 := by
    intro k
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg (by norm_num)).2 (hq k)) (max_le (hz k) (hz' k))
  obtain ⟨⟨Q, Z, Z'⟩, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : (F → E) × E × E) 2).tendsto_subseq hu
  have lq : Tendsto (fun k => q (φ k)) atTop (𝓝 Q) := (continuous_fst.tendsto _).comp hlim
  have lz : Tendsto (fun k => z (φ k)) atTop (𝓝 Z) := ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have lz' : Tendsto (fun k => z' (φ k)) atTop (𝓝 Z') := ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have lqp : ∀ p, Tendsto (fun k => q (φ k) p) atTop (𝓝 (Q p)) := fun p => (tendsto_pi_nhds.1 lq) p
  have small : ∀ A : ℝ, Tendsto (fun k => A / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := fun A =>
    ((tendsto_const_div_atTop_nhds_zero_nat A).comp (tendsto_add_atTop_nat 1)).comp hφ.tendsto_atTop
  have hQ : ∀ p p', ‖Q p - Q p'‖ = ‖pt p - pt p'‖ := by
    intro p p'
    have t1 : Tendsto (fun k => |‖q (φ k) p - q (φ k) p'‖ - ‖pt p - pt p'‖|) atTop (𝓝 |‖Q p - Q p'‖ - ‖pt p - pt p'‖|) :=
      ((((lqp p).sub (lqp p')).norm).sub_const _).abs
    have := le_of_tendsto_of_tendsto' t1 (small C) (fun k => hr (φ k) p p')
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hQ1 : ∀ p p', ‖Q p - Q p'‖ ≤ 1 := fun p p' => (hQ p p').trans_le (hhi p p')
  have opt : ∀ (e : F → ℝ) (ζ : ℕ → E) (W : E), (∀ p, 0 < e p) → (∀ p, e p ≤ 1) → Tendsto (fun k => ζ (φ k)) atTop (𝓝 W) →
      (∀ k y, (∀ p, ‖y - q k p‖ ≤ 3) → cost w (q k) e (ζ k) ≤ cost w (q k) e y + C' / ((k + 1 : ℕ) : ℝ)) →
      ∀ y, cost w Q e W ≤ cost w Q e y := by
    intro e ζ W e0 e1 lW hcost
    have near : ∀ y, (∀ p, ‖y - Q p‖ < 3) → cost w Q e W ≤ cost w Q e y := by
      intro y hy
      have ev : ∀ᶠ k in atTop, ∀ p, ‖y - q (φ k) p‖ ≤ 3 := by
        rw [eventually_all]; intro p
        have t : Tendsto (fun k => ‖y - q (φ k) p‖) atTop (𝓝 ‖y - Q p‖) := (tendsto_const_nhds.sub (lqp p)).norm
        exact (t.eventually (gt_mem_nhds (hy p))).mono fun k hk => hk.le
      have t1 : Tendsto (fun k => cost w (q (φ k)) e (ζ (φ k))) atTop (𝓝 (cost w Q e W)) :=
        ((cost_cont w e).tendsto (Q, W)).comp (f := fun k => (q (φ k), ζ (φ k))) (lq.prodMk_nhds lW)
      have t3 : Tendsto (fun k => cost w (q (φ k)) e y) atTop (𝓝 (cost w Q e y)) :=
        ((cost_cont w e).tendsto (Q, y)).comp (f := fun k => (q (φ k), y)) (lq.prodMk_nhds tendsto_const_nhds)
      have t2 : Tendsto (fun k => cost w (q (φ k)) e y + C' / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 (cost w Q e y + 0)) :=
        Tendsto.add t3 (small C')
      rw [add_zero] at t2
      exact le_of_tendsto_of_tendsto t1 t2 (ev.mono fun k hk => hcost (φ k) y hk)
    intro y
    by_cases h : ∀ p, ‖y - Q p‖ < 3
    · exact near y h
    · push Not at h
      obtain ⟨p0, hp⟩ := h
      exact (near (Q p0) fun p => by have := hQ1 p0 p; linarith).trans (far_cost hwt hQ1 e0 e1 hp)
  refine ⟨Q, Z, Z', hQ, le_of_tendsto' ((lz.sub lz').norm) (fun k => hzz (φ k)), opt dl z Z h0 h1 lz hc, opt dl' z' Z' h0' h1' lz' hc'⟩
end HD
end

section
open Finset
open scoped InnerProductSpace
namespace HD
open LayoutDiameter TwoD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [Fintype F] [DecidableEq F]

/-- data of a metric space made of a frame and two light points `inr false`, `inr true` -/
structure Frame (pt : F → E) (m : F → ℕ) (l : ℝ) (ρ : F ⊕ Bool → F ⊕ Bool → ℝ) : Prop where
  hF : Nonempty F
  hm : ∀ p, 1 ≤ m p
  hl : 0 < l
  hl1 : l ≤ 1
  h1 : ∀ s t, ρ s t ≤ 1
  h0 : ∀ s, ρ s s = 0
  hsy : ∀ s t, ρ s t = ρ t s
  htr : ∀ s t u, ρ s u ≤ ρ s t + ρ t u
  hpos : ∀ s t, s ≠ t → l ≤ ρ s t
  hpt : ∀ p q, ρ (.inl p) (.inl q) = ‖pt p - pt q‖

namespace Frame
variable {pt : F → E} {m : F → ℕ} {l : ℝ} {ρ : F ⊕ Bool → F ⊕ Bool → ℝ} (A : Frame pt m l ρ)
include A

lemma rd_pos {K : ℕ} (hK : 1 ≤ K) {s t : F ⊕ Bool} (h : s ≠ t) : 1 ≤ rd K ρ s t := by
  unfold rd
  rw [Nat.one_le_ceil_iff]
  have := A.hpos s t h; have := A.hl
  have : (1:ℝ) ≤ K := by exact_mod_cast hK
  apply mul_pos <;> linarith

lemma emb_inj {K : ℕ} (hK : 1 ≤ K) : Function.Injective (emb K ρ A.h1) := by
  intro s t h
  by_contra hst
  have h1 := A.rd_pos hK hst
  rw [← emb_dist A.h1 A.h0 A.hsy A.htr s t, h, gd_self] at h1
  omega

open Classical in
/-- multiplicities: frame points become large cliques -/
noncomputable def mlt (_A : Frame pt m l ρ) (K N : ℕ) (p : F ⊕ Bool → Fin (K + 1)) : ℕ :=
  if h : ∃ f : F, p = emb K ρ _A.h1 (.inl f) then N * m h.choose else 1

lemma mlt_inl {K N : ℕ} (hK : 1 ≤ K) (f : F) : A.mlt K N (emb K ρ A.h1 (.inl f)) = N * m f := by
  have h : ∃ f' : F, emb K ρ A.h1 (.inl f) = emb K ρ A.h1 (.inl f') := ⟨f, rfl⟩
  rw [mlt, dif_pos h]
  have := A.emb_inj hK h.choose_spec
  rw [← Sum.inl.inj this]

lemma mlt_pos {K N : ℕ} (hN : 1 ≤ N) (p : F ⊕ Bool → Fin (K + 1)) : 0 < A.mlt K N p := by
  unfold mlt; split_ifs with h
  · exact Nat.mul_pos hN (A.hm _)
  · exact one_pos

open Classical in
noncomputable def lab (_A : Frame pt m l ρ) (K N : ℕ) (v : GV K (_A.mlt K N)) : Option F :=
  if h : ∃ f : F, v.1 = emb K ρ _A.h1 (.inl f) then some h.choose else none

lemma lab_some {K N : ℕ} (hK : 1 ≤ K) (v : GV K (A.mlt K N)) (f : F) :
    A.lab K N v = some f ↔ v.1 = emb K ρ A.h1 (.inl f) := by
  unfold lab
  constructor
  · intro h
    split_ifs at h with h'
    rw [← Option.some.inj h]; exact h'.choose_spec
  · intro h
    have h' : ∃ f : F, v.1 = emb K ρ A.h1 (.inl f) := ⟨f, h⟩
    rw [dif_pos h']
    have := h'.choose_spec.symm.trans h
    rw [Sum.inl.inj (A.emb_inj hK this)]

lemma lab_none {K N : ℕ} (v : GV K (A.mlt K N)) :
    A.lab K N v = none ↔ ¬ ∃ f : F, v.1 = emb K ρ A.h1 (.inl f) := by
  unfold lab; split_ifs with h <;> simp [h]

lemma card_lab {K N : ℕ} (hK : 1 ≤ K) (f : F) :
    #(univ.filter fun v => A.lab K N v = some f) = N * m f := by
  classical
  rw [← A.mlt_inl (N := N) hK f, ← Fintype.card_fin (A.mlt K N (emb K ρ A.h1 (.inl f))), ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun i _ => (⟨emb K ρ A.h1 (.inl f), i⟩ : GV K (A.mlt K N))) ?_ ?_ ?_
  · intro i _; simp [A.lab_some hK]
  · intro i _ j _ h; simpa using h
  · rintro ⟨p, i⟩ h
    simp only [mem_filter, mem_univ, true_and, A.lab_some hK] at h
    subst h; exact ⟨i, mem_univ _, rfl⟩

lemma card_none {K N : ℕ} : #(univ.filter fun v => A.lab K N v = none) ≤ (K + 1) ^ Fintype.card (F ⊕ Bool) := by
  classical
  have : (K + 1) ^ Fintype.card (F ⊕ Bool) = #(univ : Finset (F ⊕ Bool → Fin (K + 1))) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [this]
  refine Finset.card_le_card_of_injOn (fun v => v.1) (fun _ _ => mem_univ _) ?_
  rintro ⟨p, i⟩ hv ⟨p', i'⟩ hv' h
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, A.lab_none] at hv
  dsimp only at h; subst h
  have h1 : A.mlt K N p = 1 := by rw [mlt, dif_neg hv]
  congr 1
  apply Fin.ext; have := i.2; have := i'.2; omega

/-- the vertex carrying a light point -/
noncomputable def lt (K : ℕ) {N : ℕ} (hN : 1 ≤ N) (b : Bool) : GV K (A.mlt K N) :=
  ⟨emb K ρ A.h1 (.inr b), ⟨0, A.mlt_pos hN _⟩⟩

lemma lab_lt {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (b : Bool) : A.lab K N (A.lt K hN b) = none := by
  rw [A.lab_none]; rintro ⟨f, h⟩
  have := A.emb_inj hK h
  exact absurd this (by simp)

lemma dist_emb {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) {u v : GV K (A.mlt K N)} {s t : F ⊕ Bool} (hst : s ≠ t)
    (hu : u.1 = emb K ρ A.h1 s) (hv : v.1 = emb K ρ A.h1 t) :
    K * ρ s t ≤ ((gking K (A.mlt K N)).dist u v : ℝ) ∧ ((gking K (A.mlt K N)).dist u v : ℝ) ≤ K * ρ s t + 1 := by
  have huv : u ≠ v := by
    rintro rfl; exact hst (A.emb_inj hK (hu.symm.trans hv))
  have h1 := A.rd_pos hK hst
  rw [gking_dist (A.mlt_pos hN) huv, hu, hv, emb_dist A.h1 A.h0 A.hsy A.htr, max_eq_right h1]
  constructor
  · exact Nat.le_ceil _
  · refine (Nat.ceil_lt_add_one ?_).le
    have h2 := A.hpos s t hst; have h3 := A.hl
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

lemma blow {K R N : ℕ} (hK : 1 ≤ K) (hR : R = (K + 1) ^ Fintype.card (F ⊕ Bool)) (hN : N = R * K ^ 4) :
    Blow pt m l K N R (A.lab K N) (fun u v => ((gking K (A.mlt K N)).dist u v : ℝ)) := by
  have hR1 : 1 ≤ R := by rw [hR]; exact Nat.one_le_pow _ _ (by omega)
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.mul_pos hR1 (by positivity)
  have hM := A.mlt_pos (K := K) hN1
  have ne : ∀ p p' : F, p ≠ p' → (Sum.inl p : F ⊕ Bool) ≠ .inl p' := fun p p' h h' => h (Sum.inl.inj h')
  refine ⟨A.hl, A.hl1, A.hF, A.hm, fun p p' h => ?_, fun p p' => ?_, hK, hR1, hN.ge, A.card_lab hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← A.hpt]; exact A.hpos _ _ (ne _ _ h)
  · rw [← A.hpt]; exact A.h1 _ _
  · rw [hR]; exact A.card_none
  · intro i j; rw [SimpleGraph.dist_comm]
  · intro i j p hi hj hij
    rw [A.lab_some hK] at hi hj
    rw [gking_dist hM hij, hi, hj, gd_self]; simp
  · intro i j p p' hi hj hpp
    rw [A.lab_some hK] at hi hj
    rw [← A.hpt]; exact (A.dist_emb hK hN1 (ne _ _ hpp) hi hj).1
  · intro i j p p' hi hj hpp
    rw [A.lab_some hK] at hi hj
    rw [← A.hpt]; exact (A.dist_emb hK hN1 (ne _ _ hpp) hi hj).2
  · intro i j hij
    rw [gking_dist hM hij]; exact_mod_cast le_max_left _ _

end Frame

/-- optimality is invariant under renaming the vertices -/
lemma optimal_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {d : κ → κ → ℝ} {x : κ → E} (h : Optimal d x) : Optimal (fun i j => d (e i) (e j)) (fun i => x (e i)) := by
  have key : ∀ y : κ → E, energy (fun i j => d (e i) (e j)) (fun i => y (e i)) = energy d y := by
    intro y
    unfold energy
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun j _ => by simp [e.injective.eq_iff]
  intro y
  have := h (fun k => y (e.symm k))
  rw [key]
  refine this.trans (le_of_eq ?_)
  rw [← key]; simp

/-- **Transfer.** If the two light points of a frame always settle more than 2 apart, some graph has all its optimal
layouts wider than twice its diameter. -/
theorem transfer {r : ℕ} {pt : F → EuclideanSpace ℝ (Fin r)} {m : F → ℕ} {l : ℝ} {ρ : F ⊕ Bool → F ⊕ Bool → ℝ}
    (A : Frame pt m l ρ)
    (H : ∀ (q : F → EuclideanSpace ℝ (Fin r)) (z z' : EuclideanSpace ℝ (Fin r)), (∀ p p', ‖q p - q p'‖ = ‖pt p - pt p'‖) →
      (∀ y, cost (fun p => (m p : ℝ)) q (fun p => ρ (.inr false) (.inl p)) z ≤ cost (fun p => (m p : ℝ)) q (fun p => ρ (.inr false) (.inl p)) y) →
      (∀ y, cost (fun p => (m p : ℝ)) q (fun p => ρ (.inr true) (.inl p)) z' ≤ cost (fun p => (m p : ℝ)) q (fun p => ρ (.inr true) (.inl p)) y) →
      2 < ‖z - z'‖) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧
      (∃ x : Fin n → EuclideanSpace ℝ (Fin r), ∀ y : Fin n → EuclideanSpace ℝ (Fin r), kamadaKawai G x ≤ kamadaKawai G y) ∧
      ∀ x : Fin n → EuclideanSpace ℝ (Fin r),
        (∀ y : Fin n → EuclideanSpace ℝ (Fin r), kamadaKawai G x ≤ kamadaKawai G y) →
        ∃ i j, 2 * (G.diam : ℝ) < ‖x i - x j‖ := by
  classical
  by_contra hcon
  push Not at hcon
  have hl : ∀ b p, l ≤ ρ (.inr b) (.inl p) := fun b p => A.hpos _ _ (by simp)
  have hl' : ∀ b p, 0 < ρ (.inr b) (.inl p) := fun b p => A.hl.trans_le (hl b p)
  obtain ⟨q, z, z', h1, h2, h3, h4⟩ := limit_config (pt := pt) (w := fun p => (m p : ℝ))
    (dl := fun p => ρ (.inr false) (.inl p)) (dl' := fun p => ρ (.inr true) (.inl p))
    (C := Blow.C3 m l + 1) (C' := 2 * Blow.C6 m l + 25)
    (fun p p' => by rw [← A.hpt]; exact A.h1 _ _) (fun p => Nat.cast_nonneg _) (hl' _) (fun p => A.h1 _ _) (hl' _) (fun p => A.h1 _ _)
    (by
      intro K hK
      obtain ⟨R, hR⟩ : ∃ R, R = (K + 1) ^ Fintype.card (F ⊕ Bool) := ⟨_, rfl⟩
      obtain ⟨N, hN⟩ : ∃ N, N = R * K ^ 4 := ⟨_, rfl⟩
      have hR1 : 1 ≤ R := by rw [hR]; exact Nat.one_le_pow _ _ (by omega)
      have hN1 : 1 ≤ N := by rw [hN]; exact Nat.mul_pos hR1 (by positivity)
      have hM := A.mlt_pos (K := K) hN1
      have B := A.blow hK hR hN
      let G := gking K (A.mlt K N)
      let e := Fintype.equivFin (GV K (A.mlt K N))
      have iso := SimpleGraph.Iso.comap e.symm G
      have hc : (G.comap e.symm).Connected := iso.connected_iff.mpr (gking_connected hM)
      obtain ⟨x, hx, hw⟩ := hcon _ (G.comap e.symm) hc (exists_optimal _ hc)
      have hd : (G.comap e.symm).diam = G.diam := iso_diam iso hc (gking_connected hM)
      have hdK : ((G.comap e.symm).diam : ℝ) ≤ K := by rw [hd]; exact_mod_cast gking_diam hK hM
      have hopt : Optimal (fun i j => ((G.comap e.symm).dist i j : ℝ)) x := by
        intro y; rw [energy_eq, energy_eq]; linarith [hx y]
      have hopt2 := optimal_equiv e hopt
      have hdist : (fun u v => ((G.comap e.symm).dist (e u) (e v) : ℝ)) = fun u v => (G.dist u v : ℝ) := by
        funext u v
        have := (SimpleGraph.Iso.comap e.symm G).dist_eq (u := e u) (v := e v)
        simp only [SimpleGraph.Iso.comap_apply, Equiv.symm_apply_apply] at this
        rw [← this]
      rw [hdist] at hopt2
      have hlt : ∀ b (i : GV K (A.mlt K N)) p, A.lab K N i = some p →
          K * ρ (.inr b) (.inl p) ≤ (G.dist (A.lt K hN1 b) i : ℝ) ∧ (G.dist (A.lt K hN1 b) i : ℝ) ≤ K * ρ (.inr b) (.inl p) + 1 := by
        intro b i p hi
        rw [A.lab_some hK] at hi
        exact A.dist_emb hK hN1 (by simp) rfl hi
      exact one_scale B hopt2 (fun i j => (hw _ _).trans (by linarith)) (A.lab_lt hK hN1 false) (A.lab_lt hK hN1 true)
        (hl false) (fun p => A.h1 _ _) (hl true) (fun p => A.h1 _ _)
        (fun i p hi => (hlt false i p hi).1) (fun i p hi => (hlt false i p hi).2)
        (fun i p hi => (hlt true i p hi).1) (fun i p hi => (hlt true i p hi).2))
  exact absurd (H q z z' h1 h3 h4) (not_lt.mpr h2)
end HD
end

section
open Finset
open scoped InnerProductSpace
namespace HD
namespace Con
variable {n : ℕ} (C : Con n)

abbrev FF (n : ℕ) := Option (J n)
noncomputable def pt : FF n → Sp n
  | none => 0
  | some j => C.q j

lemma pt_none : C.pt none = 0 := rfl

lemma P2_zero (x t : ℝ) (i : Fin n) : (P2 x t i) 0 = x := by simp [P2, (Fin.succ_ne_zero i).symm]
lemma P2_succ (x t : ℝ) (i k : Fin n) : (P2 x t i) k.succ = if k = i then t else 0 := by
  simp [P2, Fin.succ_ne_zero k, Pi.single_apply]

lemma sg_sq (σ : Bool) : sg σ ^ 2 = 1 := by cases σ <;> simp [sg]

/-- rigidity of the frame: the coordinates of every point are determined by inner products -/
lemma rigidity {q : FF n → Sp n} (hq : ∀ p p', ‖q p - q p'‖ = ‖C.pt p - C.pt p'‖) :
    ∃ (T : Sp n ≃ₗᵢ[ℝ] Sp n) (v : Sp n), ∀ p, q p = T (C.pt p) + v := by
  have hb := C.hb
  have ha := C.ha0
  let i0 : Fin n := ⟨0, C.hn⟩
  set u : FF n → Sp n := fun p => q p - q none with hu
  have hin : ∀ p p', ⟪u p, u p'⟫_ℝ = ⟪C.pt p, C.pt p'⟫_ℝ := by
    intro p p'
    have h1 : ‖u p‖ = ‖C.pt p‖ := by simpa [hu, pt_none] using hq p none
    have h2 : ‖u p'‖ = ‖C.pt p'‖ := by simpa [hu, pt_none] using hq p' none
    have h3 : ‖u p - u p'‖ = ‖C.pt p - C.pt p'‖ := by simpa [hu] using hq p p'
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two, h1, h2, h3]
  -- the standard basis from the frame, with the same recipe on both sides
  let f : (FF n → Sp n) → Fin (n + 1) → Sp n := fun w =>
    Fin.cons (-(2 * C.a)⁻¹ • (w (some (false, i0, true)) + w (some (false, i0, false))))
      fun i => (2 * C.b)⁻¹ • (w (some (true, i, true)) - w (some (true, i, false)))
  have hstd : ∀ (x : Sp n) j, ⟪x, f C.pt j⟫_ℝ = x j := by
    intro x j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [f, Fin.cons_zero, real_inner_smul_right, inner_add_right, pt, Con.q, qJ, inner_P2, sg]
      have : C.a ≠ 0 := by linarith
      simp; field_simp; ring
    · simp only [f, Fin.cons_succ, real_inner_smul_right, inner_sub_right, pt, Con.q, qJ, inner_P2, sg]
      simp; field_simp; ring
  have h1 : ∀ p j, ⟪u p, f u j⟫_ℝ = C.pt p j := by
    intro p j
    rw [← hstd]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [f, Fin.cons_zero, real_inner_smul_right, inner_add_right, hin]
    · simp only [f, Fin.cons_succ, real_inner_smul_right, inner_sub_right, hin]
  have h2 : ∀ k j, ⟪f u k, f u j⟫_ℝ = (f C.pt k) j := by
    intro k j
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [f, Fin.cons_zero, real_inner_smul_left, inner_add_left]
      have a1 := h1 (some (false, i0, true)) j
      have a2 := h1 (some (false, i0, false)) j
      simp only [f] at a1 a2
      rw [a1, a2]; simp [pt]; try ring
    · simp only [f, Fin.cons_succ, real_inner_smul_left, inner_sub_left]
      have a1 := h1 (some (true, i, true)) j
      have a2 := h1 (some (true, i, false)) j
      simp only [f] at a1 a2
      rw [a1, a2]; simp [pt]; try ring
  have h3 : ∀ k j, (f C.pt k) j = if k = j then 1 else 0 := by
    intro k j
    have h := hstd (EuclideanSpace.single j 1) k
    rw [EuclideanSpace.inner_single_left] at h
    simp only [map_one, one_mul] at h
    rw [h]; simp [Pi.single_apply]
  have hon : Orthonormal ℝ (Set.univ.restrict (f u)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨k, hk⟩ ⟨j, hj⟩
    have e : ⟪f u k, f u j⟫_ℝ = if k = j then 1 else 0 := by rw [h2, h3]
    simp only [Subtype.mk.injEq]
    exact e
  obtain ⟨B, hB⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨B.repr.symm, q none, fun p => ?_⟩
  have h4 : B.repr (u p) = C.pt p := by
    ext j
    rw [B.repr_apply_apply, hB j (Set.mem_univ _), real_inner_comm, h1]
  rw [← h4, LinearIsometryEquiv.symm_apply_apply]
  simp [hu]
end Con
end HD
end

section
open Finset
open scoped InnerProductSpace
namespace HD
open LayoutDiameter TwoD
namespace Con
variable {n : ℕ} (C : Con n)

/-- preferred distances of the two light points -/
noncomputable def dO : FF n → ℝ
  | none => 1
  | some j => cJ (C.δ * C.η) 1 j
noncomputable def dP : FF n → ℝ
  | none => 1
  | some j => cJ 1 C.e j
noncomputable def dd (b : Bool) : FF n → ℝ := if b then C.dP else C.dO

noncomputable def rho : FF n ⊕ Bool → FF n ⊕ Bool → ℝ
  | .inl p, .inl p' => ‖C.pt p - C.pt p'‖
  | .inl p, .inr b => C.dd b p
  | .inr b, .inl p => C.dd b p
  | .inr b, .inr b' => if b = b' then 0 else 1

lemma dist_P2P2 (x t x' t' : ℝ) (i i' : Fin n) :
    ‖(P2 x' t' i' : Sp n) - P2 x t i‖ ^ 2 = (x' - x) ^ 2 + t ^ 2 + t' ^ 2 - 2 * t * (if i = i' then t' else 0) := by
  rw [norm_sub_sq_real, inner_P2, norm_P2, norm_P2, P2_zero, P2_succ]; ring

lemma dist_lo (x t x' t' : ℝ) (i i' : Fin n) : |x' - x| ≤ ‖(P2 x' t' i' : Sp n) - P2 x t i‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [dist_P2P2]; split_ifs <;> nlinarith [sq_nonneg (t - t'), sq_nonneg t, sq_nonneg t']

lemma dist_hi {x t x' t' : ℝ} (i i' : Fin n) {c : ℝ} (hc : 0 ≤ c) (h : (x' - x) ^ 2 + (|t| + |t'|) ^ 2 ≤ c ^ 2) :
    ‖(P2 x' t' i' : Sp n) - P2 x t i‖ ≤ c := by
  refine (abs_le_of_sq_le_sq' (le_trans ?_ h) hc).2
  rw [dist_P2P2]
  have h1 := sq_abs t; have h2 := sq_abs t'
  have h3 : -(t * t') ≤ |t| * |t'| := by rw [← abs_mul]; exact (neg_le_abs (t * t'))
  have h4 : 0 ≤ |t| * |t'| := by positivity
  split_ifs <;> nlinarith

lemma abs_sg (σ : Bool) (y : ℝ) (hy : 0 ≤ y) : |sg σ * y| = y := by
  cases σ <;> simp [sg, abs_of_nonneg hy]

lemma hb1 : C.b ≤ 1 / 10 ^ 5 := by
  refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
  rw [C.hb2]; refine C.hηs.trans (by norm_num)

lemma δη_bounds : 5 / 4 * C.η ≤ C.δ * C.η ∧ C.δ * C.η ≤ 1 / 100 := by
  have hη := C.hη; have hηs := C.hηs; have hN := C.hN
  have h0 : 0 < 1 / (16 * C.N) := by positivity
  have h1 : 1 / (16 * C.N) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  constructor
  · apply mul_le_mul_of_nonneg_right _ hη.le; rw [C.hδ]; linarith
  · have : C.δ ≤ 5 / 2 := by rw [C.hδ]; linarith
    nlinarith

/-- frame distances: (AA) small, (BB) small, (AB) between `a+h` and 1, (AY) between `a` and 1, (BY) between `h` and 1 -/
lemma AA (i i' : Fin n) (σ σ' : Bool) : ‖C.q (false, i', σ') - C.q (false, i, σ)‖ ≤ 3 / 2 * C.η := by
  have hη := C.hη
  apply dist_hi i i' (by positivity)
  rw [abs_sg _ _ (by positivity), abs_sg _ _ (by positivity)]
  exact le_of_eq (by ring)
lemma BB (i i' : Fin n) (σ σ' : Bool) : ‖C.q (true, i', σ') - C.q (true, i, σ)‖ ≤ 1 := by
  have hb := C.hb; have hb1 := C.hb1
  apply dist_hi i i' (by positivity)
  rw [abs_sg _ _ hb.le, abs_sg _ _ hb.le]
  nlinarith
lemma AB_lo (i i' : Fin n) (σ σ' : Bool) : C.a + C.h ≤ ‖C.q (false, i', σ') - C.q (true, i, σ)‖ := by
  have := dist_lo C.h (sg σ * C.b) (-C.a) (sg σ' * (3 / 4 * C.η)) i i'
  refine le_trans ?_ this
  rw [abs_of_nonpos (by have := C.ha0; have := C.hh0; linarith)]; linarith
lemma AB_hi (i i' : Fin n) (σ σ' : Bool) : ‖C.q (false, i', σ') - C.q (true, i, σ)‖ ≤ 1 := by
  have hb := C.hb; have hb1 := C.hb1; have hη := C.hη; have hηs := C.hηs
  apply dist_hi i i' (by positivity)
  rw [abs_sg _ _ hb.le, abs_sg _ _ (by positivity)]
  have e : (-C.a - C.h) ^ 2 + (C.b + 3 / 4 * C.η) ^ 2 = (1 - 3 / 4 * C.η) ^ 2 + (C.η + 3 / 2 * (C.b * C.η) + 9 / 16 * C.η ^ 2) := by
    rw [C.ha, C.hh]
    have := C.hb2
    linear_combination this
  rw [e]
  have h1 : C.b * C.η ≤ 1 / 10 ^ 5 * C.η := by gcongr
  have h2 : C.η ^ 2 ≤ 1 / 10 ^ 10 * C.η := by rw [sq]; gcongr
  have e2 : (1 - 3 / 4 * C.η) ^ 2 = 1 - 3 / 2 * C.η + 9 / 16 * C.η ^ 2 := by ring
  rw [e2]; linarith
lemma nA (i : Fin n) (σ : Bool) : C.a ≤ ‖C.q (false, i, σ)‖ ∧ ‖C.q (false, i, σ)‖ ≤ 1 := by
  have hη := C.hη; have hηs := C.hηs; have ha0 := C.ha0
  have e : ‖C.q (false, i, σ)‖ ^ 2 = C.a ^ 2 + 9 / 16 * C.η ^ 2 := by
    rw [q, qJ, norm_P2, mul_pow, sg_sq]; ring
  constructor
  · refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2; rw [e]; nlinarith
  · refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2; rw [e, C.ha]; nlinarith
lemma nB (i : Fin n) (σ : Bool) : C.h ≤ ‖C.q (true, i, σ)‖ ∧ ‖C.q (true, i, σ)‖ ≤ 1 := by
  have hη := C.hη; have hηs := C.hηs; have hh0 := C.hh0
  have e : ‖C.q (true, i, σ)‖ ^ 2 = C.h ^ 2 + C.η := by
    rw [q, qJ, norm_P2, mul_pow, sg_sq, C.hb2]; ring
  constructor
  · refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2; rw [e]; linarith
  · refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2; rw [e, C.hh]; nlinarith

lemma pt_le (p p' : FF n) : ‖C.pt p - C.pt p'‖ ≤ 1 := by
  rcases p with _ | ⟨t, i, σ⟩ <;> rcases p' with _ | ⟨t', i', σ'⟩
  · simp [pt]
  · simp only [pt, zero_sub, norm_neg]; cases t'
    exacts [(C.nA _ _).2, (C.nB _ _).2]
  · simp only [pt, sub_zero]; cases t
    exacts [(C.nA _ _).2, (C.nB _ _).2]
  · simp only [pt]; cases t <;> cases t'
    · refine (C.AA _ _ _ _).trans ?_; linarith [C.hηs]
    · exact C.AB_hi _ _ _ _
    · rw [norm_sub_rev]; exact C.AB_hi _ _ _ _
    · exact C.BB _ _ _ _

lemma dd_bounds (b : Bool) (p : FF n) : 0 < C.dd b p ∧ C.dd b p ≤ 1 := by
  have h1 := C.δη_bounds; have hη := C.hη; have he := C.he0; have hh := C.hh0; have he1 := C.he
  cases b <;> rcases p with _ | ⟨t, i, σ⟩ <;> simp only [dd, dO, dP, Bool.false_eq_true, if_false, if_true, cJ] <;>
    try (cases t <;> simp only) 
  all_goals constructor <;> linarith

/-- triangle inequalities between a light point and two frame points -/
lemma tri1 (b : Bool) (p p' : FF n) : C.dd b p ≤ C.dd b p' + ‖C.pt p - C.pt p'‖ := by
  have h1 := C.δη_bounds; have hη := C.hη; have he := C.he0; have hh := C.hh0; have he1 := C.he
  have hηs := C.hηs; have ha := C.ha
  have hn := norm_nonneg (C.pt p - C.pt p')
  rcases p with _ | ⟨t, i, σ⟩ <;> rcases p' with _ | ⟨t', i', σ'⟩
  · linarith
  · have a1 := C.nA i' σ'; have a2 := C.nB i' σ'
    simp only [pt, zero_sub, norm_neg]
    cases b <;> cases t' <;> simp only [dd, dO, dP, Bool.false_eq_true, if_false, if_true, cJ] <;> linarith
  · have a1 := C.nA i σ; have a2 := C.nB i σ
    simp only [pt, sub_zero]
    cases b <;> cases t <;> simp only [dd, dO, dP, Bool.false_eq_true, if_false, if_true, cJ] <;> linarith
  · have a1 := C.AB_lo i' i σ' σ; have a2 := C.AB_lo i i' σ σ'
    rw [norm_sub_rev] at a2
    simp only [pt] at hn ⊢
    cases b <;> cases t <;> cases t' <;> simp only [dd, dO, dP, Bool.false_eq_true, if_false, if_true, cJ] <;> linarith

lemma tri2 (b : Bool) (p p' : FF n) : ‖C.pt p - C.pt p'‖ ≤ C.dd b p + C.dd b p' := by
  have h1 := C.δη_bounds; have hη := C.hη; have he := C.he0; have hh := C.hh0
  have h2 := C.pt_le p p'
  have b1 := C.dd_bounds b p; have b2 := C.dd_bounds b p'
  rcases p with _ | ⟨t, i, σ⟩ <;> rcases p' with _ | ⟨t', i', σ'⟩
  · simp only [pt, sub_self, norm_zero]; linarith
  · cases b <;> cases t' <;> simp only [dd, dO, dP, Bool.false_eq_true, if_false, if_true, cJ] at b1 b2 ⊢ <;> linarith
  · cases b <;> cases t <;> simp only [dd, dO, dP, Bool.false_eq_true, if_false, if_true, cJ] at b1 b2 ⊢ <;> linarith
  · have a1 := C.AA i' i σ' σ
    cases b <;> cases t <;> cases t' <;>
      simp only [dd, dO, dP, Bool.false_eq_true, if_false, if_true, cJ, pt] at b1 b2 h2 ⊢ <;> linarith

lemma pt_inj {p p' : FF n} (h : C.pt p = C.pt p') : p = p' := by
  have hη := C.hη; have hb := C.hb; have ha := C.ha0; have hh := C.hh0
  have sinj : ∀ (σ σ' : Bool) (y : ℝ), y ≠ 0 → sg σ * y = sg σ' * y → σ = σ' := by
    intro σ σ' y hy h
    have := mul_right_cancel₀ hy h
    cases σ <;> cases σ' <;> simp [sg] at this ⊢ <;> norm_num at this
  have key : ∀ (x t : ℝ) (i i' : Fin n) (σ σ' : Bool), t ≠ 0 → (P2 x (sg σ * t) i : Sp n) = P2 x (sg σ' * t) i' → i = i' ∧ σ = σ' := by
    intro x t i i' σ σ' ht h
    have h1 := congrArg (fun v : Sp n => v i.succ) h
    simp only [P2_succ, if_true] at h1
    have hs : sg σ ≠ 0 := by cases σ <;> simp [sg]
    split_ifs at h1 with h2
    · exact ⟨h2, sinj _ _ _ ht h1⟩
    · exact absurd h1 (mul_ne_zero hs ht)
  have z : ∀ p p' : FF n, C.pt p = C.pt p' → (C.pt p) 0 = (C.pt p') 0 := fun p p' h => by rw [h]
  have h0 := z _ _ h
  rcases p with _ | ⟨t, i, σ⟩ <;> rcases p' with _ | ⟨t', i', σ'⟩
  · rfl
  · cases t' <;> simp only [pt, q, qJ, P2_zero, PiLp.zero_apply] at h0 <;> linarith
  · cases t <;> simp only [pt, q, qJ, P2_zero, PiLp.zero_apply] at h0 <;> linarith
  · cases t <;> cases t' <;> simp only [pt, q, qJ, P2_zero] at h0 h
    · obtain ⟨rfl, rfl⟩ := key _ _ _ _ _ _ (by positivity) h; rfl
    · linarith
    · linarith
    · obtain ⟨rfl, rfl⟩ := key _ _ _ _ _ _ hb.ne' h; rfl

lemma rho_pos {s t : FF n ⊕ Bool} (h : s ≠ t) : 0 < C.rho s t := by
  rcases s with p | b <;> rcases t with p' | b' <;> simp only [rho]
  · rw [norm_pos_iff, sub_ne_zero]; exact fun h' => h (by rw [C.pt_inj h'])
  · exact (C.dd_bounds _ _).1
  · exact (C.dd_bounds _ _).1
  · rw [if_neg (fun h' => h (by rw [h']))]; exact one_pos

lemma frame (m : FF n → ℕ) (hm : ∀ p, 1 ≤ m p) : ∃ l, Frame C.pt m l C.rho := by
  classical
  obtain ⟨l, hl, hl1, hlp⟩ : ∃ l > 0, l ≤ 1 ∧ ∀ s t, s ≠ t → l ≤ C.rho s t := by
    let T : Finset ((FF n ⊕ Bool) × (FF n ⊕ Bool)) := univ.filter fun x => x.1 ≠ x.2
    have hT : T.Nonempty := ⟨(.inr true, .inr false), by simp [T]⟩
    obtain ⟨x, hx, hmin⟩ := T.exists_min_image (fun x => C.rho x.1 x.2) hT
    refine ⟨min 1 (C.rho x.1 x.2), lt_min one_pos (C.rho_pos (by simpa [T] using hx)), min_le_left _ _, fun s t h => ?_⟩
    exact (min_le_right _ _).trans (hmin (s, t) (by simpa [T] using h))
  refine ⟨l, ⟨⟨none⟩, hm, hl, hl1, ?_, ?_, ?_, ?_, hlp, fun _ _ => rfl⟩⟩
  · rintro (p | b) (p' | b') <;> simp only [rho]
    · exact C.pt_le _ _
    · exact (C.dd_bounds _ _).2
    · exact (C.dd_bounds _ _).2
    · split_ifs <;> norm_num
  · rintro (p | b) <;> simp [rho]
  · rintro (p | b) (p' | b') <;> simp only [rho]
    · exact norm_sub_rev _ _
    · simp only [eq_comm]
  · rintro (p | b) (p' | b') (p'' | b'') <;> simp only [rho]
    · exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    · have := C.tri1 b'' p p'; linarith
    · exact C.tri2 b' p p''
    · have h1 := C.dd_bounds b' p; have h2 := C.dd_bounds b'' p
      split_ifs with h
      · subst h; linarith
      · linarith
    · have := C.tri1 b p'' p'; rw [norm_sub_rev] at this; linarith
    · have h := C.tri2 b p' p'
      have h1 := C.dd_bounds b p'; have h2 := C.dd_bounds b'' p'
      split_ifs
      · linarith
      · -- distance 1 between the light points
        have k1 : ∀ p : FF n, 1 ≤ C.dd false p + C.dd true p := by
          intro p
          have := C.δη_bounds; have := C.hη; have := C.he0
          rcases p with _ | ⟨t, i, σ⟩
          · simp [dd, dO, dP]
          · cases t <;> simp only [dd, dO, dP, Bool.false_eq_true, if_false, if_true, cJ] <;> linarith
        have := k1 p'
        cases b <;> cases b'' <;> simp_all <;> linarith [k1 p']
    · have h1 := C.dd_bounds b p''; have h2 := C.dd_bounds b' p''
      split_ifs with h
      · subst h; linarith
      · linarith
    · split_ifs <;> simp_all
end Con
end HD
end

section
open Finset
open scoped InnerProductSpace
namespace HD
open LayoutDiameter TwoD

/-- explicit constants for dimension `n + 1` -/
noncomputable def con (n : ℕ) (hn : 0 < n) : Con n where
  N := n
  η := 1 / (10 ^ 10 * n ^ 4)
  h := 1 / (10 ^ 10 * n ^ 4) / 4
  b := 1 / (10 ^ 5 * n ^ 2)
  e := 1 - 1 / (10 ^ 10 * n ^ 4) / 4
  a := 1 - 1 / (10 ^ 10 * n ^ 4)
  δ := 5 / 4 * (1 + 1 / (16 * n))
  β := 1 / (40 * n)
  hn := hn
  hNn := rfl
  hη := by positivity
  hη1 := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    rw [one_div, inv_mul_cancel₀ (by positivity)]
  hh := rfl
  hb := by positivity
  hb2 := by rw [div_pow, mul_pow]; congr 1 <;> ring
  he := rfl
  ha := rfl
  hδ := rfl
  hβ := rfl

variable {n : ℕ}

/-- integer masses: `S` is the ratio between the centre and the light clusters -/
def ms (n S : ℕ) : Con.FF n → ℕ
  | none => S * (2 * n * (64 * 10 ^ 10 * n ^ 5) ^ 2 * (80 * n ^ 2))
  | some (false, _, _) => (5 * (16 * n + 1)) ^ 2 * (80 * n ^ 2)
  | some (true, _, _) => 2 * n * (64 * 10 ^ 10 * n ^ 5) ^ 2

lemma ms_pos (hn : 0 < n) {S : ℕ} (hS : 0 < S) (p : Con.FF n) : 1 ≤ ms n S p := by
  rcases p with _ | ⟨t, i, σ⟩
  · simp only [ms]; exact Nat.succ_le_of_lt (by positivity)
  · cases t <;> simp only [ms] <;> exact Nat.succ_le_of_lt (by positivity)

lemma ms_some (hn : 0 < n) {S : ℕ} (hS : 0 < S) (j : J n) :
    (ms n S (some j) : ℝ) = (ms n S none : ℝ) * (1 / S * (con n hn).w j) := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < S := by exact_mod_cast hS
  obtain ⟨t, i, σ⟩ := j
  cases t <;> simp only [ms, Con.w, cJ, con] <;> push_cast <;> field_simp <;> ring

/-- the cost with integer masses is a multiple of the cost studied before -/
lemma cost_ms (hn : 0 < n) {S : ℕ} (hS : 0 < S) {dl : Con.FF n → ℝ} (h1 : dl none = 1) (y : Sp n) :
    cost (fun p => (ms n S p : ℝ)) (con n hn).pt dl y =
      (ms n S none : ℝ) * ((‖y‖ - 1) ^ 2 + 1 / S * cost (con n hn).w (con n hn).q (fun j => dl (some j)) y) := by
  unfold cost
  rw [Fintype.sum_option, h1, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · simp [Con.pt]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h := ms_some hn hS j
    simp only [h, Con.pt]; ring

/-- **The 2D conjecture is false in every dimension `n + 1 ≥ 2`.** -/
theorem wide_graph (n : ℕ) (hn : 0 < n) : ∃ (k : ℕ) (G : SimpleGraph (Fin k)), G.Connected ∧
    (∃ x : Fin k → EuclideanSpace ℝ (Fin (n + 1)), ∀ y : Fin k → EuclideanSpace ℝ (Fin (n + 1)), kamadaKawai G x ≤ kamadaKawai G y) ∧
    ∀ x : Fin k → EuclideanSpace ℝ (Fin (n + 1)),
      (∀ y : Fin k → EuclideanSpace ℝ (Fin (n + 1)), kamadaKawai G x ≤ kamadaKawai G y) →
      ∃ i j, 2 * (G.diam : ℝ) < ‖x i - x j‖ := by
  set C := con n hn with hC
  obtain ⟨s₀, hs₀, hwide⟩ := C.wide
  obtain ⟨S, hS⟩ := exists_nat_gt (1 / s₀)
  have hSr : (0:ℝ) < S := lt_trans (by positivity) hS
  have hS0 : 0 < S := by exact_mod_cast hSr
  have hs : 1 / (S:ℝ) < s₀ := by rw [div_lt_comm₀ hSr hs₀]; exact hS
  obtain ⟨l, A⟩ := C.frame (ms n S) (ms_pos hn hS0)
  refine transfer A fun q z z' hq hz hz' => ?_
  obtain ⟨T, v, hT⟩ := C.rigidity hq
  have hM : (0:ℝ) < ms n S none := by exact_mod_cast ms_pos hn hS0 none
  have tr : ∀ (dl : Con.FF n → ℝ) (y : Sp n), cost (fun p => (ms n S p : ℝ)) q dl (T y + v) =
      cost (fun p => (ms n S p : ℝ)) C.pt dl y := by
    intro dl y; unfold cost
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hT, add_sub_add_right_eq_sub, ← map_sub, T.norm_map]
  have back : ∀ y : Sp n, y = T (T.symm (y - v)) + v := fun y => by simp
  have red : ∀ (dl : Con.FF n → ℝ), dl none = 1 → ∀ y : Sp n,
      (∀ y', cost (fun p => (ms n S p : ℝ)) q dl y ≤ cost (fun p => (ms n S p : ℝ)) q dl y') →
      ∀ y', (‖T.symm (y - v)‖ - 1) ^ 2 + 1 / S * cost C.w C.q (fun j => dl (some j)) (T.symm (y - v)) ≤
        (‖y'‖ - 1) ^ 2 + 1 / S * cost C.w C.q (fun j => dl (some j)) y' := by
    intro dl h1 y hy y'
    have h := hy (T y' + v)
    rw [back y, tr, tr, cost_ms hn hS0 h1, cost_ms hn hS0 h1] at h
    have h' := le_of_mul_le_mul_left h hM
    simpa using h'
  have e1 : (fun j => C.rho (.inr false) (.inl (some j))) = cJ (C.δ * C.η) 1 := by
    funext j; simp [Con.rho, Con.dd, Con.dO]
  have e2 : (fun j => C.rho (.inr true) (.inl (some j))) = cJ 1 C.e := by
    funext j; simp [Con.rho, Con.dd, Con.dP]
  have r1 := red (fun p => C.rho (.inr false) (.inl p)) (by simp [Con.rho, Con.dd, Con.dO]) z hz
  have r2 := red (fun p => C.rho (.inr true) (.inl p)) (by simp [Con.rho, Con.dd, Con.dP]) z' hz'
  rw [e1] at r1; rw [e2] at r2
  have h := hwide (1 / S) (by positivity) hs _ _ r1 r2
  rw [← map_sub, T.symm.norm_map, sub_sub_sub_cancel_right] at h
  exact h
end HD
end

namespace TwoD
open LayoutDiameter

/-- **The 2D conjecture is false in every dimension.** For every `r ≥ 1` there is a connected graph that has an
optimal Kamada–Kawai layout in `ℝ^r`, and every such layout has two vertices more than twice the diameter of the
graph apart. -/
theorem two_diam_false_all (r : ℕ) (hr : 1 ≤ r) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧
    (∃ x : Fin n → EuclideanSpace ℝ (Fin r), ∀ y : Fin n → EuclideanSpace ℝ (Fin r), kamadaKawai G x ≤ kamadaKawai G y) ∧
    ∀ x : Fin n → EuclideanSpace ℝ (Fin r),
      (∀ y : Fin n → EuclideanSpace ℝ (Fin r), kamadaKawai G x ≤ kamadaKawai G y) →
      ∃ i j, 2 * (G.diam : ℝ) < ‖x i - x j‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact two_diam_false
  · exact HD.wide_graph n hn

/-- The conjecture fails for each fixed dimension `r ≥ 1`. -/
theorem conjecture_false_all (r : ℕ) (hr : 1 ≤ r) : ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    ∀ x : Fin n → EuclideanSpace ℝ (Fin r),
      (∀ y : Fin n → EuclideanSpace ℝ (Fin r), kamadaKawai G x ≤ kamadaKawai G y) →
        ∀ i j, ‖x i - x j‖ ≤ 2 * (G.diam : ℝ) := by
  intro h
  obtain ⟨n, G, hG, ⟨x, hx⟩, hw⟩ := two_diam_false_all r hr
  obtain ⟨i, j, hij⟩ := hw x hx
  exact absurd (h n G hG x hx i j) (not_le.mpr hij)
end TwoD

#print axioms LayoutDiameter.graph_layout_diameter
#print axioms TwoD.two_diam_false_all
#print axioms TwoD.conjecture_false_all
