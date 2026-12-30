import Mathlib
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

section part_KE1
open Real

namespace KusnerEq

/-- The function whose zero gives the exponent. -/
noncomputable def G (p : ℝ) : ℝ :=
  1 + ((2 ^ p - 3 / 2) ^ (1 / p) + (2 ^ p - 5 / 2) ^ (1 / p)) ^ p - 2 ^ p

lemma le_rpow_of_pow (x c : ℝ) (n k : ℕ) (hx : 0 ≤ x) (hc : 0 ≤ c) (hn : 0 < n)
    (h : c ^ n ≤ x ^ k) : c ≤ x ^ ((k : ℝ) / n) := by
  by_contra hlt
  push Not at hlt
  have h1 : (x ^ ((k : ℝ) / n)) ^ n < c ^ n :=
    pow_lt_pow_left₀ hlt (rpow_nonneg hx _) hn.ne'
  rw [← rpow_natCast (x ^ _), ← rpow_mul hx, div_mul_cancel₀ _ (by exact_mod_cast hn.ne'),
    rpow_natCast] at h1
  linarith

lemma rpow_le_of_pow (x c : ℝ) (n k : ℕ) (hx : 0 ≤ x) (hc : 0 ≤ c) (hn : 0 < n)
    (h : x ^ k ≤ c ^ n) : x ^ ((k : ℝ) / n) ≤ c := by
  by_contra hlt
  push Not at hlt
  have h1 : c ^ n < (x ^ ((k : ℝ) / n)) ^ n :=
    pow_lt_pow_left₀ hlt hc hn.ne'
  rw [← rpow_natCast (x ^ _), ← rpow_mul hx, div_mul_cancel₀ _ (by exact_mod_cast hn.ne'),
    rpow_natCast] at h1
  linarith

lemma two_rpow_43 : (2:ℝ) ^ ((4:ℝ)/3) = 2 ^ (((4:ℕ):ℝ)/(3:ℕ)) := by norm_num

lemma G_43_neg : G (4/3) < 0 := by
  unfold G
  set t : ℝ := (2:ℝ) ^ ((4:ℝ)/3) with ht
  have tlo : 5/2 + 1/100 ≤ t := by
    rw [ht, two_rpow_43]; apply le_rpow_of_pow <;> norm_num
  have thi : t ≤ 2.52 := by
    rw [ht, two_rpow_43]; apply rpow_le_of_pow <;> norm_num
  have e1 : (1:ℝ) / (4/3) = ((3:ℕ):ℝ)/(4:ℕ) := by norm_num
  rw [e1]
  set A := t - 3/2
  set B := t - 5/2
  have hA : A ^ (((3:ℕ):ℝ)/(4:ℕ)) ≤ 1.02 := by
    apply rpow_le_of_pow <;> norm_num [A]
    · linarith
    · calc (t - 3/2) ^ 3 ≤ (1.02:ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        _ ≤ _ := by norm_num
  have hB : B ^ (((3:ℕ):ℝ)/(4:ℕ)) ≤ 0.15 := by
    apply rpow_le_of_pow <;> norm_num [B]
    · linarith
    · calc (t - 5/2) ^ 3 ≤ (0.02:ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        _ ≤ _ := by norm_num
  have hs0 : 0 ≤ A ^ (((3:ℕ):ℝ)/(4:ℕ)) + B ^ (((3:ℕ):ℝ)/(4:ℕ)) :=
    add_nonneg (rpow_nonneg (by simp [A]; linarith) _) (rpow_nonneg (by simp [B]; linarith) _)
  have hS : (A ^ (((3:ℕ):ℝ)/(4:ℕ)) + B ^ (((3:ℕ):ℝ)/(4:ℕ))) ^ ((4:ℝ)/3) ≤ (1.17:ℝ) ^ ((4:ℝ)/3) :=
    rpow_le_rpow hs0 (by linarith) (by norm_num)
  have h117 : (1.17:ℝ) ^ ((4:ℝ)/3) ≤ 1.3 := by
    have : (1.17:ℝ) ^ ((4:ℝ)/3) = 1.17 ^ (((4:ℕ):ℝ)/(3:ℕ)) := by norm_num
    rw [this]; apply rpow_le_of_pow <;> norm_num
  linarith

lemma G_32_pos : 0 < G (3/2) := by
  unfold G
  set t : ℝ := (2:ℝ) ^ ((3:ℝ)/2) with ht
  have tlo : 2.828 ≤ t := by
    rw [ht, show (2:ℝ) ^ ((3:ℝ)/2) = 2 ^ (((3:ℕ):ℝ)/(2:ℕ)) by norm_num]
    apply le_rpow_of_pow <;> norm_num
  have thi : t ≤ 2.829 := by
    rw [ht, show (2:ℝ) ^ ((3:ℝ)/2) = 2 ^ (((3:ℕ):ℝ)/(2:ℕ)) by norm_num]
    apply rpow_le_of_pow <;> norm_num
  have e1 : (1:ℝ) / (3/2) = ((2:ℕ):ℝ)/(3:ℕ) := by norm_num
  rw [e1]
  set A := t - 3/2
  set B := t - 5/2
  have hA : 1.2 ≤ A ^ (((2:ℕ):ℝ)/(3:ℕ)) := by
    apply le_rpow_of_pow <;> norm_num [A] <;> nlinarith
  have hB : 0.45 ≤ B ^ (((2:ℕ):ℝ)/(3:ℕ)) := by
    apply le_rpow_of_pow <;> norm_num [B] <;> nlinarith
  have hS : (1.65:ℝ) ^ ((3:ℝ)/2) ≤ (A ^ (((2:ℕ):ℝ)/(3:ℕ)) + B ^ (((2:ℕ):ℝ)/(3:ℕ))) ^ ((3:ℝ)/2) :=
    rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have h165 : 2.1 ≤ (1.65:ℝ) ^ ((3:ℝ)/2) := by
    have : (1.65:ℝ) ^ ((3:ℝ)/2) = 1.65 ^ (((3:ℕ):ℝ)/(2:ℕ)) := by norm_num
    rw [this]; apply le_rpow_of_pow <;> norm_num
  linarith

lemma two_rpow_gt (p : ℝ) (hp : 4/3 ≤ p) : 5/2 < (2:ℝ) ^ p := by
  have h1 : (2:ℝ) ^ ((4:ℝ)/3) ≤ 2 ^ p := rpow_le_rpow_of_exponent_le (by norm_num) hp
  have h2 : 5/2 + 1/100 ≤ (2:ℝ) ^ ((4:ℝ)/3) := by
    rw [two_rpow_43]; apply le_rpow_of_pow <;> norm_num
  linarith

lemma G_cont : ContinuousOn G (Set.Icc (4/3) (3/2)) := by
  intro p hp
  have hp0 : 0 < p := by linarith [hp.1]
  have h2 := two_rpow_gt p hp.1
  apply ContinuousAt.continuousWithinAt
  unfold G
  have c2 : ContinuousAt (fun q : ℝ => (2:ℝ) ^ q) p :=
    (continuousAt_const_rpow (by norm_num))
  have cinv : ContinuousAt (fun q : ℝ => 1 / q) p := continuousAt_const.div continuousAt_id hp0.ne'
  have cA : ContinuousAt (fun q : ℝ => ((2:ℝ) ^ q - 3/2) ^ (1 / q)) p :=
    (c2.sub continuousAt_const).rpow cinv (Or.inl (by simp only [Pi.sub_apply]; linarith))
  have cB : ContinuousAt (fun q : ℝ => ((2:ℝ) ^ q - 5/2) ^ (1 / q)) p :=
    (c2.sub continuousAt_const).rpow cinv (Or.inl (by simp only [Pi.sub_apply]; linarith))
  have cS : ContinuousAt (fun q : ℝ => (((2:ℝ) ^ q - 3/2) ^ (1 / q) + ((2:ℝ) ^ q - 5/2) ^ (1 / q)) ^ q) p :=
    (cA.add cB).rpow continuousAt_id (Or.inr hp0)
  exact (continuousAt_const.add cS).sub c2

theorem exists_root : ∃ p ∈ Set.Icc ((4:ℝ)/3) (3/2), G p = 0 := by
  have := intermediate_value_Icc (by norm_num : (4:ℝ)/3 ≤ 3/2) G_cont
  exact this ⟨G_43_neg.le, G_32_pos.le⟩

end KusnerEq

end part_KE1

section part_KE2
open Real

namespace KusnerEq

section config
variable (p : ℝ)

noncomputable def m : ℝ := (1/2 : ℝ) ^ (1/p)
noncomputable def r : ℝ := ((2:ℝ) ^ p - 3/2) ^ (1/p)
noncomputable def b : ℝ := ((2:ℝ) ^ p - 5/2) ^ (1/p)

/-- The seven points: four vertices of a cube forming a regular tetrahedron in the first
three coordinates, and a triangle in the last two. -/
noncomputable def pts : Fin 7 → (Fin 5 → ℝ)
  | 0 => ![m p, m p, m p, 0, 0]
  | 1 => ![m p, -m p, -m p, 0, 0]
  | 2 => ![-m p, -m p, m p, 0, 0]
  | 3 => ![-m p, m p, -m p, 0, 0]
  | 4 => ![0, 0, 0, 0, r p]
  | 5 => ![0, 0, 0, 1, -b p]
  | 6 => ![0, 0, 0, -1, -b p]

end config

lemma rpow_inv_rpow' {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : (x ^ (1/p)) ^ p = x := by
  rw [← rpow_mul hx, one_div_mul_cancel hp.ne', rpow_one]

lemma sum_abs_eq (p : ℝ) (x y d : Fin 5 → ℝ) (hd : ∀ i, 0 ≤ d i)
    (h : ∀ i, (x i - y i) ^ 2 = d i ^ 2) :
    ∑ i, |x i - y i| ^ p = ∑ i, d i ^ p := by
  congr 1; ext i
  rw [(sq_eq_sq_iff_abs_eq_abs _ _).mp (h i), abs_of_nonneg (hd i)]

lemma facts (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    0 < p ∧ 0 ≤ m p ∧ 0 ≤ r p ∧ 0 ≤ b p ∧ m p ^ p = 1/2 ∧ r p ^ p = 2 ^ p - 3/2 ∧
    b p ^ p = 2 ^ p - 5/2 ∧ (2 * m p) ^ p = 2 ^ p / 2 ∧ (r p + b p) ^ p = 2 ^ p - 1 ∧
    (0:ℝ) ^ p = 0 := by
  have hp0 : 0 < p := by linarith [hp.1]
  have h2 := two_rpow_gt p hp.1
  have hm0 : 0 ≤ m p := rpow_nonneg (by norm_num) _
  have hm : m p ^ p = 1/2 := rpow_inv_rpow' (by norm_num) hp0
  refine ⟨hp0, hm0, rpow_nonneg (by linarith) _, rpow_nonneg (by linarith) _, hm,
    rpow_inv_rpow' (by linarith) hp0, rpow_inv_rpow' (by linarith) hp0, ?_, ?_, zero_rpow hp0.ne'⟩
  · rw [mul_rpow (by norm_num) hm0, hm]; ring
  · unfold G at hG; simp only [r, b]; linarith

lemma pair_0_1 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 0 k - pts p 1 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(0), (2*m p), (2*m p), (0), (0)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_0_2 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 0 k - pts p 2 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(2*m p), (2*m p), (0), (0), (0)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_0_3 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 0 k - pts p 3 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(2*m p), (0), (2*m p), (0), (0)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_0_4 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 0 k - pts p 4 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(m p), (m p), (m p), (0), (r p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_0_5 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 0 k - pts p 5 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(m p), (m p), (m p), (1), (b p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_0_6 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 0 k - pts p 6 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(m p), (m p), (m p), (1), (b p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_1_2 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 1 k - pts p 2 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(2*m p), (0), (2*m p), (0), (0)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_1_3 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 1 k - pts p 3 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(2*m p), (2*m p), (0), (0), (0)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_1_4 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 1 k - pts p 4 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(m p), (m p), (m p), (0), (r p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_1_5 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 1 k - pts p 5 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(m p), (m p), (m p), (1), (b p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_1_6 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 1 k - pts p 6 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(m p), (m p), (m p), (1), (b p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_2_3 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 2 k - pts p 3 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(0), (2*m p), (2*m p), (0), (0)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_2_4 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 2 k - pts p 4 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(m p), (m p), (m p), (0), (r p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_2_5 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 2 k - pts p 5 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(m p), (m p), (m p), (1), (b p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_2_6 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 2 k - pts p 6 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(m p), (m p), (m p), (1), (b p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_3_4 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 3 k - pts p 4 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(m p), (m p), (m p), (0), (r p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_3_5 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 3 k - pts p 5 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(m p), (m p), (m p), (1), (b p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_3_6 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 3 k - pts p 6 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(m p), (m p), (m p), (1), (b p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_4_5 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 4 k - pts p 5 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(0), (0), (0), (1), (r p + b p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_4_6 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 4 k - pts p 6 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(0), (0), (0), (1), (r p + b p)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

lemma pair_5_6 (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) :
    ∑ k, |pts p 5 k - pts p 6 k| ^ p = 2 ^ p := by
  obtain ⟨hp0, hm0, hr0, hb0, hm, hr, hb, h2m, hrb, h0⟩ := facts p hp hG
  rw [sum_abs_eq p _ _ ![(0), (0), (0), (2), (0)] (by intro k; fin_cases k <;> simp <;> positivity)
      (by intro k; fin_cases k <;> simp [pts] <;> ring)]
  simp [Fin.sum_univ_five, h0, hm, hr, hb, h2m, hrb, one_rpow]
  try ring

end KusnerEq

end part_KE2

section part_KE3
open Real

namespace KusnerEq

lemma swap_sum (p : ℝ) (x y : Fin 5 → ℝ) : ∑ k, |x k - y k| ^ p = ∑ k, |y k - x k| ^ p := by
  simp_rw [abs_sub_comm]

theorem pts_sum (p : ℝ) (hp : p ∈ Set.Icc ((4:ℝ)/3) (3/2)) (hG : G p = 0) (i j : Fin 7)
    (hij : i ≠ j) : ∑ k, |pts p i k - pts p j k| ^ p = 2 ^ p := by
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact pair_0_1 p hp hG
  · exact pair_0_2 p hp hG
  · exact pair_0_3 p hp hG
  · exact pair_0_4 p hp hG
  · exact pair_0_5 p hp hG
  · exact pair_0_6 p hp hG
  · rw [swap_sum]; exact pair_0_1 p hp hG
  · exact pair_1_2 p hp hG
  · exact pair_1_3 p hp hG
  · exact pair_1_4 p hp hG
  · exact pair_1_5 p hp hG
  · exact pair_1_6 p hp hG
  · rw [swap_sum]; exact pair_0_2 p hp hG
  · rw [swap_sum]; exact pair_1_2 p hp hG
  · exact pair_2_3 p hp hG
  · exact pair_2_4 p hp hG
  · exact pair_2_5 p hp hG
  · exact pair_2_6 p hp hG
  · rw [swap_sum]; exact pair_0_3 p hp hG
  · rw [swap_sum]; exact pair_1_3 p hp hG
  · rw [swap_sum]; exact pair_2_3 p hp hG
  · exact pair_3_4 p hp hG
  · exact pair_3_5 p hp hG
  · exact pair_3_6 p hp hG
  · rw [swap_sum]; exact pair_0_4 p hp hG
  · rw [swap_sum]; exact pair_1_4 p hp hG
  · rw [swap_sum]; exact pair_2_4 p hp hG
  · rw [swap_sum]; exact pair_3_4 p hp hG
  · exact pair_4_5 p hp hG
  · exact pair_4_6 p hp hG
  · rw [swap_sum]; exact pair_0_5 p hp hG
  · rw [swap_sum]; exact pair_1_5 p hp hG
  · rw [swap_sum]; exact pair_2_5 p hp hG
  · rw [swap_sum]; exact pair_3_5 p hp hG
  · rw [swap_sum]; exact pair_4_5 p hp hG
  · exact pair_5_6 p hp hG
  · rw [swap_sum]; exact pair_0_6 p hp hG
  · rw [swap_sum]; exact pair_1_6 p hp hG
  · rw [swap_sum]; exact pair_2_6 p hp hG
  · rw [swap_sum]; exact pair_3_6 p hp hG
  · rw [swap_sum]; exact pair_4_6 p hp hG
  · rw [swap_sum]; exact pair_5_6 p hp hG

/-- **Swanepoel's question for d = 5.** For some exponent `1 < p < 2` (in fact `4/3 ≤ p ≤ 3/2`),
the space `ℓ_p^5` (Mathlib's `PiLp p` on `Fin 5 → ℝ`, norm `(∑ |x_i|^p)^(1/p)`) contains seven
points with all pairwise distances equal to `2`. Hence `e(ℓ_p^5) ≥ 7 > 5 + 1`. -/
theorem swanepoel_d5 : ∃ p : ℝ, 1 < p ∧ p < 2 ∧
    ∃ f : Fin 7 → PiLp (ENNReal.ofReal p) (fun _ : Fin 5 => ℝ),
      ∀ i j, i ≠ j → dist (f i) (f j) = 2 := by
  obtain ⟨p, hp, hG⟩ := exists_root
  have hp0 : 0 < p := by linarith [hp.1]
  refine ⟨p, by linarith [hp.1], by linarith [hp.2], fun i => WithLp.toLp _ (pts p i), ?_⟩
  intro i j hij
  have ht : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [PiLp.dist_eq_sum (by rw [ht]; exact hp0), ht]
  simp only [Real.dist_eq]
  rw [pts_sum p hp hG i j hij, ← rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', rpow_one]

/-- The seven points are distinct, so they form a set of cardinality 7. -/
theorem swanepoel_d5_card : ∃ p : ℝ, 1 < p ∧ p < 2 ∧
    ∃ S : Finset (PiLp (ENNReal.ofReal p) (fun _ : Fin 5 => ℝ)), S.card = 7 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = 2 := by
  obtain ⟨p, h1, h2, f, hf⟩ := swanepoel_d5
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hij
    have := hf i j hij
    have hq : 0 < (ENNReal.ofReal p).toReal := by
      rw [ENNReal.toReal_ofReal (by linarith)]; linarith
    rw [h, PiLp.dist_eq_sum hq] at this
    simp [Real.zero_rpow hq.ne'] at this
    rw [Real.zero_rpow (inv_pos.mpr hq).ne'] at this; norm_num at this
  refine ⟨p, h1, h2, Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]; simp
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact hf i j (fun h => hxy (by rw [h]))

end KusnerEq


end part_KE3

#print axioms KusnerEq.swanepoel_d5
#print axioms KusnerEq.swanepoel_d5_card