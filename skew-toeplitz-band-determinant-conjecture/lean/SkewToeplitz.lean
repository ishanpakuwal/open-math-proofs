import Mathlib

open Polynomial Finset BigOperators

namespace SkewT

noncomputable section

section Toeplitz


/-- Row a of the Toeplitz system. -/
def row (c R : ℚ) (N : ℕ) (y : ℕ → ℚ) (a : ℕ) : ℚ :=
  ∑ b ∈ range N, (c * (Int.sign ((b : ℤ) - a) : ℚ) + 2 * R * ((b : ℚ) - a)) * y b

lemma row_split (c R : ℚ) (N : ℕ) (y : ℕ → ℚ) (a : ℕ) :
    row c R N y a = c * ∑ b ∈ range N, (Int.sign ((b : ℤ) - a) : ℚ) * y b
      + 2 * R * (∑ b ∈ range N, (b : ℚ) * y b - a * ∑ b ∈ range N, y b) := by
  unfold row
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun b _ => by ring)

lemma sign_diff (b a : ℕ) : (Int.sign ((b : ℤ) - a) : ℚ) - Int.sign ((b : ℤ) - (a + 1 : ℕ)) =
    (if b = a then 1 else 0) + (if b = a + 1 then 1 else 0) := by
  rcases lt_trichotomy b a with h | h | h
  · have h1 : (b : ℤ) - a < 0 := by omega
    have h2 : (b : ℤ) - (a + 1 : ℕ) < 0 := by push_cast; omega
    rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg h2, if_neg (by omega),
      if_neg (by omega)]; simp
  · subst h
    have h2 : (b : ℤ) - (b + 1 : ℕ) < 0 := by push_cast; omega
    rw [Int.sign_eq_neg_one_of_neg h2, if_pos rfl, if_neg (by omega)]; simp
  · rcases Nat.lt_or_ge (a + 1) b with h' | h'
    · have h1 : 0 < (b : ℤ) - a := by omega
      have h2 : 0 < (b : ℤ) - (a + 1 : ℕ) := by push_cast; omega
      rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos h2, if_neg (by omega),
        if_neg (by omega)]; simp
    · have hb : b = a + 1 := by omega
      subst hb
      have h1 : 0 < ((a + 1 : ℕ) : ℤ) - a := by push_cast; omega
      rw [Int.sign_eq_one_of_pos h1, if_neg (by omega), if_pos rfl]; simp

lemma row_diff (c R : ℚ) (N : ℕ) (y : ℕ → ℚ) (a : ℕ) (ha : a + 1 < N) :
    row c R N y a - row c R N y (a + 1) = c * (y a + y (a + 1)) + 2 * R * ∑ b ∈ range N, y b := by
  rw [row_split, row_split]
  have : ∑ b ∈ range N, (Int.sign ((b : ℤ) - a) : ℚ) * y b
      - ∑ b ∈ range N, (Int.sign ((b : ℤ) - (a + 1 : ℕ)) : ℚ) * y b = y a + y (a + 1) := by
    rw [← sum_sub_distrib]
    simp_rw [← sub_mul, sign_diff, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq', sum_ite_eq', if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr ha)]
  have hc1 : ((a + 1 : ℕ) : ℚ) = (a : ℚ) + 1 := by push_cast; ring
  rw [hc1]
  linear_combination c * this

lemma alt_sum (N : ℕ) (κ : ℚ) (y : ℕ → ℚ) (h : ∀ a, a + 1 < 2 * N → y a + y (a + 1) = κ) :
    ∑ b ∈ range (2 * N), y b = N * κ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      ih (fun a ha => h a (by omega))]
    have := h (2 * N) (by omega)
    push_cast; linarith

lemma alt_vals (y : ℕ → ℚ) (M : ℕ) (h : ∀ a, a + 1 < M → y a + y (a + 1) = 0) :
    ∀ b, b < M → y b = (-1) ^ b * y 0 := by
  intro b hb
  induction b with
  | zero => simp
  | succ b ih =>
    have := h b hb
    rw [pow_succ]; linarith [ih (by omega)]

lemma alt_weighted (N : ℕ) (y0 : ℚ) :
    ∑ b ∈ range (2 * N), (b : ℚ) * ((-1) ^ b * y0) = - N * y0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    rw [pow_succ, pow_mul]; push_cast; simp; ring

theorem toeplitz_nonsing (c R : ℚ) (N : ℕ) (hc : c ≠ 0) (hcN : c + 2 * N * R ≠ 0)
    (y : ℕ → ℚ) (hy : ∀ a, a < 2 * N → row c R (2 * N) y a = 0) :
    ∀ b, b < 2 * N → y b = 0 := by
  set Y := ∑ b ∈ range (2 * N), y b
  have hpair : ∀ a, a + 1 < 2 * N → y a + y (a + 1) = -(2 * R * Y) / c := by
    intro a ha
    have := row_diff c R (2 * N) y a ha
    rw [hy a (by omega), hy (a + 1) ha] at this
    field_simp; linarith
  have hY : Y = 0 := by
    have hs := alt_sum N _ y hpair
    have h2 : Y * (c + 2 * N * R) = 0 := by
      have h3 : Y * c = N * (-(2 * R * Y)) := by
        calc Y * c = ((N : ℚ) * (-(2 * R * Y) / c)) * c := by rw [← hs]
          _ = N * (-(2 * R * Y)) := by field_simp
      linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h hcN
  have hpair0 : ∀ a, a + 1 < 2 * N → y a + y (a + 1) = 0 := by
    intro a ha; rw [hpair a ha, hY]; simp
  have hv := alt_vals y (2 * N) hpair0
  rcases Nat.eq_zero_or_pos N with hN | hN
  · intro b hb; omega
  have hr := hy 0 (by omega)
  rw [row_split] at hr
  have e1 : ∑ b ∈ range (2 * N), (Int.sign ((b : ℤ) - (0 : ℕ)) : ℚ) * y b = Y - y 0 := by
    rw [show Y = ∑ b ∈ range (2 * N), y b from rfl]
    rw [show 2 * N = (2 * N - 1) + 1 by omega, sum_range_succ', sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, Int.sign_zero, Int.cast_zero, zero_mul, add_zero]
    have : ∀ i ∈ range (2 * N - 1), (Int.sign (((i + 1 : ℕ) : ℤ)) : ℚ) * y (i + 1) = y (i + 1) := by
      intro i _
      rw [Int.sign_eq_one_of_pos (by omega)]; simp
    rw [sum_congr rfl this]; ring
  have e2 : ∑ b ∈ range (2 * N), (b : ℚ) * y b = - N * y 0 := by
    rw [← alt_weighted N (y 0)]
    exact sum_congr rfl (fun b hb => by rw [hv b (mem_range.mp hb)])
  rw [e1, e2, hY] at hr
  have hy0 : y 0 * (c + 2 * N * R) = 0 := by push_cast at hr; linarith
  have : y 0 = 0 := by
    rcases mul_eq_zero.mp hy0 with h | h
    · exact h
    · exact absurd h hcN
  intro b hb; rw [hv b hb, this, mul_zero]


end Toeplitz

section AutoCorr


lemma sum_split (g : ℤ → ℚ) {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) :
    ∑ j ∈ Ico a c, g j = ∑ j ∈ Ico a b, g j + ∑ j ∈ Ico b c, g j := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c), Finset.Ico_union_Ico_eq_Ico h1 h2]

lemma sum_shift (g : ℤ → ℚ) (a b c : ℤ) :
    ∑ j ∈ Ico a b, g (j + c) = ∑ i ∈ Ico (a + c) (b + c), g i := by
  rw [← Finset.map_add_right_Ico, Finset.sum_map]
  rfl

/-- signed window difference -/
lemma window (g : ℤ → ℚ) (L s : ℤ) (hL : 0 ≤ L) (hs : 0 ≤ s) :
    ∑ j ∈ Ico 1 (L+1), g j - ∑ j ∈ Ico (1+s) (L+1+s), g j
      = ∑ j ∈ Ico 1 (1+s), g j - ∑ j ∈ Ico (L+1) (L+1+s), g j := by
  have e1 := sum_split g (a := 1) (b := L+1) (c := L+1+s) (by omega) (by omega)
  have e2 := sum_split g (a := 1) (b := 1+s) (c := L+1+s) (by omega) (by omega)
  linarith

variable (k N L : ℕ) (f h : ℤ → ℚ)

/-- Hypotheses of the autocorrelation lemma. -/
structure Hyp : Prop where
  per_f : ∀ j, f (j + k) = f j
  per_h : ∀ j, h (j + (k + 1)) = h j
  ff : ∀ j (t : ℤ), 1 ≤ t → t ≤ N - 1 → f j * f (j + t) = 0
  hh : ∀ j (t : ℤ), 1 ≤ t → t ≤ N - 1 → h j * h (j + t) = 0
  left : ∀ j : ℤ, -(k:ℤ) ≤ j → j ≤ 0 → f j = h j
  right : ∀ j : ℤ, (L:ℤ) + 1 ≤ j → j ≤ L + k + 1 → f j = h j

/-- D(m) -/
def D (m : ℤ) : ℚ := ∑ j ∈ Ico (1:ℤ) (L+1), (h j * f (j + m) + f j * h (j + m))

variable {k N L f h}

lemma per_f_int (H : Hyp k N L f h) (j : ℤ) (q : ℕ) : f (j + q * k) = f j := by
  induction q with
  | zero => simp
  | succ q ih =>
    have := H.per_f (j + q * k)
    rw [← ih, ← this]; congr 1; push_cast; ring

lemma D_step (H : Hyp k N L f h) (m : ℤ) (hm1 : 1 ≤ m) (hm2 : m + 1 ≤ N - 1) :
    D L f h m = D L f h (m + 1) := by
  unfold D
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- rewrite the two sums of D(m+1)
  have r1 : ∑ j ∈ Ico (1:ℤ) (L+1), h j * f (j + (m + 1))
      = ∑ j ∈ Ico (1 + (k+1:ℤ)) (L+1+(k+1)), h j * f (j + m) := by
    rw [← sum_shift (fun i => h i * f (i + m))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have a1 : h (j + ((k:ℤ)+1)) = h j := by exact_mod_cast H.per_h j
    have a2 : f (j + ((k:ℤ) + 1) + m) = f (j + (m+1)) := by
      have := H.per_f (j + (m+1)); rw [← this]; congr 1; ring
    simp only [a1, a2]
  have r2 : ∑ j ∈ Ico (1:ℤ) (L+1), f j * h (j + (m + 1))
      = ∑ j ∈ Ico (1 + (-(k:ℤ))) (L+1+(-(k:ℤ))), f j * h (j + m) := by
    rw [← sum_shift (fun i => f i * h (i + m))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have a1 : f (j + -(k:ℤ)) = f j := by
      have := H.per_f (j + -(k:ℤ)); rw [← this]; congr 1; ring
    have a2 : h (j + -(k:ℤ) + m) = h (j + (m+1)) := by
      have := H.per_h (j + -(k:ℤ) + m); rw [← this]; congr 1; push_cast; ring
    simp only [a1, a2]
  rw [r1, r2]
  have w1 := window (fun j => h j * f (j + m)) L (k+1) (by omega) (by omega)
  -- second window with negative shift: rewrite as shift by k from the other side
  have w2 := window (fun j => f j * h (j + m)) (L) (k) (by omega) (by omega)
  have w2' : ∑ j ∈ Ico (1 + (-(k:ℤ))) (L+1+(-(k:ℤ))), f j * h (j + m)
      = ∑ j ∈ Ico (1:ℤ) (L+1), f j * h (j+m) + ∑ j ∈ Ico (1 + (-(k:ℤ))) 1, f j * h (j+m)
        - ∑ j ∈ Ico (L+1+(-(k:ℤ))) (L+1), f j * h (j+m) := by
    have e1 := sum_split (fun j => f j * h (j + m)) (a := 1 + -(k:ℤ)) (b := 1) (c := L+1) (by omega) (by omega)
    have e2 := sum_split (fun j => f j * h (j + m)) (a := 1 + -(k:ℤ)) (b := L+1+(-(k:ℤ))) (c := L+1) (by omega) (by omega)
    linarith
  -- the four boundary sums vanish
  have A : ∑ j ∈ Ico (1:ℤ) (1 + (k+1)), h j * f (j + m) = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    have e1 : h j = h (j - (k+1)) := by
      have := H.per_h (j - (k+1)); rw [← this]; congr 1; ring
    have e2 : h (j - (k+1)) = f (j - (k+1)) := (H.left _ (by omega) (by omega)).symm
    have e3 : f (j - (k+1)) = f (j - 1) := by
      have := H.per_f (j - (k+1)); rw [← this]; congr 1; ring
    rw [e1, e2, e3]
    have := H.ff (j - 1) (m + 1) (by omega) hm2
    rw [show j - 1 + (m+1) = j + m by ring] at this; exact this
  have B : ∑ j ∈ Ico ((L:ℤ)+1) (L + 1 + (k+1)), h j * f (j + m) = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    rw [← H.right j (by omega) (by omega)]
    exact H.ff j m hm1 (by omega)
  have C : ∑ j ∈ Ico (1 + (-(k:ℤ))) 1, f j * h (j + m) = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    rw [H.left j (by omega) (by omega)]
    exact H.hh j m hm1 (by omega)
  have E : ∑ j ∈ Ico ((L:ℤ)+1+(-(k:ℤ))) (L+1), f j * h (j + m) = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    have e1 : f j = f (j + k) := (H.per_f j).symm
    have e2 : f (j + k) = h (j + k) := H.right _ (by omega) (by omega)
    have e3 : h (j + k) = h (j - 1) := by
      have := H.per_h (j - 1); rw [← this]; congr 1; ring
    rw [e1, e2, e3]
    have := H.hh (j - 1) (m + 1) (by omega) hm2
    rw [show j - 1 + (m+1) = j + m by ring] at this; exact this
  have hk1 : ((k:ℤ)+1) = ((k+1 : ℕ) : ℤ) := by push_cast; ring
  simp only [hk1] at A B w1 r1 ⊢
  push_cast at A B w1 ⊢
  linarith

/-- e = f - h ; its autocorrelation over the window equals -D. -/
lemma rho_eq (H : Hyp k N L f h) (m : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ N - 1) :
    ∑ j ∈ Ico (1:ℤ) (L+1), (f j - h j) * (f (j + m) - h (j + m)) = - D L f h m := by
  unfold D
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have := H.ff j m hm1 hm2; have := H.hh j m hm1 hm2
  ring_nf; ring_nf at *; linarith

theorem autocorr_const (H : Hyp k N L f h) (m : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ N - 1) :
    ∑ j ∈ Ico (1:ℤ) (L+1), (f j - h j) * (f (j + m) - h (j + m))
      = ∑ j ∈ Ico (1:ℤ) (L+1), (f j - h j) * (f (j + 1) - h (j + 1)) := by
  rw [rho_eq H m hm1 hm2, rho_eq H 1 le_rfl (by omega)]
  congr 1
  -- D m = D 1 by induction
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = 1 + t := ⟨(m - 1).toNat, by omega⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show (1:ℤ) + ((t+1 : ℕ):ℤ) = (1 + t) + 1 by push_cast; ring]
    rw [← D_step H (1 + t) (by omega) (by push_cast at hm2 ⊢; omega)]
    exact ih (by omega) (by push_cast at hm2 ⊢; omega)


end AutoCorr

/-- Φ = (1 + X + ... + X^{k-1}) (1 - X^{k+1}) -/
def Phi (k : ℕ) : ℚ[X] := (∑ i ∈ range k, X ^ i) * (1 - X ^ (k + 1))

variable (n k : ℕ)

/-- polynomial model of ker A₀ -/
def KerSet : Set ℚ[X] :=
  {v | v.natDegree ≤ n ∧ v.coeff 0 = 0 ∧
    ∃ a b : ℚ[X], a.degree < k ∧ b.degree < k ∧ Phi k * v = X * a + X ^ (n + k + 1) * b}

def Ker : Submodule ℚ ℚ[X] where
  carrier := KerSet n k
  add_mem' := by
    rintro v w ⟨hv1, hv2, a, b, ha, hb, hv⟩ ⟨hw1, hw2, a', b', ha', hb', hw⟩
    refine ⟨(natDegree_add_le _ _).trans (max_le hv1 hw1), by simp [hv2, hw2],
      a + a', b + b', (degree_add_le _ _).trans_lt (max_lt ha ha'),
      (degree_add_le _ _).trans_lt (max_lt hb hb'), ?_⟩
    rw [mul_add, hv, hw]; ring
  zero_mem' := ⟨by simp, by simp, 0, 0, by simp [WithBot.bot_lt_coe], by simp [WithBot.bot_lt_coe], by simp⟩
  smul_mem' := by
    rintro c v ⟨hv1, hv2, a, b, ha, hb, hv⟩
    refine ⟨(natDegree_smul_le _ _).trans hv1, by simp [hv2], c • a, c • b,
      (degree_smul_le _ _).trans_lt ha, (degree_smul_le _ _).trans_lt hb, ?_⟩
    rw [mul_smul_comm, hv]; simp [smul_add, mul_smul_comm]

variable {n k}

lemma natDegree_lt_of_degree_lt {p : ℚ[X]} {m : ℕ} (h : p.degree < m) (hp : p ≠ 0) :
    p.natDegree < m := by
  rwa [degree_eq_natDegree hp, Nat.cast_lt] at h

/-- If X * A = X^P * B and deg A < P - 1 then A = 0 (and hence B = 0). -/
lemma gap_zero {A B : ℚ[X]} {P : ℕ} (h : X * A = X ^ P * B) (hA : A = 0 ∨ A.natDegree + 1 < P) :
    A = 0 ∧ B = 0 := by
  rcases hA with hA | hA
  · subst hA
    refine ⟨rfl, ?_⟩
    have h' : X ^ P * B = 0 := by rw [← h]; simp
    exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ X_ne_zero)
  · by_contra hc
    have hA0 : A ≠ 0 := by
      intro h0; apply hc; refine ⟨h0, ?_⟩; subst h0
      have h' : X ^ P * B = 0 := by rw [← h]; simp
      exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ X_ne_zero)
    have hdvd : X ^ P ∣ X * A := ⟨B, h⟩
    have hne : X * A ≠ 0 := mul_ne_zero X_ne_zero hA0
    have := natDegree_le_of_dvd hdvd hne
    rw [natDegree_X_pow, natDegree_mul X_ne_zero hA0, natDegree_X] at this
    omega

/-- Padé-type uniqueness: proportionality of two kernel triples. -/
lemma pade {v w a b a' b' : ℚ[X]} (hv : v.natDegree ≤ n) (hw : w.natDegree ≤ n)
    (ha : a.degree < k) (ha' : a'.degree < k)
    (e1 : Phi k * v = X * a + X ^ (n + k + 1) * b)
    (e2 : Phi k * w = X * a' + X ^ (n + k + 1) * b') :
    v * a' = w * a ∧ w * b = v * b' := by
  have key : X * (v * a' - w * a) = X ^ (n + k + 1) * (w * b - v * b') := by
    have : v * (Phi k * w) = w * (Phi k * v) := by ring
    rw [e1, e2] at this; linear_combination this
  have hdeg : v * a' - w * a = 0 ∨ (v * a' - w * a).natDegree + 1 < n + k + 1 := by
    by_cases h0 : v * a' - w * a = 0
    · exact Or.inl h0
    right
    have h1 : (v * a').natDegree ≤ n + (k - 1) := by
      by_cases ha0 : a' = 0
      · simp [ha0]
      · exact (natDegree_mul_le).trans (by have := natDegree_lt_of_degree_lt ha' ha0; omega)
    have h2 : (w * a).natDegree ≤ n + (k - 1) := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · exact (natDegree_mul_le).trans (by have := natDegree_lt_of_degree_lt ha ha0; omega)
    have h3 := (natDegree_sub_le (v * a') (w * a)).trans (max_le h1 h2)
    have hk : 1 ≤ k := by
      by_contra hk; push Not at hk; interval_cases k
      have : a' = 0 := by
        by_contra h; have := natDegree_lt_of_degree_lt ha' h; omega
      have : a = 0 := by
        by_contra h; have := natDegree_lt_of_degree_lt ha h; omega
      subst_vars; simp at h0
    omega
  obtain ⟨h1, h2⟩ := gap_zero key hdeg
  exact ⟨by linear_combination h1, by linear_combination h2⟩


/-- degree of a product bound via another product -/
lemma deg_cancel {u r s t : ℚ[X]} (hu : u ≠ 0) (h : u * s = t * r)
    (hr : r.degree < u.degree) : s.degree < t.degree ∨ s = 0 := by
  by_cases hs : s = 0
  · exact Or.inr hs
  left
  have ht : t ≠ 0 := by rintro rfl; simp [hu, hs] at h
  have hr0 : r ≠ 0 := by rintro rfl; simp [hu, hs] at h
  have := congrArg degree h
  rw [degree_mul, degree_mul] at this
  rw [degree_eq_natDegree hu, degree_eq_natDegree hs, degree_eq_natDegree ht,
    degree_eq_natDegree hr0] at this
  rw [degree_eq_natDegree hu, degree_eq_natDegree hr0] at hr
  rw [degree_eq_natDegree hs, degree_eq_natDegree ht]
  norm_cast at this hr ⊢
  omega

lemma mem_Ker_iff {v : ℚ[X]} : v ∈ Ker n k ↔ v.natDegree ≤ n ∧ v.coeff 0 = 0 ∧
    ∃ a b : ℚ[X], a.degree < k ∧ b.degree < k ∧ Phi k * v = X * a + X ^ (n + k + 1) * b :=
  Iff.rfl

/-- minimal-degree nonzero kernel elements divide all kernel elements -/
lemma min_dvd {u : ℚ[X]} (hu : u ∈ Ker n k) (hu0 : u ≠ 0)
    (hmin : ∀ v ∈ Ker n k, v ≠ 0 → u.natDegree ≤ v.natDegree) {v : ℚ[X]} (hv : v ∈ Ker n k) :
    u ∣ v := by
  obtain ⟨hu1, hu2, α, β, hα, hβ, eu⟩ := hu
  obtain ⟨hv1, hv2, a, b, ha, hb, ev⟩ := hv
  obtain ⟨p1, p2⟩ := pade hu1 hv1 hα ha eu ev
  -- p1 : u * a = v * α ; p2 : v * β = u * b
  set q := v / u
  set r := v % u
  have hdiv : u * q + r = v := EuclideanDomain.div_add_mod v u
  have hr : r.degree < u.degree := degree_mod_lt v hu0
  by_contra hnd
  have hr0 : r ≠ 0 := by
    intro h0; apply hnd; exact ⟨q, by rw [← hdiv, h0, add_zero]⟩
  have hrK : r ∈ Ker n k := by
    refine ⟨?_, ?_, a - α * q, b - β * q, ?_, ?_, ?_⟩
    · have : r.natDegree < u.natDegree := natDegree_lt_natDegree hr0 hr
      omega
    · have : r = v - u * q := by rw [← hdiv]; ring
      rw [this, coeff_sub, mul_coeff_zero, hu2, hv2]; ring
    · have e : u * (a - α * q) = α * r := by
        have : r = v - u * q := by rw [← hdiv]; ring
        rw [this]; linear_combination p1
      rcases deg_cancel hu0 e hr with h | h
      · exact h.trans hα
      · rw [h]; simp [WithBot.bot_lt_coe]
    · have e : u * (b - β * q) = β * r := by
        have : r = v - u * q := by rw [← hdiv]; ring
        rw [this]; linear_combination -p2
      rcases deg_cancel hu0 e hr with h | h
      · exact h.trans hβ
      · rw [h]; simp [WithBot.bot_lt_coe]
    · have : r = v - u * q := by rw [← hdiv]; ring
      rw [this, mul_sub, ev, show Phi k * (u * q) = (Phi k * u) * q by ring, eu]; ring
  have := hmin r hrK hr0
  have := natDegree_lt_natDegree hr0 hr
  omega

/-- uniqueness of the low/high parts for multiples of a kernel element -/
lemma parts_mul {u c a0 b0 a b : ℚ[X]} (hu0 : u ≠ 0) (hu1 : u.natDegree ≤ n)
    (huc : (u * c).natDegree ≤ n) (ha0 : a0.degree < k) (ha : a.degree < k)
    (eu : Phi k * u = X * a0 + X ^ (n + k + 1) * b0)
    (e : Phi k * (u * c) = X * a + X ^ (n + k + 1) * b) : a = c * a0 ∧ b = c * b0 := by
  obtain ⟨p1, p2⟩ := pade hu1 huc ha0 ha eu e
  constructor
  · apply mul_left_cancel₀ hu0; linear_combination p1
  · apply mul_left_cancel₀ hu0; linear_combination -p2

theorem structure_thm (hne : ∃ v ∈ Ker n k, v ≠ 0) :
    ∃ u : ℚ[X], ∃ N : ℕ, u ∈ Ker n k ∧ u ≠ 0 ∧ 1 ≤ N ∧
      (∀ t < N, X ^ t * u ∈ Ker n k) ∧
      (∀ c : ℚ[X], u * c ∈ Ker n k → c.degree < N) ∧
      (∀ v ∈ Ker n k, ∃ c : ℚ[X], c.degree < N ∧ v = u * c) := by
  classical
  have hex : ∃ d, ∃ v ∈ Ker n k, v ≠ 0 ∧ v.natDegree = d := by
    obtain ⟨v, hv, hv0⟩ := hne; exact ⟨_, v, hv, hv0, rfl⟩
  obtain ⟨u, huK, hu0, hud⟩ := Nat.find_spec hex
  have hmin : ∀ v ∈ Ker n k, v ≠ 0 → u.natDegree ≤ v.natDegree := by
    intro v hv hv0; rw [hud]; exact Nat.find_min' hex ⟨v, hv, hv0, rfl⟩
  have hexN : ∃ t, X ^ t * u ∉ Ker n k := by
    refine ⟨n + 1, fun h => ?_⟩
    have := h.1
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hu0, natDegree_X_pow] at this
    omega
  set N := Nat.find hexN with hN
  have hlt : ∀ t < N, X ^ t * u ∈ Ker n k := by
    intro t ht; by_contra h; exact Nat.find_min hexN ht h
  have hNnot : X ^ N * u ∉ Ker n k := Nat.find_spec hexN
  have hN1 : 1 ≤ N := by
    by_contra h; push Not at h
    have : N = 0 := by omega
    rw [this, pow_zero, one_mul] at hNnot; exact hNnot huK
  obtain ⟨hu1, hu2, a0, b0, ha0, hb0, eu⟩ := huK
  have huK' : u ∈ Ker n k := ⟨hu1, hu2, a0, b0, ha0, hb0, eu⟩
  have hdeg : ∀ c : ℚ[X], u * c ∈ Ker n k → c.degree < N := by
    intro c hc
    by_cases hc0 : c = 0
    · rw [hc0]; simp [WithBot.bot_lt_coe]
    by_contra hge; push Not at hge
    rw [degree_eq_natDegree hc0] at hge; norm_cast at hge
    apply hNnot
    obtain ⟨hc1, hc2, a, b, ha, hb, ec⟩ := hc
    obtain ⟨pa, pb⟩ := parts_mul hu0 hu1 hc1 ha0 ha eu ec
    have hdc : (u * c).natDegree = u.natDegree + c.natDegree := natDegree_mul hu0 hc0
    refine ⟨?_, ?_, X ^ N * a0, X ^ N * b0, ?_, ?_, ?_⟩
    · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hu0, natDegree_X_pow]; omega
    · simp [mul_coeff_zero, hu2]
    · by_cases h0 : a0 = 0
      · simp [h0, WithBot.bot_lt_coe]
      · have hca : (c * a0).degree < k := pa ▸ ha
        rw [degree_mul, degree_X_pow, degree_eq_natDegree h0]
        rw [degree_mul, degree_eq_natDegree hc0, degree_eq_natDegree h0] at hca
        norm_cast at hca ⊢; omega
    · by_cases h0 : b0 = 0
      · simp [h0, WithBot.bot_lt_coe]
      · have hcb : (c * b0).degree < k := pb ▸ hb
        rw [degree_mul, degree_X_pow, degree_eq_natDegree h0]
        rw [degree_mul, degree_eq_natDegree hc0, degree_eq_natDegree h0] at hcb
        norm_cast at hcb ⊢; omega
    · rw [mul_left_comm, eu]; ring
  refine ⟨u, N, huK', hu0, hN1, hlt, hdeg, ?_⟩
  intro v hv
  obtain ⟨c, rfl⟩ := min_dvd huK' hu0 hmin hv
  exact ⟨c, hdeg c hv, rfl⟩


/-! ## Part 2b: products of low parts -/

def sig (m : ℕ) : ℚ[X] := ∑ i ∈ range m, X ^ i

lemma sig_succ (m : ℕ) : sig (m + 1) = X * sig m + 1 := by
  unfold sig
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

lemma one_sub_pow_eq (m : ℕ) : 1 - X ^ m = (1 - X) * sig m := by
  have := geom_sum_mul (X : ℚ[X]) m
  unfold sig; linear_combination this

lemma Phi_eq' : Phi k = sig (k + 1) * (1 - X ^ k) := by
  unfold Phi; rw [one_sub_pow_eq (k+1), one_sub_pow_eq k]; unfold sig; ring

lemma coeff_sig (m j : ℕ) : (sig m).coeff j = if j < m then 1 else 0 := by
  unfold sig; rw [finsetSum_coeff]; simp [coeff_X_pow]

lemma coeff_Phi (j : ℕ) : (Phi k).coeff j =
    (if j < k then 1 else 0) - (if k + 1 ≤ j ∧ j - (k+1) < k then 1 else 0) := by
  unfold Phi
  rw [mul_sub, mul_one, coeff_sub, ← sig, coeff_sig]
  congr 1
  rw [coeff_mul_X_pow', coeff_sig]
  split_ifs <;> simp_all

lemma Phi_coeff_zero (hk : 1 ≤ k) : (Phi k).coeff 0 = 1 := by
  rw [coeff_Phi]; simp; omega

lemma Phi_natDegree_ge (hk : 1 ≤ k) : 2 * k ≤ (Phi k).natDegree := by
  apply le_natDegree_of_ne_zero
  rw [coeff_Phi]; split_ifs <;> first | omega | norm_num

lemma Phi_ne_zero (hk : 1 ≤ k) : Phi k ≠ 0 := by
  intro h; have := Phi_coeff_zero hk; rw [h] at this; simp at this

lemma isCoprime_sig : IsCoprime (sig (k + 1)) (X ^ k - 1) := by
  have h1 : IsCoprime (sig (k + 1)) (sig k) := ⟨1, -X, by rw [sig_succ]; ring⟩
  have h2 : IsCoprime (sig (k + 1)) (X - C 1) := by
    apply IsCoprime.symm
    rw [(irreducible_X_sub_C (1:ℚ)).coprime_iff_not_dvd, dvd_iff_isRoot]
    simp [sig, IsRoot, eval_finsetSum]
    positivity
  have : X ^ k - 1 = (X - C 1) * sig k := by
    have := one_sub_pow_eq k; rw [C_1]; linear_combination -this
  rw [this]; exact h2.mul_right h1

lemma Phi_dvd {G : ℚ[X]} (h1 : (X ^ k - 1) ∣ G) (h2 : (X ^ (k + 1) - 1) ∣ G) : Phi k ∣ G := by
  obtain ⟨H, rfl⟩ := h1
  have hs : sig (k + 1) ∣ X ^ (k + 1) - 1 := ⟨X - 1, by have := one_sub_pow_eq (k+1); linear_combination -this⟩
  have : sig (k + 1) ∣ (X ^ k - 1) * H := hs.trans h2
  obtain ⟨Q, hQ⟩ := isCoprime_sig.dvd_of_dvd_mul_left this
  rw [Phi_eq', hQ]; exact ⟨-Q, by ring⟩

lemma dvd_of_Phi_dvd_k {G : ℚ[X]} (h : Phi k ∣ G) : (X ^ k - 1) ∣ G := by
  have hd : (X ^ k - 1) ∣ Phi k := ⟨-sig (k + 1), by rw [Phi_eq']; ring⟩
  exact hd.trans h

lemma dvd_of_Phi_dvd_k1 {G : ℚ[X]} (h : Phi k ∣ G) : (X ^ (k + 1) - 1) ∣ G := by
  have hd : (X ^ (k + 1) - 1) ∣ Phi k := ⟨-sig k, by unfold Phi; rw [← sig]; ring⟩
  exact hd.trans h

/-- class sums -/
def cs (M m r : ℕ) (G : ℚ[X]) : ℚ := ∑ j ∈ range M, if j % m = r then G.coeff j else 0

lemma cs_add (M m r : ℕ) (G H : ℚ[X]) : cs M m r (G + H) = cs M m r G + cs M m r H := by
  unfold cs; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

lemma cs_neg (M m r : ℕ) (G : ℚ[X]) : cs M m r (-G) = - cs M m r G := by
  unfold cs; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

lemma cs_sum (M m r : ℕ) {ι : Type*} (s : Finset ι) (G : ι → ℚ[X]) :
    cs M m r (∑ i ∈ s, G i) = ∑ i ∈ s, cs M m r (G i) := by
  unfold cs; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [finsetSum_coeff]; split_ifs <;> simp

lemma cs_mono (M m r e : ℕ) (c : ℚ) :
    cs M m r (C c * X ^ e) = if e < M ∧ e % m = r then c else 0 := by
  unfold cs
  simp only [coeff_C_mul_X_pow]
  by_cases h : e < M
  · rw [Finset.sum_eq_single e]
    · by_cases h2 : e % m = r <;> simp [h, h2]
    · intro j _ hj; simp [hj]
    · intro he; exact absurd (Finset.mem_range.mpr h) he
  · rw [if_neg (by tauto)]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have : j ≠ e := by rw [Finset.mem_range] at hj; omega
    simp [this]

lemma as_sum_k {p : ℚ[X]} (hp : p.degree < k) : p = ∑ i ∈ range k, C (p.coeff i) * X ^ i := by
  by_cases h0 : p = 0
  · subst h0; simp
  conv_lhs => rw [as_sum_range' p k (natDegree_lt_of_degree_lt hp h0)]
  simp [C_mul_X_pow_eq_monomial]

lemma cs_shift (M m r s : ℕ) {p : ℚ[X]} (hp : p.degree < k) (hM : s + k ≤ M) :
    cs M m r (X ^ s * p) = ∑ i ∈ range k, if (i + s) % m = r then p.coeff i else 0 := by
  rw [as_sum_k hp, Finset.mul_sum, cs_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [show X ^ s * (C (p.coeff i) * X ^ i) = C (p.coeff i) * X ^ (i + s) by ring, cs_mono]
  have : i + s < M := by omega
  simp [this, coeff_C_mul, coeff_X_pow, hi]

/-- at most one index in a residue class -/
lemma unique_idx {m s r : ℕ} (hkm : k ≤ m) {i j : ℕ} (hi : i < k) (hj : j < k)
    (h1 : (i + s) % m = r) (h2 : (j + s) % m = r) : i = j := by
  have : i % m = j % m := by
    have := Nat.ModEq.add_right_cancel' s (show (i + s) ≡ (j + s) [MOD m] from h1.trans h2.symm)
    exact this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

lemma sum_prod_single {m s r : ℕ} (hkm : k ≤ m) (p q : ℕ → ℚ) :
    (∑ i ∈ range k, if (i + s) % m = r then p i * q i else 0)
      = (∑ i ∈ range k, if (i + s) % m = r then p i else 0) *
        (∑ i ∈ range k, if (i + s) % m = r then q i else 0) := by
  by_cases hex : ∃ i0 ∈ range k, (i0 + s) % m = r
  · obtain ⟨i0, hi0, hr⟩ := hex
    have key : ∀ (g : ℕ → ℚ), (∑ i ∈ range k, if (i + s) % m = r then g i else 0) = g i0 := by
      intro g
      rw [Finset.sum_eq_single i0]
      · simp [hr]
      · intro b hb hne
        rw [if_neg]; intro hb'
        exact hne (unique_idx hkm (Finset.mem_range.mp hb) (Finset.mem_range.mp hi0) hb' hr)
      · intro h; exact absurd hi0 h
    rw [key (fun i => p i * q i), key p, key q]
  · push Not at hex
    have z : ∀ (g : ℕ → ℚ), (∑ i ∈ range k, if (i + s) % m = r then g i else 0) = 0 := by
      intro g; refine Finset.sum_eq_zero (fun i hi => ?_); rw [if_neg (hex i hi)]
    rw [z, z, z, mul_zero]

/-- Hadamard product truncated to degree < k -/
def had (k : ℕ) (p q : ℚ[X]) : ℚ[X] := ∑ j ∈ range k, C (p.coeff j * q.coeff j) * X ^ j

lemma coeff_had (p q : ℚ[X]) (j : ℕ) : (had k p q).coeff j =
    if j < k then p.coeff j * q.coeff j else 0 := by
  unfold had; rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp [Finset.mem_range]

lemma had_degree (p q : ℚ[X]) : (had k p q).degree < k := by
  rw [degree_lt_iff_coeff_zero]; intro j hj; rw [coeff_had]; simp; omega

lemma cs_shift_had (M m r s : ℕ) (hkm : k ≤ m) {p q : ℚ[X]} (hp : p.degree < k) (hq : q.degree < k)
    (hM : s + k ≤ M) :
    cs M m r (X ^ s * had k p q) = cs M m r (X ^ s * p) * cs M m r (X ^ s * q) := by
  rw [cs_shift M m r s (had_degree (k := k) p q) hM, cs_shift M m r s hp hM, cs_shift M m r s hq hM,
    ← sum_prod_single hkm]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [coeff_had, if_pos (Finset.mem_range.mp hi)]

lemma dvd_iff_cs {m M : ℕ} (hm : 0 < m) {G : ℚ[X]} (hG : G.natDegree < M) :
    (X ^ m - 1) ∣ G ↔ ∀ r < m, cs M m r G = 0 := by
  set R : ℚ[X] := ∑ j ∈ range M, C (G.coeff j) * X ^ (j % m) with hR
  have hGs : G = ∑ j ∈ range M, C (G.coeff j) * X ^ j := by
    conv_lhs => rw [as_sum_range' G M hG]
    simp [C_mul_X_pow_eq_monomial]
  have hdiff : (X ^ m - 1) ∣ G - R := by
    rw [hGs, hR, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun j _ => ?_)
    have hj : (X : ℚ[X]) ^ j = X ^ (j % m) * (X ^ m) ^ (j / m) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hj, show C (G.coeff j) * (X ^ (j % m) * (X ^ m) ^ (j / m)) - C (G.coeff j) * X ^ (j % m)
      = C (G.coeff j) * X ^ (j % m) * ((X ^ m) ^ (j / m) - 1) by ring]
    have hq : (X ^ m - 1 : ℚ[X]) ∣ (X ^ m) ^ (j / m) - 1 := by
      simpa using sub_dvd_pow_sub_pow (X ^ m : ℚ[X]) 1 (j / m)
    exact Dvd.dvd.mul_left hq _
  have hRc : ∀ r, R.coeff r = if r < m then cs M m r G else 0 := by
    intro r
    rw [hR, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    unfold cs
    split_ifs with hr
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : j % m = r
      · simp [h]
      · simp [h, Ne.symm h]
    · refine Finset.sum_eq_zero (fun j _ => ?_)
      have : r ≠ j % m := by have := Nat.mod_lt j hm; omega
      simp [this]
  have hRdeg : R.degree < m := by
    rw [degree_lt_iff_coeff_zero]; intro r hr; rw [hRc, if_neg (by omega)]
  constructor
  · intro h r hr
    have hRd : (X ^ m - 1) ∣ R := by
      have := (dvd_sub h hdiff); simpa using this
    have hR0 : R = 0 := by
      by_contra hne
      have := natDegree_le_of_dvd hRd hne
      rw [← C_1, natDegree_X_pow_sub_C] at this
      have := natDegree_lt_of_degree_lt hRdeg hne
      omega
    have := hRc r; rw [hR0, if_pos hr] at this; simpa using this.symm
  · intro h
    have hR0 : R = 0 := by
      ext r; rw [hRc]; split_ifs with hr
      · simp [h r hr]
      · simp
    simpa [hR0] using hdiff


lemma natDeg_shift_lt {p : ℚ[X]} (hp : p.degree < k) (hk : 1 ≤ k) (s : ℕ) :
    (X ^ s * p).natDegree < s + k := by
  by_cases h0 : p = 0
  · simp [h0]; omega
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow]
  have := natDegree_lt_of_degree_lt hp h0; omega

lemma cs_low_high {M m r P : ℕ} {a b : ℚ[X]} (hG : cs M m r (X ^ 1 * a + X ^ P * b) = 0) :
    cs M m r (X ^ 1 * a) = - cs M m r (X ^ P * b) := by
  rw [cs_add] at hG; linarith

theorem had_closure (hk : 1 ≤ k) {v v' a b a' b' : ℚ[X]} (hv : v.natDegree ≤ n)
    (ha : a.degree < k) (hb : b.degree < k) (ha' : a'.degree < k) (hb' : b'.degree < k)
    (ev : Phi k * v = X * a + X ^ (n + k + 1) * b)
    (ev' : Phi k * v' = X * a' + X ^ (n + k + 1) * b') :
    ∃ w ∈ Ker n k, Phi k * w = X * had k a a' + X ^ (n + k + 1) * (- had k b b') := by
  set M := n + 2 * k + 1
  set P := n + k + 1
  have hdegG : ∀ {p q : ℚ[X]}, p.degree < k → q.degree < k → (X ^ 1 * p + X ^ P * q).natDegree < M := by
    intro p q hp hq
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · have := natDeg_shift_lt hp hk 1; omega
    · have := natDeg_shift_lt hq hk P; omega
  have hcs : ∀ {p q : ℚ[X]}, p.degree < k → q.degree < k → Phi k ∣ X ^ 1 * p + X ^ P * q →
      ∀ m, (m = k ∨ m = k + 1) → ∀ r < m, cs M m r (X ^ 1 * p) = - cs M m r (X ^ P * q) := by
    intro p q hp hq hd m hm r hr
    apply cs_low_high
    rcases hm with rfl | rfl
    · exact (dvd_iff_cs (by omega) (hdegG hp hq)).mp (dvd_of_Phi_dvd_k hd) r hr
    · exact (dvd_iff_cs (by omega) (hdegG hp hq)).mp (dvd_of_Phi_dvd_k1 hd) r hr
  have hd1 : Phi k ∣ X ^ 1 * a + X ^ P * b := ⟨v, by rw [pow_one, ev]⟩
  have hd2 : Phi k ∣ X ^ 1 * a' + X ^ P * b' := ⟨v', by rw [pow_one, ev']⟩
  have hH1 := had_degree (k := k) a a'
  have hH2 := had_degree (k := k) b b'
  have hH2' : (- had k b b').degree < k := by rw [degree_neg]; exact hH2
  have hG'' : Phi k ∣ X ^ 1 * had k a a' + X ^ P * (- had k b b') := by
    apply Phi_dvd
    · rw [dvd_iff_cs (by omega) (hdegG hH1 hH2')]
      intro r hr
      rw [cs_add, mul_neg, cs_neg, cs_shift_had M k r 1 le_rfl ha ha' (by omega),
        cs_shift_had M k r P le_rfl hb hb' (by omega),
        hcs ha hb hd1 k (Or.inl rfl) r hr, hcs ha' hb' hd2 k (Or.inl rfl) r hr]
      ring
    · rw [dvd_iff_cs (by omega) (hdegG hH1 hH2')]
      intro r hr
      rw [cs_add, mul_neg, cs_neg, cs_shift_had M (k+1) r 1 (by omega) ha ha' (by omega),
        cs_shift_had M (k+1) r P (by omega) hb hb' (by omega),
        hcs ha hb hd1 (k+1) (Or.inr rfl) r hr, hcs ha' hb' hd2 (k+1) (Or.inr rfl) r hr]
      ring
  obtain ⟨w, hw⟩ := hG''
  refine ⟨w, ⟨?_, ?_, had k a a', - had k b b', hH1, hH2', ?_⟩, ?_⟩
  · by_cases hw0 : w = 0
    · simp [hw0]
    have h1 := hdegG hH1 hH2'
    rw [hw, natDegree_mul (Phi_ne_zero hk) hw0] at h1
    have := Phi_natDegree_ge (k := k) hk
    omega
  · have h0 := congrArg (fun p => p.coeff 0) hw
    simp only [mul_coeff_zero, Phi_coeff_zero hk, one_mul, coeff_add] at h0
    rw [← h0]
    have : (X ^ P : ℚ[X]).coeff 0 = 0 := by rw [coeff_X_pow]; simp [P]
    simp [this]
  · rw [← hw, pow_one]
  · rw [← hw, pow_one]

theorem support_disjoint (hk : 1 ≤ k) {u a0 b0 : ℚ[X]} {N : ℕ} (hu0 : u ≠ 0) (hu1 : u.natDegree ≤ n)
    (ha0 : a0.degree < k) (hb0 : b0.degree < k)
    (eu : Phi k * u = X * a0 + X ^ (n + k + 1) * b0)
    (hlt : ∀ t < N, X ^ t * u ∈ Ker n k)
    (hall : ∀ v ∈ Ker n k, ∃ c : ℚ[X], c.degree < N ∧ v = u * c)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t < N) (x : ℕ) : a0.coeff x * a0.coeff (x + t) = 0 := by
  obtain ⟨h1, h2, a1, b1, ha1, hb1, e1⟩ := hlt t ht2
  have h1' : (u * X ^ t).natDegree ≤ n := by rwa [mul_comm]
  have e1' : Phi k * (u * X ^ t) = X * a1 + X ^ (n + k + 1) * b1 := by rw [mul_comm u]; exact e1
  obtain ⟨pa1, -⟩ := parts_mul hu0 hu1 h1' ha0 ha1 eu e1'
  obtain ⟨w, hwK, ew⟩ := had_closure hk hu1 ha0 hb0 ha1 hb1 eu e1
  obtain ⟨c, hc, rfl⟩ := hall w hwK
  have hH1 := had_degree (k := k) a0 a1
  obtain ⟨pc, -⟩ := parts_mul hu0 hu1 hwK.1 ha0 hH1 eu ew
  -- pc : had k a0 a1 = c * a0
  have hcoef : ∀ j, (had k a0 a1).coeff j = if j < k then a0.coeff j * (if t ≤ j then a0.coeff (j - t) else 0) else 0 := by
    intro j; rw [coeff_had, pa1, coeff_X_pow_mul']
  have hhad0 : had k a0 a1 = 0 := by
    by_cases ha00 : a0 = 0
    · ext j; rw [hcoef]; simp [ha00]
    by_cases hc0 : c = 0
    · rw [pc, hc0, zero_mul]
    exfalso
    have hdegle : (had k a0 a1).natDegree ≤ a0.natDegree := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj; rw [hcoef]; split_ifs <;> simp [coeff_eq_zero_of_natDegree_lt hj]
    rw [pc, natDegree_mul hc0 ha00] at hdegle
    have hcd : c.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hcd] at pc
    set x0 := a0.natTrailingDegree
    have hx := congrArg (fun p => p.coeff x0) pc
    simp only [coeff_C_mul] at hx
    rw [hcoef] at hx
    have hz : (if x0 < k then a0.coeff x0 * (if t ≤ x0 then a0.coeff (x0 - t) else 0) else 0) = 0 := by
      split_ifs with h1 h2
      · rw [coeff_eq_zero_of_lt_natTrailingDegree (by omega : x0 - t < a0.natTrailingDegree)]; ring
      · ring
      · rfl
    rw [hz] at hx
    have hc00 : c.coeff 0 ≠ 0 := by
      intro h; apply hc0; rw [eq_C_of_natDegree_eq_zero hcd, h, C_0]
    have hlead : a0.coeff x0 ≠ 0 := by
      have := trailingCoeff_ne_zero.mpr ha00; exact this
    exact mul_ne_zero hc00 hlead hx.symm
  have := congrArg (fun p => p.coeff (x + t)) hhad0
  simp only [hcoef, coeff_zero] at this
  split_ifs at this with h1 h2
  · rw [show x + t - t = x by omega] at this; linarith [this, mul_comm (a0.coeff x) (a0.coeff (x+t))]
  · omega
  · have : a0.coeff (x + t) = 0 := by
      by_cases h0 : a0 = 0
      · simp [h0]
      · exact coeff_eq_zero_of_natDegree_lt (by have := natDegree_lt_of_degree_lt ha0 h0; omega)
    rw [this, mul_zero]


/-! ## Part 3: periodic representation -/

lemma geom_telescope (y : ℚ[X]) (Q : ℕ) : (1 - y) * ∑ i ∈ range Q, y ^ i = 1 - y ^ Q := by
  have := geom_sum_mul y Q; linear_combination -this

lemma coprime_Xpow_Phi (hk : 1 ≤ k) (P : ℕ) : IsCoprime ((X : ℚ[X]) ^ P) (Phi k) := by
  apply IsCoprime.pow_left
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff, Phi_coeff_zero hk]; norm_num

lemma idx_unique (k j q r i : ℕ) (hdiv : r + k * q = j) (hr : r < k) (hi : k * i ≤ j)
    (hne : i ≠ q) : k ≤ j - k * i := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.mul_le_mul_left k (show i + 1 ≤ q by omega)
    rw [Nat.mul_succ] at this; omega
  · have := Nat.mul_le_mul_left k (show q + 1 ≤ i by omega)
    rw [Nat.mul_succ] at this; omega

lemma coeff_shiftsum {m : ℕ} (a0 : ℚ[X]) (ha0 : a0.degree < m) (hm : 1 ≤ m) (Q s j : ℕ)
    (hjQ : j < m * Q + s) (hs : s ≤ j) :
    (∑ i ∈ range Q, X ^ (s + m * i) * a0).coeff j = a0.coeff ((j - s) % m) := by
  rw [finsetSum_coeff]
  set j' := j - s
  set q := j' / m
  set r := j' % m
  have hdiv : r + m * q = j' := Nat.mod_add_div j' m
  have hr : r < m := Nat.mod_lt _ (by omega)
  have hq : q < Q := by
    by_contra hc; push Not at hc
    have := Nat.mul_le_mul_left m hc; omega
  rw [Finset.sum_eq_single q]
  · rw [coeff_X_pow_mul', if_pos (by omega)]
    congr 1; omega
  · intro i _ hi
    rw [coeff_X_pow_mul']
    split_ifs with h
    · apply coeff_eq_zero_of_degree_lt
      refine lt_of_lt_of_le ha0 ?_
      norm_cast
      have := idx_unique m j' q r i hdiv hr (by omega) hi
      omega
    · rfl
  · intro h; exact absurd (Finset.mem_range.mpr hq) h

lemma coeff_F (a0 : ℚ[X]) (ha0 : a0.degree < k) (hk : 1 ≤ k) (Q j : ℕ) (hj1 : 1 ≤ j)
    (hjQ : j < k * Q + 1) :
    (∑ i ∈ range Q, X ^ (1 + k * i) * a0).coeff j = a0.coeff ((j - 1) % k) :=
  coeff_shiftsum a0 ha0 hk Q 1 j hjQ hj1

lemma coeff_H (a0 : ℚ[X]) (ha0 : a0.degree < k) (hk : 1 ≤ k) (Q j : ℕ) (hj1 : 1 ≤ j)
    (hjQ : j < (k + 1) * Q + 2) :
    (∑ i ∈ range Q, X ^ (2 + (k + 1) * i) * a0).coeff j = a0.coeff ((j + k - 1) % (k + 1)) := by
  by_cases hj2 : j = 1
  · subst hj2
    have : (1 + k - 1) % (k + 1) = k := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [this, coeff_eq_zero_of_degree_lt ha0, finsetSum_coeff]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [coeff_X_pow_mul', if_neg (by omega)]
  have ha0' : a0.degree < ((k + 1 : ℕ) : WithBot ℕ) :=
    lt_of_lt_of_le ha0 (by norm_cast; omega)
  rw [coeff_shiftsum a0 ha0' (by omega) Q 2 j hjQ (by omega)]
  congr 1
  rw [show j + k - 1 = (j - 2) + (k + 1) by omega, Nat.add_mod_right]

theorem erep (hk : 1 ≤ k) {u a0 b0 : ℚ[X]} (ha0 : a0.degree < k)
    (eu : Phi k * u = X * a0 + X ^ (n + k + 1) * b0) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ n + k) :
    u.coeff j = a0.coeff ((j - 1) % k) - a0.coeff ((j + k - 1) % (k + 1)) := by
  set P := n + k + 1
  set Q := P
  set F := ∑ i ∈ range Q, X ^ (1 + k * i) * a0
  set H := ∑ i ∈ range Q, X ^ (2 + (k + 1) * i) * a0
  have hF : (1 - X ^ k) * F = X * a0 * (1 - X ^ (k * Q)) := by
    have := geom_telescope (X ^ k : ℚ[X]) Q
    have e : F = X * a0 * ∑ i ∈ range Q, (X ^ k) ^ i := by
      simp only [F, Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← pow_mul, pow_add]; ring
    rw [e, pow_mul]; linear_combination (X * a0) * this
  have hH : (1 - X ^ (k + 1)) * H = X ^ 2 * a0 * (1 - X ^ ((k + 1) * Q)) := by
    have := geom_telescope (X ^ (k + 1) : ℚ[X]) Q
    have e : H = X ^ 2 * a0 * ∑ i ∈ range Q, (X ^ (k + 1)) ^ i := by
      simp only [H, Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← pow_mul, pow_add]; ring
    rw [e, pow_mul]; linear_combination (X ^ 2 * a0) * this
  have hPhiFH : Phi k * (F - H - u) = X ^ P * (- b0 - sig (k + 1) * a0 * X ^ (k * Q + 1 - P)
      + sig k * a0 * X ^ ((k + 1) * Q + 2 - P)) := by
    have e1 : Phi k * F = sig (k + 1) * (X * a0 * (1 - X ^ (k * Q))) := by
      rw [Phi_eq', ← hF]; ring
    have e2 : Phi k * H = sig k * (X ^ 2 * a0 * (1 - X ^ ((k + 1) * Q))) := by
      unfold Phi; rw [← sig, ← hH]; ring
    have hs : sig (k + 1) = X * sig k + 1 := sig_succ k
    have p1 : (X : ℚ[X]) ^ (k * Q) * X = X ^ P * X ^ (k * Q + 1 - P) := by
      rw [← pow_succ, ← pow_add]; congr 1; simp only [P, Q]
      have h1 : n + k + 1 ≤ k * (n + k + 1) := Nat.le_mul_of_pos_left _ hk
      omega
    have p2 : (X : ℚ[X]) ^ ((k + 1) * Q) * X ^ 2 = X ^ P * X ^ ((k + 1) * Q + 2 - P) := by
      rw [← pow_add, ← pow_add]; congr 1; simp only [P, Q]
      have h1 : n + k + 1 ≤ (k + 1) * (n + k + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [mul_sub, mul_sub, e1, e2, eu]
    linear_combination (-(sig (k+1)) * a0) * p1 + (sig k * a0) * p2 + (a0 * X) * hs
  have hdvd : X ^ P ∣ F - H - u :=
    (coprime_Xpow_Phi hk P).dvd_of_dvd_mul_left ⟨_, hPhiFH⟩
  obtain ⟨S, hS⟩ := hdvd
  have hcj : (F - H - u).coeff j = 0 := by
    rw [hS, coeff_X_pow_mul', if_neg (by omega)]
  rw [coeff_sub, coeff_sub] at hcj
  rw [coeff_F a0 ha0 hk Q j hj1 (by simp only [Q, P]; nlinarith),
    coeff_H a0 ha0 hk Q j hj1 (by simp only [Q, P]; nlinarith)] at hcj
  linarith



/-! ## Part 4: the hypotheses of the autocorrelation lemma -/

lemma emod_char (a m r q : ℤ) (h : a = r + m * q) (h0 : 0 ≤ r) (h1 : r < m) : a % m = r := by
  subst h; rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

lemma low_deg {u a0 b0 : ℚ[X]} {N : ℕ} (hN : 1 ≤ N) (hu0 : u ≠ 0) (hu1 : u.natDegree ≤ n)
    (ha0 : a0.degree < k) (eu : Phi k * u = X * a0 + X ^ (n + k + 1) * b0)
    (hlt : ∀ t < N, X ^ t * u ∈ Ker n k) (x : ℕ) (hx : k ≤ x + (N - 1)) : a0.coeff x = 0 := by
  obtain ⟨h1, h2, a1, b1, ha1, hb1, e1⟩ := hlt (N - 1) (by omega)
  have h1' : (u * X ^ (N - 1)).natDegree ≤ n := by rwa [mul_comm]
  have e1' : Phi k * (u * X ^ (N - 1)) = X * a1 + X ^ (n + k + 1) * b1 := by
    rw [mul_comm u]; exact e1
  obtain ⟨pa1, -⟩ := parts_mul hu0 hu1 h1' ha0 ha1 eu e1'
  have := coeff_eq_zero_of_degree_lt (n := x + (N - 1)) (lt_of_lt_of_le ha1 (by exact_mod_cast hx))
  rw [pa1, coeff_X_pow_mul', if_pos (by omega), show x + (N - 1) - (N - 1) = x by omega] at this
  exact this

lemma high_zero {u : ℚ[X]} {N : ℕ} (hN : 1 ≤ N) (hlt : ∀ t < N, X ^ t * u ∈ Ker n k) (j : ℕ)
    (hj : n < j + (N - 1)) : u.coeff j = 0 := by
  obtain ⟨h1, -⟩ := hlt (N - 1) (by omega)
  have := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 hj)
  rwa [coeff_X_pow_mul', if_pos (by omega), show j + (N - 1) - (N - 1) = j by omega] at this

/-- the k-periodic extension of a0 -/
def fF (a0 : ℚ[X]) (k : ℕ) (j : ℤ) : ℚ := a0.coeff ((j - 1) % (k : ℤ)).toNat
/-- the (k+1)-periodic extension of a0 -/
def hH (a0 : ℚ[X]) (k : ℕ) (j : ℤ) : ℚ := a0.coeff ((j + k - 1) % ((k : ℤ) + 1)).toNat

lemma fF_nat (a0 : ℚ[X]) (m : ℕ) (hm : 1 ≤ m) : fF a0 k m = a0.coeff ((m - 1) % k) := by
  unfold fF; congr 1
  rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by push_cast [hm]; ring]
  rw [← Int.natCast_mod, Int.toNat_natCast]

lemma hH_nat (a0 : ℚ[X]) (m : ℕ) : hH a0 k m = a0.coeff ((m + k - 1) % (k + 1)) := by
  unfold hH; congr 1
  rcases Nat.eq_zero_or_pos (m + k) with h0 | h0
  · have hm : m = 0 := by omega
    have hk : k = 0 := by omega
    subst hm hk; simp
  rw [show (m : ℤ) + k - 1 = ((m + k - 1 : ℕ) : ℤ) by push_cast [show 1 ≤ m + k by omega]; ring]
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, ← Int.natCast_mod, Int.toNat_natCast]

theorem hyp_holds (hk : 1 ≤ k) {u a0 b0 : ℚ[X]} {N : ℕ} (hN : 2 ≤ N) (hu0 : u ≠ 0)
    (hu1 : u.natDegree ≤ n) (ha0 : a0.degree < k) (hb0 : b0.degree < k)
    (eu : Phi k * u = X * a0 + X ^ (n + k + 1) * b0)
    (hlt : ∀ t < N, X ^ t * u ∈ Ker n k)
    (hall : ∀ v ∈ Ker n k, ∃ c : ℚ[X], c.degree < N ∧ v = u * c) (hNn : N ≤ n) :
    Hyp k N (n + 1 - N) (fF a0 k) (hH a0 k) := by
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  have hdeg : ∀ x, k ≤ x → a0.coeff x = 0 := fun x hx => by
    by_cases h0 : a0 = 0
    · simp [h0]
    · exact coeff_eq_zero_of_natDegree_lt (by have := natDegree_lt_of_degree_lt ha0 h0; omega)
  have hlow := low_deg (by omega) hu0 hu1 ha0 eu hlt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; unfold fF; congr 2
    rw [show j + k - 1 = (j - 1) + (k : ℤ) * 1 by ring, Int.add_mul_emod_self_left]
  · intro j; unfold hH; congr 2
    rw [show j + ((k : ℤ) + 1) + k - 1 = (j + k - 1) + ((k : ℤ) + 1) * 1 by push_cast; ring,
      Int.add_mul_emod_self_left]
  · intro j t ht1 ht2
    unfold fF
    set r := (j - 1) % (k : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hr1 : r < k := Int.emod_lt_of_pos _ hkz
    have hdiv : j - 1 = r + k * ((j - 1) / k) := by linarith [Int.mul_ediv_add_emod (j - 1) (k : ℤ)]
    obtain ⟨x, hx⟩ : ∃ x : ℕ, r = x := ⟨r.toNat, (Int.toNat_of_nonneg hr0).symm⟩
    obtain ⟨tt, htt⟩ : ∃ tt : ℕ, t = tt := ⟨t.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [hx, Int.toNat_natCast]
    by_cases hxt : x + tt < k
    · have : (j + t - 1) % (k : ℤ) = ((x + tt : ℕ) : ℤ) :=
        emod_char _ _ _ ((j - 1) / k) (by push_cast; rw [htt] at *; linarith) (by positivity)
          (by exact_mod_cast hxt)
      rw [this, Int.toNat_natCast]
      exact support_disjoint hk hu0 hu1 ha0 hb0 eu hlt hall (t := tt) (by omega) (by omega) x
    · rw [hlow x (by omega), zero_mul]
  · intro j t ht1 ht2
    unfold hH
    set r := (j + k - 1) % ((k : ℤ) + 1)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hr1 : r < k + 1 := Int.emod_lt_of_pos _ (by omega)
    have hdiv : j + k - 1 = r + (k + 1) * ((j + k - 1) / (k + 1)) := by linarith [Int.mul_ediv_add_emod (j + k - 1) ((k : ℤ) + 1)]
    obtain ⟨x, hx⟩ : ∃ x : ℕ, r = x := ⟨r.toNat, (Int.toNat_of_nonneg hr0).symm⟩
    obtain ⟨tt, htt⟩ : ∃ tt : ℕ, t = tt := ⟨t.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [hx, Int.toNat_natCast]
    by_cases hxt : x + tt < k + 1
    · have : (j + t + k - 1) % ((k : ℤ) + 1) = ((x + tt : ℕ) : ℤ) :=
        emod_char _ _ _ ((j + k - 1) / (k + 1)) (by push_cast; rw [htt] at *; linarith)
          (by positivity) (by push_cast; exact_mod_cast hxt)
      rw [this, Int.toNat_natCast]
      exact support_disjoint hk hu0 hu1 ha0 hb0 eu hlt hall (t := tt) (by omega) (by omega) x
    · rw [hlow x (by omega), zero_mul]
  · intro j hj1 hj2
    unfold fF hH
    by_cases hjk : j = -(k : ℤ)
    · subst hjk
      have e1 : (-(k : ℤ) - 1) % (k : ℤ) = ((k - 1 : ℕ) : ℤ) :=
        emod_char _ _ _ (-2) (by rw [Nat.cast_sub hk]; push_cast; ring) (by positivity) (by omega)
      have e2 : (-(k : ℤ) + k - 1) % ((k : ℤ) + 1) = ((k : ℕ) : ℤ) :=
        emod_char _ _ _ (-1) (by ring) (by positivity) (by omega)
      rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast, hdeg k le_rfl, hlow (k - 1) (by omega)]
    · obtain ⟨x, hx⟩ : ∃ x : ℕ, j + k - 1 = x := ⟨(j + k - 1).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      have e1 : (j - 1) % (k : ℤ) = (x : ℤ) :=
        emod_char _ _ _ (-1) (by linarith) (by positivity) (by omega)
      have e2 : (j + k - 1) % ((k : ℤ) + 1) = (x : ℤ) :=
        emod_char _ _ _ 0 (by rw [hx]; ring) (by positivity) (by omega)
      rw [e1, e2]
  · intro j hj1 hj2
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m := ⟨j.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hm1 : n + 1 - N + 1 ≤ m := by omega
    have hm2 : m ≤ n + k := by omega
    have he := erep hk ha0 eu m (by omega) hm2
    rw [high_zero (by omega) hlt m (by omega)] at he
    rw [fF_nat a0 m (by omega), hH_nat a0 m]
    linarith


/-! ## Part 5: autocorrelation of the generator and the Gram function -/

/-- coefficients of u as a function on ℤ -/
def E (u : ℚ[X]) (j : ℤ) : ℚ := if 1 ≤ j then u.coeff j.toNat else 0

lemma sum_window {W1 W2 : Finset ℤ} (F : ℤ → ℚ) (hF : ∀ x, F x ≠ 0 → x ∈ W1 ∧ x ∈ W2) :
    ∑ x ∈ W1, F x = ∑ x ∈ W2, F x := by
  classical
  have h1 : ∑ x ∈ W1 ∩ W2, F x = ∑ x ∈ W1, F x :=
    sum_subset inter_subset_left (fun x hx hn => by
      by_contra h; exact hn (mem_inter.mpr ⟨hx, (hF x h).2⟩))
  have h2 : ∑ x ∈ W1 ∩ W2, F x = ∑ x ∈ W2, F x :=
    sum_subset inter_subset_right (fun x hx hn => by
      by_contra h; exact hn (mem_inter.mpr ⟨(hF x h).1, hx⟩))
  rw [← h1, h2]

lemma E_supp {u : ℚ[X]} (hu : u.natDegree ≤ n) (j : ℤ) (h : E u j ≠ 0) : 1 ≤ j ∧ j ≤ n := by
  unfold E at h
  split_ifs at h with h1
  · refine ⟨h1, ?_⟩
    by_contra h2
    exact h (coeff_eq_zero_of_natDegree_lt (by omega))
  · exact absurd rfl h

/-- ρ(m) = Σ_p u_p u_{p+m} -/
def rho (n : ℕ) (u : ℚ[X]) (m : ℤ) : ℚ := ∑ p ∈ Ico (1 : ℤ) (n + 1), E u p * E u (p + m)

/-- the Gram function G(d) = Σ_{p,q} u_p u_q sgn(q - p + d) -/
def G (n : ℕ) (u : ℚ[X]) (d : ℤ) : ℚ :=
  ∑ p ∈ Ico (1 : ℤ) (n + 1), ∑ q ∈ Ico (1 : ℤ) (n + 1), E u p * E u q * (Int.sign (q - p + d) : ℚ)

lemma rho_symm {u : ℚ[X]} (hu : u.natDegree ≤ n) (m : ℤ) : rho n u (-m) = rho n u m := by
  unfold rho
  have e1 : ∑ p ∈ Ico (1 : ℤ) (n + 1), E u p * E u (p + -m)
      = ∑ q ∈ Ico (1 - m) (n + 1 - m), E u (q + m) * E u q := by
    have := sum_shift (fun i => E u i * E u (i + -m)) (1 - m) (n + 1 - m) m
    simp only [sub_add_cancel, add_neg_cancel_right] at this
    exact this.symm
  rw [e1]
  rw [show ∑ p ∈ Ico (1 : ℤ) (n + 1), E u p * E u (p + m)
      = ∑ q ∈ Ico (1 : ℤ) (n + 1), E u (q + m) * E u q from
    sum_congr rfl (fun p _ => mul_comm _ _)]
  apply sum_window
  intro x hx
  have h1 := E_supp hu _ (left_ne_zero_of_mul hx)
  have h2 := E_supp hu _ (right_ne_zero_of_mul hx)
  simp only [mem_Ico]; constructor <;> constructor <;> omega

lemma sign_succ (x : ℤ) : (Int.sign (x + 1) : ℚ) - Int.sign x =
    (if x = 0 then 1 else 0) + (if x = -1 then 1 else 0) := by
  rcases lt_trichotomy x (-1) with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega),
      if_neg (by omega), if_neg (by omega)]; simp
  · subst h; simp
  · rcases lt_trichotomy x 0 with h' | h' | h'
    · omega
    · subst h'; simp
    · rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega),
        if_neg (by omega), if_neg (by omega)]; simp

lemma G_step {u : ℚ[X]} (hu : u.natDegree ≤ n) (d : ℤ) :
    G n u (d + 1) - G n u d = rho n u (-d) + rho n u (-d - 1) := by
  unfold G rho
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun p _ => ?_)
  rw [← sum_sub_distrib]
  have : ∀ q ∈ Ico (1 : ℤ) (n + 1), E u p * E u q * (Int.sign (q - p + (d + 1)) : ℚ)
      - E u p * E u q * (Int.sign (q - p + d) : ℚ)
      = E u p * ((if q = p + -d then E u q else 0) + (if q = p + (-d - 1) then E u q else 0)) := by
    intro q _
    have := sign_succ (q - p + d)
    rw [show q - p + (d + 1) = q - p + d + 1 by ring, ← mul_sub, this]
    split_ifs with h1 h2 h2 <;> first | omega | ring
  rw [sum_congr rfl this, ← mul_sum, sum_add_distrib, sum_ite_eq', sum_ite_eq', mul_add]
  congr 1 <;> congr 1
  · split_ifs with h
    · rfl
    · by_contra hne
      exact h (by have := E_supp hu _ (Ne.symm hne); simp only [mem_Ico]; omega)
  · split_ifs with h
    · rfl
    · by_contra hne
      exact h (by have := E_supp hu _ (Ne.symm hne); simp only [mem_Ico]; omega)

lemma G_neg (u : ℚ[X]) (d : ℤ) : G n u (-d) = - G n u d := by
  unfold G
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl (fun q _ => ?_)
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun p _ => ?_)
  rw [show q - p + -d = -(p - q + d) by ring, Int.sign_neg]; push_cast; ring

lemma G_zero (u : ℚ[X]) : G n u 0 = 0 := by
  have := G_neg (n := n) u 0
  simp at this; linarith

theorem G_formula {u : ℚ[X]} (hu : u.natDegree ≤ n) {N : ℕ}
    (hconst : ∀ m : ℤ, 1 ≤ m → m ≤ N - 1 → rho n u m = rho n u 1) (d : ℤ)
    (hd : |d| ≤ N - 1) :
    G n u d = (rho n u 0 - rho n u 1) * Int.sign d + 2 * rho n u 1 * d := by
  have hpos : ∀ e : ℕ, (e : ℤ) ≤ N - 1 →
      G n u e = (rho n u 0 - rho n u 1) * Int.sign (e : ℤ) + 2 * rho n u 1 * e := by
    intro e he
    induction e with
    | zero => simp [G_zero]
    | succ e ih =>
      have hs := G_step hu (e : ℤ)
      rw [rho_symm hu, show -(e : ℤ) - 1 = -((e : ℤ) + 1) by ring, rho_symm hu] at hs
      push_cast at he ⊢
      rw [Int.sign_eq_one_of_pos (by omega)]
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; simp [G_zero] at hs ⊢; linarith
      have ih' := ih (by omega)
      rw [Int.sign_eq_one_of_pos (by omega)] at ih'
      rw [hconst e (by omega) (by omega), hconst (e + 1) (by omega) (by omega)] at hs
      push_cast at hs ih' ⊢
      linarith
  rcases le_or_gt 0 d with h | h
  · obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = e := ⟨d.toNat, (Int.toNat_of_nonneg h).symm⟩
    exact hpos e (by rw [abs_of_nonneg h] at hd; exact hd)
  · obtain ⟨e, he⟩ : ∃ e : ℕ, -d = e := ⟨(-d).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have := hpos e (by rw [abs_of_neg h] at hd; omega)
    rw [show d = -(e : ℤ) by omega, G_neg, this, Int.sign_neg]; push_cast; ring


lemma E_nat (u : ℚ[X]) (m : ℕ) (hm : 1 ≤ m) : E u m = u.coeff m := by
  unfold E; rw [if_pos (by exact_mod_cast hm), Int.toNat_natCast]

lemma E_eq_fh (hk : 1 ≤ k) {u a0 b0 : ℚ[X]} (ha0 : a0.degree < k)
    (eu : Phi k * u = X * a0 + X ^ (n + k + 1) * b0) (j : ℤ) (hj1 : 1 ≤ j) (hj2 : j ≤ n + k) :
    E u j = fF a0 k j - hH a0 k j := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m := ⟨j.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [E_nat u m (by omega), erep hk ha0 eu m (by omega) (by omega), fF_nat a0 m (by omega),
    hH_nat a0 m]

theorem rho_const (hk : 1 ≤ k) {u a0 b0 : ℚ[X]} {N : ℕ} (hN : 2 ≤ N) (hu0 : u ≠ 0)
    (hu1 : u.natDegree ≤ n) (ha0 : a0.degree < k) (hb0 : b0.degree < k)
    (eu : Phi k * u = X * a0 + X ^ (n + k + 1) * b0)
    (hlt : ∀ t < N, X ^ t * u ∈ Ker n k)
    (hall : ∀ v ∈ Ker n k, ∃ c : ℚ[X], c.degree < N ∧ v = u * c) (hNn : N ≤ n)
    (m : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ N - 1) : rho n u m = rho n u 1 := by
  have H := hyp_holds hk hN hu0 hu1 ha0 hb0 eu hlt hall hNn
  have key := autocorr_const H m hm1 hm2
  have hL : ∀ p : ℤ, E u p ≠ 0 → 1 ≤ p ∧ p ≤ (n + 1 - N : ℕ) := by
    intro p hp
    have h1 := E_supp hu1 p hp
    refine ⟨h1.1, ?_⟩
    by_contra hc
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q := ⟨p.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    apply hp
    rw [E_nat u q (by omega), high_zero (by omega) hlt q (by omega)]
  have conv : ∀ m' : ℤ, 1 ≤ m' → m' ≤ N - 1 → rho n u m'
      = ∑ j ∈ Ico (1:ℤ) ((n + 1 - N : ℕ) + 1), (fF a0 k j - hH a0 k j) *
          (fF a0 k (j + m') - hH a0 k (j + m')) := by
    intro m' h1 h2
    unfold rho
    rw [sum_window (W2 := Ico (1:ℤ) ((n + 1 - N : ℕ) + 1)) _ (fun x hx => by
      have := hL x (left_ne_zero_of_mul hx)
      simp only [mem_Ico]; push_cast at this ⊢; omega)]
    refine sum_congr rfl (fun j hj => ?_)
    simp only [mem_Ico] at hj
    push_cast at hj
    rw [E_eq_fh hk ha0 eu j (by omega) (by omega), E_eq_fh hk ha0 eu (j + m') (by omega) (by omega)]
  rw [conv m hm1 hm2, conv 1 le_rfl (by omega)]
  exact key


/-! ## Part 6: positivity of the two constants -/

lemma E_nonpos (u : ℚ[X]) (j : ℤ) (hj : j ≤ 0) : E u j = 0 := by
  unfold E; rw [if_neg (by omega)]

lemma u_eq_zero_of_E {u : ℚ[X]} (hu0 : u.coeff 0 = 0) (h : ∀ j : ℤ, E u j = 0) : u = 0 := by
  ext m
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simpa using hu0
  · have := h m; rw [E_nat u m h0] at this; simpa using this

lemma rho_shift_window {u : ℚ[X]} (hu : u.natDegree ≤ n) (m : ℤ) (A B : ℤ) (hA : A ≤ 1)
    (hB : (n : ℤ) < B) : ∑ p ∈ Ico A B, E u p * E u (p + m) = rho n u m := by
  unfold rho
  apply sum_window
  intro x hx
  have := E_supp hu _ (left_ne_zero_of_mul hx)
  simp only [mem_Ico]; omega

theorem c_pos {u : ℚ[X]} (hu : u.natDegree ≤ n) (hu0 : u.coeff 0 = 0) (hne : u ≠ 0) :
    0 < rho n u 0 - rho n u 1 := by
  have hsq : ∑ p ∈ Ico (0 : ℤ) (n + 1), (E u p - E u (p + 1)) ^ 2 = 2 * (rho n u 0 - rho n u 1) := by
    have e1 : ∑ p ∈ Ico (0 : ℤ) (n + 1), E u p * E u (p + 0) = rho n u 0 :=
      rho_shift_window hu 0 0 _ (by norm_num) (by omega)
    have e2 : ∑ p ∈ Ico (0 : ℤ) (n + 1), E u (p + 1) * E u (p + 1 + 0) = rho n u 0 := by
      have := sum_shift (fun q => E u q * E u (q + 0)) 0 (n + 1) 1
      rw [this]; exact rho_shift_window hu 0 _ _ (by norm_num) (by omega)
    have e3 : ∑ p ∈ Ico (0 : ℤ) (n + 1), E u p * E u (p + 1) = rho n u 1 :=
      rho_shift_window hu 1 0 _ (by norm_num) (by omega)
    simp only [add_zero] at e1 e2
    rw [show ∑ p ∈ Ico (0 : ℤ) (n + 1), (E u p - E u (p + 1)) ^ 2
        = ∑ p ∈ Ico (0 : ℤ) (n + 1), (E u p * E u p + E u (p + 1) * E u (p + 1)
          - 2 * (E u p * E u (p + 1))) from sum_congr rfl (fun p _ => by ring),
      sum_sub_distrib, sum_add_distrib, ← mul_sum, e1, e2, e3]
    ring
  have hnn : 0 ≤ ∑ p ∈ Ico (0 : ℤ) (n + 1), (E u p - E u (p + 1)) ^ 2 :=
    sum_nonneg (fun p _ => sq_nonneg _)
  rcases hnn.lt_or_eq with h | h
  · linarith
  exfalso
  have hz : ∀ p ∈ Ico (0 : ℤ) (n + 1), (E u p - E u (p + 1)) ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg _)).mp h.symm
  have hall : ∀ q : ℕ, E u q = 0 := by
    intro q
    induction q with
    | zero => exact E_nonpos u 0 le_rfl
    | succ q ih =>
      rcases Nat.lt_or_ge q (n + 1) with hq | hq
      · have := hz q (by simp only [mem_Ico]; omega)
        have h2 : E u q - E u (q + 1) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        push_cast; linarith
      · by_contra hc
        have := E_supp hu _ hc
        push_cast at this; omega
  apply hne
  apply u_eq_zero_of_E hu0
  intro j
  rcases le_or_gt j 0 with hj | hj
  · exact E_nonpos u j hj
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = q := ⟨j.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    exact hall q


theorem cN_pos {u : ℚ[X]} (hu : u.natDegree ≤ n) (hu0 : u.coeff 0 = 0) (hne : u ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) (hconst : ∀ m : ℤ, 1 ≤ m → m ≤ N - 1 → rho n u m = rho n u 1) :
    0 < rho n u 0 + (N - 1) * rho n u 1 := by
  set S := ∑ p ∈ Ico (0 : ℤ) (n + N), (∑ i ∈ range N, E u (p - i)) ^ 2
  have hinner : ∀ i ∈ range N, ∀ i' ∈ range N,
      ∑ p ∈ Ico (0 : ℤ) (n + N), E u (p - i) * E u (p - i')
        = if i = i' then rho n u 0 else rho n u 1 := by
    intro i hi i' hi'
    simp only [mem_range] at hi hi'
    have h1 : ∑ p ∈ Ico (0 : ℤ) (n + N), E u (p - i) * E u (p - i')
        = ∑ p ∈ Ico (0 : ℤ) (n + N), (fun q => E u q * E u (q + ((i : ℤ) - i'))) (p + -(i : ℤ)) :=
      sum_congr rfl (fun p _ => by simp only; ring_nf)
    rw [h1, sum_shift (fun q => E u q * E u (q + ((i : ℤ) - i'))) 0 (n + N) (-(i : ℤ)),
      rho_shift_window hu _ _ _ (by omega) (by omega)]
    split_ifs with h
    · subst h; simp
    · rcases lt_or_gt_of_ne h with h' | h'
      · rw [show (i : ℤ) - i' = -((i' : ℤ) - i) by ring, rho_symm hu]
        exact hconst _ (by omega) (by omega)
      · exact hconst _ (by omega) (by omega)
  have hS : S = N * (rho n u 0 + (N - 1) * rho n u 1) := by
    have : S = ∑ i ∈ range N, ∑ i' ∈ range N,
        ∑ p ∈ Ico (0 : ℤ) (n + N), E u (p - i) * E u (p - i') := by
      simp only [S, sq, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun i _ => ?_)
      rw [sum_comm]
    rw [this, sum_congr rfl (fun i hi => sum_congr rfl (fun i' hi' => hinner i hi i' hi'))]
    have : ∀ i ∈ range N, (∑ i' ∈ range N, if i = i' then rho n u 0 else rho n u 1)
        = rho n u 0 + (N - 1) * rho n u 1 := by
      intro i hi
      rw [show (∑ i' ∈ range N, if i = i' then rho n u 0 else rho n u 1)
          = ∑ i' ∈ range N, (rho n u 1 + if i = i' then rho n u 0 - rho n u 1 else 0) from
        sum_congr rfl (fun i' _ => by split_ifs <;> ring), sum_add_distrib, sum_ite_eq,
        if_pos hi]
      simp; ring
    rw [sum_congr rfl this]; simp; ring
  have hpos : 0 < S := by
    set p0 := u.natTrailingDegree
    have hp0c : u.coeff p0 ≠ 0 := trailingCoeff_ne_zero.mpr hne
    have hp01 : 1 ≤ p0 := by
      by_contra h; push Not at h
      have : p0 = 0 := by omega
      rw [this] at hp0c; exact hp0c hu0
    have hp0n : p0 ≤ n := le_trans (natTrailingDegree_le_natDegree u) hu
    have hterm : ∑ i ∈ range N, E u ((p0 : ℤ) - i) = u.coeff p0 := by
      rw [show N = (N - 1) + 1 by omega, sum_range_succ']
      have : ∀ i ∈ range (N - 1), E u ((p0 : ℤ) - ((i + 1 : ℕ) : ℤ)) = 0 := by
        intro i _
        unfold E
        split_ifs with h
        · apply coeff_eq_zero_of_lt_natTrailingDegree; omega
        · rfl
      rw [sum_congr rfl this]; simp [E_nat u p0 hp01]
    have hle := single_le_sum (f := fun p => (∑ i ∈ range N, E u (p - i)) ^ 2)
      (fun p _ => sq_nonneg _) (show (p0 : ℤ) ∈ Ico (0 : ℤ) (n + N) by simp only [mem_Ico]; omega)
    rw [hterm] at hle
    exact lt_of_lt_of_le (by positivity) hle
  rw [hS] at hpos
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  exact pos_of_mul_pos_right hpos hN'.le


/-! ## Part 7: the Gram matrix of ω on the kernel is nonsingular (N even) -/

theorem gram_nondeg {u : ℚ[X]} (hu : u.natDegree ≤ n) (hu0 : u.coeff 0 = 0) (hne : u ≠ 0)
    {M : ℕ} (hM : 1 ≤ M)
    (hconst : ∀ m : ℤ, 1 ≤ m → m ≤ (2 * M : ℕ) - 1 → rho n u m = rho n u 1)
    (y : ℕ → ℚ) (hy : ∀ a, a < 2 * M → ∑ b ∈ range (2 * M), G n u ((b : ℤ) - a) * y b = 0) :
    ∀ b, b < 2 * M → y b = 0 := by
  set c := rho n u 0 - rho n u 1
  set R := rho n u 1
  have hc := c_pos hu hu0 hne
  have hcN := cN_pos hu hu0 hne (N := 2 * M) (by omega) hconst
  apply toeplitz_nonsing c R M hc.ne' (by push_cast at hcN; intro h; linarith)
  intro a ha
  rw [← hy a ha]
  unfold row
  refine sum_congr rfl (fun b hb => ?_)
  simp only [mem_range] at hb
  rw [G_formula hu hconst _ (by rw [abs_le]; push_cast; constructor <;> omega)]
  push_cast; ring


/-! ## Part 8: the pencil lemma -/
section PencilSec
open Matrix Module


lemma sumExtend_inl {ι V : Type*} [AddCommGroup V] [Module ℚ V] {v : ι → V}
    (hs : LinearIndependent ℚ v) (i : ι) : Module.Basis.sumExtend hs (Sum.inl i) = v i := by
  simp [Module.Basis.sumExtend]; rfl

lemma mulVec_eq_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) :
    Q *ᵥ y = ∑ c, y c • (fun r => Q r c) := by
  funext r; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem adapted {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℚ) (S : Finset (Fin n)),
      S.card = finrank ℚ (LinearMap.ker (toLin' M0)) ∧ Q.det ≠ 0 ∧
      (∀ c ∈ S, ∀ r, (M0 * Q) r c = 0) ∧
      (∀ x, M0 *ᵥ x = 0 → ∃ d : Fin n → ℚ, (∀ c ∉ S, d c = 0) ∧ x = Q *ᵥ d) := by
  classical
  set K := LinearMap.ker (toLin' M0)
  set N := finrank ℚ K
  let bK := Module.finBasis ℚ K
  let v : Fin N → (Fin n → ℚ) := fun i => (bK i : Fin n → ℚ)
  have hv : LinearIndependent ℚ v := bK.linearIndependent.map' K.subtype K.ker_subtype
  let B := Module.Basis.sumExtend hv
  letI : Fintype (Fin N ⊕ Module.Basis.sumExtendIndex hv) := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card (Fin N ⊕ Module.Basis.sumExtendIndex hv) = n := by
    rw [← Module.finrank_eq_card_basis B]; simp
  let e := Fintype.equivFinOfCardEq hcard
  let Q : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun r c => B (e.symm c) r
  let emb : Fin N ↪ Fin n := ⟨fun i => e (Sum.inl i), fun a b h => by simpa using h⟩
  let S := (univ : Finset (Fin N)).map emb
  have hQcol : ∀ c, (fun r => Q r c) = B (e.symm c) := fun c => by funext r; rfl
  have hind : LinearIndependent ℚ (fun c => B (e.symm c)) :=
    B.linearIndependent.comp e.symm e.symm.injective
  have hQinj : ∀ y, Q *ᵥ y = 0 → y = 0 := by
    intro y hy
    rw [mulVec_eq_sum] at hy
    simp only [hQcol] at hy
    funext c
    exact Fintype.linearIndependent_iff.mp hind y hy c
  refine ⟨Q, S, by simp [S], ?_, ?_, ?_⟩
  · intro h
    obtain ⟨y, hy0, hy⟩ := exists_mulVec_eq_zero_iff.mpr h
    exact hy0 (hQinj y hy)
  · intro c hc r
    obtain ⟨i, -, rfl⟩ := mem_map.mp hc
    have hk : M0 *ᵥ v i = 0 := by
      have : (bK i : Fin n → ℚ) ∈ LinearMap.ker (toLin' M0) := (bK i).2
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at this; exact this
    have he : e.symm (emb i) = Sum.inl i := e.symm_apply_apply _
    have : (M0 * Q) r (emb i) = (M0 *ᵥ v i) r := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, Q, of_apply, he]
      rw [show B (Sum.inl i) = v i from sumExtend_inl hv i]
    rw [this, hk]; rfl
  · intro x hx
    let xK : K := ⟨x, by simpa [K, Matrix.toLin'_apply] using hx⟩
    let d : Fin n → ℚ := fun c => Sum.elim (fun i => bK.repr xK i) (fun _ => 0) (e.symm c)
    refine ⟨d, ?_, ?_⟩
    · intro c hc
      simp only [d]
      rcases h : e.symm c with i | t
      · exfalso; apply hc
        exact mem_map.mpr ⟨i, mem_univ _, by show e (Sum.inl i) = c; rw [← h]; simp⟩
      · rfl
    · rw [mulVec_eq_sum]
      simp only [hQcol]
      have hoff : ∀ c, c ∉ S → d c = 0 := by
        intro c hc
        simp only [d]
        rcases h : e.symm c with i | t
        · exfalso; apply hc
          exact mem_map.mpr ⟨i, mem_univ _, by show e (Sum.inl i) = c; rw [← h]; simp⟩
        · rfl
      rw [← sum_subset (subset_univ S) (fun c _ hc => by rw [hoff c hc, zero_smul]), sum_map]
      have he : ∀ i, e.symm (emb i) = Sum.inl i := fun i => e.symm_apply_apply _
      simp only [d, he, Sum.elim_inl]
      simp only [show ∀ i, B (Sum.inl i) = v i from fun i => sumExtend_inl hv i]
      have := congrArg (fun z : K => (z : Fin n → ℚ)) (bK.sum_repr xK)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm


/-- the pencil (1 + X) M0 - X U -/
def pencil {n : ℕ} (M0 U : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ[X] :=
  Matrix.of fun i j => (1 + X) * C (M0 i j) - X * C (U i j)

theorem pencil_mult {n : ℕ} (M0 U : Matrix (Fin n) (Fin n) ℚ) (hskew : M0ᵀ = -M0)
    (hnd : ∀ x, M0 *ᵥ x = 0 → (∀ y, M0 *ᵥ y = 0 → y ⬝ᵥ (U *ᵥ x) = 0) → x = 0) :
    rootMultiplicity 0 (pencil M0 U).det = finrank ℚ (LinearMap.ker (toLin' M0)) := by
  classical
  obtain ⟨Q, S, hS, hQ, hcol, hspan⟩ := adapted M0
  set N := finrank ℚ (LinearMap.ker (toLin' M0))
  have hQinj : ∀ y, Q *ᵥ y = 0 → y = 0 := fun y hy => by
    by_contra h; exact hQ (exists_mulVec_eq_zero_iff.mp ⟨y, h, hy⟩)
  let s : Fin n → ℚ := fun c => if c ∈ S then 1 else 0
  let M' : Matrix (Fin n) (Fin n) ℚ[X] := of fun r c =>
    if c ∈ S then -C ((U * Q) r c) else (1 + X) * C ((M0 * Q) r c) - X * C ((U * Q) r c)
  let D : Matrix (Fin n) (Fin n) ℚ[X] := diagonal fun c => if c ∈ S then X else 1
  have hfac : pencil M0 U * Q.map C = M' * D := by
    ext r c
    rw [mul_diagonal]
    have : (pencil M0 U * Q.map C) r c = (1 + X) * C ((M0 * Q) r c) - X * C ((U * Q) r c) := by
      simp only [Matrix.mul_apply, pencil, of_apply, map_apply, map_sum, C_mul]
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl (fun j _ => by ring)
    rw [this]
    simp only [M', of_apply]
    split_ifs with h
    · rw [hcol c h r]; simp
    · ring
  have hdet : (pencil M0 U).det * C Q.det = M'.det * X ^ N := by
    have := congrArg det hfac
    rw [det_mul, det_mul, det_diagonal, prod_ite_mem univ S, univ_inter, prod_const, hS] at this
    rw [← this, RingHom.map_det C Q]
    rfl
  let M'0 : Matrix (Fin n) (Fin n) ℚ := (M0 * Q) * diagonal (1 - s) - (U * Q) * diagonal s
  have heval : M'.map (eval 0) = M'0 := by
    ext r c
    simp only [M', M'0, map_apply, of_apply, sub_apply, mul_diagonal, s, Pi.sub_apply, Pi.one_apply]
    split_ifs with h <;> simp [h]
  have hM'0 : M'0.det ≠ 0 := by
    intro h
    obtain ⟨z, hz0, hz⟩ := exists_mulVec_eq_zero_iff.mpr h
    set zK := diagonal s *ᵥ z
    set zW := diagonal (1 - s) *ᵥ z
    have e1 : M'0 *ᵥ z = M0 *ᵥ (Q *ᵥ zW) - U *ᵥ (Q *ᵥ zK) := by
      simp only [M'0, sub_mulVec, mulVec_mulVec, zK, zW, Matrix.mul_assoc]
    have hxker : M0 *ᵥ (Q *ᵥ zK) = 0 := by
      rw [mulVec_mulVec]
      funext r
      simp only [mulVec, dotProduct, Pi.zero_apply]
      refine sum_eq_zero (fun c _ => ?_)
      simp only [zK, mulVec_diagonal, s]
      split_ifs with h
      · rw [hcol c h r, zero_mul]
      · simp
    have hrel : M0 *ᵥ (Q *ᵥ zW) = U *ᵥ (Q *ᵥ zK) := by
      rw [e1] at hz; exact sub_eq_zero.mp hz
    have hx0 : Q *ᵥ zK = 0 := by
      apply hnd _ hxker
      intro y hy
      rw [← hrel, dotProduct_mulVec]
      have : y ᵥ* M0 = 0 := by
        rw [← transpose_transpose M0, vecMul_transpose, hskew, neg_mulVec, hy, neg_zero]
      rw [this, zero_dotProduct]
    have hzK : zK = 0 := hQinj _ hx0
    have hw : M0 *ᵥ (Q *ᵥ zW) = 0 := by rw [hrel, hx0, mulVec_zero]
    obtain ⟨d, hd, hwd⟩ := hspan _ hw
    have hzW : zW = d := by
      have : Q *ᵥ (zW - d) = 0 := by rw [mulVec_sub, ← hwd, sub_self]
      exact sub_eq_zero.mp (hQinj _ this)
    apply hz0
    funext c
    have h1 := congrFun hzK c
    have h2 := congrFun hzW c
    simp only [zK, zW, mulVec_diagonal, s, Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at h1 h2
    split_ifs at h1 h2 with hc
    · simpa using h1
    · rw [hd c hc] at h2; simpa using h2
  have hP : M'.det.eval 0 ≠ 0 := by
    have := (evalRingHom (0 : ℚ)).map_det M'
    rw [coe_evalRingHom] at this
    rw [this]
    show (M'.map (eval 0)).det ≠ 0
    rw [heval]; exact hM'0
  have hPne : M'.det ≠ 0 := fun h => hP (by rw [h, eval_zero])
  have hdp : (pencil M0 U).det = C Q.det⁻¹ * (M'.det * X ^ N) := by
    rw [← hdet, ← mul_assoc, mul_comm (C Q.det⁻¹), mul_assoc, ← C_mul, inv_mul_cancel₀ hQ, C_1,
      mul_one]
  have hXN : rootMultiplicity 0 ((X : ℚ[X]) ^ N) = N := by
    simpa using rootMultiplicity_X_sub_C_pow (0 : ℚ) N
  have hne1 : M'.det * X ^ N ≠ 0 := mul_ne_zero hPne (pow_ne_zero _ X_ne_zero)
  have hne2 : C Q.det⁻¹ * (M'.det * X ^ N) ≠ 0 :=
    mul_ne_zero (by simpa using hQ) hne1
  rw [hdp, rootMultiplicity_mul hne2, rootMultiplicity_mul hne1, rootMultiplicity_C, hXN,
    rootMultiplicity_eq_zero (by simpa [IsRoot] using hP)]
  simp


theorem skew_corank_even {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℚ) (hskew : M0ᵀ = -M0) :
    Even (n - finrank ℚ (LinearMap.ker (toLin' M0))) := by
  classical
  obtain ⟨Q, S, hS, hQ, hcol, hspan⟩ := adapted M0
  have hQinj : ∀ y, Q *ᵥ y = 0 → y = 0 := fun y hy => by
    by_contra h; exact hQ (exists_mulVec_eq_zero_iff.mp ⟨y, h, hy⟩)
  have hQTinj : ∀ y, Qᵀ *ᵥ y = 0 → y = 0 := fun y hy => by
    by_contra h; exact hQ (by rw [← det_transpose]; exact exists_mulVec_eq_zero_iff.mp ⟨y, h, hy⟩)
  let T := {c : Fin n // c ∉ S}
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin n) (Fin n) ℚ, A = Qᵀ * M0 * Q := ⟨_, rfl⟩
  let Z : Matrix T T ℚ := A.submatrix Subtype.val Subtype.val
  have hAskew : Aᵀ = -A := by
    rw [hA]; simp only [transpose_mul, transpose_transpose, hskew, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
  have hZskew : Zᵀ = -Z := by
    simp only [Z, transpose_submatrix, hAskew]; rfl
  have hrow : ∀ r ∈ S, ∀ c, A r c = 0 := by
    intro r hr c
    have h1 := congrFun (congrFun hAskew c) r
    rw [transpose_apply, Matrix.neg_apply] at h1
    rw [h1]
    have : A c r = 0 := by
      rw [hA]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp [hcol r hr]
    rw [this, neg_zero]
  have hZ : Z.det ≠ 0 := by
    intro h
    obtain ⟨z, hz0, hz⟩ := exists_mulVec_eq_zero_iff.mpr h
    let zh : Fin n → ℚ := fun c => if hc : c ∈ S then 0 else z ⟨c, hc⟩
    have hAz : A *ᵥ zh = 0 := by
      funext r
      by_cases hr : r ∈ S
      · simp only [mulVec, dotProduct, hrow r hr, zero_mul, sum_const_zero, Pi.zero_apply]
      · have := congrFun hz ⟨r, hr⟩
        simp only [mulVec, dotProduct, Pi.zero_apply, Z, submatrix_apply] at this ⊢
        have hsplit := Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ S) (fun x => A r x * zh x)
        have h0 : ∑ i : {x // x ∈ S}, A r i * zh i = 0 :=
          sum_eq_zero (fun i _ => by simp [zh, i.2])
        have h2 : ∑ i : {x // x ∉ S}, A r i * zh i = ∑ i : T, A r i * z i :=
          sum_congr rfl (fun c _ => by simp [zh, c.2])
        have h0' : ∀ i : {x // (fun x => x ∈ S) x}, A r i * zh i = 0 := fun i => by simp [zh, i.2]
        simp only [h0', sum_const_zero, zero_add, h2, this] at hsplit
        exact hsplit.symm
    have h1 : M0 *ᵥ (Q *ᵥ zh) = 0 := by
      apply hQTinj
      rw [mulVec_mulVec, mulVec_mulVec, ← hA]; exact hAz
    obtain ⟨d, hd, hdq⟩ := hspan _ h1
    have : zh = d := sub_eq_zero.mp (hQinj _ (by rw [mulVec_sub, hdq, sub_self]))
    apply hz0
    funext c
    have := congrFun this c
    simp only [zh, dif_neg c.2, hd c c.2] at this
    exact this
  have hcardT : Fintype.card T = n - finrank ℚ (LinearMap.ker (toLin' M0)) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hS, Fintype.card_fin]
  have := det_neg Z
  rw [← hZskew, det_transpose, hcardT] at this
  have h1 : ((-1 : ℚ) ^ (n - finrank ℚ (LinearMap.ker (toLin' M0)))) = 1 := by
    have := mul_right_cancel₀ hZ (this.symm.trans (one_mul _).symm)
    exact this
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h1


end PencilSec


/-! ## Part 9: matrices and polynomials -/

section MatLink
open Matrix Module

/-- the vector of coefficients 1..n -/
def vec (n : ℕ) (v : ℚ[X]) : Fin n → ℚ := fun i => v.coeff (i + 1)

/-- the polynomial of a vector -/
def poly {n : ℕ} (x : Fin n → ℚ) : ℚ[X] := ∑ i : Fin n, C (x i) * X ^ ((i : ℕ) + 1)

lemma poly_coeff {n : ℕ} (x : Fin n → ℚ) (m : ℕ) :
    (poly x).coeff m = if h : 1 ≤ m ∧ m ≤ n then x ⟨m - 1, by omega⟩ else 0 := by
  unfold poly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · simp <;> omega
    · intro b _ hb; rw [if_neg]; intro hm; apply hb; ext; simp; omega
    · simp
  · refine sum_eq_zero (fun i _ => ?_)
    rw [if_neg]; omega

lemma vec_poly {n : ℕ} (x : Fin n → ℚ) : vec n (poly x) = x := by
  funext i; unfold vec; rw [poly_coeff, dif_pos (by omega)]; congr 1

lemma poly_natDegree {n : ℕ} (x : Fin n → ℚ) : (poly x).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm; rw [poly_coeff, dif_neg (by omega)]

lemma poly_coeff_zero {n : ℕ} (x : Fin n → ℚ) : (poly x).coeff 0 = 0 := by
  rw [poly_coeff, dif_neg (by omega)]

lemma poly_vec {n : ℕ} {v : ℚ[X]} (hv : v.natDegree ≤ n) (hv0 : v.coeff 0 = 0) :
    poly (vec n v) = v := by
  ext m
  rw [poly_coeff]
  split_ifs with h
  · unfold vec; congr 1; simp; omega
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; exact hv0.symm
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- the matrix A(n,k,x) of Evans, Greene and Van Veen -/
def Amat (n k : ℕ) : Matrix (Fin n) (Fin n) ℚ[X] := Matrix.of fun i j =>
  if i < j then (if (j : ℕ) - i ≤ k then 1 else -X)
  else if j < i then (if (i : ℕ) - j ≤ k then -1 else X) else 0

/-- the sign matrix U -/
def Umat (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
  if i < j then 1 else if j < i then -1 else 0

/-- A(n,k,0) -/
def A0 (n k : ℕ) : Matrix (Fin n) (Fin n) ℚ := (Amat n k).map (eval 0)

lemma A0_apply (n k : ℕ) (i j : Fin n) : A0 n k i j =
    if i < j then (if (j : ℕ) - i ≤ k then 1 else 0)
    else if j < i then (if (i : ℕ) - j ≤ k then -1 else 0) else 0 := by
  unfold A0 Amat; simp only [map_apply, of_apply]
  split_ifs <;> simp

lemma Amat_eq_pencil (n k : ℕ) : Amat n k = pencil (A0 n k) (Umat n) := by
  ext i j
  simp only [pencil, of_apply, A0_apply, Umat, Amat]
  split_ifs <;> simp <;> ring

lemma A0_skew (n k : ℕ) : (A0 n k)ᵀ = -(A0 n k) := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, A0_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg (not_lt.mpr h.le), if_pos h, if_pos h]; split_ifs <;> simp
  · simp
  · rw [if_pos h, if_neg (not_lt.mpr h.le), if_pos h]; split_ifs <;> simp

lemma A0_mulVec (x : Fin n → ℚ) (i : Fin n) :
    (A0 n k *ᵥ x) i = (Phi k * poly x).coeff ((i : ℕ) + 1 + k) := by
  unfold poly
  rw [mul_sum, finsetSum_coeff]
  simp only [mulVec, dotProduct]
  refine sum_congr rfl (fun j _ => ?_)
  rw [show Phi k * (C (x j) * X ^ ((j : ℕ) + 1)) = C (x j) * (Phi k * X ^ ((j : ℕ) + 1)) by ring,
    coeff_C_mul, coeff_mul_X_pow', A0_apply]
  simp only [Fin.lt_def]
  have hi := i.2; have hj := j.2
  rw [coeff_Phi]
  split_ifs <;> first | ring1 | (exfalso; omega) | simp


/-- a polynomial of degree < k from coefficients -/
def trunc (k : ℕ) (c : ℕ → ℚ) : ℚ[X] := ∑ j ∈ range k, C (c j) * X ^ j

lemma coeff_trunc (c : ℕ → ℚ) (j : ℕ) : (trunc k c).coeff j = if j < k then c j else 0 := by
  unfold trunc; rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp [Finset.mem_range]

lemma trunc_degree (c : ℕ → ℚ) : (trunc k c).degree < k := by
  rw [degree_lt_iff_coeff_zero]; intro j hj; rw [coeff_trunc]; simp; omega

lemma Phi_natDegree_le : (Phi k).natDegree ≤ 2 * k := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro j hj; rw [coeff_Phi]; split_ifs <;> first | omega | simp

theorem poly_mem_Ker_iff (x : Fin n → ℚ) : poly x ∈ Ker n k ↔ A0 n k *ᵥ x = 0 := by
  constructor
  · rintro ⟨-, -, a, b, ha, hb, e⟩
    funext i
    rw [A0_mulVec, e, coeff_add, show (i : ℕ) + 1 + k = ((i : ℕ) + k) + 1 by ring, coeff_X_mul,
      coeff_X_pow_mul', if_neg (by omega), coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le ha (by exact_mod_cast (show k ≤ (i : ℕ) + k by omega)))]
    simp
  · intro hx
    set P := Phi k * poly x
    have hP : ∀ m, k + 1 ≤ m → m ≤ n + k → P.coeff m = 0 := by
      intro m h1 h2
      have := congrFun hx ⟨m - k - 1, by omega⟩
      rw [A0_mulVec] at this
      simpa [show m - k - 1 + 1 + k = m by omega] using this
    have hP0 : P.coeff 0 = 0 := by
      simp only [P, mul_coeff_zero, poly_coeff_zero x, mul_zero]
    have hPdeg : P.natDegree ≤ n + 2 * k :=
      (natDegree_mul_le).trans (by have := Phi_natDegree_le (k := k); have := poly_natDegree x; omega)
    refine ⟨poly_natDegree x, poly_coeff_zero x, trunc k (fun j => P.coeff (j + 1)),
      trunc k (fun j => P.coeff (n + k + 1 + j)), trunc_degree _, trunc_degree _, ?_⟩
    ext m
    rw [coeff_add, coeff_X_pow_mul']
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [poly_coeff_zero x]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_X_mul, coeff_trunc]
    split_ifs with h1 h2 h2
    · omega
    · simp [P]
    · rw [coeff_trunc]
      split_ifs with h4
      · simp [P]; congr 1; omega
      · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < m' + 1 by omega)]; simp
    · rw [hP _ (by omega) (by omega)]; simp

lemma vec_Xpow_mul {u : ℚ[X]} (hu0 : u.coeff 0 = 0) (t : ℕ) (i : Fin n) :
    vec n (X ^ t * u) i = E u ((i : ℤ) + 1 - t) := by
  unfold vec E
  rw [coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · congr 1; omega
  · have : (i : ℕ) + 1 - t = 0 := by omega
    rw [this, hu0]
  · omega
  · rfl

lemma fin_sum_int (g : ℤ → ℚ) : ∑ i : Fin n, g (i : ℤ) = ∑ p ∈ Ico (0 : ℤ) n, g p := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g (i : ℤ)) n]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have : Ico (0 : ℤ) ((m + 1 : ℕ) : ℤ) = insert (m : ℤ) (Ico (0 : ℤ) m) := by
      ext x; simp only [mem_Ico, mem_insert]; push_cast; omega
    rw [this, sum_insert (by simp)]; ring

lemma reindex1 (H : ℤ → ℚ) (a : ℕ) (hH : ∀ p, H p ≠ 0 → 1 ≤ p ∧ p + a ≤ n) :
    ∑ i : Fin n, H ((i : ℤ) + 1 - a) = ∑ p ∈ Ico (1 : ℤ) (n + 1), H p := by
  rw [fin_sum_int (fun i => H (i + 1 - a))]
  have := sum_shift H 0 n (1 - a)
  simp only [show ∀ j : ℤ, j + (1 - (a : ℤ)) = j + 1 - a from fun j => by ring] at this
  rw [this]
  apply sum_window
  intro x hx
  have := hH x hx
  simp only [mem_Ico]; omega

lemma Umat_apply (i j : Fin n) : Umat n i j = (Int.sign ((j : ℤ) - i) : ℚ) := by
  unfold Umat; simp only [of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_pos h, Int.sign_eq_one_of_pos (by simp only [Fin.lt_def] at h; omega)]; simp
  · simp
  · rw [if_neg (not_lt.mpr h.le), if_pos h,
      Int.sign_eq_neg_one_of_neg (by simp only [Fin.lt_def] at h; omega)]; simp

theorem omega_eq_G {u : ℚ[X]} (hu0 : u.coeff 0 = 0) {N : ℕ}
    (hsupp : ∀ p, E u p ≠ 0 → 1 ≤ p ∧ p + (N - 1) ≤ n) (a b : ℕ) (ha : a < N) (hb : b < N) :
    vec n (X ^ a * u) ⬝ᵥ (Umat n *ᵥ vec n (X ^ b * u)) = G n u ((b : ℤ) - a) := by
  simp only [dotProduct, mulVec, vec_Xpow_mul hu0, Umat_apply]
  have inner : ∀ p : ℤ, ∑ j : Fin n, (Int.sign ((j : ℤ) - (p + a - 1)) : ℚ) * E u ((j : ℤ) + 1 - b)
      = ∑ q ∈ Ico (1 : ℤ) (n + 1), (Int.sign (q - p + ((b : ℤ) - a)) : ℚ) * E u q := by
    intro p
    have := reindex1 (n := n) (fun q => (Int.sign (q - p + ((b : ℤ) - a)) : ℚ) * E u q) b
      (fun q hq => by have := hsupp q (right_ne_zero_of_mul hq); omega)
    rw [← this]
    refine sum_congr rfl (fun j _ => ?_)
    congr 3; ring
  have outer := reindex1 (n := n) (fun p => E u p * ∑ q ∈ Ico (1 : ℤ) (n + 1),
      (Int.sign (q - p + ((b : ℤ) - a)) : ℚ) * E u q) a
    (fun p hp => by have := hsupp p (left_ne_zero_of_mul hp); omega)
  have lhs : ∑ i : Fin n, E u ((i : ℤ) + 1 - a) * ∑ j : Fin n, (Int.sign ((j : ℤ) - i) : ℚ) *
      E u ((j : ℤ) + 1 - b) = ∑ i : Fin n, (fun p => E u p * ∑ q ∈ Ico (1 : ℤ) (n + 1),
      (Int.sign (q - p + ((b : ℤ) - a)) : ℚ) * E u q) ((i : ℤ) + 1 - a) := by
    refine sum_congr rfl (fun i _ => ?_)
    simp only
    rw [← inner]
    congr 1
    refine sum_congr rfl (fun j _ => ?_)
    congr 3; ring
  rw [lhs, outer]
  unfold G
  refine sum_congr rfl (fun p _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun q _ => by ring)


/-- polynomial from coefficients on Fin N -/
def cpoly {N : ℕ} (c : Fin N → ℚ) : ℚ[X] := ∑ b : Fin N, C (c b) * X ^ (b : ℕ)

lemma cpoly_coeff {N : ℕ} (c : Fin N → ℚ) (m : ℕ) :
    (cpoly c).coeff m = if h : m < N then c ⟨m, h⟩ else 0 := by
  unfold cpoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro hm; apply hb; ext; simp [hm]
    · simp
  · refine sum_eq_zero (fun b _ => ?_)
    rw [if_neg]; have := b.2; omega

lemma vec_zero : vec n 0 = 0 := by funext i; simp [vec]

lemma poly_zero : poly (0 : Fin n → ℚ) = 0 := by simp [poly]

/-- columns: the shifted generators -/
def Zmat (n N : ℕ) (u : ℚ[X]) : Matrix (Fin n) (Fin N) ℚ := Matrix.of fun i b => vec n (X ^ (b : ℕ) * u) i

lemma Zmat_mulVec {N : ℕ} (u : ℚ[X]) (c : Fin N → ℚ) : Zmat n N u *ᵥ c = vec n (u * cpoly c) := by
  funext i
  simp only [mulVec, dotProduct, Zmat, of_apply, vec, cpoly, mul_sum, finsetSum_coeff]
  refine sum_congr rfl (fun b _ => ?_)
  rw [show u * (C (c b) * X ^ (b : ℕ)) = C (c b) * (X ^ (b : ℕ) * u) by ring, coeff_C_mul]; ring

lemma comb_mem {u : ℚ[X]} {N : ℕ} (hlt : ∀ t < N, X ^ t * u ∈ Ker n k) (c : Fin N → ℚ) :
    u * cpoly c ∈ Ker n k := by
  unfold cpoly; rw [mul_sum]
  apply Submodule.sum_mem; intro b _
  rw [show u * (C (c b) * X ^ (b : ℕ)) = c b • (X ^ (b : ℕ) * u) by rw [smul_eq_C_mul]; ring]
  exact Submodule.smul_mem _ _ (hlt b b.2)

theorem ker_finrank {u : ℚ[X]} {N : ℕ} (hu0 : u ≠ 0) (hlt : ∀ t < N, X ^ t * u ∈ Ker n k)
    (hall : ∀ v ∈ Ker n k, ∃ c : ℚ[X], c.degree < N ∧ v = u * c) :
    finrank ℚ (LinearMap.ker (toLin' (A0 n k))) = N := by
  let f := toLin' (Zmat n N u)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [toLin'_apply, Zmat_mulVec] at hc
    have hm := comb_mem hlt c
    have h1 : u * cpoly c = 0 := by rw [← poly_vec hm.1 hm.2.1, hc, poly_zero]
    have h2 : cpoly c = 0 := (mul_eq_zero.mp h1).resolve_left hu0
    funext b
    have := congrArg (fun p => p.coeff b) h2
    simp only [cpoly_coeff, dif_pos b.2, coeff_zero] at this
    exact this
  have hrange : LinearMap.range f = LinearMap.ker (toLin' (A0 n k)) := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker, toLin'_apply]
    constructor
    · rintro ⟨c, rfl⟩
      rw [toLin'_apply, Zmat_mulVec, ← poly_mem_Ker_iff]
      have hm := comb_mem hlt c
      rwa [poly_vec hm.1 hm.2.1]
    · intro hx
      obtain ⟨c', hc', hxc⟩ := hall _ ((poly_mem_Ker_iff x).mpr hx)
      refine ⟨fun b => c'.coeff b, ?_⟩
      have : cpoly (fun b : Fin N => c'.coeff b) = c' := by
        ext m; rw [cpoly_coeff]; split_ifs with h
        · rfl
        · exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hc' (by exact_mod_cast (not_lt.mp h)))).symm
      rw [toLin'_apply, Zmat_mulVec, this, ← hxc, vec_poly]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

end MatLink

/-! ## Part 10: the theorem -/

section Main
open Matrix Module

/-- **Theorem** (conjecture of Evans, Greene and Van Veen). For even `n` and `1 ≤ k < n`, the
order of vanishing of `det A(n,k,x)` at `x = 0` equals the nullity of `A(n,k,0)`. -/
theorem egvv_conjecture (n k : ℕ) (hn : Even n) (hk : 1 ≤ k) (hkn : k < n) :
    rootMultiplicity 0 (Amat n k).det = finrank ℚ (LinearMap.ker (toLin' (A0 n k))) := by
  rw [Amat_eq_pencil]
  apply pencil_mult _ _ (A0_skew n k)
  intro x hx hω
  by_contra hx0
  have hxK := (poly_mem_Ker_iff (n := n) (k := k) x).mpr hx
  have hpx : poly x ≠ 0 := fun h => hx0 (by rw [← vec_poly x, h, vec_zero])
  obtain ⟨u, N, huK, hu0, hN1, hlt, -, hall⟩ := structure_thm (n := n) (k := k) ⟨poly x, hxK, hpx⟩
  obtain ⟨hu1, hu00, a0, b0, ha0, hb0, eu⟩ := huK
  have hudeg : 1 ≤ u.natDegree := by
    by_contra h; push Not at h
    apply hu0
    rw [eq_C_of_natDegree_eq_zero (p := u) (by omega), hu00, C_0]
  have hNn : N ≤ n := by
    obtain ⟨h1, -⟩ := hlt (N - 1) (by omega)
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hu0, natDegree_X_pow] at h1
    omega
  have hfin := ker_finrank hu0 hlt hall
  have hev := skew_corank_even (A0 n k) (A0_skew n k)
  rw [hfin] at hev
  have hNev : Even N := by
    rcases hn with ⟨a, ha⟩; rcases hev with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  obtain ⟨M, hM⟩ := hNev
  have hN2 : 2 ≤ N := by omega
  have hconst := rho_const hk hN2 hu0 hu1 ha0 hb0 eu hlt hall hNn
  have hsupp : ∀ p, E u p ≠ 0 → 1 ≤ p ∧ p + ((N : ℤ) - 1) ≤ n := by
    intro p hp
    have h1 := E_supp hu1 p hp
    refine ⟨h1.1, ?_⟩
    by_contra hc
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q := ⟨p.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    apply hp
    rw [E_nat u q (by omega), high_zero (by omega) hlt q (by omega)]
  obtain ⟨c', hc', hxc⟩ := hall (poly x) hxK
  have hc'0 : c' ≠ 0 := by rintro rfl; apply hpx; rw [hxc, mul_zero]
  have hc'nat : c'.natDegree < N := (natDegree_lt_iff_degree_lt hc'0).mpr hc'
  have hxexp : x = ∑ b ∈ range N, c'.coeff b • vec n (X ^ b * u) := by
    rw [← vec_poly x, hxc]
    conv_lhs => rw [as_sum_range' c' N hc'nat]
    funext i
    simp only [vec, mul_sum, finsetSum_coeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl (fun b _ => ?_)
    rw [← C_mul_X_pow_eq_monomial, show u * (C (c'.coeff b) * X ^ b) = C (c'.coeff b) * (X ^ b * u)
      by ring, coeff_C_mul]
  have hy : ∀ a, a < 2 * M → ∑ b ∈ range (2 * M), G n u ((b : ℤ) - a) * c'.coeff b = 0 := by
    intro a ha
    have hya : A0 n k *ᵥ vec n (X ^ a * u) = 0 := by
      rw [← poly_mem_Ker_iff, poly_vec (hlt a (by omega)).1 (hlt a (by omega)).2.1]
      exact hlt a (by omega)
    have := hω _ hya
    rw [hxexp, mulVec_sum, dotProduct_sum] at this
    rw [← this, show 2 * M = N by omega]
    refine sum_congr rfl (fun b hb => ?_)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul,
      omega_eq_G hu00 hsupp a b (by omega) (mem_range.mp hb)]
    ring
  have hzero := gram_nondeg hu1 hu00 hu0 (M := M) (by omega)
    (fun m h1 h2 => hconst m h1 (by push_cast at h2 ⊢; omega)) (fun b => c'.coeff b) hy
  apply hc'0
  ext b
  rcases Nat.lt_or_ge b N with h | h
  · rw [hzero b (by omega), coeff_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]

end Main

end

end SkewT
