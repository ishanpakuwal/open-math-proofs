import Mathlib

/-!
# Burstein's lattice-path inequalities for pattern counts (arXiv math/0206078)

AI-assisted proof (Claude).

* `BU.word_conjecture`: inequality (2) is strict when l > 0.
* `BU.conjecture2`: M_*(m)/M^*(m) → 0.
* `BU.conjecture1`: inequality (1) is strict (first proved by Burstein–Hästö).
-/

section part_BU1

open Finset BigOperators

namespace BU

/-- Burstein's `[i,j]_m = C(i+j,i) C(2m-i-j, m-i)`. -/
def br (m i j : ℕ) : ℕ := (i + j).choose i * (2 * m - i - j).choose (m - i)

/-- Vandermonde in the form `C(p+q,p) = Σ_{k<N} C(p,k) C(q,k)` for `p < N`. -/
lemma add_choose_eq_sum (p q N : ℕ) (hp : p < N) :
    (p + q).choose p = ∑ k ∈ range N, p.choose k * q.choose k := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => p.choose a * q.choose b)]
  have h1 : ∑ k ∈ range (p + 1), p.choose k * q.choose (p - k)
      = ∑ k ∈ range (p + 1), p.choose k * q.choose k := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show p + 1 - 1 - k = p - k by omega, show p - (p - k) = k by omega,
      Nat.choose_symm (by omega)]
  rw [h1]
  obtain ⟨d, rfl⟩ : ∃ d, N = p + 1 + d := ⟨N - (p + 1), by omega⟩
  rw [Finset.sum_range_add _ (p + 1) d]
  have : ∑ x ∈ range d, p.choose (p + 1 + x) * q.choose (p + 1 + x) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [this, add_zero]

/-- Gram form of `[i,j]_m`. -/
lemma br_gram (m i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
    (br m i j : ℝ) = ∑ k ∈ range (m + 1), ∑ k' ∈ range (m + 1),
      ((i.choose k * (m - i).choose k' : ℕ) : ℝ) * ((j.choose k * (m - j).choose k' : ℕ) : ℝ) := by
  have e1 := add_choose_eq_sum i j (m + 1) (by omega)
  have e2 := add_choose_eq_sum (m - i) (m - j) (m + 1) (by omega)
  have h2 : 2 * m - i - j = (m - i) + (m - j) := by omega
  unfold br
  rw [h2, e1, e2]
  push_cast
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro k' _
  ring

/-- Row sums: `Σ_{j ≤ m} [i,j]_m = C(2m+1, m)`. -/
lemma br_row_sum (m i : ℕ) (hi : i ≤ m) :
    ∑ j ∈ range (m + 1), br m i j = (2 * m + 1).choose m := by
  -- general identity via power series
  have key : ∀ a b n : ℕ, ∑ j ∈ range (n + 1), (a + j).choose a * (b + (n - j)).choose b
      = (a + b + 1 + n).choose (a + b + 1) := by
    intro a b n
    have h := congrArg (fun f : PowerSeries ℤ => PowerSeries.coeff n f)
      (congrArg Units.val (PowerSeries.invOneSubPow_add ℤ (d := a + 1) (b + 1)))
    simp only [Units.val_mul] at h
    rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by ring,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mul,
      PowerSeries.coeff_mk] at h
    simp only [PowerSeries.coeff_mk] at h
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => ((a + x).choose a : ℤ) * ((b + y).choose b : ℤ))] at h
    exact_mod_cast h.symm
  have := key i (m - i) m
  unfold br
  rw [show i + (m - i) + 1 + m = 2 * m + 1 by omega,
    show i + (m - i) + 1 = m + 1 by omega] at this
  rw [show (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) by
    rw [Nat.choose_symm_of_eq_add]; omega, ← this]
  apply Finset.sum_congr rfl; intro j hj
  rw [Finset.mem_range] at hj
  rw [show 2 * m - i - j = (m - i) + (m - j) by omega]

/-- `Σ_i C(2i,i) C(2n-2i, n-i) = 4^n`. -/
lemma sum_central (n : ℕ) :
    ∑ i ∈ range (n + 1), i.centralBinom * (n - i).centralBinom = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    set S := fun n => ∑ i ∈ range (n + 1), i.centralBinom * (n - i).centralBinom
    have refl : ∀ n, 2 * ∑ i ∈ range (n + 1), i * (i.centralBinom * (n - i).centralBinom)
        = n * S n := by
      intro n
      have h := Finset.sum_range_reflect (fun i => i * (i.centralBinom * (n - i).centralBinom)) (n+1)
      have h2 : ∑ j ∈ range (n + 1), (n + 1 - 1 - j) * ((n + 1 - 1 - j).centralBinom *
          (n - (n + 1 - 1 - j)).centralBinom)
          = ∑ j ∈ range (n + 1), (n - j) * (j.centralBinom * (n - j).centralBinom) := by
        apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
        rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]; ring
      rw [h2] at h
      simp only [S, Finset.mul_sum]
      have h3 : ∑ i ∈ range (n + 1), 2 * (i * (i.centralBinom * (n - i).centralBinom))
          = ∑ i ∈ range (n + 1), i * (i.centralBinom * (n - i).centralBinom)
            + ∑ i ∈ range (n + 1), (n - i) * (i.centralBinom * (n - i).centralBinom) := by
        rw [h, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      rw [h3, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
      rw [← add_mul, show j + (n - j) = n by omega]
    -- Σ_{i ≤ n+1} i c_i c_{n+1-i} = 2(n+1) S n
    have hT : ∑ i ∈ range (n + 2), i * (i.centralBinom * (n + 1 - i).centralBinom)
        = 2 * (n + 1) * S n := by
      rw [Finset.sum_range_succ']
      simp only [zero_mul, add_zero]
      have : ∀ j ∈ range (n + 1), (j + 1) * ((j + 1).centralBinom * (n + 1 - (j + 1)).centralBinom)
          = 2 * (2 * j + 1) * (j.centralBinom * (n - j).centralBinom) := by
        intro j _
        rw [show n + 1 - (j + 1) = n - j by omega, ← mul_assoc, Nat.succ_mul_centralBinom_succ]
        ring
      rw [Finset.sum_congr rfl this]
      have r := refl n
      have : ∑ j ∈ range (n + 1), 2 * (2 * j + 1) * (j.centralBinom * (n - j).centralBinom)
          = 2 * (2 * ∑ j ∈ range (n + 1), j * (j.centralBinom * (n - j).centralBinom)) + 2 * S n := by
        simp only [S, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [this, r]; ring
    have r := refl (n + 1)
    rw [hT] at r
    show S (n + 1) = 4 ^ (n + 1)
    have : (n + 1) * S (n + 1) = (n + 1) * (4 * 4 ^ n) := by
      rw [← ih]; show (n+1) * S (n+1) = (n+1) * (4 * S n); linarith
    rw [pow_succ]; have := Nat.eq_of_mul_eq_mul_left (by omega) this; linarith

/-- `C(2k,k)^2 * 4k ≥ 16^k`. -/
lemma cb_sq_lower (k : ℕ) (hk : 1 ≤ k) : (16 : ℝ) ^ k ≤ 4 * k * (k.centralBinom : ℝ) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => simp [Nat.centralBinom, Nat.choose]; norm_num
  | succ k hk ih =>
    have e : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) = 2 * (2 * k + 1) * k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    push_cast
    have hpos : (0 : ℝ) < k + 1 := by positivity
    have hk0 : (0:ℝ) ≤ k := by positivity
    have hc0 : (0:ℝ) ≤ (k.centralBinom : ℝ) ^ 2 := by positivity
    have key : ((k:ℝ) + 1) * 16 ^ (k + 1) ≤ ((k:ℝ) + 1) * (4 * (k + 1) * ((k + 1).centralBinom : ℝ) ^ 2) := by
      have h1 : ((k:ℝ) + 1) * (4 * (k + 1) * ((k + 1).centralBinom : ℝ) ^ 2)
          = 4 * (((k:ℝ) + 1) * ((k + 1).centralBinom : ℝ)) ^ 2 := by ring
      rw [h1, e, pow_succ]
      have h2 : 4 * (k:ℝ) * (k + 1) ≤ (2 * k + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ 16 * (k + 1)),
        mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 16 * (k.centralBinom : ℝ) ^ 2)]
    exact le_of_mul_le_mul_left key hpos

/-- `C(2k,k)^2 * (2k+1) ≤ 16^k`. -/
lemma cb_sq_upper (k : ℕ) : (2 * k + 1) * (k.centralBinom : ℝ) ^ 2 ≤ (16 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) = 2 * (2 * k + 1) * k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    push_cast
    have hpos : (0 : ℝ) < (k + 1) ^ 2 := by positivity
    have hk0 : (0:ℝ) ≤ k := by positivity
    have hc0 : (0:ℝ) ≤ (k.centralBinom : ℝ) ^ 2 := by positivity
    have key : ((k:ℝ) + 1) ^ 2 * ((2 * (k + 1) + 1) * ((k + 1).centralBinom : ℝ) ^ 2)
        ≤ ((k:ℝ) + 1) ^ 2 * 16 ^ (k + 1) := by
      have h1 : ((k:ℝ) + 1) ^ 2 * ((2 * (k + 1) + 1) * ((k + 1).centralBinom : ℝ) ^ 2)
          = (2 * k + 3) * (((k:ℝ) + 1) * ((k + 1).centralBinom : ℝ)) ^ 2 := by ring
      rw [h1, e, pow_succ (16:ℝ) k]
      have h2 : (2 * (k:ℝ) + 3) * (2 * k + 1) ≤ 4 * (k + 1) ^ 2 := by nlinarith
      have h3 : (2 * (k:ℝ) + 3) * (2 * (2 * k + 1) * k.centralBinom) ^ 2
          = 4 * ((2 * k + 3) * (2 * k + 1)) * ((2 * k + 1) * (k.centralBinom : ℝ) ^ 2) := by ring
      rw [h3]
      have h16 : (0:ℝ) ≤ 16 ^ k := by positivity
      nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ 4 * ((2 * k + 3) * (2 * k + 1))),
        mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 4 * 16 ^ k)]
    exact le_of_mul_le_mul_left key hpos

/-- `C(2m+1, m) ≤ 2 C(2m, m)`. -/
lemma choose_odd_le (m : ℕ) : (2 * m + 1).choose m ≤ 2 * m.centralBinom := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.choose_succ_succ', Nat.centralBinom_eq_two_mul_choose]
    have h1 := Nat.choose_le_centralBinom k (k + 1)
    rw [Nat.centralBinom_eq_two_mul_choose] at h1
    omega

end BU

end part_BU1

section part_BU2

open Finset BigOperators

namespace BU

variable {ι ι' α β : Type*} [Fintype ι] [Fintype ι'] [Fintype α] [Fintype β]

lemma sos4 (x : α → ι → ℝ) (y : β → ι → ℝ) :
    ∑ i, ∑ j, (∑ a, x a i * x a j) * (∑ b, y b i * y b j)
      = ∑ a, ∑ b, (∑ i, x a i * y b i) ^ 2 := by
  have h1 : ∀ i j, (∑ a, x a i * x a j) * (∑ b, y b i * y b j)
      = ∑ a, ∑ b, x a i * y b i * (x a j * y b j) := by
    intro i j; rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
  have h2 : ∀ a b, (∑ i, x a i * y b i) ^ 2 = ∑ i, ∑ j, x a i * y b i * (x a j * y b j) := by
    intro a b; rw [sq, Finset.sum_mul_sum]
  simp only [h1, h2]
  -- Σ_i Σ_j Σ_a Σ_b = Σ_a Σ_b Σ_i Σ_j
  calc ∑ i, ∑ j, ∑ a, ∑ b, x a i * y b i * (x a j * y b j)
      = ∑ i, ∑ a, ∑ j, ∑ b, x a i * y b i * (x a j * y b j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, x a i * y b i * (x a j * y b j) := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, x a i * y b i * (x a j * y b j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, x a i * y b i * (x a j * y b j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma sos2 (x : α → ι → ℝ) :
    ∑ i, ∑ j, (∑ a, x a i * x a j) = ∑ a, (∑ i, x a i) ^ 2 := by
  have h2 : ∀ a, (∑ i, x a i) ^ 2 = ∑ i, ∑ j, x a i * x a j := by
    intro a; rw [sq, Finset.sum_mul_sum]
  simp only [h2]
  calc ∑ i, ∑ j, ∑ a, x a i * x a j = ∑ i, ∑ a, ∑ j, x a i * x a j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Mean of a vector over `ι`. -/
noncomputable def mean (u : α → ι → ℝ) (a : α) : ℝ := (∑ k, u a k) / Fintype.card ι

/-- Centred vectors. -/
noncomputable def cen (u : α → ι → ℝ) (a : α) (i : ι) : ℝ := u a i - mean u a

lemma cen_sum (u : α → ι → ℝ) (a : α) (h : 0 < Fintype.card ι) : ∑ i, cen u a i = 0 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [cen, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mean]
  field_simp; ring

lemma cen_gram (u : α → ι → ℝ) (r : ℝ) (hrow : ∀ i, ∑ j, ∑ a, u a i * u a j = r)
    (h : 0 < Fintype.card ι) (i j : ι) :
    ∑ a, cen u a i * cen u a j = (∑ a, u a i * u a j) - r / Fintype.card ι := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : N ≠ 0 := by positivity
  have e1 : ∀ i, ∑ a, u a i * mean u a = r / N := by
    intro i
    simp only [mean, Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div]
    rw [Finset.sum_comm, hrow]
  have e2 : ∑ a, mean u a * mean u a = r / N := by
    have : ∑ a, mean u a * mean u a = (∑ i, ∑ a, u a i * mean u a) / N := by
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro a _
      simp only [mean, ← Finset.sum_mul]; ring
    rw [this]; simp only [e1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    exact mul_comm _ _
  have : ∀ a, cen u a i * cen u a j = u a i * u a j - u a i * mean u a - u a j * mean u a
      + mean u a * mean u a := by intro a; simp only [cen]; ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2]
  ring

/-- The main identity (paper's inequality (2) and (1), with the gap as a sum of squares). -/
theorem main_identity (u : α → ι → ℝ) (v : β → ι' → ℝ) (r s : ℝ)
    (hu : ∀ i, ∑ j, ∑ a, u a i * u a j = r) (hv : ∀ i, ∑ j, ∑ b, v b i * v b j = s)
    (hι : 0 < Fintype.card ι) (hι' : 0 < Fintype.card ι') (τ : ι → ι') :
    ∑ i, ∑ j, (∑ a, u a i * u a j) * (∑ b, v b (τ i) * v b (τ j))
      = ∑ a, ∑ b, (∑ i, cen u a i * cen v b (τ i)) ^ 2
        + r / Fintype.card ι * ∑ b, (∑ i, cen v b (τ i)) ^ 2
        + r * s * Fintype.card ι / Fintype.card ι' := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set N' : ℝ := (Fintype.card ι' : ℝ)
  have hN : N ≠ 0 := by positivity
  have hN' : N' ≠ 0 := by positivity
  have gu : ∀ i j, ∑ a, u a i * u a j = ∑ a, cen u a i * cen u a j + r / N := by
    intro i j; rw [cen_gram u r hu hι]; ring
  have gv : ∀ i j, ∑ b, v b i * v b j = ∑ b, cen v b i * cen v b j + s / N' := by
    intro i j; rw [cen_gram v s hv hι']; ring
  simp only [gu, gv]
  have hP : ∑ i, ∑ j, ∑ a, cen u a i * cen u a j = 0 := by
    rw [sos2]; simp [cen_sum u _ hι]
  have hQ := sos2 (fun b i => cen v b (τ i))
  have hPQ := sos4 (fun a i => cen u a i) (fun b i => cen v b (τ i))
  have expand : ∀ i j, (∑ a, cen u a i * cen u a j + r / N) * (∑ b, cen v b (τ i) * cen v b (τ j) + s / N')
      = (∑ a, cen u a i * cen u a j) * (∑ b, cen v b (τ i) * cen v b (τ j))
        + (s / N') * (∑ a, cen u a i * cen u a j)
        + (r / N) * (∑ b, cen v b (τ i) * cen v b (τ j)) + (r / N) * (s / N') := by
    intro i j; ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hQ, hPQ, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [show (Fintype.card ι : ℝ) = N from rfl]
  field_simp
  ring

end BU

end part_BU2

section part_BU3

open Finset BigOperators

namespace BU

/-- Gram vectors for `[i,j]_m`. -/
noncomputable def gv (m : ℕ) (a : Fin (m + 1) × Fin (m + 1)) (i : Fin (m + 1)) : ℝ :=
  ((i : ℕ).choose a.1 * (m - i).choose a.2 : ℕ)

lemma br_eq_gram (m : ℕ) (i j : Fin (m + 1)) :
    (br m i j : ℝ) = ∑ a, gv m a i * gv m a j := by
  rw [br_gram m i j (by omega) (by omega), Fintype.sum_prod_type]
  simp only [gv]
  symm
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ y : Fin (m + 1),
    (((i:ℕ).choose k * (m - i).choose y : ℕ) : ℝ) * (((j:ℕ).choose k * (m - j).choose y : ℕ) : ℝ))]
  apply Finset.sum_congr rfl; intro k _
  rw [Fin.sum_univ_eq_sum_range (fun k' =>
    (((i:ℕ).choose k * (m - i).choose k' : ℕ) : ℝ) * (((j:ℕ).choose k * (m - j).choose k' : ℕ) : ℝ))]

lemma gv_row (m : ℕ) (i : Fin (m + 1)) :
    ∑ j, ∑ a, gv m a i * gv m a j = ((2 * m + 1).choose m : ℝ) := by
  simp only [← br_eq_gram]
  rw [Fin.sum_univ_eq_sum_range (fun j => (br m i j : ℝ))]
  exact_mod_cast br_row_sum m i (by omega)

/-- The Gram vectors separate points: `[i,j]_m` is nonsingular. -/
lemma gv_sep (m : ℕ) (z : Fin (m + 1) → ℝ) (hz : ∀ a, ∑ i, gv m a i * z i = 0) : z = 0 := by
  -- use a = (k, 0): Σ_i C(i,k) z_i = 0 for all k ≤ m
  have h0 : ∀ k : Fin (m + 1), ∑ i : Fin (m + 1), ((i : ℕ).choose k : ℝ) * z i = 0 := by
    intro k
    have := hz (k, 0)
    simpa [gv] using this
  -- downward induction
  have key : ∀ d : ℕ, ∀ k : Fin (m + 1), m - (k : ℕ) = d → z k = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k hk
      have h := h0 k
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at h
      have hrest : ∑ i ∈ univ.erase k, ((i : ℕ).choose k : ℝ) * z i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        rw [Finset.mem_erase] at hi
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi.1) with hlt | hgt
        · rw [Nat.choose_eq_zero_of_lt hlt]; simp
        · rw [ih (m - i) (by omega) i rfl, mul_zero]
      rw [hrest, zero_add, Nat.choose_self] at h
      simpa using h
  funext k; exact key _ k rfl

lemma cb_two_le (l : ℕ) (hl : 0 < l) : 2 ≤ br l 0 0 := by
  unfold br
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, zero_add]
  have := Nat.two_le_centralBinom l hl
  rw [Nat.centralBinom_eq_two_mul_choose] at this
  simpa using this

lemma br_corner (l : ℕ) : br l 0 l = 1 := by
  unfold br; simp [show 2 * l - l = l by omega]

/-- The right-hand side of Burstein's (2). -/
lemma rhs_eq (m l : ℕ) :
    ((Nat.factorial (2 * m + 1) * Nat.factorial (2 * l + 1) : ℕ) : ℝ)
        / ((Nat.factorial m : ℝ) ^ 2 * (Nat.factorial (l + 1) : ℝ) ^ 2)
      = ((2 * m + 1).choose m : ℝ) * ((2 * l + 1).choose l : ℝ)
          * ((m + 1 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ) := by
  have e1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (show l ≤ 2 * l + 1 by omega)
  rw [show 2 * m + 1 - m = m + 1 by omega, Nat.factorial_succ] at e1
  rw [show 2 * l + 1 - l = l + 1 by omega] at e2
  have e3 : Nat.factorial (l + 1) = (l + 1) * Nat.factorial l := Nat.factorial_succ l
  have hm := Nat.factorial_pos m
  have hl := Nat.factorial_pos l
  rw [← e1, ← e2, e3]
  push_cast
  field_simp

/-- **Burstein's word conjecture.** For `τ` a map of `{0..m}` onto `{0..l}` with `l > 0`,
the inequality (2) is strict. -/
theorem word_conjecture (m l : ℕ) (hl : 0 < l) (τ : Fin (m + 1) → Fin (l + 1))
    (hτ : Function.Surjective τ) :
    ((Nat.factorial (2 * m + 1) * Nat.factorial (2 * l + 1) : ℕ) : ℝ)
        / ((Nat.factorial m : ℝ) ^ 2 * (Nat.factorial (l + 1) : ℝ) ^ 2)
      < ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (br m i j : ℝ) * br l (τ i) (τ j) := by
  rw [rhs_eq]
  simp only [br_eq_gram]
  have hι : 0 < Fintype.card (Fin (m + 1)) := by simp
  have hι' : 0 < Fintype.card (Fin (l + 1)) := by simp
  rw [main_identity (gv m) (gv l) _ _ (gv_row m) (gv_row l) hι hι' τ]
  simp only [Fintype.card_fin]
  set P := ∑ a, ∑ b, (∑ i, cen (gv m) a i * cen (gv l) b (τ i)) ^ 2
  set Q := ∑ b, (∑ i, cen (gv l) b (τ i)) ^ 2
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hr : (0:ℝ) < ((2 * m + 1).choose m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    have := Nat.choose_pos (show m ≤ 2 * m + 1 by omega); positivity
  suffices h : 0 < P + ((2 * m + 1).choose m : ℝ) / ((m + 1 : ℕ) : ℝ) * Q by push_cast at h ⊢; linarith
  by_contra hcon
  push Not at hcon
  have hP0 : P = 0 := by nlinarith [mul_nonneg hr.le hQ]
  have hQ0 : Q = 0 := by
    have : ((2 * m + 1).choose m : ℝ) / ((m + 1 : ℕ) : ℝ) * Q = 0 := by nlinarith [mul_nonneg hr.le hQ]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hPi : ∀ a b, ∑ i, cen (gv m) a i * cen (gv l) b (τ i) = 0 := by
    intro a b
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hP0 a (mem_univ _)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp this b (mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have hQi : ∀ b, ∑ i, cen (gv l) b (τ i) = 0 := by
    intro b
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hQ0 b (mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- each pulled-back centred vector vanishes
  have hz : ∀ b i, cen (gv l) b (τ i) = 0 := by
    intro b
    have := gv_sep m (fun i => cen (gv l) b (τ i)) (by
      intro a
      have : ∀ i, gv m a i * cen (gv l) b (τ i)
          = cen (gv m) a i * cen (gv l) b (τ i) + mean (gv m) a * cen (gv l) b (τ i) := by
        intro i; simp only [cen]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hPi a b, hQi b, mul_zero, add_zero])
    intro i; exact congrFun this i
  have hc : ∀ b k, cen (gv l) b k = 0 := by
    intro b k; obtain ⟨i, rfl⟩ := hτ k; exact hz b i
  -- so [k,k']_l is constant, contradiction
  have hconst : ∀ k k' : Fin (l + 1), (br l k k' : ℝ) = ((2 * l + 1).choose l : ℝ) / (l + 1) := by
    intro k k'
    have := cen_gram (gv l) _ (gv_row l) hι' k k'
    simp only [hc, mul_zero, Finset.sum_const_zero, Fintype.card_fin] at this
    rw [br_eq_gram]; push_cast at this; linarith
  have h1 := hconst 0 0
  have h2 := hconst 0 (Fin.last l)
  simp only [Fin.val_zero, Fin.val_last] at h1 h2
  rw [br_corner] at h2
  have h3 : (2 : ℝ) ≤ br l 0 0 := by exact_mod_cast cb_two_le l hl
  push_cast at h2; linarith

end BU

end part_BU3

section part_BU4

open Finset BigOperators

namespace BU

/-- Burstein's `L(m,τ) - R(m,τ)` for a permutation `τ` of `{0,...,m}`. -/
noncomputable def gap (m : ℕ) (τ : Equiv.Perm (Fin (m + 1))) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (br m i j : ℝ) * br m (τ i) (τ j)
    - ((2 * m + 1).choose m : ℝ) ^ 2

/-- Centred kernel `B_ij = [i,j]_m - r/(m+1)`. -/
noncomputable def Bc (m : ℕ) (i j : Fin (m + 1)) : ℝ :=
  (br m i j : ℝ) - ((2 * m + 1).choose m : ℝ) / (m + 1)

lemma gap_eq (m : ℕ) (τ : Equiv.Perm (Fin (m + 1))) :
    gap m τ = ∑ i, ∑ j, Bc m i j * Bc m (τ i) (τ j) := by
  have hι : 0 < Fintype.card (Fin (m + 1)) := by simp
  unfold gap
  simp only [br_eq_gram]
  rw [main_identity (gv m) (gv m) _ _ (gv_row m) (gv_row m) hι hι τ]
  have hQ : ∀ b, ∑ i, cen (gv m) b (τ i) = 0 := by
    intro b
    rw [Equiv.sum_comp τ (fun k => cen (gv m) b k)]
    exact cen_sum _ _ hι
  simp only [hQ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    mul_zero, add_zero]
  rw [← sos4 (fun a i => cen (gv m) a i) (fun b i => cen (gv m) b (τ i))]
  have hB : ∀ i j, ∑ a, cen (gv m) a i * cen (gv m) a j = Bc m i j := by
    intro i j
    rw [cen_gram (gv m) _ (gv_row m) hι, Bc, br_eq_gram]
    simp
  simp only [hB]
  have hN : (Fintype.card (Fin (m + 1)) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma gap_nonneg (m : ℕ) (τ : Equiv.Perm (Fin (m + 1))) : 0 ≤ gap m τ := by
  have hι : 0 < Fintype.card (Fin (m + 1)) := by simp
  rw [gap_eq]
  have hB : ∀ i j, Bc m i j = ∑ a, cen (gv m) a i * cen (gv m) a j := by
    intro i j
    rw [cen_gram (gv m) _ (gv_row m) hι, Bc, br_eq_gram]
    simp
  simp only [hB]
  rw [sos4 (fun a i => cen (gv m) a i) (fun b i => cen (gv m) b (τ i))]
  positivity

lemma Bc_total (m : ℕ) : ∑ i, ∑ j, Bc m i j = 0 := by
  simp only [Bc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), (br m i j : ℝ) = ((2 * m + 1).choose m : ℝ) := by
    intro i
    rw [Fin.sum_univ_eq_sum_range (fun j => (br m i j : ℝ))]
    exact_mod_cast br_row_sum m i (by omega)
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- Averaging over the symmetric group. -/
lemma sum_gap (m : ℕ) (hm : 1 ≤ m) :
    ∑ τ : Equiv.Perm (Fin (m + 1)), gap m τ
      = (Fintype.card (Equiv.Perm (Fin (m + 1))) : ℝ) * (∑ i, Bc m i i) ^ 2 / m := by
  set C : ℝ := (Fintype.card (Equiv.Perm (Fin (m + 1))) : ℝ)
  set g : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j => ∑ τ : Equiv.Perm (Fin (m + 1)), Bc m (τ i) (τ j)
  set t : ℝ := ∑ i, Bc m i i
  have hsum : ∑ τ : Equiv.Perm (Fin (m + 1)), gap m τ = ∑ i, ∑ j, Bc m i j * g i j := by
    simp only [gap_eq, g, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
  have inv : ∀ (σ : Equiv.Perm (Fin (m + 1))) i j, g (σ i) (σ j) = g i j := by
    intro σ i j
    simp only [g]
    exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ => Bc m (τ i) (τ j))
  have i0 : (0 : Fin (m + 1)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hd : ∀ i, g i i = g 0 0 := by
    intro i
    have := inv (Equiv.swap 0 i) 0 0
    simp only [Equiv.swap_apply_left] at this
    exact this
  have ho : ∀ i j, i ≠ j → g i j = g 0 1 := by
    intro i j hij
    set σ1 := Equiv.swap (0 : Fin (m + 1)) i
    set σ : Equiv.Perm (Fin (m + 1)) := (Equiv.swap (σ1 1) j) * σ1
    have h0 : σ 0 = i := by
      simp only [σ, σ1, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        have : (Equiv.swap (0 : Fin (m + 1)) i) 1 = (Equiv.swap (0 : Fin (m + 1)) i) 0 := by
          rw [Equiv.swap_apply_left]; exact h.symm
        exact i0 ((Equiv.swap (0 : Fin (m + 1)) i).injective this).symm
      · exact hij
    have h1 : σ 1 = j := by
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    rw [← h0, ← h1, inv]
  -- totals
  have hdiag : (m + 1 : ℝ) * g 0 0 = C * t := by
    have : ∑ i, g i i = C * t := by
      simp only [g, t]
      rw [Finset.sum_comm]
      have : ∀ τ : Equiv.Perm (Fin (m + 1)), ∑ i, Bc m (τ i) (τ i) = ∑ i, Bc m i i :=
        fun τ => Equiv.sum_comp τ (fun k => Bc m k k)
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
    simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this; linarith
  have rowsplit : ∀ (f : Fin (m + 1) → Fin (m + 1) → ℝ) (i : Fin (m + 1)),
      ∑ j, f i j * g i j = f i i * g 0 0 + (∑ j, f i j - f i i) * g 0 1 := by
    intro f i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hd]
    have : ∑ j ∈ univ.erase i, f i j * g i j = ∑ j ∈ univ.erase i, f i j * g 0 1 := by
      apply Finset.sum_congr rfl; intro j hj
      rw [ho i j (Finset.ne_of_mem_erase hj).symm]
    rw [this, ← Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  have hoff : g 0 0 + (m : ℝ) * g 0 1 = 0 := by
    have hτ : ∀ τ : Equiv.Perm (Fin (m + 1)), ∑ i, ∑ j, Bc m (τ i) (τ j) = 0 := by
      intro τ
      rw [Equiv.sum_comp τ (fun k => ∑ j, Bc m k (τ j))]
      have : ∀ k, ∑ j, Bc m k (τ j) = ∑ j, Bc m k j := fun k => Equiv.sum_comp τ (fun l => Bc m k l)
      simp only [this]
      exact Bc_total m
    have this : ∑ i, ∑ j, (1 : ℝ) * g i j = 0 := by
      simp only [one_mul, g]
      calc ∑ i, ∑ j, ∑ τ : Equiv.Perm (Fin (m + 1)), Bc m (τ i) (τ j)
          = ∑ i, ∑ τ : Equiv.Perm (Fin (m + 1)), ∑ j, Bc m (τ i) (τ j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ τ : Equiv.Perm (Fin (m + 1)), ∑ i, ∑ j, Bc m (τ i) (τ j) := Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero (fun τ _ => hτ τ)
    have hrow : ∀ i, ∑ j, (1:ℝ) * g i j = g 0 0 + (m : ℝ) * g 0 1 := by
      intro i; rw [rowsplit (fun _ _ => (1:ℝ)) i]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [Finset.sum_congr rfl (fun i _ => hrow i)] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (m + 1 : ℝ) * (g 0 0 + m * g 0 1) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hm1
    · exact h
  rw [hsum]
  simp only [rowsplit, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Bc_total]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg1 : g 0 1 = - g 0 0 / m := by field_simp; linarith
  rw [hg1]
  have hg0 : g 0 0 = C * t / (m + 1) := by field_simp; linarith
  rw [hg0]
  field_simp
  ring

end BU

end part_BU4

section part_BU5

open Finset BigOperators Filter Topology

namespace BU

/-- `M^*(m) = max_τ (L - R)`. -/
noncomputable def Mmax (m : ℕ) : ℝ := (univ : Finset (Equiv.Perm (Fin (m + 1)))).sup' univ_nonempty (gap m)

/-- `M_*(m) = min_τ (L - R)`. -/
noncomputable def Mmin (m : ℕ) : ℝ := (univ : Finset (Equiv.Perm (Fin (m + 1)))).inf' univ_nonempty (gap m)

lemma br_diag (m k : ℕ) (hk : k ≤ m) : br m k k = k.centralBinom * (m - k).centralBinom := by
  unfold br
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    show k + k = 2 * k by ring, show 2 * m - k - k = 2 * (m - k) by omega]

lemma trace_eq (m : ℕ) : ∑ i, Bc m i i = (4 : ℝ) ^ m - ((2 * m + 1).choose m : ℝ) := by
  simp only [Bc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k => (br m k k : ℝ))]
  have : ∑ k ∈ range (m + 1), (br m k k : ℝ) = (4 : ℝ) ^ m := by
    rw [← Finset.sum_congr rfl (fun k hk => by
      rw [br_diag m k (by rw [Finset.mem_range] at hk; omega)])]
    exact_mod_cast sum_central m
  rw [this]; push_cast; field_simp

lemma trace_bounds (m : ℕ) : 0 ≤ ∑ i, Bc m i i ∧ ∑ i, Bc m i i ≤ (4 : ℝ) ^ m := by
  rw [trace_eq]
  have h := Nat.choose_middle_le_pow m
  have h' : ((2 * m + 1).choose m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast h
  constructor
  · linarith
  · have : (0:ℝ) ≤ ((2 * m + 1).choose m : ℝ) := by positivity
    linarith

lemma Mmin_le (m : ℕ) (hm : 1 ≤ m) : Mmin m ≤ (16 : ℝ) ^ m / m := by
  set t := ∑ i, Bc m i i
  have hsum := sum_gap m hm
  obtain ⟨τ, -, hτ⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (Equiv.Perm (Fin (m + 1)))))
    univ_nonempty (f := gap m) (g := fun _ => t ^ 2 / m) (by
      rw [hsum]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, t]; apply le_of_eq; ring)
  have h1 : Mmin m ≤ gap m τ := Finset.inf'_le _ (mem_univ τ)
  obtain ⟨t0, t1⟩ := trace_bounds m
  have ht2 : t ^ 2 ≤ (16 : ℝ) ^ m := by
    have : (16 : ℝ) ^ m = ((4 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]; exact pow_le_pow_left₀ t0 t1 2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  calc Mmin m ≤ gap m τ := h1
    _ ≤ t ^ 2 / m := hτ
    _ ≤ (16 : ℝ) ^ m / m := by gcongr

lemma Mmin_nonneg (m : ℕ) : 0 ≤ Mmin m := by
  unfold Mmin
  exact Finset.le_inf' _ _ (fun τ _ => gap_nonneg m τ)

lemma Mmax_ge_diag (m : ℕ) : ∑ i, Bc m i i ^ 2 ≤ Mmax m := by
  have h : gap m 1 ≤ Mmax m := Finset.le_sup' (gap m) (mem_univ (1 : Equiv.Perm (Fin (m + 1))))
  rw [gap_eq] at h
  simp only [Equiv.Perm.coe_one, id_eq] at h
  refine le_trans ?_ h
  apply Finset.sum_le_sum; intro i _
  rw [sq]
  exact Finset.single_le_sum (f := fun j => Bc m i j * Bc m i j) (fun j _ => mul_self_nonneg _)
    (mem_univ i)

set_option maxHeartbeats 1000000 in
/-- The key estimate on the diagonal. -/
lemma diag_lower (m k : ℕ) (hm : 32 ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ m - 1) :
    (16 : ℝ) ^ m / (64 * m) * (k : ℝ)⁻¹
      ≤ ((br m k k : ℝ) - ((2 * m + 1).choose m : ℝ) / (m + 1)) ^ 2 := by
  set c1 := (k.centralBinom : ℝ)
  set c2 := ((m - k).centralBinom : ℝ)
  set cm := (m.centralBinom : ℝ)
  set r := ((2 * m + 1).choose m : ℝ)
  set X := (16 : ℝ) ^ m
  have hX : 0 < X := by positivity
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hmk : (1 : ℝ) ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - k by omega)
  have hmR : (32 : ℝ) ≤ m := by exact_mod_cast hm
  have hsum : (k : ℝ) + ((m - k : ℕ) : ℝ) = m := by
    rw [← Nat.cast_add]; congr 1; omega
  have hd : (br m k k : ℝ) = c1 * c2 := by rw [br_diag m k (by omega)]; push_cast; rfl
  rw [hd]
  -- lower bound for d^2
  have l1 := cb_sq_lower k hk1
  have l2 := cb_sq_lower (m - k) (by omega)
  have hpow : (16 : ℝ) ^ k * 16 ^ (m - k) = X := by rw [← pow_add]; congr 1; omega
  have hd2 : X ≤ 16 * k * ((m - k : ℕ) : ℝ) * (c1 * c2) ^ 2 := by
    rw [← hpow]
    have := mul_le_mul l1 l2 (by positivity) (by positivity)
    nlinarith [this]
  -- upper bound for r
  have hr1 : r ≤ 2 * cm := by simp only [r, cm]; exact_mod_cast choose_odd_le m
  have hr0 : 0 ≤ r := by positivity
  have hcm := cb_sq_upper m
  have hcm0 : 0 ≤ cm := by positivity
  have hr2 : (2 * m + 1) * r ^ 2 ≤ 4 * X := by
    have : r ^ 2 ≤ 4 * cm ^ 2 := by nlinarith
    nlinarith
  -- k (m - k) ≤ m^2 / 4
  have hkm : 4 * ((k : ℝ) * ((m - k : ℕ) : ℝ)) ≤ (m : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) - ((m - k : ℕ) : ℝ))]
  set d := c1 * c2
  have hd0 : 0 ≤ d := by positivity
  set a := r / (m + 1)
  have ha0 : 0 ≤ a := by positivity
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have ha : a * (m + 1) = r := by simp only [a]; field_simp
  -- 4 a^2 ≤ d^2
  have h4 : 4 * a ^ 2 ≤ d ^ 2 := by
    have e1 : 4 * (m : ℝ) ^ 2 * d ^ 2 ≥ X := by nlinarith
    have e2 : (2 * m + 1) * (m + 1) ^ 2 * a ^ 2 ≤ 4 * X := by
      have : (m + 1) ^ 2 * a ^ 2 = r ^ 2 := by rw [← ha]; ring
      nlinarith
    have e3 : 64 * (m : ℝ) ^ 2 ≤ (2 * m + 1) * (m + 1) ^ 2 := by nlinarith
    have hP : (0:ℝ) < (2 * m + 1) * (m + 1) ^ 2 := by positivity
    have e4 : 4 * a ^ 2 * ((2 * m + 1) * (m + 1) ^ 2) ≤ d ^ 2 * ((2 * m + 1) * (m + 1) ^ 2) := by
      have f1 : 4 * a ^ 2 * ((2 * m + 1) * (m + 1) ^ 2) ≤ 16 * X := by linarith
      have f2 : 16 * X ≤ 64 * (m : ℝ) ^ 2 * d ^ 2 := by linarith
      have f3 : 64 * (m : ℝ) ^ 2 * d ^ 2 ≤ d ^ 2 * ((2 * m + 1) * (m + 1) ^ 2) := by
        rw [mul_comm (d ^ 2)]; exact mul_le_mul_of_nonneg_right e3 (sq_nonneg d)
      linarith
    exact le_of_mul_le_mul_right e4 hP
  have h2a : 2 * a ≤ d := by nlinarith
  have hB : d / 2 ≤ d - a := by linarith
  have hB2 : d ^ 2 / 4 ≤ (d - a) ^ 2 := by nlinarith
  -- conclude
  have hmpos : (0:ℝ) < m := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : X * (k : ℝ)⁻¹ * k = X := by field_simp
  have hmk' : ((m - k : ℕ) : ℝ) ≤ m := by linarith
  have key : X ≤ 64 * m * k * (d - a) ^ 2 := by
    have : 16 * k * ((m - k : ℕ) : ℝ) * d ^ 2 ≤ 16 * k * m * d ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg d)
      apply mul_le_mul_of_nonneg_left hmk' (by positivity)
    have h5 : 16 * k * m * d ^ 2 ≤ 16 * k * m * (4 * (d - a) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  calc X * (k : ℝ)⁻¹ ≤ 64 * m * k * (d - a) ^ 2 * (k : ℝ)⁻¹ := by gcongr
    _ = (d - a) ^ 2 * (64 * m) := by field_simp

lemma Mmax_lower (m : ℕ) (hm : 32 ≤ m) :
    (16 : ℝ) ^ m / (64 * m) * Real.log m ≤ Mmax m := by
  refine le_trans ?_ (Mmax_ge_diag m)
  rw [show ∑ i, Bc m i i ^ 2 = ∑ k ∈ range (m + 1),
      ((br m k k : ℝ) - ((2 * m + 1).choose m : ℝ) / (m + 1)) ^ 2 from
    Fin.sum_univ_eq_sum_range (fun k => ((br m k k : ℝ) - ((2 * m + 1).choose m : ℝ) / (m + 1)) ^ 2) (m + 1)]
  have hsub : Icc 1 (m - 1) ⊆ range (m + 1) := by
    intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
  refine le_trans ?_ (Finset.sum_le_sum (f := fun k : ℕ => (16 : ℝ) ^ m / (64 * m) * (k : ℝ)⁻¹)
    (g := fun k : ℕ => ((br m k k : ℝ) - ((2 * m + 1).choose m : ℝ) / (m + 1)) ^ 2) (fun k hk => by
    rw [Finset.mem_Icc] at hk; exact diag_lower m k hm hk.1 hk.2))
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := log_add_one_le_harmonic (m - 1)
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  rw [show ((m - 1 : ℕ) : ℝ) + 1 = m by rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]] at h
  exact h

/-- **Burstein's Conjecture 2.** `M_*(m) / M^*(m) → 0`. -/
theorem conjecture2 : Tendsto (fun m => Mmin m / Mmax m) atTop (𝓝 0) := by
  have hlog : Tendsto (fun m : ℕ => 64 / Real.log m) atTop (𝓝 0) := by
    have := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa [div_eq_mul_inv] using this.const_mul 64
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
  · filter_upwards [eventually_ge_atTop 32] with m hm
    have hpos : 0 < Mmax m := by
      refine lt_of_lt_of_le ?_ (Mmax_lower m hm)
      have : (0:ℝ) < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
      positivity
    exact div_nonneg (Mmin_nonneg m) hpos.le
  · filter_upwards [eventually_ge_atTop 32] with m hm
    have hL : (0:ℝ) < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hX : (0:ℝ) < 16 ^ m := by positivity
    have hlow := Mmax_lower m hm
    have hpos : 0 < Mmax m := lt_of_lt_of_le (by positivity) hlow
    rw [div_le_div_iff₀ hpos hL]
    calc Mmin m * Real.log m ≤ (16 : ℝ) ^ m / m * Real.log m := by
          gcongr; exact Mmin_le m (by omega)
      _ = 64 * ((16 : ℝ) ^ m / (64 * m) * Real.log m) := by field_simp
      _ ≤ 64 * Mmax m := by gcongr

end BU

namespace BU

/-- Conjecture 1 (strictness of (1)); first proved by Burstein–Hästö (2004). -/
theorem conjecture1 (m : ℕ) (hm : 0 < m) (τ : Equiv.Perm (Fin (m + 1))) : 0 < gap m τ := by
  have h := word_conjecture m m hm τ τ.surjective
  rw [rhs_eq] at h
  unfold gap
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_div_assoc, div_self hm1, mul_one, ← sq] at h
  linarith

end BU

end part_BU5

