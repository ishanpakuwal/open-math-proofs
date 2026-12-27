import Mathlib

/-!
# Eu–Fu, Conjecture 5.2: up steps at heights mod m on Dyck paths

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.

S.-P. Eu and T.-S. Fu, *Exterior pairs and up step statistics on Dyck paths*, Electron. J.
Combin. 18 (2011) #P92, Conjecture 5.2 (the printed `t` is `y`).

`G c m` is defined by counting Dyck paths: the coefficient of `x^n` is
`Σ_P y^(number of up steps of P at a height ≡ c mod m)`, over the step sequences `P` of length
`2n` (`true` = up) that never go below 0 and end at 0. It lives in `ℤ[y]⟦x⟧` (`yy` is `y`).

* `T_rec`: the first-return recurrence `T_h = 1 + w_{h+1} x T_{h+1} T_h`, proved by splitting
  paths (`decomp`, `decomp_unique`); `T_period`: `T_{h+m} = T_h`.
* `compose`, `Mp_eq`, `K_pow`, `quad`: composing the recurrence over one period gives the
  quadratic `A G² + B G + C = 0` from the transfer matrix `K^{c-1} Y K^{m-c}`.
* `quad_unique`: such a quadratic (`A(0) = 0`, `B(0)` a unit) has one power-series root.
* `general`: for `m ≥ 3`, `1 ≤ k ≤ m - 2`,
  `(G^{(m-1-k;m)} - G^{(k;m)}) (u_{m-1} + (1-y) x u_{k-1} u_{m-k-2}) = (1-y) x δ_k` with
  `δ_k = u_{k-1} u_{m-k-3} - u_{k-2} u_{m-k-2}`, and the second factor is a unit. Here
  `v n = u_{n-1}` (so `v 0 = u_{-1} = 0`). `delta_closed`: `δ_k = x^{k-1} u_{m-2k-2}` for
  `m ≥ 2k+1`.
* `conj_5_2_i`, `conj_5_2_ii`: parts (i) and (ii), in the form
  `(G^{(m-2;m)} - G^{(1;m)}) (u_{m-2} - y x u_{m-3}) = (1-y) x u_{m-4}` and
  `(G^{(m-3;m)} - G^{(2;m)}) (u_{m-2} - y x u_{m-4} + x² u_{m-5}) = (1-y) x² u_{m-6}`, with the
  second factor a unit, so `G^{(m-2;m)} - G^{(1;m)}` equals the quotient.
* `cheb_u`: `x^{n/2} U_n(1/(2√x)) = u_n(x)` for real `x > 0`, with Mathlib's Chebyshev `U`.
  Multiplying numerator and denominator of the printed formulas by `x^{(m-2)/2}` turns them into
  the forms above, so these are the printed Chebyshev formulas.
-/

section EF1
open PowerSeries Finset

namespace EuFu

/-- `dk d l`: starting `d` levels above the floor, the steps `l` (`true` = up, `false` = down)
never go below the floor and end on it. `dk 0 l` says `l` is a Dyck path. -/
def dk : ℕ → List Bool → Prop
  | d, [] => d = 0
  | d, true :: l => dk (d + 1) l
  | 0, false :: _ => False
  | d + 1, false :: l => dk d l

/-- Number of up steps of `l`, started at height `j`, that end at a height `≡ c (mod m)`
(an up step from height `h - 1` to `h` is *at height `h`*). -/
def hw (m : ℕ) (c : ℤ) : ℤ → List Bool → ℕ
  | _, [] => 0
  | j, true :: l => (if (j + 1) % (m : ℤ) = c then 1 else 0) + hw m c (j + 1) l
  | j, false :: l => hw m c (j - 1) l

/-- All step sequences of length `n`. -/
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (words n).image (List.cons true) ∪ (words n).image (List.cons false)

lemma mem_words {l : List Bool} {n : ℕ} : l ∈ words n ↔ l.length = n := by
  induction n generalizing l with
  | zero => cases l <;> simp [words]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons b l => cases b <;> simp [words, ih]

abbrev PS := PowerSeries (Polynomial ℤ)

/-- The variable `y`. -/
noncomputable abbrev yy : PS := PowerSeries.C (Polynomial.X : Polynomial ℤ)

open Classical in
/-- Paths started at height `h`: the coefficient of `x^n` is `Σ y^(hw)` over the Dyck paths
with `n` up steps (length `2n`). -/
noncomputable def T (m : ℕ) (c : ℤ) (h : ℤ) : PS :=
  PowerSeries.mk fun n => ∑ l ∈ (words (2 * n)).filter (dk 0),
    (Polynomial.X : Polynomial ℤ) ^ hw m c h l

/-- Eu–Fu's `G^{(c;m)}(x, y) = Σ_n x^n Σ_{P ∈ C_n} y^(#up steps of P at a height ≡ c mod m)`. -/
noncomputable def G (c m : ℕ) : PS := T m c 0

lemma dk_app : ∀ (A : List Bool) (e d : ℕ) (X : List Bool), dk e A →
    (dk (d + e) (A ++ X) ↔ dk d X)
  | [], e, d, X, h => by simp only [dk] at h; subst h; simp
  | true :: A, e, d, X, h => by
    simp only [dk, List.cons_append] at h ⊢
    have := dk_app A (e + 1) d X h
    rwa [show d + e + 1 = d + (e + 1) by ring]
  | false :: A, 0, d, X, h => by simp [dk] at h
  | false :: A, e + 1, d, X, h => by
    simp only [dk] at h
    rw [List.cons_append, show d + (e + 1) = (d + e) + 1 by ring]
    simp only [dk]
    exact dk_app A e d X h

lemma hw_app (m : ℕ) (c : ℤ) : ∀ (A : List Bool) (e : ℕ) (j : ℤ) (X : List Bool), dk e A →
    hw m c j (A ++ X) = hw m c j A + hw m c (j - e) X
  | [], e, j, X, h => by simp only [dk] at h; subst h; simp [hw]
  | true :: A, e, j, X, h => by
    simp only [dk] at h
    simp only [List.cons_append, hw, hw_app m c A (e + 1) (j + 1) X h]
    rw [show j + 1 - ((e + 1 : ℕ) : ℤ) = j - e by push_cast; ring]; ring
  | false :: A, 0, j, X, h => by simp [dk] at h
  | false :: A, e + 1, j, X, h => by
    simp only [dk] at h
    simp only [List.cons_append, hw, hw_app m c A e (j - 1) X h]
    rw [show j - 1 - (e : ℤ) = j - ((e + 1 : ℕ) : ℤ) by push_cast; ring]

lemma dk_len : ∀ (A : List Bool) (e : ℕ), dk e A → (A.length + e) % 2 = 0
  | [], e, h => by simp only [dk] at h; subst h; simp
  | true :: A, e, h => by
    simp only [dk] at h; have := dk_len A (e + 1) h; simp only [List.length_cons]; omega
  | false :: A, 0, h => by simp [dk] at h
  | false :: A, e + 1, h => by
    simp only [dk] at h; have := dk_len A e h; simp only [List.length_cons]; omega

/-- First return: a path from `d + 1` levels up splits at its first step below the start. -/
lemma decomp : ∀ (n : ℕ) (l : List Bool), l.length ≤ n → ∀ d, dk (d + 1) l →
    ∃ A B, l = A ++ false :: B ∧ dk 0 A ∧ dk d B
  | 0, l, hl, d, h => by
    cases l with
    | nil => simp [dk] at h
    | cons _ _ => simp at hl
  | n + 1, [], _, d, h => by simp [dk] at h
  | n + 1, false :: l, _, d, h => ⟨[], l, rfl, rfl, h⟩
  | n + 1, true :: l, hl, d, h => by
    simp only [dk] at h
    simp only [List.length_cons] at hl
    obtain ⟨A1, B1, rfl, hA1, hB1⟩ := decomp n l (by omega) (d + 1) h
    obtain ⟨A2, B2, rfl, hA2, hB2⟩ := decomp n B1 (by simp at hl; omega) d hB1
    refine ⟨true :: A1 ++ false :: A2, B2, by simp, ?_, hB2⟩
    simp only [List.cons_append, dk]
    have := (dk_app A1 0 1 (false :: A2) hA1).2 (by simpa [dk] using hA2)
    simpa using this

lemma decomp_unique : ∀ (A A' : List Bool) (e : ℕ) (B B' : List Bool), dk e A → dk e A' →
    A ++ false :: B = A' ++ false :: B' → A = A' ∧ B = B'
  | [], [], _, B, B', _, _, h => ⟨rfl, by simpa using h⟩
  | [], b :: A', e, B, B', hA, hA', h => by
    simp only [dk] at hA; subst hA
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h; simp [dk] at hA'
  | b :: A, [], e, B, B', hA, hA', h => by
    simp only [dk] at hA'; subst hA'
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h; simp [dk] at hA
  | true :: A, true :: A', e, B, B', hA, hA', h => by
    simp only [dk] at hA hA'
    simp only [List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := decomp_unique A A' (e + 1) B B' hA hA' h
    exact ⟨by rw [h1], h2⟩
  | true :: A, false :: A', e, B, B', hA, hA', h => by simp at h
  | false :: A, true :: A', e, B, B', hA, hA', h => by simp at h
  | false :: A, false :: A', 0, B, B', hA, hA', h => by simp [dk] at hA
  | false :: A, false :: A', e + 1, B, B', hA, hA', h => by
    simp only [dk] at hA hA'
    simp only [List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := decomp_unique A A' e B B' hA hA' h
    exact ⟨by rw [h1], h2⟩

/-- Weight of an up step arriving at height `j`: `y` if `j ≡ c (mod m)`, else `1`. -/
noncomputable def wt (m : ℕ) (c : ℤ) (j : ℤ) : Polynomial ℤ :=
  (Polynomial.X : Polynomial ℤ) ^ (if j % (m : ℤ) = c then 1 else 0)

/-- **First-return recurrence** `T_h = 1 + w_{h+1} x T_{h+1} T_h`. -/
theorem T_rec (m : ℕ) (c : ℤ) (h : ℤ) :
    T m c h = 1 + PowerSeries.C (wt m c (h + 1)) * X * T m c (h + 1) * T m c h := by
  classical
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | n
  · simp only [T, coeff_mk, map_add, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_X, mul_zero, zero_mul, add_zero, map_one]
    simp [words, dk, hw, Finset.filter_singleton]
  rw [map_add, show PowerSeries.C (wt m c (h + 1)) * X * T m c (h + 1) * T m c h =
      PowerSeries.C (wt m c (h + 1)) * (X * (T m c (h + 1) * T m c h)) by ring,
    coeff_C_mul, coeff_succ_X_mul, coeff_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have hR : ∀ p : ℕ × ℕ, coeff p.1 (T m c (h + 1)) * coeff p.2 (T m c h) =
      ∑ x ∈ ((words (2 * p.1)).filter (dk 0)) ×ˢ ((words (2 * p.2)).filter (dk 0)),
        (Polynomial.X : Polynomial ℤ) ^ hw m c (h + 1) x.1 * Polynomial.X ^ hw m c h x.2 := by
    intro p
    simp only [T, coeff_mk]
    rw [Finset.sum_mul_sum, Finset.sum_product]
  rw [Finset.sum_congr rfl fun p _ => hR p,
    ← Finset.sum_sigma (antidiagonal n)
      (fun p => ((words (2 * p.1)).filter (dk 0)) ×ˢ ((words (2 * p.2)).filter (dk 0)))
      (fun x => (Polynomial.X : Polynomial ℤ) ^ hw m c (h + 1) x.2.1 *
        Polynomial.X ^ hw m c h x.2.2), Finset.mul_sum]
  simp only [T, coeff_mk]
  -- the bijection `(A, B) ↦ U A D B`
  symm
  refine Finset.sum_bij (fun x _ => true :: x.2.1 ++ false :: x.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨p, A, B⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, mem_words,
      HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨hp, ⟨hA1, hA2⟩, hB1, hB2⟩ := hx
    simp only [Finset.mem_filter, mem_words, List.length_cons, List.length_append, dk,
      List.cons_append]
    refine ⟨by omega, ?_⟩
    have := (dk_app A 0 1 (false :: B) hA2).2 (by simpa [dk] using hB2)
    simpa using this
  · rintro ⟨p, A, B⟩ hx ⟨p', A', B'⟩ hx' he
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, mem_words,
      HasAntidiagonal.mem_antidiagonal] at hx hx'
    simp only [List.cons_append, List.cons.injEq, true_and] at he
    obtain ⟨rfl, rfl⟩ := decomp_unique A A' 0 B B' hx.2.1.2 hx'.2.1.2 he
    have : p = p' := Prod.ext (by omega) (by omega)
    subst this; rfl
  · intro l hl
    simp only [Finset.mem_filter, mem_words] at hl
    obtain ⟨hlen, hl⟩ := hl
    rcases l with _ | ⟨b, l⟩
    · simp at hlen
    cases b with
    | false => simp [dk] at hl
    | true =>
      simp only [dk] at hl
      obtain ⟨A, B, rfl, hA, hB⟩ := decomp l.length l le_rfl 0 hl
      have h1 := dk_len A 0 hA
      have h2 := dk_len B 0 hB
      simp only [List.length_cons, List.length_append] at hlen
      refine ⟨⟨(A.length / 2, B.length / 2), A, B⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, mem_words,
        HasAntidiagonal.mem_antidiagonal]
      refine ⟨by omega, ⟨by omega, hA⟩, by omega, hB⟩
  · rintro ⟨p, A, B⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, mem_words] at hx
    simp only [List.cons_append, hw, hw_app m c A 0 (h + 1) (false :: B) hx.2.1.2, wt]
    simp only [Nat.cast_zero, sub_zero, add_sub_cancel_right, pow_add]

lemma hw_period (m : ℕ) (c : ℤ) : ∀ (l : List Bool) (j : ℤ), hw m c (j + m) l = hw m c j l
  | [], j => rfl
  | true :: l, j => by
    simp only [hw]
    rw [show j + m + 1 = (j + 1) + m by ring, hw_period m c l (j + 1),
      show j + 1 + (m : ℤ) = (j + 1) + m * 1 by ring, Int.add_mul_emod_self_left]
  | false :: l, j => by
    simp only [hw]
    rw [show j + m - 1 = (j - 1) + m by ring, hw_period m c l (j - 1)]

lemma T_period (m : ℕ) (c : ℤ) (h : ℤ) : T m c (h + m) = T m c h := by
  unfold T; congr 1; funext n; refine Finset.sum_congr rfl fun l _ => ?_; rw [hw_period]

end EuFu

end EF1

section EF2
open PowerSeries Finset

namespace EuFu

/-- `vP n = u_{n-1}`: `vP 0 = 0`, `vP 1 = 1`, `vP (n+2) = vP (n+1) - x vP n`. -/
noncomputable def vP : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => vP (n + 1) - Polynomial.X * vP n

/-- `u_n(x) = Σ_j (-1)^j C(n-j, j) x^j`: `u_0 = u_1 = 1`, `u_{n+1} = u_n - x u_{n-1}`. -/
noncomputable def uP (n : ℕ) : Polynomial ℤ := vP (n + 1)

/-- `vP n` as a power series in `x` over `ℤ[y]`. -/
noncomputable def v (n : ℕ) : PS := PowerSeries.map Polynomial.C (vP n : PowerSeries ℤ)

/-- `u_n` as a power series in `x` over `ℤ[y]`. -/
noncomputable def u (n : ℕ) : PS := v (n + 1)

lemma v_zero : v 0 = 0 := by simp [v, vP]
lemma v_one : v 1 = 1 := by simp [v, vP]
lemma v_add_two (n : ℕ) : v (n + 2) = v (n + 1) - X * v n := by
  simp only [v, vP, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X, map_sub, map_mul,
    map_X]

lemma v_const : ∀ n, 1 ≤ n → constantCoeff (v n) = 1
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simp [v_one]
  | n + 2, _ => by
    rw [v_add_two, map_sub, map_mul, constantCoeff_X, zero_mul, sub_zero]
    exact v_const (n + 1) (by omega)

/-- Link with the Chebyshev polynomials of the second kind:
`x^{n/2} U_n(1/(2√x)) = u_n(x)` for `x > 0`. -/
theorem cheb_u (x : ℝ) (hx : 0 < x) (n : ℕ) :
    Real.sqrt x ^ n * (Polynomial.Chebyshev.U ℝ n).eval (1 / (2 * Real.sqrt x)) =
      ((uP n).map (Int.castRingHom ℝ)).eval x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [uP, vP]
    · simp [uP, vP, Polynomial.Chebyshev.U_one]; field_simp
    · have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hU : Polynomial.Chebyshev.U ℝ ((n + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (n : ℤ) := by
        have := Polynomial.Chebyshev.U_add_two ℝ (n : ℤ)
        push_cast; exact this
      rw [hU]
      simp only [uP] at h1 h0 ⊢
      rw [show n + 2 + 1 = (n + 1) + 2 by ring, vP]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.map_X, Polynomial.eval_X, Polynomial.eval_ofNat]
      rw [← h1, ← h0]
      set s := Real.sqrt x with hsdef
      rw [← hs2]
      have hs0 : s ≠ 0 := hs.ne'
      field_simp
      ring

abbrev M2 := Matrix (Fin 2) (Fin 2) PS

/-- Möbius matrix of `T ↦ 1/(1 - w x T)`. -/
noncomputable def stepM (w : PS) : M2 := !![0, 1; -(w * X), 1]

/-- Product of the step matrices for heights `1, …, n`. -/
noncomputable def Mp (m : ℕ) (c : ℤ) : ℕ → M2
  | 0 => 1
  | n + 1 => Mp m c n * stepM (PowerSeries.C (wt m c ((n : ℤ) + 1)))

/-- Composing the first-return recurrence over `n` levels. -/
lemma compose (m : ℕ) (c : ℤ) : ∀ n : ℕ,
    T m c 0 * (Mp m c n 1 0 * T m c n + Mp m c n 1 1) = Mp m c n 0 0 * T m c n + Mp m c n 0 1
  | 0 => by simp [Mp]
  | n + 1 => by
    have ih := compose m c n
    have hs := T_rec m c n
    simp only [Mp, stepM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_cons, Nat.cast_succ]
    linear_combination (1 - PowerSeries.C (wt m c ((n : ℤ) + 1)) * X * T m c ((n : ℤ) + 1)) * ih +
      (Mp m c n 0 0 - Mp m c n 1 0 * T m c 0) * hs

noncomputable def K : M2 := !![0, 1; -X, 1]

lemma K_pow : ∀ n : ℕ, K ^ n = !![v (n + 1) - v n, v n; -(X * v n), v (n + 1)]
  | 0 => by
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [v_zero, v_one]
  | n + 1 => by
    rw [pow_succ, K_pow n]
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
      simp [K, Matrix.mul_apply, Fin.sum_univ_two, v_add_two] <;> ring

/-- The step matrix at the marked height. -/
noncomputable def Ym : M2 := stepM yy

noncomputable def Em : M2 := !![0, 0; (1 - yy) * X, 0]

lemma Ym_eq : Ym = K + Em := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Ym, stepM, K, Em] <;> ring

lemma stepM_one : stepM (PowerSeries.C 1) = K := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [stepM, K]

lemma wt_eq (m c n : ℕ) (hc : 1 ≤ c) (hcm : c < m) (hn : n + 1 ≤ m) :
    wt m c ((n : ℤ) + 1) = if n + 1 = c then Polynomial.X else 1 := by
  unfold wt
  have key : ((n : ℤ) + 1) % (m : ℤ) = (c : ℤ) ↔ n + 1 = c := by
    rcases Nat.lt_or_ge (n + 1) m with h | h
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · have : (n : ℤ) + 1 = m := by omega
      rw [this, Int.emod_self]; omega
  by_cases h : n + 1 = c
  · rw [if_pos (key.2 h), if_pos h, pow_one]
  · rw [if_neg (fun h' => h (key.1 h')), if_neg h, pow_zero]

lemma Mp_eq (m c : ℕ) (hc : 1 ≤ c) (hcm : c < m) : ∀ n, n ≤ m →
    Mp m c n = if n < c then K ^ n else K ^ (c - 1) * Ym * K ^ (n - c)
  | 0, _ => by simp [Mp, show 0 < c by omega]
  | n + 1, hn => by
    rw [Mp, Mp_eq m c hc hcm n (by omega), wt_eq m c n hc hcm hn]
    by_cases h1 : n + 1 < c
    · rw [if_pos (by omega : n < c), if_neg (by omega : n + 1 ≠ c), if_pos h1, stepM_one,
        pow_succ]
    · by_cases h2 : n + 1 = c
      · subst h2
        rw [if_pos (by omega : n < n + 1), if_pos rfl, if_neg (lt_irrefl _)]
        simp [Ym]
      · rw [if_neg (by omega : ¬ n < c), if_neg h2, if_neg h1, stepM_one,
          show n + 1 - c = (n - c) + 1 by omega, pow_succ, mul_assoc]

/-- The quadratic satisfied by `G^{(a+1; a+b+3)}` (fixed point of the transfer matrix). -/
lemma quad (a b : ℕ) :
    (-(X * v (a + b + 3)) + (1 - yy) * X * v (a + 1) * (v (b + 3) - v (b + 2))) *
        G (a + 1) (a + b + 3) ^ 2 +
      ((v (a + b + 4) + (1 - yy) * X * v (a + 1) * v (b + 2)) -
        (v (a + b + 4) - v (a + b + 3) + (1 - yy) * X * v a * (v (b + 3) - v (b + 2)))) *
        G (a + 1) (a + b + 3) -
      (v (a + b + 3) + (1 - yy) * X * v a * v (b + 2)) = 0 := by
  have hcomp := compose (a + b + 3) ((a + 1 : ℕ) : ℤ) (a + b + 3)
  have hper := T_period (a + b + 3) ((a + 1 : ℕ) : ℤ) 0
  rw [zero_add] at hper
  have hM : K ^ (a + 1 - 1) * Ym * K ^ (a + b + 3 - (a + 1)) =
      K ^ (a + b + 3) + K ^ a * Em * K ^ (b + 2) := by
    rw [Ym_eq, mul_add, add_mul, ← pow_succ, ← pow_add,
      show a + 1 - 1 + 1 + (a + b + 3 - (a + 1)) = a + b + 3 by omega,
      show a + b + 3 - (a + 1) = b + 2 by omega, show a + 1 - 1 = a by omega]
  rw [hper, Mp_eq _ _ (by omega) (by omega) _ le_rfl, if_neg (by omega), hM] at hcomp
  simp only [K_pow, Em, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons] at hcomp
  unfold G
  linear_combination hcomp

end EuFu

end EF2

section EF3
open PowerSeries Finset

namespace EuFu

/-- A quadratic `A T² + B T + C = 0` with `A(0) = 0` and `B(0)` a unit has at most one power
series root. -/
lemma quad_unique {A B C T T' : PS} (hA : constantCoeff A = 0) (hB : IsUnit (constantCoeff B))
    (h1 : A * T ^ 2 + B * T + C = 0) (h2 : A * T' ^ 2 + B * T' + C = 0) : T = T' := by
  have hu : IsUnit (A * (T + T') + B) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, hA, zero_mul, zero_add]
    exact hB
  have : (T - T') * (A * (T + T') + B) = 0 := by linear_combination h1 - h2
  exact sub_eq_zero.1 ((hu.mul_left_eq_zero).1 this)

lemma e2 (n : ℕ) : v (n + 2) = v (n + 1) - X * v n := v_add_two n
lemma e3 (n : ℕ) : v (n + 3) = v (n + 2) - X * v (n + 1) := v_add_two (n + 1)

/-- The theorem with `k = i + 1`, `m = i + j + 3`. -/
lemma main_ij (i j : ℕ) :
    (G (j + 1) (i + j + 3) - G (i + 1) (i + j + 3)) *
        (v (i + j + 3) + (1 - yy) * X * v (i + 1) * v (j + 1)) =
      (1 - yy) * X * (v (i + 1) * v j - v i * v (j + 1)) ∧
    IsUnit (v (i + j + 3) + (1 - yy) * X * v (i + 1) * v (j + 1)) := by
  set ε : PS := (1 - yy) * X with hε
  set den : PS := v (i + j + 3) + ε * v (i + 1) * v (j + 1) with hden
  set dl : PS := v (i + 1) * v j - v i * v (j + 1) with hdl
  have hε0 : constantCoeff ε = 0 := by simp [hε]
  have hdu : IsUnit den := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hden, map_add, map_mul, map_mul, hε0,
      v_const _ (by omega)]
    simp
  refine ⟨?_, hdu⟩
  have q1 := quad i j
  have q2 := quad j i
  rw [show j + i + 3 = i + j + 3 by ring, show j + i + 4 = i + j + 4 by ring] at q2
  set Gk := G (i + 1) (i + j + 3)
  set Gk' := G (j + 1) (i + j + 3)
  -- the coefficients in terms of `den` and `dl`
  have hA1 : -(X * v (i + j + 3)) + ε * v (i + 1) * (v (j + 3) - v (j + 2)) = -(X * den) := by
    rw [hden, e3 j, e2 j]; ring
  have hA2 : -(X * v (i + j + 3)) + ε * v (j + 1) * (v (i + 3) - v (i + 2)) = -(X * den) := by
    rw [hden, e3 i, e2 i]; ring
  have hB1 : (v (i + j + 4) + ε * v (i + 1) * v (j + 2)) -
      (v (i + j + 4) - v (i + j + 3) + ε * v i * (v (j + 3) - v (j + 2))) = den - ε * X * dl := by
    rw [hden, hdl, e3 j, e2 j]; ring
  have hB2 : (v (i + j + 4) + ε * v (j + 1) * v (i + 2)) -
      (v (i + j + 4) - v (i + j + 3) + ε * v j * (v (i + 3) - v (i + 2))) = den + ε * X * dl := by
    rw [hden, hdl, e3 i, e2 i]; ring
  have hC : v (i + j + 3) + ε * v j * v (i + 2) = (v (i + j + 3) + ε * v i * v (j + 2)) + ε * dl := by
    rw [hdl, e2 i, e2 j]; ring
  rw [hA1, hB1] at q1
  rw [hA2, hB2, hC] at q2
  -- `Gk + D` is a root of the second quadratic
  set D : PS := ε * dl * ↑(hdu.unit⁻¹) with hD
  have hDd : D * den = ε * dl := by
    rw [hD, mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hroot : -(X * den) * (Gk + D) ^ 2 + (den + ε * X * dl) * (Gk + D) -
      ((v (i + j + 3) + ε * v i * v (j + 2)) + ε * dl) = 0 := by
    linear_combination q1 + (1 - 2 * X * Gk - X * D) * hDd
  have huniq : Gk' = Gk + D := by
    refine quad_unique (A := -(X * den)) (B := den + ε * X * dl)
      (C := -((v (i + j + 3) + ε * v i * v (j + 2)) + ε * dl)) ?_ ?_ ?_ ?_
    · simp
    · simp only [map_add, map_mul, map_sub, map_one, constantCoeff_X, mul_zero, zero_mul, add_zero]
      exact PowerSeries.isUnit_iff_constantCoeff.1 hdu
    · linear_combination q2
    · linear_combination hroot
  rw [huniq, add_sub_cancel_left, hDd]

/-- **General theorem.** For `m ≥ 3` and `1 ≤ k ≤ m - 2` (with `v n = u_{n-1}`):
`(G^{(m-1-k;m)} - G^{(k;m)}) · (u_{m-1} + (1-y) x u_{k-1} u_{m-k-2}) = (1-y) x δ_k`, where
`δ_k = u_{k-1} u_{m-k-3} - u_{k-2} u_{m-k-2}`, and the factor on the left is a unit. -/
theorem general (m k : ℕ) (hk : 1 ≤ k) (hkm : k + 2 ≤ m) :
    (G (m - 1 - k) m - G k m) * (v m + (1 - yy) * X * v k * v (m - k - 1)) =
      (1 - yy) * X * (v k * v (m - k - 2) - v (k - 1) * v (m - k - 1)) ∧
    IsUnit (v m + (1 - yy) * X * v k * v (m - k - 1)) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = i + j + 3 := ⟨m - i - 3, by omega⟩
  rw [show i + j + 3 - 1 - (i + 1) = j + 1 by omega, show i + j + 3 - (i + 1) - 1 = j + 1 by omega,
    show i + j + 3 - (i + 1) - 2 = j by omega, show i + 1 - 1 = i by omega]
  exact main_ij i j

/-- `δ_k = x^{k-1} u_{m-2k-2}` when `m ≥ 2k + 1`. -/
theorem delta_closed (m k : ℕ) (hk : 1 ≤ k) (h : 2 * k + 1 ≤ m) :
    v k * v (m - k - 2) - v (k - 1) * v (m - k - 1) = X ^ (k - 1) * v (m - 2 * k - 1) := by
  have F : ∀ p q : ℕ, v (p + 1) * v (q + p) - v p * v (q + p + 1) = X ^ p * v q := by
    intro p q
    induction p generalizing q with
    | zero => simp [v_zero, v_one]
    | succ p ih =>
      have := ih (q + 1)
      rw [show q + 1 + p = q + p + 1 by ring] at this
      rw [show q + (p + 1) = q + p + 1 by ring, show p + 1 + 1 = p + 2 by ring,
        show q + p + 1 + 1 = (q + p) + 2 by ring, e2 p, e2 (q + p), pow_succ]
      -- `X (v(p+1) v(q+p) - v p v(q+p+1))`
      have h0 := ih q
      linear_combination X * h0
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 * p + 3 := ⟨m - 2 * p - 3, by omega⟩
  rw [show q + 2 * p + 3 - (p + 1) - 2 = q + p by omega,
    show q + 2 * p + 3 - (p + 1) - 1 = q + p + 1 by omega, show p + 1 - 1 = p by omega,
    show q + 2 * p + 3 - 2 * (p + 1) - 1 = q by omega]
  exact F p q

/-- **Eu–Fu, Conjecture 5.2 (i)** (with `t = y`), `m ≥ 4`:
`(G^{(m-2;m)} - G^{(1;m)}) (u_{m-2} - y x u_{m-3}) = (1 - y) x u_{m-4}`. -/
theorem conj_5_2_i (m : ℕ) (hm : 4 ≤ m) :
    (G (m - 2) m - G 1 m) * (u (m - 2) - yy * X * u (m - 3)) = (1 - yy) * X * u (m - 4) ∧
      IsUnit (u (m - 2) - yy * X * u (m - 3)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by omega⟩
  have h := main_ij 0 (j + 1)
  rw [show 0 + (j + 1) + 3 = j + 4 by ring, show j + 1 + 1 = j + 2 by ring,
    show (0 : ℕ) + 1 = 1 by rfl] at h
  have hd : v (j + 4) + (1 - yy) * X * v 1 * v (j + 2) = u (j + 2) - yy * X * u (j + 1) := by
    simp only [u, v_one]
    rw [show j + 4 = (j + 2) + 2 by ring, e2 (j + 2)]; ring
  rw [hd] at h
  rw [show j + 4 - 2 = j + 2 by omega, show j + 4 - 3 = j + 1 by omega,
    show j + 4 - 4 = j by omega]
  refine ⟨?_, h.2⟩
  rw [h.1]; simp only [u, v_one, v_zero]; ring

/-- **Eu–Fu, Conjecture 5.2 (ii)** (with `t = y`), `m ≥ 6`:
`(G^{(m-3;m)} - G^{(2;m)}) (u_{m-2} - y x u_{m-4} + x² u_{m-5}) = (1 - y) x² u_{m-6}`. -/
theorem conj_5_2_ii (m : ℕ) (hm : 6 ≤ m) :
    (G (m - 3) m - G 2 m) * (u (m - 2) - yy * X * u (m - 4) + X ^ 2 * u (m - 5)) =
        (1 - yy) * X ^ 2 * u (m - 6) ∧
      IsUnit (u (m - 2) - yy * X * u (m - 4) + X ^ 2 * u (m - 5)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 6 := ⟨m - 6, by omega⟩
  have h := main_ij 1 (j + 2)
  rw [show 1 + (j + 2) + 3 = j + 6 by ring, show j + 2 + 1 = j + 3 by ring,
    show (1 : ℕ) + 1 = 2 by rfl] at h
  have v2 : v 2 = 1 := by rw [e2 0, v_one, v_zero]; ring
  have hd : v (j + 6) + (1 - yy) * X * v 2 * v (j + 3) =
      u (j + 4) - yy * X * u (j + 2) + X ^ 2 * u (j + 1) := by
    simp only [u, v2]
    rw [show j + 6 = (j + 4) + 2 by ring, e2 (j + 4), show j + 4 = (j + 2) + 2 by ring,
      e2 (j + 2)]
    ring
  rw [hd] at h
  rw [show j + 6 - 3 = j + 3 by omega, show j + 6 - 2 = j + 4 by omega,
    show j + 6 - 4 = j + 2 by omega, show j + 6 - 5 = j + 1 by omega, show j + 6 - 6 = j by omega]
  refine ⟨?_, h.2⟩
  rw [h.1]
  simp only [u, v2, v_one]
  rw [show j + 3 = (j + 1) + 2 by ring, e2 (j + 1)]; ring

end EuFu

end EF3

#print axioms EuFu.general
#print axioms EuFu.conj_5_2_i
#print axioms EuFu.conj_5_2_ii
#print axioms EuFu.delta_closed
#print axioms EuFu.cheb_u
