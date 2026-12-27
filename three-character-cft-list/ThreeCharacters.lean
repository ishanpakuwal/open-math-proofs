import Mathlib
open Finset
namespace ThreeCharacters

/-- Coefficients of the Eisenstein series `E₂ = 1 - 24 ∑ σ₁(k) q^k`, `E₄ = 1 + 240 ∑ σ₃(k) q^k`,
`E₆ = 1 - 504 ∑ σ₅(k) q^k`. -/
def E2 (k : ℕ) : ℚ := if k = 0 then 1 else -24 * ∑ d ∈ k.divisors, (d : ℚ)
def E4 (k : ℕ) : ℚ := if k = 0 then 1 else 240 * ∑ d ∈ k.divisors, (d : ℚ) ^ 3
def E6 (k : ℕ) : ℚ := if k = 0 then 1 else -504 * ∑ d ∈ k.divisors, (d : ℚ) ^ 5

/-- The left-hand side of Eq. (3.19) at order `n`: the third-order modular differential equation
applied to `∑ aₙ q^(n+α)`. Here `M₁ = 2 μ₁` and `M₂ = μ₂`. -/
def rec (M₁ M₂ α : ℚ) (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  -8 * (n + α) ^ 3 * a n
  - 4 * ∑ k ∈ range (n + 1), E2 k * a (n - k) * k * ((n - k : ℕ) + α)
  + 4 * ∑ k ∈ range (n + 1), ((n - k : ℕ) + α) ^ 2 * a (n - k) * E2 k
  - 4 / 9 * ∑ k ∈ range (n + 1), E4 k * ((n - k : ℕ) + α) * a (n - k)
  + M₁ * ∑ k ∈ range (n + 1), ((n - k : ℕ) + α) * E4 k * a (n - k)
  + M₂ * ∑ k ∈ range (n + 1), E6 k * a (n - k)

/-- A candidate theory. `α₀, α₁, α₂` are the exponents, i.e. the roots of the indicial equation
(3.20); `a` are the coefficients of the identity character `q^α₀ (1 + a₁ q + a₂ q² + …)`, which
solves the differential equation; there is no Kac-Moody symmetry (`a₁ = 0`); the second
coefficient is an integer; and `c = -24 α₀` is not zero. -/
structure Candidate (α₀ α₁ α₂ : ℚ) (m : ℤ) : Prop where
  ode : ∃ (M₁ M₂ : ℚ) (a : ℕ → ℚ),
    (∀ x : ℚ, rec M₁ M₂ x (fun n => if n = 0 then 1 else 0) 0
      = -8 * (x - α₀) * (x - α₁) * (x - α₂)) ∧
    a 0 = 1 ∧ a 1 = 0 ∧ a 2 = m ∧ ∀ n, n ≤ 2 → rec M₁ M₂ α₀ a n = 0
  c_ne : α₀ ≠ 0

lemma divisors_two : Nat.divisors 2 = {1, 2} := by decide

/-- The differential equation up to second order. -/
lemma candidate_iff (α₀ α₁ α₂ : ℚ) (m : ℤ) : Candidate α₀ α₁ α₂ m ↔
    α₀ ≠ 0 ∧ α₂ = 1 / 2 - α₀ - α₁ ∧
    20 * α₀ ^ 2 + 62 * α₀ * α₁ - 11 * α₀ + 62 * α₁ ^ 2 - 31 * α₁ + 1 = 0 ∧
    m * (144 * α₀ ^ 2 + 330 * α₀ + 187) = 36 * α₀ * (-3360 * α₀ ^ 2 + 1910 * α₀ - 199) := by
  have r0 : ∀ M₁ M₂ x : ℚ, rec M₁ M₂ x (fun n => if n = 0 then 1 else 0) 0
      = -8 * x ^ 3 + 4 * x ^ 2 - 4 / 9 * x + M₁ * x + M₂ := by
    intro M₁ M₂ x; simp [rec, E2, E4, E6]
  constructor
  · rintro ⟨⟨M₁, M₂, a, h, a0, a1, a2, hr⟩, hne⟩
    simp only [r0] at h
    have h0 := h 0
    have h1 := h 1
    have h2 := h (-1)
    have hs : α₂ = 1 / 2 - α₀ - α₁ := by linear_combination (2 * h0 - h1 - h2) / 16
    have e1 := hr 1 (by norm_num)
    have e2 := hr 2 (by norm_num)
    simp only [rec, sum_range_succ, range_zero, sum_empty, E2, E4, E6, divisors_two,
      Nat.divisors_one, sum_singleton, sum_pair (show (1 : ℕ) ≠ 2 by norm_num), a0, a1, a2] at e1 e2
    norm_num [a0, a1, a2] at e1 e2
    subst hs
    have hM2 : M₂ = 8 * α₀ * α₁ * (1 / 2 - α₀ - α₁) := by linear_combination h0
    have hM1 : M₁ = 4 / 9 - 8 * (α₀ * α₁ + (α₀ + α₁) * (1 / 2 - α₀ - α₁)) := by
      linear_combination (h1 - h2) / 2
    subst hM2 hM1
    have q1 : α₀ * (20 * α₀ ^ 2 + 62 * α₀ * α₁ - 11 * α₀ + 62 * α₁ ^ 2 - 31 * α₁ + 1) = 0 := by
      linear_combination e1 / 96
    have q1' := (mul_eq_zero.mp q1).resolve_left hne
    refine ⟨hne, rfl, q1', ?_⟩
    linear_combination (-31 / 8) * e2 + (m + 9396 * α₀) * q1'
  · rintro ⟨hne, hs, q1, q2⟩
    refine ⟨⟨4 / 9 - 8 * (α₀ * α₁ + (α₀ + α₁) * (1 / 2 - α₀ - α₁)),
      8 * α₀ * α₁ * (1 / 2 - α₀ - α₁), fun n => if n = 0 then 1 else if n = 2 then m else 0,
      fun x => ?_, by simp, by simp, by simp, fun n hn => ?_⟩, hne⟩
    · rw [r0, hs]; ring
    · interval_cases n
      · simp [rec, E2, E4, E6]; ring
      · simp only [rec, sum_range_succ, range_zero, sum_empty, E2, E4, E6, divisors_two,
          Nat.divisors_one, sum_singleton, sum_pair (show (1 : ℕ) ≠ 2 by norm_num)]
        norm_num
        linear_combination 96 * α₀ * q1
      · simp only [rec, sum_range_succ, range_zero, sum_empty, E2, E4, E6, divisors_two,
          Nat.divisors_one, sum_singleton, sum_pair (show (1 : ℕ) ≠ 2 by norm_num)]
        norm_num
        linear_combination (-8 / 31) * q2 + (8 / 31) * (m + 9396 * α₀) * q1

/-- Integrality of the second coefficient bounds the denominator of `α₀`. -/
lemma denominator {a : ℚ} {m : ℤ} (ha : a ≠ 0)
    (h : m * (144 * a ^ 2 + 330 * a + 187) = 36 * a * (-3360 * a ^ 2 + 1910 * a - 199)) :
    ∃ j : ℤ, a = j / 1680 := by
  obtain ⟨u, v, hv, hc, rfl⟩ : ∃ u v : ℤ, 0 < v ∧ IsCoprime u v ∧ a = u / v :=
    ⟨a.num, a.den, by exact_mod_cast a.pos, Rat.isCoprime_num_den a, (Rat.num_div_den a).symm⟩
  have hv0 : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have key : v * m * (144 * u ^ 2 + 330 * u * v + 187 * v ^ 2)
      = 36 * u * (-3360 * u ^ 2 + 1910 * u * v - 199 * v ^ 2) := by
    have : (v * m * (144 * u ^ 2 + 330 * u * v + 187 * v ^ 2) : ℚ)
        = 36 * u * (-3360 * u ^ 2 + 1910 * u * v - 199 * v ^ 2) := by
      field_simp at h; linear_combination h
    exact_mod_cast this
  have npr : ∀ p : ℤ, Prime p → p ∣ v → ¬ p ∣ u := fun p hp h1 h2 =>
    hp.not_isUnit (hc.isUnit_of_dvd' h2 h1)
  have d1 : v ∣ 120960 := by
    have : v ∣ 120960 * u ^ 3 := by
      refine ⟨-(m * (144 * u ^ 2 + 330 * u * v + 187 * v ^ 2)) + 36 * u * (1910 * u - 199 * v), ?_⟩
      linear_combination key
    exact (hc.symm.pow_right (n := 3)).dvd_of_dvd_mul_right this
  have n2 : ¬ (32 : ℤ) ∣ v := by
    rintro ⟨w, rfl⟩
    have hu := npr 2 Int.prime_two ⟨16 * w, by ring⟩
    have k : 4 * (w * m * (9 * u ^ 2 + 660 * u * w + 11968 * w ^ 2))
        = 9 * u * (-105 * u ^ 2 + 1910 * u * w - 6368 * w ^ 2) := by linarith
    have ho : Odd u := Int.not_even_iff_odd.mp fun h => hu h.two_dvd
    have : Odd (9 * u * (-105 * u ^ 2 + 1910 * u * w - 6368 * w ^ 2)) := by
      obtain ⟨t, rfl⟩ := ho
      refine ⟨9 * (t * (-105 * (2 * t + 1) ^ 2 + 1910 * (2 * t + 1) * w - 6368 * w ^ 2))
        + 9 * (-210 * t ^ 2 - 210 * t + 955 * (2 * t + 1) * w - 3184 * w ^ 2) - 473 + 0, by ring⟩
    rw [← k] at this
    exact Int.not_even_iff_odd.mpr this ⟨2 * (w * m * (9 * u ^ 2 + 660 * u * w + 11968 * w ^ 2)), by ring⟩
  have n3 : ¬ (9 : ℤ) ∣ v := by
    rintro ⟨w, rfl⟩
    have hu := npr 3 Int.prime_three ⟨3 * w, by ring⟩
    have k : (3 : ℤ) ∣ 4 * 1120 * u ^ 3 :=
      ⟨-(w * m * (16 * u ^ 2 + 330 * u * w + 1683 * w ^ 2)) + 4 * u * (1910 * u * w - 1791 * w ^ 2),
        by linarith⟩
    rcases Int.prime_three.dvd_mul.mp k with h | h
    · norm_num at h
    · exact hu (Int.prime_three.dvd_of_dvd_pow h)
  have p5 : Prime (5 : ℤ) := by norm_num
  have p7 : Prime (7 : ℤ) := by norm_num
  have n5 : ¬ (25 : ℤ) ∣ v := by
    rintro ⟨w, rfl⟩
    have hu := npr 5 p5 ⟨5 * w, by ring⟩
    have k : (5 : ℤ) ∣ 36 * 672 * u ^ 3 :=
      ⟨-(w * m * (144 * u ^ 2 + 330 * u * (25 * w) + 187 * (25 * w) ^ 2))
        + 36 * u * (1910 * u * w - 4975 * w ^ 2), by linarith⟩
    rcases p5.dvd_mul.mp k with h | h
    · norm_num at h
    · exact hu (p5.dvd_of_dvd_pow h)
  have n7 : ¬ (49 : ℤ) ∣ v := by
    rintro ⟨w, rfl⟩
    have hu := npr 7 p7 ⟨7 * w, by ring⟩
    have k : (7 : ℤ) ∣ 36 * 480 * u ^ 3 :=
      ⟨-(w * m * (144 * u ^ 2 + 330 * u * (49 * w) + 187 * (49 * w) ^ 2))
        + 36 * u * (1910 * u * w - 9751 * w ^ 2), by linarith⟩
    rcases p7.dvd_mul.mp k with h | h
    · norm_num at h
    · exact hu (p7.dvd_of_dvd_pow h)
  have dv : v ∣ 1680 := by
    lift v to ℕ using hv.le
    have hd : v ∈ Nat.divisors 120960 := Nat.mem_divisors.mpr ⟨by exact_mod_cast d1, by norm_num⟩
    have fin : ∀ x ∈ Nat.divisors 120960, ¬ 32 ∣ x → ¬ 9 ∣ x → ¬ 25 ∣ x → ¬ 49 ∣ x → x ∣ 1680 := by
      have : ∀ a ∈ List.range 348, ∀ b ∈ List.range 348, 348 * a + b ∣ 120960 →
          ¬ 32 ∣ 348 * a + b → ¬ 9 ∣ 348 * a + b → ¬ 25 ∣ 348 * a + b → ¬ 49 ∣ 348 * a + b →
          348 * a + b ∣ 1680 := by decide +kernel
      intro x hx
      have hx' := Nat.dvd_of_mem_divisors hx
      have hle := Nat.le_of_dvd (by norm_num) hx'
      have := this (x / 348) (List.mem_range.mpr (by omega)) (x % 348) (List.mem_range.mpr (by omega))
      rw [Nat.div_add_mod] at this
      exact this hx'
    exact_mod_cast fin v hd (by exact_mod_cast n2) (by exact_mod_cast n3) (by exact_mod_cast n5)
      (by exact_mod_cast n7)
  obtain ⟨w, hw⟩ := dv
  refine ⟨u * w, ?_⟩
  have : (1680 : ℚ) = v * w := by exact_mod_cast hw
  rw [this]; push_cast
  have hw0 : (w : ℚ) ≠ 0 := by rintro h0; rw [h0] at this; norm_num at this
  field_simp

/-- The finite check, on numerators over the common denominator 1680. -/
def good (j : ℤ) : Bool :=
  let S := 31 * (23 * 1680 ^ 2 - 36 * 1680 * j - 36 * j ^ 2)
  decide (0 ≤ S) && decide ((Nat.sqrt S.toNat : ℤ) ^ 2 = S) &&
    decide ((36 * j * (-3360 * j ^ 2 + 1910 * 1680 * j - 199 * 1680 ^ 2)) %
      (1680 * (144 * j ^ 2 + 330 * 1680 * j + 187 * 1680 ^ 2)) = 0)

def goodList : List ℤ :=
  [-2420, -2360, -2296, -1988, -1645, -1616, -1120, -560, -35, 308, 616, 680]

lemma finite_check : ∀ n ∈ List.range 3300, good ((n : ℤ) - 2500) = true →
    ((n : ℤ) - 2500) = 0 ∨ ((n : ℤ) - 2500) ∈ goodList := by
  decide +kernel

/-- The rows: `(m₂, α₀, α₁, α₂)` with `α₁` and `α₂` in either order. -/
def rows : List (ℤ × ℚ × ℚ × ℚ) :=
  [(1, 11/60, -1/60, 1/3), (1, 17/42, -1/42, 5/42), (1, -1/48, 1/24, 23/48),
   (2, 11/30, -1/30, 1/6), (156, -1/3, 2/3, 1/6), (2296, -2/3, 1/3, 5/6),
   (49291, -121/84, 83/84, 20/21), (63366, -59/42, 43/42, 37/42),
   (63428, -101/105, 107/210, 20/21), (90118, -41/30, 31/30, 5/6),
   (96256, -47/48, 23/24, 25/48)]

/-- The only further integer value of `m₂` is negative. -/
def negRow : ℤ × ℚ × ℚ × ℚ := (-164081, -71/60, 61/60, 2/3)

def Row (r : ℤ × ℚ × ℚ × ℚ) (α₀ α₁ α₂ : ℚ) (m : ℤ) : Prop :=
  m = r.1 ∧ α₀ = r.2.1 ∧ (α₁ = r.2.2.1 ∧ α₂ = r.2.2.2 ∨ α₁ = r.2.2.2 ∧ α₂ = r.2.2.1)

theorem classification (α₀ α₁ α₂ : ℚ) (m : ℤ) :
    Candidate α₀ α₁ α₂ m ↔ ∃ r ∈ negRow :: rows, Row r α₀ α₁ α₂ m := by
  constructor
  · intro h
    obtain ⟨hne, hs, q1, q2⟩ := (candidate_iff _ _ _ _).mp h
    obtain ⟨j, hj⟩ := denominator hne q2
    have hsq : (1680 * (124 * α₁ + 62 * α₀ - 31)) ^ 2
        = ((31 * (23 * 1680 ^ 2 - 36 * 1680 * j - 36 * j ^ 2) : ℤ) : ℚ) := by
      have e : (j : ℚ) = 1680 * α₀ := by rw [hj]; field_simp
      push_cast; rw [e]; linear_combination 1680 ^ 2 * 248 * q1
    have hSq : IsSquare (31 * (23 * 1680 ^ 2 - 36 * 1680 * j - 36 * j ^ 2) : ℤ) := by
      rw [← Rat.isSquare_intCast_iff, ← hsq]; exact ⟨_, sq _⟩
    obtain ⟨t, ht⟩ := hSq
    have hpos : (0 : ℤ) ≤ 31 * (23 * 1680 ^ 2 - 36 * 1680 * j - 36 * j ^ 2) := by
      rw [ht]; exact mul_self_nonneg t
    have hsqrt : ((Nat.sqrt (31 * (23 * 1680 ^ 2 - 36 * 1680 * j - 36 * j ^ 2) : ℤ).toNat : ℕ) : ℤ)
        ^ 2 = 31 * (23 * 1680 ^ 2 - 36 * 1680 * j - 36 * j ^ 2) := by
      rw [ht]
      have : (t * t).toNat = t.natAbs * t.natAbs := by
        rw [← Int.natAbs_mul_self]; exact Int.toNat_natCast _
      rw [this, Nat.sqrt_eq, sq, Int.natAbs_mul_self' t]
    have hdiv : (1680 * (144 * j ^ 2 + 330 * 1680 * j + 187 * 1680 ^ 2)) ∣
        (36 * j * (-3360 * j ^ 2 + 1910 * 1680 * j - 199 * 1680 ^ 2)) := by
      refine ⟨m, ?_⟩
      have : (36 * j * (-3360 * j ^ 2 + 1910 * 1680 * j - 199 * 1680 ^ 2) : ℚ)
          = 1680 * (144 * j ^ 2 + 330 * 1680 * j + 187 * 1680 ^ 2) * m := by
        rw [hj] at q2; linear_combination -1680 ^ 3 * q2
      exact_mod_cast this
    have hg : good j = true := by
      simp only [good, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hpos, hsqrt⟩, Int.emod_eq_zero_of_dvd hdiv⟩
    have b1 : -2500 ≤ j := by nlinarith
    have b2 : j < 800 := by nlinarith
    have hfc := finite_check (j + 2500).toNat (List.mem_range.mpr (by omega))
    have ej : (((j + 2500).toNat : ℕ) : ℤ) - 2500 = j := by omega
    rw [ej] at hfc
    have hj0 : j ≠ 0 := fun h0 => hne (by rw [hj, h0]; simp)
    have hmem := (hfc hg).resolve_left hj0
    have fin : ∀ (A x y : ℚ), α₀ = A → 20 * A ^ 2 + 62 * A * x - 11 * A + 62 * x ^ 2 - 31 * x + 1 = 0 →
        y = 1 / 2 - A - x → α₁ = x ∧ α₂ = y ∨ α₁ = y ∧ α₂ = x := by
      intro A x y hA hx hy
      have : (α₁ - x) * (α₁ - y) = 0 := by
        rw [hA] at q1; rw [hy]; linear_combination (q1 - hx) / 62
      rcases mul_eq_zero.mp this with h | h
      · left; have h' : α₁ = x := by linarith
        exact ⟨h', by rw [hs, hy, h', hA]⟩
      · right; have h' : α₁ = y := by linarith
        exact ⟨h', by rw [hs, h', hA, hy]; ring⟩
    simp only [goodList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hm : ∀ M : ℚ, M * (144 * α₀ ^ 2 + 330 * α₀ + 187)
        = 36 * α₀ * (-3360 * α₀ ^ 2 + 1910 * α₀ - 199) → 144 * α₀ ^ 2 + 330 * α₀ + 187 ≠ 0 →
        (m : ℚ) = M := fun M h1 h2 => mul_right_cancel₀ h2 (q2.trans h1.symm)
    simp only [negRow, rows, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, Row]
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hj <;>
      norm_num at hj
    · have h0 : α₀ = -121/84 := hj.trans (by norm_num)
      have h1 : m = 49291 := by
        exact_mod_cast hm 49291 (by rw [h0]; norm_num) (by rw [h0]; norm_num)
      have h2 := fin (-121/84) (83/84) (20/21) h0 (by norm_num) (by norm_num)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h0, h2⟩)))))))
    · have h0 : α₀ = -59/42 := hj.trans (by norm_num)
      have h1 : m = 63366 := by
        exact_mod_cast hm 63366 (by rw [h0]; norm_num) (by rw [h0]; norm_num)
      have h2 := fin (-59/42) (43/42) (37/42) h0 (by norm_num) (by norm_num)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h0, h2⟩))))))))
    · have h0 : α₀ = -41/30 := hj.trans (by norm_num)
      have h1 : m = 90118 := by
        exact_mod_cast hm 90118 (by rw [h0]; norm_num) (by rw [h0]; norm_num)
      have h2 := fin (-41/30) (31/30) (5/6) h0 (by norm_num) (by norm_num)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h0, h2⟩))))))))))
    · have h0 : α₀ = -71/60 := hj.trans (by norm_num)
      have h1 : m = (-164081) := by
        exact_mod_cast hm (-164081) (by rw [h0]; norm_num) (by rw [h0]; norm_num)
      have h2 := fin (-71/60) (61/60) (2/3) h0 (by norm_num) (by norm_num)
      exact Or.inl ⟨h1, h0, h2⟩
    · have h0 : α₀ = -47/48 := hj.trans (by norm_num)
      have h1 : m = 96256 := by
        exact_mod_cast hm 96256 (by rw [h0]; norm_num) (by rw [h0]; norm_num)
      have h2 := fin (-47/48) (23/24) (25/48) h0 (by norm_num) (by norm_num)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h1, h0, h2⟩)))))))))))
    · have h0 : α₀ = -101/105 := hj.trans (by norm_num)
      have h1 : m = 63428 := by
        exact_mod_cast hm 63428 (by rw [h0]; norm_num) (by rw [h0]; norm_num)
      have h2 := fin (-101/105) (107/210) (20/21) h0 (by norm_num) (by norm_num)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h0, h2⟩)))))))))
    · have h0 : α₀ = -2/3 := hj.trans (by norm_num)
      have h1 : m = 2296 := by
        exact_mod_cast hm 2296 (by rw [h0]; norm_num) (by rw [h0]; norm_num)
      have h2 := fin (-2/3) (1/3) (5/6) h0 (by norm_num) (by norm_num)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h0, h2⟩))))))
    · have h0 : α₀ = -1/3 := hj.trans (by norm_num)
      have h1 : m = 156 := by
        exact_mod_cast hm 156 (by rw [h0]; norm_num) (by rw [h0]; norm_num)
      have h2 := fin (-1/3) (2/3) (1/6) h0 (by norm_num) (by norm_num)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h0, h2⟩)))))
    · have h0 : α₀ = -1/48 := hj.trans (by norm_num)
      have h1 : m = 1 := by
        exact_mod_cast hm 1 (by rw [h0]; norm_num) (by rw [h0]; norm_num)
      have h2 := fin (-1/48) (1/24) (23/48) h0 (by norm_num) (by norm_num)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h0, h2⟩)))
    · have h0 : α₀ = 11/60 := hj.trans (by norm_num)
      have h1 : m = 1 := by
        exact_mod_cast hm 1 (by rw [h0]; norm_num) (by rw [h0]; norm_num)
      have h2 := fin (11/60) (-1/60) (1/3) h0 (by norm_num) (by norm_num)
      exact Or.inr (Or.inl ⟨h1, h0, h2⟩)
    · have h0 : α₀ = 11/30 := hj.trans (by norm_num)
      have h1 : m = 2 := by
        exact_mod_cast hm 2 (by rw [h0]; norm_num) (by rw [h0]; norm_num)
      have h2 := fin (11/30) (-1/30) (1/6) h0 (by norm_num) (by norm_num)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h0, h2⟩))))
    · have h0 : α₀ = 17/42 := hj.trans (by norm_num)
      have h1 : m = 1 := by
        exact_mod_cast hm 1 (by rw [h0]; norm_num) (by rw [h0]; norm_num)
      have h2 := fin (17/42) (-1/42) (5/42) h0 (by norm_num) (by norm_num)
      exact Or.inr (Or.inr (Or.inl ⟨h1, h0, h2⟩))
  · rintro ⟨r, hr, hm, h0, h12⟩
    rw [candidate_iff]
    simp only [negRow, rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only at hm h0 h12 <;> rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [hm, h0, h1, h2] <;> norm_num

/-- **Table 1 of the paper is complete**: the candidates with non-negative integer `m₂` are
exactly its eleven rows, with no bound on `m₂`. -/
theorem table_complete (α₀ α₁ α₂ : ℚ) (m : ℤ) :
    (Candidate α₀ α₁ α₂ m ∧ 0 ≤ m) ↔ ∃ r ∈ rows, Row r α₀ α₁ α₂ m := by
  rw [classification]
  constructor
  · rintro ⟨⟨r, hr, h⟩, hm⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · have := h.1; simp only [negRow] at this; omega
    · exact ⟨r, hr, h⟩
  · rintro ⟨r, hr, h⟩
    refine ⟨⟨r, List.mem_cons_of_mem _ hr, h⟩, ?_⟩
    have : ∀ r ∈ rows, 0 ≤ r.1 := by decide +kernel
    rw [h.1]; exact this r hr

end ThreeCharacters

#print axioms ThreeCharacters.classification
#print axioms ThreeCharacters.table_complete
