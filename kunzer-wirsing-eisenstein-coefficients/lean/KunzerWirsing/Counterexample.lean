import KunzerWirsing.Digits1
open Polynomial

namespace KW

variable (K : Type) [Field K] (p ρ : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- Künzer–Wirsing Conjecture 6.11 for the coefficients `a_{i,j}` of `h_i`
(by the paper's Lemma 6.8, `μ_{ϖ_{m+i},E_m}(X) = h_i(X) - ϖ_m`). `d k` is the `k`-th base-`q`
digit of `q^i - j`. Condition (ii), `v_p(d_{k+1}) > v_p(d_k)` with `v_p(0) = ∞`, is written for
nonzero digits; the remaining cases with `v_p(0) = ∞` are covered by (i). The valuation
`v_{ϖ_m}` is `q^(m-1)` times the `Y`-adic order `natTrailingDegree`. -/
def Conj611 : Prop :=
  ∀ i j : ℕ, 1 ≤ j → j ≤ (p ^ ρ) ^ i →
    let d : ℕ → ℕ := fun k => ((p ^ ρ) ^ i - j) / (p ^ ρ) ^ k % p ^ ρ
    ((∃ k, k + 2 ≤ i ∧ (d (k + 1) < d k ∨
        (d k ≠ 0 ∧ d (k + 1) ≠ 0 ∧ multiplicity p (d k) < multiplicity p (d (k + 1))))) →
      (h K p ρ i).coeff j = 0) ∧
    ((¬ ∃ k, k + 2 ≤ i ∧ (d (k + 1) < d k ∨
        (d k ≠ 0 ∧ d (k + 1) ≠ 0 ∧ multiplicity p (d k) < multiplicity p (d (k + 1))))) →
      (h K p ρ i).coeff j ≠ 0 ∧ ((h K p ρ i).coeff j).natTrailingDegree = ∑ k ∈ Finset.range i, d k)

lemma choose_cast_zero (hp2 : p ≠ 2) : (((p + 1).choose 2 : ℕ) : R K) = 0 := by
  rw [CharP.cast_eq_zero_iff (R K) p]
  have h2 : (p + 1).choose 2 * 2 = (p + 1) * p := by
    rw [Nat.choose_two_right]
    apply Nat.div_mul_cancel
    rw [Nat.add_sub_cancel, mul_comm]; exact (Nat.even_mul_succ_self p).two_dvd
  have : p ∣ (p + 1).choose 2 * 2 := by rw [h2]; exact dvd_mul_left _ _
  exact (Nat.Coprime.dvd_of_dvd_mul_right
    ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2) this)

lemma arith (p q : ℕ) (h1 : 1 ≤ p) (h2 : p + 3 ≤ q) :
    q ^ 2 - ((p - 1) + (p + 1) * q) = (2 + (q + 1) * (q - p - 2)) + 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s + 1 := ⟨p - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, q = t + s + 4 := ⟨q - s - 4, by omega⟩
  have e1 : s + 1 - 1 = s := by omega
  have e2 : t + s + 4 - (s + 1) - 2 = t + 1 := by omega
  rw [e1, e2]
  apply Nat.sub_eq_of_eq_add
  ring

theorem coeff_counterexample (hp2 : p ≠ 2) (hρ : 2 ≤ ρ) :
    (h K p ρ 2).coeff ((p ^ ρ) ^ 2 - ((p - 1) + (p + 1) * p ^ ρ)) = 0 := by
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le; omega
  set q := p ^ ρ with hqdef
  have hq : p ^ 2 ≤ q := Nat.pow_le_pow_right hp.out.pos hρ
  have hpq : p + 3 ≤ q := by nlinarith
  have hN : (p - 1) + (p + 1) * q + 1 ≤ q ^ 2 := by
    have : (p + 2) * q ≤ q * q := Nat.mul_le_mul_right _ (by omega)
    zify [show 1 ≤ p by omega] at this ⊢; nlinarith
  have hE := arith p q (by omega) hpq
  set t := q - p - 2 with ht
  rw [hE, h_closed K p ρ hp2 (by omega), coeff_X_mul, S]
  rw [coeff_P_pow K p ρ (by omega) _ 2 _ _ (by omega)]
  have he2 : e p ρ 2 = q + 1 := by simp [e, hqdef]
  have he1 : e p ρ 1 = 1 := by simp [e]
  have hdiv : (2 + (q + 1) * t) / (q + 1) = t := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  simp only [V, he2, hdiv, he1, Nat.div_one, mul_one]
  have hsub : 2 + (q + 1) * t - t * (q + 1) = 2 := by rw [mul_comm]; omega
  have hnt : q - 1 - t = p + 1 := by omega
  rw [hsub, hnt]
  rw [if_pos (by omega), if_pos (by omega), choose_cast_zero K p hp2]
  simp

theorem not_conj611 (hp2 : p ≠ 2) (hρ : 2 ≤ ρ) : ¬ Conj611 K p ρ := by
  intro H
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le; omega
  set q := p ^ ρ with hqdef
  have hq : p ^ 2 ≤ q := Nat.pow_le_pow_right hp.out.pos hρ
  have hpq : p + 3 ≤ q := by nlinarith
  have hN : (p - 1) + (p + 1) * q + 1 ≤ q ^ 2 := by
    have : (p + 2) * q ≤ q * q := Nat.mul_le_mul_right _ (by omega)
    zify [show 1 ≤ p by omega] at this ⊢; nlinarith
  have H2 := (H 2 (q ^ 2 - ((p - 1) + (p + 1) * q)) (by omega) (by rw [← hqdef]; omega)).2
  simp only [← hqdef] at H2
  have hsub : q ^ 2 - (q ^ 2 - ((p - 1) + (p + 1) * q)) = (p - 1) + (p + 1) * q := by omega
  have hd0 : ((p - 1) + (p + 1) * q) / q ^ 0 % q = p - 1 := by
    rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hd1 : ((p - 1) + (p + 1) * q) / q ^ 1 % q = p + 1 := by
    rw [pow_one, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add,
      Nat.mod_eq_of_lt (by omega)]
  have hv0 : multiplicity p (p - 1) = 0 :=
    multiplicity_eq_zero_of_not_dvd (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
  have hv1 : multiplicity p (p + 1) = 0 :=
    multiplicity_eq_zero_of_not_dvd (fun hd => by
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hd
      have := Nat.le_of_dvd (by omega) h1; omega)
  refine (H2 ?_).1 (coeff_counterexample K p ρ hp2 hρ)
  rintro ⟨k, hk, hc⟩
  obtain rfl : k = 0 := by omega
  simp only [zero_add, hsub, hd0, hd1, hv0, hv1] at hc
  omega

end KW
