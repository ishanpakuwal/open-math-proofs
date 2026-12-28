import KunzerWirsing.Coefficients
open Polynomial

namespace KW

variable (K : Type) [Field K] (p ρ : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- **Corrected Conjecture 6.11** (all `q = p^ρ`, `p` odd): with `d s` the base-`q` digits of
`q^i - j`, the coefficient `a_{i,j}` of `h_i` vanishes iff `binom(d_{s+1}, d_s) ≡ 0 (mod p)` for some
`s`; otherwise its `Y`-adic order is `∑ d_s`. -/
theorem corrected_conjecture (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) (i j : ℕ) (hj1 : 1 ≤ j)
    (hj : j ≤ (p ^ ρ) ^ i) :
    let d : ℕ → ℕ := fun s => ((p ^ ρ) ^ i - j) / (p ^ ρ) ^ s % p ^ ρ
    ((h K p ρ i).coeff j = 0 ↔ ∃ s, s + 1 < i ∧ (((d (s + 1)).choose (d s) : ℕ) : K) = 0) ∧
    ((h K p ρ i).coeff j ≠ 0 → ((h K p ρ i).coeff j).natTrailingDegree = ∑ s ∈ Finset.range i, d s) := by
  intro d
  have hq := q_ge p ρ hρ
  have hdlt : ∀ s, d s ≤ p ^ ρ - 1 := fun s => by
    have := Nat.mod_lt (((p ^ ρ) ^ i - j) / (p ^ ρ) ^ s) (show 0 < p ^ ρ by omega); simp only [d]; omega
  rw [coeff_h_digits K p ρ hp2 hρ i j hj1 hj]
  obtain ⟨h1, h2⟩ := F_spec K p ρ hp2 hρ i d i le_rfl (p ^ ρ - 1) le_rfl
  refine ⟨?_, fun hne => by rw [h2 hne]; simp⟩
  constructor
  · intro h0
    by_contra hall
    push_neg at hall
    apply (h1.mpr ?_) h0
    intro s hs
    by_cases hsi : s + 1 = i
    · rw [if_pos hsi]; exact choose_qm1_ne_zero K p ρ hp2 hρ _ (hdlt s)
    · rw [if_neg hsi]; exact hall s (by omega)
  · rintro ⟨s, hs, hz⟩
    by_contra hne
    have := h1.mp hne s (by omega)
    rw [if_neg (by omega)] at this
    exact this hz

lemma choose_cast_small (a b : ℕ) (ha : a < p) : (((a.choose b : ℕ) : K) = 0 ↔ a < b) := by
  rw [CharP.cast_eq_zero_iff K p]
  constructor
  · intro hd
    by_contra hab; push_neg at hab
    have h1 : p ∣ a.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hab, mul_assoc]; exact dvd_mul_of_dvd_left hd _
    have := (Nat.Prime.dvd_factorial hp.out).mp h1; omega
  · intro hab; rw [Nat.choose_eq_zero_of_lt hab]; exact dvd_zero p

/-- **Conjecture 6.11 holds when `q = p` is prime** (`p` odd). -/
theorem conj611_prime (hp2 : p ≠ 2) : Conj611 K p 1 := by
  intro i j hj1 hj
  intro d
  have hp1 : 2 ≤ p := hp.out.two_le
  have hdlt : ∀ s, d s < p := fun s => by
    have := Nat.mod_lt (((p ^ 1) ^ i - j) / (p ^ 1) ^ s) (show 0 < p ^ 1 by simp; omega)
    simp only [d]; simpa using this
  obtain ⟨hz, hv⟩ := corrected_conjecture K p 1 hp2 le_rfl i j hj1 hj
  have hmult : ∀ x, 0 < x → x < p → multiplicity p x = 0 := fun x h0 hx =>
    multiplicity_eq_zero_of_not_dvd (fun hd => by have := Nat.le_of_dvd h0 hd; omega)
  have hiff : (∃ k, k + 2 ≤ i ∧ (d (k + 1) < d k ∨
        (d k ≠ 0 ∧ d (k + 1) ≠ 0 ∧ multiplicity p (d k) < multiplicity p (d (k + 1))))) ↔
      ∃ s, s + 1 < i ∧ (((d (s + 1)).choose (d s) : ℕ) : K) = 0 := by
    constructor
    · rintro ⟨k, hk, hc⟩
      refine ⟨k, by omega, (choose_cast_small K p _ _ (hdlt _)).mpr ?_⟩
      rcases hc with hc | ⟨h0, h1, hlt⟩
      · exact hc
      · rw [hmult _ (by omega) (hdlt _), hmult _ (by omega) (hdlt _)] at hlt; omega
    · rintro ⟨s, hs, hz⟩
      exact ⟨s, by omega, Or.inl ((choose_cast_small K p _ _ (hdlt _)).mp hz)⟩
  constructor
  · intro hc; exact hz.mpr (hiff.mp hc)
  · intro hc
    have hne : (h K p 1 i).coeff j ≠ 0 := fun h0 => hc (hiff.mpr (hz.mp h0))
    exact ⟨hne, hv hne⟩

end KW
