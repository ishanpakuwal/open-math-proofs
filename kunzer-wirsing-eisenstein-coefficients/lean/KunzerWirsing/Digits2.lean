import KunzerWirsing.Digits1
open Polynomial

namespace KW

variable (K : Type) [Field K] (p ρ : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- `∑_{s<r} D s * q^s` -/
def dsum (q : ℕ) (D : ℕ → ℕ) (r : ℕ) : ℕ := ∑ s ∈ Finset.range r, D s * q ^ s

lemma dsum_succ (q : ℕ) (D : ℕ → ℕ) (r : ℕ) : dsum q D (r + 1) = dsum q D r + D r * q ^ r := by
  simp [dsum, Finset.sum_range_succ]

lemma dsum_succ' (q : ℕ) (D : ℕ → ℕ) (r : ℕ) :
    dsum q D (r + 1) = D 0 + q * dsum q (fun s => D (s + 1)) r := by
  simp only [dsum, Finset.sum_range_succ', Finset.mul_sum, pow_succ, pow_zero, mul_one]
  rw [add_comm]; congr 1; exact Finset.sum_congr rfl (fun s _ => by ring)

lemma dsum_lt (q : ℕ) (hq : 1 ≤ q) (D : ℕ → ℕ) (r : ℕ) (hD : ∀ s < r, D s < q) :
    dsum q D r < q ^ r := by
  induction r generalizing D with
  | zero => simp [dsum]
  | succ r ih =>
    rw [dsum_succ']
    have := ih (fun s => D (s + 1)) (fun s hs => hD (s + 1) (by omega))
    have h0 := hD 0 (by omega)
    rw [pow_succ]
    nlinarith

lemma dsum_unique (q : ℕ) (hq : 1 ≤ q) (D D' : ℕ → ℕ) (r : ℕ) (hD : ∀ s < r, D s < q)
    (hD' : ∀ s < r, D' s < q) (h : dsum q D r = dsum q D' r) : ∀ s < r, D s = D' s := by
  induction r generalizing D D' with
  | zero => intro s hs; omega
  | succ r ih =>
    rw [dsum_succ', dsum_succ'] at h
    have h0 : D 0 = D' 0 := by
      have := congrArg (· % q) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hD 0 (by omega)),
        Nat.mod_eq_of_lt (hD' 0 (by omega))] at this
      exact this
    have h1 : dsum q (fun s => D (s + 1)) r = dsum q (fun s => D' (s + 1)) r := by
      rw [h0] at h
      have := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    intro s hs
    rcases s with _ | s
    · exact h0
    · exact ih _ _ (fun s hs => hD _ (by omega)) (fun s hs => hD' _ (by omega)) h1 s (by omega)

lemma digits_expand (q : ℕ) (hq : 1 ≤ q) (r : ℕ) : ∀ N, N < q ^ r → N = dsum q (fun s => N / q ^ s % q) r := by
  induction r with
  | zero => intro N hN; simp [dsum] at hN ⊢; omega
  | succ r ih =>
    intro N hN
    rw [dsum_succ']
    have hq' : N / q < q ^ r := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hN; exact hN
    have := ih (N / q) hq'
    have e1 : (fun s => N / q ^ (s + 1) % q) = (fun s => N / q / q ^ s % q) := by
      funext s; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    simp only [e1, pow_zero, Nat.div_one]
    rw [← this]
    exact (Nat.mod_add_div N q).symm

lemma e_eq_dsum (r : ℕ) : e p ρ r = dsum (p ^ ρ) (fun _ => 1) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [dsum_succ', ← ih]; simp [e]; ring

/-- the general expansion of a coefficient of `P b (r+1) ^ M` -/
lemma coeff_P_succ_pow (b : ℕ → R K) (r M E : ℕ) :
    (P K p ρ b (r + 1) ^ M).coeff E = ∑ m ∈ Finset.range (M + 1),
      (M.choose m : R K) * b (r + 1) ^ m *
        (if e p ρ (r + 1) * m ≤ E then (P K p ρ b r ^ (M - m)).coeff (E - e p ρ (r + 1) * m) else 0) := by
  have hP : P K p ρ b (r + 1) = C (b (r + 1)) * X ^ e p ρ (r + 1) + P K p ρ b r := by
    unfold P; rw [Finset.sum_range_succ, add_comm]
  rw [hP, add_pow, finsetSum_coeff]
  simp only [term_coeff]

/-- nonzero coefficients sit at digit sums with digits `≤ M` -/
lemma support_P_pow (hρ : 1 ≤ ρ) (b : ℕ → R K) (r : ℕ) :
    ∀ M E, (P K p ρ b r ^ M).coeff E ≠ 0 →
      ∃ D : ℕ → ℕ, (∀ s < r, D s ≤ M) ∧ E = dsum (p ^ ρ) D r := by
  induction r with
  | zero =>
    intro M E h
    have he0 : e p ρ 0 = 0 := rfl
    rw [P, Finset.sum_range_one, he0, pow_zero, mul_one, ← C_pow, coeff_C] at h
    refine ⟨fun _ => 0, fun s hs => by omega, ?_⟩
    split_ifs at h with hE
    · simp [dsum, hE]
    · exact absurd rfl h
  | succ r ih =>
    intro M E h
    rw [coeff_P_succ_pow] at h
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    simp only [Finset.mem_range] at hm
    split_ifs at hne with hle
    · have hin : (P K p ρ b r ^ (M - m)).coeff (E - e p ρ (r + 1) * m) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hne; exact hne rfl
      obtain ⟨D, hD, hE⟩ := ih (M - m) _ hin
      refine ⟨fun s => if s < r then D s + m else m, ?_, ?_⟩
      · intro s hs
        show (if s < r then D s + m else m) ≤ M
        split_ifs with h1
        · have := hD s h1; omega
        · omega
      · rw [dsum_succ]
        simp only [lt_irrefl, if_false]
        have hds : dsum (p ^ ρ) (fun s => if s < r then D s + m else m) r
            = dsum (p ^ ρ) D r + m * e p ρ r := by
          rw [e_eq_dsum]; simp only [dsum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun s hs => ?_)
          simp at hs; rw [if_pos hs]; ring
        rw [hds, ← hE]
        have : e p ρ (r + 1) = p ^ ρ * e p ρ r + 1 := rfl
        have h2 : e p ρ (r + 1) * m = m * e p ρ r + m * (p ^ ρ) ^ r := by
          rw [mul_comm, e_eq_dsum, e_eq_dsum, dsum_succ]; ring
        omega
    · simp at hne

/-- closed form of a coefficient at a digit sum -/
noncomputable def F (b : ℕ → R K) : ℕ → ℕ → (ℕ → ℕ) → R K
  | 0, M, _ => b 0 ^ M
  | r + 1, M, d => (M.choose (d r) : R K) * b (r + 1) ^ (M - d r) * F b r (d r) d

lemma F_zero (b : ℕ → R K) (r : ℕ) : ∀ M (d : ℕ → ℕ), (∃ s < r, M < d s) → F K b r M d = 0 := by
  induction r with
  | zero => intro M d ⟨s, hs, _⟩; omega
  | succ r ih =>
    intro M d ⟨s, hs, hlt⟩
    simp only [F]
    by_cases h : M < d r
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · rw [ih (d r) d ⟨s, by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h' | h'
        · exact h'
        · subst h'; omega, by omega⟩, mul_zero]

theorem coeff_P_pow_digits (hρ : 1 ≤ ρ) (b : ℕ → R K) (r : ℕ) :
    ∀ M (d : ℕ → ℕ), M ≤ p ^ ρ - 1 → (∀ s < r, d s ≤ M) →
      (P K p ρ b r ^ M).coeff (dsum (p ^ ρ) (fun s => M - d s) r) = F K b r M d := by
  have hq := q_ge p ρ hρ
  induction r with
  | zero =>
    intro M d _ _
    have he0 : e p ρ 0 = 0 := rfl
    rw [P, Finset.sum_range_one, he0, pow_zero, mul_one, ← C_pow, coeff_C]
    simp [dsum, F]
  | succ r ih =>
    intro M d hM hd
    set E := dsum (p ^ ρ) (fun s => M - d s) (r + 1) with hEdef
    set t := M - d r with ht
    rw [coeff_P_succ_pow]
    -- key: a nonzero term `m` forces the digits
    have key : ∀ m, m ≤ M → e p ρ (r + 1) * m ≤ E →
        (P K p ρ b r ^ (M - m)).coeff (E - e p ρ (r + 1) * m) ≠ 0 →
        m = t ∧ ∀ s < r, d s ≤ d r := by
      intro m hmM hle hne
      obtain ⟨D, hD, hE⟩ := support_P_pow K p ρ hρ b r _ _ hne
      have h2 : e p ρ (r + 1) * m = m * e p ρ r + m * (p ^ ρ) ^ r := by
        rw [mul_comm, e_eq_dsum, e_eq_dsum, dsum_succ]; ring
      have hds : E = dsum (p ^ ρ) (fun s => if s < r then D s + m else m) (r + 1) := by
        rw [dsum_succ]
        simp only [lt_irrefl, if_false]
        have hds : dsum (p ^ ρ) (fun s => if s < r then D s + m else m) r
            = dsum (p ^ ρ) D r + m * e p ρ r := by
          rw [e_eq_dsum]; simp only [dsum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun s hs => ?_)
          simp at hs; rw [if_pos hs]; ring
        rw [hds]; omega
      have huniq := dsum_unique (p ^ ρ) (by omega) _ _ (r + 1)
        (fun s hs => by show M - d s < p ^ ρ; omega)
        (fun s hs => by
          show (if s < r then D s + m else m) < p ^ ρ
          split_ifs with h1
          · have := hD s h1; omega
          · omega)
        (hEdef.symm.trans hds)
      have hr := huniq r (by omega)
      simp only [lt_irrefl, if_false] at hr
      refine ⟨by omega, fun s hs => ?_⟩
      have := huniq s (by omega)
      rw [if_pos hs] at this
      have := hD s hs
      have := hd s (by omega)
      have := hd r (by omega)
      omega
    rw [Finset.sum_eq_single t]
    · simp only [F]
      have hchoose : M.choose t = M.choose (d r) := by
        rw [ht, Nat.choose_symm (hd r (by omega))]
      rw [hchoose]
      by_cases hmono : ∀ s < r, d s ≤ d r
      · have hle : e p ρ (r + 1) * t ≤ E ∧
            E - e p ρ (r + 1) * t = dsum (p ^ ρ) (fun s => d r - d s) r := by
          have h2 : e p ρ (r + 1) * t = t * e p ρ r + t * (p ^ ρ) ^ r := by
            rw [mul_comm, e_eq_dsum, e_eq_dsum, dsum_succ]; ring
          have h3 : dsum (p ^ ρ) (fun s => M - d s) r
              = dsum (p ^ ρ) (fun s => d r - d s) r + t * e p ρ r := by
            rw [e_eq_dsum]; simp only [dsum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun s hs => ?_)
            simp at hs
            have := hmono s hs; have := hd r (by omega)
            rw [show M - d s = (d r - d s) + t by omega]; ring
          rw [hEdef, dsum_succ, h3, h2]
          simp only [← ht]
          constructor <;> omega
        rw [if_pos hle.1, hle.2, show M - t = d r by rw [ht]; have := hd r (by omega); omega,
          ih (d r) d (by have := hd r (by omega); omega) hmono]
      · push_neg at hmono
        rw [F_zero K b r (d r) d hmono, mul_zero]
        split_ifs with hle
        · by_contra hne
          have := key t (by omega) hle (by
            intro h0; rw [h0, mul_zero] at hne; exact hne rfl)
          obtain ⟨s, hs, hlt⟩ := hmono
          have := this.2 s hs; omega
        · simp
    · intro m hm hmt
      split_ifs with hle
      · by_contra hne
        have hin : (P K p ρ b r ^ (M - m)).coeff (E - e p ρ (r + 1) * m) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hne; exact hne rfl
        exact hmt (key m (by simp at hm; omega) hle hin).1
      · simp
    · intro ht'; simp at ht'; omega

end KW
