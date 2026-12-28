import KunzerWirsing.Closed
open Polynomial

namespace KW

variable (K : Type) [Field K] (p ρ : ℕ) [hp : Fact p.Prime] [CharP K p]

noncomputable def V (b : ℕ → R K) : ℕ → ℕ → ℕ → R K
  | 0, M, E => if E = 0 then b 0 ^ M else 0
  | r + 1, M, E =>
      if E / e p ρ (r + 1) ≤ M then
        (M.choose (E / e p ρ (r + 1)) : R K) * b (r + 1) ^ (E / e p ρ (r + 1)) *
          V b r (M - E / e p ρ (r + 1)) (E - E / e p ρ (r + 1) * e p ρ (r + 1))
      else 0

lemma e_succ (k : ℕ) : e p ρ (k + 1) = p ^ ρ * e p ρ k + 1 := rfl

lemma e_mono (k : ℕ) : e p ρ k ≤ e p ρ (k + 1) := by
  rw [e_succ]; have : 1 ≤ p ^ ρ := Nat.one_le_pow _ _ hp.out.pos; nlinarith

lemma e_mono' {k l : ℕ} (hkl : k ≤ l) : e p ρ k ≤ e p ρ l := by
  induction hkl with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (e_mono p ρ _)

lemma natDegree_P (b : ℕ → R K) (r : ℕ) : (P K p ρ b r).natDegree ≤ e p ρ r := by
  unfold P
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact le_trans (natDegree_C_mul_X_pow_le _ _) (e_mono' p ρ (by simp at hk; omega))

lemma term_coeff (b : R K) (Q : A K) (ee m M E : ℕ) :
    ((C b * X ^ ee) ^ m * Q * ((M.choose m : ℕ) : A K)).coeff E =
      (M.choose m : R K) * b ^ m * (if ee * m ≤ E then Q.coeff (E - ee * m) else 0) := by
  have : (C b * X ^ ee) ^ m * Q * ((M.choose m : ℕ) : A K)
      = C (b ^ m * (M.choose m : R K)) * (X ^ (ee * m) * Q) := by
    rw [mul_pow, ← C_pow, ← pow_mul, C_mul, map_natCast]; ring
  rw [this, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> ring

theorem coeff_P_pow (hρ : 1 ≤ ρ) (b : ℕ → R K) (r : ℕ) :
    ∀ M E, M ≤ p ^ ρ - 1 → (P K p ρ b r ^ M).coeff E = V K p ρ b r M E := by
  have hq := q_ge p ρ hρ
  induction r with
  | zero =>
    intro M E _
    have he0 : e p ρ 0 = 0 := rfl
    rw [P, Finset.sum_range_one, he0, pow_zero, mul_one, ← C_pow, coeff_C]
    simp only [V]
  | succ r ih =>
    intro M E hM
    have hP : P K p ρ b (r + 1) = C (b (r + 1)) * X ^ e p ρ (r + 1) + P K p ρ b r := by
      unfold P; rw [Finset.sum_range_succ, add_comm]
    have hepos : 0 < e p ρ (r + 1) := by rw [e_succ]; omega
    set ee := e p ρ (r + 1) with hee
    set t := E / ee with ht
    rw [hP, add_pow, finsetSum_coeff]
    simp only [term_coeff]
    -- vanishing of the other terms
    have van : ∀ m, m ≤ M → m ≠ t →
        (M.choose m : R K) * b (r + 1) ^ m *
          (if ee * m ≤ E then (P K p ρ b r ^ (M - m)).coeff (E - ee * m) else 0) = 0 := by
      intro m hmM hmt
      split_ifs with hle
      · have hmle : m ≤ t := (Nat.le_div_iff_mul_le hepos).mpr (by linarith)
        have hlt : m < t := lt_of_le_of_ne hmle hmt
        have h1 : t * ee ≤ E := Nat.div_mul_le_self E ee
        have h2 : ee ≤ E - ee * m := by
          have : (m + 1) * ee ≤ t * ee := Nat.mul_le_mul_right _ hlt
          rw [add_mul] at this; rw [mul_comm ee m]; omega
        have h3 : (P K p ρ b r ^ (M - m)).natDegree < E - ee * m := by
          calc (P K p ρ b r ^ (M - m)).natDegree ≤ (M - m) * (P K p ρ b r).natDegree :=
                natDegree_pow_le
            _ ≤ (p ^ ρ - 1) * e p ρ r :=
                Nat.mul_le_mul (by omega) (natDegree_P K p ρ b r)
            _ < ee := by
                rw [hee, e_succ]
                have : (p ^ ρ - 1) * e p ρ r ≤ p ^ ρ * e p ρ r := Nat.mul_le_mul_right _ (by omega)
                omega
            _ ≤ E - ee * m := h2
        rw [coeff_eq_zero_of_natDegree_lt h3, mul_zero]
      · rw [mul_zero]
    simp only [V]
    rw [← hee, ← ht]
    split_ifs with htM
    · rw [Finset.sum_eq_single t]
      · have hle : ee * t ≤ E := by rw [mul_comm]; exact Nat.div_mul_le_self E ee
        rw [if_pos hle, ih (M - t) (E - ee * t) (le_trans (Nat.sub_le M t) hM), mul_comm t ee]
      · intro m hm hmt; exact van m (by simp at hm; omega) hmt
      · intro ht'; simp at ht'; omega
    · apply Finset.sum_eq_zero
      intro m hm
      exact van m (by simp at hm; omega) (by simp at hm; omega)

end KW
