import KnuthDiam.Flow
set_option linter.unusedSectionVars false

/-! Number-theoretic facts: constancy of gate flows, the even-gap count, the final inequality. -/

namespace KD

variable {r s : ℕ}

lemma const_of_ff (hr : 1 ≤ r) (hrs : r < s) (hcop : Nat.Coprime s r) (G : ℕ → ℤ)
    (h : ∀ c < r, G (ff r s c) = G c) : ∀ c < r, G c = G 0 := by
  intro c hc
  rcases Nat.lt_or_ge 1 r with h1 | h1
  swap
  · have : c = 0 := by omega
    rw [this]
  set k := s * (r - 1) with hk
  have step : ∀ n, G ((n * k) % r) = G 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : n * k % r < r := Nat.mod_lt _ (by omega)
      have := h _ hlt
      rw [ff_mod hr hrs hlt] at this
      rw [← ih, ← this]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]
  have hco1 : Nat.Coprime (r - 1) r := by
    have e : r = (r - 1) + 1 := by omega
    have : Nat.Coprime (r - 1) ((r - 1) + 1) := by simp
    rwa [← e] at this
  have hco : Nat.Coprime k r := Nat.Coprime.mul_left hcop hco1
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_of_coprime c hco (by omega)
  have := step m
  rwa [Nat.mul_comm, hm, Nat.mod_eq_of_lt hc] at this

/-- `tau = (s - r) mod 2r`; the number of even gaps is at least `T`. -/
lemma even_card (hr : 1 ≤ r) (hrs : r < s) :
    T r s ≤ ((Finset.range r).filter (fun ρ => aa r s ρ % 2 = 0)).card := by
  set q := (s - r) / (2 * r)
  have hd := Nat.div_add_mod (s - r) (2 * r)
  have htl : tau r s < 2 * r := Nat.mod_lt _ (by omega)
  have hd' : 2 * (r * q) + tau r s = s - r := by
    unfold tau
    calc _ = 2 * r * q + (s - r) % (2 * r) := by ring
      _ = s - r := hd
  have key : ∀ ρ, ρ < r → ρ + 1 ≤ tau r s → tau r s ≤ ρ + r → aa r s ρ = 2 * q + 2 := by
    intro ρ hρ h1 h2
    unfold aa
    have e1 : (2 * q + 2) * r = 2 * (r * q) + 2 * r := by ring
    have e2 : (2 * q + 2 + 1) * r = 2 * (r * q) + 3 * r := by ring
    apply Nat.div_eq_of_lt_le
    · rw [e1]; omega
    · rw [e2]; omega
  unfold T
  split_ifs with hle
  · calc tau r s = (Finset.range (tau r s)).card := by simp
      _ ≤ _ := Finset.card_le_card (by
          intro ρ hρ
          simp only [Finset.mem_range] at hρ
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          rw [key ρ (by omega) (by omega) (by omega)]; omega)
  · calc 2 * r - tau r s = (Finset.Ico (tau r s - r) r).card := by simp; omega
      _ ≤ _ := Finset.card_le_card (by
          intro ρ hρ
          simp only [Finset.mem_Ico] at hρ
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          rw [key ρ (by omega) (by omega) (by omega)]; omega)

lemma T_bounds (hr : 1 ≤ r) (hrs : r < s) (hodd : (s - r) % 2 = 1) : 1 ≤ T r s ∧ T r s ≤ r := by
  have htl : tau r s < 2 * r := Nat.mod_lt _ (by omega)
  have : tau r s % 2 = 1 := by
    unfold tau; rw [Nat.mod_mul_right_mod]; exact hodd
  unfold T; split_ifs <;> omega

/-- `max(|a+b|, |a-b|) = |a| + |b|`, in the form used below. -/
lemma abs_pm (a b : ℤ) (hb : 0 ≤ b) (M : ℤ) (h1 : |a + b| ≤ M) (h2 : |a - b| ≤ M) : |a| + b ≤ M := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]; have := le_abs_self (a + b); linarith
  · rw [abs_of_nonpos ha]; have := neg_abs_le (a - b); linarith

/-- The final inequality. -/
lemma final_arith (r s T A M K H w E D : ℤ) (hr : 1 ≤ r) (hrs : r < s) (hT : 1 ≤ T) (hTr : T ≤ r)
    (hA : s - r + 1 ≤ r * A) (hA0 : 0 ≤ A)
    (hD1 : 2 * s - 2 * r ≤ D) (hD2 : D ≤ 2 * s - 1) (hY : -D = s * K + r * H)
    (hK : 2 * r ∣ K + 1 - r) (hw : w % 2 = 1)
    (hLG : (s + r) * |w| ≤ M) (hE : T * A ≤ E)
    (hp : |A * K + w * E| + |H| ≤ M) (hm : |A * K - w * E| + |H| ≤ M) :
    (2 * r + T) * s ≤ r * M + 2 * r ^ 2 + 2 * r := by
  have hE0 : 0 ≤ E := le_trans (by positivity) hE
  have hrTA : T * (s - r + 1) ≤ r * E := by nlinarith
  rcases le_or_gt 3 |w| with hw3 | hw3
  · have h1 : (s + r) * 3 ≤ M := le_trans (mul_le_mul_of_nonneg_left hw3 (by linarith)) hLG
    have h2 : r * ((s + r) * 3) ≤ r * M := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : T * s ≤ r * s := mul_le_mul_of_nonneg_right hTr (by linarith)
    nlinarith
  have hw1 : w = 1 ∨ w = -1 := by
    have : w ≠ 0 := by rintro rfl; simp at hw
    rcases abs_cases w with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  -- |A K| + E + |H| ≤ M
  have hmain : |A * K| + E + |H| ≤ M := by
    have := abs_pm (A * K) E hE0 (M - |H|)
    rcases hw1 with rfl | rfl
    · simp only [one_mul] at hp hm
      have := this (by linarith) (by linarith); linarith
    · simp only [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg] at hp hm
      have := this (by linarith) (by linarith); linarith
  obtain ⟨m, hm'⟩ := hK
  have hrH : |r * H| = r * |H| := by rw [abs_mul, abs_of_pos (by linarith)]
  have hAK : |A * K| = A * |K| := by rw [abs_mul, abs_of_nonneg hA0]
  rw [hAK] at hmain
  have hrM : r * (A * |K|) + r * E + r * |H| ≤ r * M := by nlinarith
  rcases lt_trichotomy m 0 with hmn | hm0 | hmp
  · rcases lt_or_eq_of_le (show m ≤ -1 by omega) with hm2 | hm1
    · -- K ≤ -3r - 1
      have hK' : K ≤ -3 * r - 1 := by nlinarith
      have habsK : |K| = -K := abs_of_neg (by linarith)
      have hH : s * (-K) - D ≤ r * |H| := by
        rw [← hrH]; have := le_abs_self (r * H); have := neg_abs_le (r * H); linarith
      rw [habsK] at hrM
      nlinarith
    · -- K = -(r+1)
      have hK' : K = -(r + 1) := by subst hm1; linarith
      have habsK : |K| = r + 1 := by rw [hK']; rw [abs_of_neg (by linarith)]; ring
      have hH : s * (r + 1) - D ≤ r * |H| := by
        rw [← hrH]; have := le_abs_self (r * H); rw [hK'] at hY; linarith
      rw [habsK] at hrM
      nlinarith
  · -- K = r - 1
    have hK' : K = r - 1 := by subst hm0; linarith
    have habsK : |K| = r - 1 := by rw [hK']; exact abs_of_nonneg (by linarith)
    have hH : s * (r - 1) + D ≤ r * |H| := by
      rw [← hrH]; have := neg_abs_le (r * H); rw [hK'] at hY; linarith
    rw [habsK] at hrM
    nlinarith
  · -- K ≥ 3r - 1
    have hK' : 3 * r - 1 ≤ K := by nlinarith
    have habsK : |K| = K := abs_of_nonneg (by linarith)
    have hH : s * K + D ≤ r * |H| := by
      rw [← hrH]; have := neg_abs_le (r * H); linarith
    rw [habsK] at hrM
    nlinarith

end KD
