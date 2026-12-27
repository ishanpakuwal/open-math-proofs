import F114.Div
import F114.Bij
import F114.Binom

/-!
# Fayers' conjectures on `(s, s+t, s+2t, …)`-cores

Keith–Nath–Sellers (arXiv:2508.00074), Conjecture 1.7 (their Theorem 1.8) and Conjecture 1.14:
for coprime `s, t ≥ 1` the number of `(s, s+t, s+2t, …)`-cores is `2^(s-t) f_t(s)/t!`, with
`f_t(s) = Σ_{m=1}^t L(t,m) (s+1)^(m-1)` (rising factorial), and for `t ≥ 2` the polynomial
`f_t(s)` is divisible by `s + t + (-1)^t`.

Cores are defined by hook lengths (`IsCoreAP`, arm + leg + 1).
-/

open Finset Polynomial Fayers

namespace F114

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- the number of `(s, s+t, s+2t, …)`-cores -/
noncomputable def numCores (s t : ℕ) : ℕ := Set.ncard {l : Ptn | IsCoreAP s t l}

/-- `s f_t(s) = t! Σ_m C(t-1,m-1) C(s+m-1,m)` -/
lemma s_mul_f (s t : ℕ) :
    (s : ℤ) * (f t).eval (s : ℤ) =
      t.factorial * ∑ m ∈ Icc 1 t, ((t - 1).choose (m - 1) * (s + m - 1).choose m : ℕ) := by
  unfold f
  rw [eval_finsetSum, mul_sum]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl (fun m hm => ?_)
  rw [mem_Icc] at hm
  have e1 : (s : ℤ) * ((ascPochhammer ℤ (m - 1)).comp (X + 1)).eval (s : ℤ) =
      (s.ascFactorial m : ℤ) := by
    have := congrArg (eval (s : ℤ)) (ascPochhammer_succ_left (S := ℤ) (m - 1))
    rw [show m - 1 + 1 = m by omega, eval_mul, eval_X] at this
    rw [← this, ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial]
  rw [eval_mul, eval_natCast, mul_left_comm, e1, Nat.ascFactorial_eq_factorial_mul_choose']
  have hl := lah_mul (t := t) hm.2
  push_cast
  linear_combination ((s + m - 1 : ℕ).choose m : ℤ) * hl

/-- **Keith–Nath–Sellers, Theorem 1.8 (Fayers' Conjecture 1.7, the count)**: for coprime
`s, t ≥ 1` the number of `(s, s+t, s+2t, …)`-cores is `2^(s-t) f_t(s) / t!`. -/
theorem numCores_eq (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (hcop : Nat.Coprime s t) :
    (numCores s t : ℚ) = (2 : ℚ) ^ s / 2 ^ t * (((f t).eval (s : ℤ) : ℤ) : ℚ) / t.factorial := by
  have : NeZero s := ⟨by omega⟩
  obtain ⟨T, hT, hDT⟩ := count_D (s := s) hcop
  have hset : {l : Ptn | IsCoreAP s t l} = (T : Set Ptn) := by
    ext l; simp [hT]
  have hnum : numCores s t = T.card := by unfold numCores; rw [hset, Set.ncard_coe_finset]
  rw [card_D_eq ht hcop, card_Q, sum_powerset_apply_card (fun a => (s - a + t - 1).choose t),
    card_univ, ZMod.card] at hDT
  simp only [smul_eq_mul] at hDT
  have hk := key_identity s t hs ht
  have hf := s_mul_f s t
  -- t! 2^t s #T = s 2^s f_t(s)
  have h1 : ((t.factorial : ℤ) * 2 ^ t) * (s * T.card) = (s : ℤ) * (2 ^ s * (f t).eval (s : ℤ)) := by
    have hDT' : ((s * T.card : ℕ) : ℤ) = ((∑ x ∈ range (s + 1), s.choose x * (s - x + t - 1).choose t : ℕ) : ℤ) := by
      rw [hDT]
    push_cast at hDT'
    rw [hDT']
    have hk' : (2 ^ t * ∑ a ∈ range (s + 1), s.choose a * (s - a + t - 1).choose t : ℕ) =
        (2 ^ s * ∑ m ∈ Icc 1 t, (t - 1).choose (m - 1) * (s + m - 1).choose m : ℕ) := by
      exact_mod_cast hk
    have hk'' : ((2 : ℤ) ^ t * (∑ a ∈ range (s + 1), s.choose a * (s - a + t - 1).choose t : ℕ)) =
        2 ^ s * ((∑ m ∈ Icc 1 t, (t - 1).choose (m - 1) * (s + m - 1).choose m : ℕ) : ℤ) := by
      exact_mod_cast hk'
    push_cast at hk'' hf ⊢
    linear_combination (t.factorial : ℤ) * hk'' - (2 : ℤ) ^ s * hf
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have h2 : ((t.factorial : ℤ) * 2 ^ t) * T.card = 2 ^ s * (f t).eval (s : ℤ) := by
    apply mul_left_cancel₀ hs0; linear_combination h1
  rw [hnum]
  have h3 : ((t.factorial : ℚ) * 2 ^ t) * T.card = 2 ^ s * (((f t).eval (s : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast h2
  have hfac : (t.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero t)
  field_simp
  linear_combination h3

/-- **Fayers' Conjecture 1.14** (as stated by Keith–Nath–Sellers): for `t ≥ 2`, the polynomial
`f_t` with `#cores = 2^(s-t) f_t(s)/t!` for all `s ≥ 1` coprime to `t` is divisible by
`s + t + (-1)^t`. The polynomial is unique, and it is `f t`. -/
theorem fayers_conjecture_1_14 (t : ℕ) (ht : 2 ≤ t) (g : ℤ[X])
    (hg : ∀ s : ℕ, 1 ≤ s → Nat.Coprime s t →
      (numCores s t : ℚ) = (2 : ℚ) ^ s / 2 ^ t * ((g.eval (s : ℤ) : ℤ) : ℚ) / t.factorial) :
    g = f t ∧ (X + C ((t : ℤ) + (-1) ^ t)) ∣ g := by
  have hgf : g = f t := by
    apply eq_of_infinite_eval_eq
    have hsub : Set.range (fun k : ℕ => ((1 + k * t : ℕ) : ℤ)) ⊆
        {x | g.eval x = (f t).eval x} := by
      rintro _ ⟨k, rfl⟩
      have hcop : Nat.Coprime (1 + k * t) t := by
        exact (Nat.coprime_add_mul_right_left 1 t k).2 (Nat.coprime_one_left t)
      have e1 := hg (1 + k * t) (by omega) hcop
      have e2 := numCores_eq (1 + k * t) t (by omega) (by omega) hcop
      rw [e1] at e2
      have h2 : (2 : ℚ) ^ (1 + k * t) / 2 ^ t / t.factorial ≠ 0 := by positivity
      have : ((g.eval ((1 + k * t : ℕ) : ℤ) : ℤ) : ℚ) = (((f t).eval ((1 + k * t : ℕ) : ℤ) : ℤ) : ℚ) := by
        have e3 : (2 : ℚ) ^ (1 + k * t) / 2 ^ t / t.factorial *
            ((g.eval ((1 + k * t : ℕ) : ℤ) : ℤ) : ℚ) = (2 : ℚ) ^ (1 + k * t) / 2 ^ t / t.factorial *
            (((f t).eval ((1 + k * t : ℕ) : ℤ) : ℤ) : ℚ) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at *
          linear_combination e2
        exact mul_left_cancel₀ h2 e3
      exact_mod_cast this
    refine Set.Infinite.mono hsub (Set.infinite_range_of_injective ?_)
    intro a b h
    simp only at h
    have : 1 + a * t = 1 + b * t := by exact_mod_cast h
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < t) (by omega : a * t = b * t)
    exact this
  exact ⟨hgf, hgf ▸ f_dvd ht⟩

end F114
