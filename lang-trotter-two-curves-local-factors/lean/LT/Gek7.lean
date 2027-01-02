import LT.Gek6
import LT.Main

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

variable (hp2 : p ≠ 2)
include hp2

lemma gek_nonunit (k : ℕ) (d : ZMod (p ^ (k + 1 + 1))) (hd : pi (k + 1) d = 0)
    (IH : ∀ d' : ZMod (p ^ k), (Qcnt (p ^ k) d' : ℚ) = (p : ℚ) ^ (2 * k) * rho p k d'.val) :
    (Qcnt (p ^ (k + 1 + 1)) d : ℚ) = (p : ℚ) ^ (2 * (k + 1 + 1)) * rho p (k + 1 + 1) d.val := by
  rw [Q_decomp hp2 (k + 1) d, T_nonunit k d hd, hd, chi_zero]
  have h0 : (p : ℚ) ≠ 0 := pQ
  have hdiv : p ∣ d.val := by
    rw [pi_eq_val, ZMod.natCast_eq_zero_iff] at hd; exact hd
  obtain ⟨y, hy⟩ := hdiv
  have hdlt : d.val < p ^ (k + 1 + 1) := ZMod.val_lt d
  by_cases h : p ^ 2 ∣ d.val
  · rw [if_pos h]
    obtain ⟨m, hm⟩ := h
    have hm2 : d.val / p ^ 2 = m := by
      rw [hm, Nat.mul_div_cancel_left _ (by have := hp.out.pos; positivity)]
    have hmlt : m < p ^ k := by
      have e : p ^ 2 * p ^ k = p ^ (k + 1 + 1) := by rw [← pow_add, add_comm]
      have : p ^ 2 * m < p ^ 2 * p ^ k := by
        rw [← hm, e]; exact hdlt
      exact Nat.lt_of_mul_lt_mul_left this
    rw [hm2, IH, ZMod.val_natCast, Nat.mod_eq_of_lt hmlt, rho, rho, hm,
      show p ^ 2 * m = p * (p * m) by ring, eps_two']
    unfold lam; field_simp; ring
  · rw [if_neg h]
    have hy0 : (y : ZMod p) ≠ 0 := by
      intro h'; apply h; rw [ZMod.natCast_eq_zero_iff] at h'; obtain ⟨c, hc⟩ := h'
      exact ⟨c, by rw [hy, hc]; ring⟩
    rw [rho, hy, eps_one' (by omega) hy0]
    unfold lam; field_simp; ring

theorem gekeler_all : ∀ K : ℕ, ∀ d : ZMod (p ^ K),
    (Qcnt (p ^ K) d : ℚ) = (p : ℚ) ^ (2 * K) * rho p K d.val := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K IH =>
    intro d
    rcases K with _ | K
    · rw [Qcnt_zero]; simp [rho, eps, lam]
    · by_cases hd : pi K d = 0
      · rcases K with _ | k
        · exact gek_one hp2 d hd
        · exact gek_nonunit hp2 k d hd (IH k (by omega))
      · exact gek_unit hp2 K d hd

theorem gekeler_hyp : GekelerHyp p := fun K _ d => gekeler_all hp2 K d

/-- **Akbary–Parks Conjecture 1.9 / 7.1 for odd primes**, with no hypotheses:
the local count formula is proved above (`gekeler_all`). -/
theorem akbary_parks_odd_complete (t1 t2 : ℤ) (h1 : ¬ (p : ℤ) ∣ t1)
    (h2 : ¬ (p : ℤ) ∣ t2) (hne1 : t1 ≠ t2) (hne2 : t1 ≠ -t2) (K : ℕ)
    (hK : alpha p t1 t2 + 1 ≤ K) :
    Ssum p K t1 t2 / (p : ℚ) ^ (5 * K - 5) =
      if alpha p t1 t2 = 0 then (p : ℚ) ^ 2 * (p ^ 3 - p ^ 2 - 2 * p - 2)
      else ((p : ℚ) ^ 2 * (p ^ 4 - 2 * p ^ 2 - 3 * p - 1)
        - (p : ℚ) ^ ((2 : ℤ) - 2 * (alpha p t1 t2 : ℤ)) * (p ^ 2 + p + 1)) / (p + 1) :=
  akbary_parks_odd hp2 (gekeler_hyp hp2) t1 t2 h1 h2 hne1 hne2 K hK

end LT

#print axioms LT.akbary_parks_odd_complete
