import LT.TZ9
import LT.TZ2

/-! # Trace-zero local factors for GSp₄: headline statements -/

open Finset BigOperators Filter Topology

namespace TZ

variable {p : ℕ} [hp : Fact p.Prime]

lemma two_ne (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have h2 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this
  exact hp2 h2

/-- **Level one.** `F(p) = p · #{M ∈ GSp₄(F_p) : tr M = 0} / |GSp₄(F_p)|
  = p²(p⁴ - p - 1)/((p-1)²(p+1)²(p²+1))`, for every prime `p`. -/
theorem level_one_factor :
    (p : ℚ) * ((GSp4 : Finset (Matrix (Fin 4) (Fin 4) (ZMod p))).filter (fun M => M.trace = 0)).card /
      (GSp4 : Finset (Matrix (Fin 4) (Fin 4) (ZMod p))).card =
      (p : ℚ) ^ 2 * (p ^ 4 - p - 1) / (((p : ℚ) - 1) ^ 2 * (p + 1) ^ 2 * (p ^ 2 + 1)) := by
  rw [card_trace_zero, card_GSp4, ZMod.card]
  have h1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have a : (p : ℚ) - 1 ≠ 0 := by linarith
  have b : (p : ℚ) + 1 ≠ 0 := by linarith
  have c : (p : ℚ) ^ 2 + 1 ≠ 0 := by positivity
  have d : (p : ℚ) ≠ 0 := by linarith
  have e : (p : ℚ) ^ 2 - 1 = (p - 1) * (p + 1) := by ring
  have f : (p : ℚ) ^ 4 - 1 = (p - 1) * (p + 1) * (p ^ 2 + 1) := by ring
  rw [e, f]
  field_simp
  ring

/-- The formula `Fform` used for the local factor at level `ℓⁿ` has exactly the level-one counts
`N₀`, `|S|`, `|G|` of `GSp₄(F_p)` built in (odd `p`). -/
theorem Fform_counts (hp2 : p ≠ 2) (e : ℚ) :
    LT.Fform p e =
      (p : ℚ) * (((GSp4 : Finset (Matrix (Fin 4) (Fin 4) (ZMod p))).filter (fun M => M.trace = 0)).card -
          (Sset : Finset (Matrix (Fin 4) (Fin 4) (ZMod p))).card) /
        (GSp4 : Finset (Matrix (Fin 4) (Fin 4) (ZMod p))).card +
      (p : ℚ) ^ 2 * (Sset : Finset (Matrix (Fin 4) (Fin 4) (ZMod p))).card * e /
        (GSp4 : Finset (Matrix (Fin 4) (Fin 4) (ZMod p))).card := by
  rw [card_trace_zero, card_GSp4, card_Sset (two_ne hp2), ZMod.card]
  dsimp only [LT.Fform]
  have h1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have a : (p : ℚ) - 1 ≠ 0 := by linarith
  have d : (p : ℚ) ≠ 0 := by linarith
  have b : (p : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  have c : (p : ℚ) ^ 4 - 1 ≠ 0 := by
    have : (1 : ℚ) < (p : ℚ) ^ 4 := one_lt_pow₀ h1 (by norm_num)
    linarith
  field_simp

/-- Limit of the local factor, with the counts of `GSp₄(F_p)` plugged in (odd `p`). -/
theorem local_factor_limit (hp2 : p ≠ 2) :
    Tendsto (fun n => LT.Fform p (LT.Etz p n)) atTop
      (𝓝 ((p : ℚ) ^ 2 * (p ^ 5 + p ^ 4 - p ^ 2 - p - 1) /
        (((p : ℚ) - 1) ^ 2 * (p + 1) ^ 3 * (p ^ 2 + 1)))) :=
  LT.Fgsp4_lim hp2

end TZ
