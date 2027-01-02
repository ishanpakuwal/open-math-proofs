import LT.Val

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def rho (p K n : ℕ) : ℚ := lam p - eps p K n

/-- the sum over u units, in x = c₁ - u coordinates -/
noncomputable def SX (p K δ : ℕ) (c : ZMod p) : ℚ :=
  ∑ n ∈ range (p ^ K), (if (n : ZMod p) ≠ c then rho p K n * rho p K (sb (p ^ K) n δ) else 0)

variable (hp2 : p ≠ 2)
include hp2

lemma E0_sq {c : ZMod p} (h : IsSquare c) : E0 c = 0 := by simp [E0, h]

lemma SX_eq (k δ : ℕ) (c : ZMod p) (hc0 : c ≠ 0) (hcsq : IsSquare c)
    (hc2 : c - (δ : ZMod p) ≠ 0) (hc2sq : IsSquare (c - (δ : ZMod p))) (hδ : δ ≤ p ^ (k + 1)) :
    SX p (k + 1) δ c = ((p : ℚ) ^ (k + 1) - p ^ (k + 1) / p) * lam p ^ 2
      - 2 * lam p * (p ^ (k + 1) / p) + Csum p (k + 1) δ := by
  have hall : ∑ n ∈ range (p ^ (k + 1)), rho p (k + 1) n * rho p (k + 1) (sb (p ^ (k + 1)) n δ) =
      (p : ℚ) ^ (k + 1) * lam p ^ 2 - lam p * Esum p (k + 1) - lam p * Esum p (k + 1)
        + Csum p (k + 1) δ := by
    have hE' : ∑ n ∈ range (p ^ (k + 1)), eps p (k + 1) (sb (p ^ (k + 1)) n δ) = Esum p (k + 1) := by
      have := sum_shift (N := p ^ (k + 1)) (δ := δ) (by have := pos (p := p); positivity) hδ
        (fun _ m => eps p (k + 1) m)
      rw [Esum]; simpa using this
    unfold rho Csum
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hE', Esum]
    push_cast; ring
  have hsplit : ∑ n ∈ range (p ^ (k + 1)), rho p (k + 1) n * rho p (k + 1) (sb (p ^ (k + 1)) n δ) =
      SX p (k + 1) δ c + ∑ n ∈ range (p ^ (k + 1)),
        (if (n : ZMod p) ≠ 0 then (if (n : ZMod p) = c then lam p ^ 2 else 0) else 0) := by
    unfold SX; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _
    by_cases h : (n : ZMod p) = c
    · have hn0 : (n : ZMod p) ≠ 0 := by rw [h]; exact hc0
      have hsb : ((sb (p ^ (k + 1)) n δ : ℕ) : ZMod p) = c - (δ : ZMod p) := by
        rw [sb_cast (dvd_pow_self p (Nat.succ_ne_zero k)) hδ, h]
      simp only [rho]
      rw [eps_unit' (by omega) hn0, eps_unit' (by omega) (by rw [hsb]; exact hc2), hsb, h,
        E0_sq hp2 hcsq, E0_sq hp2 hc2sq]
      simp [hc0]; ring
    · simp [h]
  have hcount : ∑ n ∈ range (p ^ (k + 1)),
      (if (n : ZMod p) ≠ 0 then (if (n : ZMod p) = c then lam p ^ 2 else 0) else 0) =
      p ^ k * lam p ^ 2 := by
    rw [units_zmod k (fun x => if x = c then lam p ^ 2 else 0)]
    congr 1
    have : ∀ x : ZMod p, (if x ≠ 0 then (if x = c then lam p ^ 2 else 0) else 0) =
        (if x = c then lam p ^ 2 else 0) := by
      intro x; by_cases h : x = c
      · subst h; simp [hc0]
      · simp [h]
    simp_rw [this]; simp
  rw [hsplit, hcount, Esum_val hp2] at hall
  have h0 : (p : ℚ) ≠ 0 := pQ
  have : (p : ℚ) ^ k = p ^ (k + 1) / p := by field_simp; ring
  rw [this] at hall
  linarith

/-- main theorem at the level of residues: α = 0 -/
theorem core_alpha0 (k δ : ℕ) (c : ZMod p) (hc0 : c ≠ 0) (hcsq : IsSquare c)
    (hc2 : c - (δ : ZMod p) ≠ 0) (hc2sq : IsSquare (c - (δ : ZMod p))) (hδ : δ ≤ p ^ (k + 1))
    (hδ0 : (δ : ZMod p) ≠ 0) :
    (p : ℚ) ^ 5 / p ^ (k + 1) * SX p (k + 1) δ c = p ^ 2 * (p ^ 3 - p ^ 2 - 2 * p - 2) := by
  rw [SX_eq hp2 k δ c hc0 hcsq hc2 hc2sq hδ, C0val hp2 k δ hδ0 hδ]
  have h0 : (p : ℚ) ≠ 0 := pQ
  unfold lam; field_simp; ring

/-- main theorem at the level of residues: α ≥ 1 -/
theorem core_alpha (α K w : ℕ) (hα : 1 ≤ α) (hK : α + 1 ≤ K) (c : ZMod p) (hc0 : c ≠ 0)
    (hcsq : IsSquare c) (hc2 : c - ((p ^ α * w : ℕ) : ZMod p) ≠ 0)
    (hc2sq : IsSquare (c - ((p ^ α * w : ℕ) : ZMod p))) (hw : (w : ZMod p) ≠ 0)
    (hδ : p ^ α * w ≤ p ^ K) :
    (p : ℚ) ^ 5 / p ^ K * SX p K (p ^ α * w) c =
      ((p : ℚ) ^ 2 * (p ^ 4 - 2 * p ^ 2 - 3 * p - 1) - (p : ℚ) ^ 2 / ((p : ℚ) ^ α) ^ 2 * (p ^ 2 + p + 1))
        / (p + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [SX_eq hp2 k _ c hc0 hcsq hc2 hc2sq hδ, Cval hp2 α hα (k + 1) hK w hw hδ]
  have h0 : (p : ℚ) ≠ 0 := pQ
  have hp1 : (p : ℚ) + 1 ≠ 0 := by have := (pos (p := p)); positivity
  unfold cc lam; field_simp; ring

end LT
