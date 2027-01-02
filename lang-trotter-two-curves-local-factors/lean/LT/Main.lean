import LT.Top

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

/-- S(t₁,t₂;p^K) = Σ_{u unit} m(t₁,u) m(t₂,u) (paper eq. (4)) -/
noncomputable def Ssum (p K : ℕ) [Fact p.Prime] (t1 t2 : ℤ) : ℚ :=
  ∑ u : (ZMod (p ^ K))ˣ, (mcnt (p ^ K) (t1 : ZMod (p ^ K)) u : ℚ) * mcnt (p ^ K) (t2 : ZMod (p ^ K)) u

/-- α = max(ν(t₁+t₂), ν(t₁−t₂)) -/
noncomputable def alpha (p : ℕ) (t1 t2 : ℤ) : ℕ := max (padicValInt p (t1 + t2)) (padicValInt p (t1 - t2))

lemma decomp {a : ℤ} (ha : a ≠ 0) : ∃ A : ℤ, a = (p : ℤ) ^ padicValInt p a * A ∧ ¬ (p : ℤ) ∣ A := by
  obtain ⟨A, hA⟩ := padicValInt_dvd (p := p) a
  refine ⟨A, hA, fun hd => ?_⟩
  have h' : (p : ℤ) ^ (padicValInt p a + 1) ∣ (p : ℤ) ^ padicValInt p a * A := by
    rw [pow_succ]; exact mul_dvd_mul_left _ hd
  have : (p : ℤ) ^ (padicValInt p a + 1) ∣ a := by
    convert h' using 1
  rcases (padicValInt_dvd_iff _ _).mp this with h | h
  · exact ha h
  · omega

lemma val_pow_mul {K α : ℕ} (hαK : α < K) (y : ZMod (p ^ K))
    (hy : ((y.val : ℕ) : ZMod p) ≠ 0) :
    ∃ w : ℕ, ((p : ZMod (p ^ K)) ^ α * y).val = p ^ α * w ∧ ((w : ℕ) : ZMod p) ≠ 0 := by
  refine ⟨y.val % p ^ (K - α), ?_, ?_⟩
  · have : (p : ZMod (p ^ K)) ^ α * y = ((p ^ α * y.val : ℕ) : ZMod (p ^ K)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    have hsplit : p ^ α * p ^ (K - α) = p ^ K := by rw [← pow_add]; congr 1; omega
    have e := Nat.mul_mod_mul_left (p ^ α) y.val (p ^ (K - α))
    rw [hsplit] at e
    rw [this, ZMod.val_natCast, e]
  · rw [modN_cast (dvd_pow_self p (by omega : K - α ≠ 0))]; exact hy

lemma castHom_val {K : ℕ} (hK : K ≠ 0) (y : ZMod (p ^ K)) :
    ((y.val : ℕ) : ZMod p) = ZMod.castHom (dvd_pow_self p hK) (ZMod p) y := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

variable (hp2 : p ≠ 2)
include hp2

/-- **Akbary–Parks Conjecture 1.9 / 7.1, odd primes**, from the local count formula. -/
theorem akbary_parks_odd (G : GekelerHyp p) (t1 t2 : ℤ) (h1 : ¬ (p : ℤ) ∣ t1)
    (h2 : ¬ (p : ℤ) ∣ t2) (hne1 : t1 ≠ t2) (hne2 : t1 ≠ -t2) (K : ℕ)
    (hK : alpha p t1 t2 + 1 ≤ K) :
    Ssum p K t1 t2 / (p : ℚ) ^ (5 * K - 5) =
      if alpha p t1 t2 = 0 then (p : ℚ) ^ 2 * (p ^ 3 - p ^ 2 - 2 * p - 2)
      else ((p : ℚ) ^ 2 * (p ^ 4 - 2 * p ^ 2 - 3 * p - 1)
        - (p : ℚ) ^ ((2 : ℤ) - 2 * (alpha p t1 t2 : ℤ)) * (p ^ 2 + p + 1)) / (p + 1) := by
  have hK0 : K ≠ 0 := by omega
  have hK1 : 1 ≤ K := by omega
  set N := p ^ K with hN
  -- inverse of 2
  have hcop : Nat.Coprime 2 N := by
    rw [hN]; apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm hp2)
  set i2 : ZMod N := (((ZMod.unitOfCoprime 2 hcop)⁻¹ : (ZMod N)ˣ) : ZMod N) with hi2
  have h2i : (2 : ZMod N) * i2 = 1 := by
    have := (ZMod.unitOfCoprime 2 hcop).mul_inv
    rw [ZMod.coe_unitOfCoprime] at this
    simpa [hi2] using this
  set c1 : ZMod N := ((t1 : ZMod N) * i2) ^ 2
  set c2 : ZMod N := ((t2 : ZMod N) * i2) ^ 2
  set φ := ZMod.castHom (dvd_pow_self p hK0) (ZMod p)
  have hS : Ssum p K t1 t2 = (p : ℚ) ^ (4 * K) * SX p K (c1 - c2).val (φ c1) := by
    unfold Ssum
    simp_rw [mcnt_eq_Qcnt (p ^ K) i2 h2i]
    exact Ssum_Q hK1 G c1 c2
  have hφ2 : φ i2 ≠ 0 := by
    intro h; have := congrArg φ h2i; rw [map_mul, h, mul_zero, map_one] at this
    exact zero_ne_one this
  have hφt : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → φ (t : ZMod N) ≠ 0 := by
    intro t ht; rw [map_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ht
  have hc0 : φ c1 ≠ 0 := by
    simp only [c1, map_pow, map_mul]; exact pow_ne_zero _ (mul_ne_zero (hφt t1 h1) hφ2)
  have hcsq : IsSquare (φ c1) := by
    simp only [c1, map_pow]; exact ⟨_, sq _⟩
  have hdel : ((((c1 - c2).val : ℕ)) : ZMod p) = φ c1 - φ c2 := by
    rw [castHom_val hK0, map_sub]
  have hc2 : φ c1 - (((c1 - c2).val : ℕ) : ZMod p) = φ c2 := by rw [hdel]; ring
  have hc20 : φ c2 ≠ 0 := by
    simp only [c2, map_pow, map_mul]; exact pow_ne_zero _ (mul_ne_zero (hφt t2 h2) hφ2)
  have hc2sq : IsSquare (φ c2) := by
    simp only [c2, map_pow]; exact ⟨_, sq _⟩
  -- structure of δ
  have hs : t1 + t2 ≠ 0 := by intro h; exact hne2 (by linarith)
  have hd : t1 - t2 ≠ 0 := sub_ne_zero.mpr hne1
  obtain ⟨B, hB, hBp⟩ := decomp (p := p) hs
  obtain ⟨A, hA, hAp⟩ := decomp (p := p) hd
  set b := padicValInt p (t1 + t2)
  set a := padicValInt p (t1 - t2)
  have hmin : a = 0 ∨ b = 0 := by
    by_contra hc; push_neg at hc
    have ha : (p : ℤ) ∣ t1 - t2 := by
      rw [hA]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hc.1) _
    have hb : (p : ℤ) ∣ t1 + t2 := by
      rw [hB]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hc.2) _
    have h2t : (p : ℤ) ∣ 2 * t1 := by
      have := dvd_add ha hb; rw [show t1 - t2 + (t1 + t2) = 2 * t1 by ring] at this; exact this
    rcases (Int.Prime.dvd_mul' hp.out h2t) with h | h
    · have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h
      have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      omega
    · exact h1 h
  have hα : alpha p t1 t2 = a + b := by
    show max b a = a + b
    rcases hmin with h | h <;> rw [h] <;> simp
  have hδ : c1 - c2 = (p : ZMod N) ^ (a + b) * ((A : ZMod N) * (B : ZMod N) * i2 ^ 2) := by
    have : ((t1 : ZMod N) - t2) * (t1 + t2) = (p : ZMod N) ^ (a + b) * ((A : ZMod N) * B) := by
      have e1 : ((t1 - t2 : ℤ) : ZMod N) = ((p : ℤ) ^ a * A : ℤ) := by rw [← hA]
      have e2 : ((t1 + t2 : ℤ) : ZMod N) = ((p : ℤ) ^ b * B : ℤ) := by rw [← hB]
      push_cast at e1 e2; rw [e1, e2]; ring
    calc c1 - c2 = ((t1 : ZMod N) - t2) * (t1 + t2) * i2 ^ 2 := by simp only [c1, c2]; ring
      _ = _ := by rw [this]; ring
  have hyu : φ ((A : ZMod N) * (B : ZMod N) * i2 ^ 2) ≠ 0 := by
    rw [map_mul, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (hφt A hAp) (hφt B hBp)) (pow_ne_zero _ hφ2)
  have hpow : (p : ℚ) ^ (4 * K) / p ^ (5 * K - 5) = p ^ 5 / p ^ K := by
    have h0 : (p : ℚ) ≠ 0 := pQ
    rw [div_eq_div_iff (pow_ne_zero _ h0) (pow_ne_zero _ h0), ← pow_add, ← pow_add]
    congr 1; omega
  rw [hS, mul_div_right_comm, hpow]
  by_cases h0 : a + b = 0
  · rw [hα, if_pos h0]
    rw [h0, pow_zero, one_mul] at hδ
    obtain ⟨k, hk⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have hval0 : (((c1 - c2).val : ℕ) : ZMod p) ≠ 0 := by
      rw [castHom_val hK0, hδ]; exact hyu
    have hle : (c1 - c2).val ≤ p ^ (k + 1) := by
      rw [← hk]; exact (ZMod.val_lt _).le
    have := core_alpha0 hp2 k (c1 - c2).val (φ c1) hc0 hcsq (by rw [hc2]; exact hc20)
      (by rw [hc2]; exact hc2sq) hle hval0
    rw [← hk] at this
    rw [this]
  · rw [hα, if_neg h0]
    obtain ⟨w, hw, hw0⟩ := val_pow_mul (p := p) (K := K) (α := a + b) (by rw [← hα]; omega) _
      (by rw [castHom_val hK0]; exact hyu)
    rw [← hδ] at hw
    have hle : p ^ (a + b) * w ≤ p ^ K := by rw [← hw]; exact (ZMod.val_lt _).le
    have := core_alpha hp2 (a + b) K w (by omega) (by rw [← hα]; exact hK) (φ c1) hc0 hcsq
      (by rw [← hw, hc2]; exact hc20) (by rw [← hw, hc2]; exact hc2sq) hw0 hle
    rw [hw, this]
    have h0' : (p : ℚ) ≠ 0 := pQ
    have hz : (p : ℚ) ^ ((2 : ℤ) - 2 * ((a + b : ℕ) : ℤ)) = p ^ 2 / ((p : ℚ) ^ (a + b)) ^ 2 := by
      rw [zpow_sub₀ h0', show (2 : ℤ) * ((a + b : ℕ) : ℤ) = ((2 * (a + b) : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul, mul_comm]
    rw [hz]

end LT
