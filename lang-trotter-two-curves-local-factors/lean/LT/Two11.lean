import LT.Two10

open Finset BigOperators Classical

namespace LT

lemma Ssum_comm (p K : ℕ) [Fact p.Prime] (t1 t2 : ℤ) : Ssum p K t1 t2 = Ssum p K t2 t1 := by
  unfold Ssum; apply Finset.sum_congr rfl; intro u _; ring

lemma pv2_odd {m : ℤ} (hm : ¬ (2 : ℤ) ∣ m) : padicValInt 2 m = 0 :=
  padicValInt.eq_zero_of_not_dvd (by exact_mod_cast hm)

lemma alpha_one (s1 s2 : ℤ) (h1 : ¬ (2 : ℤ) ∣ s1 + s2) (h2 : ¬ (2 : ℤ) ∣ s1 - s2) :
    alpha 2 (2 * s1) (2 * s2) = 1 := by
  unfold alpha
  rw [show 2 * s1 + 2 * s2 = 2 * (s1 + s2) by ring, show 2 * s1 - 2 * s2 = 2 * (s1 - s2) by ring,
    pv2_double (by rintro h; rw [h] at h1; simp at h1), pv2_double (by rintro h; rw [h] at h2; simp at h2),
    pv2_odd h1, pv2_odd h2]
  rfl

/-- **Akbary–Parks Conjecture 1.9, ℓ = 2.** With 2 ∣ t₁, t₂ and 4 not dividing both. -/
theorem akbary_parks_two (t1 t2 : ℤ) (h1 : (2 : ℤ) ∣ t1) (h2 : (2 : ℤ) ∣ t2)
    (h4 : ¬ ((4 : ℤ) ∣ t1 ∧ (4 : ℤ) ∣ t2)) (hne1 : t1 ≠ t2) (hne2 : t1 ≠ -t2) (K : ℕ)
    (hK : alpha 2 t1 t2 + 3 ≤ K) :
    Ssum 2 K t1 t2 / (2 : ℚ) ^ (5 * K - 5) =
      if alpha 2 t1 t2 = 1 then 15
      else 103 / 6 - 7 / (3 * (2 : ℚ) ^ (2 * alpha 2 t1 t2 - 3)) := by
  obtain ⟨s1, rfl⟩ := h1
  obtain ⟨s2, rfl⟩ := h2
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 + 1 + 1 := ⟨K - 3, by omega⟩
  by_cases e1 : (2 : ℤ) ∣ s1 <;> by_cases e2 : (2 : ℤ) ∣ s2
  · exfalso; apply h4; obtain ⟨a, ha⟩ := e1; obtain ⟨b, hb⟩ := e2
    exact ⟨⟨a, by rw [ha]; ring⟩, ⟨b, by rw [hb]; ring⟩⟩
  · have hα := alpha_one s1 s2 (by omega) (by omega)
    rw [hα, if_pos rfl, Ssum_comm]; exact two_alpha1 k s2 s1 e2 e1
  · have hα := alpha_one s1 s2 (by omega) (by omega)
    rw [hα, if_pos rfl]; exact two_alpha1 k s1 s2 e1 e2
  · -- both odd
    have hp0 : s1 + s2 ≠ 0 := fun h => hne2 (by linear_combination 2 * h)
    have hm0 : s1 - s2 ≠ 0 := fun h => hne1 (by linear_combination 2 * h)
    obtain ⟨B, hB, hBo⟩ := decomp (p := 2) hp0
    obtain ⟨C, hC, hCo⟩ := decomp (p := 2) hm0
    set a := padicValInt 2 (s1 + s2) with ha
    set b := padicValInt 2 (s1 - s2) with hb
    clear_value a b
    push_cast at hB hC hBo hCo
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h] at hB; simp at hB; exfalso; apply hBo; rw [← hB]; omega
      · exact h
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h] at hC; simp at hC; exfalso; apply hCo; rw [← hC]; omega
      · exact h
    have hnot : ¬ (2 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨h2a, h2b⟩
      have d1 : (4 : ℤ) ∣ s1 + s2 := ⟨2 ^ (a - 2) * B, by
        rw [hB]; conv_lhs => rw [show a = (a - 2) + 2 by omega]
        rw [pow_add]; ring⟩
      have d2 : (4 : ℤ) ∣ s1 - s2 := ⟨2 ^ (b - 2) * C, by
        rw [hC]; conv_lhs => rw [show b = (b - 2) + 2 by omega]
        rw [pow_add]; ring⟩
      omega
    have hnot1 : ¬ (a = 1 ∧ b = 1) := by
      rintro ⟨h1a, h1b⟩
      rw [h1a] at hB; rw [h1b] at hC
      simp at hB hC
      omega
    have hα : alpha 2 (2 * s1) (2 * s2) = a + b := by
      unfold alpha
      rw [show 2 * s1 + 2 * s2 = 2 * (s1 + s2) by ring, show 2 * s1 - 2 * s2 = 2 * (s1 - s2) by ring,
        pv2_double hp0, pv2_double hm0, ← ha, ← hb]
      omega
    rw [hα, if_neg (by omega)]
    -- the shift δ
    set N := 2 ^ (k + 1 + 1 + 1)
    have hint : s1 ^ 2 - s2 ^ 2 = 2 ^ (a + b) * (B * C) := by
      rw [show s1 ^ 2 - s2 ^ 2 = (s1 + s2) * (s1 - s2) by ring, hB, hC, pow_add]; ring
    have hδz : ((s1 : ZMod N)) ^ 2 - (s2 : ZMod N) ^ 2 =
        ((2 : ℕ) : ZMod N) ^ (a + b) * ((B * C : ℤ) : ZMod N) := by
      have := congrArg (fun z : ℤ => (z : ZMod N)) hint
      push_cast at this ⊢; exact this
    have hBC : ¬ (2 : ℤ) ∣ B * C := by
      intro h; rcases (Int.prime_two.dvd_mul).mp h with h' | h'
      · exact hBo h'
      · exact hCo h'
    have hy : ((((B * C : ℤ) : ZMod N)).val : ZMod 2) ≠ 0 := by
      rw [castHom_val (p := 2) (by omega), map_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hBC
    have hK' : a + b + 3 ≤ k + 1 + 1 + 1 := by rw [← hα]; exact hK
    obtain ⟨w, hw, hw2⟩ := val_pow_mul (p := 2) (K := k + 1 + 1 + 1) (α := a + b) (by omega) _ hy
    rw [← hδz] at hw
    have hwo : w % 2 = 1 := by
      have : ¬ 2 ∣ w := by
        intro h; apply hw2; rw [ZMod.natCast_eq_zero_iff]; exact h
      omega
    unfold Ssum
    push_cast
    rw [S_reduce (by omega), S_alpha3 k _ _ ((par_cast k s1).mpr e1) (a + b) w hw hwo (by omega) (by omega)]
    obtain ⟨c, hc⟩ : ∃ c, a + b = c + 3 := ⟨a + b - 3, by omega⟩
    rw [hc, f2, if_neg (by omega), show 5 * (k + 1 + 1 + 1) - 5 = 5 * k + 10 by omega,
      show 2 * (c + 3) - 3 = 2 * c + 3 by omega]
    have hq : ∀ b e : ℕ, ((2 : ℚ) ^ b) ^ e = ((2 : ℚ) ^ e) ^ b := by
      intro b e; rw [← pow_mul, ← pow_mul, mul_comm]
    rw [show (32 : ℚ) = 2 ^ 5 by norm_num, show (4 : ℚ) = 2 ^ 2 by norm_num, hq 5, hq 2, hq 2]
    field_simp
    ring

end LT

#print axioms LT.akbary_parks_two
