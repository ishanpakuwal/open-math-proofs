import LT.Two9

open Finset BigOperators Classical

namespace LT

lemma sq_odd_sum : (∑ E : ZMod 8, (if E.val % 2 = 1 then q8N E * q8N E else 0 : ℕ)) = 70 := by decide

lemma D4 : ∀ S X : ZMod 8, S.val % 2 = 1 → ((S ^ 2 - X).val % 2 = 1 ↔ X.val % 2 = 0) := by decide

lemma S_alpha3 (k : ℕ) (s1 s2 : ZMod (2 ^ (k + 1 + 1 + 1))) (h1 : (pi8 k s1).val % 2 = 1)
    (j u : ℕ) (hδ : (s1 ^ 2 - s2 ^ 2).val = 2 ^ j * u) (hu : u % 2 = 1) (hj3 : 3 ≤ j) (hjk : j ≤ k) :
    ∑ x : ZMod (2 ^ (k + 1 + 1 + 1)), (if (s1 ^ 2 - x).val % 2 = 1 then
        (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) * Qcnt (2 ^ (k + 1 + 1 + 1)) (x - (s1 ^ 2 - s2 ^ 2)) else 0) =
      32 ^ (k + 1 + 1 + 1) * f2 j - 2 ^ k * (4 ^ (k + 1 + 1) * 4 ^ (k + 1 + 1)) * 70 := by
  set δ := s1 ^ 2 - s2 ^ 2 with hδdef
  have hδ8 : pi8 k δ = 0 := by
    rw [← ZMod.val_eq_zero, pi8_val, hδ]
    obtain ⟨c, rfl⟩ : ∃ c, j = c + 3 := ⟨j - 3, by omega⟩
    rw [show 2 ^ (c + 3) * u = 8 * (2 ^ c * u) by ring]; simp
  have hp : ∀ x : ZMod (2 ^ (k + 1 + 1 + 1)), (if (s1 ^ 2 - x).val % 2 = 1 then
        (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) * Qcnt (2 ^ (k + 1 + 1 + 1)) (x - δ) else 0) =
      (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) * Qcnt (2 ^ (k + 1 + 1 + 1)) (x - δ) -
      (fun E : ZMod 8 => 4 ^ (k + 1 + 1) * 4 ^ (k + 1 + 1) *
        ((if E.val % 2 = 1 then q8N E * q8N E else 0 : ℕ) : ℚ)) (pi8 k x) := by
    intro x
    beta_reduce
    have hc : (s1 ^ 2 - x).val % 2 = 1 ↔ (pi8 k x).val % 2 = 0 := by
      rw [← D4 _ _ h1, ← map_pow, ← map_sub, pi8_mod2]
    by_cases h : (s1 ^ 2 - x).val % 2 = 1
    · rw [if_pos h, if_neg (by have := hc.mp h; omega)]; simp
    · have hx : (pi8 k x).val % 2 = 1 := by
        have : ¬ (pi8 k x).val % 2 = 0 := fun h' => h (hc.mpr h'); omega
      rw [if_neg h, if_pos hx]
      have hx4 : x.val % 4 ≠ 0 := by rw [← pi8_mod4]; omega
      have hxd : pi8 k (x - δ) = pi8 k x := by rw [map_sub, hδ8, sub_zero]
      have hxd4 : (x - δ).val % 4 ≠ 0 := by rw [← pi8_mod4, hxd, pi8_mod4]; exact hx4
      rw [Qclass k x hx4, Qclass k _ hxd4, hxd, q8_eq]; push_cast; ring
  rw [Finset.sum_congr rfl (fun x _ => hp x), Finset.sum_sub_distrib]
  rw [fib8 k (fun E : ZMod 8 => 4 ^ (k + 1 + 1) * 4 ^ (k + 1 + 1) *
        ((if E.val % 2 = 1 then q8N E * q8N E else 0 : ℕ) : ℚ))]
  rw [← Finset.mul_sum, ← Nat.cast_sum, sq_odd_sum]
  have hR := Rform k j u δ hδ hu hjk
  unfold R2 at hR
  rw [hR]; push_cast; ring

lemma pv2_double {m : ℤ} (hm : m ≠ 0) : padicValInt 2 (2 * m) = padicValInt 2 m + 1 := by
  rw [mul_comm]; exact_mod_cast padicValInt_mul_eq_succ (p := 2) m hm

lemma par_cast (k : ℕ) (z : ℤ) : (pi8 k (z : ZMod (2 ^ (k + 1 + 1 + 1)))).val % 2 = 1 ↔ ¬ (2 : ℤ) ∣ z := by
  rw [pi8_mod2, ← unit_two (by omega), isUnit_iff_cast (p := 2) (by omega), map_intCast, ne_eq,
    ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl

lemma par_cast0 (k : ℕ) (z : ℤ) : (pi8 k (z : ZMod (2 ^ (k + 1 + 1 + 1)))).val % 2 = 0 ↔ (2 : ℤ) ∣ z := by
  have := par_cast k z; constructor
  · intro h; by_contra h'; have := this.mpr h'; omega
  · intro h; by_contra h'
    have h3 : (pi8 k (z : ZMod (2 ^ (k + 1 + 1 + 1)))).val % 2 = 1 := by omega
    exact (this.mp h3) h

/-- α = 1 part: s₁ odd, s₂ even -/
lemma two_alpha1 (k : ℕ) (s1 s2 : ℤ) (h1 : ¬ (2 : ℤ) ∣ s1) (h2 : (2 : ℤ) ∣ s2) :
    Ssum 2 (k + 1 + 1 + 1) (2 * s1) (2 * s2) / (2 : ℚ) ^ (5 * (k + 1 + 1 + 1) - 5) = 15 := by
  unfold Ssum
  push_cast
  rw [S_reduce (by omega), S_alpha1 k _ _ ((par_cast k s1).mpr h1) ((par_cast0 k s2).mpr h2)]
  rw [show 5 * (k + 1 + 1 + 1) - 5 = 5 * k + 10 by omega]
  rw [show (8 : ℚ) = 2 ^ 3 by norm_num, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
  field_simp
  rw [show (960 : ℚ) = 15 * 2 ^ 6 by norm_num,
    show 5 * k + 10 = (3 * k + 2 * (k + 1 + 1)) + 6 by ring, pow_add]
  ring

end LT
