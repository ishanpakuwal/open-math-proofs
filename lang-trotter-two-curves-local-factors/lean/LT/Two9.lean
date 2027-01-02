import LT.Two8

open Finset BigOperators Classical

namespace LT

lemma mcnt_two (N : ℕ) [NeZero N] (s u : ZMod N) : mcnt N (2 * s) u = Qcnt N (s ^ 2 - u) := by
  unfold mcnt Qcnt
  have h2s : s + s = 2 * s := by ring
  symm
  refine Finset.card_bij' (fun v _ => !![s + v.1, v.2.1; v.2.2, s - v.1])
    (fun A _ => (A 0 0 - s, A 0 1, A 1 0)) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    constructor
    · rw [Matrix.trace_fin_two]; simp; ring
    · rw [Matrix.det_fin_two_of]; linear_combination -hv
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    obtain ⟨ht, hd⟩ := hA
    rw [Matrix.trace_fin_two] at ht
    rw [Matrix.det_fin_two] at hd
    have : A 1 1 = s + s - A 0 0 := by rw [h2s]; linear_combination ht
    rw [this] at hd
    linear_combination -hd
  · intro v _; simp
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    obtain ⟨ht, _⟩ := hA
    rw [Matrix.trace_fin_two] at ht
    ext i j; fin_cases i <;> fin_cases j <;> simp
    linear_combination -ht

lemma unit_two {K : ℕ} (hK : 1 ≤ K) (y : ZMod (2 ^ K)) : IsUnit y ↔ y.val % 2 = 1 := by
  rw [isUnit_iff_cast (p := 2) hK, ZMod.castHom_apply, ZMod.cast_eq_val, ne_eq,
    ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  omega

lemma S_reduce {K : ℕ} (hK : 1 ≤ K) (s1 s2 : ZMod (2 ^ K)) :
    ∑ u : (ZMod (2 ^ K))ˣ, (mcnt (2 ^ K) (2 * s1) u : ℚ) * mcnt (2 ^ K) (2 * s2) u =
      ∑ x : ZMod (2 ^ K), (if (s1 ^ 2 - x).val % 2 = 1 then
        (Qcnt (2 ^ K) x : ℚ) * Qcnt (2 ^ K) (x - (s1 ^ 2 - s2 ^ 2)) else 0) := by
  simp_rw [mcnt_two]
  rw [sum_units_filter (2 ^ K) (fun x => (Qcnt (2 ^ K) (s1 ^ 2 - x) : ℚ) * Qcnt (2 ^ K) (s2 ^ 2 - x))]
  refine Fintype.sum_equiv (Equiv.subLeft (s1 ^ 2)) _ _ (fun x => ?_)
  simp only [Equiv.subLeft_apply, unit_two hK, sub_sub_cancel]
  congr 2; ring

/-- the α = 1 class sum -/
lemma ev_a1 : ∀ S1 S2 : ZMod 8, S1.val % 2 = 1 → S2.val % 2 = 0 →
    (∑ A : ZMod 8, ∑ B : ZMod 8, ∑ C : ZMod 8,
      (if (S1 ^ 2 - (A ^ 2 + B * C)).val % 2 = 1 then q8N (A ^ 2 + B * C - (S1 ^ 2 - S2 ^ 2)) else 0 : ℕ)) = 960 := by
  decide +kernel

lemma D3 : ∀ S1 S2 X : ZMod 8, S1.val % 2 = 1 → S2.val % 2 = 0 → (S1 ^ 2 - X).val % 2 = 1 →
    (X - (S1 ^ 2 - S2 ^ 2)).val % 4 ≠ 0 := by decide

lemma S_alpha1 (k : ℕ) (s1 s2 : ZMod (2 ^ (k + 1 + 1 + 1))) (h1 : (pi8 k s1).val % 2 = 1)
    (h2 : (pi8 k s2).val % 2 = 0) :
    ∑ x : ZMod (2 ^ (k + 1 + 1 + 1)), (if (s1 ^ 2 - x).val % 2 = 1 then
        (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) * Qcnt (2 ^ (k + 1 + 1 + 1)) (x - (s1 ^ 2 - s2 ^ 2)) else 0) =
      8 ^ k * 4 ^ (k + 1 + 1) * 960 := by
  have hp : ∀ x : ZMod (2 ^ (k + 1 + 1 + 1)), (if (s1 ^ 2 - x).val % 2 = 1 then
        (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) * Qcnt (2 ^ (k + 1 + 1 + 1)) (x - (s1 ^ 2 - s2 ^ 2)) else 0) =
      (Qcnt (2 ^ (k + 1 + 1 + 1)) x : ℚ) * (fun X : ZMod 8 => 4 ^ (k + 1 + 1) *
        ((if (pi8 k s1 ^ 2 - X).val % 2 = 1 then q8N (X - (pi8 k s1 ^ 2 - pi8 k s2 ^ 2)) else 0 : ℕ) : ℚ))
        (pi8 k x) := by
    intro x
    beta_reduce
    have hc : (s1 ^ 2 - x).val % 2 = (pi8 k s1 ^ 2 - pi8 k x).val % 2 := by
      rw [← map_pow, ← map_sub, pi8_mod2]
    by_cases h : (s1 ^ 2 - x).val % 2 = 1
    · rw [if_pos h, if_pos (by rw [← hc]; exact h)]
      have h4 : (x - (s1 ^ 2 - s2 ^ 2)).val % 4 ≠ 0 := by
        rw [← pi8_mod4, map_sub, map_sub, map_pow, map_pow]
        exact D3 _ _ _ h1 h2 (by rw [← hc]; exact h)
      rw [Qclass k _ h4, q8_eq, map_sub, map_sub, map_pow, map_pow]
    · rw [if_neg h, if_neg (by rw [← hc]; exact h)]; simp
  rw [Finset.sum_congr rfl (fun x _ => hp x)]
  rw [trick k (fun X : ZMod 8 => 4 ^ (k + 1 + 1) *
        ((if (pi8 k s1 ^ 2 - X).val % 2 = 1 then q8N (X - (pi8 k s1 ^ 2 - pi8 k s2 ^ 2)) else 0 : ℕ) : ℚ))]
  beta_reduce
  simp_rw [← Finset.mul_sum]
  simp only [← Nat.cast_sum]; rw [ev_a1 _ _ h1 h2]
  push_cast; ring

end LT
