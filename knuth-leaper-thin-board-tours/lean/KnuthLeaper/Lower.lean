import KnuthLeaper.Cards

namespace KL

open Finset

variable {k n : ℕ}

lemma no_tour_zero (k : ℕ) : ¬ HasTour k 0 := by
  rintro ⟨v, _, _⟩; exact v.1.elim0

/-- If the class-`c` columns have an odd number `T ≤ 2k+1` of blocks, there is no tour. -/
lemma no_tour_odd (hk : 1 ≤ k) (c T : ℕ) (hc : c < 2*k) (hT : ∀ t, 2*k * t + c < n ↔ t < T)
    (hodd : T % 2 = 1) (hle : T ≤ 2*k+1) : ¬ HasTour k n := by
  have hcn : c < n := by have := (hT 0).mpr (by omega); simpa using this
  obtain ⟨hE, hO⟩ := comp_counts (n := n) hk c T hc hT
  have hq1 : 1 < 2*k+1 := by omega
  have hle' : ((comp k n c 1).filter (fun a => (a.2 : ℕ) % 2 = 0)).card ≤
      ((comp k n c 1).filter (fun a => ¬ (a.2 : ℕ) % 2 = 0)).card := by
    rw [hE, hO]
    have h1 : T / 2 ≤ k := by omega
    have h2 : (T + 1) / 2 = T / 2 + 1 := by omega
    rw [h2]; nlinarith
  exact no_tour_of_comp hk c 1 hle' (u := (⟨c, hcn⟩, ⟨1, hq1⟩)) (w := (⟨c, hcn⟩, ⟨0, by omega⟩))
    (by simp [comp, Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc])
    (by simp [comp, Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc])

/-- Lower bound part 1: below 12k, only n = 4k and n = 8k can have a tour. -/
theorem no_tour_small (hk : 2 ≤ k) (hn : n < 12*k) (h4 : n ≠ 4*k) (h8 : n ≠ 8*k) :
    ¬ HasTour k n := by
  set q := 2*k with hqdef
  have hq : 0 < q := by omega
  set m := n / q with hm
  set r := n % q with hr
  have hnr : n = q * m + r := (Nat.div_add_mod n q).symm
  have hrq : r < q := Nat.mod_lt _ hq
  clear_value m r
  have hm6 : m < 6 := by
    by_contra h; replace h := Nat.le_of_not_lt h
    have : q * 6 ≤ q * m := Nat.mul_le_mul_left _ h
    omega
  -- blocks of class q-1
  have hT1 : ∀ t, q * t + (q - 1) < n ↔ t < m := by
    intro t; constructor
    · intro h; by_contra h'; replace h' := Nat.le_of_not_lt h'
      have : q * m ≤ q * t := Nat.mul_le_mul_left _ h'
      omega
    · intro h
      have : q * (t + 1) ≤ q * m := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at this; omega
  by_cases hmo : m % 2 = 1
  · exact no_tour_odd (by omega) (q - 1) m (by omega) hT1 hmo (by omega)
  by_cases hr0 : r = 0
  · -- n = q * m with m even
    rcases (by omega : m = 0 ∨ m = 2 ∨ m = 4) with h | h | h <;> rw [h, hr0] at hnr
    · rw [show n = 0 by omega]; exact no_tour_zero k
    · omega
    · omega
  · have hT0 : ∀ t, q * t + 0 < n ↔ t < m + 1 := by
      intro t; constructor
      · intro h; by_contra h'; replace h' := Nat.le_of_not_lt h'
        have : q * (m + 1) ≤ q * t := Nat.mul_le_mul_left _ h'
        rw [Nat.mul_add] at this; omega
      · intro h
        have : q * t ≤ q * m := Nat.mul_le_mul_left _ (by omega)
        omega
    exact no_tour_odd (by omega) 0 (m + 1) hq hT0 (by omega) (by omega)

end KL
