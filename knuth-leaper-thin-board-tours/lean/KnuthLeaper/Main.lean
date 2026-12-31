import KnuthLeaper.Four
import KnuthLeaper.BuildMain
import KnuthLeaper.Two
import KnuthLeaper.Eight6

namespace KL

theorem hasTour_twelve_all {k : ℕ} (hk : 2 ≤ k) : HasTour k (12*k) := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk3
  · exact hasTour_two
  · exact hasTour_twelve hk3

/-- Main result so far: for every k ≥ 2 there is a closed tour of length 12k, and no shorter one
except possibly length 8k. -/
theorem main_partial {k : ℕ} (hk : 2 ≤ k) :
    HasTour k (12*k) ∧ ∀ n, n < 12*k → n ≠ 8*k → ¬ HasTour k n := by
  refine ⟨hasTour_twelve_all hk, fun n hn h8 => ?_⟩
  by_cases h4 : n = 4*k
  · subst h4; exact no_tour_four hk
  · exact no_tour_small hk hn h4 h8

/-- **Knuth's leaper problem, the {1,2k}-leaper on 2k+1 rows (k ≥ 2).** A closed tour exists on
the board with 12k columns, and on no board with fewer columns. -/
theorem main {k : ℕ} (hk : 2 ≤ k) :
    HasTour k (12*k) ∧ ∀ n, n < 12*k → ¬ HasTour k n := by
  refine ⟨hasTour_twelve_all hk, fun n hn => ?_⟩
  by_cases h8 : n = 8*k
  · subst h8; exact no_tour_eight hk
  · exact (main_partial hk).2 n hn h8

end KL

#print axioms KL.main_partial
#print axioms KL.main
