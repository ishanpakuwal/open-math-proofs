import Mathlib

/-!
Bindel–Kleinberg–Oren, "How bad is forming your own opinion?" (FOCS 2011; GEB 2015).
Open question: is there an Eulerian graph whose price of anarchy exceeds 2?
Here: the circulant digraph on Z/28 with arcs i → i+1 and i → i+2 (simple, unweighted,
in-degree = out-degree = 2, so Eulerian), internal opinions `s`, a Nash equilibrium `y`
and a profile `z` with social cost(y) > 2 · social cost(z). Hence PoA > 2.
-/

namespace BKO

abbrev N := 28

/-- arc weights: 1 on i → i+1 and i → i+2 (indices mod 28), 0 otherwise. -/
def w (i j : Fin N) : ℚ := if j = i + 1 ∨ j = i + 2 then 1 else 0

lemma w_eq (i j : Fin N) : w i j = if j = i + 1 ∨ j = i + 2 then 1 else 0 := rfl

/-- simple digraph without loops, and Eulerian: in-degree = out-degree = 2 at every vertex. -/
theorem eulerian : (∀ i, w i i = 0) ∧ (∀ i j, w i j = 0 ∨ w i j = 1) ∧
    (∀ i, ∑ j, w i j = 2) ∧ (∀ i, ∑ j, w j i = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j; unfold w; split_ifs <;> simp
  · intro i; fin_cases i <;> simp [w] <;> decide
  · intro i; fin_cases i <;> simp [w] <;> decide

variable (s : Fin N → ℚ)

/-- player i's cost: (z_i - s_i)^2 + Σ_j w_ij (z_i - z_j)^2 -/
def cost (z : Fin N → ℚ) (i : Fin N) : ℚ := (z i - s i)^2 + ∑ j, w i j * (z i - z j)^2

def social (z : Fin N → ℚ) : ℚ := ∑ i, cost s z i

def IsNash (z : Fin N → ℚ) : Prop :=
  ∀ i (t : ℚ), cost s z i ≤ cost s (Function.update z i t) i

def si : Fin N → ℤ := ![500, 294, 74, (-149:ℤ), (-365:ℤ), (-564:ℤ), (-734:ℤ), (-866:ℤ), (-956:ℤ), (-996:ℤ), (-988:ℤ), (-931:ℤ), (-827:ℤ), (-680:ℤ), (-500:ℤ), (-294:ℤ), (-74:ℤ), 149, 365, 564, 734, 866, 956, 996, 988, 931, 827, 680]
def yi : Fin N → ℤ := ![(-4:ℤ), (-175:ℤ), (-337:ℤ), (-482:ℤ), (-603:ℤ), (-694:ℤ), (-750:ℤ), (-768:ℤ), (-748:ℤ), (-690:ℤ), (-598:ℤ), (-476:ℤ), (-330:ℤ), (-167:ℤ), 4, 175, 337, 482, 603, 694, 750, 768, 748, 690, 598, 476, 330, 167]
def zi : Fin N → ℤ := ![400, 236, 60, (-120:ℤ), (-293:ℤ), (-452:ℤ), (-588:ℤ), (-694:ℤ), (-766:ℤ), (-799:ℤ), (-792:ℤ), (-746:ℤ), (-662:ℤ), (-545:ℤ), (-400:ℤ), (-236:ℤ), (-60:ℤ), 120, 293, 452, 588, 694, 766, 799, 792, 746, 662, 545]

def sv : Fin N → ℚ := fun i => si i
def yv : Fin N → ℚ := fun i => yi i
def zv : Fin N → ℚ := fun i => zi i

lemma foc_int : ∀ i : Fin N, 3 * yi i = si i + yi (i+1) + yi (i+2) := by decide

lemma cost_eq (z : Fin N → ℚ) (i : Fin N) :
    cost s z i = (z i - s i)^2 + (z i - z (i+1))^2 + (z i - z (i+2))^2 := by
  unfold cost
  have h1 : i + 1 ≠ i + 2 := by intro h; have := add_left_cancel h; revert this; decide
  rw [Finset.sum_eq_add (i+1) (i+2) h1]
  · have : ¬ (i + 2 = i + 1) := fun h => h1 h.symm
    simp [w, this]; ring
  · intro j _ hj; simp [w, hj.1, hj.2]
  · simp
  · simp

theorem yv_nash : IsNash sv yv := by
  intro i t
  rw [cost_eq, cost_eq]
  have hi1 : i + 1 ≠ i := by intro h; have := congrArg (· - i) h; simp at this
  have hi2 : i + 2 ≠ i := by intro h; have := congrArg (· - i) h; simp at this
  simp only [Function.update_self, Function.update_of_ne hi1, Function.update_of_ne hi2]
  have foc : 3 * yv i = sv i + yv (i+1) + yv (i+2) := by
    have := foc_int i
    simp only [yv, sv]; exact_mod_cast this
  have key : (t - sv i) ^ 2 + (t - yv (i + 1)) ^ 2 + (t - yv (i + 2)) ^ 2 -
      ((yv i - sv i) ^ 2 + (yv i - yv (i + 1)) ^ 2 + (yv i - yv (i + 2)) ^ 2) = 3 * (t - yv i)^2 := by
    linear_combination (2 * (t - yv i)) * foc
  nlinarith [sq_nonneg (t - yv i)]

lemma social_int (v : Fin N → ℤ) : social sv (fun i => (v i : ℚ)) =
    ((∑ i, ((v i - si i)^2 + (v i - v (i+1))^2 + (v i - v (i+2))^2) : ℤ) : ℚ) := by
  simp [social, cost_eq, sv]

theorem social_y : social sv yv = 5737312 := by
  rw [show yv = fun i => (yi i : ℚ) from rfl, social_int]
  have : (∑ i, ((yi i - si i)^2 + (yi i - yi (i+1))^2 + (yi i - yi (i+2))^2) : ℤ) = 5737312 := by decide
  rw [this]; norm_num

theorem social_z : social sv zv = 2783658 := by
  rw [show zv = fun i => (zi i : ℚ) from rfl, social_int]
  have : (∑ i, ((zi i - si i)^2 + (zi i - zi (i+1))^2 + (zi i - zi (i+2))^2) : ℤ) = 2783658 := by decide
  rw [this]; norm_num

/-- Answer to the Bindel–Kleinberg–Oren question: an Eulerian (simple, 2-regular) digraph with
a Nash equilibrium whose social cost is more than twice the social cost of some profile,
so its price of anarchy is greater than 2. -/
theorem poa_gt_two : ∃ s y z : Fin N → ℚ, IsNash s y ∧ social s y > 2 * social s z :=
  ⟨sv, yv, zv, yv_nash, by rw [social_y, social_z]; norm_num⟩

end BKO
