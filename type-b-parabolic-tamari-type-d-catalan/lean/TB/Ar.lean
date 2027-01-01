import TB.C

namespace TB

/-! closed forms for the labelled counts -/

def FY (m t l c : ℕ) : ℕ :=
  if t = 0 then
    (match c with
     | 0 => if l = m + 1 then 1 else 0
     | c + 1 => if 2 ≤ l ∧ l ≤ m then (m - l).choose c * m.choose (c + 1) else 0)
  else if t ≤ m then
    (match c with
     | 0 => if 1 ≤ m - t ∧ l = m - t + 1 then 1 else 0
     | c + 1 => if 2 ≤ l ∧ l ≤ m - t then (m - t - l).choose c * (m + t).choose (c + 1) else 0)
  else 0

def FX (m t l c : ℕ) : ℕ :=
  if t = 0 then
    (match c with
     | 0 => 0
     | c + 1 => (if 2 ≤ l ∧ l ≤ m ∧ l ≤ c + 2 then m.choose (c + 1) * (m - l).choose (c + 2 - l) else 0) +
        (if l = m + 1 ∧ c + 1 = m then 1 else 0))
  else if t ≤ m then
    (match c with
     | 0 => if m - t = 0 ∧ l = 1 then 1 else 0
     | c + 1 => if 1 ≤ m - t ∧ 1 ≤ l ∧ l ≤ c + 2 then
          (m - t - 1).choose c * (m + t - l).choose (c + 2 - l) else 0)
  else 0

def F (m t : ℕ) : Bool × ℕ × ℕ → ℕ
  | (true, l, c) => FY m t l c
  | (false, l, c) => FX m t l c

/-- the box holding the support of `F m t` -/
def SB (m : ℕ) : Finset (Bool × ℕ × ℕ) :=
  (Finset.univ : Finset Bool) ×ˢ (Finset.range (m + 2) ×ˢ Finset.range (m + 1))

/-- root data: a parent with data `d` gives a root with data `rootv d` -/
def rootv : Bool × ℕ × ℕ → Bool × ℕ × ℕ
  | (y, _, c) => (false, 1, c + if y then 1 else 0)

theorem F_supp {m t : ℕ} {d : Bool × ℕ × ℕ} (h : F m t d ≠ 0) : d ∈ SB m := by
  obtain ⟨y, l, c⟩ := d
  simp only [SB, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
  by_contra hc
  apply h
  have hz : ∀ a b : ℕ, a < b → a.choose b = 0 := fun a b h => Nat.choose_eq_zero_of_lt h
  cases y <;> rcases c with _ | c <;> simp only [F, FX, FY] <;> split_ifs <;>
    first | rfl | omega |
      (simp only [mul_eq_zero, add_eq_zero, one_ne_zero, and_false, or_false, false_or]
       first | (left; apply hz; omega) | (right; apply hz; omega) | omega) |
      (rw [hz _ _ (by omega)]; simp) | (rw [hz _ (c+1) (by omega)]; simp)

end TB
