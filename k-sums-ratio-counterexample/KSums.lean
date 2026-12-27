import Mathlib

/-!
# Griffiths' Question 1.2 has a negative answer

S. Griffiths, "(k+1)-sums versus k-sums", INTEGERS 12 (2012), #A55, Question 1.2:
does `|(k+1) ∧ A| / |k ∧ A| ≤ (n - k)/(k + 1)` hold for every finite set `A` of
`n` integers whenever `n > 2k`?  Here `k ∧ A` is the set of sums of `k` distinct
elements of `A`.  The answer is no: `k = 3`, `A = {0,1,6,7,8,10,17,18}`.
-/

/-- `k ∧ A`: the set of sums of `k` distinct elements of `A`. -/
def kSums (k : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (A.powersetCard k).image (fun s => s.sum id)

/-- The counterexample set. -/
def Aex : Finset ℤ := {0, 1, 6, 7, 8, 10, 17, 18}

lemma Aex_card : Aex.card = 8 := by decide

set_option maxRecDepth 100000 in
lemma kSums3 : (kSums 3 Aex).card = 30 := by decide

set_option maxRecDepth 100000 in
lemma kSums4 : (kSums 4 Aex).card = 38 := by decide

/-- The answer to Griffiths' Question 1.2 is negative. -/
theorem griffiths_question_1_2_false :
    ¬ ∀ (k : ℕ) (A : Finset ℤ), 2 * k < A.card →
      ((kSums (k + 1) A).card : ℚ) / (kSums k A).card ≤
        ((A.card : ℚ) - k) / (k + 1) := by
  intro h
  have h3 := h 3 Aex (by rw [Aex_card]; norm_num)
  rw [kSums3, kSums4, Aex_card] at h3
  norm_num at h3
