import Mathlib

/-!
# An irreducible (5,4)-bicrucial permutation of length 10
(Avgustinovich–Kitaev–Taranenko, arXiv:2206.12499, Problem 2)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Checked by kernel computation from the definitions.
-/

namespace Bicrucial

/-- `l` contains the increasing pattern `12…k` -/
def HasInc (k : ℕ) (l : List ℕ) : Prop := ∃ s : List ℕ, s.Sublist l ∧ s.length = k ∧ s.Pairwise (· < ·)
/-- `l` contains the decreasing pattern `k…21` -/
def HasDec (k : ℕ) (l : List ℕ) : Prop := ∃ s : List ℕ, s.Sublist l ∧ s.length = k ∧ s.Pairwise (· > ·)

instance (k l) : Decidable (HasInc k l) :=
  decidable_of_iff (∃ s ∈ l.sublistsLen k, s.Pairwise (· < ·)) (by
    simp only [HasInc, List.mem_sublistsLen, and_assoc])
instance (k l) : Decidable (HasDec k l) :=
  decidable_of_iff (∃ s ∈ l.sublistsLen k, s.Pairwise (· > ·)) (by
    simp only [HasDec, List.mem_sublistsLen, and_assoc])

/-- `l` is a permutation of `1, …, n` in one-line notation -/
def IsPerm (l : List ℕ) : Prop := l.Perm (List.range' 1 l.length)

/-- make room for a new element of value `v` -/
def lift (v : ℕ) (l : List ℕ) : List ℕ := l.map fun x => if v ≤ x then x + 1 else x

/-- delete the entry with index `i`, and reduce -/
def del (i : ℕ) (l : List ℕ) : List ℕ := (l.eraseIdx i).map fun x => if l.getD i 0 < x then x - 1 else x

def Avoids (k m : ℕ) (l : List ℕ) : Prop := ¬ HasInc k l ∧ ¬ HasDec m l

/-- `(k, m)`-bicrucial: `l` avoids `12…k` and `m…21`, but no extension by one element at the right end or at the
left end avoids both -/
def IsBicrucial (k m : ℕ) (l : List ℕ) : Prop :=
  Avoids k m l ∧ ∀ v ∈ List.range' 1 (l.length+1), ¬ Avoids k m (lift v l ++ [v]) ∧ ¬ Avoids k m (v :: lift v l)

/-- irreducible: bicrucial, and deleting any one entry never leaves a bicrucial permutation -/
def IsIrreducible (k m : ℕ) (l : List ℕ) : Prop :=
  IsBicrucial k m l ∧ ∀ i < l.length, ¬ IsBicrucial k m (del i l)

instance (k m l) : Decidable (Avoids k m l) := by unfold Avoids; infer_instance
instance (k m l) : Decidable (IsBicrucial k m l) := by unfold IsBicrucial; infer_instance
instance (k m l) : Decidable (IsIrreducible k m l) := by unfold IsIrreducible; infer_instance

def σ : List ℕ := [6, 10, 4, 7, 8, 9, 1, 2, 3, 5]
def σ' : List ℕ := [4, 1, 6, 3, 2, 8, 5, 10, 9, 7]

lemma σ_perm : IsPerm σ := by unfold IsPerm; decide
lemma σ'_perm : IsPerm σ' := by unfold IsPerm; decide
theorem σ_irreducible : IsIrreducible 5 4 σ := by decide +kernel
theorem σ'_irreducible : IsIrreducible 5 4 σ' := by decide +kernel

/-- **Problem 2:** an irreducible `(k, l)`-bicrucial permutation with `k > l` whose length is neither
`k + 2l - 5` nor `2k + l - 5`. -/
theorem problem_2 : ∃ (k m : ℕ) (l : List ℕ), m < k ∧ IsPerm l ∧ IsIrreducible k m l ∧
    l.length ≠ k + 2*m - 5 ∧ l.length ≠ 2*k + m - 5 :=
  ⟨5, 4, σ, by norm_num, σ_perm, σ_irreducible, by decide, by decide⟩

end Bicrucial

#print axioms Bicrucial.σ'_irreducible
#print axioms Bicrucial.problem_2
