import Reznick.Poly

/-! Part B: the one-variable block whose ticket is exactly `{a}`. -/

open Polynomial Finset

namespace Reznick

/-- Exponents of the monomials in block `a`: `{0, 1} ∪ [a+1, a²]`. -/
def S (a : ℕ) : Finset ℕ := {0, 1} ∪ Icc (a + 1) (a * a)

/-- The special member `P(t) = R(t^a)`. -/
noncomputable def P (a : ℕ) : ℂ[X] := expand ℂ a (R a)

lemma natDegree_P (a : ℕ) : (P a).natDegree ≤ a * a := by
  rw [P, natDegree_expand]; exact Nat.mul_le_mul_right _ (natDegree_R a)

lemma le_of_mem_S {a s : ℕ} (ha : 0 < a) (hs : s ∈ S a) : s ≤ a * a := by
  simp only [S, mem_union, mem_insert, mem_singleton, mem_Icc] at hs
  rcases hs with (rfl | rfl) | ⟨_, h⟩
  · exact Nat.zero_le _
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ha.ne' ha.ne')
  · exact h

/-- `R^a` only has terms with exponents in `S a`. -/
lemma R_pow_eq_sum (a : ℕ) (ha : 0 < a) :
    (R a) ^ a = ∑ s ∈ S a, C (((R a) ^ a).coeff s) * X ^ s := by
  ext n
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_cases hn : n ≤ a
    · rw [R_pow_coeff a ha n hn]
      have : n ≠ 0 ∧ n ≠ 1 := by
        constructor <;> rintro rfl <;> exact h (by simp [S])
      simp [this.1, this.2]
    · apply coeff_eq_zero_of_natDegree_lt
      have hd := natDegree_R_pow a a
      by_contra hc
      apply h
      simp only [S, mem_union, mem_Icc]
      right
      generalize a * a = N at *
      omega

lemma P_pow_eq_sum (a : ℕ) (ha : 0 < a) :
    (P a) ^ a = ∑ s ∈ S a, C (((R a) ^ a).coeff s) * (X ^ s) ^ a := by
  rw [P, ← map_pow]
  conv_lhs => rw [R_pow_eq_sum a ha]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, ← pow_mul, mul_comm s a, mul_comm]

lemma P_pow_coeff_a (a m : ℕ) (ha : 0 < a) : ((P a) ^ m).coeff a = m := by
  rw [P, ← map_pow, coeff_expand ha, if_pos (dvd_refl a), Nat.div_self ha, R_pow_coeff_one a m ha]

lemma P_coeff_zero (a : ℕ) (ha : 0 < a) : (P a).coeff 0 = 1 := by
  rw [P, coeff_expand ha, if_pos (dvd_zero a), Nat.zero_div, R_coeff_zero]

lemma P_coeff_a (a : ℕ) (ha : 0 < a) : (P a).coeff a = 1 := by
  simpa using P_pow_coeff_a a 1 ha

/-- Distinct powers `(X^s)^m`, `s ∈ T`, are linearly independent. -/
lemma monomials_indep (T : Finset ℕ) (m : ℕ) (hm : 0 < m) (g : ℕ → ℂ)
    (h : ∑ s ∈ T, g s • (X ^ s : ℂ[X]) ^ m = 0) : ∀ s ∈ T, g s = 0 := by
  intro s hs
  have := congrArg (fun p : ℂ[X] => p.coeff (s * m)) h
  simp only [finsetSum_coeff, coeff_zero, ← pow_mul] at this
  rw [Finset.sum_eq_single s] at this
  · simpa [smul_eq_mul] using this
  · intro t _ hts
    have : s * m ≠ t * m := fun e => hts (Nat.eq_of_mul_eq_mul_right hm e).symm
    simp [coeff_X_pow, this]
  · intro h'; exact absurd hs h'

/-- Members of block `a`: `none ↦ P a`, `some s ↦ X^s`. -/
noncomputable def Q (a : ℕ) : Option ℕ → ℂ[X]
  | none => P a
  | some s => X ^ s

/-- The member labels of block `a`. -/
def Ma (a : ℕ) : Finset (Option ℕ) := insert none ((S a).image some)

lemma sum_Ma {β : Type*} [AddCommMonoid β] (a : ℕ) (g : Option ℕ → β) :
    ∑ o ∈ Ma a, g o = g none + ∑ s ∈ S a, g (some s) := by
  rw [Ma, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]

/-- Block `a` has dependent `a`-th powers. -/
lemma block_dependent (a : ℕ) (ha : 0 < a) :
    ∃ g : Option ℕ → ℂ, g none ≠ 0 ∧ ∑ o ∈ Ma a, g o • Q a o ^ a = 0 := by
  refine ⟨fun o => match o with
    | none => 1
    | some s => -(((R a) ^ a).coeff s), one_ne_zero, ?_⟩
  rw [sum_Ma]
  simp only [Q, one_smul, neg_smul]
  rw [Finset.sum_neg_distrib, P_pow_eq_sum a ha, ← sub_eq_add_neg, sub_eq_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_eq_C_mul]

/-- Block `a` has independent `m`-th powers for `m ≠ a`. -/
lemma block_independent (a m : ℕ) (ha : 0 < a) (hm : 0 < m) (hma : m ≠ a) (g : Option ℕ → ℂ)
    (h : ∑ o ∈ Ma a, g o • Q a o ^ m = 0) : ∀ o ∈ Ma a, g o = 0 := by
  rw [sum_Ma] at h
  simp only [Q] at h
  have hnone : g none = 0 := by
    have := congrArg (fun p : ℂ[X] => p.coeff a) h
    simp only [coeff_add, finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, P_pow_coeff_a a m ha, ← pow_mul,
      coeff_X_pow, coeff_zero, smul_eq_mul] at this
    rw [Finset.sum_eq_zero] at this
    · have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      simpa [hm'] using this
    · intro s hs
      have : a ≠ s * m := by
        intro e
        simp only [S, mem_union, mem_insert, mem_singleton, mem_Icc] at hs
        rcases hs with (rfl | rfl) | ⟨h1, _⟩
        · rw [zero_mul] at e; omega
        · rw [one_mul] at e; exact hma e.symm
        · have : s ≤ s * m := Nat.le_mul_of_pos_right _ hm
          omega
      simp [this]
  rw [hnone, zero_smul, zero_add] at h
  have hs := monomials_indep (S a) m hm (fun s => g (some s)) h
  intro o ho
  rcases o with _ | s
  · exact hnone
  · exact hs s (by simpa [Ma] using ho)

/-- Two one-variable polynomials are a linearly independent pair if the first has a
coefficient where the second has none, and the second is nonzero. -/
lemma pair_of_coeff (p p' : ℂ[X]) (n : ℕ) (hn : p.coeff n ≠ 0) (hn' : p'.coeff n = 0)
    (hp' : p' ≠ 0) (s t : ℂ) (h : s • p + t • p' = 0) : s = 0 ∧ t = 0 := by
  have hs : s = 0 := by
    have := congrArg (fun r : ℂ[X] => r.coeff n) h
    simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, hn', smul_eq_mul, mul_zero, add_zero, coeff_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hn
  subst hs
  rw [zero_smul, zero_add] at h
  exact ⟨rfl, (smul_eq_zero.mp h).resolve_right hp'⟩

lemma Q_pair (a : ℕ) (ha : 0 < a) (o o' : Option ℕ) (hoo : o ≠ o') (s t : ℂ)
    (h : s • Q a o + t • Q a o' = 0) : s = 0 ∧ t = 0 := by
  have hP0 := P_coeff_zero a ha
  have hPa := P_coeff_a a ha
  have hP : P a ≠ 0 := fun e => by simp [e] at hP0
  rcases o with _ | u <;> rcases o' with _ | v
  · exact absurd rfl hoo
  · simp only [Q] at h
    by_cases hv : v = 0
    · exact pair_of_coeff _ _ a (by rw [hPa]; exact one_ne_zero) (by simp [hv, Polynomial.coeff_one, ha.ne'])
        (pow_ne_zero _ X_ne_zero) s t h
    · exact pair_of_coeff _ _ 0 (by rw [hP0]; exact one_ne_zero)
        (by simp [coeff_X_pow, Ne.symm hv]) (pow_ne_zero _ X_ne_zero) s t h
  · simp only [Q] at h
    rw [add_comm] at h
    have := (show ∀ s t : ℂ, s • P a + t • X ^ u = 0 → s = 0 ∧ t = 0 from by
      intro s t h
      by_cases hu : u = 0
      · exact pair_of_coeff _ _ a (by rw [hPa]; exact one_ne_zero)
          (by simp [hu, Polynomial.coeff_one, ha.ne']) (pow_ne_zero _ X_ne_zero) s t h
      · exact pair_of_coeff _ _ 0 (by rw [hP0]; exact one_ne_zero)
          (by simp [coeff_X_pow, Ne.symm hu]) (pow_ne_zero _ X_ne_zero) s t h) t s h
    exact ⟨this.2, this.1⟩
  · simp only [Q] at h
    have huv : u ≠ v := fun e => hoo (by rw [e])
    exact pair_of_coeff _ _ u (by simp) (by simp [coeff_X_pow, huv])
      (pow_ne_zero _ X_ne_zero) s t h

end Reznick
