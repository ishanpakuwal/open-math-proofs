import Mathlib

/-! Part D: joining one-variable blocks in TWO variables, by shifting block `i` with
`t^((δ+1) ν i)` for an injective `ν`, then homogenizing at a common degree `D`. -/

open Polynomial Finset

namespace Reznick

lemma homogenize_pow' (p : ℂ[X]) (D m : ℕ) (hp : p.natDegree ≤ D) :
    homogenize (p ^ m) (m * D) = homogenize p D ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, add_mul, one_mul, homogenize_mul _ _ ((natDegree_pow_le).trans
      (Nat.mul_le_mul_left _ hp)) hp, ih, pow_succ]

variable {I ι : Type*} [DecidableEq I] (b : ι → I) (ν : I → ℕ) (q : ι → ℂ[X]) (δ D : ℕ)

/-- The shifted one-variable polynomial of member `k`. -/
noncomputable def G (k : ι) : ℂ[X] := X ^ ((δ + 1) * ν (b k)) * q k

/-- The binary form of member `k`. -/
noncomputable def H (k : ι) : MvPolynomial (Fin 2) ℂ := homogenize (G b ν q δ k) D

lemma G_pow (k : ι) (m : ℕ) :
    G b ν q δ k ^ m = X ^ (m * (δ + 1) * ν (b k)) * q k ^ m := by
  rw [G, mul_pow, ← pow_mul]; congr 2; ring

/-- Coefficient of `G k ^ m` at `m (δ+1) ν i + j`, `j ≤ m δ`. -/
lemma coeff_G_pow (hν : Function.Injective ν) (k : ι) (hq : (q k).natDegree ≤ δ) (m : ℕ)
    (hm : 0 < m) (i : I) (j : ℕ) (hj : j ≤ m * δ) :
    (G b ν q δ k ^ m).coeff (m * (δ + 1) * ν i + j) =
      if b k = i then (q k ^ m).coeff j else 0 := by
  rw [G_pow, coeff_X_pow_mul']
  have hdeg : (q k ^ m).natDegree ≤ m * δ := (natDegree_pow_le).trans (Nat.mul_le_mul_left _ hq)
  split_ifs with h1 h2 h2
  · rw [h2]; congr 1; omega
  · have hne : ν (b k) ≠ ν i := fun e => h2 (hν e)
    apply coeff_eq_zero_of_natDegree_lt
    set u := m * (δ + 1)
    have hu : m * δ < u := by simp only [u]; rw [Nat.mul_add, mul_one]; omega
    · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have : u * ν (b k) + u ≤ u * ν i := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        omega
      · have : u * ν i + u ≤ u * ν (b k) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        omega
  · exfalso; apply h1; rw [h2]; omega
  · rfl

theorem relation_iff2 (hν : Function.Injective ν) (M : Finset ι)
    (hq : ∀ k, (q k).natDegree ≤ δ) (hD : ∀ k, (G b ν q δ k).natDegree ≤ D) (m : ℕ)
    (hm : 0 < m) (c : ι → ℂ) :
    ∑ k ∈ M, c k • H b ν q δ D k ^ m = 0 ↔
      ∀ i, ∑ k ∈ M.filter (fun k => b k = i), c k • q k ^ m = 0 := by
  have hHpow : ∀ k, H b ν q δ D k ^ m = homogenize (G b ν q δ k ^ m) (m * D) := fun k => by
    rw [H, homogenize_pow' _ _ _ (hD k)]
  have hsum : ∑ k ∈ M, c k • H b ν q δ D k ^ m =
      homogenize (∑ k ∈ M, c k • G b ν q δ k ^ m) (m * D) := by
    rw [homogenize_finsetSum]
    exact Finset.sum_congr rfl fun k _ => by rw [hHpow, homogenize_smul]
  have hdeg : (∑ k ∈ M, c k • G b ν q δ k ^ m).natDegree ≤ m * D := by
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_smul_le _ _).trans ((natDegree_pow_le).trans
      (Nat.mul_le_mul_left _ (hD k)))
  rw [hsum, homogenize_eq_zero_iff hdeg]
  constructor
  · intro h i
    ext j
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
    by_cases hj : j ≤ m * δ
    · have := congrArg (fun p : ℂ[X] => p.coeff (m * (δ + 1) * ν i + j)) h
      simp only [Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply,
        coeff_G_pow b ν q δ hν _ (hq _) m hm i j hj, smul_eq_mul, mul_ite, mul_zero,
        Polynomial.coeff_zero] at this
      rw [Finset.sum_filter]
      simpa [AddMonoidAlgebra.coeff_smul_apply] using this
    · apply Finset.sum_eq_zero
      intro k _
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_natDegree_lt, smul_zero]
      exact lt_of_le_of_lt ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hq k)))
        (by omega)
  · intro h
    simp_rw [G_pow]
    rw [← Finset.sum_fiberwise_of_maps_to (t := M.image b) (g := b)
      (fun k hk => Finset.mem_image_of_mem b hk)]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2])]
    simp_rw [← mul_smul_comm]
    rw [← Finset.mul_sum, h i, mul_zero]

theorem linearIndepOn_iff2 (hν : Function.Injective ν) (M : Finset ι)
    (hq : ∀ k, (q k).natDegree ≤ δ) (hD : ∀ k, (G b ν q δ k).natDegree ≤ D) (m : ℕ)
    (hm : 0 < m) :
    LinearIndepOn ℂ (fun k => H b ν q δ D k ^ m) (M : Set ι) ↔
      ∀ c : ι → ℂ, (∀ i, ∑ k ∈ M.filter (fun k => b k = i), c k • q k ^ m = 0) →
        ∀ k ∈ M, c k = 0 := by
  rw [linearIndepOn_finset_iff]
  exact forall_congr' fun c => by rw [relation_iff2 b ν q δ D hν M hq hD m hm c]

theorem pair_linearIndependent2 (hν : Function.Injective ν)
    (hq : ∀ k, (q k).natDegree ≤ δ) (hD : ∀ k, (G b ν q δ k).natDegree ≤ D) (k l : ι)
    (hkl : k ≠ l) (hk : q k ≠ 0) (hl : q l ≠ 0)
    (hpair : b k = b l → ∀ s t : ℂ, s • q k + t • q l = 0 → s = 0 ∧ t = 0) :
    LinearIndependent ℂ ![H b ν q δ D k, H b ν q δ D l] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  classical
  let c : ι → ℂ := fun x => if x = k then s else if x = l then t else 0
  have hck : c k = s := by simp [c]
  have hcl : c l = t := by simp [c, hkl.symm]
  have hrel : ∑ x ∈ {k, l}, c x • H b ν q δ D x ^ 1 = 0 := by
    rw [Finset.sum_pair hkl, hck, hcl]; simpa using hst
  rw [relation_iff2 b ν q δ D hν {k, l} hq hD 1 one_pos c] at hrel
  by_cases hb : b k = b l
  · have h := hrel (b k)
    rw [Finset.filter_true_of_mem (by simp [hb]), Finset.sum_pair hkl, hck, hcl] at h
    simpa using hpair hb s t (by simpa using h)
  · have h1 := hrel (b k)
    have h2 := hrel (b l)
    rw [Finset.filter_insert, if_pos rfl, Finset.filter_singleton, if_neg (Ne.symm hb)] at h1
    rw [Finset.filter_insert, if_neg hb, Finset.filter_singleton, if_pos rfl] at h2
    simp only [insert_empty_eq, Finset.sum_singleton, hck, hcl, pow_one] at h1 h2
    exact ⟨(smul_eq_zero.mp h1).resolve_right hk, (smul_eq_zero.mp h2).resolve_right hl⟩

end Reznick
