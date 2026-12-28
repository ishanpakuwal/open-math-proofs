import Mathlib

/-! Part C: joining one-variable families in disjoint pairs of variables. -/

open Polynomial Finset

namespace Reznick

lemma homogenize_pow (p : ℂ[X]) (D m : ℕ) (hp : p.natDegree ≤ D) :
    homogenize (p ^ m) (m * D) = homogenize p D ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, add_mul, one_mul, homogenize_mul _ _ ((natDegree_pow_le).trans
      (Nat.mul_le_mul_left _ hp)) hp, ih, pow_succ]

variable {I : Type*} [DecidableEq I]

/-- The two variables of block `i`. -/
def emb (i : I) : Fin 2 → I × Fin 2 := fun c => (i, c)

lemma emb_injective (i : I) : Function.Injective (emb i) := by
  intro c c' h; simpa [emb] using h

/-- The form of member `k`: the homogenization of `q k` at degree `D`, in block `b k`. -/
noncomputable def F {ι : Type*} (b : ι → I) (q : ι → ℂ[X]) (D : ℕ) (k : ι) :
    MvPolynomial (I × Fin 2) ℂ :=
  MvPolynomial.rename (emb (b k)) (homogenize (q k) D)

/-- The monomial `x_{i,0}^e x_{i,1}^(N-e)`. -/
noncomputable def mono (i : I) (e N : ℕ) : I × Fin 2 →₀ ℕ :=
  (Finsupp.single 0 e + Finsupp.single 1 (N - e) : Fin 2 →₀ ℕ).mapDomain (emb i)

variable {ι : Type*} (b : ι → I) (q : ι → ℂ[X]) (D : ℕ)

lemma F_pow (k : ι) (hq : (q k).natDegree ≤ D) (m : ℕ) :
    F b q D k ^ m = MvPolynomial.rename (emb (b k)) (homogenize (q k ^ m) (m * D)) := by
  rw [F, ← map_pow, homogenize_pow _ _ _ hq]

lemma coeff_F_pow (k : ι) (hq : (q k).natDegree ≤ D) (m : ℕ) (hmD : 0 < m * D) (i : I)
    (e : ℕ) (he : e ≤ m * D) :
    (F b q D k ^ m).coeff (mono i e (m * D)) = if b k = i then (q k ^ m).coeff e else 0 := by
  rw [F_pow b q D k hq m]
  split_ifs with h
  · subst h
    rw [mono, MvPolynomial.coeff_rename_mapDomain _ (emb_injective _), coeff_homogenize]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    simp
    omega
  · apply MvPolynomial.coeff_rename_eq_zero
    intro u hu
    exfalso
    have key : ∀ c : Fin 2, (u.mapDomain (emb (b k))) (i, c) = 0 := by
      intro c
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨c', hc'⟩
      simp [emb] at hc'
      exact h hc'.1
    have h0 := key 0
    have h1 := key 1
    have e0 : (i, (0 : Fin 2)) = emb i 0 := rfl
    have e1 : (i, (1 : Fin 2)) = emb i 1 := rfl
    rw [hu, mono, e0, Finsupp.mapDomain_apply_of_injective (emb_injective i)] at h0
    rw [hu, mono, e1, Finsupp.mapDomain_apply_of_injective (emb_injective i)] at h1
    simp [emb] at h0 h1
    omega

theorem relation_iff (M : Finset ι) (hq : ∀ k, (q k).natDegree ≤ D) (hD : 0 < D) (m : ℕ)
    (hm : 0 < m) (c : ι → ℂ) :
    ∑ k ∈ M, c k • F b q D k ^ m = 0 ↔
      ∀ i, ∑ k ∈ M.filter (fun k => b k = i), c k • q k ^ m = 0 := by
  have hmD : 0 < m * D := Nat.mul_pos hm hD
  constructor
  · intro h i
    ext e
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
    by_cases he : e ≤ m * D
    · have := congrArg (fun p : MvPolynomial (I × Fin 2) ℂ => p.coeff (mono i e (m * D))) h
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_zero,
        coeff_F_pow b q D _ (hq _) m hmD i e he, smul_eq_mul, mul_ite, mul_zero] at this
      rw [Finset.sum_filter]
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      simpa [AddMonoidAlgebra.coeff_smul_apply] using this
    · apply Finset.sum_eq_zero
      intro k _
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_natDegree_lt, smul_zero]
      exact lt_of_le_of_lt ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hq k)))
        (by omega)
  · intro h
    have : ∀ k, c k • F b q D k ^ m =
        MvPolynomial.rename (emb (b k)) (homogenize (c k • q k ^ m) (m * D)) := by
      intro k; rw [F_pow b q D k (hq k), homogenize_smul, map_smul]
    simp_rw [this]
    rw [← Finset.sum_fiberwise_of_maps_to (t := M.image b) (g := b)
      (fun k hk => Finset.mem_image_of_mem b hk)]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2])]
    rw [← map_sum, ← homogenize_finsetSum, h i, homogenize_zero, map_zero]

theorem linearIndepOn_iff (M : Finset ι) (hq : ∀ k, (q k).natDegree ≤ D) (hD : 0 < D) (m : ℕ)
    (hm : 0 < m) :
    LinearIndepOn ℂ (fun k => F b q D k ^ m) (M : Set ι) ↔
      ∀ c : ι → ℂ, (∀ i, ∑ k ∈ M.filter (fun k => b k = i), c k • q k ^ m = 0) →
        ∀ k ∈ M, c k = 0 := by
  rw [linearIndepOn_finset_iff]
  exact forall_congr' fun c => by rw [relation_iff b q D M hq hD m hm c]

theorem pair_linearIndependent (hq : ∀ k, (q k).natDegree ≤ D) (hD : 0 < D) (k l : ι)
    (hkl : k ≠ l) (hk : q k ≠ 0) (hl : q l ≠ 0)
    (hpair : b k = b l → ∀ s t : ℂ, s • q k + t • q l = 0 → s = 0 ∧ t = 0) :
    LinearIndependent ℂ ![F b q D k, F b q D l] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  classical
  let c : ι → ℂ := fun x => if x = k then s else if x = l then t else 0
  have hck : c k = s := by simp [c]
  have hcl : c l = t := by simp [c, hkl.symm]
  have hrel : ∑ x ∈ {k, l}, c x • F b q D x ^ 1 = 0 := by
    rw [Finset.sum_pair hkl, hck, hcl]; simpa using hst
  rw [relation_iff b q D {k, l} hq hD 1 one_pos c] at hrel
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
