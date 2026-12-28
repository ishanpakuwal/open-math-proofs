import KunzerWirsing.Corrected
open Polynomial
set_option linter.unusedSectionVars false

namespace KW

variable (K : Type) [Field K] (p ρ : ℕ) [hp : Fact p.Prime] [CharP K p]

lemma g_monic : (g K p ρ).Monic := by
  unfold g Yc; exact monic_X.mul ((monic_X_sub_C _).pow _)

lemma g_natDegree (hρ : 1 ≤ ρ) : (g K p ρ).natDegree = p ^ ρ := by
  have hq := q_ge p ρ hρ
  unfold g Yc
  rw [monic_X.natDegree_mul ((monic_X_sub_C _).pow _), (monic_X_sub_C _).natDegree_pow,
    natDegree_X, natDegree_X_sub_C]
  omega

lemma h_monic (hρ : 1 ≤ ρ) (i : ℕ) :
    (h K p ρ i).Monic ∧ (h K p ρ i).natDegree = (p ^ ρ) ^ i := by
  have hq := q_ge p ρ hρ
  induction i with
  | zero => simp [h]
  | succ i ih =>
    simp only [h]
    refine ⟨ih.1.comp (g_monic K p ρ) (by rw [g_natDegree K p ρ hρ]; omega), ?_⟩
    rw [natDegree_comp, ih.2, g_natDegree K p ρ hρ, pow_succ]

/-- Reduction mod `Y`: `g ≡ X^q`, so `h_i ≡ X^(q^i)`. -/
lemma h_map_constantCoeff (hρ : 1 ≤ ρ) (i : ℕ) :
    (h K p ρ i).map (constantCoeff : R K →+* K) = X ^ ((p ^ ρ) ^ i) := by
  have hq := q_ge p ρ hρ
  have hg : (g K p ρ).map (constantCoeff : R K →+* K) = X ^ (p ^ ρ) := by
    unfold g Yc
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
    simp only [constantCoeff_apply, coeff_X_zero, map_zero, sub_zero]
    rw [← pow_succ']; congr 1; omega
  induction i with
  | zero => simp [h]
  | succ i ih =>
    simp only [h]
    rw [Polynomial.map_comp, ih, hg, X_pow_comp, ← pow_mul, pow_succ, mul_comm]

lemma X_dvd_coeff_h (hρ : 1 ≤ ρ) (i n : ℕ) (hn : n < (p ^ ρ) ^ i) :
    (X : R K) ∣ (h K p ρ i).coeff n := by
  rw [X_dvd_iff]
  have := congrArg (fun f => f.coeff n) (h_map_constantCoeff K p ρ hρ i)
  simp only [coeff_map, coeff_X_pow, constantCoeff_apply] at this
  rw [this]; simp; omega

lemma X_dvd_h (i : ℕ) : (X : A K) ∣ h K p ρ i := by
  induction i with
  | zero => simp [h]
  | succ i ih =>
    obtain ⟨r, hr⟩ := ih
    simp only [h, hr, mul_comp, X_comp]
    unfold g
    exact ⟨_, mul_assoc _ _ _⟩

lemma h_coeff_zero (i : ℕ) : (h K p ρ i).coeff 0 = 0 := by
  obtain ⟨r, hr⟩ := X_dvd_h K p ρ i
  rw [hr, mul_coeff_zero, coeff_X_zero, zero_mul]

/-- The polynomial `h_i(X) - Y` over `F_q[Y]`. -/
noncomputable def μ0 (i : ℕ) : A K := h K p ρ i - Yc K

lemma μ0_monic (hρ : 1 ≤ ρ) (i : ℕ) :
    (μ0 K p ρ i).Monic ∧ (μ0 K p ρ i).natDegree = (p ^ ρ) ^ i := by
  have hq := q_ge p ρ hρ
  obtain ⟨hm, hd⟩ := h_monic K p ρ hρ i
  have hpos : 0 < (p ^ ρ) ^ i := pow_pos (by omega) _
  unfold μ0 Yc
  refine ⟨hm.sub_of_left ?_, by rw [natDegree_sub_C, hd]⟩
  refine lt_of_le_of_lt degree_C_le ?_
  rw [degree_eq_natDegree hm.ne_zero, hd]; exact_mod_cast hpos


/-- **Eisenstein at `Y`**: `h_i(X) - Y` is irreducible over `F_q[Y]`. -/
theorem μ0_irreducible (hρ : 1 ≤ ρ) (i : ℕ) : Irreducible (μ0 K p ρ i) := by
  obtain ⟨hm, hd⟩ := μ0_monic K p ρ hρ i
  have hq := q_ge p ρ hρ
  have hpos : 0 < (p ^ ρ) ^ i := pow_pos (by omega) _
  have hP : (Ideal.span {(X : R K)}).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff]; exact (Ideal.ne_top_iff_one _).mp hP.ne_top
  · intro n hn
    rw [degree_eq_natDegree hm.ne_zero, hd, Nat.cast_lt] at hn
    rw [Ideal.mem_span_singleton]
    unfold μ0 Yc
    rw [coeff_sub, coeff_C]
    refine dvd_sub (X_dvd_coeff_h K p ρ hρ i n hn) ?_
    split_ifs <;> simp
  · rw [degree_eq_natDegree hm.ne_zero, hd]; exact_mod_cast hpos
  · unfold μ0 Yc
    rw [coeff_sub, coeff_C_zero, h_coeff_zero, zero_sub, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, dvd_neg]
    intro hdvd
    have := natDegree_le_of_dvd hdvd X_ne_zero
    simp at this

/-- **Gauss**: `h_i(X) - Y` stays irreducible over `F_q(Y)`. -/
theorem μ0_irreducible_ratFunc (hρ : 1 ≤ ρ) (i : ℕ) :
    Irreducible ((μ0 K p ρ i).map (algebraMap (R K) (RatFunc K))) :=
  ((μ0_monic K p ρ hρ i).1.irreducible_iff_irreducible_map_fraction_map).mp
    (μ0_irreducible K p ρ hρ i)

end KW
