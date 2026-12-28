import Terwilliger.Basic

open Matrix Polynomial Finset

namespace Terw

variable {K : Type*} [Field K] {d : ℕ}

namespace LeonardSystem

variable (Φ : LeonardSystem K d)

lemma E_sys : IsIdemSys Φ.E := ⟨Φ.E_mul, Φ.E_sum, Φ.E_ne⟩
lemma Es_sys : IsIdemSys Φ.Es := ⟨Φ.Es_mul, Φ.Es_sum, Φ.Es_ne⟩

lemma Erev_sys : IsIdemSys (fun i => Φ.E (Fin.rev i)) := by
  refine ⟨fun i j => ?_, ?_, fun i => Φ.E_ne _⟩
  · rw [Φ.E_mul]; simp [Fin.rev_inj]
  · rw [← Φ.E_sum]; exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)

lemma E_mul_A (i : Fin (d+1)) : Φ.E i * Φ.A = Φ.θ i • Φ.E i := by
  rw [Φ.A_eq]; exact Φ.E_sys.mul_sum _ i
lemma Es_mul_As (i : Fin (d+1)) : Φ.Es i * Φ.As = Φ.θs i • Φ.Es i := by
  rw [Φ.As_eq]; exact Φ.Es_sys.mul_sum _ i

/-- The one-sided lemma: if a subalgebra contains `E*_0, ..., E*_r, E_r, ..., E_d`, then it moves
any nonzero vector of `E*_0 V` to every vector of `V`. -/
theorem left (r : Fin (d+1)) (B : Subalgebra K (Matrix (Fin (d+1)) (Fin (d+1)) K))
    (hB1 : ∀ k, k ≤ r → Φ.Es k ∈ B) (hB2 : ∀ j, r ≤ j → Φ.E j ∈ B)
    {v : Fin (d+1) → K} (hv : Φ.Es 0 *ᵥ v = v) (hv0 : v ≠ 0) :
    ∀ x, ∃ X ∈ B, X *ᵥ v = x := by
  -- the A-cyclic model from v
  have hzA : ∀ i j : Fin (d+1), (j : ℕ) + 1 < i → Φ.Es i * Φ.A * Φ.Es j = 0 :=
    fun i j h => Φ.Es_tri i j (Or.inr h)
  have hnzA : ∀ i j : Fin (d+1), (j : ℕ) + 1 = i → Φ.Es i * Φ.A * Φ.Es j ≠ 0 :=
    fun i j h => Φ.Es_tri_ne i j (Or.inr h)
  -- the A*-cyclic model from u ∈ E_d V, with the E's in reverse order
  obtain ⟨y0, hy0⟩ : ∃ y, Φ.E (Fin.last d) *ᵥ y ≠ 0 := by
    by_contra hc; push_neg at hc
    exact Φ.E_ne (Fin.last d) (ext_iff_mulVec.2 fun x => by simp [hc x])
  set u := Φ.E (Fin.last d) *ᵥ y0 with hu_def
  have hu : Φ.E (Fin.rev 0) *ᵥ u = u := by
    rw [Fin.rev_zero, hu_def, mulVec_mulVec, Φ.E_mul, if_pos rfl]
  have hzS : ∀ i j : Fin (d+1), (j : ℕ) + 1 < i →
      Φ.E (Fin.rev i) * Φ.As * Φ.E (Fin.rev j) = 0 :=
    fun i j h => Φ.E_tri _ _ (Or.inl (by simp only [Fin.val_rev]; omega))
  have hnzS : ∀ i j : Fin (d+1), (j : ℕ) + 1 = i →
      Φ.E (Fin.rev i) * Φ.As * Φ.E (Fin.rev j) ≠ 0 :=
    fun i j h => Φ.E_tri_ne _ _ (Or.inl (by simp only [Fin.val_rev]; omega))
  -- N1: every E_j v ≠ 0, and every E*_l u ≠ 0
  have N1 : ∀ j, Φ.E j *ᵥ v ≠ 0 := by
    intro j hj
    apply Φ.E_ne j
    apply ext_iff_mulVec.2
    intro x
    obtain ⟨p, rfl⟩ := cyc_span Φ.Es_sys hzA hv hnzA hv0 x
    rw [mulVec_aeval (Φ.E_mul_A j), hj, smul_zero, zero_mulVec]
  have N1s : ∀ l, Φ.Es l *ᵥ u ≠ 0 := by
    intro l hl
    apply Φ.Es_ne l
    apply ext_iff_mulVec.2
    intro x
    obtain ⟨p, rfl⟩ := cyc_span Φ.Erev_sys hzS hu hnzS (by simpa using hy0) x
    rw [mulVec_aeval (Φ.Es_mul_As l), hl, smul_zero, zero_mulVec]
  -- the subspace W = B v
  let W : Submodule K (Fin (d+1) → K) :=
    { carrier := {x | ∃ X ∈ B, X *ᵥ v = x}
      add_mem' := by
        rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
        exact ⟨X + Y, B.add_mem hX hY, add_mulVec _ _ _⟩
      zero_mem' := ⟨0, B.zero_mem, zero_mulVec _⟩
      smul_mem' := by
        rintro c _ ⟨X, hX, rfl⟩
        exact ⟨c • X, B.smul_mem hX c, smul_mulVec _ _ _⟩ }
  have hvW : v ∈ W := ⟨1, B.one_mem, one_mulVec _⟩
  have inv : ∀ x ∈ W, ∀ Y ∈ B, Y *ᵥ x ∈ W := by
    rintro _ ⟨X, hX, rfl⟩ Y hY
    exact ⟨Y * X, B.mul_mem hY hX, (mulVec_mulVec _ _ _).symm⟩
  -- S2, S3
  have S2 : ∀ j, r ≤ j → ∀ x, Φ.E j *ᵥ x ∈ W := by
    intro j hj x
    obtain ⟨a, ha⟩ := Φ.E_sys.rank_one j (N1 j) x
    rw [ha]; exact W.smul_mem a (inv v hvW _ (hB2 j hj))
  have S3 : ∀ z, (∀ j : Fin (d+1), j < r → Φ.E j *ᵥ z = 0) → z ∈ W := by
    intro z hz
    rw [expand Φ.E_sys z]
    refine W.sum_mem fun j _ => ?_
    by_cases hj : j < r
    · rw [hz j hj]; exact W.zero_mem
    · exact S2 j (not_lt.1 hj) z
  -- the polynomial q = ∏_{l > r} (X - θ*_l)
  set q : K[X] := ∏ l ∈ Finset.Ioi r, (X - C (Φ.θs l)) with hq
  have qmon : q.Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have qdeg : q.natDegree = d - r := by
    rw [hq, natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]
    simp [Fin.card_Ioi]
  have qne : ∀ l, l ≤ r → q.eval (Φ.θs l) ≠ 0 := by
    intro l hl
    rw [hq, eval_prod, Finset.prod_ne_zero_iff]
    intro m hm
    rw [Finset.mem_Ioi] at hm
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro e; have := Φ.θs_inj e; subst this; exact absurd hl (not_le.2 hm)
  have qz : ∀ l, r < l → q.eval (Φ.θs l) = 0 := by
    intro l hl
    rw [hq, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_Ioi.2 hl) (by simp)
  -- low-degree polynomials in A* applied to u have no E_j-component for j < r
  have low : ∀ p : K[X], p.natDegree ≤ d - r → aeval Φ.As p *ᵥ u ∈ W := by
    intro p hp
    apply S3
    intro j hj
    have := cyc_poly_zero Φ.Erev_sys hzS hu p (Fin.rev j)
      (by simp only [Fin.val_rev]; have : (j : ℕ) < r := hj; omega)
    simpa using this
  -- S4
  have S4 : ∀ l, l ≤ r → ∀ x, Φ.Es l *ᵥ x ∈ W := by
    intro l hl x
    have hyW := low q qdeg.le
    have hne : Φ.Es l *ᵥ (aeval Φ.As q *ᵥ u) ≠ 0 := by
      rw [mulVec_aeval (Φ.Es_mul_As l)]
      exact smul_ne_zero (qne l hl) (N1s l)
    obtain ⟨a, ha⟩ := Φ.Es_sys.rank_one l hne x
    rw [ha]; exact W.smul_mem a (inv _ hyW _ (hB1 l hl))
  have S5 : ∀ z, (∀ l : Fin (d+1), r < l → Φ.Es l *ᵥ z = 0) → z ∈ W := by
    intro z hz
    rw [expand Φ.Es_sys z]
    refine W.sum_mem fun l _ => ?_
    by_cases hl : r < l
    · rw [hz l hl]; exact W.zero_mem
    · exact S4 l (not_lt.1 hl) z
  -- conclusion
  intro x
  obtain ⟨p, rfl⟩ := cyc_span Φ.Erev_sys hzS hu hnzS (by simpa using hy0) x
  have hxW : aeval Φ.As p *ᵥ u ∈ W := by
    rw [← modByMonic_add_div p q, map_add, add_mulVec]
    refine W.add_mem (low _ ((natDegree_modByMonic_le p qmon).trans qdeg.le)) (S5 _ ?_)
    intro l hl
    rw [mulVec_aeval (Φ.Es_mul_As l), eval_mul, qz l hl, zero_mul, zero_smul]
  exact hxW

end LeonardSystem

end Terw
