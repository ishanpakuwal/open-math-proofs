import Mathlib

open Matrix Polynomial Finset

namespace Terw

variable {K : Type*} [Field K] {d : ℕ}

/-- A complete system of nonzero orthogonal idempotents indexed by `Fin (d+1)`. -/
structure IsIdemSys (P : Fin (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) K) : Prop where
  mul : ∀ i j, P i * P j = if i = j then P i else 0
  sum : ∑ i, P i = 1
  ne : ∀ i, P i ≠ 0

lemma expand {P : Fin (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) K} (h : IsIdemSys P)
    (x : Fin (d+1) → K) : x = ∑ j, P j *ᵥ x := by
  rw [← sum_mulVec, h.sum, one_mulVec]

lemma IsIdemSys.rank_one {P : Fin (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) K} (h : IsIdemSys P)
    (i : Fin (d+1)) {x : Fin (d+1) → K} (hx : P i *ᵥ x ≠ 0) (y : Fin (d+1) → K) :
    ∃ a : K, P i *ᵥ y = a • (P i *ᵥ x) := by
  have hex : ∀ j, ∃ z, P j *ᵥ z ≠ 0 := by
    intro j; by_contra hc; push_neg at hc
    exact h.ne j (ext_iff_mulVec.2 fun v => by simp [hc v])
  choose z hz using hex
  set w : Fin (d+1) → Fin (d+1) → K := fun j => P j *ᵥ z j with hw
  have hPw : ∀ i j, P i *ᵥ w j = if i = j then w i else 0 := by
    intro i j; simp only [hw, mulVec_mulVec, h.mul]
    split_ifs with e
    · subst e; rfl
    · simp
  have li : LinearIndependent K w := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := congrArg (P i *ᵥ ·) hg
    simp only [mulVec_sum, mulVec_smul, hPw, smul_ite, smul_zero, Finset.sum_ite_eq, if_pos hi,
      mulVec_zero] at this
    exact (smul_eq_zero.1 this).resolve_right (hz i)
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp)
  have rep : ∀ y, ∃ c : Fin (d+1) → K, P i *ᵥ y = c i • w i := by
    intro y
    have hy : y ∈ Submodule.span K (Set.range w) := sp ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hy
    refine ⟨c, ?_⟩
    rw [← hc]
    simp [mulVec_sum, mulVec_smul, hPw]
  obtain ⟨c, hc⟩ := rep x
  obtain ⟨c', hc'⟩ := rep y
  have h0 : c i ≠ 0 := by
    rintro h0; apply hx; rw [hc, h0, zero_smul]
  exact ⟨c' i / c i, by rw [hc', hc, smul_smul, div_mul_cancel₀ _ h0]⟩

lemma mul_aeval {Q M : Matrix (Fin (d+1)) (Fin (d+1)) K} {θ : K} (h : Q * M = θ • Q)
    (p : K[X]) : Q * aeval M p = p.eval θ • Q := by
  have hk : ∀ k : ℕ, Q * M ^ k = θ ^ k • Q := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, h, smul_smul, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq, add_smul]
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
      hk, eval_monomial, smul_smul]

lemma mulVec_aeval {Q M : Matrix (Fin (d+1)) (Fin (d+1)) K} {θ : K} (h : Q * M = θ • Q)
    (p : K[X]) (x : Fin (d+1) → K) : Q *ᵥ (aeval M p *ᵥ x) = p.eval θ • (Q *ᵥ x) := by
  rw [mulVec_mulVec, mul_aeval h, smul_mulVec]

lemma IsIdemSys.mul_sum {P : Fin (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) K} (h : IsIdemSys P)
    (θ : Fin (d+1) → K) (i : Fin (d+1)) : P i * (∑ j, θ j • P j) = θ i • P i := by
  rw [Finset.mul_sum]
  simp only [mul_smul_comm, h.mul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

section Cyclic

variable {P : Fin (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) K} (h : IsIdemSys P)
  {M : Matrix (Fin (d+1)) (Fin (d+1)) K}
  (hz : ∀ i j : Fin (d+1), (j : ℕ) + 1 < i → P i * M * P j = 0)
  (hnz : ∀ i j : Fin (d+1), (j : ℕ) + 1 = i → P i * M * P j ≠ 0)
  {w : Fin (d+1) → K} (hw : P 0 *ᵥ w = w) (hw0 : w ≠ 0)
include h hz hw

lemma cyc_zero : ∀ m : ℕ, ∀ i : Fin (d+1), m < (i : ℕ) → P i *ᵥ (M ^ m *ᵥ w) = 0 := by
  intro m
  induction m with
  | zero =>
    intro i hi
    rw [pow_zero, one_mulVec, ← hw, mulVec_mulVec, h.mul, if_neg]
    · simp
    · rintro rfl; simp at hi
  | succ m ih =>
    intro i hi
    rw [pow_succ', ← mulVec_mulVec, expand h (M ^ m *ᵥ w), mulVec_sum, mulVec_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec]
    by_cases hj : m < (j : ℕ)
    · rw [← mulVec_mulVec, ih j hj, mulVec_zero]
    · rw [hz i j (by omega), zero_mulVec]

omit hz in
include hz hnz hw0 in
lemma cyc_ne : ∀ m : ℕ, (hm : m < d + 1) → P ⟨m, hm⟩ *ᵥ (M ^ m *ᵥ w) ≠ 0 := by
  intro m
  induction m with
  | zero => intro hm; simpa [hw] using hw0
  | succ m ih =>
    intro hm
    have hm' : m < d + 1 := by omega
    rw [pow_succ', ← mulVec_mulVec, expand h (M ^ m *ᵥ w), mulVec_sum, mulVec_sum,
      Finset.sum_eq_single ⟨m, hm'⟩]
    · rw [mulVec_mulVec, mulVec_mulVec]
      set N := P ⟨m+1, hm⟩ * M * P ⟨m, hm'⟩ with hN
      have hne : N ≠ 0 := hnz ⟨m+1, hm⟩ ⟨m, hm'⟩ rfl
      have hNP : N * P ⟨m, hm'⟩ = N := by rw [hN, mul_assoc, h.mul, if_pos rfl]
      intro hc
      apply hne
      apply ext_iff_mulVec.2
      intro y
      obtain ⟨a, ha⟩ := h.rank_one ⟨m, hm'⟩ (ih hm') y
      have hc' : N *ᵥ (M ^ m *ᵥ w) = 0 := hc
      calc N *ᵥ y = (N * P ⟨m, hm'⟩) *ᵥ y := by rw [hNP]
        _ = a • ((N * P ⟨m, hm'⟩) *ᵥ (M ^ m *ᵥ w)) := by rw [← mulVec_mulVec, ha, mulVec_smul,
              mulVec_mulVec]
        _ = 0 *ᵥ y := by rw [hNP, hc', smul_zero, zero_mulVec]
    · intro j _ hj
      rw [mulVec_mulVec, mulVec_mulVec]
      by_cases hj' : m < (j : ℕ)
      · rw [← mulVec_mulVec, cyc_zero h hz hw m j hj', mulVec_zero]
      · rw [hz ⟨m+1, hm⟩ j (by
          have : (j : ℕ) ≠ m := fun e => hj (Fin.ext e)
          simp only; omega), zero_mulVec]
    · simp

lemma cyc_poly_zero (p : K[X]) (i : Fin (d+1)) (hi : p.natDegree < (i : ℕ)) :
    P i *ᵥ (aeval M p *ᵥ w) = 0 := by
  rw [aeval_eq_sum_range, sum_mulVec, mulVec_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [smul_mulVec, mulVec_smul, cyc_zero h hz hw k i (by simp at hk; omega), smul_zero]

/-- The cyclic subspace generated by `w` under `M` is everything. -/
lemma cyc_span (hnz : ∀ i j : Fin (d+1), (j : ℕ) + 1 = i → P i * M * P j ≠ 0) (hw0 : w ≠ 0)
    (x : Fin (d+1) → K) : ∃ p : K[X], x = aeval M p *ᵥ w := by
  let C : Submodule K (Fin (d+1) → K) :=
    { carrier := {x | ∃ p : K[X], x = aeval M p *ᵥ w}
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, by rw [map_add, add_mulVec]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c _ ⟨p, rfl⟩
        exact ⟨C c * p, by rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, smul_mulVec]⟩ }
  have key : ∀ k : ℕ, ∀ hk : k < d + 1, ∀ x, P ⟨k, hk⟩ *ᵥ x ∈ C := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk x
      set y := M ^ k *ᵥ w with hy
      have yC : y ∈ C := ⟨X ^ k, by simp [hy]⟩
      have hPy : P ⟨k, hk⟩ *ᵥ y ∈ C := by
        have e := expand h y
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin (d+1)))] at e
        have : P ⟨k, hk⟩ *ᵥ y = y - ∑ j ∈ Finset.univ.erase ⟨k, hk⟩, P j *ᵥ y := by
          rw [eq_sub_iff_add_eq]; exact e.symm
        rw [this]
        refine C.sub_mem yC (C.sum_mem fun j hj => ?_)
        have hjk : j ≠ ⟨k, hk⟩ := Finset.ne_of_mem_erase hj
        by_cases hlt : (j : ℕ) < k
        · exact ih j hlt j.2 y
        · rw [hy, cyc_zero h hz hw k j (by
            have : (j : ℕ) ≠ k := fun e => hjk (Fin.ext e)
            omega)]
          exact C.zero_mem
      obtain ⟨a, ha⟩ := h.rank_one ⟨k, hk⟩ (cyc_ne h hz hnz hw hw0 k hk) x
      rw [ha]; exact C.smul_mem a hPy
  have : x ∈ C := by
    rw [expand h x]
    exact C.sum_mem fun j _ => key j j.2 x
  exact this

end Cyclic

/-- A Leonard system in `Mat_{d+1}(K)` (Terwilliger, Definition 2.2), with each multiplicity-free
element given together with its eigenvalues and primitive idempotents: `A = ∑ θ i • E i`, the `E i`
nonzero orthogonal idempotents summing to `1`, and the `θ i` mutually distinct. -/
structure LeonardSystem (K : Type*) [Field K] (d : ℕ) where
  A : Matrix (Fin (d+1)) (Fin (d+1)) K
  As : Matrix (Fin (d+1)) (Fin (d+1)) K
  θ : Fin (d+1) → K
  θs : Fin (d+1) → K
  E : Fin (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) K
  Es : Fin (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) K
  θ_inj : Function.Injective θ
  θs_inj : Function.Injective θs
  E_mul : ∀ i j, E i * E j = if i = j then E i else 0
  Es_mul : ∀ i j, Es i * Es j = if i = j then Es i else 0
  E_sum : ∑ i, E i = 1
  Es_sum : ∑ i, Es i = 1
  E_ne : ∀ i, E i ≠ 0
  Es_ne : ∀ i, Es i ≠ 0
  A_eq : A = ∑ i, θ i • E i
  As_eq : As = ∑ i, θs i • Es i
  /-- `E_0, ..., E_d` is an idempotent sequence for `A, A*`. -/
  E_tri : ∀ i j : Fin (d+1), ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) → E i * As * E j = 0
  E_tri_ne : ∀ i j : Fin (d+1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → E i * As * E j ≠ 0
  /-- `E*_0, ..., E*_d` is a dual idempotent sequence for `A, A*`. -/
  Es_tri : ∀ i j : Fin (d+1), ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) → Es i * A * Es j = 0
  Es_tri_ne : ∀ i j : Fin (d+1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → Es i * A * Es j ≠ 0

end Terw
