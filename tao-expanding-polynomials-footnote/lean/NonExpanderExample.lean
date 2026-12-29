import Mathlib
open Polynomial

noncomputable section
namespace TaoPgh
variable {K : Type*} [Field K]

def sub (a b : K[X]) : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  MvPolynomial.aeval (fun i => if i = 0 then a else b)

def P : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) ^ 2

lemma sub_P (a b : K[X]) : sub a b (P (K := K)) = a * b * (a + b + 1) ^ 2 := by
  simp [sub, P]

lemma sub_poly (a b : K[X]) (F : K[X]) (i : Fin 2) :
    sub a b (Polynomial.aeval (MvPolynomial.X i) F) = F.comp (if i = 0 then a else b) := by
  rw [← Polynomial.aeval_algHom_apply]; simp [sub, Polynomial.comp_eq_aeval]

lemma sub_comp (a b : K[X]) (Q : K[X]) (R : MvPolynomial (Fin 2) K) :
    sub a b (Polynomial.aeval R Q) = Q.comp (sub a b R) := by
  rw [← Polynomial.aeval_algHom_apply, Polynomial.comp_eq_aeval]

/-- If `Q ∘ p = 0` with `Q ≠ 0`... we use: `Q.comp p` constant and `Q` nonconstant ⇒ `p` constant. -/
lemma natDeg_zero_of_comp {Q p : K[X]} (hQ : 0 < Q.natDegree) (h : (Q.comp p).natDegree = 0) :
    p.natDegree = 0 := by
  rw [natDegree_comp] at h
  rcases Nat.mul_eq_zero.mp h with h | h
  · omega
  · exact h

lemma deg3 (c : K) : ((X : K[X]) * (X + C c) ^ 2).natDegree = 3 := by
  have : (X : K[X]) * (X + C c) ^ 2 = (X + C c) ^ 2 * X := by ring
  rw [this, natDegree_mul_X (by
    exact pow_ne_zero _ (X_add_C_ne_zero c)), natDegree_pow, natDegree_X_add_C]

lemma sub_1X : sub (1 : K[X]) X (P (K := K)) = X * (X + C 2) ^ 2 := by
  rw [sub_P]; simp only [map_ofNat, C_ofNat]; ring

/-- The identity: `P(x², y²) = (x y (x² + y² + 1))²`. -/
theorem identity :
    MvPolynomial.aeval (fun i : Fin 2 => (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ 2) (P (K := K))
      = (MvPolynomial.X 0 * MvPolynomial.X 1 *
          (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1)) ^ 2 := by
  simp [P]; ring


lemma sub_line : sub (X : K[X]) (C (-1) - X) (P (K := K)) = 0 := by
  rw [sub_P]; simp

lemma natDegree_line : (C (-1) - X : K[X]).natDegree = 1 := by
  have : (C (-1) - X : K[X]) = -(X - C (-1)) := by ring
  rw [this, natDegree_neg, natDegree_X_sub_C]

lemma comp_line_ne_zero {F : K[X]} (hF : 0 < F.natDegree) : F.comp (C (-1) - X) ≠ 0 := by
  intro h
  have := congrArg natDegree h
  rw [natDegree_comp, natDegree_line] at this
  simp at this; omega

/-- `P` has no multiplicative structure `Q(F₁(u) F₂(v))`. -/
theorem not_mult (Q F1 F2 : K[X]) :
    P (K := K) ≠ Polynomial.aeval
      (Polynomial.aeval (MvPolynomial.X 0) F1 * Polynomial.aeval (MvPolynomial.X 1) F2) Q := by
  intro h
  have h1 := congrArg (sub (1 : K[X]) X) h
  have h0 := congrArg (sub (0 : K[X]) X) h
  have hl := congrArg (sub (X : K[X]) (C (-1) - X)) h
  rw [sub_comp, map_mul, sub_poly, sub_poly, sub_1X] at h1
  rw [sub_comp, map_mul, sub_poly, sub_poly] at h0
  rw [sub_comp, map_mul, sub_poly, sub_poly, sub_line] at hl
  simp only [Fin.isValue, ↓reduceIte, comp_X, Fin.one_eq_zero_iff, one_ne_zero] at h1 h0 hl
  rw [sub_P] at h0
  simp only [zero_mul, zero_add] at h0
  have e1 : F1.comp 1 = C (F1.eval 1) := by rw [← C_1, comp_C]
  have e0' : F1.comp 0 = C (F1.eval 0) := by rw [← C_0, comp_C]
  rw [e1] at h1
  rw [e0'] at h0
  have d1 := congrArg natDegree h1
  rw [deg3, natDegree_comp] at d1
  have hQ : 0 < Q.natDegree := by
    rcases Nat.eq_zero_or_pos Q.natDegree with h' | h'
    · rw [h'] at d1; omega
    · exact h'
  have hm : 0 < (C (F1.eval 1) * F2).natDegree := by
    rcases Nat.eq_zero_or_pos (C (F1.eval 1) * F2).natDegree with h' | h'
    · rw [h'] at d1; omega
    · exact h'
  have ha : F1.eval 1 ≠ 0 := by
    intro h'; rw [h', C_0, zero_mul, natDegree_zero] at hm; omega
  have hF2 : 0 < F2.natDegree := by
    rwa [natDegree_C_mul ha] at hm
  have d0 := congrArg natDegree h0
  rw [natDegree_zero, natDegree_comp] at d0
  have e0 : (C (F1.eval 0) * F2).natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp d0.symm with h' | h'
    · omega
    · exact h'
  have h00 : F1.eval 0 = 0 := by
    by_contra hne
    rw [natDegree_C_mul hne] at e0
    omega
  -- line
  have dl := congrArg natDegree hl
  rw [natDegree_zero, natDegree_comp] at dl
  have el : (F1 * F2.comp (C (-1) - X)).natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp dl.symm with h' | h' <;> [omega; exact h']
  rw [natDegree_eq_zero] at el
  obtain ⟨c, hc⟩ := el
  have hc0 : c = 0 := by
    have := congrArg (eval 0) hc
    simp [eval_mul, h00] at this; exact this
  rw [hc0, C_0] at hc
  rcases mul_eq_zero.mp hc.symm with h' | h'
  · subst h'; simp at ha
  · exact comp_line_ne_zero hF2 h'


/-- `P` has no additive structure `Q(F₁(u) + F₂(v))`. -/
theorem not_add (Q F1 F2 : K[X]) :
    P (K := K) ≠ Polynomial.aeval
      (Polynomial.aeval (MvPolynomial.X 0) F1 + Polynomial.aeval (MvPolynomial.X 1) F2) Q := by
  intro h
  have h1 := congrArg (sub (1 : K[X]) X) h
  have h0 := congrArg (sub (0 : K[X]) X) h
  rw [sub_comp, map_add, sub_poly, sub_poly, sub_1X] at h1
  rw [sub_comp, map_add, sub_poly, sub_poly, sub_P] at h0
  simp only [Fin.isValue, ↓reduceIte, comp_X, one_ne_zero, zero_mul] at h1 h0
  have e1 : F1.comp 1 = C (F1.eval 1) := by rw [← C_1, comp_C]
  have e0' : F1.comp 0 = C (F1.eval 0) := by rw [← C_0, comp_C]
  rw [e1] at h1
  rw [e0'] at h0
  have d1 := congrArg natDegree h1
  rw [deg3, natDegree_comp, natDegree_C_add] at d1
  have d0 := congrArg natDegree h0
  rw [natDegree_zero, natDegree_comp, natDegree_C_add] at d0
  rcases Nat.mul_eq_zero.mp d0.symm with h' | h' <;> rw [h'] at d1 <;> omega

lemma eval_sub (t : K) (a b : K[X]) (R : MvPolynomial (Fin 2) K) :
    (sub a b R).eval t = MvPolynomial.eval (fun i => if i = 0 then a.eval t else b.eval t) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp [sub]
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, eval_mul, hp, MvPolynomial.eval_X]
    congr 1
    simp only [sub, MvPolynomial.aeval_X]
    split_ifs <;> rfl

lemma const_of_comp_zero {H p : K[X]} (hH : 0 < H.natDegree) (h : 0 = H.comp p) :
    p = C (p.eval 0) := by
  have d := congrArg natDegree h
  rw [natDegree_zero, natDegree_comp] at d
  have : p.natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp d.symm with h' | h' <;> [omega; exact h']
  rw [natDegree_eq_zero] at this
  obtain ⟨c, rfl⟩ := this; simp

/-- `P` is not a composite `H(R(u,v))` with `deg H ≥ 2` (characteristic not 2). -/
theorem not_composite (h2 : (2 : K) ≠ 0) (H : K[X]) (R : MvPolynomial (Fin 2) K)
    (hH : 2 ≤ H.natDegree) : P (K := K) ≠ Polynomial.aeval R H := by
  intro h
  have hH0 : 0 < H.natDegree := by omega
  have h0 := congrArg (sub (0 : K[X]) X) h
  have hl := congrArg (sub (X : K[X]) (C (-1) - X)) h
  have hq := congrArg (sub (X : K[X]) 1) h
  rw [sub_comp, sub_P] at h0 hq
  rw [sub_comp, sub_line] at hl
  simp only [zero_mul] at h0
  have c0 := const_of_comp_zero hH0 h0
  have cl := const_of_comp_zero hH0 hl
  have k0 : (sub 0 X R).eval 1 = (sub 0 X R).eval (-1) := by rw [c0]; simp
  have kl : (sub X (C (-1) - X) R).eval 0 = (sub X (C (-1) - X) R).eval (-2) := by
    rw [cl]; simp
  have hq0 : (sub X 1 R).eval 0 = (sub X 1 R).eval (-2) := by
    rw [eval_sub] at k0 kl ⊢
    rw [eval_sub] at k0 kl ⊢
    simp only [eval_X, eval_zero, eval_C, eval_sub, eval_one] at k0 kl ⊢
    norm_num at k0 kl ⊢
    rw [k0, kl]
  -- degree of q
  have dq := congrArg natDegree hq
  have hx : (X : K[X]) * 1 * (X + 1 + 1) ^ 2 = X * (X + C 2) ^ 2 := by
    rw [show (C 2 : K[X]) = 1 + 1 by rw [show (2 : K) = 1 + 1 by norm_num, C_add, C_1]]; ring
  rw [hx, deg3, natDegree_comp] at dq
  have hq1 : (sub X 1 R).natDegree = 1 := by
    rcases Nat.lt_or_ge (sub (X : K[X]) 1 R).natDegree 2 with h' | h'
    · interval_cases hd : (sub (X : K[X]) 1 R).natDegree <;> omega
    · nlinarith
  have := eq_X_add_C_of_natDegree_le_one hq1.le
  set q := sub (X : K[X]) 1 R
  have ha : q.coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr (show q ≠ 0 by intro h'; rw [h'] at hq1; simp at hq1)
    rwa [leadingCoeff, hq1] at this
  rw [this] at hq0
  simp at hq0
  rcases hq0 with h' | h'
  · exact ha h'
  · exact h2 h'

end TaoPgh
