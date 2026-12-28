/-
Minimal kinematics for the generalized biadjoint amplitudes of Cachazo, Early, Guevara and Mizera.
AI-assisted proof (Claude).

F. Cachazo and N. Early, "Minimal Kinematics: An All k and n Peek into Trop+ G(k,n)",
arXiv:2003.07958, SIGMA 17 (2021), 078, conjecture the formula (2.4) for the amplitude for all k and n.
Here k = m+1, n = N+1, the labels 1, …, n-1 are the elements of ZMod N, and the point n is `none`.

Main results (end of the file):
* `solutions`           : the scattering equations have exactly one solution, the Veronese configuration;
* `reduced_determinant` : equation (5.1) for the reduced determinant of the Hessian;
* `amplitude`           : equation (2.4) for the amplitude.
All three hold over every field, for all k ≥ 2, n ≥ k+2 and all distinct x_1, …, x_{n-1}.
-/
import Mathlib
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Part1
open Finset Polynomial
namespace MinKin
noncomputable section
variable {F : Type*} [Field F] {N : ℕ} [NeZero N] {m : ℕ}

/-- the `r`-th point of the cyclic window starting at `i` -/
def pt (i : ZMod N) (r : ℕ) : ZMod N := i + (r : ZMod N)

lemma pt_inj {i : ZMod N} {r s : ℕ} (hr : r < N) (hs : s < N) (h : pt i r = pt i s) : r = s := by
  have h1 : ((r : ℕ) : ZMod N) = s := by simpa [pt] using h
  have h2 := (ZMod.natCast_eq_natCast_iff' r s N).1 h1
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at h2

lemma pt_zero (i : ZMod N) : pt i 0 = i := by simp [pt]
lemma pt_succ (i : ZMod N) (r : ℕ) : pt i (r+1) = pt (i+1) r := by simp [pt]; ring
lemma pt_sub_succ (i : ZMod N) (r : ℕ) : pt (i-1) (r+1) = pt i r := by simp [pt]

variable (x : ZMod N → F)

/-- Lagrange polynomials of the window `[i, i+n-1]` -/
def bas (n : ℕ) (i : ZMod N) (r : Fin n) : F[X] := Lagrange.basis univ (fun s : Fin n => x (pt i s)) r
/-- the Lagrange polynomial attached to the point `p`, zero if `p` is not in the window -/
def lag (n : ℕ) (i p : ZMod N) : F[X] := ∑ r : Fin n, if pt i r = p then bas x n i r else 0
/-- interpolation on a window -/
def itp (n : ℕ) (i : ZMod N) (h : ZMod N → F) : F[X] := ∑ r : Fin n, C (h (pt i r)) * bas x n i r
/-- node polynomial of a window -/
def om (n : ℕ) (i : ZMod N) : F[X] := ∏ r : Fin n, (X - C (x (pt i r)))

variable {x} (hx : Function.Injective x)
include hx

lemma nodes_inj {n : ℕ} (hn : n ≤ N) (i : ZMod N) :
    Function.Injective (fun s : Fin n => x (pt i s)) := by
  intro r s h
  exact Fin.ext (pt_inj (by omega) (by omega) (hx h))

lemma eval_bas {n : ℕ} (hn : n ≤ N) (i : ZMod N) (r s : Fin n) :
    (bas x n i r).eval (x (pt i s)) = if s = r then 1 else 0 := by
  have hi := (nodes_inj hx hn i).injOn (s := (univ : Finset (Fin n)))
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self hi (mem_univ _)
  · exact Lagrange.eval_basis_of_ne (v := fun s : Fin n => x (pt i s)) (Ne.symm h) (mem_univ s)

lemma deg_bas {n : ℕ} (hn : n ≤ N) (i : ZMod N) (r : Fin n) : (bas x n i r).degree < n := by
  rw [bas, Lagrange.degree_basis ((nodes_inj hx hn i).injOn) (mem_univ r)]
  have := r.2
  simp only [card_univ, Fintype.card_fin]
  exact_mod_cast Nat.sub_lt (by omega) one_pos

lemma eval_itp {n : ℕ} (hn : n ≤ N) (i : ZMod N) (h : ZMod N → F) (s : ℕ) (hs : s < n) :
    (itp x n i h).eval (x (pt i s)) = h (pt i s) := by
  rw [itp, eval_finsetSum]
  have : ∀ r : Fin n, (C (h (pt i r)) * bas x n i r).eval (x (pt i s))
      = if (⟨s, hs⟩ : Fin n) = r then h (pt i r) else 0 := by
    intro r
    rw [eval_mul, eval_C, eval_bas hx hn i r ⟨s, hs⟩]; split_ifs <;> simp
  rw [sum_congr rfl fun r _ => this r]; simp

lemma deg_sum_lt {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → F[X]) (h : ∀ i ∈ s, (f i).degree < n) :
    (∑ i ∈ s, f i).degree < n := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (by exact WithBot.bot_lt_coe n)]; exact h

lemma deg_itp {n : ℕ} (hn : n ≤ N) (i : ZMod N) (h : ZMod N → F) : (itp x n i h).degree < n := by
  apply deg_sum_lt hx
  intro r _
  rw [← smul_eq_C_mul]; exact lt_of_le_of_lt (degree_smul_le _ _) (deg_bas hx hn i r)

lemma lag_eq_itp (n : ℕ) (i p : ZMod N) : lag x n i p = itp x n i (fun q => if q = p then 1 else 0) := by
  apply sum_congr rfl; intro r _; by_cases h : pt i r = p <;> simp [h]

omit hx in
lemma om_monic (n : ℕ) (i : ZMod N) : (om x n i).Monic := monic_prod_of_monic _ _ fun r _ => monic_X_sub_C _
omit hx in
lemma om_deg (n : ℕ) (i : ZMod N) : (om x n i).natDegree = n := by
  rw [om, natDegree_prod_of_monic _ _ fun r _ => monic_X_sub_C _]; simp
omit hx in
lemma eval_om (n : ℕ) (i : ZMod N) (s : ℕ) (hs : s < n) : (om x n i).eval (x (pt i s)) = 0 := by
  rw [om, eval_prod]; exact prod_eq_zero (mem_univ (⟨s, hs⟩ : Fin n)) (by simp)

/-- polynomials of degree `≤ m` agreeing on a window of `m+1` points are equal -/
lemma eq_of_window {n : ℕ} (hn : n ≤ N) (i : ZMod N) {P Q : F[X]} (hP : P.degree < n) (hQ : Q.degree < n)
    (h : ∀ s < n, P.eval (x (pt i s)) = Q.eval (x (pt i s))) : P = Q := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := (univ : Finset (Fin n)))
    ((nodes_inj hx hn i).injOn)
  · simpa using hP
  · simpa using hQ
  · intro r _; exact h r r.2

omit hx in
lemma deg_mul_lin {n : ℕ} {P : F[X]} (a : F) (h : P.degree < n) :
    ((X - C a) * P).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [degree_mul, degree_X_sub_C]
  by_cases hP : P = 0
  · subst hP; simp
  · rw [degree_eq_natDegree hP] at h ⊢
    have : P.natDegree < n := by exact_mod_cast h
    exact_mod_cast (by omega : 1 + P.natDegree < n + 1)

/-- multiplication by `X - x_e`, last point -/
lemma itp_last (hn : m + 1 ≤ N) (i : ZMod N) (h : ZMod N → F) :
    itp x (m+1) i (fun b => (x b - x (pt i m)) * h b) = (X - C (x (pt i m))) * itp x m i h := by
  apply eq_of_window hx hn i (deg_itp hx hn i _) (deg_mul_lin _ (deg_itp hx (by omega) i _))
  intro s hs
  rw [eval_itp hx hn i _ s hs, eval_mul]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h1 | h1
  · rw [eval_itp hx (by omega) i _ s h1]; simp
  · subst h1; simp

/-- multiplication by `X - x_i`, first point -/
lemma itp_first (hn : m + 1 ≤ N) (i : ZMod N) (h : ZMod N → F) :
    itp x (m+1) i (fun b => (x b - x i) * h b) = (X - C (x i)) * itp x m (i+1) h := by
  apply eq_of_window hx hn i (deg_itp hx hn i _) (deg_mul_lin _ (deg_itp hx (by omega) _ _))
  intro s hs
  rw [eval_itp hx hn i _ s hs, eval_mul]
  rcases s with _ | s
  · simp [pt_zero]
  · rw [pt_succ, eval_itp hx (by omega) _ _ s (by omega)]; simp

omit hx in
lemma itp_add (n : ℕ) (i : ZMod N) (h g : ZMod N → F) : itp x n i (h + g) = itp x n i h + itp x n i g := by
  simp [itp, add_mul, sum_add_distrib]
omit hx in
lemma itp_smul (n : ℕ) (i : ZMod N) (c : F) (h : ZMod N → F) :
    itp x n i (fun b => c * h b) = C c * itp x n i h := by
  simp [itp, mul_sum, mul_assoc]
omit hx in
lemma itp_sub (n : ℕ) (i : ZMod N) (h g : ZMod N → F) :
    itp x n i (fun b => h b - g b) = itp x n i h - itp x n i g := by
  simp [itp, sub_mul, sum_sub_distrib]

/-- `(x_i - x_{i+m}) ℓ_p^{[i,i+m]} = (X - x_{i+m}) ℓ_p^{[i,i+m-1]} - (X - x_i) ℓ_p^{[i+1,i+m]}` -/
lemma lag_split (hn : m + 1 ≤ N) (i p : ZMod N) :
    C (x i - x (pt i m)) * lag x (m+1) i p
      = (X - C (x (pt i m))) * lag x m i p - (X - C (x i)) * lag x m (i+1) p := by
  simp only [lag_eq_itp hx]
  rw [← itp_last hx hn, ← itp_first hx hn, ← itp_smul, ← itp_sub]
  congr 1; funext b; ring

/-- leading coefficient of the interpolation, i.e. the divided difference -/
def dd (m : ℕ) (x : ZMod N → F) (i : ZMod N) (h : ZMod N → F) : F := (itp x (m+1) i h).coeff m
/-- the rows of the operator `L` -/
def del (m : ℕ) (x : ZMod N → F) (i : ZMod N) (h : ZMod N → F) : F := dd m x i h - dd m x (i-1) h

lemma eq_mul_om (hn : m + 1 ≤ N) (i : ZMod N) {P : F[X]} (hP : P.degree < (m+1 : ℕ))
    (h : ∀ s < m, P.eval (x (pt i s)) = 0) : P = C (P.coeff m) * om x m i := by
  rw [← sub_eq_zero]
  apply eq_of_window hx (n := m) (by omega) i _ (by simp)
  · intro s hs; simp [h s hs, eval_om _ _ _ hs]
  · rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_sub, coeff_C_mul]
    rcases hj.eq_or_lt with h1 | h1
    · subst h1
      have := (om_monic (x := x) m i).coeff_natDegree
      rw [om_deg] at this; rw [this]; ring
    · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hP (by exact_mod_cast h1)),
        coeff_eq_zero_of_natDegree_lt (p := om x m i) (by rw [om_deg]; exact h1)]; ring

lemma itp_diff (hn : m + 1 ≤ N) (i : ZMod N) (h : ZMod N → F) :
    itp x (m+1) i h - itp x (m+1) (i-1) h = C (del m x i h) * om x m i := by
  have := eq_mul_om hx hn i (P := itp x (m+1) i h - itp x (m+1) (i-1) h)
    (lt_of_le_of_lt (degree_sub_le _ _) (max_lt (deg_itp hx hn _ _) (deg_itp hx hn _ _))) (by
      intro s hs
      rw [eval_sub, eval_itp hx hn _ _ s (by omega)]
      have h2 := eval_itp hx hn (i-1) h (s+1) (by omega)
      rw [pt_sub_succ] at h2; rw [h2, sub_self])
  rw [this, coeff_sub]; rfl

/-- The key identity.  `δ b` are arbitrary linear functionals on polynomials. -/
lemma key (hn : m + 1 ≤ N) (δ : ZMod N → F[X] →ₗ[F] F) (p : ZMod N) :
    (∑ i, C (x i - x (pt i m)) * itp x (m+1) i (fun b => δ b (lag x (m+1) i p)))
      + (∑ i, C (x (pt i m) - x (i-1)) * itp x m i (fun b => δ b (lag x m i p)))
    = - ∑ i, C (del m x i (fun b => δ b ((C (x b) - X) * lag x m i p))) * om x m i := by
  have h1 : ∀ i, C (x i - x (pt i m)) * itp x (m+1) i (fun b => δ b (lag x (m+1) i p))
      = ((X - C (x (pt i m))) * itp x m i (fun b => δ b (lag x m i p))
          - itp x (m+1) i (fun b => δ b ((C (x b) - X) * lag x m i p)))
        - ((X - C (x i)) * itp x m (i+1) (fun b => δ b (lag x m (i+1) p))
          - itp x (m+1) i (fun b => δ b ((C (x b) - X) * lag x m (i+1) p))) := by
    intro i
    rw [← itp_last hx hn, ← itp_first hx hn, ← itp_smul, ← itp_sub, ← itp_sub, ← itp_sub]
    congr 1; funext b
    have e : ∀ (a : F) (q : F[X]), a * δ b q = δ b (C a * q) := by
      intro a q; rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
    rw [e, e, e, lag_split hx hn, ← map_sub, ← map_sub, ← map_sub]
    congr 1; simp only [C_sub]; ring
  rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib]
  have h2 : ∑ i, ((X - C (x i)) * itp x m (i+1) (fun b => δ b (lag x m (i+1) p))
          - itp x (m+1) i (fun b => δ b ((C (x b) - X) * lag x m (i+1) p)))
      = ∑ i, ((X - C (x (i-1))) * itp x m i (fun b => δ b (lag x m i p))
          - itp x (m+1) (i-1) (fun b => δ b ((C (x b) - X) * lag x m i p))) := by
    rw [← Equiv.sum_comp (Equiv.subRight (1 : ZMod N))]
    apply sum_congr rfl; intro i _; simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [h2, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl; intro i _
  rw [← itp_diff hx hn]; simp only [C_sub]; ring
end
end MinKin
end Part1

section Part2
open Finset Matrix
open scoped Kronecker
namespace MinKin
section LA
variable {F : Type*} [CommRing F]

/-- triangular determinant, for an arbitrary grading function -/
lemma det_tri {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (M : Matrix ι ι F)
    (h : ∀ i j, i ≠ j → f j ≤ f i → M i j = 0) : M.det = ∏ i, M i i := by
  rw [det_apply, sum_eq_single 1]
  · simp
  · intro σ _ hσ
    have : ∃ i, M (σ i) i = 0 := by
      by_contra hc
      push Not at hc
      have h1 : ∀ i, σ i ≠ i → f (σ i) < f i := fun i hi => by
        by_contra h2; exact hc i (h _ _ hi (not_lt.1 h2))
      have h2 : ∀ i ∈ univ, f (σ i) ≤ f i := fun i _ => by
        by_cases hi : σ i = i
        · rw [hi]
        · exact (h1 i hi).le
      have h3 := (sum_eq_sum_iff_of_le h2).1 (Equiv.sum_comp σ f)
      apply hσ; ext i
      by_contra hi
      exact (h1 i hi).ne (h3 i (mem_univ i))
    obtain ⟨i, hi⟩ := this
    have h0 : ∏ i, M (σ i) i = 0 := prod_eq_zero (mem_univ i) hi
    rw [h0, smul_zero]
  · simp
end LA

section Gauge
variable {F : Type*} [Field F] {C κ μ : Type*} [Fintype C] [Fintype κ] [Fintype μ]
  [DecidableEq C] [DecidableEq κ] [DecidableEq μ]

lemma inl_mul_inl (A : Matrix ((C ⊕ κ) × μ) ((C ⊕ κ) × μ) F) :
    ((fromRows (1 : Matrix C C F) (0 : Matrix κ C F))ᵀ ⊗ₖ (1 : Matrix μ μ F)) * A
      * ((fromRows (1 : Matrix C C F) (0 : Matrix κ C F)) ⊗ₖ (1 : Matrix μ μ F))
      = A.submatrix (fun p : C × μ => (Sum.inl p.1, p.2)) (fun p : C × μ => (Sum.inl p.1, p.2)) := by
  have h1 : (fromRows (1 : Matrix C C F) (0 : Matrix κ C F)) ⊗ₖ (1 : Matrix μ μ F)
      = (1 : Matrix ((C ⊕ κ) × μ) ((C ⊕ κ) × μ) F).submatrix id (fun p : C × μ => (Sum.inl p.1, p.2)) := by
    ext ⟨i | i, a⟩ ⟨j, b⟩
    · change (1 : Matrix C C F) i j * (1 : Matrix μ μ F) a b
        = (1 : Matrix ((C ⊕ κ) × μ) ((C ⊕ κ) × μ) F) (Sum.inl i, a) (Sum.inl j, b)
      rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]; by_cases h : i = j <;> by_cases h' : a = b <;> simp [h, h']
    · change (0 : F) * (1 : Matrix μ μ F) a b
        = (1 : Matrix ((C ⊕ κ) × μ) ((C ⊕ κ) × μ) F) (Sum.inr i, a) (Sum.inl j, b)
      simp
  have h2 : (fromRows (1 : Matrix C C F) (0 : Matrix κ C F))ᵀ ⊗ₖ (1 : Matrix μ μ F)
      = (1 : Matrix ((C ⊕ κ) × μ) ((C ⊕ κ) × μ) F).submatrix (fun p : C × μ => (Sum.inl p.1, p.2)) id := by
    rw [← transpose_one (n := (C ⊕ κ) × μ), ← transpose_one (n := μ), ← transpose_submatrix, ← h1]; rfl
  rw [h1, h2]
  calc _ = (1 * A * 1 : Matrix ((C ⊕ κ) × μ) ((C ⊕ κ) × μ) F).submatrix (fun p : C × μ => (Sum.inl p.1, p.2))
        (fun p : C × μ => (Sum.inl p.1, p.2)) := rfl
    _ = _ := by rw [Matrix.one_mul, Matrix.mul_one]

lemma gauge (R : Matrix ((C ⊕ κ) × μ) ((C ⊕ κ) × μ) F) (L : Matrix (C ⊕ κ) (C ⊕ κ) F)
    (V O U : Matrix (C ⊕ κ) κ F) (K : Matrix (κ × μ) (κ × μ) F)
    (hV : (V.toRows₂).det ≠ 0) (hL : L * V = 0) (hO : Oᵀ * L = 0)
    (hK : (Vᵀ ⊗ₖ (1 : Matrix μ μ F)) * R = K * (Oᵀ ⊗ₖ (1 : Matrix μ μ F))) :
    ((R * (L ⊗ₖ (1 : Matrix μ μ F))).submatrix (fun p : C × μ => (Sum.inl p.1, p.2))
        (fun p : C × μ => (Sum.inl p.1, p.2))).det * (K.det * (Oᵀ * U).det ^ Fintype.card μ)
      = (V.toRows₂).det ^ (2 * Fintype.card μ) * R.det
          * (L + U * fromCols 0 (V.toRows₂)⁻¹).det ^ Fintype.card μ := by
  set V2 := V.toRows₂ with hV2
  set P : Matrix κ (C ⊕ κ) F := fromCols 0 V2⁻¹ with hP
  set E : Matrix (C ⊕ κ) C F := fromRows 1 0 with hE
  set Q : Matrix (C ⊕ κ) (C ⊕ κ) F := fromCols E V with hQ
  have hVr : V = fromRows V.toRows₁ V2 := (fromRows_toRows V).symm
  have hPV : P * V = 1 := by
    rw [hVr, hP, fromCols_mul_fromRows, Matrix.zero_mul, zero_add, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hV)]
  have hPE : P * E = 0 := by
    rw [hE, hP, fromCols_mul_fromRows]; simp
  have hLQ : (L + U * P) * Q = fromCols (L * E) U := by
    rw [hQ, mul_fromCols, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hPV, hPE, hL]; simp
  have hdQ : Q.det = V2.det := by
    have : Q = fromBlocks 1 V.toRows₁ 0 V2 := by
      ext (i | i) (j | j) <;> rfl
    rw [this, det_fromBlocks_zero₂₁]; simp
  set X := (Qᵀ ⊗ₖ (1 : Matrix μ μ F)) * R * (((L + U * P) * Q) ⊗ₖ (1 : Matrix μ μ F)) with hX
  have hdX : X.det = V2.det ^ (2 * Fintype.card μ) * R.det * (L + U * P).det ^ Fintype.card μ := by
    rw [hX, det_mul, det_mul, det_kronecker, det_kronecker, det_transpose, det_mul, hdQ]
    simp only [det_one, one_pow, mul_one]; rw [mul_pow, two_mul, pow_add]; ring
  rw [← hdX]
  let e : (C × μ) ⊕ (κ × μ) ≃ (C ⊕ κ) × μ := (Equiv.sumProdDistrib C κ μ).symm
  rw [← det_submatrix_equiv_self e X]
  have h21 : (Vᵀ ⊗ₖ (1 : Matrix μ μ F)) * R * ((L * E) ⊗ₖ (1 : Matrix μ μ F)) = 0 := by
    rw [hK, Matrix.mul_assoc, ← mul_kronecker_mul, ← Matrix.mul_assoc, hO]; simp
  have h22 : (Vᵀ ⊗ₖ (1 : Matrix μ μ F)) * R * (U ⊗ₖ (1 : Matrix μ μ F)) = K * ((Oᵀ * U) ⊗ₖ (1 : Matrix μ μ F)) := by
    rw [hK, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  have h11 : (Eᵀ ⊗ₖ (1 : Matrix μ μ F)) * R * ((L * E) ⊗ₖ (1 : Matrix μ μ F))
      = (R * (L ⊗ₖ (1 : Matrix μ μ F))).submatrix (fun p : C × μ => (Sum.inl p.1, p.2))
        (fun p : C × μ => (Sum.inl p.1, p.2)) := by
    have : (L * E) ⊗ₖ (1 : Matrix μ μ F) = (L ⊗ₖ (1 : Matrix μ μ F)) * (E ⊗ₖ (1 : Matrix μ μ F)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    rw [this, ← Matrix.mul_assoc, Matrix.mul_assoc _ R]
    exact inl_mul_inl _
  have hb : X.submatrix e e = fromBlocks
      ((Eᵀ ⊗ₖ (1 : Matrix μ μ F)) * R * ((L * E) ⊗ₖ (1 : Matrix μ μ F)))
      ((Eᵀ ⊗ₖ (1 : Matrix μ μ F)) * R * (U ⊗ₖ (1 : Matrix μ μ F)))
      ((Vᵀ ⊗ₖ (1 : Matrix μ μ F)) * R * ((L * E) ⊗ₖ (1 : Matrix μ μ F)))
      ((Vᵀ ⊗ₖ (1 : Matrix μ μ F)) * R * (U ⊗ₖ (1 : Matrix μ μ F))) := by
    rw [hX, hLQ]
    ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> rfl
  rw [hb, h21, h22, det_fromBlocks_zero₂₁, h11, det_mul, det_kronecker]; simp

lemma gauge2 (L : Matrix (C ⊕ κ) (C ⊕ κ) F) (V U : Matrix (C ⊕ κ) κ F)
    (hV : (V.toRows₂).det ≠ 0) (hL : L * V = 0) :
    (L + U * fromCols 0 (V.toRows₂)⁻¹).det * (V.toRows₂).det
      = (fromCols (L * (fromRows 1 0 : Matrix (C ⊕ κ) C F)) U).det := by
  set V2 := V.toRows₂ with hV2
  set P : Matrix κ (C ⊕ κ) F := fromCols 0 V2⁻¹ with hP
  set E : Matrix (C ⊕ κ) C F := fromRows 1 0 with hE
  set Q : Matrix (C ⊕ κ) (C ⊕ κ) F := fromCols E V with hQ
  have hVr : V = fromRows V.toRows₁ V2 := (fromRows_toRows V).symm
  have hPV : P * V = 1 := by
    rw [hVr, hP, fromCols_mul_fromRows, Matrix.zero_mul, zero_add, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hV)]
  have hPE : P * E = 0 := by
    rw [hE, hP, fromCols_mul_fromRows]; simp
  have hLQ : (L + U * P) * Q = fromCols (L * E) U := by
    rw [hQ, mul_fromCols, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hPV, hPE, hL]; simp
  have hdQ : Q.det = V2.det := by
    have : Q = fromBlocks 1 V.toRows₁ 0 V2 := by
      ext (i | i) (j | j) <;> rfl
    rw [this, det_fromBlocks_zero₂₁]; simp
  rw [← hLQ, det_mul, hdQ]

lemma gauge_indep {P : Type*} [Fintype P] [DecidableEq P] (L : Matrix P P F) (V U : Matrix P κ F)
    (A B : Matrix κ P F) (hL : L * V = 0) (hA : A * V = 1) (hB : B * V = 1) :
    (L + U * A).det = (L + U * B).det := by
  have h : L + U * A = (L + U * B) * (1 + V * (A - B)) := by
    have h1 : (L + U * B) * (V * (A - B)) = U * (A - B) := by
      rw [← Matrix.mul_assoc, Matrix.add_mul, hL, Matrix.mul_assoc, hB]; simp
    rw [Matrix.mul_add, h1, Matrix.mul_sub]; simp
  rw [h, det_mul, det_one_add_mul_comm, Matrix.sub_mul, hA, hB]; simp
end Gauge

section KK
/-- the constant matrix `K` -/
def KK (F : Type*) [CommRing F] (m : ℕ) : Matrix (Fin (m+1) × Fin m) (Fin (m+1) × Fin m) F := fun p q =>
  if (q.1 : ℕ) + p.1 = p.2 + q.2 + 1 then
    (if (p.1 : ℕ) ≤ p.2 ∧ (p.1 : ℕ) ≤ q.2 then 1 else if (p.2 : ℕ) < p.1 ∧ (q.2 : ℕ) < p.1 then -1 else 0)
  else 0

def swp (m : ℕ) (p : Fin (m+1) × Fin m) : Fin (m+1) × Fin m :=
  if h : (p.1 : ℕ) ≤ p.2 then (⟨p.2 + 1, by omega⟩, ⟨p.1, by omega⟩)
  else (⟨p.2, by omega⟩, ⟨p.1 - 1, by omega⟩)

lemma swp_inv (m : ℕ) : Function.Involutive (swp m) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  by_cases h : a ≤ b
  · simp [swp, h, show ¬ (b + 1 ≤ a) by omega]
  · have : b ≤ a - 1 := by omega
    simp [swp, h, this]; omega

def cnt (m : ℕ) : ℕ := (univ.filter fun p : Fin (m+1) × Fin m => (p.2 : ℕ) < p.1).card

lemma card_cnt (m : ℕ) : 2 * cnt m = (m+1) * m := by
  have h1 : (univ.filter fun p : Fin (m+1) × Fin m => ¬ (p.2 : ℕ) < p.1).card = cnt m := by
    apply card_bij (fun p _ => swp m p)
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ h
      have : a ≤ b := by simpa using h
      simp [swp, this]
    · intro p _ q _ h; exact (swp_inv m).injective h
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ h
      have : b < a := by simpa using h
      refine ⟨swp m (⟨a, ha⟩, ⟨b, hb⟩), ?_, swp_inv m _⟩
      simp [swp, show ¬ a ≤ b by omega]; omega
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (m+1) × Fin m))) (fun p => (p.2 : ℕ) < p.1)
  rw [h1] at h2
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at h2
  have : cnt m = (univ.filter fun p : Fin (m+1) × Fin m => (p.2 : ℕ) < p.1).card := rfl
  omega

lemma sign_swp (m : ℕ) : Equiv.Perm.sign ((swp_inv m).toPerm (swp m)) = (-1) ^ cnt m := by
  rw [Equiv.Perm.sign_of_pow_two_eq_one (by ext1 p; simp [pow_two, swp_inv m p])]
  congr 1
  have : Fintype.card (Function.fixedPoints ((swp_inv m).toPerm (swp m))) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
    have h : swp m (⟨a, ha⟩, ⟨b, hb⟩) = (⟨a, ha⟩, ⟨b, hb⟩) := h
    by_cases h1 : a ≤ b
    · simp [swp, h1] at h; omega
    · simp [swp, h1] at h; omega
  rw [this]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have := card_cnt m; omega

lemma det_KK (F : Type*) [CommRing F] (m : ℕ) : (KK F m).det = 1 := by
  have h1 := det_permute' ((swp_inv m).toPerm (swp m)) (KK F m)
  have h2 : ((KK F m).submatrix id ((swp_inv m).toPerm (swp m))).det = (-1) ^ cnt m := by
    rw [det_tri (fun p => if (p.1 : ℕ) ≤ p.2 then (p.1 : ℕ) else 2 * m - p.1)]
    · rw [cnt, ← prod_const, prod_filter]
      apply prod_congr rfl
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ _
      by_cases h : a ≤ b
      · simp [KK, swp, h, show ¬ b < a by omega]; omega
      · simp [KK, swp, h, show b < a by omega]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ hne hf
      simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq] at hne
      by_cases h : a ≤ b <;> by_cases h' : c ≤ d <;>
        simp only [KK, swp, h, h', submatrix_apply, id, Function.Involutive.coe_toPerm, dite_true,
          dite_false, ite_true, ite_false] at hf ⊢ <;>
        split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)
  rw [h2, sign_swp] at h1
  have h3 : ((-1 : F) ^ cnt m) * (-1) ^ cnt m = 1 := by rw [← mul_pow]; simp
  push_cast at h1
  calc (KK F m).det = ((-1 : F) ^ cnt m) * ((-1) ^ cnt m * (KK F m).det) := by rw [← mul_assoc, h3, one_mul]
    _ = 1 := by rw [← h1, h3]
end KK
end MinKin
end Part2

section Part3
open Finset Polynomial Matrix
open scoped Kronecker
namespace MinKin
noncomputable section
variable {F : Type*} [Field F] {N : ℕ} [NeZero N] {m : ℕ}

/-- `om` divided by `X - x_p` -/
def nod (x : ZMod N → F) (m : ℕ) (i p : ZMod N) : F[X] :=
  ∏ r : Fin m, if pt i r = p then 1 else (X - C (x (pt i r)))
def RR (m : ℕ) (x : ZMod N → F) : Matrix (ZMod N × Fin m) (ZMod N × Fin m) F := fun p q =>
  (nod x m q.1 p.1).coeff p.2 * (lag x m q.1 p.1).coeff q.2
def LL (m : ℕ) (x : ZMod N → F) : Matrix (ZMod N) (ZMod N) F := fun i b => del m x i (Pi.single b 1)
def VV (m : ℕ) (x : ZMod N → F) : Matrix (ZMod N) (Fin (m+1)) F := fun b j => x b ^ (j : ℕ)
def OO (m : ℕ) (x : ZMod N → F) : Matrix (ZMod N) (Fin (m+1)) F := fun i r => (om x m i).coeff r

variable {x : ZMod N → F} (hx : Function.Injective x)

lemma itp_sum (n : ℕ) (i : ZMod N) (h : ZMod N → F) :
    itp x n i h = ∑ b, C (h b) * itp x n i (Pi.single b 1) := by
  simp only [itp, mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro r _
  rw [sum_eq_single (pt i r)]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
  · simp

lemma del_sum (i : ZMod N) (h : ZMod N → F) : del m x i h = ∑ b, LL m x i b * h b := by
  simp only [LL, del, dd]
  rw [itp_sum, itp_sum (m+1) (i-1), finsetSum_coeff, finsetSum_coeff, ← sum_sub_distrib]
  apply sum_congr rfl; intro b _; simp only [coeff_C_mul]; ring

include hx
lemma itp_poly (hn : m + 1 ≤ N) (i : ZMod N) (P : F[X]) (hP : P.degree < (m+1 : ℕ)) :
    itp x (m+1) i (fun b => P.eval (x b)) = P := by
  apply eq_of_window hx hn i (deg_itp hx hn i _) hP
  intro s hs; rw [eval_itp hx hn i _ s hs]

lemma LV (hn : m + 1 ≤ N) : LL m x * VV m x = 0 := by
  ext i j
  have h : (fun b => x b ^ (j : ℕ)) = fun b => ((X : F[X]) ^ (j : ℕ)).eval (x b) := by funext b; simp
  have hd : ((X : F[X]) ^ (j : ℕ)).degree < (m+1 : ℕ) := by
    rw [degree_X_pow]; exact_mod_cast j.2
  rw [Matrix.mul_apply]
  change ∑ b, LL m x i b * x b ^ (j : ℕ) = 0
  rw [← del_sum i (fun b => x b ^ (j : ℕ)), h, del, dd, dd, itp_poly hx hn _ _ hd, itp_poly hx hn _ _ hd, sub_self]

lemma OL (hn : m + 1 ≤ N) : (OO m x)ᵀ * LL m x = 0 := by
  ext r b
  rw [Matrix.mul_apply]
  change ∑ i, (om x m i).coeff r * del m x i (Pi.single b 1) = 0
  have h : ∑ i, C (del m x i (Pi.single b 1)) * om x m i = 0 := by
    rw [sum_congr rfl fun i _ => (itp_diff hx hn i (Pi.single b 1)).symm, sum_sub_distrib,
      ← Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun i => itp x (m+1) i (Pi.single b 1))]
    simp
  have h2 := congrArg (fun P => P.coeff (r : ℕ)) h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at h2
  rw [← h2]; apply sum_congr rfl; intro i _; ring

omit hx in
lemma telesc (M : F[X]) (y : F) (hM : ∀ n, m ≤ n → M.coeff n = 0) (j c : ℕ) (hj : j ≤ m) (hc : c < m)
    (o : ℕ → F) (h0 : o 0 = - y * M.coeff 0) (ho : ∀ r, o (r+1) = M.coeff r - y * M.coeff (r+1)) :
    ∑ t ∈ range m, (if j ≤ c then (if j ≤ t then o (c+t+1-j) else 0)
      else (if t < j ∧ j ≤ c + t + 1 then - o (c+t+1-j) else 0)) * y ^ t = y ^ j * M.coeff c := by
  by_cases h : j ≤ c
  · have : ∀ t ∈ range m, (if j ≤ c then (if j ≤ t then o (c+t+1-j) else 0)
      else (if t < j ∧ j ≤ c + t + 1 then - o (c+t+1-j) else 0)) * y ^ t
      = (fun t => if j ≤ t then - M.coeff (c+t-j) * y^t else - M.coeff c * y ^ j) (t+1)
        - (fun t => if j ≤ t then - M.coeff (c+t-j) * y^t else - M.coeff c * y ^ j) t := by
      intro t _
      by_cases h1 : j ≤ t
      · simp only [h, h1, show j ≤ t + 1 by omega, ite_true]
        rw [show c + t + 1 - j = (c + t - j) + 1 by omega, ho, show c + (t+1) - j = c + t - j + 1 by omega]; ring
      · by_cases h2 : j = t + 1
        · subst h2; simp [h1, h]
        · simp [h, h1, show ¬ j ≤ t + 1 by omega]
    rw [sum_congr rfl this, Finset.sum_range_sub (fun t => if j ≤ t then - M.coeff (c+t-j) * y^t else - M.coeff c * y ^ j) m]
    simp only [hj, ite_true]
    rw [hM (c+m-j) (by omega)]
    by_cases h3 : j = 0
    · subst h3; simp
    · simp [h3]; ring
  · have : ∀ t ∈ range m, (if j ≤ c then (if j ≤ t then o (c+t+1-j) else 0)
      else (if t < j ∧ j ≤ c + t + 1 then - o (c+t+1-j) else 0)) * y ^ t
      = (fun t => if j ≤ t then M.coeff c * y ^ j else if j ≤ c + t then M.coeff (c+t-j) * y ^ t else 0) (t+1)
        - (fun t => if j ≤ t then M.coeff c * y ^ j else if j ≤ c + t then M.coeff (c+t-j) * y ^ t else 0) t := by
      intro t _
      by_cases h1 : j ≤ t
      · simp [h, h1, show j ≤ t + 1 by omega, show ¬ t < j by omega]
      · by_cases h2 : j ≤ c + t
        · have e : c + t + 1 - j = (c + t - j) + 1 := by omega
          by_cases h3 : j = t + 1
          · subst h3
            simp only [h, h1, h2, show t < t + 1 by omega, show t + 1 ≤ c + t + 1 by omega, ite_true, ite_false,
              and_self, le_refl]
            rw [show c + t + 1 - (t+1) = (c-1) + 1 by omega, ho, show c + t - (t+1) = c - 1 by omega,
              show c - 1 + 1 = c by omega]; ring
          · simp only [h, h1, h2, show t < j by omega, show j ≤ c + t + 1 by omega, show ¬ j ≤ t + 1 by omega,
              show j ≤ c + (t + 1) by omega, ite_true, ite_false, and_self]
            rw [e, ho, show c + (t+1) - j = c + t - j + 1 by omega]; ring
        · by_cases h4 : j = c + t + 1
          · by_cases h3 : c = 0
            · subst h3
              simp only [h, h1, h2, show t < j by omega, show j ≤ 0 + t + 1 by omega, show j ≤ t + 1 by omega,
                ite_true, ite_false, and_self]
              rw [show 0 + t + 1 - j = 0 by omega, h0, h4]; ring
            · simp only [h, h1, h2, show t < j by omega, show j ≤ c + t + 1 by omega, show ¬ j ≤ t + 1 by omega,
                show j ≤ c + (t + 1) by omega, ite_true, ite_false, and_self]
              rw [show c + t + 1 - j = 0 by omega, h0, show c + (t+1) - j = 0 by omega]; ring
          · simp [h, h1, h2, show ¬ j ≤ c + t + 1 by omega, show ¬ j ≤ t + 1 by omega,
                show ¬ j ≤ c + (t + 1) by omega]
    rw [sum_congr rfl this, Finset.sum_range_sub (fun t => if j ≤ t then M.coeff c * y ^ j else if j ≤ c + t then M.coeff (c+t-j) * y ^ t else 0) m]
    simp [hj, h, show j ≠ 0 by omega]; ring

omit hx in
lemma om_nod (hn : m ≤ N) (i : ZMod N) (s : ℕ) (hs : s < m) :
    om x m i = (X - C (x (pt i s))) * nod x m i (pt i s) := by
  rw [om, nod, ← mul_prod_erase univ _ (mem_univ (⟨s, hs⟩ : Fin m)),
    ← mul_prod_erase univ (fun r : Fin m => if pt i r = pt i s then (1 : F[X]) else _) (mem_univ (⟨s, hs⟩ : Fin m))]
  simp only [ite_true, one_mul]
  congr 1
  apply prod_congr rfl; intro r hr
  rw [ite_eq_right]
  intro h; exact (mem_erase.1 hr).1 (Fin.ext (pt_inj (by omega) (by omega) h))

omit hx in
lemma nod_coeff (hn : m ≤ N) (i : ZMod N) (s : ℕ) (hs : s < m) (n : ℕ) (h : m ≤ n) :
    (nod x m i (pt i s)).coeff n = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have h1 := om_deg (x := x) m i
  have h2 : nod x m i (pt i s) ≠ 0 := by
    intro h0; have := om_nod (x := x) hn i s hs
    rw [h0, mul_zero] at this; exact (om_monic (x := x) m i).ne_zero this
  rw [om_nod hn i s hs, natDegree_mul (X_sub_C_ne_zero _) h2, natDegree_X_sub_C] at h1
  omega

lemma VR (hn : m + 1 ≤ N) : ((VV m x)ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) F)) * RR m x
    = KK F m * ((OO m x)ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) F)) := by
  ext ⟨j, c⟩ ⟨i, c'⟩
  have hL : (((VV m x)ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) F)) * RR m x) (j, c) (i, c')
      = (itp x m i (fun p => x p ^ (j : ℕ) * (nod x m i p).coeff c)).coeff c' := by
    rw [Matrix.mul_apply, itp_sum, finsetSum_coeff, Fintype.sum_prod_type]
    apply sum_congr rfl; intro p _
    rw [sum_eq_single c]
    · simp only [kroneckerMap_apply, transpose_apply, VV, RR, Matrix.one_apply_eq, mul_one, coeff_C_mul, lag_eq_itp hx]
      rw [show (Pi.single p 1 : ZMod N → F) = fun q => if q = p then 1 else 0 by
        funext q; simp [Pi.single_apply]]; ring
    · intro b _ hb; simp [Matrix.one_apply_ne (Ne.symm hb)]
    · simp
  have hR : (KK F m * ((OO m x)ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) F))) (j, c) (i, c')
      = (if (j:ℕ) ≤ c then (if (j:ℕ) ≤ c' then (om x m i).coeff (c+c'+1-j) else 0)
      else (if (c':ℕ) < j ∧ (j:ℕ) ≤ c + c' + 1 then - (om x m i).coeff (c+c'+1-j) else 0)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : ∀ r : Fin (m+1), ∑ t, KK F m (j, c) (r, t) * ((OO m x)ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) F)) (r, t) (i, c')
        = KK F m (j, c) (r, c') * (om x m i).coeff r := by
      intro r; rw [sum_eq_single c']
      · simp [OO]
      · intro b _ hb; simp [Matrix.one_apply_ne hb]
      · simp
    rw [sum_congr rfl fun r _ => h1 r]
    by_cases h2 : (j:ℕ) ≤ c + c' + 1 ∧ c + c' + 1 - (j:ℕ) < m + 1
    · rw [sum_eq_single (⟨c + c' + 1 - j, h2.2⟩ : Fin (m+1))]
      · have e : c + c' + 1 - (j:ℕ) + j = c + c' + 1 := by omega
        simp only [KK, e, ite_true]
        by_cases h3 : (j:ℕ) ≤ c <;> by_cases h4 : (j:ℕ) ≤ c'
        · simp [h3, h4]
        · simp [h3, h4, show ¬ (c:ℕ) < j by omega]
        · simp [h3, h4, show ¬ (c':ℕ) < j by omega]
        · simp [h3, h4, h2.1, show (c:ℕ) < j by omega, show (c':ℕ) < j by omega]
      · intro r _ hr
        rw [KK, ite_eq_right, zero_mul]
        intro h; apply hr; apply Fin.ext; simp only at h ⊢; omega
      · simp
    · rw [sum_eq_zero]
      · symm
        by_cases h5 : (j:ℕ) ≤ c + c' + 1
        · have : (om x m i).coeff (c + c' + 1 - j) = 0 :=
            coeff_eq_zero_of_natDegree_lt (by rw [om_deg]; omega)
          simp [this]
        · simp [h5, show ¬ (j:ℕ) ≤ c by omega]
      · intro r _
        rw [KK, ite_eq_right, zero_mul]
        intro h; simp only at h; have := r.2; omega
  rw [hL, hR]
  set P : F[X] := ∑ t : Fin m, C (if (j:ℕ) ≤ c then (if (j:ℕ) ≤ t then (om x m i).coeff (c+t+1-j) else 0)
      else (if (t:ℕ) < j ∧ (j:ℕ) ≤ c + t + 1 then - (om x m i).coeff (c+t+1-j) else 0)) * X ^ (t:ℕ) with hP
  have hPe : itp x m i (fun p => x p ^ (j : ℕ) * (nod x m i p).coeff c) = P := by
    apply eq_of_window hx (by omega) i (deg_itp hx (by omega) i _)
    · apply deg_sum_lt hx; intro t _
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast t.2)
    · intro s hs
      rw [eval_itp hx (by omega) i _ s hs, hP, eval_finsetSum]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      rw [Fin.sum_univ_eq_sum_range (fun t => (if (j:ℕ) ≤ c then (if (j:ℕ) ≤ t then (om x m i).coeff (c+t+1-j) else 0)
        else (if (t:ℕ) < j ∧ (j:ℕ) ≤ c + t + 1 then - (om x m i).coeff (c+t+1-j) else 0)) * x (pt i s) ^ t) m]
      symm
      apply telesc _ _ (nod_coeff (by omega) i s hs) j c (by omega) c.2
      · rw [om_nod (by omega) i s hs, mul_coeff_zero]; simp
      · intro r; rw [om_nod (by omega) i s hs, coeff_X_sub_C_mul]
  rw [hPe, hP, finsetSum_coeff, sum_eq_single c']
  · simp
  · intro b _ hb; rw [coeff_C_mul_X_pow, ite_eq_right]; intro h; exact hb (Fin.ext h.symm)
  · simp
end
end MinKin
end Part3

section Part4
open Finset Polynomial Matrix
open scoped Kronecker
namespace MinKin
noncomputable section
variable {F : Type*} [Field F] {N : ℕ} [NeZero N] {m : ℕ}

lemma sign_sub_one : Equiv.Perm.sign (Equiv.subRight (1 : ZMod N)) = (-1) ^ (N - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  have h : ∀ n : ℕ, Equiv.Perm.sign (Equiv.subRight (1 : Fin (n+1))) = (-1) ^ n := by
    intro n
    have h1 : (Equiv.subRight (1 : Fin (n+1))) = (finRotate (n+1))⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]; ext1 i
      simp [finRotate_apply]
    rw [h1, Equiv.Perm.sign_inv, sign_finRotate]; simp
  rw [Nat.add_sub_cancel, ← h n]
  exact Equiv.Perm.sign_eq_sign_of_equiv _ _ (Equiv.refl _ : ZMod (n+1) ≃ Fin (n+1)) (fun i => rfl)

lemma sign_sub (j : ℕ) : Equiv.Perm.sign (Equiv.subRight (j : ZMod N)) = ((-1) ^ (N - 1)) ^ j := by
  have h : Equiv.subRight (j : ZMod N) = (Equiv.subRight (1 : ZMod N)) ^ j := by
    induction j with
    | zero => ext1 i; simp
    | succ j ih => rw [pow_succ, ← ih]; ext1 i; simp; ring
  rw [h, map_pow, sign_sub_one]

/-- `e i = ∏_{l=1}^{m} (x_{i-1} - x_{i-1+l})` -/
def ee (m : ℕ) (x : ZMod N → F) (i : ZMod N) : F := (om x m i).eval (x (i - 1))
def EE (m : ℕ) (x : ZMod N → F) : F := ∏ i, ee m x i
/-- product of the Vandermonde determinants of the windows of `m` points -/
def VW (m : ℕ) (x : ZMod N → F) : F := ∏ i : ZMod N, (vandermonde (fun r : Fin m => x (pt i r))).det
def tt (m : ℕ) : ℕ := ∑ j : Fin m, (j : ℕ)

lemma ee_eq (x : ZMod N → F) (i : ZMod N) : ee m x i = ∏ r : Fin m, (x (i-1) - x (pt i r)) := by
  simp [ee, om, eval_prod]

lemma EE_eq (x : ZMod N → F) : EE m x = ∏ j : Fin m, ∏ i, (x i - x (i + (j + 1 : ℕ))) := by
  simp only [EE, ee_eq]
  rw [prod_comm]
  apply prod_congr rfl; intro j _
  rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod N))]
  apply prod_congr rfl; intro i _
  simp only [Equiv.coe_addRight, pt, add_sub_cancel_right]; congr 2; push_cast; ring

variable {x : ZMod N → F} (hx : Function.Injective x)

/-- sums over a window -/
lemma nod_eval (y : F) (i p : ZMod N) (j : Fin m) (hp : pt i j = p) (hn : m ≤ N) :
    (y - x p) * (nod x m i p).eval y = (om x m i).eval y := by
  subst hp
  rw [om_nod hn i j j.2]; simp

def BB (m : ℕ) (x : ZMod N → F) (i : ZMod N) : Matrix (Fin m) (Fin m) F := fun r c => (bas x m i r).coeff c
def AA (m : ℕ) (x : ZMod N → F) (p : ZMod N) : Matrix (Fin m) (Fin m) F :=
  fun c j => (nod x m (p - (j : ℕ)) p).coeff c

lemma sum_coeff_eval (P : F[X]) (hP : ∀ n, m ≤ n → P.coeff n = 0) (y : F) :
    ∑ c : Fin m, P.coeff c * y ^ (c : ℕ) = P.eval y := by
  by_cases h1 : P = 0
  · subst h1; simp
  · rw [eval_eq_sum_range' (n := m) ((natDegree_lt_iff_degree_lt h1).2 ((degree_lt_iff_coeff_zero _ _).2 hP)),
      Fin.sum_univ_eq_sum_range (fun c => P.coeff c * y ^ c)]

include hx
lemma det_BB (hn : m ≤ N) (i : ZMod N) :
    (BB m x i).det * (vandermonde (fun r : Fin m => x (pt i r))).det = 1 := by
  rw [← det_transpose (vandermonde _), ← det_mul]
  rw [show BB m x i * (vandermonde (fun r : Fin m => x (pt i r)))ᵀ = 1 from ?_, det_one]
  ext r s
  rw [Matrix.mul_apply]
  change ∑ c : Fin m, (bas x m i r).coeff c * x (pt i s) ^ (c : ℕ) = _
  rw [sum_coeff_eval _ ((degree_lt_iff_coeff_zero _ _).1 (deg_bas hx hn i r)), eval_bas hx hn, Matrix.one_apply]
  simp [eq_comm]

lemma det_AA (hn : m + 1 ≤ N) (p : ZMod N) :
    (vandermonde (fun t : Fin m => x (p - 1 - (t : ℕ)))).det * (AA m x p).det
      * ∏ j : Fin m, (x (p - 1 - (j : ℕ)) - x p) = ∏ j : Fin m, ee m x (p - (j : ℕ)) := by
  have hpt : ∀ j : ℕ, pt (p - (j : ZMod N)) j = p := fun j => by simp [pt]
  have h : ∀ t j : Fin m, (vandermonde (fun t : Fin m => x (p - 1 - (t : ℕ))) * AA m x p) t j
      = (nod x m (p - (j : ℕ)) p).eval (x (p - 1 - (t : ℕ))) := by
    intro t j
    rw [Matrix.mul_apply, ← sum_coeff_eval (m := m)]
    · apply sum_congr rfl; intro c _; simp [vandermonde_apply, AA]; ring
    · have := nod_coeff (x := x) (m := m) (by omega) (p - (j:ℕ)) j j.2
      rwa [hpt] at this
  rw [← det_mul, det_tri (fun t : Fin m => m - (t : ℕ)), ← prod_mul_distrib]
  · apply prod_congr rfl; intro j _
    rw [h, mul_comm, nod_eval _ _ _ j (hpt j) (by omega), ee]; congr 2; ring
  · intro t j hne hle
    have hlt : (t : ℕ) < j := by
      have : (t : ℕ) ≠ j := fun h => hne (Fin.ext h)
      have := t.2; have := j.2; omega
    rw [h, nod, eval_prod]
    apply prod_eq_zero (mem_univ (⟨(j:ℕ) - 1 - (t:ℕ), by omega⟩ : Fin m))
    have e : pt (p - ((j:ℕ) : ZMod N)) ((j:ℕ) - 1 - (t:ℕ)) = p - 1 - ((t : ℕ) : ZMod N) := by
      simp only [pt]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    simp only
    rw [e, ite_eq_right]
    · simp
    · intro h0
      have h1 : pt (p - ((j:ℕ) : ZMod N)) ((j:ℕ) - 1 - (t:ℕ)) = pt (p - ((j:ℕ) : ZMod N)) (j:ℕ) := by rw [e, h0, hpt]
      have := pt_inj (by omega) (by omega) h1
      omega

omit hx in
lemma prodA (hn : m + 1 ≤ N) : ∏ p : ZMod N, (∏ j : Fin m, (x (p - 1 - (j : ℕ)) - x p)) = EE m x := by
  rw [prod_comm, EE_eq]
  apply prod_congr rfl; intro j _
  rw [← Equiv.prod_comp (Equiv.addRight ((j + 1 : ℕ) : ZMod N))]
  apply prod_congr rfl; intro i _
  simp only [Equiv.coe_addRight]; congr 2; push_cast; ring

omit hx in
lemma prodB : ∏ p : ZMod N, (∏ j : Fin m, ee m x (p - (j : ℕ))) = EE m x ^ m := by
  rw [prod_comm]
  have : ∀ j : Fin m, ∏ p, ee m x (p - (j : ℕ)) = EE m x := fun j =>
    Equiv.prod_comp (Equiv.subRight ((j : ℕ) : ZMod N)) (fun i => ee m x i)
  rw [prod_congr rfl fun j _ => this j]; simp

omit hx in
lemma card_pairs : ∑ i : Fin m, (Ioi i).card = tt m := by
  rw [tt, ← Equiv.sum_comp Fin.revPerm]
  apply sum_congr rfl; intro i _
  simp [Fin.card_Ioi, Fin.val_rev]; omega

omit hx in
lemma prodW : ∏ p : ZMod N, (vandermonde (fun t : Fin m => x (p - 1 - (t : ℕ)))).det
    = ((-1) ^ N) ^ tt m * VW m x := by
  simp only [VW, det_vandermonde]
  rw [prod_comm, prod_comm (s := (univ : Finset (ZMod N))) (t := (univ : Finset (Fin m))), ← card_pairs,
    ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  rw [prod_comm, prod_comm (s := (univ : Finset (ZMod N))), ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl; intro j hj
  have hij : (i : ℕ) < j := by simpa using hj
  rw [← Equiv.prod_comp (Equiv.addRight ((1 + i + j : ℕ) : ZMod N))]
  have : ((-1 : F) ^ N) = ∏ p : ZMod N, (-1 : F) := by simp [ZMod.card]
  rw [this, ← prod_mul_distrib]
  apply prod_congr rfl; intro p _
  simp only [Equiv.coe_addRight, pt]
  rw [show p + ((1 + i + j : ℕ) : ZMod N) - 1 - ((j : ℕ) : ZMod N) = p + ((i:ℕ) : ZMod N) by push_cast; ring,
    show p + ((1 + i + j : ℕ) : ZMod N) - 1 - ((i : ℕ) : ZMod N) = p + ((j:ℕ) : ZMod N) by push_cast; ring]
  ring

/-- the permutation `(p,j) ↦ (p-j, j)` -/
def sg (N m : ℕ) [NeZero N] : Equiv.Perm (ZMod N × Fin m) :=
  Equiv.prodCongrLeft (fun j : Fin m => Equiv.subRight ((j : ℕ) : ZMod N))

omit hx in
lemma sign_sg : Equiv.Perm.sign (sg N m) = ((-1) ^ (N - 1)) ^ tt m := by
  rw [sg, Equiv.Perm.sign_prodCongrLeft]
  simp only [sign_sub, tt]; rw [prod_pow_eq_pow_sum]

omit hx in
lemma RR_fac (hn : m ≤ N) : RR m x = (Matrix.of fun (a : ZMod N × Fin m) (b : ZMod N × Fin m) =>
      if a.1 = b.1 then AA m x a.1 a.2 b.2 else 0)
    * ((Matrix.of fun (a : ZMod N × Fin m) (b : ZMod N × Fin m) =>
      if a.1 = b.1 then BB m x a.1 a.2 b.2 else 0).submatrix (sg N m) id) := by
  ext ⟨p, c⟩ ⟨i, c'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single p]
  · simp only [RR, lag, finsetSum_coeff, mul_sum]
    apply sum_congr rfl; intro j _
    simp only [Matrix.of_apply, ite_true, submatrix_apply, id, sg, Equiv.prodCongrLeft_apply, Equiv.subRight_apply,
      AA, BB]
    by_cases h : pt i j = p
    · have h1 : p - ((j : ℕ) : ZMod N) = i := by rw [← h]; simp [pt]
      simp [h, h1]
    · have h1 : ¬ p - ((j : ℕ) : ZMod N) = i := by rintro rfl; apply h; simp [pt]
      simp [h, h1]
  · intro q _ hq; simp [Ne.symm hq]
  · simp

omit hx in
lemma det_block (A : ZMod N → Matrix (Fin m) (Fin m) F) :
    (Matrix.of fun (a : ZMod N × Fin m) (b : ZMod N × Fin m) => if a.1 = b.1 then A a.1 a.2 b.2 else 0).det
      = ∏ p, (A p).det := by
  rw [← det_blockDiagonal, ← det_submatrix_equiv_self (Equiv.prodComm (ZMod N) (Fin m))]
  rfl

lemma EE_ne (hn : m + 1 ≤ N) : EE m x ≠ 0 := by
  rw [EE, prod_ne_zero_iff]; intro i _
  rw [ee_eq, prod_ne_zero_iff]; intro r _ h
  have h1 : pt (i-1) 0 = pt (i-1) (r+1) := by rw [pt_zero, pt_sub_succ]; exact hx (sub_eq_zero.1 h)
  have := pt_inj (by omega) (by omega) h1
  omega

/-- the determinant of `R` -/
lemma det_RR (hn : m + 1 ≤ N) : (RR m x).det * VW m x ^ 2 * EE m x = (-1) ^ tt m * EE m x ^ m := by
  have h1 : (RR m x).det = ((-1) ^ (N - 1)) ^ tt m * ((∏ p, (AA m x p).det) * ∏ i, (BB m x i).det) := by
    rw [RR_fac (by omega), det_mul, det_permute, det_block, det_block, sign_sg]; push_cast; ring
  have h2 : (∏ i, (BB m x i).det) * VW m x = 1 := by
    rw [VW, ← prod_mul_distrib]; exact prod_eq_one fun i _ => det_BB hx (by omega) i
  have h3 : ((-1) ^ N) ^ tt m * VW m x * (∏ p, (AA m x p).det) * EE m x = EE m x ^ m := by
    rw [← prodW, ← prodB, ← prodA hn, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => det_AA hx hn p
  have h4 : ((-1 : F) ^ (N - 1)) ^ tt m = (-1) ^ tt m * ((-1) ^ N) ^ tt m := by
    rw [← mul_pow]; congr 1
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [pow_succ]; simp
  rw [h1, h4, ← h3]
  linear_combination ((-1 : F) ^ tt m * ((-1) ^ N) ^ tt m * (∏ p, (AA m x p).det) * VW m x * EE m x) * h2
end
end MinKin
end Part4

section Part5
open Finset Polynomial Matrix
open scoped Kronecker
namespace MinKin
noncomputable section
variable {F : Type*} [Field F] {N : ℕ} [NeZero N] {m : ℕ}

/-- split the labels into those outside and inside the range of `α` -/
def spl {κ P : Type*} (α : κ → P) (hα : Function.Injective α) : {b // ∀ r, α r ≠ b} ⊕ κ ≃ P :=
  Equiv.ofBijective (Sum.elim Subtype.val α) (by
    constructor
    · rintro (a | a) (b | b) h
      · simpa [Subtype.ext_iff] using h
      · exact absurd h.symm (a.2 b)
      · exact absurd h (b.2 a)
      · simpa using hα h
    · intro b
      by_cases h : ∃ r, α r = b
      · obtain ⟨r, hr⟩ := h; exact ⟨Sum.inr r, hr⟩
      · push Not at h; exact ⟨Sum.inl ⟨b, h⟩, rfl⟩)

@[simp] lemma spl_inl {κ P : Type*} (α : κ → P) (hα : Function.Injective α) (b) : spl α hα (Sum.inl b) = b := rfl
@[simp] lemma spl_inr {κ P : Type*} (α : κ → P) (hα : Function.Injective α) (r) : spl α hα (Sum.inr r) = α r := rfl

variable {x : ZMod N → F} (hx : Function.Injective x)

/-- the matrix `P` with `P V = 1`, supported on the labels `α` -/
def PP (m : ℕ) (x : ZMod N → F) (α : Fin (m+1) → ZMod N) (hα : Function.Injective α) :
    Matrix (Fin (m+1)) (ZMod N) F :=
  (fromCols (0 : Matrix (Fin (m+1)) {b // ∀ r, α r ≠ b} F)
    (((VV m x).submatrix (spl α hα) id).toRows₂)⁻¹).submatrix id (spl α hα).symm

lemma V2_eq (α : Fin (m+1) → ZMod N) (hα : Function.Injective α) :
    ((VV m x).submatrix (spl α hα) id).toRows₂ = vandermonde (fun r => x (α r)) := by
  ext i j; rfl

include hx in
lemma V2_ne (α : Fin (m+1) → ZMod N) (hα : Function.Injective α) :
    (vandermonde (fun r => x (α r))).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.2 (hx.comp hα)

include hx in
lemma PV (α : Fin (m+1) → ZMod N) (hα : Function.Injective α) : PP m x α hα * VV m x = 1 := by
  have h : ((VV m x).submatrix (spl α hα) id) = fromRows ((VV m x).submatrix (spl α hα) id).toRows₁
      ((VV m x).submatrix (spl α hα) id).toRows₂ := (fromRows_toRows _).symm
  have h2 : PP m x α hα * VV m x = (fromCols (0 : Matrix (Fin (m+1)) {b // ∀ r, α r ≠ b} F)
    (((VV m x).submatrix (spl α hα) id).toRows₂)⁻¹) * ((VV m x).submatrix (spl α hα) id) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (spl α hα)]
    apply sum_congr rfl; intro c _
    simp only [PP, submatrix_apply, id, Equiv.symm_apply_apply]
  rw [h2]; conv_lhs => rw [h]
  rw [fromCols_mul_fromRows, Matrix.zero_mul, zero_add, toRows₂_fromRows, nonsing_inv_mul]
  rw [V2_eq]; exact isUnit_iff_ne_zero.2 (V2_ne hx α hα)

/-- the last `m+1` labels -/
def be (N m : ℕ) (r : Fin (m+1)) : ZMod N := ((N - (m+1) + r : ℕ) : ZMod N)
lemma be_val (hn : m + 1 ≤ N) (r : Fin (m+1)) : (be N m r).val = N - (m+1) + r := by
  rw [be, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
lemma be_inj (hn : m + 1 ≤ N) : Function.Injective (be N m) := by
  intro r s h
  have := congrArg ZMod.val h
  rw [be_val hn, be_val hn] at this; exact Fin.ext (by omega)

def U0 (F : Type*) [Field F] (N m : ℕ) : Matrix (ZMod N) (Fin (m+1)) F := fun i r => if i = be N m r + 1 then 1 else 0

lemma OU (r' r : Fin (m+1)) : ((OO m x)ᵀ * U0 F N m) r' r = (om x m (be N m r + 1)).coeff r' := by
  rw [Matrix.mul_apply, sum_eq_single (be N m r + 1)]
  · simp [OO, U0]
  · intro b _ hb; simp [U0, hb]
  · simp

lemma detOU (hn : m + 1 ≤ N) : (vandermonde (fun r => x (be N m r))).det * ((OO m x)ᵀ * U0 F N m).det
    = ∏ r, ee m x (be N m r + 1) := by
  have h : ∀ s r, (vandermonde (fun r => x (be N m r)) * ((OO m x)ᵀ * U0 F N m)) s r
      = (om x m (be N m r + 1)).eval (x (be N m s)) := by
    intro s r
    rw [Matrix.mul_apply, ← sum_coeff_eval (m := m+1)]
    · apply sum_congr rfl; intro c _; rw [OU, vandermonde_apply]; ring
    · intro n hn; exact coeff_eq_zero_of_natDegree_lt (by rw [om_deg]; omega)
  rw [← det_mul, det_tri (fun r : Fin (m+1) => (r : ℕ))]
  · apply prod_congr rfl; intro r _; rw [h, ee]; simp
  · intro s r hne hle
    have : (s : ℕ) ≠ r := fun h => hne (Fin.ext h)
    rw [h]
    have e : be N m s = pt (be N m r + 1) ((s : ℕ) - 1 - (r : ℕ)) := by
      simp only [pt, be]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]; exact eval_om _ _ _ (by omega)

/-- `L` vanishes outside the band -/
lemma dd_zero (i b : ZMod N) (h : ∀ r < m + 1, pt i r ≠ b) : dd m x i (Pi.single b 1) = 0 := by
  rw [dd, itp]
  rw [sum_eq_zero]; · simp
  intro r _; rw [Pi.single_eq_of_ne (h r r.2)]; simp

include hx in
lemma dd_first (hn : m + 1 ≤ N) (b : ZMod N) : dd m x b (Pi.single b 1) * ee m x (b+1) = 1 := by
  have h1 : itp x (m+1) b (Pi.single b 1) = C (dd m x b (Pi.single b 1)) * om x m (b+1) := by
    apply eq_mul_om hx hn (b+1) (deg_itp hx hn _ _)
    intro s hs
    rw [← pt_succ, eval_itp hx hn _ _ _ (by omega), Pi.single_eq_of_ne]
    intro h
    have : pt b (s+1) = pt b 0 := by rw [h, pt_zero]
    have := pt_inj (by omega) (by omega) this
    omega
  have h2 := eval_itp hx hn b (Pi.single b 1) 0 (by omega)
  rw [h1, pt_zero, eval_mul, eval_C] at h2
  rw [ee, add_sub_cancel_right, h2]; simp

def YY (m : ℕ) (x : ZMod N → F) : Matrix (ZMod N) (ZMod N) F := fun i c =>
  if h : c.val < N - (m+1) then LL m x i c else U0 F N m i ⟨c.val - (N - (m+1)), by have := c.val_lt; omega⟩

include hx in
lemma det_YY (hn : m + 2 ≤ N) : (YY m x).det = (-1) ^ (N - 1) *
    ∏ b : ZMod N, (if b.val < N - (m+1) then - dd m x b (Pi.single b 1) else 1) := by
  have h1 := det_permute (Equiv.subRight (1 : ZMod N)) ((YY m x).submatrix (Equiv.addRight (1 : ZMod N)) id)
  have h2 : ((YY m x).submatrix (Equiv.addRight (1 : ZMod N)) id).submatrix (Equiv.subRight (1 : ZMod N)) id = YY m x := by
    ext i c; simp
  rw [h2, sign_sub_one] at h1
  rw [h1]; push_cast; congr 1
  have val_add : ∀ (b : ZMod N) (s : ℕ), b.val + s < N → (b + (s : ZMod N)).val = b.val + s := by
    intro b s h
    have : b + (s : ZMod N) = ((b.val + s : ℕ) : ZMod N) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt h]
  have hbe : ∀ (c : ZMod N) (h : ¬ c.val < N - (m+1)), be N m ⟨c.val - (N - (m+1)), by have := c.val_lt; omega⟩ = c := by
    intro c h; rw [be]
    rw [show N - (m+1) + (c.val - (N - (m+1))) = c.val by omega, ZMod.natCast_zmod_val]
  rw [det_tri (fun b : ZMod N => if b.val < N - (m+1) then b.val + 1 else 0)]
  · apply prod_congr rfl; intro b _
    by_cases h : b.val < N - (m+1)
    · simp only [submatrix_apply, Equiv.coe_addRight, id, YY, h, dite_true, ite_true, LL, del, add_sub_cancel_right]
      rw [dd_zero (b+1) b, zero_sub]
      intro r hr h0
      have : pt b (r+1) = pt b 0 := by rw [pt_succ, h0, pt_zero]
      have := pt_inj (by omega) (by omega) this
      omega
    · simp only [submatrix_apply, Equiv.coe_addRight, id, YY, h, dite_false, ite_false, U0, hbe b h, ite_true]
  · intro b c hne hle
    by_cases h : c.val < N - (m+1)
    · by_cases h' : b.val < N - (m+1)
      · simp only [h, h', ite_true] at hle
        have hlt : c.val < b.val := by
          have : c.val ≠ b.val := fun e => hne (ZMod.val_injective N e.symm)
          omega
        simp only [submatrix_apply, Equiv.coe_addRight, id, YY, h, dite_true, LL, del, add_sub_cancel_right]
        rw [dd_zero (b+1) c, dd_zero b c, sub_self]
        · intro r hr h0
          have := val_add b r (by omega); rw [pt] at h0; rw [h0] at this; omega
        · intro r hr h0
          have := val_add b (r+1) (by omega); rw [← pt_succ, pt] at h0; rw [h0] at this; omega
      · simp only [h, h', ite_true, ite_false] at hle; omega
    · simp only [submatrix_apply, Equiv.coe_addRight, id, YY, h, dite_false, U0, hbe c h]
      rw [ite_eq_right]; intro h0; exact hne (add_right_cancel h0)

include hx in
lemma detL (hn : m + 2 ≤ N) (P : Matrix (Fin (m+1)) (ZMod N) F) (hP : P * VV m x = 1) :
    (LL m x + U0 F N m * P).det * EE m x = (-1) ^ m * ((OO m x)ᵀ * U0 F N m).det := by
  have hb := be_inj (N := N) (m := m) (by omega)
  have hLV := LV (m := m) hx (by omega)
  rw [gauge_indep (LL m x) (VV m x) (U0 F N m) P (PP m x (be N m) hb) hLV hP (PV hx _ hb)]
  set e := spl (be N m) hb with he
  have hV := V2_ne hx (be N m) hb
  have h1 := gauge2 ((LL m x).submatrix e e) ((VV m x).submatrix e id) ((U0 F N m).submatrix e id)
    (by rw [V2_eq]; exact hV) (by rw [submatrix_mul_equiv, hLV]; rfl)
  have h2 : (LL m x).submatrix e e + (U0 F N m).submatrix e id *
      fromCols 0 (((VV m x).submatrix e id).toRows₂)⁻¹
      = (LL m x + U0 F N m * PP m x (be N m) hb).submatrix e e := by
    ext i j
    simp only [Matrix.add_apply, submatrix_apply, Matrix.mul_apply, PP, id, ← he, Equiv.symm_apply_apply]
  have h3 : fromCols ((LL m x).submatrix e e * (fromRows 1 0 : Matrix ({b // ∀ r, be N m r ≠ b} ⊕ Fin (m+1)) {b // ∀ r, be N m r ≠ b} F))
      ((U0 F N m).submatrix e id) = (YY m x).submatrix e e := by
    ext i (c | r)
    · have hc : (c : ZMod N).val < N - (m+1) := by
        by_contra h
        have h' := (c : ZMod N).val_lt
        apply c.2 ⟨(c : ZMod N).val - (N - (m+1)), by omega⟩
        rw [be, show N - (m+1) + ((c : ZMod N).val - (N - (m+1))) = (c : ZMod N).val by omega, ZMod.natCast_zmod_val]
      rw [fromCols_apply_inl, Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [submatrix_apply, fromRows_apply_inl, fromRows_apply_inr, Matrix.zero_apply, mul_zero, sum_const_zero,
        add_zero, Matrix.one_apply, mul_ite, mul_one, sum_ite_eq', mem_univ, ite_true]
      simp [YY, he, hc]
    · have hv := be_val (N := N) (m := m) (by omega) r
      simp only [fromCols_apply_inr, submatrix_apply, id, YY, he, spl_inr]
      have hv' : ¬ (be N m r).val < N - (m+1) := by omega
      have hr : (⟨(be N m r).val - (N - (m+1)), by omega⟩ : Fin (m+1)) = r := Fin.ext (by simp only; omega)
      simp only [hv', dite_false, hr]
  rw [h2, h3, det_submatrix_equiv_self, det_submatrix_equiv_self, V2_eq, det_YY hx hn] at h1
  have h4 := detOU (x := x) (m := m) (N := N) (by omega)
  have h5 : (∏ b : ZMod N, (if b.val < N - (m+1) then - dd m x b (Pi.single b 1) else 1)) * EE m x
      = (-1) ^ (N - (m+1)) * ∏ r, ee m x (be N m r + 1) := by
    rw [EE, ← Equiv.prod_comp (Equiv.addRight (1 : ZMod N)) (fun i => ee m x i), ← prod_mul_distrib, ← Equiv.prod_comp e,
      Fintype.prod_sum_type]
    congr 1
    · have hcard : Fintype.card {b // ∀ r, be N m r ≠ b} = N - (m+1) := by
        have := Fintype.card_congr e
        simp only [Fintype.card_sum, Fintype.card_fin, ZMod.card] at this; omega
      have hp : (-1 : F) ^ (N - (m+1)) = ∏ _c : {b // ∀ r, be N m r ≠ b}, (-1 : F) := by
        rw [prod_const, card_univ, hcard]
      rw [hp]
      apply prod_congr rfl; intro c _
      have hc : (c : ZMod N).val < N - (m+1) := by
        by_contra h
        have h' := (c : ZMod N).val_lt
        apply c.2 ⟨(c : ZMod N).val - (N - (m+1)), by omega⟩
        rw [be, show N - (m+1) + ((c : ZMod N).val - (N - (m+1))) = (c : ZMod N).val by omega, ZMod.natCast_zmod_val]
      simp only [he, spl_inl, hc, ite_true, Equiv.coe_addRight, neg_mul]
      rw [dd_first hx (by omega)]
    · apply prod_congr rfl; intro r _
      have hv := be_val (N := N) (m := m) (by omega) r
      simp only [he, spl_inr, Equiv.coe_addRight]
      rw [ite_eq_right (by omega), one_mul]
  have h6 : ((-1 : F) ^ (N - 1)) * (-1) ^ (N - (m+1)) = (-1) ^ m := by
    rw [← pow_add, show N - 1 + (N - (m+1)) = 2 * (N - (m+1)) + m by omega, pow_add, pow_mul]; simp
  apply mul_right_cancel₀ hV
  rw [← h4] at h5
  calc _ = ((LL m x + U0 F N m * PP m x (be N m) hb).det * (vandermonde fun r => x (be N m r)).det) * EE m x := by ring
    _ = _ := by rw [h1, mul_assoc, h5, ← h6]; ring

include hx in
lemma OU_ne (hn : m + 2 ≤ N) : ((OO m x)ᵀ * U0 F N m).det ≠ 0 := by
  intro h
  have h4 := detOU (x := x) (m := m) (N := N) (by omega)
  rw [h, mul_zero] at h4
  have h5 := EE_ne (m := m) hx (by omega)
  rw [EE, prod_ne_zero_iff] at h5
  exact (prod_ne_zero_iff.2 fun r _ => h5 _ (mem_univ _)) h4.symm

include hx in
/-- the reduced determinant of `R (L ⊗ 1)` -/
theorem red_det (hn : m + 2 ≤ N) (α : Fin (m+1) → ZMod N) (hα : Function.Injective α) :
    ((RR m x * (LL m x ⊗ₖ (1 : Matrix (Fin m) (Fin m) F))).submatrix
        (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))
        (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))).det * (EE m x * VW m x ^ 2)
      = (-1) ^ (tt m + m) * (vandermonde fun r => x (α r)).det ^ (2 * m) := by
  set e := spl α hα with he
  let e2 : ({b // ∀ r, α r ≠ b} ⊕ Fin (m+1)) × Fin m ≃ ZMod N × Fin m := Equiv.prodCongr e (Equiv.refl _)
  have hLV := LV (m := m) hx (by omega)
  have hOL := OL (m := m) hx (by omega)
  have hVR := VR (m := m) hx (by omega)
  have h1 := gauge ((RR m x).submatrix e2 e2) ((LL m x).submatrix e e) ((VV m x).submatrix e id)
    ((OO m x).submatrix e id) ((U0 F N m).submatrix e id) (KK F m)
    (by rw [V2_eq]; exact V2_ne hx α hα) (by rw [submatrix_mul_equiv, hLV]; rfl)
    (by rw [transpose_submatrix, submatrix_mul_equiv, hOL]; rfl)
    (by
      have := congrArg (fun M => M.submatrix id e2) hVR
      simp only at this
      rw [← submatrix_mul_equiv _ _ id e2 e2] at this
      exact this)
  have h2 : (RR m x).submatrix e2 e2 * ((LL m x).submatrix e e ⊗ₖ (1 : Matrix (Fin m) (Fin m) F))
      = (RR m x * (LL m x ⊗ₖ (1 : Matrix (Fin m) (Fin m) F))).submatrix e2 e2 := by
    rw [← submatrix_mul_equiv _ _ e2 e2 e2]; rfl
  have h3 : ((OO m x).submatrix e id)ᵀ * (U0 F N m).submatrix e id = (OO m x)ᵀ * U0 F N m := by
    rw [transpose_submatrix, submatrix_mul_equiv]; rfl
  have h4 : (LL m x).submatrix e e + (U0 F N m).submatrix e id *
      fromCols 0 (((VV m x).submatrix e id).toRows₂)⁻¹
      = (LL m x + U0 F N m * PP m x α hα).submatrix e e := by
    ext i j
    simp only [Matrix.add_apply, submatrix_apply, Matrix.mul_apply, PP, id, ← he, Equiv.symm_apply_apply]
  rw [h2, h3, h4, det_submatrix_equiv_self, det_submatrix_equiv_self, V2_eq, det_KK, one_mul, Fintype.card_fin] at h1
  have h5 := detL hx hn _ (PV hx α hα)
  have h6 := det_RR (m := m) hx (by omega)
  have hE := EE_ne (m := m) hx (by omega)
  have hO := OU_ne (m := m) hx hn
  have h7 : ((-1 : F) ^ m) ^ m = (-1) ^ m := by
    rw [← pow_mul]
    rcases Nat.even_or_odd m with h | h
    · rw [h.neg_one_pow, (h.mul_right m).neg_one_pow]
    · rw [h.neg_one_pow, (h.mul h).neg_one_pow]
  have h8 := congrArg (· ^ m) h5
  simp only [mul_pow] at h8
  rw [h7] at h8
  change (((RR m x * (LL m x ⊗ₖ (1 : Matrix (Fin m) (Fin m) F))).submatrix
        (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))
        (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))).det) * _ = _ at h1
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero m hO) (pow_ne_zero m hE))
  rw [pow_add]
  calc _ = (_ * ((OO m x)ᵀ * U0 F N m).det ^ m) * (EE m x * VW m x ^ 2 * EE m x ^ m) := by ring
    _ = (vandermonde fun r => x (α r)).det ^ (2 * m) * ((RR m x).det * VW m x ^ 2 * EE m x)
        * ((LL m x + U0 F N m * PP m x α hα).det ^ m * EE m x ^ m) := by rw [h1]; ring
    _ = _ := by rw [h6, h8]; ring
end
end MinKin
end Part5

section Part6
open Finset Polynomial Matrix
open scoped Kronecker
namespace MinKin
noncomputable section

section Der
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma der_prod {F A : Type*} [CommRing F] [CommRing A] [Algebra F A] (D : Derivation F A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ r ∈ s, ∏ i ∈ s, if i = r then D (f i) else f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, D.leibniz, sum_insert ha, prod_insert ha, ih]
    simp only [ite_true, smul_eq_mul]
    have h1 : ∏ i ∈ s, (if i = a then D (f i) else f i) = ∏ i ∈ s, f i :=
      prod_congr rfl fun i hi => by rw [ite_eq_right]; rintro rfl; exact ha hi
    rw [h1, mul_sum, add_comm]; congr 1
    · ring
    · apply sum_congr rfl; intro r hr
      rw [prod_insert ha, ite_eq_right (by rintro rfl; exact ha hr)]

lemma det_row {A : Type*} [CommRing A] (M : Matrix ι ι A) :
    M.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, M i (σ i) := by
  rw [← det_transpose, det_apply']; rfl

/-- derivative of a determinant -/
lemma der_det {F A : Type*} [CommRing F] [CommRing A] [Algebra F A] (D : Derivation F A A) (M : Matrix ι ι A) :
    D M.det = ∑ r, (M.updateRow r (fun j => D (M r j))).det := by
  rw [det_row, map_sum]
  simp only [det_row (M.updateRow _ _)]
  rw [sum_comm]
  apply sum_congr rfl; intro σ _
  rw [D.leibniz, D.map_intCast, smul_zero, add_zero, der_prod, smul_eq_mul, mul_sum]
  apply sum_congr rfl; intro r _
  congr 1; apply prod_congr rfl; intro i _
  by_cases h : i = r
  · subst h; simp
  · simp [h]

variable {K : Type*} [Field K]

lemma det_up1 (M : Matrix ι ι K) (hM : M.det ≠ 0) (r : ι) (v : ι → K) :
    (M.updateRow r v).det = (v ᵥ* M⁻¹) r * M.det := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose, Matrix.inv_def,
    vecMul_smul]
  simp only [Pi.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  field_simp

lemma det_up2 (M : Matrix ι ι K) (hM : M.det ≠ 0) (r s : ι) (hrs : r ≠ s) (v w : ι → K) :
    ((M.updateRow r v).updateRow s w).det
      = ((v ᵥ* M⁻¹) r * (w ᵥ* M⁻¹) s - (v ᵥ* M⁻¹) s * (w ᵥ* M⁻¹) r) * M.det := by
  have hu := isUnit_iff_ne_zero.2 hM
  set p := v ᵥ* M⁻¹ with hp
  set q := w ᵥ* M⁻¹ with hq
  have hv : p ᵥ* M = v := by rw [hp, vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
  have hw : q ᵥ* M = w := by rw [hq, vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
  let A : Matrix ι (Fin 2) K := fun i a => if i = ![r, s] a then 1 else 0
  let B : Matrix (Fin 2) ι K := fun a j => ![p, q] a j - if j = ![r, s] a then 1 else 0
  have h : (M.updateRow r v).updateRow s w = (1 + A * B) * M := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have e0 : (B * M) 0 j = v j - M r j := by
      rw [Matrix.mul_apply, ← hv]; simp [B, sub_mul, sum_sub_distrib, vecMul, dotProduct]
      rw [sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]; simp
    have e1 : (B * M) 1 j = w j - M s j := by
      rw [Matrix.mul_apply, ← hw]; simp [B, sub_mul, sum_sub_distrib, vecMul, dotProduct, ite_mul]
    rw [e0, e1]
    by_cases h1 : i = s
    · subst h1; simp [A, Ne.symm hrs]
    · by_cases h2 : i = r
      · subst h2; simp [A, h1]
      · simp [A, h1, h2]
  rw [h, det_mul, det_one_add_mul_comm, det_fin_two]
  congr 1
  have e : ∀ a b, (1 + B * A : Matrix (Fin 2) (Fin 2) K) a b = ![p, q] a (![r, s] b) - (if ![r, s] b = ![r, s] a then 1 else 0) + if a = b then 1 else 0 := by
    intro a b
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]; simp [A, B]; ring
  rw [e, e, e, e]; simp [hrs, Ne.symm hrs]

/-- second logarithmic derivative of a determinant in the entries -/
lemma second_log (M : Matrix ι ι K) (hM : M.det ≠ 0) (E G : ι → ι → K) :
    (∑ r, ∑ s, if s = r then 0 else ((M.updateRow r (E r)).updateRow s (G s)).det) / M.det
      - (∑ r, (M.updateRow r (E r)).det) * (∑ s, (M.updateRow s (G s)).det) / M.det ^ 2
      = - ∑ r, ∑ s, (E r ᵥ* M⁻¹) s * (G s ᵥ* M⁻¹) r := by
  have h1 : (∑ r, ∑ s, if s = r then 0 else ((M.updateRow r (E r)).updateRow s (G s)).det)
      = (∑ r, ∑ s, ((E r ᵥ* M⁻¹) r * (G s ᵥ* M⁻¹) s - (E r ᵥ* M⁻¹) s * (G s ᵥ* M⁻¹) r)) * M.det := by
    rw [sum_mul]; apply sum_congr rfl; intro r _
    rw [sum_mul]; apply sum_congr rfl; intro s _
    by_cases h : s = r
    · subst h; simp
    · rw [ite_eq_right h, det_up2 M hM r s (Ne.symm h)]
  have h2 : ∀ H : ι → ι → K, (∑ r, (M.updateRow r (H r)).det) = (∑ r, (H r ᵥ* M⁻¹) r) * M.det := by
    intro H; rw [sum_mul]; exact sum_congr rfl fun r _ => det_up1 M hM r _
  rw [h1, h2, h2]
  simp only [sum_sub_distrib]
  rw [show ∑ r, ∑ s, (E r ᵥ* M⁻¹) r * (G s ᵥ* M⁻¹) s = (∑ r, (E r ᵥ* M⁻¹) r) * ∑ s, (G s ᵥ* M⁻¹) s by
    rw [sum_mul_sum]]
  field_simp; ring
end Der

variable {F : Type*} [Field F] {N : ℕ} [NeZero N]

/-! ### Definitions -/

/-- homogeneous coordinates of the `n = N+1` points of `CP^m`: point `b` is `(1, z_{b,1}, …, z_{b,m})`
and the last point (`none`) is `(0,…,0,1)` -/
def vec {A : Type*} [CommRing A] {m : ℕ} (z : ZMod N → Fin m → A) : Option (ZMod N) → Fin (m+1) → A
  | some b => Fin.cons 1 (z b)
  | none => Pi.single (Fin.last m) 1

/-- the `k × k` minor `|c_1, …, c_k|` with `k = m+1` -/
def minor {A : Type*} [CommRing A] {m : ℕ} (z : ZMod N → Fin m → A) (c : Fin (m+1) → Option (ZMod N)) : A :=
  (Matrix.of fun r => vec z (c r)).det

/-- the label sets with nonzero kinematic invariants: `{i,…,i+k-1}` and `{i,…,i+k-2,n}` -/
def col (N m : ℕ) : ZMod N ⊕ ZMod N → Fin (m+1) → Option (ZMod N)
  | Sum.inl i => fun r => some (i + ((r : ℕ) : ZMod N))
  | Sum.inr i => fun r => if (r : ℕ) < m then some (i + ((r : ℕ) : ZMod N)) else none

/-- the minimal kinematics -/
def kin (m : ℕ) (x : ZMod N → F) : ZMod N ⊕ ZMod N → F
  | Sum.inl i => x i - x (i + (m : ZMod N))
  | Sum.inr i => x (i + (m : ZMod N)) - x (i - 1)

/-- a minor as a polynomial in the coordinates `z_{a,i}` -/
def minorP (F : Type*) [Field F] {m : ℕ} (c : Fin (m+1) → Option (ZMod N)) : MvPolynomial (ZMod N × Fin m) F :=
  minor (fun b i => MvPolynomial.X (b, i)) c

def evz {m : ℕ} (z : ZMod N → Fin m → F) : MvPolynomial (ZMod N × Fin m) F →+* F :=
  MvPolynomial.eval fun p => z p.1 p.2

/-- first derivative of the potential `S = ∑ s_B log |B|` with respect to `z_{a,i}` -/
def grad {m : ℕ} (x : ZMod N → F) (z : ZMod N → Fin m → F) (a : ZMod N × Fin m) : F :=
  ∑ B, kin m x B * (evz z (MvPolynomial.pderiv a (minorP F (col N m B))) / evz z (minorP F (col N m B)))

/-- second derivative of the potential with respect to `z_a` and `z_b` -/
def hess {m : ℕ} (x : ZMod N → F) (z : ZMod N → Fin m → F) : Matrix (ZMod N × Fin m) (ZMod N × Fin m) F := fun a b =>
  ∑ B, kin m x B *
    (evz z (MvPolynomial.pderiv b (MvPolynomial.pderiv a (minorP F (col N m B)))) / evz z (minorP F (col N m B))
      - evz z (MvPolynomial.pderiv a (minorP F (col N m B))) * evz z (MvPolynomial.pderiv b (minorP F (col N m B)))
        / evz z (minorP F (col N m B)) ^ 2)

/-- the solution: the Veronese configuration `z_{b,i} = x_b^i` -/
def ver (m : ℕ) (x : ZMod N → F) : ZMod N → Fin m → F := fun b i => x b ^ ((i : ℕ) + 1)

variable {m : ℕ}

/-! ### Derivatives -/

/-- derivative of the coordinate vector of the point `p` with respect to `z_a` -/
def dv (A : Type*) [CommRing A] (a : ZMod N × Fin m) (p : Option (ZMod N)) : Fin (m+1) → A :=
  fun j => if p = some a.1 ∧ j = a.2.succ then 1 else 0

lemma pd_vec (a : ZMod N × Fin m) (p : Option (ZMod N)) (j : Fin (m+1)) :
    MvPolynomial.pderiv a (vec (fun b i => (MvPolynomial.X (b, i) : MvPolynomial (ZMod N × Fin m) F)) p j)
      = dv _ a p j := by
  rcases p with _ | b
  · by_cases h : j = Fin.last m
    · subst h; simp [vec, dv]
    · simp [vec, dv, Pi.single_eq_of_ne h]
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp [vec, dv, (Fin.succ_ne_zero _).symm]
    · simp only [vec, Fin.cons_succ, dv, MvPolynomial.pderiv_X, Option.some.injEq, Fin.succ_inj]
      by_cases h : (b, i) = a
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, ite_eq_right]
        rintro ⟨h1, h2⟩; exact h (Prod.ext h1 h2)

lemma evz_vec (z : ZMod N → Fin m → F) (p : Option (ZMod N)) (j : Fin (m+1)) :
    evz z (vec (fun b i => (MvPolynomial.X (b, i) : MvPolynomial (ZMod N × Fin m) F)) p j) = vec z p j := by
  rcases p with _ | b
  · by_cases h : j = Fin.last m
    · subst h; simp [vec]
    · simp [vec, Pi.single_eq_of_ne h]
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp [vec]
    · simp [vec, evz]

lemma evz_dv (z : ZMod N → Fin m → F) (a) (p : Option (ZMod N)) (j : Fin (m+1)) :
    evz z (dv (MvPolynomial (ZMod N × Fin m) F) a p j) = dv F a p j := by
  simp only [dv]; split_ifs <;> simp

lemma evz_minorP (z : ZMod N → Fin m → F) (c) : evz z (minorP F c) = minor z c := by
  rw [minorP, minor, RingHom.map_det, minor]; congr 1; ext r j; exact evz_vec z _ _

lemma evz_pd (z : ZMod N → Fin m → F) (a) (c) : evz z (MvPolynomial.pderiv a (minorP F c))
    = ∑ r, ((Matrix.of fun r => vec z (c r)).updateRow r (dv F a (c r))).det := by
  rw [minorP, minor, der_det, map_sum]; apply sum_congr rfl; intro r _
  rw [RingHom.map_det]; congr 1; ext s j
  by_cases h : s = r
  · subst h; simp [pd_vec, evz_dv]
  · simp [h, evz_vec]

lemma evz_pd2 (z : ZMod N → Fin m → F) (a b) (c) :
    evz z (MvPolynomial.pderiv b (MvPolynomial.pderiv a (minorP F c)))
    = ∑ r, ∑ s, if s = r then 0 else
        (((Matrix.of fun r => vec z (c r)).updateRow r (dv F a (c r))).updateRow s (dv F b (c s))).det := by
  rw [minorP, minor, der_det, map_sum, map_sum]; apply sum_congr rfl; intro r _
  rw [der_det, map_sum]; apply sum_congr rfl; intro s _
  rw [RingHom.map_det]
  by_cases h : s = r
  · subst h
    rw [ite_eq_left rfl]
    apply det_eq_zero_of_row_eq_zero s
    intro j
    have : MvPolynomial.pderiv b (dv (MvPolynomial (ZMod N × Fin m) F) a (c s) j) = 0 := by
      simp only [dv]; split_ifs <;> simp
    simp [pd_vec, this]
  · rw [ite_eq_right h]; congr 1; ext t j
    by_cases h1 : t = s
    · subst h1; simp [h, pd_vec, evz_dv]
    · by_cases h2 : t = r
      · subst h2; simp [h1, pd_vec, evz_dv]
      · simp [h1, h2, evz_vec]

lemma dv_vecMul (W : Matrix (Fin (m+1)) (Fin (m+1)) F) (a : ZMod N × Fin m) (p) (s) :
    (dv F a p ᵥ* W) s = if p = some a.1 then W a.2.succ s else 0 := by
  simp only [vecMul, dotProduct, dv]
  by_cases h : p = some a.1 <;> simp [h]

/-- the dual basis of a window, attached to the label `p` -/
def dual (z : ZMod N → Fin m → F) (c : Fin (m+1) → Option (ZMod N)) (p : ZMod N) (j : Fin (m+1)) : F :=
  ∑ r, if c r = some p then (Matrix.of fun r => vec z (c r))⁻¹ j r else 0

lemma grad_eq (x : ZMod N → F) (z : ZMod N → Fin m → F) (hz : ∀ B, minor z (col N m B) ≠ 0) (a) :
    grad x z a = ∑ B, kin m x B * dual z (col N m B) a.1 a.2.succ := by
  apply sum_congr rfl; intro B _; congr 1
  rw [evz_pd, evz_minorP, div_eq_iff (hz B), dual, sum_mul]
  apply sum_congr rfl; intro r _
  rw [det_up1 _ (hz B), dv_vecMul]; rfl

lemma hess_eq (x : ZMod N → F) (z : ZMod N → Fin m → F) (hz : ∀ B, minor z (col N m B) ≠ 0) (a b) :
    hess x z a b = - ∑ B, kin m x B * (dual z (col N m B) b.1 a.2.succ * dual z (col N m B) a.1 b.2.succ) := by
  rw [← sum_neg_distrib]
  apply sum_congr rfl; intro B _; rw [← mul_neg]; congr 1
  rw [evz_pd2, evz_pd, evz_pd, evz_minorP]
  have := second_log (Matrix.of fun r => vec z (col N m B r)) (hz B) (fun r => dv F a (col N m B r))
    (fun s => dv F b (col N m B s))
  rw [show minor z (col N m B) = (Matrix.of fun r => vec z (col N m B r)).det from rfl, this]
  congr 1
  simp only [dv_vecMul, dual]
  rw [sum_mul_sum, sum_comm]
  apply sum_congr rfl; intro r _; apply sum_congr rfl; intro s _
  split_ifs <;> simp
end
end MinKin
end Part6

section Part7
open Finset Polynomial Matrix
open scoped Kronecker
namespace MinKin
noncomputable section
variable {F : Type*} [Field F] {N : ℕ} [NeZero N] {m : ℕ}
variable {x : ZMod N → F} (hx : Function.Injective x)

lemma vec_ver (b : ZMod N) (j : Fin (m+1)) : vec (ver m x) (some b) j = x b ^ (j : ℕ) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [vec]
  · simp [vec, ver]

lemma Mver_inl (i : ZMod N) : (Matrix.of fun r => vec (ver m x) (col N m (Sum.inl i) r))
    = vandermonde (fun r : Fin (m+1) => x (pt i r)) := by
  ext r j; exact vec_ver _ _

lemma sum_fin_coeff (n : ℕ) (P : F[X]) (hP : P.degree < n) (y : F) :
    ∑ c : Fin n, y ^ (c : ℕ) * P.coeff c = P.eval y := by
  rw [← sum_coeff_eval P ((degree_lt_iff_coeff_zero _ _).1 hP) y]
  exact sum_congr rfl fun _ _ => mul_comm _ _

include hx
lemma inv_inl (hn : m + 1 ≤ N) (i : ZMod N) :
    (Matrix.of fun r => vec (ver m x) (col N m (Sum.inl i) r)) * (Matrix.of fun (c r : Fin (m+1)) => (bas x (m+1) i r).coeff c)
      = 1 := by
  rw [Mver_inl]; ext r s
  rw [Matrix.mul_apply]
  simp only [vandermonde_apply, Matrix.of_apply]
  rw [sum_fin_coeff _ _ (deg_bas hx hn i s), eval_bas hx hn, Matrix.one_apply]

lemma inv_inr (hn : m + 1 ≤ N) (i : ZMod N) :
    (Matrix.of fun r => vec (ver m x) (col N m (Sum.inr i) r))
      * (Matrix.of fun (c r : Fin (m+1)) => if h : (r : ℕ) < m then (bas x m i ⟨r, h⟩).coeff c else (om x m i).coeff c)
      = 1 := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, col]
  have hlift : ∀ q : Fin m, (bas x m i q).degree < (m + 1 : ℕ) := fun q =>
    lt_trans (deg_bas hx (by omega) i q) (by exact_mod_cast Nat.lt_succ_self m)
  have hom : (om x m i).degree < (m + 1 : ℕ) := by
    rw [degree_eq_natDegree (om_monic m i).ne_zero, om_deg]; exact_mod_cast Nat.lt_succ_self m
  by_cases h : (r : ℕ) < m
  · simp only [h, ite_true, vec_ver]
    by_cases h' : (s : ℕ) < m
    · simp only [h', dite_true]
      rw [sum_fin_coeff _ _ (hlift _)]
      have := eval_bas hx (n := m) (by omega) i ⟨s, h'⟩ ⟨r, h⟩
      rw [show x (i + ((r : ℕ) : ZMod N)) = x (pt i (⟨r, h⟩ : Fin m)) from rfl, this, Matrix.one_apply]
      simp [Fin.ext_iff]
    · simp only [h', dite_false]
      rw [sum_fin_coeff _ _ hom, show x (i + ((r : ℕ) : ZMod N)) = x (pt i r) from rfl, eval_om _ _ _ h,
        Matrix.one_apply_ne]
      intro e; rw [e] at h; exact h' h
  · have hr : r = Fin.last m := Fin.ext (by simp; omega)
    simp only [h, ite_false, vec]
    rw [sum_eq_single (Fin.last m)]
    · by_cases h' : (s : ℕ) < m
      · simp only [h', dite_true]
        rw [Matrix.one_apply_ne (by rintro rfl; exact h h')]
        have := coeff_eq_zero_of_degree_lt (n := m) (deg_bas hx (n := m) (by omega) i ⟨s, h'⟩)
        simp [this]
      · have hs : s = Fin.last m := Fin.ext (by simp; omega)
        simp only [h', dite_false]
        have := (om_monic (x := x) m i).coeff_natDegree
        rw [om_deg] at this
        rw [hr, hs, Matrix.one_apply_eq]; simp [this]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp

lemma ver_ne (hn : m + 1 ≤ N) (B) : minor (ver m x) (col N m B) ≠ 0 := by
  intro h
  rcases B with i | i
  · have := congrArg det (inv_inl hx hn i)
    rw [det_mul, show (Matrix.of fun r => vec (ver m x) (col N m (Sum.inl i) r)).det = 0 from h] at this
    simp at this
  · have := congrArg det (inv_inr hx hn i)
    rw [det_mul, show (Matrix.of fun r => vec (ver m x) (col N m (Sum.inr i) r)).det = 0 from h] at this
    simp at this

lemma dual_inl (hn : m + 1 ≤ N) (i p : ZMod N) (j : Fin (m+1)) :
    dual (ver m x) (col N m (Sum.inl i)) p j = (lag x (m+1) i p).coeff j := by
  rw [dual, inv_eq_right_inv (inv_inl hx hn i), lag, finsetSum_coeff]
  apply sum_congr rfl; intro r _
  have e : (col N m (Sum.inl i) r = some p) ↔ pt i r = p := by simp [col, pt]
  by_cases h : pt i r = p
  · rw [ite_eq_left h, ite_eq_left (e.2 h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.1 h'))]; simp

lemma dual_inr (hn : m + 1 ≤ N) (i p : ZMod N) (j : Fin (m+1)) :
    dual (ver m x) (col N m (Sum.inr i)) p j = (lag x m i p).coeff j := by
  rw [dual, inv_eq_right_inv (inv_inr hx hn i), lag, finsetSum_coeff, Fin.sum_univ_castSucc]
  have h1 : (if col N m (Sum.inr i) (Fin.last m) = some p then
      (Matrix.of fun (c r : Fin (m+1)) => if h : (r : ℕ) < m then (bas x m i ⟨r, h⟩).coeff c else (om x m i).coeff c)
        j (Fin.last m) else 0) = 0 := by simp [col]
  rw [h1, add_zero]
  apply sum_congr rfl; intro r _
  have e : (col N m (Sum.inr i) r.castSucc = some p) ↔ pt i r = p := by simp [col, pt]
  by_cases h : pt i r = p
  · rw [ite_eq_left h, ite_eq_left (e.2 h)]; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.1 h'))]; simp

/-- change of coordinates, one block -/
def tb (y : F) : Matrix (Fin m) (Fin m) F := fun c j => if c = j then 1 else if (c : ℕ) = j + 1 then - y else 0

omit hx in
lemma tb_sum (y : F) (q : F[X]) (hq : q.coeff m = 0) (j : Fin m) :
    ∑ c : Fin m, q.coeff c * tb y c j = ((X - C y) * q).coeff (j + 1) := by
  rw [coeff_X_sub_C_mul]
  have h : ∀ c : Fin m, q.coeff c * tb y c j = (if c = j then q.coeff j else 0)
      + (if (c : ℕ) = j + 1 then - (q.coeff (j+1) * y) else 0) := by
    intro c; rw [tb]
    by_cases h1 : c = j
    · subst h1; simp
    · by_cases h2 : (c : ℕ) = j + 1
      · simp [h1, h2]
      · simp [h1, h2]
  rw [sum_congr rfl fun c _ => h c, sum_add_distrib, sum_ite_eq' univ j, sub_eq_add_neg]
  simp only [mem_univ, ite_true]; congr 1
  by_cases h3 : (j : ℕ) + 1 < m
  · rw [sum_eq_single (⟨j + 1, h3⟩ : Fin m)]
    · simp [mul_comm]
    · intro b _ hb; rw [ite_eq_right]; intro e; exact hb (Fin.ext e)
    · simp
  · have : (j : ℕ) + 1 = m := by have := j.2; omega
    rw [this, hq]; simp

lemma lag_top (hn : m ≤ N) (i p : ZMod N) : (lag x m i p).coeff m = 0 := by
  rw [lag_eq_itp hx]; exact coeff_eq_zero_of_degree_lt (deg_itp hx hn i _)

/-- the Hessian at the Veronese configuration, entrywise -/
lemma hess_ver (hn : m + 1 ≤ N) (a b : ZMod N) (i j : Fin m) :
    hess x (ver m x) (a, i) (b, j) = - ∑ c, ∑ c', tb (x a) c i *
      (RR m x * (LL m x ⊗ₖ (1 : Matrix (Fin m) (Fin m) F))) (a, c) (b, c') * tb (x b) c' j := by
  have hk := key hx hn (fun b' => if b' = b then lcoeff F ((j : ℕ) + 1) else 0) a
  have hc : ∀ (n : ℕ) (w : ZMod N) (f : F),
      itp x n w (fun b' => (if b' = b then lcoeff F ((j : ℕ) + 1) else (0 : F[X] →ₗ[F] F)) (lag x n w a))
        = C ((lag x n w a).coeff (j+1)) * lag x n w b := by
    intro n w _
    rw [lag_eq_itp hx n w b, ← itp_smul]; congr 1; funext b'
    split_ifs <;> simp
  simp only [hc _ _ (0:F)] at hk
  have h1 : hess x (ver m x) (a, i) (b, j)
      = ∑ w, LL m x w b * ((C (x b) - X) * lag x m w a).coeff (j+1) * (om x m w).coeff (i+1) := by
    rw [hess_eq _ _ (ver_ne hx hn), Fintype.sum_sum_type]
    have h2 := congrArg (fun P => P.coeff ((i : ℕ) + 1)) hk
    simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_neg] at h2
    simp only [dual_inl hx hn, dual_inr hx hn, kin, Fin.val_succ]
    have h5 : ∑ w, LL m x w b * ((C (x b) - X) * lag x m w a).coeff (j+1) * (om x m w).coeff (i+1)
      = ∑ w, del m x w (fun b' => (if b' = b then lcoeff F ((j : ℕ) + 1) else (0 : F[X] →ₗ[F] F))
        ((C (x b') - X) * lag x m w a)) * (om x m w).coeff (i+1) := by
      apply sum_congr rfl; intro w _; congr 1
      rw [del_sum, sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · simp
    rw [h5, ← neg_neg (∑ w, del m x w _ * _), ← h2]; congr 1; congr 1 <;>
      · apply sum_congr rfl; intro w _; simp only [pt]; ring
  rw [h1, ← sum_neg_distrib]
  have h3 : ∀ c c', (RR m x * (LL m x ⊗ₖ (1 : Matrix (Fin m) (Fin m) F))) (a, c) (b, c')
      = ∑ w, (nod x m w a).coeff c * (lag x m w a).coeff c' * LL m x w b := by
    intro c c'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply sum_congr rfl; intro w _
    rw [sum_eq_single c']
    · simp [RR]
    · intro d _ hd; simp [Matrix.one_apply_ne hd]
    · simp
  simp only [h3]
  have h4 : ∀ w, LL m x w b * ((C (x b) - X) * lag x m w a).coeff (j+1) * (om x m w).coeff (i+1)
      = - (LL m x w b * (∑ c' : Fin m, (lag x m w a).coeff c' * tb (x b) c' j)
          * ∑ c : Fin m, (nod x m w a).coeff c * tb (x a) c i) := by
    intro w
    rw [tb_sum _ _ (lag_top hx (by omega) w a)]
    have e : (C (x b) - X) * lag x m w a = - ((X - C (x b)) * lag x m w a) := by ring
    rw [e, coeff_neg]
    by_cases h : ∃ s < m, pt w s = a
    · obtain ⟨s, hs, rfl⟩ := h
      rw [tb_sum _ _ (nod_coeff (by omega) w s hs m le_rfl), ← om_nod (by omega) w s hs]; ring
    · have : lag x m w a = 0 := by
        rw [lag]; apply sum_eq_zero; intro r _
        rw [ite_eq_right]; intro h0; exact h ⟨r, r.2, h0⟩
      rw [this]; simp
  rw [sum_congr rfl fun w _ => h4 w]
  simp only [sum_neg_distrib, mul_sum, sum_mul]
  congr 1
  rw [sum_comm]; apply sum_congr rfl; intro c _
  rw [sum_comm]; apply sum_congr rfl; intro c' _
  apply sum_congr rfl; intro w _; ring

omit hx in
lemma det_T (C' : Type*) [Fintype C'] [DecidableEq C'] (y : C' → F) :
    (Matrix.of fun (p q : C' × Fin m) => if p.1 = q.1 then tb (y p.1) p.2 q.2 else 0).det = 1 := by
  rw [det_tri (fun p => m - (p.2 : ℕ))]
  · apply prod_eq_one; intro p _; simp [tb]
  · rintro ⟨a, c⟩ ⟨b, j⟩ hne hle
    simp only [Matrix.of_apply]
    by_cases h : a = b
    · subst h
      have h1 : c ≠ j := fun h => hne (by rw [h])
      simp only at hle
      simp only [ite_true, tb, h1, ite_false]
      rw [ite_eq_right]; have := c.2; have := j.2; omega
    · simp [h]

/-- the determinant of the Hessian with the rows and columns of the labels `α` (and `n`) deleted -/
theorem det_hess (hn : m + 2 ≤ N) (α : Fin (m+1) → ZMod N) (hα : Function.Injective α) :
    ((hess x (ver m x)).submatrix
        (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))
        (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))).det * (EE m x * VW m x ^ 2)
      = (-1) ^ (m * (N - (m+1))) * (-1) ^ (tt m + m) * (vandermonde fun r => x (α r)).det ^ (2 * m) := by
  set M := (RR m x * (LL m x ⊗ₖ (1 : Matrix (Fin m) (Fin m) F))) with hM
  set T := (Matrix.of fun (p q : {b // ∀ r, α r ≠ b} × Fin m) => if p.1 = q.1 then tb (x p.1) p.2 q.2 else 0) with hT
  have h1 : (hess x (ver m x)).submatrix
        (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))
        (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))
      = - (Tᵀ * M.submatrix
        (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))
        (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2)) * T) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single b]
    · rw [submatrix_apply, hess_ver hx (by omega), sum_comm]; congr 1
      apply sum_congr rfl; intro c' _
      rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single a, sum_mul]
      · apply sum_congr rfl; intro c _; simp [hT, hM]
      · intro a' _ ha'; simp [hT, ha']
      · simp
    · intro b' _ hb'; simp [hT, hb']
    · simp
  have hcard : Fintype.card {b // ∀ r, α r ≠ b} = N - (m+1) := by
    have := Fintype.card_congr (spl α hα)
    simp only [Fintype.card_sum, Fintype.card_fin, ZMod.card] at this; omega
  have hTd : T.det = 1 := by rw [hT]; exact det_T {b // ∀ r, α r ≠ b} (fun c => x (c : ZMod N))
  have hr := red_det hx hn α hα
  rw [← hM] at hr
  rw [h1, det_neg, det_mul, det_mul, det_transpose, hTd, one_mul, mul_one, Fintype.card_prod, hcard,
    Fintype.card_fin, mul_assoc, hr, mul_comm (N - (m+1)) m, mul_assoc]
end
end MinKin
end Part7

section Part8
open Finset Polynomial Matrix
open scoped Kronecker
namespace MinKin
noncomputable section
variable {F : Type*} [Field F] {N : ℕ} [NeZero N] {m : ℕ}

section U
variable (z : ZMod N → Fin m → F)

/-- coordinates of `w` in the basis given by the window `B` -/
def cf (B : ZMod N ⊕ ZMod N) (r : Fin (m+1)) : (Fin (m+1) → F) →ₗ[F] F :=
  LinearMap.proj r ∘ₗ Matrix.vecMulLinear (Matrix.of fun r => vec z (col N m B r))⁻¹

lemma cf_apply (B) (r : Fin (m+1)) (w) : cf z B r w = (w ᵥ* (Matrix.of fun r => vec z (col N m B r))⁻¹) r := rfl

variable {z} (hz : ∀ B, minor z (col N m B) ≠ 0)
include hz

lemma cf_exp (B) (w : Fin (m+1) → F) : w = ∑ r, cf z B r w • vec z (col N m B r) := by
  have hu : IsUnit (Matrix.of fun r => vec z (col N m B r)).det := isUnit_iff_ne_zero.2 (hz B)
  have h : (w ᵥ* (Matrix.of fun r => vec z (col N m B r))⁻¹) ᵥ* (Matrix.of fun r => vec z (col N m B r)) = w := by
    rw [vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
  conv_lhs => rw [← h]
  rw [vecMul_eq_sum]; rfl

lemma cf_self (B) (r s : Fin (m+1)) : cf z B r (vec z (col N m B s)) = if s = r then 1 else 0 := by
  have hu : IsUnit (Matrix.of fun r => vec z (col N m B r)).det := isUnit_iff_ne_zero.2 (hz B)
  have h := congrFun (congrFun (mul_nonsing_inv _ hu) s) r
  rw [Matrix.one_apply] at h; rw [← h]; rfl

/-- `f`, `g`, `H`, `φ` of the proof -/
def ff (z : ZMod N → Fin m → F) (i : ZMod N) (r : Fin (m+1)) := cf z (Sum.inl i) r
def gg (z : ZMod N → Fin m → F) (i : ZMod N) (r : Fin m) := cf z (Sum.inr i) r.castSucc
def HH (z : ZMod N → Fin m → F) (i : ZMod N) := cf z (Sum.inr i) (Fin.last m)
def ph (z : ZMod N → Fin m → F) (i : ZMod N) (r : Fin (m+1)) : F := ff z i r (vec z none)

lemma exp2 (i : ZMod N) (w : Fin (m+1) → F) :
    w = (∑ r : Fin m, gg z i r w • vec z (some (i + ((r : ℕ) : ZMod N)))) + HH z i w • vec z none := by
  have h := cf_exp hz (Sum.inr i) w
  rw [Fin.sum_univ_castSucc] at h
  simpa [col, gg, HH] using h

lemma ff_self (i : ZMod N) (r s : Fin (m+1)) : ff z i r (vec z (some (i + ((s : ℕ) : ZMod N)))) = if s = r then 1 else 0 :=
  cf_self hz (Sum.inl i) r s

lemma gg_self (i : ZMod N) (r s : Fin m) : gg z i r (vec z (some (i + ((s : ℕ) : ZMod N)))) = if s = r then 1 else 0 := by
  have := cf_self hz (Sum.inr i) r.castSucc s.castSucc
  simpa [col, gg] using this

lemma HH_self (i : ZMod N) (s : Fin m) : HH z i (vec z (some (i + ((s : ℕ) : ZMod N)))) = 0 := by
  have := cf_self hz (Sum.inr i) (Fin.last m) s.castSucc
  simpa [col, HH] using this

lemma HH_none (i : ZMod N) : HH z i (vec z none) = 1 := by
  have := cf_self hz (Sum.inr i) (Fin.last m) (Fin.last m)
  simpa [col, HH] using this

lemma relA (i : ZMod N) (r : Fin m) (w) : ff z i r.castSucc w = gg z i r w + ph z i r.castSucc * HH z i w := by
  conv_lhs => rw [exp2 hz i w]
  rw [map_add, map_sum, map_smul, sum_eq_single r]
  · rw [map_smul]
    have := ff_self hz i r.castSucc r.castSucc
    simp only [Fin.val_castSucc, ite_true] at this
    rw [this]; simp [ph]; ring
  · intro s _ hs
    have := ff_self hz i r.castSucc s.castSucc
    simp only [Fin.val_castSucc, Fin.castSucc_inj, hs, ite_false] at this
    rw [map_smul, this, smul_zero]
  · simp

lemma relA' (i : ZMod N) (w) : ff z i (Fin.last m) w = ph z i (Fin.last m) * HH z i w := by
  conv_lhs => rw [exp2 hz i w]
  rw [map_add, map_sum, map_smul, sum_eq_zero]
  · simp [ph]; ring
  · intro s _
    have := ff_self hz i (Fin.last m) s.castSucc
    simp only [Fin.val_castSucc, (Fin.castSucc_lt_last s).ne, ite_false] at this
    rw [map_smul, this, smul_zero]

lemma relB (i : ZMod N) (r : Fin m) (w) : ff z i r.succ w = gg z (i+1) r w + ph z i r.succ * HH z (i+1) w := by
  conv_lhs => rw [exp2 hz (i+1) w]
  have e : ∀ s : Fin m, i + 1 + ((s : ℕ) : ZMod N) = i + ((s.succ : ℕ) : ZMod N) := by
    intro s; rw [Fin.val_succ]; push_cast; ring
  rw [map_add, map_sum, map_smul, sum_eq_single r]
  · rw [map_smul, e, ff_self hz i r.succ r.succ]; simp [ph]; ring
  · intro s _ hs
    rw [map_smul, e, ff_self hz i r.succ s.succ]; simp [hs]
  · simp

lemma relB' (i : ZMod N) (w) : ff z i 0 w = ph z i 0 * HH z (i+1) w := by
  conv_lhs => rw [exp2 hz (i+1) w]
  have e : ∀ s : Fin m, i + 1 + ((s : ℕ) : ZMod N) = i + ((s.succ : ℕ) : ZMod N) := by
    intro s; rw [Fin.val_succ]; push_cast; ring
  rw [map_add, map_sum, map_smul, sum_eq_zero]
  · simp [ph]; ring
  · intro s _
    rw [map_smul, e, ff_self hz i 0 s.succ]; simp [Fin.succ_ne_zero]

lemma ph_zero (i : ZMod N) : ph z i 0 * HH z (i+1) (vec z (some i)) = 1 := by
  rw [← relB' hz]
  have := ff_self hz i 0 0
  simpa using this

lemma ph_last (i : ZMod N) : ph z i (Fin.last m) * HH z i (vec z (some (i + (m : ZMod N)))) = 1 := by
  rw [← relA' hz]
  have := ff_self hz i (Fin.last m) (Fin.last m)
  simpa using this

variable {x : ZMod N → F} (hc : ∀ a, grad x z a = 0)
include hc

/-- the critical point equations in every direction -/
lemma crit (a : ZMod N) (w : Fin (m+1) → F) :
    ∑ r : Fin (m+1), (x (a - (r : ℕ)) - x (a - (r : ℕ) + (m : ZMod N))) * ff z (a - (r : ℕ)) r w
      + ∑ r : Fin m, (x (a - (r : ℕ) + (m : ZMod N)) - x (a - (r : ℕ) - 1)) * gg z (a - (r : ℕ)) r w = 0 := by
  let Φ : (Fin (m+1) → F) →ₗ[F] F := ∑ r : Fin (m+1), (x (a - (r : ℕ)) - x (a - (r : ℕ) + (m : ZMod N))) • ff z (a - (r : ℕ)) r
      + ∑ r : Fin m, (x (a - (r : ℕ) + (m : ZMod N)) - x (a - (r : ℕ) - 1)) • gg z (a - (r : ℕ)) r
  have hΦ : ∀ w, Φ w = ∑ r : Fin (m+1), (x (a - (r : ℕ)) - x (a - (r : ℕ) + (m : ZMod N))) * ff z (a - (r : ℕ)) r w
      + ∑ r : Fin m, (x (a - (r : ℕ) + (m : ZMod N)) - x (a - (r : ℕ) - 1)) * gg z (a - (r : ℕ)) r w := by
    intro w; simp [Φ, LinearMap.sum_apply]
  rw [← hΦ]
  have h1 : ∀ i : Fin m, Φ (Pi.single i.succ 1) = 0 := by
    intro i
    rw [hΦ, ← hc (a, i), grad_eq _ _ hz, Fintype.sum_sum_type]
    have h2 : ∀ B (r : Fin (m+1)), cf z B r (Pi.single i.succ 1) = (Matrix.of fun r => vec z (col N m B r))⁻¹ i.succ r := by
      intro B r; rw [cf_apply]; simp
    congr 1
    · simp only [dual, kin, mul_sum]
      rw [sum_comm]; apply sum_congr rfl; intro r _
      rw [sum_eq_single (a - ((r : ℕ) : ZMod N))]
      · rw [ff, h2]; simp [col]
      · intro b _ hb
        rw [ite_eq_right, mul_zero]
        simp only [col, Option.some.injEq]; intro h; exact hb (by rw [← h]; ring)
      · simp
    · simp only [dual, kin, mul_sum]
      rw [sum_comm, Fin.sum_univ_castSucc, sum_eq_zero (s := (univ : Finset (ZMod N))), add_zero]
      · apply sum_congr rfl; intro r _
        rw [sum_eq_single (a - ((r : ℕ) : ZMod N))]
        · rw [gg, h2]; simp [col]
        · intro b _ hb
          rw [ite_eq_right, mul_zero]
          simp only [col, Fin.val_castSucc, r.2, ite_true, Option.some.injEq]; intro h; exact hb (by rw [← h]; ring)
        · simp
      · intro b _; simp [col]
  have h3 : Φ (vec z (some a)) = 0 := by
    rw [hΦ]
    have e1 : ∀ r : Fin (m+1), ff z (a - ((r : ℕ) : ZMod N)) r (vec z (some a)) = 1 := by
      intro r; have := ff_self hz (a - ((r : ℕ) : ZMod N)) r r
      rwa [sub_add_cancel, ite_eq_left rfl] at this
    have e2 : ∀ r : Fin m, gg z (a - ((r : ℕ) : ZMod N)) r (vec z (some a)) = 1 := by
      intro r; have := gg_self hz (a - ((r : ℕ) : ZMod N)) r r
      rwa [sub_add_cancel, ite_eq_left rfl] at this
    simp only [e1, e2, mul_one, sum_sub_distrib]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun r : Fin (m+1) => x (a - (r : ℕ) + (m : ZMod N)))]
    have e3 : ∀ r : Fin m, a - ((r.succ : ℕ) : ZMod N) = a - ((r : ℕ) : ZMod N) - 1 := by
      intro r; rw [Fin.val_succ]; push_cast; ring
    simp only [e3, Fin.val_castSucc, Fin.val_last]; simp; ring
  have h4 : w = w 0 • vec z (some a) + ∑ i : Fin m, (w i.succ - w 0 * z a i) • (Pi.single i.succ 1 : Fin (m+1) → F) := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [vec, Finset.sum_apply, Pi.single_apply, (Fin.succ_ne_zero _).symm]
    · simp [vec, Finset.sum_apply, Pi.single_apply]
  rw [h4, map_add, map_smul, h3, map_sum, sum_eq_zero]
  · simp
  · intro i _; rw [map_smul, h1, smul_zero]

/-- the operator `T_i` of the proof -/
def Tt (x : ZMod N → F) (z : ZMod N → Fin m → F) (c : F) (i : ZMod N) (w : Fin (m+1) → F) : F :=
  (x i - c) * HH z (i+1) w - (x (i + (m : ZMod N)) - c) * HH z i w

lemma recT (c : F) (a : ZMod N) (w) : ∑ r : Fin (m+1), ph z (a - (r : ℕ)) r * Tt x z c (a - (r : ℕ)) w = 0 := by
  rw [← crit hz hc a w]
  have e1 : ∑ r : Fin (m+1), (x (a - (r : ℕ)) - c) * ff z (a - (r : ℕ)) r w
      = ∑ r : Fin (m+1), (x (a - (r : ℕ)) - c) * (ph z (a - (r : ℕ)) r * HH z (a - (r:ℕ) + 1) w)
        + ∑ r : Fin m, (x (a - (r : ℕ) - 1) - c) * gg z (a - (r : ℕ)) r w := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun r : Fin (m+1) => (x (a - (r : ℕ)) - c) * (ph z (a - (r : ℕ)) r * HH z (a - (r:ℕ) + 1) w)),
      add_assoc, ← sum_add_distrib, relB' hz]
    congr 1; apply sum_congr rfl; intro r _
    have e3 : a - ((r.succ : ℕ) : ZMod N) = a - ((r : ℕ) : ZMod N) - 1 := by
      rw [Fin.val_succ]; push_cast; ring
    rw [e3, relB hz, sub_add_cancel]; ring
  have e2 : ∑ r : Fin (m+1), (x (a - (r : ℕ) + (m : ZMod N)) - c) * ff z (a - (r : ℕ)) r w
      = ∑ r : Fin (m+1), (x (a - (r : ℕ) + (m : ZMod N)) - c) * (ph z (a - (r : ℕ)) r * HH z (a - (r:ℕ)) w)
        + ∑ r : Fin m, (x (a - (r : ℕ) + (m : ZMod N)) - c) * gg z (a - (r : ℕ)) r w := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun r : Fin (m+1) => (x (a - (r : ℕ) + (m : ZMod N)) - c) * (ph z (a - (r : ℕ)) r * HH z (a - (r:ℕ)) w)),
      add_right_comm, ← sum_add_distrib, relA' hz]
    congr 1; apply sum_congr rfl; intro r _
    rw [Fin.val_castSucc, relA hz]; ring
  have e3 : ∑ r : Fin (m+1), (x (a - (r : ℕ)) - x (a - (r : ℕ) + (m : ZMod N))) * ff z (a - (r : ℕ)) r w
      = ∑ r : Fin (m+1), (x (a - (r : ℕ)) - c) * ff z (a - (r : ℕ)) r w
        - ∑ r : Fin (m+1), (x (a - (r : ℕ) + (m : ZMod N)) - c) * ff z (a - (r : ℕ)) r w := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ => by ring
  have e4 : ∑ r : Fin m, (x (a - (r : ℕ) + (m : ZMod N)) - x (a - (r : ℕ) - 1)) * gg z (a - (r : ℕ)) r w
      = ∑ r : Fin m, (x (a - (r : ℕ) + (m : ZMod N)) - c) * gg z (a - (r : ℕ)) r w
        - ∑ r : Fin m, (x (a - (r : ℕ) - 1) - c) * gg z (a - (r : ℕ)) r w := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ => by ring
  have e5 : ∑ r : Fin (m+1), ph z (a - (r : ℕ)) r * Tt x z c (a - (r : ℕ)) w
      = ∑ r : Fin (m+1), (x (a - (r : ℕ)) - c) * (ph z (a - (r : ℕ)) r * HH z (a - (r:ℕ) + 1) w)
        - ∑ r : Fin (m+1), (x (a - (r : ℕ) + (m : ZMod N)) - c) * (ph z (a - (r : ℕ)) r * HH z (a - (r:ℕ)) w) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ => by rw [Tt]; ring
  rw [e3, e4, e5, e1, e2]; ring

/-- a common zero of all the `T_i` -/
lemma exT (c : F) : ∃ w : Fin (m+1) → F, w ≠ 0 ∧ ∀ i, Tt x z c i w = 0 := by
  let Ψ : (Fin (m+1) → F) →ₗ[F] (Fin m → F) := LinearMap.pi fun q =>
    (x ((q : ℕ) : ZMod N) - c) • HH z (((q : ℕ) : ZMod N)+1) - (x (((q : ℕ) : ZMod N) + (m : ZMod N)) - c) • HH z ((q : ℕ) : ZMod N)
  have h : LinearMap.ker Ψ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h
  refine ⟨w, hw0, ?_⟩
  have h1 : ∀ q : ℕ, Tt x z c (q : ZMod N) w = 0 := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      by_cases hq : q < m
      · have := congrFun (LinearMap.mem_ker.1 hw) ⟨q, hq⟩
        simpa [Ψ, Tt] using this
      · have h2 := recT hz hc c (q : ZMod N) w
        rw [Fin.sum_univ_succ, sum_eq_zero, add_zero] at h2
        · simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at h2
          exact (mul_eq_zero.1 h2).resolve_left (left_ne_zero_of_mul_eq_one (ph_zero hz _))
        · intro r _
          have e : (q : ZMod N) - ((r.succ : ℕ) : ZMod N) = ((q - (r + 1) : ℕ) : ZMod N) := by
            rw [Nat.cast_sub (by omega), Fin.val_succ]
          rw [e, ih _ (by omega), mul_zero]
  intro i
  have := h1 i.val
  rwa [ZMod.natCast_zmod_val] at this
end U
end
end MinKin
end Part8

section Part9
open Finset Polynomial Matrix
open scoped Kronecker
namespace MinKin
noncomputable section
variable {F : Type*} [Field F] {N : ℕ} [NeZero N] {m : ℕ}

section U2
variable {z : ZMod N → Fin m → F} (hz : ∀ B, minor z (col N m B) ≠ 0)
  {x : ZMod N → F} (hc : ∀ a, grad x z a = 0) (hx : Function.Injective x)

lemma x_ne {x : ZMod N → F} (hx : Function.Injective x) (i : ZMod N) (s : ℕ) (h0 : 0 < s) (hs : s < N) :
    x (i + (s : ZMod N)) - x i ≠ 0 := by
  intro h
  have h1 : pt i s = pt i 0 := by rw [pt_zero]; exact hx (sub_eq_zero.1 h)
  have := pt_inj hs (by omega) h1; omega

include hz hc hx in
/-- the ratio of consecutive hyperplanes at a point -/
lemma ratio (hm : 1 ≤ m) (hn : m + 2 ≤ N) (b i : ZMod N) :
    (x i - x b) * HH z (i+1) (vec z (some b)) = (x (i + (m : ZMod N)) - x b) * HH z i (vec z (some b)) := by
  obtain ⟨w, hw0, hw⟩ := exT hz hc (x b)
  have h0 : ∀ q : ℕ, q < m → HH z (b - (q : ZMod N)) w = 0 := by
    intro q
    induction q with
    | zero =>
      intro _
      have h := hw b
      rw [Tt, sub_self, zero_mul, zero_sub, neg_eq_zero] at h
      simpa using (mul_eq_zero.1 h).resolve_left (x_ne hx b m (by omega) (by omega))
    | succ q ih =>
      intro hq
      have h := hw (b - ((q + 1 : ℕ) : ZMod N))
      have e1 : b - ((q + 1 : ℕ) : ZMod N) + 1 = b - (q : ZMod N) := by push_cast; ring
      have e2 : b - ((q + 1 : ℕ) : ZMod N) + (m : ZMod N) = b + ((m - (q+1) : ℕ) : ZMod N) := by
        rw [Nat.cast_sub (by omega)]; ring
      rw [Tt, e1, ih (by omega), mul_zero, zero_sub, neg_eq_zero, e2] at h
      exact (mul_eq_zero.1 h).resolve_left (x_ne hx b _ (by omega) (by omega))
  have h1 : ∀ q : ℕ, q < m → ∃ c : ℕ → F, w = ∑ r ∈ range (m - q), c r • vec z (some (b + (r : ZMod N))) := by
    intro q
    induction q with
    | zero =>
      intro _
      have h := exp2 hz b w
      have h' := h0 0 (by omega)
      rw [Nat.cast_zero, sub_zero] at h'
      rw [h', zero_smul, add_zero] at h
      refine ⟨fun r => if hr : r < m then gg z b ⟨r, hr⟩ w else 0, ?_⟩
      rw [Nat.sub_zero, ← Fin.sum_univ_eq_sum_range (fun r => (if hr : r < m then gg z b ⟨r, hr⟩ w else 0) • vec z (some (b + (r : ZMod N)))) m]
      conv_lhs => rw [h]
      apply sum_congr rfl; intro r _; simp
    | succ q ih =>
      intro hq
      obtain ⟨c, hc'⟩ := ih (by omega)
      refine ⟨c, ?_⟩
      have h2 := h0 (q+1) hq
      rw [hc', show m - q = (m - (q+1)) + 1 by omega, sum_range_succ, map_add, map_sum, map_smul, sum_eq_zero, zero_add] at h2
      · have e : b + ((m - (q+1) : ℕ) : ZMod N) = b - ((q + 1 : ℕ) : ZMod N) + (m : ZMod N) := by
          rw [Nat.cast_sub (by omega)]; ring
        rw [e] at h2
        have h3 : c (m - (q+1)) = 0 := by
          rw [smul_eq_mul] at h2
          exact (mul_eq_zero.1 h2).resolve_right (right_ne_zero_of_mul_eq_one (ph_last hz _))
        conv_lhs => rw [hc', show m - q = (m - (q+1)) + 1 by omega, sum_range_succ, h3, zero_smul, add_zero]
      · intro r hr
        have hr := mem_range.1 hr
        have e : b + (r : ZMod N) = b - ((q + 1 : ℕ) : ZMod N) + ((q + 1 + r : ℕ) : ZMod N) := by push_cast; ring
        have := HH_self hz (b - ((q + 1 : ℕ) : ZMod N)) ⟨q + 1 + r, by omega⟩
        simp only at this
        rw [map_smul, e, this, smul_zero]
  obtain ⟨c, hc'⟩ := h1 (m-1) (by omega)
  rw [show m - (m-1) = 1 by omega, sum_range_one, Nat.cast_zero, add_zero] at hc'
  have hc0 : c 0 ≠ 0 := by rintro h; apply hw0; rw [hc', h, zero_smul]
  have h := hw i
  rw [Tt, hc', map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  apply mul_left_cancel₀ hc0
  linear_combination h

lemma om_rec (x : ZMod N → F) (i : ZMod N) (y : F) :
    (y - x i) * (om x m (i+1)).eval y = (y - x (i + (m : ZMod N))) * (om x m i).eval y := by
  have h1 := Fin.prod_univ_succ (fun r : Fin (m+1) => y - x (pt i r))
  have h2 := Fin.prod_univ_castSucc (fun r : Fin (m+1) => y - x (pt i r))
  simp only [om, eval_prod, eval_sub, eval_X, eval_C]
  simp only [Fin.val_zero, pt_zero, Fin.val_succ, pt_succ, Fin.val_castSucc, Fin.val_last] at h1 h2
  rw [← h1, h2, mul_comm]; rfl

include hz hc hx in
lemma exmu (hm : 1 ≤ m) (hn : m + 2 ≤ N) (b : ZMod N) :
    ∃ μ : F, ∀ i, HH z i (vec z (some b)) = μ * (om x m i).eval (x b) := by
  have he : (om x m (b+1)).eval (x b) ≠ 0 := by
    have := EE_ne (m := m) hx (by omega)
    rw [EE, prod_ne_zero_iff] at this
    have := this (b+1) (mem_univ _)
    rwa [ee, add_sub_cancel_right] at this
  refine ⟨HH z (b+1) (vec z (some b)) / (om x m (b+1)).eval (x b), ?_⟩
  set μ := HH z (b+1) (vec z (some b)) / (om x m (b+1)).eval (x b) with hμ
  have h : ∀ q : ℕ, q < N → HH z (b + 1 + (q : ZMod N)) (vec z (some b)) = μ * (om x m (b + 1 + (q : ZMod N))).eval (x b) := by
    intro q
    induction q with
    | zero => intro _; rw [Nat.cast_zero, add_zero, hμ, div_mul_cancel₀ _ he]
    | succ q ih =>
      intro hq
      have h1 := ratio hz hc hx hm hn b (b + 1 + (q : ZMod N))
      have h2 := om_rec (m := m) x (b + 1 + (q : ZMod N)) (x b)
      have h3 := x_ne hx b (q+1) (by omega) hq
      have e : b + 1 + ((q + 1 : ℕ) : ZMod N) = b + 1 + (q : ZMod N) + 1 := by push_cast; ring
      have e' : b + ((q + 1 : ℕ) : ZMod N) = b + 1 + (q : ZMod N) := by push_cast; ring
      rw [e'] at h3
      rw [ih (by omega)] at h1
      rw [e]; apply mul_left_cancel₀ h3
      rw [h1]; linear_combination μ * h2
  intro i
  have := h (i - (b+1)).val (ZMod.val_lt _)
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- pairing with the coefficients of `om` -/
def OF (x : ZMod N → F) (i : ZMod N) (w : Fin (m+1) → F) : F := ∑ j : Fin (m+1), (om x m i).coeff j * w j

lemma OF_ver (i b : ZMod N) : OF x i (vec (ver m x) (some b)) = (om x m i).eval (x b) := by
  rw [OF, ← sum_coeff_eval (m := m+1)]
  · apply sum_congr rfl; intro j _; rw [vec_ver]
  · intro n hn; exact coeff_eq_zero_of_natDegree_lt (by rw [om_deg]; omega)

lemma OF_none (i : ZMod N) : OF (m := m) x i (vec (ver m x) none) = 1 := by
  rw [OF, sum_eq_single (Fin.last m)]
  · have := (om_monic (x := x) m i).coeff_natDegree
    rw [om_deg] at this; simp [vec, this]
  · intro b _ hb; simp [vec, Pi.single_eq_of_ne hb]
  · simp

include hx in
lemma OF_inj (hn : m + 2 ≤ N) (u v : Fin (m+1) → F) (h : ∀ i, OF x i u = OF x i v) : u = v := by
  rw [← sub_eq_zero]
  have h1 := OU_ne (m := m) hx hn
  rw [← det_transpose] at h1
  apply Matrix.eq_zero_of_mulVec_eq_zero h1
  rw [transpose_mul, transpose_transpose, ← mulVec_mulVec]
  have h2 : OO m x *ᵥ (u - v) = 0 := by
    ext i
    have := h i
    simp only [OF] at this
    simp only [mulVec, dotProduct, OO, Pi.sub_apply, mul_sub, sum_sub_distrib, this, sub_self, Pi.zero_apply]
  rw [h2, mulVec_zero]

include hz hc hx in
/-- the solution of the scattering equations is unique -/
theorem unique_sol (hm : 1 ≤ m) (hn : m + 2 ≤ N)
    (hg : ∀ r : Fin (m+1), z ((r : ℕ) : ZMod N) = ver m x ((r : ℕ) : ZMod N)) : z = ver m x := by
  choose μ hμ using exmu hz hc hx hm hn
  have hgv : ∀ r : Fin (m+1), vec z (some ((r : ℕ) : ZMod N)) = vec (ver m x) (some ((r : ℕ) : ZMod N)) := by
    intro r; simp only [vec, hg r]
  have hexp : ∀ w, w = ∑ r : Fin (m+1), ff z 0 r w • vec z (some ((r : ℕ) : ZMod N)) := by
    intro w; have := cf_exp hz (Sum.inl 0) w; simpa [col, ff] using this
  let G : (Fin (m+1) → F) → (Fin (m+1) → F) := fun w => ∑ r : Fin (m+1), (ff z 0 r w * μ ((r : ℕ) : ZMod N)) • vec z (some ((r : ℕ) : ZMod N))
  have hOF : ∀ i w, HH z i w = OF x i (G w) := by
    intro i w
    conv_lhs => rw [hexp w]
    rw [map_sum]
    have : OF x i (G w) = ∑ r : Fin (m+1), (ff z 0 r w * μ ((r : ℕ) : ZMod N)) * OF x i (vec z (some ((r : ℕ) : ZMod N))) := by
      simp only [OF, G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]; apply sum_congr rfl; intro r _; apply sum_congr rfl; intro j _; ring
    rw [this]; apply sum_congr rfl; intro r _
    rw [map_smul, hμ, hgv, OF_ver, smul_eq_mul]; ring
  have hGe : G (vec z none) = vec z none := by
    apply OF_inj hx hn; intro i
    rw [← hOF, HH_none hz]
    have : vec z none = vec (ver m x) none := rfl
    rw [this, OF_none]
  have hself : ∀ r s : Fin (m+1), ff z 0 r (vec z (some ((s : ℕ) : ZMod N))) = if s = r then 1 else 0 := by
    intro r s; have := ff_self hz 0 r s; rwa [zero_add] at this
  have hph : ∀ r, ff z 0 r (vec z none) ≠ 0 := by
    intro r
    have hM : (Matrix.of fun r => vec z (col N m (Sum.inl 0) r)) = (Matrix.of fun r => vec (ver m x) (col N m (Sum.inl 0) r)) := by
      ext r j; simp only [Matrix.of_apply, col, zero_add]; rw [hgv]
    rw [ff, cf_apply, hM, inv_eq_right_inv (inv_inl hx (by omega) 0)]
    have : (vec z none ᵥ* (Matrix.of fun (c r : Fin (m+1)) => (bas x (m+1) 0 r).coeff c)) r = (bas x (m+1) 0 r).coeff m := by
      simp [vec]
    rw [this]
    have hd : (bas x (m+1) 0 r).natDegree = m := by
      apply natDegree_eq_of_degree_eq_some
      rw [bas, Lagrange.degree_basis ((nodes_inj hx (by omega) 0).injOn) (mem_univ r)]; simp
    have hne : bas x (m+1) 0 r ≠ 0 := by
      intro h0
      have := eval_bas hx (n := m+1) (by omega) 0 r r
      rw [h0] at this; simp at this
    have := leadingCoeff_ne_zero.2 hne
    rwa [leadingCoeff, hd] at this
  have hμ1 : ∀ r : Fin (m+1), μ ((r : ℕ) : ZMod N) = 1 := by
    intro r
    have h := congrArg (ff z 0 r) hGe
    simp only [G, map_sum, map_smul, hself, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
    apply mul_left_cancel₀ (hph r); rw [h, mul_one]
  have hG : ∀ w, G w = w := by
    intro w
    simp only [G, hμ1, mul_one]; exact (hexp w).symm
  funext b
  have hb : vec z (some b) = μ b • vec (ver m x) (some b) := by
    apply OF_inj hx hn; intro i
    have h1 := hμ b i
    rw [hOF, hG] at h1
    rw [h1, ← OF_ver (m := m) (x := x) i b]
    simp only [OF, Pi.smul_apply, smul_eq_mul, mul_sum]; apply sum_congr rfl; intro j _; ring
  have h0 : μ b = 1 := by
    have := congrFun hb 0
    simp only [vec, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, mul_one] at this; exact this.symm
  rw [h0, one_smul] at hb
  funext i
  have := congrFun hb i.succ
  simpa [vec] using this
end U2

/-- the Veronese configuration solves the scattering equations -/
theorem ver_crit {x : ZMod N → F} (hx : Function.Injective x) (hn : m + 1 ≤ N) (a) : grad x (ver m x) a = 0 := by
  obtain ⟨a, i⟩ := a
  rw [grad_eq _ _ (ver_ne hx hn), Fintype.sum_sum_type]
  simp only [dual_inl hx hn, dual_inr hx hn, kin, Fin.val_succ]
  have h : ∑ w, C (x w - x (pt w m)) * lag x (m+1) w a + ∑ w, C (x (pt w m) - x (w-1)) * lag x m w a = 0 := by
    have h1 : ∀ w, C (x w - x (pt w m)) * lag x (m+1) w a + C (x (pt w m) - x (w-1)) * lag x m w a
        = (X - C (x (w-1))) * lag x m w a - (X - C (x ((w+1)-1))) * lag x m (w+1) a := by
      intro w; rw [lag_split hx hn, add_sub_cancel_right]; simp only [C_sub]; ring
    rw [← sum_add_distrib, sum_congr rfl fun w _ => h1 w, sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun w => (X - C (x (w-1))) * lag x m w a)).symm
  have h2 := congrArg (fun P => P.coeff ((i : ℕ) + 1)) h
  simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_zero] at h2
  exact h2
end
end MinKin
end Part9

section Part10
open Finset Polynomial Matrix
open scoped Kronecker
namespace MinKin
noncomputable section
variable {F : Type*} [Field F] {N : ℕ} [NeZero N] {m : ℕ}

/-! ### The amplitude -/

/-- the labels `1, …, n` of the paper in cyclic order: position `t` is the point `t` for `t < N = n-1`,
and position `N` is the last point `n`; positions are read modulo `n` -/
def lab (N t : ℕ) : Option (ZMod N) := if t % (N+1) < N then some ((t % (N+1) : ℕ) : ZMod N) else none

/-- the generalized Parke–Taylor factor `PT(1,2,…,n)` -/
def PT (z : ZMod N → Fin m → F) : F := (∏ t ∈ range (N+1), minor z (fun r => lab N (t + r)))⁻¹

/-- the `k+1` labels `α_1, …, α_k, n` -/
def lst (α : Fin (m+1) → ZMod N) (j : Fin (m+2)) : Option (ZMod N) :=
  if h : (j : ℕ) < m + 1 then some (α ⟨j, h⟩) else none

/-- the product of the `k+1` minors of the labels `α_1, …, α_k, n` with one label left out -/
def VA (z : ZMod N → Fin m → F) (α : Fin (m+1) → ZMod N) : F :=
  ∏ i : Fin (m+2), minor z (fun r => lst α (i.succAbove r))

/-- the reduced determinant `det' Φ`, with the rows and columns of the labels `α_1, …, α_k, n` deleted -/
def detRed (x : ZMod N → F) (z : ZMod N → Fin m → F) (α : Fin (m+1) → ZMod N) : F :=
  ((hess x z).submatrix
    (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))
    (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))).det / (VA z α * VA z α)

/-- the solutions of the scattering equations, in the gauge (4.2) of the paper: the first `k` points
and the last point are fixed -/
def Sol (m : ℕ) (x : ZMod N → F) : Set (ZMod N → Fin m → F) :=
  {z | (∀ r : Fin (m+1), z ((r : ℕ) : ZMod N) = ver m x ((r : ℕ) : ZMod N)) ∧
    (∀ B, minor z (col N m B) ≠ 0) ∧ ∀ a, grad x z a = 0}

/-- the generalized biadjoint amplitude `m_n^{(k)}(I,I)`: the sum over the solutions of `PT² / det' Φ` -/
def amp (m : ℕ) (x : ZMod N → F) (α : Fin (m+1) → ZMod N) : F := ∑ᶠ z ∈ Sol m x, PT z ^ 2 / detRed x z α

/-- `R_n^{(k)}`, equation (2.5) of the paper -/
def Rn (m : ℕ) (x : ZMod N → F) : F :=
  (∏ t ∈ range m, minor (ver m x) (fun r => some ((N - m + t + r : ℕ) : ZMod N)))
    / ∏ t ∈ range (m+1), minor (ver m x) (fun r => lab N (N - m + t + r))

/-- the circulant product `C_{n-1}^{(l)} = ∏ (x_i - x_{i+l})`, each factor with the smaller label first -/
def Cc (x : ZMod N → F) (l : ℕ) : F :=
  ∏ i ∈ range N, (x ((min i ((i + l) % N) : ℕ) : ZMod N) - x ((max i ((i + l) % N) : ℕ) : ZMod N))

/-! ### Evaluation -/

lemma det_vdm_last (v : Fin (m+1) → F) : (vandermonde v).det
    = (vandermonde (fun r : Fin m => v r.castSucc)).det * ∏ r : Fin m, (v (Fin.last m) - v r.castSucc) := by
  have h : ∀ (n : ℕ) (v : Fin n → F), (vandermonde v).det = ∏ j : Fin n, ∏ i : Fin n, if i < j then v j - v i else 1 := by
    intro n v
    rw [det_vandermonde, prod_comm]
    apply prod_congr rfl; intro i _
    rw [← prod_filter]; apply prod_congr _ (fun _ _ => rfl); ext j; simp
  rw [h, h, Fin.prod_univ_castSucc]
  congr 1
  · apply prod_congr rfl; intro j _
    rw [Fin.prod_univ_castSucc]; simp [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last j).le]
  · rw [Fin.prod_univ_castSucc]; simp [Fin.castSucc_lt_last]

/-- cyclic products -/
def kk (x : ZMod N → F) (l : ℕ) : F := ∏ i : ZMod N, (x i - x (i + (l : ZMod N)))

lemma EE_kk (x : ZMod N → F) : EE m x = ∏ l ∈ range m, kk x (l+1) := by
  rw [EE_eq, ← Fin.prod_univ_eq_prod_range (fun l => kk x (l+1)) m]; rfl

lemma VW_succ (x : ZMod N → F) (n : ℕ) : VW (n+1) x = VW n x * ((-1) ^ (N * n) * EE n x) := by
  simp only [VW]
  rw [prod_congr rfl fun i _ => det_vdm_last (fun r : Fin (n+1) => x (pt i r)), prod_mul_distrib]
  congr 1
  rw [prod_comm, EE_eq, pow_mul, ← Fin.prod_const n ((-1 : F) ^ N), ← prod_mul_distrib, ← Equiv.prod_comp Fin.revPerm]
  apply prod_congr rfl; intro j _
  have h1 : ((-1 : F) ^ N) = ∏ p : ZMod N, (-1 : F) := by simp [ZMod.card]
  rw [h1, ← prod_mul_distrib, ← Equiv.prod_comp (Equiv.subRight (((Fin.revPerm j : Fin n) : ℕ) : ZMod N))]
  apply prod_congr rfl; intro p _
  have h2 : p - (((Fin.revPerm j : Fin n) : ℕ) : ZMod N) + (n : ZMod N) = p + ((j + 1 : ℕ) : ZMod N) := by
    have : (n : ZMod N) = (((Fin.revPerm j : Fin n) : ℕ) + (j + 1 : ℕ) : ℕ) := by
      congr 1; rw [Fin.revPerm_apply, Fin.val_rev]; omega
    rw [this]; push_cast; ring
  simp only [Equiv.subRight_apply, pt, Fin.val_castSucc, Fin.val_last]
  rw [h2, sub_add_cancel]; ring

lemma sq_neg_one (n : ℕ) : ((-1 : F) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp

lemma VW_sq_succ (x : ZMod N → F) (n : ℕ) : VW (n+1) x ^ 2 = VW n x ^ 2 * EE n x ^ 2 := by
  rw [VW_succ, mul_pow, mul_pow, sq_neg_one, one_mul]

lemma VW_sq (x : ZMod N → F) (n : ℕ) : VW n x ^ 2 = ∏ l ∈ range n, kk x (l+1) ^ (2 * (n - 1 - l)) := by
  induction n with
  | zero => simp [VW]
  | succ n ih =>
    rw [VW_sq_succ, ih, EE_kk, prod_range_succ, ← prod_pow, ← prod_mul_distrib]
    simp only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, pow_zero, mul_one]
    apply prod_congr rfl; intro l hl
    have := mem_range.1 hl
    rw [← pow_add]; congr 1; omega

lemma prodZ (f : ZMod N → F) : ∏ i, f i = ∏ t ∈ range N, f (t : ZMod N) := by
  symm
  refine prod_bij (fun (t : ℕ) (_ : t ∈ range N) => (t : ZMod N)) ?_ ?_ ?_ ?_
  · intro t _; exact mem_univ _
  · intro a ha b hb h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 ha), Nat.mod_eq_of_lt (mem_range.1 hb)] at this
  · intro i _; exact ⟨i.val, mem_range.2 (ZMod.val_lt i), ZMod.natCast_zmod_val i⟩
  · intro _ _; rfl

lemma kk_Cc (x : ZMod N → F) (l : ℕ) (hl : l < N) : kk x l = (-1) ^ l * Cc x l := by
  rw [kk, prodZ, Cc]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + l := ⟨N - l, by omega⟩
  rw [prod_range_add, prod_range_add, mul_left_comm]
  congr 1
  · apply prod_congr rfl; intro i hi
    have hi := mem_range.1 hi
    rw [Nat.mod_eq_of_lt (by omega), min_eq_left (by omega), max_eq_right (by omega)]; push_cast; rfl
  · have hp : ((-1 : F) ^ l) = ∏ _i ∈ range l, (-1 : F) := by rw [prod_const, card_range]
    rw [hp, ← prod_mul_distrib]
    apply prod_congr rfl; intro i hi
    have hi := mem_range.1 hi
    have h1 : (M + i + l) % (M + l) = i := by
      rw [show M + i + l = i + (M + l) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (((M + i : ℕ) : ZMod (M + l)) + (l : ZMod (M+l))) = (i : ZMod (M + l)) := by
      have : ((M + i : ℕ) : ZMod (M + l)) + (l : ZMod (M+l)) = ((i + (M + l) : ℕ) : ZMod (M + l)) := by push_cast; ring
      rw [this, Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [h1, h2, min_eq_right (by omega), max_eq_left (by omega)]; ring

variable {x : ZMod N → F} (hx : Function.Injective x)

lemma minor_some (c : Fin (m+1) → ZMod N) : minor (ver m x) (fun r => some (c r)) = (vandermonde fun r => x (c r)).det := by
  rw [minor]; congr 1; ext r j; exact vec_ver _ _

/-- a minor containing the last point -/
lemma minor_none (c : Fin m → ZMod N) :
    minor (ver m x) (fun r => if h : (r : ℕ) < m then some (c ⟨r, h⟩) else none) = (vandermonde fun r => x (c r)).det := by
  rw [minor, det_succ_row _ (Fin.last m), sum_eq_single (Fin.last m)]
  · have : ((Matrix.of fun r : Fin (m+1) => vec (ver m x) (if h : (r : ℕ) < m then some (c ⟨r, h⟩) else none)).submatrix
        (Fin.last m).succAbove (Fin.last m).succAbove) = vandermonde fun r => x (c r) := by
      ext r j
      simp only [submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc, r.2, dite_true, Fin.eta]
      rw [vec_ver]; simp
    rw [this]; simp [vec, ← two_mul]
  · intro b _ hb; simp [vec, Pi.single_eq_of_ne hb]
  · simp

lemma prod_skip (n : ℕ) (v : Fin (n+1) → F) :
    ∏ i : Fin (n+1), (vandermonde fun r : Fin n => v (i.succAbove r)).det = (vandermonde v).det ^ (n - 1) := by
  have h : ∀ (n : ℕ) (v : Fin n → F), (vandermonde v).det = ∏ i : Fin n, ∏ j : Fin n, if i < j then v j - v i else 1 := by
    intro n v
    rw [det_vandermonde]
    apply prod_congr rfl; intro i _
    rw [← prod_filter]; apply prod_congr _ (fun _ _ => rfl); ext j; simp
  have h2 : ∀ i : Fin (n+1), (vandermonde fun r : Fin n => v (i.succAbove r)).det
      = ∏ a : Fin (n+1), ∏ b : Fin (n+1), if i ≠ a ∧ i ≠ b then (if a < b then v b - v a else 1) else 1 := by
    intro i
    rw [h, Fin.prod_univ_succAbove _ i]
    simp only [ne_eq, not_true_eq_false, false_and, ite_false, prod_const_one, one_mul]
    apply prod_congr rfl; intro a _
    rw [Fin.prod_univ_succAbove _ i]
    simp [(Fin.succAbove_ne i _).symm, Fin.succAbove_lt_succAbove_iff]
  rw [prod_congr rfl fun i _ => h2 i, h, prod_comm, ← prod_pow]
  apply prod_congr rfl; intro a _
  rw [prod_comm, ← prod_pow]
  apply prod_congr rfl; intro b _
  by_cases hab : a < b
  · simp only [hab, ite_true]
    rw [← prod_filter, prod_const]; congr 1
    have : (univ.filter fun i : Fin (n+1) => i ≠ a ∧ i ≠ b) = (univ.erase a).erase b := by
      ext i; simp [and_comm]
    rw [this, card_erase_of_mem (by simp [hab.ne']), card_erase_of_mem (mem_univ _)]; simp
  · simp [hab]

lemma VA_ver (hm : 1 ≤ m) (α : Fin (m+1) → ZMod N) : VA (ver m x) α = (vandermonde fun r => x (α r)).det ^ m := by
  rw [VA, Fin.prod_univ_castSucc]
  have h1 : (fun r => lst α ((Fin.last (m+1)).succAbove r)) = fun r => some (α r) := by
    funext r; have := r.2; simp [lst, Fin.succAbove_last]; omega
  have h2 : ∀ i : Fin (m+1), (fun r => lst α (i.castSucc.succAbove r))
      = fun r : Fin (m+1) => if h : (r : ℕ) < m then some (α (i.succAbove ⟨r, h⟩)) else none := by
    intro i; funext r
    by_cases h : (r : ℕ) < m
    · have : i.castSucc.succAbove r = (i.succAbove ⟨r, h⟩).castSucc := by
        exact Fin.castSucc_succAbove_castSucc (i := i) (j := ⟨r, h⟩)
      have h' := (i.succAbove ⟨r, h⟩).2
      rw [this]; simp [lst, h]; omega
    · have hr : r = Fin.last m := Fin.ext (by simp; omega)
      subst hr
      have : i.castSucc.succAbove (Fin.last m) = Fin.last (m+1) := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; rfl
      rw [this]; simp [lst]
  rw [h1, minor_some]
  have h3 : ∀ i : Fin (m+1), minor (ver m x) (fun r => lst α (i.castSucc.succAbove r))
      = (vandermonde fun r : Fin m => x (α (i.succAbove r))).det := by
    intro i; rw [h2 i]; exact minor_none (fun r => α (i.succAbove r))
  rw [prod_congr rfl fun i _ => h3 i, prod_skip m (fun r => x (α r)), ← pow_succ, Nat.sub_add_cancel hm]

include hx in
lemma VW_ne (hn : m ≤ N) : VW m x ≠ 0 := by
  rw [VW, prod_ne_zero_iff]; intro i _
  exact det_vandermonde_ne_zero_iff.2 (nodes_inj hx hn i)

/-- the sign: `m(N-m-1) + 1 + 2 + … + m` -/
lemma sgn_eq : (-1 : F) ^ (tt m + m) * ∏ l ∈ range m, (-1 : F) ^ (l+1) = 1 := by
  rw [prod_pow_eq_pow_sum, tt, Fin.sum_univ_eq_sum_range (fun j => j) m, sum_add_distrib]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  rw [← pow_add, ← two_mul, pow_mul]; simp

lemma sign_inv (n : ℕ) : ((-1 : F) ^ n)⁻¹ = (-1) ^ n := by
  apply inv_eq_of_mul_eq_one_left; rw [← mul_pow]; simp

include hx in
lemma detRed_aux (hm : 1 ≤ m) (hn : m + 2 ≤ N) (α : Fin (m+1) → ZMod N) (hα : Function.Injective α) :
    detRed x (ver m x) α * ((∏ l ∈ range m, Cc x (l+1)) * VW m x ^ 2) = (-1) ^ (m * (N - (m+1))) := by
  have h1 := det_hess hx hn α hα
  have hV : (vandermonde fun r => x (α r)).det ≠ 0 := V2_ne hx α hα
  have h2 : EE m x = (∏ l ∈ range m, (-1 : F) ^ (l+1)) * ∏ l ∈ range m, Cc x (l+1) := by
    rw [EE_kk, ← prod_mul_distrib]; apply prod_congr rfl; intro l hl
    exact kk_Cc x _ (by have := mem_range.1 hl; omega)
  have h3 := sgn_eq (F := F) (m := m)
  rw [detRed, VA_ver hm, ← pow_add, ← two_mul, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hV)]
  rw [h2] at h1
  set D := ((hess x (ver m x)).submatrix
    (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))
    (fun p : {b // ∀ r, α r ≠ b} × Fin m => ((p.1 : ZMod N), p.2))).det
  have h4 := congrArg (fun y => (-1 : F) ^ (tt m + m) * y) h1
  have h5 : (-1 : F) ^ (tt m + m) * (-1) ^ (tt m + m) = 1 := by rw [← mul_pow]; simp
  calc D * ((∏ l ∈ range m, Cc x (l+1)) * VW m x ^ 2)
      = ((-1 : F) ^ (tt m + m) * ∏ l ∈ range m, (-1 : F) ^ (l+1)) * (D * ((∏ l ∈ range m, Cc x (l+1)) * VW m x ^ 2)) := by
        rw [h3, one_mul]
    _ = (-1 : F) ^ (tt m + m) * (D * ((∏ l ∈ range m, (-1 : F) ^ (l+1)) * (∏ l ∈ range m, Cc x (l+1)) * VW m x ^ 2)) := by ring
    _ = ((-1 : F) ^ (tt m + m) * (-1) ^ (tt m + m)) * ((-1) ^ (m * (N - (m+1))) * (vandermonde fun r => x (α r)).det ^ (2 * m)) := by
        rw [h4]; ring
    _ = _ := by rw [h5, one_mul]

include hx in
lemma Cc_ne (hn : m + 2 ≤ N) (l : ℕ) (hl : l < m) : Cc x (l+1) ≠ 0 := by
  have h := EE_ne (m := m) hx (by omega)
  rw [EE_kk, prod_ne_zero_iff] at h
  have := h l (mem_range.2 hl)
  rw [kk_Cc x _ (by omega)] at this
  exact right_ne_zero_of_mul this

include hx in
/-- **The reduced determinant**, equation (5.1) of the paper, for every `k = m+1 ≥ 2` and `n = N+1 ≥ k+2`.
The sign `(-1)^{(k-1)(n-k-1)}` is that of the Hessian of `S` itself; it disappears for `-S`. -/
theorem reduced_determinant (hm : 1 ≤ m) (hn : m + 2 ≤ N) (α : Fin (m+1) → ZMod N) (hα : Function.Injective α) :
    detRed x (ver m x) α = (-1) ^ (m * (N - (m+1))) / ∏ l ∈ range m, Cc x (l+1) ^ (2 * (m+1) - 1 - 2 * (l+1)) := by
  have h1 := detRed_aux hx hm hn α hα
  have h2 : (∏ l ∈ range m, Cc x (l+1)) * VW m x ^ 2 = ∏ l ∈ range m, Cc x (l+1) ^ (2 * (m+1) - 1 - 2 * (l+1)) := by
    rw [VW_sq, ← prod_mul_distrib]; apply prod_congr rfl; intro l hl
    have hl := mem_range.1 hl
    rw [kk_Cc x _ (by omega), mul_pow, pow_mul ((-1 : F) ^ (l+1)), sq_neg_one, one_pow, one_mul, ← pow_succ']
    congr 1; omega
  rw [← h2, eq_div_iff, h1]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun l hl => Cc_ne hx hn l (mem_range.1 hl)) (pow_ne_zero _ (VW_ne hx (by omega)))

include hx in
/-- **Uniqueness**: the scattering equations have exactly one solution -/
theorem solutions (hm : 1 ≤ m) (hn : m + 2 ≤ N) : Sol m x = {ver m x} := by
  ext z; constructor
  · rintro ⟨hg, hz, hc⟩; exact unique_sol hz hc hx hm hn hg
  · rintro rfl; exact ⟨fun _ => rfl, ver_ne hx (by omega), ver_crit hx (by omega)⟩

include hx in
lemma PT_eq (hn : m + 2 ≤ N) : PT (ver m x) = Rn m x * (VW (m+1) x)⁻¹ := by
  have h1 : VW (m+1) x = (∏ t ∈ range (N - m), minor (ver m x) (fun r => some ((t + r : ℕ) : ZMod N)))
      * ∏ t ∈ range m, minor (ver m x) (fun r => some ((N - m + t + r : ℕ) : ZMod N)) := by
    have h : VW (m+1) x = ∏ t ∈ range (N - m + m), minor (ver m x) (fun r => some ((t + r : ℕ) : ZMod N)) := by
      rw [VW, prodZ, Nat.sub_add_cancel (by omega)]
      apply prod_congr rfl; intro t _
      rw [minor_some]; congr 2; funext r; rw [pt]; push_cast; rfl
    rw [h, prod_range_add]
  have h2 : ∏ t ∈ range (N+1), minor (ver m x) (fun r => lab N (t + r))
      = (∏ t ∈ range (N - m), minor (ver m x) (fun r => some ((t + r : ℕ) : ZMod N)))
      * ∏ t ∈ range (m+1), minor (ver m x) (fun r => lab N (N - m + t + r)) := by
    rw [show N + 1 = (N - m) + (m + 1) by omega, prod_range_add]; congr 1
    apply prod_congr rfl; intro t ht
    have ht := mem_range.1 ht
    congr 1; funext r
    rw [lab, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  have h3 := VW_ne (m := m+1) hx (by omega)
  rw [h1] at h3
  rw [PT, h2, h1, Rn]
  have h4 := left_ne_zero_of_mul h3
  have h5 := right_ne_zero_of_mul h3
  rw [mul_inv, mul_inv, div_eq_mul_inv]
  field_simp

include hx in
/-- **The amplitude**, equation (2.4) of the paper, for every `k = m+1 ≥ 2` and `n = N+1 ≥ k+2`:
`m_n^{(k)}(I,I) = (R_n^{(k)})² / ∏_{l=1}^{k-1} C_{n-1}^{(l)}`, up to the overall sign `(-1)^{(k-1)(n-k-1)}`. -/
theorem amplitude (hm : 1 ≤ m) (hn : m + 2 ≤ N) (α : Fin (m+1) → ZMod N) (hα : Function.Injective α) :
    amp m x α = (-1) ^ (m * (N - (m+1))) * (Rn m x ^ 2 / ∏ l ∈ range m, Cc x (l+1)) := by
  rw [amp, solutions hx hm hn, finsum_mem_singleton, PT_eq hx hn]
  have h1 := detRed_aux hx hm hn α hα
  have hC : (∏ l ∈ range m, Cc x (l+1)) ≠ 0 := prod_ne_zero_iff.2 fun l hl => Cc_ne hx hn l (mem_range.1 hl)
  have hW := VW_ne (m := m) hx (by omega)
  have hE := EE_ne (m := m) hx (by omega)
  have h2 : EE m x ^ 2 = (∏ l ∈ range m, Cc x (l+1)) ^ 2 := by
    rw [EE_kk, ← prod_pow, ← prod_pow]; apply prod_congr rfl; intro l hl
    rw [kk_Cc x _ (by have := mem_range.1 hl; omega), mul_pow, sq_neg_one, one_mul]
  have hD : detRed x (ver m x) α = (-1) ^ (m * (N - (m+1))) / ((∏ l ∈ range m, Cc x (l+1)) * VW m x ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hC (pow_ne_zero _ hW)), h1]
  rw [hD, mul_pow, inv_pow, VW_sq_succ, h2, div_div_eq_mul_div, div_eq_mul_inv, sign_inv]
  field_simp
end
end MinKin
end Part10

#print axioms MinKin.solutions
#print axioms MinKin.reduced_determinant
#print axioms MinKin.amplitude
