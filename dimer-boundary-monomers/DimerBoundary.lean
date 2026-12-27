/-
# Dimers on a square with two empty boundary sites

AI-assisted proof (Claude)

N. Allegra, "Exact solution of the 2d dimer model: Corner free energy, correlation functions and combinatorics",
Nucl. Phys. B (2015), arXiv:1410.4131, Section 5.2, conjecture (92).

The number of dimer coverings of the `2n × 2n` square is `2 ^ n * g ^ 2`. The conjecture says that with two
boundary sites left empty the number of coverings is still a multiple of `g` (up to a factor 1/2 in the quotient by
`2 ^ n`). `Dimer.main` proves it, in the form `2 ^ (n-1) * g ∣ Q`.

`Dimer.main` assumes nothing. The algebra (`K_inv`: `2 g K⁻¹` is an integer matrix, `K_det`:
`|det K| = (2 ^ n g ^ 2) ^ 2`) is in namespace `Dimer`. Kasteleyn's theorem for the square with any set of empty
boundary sites (`KS.kasteleyn`) is proved in namespace `KS`:
* `KS.det_sq`: for a symmetric ±1 matrix with a two-coloring, if every perfect matching gives the same signed term
  in the determinant, then `|det| = (number of matchings) ^ 2`;
* `KS.inv_eq`: the inversion count of a matching differs from its crossing count by quantities fixed by the coloring;
* `KS.Xs_grid`, `KS.Vz_eq`: on the square, only vertical dimers less than a row apart cross, and the column sum of
  the vertical dimers equals the crossing count plus a term from the empty sites (mod 2), by counting row by row;
* `KS.oZ_eq`, `KS.Rz_eq`: the remaining terms depend only on the empty sites, when these are on the boundary.
`Dimer.main_of_kasteleyn` is the earlier version, with Kasteleyn's theorem as a hypothesis.
-/
import Mathlib
open Polynomial Matrix

namespace Dimer

/-- Resultants of polynomials in `X ^ 2`. -/
theorem res_expand (f h : ℂ[X]) (k : ℕ) (hf : f.Monic) (hh : h.natDegree ≤ k) :
    (expand ℂ 2 f).resultant (expand ℂ 2 h) (2 * f.natDegree) (2 * k) =
      f.resultant h f.natDegree k ^ 2 := by
  have hs : f.Splits := IsAlgClosed.splits f
  have hd : (expand ℂ 2 h).natDegree ≤ 2 * k := by rw [natDegree_expand]; omega
  have key : ∀ s : Multiset ℂ,
      (expand ℂ 2 ((s.map fun z => X - C z).prod)).resultant (expand ℂ 2 h) (2 * s.card) (2 * k) =
        ((s.map fun z => X - C z).prod).resultant h s.card k ^ 2 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp [resultant_zero_left_deg]
    | cons z s ih =>
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
      have hm : ((s.map fun z => X - C z).prod).Monic := monic_multiset_prod_of_monic _ _ fun z _ => monic_X_sub_C z
      have hdeg : ((s.map fun z => X - C z).prod).natDegree = s.card := by
        rw [natDegree_multiset_prod_X_sub_C_eq_card]
      have e1 : expand ℂ 2 (X - C z) = (X - C r) * (X - C (-r)) := by
        simp only [map_sub, expand_X, expand_C, ← hr, map_neg, map_pow]; ring
      have d1 : ((X - C r) * (X - C (-r)) : ℂ[X]).natDegree = 2 := by
        rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)]; simp
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, e1, Multiset.card_cons]
      have h1 := resultant_mul_left ((X - C r) * (X - C (-r))) (expand ℂ 2 ((s.map fun z => X - C z).prod)) (expand ℂ 2 h) (2*k) hd
      rw [d1, natDegree_expand, hdeg] at h1
      have h2 := resultant_mul_left (X - C r) (X - C (-r)) (expand ℂ 2 h) (2*k) hd
      rw [natDegree_X_sub_C, natDegree_X_sub_C] at h2
      have h3 := resultant_mul_left (X - C z) ((s.map fun z => X - C z).prod) h k hh
      rw [natDegree_X_sub_C, hdeg] at h3
      rw [show 2 * (s.card + 1) = 2 + s.card * 2 by ring, h1, show (2:ℕ) = 1 + 1 from rfl, h2,
        show s.card + 1 = 1 + s.card by ring, h3, resultant_X_sub_C_left _ _ _ hd,
        resultant_X_sub_C_left _ _ _ hd, resultant_X_sub_C_left _ _ _ hh, show s.card * (1+1) = 2 * s.card by ring, ih,
        expand_eval, expand_eval, neg_sq, hr]
      ring
  have h1 := hs.eq_prod_roots_of_monic hf
  have h2 := key f.roots
  rw [← h1, ← hs.natDegree_eq_card_roots] at h2
  exact h2

/-- `w = p(X²) + X q(X²)`. -/
theorem split_even_odd (w : ℤ[X]) :
    expand ℤ 2 (contract 2 w) + X * expand ℤ 2 (contract 2 (divX w)) = w := by
  ext i
  rw [coeff_add]
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · rw [coeff_expand (by norm_num), ite_eq_left ⟨j, rfl⟩]
    rcases j with _ | j
    · simp [coeff_contract]
    · rw [show 2 * (j+1) = (2 * j + 1) + 1 by ring, coeff_X_mul, coeff_expand (by norm_num), ite_eq_right (by omega),
        coeff_contract (by norm_num)]
      rw [add_zero]; congr 1; omega
  · rw [coeff_X_mul, coeff_expand (by norm_num), ite_eq_right (by omega), coeff_expand (by norm_num), ite_eq_left ⟨j, rfl⟩,
      coeff_contract (by norm_num), coeff_divX]
    rw [zero_add]; congr 1; omega

/-- The number `g`: the resultant of the even and the odd part of `w`. -/
noncomputable def gRes (w : ℤ[X]) : ℤ :=
  (contract 2 w).resultant (contract 2 (divX w)) (w.natDegree / 2) ((w.natDegree - 1) / 2)

theorem deg_contract (w : ℤ[X]) : (contract 2 w).natDegree ≤ w.natDegree / 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro N hN
  rw [coeff_contract (by norm_num)]; exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem deg_contract' (w : ℤ[X]) : (contract 2 (divX w)).natDegree ≤ (w.natDegree - 1) / 2 := by
  have := deg_contract (divX w); rwa [natDegree_divX_eq_natDegree_tsub_one] at this

theorem comp_neg_expand (w : ℤ[X]) : w.comp (-X) =
    expand ℤ 2 (contract 2 w) - X * expand ℤ 2 (contract 2 (divX w)) := by
  conv_lhs => rw [← split_even_odd w]
  simp only [add_comp, mul_comp, X_comp, expand_eq_comp_X_pow, comp_assoc, pow_comp, neg_sq]
  ring

/-- `2 g X` lies in the ideal generated by `w(X)` and `w(-X)`. -/
theorem ideal_mem (w : ℤ[X]) (hm : w.Monic) (hw : 1 ≤ w.natDegree) :
    ∃ U V : ℤ[X], w * U + w.comp (-X) * V = C (2 * gRes w) * X := by
  have hex : ∃ f h : ℤ[X], contract 2 w * f + contract 2 (divX w) * h = C (gRes w) := by
    rcases (show w.natDegree = 1 ∨ 2 ≤ w.natDegree by omega) with h1 | h2
    · refine ⟨0, 1, ?_⟩
      have hq : (contract 2 (divX w)).natDegree = 0 := by have := deg_contract' w; omega
      have : gRes w = 1 := by unfold gRes; rw [h1]; simp
      rw [this, eq_C_of_natDegree_eq_zero hq, coeff_contract (by norm_num), coeff_divX, zero_mul, zero_add, ← h1, hm.coeff_natDegree]
      simp
    · obtain ⟨f, h, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (contract 2 w) (contract 2 (divX w))
        (deg_contract w) (deg_contract' w) (Or.inl (by omega))
      exact ⟨f, h, e⟩
  obtain ⟨f, h, e⟩ := hex
  have e' := congrArg (expand ℤ 2) e
  rw [map_add, map_mul, map_mul, expand_C] at e'
  refine ⟨X * expand ℤ 2 f + expand ℤ 2 h, X * expand ℤ 2 f - expand ℤ 2 h, ?_⟩
  rw [comp_neg_expand]
  nth_rewrite 1 [← split_even_odd w]
  rw [C_mul, ← e', show (C 2 : ℤ[X]) = 2 from rfl]
  ring

theorem res_expand_int (f h : ℤ[X]) (k : ℕ) (hf : f.Monic) (hh : h.natDegree ≤ k) :
    (expand ℤ 2 f).resultant (expand ℤ 2 h) (2 * f.natDegree) (2 * k) =
      f.resultant h f.natDegree k ^ 2 := by
  have inj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  apply inj
  have := res_expand (f.map (Int.castRingHom ℂ)) (h.map (Int.castRingHom ℂ)) k (hf.map _)
    ((natDegree_map_le).trans hh)
  rw [natDegree_map_eq_of_injective inj, ← map_expand, ← map_expand, resultant_map_map, resultant_map_map] at this
  rw [this, map_pow]

theorem slack (w h : ℤ[X]) (hw : w.Monic) (N : ℕ) (hN : h.natDegree ≤ N) :
    w.resultant h w.natDegree N = w.resultant h w.natDegree h.natDegree := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hw.coeff_natDegree, one_pow, one_mul]

theorem res_mul (w h₁ h₂ : ℤ[X]) (hw : w.Monic) (N N₁ N₂ : ℕ) (h1 : h₁.natDegree ≤ N₁) (h2 : h₂.natDegree ≤ N₂)
    (hN : N₁ + N₂ ≤ N) :
    w.resultant (h₁ * h₂) w.natDegree N = w.resultant h₁ w.natDegree N₁ * w.resultant h₂ w.natDegree N₂ := by
  have hm := natDegree_mul_le (p := h₁) (q := h₂)
  rw [slack w (h₁ * h₂) hw N (by omega), slack w h₁ hw N₁ h1, slack w h₂ hw N₂ h2,
    ← slack w (h₁ * h₂) hw _ hm, resultant_mul_right _ _ _ _ le_rfl]

theorem abs_res_comm (f g : ℤ[X]) (m n : ℕ) : |f.resultant g m n| = |g.resultant f n m| := by
  rw [resultant_comm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem res_formula (w : ℤ[X]) (hw : w.Monic) (h1 : 1 ≤ w.natDegree) (h0 : |w.coeff 0| = 1) :
    |w.resultant (w.comp (-X)) w.natDegree w.natDegree| = 2 ^ w.natDegree * gRes w ^ 2 := by
  set n := w.natDegree with hn
  set p := contract 2 w with hp
  set q := contract 2 (divX w) with hq
  have hpd : p.natDegree ≤ n / 2 := deg_contract w
  have hqd : q.natDegree ≤ (n - 1) / 2 := deg_contract' w
  have hQd : (expand ℤ 2 q).natDegree ≤ 2 * ((n-1)/2) := by rw [natDegree_expand]; omega
  have hPd : (expand ℤ 2 p).natDegree ≤ 2 * (n/2) := by rw [natDegree_expand]; omega
  have hsp : expand ℤ 2 p + X * expand ℤ 2 q = w := split_even_odd w
  have e1 : w.comp (-X) = C (-2) * (X * expand ℤ 2 q) + w * 1 := by
    rw [comp_neg_expand]; rw [mul_one, ← hp, ← hq, show (C (-2) : ℤ[X]) = -2 by simp]; linear_combination hsp
  have s1 : w.resultant (w.comp (-X)) n n = (-2) ^ n * (w.resultant X n 1 * w.resultant (expand ℤ 2 q) n (2 * ((n-1)/2))) := by
    rw [e1, resultant_add_mul_right _ _ _ _ _ (by simp [hn]) le_rfl]
    have hx : (X * expand ℤ 2 q).natDegree ≤ 1 + 2 * ((n-1)/2) := by
      refine natDegree_mul_le.trans ?_; have := natDegree_X_le (R := ℤ); omega
    rw [res_mul w _ _ hw n 0 (1 + 2 * ((n-1)/2)) (by simp) hx (by omega), resultant_C_zero_right,
      res_mul w _ _ hw _ 1 _ natDegree_X_le hQd le_rfl]
  have s2 : |w.resultant X n 1| = 1 := by
    have := resultant_X_pow_right w n 1 le_rfl
    rw [pow_one, pow_one] at this
    rw [this, abs_mul, h0, abs_pow]; simp
  have s3 : |w.resultant (expand ℤ 2 q) n (2 * ((n-1)/2))| = gRes w ^ 2 := by
    rw [abs_res_comm]
    have : (expand ℤ 2 q).resultant w (2 * ((n-1)/2)) n = (expand ℤ 2 q).resultant (expand ℤ 2 p) (2 * ((n-1)/2)) n := by
      nth_rewrite 1 [← hsp]
      rw [mul_comm X, resultant_add_mul_right _ _ _ _ _ (by rw [natDegree_X]; omega) hQd]
    rw [this]
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · have hpm : p.coeff m = 1 := by
        rw [hp, coeff_contract (by norm_num), mul_comm, ← hm]; exact hw.coeff_natDegree
      have hpn : p.natDegree = m := le_antisymm (by omega) (le_natDegree_of_ne_zero (by rw [hpm]; norm_num))
      have hpmon : p.Monic := by rw [Monic, leadingCoeff, hpn, hpm]
      have h3 := res_expand_int p q ((n-1)/2) hpmon hqd
      rw [hpn] at h3
      rw [abs_res_comm, hm]
      rw [hm] at h3
      rw [h3, abs_pow, sq_abs]
      unfold gRes
      rw [← hn, ← hp, ← hq, show n / 2 = m by omega]
      congr 3; omega
    · have hqm : q.coeff m = 1 := by
        rw [hq, coeff_contract (by norm_num), coeff_divX, mul_comm, ← hm]; exact hw.coeff_natDegree
      have hqn : q.natDegree = m := le_antisymm (by omega) (le_natDegree_of_ne_zero (by rw [hqm]; norm_num))
      have hqmon : q.Monic := by rw [Monic, leadingCoeff, hqn, hqm]
      have h3 := res_expand_int q p m hqmon (by omega)
      rw [hqn] at h3
      have hQc : (expand ℤ 2 q).coeff (2 * m) = 1 := by
        rw [coeff_expand (by norm_num), ite_eq_left ⟨m, rfl⟩, Nat.mul_div_cancel_left _ (by norm_num), hqm]
      rw [show (n - 1) / 2 = m by omega, hm, resultant_add_right_deg _ _ _ _ _ (by rw [natDegree_expand]; omega), hQc,
        one_pow, one_mul, h3, abs_pow, abs_res_comm, sq_abs]
      unfold gRes
      rw [← hn, ← hp, ← hq, show n / 2 = m by omega, show (n - 1) / 2 = m by omega]
  rw [s1, abs_mul, abs_mul, s2, s3, abs_pow]; norm_num

open scoped Kronecker

section general
variable {n : ℕ} (A S B : Matrix (Fin (2*n)) (Fin (2*n)) ℤ)

/-- The signed adjacency matrix of the board: `A` is the path, `S` the signs of the vertical bonds. -/
def boardMat (A S : Matrix (Fin (2*n)) (Fin (2*n)) ℤ) : Matrix (Fin (2*n) × Fin (2*n)) (Fin (2*n) × Fin (2*n)) ℤ :=
  (1 : Matrix (Fin (2*n)) (Fin (2*n)) ℤ) ⊗ₖ A + A ⊗ₖ S

theorem charpoly_even (hS : S * S = 1) (hSA : S * A = -(A * S)) : A.charpoly.comp (-X) = A.charpoly := by
  have h1 : (-A).charpoly = A.charpoly := by
    let u : (Matrix (Fin (2*n)) (Fin (2*n)) ℤ)ˣ := ⟨S, S, hS, hS⟩
    have := charpoly_units_conj u A
    have hu : S⁻¹ = S := Matrix.inv_eq_right_inv hS
    have hu' : (u : Matrix (Fin (2*n)) (Fin (2*n)) ℤ) = S := rfl
    rw [hu', hu] at this
    rw [← this, hSA, neg_mul, mul_assoc, hS, mul_one]
  have h2 : (-A).charpoly = A.charpoly.comp (-X) := by
    rw [Matrix.charpoly, Matrix.charpoly, ← coe_compRingHom_apply, RingHom.map_det]
    have : (compRingHom (-X : ℤ[X])).mapMatrix A.charmatrix = -((-A).charmatrix) := by
      ext i j
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h]
    rw [this, det_neg, Fintype.card_fin, pow_mul]; simp
  rw [← h2, h1]

/-- `w(X²)` is the characteristic polynomial of the path. -/
noncomputable def halfPoly : ℤ[X] := contract 2 A.charpoly

theorem expand_half (hS : S * S = 1) (hSA : S * A = -(A * S)) : expand ℤ 2 (halfPoly A) = A.charpoly := by
  have h := charpoly_even A S hS hSA
  rw [comp_neg_expand] at h
  have h' := split_even_odd A.charpoly
  have : X * expand ℤ 2 (contract 2 (divX A.charpoly)) = 0 := by
    have h2 : (2 : ℤ[X]) * (X * expand ℤ 2 (contract 2 (divX A.charpoly))) = 0 := by linear_combination h' - h
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  rw [this, add_zero] at h'
  exact h'

theorem half_natDegree (hS : S * S = 1) (hSA : S * A = -(A * S)) : (halfPoly A).natDegree = n := by
  have := congrArg natDegree (expand_half A S hS hSA)
  rw [natDegree_expand, charpoly_natDegree_eq_dim, Fintype.card_fin] at this; omega

theorem half_monic (hS : S * S = 1) (hSA : S * A = -(A * S)) : (halfPoly A).Monic := by
  rw [← monic_expand_iff (p := 2) (by norm_num), expand_half A S hS hSA]; exact A.charpoly_monic

theorem half_zero (hB : A * B = 1) : |(halfPoly A).coeff 0| = 1 := by
  rw [halfPoly, coeff_contract (by norm_num), zero_mul]
  have h := det_eq_sign_charpoly_coeff A
  have h2 := congrArg abs (congrArg det hB)
  rw [det_mul, det_one, abs_mul, abs_one, h, abs_mul] at h2
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul] at h2
  exact Int.eq_one_of_mul_eq_one_right (abs_nonneg _) h2

theorem board_sq (hS : S * S = 1) (hSA : S * A = -(A * S)) :
    boardMat A S * boardMat A S = (1 : Matrix (Fin (2*n)) (Fin (2*n)) ℤ) ⊗ₖ (A*A) + (A*A) ⊗ₖ 1 := by
  unfold boardMat
  rw [add_mul, mul_add, mul_add]
  simp only [← mul_kronecker_mul, one_mul, mul_one, hS, hSA]
  rw [show A ⊗ₖ (-(A*S)) = -(A ⊗ₖ (A*S)) by ext ⟨a,b⟩ ⟨c,d⟩; simp [kroneckerMap_apply]]
  abel

/-- `x + y` divides `f(x)` on the left if `f(-y) = 0`, for commuting `x`, `y`. -/
theorem dvd_aeval {R : Type*} [Ring R] (x y : R) (h : Commute x y) (f : ℤ[X]) (hf : aeval (-y) f = 0) :
    ∃ k, aeval x f = (x + y) * k := by
  have : x - (-y) ∣ aeval x f - aeval (-y) f := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← smul_sub]
    obtain ⟨k, hk⟩ := (h.neg_right).sub_dvd_pow_sub_pow i
    exact ⟨f.coeff i • k, by rw [hk, mul_smul_comm]⟩
  rwa [hf, sub_zero, sub_neg_eq_add] at this

/-- `M ↦ 1 ⊗ M`. -/
def kr : Matrix (Fin (2*n)) (Fin (2*n)) ℤ →+* Matrix (Fin (2*n) × Fin (2*n)) (Fin (2*n) × Fin (2*n)) ℤ where
  toFun M := (1 : Matrix (Fin (2*n)) (Fin (2*n)) ℤ) ⊗ₖ M
  map_one' := one_kronecker_one
  map_mul' M N := by rw [← mul_kronecker_mul, one_mul]
  map_zero' := kronecker_zero _
  map_add' M N := kronecker_add _ _ _

/-- `M ↦ M ⊗ 1`. -/
def kl : Matrix (Fin (2*n)) (Fin (2*n)) ℤ →+* Matrix (Fin (2*n) × Fin (2*n)) (Fin (2*n) × Fin (2*n)) ℤ where
  toFun M := M ⊗ₖ (1 : Matrix (Fin (2*n)) (Fin (2*n)) ℤ)
  map_one' := one_kronecker_one
  map_mul' M N := by rw [← mul_kronecker_mul, one_mul]
  map_zero' := zero_kronecker _
  map_add' M N := add_kronecker _ _ _

theorem aeval_hom {R T : Type*} [Ring R] [Ring T] (f : R →+* T) (a : R) (w : ℤ[X]) (h : aeval a w = 0) :
    aeval (f a) w = 0 := by
  have := aeval_algHom_apply f.toIntAlgHom a w
  rw [h, map_zero] at this; exact this

/-- The algebraic core: if `x`, `y` commute, are killed by `w`, and `x` is invertible, then `x + y` divides `2 g`. -/
theorem core {R : Type*} [Ring R] (x y b : R) (hxy : Commute x y) (w : ℤ[X]) (hm : w.Monic) (h1 : 1 ≤ w.natDegree)
    (hx : aeval x w = 0) (hy : aeval y w = 0) (hb : x * b = 1) : ∃ k, (x + y) * k = (2 * gRes w) • (1 : R) := by
  obtain ⟨U, V, e⟩ := ideal_mem w hm h1
  obtain ⟨k, hk⟩ := dvd_aeval x y hxy (w.comp (-X)) (by rw [aeval_comp, map_neg, aeval_X, neg_neg, hy])
  have e2 := congrArg (aeval x) e
  rw [map_add, map_mul, map_mul, hx, zero_mul, zero_add, hk, map_mul, aeval_X, aeval_C] at e2
  refine ⟨k * aeval x V * b, ?_⟩
  rw [← mul_assoc, ← mul_assoc, e2, mul_assoc, hb, mul_one, Algebra.algebraMap_eq_smul_one]

theorem integrality (hn : 1 ≤ n) (hS : S * S = 1) (hSA : S * A = -(A * S)) (hB : A * B = 1) :
    ∃ N, boardMat A S * N = (2 * gRes (halfPoly A)) • (1 : Matrix (Fin (2*n) × Fin (2*n)) (Fin (2*n) × Fin (2*n)) ℤ) := by
  have hxy : Commute (kr (A*A)) (kl (A*A)) := by
    change kr (A*A) * kl (A*A) = kl (A*A) * kr (A*A)
    simp only [kr, kl, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ← mul_kronecker_mul, one_mul, mul_one]
  have hwA : aeval (A*A) (halfPoly A) = 0 := by
    have := aeval_self_charpoly A
    rw [← expand_half A S hS hSA, expand_aeval, sq] at this; exact this
  have hxb : kr (A*A) * kr (B*B) = 1 := by
    rw [← map_mul, show A * A * (B * B) = A * (A * B) * B by simp only [mul_assoc], hB, mul_one, hB, map_one]
  obtain ⟨k, hk⟩ := core (kr (A*A)) (kl (A*A)) (kr (B*B)) hxy (halfPoly A) (half_monic A S hS hSA)
    (by rw [half_natDegree A S hS hSA]; exact hn) (aeval_hom kr _ _ hwA) (aeval_hom kl _ _ hwA) hxb
  refine ⟨boardMat A S * k, ?_⟩
  rw [← mul_assoc, board_sq A S hS hSA]
  exact hk

theorem board_det (hsym : A.transpose = A) (hS : S * S = 1) (hSA : S * A = -(A * S)) (hn : 1 ≤ n) (hB : A * B = 1) :
    |(boardMat A S).det| = (2 ^ n * gRes (halfPoly A) ^ 2) ^ 2 := by
  set w := halfPoly A with hw
  have hwd : w.natDegree = n := half_natDegree A S hS hSA
  have hwm := half_monic A S hS hSA
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  let A' : Matrix (Fin (2*n)) (Fin (2*n)) ℂ := A.map φ
  have hH : A'.IsHermitian := by
    ext i j; have := congrFun (congrFun hsym i) j
    simp only [transpose_apply] at this
    simp [A', conjTranspose_apply, φ, this]
  let l : Fin (2*n) → ℂ := fun i => (hH.eigenvalues i : ℂ)
  have hchar : A.charpoly.map φ = ∏ i, (X - C (l i)) := by
    rw [← charpoly_map]; exact hH.charpoly_eq
  have hev : ∀ t : ℂ, (w.map φ).eval (t^2) = ∏ i, (t - l i) := by
    intro t
    have := congrArg (eval t) hchar
    rw [← expand_half A S hS hSA, map_expand, expand_eval, eval_prod] at this
    simpa using this
  -- the determinant of the square
  have hdet : (((boardMat A S * boardMat A S).det : ℤ) : ℂ) = ∏ i, ∏ j, (l i ^ 2 + l j ^ 2) := by
    rw [board_sq A S hS hSA]
    let U : Matrix (Fin (2*n)) (Fin (2*n)) ℂ := hH.eigenvectorUnitary
    let V : Matrix (Fin (2*n)) (Fin (2*n)) ℂ := star U
    have hUV : U * V = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    have hVU : V * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
    have hA : A' = U * diagonal l * V := hH.spectral_theorem
    have hA2 : A' * A' = U * (diagonal l * diagonal l) * V := by
      rw [hA]; calc _ = U * diagonal l * (V * U) * diagonal l * V := by simp only [mul_assoc]
        _ = _ := by rw [hVU, mul_one]; simp only [mul_assoc]
    have hm : ((1 : Matrix (Fin (2*n)) (Fin (2*n)) ℤ) ⊗ₖ (A*A) + (A*A) ⊗ₖ 1).map φ =
        (U ⊗ₖ U) * diagonal (fun p : Fin (2*n) × Fin (2*n) => l p.1 ^ 2 + l p.2 ^ 2) * (V ⊗ₖ V) := by
      have h1 : ((1 : Matrix (Fin (2*n)) (Fin (2*n)) ℤ) ⊗ₖ (A*A) + (A*A) ⊗ₖ 1).map φ =
          (1 : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) ⊗ₖ (A'*A') + (A'*A') ⊗ₖ 1 := by
        have : A' * A' = (A*A).map φ := by rw [Matrix.map_mul]
        rw [this]; ext ⟨a,b⟩ ⟨c,d⟩
        have ho : ∀ i j, φ ((1 : Matrix (Fin (2*n)) (Fin (2*n)) ℤ) i j) = (1 : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) i j := by
          intro i j; rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
        simp only [Matrix.add_apply, map_apply, kroneckerMap_apply, map_add, map_mul, ho]
      have h2 : diagonal (fun p : Fin (2*n) × Fin (2*n) => l p.1 ^ 2 + l p.2 ^ 2) =
          (1 : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) ⊗ₖ (diagonal l * diagonal l) + (diagonal l * diagonal l) ⊗ₖ 1 := by
        rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal, diagonal_add]
        congr 1; funext p; ring
      rw [h1, h2, hA2, mul_add, add_mul]
      simp only [← mul_kronecker_mul, mul_one, hUV]
    change φ (det _) = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hm, det_mul, det_mul, mul_right_comm, ← det_mul, ← mul_kronecker_mul, hUV,
      one_kronecker_one, det_one, one_mul, det_diagonal, Fintype.prod_prod_type]
  have hinner : ∀ i, ∏ j, (l i ^ 2 + l j ^ 2) = (w.map φ).eval (-(l i)^2) ^ 2 := by
    intro i
    have h1 := hev (Complex.I * l i)
    have h2 := hev (-(Complex.I * l i))
    have e : (Complex.I * l i)^2 = -(l i)^2 := by rw [mul_pow, Complex.I_sq]; ring
    rw [neg_sq, e] at h2; rw [e] at h1
    rw [sq (eval _ _)]
    nth_rewrite 1 [h1]
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    linear_combination ((l i)^2) * Complex.I_sq
  have hres : (∏ i, (w.map φ).eval (-(l i)^2)) = ((w.resultant (w.comp (-X)) n n : ℤ) : ℂ) ^ 2 := by
    have inj : Function.Injective φ := Int.cast_injective
    have hd : (w.map φ).natDegree = n := by rw [natDegree_map_eq_of_injective inj, hwd]
    have hd2 : ((w.comp (-X)).map φ).natDegree ≤ n := by
      rw [natDegree_map_eq_of_injective inj, natDegree_comp, natDegree_neg, natDegree_X, mul_one, hwd]
    have h1 := res_expand (w.map φ) ((w.comp (-X)).map φ) n (hwm.map φ) hd2
    rw [hd, resultant_map_map] at h1
    change _ = φ _ ^ 2
    rw [← h1, ← map_expand, expand_half A S hS hSA]
    have hc : (A.charpoly.map φ).natDegree = 2 * n := by
      rw [natDegree_map_eq_of_injective inj, charpoly_natDegree_eq_dim, Fintype.card_fin]
    have h2 := resultant_eq_prod_eval (A.charpoly.map φ) (expand ℂ 2 ((w.comp (-X)).map φ)) (2*n)
      (by rw [natDegree_expand]; omega) (IsAlgClosed.splits _)
    rw [hc, (A.charpoly_monic.map φ).leadingCoeff, one_pow, one_mul] at h2
    rw [h2, hchar, roots_prod (fun i => X - C (l i)) Finset.univ (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _)]
    simp only [roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [expand_eval, eval_comp, Polynomial.map_comp]
  have h3 : ((boardMat A S * boardMat A S).det) = (w.resultant (w.comp (-X)) n n) ^ 4 := by
    have : (((boardMat A S * boardMat A S).det : ℤ) : ℂ) = (((w.resultant (w.comp (-X)) n n) ^ 4 : ℤ) : ℂ) := by
      rw [hdet, Finset.prod_congr rfl fun i _ => hinner i, Finset.prod_pow, hres]; push_cast; ring
    exact_mod_cast this
  have h4 := res_formula w hwm (by omega) (half_zero A B hB)
  rw [hwd] at h4
  rw [← h4, sq_abs]
  rw [det_mul] at h3
  refine (sq_eq_sq₀ (abs_nonneg _) (sq_nonneg _)).1 ?_
  rw [sq_abs, sq, h3]; ring
end general

section board
variable (n : ℕ)

/-- Two sites of a row (or of a column) are neighbours. -/
def Nb (i j : Fin (2*n)) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val
instance : DecidableRel (Nb n) := fun _ _ => by unfold Nb; infer_instance

/-- A site of the `2n × 2n` square lattice, as (row, column). -/
abbrev Site := Fin (2*n) × Fin (2*n)

/-- Two sites joined by a bond. -/
def Adj (p q : Site n) : Prop := (p.1 = q.1 ∧ Nb n p.2 q.2) ∨ (p.2 = q.2 ∧ Nb n p.1 q.1)
instance : DecidableRel (Adj n) := fun _ _ => by unfold Adj; infer_instance

/-- A site on the boundary of the square. -/
def OnBoundary (p : Site n) : Prop := p.1.val = 0 ∨ p.1.val = 2*n-1 ∨ p.2.val = 0 ∨ p.2.val = 2*n-1

/-- The dimer coverings of the square in which exactly the sites of `R` are left empty: every other site is
paired with a neighbour. -/
abbrev Covering (R : Finset (Site n)) :=
  {f : {p : Site n // p ∉ R} → {p : Site n // p ∉ R} // (∀ p, f (f p) = p) ∧ ∀ p, Adj n p.1 (f p).1}

/-- The number of dimer coverings with the sites of `R` empty. -/
noncomputable def Q (R : Finset (Site n)) : ℕ := Fintype.card (Covering n R)

/-- Kasteleyn's signed matrix: 1 for horizontal bonds, `(-1)^column` for vertical bonds. -/
def K : Matrix (Site n) (Site n) ℤ := fun p q =>
  if p.1 = q.1 ∧ Nb n p.2 q.2 then 1 else if p.2 = q.2 ∧ Nb n p.1 q.1 then (-1) ^ p.2.val else 0

def path : Matrix (Fin (2*n)) (Fin (2*n)) ℤ := fun i j => if Nb n i j then 1 else 0
def sgn : Matrix (Fin (2*n)) (Fin (2*n)) ℤ := diagonal fun i => (-1) ^ i.val
def pathInv : Matrix (Fin (2*n)) (Fin (2*n)) ℤ := fun i j =>
  if (i.val < j.val ∧ i.val % 2 = 0 ∧ j.val % 2 = 1) ∨ (j.val < i.val ∧ j.val % 2 = 0 ∧ i.val % 2 = 1)
  then (-1) ^ ((i.val + j.val) / 2) else 0

theorem K_eq : K n = boardMat (path n) (sgn n) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [K, boardMat, Matrix.add_apply, kroneckerMap_apply, Matrix.one_apply, path, sgn, diagonal_apply]
  by_cases h1 : a = c
  · subst h1
    have : ¬ Nb n a a := by unfold Nb; omega
    simp [this]
  · simp only [h1, false_and, ite_false, zero_mul, zero_add]
    by_cases h2 : b = d <;> simp [h2]

theorem path_symm : (path n).transpose = path n := by
  ext i j; simp only [transpose_apply, path, Nb, or_comm]

theorem sgn_sq : sgn n * sgn n = 1 := by
  rw [sgn, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
  rw [← pow_add, ← two_mul, pow_mul]; simp

theorem sgn_path : sgn n * path n = -(path n * sgn n) := by
  ext i j
  rw [sgn, Matrix.neg_apply, diagonal_mul, mul_diagonal, path]
  by_cases h : Nb n i j
  · rw [ite_eq_left h, mul_one, one_mul]
    rcases h with h | h
    · rw [← h, pow_succ]; ring
    · rw [← h, pow_succ]; ring
  · rw [ite_eq_right h]; simp

theorem path_inv : path n * pathInv n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hi := i.2; have hk := k.2
  set b : ℕ → ℤ := fun j => if (j < k.val ∧ j % 2 = 0 ∧ k.val % 2 = 1) ∨ (k.val < j ∧ k.val % 2 = 0 ∧ j % 2 = 1)
    then (-1) ^ ((j + k.val) / 2) else 0 with hb
  have e : ∀ j : Fin (2*n), path n i j * pathInv n j k =
      (if i.val + 1 = j.val then b (i.val + 1) else 0) + (if j.val + 1 = i.val then b (i.val - 1) else 0) := by
    intro j
    have hp : pathInv n j k = b j.val := rfl
    rw [hp]; simp only [path, Nb]
    by_cases h1 : i.val + 1 = j.val
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right (by omega), h1]; ring
    · by_cases h2 : j.val + 1 = i.val
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, ← h2]; simp
      · rw [ite_eq_right (by tauto), ite_eq_right h1, ite_eq_right h2]; simp
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib]
  have s1 : ∑ j : Fin (2*n), (if i.val + 1 = j.val then b (i.val + 1) else 0) = b (i.val + 1) := by
    by_cases h : i.val + 1 < 2*n
    · rw [Finset.sum_eq_single ⟨i.val+1, h⟩ (fun j _ hj => ite_eq_right fun h' => hj (Fin.ext h'.symm)) (by simp)]; simp
    · rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), hb]
      simp only; rw [ite_eq_right (by omega)]
  have s2 : ∑ j : Fin (2*n), (if j.val + 1 = i.val then b (i.val - 1) else 0) = if i.val = 0 then 0 else b (i.val - 1) := by
    by_cases h : i.val = 0
    · rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), ite_eq_left h]
    · rw [Finset.sum_eq_single ⟨i.val-1, by omega⟩ (fun j _ hj => ite_eq_right fun h' => hj (Fin.ext (by simp; omega))) (by simp),
        ite_eq_left (show i.val - 1 + 1 = i.val by omega), ite_eq_right h]
  rw [s1, s2]
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0, h0, hb]; simp only
    by_cases hk0 : k.val = 0
    · have c1 : i = k := Fin.ext (by omega)
      rw [ite_eq_left c1, hk0]; simp
    · rw [ite_eq_right (by omega), ite_eq_right (fun h => hk0 (by rw [← h, h0]))]; simp
  · rw [ite_eq_right h0, hb]; simp only
    by_cases hik : i = k
    · rw [ite_eq_left hik]; have hv : i.val = k.val := congrArg _ hik
      rcases Nat.even_or_odd' k.val with ⟨m, hm | hm⟩
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), show (i.val + 1 + k.val) / 2 = 2 * m by omega, pow_mul]; simp
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), show (i.val - 1 + k.val) / 2 = 2 * m by omega, pow_mul]; simp
    · rw [ite_eq_right hik]; have hv : i.val ≠ k.val := fun h => hik (Fin.ext h)
      by_cases hc : (i.val + 1 < k.val ∧ (i.val + 1) % 2 = 0 ∧ k.val % 2 = 1) ∨ (k.val < i.val + 1 ∧ k.val % 2 = 0 ∧ (i.val + 1) % 2 = 1)
      · rw [ite_eq_left hc, ite_eq_left (by omega), show (i.val + 1 + k.val) / 2 = (i.val - 1 + k.val) / 2 + 1 by omega, pow_succ]; ring
      · rw [ite_eq_right hc, ite_eq_right (by omega)]; simp


/-- The number `g` of the square: the resultant of the even and odd parts of the polynomial `w` whose `w(X²)` is
the characteristic polynomial of the path with `2n` sites. -/
noncomputable def g : ℕ := (gRes (halfPoly (path n))).natAbs

theorem K_symm (p q : Site n) : K n p q = K n q p := by
  obtain ⟨a,b⟩ := p; obtain ⟨c,d⟩ := q
  simp only [K, Nb]
  by_cases h1 : a = c
  · subst h1; by_cases h2 : b = d
    · subst h2; rfl
    · simp only [h2, Ne.symm h2, false_and, true_and, ite_false, or_comm]
  · by_cases h2 : b = d
    · subst h2; simp only [h1, Ne.symm h1, false_and, true_and, ite_false, or_comm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem K_det (hn : 1 ≤ n) : |(K n).det| = (2 ^ n * (g n : ℤ) ^ 2) ^ 2 := by
  rw [K_eq, board_det (path n) (sgn n) (pathInv n) (path_symm n) (sgn_sq n) (sgn_path n) hn (path_inv n), g,
    Int.natCast_natAbs, sq_abs]

/-- `2 g` times the inverse of Kasteleyn's matrix has integer entries. -/
theorem K_inv (hn : 1 ≤ n) : ∃ N : Matrix (Site n) (Site n) ℤ, K n * N = (2 * (g n : ℤ)) • 1 := by
  obtain ⟨N, hN⟩ := integrality (path n) (sgn n) (pathInv n) hn (sgn_sq n) (sgn_path n) (path_inv n)
  rw [← K_eq] at hN
  rcases Int.natAbs_eq (gRes (halfPoly (path n))) with h | h
  · exact ⟨N, by rw [hN, h, g]⟩
  · refine ⟨-N, ?_⟩
    rw [Matrix.mul_neg, hN, ← neg_smul, h, g]; congr 1; simp

/-- **Kasteleyn's theorem** for the square with the sites of `R` empty: the number of coverings, squared, is the
determinant of the signed matrix of the remaining sites, up to sign. -/
def Kasteleyn (R : Finset (Site n)) : Prop :=
  (Q n R : ℤ) ^ 2 = |((K n).toSquareBlockProp (fun p => p ∉ R)).det|

/-- The determinant with two sites removed. -/
theorem minor (hn : 1 ≤ n) (u v : Site n) (huv : u ≠ v) :
    ∃ m : ℤ, (2 * (g n : ℤ)) ^ 2 * |((K n).toSquareBlockProp (fun p => p ∉ ({u, v} : Finset (Site n)))).det| =
      |(K n).det| * m ^ 2 := by
  obtain ⟨N, hN⟩ := K_inv n hn
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = 2 * (g n : ℤ) := ⟨_, rfl⟩
  rw [← hc] at hN ⊢
  by_cases hc0 : c = 0
  · exact ⟨0, by rw [hc0]; simp⟩
  have hKt : (K n).transpose = K n := by ext p q; exact K_symm n q p
  have hNt : N.transpose * K n = c • 1 := by
    have := congrArg transpose hN
    rwa [transpose_mul, hKt, transpose_smul, transpose_one] at this
  have uniq : ∀ Y : Matrix (Site n) (Site n) ℤ, K n * Y = c • 1 → Y = N.transpose := by
    intro Y hY
    have h1 : N.transpose * (K n * Y) = c • Y := by rw [← mul_assoc, hNt, smul_mul, one_mul]
    rw [hY, Matrix.mul_smul, mul_one] at h1
    ext p q
    have := congrFun (congrFun h1 p) q
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact (mul_left_cancel₀ hc0 this).symm
  have hsymm : N = N.transpose := uniq N hN
  let E : Matrix (Site n) (Site n) ℤ := diagonal fun p => (-1) ^ (p.1.val + p.2.val)
  have hE : E * E = 1 := by
    simp only [E]; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hEK : E * K n = -(K n * E) := by
    ext p q
    simp only [E]
    rw [Matrix.neg_apply, diagonal_mul, mul_diagonal]
    have key : Adj n p q → ((-1 : ℤ)) ^ (p.1.val + p.2.val) = -(-1) ^ (q.1.val + q.2.val) := by
      rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
      · rw [h1, ← h2]; ring
      · rw [h1, ← h2]; ring
      · rw [h1, ← h2]; ring
      · rw [h1, ← h2]; ring
    by_cases h : Adj n p q
    · rw [key h]; ring
    · have : K n p q = 0 := by
        unfold Adj at h; push Not at h
        simp only [K]; rw [ite_eq_right (fun h' => h.1 h'.1 h'.2), ite_eq_right (fun h' => h.2 h'.1 h'.2)]
      rw [this]; simp
  have hdiag : ∀ p, N p p = 0 := by
    have h1 : K n * -(E * N * E) = c • 1 := by
      calc K n * -(E * N * E) = -(K n * E) * N * E := by simp only [mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
        _ = E * (K n * N) * E := by rw [← hEK]; simp only [mul_assoc]
        _ = c • 1 := by rw [hN, Matrix.mul_smul, mul_one, smul_mul, hE]
    have h2 := uniq _ h1
    rw [← hsymm] at h2
    intro p
    have h3 := congrFun (congrFun h2 p) p
    simp only [E] at h3
    rw [Matrix.neg_apply, mul_diagonal, diagonal_mul] at h3
    have h4 : ((-1 : ℤ)) ^ (p.1.val + p.2.val) * (-1) ^ (p.1.val + p.2.val) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have h5 : -(N p p) = N p p := by
      nth_rewrite 2 [← h3]; linear_combination (N p p) * h4
    omega
  set R : Finset (Site n) := {u, v} with hR
  let M : Matrix (Site n) (Site n) ℤ := fun i j => if j ∈ R then N i j else (1 : Matrix (Site n) (Site n) ℤ) i j
  have hKM : ∀ i j, (K n * M) i j = if j ∈ R then (c • (1 : Matrix (Site n) (Site n) ℤ)) i j else K n i j := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hj : j ∈ R
    · simp only [M, hj, ite_true]; rw [← hN, Matrix.mul_apply]
    · simp only [M, hj, ite_false]; rw [← Matrix.mul_apply, mul_one]
  have d1 := twoBlockTriangular_det' (K n * M) (fun p => p ∉ R) (by
    intro i hi j hj
    rw [not_not] at hj
    rw [hKM, ite_eq_left hj, Matrix.smul_apply, Matrix.one_apply_ne (fun h : i = j => hi (h.symm ▸ hj)), smul_zero])
  have d2 := twoBlockTriangular_det M (fun p => p ∉ R) (by
    intro i hi j hj
    rw [not_not] at hi
    simp only [M, hj, ite_false]
    exact Matrix.one_apply_ne (fun h : i = j => hj (h ▸ hi)))
  have b1 : (K n * M).toSquareBlockProp (fun p => p ∉ R) = (K n).toSquareBlockProp (fun p => p ∉ R) := by
    ext i j; simp only [toSquareBlockProp_def, Matrix.of_apply]; rw [hKM, ite_eq_right j.2]
  have b2 : (K n * M).toSquareBlockProp (fun p => ¬ p ∉ R) = c • 1 := by
    ext i j; simp only [toSquareBlockProp_def, Matrix.of_apply]; rw [hKM, ite_eq_left (not_not.1 j.2)]
    simp [Matrix.one_apply, Subtype.ext_iff]
  have b3 : M.toSquareBlockProp (fun p => p ∉ R) = 1 := by
    ext i j; change (if j.1 ∈ R then N i.1 j.1 else (1 : Matrix (Site n) (Site n) ℤ) i.1 j.1) = _; rw [ite_eq_right j.2]
    simp [Matrix.one_apply, Subtype.ext_iff]
  let e : Fin 2 ≃ {p : Site n // ¬ p ∉ R} :=
    { toFun := fun i => if i = 0 then ⟨u, by simp [hR]⟩ else ⟨v, by simp [hR]⟩
      invFun := fun p => if p.1 = u then 0 else 1
      left_inv := by intro i; fin_cases i <;> simp [huv.symm]
      right_inv := by
        rintro ⟨p, hp⟩
        have hp' : p ∈ R := not_not.1 hp
        have : p = u ∨ p = v := by simpa [hR] using hp'
        rcases this with rfl | rfl
        · simp
        · simp [huv.symm] }
  have b4 : (M.toSquareBlockProp (fun p => ¬ p ∉ R)).det = -(N u v) ^ 2 := by
    rw [← det_submatrix_equiv_self e, det_fin_two]
    have hs : N v u = N u v := congrFun (congrFun hsymm v) u
    have ent : ∀ a b : {p : Site n // ¬ p ∉ R}, M.toSquareBlockProp (fun p => ¬ p ∉ R) a b = N a.1 b.1 := by
      intro a b
      change (if b.1 ∈ R then N a.1 b.1 else (1 : Matrix (Site n) (Site n) ℤ) a.1 b.1) = _
      rw [ite_eq_left (not_not.1 b.2)]
    simp only [submatrix_apply, ent]
    change N u u * N v v - N u v * N v u = _
    rw [hdiag, hs]; ring
  have hcard : Fintype.card {p : Site n // ¬ p ∉ R} = 2 := by rw [← Fintype.card_congr e, Fintype.card_fin]
  rw [b1, b2, det_mul, d2, b3, b4, det_one, one_mul, det_smul, det_one, hcard, mul_one] at d1
  refine ⟨N u v, ?_⟩
  have := congrArg abs d1
  rw [abs_mul, abs_mul, abs_neg, abs_pow, abs_pow, sq_abs, sq_abs] at this
  rw [this]; ring

/-- The dimer covering of the full square by horizontal dimers. -/
theorem Q_pos : Q n ∅ ≠ 0 := by
  have : Nonempty (Covering n ∅) := by
    let f : Fin (2*n) → Fin (2*n) := fun x => if h : x.val % 2 = 0 then ⟨x.val + 1, by omega⟩ else ⟨x.val - 1, by omega⟩
    have hf : ∀ x, f (f x) = x := by
      intro x; apply Fin.ext
      by_cases h : x.val % 2 = 0
      · have h1 : (f x).val = x.val + 1 := by simp only [f, h, dite_true]
        have : (f (f x)).val = (f x).val - 1 := by
          have : ¬ (f x).val % 2 = 0 := by omega
          simp only [f] at this ⊢; rw [dite_eq_right this]
        omega
      · have h1 : (f x).val = x.val - 1 := by simp only [f, h, dite_false]
        have : (f (f x)).val = (f x).val + 1 := by
          have : (f x).val % 2 = 0 := by omega
          simp only [f] at this ⊢; rw [dite_eq_left this]
        omega
    have hnb : ∀ x, Nb n x (f x) := by
      intro x; unfold Nb
      by_cases h : x.val % 2 = 0
      · left; simp only [f, h, dite_true]
      · right; simp only [f, h, dite_false]; omega
    exact ⟨⟨fun p => ⟨(p.1.1, f p.1.2), by simp⟩, fun p => by simp [hf], fun p => Or.inl ⟨rfl, hnb _⟩⟩⟩
  exact Fintype.card_ne_zero

/-- **Allegra's conjecture.** `L = 2n`. The number of dimer coverings of the square is `2 ^ n * g ^ 2`, and if two
boundary sites are left empty the number of coverings is still divisible by `g`, in fact by `2 ^ (n-1) * g`. -/
theorem main_of_kasteleyn (hn : 1 ≤ n) (u v : Site n) (hu : OnBoundary n u) (hv : OnBoundary n v) (huv : u ≠ v)
    (hK : ∀ R : Finset (Site n), (∀ p ∈ R, OnBoundary n p) → Kasteleyn n R) :
    Q n ∅ = 2 ^ n * g n ^ 2 ∧ 2 ^ (n - 1) * g n ∣ Q n {u, v} := by
  have h0 : (Q n ∅ : ℤ) ^ 2 = |(K n).det| := by
    rw [hK ∅ (by simp)]; congr 1
    rw [twoBlockTriangular_det (K n) (fun p => p ∉ (∅ : Finset (Site n))) (by intro i hi; simp at hi)]
    have : IsEmpty {p : Site n // ¬ p ∉ (∅ : Finset (Site n))} := ⟨fun p => by simpa using p.2⟩
    rw [det_isEmpty (A := (K n).toSquareBlockProp fun p => ¬ p ∉ (∅ : Finset (Site n))), mul_one]
  have h1 : Q n ∅ = 2 ^ n * g n ^ 2 := by
    rw [K_det n hn] at h0
    have := (sq_eq_sq₀ (by positivity) (by positivity)).1 h0
    exact_mod_cast this
  refine ⟨h1, ?_⟩
  have hg : g n ≠ 0 := by intro h; exact Q_pos n (by rw [h1, h]; simp)
  obtain ⟨m, hm⟩ := minor n hn u v huv
  rw [← hK {u, v} (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption),
    K_det n hn] at hm
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h3 : ((Q (k+1) {u, v} : ℤ)) ^ 2 = (2 ^ k * (g (k+1) : ℤ) * m) ^ 2 := by
    have : (2 * (g (k+1) : ℤ)) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ this
    rw [hm]; ring
  have h4 : ((2 ^ k * g (k+1) : ℕ) : ℤ) ∣ (Q (k+1) {u, v} : ℤ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · exact ⟨m, by rw [h]; push_cast; ring⟩
    · exact ⟨-m, by rw [h]; push_cast; ring⟩
  simpa using Int.natCast_dvd_natCast.1 h4

end board
end Dimer
#print axioms Dimer.K_det

section KA
open Finset Matrix

namespace KS

section generic
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]

/-- The sign of a permutation of a finite linear order, by counting inversions. -/
lemma sign_eq_inv (σ : Equiv.Perm α) : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) =
    ∏ i, ∏ j ∈ univ.filter (fun j => i < j), (if σ i < σ j then (1 : ℤ) else -1) := by
  set e : Fin (Fintype.card α) ≃o α := monoEquivOfFin α rfl
  have hs := Equiv.Perm.sign_symm_trans_trans σ e.toEquiv.symm
  rw [← hs, Equiv.Perm.sign_eq_prod_prod_Ioi]
  push_cast
  rw [← e.toEquiv.prod_comp]
  refine prod_congr rfl fun i _ => ?_
  refine prod_nbij' (fun j => e j) (fun j => e.symm j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_Ioi] at hj; simp [hj]
  · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_Ioi]; rw [← e.lt_iff_lt]; simpa using hj
  · intro j _; simp
  · intro j _; simp
  · intro j _
    simp only [Equiv.trans_apply, Equiv.symm_symm, OrderIso.toEquiv_symm, RelIso.coe_fn_toEquiv]
    by_cases h : σ (e i) < σ (e j)
    · have h' : e.symm (σ (e i)) < e.symm (σ (e j)) := e.symm.lt_iff_lt.2 h
      simp [h, h']
    · have h' : ¬ e.symm (σ (e i)) < e.symm (σ (e j)) := fun h'' => h (e.symm.lt_iff_lt.1 h'')
      simp [h, h']

variable (P : α → Prop) [DecidablePred P] (W : Matrix α α ℤ)

/-- Perfect matchings using only the nonzero entries of `W`. -/
def Cov := {m : α → α // (∀ p, m (m p) = p) ∧ ∀ p, W p (m p) ≠ 0}

noncomputable instance : Fintype (Cov W) := by unfold Cov; infer_instance

/-- The sign of a matching: inversions of the map from black sites to white sites. -/
def sgnM (m : α → α) : ℤ :=
  ∏ b : {p // P p}, ∏ b' ∈ univ.filter (fun b' => b < b'),
    (if m b < m b' then (1 : ℤ) else -1)

/-- The term of a matching in the determinant of the black-white block. -/
def term (m : α → α) : ℤ := sgnM P m * ∏ b : {p // P p}, W b (m b)

variable {P W}

lemma det_zero_of_card_ne (hcol : ∀ p q, W p q ≠ 0 → (P p ↔ ¬ P q))
    (h : Fintype.card {p // P p} ≠ Fintype.card {p // ¬ P p}) : W.det = 0 := by
  rw [det_apply]
  refine sum_eq_zero fun σ _ => ?_
  rw [prod_eq_zero_iff.2 ?_, smul_zero]
  by_contra hne
  push_neg at hne
  have hw : ∀ p, (P (σ p) ↔ ¬ P p) := fun p => hcol _ _ (hne p (mem_univ _))
  apply h
  refine le_antisymm ?_ ?_
  · refine Fintype.card_le_of_injective (fun b => ⟨σ.symm b, ?_⟩) ?_
    · have := hw (σ.symm b); rw [Equiv.apply_symm_apply] at this; exact fun h' => (this.1 b.2) h'
    · intro x y hxy; exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
  · refine Fintype.card_le_of_injective (fun w => ⟨σ.symm w, ?_⟩) ?_
    · have := hw (σ.symm w); rw [Equiv.apply_symm_apply] at this; by_contra h'; exact w.2 (this.2 h')
    · intro x y hxy; exact Subtype.ext (by simpa using congrArg Subtype.val hxy)

lemma cov_empty_of_card_ne (hcol : ∀ p q, W p q ≠ 0 → (P p ↔ ¬ P q))
    (h : Fintype.card {p // P p} ≠ Fintype.card {p // ¬ P p}) : IsEmpty (Cov W) := by
  refine ⟨fun m => h (le_antisymm ?_ ?_)⟩
  · refine Fintype.card_le_of_injective (fun b => ⟨m.1 b, (hcol _ _ (m.2.2 b)).1 b.2⟩) ?_
    intro x y hxy
    have := congrArg (fun z : {p // ¬ P p} => m.1 z) hxy
    simp only [m.2.1] at this; exact Subtype.ext this
  · refine Fintype.card_le_of_injective (fun w => ⟨m.1 w, ?_⟩) ?_
    · by_contra h'; exact w.2 ((hcol _ _ (m.2.2 w)).2 h')
    · intro x y hxy
      have := congrArg (fun z : {p // P p} => m.1 z) hxy
      simp only [m.2.1] at this; exact Subtype.ext this

end generic
end KS
end KA

section KB
open Finset Matrix

namespace KS
section generic2
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
variable {P : α → Prop} [DecidablePred P] {W : Matrix α α ℤ}

/-- The bijection from black sites to black sites given by a matching and `e`. -/
def piM (hcol : ∀ p q, W p q ≠ 0 → (P p ↔ ¬ P q)) (e : {p // ¬ P p} ≃ {p // P p}) (m : Cov W) :
    Equiv.Perm {p // P p} where
  toFun b := e ⟨m.1 b, (hcol _ _ (m.2.2 b)).1 b.2⟩
  invFun b := ⟨m.1 (e.symm b), by
    by_contra h; exact (e.symm b).2 ((hcol _ _ (m.2.2 (e.symm b))).2 h)⟩
  left_inv b := by apply Subtype.ext; simp [m.2.1]
  right_inv b := by
    apply e.symm.injective; apply Subtype.ext; simp [m.2.1]

lemma sq_pm {x : ℤ} (h : x = 1 ∨ x = -1) : x ^ 2 = 1 := by rcases h with rfl | rfl <;> norm_num

/-- **Determinant of a symmetric bipartite ±1 matrix**: if all perfect matchings contribute the same
term, then `|det W|` is the square of their number. -/
theorem det_sq (hsym : ∀ p q, W p q = W q p) (hcol : ∀ p q, W p q ≠ 0 → (P p ↔ ¬ P q))
    (hval : ∀ p q, W p q = 0 ∨ W p q = 1 ∨ W p q = -1)
    (hconst : ∀ m m' : Cov W, term P W m.1 = term P W m'.1) :
    |W.det| = (Fintype.card (Cov W) : ℤ) ^ 2 := by
  by_cases hc : Fintype.card {p // P p} = Fintype.card {p // ¬ P p}
  swap
  · rw [det_zero_of_card_ne hcol hc]; haveI := cov_empty_of_card_ne hcol hc; simp
  set e1 : Fin (Fintype.card {p // P p}) ≃o {p // P p} := monoEquivOfFin _ rfl
  set e2 : Fin (Fintype.card {p // P p}) ≃o {p // ¬ P p} := monoEquivOfFin _ hc.symm
  set e : {p // ¬ P p} ≃o {p // P p} := e2.symm.trans e1 with he
  set f := Equiv.sumCompl P
  set g : {p // P p} ⊕ {p // ¬ P p} ≃ α :=
    (Equiv.sumCongr e.symm.toEquiv e.toEquiv).trans ((Equiv.sumComm _ _).trans f)
  set B' : Matrix {p // P p} {p // P p} ℤ := fun b b' => W b (e.symm b')
  set C' : Matrix {p // ¬P p} {p // ¬P p} ℤ := fun w w' => W w (e w')
  have z1 : ∀ (b : {p // P p}) (w : {p // ¬ P p}), W b (e w) = 0 := fun b w => by
    by_contra h; exact ((hcol _ _ h).1 b.2) (e w).2
  have z2 : ∀ (w : {p // ¬ P p}) (b : {p // P p}), W w (e.symm b) = 0 := fun w b => by
    by_contra h; exact w.2 ((hcol _ _ h).2 (e.symm b).2)
  have hM : W.submatrix f g = fromBlocks B' 0 0 C' := by
    ext (b | w) (b' | w')
    · rfl
    · exact z1 b w'
    · exact z2 w b'
    · rfl
  have hdet : |W.det| = |(W.submatrix f g).det| := by
    have h1 := det_permute' (g.trans f.symm) (W.submatrix f f)
    rw [det_submatrix_equiv_self] at h1
    have h2 : (W.submatrix f f).submatrix id (g.trans f.symm) = W.submatrix f g := by
      ext i j; simp
    rw [h2] at h1
    rw [h1, abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (g.trans f.symm)) with h | h <;> simp [h]
  have hC : C' = (B'.submatrix e e)ᵀ := by
    ext w w'
    change W w (e w') = W (e w') (e.symm (e w))
    rw [OrderIso.symm_apply_apply]; exact hsym _ _
  have hB : B'.det = ∑ m : Cov W, term P W m.1 := by
    rw [← det_transpose, det_apply]
    symm
    refine sum_bij_ne_zero (fun m _ _ => piM hcol e.toEquiv m) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
    · intro m1 _ _ m2 _ _ h
      have hb : ∀ b : {p // P p}, m1.1 b = m2.1 b := fun b => by
        have := congrArg (fun π : Equiv.Perm {p // P p} => (e.symm (π b) : α)) h
        simpa [piM] using this
      apply Subtype.ext; funext p
      by_cases hp : P p
      · exact hb ⟨p, hp⟩
      · have hw : P (m2.1 p) := by
          by_contra h'; exact hp ((hcol _ _ (m2.2.2 p)).2 h')
        have := hb ⟨m2.1 p, hw⟩
        simp only [m2.2.1] at this
        calc m1.1 p = m1.1 (m1.1 (m2.1 p)) := by rw [this]
          _ = m2.1 p := m1.2.1 _
    · intro σ _ hσ
      have hne : ∀ b : {p // P p}, W b (e.symm (σ b)) ≠ 0 := by
        intro b hb; apply hσ
        rw [prod_eq_zero (mem_univ b) (by simp only [B', transpose_apply]; exact hb), smul_zero]
      let m : α → α := fun p => if h : P p then (e.symm (σ ⟨p, h⟩) : α) else (σ.symm (e ⟨p, h⟩) : α)
      have mb : ∀ b : {p // P p}, m b = e.symm (σ b) := fun b => by simp [m, b.2]
      have mw : ∀ w : {p // ¬ P p}, m w = σ.symm (e w) := fun w => by simp [m, w.2]
      have hm1 : ∀ p, m (m p) = p := by
        intro p
        by_cases hp : P p
        · rw [mb ⟨p, hp⟩, mw]; simp
        · rw [mw ⟨p, hp⟩, mb]; simp
      have hm2 : ∀ p, W p (m p) ≠ 0 := by
        intro p
        by_cases hp : P p
        · rw [mb ⟨p, hp⟩]; exact hne ⟨p, hp⟩
        · rw [mw ⟨p, hp⟩, hsym]
          have := hne (σ.symm (e ⟨p, hp⟩))
          simpa using this
      refine ⟨⟨m, hm1, hm2⟩, mem_univ _, ?_, ?_⟩
      · intro h0
        have hu := hconst ⟨m, hm1, hm2⟩ ⟨m, hm1, hm2⟩
        unfold term sgnM at h0
        rw [mul_eq_zero] at h0
        rcases h0 with h0 | h0
        · obtain ⟨b, _, h0⟩ := prod_eq_zero_iff.1 h0
          obtain ⟨b', _, h0⟩ := prod_eq_zero_iff.1 h0
          split_ifs at h0 <;> norm_num at h0
        · obtain ⟨b, _, h0⟩ := prod_eq_zero_iff.1 h0
          exact hm2 b h0
      · ext b; simp [piM, mb]
    · intro m _ _
      rw [Units.smul_def, sign_eq_inv]
      unfold term sgnM
      congr 1
      · refine prod_congr rfl fun b _ => prod_congr rfl fun b' _ => ?_
        simp only [piM, Equiv.coe_fn_mk, OrderIso.toEquiv_symm, RelIso.coe_fn_toEquiv]
        by_cases h : m.1 b < m.1 b'
        · have h' : e ⟨m.1 b, (hcol _ _ (m.2.2 b)).1 b.2⟩ < e ⟨m.1 b', (hcol _ _ (m.2.2 b')).1 b'.2⟩ :=
            e.lt_iff_lt.2 h
          simp [h, h']
        · have h' : ¬ e ⟨m.1 b, (hcol _ _ (m.2.2 b)).1 b.2⟩ < e ⟨m.1 b', (hcol _ _ (m.2.2 b')).1 b'.2⟩ :=
            fun h'' => h (e.lt_iff_lt.1 h'')
          simp [h, h']
      · refine prod_congr rfl fun b _ => ?_
        change _ = W b (e.symm (e _))
        rw [OrderIso.symm_apply_apply]
  have hd : (B'.submatrix e e).det = B'.det := det_submatrix_equiv_self e.toEquiv B'
  rw [hdet, hM, det_fromBlocks_zero₂₁, hC, det_transpose, hd, abs_mul_self, hB]
  rcases isEmpty_or_nonempty (Cov W) with hE | ⟨⟨m0⟩⟩
  · simp
  have ht : term P W m0.1 ^ 2 = 1 := by
    unfold term sgnM
    rw [mul_pow, ← prod_pow, ← prod_pow]
    rw [prod_eq_one fun b _ => ?_, prod_eq_one fun b _ => ?_, one_mul]
    · exact sq_pm ((hval _ _).resolve_left (m0.2.2 b))
    · rw [← prod_pow]; exact prod_eq_one fun b' _ => by split_ifs <;> norm_num
  rw [sum_congr rfl (fun m _ => hconst m m0), sum_const, card_univ, nsmul_eq_mul]
  calc (Fintype.card (Cov W) : ℤ) * term P W m0.1 * ((Fintype.card (Cov W) : ℤ) * term P W m0.1)
      = (Fintype.card (Cov W) : ℤ) ^ 2 * term P W m0.1 ^ 2 := by ring
    _ = _ := by rw [ht, mul_one]

end generic2
end KS
end KB

section KC
open Finset

namespace KS
section alg
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
variable {P : α → Prop} [DecidablePred P]

/-- Indicator in `ZMod 2`. -/
def ind (q : Prop) [Decidable q] : ZMod 2 := if q then 1 else 0

lemma ind_not (q : Prop) [Decidable q] : ind (¬ q) = 1 + ind q := by
  unfold ind; split_ifs <;> decide

lemma two_eq : (2 : ZMod 2) = 0 := rfl
lemma add_self' (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

variable (m : α → α)

/-- Inversions of a matching (pairs of black sites whose partners are in the other order). -/
def invZ : ZMod 2 := ∑ b : {p // P p}, ∑ b' ∈ univ.filter (fun b' => b < b'), ind (¬ m b < m b')

/-- The crossing count, in the form `Σ_{b < b'} Σ_{a ∈ {b, m b}, x ∈ {b', m b'}} [a < x]`. -/
def Xs : ZMod 2 := ∑ b : {p // P p}, ∑ b' ∈ univ.filter (fun b' => b < b'),
  (ind ((b : α) < b') + ind ((b : α) < m b') + ind (m b < b') + ind (m b < m b'))

/-- Black sites whose partner comes first. -/
def oZ : ZMod 2 := ∑ b : {p // P p}, ind (m b < b)

variable (P) in
def P2 : ZMod 2 := ∑ b : {p // P p}, ∑ b' ∈ univ.filter (fun b' => b < b'), (1 : ZMod 2)

variable (P) in
def NZ : ZMod 2 := ∑ u : {p // P p}, ∑ w : {p // ¬ P p}, ind ((u : α) < w)

lemma sum_pairs (g : {p // P p} → {p // P p} → ZMod 2) :
    ∑ b, ∑ b' ∈ univ.filter (fun b' => b < b'), (g b b' + g b' b) =
      ∑ b, ∑ b', g b b' - ∑ b, g b b := by
  have h : ∀ b, ∑ b', g b b' = ∑ b' ∈ univ.filter (fun b' => b < b'), g b b' + g b b +
      ∑ b' ∈ univ.filter (fun b' => b' < b), g b b' := by
    intro b
    rw [← sum_filter_add_sum_filter_not univ (fun b' => b < b'), add_assoc]
    congr 1
    rw [show univ.filter (fun b' => ¬ b < b') = insert b (univ.filter (fun b' => b' < b)) by
      ext b'; simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt]
      constructor
      · intro h; rcases eq_or_lt_of_le h with h | h; exact Or.inl h; exact Or.inr h
      · rintro (rfl | h); exact le_rfl; exact h.le]
    rw [sum_insert (by simp)]
  rw [sum_congr rfl fun b _ => h b]
  simp only [sum_add_distrib]
  have hc : ∑ b, ∑ b' ∈ univ.filter (fun b' => b' < b), g b b' =
      ∑ b, ∑ b' ∈ univ.filter (fun b' => b < b'), g b' b := by
    rw [sum_comm' (t' := univ) (s' := fun b' => univ.filter (fun b => b' < b))]
    intro x y; simp
  rw [hc]; ring

variable {m}

/-- **The inversion count and the crossing count differ by quantities fixed by the coloring.** -/
lemma inv_eq (hm : ∀ p, m (m p) = p) (hc : ∀ p, (P (m p) ↔ ¬ P p)) :
    invZ (P := P) m = Xs (P := P) m + P2 P + NZ P + (Fintype.card {p // P p} : ZMod 2) + oZ (P := P) m := by
  have ne : ∀ b b' : {p // P p}, (b' : α) ≠ m b := fun b b' h => (hc b).1 (h ▸ b'.2) b.2
  set g : {p // P p} → {p // P p} → ZMod 2 := fun u v => ind ((u : α) < m v) with hg
  have pt : ∀ b b' : {p // P p}, b < b' →
      ind ((b : α) < b') + ind ((b : α) < m b') + ind (m b < b') + ind (m b < m b') =
      ind (¬ m b < m b') + (g b b' + g b' b) + 1 := by
    intro b b' hbb
    have hb : (b : α) < b' := hbb
    simp only [hg]
    rcases lt_or_gt_of_ne (ne b b') with h | h
    · have h' : ¬ m b < b' := not_lt.2 h.le
      simp only [ind, hb, h, h', if_true, if_false]; split_ifs <;> decide
    · have h' : ¬ (b' : α) < m b := not_lt.2 h.le
      simp only [ind, hb, h, h', if_true, if_false]; split_ifs <;> decide
  have hX : Xs (P := P) m = invZ (P := P) m + (∑ b, ∑ b', g b b' - ∑ b, g b b) + P2 P := by
    unfold Xs
    rw [sum_congr rfl (fun b _ => sum_congr rfl (fun b' hb' => pt b b' (by simpa using hb'))),
      ← sum_pairs]
    simp only [sum_add_distrib]; rfl
  let ebw : {p // P p} ≃ {p // ¬ P p} :=
    { toFun := fun v => ⟨m v, fun h => (hc v).1 h v.2⟩
      invFun := fun w => ⟨m w, (hc w).2 w.2⟩
      left_inv := fun v => Subtype.ext (hm v)
      right_inv := fun w => Subtype.ext (hm w) }
  have hN : ∑ b, ∑ b', g b b' = NZ P := by
    unfold NZ
    refine sum_congr rfl fun u _ => ?_
    exact Fintype.sum_equiv ebw _ _ (fun v => rfl)
  have hD : ∑ b, g b b = (Fintype.card {p // P p} : ZMod 2) + oZ (P := P) m := by
    unfold oZ
    have : ∀ b : {p // P p}, g b b = 1 + ind (m b < b) := by
      intro b
      rw [← ind_not]; simp only [hg]; unfold ind; congr 1
      exact propext ⟨fun h => not_lt.2 h.le, fun h => lt_of_le_of_ne (not_lt.1 h) (ne b b)⟩
    rw [sum_congr rfl fun b _ => this b, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [hN, hD] at hX
  have neg : ∀ x : ZMod 2, -x = x := by decide
  rw [sub_eq_add_neg, neg] at hX
  rw [hX]
  linear_combination -(P2 P + NZ P + (Fintype.card {p // P p} : ZMod 2) + oZ (P := P) m) * two_eq

end alg
end KS
end KC

section KD
open Finset

namespace KS
section par
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
variable {P : α → Prop} [DecidablePred P] {m : α → α}

/-- A fixed-point-free involution pairs up the sites of any set closed under it. -/
lemma pair_zero (hm : ∀ p, m (m p) = p) (hf : ∀ p, m p ≠ p) (A : α → Prop) [DecidablePred A]
    (hA : ∀ p, A p → A (m p)) : ∑ p, ind (A p) = 0 := by
  have h1 : ∑ p, ind (A p) = ∑ p ∈ univ.filter A, (1 : ZMod 2) := by
    rw [sum_filter]; rfl
  rw [h1, ← sum_filter_add_sum_filter_not _ (fun p => p < m p)]
  have h2 : ∑ p ∈ (univ.filter A).filter (fun p => ¬ p < m p), (1 : ZMod 2) =
      ∑ p ∈ (univ.filter A).filter (fun p => p < m p), (1 : ZMod 2) := by
    refine sum_nbij' m m ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp; simp only [mem_filter, mem_univ, true_and, not_lt] at hp ⊢
      exact ⟨hA p hp.1, by rw [hm]; exact lt_of_le_of_ne hp.2 (hf p)⟩
    · intro p hp; simp only [mem_filter, mem_univ, true_and, not_lt] at hp ⊢
      exact ⟨hA p hp.1, by rw [hm]; exact hp.2.le⟩
    · intro p _; exact hm p
    · intro p _; exact hm p
  rw [h2]; exact add_self' _

/-- Mod 2, the sites of a set `I` are as many as those whose partner is outside `I`. -/
lemma leave (hm : ∀ p, m (m p) = p) (hc : ∀ p, (P (m p) ↔ ¬ P p)) (I : α → Prop) [DecidablePred I] :
    ∑ p, ind (I p) = ∑ b : {p // P p}, (ind (I b ∧ ¬ I (m b)) + ind (I (m b) ∧ ¬ I b)) := by
  have hf : ∀ p, m p ≠ p := fun p h => by
    have := hc p; rw [h] at this; tauto
  have e1 : ∀ p, ind (I p) = ind (I p ∧ ¬ I (m p)) + ind (I p ∧ I (m p)) := by
    intro p; unfold ind; split_ifs <;> first | decide | tauto
  rw [sum_congr rfl fun p _ => e1 p, sum_add_distrib,
    pair_zero hm hf (fun p => I p ∧ I (m p)) (fun p h => ⟨h.2, by rw [hm]; exact h.1⟩), add_zero]
  rw [← Fintype.sum_subtype_add_sum_subtype P, sum_add_distrib]
  congr 1
  let ebw : {p // P p} ≃ {p // ¬ P p} :=
    { toFun := fun v => ⟨m v, fun h => (hc v).1 h v.2⟩
      invFun := fun w => ⟨m w, (hc w).2 w.2⟩
      left_inv := fun v => Subtype.ext (hm v)
      right_inv := fun w => Subtype.ext (hm w) }
  refine (Fintype.sum_equiv ebw _ _ (fun v => ?_)).symm
  simp [ebw, hm]

end par
end KS
end KD

section KT
namespace KS
lemma Tnum (i1 i2 j1 j2 L : ℕ) (hL : 2 ≤ L) (d1 : i1 ≠ j1) (d2 : i1 ≠ j2) (d3 : i2 ≠ j1)
    (d4 : i2 ≠ j2) (hi : i2 = i1 + 1 ∨ i1 = i2 + 1 ∨ i2 = i1 + L ∨ i1 = i2 + L)
    (hj : j2 = j1 + 1 ∨ j1 = j2 + 1 ∨ j2 = j1 + L ∨ j1 = j2 + L) :
    ind (i1 < j1) + ind (i1 < j2) + ind (i2 < j1) + ind (i2 < j2) =
      ind ((i2 = i1 + L ∨ i1 = i2 + L) ∧ (j2 = j1 + L ∨ j1 = j2 + L) ∧
        min i1 i2 < min j1 j2 + L ∧ min j1 j2 < min i1 i2 + L) := by
  simp only [ind]
  rcases hi with h | h | h | h <;> rcases hj with h' | h' | h' | h' <;> subst h h' <;>
    split_ifs <;> first | decide | omega
end KS
end KT

section KE
open Finset Dimer

namespace KS
variable (n : ℕ) (R : Finset (Site n))

/-- The sites of the square that are not removed. -/
def Pos := {p : Site n // p ∉ R}
instance : Fintype (Pos n R) := inferInstanceAs (Fintype {p : Site n // p ∉ R})
instance : DecidableEq (Pos n R) := inferInstanceAs (DecidableEq {p : Site n // p ∉ R})

/-- Position of a site when the sites are numbered row by row. -/
def idx (p : Site n) : ℕ := p.1.val * (2 * n) + p.2.val

lemma idx_inj {p q : Site n} (h : idx n p = idx n q) : p = q := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p; obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := q
  simp only [idx] at h
  have h1 : a = c := by
    have := congrArg (· / (2 * n)) h
    rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add,
      Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, zero_add] at this
  subst h1
  have : b = d := by omega
  subst this; rfl

instance : LinearOrder (Pos n R) :=
  LinearOrder.lift' (fun p => idx n p.1) (fun p q h => Subtype.ext (idx_inj n h))

variable {n R}
lemma lt_iff (p q : Pos n R) : p < q ↔ idx n p.1 < idx n q.1 := Iff.rfl

/-- Row and column. -/
def rw (p : Pos n R) : ℕ := p.1.1.val
def cl (p : Pos n R) : ℕ := p.1.2.val

lemma idx_eq (p : Pos n R) : idx n p.1 = rw p * (2 * n) + cl p := rfl
lemma rw_lt (p : Pos n R) : rw p < 2 * n := p.1.1.2
lemma cl_lt (p : Pos n R) : cl p < 2 * n := p.1.2.2

lemma pos_ext {p q : Pos n R} (h1 : rw p = rw q) (h2 : cl p = cl q) : p = q :=
  Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

variable (n R)
/-- Black sites. -/
def Bl (p : Pos n R) : Prop := (rw p + cl p) % 2 = 0
instance : DecidablePred (Bl n R) := fun p => by unfold Bl; infer_instance

/-- Kasteleyn's matrix on the remaining sites. -/
def W : Matrix (Pos n R) (Pos n R) ℤ := fun p q => K n p.1 q.1
variable {n R}

lemma W_ne (p q : Pos n R) : W n R p q ≠ 0 ↔ Adj n p.1 q.1 := by
  simp only [W, K, Adj]
  split_ifs with h1 h2 <;> simp_all

lemma adj_coord {p q : Pos n R} (h : Adj n p.1 q.1) :
    (rw q = rw p ∧ (cl q = cl p + 1 ∨ cl p = cl q + 1)) ∨
      (cl q = cl p ∧ (rw q = rw p + 1 ∨ rw p = rw q + 1)) := by
  simp only [Adj, Nb, Prod.ext_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨(congrArg Fin.val h1).symm, by unfold cl; omega⟩
  · right; exact ⟨(congrArg Fin.val h1).symm, by unfold rw; omega⟩

lemma W_symm (p q : Pos n R) : W n R p q = W n R q p := K_symm n _ _

lemma W_col (p q : Pos n R) (h : W n R p q ≠ 0) : (Bl n R p ↔ ¬ Bl n R q) := by
  have := adj_coord ((W_ne p q).1 h)
  unfold Bl; omega

lemma W_val (p q : Pos n R) : W n R p q = 0 ∨ W n R p q = 1 ∨ W n R p q = -1 := by
  simp only [W, K]
  split_ifs
  · simp
  · rcases neg_one_pow_eq_or ℤ p.1.2.val with h | h <;> simp [h]
  · simp

end KS
end KE

section KF
open Finset Dimer

namespace KS
variable {n : ℕ} {R : Finset (Site n)}

lemma lex_lt (r c r' c' L : ℕ) (hc : c < L) (hc' : c' < L) :
    r * L + c < r' * L + c' + L ↔ r < r' + 1 ∨ (r = r' + 1 ∧ c < c') := by
  rcases Nat.lt_or_ge r (r' + 1) with h | h
  · have : r * L ≤ r' * L := Nat.mul_le_mul_right _ (by omega)
    constructor
    · intro; exact Or.inl h
    · intro; omega
  · rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; rw [Nat.add_mul, one_mul]; constructor
      · intro h1; right; constructor <;> omega
      · rintro (h1 | ⟨-, h1⟩) <;> omega
    · have : (r' + 2) * L ≤ r * L := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this
      constructor
      · intro; omega
      · rintro (h1 | ⟨h1, -⟩) <;> omega

section cov
variable (m : Cov (W n R))

lemma cv_inv (p : Pos n R) : m.1 (m.1 p) = p := m.2.1 p
lemma cv_col (p : Pos n R) : (Bl n R (m.1 p) ↔ ¬ Bl n R p) := by
  have := W_col p (m.1 p) (m.2.2 p); tauto
lemma cv_coord (p : Pos n R) :
    (rw (m.1 p) = rw p ∧ (cl (m.1 p) = cl p + 1 ∨ cl p = cl (m.1 p) + 1)) ∨
      (cl (m.1 p) = cl p ∧ (rw (m.1 p) = rw p + 1 ∨ rw p = rw (m.1 p) + 1)) :=
  adj_coord ((W_ne _ _).1 (m.2.2 p))

/-- The dimer at `b` is vertical. -/
def vert (b : Pos n R) : Prop := rw (m.1 b) ≠ rw b
instance (b : Pos n R) : Decidable (vert m b) := by unfold vert; infer_instance
/-- Lower row of the dimer at `b`. -/
def lr (b : Pos n R) : ℕ := min (rw b) (rw (m.1 b))

/-- Two vertical dimers whose lower ends are less than a row apart. -/
def sym (b b' : Pos n R) : Prop := vert m b ∧ vert m b' ∧
  ((lr m b = lr m b' ∧ cl b ≠ cl b') ∨ (lr m b' = lr m b + 1 ∧ cl b' < cl b) ∨
    (lr m b = lr m b' + 1 ∧ cl b < cl b'))
instance (b b' : Pos n R) : Decidable (sym m b b') := by unfold sym; infer_instance

lemma dist (b b' : {p // Bl n R p}) (h : b ≠ b') :
    ¬(rw (b' : Pos n R) = rw (b : Pos n R) ∧ cl (b' : Pos n R) = cl (b : Pos n R)) ∧
    ¬(rw (b' : Pos n R) = rw (m.1 b) ∧ cl (b' : Pos n R) = cl (m.1 b)) ∧
    ¬(rw (m.1 b') = rw (b : Pos n R) ∧ cl (m.1 b') = cl (b : Pos n R)) ∧
    ¬(rw (m.1 b') = rw (m.1 b) ∧ cl (m.1 b') = cl (m.1 b)) := by
  refine ⟨fun ⟨h1, h2⟩ => h (Subtype.ext (pos_ext h1 h2).symm), fun ⟨h1, h2⟩ => ?_,
    fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have e := pos_ext h1 h2
    exact (cv_col m b).1 (e ▸ b'.2) b.2
  · have e := pos_ext h1 h2
    have : (b' : Pos n R) = m.1 b := by rw [← e, cv_inv]
    exact (cv_col m b).1 (this ▸ b'.2) b.2
  · have e := pos_ext h1 h2
    have := congrArg m.1 e; rw [cv_inv, cv_inv] at this
    exact h (Subtype.ext this.symm)

lemma ind_lt (x y : Pos n R) : ind (x < y) = ind (idx n x.1 < idx n y.1) := by
  unfold ind; by_cases h : x < y
  · rw [if_pos h, if_pos ((lt_iff x y).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((lt_iff x y).2 h'))]

lemma idx_rel (p : Pos n R) : (idx n (m.1 p).1 = idx n p.1 + 1 ∨ idx n p.1 = idx n (m.1 p).1 + 1) ∧
    ¬ vert m p ∨ (idx n (m.1 p).1 = idx n p.1 + 2 * n ∨ idx n p.1 = idx n (m.1 p).1 + 2 * n) ∧
    vert m p ∧ cl (m.1 p) = cl p := by
  simp only [idx_eq, vert]
  rcases cv_coord m p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h1]; constructor <;> omega
  · right; refine ⟨?_, by omega, h1⟩
    rcases h2 with h2 | h2
    · left; rw [h2, h1, Nat.add_mul, one_mul]; ring
    · right; rw [h2, h1, Nat.add_mul, one_mul]; ring

lemma vmin (b : Pos n R) (hv : vert m b) :
    min (idx n b.1) (idx n (m.1 b).1) = lr m b * (2 * n) + cl b := by
  unfold lr; simp only [idx_eq]
  rcases cv_coord m b with ⟨h1, -⟩ | ⟨h1, h2 | h2⟩
  · exact absurd h1 hv
  · rw [h1, h2, Nat.add_mul, one_mul]
    rw [min_eq_left (by omega), min_eq_left (by omega)]
  · rw [h1, h2, Nat.add_mul, one_mul]
    rw [min_eq_right (by omega), min_eq_right (by omega)]

/-- The crossing count on the square: only vertical dimers less than a row apart cross. -/
lemma Xs_grid : Xs (P := Bl n R) m.1 =
    ∑ b : {p // Bl n R p}, ∑ b' ∈ univ.filter (fun b' => b < b'), ind (sym m b b') := by
  unfold Xs
  refine sum_congr rfl fun b _ => sum_congr rfl fun b' hb' => ?_
  have hbb : b ≠ b' := ne_of_lt (by simpa using hb')
  obtain ⟨d1, d2, d3, d4⟩ := dist m b b' hbb
  have hn : 0 < n := by have := rw_lt (b : Pos n R); omega
  rw [ind_lt, ind_lt, ind_lt, ind_lt]
  have ii : ∀ x y : Pos n R, ¬ (rw x = rw y ∧ cl x = cl y) → idx n x.1 ≠ idx n y.1 := by
    intro x y h e; exact h ⟨congrArg (fun p : Site n => p.1.val) (idx_inj n e),
      congrArg (fun p : Site n => p.2.val) (idx_inj n e)⟩
  rw [Tnum _ _ _ _ (2 * n) (by omega) (ii _ _ (fun h => d1 ⟨h.1.symm, h.2.symm⟩))
    (ii _ _ (fun h => d3 ⟨h.1.symm, h.2.symm⟩)) (ii _ _ (fun h => d2 ⟨h.1.symm, h.2.symm⟩))
    (ii _ _ (fun h => d4 ⟨h.1.symm, h.2.symm⟩))
    (by rcases idx_rel m b with ⟨h, -⟩ | ⟨h, -⟩ <;> omega)
    (by rcases idx_rel m b' with ⟨h, -⟩ | ⟨h, -⟩ <;> omega)]
  unfold ind; congr 1
  apply propext
  have hL : 2 ≤ 2 * n := by omega
  rcases idx_rel m b with ⟨hb, nb⟩ | ⟨hb, vb, cb⟩
  · have : ¬ sym m b b' := fun h => nb h.1
    simp only [this, iff_false]; omega
  rcases idx_rel m b' with ⟨hb', nb'⟩ | ⟨hb', vb', cb'⟩
  · have : ¬ sym m b b' := fun h => nb' h.2.1
    simp only [this, iff_false]; omega
  rw [vmin m _ vb, vmin m _ vb', lex_lt _ _ _ _ _ (cl_lt _) (cl_lt _),
    lex_lt _ _ _ _ _ (cl_lt _) (cl_lt _)]
  have e1 : lr m b = min (rw (b : Pos n R)) (rw (m.1 b)) := rfl
  have e2 : lr m b' = min (rw (b' : Pos n R)) (rw (m.1 b')) := rfl
  have v1 : rw (m.1 b) = rw (b : Pos n R) + 1 ∨ rw (b : Pos n R) = rw (m.1 b) + 1 := by
    rcases cv_coord m b with ⟨h1, -⟩ | ⟨-, h⟩; exact absurd h1 vb; exact h
  have v2 : rw (m.1 b') = rw (b' : Pos n R) + 1 ∨ rw (b' : Pos n R) = rw (m.1 b') + 1 := by
    rcases cv_coord m b' with ⟨h1, -⟩ | ⟨-, h⟩; exact absurd h1 vb'; exact h
  unfold sym
  simp only [vb, vb', true_and, hb, hb']
  omega

end cov
end KS
end KF

section KG
open Finset Dimer

namespace KS
variable {n : ℕ} {R : Finset (Site n)}

/-- `χ 0 = 1`, `χ 1 = -1`. -/
def chi (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

lemma chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  fin_cases x <;> fin_cases y <;> decide

lemma chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, chi_add, ih]

lemma ite_chi (c : Prop) [Decidable c] : (if c then (1 : ℤ) else -1) = chi (ind (¬ c)) := by
  unfold chi ind; split_ifs <;> simp_all

lemma pow_chi (k : ℕ) : ((-1 : ℤ) ^ k) = chi (k : ZMod 2) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, chi_add]; rfl

section cov
variable (m : Cov (W n R))

lemma sgnM_chi : sgnM (Bl n R) m.1 = chi (invZ (P := Bl n R) m.1) := by
  unfold sgnM invZ
  rw [chi_sum]; refine prod_congr rfl fun b _ => ?_
  rw [chi_sum]; exact prod_congr rfl fun b' _ => ite_chi _

/-- Column sum of vertical dimers. -/
def Vz : ZMod 2 := ∑ b : {p // Bl n R p}, if vert m b then (cl (b : Pos n R) : ZMod 2) else 0

lemma W_m (b : Pos n R) : W n R b (m.1 b) = chi (if vert m b then (cl b : ZMod 2) else 0) := by
  simp only [W, K, vert]
  rcases cv_coord m b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : (b.1.1 = (m.1 b).1.1) := Fin.ext h1.symm
    have : Nb n b.1.2 (m.1 b).1.2 := by unfold Nb; unfold cl at h2; omega
    rw [if_pos ⟨e, this⟩, if_neg (by simp [h1])]; rfl
  · have e : (b.1.2 = (m.1 b).1.2) := Fin.ext h1.symm
    have hne : rw (m.1 b) ≠ rw b := by omega
    have : Nb n b.1.1 (m.1 b).1.1 := by unfold Nb; unfold rw at h2; omega
    have hn1 : ¬ (b.1.1 = (m.1 b).1.1 ∧ Nb n b.1.2 (m.1 b).1.2) := by
      rintro ⟨h, -⟩; exact hne (congrArg Fin.val h).symm
    rw [if_neg hn1, if_pos ⟨e, this⟩, if_pos hne, pow_chi]; rfl

lemma term_chi : term (Bl n R) (W n R) m.1 = chi (invZ (P := Bl n R) m.1 + Vz m) := by
  unfold term
  rw [sgnM_chi, chi_add, Vz, chi_sum]
  congr 1
  exact prod_congr rfl fun b _ => W_m m b

end cov
end KS
end KG

section KH
open Finset Dimer

namespace KS
variable {n : ℕ} {R : Finset (Site n)}

lemma ind2 (A B C : Prop) [Decidable A] [Decidable B] [Decidable C]
    (h : (A ∧ ¬ B) ∨ (B ∧ ¬ A) ↔ C) : ind (A ∧ ¬ B) + ind (B ∧ ¬ A) = ind C := by
  unfold ind; split_ifs <;> first | decide | tauto

lemma ind_or (A B C : Prop) [Decidable A] [Decidable B] [Decidable C]
    (h : A ∨ B ↔ C) (h' : ¬ (A ∧ B)) : ind A + ind B = ind C := by
  unfold ind; split_ifs <;> first | decide | tauto

/-- Sum over all sites = sum over the remaining ones + sum over the removed ones. -/
lemma sum_split (f : Site n → ZMod 2) :
    ∑ s, f s = ∑ p : Pos n R, f p.1 + ∑ q ∈ R, f q := by
  rw [← sum_compl_add_sum R f]
  congr 1
  exact sum_subtype _ (fun x => by simp) f

lemma count_row (r c : ℕ) (hr : r < 2 * n) (hc : c ≤ 2 * n) :
    (c : ZMod 2) = ∑ p : Pos n R, ind (rw p = r ∧ cl p < c) +
      ∑ q ∈ R, ind (q.1.val = r ∧ q.2.val < c) := by
  rw [show (∑ p : Pos n R, ind (rw p = r ∧ cl p < c)) =
    ∑ p : Pos n R, ind (p.1.1.val = r ∧ p.1.2.val < c) from rfl]
  rw [← sum_split (fun s : Site n => ind (s.1.val = r ∧ s.2.val < c))]
  rw [Fintype.sum_prod_type, sum_eq_single ⟨r, hr⟩]
  · simp only [ind, true_and]
    rw [sum_boole]
    have : (univ.filter fun j : Fin (2 * n) => j.val < c) = univ.filter fun j : Fin (2 * n) => j < c := by
      ext j; simp
    rw [this, Fin.card_filter_val_lt, min_eq_right hc]
  · intro i _ hi
    refine sum_eq_zero fun j _ => ?_
    simp only [ind]; rw [if_neg]; rintro ⟨h, -⟩; exact hi (Fin.ext h)
  · simp

section cov
variable (m : Cov (W n R))

/-- `b'` is a vertical dimer whose lower end is in the strip of `b`, or the next one, left of `b`. -/
def ori (b b' : Pos n R) : Prop := vert m b ∧ vert m b' ∧ (lr m b' = lr m b ∨ lr m b' = lr m b + 1) ∧
  cl b' < cl b
instance (b b' : Pos n R) : Decidable (ori m b b') := by unfold ori; infer_instance

lemma vert_rw (b : Pos n R) (hv : vert m b) :
    cl (m.1 b) = cl b ∧ (rw (m.1 b) = rw b + 1 ∨ rw b = rw (m.1 b) + 1) := by
  rcases cv_coord m b with ⟨h1, -⟩ | h; exact absurd h1 hv; exact h

lemma ori_pt (b b' : {p // Bl n R p}) (hv : vert m b) :
    ind ((rw (b' : Pos n R) = lr m b + 1 ∧ cl (b' : Pos n R) < cl (b : Pos n R)) ∧
        ¬ (rw (m.1 b') = lr m b + 1 ∧ cl (m.1 b') < cl (b : Pos n R))) +
      ind ((rw (m.1 b') = lr m b + 1 ∧ cl (m.1 b') < cl (b : Pos n R)) ∧
        ¬ (rw (b' : Pos n R) = lr m b + 1 ∧ cl (b' : Pos n R) < cl (b : Pos n R))) =
      ind (ori m b b') := by
  have hv' := vert_rw m _ hv
  have e1 : lr m b = min (rw (b : Pos n R)) (rw (m.1 b)) := rfl
  have e2 : lr m b' = min (rw (b' : Pos n R)) (rw (m.1 b')) := rfl
  by_cases hbb : b = b'
  · subst hbb
    have : ¬ ori m b b := fun h => lt_irrefl _ h.2.2.2
    unfold ind
    rw [if_neg (fun h => lt_irrefl _ h.1.2), if_neg (fun h => by omega), if_neg this]; rfl
  obtain ⟨d1, d2, d3, d4⟩ := dist m b b' hbb
  apply ind2
  unfold ori vert
  simp only [vert] at hv
  rcases cv_coord m b' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · intro h; omega
    · intro h; omega
  · constructor
    · intro h; omega
    · intro h; omega

/-- Removed sites just above a vertical dimer's strip, left of it. -/
def Rz : ZMod 2 := ∑ b : {p // Bl n R p}, ∑ q ∈ R,
  ind (vert m b ∧ q.1.val = lr m b + 1 ∧ q.2.val < cl (b : Pos n R))

lemma col_eq (b : {p // Bl n R p}) :
    (if vert m b then (cl (b : Pos n R) : ZMod 2) else 0) =
      ∑ b' : {p // Bl n R p}, ind (ori m b b') +
        ∑ q ∈ R, ind (vert m b ∧ q.1.val = lr m b + 1 ∧ q.2.val < cl (b : Pos n R)) := by
  by_cases hv : vert m b
  · rw [if_pos hv]
    have hv' := vert_rw m _ hv
    have e1 : lr m b = min (rw (b : Pos n R)) (rw (m.1 b)) := rfl
    have h1 := rw_lt (b : Pos n R); have h2 := rw_lt (m.1 b); have h3 := cl_lt (b : Pos n R)
    rw [count_row (R := R) (lr m b + 1) (cl (b : Pos n R)) (by omega) (by omega)]
    rw [leave (cv_inv m) (cv_col m) (fun p => rw p = lr m b + 1 ∧ cl p < cl (b : Pos n R))]
    congr 1
    · exact sum_congr rfl fun b' _ => ori_pt m b b' hv
    · simp only [hv, true_and]
  · rw [if_neg hv]
    symm
    rw [sum_eq_zero (fun b' _ => by unfold ind; rw [if_neg (fun h => hv h.1)]),
      sum_eq_zero (fun q _ => by unfold ind; rw [if_neg (fun h => hv h.1)]), add_zero]

lemma Vz_eq : Vz m = Xs (P := Bl n R) m.1 + Rz m := by
  unfold Vz Rz
  rw [sum_congr rfl fun b _ => col_eq m b, sum_add_distrib]
  congr 1
  have h0 : ∑ b : {p // Bl n R p}, ind (ori m b b) = 0 :=
    sum_eq_zero fun b _ => by unfold ind; rw [if_neg (fun h => lt_irrefl _ h.2.2.2)]
  have := sum_pairs (P := Bl n R) (fun b b' => ind (ori m b b'))
  rw [h0, sub_zero] at this
  rw [← this, Xs_grid]
  refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
  apply ind_or
  · unfold ori sym
    by_cases h1 : vert m b <;> by_cases h2 : vert m b' <;>
      simp only [h1, h2, true_and, false_and, false_iff, iff_false, and_false, or_false,
        not_false_eq_true] <;> omega
  · unfold ori; omega

end cov
end KS
end KH

section KI
open Finset Dimer

namespace KS
variable {n : ℕ} {R : Finset (Site n)}

lemma cast_two (k : ℕ) : (k : ZMod 2) = if k % 2 = 0 then 0 else 1 := by
  rw [← ZMod.natCast_mod]; rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

/-- Sum of `row + column` over the remaining sites. -/
def phiS (n : ℕ) (R : Finset (Site n)) : ℕ := ∑ p : Pos n R, (rw p + cl p)

section cov
variable (m : Cov (W n R))

def phi (p : Pos n R) : ℕ := rw p + cl p

lemma pt_o (b : {p // Bl n R p}) :
    phi (b : Pos n R) + phi (m.1 b) = 2 * min (phi (b : Pos n R)) (phi (m.1 b)) + 1 ∧
      ind (m.1 b < b) = ((min (phi (b : Pos n R)) (phi (m.1 b)) : ℕ) : ZMod 2) := by
  have hb := b.2
  unfold Bl at hb
  have hn := cl_lt (b : Pos n R)
  rw [cast_two, ind_lt, idx_eq, idx_eq]
  unfold phi ind
  rcases cv_coord m b with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · rw [h1]; constructor
    · omega
    · rcases h2 with h2 | h2
      · rw [if_neg (by omega), if_pos (by omega)]
      · rw [if_pos (by omega), if_neg (by omega)]
  · have hx : rw (m.1 b) * (2 * n) = rw (b : Pos n R) * (2 * n) + 2 * n := by
      rw [h2, Nat.add_mul, one_mul]
    rw [h1, hx]; constructor
    · omega
    · rw [if_neg (by omega), if_pos (by omega)]
  · have hx : rw (b : Pos n R) * (2 * n) = rw (m.1 b) * (2 * n) + 2 * n := by
      rw [h2, Nat.add_mul, one_mul]
    rw [h1, hx]; constructor
    · omega
    · rw [if_pos (by omega), if_neg (by omega)]

lemma oZ_eq : oZ (P := Bl n R) m.1 =
    (((phiS n R - Fintype.card {p // Bl n R p}) / 2 : ℕ) : ZMod 2) := by
  set S := ∑ b : {p // Bl n R p}, min (phi (b : Pos n R)) (phi (m.1 b)) with hS
  have h1 : phiS n R = 2 * S + Fintype.card {p // Bl n R p} := by
    unfold phiS
    rw [← Fintype.sum_subtype_add_sum_subtype (Bl n R)]
    let ebw : {p // Bl n R p} ≃ {p // ¬ Bl n R p} :=
      { toFun := fun v => ⟨m.1 v, fun h => (cv_col m v).1 h v.2⟩
        invFun := fun w => ⟨m.1 w, (cv_col m w).2 w.2⟩
        left_inv := fun v => Subtype.ext (cv_inv m v)
        right_inv := fun w => Subtype.ext (cv_inv m w) }
    rw [← Fintype.sum_equiv ebw (fun v => phi (m.1 v)) _ (fun v => rfl)]
    show ∑ b : {p // Bl n R p}, phi (b : Pos n R) + ∑ b : {p // Bl n R p}, phi (m.1 b) = _
    rw [← sum_add_distrib, sum_congr rfl fun b _ => (pt_o m b).1, sum_add_distrib, ← mul_sum,
      sum_const, card_univ, smul_eq_mul, mul_one]
  have h2 : (phiS n R - Fintype.card {p // Bl n R p}) / 2 = S := by omega
  rw [h2, hS, Nat.cast_sum]
  exact sum_congr rfl fun b _ => (pt_o m b).2

/-- What a removed boundary site contributes. -/
def G (n : ℕ) (R : Finset (Site n)) (q : Site n) : ZMod 2 :=
  if q.1.val = 0 ∨ q.2.val = 2 * n - 1 then 0
  else if q.2.val = 0 then ∑ p : Pos n R, ind (rw p + 1 ≤ q.1.val)
  else ∑ p : Pos n R, ind (rw p = 2 * n - 1 ∧ q.2.val < cl p)

lemma not_at (q : Site n) (hq : q ∈ R) (x : Pos n R) : ¬ (rw x = q.1.val ∧ cl x = q.2.val) := by
  rintro ⟨h1, h2⟩
  have : x.1 = q := Prod.ext (Fin.ext h1) (Fin.ext h2)
  exact x.2 (this ▸ hq)

lemma Rz_q (q : Site n) (hq : q ∈ R) (hb : OnBoundary n q) :
    ∑ b : {p // Bl n R p}, ind (vert m b ∧ q.1.val = lr m b + 1 ∧ q.2.val < cl (b : Pos n R)) =
      G n R q := by
  unfold G
  have hq1 := q.1.2; have hq2 := q.2.2
  split_ifs with c1 c2
  · refine sum_eq_zero fun b _ => ?_
    have := cl_lt (b : Pos n R)
    unfold ind; rw [if_neg]; omega
  · rw [leave (cv_inv m) (cv_col m) (fun p => rw p + 1 ≤ q.1.val)]
    refine sum_congr rfl fun b _ => ?_
    symm; apply ind2
    have d1 := not_at q hq (b : Pos n R); have d2 := not_at q hq (m.1 b)
    have e1 : lr m b = min (rw (b : Pos n R)) (rw (m.1 b)) := rfl
    unfold vert
    rcases cv_coord m b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro h <;> omega
  · have c3 : q.1.val = 2 * n - 1 := by unfold OnBoundary at hb; omega
    rw [leave (cv_inv m) (cv_col m) (fun p => rw p = 2 * n - 1 ∧ q.2.val < cl p)]
    refine sum_congr rfl fun b _ => ?_
    symm; apply ind2
    have d1 := not_at q hq (b : Pos n R); have d2 := not_at q hq (m.1 b)
    have r1 := rw_lt (b : Pos n R); have r2 := rw_lt (m.1 b)
    have e1 : lr m b = min (rw (b : Pos n R)) (rw (m.1 b)) := rfl
    unfold vert
    rcases cv_coord m b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro h <;> omega

lemma Rz_eq (hR : ∀ q ∈ R, OnBoundary n q) : Rz m = ∑ q ∈ R, G n R q := by
  unfold Rz
  rw [sum_comm]
  exact sum_congr rfl fun q hq => Rz_q m q hq (hR q hq)

end cov
end KS
end KI

section KJ
open Finset Dimer Matrix

namespace KS
variable {n : ℕ} {R : Finset (Site n)}

/-- The exponent of the sign of every covering, a quantity that depends only on the empty sites. -/
def Cst (n : ℕ) (R : Finset (Site n)) : ZMod 2 :=
  P2 (Bl n R) + NZ (Bl n R) + (Fintype.card {p // Bl n R p} : ZMod 2) +
    (((phiS n R - Fintype.card {p // Bl n R p}) / 2 : ℕ) : ZMod 2) + ∑ q ∈ R, G n R q

lemma term_const (hR : ∀ q ∈ R, OnBoundary n q) (m : Cov (W n R)) :
    term (Bl n R) (W n R) m.1 = chi (Cst n R) := by
  have h1 := inv_eq (P := Bl n R) (cv_inv m) (cv_col m)
  have h2 := Vz_eq m
  have h3 := oZ_eq m
  have h4 := Rz_eq m hR
  rw [term_chi]
  congr 1
  rw [h1, h2, h3, h4, Cst]
  linear_combination (Xs (P := Bl n R) m.1) * two_eq

/-- Coverings in the sense of `Cov` are exactly the dimer coverings. -/
def covEquiv : Cov (W n R) ≃ Covering n R :=
  Equiv.subtypeEquivRight fun m => by
    simp only [W_ne]; exact Iff.rfl

/-- **Kasteleyn's theorem** on the `2n × 2n` square with any set of boundary sites left empty. -/
theorem kasteleyn (R : Finset (Site n)) (hR : ∀ p ∈ R, OnBoundary n p) : Kasteleyn n R := by
  unfold Kasteleyn Q
  have h := det_sq (P := Bl n R) (W := W n R) W_symm W_col W_val
    (fun m m' => by rw [term_const hR m, term_const hR m'])
  rw [Fintype.card_congr covEquiv] at h
  exact h.symm

end KS
end KJ

namespace Dimer

/-- **Allegra's conjecture**, with nothing assumed. `L = 2n`. The number of dimer coverings of the square is
`2 ^ n * g ^ 2`, and if two boundary sites are left empty the number of coverings is divisible by `2 ^ (n-1) * g`. -/
theorem main (n : ℕ) (hn : 1 ≤ n) (u v : Site n) (hu : OnBoundary n u) (hv : OnBoundary n v) (huv : u ≠ v) :
    Q n ∅ = 2 ^ n * g n ^ 2 ∧ 2 ^ (n - 1) * g n ∣ Q n {u, v} :=
  main_of_kasteleyn n hn u v hu hv huv (fun R hR => KS.kasteleyn R hR)

end Dimer

#print axioms Dimer.main
#print axioms KS.kasteleyn
