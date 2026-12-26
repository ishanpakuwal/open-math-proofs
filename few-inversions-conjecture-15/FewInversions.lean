import Mathlib

/-!
# Permutations with few inversions
(Claesson–Franklín–Steingrímsson, Electron. J. Combin. 30(4) (2023) P4.7, Conjecture 15)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed.

The Lean proof replaces Euler's product and Lagrange inversion by the recurrence
`I_n(k) = I_n(k-1) + I_{n-1}(k) - I_{n-1}(k-n)`.
-/

open Finset

namespace FewInversions

/-- number of inversions -/
def inv {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := #{p : Fin n × Fin n | p.1 < p.2 ∧ σ p.2 < σ p.1}

/-- `I_n(k)`: the number of permutations of `n` elements with `k` inversions -/
def I (n k : ℕ) : ℕ := #{σ : Equiv.Perm (Fin n) | inv σ = k}

/-! ### The recurrence -/

/-- the permutation with first value `p`, followed by the pattern `τ` -/
noncomputable def glue {n : ℕ} (p : Fin (n+1)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (Fin.cons p fun i => p.succAbove (τ i)) (Finite.injective_iff_bijective.mp (by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro h; simp only [Fin.cons_zero, Fin.cons_succ] at h; exact absurd h.symm (Fin.succAbove_ne _ _)
    · intro h; simp only [Fin.cons_zero, Fin.cons_succ] at h; exact absurd h (Fin.succAbove_ne _ _)
    · intro h; simp only [Fin.cons_succ] at h
      rw [τ.injective (Fin.succAbove_right_injective h)]))

lemma glue_zero {n : ℕ} (p : Fin (n+1)) (τ : Equiv.Perm (Fin n)) : glue p τ 0 = p := rfl
lemma glue_succ {n : ℕ} (p : Fin (n+1)) (τ : Equiv.Perm (Fin n)) (i : Fin n) : glue p τ i.succ = p.succAbove (τ i) := rfl

lemma inv_glue {n : ℕ} (p : Fin (n+1)) (τ : Equiv.Perm (Fin n)) : inv (glue p τ) = p + inv τ := by
  have h1 : (univ.filter fun q : Fin (n+1) × Fin (n+1) => q.1 < q.2 ∧ glue p τ q.2 < glue p τ q.1) =
      ((univ.filter fun i : Fin n => p.succAbove (τ i) < p).image fun i => ((0 : Fin (n+1)), i.succ)) ∪
      ((univ.filter fun q : Fin n × Fin n => q.1 < q.2 ∧ τ q.2 < τ q.1).image
        fun q => (q.1.succ, q.2.succ)) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq, Prod.exists]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [glue_zero, glue_succ, Fin.succ_ne_zero]
    · simp [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    · simp [glue_succ, (Fin.succ_ne_zero _).symm, Fin.succAbove_lt_succAbove_iff]
  unfold inv
  rw [h1, card_union_of_disjoint, card_image_of_injective _ (fun i j h => by simpa using h),
    card_image_of_injective _ (fun q r h => by simpa [Prod.ext_iff] using h)]
  · congr 1
    have h2 : #(univ.filter fun i : Fin n => p.succAbove (τ i) < p) = #(univ.filter fun i : Fin n => p.succAbove i < p) :=
      card_bij (fun i _ => τ i) (by simp) (fun i _ j _ h => τ.injective h) (fun j hj => ⟨τ.symm j, by simpa using hj, by simp⟩)
    have h3 : (univ.filter fun i : Fin n => p.succAbove i < p).image p.succAbove = Iio p := by
      ext j
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_Iio]
      constructor
      · rintro ⟨i, h, rfl⟩; exact h
      · intro h
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h.ne
        exact ⟨i, h, rfl⟩
    rw [h2, ← card_image_of_injective _ (Fin.succAbove_right_injective (p := p)), h3, Fin.card_Iio]
  · rw [disjoint_left]
    simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and, Prod.forall]
    rintro _ _ ⟨i, _, h⟩ a b _ h'
    rw [← h] at h'; exact absurd (Prod.ext_iff.mp h').1 (Fin.succ_ne_zero _)

lemma glue_surj {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : ∃ p τ, glue p τ = σ := by
  have h : ∀ i : Fin n, ∃ j, (σ 0).succAbove j = σ i.succ := fun i =>
    Fin.exists_succAbove_eq (fun e => Fin.succ_ne_zero i (σ.injective e))
  choose g hg using h
  have hinj : Function.Injective g := fun i j e => by
    have : σ i.succ = σ j.succ := by rw [← hg, ← hg, e]
    exact Fin.succ_injective _ (σ.injective this)
  refine ⟨σ 0, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), ?_⟩
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [glue_zero]
  · rw [glue_succ, Equiv.ofBijective_apply, hg]

lemma glue_inj {n : ℕ} {p p' : Fin (n+1)} {τ τ' : Equiv.Perm (Fin n)} (h : glue p τ = glue p' τ') : p = p' ∧ τ = τ' := by
  have h0 : p = p' := by have := congrArg (fun σ : Equiv.Perm (Fin (n+1)) => σ 0) h; simpa [glue_zero] using this
  subst h0
  refine ⟨rfl, Equiv.ext fun i => ?_⟩
  have := congrArg (fun σ : Equiv.Perm (Fin (n+1)) => σ i.succ) h
  simp only [glue_succ] at this; exact Fin.succAbove_right_injective this

/-- `I_n(k)` for integer `k`, zero for negative `k` -/
def J (n : ℕ) (k : ℤ) : ℤ := #{σ : Equiv.Perm (Fin n) | (inv σ : ℤ) = k}

lemma J_nat (n k : ℕ) : J n k = I n k := by simp [J, I]
lemma J_neg (n : ℕ) {k : ℤ} (h : k < 0) : J n k = 0 := by
  unfold J; rw [filter_eq_empty_iff.mpr]; · rfl
  · intro σ _ e; omega

lemma J_sum (n : ℕ) (k : ℤ) : J (n+1) k = ∑ j ∈ range (n+1), J n (k-j) := by
  unfold J
  rw [← Fin.sum_univ_eq_sum_range (fun j => ((#{σ : Equiv.Perm (Fin n) | (inv σ : ℤ) = k-j} : ℕ) : ℤ)), ← Nat.cast_sum]
  congr 1
  rw [← card_sigma]
  symm
  apply card_bij (fun q _ => glue q.1 q.2)
  · rintro ⟨p, τ⟩ h
    simp only [mem_sigma, mem_univ, true_and, mem_filter] at h ⊢
    rw [inv_glue]; push_cast; omega
  · rintro ⟨p, τ⟩ _ ⟨p', τ'⟩ _ h
    obtain ⟨h1, h2⟩ := glue_inj h; subst h1; subst h2; rfl
  · intro σ h
    obtain ⟨p, τ, rfl⟩ := glue_surj σ
    simp only [mem_filter, mem_univ, true_and] at h
    rw [inv_glue] at h; push_cast at h
    exact ⟨⟨p, τ⟩, by simp only [mem_sigma, mem_univ, true_and, mem_filter]; omega, rfl⟩

lemma J_rec (n : ℕ) (k : ℤ) : J (n+1) k = J (n+1) (k-1) + J n k - J n (k-(n+1)) := by
  rw [J_sum, J_sum, sum_range_succ', sum_range_succ (fun j => J n (k-1-(j:ℤ)))]
  have : ∀ j ∈ range n, J n (k - ((j+1:ℕ):ℤ)) = J n (k-1-j) := fun j _ => by congr 1; push_cast; ring
  rw [sum_congr rfl this]; push_cast
  rw [show k-1-(n:ℤ) = k-(n+1) by ring, sub_zero]; ring

lemma J_zero_row (k : ℤ) : J 0 k = if k = 0 then 1 else 0 := by
  unfold J inv; split_ifs with h
  · subst h; simp
  · rw [filter_eq_empty_iff.mpr]; · rfl
    · intro σ _ e; apply h; rw [← e]; simp

lemma J_col_zero (n : ℕ) : J n 0 = 1 := by
  induction n with
  | zero => simp [J_zero_row]
  | succ n ih => rw [J_rec, J_neg _ (by norm_num : (0:ℤ)-1 < 0), J_neg n (by omega : (0:ℤ)-(n+1) < 0), ih]; ring

/-! ### Generating functions -/

open PowerSeries

/-- `S_j(x) = Σ_n I_n(n-j) xⁿ` for an integer `j` -/
noncomputable def S (j : ℤ) : ℚ⟦X⟧ := mk fun n => (J n (n-j) : ℚ)

/-- the Catalan series -/
noncomputable def Cat : ℚ⟦X⟧ := mk fun n => (catalan n : ℚ)

lemma cat_eq : Cat = 1 + X * Cat^2 := by
  ext n
  rcases n with _ | n
  · simp [Cat]
  · rw [map_add, coeff_succ_X_mul, sq, coeff_mul]
    simp only [Cat, coeff_mk, coeff_one, catalan_succ']
    push_cast; simp

/-- `D = 1 - xC = 1/C` -/
noncomputable def D : ℚ⟦X⟧ := 1 - X * Cat

lemma cat_mul_D : Cat * D = 1 := by unfold D; linear_combination cat_eq
lemma cat_inv : Cat⁻¹ = D := by
  have h : constantCoeff Cat ≠ 0 := by simp [Cat]
  rw [PowerSeries.inv_eq_iff_mul_eq_one h, mul_comm]; exact cat_mul_D
lemma D_rec : D^2 = D - X := by
  have h1 := cat_mul_D
  have h2 : (1 - D) = X * Cat := by unfold D; ring
  linear_combination (-X) * h1 + (-D) * h2

/-- `W_i(x) = Σ_n I_n(i) xⁿ` -/
noncomputable def W (i : ℤ) : ℚ⟦X⟧ := mk fun n => (J n i : ℚ)

/-- the recurrence, summed along a diagonal -/
lemma S_rec (i : ℤ) : S (-i) = S (-(i-1)) + X * S (-(i+1)) - X * W i + C ((J 0 i - J 0 (i-1) : ℤ) : ℚ) := by
  ext n
  rcases n with _ | n
  · simp [S]
  · rw [map_add, map_sub, map_add, coeff_succ_X_mul, coeff_succ_X_mul]
    simp only [S, W, coeff_mk, coeff_C, Nat.succ_ne_zero, if_false, add_zero]
    have := J_rec n (((n+1:ℕ):ℤ) - -i)
    rw [show ((n+1:ℕ):ℤ) - -i - 1 = ((n+1:ℕ):ℤ) - -(i-1) by ring, show ((n+1:ℕ):ℤ) - -i - (n+1) = i by push_cast; ring] at this
    rw [show ((n:ℤ) - -(i+1)) = ((n+1:ℕ):ℤ) - -i by push_cast; ring]
    exact_mod_cast this

lemma S_dvd (j : ℕ) : (X:ℚ⟦X⟧)^j ∣ S j := by
  rw [X_pow_dvd_iff]
  intro m hm; simp only [S, coeff_mk]; rw [J_neg _ (by omega)]; simp

/-- the paper's Theorem 3 for `j = 1`: `S_1 = x C S_0` -/
lemma S_one : S 1 = X * Cat * S 0 := by
  have hrec : ∀ j : ℕ, S (j+1) = S (j+2) + X * S j := by
    intro j
    have h := S_rec (-(j+1:ℤ))
    rw [show W (-(j+1:ℤ)) = 0 by ext n; simp only [W, coeff_mk]; rw [J_neg _ (by omega)]; simp,
      J_neg 0 (by omega : -(j+1:ℤ) < 0), J_neg 0 (by omega : -(j+1:ℤ)-1 < 0)] at h
    rw [show -(-(j+1:ℤ)) = j+1 by ring, show -(-(j+1:ℤ)-1) = j+2 by ring, show -(-(j+1:ℤ)+1) = j by ring] at h
    simpa using h
  have hx : X = (X * Cat) * D := by rw [mul_assoc, cat_mul_D, mul_one]
  have key : ∀ j : ℕ, S (j+1) - X * Cat * S j = D^j * (S 1 - X * Cat * S 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hrec j
      have h2 : D = 1 - X * Cat := rfl
      push_cast
      rw [show ((j:ℤ)+1+1) = j+2 by ring, pow_succ]
      linear_combination (-1) * h1 + D * ih - S j * hx - S (j+1) * h2
  have hD : IsUnit D := IsUnit.of_mul_eq_one Cat (by rw [mul_comm]; exact cat_mul_D)
  have hdvd : ∀ j : ℕ, (X:ℚ⟦X⟧)^j ∣ S 1 - X * Cat * S 0 := by
    intro j
    have h1 : (X:ℚ⟦X⟧)^j ∣ S (j+1) - X * Cat * S j := by
      apply dvd_sub
      · have := S_dvd (j+1); push_cast at this; exact (pow_dvd_pow X (Nat.le_succ j)).trans this
      · exact (S_dvd j).mul_left _
    rw [key j] at h1
    exact ((hD.pow j).dvd_mul_left).mp h1
  have : S 1 - X * Cat * S 0 = 0 := by
    ext n
    have := X_pow_dvd_iff.mp (hdvd (n+1)) n (Nat.lt_succ_self n); simpa using this
  exact sub_eq_zero.mp this

/-! ### The polynomials -/

noncomputable section
open Polynomial (natDegree)

/-- correction polynomial for column `i` -/
def T (i : ℕ) : Polynomial ℤ :=
  Polynomial.C (J 0 ((i:ℤ)-1) - J 0 i) + ∑ n ∈ range i, Polynomial.C (J n ((i:ℤ)-n-1)) * Polynomial.X^(n+1)

/-- numerator of `W_i` -/
def Nm : ℕ → Polynomial ℤ
  | 0 => 1
  | i+1 => Nm i - (1 - Polynomial.X)^(i+1) * T (i+1)

/-- the polynomials of the conjecture -/
def P : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 2 * Polynomial.X - 1
  | i+2 => (1 - Polynomial.X) * P (i+1) - Polynomial.X * (1 - Polynomial.X)^2 * P i + Polynomial.X^(i+2) * Nm (i+1)
      - Polynomial.C (J 0 (i+1:ℤ) - J 0 (i:ℤ)) * Polynomial.X^(i+1) * (1 - Polynomial.X)^(i+2)

lemma deg_one_sub (k : ℕ) : natDegree ((1 - Polynomial.X : Polynomial ℤ)^k) = k := by
  rw [Polynomial.natDegree_pow, show (1 - Polynomial.X : Polynomial ℤ) = -(Polynomial.X - Polynomial.C 1) by simp,
    Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C, mul_one]

lemma one_sub_ne : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := fun h => by
  have := deg_one_sub 1; rw [pow_one, h] at this; simp at this

lemma deg_T (i : ℕ) : natDegree (T (i+1)) = i+1 := by
  unfold T
  rw [sum_range_succ, show (((i+1:ℕ):ℤ)-i-1) = 0 by push_cast; ring, J_col_zero, map_one, one_mul, ← add_assoc]
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.natDegree_X_pow, Nat.lt_succ_iff]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _) ?_)
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  have := mem_range.mp hn
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma deg_Nm (i : ℕ) : natDegree (Nm i) = 2*i := by
  induction i with
  | zero => simp [Nm]
  | succ i ih =>
    have hT : T (i+1) ≠ 0 := fun h => by have := deg_T i; rw [h] at this; simp at this
    have h : natDegree ((1 - Polynomial.X : Polynomial ℤ)^(i+1) * T (i+1)) = 2*(i+1) := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ one_sub_ne) hT, deg_one_sub, deg_T]; ring
    rw [Nm, Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by rw [h, ih]; omega), h]

lemma deg_P (i : ℕ) : natDegree (P (i+1)) = 3*(i+1) - 2 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · show natDegree (2 * Polynomial.X - 1 : Polynomial ℤ) = 1
      compute_degree!
    · rw [P]
      have hN : Nm (i+1) ≠ 0 := fun h => by have := deg_Nm (i+1); rw [h] at this; simp at this
      have h3 : natDegree (Polynomial.X^(i+2) * Nm (i+1)) = 3*i+4 := by
        rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hN, Polynomial.natDegree_X_pow, deg_Nm]; ring
      have h1 : natDegree ((1 - Polynomial.X) * P (i+1)) ≤ 3*i+2 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        have := deg_one_sub 1; rw [pow_one] at this; rw [this, ih i (by omega)]; omega
      have h2 : natDegree (Polynomial.X * (1 - Polynomial.X)^2 * P i) ≤ 3*i+3 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        have a1 : natDegree (Polynomial.X * (1 - Polynomial.X : Polynomial ℤ)^2) ≤ 3 := by
          refine Polynomial.natDegree_mul_le.trans ?_; rw [deg_one_sub, Polynomial.natDegree_X]
        have a2 : natDegree (P i) ≤ 3*i := by
          rcases i with _ | i
          · simp [P]
          · rw [ih i (by omega)]; omega
        omega
      have h4 : natDegree (Polynomial.C (J 0 (i+1:ℤ) - J 0 (i:ℤ)) * Polynomial.X^(i+1) * (1 - Polynomial.X)^(i+2)) ≤ 3*i+3 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        have := Polynomial.natDegree_C_mul_X_pow_le (J 0 (i+1:ℤ) - J 0 (i:ℤ)) (i+1)
        rw [deg_one_sub]; omega
      have h12 : natDegree ((1 - Polynomial.X) * P (i+1) - Polynomial.X * (1 - Polynomial.X)^2 * P i) < 3*i+4 :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (by omega)
      have h123 : natDegree ((1 - Polynomial.X) * P (i+1) - Polynomial.X * (1 - Polynomial.X)^2 * P i + Polynomial.X^(i+2) * Nm (i+1)) = 3*i+4 := by
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [h3]; exact h12), h3]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [h123]; omega), h123]; omega

/-- integer polynomials as rational power series -/
def ι (p : Polynomial ℤ) : ℚ⟦X⟧ := ((p.map (Int.castRingHom ℚ) : Polynomial ℚ) : ℚ⟦X⟧)

lemma ι_add (p q) : ι (p+q) = ι p + ι q := by simp [ι]
lemma ι_sub (p q) : ι (p-q) = ι p - ι q := by simp [ι]
lemma ι_mul (p q) : ι (p*q) = ι p * ι q := by simp [ι]
lemma ι_pow (p) (k : ℕ) : ι (p^k) = ι p ^ k := by simp [ι]
lemma ι_X : ι Polynomial.X = X := by simp [ι]
lemma ι_one : ι 1 = 1 := by simp [ι]

lemma coeff_ι (p : Polynomial ℤ) (n : ℕ) : coeff n (ι p) = (p.coeff n : ℚ) := by simp [ι]
lemma ι_C (a : ℤ) : ι (Polynomial.C a) = C (a:ℚ) := by
  ext n; rw [coeff_ι, Polynomial.coeff_C, coeff_C]; split_ifs <;> simp

lemma coeff_T_succ (i n : ℕ) : (T i).coeff (n+1) = if n < i then J n ((i:ℤ)-n-1) else 0 := by
  unfold T
  rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, add_left_inj]
  rw [sum_ite_eq]; simp

lemma coeff_T_zero (i : ℕ) : (T i).coeff 0 = J 0 ((i:ℤ)-1) - J 0 i := by
  unfold T
  rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_C_mul_X_pow]

lemma W_rec (i : ℕ) : (1 - X) * W i = W ((i:ℤ)-1) - ι (T i) := by
  ext n
  rw [sub_mul, one_mul, map_sub, map_sub, coeff_ι]
  rcases n with _ | n
  · rw [coeff_T_zero]; simp [W]
  · rw [coeff_succ_X_mul, coeff_T_succ]
    simp only [W, coeff_mk]
    have h := J_rec n i
    split_ifs with h'
    · rw [show (i:ℤ)-n-1 = i-(n+1) by ring]
      have : (J (n+1) i : ℚ) = J (n+1) ((i:ℤ)-1) + J n i - J n ((i:ℤ)-(n+1)) := by exact_mod_cast h
      rw [this]; ring
    · rw [J_neg n (by omega : (i:ℤ)-(n+1) < 0)] at h
      have : (J (n+1) i : ℚ) = J (n+1) ((i:ℤ)-1) + J n i := by rw [h]; push_cast; ring
      rw [this]; push_cast; ring

lemma W_eq (i : ℕ) : (1 - X)^(i+1) * W i = ι (Nm i) := by
  induction i with
  | zero =>
    have h := W_rec 0
    have h1 : W (((0:ℕ):ℤ)-1) = 0 := by ext n; simp only [W, coeff_mk]; rw [J_neg _ (by norm_num)]; simp
    have h2 : T 0 = -1 := by unfold T; simp [J_zero_row]
    rw [zero_add, pow_one, h, h1, h2]; simp [ι, Nm]
  | succ i ih =>
    have h := W_rec (i+1)
    rw [show (((i+1:ℕ):ℤ)-1) = i by push_cast; ring] at h
    rw [pow_succ, mul_assoc, h, mul_sub, ih, Nm, ι_sub, ι_mul, ι_pow, ι_sub, ι_one, ι_X]

/-- the identity of the conjecture, without inverses -/
lemma main (i : ℕ) : (1 - X)^i * (X^i * S (-i) - S 0 * D^i) = ι (P i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | _ | i
    · simp [P, ι]
    · have h := S_rec 0
      have h1 := S_one
      have hW := W_eq 0
      simp only [J_zero_row] at h
      norm_num at h hW
      have e : ι (P 1) = 2 * X - 1 := by
        rw [show P 1 = Polynomial.C 2 * Polynomial.X - 1 from rfl, ι_sub, ι_mul, ι_C, ι_X, ι_one]
        rw [show (C ((2:ℤ):ℚ) : ℚ⟦X⟧) = 2 by rw [Int.cast_ofNat]; exact map_ofNat C 2]
      have e2 : ι (Nm 0) = 1 := by simp [Nm, ι]
      rw [e2] at hW
      have h2 : D = 1 - X * Cat := rfl
      rw [show ((0+1:ℕ):ℤ) = 1 by norm_num, show P (0+1) = P 1 from rfl, e, zero_add, pow_one, pow_one, pow_one, h2]
      linear_combination (-(1-X)) * h + (-(1-X)) * h1 + X * hW
    · have h := S_rec (i+1)
      have i1 := ih (i+1) (by omega)
      have i0 := ih i (by omega)
      have hW := W_eq (i+1)
      push_cast at h i1 hW ⊢
      rw [show ((i:ℤ)+1-1) = i by ring] at h
      rw [show ((i:ℤ)+1+1) = i+2 by ring] at h ⊢
      rw [P, ι_sub, ι_add, ι_sub, ι_mul, ι_mul, ι_mul, ι_mul, ι_mul, ι_mul, ι_pow, ι_pow, ι_pow, ι_pow, ι_sub, ι_one, ι_X, ι_C,
        ← i1, ← i0, ← hW]
      push_cast
      rw [show D^(i+1+1) = D^i * D^2 by ring, D_rec]
      push_cast at h
      linear_combination (-(1-X)^(i+2) * X^(i+1)) * h

/-- **Conjecture 15.** For every `i ≥ 1` there is a polynomial `P_i` with integer coefficients, of degree `3i - 2`,
such that `xⁱ S_{-i}(x) = S_0(x) C(x)^{-i} + P_i(x)/(1-x)ⁱ`. -/
theorem conjecture_15 (i : ℕ) (hi : 1 ≤ i) : ∃ P : Polynomial ℤ, P.natDegree = 3*i - 2 ∧
    (X:ℚ⟦X⟧)^i * S (-i) = S 0 * (Cat⁻¹)^i + ι P * ((1 - X : ℚ⟦X⟧)⁻¹)^i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  refine ⟨P (j+1), deg_P j, ?_⟩
  have h : ((1 - X : ℚ⟦X⟧)⁻¹) * (1 - X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
  rw [← main, cat_inv]
  have h2 : ((1 - X : ℚ⟦X⟧)⁻¹)^(j+1) * (1 - X)^(j+1) = 1 := by rw [← mul_pow, h, one_pow]
  linear_combination (-(X^(j+1) * S (-((j+1:ℕ):ℤ)) - S 0 * D^(j+1))) * h2

/-- `S_{-i}` is the series `Σ_n I_n(n+i) xⁿ` and `S_0` is `Σ_n I_n(n) xⁿ` -/
theorem S_coeff (i n : ℕ) : coeff n (S (-i)) = (I n (n+i) : ℚ) := by
  simp only [S, coeff_mk]
  rw [show ((n:ℤ) - -(i:ℤ)) = ((n+i:ℕ):ℤ) by push_cast; ring, J_nat]; simp

end

end FewInversions

#print axioms FewInversions.conjecture_15
#print axioms FewInversions.S_coeff
