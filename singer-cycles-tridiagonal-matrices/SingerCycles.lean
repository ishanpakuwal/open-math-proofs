import Mathlib
open Matrix Polynomial
namespace SingerCycles

/-- The matrix `E_n`: tridiagonal with all entries 1, except that the bottom right entry is 2. -/
def E (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R := fun i j =>
  if i = j then (if i.val + 1 = n then 2 else 1)
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- The matrix `O_n`: tridiagonal with all entries 1, except that the entry `(n, n-1)` is 2. -/
def O (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R := fun i j =>
  if i = j then 1 else if i.val + 1 = j.val then 1
  else if j.val + 1 = i.val then (if i.val + 1 = n then 2 else 1) else 0

/-! ### Elements of order `q^n - 1` -/

section Singer
variable {F : Type*} [Field F] [Fintype F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}

lemma isUnit_of_order (hn : 0 < n) (h : orderOf A = Fintype.card F ^ n - 1) : IsUnit A := by
  have h1 : 1 < Fintype.card F ^ n := Nat.one_lt_pow hn.ne' Fintype.one_lt_card
  have : 0 < orderOf A := by omega
  exact (orderOf_pos_iff.mp this).isUnit

lemma aeval_sum (p : F[X]) (d : ℕ) (hd : p.degree < d) :
    aeval A p = ∑ i : Fin d, p.coeff i • A ^ i.val := by
  have h1 : p = ∑ i ∈ Finset.range d, C (p.coeff i) * X ^ i := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact p.as_sum_range_C_mul_X_pow' (by rwa [natDegree_lt_iff_degree_lt hp])
  conv_lhs => rw [h1]
  rw [map_sum, ← Fin.sum_univ_eq_sum_range (fun i => aeval A (C (p.coeff i) * X ^ i))]
  simp [Algebra.smul_def]

/-- A nonzero polynomial that kills an element of order `q^n - 1` has degree at least `n`; and
every polynomial in such an element is 0 or a power of it. -/
lemma key (hn : 0 < n) (h : orderOf A = Fintype.card F ^ n - 1) :
    (∀ f : F[X], f ≠ 0 → aeval A f = 0 → n ≤ f.natDegree) ∧
    (∀ p : F[X], aeval A p = 0 ∨ ∃ i, aeval A p = A ^ i) := by
  classical
  have h1 : 1 < Fintype.card F ^ n := Nat.one_lt_pow hn.ne' Fintype.one_lt_card
  have hu := isUnit_of_order hn h
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let P : Finset (Matrix (Fin n) (Fin n) F) := insert 0 ((Finset.range (orderOf A)).image (A ^ ·))
  have hP : P.card = Fintype.card F ^ n := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_range]
    · omega
    · intro i hi j hj e
      exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) e
    · intro h0
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0
      exact not_isUnit_zero (hi ▸ hu.pow i)
  let R : (d : ℕ) → Finset (Matrix (Fin n) (Fin n) F) := fun d =>
    Finset.univ.image fun c : Fin d → F => ∑ i, c i • A ^ i.val
  have hR : ∀ d, (R d).card ≤ Fintype.card F ^ d := by
    intro d
    refine Finset.card_image_le.trans ?_
    simp
  have hmem : ∀ f : F[X], f ≠ 0 → aeval A f = 0 → ∀ p : F[X], aeval A p ∈ R f.natDegree := by
    intro f hf hfA p
    have e : aeval A p = aeval A (p % f) := by
      conv_lhs => rw [← EuclideanDomain.div_add_mod p f]
      simp [hfA]
    rw [e, aeval_sum (p % f) f.natDegree (by rw [← degree_eq_natDegree hf]; exact EuclideanDomain.mod_lt p hf)]
    exact Finset.mem_image.mpr ⟨fun i => (p % f).coeff i, Finset.mem_univ _, rfl⟩
  have hPR : ∀ f : F[X], f ≠ 0 → aeval A f = 0 → P ⊆ R f.natDegree := by
    intro f hf hfA x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa using hmem f hf hfA 0
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      simpa using hmem f hf hfA (X ^ i)
  constructor
  · intro f hf hfA
    have h2 := (Finset.card_le_card (hPR f hf hfA)).trans (hR _)
    rw [hP] at h2
    exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h2
  · intro p
    have hc0 : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
    have hcA : aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
    have hd : A.charpoly.natDegree = n := by rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have e : P = R A.charpoly.natDegree :=
      Finset.eq_of_subset_of_card_le (hPR _ hc0 hcA) (by rw [hP]; exact (hR _).trans (by rw [hd]))
    have := hmem _ hc0 hcA p
    rw [← e] at this
    rcases Finset.mem_insert.mp this with h3 | h3
    · exact Or.inl h3
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h3
      exact Or.inr ⟨i, hi.symm⟩

/-- An element of order `q^n - 1` has no proper invariant subspace. -/
lemma no_invariant (hn : 0 < n) (h : orderOf A = Fintype.card F ^ n - 1)
    (W : Submodule F (Fin n → F)) (hW : ∀ w ∈ W, A *ᵥ w ∈ W) (h0 : W ≠ ⊥) : W = ⊤ := by
  classical
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).mp h0
  obtain ⟨k1, k2⟩ := key hn h
  have hu := isUnit_of_order hn h
  let φ : (Fin n → F) → (Fin n → F) := fun c => (∑ i, c i • A ^ i.val) *ᵥ w
  have hinj : Function.Injective φ := by
    intro c d hcd
    have h1 : (∑ i, (c i - d i) • A ^ i.val) *ᵥ w = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, sub_mulVec]
      exact sub_eq_zero.mpr hcd
    let p : F[X] := ∑ i : Fin n, C (c i - d i) * X ^ i.val
    have hp : aeval A p = ∑ i, (c i - d i) • A ^ i.val := by simp [p, Algebra.smul_def]
    have hdeg : p.degree < n := by
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_)
      intro i _
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2)
    have hp0 : p = 0 := by
      by_contra hne
      rcases k2 p with h2 | ⟨i, h2⟩
      · have := k1 p hne h2
        have := (natDegree_lt_iff_degree_lt hne).mpr hdeg
        omega
      · rw [← hp, h2] at h1
        apply hw0
        have hui := (hu.pow i)
        obtain ⟨u, hu'⟩ := hui
        have := congrArg (fun v => (↑u⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ v) h1
        simpa [← hu', mulVec_mulVec] using this
    funext j
    have := congrArg (fun q : F[X] => q.coeff j.val) hp0
    simp only [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero, mul_ite, mul_one, mul_zero] at this
    rw [Finset.sum_eq_single j] at this
    · simpa [sub_eq_zero] using this
    · intro b _ hb; rw [if_neg fun e => hb (Fin.ext e.symm)]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  have hsurj := Finite.surjective_of_injective hinj
  have hpow : ∀ i : ℕ, A ^ i *ᵥ w ∈ W := by
    intro i
    induction i with
    | zero => simpa using hw
    | succ i ih => rw [pow_succ', ← mulVec_mulVec]; exact hW _ ih
  rw [eq_top_iff]
  intro v _
  obtain ⟨c, rfl⟩ := hsurj v
  simp only [φ, sum_mulVec, smul_mulVec]
  exact W.sum_mem fun i _ => W.smul_mem _ (hpow i)

/-- The determinant of an element of order `q^n - 1` generates the multiplicative group of `F`. -/
lemma det_generates (hn : 0 < n) (h : orderOf A = Fintype.card F ^ n - 1) (c : F) (hc : c ≠ 0) :
    ∃ i : ℕ, c = A.det ^ i := by
  classical
  obtain ⟨k1, k2⟩ := key hn h
  set χ := A.charpoly with hχ
  have hm : χ.Monic := A.charpoly_monic
  have hcA : aeval A χ = 0 := Matrix.aeval_self_charpoly A
  have hd : χ.natDegree = n := by rw [hχ, A.charpoly_natDegree_eq_dim, Fintype.card_fin]
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hu := isUnit_of_order hn h
  have hirr : Irreducible χ := by
    refine ⟨fun hun => ?_, fun f g hfg => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hun; omega
    · have hf0 : f ≠ 0 := by rintro rfl; exact hm.ne_zero (by rw [hfg, zero_mul])
      have hg0 : g ≠ 0 := by rintro rfl; exact hm.ne_zero (by rw [hfg, mul_zero])
      have hdeg : f.natDegree + g.natDegree = n := by rw [← natDegree_mul hf0 hg0, ← hfg, hd]
      have hz : aeval A f * aeval A g = 0 := by rw [← map_mul, ← hfg, hcA]
      rcases k2 f with h1 | ⟨i, h1⟩
      · right
        have := k1 f hf0 h1
        exact (isUnit_iff_degree_eq_zero).mpr (by rw [degree_eq_natDegree hg0]; norm_cast; omega)
      · left
        rw [h1] at hz
        have h2 : aeval A g = 0 := (hu.pow i).mul_right_eq_zero.mp hz
        have := k1 g hg0 h2
        exact (isUnit_iff_degree_eq_zero).mpr (by rw [degree_eq_natDegree hf0]; norm_cast; omega)
  haveI : Fact (Irreducible χ) := ⟨hirr⟩
  let K := AdjoinRoot χ
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  haveI : Module.Finite F K := pb.finite
  haveI : Finite K := Module.finite_of_finite F
  obtain ⟨x, hx⟩ := FiniteField.norm_surjective F K c
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have hdvd : ∀ f : F[X], aeval A f = 0 → χ ∣ f := by
    intro f hf
    rw [← EuclideanDomain.mod_eq_zero]
    by_contra hne
    have e : aeval A (f % χ) = 0 := by
      have := congrArg (aeval A) (EuclideanDomain.div_add_mod f χ)
      rw [map_add, map_mul, hcA, zero_mul, zero_add, hf] at this
      exact this
    have h1 := k1 _ hne e
    have h2 := natDegree_lt_natDegree hne (EuclideanDomain.mod_lt f hm.ne_zero)
    omega
  have hnorm : Algebra.norm F (AdjoinRoot.root χ) = A.det := by
    have h1 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    have h2 : pb.gen = AdjoinRoot.root χ := AdjoinRoot.powerBasis_gen hm.ne_zero
    have h3 : pb.dim = n := by rw [AdjoinRoot.powerBasis_dim hm.ne_zero, hd]
    have h4 : minpoly F (AdjoinRoot.root χ) = χ := by
      rw [AdjoinRoot.minpoly_root hm.ne_zero, hm.leadingCoeff]; simp
    rw [h2, h3, h4] at h1
    rw [h1, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  rcases k2 p with h1 | ⟨i, h1⟩
  · exfalso
    rw [AdjoinRoot.mk_eq_zero.mpr (hdvd p h1), Algebra.norm_zero] at hx
    exact hc hx.symm
  · refine ⟨i, ?_⟩
    have : AdjoinRoot.mk χ p = AdjoinRoot.root χ ^ i := by
      rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_mk]
      apply hdvd; rw [map_sub, h1]; simp
    rw [← hx, this, map_pow, hnorm]

lemma card_le_three (hn : 0 < n) (h : orderOf A = Fintype.card F ^ n - 1) (hd : A.det = 1 ∨ A.det = -1) :
    Fintype.card F = 2 ∨ Fintype.card F = 3 := by
  classical
  have h1 : (Finset.univ : Finset F) ⊆ {0, 1, -1} := by
    intro c _
    by_cases hc : c = 0
    · simp [hc]
    · obtain ⟨i, rfl⟩ := det_generates hn h c hc
      rcases hd with hd | hd <;> rw [hd]
      · simp
      · rcases neg_one_pow_eq_or F i with h2 | h2 <;> simp [h2]
  have h2 := (Finset.card_le_card h1).trans Finset.card_le_three
  rw [Finset.card_univ] at h2
  have := Fintype.one_lt_card (α := F)
  omega

end Singer

/-! ### Folding: invariant subspaces -/

section Folding
variable {F : Type*} [Field F]

/-- Sequences that vanish at 0, are antisymmetric about 0 and symmetric about `M/2`. -/
def Seq (F : Type*) [Field F] (M : ℤ) : Submodule F (ℤ → F) where
  carrier := {x | x 0 = 0 ∧ (∀ i, x (-i) = - x i) ∧ ∀ i, x (M - i) = x i}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    refine ⟨by simp [h1, h4], fun i => ?_, fun i => ?_⟩
    · simp only [Pi.add_apply, h2, h5]; ring
    · simp only [Pi.add_apply, h3, h6]
  smul_mem' := by
    rintro c x ⟨h1, h2, h3⟩
    refine ⟨by simp [h1], fun i => ?_, fun i => ?_⟩
    · simp [h2]
    · simp [h3]

lemma Seq_shift {M : ℤ} {x : ℤ → F} (hx : x ∈ Seq F M) (i : ℤ) (s : ℕ) : x (2 * s * M + i) = x i := by
  obtain ⟨_, h2, h3⟩ := hx
  have h4 : ∀ i, x (M + i) = - x i := fun i => by rw [← h2 i, ← h3 (-i)]; congr 1; ring
  induction s with
  | zero => simp
  | succ s ih =>
    have : 2 * ((s + 1 : ℕ) : ℤ) * M + i = M + (M + (2 * s * M + i)) := by push_cast; ring
    rw [this, h4, h4, neg_neg, ih]

/-- The symmetry about `N/2` when `N` is an odd multiple of `M`. -/
lemma Seq_sym {M N : ℤ} {s : ℕ} (hN : N = (2 * s + 1) * M) {x : ℤ → F} (hx : x ∈ Seq F M) (i : ℤ) :
    x (N - i) = x i := by
  rw [show N - i = 2 * s * M + (M - i) by rw [hN]; ring, Seq_shift hx, hx.2.2]

lemma Seq_T {M : ℤ} {x : ℤ → F} (hx : x ∈ Seq F M) : (fun i => x (i - 1) + x i + x (i + 1)) ∈ Seq F M := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · have := h2 1
    simp only [zero_sub, zero_add, h1, this]; ring
  · simp only []
    rw [show -i - 1 = -(i + 1) by ring, show -i + 1 = -(i - 1) by ring, h2, h2, h2]; ring
  · simp only []
    rw [show M - i - 1 = M - (i + 1) by ring, show M - i + 1 = M - (i - 1) by ring, h3, h3, h3]; ring

open Classical in
/-- An explicit nonzero member of `Seq F M`. -/
noncomputable def g (F : Type*) [Field F] (M i : ℤ) : F :=
  (if 2 * M ∣ i - 1 then 1 else 0) + (if 2 * M ∣ i - (M - 1) then 1 else 0)
    - (if 2 * M ∣ i + 1 then 1 else 0) - (if 2 * M ∣ i + (M - 1) then 1 else 0)

lemma g_mem (M : ℤ) : g F M ∈ Seq F M := by
  have n1 : ∀ a b : ℤ, a = -b → ((2 * M ∣ a) ↔ (2 * M ∣ b)) := by rintro a b rfl; exact dvd_neg
  have n2 : ∀ a b : ℤ, a = -b + 2 * M → ((2 * M ∣ a) ↔ (2 * M ∣ b)) := by
    rintro a b rfl; rw [Int.dvd_add_left (dvd_refl _), dvd_neg]
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · simp only [g]
    simp only [n1 (0 - 1) (0 + 1) (by ring), n1 (0 - (M - 1)) (0 + (M - 1)) (by ring)]; ring
  · simp only [g]
    simp only [n1 (-i - 1) (i + 1) (by ring), n1 (-i - (M - 1)) (i + (M - 1)) (by ring),
      n1 (-i + 1) (i - 1) (by ring), n1 (-i + (M - 1)) (i - (M - 1)) (by ring)]; ring
  · simp only [g]
    simp only [n1 (M - i - 1) (i - (M - 1)) (by ring), n1 (M - i - (M - 1)) (i - 1) (by ring),
      n2 (M - i + 1) (i + (M - 1)) (by ring), n2 (M - i + (M - 1)) (i + 1) (by ring)]; ring

lemma g_one {M : ℤ} (hM : 2 ≤ M) (h2 : 3 ≤ M ∨ (2 : F) ≠ 0) : g F M 1 ≠ 0 := by
  have nd : ∀ a : ℤ, a ≠ 0 → |a| < 2 * M → ¬ (2 * M ∣ a) := fun a h1 h2 h3 =>
    h1 (Int.eq_zero_of_abs_lt_dvd h3 h2)
  have e2 : ¬ (2 * M ∣ (1 : ℤ) + 1) := nd _ (by norm_num) (by rw [abs_lt]; constructor <;> omega)
  have e3 : ¬ (2 * M ∣ (1 : ℤ) + (M - 1)) := nd _ (by omega) (by rw [abs_lt]; constructor <;> omega)
  by_cases h3 : M = 2
  · subst h3
    have : (2 : F) ≠ 0 := h2.resolve_left (by norm_num)
    simp only [g]
    norm_num
    exact this
  · have e1 : ¬ (2 * M ∣ (1 : ℤ) - (M - 1)) := nd _ (by omega) (by rw [abs_lt]; constructor <;> omega)
    simp only [g, e1, e2, e3, if_false]; simp

/-- Restriction of a sequence to the positions `1, ..., n`. -/
def res (F : Type*) [Field F] (n : ℕ) : (ℤ → F) →ₗ[F] (Fin n → F) where
  toFun x i := x (i.val + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sum_pick {n : ℕ} (v : Fin n → F) (m : ℕ) :
    ∑ j : Fin n, (if j.val = m then v j else 0) = if h : m < n then v ⟨m, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb; rw [if_neg fun e => hb (Fin.ext e)]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · exact Finset.sum_eq_zero fun j _ => if_neg fun e => h (by have := j.2; omega)

lemma tri_mulVec {n : ℕ} (α β : F) (B : Matrix (Fin n) (Fin n) F) (x : ℤ → F) (h0 : x 0 = 0)
    (hB : ∀ i j, B i j = (if j.val = i.val then 1 else 0) + (if j.val = i.val + 1 then 1 else 0)
      + (if j.val + 1 = i.val then 1 else 0)
      + (if i.val + 1 = n then (if j.val = i.val then α else 0) + (if j.val + 1 = i.val then β else 0) else 0))
    (hx : x (n + 1) = α * x n + β * x (n - 1)) :
    B *ᵥ res F n x = res F n (fun i => x (i - 1) + x i + x (i + 1)) := by
  funext i
  have hi := i.2
  have s1 : ∑ j : Fin n, (if j.val = i.val then res F n x j else 0) = x (i.val + 1) := by
    rw [sum_pick, dif_pos hi]; rfl
  have s2 : ∑ j : Fin n, (if j.val = i.val + 1 then res F n x j else 0)
      = if i.val + 1 < n then x (i.val + 2) else 0 := by
    rw [sum_pick]; split_ifs
    · change x _ = _; congr 1
    · rfl
  have s3 : ∑ j : Fin n, (if j.val + 1 = i.val then res F n x j else 0) = x i.val := by
    rcases Nat.eq_zero_or_pos i.val with h | h
    · rw [Finset.sum_eq_zero fun j _ => if_neg (by omega), h]; simp [h0]
    · rw [show (∑ j : Fin n, (if j.val + 1 = i.val then res F n x j else 0))
        = ∑ j : Fin n, (if j.val = i.val - 1 then res F n x j else 0) from
          Finset.sum_congr rfl fun j _ => by
            by_cases hj : j.val = i.val - 1
            · rw [if_pos hj, if_pos (by omega)]
            · rw [if_neg hj, if_neg (by omega)], sum_pick, dif_pos (by omega)]
      change x _ = _; congr 1; push_cast [Nat.cast_sub h]; ring
  have e : (B *ᵥ res F n x) i = (∑ j : Fin n, (if j.val = i.val then res F n x j else 0))
      + (∑ j : Fin n, (if j.val = i.val + 1 then res F n x j else 0))
      + (∑ j : Fin n, (if j.val + 1 = i.val then res F n x j else 0))
      + (if i.val + 1 = n then α * (∑ j : Fin n, (if j.val = i.val then res F n x j else 0))
        + β * (∑ j : Fin n, (if j.val + 1 = i.val then res F n x j else 0)) else 0) := by
    simp only [mulVec, dotProduct, hB]
    by_cases hn : i.val + 1 = n
    · simp only [hn, if_true, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    · simp only [hn, if_false, ← Finset.sum_add_distrib, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  rw [e, s1, s2, s3]
  change _ = x (i.val + 1 - 1) + x (i.val + 1) + x (i.val + 1 + 1)
  rw [show ((i.val : ℤ) + 1 - 1) = i.val by ring, show ((i.val : ℤ) + 1 + 1) = i.val + 2 by ring]
  by_cases hn : i.val + 1 = n
  · rw [if_neg (by omega), if_pos hn]
    have h1 : (n : ℤ) = i.val + 1 := by omega
    rw [h1, show ((i.val : ℤ) + 1 + 1) = i.val + 2 by ring, show ((i.val : ℤ) + 1 - 1) = i.val by ring] at hx
    rw [hx]; ring
  · rw [if_pos (by omega), if_neg hn]; ring

lemma E_mulVec {n : ℕ} {x : ℤ → F} (h0 : x 0 = 0) (hx : x (n + 1) = x n) :
    E F n *ᵥ res F n x = res F n (fun i => x (i - 1) + x i + x (i + 1)) := by
  refine tri_mulVec 1 0 _ x h0 (fun i j => ?_) (by rw [hx]; ring)
  simp only [E, Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

lemma O_mulVec {n : ℕ} {x : ℤ → F} (h0 : x 0 = 0) (hx : x (n + 1) = x (n - 1)) :
    O F n *ᵥ res F n x = res F n (fun i => x (i - 1) + x i + x (i + 1)) := by
  refine tri_mulVec 0 1 _ x h0 (fun i j => ?_) (by rw [hx]; ring)
  simp only [O, Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

/-- If `B` acts on restricted sequences of `Seq F M` as the path matrix, then `B` has a proper
invariant subspace. -/
lemma invariant {n : ℕ} (B : Matrix (Fin n) (Fin n) F) {M : ℕ} (hM : 2 ≤ M) (hMn : M ≤ n)
    (h2 : 3 ≤ M ∨ (2 : F) ≠ 0)
    (hB : ∀ x ∈ Seq F (M : ℤ), B *ᵥ res F n x = res F n (fun i => x (i - 1) + x i + x (i + 1))) :
    ∃ W : Submodule F (Fin n → F), (∀ w ∈ W, B *ᵥ w ∈ W) ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
  refine ⟨(Seq F (M : ℤ)).map (res F n), ?_, ?_, ?_⟩
  · rintro w ⟨x, hx, rfl⟩
    rw [hB x hx]
    exact ⟨_, Seq_T hx, rfl⟩
  · intro h
    have h1 : res F n (g F M) ∈ (Seq F (M : ℤ)).map (res F n) := ⟨_, g_mem _, rfl⟩
    rw [h, Submodule.mem_bot] at h1
    have h3 := congrFun h1 ⟨0, by omega⟩
    refine g_one (F := F) (M := M) (by exact_mod_cast hM) (h2.imp_left fun h => by exact_mod_cast h) ?_
    simpa [res] using h3
  · intro h
    have h1 : (Pi.single ⟨M - 1, by omega⟩ 1 : Fin n → F) ∈ (Seq F (M : ℤ)).map (res F n) := by
      rw [h]; trivial
    obtain ⟨x, hx, he⟩ := h1
    have h3 := congrFun he ⟨M - 1, by omega⟩
    rw [Pi.single_eq_same] at h3
    have h4 : res F n x ⟨M - 1, by omega⟩ = x M := by
      change x _ = _; congr 1; push_cast [Nat.cast_sub (show 1 ≤ M by omega)]; ring
    have h5 := hx.2.2 0
    rw [sub_zero, hx.1] at h5
    rw [h4, h5] at h3
    exact zero_ne_one h3

end Folding

/-! ### Determinants -/

/-- Tridiagonal matrix of ones with the first two entries of the first row replaced. -/
def TT (R : Type*) [CommRing R] (n : ℕ) (a b : R) : Matrix (Fin n) (Fin n) R := fun i j =>
  if j.val = i.val then (if i.val = 0 then a else 1) else if j.val = i.val + 1 then (if i.val = 0 then b else 1)
  else if j.val + 1 = i.val then 1 else 0

lemma det_TT (R : Type*) [CommRing R] (n : ℕ) (a b : R) :
    (TT R (n+2) a b).det = a * (TT R (n+1) 1 1).det - b * (TT R n 1 1).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · have h1 : (TT R (n+2) a b).submatrix Fin.succ (Fin.succAbove 0) = TT R (n+1) 1 1 := by
      ext i j
      simp only [submatrix_apply, TT, Fin.succAbove_zero, Fin.val_succ]
      split_ifs <;> first | rfl | contradiction | omega
    have h2 : ((TT R (n+2) a b).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det = (TT R n 1 1).det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
      · have h3 : ((TT R (n+2) a b).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix (Fin.succAbove 0) Fin.succ
            = TT R n 1 1 := by
          ext i j
          have : (Fin.succAbove (Fin.succ (0 : Fin (n+1))) (Fin.succ j)) = Fin.succ (Fin.succ j) := by
            rw [Fin.succAbove_succ_of_lt]; · exact Fin.succ_pos j
          simp only [submatrix_apply, TT, Fin.succAbove_zero, Fin.val_succ, this]
          split_ifs <;> first | rfl | contradiction | omega
        rw [h3]
        have h4 : (Fin.succAbove (Fin.succ (0 : Fin (n+1))) 0) = 0 := by
          rw [Fin.succAbove_of_castSucc_lt]; · rfl
          · rw [Fin.lt_def]; simp
        simp [submatrix_apply, h4, TT]
      · intro i _
        have h4 : (Fin.succAbove (Fin.succ (0 : Fin (n+1))) 0) = 0 := by
          rw [Fin.succAbove_of_castSucc_lt]; · rfl
          · rw [Fin.lt_def]; simp
        simp [submatrix_apply, h4, TT]
    rw [h1, h2]
    simp [TT]; ring
  · intro i _
    simp [TT]

lemma E_det (R : Type*) [CommRing R] (n : ℕ) : (E R n).det = (TT R n 2 1).det := by
  rw [← det_submatrix_equiv_self Fin.revPerm (E R n)]
  congr 1; ext i j
  have := i.2; have := j.2
  simp only [submatrix_apply, E, TT, Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> first | rfl | contradiction | omega

lemma O_det (R : Type*) [CommRing R] (n : ℕ) : (O R n).det = (TT R n 1 2).det := by
  rw [← det_submatrix_equiv_self Fin.revPerm (O R n)]
  congr 1; ext i j
  have := i.2; have := j.2
  simp only [submatrix_apply, O, TT, Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> first | rfl | contradiction | omega

/-- The leading minors have period 6: `1, 1, 0, -1, -1, 0, ...` -/
lemma minors (R : Type*) [CommRing R] (m : ℕ) : ∃ s : R, (s = 1 ∨ s = -1) ∧
    (TT R (3*m) 1 1).det = s ∧ (TT R (3*m+1) 1 1).det = s ∧ (TT R (3*m+2) 1 1).det = 0 := by
  induction m with
  | zero =>
    refine ⟨1, Or.inl rfl, by simp, by simp [TT], ?_⟩
    rw [det_TT]; simp [TT]
  | succ m ih =>
    obtain ⟨s, hs, h0, h1, h2⟩ := ih
    have h3 : (TT R (3*(m+1)) 1 1).det = -s := by
      rw [show 3*(m+1) = 3*m+1+2 by ring, det_TT, h2, h1]; ring
    have h4 : (TT R (3*(m+1)+1) 1 1).det = -s := by
      rw [show 3*(m+1)+1 = 3*m+2+2 by ring, det_TT, show 3*m+2+1 = 3*(m+1) by ring, h3, h2]; ring
    refine ⟨-s, ?_, h3, h4, ?_⟩
    · rcases hs with rfl | rfl <;> simp
    · rw [det_TT, h3, h4]; ring

/-- `det E_n = ±1` for `n ≥ 2`, `n ≢ 1 (mod 3)`, over every commutative ring. -/
lemma E_det_unit (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (h : n % 3 ≠ 1) :
    (E R n).det = 1 ∨ (E R n).det = -1 := by
  rw [E_det]
  obtain ⟨s, hs, h0, h1, h2⟩ := minors R ((n - 2) / 3)
  rcases (by omega : n % 3 = 2 ∨ n % 3 = 0) with h3 | h3
  · have : n = 3 * ((n-2)/3) + 2 := by omega
    rw [this, det_TT, h0, h1]
    rcases hs with rfl | rfl
    · left; ring
    · right; ring
  · have : n = 3 * ((n-2)/3) + 1 + 2 := by omega
    rw [this, det_TT, h2, h1]
    rcases hs with rfl | rfl
    · right; ring
    · left; ring

/-- `det O_n = ±1` for `n ≥ 2`, `3 ∤ n`, over every commutative ring. -/
lemma O_det_unit (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (h : n % 3 ≠ 0) :
    (O R n).det = 1 ∨ (O R n).det = -1 := by
  rw [O_det]
  obtain ⟨s, hs, h0, h1, h2⟩ := minors R ((n - 2) / 3)
  rcases (by omega : n % 3 = 2 ∨ n % 3 = 1) with h3 | h3
  · have : n = 3 * ((n-2)/3) + 2 := by omega
    rw [this, det_TT, h0, h1]
    rcases hs with rfl | rfl
    · right; ring
    · left; ring
  · have : n = 3 * ((n-2)/3) + 2 + 2 := by omega
    obtain ⟨s', hs', h0', h1', h2'⟩ := minors R ((n - 2) / 3 + 1)
    rw [this, det_TT, h2, show 3 * ((n-2)/3) + 2 + 1 = 3 * ((n-2)/3+1) by ring, h0']
    rcases hs' with rfl | rfl
    · left; ring
    · right; ring

/-! ### The theorems -/

/-- Theorem 1 (Conjecture 4.1 of Farrokhi): if `E_n`, `n ≥ 2`, has order `q^n - 1` over the field with
`q` elements, then `q ∈ {2, 3}`; moreover `2n + 1` is prime. -/
theorem theorem1 {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 2 ≤ n)
    (h : orderOf (E F n) = Fintype.card F ^ n - 1) :
    (Fintype.card F = 2 ∨ Fintype.card F = 3) ∧ (2 * n + 1).Prime := by
  have hp : (2 * n + 1).Prime := by
    by_contra hnp
    set p := (2 * n + 1).minFac with hpdef
    have hpp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨M, hM⟩ : p ∣ 2 * n + 1 := Nat.minFac_dvd _
    have hodd : (p * M) % 2 = 1 := by omega
    have hp2 : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h1 | h1
      · rw [Nat.mul_mod, h1] at hodd; simp at hodd
      · exact h1
    have hM2 : M % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one M with h1 | h1
      · rw [Nat.mul_mod, h1] at hodd; simp at hodd
      · exact h1
    have hM1 : M ≠ 1 := by
      rintro rfl; rw [mul_one] at hM; exact hnp (hM ▸ hpp)
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    have hMn : M ≤ n := by nlinarith
    obtain ⟨s, hs⟩ : ∃ s, p = 2 * s + 1 := ⟨p / 2, by omega⟩
    have hN : ((2 * n + 1 : ℕ) : ℤ) = (2 * s + 1) * M := by rw [hM, hs]; push_cast; ring
    obtain ⟨W, h1, h2, h3⟩ := invariant (E F n) (M := M) (by omega) hMn (Or.inl (by omega)) fun x hx =>
      E_mulVec hx.1 (by rw [← Seq_sym hN hx n]; congr 1; push_cast; ring)
    exact h3 (no_invariant (by omega) h W h1 h2)
  refine ⟨card_le_three (by omega) h (E_det_unit F hn fun h3 => ?_), hp⟩
  have : 3 ∣ 2 * n + 1 := by omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this
  omega

/-- Theorem 2 (the "only if" half of Conjecture 4.2): if `O_n`, `n ≥ 2`, has order `q^n - 1` over the
field with `q` elements, then `q = 3` and `n` is a power of 2. -/
theorem theorem2 {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 2 ≤ n)
    (h : orderOf (O F n) = Fintype.card F ^ n - 1) : Fintype.card F = 3 ∧ ∃ a, n = 2 ^ a := by
  have h2 : (2 : F) ≠ 0 := by
    intro h2
    let W : Submodule F (Fin n → F) := LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ => F) (⟨n - 1, by omega⟩ : Fin n))
    have hW : ∀ w, w ∈ W ↔ w ⟨n - 1, by omega⟩ = 0 := fun w => by simp [W]
    have := no_invariant (by omega) h W ?_ ?_
    · have h3 : (Pi.single ⟨n - 1, by omega⟩ 1 : Fin n → F) ∈ W := by rw [this]; trivial
      rw [hW, Pi.single_eq_same] at h3
      exact one_ne_zero h3
    · intro w hw
      rw [hW] at hw ⊢
      simp only [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = ⟨n - 1, by omega⟩
      · rw [hj, hw, mul_zero]
      · have : O F n ⟨n - 1, by omega⟩ j = 0 := by
          have := j.2
          have hj' : j.val ≠ n - 1 := fun e => hj (Fin.ext e)
          simp only [O, Fin.ext_iff, h2]
          split_ifs <;> first | rfl | contradiction | omega
        rw [this, zero_mul]
    · rw [Submodule.ne_bot_iff]
      refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_, ?_⟩
      · rw [hW]; exact Pi.single_eq_of_ne (by rw [Ne, Fin.ext_iff]; simp; omega) _
      · intro h3
        have := congrFun h3 ⟨0, by omega⟩
        rw [Pi.single_eq_same] at this
        exact one_ne_zero this
  have hpow : ∃ a, n = 2 ^ a := by
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd n with h1 | ⟨p, hpp, ⟨m, hm⟩, hodd⟩
    · exact h1
    · exfalso
      obtain ⟨s, hs⟩ := hodd
      have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      have hm0 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h1 | h1
        · rw [h1, mul_zero] at hm; omega
        · exact h1
      have hMn : 2 * m ≤ n := by rw [hm]; nlinarith
      have hN : ((2 * n : ℕ) : ℤ) = (2 * s + 1) * (2 * m : ℕ) := by rw [hm, hs]; push_cast; ring
      obtain ⟨W, h1, h3, h4⟩ := invariant (O F n) (M := 2 * m) (by omega) hMn (Or.inr h2) fun x hx =>
        O_mulVec hx.1 (by rw [← Seq_sym hN hx (n - 1)]; congr 1; push_cast; ring)
      exact h4 (no_invariant (by omega) h W h1 h3)
  refine ⟨?_, hpow⟩
  obtain ⟨a, ha⟩ := hpow
  have h3 : n % 3 ≠ 0 := by
    intro h3
    have : 3 ∣ 2 ^ a := ha ▸ Nat.dvd_of_mod_eq_zero h3
    have := Nat.prime_three.dvd_of_dvd_pow this
    omega
  rcases card_le_three (by omega) h (O_det_unit F hn h3) with h4 | h4
  · exfalso
    have := FiniteField.cast_card_eq_zero F
    rw [h4] at this
    exact h2 (by exact_mod_cast this)
  · exact h4

end SingerCycles
#print axioms SingerCycles.theorem1
#print axioms SingerCycles.theorem2
