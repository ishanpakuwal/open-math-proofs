import Mathlib

open Finset Matrix Module

namespace HT

abbrev V (r : ℕ) := Fin r → ZMod 2

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma add_self_V {r : ℕ} (x : V r) : x + x = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (x i)

/-- the linear functional `x ↦ f ⬝ᵥ x` -/
def lin {r : ℕ} (f : V r) : V r →ₗ[ZMod 2] ZMod 2 where
  toFun x := f ⬝ᵥ x
  map_add' x y := dotProduct_add f x y
  map_smul' c x := by simp [dotProduct_smul]

@[simp] lemma lin_apply {r : ℕ} (f x : V r) : lin f x = f ⬝ᵥ x := rfl

lemma card_split {r : ℕ} (T : Finset (V r)) (f w : V r) (hw : f ⬝ᵥ w = 1)
    (hT : ∀ x ∈ T, x + w ∈ T) :
    (T.filter (fun x => f ⬝ᵥ x = 0)).card = (T.filter (fun x => f ⬝ᵥ x = 1)).card := by
  apply Finset.card_bij (fun x _ => x + w)
  · intro x hx
    simp only [mem_filter] at hx ⊢
    refine ⟨hT x hx.1, ?_⟩
    rw [dotProduct_add, hx.2, hw, zero_add]
  · intro a _ b _ h
    simpa using h
  · intro y hy
    simp only [mem_filter] at hy
    refine ⟨y + w, ?_, ?_⟩
    · simp only [mem_filter]
      refine ⟨hT y hy.1, ?_⟩
      rw [dotProduct_add, hy.2, hw]; decide
    · rw [add_assoc, add_self_V, add_zero]

lemma card_V (r : ℕ) : Fintype.card (V r) = 2 ^ r := by simp

lemma exists_dot_one {r : ℕ} {f : V r} (hf : f ≠ 0) : ∃ w : V r, f ⬝ᵥ w = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h; push Not at h; exact hf (funext h)
  refine ⟨Pi.single i 1, ?_⟩
  rw [dotProduct_single, mul_one]
  rcases zmod2_cases (f i) with h | h
  · exact absurd h hi
  · exact h

lemma not_zero_iff_one (x : ZMod 2) : ¬ x = 0 ↔ x = 1 := by
  rcases zmod2_cases x with h | h <;> simp [h]

/-- the two halves of `T` w.r.t. `f` add up to `T` -/
lemma card_halves {r : ℕ} (T : Finset (V r)) (f : V r) :
    (T.filter (fun x => f ⬝ᵥ x = 0)).card + (T.filter (fun x => f ⬝ᵥ x = 1)).card = T.card := by
  rw [← Finset.card_filter_add_card_filter_not (s := T) (fun x => f ⬝ᵥ x = 0)]
  congr 2
  ext x; simp [not_zero_iff_one]

lemma card_hyperplane {r : ℕ} (hr : 1 ≤ r) {f : V r} (hf : f ≠ 0) (c : ZMod 2) :
    (univ.filter (fun x : V r => f ⬝ᵥ x = c)).card = 2 ^ (r - 1) := by
  obtain ⟨w, hw⟩ := exists_dot_one hf
  have h1 : (univ.filter (fun x : V r => f ⬝ᵥ x = 0)).card
      = (univ.filter (fun x : V r => f ⬝ᵥ x = 1)).card := card_split univ f w hw (by simp)
  have h2 : (univ.filter (fun x : V r => f ⬝ᵥ x = 0)).card
      + (univ.filter (fun x : V r => f ⬝ᵥ x = 1)).card = 2 ^ r := by
    rw [card_halves, card_univ, card_V]
  have hp : 2 ^ r = 2 * 2 ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  rcases zmod2_cases c with h | h <;> subst h <;> omega


/-- `Y B k`: elements `y` of `B` with `y + k ∈ B`. -/
def Y {r : ℕ} (B : Finset (V r)) (k : V r) : Finset (V r) := B.filter (fun y => y + k ∈ B)

/-- `k` is bad for `B`: some hyperplane `g ⬝ᵥ x = 0` contains `k` and all of `Y B k`. -/
def Bad {r : ℕ} (B : Finset (V r)) (k : V r) : Prop :=
  ∃ g : V r, g ≠ 0 ∧ g ⬝ᵥ k = 0 ∧ ∀ y ∈ Y B k, g ⬝ᵥ y = 0

lemma functional_eq_dot {r : ℕ} (φ : V r →ₗ[ZMod 2] ZMod 2) (x : V r) :
    φ x = (fun i => φ (fun j => if i = j then 1 else 0)) ⬝ᵥ x := by
  rw [LinearMap.pi_apply_eq_sum_univ φ x, dotProduct]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_eq_mul, mul_comm]

lemma span_or_bad {r : ℕ} (B : Finset (V r)) (k : V r) :
    Submodule.span (ZMod 2) (insert k (Y B k : Set (V r))) = ⊤ ∨ Bad B k := by
  by_cases h : Submodule.span (ZMod 2) (insert k (Y B k : Set (V r))) = ⊤
  · exact Or.inl h
  · right
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    set g : V r := fun i => φ (fun j => if i = j then 1 else 0) with hg
    have hφg : ∀ x, φ x = g ⬝ᵥ x := functional_eq_dot φ
    refine ⟨g, ?_, ?_, ?_⟩
    · intro h0
      apply hφ
      ext x
      simp [hφg, h0]
    · rw [← hφg]
      exact hle (Submodule.subset_span (Set.mem_insert _ _))
    · intro y hy
      rw [← hφg]
      exact hle (Submodule.subset_span (Set.mem_insert_of_mem _ (by exact_mod_cast hy)))

/-- a `k`-pair-free set inside `{g ⬝ᵥ x = 1}` with `g ⬝ᵥ k = 0` has at most half of it -/
lemma pairfree_bound {r : ℕ} (hr : 1 ≤ r) {g : V r} (hg : g ≠ 0) (k : V r) (hk : g ⬝ᵥ k = 0)
    (T : Finset (V r)) (hT : ∀ x ∈ T, g ⬝ᵥ x = 1) (hpf : ∀ x ∈ T, x + k ∉ T) :
    2 * T.card ≤ 2 ^ (r - 1) := by
  have hdisj : Disjoint T (T.image (· + k)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
    exact hpf y hy hx
  have hsub : T ∪ T.image (· + k) ⊆ univ.filter (fun x : V r => g ⬝ᵥ x = 1) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and]
    rcases Finset.mem_union.1 hx with h | h
    · exact hT x h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      rw [dotProduct_add, hT y hy, hk, add_zero]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (add_left_injective k),
    card_hyperplane hr hg] at hcard
  omega


lemma add_eq_zero_iff_eq' {r : ℕ} {u v : V r} : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    have : u + v + v = v := by rw [h, zero_add]
    rwa [add_assoc, add_self_V, add_zero] at this
  · rintro rfl; exact add_self_V u

/-- Main combinatorial theorem: a set `B` of at least `5·2^(r-3)` nonzero vectors has a
good `k`. -/
theorem exists_good {r : ℕ} (hr : 3 ≤ r) (B : Finset (V r)) (h0 : (0 : V r) ∉ B)
    (hB : 5 * 2 ^ (r - 3) ≤ B.card) : ∃ k : V r, k ≠ 0 ∧ ¬ Bad B k := by
  set n := 2 ^ (r - 3) with hn
  have hr1 : 2 ^ (r - 1) = 4 * n := by
    rw [hn, show r - 1 = (r - 3) + 2 by omega, pow_add]; ring
  have hr2 : 2 ^ (r - 2) = 2 * n := by
    rw [hn, show r - 2 = (r - 3) + 1 by omega, pow_add]; ring
  have hr1' : 1 ≤ r := by omega
  -- a hyperplane meeting `B` in as many points as possible
  have hne : (univ.filter (fun f : V r => f ≠ 0)).Nonempty := by
    refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image (univ.filter (fun f : V r => f ≠ 0))
    (fun f => (B.filter (fun x => f ⬝ᵥ x = 0)).card) hne
  simp only [mem_filter, mem_univ, true_and] at hf
  set b := (B.filter (fun x => f ⬝ᵥ x = 0)).card with hb
  have hmax' : ∀ g : V r, g ≠ 0 → (B.filter (fun x => g ⬝ᵥ x = 0)).card ≤ b := by
    intro g hg; exact hmax g (by simp [hg])
  -- `b ≤ 4n - 1`
  have hb_le : b + 1 ≤ 4 * n := by
    have hsub : insert (0 : V r) (B.filter (fun x => f ⬝ᵥ x = 0))
        ⊆ univ.filter (fun x : V r => f ⬝ᵥ x = 0) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · subst h; simp
      · simp only [mem_filter] at h; simp [h.2]
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h0]), card_hyperplane hr1' hf, hr1] at this
    exact this
  have hsplit := card_halves B f
  set S := B.filter (fun x => f ⬝ᵥ x = 1) with hS
  have hS2 : 1 < S.card := by
    have : 1 ≤ n := Nat.one_le_two_pow
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hS2
  simp only [hS, mem_filter] at hu hv
  refine ⟨u + v, fun h => huv (add_eq_zero_iff_eq'.1 h), ?_⟩
  rintro ⟨g, hg, hgk, hgY⟩
  set k := u + v with hk
  have hfk : f ⬝ᵥ k = 0 := by rw [hk, dotProduct_add, hu.2, hv.2]; decide
  have huY : u ∈ Y B k := by
    simp only [Y, mem_filter]
    refine ⟨hu.1, ?_⟩
    rw [hk, ← add_assoc, add_self_V, zero_add]; exact hv.1
  have hgu : g ⬝ᵥ u = 0 := hgY u huY
  by_cases hcase : 3 * n ≤ b
  · -- Case b ≥ 3n: Y_k ∩ H_f has ≥ 2n points but lies in H_f ∩ H_g minus 0
    set X := B.filter (fun x => f ⬝ᵥ x = 0) with hX
    have hXk : X ∪ X.image (· + k) ⊆ univ.filter (fun x : V r => f ⬝ᵥ x = 0) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and]
      rcases Finset.mem_union.1 hx with h | h
      · exact (mem_filter.1 h).2
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
        rw [dotProduct_add, (mem_filter.1 hy).2, hfk, add_zero]
    have h1 := Finset.card_le_card hXk
    rw [card_hyperplane hr1' hf, hr1] at h1
    have h2 := Finset.card_union_add_card_inter X (X.image (· + k))
    rw [Finset.card_image_of_injective _ (add_left_injective k)] at h2
    -- the intersection lies in (H_f ∩ H_g) \ {0}
    have hsub : insert (0 : V r) (X ∩ X.image (· + k)) ⊆
        (univ.filter (fun x : V r => g ⬝ᵥ x = 0)).filter (fun x => f ⬝ᵥ x = 0) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · subst h; simp
      · obtain ⟨hxX, hxI⟩ := Finset.mem_inter.1 h
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hxI
        have hxY : x ∈ Y B k := by
          simp only [Y, mem_filter]
          refine ⟨(mem_filter.1 hxX).1, ?_⟩
          rw [← hyx, add_assoc, add_self_V, add_zero]; exact (mem_filter.1 hy).1
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hgY x hxY, (mem_filter.1 hxX).2⟩
    have h3 := Finset.card_le_card hsub
    have hnot0 : (0 : V r) ∉ X ∩ X.image (· + k) := by
      intro h; exact h0 (mem_filter.1 (Finset.mem_inter.1 h).1).1
    rw [Finset.card_insert_of_notMem hnot0] at h3
    -- |H_f ∩ H_g| = 2n, by translating with u (f⬝u = 1, g⬝u = 0)
    have hfg := card_split (univ.filter (fun x : V r => g ⬝ᵥ x = 0)) f u hu.2 (by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [dotProduct_add, hx, hgu, add_zero])
    have hhal := card_halves (univ.filter (fun x : V r => g ⬝ᵥ x = 0)) f
    rw [card_hyperplane hr1' hg, hr1] at hhal
    omega
  · -- Case b ≤ 3n - 1: B \ H_g is k-pair-free, so |B| ≤ b + 2n
    push Not at hcase
    set T := B.filter (fun x => g ⬝ᵥ x = 1) with hT
    have hpf := pairfree_bound hr1' hg k hgk T (fun x hx => (mem_filter.1 hx).2) (by
      intro x hx hxk
      have hxY : x ∈ Y B k := by
        simp only [Y, mem_filter]; exact ⟨(mem_filter.1 hx).1, (mem_filter.1 hxk).1⟩
      have := hgY x hxY
      rw [(mem_filter.1 hx).2] at this
      exact one_ne_zero this)
    rw [hr1] at hpf
    have hsg := card_halves B g
    rw [← hT] at hsg
    have hmg := hmax' g hg
    omega


/-- Hamming weight. -/
def wt {m : ℕ} (v : Fin m → ZMod 2) : ℕ := (univ.filter (fun j => v j ≠ 0)).card

lemma wt_eq_one {m : ℕ} {v : Fin m → ZMod 2} (h : wt v = 1) : ∃ j, v = Pi.single j 1 := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h
  refine ⟨j, funext fun i => ?_⟩
  have hi : v i ≠ 0 ↔ i = j := by
    have := congrArg (i ∈ ·) hj
    simpa using this
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same]
    exact (not_zero_iff_one _).1 (hi.2 rfl)
  · rw [Pi.single_eq_of_ne hij]
    by_contra hne
    exact hij (hi.1 hne)

lemma wt_single {m : ℕ} (j : Fin m) : wt (Pi.single j (1 : ZMod 2)) = 1 := by
  rw [wt, Finset.card_eq_one]
  refine ⟨j, ?_⟩
  ext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

lemma finrank_V (m : ℕ) : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by simp

/-- Lemma 0 (the direction needed): a good `k` gives a rank `r-1` matrix `M` such that every
`a` with `wt (a ᵥ* M) = 1` lies in `B`. -/
theorem matrix_of_good {r : ℕ} (hr : 1 ≤ r) (B : Finset (V r)) (k : V r) (hk : k ≠ 0)
    (hspan : Submodule.span (ZMod 2) (insert k (Y B k : Set (V r))) = ⊤) :
    ∃ M : Matrix (Fin r) (Fin (r - 1)) (ZMod 2), M.rank = r - 1 ∧
      ∀ a : V r, wt (a ᵥ* M) = 1 → a ∈ B := by
  set K : Submodule (ZMod 2) (V r) := ZMod 2 ∙ k with hK
  set π := K.mkQ with hπ
  set P : Set (V r ⧸ K) := π '' (Y B k : Set (V r)) with hP
  -- P spans the quotient
  have hPspan : Submodule.span (ZMod 2) P = ⊤ := by
    have h1 : Submodule.map π (Submodule.span (ZMod 2) (insert k (Y B k : Set (V r)))) = ⊤ := by
      rw [hspan, Submodule.map_top, hπ, Submodule.range_mkQ]
    rw [Submodule.span_insert, Submodule.map_sup] at h1
    have h2 : Submodule.map π K = ⊥ := by
      rw [hπ, Submodule.mkQ_map_self]
    rw [← hK, h2, bot_sup_eq, Submodule.map_span] at h1
    exact h1
  -- dimension of the quotient
  have hQ : Module.finrank (ZMod 2) (V r ⧸ K) = r - 1 := by
    have h := Submodule.finrank_quotient_add_finrank K
    have hK1 : Module.finrank (ZMod 2) K = 1 := by rw [hK]; exact finrank_span_singleton hk
    rw [hK1, finrank_V] at h
    omega
  obtain ⟨b, hbP, hbspan, hli⟩ := exists_linearIndependent (ZMod 2) P
  let bas : Basis b (ZMod 2) (V r ⧸ K) := Basis.mk hli (by rw [Subtype.range_val, hbspan, hPspan])
  let bas' : Basis (Fin (r - 1)) (ZMod 2) (V r ⧸ K) :=
    bas.reindex (bas.indexEquiv (Module.finBasisOfFinrankEq (ZMod 2) (V r ⧸ K) hQ))
  let F : V r →ₗ[ZMod 2] (Fin (r - 1) → ZMod 2) := bas'.equivFun.toLinearMap ∘ₗ π
  let M : Matrix (Fin r) (Fin (r - 1)) (ZMod 2) :=
    fun i j => F (fun l => if i = l then 1 else 0) j
  have hMF : ∀ a : V r, a ᵥ* M = F a := by
    intro a
    funext j
    rw [LinearMap.pi_apply_eq_sum_univ F a, Finset.sum_apply]
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, M]
  have hFsurj : Function.Surjective F := by
    intro y
    obtain ⟨q, hq⟩ := bas'.equivFun.surjective y
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective K q
    exact ⟨a, hq⟩
  refine ⟨M, ?_, ?_⟩
  · rw [← Matrix.rank_transpose, Matrix.rank]
    have : Mᵀ.mulVecLin = F := by
      refine LinearMap.ext fun a => ?_
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, hMF]
    rw [this, LinearMap.range_eq_top.2 hFsurj, finrank_top, finrank_V]
  · intro a ha
    obtain ⟨j, hj⟩ := wt_eq_one ha
    rw [hMF] at hj
    have hpa : π a = bas' j := by
      apply bas'.equivFun.injective
      show F a = bas'.equivFun (bas' j)
      funext i
      rw [Basis.equivFun_self, hj, Pi.single_apply]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    have hmem : bas' j ∈ P := by
      apply hbP
      simp [bas', bas, Basis.reindex_apply, Basis.mk_apply]
    rw [← hpa] at hmem
    obtain ⟨y, hyY, hyeq⟩ := hmem
    have hdiff : a - y ∈ K := by
      rw [← Submodule.Quotient.eq]
      exact (hyeq).symm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hdiff
    have hyY' : y ∈ Y B k := by exact_mod_cast hyY
    simp only [Y, mem_filter] at hyY'
    rcases zmod2_cases c with h | h
    · subst h
      rw [zero_smul, eq_comm, sub_eq_zero] at hc
      rw [hc]; exact hyY'.1
    · subst h
      rw [one_smul, eq_sub_iff_add_eq, add_comm] at hc
      rw [← hc]; exact hyY'.2


/-- Hollmann–Tolhuizen's characterisation (their Proposition 3.2): `A` is a generic
`(r, r-1)`-erasure correcting set iff every `r × (r-1)` binary matrix of rank `r-1` has some
`a ∈ A` with `wt (a M) = 1`. We take this as the definition. -/
def IsGeneric (r : ℕ) (A : Finset (V r)) : Prop :=
  ∀ M : Matrix (Fin r) (Fin (r - 1)) (ZMod 2), M.rank = r - 1 →
    ∃ a ∈ A, wt (a ᵥ* M) = 1

/-- **Theorem.** For `r ≥ 3`, every generic `(r, r-1)`-erasure correcting set has at least
`3·2^(r-3)` elements. -/
theorem card_ge_of_isGeneric {r : ℕ} (hr : 3 ≤ r) (A : Finset (V r)) (hA : IsGeneric r A) :
    3 * 2 ^ (r - 3) ≤ A.card := by
  by_contra hlt
  push Not at hlt
  set n := 2 ^ (r - 3) with hn
  have hr0 : 2 ^ r = 8 * n := by
    rw [hn, show r = (r - 3) + 3 by omega, pow_add]; simp; ring
  set B := univ.filter (fun x : V r => x ≠ 0 ∧ x ∉ A) with hB
  have hBcard : 5 * n ≤ B.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (V r)))
      (fun x : V r => x ≠ 0 ∧ x ∉ A)
    have h2 : (univ.filter (fun x : V r => ¬ (x ≠ 0 ∧ x ∉ A))) ⊆ insert 0 A := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and, not_and, not_not] at hx
      by_cases h : x = 0
      · simp [h]
      · exact Finset.mem_insert_of_mem (hx h)
    have h3 := Finset.card_le_card h2
    have h4 := Finset.card_insert_le (0 : V r) A
    rw [card_univ, card_V, hr0, ← hB] at h1
    omega
  have h0 : (0 : V r) ∉ B := by simp [hB]
  obtain ⟨k, hk0, hkgood⟩ := exists_good hr B h0 hBcard
  have hspan := (span_or_bad B k).resolve_right hkgood
  obtain ⟨M, hMrank, hMB⟩ := matrix_of_good (by omega) B k hk0 hspan
  obtain ⟨a, haA, ha⟩ := hA M hMrank
  have := hMB a ha
  simp only [hB, mem_filter] at this
  exact this.2.2 haA

/-- The whole space is generic, so the minimum below is over a nonempty family. -/
lemma univ_isGeneric {r : ℕ} (hr : 2 ≤ r) : IsGeneric r univ := by
  intro M hM
  have hsurj : LinearMap.range Mᵀ.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_V, ← Matrix.rank, Matrix.rank_transpose, hM]
  obtain ⟨a, ha⟩ := LinearMap.range_eq_top.1 hsurj (Pi.single ⟨0, by omega⟩ 1)
  refine ⟨a, mem_univ _, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at ha
  rw [ha]; exact wt_single _

/-- `F(r, r-1)`: the least size of a generic `(r, r-1)`-erasure correcting set. -/
noncomputable def F (r : ℕ) : ℕ := sInf {m | ∃ A : Finset (V r), IsGeneric r A ∧ A.card = m}

/-- **Main result.** `F(r, r-1) ≥ 3·2^(r-3)` for every `r ≥ 3`. -/
theorem F_ge {r : ℕ} (hr : 3 ≤ r) : 3 * 2 ^ (r - 3) ≤ F r := by
  apply le_csInf (⟨(univ : Finset (V r)).card, univ, univ_isGeneric (by omega), rfl⟩ :
    Set.Nonempty {m | ∃ A : Finset (V r), IsGeneric r A ∧ A.card = m})
  rintro m ⟨A, hA, rfl⟩
  exact card_ge_of_isGeneric hr A hA

end HT

#print axioms HT.F_ge
