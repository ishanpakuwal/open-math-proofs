import Mathlib

open Finset Module

namespace SV

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- Support of a vector. -/
def supp (v : Fin n → F) : Finset (Fin n) := univ.filter (fun j => v j ≠ 0)

lemma mem_supp {v : Fin n → F} {j : Fin n} : j ∈ supp v ↔ v j ≠ 0 := by
  simp [supp]

lemma supp_eq_empty {v : Fin n → F} : supp v = ∅ ↔ v = 0 := by
  constructor
  · intro h; funext j; by_contra hj
    have : j ∈ supp v := mem_supp.2 hj
    simp [h] at this
  · rintro rfl; simp [supp]

/-- The dual code. -/
def dualCode (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {v | ∀ c ∈ C, v ⬝ᵥ c = 0}
  add_mem' := by
    intro a b ha hb c hc
    simp [add_dotProduct, ha c hc, hb c hc]
  zero_mem' := by intro c _; simp
  smul_mem' := by
    intro s a ha c hc
    simp [smul_dotProduct, ha c hc]

/-- MDS: every nonzero codeword has weight at least `n - k + 1`. -/
def IsMDS (C : Submodule F (Fin n → F)) : Prop :=
  ∀ v ∈ C, v ≠ 0 → n + 1 ≤ (supp v).card + finrank F C

lemma finrank_le (C : Submodule F (Fin n → F)) : finrank F C ≤ n := by
  have := Submodule.finrank_le C
  simpa using this

/-- The column map: a surjection onto `F^(n-k)` with kernel `C`. -/
noncomputable def piMap (C : Submodule F (Fin n → F)) :
    (Fin n → F) →ₗ[F] (Fin (n - finrank F C) → F) :=
  (LinearEquiv.ofFinrankEq ((Fin n → F) ⧸ C) (Fin (n - finrank F C) → F) (by
    have h := Submodule.finrank_quotient_add_finrank C
    simp only [finrank_fin_fun] at h ⊢
    omega)).toLinearMap.comp C.mkQ

lemma ker_piMap (C : Submodule F (Fin n → F)) : LinearMap.ker (piMap C) = C := by
  unfold piMap
  rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]

lemma piMap_surj (C : Submodule F (Fin n → F)) : Function.Surjective (piMap C) := by
  unfold piMap
  exact (LinearEquiv.surjective _).comp (Submodule.mkQ_surjective C)

/-- Columns. -/
noncomputable def col (C : Submodule F (Fin n → F)) (j : Fin n) : Fin (n - finrank F C) → F :=
  piMap C (Pi.single j 1)

lemma piMap_apply_sum (C : Submodule F (Fin n → F)) (x : Fin n → F) :
    piMap C x = ∑ j, x j • col C j := by
  have hx : x = ∑ j, x j • (Pi.single j (1:F) : Fin n → F) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, col]

/-- extension by zero of a function on a finset -/
def ext0 (s : Finset (Fin n)) (a : s → F) : Fin n → F :=
  fun j => if h : j ∈ s then a ⟨j, h⟩ else 0

lemma supp_ext0 (s : Finset (Fin n)) (a : s → F) : supp (ext0 s a) ⊆ s := by
  intro j hj
  rw [mem_supp] at hj
  by_contra h
  simp [ext0, h] at hj

lemma sum_ext0 {M : Type*} [AddCommGroup M] [Module F M] (s : Finset (Fin n)) (a : s → F)
    (g : Fin n → M) : ∑ j, ext0 s a j • g j = ∑ i : s, a i • g i := by
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  · rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i _
    simp [ext0, i.2]
  · intro j _ hj
    simp [ext0, hj]

lemma col_indep (C : Submodule F (Fin n → F)) (hC : IsMDS C) (s : Finset (Fin n))
    (hs : s.card ≤ n - finrank F C) : LinearIndependent F (fun i : s => col C i) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hx : ext0 s a ∈ C := by
    rw [← ker_piMap C, LinearMap.mem_ker, piMap_apply_sum, sum_ext0]
    exact ha
  have h0 : ext0 s a = 0 := by
    by_contra hne
    have := hC _ hx hne
    have h1 := Finset.card_le_card (supp_ext0 s a)
    have h2 := finrank_le C
    omega
  intro i
  have := congrFun h0 i
  simpa [ext0, i.2] using this

lemma col_solve (C : Submodule F (Fin n → F)) (hC : IsMDS C) (J : Finset (Fin n))
    (hJ : n - finrank F C ≤ J.card) (u : Fin (n - finrank F C) → F) :
    ∃ c : Fin n → F, (∀ j ∉ J, c j = 0) ∧ piMap C c = u := by
  obtain ⟨s, hsJ, hs⟩ := Finset.exists_subset_card_eq hJ
  have hli := col_indep C hC s (le_of_eq hs)
  have hspan : Submodule.span F (Set.range (fun i : s => col C i)) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank'
    simp [hs]
  have hu : u ∈ Submodule.span F (Set.range (fun i : s => col C i)) := by
    rw [hspan]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hu
  refine ⟨ext0 s a, ?_, ?_⟩
  · intro j hj
    have : j ∉ s := fun h => hj (hsJ h)
    simp [ext0, this]
  · rw [piMap_apply_sum, sum_ext0]; exact ha


/-! ## Stopping sets and stopping redundancy -/

/-- `S` is a stopping set of `H`: nonempty, and no row has exactly one nonzero entry in `S`. -/
def IsStopping {r : ℕ} (H : Matrix (Fin r) (Fin n) F) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ i, (S.filter (fun j => H i j ≠ 0)).card ≠ 1

/-- `H` is a parity-check matrix of `C` (its kernel is `C`) whose stopping sets all have
size at least `d = n - k + 1`. -/
def IsGoodPCM (C : Submodule F (Fin n → F)) {r : ℕ} (H : Matrix (Fin r) (Fin n) F) : Prop :=
  LinearMap.ker H.mulVecLin = C ∧ ∀ S, IsStopping H S → n + 1 ≤ S.card + finrank F C

/-- The stopping redundancy of `C` (Schwartz–Vardy). -/
noncomputable def stopRed (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {r | ∃ H : Matrix (Fin r) (Fin n) F, IsGoodPCM C H}

/-- `A` singly hits every nonempty set of size at most `m`. -/
def Hits (n m r : ℕ) (A : Fin r → Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), T.Nonempty → T.card ≤ m → ∃ i, (A i ∩ T).card = 1

/-- Allowed sets: empty, or of size at least `k + 1`. -/
def Allowed (k : ℕ) (A : Finset (Fin n)) : Prop := A = ∅ ∨ k + 1 ≤ A.card

/-- The purely combinatorial number `σ(n, k)`. -/
noncomputable def sigma (n k : ℕ) : ℕ :=
  sInf {r | ∃ A : Fin r → Finset (Fin n), (∀ i, Allowed k (A i)) ∧ Hits n (n - k) r A}

lemma filter_eq_supp_inter (v : Fin n → F) (S : Finset (Fin n)) :
    S.filter (fun j => v j ≠ 0) = supp v ∩ S := by
  ext j; simp [supp, and_comm]

lemma stopping_of_ker {r : ℕ} (H : Matrix (Fin r) (Fin n) F) (z : Fin n → F)
    (hz : H.mulVec z = 0) (hz0 : z ≠ 0) : IsStopping H (supp z) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]; intro h; exact hz0 (supp_eq_empty.1 h)
  · intro i hi
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hi
    have hjm : j ∈ (supp z).filter (fun j => H i j ≠ 0) := by rw [hj]; simp
    simp only [Finset.mem_filter, mem_supp] at hjm
    have h1 : H.mulVec z i = H i j * z j := by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_single j
      · intro l _ hl
        by_contra hne
        have hl' : l ∈ (supp z).filter (fun j => H i j ≠ 0) := by
          simp only [Finset.mem_filter, mem_supp]
          exact ⟨right_ne_zero_of_mul hne, left_ne_zero_of_mul hne⟩
        rw [hj] at hl'; simp at hl'; exact hl hl'
      · simp
    have : H.mulVec z i = 0 := by rw [hz]; rfl
    rw [h1] at this
    exact mul_ne_zero hjm.2 hjm.1 this

lemma row_mem_dual (C : Submodule F (Fin n → F)) {r : ℕ} (H : Matrix (Fin r) (Fin n) F)
    (hH : C ≤ LinearMap.ker H.mulVecLin) (i : Fin r) : H i ∈ dualCode C := by
  intro c hc
  have := hH hc
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
  have h := congrFun this i
  simpa [Matrix.mulVec] using h

/-- Nonzero dual codewords of an MDS code have weight at least `k + 1`. -/
lemma dual_weight (C : Submodule F (Fin n → F)) (hC : IsMDS C) (v : Fin n → F)
    (hv : v ∈ dualCode C) (hv0 : v ≠ 0) : finrank F C + 1 ≤ (supp v).card := by
  by_contra hlt
  push Not at hlt
  have hne : (supp v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; exact hv0 (supp_eq_empty.1 h)
  obtain ⟨j, hj⟩ := hne
  have hJ : n - finrank F C ≤ (supp v)ᶜ.card := by
    rw [Finset.card_compl]; simp; omega
  obtain ⟨c', hc'0, hc'⟩ := col_solve C hC (supp v)ᶜ hJ (-(col C j))
  set c : Fin n → F := c' + Pi.single j 1 with hcdef
  have hcC : c ∈ C := by
    rw [← ker_piMap C, LinearMap.mem_ker, hcdef, map_add, hc']
    simp [col]
  have h := hv c hcC
  have : v ⬝ᵥ c = v j := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single j]
    · have : c' j = 0 := hc'0 j (by simpa using hj)
      simp [hcdef, this]
    · intro l _ hl
      by_cases hls : l ∈ supp v
      · have : c' l = 0 := hc'0 l (by simpa using hls)
        simp [hcdef, this, hl]
      · rw [mem_supp, not_not] at hls; simp [hls]
    · simp
  rw [this] at h
  exact (mem_supp.1 hj) h

/-- A realizable singly-hitting family gives a good parity-check matrix. -/
lemma good_of_family (C : Submodule F (Fin n → F)) (hC : IsMDS C) {r : ℕ}
    (v : Fin r → Fin n → F) (hv : ∀ i, v i ∈ dualCode C)
    (hA : Hits n (n - finrank F C) r (fun i => supp (v i))) :
    IsGoodPCM C (Matrix.of fun i j => v i j) := by
  set H : Matrix (Fin r) (Fin n) F := Matrix.of fun i j => v i j with hHdef
  have hstop : ∀ S, IsStopping H S → n + 1 ≤ S.card + finrank F C := by
    intro S hS
    by_contra hlt
    push Not at hlt
    obtain ⟨i, hi⟩ := hA S hS.1 (by omega)
    apply hS.2 i
    have : S.filter (fun j => H i j ≠ 0) = supp (v i) ∩ S := by
      rw [← filter_eq_supp_inter]; rfl
    rw [this]; exact hi
  have hCle : C ≤ LinearMap.ker H.mulVecLin := by
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    simp [Matrix.mulVec, hHdef, hv i c hc]
  refine ⟨le_antisymm ?_ hCle, hstop⟩
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  obtain ⟨K, -, hK⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := finrank F C) (by simpa using finrank_le C)
  set y : Fin n → F := fun l => if l ∈ K then x l else 0 with hy
  have hJ : n - finrank F C ≤ Kᶜ.card := by rw [Finset.card_compl]; simp [hK]
  obtain ⟨c', hc'0, hc'⟩ := col_solve C hC Kᶜ hJ (-(piMap C y))
  have hcC : y + c' ∈ C := by
    rw [← ker_piMap C, LinearMap.mem_ker, map_add, hc']; simp
  set z := x - (y + c') with hz
  have hzk : H.mulVec z = 0 := by
    have h2 := hCle hcC
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h2
    rw [hz, Matrix.mulVec_sub, hx, h2, sub_zero]
  by_cases hz0 : z = 0
  · have : x = y + c' := sub_eq_zero.1 hz0
    rw [this]; exact hcC
  · exfalso
    have h1 := hstop _ (stopping_of_ker H z hzk hz0)
    have hsub : supp z ⊆ Kᶜ := by
      intro l hl
      rw [mem_supp] at hl
      rw [Finset.mem_compl]
      intro hlK
      apply hl
      have : c' l = 0 := hc'0 l (by simpa using hlK)
      simp [hz, hy, hlK, this]
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_compl] at h2
    simp [hK] at h2
    have := finrank_le C
    omega

/-- Row supports of a good parity-check matrix form an allowed singly-hitting family. -/
lemma family_of_good (C : Submodule F (Fin n → F)) (hC : IsMDS C) {r : ℕ}
    (H : Matrix (Fin r) (Fin n) F) (hH : IsGoodPCM C H) :
    (∀ i, Allowed (finrank F C) (supp (H i))) ∧ Hits n (n - finrank F C) r (fun i => supp (H i)) := by
  refine ⟨?_, ?_⟩
  · intro i
    by_cases h0 : H i = 0
    · left; rw [h0]; exact supp_eq_empty.2 rfl
    · right; exact dual_weight C hC _ (row_mem_dual C H (le_of_eq hH.1.symm) i) h0
  · intro T hT hTm
    by_contra hno
    push Not at hno
    have hst : IsStopping H T := by
      refine ⟨hT, fun i => ?_⟩
      rw [filter_eq_supp_inter]; exact hno i
    have := hH.2 T hst
    have := finrank_le C
    omega

/-- Any allowed hitting family can be realized by dual codewords (proved later, by cases);
this is the reduction: `stopRed C = sigma n k` follows. -/
theorem stopRed_eq_of_realize (C : Submodule F (Fin n → F)) (hC : IsMDS C)
    (hreal : ∀ r (A : Fin r → Finset (Fin n)), (∀ i, Allowed (finrank F C) (A i)) →
      Hits n (n - finrank F C) r A → ∃ r' ≤ r,
      ∃ v : Fin r' → Fin n → F, (∀ i, v i ∈ dualCode C) ∧
        Hits n (n - finrank F C) r' (fun i => supp (v i))) :
    stopRed C = sigma n (finrank F C) := by
  classical
  set k := finrank F C
  -- the sigma-set is nonempty
  have hne : {r | ∃ A : Fin r → Finset (Fin n), (∀ i, Allowed k (A i)) ∧
      Hits n (n - k) r A}.Nonempty := by
    let U := univ.filter (fun A : Finset (Fin n) => k + 1 ≤ A.card)
    refine ⟨U.card, fun i => (U.equivFin.symm i).1, ?_, ?_⟩
    · intro i; right
      exact (Finset.mem_filter.1 (U.equivFin.symm i).2).2
    · intro T hT hTm
      obtain ⟨t, ht⟩ := hT
      let A := Tᶜ ∪ {t}
      have hAU : A ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        have : A.card = Tᶜ.card + 1 := by
          rw [Finset.card_union_of_disjoint]; · simp
          simp [ht]
        rw [this, Finset.card_compl]; simp
        have := finrank_le C
        omega
      refine ⟨U.equivFin ⟨A, hAU⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      have : A ∩ T = {t} := by
        ext x; by_cases hx : x = t
        · subst hx; simp [A, ht]
        · simp [A, hx]
      rw [this]; simp
  obtain ⟨A, hAall, hAhit⟩ := Nat.sInf_mem hne
  obtain ⟨r', hr', v, hv, hvhit⟩ := hreal _ A hAall hAhit
  have hgood := good_of_family C hC v hv hvhit
  have hle : stopRed C ≤ sigma n k := le_trans (Nat.sInf_le ⟨_, hgood⟩) hr'
  have hne2 : {r | ∃ H : Matrix (Fin r) (Fin n) F, IsGoodPCM C H}.Nonempty := ⟨_, _, hgood⟩
  obtain ⟨H, hH⟩ := Nat.sInf_mem hne2
  have hge : sigma n k ≤ stopRed C := Nat.sInf_le ⟨fun i => supp (H i), family_of_good C hC H hH⟩
  omega


/-! ## Arcs: families of vectors, any `d` of them independent -/

section Arc
open Classical

variable {d N : ℕ}

/-- Any `d` (or fewer) of the vectors are linearly independent. -/
def IsArc (d : ℕ) (g : Fin N → (Fin d → F)) : Prop :=
  ∀ s : Finset (Fin N), s.card ≤ d → LinearIndepOn F g (s : Set (Fin N))

/-- The vectors of the span of `g '' s`, as a finset. -/
noncomputable def spanSet (g : Fin N → (Fin d → F)) (s : Finset (Fin N)) : Finset (Fin d → F) :=
  univ.filter (fun v => v ∈ Submodule.span F (g '' (s : Set (Fin N))))

lemma card_spanSet (g : Fin N → (Fin d → F)) (s : Finset (Fin N))
    (h : LinearIndepOn F g (s : Set (Fin N))) :
    (spanSet g s).card = (Fintype.card F) ^ s.card := by
  unfold spanSet
  rw [← Fintype.card_subtype]
  have h1 := Module.card_eq_pow_finrank (K := F) (V := Submodule.span F (g '' (s : Set (Fin N))))
  have h2 : finrank F (Submodule.span F (g '' (s : Set (Fin N)))) = s.card := by
    rw [Set.image_eq_range, finrank_span_eq_card h]
    simp
  rw [h2] at h1
  rw [← h1]

lemma spanSet_mono (g : Fin N → (Fin d → F)) {s t : Finset (Fin N)} (hst : s ⊆ t) :
    spanSet g s ⊆ spanSet g t := by
  intro v hv
  simp only [spanSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact Submodule.span_mono (Set.image_mono (by exact_mod_cast hst)) hv

lemma arc_disjoint (g : Fin N → (Fin d → F)) (hg : IsArc d g) (B : Finset (Fin N))
    (hB : B.card + 2 ≤ d) {R R' : Fin N} (hR : R ∉ B) (hR' : R' ∉ B) (hne : R ≠ R')
    {v : Fin d → F} (hv : v ∈ Submodule.span F (g '' ((insert R B : Finset _) : Set (Fin N))))
    (hv' : v ∈ Submodule.span F (g '' ((insert R' B : Finset _) : Set (Fin N))))
    (hvB : v ∉ Submodule.span F (g '' (B : Set (Fin N)))) : False := by
  rw [Finset.coe_insert, Set.image_insert_eq] at hv hv'
  have h1 := mem_span_insert_exchange hv hvB
  have h2 : Submodule.span F (insert v (g '' (B : Set (Fin N)))) ≤
      Submodule.span F (insert (g R') (g '' (B : Set (Fin N)))) := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | hx
    · exact hv'
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ hx)
  have h3 := h2 h1
  have hind := hg (insert R (insert R' B)) (by
    rw [Finset.card_insert_of_notMem (by simp [hne, hR]), Finset.card_insert_of_notMem hR']
    omega)
  rw [Finset.coe_insert] at hind
  have := hind.notMem_span_of_insert (by simp [hne, hR])
  apply this
  rw [Finset.coe_insert, Set.image_insert_eq]
  exact h3

/-- The covering count. -/
lemma cover_count (g : Fin N → (Fin d → F)) (hg : IsArc d g) (B : Finset (Fin N))
    (hB : B.card + 2 ≤ d) :
    (Fintype.card F) ^ B.card + Bᶜ.card * ((Fintype.card F) ^ (B.card + 1) - (Fintype.card F) ^ B.card)
      = ((spanSet g B) ∪ Bᶜ.biUnion (fun R => spanSet g (insert R B) \ spanSet g B)).card := by
  have hBi : LinearIndepOn F g (B : Set (Fin N)) := hg B (by omega)
  rw [Finset.card_union_of_disjoint, Finset.card_biUnion, card_spanSet g B hBi]
  · congr 1
    rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    apply Finset.sum_congr rfl
    intro R hR
    rw [Finset.mem_compl] at hR
    rw [Finset.card_sdiff_of_subset (spanSet_mono g (Finset.subset_insert R B)),
      card_spanSet g B hBi, card_spanSet g _ (hg _ (by rw [Finset.card_insert_of_notMem hR]; omega)),
      Finset.card_insert_of_notMem hR]
  · intro R hR R' hR' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, spanSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    rw [Finset.mem_coe, Finset.mem_compl] at hR hR'
    exact arc_disjoint g hg B hB hR hR' hne hv.1 hv'.1 hv.2
  · rw [Finset.disjoint_biUnion_right]
    intro R _
    exact Finset.disjoint_sdiff

lemma cover_le (g : Fin N → (Fin d → F)) (hg : IsArc d g) (B : Finset (Fin N))
    (hB : B.card + 2 ≤ d) :
    (Fintype.card F) ^ B.card + Bᶜ.card * ((Fintype.card F) ^ (B.card + 1) - (Fintype.card F) ^ B.card)
      ≤ (Fintype.card F) ^ d := by
  rw [cover_count g hg B hB]
  have := Finset.card_le_univ ((spanSet g B) ∪ Bᶜ.biUnion (fun R => spanSet g (insert R B) \ spanSet g B))
  simpa [Fintype.card_fun] using this

/-- When `|B| = d - 2` and `q + 1` vectors lie outside `B`, every vector lies in the span of
`B` or in the span of `B` and one more vector. -/
lemma cover_all (g : Fin N → (Fin d → F)) (hg : IsArc d g) (B : Finset (Fin N))
    (hB : B.card + 2 = d) (hc : Bᶜ.card = Fintype.card F + 1) (v : Fin d → F) :
    v ∈ Submodule.span F (g '' (B : Set (Fin N))) ∨
      ∃ R ∉ B, v ∈ Submodule.span F (g '' ((insert R B : Finset _) : Set (Fin N))) := by
  set U := (spanSet g B) ∪ Bᶜ.biUnion (fun R => spanSet g (insert R B) \ spanSet g B)
  have hU : U = univ := by
    apply Finset.eq_univ_of_card
    rw [← cover_count g hg B (le_of_eq hB), hc, Fintype.card_fun, Fintype.card_fin, ← hB]
    set q := Fintype.card F
    have hq : 1 ≤ q := Fintype.card_pos
    have : q ^ (B.card + 1) = q ^ B.card * q := pow_succ _ _
    rw [this, pow_add]
    have h3 : q ^ B.card * q - q ^ B.card = q ^ B.card * (q - 1) := by
      rw [Nat.mul_sub, mul_one]
    rw [h3]
    zify [hq]
    ring
  have hv : v ∈ U := by rw [hU]; exact Finset.mem_univ v
  rcases Finset.mem_union.1 hv with h | h
  · left; simpa [spanSet] using h
  · right
    obtain ⟨R, hR, hR2⟩ := Finset.mem_biUnion.1 h
    refine ⟨R, by simpa using hR, ?_⟩
    have := (Finset.mem_sdiff.1 hR2).1
    simpa [spanSet] using this


lemma arc_unique (g : Fin N → (Fin d → F)) (hg : IsArc d g) (B : Finset (Fin N))
    (hB : B.card + 2 ≤ d) {R R' : Fin N} (hR : R ∉ B) (hR' : R' ∉ B)
    {v : Fin d → F} (hv : v ∈ Submodule.span F (g '' ((insert R B : Finset _) : Set (Fin N))))
    (hv' : v ∈ Submodule.span F (g '' ((insert R' B : Finset _) : Set (Fin N))))
    (hvB : v ∉ Submodule.span F (g '' (B : Set (Fin N)))) : R = R' := by
  by_contra hne
  exact arc_disjoint g hg B hB hR hR' hne hv hv' hvB

/-- Bush-type bound: an arc of `N` vectors in `F^d` (`d ≥ 2`) has `N ≤ q + d - 1`. -/
lemma arc_bound (g : Fin N → (Fin d → F)) (hg : IsArc d g) (hd : 2 ≤ d) :
    N + 1 ≤ Fintype.card F + d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin N)))
    (n := d - 2) (by simp; omega)
  have h := cover_le g hg B (by omega)
  rw [Finset.card_compl, Fintype.card_fin, hB] at h
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set t := q ^ (d - 2)
  have ht : 0 < t := by positivity
  have e1 : q ^ (d - 2 + 1) = t * q := pow_succ _ _
  have e2 : q ^ d = t * (q * q) := by
    rw [← pow_two, ← pow_add]; congr 1; omega
  rw [e1, e2] at h
  have e3 : t * q - t = t * (q - 1) := by rw [Nat.mul_sub, mul_one]
  rw [e3] at h
  have h2 : t * (1 + (N - (d - 2)) * (q - 1)) ≤ t * (q * q) := by
    calc t * (1 + (N - (d - 2)) * (q - 1)) = t + (N - (d - 2)) * (t * (q - 1)) := by ring
      _ ≤ t * (q * q) := h
  have h3 := Nat.le_of_mul_le_mul_left h2 ht
  have h4 : q + 2 ≤ N - (d - 2) := by omega
  have h5 : (q + 2) * (q - 1) ≤ (N - (d - 2)) * (q - 1) := Nat.mul_le_mul_right _ h4
  obtain ⟨p, hp⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  rw [hp] at h3 h5
  simp only [show p + 2 - 1 = p + 1 by omega] at h3 h5
  nlinarith

/-- A fixed-point-free map with `f^[p] = id`, `p` prime, forces `p ∣ card`. -/
lemma dvd_card_of_fpf {α : Type*} [Fintype α] [DecidableEq α] (p : ℕ) [Fact p.Prime]
    (f : α → α) (hf : f^[p] = id) (hfix : ∀ x, f x ≠ x) : p ∣ Fintype.card α := by
  have h := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) (f := f) (by simpa using hf)
  have : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun x => hfix x.1 x.2⟩
  rw [this] at h
  exact Nat.dvd_of_mod_eq_zero h

end Arc


section ArcCount
open Classical

variable {d N : ℕ}

lemma ne_zero_of_arc (g : Fin N → (Fin d → F)) (hg : IsArc d g) (hd : 1 ≤ d) (P : Fin N) :
    LinearIndepOn F g (({P} : Finset (Fin N)) : Set (Fin N)) := hg {P} (by simpa using hd)

/-- Parity: an arc of `q + 2` vectors in `F^3` (with `q ≥ 3`) forces `q` even. -/
theorem arc3_even (g : Fin N → (Fin d → F)) (hg : IsArc d g) (hd : d = 3)
    (hN : N = Fintype.card F + 2) (hq : 3 ≤ Fintype.card F) : 2 ∣ Fintype.card F := by
  subst hd
  -- a vector on no line through a column
  have hlt : (Fintype.card F + 2) * Fintype.card F < Fintype.card F ^ 3 := by
    have h1 : Fintype.card F + 2 < Fintype.card F * Fintype.card F := by nlinarith
    calc (Fintype.card F + 2) * Fintype.card F < Fintype.card F * Fintype.card F * Fintype.card F :=
          Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = Fintype.card F ^ 3 := by ring
  have hcount : (univ.biUnion (fun P : Fin N => spanSet g {P})).card < (univ : Finset (Fin 3 → F)).card := by
    calc (univ.biUnion (fun P : Fin N => spanSet g {P})).card
        ≤ ∑ P : Fin N, (spanSet g {P}).card := Finset.card_biUnion_le
      _ = N * Fintype.card F := by
          rw [Finset.sum_congr rfl (fun P _ => card_spanSet g {P} (ne_zero_of_arc g hg (by norm_num) P))]
          simp
      _ < Fintype.card F ^ 3 := by rw [hN]; exact hlt
      _ = (univ : Finset (Fin 3 → F)).card := by simp
  obtain ⟨Q, -, hQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcount
  have hQP : ∀ P : Fin N, Q ∉ Submodule.span F (g '' (({P} : Finset (Fin N)) : Set (Fin N))) := by
    intro P hP; apply hQ; rw [Finset.mem_biUnion]
    exact ⟨P, Finset.mem_univ _, by simp only [spanSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hP⟩
  have hex : ∀ P : Fin N, ∃ R, R ∉ ({P} : Finset (Fin N)) ∧
      Q ∈ Submodule.span F (g '' ((insert R {P} : Finset _) : Set (Fin N))) := by
    intro P
    rcases cover_all g hg {P} (by simp) (by rw [Finset.card_compl]; simp [hN]) Q with h | h
    · exact absurd h (hQP P)
    · obtain ⟨R, hR, hR2⟩ := h; exact ⟨R, hR, hR2⟩
  let f : Fin N → Fin N := fun P => Classical.choose (hex P)
  have hf : ∀ P, f P ∉ ({P} : Finset (Fin N)) ∧
      Q ∈ Submodule.span F (g '' ((insert (f P) {P} : Finset _) : Set (Fin N))) :=
    fun P => Classical.choose_spec (hex P)
  have hff : ∀ P, f (f P) = P := by
    intro P
    have h1 := hf P
    have h2 := hf (f P)
    have hPne : P ∉ ({f P} : Finset (Fin N)) := by
      have := h1.1; simp only [Finset.mem_singleton] at this ⊢; exact fun h => this h.symm
    have hset : (insert P {f P} : Finset (Fin N)) = insert (f P) {P} := Finset.pair_comm _ _
    exact arc_unique g hg {f P} (by simp) h2.1 hPne h2.2 (by rw [hset]; exact h1.2) (hQP (f P))
  have h2 := dvd_card_of_fpf 2 f (by funext P; simp [hff]) (fun P h => by
    have := (hf P).1; rw [h] at this; simp at this)
  rw [Fintype.card_fin, hN] at h2
  omega

/-- Triples: pairs from `O` are grouped in threes by a vector `Q`. -/
theorem arc4_three_dvd (g : Fin N → (Fin d → F)) (hg : IsArc d g) (hd : d = 4)
    (hN : N = Fintype.card F + 3) (Q : Fin d → F) (O : Finset (Fin N))
    (hQ : ∀ P ∈ O, ∀ P' ∈ O, P ≠ P' →
      Q ∉ Submodule.span F (g '' (({P, P'} : Finset (Fin N)) : Set (Fin N))))
    (hO : ∀ P ∈ O, ∀ P' ∈ O, P ≠ P' → ∀ R, R ∉ ({P, P'} : Finset (Fin N)) →
      Q ∈ Submodule.span F (g '' ((insert R {P, P'} : Finset _) : Set (Fin N))) → R ∈ O) :
    3 ∣ O.card * O.card - O.card := by
  subst hd
  have hex : ∀ x : O.offDiag, ∃ R, R ∉ ({x.1.1, x.1.2} : Finset (Fin N)) ∧
      Q ∈ Submodule.span F (g '' ((insert R {x.1.1, x.1.2} : Finset _) : Set (Fin N))) := by
    intro x
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 x.2
    rcases cover_all g hg {x.1.1, x.1.2} (by rw [Finset.card_pair h3])
      (by rw [Finset.card_compl, Finset.card_pair h3]; simp [hN]) Q with h | h
    · exact absurd h (hQ _ h1 _ h2 h3)
    · obtain ⟨R, hR, hR2⟩ := h; exact ⟨R, hR, hR2⟩
  let third : O.offDiag → Fin N := fun x => Classical.choose (hex x)
  have hthird : ∀ x, third x ∉ ({x.1.1, x.1.2} : Finset (Fin N)) ∧
      Q ∈ Submodule.span F (g '' ((insert (third x) {x.1.1, x.1.2} : Finset _) : Set (Fin N))) :=
    fun x => Classical.choose_spec (hex x)
  have hmem : ∀ x : O.offDiag, (x.1.2, third x) ∈ O.offDiag := by
    intro x
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 x.2
    have ht := hthird x
    refine Finset.mem_offDiag.2 ⟨h2, hO _ h1 _ h2 h3 _ ht.1 ht.2, ?_⟩
    intro h; apply ht.1; simp only at h; rw [← h]; simp
  let f : O.offDiag → O.offDiag := fun x => ⟨(x.1.2, third x), hmem x⟩
  have huniq : ∀ (x : O.offDiag) (R : Fin N), R ∉ ({x.1.1, x.1.2} : Finset (Fin N)) →
      Q ∈ Submodule.span F (g '' ((insert R {x.1.1, x.1.2} : Finset _) : Set (Fin N))) →
      third x = R := by
    intro x R hR hQR
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 x.2
    have ht := hthird x
    exact arc_unique g hg {x.1.1, x.1.2} (by rw [Finset.card_pair h3]) ht.1 hR ht.2 hQR
      (hQ _ h1 _ h2 h3)
  have hrot : ∀ x : O.offDiag, third (f x) = x.1.1 := by
    intro x
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 x.2
    have ht := hthird x
    have hxt : x.1.1 ∉ ({x.1.2, third x} : Finset (Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨h3, fun h => ht.1 ?_⟩; rw [← h]; simp
    have hset : (insert x.1.1 {x.1.2, third x} : Finset (Fin N)) =
        insert (third x) {x.1.1, x.1.2} := by ext y; simp; tauto
    exact huniq (f x) x.1.1 hxt (by rw [hset]; exact ht.2)
  have hf3 : f^[3] = id := by
    funext x
    simp only [Function.iterate_succ, Function.comp, Function.iterate_zero, id]
    apply Subtype.ext
    show ((f (f x)).1.2, third (f (f x))) = x.1
    rw [show (f (f x)).1.2 = third (f x) from rfl, hrot x, hrot (f x)]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := dvd_card_of_fpf 3 f hf3 (fun x hx => by
    obtain ⟨-, -, h3⟩ := Finset.mem_offDiag.1 x.2
    have := congrArg (fun y : O.offDiag => y.1.1) hx
    exact h3 this.symm)
  rw [Fintype.card_coe, Finset.offDiag_card] at h
  exact h


lemma lines_inter (g : Fin N → (Fin d → F)) (hg : IsArc d g) (hd : 2 ≤ d) {a b : Fin N}
    (hab : a ≠ b) : (spanSet g {a} ∩ spanSet g {b}).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro u hu v hv
  have key : ∀ w ∈ spanSet g {a} ∩ spanSet g {b}, w = 0 := by
    intro w hw
    simp only [Finset.mem_inter, spanSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    by_contra hw0
    exact arc_disjoint g hg ∅ (by simpa using hd) (Finset.notMem_empty a) (Finset.notMem_empty b) hab
      (by simpa using hw.1) (by simpa using hw.2) (by simpa using hw0)
  rw [key u hu, key v hv]

/-- Three divides `q` for a `(q+3)`-arc in `F^4`, `q ≥ 4`. -/
theorem arc4_three_dvd_q (g : Fin N → (Fin d → F)) (hg : IsArc d g) (hd : d = 4)
    (hN : N = Fintype.card F + 3) (hq : 4 ≤ Fintype.card F) : 3 ∣ Fintype.card F := by
  subst hd
  have h3 : Nat.Prime 3 := Nat.prime_three
  -- Step 3: a vector in the span of no pair
  let L : Fin N → Finset (Fin 4 → F) := fun P => spanSet g {P}
  let M : Finset (Fin N) → Finset (Fin 4 → F) := fun S => spanSet g S \ S.biUnion L
  have hL : ∀ P, (L P).card = Fintype.card F := fun P => by
    simpa using card_spanSet g {P} (ne_zero_of_arc g hg (by norm_num) P)
  obtain ⟨p, hp⟩ : ∃ p, Fintype.card F = p + 1 := ⟨Fintype.card F - 1, by omega⟩
  have hM : ∀ S ∈ Finset.powersetCard 2 (univ : Finset (Fin N)), (M S).card ≤ p * p := by
    intro S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hS).2
    have hsub : ({a, b} : Finset (Fin N)).biUnion L ⊆ spanSet g {a, b} := by
      intro v hv
      obtain ⟨P, hP, hvP⟩ := Finset.mem_biUnion.1 hv
      exact spanSet_mono g (Finset.singleton_subset_iff.2 hP) hvP
    have hcS := card_spanSet g {a, b} (hg _ (by rw [Finset.card_pair hab]; norm_num))
    rw [Finset.card_pair hab] at hcS
    have hU : 2 * Fintype.card F ≤ (({a, b} : Finset (Fin N)).biUnion L).card + 1 := by
      rw [Finset.biUnion_insert, Finset.singleton_biUnion]
      have hi : (L a ∩ L b).card ≤ 1 := lines_inter g hg (by norm_num) hab
      have hu := Finset.card_union_add_card_inter (L a) (L b)
      rw [hL a, hL b] at hu
      omega
    have hMc : (M {a, b}).card = (spanSet g {a, b}).card - (({a, b} : Finset (Fin N)).biUnion L).card :=
      Finset.card_sdiff_of_subset hsub
    rw [hMc, hcS, hp]
    rw [hp] at hU
    have : (p + 1) ^ 2 = p * p + 2 * p + 1 := by ring
    omega
  have hcount : ((univ.biUnion L) ∪ (Finset.powersetCard 2 (univ : Finset (Fin N))).biUnion M).card
      < (univ : Finset (Fin 4 → F)).card := by
    calc _ ≤ (univ.biUnion L).card + ((Finset.powersetCard 2 (univ : Finset (Fin N))).biUnion M).card :=
          Finset.card_union_le _ _
      _ ≤ N * (p + 1) + N.choose 2 * (p * p) := by
          gcongr
          · calc (univ.biUnion L).card ≤ ∑ P : Fin N, (L P).card := Finset.card_biUnion_le
              _ = N * (p + 1) := by simp [hL, hp]
          · calc _ ≤ ∑ S ∈ Finset.powersetCard 2 (univ : Finset (Fin N)), (M S).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ S ∈ Finset.powersetCard 2 (univ : Finset (Fin N)), p * p := Finset.sum_le_sum hM
              _ = N.choose 2 * (p * p) := by simp
      _ < (p + 1) ^ 4 := by
          have h2c : 2 * N.choose 2 = N * (N - 1) := by
            rw [Nat.choose_two_right]
            exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self N)
          rw [hN, hp] at h2c ⊢
          have hN1 : p + 1 + 3 - 1 = p + 3 := by omega
          rw [hN1] at h2c
          have hp3 : 3 ≤ p := by omega
          obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
          have key : 2 * ((r + 3 + 1 + 3) * (r + 3 + 1)) + (r + 3 + 1 + 3) * (r + 3 + 3) * ((r + 3) * (r + 3))
              < 2 * (r + 3 + 1) ^ 4 := by
            ring_nf; nlinarith [sq_nonneg (r * r), sq_nonneg r, Nat.zero_le (r * r * r)]
          nlinarith [key, h2c]
      _ = (univ : Finset (Fin 4 → F)).card := by simp [hp]
  obtain ⟨Q, -, hQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcount
  have hQpair : ∀ P P' : Fin N, P ≠ P' →
      Q ∉ Submodule.span F (g '' (({P, P'} : Finset (Fin N)) : Set (Fin N))) := by
    intro P P' hne hQs
    apply hQ
    have hQS : Q ∈ spanSet g {P, P'} := by simpa [spanSet] using hQs
    by_cases hQL : Q ∈ ({P, P'} : Finset (Fin N)).biUnion L
    · obtain ⟨R, -, hR⟩ := Finset.mem_biUnion.1 hQL
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨R, Finset.mem_univ _, hR⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.2 ⟨{P, P'}, ?_, Finset.mem_sdiff.2 ⟨hQS, hQL⟩⟩
      rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, Finset.card_pair hne⟩
  have hstep3 := arc4_three_dvd g hg rfl hN Q univ (fun P _ P' _ h => hQpair P P' h)
    (fun _ _ _ _ _ _ _ _ => Finset.mem_univ _)
  -- Step 4: Q = g A + g B
  have hN2 : 2 ≤ N := by omega
  let A : Fin N := ⟨0, by omega⟩
  let B : Fin N := ⟨1, by omega⟩
  have hAB : A ≠ B := by simp [A, B, Fin.ext_iff]
  let O : Finset (Fin N) := univ \ {A, B}
  have hOc : O.card = Fintype.card F + 1 := by
    simp only [O]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hAB, hN]
    omega
  -- independence of A, B with two more from O
  have hind : ∀ P ∈ O, ∀ P' ∈ O, P ≠ P' → LinearIndepOn F g
      ((({A, B, P, P'} : Finset (Fin N))) : Set (Fin N)) := by
    intro P hP P' hP' hne
    simp only [O, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hP hP'
    apply hg
    rw [Finset.card_insert_of_notMem (by simp [hAB, Ne.symm hP.1, Ne.symm hP'.1]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hP.2, Ne.symm hP'.2]),
      Finset.card_pair hne]
  set Q4 : Fin 4 → F := g A + g B with hQ4
  have hspan_sub : ∀ (X Y : Finset (Fin N)), X ⊆ Y →
      Submodule.span F (g '' (X : Set (Fin N))) ≤ Submodule.span F (g '' (Y : Set (Fin N))) :=
    fun X Y h => Submodule.span_mono (Set.image_mono (by exact_mod_cast h))
  have hgmem : ∀ (Y : Finset (Fin N)) (y : Fin N), y ∈ Y →
      g y ∈ Submodule.span F (g '' (Y : Set (Fin N))) :=
    fun Y y hy => Submodule.subset_span ⟨y, by exact_mod_cast hy, rfl⟩
  have hQ4pair : ∀ P ∈ O, ∀ P' ∈ O, P ≠ P' →
      Q4 ∉ Submodule.span F (g '' (({P, P'} : Finset (Fin N)) : Set (Fin N))) := by
    intro P hP P' hP' hne hQs
    have hi := hind P hP P' hP' hne
    have hAnot : A ∉ ({B, P, P'} : Finset (Fin N)) := by
      simp only [O, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hP hP' ⊢
      exact ⟨hAB, Ne.symm hP.1, Ne.symm hP'.1⟩
    rw [Finset.coe_insert] at hi
    apply hi.notMem_span_of_insert hAnot
    have : g A = Q4 - g B := by rw [hQ4]; abel
    rw [this]
    exact Submodule.sub_mem _ (hspan_sub {P, P'} {B, P, P'} (by intro x; simp; tauto) hQs)
      (hgmem _ B (by simp))
  have hO4 : ∀ P ∈ O, ∀ P' ∈ O, P ≠ P' → ∀ R, R ∉ ({P, P'} : Finset (Fin N)) →
      Q4 ∈ Submodule.span F (g '' ((insert R {P, P'} : Finset _) : Set (Fin N))) → R ∈ O := by
    intro P hP P' hP' hne R hR hQR
    have hi := hind P hP P' hP' hne
    simp only [O, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    have hP0 := hP; have hP0' := hP'
    simp only [O, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hP0 hP0'
    constructor
    · rintro rfl
      -- g B ∈ span {A, P, P'}
      have hset : (({A, B, P, P'} : Finset (Fin N)) : Set (Fin N)) =
          insert B ((({A, P, P'} : Finset (Fin N))) : Set (Fin N)) := by
        ext x; simp; tauto
      rw [hset] at hi
      apply hi.notMem_span_of_insert (by simp [Ne.symm hAB, Ne.symm hP0.2, Ne.symm hP0'.2])
      have : g B = Q4 - g A := by rw [hQ4]; abel
      rw [this]
      exact Submodule.sub_mem _ hQR (hgmem _ A (by simp))
    · rintro rfl
      rw [Finset.coe_insert] at hi
      apply hi.notMem_span_of_insert (by simp [hAB, Ne.symm hP0.1, Ne.symm hP0'.1])
      have : g A = Q4 - g B := by rw [hQ4]; abel
      rw [this]
      exact Submodule.sub_mem _ hQR (hgmem _ B (by simp))
  have hstep4 := arc4_three_dvd g hg rfl hN Q4 O hQ4pair hO4
  rw [Finset.card_univ, Fintype.card_fin, hN] at hstep3
  rw [hOc] at hstep4
  have e3 : (Fintype.card F + 3) * (Fintype.card F + 3) - (Fintype.card F + 3)
      = (Fintype.card F + 3) * (Fintype.card F + 2) := by
    apply Nat.sub_eq_of_eq_add; ring
  have e4 : (Fintype.card F + 1) * (Fintype.card F + 1) - (Fintype.card F + 1)
      = (Fintype.card F + 1) * Fintype.card F := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [e3] at hstep3
  rw [e4] at hstep4
  rcases (Nat.Prime.dvd_mul h3).1 hstep3 with h | h <;>
  rcases (Nat.Prime.dvd_mul h3).1 hstep4 with h' | h' <;> omega

end ArcCount


/-! ## Realizing supports -/

lemma col_arc (C : Submodule F (Fin n → F)) (hC : IsMDS C) : IsArc (n - finrank F C) (col C) :=
  fun s hs => col_indep C hC s hs

/-- A functional on `F^m` gives a dual codeword. -/
lemma dual_of_functional (C : Submodule F (Fin n → F)) (f : (Fin (n - finrank F C) → F) →ₗ[F] F) :
    (fun j => f (col C j)) ∈ dualCode C := by
  intro c hc
  have h : piMap C c = 0 := by rw [← LinearMap.mem_ker, ker_piMap]; exact hc
  rw [piMap_apply_sum] at h
  have := congrArg f h
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
  simp only [dotProduct]
  rw [← this]
  apply Finset.sum_congr rfl; intro j _; ring

/-- Every set of size `k + 1` is the support of a dual codeword. -/
theorem realize_base (C : Submodule F (Fin n → F)) (hC : IsMDS C) (Y : Finset (Fin n))
    (hY : Y.card = finrank F C + 1) : ∃ v ∈ dualCode C, supp v = Y := by
  classical
  set k := finrank F C
  set m := n - k
  have hkn : k + 1 ≤ n := by have := Finset.card_le_univ Y; simp at this; omega
  have hg := col_arc C hC
  have hYc : Yᶜ.card + 1 = m := by rw [Finset.card_compl]; simp; omega
  -- span of the columns outside Y is a proper subspace
  have hspanY : ∀ j ∈ Y, Submodule.span F (col C '' ((insert j Yᶜ : Finset _) : Set (Fin n))) = ⊤ := by
    intro j hj
    have hjc : j ∉ Yᶜ := by simpa using hj
    have hind := hg (insert j Yᶜ) (by rw [Finset.card_insert_of_notMem hjc]; omega)
    rw [Set.image_eq_range]
    apply LinearIndependent.span_eq_top_of_card_eq_finrank' hind
    simp only [finrank_fin_fun, Finset.coe_sort_coe, Fintype.card_coe]
    rw [Finset.card_insert_of_notMem hjc]; omega
  have hne : Y.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨j0, hj0⟩ := hne
  have hlt : Submodule.span F (col C '' ((Yᶜ : Finset (Fin n)) : Set (Fin n))) < ⊤ := by
    apply lt_of_le_of_ne le_top
    intro htop
    have hjc : j0 ∉ Yᶜ := by simpa using hj0
    have hind := hg (insert j0 Yᶜ) (by rw [Finset.card_insert_of_notMem hjc]; omega)
    rw [Finset.coe_insert] at hind
    apply hind.notMem_span_of_insert (by simpa using hj0)
    rw [htop]; trivial
  obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  refine ⟨fun j => f (col C j), dual_of_functional C f, ?_⟩
  ext j
  rw [mem_supp]
  constructor
  · intro h
    by_contra hjY
    apply h
    have : col C j ∈ Submodule.span F (col C '' ((Yᶜ : Finset (Fin n)) : Set (Fin n))) :=
      Submodule.subset_span ⟨j, by simpa using hjY, rfl⟩
    exact hfle this
  · intro hjY hf
    apply hf0
    have hle : Submodule.span F (col C '' ((insert j Yᶜ : Finset _) : Set (Fin n))) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      rw [Finset.coe_insert] at hl
      rcases hl with rfl | hl
      · exact hf
      · exact hfle (Submodule.subset_span ⟨l, hl, rfl⟩)
    rw [hspanY j hjY] at hle
    refine LinearMap.ext fun x => ?_
    have := hle (Submodule.mem_top (x := x))
    simpa using this

/-- If `k ≤ q - 2`, every set of size at least `k + 1` is a dual support. -/
theorem realize_all (C : Submodule F (Fin n → F)) (hC : IsMDS C)
    (hk : finrank F C + 2 ≤ Fintype.card F) :
    ∀ t (W : Finset (Fin n)), W.card = finrank F C + 1 + t → ∃ v ∈ dualCode C, supp v = W := by
  classical
  set k := finrank F C
  intro t
  induction t with
  | zero => intro W hW; exact realize_base C hC W hW
  | succ t ih =>
    intro W hW
    have hWne : W.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨j, hj⟩ := hWne
    obtain ⟨x, hx, hxs⟩ := ih (W.erase j) (by rw [Finset.card_erase_of_mem hj]; omega)
    obtain ⟨Z, hZW, hZ⟩ := Finset.exists_subset_card_eq (s := W.erase j) (n := k)
      (by rw [Finset.card_erase_of_mem hj]; omega)
    have hjZ : j ∉ Z := fun h => by simpa using hZW h
    obtain ⟨y, hy, hys⟩ := realize_base C hC (insert j Z) (by rw [Finset.card_insert_of_notMem hjZ, hZ])
    let Bad : Finset F := insert 0 (Z.image (fun l => -(x l) / (y l)))
    have hBad : Bad.card < (univ : Finset F).card := by
      calc Bad.card ≤ (Z.image (fun l => -(x l) / (y l))).card + 1 := Finset.card_insert_le _ _
        _ ≤ Z.card + 1 := by gcongr; exact Finset.card_image_le
        _ < (univ : Finset F).card := by rw [Finset.card_univ]; omega
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad
    have hc0 : c ≠ 0 := fun h => hc (by rw [h]; exact Finset.mem_insert_self _ _)
    refine ⟨x + c • y, Submodule.add_mem _ hx (Submodule.smul_mem _ _ hy), ?_⟩
    have hxj : ∀ l, x l ≠ 0 ↔ l ∈ W.erase j := fun l => by rw [← mem_supp, hxs]
    have hyj : ∀ l, y l ≠ 0 ↔ l ∈ insert j Z := fun l => by rw [← mem_supp, hys]
    ext l
    rw [mem_supp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlj : l = j
    · subst hlj
      have hx0 : x l = 0 := by by_contra h; have := (hxj l).1 h; simp at this
      have hy0 : y l ≠ 0 := (hyj l).2 (Finset.mem_insert_self _ _)
      simp [hx0, hc0, hy0, hj]
    · by_cases hlZ : l ∈ Z
      · have hlW : l ∈ W := Finset.mem_of_mem_erase (hZW hlZ)
        simp only [hlW, iff_true]
        intro h
        have hy0 : y l ≠ 0 := (hyj l).2 (Finset.mem_insert_of_mem hlZ)
        apply hc
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_image]
        refine ⟨l, hlZ, ?_⟩
        rw [div_eq_iff hy0]
        linear_combination -h
      · have hy0 : y l = 0 := by
          by_contra h; have := (hyj l).1 h
          simp [hlj, hlZ] at this
        simp only [hy0, mul_zero, add_zero]
        rw [hxj l, Finset.mem_erase]
        simp [hlj]

/-! ## Rank bound -/

lemma rank_bound (C : Submodule F (Fin n → F)) {r : ℕ} (H : Matrix (Fin r) (Fin n) F)
    (hH : LinearMap.ker H.mulVecLin = C) : n ≤ r + finrank F C := by
  have h := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rw [hH, finrank_fin_fun] at h
  have h2 := Submodule.finrank_le (LinearMap.range H.mulVecLin)
  rw [finrank_fin_fun] at h2
  omega


/-! ## Puncturing and the nonexistence of long MDS codes with `k = q - 1` -/

/-- Restriction to the first `t` coordinates. -/
noncomputable def restr {t : ℕ} (ht : t ≤ n) : (Fin n → F) →ₗ[F] (Fin t → F) :=
  LinearMap.funLeft F F (Fin.castLE ht)

lemma card_tail {t : ℕ} (ht : t ≤ n) :
    (univ.filter (fun j : Fin n => t ≤ j.val)).card ≤ n - t := by
  have hsub : univ.image (Fin.castLE ht) ⊆ (univ.filter (fun j : Fin n => t ≤ j.val))ᶜ := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
    simp [Fin.castLE, i.2]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Fin.castLE_injective ht), Finset.card_compl,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
  have h2 := Finset.card_le_univ (univ.filter (fun j : Fin n => t ≤ j.val))
  rw [Fintype.card_fin] at h2
  omega

lemma supp_restr_bound {t : ℕ} (ht : t ≤ n) (c : Fin n → F) :
    (supp c).card ≤ (supp (restr ht c)).card + (n - t) := by
  have hsub : supp c ⊆ (supp (restr ht c)).image (Fin.castLE ht) ∪
      univ.filter (fun j : Fin n => t ≤ j.val) := by
    intro j hj
    by_cases hjt : t ≤ j.val
    · exact Finset.mem_union_right _ (by simp [hjt])
    · apply Finset.mem_union_left
      push Not at hjt
      rw [Finset.mem_image]
      refine ⟨⟨j.val, hjt⟩, ?_, by simp [Fin.castLE]⟩
      rw [mem_supp] at hj ⊢
      simpa [restr, LinearMap.funLeft, Fin.castLE] using hj
  calc (supp c).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ((supp (restr ht c)).image (Fin.castLE ht)).card +
        (univ.filter (fun j : Fin n => t ≤ j.val)).card := Finset.card_union_le _ _
    _ ≤ (supp (restr ht c)).card + (n - t) := by
        gcongr
        · exact Finset.card_image_le
        · exact card_tail ht

theorem puncture (C : Submodule F (Fin n → F)) (hC : IsMDS C) {t : ℕ} (ht : t ≤ n)
    (hkt : finrank F C ≤ t) :
    finrank F (C.map (restr ht)) = finrank F C ∧ IsMDS (C.map (restr ht)) := by
  have hinj : Function.Injective ((restr ht).comp C.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra hne
    have hc0 : (c : Fin n → F) ≠ 0 := fun h => hne (Subtype.ext h)
    have h1 := hC c c.2 hc0
    have h2 := supp_restr_bound ht (c : Fin n → F)
    have h3 : restr ht (c : Fin n → F) = 0 := hc
    rw [h3, supp_eq_empty.2 rfl, Finset.card_empty] at h2
    omega
  have hfr : finrank F (C.map (restr ht)) = finrank F C := by
    have := LinearMap.finrank_range_of_inj hinj
    rwa [LinearMap.range_comp, Submodule.range_subtype] at this
  refine ⟨hfr, ?_⟩
  intro v hv hv0
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hv
  have hc0 : c ≠ 0 := by rintro rfl; exact hv0 (map_zero _)
  have h1 := hC c hc hc0
  have h2 := supp_restr_bound ht c
  rw [hfr]
  omega

theorem no_long_exceptional (C : Submodule F (Fin n → F)) (hC : IsMDS C)
    (hk : finrank F C + 1 = Fintype.card F) (hn : Fintype.card F + 3 ≤ n)
    (hq : 3 ≤ Fintype.card F) : False := by
  -- parity from the puncture of length q + 2
  have ht2 : Fintype.card F + 2 ≤ n := by omega
  obtain ⟨hfr2, hM2⟩ := puncture C hC ht2 (by omega)
  have h2 := arc3_even (col (C.map (restr ht2))) (col_arc _ hM2) (by omega) rfl hq
  have hq4 : 4 ≤ Fintype.card F := by omega
  obtain ⟨hfr3, hM3⟩ := puncture C hC hn (by omega)
  have h3 := arc4_three_dvd_q (col (C.map (restr hn))) (col_arc _ hM3) (by omega) rfl hq4
  obtain ⟨p, -, e, hp, hpe⟩ := FiniteField.card' F
  rw [hpe] at h2 h3
  have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow h2)
  have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.prime_three.dvd_of_dvd_pow h3)
  omega


/-! ## Combinatorial conversions for the case `k = q - 1` -/

section Comb

variable {r : ℕ}

/-- Replace full sets by the empty set. -/
lemma hits_drop_full (m : ℕ) (A : Fin r → Finset (Fin n)) (hA : Hits n m r A)
    (hcov : ∀ t : Fin n, ∃ j, t ∈ A j ∧ A j ≠ univ) :
    Hits n m r (fun i => if A i = univ then ∅ else A i) := by
  intro T hT hTm
  obtain ⟨i, hi⟩ := hA T hT hTm
  by_cases hfull : A i = univ
  · rw [hfull, Finset.univ_inter] at hi
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hi
    obtain ⟨j, hj, hj'⟩ := hcov t
    refine ⟨j, ?_⟩
    show ((if A j = univ then ∅ else A j) ∩ {t}).card = 1
    rw [if_neg hj', Finset.inter_singleton_of_mem hj]; simp
  · exact ⟨i, by show ((if A i = univ then ∅ else A i) ∩ T).card = 1
                 rw [if_neg hfull]; exact hi⟩

lemma card_le_of_two_out (A : Finset (Fin n)) {a b : Fin n} (hab : a ≠ b) (ha : a ∉ A) (hb : b ∉ A) :
    A.card + 2 ≤ n := by
  have hsub : A ⊆ (univ.erase a).erase b := by
    intro x hx; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => hb (h ▸ hx), fun h => ha (h ▸ hx)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simp [Ne.symm hab]), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at this
  have h1 : 2 ≤ n := by
    have := Finset.card_le_univ ({a, b} : Finset (Fin n))
    rw [Finset.card_pair hab, Fintype.card_fin] at this; exact this
  omega

/-- Case `m = 2`: every point is in a non-full member. -/
lemma cover_m2 (A : Fin r → Finset (Fin n)) (hn : 3 ≤ n)
    (hall : ∀ i, Allowed (n - 2) (A i)) (hA : Hits n 2 r A) :
    ∀ t : Fin n, ∃ j, t ∈ A j ∧ A j ≠ univ := by
  intro t
  obtain ⟨u, w, hut, hwt, huw⟩ : ∃ u w : Fin n, u ≠ t ∧ w ≠ t ∧ u ≠ w := by
    have h3 : 2 ≤ (univ.erase t).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.1 h3
    exact ⟨u, w, (Finset.mem_erase.1 hu).1, (Finset.mem_erase.1 hw).1, huw⟩
  obtain ⟨j, hj⟩ := hA {u, w} (by simp) (by rw [Finset.card_pair huw])
  refine ⟨j, ?_, ?_⟩
  · by_contra htj
    -- one of u, w is also missing
    have : u ∉ A j ∨ w ∉ A j := by
      by_contra h; push Not at h
      have : A j ∩ {u, w} = {u, w} := by
        ext x; simp; rintro (rfl | rfl) <;> simp [h.1, h.2]
      rw [this, Finset.card_pair huw] at hj; omega
    have hne : (A j).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h] at hj; simp at hj
    rcases hall j with h | h
    · rw [h] at hne; simp at hne
    rcases this with h1 | h1
    · have := card_le_of_two_out (A j) hut.symm htj h1; omega
    · have := card_le_of_two_out (A j) hwt.symm htj h1; omega
  · intro h; rw [h, Finset.univ_inter, Finset.card_pair huw] at hj; omega

/-- Case `m = 3`: every point lies in a member of size `n - 2`. -/
lemma tri_witness (A : Fin r → Finset (Fin n)) (hn : 4 ≤ n)
    (hall : ∀ i, Allowed (n - 3) (A i)) (hA : Hits n 3 r A) :
    ∀ t : Fin n, ∃ j, t ∈ A j ∧ (A j).card + 2 = n := by
  intro t
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := univ.erase t) (n := 3)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
  have htT : t ∉ T := fun h => by simpa using hT h
  obtain ⟨j, hj⟩ := hA T (by rw [← Finset.card_pos]; omega) (by omega)
  have hne : (A j).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h] at hj; simp at hj
  have hTd : (T \ A j).card = 2 := by
    have := Finset.card_sdiff_add_card_inter T (A j)
    rw [Finset.inter_comm] at hj; omega
  obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.1 hTd
  have ha : a ∉ A j := by have : a ∈ T \ A j := by rw [hTab]; simp
                          exact (Finset.mem_sdiff.1 this).2
  have hb : b ∉ A j := by have : b ∈ T \ A j := by rw [hTab]; simp
                          exact (Finset.mem_sdiff.1 this).2
  have h2 := card_le_of_two_out (A j) hab ha hb
  have h3 : n - 3 + 1 ≤ (A j).card := by
    rcases hall j with h | h
    · rw [h] at hne; simp at hne
    · exact h
  refine ⟨j, ?_, by omega⟩
  by_contra htj
  -- three points outside `A j`
  have hsub : A j ⊆ ((univ.erase a).erase b).erase t := by
    intro x hx; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => htj (h ▸ hx), fun h => hb (h ▸ hx), fun h => ha (h ▸ hx)⟩
  have hat : a ≠ t := fun h => htT (by have : a ∈ T \ A j := by rw [hTab]; simp
                                       rw [← h]; exact (Finset.mem_sdiff.1 this).1)
  have hbt : b ≠ t := fun h => htT (by have : b ∈ T \ A j := by rw [hTab]; simp
                                       rw [← h]; exact (Finset.mem_sdiff.1 this).1)
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simp [Ne.symm hat, Ne.symm hbt]),
    Finset.card_erase_of_mem (by simp [Ne.symm hab]), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at this
  omega

/-- Case `m = 3`: one member of size `n - 1` can be replaced by one of size `n - 2`. -/
lemma tri_step (A : Fin r → Finset (Fin n)) (hn : 4 ≤ n)
    (hall : ∀ i, Allowed (n - 3) (A i)) (hA : Hits n 3 r A) (i0 : Fin r)
    (hi0 : (A i0).card + 1 = n) :
    ∃ S : Finset (Fin n), S.card + 2 = n ∧ Hits n 3 r (Function.update A i0 S) := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ A i0 := by
    by_contra h; push Not at h
    have : A i0 = univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ, Fintype.card_fin] at hi0; omega
  have hAi0 : A i0 = univ.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; rw [Finset.mem_erase]; exact ⟨fun h => hx (h ▸ hy), Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j, hxj, hjc⟩ := tri_witness A hn hall hA x
  have hj0 : j ≠ i0 := by rintro rfl; omega
  obtain ⟨c, hc⟩ : ∃ c, c ∉ A j := by
    by_contra h; push Not at h
    have : A j = univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ, Fintype.card_fin] at hjc; omega
  have hxc : x ≠ c := fun h => hc (h ▸ hxj)
  have hjxc : A j ∩ {x, c} = {x} := by
    ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, rfl | rfl⟩; · rfl
      · exact absurd hy hc
    · rintro rfl; exact ⟨hxj, Or.inl rfl⟩
  refine ⟨(univ.erase x).erase c, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem (by simp [Ne.symm hxc]), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]; omega
  intro T hT hTm
  obtain ⟨i, hi⟩ := hA T hT hTm
  by_cases hii : i = i0
  · subst hii
    rw [hAi0] at hi
    by_cases hcT : c ∈ T
    · -- `T ⊆ {x, c}`
      have hTsub : ∀ y ∈ T, y = x ∨ y = c := by
        intro y hy
        by_contra hyc; push Not at hyc
        have h1 : y ∈ univ.erase x ∩ T := by simp [hyc.1, hy]
        have h2 : c ∈ univ.erase x ∩ T := by simp [Ne.symm hxc, hcT]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hi
        rw [hz] at h1 h2; simp at h1 h2; exact hyc.2 (h1.trans h2.symm)
      by_cases hxT : x ∈ T
      · have : T = {x, c} := by
          ext y; constructor
          · intro hy; rcases hTsub y hy with rfl | rfl <;> simp
          · intro hy; simp at hy; rcases hy with rfl | rfl; · exact hxT
            · exact hcT
        refine ⟨j, ?_⟩
        rw [Function.update_of_ne hj0, this, hjxc]; simp
      · have : T = {c} := by
          ext y; constructor
          · intro hy; rcases hTsub y hy with rfl | rfl; · exact absurd hy hxT
            · simp
          · intro hy; simp at hy; rw [hy]; exact hcT
        obtain ⟨j', hj', hj'c⟩ := tri_witness A hn hall hA c
        have hj'0 : j' ≠ i := by rintro rfl; omega
        refine ⟨j', ?_⟩
        rw [Function.update_of_ne hj'0, this, Finset.inter_singleton_of_mem hj']; simp
    · refine ⟨i, ?_⟩
      rw [Function.update_self]
      have : (univ.erase x).erase c ∩ T = univ.erase x ∩ T := by
        ext y; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨⟨_, h⟩, hy⟩; exact ⟨h, hy⟩
        · rintro ⟨h, hy⟩; exact ⟨⟨fun hyc => hcT (hyc ▸ hy), h⟩, hy⟩
      rw [this]; exact hi
  · exact ⟨i, by rw [Function.update_of_ne hii]; exact hi⟩

lemma tri_convert (hn : 4 ≤ n) : ∀ (c : ℕ) (A : Fin r → Finset (Fin n)),
    (univ.filter (fun i => (A i).card + 1 = n)).card = c →
    (∀ i, Allowed (n - 3) (A i)) → Hits n 3 r A →
    ∃ A' : Fin r → Finset (Fin n), (∀ i, A' i = ∅ ∨ (A' i).card + 2 = n ∨ A' i = univ) ∧
      (∀ i, Allowed (n - 3) (A' i)) ∧ Hits n 3 r A' := by
  intro c
  induction c with
  | zero =>
    intro A hc hall hA
    refine ⟨A, fun i => ?_, hall, hA⟩
    have hi : ¬ (A i).card + 1 = n := by
      intro h
      have : i ∈ univ.filter (fun i => (A i).card + 1 = n) := by simp [h]
      rw [Finset.card_eq_zero.1 hc] at this; simp at this
    have hle := Finset.card_le_univ (A i)
    rw [Fintype.card_fin] at hle
    rcases hall i with h | h
    · left; exact h
    · right
      by_cases h2 : (A i).card + 2 = n
      · left; exact h2
      · right; apply Finset.eq_univ_of_card; rw [Fintype.card_fin]; omega
  | succ c ih =>
    intro A hc hall hA
    obtain ⟨i0, hi0⟩ : (univ.filter (fun i => (A i).card + 1 = n)).Nonempty := by
      rw [← Finset.card_pos]; omega
    have hi0' : (A i0).card + 1 = n := (Finset.mem_filter.1 hi0).2
    obtain ⟨S, hS, hhit⟩ := tri_step A hn hall hA i0 hi0'
    apply ih (Function.update A i0 S)
    · have : univ.filter (fun i => (Function.update A i0 S i).card + 1 = n) =
          (univ.filter (fun i => (A i).card + 1 = n)).erase i0 := by
        ext i
        by_cases hii : i = i0
        · subst hii; simp; omega
        · simp [hii]
      rw [this, Finset.card_erase_of_mem hi0]; omega
    · intro i
      by_cases hii : i = i0
      · subst hii; rw [Function.update_self]; right; omega
      · rw [Function.update_of_ne hii]; exact hall i
    · exact hhit

end Comb


/-! ## Assembly -/

lemma realize_same (C : Submodule F (Fin n → F)) (hC : IsMDS C) {r : ℕ} (A : Fin r → Finset (Fin n))
    (hA : ∀ i, A i = ∅ ∨ (A i).card = finrank F C + 1) :
    ∃ v : Fin r → Fin n → F, (∀ i, v i ∈ dualCode C) ∧ ∀ i, supp (v i) = A i := by
  have : ∀ i, ∃ w ∈ dualCode C, supp w = A i := by
    intro i
    rcases hA i with h | h
    · exact ⟨0, Submodule.zero_mem _, by rw [h]; exact supp_eq_empty.2 rfl⟩
    · exact realize_base C hC (A i) h
  choose v hv hvs using this
  exact ⟨v, hv, hvs⟩

lemma realize_allowed_all (C : Submodule F (Fin n → F)) (hC : IsMDS C)
    (hk : finrank F C + 2 ≤ Fintype.card F) {r : ℕ} (A : Fin r → Finset (Fin n))
    (hA : ∀ i, Allowed (finrank F C) (A i)) :
    ∃ v : Fin r → Fin n → F, (∀ i, v i ∈ dualCode C) ∧ ∀ i, supp (v i) = A i := by
  have : ∀ i, ∃ w ∈ dualCode C, supp w = A i := by
    intro i
    rcases hA i with h | h
    · exact ⟨0, Submodule.zero_mem _, by rw [h]; exact supp_eq_empty.2 rfl⟩
    · exact realize_all C hC hk ((A i).card - (finrank F C + 1)) (A i) (by omega)
  choose v hv hvs using this
  exact ⟨v, hv, hvs⟩

lemma hits_congr {m r : ℕ} {A B : Fin r → Finset (Fin n)} (h : ∀ i, A i = B i) (hA : Hits n m r A) :
    Hits n m r B := by
  have : A = B := funext h
  rw [← this]; exact hA

/-- The path edges `{i, i+1}`. -/
def pathSet (i : Fin (n - 1)) : Finset (Fin n) :=
  {⟨i.val, by have := i.2; omega⟩, ⟨i.val + 1, by have := i.2; omega⟩}

lemma pathSet_card (i : Fin (n - 1)) : (pathSet i).card = 2 := by
  unfold pathSet; rw [Finset.card_pair]; simp [Fin.ext_iff]

/-- The path family `{i, i+1}` singly hits every nonempty proper subset. -/
lemma path_hits (hn : 2 ≤ n) : Hits n (n - 1) (n - 1) (fun i => pathSet i) := by
  intro T hT hTm
  simp only [pathSet]
  obtain ⟨a, ha⟩ := hT
  obtain ⟨b, hb⟩ : ∃ b, b ∉ T := by
    by_contra h; push Not at h
    have : T = univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ, Fintype.card_fin] at hTm; omega
  by_contra hno
  push Not at hno
  have hstep : ∀ i (hi : i + 1 < n), ((⟨i, by omega⟩ : Fin n) ∈ T ↔ (⟨i + 1, hi⟩ : Fin n) ∈ T) := by
    intro i hi
    have h := hno ⟨i, by omega⟩
    by_contra hne
    apply h
    by_cases h1 : (⟨i, by omega⟩ : Fin n) ∈ T
    · have h2 : (⟨i + 1, hi⟩ : Fin n) ∉ T := fun h2 => hne ⟨fun _ => h2, fun _ => h1⟩
      have : ({⟨i, by omega⟩, ⟨i + 1, hi⟩} : Finset (Fin n)) ∩ T = {⟨i, by omega⟩} := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hy⟩; · rfl
          · exact absurd hy h2
        · rintro rfl; exact ⟨Or.inl rfl, h1⟩
      simp only at this ⊢; rw [this]; simp
    · have h2 : (⟨i + 1, hi⟩ : Fin n) ∈ T := by
        by_contra h2; exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      have : ({⟨i, by omega⟩, ⟨i + 1, hi⟩} : Finset (Fin n)) ∩ T = {⟨i + 1, hi⟩} := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hy⟩; · exact absurd hy h1
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, h2⟩
      simp only at this ⊢; rw [this]; simp
  have hall : ∀ j (hj : j < n), ((⟨j, hj⟩ : Fin n) ∈ T ↔ (⟨0, by omega⟩ : Fin n) ∈ T) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [← hstep j hj]; exact ih (by omega)
  have h1 := (hall a.val a.2).1 ha
  exact hb ((hall b.val b.2).2 h1)

/-- Comparison with the ternary repetition code: a singly-hitting family for `k = 1` has at
least `n - 1` members. -/
lemma binary_lower (hn : 2 ≤ n) {r : ℕ} (A : Fin r → Finset (Fin n)) (hall : ∀ i, Allowed 1 (A i))
    (hA : Hits n (n - 1) r A) : n ≤ r + 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let one : Fin n → ZMod 3 := fun _ => 1
  have hone : one ≠ 0 := by
    intro h; have := congrFun h ⟨0, by omega⟩; simp [one] at this
  let C3 : Submodule (ZMod 3) (Fin n → ZMod 3) := Submodule.span (ZMod 3) {one}
  have hfr : finrank (ZMod 3) C3 = 1 := finrank_span_singleton hone
  have hC3 : IsMDS C3 := by
    intro v hv hv0
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have ha : a ≠ 0 := by rintro rfl; exact hv0 (zero_smul _ _)
    have : supp (a • one) = univ := by
      ext j; simp [mem_supp, one, ha]
    rw [this, hfr, Finset.card_univ, Fintype.card_fin]
  have hk : finrank (ZMod 3) C3 + 2 ≤ Fintype.card (ZMod 3) := by rw [hfr, ZMod.card]
  obtain ⟨v, hv, hvs⟩ := realize_allowed_all C3 hC3 hk A (by rw [hfr]; exact hall)
  have hgood := good_of_family C3 hC3 v hv (hits_congr (fun i => (hvs i).symm) (by rw [hfr]; exact hA))
  have := rank_bound C3 _ hgood.1
  rw [hfr] at this; exact this

theorem realize_le (C : Submodule F (Fin n → F)) (hC : IsMDS C) :
    ∀ r (A : Fin r → Finset (Fin n)), (∀ i, Allowed (finrank F C) (A i)) →
      Hits n (n - finrank F C) r A → ∃ r' ≤ r,
      ∃ v : Fin r' → Fin n → F, (∀ i, v i ∈ dualCode C) ∧
        Hits n (n - finrank F C) r' (fun i => supp (v i)) := by
  intro r A hall hA
  set k := finrank F C with hkdef
  have hkn : k ≤ n := finrank_le C
  by_cases hk2 : k + 2 ≤ Fintype.card F
  · obtain ⟨v, hv, hvs⟩ := realize_allowed_all C hC hk2 A hall
    exact ⟨r, le_rfl, v, hv, hits_congr (fun i => (hvs i).symm) hA⟩
  by_cases hsmall : n ≤ k + 1
  · obtain ⟨v, hv, hvs⟩ := realize_same C hC A (fun i => by
      rcases hall i with h | h
      · left; exact h
      · right; have := Finset.card_le_univ (A i); rw [Fintype.card_fin] at this; omega)
    exact ⟨r, le_rfl, v, hv, hits_congr (fun i => (hvs i).symm) hA⟩
  push Not at hk2 hsmall
  -- Bush-type bound: `k + 1 ≤ q`
  have hbush := arc_bound (col C) (col_arc C hC) (by omega)
  have hq : Fintype.card F = k + 1 := by omega
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hbin : Fintype.card F = 2
  · -- binary repetition code: the path family
    have hk1 : k = 1 := by omega
    have hlow := binary_lower (n := n) (by omega) A (by rw [← hk1]; exact hall)
      (by rw [show n - 1 = n - k by omega]; exact hA)
    obtain ⟨v, hv, hvs⟩ := realize_same C hC (fun i : Fin (n - 1) => pathSet i)
      (fun i => by right; rw [pathSet_card]; omega)
    refine ⟨n - 1, by omega, v, hv, ?_⟩
    rw [show n - k = n - 1 by omega]
    exact hits_congr (fun i => (hvs i).symm) (path_hits (by omega))
  have hq3 : 3 ≤ Fintype.card F := by omega
  by_cases hlong : Fintype.card F + 3 ≤ n
  · exact absurd (no_long_exceptional C hC (by omega) hlong hq3) id
  by_cases hm2 : n = k + 2
  · -- `m = 2`: drop full members
    have hall2 : ∀ i, Allowed (n - 2) (A i) := by rw [show n - 2 = k by omega]; exact hall
    have hA2 : Hits n 2 r A := by rw [show 2 = n - k by omega]; exact hA
    have hcov := cover_m2 A (by omega) hall2 hA2
    have hD := hits_drop_full (n - k) A hA hcov
    obtain ⟨v, hv, hvs⟩ := realize_same C hC (fun i => if A i = univ then ∅ else A i) (fun i => by
      by_cases hfull : A i = univ
      · left; simp [hfull]
      · simp only [hfull, if_false]
        rcases hall i with h | h
        · left; exact h
        · right
          have hle := Finset.card_le_univ (A i); rw [Fintype.card_fin] at hle
          have : (A i).card ≠ n := fun h' => hfull (Finset.eq_univ_of_card _ (by simpa using h'))
          omega)
    exact ⟨r, le_rfl, v, hv, hits_congr (fun i => (hvs i).symm) hD⟩
  · -- `m = 3`
    have hm3 : n = k + 3 := by omega
    have hall3 : ∀ i, Allowed (n - 3) (A i) := by rw [show n - 3 = k by omega]; exact hall
    have hA3 : Hits n 3 r A := by rw [show 3 = n - k by omega]; exact hA
    obtain ⟨A', hA'form, hA'all, hA'hit⟩ := tri_convert (by omega) _ A rfl hall3 hA3
    have hcov : ∀ t : Fin n, ∃ j, t ∈ A' j ∧ A' j ≠ univ := by
      intro t
      obtain ⟨j, hj, hjc⟩ := tri_witness A' (by omega) hA'all hA'hit t
      refine ⟨j, hj, fun h => ?_⟩
      rw [h, Finset.card_univ, Fintype.card_fin] at hjc; omega
    have hD := hits_drop_full 3 A' hA'hit hcov
    obtain ⟨v, hv, hvs⟩ := realize_same C hC (fun i => if A' i = univ then ∅ else A' i) (fun i => by
      by_cases hfull : A' i = univ
      · left; simp [hfull]
      · simp only [hfull, if_false]
        rcases hA'form i with h | h | h
        · left; exact h
        · right; omega
        · exact absurd h hfull)
    refine ⟨r, le_rfl, v, hv, ?_⟩
    rw [show n - k = 3 by omega]
    exact hits_congr (fun i => (hvs i).symm) hD

/-- **Main theorem.** The stopping redundancy of a linear MDS code equals the purely
combinatorial number `σ(n, k)`. -/
theorem stopRed_eq_sigma (C : Submodule F (Fin n → F)) (hC : IsMDS C) :
    stopRed C = sigma n (finrank F C) :=
  stopRed_eq_of_realize C hC (realize_le C hC)

end SV

/-- **The Schwartz–Vardy conjecture.** Two linear MDS codes of the same length and dimension,
over any two finite fields, have the same stopping redundancy. -/
theorem schwartz_vardy {F F' : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field F'] [Fintype F'] [DecidableEq F'] {n : ℕ}
    (C : Submodule F (Fin n → F)) (C' : Submodule F' (Fin n → F'))
    (hC : SV.IsMDS C) (hC' : SV.IsMDS C') (hk : Module.finrank F C = Module.finrank F' C') :
    SV.stopRed C = SV.stopRed C' := by
  rw [SV.stopRed_eq_sigma C hC, SV.stopRed_eq_sigma C' hC', hk]


namespace SV

/-! ## The Han–Siegel–Roth single-exclusion number -/

/-- The single-exclusion number `S(n, t)` of Han–Siegel–Roth: the least number of `t`-subsets
such that every `i`-subset, `1 ≤ i ≤ t + 1`, has all but one of its elements in one of them. -/
noncomputable def SE (n t : ℕ) : ℕ :=
  sInf {r | ∃ B : Fin r → Finset (Fin n), (∀ i, (B i).card = t) ∧
    ∀ T : Finset (Fin n), T.Nonempty → T.card ≤ t + 1 → ∃ i, (T \ B i).card = 1}

section SwapLemma

variable {n r k : ℕ}

/-- **Swap lemma.** A member with at least `k + 2` elements can lose one element and the family
still singly hits every nonempty set of size at most `n - k`. -/
lemma swap_lemma (A : Fin r → Finset (Fin n)) (hA : Hits n (n - k) r A) (i0 : Fin r)
    (hi0 : k + 2 ≤ (A i0).card) :
    ∃ y ∈ A i0, Hits n (n - k) r (Function.update A i0 ((A i0).erase y)) := by
  by_contra hno
  push Not at hno
  -- for each `y ∈ A i0`, a set `T_y` hit only by `i0`, meeting `A i0` exactly in `y`
  have hbad : ∀ y ∈ A i0, ∃ T : Finset (Fin n), T.Nonempty ∧ T.card ≤ n - k ∧
      A i0 ∩ T = {y} ∧ ∀ j, j ≠ i0 → (A j ∩ T).card ≠ 1 := by
    intro y hy
    have h := hno y hy
    unfold Hits at h
    push Not at h
    obtain ⟨T, hT, hTm, hT'⟩ := h
    obtain ⟨j, hj⟩ := hA T hT hTm
    have hothers : ∀ j, j ≠ i0 → (A j ∩ T).card ≠ 1 := by
      intro j hj0 hj1
      have := hT' j
      rw [Function.update_of_ne hj0] at this
      exact this hj1
    have hj0 : j = i0 := by by_contra hne; exact hothers j hne hj
    subst hj0
    have h2 := hT' j
    rw [Function.update_self] at h2
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 hj
    have hey : e = y := by
      by_contra hne
      apply h2
      have : (A j).erase y ∩ T = {e} := by
        rw [Finset.erase_inter, he]
        exact Finset.erase_eq_of_notMem (by simp [Ne.symm hne])
      rw [this]; simp
    refine ⟨T, hT, hTm, ?_, hothers⟩
    rw [he, hey]
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.1 (by omega : 1 < (A i0).card)
  obtain ⟨Ty, hTy, hTym, hTyA, hTyo⟩ := hbad y hy
  obtain ⟨Tz, hTz, hTzm, hTzA, hTzo⟩ := hbad z hz
  -- the union is hit by some other member, which then hits `Ty` or `Tz`
  have hUA : A i0 ∩ (Ty ∪ Tz) = {y, z} := by
    rw [Finset.inter_union_distrib_left, hTyA, hTzA]; rfl
  have hUc : (Ty ∪ Tz).card ≤ n - k := by
    have h1 := Finset.card_sdiff_add_card_inter (Ty ∪ Tz) (A i0)
    rw [Finset.inter_comm, hUA, Finset.card_pair hyz] at h1
    have h2 : (Ty ∪ Tz) \ A i0 ⊆ (A i0)ᶜ := by
      intro x hx; rw [Finset.mem_compl]; exact (Finset.mem_sdiff.1 hx).2
    have h3 := Finset.card_le_card h2
    rw [Finset.card_compl, Fintype.card_fin] at h3
    have h4 := Finset.card_le_univ (A i0)
    rw [Fintype.card_fin] at h4
    omega
  obtain ⟨j, hj⟩ := hA (Ty ∪ Tz) (hTy.mono Finset.subset_union_left) hUc
  have hj0 : j ≠ i0 := by
    rintro rfl; rw [hUA, Finset.card_pair hyz] at hj; omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 hj
  have heT : e ∈ Ty ∪ Tz := (Finset.mem_inter.1 (he ▸ Finset.mem_singleton_self e)).2
  have heA : e ∈ A j := (Finset.mem_inter.1 (he ▸ Finset.mem_singleton_self e)).1
  rcases Finset.mem_union.1 heT with h | h
  · apply hTyo j hj0
    have : A j ∩ Ty = {e} := by
      apply Finset.eq_singleton_iff_unique_mem.2
      refine ⟨Finset.mem_inter.2 ⟨heA, h⟩, fun x hx => ?_⟩
      have : x ∈ A j ∩ (Ty ∪ Tz) :=
        Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, Finset.mem_union_left _ (Finset.mem_inter.1 hx).2⟩
      rw [he] at this; simpa using this
    rw [this]; simp
  · apply hTzo j hj0
    have : A j ∩ Tz = {e} := by
      apply Finset.eq_singleton_iff_unique_mem.2
      refine ⟨Finset.mem_inter.2 ⟨heA, h⟩, fun x hx => ?_⟩
      have : x ∈ A j ∩ (Ty ∪ Tz) :=
        Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, Finset.mem_union_right _ (Finset.mem_inter.1 hx).2⟩
      rw [he] at this; simpa using this
    rw [this]; simp

/-- Repeated swaps: a hitting family whose members all have at least `k + 1` elements can be
replaced by one, of the same size, whose members all have exactly `k + 1` elements. -/
lemma shrink_all (hk : 1 ≤ k) : ∀ (M : ℕ) (A : Fin r → Finset (Fin n)),
    ∑ i, (A i).card = M → (∀ i, k + 1 ≤ (A i).card) → Hits n (n - k) r A →
    ∃ A' : Fin r → Finset (Fin n), (∀ i, (A' i).card = k + 1) ∧ Hits n (n - k) r A' := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro A hM hall hA
    by_cases hdone : ∀ i, (A i).card = k + 1
    · exact ⟨A, hdone, hA⟩
    push Not at hdone
    obtain ⟨i0, hi0⟩ := hdone
    have hi0' : k + 2 ≤ (A i0).card := by have := hall i0; omega
    obtain ⟨y, hy, hhit⟩ := swap_lemma A hA i0 hi0'
    apply ih (∑ i, (Function.update A i0 ((A i0).erase y) i).card) _ _ rfl _ hhit
    · rw [← hM]
      apply Finset.sum_lt_sum
      · intro i _
        by_cases hii : i = i0
        · subst hii; rw [Function.update_self]; exact Finset.card_erase_le
        · rw [Function.update_of_ne hii]
      · exact ⟨i0, Finset.mem_univ _, by
          rw [Function.update_self, Finset.card_erase_of_mem hy]; omega⟩
    · intro i
      by_cases hii : i = i0
      · subst hii; rw [Function.update_self, Finset.card_erase_of_mem hy]; omega
      · rw [Function.update_of_ne hii]; exact hall i

end SwapLemma

lemma sigma_set_nonempty {n k : ℕ} (hkn : k ≤ n) :
    {r | ∃ A : Fin r → Finset (Fin n), (∀ i, Allowed k (A i)) ∧ Hits n (n - k) r A}.Nonempty := by
  classical
  let U := univ.filter (fun A : Finset (Fin n) => k + 1 ≤ A.card)
  refine ⟨U.card, fun i => (U.equivFin.symm i).1, ?_, ?_⟩
  · intro i; right
    exact (Finset.mem_filter.1 (U.equivFin.symm i).2).2
  · intro T hT hTm
    obtain ⟨t, ht⟩ := hT
    let A := Tᶜ ∪ {t}
    have hAU : A ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      have : A.card = Tᶜ.card + 1 := by
        rw [Finset.card_union_of_disjoint]; · simp
        simp [ht]
      rw [this, Finset.card_compl]; simp
      omega
    refine ⟨U.equivFin ⟨A, hAU⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have : A ∩ T = {t} := by
      ext x; by_cases hx : x = t
      · subst hx; simp [A, ht]
      · simp [A, hx]
    rw [this]; simp

/-- **The Han–Siegel–Roth belief** at the level of set systems: `σ(n, k) = S(n, n - k - 1)`. -/
theorem sigma_eq_SE {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : sigma n k = SE n (n - k - 1) := by
  classical
  have hcompl : ∀ (A T : Finset (Fin n)), T \ (univ \ A) = A ∩ T := by
    intro A T; ext x; simp [and_comm]
  -- from an optimal allowed family to a single-exclusion system
  obtain ⟨A, hAall, hAhit⟩ := Nat.sInf_mem (sigma_set_nonempty (le_of_lt hkn))
  obtain ⟨Y0, -, hY0⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k + 1)
    (by simp; omega)
  let A1 : Fin _ → Finset (Fin n) := fun i => if A i = ∅ then Y0 else A i
  have hA1hit : Hits n (n - k) _ A1 := by
    intro T hT hTm
    obtain ⟨i, hi⟩ := hAhit T hT hTm
    refine ⟨i, ?_⟩
    have hne : A i ≠ ∅ := by intro h; rw [h] at hi; simp at hi
    simp only [A1, hne, if_false]; exact hi
  have hA1all : ∀ i, k + 1 ≤ (A1 i).card := by
    intro i
    by_cases h : A i = ∅
    · simp only [A1, h, if_true]; omega
    · simp only [A1, h, if_false]
      rcases hAall i with h' | h'
      · exact absurd h' h
      · exact h'
  obtain ⟨A2, hA2c, hA2hit⟩ := shrink_all hk _ A1 rfl hA1all hA1hit
  have hSE_le : SE n (n - k - 1) ≤ sigma n k := by
    unfold SE sigma
    apply Nat.sInf_le
    refine ⟨fun i => univ \ A2 i, fun i => ?_, fun T hT hTm => ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hA2c, Finset.card_univ, Fintype.card_fin]
      omega
    · obtain ⟨i, hi⟩ := hA2hit T hT (by omega)
      exact ⟨i, by rw [hcompl]; exact hi⟩
  -- and back
  have hne : {r | ∃ B : Fin r → Finset (Fin n), (∀ i, (B i).card = n - k - 1) ∧
      ∀ T : Finset (Fin n), T.Nonempty → T.card ≤ n - k - 1 + 1 → ∃ i, (T \ B i).card = 1}.Nonempty :=
    ⟨_, fun i => univ \ A2 i, fun i => by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hA2c, Finset.card_univ, Fintype.card_fin]
      omega,
     fun T hT hTm => by
      obtain ⟨i, hi⟩ := hA2hit T hT (by omega)
      exact ⟨i, by rw [hcompl]; exact hi⟩⟩
  obtain ⟨B, hBc, hBhit⟩ := Nat.sInf_mem hne
  have hle : sigma n k ≤ SE n (n - k - 1) := by
    unfold SE sigma
    apply Nat.sInf_le
    refine ⟨fun i => univ \ B i, fun i => ?_, fun T hT hTm => ?_⟩
    · right
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hBc, Finset.card_univ, Fintype.card_fin]
      omega
    · obtain ⟨i, hi⟩ := hBhit T hT (by omega)
      refine ⟨i, ?_⟩
      have : (univ \ B i) ∩ T = T \ B i := by ext x; simp [and_comm]
      rw [this]; exact hi
  omega

/-- **Han–Siegel–Roth's conjecture.** For a linear `[n, k, d]` MDS code with `1 ≤ k < n`,
the stopping redundancy equals the single-exclusion number `S(n, d - 2)`. -/
theorem stopRed_eq_SE {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (hC : IsMDS C) (hk : 1 ≤ finrank F C) (hkn : finrank F C < n) :
    stopRed C = SE n (n - finrank F C - 1) := by
  rw [stopRed_eq_sigma C hC, sigma_eq_SE hk hkn]

end SV

section LowerBound
open Finset

/-- Closure-free form of the single-exclusion property for complements (blocks of size k+1):
every U with k ≤ |U| ≤ n-1 contains exactly k points of some block. -/
theorem se_lower (n k : ℕ) (hn : k + 2 ≤ n) (F : Finset (Finset (Fin n)))
    (hF : ∀ A ∈ F, A.card = k + 1)
    (hP : ∀ U : Finset (Fin n), k ≤ U.card → U.card ≤ n - 1 → ∃ A ∈ F, (A ∩ U).card = k) :
    2 * n.choose k ≤ (2 * k + 1) * F.card := by
  classical
  set K : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k with hK
  let c : Finset (Fin n) → ℕ := fun X => (F.filter (fun A => X ⊆ A)).card
  set M := K.filter (fun X => 2 ≤ c X) with hM
  -- double count
  have hsum : ∑ X ∈ K, c X = (k + 1) * F.card := by
    have h1 : ∀ X, c X = ∑ A ∈ F, if X ⊆ A then 1 else 0 := by
      intro X; show (F.filter _).card = _; rw [Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ A ∈ F, (∑ X ∈ K, if X ⊆ A then 1 else 0) = k + 1 := by
      intro A hA
      rw [← Finset.card_filter]
      have : K.filter (fun X => X ⊆ A) = A.powersetCard k := by
        ext X; simp [hK, mem_powersetCard, and_comm]
      rw [this, card_powersetCard, hF A hA, Nat.choose_succ_self_right]
    rw [Finset.sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  -- every k-set covered
  have hcov : ∀ X ∈ K, 1 ≤ c X := by
    intro X hX
    rw [hK, mem_powersetCard] at hX
    obtain ⟨A, hA, hAX⟩ := hP X (by rw [hX.2]) (by rw [hX.2]; omega)
    have hsub : X ⊆ A := by
      have : A ∩ X = X := Finset.eq_of_subset_of_card_le inter_subset_right (by rw [hAX, hX.2])
      rw [← this]; exact inter_subset_left
    exact Finset.card_pos.mpr ⟨A, by simp [hA, hsub]⟩
  -- every block contains a doubly covered k-set
  have hdbl : ∀ A ∈ F, ∃ X ∈ M, X ⊆ A := by
    intro A hA
    obtain ⟨A', hA', hcard⟩ := hP A (by rw [hF A hA]; omega) (by rw [hF A hA]; omega)
    have hne : A' ≠ A := by
      rintro rfl; rw [inter_self, hF A' hA'] at hcard; omega
    refine ⟨A' ∩ A, ?_, inter_subset_right⟩
    rw [hM, mem_filter]
    refine ⟨by rw [hK, mem_powersetCard]; exact ⟨subset_univ _, hcard⟩, ?_⟩
    have : ({A, A'} : Finset (Finset (Fin n))) ⊆ F.filter (fun B => A' ∩ A ⊆ B) := by
      intro B hB
      simp only [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl
      · simp [hA]
      · simp [hA']
    have h2 := card_le_card this
    rw [card_pair (Ne.symm hne)] at h2
    exact h2
  have hFle : F.card ≤ ∑ X ∈ M, c X := by
    have : F ⊆ M.biUnion (fun X => F.filter (fun A => X ⊆ A)) := by
      intro A hA
      obtain ⟨X, hX, hXA⟩ := hdbl A hA
      exact mem_biUnion.mpr ⟨X, hX, by simp [hA, hXA]⟩
    exact (card_le_card this).trans card_biUnion_le
  have hMK : M ⊆ K := filter_subset _ _
  have hsplit : ∑ X ∈ K, c X = ∑ X ∈ K \ M, c X + ∑ X ∈ M, c X :=
    (sum_sdiff hMK).symm
  have hA1 : (K \ M).card ≤ ∑ X ∈ K \ M, c X := by
    rw [card_eq_sum_ones]
    exact sum_le_sum (fun X hX => hcov X (mem_sdiff.mp hX).1)
  have hA2 : 2 * M.card ≤ ∑ X ∈ M, c X := by
    rw [card_eq_sum_ones, mul_sum]
    exact sum_le_sum (fun X hX => by rw [hM, mem_filter] at hX; have := hX.2; omega)
  have hcardK : K.card = n.choose k := by simp [hK, card_powersetCard]
  have hc := card_sdiff_add_card_eq_card hMK
  nlinarith [hsum, hsplit, hA1, hA2, hFle, hc, hcardK]


namespace SV

theorem SE_set_nonempty (n t : ℕ) (ht : t + 1 ≤ n) :
    ∃ r, ∃ B : Fin r → Finset (Fin n), (∀ i, (B i).card = t) ∧
      ∀ T : Finset (Fin n), T.Nonempty → T.card ≤ t + 1 → ∃ i, (T \ B i).card = 1 := by
  classical
  let S := (Finset.univ : Finset (Fin n)).powersetCard t
  refine ⟨S.card, fun i => (S.equivFin.symm i).1, ?_, ?_⟩
  · intro i
    have := (S.equivFin.symm i).2
    exact (Finset.mem_powersetCard.mp this).2
  · intro T hT hTc
    obtain ⟨x, hx⟩ := hT
    have h1 : T.erase x ⊆ Finset.univ.erase x := Finset.erase_subset_erase x (Finset.subset_univ _)
    have h2 : (T.erase x).card ≤ t := by
      rw [Finset.card_erase_of_mem hx]; omega
    have h3 : t ≤ (Finset.univ.erase x : Finset (Fin n)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨B, hTB, hBu, hBc⟩ := Finset.exists_subsuperset_card_eq h1 h2 h3
    have hBS : B ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBc⟩
    refine ⟨S.equivFin ⟨B, hBS⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have hxB : x ∉ B := fun h => by simpa using hBu h
    have : T \ B = {x} := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hyB⟩
        by_contra hne
        exact hyB (hTB (Finset.mem_erase.mpr ⟨hne, hy⟩))
      · rintro rfl; exact ⟨hx, hxB⟩
    rw [this, Finset.card_singleton]

/-- Exact lower bound: (2k+1) · S(n, n-k-1) ≥ 2 · C(n,k) for n ≥ k+2. -/
theorem SE_lower (n k : ℕ) (hn : k + 2 ≤ n) :
    2 * n.choose k ≤ (2 * k + 1) * SE n (n - k - 1) := by
  classical
  obtain ⟨B, hBc, hBhit⟩ : ∃ B : Fin (SE n (n - k - 1)) → Finset (Fin n),
      (∀ i, (B i).card = n - k - 1) ∧ ∀ T : Finset (Fin n), T.Nonempty →
        T.card ≤ n - k - 1 + 1 → ∃ i, (T \ B i).card = 1 := by
    have hmem : SE n (n - k - 1) ∈ {r | ∃ B : Fin r → Finset (Fin n),
        (∀ i, (B i).card = n - k - 1) ∧ ∀ T : Finset (Fin n), T.Nonempty →
          T.card ≤ n - k - 1 + 1 → ∃ i, (T \ B i).card = 1} := by
      unfold SE; exact Nat.sInf_mem (SE_set_nonempty n (n - k - 1) (by omega))
    exact hmem
  let F : Finset (Finset (Fin n)) := Finset.univ.image (fun i => (B i)ᶜ)
  have hFc : F.card ≤ SE n (n - k - 1) := by
    calc F.card ≤ (Finset.univ : Finset (Fin (SE n (n - k - 1)))).card := Finset.card_image_le
      _ = _ := by simp
  have hF : ∀ A ∈ F, A.card = k + 1 := by
    intro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.card_compl, Fintype.card_fin, hBc i]; omega
  have hP : ∀ U : Finset (Fin n), k ≤ U.card → U.card ≤ n - 1 →
      ∃ A ∈ F, (A ∩ U).card = k := by
    intro U hU1 hU2
    have hcU : Uᶜ.card = n - U.card := by rw [Finset.card_compl, Fintype.card_fin]
    obtain ⟨i, hi⟩ := hBhit Uᶜ (by rw [← Finset.card_pos, hcU]; omega) (by rw [hcU]; omega)
    refine ⟨(B i)ᶜ, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    have hsd : (B i)ᶜ \ U = Uᶜ \ B i := by
      ext y; simp [and_comm]
    have := Finset.card_inter_add_card_sdiff (B i)ᶜ U
    rw [hsd, hi, Finset.card_compl, Fintype.card_fin, hBc i] at this
    omega
  have := se_lower n k hn F hF hP
  nlinarith [hFc]

/-- Corollary for codes: an [n,k] MDS code with n ≥ k+2 has (2k+1)·ρ(C) ≥ 2·C(n,k). -/
theorem stopRed_lower {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (hC : IsMDS C) (hk : 1 ≤ Module.finrank F C)
    (hkn : Module.finrank F C + 2 ≤ n) :
    2 * n.choose (Module.finrank F C) ≤ (2 * Module.finrank F C + 1) * stopRed C := by
  rw [stopRed_eq_SE C hC hk (by omega)]
  exact SE_lower n _ hkn

end SV

#print axioms schwartz_vardy
#print axioms SV.stopRed_eq_SE
#print axioms SV.stopRed_lower
