/-
  Regions of the φ^p global Schwinger formula and non-crossing (p-2)-chord diagrams.
  AI-assisted proof (Claude).

  Cachazo and Giménez Umbert, arXiv:2205.02722, Conjecture 7.3 (region part), for every p ≥ 3,
  and the conjecture of Giménez Umbert and Yeats, arXiv:2403.17051, Section 5.1, for p ≥ 5.

  Main results (at the end of the file):
  * `PhiP.conjecture_7_3_zero_set`        H(x) = 0 ↔ x lies in the region of some diagram
  * `PhiP.conjecture_7_3_regions_disjoint` a point lies in the regions of at most one diagram
  * `PhiP.conjecture_7_3_region_nonempty`  every region is nonempty
  * `PhiP.HGY_eq_Hphi`                     the Giménez Umbert–Yeats formula equals H (p ≥ 5)
  * `PhiP.gimenezUmbert_yeats_conjecture`  zeros of their formula = the regions (p ≥ 5)

  Definitions to compare with the papers: `Xof` (frame x_0 := 0), `DeltaTrop` (eq. 2.8),
  `fab` (eq. 2.15), `Hphi` (eq. 7.4), `IsDiagram` (Definition 7.2), `Surrounds` and `InRegion`
  (the two bullets of Conjecture 7.3), `HGY` (the formula in Section 5.1 of 2403.17051).
-/
import Mathlib

open Finset

noncomputable section
open Classical

namespace PhiP

/-! ## Combinatorial core -/

section Defs
variable (X : ℕ → ℝ) (N k : ℕ)

/-- The interval `[i, j]` of points is *isolated*: every value in it is larger than the
value at each neighbouring point that exists (points are `0, …, N-1`). -/
def Isolated (i j : ℕ) : Prop :=
  ∀ t, i ≤ t → t ≤ j → (0 < i → X (i - 1) < X t) ∧ (j + 1 < N → X (j + 1) < X t)

/-- Every isolated interval has length divisible by `k`. -/
def PropP : Prop := ∀ i j, i ≤ j → j < N → Isolated X N i j → k ∣ (j + 1 - i)

/-- A non-crossing `k`-chord diagram on the points `0, …, N-1`: a partition into blocks of
size `k` such that no two blocks cross. -/
def IsDiagram (D : Finset (Finset ℕ)) : Prop :=
  (∀ B ∈ D, B ⊆ range N) ∧ (∀ i < N, ∃ B ∈ D, i ∈ B) ∧
  (∀ B ∈ D, ∀ C ∈ D, B ≠ C → Disjoint B C) ∧ (∀ B ∈ D, B.card = k) ∧
  (∀ B ∈ D, ∀ C ∈ D, B ≠ C → ∀ a b c d, a < b → b < c → c < d →
      a ∈ B → c ∈ B → b ∈ C → d ∈ C → False)

/-- The chord `B` surrounds the chord `C`: every point of `C` lies strictly between two
points of `B`. -/
def Surrounds (B C : Finset ℕ) : Prop := ∀ c ∈ C, ∃ a ∈ B, ∃ b ∈ B, a < c ∧ c < b

/-- The region of a diagram: equal values on each chord, and strictly larger values on a
chord surrounded by another. -/
def InRegion (D : Finset (Finset ℕ)) : Prop :=
  (∀ B ∈ D, ∀ i ∈ B, ∀ j ∈ B, X i = X j) ∧
  (∀ B ∈ D, ∀ C ∈ D, Surrounds B C → ∀ i ∈ B, ∀ j ∈ C, X i < X j)

end Defs

variable {X : ℕ → ℝ} {N k : ℕ}

lemma surrounds_irrefl {C : Finset ℕ} (hC : C.Nonempty) : ¬ Surrounds C C := by
  intro h
  obtain ⟨a, ha, -, -, hlt, -⟩ := h (C.min' hC) (C.min'_mem hC)
  exact absurd (C.min'_le a ha) (not_le.2 hlt)

lemma surrounds_trans {A B C : Finset ℕ} (hAB : Surrounds A B) (hBC : Surrounds B C) :
    Surrounds A C := by
  intro c hc
  obtain ⟨a, ha, b, hb, h1, h2⟩ := hBC c hc
  obtain ⟨a', ha', -, -, h3, -⟩ := hAB a ha
  obtain ⟨-, -, b', hb', -, h4⟩ := hAB b hb
  exact ⟨a', ha', b', hb', by omega, by omega⟩

lemma surrounds_of_between {D : Finset (Finset ℕ)} (hD : IsDiagram N k D) {B C : Finset ℕ}
    (hB : B ∈ D) (hC : C ∈ D) (hBC : B ≠ C) {a u b : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hu : u ∈ C)
    (hau : a < u) (hub : u < b) : Surrounds B C := by
  obtain ⟨-, -, hdisj, -, hnc⟩ := hD
  intro c hc
  rcases lt_trichotomy c a with h | h | h
  · exact (hnc C hC B hB (Ne.symm hBC) c a u b h hau hub hc hu ha hb).elim
  · subst h; exact (Finset.disjoint_left.1 (hdisj B hB C hC hBC) ha hc).elim
  · rcases lt_trichotomy c b with h' | h' | h'
    · exact ⟨a, ha, b, hb, h, h'⟩
    · subst h'; exact (Finset.disjoint_left.1 (hdisj B hB C hC hBC) hb hc).elim
    · exact (hnc B hB C hC hBC a u b c hau hub h' ha hb hu hc).elim

lemma between {D : Finset (Finset ℕ)} (hD : IsDiagram N k D) (hR : InRegion X D)
    {B : Finset ℕ} (hB : B ∈ D) {a b u : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hau : a < u)
    (hub : u < b) : u ∈ B ∨ X a < X u := by
  have huN : u < N := lt_trans hub (mem_range.1 (hD.1 B hB hb))
  obtain ⟨C, hC, huC⟩ := hD.2.1 u huN
  by_cases hBC : B = C
  · subst hBC; exact Or.inl huC
  · exact Or.inr (hR.2 B hB C hC (surrounds_of_between hD hB hC hBC ha hb huC hau hub) a ha u huC)

lemma union_dvd {D : Finset (Finset ℕ)} (hD : IsDiagram N k D) {T : Finset ℕ}
    (hT : T ⊆ range N) (h : ∀ t ∈ T, ∀ C ∈ D, t ∈ C → C ⊆ T) : k ∣ T.card := by
  obtain ⟨-, hcov, hdisj, hcard, -⟩ := hD
  have e : T = (D.filter (· ⊆ T)).biUnion id := by
    ext t; simp only [mem_biUnion, mem_filter, id]
    constructor
    · intro ht
      obtain ⟨C, hC, htC⟩ := hcov t (mem_range.1 (hT ht))
      exact ⟨C, ⟨hC, h t ht C hC htC⟩, htC⟩
    · rintro ⟨C, ⟨-, hCT⟩, htC⟩; exact hCT htC
  rw [e, card_biUnion]
  · simp only [id]
    rw [sum_congr rfl (fun C hC => hcard C (mem_filter.1 hC).1), sum_const, smul_eq_mul]
    exact dvd_mul_left _ _
  · intro B hB C hC hBC
    exact hdisj B (mem_filter.1 (mem_coe.1 hB)).1 C (mem_filter.1 (mem_coe.1 hC)).1 hBC

/-- Easy direction: a point of a region satisfies `PropP`. -/
theorem regionP {D : Finset (Finset ℕ)} (hD : IsDiagram N k D) (hR : InRegion X D) :
    PropP X N k := by
  intro i j hij hjN hiso
  rw [← Nat.card_Icc]
  apply union_dvd hD
  · intro t ht; rw [mem_Icc] at ht; exact mem_range.2 (by omega)
  · intro t ht C hC htC s hs
    rw [mem_Icc] at ht ⊢
    have hsN := mem_range.1 (hD.1 C hC hs)
    by_contra hns
    rcases (show s < i ∨ j < s by omega) with h | h
    · have hi : 0 < i := by omega
      have hu := (hiso t ht.1 ht.2).1 hi
      rcases Nat.lt_or_ge s (i - 1) with h1 | h1
      · rcases between hD hR hC hs htC h1 (by omega) with h2 | h2
        · have := hR.1 C hC _ h2 t htC; linarith
        · have := hR.1 C hC s hs t htC; linarith
      · have e : s = i - 1 := by omega
        subst e
        have := hR.1 C hC _ hs t htC; linarith
    · have hj : j + 1 < N := by omega
      have hu := (hiso t ht.1 ht.2).2 hj
      rcases Nat.lt_or_ge (j + 1) s with h1 | h1
      · rcases between hD hR hC htC hs (by omega) h1 with h2 | h2
        · have := hR.1 C hC _ h2 t htC; linarith
        · linarith
      · have e : s = j + 1 := by omega
        subst e
        have := hR.1 C hC _ hs t htC; linarith

/-! ## The canonical diagram of a point -/

section Canon
variable (X)

def Conn (v : ℝ) (a b : ℕ) : Prop := ∀ t, a ≤ t → t ≤ b → v ≤ X t

/-- Points to the left of `i` with the same value, connected to `i` through values `≥ X i`. -/
def vpts (i : ℕ) : Finset ℕ := (range i).filter (fun t => X t = X i ∧ Conn X (X i) t i)

def rk (i : ℕ) : ℕ := (vpts X i).card

def Rel (k i j : ℕ) : Prop :=
  X i = X j ∧ Conn X (X i) (min i j) (max i j) ∧ rk X i / k = rk X j / k

def cls (N k i : ℕ) : Finset ℕ := (range N).filter (Rel X k i)

def canon (N k : ℕ) : Finset (Finset ℕ) := (range N).image (cls X N k)

end Canon

lemma conn_trans {v : ℝ} {a b c : ℕ} (h1 : Conn X v a b) (h2 : Conn X v b c) : Conn X v a c := by
  intro t ht1 ht2
  rcases le_total t b with h | h
  · exact h1 t ht1 h
  · exact h2 t h ht2

lemma conn_mono {v : ℝ} {a b a' b' : ℕ} (h : Conn X v a b) (ha : a ≤ a') (hb : b' ≤ b) :
    Conn X v a' b' := fun t h1 h2 => h t (le_trans ha h1) (le_trans h2 hb)

lemma rel_refl (i : ℕ) : Rel X k i i :=
  ⟨rfl, fun t h1 h2 => by
    have : t = i := by simp at h1 h2; omega
    subst this; exact le_rfl, rfl⟩

lemma rel_symm {i j : ℕ} (h : Rel X k i j) : Rel X k j i := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.symm, ?_, h3.symm⟩
  rw [← h1, min_comm, max_comm]; exact h2

lemma rel_trans {i j l : ℕ} (h : Rel X k i j) (h' : Rel X k j l) : Rel X k i l := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨h1.trans h1', ?_, h3.trans h3'⟩
  intro t ht1 ht2
  rcases (show (min i j ≤ t ∧ t ≤ max i j) ∨ (min j l ≤ t ∧ t ≤ max j l) by omega) with h | h
  · exact h2 t h.1 h.2
  · rw [h1]; exact h2' t h.1 h.2

lemma mem_cls {i t : ℕ} : t ∈ cls X N k i ↔ t < N ∧ Rel X k i t := by
  simp [cls]

lemma cls_eq {i j : ℕ} (h : Rel X k i j) : cls X N k i = cls X N k j := by
  ext t; simp only [mem_cls]
  exact ⟨fun ⟨a, b⟩ => ⟨a, rel_trans (rel_symm h) b⟩, fun ⟨a, b⟩ => ⟨a, rel_trans h b⟩⟩

lemma vpts_mono {i j : ℕ} (hij : i ≤ j) (hX : X i = X j) (hc : Conn X (X i) i j) :
    vpts X i ⊆ vpts X j := by
  intro t ht
  simp only [vpts, mem_filter, mem_range] at ht ⊢
  obtain ⟨h1, h2, h3⟩ := ht
  refine ⟨by omega, h2.trans hX, ?_⟩
  rw [← hX]; exact conn_trans h3 hc

lemma rk_le {i j : ℕ} (hij : i ≤ j) (hX : X i = X j) (hc : Conn X (X i) i j) :
    rk X i ≤ rk X j := card_le_card (vpts_mono hij hX hc)

lemma rk_lt {i j : ℕ} (hij : i < j) (hX : X i = X j) (hc : Conn X (X i) i j) :
    rk X i < rk X j := by
  apply card_lt_card
  refine (ssubset_iff_of_subset (vpts_mono hij.le hX hc)).2 ⟨i, ?_, ?_⟩
  · simp only [vpts, mem_filter, mem_range]; exact ⟨hij, hX, by rw [← hX]; exact hc⟩
  · simp [vpts]

/-- If `a < b < c`, `a` and `c` related, and `X b = X a`, then `b` is related to `a`. -/
lemma rel_mid {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (h : Rel X k a c) (hX : X b = X a) :
    Rel X k a b := by
  obtain ⟨h1, h2, h3⟩ := h
  have hac : a ≤ c := le_trans hab hbc
  rw [min_eq_left hac, max_eq_right hac] at h2
  refine ⟨hX.symm, ?_, ?_⟩
  · rw [min_eq_left hab, max_eq_right hab]; exact conn_mono h2 le_rfl hbc
  · have r1 : rk X a ≤ rk X b := rk_le hab hX.symm (conn_mono h2 le_rfl hbc)
    have r2 : rk X b ≤ rk X c := rk_le hbc (hX.trans h1) (by rw [hX]; exact conn_mono h2 hab le_rfl)
    have d1 := Nat.div_le_div_right (c := k) r1
    have d2 := Nat.div_le_div_right (c := k) r2
    omega

/-! ### Component of a point and the counting lemma -/

lemma comp_exists {i : ℕ} (hi : i < N) : ∃ L R, L ≤ i ∧ i < R ∧ R ≤ N ∧
    (∀ t, L ≤ t → t < R → X i ≤ X t) ∧ (0 < L → X (L - 1) < X i) ∧ (R < N → X R < X i) := by
  have hPL : ∃ l, l ≤ i ∧ Conn X (X i) l i := ⟨i, le_rfl, fun t h1 h2 => by
    have : t = i := by omega
    subst this; exact le_rfl⟩
  have hQR : ∃ r, i < r ∧ (N ≤ r ∨ X r < X i) := ⟨N, hi, Or.inl le_rfl⟩
  obtain ⟨hL1, hL2⟩ := Nat.find_spec hPL
  obtain ⟨hR1, hR2⟩ := Nat.find_spec hQR
  have hRN : Nat.find hQR ≤ N := Nat.find_min' hQR ⟨hi, Or.inl le_rfl⟩
  refine ⟨Nat.find hPL, Nat.find hQR, hL1, hR1, hRN, ?_, ?_, ?_⟩
  · intro t ht1 ht2
    rcases le_total t i with h | h
    · exact hL2 t ht1 h
    · rcases h.lt_or_eq with h | h
      · have := Nat.find_min hQR ht2
        push Not at this
        exact (this h).2
      · rw [h]
  · intro hpos
    by_contra hcon
    push Not at hcon
    have := Nat.find_min hPL (show Nat.find hPL - 1 < Nat.find hPL by omega)
    apply this
    refine ⟨by omega, fun t h1 h2 => ?_⟩
    rcases (show t = Nat.find hPL - 1 ∨ Nat.find hPL ≤ t by omega) with h | h
    · rw [h]; exact hcon
    · exact hL2 t h h2
  · intro hlt
    rcases hR2 with h | h
    · omega
    · exact h

lemma card_filter_Ico_split (p : ℕ → Prop) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((Ico a c).filter p).card = ((Ico a b).filter p).card + ((Ico b c).filter p).card := by
  rw [← Ico_union_Ico_eq_Ico hab hbc, filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive a b c))]

lemma cnt (hP : PropP X N k) {L R : ℕ} {v : ℝ} (hRN : R ≤ N)
    (hall : ∀ t, L ≤ t → t < R → v ≤ X t) (hL : 0 < L → X (L - 1) < v)
    (hR : R < N → X R < v) :
    ∀ e, L ≤ e → e ≤ R → (e = R ∨ X e ≤ v) → k ∣ ((Ico L e).filter (fun t => v < X t)).card := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro hLe heR hend
  rcases hLe.lt_or_eq with hlt | heq
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    by_cases hj : X j ≤ v
    · rw [card_filter_Ico_split _ (show L ≤ j by omega) (Nat.le_succ j)]
      have : ((Ico j (j + 1)).filter (fun t => v < X t)).card = 0 := by
        rw [Nat.Ico_succ_singleton, card_eq_zero, filter_eq_empty_iff]
        intro t ht; rw [mem_singleton] at ht; subst ht; exact not_lt.2 hj
      rw [this, add_zero]
      exact ih j (Nat.lt_succ_self j) (by omega) (by omega) (Or.inr hj)
    · push Not at hj
      have hS : ∃ s, L ≤ s ∧ s ≤ j ∧ ∀ t, s ≤ t → t ≤ j → v < X t :=
        ⟨j, by omega, le_rfl, fun t h1 h2 => by
          have : t = j := by omega
          subst this; exact hj⟩
      obtain ⟨hs1, hs2, hs3⟩ := Nat.find_spec hS
      set s := Nat.find hS with hs
      have hsmin : L < s → X (s - 1) ≤ v := by
        intro hLs
        by_contra hcon; push Not at hcon
        have := Nat.find_min hS (show s - 1 < s by omega)
        apply this
        refine ⟨by omega, by omega, fun t h1 h2 => ?_⟩
        rcases (show t = s - 1 ∨ s ≤ t by omega) with h | h
        · rw [h]; exact hcon
        · exact hs3 t h h2
      have hiso : Isolated X N s j := by
        intro t ht1 ht2
        refine ⟨fun hpos => ?_, fun hjN => ?_⟩
        · rcases hs1.lt_or_eq with h | h
          · exact lt_of_le_of_lt (hsmin h) (hs3 t ht1 ht2)
          · rw [← h]; exact lt_trans (hL (by omega)) (hs3 t ht1 ht2)
        · rcases hend with h | h
          · rw [h]; exact lt_trans (hR (by omega)) (hs3 t ht1 ht2)
          · exact lt_of_le_of_lt h (hs3 t ht1 ht2)
      have hdiv := hP s j hs2 (by omega) hiso
      rw [card_filter_Ico_split _ hs1 (show s ≤ j + 1 by omega)]
      have hfull : ((Ico s (j + 1)).filter (fun t => v < X t)).card = j + 1 - s := by
        rw [filter_true_of_mem, Nat.card_Ico]
        intro t ht; rw [mem_Ico] at ht; exact hs3 t ht.1 (by omega)
      rw [hfull]
      refine dvd_add ?_ hdiv
      rcases hs1.lt_or_eq with h | h
      · rw [card_filter_Ico_split _ (show L ≤ s - 1 by omega) (show s - 1 ≤ s by omega)]
        have : ((Ico (s - 1) s).filter (fun t => v < X t)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro t ht; rw [mem_Ico] at ht
          have : t = s - 1 := by omega
          subst this; exact not_lt.2 (hsmin h)
        rw [this, add_zero]
        exact ih (s - 1) (by omega) (by omega) (by omega) (Or.inr (hsmin h))
      · rw [← h]; simp
  · subst heq; simp

lemma exists_rank (S : Finset ℕ) : ∀ r < S.card, ∃ t ∈ S, (S.filter (· < t)).card = r := by
  induction S using Finset.induction_on_max with
  | empty => intro r hr; simp at hr
  | insert a s hlt ih =>
    intro r hr
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [card_insert_of_notMem has] at hr
    rcases (show r < s.card ∨ r = s.card by omega) with h | h
    · obtain ⟨t, ht, htr⟩ := ih r h
      refine ⟨t, mem_insert_of_mem ht, ?_⟩
      rw [filter_insert, if_neg (not_lt.2 (hlt t ht).le)]; exact htr
    · refine ⟨a, mem_insert_self a s, ?_⟩
      rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem (fun x hx => hlt x hx), h]

theorem card_cls (hP : PropP X N k) (hk : 0 < k) (hkN : k ∣ N) {i : ℕ} (hi : i < N) :
    (cls X N k i).card = k := by
  obtain ⟨L, R, hLi, hiR, hRN, hall, hL, hR⟩ := comp_exists (X := X) hi
  set v := X i with hv
  set S := (Ico L R).filter (fun t => X t = v) with hSdef
  -- membership in the component
  have memS : ∀ t, (t < N ∧ X t = v ∧ Conn X v (min i t) (max i t)) ↔ t ∈ S := by
    intro t
    simp only [hSdef, mem_filter, mem_Ico]
    constructor
    · rintro ⟨htN, htv, hc⟩
      refine ⟨⟨?_, ?_⟩, htv⟩
      · by_contra h; push Not at h
        have := hc (L - 1) (by omega) (by omega)
        have := hL (by omega); linarith
      · by_contra h; push Not at h
        have := hc R (by omega) (by omega)
        have := hR (by omega); linarith
    · rintro ⟨⟨h1, h2⟩, htv⟩
      exact ⟨by omega, htv, fun u hu1 hu2 => hall u (by omega) (by omega)⟩
  -- rank of a point of S
  have rkS : ∀ t ∈ S, rk X t = (S.filter (· < t)).card := by
    intro t ht
    have ht' := ht
    simp only [hSdef, mem_filter, mem_Ico] at ht'
    obtain ⟨⟨ht1, ht2⟩, htv⟩ := ht'
    unfold rk; congr 1
    ext s
    simp only [vpts, hSdef, mem_filter, mem_range, mem_Ico, htv]
    constructor
    · rintro ⟨hst, hsv, hc⟩
      refine ⟨⟨⟨?_, by omega⟩, hsv⟩, hst⟩
      by_contra h; push Not at h
      have := hc (L - 1) (by omega) (by omega)
      have := hL (by omega); linarith
    · rintro ⟨⟨⟨h1, h2⟩, hsv⟩, hst⟩
      exact ⟨hst, hsv, fun u hu1 hu2 => hall u (by omega) (by omega)⟩
  have hiS : i ∈ S := by
    simp only [hSdef, mem_filter, mem_Ico]; exact ⟨⟨hLi, hiR⟩, rfl⟩
  -- S has size divisible by k
  have hdivRL : k ∣ R - L := by
    have := hP L (R - 1) (by omega) (by omega) (fun t h1 h2 =>
      ⟨fun hpos => lt_of_lt_of_le (hL hpos) (hall t h1 (by omega)),
       fun hRN' => lt_of_lt_of_le (by rw [show R - 1 + 1 = R by omega]; exact hR (by omega))
         (hall t h1 (by omega))⟩)
    rwa [show R - 1 + 1 - L = R - L by omega] at this
  have hdivG : k ∣ ((Ico L R).filter (fun t => v < X t)).card :=
    cnt hP hRN hall hL hR R (by omega) le_rfl (Or.inl rfl)
  have hsplit := card_filter_add_card_filter_not (s := Ico L R) (fun t => X t = v)
  have hne : (Ico L R).filter (fun t => ¬ X t = v) = (Ico L R).filter (fun t => v < X t) := by
    apply filter_congr
    intro t ht; rw [mem_Ico] at ht
    have := hall t ht.1 ht.2
    constructor
    · intro h; exact lt_of_le_of_ne this (Ne.symm h)
    · intro h; exact ne_of_gt h
  rw [hne, Nat.card_Ico] at hsplit
  have hdivS : k ∣ S.card := by
    have := (Nat.dvd_add_left hdivG).1 (by rw [hsplit]; exact hdivRL)
    exact this
  -- the class
  set g := rk X i / k with hg
  have hcls : cls X N k i = S.filter (fun t => rk X t / k = g) := by
    ext t
    rw [mem_cls, mem_filter, ← memS]
    simp only [Rel]
    constructor
    · rintro ⟨htN, h1, h2, h3⟩
      exact ⟨⟨htN, h1.symm, h2⟩, h3.symm⟩
    · rintro ⟨⟨htN, h1, h2⟩, h3⟩
      exact ⟨htN, h1.symm, h2, h3.symm⟩
  rw [hcls]
  -- strict monotonicity of the rank on S
  have mono : ∀ t ∈ S, ∀ t' ∈ S, t < t' → rk X t < rk X t' := by
    intro t ht t' ht' hlt
    rw [rkS t ht, rkS t' ht']
    apply card_lt_card
    refine (ssubset_iff_of_subset ?_).2 ⟨t, ?_, ?_⟩
    · intro s hs; simp only [mem_filter] at hs ⊢; exact ⟨hs.1, lt_trans hs.2 hlt⟩
    · simp only [mem_filter]; exact ⟨ht, hlt⟩
    · simp
  have hrki : rk X i < S.card := by
    rw [rkS i hiS]
    apply card_lt_card
    refine (ssubset_iff_of_subset (filter_subset _ _)).2 ⟨i, hiS, ?_⟩
    simp
  obtain ⟨m, hm⟩ := hdivS
  have hgm : g < m := by
    by_contra h; push Not at h
    have h1 : g * k ≤ rk X i := Nat.div_mul_le_self _ _
    have h2 : m * k ≤ g * k := Nat.mul_le_mul_right k h
    rw [hm] at hrki
    nlinarith
  have hgk : (g + 1) * k ≤ S.card := by
    rw [hm, mul_comm k m]; exact Nat.mul_le_mul_right k hgm
  suffices hb : (S.filter (fun t => rk X t / k = g)).card = (Ico (g * k) (g * k + k)).card by
    rw [hb, Nat.card_Ico]; omega
  apply card_bij (fun t _ => rk X t)
  · intro t ht
    rw [mem_filter] at ht
    rw [mem_Ico]
    have h1 : rk X t / k * k ≤ rk X t := Nat.div_mul_le_self _ _
    have h2 : rk X t < rk X t / k * k + k := Nat.lt_div_mul_add hk
    rw [ht.2] at h1 h2
    exact ⟨h1, h2⟩
  · intro a ha b hb hab
    rw [mem_filter] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hab (ne_of_lt (mono a ha.1 b hb.1 h))
    · exact absurd hab (ne_of_gt (mono b hb.1 a ha.1 h))
  · intro r hr
    rw [mem_Ico] at hr
    obtain ⟨t, ht, htr⟩ := exists_rank S r (by
      have : (g + 1) * k = g * k + k := by ring
      omega)
    refine ⟨t, ?_, ?_⟩
    · rw [mem_filter]; refine ⟨ht, ?_⟩
      rw [rkS t ht, htr]
      exact Nat.div_eq_of_lt_le (by linarith [mul_comm g k]) (by
        have : (g + 1) * k = g * k + k := by ring
        omega)
    · show rk X t = r
      rw [rkS t ht, htr]

/-! ### The canonical diagram is a diagram whose region contains the point -/

theorem canon_spec (hP : PropP X N k) (hk : 0 < k) (hkN : k ∣ N) :
    IsDiagram N k (canon X N k) ∧ InRegion X (canon X N k) := by
  have memc : ∀ B, B ∈ canon X N k ↔ ∃ i < N, cls X N k i = B := by
    intro B; simp [canon]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro B hB; obtain ⟨i, -, rfl⟩ := (memc B).1 hB; exact filter_subset _ _
  · intro i hi; exact ⟨cls X N k i, (memc _).2 ⟨i, hi, rfl⟩, mem_cls.2 ⟨hi, rel_refl i⟩⟩
  · intro B hB C hC hBC
    obtain ⟨i, -, rfl⟩ := (memc B).1 hB
    obtain ⟨j, -, rfl⟩ := (memc C).1 hC
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    apply hBC
    exact cls_eq (rel_trans (mem_cls.1 ht1).2 (rel_symm (mem_cls.1 ht2).2))
  · intro B hB; obtain ⟨i, hi, rfl⟩ := (memc B).1 hB; exact card_cls hP hk hkN hi
  · intro B hB C hC hBC a b c d hab hbc hcd ha hc hb hd
    obtain ⟨i, -, rfl⟩ := (memc B).1 hB
    obtain ⟨j, -, rfl⟩ := (memc C).1 hC
    have hac : Rel X k a c := rel_trans (rel_symm (mem_cls.1 ha).2) (mem_cls.1 hc).2
    have hbd : Rel X k b d := rel_trans (rel_symm (mem_cls.1 hb).2) (mem_cls.1 hd).2
    have h1 : X a ≤ X b := hac.2.1 b (by omega) (by omega)
    have h2 : X b ≤ X c := hbd.2.1 c (by omega) (by omega)
    have hX : X b = X a := le_antisymm (by rw [hac.1]; exact h2) h1
    have hab' : Rel X k a b := rel_mid hab.le hbc.le hac hX
    apply hBC
    rw [cls_eq (mem_cls.1 ha).2, cls_eq (mem_cls.1 hb).2]
    exact cls_eq hab'
  · intro B hB s hs t ht
    obtain ⟨i, -, rfl⟩ := (memc B).1 hB
    exact ((mem_cls.1 hs).2.1).symm.trans (mem_cls.1 ht).2.1
  · intro B hB C hC hsur s hs t ht
    obtain ⟨i, -, rfl⟩ := (memc B).1 hB
    obtain ⟨j, -, rfl⟩ := (memc C).1 hC
    obtain ⟨a, ha, b, hb, hat, htb⟩ := hsur t ht
    have hab : Rel X k a b := rel_trans (rel_symm (mem_cls.1 ha).2) (mem_cls.1 hb).2
    have hsa : X s = X a := (mem_cls.1 hs).2.1.symm.trans (mem_cls.1 ha).2.1
    have hle : X a ≤ X t := hab.2.1 t (by omega) (by omega)
    rcases hle.lt_or_eq with h | h
    · linarith
    · exfalso
      have hat' : Rel X k a t := rel_mid hat.le htb.le hab h.symm
      have e1 : cls X N k i = cls X N k j := by
        rw [cls_eq (mem_cls.1 ha).2, cls_eq hat', ← cls_eq (mem_cls.1 ht).2]
      rw [e1] at hsur
      exact surrounds_irrefl ⟨t, ht⟩ hsur

/-! ### Uniqueness: a region determines its diagram -/

lemma conn_block {D : Finset (Finset ℕ)} (hD : IsDiagram N k D) (hR : InRegion X D)
    {B : Finset ℕ} (hB : B ∈ D) {s t : ℕ} (hs : s ∈ B) (ht : t ∈ B) : Conn X (X s) s t := by
  intro u hu1 hu2
  rcases hu1.lt_or_eq with h1 | h1
  · rcases hu2.lt_or_eq with h2 | h2
    · rcases between hD hR hB hs ht h1 h2 with h | h
      · exact (hR.1 B hB s hs u h).le
      · exact h.le
    · subst h2; exact (hR.1 B hB s hs u ht).le
  · subst h1; exact le_rfl

theorem block_subset_cls {D : Finset (Finset ℕ)} (hD : IsDiagram N k D) (hR : InRegion X D)
    {B : Finset ℕ} (hB : B ∈ D) (hk : 0 < k) (hBne : B.Nonempty) {i : ℕ} (hi : i ∈ B) :
    B ⊆ cls X N k i := by
  set m := B.min' hBne with hmdef
  have hm : m ∈ B := B.min'_mem hBne
  have hmle : ∀ s ∈ B, m ≤ s := fun s hs => B.min'_le s hs
  have hdec : ∀ s ∈ B, vpts X s = vpts X m ∪ B.filter (· < s) := by
    intro s hs
    have hXs : X s = X m := hR.1 B hB s hs m hm
    ext u
    simp only [vpts, mem_union, mem_filter, mem_range]
    constructor
    · rintro ⟨hus, hXu, hc⟩
      by_cases hum : u < m
      · left
        refine ⟨hum, hXu.trans hXs, ?_⟩
        rw [hXs] at hc; exact conn_mono hc le_rfl (hmle s hs)
      · right
        refine ⟨?_, hus⟩
        push Not at hum
        rcases hum.lt_or_eq with h | h
        · rcases between hD hR hB hm hs h hus with h' | h'
          · exact h'
          · exfalso; linarith
        · rw [← h]; exact hm
    · rintro (⟨hum, hXu, hc⟩ | ⟨huB, hus⟩)
      · refine ⟨lt_of_lt_of_le hum (hmle s hs), hXu.trans hXs.symm, ?_⟩
        rw [hXs]; exact conn_trans hc (conn_block hD hR hB hm hs)
      · refine ⟨hus, hR.1 B hB u huB s hs, ?_⟩
        rw [← hR.1 B hB u huB s hs]; exact conn_block hD hR hB huB hs
  have hdisj : ∀ s, Disjoint (vpts X m) (B.filter (· < s)) := by
    intro s; rw [Finset.disjoint_left]; intro u hu1 hu2
    simp only [vpts, mem_filter, mem_range] at hu1 hu2
    have := hmle u hu2.1; omega
  have hdvd : k ∣ rk X m := by
    unfold rk
    apply union_dvd hD
    · intro u hu; simp only [vpts, mem_filter, mem_range] at hu
      exact mem_range.2 (lt_trans hu.1 (mem_range.1 (hD.1 B hB hm)))
    · intro t ht C hC htC c hc
      simp only [vpts, mem_filter, mem_range] at ht ⊢
      obtain ⟨htm, hXt, hct⟩ := ht
      have hCB : C ≠ B := by rintro rfl; exact absurd (hmle t htC) (not_le.2 htm)
      have hXc : X c = X m := (hR.1 C hC c hc t htC).trans hXt
      have hcm : c < m := by
        by_contra h; push Not at h
        rcases h.lt_or_eq with h | h
        · rcases between hD hR hC htC hc htm h with h' | h'
          · exact Finset.disjoint_left.1 (hD.2.2.1 C hC B hB hCB) h' hm
          · linarith
        · exact Finset.disjoint_left.1 (hD.2.2.1 C hC B hB hCB) (h ▸ hc) hm
      refine ⟨hcm, hXc, ?_⟩
      intro u hu1 hu2
      by_cases hut : t ≤ u
      · exact hct u hut hu2
      · push Not at hut
        rcases hu1.lt_or_eq with h | h
        · rcases between hD hR hC hc htC h hut with h' | h'
          · have := hR.1 C hC u h' t htC; linarith
          · linarith
        · subst h; linarith
  have hrk : ∀ s ∈ B, rk X s / k = rk X m / k := by
    intro s hs
    have hlt : (B.filter (· < s)).card < k := by
      rw [← hD.2.2.2.1 B hB]; apply card_lt_card
      exact (ssubset_iff_of_subset (filter_subset _ _)).2 ⟨s, hs, by simp⟩
    obtain ⟨q, hq⟩ := hdvd
    have e1 : rk X s = k * q + (B.filter (· < s)).card := by
      unfold rk; rw [hdec s hs, card_union_of_disjoint (hdisj s)]; unfold rk at hq; rw [hq]
    rw [e1, hq, Nat.mul_add_div hk, Nat.div_eq_of_lt hlt, Nat.mul_div_cancel_left q hk, add_zero]
  intro j hj
  rw [mem_cls]
  refine ⟨mem_range.1 (hD.1 B hB hj), hR.1 B hB i hi j hj, ?_, (hrk i hi).trans (hrk j hj).symm⟩
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]; exact conn_block hD hR hB hi hj
  · rw [min_eq_right h, max_eq_left h, hR.1 B hB i hi j hj]; exact conn_block hD hR hB hj hi

theorem eq_canon {D : Finset (Finset ℕ)} (hD : IsDiagram N k D) (hR : InRegion X D)
    (hk : 0 < k) (hkN : k ∣ N) : D = canon X N k := by
  have hP := regionP hD hR
  have key : ∀ B ∈ D, ∀ i ∈ B, B = cls X N k i := by
    intro B hB i hi
    apply eq_of_subset_of_card_le (block_subset_cls hD hR hB hk ⟨i, hi⟩ hi)
    rw [card_cls hP hk hkN (mem_range.1 (hD.1 B hB hi)), hD.2.2.2.1 B hB]
  ext B
  simp only [canon, mem_image, mem_range]
  constructor
  · intro hB
    have hne : B.Nonempty := card_pos.1 (by rw [hD.2.2.2.1 B hB]; exact hk)
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, mem_range.1 (hD.1 B hB hi), (key B hB i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨C, hC, hiC⟩ := hD.2.1 i hi
    rw [← key C hC i hiC]; exact hC

/-! ### Every region is nonempty -/

def depthPt (D : Finset (Finset ℕ)) (i : ℕ) : ℝ :=
  ((D.filter (fun B => ∃ C ∈ D, i ∈ C ∧ Surrounds B C)).card : ℝ)

theorem depth_zero (D : Finset (Finset ℕ)) : depthPt D 0 = 0 := by
  unfold depthPt
  rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  rintro B - ⟨C, -, h0, hs⟩
  obtain ⟨a, -, -, -, ha, -⟩ := hs 0 h0
  omega

theorem depth_region {D : Finset (Finset ℕ)} (hD : IsDiagram N k D) (hk : 0 < k) :
    InRegion (depthPt D) D := by
  have hval : ∀ C ∈ D, ∀ i ∈ C, depthPt D i = ((D.filter (fun B => Surrounds B C)).card : ℝ) := by
    intro C hC i hi
    unfold depthPt; congr 2
    apply filter_congr
    intro B _
    constructor
    · rintro ⟨C', hC', hiC', hs⟩
      by_cases hCC : C' = C
      · rw [← hCC]; exact hs
      · exact absurd hi (Finset.disjoint_left.1 (hD.2.2.1 C' hC' C hC hCC) hiC')
    · intro hs; exact ⟨C, hC, hi, hs⟩
  refine ⟨fun B hB i hi j hj => by rw [hval B hB i hi, hval B hB j hj], ?_⟩
  intro B hB C hC hBC i hi j hj
  rw [hval B hB i hi, hval C hC j hj, Nat.cast_lt]
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).2 ⟨B, ?_, ?_⟩
  · intro A hA; rw [mem_filter] at hA ⊢; exact ⟨hA.1, surrounds_trans hA.2 hBC⟩
  · rw [mem_filter]; exact ⟨hB, hBC⟩
  · rw [mem_filter]; intro h
    exact surrounds_irrefl (card_pos.1 (by rw [hD.2.2.2.1 B hB]; exact hk)) h.2

/-! ## The function `H` of Cachazo and Giménez Umbert, arXiv:2205.02722 -/

/-- The points `x_0, …, x_{n-3}` with the frame choice `x_0 := 0` of eq. (2.8). -/
def Xof (x : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else x i

/-- Eq. (2.8): the tropical minor `Δ_{a,b}`. -/
def DeltaTrop (n : ℕ) (x : ℕ → ℝ) (a b : ℕ) : ℝ :=
  if h : 2 ≤ a ∧ a ≤ b - 1 ∧ 4 ≤ b ∧ b ≤ n then
    (Icc (a - 2) (b - 3)).inf' (nonempty_Icc.2 (by omega)) (Xof x)
  else 0

/-- Eq. (2.15). -/
def fab (n : ℕ) (x : ℕ → ℝ) (a b : ℕ) : ℝ :=
  DeltaTrop n x a b - DeltaTrop n x a (b + 1) - DeltaTrop n x (a - 1) b
    + DeltaTrop n x (a - 1) (b + 1)

/-- Eq. (7.4): the sum of `f_{[a,b]}` over `a < b` with `b - a` not divisible by `p - 2`. -/
def Hphi (n p : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, if a < b ∧ ¬ (p - 2) ∣ (b - a) then fab n x a b else 0

lemma inf'_congr_set (f : ℕ → ℝ) {s t : Finset ℕ} (hs : s.Nonempty) (ht : t.Nonempty)
    (h : s = t) : s.inf' hs f = t.inf' ht f := by subst h; rfl

lemma Delta_val (x : ℕ → ℝ) {n a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ n)
    (s : Finset ℕ) (hs : s.Nonempty) (hset : Icc (a - 2) (b - 3) = s) :
    DeltaTrop n x a b = s.inf' hs (Xof x) := by
  unfold DeltaTrop
  by_cases h4 : 4 ≤ b
  · rw [dif_pos ⟨ha, by omega, h4, hb⟩]; exact inf'_congr_set _ _ _ hset
  · rw [dif_neg (by omega)]
    have hb3 : b = 3 := by omega
    have ha2 : a = 2 := by omega
    subst hb3 ha2
    have : s = {0} := by rw [← hset]; rfl
    subst this
    rw [inf'_singleton]; simp [Xof]

lemma Delta_zero (x : ℕ → ℝ) {n a b : ℕ} (h : a < 2 ∨ n < b) : DeltaTrop n x a b = 0 := by
  unfold DeltaTrop; rw [dif_neg (by omega)]

lemma fab_one (x : ℕ → ℝ) (n b : ℕ) : fab n x 1 b = 0 := by
  unfold fab
  rw [Delta_zero x (Or.inl (by norm_num)), Delta_zero x (Or.inl (by norm_num)),
    Delta_zero x (Or.inl (by norm_num)), Delta_zero x (Or.inl (by norm_num))]
  ring

lemma fab_eq (x : ℕ → ℝ) {N i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    fab (N + 2) x (i + 2) (j + 3) =
      (Icc i j).inf' (nonempty_Icc.2 hij) (Xof x)
      - (if j + 1 < N then min (Xof x (j + 1)) ((Icc i j).inf' (nonempty_Icc.2 hij) (Xof x)) else 0)
      - (if 0 < i then min (Xof x (i - 1)) ((Icc i j).inf' (nonempty_Icc.2 hij) (Xof x)) else 0)
      + (if 0 < i ∧ j + 1 < N then min (Xof x (i - 1))
          (min (Xof x (j + 1)) ((Icc i j).inf' (nonempty_Icc.2 hij) (Xof x))) else 0) := by
  have H0 := nonempty_Icc.2 hij
  unfold fab
  have h1 : DeltaTrop (N + 2) x (i + 2) (j + 3) = (Icc i j).inf' H0 (Xof x) :=
    Delta_val x (by omega) (by omega) (by omega) _ _ (by congr 1 <;> omega)
  have h2 : DeltaTrop (N + 2) x (i + 2) (j + 3 + 1) =
      (if j + 1 < N then min (Xof x (j + 1)) ((Icc i j).inf' H0 (Xof x)) else 0) := by
    split_ifs with h
    · rw [Delta_val x (by omega) (by omega) (by omega) (insert (j + 1) (Icc i j))
        (insert_nonempty _ _) (by ext t; simp only [mem_Icc, mem_insert]; omega), inf'_insert H0]

    · exact Delta_zero x (Or.inr (by omega))
  have h3 : DeltaTrop (N + 2) x (i + 2 - 1) (j + 3) =
      (if 0 < i then min (Xof x (i - 1)) ((Icc i j).inf' H0 (Xof x)) else 0) := by
    split_ifs with h
    · rw [Delta_val x (by omega) (by omega) (by omega) (insert (i - 1) (Icc i j))
        (insert_nonempty _ _) (by ext t; simp only [mem_Icc, mem_insert]; omega), inf'_insert H0]

    · exact Delta_zero x (Or.inl (by omega))
  have h4 : DeltaTrop (N + 2) x (i + 2 - 1) (j + 3 + 1) =
      (if 0 < i ∧ j + 1 < N then min (Xof x (i - 1))
          (min (Xof x (j + 1)) ((Icc i j).inf' H0 (Xof x))) else 0) := by
    split_ifs with h
    · rw [Delta_val x (by omega) (by omega) (by omega) (insert (i - 1) (insert (j + 1) (Icc i j)))
        (insert_nonempty _ _) (by ext t; simp only [mem_Icc, mem_insert]; omega),
        inf'_insert (insert_nonempty _ _), inf'_insert H0]

    · rcases not_and_or.1 h with h | h
      · exact Delta_zero x (Or.inl (by omega))
      · exact Delta_zero x (Or.inr (by omega))
  rw [h1, h2, h3, h4]

lemma term_lemma (A B C : ℝ) (L R : Prop) [Decidable L] [Decidable R] (h : L ∨ R) :
    0 ≤ A - (if R then min C A else 0) - (if L then min B A else 0)
        + (if L ∧ R then min B (min C A) else 0) ∧
    (A - (if R then min C A else 0) - (if L then min B A else 0)
        + (if L ∧ R then min B (min C A) else 0) = 0 ↔ (L ∧ A ≤ B) ∨ (R ∧ A ≤ C)) := by
  by_cases hL : L <;> by_cases hR : R
  · rw [if_pos hR, if_pos hL, if_pos ⟨hL, hR⟩]
    have e : ((L ∧ A ≤ B) ∨ (R ∧ A ≤ C)) ↔ (A ≤ B ∨ A ≤ C) := by
      constructor
      · rintro (h | h); exacts [Or.inl h.2, Or.inr h.2]
      · rintro (h | h); exacts [Or.inl ⟨hL, h⟩, Or.inr ⟨hR, h⟩]
    rw [e]
    simp only [min_def]
    split_ifs <;> refine ⟨by linarith, fun hT => ?_, fun hd => ?_⟩ <;>
      first
      | (rcases hd with hd | hd <;> linarith)
      | (by_contra hc; rw [not_or, not_le, not_le] at hc; linarith [hc.1, hc.2])
  · rw [if_neg hR, if_pos hL, if_neg (fun h => hR h.2)]
    have e : ((L ∧ A ≤ B) ∨ (R ∧ A ≤ C)) ↔ A ≤ B := by
      constructor
      · rintro (h | h); exacts [h.2, absurd h.1 hR]
      · intro h; exact Or.inl ⟨hL, h⟩
    rw [e]
    simp only [min_def]
    split_ifs <;> refine ⟨by linarith, fun hT => ?_, fun hd => ?_⟩ <;>
      first
      | linarith
      | (by_contra hc; rw [not_le] at hc; linarith)
  · rw [if_pos hR, if_neg hL, if_neg (fun h => hL h.1)]
    have e : ((L ∧ A ≤ B) ∨ (R ∧ A ≤ C)) ↔ A ≤ C := by
      constructor
      · rintro (h | h); exacts [absurd h.1 hL, h.2]
      · intro h; exact Or.inr ⟨hR, h⟩
    rw [e]
    simp only [min_def]
    split_ifs <;> refine ⟨by linarith, fun hT => ?_, fun hd => ?_⟩ <;>
      first
      | linarith
      | (by_contra hc; rw [not_le] at hc; linarith)
  · exact absurd h (by tauto)

/-- One term of `H`: nonnegative, and zero exactly when the interval is not isolated. -/
lemma term_spec (x : ℕ → ℝ) {N k i j : ℕ} (hkN : k ∣ N) (hij : i ≤ j) (hj : j < N)
    (hnd : ¬ k ∣ (j + 1 - i)) :
    0 ≤ fab (N + 2) x (i + 2) (j + 3) ∧
      (fab (N + 2) x (i + 2) (j + 3) = 0 ↔ ¬ Isolated (Xof x) N i j) := by
  have hLR : 0 < i ∨ j + 1 < N := by
    by_contra h; push Not at h
    apply hnd; rwa [show j + 1 - i = N by omega]
  rw [fab_eq x hij hj]
  obtain ⟨hnn, hiff⟩ := term_lemma ((Icc i j).inf' (nonempty_Icc.2 hij) (Xof x))
    (Xof x (i - 1)) (Xof x (j + 1)) (0 < i) (j + 1 < N) hLR
  refine ⟨hnn, hiff.trans ?_⟩
  constructor
  · rintro (⟨hL, hAB⟩ | ⟨hR, hAC⟩) hiso
    · obtain ⟨t, ht, hteq⟩ := exists_mem_eq_inf' (nonempty_Icc.2 hij) (Xof x)
      rw [mem_Icc] at ht
      have := (hiso t ht.1 ht.2).1 hL; linarith
    · obtain ⟨t, ht, hteq⟩ := exists_mem_eq_inf' (nonempty_Icc.2 hij) (Xof x)
      rw [mem_Icc] at ht
      have := (hiso t ht.1 ht.2).2 hR; linarith
  · intro hn
    by_contra hcon
    rw [not_or, not_and_or, not_and_or, not_le, not_le] at hcon
    apply hn
    intro t ht1 ht2
    have hA : (Icc i j).inf' (nonempty_Icc.2 hij) (Xof x) ≤ Xof x t :=
      inf'_le _ (mem_Icc.2 ⟨ht1, ht2⟩)
    refine ⟨fun hL => ?_, fun hR => ?_⟩
    · rcases hcon.1 with h | h
      · exact absurd hL h
      · linarith
    · rcases hcon.2 with h | h
      · exact absurd hR h
      · linarith

theorem H_zero_iff (p N : ℕ) (hp : 3 ≤ p) (hdiv : (p - 2) ∣ N) (x : ℕ → ℝ) :
    Hphi (N + 2) p x = 0 ↔ PropP (Xof x) N (p - 2) := by
  set k := p - 2 with hk
  -- shape of a term
  have hshape : ∀ a ∈ Icc 1 (N + 2), ∀ b ∈ Icc 1 (N + 2), a < b → ¬ k ∣ (b - a) →
      a = 1 ∨ ∃ i j, a = i + 2 ∧ b = j + 3 ∧ i ≤ j ∧ j < N ∧ ¬ k ∣ (j + 1 - i) := by
    intro a ha b hb hab hnd
    rw [mem_Icc] at ha hb
    rcases (show a = 1 ∨ 2 ≤ a by omega) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨a - 2, b - 3, by omega, by omega, by omega, by omega, ?_⟩
      rwa [show b - 3 + 1 - (a - 2) = b - a by omega]
  have hnn : ∀ a ∈ Icc 1 (N + 2), ∀ b ∈ Icc 1 (N + 2),
      0 ≤ (if a < b ∧ ¬ k ∣ (b - a) then fab (N + 2) x a b else 0) := by
    intro a ha b hb
    split_ifs with hc
    · rcases hshape a ha b hb hc.1 hc.2 with h | ⟨i, j, rfl, rfl, hij, hj, hnd⟩
      · rw [h, fab_one]
      · exact (term_spec x hdiv hij hj hnd).1
    · exact le_rfl
  unfold Hphi
  rw [sum_eq_zero_iff_of_nonneg (fun a ha => sum_nonneg (hnn a ha))]

  have step : (∀ a ∈ Icc 1 (N + 2), ∑ b ∈ Icc 1 (N + 2),
      (if a < b ∧ ¬ k ∣ (b - a) then fab (N + 2) x a b else 0) = 0) ↔
      (∀ a ∈ Icc 1 (N + 2), ∀ b ∈ Icc 1 (N + 2),
      (if a < b ∧ ¬ k ∣ (b - a) then fab (N + 2) x a b else 0) = 0) := by
    constructor
    · intro h a ha; exact (sum_eq_zero_iff_of_nonneg (hnn a ha)).1 (h a ha)
    · intro h a ha; exact (sum_eq_zero_iff_of_nonneg (hnn a ha)).2 (h a ha)
  rw [step]
  constructor
  · intro h i j hij hjN hiso
    by_contra hnd
    have hab := h (i + 2) (mem_Icc.2 ⟨by omega, by omega⟩) (j + 3) (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [if_pos ⟨by omega, by rwa [show j + 3 - (i + 2) = j + 1 - i by omega]⟩] at hab
    exact ((term_spec x hdiv hij hjN hnd).2.1 hab) hiso
  · intro hP a ha b hb
    split_ifs with hc
    · rcases hshape a ha b hb hc.1 hc.2 with h | ⟨i, j, rfl, rfl, hij, hj, hnd⟩
      · rw [h, fab_one]
      · refine (term_spec x hdiv hij hj hnd).2.2 (fun hiso => hnd ?_)
        exact hP i j hij hj hiso
    · rfl

/-! ## Main results -/

/-- Conjecture 7.3 of Cachazo–Giménez Umbert (arXiv:2205.02722), region part: the zero set
of `H` is the union of the regions of the non-crossing `(p-2)`-chord diagrams on the points
`0, …, n-3`. -/
theorem conjecture_7_3_zero_set (p n : ℕ) (hp : 3 ≤ p) (hn : 2 ≤ n) (hdiv : (p - 2) ∣ (n - 2))
    (x : ℕ → ℝ) :
    Hphi n p x = 0 ↔ ∃ D, IsDiagram (n - 2) (p - 2) D ∧ InRegion (Xof x) D := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel] at hdiv ⊢
  rw [H_zero_iff p N hp hdiv x]
  constructor
  · intro hP; exact ⟨canon (Xof x) N (p - 2), canon_spec hP (by omega) hdiv⟩
  · rintro ⟨D, hD, hR⟩; exact regionP hD hR

/-- Distinct diagrams have disjoint regions (so the regions are in bijection with the
diagrams). -/
theorem conjecture_7_3_regions_disjoint (p n : ℕ) (hp : 3 ≤ p) (hdiv : (p - 2) ∣ (n - 2))
    {D D' : Finset (Finset ℕ)} (hD : IsDiagram (n - 2) (p - 2) D)
    (hD' : IsDiagram (n - 2) (p - 2) D') (x : ℕ → ℝ)
    (h : InRegion (Xof x) D) (h' : InRegion (Xof x) D') : D = D' :=
  (eq_canon hD h (by omega) hdiv).trans (eq_canon hD' h' (by omega) hdiv).symm

/-- Every region is nonempty. -/
theorem conjecture_7_3_region_nonempty (p n : ℕ) (hp : 3 ≤ p)
    {D : Finset (Finset ℕ)} (hD : IsDiagram (n - 2) (p - 2) D) :
    ∃ x : ℕ → ℝ, InRegion (Xof x) D := by
  refine ⟨depthPt D, ?_⟩
  have : Xof (depthPt D) = depthPt D := by
    funext i; unfold Xof; split_ifs with h
    · rw [h, depth_zero]
    · rfl
  rw [this]; exact depth_region hD (by omega)

end PhiP

namespace PhiP

/-! ## The Giménez Umbert–Yeats closed form (arXiv:2403.17051, Section 5.1) -/

/-- `min(X_a, …, X_b)`, and `0` if `a > b`. -/
def mn (X : ℕ → ℝ) (a b : ℕ) : ℝ := if h : a ≤ b then (Icc a b).inf' (nonempty_Icc.2 h) X else 0

/-- The conjectured function `H^{φ^p}`: `Σ_a x_a − Σ_X min + 2 Σ_Y min`, where `X` is the set of
pairs `a < b` with `b − a ∈ {1, p−3, p−1, 2p−5, 2p−3, …}` (that is, `b − a ≡ ±1 mod p−2`) and `Y`
the pairs `a < b` with `b − a ≡ 0 mod p − 2`; points `0, …, n−3`, with `x_0 = 0`. -/
def HGY (n p : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (n - 2), Xof x a
  - ∑ a ∈ range (n - 2), ∑ b ∈ range (n - 2),
      (if a < b ∧ ((p - 2) ∣ (b - a + 1) ∨ (p - 2) ∣ (b - a - 1)) then mn (Xof x) a b else 0)
  + 2 * ∑ a ∈ range (n - 2), ∑ b ∈ range (n - 2),
      (if a < b ∧ (p - 2) ∣ (b - a) then mn (Xof x) a b else 0)

lemma mn_eq (X : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) : mn X a b = (Icc a b).inf' (nonempty_Icc.2 h) X := by
  unfold mn; rw [dif_pos h]

lemma mn_self (X : ℕ → ℝ) (a : ℕ) : mn X a a = X a := by
  rw [mn_eq X le_rfl]
  rw [inf'_congr_set X _ (singleton_nonempty a) (Icc_self a), inf'_singleton]

lemma fab_eq2 (x : ℕ → ℝ) {N i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    fab (N + 2) x (i + 2) (j + 3) =
      mn (Xof x) i j - (if j + 1 < N then mn (Xof x) i (j + 1) else 0)
      - (if 0 < i then mn (Xof x) (i - 1) j else 0)
      + (if 0 < i ∧ j + 1 < N then mn (Xof x) (i - 1) (j + 1) else 0) := by
  unfold fab
  have h1 : DeltaTrop (N + 2) x (i + 2) (j + 3) = mn (Xof x) i j := by
    rw [mn_eq _ hij]; exact Delta_val x (by omega) (by omega) (by omega) _ _ (by congr 1 <;> omega)
  have h2 : DeltaTrop (N + 2) x (i + 2) (j + 3 + 1) =
      (if j + 1 < N then mn (Xof x) i (j + 1) else 0) := by
    split_ifs with h
    · rw [mn_eq _ (by omega)]
      exact Delta_val x (by omega) (by omega) (by omega) _ _ (by congr 1 <;> omega)
    · exact Delta_zero x (Or.inr (by omega))
  have h3 : DeltaTrop (N + 2) x (i + 2 - 1) (j + 3) =
      (if 0 < i then mn (Xof x) (i - 1) j else 0) := by
    split_ifs with h
    · rw [mn_eq _ (by omega)]
      exact Delta_val x (by omega) (by omega) (by omega) _ _ (by congr 1 <;> omega)
    · exact Delta_zero x (Or.inl (by omega))
  have h4 : DeltaTrop (N + 2) x (i + 2 - 1) (j + 3 + 1) =
      (if 0 < i ∧ j + 1 < N then mn (Xof x) (i - 1) (j + 1) else 0) := by
    split_ifs with h
    · rw [mn_eq _ (by omega)]
      exact Delta_val x (by omega) (by omega) (by omega) _ _ (by congr 1 <;> omega)
    · rcases not_and_or.1 h with h | h
      · exact Delta_zero x (Or.inl (by omega))
      · exact Delta_zero x (Or.inr (by omega))
  rw [h1, h2, h3, h4]

/-- Dropping the first index of a sum whose first term vanishes. -/
lemma sum_shift (N : ℕ) (G : ℕ → ℝ) (h0 : G 0 = 0) :
    ∑ j ∈ range N, G j = ∑ j ∈ range N, (if j + 1 < N then G (j + 1) else 0) := by
  cases N with
  | zero => simp
  | succ M =>
    rw [sum_range_succ' G, h0, add_zero, sum_range_succ, if_neg (by omega), add_zero]
    apply sum_congr rfl
    intro j hj; rw [mem_range] at hj; rw [if_pos (by omega)]

/-- Reindexing the sum over `a, b ∈ [1, n]` to intervals `[i, j]` of points. -/
lemma Hphi_reindex (p N : ℕ) (x : ℕ → ℝ) :
    Hphi (N + 2) p x = ∑ i ∈ range N, ∑ j ∈ range N,
      (if i ≤ j ∧ ¬ (p - 2) ∣ (j + 1 - i) then fab (N + 2) x (i + 2) (j + 3) else 0) := by
  unfold Hphi
  have hA : ∀ F : ℕ → ℝ, F 1 = 0 → F (N + 2) = 0 →
      ∑ a ∈ Icc 1 (N + 2), F a = ∑ i ∈ range N, F (i + 2) := by
    intro F h1 h2
    rw [← sum_image (s := range N) (g := fun i => i + 2) (fun a _ b _ h => by simpa using h)]
    symm
    apply sum_subset
    · intro a ha; simp only [mem_image, mem_range] at ha; obtain ⟨i, hi, rfl⟩ := ha
      rw [mem_Icc]; omega
    · intro a ha hna
      rw [mem_Icc] at ha
      simp only [mem_image, mem_range, not_exists, not_and] at hna
      rcases (show a = 1 ∨ a = N + 2 ∨ (2 ≤ a ∧ a ≤ N + 1) by omega) with h | h | h
      · rw [h, h1]
      · rw [h, h2]
      · exact absurd (by omega : a - 2 + 2 = a) (hna (a - 2) (by omega))
  have hB : ∀ (a : ℕ) (F : ℕ → ℝ), F 1 = 0 → F 2 = 0 →
      ∑ b ∈ Icc 1 (N + 2), F b = ∑ j ∈ range N, F (j + 3) := by
    intro a F h1 h2
    rw [← sum_image (s := range N) (g := fun j => j + 3) (fun a _ b _ h => by simpa using h)]
    symm
    apply sum_subset
    · intro b hb; simp only [mem_image, mem_range] at hb; obtain ⟨j, hj, rfl⟩ := hb
      rw [mem_Icc]; omega
    · intro b hb hnb
      rw [mem_Icc] at hb
      simp only [mem_image, mem_range, not_exists, not_and] at hnb
      rcases (show b = 1 ∨ b = 2 ∨ (3 ≤ b ∧ b ≤ N + 2) by omega) with h | h | h
      · rw [h, h1]
      · rw [h, h2]
      · exact absurd (by omega : b - 3 + 3 = b) (hnb (b - 3) (by omega))
  rw [hA]
  · apply sum_congr rfl
    intro i hi
    rw [hB (i + 2)]
    · apply sum_congr rfl
      intro j hj
      have e1 : (i + 2 < j + 3) ↔ i ≤ j := by omega
      have e2 : j + 3 - (i + 2) = j + 1 - i := by omega
      simp only [e1, e2]
    · rw [if_neg (by omega)]
    · rw [if_neg (by omega)]
  · apply sum_eq_zero; intro b _; split_ifs <;> simp [fab_one]
  · apply sum_eq_zero; intro b hb; rw [mem_Icc] at hb; rw [if_neg (by omega)]

/-- `1` if `k ∤ ℓ`, else `0`. -/
def ee (k ℓ : ℕ) : ℝ := if k ∣ ℓ then 0 else 1

/-- Coefficient of `min(x_i, …, x_j)` in `H`, as a function of the length `ℓ = j + 1 − i`. -/
def cc (k ℓ : ℕ) : ℝ :=
  ee k ℓ - 2 * (if 2 ≤ ℓ then ee k (ℓ - 1) else 0) + (if 3 ≤ ℓ then ee k (ℓ - 2) else 0)

theorem Hphi_expand (p N : ℕ) (x : ℕ → ℝ) :
    Hphi (N + 2) p x = ∑ i ∈ range N, ∑ j ∈ range N,
      (if i ≤ j then cc (p - 2) (j + 1 - i) * mn (Xof x) i j else 0) := by
  set k := p - 2
  set X := Xof x
  rw [Hphi_reindex]
  -- four pieces
  have hsplit : ∀ i ∈ range N, ∀ j ∈ range N,
      (if i ≤ j ∧ ¬ k ∣ (j + 1 - i) then fab (N + 2) x (i + 2) (j + 3) else 0) =
      (if i ≤ j then ee k (j + 1 - i) * mn X i j else 0)
      - (if i ≤ j ∧ j + 1 < N then ee k (j + 1 - i) * mn X i (j + 1) else 0)
      - (if i ≤ j ∧ 0 < i then ee k (j + 1 - i) * mn X (i - 1) j else 0)
      + (if i ≤ j ∧ 0 < i ∧ j + 1 < N then ee k (j + 1 - i) * mn X (i - 1) (j + 1) else 0) := by
    intro i _ j hj
    rw [mem_range] at hj
    by_cases hij : i ≤ j
    · rw [fab_eq2 x hij hj]
      unfold ee
      by_cases hd : k ∣ (j + 1 - i) <;> by_cases h1 : j + 1 < N <;> by_cases h2 : 0 < i <;>
        simp [hij, hd, h1, h2]
      all_goals ring
    · simp [hij]
  rw [sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => hsplit i hi j hj))]
  simp only [sum_add_distrib, sum_sub_distrib]
  -- the shifted pieces
  have hS2 : ∑ i ∈ range N, ∑ j ∈ range N,
      (if i ≤ j ∧ j + 1 < N then ee k (j + 1 - i) * mn X i (j + 1) else 0) =
      ∑ i ∈ range N, ∑ j ∈ range N, (if i + 1 ≤ j then ee k (j - i) * mn X i j else 0) := by
    apply sum_congr rfl; intro i _
    rw [sum_shift N (fun j => if i + 1 ≤ j then ee k (j - i) * mn X i j else 0) (by simp)]
    apply sum_congr rfl; intro j _
    by_cases h1 : j + 1 < N <;> by_cases h2 : i ≤ j <;> simp [h1, h2]
  have hS3 : ∑ i ∈ range N, ∑ j ∈ range N,
      (if i ≤ j ∧ 0 < i then ee k (j + 1 - i) * mn X (i - 1) j else 0) =
      ∑ i ∈ range N, ∑ j ∈ range N, (if i + 1 ≤ j then ee k (j - i) * mn X i j else 0) := by
    rw [sum_comm, sum_comm (s := range N) (t := range N)
      (f := fun i j => if i + 1 ≤ j then ee k (j - i) * mn X i j else 0)]
    apply sum_congr rfl; intro j hj
    rw [mem_range] at hj
    rw [sum_shift N (fun i => if i ≤ j ∧ 0 < i then ee k (j + 1 - i) * mn X (i - 1) j else 0)
      (by simp)]
    apply sum_congr rfl; intro i _
    by_cases h1 : i + 1 ≤ j
    · rw [if_pos (by omega), if_pos ⟨by omega, by omega⟩, if_pos h1]
      congr 2 <;> omega
    · rw [if_neg h1]; split_ifs with h h' <;> first | rfl | (exfalso; omega)
  have hS4 : ∑ i ∈ range N, ∑ j ∈ range N,
      (if i ≤ j ∧ 0 < i ∧ j + 1 < N then ee k (j + 1 - i) * mn X (i - 1) (j + 1) else 0) =
      ∑ i ∈ range N, ∑ j ∈ range N, (if i + 2 ≤ j then ee k (j - 1 - i) * mn X i j else 0) := by
    have r1 : ∀ i ∈ range N, ∑ j ∈ range N, (if i + 2 ≤ j then ee k (j - 1 - i) * mn X i j else 0)
        = ∑ j ∈ range N, (if i + 1 ≤ j ∧ j + 1 < N then ee k (j - i) * mn X i (j + 1) else 0) := by
      intro i _
      rw [sum_shift N (fun j => if i + 2 ≤ j then ee k (j - 1 - i) * mn X i j else 0) (by simp)]
      apply sum_congr rfl; intro j _
      by_cases h1 : j + 1 < N <;> by_cases h2 : i + 1 ≤ j
      · rw [if_pos h1, if_pos (by omega), if_pos ⟨h2, h1⟩]; congr 2 <;> omega
      · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
    rw [sum_congr rfl r1, sum_comm, sum_comm (s := range N) (t := range N)
      (f := fun i j => if i + 1 ≤ j ∧ j + 1 < N then ee k (j - i) * mn X i (j + 1) else 0)]
    apply sum_congr rfl; intro j hj
    rw [sum_shift N (fun i => if i ≤ j ∧ 0 < i ∧ j + 1 < N then
      ee k (j + 1 - i) * mn X (i - 1) (j + 1) else 0) (by simp)]
    apply sum_congr rfl; intro i _
    by_cases h1 : i + 1 ≤ j ∧ j + 1 < N
    · rw [if_pos (by omega), if_pos ⟨h1.1.trans' (by omega), by omega, h1.2⟩, if_pos h1]
      congr 2 <;> omega
    · rw [if_neg h1]; split_ifs with h h' <;> first | rfl | (exfalso; omega)
  rw [hS2, hS3, hS4]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  unfold cc
  by_cases h0 : i ≤ j
  · by_cases h1 : i + 1 ≤ j
    · by_cases h2 : i + 2 ≤ j
      · rw [if_pos h0, if_pos h1, if_pos h2, if_pos h0, if_pos (by omega), if_pos (by omega),
          show j + 1 - i - 1 = j - i by omega, show j + 1 - i - 2 = j - 1 - i by omega]
        ring
      · rw [if_pos h0, if_pos h1, if_neg h2, if_pos h0, if_pos (by omega), if_neg (by omega),
          show j + 1 - i - 1 = j - i by omega]
        ring
    · rw [if_pos h0, if_neg h1, if_neg (by omega), if_pos h0, if_neg (by omega), if_neg (by omega)]
      ring
  · rw [if_neg h0, if_neg (by omega), if_neg (by omega), if_neg h0]; ring

lemma coeff_point {k : ℕ} (hk : 3 ≤ k) (a b : ℕ) (m : ℝ) :
    (if a = b then m else 0) - (if a < b ∧ (k ∣ (b - a + 1) ∨ k ∣ (b - a - 1)) then m else 0)
      + 2 * (if a < b ∧ k ∣ (b - a) then m else 0)
      = (if a ≤ b then cc k (b + 1 - a) * m else 0) := by
  have nd1 : ¬ k ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
  have nd2 : ¬ k ∣ 2 := fun h => by have := Nat.le_of_dvd two_pos h; omega
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [if_neg (by omega), if_pos (le_of_lt hab), show b + 1 - a = (b - a) + 1 by omega]
    have hd : 1 ≤ b - a := by omega
    generalize b - a = d at *
    simp only [hab, true_and]
    unfold cc ee
    rw [if_pos (show 2 ≤ d + 1 by omega), show d + 1 - 1 = d by omega]
    rcases (show d = 1 ∨ 2 ≤ d by omega) with h | h
    · subst h
      rw [if_neg (show ¬ (3 ≤ 1 + 1) by omega)]
      have h0 : k ∣ 1 - 1 := by simp
      simp only [show (1 : ℕ) + 1 = 2 by rfl, nd1, nd2, h0, if_true, if_false, or_true]
      ring
    · rw [if_pos (show 3 ≤ d + 1 by omega), show d + 1 - 2 = d - 1 by omega]
      have disj : ¬ (k ∣ d + 1 ∧ k ∣ d - 1) := by
        rintro ⟨h1, h2⟩
        have := Nat.dvd_sub h1 h2
        rw [show d + 1 - (d - 1) = 2 by omega] at this
        exact nd2 this
      by_cases h1 : k ∣ d + 1
      · by_cases h2 : k ∣ d - 1
        · exact absurd ⟨h1, h2⟩ disj
        · by_cases h3 : k ∣ d <;>
            simp only [h1, h2, h3, if_true, if_false, or_true, true_or, or_false, false_or] <;> ring
      · by_cases h2 : k ∣ d - 1 <;> by_cases h3 : k ∣ d <;>
          simp only [h1, h2, h3, if_true, if_false, or_true, true_or, or_false, false_or] <;> ring
  · subst hab
    rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos le_rfl,
      show a + 1 - a = 1 by omega]
    unfold cc ee
    rw [if_neg nd1, if_neg (by omega), if_neg (by omega)]
    ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring

theorem HGY_eq_Hphi (p N : ℕ) (hp : 5 ≤ p) (x : ℕ → ℝ) : HGY (N + 2) p x = Hphi (N + 2) p x := by
  rw [Hphi_expand]
  unfold HGY
  rw [Nat.add_sub_cancel]
  have hdiag : ∑ a ∈ range N, Xof x a =
      ∑ a ∈ range N, ∑ b ∈ range N, (if a = b then mn (Xof x) a b else 0) := by
    apply sum_congr rfl; intro a ha
    rw [sum_ite_eq, if_pos ha, mn_self]
  rw [hdiag, mul_sum]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  exact coeff_point (by omega) a b (mn (Xof x) a b)

/-- The conjecture of Giménez Umbert and Yeats (arXiv:2403.17051, Section 5.1), for `p ≥ 5`:
the zeros of `H^{φ^p}` are exactly the regions of the non-crossing `(p−2)`-chord diagrams. -/
theorem gimenezUmbert_yeats_conjecture (p n : ℕ) (hp : 5 ≤ p) (hn : 2 ≤ n)
    (hdiv : (p - 2) ∣ (n - 2)) (x : ℕ → ℝ) :
    HGY n p x = 0 ↔ ∃ D, IsDiagram (n - 2) (p - 2) D ∧ InRegion (Xof x) D := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  rw [HGY_eq_Hphi p N hp x]
  exact conjecture_7_3_zero_set p (N + 2) (by omega) hn hdiv x

end PhiP

#print axioms PhiP.conjecture_7_3_zero_set
#print axioms PhiP.conjecture_7_3_regions_disjoint
#print axioms PhiP.conjecture_7_3_region_nonempty
#print axioms PhiP.HGY_eq_Hphi
#print axioms PhiP.gimenezUmbert_yeats_conjecture
