import Mathlib

/-!
# Non-extendable crucial permutations have maximal length
(Avgustinovich–Kitaev–Taranenko, arXiv:2206.12499, Problem 6)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed: the theorem of
Damásdi et al. on saturated permutations is proved here too (`exists_insertion`).

A permutation is represented by its diagram: a finite set of points of the plane, no two on a common
vertical or horizontal line, considered up to the order of the coordinates. Inserting a new element at any
position and with any relative value is adding a point; every insertion is realised, because the real line is
dense and has no end points.
-/

open Finset

namespace Crucial

abbrev Pt := ℝ × ℝ

/-- no two points on a common vertical or horizontal line -/
def GP (S : Finset Pt) : Prop := ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

/-- the points of `T`, read from left to right, have increasing `h` -/
def Mono (h : Pt → ℝ) (T : Finset Pt) : Prop := ∀ p ∈ T, ∀ q ∈ T, p.1 < q.1 → h p < h q

/-- `S` contains the increasing pattern `12…k` -/
def HasInc (k : ℕ) (S : Finset Pt) : Prop := ∃ T ⊆ S, #T = k ∧ Mono (fun p => p.2) T
/-- `S` contains the decreasing pattern `ℓ…21` -/
def HasDec (l : ℕ) (S : Finset Pt) : Prop := ∃ T ⊆ S, #T = l ∧ Mono (fun p => -p.2) T

def Avoids (k l : ℕ) (S : Finset Pt) : Prop := ¬ HasInc k S ∧ ¬ HasDec l S

inductive Side | right | left | top | bottom

/-- the point `w` extends `S` on the given side -/
def Side.ext : Side → Finset Pt → Pt → Prop
  | .right, S, w => ∀ p ∈ S, p.1 < w.1
  | .left, S, w => ∀ p ∈ S, w.1 < p.1
  | .top, S, w => ∀ p ∈ S, p.2 < w.2
  | .bottom, S, w => ∀ p ∈ S, w.2 < p.2

/-- `S` avoids both patterns, and every extension on each side in `𝒯` contains one of them.
Crucial, bicrucial, top-right-crucial, tricrucial and quadrocrucial are
`𝒯 = {right}`, `{right, left}`, `{right, top}`, `{right, left, top}` and all four sides. -/
def IsType (𝒯 : Set Side) (k l : ℕ) (S : Finset Pt) : Prop :=
  Avoids k l S ∧ ∀ X ∈ 𝒯, ∀ w ∉ S, GP (insert w S) → X.ext S w → ¬ Avoids k l (insert w S)

/-- no insertion of a new element gives a permutation of the same type -/
def NonExtendable (𝒯 : Set Side) (k l : ℕ) (S : Finset Pt) : Prop :=
  ∀ w ∉ S, GP (insert w S) → ¬ IsType 𝒯 k l (insert w S)

lemma GP.mono {S T : Finset Pt} (h : GP T) (hS : S ⊆ T) : GP S := fun p hp q hq => h p (hS hp) q (hS hq)
lemma Avoids.mono {k l : ℕ} {S T : Finset Pt} (h : Avoids k l T) (hS : S ⊆ T) : Avoids k l S :=
  ⟨fun ⟨U, a, b⟩ => h.1 ⟨U, a.trans hS, b⟩, fun ⟨U, a, b⟩ => h.2 ⟨U, a.trans hS, b⟩⟩
lemma Side.ext_mono (X : Side) {S T : Finset Pt} {w : Pt} (h : X.ext T w) (hS : S ⊆ T) : X.ext S w := by
  cases X <;> exact fun p hp => h p (hS hp)

/-- **Lemma 1.** Crucial properties survive insertions that avoid the two patterns. -/
theorem lemma_1 {𝒯 : Set Side} {k l : ℕ} {S : Finset Pt} (h : IsType 𝒯 k l S) (z : Pt)
    (ha : Avoids k l (insert z S)) : IsType 𝒯 k l (insert z S) := by
  refine ⟨ha, fun X hX w hw hg hext hav => ?_⟩
  have hsub : insert w S ⊆ insert w (insert z S) := insert_subset_insert _ (subset_insert _ _)
  exact h.2 X hX w (fun h' => hw (mem_insert_of_mem h')) (hg.mono hsub) (X.ext_mono hext (subset_insert _ _)) (hav.mono hsub)

/-- **Corollary.** Non-extendable means saturated: every insertion creates one of the two patterns. -/
theorem nonExtendable_iff {𝒯 : Set Side} {k l : ℕ} {S : Finset Pt} (h : IsType 𝒯 k l S) :
    NonExtendable 𝒯 k l S ↔ ∀ w ∉ S, GP (insert w S) → ¬ Avoids k l (insert w S) :=
  ⟨fun H w hw hg ha => H w hw hg (lemma_1 h w ha), fun H w hw hg ht => H w hw hg ht.1⟩

/-! ### Labels -/

open Classical in
/-- length of a longest `h`-monotone subset ending at `p` -/
noncomputable def lab (h : Pt → ℝ) (S : Finset Pt) (p : Pt) : ℕ :=
  (S.powerset.filter fun T => Mono h T ∧ p ∈ T ∧ ∀ q ∈ T, q.1 ≤ p.1).sup card

lemma lab_ge {h : Pt → ℝ} {S T : Finset Pt} {p : Pt} (h1 : T ⊆ S) (h2 : Mono h T) (h3 : p ∈ T) (h4 : ∀ q ∈ T, q.1 ≤ p.1) :
    #T ≤ lab h S p := by
  classical
  exact le_sup (f := card) (by simp only [mem_filter, mem_powerset]; exact ⟨h1, h2, h3, h4⟩)

lemma lab_spec {h : Pt → ℝ} {S : Finset Pt} {p : Pt} (hp : p ∈ S) :
    ∃ T ⊆ S, Mono h T ∧ p ∈ T ∧ (∀ q ∈ T, q.1 ≤ p.1) ∧ #T = lab h S p := by
  classical
  have hne : (S.powerset.filter fun T => Mono h T ∧ p ∈ T ∧ ∀ q ∈ T, q.1 ≤ p.1).Nonempty :=
    ⟨{p}, by
      simp only [mem_filter, mem_powerset, singleton_subset_iff, mem_singleton]
      refine ⟨hp, ?_, trivial, ?_⟩
      · intro a ha b hb hab; simp only [mem_singleton] at ha hb; subst ha; subst hb; exact absurd hab (lt_irrefl _)
      · rintro q rfl; exact le_rfl⟩
  obtain ⟨T, hT, e⟩ := exists_mem_eq_sup _ hne card
  simp only [mem_filter, mem_powerset] at hT
  exact ⟨T, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, by unfold lab; rw [e]⟩

lemma lab_pos {h : Pt → ℝ} {S : Finset Pt} {p : Pt} (hp : p ∈ S) : 1 ≤ lab h S p := by
  obtain ⟨T, _, _, h3, _, h5⟩ := lab_spec (h := h) hp
  rw [← h5]; exact card_pos.mpr ⟨p, h3⟩

lemma lab_lt {h : Pt → ℝ} {S : Finset Pt} (hg : GP S) {p q : Pt} (hp : p ∈ S) (hq : q ∈ S) (h1 : p.1 < q.1) (h2 : h p < h q) :
    lab h S p < lab h S q := by
  classical
  obtain ⟨T, a1, a2, a3, a4, a5⟩ := lab_spec (h := h) hp
  have hqT : q ∉ T := fun h' => absurd (a4 q h') (not_le.mpr h1)
  have hTp : ∀ a ∈ T, h a ≤ h p := by
    intro a ha
    rcases (a4 a ha).lt_or_eq with h' | h'
    · exact (a2 a ha p a3 h').le
    · by_cases e : a = p
      · rw [e]
      · exact absurd h' (hg a (a1 ha) p hp e).1
  have := lab_ge (h := h) (S := S) (T := insert q T) (p := q) (insert_subset hq a1) (by
    intro a ha b hb hab
    rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
    · rw [ha', hb'] at hab; exact absurd hab (lt_irrefl _)
    · rw [ha'] at hab; exact absurd (hab.trans_le (a4 b hb')) (not_lt.mpr h1.le)
    · rw [hb']; exact (hTp a ha').trans_lt h2
    · exact a2 a ha' b hb' hab) (mem_insert_self _ _) (by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact le_rfl
    · exact ((a4 a ha).trans_lt h1).le)
  rw [card_insert_of_notMem hqT, a5] at this; omega

lemma lab_le {h : Pt → ℝ} {S : Finset Pt} {k : ℕ} (hk : 1 ≤ k) (ha : ¬ ∃ T ⊆ S, #T = k ∧ Mono h T) {p : Pt} (hp : p ∈ S) :
    lab h S p ≤ k-1 := by
  by_contra h'
  obtain ⟨T, a1, a2, _, _, a5⟩ := lab_spec (h := h) hp
  obtain ⟨U, hU, hc⟩ := exists_subset_card_eq (show k ≤ #T by omega)
  exact ha ⟨U, hU.trans a1, hc, fun a ha b hb => a2 a (hU ha) b (hU hb)⟩

/-- the pair of labels -/
noncomputable def labs (S : Finset Pt) (p : Pt) : ℕ × ℕ := (lab (fun p => p.2) S p, lab (fun p => -p.2) S p)

lemma left_label {S : Finset Pt} (hg : GP S) {p q : Pt} (hp : p ∈ S) (hq : q ∈ S) (h : p.1 < q.1) :
    (p.2 < q.2 ∧ (labs S p).1 < (labs S q).1) ∨ (q.2 < p.2 ∧ (labs S p).2 < (labs S q).2) := by
  have hne : p ≠ q := fun e => by rw [e] at h; exact lt_irrefl _ h
  rcases lt_or_gt_of_ne (hg p hp q hq hne).2 with h' | h'
  · exact Or.inl ⟨h', lab_lt hg hp hq h h'⟩
  · exact Or.inr ⟨h', lab_lt hg hp hq h (neg_lt_neg h')⟩

lemma labs_inj {S : Finset Pt} (hg : GP S) : Set.InjOn (labs S) S := by
  intro p hp q hq e
  by_contra hne
  rcases lt_or_gt_of_ne (hg p hp q hq hne).1 with h | h
  · rcases left_label hg hp hq h with h' | h' <;> rw [e] at h' <;> omega
  · rcases left_label hg hq hp h with h' | h' <;> rw [e] at h' <;> omega

lemma labs_mem {S : Finset Pt} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (ha : Avoids k l S) {p : Pt} (hp : p ∈ S) :
    labs S p ∈ Icc 1 (k-1) ×ˢ Icc 1 (l-1) := by
  simp only [labs, mem_product, mem_Icc]
  exact ⟨⟨lab_pos hp, lab_le hk ha.1 hp⟩, ⟨lab_pos hp, lab_le hl ha.2 hp⟩⟩

/-- Erdős–Szekeres -/
theorem erdos_szekeres {S : Finset Pt} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hg : GP S) (ha : Avoids k l S) :
    #S ≤ (k-1)*(l-1) := by
  have := card_le_card_of_injOn (labs S) (fun p hp => labs_mem hk hl ha hp) (labs_inj hg)
  simpa using this

lemma separate (A B F : Finset ℝ) (h : ∀ a ∈ A, ∀ b ∈ B, a < b) : ∃ x ∉ F, (∀ a ∈ A, a < x) ∧ ∀ b ∈ B, x < b := by
  obtain ⟨u, hu1, hu2⟩ : ∃ u, (∀ a ∈ A, a ≤ u) ∧ ∀ b ∈ B, u < b := by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · obtain ⟨m, hm⟩ := B.bddBelow
      exact ⟨m-1, by simp, fun b hb => by have := hm (mem_coe.mpr hb); linarith⟩
    · exact ⟨A.max' hA, fun a ha => A.le_max' a ha, fun b hb => h _ (A.max'_mem hA) b hb⟩
  obtain ⟨v, hv1, hv2⟩ : ∃ v, u < v ∧ ∀ b ∈ B, v ≤ b := by
    rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨u+1, by linarith, by simp⟩
    · exact ⟨B.min' hB, hu2 _ (B.min'_mem hB), fun b hb => B.min'_le b hb⟩
  obtain ⟨x, hx, hF⟩ := (Set.Ioo_infinite hv1).exists_notMem_finset F
  exact ⟨x, hF, fun a ha => (hu1 a ha).trans_lt hx.1, fun b hb => hx.2.trans_le (hv2 b hb)⟩

/-- a monotone subset of `insert w S` is bounded by the labels, if `w` can be given label `i` consistently -/
lemma mono_card {h : Pt → ℝ} {S T : Finset Pt} {w : Pt} {k i : ℕ} (hg : GP (insert w S)) (hw : w ∉ S)
    (hi : i ∈ Icc 1 (k-1)) (hS : ∀ p ∈ S, lab h S p ∈ Icc 1 (k-1))
    (h1 : ∀ p ∈ S, p.1 < w.1 → h p < h w → lab h S p < i) (h2 : ∀ p ∈ S, w.1 < p.1 → h w < h p → i < lab h S p)
    (hT : T ⊆ insert w S) (hm : Mono h T) : #T ≤ k-1 := by
  classical
  have hgS := hg.mono (subset_insert w S)
  have key : ∀ p ∈ T, ∀ q ∈ T, p.1 < q.1 → (if p = w then i else lab h S p) < (if q = w then i else lab h S q) := by
    intro p hp q hq hpq
    have hlt := hm p hp q hq hpq
    have hne : p ≠ q := fun e => by rw [e] at hpq; exact lt_irrefl _ hpq
    by_cases e1 : p = w <;> by_cases e2 : q = w
    · exact absurd (e1.trans e2.symm) hne
    · rw [if_pos e1, if_neg e2]; subst e1
      exact h2 q (mem_of_mem_insert_of_ne (hT hq) e2) hpq hlt
    · rw [if_neg e1, if_pos e2]; subst e2
      exact h1 p (mem_of_mem_insert_of_ne (hT hp) e1) hpq hlt
    · rw [if_neg e1, if_neg e2]
      exact lab_lt hgS (mem_of_mem_insert_of_ne (hT hp) e1) (mem_of_mem_insert_of_ne (hT hq) e2) hpq hlt
  have := card_le_card_of_injOn (s := T) (t := Icc 1 (k-1)) (fun p => if p = w then i else lab h S p) (by
    intro p hp
    by_cases e : p = w
    · simp only [if_pos e]; exact hi
    · simp only [if_neg e]; exact hS p (mem_of_mem_insert_of_ne (hT hp) e)) (by
    intro p hp q hq e
    by_contra hne
    rcases lt_or_gt_of_ne (hg p (hT hp) q (hT hq) hne).1 with h' | h'
    · have := key p hp q hq h'; simp only at e; omega
    · have := key q hq p hp h'; simp only at e; omega)
  simpa using this

/-- **Damásdi–Keszegh–Malec–Tompkins–Wang–Zamora (2021), Theorem 5**, proved here by labels: a permutation that
avoids both patterns and is shorter than `(k-1)(l-1)` has an insertion that still avoids them. -/
theorem exists_insertion {S : Finset Pt} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hg : GP S) (ha : Avoids k l S)
    (hc : #S < (k-1)*(l-1)) : ∃ w ∉ S, GP (insert w S) ∧ Avoids k l (insert w S) := by
  classical
  -- a missing label
  obtain ⟨⟨i, j⟩, hij, hmiss⟩ : ∃ c ∈ Icc 1 (k-1) ×ˢ Icc 1 (l-1), c ∉ S.image (labs S) := by
    by_contra h'
    push Not at h'
    have := card_le_card (show Icc 1 (k-1) ×ˢ Icc 1 (l-1) ⊆ S.image (labs S) from h')
    have h2 := this.trans card_image_le
    simp at h2; omega
  have hmiss' : ∀ p ∈ S, ¬ ((labs S p).1 = i ∧ (labs S p).2 = j) := fun p hp h' =>
    hmiss (mem_image.mpr ⟨p, hp, Prod.ext h'.1 h'.2⟩)
  rw [mem_product] at hij
  -- the horizontal position
  obtain ⟨x, hxF, hxL, hxR⟩ := separate ((S.filter fun p => (labs S p).1 ≤ i ∧ (labs S p).2 ≤ j).image Prod.fst)
    ((S.filter fun p => i ≤ (labs S p).1 ∧ j ≤ (labs S p).2).image Prod.fst) (S.image Prod.fst) (by
      intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
      rw [mem_filter] at hp hq
      by_contra hlt
      have hne : p ≠ q := fun e => hmiss' p hp.1 (by rw [← e] at hq; omega)
      have hlt' : q.1 < p.1 := lt_of_le_of_ne (not_lt.mp hlt) (hg p hp.1 q hq.1 hne).1.symm
      rcases left_label hg hq.1 hp.1 hlt' with h | h <;> omega)
  -- the vertical position
  obtain ⟨y, hyF, hyB, hyA⟩ := separate ((S.filter fun p => (labs S p).1 ≤ i ∧ j ≤ (labs S p).2).image Prod.snd)
    ((S.filter fun p => i ≤ (labs S p).1 ∧ (labs S p).2 ≤ j).image Prod.snd) (S.image Prod.snd) (by
      intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
      rw [mem_filter] at hp hq
      by_contra hlt
      have hne : p ≠ q := fun e => hmiss' p hp.1 (by rw [← e] at hq; omega)
      have hlt' : q.2 < p.2 := lt_of_le_of_ne (not_lt.mp hlt) (hg p hp.1 q hq.1 hne).2.symm
      rcases lt_or_gt_of_ne (hg p hp.1 q hq.1 hne).1 with h1 | h1
      · rcases left_label hg hp.1 hq.1 h1 with h | h
        · exact absurd h.1 (not_lt.mpr hlt'.le)
        · omega
      · rcases left_label hg hq.1 hp.1 h1 with h | h
        · omega
        · exact absurd h.1 (not_lt.mpr hlt'.le))
  have hxL' : ∀ p ∈ S, (labs S p).1 ≤ i → (labs S p).2 ≤ j → p.1 < x := fun p hp a b =>
    hxL _ (mem_image_of_mem _ (mem_filter.mpr ⟨hp, a, b⟩))
  have hxR' : ∀ p ∈ S, i ≤ (labs S p).1 → j ≤ (labs S p).2 → x < p.1 := fun p hp a b =>
    hxR _ (mem_image_of_mem _ (mem_filter.mpr ⟨hp, a, b⟩))
  have hyB' : ∀ p ∈ S, (labs S p).1 ≤ i → j ≤ (labs S p).2 → p.2 < y := fun p hp a b =>
    hyB _ (mem_image_of_mem _ (mem_filter.mpr ⟨hp, a, b⟩))
  have hyA' : ∀ p ∈ S, i ≤ (labs S p).1 → (labs S p).2 ≤ j → y < p.2 := fun p hp a b =>
    hyA _ (mem_image_of_mem _ (mem_filter.mpr ⟨hp, a, b⟩))
  have hwS : ((x, y) : Pt) ∉ S := fun h => hxF (mem_image_of_mem Prod.fst h)
  have hgw : GP (insert ((x, y) : Pt) S) := by
    intro p hp q hq hne
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact absurd rfl hne
    · exact ⟨fun e => hxF (mem_image.mpr ⟨q, hq, e.symm⟩), fun e => hyF (mem_image.mpr ⟨q, hq, e.symm⟩)⟩
    · exact ⟨fun e => hxF (mem_image.mpr ⟨p, hp, e⟩), fun e => hyF (mem_image.mpr ⟨p, hp, e⟩)⟩
    · exact hg p hp q hq hne
  have hm := fun p (hp : p ∈ S) => mem_product.mp (labs_mem hk hl ha hp)
  refine ⟨(x, y), hwS, hgw, ?_, ?_⟩
  · rintro ⟨T, hT, hcT, hmT⟩
    have := mono_card (k := k) (i := i) hgw hwS hij.1 (fun p hp => (hm p hp).1) (fun p hp h1 h2 => by
      by_contra hn
      have hn : i ≤ (labs S p).1 := not_lt.mp hn
      rcases le_total (labs S p).2 j with h | h
      · exact absurd (hyA' p hp hn h) (not_lt.mpr h2.le)
      · exact absurd (hxR' p hp hn h) (not_lt.mpr h1.le)) (fun p hp h1 h2 => by
      by_contra hn
      have hn : (labs S p).1 ≤ i := not_lt.mp hn
      rcases le_total (labs S p).2 j with h | h
      · exact absurd (hxL' p hp hn h) (not_lt.mpr h1.le)
      · exact absurd (hyB' p hp hn h) (not_lt.mpr h2.le)) hT hmT
    omega
  · rintro ⟨T, hT, hcT, hmT⟩
    have := mono_card (k := l) (i := j) hgw hwS hij.2 (fun p hp => (hm p hp).2) (fun p hp h1 h2 => by
      by_contra hn
      have hn : j ≤ (labs S p).2 := not_lt.mp hn
      have h2 : y < p.2 := neg_lt_neg_iff.mp h2
      rcases le_total (labs S p).1 i with h | h
      · exact absurd (hyB' p hp h hn) (not_lt.mpr h2.le)
      · exact absurd (hxR' p hp h hn) (not_lt.mpr h1.le)) (fun p hp h1 h2 => by
      by_contra hn
      have hn : (labs S p).2 ≤ j := not_lt.mp hn
      have h2 : p.2 < y := neg_lt_neg_iff.mp h2
      rcases le_total (labs S p).1 i with h | h
      · exact absurd (hxL' p hp h hn) (not_lt.mpr h1.le)
      · exact absurd (hyA' p hp h hn) (not_lt.mpr h2.le)) hT hmT
    omega

/-- **Answer to Problem 6.** For every `k, l ≥ 2` and every one of the types, a permutation of that type is
non-extendable exactly when it has the maximal length `(k-1)(l-1)`. -/
theorem problem_6 (𝒯 : Set Side) {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) {S : Finset Pt} (hg : GP S) (h : IsType 𝒯 k l S) :
    NonExtendable 𝒯 k l S ↔ #S = (k-1)*(l-1) := by
  rw [nonExtendable_iff h]
  have hES := erdos_szekeres (by omega) (by omega) hg h.1
  constructor
  · intro H
    by_contra hne
    obtain ⟨w, h1, h2, h3⟩ := exists_insertion (by omega) (by omega) hg h.1 (lt_of_le_of_ne hES hne)
    exact H w h1 h2 h3
  · intro hc w hw hgw ha
    have := erdos_szekeres (by omega) (by omega) hgw ha
    rw [card_insert_of_notMem hw] at this; omega

end Crucial

#print axioms Crucial.lemma_1
#print axioms Crucial.exists_insertion
#print axioms Crucial.problem_6
