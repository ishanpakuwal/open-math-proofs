import Mathlib
set_option linter.unusedSimpArgs false

open Finset

namespace EVC

variable {p K : ℕ}

/-- Rows of a max-linear model: support `S j` (nonempty) and offsets `y j k`. -/
structure Rows (p K : ℕ) where
  S : Fin p → Finset (Fin K)
  hS : ∀ j, (S j).Nonempty
  y : Fin p → Fin K → ℝ

namespace Rows

variable (R : Rows p K)

noncomputable def f (j : Fin p) (t : Fin K → ℝ) : ℝ :=
  (R.S j).sup' (R.hS j) (fun k => t k + R.y j k)

/-- Two rows are equivalent when they have the same support and differ by a constant. -/
def E (i j : Fin p) : Prop :=
  R.S i = R.S j ∧ ∀ k ∈ R.S i, ∀ m ∈ R.S i, R.y i k - R.y j k = R.y i m - R.y j m

lemma E_refl (i : Fin p) : R.E i i := ⟨rfl, fun _ _ _ _ => by ring⟩

lemma E_symm {i j : Fin p} (h : R.E i j) : R.E j i := by
  refine ⟨h.1.symm, fun k hk m hm => ?_⟩
  rw [← h.1] at hk hm
  have := h.2 k hk m hm
  linarith

lemma E_trans {i j l : Fin p} (h1 : R.E i j) (h2 : R.E j l) : R.E i l := by
  refine ⟨h1.1.trans h2.1, fun k hk m hm => ?_⟩
  have a := h1.2 k hk m hm
  have b := h2.2 k (h1.1 ▸ hk) m (h1.1 ▸ hm)
  linarith

lemma le_f {j : Fin p} {k : Fin K} (hk : k ∈ R.S j) (t : Fin K → ℝ) :
    t k + R.y j k ≤ R.f j t :=
  Finset.le_sup' (fun k => t k + R.y j k) hk

lemma f_le {j : Fin p} {t : Fin K → ℝ} {c : ℝ} (h : ∀ k ∈ R.S j, t k + R.y j k ≤ c) :
    R.f j t ≤ c :=
  Finset.sup'_le _ _ h

lemma exists_eq_f (j : Fin p) (t : Fin K → ℝ) : ∃ k ∈ R.S j, R.f j t = t k + R.y j k :=
  Finset.exists_mem_eq_sup' (R.hS j) _

/-- Equivalent rows give the same function up to an additive constant. -/
lemma f_shift {i j : Fin p} (h : R.E i j) : ∃ δ : ℝ, ∀ t, R.f i t = R.f j t + δ := by
  obtain ⟨k0, hk0⟩ := R.hS i
  refine ⟨R.y i k0 - R.y j k0, fun t => ?_⟩
  have hy : ∀ k ∈ R.S i, R.y i k = R.y j k + (R.y i k0 - R.y j k0) := by
    intro k hk; have := h.2 k hk k0 hk0; linarith
  apply le_antisymm
  · apply R.f_le; intro k hk
    have := R.le_f (h.1 ▸ hk) t
    rw [hy k hk]; linarith
  · obtain ⟨k, hk, hkeq⟩ := R.exists_eq_f j t
    have hk' : k ∈ R.S i := h.1 ▸ hk
    have := R.le_f hk' t
    rw [hkeq]; rw [hy k hk'] at this; linarith

/-- Mixed second difference in coordinates `k`, `l` with step `ε`. -/
noncomputable def D (g : (Fin K → ℝ) → ℝ) (k l : Fin K) (ε : ℝ) (t : Fin K → ℝ) : ℝ :=
  g (t + Pi.single k ε + Pi.single l ε) - g (t + Pi.single k ε) - g (t + Pi.single l ε) + g t

lemma D_shift {g h : (Fin K → ℝ) → ℝ} {δ : ℝ} (hgh : ∀ t, g t = h t + δ) (k l ε t) :
    D g k l ε t = D h k l ε t := by
  simp only [D, hgh]; ring

lemma D_const {g : (Fin K → ℝ) → ℝ} {c : ℝ} (hg : ∀ t, g t = c) (k l ε t) : D g k l ε t = 0 := by
  simp only [D, hg]; ring

lemma D_sum (a : Fin p → ℝ) (k l ε t) :
    D (fun t => ∑ j, a j * R.f j t) k l ε t = ∑ j, a j * D (R.f j) k l ε t := by
  simp only [D, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Shifting a coordinate outside the support does nothing. -/
lemma f_single_of_not_mem {j : Fin p} {l : Fin K} (hl : l ∉ R.S j) (ε : ℝ) (x : Fin K → ℝ) :
    R.f j (x + Pi.single l ε) = R.f j x := by
  unfold f
  apply Finset.sup'_congr _ rfl
  intro m hm
  have : m ≠ l := fun h => hl (h ▸ hm)
  simp [Pi.single_apply, this]

/-- Raising coordinate `l` by `ε` does nothing if another term dominates by `ε`. -/
lemma f_single_of_dom {j : Fin p} {l m : Fin K} (hm : m ∈ R.S j) (hml : m ≠ l) {ε : ℝ}
    (hε : 0 ≤ ε) (x : Fin K → ℝ) (hdom : x l + R.y j l + ε ≤ x m + R.y j m) :
    R.f j (x + Pi.single l ε) = R.f j x := by
  apply le_antisymm
  · apply R.f_le; intro n hn
    by_cases hnl : n = l
    · subst hnl
      have := R.le_f hm x
      simp only [Pi.add_apply, Pi.single_eq_same]; linarith
    · have := R.le_f hn x
      simp [Pi.single_apply, hnl]; linarith
  · apply R.f_le; intro n hn
    have h1 := R.le_f hn (x + Pi.single l ε)
    have h2 := R.le_f hm (x + Pi.single l ε)
    by_cases hnl : n = l
    · subst hnl
      simp [Pi.single_apply, hml] at h2; linarith
    · simp [Pi.single_apply, hnl] at h1; linarith

lemma D_eq_zero_of_not_mem_l {j : Fin p} {k l : Fin K} (hl : l ∉ R.S j) (ε t) :
    D (R.f j) k l ε t = 0 := by
  simp only [D, R.f_single_of_not_mem hl]; ring

lemma D_eq_zero_of_not_mem_k {j : Fin p} {k l : Fin K} (hk : k ∉ R.S j) (ε t) :
    D (R.f j) k l ε t = 0 := by
  have e : t + Pi.single k ε + Pi.single l ε = (t + Pi.single l ε) + Pi.single k ε := by
    abel
  simp only [D, e, R.f_single_of_not_mem hk]; ring

/-- If some term other than `l` dominates the `l` term by `ε`, the mixed difference is zero. -/
lemma D_eq_zero_of_dom_l {j : Fin p} {k l m : Fin K} (hkl : k ≠ l) (hm : m ∈ R.S j)
    (hml : m ≠ l) {ε : ℝ} (hε : 0 ≤ ε) (t : Fin K → ℝ)
    (hdom : t l + R.y j l + ε ≤ t m + R.y j m) : D (R.f j) k l ε t = 0 := by
  have h1 : R.f j (t + Pi.single l ε) = R.f j t := R.f_single_of_dom hm hml hε t hdom
  have h2 : R.f j (t + Pi.single k ε + Pi.single l ε) = R.f j (t + Pi.single k ε) := by
    apply R.f_single_of_dom hm hml hε
    by_cases hmk : m = k
    · subst hmk; simp [Pi.single_apply, hkl.symm]; linarith
    · simp [Pi.single_apply, hmk, hkl.symm]; linarith
  simp only [D, h1, h2]; ring

lemma D_comm (g : (Fin K → ℝ) → ℝ) (k l ε t) : D g k l ε t = D g l k ε t := by
  have e : t + Pi.single k ε + Pi.single l ε = t + Pi.single l ε + Pi.single k ε := by abel
  simp only [D, e]; ring

/-- The corner computation. -/
lemma D_corner {j : Fin p} {k l : Fin K} (hkl : k ≠ l) (hk : k ∈ R.S j) (hl : l ∈ R.S j)
    {ε : ℝ} (hε : 0 ≤ ε) (t : Fin K → ℝ) (hwall : t k + R.y j k = t l + R.y j l)
    (hrest : ∀ m ∈ R.S j, m ≠ k → m ≠ l → t m + R.y j m + ε ≤ t k + R.y j k) :
    D (R.f j) k l ε t = -ε := by
  have v0 : R.f j t = t k + R.y j k := by
    apply le_antisymm _ (R.le_f hk t)
    apply R.f_le; intro m hm
    by_cases h1 : m = k; · rw [h1]
    by_cases h2 : m = l; · rw [h2]; linarith
    linarith [hrest m hm h1 h2]
  have vk : R.f j (t + Pi.single k ε) = t k + R.y j k + ε := by
    apply le_antisymm
    · apply R.f_le; intro m hm
      by_cases h1 : m = k
      · subst h1; simp; linarith
      by_cases h2 : m = l
      · subst h2; simp [Pi.single_apply, h1]; linarith
      simp [Pi.single_apply, h1]; linarith [hrest m hm h1 h2]
    · have := R.le_f hk (t + Pi.single k ε); simp at this; linarith
  have vl : R.f j (t + Pi.single l ε) = t k + R.y j k + ε := by
    apply le_antisymm
    · apply R.f_le; intro m hm
      by_cases h2 : m = l
      · subst h2; simp; linarith
      by_cases h1 : m = k
      · subst h1; simp [Pi.single_apply, h2]; linarith
      simp [Pi.single_apply, h2]; linarith [hrest m hm h1 h2]
    · have := R.le_f hl (t + Pi.single l ε); simp at this; linarith
  have vkl : R.f j (t + Pi.single k ε + Pi.single l ε) = t k + R.y j k + ε := by
    apply le_antisymm
    · apply R.f_le; intro m hm
      by_cases h1 : m = k
      · subst h1; simp [Pi.single_apply, hkl]; linarith
      by_cases h2 : m = l
      · subst h2; simp [Pi.single_apply, h1]; linarith
      simp [Pi.single_apply, h1, h2]; linarith [hrest m hm h1 h2]
    · have := R.le_f hk (t + Pi.single k ε + Pi.single l ε)
      simp [Pi.single_apply, hkl] at this; linarith
  simp only [D, v0, vk, vl, vkl]; ring


open scoped Classical in
/-- Sum of the coefficients over the class of `j`. -/
noncomputable def A (a : Fin p → ℝ) (j : Fin p) : ℝ :=
  ∑ i ∈ univ.filter (fun i => R.E i j), a i

open scoped Classical in
lemma class_zero (a φ : Fin p → ℝ) (hφ : ∀ i j, R.E i j → φ i = φ j)
    (h : ∀ j, R.A a j = 0 ∨ φ j = 0) : ∑ i, a i * φ i = 0 := by
  set N : Fin p → ℝ := fun j => ((univ.filter (fun i => R.E i j)).card : ℝ) with hNdef
  have hNpos : ∀ j, 0 < N j := by
    intro j; simp only [hNdef]
    exact_mod_cast Finset.card_pos.2 ⟨j, by simp [R.E_refl]⟩
  have hNeq : ∀ i j, R.E i j → N i = N j := by
    intro i j hij; simp only [hNdef]
    congr 2; ext m; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => R.E_trans h hij, fun h => R.E_trans h (R.E_symm hij)⟩
  have hcount : ∀ i, (∑ j, if R.E i j then (1 : ℝ) else 0) = N i := by
    intro i; simp only [hNdef]
    rw [Finset.sum_boole]; congr 2; ext m; simp only [mem_filter, mem_univ, true_and]
    exact ⟨R.E_symm, R.E_symm⟩
  have h0 : ∑ j, R.A a j * φ j / N j = 0 := by
    apply Finset.sum_eq_zero; intro j _
    rcases h j with h | h <;> simp [h]
  have h1 : ∀ j, R.A a j * φ j / N j = ∑ i, if R.E i j then a i * φ i / N i else 0 := by
    intro j
    simp only [A, Finset.sum_mul, Finset.sum_div, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    split_ifs with hij
    · rw [hφ i j hij, hNeq i j hij]
    · simp
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm] at h0
  rw [← h0]
  apply Finset.sum_congr rfl; intro i _
  have : (∑ j, if R.E i j then a i * φ i / N i else 0)
      = a i * φ i / N i * ∑ j, if R.E i j then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [this, hcount i]; field_simp [(hNpos i).ne']

lemma exists_pos_le {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ δ > 0, ∀ i, δ ≤ g i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · refine ⟨univ.inf' univ_nonempty g, ?_, fun i => Finset.inf'_le _ (mem_univ i)⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := ι)) g
    rw [hi]; exact hg i

lemma f_singleton {i : Fin p} {k : Fin K} (h : R.S i = {k}) (t : Fin K → ℝ) :
    R.f i t = t k + R.y i k := by
  apply le_antisymm _ (R.le_f (by rw [h]; exact mem_singleton_self k) t)
  apply R.f_le; intro m hm; rw [h, mem_singleton] at hm; rw [hm]


open scoped Classical in
/-- Rows with at least two support points: every class sum vanishes. -/
theorem class_sum_zero_of_two (a : Fin p → ℝ) (c : ℝ) (hF : ∀ t, ∑ j, a j * R.f j t = c)
    (js : Fin p) (hjs : 1 < (R.S js).card) : R.A a js = 0 := by
  by_contra hA
  obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.1 hjs
  set d : Fin p → ℝ := fun j => R.y j k - R.y j l with hd
  set G := univ.filter (fun j => k ∈ R.S j ∧ l ∈ R.S j ∧ d j = d js ∧ R.A a j ≠ 0) with hG
  have hjsG : js ∈ G := by simp [hG, hk, hl, hA]
  obtain ⟨j1, hj1G, hj1min⟩ := Finset.exists_min_image G (fun j => (R.S j).card) ⟨js, hjsG⟩
  set G1 := G.filter (fun j => (R.S j).card = (R.S j1).card) with hG1
  have hj1G1 : j1 ∈ G1 := by simp [hG1, hj1G]
  set P : Fin p → ℝ := fun j => ∑ m ∈ (R.S j).erase k |>.erase l, (R.y j k - R.y j m) with hP
  obtain ⟨j0, hj0G1, hj0max⟩ := Finset.exists_max_image G1 P ⟨j1, hj1G1⟩
  have hj0G : j0 ∈ G := (mem_filter.1 hj0G1).1
  have hj0 := (mem_filter.1 hj0G).2
  obtain ⟨hk0, hl0, hd0, hA0⟩ := hj0
  -- separation
  have sep : ∀ j ∈ G, ¬ R.E j j0 → ∃ m ∈ R.S j, m ≠ k ∧ m ≠ l ∧
      (m ∉ R.S j0 ∨ R.y j k - R.y j m < R.y j0 k - R.y j0 m) := by
    intro j hjG hE
    by_contra hneg
    push Not at hneg
    obtain ⟨hkj, hlj, hdj, hAj⟩ := (mem_filter.1 hjG).2
    have sub : R.S j ⊆ R.S j0 := by
      intro m hm
      by_cases h1 : m = k; · rw [h1]; exact hk0
      by_cases h2 : m = l; · rw [h2]; exact hl0
      exact (hneg m hm h1 h2).1
    have hc : (R.S j0).card ≤ (R.S j).card := by
      have := hj1min j hjG
      have h' : (R.S j0).card = (R.S j1).card := (mem_filter.1 hj0G1).2
      omega
    have hSeq : R.S j = R.S j0 := Finset.eq_of_subset_of_card_le sub hc
    have hjG1 : j ∈ G1 := by
      simp only [hG1, mem_filter]
      exact ⟨hjG, by rw [hSeq]; exact (mem_filter.1 hj0G1).2⟩
    have hPle : P j ≤ P j0 := hj0max j hjG1
    have hterm : ∀ m ∈ (R.S j0).erase k |>.erase l,
        R.y j0 k - R.y j0 m ≤ R.y j k - R.y j m := by
      intro m hm
      simp only [mem_erase] at hm
      exact (hneg m (hSeq ▸ hm.2.2) hm.2.1 hm.1).2
    have hsum : ∑ m ∈ (R.S j0).erase k |>.erase l, (R.y j0 k - R.y j0 m)
        = ∑ m ∈ (R.S j0).erase k |>.erase l, (R.y j k - R.y j m) := by
      apply le_antisymm (Finset.sum_le_sum hterm)
      have : P j = ∑ m ∈ (R.S j0).erase k |>.erase l, (R.y j k - R.y j m) := by
        simp only [hP, hSeq]
      rw [← this]; exact hPle
    have heq := (Finset.sum_eq_sum_iff_of_le hterm).1 hsum
    apply hE
    refine ⟨hSeq, ?_⟩
    have key : ∀ x ∈ R.S j, R.y j x - R.y j0 x = R.y j k - R.y j0 k := by
      intro x hx
      by_cases h1 : x = k; · rw [h1]
      by_cases h2 : x = l
      · rw [h2]
        have e1 : d j = d js := hdj
        have e2 : d j0 = d js := hd0
        simp only [hd] at e1 e2; linarith
      have := heq x (by simp [h1, h2, ← hSeq, hx]); linarith
    intro x hx m hm; rw [key x hx, key m hm]
  -- gaps
  obtain ⟨δ1, hδ1, hδ1le⟩ := exists_pos_le
    (fun j : Fin p => if d j = d j0 then (1 : ℝ) else |d j - d j0|)
    (fun j => by split_ifs with h
                 exacts [one_pos, abs_pos.2 (sub_ne_zero.2 h)])
  obtain ⟨δ2, hδ2, hδ2le⟩ := exists_pos_le
    (fun jm : Fin p × Fin K =>
      if 0 < (R.y j0 k - R.y j0 jm.2) - (R.y jm.1 k - R.y jm.1 jm.2)
      then (R.y j0 k - R.y j0 jm.2) - (R.y jm.1 k - R.y jm.1 jm.2) else (1 : ℝ))
    (fun jm => by split_ifs with h
                  exacts [h, one_pos])
  set δ := min (min δ1 δ2) 1 with hδ
  have hδpos : 0 < δ := lt_min (lt_min hδ1 hδ2) one_pos
  have hδ1' : δ ≤ δ1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ2' : δ ≤ δ2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ1'' : δ ≤ 1 := min_le_right _ _
  set ε := δ / 4 with hε
  set η := δ / 2 with hη
  have hεpos : 0 < ε := by positivity
  set B : ℝ := 1 + 2 * ∑ j, ∑ m, |R.y j m| with hB
  have hyB : ∀ j m, |R.y j m| ≤ ∑ j, ∑ m, |R.y j m| := by
    intro j m
    calc |R.y j m| ≤ ∑ m, |R.y j m| :=
          Finset.single_le_sum (f := fun m => |R.y j m|) (fun _ _ => abs_nonneg _) (mem_univ m)
      _ ≤ ∑ j, ∑ m, |R.y j m| :=
          Finset.single_le_sum (f := fun j => ∑ m, |R.y j m|)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (mem_univ j)
  set t : Fin K → ℝ := fun m => if m = k then 0 else if m = l then R.y j0 k - R.y j0 l
    else if m ∈ R.S j0 then R.y j0 k - R.y j0 m - η else B with ht
  have htk : t k = 0 := by simp [ht]
  have htl : t l = R.y j0 k - R.y j0 l := by simp [ht, hkl.symm]
  have htin : ∀ m, m ≠ k → m ≠ l → m ∈ R.S j0 → t m = R.y j0 k - R.y j0 m - η := by
    intro m h1 h2 h3; simp [ht, h1, h2, h3]
  have htout : ∀ m, m ≠ k → m ≠ l → m ∉ R.S j0 → t m = B := by
    intro m h1 h2 h3; simp [ht, h1, h2, h3]
  -- the corner value for j0
  have hcorner : D (R.f j0) k l ε t = -ε := by
    apply R.D_corner hkl hk0 hl0 hεpos.le t
    · rw [htk, htl]; ring
    · intro m hm h1 h2; rw [htin m h1 h2 hm, htk]; linarith
  -- φ
  set φ : Fin p → ℝ := fun j => D (R.f j) k l ε t + (if R.E j j0 then ε else 0) with hφ
  have hφinv : ∀ i j, R.E i j → φ i = φ j := by
    intro i j hij
    obtain ⟨δ', hδ'⟩ := R.f_shift hij
    simp only [hφ]
    rw [D_shift hδ']
    congr 1
    by_cases h : R.E j j0
    · simp [h, R.E_trans hij h]
    · have : ¬ R.E i j0 := fun h' => h (R.E_trans (R.E_symm hij) h')
      simp [h, this]
  have hφz : ∀ j, R.A a j = 0 ∨ φ j = 0 := by
    intro j
    by_cases hE : R.E j j0
    · right
      obtain ⟨δ', hδ'⟩ := R.f_shift hE
      simp only [hφ, hE, ite_true]; rw [D_shift hδ', hcorner]; ring
    by_cases hAj : R.A a j = 0
    · left; exact hAj
    right
    simp only [hφ, hE, ite_false, add_zero]
    by_cases hkj : k ∈ R.S j
    swap; · exact R.D_eq_zero_of_not_mem_k hkj ε t
    by_cases hlj : l ∈ R.S j
    swap; · exact R.D_eq_zero_of_not_mem_l hlj ε t
    have hgap1 := hδ1le j
    by_cases hdd : d j = d j0
    · -- same wall: use separation
      have hjG : j ∈ G := by
        simp only [hG, mem_filter, mem_univ, true_and]
        exact ⟨hkj, hlj, hdd.trans hd0, hAj⟩
      obtain ⟨m, hm, hmk, hml, hor⟩ := sep j hjG hE
      apply R.D_eq_zero_of_dom_l hkl hm hml hεpos.le t
      have hdd' : R.y j k - R.y j l = R.y j0 k - R.y j0 l := hdd
      rw [htl]
      rcases hor with hout | hlt
      · rw [htout m hmk hml hout]
        have := hyB j k; have := hyB j m
        have := abs_le.1 (le_refl |R.y j k|); have := abs_le.1 (le_refl |R.y j m|)
        nlinarith [abs_nonneg (R.y j k), abs_nonneg (R.y j m), le_abs_self (R.y j k),
          neg_abs_le (R.y j m)]
      · by_cases hm0 : m ∈ R.S j0
        · rw [htin m hmk hml hm0]
          have h2 := hδ2le (j, m)
          have hposg : 0 < (R.y j0 k - R.y j0 m) - (R.y j k - R.y j m) := by linarith
          simp only [hposg, ite_true] at h2
          linarith
        · rw [htout m hmk hml hm0]
          nlinarith [abs_nonneg (R.y j k), abs_nonneg (R.y j m), le_abs_self (R.y j k),
            neg_abs_le (R.y j m), hyB j k, hyB j m]
    · simp only [hdd, ite_false] at hgap1
      rcases lt_or_gt_of_ne hdd with hlt | hgt
      · rw [D_comm]
        apply R.D_eq_zero_of_dom_l hkl.symm hlj hkl.symm hεpos.le t
        rw [htk, htl]
        rw [abs_of_neg (sub_neg.2 hlt)] at hgap1
        simp only [hd] at hlt hgap1
        linarith
      · apply R.D_eq_zero_of_dom_l hkl hkj hkl hεpos.le t
        rw [htk, htl]
        rw [abs_of_pos (sub_pos.2 hgt)] at hgap1
        simp only [hd] at hgt hgap1
        linarith
  have hsum0 := R.class_zero a φ hφinv hφz
  have hDF : ∑ j, a j * D (R.f j) k l ε t = 0 := by
    rw [← R.D_sum a k l ε t]; exact D_const hF k l ε t
  have : ∑ j, a j * φ j = ε * R.A a j0 := by
    simp only [hφ, mul_add, Finset.sum_add_distrib, hDF, zero_add, A, Finset.mul_sum,
      Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
  rw [hsum0] at this
  exact hA0 (by
    have := this.symm
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hεpos.ne'
    · exact h)


open scoped Classical in
/-- **Tropical lemma.** If `∑ a_j f_j` is constant on `ℝ^K`, then `a` sums to zero on
every class of equivalent rows. -/
theorem class_sum_zero (a : Fin p → ℝ) (c : ℝ) (hF : ∀ t, ∑ j, a j * R.f j t = c)
    (js : Fin p) : R.A a js = 0 := by
  by_cases hjs : 1 < (R.S js).card
  · exact R.class_sum_zero_of_two a c hF js hjs
  have hone : (R.S js).card = 1 := by
    have := Finset.card_pos.2 (R.hS js); omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hone
  set e : Fin K → ℝ := Pi.single k 1 with he
  set φ : Fin p → ℝ := fun i => (R.f i e - R.f i 0) - (if R.S i = {k} then 1 else 0) with hφ
  have hφinv : ∀ i j, R.E i j → φ i = φ j := by
    intro i j hij
    obtain ⟨δ', hδ'⟩ := R.f_shift hij
    simp only [hφ, hδ', hij.1]; ring
  have hφz : ∀ j, R.A a j = 0 ∨ φ j = 0 := by
    intro j
    by_cases h2 : 1 < (R.S j).card
    · left; exact R.class_sum_zero_of_two a c hF j h2
    right
    have h1 : (R.S j).card = 1 := by
      have := Finset.card_pos.2 (R.hS j); omega
    obtain ⟨k', hk'⟩ := Finset.card_eq_one.1 h1
    simp only [hφ, R.f_singleton hk', he]
    by_cases hkk : k' = k
    · subst hkk; simp [hk']
    · have : R.S j ≠ {k} := by
        rw [hk']; intro h; exact hkk (Finset.singleton_inj.1 h)
      simp [this, Pi.single_apply, hkk]
  have h0 := R.class_zero a φ hφinv hφz
  have hdiff : ∑ i, a i * (R.f i e - R.f i 0) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hF]; ring
  have : ∑ i, a i * φ i = - ∑ i ∈ univ.filter (fun i => R.S i = {k}), a i := by
    have hsplit : ∀ i, a i * φ i = a i * (R.f i e - R.f i 0)
        - (if R.S i = {k} then a i else 0) := by
      intro i; simp only [hφ]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_sub_distrib, hdiff,
      Finset.sum_filter]; ring
  rw [h0] at this
  have hcls : univ.filter (fun i => R.E i js) = univ.filter (fun i => R.S i = {k}) := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; rw [h.1, hk]
    · intro h
      refine ⟨h.trans hk.symm, fun x hx y hy => ?_⟩
      rw [h, mem_singleton] at hx hy; rw [hx, hy]
  simp only [A, hcls]; linarith

end Rows

/-! ## Max-linear models -/

/-- A max-linear model: rows with margins normalised so that `∑_{k ∈ S j} e^{y j k} = 1`
(unit Fréchet margins when the factors are exponentials of standard Gumbel variables). -/
structure MaxLinear (p K : ℕ) extends Rows p K where
  norm : ∀ j, ∑ k ∈ S j, Real.exp (y j k) = 1

lemma MaxLinear.f_eq_of_E (M : MaxLinear p K) {i j : Fin p} (h : M.E i j) :
    M.f i = M.f j := by
  obtain ⟨k0, hk0⟩ := M.hS i
  set δ := M.y i k0 - M.y j k0
  have hy : ∀ k ∈ M.S i, M.y i k = M.y j k + δ := by
    intro k hk; have := h.2 k hk k0 hk0; simp only [δ]; linarith
  have hδ : δ = 0 := by
    have h1 := M.norm i
    have h2 := M.norm j
    rw [← h.1] at h2
    have : ∑ k ∈ M.S i, Real.exp (M.y i k) = Real.exp δ * ∑ k ∈ M.S i, Real.exp (M.y j k) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk
      rw [hy k hk, Real.exp_add, mul_comm]
    rw [h1, h2, mul_one] at this
    have := Real.exp_eq_one_iff δ |>.1 this.symm
    exact this
  obtain ⟨δ', hδ'⟩ := M.f_shift h
  funext t
  -- δ' is also forced to be δ = 0
  have e1 := hδ' t
  have : δ' = δ := by
    obtain ⟨k, hk, hkeq⟩ := M.exists_eq_f j t
    have h1 := M.le_f (h.1 ▸ hk) t
    have h2 : M.f i t ≤ M.f j t + δ := by
      apply M.f_le; intro m hm; rw [hy m hm]; have := M.le_f (h.1 ▸ hm) t; linarith
    have h3 : M.f j t + δ ≤ M.f i t := by
      have := M.le_f (h.1.symm ▸ hk : k ∈ M.S i) t
      rw [hy k (h.1.symm ▸ hk)] at this; rw [hkeq]; linarith
    linarith
  rw [e1, this, hδ, add_zero]



/-! ## The covariance matrix of a max-linear model -/

section Prob

open MeasureTheory ProbabilityTheory

variable (M : MaxLinear p K)

lemma MaxLinear.f_continuous (j : Fin p) : Continuous (M.f j) := by
  unfold Rows.f
  exact Continuous.finset_sup'_apply (M.hS j) (fun k _ => (continuous_apply k).add continuous_const)

lemma MaxLinear.abs_f_le (j : Fin p) (t : Fin K → ℝ) :
    |M.f j t| ≤ ∑ k, |t k| + ∑ k, |M.y j k| := by
  obtain ⟨k, hk, hkeq⟩ := M.exists_eq_f j t
  rw [hkeq]
  calc |t k + M.y j k| ≤ |t k| + |M.y j k| := abs_add_le _ _
    _ ≤ ∑ k, |t k| + ∑ k, |M.y j k| := add_le_add
        (Finset.single_le_sum (f := fun k => |t k|) (fun _ _ => abs_nonneg _) (mem_univ k))
        (Finset.single_le_sum (f := fun k => |M.y j k|) (fun _ _ => abs_nonneg _) (mem_univ k))

lemma MaxLinear.memLp_f {μ : Measure (Fin K → ℝ)} [IsFiniteMeasure μ]
    (hcoord : ∀ k, MemLp (fun t : Fin K → ℝ => t k) 2 μ) (j : Fin p) : MemLp (M.f j) 2 μ := by
  have hg : MemLp (fun t : Fin K → ℝ => ∑ k, |t k| + ∑ k, |M.y j k|) 2 μ := by
    have h1 : MemLp (fun t : Fin K → ℝ => ∑ k, |t k|) 2 μ :=
      memLp_finsetSum Finset.univ (fun k _ => (hcoord k).abs)
    exact h1.add (memLp_const _)
  refine hg.of_le (M.f_continuous j).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro t
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine (M.abs_f_le j t).trans (le_abs_self _)

/-- The covariance matrix of `(X_1, …, X_p)`, `X_j = f_j(G)`. -/
noncomputable def covMat (μ : Measure (Fin K → ℝ)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => cov[M.f i, M.f j; μ]

lemma cov_congr_right {μ : Measure (Fin K → ℝ)} {X Y Y' : (Fin K → ℝ) → ℝ}
    (h : Y =ᵐ[μ] Y') : cov[X, Y; μ] = cov[X, Y'; μ] := by
  unfold covariance
  rw [integral_congr_ae h]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

/-- **Main theorem (max-linear models).** Let the factor vector `G` have a law `μ` that charges
every nonempty open set (e.g. independent standard Gumbel factors, see `gumbel_main`) and has
square-integrable coordinates. Then the covariance matrix of `X_j = max_{k ∈ S_j} (G_k + y_{jk})`
is singular iff two coordinates are almost surely equal, iff two of the functions coincide. -/
theorem main (μ : Measure (Fin K → ℝ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hcoord : ∀ k, MemLp (fun t : Fin K → ℝ => t k) 2 μ) :
    ((∃ a : Fin p → ℝ, a ≠ 0 ∧ (covMat M μ).mulVec a = 0) ↔
      ∃ i j : Fin p, i ≠ j ∧ M.f i =ᵐ[μ] M.f j) ∧
    ((∃ i j : Fin p, i ≠ j ∧ M.f i =ᵐ[μ] M.f j) ↔ ∃ i j : Fin p, i ≠ j ∧ M.f i = M.f j) := by
  classical
  have hL2 := M.memLp_f hcoord
  -- key implication: singular ⇒ two rows coincide
  have key : (∃ a : Fin p → ℝ, a ≠ 0 ∧ (covMat M μ).mulVec a = 0) →
      ∃ i j : Fin p, i ≠ j ∧ M.f i = M.f j := by
    rintro ⟨a, ha, hker⟩
    set Y : Fin p → (Fin K → ℝ) → ℝ := fun i t => a i * M.f i t with hY
    have hYL2 : ∀ i, MemLp (Y i) 2 μ := fun i => (hL2 i).const_mul (a i)
    set Z : (Fin K → ℝ) → ℝ := fun t => ∑ i, Y i t with hZ
    have hZL2 : MemLp Z 2 μ := memLp_finsetSum _ (fun i _ => hYL2 i)
    have hvar : Var[Z; μ] = 0 := by
      rw [← covariance_self hZL2.aemeasurable]
      rw [hZ, covariance_fun_sum_fun_sum hYL2 hYL2]
      have : ∀ i j, cov[Y i, Y j; μ] = a i * (covMat M μ i j * a j) := by
        intro i j
        simp only [hY, covMat, Matrix.of_apply]
        rw [covariance_const_mul_left, covariance_const_mul_right]; ring
      simp only [this, ← Finset.mul_sum]
      have h2 : ∀ i, ∑ j, covMat M μ i j * a j = 0 := by
        intro i; have := congrFun hker i
        simpa [Matrix.mulVec, dotProduct] using this
      simp [h2]
    have hae := ae_eq_integral_of_variance_eq_zero hZL2 hvar
    have hZc : Continuous Z :=
      continuous_finsetSum _ (fun i _ => continuous_const.mul (M.f_continuous i))
    have hall : ∀ t, Z t = μ[Z] := by
      have hopen : IsOpen {t | Z t ≠ μ[Z]} := isOpen_ne_fun hZc continuous_const
      have hnull : μ {t | Z t ≠ μ[Z]} = 0 := by
        rw [ae_iff] at hae; simpa using hae
      have hempty := (hopen.measure_eq_zero_iff μ).1 hnull
      intro t
      by_contra hne
      have : t ∈ ({t | Z t ≠ μ[Z]} : Set _) := hne
      rw [hempty] at this; exact this
    have hF : ∀ t, ∑ j, a j * M.f j t = μ[Z] := fun t => hall t
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
    have hAj := M.class_sum_zero a _ hF j
    by_contra hno
    push Not at hno
    have hcls : univ.filter (fun i => M.E i j) = {j} := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hij; by_contra hne; exact hno i j hne (M.f_eq_of_E hij)
      · intro h; rw [h]; exact M.E_refl j
    simp only [Rows.A, hcls, Finset.sum_singleton] at hAj
    exact hj hAj
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨i, j, hij, he⟩ := key h
    exact ⟨i, j, hij, Filter.EventuallyEq.of_eq he⟩
  · obtain ⟨i, j, hij, he⟩ := h
    refine ⟨Pi.single i 1 - Pi.single j 1, ?_, ?_⟩
    · intro h0
      have := congrFun h0 i
      simp [Pi.single_apply, hij] at this
    · funext m
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true,
        covMat, Matrix.of_apply, Pi.zero_apply]
      rw [cov_congr_right he]; ring
  · obtain ⟨i, j, hij, he⟩ := h
    refine ⟨i, j, hij, funext fun t => ?_⟩
    -- continuous functions equal a.e. are equal
    have hopen : IsOpen {t | M.f i t ≠ M.f j t} :=
      isOpen_ne_fun (M.f_continuous i) (M.f_continuous j)
    have hnull : μ {t | M.f i t ≠ M.f j t} = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at he; simpa using he
    have hempty := (hopen.measure_eq_zero_iff μ).1 hnull
    by_contra hne
    have : t ∈ ({t | M.f i t ≠ M.f j t} : Set _) := hne
    rw [hempty] at this; exact this
  · obtain ⟨i, j, hij, he⟩ := h
    exact ⟨i, j, hij, Filter.EventuallyEq.of_eq he⟩

end Prob

/-! ## Independent standard Gumbel factors -/

section Gumbel

open MeasureTheory ProbabilityTheory Real Set

/-- Standard Gumbel density. -/
noncomputable def gdens (x : ℝ) : ℝ := exp (-x - exp (-x))

lemma gdens_pos (x : ℝ) : 0 < gdens x := exp_pos _

lemma gdens_continuous : Continuous gdens := by unfold gdens; fun_prop

lemma gdens_neg (x : ℝ) : gdens (-x) = exp x * exp (-(exp x)) := by
  simp only [gdens, neg_neg, ← Real.exp_add]; ring_nf

lemma integrable_gdens_neg : Integrable (fun x => gdens (-x)) := by
  have h : Integrable (fun x => exp x • (fun u => exp (-u)) (exp x)) :=
    (integrable_comp_exp (E := ℝ) (fun u : ℝ => exp (-u))).2 (integrableOn_exp_neg_Ioi 0)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]; rw [gdens_neg]

lemma integrable_gdens : Integrable gdens := by
  simpa using integrable_gdens_neg.comp_neg

lemma integral_gdens : ∫ x, gdens x = 1 := by
  rw [← integral_neg_eq_self]
  have : (fun x => gdens (-x)) = fun x => exp x • (fun u => exp (-u)) (exp x) := by
    funext x; simp [gdens_neg, smul_eq_mul]
  rw [this]
  exact (integral_comp_exp (fun u : ℝ => exp (-u))).trans integral_exp_neg_Ioi_zero

lemma gdens_le (x : ℝ) : gdens x ≤ exp (-|x|) := by
  unfold gdens
  apply exp_le_exp.2
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [exp_pos (-x)]
  · rw [abs_of_neg hx]
    have := quadratic_le_exp_of_nonneg (x := -x) (by linarith)
    nlinarith [sq_nonneg (-x - 1)]

lemma integrable_sq_mul_exp_neg_abs : Integrable (fun x : ℝ => x ^ 2 * exp (-|x|)) := by
  set h : ℝ → ℝ := fun x => x ^ 2 * exp (-|x|) with hh
  have hIoi : IntegrableOn h (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 2) (by norm_num) (by norm_num)
    refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at hx
    simp only [hh, Real.rpow_one, abs_of_pos hx]
    norm_cast
  have hpos : Integrable ((Ioi (0 : ℝ)).indicator h) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hIoi
  have hneg : Integrable (fun x => (Ioi (0 : ℝ)).indicator h (-x)) := hpos.comp_neg
  have heq : h = fun x => (Ioi (0 : ℝ)).indicator h x + (Ioi (0 : ℝ)).indicator h (-x) := by
    funext x
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have h1 : x ∉ Ioi (0 : ℝ) := by simp; linarith
      have h2 : -x ∈ Ioi (0 : ℝ) := by simp; linarith
      simp only [indicator_of_notMem h1, indicator_of_mem h2, zero_add, hh, abs_neg, neg_sq]
    · subst hx; simp [hh]
    · have h1 : x ∈ Ioi (0 : ℝ) := hx
      have h2 : -x ∉ Ioi (0 : ℝ) := by simp; linarith
      simp only [indicator_of_mem h1, indicator_of_notMem h2, add_zero]
  rw [heq]; exact hpos.add hneg

/-- The standard Gumbel law. -/
noncomputable def gumbel : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (gdens x))

instance : IsProbabilityMeasure gumbel := by
  constructor
  rw [gumbel, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_gdens
      (Filter.Eventually.of_forall fun x => (gdens_pos x).le), integral_gdens, ENNReal.ofReal_one]

instance : gumbel.IsOpenPosMeasure := by
  have : (volume : Measure ℝ) ≪ gumbel :=
    withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp gdens_continuous.measurable).aemeasurable
      (Filter.Eventually.of_forall fun x => by simp [gdens_pos x])
  exact this.isOpenPosMeasure

lemma memLp_id_gumbel : MemLp id 2 gumbel := by
  have hm : Measurable (fun x => ENNReal.ofReal (gdens x)) :=
    gdens_continuous.measurable.ennreal_ofReal
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, gumbel,
    integrable_withDensity_iff_integrable_smul' hm
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hfun : (fun x => (ENNReal.ofReal (gdens x)).toReal • (id x) ^ 2)
      = fun x => gdens x * x ^ 2 := by
    funext x; simp [ENNReal.toReal_ofReal (gdens_pos x).le]
  rw [hfun]
  refine integrable_sq_mul_exp_neg_abs.mono'
    (gdens_continuous.mul (continuous_pow 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gdens_pos x).le (sq_nonneg x)), mul_comm]
  exact mul_le_mul_of_nonneg_left (gdens_le x) (sq_nonneg x)

/-- The law of `K` independent standard Gumbel factors. -/
noncomputable def gumbelPi (K : ℕ) : Measure (Fin K → ℝ) := Measure.pi fun _ => gumbel

lemma memLp_coord (k : Fin K) : MemLp (fun t : Fin K → ℝ => t k) 2 (gumbelPi K) :=
  memLp_id_gumbel.comp_measurePreserving (measurePreserving_eval (fun _ => gumbel) k)

/-- **Max-linear models with Gumbel factors.** `X_j = max_{k ∈ S_j} (G_k + y_{jk})` with
independent standard Gumbel `G_k` and `∑_{k ∈ S_j} e^{y_{jk}} = 1`, i.e. `X = log Z` for the
max-linear max-stable vector `Z_j = max_k e^{y_{jk}} e^{G_k}` with unit Fréchet margins. The
covariance matrix of `X` is singular iff two coordinates are almost surely equal. -/
theorem gumbel_main (M : MaxLinear p K) :
    (∃ a : Fin p → ℝ, a ≠ 0 ∧ (covMat M (gumbelPi K)).mulVec a = 0) ↔
      ∃ i j : Fin p, i ≠ j ∧ M.f i =ᵐ[gumbelPi K] M.f j := by
  have : IsProbabilityMeasure (gumbelPi K) := by unfold gumbelPi; infer_instance
  have : (gumbelPi K).IsOpenPosMeasure := by unfold gumbelPi; infer_instance
  exact (main M (gumbelPi K) memLp_coord).1

end Gumbel

end EVC
