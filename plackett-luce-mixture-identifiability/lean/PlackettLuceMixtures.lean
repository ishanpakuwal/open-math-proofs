import Mathlib

/-!
# Mixtures of k Plackett–Luce models are identifiable exactly when there are at least 2k alternatives

AI-assisted proof (Claude)

Zhao, Piech and Xia (ICML 2016, arXiv 1603.07323) showed that mixtures of `k` Plackett–Luce
models over `m ≤ 2k - 1` alternatives are not identifiable, that `m ≥ 4` is enough for `k = 2`,
and conjectured that `m ≥ 2k` is enough for every `k`.
-/

open Finset

namespace PLMix
variable {α : Type*} [DecidableEq α]

/-- Plackett–Luce probability of a ranking, given as a list, for weights `x`: each item is
drawn with probability proportional to its weight among the items that are left. -/
noncomputable def pl (x : α → ℝ) : List α → ℝ
  | [] => 1
  | a :: l => x a / (x a + (l.map x).sum) * pl x l

/-- `l` lists every element of `s` exactly once. -/
def IsRanking (s : Finset α) (l : List α) : Prop := l.Nodup ∧ l.toFinset = s

/-- Parameters: positive on `s`, zero elsewhere, with sum 1. -/
def Param (s : Finset α) (x : α → ℝ) : Prop :=
  (∀ a ∈ s, 0 < x a) ∧ (∀ a, a ∉ s → x a = 0) ∧ ∑ a ∈ s, x a = 1

/-- Restriction of a parameter to the items other than `i`. -/
noncomputable def restr (i : α) (x : α → ℝ) : α → ℝ := fun a => if a = i then 0 else x a / (1 - x i)

lemma IsRanking.sum {s : Finset α} {l : List α} (h : IsRanking s l) (x : α → ℝ) :
    (l.map x).sum = ∑ a ∈ s, x a := by
  rw [← h.2, List.sum_toFinset _ h.1]

lemma pl_pos {x : α → ℝ} : ∀ {l : List α}, (∀ a ∈ l, 0 < x a) → 0 < pl x l
  | [], _ => one_pos
  | a :: l, h => by
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, 0 < x b := fun b hb => h b (by simp [hb])
    have : 0 ≤ (l.map x).sum := List.sum_nonneg (by
      intro y hy; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy; exact (hl b hb).le)
    exact mul_pos (div_pos ha (by linarith)) (pl_pos hl)

/-- Only the proportions of the weights matter. -/
lemma pl_scale {x y : α → ℝ} {c : ℝ} (hc : c ≠ 0) :
    ∀ {l : List α}, (∀ a ∈ l, y a = c * x a) → pl y l = pl x l
  | [], _ => rfl
  | a :: l, h => by
    have hl : ∀ b ∈ l, y b = c * x b := fun b hb => h b (by simp [hb])
    have hs : (l.map y).sum = c * (l.map x).sum := by
      rw [← List.sum_map_mul_left]
      exact congrArg _ (List.map_congr_left hl)
    simp only [pl]
    rw [pl_scale hc hl, h a (by simp), hs, ← mul_add, mul_div_mul_left _ _ hc]

/-- All ways of inserting `i` into a list. -/
def ins (i : α) : List α → List (List α)
  | [] => [[i]]
  | a :: l => (i :: a :: l) :: (ins i l).map (a :: ·)

lemma mem_ins {i : α} : ∀ {l l' : List α}, l' ∈ ins i l → l'.Perm (i :: l)
  | [], l', h => by simp [ins] at h; subst h; rfl
  | a :: l, l', h => by
    simp only [ins, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨k, hk, rfl⟩
    · rfl
    · exact ((mem_ins hk).cons a).trans (List.Perm.swap _ _ _)

lemma mem_ins_ranking {i : α} {s : Finset α} (hi : i ∈ s) {l l' : List α}
    (hl : IsRanking (s.erase i) l) (h : l' ∈ ins i l) : IsRanking s l' := by
  have p := mem_ins h
  have hn : i ∉ l := by
    intro h'; have := List.mem_toFinset.2 h'; rw [hl.2] at this; simp at this
  refine ⟨p.nodup_iff.2 (List.nodup_cons.2 ⟨hn, hl.1⟩), ?_⟩
  rw [List.toFinset_eq_of_perm _ _ p, List.toFinset_cons, hl.2, Finset.insert_erase hi]

/-- Forgetting the position of `i` leaves a Plackett–Luce model on the other items. -/
lemma pl_marginal {x : α → ℝ} {i : α} (hi : 0 < x i) :
    ∀ {l : List α}, (∀ a ∈ l, 0 < x a) → ((ins i l).map (pl x)).sum = pl x l
  | [], _ => by simp [ins, pl, hi.ne']
  | a :: l, h => by
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, 0 < x b := fun b hb => h b (by simp [hb])
    have hS : 0 ≤ (l.map x).sum := List.sum_nonneg (by
      intro y hy; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy; exact (hl b hb).le)
    have ih := pl_marginal hi hl
    have e : ((ins i l).map (pl x ∘ (a :: ·))).sum =
        x a / (x a + (x i + (l.map x).sum)) * ((ins i l).map (pl x)).sum := by
      rw [← List.sum_map_mul_left]
      refine congrArg _ (List.map_congr_left fun k hk => ?_)
      have := ((mem_ins hk).map x).sum_eq
      simp only [Function.comp, pl, this, List.map_cons, List.sum_cons]
    simp only [ins, List.map_cons, List.sum_cons, List.map_map, e, ih, pl]
    have h1 : x a + (l.map x).sum ≠ 0 := by positivity
    have h2 : x i + (x a + (l.map x).sum) ≠ 0 := by positivity
    have h3 : x a + (x i + (l.map x).sum) ≠ 0 := by positivity
    field_simp
    ring

section core
open scoped Classical
variable {s : Finset α} {i : α}

lemma Param.lt_one {x : α → ℝ} (hx : Param s x) (hi : i ∈ s) (hs : 2 ≤ #s) : x i < 1 := by
  have h := Finset.add_sum_erase s x hi
  have : 0 < ∑ a ∈ s.erase i, x a := Finset.sum_pos
    (fun a ha => hx.1 a (Finset.mem_of_mem_erase ha))
    (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hi]; omega))
  linarith [hx.2.2]

lemma Param.restr {x : α → ℝ} (hx : Param s x) (hi : i ∈ s) (hs : 2 ≤ #s) :
    Param (s.erase i) (restr i x) := by
  have h1 := hx.lt_one hi hs
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have := Finset.mem_erase.1 ha
    simp only [PLMix.restr, this.1, if_false]
    exact div_pos (hx.1 a this.2) (by linarith)
  · by_cases h : a = i
    · simp [PLMix.restr, h]
    · have : a ∉ s := fun h' => ha (Finset.mem_erase.2 ⟨h, h'⟩)
      simp [PLMix.restr, h, hx.2.1 a this]
  · have h := Finset.add_sum_erase s x hi
    have e : ∑ a ∈ s.erase i, PLMix.restr i x a = ∑ a ∈ s.erase i, x a / (1 - x i) :=
      Finset.sum_congr rfl fun a ha => by simp [PLMix.restr, (Finset.mem_erase.1 ha).1]
    rw [e, ← Finset.sum_div, div_eq_one_iff_eq (by linarith)]
    linarith [hx.2.2]

lemma pl_restr {x : α → ℝ} (hx : Param s x) (hi : i ∈ s) (hs : 2 ≤ #s) {l : List α}
    (hl : IsRanking (s.erase i) l) : pl (restr i x) l = pl x l := by
  have h1 := hx.lt_one hi hs
  refine pl_scale (c := (1 - x i)⁻¹) (inv_ne_zero (by linarith)) fun a ha => ?_
  have : a ∈ s.erase i := by rw [← hl.2]; exact List.mem_toFinset.2 ha
  simp [restr, (Finset.mem_erase.1 this).1, div_eq_inv_mul]

/-- The two relations on `s \ {i}` that a linear relation on `s` gives. -/
lemma relations {R : Finset (α → ℝ)} {c : (α → ℝ) → ℝ} (hR : ∀ x ∈ R, Param s x)
    (h : ∀ l, IsRanking s l → ∑ x ∈ R, c x * pl x l = 0) (hi : i ∈ s) (hs : 2 ≤ #s) (t : ℝ)
    {l : List α} (hl : IsRanking (s.erase i) l) :
    ∑ x ∈ R, c x * (x i - t) * pl (restr i x) l = 0 := by
  have hpos : ∀ x ∈ R, ∀ a ∈ l, 0 < x a := fun x hx a ha => (hR x hx).1 a (by
    have : a ∈ s.erase i := by rw [← hl.2]; exact List.mem_toFinset.2 ha
    exact Finset.mem_of_mem_erase this)
  -- `i` first
  have h1 : ∑ x ∈ R, c x * x i * pl x l = 0 := by
    have hr : IsRanking s (i :: l) := by
      refine ⟨List.nodup_cons.2 ⟨?_, hl.1⟩, ?_⟩
      · intro h'; have := List.mem_toFinset.2 h'; rw [hl.2] at this; simp at this
      · rw [List.toFinset_cons, hl.2, Finset.insert_erase hi]
    rw [← h _ hr]
    refine Finset.sum_congr rfl fun x hx => ?_
    have e : x i + (l.map x).sum = 1 := by
      rw [hl.sum, Finset.add_sum_erase s x hi, (hR x hx).2.2]
    simp only [pl, e, div_one]; ring
  -- `i` anywhere
  have h2 : ∑ x ∈ R, c x * pl x l = 0 := by
    have e : ∑ x ∈ R, c x * pl x l = ((ins i l).map fun k => ∑ x ∈ R, c x * pl x k).sum := by
      rw [Finset.sum_congr rfl fun x hx => by
        rw [← pl_marginal ((hR x hx).1 i hi) (hpos x hx), ← List.sum_map_mul_left]]
      induction ins i l with
      | nil => simp
      | cons a k ih => simp [Finset.sum_add_distrib, ih]
    rw [e]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    exact h k (mem_ins_ranking hi hl hk)
  calc _ = ∑ x ∈ R, (c x * x i * pl x l - t * (c x * pl x l)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [pl_restr (hR x hx) hi hs hl]; ring
    _ = 0 := by rw [Finset.sum_sub_distrib, h1, ← Finset.mul_sum, h2]; ring

/-- The induction claim. -/
def Indep (s : Finset α) : Prop :=
  ∀ (R : Finset (α → ℝ)) (c : (α → ℝ) → ℝ), #R ≤ #s → (∀ x ∈ R, Param s x) →
    (∀ l, IsRanking s l → ∑ x ∈ R, c x * pl x l = 0) → ∀ x ∈ R, c x = 0

lemma fiber_zero (ih : Indep (s.erase i)) {R : Finset (α → ℝ)} {c : (α → ℝ) → ℝ}
    (hR : ∀ x ∈ R, Param s x) (hi : i ∈ s) (hs : 2 ≤ #s)
    (hc : #(R.image (restr i)) ≤ #(s.erase i))
    (h : ∀ l, IsRanking (s.erase i) l → ∑ x ∈ R, c x * pl (restr i x) l = 0)
    {r : α → ℝ} (hr : r ∈ R) : ∑ x ∈ R with restr i x = restr i r, c x = 0 := by
  refine ih (R.image (restr i)) (fun y => ∑ x ∈ R with restr i x = y, c x) hc ?_ ?_ _
    (Finset.mem_image_of_mem _ hr)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact (hR x hx).restr hi hs
  · intro l hl
    rw [← h l hl, ← Finset.sum_fiberwise_of_maps_to (g := restr i) (t := R.image (restr i))
      fun x hx => Finset.mem_image_of_mem _ hx]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

/-- Either every parameter has the same weight on `i`, or `r` has a partner that differs from
it only in the weight of `i` (up to normalisation). -/
lemma dichotomy (ih : Indep (s.erase i)) {R : Finset (α → ℝ)} {c : (α → ℝ) → ℝ}
    (hR : ∀ x ∈ R, Param s x) (hcard : #R ≤ #s) (hi : i ∈ s) (hs : 2 ≤ #s)
    (hc : ∀ x ∈ R, c x ≠ 0)
    (h : ∀ l, IsRanking s l → ∑ x ∈ R, c x * pl x l = 0) {r : α → ℝ} (hr : r ∈ R) :
    (∀ x ∈ R, x i = r i) ∨ ∃ x ∈ R, x ≠ r ∧ restr i x = restr i r := by
  have he : #(s.erase i) = #s - 1 := Finset.card_erase_of_mem hi
  have rel := fun t l (hl : IsRanking (s.erase i) l) => relations hR h hi hs t hl
  by_cases hp : ∃ x ∈ R, x ≠ r ∧ restr i x = restr i r
  · exact Or.inr hp
  left
  push Not at hp
  have hfib : R.filter (fun x => restr i x = restr i r) = {r} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, e⟩; by_contra hne; exact hp x hx hne e
    · rintro rfl; exact ⟨hr, rfl⟩
  by_cases hq : #(R.image (restr i)) ≤ #(s.erase i)
  · exfalso
    have a0 := fiber_zero ih hR hi hs hq (rel 0) hr
    have a1 := fiber_zero ih hR hi hs hq (rel 1) hr
    rw [hfib, Finset.sum_singleton] at a0 a1
    exact hc r hr (by linarith)
  · have hinj : Set.InjOn (restr i) (R : Set (α → ℝ)) := by
      rw [← Finset.card_image_iff]
      have := Finset.card_image_le (s := R) (f := restr i)
      omega
    intro x hx
    by_cases hxr : x = r
    · rw [hxr]
    set R' := R.erase r
    have hsub : R' ⊆ R := Finset.erase_subset _ _
    have hx' : x ∈ R' := Finset.mem_erase.2 ⟨hxr, hx⟩
    have hq' : #(R'.image (restr i)) ≤ #(s.erase i) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem hr, he]; omega
    have a := fiber_zero (c := fun x => c x * (x i - r i)) ih (fun x hx => hR x (hsub hx)) hi hs hq'
      (fun l hl => by
        have := rel (r i) l hl
        rw [← Finset.add_sum_erase R _ hr] at this
        simpa using this) hx'
    have hf : R'.filter (fun z => restr i z = restr i x) = {x} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, e⟩; exact hinj (hsub hz) hx e
      · rintro rfl; exact ⟨hx', rfl⟩
    rw [hf, Finset.sum_singleton] at a
    have := (mul_eq_zero.1 a).resolve_left (hc x hx)
    linarith

/-- Partners for `i` differ in every coordinate. -/
lemma partner_ne {x r : α → ℝ} (hx : Param s x) (hr : Param s r) (hi : i ∈ s) (hs : 2 ≤ #s)
    (hne : x ≠ r) (h : restr i x = restr i r) : ∀ a ∈ s, x a ≠ r a := by
  have h1 := hx.lt_one hi hs
  have h2 := hr.lt_one hi hs
  have key : ∀ a, a ≠ i → x a * (1 - r i) = r a * (1 - x i) := by
    intro a ha
    have := congrFun h a
    simp only [restr, ha, if_false] at this
    rwa [div_eq_div_iff (by linarith) (by linarith)] at this
  have hii : x i ≠ r i := by
    intro e
    apply hne
    funext a
    by_cases ha : a = i
    · rw [ha, e]
    · have := key a ha
      rw [e] at this
      exact mul_right_cancel₀ (by linarith) this
  intro a ha
  by_cases hai : a = i
  · rwa [hai]
  · intro e
    have := key a hai
    rw [e] at this
    have := mul_left_cancel₀ (hr.1 a ha).ne' this
    exact hii (by linarith)

/-- One parameter cannot be a partner of `r` for two different items when there is a third. -/
lemma partner_unique {x r : α → ℝ} {j : α} (hx : Param s x) (hr : Param s r) (hi : i ∈ s)
    (hj : j ∈ s) (hij : i ≠ j) (hs : 3 ≤ #s) (hne : x ≠ r) (h1 : restr i x = restr i r)
    (h2 : restr j x = restr j r) : False := by
  have k1 := hx.lt_one hi (by omega); have k2 := hr.lt_one hi (by omega)
  have k3 := hx.lt_one hj (by omega); have k4 := hr.lt_one hj (by omega)
  obtain ⟨a, ha, hai, haj⟩ : ∃ a ∈ s, a ≠ i ∧ a ≠ j := by
    have : 0 < #((s.erase i).erase j) := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, hj⟩),
        Finset.card_erase_of_mem hi]; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.1 this
    simp only [Finset.mem_erase] at ha
    exact ⟨a, ha.2.2, ha.2.1, ha.1⟩
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have e3 := congrFun h1 j
  simp only [restr, hai, haj, hij.symm, if_false] at e1 e2 e3
  rw [div_eq_div_iff (by linarith) (by linarith)] at e1 e2 e3
  have pa := hx.1 a ha; have qa := hr.1 a ha
  have pj := hx.1 j hj; have qj := hr.1 j hj
  -- x a / r a = (1 - x i)/(1 - r i) = (1 - x j)/(1 - r j) = x j / r j
  have e4 : x a * r j = r a * x j := by
    have : (x a * r j - r a * x j) * ((1 - r i) * (1 - x i)) = 0 := by
      linear_combination r j * (1 - x i) * e1 - r a * (1 - x i) * e3
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h (mul_pos (by linarith) (by linarith)).ne'
  have e5 : x a = r a := by linear_combination e2 + e4
  exact partner_ne hx hr hi (by omega) hne h1 a ha e5

theorem indep (s : Finset α) : Indep s := by
  induction hn : #s generalizing s with
  | zero => intro R c hR _ _ x hx; rw [hn, Nat.le_zero, Finset.card_eq_zero] at hR; simp [hR] at hx
  | succ n ih =>
  intro R c hcard hP h
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr, hcr⟩ := hcon
  -- drop the zero coefficients
  set Q := R.filter (fun x => c x ≠ 0) with hQ
  have hrQ : r ∈ Q := Finset.mem_filter.2 ⟨hr, hcr⟩
  have hQP : ∀ x ∈ Q, Param s x := fun x hx => hP x (Finset.mem_filter.1 hx).1
  have hQc : ∀ x ∈ Q, c x ≠ 0 := fun x hx => (Finset.mem_filter.1 hx).2
  have hQcard : #Q ≤ #s := (Finset.card_filter_le _ _).trans hcard
  have hQ0 : ∀ l, IsRanking s l → ∑ x ∈ Q, c x * pl x l = 0 := by
    intro l hl
    rw [← h l hl]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx' => ?_
    have : c x = 0 := by by_contra h0; exact hx' (Finset.mem_filter.2 ⟨hx, h0⟩)
    rw [this, zero_mul]
  have hlist : IsRanking s s.toList := ⟨s.nodup_toList, s.toList_toFinset⟩
  -- a single parameter is impossible
  have single : Q ≠ {r} := by
    intro e
    have := hQ0 _ hlist
    rw [e, Finset.sum_singleton] at this
    exact mul_ne_zero hcr (pl_pos fun a ha => (hQP r hrQ).1 a (Finset.mem_toList.1 ha)).ne' this
  obtain ⟨z, hz, hzr⟩ : ∃ z ∈ Q, z ≠ r := by
    by_contra hc; push Not at hc
    exact single (Finset.eq_singleton_iff_unique_mem.2 ⟨hrQ, hc⟩)
  have hs2 : 2 ≤ #s := (Finset.one_lt_card.2 ⟨z, hz, r, hrQ, hzr⟩).trans_le hQcard
  have di := fun i (hi : i ∈ s) => dichotomy (i := i)
    (ih _ (by rw [Finset.card_erase_of_mem hi, hn]; rfl)) hQP hQcard hi hs2 hQc hQ0 hrQ
  -- some item is not constant, so every item has a partner
  have part : ∀ i ∈ s, ∃ x ∈ Q, x ≠ r ∧ restr i x = restr i r := by
    obtain ⟨i, hi, hzi⟩ : ∃ i ∈ s, z i ≠ r i := by
      by_contra hc; push Not at hc
      refine hzr (funext fun a => ?_)
      by_cases ha : a ∈ s
      · exact hc a ha
      · rw [(hQP z hz).2.1 a ha, (hQP r hrQ).2.1 a ha]
    obtain ⟨x, hx, hxr, hxe⟩ := (di i hi).resolve_left fun h' => hzi (h' z hz)
    intro j hj
    exact (di j hj).resolve_left fun h' =>
      partner_ne (hQP x hx) (hQP r hrQ) hi hs2 hxr hxe j hj (h' x hx)
  rcases hs2.eq_or_lt with h2 | h3
  · -- two items
    have hQe : Q = {r, z} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro a ha; rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hrQ
        · rw [Finset.mem_singleton.1 ha]; exact hz
      · rw [Finset.card_pair hzr.symm]; omega
    obtain ⟨i, hi⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx, hxr, hxe⟩ := part i hi
    have hxz : x = z := by
      rw [hQe] at hx; rcases Finset.mem_insert.1 hx with h | h
      · exact absurd h hxr
      · exact Finset.mem_singleton.1 h
    subst hxz
    have hne := partner_ne (hQP x hx) (hQP r hrQ) hi hs2 hxr hxe i hi
    have hl : IsRanking (s.erase i) (s.erase i).toList := ⟨Finset.nodup_toList _, Finset.toList_toFinset _⟩
    have := relations hQP hQ0 hi hs2 (x i) hl
    rw [hQe, Finset.sum_pair hzr.symm] at this
    simp only [sub_self, mul_zero, zero_mul, add_zero] at this
    have hp := pl_pos (x := restr i r) (l := (s.erase i).toList) fun a ha =>
      ((hQP r hrQ).restr hi hs2).1 a (Finset.mem_toList.1 ha)
    rcases mul_eq_zero.1 this with h' | h'
    · rcases mul_eq_zero.1 h' with h' | h'
      · exact hcr h'
      · exact hne (by linarith)
    · exact hp.ne' h'
  · -- at least three items: the partners are different
    choose! f hf using part
    have hinj : Set.InjOn f (s : Set α) := by
      intro i hi j hj e
      by_contra hij
      have a := hf i hi; have b := hf j hj
      rw [← e] at b
      exact partner_unique (hQP _ a.1) (hQP r hrQ) hi hj hij h3 a.2.1 a.2.2 b.2.2
    have : #s ≤ #(Q.erase r) := by
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_erase.2 ⟨(hf i hi).2.1, (hf i hi).1⟩
    rw [Finset.card_erase_of_mem hrQ] at this
    have := Finset.card_pos.2 ⟨r, hrQ⟩
    omega

end core

/-! ### The model as in the paper -/

/-- Probability of the ranking `σ 0 ≻ σ 1 ≻ …` under the Plackett–Luce model `θ`. -/
noncomputable def plProb {m : ℕ} (θ : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) : ℝ :=
  ∏ i, θ (σ i) / ∑ j with i ≤ j, θ (σ j)

/-- Parameter space: positive weights with sum 1. -/
def IsParam {m : ℕ} (θ : Fin m → ℝ) : Prop := (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1

/-- Definition 3 of the paper: `k`-mixtures over `m` alternatives are identifiable if no two
mixtures with at most `k` components each, positive mixing coefficients and pairwise different
parameters give every ranking the same probability. -/
def Identifiable (k m : ℕ) : Prop :=
  ¬ ∃ (k₁ k₂ : ℕ) (θ : Fin k₁ → Fin m → ℝ) (γ : Fin k₂ → Fin m → ℝ)
      (a : Fin k₁ → ℝ) (b : Fin k₂ → ℝ),
    1 ≤ k₁ ∧ k₁ ≤ k ∧ 1 ≤ k₂ ∧ k₂ ≤ k ∧
    (∀ r, IsParam (θ r)) ∧ (∀ r, IsParam (γ r)) ∧ Function.Injective (Sum.elim θ γ) ∧
    (∀ r, 0 < a r) ∧ (∀ r, 0 < b r) ∧ ∑ r, a r = 1 ∧ ∑ r, b r = 1 ∧
    ∀ σ, ∑ r, a r * plProb (θ r) σ = ∑ r, b r * plProb (γ r) σ

lemma pl_ofFn (x : α → ℝ) : ∀ {n : ℕ} (f : Fin n → α),
    pl x (List.ofFn f) = ∏ i, x (f i) / ∑ j with i ≤ j, x (f j)
  | 0, f => by simp [pl]
  | n + 1, f => by
    rw [List.ofFn_succ, pl, pl_ofFn x (fun i => f i.succ), Fin.prod_univ_succ]
    congr 1
    · congr 1
      rw [List.map_ofFn, List.sum_ofFn, Finset.filter_true_of_mem (by simp), Fin.sum_univ_succ]
      rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
      simp [Fin.succ_le_succ_iff]

lemma plProb_eq {m : ℕ} (θ : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    plProb θ σ = pl θ (List.ofFn σ) := (pl_ofFn θ σ).symm

/-- Every ranking comes from a permutation. -/
lemma exists_perm {m : ℕ} {l : List (Fin m)} (h : IsRanking univ l) :
    ∃ σ : Equiv.Perm (Fin m), List.ofFn σ = l := by
  have hlen : l.length = m := by
    rw [← List.toFinset_card_of_nodup h.1, h.2, Finset.card_univ, Fintype.card_fin]
  refine ⟨Equiv.ofBijective (fun i => l.get (Fin.cast hlen.symm i))
    (Finite.injective_iff_bijective.1
      ((List.nodup_iff_injective_get.1 h.1).comp (Fin.cast_injective _))), ?_⟩
  exact List.ext_getElem (by simp [hlen]) fun i _ _ => by simp

lemma IsParam.param {m : ℕ} {θ : Fin m → ℝ} (h : IsParam θ) : Param univ θ :=
  ⟨fun a _ => h.1 a, fun a ha => absurd (mem_univ a) ha, h.2⟩

/-- At most `m` different Plackett–Luce models over `m` alternatives are linearly independent. -/
theorem linearIndependent_plProb {m : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin m → ℝ)
    (hv : Function.Injective v) (hp : ∀ i, IsParam (v i)) (hc : Fintype.card ι ≤ m) :
    LinearIndependent ℝ fun i => plProb (v i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set c : (Fin m → ℝ) → ℝ := fun x => ∑ j, if v j = x then g j else 0 with hcdef
  have hcv : ∀ j, c (v j) = g j := fun j => by
    simp only [hcdef, hv.eq_iff]; simp
  have := indep (univ : Finset (Fin m)) (univ.map ⟨v, hv⟩) c (by simpa using hc)
    (fun x hx => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hx; exact (hp j).param)
    (fun l hl => by
      obtain ⟨σ, rfl⟩ := exists_perm hl
      have := congrFun hg σ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [Finset.sum_map]
      simpa [hcv, plProb_eq] using this)
    (v i) (Finset.mem_map.2 ⟨i, mem_univ _, rfl⟩)
  rwa [hcv] at this

/-- **The conjecture of Zhao, Piech and Xia.** `m ≥ 2k` alternatives are enough. -/
theorem identifiable_of_le {k m : ℕ} (h : 2 * k ≤ m) : Identifiable k m := by
  rintro ⟨k₁, k₂, θ, γ, a, b, h1, h1', h2, h2', hθ, hγ, hinj, ha, hb, -, -, heq⟩
  have hL := linearIndependent_plProb (Sum.elim θ γ) hinj (by rintro (r | r); exacts [hθ r, hγ r])
    (by simp; omega)
  rw [Fintype.linearIndependent_iff] at hL
  have := hL (Sum.elim a fun r => - b r) (by
    funext σ
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, neg_mul, Finset.sum_neg_distrib, heq σ,
      add_neg_cancel]) (Sum.inl ⟨0, h1⟩)
  exact (ha _).ne' this

/-- Stronger form: a mixture (a finitely supported weight function on parameters) with at most
`k` components is determined by its ranking probabilities, even if components are shared. -/
theorem mixture_unique {k m : ℕ} (h : 2 * k ≤ m) (w w' : (Fin m → ℝ) →₀ ℝ)
    (hw : #w.support ≤ k) (hw' : #w'.support ≤ k) (hp : ∀ θ ∈ w.support, IsParam θ)
    (hp' : ∀ θ ∈ w'.support, IsParam θ)
    (heq : ∀ σ, (w.sum fun θ a => a * plProb θ σ) = w'.sum fun θ a => a * plProb θ σ) :
    w = w' := by
  classical
  have hcard := (Finset.card_union_le w.support w'.support)
  have key := indep (univ : Finset (Fin m)) (w.support ∪ w'.support) (fun θ => w θ - w' θ)
    (by simp; omega)
    (fun x hx => by
      rcases Finset.mem_union.1 hx with h | h
      exacts [(hp x h).param, (hp' x h).param])
    (fun l hl => by
      obtain ⟨σ, rfl⟩ := exists_perm hl
      have := heq σ
      rw [Finsupp.sum_of_support_subset w (s := w.support ∪ w'.support) Finset.subset_union_left _ (by simp),
        Finsupp.sum_of_support_subset w' (s := w.support ∪ w'.support) Finset.subset_union_right _ (by simp)] at this
      simp only [plProb_eq] at this
      simp only [sub_mul, Finset.sum_sub_distrib, this, sub_self])
  ext θ
  by_cases hθ : θ ∈ w.support ∪ w'.support
  · linarith [key θ hθ]
  · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hθ
    rw [hθ.1, hθ.2]

/-! ### Fewer alternatives are not enough (Theorem 1 of the paper) -/

/-- Weight `u` on item `o`, weight 1 on the others. -/
noncomputable def wt (o : α) (u : ℝ) : α → ℝ := fun a => if a = o then u else 1

lemma wt_sum_not_mem {o : α} (u : ℝ) : ∀ {l : List α}, o ∉ l → (l.map (wt o u)).sum = l.length
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.map_cons, List.sum_cons, wt_sum_not_mem u h.2, wt, Ne.symm h.1, if_false,
      List.length_cons]
    push_cast; ring

lemma wt_sum_mem {o : α} (u : ℝ) : ∀ {l : List α}, l.Nodup → o ∈ l →
    (l.map (wt o u)).sum = u + (l.length - 1)
  | [], _, h => by simp at h
  | a :: l, hn, h => by
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases ha : a = o
    · subst ha; rw [wt_sum_not_mem u hn.1]; simp [wt]
    · have : o ∈ l := (List.mem_cons.1 h).resolve_left (Ne.symm ha)
      rw [wt_sum_mem u hn.2 this]; simp [wt, ha]; ring

lemma pl_const {o : α} : ∀ {l : List α}, o ∉ l → ∃ c : ℝ, ∀ u, pl (wt o u) l = c
  | [], _ => ⟨1, fun _ => rfl⟩
  | a :: l, h => by
    simp only [List.mem_cons, not_or] at h
    obtain ⟨c, hc⟩ := pl_const h.2
    exact ⟨1 / (1 + l.length) * c, fun u => by
      simp only [pl, hc, wt_sum_not_mem u h.2, wt, Ne.symm h.1, if_false]⟩

open Polynomial in
/-- After clearing the denominator, each ranking probability is a polynomial in `u` of degree
less than the number of items. -/
lemma pl_poly {o : α} : ∀ {l : List α}, l.Nodup → o ∈ l →
    ∃ p : ℝ[X], p.natDegree < l.length ∧ ∀ u : ℝ, 0 < u →
      (∏ j ∈ range (l.length - 1), (u + (j + 1))) * pl (wt o u) l = p.eval u
  | [], _, h => by simp at h
  | a :: l, hn, h => by
    rw [List.nodup_cons] at hn
    by_cases ha : a = o
    · subst ha
      obtain ⟨c, hc⟩ := pl_const hn.1
      rcases hl : l.length with _ | n
      · refine ⟨C c, by simp, fun u hu => ?_⟩
        simp [pl, hc, wt_sum_not_mem u hn.1, hl, wt, hu.ne']
      · refine ⟨C c * (X * ∏ j ∈ range n, (X + C ((j:ℝ) + 1))), ?_, fun u hu => ?_⟩
        · have h1 : (∏ j ∈ range n, (X + C ((j:ℝ) + 1))).natDegree ≤ n := by
            refine (natDegree_prod_le _ _).trans ?_
            simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
              le_refl]
          have h2 := natDegree_C_mul_le c (X * ∏ j ∈ range n, (X + C ((j:ℝ) + 1)))
          have h3 := natDegree_mul_le (p := (X : ℝ[X])) (q := ∏ j ∈ range n, (X + C ((j:ℝ) + 1)))
          rw [natDegree_X] at h3
          simp only [List.length_cons, hl]; omega
        · simp only [List.length_cons, hl, Nat.add_sub_cancel, Finset.prod_range_succ, pl, hc,
            wt_sum_not_mem u hn.1, wt, if_true, eval_mul, eval_C, eval_X, eval_prod, eval_add]
          have : u + ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast at this ⊢
          field_simp
    · have hm : o ∈ l := (List.mem_cons.1 h).resolve_left (Ne.symm ha)
      obtain ⟨p, hp, he⟩ := pl_poly hn.2 hm
      refine ⟨p, hp.trans (by simp), fun u hu => ?_⟩
      rcases hl : l.length with _ | n
      · rw [hl] at hp; omega
      · rw [← he u hu]
        simp only [List.length_cons, hl, Nat.add_sub_cancel, Finset.prod_range_succ, pl,
          wt_sum_mem u hn.2 hm, wt, ha, if_false]
        have : u + ((n : ℝ) + 1) ≠ 0 := by positivity
        have : 1 + (u + (((n + 1 : ℕ) : ℝ) - 1)) ≠ 0 := by
          push_cast; have := Nat.cast_nonneg (α := ℝ) n; intro h; linarith
        push_cast at this ⊢
        field_simp
        ring

open Polynomial in
/-- Alternating binomial sums of a polynomial of degree less than `m` vanish. -/
lemma alt_sum {m : ℕ} {p : ℝ[X]} (hp : p.natDegree < m) :
    ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r * p.eval ((r:ℝ) + 1)) = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hp) 1
  rw [fwdDiff_iter_eq_sum_shift] at h
  have h' : ∑ r ∈ range (m + 1), (-1 : ℝ) ^ m * ((-1 : ℝ) ^ r * (m.choose r * p.eval ((r:ℝ) + 1))) = 0 := by
    rw [← show _ = (0:ℝ) from h]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    have e : (-1 : ℝ) ^ m * (-1) ^ r = (-1) ^ (m - r) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr'
      rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow]; simp
    rw [← mul_assoc, e, zsmul_eq_mul]
    push_cast
    rw [nsmul_eq_mul, mul_one, add_comm (1:ℝ)]; ring
  rw [← Finset.mul_sum] at h'
  exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero _ (by norm_num))

lemma parity_split (g : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ range n, (-1 : ℝ) ^ r * g r =
      ∑ j ∈ range ((n + 1) / 2), g (2 * j) - ∑ j ∈ range (n / 2), g (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · have a1 : (2 * q + 1) / 2 = q := by omega
      have a2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      have a3 : 2 * q / 2 = q := by omega
      rw [a1, a2, a3, Finset.sum_range_succ, pow_mul]; simp; ring
    · have a1 : (2 * q + 1) / 2 = q := by omega
      have a2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      have a3 : (2 * q + 1 + 1 + 1) / 2 = q + 1 := by omega
      rw [a1, a2, a3, Finset.sum_range_succ (fun j => g (2 * j + 1)), pow_succ, pow_mul]; simp; ring

theorem not_identifiable {k m : ℕ} (hm : 2 ≤ m) (h : m < 2 * k) : ¬ Identifiable k m := by
  haveI : NeZero m := ⟨by omega⟩
  set u : ℕ → ℝ := fun r => (r:ℝ) + 1 with hu
  have hu0 : ∀ r, 0 < u r := fun r => by positivity
  set T : ℕ → ℝ := fun r => u r + ((m:ℝ) - 1) with hT
  have hm1 : (1:ℝ) ≤ (m:ℝ) - 1 := by
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hT0 : ∀ r, 0 < T r := fun r => by have := hu0 r; simp only [hT]; linarith
  set v : ℕ → Fin m → ℝ := fun r a => (T r)⁻¹ * wt (0 : Fin m) (u r) a with hv
  set D : ℕ → ℝ := fun r => m.choose r * ∏ j ∈ range (m - 1), (u r + (j + 1)) with hD
  have hD0 : ∀ r, r ≤ m → 0 < D r := fun r hr => mul_pos (by exact_mod_cast Nat.choose_pos hr)
    (Finset.prod_pos fun j _ => by have := hu0 r; positivity)
  have hvp : ∀ r, IsParam (v r) := by
    intro r
    refine ⟨fun a => mul_pos (inv_pos.2 (hT0 r)) ?_, ?_⟩
    · unfold wt; split_ifs; exacts [hu0 r, one_pos]
    · have hl : IsRanking (univ : Finset (Fin m)) univ.toList :=
        ⟨Finset.nodup_toList _, Finset.toList_toFinset _⟩
      have := wt_sum_mem (o := (0 : Fin m)) (u r) hl.1 (by simp)
      rw [hl.sum, Finset.length_toList, Finset.card_univ, Fintype.card_fin] at this
      rw [← Finset.mul_sum, this]
      exact inv_mul_cancel₀ (hT0 r).ne'
  have hvinj : Function.Injective v := by
    intro r r' e
    have e0 := congrFun e 0
    simp only [hv, wt, if_true] at e0
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (hT0 r).ne' (hT0 r').ne'] at e0
    simp only [hT] at e0
    have : (u r - u r') * ((m:ℝ) - 1) = 0 := by linear_combination e0
    have := (mul_eq_zero.1 this).resolve_right (by linarith)
    simp only [hu] at this
    exact_mod_cast (by linarith : (r:ℝ) = r')
  have hprob : ∀ r σ, plProb (v r) σ = pl (wt (0 : Fin m) (u r)) (List.ofFn σ) := fun r σ => by
    rw [plProb_eq]; exact pl_scale (inv_ne_zero (hT0 r).ne') fun a _ => rfl
  have split := fun g : ℕ → ℝ => parity_split g (m + 1)
  -- the two mixtures have the same total weight and the same probabilities
  have hrel : ∀ σ, ∑ j ∈ range ((m + 1 + 1) / 2), D (2 * j) * plProb (v (2 * j)) σ =
      ∑ j ∈ range ((m + 1) / 2), D (2 * j + 1) * plProb (v (2 * j + 1)) σ := by
    intro σ
    rw [← sub_eq_zero, ← split fun r => D r * plProb (v r) σ]
    obtain ⟨p, hp, he⟩ := pl_poly (o := (0 : Fin m)) (l := List.ofFn σ)
      (List.nodup_ofFn.2 σ.injective) (List.mem_ofFn.2 ⟨σ.symm 0, by simp⟩)
    rw [List.length_ofFn] at hp he
    rw [← alt_sum hp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← he _ (hu0 r), hprob]
    simp only [hD, hu]; ring
  have htot : ∑ j ∈ range ((m + 1 + 1) / 2), D (2 * j) =
      ∑ j ∈ range ((m + 1) / 2), D (2 * j + 1) := by
    rw [← sub_eq_zero, ← split D]
    have hp : (∏ j ∈ range (m - 1), (Polynomial.X + Polynomial.C ((j:ℝ) + 1))).natDegree < m := by
      refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
      simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
      omega
    rw [← alt_sum hp]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [hD, hu, Polynomial.eval_prod]
  set Z := ∑ j ∈ range ((m + 1 + 1) / 2), D (2 * j) with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun j hj => hD0 _ (by have := Finset.mem_range.1 hj; omega))
    ⟨0, Finset.mem_range.2 (by omega)⟩
  unfold Identifiable
  rw [not_not]
  refine ⟨(m + 1 + 1) / 2, (m + 1) / 2, fun j => v (2 * j), fun j => v (2 * j + 1),
    fun j => D (2 * j) / Z, fun j => D (2 * j + 1) / Z, by omega, by omega, by omega, by omega,
    fun r => hvp _, fun r => hvp _, ?_, fun r => div_pos (hD0 _ (by have := r.2; omega)) hZ0,
    fun r => div_pos (hD0 _ (by have := r.2; omega)) hZ0, ?_, ?_, fun σ => ?_⟩
  · rintro (r | r) (r' | r') e <;> have e' := hvinj e
    · congr 1; ext; omega
    · omega
    · omega
    · congr 1; ext; omega
  · rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => D (2 * j)), ← hZ, div_self hZ0.ne']
  · rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => D (2 * j + 1)), ← htot,
      div_self hZ0.ne']
  · simp only [div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← Finset.sum_div,
      Fin.sum_univ_eq_sum_range (fun j => D (2 * j) * plProb (v (2 * j)) σ),
      Fin.sum_univ_eq_sum_range (fun j => D (2 * j + 1) * plProb (v (2 * j + 1)) σ), hrel σ]

/-- **Exact threshold.** For at least two alternatives, mixtures of `k` Plackett–Luce models are
identifiable exactly when there are at least `2k` alternatives. -/
theorem identifiable_iff {k m : ℕ} (hm : 2 ≤ m) : Identifiable k m ↔ 2 * k ≤ m :=
  ⟨fun h => by by_contra hc; exact not_identifiable hm (not_le.1 hc) h, identifiable_of_le⟩

end PLMix
