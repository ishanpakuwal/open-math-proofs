import Mathlib

-- ===== LUDDefs =====
open Finset

/-!
# Acyclic unique sink orientations and the least-used-direction rule

Standard definitions. A vertex of the `d`-cube is a subset of the coordinate set `Fin d`;
`flipF v i` is the neighbour of `v` in direction `i`. An orientation is given by
`out v i`, meaning that the edge `{v, flipF v i}` is directed away from `v`.
-/

namespace LUD

variable {d : ℕ}

/-- The neighbour of `v` in direction `i`. -/
def flipF (v : Finset (Fin d)) (i : Fin d) : Finset (Fin d) := symmDiff v {i}

/-- Every edge gets exactly one direction. -/
def IsOrientation (out : Finset (Fin d) → Fin d → Prop) : Prop :=
  ∀ v i, out v i ↔ ¬ out (flipF v i) i

/-- Unique sink orientation: every face has exactly one sink. The face with base vertex `v`
and direction set `F` consists of the vertices `w` with `w Δ v ⊆ F`. -/
def IsUSO (out : Finset (Fin d) → Fin d → Prop) : Prop :=
  ∀ v F : Finset (Fin d), ∃! w, symmDiff w v ⊆ F ∧ ∀ i ∈ F, ¬ out w i

/-- A directed edge. -/
def Edge (out : Finset (Fin d) → Fin d → Prop) (u w : Finset (Fin d)) : Prop :=
  ∃ i, w = flipF u i ∧ out u i

/-- No directed cycle. -/
def IsAcyclic (out : Finset (Fin d) → Fin d → Prop) : Prop :=
  ∀ u, ¬ Relation.TransGen (Edge out) u u

/-- How often direction `i` was used in the first `t` steps. -/
def useCount (dir : ℕ → Fin d) (t : ℕ) (i : Fin d) : ℕ :=
  ((range t).filter (fun s => dir s = i)).card

/-- A Hamiltonian path `p 0, p 1, …, p (2^d - 1)` that follows the orientation and the
least-used-direction rule (ties broken in any way): at each step the direction taken is an
improving (outgoing) direction used least often so far among all improving directions. -/
structure IsLUDHamPath (out : Finset (Fin d) → Fin d → Prop) (p : ℕ → Finset (Fin d))
    (dir : ℕ → Fin d) : Prop where
  inj : ∀ s t, s < 2 ^ d → t < 2 ^ d → p s = p t → s = t
  step : ∀ t, t + 1 < 2 ^ d → p (t + 1) = flipF (p t) (dir t) ∧ out (p t) (dir t)
  lud : ∀ t, t + 1 < 2 ^ d → ∀ i, out (p t) i → useCount dir t (dir t) ≤ useCount dir t i

theorem flipF_flipF (v : Finset (Fin d)) (i : Fin d) : flipF (flipF v i) i = v := by
  simp [flipF, symmDiff_assoc]

/-! ## Reversing all edges in a set of directions keeps a USO -/

/-- Reverse every edge whose direction lies in `J`. -/
def revSet (out : Finset (Fin d) → Fin d → Prop) (J : Finset (Fin d)) :
    Finset (Fin d) → Fin d → Prop :=
  fun w i => if i ∈ J then out (flipF w i) i else out w i

theorem isOrientation_congr {o1 o2 : Finset (Fin d) → Fin d → Prop}
    (h : ∀ w i, o1 w i ↔ o2 w i) (h1 : IsOrientation o1) : IsOrientation o2 := by
  intro v i; rw [← h, ← h, h1]

theorem isUSO_congr {o1 o2 : Finset (Fin d) → Fin d → Prop}
    (h : ∀ w i, o1 w i ↔ o2 w i) (h1 : IsUSO o1) : IsUSO o2 := by
  intro v F
  obtain ⟨w, ⟨hw1, hw2⟩, hu⟩ := h1 v F
  refine ⟨w, ⟨hw1, fun i hi => by rw [← h]; exact hw2 i hi⟩, ?_⟩
  rintro w' ⟨h1', h2'⟩
  exact hu w' ⟨h1', fun i hi => by rw [h]; exact h2' i hi⟩

theorem symmDiff_flipF (w v : Finset (Fin d)) (j : Fin d) :
    symmDiff w (flipF v j) = symmDiff (symmDiff w v) {j} := by
  simp [flipF, symmDiff_assoc]

/-- Reversing the edges of one direction `j` keeps a USO. -/
theorem revSet_single (out : Finset (Fin d) → Fin d → Prop) (ho : IsOrientation out)
    (hu : IsUSO out) (j : Fin d) : IsOrientation (revSet out {j}) ∧ IsUSO (revSet out {j}) := by
  have hrj : ∀ w, revSet out {j} w j ↔ ¬ out w j := by
    intro w; simp only [revSet, Finset.mem_singleton, if_true]
    rw [ho (flipF w j) j, flipF_flipF]
  have hri : ∀ w i, i ≠ j → (revSet out {j} w i ↔ out w i) := by
    intro w i hij; simp [revSet, hij]
  constructor
  · intro v i
    by_cases hij : i = j
    · subst hij; rw [hrj, hrj, ho v i]
    · rw [hri v i hij, hri _ i hij, ho v i]
  · intro v F
    by_cases hjF : j ∉ F
    · obtain ⟨w, ⟨hw1, hw2⟩, hwu⟩ := hu v F
      refine ⟨w, ⟨hw1, fun i hi => ?_⟩, ?_⟩
      · rw [hri w i (by rintro rfl; exact hjF hi)]; exact hw2 i hi
      · rintro w' ⟨h1, h2⟩
        exact hwu w' ⟨h1, fun i hi => by
          have := h2 i hi; rwa [hri w' i (by rintro rfl; exact hjF hi)] at this⟩
    · push Not at hjF
      set F' := F.erase j with hF'
      obtain ⟨x0, ⟨h01, h02⟩, h0u⟩ := hu v F'
      obtain ⟨x1, ⟨h11, h12⟩, h1u⟩ := hu (flipF v j) F'
      obtain ⟨z, ⟨hz1, hz2⟩, hzu⟩ := hu v F
      -- membership in the two facets
      have facet : ∀ w, symmDiff w v ⊆ F →
          (j ∉ symmDiff w v ∧ symmDiff w v ⊆ F') ∨ (j ∈ symmDiff w v ∧ symmDiff w (flipF v j) ⊆ F') := by
        intro w hw
        by_cases hj : j ∈ symmDiff w v
        · right; refine ⟨hj, ?_⟩
          rw [symmDiff_flipF]; intro x hx
          rw [Finset.mem_symmDiff, Finset.mem_singleton] at hx
          rw [hF', Finset.mem_erase]
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h2, hw h1⟩
          · exact absurd (h1 ▸ hj) h2
        · left; refine ⟨hj, fun x hx => ?_⟩
          rw [hF', Finset.mem_erase]
          exact ⟨by rintro rfl; exact hj hx, hw hx⟩
      have inF0 : symmDiff x0 v ⊆ F := fun x hx => Finset.mem_of_mem_erase (h01 hx)
      have inF1 : symmDiff x1 v ⊆ F := by
        intro x hx
        have : symmDiff x1 v = symmDiff (symmDiff x1 (flipF v j)) {j} := by
          rw [symmDiff_flipF, symmDiff_assoc, symmDiff_self, symmDiff_bot]
        rw [this, Finset.mem_symmDiff, Finset.mem_singleton] at hx
        rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Finset.mem_of_mem_erase (h11 h1)
        · exact h1 ▸ hjF
      have j0 : j ∉ symmDiff x0 v := fun h => by have := h01 h; simp [hF'] at this
      have j1 : j ∈ symmDiff x1 v := by
        have h := h11
        by_contra hc
        have : j ∈ symmDiff x1 (flipF v j) := by
          rw [symmDiff_flipF, Finset.mem_symmDiff, Finset.mem_singleton]; right; exact ⟨rfl, hc⟩
        have := h this; simp [hF'] at this
      have x01 : x0 ≠ x1 := by rintro rfl; exact j0 j1
      -- the sinks of the facets are the only candidates
      have cand : ∀ w, symmDiff w v ⊆ F → (∀ i ∈ F', ¬ out w i) → w = x0 ∨ w = x1 := by
        intro w hw hs
        rcases facet w hw with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl (h0u w ⟨h, hs⟩)
        · exact Or.inr (h1u w ⟨h, hs⟩)
      have sinkF : ∀ w, symmDiff w v ⊆ F → (∀ i ∈ F', ¬ out w i) → ¬ out w j →
          ∀ i ∈ F, ¬ out w i := by
        intro w _ hs hj i hi
        by_cases hij : i = j
        · rw [hij]; exact hj
        · exact hs i (by rw [hF', Finset.mem_erase]; exact ⟨hij, hi⟩)
      -- not both facet sinks have the `j`-edge incoming
      have notboth : ¬ (¬ out x0 j ∧ ¬ out x1 j) := by
        rintro ⟨a, b⟩
        have e0 := hzu x0 ⟨inF0, sinkF x0 inF0 h02 a⟩
        have e1 := hzu x1 ⟨inF1, sinkF x1 inF1 h12 b⟩
        exact x01 (e0.trans e1.symm)
      have notnone : ¬ (out x0 j ∧ out x1 j) := by
        rintro ⟨a, b⟩
        rcases cand z hz1 (fun i hi => hz2 i (Finset.mem_of_mem_erase hi)) with h | h
        · exact hz2 j hjF (h ▸ a)
        · exact hz2 j hjF (h ▸ b)
      have sinkR : ∀ w, symmDiff w v ⊆ F → (∀ i ∈ F', ¬ out w i) → out w j →
          ∀ i ∈ F, ¬ revSet out {j} w i := by
        intro w _ hs hj i hi
        by_cases hij : i = j
        · rw [hij, hrj]; exact not_not.mpr hj
        · rw [hri w i hij]; exact hs i (by rw [hF', Finset.mem_erase]; exact ⟨hij, hi⟩)
      have uniqR : ∀ w, symmDiff w v ⊆ F → (∀ i ∈ F, ¬ revSet out {j} w i) →
          (w = x0 ∨ w = x1) ∧ out w j := by
        intro w hw hs
        have hs' : ∀ i ∈ F', ¬ out w i := by
          intro i hi
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          have := hs i (Finset.mem_of_mem_erase hi); rwa [hri w i hij] at this
        refine ⟨cand w hw hs', ?_⟩
        have := hs j hjF; rw [hrj] at this; exact not_not.mp this
      by_cases ha : out x0 j
      · refine ⟨x0, ⟨inF0, sinkR x0 inF0 h02 ha⟩, ?_⟩
        rintro w hw
        obtain ⟨h | h, hj⟩ := uniqR w hw.1 hw.2
        · exact h
        · exact absurd ⟨ha, h ▸ hj⟩ notnone
      · have hb : out x1 j := by by_contra hb; exact notboth ⟨ha, hb⟩
        refine ⟨x1, ⟨inF1, sinkR x1 inF1 h12 hb⟩, ?_⟩
        rintro w hw
        obtain ⟨h | h, hj⟩ := uniqR w hw.1 hw.2
        · exact absurd (h ▸ hj) ha
        · exact h

theorem revSet_insert (out : Finset (Fin d) → Fin d → Prop) (J : Finset (Fin d)) (j : Fin d)
    (hj : j ∉ J) (w : Finset (Fin d)) (i : Fin d) :
    revSet out (insert j J) w i ↔ revSet (revSet out J) {j} w i := by
  by_cases hij : i = j
  · subst hij; simp [revSet, hj]
  · simp [revSet, hij]

theorem revSet_uso (out : Finset (Fin d) → Fin d → Prop) (ho : IsOrientation out)
    (hu : IsUSO out) (J : Finset (Fin d)) : IsOrientation (revSet out J) ∧ IsUSO (revSet out J) := by
  induction J using Finset.induction_on with
  | empty =>
    have h : ∀ w i, out w i ↔ revSet out ∅ w i := by intro w i; simp [revSet]
    exact ⟨isOrientation_congr h ho, isUSO_congr h hu⟩
  | insert j J hj ih =>
    obtain ⟨h1, h2⟩ := revSet_single _ ih.1 ih.2 j
    have h : ∀ w i, revSet (revSet out J) {j} w i ↔ revSet out (insert j J) w i :=
      fun w i => (revSet_insert out J j hj w i).symm
    exact ⟨isOrientation_congr h h1, isUSO_congr h h2⟩

/-- In a USO every face has at most one source. -/
theorem uso_unique_source (out : Finset (Fin d) → Fin d → Prop) (ho : IsOrientation out)
    (hu : IsUSO out) (v F w1 w2 : Finset (Fin d)) (h1 : symmDiff w1 v ⊆ F)
    (h2 : symmDiff w2 v ⊆ F) (s1 : ∀ i ∈ F, out w1 i) (s2 : ∀ i ∈ F, out w2 i) : w1 = w2 := by
  obtain ⟨_, hU⟩ := revSet_uso out ho hu F
  have key : ∀ w, (∀ i ∈ F, out w i) → ∀ i ∈ F, ¬ revSet out F w i := by
    intro w hw i hi
    simp only [revSet, hi, if_true]
    rw [ho (flipF w i) i, flipF_flipF, not_not]; exact hw i hi
  obtain ⟨z, _, hz⟩ := hU v F
  exact (hz w1 ⟨h1, key w1 s1⟩).trans (hz w2 ⟨h2, key w2 s2⟩).symm

end LUD

-- ===== LUDCore =====

open Finset

namespace LUD

/-- Flip coordinate `j` of the vertex `v` (a subset of the coordinates). -/
def fl (v : Finset ℕ) (j : ℕ) : Finset ℕ := symmDiff v {j}

/-- Number of steps before time `t` that used direction `j`. -/
def cnt (c : ℕ → ℕ) (t j : ℕ) : ℕ := ((range t).filter (fun s => c s = j)).card

theorem cnt_succ (c : ℕ → ℕ) (t j : ℕ) :
    cnt c (t + 1) j = cnt c t j + if c t = j then 1 else 0 := by
  unfold cnt
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem cnt_zero (c : ℕ → ℕ) (j : ℕ) : cnt c 0 j = 0 := by simp [cnt]

/-- The combinatorial core: what a least-used-direction Hamiltonian path on an acyclic
unique sink orientation of the `(n+1)`-cube gives, after relabelling. -/
structure Core (n : ℕ) (q : ℕ → Finset ℕ) (c : ℕ → ℕ) : Prop where
  big : 4 * n + 4 < 2 ^ (n + 1)
  step : ∀ t, t + 1 < 2 ^ (n + 1) → c t ≤ n ∧ q (t + 1) = fl (q t) (c t)
  fresh : ∀ t, t + 1 < 2 ^ (n + 1) → ∀ s ≤ t, q s ≠ q (t + 1)
  lud : ∀ t, t + 1 < 2 ^ (n + 1) → ∀ k ≤ n, (∀ s ≤ t, q s ≠ fl (q t) k) →
    cnt c t (c t) ≤ cnt c t k
  twosrc : ∀ s t, s < t → t < 2 ^ (n + 1) →
    (∀ y ∈ symmDiff (q s) (q t), ∀ r ≤ s, q r ≠ fl (q s) y) →
    ∃ y ∈ symmDiff (q s) (q t), ∃ r ≤ t, q r = fl (q t) y
  init0 : q 0 = ∅
  initc : ∀ t ≤ n, c t = t

syntax "probe" ident "[" term,* "]" : tactic
macro_rules
  | `(tactic| probe $h [$ts,*]) => do
    let mut tac ← `(tactic| skip)
    for t in ts.getElems do
      tac ← `(tactic| ($tac; all_goals (have hp := congrArg (fun s : Finset ℕ => ($t) ∈ s) $h; simp only [fl, Finset.mem_range, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase, Finset.mem_symmDiff, Finset.notMem_empty, eq_iff_iff, true_or, or_true, not_true_eq_false, and_false, false_or, or_false, true_and, and_true, not_false_eq_true, false_and, not_or, true_iff, iff_true, false_iff, iff_false, not_not, not_lt, not_le] at hp)))
    `(tactic| ($tac; all_goals (first | grind | omega)))

variable {n : ℕ} {q : ℕ → Finset ℕ} {c : ℕ → ℕ}

/-- The key choice lemma: the step direction is an improving direction whose count is at
most that of any improving direction `k0`. -/
theorem choose (C : Core n q c) (t : ℕ) (ht : t + 1 < 2 ^ (n + 1)) (k0 : ℕ) (hk0 : k0 ≤ n)
    (hk0i : ∀ s ≤ t, q s ≠ fl (q t) k0) (P : ℕ → Prop)
    (H : ∀ j ≤ n, (∀ s ≤ t, q s ≠ fl (q t) j) → cnt c t j ≤ cnt c t k0 →
      q (t + 1) = fl (q t) j → P j) : P (c t) := by
  obtain ⟨hc, hq⟩ := C.step t ht
  refine H _ hc ?_ (C.lud t ht k0 hk0 hk0i) hq
  intro s hs h
  exact C.fresh t ht s hs (h.trans hq.symm)

/-- Rejection by the starting vertex (the global source). -/
theorem rej0 (C : Core n q c) (t : ℕ) (ht : t + 1 < 2 ^ (n + 1)) (W : Finset ℕ)
    (hW : q (t + 1) = W) (hv : ∀ y ∈ W, ∀ r ≤ t, q r ≠ W.erase y) : False := by
  obtain ⟨y, hy, r, hr, h⟩ := C.twosrc 0 (t + 1) (by omega) ht (by
    intro y _ r hr h
    have : r = 0 := by omega
    subst this
    rw [C.init0] at h
    have := congrArg (fun s : Finset ℕ => y ∈ s) h
    simp [fl, Finset.mem_symmDiff] at this)
  rw [C.init0, hW] at hy
  have he : symmDiff (∅ : Finset ℕ) W = W := by ext x; simp [Finset.mem_symmDiff]
  rw [he] at hy
  have hfl : fl W y = W.erase y := by
    ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact ⟨h2, h1⟩; exact absurd (h1 ▸ hy) h2]
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩
  rw [hW, hfl] at h
  rcases Nat.lt_or_ge r (t + 1) with hr' | hr'
  · exact hv y hy r (by omega) h
  · have : r = t + 1 := by omega
    subst this
    rw [hW] at h
    have := congrArg (fun s : Finset ℕ => y ∈ s) h
    simp [hy] at this

/-- Phase A: the first `n+1` steps go up along the coordinates in order. -/
theorem phaseA (C : Core n q c) : ∀ t ≤ n + 1, q t = range t := by
  intro t
  induction t with
  | zero => intro _; simp [C.init0]
  | succ t ih =>
    intro ht
    have hN : t + 1 < 2 ^ (n + 1) := by have := C.big; omega
    obtain ⟨_, hq⟩ := C.step t hN
    rw [hq, ih (by omega), C.initc t (by omega)]
    ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_range, Finset.mem_singleton]; omega


theorem cntA (C : Core n q c) : ∀ t ≤ n + 1, ∀ j, cnt c t j = if j < t then 1 else 0 := by
  intro t
  induction t with
  | zero => intro _ j; simp [cnt_zero]
  | succ t ih =>
    intro ht j
    rw [cnt_succ, ih (by omega), C.initc t (by omega)]
    split_ifs <;> omega

theorem B_rejA (n m j a y : ℕ) (hm : m + 1 ≤ n) (hj : j < n - m - 1)
    (hy : y ∈ fl (insert n (range (n - m))) j)
    (h : range a = (fl (insert n (range (n - m))) j).erase y) : False := by
  simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range, Finset.mem_singleton] at hy
  probe h [n, j, n - m - 1, n - m - 2]
theorem B_rejB (n m j a y : ℕ) (hm : m + 1 ≤ n) (ha : a ≤ m) (hj : j < n - m - 1)
    (hy : y ∈ fl (insert n (range (n - m))) j)
    (h : insert n (range (n - a)) = (fl (insert n (range (n - m))) j).erase y) : False := by
  simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range, Finset.mem_singleton] at hy
  probe h [n, j, n - m - 1, n - m - 2, n - a, n - a - 1]
theorem B_impA (n m a : ℕ) (hm : m + 1 ≤ n) (ha : a ≤ n + 1)
    (h : range a = fl (insert n (range (n - m))) (n - m - 1)) : False := by
  probe h [n, n - m - 1]
theorem B_impB (n m a : ℕ) (hm : m + 1 ≤ n) (ha : a ≤ m)
    (h : insert n (range (n - a)) = fl (insert n (range (n - m))) (n - m - 1)) : False := by
  probe h [n - m - 1, n - a, n - a - 1, n - m - 2]

/-- Phase B: back down, removing `n-1, n-2, …, 0`. -/
theorem phaseB (C : Core n q c) (hn : 6 ≤ n) : ∀ m ≤ n,
    (∀ m' ≤ m, q (n + 1 + m') = insert n (range (n - m'))) ∧
    (∀ j ≤ n, cnt c (n + 1 + m) j = if j = n then 1 else if n - m ≤ j then 2 else 1) := by
  have hA := phaseA C
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun m' hm' => ?_, fun j hj => ?_⟩
    · have : m' = 0 := by omega
      subst this
      rw [show n + 1 + 0 = n + 1 by ring, hA (n + 1) le_rfl]
      ext x; simp only [Finset.mem_insert, Finset.mem_range]; omega
    · rw [show n + 1 + 0 = n + 1 by ring, cntA C (n + 1) le_rfl]
      split_ifs <;> omega
  | succ m ih =>
    intro hm
    obtain ⟨hq, hc⟩ := ih (by omega)
    set t := n + 1 + m with ht_def
    have hN : t + 1 < 2 ^ (n + 1) := by have := C.big; omega
    have hv : q t = insert n (range (n - m)) := hq m le_rfl
    -- visited vertices up to time t
    have hvis : ∀ r ≤ t, (∃ a ≤ n + 1, q r = range a) ∨
        (∃ a ≤ m, q r = insert n (range (n - a))) := by
      intro r hr
      rcases Nat.lt_or_ge r (n + 1) with h | h
      · exact Or.inl ⟨r, by omega, hA r (by omega)⟩
      · refine Or.inr ⟨r - (n + 1), by omega, ?_⟩
        rw [← hq (r - (n + 1)) (by omega)]; congr 1; omega
    have key : c t = n - m - 1 := by
      refine choose C t hN (n - m - 1) (by omega) ?_ (fun j => j = n - m - 1) ?_
      · intro s hs h
        rw [hv] at h
        rcases hvis s hs with ⟨a, ha, h'⟩ | ⟨a, ha, h'⟩ <;> rw [h'] at h
        · exact B_impA n m a hm ha h
        · exact B_impB n m a hm ha h
      · intro j hj hji hjc hqj
        rw [hc j hj, hc (n - m - 1) (by omega)] at hjc
        by_contra hne
        rcases Nat.lt_or_ge j (n - m - 1) with hlt | hge
        · -- rejected by the starting vertex
          refine rej0 C t hN _ hqj ?_
          intro y hy r hr h
          rw [hv] at hy h
          rcases hvis r hr with ⟨a, ha, h'⟩ | ⟨a, ha, h'⟩ <;> rw [h'] at h
          · exact B_rejA n m j a y hm hlt hy h
          · exact B_rejB n m j a y hm ha hlt hy h
        · rcases Nat.lt_or_ge j n with hjn | hjn
          · split_ifs at hjc <;> omega
          · have hjn' : j = n := by omega
            rw [hjn'] at hqj hji
            exact hji (n - m) (by omega) (by
              rw [hv, hA (n - m) (by omega)]
              ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
                Finset.mem_singleton]; omega)
    obtain ⟨_, hq1⟩ := C.step t hN
    refine ⟨fun m' hm' => ?_, fun j hj => ?_⟩
    · rcases Nat.lt_or_ge m' (m + 1) with h | h
      · exact hq m' (by omega)
      · have : m' = m + 1 := by omega
        subst this
        rw [show n + 1 + (m + 1) = t + 1 by omega, hq1, hv, key]
        ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
          Finset.mem_singleton]; omega
    · rw [show n + 1 + (m + 1) = t + 1 by omega, cnt_succ, hc j hj, key]
      split_ifs <;> omega

end LUD

-- ===== LUDTrunk =====
open Finset
namespace LUD
variable {n : ℕ} {q : ℕ → Finset ℕ} {c : ℕ → ℕ}

theorem rejW (C : Core n q c) (s t : ℕ) (hs : s ≤ t) (ht : t + 1 < 2 ^ (n + 1)) (W : Finset ℕ)
    (hW : q (t + 1) = W)
    (hsrc : ∀ y ∈ symmDiff (q s) W, ∀ r ≤ s, q r ≠ fl (q s) y)
    (hv : ∀ y ∈ symmDiff (q s) W, ∀ r ≤ t, q r ≠ fl W y) : False := by
  obtain ⟨y, hy, r, hr, h⟩ := C.twosrc s (t + 1) (by omega) ht (by rw [hW]; exact hsrc)
  rw [hW] at hy h
  rcases Nat.lt_or_ge r (t + 1) with hr' | hr'
  · exact hv y hy r (by omega) h
  · have : r = t + 1 := by omega
    subst this
    rw [hW] at h
    have := congrArg (fun s : Finset ℕ => y ∈ s) h
    simp [fl, Finset.mem_symmDiff] at this

/-- All the vertex families that occur in the search tree. -/
def Vis (n K1 K2 l5 h5 l6 h6 l7 h7 : ℕ) (X : Finset ℕ) : Prop :=
  (∃ a ≤ n + 1, X = range a) ∨ (∃ b ≤ n, X = insert n (range b)) ∨
  (∃ k, 1 ≤ k ∧ k ≤ K1 ∧ X = Icc 1 k) ∨ (∃ k, 1 ≤ k ∧ k ≤ K2 ∧ X = insert n (Icc 1 k)) ∨
  (∃ k, l5 ≤ k ∧ k ≤ h5 ∧ X = insert (n - 1) (insert n (Icc 1 k))) ∨
  (∃ k, l6 ≤ k ∧ k ≤ h6 ∧ X = insert (n - 1) (insert n (range k))) ∨
  (∃ k, l7 ≤ k ∧ k ≤ h7 ∧ X = insert (n - 1) (range k))

theorem Vis.mono {n K1 K2 l5 h5 l6 h6 l7 h7 K1' K2' l5' h5' l6' h6' l7' h7' : ℕ} {X : Finset ℕ}
    (h : Vis n K1 K2 l5 h5 l6 h6 l7 h7 X) (e1 : K1 ≤ K1') (e2 : K2 ≤ K2')
    (e3 : h5 < l5 ∨ (l5' ≤ l5 ∧ h5 ≤ h5')) (e4 : h6 < l6 ∨ (l6' ≤ l6 ∧ h6 ≤ h6'))
    (e5 : h7 < l7 ∨ (l7' ≤ l7 ∧ h7 ≤ h7')) :
    Vis n K1' K2' l5' h5' l6' h6' l7' h7' X := by
  rcases h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩ | ⟨a, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩ |
    ⟨a, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩
  · exact Or.inl ⟨a, h1, h2⟩
  · exact Or.inr (Or.inl ⟨a, h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, h1, by omega, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, h1, by omega, h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, by omega, by omega, h3⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, by omega, by omega, h3⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, by omega, by omega, h3⟩)))))

syntax "probe0" ident "[" term,* "]" : tactic
macro_rules
  | `(tactic| probe0 $h [$ts,*]) => do
    let mut tac ← `(tactic| skip)
    for t in ts.getElems do
      tac ← `(tactic| ($tac; all_goals (have hp := congrArg (fun s : Finset ℕ => ($t) ∈ s) $h; simp only [fl, Finset.mem_range, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase, Finset.mem_symmDiff, Finset.notMem_empty, eq_iff_iff, true_or, or_true, not_true_eq_false, and_false, false_or, or_false, true_and, and_true, not_false_eq_true, false_and, not_or, true_iff, iff_true, false_iff, iff_false, not_not, not_lt, not_le] at hp)))
    `(tactic| $tac)

syntax "novis" ident "[" term,* "]" : tactic
macro_rules
  | `(tactic| novis $h [$ts,*]) =>
    `(tactic| (rcases $h:ident with ⟨a, ha1, h⟩ | ⟨a, ha1, h⟩ | ⟨a, ha1, ha2, h⟩ | ⟨a, ha1, ha2, h⟩ |
        ⟨a, ha1, ha2, h⟩ | ⟨a, ha1, ha2, h⟩ | ⟨a, ha1, ha2, h⟩ <;> probe h [$ts,*, a, a - 1]))


theorem notvis {t K1 K2 l5 h5 l6 h6 l7 h7 : ℕ} {X : Finset ℕ}
    (hvis : ∀ r ≤ t, Vis n K1 K2 l5 h5 l6 h6 l7 h7 (q r))
    (h : ¬ Vis n K1 K2 l5 h5 l6 h6 l7 h7 X) : ∀ s ≤ t, q s ≠ X := by
  intro s hs e; exact h (e ▸ hvis s hs)

/-- Rejection by a vertex `range (x+1)` of the first phase. -/
theorem rejPre (C : Core n q c) (t x : ℕ) (hx : x ≤ n) (hxt : x + 1 ≤ t)
    (ht : t + 1 < 2 ^ (n + 1)) (W : Finset ℕ) (hW : q (t + 1) = W) (hxW : x ∈ W)
    (hv : ∀ y ∈ symmDiff (range (x + 1)) W, ∀ r ≤ t, q r ≠ fl W y) : False := by
  have hA := phaseA C
  refine rejW C (x + 1) t hxt ht W hW ?_ (by rw [hA (x + 1) (by omega)]; exact hv)
  rw [hA (x + 1) (by omega)]
  intro y hy r hr h
  rw [hA r (by omega)] at h
  have hyx : y ≠ x := by
    rintro rfl; simp [Finset.mem_symmDiff, hxW] at hy
  probe h [x, y]

/-- Rejection by the vertex `{n}`, visited at time `2n+1`. -/
theorem rejN (C : Core n q c) (hn : 6 ≤ n) (t : ℕ) (hxt : 2 * n + 1 ≤ t)
    (ht : t + 1 < 2 ^ (n + 1)) (W : Finset ℕ) (hW : q (t + 1) = W) (hnW : n ∈ W) (h0W : 0 ∉ W)
    (hv : ∀ y ∈ symmDiff {n} W, ∀ r ≤ t, q r ≠ fl W y) : False := by
  have hA := phaseA C
  have hB := (phaseB C hn n le_rfl).1
  have hq : q (2 * n + 1) = {n} := by
    rw [show 2 * n + 1 = n + 1 + n by ring, hB n le_rfl]; simp
  refine rejW C (2 * n + 1) t hxt ht W hW ?_ (by rw [hq]; exact hv)
  rw [hq]
  intro y hy r hr h
  have hyn : y ≠ n := by rintro rfl; simp [Finset.mem_symmDiff, hnW] at hy
  have hy0 : y ≠ 0 := by rintro rfl; simp [Finset.mem_symmDiff, h0W] at hy; omega
  rcases Nat.lt_or_ge r (n + 1) with h1 | h1
  · rw [hA r (by omega)] at h
    probe h [0, n, y, 1]
  · rw [show r = n + 1 + (r - (n + 1)) by omega, hB (r - (n + 1)) (by omega)] at h
    probe h [0, y, n]

/-- Everything visited up to time `2n+1`. -/
theorem visB (C : Core n q c) (hn : 6 ≤ n) : ∀ r ≤ 2 * n + 1, Vis n 0 0 1 0 1 0 1 0 (q r) := by
  intro r hr
  rcases Nat.lt_or_ge r (n + 1) with h1 | h1
  · exact Or.inl ⟨r, by omega, phaseA C r (by omega)⟩
  · refine Or.inr (Or.inl ⟨n - (r - (n + 1)), by omega, ?_⟩)
    rw [show r = n + 1 + (r - (n + 1)) by omega, (phaseB C hn n le_rfl).1 _ (by omega)]
    congr 2; omega

syntax "hvtac" ident "[" term,* "]" : tactic
macro_rules
  | `(tactic| hvtac $hv [$ts,*]) =>
    `(tactic| (intro y hy r hr h; have hX := $hv r (by omega); rw [h] at hX; simp only [fl, Finset.mem_symmDiff, Finset.mem_range, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, not_or, not_and, not_lt, not_le] at hy; novis hX [$ts,*, y]))

theorem fl_eq_iff_mem (W : Finset ℕ) (j : ℕ) : j ∈ fl W j ↔ j ∉ W := by
  simp [fl, Finset.mem_symmDiff]

theorem cntB (C : Core n q c) (hn : 6 ≤ n) :
    ∀ j ≤ n, cnt c (2 * n + 1) j = if j = n then 1 else 2 := by
  intro j hj
  rw [show 2 * n + 1 = n + 1 + n by ring, (phaseB C hn n le_rfl).2 j hj]
  split_ifs <;> omega

theorem qB (C : Core n q c) (hn : 6 ≤ n) (m : ℕ) (hm : m ≤ n) :
    q (n + 1 + m) = insert n (range (n - m)) := (phaseB C hn n le_rfl).1 m hm

/-- The trunk after the second phase. -/
theorem trunk (C : Core n q c) (hn : 6 ≤ n) :
    q (2 * n + 2) = {1, n} ∧ q (2 * n + 3) = {1} ∧ q (2 * n + 4) = {1, 2} ∧
    (∀ j ≤ n, cnt c (2 * n + 4) j = if j = 1 ∨ j = 2 then 3 else 2) ∧
    (∀ r ≤ 2 * n + 4, Vis n 2 1 1 0 1 0 1 0 (q r)) ∧ (c (2 * n + 4) = 3 ∨ c (2 * n + 4) = n) := by
  have hA := phaseA C
  have hvB := visB C hn
  have hc0 := cntB C hn
  have big := C.big
  have hq0 : q (2 * n + 1) = {n} := by
    rw [show 2 * n + 1 = n + 1 + n by ring, qB C hn n le_rfl]; simp
  -- step 1
  have k1 : c (2 * n + 1) = 1 := by
    refine choose C _ (by omega) 1 (by omega) (notvis hvB ?_) (fun j => j = 1) ?_
    · rw [hq0]; intro hX; novis hX [0, 1, n]
    · intro j hj hji hjc hqj
      rw [hq0] at hji hqj
      by_contra hne
      rcases Nat.lt_or_ge j 2 with h1 | h1
      · have : j = 0 := by omega
        subst this
        apply hji (2 * n) (by omega)
        rw [show 2 * n = n + 1 + (n - 1) by omega, qB C hn _ (by omega)]
        ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
          Finset.mem_singleton]; omega
      · rcases Nat.lt_or_ge j n with h2 | h2
        · refine rejPre C _ j (by omega) (by omega) (by omega) _ hqj
            (by simp [fl, Finset.mem_symmDiff]; omega) ?_
          hvtac hvB [0, 1, 2, j, n, n - 1]
        · rw [show j = n by omega] at hji
          apply hji 0 (by omega)
          rw [C.init0]; ext x; simp [fl, Finset.mem_symmDiff]
  obtain ⟨_, hq1⟩ := C.step (2 * n + 1) (by omega)
  rw [k1, hq0] at hq1
  have hq1' : q (2 * n + 2) = {1, n} := by
    rw [hq1]; ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert,
      Finset.mem_singleton]; omega
  have hv1 : ∀ r ≤ 2 * n + 2, Vis n 0 1 1 0 1 0 1 0 (q r) := by
    intro r hr
    rcases Nat.lt_or_ge r (2 * n + 2) with h | h
    · exact (hvB r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
    · have : r = 2 * n + 2 := by omega
      subst this; rw [hq1']
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨1, le_rfl, le_rfl, ?_⟩)))
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hc1 : ∀ j ≤ n, cnt c (2 * n + 2) j = if j = 1 then 3 else if j = n then 1 else 2 := by
    intro j hj; rw [cnt_succ, hc0 j hj, k1]; split_ifs <;> omega
  -- step 2
  have k2 : c (2 * n + 2) = n := by
    refine choose C _ (by omega) n le_rfl (notvis hv1 ?_) (fun j => j = n) ?_
    · rw [hq1']; intro hX; novis hX [0, 1, n]
    · intro j hj hji hjc hqj
      rw [hc1 j hj, hc1 n le_rfl] at hjc
      split_ifs at hjc <;> omega
  obtain ⟨_, hq2⟩ := C.step (2 * n + 2) (by omega)
  rw [k2, hq1'] at hq2
  have hq2' : q (2 * n + 3) = {1} := by
    rw [hq2]; ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert,
      Finset.mem_singleton]; omega
  have hv2 : ∀ r ≤ 2 * n + 3, Vis n 1 1 1 0 1 0 1 0 (q r) := by
    intro r hr
    rcases Nat.lt_or_ge r (2 * n + 3) with h | h
    · exact (hv1 r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
    · have : r = 2 * n + 3 := by omega
      subst this; rw [hq2']
      exact Or.inr (Or.inr (Or.inl ⟨1, le_rfl, le_rfl, by simp [Finset.Icc_self]⟩))
  have hc2 : ∀ j ≤ n, cnt c (2 * n + 3) j = if j = 1 then 3 else 2 := by
    intro j hj; rw [cnt_succ, hc1 j hj, k2]; split_ifs <;> omega
  -- step 3
  have k3 : c (2 * n + 3) = 2 := by
    refine choose C _ (by omega) 2 (by omega) (notvis hv2 ?_) (fun j => j = 2) ?_
    · rw [hq2']; intro hX; novis hX [0, 1, 2, n]
    · intro j hj hji hjc hqj
      rw [hq2'] at hji hqj
      rw [hc2 j hj, hc2 2 (by omega)] at hjc
      by_contra hne
      rcases Nat.lt_or_ge j 3 with h1 | h1
      · interval_cases j
        · apply hji 2 (by omega)
          rw [hA 2 (by omega)]; ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_range,
            Finset.mem_singleton]; omega
        · simp at hjc
        · exact hne rfl
      · rcases Nat.lt_or_ge j n with h2 | h2
        · refine rejPre C _ j (by omega) (by omega) (by omega) _ hqj
            (by simp [fl, Finset.mem_symmDiff]; omega) ?_
          hvtac hv2 [0, 1, 2, j, n, n - 1]
        · rw [show j = n by omega] at hji
          apply hji (2 * n + 2) (by omega)
          rw [hq1']; ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_singleton,
            Finset.mem_insert]; omega
  obtain ⟨_, hq3⟩ := C.step (2 * n + 3) (by omega)
  rw [k3, hq2'] at hq3
  have hq3' : q (2 * n + 4) = {1, 2} := by
    rw [hq3]; ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert,
      Finset.mem_singleton]; omega
  have hv3 : ∀ r ≤ 2 * n + 4, Vis n 2 1 1 0 1 0 1 0 (q r) := by
    intro r hr
    rcases Nat.lt_or_ge r (2 * n + 4) with h | h
    · exact (hv2 r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
    · have : r = 2 * n + 4 := by omega
      subst this; rw [hq3']
      refine Or.inr (Or.inr (Or.inl ⟨2, by omega, le_rfl, ?_⟩))
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hc3 : ∀ j ≤ n, cnt c (2 * n + 4) j = if j = 1 ∨ j = 2 then 3 else 2 := by
    intro j hj; rw [cnt_succ, hc2 j hj, k3]; split_ifs <;> omega
  refine ⟨hq1', hq2', hq3', hc3, hv3, ?_⟩
  -- step 4: the branch point
  refine choose C _ (by omega) 3 (by omega) (notvis hv3 ?_) (fun j => j = 3 ∨ j = n) ?_
  · rw [hq3']; intro hX; novis hX [0, 1, 2, 3, n]
  · intro j hj hji hjc hqj
    rw [hq3'] at hji hqj
    rw [hc3 j hj, hc3 3 (by omega)] at hjc
    by_contra hne
    rcases Nat.lt_or_ge j 4 with h1 | h1
    · interval_cases j
      · apply hji 3 (by omega)
        rw [hA 3 (by omega)]; ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_singleton,
          Finset.mem_insert, Finset.mem_range]; omega
      · simp at hjc
      · simp at hjc
      · exact hne (Or.inl rfl)
    · refine rejPre C _ j (by omega) (by omega) (by omega) _ hqj
        (by simp [fl, Finset.mem_symmDiff]; omega) ?_
      hvtac hv3 [0, 1, 2, 3, j, n, n - 1]

end LUD

-- ===== LUDBranch =====
open Finset
namespace LUD
variable {n : ℕ} {q : ℕ → Finset ℕ} {c : ℕ → ℕ}

/-- A node of the first branch: at `[1,k]` the path must add `k+1 < n`. -/
theorem nodeI (C : Core n q c) (hn : 6 ≤ n) (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ n - 1)
    (hq : q (2 * n + 2 + k) = Icc 1 k)
    (hc : ∀ j ≤ n, cnt c (2 * n + 2 + k) j = if 1 ≤ j ∧ j ≤ k then 3 else 2)
    (hv : ∀ r ≤ 2 * n + 2 + k, Vis n k 1 1 0 1 0 1 0 (q r)) :
    c (2 * n + 2 + k) = k + 1 ∧ k + 1 < n := by
  have big := C.big
  have hA := phaseA C
  refine choose C _ (by omega) n le_rfl (notvis hv ?_) (fun j => j = k + 1 ∧ k + 1 < n) ?_
  · rw [hq]; intro hX; novis hX [0, 1, 2, 3, k, n]
  · intro j hj hji hjc hqj
    rw [hq] at hji hqj
    rw [hc j hj, hc n le_rfl] at hjc
    by_contra hne
    rcases Nat.lt_or_ge j 1 with h1 | h1
    · apply hji (k + 1) (by omega)
      rw [hA (k + 1) (by omega), show j = 0 by omega]
      ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_range, Finset.mem_Icc,
        Finset.mem_singleton]; omega
    · rcases Nat.lt_or_ge k j with h2 | h2
      · rcases Nat.lt_or_ge j n with h3 | h3
        · have h4 : k + 2 ≤ j := by omega
          refine rejPre C _ j (by omega) (by omega) (by omega) _ hqj
            (by simp [fl, Finset.mem_symmDiff]; omega) ?_
          hvtac hv [0, 1, 2, 3, k, k + 1, j, n, n - 1]
        · rw [show j = n by omega] at hqj
          refine rejN C hn _ (by omega) (by omega) _ hqj
            (by simp [fl, Finset.mem_symmDiff]; omega) (by simp [fl, Finset.mem_symmDiff]; omega) ?_
          hvtac hv [0, 1, 2, 3, k, n]
      · split_ifs at hjc <;> omega

theorem branchI (C : Core n q c) (hn : 6 ≤ n) (h3 : c (2 * n + 4) = 3) : False := by
  have big := C.big
  obtain ⟨_, _, hq4, hc4, hv4, _⟩ := trunk C hn
  have S : ∀ k, 2 ≤ k → k ≤ n - 1 → q (2 * n + 2 + k) = Icc 1 k ∧
      (∀ j ≤ n, cnt c (2 * n + 2 + k) j = if 1 ≤ j ∧ j ≤ k then 3 else 2) ∧
      (∀ r ≤ 2 * n + 2 + k, Vis n k 1 1 0 1 0 1 0 (q r)) := by
    intro k hk2
    induction k, hk2 using Nat.le_induction with
    | base =>
      intro _
      refine ⟨?_, ?_, hv4⟩
      · rw [hq4]; ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        omega
      · intro j hj; rw [hc4 j hj]; split_ifs <;> omega
    | succ k hk2 ih =>
      intro hk
      obtain ⟨hq, hc, hv⟩ := ih (by omega)
      have key : c (2 * n + 2 + k) = k + 1 := by
        rcases Nat.lt_or_ge k 3 with h | h
        · rw [show k = 2 by omega]; exact h3
        · exact (nodeI C hn k h (by omega) hq hc hv).1
      obtain ⟨_, hs⟩ := C.step (2 * n + 2 + k) (by omega)
      rw [key, hq] at hs
      have hq' : q (2 * n + 2 + (k + 1)) = Icc 1 (k + 1) := by
        rw [show 2 * n + 2 + (k + 1) = 2 * n + 2 + k + 1 by ring, hs]
        ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_Icc, Finset.mem_singleton]; omega
      refine ⟨hq', ?_, ?_⟩
      · intro j hj
        rw [show 2 * n + 2 + (k + 1) = 2 * n + 2 + k + 1 by ring, cnt_succ, hc j hj, key]
        split_ifs <;> omega
      · intro r hr
        rcases Nat.lt_or_ge r (2 * n + 2 + (k + 1)) with h | h
        · exact (hv r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [show r = 2 * n + 2 + (k + 1) by omega, hq']
          exact Or.inr (Or.inr (Or.inl ⟨k + 1, by omega, le_rfl, rfl⟩))
  obtain ⟨hq, hc, hv⟩ := S (n - 1) (by omega) le_rfl
  have := (nodeI C hn (n - 1) (by omega) le_rfl hq hc hv).2
  omega

/-- A node of the second branch: at `[1,k] ∪ {n}` the path must add `k+1`. -/
theorem nodeII (C : Core n q c) (hn : 6 ≤ n) (k : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ n - 2)
    (hq : q (2 * n + 3 + k) = insert n (Icc 1 k))
    (hc : ∀ j ≤ n, cnt c (2 * n + 3 + k) j = if (1 ≤ j ∧ j ≤ k) ∨ j = n then 3 else 2)
    (hv : ∀ r ≤ 2 * n + 3 + k, Vis n 2 k 1 0 1 0 1 0 (q r)) :
    c (2 * n + 3 + k) = k + 1 := by
  have big := C.big
  refine choose C _ (by omega) (k + 1) (by omega) (notvis hv ?_) (fun j => j = k + 1) ?_
  · rw [hq]; intro hX; novis hX [0, 1, 2, 3, k, k + 1, n]
  · intro j hj hji hjc hqj
    rw [hq] at hji hqj
    rw [hc j hj, hc (k + 1) (by omega)] at hjc
    by_contra hne
    rcases Nat.lt_or_ge j 1 with h1 | h1
    · apply hji (n + 1 + (n - k - 1)) (by omega)
      rw [qB C hn _ (by omega), show j = 0 by omega]
      ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_range, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton]; omega
    · rcases Nat.lt_or_ge k j with h2 | h2
      · rcases Nat.lt_or_ge j n with h3 | h3
        · have h4 : k + 2 ≤ j := by omega
          refine rejPre C _ j (by omega) (by omega) (by omega) _ hqj
            (by simp [fl, Finset.mem_symmDiff]; omega) ?_
          hvtac hv [0, 1, 2, 3, k, k + 1, k + 2, j, n, n - 1]
        · split_ifs at hjc <;> omega
      · split_ifs at hjc <;> omega

/-- The second branch runs up to `[1,n]` at time `3n+2`. -/
theorem stageII (C : Core n q c) (hn : 6 ≤ n) (hII : c (2 * n + 4) = n) :
    (∀ k, 2 ≤ k → k ≤ n - 1 → q (2 * n + 3 + k) = insert n (Icc 1 k)) ∧
    (∀ j ≤ n, cnt c (3 * n + 2) j = if 1 ≤ j then 3 else 2) ∧
    (∀ r ≤ 3 * n + 2, Vis n 2 (n - 1) 1 0 1 0 1 0 (q r)) := by
  have big := C.big
  obtain ⟨_, _, hq4, hc4, hv4, _⟩ := trunk C hn
  have S : ∀ k, 2 ≤ k → k ≤ n - 1 → (∀ k', 2 ≤ k' → k' ≤ k →
      q (2 * n + 3 + k') = insert n (Icc 1 k')) ∧
      (∀ j ≤ n, cnt c (2 * n + 3 + k) j = if (1 ≤ j ∧ j ≤ k) ∨ j = n then 3 else 2) ∧
      (∀ r ≤ 2 * n + 3 + k, Vis n 2 k 1 0 1 0 1 0 (q r)) := by
    intro k hk2
    induction k, hk2 using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨_, hs⟩ := C.step (2 * n + 4) (by omega)
      rw [hII, hq4] at hs
      have hq5 : q (2 * n + 3 + 2) = insert n (Icc 1 2) := by
        rw [show 2 * n + 3 + 2 = 2 * n + 4 + 1 by ring, hs]
        ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]; omega
      refine ⟨fun k' h1 h2 => by rw [show k' = 2 by omega]; exact hq5, ?_, ?_⟩
      · intro j hj
        rw [show 2 * n + 3 + 2 = 2 * n + 4 + 1 by ring, cnt_succ, hc4 j hj, hII]
        split_ifs <;> omega
      · intro r hr
        rcases Nat.lt_or_ge r (2 * n + 3 + 2) with h | h
        · exact (hv4 r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [show r = 2 * n + 3 + 2 by omega, hq5]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, by omega, le_rfl, rfl⟩)))
    | succ k hk2 ih =>
      intro hk
      obtain ⟨hq, hc, hv⟩ := ih (by omega)
      have key := nodeII C hn k hk2 (by omega) (hq k hk2 le_rfl) hc hv
      obtain ⟨_, hs⟩ := C.step (2 * n + 3 + k) (by omega)
      rw [key, hq k hk2 le_rfl] at hs
      have hq' : q (2 * n + 3 + (k + 1)) = insert n (Icc 1 (k + 1)) := by
        rw [show 2 * n + 3 + (k + 1) = 2 * n + 3 + k + 1 by ring, hs]
        ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]; omega
      refine ⟨fun k' h1 h2 => ?_, ?_, ?_⟩
      · rcases Nat.lt_or_ge k' (k + 1) with h | h
        · exact hq k' h1 (by omega)
        · rw [show k' = k + 1 by omega]; exact hq'
      · intro j hj
        rw [show 2 * n + 3 + (k + 1) = 2 * n + 3 + k + 1 by ring, cnt_succ, hc j hj, key]
        split_ifs <;> omega
      · intro r hr
        rcases Nat.lt_or_ge r (2 * n + 3 + (k + 1)) with h | h
        · exact (hv r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [show r = 2 * n + 3 + (k + 1) by omega, hq']
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k + 1, by omega, le_rfl, rfl⟩)))
  obtain ⟨hq, hc, hv⟩ := S (n - 1) (by omega) le_rfl
  refine ⟨fun k h1 h2 => hq k h1 h2, ?_, ?_⟩
  · intro j hj
    rw [show 3 * n + 2 = 2 * n + 3 + (n - 1) by omega, hc j hj]
    split_ifs <;> omega
  · rw [show 3 * n + 2 = 2 * n + 3 + (n - 1) by omega]; exact hv

end LUD

-- ===== LUDTail =====
open Finset
namespace LUD
set_option maxHeartbeats 4000000
variable {n : ℕ} {q : ℕ → Finset ℕ} {c : ℕ → ℕ}

syntax "hv0tac" ident "[" term,* "]" : tactic
macro_rules
  | `(tactic| hv0tac $hv [$ts,*]) =>
    `(tactic| (intro y hy r hr h; have hX := $hv r (by omega); rw [h] at hX; simp only [fl, Finset.mem_symmDiff, Finset.mem_range, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, not_or, not_and, not_lt, not_le] at hy; novis hX [$ts,*, y]))

theorem q3n2 (C : Core n q c) (hn : 6 ≤ n) (hII : c (2 * n + 4) = n) :
    q (3 * n + 2) = Icc 1 n := by
  rw [show 3 * n + 2 = 2 * n + 3 + (n - 1) by omega,
    (stageII C hn hII).1 (n - 1) (by omega) le_rfl]
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Rejection by the vertex `[1,n]`, visited at time `3n+2` in the second branch. -/
theorem rej1n (C : Core n q c) (hn : 6 ≤ n) (hII : c (2 * n + 4) = n) (t : ℕ)
    (hxt : 3 * n + 2 ≤ t) (ht : t + 1 < 2 ^ (n + 1)) (W : Finset ℕ) (hW : q (t + 1) = W)
    (h0W : 0 ∉ W) (hnW : n - 1 ∈ W)
    (hv : ∀ y ∈ symmDiff (Icc 1 n) W, ∀ r ≤ t, q r ≠ fl W y) : False := by
  have hq := q3n2 C hn hII
  have hvis := (stageII C hn hII).2.2
  refine rejW C (3 * n + 2) t hxt ht W hW ?_ (by rw [hq]; exact hv)
  rw [hq]
  intro y hy r hr h
  have hy0 : y ≠ 0 := by rintro rfl; simp [Finset.mem_symmDiff, h0W] at hy
  have hyn : y ≠ n - 1 := by rintro rfl; simp [Finset.mem_symmDiff, hnW] at hy; omega
  have hX := hvis r hr
  rw [h] at hX
  novis hX [0, 1, 2, 3, n, n - 1, n - 2, y]

/-- The three steps after `[1,n]`, ending at a branch point. -/
theorem stage34 (C : Core n q c) (hn : 6 ≤ n) (hII : c (2 * n + 4) = n) :
    q (3 * n + 3) = insert (n - 1) (insert n (Icc 1 (n - 3))) ∧
    q (3 * n + 4) = insert (n - 1) (insert n (range (n - 2))) ∧
    (∀ j ≤ n, cnt c (3 * n + 4) j = if j = n - 2 then 4 else 3) ∧
    (∀ r ≤ 3 * n + 4, Vis n 2 (n - 1) (n - 3) (n - 3) (n - 2) (n - 2) 1 0 (q r)) ∧
    (c (3 * n + 4) = n - 3 ∨ c (3 * n + 4) = n) := by
  have big := C.big
  have hA := phaseA C
  obtain ⟨hqII, hc0, hv0⟩ := stageII C hn hII
  have hq0 := q3n2 C hn hII
  -- step at [1,n]
  have k1 : c (3 * n + 2) = n - 2 := by
    refine choose C _ (by omega) (n - 2) (by omega) (notvis hv0 ?_) (fun j => j = n - 2) ?_
    · rw [hq0]; intro hX; novis hX [0, 1, 2, 3, n, n - 1, n - 2]
    · intro j hj hji hjc hqj
      rw [hq0] at hji hqj
      by_contra hne
      rcases Nat.lt_or_ge j 1 with h1 | h1
      · apply hji (n + 1) (by omega)
        rw [hA (n + 1) le_rfl, show j = 0 by omega]
        ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_range, Finset.mem_Icc,
          Finset.mem_singleton]; omega
      · rcases Nat.lt_or_ge j (n - 1) with h2 | h2
        · refine rej0 C _ (by omega) _ hqj ?_
          clear hjc hc0 hqII; hv0tac hv0 [0, j, n, n - 1, n - 2]
        · rcases Nat.lt_or_ge j n with h3 | h3
          · apply hji (2 * n + 3 + (n - 2)) (by omega)
            rw [hqII (n - 2) (by omega) (by omega), show j = n - 1 by omega]
            ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_Icc,
              Finset.mem_singleton]; omega
          · refine rej0 C _ (by omega) _ hqj ?_
            clear hjc hc0 hqII; hv0tac hv0 [0, j, n, n - 1, n - 2]
  obtain ⟨_, hs1⟩ := C.step (3 * n + 2) (by omega)
  rw [k1, hq0] at hs1
  have hq1 : q (3 * n + 3) = insert (n - 1) (insert n (Icc 1 (n - 3))) := by
    rw [hs1]; ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_Icc,
      Finset.mem_singleton]; omega
  have hv1 : ∀ r ≤ 3 * n + 3, Vis n 2 (n - 1) (n - 3) (n - 3) 1 0 1 0 (q r) := by
    intro r hr
    rcases Nat.lt_or_ge r (3 * n + 3) with h | h
    · exact (hv0 r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [show r = 3 * n + 3 by omega, hq1]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n - 3, le_rfl, le_rfl, rfl⟩))))
  have hc1 : ∀ j ≤ n, cnt c (3 * n + 3) j = if j = 0 then 2 else if j = n - 2 then 4 else 3 := by
    intro j hj; rw [cnt_succ, hc0 j hj, k1]; split_ifs <;> omega
  -- step at [1,n-3] ∪ {n-1,n}: add 0
  have k2 : c (3 * n + 3) = 0 := by
    refine choose C _ (by omega) 0 (by omega) (notvis hv1 ?_) (fun j => j = 0) ?_
    · rw [hq1]; intro hX; novis hX [0, 1, 2, 3, n, n - 1, n - 2, n - 3]
    · intro j hj hji hjc hqj
      rw [hc1 j hj, hc1 0 (by omega)] at hjc
      split_ifs at hjc <;> omega
  obtain ⟨_, hs2⟩ := C.step (3 * n + 3) (by omega)
  rw [k2, hq1] at hs2
  have hq2 : q (3 * n + 4) = insert (n - 1) (insert n (range (n - 2))) := by
    rw [hs2]; ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_Icc,
      Finset.mem_range, Finset.mem_singleton]; omega
  have hv2 : ∀ r ≤ 3 * n + 4, Vis n 2 (n - 1) (n - 3) (n - 3) (n - 2) (n - 2) 1 0 (q r) := by
    intro r hr
    rcases Nat.lt_or_ge r (3 * n + 4) with h | h
    · exact (hv1 r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [show r = 3 * n + 4 by omega, hq2]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n - 2, le_rfl, le_rfl, rfl⟩)))))
  have hc2 : ∀ j ≤ n, cnt c (3 * n + 4) j = if j = n - 2 then 4 else 3 := by
    intro j hj; rw [cnt_succ, hc1 j hj, k2]; split_ifs <;> omega
  refine ⟨hq1, hq2, hc2, hv2, ?_⟩
  -- step at [0,n-3] ∪ {n-1,n}: the branch point
  refine choose C _ (by omega) (n - 3) (by omega) (notvis hv2 ?_)
    (fun j => j = n - 3 ∨ j = n) ?_
  · rw [hq2]; intro hX; novis hX [0, 1, 2, 3, n, n - 1, n - 2, n - 3, n - 4]
  · intro j hj hji hjc hqj
    rw [hq2] at hji hqj
    rw [hc2 j hj, hc2 (n - 3) (by omega)] at hjc
    by_contra hne
    rcases Nat.lt_or_ge j 1 with h1 | h1
    · apply hji (3 * n + 3) (by omega)
      rw [hq1, show j = 0 by omega]
      ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_range, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton]; omega
    · rcases Nat.lt_or_ge j (n - 3) with h2 | h2
      · refine rej0 C _ (by omega) _ hqj ?_
        clear hjc hc0 hc1 hc2 hqII; hv0tac hv2 [0, j, n, n - 1, n - 2, n - 3]
      · rcases Nat.lt_or_ge j (n - 1) with h3 | h3
        · split_ifs at hjc <;> omega
        · rcases Nat.lt_or_ge j n with h4 | h4
          · apply hji (n + 1 + 2) (by omega)
            rw [qB C hn 2 (by omega), show j = n - 1 by omega]
            ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
              Finset.mem_singleton]; omega
          · omega

end LUD

-- ===== LUDEnd =====
open Finset
namespace LUD
set_option maxHeartbeats 4000000
variable {n : ℕ} {q : ℕ → Finset ℕ} {c : ℕ → ℕ}

/-! ### Branch II.b: remove `n`, then the path runs down to `{0, n-1}` and is stuck. -/

theorem nodeIIb (C : Core n q c) (hn : 6 ≤ n) (hII : c (2 * n + 4) = n) (m : ℕ)
    (hm : m ≤ n - 3)
    (hq : q (3 * n + 5 + m) = insert (n - 1) (range (n - 2 - m)))
    (hc : ∀ j ≤ n, cnt c (3 * n + 5 + m) j =
      if (n - 2 - m ≤ j ∧ j ≤ n - 2) ∨ j = n then 4 else 3)
    (hv : ∀ r ≤ 3 * n + 5 + m, Vis n 2 (n - 1) (n - 3) (n - 3) (n - 2) (n - 2) (n - 2 - m) (n - 2)
      (q r)) :
    c (3 * n + 5 + m) = n - 3 - m ∧ 1 ≤ n - 3 - m := by
  have big := C.big
  have hA := phaseA C
  refine choose C _ (by omega) 0 (by omega) (notvis hv ?_)
    (fun j => j = n - 3 - m ∧ 1 ≤ n - 3 - m) ?_
  · rw [hq]; intro hX; novis hX [0, 1, n - 3 - m, n, n - 1, n - 2, n - 3]
  · intro j hj hji hjc hqj
    rw [hq] at hji hqj
    rw [hc j hj, hc 0 (by omega)] at hjc
    by_contra hne
    clear hc
    rcases Nat.lt_or_ge j 1 with h1 | h1
    · rw [show j = 0 by omega] at hqj
      rcases Nat.lt_or_ge (n - 3 - m) 3 with h2 | h2
      · refine rej1n C hn hII _ (by omega) (by omega) _ hqj
          (by simp [fl, Finset.mem_symmDiff]; omega) (by simp [fl, Finset.mem_symmDiff]; omega) ?_
        hvtac hv [0, 1, 2, n - 3 - m, n, n - 1, n - 2, n - 3]
      · refine rej0 C _ (by omega) _ hqj ?_
        hv0tac hv [0, 1, 2, 3, n - 3 - m, n, n - 1, n - 2]
    · rcases Nat.lt_or_ge j (n - 3 - m) with h2 | h2
      · refine rej0 C _ (by omega) _ hqj ?_
        hv0tac hv [0, j, n - 3 - m, n, n - 1, n - 2]
      · rcases Nat.lt_or_ge j (n - 2 - m) with h3 | h3
        · exact hne ⟨by omega, by omega⟩
        · rcases Nat.lt_or_ge j (n - 1) with h4 | h4
          · split_ifs at hjc <;> omega
          · rcases Nat.lt_or_ge j n with h5 | h5
            · apply hji (n - 2 - m) (by omega)
              rw [hA _ (by omega), show j = n - 1 by omega]
              ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
                Finset.mem_singleton]; omega
            · split_ifs at hjc <;> omega

theorem branchIIb (C : Core n q c) (hn : 6 ≤ n) (hII : c (2 * n + 4) = n)
    (hb : c (3 * n + 4) = n) : False := by
  have big := C.big
  obtain ⟨_, hq4, hc4, hv4, _⟩ := stage34 C hn hII
  have S : ∀ m ≤ n - 3, q (3 * n + 5 + m) = insert (n - 1) (range (n - 2 - m)) ∧
      (∀ j ≤ n, cnt c (3 * n + 5 + m) j =
        if (n - 2 - m ≤ j ∧ j ≤ n - 2) ∨ j = n then 4 else 3) ∧
      (∀ r ≤ 3 * n + 5 + m, Vis n 2 (n - 1) (n - 3) (n - 3) (n - 2) (n - 2) (n - 2 - m) (n - 2)
        (q r)) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨_, hs⟩ := C.step (3 * n + 4) (by omega)
      rw [hb, hq4] at hs
      have hq5 : q (3 * n + 5 + 0) = insert (n - 1) (range (n - 2 - 0)) := by
        rw [show 3 * n + 5 + 0 = 3 * n + 4 + 1 by ring, hs]
        ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
          Finset.mem_singleton]; omega
      refine ⟨hq5, ?_, ?_⟩
      · intro j hj
        rw [show 3 * n + 5 + 0 = 3 * n + 4 + 1 by ring, cnt_succ, hc4 j hj, hb]
        split_ifs <;> omega
      · intro r hr
        rcases Nat.lt_or_ge r (3 * n + 5 + 0) with h | h
        · exact (hv4 r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [show r = 3 * n + 5 + 0 by omega, hq5]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨n - 2 - 0, le_rfl, by omega, rfl⟩)))))
    | succ m ih =>
      intro hm
      obtain ⟨hq, hc, hv⟩ := ih (by omega)
      have key := (nodeIIb C hn hII m (by omega) hq hc hv).1
      obtain ⟨_, hs⟩ := C.step (3 * n + 5 + m) (by omega)
      rw [key, hq] at hs
      have hq' : q (3 * n + 5 + (m + 1)) = insert (n - 1) (range (n - 2 - (m + 1))) := by
        rw [show 3 * n + 5 + (m + 1) = 3 * n + 5 + m + 1 by ring, hs]
        ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
          Finset.mem_singleton]; omega
      refine ⟨hq', ?_, ?_⟩
      · intro j hj
        rw [show 3 * n + 5 + (m + 1) = 3 * n + 5 + m + 1 by ring, cnt_succ, hc j hj, key]
        split_ifs <;> omega
      · intro r hr
        rcases Nat.lt_or_ge r (3 * n + 5 + (m + 1)) with h | h
        · exact (hv r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [show r = 3 * n + 5 + (m + 1) by omega, hq']
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨n - 2 - (m + 1), le_rfl, by omega, rfl⟩)))))
  obtain ⟨hq, hc, hv⟩ := S (n - 3) le_rfl
  have := (nodeIIb C hn hII (n - 3) le_rfl hq hc hv).2
  omega

/-! ### Branch II.a: remove `n-3`. -/

theorem stageIIa (C : Core n q c) (hn : 6 ≤ n) (hII : c (2 * n + 4) = n)
    (ha : c (3 * n + 4) = n - 3) :
    q (3 * n + 5) = insert (n - 1) (insert n (range (n - 3))) ∧
    (∀ j ≤ n, cnt c (3 * n + 5) j = if j = n - 3 ∨ j = n - 2 then 4 else 3) ∧
    (∀ r ≤ 3 * n + 5, Vis n 2 (n - 1) (n - 3) (n - 3) (n - 3) (n - 2) 1 0 (q r)) ∧
    (c (3 * n + 5) = 0 ∨ c (3 * n + 5) = n - 4) := by
  have big := C.big
  obtain ⟨_, hq4, hc4, hv4, _⟩ := stage34 C hn hII
  obtain ⟨_, hs⟩ := C.step (3 * n + 4) (by omega)
  rw [ha, hq4] at hs
  have hq : q (3 * n + 5) = insert (n - 1) (insert n (range (n - 3))) := by
    rw [hs]; ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
      Finset.mem_singleton]; omega
  have hc : ∀ j ≤ n, cnt c (3 * n + 5) j = if j = n - 3 ∨ j = n - 2 then 4 else 3 := by
    intro j hj; rw [cnt_succ, hc4 j hj, ha]; split_ifs <;> omega
  have hv : ∀ r ≤ 3 * n + 5, Vis n 2 (n - 1) (n - 3) (n - 3) (n - 3) (n - 2) 1 0 (q r) := by
    intro r hr
    rcases Nat.lt_or_ge r (3 * n + 5) with h | h
    · exact (hv4 r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [show r = 3 * n + 5 by omega, hq]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n - 3, le_rfl, by omega, rfl⟩)))))
  refine ⟨hq, hc, hv, ?_⟩
  refine choose C _ (by omega) (n - 4) (by omega) (notvis hv ?_)
    (fun j => j = 0 ∨ j = n - 4) ?_
  · rw [hq]; intro hX; novis hX [0, n, n - 1, n - 2, n - 3, n - 4, n - 5]
  · intro j hj hji hjc hqj
    rw [hq] at hji hqj
    rw [hc j hj, hc (n - 4) (by omega)] at hjc
    by_contra hne
    clear hc hc4
    rcases Nat.lt_or_ge j 1 with h1 | h1
    · omega
    · rcases Nat.lt_or_ge j (n - 4) with h2 | h2
      · refine rej0 C _ (by omega) _ hqj ?_
        hv0tac hv [0, j, n, n - 1, n - 2, n - 3, n - 4]
      · rcases Nat.lt_or_ge j (n - 1) with h3 | h3
        · split_ifs at hjc <;> omega
        · rcases Nat.lt_or_ge j n with h4 | h4
          · apply hji (n + 1 + 3) (by omega)
            rw [qB C hn 3 (by omega), show j = n - 1 by omega]
            ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
              Finset.mem_singleton]; omega
          · rw [show j = n by omega] at hqj
            refine rejPre C _ (n - 1) (by omega) (by omega) (by omega) _ hqj
              (by simp [fl, Finset.mem_symmDiff]; omega) ?_
            hvtac hv [0, n, n - 1, n - 2, n - 3, n - 4]

/-! ### L2: after removing `0`, the path removes `n-4, …, 1` and is stuck at `{n-1, n}`. -/

theorem nodeL2 (C : Core n q c) (hn : 6 ≤ n) (hII : c (2 * n + 4) = n) (m : ℕ)
    (hm : m ≤ n - 4)
    (hq : q (3 * n + 6 + m) = insert (n - 1) (insert n (Icc 1 (n - 4 - m))))
    (hc : ∀ j ≤ n, cnt c (3 * n + 6 + m) j =
      if j = 0 ∨ (n - 4 - m < j ∧ j ≤ n - 2) then 4 else 3)
    (hv : ∀ r ≤ 3 * n + 6 + m, Vis n 2 (n - 1) (n - 4 - m) (n - 3) (n - 3) (n - 2) 1 0 (q r)) :
    c (3 * n + 6 + m) = n - 4 - m ∧ 1 ≤ n - 4 - m := by
  have big := C.big
  obtain ⟨hqII, _, _⟩ := stageII C hn hII
  obtain ⟨hq1, hq2, _, _, _, _⟩ := trunk C hn
  refine choose C _ (by omega) n le_rfl (notvis hv ?_)
    (fun j => j = n - 4 - m ∧ 1 ≤ n - 4 - m) ?_
  · rw [hq]; intro hX; novis hX [0, 1, n - 4 - m, n, n - 1, n - 2, n - 3]
  · intro j hj hji hjc hqj
    rw [hq] at hji hqj
    rw [hc j hj, hc n le_rfl] at hjc
    by_contra hne
    clear hc
    rcases Nat.lt_or_ge j 1 with h1 | h1
    · split_ifs at hjc <;> omega
    · rcases Nat.lt_or_ge j (n - 4 - m) with h2 | h2
      · refine rej0 C _ (by omega) _ hqj ?_
        hv0tac hv [0, j, n - 4 - m, n, n - 1, n - 2]
      · rcases Nat.lt_or_ge j (n - 3 - m) with h3 | h3
        · exact hne ⟨by omega, by omega⟩
        · rcases Nat.lt_or_ge j (n - 1) with h4 | h4
          · split_ifs at hjc <;> omega
          · rcases Nat.lt_or_ge j n with h5 | h5
            · rw [show j = n - 1 by omega] at hji
              rcases Nat.lt_or_ge (n - 4 - m) 2 with h6 | h6
              · rcases Nat.lt_or_ge (n - 4 - m) 1 with h7 | h7
                · apply hji (2 * n + 1) (by omega)
                  rw [show 2 * n + 1 = n + 1 + n by ring, qB C hn n le_rfl]
                  ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_Icc,
                    Finset.mem_range, Finset.mem_singleton]; omega
                · apply hji (2 * n + 2) (by omega)
                  rw [hq1]
                  ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_Icc,
                    Finset.mem_singleton]; omega
              · apply hji (2 * n + 3 + (n - 4 - m)) (by omega)
                rw [hqII _ h6 (by omega)]
                ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_Icc,
                  Finset.mem_singleton]; omega
            · rw [show j = n by omega] at hqj
              refine rejPre C _ (n - 1) (by omega) (by omega) (by omega) _ hqj
                (by simp [fl, Finset.mem_symmDiff]; omega) ?_
              hvtac hv [0, n - 4 - m, n, n - 1, n - 2]

theorem branchL2 (C : Core n q c) (hn : 6 ≤ n) (hII : c (2 * n + 4) = n)
    (ha : c (3 * n + 4) = n - 3) (h0 : c (3 * n + 5) = 0) : False := by
  have big := C.big
  obtain ⟨hq5, hc5, hv5, _⟩ := stageIIa C hn hII ha
  have S : ∀ m ≤ n - 4, q (3 * n + 6 + m) = insert (n - 1) (insert n (Icc 1 (n - 4 - m))) ∧
      (∀ j ≤ n, cnt c (3 * n + 6 + m) j =
        if j = 0 ∨ (n - 4 - m < j ∧ j ≤ n - 2) then 4 else 3) ∧
      (∀ r ≤ 3 * n + 6 + m, Vis n 2 (n - 1) (n - 4 - m) (n - 3) (n - 3) (n - 2) 1 0 (q r)) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨_, hs⟩ := C.step (3 * n + 5) (by omega)
      rw [h0, hq5] at hs
      have hq6 : q (3 * n + 6 + 0) = insert (n - 1) (insert n (Icc 1 (n - 4 - 0))) := by
        rw [show 3 * n + 6 + 0 = 3 * n + 5 + 1 by ring, hs]
        ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
          Finset.mem_Icc, Finset.mem_singleton]; omega
      refine ⟨hq6, ?_, ?_⟩
      · intro j hj
        rw [show 3 * n + 6 + 0 = 3 * n + 5 + 1 by ring, cnt_succ, hc5 j hj, h0]
        split_ifs <;> omega
      · intro r hr
        rcases Nat.lt_or_ge r (3 * n + 6 + 0) with h | h
        · exact (hv5 r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [show r = 3 * n + 6 + 0 by omega, hq6]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n - 4 - 0, le_rfl, by omega, rfl⟩))))
    | succ m ih =>
      intro hm
      obtain ⟨hq, hc, hv⟩ := ih (by omega)
      have key := (nodeL2 C hn hII m (by omega) hq hc hv).1
      obtain ⟨_, hs⟩ := C.step (3 * n + 6 + m) (by omega)
      rw [key, hq] at hs
      have hq' : q (3 * n + 6 + (m + 1)) =
          insert (n - 1) (insert n (Icc 1 (n - 4 - (m + 1)))) := by
        rw [show 3 * n + 6 + (m + 1) = 3 * n + 6 + m + 1 by ring, hs]
        ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_Icc,
          Finset.mem_singleton]; omega
      refine ⟨hq', ?_, ?_⟩
      · intro j hj
        rw [show 3 * n + 6 + (m + 1) = 3 * n + 6 + m + 1 by ring, cnt_succ, hc j hj, key]
        split_ifs <;> omega
      · intro r hr
        rcases Nat.lt_or_ge r (3 * n + 6 + (m + 1)) with h | h
        · exact (hv r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [show r = 3 * n + 6 + (m + 1) by omega, hq']
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨n - 4 - (m + 1), le_rfl, by omega, rfl⟩))))
  obtain ⟨hq, hc, hv⟩ := S (n - 4) le_rfl
  have := (nodeL2 C hn hII (n - 4) le_rfl hq hc hv).2
  omega

end LUD

-- ===== LUDL3 =====
open Finset
namespace LUD
set_option maxHeartbeats 4000000
variable {n : ℕ} {q : ℕ → Finset ℕ} {c : ℕ → ℕ}

/-! ### L3: after removing `n-4`, the path removes `n-5, …, 1` and is stuck at `{0, n-1, n}`. -/

theorem nodeL3 (C : Core n q c) (hn : 6 ≤ n) (hII : c (2 * n + 4) = n) (m : ℕ)
    (hm : m ≤ n - 5)
    (hq : q (3 * n + 6 + m) = insert (n - 1) (insert n (range (n - 4 - m))))
    (hc : ∀ j ≤ n, cnt c (3 * n + 6 + m) j = if n - 4 - m ≤ j ∧ j ≤ n - 2 then 4 else 3)
    (hv : ∀ r ≤ 3 * n + 6 + m, Vis n 2 (n - 1) (n - 3) (n - 3) (n - 4 - m) (n - 2) 1 0 (q r)) :
    c (3 * n + 6 + m) = n - 5 - m ∧ 1 ≤ n - 5 - m := by
  have big := C.big
  refine choose C _ (by omega) n le_rfl (notvis hv ?_)
    (fun j => j = n - 5 - m ∧ 1 ≤ n - 5 - m) ?_
  · rw [hq]; intro hX; novis hX [0, n - 5 - m, n, n - 1, n - 2, n - 3]
  · intro j hj hji hjc hqj
    rw [hq] at hji hqj
    rw [hc j hj, hc n le_rfl] at hjc
    by_contra hne
    clear hc
    rcases Nat.lt_or_ge j 1 with h1 | h1
    · rw [show j = 0 by omega] at hqj
      refine rej1n C hn hII _ (by omega) (by omega) _ hqj
        (by simp [fl, Finset.mem_symmDiff]; omega) (by simp [fl, Finset.mem_symmDiff]; omega) ?_
      hvtac hv [0, n - 5 - m, n, n - 1, n - 2, n - 3, n - 4]
    · rcases Nat.lt_or_ge j (n - 5 - m) with h2 | h2
      · refine rej0 C _ (by omega) _ hqj ?_
        hv0tac hv [0, j, n - 5 - m, n, n - 1, n - 2]
      · rcases Nat.lt_or_ge j (n - 4 - m) with h3 | h3
        · exact hne ⟨by omega, by omega⟩
        · rcases Nat.lt_or_ge j (n - 1) with h4 | h4
          · split_ifs at hjc <;> omega
          · rcases Nat.lt_or_ge j n with h5 | h5
            · apply hji (n + 1 + (m + 4)) (by omega)
              rw [qB C hn _ (by omega), show j = n - 1 by omega]
              ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
                Finset.mem_singleton]; omega
            · rw [show j = n by omega] at hqj
              refine rejPre C _ (n - 1) (by omega) (by omega) (by omega) _ hqj
                (by simp [fl, Finset.mem_symmDiff]; omega) ?_
              hvtac hv [0, n - 5 - m, n, n - 1, n - 2, n - 3]

theorem branchL3 (C : Core n q c) (hn : 6 ≤ n) (hII : c (2 * n + 4) = n)
    (ha : c (3 * n + 4) = n - 3) (h4 : c (3 * n + 5) = n - 4) : False := by
  have big := C.big
  obtain ⟨hq5, hc5, hv5, _⟩ := stageIIa C hn hII ha
  have S : ∀ m ≤ n - 5, q (3 * n + 6 + m) = insert (n - 1) (insert n (range (n - 4 - m))) ∧
      (∀ j ≤ n, cnt c (3 * n + 6 + m) j = if n - 4 - m ≤ j ∧ j ≤ n - 2 then 4 else 3) ∧
      (∀ r ≤ 3 * n + 6 + m, Vis n 2 (n - 1) (n - 3) (n - 3) (n - 4 - m) (n - 2) 1 0 (q r)) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨_, hs⟩ := C.step (3 * n + 5) (by omega)
      rw [h4, hq5] at hs
      have hq6 : q (3 * n + 6 + 0) = insert (n - 1) (insert n (range (n - 4 - 0))) := by
        rw [show 3 * n + 6 + 0 = 3 * n + 5 + 1 by ring, hs]
        ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
          Finset.mem_singleton]; omega
      refine ⟨hq6, ?_, ?_⟩
      · intro j hj
        rw [show 3 * n + 6 + 0 = 3 * n + 5 + 1 by ring, cnt_succ, hc5 j hj, h4]
        split_ifs <;> omega
      · intro r hr
        rcases Nat.lt_or_ge r (3 * n + 6 + 0) with h | h
        · exact (hv5 r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [show r = 3 * n + 6 + 0 by omega, hq6]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨n - 4 - 0, le_rfl, by omega, rfl⟩)))))
    | succ m ih =>
      intro hm
      obtain ⟨hq, hc, hv⟩ := ih (by omega)
      have key := (nodeL3 C hn hII m (by omega) hq hc hv).1
      obtain ⟨_, hs⟩ := C.step (3 * n + 6 + m) (by omega)
      rw [key, hq] at hs
      have hq' : q (3 * n + 6 + (m + 1)) =
          insert (n - 1) (insert n (range (n - 4 - (m + 1)))) := by
        rw [show 3 * n + 6 + (m + 1) = 3 * n + 6 + m + 1 by ring, hs]
        ext x; simp only [fl, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_range,
          Finset.mem_singleton]; omega
      refine ⟨hq', ?_, ?_⟩
      · intro j hj
        rw [show 3 * n + 6 + (m + 1) = 3 * n + 6 + m + 1 by ring, cnt_succ, hc j hj, key]
        split_ifs <;> omega
      · intro r hr
        rcases Nat.lt_or_ge r (3 * n + 6 + (m + 1)) with h | h
        · exact (hv r (by omega)).mono (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [show r = 3 * n + 6 + (m + 1) by omega, hq']
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨n - 4 - (m + 1), le_rfl, by omega, rfl⟩)))))
  obtain ⟨hq, hc, hv⟩ := S (n - 5) le_rfl
  have := (nodeL3 C hn hII (n - 5) le_rfl hq hc hv).2
  omega

/-- **Main combinatorial theorem.** For `n ≥ 6` (cube dimension `n+1 ≥ 7`) there is no
least-used-direction Hamiltonian path in the normalised form `Core`. -/
theorem core_false (hn : 6 ≤ n) (C : Core n q c) : False := by
  rcases (trunk C hn).2.2.2.2.2 with h3 | hII
  · exact branchI C hn h3
  · rcases (stage34 C hn hII).2.2.2.2 with ha | hb
    · rcases (stageIIa C hn hII ha).2.2.2 with h0 | h4
      · exact branchL2 C hn hII ha h0
      · exact branchL3 C hn hII ha h4
    · exact branchIIb C hn hII hb

end LUD


-- ===== LUDMain =====
open Finset

namespace LUD
set_option maxHeartbeats 2000000

variable {d : ℕ} {out : Finset (Fin d) → Fin d → Prop} {p : ℕ → Finset (Fin d)} {dir : ℕ → Fin d}

theorem flipF_symmDiff (v w : Finset (Fin d)) (i : Fin d) :
    symmDiff (flipF v i) w = symmDiff (symmDiff v w) {i} := by
  rw [flipF, symmDiff_assoc, symmDiff_comm ({i} : Finset (Fin d)) w, ← symmDiff_assoc]

theorem path_trans (H : IsLUDHamPath out p dir) :
    ∀ r, r < 2 ^ d → ∀ s < r, Relation.TransGen (Edge out) (p s) (p r) := by
  intro r
  induction r with
  | zero => intro _ s hs; omega
  | succ r ih =>
    intro hr s hs
    obtain ⟨h1, h2⟩ := H.step r hr
    have e : Edge out (p r) (p (r + 1)) := ⟨dir r, h1, h2⟩
    rcases Nat.lt_or_ge s r with h | h
    · exact Relation.TransGen.tail (ih (by omega) s h) e
    · rw [show s = r by omega]; exact Relation.TransGen.single e

theorem forward (ho : IsOrientation out) (ha : IsAcyclic out) (H : IsLUDHamPath out p dir)
    (s r : ℕ) (hsr : s < r) (hr : r < 2 ^ d) (i : Fin d) (h : p r = flipF (p s) i) :
    out (p s) i := by
  by_contra hn
  have hr' : out (p r) i := by
    rw [h]; have := ho (flipF (p s) i) i; rw [flipF_flipF] at this; exact this.mpr hn
  have e : Edge out (p r) (p s) := ⟨i, by rw [h, flipF_flipF], hr'⟩
  exact ha _ (Relation.TransGen.tail (path_trans H r hr s hsr) e)

theorem surj (H : IsLUDHamPath out p dir) (v : Finset (Fin d)) : ∃ r < 2 ^ d, p r = v := by
  let f : Fin (2 ^ d) → Finset (Fin d) := fun k => p k
  have hf : Function.Injective f := by
    intro a b hab; exact Fin.ext (H.inj a b a.2 b.2 hab)
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [Fintype.card_fin, Fintype.card_finset, Fintype.card_fin]⟩
  obtain ⟨k, hk⟩ := hb.2 v
  exact ⟨k, k.2, hk⟩

theorem unvisited_out (ho : IsOrientation out) (ha : IsAcyclic out) (H : IsLUDHamPath out p dir)
    (t : ℕ) (ht : t < 2 ^ d) (i : Fin d) (h : ∀ s ≤ t, p s ≠ flipF (p t) i) : out (p t) i := by
  obtain ⟨r, hr, hpr⟩ := surj H (flipF (p t) i)
  rcases Nat.lt_or_ge t r with h1 | h1
  · exact forward ho ha H t r h1 hr i hpr
  · exact absurd hpr (h r h1)

theorem useCount_zero (t : ℕ) (i : Fin d) (h : i ∉ (range t).image dir) : useCount dir t i = 0 := by
  unfold useCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hsi; exact h (Finset.mem_image.mpr ⟨s, hs, hsi⟩)

theorem useCount_pos (t : ℕ) (i : Fin d) (h : i ∈ (range t).image dir) : 0 < useCount dir t i := by
  obtain ⟨s, hs, hsi⟩ := Finset.mem_image.mp h
  unfold useCount
  exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hsi⟩⟩

/-- The first `d` steps use `d` different directions. -/
theorem initial (ho : IsOrientation out) (ha : IsAcyclic out) (H : IsLUDHamPath out p dir) :
    ∀ t ≤ d, ∀ s ≤ t, symmDiff (p s) (p 0) = (range s).image dir ∧
      ((range s).image dir).card = s := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  intro t
  induction t with
  | zero => intro _ s hs; rw [show s = 0 by omega]; simp
  | succ t ih =>
    intro ht s hs
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · exact ih (by omega) s (by omega)
    rw [show s = t + 1 by omega]
    obtain ⟨hpt, hct⟩ := ih (by omega) t le_rfl
    -- a direction not used yet
    obtain ⟨i, hi⟩ : ∃ i, i ∉ (range t).image dir := by
      by_contra hc; push Not at hc
      have : (Finset.univ : Finset (Fin d)) ⊆ (range t).image dir := fun x _ => hc x
      have := Finset.card_le_card this
      rw [Finset.card_univ, Fintype.card_fin, hct] at this; omega
    have hout : out (p t) i := by
      refine unvisited_out ho ha H t (by omega) i ?_
      intro s hs e
      obtain ⟨hps, hcs⟩ := ih (by omega) s (by omega)
      have h1 : symmDiff (flipF (p t) i) (p 0) = insert i ((range t).image dir) := by
        rw [flipF_symmDiff, hpt]
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨a, _⟩ | ⟨a, _⟩) <;> tauto
        · rintro (a | a)
          · right; exact ⟨a, a ▸ hi⟩
          · left; exact ⟨a, by rintro rfl; exact hi a⟩
      have := congrArg (fun v => (symmDiff v (p 0)).card) e
      rw [hps, hcs, h1, Finset.card_insert_of_notMem hi, hct] at this
      omega
    have hz := H.lud t (by omega) i hout
    rw [useCount_zero t i hi] at hz
    have hnew : dir t ∉ (range t).image dir := by
      intro hm; have := useCount_pos t (dir t) hm; omega
    obtain ⟨hstep, _⟩ := H.step t (by omega)
    have himg : (range (t + 1)).image dir = insert (dir t) ((range t).image dir) := by
      rw [Finset.range_add_one, Finset.image_insert]
    refine ⟨?_, ?_⟩
    · rw [hstep, himg, flipF_symmDiff, hpt]
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨a, _⟩ | ⟨a, _⟩) <;> tauto
      · rintro (a | a)
        · right; exact ⟨a, a ▸ hnew⟩
        · left; exact ⟨a, by rintro rfl; exact hnew a⟩
    · rw [himg, Finset.card_insert_of_notMem hnew, hct]

theorem big_of (n : ℕ) (hn : 6 ≤ n) : 4 * n + 4 < 2 ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- From a least-used-direction Hamiltonian path we get the normalised object `Core`,
after moving the start to `∅` and renaming the directions in order of first use. -/
theorem core_of_path (hd : 7 ≤ d) (ho : IsOrientation out) (hu : IsUSO out) (ha : IsAcyclic out)
    (H : IsLUDHamPath out p dir) : ∃ q c, Core (d - 1) q c := by
  have hI := initial ho ha H d le_rfl d le_rfl
  have hinj : Set.InjOn dir ↑(range d) := Finset.card_image_iff.mp (by rw [hI.2, card_range])
  let g : Fin d → Fin d := fun k => dir k.val
  have hg : Function.Injective g := by
    intro a b h
    exact Fin.ext (hinj (by simp [a.2]) (by simp [b.2]) h)
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  let σ : Fin d → ℕ := fun i => (e.symm i).val
  have hσinj : Function.Injective σ := fun a b h => e.symm.injective (Fin.ext h)
  have hσlt : ∀ i, σ i < d := fun i => (e.symm i).2
  have hσdir : ∀ t < d, σ (dir t) = t := by
    intro t ht
    have h1 : e ⟨t, ht⟩ = dir t := rfl
    show (e.symm (dir t)).val = t
    rw [← h1, Equiv.symm_apply_apply]
  have hσsurj : ∀ k < d, ∃ i, σ i = k := by
    intro k hk; exact ⟨e ⟨k, hk⟩, by show (e.symm (e ⟨k, hk⟩)).val = k; rw [Equiv.symm_apply_apply]⟩
  have hd1 : d - 1 + 1 = d := by omega
  let q : ℕ → Finset ℕ := fun t => (symmDiff (p t) (p 0)).image σ
  let c : ℕ → ℕ := fun t => σ (dir t)
  have qflip : ∀ t i, fl (q t) (σ i) = (symmDiff (flipF (p t) i) (p 0)).image σ := by
    intro t i
    rw [flipF_symmDiff, Finset.image_symmDiff _ _ hσinj, Finset.image_singleton]; rfl
  have qinj : ∀ A B : Finset (Fin d), (symmDiff A (p 0)).image σ = (symmDiff B (p 0)).image σ →
      A = B := by
    intro A B h
    have := Finset.image_injective hσinj h
    simpa using congrArg (fun X => symmDiff X (p 0)) this
  have cntc : ∀ t i, cnt c t (σ i) = useCount dir t i := by
    intro t i
    unfold cnt useCount
    congr 1
    apply Finset.filter_congr
    intro x _
    exact hσinj.eq_iff
  refine ⟨q, c, ⟨big_of _ (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- step
    intro t ht
    rw [hd1] at ht
    refine ⟨by show σ (dir t) ≤ d - 1; have := hσlt (dir t); omega, ?_⟩
    show (symmDiff (p (t + 1)) (p 0)).image σ = fl (q t) (σ (dir t))
    rw [qflip, (H.step t ht).1]
  · -- fresh
    intro t ht s hs h
    rw [hd1] at ht
    have := qinj _ _ h
    have := H.inj s (t + 1) (by omega) ht this
    omega
  · -- least used direction
    intro t ht k hk hkimp
    rw [hd1] at ht
    obtain ⟨i, rfl⟩ := hσsurj k (by omega)
    have hout : out (p t) i := by
      refine unvisited_out ho ha H t (by omega) i ?_
      intro s hs e'
      apply hkimp s hs
      rw [qflip]
      show (symmDiff (p s) (p 0)).image σ = _
      rw [e']
    show cnt c t (σ (dir t)) ≤ cnt c t (σ i)
    rw [cntc, cntc]
    exact H.lud t ht i hout
  · -- no two sources in a face
    intro s t hst ht hyp
    rw [hd1] at ht
    by_contra hcon
    push Not at hcon
    have hΔ : symmDiff (q s) (q t) = (symmDiff (p s) (p t)).image σ := by
      show symmDiff ((symmDiff (p s) (p 0)).image σ) ((symmDiff (p t) (p 0)).image σ) = _
      rw [← Finset.image_symmDiff _ _ hσinj]
      congr 1
      ext x; simp only [Finset.mem_symmDiff]; tauto
    set F := symmDiff (p s) (p t) with hF
    have srcS : ∀ i ∈ F, out (p s) i := by
      intro i hi
      refine unvisited_out ho ha H s (by omega) i ?_
      intro r hr e'
      have hy : σ i ∈ symmDiff (q s) (q t) := by
        rw [hΔ]; exact Finset.mem_image_of_mem σ hi
      apply hyp (σ i) hy r hr
      rw [qflip]
      show (symmDiff (p r) (p 0)).image σ = _
      rw [e']
    have srcT : ∀ i ∈ F, out (p t) i := by
      intro i hi
      refine unvisited_out ho ha H t ht i ?_
      intro r hr e'
      have hy : σ i ∈ symmDiff (q s) (q t) := by
        rw [hΔ]; exact Finset.mem_image_of_mem σ hi
      apply hcon (σ i) hy r hr
      rw [qflip]
      show (symmDiff (p r) (p 0)).image σ = _
      rw [e']
    have := uso_unique_source out ho hu (p s) F (p s) (p t)
      (by simp) (subset_of_eq (symmDiff_comm _ _)) srcS srcT
    have := H.inj s t (by omega) ht this
    omega
  · -- start at the empty set
    show (symmDiff (p 0) (p 0)).image σ = ∅
    rw [symmDiff_self]; rfl
  · -- the first `d` directions are `0, 1, …, d-1`
    intro t ht
    exact hσdir t (by omega)

/-- **The least-used-direction conjecture of Aoshima, Avis, Deering, Matsumoto and Moriyama
(Discrete Applied Mathematics 2012, arXiv:1110.3014):** for every dimension `d ≥ 7` (that is,
greater than 6), no Hamiltonian path on an acyclic unique sink orientation of the `d`-cube
follows the least-used-direction pivot rule, however ties are broken. -/
theorem lud_conjecture (hd : 7 ≤ d) (out : Finset (Fin d) → Fin d → Prop)
    (ho : IsOrientation out) (hu : IsUSO out) (ha : IsAcyclic out)
    (p : ℕ → Finset (Fin d)) (dir : ℕ → Fin d) : ¬ IsLUDHamPath out p dir := by
  intro H
  obtain ⟨q, c, C⟩ := core_of_path hd ho hu ha H
  exact core_false (by omega) C

end LUD

#print axioms LUD.lud_conjecture
